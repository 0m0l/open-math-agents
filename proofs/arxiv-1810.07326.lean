import OMAStatements.S_arxiv_1810_07326
import Mathlib

namespace E6

noncomputable def shadow (N : Finset (ℕ →₀ ℕ)) : Finset (ℕ →₀ ℕ) :=
  N.biUnion fun m => m.support.image fun v => m - Finsupp.single v 1

lemma mem_shadow {N : Finset (ℕ →₀ ℕ)} {u : ℕ →₀ ℕ} :
    u ∈ shadow N ↔ ∃ m ∈ N, ∃ v ∈ m.support, m - Finsupp.single v 1 = u := by
  simp [shadow]

lemma single_le_of_mem {m : ℕ →₀ ℕ} {v : ℕ} (hv : v ∈ m.support) : Finsupp.single v 1 ≤ m := by
  rw [Finsupp.single_le_iff]
  rw [Finsupp.mem_support_iff] at hv
  omega

lemma degree_sub_single {m : ℕ →₀ ℕ} {v : ℕ} (hv : v ∈ m.support) :
    (m - Finsupp.single v 1).degree + 1 = m.degree := by
  have h : m - Finsupp.single v 1 + Finsupp.single v 1 = m :=
    tsub_add_cancel_of_le (single_le_of_mem hv)
  have := congrArg Finsupp.degree h
  rw [map_add, Finsupp.degree_single] at this
  exact this

lemma shadow_card (d : ℕ) : ∀ (S : Finset ℕ) (N : Finset (ℕ →₀ ℕ)),
    (∀ m ∈ N, m.support ⊆ S ∧ m.degree = d) → min N.card d ≤ (shadow N).card := by
  induction d using Nat.strong_induction_on with
  | _ d ihd =>
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro N hN
    rcases Nat.eq_zero_or_pos d with hd | hd
    · simp [hd]
    · have : N = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro m hm
        obtain ⟨h1, h2⟩ := hN m hm
        have : m = 0 := by
          ext v
          by_contra hv
          have := h1 (Finsupp.mem_support_iff.mpr hv)
          simp at this
        subst this
        simp at h2
        omega
      simp [this]
  | insert x S' hx ih =>
    intro N hN
    rcases Nat.eq_zero_or_pos d with hd | hd
    · simp [hd]
    set N0 := N.filter (fun m => m x = 0) with hN0
    set N1 := N.filter (fun m => ¬ m x = 0) with hN1
    set M := N1.image (fun m => m - Finsupp.single x 1) with hM
    have hinj : Set.InjOn (fun m : ℕ →₀ ℕ => m - Finsupp.single x 1) N1 := by
      intro a ha b hb hab
      simp only [hN1, Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      have ha' : Finsupp.single x 1 ≤ a := single_le_of_mem (Finsupp.mem_support_iff.mpr ha.2)
      have hb' : Finsupp.single x 1 ≤ b := single_le_of_mem (Finsupp.mem_support_iff.mpr hb.2)
      have := congrArg (· + Finsupp.single x 1) hab
      simpa [tsub_add_cancel_of_le ha', tsub_add_cancel_of_le hb'] using this
    have hMcard : M.card = N1.card := Finset.card_image_of_injOn hinj
    have hcard : N0.card + N1.card = N.card := Finset.card_filter_add_card_filter_not _
    by_cases h0 : N0 = ∅
    · have hsub : M ⊆ shadow N := by
        intro u hu
        rw [hM, Finset.mem_image] at hu
        obtain ⟨m, hm, rfl⟩ := hu
        rw [hN1, Finset.mem_filter] at hm
        exact mem_shadow.mpr ⟨m, hm.1, x, Finsupp.mem_support_iff.mpr hm.2, rfl⟩
      have := Finset.card_le_card hsub
      rw [h0] at hcard
      simp at hcard
      omega
    · have h0card : 1 ≤ N0.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      have ih0 := ih N0 (by
        intro m hm
        rw [hN0, Finset.mem_filter] at hm
        obtain ⟨h1, h2⟩ := hN m hm.1
        refine ⟨?_, h2⟩
        intro v hv
        have hv' := h1 hv
        rw [Finset.mem_insert] at hv'
        rcases hv' with rfl | hv'
        · rw [Finsupp.mem_support_iff] at hv
          exact absurd hm.2 hv
        · exact hv')
      have ihM := ihd (d - 1) (by omega) (insert x S') M (by
        intro m' hm'
        rw [hM, Finset.mem_image] at hm'
        obtain ⟨m, hm, rfl⟩ := hm'
        rw [hN1, Finset.mem_filter] at hm
        obtain ⟨h1, h2⟩ := hN m hm.1
        refine ⟨fun v hv => h1 (Finsupp.support_tsub hv), ?_⟩
        have := degree_sub_single (Finsupp.mem_support_iff.mpr hm.2)
        omega)
      have hdisj : Disjoint (shadow N0) ((shadow M).image (· + Finsupp.single x 1)) := by
        rw [Finset.disjoint_left]
        intro u hu hu'
        obtain ⟨m, hm, v, hv, rfl⟩ := mem_shadow.mp hu
        rw [hN0, Finset.mem_filter] at hm
        rw [Finset.mem_image] at hu'
        obtain ⟨w, _, hw⟩ := hu'
        have := congrArg (fun f : ℕ →₀ ℕ => f x) hw
        simp [hm.2] at this
      have hsub : shadow N0 ∪ (shadow M).image (· + Finsupp.single x 1) ⊆ shadow N := by
        intro u hu
        rw [Finset.mem_union] at hu
        rcases hu with hu | hu
        · obtain ⟨m, hm, v, hv, rfl⟩ := mem_shadow.mp hu
          rw [hN0, Finset.mem_filter] at hm
          exact mem_shadow.mpr ⟨m, hm.1, v, hv, rfl⟩
        · rw [Finset.mem_image] at hu
          obtain ⟨w, hw, rfl⟩ := hu
          obtain ⟨m', hm', v, hv, rfl⟩ := mem_shadow.mp hw
          rw [hM, Finset.mem_image] at hm'
          obtain ⟨m, hm, rfl⟩ := hm'
          rw [hN1, Finset.mem_filter] at hm
          have hvm : v ∈ m.support := Finsupp.support_tsub hv
          refine mem_shadow.mpr ⟨m, hm.1, v, hvm, ?_⟩
          have hmx := hm.2
          rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hv
          ext w
          simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply] at hv ⊢
          split_ifs at hv ⊢ <;> subst_vars <;> omega
      have himg : ((shadow M).image (· + Finsupp.single x 1)).card = (shadow M).card :=
        Finset.card_image_of_injective _ (add_left_injective _)
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, himg] at this
      omega

open OMA.S_arxiv_1810_07326

lemma shadow_sub {Δ : Finset (ℕ →₀ ℕ)} (hΔ : IsMulticomplex Δ) (i : ℕ) :
    shadow (Δ.filter fun m => m.degree = i + 1) ⊆ Δ.filter fun m => m.degree = i := by
  intro u hu
  obtain ⟨m, hm, v, hv, rfl⟩ := mem_shadow.mp hu
  rw [Finset.mem_filter] at hm ⊢
  refine ⟨hΔ m hm.1 _ tsub_le_self, ?_⟩
  have := degree_sub_single hv
  omega

lemma fVector_step {Δ : Finset (ℕ →₀ ℕ)} (hΔ : IsMulticomplex Δ) (i : ℕ) :
    min (fVector Δ (i+1)) (i+1) ≤ fVector Δ i := by
  have h1 := shadow_card (i+1) ((Δ.filter fun m => m.degree = i + 1).biUnion fun m => m.support)
    (Δ.filter fun m => m.degree = i + 1) (by
    intro m hm
    refine ⟨fun v hv => Finset.mem_biUnion.mpr ⟨m, hm, hv⟩, ?_⟩
    exact (Finset.mem_filter.mp hm).2)
  have h2 := Finset.card_le_card (shadow_sub hΔ i)
  unfold fVector
  omega

lemma card_Iic_ge : ∀ k (m : ℕ →₀ ℕ), m.degree = k → k + 1 ≤ (Finset.Iic m).card := by
  intro k
  induction k with
  | zero => intro m _; exact Finset.card_pos.mpr ⟨m, Finset.mem_Iic.mpr le_rfl⟩
  | succ k ih =>
    intro m hm
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    obtain ⟨v, hv⟩ : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm0
    have h1 := degree_sub_single hv
    have h2 := ih (m - Finsupp.single v 1) (by omega)
    have hss : Finset.Iic (m - Finsupp.single v 1) ⊂ Finset.Iic m := by
      rw [Finset.ssubset_iff_of_subset (Finset.Iic_subset_Iic.mpr tsub_le_self)]
      refine ⟨m, Finset.mem_Iic.mpr le_rfl, ?_⟩
      rw [Finset.mem_Iic]
      intro hle
      have := hle v
      rw [Finsupp.mem_support_iff] at hv
      simp [Finsupp.tsub_apply] at this
      omega
    have := Finset.card_lt_card hss
    omega

lemma degree_lt_card {Δ : Finset (ℕ →₀ ℕ)} (hΔ : IsMulticomplex Δ) {m : ℕ →₀ ℕ} (hm : m ∈ Δ) :
    m.degree < Δ.card := by
  have h1 := card_Iic_ge _ m rfl
  have h2 : Finset.Iic m ⊆ Δ := fun u hu => hΔ m hm u (Finset.mem_Iic.mp hu)
  have := Finset.card_le_card h2
  omega

lemma fVector_eq_zero {Δ : Finset (ℕ →₀ ℕ)} (hΔ : IsMulticomplex Δ) {i : ℕ} (hi : Δ.card ≤ i) :
    fVector Δ i = 0 := by
  unfold fVector
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m hm h
  have := degree_lt_card hΔ hm
  omega

lemma sum_fVector {Δ : Finset (ℕ →₀ ℕ)} (hΔ : IsMulticomplex Δ) :
    ∑ i ∈ Finset.range Δ.card, fVector Δ i = Δ.card := by
  unfold fVector
  exact (Finset.card_eq_sum_card_fiberwise (f := fun m => m.degree)
    (fun m hm => Finset.mem_range.mpr (degree_lt_card hΔ hm))).symm

def Good (n : ℕ) (h : ℕ → ℕ) : Prop :=
  (∀ i, n ≤ i → h i = 0) ∧ (∑ i ∈ Finset.range n, h i = n) ∧ (∀ i, h i ≤ i → h (i+1) ≤ h i)

lemma good_of {n : ℕ} {h : ℕ → ℕ} (hh : IsOSequence n h) : Good n h := by
  obtain ⟨Δ, _, hΔ, hcard, hf⟩ := hh
  subst hcard
  refine ⟨fun i hi => by rw [hf]; exact fVector_eq_zero hΔ hi, ?_, ?_⟩
  · simp_rw [hf]; exact sum_fVector hΔ
  · intro i hi
    simp only [hf] at hi ⊢
    have := fVector_step hΔ i
    omega

def T (n : ℕ) (h : ℕ → ℕ) : Finset ℕ := (Finset.range n).filter fun i => h i ≠ h (i+1)

lemma sum_distinct (U : Finset ℕ) (h0 : 0 ∉ U) : U.card * (U.card + 1) ≤ 2 * ∑ u ∈ U, u := by
  induction U using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.card_insert_of_notMem has, Finset.sum_insert has]
    have h0' : 0 ∉ s := fun h => h0 (Finset.mem_insert_of_mem h)
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ Finset.mem_insert_self a s)
    have hcard : s.card ≤ a - 1 := by
      have : s ⊆ Finset.Ico 1 a := by
        intro b hb
        rw [Finset.mem_Ico]
        exact ⟨Nat.pos_of_ne_zero (fun h => h0' (h ▸ hb)), ha b hb⟩
      simpa using Finset.card_le_card this
    have := ih h0'
    have e : (s.card + 1) * (s.card + 1 + 1) = s.card * (s.card + 1) + 2 * (s.card + 1) := by ring
    rw [e]
    omega

lemma gauss (k : ℕ) : k * (k + 1) = 2 * ∑ i ∈ Finset.range k, (i + 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Nat.mul_add 2, ← ih]; ring

lemma card_T_le {n : ℕ} {h : ℕ → ℕ} (hg : Good n h) : (T n h).card ≤ 2 * Nat.sqrt (2 * n) := by
  classical
  obtain ⟨hz, hs, hm⟩ := hg
  have hex : ∃ i, h i ≤ i := ⟨n, by rw [hz n le_rfl]; exact Nat.zero_le _⟩
  set i0 := Nat.find hex with hi0
  have hi0n : i0 ≤ n := Nat.find_min' hex (by rw [hz n le_rfl]; exact Nat.zero_le _)
  have hlow : ∀ i < i0, i + 1 ≤ h i := fun i hi => by
    have := Nat.find_min hex hi
    omega
  have hspec : h i0 ≤ i0 := Nat.find_spec hex
  have htail : ∀ j, h (i0 + j) ≤ i0 + j := by
    intro j
    induction j with
    | zero => simpa using hspec
    | succ j ih => have := hm _ ih; rw [← add_assoc]; omega
  have hanti : ∀ a c, i0 ≤ a → h (a + c) ≤ h a := by
    intro a c ha
    induction c with
    | zero => simp
    | succ c ih =>
      have := hm (a + c) (by have := htail (a + c - i0); rwa [show i0 + (a + c - i0) = a + c by omega] at this)
      rw [← add_assoc]; omega
  have hi0sq : i0 ≤ Nat.sqrt (2 * n) := by
    rw [Nat.le_sqrt]
    have h1 : ∑ i ∈ Finset.range i0, (i + 1) ≤ ∑ i ∈ Finset.range i0, h i :=
      Finset.sum_le_sum fun i hi => hlow i (Finset.mem_range.mp hi)
    have h2 : ∑ i ∈ Finset.range i0, h i ≤ ∑ i ∈ Finset.range n, h i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hi0n)
    have h3 := gauss i0
    nlinarith
  set Thi := (T n h).filter fun i => i0 ≤ i with hThi
  set Tlo := (T n h).filter fun i => ¬ i0 ≤ i with hTlo
  have hsplit : Thi.card + Tlo.card = (T n h).card := Finset.card_filter_add_card_filter_not _
  have hlo : Tlo.card ≤ i0 := by
    have : Tlo ⊆ Finset.range i0 := by
      intro i hi
      rw [hTlo, Finset.mem_filter] at hi
      exact Finset.mem_range.mpr (by omega)
    simpa using Finset.card_le_card this
  have hmemhi : ∀ i ∈ Thi, i < n ∧ h i ≠ h (i+1) ∧ i0 ≤ i := by
    intro i hi
    rw [hThi, Finset.mem_filter, T, Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨hi.1.1, hi.1.2, hi.2⟩
  have hinj : Set.InjOn h Thi := by
    intro a ha b hb hab
    have ha' := hmemhi a ha
    have hb' := hmemhi b hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have e1 := hanti (a+1) (b - (a+1)) (by omega)
      rw [show a + 1 + (b - (a + 1)) = b by omega] at e1
      have e2 := hanti a 1 ha'.2.2
      omega
    · have e1 := hanti (b+1) (a - (b+1)) (by omega)
      rw [show b + 1 + (a - (b + 1)) = a by omega] at e1
      have e2 := hanti b 1 hb'.2.2
      omega
  have hpos : 0 ∉ Thi.image h := by
    rw [Finset.mem_image]
    rintro ⟨i, hi, h0⟩
    have hi' := hmemhi i hi
    have := hanti i 1 hi'.2.2
    omega
  have hsumU := sum_distinct (Thi.image h) hpos
  rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at hsumU
  have hsub : Thi ⊆ Finset.range n := fun i hi => Finset.mem_range.mpr (hmemhi i hi).1
  have := Finset.sum_le_sum_of_subset (f := h) hsub
  have hhi : Thi.card ≤ Nat.sqrt (2 * n) := by
    rw [Nat.le_sqrt]
    nlinarith
  omega

def enc (n : ℕ) (h : ℕ → ℕ) : Finset (ℕ × ℕ) := (T n h).image fun i => (i, h i)

lemma enc_inj {n : ℕ} {h h' : ℕ → ℕ} (hg : Good n h) (hg' : Good n h') (he : enc n h = enc n h') :
    h = h' := by
  have key : ∀ {g g' : ℕ → ℕ}, enc n g = enc n g' → ∀ i ∈ T n g, i ∈ T n g' ∧ g i = g' i := by
    intro g g' he i hi
    have : (i, g i) ∈ enc n g' := by
      rw [← he]
      exact Finset.mem_image_of_mem _ hi
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp this
    simp only [Prod.mk.injEq] at hji
    obtain ⟨rfl, e⟩ := hji
    exact ⟨hj, e.symm⟩
  have hT : ∀ i, i ∈ T n h ↔ i ∈ T n h' :=
    fun i => ⟨fun hi => (key he i hi).1, fun hi => (key he.symm i hi).1⟩
  have hv : ∀ i ∈ T n h, h i = h' i := fun i hi => (key he i hi).2
  have main : ∀ k i, n ≤ i + k → h i = h' i := by
    intro k
    induction k with
    | zero => intro i hi; rw [hg.1 i (by omega), hg'.1 i (by omega)]
    | succ k ih =>
      intro i hi
      by_cases hik : n ≤ i
      · rw [hg.1 i hik, hg'.1 i hik]
      by_cases hiT : i ∈ T n h
      · exact hv i hiT
      · have hiT' : i ∉ T n h' := fun h2 => hiT ((hT i).mpr h2)
        simp only [T, Finset.mem_filter, Finset.mem_range, not_and, not_not] at hiT hiT'
        rw [hiT (by omega), hiT' (by omega)]
        exact ih (i+1) (by omega)
  funext i
  exact main n i (by omega)

lemma enc_sub {n : ℕ} {h : ℕ → ℕ} (hg : Good n h) :
    enc n h ∈ ((Finset.range n ×ˢ Finset.range (n+1)).powerset.filter
      fun E => E.card ≤ 2 * Nat.sqrt (2 * n)) := by
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, le_trans Finset.card_image_le (card_T_le hg)⟩
  intro p hp
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
  have hin : i < n := by
    rw [T, Finset.mem_filter, Finset.mem_range] at hi
    exact hi.1
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨hin, ?_⟩
  have := Finset.single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hin)
  rw [hg.2.1] at this
  omega

lemma card_B (U : Finset (ℕ × ℕ)) (K : ℕ) (hU : 1 ≤ U.card) :
    (U.powerset.filter fun E => E.card ≤ K).card ≤ (K + 1) * U.card ^ K := by
  have hsub : (U.powerset.filter fun E => E.card ≤ K) ⊆
      (Finset.range (K+1)).biUnion fun j => U.powersetCard j := by
    intro E hE
    rw [Finset.mem_filter, Finset.mem_powerset] at hE
    rw [Finset.mem_biUnion]
    exact ⟨E.card, Finset.mem_range.mpr (by omega), Finset.mem_powersetCard.mpr ⟨hE.1, rfl⟩⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
  calc ∑ j ∈ Finset.range (K+1), (U.powersetCard j).card
        ≤ ∑ j ∈ Finset.range (K+1), U.card ^ K := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.card_powersetCard]
          exact le_trans (Nat.choose_le_pow _ _)
            (Nat.pow_le_pow_right hU (by rw [Finset.mem_range] at hj; omega))
    _ = (K + 1) * U.card ^ K := by simp

lemma L_le (n : ℕ) (hn : 1 ≤ n) :
    L n ≤ (2 * Nat.sqrt (2*n) + 1) * (n * (n+1)) ^ (2 * Nat.sqrt (2*n)) ∧
      {h : ℕ → ℕ | IsOSequence n h}.Finite := by
  set B := ((Finset.range n ×ˢ Finset.range (n+1)).powerset.filter
      fun E => E.card ≤ 2 * Nat.sqrt (2 * n)) with hB
  have hmaps : ∀ h ∈ {h : ℕ → ℕ | IsOSequence n h}, enc n h ∈ (B : Set (Finset (ℕ × ℕ))) :=
    fun h hh => enc_sub (good_of hh)
  have hinj : Set.InjOn (enc n) {h : ℕ → ℕ | IsOSequence n h} :=
    fun h hh h' hh' he => enc_inj (good_of hh) (good_of hh') he
  refine ⟨?_, ?_⟩
  · unfold L
    have h1 := Set.ncard_le_ncard_of_injOn (enc n) hmaps hinj B.finite_toSet
    rw [Set.ncard_coe_finset] at h1
    refine le_trans h1 ?_
    have h2 := card_B (Finset.range n ×ˢ Finset.range (n+1)) (2 * Nat.sqrt (2*n))
      (by rw [Finset.card_product, Finset.card_range, Finset.card_range]; nlinarith)
    rw [Finset.card_product, Finset.card_range, Finset.card_range] at h2
    exact h2
  · refine Set.Finite.of_finite_image (B.finite_toSet.subset ?_) hinj
    rintro _ ⟨h, hh, rfl⟩
    exact hmaps h hh

lemma le_single_eq {m : ℕ →₀ ℕ} {j a : ℕ} (h : m ≤ Finsupp.single j a) :
    m = Finsupp.single j (m j) := by
  ext w
  by_cases hw : w = j
  · subst hw; simp
  · have := h w
    simpa [Finsupp.single_apply, Ne.symm hw] using this

noncomputable def cplx (k L0 : ℕ) (S : Finset ℕ) : Finset (ℕ →₀ ℕ) :=
  insert 0 ((S.biUnion fun j => (Finset.Icc 1 j).image fun a => Finsupp.single j a) ∪
    (Finset.Ioc k (k + L0)).image fun j => Finsupp.single j 1)

lemma cplx_multi (k L0 : ℕ) (S : Finset ℕ) : IsMulticomplex (cplx k L0 S) := by
  intro m hm m' hle
  simp only [cplx, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_Icc, Finset.mem_Ioc] at hm ⊢
  rcases hm with rfl | ⟨j, hj, a, ⟨ha1, ha2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩
  · left; exact nonpos_iff_eq_zero.mp hle
  · have e := le_single_eq hle
    have hle' : m' j ≤ a := by simpa using hle j
    by_cases h0 : m' j = 0
    · left; rw [e, h0]; simp
    · right; left; exact ⟨j, hj, m' j, ⟨by omega, by omega⟩, e.symm⟩
  · have e := le_single_eq hle
    have hle' : m' j ≤ 1 := by simpa using hle j
    by_cases h0 : m' j = 0
    · left; rw [e, h0]; simp
    · right; right
      refine ⟨j, ⟨hj1, hj2⟩, ?_⟩
      rw [e, show m' j = 1 by omega]

lemma cplx_card (k L0 : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 2 k) :
    (cplx k L0 S).card = 1 + (∑ j ∈ S, j) + L0 := by
  have hA : (S.biUnion fun j => (Finset.Icc 1 j).image fun a => Finsupp.single j a).card
      = ∑ j ∈ S, j := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro j _
      rw [Finset.card_image_of_injective _ (Finsupp.single_injective j)]
      simp
    · intro j1 _ j2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_image, Finset.mem_Icc] at hu1 hu2
      obtain ⟨a, ha, rfl⟩ := hu1
      obtain ⟨b, hb, hab⟩ := hu2
      have := congrArg (fun f : ℕ →₀ ℕ => f j1) hab
      simp [Finsupp.single_apply, hne, Ne.symm hne] at this
      omega
  have hB : ((Finset.Ioc k (k + L0)).image fun j => Finsupp.single j 1).card = L0 := by
    rw [Finset.card_image_of_injective _ (Finsupp.single_left_injective one_ne_zero)]
    simp
  have hdisj : Disjoint (S.biUnion fun j => (Finset.Icc 1 j).image fun a => Finsupp.single j a)
      ((Finset.Ioc k (k + L0)).image fun j => Finsupp.single j 1) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc, Finset.mem_Ioc] at hu1 hu2
    obtain ⟨j, hj, a, ha, rfl⟩ := hu1
    obtain ⟨j', hj', hjj⟩ := hu2
    have hjk := hS hj
    rw [Finset.mem_Icc] at hjk
    have hne : j ≠ j' := by omega
    have := congrArg (fun f : ℕ →₀ ℕ => f j') hjj
    simp [Finsupp.single_apply, hne] at this
  have h0 : (0 : ℕ →₀ ℕ) ∉ ((S.biUnion fun j => (Finset.Icc 1 j).image fun a => Finsupp.single j a) ∪
      (Finset.Ioc k (k + L0)).image fun j => Finsupp.single j 1) := by
    intro h
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc,
      Finset.mem_Ioc] at h
    rcases h with ⟨j, _, a, ha, h⟩ | ⟨j, _, h⟩
    · rw [Finsupp.single_eq_zero] at h; omega
    · rw [Finsupp.single_eq_zero] at h; omega
  rw [cplx, Finset.card_insert_of_notMem h0, Finset.card_union_of_disjoint hdisj, hA, hB]
  ring

lemma cplx_fVector (k L0 : ℕ) (S : Finset ℕ) (t : ℕ) (ht : 2 ≤ t) :
    fVector (cplx k L0 S) t = (S.filter fun j => t ≤ j).card := by
  unfold fVector
  have : (cplx k L0 S).filter (fun m => m.degree = t) =
      (S.filter fun j => t ≤ j).image fun j => Finsupp.single j t := by
    ext u
    simp only [cplx, Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨hu | ⟨j, hj, a, ⟨ha1, ha2⟩, rfl⟩ | ⟨j, hj, rfl⟩, hdeg⟩
      · subst hu; simp at hdeg; omega
      · rw [Finsupp.degree_single] at hdeg; subst hdeg; exact ⟨j, ⟨hj, ha2⟩, rfl⟩
      · rw [Finsupp.degree_single] at hdeg; omega
    · rintro ⟨j, ⟨hj, htj⟩, rfl⟩
      exact ⟨Or.inr (Or.inl ⟨j, hj, t, ⟨by omega, htj⟩, rfl⟩), Finsupp.degree_single _ _⟩
  rw [this, Finset.card_image_of_injective _ (Finsupp.single_left_injective (by omega))]

lemma filter_succ (S : Finset ℕ) (t : ℕ) :
    (S.filter fun j => t ≤ j).card =
      (S.filter fun j => t + 1 ≤ j).card + (S.filter fun j => j = t).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    by_cases hj : j ∈ S <;> simp [hj] <;> omega
  · rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega

lemma cplx_inj (k L0 L0' : ℕ) (S S' : Finset ℕ) (hS : S ⊆ Finset.Icc 2 k)
    (hS' : S' ⊆ Finset.Icc 2 k)
    (he : fVector (cplx k L0 S) = fVector (cplx k L0' S')) : S = S' := by
  ext t
  by_cases ht : 2 ≤ t
  · have e1 := congrFun he t
    have e2 := congrFun he (t+1)
    rw [cplx_fVector k L0 S t ht, cplx_fVector k L0' S' t ht, filter_succ S t,
      filter_succ S' t] at e1
    rw [cplx_fVector k L0 S (t+1) (by omega), cplx_fVector k L0' S' (t+1) (by omega)] at e2
    rw [Finset.filter_eq', Finset.filter_eq'] at e1
    by_cases h1 : t ∈ S <;> by_cases h2 : t ∈ S' <;>
      simp only [h1, h2, if_true, if_false, Finset.card_singleton, Finset.card_empty, iff_self,
        true_iff, iff_true, iff_false, false_iff, not_true_eq_false, not_false_eq_true] at e1 ⊢ <;>
      omega
  · constructor <;> intro h
    · have := hS h; rw [Finset.mem_Icc] at this; omega
    · have := hS' h; rw [Finset.mem_Icc] at this; omega

lemma L_ge (n k : ℕ) (hn : 1 ≤ n) (hk : k * (k + 1) ≤ 2 * n) : 2 ^ (k - 1) ≤ L n := by
  have hfin := (L_le n hn).2
  have hsumS : ∀ S ⊆ Finset.Icc 2 k, (∑ j ∈ S, j) + 1 ≤ n := by
    intro S hS
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0
      have : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
      subst this; simp; omega
    have h1 : insert 1 S ⊆ Finset.range (k + 1) := by
      intro j hj
      rw [Finset.mem_insert] at hj
      rw [Finset.mem_range]
      rcases hj with rfl | hj
      · omega
      · have := hS hj; rw [Finset.mem_Icc] at this; omega
    have h1S : (1 : ℕ) ∉ S := by intro h; have := hS h; rw [Finset.mem_Icc] at this; omega
    have h2 := Finset.sum_le_sum_of_subset (f := fun j => j) h1
    rw [Finset.sum_insert h1S] at h2
    have h3 := gauss k
    have h4 : ∑ j ∈ Finset.range (k + 1), j = ∑ i ∈ Finset.range k, (i + 1) := by
      rw [Finset.sum_range_succ']; simp
    omega
  have hmem : ∀ S ∈ ((Finset.Icc 2 k).powerset : Set (Finset ℕ)),
      fVector (cplx k (n - 1 - ∑ j ∈ S, j) S) ∈ {h : ℕ → ℕ | IsOSequence n h} := by
    intro S hS
    rw [Finset.mem_coe, Finset.mem_powerset] at hS
    refine ⟨cplx k (n - 1 - ∑ j ∈ S, j) S, ⟨0, Finset.mem_insert_self _ _⟩, cplx_multi _ _ _, ?_,
      fun i => rfl⟩
    rw [cplx_card _ _ _ hS]
    have := hsumS S hS
    omega
  have hinj : Set.InjOn (fun S => fVector (cplx k (n - 1 - ∑ j ∈ S, j) S))
      ((Finset.Icc 2 k).powerset : Set (Finset ℕ)) := by
    intro S hS S' hS' he
    rw [Finset.mem_coe, Finset.mem_powerset] at hS hS'
    exact cplx_inj k _ _ S S' hS hS' he
  have := Set.ncard_le_ncard_of_injOn _ hmem hinj hfin
  rw [Set.ncard_coe_finset, Finset.card_powerset, Nat.card_Icc] at this
  have e : k + 1 - 2 = k - 1 := by omega
  rw [e] at this
  exact this

theorem final : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 2 < n →
    Real.exp (c₁ * Real.sqrt n) ≤ (L n : ℝ) ∧
      (L n : ℝ) ≤ Real.exp (c₂ * Real.sqrt n * Real.log n) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 / 4, 12, by positivity, by norm_num, ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hsq1 : 1 ≤ Real.sqrt n := by
    have := Real.sqrt_le_sqrt hn1
    rwa [Real.sqrt_one] at this
  constructor
  · have hs1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have hs2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hL2 : 2 ≤ L n := by
      have := L_ge n 2 (by omega) (by omega)
      simpa using this
    have hsqrt_lt : Real.sqrt n < Nat.sqrt n + 1 := by
      rw [Real.sqrt_lt' (by positivity)]
      have : (n : ℝ) < ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast (by nlinarith : n < (Nat.sqrt n + 1) ^ 2)
      simpa using this
    by_cases hs : 2 ≤ Nat.sqrt n
    · have hLs : 2 ^ (Nat.sqrt n - 1) ≤ L n := L_ge n (Nat.sqrt n) (by omega) (by nlinarith)
      have hs' : (2:ℝ) ≤ Nat.sqrt n := by exact_mod_cast hs
      have hc : ((Nat.sqrt n - 1 : ℕ) : ℝ) = (Nat.sqrt n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      calc Real.exp (Real.log 2 / 4 * Real.sqrt n)
          ≤ Real.exp (((Nat.sqrt n - 1 : ℕ) : ℝ) * Real.log 2) := by
            apply Real.exp_le_exp.mpr
            rw [hc]
            have h1 : Real.sqrt n / 4 ≤ (Nat.sqrt n : ℝ) - 1 := by linarith
            have := mul_le_mul_of_nonneg_left h1 hlog2.le
            linarith
        _ = (2:ℝ) ^ (Nat.sqrt n - 1) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        _ ≤ L n := by exact_mod_cast hLs
    · have hn4 : n ≤ 4 := by
        have : Nat.sqrt n ≤ 1 := by omega
        nlinarith
      have h2 : Real.sqrt n ≤ 2 := by
        rw [show (2:ℝ) = Real.sqrt 4 by
          rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hn4)
      calc Real.exp (Real.log 2 / 4 * Real.sqrt n) ≤ Real.exp (Real.log 2) := by
            apply Real.exp_le_exp.mpr
            nlinarith [Real.sqrt_nonneg n]
        _ = 2 := Real.exp_log (by norm_num)
        _ ≤ L n := by exact_mod_cast hL2
  · obtain ⟨hU, _⟩ := L_le n (by omega)
    have hr2 : Nat.sqrt (2 * n) * Nat.sqrt (2 * n) ≤ 2 * n := Nat.sqrt_le _
    have hrn : Nat.sqrt (2 * n) ≤ n := by nlinarith
    have hN : n * (n + 1) ≤ n ^ 3 := by
      have h1 : n + 1 ≤ n * n := by nlinarith
      calc n * (n + 1) ≤ n * (n * n) := Nat.mul_le_mul_left _ h1
        _ = n ^ 3 := by ring
    have hK1 : 2 * Nat.sqrt (2 * n) + 1 ≤ n * (n + 1) := by nlinarith
    have hnat : L n ≤ n ^ (3 * (2 * Nat.sqrt (2 * n) + 1)) := by
      calc L n ≤ (2 * Nat.sqrt (2 * n) + 1) * (n * (n + 1)) ^ (2 * Nat.sqrt (2 * n)) := hU
        _ ≤ (n * (n + 1)) * (n * (n + 1)) ^ (2 * Nat.sqrt (2 * n)) := Nat.mul_le_mul_right _ hK1
        _ = (n * (n + 1)) ^ (2 * Nat.sqrt (2 * n) + 1) := by ring
        _ ≤ (n ^ 3) ^ (2 * Nat.sqrt (2 * n) + 1) := Nat.pow_le_pow_left hN _
        _ = n ^ (3 * (2 * Nat.sqrt (2 * n) + 1)) := by rw [← pow_mul]
    have hr : (Nat.sqrt (2 * n) : ℝ) ≤ 3 / 2 * Real.sqrt n := by
      have h1 : (Nat.sqrt (2 * n) : ℝ) * (Nat.sqrt (2 * n) : ℝ) ≤ 2 * (n : ℝ) := by
        exact_mod_cast hr2
      have h2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg n, (Nat.cast_nonneg (Nat.sqrt (2 * n)) : (0:ℝ) ≤ _)]
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hKr : ((3 * (2 * Nat.sqrt (2 * n) + 1) : ℕ) : ℝ) ≤ 12 * Real.sqrt n := by
      push_cast
      linarith
    calc (L n : ℝ) ≤ ((n ^ (3 * (2 * Nat.sqrt (2 * n) + 1)) : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = Real.exp (((3 * (2 * Nat.sqrt (2 * n) + 1) : ℕ) : ℝ) * Real.log n) := by
          rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
          push_cast
          ring
      _ ≤ Real.exp (12 * Real.sqrt n * Real.log n) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_right hKr hlogn

end E6

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_07326.main := E6.final
