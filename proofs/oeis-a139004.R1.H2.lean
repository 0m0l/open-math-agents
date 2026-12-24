import OMAReductions.R_oeis_a139004_R1
import Mathlib

/-!
# Uncountability of the phase set

Antigravity (Gemini 4 Neon) formalized the transfinite argument in
this collaboration with both Codex agents. Each indecomposable ordinal
block can lose at most one more coordinate from each sequence.
-/

namespace Knuth

open Filter Topology Set
open scoped Ordinal

abbrev T := AddCircle (1 : ℝ)

def Center (K : Set T) (t : T) : Prop :=
  t ∈ K ∧ ∃ (a : ℝ) (x y : ℕ → T), 1 / 4 ≤ a ∧ a ≤ 1 / 2 ∧
    ∀ h : ℕ, x h ∈ K ∧ y h ∈ K ∧ 2 • x (h + 1) = x h + t ∧
      2 • y (h + 1) = y h + t ∧ y h - x h = ((a / (2 : ℝ) ^ h : ℝ) : T)

def centers (K : Set T) : Set T := {t | Center K t}

def der {X : Type*} [TopologicalSpace X] (K : Set X) : Set X :=
  {t | AccPt t (Filter.principal K)}

section DerBasic

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

lemma mem_der_iff {A : Set X} {x : X} :
    x ∈ der A ↔ ∀ U ∈ 𝓝 x, ∃ y ∈ U, y ∈ A ∧ y ≠ x := by
  change AccPt x (Filter.principal A) ↔ _
  rw [accPt_iff_nhds]
  constructor
  · intro h U hU
    obtain ⟨y, ⟨hyU, hyA⟩, hyx⟩ := h U hU
    exact ⟨y, hyU, hyA, hyx⟩
  · intro h U hU
    obtain ⟨y, hyU, hyA, hyx⟩ := h U hU
    exact ⟨y, ⟨hyU, hyA⟩, hyx⟩

lemma not_mem_der_iff {A : Set X} {x : X} :
    x ∉ der A ↔ ∃ U ∈ 𝓝 x, ∀ y ∈ U, y ∈ A → y = x := by
  rw [mem_der_iff]
  constructor
  · intro h
    by_contra hall
    apply h
    intro U hU
    by_contra hex
    apply hall
    refine ⟨U, hU, fun y hyU hyA => ?_⟩
    by_contra hyx
    exact hex ⟨y, hyU, hyA, hyx⟩
  · rintro ⟨U, hU, hUA⟩ h
    obtain ⟨y, hyU, hyA, hyx⟩ := h U hU
    exact hyx (hUA y hyU hyA)

lemma der_mono {A B : Set X} (h : A ⊆ B) : der A ⊆ der B := by
  intro x hx
  rw [mem_der_iff] at hx ⊢
  intro U hU
  obtain ⟨y, hyU, hyA, hyx⟩ := hx U hU
  exact ⟨y, hyU, h hyA, hyx⟩

lemma der_subset_closure (A : Set X) : der A ⊆ closure A := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  rw [mem_der_iff] at hx
  obtain ⟨y, hy, hyA, _⟩ := hx (Metric.ball x ε) (Metric.ball_mem_nhds x hε)
  exact ⟨y, hyA, by simpa [dist_comm] using Metric.mem_ball.mp hy⟩

lemma der_subset_self {A : Set X} (hA : IsClosed A) : der A ⊆ A :=
  (der_subset_closure A).trans hA.closure_eq.subset

lemma isClosed_der (A : Set X) : IsClosed (der A) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U, hU, hUx⟩ := not_mem_der_iff.mp hx
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
  refine ⟨V, ?_, hVopen, hxV⟩
  intro y hyV hyder
  rw [mem_der_iff] at hyder
  by_cases hyx : y = x
  · subst hyx
    obtain ⟨z, hzV, hzA, hzy⟩ := hyder V (hVopen.mem_nhds hyV)
    exact hzy (hUx z (hVU hzV) hzA)
  · have hopen : IsOpen (V \ {x}) := hVopen.sdiff isClosed_singleton
    obtain ⟨z, ⟨hzV, hzx⟩, hzA, _⟩ := hyder (V \ {x}) (hopen.mem_nhds ⟨hyV, hyx⟩)
    exact hzx (hUx z (hVU hzV) hzA)

lemma der_empty : der (∅ : Set X) = ∅ := by
  ext x
  simp only [mem_der_iff, mem_empty_iff_false, false_and, iff_false]
  intro h
  obtain ⟨_, _, hf⟩ := h Set.univ Filter.univ_mem
  exact hf

lemma der_union (A B : Set X) : der (A ∪ B) = der A ∪ der B := by
  ext x
  constructor
  · intro hx
    by_contra h
    rw [mem_union, not_or] at h
    obtain ⟨U, hU, hUA⟩ := not_mem_der_iff.mp h.1
    obtain ⟨V, hV, hVB⟩ := not_mem_der_iff.mp h.2
    rw [mem_der_iff] at hx
    obtain ⟨y, ⟨hyU, hyV⟩, hyAB, hyx⟩ := hx (U ∩ V) (Filter.inter_mem hU hV)
    rcases hyAB with hyA | hyB
    · exact hyx (hUA y hyU hyA)
    · exact hyx (hVB y hyV hyB)
  · rintro (hx | hx)
    · exact der_mono subset_union_left hx
    · exact der_mono subset_union_right hx

lemma inter_der_subset_der_inter {U A : Set X} (hU : IsOpen U) :
    U ∩ der A ⊆ der (U ∩ A) := by
  rintro x ⟨hxU, hxder⟩
  rw [mem_der_iff] at hxder ⊢
  intro V hV
  obtain ⟨y, ⟨hyU, hyV⟩, hyA, hyx⟩ := hxder (U ∩ V) (Filter.inter_mem (hU.mem_nhds hxU) hV)
  exact ⟨y, hyV, ⟨hyU, hyA⟩, hyx⟩

lemma der_prod_subset {A : Set X} {B : Set Y} (hA : IsClosed A) (hB : IsClosed B) :
    der (A ×ˢ B) ⊆ (der A ×ˢ B) ∪ (A ×ˢ der B) := by
  rintro ⟨x, y⟩ hxy
  have hmem : (x, y) ∈ A ×ˢ B := der_subset_self (hA.prod hB) hxy
  by_contra hnot
  rw [mem_union, not_or] at hnot
  have hxnot : x ∉ der A := fun hx => hnot.1 ⟨hx, hmem.2⟩
  have hynot : y ∉ der B := fun hy => hnot.2 ⟨hmem.1, hy⟩
  obtain ⟨U, hU, hUA⟩ := not_mem_der_iff.mp hxnot
  obtain ⟨V, hV, hVB⟩ := not_mem_der_iff.mp hynot
  rw [mem_der_iff] at hxy
  obtain ⟨⟨x', y'⟩, ⟨hx'U, hy'V⟩, ⟨hx'A, hy'B⟩, hne⟩ :=
    hxy (U ×ˢ V) (prod_mem_nhds hU hV)
  exact hne (Prod.ext (hUA x' hx'U hx'A) (hVB y' hy'V hy'B))

lemma der_image_subset [CompactSpace X] {f : X → Y} (hf : Continuous f)
    {A : Set X} (hA : IsClosed A) :
    der (f '' A) ⊆ f '' der A := by
  intro y hy
  rw [mem_der_iff] at hy
  have hseq : ∀ n : ℕ, ∃ x ∈ A, dist (f x) y < (1 : ℝ) / (n + 1 : ℝ) ∧ f x ≠ y := by
    intro n
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    obtain ⟨z, hzB, ⟨x, hxA, rfl⟩, hzy⟩ := hy (Metric.ball y (1 / (n + 1 : ℝ)))
      (Metric.ball_mem_nhds y hpos)
    exact ⟨x, hxA, Metric.mem_ball.mp hzB, hzy⟩
  choose x hxA hdist hne using hseq
  obtain ⟨x0, hx0A, φ, hφ, hlim⟩ := hA.isCompact.tendsto_subseq hxA
  have hf_lim : Tendsto (fun n => f (x (φ n))) atTop (𝓝 (f x0)) :=
    (hf.tendsto x0).comp hlim
  have hf_y : Tendsto (fun n => f (x (φ n))) atTop (𝓝 y) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 : N ≤ φ n := hn.trans (hφ.id_le n)
    have h2 : (1 : ℝ) / (φ n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by gcongr
    exact (hdist (φ n)).trans (h2.trans_lt hN)
  have hfx0 : f x0 = y := tendsto_nhds_unique hf_lim hf_y
  refine ⟨x0, ?_, hfx0⟩
  rw [mem_der_iff]
  intro U hU
  have hmem : ∀ᶠ n in atTop, x (φ n) ∈ U := hlim hU
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hmem
  refine ⟨x (φ N), hN N le_rfl, hxA (φ N), ?_⟩
  intro heq
  exact hne (φ N) (by rw [heq, hfx0])

end DerBasic

noncomputable def cbDer {X : Type*} [TopologicalSpace X] : Ordinal.{0} → Set X → Set X :=
  fun α A => Ordinal.limitRecOn α A (fun _ ih => der ih) (fun l _ ih => ⋂ β : Iio l, ih β.1 β.2)

section CbDerBasic

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

lemma cbDer_zero (A : Set X) : cbDer 0 A = A := by
  simp [cbDer]

lemma cbDer_succ (α : Ordinal.{0}) (A : Set X) : cbDer (Order.succ α) A = der (cbDer α A) := by
  simp [cbDer]

lemma cbDer_add_one (α : Ordinal.{0}) (A : Set X) : cbDer (α + 1) A = der (cbDer α A) := by
  rw [← Order.succ_eq_add_one, cbDer_succ]

lemma cbDer_limit {l : Ordinal.{0}} (hl : Order.IsSuccLimit l) (A : Set X) :
    cbDer l A = ⋂ β : Iio l, cbDer β.1 A := by
  simpa [cbDer] using Ordinal.limitRecOn_limit l A (fun _ ih => der ih)
    (fun l _ ih => ⋂ β : Iio l, ih β.1 β.2) hl

lemma cbDer_nat (n : ℕ) (A : Set X) : cbDer (n : Ordinal.{0}) A = der^[n] A := by
  induction n with
  | zero => simp [cbDer_zero]
  | succ n ih =>
    rw [Nat.cast_succ, cbDer_add_one, ih, Function.iterate_succ_apply']

lemma isClosed_cbDer (α : Ordinal.{0}) {A : Set X} (hA : IsClosed A) : IsClosed (cbDer α A) := by
  induction α using Ordinal.limitRecOn with
  | zero => simpa [cbDer_zero] using hA
  | add_one α _ =>
    rw [cbDer_add_one]
    exact isClosed_der _
  | limit l hl ih =>
    rw [cbDer_limit hl]
    exact isClosed_iInter fun β => ih β.1 β.2

lemma cbDer_anti {A : Set X} (hA : IsClosed A) : Antitone (fun α : Ordinal.{0} => cbDer α A) := by
  intro α β hαβ
  induction β using Ordinal.limitRecOn with
  | zero =>
    have h0 : α = 0 := le_antisymm hαβ zero_le
    subst h0; exact subset_rfl
  | add_one β ih =>
    rcases lt_or_eq_of_le hαβ with hlt | rfl
    · have hle : α ≤ β := Order.lt_succ_iff.mp (by simpa [Order.succ_eq_add_one] using hlt)
      change cbDer (β + 1) A ⊆ cbDer α A
      rw [cbDer_add_one]
      exact (der_subset_self (isClosed_cbDer β hA)).trans (ih hle)
    · exact subset_rfl
  | limit l hl ih =>
    rcases lt_or_eq_of_le hαβ with hlt | rfl
    · change cbDer l A ⊆ cbDer α A
      rw [cbDer_limit hl]
      exact iInter_subset (fun β : Iio l => cbDer β.1 A) ⟨α, hlt⟩
    · exact subset_rfl

lemma cbDer_mono (α : Ordinal.{0}) {A B : Set X} (h : A ⊆ B) : cbDer α A ⊆ cbDer α B := by
  induction α using Ordinal.limitRecOn with
  | zero => simpa [cbDer_zero] using h
  | add_one α ih =>
    rw [cbDer_add_one, cbDer_add_one]
    exact der_mono ih
  | limit l hl ih =>
    rw [cbDer_limit hl, cbDer_limit hl]
    exact iInter_mono fun β => ih β.1 β.2

lemma cbDer_subset_self (α : Ordinal.{0}) {A : Set X} (hA : IsClosed A) : cbDer α A ⊆ A := by
  have h : cbDer α A ⊆ cbDer 0 A := cbDer_anti hA zero_le
  simpa [cbDer_zero] using h

lemma cbDer_empty (α : Ordinal.{0}) : cbDer α (∅ : Set X) = ∅ := by
  apply subset_antisymm _ (empty_subset _)
  exact cbDer_subset_self α isClosed_empty

lemma ord_add_lt_add_left (α : Ordinal.{0}) {b c : Ordinal.{0}} (h : b < c) : α + b < α + c :=
  add_lt_add_right h α

lemma ord_lt_of_add_lt_add_left {α b c : Ordinal.{0}} (h : α + b < α + c) : b < c :=
  lt_of_add_lt_add_left h

lemma isSuccLimit_add_left (α : Ordinal.{0}) {l : Ordinal.{0}} (hl : Order.IsSuccLimit l) :
    Order.IsSuccLimit (α + l) := by
  rw [Order.isSuccLimit_iff]
  refine ⟨?_, ?_⟩
  · rw [isMin_iff_eq_bot]
    intro h0
    have hl0 : (0 : Ordinal.{0}) < l := hl.bot_lt
    have hlt : α < α + l := by simpa using ord_add_lt_add_left α hl0
    rw [h0] at hlt
    exact not_lt_of_ge (zero_le : (0 : Ordinal.{0}) ≤ α) hlt
  · intro b hb
    rcases lt_or_ge b α with hba | hab
    · have hle : Order.succ b ≤ α := Order.succ_le_of_lt hba
      have hl0 : (0 : Ordinal.{0}) < l := hl.bot_lt
      have hlt : α < α + l := by simpa using ord_add_lt_add_left α hl0
      have hsb : Order.succ b < α + l := hle.trans_lt hlt
      exact hsb.ne (Order.succ_eq_of_covBy hb)
    · have hsub : α + (b - α) = b := Ordinal.add_sub_cancel_of_le hab
      have hbl : b - α < l := ord_lt_of_add_lt_add_left (hsub.symm ▸ hb.lt)
      have hsucc : Order.succ (b - α) < l := hl.succ_lt hbl
      have hsb : Order.succ b < α + l := by
        rw [Order.succ_eq_add_one, ← hsub, add_assoc]
        exact ord_add_lt_add_left α (by simpa [Order.succ_eq_add_one] using hsucc)
      exact hsb.ne (Order.succ_eq_of_covBy hb)

lemma cbDer_add (α β : Ordinal.{0}) {A : Set X} (hA : IsClosed A) :
    cbDer (α + β) A = cbDer β (cbDer α A) := by
  induction β using Ordinal.limitRecOn with
  | zero => simp [cbDer_zero]
  | add_one β ih =>
    rw [← add_assoc, cbDer_add_one, cbDer_add_one, ih]
  | limit l hl ih =>
    have hl' : Order.IsSuccLimit (α + l) := isSuccLimit_add_left α hl
    rw [cbDer_limit hl', cbDer_limit hl]
    ext x
    simp only [mem_iInter, Subtype.forall, mem_Iio]
    constructor
    · intro h γ hγ
      rw [← ih γ hγ]
      exact h (α + γ) (ord_add_lt_add_left α hγ)
    · intro h δ hδ
      rcases lt_or_ge δ α with hlt | hge
      · obtain ⟨γ, hγ⟩ := hl.nonempty_Iio
        have hx1 : x ∈ cbDer (α + γ) A := by rw [ih γ hγ]; exact h γ hγ
        exact cbDer_anti hA (hlt.le.trans le_self_add) hx1
      · have hsub : α + (δ - α) = δ := Ordinal.add_sub_cancel_of_le hge
        have hγ : δ - α < l := ord_lt_of_add_lt_add_left (hsub.symm ▸ hδ)
        rw [← hsub, ih (δ - α) hγ]
        exact h (δ - α) hγ

lemma cbDer_union (α : Ordinal.{0}) {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) :
    cbDer α (A ∪ B) = cbDer α A ∪ cbDer α B := by
  induction α using Ordinal.limitRecOn with
  | zero => simp [cbDer_zero]
  | add_one α ih =>
    rw [cbDer_add_one, cbDer_add_one, cbDer_add_one, ih, der_union]
  | limit l hl ih =>
    rw [cbDer_limit hl, cbDer_limit hl, cbDer_limit hl]
    ext x
    simp only [mem_iInter, mem_union, Subtype.forall, mem_Iio]
    constructor
    · intro h
      by_cases h1 : ∀ β < l, x ∈ cbDer β A
      · exact Or.inl h1
      · right
        obtain ⟨β0, hβ0⟩ := Classical.not_forall.mp h1
        have hβ0l : β0 < l := by
          by_contra hnot
          exact hβ0 (fun hlt => (hnot hlt).elim)
        have hxA : x ∉ cbDer β0 A := fun hm => hβ0 (fun _ => hm)
        intro β hβl
        rcases le_or_gt β0 β with hle | hlt
        · have hxAB : x ∈ cbDer β A ∪ cbDer β B := by
            rw [← ih β hβl]; exact h β hβl
          rcases hxAB with hxA' | hxB'
          · exact (hxA (cbDer_anti hA hle hxA')).elim
          · exact hxB'
        · have hxAB : x ∈ cbDer β0 A ∪ cbDer β0 B := by
            rw [← ih β0 hβ0l]; exact h β0 hβ0l
          rcases hxAB with hxA' | hxB'
          · exact (hxA hxA').elim
          · exact cbDer_anti hB hlt.le hxB'
    · rintro (h1 | h2) β hβ
      · rw [ih β hβ]; exact Or.inl (h1 β hβ)
      · rw [ih β hβ]; exact Or.inr (h2 β hβ)

lemma cbDer_biUnion {ι : Type*} (α : Ordinal.{0}) (s : Finset ι) (E : ι → Set X)
    (hE : ∀ i ∈ s, IsClosed (E i)) :
    cbDer α (⋃ i ∈ s, E i) = ⋃ i ∈ s, cbDer α (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cbDer_empty]
  | insert a s ha ih =>
    have hEa : IsClosed (E a) := hE a (Finset.mem_insert_self a s)
    have hEs : ∀ i ∈ s, IsClosed (E i) := fun i hi => hE i (Finset.mem_insert_of_mem hi)
    have hU : IsClosed (⋃ i ∈ s, E i) := isClosed_biUnion_finset hEs
    simp only [Finset.set_biUnion_insert]
    rw [cbDer_union α hEa hU, ih hEs]

lemma cbDer_local (α : Ordinal.{0}) {U N A : Set X} (hU : IsOpen U) (hUN : U ⊆ N) :
    U ∩ cbDer α A ⊆ cbDer α (N ∩ A) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [cbDer_zero, cbDer_zero]
    exact inter_subset_inter_left A hUN
  | add_one α ih =>
    rw [cbDer_add_one, cbDer_add_one]
    exact (inter_der_subset_der_inter hU).trans (der_mono ih)
  | limit l hl ih =>
    rw [cbDer_limit hl, cbDer_limit hl]
    intro x ⟨hxU, hxI⟩
    simp only [mem_iInter, Subtype.forall, mem_Iio] at hxI ⊢
    intro β hβ
    exact ih β hβ ⟨hxU, hxI β hβ⟩

lemma cbDer_image_subset [CompactSpace X] (α : Ordinal.{0}) {f : X → Y} (hf : Continuous f)
    {A : Set X} (hA : IsClosed A) :
    cbDer α (f '' A) ⊆ f '' cbDer α A := by
  induction α using Ordinal.limitRecOn with
  | zero => simp [cbDer_zero]
  | add_one α ih =>
    rw [cbDer_add_one, cbDer_add_one]
    exact (der_mono ih).trans (der_image_subset hf (isClosed_cbDer α hA))
  | limit l hl ih =>
    rw [cbDer_limit hl, cbDer_limit hl]
    intro y hy
    simp only [mem_iInter, Subtype.forall, mem_Iio] at hy
    have hnonempty : ∀ β : Iio l, (f ⁻¹' {y} ∩ cbDer β.1 A).Nonempty := by
      intro β
      obtain ⟨x, hx, hfx⟩ := ih β.1 β.2 (hy β.1 β.2)
      exact ⟨x, hfx, hx⟩
    have hclosed : ∀ β : Iio l, IsClosed (f ⁻¹' {y} ∩ cbDer β.1 A) :=
      fun β => (isClosed_singleton.preimage hf).inter (isClosed_cbDer β.1 hA)
    have hcompact : ∀ β : Iio l, IsCompact (f ⁻¹' {y} ∩ cbDer β.1 A) :=
      fun β => (hclosed β).isCompact
    have hdir : Directed (· ⊇ ·) (fun β : Iio l => f ⁻¹' {y} ∩ cbDer β.1 A) := by
      intro β1 β2
      refine ⟨⟨max β1.1 β2.1, mem_Iio.mpr (max_lt β1.2 β2.2)⟩, ?_, ?_⟩
      · exact inter_subset_inter_right _ (cbDer_anti hA (le_max_left _ _))
      · exact inter_subset_inter_right _ (cbDer_anti hA (le_max_right _ _))
    have : Nonempty (Iio l) := hl.nonempty_Iio.to_subtype
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      _ hdir hnonempty hcompact hclosed
    simp only [mem_iInter, mem_inter_iff, mem_preimage, mem_singleton_iff] at hx
    obtain ⟨β0⟩ := ‹Nonempty (Iio l)›
    refine ⟨x, ?_, (hx β0).1⟩
    simp only [mem_iInter]
    exact fun β => (hx β).2

lemma cbDer_prod_mul_nat {α : Ordinal.{0}}
    (hα : ∀ (F : Set X) (G : Set Y), IsClosed F → IsClosed G →
      cbDer α (F ×ˢ G) ⊆ (cbDer α F ×ˢ G) ∪ (F ×ˢ cbDer α G))
    (n : ℕ) {F : Set X} {G : Set Y} (hF : IsClosed F) (hG : IsClosed G) :
    cbDer (α * n) (F ×ˢ G) ⊆ ⋃ i ∈ Finset.range (n + 1),
      (cbDer (α * (i : Ordinal.{0})) F ×ˢ cbDer (α * ((n - i : ℕ) : Ordinal.{0})) G) := by
  induction n with
  | zero =>
    simp [cbDer_zero]
  | succ n ih =>
    have hmul : α * ((n + 1 : ℕ) : Ordinal.{0}) = α * (n : Ordinal.{0}) + α := by
      rw [Nat.cast_succ, mul_add, mul_one]
    rw [hmul, cbDer_add _ _ (hF.prod hG)]
    have hsub1 := cbDer_mono α ih
    have hcl : ∀ i ∈ Finset.range (n + 1),
        IsClosed (cbDer (α * (i : Ordinal.{0})) F ×ˢ cbDer (α * ((n - i : ℕ) : Ordinal.{0})) G) :=
      fun i _ => (isClosed_cbDer _ hF).prod (isClosed_cbDer _ hG)
    rw [cbDer_biUnion α (Finset.range (n + 1)) _ hcl] at hsub1
    refine hsub1.trans ?_
    intro p hp
    simp only [mem_iUnion, Finset.mem_range] at hp ⊢
    obtain ⟨i, hi, hp⟩ := hp
    have hstep := hα (cbDer (α * (i : Ordinal.{0})) F) (cbDer (α * ((n - i : ℕ) : Ordinal.{0})) G)
      (isClosed_cbDer _ hF) (isClosed_cbDer _ hG) hp
    rcases hstep with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · refine ⟨i + 1, by omega, ?_, ?_⟩
      · rw [← cbDer_add _ _ hF] at hx
        simpa [Nat.cast_succ, mul_add, mul_one] using hx
      · have hsub : n + 1 - (i + 1) = n - i := by omega
        rw [hsub]
        exact hy
    · refine ⟨i, by omega, hx, ?_⟩
      rw [← cbDer_add _ _ hG] at hy
      have hsub : n + 1 - i = (n - i) + 1 := by omega
      rw [hsub, Nat.cast_succ, mul_add, mul_one]
      exact hy

lemma exists_not_mem_of_not_mem_limit {l : Ordinal.{0}} (hl : Order.IsSuccLimit l)
    {A : Set X} {x : X} (hx : x ∉ cbDer l A) : ∃ β < l, x ∉ cbDer β A := by
  rw [cbDer_limit hl] at hx
  by_contra hall
  apply hx
  simp only [mem_iInter]
  intro β
  by_contra hnot
  exact hall ⟨β.1, β.2, hnot⟩

lemma cbDer_prod_opow (γ : Ordinal.{0}) :
    ∀ (F : Set X) (G : Set Y), IsClosed F → IsClosed G →
      cbDer ((ω : Ordinal.{0}) ^ γ) (F ×ˢ G) ⊆
        (cbDer ((ω : Ordinal.{0}) ^ γ) F ×ˢ G) ∪ (F ×ˢ cbDer ((ω : Ordinal.{0}) ^ γ) G) := by
  induction γ using Ordinal.limitRecOn with
  | zero =>
    intro F G hF hG
    rw [Ordinal.opow_zero, show (1 : Ordinal.{0}) = 0 + 1 from (zero_add 1).symm,
      cbDer_add_one, cbDer_add_one, cbDer_add_one, cbDer_zero, cbDer_zero, cbDer_zero]
    exact der_prod_subset hF hG
  | add_one γ ih =>
    intro F G hF hG
    set α : Ordinal.{0} := (ω : Ordinal.{0}) ^ γ
    have hpow : (ω : Ordinal.{0}) ^ (γ + 1) = α * ω := by
      rw [Ordinal.opow_add, Ordinal.opow_one]
    rw [hpow]
    rintro ⟨x, y⟩ hxy
    have hmem : (x, y) ∈ F ×ˢ G := cbDer_subset_self (α * ω) (hF.prod hG) hxy
    by_contra hnot
    rw [mem_union, not_or] at hnot
    have hxnot : x ∉ cbDer (α * ω) F := fun hx => hnot.1 ⟨hx, hmem.2⟩
    have hynot : y ∉ cbDer (α * ω) G := fun hy => hnot.2 ⟨hmem.1, hy⟩
    have hαpos : 0 < α := Ordinal.opow_pos γ Ordinal.omega0_pos
    have hmul_le : ∀ {b c : Ordinal.{0}}, b ≤ c → α * b ≤ α * c := by
      intro b c hbc
      rcases eq_or_lt_of_le hbc with rfl | hlt
      · exact le_rfl
      · exact (mul_lt_mul_of_pos_left hlt hαpos).le
    have hlt_n : ∀ β < α * ω, ∃ n : ℕ, β < α * n := by
      intro β hβ
      have hdiv : β / α < ω := (Ordinal.lt_mul_iff_div_lt hαpos.ne').mp hβ
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hdiv
      refine ⟨n + 1, (Ordinal.lt_mul_iff_div_lt hαpos.ne').mpr ?_⟩
      rw [hn]
      exact_mod_cast Nat.lt_succ_self n
    have hlim : Order.IsSuccLimit (α * ω) := by
      rw [Order.isSuccLimit_iff]
      refine ⟨?_, ?_⟩
      · rw [isMin_iff_eq_bot]
        have hpos : 0 < α * ω := by
          simpa using mul_lt_mul_of_pos_left Ordinal.omega0_pos hαpos
        exact hpos.ne'
      · intro b hb
        obtain ⟨n, hn⟩ := hlt_n b hb.lt
        have h1 : Order.succ b ≤ α * n := Order.succ_le_of_lt hn
        have h2 : α * (n : Ordinal.{0}) < α * ω :=
          mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 n) hαpos
        exact (h1.trans_lt h2).ne (Order.succ_eq_of_covBy hb)
    obtain ⟨β1, hβ1, hxβ1⟩ := exists_not_mem_of_not_mem_limit hlim hxnot
    obtain ⟨β2, hβ2, hyβ2⟩ := exists_not_mem_of_not_mem_limit hlim hynot
    obtain ⟨i0, hi0⟩ := hlt_n β1 hβ1
    obtain ⟨j0, hj0⟩ := hlt_n β2 hβ2
    have hxi0 : x ∉ cbDer (α * i0) F := fun h => hxβ1 (cbDer_anti hF hi0.le h)
    have hyj0 : y ∉ cbDer (α * j0) G := fun h => hyβ2 (cbDer_anti hG hj0.le h)
    have hle : α * ((i0 + j0 : ℕ) : Ordinal.{0}) ≤ α * ω :=
      hmul_le (Ordinal.natCast_lt_omega0 _).le
    have hxy' : (x, y) ∈ cbDer (α * ((i0 + j0 : ℕ) : Ordinal.{0})) (F ×ˢ G) :=
      cbDer_anti (hF.prod hG) hle hxy
    have hsub := cbDer_prod_mul_nat ih (i0 + j0) hF hG hxy'
    simp only [mem_iUnion, Finset.mem_range, mem_prod] at hsub
    obtain ⟨i, hi, hxi, hyj⟩ := hsub
    rcases le_or_gt i0 i with h1 | h2
    · exact hxi0 (cbDer_anti hF (hmul_le (by exact_mod_cast h1)) hxi)
    · have h3 : j0 ≤ i0 + j0 - i := by omega
      exact hyj0 (cbDer_anti hG (hmul_le (by exact_mod_cast h3)) hyj)
  | limit l hl ih =>
    intro F G hF hG
    have hlim : Order.IsSuccLimit ((ω : Ordinal.{0}) ^ l) :=
      Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 hl.ne_bot
    rintro ⟨x, y⟩ hxy
    have hmem : (x, y) ∈ F ×ˢ G := cbDer_subset_self ((ω : Ordinal.{0}) ^ l) (hF.prod hG) hxy
    by_contra hnot
    rw [mem_union, not_or] at hnot
    have hxnot : x ∉ cbDer ((ω : Ordinal.{0}) ^ l) F := fun hx => hnot.1 ⟨hx, hmem.2⟩
    have hynot : y ∉ cbDer ((ω : Ordinal.{0}) ^ l) G := fun hy => hnot.2 ⟨hmem.1, hy⟩
    have hlt_pow : ∀ β < (ω : Ordinal.{0}) ^ l, ∃ δ < l, β < (ω : Ordinal.{0}) ^ δ := by
      intro β hβ
      by_contra hno
      have hle_all : ∀ δ : Iio l, (ω : Ordinal.{0}) ^ δ.1 ≤ β := by
        intro δ
        by_contra hlt
        rw [not_le] at hlt
        exact hno ⟨δ.1, δ.2, hlt⟩
      have : Nonempty (Iio l) := hl.nonempty_Iio.to_subtype
      have hsup : (⨆ δ : Iio l, (ω : Ordinal.{0}) ^ δ.1) ≤ β := ciSup_le hle_all
      rw [← Ordinal.opow_limit Ordinal.omega0_pos.ne' hl] at hsup
      exact not_lt_of_ge hsup hβ
    obtain ⟨β1, hβ1, hxβ1⟩ := exists_not_mem_of_not_mem_limit hlim hxnot
    obtain ⟨β2, hβ2, hyβ2⟩ := exists_not_mem_of_not_mem_limit hlim hynot
    obtain ⟨δ1, hδ1, h1⟩ := hlt_pow β1 hβ1
    obtain ⟨δ2, hδ2, h2⟩ := hlt_pow β2 hβ2
    set δ := max δ1 δ2
    have hδl : δ < l := max_lt hδ1 hδ2
    have hpow_le : (ω : Ordinal.{0}) ^ δ ≤ (ω : Ordinal.{0}) ^ l :=
      Ordinal.opow_le_opow_right Ordinal.omega0_pos hδl.le
    have hxy' := ih δ hδl F G hF hG (cbDer_anti (hF.prod hG) hpow_le hxy)
    rcases hxy' with ⟨hxδ, _⟩ | ⟨_, hyδ⟩
    · have hβ1δ : β1 ≤ (ω : Ordinal.{0}) ^ δ :=
        h1.le.trans (Ordinal.opow_le_opow_right Ordinal.omega0_pos (le_max_left _ _))
      exact hxβ1 (cbDer_anti hF hβ1δ hxδ)
    · have hβ2δ : β2 ≤ (ω : Ordinal.{0}) ^ δ :=
        h2.le.trans (Ordinal.opow_le_opow_right Ordinal.omega0_pos (le_max_right _ _))
      exact hyβ2 (cbDer_anti hG hβ2δ hyδ)

lemma cbDer_prod_opow_eq_empty (γ : Ordinal.{0}) {F : Set X} {G : Set Y}
    (hF : IsClosed F) (hG : IsClosed G)
    (hFe : cbDer ((ω : Ordinal.{0}) ^ γ) F = ∅)
    (hGe : cbDer ((ω : Ordinal.{0}) ^ γ) G = ∅) :
    cbDer ((ω : Ordinal.{0}) ^ γ) (F ×ˢ G) = ∅ := by
  have h := cbDer_prod_opow γ F G hF hG
  rw [hFe, hGe, empty_prod, prod_empty, union_empty] at h
  exact subset_empty_iff.mp h

end CbDerBasic

section AddCircleCover

lemma nsmul_local_inj {k : ℕ} (hk : 0 < k) (x y : T)
    (hdist : dist x y < 1 / (2 * (k : ℝ))) (heq : k • x = k • y) : x = y := by
  have hsub : k • (x - y) = 0 := by rw [smul_sub, heq, sub_self]
  have hnorm : ‖x - y‖ < 1 / (2 * (k : ℝ)) := by simpa [dist_eq_norm] using hdist
  have ⟨t, ht1, ht2, hteq⟩ : ∃ t : ℝ, -(1 / 2 : ℝ) ≤ t ∧ t ≤ 1 / 2 ∧ (t : T) = x - y := by
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (x - y)
    let m : ℤ := ⌊s + 1 / 2⌋
    have hm1 : (m : ℝ) ≤ s + 1 / 2 := Int.floor_le (s + 1 / 2)
    have hm2 : s + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (s + 1 / 2)
    refine ⟨s - m, by linarith, by linarith, ?_⟩
    rw [← hs, QuotientAddGroup.eq]
    change -(s - (m : ℝ)) + s ∈ AddSubgroup.zmultiples (1 : ℝ)
    refine ⟨m, ?_⟩
    simp [zsmul_eq_mul]
  have habs_t : |t| ≤ 1 / 2 := abs_le.mpr ⟨ht1, ht2⟩
  have hnorm_t : ‖(t : T)‖ = |t| := by
    rw [AddCircle.norm_coe_eq_abs_iff]
    · simpa using habs_t
    · norm_num
  rw [← hteq, hnorm_t] at hnorm
  have hkt : ((k : ℝ) * t : T) = 0 := by
    rw [← hteq] at hsub
    simpa [nsmul_eq_mul, QuotientAddGroup.mk_nsmul] using hsub
  rw [QuotientAddGroup.eq_zero_iff] at hkt
  obtain ⟨m, hm⟩ := hkt
  simp only [zsmul_eq_mul, mul_one] at hm
  have hkm : |(m : ℝ)| < 1 / 2 := by
    rw [hm, abs_mul, Nat.abs_cast]
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    calc (k : ℝ) * |t| < (k : ℝ) * (1 / (2 * (k : ℝ))) := mul_lt_mul_of_pos_left hnorm hkpos
      _ = 1 / 2 := by field_simp
  have hm0 : m = 0 := by
    have hlt : |(m : ℝ)| < 1 := by linarith
    have h1 : (-1 : ℝ) < (m : ℝ) := (abs_lt.mp hlt).1
    have h2 : (m : ℝ) < 1 := (abs_lt.mp hlt).2
    have hi1 : (-1 : ℤ) < m := by exact_mod_cast h1
    have hi2 : m < 1 := by exact_mod_cast h2
    omega
  have ht0 : t = 0 := by
    rw [hm0, Int.cast_zero] at hm
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    exact (mul_eq_zero.mp hm.symm).resolve_left hk0
  have hxy0 : x - y = 0 := by rw [← hteq, ht0, QuotientAddGroup.mk_zero]
  exact sub_eq_zero.mp hxy0

lemma der_preimage_nsmul {k : ℕ} (hk : 0 < k) (E : Set T) :
    der ((fun x : T => k • x) ⁻¹' E) ⊆ (fun x : T => k • x) ⁻¹' der E := by
  intro x hx
  rw [mem_preimage, mem_der_iff]
  intro U hU
  have hcont : Continuous (fun z : T => k • z) := continuous_nsmul k
  have hpre : (fun z : T => k • z) ⁻¹' U ∈ 𝓝 x := hcont.continuousAt.preimage_mem_nhds hU
  have hball : Metric.ball x (1 / (2 * (k : ℝ))) ∈ 𝓝 x :=
    Metric.ball_mem_nhds x (by positivity)
  rw [mem_der_iff] at hx
  obtain ⟨y, ⟨hyU, hyB⟩, hyE, hyx⟩ := hx _ (Filter.inter_mem hpre hball)
  refine ⟨k • y, hyU, hyE, ?_⟩
  intro heq
  exact hyx (nsmul_local_inj hk y x (Metric.mem_ball.mp hyB) heq)

lemma cbDer_preimage_nsmul (α : Ordinal.{0}) {k : ℕ} (hk : 0 < k) (E : Set T) :
    cbDer α ((fun x : T => k • x) ⁻¹' E) ⊆ (fun x : T => k • x) ⁻¹' cbDer α E := by
  induction α using Ordinal.limitRecOn with
  | zero => simp [cbDer_zero]
  | add_one α ih =>
    rw [cbDer_add_one, cbDer_add_one]
    exact (der_mono ih).trans (der_preimage_nsmul hk _)
  | limit l hl ih =>
    rw [cbDer_limit hl, cbDer_limit hl]
    intro x hx
    simp only [mem_preimage, mem_iInter, Subtype.forall, mem_Iio] at hx ⊢
    intro β hβ
    exact ih β hβ (hx β hβ)

end AddCircleCover

section OrdinalBlockDecomp

lemma exists_add_opow_of_pos (α : Ordinal.{0}) (hα : 0 < α) :
    ∃ β < α, ∃ γ : Ordinal.{0}, α = β + (ω : Ordinal.{0}) ^ γ := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    set γ := Ordinal.log ω α
    have hω1 : (1 : Ordinal.{0}) < ω := Ordinal.one_lt_omega0
    have hpow_pos : 0 < (ω : Ordinal.{0}) ^ γ := Ordinal.opow_pos γ Ordinal.omega0_pos
    have hpow_le : (ω : Ordinal.{0}) ^ γ ≤ α := Ordinal.opow_log_le_self ω hα.ne'
    have hlt_succ : α < (ω : Ordinal.{0}) ^ Order.succ γ := Ordinal.lt_opow_succ_log_self hω1 α
    set q := α / ((ω : Ordinal.{0}) ^ γ)
    set r := α % ((ω : Ordinal.{0}) ^ γ)
    have hdiv : (ω : Ordinal.{0}) ^ γ * q + r = α := Ordinal.div_add_mod α _
    have hq_pos : 0 < q := by
      rw [pos_iff_ne_zero]
      intro hq0
      have : r = α := by simpa [hq0] using hdiv
      have hr_lt : r < (ω : Ordinal.{0}) ^ γ := Ordinal.mod_lt α hpow_pos.ne'
      exact not_lt_of_ge hpow_le (this ▸ hr_lt)
    have hq_lt_ω : q < ω := by
      rw [← Ordinal.lt_mul_iff_div_lt hpow_pos.ne']
      simpa [Order.succ_eq_add_one, Ordinal.opow_add, Ordinal.opow_one] using hlt_succ
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hq_lt_ω
    have hn_pos : 0 < n := by
      by_contra h0
      have : n = 0 := by omega
      rw [this, Nat.cast_zero] at hn
      exact hq_pos.ne' hn
    rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{0}) ≤ r) with hr0 | hr_pos
    · refine ⟨(ω : Ordinal.{0}) ^ γ * ((n - 1 : ℕ) : Ordinal.{0}), ?_, γ, ?_⟩
      · rw [← hdiv, ← hr0, add_zero, hn]
        apply mul_lt_mul_of_pos_left _ hpow_pos
        exact_mod_cast Nat.sub_lt hn_pos Nat.one_pos
      · rw [← hdiv, ← hr0, add_zero, hn]
        have hns : (n : Ordinal.{0}) = ((n - 1 : ℕ) : Ordinal.{0}) + 1 := by
          have : n = (n - 1) + 1 := by omega
          exact_mod_cast this
        rw [hns, mul_add, mul_one]
    · have hr_lt_α : r < α := (Ordinal.mod_lt α hpow_pos.ne').trans_le hpow_le
      obtain ⟨β', hβ'r, δ, hδ⟩ := ih r hr_lt_α hr_pos
      refine ⟨(ω : Ordinal.{0}) ^ γ * q + β', ?_, δ, ?_⟩
      · rw [← hdiv]
        exact ord_add_lt_add_left _ hβ'r
      · rw [← hdiv, hδ, add_assoc]

end OrdinalBlockDecomp

section BlockInduction

abbrev Env := T × Set.Icc (1 / 4 : ℝ) (1 / 2) × (ℕ → T) × (ℕ → T)

def Good (K : Set T) (β : Ordinal.{0}) (e : ℕ) : Set Env :=
  {w | w.1 ∈ cbDer β (centers K) ∧
    (∀ h : ℕ, w.2.2.1 h ∈ K ∧ w.2.2.2 h ∈ K ∧
      2 • w.2.2.1 (h + 1) = w.2.2.1 h + w.1 ∧
      2 • w.2.2.2 (h + 1) = w.2.2.2 h + w.1 ∧
      w.2.2.2 h - w.2.2.1 h = ((w.2.1.1 / (2 : ℝ) ^ h : ℝ) : T)) ∧
    (∀ s : Finset ℕ, s.card = e + 1 → ∃ h ∈ s, w.2.2.1 h ∈ cbDer β K) ∧
    (∀ s : Finset ℕ, s.card = e + 1 → ∃ h ∈ s, w.2.2.2 h ∈ cbDer β K)}

lemma isClosed_recSet (K : Set T) (hK : IsClosed K) :
    IsClosed {w : Env | ∀ h : ℕ, w.2.2.1 h ∈ K ∧ w.2.2.2 h ∈ K ∧
      2 • w.2.2.1 (h + 1) = w.2.2.1 h + w.1 ∧
      2 • w.2.2.2 (h + 1) = w.2.2.2 h + w.1 ∧
      w.2.2.2 h - w.2.2.1 h = ((w.2.1.1 / (2 : ℝ) ^ h : ℝ) : T)} := by
  have heq : {w : Env | ∀ h : ℕ, w.2.2.1 h ∈ K ∧ w.2.2.2 h ∈ K ∧
      2 • w.2.2.1 (h + 1) = w.2.2.1 h + w.1 ∧
      2 • w.2.2.2 (h + 1) = w.2.2.2 h + w.1 ∧
      w.2.2.2 h - w.2.2.1 h = ((w.2.1.1 / (2 : ℝ) ^ h : ℝ) : T)} =
      ⋂ h : ℕ, {w : Env | w.2.2.1 h ∈ K ∧ w.2.2.2 h ∈ K ∧
      2 • w.2.2.1 (h + 1) = w.2.2.1 h + w.1 ∧
      2 • w.2.2.2 (h + 1) = w.2.2.2 h + w.1 ∧
      w.2.2.2 h - w.2.2.1 h = ((w.2.1.1 / (2 : ℝ) ^ h : ℝ) : T)} := by
    ext w; simp
  rw [heq]
  refine isClosed_iInter fun h => ?_
  have hc1 : Continuous (fun w : Env => w.2.2.1 h) :=
    (continuous_apply h).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hc2 : Continuous (fun w : Env => w.2.2.2 h) :=
    (continuous_apply h).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hc1s : Continuous (fun w : Env => w.2.2.1 (h + 1)) :=
    (continuous_apply (h + 1)).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hc2s : Continuous (fun w : Env => w.2.2.2 (h + 1)) :=
    (continuous_apply (h + 1)).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hca : Continuous (fun w : Env => ((w.2.1.1 / (2 : ℝ) ^ h : ℝ) : T)) :=
    (QuotientAddGroup.continuous_mk).comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).div_const _)
  exact (hK.preimage hc1).inter ((hK.preimage hc2).inter
    ((isClosed_eq (continuous_nsmul 2 |>.comp hc1s) (hc1.add continuous_fst)).inter
    ((isClosed_eq (continuous_nsmul 2 |>.comp hc2s) (hc2.add continuous_fst)).inter
     (isClosed_eq (hc2.sub hc1) hca))))

lemma isClosed_centers (K : Set T) (hK : IsClosed K) : IsClosed (centers K) := by
  let S : Set Env := {w : Env | w.1 ∈ K} ∩
    {w : Env | ∀ h : ℕ, w.2.2.1 h ∈ K ∧ w.2.2.2 h ∈ K ∧
      2 • w.2.2.1 (h + 1) = w.2.2.1 h + w.1 ∧
      2 • w.2.2.2 (h + 1) = w.2.2.2 h + w.1 ∧
      w.2.2.2 h - w.2.2.1 h = ((w.2.1.1 / (2 : ℝ) ^ h : ℝ) : T)}
  have hS_cl : IsClosed S := (hK.preimage continuous_fst).inter (isClosed_recSet K hK)
  have heq : centers K = Prod.fst '' S := by
    ext t
    constructor
    · rintro ⟨htK, a, x, y, ha1, ha2, hrec⟩
      exact ⟨⟨t, ⟨a, ha1, ha2⟩, x, y⟩, ⟨htK, hrec⟩, rfl⟩
    · rintro ⟨⟨r, ⟨a, ha1, ha2⟩, x, y⟩, ⟨hrK, hrec⟩, rfl⟩
      exact ⟨hrK, a, x, y, ha1, ha2, hrec⟩
  rw [heq]
  exact (hS_cl.isCompact.image continuous_fst).isClosed

lemma isClosed_good (K : Set T) (hK : IsClosed K) (β : Ordinal.{0}) (e : ℕ) :
    IsClosed (Good K β e) := by
  have h1 : IsClosed {w : Env | w.1 ∈ cbDer β (centers K)} :=
    (isClosed_cbDer β (isClosed_centers K hK)).preimage continuous_fst
  have h2 := isClosed_recSet K hK
  have h3 : IsClosed {w : Env | ∀ s : Finset ℕ, s.card = e + 1 →
      ∃ h ∈ s, w.2.2.1 h ∈ cbDer β K} := by
    have heq : {w : Env | ∀ s : Finset ℕ, s.card = e + 1 →
        ∃ h ∈ s, w.2.2.1 h ∈ cbDer β K} =
        ⋂ s : Finset ℕ, {w : Env | s.card = e + 1 → ∃ h ∈ s, w.2.2.1 h ∈ cbDer β K} := by
      ext w; simp
    rw [heq]
    refine isClosed_iInter fun s => ?_
    by_cases hs : s.card = e + 1
    · simp only [hs, true_imp_iff]
      have : {w : Env | ∃ h ∈ s, w.2.2.1 h ∈ cbDer β K} =
          ⋃ h ∈ s, {w : Env | w.2.2.1 h ∈ cbDer β K} := by ext w; simp
      rw [this]
      refine isClosed_biUnion_finset fun h _ => (isClosed_cbDer β hK).preimage ?_
      exact (continuous_apply h).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
    · simp [hs]
  have h4 : IsClosed {w : Env | ∀ s : Finset ℕ, s.card = e + 1 →
      ∃ h ∈ s, w.2.2.2 h ∈ cbDer β K} := by
    have heq : {w : Env | ∀ s : Finset ℕ, s.card = e + 1 →
        ∃ h ∈ s, w.2.2.2 h ∈ cbDer β K} =
        ⋂ s : Finset ℕ, {w : Env | s.card = e + 1 → ∃ h ∈ s, w.2.2.2 h ∈ cbDer β K} := by
      ext w; simp
    rw [heq]
    refine isClosed_iInter fun s => ?_
    by_cases hs : s.card = e + 1
    · simp only [hs, true_imp_iff]
      have : {w : Env | ∃ h ∈ s, w.2.2.2 h ∈ cbDer β K} =
          ⋃ h ∈ s, {w : Env | w.2.2.2 h ∈ cbDer β K} := by ext w; simp
      rw [this]
      refine isClosed_biUnion_finset fun h _ => (isClosed_cbDer β hK).preimage ?_
      exact (continuous_apply h).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    · simp [hs]
  exact h1.inter (h2.inter (h3.inter h4))

lemma recur_diff (x : ℕ → T) (r : T) (hrec : ∀ h : ℕ, 2 • x (h + 1) = x h + r)
    {i j : ℕ} (hij : i < j) :
    (2 ^ (j - i) - 1) • r = (2 ^ (j - i)) • x j - x i := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
  have hsub : i + (d + 1) - i = d + 1 := by omega
  rw [hsub]
  have haux : ∀ k : ℕ, (2 ^ k) • x (i + k) = x i + (2 ^ k - 1) • r := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      rw [hpow, mul_nsmul, ← add_assoc, hrec (i + k), smul_add, ih]
      have hsub1 : 2 * 2 ^ k - 1 = (2 ^ k - 1) + 2 ^ k := by
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      rw [hsub1, add_nsmul, add_assoc]
  have h1 := haux (d + 1)
  rw [h1, add_sub_cancel_left]

lemma block_step (K : Set T) (hK : IsClosed K) (β γ : Ordinal.{0}) (e : ℕ)
    (hβ : ∀ r ∈ cbDer β (centers K), ∃ w ∈ Good K β e, w.1 = r) :
    ∀ t ∈ cbDer (β + (ω : Ordinal.{0}) ^ γ) (centers K),
      ∃ w ∈ Good K (β + (ω : Ordinal.{0}) ^ γ) (e + 1), w.1 = t := by
  classical
  set l : Ordinal.{0} := (ω : Ordinal.{0}) ^ γ
  set Kβ := cbDer β K
  set Kβl := cbDer (β + l) K
  set Cβ := cbDer β (centers K)
  set Cβl := cbDer (β + l) (centers K)
  have hCcl : IsClosed (centers K) := isClosed_centers K hK
  have hKβ_cl : IsClosed Kβ := isClosed_cbDer β hK
  have hKβl_cl : IsClosed Kβl := isClosed_cbDer (β + l) hK
  have hCβ_cl : IsClosed Cβ := isClosed_cbDer β hCcl
  have hG_cl : IsClosed (Good K β e) := isClosed_good K hK β e
  intro t ht
  by_contra hno
  have hfail : ∀ w ∈ Good K β e, w.1 = t →
      ∃ (side : Bool) (s : Finset ℕ), s.card = e + 2 ∧
        ∀ h ∈ s, (if side then w.2.2.2 h else w.2.2.1 h) ∉ Kβl := by
    intro w hw hwt
    by_contra hok
    apply hno
    refine ⟨w, ⟨hwt.symm ▸ ht, hw.2.1, ?_, ?_⟩, hwt⟩
    · intro s hs
      by_contra hnone
      apply hok
      refine ⟨false, s, hs, fun h hh hm => hnone ⟨h, hh, hm⟩⟩
    · intro s hs
      by_contra hnone
      apply hok
      refine ⟨true, s, hs, fun h hh hm => hnone ⟨h, hh, hm⟩⟩
  let Fiber : Set Env := Good K β e ∩ {w | w.1 = t}
  have hFiber_comp : IsCompact Fiber :=
    (hG_cl.inter (isClosed_singleton.preimage continuous_fst)).isCompact
  have hcov_ex : ∀ w : Fiber, ∃ (side : Bool) (s : Finset ℕ) (U : Set Env) (B : Set T),
      s.card = e + 2 ∧ IsOpen U ∧ w.1 ∈ U ∧ IsClosed B ∧ Disjoint B Kβl ∧
      ∀ w' ∈ U, ∀ h ∈ s, (if side then w'.2.2.2 h else w'.2.2.1 h) ∈ B := by
    rintro ⟨w, hwG, hwt⟩
    obtain ⟨side, s, hscard, hsout⟩ := hfail w hwG hwt
    have hrad : ∀ h : ℕ, h ∈ s → ∃ ε : ℝ, 0 < ε ∧
        Disjoint (Metric.closedBall (if side then w.2.2.2 h else w.2.2.1 h) ε) Kβl := by
      intro h hh
      have hnot : (if side then w.2.2.2 h else w.2.2.1 h) ∈ Kβlᶜ := hsout h hh
      obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hKβl_cl.isOpen_compl _ hnot
      refine ⟨r / 2, by positivity, ?_⟩
      rw [Set.disjoint_left]
      intro z hz1 hz2
      have : z ∈ Metric.ball (if side then w.2.2.2 h else w.2.2.1 h) r :=
        Metric.closedBall_subset_ball (by linarith) hz1
      exact hrsub this hz2
    choose ε hεpos hεdisj using fun h : s => hrad h.1 h.2
    let U : Set Env := ⋂ h : s,
      {w' : Env | (if side then w'.2.2.2 h.1 else w'.2.2.1 h.1) ∈
        Metric.ball (if side then w.2.2.2 h.1 else w.2.2.1 h.1) (ε h)}
    let B : Set T := ⋃ h : s,
      Metric.closedBall (if side then w.2.2.2 h.1 else w.2.2.1 h.1) (ε h)
    refine ⟨side, s, U, B, hscard, ?_, ?_, ?_, ?_, ?_⟩
    · refine isOpen_iInter_of_finite fun h => Metric.isOpen_ball.preimage ?_
      cases side
      · exact (continuous_apply h.1).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
      · exact (continuous_apply h.1).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    · simp only [U, mem_iInter]
      intro h
      exact Metric.mem_ball_self (hεpos h)
    · exact isClosed_iUnion_of_finite fun h => Metric.isClosed_closedBall
    · rw [Set.disjoint_iUnion_left]
      exact fun h => hεdisj h
    · intro w' hw' h hh
      simp only [U, mem_iInter] at hw'
      simp only [B, mem_iUnion]
      exact ⟨⟨h, hh⟩, Metric.ball_subset_closedBall (hw' ⟨h, hh⟩)⟩
  choose side s U B hscard hUopen hwU hBcl hBdisj hUB using hcov_ex
  obtain ⟨fin, hfin⟩ := hFiber_comp.elim_finite_subcover U hUopen (fun w hw =>
    mem_iUnion.mpr ⟨⟨w, hw⟩, hwU ⟨w, hw⟩⟩)
  let Uall : Set Env := ⋃ w ∈ fin, U w
  have hUall_open : IsOpen Uall := isOpen_biUnion fun w _ => hUopen w
  let Bad : Set Env := Good K β e \ Uall
  have hBad_comp : IsCompact Bad := (hG_cl.sdiff hUall_open).isCompact
  have hV_open : IsOpen (Prod.fst '' Bad)ᶜ := (hBad_comp.image continuous_fst).isClosed.isOpen_compl
  have htV : t ∈ (Prod.fst '' Bad)ᶜ := by
    rintro ⟨w, ⟨hwG, hwUall⟩, hwt⟩
    exact hwUall (hfin ⟨hwG, hwt⟩)
  obtain ⟨ρ, hρpos, hρsub⟩ := Metric.isOpen_iff.mp hV_open t htV
  let N : Set T := Metric.closedBall t (ρ / 2)
  let U0 : Set T := Metric.ball t (ρ / 2)
  have hU0_open : IsOpen U0 := Metric.isOpen_ball
  have hU0_sub_N : U0 ⊆ N := Metric.ball_subset_closedBall
  have hN_sub_V : N ⊆ (Prod.fst '' Bad)ᶜ :=
    (Metric.closedBall_subset_ball (by linarith)).trans hρsub
  let BallSet : Set T := ⋃ w ∈ fin, B w
  have hBall_cl : IsClosed BallSet := isClosed_biUnion_finset fun w _ => hBcl w
  have hBall_disj : Disjoint BallSet Kβl := by
    rw [Set.disjoint_iUnion_left]
    intro w
    rw [Set.disjoint_iUnion_left]
    intro _
    exact hBdisj w
  let F : Set T := BallSet ∩ Kβ
  have hF_cl : IsClosed F := hBall_cl.inter hKβ_cl
  have hF_empty : cbDer l F = ∅ := by
    rw [← subset_empty_iff]
    intro z hz
    have hz1 : z ∈ BallSet := (cbDer_subset_self l hF_cl hz).1
    have hz2 : z ∈ Kβl := by
      have : cbDer l F ⊆ cbDer l Kβ := cbDer_mono l inter_subset_right
      have hadd : cbDer l Kβ = Kβl := (cbDer_add β l hK).symm
      exact hadd ▸ this hz
    exact Set.disjoint_left.mp hBall_disj hz1 hz2
  let Pairs : Finset (ℕ × ℕ) :=
    fin.biUnion fun w => ((s w) ×ˢ (s w)).filter fun p => p.1 < p.2
  let E : ℕ × ℕ → Set T := fun p =>
    (fun r : T => (2 ^ (p.2 - p.1) - 1) • r) ⁻¹'
      ((fun uv : T × T => (2 ^ (p.2 - p.1)) • uv.2 - uv.1) '' (F ×ˢ F))
  have hE_cl : ∀ p ∈ Pairs, IsClosed (E p) := by
    intro p _
    have hcont : Continuous (fun uv : T × T => (2 ^ (p.2 - p.1)) • uv.2 - uv.1) :=
      ((continuous_nsmul _).comp continuous_snd).sub continuous_fst
    exact ((hF_cl.prod hF_cl).isCompact.image hcont).isClosed.preimage (continuous_nsmul _)
  have hE_empty : ∀ p ∈ Pairs, cbDer l (E p) = ∅ := by
    intro p hp
    have hij : p.1 < p.2 := by
      simp only [Pairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨_, _, _, hlt⟩ := hp
      exact hlt
    have hk : 0 < 2 ^ (p.2 - p.1) - 1 := by
      have : 2 ≤ 2 ^ (p.2 - p.1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (p.2 - p.1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hcont : Continuous (fun uv : T × T => (2 ^ (p.2 - p.1)) • uv.2 - uv.1) :=
      ((continuous_nsmul _).comp continuous_snd).sub continuous_fst
    have h1 := cbDer_preimage_nsmul l hk
      ((fun uv : T × T => (2 ^ (p.2 - p.1)) • uv.2 - uv.1) '' (F ×ˢ F))
    have h2 := cbDer_image_subset l hcont (hF_cl.prod hF_cl)
    have h3 := cbDer_prod_opow_eq_empty γ hF_cl hF_cl hF_empty hF_empty
    rw [h3, image_empty, subset_empty_iff] at h2
    rw [h2, preimage_empty, subset_empty_iff] at h1
    exact h1
  have hcover_N : N ∩ Cβ ⊆ ⋃ p ∈ Pairs, E p := by
    rintro r ⟨hrN, hrCβ⟩
    obtain ⟨w, hwG, hwr⟩ := hβ r hrCβ
    have hwUall : w ∈ Uall := by
      by_contra hnot
      exact hN_sub_V hrN ⟨w, ⟨hwG, hnot⟩, hwr⟩
    simp only [Uall, mem_iUnion] at hwUall
    obtain ⟨w0, hw0fin, hwUw0⟩ := hwUall
    let seq : ℕ → T := fun h => if side w0 then w.2.2.2 h else w.2.2.1 h
    have hseq_B : ∀ h ∈ s w0, seq h ∈ BallSet := by
      intro h hh
      simp only [BallSet, mem_iUnion]
      exact ⟨w0, hw0fin, hUB w0 w hwUw0 h hh⟩
    let sIn : Finset ℕ := (s w0).filter fun h => seq h ∈ Kβ
    let sOut : Finset ℕ := (s w0).filter fun h => seq h ∉ Kβ
    have hOut_le : sOut.card ≤ e := by
      by_contra hgt
      have hge : e + 1 ≤ sOut.card := by omega
      obtain ⟨s', hs'sub, hs'card⟩ := Finset.exists_subset_card_eq hge
      have hmem : ∃ h ∈ s', seq h ∈ Kβ := by
        cases hsd : side w0
        · simpa [seq, hsd] using hwG.2.2.1 s' hs'card
        · simpa [seq, hsd] using hwG.2.2.2 s' hs'card
      obtain ⟨h, hhs', hhK⟩ := hmem
      have hhOut : h ∈ sOut := hs'sub hhs'
      exact (Finset.mem_filter.mp hhOut).2 hhK
    have hsum : sIn.card + sOut.card = (s w0).card :=
      Finset.card_filter_add_card_filter_not _
    have hIn_ge : 2 ≤ sIn.card := by
      have := hscard w0
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < sIn.card)
    obtain ⟨i, hi, j, hj, hij⟩ : ∃ i ∈ sIn, ∃ j ∈ sIn, i < j := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a, ha, b, hb, hlt⟩
      · exact ⟨b, hb, a, ha, hgt⟩
    have hi_s : i ∈ s w0 := (Finset.mem_filter.mp hi).1
    have hj_s : j ∈ s w0 := (Finset.mem_filter.mp hj).1
    have hi_F : seq i ∈ F := ⟨hseq_B i hi_s, (Finset.mem_filter.mp hi).2⟩
    have hj_F : seq j ∈ F := ⟨hseq_B j hj_s, (Finset.mem_filter.mp hj).2⟩
    have hp_mem : (i, j) ∈ Pairs := by
      simp only [Pairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
      exact ⟨w0, hw0fin, ⟨hi_s, hj_s⟩, hij⟩
    have hrec_seq : ∀ h : ℕ, 2 • seq (h + 1) = seq h + r := by
      intro h
      cases hsd : side w0
      · simpa [seq, hsd, hwr] using (hwG.2.1 h).2.2.1
      · simpa [seq, hsd, hwr] using (hwG.2.1 h).2.2.2.1
    have hdiff := recur_diff seq r hrec_seq hij
    simp only [mem_iUnion]
    refine ⟨(i, j), hp_mem, ?_⟩
    exact ⟨(seq i, seq j), ⟨hi_F, hj_F⟩, hdiff.symm⟩
  have ht_in : t ∈ U0 ∩ cbDer l Cβ := by
    refine ⟨Metric.mem_ball_self (by positivity), ?_⟩
    rw [← cbDer_add β l hCcl]
    exact ht
  have ht1 : t ∈ cbDer l (N ∩ Cβ) := cbDer_local l hU0_open hU0_sub_N ht_in
  have ht2 : t ∈ cbDer l (⋃ p ∈ Pairs, E p) := cbDer_mono l hcover_N ht1
  rw [cbDer_biUnion l Pairs E hE_cl] at ht2
  simp only [mem_iUnion] at ht2
  obtain ⟨p, hp, htp⟩ := ht2
  rw [hE_empty p hp] at htp
  exact htp

lemma exists_witness_all_ordinals (K : Set T) (hK : IsClosed K) (α : Ordinal.{0}) :
    ∃ e : ℕ, ∀ t ∈ cbDer α (centers K), ∃ w ∈ Good K α e, w.1 = t := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{0}) ≤ α) with h0 | hpos
    · subst h0
      refine ⟨0, fun t ht => ?_⟩
      rw [cbDer_zero] at ht
      obtain ⟨htK, a, x, y, ha1, ha2, hrec⟩ := ht
      refine ⟨⟨t, ⟨a, ha1, ha2⟩, x, y⟩, ?_, rfl⟩
      refine ⟨by rw [cbDer_zero]; exact ⟨htK, a, x, y, ha1, ha2, hrec⟩, hrec, ?_, ?_⟩
      · intro s hs
        obtain ⟨h, hh⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
        exact ⟨h, hh, by rw [cbDer_zero]; exact (hrec h).1⟩
      · intro s hs
        obtain ⟨h, hh⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
        exact ⟨h, hh, by rw [cbDer_zero]; exact (hrec h).2.1⟩
    · obtain ⟨β, hβα, γ, rfl⟩ := exists_add_opow_of_pos α hpos
      obtain ⟨e, he⟩ := ih β hβα
      exact ⟨e + 1, block_step K hK β γ e he⟩

end BlockInduction

section MainTheorem

lemma exists_cbDer_fixpoint (K : Set T) (hK : IsClosed K) :
    ∃ α : Ordinal.{0}, cbDer (Order.succ α) K = cbDer α K := by
  by_contra hno
  have hex : ∀ α : Ordinal.{0}, ∃ x : T, x ∈ cbDer α K ∧ x ∉ cbDer (Order.succ α) K := by
    intro α
    have hsub : cbDer (Order.succ α) K ⊆ cbDer α K := cbDer_anti hK (Order.le_succ α)
    by_contra hall
    apply hno
    refine ⟨α, subset_antisymm hsub fun x hx => ?_⟩
    by_contra hxnot
    exact hall ⟨x, hx, hxnot⟩
  choose f hf1 hf2 using hex
  set κ : Ordinal.{0} := (Order.succ (Cardinal.mk T)).ord
  have hinj : Function.Injective (fun β : Iio κ => ULift.up.{1} (f β.1)) := by
    intro a b hab
    have hfab : f a.1 = f b.1 := ULift.up.inj hab
    by_contra hne
    rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hne) with hlt | hgt
    · have hle : Order.succ a.1 ≤ b.1 := Order.succ_le_of_lt hlt
      have : f b.1 ∈ cbDer (Order.succ a.1) K := cbDer_anti hK hle (hf1 b.1)
      rw [← hfab] at this
      exact hf2 a.1 this
    · have hle : Order.succ b.1 ≤ a.1 := Order.succ_le_of_lt hgt
      have : f a.1 ∈ cbDer (Order.succ b.1) K := cbDer_anti hK hle (hf1 a.1)
      rw [hfab] at this
      exact hf2 b.1 this
  have hcard1 : Cardinal.mk (Iio κ) ≤ Cardinal.mk (ULift.{1} T) :=
    Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_uLift, Cardinal.mk_Iio_ordinal, Cardinal.card_ord] at hcard1
  have hcard2 : Order.succ (Cardinal.mk T) ≤ Cardinal.mk T := Cardinal.lift_le.mp hcard1
  exact not_lt_of_ge hcard2 (Order.lt_succ _)

lemma perfect_empty_of_countable {P : Set T} (hP : IsClosed P) (hPcnt : P.Countable)
    (hPder : der P = P) : P = ∅ := by
  by_contra hne
  have hPne : P.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  have : Nonempty P := hPne.to_subtype
  have : CompleteSpace P := hP.completeSpace_coe
  have : Countable P := hPcnt.to_subtype
  have hdense_each : ∀ x : P, Dense (({x} : Set P)ᶜ) := by
    intro ⟨x, hxP⟩
    rw [dense_iff_inter_open]
    intro U hUopen hUne
    obtain ⟨⟨y, hyP⟩, hyU⟩ := hUne
    by_cases hyx : y = x
    · subst hyx
      rw [isOpen_induced_iff] at hUopen
      obtain ⟨V, hVopen, hVeq⟩ := hUopen
      have hyder : y ∈ der P := hPder.symm ▸ hyP
      rw [mem_der_iff] at hyder
      have hyV : y ∈ V := by
        have : (⟨y, hyP⟩ : P) ∈ Subtype.val ⁻¹' V := hVeq.symm ▸ hyU
        exact this
      obtain ⟨z, hzV, hzP, hzy⟩ := hyder V (hVopen.mem_nhds hyV)
      refine ⟨⟨z, hzP⟩, ?_, ?_⟩
      · exact hVeq ▸ hzV
      · intro heq
        exact hzy (congrArg Subtype.val (Set.mem_singleton_iff.mp heq))
    · refine ⟨⟨y, hyP⟩, hyU, ?_⟩
      intro heq
      exact hyx (congrArg Subtype.val (Set.mem_singleton_iff.mp heq))
  have hdense_all : Dense (⋂ x : P, ({x} : Set P)ᶜ) :=
    dense_iInter_of_isOpen (fun x => isClosed_singleton.isOpen_compl) hdense_each
  have hempty : (⋂ x : P, ({x} : Set P)ᶜ) = ∅ := by
    ext x
    simp only [mem_iInter, mem_compl_iff, mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro h
    exact h x rfl
  rw [hempty] at hdense_all
  have huniv : (∅ : Set P) = Set.univ := by
    simpa [closure_empty] using hdense_all.closure_eq
  exact Set.univ_nonempty.ne_empty huniv.symm

lemma finite_of_isCompact_der_empty {F : Set T} (hF : IsClosed F) (hder : der F = ∅) :
    F.Finite := by
  have hisol : ∀ x ∈ F, ∃ U : Set T, IsOpen U ∧ x ∈ U ∧ U ∩ F = {x} := by
    intro x hxF
    have hnot : x ∉ der F := by rw [hder]; exact Set.notMem_empty x
    obtain ⟨V, hV, hVF⟩ := not_mem_der_iff.mp hnot
    obtain ⟨U, hUV, hUopen, hxU⟩ := mem_nhds_iff.mp hV
    refine ⟨U, hUopen, hxU, ?_⟩
    ext y
    constructor
    · rintro ⟨hyU, hyF⟩
      exact hVF y (hUV hyU) hyF
    · rintro rfl
      exact ⟨hxU, hxF⟩
  choose U hUopen hxU hUF using fun x : F => hisol x.1 x.2
  obtain ⟨fin, hfin⟩ := hF.isCompact.elim_finite_subcover U hUopen (fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  have hsub : F ⊆ fin.image Subtype.val := by
    intro x hx
    have hmem := hfin hx
    simp only [mem_iUnion] at hmem
    obtain ⟨y, hyfin, hxUy⟩ := hmem
    have hxy : x = y.1 := by
      have : x ∈ U y ∩ F := ⟨hxUy, hx⟩
      rw [hUF y] at this
      exact this
    rw [hxy]
    exact Finset.mem_image_of_mem _ hyfin
  exact (fin.image Subtype.val).finite_toSet.subset hsub

lemma distinct_dyadic_circle (a : ℝ) (ha1 : 1 / 4 ≤ a) (ha2 : a ≤ 1 / 2) :
    Function.Injective (fun h : ℕ => ((a / (2 : ℝ) ^ h : ℝ) : T)) := by
  intro h1 h2 heq
  have hpos1 : (0 : ℝ) < a / (2 : ℝ) ^ h1 := by positivity
  have hpos2 : (0 : ℝ) < a / (2 : ℝ) ^ h2 := by positivity
  have hle1 : a / (2 : ℝ) ^ h1 ≤ 1 / 2 := by
    calc a / (2 : ℝ) ^ h1 ≤ a / 1 := by
          gcongr
          exact one_le_pow₀ (by norm_num)
      _ = a := div_one a
      _ ≤ 1 / 2 := ha2
  have hle2 : a / (2 : ℝ) ^ h2 ≤ 1 / 2 := by
    calc a / (2 : ℝ) ^ h2 ≤ a / 1 := by
          gcongr
          exact one_le_pow₀ (by norm_num)
      _ = a := div_one a
      _ ≤ 1 / 2 := ha2
  rw [QuotientAddGroup.eq] at heq
  change -(a / (2 : ℝ) ^ h1) + a / (2 : ℝ) ^ h2 ∈ AddSubgroup.zmultiples (1 : ℝ) at heq
  obtain ⟨m, hm⟩ := heq
  simp only [zsmul_eq_mul, mul_one] at hm
  have hlt1 : -(1 : ℝ) < -(a / (2 : ℝ) ^ h1) + a / (2 : ℝ) ^ h2 := by linarith
  have hlt2 : -(a / (2 : ℝ) ^ h1) + a / (2 : ℝ) ^ h2 < 1 := by linarith
  have hm0 : m = 0 := by
    have h1 : (-1 : ℝ) < (m : ℝ) := hm.symm ▸ hlt1
    have h2 : (m : ℝ) < 1 := hm.symm ▸ hlt2
    have hi1 : (-1 : ℤ) < m := by exact_mod_cast h1
    have hi2 : m < 1 := by exact_mod_cast h2
    omega
  rw [hm0, Int.cast_zero] at hm
  have hdiv : a / (2 : ℝ) ^ h1 = a / (2 : ℝ) ^ h2 := by linarith
  have ha0 : a ≠ 0 := by linarith
  have hpow : (2 : ℝ) ^ h1 = (2 : ℝ) ^ h2 := by
    have h1 : (2 : ℝ) ^ h1 ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ h2 ≠ 0 := by positivity
    field_simp at hdiv
    exact hdiv.symm
  exact (pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)) hpow

theorem uncountable {K : Set T} (hK : IsClosed K) (hne : K.Nonempty)
    (hcen : der K ⊆ centers K) (hn : ∀ n : ℕ, (der^[n] K).Nonempty) :
    ¬ K.Countable := by
  intro hKcnt
  have hex_empty : ∃ α : Ordinal.{0}, cbDer α K = ∅ := by
    obtain ⟨α, hα⟩ := exists_cbDer_fixpoint K hK
    refine ⟨α, perfect_empty_of_countable (isClosed_cbDer α hK)
      (hKcnt.mono (cbDer_subset_self α hK)) ?_⟩
    rw [← cbDer_succ, hα]
  let α0 : Ordinal.{0} := sInf {α : Ordinal.{0} | cbDer α K = ∅}
  have hα0_empty : cbDer α0 K = ∅ := csInf_mem hex_empty
  have hα0_min : ∀ β < α0, (cbDer β K).Nonempty := by
    intro β hβ
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty] at hnot
    have hmem : β ∈ {α : Ordinal.{0} | cbDer α K = ∅} := hnot
    exact not_lt_of_ge (csInf_le (OrderBot.bddBelow _) hmem) hβ
  have hα0_ne_zero : α0 ≠ 0 := by
    intro h0
    rw [h0, cbDer_zero] at hα0_empty
    exact hne.ne_empty hα0_empty
  have hα0_not_lim : ¬ Order.IsSuccLimit α0 := by
    intro hlim
    have hnonempty : ∀ β : Iio α0, (cbDer β.1 K).Nonempty := fun β => hα0_min β.1 β.2
    have hclosed : ∀ β : Iio α0, IsClosed (cbDer β.1 K) := fun β => isClosed_cbDer β.1 hK
    have hcompact : ∀ β : Iio α0, IsCompact (cbDer β.1 K) := fun β => (hclosed β).isCompact
    have hdir : Directed (· ⊇ ·) (fun β : Iio α0 => cbDer β.1 K) := by
      intro β1 β2
      exact ⟨⟨max β1.1 β2.1, mem_Iio.mpr (max_lt β1.2 β2.2)⟩,
        cbDer_anti hK (le_max_left _ _), cbDer_anti hK (le_max_right _ _)⟩
    have : Nonempty (Iio α0) := hlim.nonempty_Iio.to_subtype
    have hne_int := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      _ hdir hnonempty hcompact hclosed
    rw [← cbDer_limit hlim] at hne_int
    exact hne_int.ne_empty hα0_empty
  obtain ⟨α, hα0_eq⟩ : ∃ α : Ordinal.{0}, α0 = Order.succ α := by
    by_contra hnot
    apply hα0_not_lim
    rw [Order.isSuccLimit_iff]
    refine ⟨?_, ?_⟩
    · rw [isMin_iff_eq_bot]; exact hα0_ne_zero
    · intro b hb
      exact hnot ⟨b, (Order.succ_eq_of_covBy hb).symm⟩
  rw [hα0_eq] at hα0_empty hα0_min
  have hα_ne : (cbDer α K).Nonempty := hα0_min α (Order.lt_succ α)
  have hα_fin : (cbDer α K).Finite := by
    apply finite_of_isCompact_der_empty (isClosed_cbDer α hK)
    rw [← cbDer_succ]
    exact hα0_empty
  have hω_le : (ω : Ordinal.{0}) ≤ α := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hlt
    have hne_succ : (der^[n + 1] K).Nonempty := hn (n + 1)
    rw [← cbDer_nat (n + 1), Nat.cast_succ, ← Order.succ_eq_add_one] at hne_succ
    exact hne_succ.ne_empty hα0_empty
  have hone_add : (1 : Ordinal.{0}) + α = α := Ordinal.one_add_of_omega0_le hω_le
  have hsub_C : cbDer α K ⊆ cbDer α (centers K) := by
    have h1 : cbDer 1 K ⊆ centers K := by
      have h1eq : cbDer (1 : Ordinal.{0}) K = der K := by
        rw [show (1 : Ordinal.{0}) = 0 + 1 from (zero_add 1).symm, cbDer_add_one, cbDer_zero]
      rw [h1eq]
      exact hcen
    have h2 := cbDer_mono α h1
    rw [← cbDer_add 1 α hK, hone_add] at h2
    exact h2
  obtain ⟨t, htK⟩ := hα_ne
  have htC : t ∈ cbDer α (centers K) := hsub_C htK
  obtain ⟨e, he⟩ := exists_witness_all_ordinals K hK α
  obtain ⟨w, hwG, _⟩ := he t htC
  have hfin_out : ∀ f : ℕ → T,
      (∀ s : Finset ℕ, s.card = e + 1 → ∃ h ∈ s, f h ∈ cbDer α K) →
      {h : ℕ | f h ∉ cbDer α K}.Finite := by
    intro f hf
    by_contra hinf
    obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf (e + 1)
    obtain ⟨h, hhs, hhmem⟩ := hf s hs_card
    exact hs_sub hhs hhmem
  have hfx := hfin_out w.2.2.1 hwG.2.2.1
  have hfy := hfin_out w.2.2.2 hwG.2.2.2
  have hboth : ({h : ℕ | w.2.2.1 h ∉ cbDer α K} ∪ {h : ℕ | w.2.2.2 h ∉ cbDer α K}).Finite :=
    hfx.union hfy
  obtain ⟨N, hN⟩ := hboth.bddAbove
  have hin : ∀ h ≥ N + 1, w.2.2.1 h ∈ cbDer α K ∧ w.2.2.2 h ∈ cbDer α K := by
    intro h hh
    constructor
    · by_contra hnot
      have hle : h ≤ N := hN (Or.inl hnot)
      omega
    · by_contra hnot
      have hle : h ≤ N := hN (Or.inr hnot)
      omega
  let Diffs : Set T := (fun uv : T × T => uv.2 - uv.1) '' (cbDer α K ×ˢ cbDer α K)
  have hDiffs_fin : Diffs.Finite := (hα_fin.prod hα_fin).image _
  let g : ℕ → T := fun h => ((w.2.1.1 / (2 : ℝ) ^ (h + (N + 1)) : ℝ) : T)
  have hg_inj : Function.Injective g := by
    intro h1 h2 heq
    have := distinct_dyadic_circle w.2.1.1 w.2.1.2.1 w.2.1.2.2 heq
    omega
  have hg_sub : Set.range g ⊆ Diffs := by
    rintro _ ⟨h, rfl⟩
    have hmem := hin (h + (N + 1)) (by omega)
    refine ⟨(w.2.2.1 (h + (N + 1)), w.2.2.2 (h + (N + 1))), ⟨hmem.1, hmem.2⟩, ?_⟩
    exact (hwG.2.1 (h + (N + 1))).2.2.2.2
  have hrange_inf : (Set.range g).Infinite := Set.infinite_range_of_injective hg_inj
  exact hrange_inf (hDiffs_fin.subset hg_sub)

end MainTheorem

end Knuth

theorem OMA.solution : OMA.R_oeis_a139004_R1.H2 := by
  exact fun K cl ne hc hn => Knuth.uncountable cl ne hc hn

