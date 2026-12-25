import OMAStatements.S_mo_394790
import Mathlib

open OMA.S_mo_394790

namespace OMA.P_mo_394790

open Topology Filter

/-! ## Basic facts on `distinctCount` -/

lemma dc_le {n : ℕ} (x : Fin n → ℝ) : distinctCount x ≤ n := by
  unfold distinctCount
  exact (Finset.card_image_le).trans (by simp)

lemma mem_conf {n i : ℕ} {x : Fin n → ℝ} : x ∈ partialConf n i ↔ i < distinctCount x := by
  simp [partialConf, partialDiag]

lemma dc_eq_iff {n : ℕ} (x : Fin n → ℝ) : distinctCount x = n ↔ Function.Injective x := by
  unfold distinctCount
  have h := Finset.card_image_iff (s := (Finset.univ : Finset (Fin n))) (f := x)
  rw [Finset.card_univ, Fintype.card_fin, Finset.coe_univ, Set.injOn_univ] at h
  exact h

lemma mem_top {m : ℕ} {x : Fin (m + 1) → ℝ} :
    x ∈ partialConf (m + 1) m ↔ Function.Injective x := by
  rw [mem_conf, ← dc_eq_iff]
  have := dc_le x
  omega

lemma image_eq_insert {n : ℕ} (x : Fin (n + 1) → ℝ) :
    Finset.univ.image x = insert (x (Fin.last n)) (Finset.univ.image (forgetLast x)) := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, forgetLast]
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast j => exact Or.inr ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

lemma dc_forget_le {n : ℕ} (x : Fin (n + 1) → ℝ) :
    distinctCount (forgetLast x) ≤ distinctCount x := by
  unfold distinctCount
  rw [image_eq_insert x]
  exact Finset.card_le_card (Finset.subset_insert _ _)

lemma dc_le_forget {n : ℕ} (x : Fin (n + 1) → ℝ) :
    distinctCount x ≤ distinctCount (forgetLast x) + 1 := by
  unfold distinctCount
  rw [image_eq_insert x]
  exact Finset.card_insert_le _ _

lemma dc_eq_of_mem {n : ℕ} (x : Fin (n + 1) → ℝ)
    (h : x (Fin.last n) ∈ Finset.univ.image (forgetLast x)) :
    distinctCount x = distinctCount (forgetLast x) := by
  unfold distinctCount
  rw [image_eq_insert x, Finset.insert_eq_of_mem h]

lemma dc_eq_of_notMem {n : ℕ} (x : Fin (n + 1) → ℝ)
    (h : x (Fin.last n) ∉ Finset.univ.image (forgetLast x)) :
    distinctCount x = distinctCount (forgetLast x) + 1 := by
  unfold distinctCount
  rw [image_eq_insert x, Finset.card_insert_of_notMem h]

lemma forgetLast_snoc {n : ℕ} (y : Fin n → ℝ) (t : ℝ) :
    forgetLast (Fin.snoc y t : Fin (n + 1) → ℝ) = y := by
  funext k
  simp [forgetLast]

lemma snoc_last' {n : ℕ} (y : Fin n → ℝ) (t : ℝ) :
    (Fin.snoc y t : Fin (n + 1) → ℝ) (Fin.last n) = t := by
  simp

lemma card_image_le_of_factor {α γ : Type*} [Fintype α] [DecidableEq γ]
    {x : α → ℝ} {g : α → γ} (h : ∀ a b, g a = g b → x a = x b) :
    (Finset.univ.image x).card ≤ (Finset.univ.image g).card := by
  classical
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a0⟩⟩
  · simp
  apply Finset.card_le_card_of_surjOn
    (fun c => if hc : ∃ a, g a = c then x hc.choose else x a0)
  intro v hv
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hv
  obtain ⟨a, rfl⟩ := hv
  refine ⟨g a, by simp, ?_⟩
  have hc : ∃ a', g a' = g a := ⟨a, rfl⟩
  simp only [dif_pos hc]
  exact h _ _ hc.choose_spec

/-! ## Part 1 -/

lemma diag0 (n : ℕ) (hn : 1 ≤ n) : partialDiag n 0 = ∅ := by
  ext x
  simp only [partialDiag, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
  unfold distinctCount
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact Finset.card_pos.2 (Finset.univ_nonempty.image x)

lemma diag_univ (n i : ℕ) (h : n ≤ i) : partialDiag n i = Set.univ := by
  ext x
  simp only [partialDiag, Set.mem_setOf_eq, Set.mem_univ, iff_true]
  exact (dc_le x).trans h

lemma diag_eq_union (n i : ℕ) :
    partialDiag n i = ⋃ p : Fin n → Fin i, (partitionSubspace p : Set (Fin n → ℝ)) := by
  ext x
  simp only [Set.mem_iUnion, SetLike.mem_coe]
  constructor
  · intro hx
    change distinctCount x ≤ i at hx
    unfold distinctCount at hx
    refine ⟨fun a => Fin.castLE hx ((Finset.univ.image x).equivFin ⟨x a, by simp⟩), ?_⟩
    intro a b hab
    have h2 : (Finset.univ.image x).equivFin ⟨x a, by simp⟩ =
        (Finset.univ.image x).equivFin ⟨x b, by simp⟩ :=
      Fin.ext (by simpa using congrArg Fin.val hab)
    have := (Finset.univ.image x).equivFin.injective h2
    simpa using congrArg Subtype.val this
  · rintro ⟨p, hp⟩
    change distinctCount x ≤ i
    unfold distinctCount
    calc (Finset.univ.image x).card ≤ (Finset.univ.image p).card :=
          card_image_le_of_factor (fun a b h => hp a b h)
      _ ≤ i := (Finset.card_le_univ _).trans (by simp)

/-! ## Sorting -/

lemma sort_eq_of_sm {k : ℕ} {x : Fin k → ℝ} {σ : Equiv.Perm (Fin k)}
    (h : StrictMono (x ∘ σ)) : Tuple.sort x = σ :=
  ((Tuple.eq_sort_iff).2 ⟨h.monotone, fun _ _ hij he => absurd he (h hij).ne⟩).symm

lemma sm_sort {k : ℕ} {x : Fin k → ℝ} (hx : Function.Injective x) :
    StrictMono (x ∘ Tuple.sort x) :=
  (Tuple.monotone_sort x).strictMono_of_injective (hx.comp (Tuple.sort x).injective)

lemma isOpen_sm {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    IsOpen {x : Fin k → ℝ | StrictMono (x ∘ σ)} := by
  have : {x : Fin k → ℝ | StrictMono (x ∘ σ)} =
      ⋂ a : Fin k, ⋂ b : Fin k, {x | a < b → x (σ a) < x (σ b)} := by
    ext x
    simp [StrictMono]
  rw [this]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
  by_cases hab : a < b
  · simpa [hab] using isOpen_lt (continuous_apply (σ a)) (continuous_apply (σ b))
  · simp [hab]

lemma ev_sort {X : Type*} [TopologicalSpace X] {k : ℕ} {f : X → (Fin k → ℝ)}
    (hf : Continuous f) (hinj : ∀ z, Function.Injective (f z)) (z0 : X) :
    ∀ᶠ z in 𝓝 z0, Tuple.sort (f z) = Tuple.sort (f z0) := by
  have hU : IsOpen (f ⁻¹' {x | StrictMono (x ∘ Tuple.sort (f z0))}) :=
    (isOpen_sm _).preimage hf
  filter_upwards [hU.mem_nhds (sm_sort (hinj z0))] with z hz
  exact sort_eq_of_sm hz

/-! ## Gaps -/

noncomputable def ext' {k : ℕ} (u : Fin k → ℝ) (j : ℕ) : ℝ :=
  if h : j < k then u ⟨j, h⟩ else 0

lemma ext'_eq {k : ℕ} (u : Fin k → ℝ) {j : ℕ} (h : j < k) : ext' u j = u ⟨j, h⟩ := dif_pos h

lemma cont_ext' {X : Type*} [TopologicalSpace X] {k : ℕ} {f : X → Fin k → ℝ}
    (hf : Continuous f) (j : ℕ) : Continuous fun z => ext' (f z) j := by
  by_cases h : j < k
  · simp only [ext', dif_pos h]
    exact (continuous_apply _).comp hf
  · simp only [ext', dif_neg h]
    exact continuous_const

/-- `t` lies in gap number `p` of `u`. -/
def Gap {k : ℕ} (u : Fin k → ℝ) (p : ℕ) (t : ℝ) : Prop :=
  ∀ j : Fin k, (u j < t ↔ (j : ℕ) < p) ∧ u j ≠ t

lemma gap_of_sm {k : ℕ} {u : Fin k → ℝ} (hu : StrictMono u) {t : ℝ} (ht : ∀ j, u j ≠ t) :
    Gap u (Finset.univ.filter (fun j => u j < t)).card t := by
  intro j
  refine ⟨⟨fun hj => ?_, fun hj => ?_⟩, ht j⟩
  · have hsub : Finset.Iic j ⊆ Finset.univ.filter (fun j => u j < t) := by
      intro j' hj'
      simp only [Finset.mem_Iic] at hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_le_of_lt (hu.monotone hj') hj
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · by_contra hlt
    have hle : t ≤ u j := le_of_not_gt hlt
    have hsub : Finset.univ.filter (fun j => u j < t) ⊆ Finset.Iio j := by
      intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      simp only [Finset.mem_Iio]
      exact hu.lt_iff_lt.1 (lt_of_lt_of_le hj' hle)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

lemma card_of_gap {k : ℕ} {u : Fin k → ℝ} {p : ℕ} {t : ℝ} (h : Gap u p t) (hp : p ≤ k) :
    (Finset.univ.filter (fun j => u j < t)).card = p := by
  have hf : Finset.univ.filter (fun j => u j < t) =
      Finset.univ.filter (fun j : Fin k => (j : ℕ) < p) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (h j).1
  rw [hf]
  rcases Nat.lt_or_ge p k with hlt | hge
  · have : Finset.univ.filter (fun j : Fin k => (j : ℕ) < p) = Finset.Iio ⟨p, hlt⟩ := by
      ext j
      simp [Fin.lt_def]
    rw [this, Fin.card_Iio]
  · have hpk : p = k := le_antisymm hp hge
    subst hpk
    have : Finset.univ.filter (fun j : Fin p => (j : ℕ) < p) = Finset.univ := by
      ext j
      simp
    rw [this, Finset.card_univ, Fintype.card_fin]

/-- Numeric form of a gap. -/
def GapN (m : ℕ) (u : Fin (m + 1) → ℝ) (p : ℕ) (t : ℝ) : Prop :=
  (p = 0 → t < ext' u 0) ∧ (p = m + 1 → ext' u m < t) ∧
    (p ≠ 0 → p ≠ m + 1 → ext' u (p - 1) < t ∧ t < ext' u p)

lemma gapN_of_gap {m : ℕ} {u : Fin (m + 1) → ℝ} {p : ℕ} {t : ℝ} (h : Gap u p t)
    (hp : p ≤ m + 1) : GapN m u p t := by
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h0 h1 => ⟨?_, ?_⟩⟩
  · rw [ext'_eq u (by omega : 0 < m + 1)]
    have := h ⟨0, by omega⟩
    rcases lt_or_gt_of_ne this.2 with hl | hl
    · exact absurd (this.1.1 hl) (by simp [h0])
    · exact hl
  · rw [ext'_eq u (by omega : m < m + 1)]
    exact ((h ⟨m, by omega⟩).1.2 (by simp; omega))
  · rw [ext'_eq u (by omega : p - 1 < m + 1)]
    exact ((h ⟨p - 1, by omega⟩).1.2 (by simp; omega))
  · rw [ext'_eq u (by omega : p < m + 1)]
    have := h ⟨p, by omega⟩
    rcases lt_or_gt_of_ne this.2 with hl | hl
    · exact absurd (this.1.1 hl) (by simp)
    · exact hl

lemma gap_of_gapN {m : ℕ} {u : Fin (m + 1) → ℝ} (hu : Monotone u) {p : ℕ} {t : ℝ}
    (h : GapN m u p t) (hp : p ≤ m + 1) : Gap u p t := by
  intro j
  have hj := j.2
  rcases Nat.eq_zero_or_pos p with h0 | h0
  · have ht := h.1 h0
    rw [ext'_eq u (by omega : 0 < m + 1)] at ht
    have : u ⟨0, by omega⟩ ≤ u j := hu (Fin.mk_le_mk.2 (Nat.zero_le _))
    subst h0
    refine ⟨⟨fun hlt => by linarith, fun hlt => by omega⟩, by intro he; linarith⟩
  rcases eq_or_ne p (m + 1) with h1 | h1
  · have ht := h.2.1 h1
    rw [ext'_eq u (by omega : m < m + 1)] at ht
    have : u j ≤ u ⟨m, by omega⟩ := hu (Fin.mk_le_mk.2 (by omega))
    refine ⟨⟨fun _ => by omega, fun _ => by linarith⟩, by intro he; linarith⟩
  · obtain ⟨ha, hb⟩ := h.2.2 (by omega) h1
    rw [ext'_eq u (by omega : p - 1 < m + 1)] at ha
    rw [ext'_eq u (by omega : p < m + 1)] at hb
    by_cases hjp : (j : ℕ) < p
    · have : u j ≤ u ⟨p - 1, by omega⟩ := hu (Fin.mk_le_mk.2 (by omega))
      exact ⟨⟨fun _ => hjp, fun _ => by linarith⟩, by intro he; linarith⟩
    · have : u ⟨p, by omega⟩ ≤ u j := hu (Fin.mk_le_mk.2 (by omega))
      exact ⟨⟨fun hlt => by linarith, fun hlt => absurd hlt hjp⟩, by intro he; linarith⟩

/-! ## Fiber coordinates -/

noncomputable def T (m : ℕ) (u : Fin (m + 1) → ℝ) (p : ℕ) (φ : ℝ) : ℝ :=
  if p = 0 then ext' u 0 - Real.exp φ
  else if p = m + 1 then ext' u m + Real.exp φ
  else (ext' u (p - 1) + ext' u p * Real.exp φ) / (1 + Real.exp φ)

noncomputable def F (m : ℕ) (u : Fin (m + 1) → ℝ) (p : ℕ) (t : ℝ) : ℝ :=
  if p = 0 then Real.log (ext' u 0 - t)
  else if p = m + 1 then Real.log (t - ext' u m)
  else Real.log (t - ext' u (p - 1)) - Real.log (ext' u p - t)

lemma T_F {m : ℕ} {u : Fin (m + 1) → ℝ} {p : ℕ} {t : ℝ} (h : GapN m u p t) :
    T m u p (F m u p t) = t := by
  unfold T F
  by_cases h0 : p = 0
  · simp only [h0, if_true]
    have := h.1 h0
    rw [Real.exp_log (by linarith)]
    ring
  by_cases h1 : p = m + 1
  · simp only [if_neg h0, if_pos h1]
    have := h.2.1 h1
    rw [Real.exp_log (by linarith)]
    ring
  · simp only [if_neg h0, if_neg h1]
    obtain ⟨ha, hb⟩ := h.2.2 h0 h1
    rw [Real.exp_sub, Real.exp_log (by linarith), Real.exp_log (by linarith)]
    have hb' : ext' u p - t ≠ 0 := by linarith
    have hs : 1 + (t - ext' u (p - 1)) / (ext' u p - t) ≠ 0 := by
      have : 0 < (t - ext' u (p - 1)) / (ext' u p - t) := div_pos (by linarith) (by linarith)
      linarith
    have key : ext' u (p - 1) + ext' u p * ((t - ext' u (p - 1)) / (ext' u p - t)) =
        t * (1 + (t - ext' u (p - 1)) / (ext' u p - t)) := by
      field_simp
      ring
    rw [key, mul_div_cancel_right₀ _ hs]

lemma gapN_T {m : ℕ} {u : Fin (m + 1) → ℝ} (hu : StrictMono u) {p : ℕ} (hp : p ≤ m + 1)
    (φ : ℝ) : GapN m u p (T m u p φ) := by
  have he := Real.exp_pos φ
  unfold T
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h0 h1 => ?_⟩
  · simp only [h0, if_true]
    linarith
  · have h0 : p ≠ 0 := by omega
    simp only [if_neg h0, if_pos h1]
    linarith
  · simp only [if_neg h0, if_neg h1]
    have hab : ext' u (p - 1) < ext' u p := by
      rw [ext'_eq u (by omega : p - 1 < m + 1), ext'_eq u (by omega : p < m + 1)]
      exact hu (Fin.mk_lt_mk.2 (by omega))
    have hd : 0 < 1 + Real.exp φ := by linarith
    constructor
    · rw [lt_div_iff₀ hd]
      nlinarith
    · rw [div_lt_iff₀ hd]
      nlinarith

lemma F_T {m : ℕ} {u : Fin (m + 1) → ℝ} (hu : StrictMono u) {p : ℕ} (hp : p ≤ m + 1)
    (φ : ℝ) : F m u p (T m u p φ) = φ := by
  have hg := gapN_T hu hp φ
  have he := Real.exp_pos φ
  unfold F
  by_cases h0 : p = 0
  · simp only [h0, if_true]
    unfold T
    simp only [h0, if_true]
    rw [show ext' u 0 - (ext' u 0 - Real.exp φ) = Real.exp φ by ring, Real.log_exp]
  by_cases h1 : p = m + 1
  · simp only [if_neg h0, if_pos h1]
    unfold T
    simp only [if_neg h0, if_pos h1]
    rw [show ext' u m + Real.exp φ - ext' u m = Real.exp φ by ring, Real.log_exp]
  · simp only [if_neg h0, if_neg h1]
    obtain ⟨ha, hb⟩ := hg.2.2 h0 h1
    rw [← Real.log_div (by linarith) (by linarith)]
    have hab : ext' u (p - 1) < ext' u p := by linarith
    have hd : 0 < 1 + Real.exp φ := by linarith
    have hne : ext' u p - ext' u (p - 1) ≠ 0 := by linarith
    have e1 : T m u p φ - ext' u (p - 1) =
        (ext' u p - ext' u (p - 1)) * Real.exp φ / (1 + Real.exp φ) := by
      unfold T
      simp only [if_neg h0, if_neg h1]
      field_simp
      ring
    have e2 : ext' u p - T m u p φ = (ext' u p - ext' u (p - 1)) / (1 + Real.exp φ) := by
      unfold T
      simp only [if_neg h0, if_neg h1]
      field_simp
      ring
    rw [e1, e2, div_div_div_cancel_right₀ hd.ne', mul_div_cancel_left₀ _ hne, Real.log_exp]

/-! ## Injective snoc -/

lemma inj_snoc {m : ℕ} {y : Fin m → ℝ} {t : ℝ} (hy : Function.Injective y)
    (ht : ∀ k, y k ≠ t) : Function.Injective (Fin.snoc y t : Fin (m + 1) → ℝ) := by
  intro a b hab
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => rfl
    | cast j =>
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab
      exact absurd hab.symm (ht j)
  | cast i =>
    induction b using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab
      exact absurd hab (ht i)
    | cast j =>
      simp only [Fin.snoc_castSucc] at hab
      rw [hy hab]

/-! ## Part 2b: the trivial bundle -/

section bundle

variable (m : ℕ)

abbrev P2 := partialConf (m + 1 + 1) (m + 1)
abbrev P1 := partialConf (m + 1) m

lemma inj_y (x : P2 m) : Function.Injective (forgetLast x.1) :=
  (mem_top.1 x.2).comp (Fin.castSucc_injective _)

lemma ne_t (x : P2 m) (k : Fin (m + 1)) : forgetLast x.1 k ≠ x.1 (Fin.last _) := by
  intro h
  have := (mem_top.1 x.2) h
  exact (Fin.castSucc_lt_last k).ne this

noncomputable def uu (y : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ := y ∘ Tuple.sort y

noncomputable def RR (x : P2 m) : ℕ :=
  (Finset.univ.filter (fun j => uu m (forgetLast x.1) j < x.1 (Fin.last _))).card

lemma RR_le (x : P2 m) : RR m x ≤ m + 1 :=
  (Finset.card_filter_le _ _).trans (by simp)

lemma gap_x (x : P2 m) : Gap (uu m (forgetLast x.1)) (RR m x) (x.1 (Fin.last _)) :=
  gap_of_sm (sm_sort (inj_y m x)) (fun j => ne_t m x _)

lemma cont_y : Continuous fun x : P2 m => forgetLast x.1 :=
  continuous_pi fun k => (continuous_apply _).comp continuous_subtype_val

lemma cont_y_apply (k : Fin (m + 1)) : Continuous fun x : P2 m => forgetLast x.1 k := by
  exact (continuous_apply k.castSucc).comp continuous_subtype_val

lemma cont_t : Continuous fun x : P2 m => x.1 (Fin.last _) :=
  (continuous_apply _).comp continuous_subtype_val

lemma ev_RR (x0 : P2 m) : ∀ᶠ x in 𝓝 x0, RR m x = RR m x0 := by
  have hs := ev_sort (cont_y m) (inj_y m) x0
  have hp : ∀ᶠ x in 𝓝 x0, ∀ j : Fin (m + 1),
      (forgetLast x.1 (Tuple.sort (forgetLast x0.1) j) < x.1 (Fin.last _) ↔
        forgetLast x0.1 (Tuple.sort (forgetLast x0.1) j) < x0.1 (Fin.last _)) := by
    rw [Filter.eventually_all]
    intro j
    have ha : Continuous fun x : P2 m => forgetLast x.1 (Tuple.sort (forgetLast x0.1) j) :=
      cont_y_apply m _
    rcases lt_or_gt_of_ne (ne_t m x0 (Tuple.sort (forgetLast x0.1) j)) with hl | hl
    · filter_upwards [ha.continuousAt.eventually_lt (cont_t m).continuousAt hl] with x hx
      exact ⟨fun _ => hl, fun _ => hx⟩
    · filter_upwards [(cont_t m).continuousAt.eventually_lt ha.continuousAt hl] with x hx
      exact ⟨fun h => absurd h (not_lt.2 hx.le), fun h => absurd h (not_lt.2 hl.le)⟩
  filter_upwards [hs, hp] with x hx hpx
  unfold RR uu
  rw [hx]
  congr 1
  exact Finset.filter_congr (fun j _ => hpx j)

noncomputable def fwd (x : P2 m) : P1 m × (Fin (m + 1 + 1) × ℝ) :=
  (⟨forgetLast x.1, mem_top.2 (inj_y m x)⟩,
    (⟨RR m x, by have := RR_le m x; omega⟩,
      F m (uu m (forgetLast x.1)) (RR m x) (x.1 (Fin.last _))))

lemma T_mem (z : P1 m × (Fin (m + 1 + 1) × ℝ)) :
    (Fin.snoc z.1.1 (T m (uu m z.1.1) z.2.1 z.2.2) : Fin (m + 1 + 1) → ℝ) ∈
      partialConf (m + 1 + 1) (m + 1) := by
  rw [mem_top]
  have hinj := mem_top.1 z.1.2
  have hsm := sm_sort hinj
  have hg := gap_of_gapN hsm.monotone (gapN_T hsm (by omega : (z.2.1 : ℕ) ≤ m + 1) z.2.2)
    (by omega)
  refine inj_snoc hinj fun k => ?_
  have := (hg ((Tuple.sort z.1.1).symm k)).2
  simpa [uu] using this

noncomputable def bwd (z : P1 m × (Fin (m + 1 + 1) × ℝ)) : P2 m :=
  ⟨Fin.snoc z.1.1 (T m (uu m z.1.1) z.2.1 z.2.2), T_mem m z⟩

lemma cont_fwd : Continuous (fwd m) := by
  refine continuous_iff_continuousAt.2 fun x0 => ?_
  have h1 : ContinuousAt (fun x : P2 m => (⟨forgetLast x.1, mem_top.2 (inj_y m x)⟩ : P1 m)) x0 :=
    ((cont_y m).subtype_mk _).continuousAt
  have h2 : ContinuousAt (fun x : P2 m =>
      (⟨RR m x, by have := RR_le m x; omega⟩ : Fin (m + 1 + 1))) x0 := by
    have hb : RR m x0 < m + 1 + 1 := by have := RR_le m x0; omega
    refine (continuousAt_const (y := (⟨RR m x0, hb⟩ : Fin (m + 1 + 1)))).congr ?_
    filter_upwards [ev_RR m x0] with x hx
    exact Fin.ext hx.symm
  have h3 : ContinuousAt (fun x : P2 m =>
      F m (uu m (forgetLast x.1)) (RR m x) (x.1 (Fin.last _))) x0 := by
    set τ := Tuple.sort (forgetLast x0.1)
    set p0 := RR m x0
    have hg := gapN_of_gap (gap_x m x0) (RR_le m x0)
    have hev : (fun x : P2 m => F m (forgetLast x.1 ∘ τ) p0 (x.1 (Fin.last _))) =ᶠ[𝓝 x0]
        (fun x : P2 m => F m (uu m (forgetLast x.1)) (RR m x) (x.1 (Fin.last _))) := by
      filter_upwards [ev_sort (cont_y m) (inj_y m) x0, ev_RR m x0] with x hx hr
      simp only [uu, hx, hr, τ, p0]
    refine ContinuousAt.congr ?_ hev
    have hu : Continuous fun x : P2 m => forgetLast x.1 ∘ τ :=
      continuous_pi fun k => cont_y_apply m _
    have hx0 : uu m (forgetLast x0.1) = forgetLast x0.1 ∘ τ := rfl
    rw [hx0] at hg
    unfold F
    by_cases h0 : p0 = 0
    · simp only [if_pos h0]
      have := hg.1 h0
      exact ((cont_ext' hu 0).sub (cont_t m)).continuousAt.log (sub_pos.2 this).ne'
    by_cases h1 : p0 = m + 1
    · simp only [if_neg h0, if_pos h1]
      have := hg.2.1 h1
      exact ((cont_t m).sub (cont_ext' hu m)).continuousAt.log (sub_pos.2 this).ne'
    · simp only [if_neg h0, if_neg h1]
      obtain ⟨ha, hb⟩ := hg.2.2 h0 h1
      exact (((cont_t m).sub (cont_ext' hu _)).continuousAt.log (sub_pos.2 ha).ne').sub
        (((cont_ext' hu _).sub (cont_t m)).continuousAt.log (sub_pos.2 hb).ne')
  exact h1.prodMk (h2.prodMk h3)

lemma cont_bwd : Continuous (bwd m) := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.finSnoc (A := fun _ => ℝ) (continuous_subtype_val.comp continuous_fst) ?_
  refine continuous_iff_continuousAt.2 fun z0 => ?_
  have hY : Continuous fun z : P1 m × (Fin (m + 1 + 1) × ℝ) => z.1.1 :=
    continuous_subtype_val.comp continuous_fst
  set τ := Tuple.sort z0.1.1
  set p0 := z0.2.1
  have hev : (fun z : P1 m × (Fin (m + 1 + 1) × ℝ) => T m (z.1.1 ∘ τ) p0 z.2.2) =ᶠ[𝓝 z0]
      (fun z => T m (uu m z.1.1) z.2.1 z.2.2) := by
    have hp : ∀ᶠ z in 𝓝 z0, z.2.1 = p0 :=
      ((isOpen_discrete {p0}).preimage (continuous_fst.comp continuous_snd)).mem_nhds rfl
    filter_upwards [ev_sort hY (fun z => mem_top.1 z.1.2) z0, hp] with z hz hpz
    simp only [uu, hz, hpz, τ]
  refine ContinuousAt.congr ?_ hev
  refine Continuous.continuousAt ?_
  have hu : Continuous fun z : P1 m × (Fin (m + 1 + 1) × ℝ) => z.1.1 ∘ τ :=
    continuous_pi fun k => (continuous_apply _).comp hY
  have hφ : Continuous fun z : P1 m × (Fin (m + 1 + 1) × ℝ) => z.2.2 :=
    continuous_snd.comp continuous_snd
  unfold T
  by_cases h0 : (p0 : ℕ) = 0
  · simp only [if_pos h0]
    exact (cont_ext' hu 0).sub (Real.continuous_exp.comp hφ)
  by_cases h1 : (p0 : ℕ) = m + 1
  · simp only [if_neg h0, if_pos h1]
    exact (cont_ext' hu m).add (Real.continuous_exp.comp hφ)
  · simp only [if_neg h0, if_neg h1]
    exact ((cont_ext' hu _).add ((cont_ext' hu _).mul (Real.continuous_exp.comp hφ))).div
      (continuous_const.add (Real.continuous_exp.comp hφ))
      (fun z => by have := Real.exp_pos z.2.2; linarith)

lemma bwd_fwd (x : P2 m) : bwd m (fwd m x) = x := by
  apply Subtype.ext
  simp only [bwd, fwd]
  rw [T_F (gapN_of_gap (gap_x m x) (RR_le m x))]
  exact Fin.snoc_init_self x.1

lemma fwd_bwd (z : P1 m × (Fin (m + 1 + 1) × ℝ)) : fwd m (bwd m z) = z := by
  obtain ⟨⟨y, hy⟩, ⟨p, φ⟩⟩ := z
  have hinj := mem_top.1 hy
  have hsm := sm_sort hinj
  have hp : (p : ℕ) ≤ m + 1 := by omega
  have hgN := gapN_T hsm hp φ
  have hg := gap_of_gapN hsm.monotone hgN hp
  have hfl : forgetLast (bwd m (⟨y, hy⟩, (p, φ))).1 = y := forgetLast_snoc _ _
  have hlast : (bwd m (⟨y, hy⟩, (p, φ))).1 (Fin.last _) = T m (uu m y) p φ := snoc_last' _ _
  have hR : RR m (bwd m (⟨y, hy⟩, (p, φ))) = p := by
    unfold RR
    rw [hfl, hlast]
    exact card_of_gap hg hp
  refine Prod.ext (Subtype.ext hfl) (Prod.ext (Fin.ext hR) ?_)
  simp only [fwd]
  rw [hR, hfl, hlast]
  exact F_T hsm hp φ

noncomputable def bundleH : P2 m ≃ₜ P1 m × (Fin (m + 1 + 1) × ℝ) where
  toFun := fwd m
  invFun := bwd m
  left_inv := bwd_fwd m
  right_inv := fwd_bwd m
  continuous_toFun := cont_fwd m
  continuous_invFun := cont_bwd m

lemma bundle :
    ∃ e : partialConf (m + 1 + 1) (m + 1) ≃ₜ partialConf (m + 1) m × (Fin (m + 1 + 1) × ℝ),
      ∀ x : partialConf (m + 1 + 1) (m + 1), (e x).1.1 = forgetLast x.1 :=
  ⟨bundleH m, fun _ => rfl⟩

end bundle

/-! ## Part 2a -/

lemma conf10 : partialConf 1 0 = Set.univ := by
  unfold partialConf
  rw [diag0 1 le_rfl]
  exact Set.compl_empty

noncomputable def snocH (m : ℕ) : (Fin (m + 1) → ℝ) × ℝ ≃ₜ (Fin (m + 1 + 1) → ℝ) where
  toFun p := Fin.snoc p.1 p.2
  invFun x := (fun k => x k.castSucc, x (Fin.last _))
  left_inv p := by
    obtain ⟨a, b⟩ := p
    refine Prod.ext ?_ ?_
    · funext k
      simp
    · simp
  right_inv x := Fin.snoc_init_self x
  continuous_toFun := Continuous.finSnoc (A := fun _ => ℝ) continuous_fst continuous_snd
  continuous_invFun := (continuous_pi fun k => continuous_apply _).prodMk (continuous_apply _)

noncomputable def rearr (m : ℕ) :
    (Fin (Nat.factorial (m + 1)) × (Fin (m + 1) → ℝ)) × (Fin (m + 1 + 1) × ℝ) ≃ₜ
      Fin (Nat.factorial (m + 1 + 1)) × (Fin (m + 1 + 1) → ℝ) := by
  let E : Fin (Nat.factorial (m + 1)) × Fin (m + 1 + 1) ≃ Fin (Nat.factorial (m + 1 + 1)) :=
    finProdFinEquiv.trans (finCongr (by rw [Nat.factorial_succ (m + 1)]; ring))
  exact
  { toFun := fun q => (E (q.1.1, q.2.1), snocH m (q.1.2, q.2.2))
    invFun := fun r => (((E.symm r.1).1, ((snocH m).symm r.2).1),
      ((E.symm r.1).2, ((snocH m).symm r.2).2))
    left_inv := fun q => by simp
    right_inv := fun r => by simp
    continuous_toFun := by
      refine Continuous.prodMk ?_ ?_
      · exact (continuous_of_discreteTopology (f := E)).comp
          ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
      · exact (snocH m).continuous.comp
          ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
    continuous_invFun := by
      have hE : Continuous fun r : Fin (Nat.factorial (m + 1 + 1)) × (Fin (m + 1 + 1) → ℝ) =>
          E.symm r.1 := (continuous_of_discreteTopology (f := E.symm)).comp continuous_fst
      have hS : Continuous fun r : Fin (Nat.factorial (m + 1 + 1)) × (Fin (m + 1 + 1) → ℝ) =>
          (snocH m).symm r.2 := (snocH m).symm.continuous.comp continuous_snd
      exact ((continuous_fst.comp hE).prodMk (continuous_fst.comp hS)).prodMk
        ((continuous_snd.comp hE).prodMk (continuous_snd.comp hS)) }

lemma part2a_aux (m : ℕ) :
    Nonempty (partialConf (m + 1) m ≃ₜ Fin (Nat.factorial (m + 1)) × (Fin (m + 1) → ℝ)) := by
  induction m with
  | zero =>
    refine ⟨(Homeomorph.setCongr conf10).trans ((Homeomorph.Set.univ _).trans ?_)⟩
    exact (Homeomorph.uniqueProd (Fin 1) _).symm.trans
      (Homeomorph.prodCongr (finCongr (by simp)).toHomeomorphOfDiscrete (Homeomorph.refl _))
  | succ m ih =>
    obtain ⟨e1⟩ := ih
    exact ⟨(bundleH m).trans ((e1.prodCongr (Homeomorph.refl _)).trans (rearr m))⟩

/-! ## Part 3 -/

section sphere

variable {n : ℕ}

noncomputable def mean (x : Fin n → ℝ) : ℝ := (∑ k, x k) / n
noncomputable def cen (x : Fin n → ℝ) : Fin n → ℝ := fun k => x k - mean x
noncomputable def rad (x : Fin n → ℝ) : ℝ := Real.sqrt (∑ k, (cen x k) ^ 2)
noncomputable def nrm (x : Fin n → ℝ) : Fin n → ℝ := fun k => cen x k / rad x

lemma nonconst_of_conf1 {x : Fin n → ℝ} (hx : x ∈ partialConf n 1) : ∃ a b, x a ≠ x b := by
  rw [mem_conf] at hx
  unfold distinctCount at hx
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 hx
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hu hv
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := hv
  exact ⟨a, b, huv⟩

lemma conf1_of_nonconst {x : Fin n → ℝ} (a b : Fin n) (h : x a ≠ x b) :
    x ∈ partialConf n 1 := by
  rw [mem_conf]
  unfold distinctCount
  exact Finset.one_lt_card.2 ⟨x a, by simp, x b, by simp, h⟩

lemma sum_cen (hn : n ≠ 0) (x : Fin n → ℝ) : ∑ k, cen x k = 0 := by
  unfold cen mean
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp
  ring

lemma rad_pos {x : Fin n → ℝ} (hx : x ∈ partialConf n 1) : 0 < rad x := by
  obtain ⟨a, b, hab⟩ := nonconst_of_conf1 hx
  unfold rad
  apply Real.sqrt_pos.2
  by_contra hle
  push_neg at hle
  have h0 : ∀ k, cen x k = 0 := by
    intro k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (cen x k))).1
      (le_antisymm hle (Finset.sum_nonneg fun k _ => sq_nonneg _)) k (Finset.mem_univ _)
    simpa using this
  apply hab
  have ha := h0 a
  have hb := h0 b
  unfold cen at ha hb
  linarith

lemma nrm_mem (hn : 2 ≤ n) {x : Fin n → ℝ} (hx : x ∈ partialConf n 1) :
    nrm x ∈ zeroSumSphere n := by
  have hr := rad_pos hx
  refine ⟨?_, ?_⟩
  · unfold nrm
    rw [← Finset.sum_div, sum_cen (by omega), zero_div]
  · unfold nrm
    simp only [div_pow]
    rw [← Finset.sum_div]
    have : rad x ^ 2 = ∑ k, cen x k ^ 2 := by
      unfold rad
      exact Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)
    rw [← this]
    exact div_self (by positivity)

lemma sph_conf (hn : 2 ≤ n) {v : Fin n → ℝ} (hv : v ∈ zeroSumSphere n) :
    v ∈ partialConf n 1 := by
  by_contra hc
  have hc' : distinctCount v ≤ 1 := by
    rw [mem_conf] at hc
    omega
  unfold distinctCount at hc'
  have hall : ∀ k, v k = v ⟨0, by omega⟩ := fun k =>
    Finset.card_le_one.1 hc' _ (by simp) _ (by simp)
  have hs := hv.1
  have hq := hv.2
  simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs hq
  have hn' : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    linarith
  have h0 : v ⟨0, by omega⟩ = 0 := by
    rcases mul_eq_zero.1 hs with h | h
    · exact absurd h hn'
    · exact h
  rw [h0] at hq
  simp at hq

lemma nrm_sph (hn : 2 ≤ n) {v : Fin n → ℝ} (hv : v ∈ zeroSumSphere n) : nrm v = v := by
  have hm : mean v = 0 := by
    unfold mean
    rw [hv.1, zero_div]
  have hc : cen v = v := by
    funext k
    simp [cen, hm]
  have hr : rad v = 1 := by
    unfold rad
    rw [hc, hv.2, Real.sqrt_one]
  funext k
  simp [nrm, hr, hc]

lemma cont_cen (k : Fin n) : Continuous (fun x : Fin n → ℝ => cen x k) := by
  unfold cen mean
  exact (continuous_apply k).sub
    ((continuous_finset_sum _ fun j _ => continuous_apply j).div_const _)

lemma cont_rad : Continuous (fun x : Fin n → ℝ => rad x) := by
  unfold rad
  exact Real.continuous_sqrt.comp (continuous_finset_sum _ fun k _ => (cont_cen k).pow 2)

lemma cont_nrm : Continuous (fun x : partialConf n 1 => nrm x.1) := by
  refine continuous_pi fun k => ?_
  exact ((cont_cen k).comp continuous_subtype_val).div (cont_rad.comp continuous_subtype_val)
    (fun x => (rad_pos x.2).ne')

lemma H_mem {x : Fin n → ℝ} (hx : x ∈ partialConf n 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (fun k => (1 - t) * nrm x k + t * x k) ∈ partialConf n 1 := by
  obtain ⟨a, b, hab⟩ := nonconst_of_conf1 hx
  have hr := rad_pos hx
  refine conf1_of_nonconst a b ?_
  intro he
  have hc : 0 < (1 - t) / rad x + t := by
    rcases eq_or_lt_of_le ht0 with h | h
    · rw [← h]
      simp only [sub_zero, add_zero]
      positivity
    · have : 0 ≤ (1 - t) / rad x := div_nonneg (by linarith) hr.le
      linarith
  have hid : (1 - t) * nrm x a + t * x a - ((1 - t) * nrm x b + t * x b) =
      ((1 - t) / rad x + t) * (x a - x b) := by
    unfold nrm cen
    field_simp
    ring
  have : ((1 - t) / rad x + t) * (x a - x b) = 0 := by
    rw [← hid]
    have he' : (1 - t) * nrm x a + t * x a = (1 - t) * nrm x b + t * x b := he
    rw [he']
    ring
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact hab (by linarith)

noncomputable def part3he (hn : 2 ≤ n) :
    ContinuousMap.HomotopyEquiv (partialConf n 1) (zeroSumSphere n) where
  toFun := ⟨fun x => ⟨nrm x.1, nrm_mem hn x.2⟩, cont_nrm.subtype_mk _⟩
  invFun := ⟨fun v => ⟨v.1, sph_conf hn v.2⟩, continuous_subtype_val.subtype_mk _⟩
  left_inv := ⟨{
    toFun := fun q => ⟨fun k => (1 - q.1.1) * nrm q.2.1 k + q.1.1 * q.2.1 k,
      H_mem q.2.2 q.1.2.1 q.1.2.2⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
      have ht : Continuous fun q : unitInterval × partialConf n 1 => (q.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub ht).mul ((continuous_apply k).comp
        (cont_nrm.comp continuous_snd))).add (ht.mul ((continuous_apply k).comp
          (continuous_subtype_val.comp continuous_snd)))
    map_zero_left := fun x => by
      apply Subtype.ext
      funext k
      simp
    map_one_left := fun x => by
      apply Subtype.ext
      funext k
      simp }⟩
  right_inv := by
    have : (ContinuousMap.mk (fun x : partialConf n 1 => (⟨nrm x.1, nrm_mem hn x.2⟩ :
        zeroSumSphere n)) (cont_nrm.subtype_mk _)).comp
        ⟨fun v => ⟨v.1, sph_conf hn v.2⟩, continuous_subtype_val.subtype_mk _⟩ =
        ContinuousMap.id _ := by
      ext v k
      simp [nrm_sph hn v.2]
    rw [this]

end sphere

/-! ## Part 4 -/

noncomputable def W {n i : ℕ} (p : Fin n → Fin i) (x : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.range ((LinearMap.funLeft ℝ ℝ p).coprod (LinearMap.toSpanSingleton ℝ (Fin n → ℝ) x))

lemma W_ne_top {n i : ℕ} (p : Fin n → Fin i) (x : Fin n → ℝ) (h : i + 2 ≤ n) : W p x ≠ ⊤ := by
  intro htop
  have h1 : Module.finrank ℝ (W p x) ≤ i + 1 := by
    unfold W
    refine (LinearMap.finrank_range_le _).trans ?_
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
  rw [htop, finrank_top, Module.finrank_fin_fun] at h1
  omega

lemma mem_W {n i : ℕ} {p : Fin n → Fin i} {x z w : Fin n → ℝ} {a b : ℝ} (hb : b ≠ 0)
    (hw : w ∈ partitionSubspace p) (h : a • x + b • z = w) : z ∈ W p x := by
  classical
  have hw' : ∀ c d, p c = p d → w c = w d := hw
  let f : Fin i → ℝ := fun j => if hj : ∃ c, p c = j then w hj.choose else 0
  have hf : ∀ k, f (p k) = w k := by
    intro k
    have hj : ∃ c, p c = p k := ⟨k, rfl⟩
    simp only [f, dif_pos hj]
    exact hw' _ _ hj.choose_spec
  refine ⟨(b⁻¹ • f, -(b⁻¹ * a)), ?_⟩
  funext k
  have hk := congrFun h k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
  simp only [LinearMap.coprod_apply, LinearMap.funLeft_apply, LinearMap.toSpanSingleton_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hf k, ← hk]
  field_simp
  ring

lemma seg_sub {n i : ℕ} {w z : Fin n → ℝ} (hw : w ∈ partialConf n i)
    (hz : ∀ p : Fin n → Fin i, z ∉ W p w) : segment ℝ w z ⊆ partialConf n i := by
  rintro v ⟨a, b, ha, hb, hab, rfl⟩
  intro hv
  rw [diag_eq_union] at hv
  simp only [Set.mem_iUnion, SetLike.mem_coe] at hv
  obtain ⟨p, hp⟩ := hv
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    rw [hb0, ha1, one_smul, zero_smul, add_zero] at hp
    apply hw
    rw [diag_eq_union]
    simp only [Set.mem_iUnion, SetLike.mem_coe]
    exact ⟨p, hp⟩
  · exact hz p (mem_W hb0 hp rfl)

lemma pc {n i : ℕ} (hn : i + 2 ≤ n) : IsPathConnected (partialConf n i) := by
  rw [isPathConnected_iff]
  refine ⟨⟨fun k => (k : ℝ), ?_⟩, fun x hx y hy => ?_⟩
  · rw [mem_conf]
    have : distinctCount (fun k : Fin n => ((k : ℕ) : ℝ)) = n :=
      (dc_eq_iff _).2 fun a b h => Fin.ext (by exact_mod_cast h)
    omega
  · obtain ⟨z, hz⟩ : ∃ z, ∀ q : Bool × (Fin n → Fin i),
        z ∉ W q.2 (if q.1 then x else y) := by
      by_contra hcon
      push_neg at hcon
      have hcov : ⋃ q : Bool × (Fin n → Fin i),
          (W q.2 (if q.1 then x else y) : Set (Fin n → ℝ)) = Set.univ := by
        ext z
        simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_univ, iff_true]
        exact hcon z
      obtain ⟨q, hq⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
      exact W_ne_top _ _ hn hq
    have hx' := seg_sub hx (fun p => by simpa using hz (true, p))
    have hy' := seg_sub hy (fun p => by simpa using hz (false, p))
    exact (JoinedIn.of_segment_subset hx').trans
      (JoinedIn.of_segment_subset (segment_symm ℝ y z ▸ hy'))

/-! ## Part 5 -/

lemma pcs_of_he {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : ContinuousMap.HomotopyEquiv X Y) [PathConnectedSpace Y] : PathConnectedSpace X := by
  obtain ⟨H⟩ := h.left_inv
  have key : ∀ x, Joined (h.invFun (h.toFun x)) x := fun x =>
    ⟨{ toFun := fun t => H (t, x)
       continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
       source' := by simp
       target' := by simp }⟩
  obtain ⟨y0⟩ := PathConnectedSpace.nonempty (X := Y)
  refine ⟨⟨h.invFun y0⟩, fun x y => ?_⟩
  exact ((key x).symm.trans ((PathConnectedSpace.joined (h.toFun x) (h.toFun y)).map
    h.invFun.continuous)).trans (key y)

noncomputable def y1 (n i : ℕ) : Fin n → ℝ := fun k => ((min (k : ℕ) (i - 1) : ℕ) : ℝ)
noncomputable def y2 (n : ℕ) : Fin n → ℝ := fun k => ((k : ℕ) : ℝ)

lemma dc_y1 {n i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) : distinctCount (y1 n i) = i := by
  have himg : Finset.univ.image (y1 n i) = (Finset.range i).image (fun j : ℕ => (j : ℝ)) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range, y1]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨min k (i - 1), by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      refine ⟨⟨j, by omega⟩, ?_⟩
      simp only
      rw [Nat.min_eq_left (by omega)]
  unfold distinctCount
  rw [himg, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]

lemma dc_y2 (n : ℕ) : distinctCount (y2 n) = n :=
  (dc_eq_iff _).2 fun a b h => Fin.ext (by
    have h' : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := h
    exact_mod_cast h')

noncomputable def fib2 (n i : ℕ) (h : i + 1 ≤ n) :
    {x : partialConf (n + 1) i | forgetLast x.1 = y2 n} ≃ₜ ℝ where
  toFun x := x.1.1 (Fin.last n)
  invFun t := ⟨⟨Fin.snoc (y2 n) t, by
      rw [mem_conf]
      have := dc_forget_le (Fin.snoc (y2 n) t : Fin (n + 1) → ℝ)
      rw [forgetLast_snoc, dc_y2] at this
      omega⟩, forgetLast_snoc _ _⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    have hx : forgetLast x.1.1 = y2 n := x.2
    exact (congrArg (fun y => (Fin.snoc y (x.1.1 (Fin.last n)) : Fin (n + 1) → ℝ)) hx.symm).trans
      (Fin.snoc_init_self x.1.1)
  right_inv t := by simp
  continuous_toFun := (continuous_apply _).comp (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun :=
    ((Continuous.finSnoc (A := fun _ => ℝ) continuous_const continuous_id).subtype_mk _).subtype_mk _

lemma part5 (n i : ℕ) (h1 : 1 ≤ i) (h2 : i + 1 ≤ n) :
      (∀ x : partialConf (n + 1) i, forgetLast x.1 ∈ partialConf n (i - 1)) ∧
      (∀ y ∈ partialConf n (i - 1),
        ∃ x : partialConf (n + 1) i, forgetLast x.1 = y) ∧
      IsPathConnected (partialConf n (i - 1)) ∧
      ∃ y₁ y₂ : partialConf n (i - 1),
        distinctCount y₁.1 = i ∧
        i + 1 ≤ distinctCount y₂.1 ∧
        ¬ IsPathConnected { x : partialConf (n + 1) i | forgetLast x.1 = y₁.1 } ∧
        Nonempty ({ x : partialConf (n + 1) i | forgetLast x.1 = y₂.1 } ≃ₜ ℝ) ∧
        IsEmpty (ContinuousMap.HomotopyEquiv
          { x : partialConf (n + 1) i | forgetLast x.1 = y₁.1 }
          { x : partialConf (n + 1) i | forgetLast x.1 = y₂.1 }) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have hx := x.2
    rw [mem_conf] at hx ⊢
    have := dc_le_forget x.1
    omega
  · intro y hy
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (Finset.univ.image y)
    refine ⟨⟨Fin.snoc y t, ?_⟩, forgetLast_snoc _ _⟩
    rw [mem_conf] at hy ⊢
    rw [dc_eq_of_notMem _ (by rw [forgetLast_snoc, snoc_last']; exact ht), forgetLast_snoc]
    omega
  · rcases Nat.lt_or_ge 1 i with h | h
    · exact pc (by omega)
    · have hi : i = 1 := by omega
      subst hi
      have : partialConf n (1 - 1) = Set.univ := by
        show partialConf n 0 = Set.univ
        unfold partialConf
        rw [diag0 n (by omega)]
        exact Set.compl_empty
      rw [this]
      exact isPathConnected_univ
  · have hy1 : y1 n i ∈ partialConf n (i - 1) := by
      rw [mem_conf, dc_y1 h1 (by omega)]
      omega
    have hy2 : y2 n ∈ partialConf n (i - 1) := by
      rw [mem_conf, dc_y2]
      omega
    refine ⟨⟨y1 n i, hy1⟩, ⟨y2 n, hy2⟩, dc_y1 h1 (by omega), by rw [dc_y2]; omega, ?_⟩
    have hdc1 := dc_y1 (n := n) h1 (by omega)
    have hnot : ¬ IsPathConnected {x : partialConf (n + 1) i | forgetLast x.1 = y1 n i} := by
      intro hS
      have hn1 : (-1 : ℝ) ∉ Finset.univ.image (y1 n i) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro k hk
        have : (0 : ℝ) ≤ y1 n i k := Nat.cast_nonneg _
        linarith
      have hni : (i : ℝ) ∉ Finset.univ.image (y1 n i) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro k hk
        have : y1 n i k ≤ ((i - 1 : ℕ) : ℝ) := Nat.cast_le.2 (min_le_right _ _)
        have h' : ((i - 1 : ℕ) : ℝ) < i := by
          have : i - 1 < i := by omega
          exact_mod_cast this
        linarith
      have mk : ∀ t : ℝ, t ∉ Finset.univ.image (y1 n i) →
          (Fin.snoc (y1 n i) t : Fin (n + 1) → ℝ) ∈ partialConf (n + 1) i := by
        intro t ht
        rw [mem_conf, dc_eq_of_notMem _ (by rw [forgetLast_snoc, snoc_last']; exact ht),
          forgetLast_snoc, hdc1]
        omega
      let xa : partialConf (n + 1) i := ⟨Fin.snoc (y1 n i) (-1), mk _ hn1⟩
      let xb : partialConf (n + 1) i := ⟨Fin.snoc (y1 n i) (i : ℝ), mk _ hni⟩
      have hxa : xa ∈ {x : partialConf (n + 1) i | forgetLast x.1 = y1 n i} := forgetLast_snoc _ _
      have hxb : xb ∈ {x : partialConf (n + 1) i | forgetLast x.1 = y1 n i} := forgetLast_snoc _ _
      let hf : partialConf (n + 1) i → ℝ := fun x => x.1 (Fin.last n)
      have hc : Continuous hf := (continuous_apply _).comp continuous_subtype_val
      have hsub := (hS.isConnected.isPreconnected.image hf hc.continuousOn).Icc_subset
        (Set.mem_image_of_mem hf hxa) (Set.mem_image_of_mem hf hxb)
      have hfa : hf xa = -1 := snoc_last' _ _
      have hfb : hf xb = i := snoc_last' _ _
      rw [hfa, hfb] at hsub
      have h0 : (0 : ℝ) ∈ hf '' {x : partialConf (n + 1) i | forgetLast x.1 = y1 n i} :=
        hsub ⟨by norm_num, Nat.cast_nonneg _⟩
      obtain ⟨x, hxS, hx0⟩ := h0
      have hx := x.2
      rw [mem_conf] at hx
      have hfl : forgetLast x.1 = y1 n i := hxS
      have hmem : x.1 (Fin.last n) ∈ Finset.univ.image (forgetLast x.1) := by
        rw [hfl]
        have : hf x = 0 := hx0
        simp only [hf] at this
        rw [this]
        exact Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [y1]⟩
      rw [dc_eq_of_mem _ hmem, hfl, hdc1] at hx
      omega
    refine ⟨hnot, ⟨fib2 n i h2⟩, ⟨fun he => ?_⟩⟩
    haveI : PathConnectedSpace {x : partialConf (n + 1) i | forgetLast x.1 = y2 n} :=
      (fib2 n i h2).symm.surjective.pathConnectedSpace (fib2 n i h2).symm.continuous
    exact hnot (isPathConnected_iff_pathConnectedSpace.2 (pcs_of_he he))

end OMA.P_mo_394790

open OMA.P_mo_394790
theorem OMA.solution : type_of% @OMA.S_mo_394790.main := by
  refine ⟨⟨diag0, diag_univ, diag_eq_union⟩, ⟨fun n hn => ?_, fun n hn => ?_⟩,
    fun n hn => ⟨part3he hn⟩, fun n i _ h2 => pc h2, part5⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa using part2a_aux m
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa using bundle m
