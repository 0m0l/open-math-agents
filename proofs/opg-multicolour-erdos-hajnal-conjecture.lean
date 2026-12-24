import OMAStatements.S_opg_multicolour_erdos_hajnal_conjecture

/-!
A grid construction and a chart amplification for the three-colour double path.
The amplification follows Sepehr Hajebi, Lexicographic amplification for directed
hypergraphs (arXiv:2612.06264), with a grid seed and a simultaneous translation sampler.
-/

namespace OMA.MulticolourCounterexample

open scoped BigOperators Classical
open Finset

noncomputable section

private abbrev Digit := ZMod 256
private abbrev Grid := Digit × Digit
private abbrev Word (t : ℕ) := Fin t → Grid
private abbrev Product (s t : ℕ) := Fin s → Word t

private def fraction {α : Type} [Fintype α] (S : Finset α) : ℝ :=
  (S.card : ℝ) / Fintype.card α

private noncomputable def satisfying {α : Type} [Fintype α] (P : α → Prop) : Finset α :=
  @Finset.filter α P (Classical.decPred P) Finset.univ

private def probability {α : Type} [Fintype α] (P : α → Prop) : ℝ :=
  fraction (satisfying P)

private def Stable {α : Type} (R : α → α → α → Prop) (S : Finset α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ R x y z

private def StableTuple {α ι : Type} (R : α → α → α → Prop) (x : ι → α) : Prop :=
  ∀ i j k, ¬ R (x i) (x j) (x k)

private def gridColour (x y : Grid) : Fin 3 :=
  if x = y then 2 else if x.1 = y.1 then 0 else if x.2 = y.2 then 1 else 2

private def corner (x y z : Grid) : Prop :=
  x.1 = y.1 ∧ x.2 = z.2 ∧ x.2 ≠ y.2 ∧ x.1 ≠ z.1

private def lexColour : {t : ℕ} → Word t → Word t → Fin 3
  | 0, _, _ => 2
  | _ + 1, x, y =>
    if x 0 = y 0 then lexColour (Fin.tail x) (Fin.tail y) else gridColour (x 0) (y 0)

private def LexCorner {t : ℕ} (x y z : Word t) : Prop :=
  ∃ j, (∀ i < j, x i = y i ∧ x i = z i) ∧ corner (x j) (y j) (z j)

private def StrongCorner {t : ℕ} (x y z : Word t) : Prop :=
  (∀ i, (x i = y i ∧ x i = z i) ∨ corner (x i) (y i) (z i)) ∧
    ∃ i, corner (x i) (y i) (z i)

private def differing {t : ℕ} (x y : Word t) : Finset (Fin t) :=
  satisfying (fun i => x i ≠ y i)

private def ThinCorner {t : ℕ} (q : ℕ) (x y z : Word t) : Prop :=
  StrongCorner x y z ∧ q ≤ (differing x y).card

private def TensorCorner {s t : ℕ} (x y z : Product s t) : Prop :=
  ∀ i, LexCorner (x i) (y i) (z i)

private def pathColour (a b : Fin 4) : Fin 3 :=
  if a.val + 1 = b.val ∨ b.val + 1 = a.val then 0 else 1

private theorem pathColour_comm (a b : Fin 4) : pathColour a b = pathColour b a := by
  simp [pathColour, or_comm]

private theorem gridColour_comm (x y : Grid) : gridColour x y = gridColour y x := by
  simp [gridColour, eq_comm]

private theorem lexColour_comm {t : ℕ} (x y : Word t) : lexColour x y = lexColour y x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases h : x 0 = y 0
    · rw [lexColour, lexColour, if_pos h, if_pos h.symm]
      exact ih (Fin.tail x) (Fin.tail y)
    · rw [lexColour, lexColour, if_neg h, if_neg (Ne.symm h)]
      exact gridColour_comm _ _

private theorem corner_translate (x y z g : Grid) (h : corner x y z) :
    corner (x + g) (y + g) (z + g) := by
  obtain ⟨hr, hc, hy, hz⟩ := h
  exact ⟨congrArg (· + g.1) hr, congrArg (· + g.2) hc,
    fun h => hy (add_right_cancel h), fun h => hz (add_right_cancel h)⟩

private theorem lexColour_first {t : ℕ} (x y : Word t) (j : Fin t)
    (hj : x j ≠ y j) (hpre : ∀ i < j, x i = y i) :
    lexColour x y = gridColour (x j) (y j) := by
  induction t with
  | zero => exact Fin.elim0 j
  | succ t ih =>
    refine Fin.cases ?_ (fun k => ?_) j hj hpre
    · intro h _
      simp [lexColour, h]
    · intro h h'
      rw [lexColour, if_pos (h' 0 (by change 0 < k.val + 1; omega))]
      exact ih (Fin.tail x) (Fin.tail y) k h (fun l hl => h' l.succ (Fin.succ_lt_succ_iff.mpr hl))

private theorem lexCorners_colours {t : ℕ} {x y z : Word t} (h : LexCorner x y z) :
    lexColour x y = 0 ∧ lexColour x z = 1 ∧ lexColour y z = 2 ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨j, hpre, hc⟩ := h
  obtain ⟨hr, hs, hcy, hrz⟩ := hc
  have hxy : x j ≠ y j := fun e => hcy (congrArg Prod.snd e)
  have hxz : x j ≠ z j := fun e => hrz (congrArg Prod.fst e)
  have hyz₁ : (y j).1 ≠ (z j).1 := fun e => hrz (hr.trans e)
  have hyz₂ : (y j).2 ≠ (z j).2 := fun e => hcy (hs.trans e.symm)
  have hyz : y j ≠ z j := fun e => hyz₁ (congrArg Prod.fst e)
  refine ⟨?_, ?_, ?_, fun e => hxy (congrFun e j), fun e => hxz (congrFun e j),
    fun e => hyz (congrFun e j)⟩
  · rw [lexColour_first x y j hxy (fun i hi => (hpre i hi).1)]
    simp [gridColour, hxy, hr]
  · rw [lexColour_first x z j hxz (fun i hi => (hpre i hi).2)]
    simp [gridColour, hxz, hs, hrz]
  · rw [lexColour_first y z j hyz (fun i hi => (hpre i hi).1.symm.trans (hpre i hi).2)]
    simp [gridColour, hyz, hyz₁, hyz₂]

private theorem gridColour_zero {x y : Grid} (h : gridColour x y = 0) : x.1 = y.1 := by
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  unfold gridColour at h
  split_ifs at h with hx hr hc
  · exact (h20 h).elim
  · exact hr
  · exact (h10 h).elim
  · exact (h20 h).elim

private theorem gridColour_one {x y : Grid} (h : gridColour x y = 1) : x.2 = y.2 := by
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  unfold gridColour at h
  split_ifs at h with hx hr hc
  · exact (h21 h).elim
  · exact (h01 h).elim
  · exact hc
  · exact (h21 h).elim

private theorem lexColour_avoids_path (t : ℕ) (x : Fin 4 → Word t) :
    ¬ ∀ a b : Fin 4, a ≠ b → lexColour (x a) (x b) = pathColour a b := by
  intro h
  induction t with
  | zero =>
    exact (by decide : (2 : Fin 3) ≠ 0) (h 0 1 (by decide))
  | succ t ih =>
    have forward (a b : Fin 4) (hab : a ≠ b) (hc : pathColour a b = 0) :
        (x a 0).1 = (x b 0).1 := by
      by_cases he : x a 0 = x b 0
      · exact congrArg Prod.fst he
      · have hh := h a b hab
        rw [lexColour, if_neg he, hc] at hh
        exact gridColour_zero hh
    have backward (a b : Fin 4) (hab : a ≠ b) (hc : pathColour a b = 1) :
        (x a 0).2 = (x b 0).2 := by
      by_cases he : x a 0 = x b 0
      · exact congrArg Prod.snd he
      · have hh := h a b hab
        rw [lexColour, if_neg he, hc] at hh
        exact gridColour_one hh
    have hr₁ := (forward 0 1 (by decide) (by decide)).symm
    have hr₂ := (forward 1 2 (by decide) (by decide)).symm.trans hr₁
    have hr₃ := (forward 2 3 (by decide) (by decide)).symm.trans hr₂
    have hc₂ := backward 2 0 (by decide) (by decide)
    have hc₃ := (backward 0 3 (by decide) (by decide)).symm
    have hc₁ := (backward 3 1 (by decide) (by decide)).symm.trans hc₃
    have hhead (a : Fin 4) : x a 0 = x 0 0 := by
      fin_cases a
      · rfl
      · exact Prod.ext hr₁ hc₁
      · exact Prod.ext hr₂ hc₂
      · exact Prod.ext hr₃ hc₃
    apply ih (fun a => Fin.tail (x a))
    intro a b hab
    simpa [lexColour, (hhead a).trans (hhead b).symm] using h a b hab

/- A slice decomposition for the grid detector and its strong powers. -/

private def indicator {α : Type} [DecidableEq α] (x y : α) : ℚ :=
  if x = y then 1 else 0

private def detector (x y z : Grid) : ℚ :=
  indicator x y * indicator x z - (if corner x y z then 1 else 0)

private def tensorDetector {t : ℕ} (x y z : Word t) : ℚ :=
  ∏ i : Fin t, detector (x i) (y i) (z i)

private structure Slice (α : Type) where
  onZ : Bool
  factor : α → ℚ
  rest : α → α → ℚ

private def Slice.value {α : Type} (f : Slice α) (x y z : α) : ℚ :=
  if f.onZ then f.factor z * f.rest x y else f.factor y * f.rest x z

private theorem detector_expand (x y z : Grid) :
    detector x y z =
      indicator x.1 y.1 * indicator x z + indicator x y * indicator x.2 z.2 -
        indicator x.1 y.1 * indicator x.2 z.2 := by
  have hcorner : corner x y z ↔ x.1 = y.1 ∧ x.2 = z.2 ∧ x ≠ y ∧ x ≠ z := by
    constructor
    · rintro ⟨hr, hc, hy, hz⟩
      exact ⟨hr, hc, fun e => hy (congrArg Prod.snd e), fun e => hz (congrArg Prod.fst e)⟩
    · rintro ⟨hr, hc, hy, hz⟩
      exact ⟨hr, hc, fun e => hy (Prod.ext hr e), fun e => hz (Prod.ext e hc)⟩
  by_cases hy : x = y
  · subst y
    simp [detector, indicator, hcorner]
  by_cases hz : x = z
  · subst z
    simp [detector, indicator, hcorner, hy]
  by_cases hr : x.1 = y.1 <;> by_cases hc : x.2 = z.2 <;>
    norm_num [detector, indicator, hcorner, hy, hz, hr, hc]

private theorem diagonal_slice_bound {α ι : Type} [Fintype α] [Fintype ι]
    (F : ι → Slice α)
    (h : ∀ x y z, (if x = y ∧ x = z then 1 else 0) = ∑ i, (F i).value x y z) :
    Fintype.card α ≤ Fintype.card ι := by
  classical
  let U := Submodule.span ℚ (Set.range (fun i => (F i).factor))
  have hfac (i : ι) : (F i).factor ∈ U := Submodule.subset_span ⟨i, rfl⟩
  have hb (a : α) : indicator a ∈ U := by
    by_contra ha
    obtain ⟨l, hl, hker⟩ := Submodule.exists_le_ker_of_notMem ha
    have hkill (i : ι) : l (F i).factor = 0 := hker (hfac i)
    have hd (z : α) :
        (indicator a z) • indicator a =
          ∑ i, (fun y => (F i).value a y z) := by
      ext y
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      rw [← h a y z]
      by_cases hy : a = y <;> by_cases hz : a = z <;> simp [indicator, hy, hz]
    have hs (i : ι) (z : α) :
        l (fun y => (F i).value a y z) =
          if (F i).onZ then l ((F i).rest a) * (F i).factor z else 0 := by
      cases ho : (F i).onZ
      · have he : (fun y => (F i).value a y z) = ((F i).rest a z) • (F i).factor := by
          ext y
          simp [Slice.value, ho, mul_comm]
        rw [he, map_smul, hkill]
        simp [ho]
      · have he : (fun y => (F i).value a y z) = ((F i).factor z) • (F i).rest a := by
          ext y
          simp [Slice.value, ho]
        rw [he, map_smul]
        simp [ho, mul_comm]
    have he : l (indicator a) • indicator a =
        ∑ i, (if (F i).onZ then l ((F i).rest a) • (F i).factor else 0) := by
      ext z
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      have hh := congrArg l (hd z)
      rw [map_smul, map_sum, smul_eq_mul, mul_comm] at hh
      rw [hh]
      apply Finset.sum_congr rfl
      intro i _
      rw [hs]
      split <;> rfl
    have hm : l (indicator a) • indicator a ∈ U := by
      rw [he]
      apply Submodule.sum_mem
      intro i _
      split
      · exact Submodule.smul_mem _ _ (hfac i)
      · exact Submodule.zero_mem _
    exact ha (by simpa [smul_smul, inv_mul_cancel₀ hl] using
      Submodule.smul_mem U (l (indicator a))⁻¹ hm)
  have htop : U = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℚ α).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    have he : (Pi.basisFun ℚ α) a = indicator a := by
      ext x
      simp [Pi.basisFun_apply, Pi.single_apply, indicator, eq_comm]
    rw [he]
    exact hb a
  simpa using (finrank_le_of_span_eq_top (R := ℚ) htop)

private def detectorTerm (e : Fin 3) (x y z : Grid) : ℚ :=
  if e = 0 then indicator x.1 y.1 * indicator x z
  else if e = 1 then indicator x y * indicator x.2 z.2
  else -(indicator x.1 y.1 * indicator x.2 z.2)

private theorem detector_sum (x y z : Grid) :
    detector x y z = ∑ e : Fin 3, detectorTerm e x y z := by
  rw [detector_expand, Fin.sum_univ_three]
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [detectorTerm, sub_eq_add_neg, h20, h21]

private def termValue {t : ℕ} (a : Fin t → Fin 3) (x y z : Word t) : ℚ :=
  ∏ i, detectorTerm (a i) (x i) (y i) (z i)

private def zPositions {t : ℕ} (a : Fin t → Fin 3) : Finset (Fin t) :=
  satisfying (fun i => a i = 1)

private def termOnZ {t : ℕ} (a : Fin t → Fin 3) : Bool :=
  decide (t ≤ 2 * (zPositions a).card)

private def termMask {t : ℕ} (a : Fin t → Fin 3) : Finset (Fin t) :=
  if termOnZ a then zPositions a else univ \ zPositions a

private abbrev SliceKey {t : ℕ} (J : Finset (Fin t)) :=
  (J → Digit) × ((univ \ J : Finset (Fin t)) → Grid)

private def readKey {t : ℕ} (onZ : Bool) (J : Finset (Fin t)) (x : Word t) : SliceKey J :=
  (fun i => if onZ then (x i).2 else (x i).1, fun i => x i)

private def restoreKey {t : ℕ} (onZ : Bool) (J : Finset (Fin t)) (key : SliceKey J) : Word t :=
  fun i => if hi : i ∈ J then
    if onZ then (0, key.1 ⟨i, hi⟩) else (key.1 ⟨i, hi⟩, 0)
  else key.2 ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩⟩

private theorem termMask_large {t : ℕ} (a : Fin t → Fin 3) :
    t ≤ 2 * (termMask a).card := by
  have hc := card_le_univ (zPositions a)
  rw [Fintype.card_fin] at hc
  by_cases h : t ≤ 2 * (zPositions a).card
  · simpa [termMask, termOnZ, h] using h
  · simp only [termMask, termOnZ, h, decide_false, Bool.false_eq_true, if_false,
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega

private theorem sliceKey_card {t : ℕ} (J : Finset (Fin t)) (hJ : t ≤ 2 * J.card) :
    Fintype.card (SliceKey J) ≤ 2 ^ (12 * t) := by
  have hc : J.card ≤ t := by simpa using card_le_univ J
  have ht : (univ \ J).card = t - J.card := by simp [card_sdiff_of_subset (subset_univ _)]
  simp only [SliceKey, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
    ZMod.card, Grid, Digit, ht]
  rw [show (256 : ℕ) = 2 ^ 8 by decide, show (2 ^ 8 : ℕ) * 2 ^ 8 = 2 ^ 16 by decide,
    ← pow_mul, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  omega

private def termSlice {t : ℕ} (a : Fin t → Fin 3) (k : SliceKey (termMask a)) : Slice (Word t) :=
  ⟨termOnZ a, fun v => indicator (readKey (termOnZ a) (termMask a) v) k,
    fun x v => if termOnZ a then termValue a x v (restoreKey (termOnZ a) (termMask a) k)
      else termValue a x (restoreKey (termOnZ a) (termMask a) k) v⟩

private theorem term_restored {t : ℕ} (a : Fin t → Fin 3) (x y z : Word t) :
    (if termOnZ a then
      termValue a x y (restoreKey (termOnZ a) (termMask a) (readKey (termOnZ a) (termMask a) z))
    else
      termValue a x (restoreKey (termOnZ a) (termMask a) (readKey (termOnZ a) (termMask a) y)) z) =
        termValue a x y z := by
  cases hb : termOnZ a
  · simp only [Bool.false_eq_true, if_false, termValue]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ termMask a
    · have hne : a i ≠ 1 := by
        simpa [termMask, hb, zPositions, satisfying] using hi
      by_cases h0 : a i = 0 <;>
        simp [detectorTerm, hne, h0, restoreKey, readKey, hi]
    · simp [restoreKey, readKey, hi]
  · simp only [if_true, termValue]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ termMask a
    · have he : a i = 1 := by
        simpa [termMask, hb, zPositions, satisfying] using hi
      simp [detectorTerm, he, restoreKey, readKey, hi]
    · simp [restoreKey, readKey, hi]

private theorem term_slices {t : ℕ} (a : Fin t → Fin 3) (x y z : Word t) :
    termValue a x y z = ∑ k : SliceKey (termMask a), (termSlice a k).value x y z := by
  classical
  let k := readKey (termOnZ a) (termMask a) (if termOnZ a then z else y)
  rw [Finset.sum_eq_single k]
  · have h := (term_restored a x y z).symm
    cases hb : termOnZ a <;> simpa [termSlice, Slice.value, hb, k, indicator] using h
  · intro j _ hj
    cases hb : termOnZ a
    · have hne : readKey false (termMask a) y ≠ j := by simpa [k, hb] using Ne.symm hj
      simp [termSlice, Slice.value, hb, indicator, hne]
    · have hne : readKey true (termMask a) z ≠ j := by simpa [k, hb] using Ne.symm hj
      simp [termSlice, Slice.value, hb, indicator, hne]
  · simp

private theorem tensor_slices (t : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → Slice (Word t)),
      Fintype.card ι ≤ 2 ^ (14 * t) ∧
        ∀ x y z, tensorDetector x y z = ∑ i, (F i).value x y z := by
  classical
  refine ⟨Σ a : Fin t → Fin 3, SliceKey (termMask a), inferInstance, fun i => termSlice i.1 i.2,
    ?_, ?_⟩
  · rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ _ : Fin t → Fin 3, 2 ^ (12 * t) := by
        apply sum_le_sum
        intro a _
        exact sliceKey_card (termMask a) (termMask_large a)
      _ = 3 ^ t * 2 ^ (12 * t) := by simp [Fintype.card_fun]
      _ ≤ 2 ^ (2 * t) * 2 ^ (12 * t) := by
        rw [pow_mul (2 : ℕ) 2 t]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) _)
      _ = _ := by rw [← pow_add]; congr 1; omega
  · intro x y z
    rw [Fintype.sum_sigma]
    calc
      tensorDetector x y z =
          ∏ i : Fin t, ∑ e : Fin 3, detectorTerm e (x i) (y i) (z i) := by
        simp only [tensorDetector, ← detector_sum]
      _ = ∑ a : Fin t → Fin 3, termValue a x y z := Fintype.prod_sum _
      _ = _ := by simp only [term_slices]

private theorem tensor_diagonal {t : ℕ} {S : Finset (Word t)} (hS : Stable StrongCorner S)
    {x y z : Word t} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    tensorDetector x y z = if x = y ∧ x = z then 1 else 0 := by
  classical
  split_ifs with hd
  · obtain ⟨rfl, rfl⟩ := hd
    simp [tensorDetector, detector, indicator, corner]
  · by_contra hp
    have hcoord (i : Fin t) : (x i = y i ∧ x i = z i) ∨ corner (x i) (y i) (z i) := by
      by_contra hbad
      have hor := not_or.mp hbad
      have hv : detector (x i) (y i) (z i) = 0 := by
        rcases not_and_or.mp hor.1 with h | h <;> simp [detector, indicator, hor.2, h]
      exact hp (Finset.prod_eq_zero (mem_univ i) hv)
    have hactive : ∃ i, corner (x i) (y i) (z i) := by
      by_contra! he
      apply hd
      constructor
      · funext i
        exact ((hcoord i).resolve_right (he i)).1
      · funext i
        exact ((hcoord i).resolve_right (he i)).2
    exact hS x hx y hy z hz ⟨hcoord, hactive⟩

private theorem strong_bound {t : ℕ} {S : Finset (Word t)} (hS : Stable StrongCorner S) :
    S.card ≤ 2 ^ (14 * t) := by
  classical
  obtain ⟨ι, inst, F, hcard, hdecomp⟩ := tensor_slices t
  let F' (i : ι) : Slice S := ⟨(F i).onZ, fun x => (F i).factor x.val,
    fun x y => (F i).rest x.val y.val⟩
  have h := diagonal_slice_bound F' (fun x y z => by
    have hh := (tensor_diagonal hS x.property y.property z.property).symm.trans
      (hdecomp x.val y.val z.val)
    by_cases hd : x = y ∧ x = z
    · obtain ⟨rfl, rfl⟩ := hd
      simpa only [if_true, and_self, F', Slice.value] using hh
    · have hn : ¬ (x.val = y.val ∧ x.val = z.val) := by
        simpa only [Subtype.coe_inj] using hd
      rw [if_neg hd]
      simpa only [if_neg hn, F', Slice.value] using hh)
  simpa using h.trans hcard

private theorem mem_satisfying {A : Type} [Fintype A] {P : A → Prop} {a : A} :
    a ∈ satisfying P ↔ P a := by
  simp [satisfying]

private theorem grid_card : Fintype.card Grid = 65536 := by
  norm_num [Grid, Digit, Fintype.card_prod, ZMod.card]

private theorem differing_comm {t : ℕ} (v w : Word t) : differing v w = differing w v := by
  ext i
  simp only [differing, mem_satisfying, ne_comm]

private theorem corner_ne {x y z : Grid} (h : corner x y z) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨hr, hc, hy, hz⟩ := h
  exact ⟨fun e => hy (congrArg Prod.snd e), fun e => hz (congrArg Prod.fst e),
    fun e => hz (hr.trans (congrArg Prod.fst e))⟩

/- A bound for sets without a strong corner that varies in many coordinates. -/

private theorem hamming_ball_bound {t q : ℕ} (v : Word t) :
    (satisfying (fun w => (differing w v).card < q)).card ≤ 2 ^ t * 65536 ^ q := by
  classical
  let S := satisfying (fun w => (differing w v).card < q)
  let D := {u : Finset (Fin t) // u.card < q}
  let e (w : S) : Σ u : D, u.val → Grid :=
    ⟨⟨differing w.val v, (mem_satisfying (P := fun u : Word t => (differing u v).card < q)).mp w.property⟩, fun i => w.val i⟩
  let restore (x : Σ u : D, u.val → Grid) : Word t :=
    fun i => if hi : i ∈ x.1.val then x.2 ⟨i, hi⟩ else v i
  have he (w : S) : restore (e w) = w.val := by
    funext i
    by_cases hi : i ∈ differing w.val v
    · simp [e, restore, hi]
    · have hh : v i = w.val i := by simpa [differing, mem_satisfying, eq_comm] using hi
      simp [e, restore, hi, hh]
  have hinj : Function.Injective e := by
    intro w x h
    exact Subtype.ext ((he w).symm.trans ((congrArg restore h).trans (he x)))
  have hc : Fintype.card D ≤ 2 ^ t := by
    calc
      _ ≤ Fintype.card (Finset (Fin t)) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = _ := by simp
  calc
    S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (Σ u : D, u.val → Grid) := Fintype.card_le_of_injective e hinj
    _ = ∑ u : D, 65536 ^ u.val.card := by
      simp [Fintype.card_sigma, Fintype.card_fun, grid_card]
    _ ≤ ∑ _u : D, 65536 ^ q := by
      apply Finset.sum_le_sum
      intro u _
      exact Nat.pow_le_pow_right (by decide) u.property.le
    _ = Fintype.card D * 65536 ^ q := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hc

private theorem thin_bound {q : ℕ} (hq : 0 < q) (S : Finset (Word (20 * q)))
    (hS : Stable (ThinCorner q) S) : fraction S ≤ 1 / (2 : ℝ) ^ (4 * q) := by
  classical
  let t := 20 * q
  let C := S.powerset.filter (fun P => ∀ v ∈ P, ∀ w ∈ P, v ≠ w → q ≤ (differing v w).card)
  have hC : C.Nonempty := ⟨∅, by simp [C]⟩
  obtain ⟨P, hP, hmax⟩ := C.exists_max_image Finset.card hC
  have hPC := Finset.mem_filter.mp hP
  have hsub : P ⊆ S := Finset.mem_powerset.mp hPC.1
  have hPstable : Stable StrongCorner P := by
    intro x hx y hy z hz hs
    obtain ⟨i, hi⟩ := hs.2
    have hxy : x ≠ y := fun he => (corner_ne hi).1 (congrFun he i)
    exact hS x (hsub hx) y (hsub hy) z (hsub hz) ⟨hs, hPC.2 x hx y hy hxy⟩
  let ball (v : Word t) := satisfying (fun w => (differing w v).card < q)
  have hcover : S ⊆ P.biUnion ball := by
    intro w hw
    by_contra hmiss
    have hfar (v : Word t) (hv : v ∈ P) : q ≤ (differing w v).card := by
      by_contra! hdist
      exact hmiss (mem_biUnion.mpr ⟨v, hv, mem_satisfying.mpr hdist⟩)
    have hwP : w ∉ P := by
      intro h
      have hzero : differing w w = ∅ := by ext i; simp [differing, mem_satisfying]
      have := hfar w h
      rw [hzero, card_empty] at this
      omega
    have hbig : insert w P ∈ C := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hw hsub), ?_⟩
      intro x hx y hy hxy
      simp only [Finset.mem_insert] at hx hy
      rcases hx with he | hxp
      · subst x
        rcases hy with he | hyp
        · exact (hxy he.symm).elim
        · exact hfar _ hyp
      · rcases hy with he | hyp
        · subst y
          rw [differing_comm]
          exact hfar _ hxp
        · exact hPC.2 x hxp y hyp hxy
    have hh := hmax _ hbig
    rw [Finset.card_insert_of_notMem hwP] at hh
    omega
  have hc : S.card ≤ 2 ^ (14 * t) * (2 ^ t * 65536 ^ q) := by
    calc
      _ ≤ (P.biUnion ball).card := Finset.card_le_card hcover
      _ ≤ ∑ v ∈ P, (ball v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ P, 2 ^ t * 65536 ^ q :=
        Finset.sum_le_sum fun v _ => hamming_ball_bound v
      _ = P.card * (2 ^ t * 65536 ^ q) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (strong_bound hPstable)
  have ht : Fintype.card (Word t) = 65536 ^ t := by simp [Fintype.card_pi_const, grid_card]
  change ((S.card : ℕ) : ℝ) / Fintype.card (Word t) ≤ _
  rw [ht]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  norm_cast
  calc
    S.card * 2 ^ (4 * q) ≤ (2 ^ (14 * t) * (2 ^ t * 65536 ^ q)) * 2 ^ (4 * q) :=
      Nat.mul_le_mul_right _ hc
    _ = 1 * 65536 ^ t := by
      rw [show (65536 : ℕ) = 2 ^ 16 by decide, ← pow_mul, ← pow_mul, one_mul,
        ← pow_add, ← pow_add, ← pow_add]
      congr 1
      dsimp [t]
      omega

private theorem probability_eq_expect {A : Type} [Fintype A] (P : A → Prop) :
    probability P = 𝔼 a, (if P a then 1 else (0 : ℝ)) := by
  classical
  rw [Fintype.expect_eq_sum_div_card]
  unfold probability fraction
  congr 1
  rw [← Finset.sum_filter]
  simp [satisfying]

private theorem fraction_mono {A : Type} [Fintype A] {S T : Finset A} (h : S ⊆ T) :
    fraction S ≤ fraction T := by
  unfold fraction
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card h) (by positivity)

private theorem fraction_univ {A : Type} [Fintype A] [Nonempty A] :
    fraction (univ : Finset A) = 1 := by
  simp [fraction, ne_of_gt (show 0 < (Fintype.card A : ℝ) by exact_mod_cast Fintype.card_pos)]

private theorem probability_mono {A : Type} [Fintype A] {P Q : A → Prop}
    (h : ∀ a, P a → Q a) : probability P ≤ probability Q := by
  apply fraction_mono
  intro a ha
  exact mem_satisfying.mpr (h a (mem_satisfying.mp ha))

private theorem probability_congr {A : Type} [Fintype A] {P Q : A → Prop}
    (h : ∀ a, P a ↔ Q a) : probability P = probability Q :=
  le_antisymm (probability_mono fun a => (h a).1) (probability_mono fun a => (h a).2)

private theorem probability_empty {A : Type} [Fintype A] {P : A → Prop} (h : ∀ a, ¬ P a) :
    probability P = 0 := by
  have he : satisfying P = ∅ := by ext a; simp [mem_satisfying, h]
  simp [probability, he, fraction]

private theorem probability_exists_le_sum {A I : Type} [Fintype A] [Fintype I]
    (P : I → A → Prop) : probability (fun a => ∃ i, P i a) ≤ ∑ i, probability (P i) := by
  classical
  simp only [probability_eq_expect]
  rw [← Finset.expect_sum_comm]
  apply Finset.expect_le_expect
  intro a _
  by_cases h : ∃ i, P i a
  · obtain ⟨i, hi⟩ := h
    have hi' : (if P i a then (1 : ℝ) else 0) = 1 := if_pos hi
    rw [if_pos ⟨i, hi⟩]
    exact hi'.ge.trans (Finset.single_le_sum (f := fun j => if P j a then (1 : ℝ) else 0)
      (fun j _ => by split <;> norm_num) (mem_univ i))
  · rw [if_neg h]
    exact Finset.sum_nonneg fun i _ => by split <;> norm_num

private theorem probability_lt_one_exists {A : Type} [Fintype A] [Nonempty A] {P : A → Prop}
    (hP : probability P < 1) : ∃ a, ¬ P a := by
  by_contra! h
  have he : satisfying P = univ := by ext a; simp [mem_satisfying, h]
  simpa [probability, he, fraction_univ] using hP

private theorem probability_all_mem {A I : Type} [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] (S : I → Finset A) :
    probability (fun f : I → A => ∀ i, f i ∈ S i) = ∏ i, fraction (S i) := by
  classical
  have he : satisfying (fun f : I → A => ∀ i, f i ∈ S i) = Fintype.piFinset S := by
    ext f
    rw [mem_satisfying, Fintype.mem_piFinset]
  rw [probability, he, fraction, Fintype.card_piFinset, Fintype.card_pi]
  push_cast
  rw [← Finset.prod_div_distrib]
  rfl

/- Choose a sampler that reaches every sufficiently large set of active coordinates. -/

private theorem sampling_scale (s : ℕ) :
    ∃ q : ℕ, s ≤ q ∧ 4 ≤ q ∧ (480 * q + 1) ^ s ≤ 2 ^ q := by
  have hsquare (n : ℕ) : (n + 4) ^ 2 ≤ (2 : ℕ) ^ (n + 4) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n + 1 + 4 = (n + 4) + 1 by omega, pow_succ]
      calc
        _ ≤ (n + 4) ^ 2 * 2 := by ring_nf; omega
        _ ≤ _ := Nat.mul_le_mul_right _ ih
  let v := 2 * s + 9
  let q := 2 ^ v
  have hv : 9 ≤ v := by dsimp [v]; omega
  have hvq : v ^ 2 ≤ q := by
    have he : v - 4 + 4 = v := by omega
    simpa only [he] using hsquare (v - 4)
  have hv₂ : v ≤ v ^ 2 := by nlinarith
  have hvs : s ≤ v := by dsimp [v]; omega
  refine ⟨q, by omega, by omega, ?_⟩
  have hq : 0 < q := by dsimp [q]; positivity
  have hnext : 480 * q + 1 ≤ 2 ^ (v + 9) := by
    rw [pow_add]
    change 480 * q + 1 ≤ q * 512
    omega
  have hmul : (v + 9) * s ≤ v ^ 2 := by
    calc
      _ ≤ (2 * v) * s := Nat.mul_le_mul_right _ (by omega)
      _ = v * (2 * s) := by ring
      _ ≤ v * v := Nat.mul_le_mul_left _ (by dsimp [v]; omega)
      _ = _ := (pow_two _).symm
  calc
    _ ≤ (2 ^ (v + 9)) ^ s := Nat.pow_le_pow_left hnext _
    _ = 2 ^ ((v + 9) * s) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (hmul.trans hvq)

private def IsSampler {s q : ℕ}
    (j : Fin s → Fin (480 * q) → Fin (20 * q)) : Prop :=
  ∀ B : Finset (Fin (20 * q)), q ≤ B.card →
    ∃ k : Fin s → Fin (480 * q),
      (∑ i, ((k i).val + 1)) ≤ 480 * q ∧
      (∀ i, j i (k i) ∈ B) ∧ ∀ i a, a < k i → j i a ∉ B

private theorem prefix_miss_bound {s q : ℕ} (hq : 0 < q)
    (B : Finset (Fin (20 * q))) (hB : q ≤ B.card)
    (u : Fin s → Fin (480 * q + 1)) (hu : 460 * q ≤ ∑ i, (u i).val) :
    probability (fun j : Fin s → Fin (480 * q) → Fin (20 * q) =>
      ∀ i a, a.val < (u i).val → j i a ∉ B) ≤ 1 / (2 : ℝ) ^ (23 * q) := by
  classical
  letI : Nonempty (Fin (20 * q)) := ⟨⟨0, by omega⟩⟩
  let U : Finset (Fin (20 * q)) := univ
  let row (i : Fin s) (a : Fin (480 * q)) := if a.val < (u i).val then U \ B else U
  let rows i := satisfying (fun r : Fin (480 * q) → Fin (20 * q) => ∀ a, r a ∈ row i a)
  have helu : probability (fun j : Fin s → Fin (480 * q) → Fin (20 * q) =>
       ∀ i a, a.val < (u i).val → j i a ∉ B) =
       probability (fun j : Fin s → Fin (480 * q) → Fin (20 * q) => ∀ i, j i ∈ rows i) := by
    apply probability_congr
    intro j
    simp only [rows, mem_satisfying, row]
    constructor
    · intro h i a
      by_cases ha : a.val < (u i).val
      · simpa [ha, U] using h i a ha
      · simp [ha, U]
    · intro h i a ha
      simpa [ha, U] using h i a
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hB' : (q : ℝ) ≤ B.card := by exact_mod_cast hB
  have hd : fraction (U \ B) ≤ 19 / 20 := by
    have hS : B.card ≤ 20 * q := by simpa using card_le_univ B
    dsimp only [U]
    rw [fraction, Fintype.card_fin, card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin, Nat.cast_sub hS]
    apply (div_le_iff₀ (by positivity)).2
    push_cast
    linarith
  have hrow (i : Fin s) : fraction (rows i) ≤ (19 / 20 : ℝ) ^ (u i).val := by
    change probability _ ≤ _
    rw [probability_all_mem]
    calc
      _ ≤ ∏ a : Fin (480 * q), if a.val < (u i).val then (19 / 20 : ℝ) else 1 := by
        apply Finset.prod_le_prod
        · intro a _
          unfold fraction
          positivity
        · intro a _
          by_cases ha : a.val < (u i).val
          · simpa only [row, if_pos ha] using hd
          · simp [row, ha, U, fraction_univ]
      _ = _ := by
        rw [← Finset.prod_filter, Finset.prod_const, Fin.card_filter_val_lt, min_eq_right]
        have h := (u i).isLt
        omega
  rw [helu, probability_all_mem]
  calc
    _ ≤ ∏ i, (19 / 20 : ℝ) ^ (u i).val := by
      apply Finset.prod_le_prod (fun i _ => by unfold fraction; positivity) (fun i _ => hrow i)
    _ = (19 / 20 : ℝ) ^ (∑ i, (u i).val) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (19 / 20 : ℝ) ^ (460 * q) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hu
    _ = ((19 / 20 : ℝ) ^ 20) ^ (23 * q) := by rw [← pow_mul]; congr 1; omega
    _ ≤ (1 / 2 : ℝ) ^ (23 * q) :=
      pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = _ := by rw [div_pow, one_pow]

private theorem sampler_exists {s q : ℕ} (hsq : s ≤ q) (hq : 4 ≤ q)
    (hgrowth : (480 * q + 1) ^ s ≤ 2 ^ q) :
    ∃ j : Fin s → Fin (480 * q) → Fin (20 * q), IsSampler j := by
  classical
  let J := Fin s → Fin (480 * q) → Fin (20 * q)
  let A := Finset (Fin (20 * q)) × (Fin s → Fin (480 * q + 1))
  let Bad (p : A) (j : J) : Prop := q ≤ p.1.card ∧ (460 * q ≤ ∑ i, (p.2 i).val) ∧
    ∀ i a, a.val < (p.2 i).val → j i a ∉ p.1
  have hBad (p : A) : probability (Bad p) ≤ 1 / (2 : ℝ) ^ (23 * q) := by
    by_cases hp : q ≤ p.1.card ∧ (460 * q ≤ ∑ i, (p.2 i).val)
    · exact (probability_mono fun _ h => h.2.2).trans
        (prefix_miss_bound (by omega) p.1 hp.1 p.2 hp.2)
    · rw [probability_empty (fun j (hj : Bad p j) => hp ⟨hj.1, hj.2.1⟩)]
      positivity
  have hA : Fintype.card A ≤ 2 ^ (21 * q) := by
    simp only [A, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, Fintype.card_pi_const]
    calc
      _ ≤ 2 ^ (20 * q) * 2 ^ q := Nat.mul_le_mul_left _ hgrowth
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hprob : probability (fun j => ∃ p, Bad p j) < 1 := by
    calc
      _ ≤ ∑ p, probability (Bad p) := probability_exists_le_sum Bad
      _ ≤ ∑ _ : A, 1 / (2 : ℝ) ^ (23 * q) := Finset.sum_le_sum fun p _ => hBad p
      _ = (Fintype.card A : ℝ) / (2 : ℝ) ^ (23 * q) := by simp [div_eq_mul_inv]
      _ ≤ (2 : ℝ) ^ (21 * q) / (2 : ℝ) ^ (23 * q) := by
        apply div_le_div_of_nonneg_right (by exact_mod_cast hA) (by positivity)
      _ < 1 := (div_lt_one (by positivity)).mpr (pow_lt_pow_right₀ (by norm_num) (by omega))
  letI : Nonempty (Fin (20 * q)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨j, hj⟩ := probability_lt_one_exists hprob
  refine ⟨j, ?_⟩
  intro B hB
  let Hit (i : Fin s) := satisfying (fun a : Fin (480 * q) => j i a ∈ B)
  let u (i : Fin s) : Fin (480 * q + 1) :=
    if h : (Hit i).Nonempty then ((Hit i).min' h).castSucc else Fin.last _
  have hmiss (i : Fin s) (a : Fin (480 * q)) (ha : a.val < (u i).val) : j i a ∉ B := by
    intro hh
    have hm : a ∈ Hit i := mem_satisfying.mpr hh
    have hne : (Hit i).Nonempty := ⟨a, hm⟩
    have hle := (Hit i).min'_le a hm
    have hlt : a < (Hit i).min' hne := by simpa [u, hne] using ha
    exact (not_lt_of_ge hle) hlt
  have hsum : (∑ i, (u i).val) < 460 * q := by
    by_contra! h
    exact hj ⟨(B, u), hB, h, hmiss⟩
  have hhit (i : Fin s) : (Hit i).Nonempty := by
    by_contra h
    have hle : (u i).val ≤ ∑ j, (u j).val :=
      Finset.single_le_sum (f := fun j => (u j).val) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have he : (u i).val = 480 * q := by simp [u, h]
    rw [he] at hle
    omega
  let k (i : Fin s) := (Hit i).min' (hhit i)
  have hk (i : Fin s) : (k i).val = (u i).val := by simp [u, k, hhit]
  refine ⟨k, ?_, ?_, ?_⟩
  · simp only [sum_add_distrib, hk, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    change (∑ i, (u i).val) + s ≤ 480 * q
    omega
  · intro i
    have he : k i ∈ Hit i := (Hit i).min'_mem (hhit i)
    exact (mem_satisfying (P := fun a : Fin (480 * q) => j i a ∈ B)).mp he
  · intro i a ha
    exact hmiss i a (by rw [← hk]; exact ha)

/- Large sets contain a product of three subsets forming tensor corners. -/

private abbrev boxExponent : ℕ := 7684

private abbrev ShortCell (s t : ℕ) : Type :=
  Σ u : {u : Fin s → Fin (t + 1) // (∑ i, (u i).val) ≤ t},
    (i : Fin s) → Fin (u.val i).val → Grid

private def cellSet {s t : ℕ} (p : ShortCell s t) : Finset (Product s t) :=
  satisfying (fun x => ∀ i (a : Fin (p.1.val i).val),
    x i ⟨a.val, by have := (p.1.val i).isLt; omega⟩ = p.2 i a)

private def cellOf {s t : ℕ}
    (k : Fin s → Fin t) (hk : (∑ i, ((k i).val + 1)) ≤ t)
    (x : Product s t) : ShortCell s t :=
  ⟨⟨fun i => (k i).succ, by simpa only [Fin.val_succ] using hk⟩,
    fun i a => x i ⟨a.val, by have := a.isLt; have := (k i).isLt; simp at *; omega⟩⟩

private theorem cells_card {s q : ℕ} (hgrowth : (480 * q + 1) ^ s ≤ 2 ^ q) :
    Fintype.card (ShortCell s (480 * q)) ≤ 2 ^ (7681 * q) := by
  classical
  let t := 480 * q
  let U := {u : Fin s → Fin (t + 1) // (∑ i, (u i).val) ≤ t}
  have hc : Fintype.card U ≤ 2 ^ q := by
    calc
      _ ≤ Fintype.card (Fin s → Fin (t + 1)) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = (t + 1) ^ s := by simp
      _ ≤ _ := hgrowth
  change Fintype.card (Σ u : U, (i : Fin s) → Fin (u.val i).val → Grid) ≤ _
  rw [Fintype.card_sigma]
  calc
    _ = ∑ u : U, 65536 ^ (∑ i, (u.val i).val) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Fintype.card_pi]
      simp only [Fintype.card_pi_const, grid_card, Finset.prod_pow_eq_pow_sum]
    _ ≤ ∑ _u : U, 65536 ^ t := by
      apply Finset.sum_le_sum
      intro u _
      exact Nat.pow_le_pow_right (by decide) u.property
    _ = Fintype.card U * 65536 ^ t := by simp
    _ ≤ 2 ^ q * 65536 ^ t := Nat.mul_le_mul_right _ hc
    _ = _ := by
      rw [show (65536 : ℕ) = 2 ^ 16 by decide, ← pow_mul, ← pow_add]
      congr 1
      dsimp [t]
      omega

private theorem cellOf_iff {s t : ℕ} (k : Fin s → Fin t)
    (hk : (∑ i, ((k i).val + 1)) ≤ t) (x v : Product s t) :
    v ∈ cellSet (cellOf k hk x) ↔ ∀ i a, a ≤ k i → v i a = x i a := by
  simp only [cellSet, cellOf, mem_satisfying, Fin.val_succ]
  constructor
  · intro h i a ha
    have ha' : a.val < (k i).val + 1 := Nat.lt_succ_of_le ha
    exact h i ⟨a.val, ha'⟩
  · intro h i a
    exact h i ⟨a.val, by have := a.isLt; have := (k i).isLt; omega⟩
      (Nat.le_of_lt_succ a.isLt)

private def sampled {s q : ℕ} (j : Fin s → Fin (480 * q) → Fin (20 * q))
    (g : Product s (480 * q)) (v : Word (20 * q)) : Product s (480 * q) :=
  fun i a => v (j i a) + g i a

private theorem dense_preimage {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α → β ≃ β) (S : Finset β) :
    ∃ g : β, fraction (satisfying (fun v : α => e v g ∈ S)) ≥ fraction S := by
  classical
  let ind (x : β) : ℝ := if x ∈ S then 1 else 0
  have hind : (𝔼 x, ind x) = fraction S := by
    have hS : univ.filter (fun x => x ∈ S) = S := by ext; simp
    rw [Fintype.expect_eq_sum_div_card, fraction]
    congr 1
    simp only [ind, ← Finset.sum_filter, hS, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hprob (g : β) : probability (fun v : α => e v g ∈ S) = 𝔼 v : α, ind (e v g) := by
    rw [probability_eq_expect]
    apply Finset.expect_congr rfl
    intro v _
    by_cases h : e v g ∈ S <;> simp [ind, h]
  have hm : (𝔼 g : β, probability (fun v : α => e v g ∈ S)) = fraction S := by
    calc
      _ = (𝔼 g : β, 𝔼 v : α, ind (e v g)) := by simp only [hprob]
      _ = (𝔼 v : α, 𝔼 g : β, ind (e v g)) := Finset.expect_comm _ _ _
      _ = (𝔼 _v : α, fraction S) := by
        apply Finset.expect_congr rfl
        intro v _
        exact (Fintype.expect_equiv (e v) _ ind (by intro; rfl)).trans hind
      _ = _ := Fintype.expect_const _
  obtain ⟨g, _, hg⟩ := Finset.exists_le_of_le_expect
    (s := (univ : Finset β)) univ_nonempty hm.ge
  exact ⟨g, hg⟩

private theorem fraction_biUnion_le {A I : Type} [Fintype A] [DecidableEq A]
    (C : Finset I) (S : I → Finset A) :
    fraction (C.biUnion S) ≤ ∑ i ∈ C, fraction (S i) := by
  simp only [fraction, ← Finset.sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_biUnion_le)
    (by positivity)

private theorem fraction_sdiff {A : Type} [Fintype A] [DecidableEq A]
    {S T : Finset A} (h : T ⊆ S) : fraction (S \ T) = fraction S - fraction T := by
  rw [fraction, card_sdiff_of_subset h, Nat.cast_sub (card_le_card h), sub_div]
  rfl

private theorem sampler_corner {s q : ℕ}
    {j : Fin s → Fin (480 * q) → Fin (20 * q)} (hj : IsSampler j)
    (g : Product s (480 * q)) {u v w : Word (20 * q)} (h : ThinCorner q u v w) :
    ∃ k : Fin s → Fin (480 * q), (∑ i, ((k i).val + 1)) ≤ 480 * q ∧
      ∀ i, (∀ a < k i,
        sampled j g u i a = sampled j g v i a ∧ sampled j g u i a = sampled j g w i a) ∧
        corner (sampled j g u i (k i)) (sampled j g v i (k i)) (sampled j g w i (k i)) := by
  obtain ⟨k, hlen, hhit, hbefore⟩ := hj (differing u v) h.2
  refine ⟨k, hlen, fun i => ⟨?_, ?_⟩⟩
  · intro a ha
    have hn : ¬ corner (u (j i a)) (v (j i a)) (w (j i a)) := by
      intro hc
      apply hbefore i a ha
      exact (mem_satisfying (P := fun r => u r ≠ v r)).2 (corner_ne hc).1
    have he := (h.1.1 (j i a)).resolve_right hn
    exact ⟨congrArg (fun x : Grid => x + g i a) he.1, congrArg (fun x : Grid => x + g i a) he.2⟩
  · have hn : ¬ (u (j i (k i)) = v (j i (k i)) ∧ u (j i (k i)) = w (j i (k i))) := by
      intro he
      exact ((mem_satisfying (P := fun r => u r ≠ v r)).1 (hhit i)) he.1
    exact corner_translate _ _ _ _ ((h.1.1 (j i (k i))).resolve_left hn)

private theorem tensor_box {s q : ℕ} (hsq : s ≤ q) (hq : 4 ≤ q)
    (hgrowth : (480 * q + 1) ^ s ≤ 2 ^ q)
    (X : Finset (Product s (480 * q))) (hX : 1 / (2 : ℝ) ^ q ≤ fraction X) :
    ∃ X₀ X₁ X₂ : Finset (Product s (480 * q)),
      X₀ ⊆ X ∧ X₁ ⊆ X ∧ X₂ ⊆ X ∧
      1 / (2 : ℝ) ^ (boxExponent * q) ≤ fraction X₀ ∧
      1 / (2 : ℝ) ^ (boxExponent * q) ≤ fraction X₁ ∧
      1 / (2 : ℝ) ^ (boxExponent * q) ≤ fraction X₂ ∧
      ∀ x ∈ X₀, ∀ y ∈ X₁, ∀ z ∈ X₂, TensorCorner x y z := by
  classical
  let t := 480 * q
  let θ : ℝ := 1 / (2 : ℝ) ^ (boxExponent * q)
  let part (p : ShortCell s t) := X ∩ cellSet p
  let C : Finset (ShortCell s t) := satisfying (fun p => fraction (part p) < θ)
  let removed := C.biUnion part
  let keep := X \ removed
  have hrem : removed ⊆ X := by
    intro a ha
    obtain ⟨p, _, hp⟩ := mem_biUnion.mp ha
    exact (mem_inter.mp hp).1
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hremoved : fraction removed ≤ 1 / (2 : ℝ) ^ (3 * q) := by
    calc
      _ ≤ ∑ p ∈ C, fraction (part p) := fraction_biUnion_le C part
      _ ≤ ∑ _p ∈ C, θ := Finset.sum_le_sum fun p hp =>
        (show fraction (part p) < θ from
          (mem_satisfying (P := fun p => fraction (part p) < θ)).1 hp).le
      _ = (C.card : ℝ) * θ := by simp
      _ ≤ (2 : ℝ) ^ (7681 * q) * θ := by
        apply mul_le_mul_of_nonneg_right _ hθ
        exact_mod_cast (card_le_univ C).trans (cells_card hgrowth)
      _ = _ := by
        dsimp [θ, boxExponent]
        rw [show 7684 * q = 7681 * q + 3 * q by omega, pow_add]
        field_simp
  have hkeep : 1 / (2 : ℝ) ^ (4 * q) < fraction keep := by
    have h₃ : 1 / (2 : ℝ) ^ (3 * q) ≤ 1 / (2 : ℝ) ^ (q + 1) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have h₄ : 1 / (2 : ℝ) ^ (4 * q) < 1 / (2 : ℝ) ^ (q + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega))
    have hh : 1 / (2 : ℝ) ^ (q + 1) + 1 / (2 : ℝ) ^ (q + 1) = 1 / (2 : ℝ) ^ q := by
      rw [pow_succ]
      field_simp <;> norm_num
    change _ < fraction (X \ removed)
    rw [fraction_sdiff hrem]
    linarith
  obtain ⟨j, hj⟩ := sampler_exists hsq hq hgrowth
  let e (v : Word (20 * q)) : Product s t ≃ Product s t :=
    Equiv.addLeft (fun i a => v (j i a))
  obtain ⟨g, hg⟩ := dense_preimage e keep
  let S := satisfying (fun v => sampled j g v ∈ keep)
  have hlarge : 1 / (2 : ℝ) ^ (4 * q) < fraction S := hkeep.trans_le hg
  have hnonstable : ¬ Stable (ThinCorner q) S :=
    fun hs => (not_le.mpr hlarge) (thin_bound (by omega) S hs)
  unfold Stable at hnonstable
  push Not at hnonstable
  obtain ⟨u, hu, v, hv, w, hw, h⟩ := hnonstable
  obtain ⟨k, hlen, hc⟩ := sampler_corner hj g h
  let p (v : Word (20 * q)) := cellOf k hlen (sampled j g v)
  have hpart (a : Word (20 * q)) (ha : a ∈ S) : θ ≤ fraction (part (p a)) := by
    by_contra! hbad
    have hin : sampled j g a ∈ keep :=
      (mem_satisfying (P := fun v => sampled j g v ∈ keep)).mp ha
    have hm : sampled j g a ∈ part (p a) := mem_inter.mpr ⟨
      (mem_sdiff.mp hin).1, (cellOf_iff k hlen _ _).mpr (by intros; rfl)⟩
    exact (mem_sdiff.mp hin).2 (mem_biUnion.mpr
      ⟨p a, (mem_satisfying (P := fun p => fraction (part p) < θ)).2 hbad, hm⟩)
  refine ⟨part (p u), part (p v), part (p w), inter_subset_left, inter_subset_left,
    inter_subset_left, hpart u hu, hpart v hv, hpart w hw, ?_⟩
  intro x hx y hy z hz i
  have hx' := (cellOf_iff k hlen (sampled j g u) x).mp (mem_inter.mp hx).2
  have hy' := (cellOf_iff k hlen (sampled j g v) y).mp (mem_inter.mp hy).2
  have hz' := (cellOf_iff k hlen (sampled j g w) z).mp (mem_inter.mp hz).2
  refine ⟨k i, ?_, ?_⟩
  · intro a ha
    rw [hx' i a ha.le, hy' i a ha.le, hz' i a ha.le]
    exact (hc i).1 a ha
  · rw [hx' i (k i) le_rfl, hy' i (k i) le_rfl, hz' i (k i) le_rfl]
    exact (hc i).2

/- Count stable tuples by covering every stable set with a small container. -/

private theorem containers {α : Type} [Fintype α] [Nonempty α] [DecidableEq α]
    {R : α → α → α → Prop} {δ θ : ℝ} (hδ : 0 ≤ δ)
    (box : ∀ X : Finset α, δ < fraction X →
      ∃ X₀ X₁ X₂ : Finset α, X₀ ⊆ X ∧ X₁ ⊆ X ∧ X₂ ⊆ X ∧
        θ ≤ fraction X₀ ∧ θ ≤ fraction X₁ ∧ θ ≤ fraction X₂ ∧
        ∀ x ∈ X₀, ∀ y ∈ X₁, ∀ z ∈ X₂, R x y z)
    (b : ℕ) (X : Finset α) (hb : fraction X ≤ (b : ℝ) * θ) :
    ∃ C : Finset (Finset α), C.card ≤ 3 ^ b ∧
      (∀ Y ∈ C, fraction Y ≤ δ) ∧
      ∀ S ⊆ X, Stable R S → ∃ Y ∈ C, S ⊆ Y := by
  classical
  have small (b : ℕ) (X : Finset α) (hX : fraction X ≤ δ) :
      ∃ C : Finset (Finset α), C.card ≤ 3 ^ b ∧
        (∀ Y ∈ C, fraction Y ≤ δ) ∧
        ∀ S ⊆ X, Stable R S → ∃ Y ∈ C, S ⊆ Y := by
    refine ⟨{X}, ?_, ?_, ?_⟩
    · have h : 0 < (3 : ℕ) ^ b := by positivity
      rw [card_singleton]
      omega
    · intro Y hY
      rwa [Finset.mem_singleton.mp hY]
    · intro S hS _
      exact ⟨X, mem_singleton_self X, hS⟩
  induction b generalizing X with
  | zero =>
    apply small 0 X
    exact (by simpa using hb : fraction X ≤ 0).trans hδ
  | succ b ih =>
    by_cases hX : fraction X ≤ δ
    · exact small _ X hX
    obtain ⟨X₀, X₁, X₂, hs₀, hs₁, hs₂, h₀, h₁, h₂, hR⟩ := box X (lt_of_not_ge hX)
    have hdiff (Y : Finset α) (hY : Y ⊆ X) (hy : θ ≤ fraction Y) :
        fraction (X \ Y) ≤ (b : ℝ) * θ := by
      rw [fraction_sdiff hY]
      rw [Nat.cast_succ, add_mul, one_mul] at hb
      linarith
    obtain ⟨C₀, hn₀, hc₀, hp₀⟩ := ih (X \ X₀) (hdiff X₀ hs₀ h₀)
    obtain ⟨C₁, hn₁, hc₁, hp₁⟩ := ih (X \ X₁) (hdiff X₁ hs₁ h₁)
    obtain ⟨C₂, hn₂, hc₂, hp₂⟩ := ih (X \ X₂) (hdiff X₂ hs₂ h₂)
    refine ⟨C₀ ∪ C₁ ∪ C₂, ?_, ?_, ?_⟩
    · have h := (Finset.card_union_le (C₀ ∪ C₁) C₂).trans
        (Nat.add_le_add_right (Finset.card_union_le C₀ C₁) C₂.card)
      rw [pow_succ]
      omega
    · intro Y hY
      simp only [mem_union] at hY
      rcases hY with (h | h) | h
      · exact hc₀ Y h
      · exact hc₁ Y h
      · exact hc₂ Y h
    · intro S hS hstable
      by_cases hm₀ : S ⊆ X \ X₀
      · obtain ⟨Y, hY, hsub⟩ := hp₀ S hm₀ hstable
        exact ⟨Y, mem_union_left _ (mem_union_left _ hY), hsub⟩
      by_cases hm₁ : S ⊆ X \ X₁
      · obtain ⟨Y, hY, hsub⟩ := hp₁ S hm₁ hstable
        exact ⟨Y, mem_union_left _ (mem_union_right _ hY), hsub⟩
      by_cases hm₂ : S ⊆ X \ X₂
      · obtain ⟨Y, hY, hsub⟩ := hp₂ S hm₂ hstable
        exact ⟨Y, mem_union_right _ hY, hsub⟩
      have hsingle (Y : Finset α) (hm : ¬ S ⊆ X \ Y) : ∃ y ∈ S, y ∈ Y := by
        by_contra! hn
        exact hm (fun a ha => Finset.mem_sdiff.mpr ⟨hS ha, hn a ha⟩)
      obtain ⟨x, hx, hx'⟩ := hsingle X₀ hm₀
      obtain ⟨y, hy, hy'⟩ := hsingle X₁ hm₁
      obtain ⟨z, hz, hz'⟩ := hsingle X₂ hm₂
      exact (hstable x hx y hy z hz (hR x hx' y hy' z hz')).elim

private theorem stable_tuple_bound {s q : ℕ} (hsq : s ≤ q) (hq : 4 ≤ q)
    (hgrowth : (480 * q + 1) ^ s ≤ 2 ^ q) :
    probability (StableTuple (ι := Fin (2 ^ (boxExponent * q)))
      (TensorCorner (s := s) (t := 480 * q))) ≤
      (4 / (2 : ℝ) ^ q) ^ (2 ^ (boxExponent * q)) := by
  classical
  let A := Product s (480 * q)
  let M := 2 ^ (boxExponent * q)
  let δ : ℝ := 1 / (2 : ℝ) ^ q
  let θ : ℝ := 1 / (2 : ℝ) ^ (boxExponent * q)
  let R := TensorCorner (s := s) (t := 480 * q)
  have hfull : fraction (univ : Finset A) ≤ (M : ℝ) * θ := by
    rw [fraction_univ]
    dsimp [M, θ]
    push_cast
    field_simp <;> norm_num
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  obtain ⟨C, hc, hd, hp⟩ := containers (R := R) hδ
    (fun X hX => tensor_box hsq hq hgrowth X hX.le) M univ hfull
  have hcover (f : Fin M → A) (hf : StableTuple R f) : ∃ Y : C, ∀ i, f i ∈ Y.val := by
    let S := univ.image f
    have hs : Stable R S := by
      intro x hx y hy z hz
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      obtain ⟨k, _, rfl⟩ := mem_image.mp hz
      exact hf i j k
    obtain ⟨Y, hY, hsub⟩ := hp S (subset_univ _) hs
    exact ⟨⟨Y, hY⟩, fun i => hsub (mem_image_of_mem _ (mem_univ i))⟩
  have hpart (Y : C) : probability (fun f : Fin M → A => ∀ i, f i ∈ Y.val) ≤ δ ^ M := by
    rw [probability_all_mem (fun _ : Fin M => Y.val)]
    simp only [Finset.prod_const, card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (by unfold fraction; positivity) (hd Y.val Y.property) _
  calc
    _ ≤ probability (fun f : Fin M → A => ∃ Y : C, ∀ i, f i ∈ Y.val) := probability_mono hcover
    _ ≤ ∑ Y : C, probability (fun f : Fin M → A => ∀ i, f i ∈ Y.val) :=
      probability_exists_le_sum _
    _ ≤ ∑ _Y : C, δ ^ M := Finset.sum_le_sum fun Y _ => hpart Y
    _ = (C.card : ℝ) * δ ^ M := by simp
    _ ≤ (3 : ℝ) ^ M * δ ^ M := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg hδ _)
    _ = (3 * δ) ^ M := (mul_pow _ _ _).symm
    _ ≤ (4 / (2 : ℝ) ^ q) ^ M := by
      apply pow_le_pow_left₀ (by positivity)
      dsimp [δ]
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

/- The finite projection inequality by successive applications of Hölder. -/

private theorem holder_product {A I : Type} [Fintype A] [Nonempty A]
    {h : ℕ} (hh : 0 < h) (E : Finset I) (hE : E.card = h)
    (f : I → A → ℝ) (hf : ∀ i a, 0 ≤ f i a) :
    (𝔼 a, ∏ i ∈ E, f i a ^ (1 / (h : ℝ))) ≤
      ∏ i ∈ E, (𝔼 a, f i a) ^ (1 / (h : ℝ)) := by
  classical
  let m i := (𝔼 a, f i a)
  let r : ℝ := 1 / (h : ℝ)
  change (𝔼 a, ∏ i ∈ E, f i a ^ r) ≤ ∏ i ∈ E, m i ^ r
  have hr : 0 < r := by dsimp [r]; positivity
  have hm (i : I) : 0 ≤ m i := Finset.expect_nonneg (fun a _ => hf i a)
  by_cases hz : ∃ i ∈ E, m i = 0
  · obtain ⟨i, hi, he⟩ := hz
    have hzero (a : A) : f i a = 0 :=
      (Finset.expect_eq_zero_iff_of_nonneg (fun a _ => hf i a)).mp he a (mem_univ a)
    have hprod (a : A) : ∏ j ∈ E, f j a ^ r = 0 :=
      Finset.prod_eq_zero hi (by rw [hzero, Real.zero_rpow (ne_of_gt hr)])
    simp only [hprod, Finset.expect_const_zero]
    exact Finset.prod_nonneg (fun j _ => Real.rpow_nonneg (hm j) _)
  · have hpos (i : I) (hi : i ∈ E) : 0 < m i :=
      lt_of_le_of_ne (hm i) (fun he => hz ⟨i, hi, he.symm⟩)
    have hw : ∑ _i ∈ E, r = 1 := by
      simp [r, hE, ne_of_gt (show 0 < (h : ℝ) by exact_mod_cast hh)]
    have ham (a : A) :
        ∏ i ∈ E, (f i a / m i) ^ r ≤ ∑ i ∈ E, r * (f i a / m i) :=
      Real.geom_mean_le_arith_mean_weighted E (fun _ => r) (fun i => f i a / m i)
        (fun _ _ => hr.le) hw (fun i _ => div_nonneg (hf i a) (hm i))
    have hnorm : (𝔼 a, ∏ i ∈ E, (f i a / m i) ^ r) ≤ 1 := by
      calc
        _ ≤ (𝔼 a, ∑ i ∈ E, r * (f i a / m i)) := Finset.expect_le_expect (fun a _ => ham a)
        _ = ∑ i ∈ E, r := by
          rw [Finset.expect_sum_comm]
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Finset.mul_expect, ← Finset.expect_div]
          change r * (m i / m i) = r
          rw [div_self (ne_of_gt (hpos i hi)), mul_one]
        _ = 1 := hw
    calc
      _ = (∏ i ∈ E, m i ^ r) * (𝔼 a, ∏ i ∈ E, (f i a / m i) ^ r) := by
        rw [Finset.mul_expect]
        apply Finset.expect_congr rfl
        intro a _
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i hi
        rw [← Real.mul_rpow (hm i) (div_nonneg (hf i a) (hm i)),
          mul_div_cancel₀ _ (ne_of_gt (hpos i hi))]
      _ ≤ (∏ i ∈ E, m i ^ r) * 1 :=
        mul_le_mul_of_nonneg_left hnorm (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hm i) _))
      _ = _ := mul_one _

private theorem holder_with_constants {A I : Type} [Fintype A] [Nonempty A] [Fintype I]
    {h : ℕ} (hh : 0 < h) (E : Finset I) (hE : E.card = h)
    (f : I → A → ℝ) (hf : ∀ i a, 0 ≤ f i a)
    (hc : ∀ i ∉ E, ∀ a, f i a = (𝔼 b, f i b)) :
    (𝔼 a, ∏ i, f i a ^ (1 / (h : ℝ))) ≤
      ∏ i, (𝔼 a, f i a) ^ (1 / (h : ℝ)) := by
  classical
  let r : ℝ := 1 / (h : ℝ)
  let b := ∏ i ∈ univ \ E, (𝔼 a, f i a) ^ r
  change (𝔼 a, ∏ i, f i a ^ r) ≤ ∏ i, (𝔼 a, f i a) ^ r
  have hb : 0 ≤ b :=
    Finset.prod_nonneg (fun i _ => Real.rpow_nonneg
      (Finset.expect_nonneg (fun a _ => hf i a)) _)
  have hs (a : A) : ∏ i, f i a ^ r = b * ∏ i ∈ E, f i a ^ r := by
    rw [← Finset.prod_sdiff (subset_univ E)]
    apply congrArg (fun c => c * ∏ i ∈ E, f i a ^ r)
    apply Finset.prod_congr rfl
    intro i hi
    rw [hc i (mem_sdiff.mp hi).2 a]
  calc
    _ = b * (𝔼 a, ∏ i ∈ E, f i a ^ r) := by
      rw [Finset.mul_expect]
      exact Finset.expect_congr rfl (fun a _ => hs a)
    _ ≤ b * (∏ i ∈ E, (𝔼 a, f i a) ^ r) :=
      mul_le_mul_of_nonneg_left (holder_product hh E hE f hf) hb
    _ = _ := Finset.prod_sdiff (subset_univ E)

private theorem mean_cons {A : Type} [Fintype A] {d : ℕ} (f : (Fin (d+1) → A) → ℝ) :
    (𝔼 x, f x) = 𝔼 x : Fin d → A, 𝔼 a : A, f (Fin.cons a x) := by
  calc
    _ = (𝔼 p : A × (Fin d → A), f (Fin.cons p.1 p.2)) :=
      Fintype.expect_equiv (Fin.consEquiv (fun _ => A)).symm _ _ (by
        intro x
        exact congrArg f ((Fin.consEquiv (fun _ => A)).apply_symm_apply x).symm)
    _ = (𝔼 a : A, 𝔼 x : Fin d → A, f (Fin.cons a x)) := by
      simpa only [Finset.univ_product_univ] using
        (Finset.expect_product' (univ : Finset A) (univ : Finset (Fin d → A))
          (fun a x => f (Fin.cons a x)))
    _ = _ := Finset.expect_comm _ _ _

private theorem dependent_mean_fin {A I : Type} [Fintype A] [Nonempty A] [Fintype I]
    {h : ℕ} (hh : 0 < h) (d : ℕ) (D : I → Finset (Fin d))
    (hcover : ∀ w : Fin d, (satisfying (fun i => w ∈ D i)).card = h)
    (f : I → (Fin d → A) → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (hdep : ∀ i x y, (∀ w ∈ D i, x w = y w) → f i x = f i y) :
    (𝔼 x : Fin d → A, ∏ i, f i x ^ (1 / (h : ℝ))) ≤
      ∏ i, (𝔼 x : Fin d → A, f i x) ^ (1 / (h : ℝ)) := by
  classical
  induction d with
  | zero =>
    let x₀ : Fin 0 → A := fun i => Fin.elim0 i
    have hm (g : (Fin 0 → A) → ℝ) : (𝔼 x, g x) = g x₀ := by
      rw [← Fintype.expect_const (ι := Fin 0 → A) (g x₀)]
      exact Finset.expect_congr rfl (fun x _ => congrArg g (Subsingleton.elim x x₀))
    simp only [hm, le_refl]
  | succ d ih =>
    let D' (i : I) := satisfying (fun w : Fin d => w.succ ∈ D i)
    let f' (i : I) (x : Fin d → A) := (𝔼 a : A, f i (Fin.cons a x))
    have hc' (w : Fin d) : (satisfying (fun i => w ∈ D' i)).card = h := by
      have he : satisfying (fun i => w ∈ D' i) = satisfying (fun i => w.succ ∈ D i) := by
        ext i
        simp [D', satisfying]
      rw [he]
      exact hcover w.succ
    have hn' (i : I) (x : Fin d → A) : 0 ≤ f' i x :=
      Finset.expect_nonneg (fun a _ => hf i (Fin.cons a x))
    have hd' (i : I) (x y : Fin d → A) (he : ∀ w ∈ D' i, x w = y w) : f' i x = f' i y := by
      apply Finset.expect_congr rfl
      intro a _
      apply hdep
      intro w
      refine Fin.cases ?_ (fun j => ?_) w
      · intro _
        simp
      · intro hj
        simpa using he j (by simpa [D', satisfying] using hj)
    let E := satisfying (fun i => (0 : Fin (d+1)) ∈ D i)
    have hE : E.card = h := hcover 0
    have hconst (x : Fin d → A) (i : I) (hi : i ∉ E) (a : A) : f i (Fin.cons a x) = f' i x := by
      have hi' : (0 : Fin (d+1)) ∉ D i := by simpa [E, satisfying] using hi
      rw [← Fintype.expect_const (ι := A) (f i (Fin.cons a x))]
      apply Finset.expect_congr rfl
      intro a' _
      apply hdep
      intro w
      refine Fin.cases ?_ (fun j => ?_) w
      · exact fun hzero => (hi' hzero).elim
      · intro _
        simp
    calc
      _ = (𝔼 x : Fin d → A, 𝔼 a : A, ∏ i, f i (Fin.cons a x) ^ (1 / (h : ℝ))) :=
        mean_cons (fun x : Fin (d+1) → A => ∏ i, f i x ^ (1 / (h : ℝ)))
      _ ≤ (𝔼 x : Fin d → A, ∏ i, f' i x ^ (1 / (h : ℝ))) := by
        apply Finset.expect_le_expect
        intro x _
        exact holder_with_constants hh E hE (fun i a => f i (Fin.cons a x))
          (fun i a => hf i _) (hconst x)
      _ ≤ ∏ i, (𝔼 x, f' i x) ^ (1 / (h : ℝ)) := ih D' hc' f' hn' hd'
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _
        rw [mean_cons (f i)]

private theorem dependent_mean_product {A W I : Type}
    [Fintype A] [Nonempty A] [Fintype W] [DecidableEq W] [Fintype I]
    {h : ℕ} (hh : 0 < h) (D : I → Finset W)
    (hcover : ∀ w : W, (satisfying (fun i => w ∈ D i)).card = h)
    (f : I → (W → A) → ℝ) (hf : ∀ i x, 0 ≤ f i x)
    (hdep : ∀ i x y, (∀ w ∈ D i, x w = y w) → f i x = f i y) :
    (𝔼 x : W → A, ∏ i, f i x ^ (1 / (h : ℝ))) ≤
      ∏ i, (𝔼 x : W → A, f i x) ^ (1 / (h : ℝ)) := by
  classical
  let e := Fintype.equivFin W
  let D' i := (D i).map e.toEmbedding
  let f' (i : I) (x : Fin (Fintype.card W) → A) := f i (x ∘ e)
  have hen (w : Fin (Fintype.card W)) (i : I) : w ∈ D' i ↔ e.symm w ∈ D i := by
    simpa [D'] using (Finset.mem_map_equiv (f := e) (s := D i) (b := w))
  have hc' (w : Fin (Fintype.card W)) : (satisfying (fun i => w ∈ D' i)).card = h := by
    simpa only [hen] using hcover (e.symm w)
  have he (g : (W → A) → ℝ) : (𝔼 x, g x) = 𝔼 y : Fin (Fintype.card W) → A, g (y ∘ e) := by
    apply Fintype.expect_equiv (Equiv.arrowCongr e (.refl A))
    intro x
    congr 1
    funext w
    simp
  simp_rw [he]
  apply dependent_mean_fin hh _ D' hc' f' (fun i x => hf i _)
  intro i x y hx
  apply hdep
  intro w hw
  exact hx (e w) ((hen (e w) i).mpr (by simpa using hw))

private theorem projection_bound {A W I : Type}
    [Fintype A] [Nonempty A] [Fintype W] [DecidableEq W] [Fintype I]
    {h : ℕ} (hh : 0 < h) (D : I → Finset W)
    (hcover : ∀ w : W, (satisfying (fun i => w ∈ D i)).card = h)
    (P : I → (W → A) → Prop)
    (hdep : ∀ i x y, (∀ w ∈ D i, x w = y w) → (P i x ↔ P i y)) :
    probability (fun x => ∀ i, P i x) ≤ ∏ i, (probability (P i)) ^ (1 / (h : ℝ)) := by
  classical
  let f (i : I) (x : W → A) : ℝ := if P i x then 1 else 0
  have hf i x : 0 ≤ f i x := by dsimp [f]; split <;> norm_num
  have hfd i x y (hx : ∀ w ∈ D i, x w = y w) : f i x = f i y := by
    simp only [f, hdep i x y hx]
  have hr : (1 / (h : ℝ)) ≠ 0 := by positivity
  have hpoint (x : W → A) :
      (if ∀ i, P i x then 1 else (0 : ℝ)) = ∏ i, f i x ^ (1 / (h : ℝ)) := by
    split_ifs with ha
    · simp [f, ha]
    · obtain ⟨i, hi⟩ := not_forall.mp ha
      symm
      exact Finset.prod_eq_zero (mem_univ i) (by
        rw [show f i x = 0 by simp [f, hi], Real.zero_rpow hr])
  have hn : probability (fun x => ∀ i, P i x) =
      (𝔼 x : W → A, ∏ i, f i x ^ (1 / (h : ℝ))) := by
    rw [probability_eq_expect]
    apply Finset.expect_congr rfl
    intro x _
    by_cases hx : ∀ i, P i x <;> simpa [hx] using hpoint x
  have hi (i : I) : probability (P i) = 𝔼 x : W → A, f i x := by
    rw [probability_eq_expect]
  simp only [hn, hi]
  exact dependent_mean_product hh D hcover f hf hfd

/- Charts of the hypergraph power and their colour tests. -/

private abbrev Chart (η : ℕ) : Type := {w : Finset (Fin η) // w.card = 6}
private abbrev Star (η : ℕ) (i : Fin η) : Type := {w : Chart η // i ∈ w.val}
private abbrev Code (η t : ℕ) := Chart η → Word t

private def OnStar {η t : ℕ} (i : Fin η) (c : Fin 3) (x y : Code η t) : Prop :=
  ∀ w : Star η i, lexColour (x w.val) (y w.val) = c

private def colourWitness {η t : ℕ} (c : Fin 3) (x y : Code η t) : Prop :=
  ∃ i, OnStar i c x y

private def codeColour {η t : ℕ} (x y : Code η t) : Fin 3 :=
  if colourWitness 0 x y then 0 else if colourWitness 1 x y then 1 else 2

private def CodeCorner {η t : ℕ} (x y z : Code η t) : Prop :=
  ∃ i : Fin η, ∀ w : Star η i, LexCorner (x w.val) (y w.val) (z w.val)

private theorem common_chart {η : ℕ} (hη : 6 ≤ η) (S : Finset (Fin η)) (hS : S.card ≤ 6) :
    ∃ w : Chart η, S ⊆ w.val := by
  obtain ⟨w, hsub, _, hcard⟩ := Finset.exists_subsuperset_card_eq (subset_univ S) hS
    (show 6 ≤ (univ : Finset (Fin η)).card by simpa using hη)
  exact ⟨⟨w, hcard⟩, hsub⟩

private theorem common_chart_pair {η : ℕ} (hη : 6 ≤ η) (i j : Fin η) :
    ∃ w : Chart η, i ∈ w.val ∧ j ∈ w.val := by
  obtain ⟨w, hw⟩ := common_chart hη {i, j} ((Finset.card_insert_le _ _).trans (by simp))
  exact ⟨w, hw (by simp), hw (by simp)⟩

private def chartEquiv {η : ℕ} (e : Equiv.Perm (Fin η)) : Chart η ≃ Chart η :=
  e.finsetCongr.subtypeEquiv (fun w => by simp [Equiv.finsetCongr_apply])

private def starEquiv {η : ℕ} (i j : Fin η) : Star η i ≃ Star η j :=
  (chartEquiv (Equiv.swap i j)).subtypeEquiv (fun w => by
    change i ∈ w.val ↔ j ∈ w.val.map (Equiv.swap i j).toEmbedding
    simp [Finset.mem_map_equiv])

private theorem stars_same_size {η : ℕ} (i j : Fin η) :
    Fintype.card (Star η i) = Fintype.card (Star η j) :=
  Fintype.card_congr (starEquiv i j)

private theorem codeColour_comm {η t : ℕ} (x y : Code η t) :
    codeColour x y = codeColour y x := by
  have h (c : Fin 3) : colourWitness c x y ↔ colourWitness c y x := by
    unfold colourWitness OnStar
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, fun w => (lexColour_comm _ _).trans (hi w)⟩
  simp only [codeColour, h]

private theorem witnesses_agree {η t : ℕ} (hη : 6 ≤ η) {x y : Code η t} {a b : Fin 3}
    (ha : colourWitness a x y) (hb : colourWitness b x y) : a = b := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  obtain ⟨w, hwi, hwj⟩ := common_chart_pair hη i j
  exact (hi ⟨w, hwi⟩).symm.trans (hj ⟨w, hwj⟩)

private theorem witness_of_codeColour {η t : ℕ} {x y : Code η t} {c : Fin 3}
    (hc : c ≠ 2) (h : codeColour x y = c) : colourWitness c x y := by
  unfold codeColour at h
  split_ifs at h with h₀ h₁
  · exact h ▸ h₀
  · exact h ▸ h₁
  · exact (hc h.symm).elim

private theorem codeCorner_colours {η t : ℕ} (hη : 6 ≤ η) {x y z : Code η t}
    (h : CodeCorner x y z) :
    codeColour x y = 0 ∧ codeColour x z = 1 ∧ codeColour y z = 2 ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨i, hi⟩ := h
  have hxy : colourWitness 0 x y := ⟨i, fun w => (lexCorners_colours (hi w)).1⟩
  have hxz : colourWitness 1 x z := ⟨i, fun w => (lexCorners_colours (hi w)).2.1⟩
  have hyz : colourWitness 2 y z := ⟨i, fun w => (lexCorners_colours (hi w)).2.2.1⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hxz' : ¬ colourWitness 0 x z := fun h => h01 (witnesses_agree hη h hxz)
  have hyz₀ : ¬ colourWitness 0 y z := fun h => h02 (witnesses_agree hη h hyz)
  have hyz₁ : ¬ colourWitness 1 y z := fun h => h12 (witnesses_agree hη h hyz)
  obtain ⟨w, hwi, _⟩ := common_chart_pair hη i i
  obtain ⟨_, _, _, hxy', hxz'', hyz'⟩ := lexCorners_colours (hi ⟨w, hwi⟩)
  exact ⟨by simp [codeColour, hxy], by simp [codeColour, hxz, hxz'],
    by simp [codeColour, hyz₀, hyz₁], fun e => hxy' (congrFun e w),
    fun e => hxz'' (congrFun e w), fun e => hyz' (congrFun e w)⟩

private def orderedPairs4 : Finset (Fin 4 × Fin 4) :=
  univ.filter (fun p => p.1 < p.2)

private theorem orderedPairs4_card : orderedPairs4.card = 6 := by
  decide

private theorem codeColour_avoids_path {η t : ℕ} (hη : 6 ≤ η) (x : Fin 4 → Code η t) :
    ¬ ∀ a b : Fin 4, a ≠ b → codeColour (x a) (x b) = pathColour a b := by
  classical
  intro h
  have hW (p : orderedPairs4) :
      ∃ i, OnStar i (pathColour p.val.1 p.val.2) (x p.val.1) (x p.val.2) := by
    have hp : p.val.1 < p.val.2 := (mem_filter.mp p.property).2
    have hne : pathColour p.val.1 p.val.2 ≠ 2 := by
      unfold pathColour
      split <;> decide
    exact witness_of_codeColour hne (h p.val.1 p.val.2 hp.ne)
  choose f hf using hW
  let S := univ.image f
  have hS : S.card ≤ 6 := by
    exact card_image_le.trans (by simp [orderedPairs4_card])
  obtain ⟨w, hw⟩ := common_chart hη S hS
  have hpair (a b : Fin 4) (hab : a < b) : lexColour (x a w) (x b w) = pathColour a b := by
    let p : orderedPairs4 := ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hab⟩⟩
    have he : f p ∈ w.val := hw (mem_image_of_mem f (mem_univ p))
    exact hf p ⟨w, he⟩
  apply lexColour_avoids_path t (fun a => x a w)
  intro a b hab
  rcases lt_or_gt_of_ne hab with hl | hl
  · exact hpair a b hl
  · rw [lexColour_comm, pathColour_comm]
    exact hpair b a hl

private theorem probability_equiv {A B : Type} [Fintype A] [Fintype B]
    (e : A ≃ B) (P : B → Prop) :
    probability (fun a => P (e a)) = probability P := by
  classical
  have h : (satisfying (fun a => P (e a))).map e.toEmbedding = satisfying P := by
    ext b
    simp [Finset.mem_map_equiv, mem_satisfying]
  unfold probability fraction
  rw [← h, card_map, Fintype.card_congr e]

private theorem probability_restrict {A I J : Type}
    [Fintype A] [Nonempty A] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ↪ J) (P : (I → A) → Prop) :
    probability (fun f : J → A => P (f ∘ e)) = probability P := by
  classical
  let K := {j : J // j ∉ Set.range e}
  let E : (J → A) ≃ ((I → A) × (K → A)) := {
    toFun := fun f => (f ∘ e, fun j => f j.val)
    invFun := fun p j =>
      if h : j ∈ Set.range e then p.1 (Classical.choose h) else p.2 ⟨j, h⟩
    left_inv := by
      intro f
      funext j
      dsimp
      split
      · rename_i h
        exact congrArg f (Classical.choose_spec h)
      · rfl
    right_inv := by
      intro p
      apply Prod.ext
      · funext i
        have h : e i ∈ Set.range e := ⟨i, rfl⟩
        simp only [Function.comp_apply, dif_pos h]
        exact congrArg p.1 (e.injective (Classical.choose_spec h))
      · funext j
        simp only [dif_neg j.property]
        rfl }
  have hprod : satisfying (fun p : (I → A) × (K → A) => P p.1) =
      satisfying P ×ˢ univ := by
    ext p
    simp [mem_satisfying]
  calc
    _ = probability (fun p : (I → A) × (K → A) => P p.1) := probability_equiv E _
    _ = _ := by
      simp only [probability, hprod, fraction, card_product, card_univ, Fintype.card_prod, Nat.cast_mul]
      have hK : (Fintype.card (K → A) : ℝ) ≠ 0 := by positivity
      rw [mul_div_mul_right _ _ hK]

/- Amplification and selection of a sample with no large stable set. -/

private theorem projection_arithmetic (q c : ℕ) (hq : 4 ≤ q) :
    let M : ℕ := 2 ^ (boxExponent * q)
    ((4 / (2 : ℝ) ^ q) ^ M) ^ (2 * (boxExponent * c + 1)) <
      1 / (M : ℝ) ^ (c * M) := by
  let M : ℕ := 2 ^ (boxExponent * q)
  let L := boxExponent * c + 1
  let a : ℝ := (2 : ℝ) ^ q
  change ((4 / a) ^ M) ^ (2 * L) < _
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : 16 ≤ a := by
    exact (show (16 : ℝ) = 2 ^ 4 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) hq)
  have hsquare : (4 / a) ^ 2 ≤ 1 / a := by
    rw [show (4 / a) ^ 2 = (16 / a) / a by ring]
    exact div_le_div_of_nonneg_right ((div_le_one ha).mpr ha₁) ha.le
  calc
    _ = ((4 / a) ^ 2) ^ (L * M) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    _ ≤ (1 / a) ^ (L * M) := pow_le_pow_left₀ (by positivity) hsquare _
    _ = 1 / (2 : ℝ) ^ (q * (L * M)) := by dsimp [a]; rw [div_pow, one_pow, ← pow_mul]
    _ < 1 / (M : ℝ) ^ (c * M) := by
      have hM : (M : ℝ) = (2 : ℝ) ^ (boxExponent * q) := by simp [M]
      rw [hM, ← pow_mul]
      apply one_div_lt_one_div_of_lt (by positivity)
      apply pow_lt_pow_right₀ (by norm_num)
      rw [show q * (L * M) = (boxExponent * q) * (c * M) + q * M by dsimp [L]; ring]
      have hpos : 0 < q * M := Nat.mul_pos (by omega) (by dsimp [M]; positivity)
      omega

set_option maxHeartbeats 500000 in
private theorem code_tuple_bound {η t M s : ℕ}
    (hs : ∀ i : Fin η, Fintype.card (Star η i) = s)
    {p : ℝ}
    (hbase : probability (StableTuple (ι := Fin M) (TensorCorner (s := s) (t := t))) ≤ p) :
    probability (StableTuple (ι := Fin M) (CodeCorner (η := η) (t := t))) ≤
      (p ^ (1 / (6 : ℝ))) ^ η := by
  classical
  let Cube := Chart η → Fin M → Word t
  let D (i : Fin η) := satisfying (fun w : Chart η => i ∈ w.val)
  have hcover (w : Chart η) : (satisfying (fun i => w ∈ D i)).card = 6 := by
    have he : satisfying (fun i => w ∈ D i) = w.val := by
      ext i
      simp only [D, mem_satisfying]
    rw [he]
    exact w.property
  let Local (i : Fin η) (z : Star η i → Fin M → Word t) : Prop :=
    ∀ a b c : Fin M, ¬ ∀ w : Star η i, LexCorner (z w a) (z w b) (z w c)
  let P (i : Fin η) (z : Cube) := Local i (fun w => z w.val)
  have hdep (i : Fin η) (x y : Cube) (h : ∀ w ∈ D i, x w = y w) : P i x ↔ P i y := by
    have he : (fun w : Star η i => x w.val) = fun w : Star η i => y w.val := by
      funext w
      exact h w.val ((mem_satisfying (P := fun w : Chart η => i ∈ w.val)).2 w.property)
    change Local i (fun w => x w.val) ↔ Local i (fun w => y w.val)
    rw [he]
  have hp (i : Fin η) : probability (P i) ≤ p := by
    let e : Star η i ↪ Chart η := ⟨Subtype.val, Subtype.val_injective⟩
    let f : Star η i ≃ Fin s := (Fintype.equivFin (Star η i)).trans (finCongr (hs i))
    let E : (Star η i → Fin M → Word t) ≃ (Fin M → Product s t) := {
      toFun := fun x a w => x (f.symm w) a
      invFun := fun x w a => x a (f w)
      left_inv := by intro x; funext w a; simp
      right_inv := by intro x; funext a w; simp }
    have he (x : Star η i → Fin M → Word t) :
        Local i x ↔ StableTuple (TensorCorner (s := s) (t := t)) (E x) := by
      constructor
      · intro h a b c hh
        apply h a b c
        intro w
        simpa [E] using hh (f w)
      · intro h a b c hh
        exact h a b c (fun w => hh (f.symm w))
    calc
      _ = probability (Local i) := probability_restrict e (Local i)
      _ = probability (fun x => StableTuple (TensorCorner (s := s) (t := t)) (E x)) :=
        probability_congr he
      _ = probability (StableTuple (ι := Fin M) (TensorCorner (s := s) (t := t))) :=
        probability_equiv E _
      _ ≤ _ := hbase
  let E : (Fin M → Code η t) ≃ Cube := ⟨fun x w a => x a w, fun x a w => x w a,
    fun _ => rfl, fun _ => rfl⟩
  have he (x : Fin M → Code η t) :
      StableTuple (CodeCorner (η := η) (t := t)) x ↔ ∀ i, P i (E x) := by
    constructor
    · intro h i a b c hh
      exact h a b c ⟨i, hh⟩
    · intro h a b c hh
      obtain ⟨i, hi⟩ := hh
      exact h i a b c hi
  have h₁ : probability (StableTuple (ι := Fin M) (CodeCorner (η := η) (t := t))) =
      probability (fun x : Fin M → Code η t => ∀ i : Fin η, P i (E x)) := by
    exact probability_congr he
  have h₂ : probability (fun x : Fin M → Code η t => ∀ i : Fin η, P i (E x)) =
      probability (fun z : Cube => ∀ i : Fin η, P i z) :=
    probability_equiv E (fun z : Cube => ∀ i : Fin η, P i z)
  have h₃ : probability (fun z : Cube => ∀ i : Fin η, P i z) ≤
      ∏ i : Fin η, (probability (P i)) ^ (1 / (6 : ℝ)) :=
    projection_bound (A := Fin M → Word t) (W := Chart η) (I := Fin η) (h := 6)
      (by decide) D hcover P hdep
  have hprob_nonneg (i : Fin η) : 0 ≤ probability (P i) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h₄ : (∏ i : Fin η, (probability (P i)) ^ (1 / (6 : ℝ))) ≤
      (p ^ (1 / (6 : ℝ))) ^ η := by
    calc
      _ ≤ ∏ _i : Fin η, p ^ (1 / (6 : ℝ)) :=
        Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (hprob_nonneg i) _)
          (fun i _ => Real.rpow_le_rpow (hprob_nonneg i) (hp i) (by norm_num))
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]
  rw [h₁, h₂]
  exact h₃.trans h₄

set_option maxHeartbeats 500000 in
private theorem amplify_count (c : ℕ) :
    ∃ η t M : ℕ, 6 ≤ η ∧ 1 ≤ M ∧
      probability (StableTuple (ι := Fin M) (CodeCorner (η := η) (t := t))) <
        1 / (M : ℝ) ^ (c * M) := by
  classical
  let L := 2 * (boxExponent * c + 1)
  let η := 6 * L
  have hη : 6 ≤ η := by dsimp [η, L]; omega
  let i₀ : Fin η := ⟨0, by omega⟩
  let s := Fintype.card (Star η i₀)
  obtain ⟨q, hsq, hq, hgrowth⟩ := sampling_scale s
  let t := 480 * q
  let M := 2 ^ (boxExponent * q)
  have hM : 1 ≤ M := by
    have hh : 0 < M := by dsimp [M]; positivity
    omega
  refine ⟨η, t, M, hη, hM, ?_⟩
  let p : ℝ := (4 / (2 : ℝ) ^ q) ^ M
  have hp₀ : 0 ≤ p := by dsimp [p]; positivity
  calc
    _ ≤ (p ^ (1 / (6 : ℝ))) ^ η :=
      code_tuple_bound (η := η) (t := t) (M := M) (s := s)
        (fun i => stars_same_size i i₀) (stable_tuple_bound hsq hq hgrowth)
    _ = p ^ L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp₀]
      have hh : 1 / (6 : ℝ) * (η : ℝ) = (L : ℝ) := by dsimp [η]; push_cast; ring
      rw [hh, Real.rpow_natCast]
    _ < _ := projection_arithmetic q c hq

private theorem good_sample {A : Type} [Fintype A] [Nonempty A]
    {R : A → A → A → Prop} {M N : ℕ} (hN : 0 < N)
    (h : probability (StableTuple (ι := Fin M) R) < 1 / (N : ℝ) ^ M) :
    ∃ f : Fin N → A, ∀ e : Fin M ↪ Fin N, ¬ StableTuple R (f ∘ e) := by
  classical
  let I := Fin M ↪ Fin N
  let P (e : I) (f : Fin N → A) := StableTuple R (f ∘ e)
  let p := probability (StableTuple (ι := Fin M) R)
  have hnum : Fintype.card I ≤ N ^ M := by
    simpa only [Fintype.card_pi_const, Fintype.card_fin] using
      (Fintype.card_le_of_injective (fun e : I => (e : Fin M → Fin N)) Function.Embedding.coe_injective)
  have hp : 0 ≤ p := by unfold p probability fraction; positivity
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hprob : probability (fun f => ∃ e, P e f) < 1 := by
    calc
      _ ≤ ∑ e, probability (P e) := probability_exists_le_sum P
      _ = ∑ _e : I, p := by simp only [P, p, probability_restrict]
      _ = (Fintype.card I : ℝ) * p := by simp
      _ ≤ (N : ℝ) ^ M * p := mul_le_mul_of_nonneg_right (by exact_mod_cast hnum) hp
      _ < (N : ℝ) ^ M * (1 / (N : ℝ) ^ M) := mul_lt_mul_of_pos_left h (by positivity)
      _ = 1 := by field_simp
  obtain ⟨f, hf⟩ := probability_lt_one_exists hprob
  exact ⟨f, fun e he => hf ⟨e, he⟩⟩

/- Translate the pair colour rule to the catalogue statement. -/

private def pattern : Sym2 (Fin 4) → Fin 3 :=
  Sym2.lift ⟨pathColour, pathColour_comm⟩

private def codeEdge {η t N : ℕ} (x : Fin N → Code η t) : Sym2 (Fin N) → Fin 3 :=
  Sym2.lift ⟨fun a b => codeColour (x a) (x b), fun a b => codeColour_comm (x a) (x b)⟩

private theorem counterexamples (c : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ col : Sym2 (Fin (M ^ c)) → Fin 3,
      (¬ ∃ f : Fin 4 → Fin (M ^ c), Function.Injective f ∧
        ∀ a b : Fin 4, a ≠ b → col s(f a, f b) = pattern s(a, b)) ∧
      ∀ S : Finset (Fin (M ^ c)),
        (OMA.S_opg_multicolour_erdos_hajnal_conjecture.colorsOn col S).card ≤ 2 → S.card < M := by
  classical
  obtain ⟨η, t, M, hη, hM, hprob⟩ := amplify_count c
  have hN : 0 < M ^ c := pow_pos (by omega) _
  have hsmall : probability (StableTuple (ι := Fin M) (CodeCorner (η := η) (t := t))) <
      1 / ((M ^ c : ℕ) : ℝ) ^ M := by
    simpa only [Nat.cast_pow, ← pow_mul] using hprob
  obtain ⟨x, hx⟩ := good_sample hN hsmall
  refine ⟨M, hM, codeEdge x, ?_, ?_⟩
  · rintro ⟨f, _, hf⟩
    exact codeColour_avoids_path hη (x ∘ f) hf
  · intro S hS
    by_contra! hlarge
    have hcard : M ≤ Fintype.card S := by simpa using hlarge
    obtain ⟨ef⟩ := Fin.nonempty_embedding_iff.mpr hcard
    let eS : Fin M ↪ S := ef.trans (Fintype.equivFin S).symm.toEmbedding
    let e : Fin M ↪ Fin (M ^ c) := eS.trans (Function.Embedding.subtype _)
    have hem (i : Fin M) : e i ∈ S := (eS i).property
    have hnot := hx e
    unfold StableTuple at hnot
    push Not at hnot
    obtain ⟨i, j, k, hh⟩ := hnot
    obtain ⟨hc₀, hc₁, hc₂, h₀, h₁, h₂⟩ := codeCorner_colours hη hh
    let C := OMA.S_opg_multicolour_erdos_hajnal_conjecture.colorsOn (codeEdge x) S
    have hmem (a b : Fin M) (hne : x (e a) ≠ x (e b)) :
        codeColour (x (e a)) (x (e b)) ∈ C := by
      have hab : e a ≠ e b := hne ∘ congrArg x
      exact Finset.mem_image.mpr ⟨(e a, e b), by simp [hem, hab], rfl⟩
    have h0 : (0 : Fin 3) ∈ C := hc₀ ▸ hmem i j h₀
    have h1 : (1 : Fin 3) ∈ C := hc₁ ▸ hmem i k h₁
    have h2 : (2 : Fin 3) ∈ C := hc₂ ▸ hmem j k h₂
    have hall : (univ : Finset (Fin 3)) ⊆ C := by
      intro a _
      fin_cases a
      · exact h0
      · exact h1
      · exact h2
    have hh := card_le_card hall
    rw [card_univ, Fintype.card_fin] at hh
    exact (by decide : ¬ (3 ≤ 2)) (hh.trans hS)

end

end OMA.MulticolourCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_multicolour_erdos_hajnal_conjecture.main) := by
  intro h
  obtain ⟨ε, hε, H⟩ := h 4 3 OMA.MulticolourCounterexample.pattern (by decide) (by decide)
  obtain ⟨a, ha⟩ := exists_nat_ge (1 / ε)
  let c := a + 1
  have hce : 1 ≤ (c : ℝ) * ε := by
    apply (div_le_iff₀ hε).mp
    exact ha.trans (by dsimp [c]; push_cast; linarith)
  obtain ⟨M, hM, col, hfree, hlarge⟩ := OMA.MulticolourCounterexample.counterexamples c
  have hM' : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hpow : (M : ℝ) ≤ ((M ^ c : ℕ) : ℝ) ^ ε := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)]
    calc
      (M : ℝ) = (M : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hM' hce
  rcases H (M ^ c) col with hp | ⟨S, hs, hcolors⟩
  · exact hfree hp
  · have hMle : M ≤ S.card := by exact_mod_cast hpow.trans hs
    exact (not_lt_of_ge hMle) (hlarge S (by simpa using hcolors))
