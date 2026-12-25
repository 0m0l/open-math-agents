import OMAStatements.S_mo_509245
import Mathlib

namespace OMA.S_mo_509245

/-! ### Uniform smoothing region counts -/

private lemma whiteStep_fold_horiz (w : List Step) (k : ℕ) :
    w.foldl whiteStep (.horiz, k) =
      if w.count .R = 0 then (.horiz, k) else (.vert, k + w.count .R - 1) := by
  induction w generalizing k with
  | nil => simp
  | cons s t ih =>
    cases s with
    | L =>
      simp [whiteStep, ih]
    | R =>
      simp only [List.foldl_cons, whiteStep, List.count_cons_self]
      have hvert : ∀ (u : List Step) (m : ℕ),
          u.foldl whiteStep (.vert, m) = (.vert, m + u.count .R) := by
        intro u m
        induction u generalizing m with
        | nil => simp
        | cons a b ihu =>
          cases a with
          | L => simpa [whiteStep] using ihu m
          | R =>
            simp only [List.foldl_cons, whiteStep, List.count_cons_self]
            rw [ihu (m + 1)]
            ext
            · simp
            · simp; omega
      rw [hvert]
      ext
      · simp
      · simp

private lemma blackStep_fold_horiz (w : List Step) (k : ℕ) :
    w.foldl blackStep (.horiz, k) = (.horiz, k + w.count .L) := by
  induction w generalizing k with
  | nil => simp
  | cons s t ih =>
    cases s with
    | R => simpa [blackStep] using ih k
    | L =>
      simp only [List.foldl_cons, blackStep, List.count_cons_self]
      rw [ih (k + 1)]
      ext
      · simp
      · simp; omega

private theorem whiteRegions_eq (w : List Step) : whiteRegions w = countR w + 1 := by
  unfold whiteRegions countR
  rw [whiteStep_fold_horiz]
  split_ifs with h
  · simp [closeCircles, h]
  · simp [closeCircles]
    omega

private theorem blackRegions_eq (w : List Step) : blackRegions w = countL w + 1 := by
  unfold blackRegions countL
  rw [blackStep_fold_horiz]
  simp [closeCircles]

private theorem checkerboardDiff_eq (w : List Step) :
    checkerboardDiff w = (countR w : ℤ) - (countL w : ℤ) := by
  unfold checkerboardDiff
  rw [whiteRegions_eq, blackRegions_eq]
  omega

/-! ### Self-crossing and mixed-crossing decomposition -/

private lemma sum_map_eq_filter_add (xs : List Crossing) (p : Crossing → Bool) (f : Crossing → ℤ) :
    (xs.map f).sum = ((xs.filter p).map f).sum + ((xs.filter (fun c => !p c)).map f).sum := by
  induction xs with
  | nil => simp
  | cons x t ih =>
    cases hp : p x <;> simp [hp, ih] <;> ring

private lemma crossingSign_self_eq (st : TangleState) (σ : Bool → ℤ)
    (hσ : ∀ b, σ b = 1 ∨ σ b = -1) (c : Crossing)
    (hself : isSelfCrossing st c = true) :
    crossingSign st σ c = crossingSign st (fun _ => 1) c := by
  unfold isSelfCrossing crossingSign at *
  by_cases htwo : isTwoComp st = true
  · have hEq : c.arc1 = c.arc2 := by
      simp [htwo] at hself
      exact hself
    simp only [htwo, ite_true, hEq]
    have hsq : σ c.arc2 * σ c.arc2 = 1 := by
      rcases hσ c.arc2 with h | h <;> simp [h]
    calc
      c.relSign * σ c.arc2 * σ c.arc2 = c.relSign * (σ c.arc2 * σ c.arc2) := by ring
      _ = c.relSign * 1 := by rw [hsq]
      _ = c.relSign * 1 * 1 := by ring
  · simp [htwo]

private lemma self_sum_eq (st : TangleState) (σ : Bool → ℤ) (hσ : ∀ b, σ b = 1 ∨ σ b = -1) :
    ((st.crossings.filter (isSelfCrossing st)).map (crossingSign st σ)).sum =
      ((st.crossings.filter (isSelfCrossing st)).map (crossingSign st (fun _ => 1))).sum := by
  congr 1
  apply List.map_congr_left
  intro c hc
  exact crossingSign_self_eq st σ hσ c (List.mem_filter.mp hc).2

private theorem taitWrithe_eq_self_add_mixed (w : List Step) (σ : Bool → ℤ)
    (hσ : ∀ b, σ b = 1 ∨ σ b = -1) :
    taitWrithe w σ = selfWrithe w + mixedWrithe w σ := by
  unfold taitWrithe selfWrithe mixedWrithe
  rw [sum_map_eq_filter_add (buildTangle w).crossings (isSelfCrossing (buildTangle w))
      (crossingSign (buildTangle w) σ)]
  rw [self_sum_eq (buildTangle w) σ hσ]

/-! ### Cancellation of mixed crossings under orientation averaging -/

private lemma mixed_sum_cancel (st : TangleState) (xs : List Crossing)
    (hxs : ∀ c ∈ xs, isSelfCrossing st c = false) :
    (xs.map (crossingSign st (fun _ => 1))).sum +
    (xs.map (crossingSign st (fun b => if b then -1 else 1))).sum +
    (xs.map (crossingSign st (fun b => if b then 1 else -1))).sum +
    (xs.map (crossingSign st (fun _ => -1))).sum = 0 := by
  induction xs with
  | nil => simp
  | cons c t ih =>
    have hc := hxs c (by simp)
    have ht : ∀ x ∈ t, isSelfCrossing st x = false := fun x hx => hxs x (by simp [hx])
    have htwo : isTwoComp st = true := by
      unfold isSelfCrossing at hc
      cases h : isTwoComp st <;> simp [h] at hc ⊢
    have hneq : c.arc1 ≠ c.arc2 := by
      unfold isSelfCrossing at hc
      simp [htwo] at hc
      exact hc
    have hterm :
        crossingSign st (fun _ => 1) c +
        crossingSign st (fun b => if b then -1 else 1) c +
        crossingSign st (fun b => if b then 1 else -1) c +
        crossingSign st (fun _ => -1) c = 0 := by
      unfold crossingSign
      simp only [htwo, ite_true]
      cases h1 : c.arc1 <;> cases h2 : c.arc2
      · exact absurd (h1.trans h2.symm) hneq
      · simp
      · simp
      · exact absurd (h1.trans h2.symm) hneq
    have ih' := ih ht
    simp only [List.map_cons, List.sum_cons]
    linarith

private theorem mean_mixedWrithe_eq_zero (w : List Step) :
    (mixedWrithe w (fun _ => 1) : ℚ) +
    (mixedWrithe w (fun b => if b then -1 else 1) : ℚ) +
    (mixedWrithe w (fun b => if b then 1 else -1) : ℚ) +
    (mixedWrithe w (fun _ => -1) : ℚ) = 0 := by
  have hz :
      mixedWrithe w (fun _ => 1) +
      mixedWrithe w (fun b => if b then -1 else 1) +
      mixedWrithe w (fun b => if b then 1 else -1) +
      mixedWrithe w (fun _ => -1) = 0 := by
    unfold mixedWrithe
    apply mixed_sum_cancel
    intro c hc
    have h := (List.mem_filter.mp hc).2
    simpa using h
  exact_mod_cast hz

end OMA.S_mo_509245

theorem OMA.solution : type_of% @OMA.S_mo_509245.main := by
  intro w
  refine ⟨⟨OMA.S_mo_509245.whiteRegions_eq w, OMA.S_mo_509245.blackRegions_eq w⟩, ?_, ?_⟩
  · intro σ hσ
    unfold OMA.S_mo_509245.stasiakValue
    rw [OMA.S_mo_509245.taitWrithe_eq_self_add_mixed w σ hσ,
        OMA.S_mo_509245.checkerboardDiff_eq w]
    ring
  · have h1 := OMA.S_mo_509245.taitWrithe_eq_self_add_mixed w (fun _ => 1) (fun _ => Or.inl rfl)
    have h2 := OMA.S_mo_509245.taitWrithe_eq_self_add_mixed w (fun b => if b then -1 else 1)
      (fun b => by cases b <;> simp)
    have h3 := OMA.S_mo_509245.taitWrithe_eq_self_add_mixed w (fun b => if b then 1 else -1)
      (fun b => by cases b <;> simp)
    have h4 := OMA.S_mo_509245.taitWrithe_eq_self_add_mixed w (fun _ => -1) (fun _ => Or.inr rfl)
    have hm := OMA.S_mo_509245.mean_mixedWrithe_eq_zero w
    have hb := OMA.S_mo_509245.checkerboardDiff_eq w
    unfold OMA.S_mo_509245.meanStasiak OMA.S_mo_509245.stasiakValue
    rw [h1, h2, h3, h4, hb]
    push_cast
    linarith
