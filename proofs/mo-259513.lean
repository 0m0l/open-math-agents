import OMAStatements.S_mo_259513

open OMA.S_mo_259513 Finset

private lemma splitRow {n} (r : Row (n+1)) (t : ℚ) (x : Fin n → ℚ) :
    accepts r (Fin.cons t x) ↔ r.coeff 0 * t + leftSide r x ≤ r.rhs := by
  simp [accepts, Fin.sum_univ_succ, leftSide]

private lemma pairedBound {n} (l u : Row (n+1)) (x : Fin n → ℚ) :
    accepts (paired l u) x ↔ bound l x ≤ bound u x := by
  simp only [accepts, paired, bound, leftSide, sub_mul, Finset.sum_sub_distrib]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [sub_div, sub_div]
  constructor <;> intro h <;> linarith

private lemma chooseBound (L U : Finset ℚ) (h : ∀ a ∈ L, ∀ b ∈ U, a ≤ b) :
    ∃ t : ℚ, (∀ a ∈ L, a ≤ t) ∧ ∀ b ∈ U, t ≤ b := by
  by_cases hl : L.Nonempty
  · exact ⟨L.max' hl, fun a ha => L.le_max' a ha, h _ (L.max'_mem hl)⟩
  · rw [not_nonempty_iff_eq_empty.mp hl] at *
    by_cases hu : U.Nonempty
    · exact ⟨U.min' hu, by simp, fun b hb => U.min'_le b hb⟩
    · exact ⟨0, by simp, by simp [not_nonempty_iff_eq_empty.mp hu]⟩

private lemma projectFeasible {n} (S : Finset (Row (n+1))) (x : Fin n → ℚ) :
    feasible (projection S) x ↔ ∃ t : ℚ, feasible S (Fin.cons t x) := by
  constructor
  · intro h
    have pairOK (l) (hl : l ∈ lowers S) (u) (hu : u ∈ uppers S) :
        bound l x ≤ bound u x := by
      apply (pairedBound l u x).mp
      exact h _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(l,u), Finset.mem_product.mpr ⟨hl,hu⟩, rfl⟩))
    obtain ⟨t, low, high⟩ := chooseBound
      ((lowers S).image (fun l => bound l x)) ((uppers S).image (fun u => bound u x))
      (by intro a ha b hb
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
          exact pairOK l hl u hu)
    refine ⟨t, fun r hr => (splitRow r t x).mpr ?_⟩
    rcases lt_trichotomy (r.coeff 0) 0 with hn | hz | hp
    · have w := low _ (mem_image_of_mem _ (show r ∈ lowers S from mem_filter.mpr ⟨hr,hn⟩))
      have w' := (div_le_iff_of_neg hn).mp w
      linarith only [w', mul_comm t (r.coeff 0)]
    · have w := h (tailRow r) (Finset.mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨hr,hz⟩)))
      simpa [hz, accepts, tailRow, leftSide] using w
    · have w := high _ (mem_image_of_mem _ (show r ∈ uppers S from mem_filter.mpr ⟨hr,hp⟩))
      have w' := (le_div_iff₀ hp).mp w
      linarith only [w', mul_comm t (r.coeff 0)]
  · rintro ⟨t, h⟩ r hr
    rcases mem_union.mp hr with hz | hp
    · obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
      obtain ⟨hs, hzero⟩ := mem_filter.mp hs
      simpa [hzero, leftSide, tailRow, accepts] using (splitRow s t x).mp (h s hs)
    · obtain ⟨⟨l,u⟩, hlu, rfl⟩ := mem_image.mp hp
      obtain ⟨hl, hu⟩ := mem_product.mp hlu
      obtain ⟨hl, hn⟩ := mem_filter.mp hl
      obtain ⟨hu, hp⟩ := mem_filter.mp hu
      apply (pairedBound l u x).mpr
      apply le_trans (b := t)
      · apply (div_le_iff_of_neg hn).mpr
        linarith only [(splitRow l t x).mp (h l hl), mul_comm t (l.coeff 0)]
      · apply (le_div_iff₀ hp).mpr
        linarith only [(splitRow u t x).mp (h u hu), mul_comm t (u.coeff 0)]

private lemma rationalTest (n) (S : Finset (Row n)) :
    hasRational n S = true ↔ ∃ x, feasible S x := by
  induction n with
  | zero =>
    simp only [hasRational, decide_eq_true_eq]
    exact ⟨fun h => ⟨_, h⟩, fun ⟨x, h⟩ => Subsingleton.elim x (fun _ => 0) ▸ h⟩
  | succ n ih =>
    rw [hasRational, ih]
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨t,ht⟩ := (projectFeasible S x).mp h
      exact ⟨_,ht⟩
    · rintro ⟨y,hy⟩
      exact ⟨Fin.tail y, (projectFeasible S _).mpr ⟨y 0, by simpa using hy⟩⟩

private lemma outsideTest {n} (i : Fin n) (R : ℕ) (s : ℚ) (p : Fin n → ℚ) :
    accepts (outside i R s) p ↔ s * p i ≤ -((R : ℚ) + 1) := by
  unfold accepts outside
  dsimp
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

private lemma noPoint {n} (T : Finset (Row n)) :
    hasRational n T = false ↔ ¬ ∃ x, feasible T x := by
  rw [← rationalTest]
  cases hasRational n T <;> simp

private lemma fitsBound {n} (S : Finset (Row n)) (R : ℕ) :
    fits S R = true ↔ ∀ p, feasible S p → ∀ i, -((R : ℚ)+1) < p i ∧ p i < (R : ℚ)+1 := by
  simp only [fits, decide_eq_true_eq, noPoint]
  constructor
  · intro h p hp i
    have reject (s : ℚ) (hs : ¬ ∃ q, feasible (insert (outside i R s) S) q) :
        ¬ s * p i ≤ -((R : ℚ)+1) := by
      intro ho
      apply hs
      refine ⟨p, fun r hr => ?_⟩
      rcases Finset.mem_insert.mp hr with rfl | hin
      · exact (outsideTest i R s p).mpr ho
      · exact hp _ hin
    have low := reject 1 (h i).1
    have high := reject (-1) (h i).2
    constructor <;> linarith
  · intro h i
    have reject (s : ℚ) (hs : s = 1 ∨ s = -1) : ¬ ∃ p, feasible (insert (outside i R s) S) p := by
      rintro ⟨p, hp⟩
      have hb := h p (fun r hr => hp r (mem_insert_of_mem hr)) i
      have ho := (outsideTest i R s p).mp (hp _ (mem_insert_self _ _))
      rcases hs with rfl | rfl <;> linarith
    exact ⟨reject 1 (Or.inl rfl), reject (-1) (Or.inr rfl)⟩

private lemma boundedBox {n} (S : Finset (Row n)) (R : ℕ) (hf : fits S R = true)
    (p : Fin n → ℤ) (hp : isSite S p) : p ∈ box R := by
  apply Fintype.mem_piFinset.mpr
  intro i
  obtain ⟨hl,hu⟩ := (fitsBound S R).mp hf (fun j => (p j : ℚ)) hp i
  have low : -((R : ℤ)+1) < p i := by exact_mod_cast hl
  have high : p i < (R : ℤ)+1 := by exact_mod_cast hu
  apply mem_image.mpr
  refine ⟨((p i) + R).toNat, mem_range.mpr (by omega), by omega⟩

private def graphEquiv {n} (S : Finset (Row n)) (R : ℕ) (hf : fits S R = true) :
    (smallGraph S R) ≃g (graph S) where
  toFun := includeSmall S R
  invFun p := ⟨p.val, boundedBox S R hf p.val p.property, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem OMA.solution : type_of% @OMA.S_mo_259513.main := by
  intro n S h
  constructor
  · obtain ⟨R,hR⟩ := h
    have hf : fits S R = true := (fitsBound S R).mpr (by
      intro p hp i
      obtain ⟨hl,hu⟩ := hR p hp i
      constructor <;> linarith)
    exact ⟨R, decide (smallGraph S R).Preconnected, by simp [trial, hf]⟩
  · intro R b hR
    by_cases hf : fits S R = true
    · simp [trial, hf] at hR
      subst b
      rw [decide_eq_true_eq]
      exact (graphEquiv S R hf).preconnected_iff
    · simp [trial, hf] at hR
