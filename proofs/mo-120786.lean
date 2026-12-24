import OMAStatements.S_mo_120786

open OMA.S_mo_120786 HahnSeries

namespace TropicalProof

private lemma bound {a b c d : Series} (ha : a ≠ 0)
    (h : a + b + c + d = 0) :
    b.order ≤ a.order ∨ c.order ≤ a.order ∨ d.order ≤ a.order := by
  by_contra! hn
  have vanish (x : Series) (hx : a.order < x.order) : x.coeff a.order = 0 := by
    by_contra hne
    exact hx.not_ge (order_le_of_coeff_ne_zero hne)
  have he := congrArg (fun z : Series => z.coeff a.order) h
  simp only [coeff_add, vanish b hn.1, vanish c hn.2.1, vanish d hn.2.2,
    add_zero, coeff_zero] at he
  exact ha (coeff_order_eq_zero.mp he)

private lemma forward {t : ℝ} (ht : 0 ≤ t) :
    tropicalization (single t 2) ⊆ localSmoothing t := by
  rintro _ ⟨x, y, hx, hy, h, rfl⟩
  have hc : single t (2 : ℂ) ≠ 0 := single_ne_zero (by norm_num)
  have h₁ := bound hc h
  have h₂ := bound hx (b := single t 2) (c := y) (d := x*y) (by rw [add_comm x]; exact h)
  have h₃ := bound hy (b := single t 2) (c := x) (d := x*y) (by convert h using 1; ring)
  have h₄ := bound (mul_ne_zero hx hy) (b := single t 2) (c := x) (d := y)
    (by convert h using 1; ring)
  simp only [order_mul hx hy, order_single (by norm_num : (2 : ℂ) ≠ 0)] at h₁ h₂ h₃ h₄
  simp only [localSmoothing, Set.mem_ofPred_eq]
  grind

private lemma sumOrder {x y : Series} {r : ℝ}
    (h : (x+y).coeff r ≠ 0) (hx : r ≤ x.order) (hy : r ≤ y.order) :
    x+y ≠ 0 ∧ (x+y).order = r := by
  have hn := ne_zero_of_coeff_ne_zero h
  exact ⟨hn, le_antisymm (order_le_of_coeff_ne_zero h)
    ((le_min hx hy).trans (min_order_le_order_add hn))⟩

private lemma liftPoint {t r s : ℝ} (hs : s = min t r - min 0 r) :
    (r,s) ∈ tropicalization (single t 2) := by
  let x : Series := single r 1
  let c : Series := single t 2
  have hx : x ≠ 0 := single_ne_zero one_ne_zero
  have ox : x.order = r := order_single one_ne_zero
  have oc : c.order = t := order_single (by norm_num : (2 : ℂ) ≠ 0)
  have hn : (c+x).coeff (min t r) ≠ 0 := by
    rw [coeff_add]
    unfold c x
    rcases le_total t r with h | h
    · rw [min_eq_left h, coeff_single_same, coeff_single]
      split <;> norm_num
    · rw [min_eq_right h, coeff_single_same, coeff_single]
      split <;> norm_num
  have hd : ((1 : Series)+x).coeff (min 0 r) ≠ 0 := by
    rw [coeff_add, coeff_one]
    unfold x
    rcases le_total 0 r with h | h
    · rw [min_eq_left h, coeff_single]
      simp only [if_true]
      split <;> norm_num
    · rw [min_eq_right h, coeff_single_same]
      split <;> norm_num
  obtain ⟨hn', onum⟩ := sumOrder hn (by rw [oc]; exact min_le_left _ _)
    (by rw [ox]; exact min_le_right _ _)
  obtain ⟨hd', oden⟩ := sumOrder hd (by rw [order_one]; exact min_le_left _ _)
    (by rw [ox]; exact min_le_right _ _)
  let y := -(c+x) / (1+x)
  have hy : y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hn') hd'
  have he : y * (1+x) = -(c+x) := div_mul_cancel₀ _ hd'
  refine ⟨x, y, hx, hy, ?_, ?_⟩
  · change c + x + y + x*y = 0
    linear_combination he
  · have ho := congrArg (fun z : Series => z.order) he
    simp only [order_mul hy hd', oden, order_neg, onum] at ho
    exact Prod.ext ox (show y.order = s by rw [hs]; linarith)

private lemma swapPoint {t r s : ℝ} (hs : s = min t r - min 0 r) :
    (s,r) ∈ tropicalization (single t 2) := by
  obtain ⟨x,y,hx,hy,h,he⟩ := liftPoint hs
  refine ⟨y,x,hy,hx,?_,congrArg Prod.swap he⟩
  convert h using 1
  ring

private lemma family (t : ℝ) (ht : 0 ≤ t) :
    tropicalization (single t 2) = localSmoothing t := by
  refine Set.Subset.antisymm (forward ht) ?_
  rintro ⟨r,s⟩ h
  simp only [localSmoothing, Set.mem_ofPred_eq] at h
  rcases h with h | h | h | h | h
  · apply liftPoint
    grind
  · apply swapPoint
    grind
  · apply liftPoint
    grind
  · apply liftPoint
    grind
  · apply swapPoint
    grind

end TropicalProof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_120786.main) := by
  intro H
  have h := H (fun _ => 2) (by intros; norm_num) (by
    intro s _
    unfold complexCoeff
    fun_prop) TropicalProof.family
  obtain ⟨x,y,_,_,he,hy,hx⟩ := h
  have hx' : x = -1 := by linear_combination hx
  have hy' : y = -1 := by linear_combination hy
  norm_num [hx', hy'] at he
