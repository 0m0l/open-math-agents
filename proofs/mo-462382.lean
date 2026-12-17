import OMAStatements.S_mo_462382
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210w6_462382

open OMA.S_mo_462382

theorem finSum_eq : ∀ {n : Nat} (f : Fin n → Rat), finSum f = ∑ i, f i
  | 0, _ => rfl
  | n + 1, f => by
    show finSum (fun i => f i.castSucc) + f (Fin.last n) = _
    rw [finSum_eq, Fin.sum_univ_castSucc]

theorem dot_eq {n : Nat} (m v : Fin n → Rat) : dot m v = ∑ i, m i * v i := finSum_eq _

theorem borelDot_eq {n N : Nat} (m u : Fin n → Fin (N + 1) → Rat) :
    borelDot m u = ∑ i, ∑ k, m i k * u i k := by
  unfold borelDot; rw [finSum_eq]; simp only [finSum_eq]

theorem finMin_le : ∀ {N : Nat} (f : Fin (N + 1) → Rat) (k : Fin (N + 1)), finMin f ≤ f k
  | 0, f, k => by
    show f 0 ≤ f k
    rw [show k = 0 from Fin.ext (by have := k.isLt; omega)]
  | N + 1, f, k => by
    show min (finMin (fun k => f k.castSucc)) (f (Fin.last _)) ≤ f k
    induction k using Fin.lastCases with
    | last => exact min_le_right _ _
    | cast j => exact (min_le_left _ _).trans (finMin_le (fun k => f k.castSucc) j)

theorem le_finMin : ∀ {N : Nat} (f : Fin (N + 1) → Rat) (c : Rat), (∀ k, c ≤ f k) → c ≤ finMin f
  | 0, f, c, h => h 0
  | N + 1, f, c, h => by
    show c ≤ min (finMin (fun k => f k.castSucc)) (f (Fin.last _))
    exact le_min (le_finMin _ c (fun k => h _)) (h _)

theorem finMin_const {N : Nat} (c : Rat) : finMin (fun _ : Fin (N + 1) => c) = c :=
  le_antisymm (finMin_le _ 0) (le_finMin _ c (fun _ => le_refl _))

theorem borelDot_slope {n N : Nat} {F : CompleteFan n} (ψ : PLFunction F) (σ : F.ConeIdx)
    (J : Fin n → Fin (N + 1)) (u : Fin n → Fin (N + 1) → Rat) :
    borelDot (fun i k => (borelSlope N ψ σ J i k : Rat)) u =
      ∑ i, (ψ.slope σ i : Rat) * (-u i (J i)) := by
  rw [borelDot_eq]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [borelSlope]
  rw [Finset.sum_eq_single (J i)]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem val_zero {n : Nat} {F : CompleteFan n} (ψ : PLFunction F) (σ : F.ConeIdx) :
    ψ.val (fun _ => 0) = 0 := by
  rw [ψ.linear_on_cone σ _ (F.zero_mem σ), dot_eq]; simp

/-- Strict convexity of ψ is necessary for strict convexity of the Borel extension. -/
theorem nec_convex {n N : Nat} {F : CompleteFan n} (ψ : PLFunction F)
    (h : IsBorelStrictlyConvex N ψ) : IsStrictlyConvex ψ := by
  intro σ v
  obtain ⟨h1, h2⟩ := h σ (fun _ => 0) (fun i _ => -v i)
  have hproj : borelFiberProj (fun i (_ : Fin (N + 1)) => -v i) = v := by
    funext i; simp [borelFiberProj, finMin_const]
  have hdot : borelDot (fun i k => (borelSlope N ψ σ (fun _ => 0) i k : Rat))
      (fun i _ => -v i) = dot (fun i => (ψ.slope σ i : Rat)) v := by
    rw [borelDot_slope, dot_eq]; simp
  unfold borelVal at h1 h2
  rw [hproj, hdot] at h1 h2
  refine ⟨h1, h2.trans ?_⟩
  unfold borelInCone
  rw [hproj]
  constructor
  · exact fun h => h.1
  · intro h; exact ⟨h, fun i => by simp [finMin_const]⟩

theorem nec_pos {n N : Nat} {F : CompleteFan n} (ψ : PLFunction F) (hN : 1 ≤ N)
    (h : IsBorelStrictlyConvex N ψ) : AllSlopesPositive ψ := by
  intro σ i
  let u : Fin n → Fin (N + 1) → Rat := fun j k => if j = i ∧ k = 0 then 1 else 0
  have hmin : ∀ j, finMin (u j) = 0 := by
    intro j
    apply le_antisymm
    · have := finMin_le (u j) ⟨1, by omega⟩
      refine this.trans (le_of_eq ?_)
      simp only [u]
      rw [if_neg]
      rintro ⟨_, h2⟩
      exact absurd (congrArg Fin.val h2) (by simp)
    · apply le_finMin
      intro k; simp only [u]; split_ifs <;> norm_num
  have hproj : borelFiberProj u = fun _ => 0 := by
    funext j; simp [borelFiberProj, hmin]
  obtain ⟨h1, h2⟩ := h σ (fun _ => 0) u
  have hdot : borelDot (fun i k => (borelSlope N ψ σ (fun _ => 0) i k : Rat)) u =
      -(ψ.slope σ i : Rat) := by
    rw [borelDot_slope, Finset.sum_eq_single i]
    · simp [u]
    · intro j _ hj; simp [u, hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold borelVal at h1 h2
  rw [hproj, val_zero ψ σ, hdot] at h1 h2
  have hne : (0 : Rat) ≠ -(ψ.slope σ i : Rat) := by
    intro he
    have := (h2.1 he).2 i
    rw [hmin] at this
    simp [u] at this
  have : (0 : Rat) < (ψ.slope σ i : Rat) := by
    rcases lt_or_eq_of_le h1 with h | h
    · linarith
    · exact absurd h.symm hne
  exact_mod_cast this

theorem suff {n N : Nat} {F : CompleteFan n} (ψ : PLFunction F)
    (hc : IsStrictlyConvex ψ) (hp : AllSlopesPositive ψ) : IsBorelStrictlyConvex N ψ := by
  intro σ J u
  set v := borelFiberProj u with hv
  have hle : ∀ i, -u i (J i) ≤ v i := by
    intro i; simp only [hv, borelFiberProj]; linarith [finMin_le (u i) (J i)]
  have hterm : ∀ i, (ψ.slope σ i : Rat) * (-u i (J i)) ≤ (ψ.slope σ i : Rat) * v i := by
    intro i
    exact mul_le_mul_of_nonneg_left (hle i) (by exact_mod_cast (hp σ i).le)
  have hsum : ∑ i, (ψ.slope σ i : Rat) * (-u i (J i)) ≤ ∑ i, (ψ.slope σ i : Rat) * v i :=
    Finset.sum_le_sum (fun i _ => hterm i)
  obtain ⟨c1, c2⟩ := hc σ v
  rw [dot_eq] at c1 c2
  unfold borelVal
  rw [borelDot_slope, ← hv]
  refine ⟨hsum.trans c1, ?_⟩
  unfold borelInCone
  rw [← hv]
  constructor
  · intro heq
    have e1 : ∑ i, (ψ.slope σ i : Rat) * (-u i (J i)) = ∑ i, (ψ.slope σ i : Rat) * v i := by
      linarith
    have e2 : ψ.val v = ∑ i, (ψ.slope σ i : Rat) * v i := by linarith
    refine ⟨c2.1 e2, ?_⟩
    intro i
    have := (Finset.sum_eq_sum_iff_of_le (fun i _ => hterm i)).1 e1 i (Finset.mem_univ _)
    have hpos : (0 : Rat) < ψ.slope σ i := by exact_mod_cast hp σ i
    have := mul_left_cancel₀ hpos.ne' this
    simp only [hv, borelFiberProj] at this
    linarith
  · rintro ⟨hin, hJ⟩
    have e2 := c2.2 hin
    have e1 : ∑ i, (ψ.slope σ i : Rat) * (-u i (J i)) = ∑ i, (ψ.slope σ i : Rat) * v i := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [hv, borelFiberProj, hJ i]
    rw [e1, e2]

theorem part1 (n N : Nat) (F : CompleteFan n) (ψ : PLFunction F) (hN : 1 ≤ N) :
    IsBorelStrictlyConvex N ψ ↔ IsStrictlyConvex ψ ∧ AllSlopesPositive ψ :=
  ⟨fun h => ⟨nec_convex ψ h, nec_pos ψ hN h⟩, fun h => suff ψ h.1 h.2⟩

theorem part2 (n : Nat) (F : CompleteFan n) (ψ : PLFunction F) :
    IsBorelStrictlyConvex 0 ψ ↔ IsStrictlyConvex ψ := by
  refine ⟨nec_convex ψ, ?_⟩
  intro hc σ J u
  have hJ : ∀ i, J i = 0 := fun i => Fin.ext (by have := (J i).isLt; omega)
  have hmin : ∀ i, finMin (u i) = u i 0 := fun i => rfl
  have hproj : borelFiberProj u = fun i => -u i 0 := by
    funext i; simp [borelFiberProj, hmin]
  obtain ⟨c1, c2⟩ := hc σ (fun i => -u i 0)
  have hdot : borelDot (fun i k => (borelSlope 0 ψ σ J i k : Rat)) u =
      dot (fun i => (ψ.slope σ i : Rat)) (fun i => -u i 0) := by
    rw [borelDot_slope, dot_eq]; simp [hJ]
  unfold borelVal
  rw [hproj, hdot]
  refine ⟨c1, c2.trans ?_⟩
  unfold borelInCone
  rw [hproj]
  constructor
  · intro h; exact ⟨h, fun i => by rw [hJ i, hmin]⟩
  · exact fun h => h.1

theorem shift_convex {n : Nat} {F : CompleteFan n} (ψ : PLFunction F) (c : Fin n → Int)
    (hc : IsStrictlyConvex ψ) : IsStrictlyConvex (shiftPL ψ c) := by
  intro σ v
  obtain ⟨c1, c2⟩ := hc σ v
  have hd : dot (fun i => ((shiftPL ψ c).slope σ i : Rat)) v =
      dot (fun i => (ψ.slope σ i : Rat)) v + dot (fun i => (c i : Rat)) v := by
    simp only [dot_eq, shiftPL, Int.cast_add, add_mul, Finset.sum_add_distrib]
  have hv : (shiftPL ψ c).val v = ψ.val v + dot (fun i => (c i : Rat)) v := rfl
  rw [hd, hv]
  refine ⟨by linarith, ?_⟩
  rw [← c2]
  constructor
  · intro h; linarith
  · intro h; rw [h]

theorem part4 (n m N : Nat) (F : CompleteFan n) (e : Fin m → F.ConeIdx) (ψ : PLFunction F)
    (he : ∀ σ : F.ConeIdx, ∃ k : Fin m, e k = σ) (hc : IsStrictlyConvex ψ) :
    ∃ c : Fin n → Int, IsBorelStrictlyConvex N (shiftPL ψ c) := by
  refine ⟨fun i => 1 + ∑ k, |ψ.slope (e k) i|, ?_⟩
  have hconv := shift_convex ψ (fun i => 1 + ∑ k, |ψ.slope (e k) i|) hc
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; exact (part2 n F _).2 hconv
  · refine (part1 n N F _ hpos).2 ⟨hconv, ?_⟩
    intro σ i
    obtain ⟨k, rfl⟩ := he σ
    show 0 < ψ.slope (e k) i + (1 + ∑ k, |ψ.slope (e k) i|)
    have h1 : |ψ.slope (e k) i| ≤ ∑ k, |ψ.slope (e k) i| :=
      Finset.single_le_sum (f := fun k => |ψ.slope (e k) i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k)
    have h2 := neg_abs_le (ψ.slope (e k) i)
    linarith

theorem part5 (n : Nat) (F : CompleteFan n) (ψ : PLFunction F)
    (hint : HasInteriorPoints F) (hc : IsStrictlyConvex ψ) :
    AllSlopesPositive ψ ↔ StrictCoordIncreasing ψ.val := by
  constructor
  · intro hp v w hvw ⟨j, hj⟩
    obtain ⟨σ, hσ⟩ := F.complete v
    have ev := (hc σ v).2.2 hσ
    have ew := (hc σ w).1
    rw [ev]
    rw [dot_eq] at ew ⊢
    have : ∑ i, (ψ.slope σ i : Rat) * v i < ∑ i, (ψ.slope σ i : Rat) * w i := by
      apply Finset.sum_lt_sum
      · intro i _
        exact mul_le_mul_of_nonneg_left (hvw i) (by exact_mod_cast (hp σ i).le)
      · exact ⟨j, Finset.mem_univ _,
          mul_lt_mul_of_pos_left hj (by exact_mod_cast hp σ j)⟩
    linarith
  · intro hinc σ i
    obtain ⟨v, hv, hε⟩ := hint σ
    obtain ⟨ε, hεpos, hv'⟩ := hε i
    set v' : Fin n → Rat := fun j => if j = i then v j + ε else v j with hv'def
    have hlt := hinc v v' (by
      intro j; simp only [hv'def]; split_ifs <;> linarith) ⟨i, by simp [hv'def, hεpos]⟩
    rw [ψ.linear_on_cone σ v hv, ψ.linear_on_cone σ v' hv', dot_eq, dot_eq] at hlt
    have hsplit : ∑ j, (ψ.slope σ j : Rat) * v' j =
        ∑ j, (ψ.slope σ j : Rat) * v j + (ψ.slope σ i : Rat) * ε := by
      have : ∀ j, (ψ.slope σ j : Rat) * v' j =
          (ψ.slope σ j : Rat) * v j + (if j = i then (ψ.slope σ j : Rat) * ε else 0) := by
        intro j; simp only [hv'def]; split_ifs <;> ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hsplit] at hlt
    have : (0 : Rat) < (ψ.slope σ i : Rat) * ε := by linarith
    have : (0 : Rat) < (ψ.slope σ i : Rat) := pos_of_mul_pos_left this hεpos.le
    exact_mod_cast this

/-- The fan of `ℙ¹` in `ℚ¹`. -/
def p1Fan : CompleteFan 1 where
  ConeIdx := Bool
  inCone b v := if b then 0 ≤ v 0 else v 0 ≤ 0
  zero_mem b := by cases b <;> simp
  cone_smul b c hc v hv := by
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hv ⊢
    · exact mul_nonpos_of_nonneg_of_nonpos hc hv
    · exact mul_nonneg hc hv
  cone_add b u v hu hv := by
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hu hv ⊢ <;> linarith
  complete v := by
    rcases le_total 0 (v 0) with h | h
    · exact ⟨true, by simp [h]⟩
    · exact ⟨false, by simp [h]⟩

theorem dot1 (m v : Fin 1 → Rat) : dot m v = m 0 * v 0 := by
  rw [dot_eq, Fin.sum_univ_one]

/-- The function `|v|` on the fan of `ℙ¹`. -/
def absPL : PLFunction p1Fan where
  val v := |v 0|
  slope := fun (b : Bool) _ => if b then 1 else -1
  linear_on_cone b v hv := by
    rw [dot1]
    cases b
    · change v 0 ≤ 0 at hv
      simp [abs_of_nonpos hv]
    · change 0 ≤ v 0 at hv
      simp [abs_of_nonneg hv]

theorem part6 : ∃ (F : CompleteFan 1) (ψ : PLFunction F),
    IsStrictlyConvex ψ ∧ ¬ IsBorelStrictlyConvex 1 ψ := by
  refine ⟨p1Fan, absPL, ?_, ?_⟩
  · intro b v
    rw [dot1]
    cases b
    · change ((-1 : Int) : Rat) * v 0 ≤ |v 0| ∧ (|v 0| = ((-1 : Int) : Rat) * v 0 ↔ v 0 ≤ 0)
      simp only [Int.cast_neg, Int.cast_one]
      refine ⟨by linarith [neg_abs_le (v 0)], ?_⟩
      rw [neg_one_mul, abs_eq_neg_self]
    · change ((1 : Int) : Rat) * v 0 ≤ |v 0| ∧ (|v 0| = ((1 : Int) : Rat) * v 0 ↔ 0 ≤ v 0)
      simp only [Int.cast_one, one_mul]
      exact ⟨le_abs_self _, abs_eq_self⟩
  · intro h
    have := nec_pos absPL (le_refl 1) h false 0
    simp [absPL] at this

end OMA.X210w6_462382

open OMA.X210w6_462382 in
theorem OMA.solution : type_of% @OMA.S_mo_462382.main := by
  refine ⟨part1, part2, ?_, part4, part5, part6⟩
  intro n N N' F ψ hN hN'
  rw [part1 n N F ψ hN, part1 n N' F ψ hN']
