import OMAReductions.R_arxiv_2003_09162_R3
import Mathlib

-- Step arxiv-2003.09162.R3.H2: Cast to the complex numbers, write each edge weight as psi(x)+psi(-x) for the standard additive character of ZMod 3, expand the product over orientations and apply character orthogonality.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_arxiv_2003_09162_R3.H2 := by
  show ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (tail head : E → V), (∑ c : V → ZMod 3, ∏ e, if c (tail e) = c (head e) then (2 : ℤ) else -1) = 3 ^ Fintype.card V * ((Finset.univ.filter (fun o : E → Bool => ∀ c : V → ZMod 3, (∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e))) = 0)).card : ℤ)
  intro V E _ _ _ _ tail head
  have hinj : ∀ y : ZMod 3, (ZMod.stdAddChar y : ℂ) = 1 → y = 0 := by
    intro y hy
    apply ZMod.injective_stdAddChar (N := 3)
    rw [hy, AddChar.map_zero_eq_one]
  have hne : (ZMod.stdAddChar (N := 3)) ≠ 0 := by
    intro h
    have h1 : (ZMod.stdAddChar (1 : ZMod 3) : ℂ) = 1 := AddChar.eq_zero_iff.1 h 1
    exact absurd (hinj 1 h1) (by decide)
  have hsum3 : ∑ y : ZMod 3, (ZMod.stdAddChar y : ℂ) = 0 := AddChar.sum_eq_zero_iff_ne_zero.2 hne
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have h012 : (ZMod.stdAddChar (1 : ZMod 3) : ℂ) + ZMod.stdAddChar (2 : ZMod 3) = -1 := by
    rw [huniv, Finset.sum_insert (show (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) by decide), Finset.sum_insert (show (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) by decide), Finset.sum_singleton, AddChar.map_zero_eq_one] at hsum3
    linear_combination hsum3
  have key : ∀ y : ZMod 3, (ZMod.stdAddChar y : ℂ) + ZMod.stdAddChar (-y) = if y = 0 then 2 else -1 := by
    intro y
    have hcases : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
    rcases hcases y with h | h | h
    · subst h
      rw [neg_zero, AddChar.map_zero_eq_one, if_pos rfl]
      norm_num
    · subst h
      have e : (-1 : ZMod 3) = 2 := by decide
      rw [e, if_neg (show ¬ (1 : ZMod 3) = 0 by decide)]
      exact h012
    · subst h
      have e : (-2 : ZMod 3) = 1 := by decide
      rw [e, if_neg (show ¬ (2 : ZMod 3) = 0 by decide), add_comm]
      exact h012
  have hprod : ∀ (s : Finset E) (g : E → ZMod 3), (ZMod.stdAddChar (∑ e ∈ s, g e) : ℂ) = ∏ e ∈ s, (ZMod.stdAddChar (g e) : ℂ) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
  have hA : ∀ c : V → ZMod 3, ((∏ e, (if c (tail e) = c (head e) then (2 : ℤ) else -1) : ℤ) : ℂ) = ∑ o : E → Bool, (ZMod.stdAddChar ((∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e)))) : ℂ) := by
    intro c
    have h1 : ∀ e : E, (((if c (tail e) = c (head e) then (2 : ℤ) else -1) : ℤ) : ℂ) = ∑ b : Bool, (ZMod.stdAddChar ((if b then (1 : ZMod 3) else -1) * (c (tail e) - c (head e))) : ℂ) := by
      intro e
      have hk := key (c (tail e) - c (head e))
      have hb : ∑ b : Bool, (ZMod.stdAddChar ((if b then (1 : ZMod 3) else -1) * (c (tail e) - c (head e))) : ℂ) = (ZMod.stdAddChar (c (tail e) - c (head e)) : ℂ) + ZMod.stdAddChar (-(c (tail e) - c (head e))) := by
        rw [Fintype.sum_bool, if_pos rfl, if_neg Bool.false_ne_true, one_mul, neg_one_mul]
      rw [hb, hk]
      by_cases hc : c (tail e) = c (head e)
      · rw [if_pos hc, if_pos (sub_eq_zero.2 hc)]
        norm_num
      · rw [if_neg hc, if_neg (fun h => hc (sub_eq_zero.1 h))]
        norm_num
    calc ((∏ e, (if c (tail e) = c (head e) then (2 : ℤ) else -1) : ℤ) : ℂ)
        = ∏ e, (((if c (tail e) = c (head e) then (2 : ℤ) else -1) : ℤ) : ℂ) := Int.cast_prod _ _
      _ = ∏ e, ∑ b : Bool, (ZMod.stdAddChar ((if b then (1 : ZMod 3) else -1) * (c (tail e) - c (head e))) : ℂ) := Finset.prod_congr rfl (fun e _ => h1 e)
      _ = ∑ o : E → Bool, ∏ e, (ZMod.stdAddChar ((if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e))) : ℂ) := by
          rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      _ = ∑ o : E → Bool, (ZMod.stdAddChar ((∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e)))) : ℂ) := Finset.sum_congr rfl (fun o _ => (hprod Finset.univ _).symm)
  have hB : ∀ o : E → Bool, ∑ c : V → ZMod 3, (ZMod.stdAddChar ((∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e)))) : ℂ) = if (∀ c : V → ZMod 3, (∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e))) = 0) then (3 : ℂ) ^ Fintype.card V else 0 := by
    intro o
    by_cases hall : (∀ c : V → ZMod 3, (∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e))) = 0)
    · rw [if_pos hall]
      calc ∑ c : V → ZMod 3, (ZMod.stdAddChar ((∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e)))) : ℂ)
          = ∑ _c : V → ZMod 3, (1 : ℂ) := Finset.sum_congr rfl (fun c _ => by rw [hall c, AddChar.map_zero_eq_one])
        _ = (3 : ℂ) ^ Fintype.card V := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, mul_one]
            simp
    · rw [if_neg hall]
      obtain ⟨c0, hc0⟩ := not_forall.1 hall
      obtain ⟨χ, hχ⟩ : ∃ χ : AddChar (V → ZMod 3) ℂ, ∀ c : V → ZMod 3, χ c = (ZMod.stdAddChar ((∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e)))) : ℂ) := by
        refine ⟨⟨fun c => (ZMod.stdAddChar ((∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e)))) : ℂ), ?_, ?_⟩, fun c => rfl⟩
        · simp
        · intro c d
          show (ZMod.stdAddChar ((∑ e, (if o e then (1 : ZMod 3) else -1) * ((c + d) (tail e) - (c + d) (head e)))) : ℂ) = (ZMod.stdAddChar ((∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e)))) : ℂ) * (ZMod.stdAddChar ((∑ e, (if o e then (1 : ZMod 3) else -1) * (d (tail e) - d (head e)))) : ℂ)
          rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
          refine congrArg _ (Finset.sum_congr rfl (fun e _ => ?_))
          simp only [Pi.add_apply]
          ring
      have hχne : χ ≠ 0 := by
        intro h
        have h1 := AddChar.eq_zero_iff.1 h c0
        rw [hχ] at h1
        exact hc0 (hinj _ h1)
      calc ∑ c : V → ZMod 3, (ZMod.stdAddChar ((∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e)))) : ℂ)
          = ∑ c : V → ZMod 3, χ c := Finset.sum_congr rfl (fun c _ => (hχ c).symm)
        _ = 0 := AddChar.sum_eq_zero_iff_ne_zero.2 hχne
  have hC : ((∑ c : V → ZMod 3, ∏ e, (if c (tail e) = c (head e) then (2 : ℤ) else -1) : ℤ) : ℂ) = ((3 ^ Fintype.card V * ((Finset.univ.filter (fun o : E → Bool => (∀ c : V → ZMod 3, (∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e))) = 0))).card : ℤ) : ℤ) : ℂ) := by
    calc ((∑ c : V → ZMod 3, ∏ e, (if c (tail e) = c (head e) then (2 : ℤ) else -1) : ℤ) : ℂ)
        = ∑ c : V → ZMod 3, ((∏ e, (if c (tail e) = c (head e) then (2 : ℤ) else -1) : ℤ) : ℂ) := Int.cast_sum _ _
      _ = ∑ c : V → ZMod 3, ∑ o : E → Bool, (ZMod.stdAddChar ((∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e)))) : ℂ) := Finset.sum_congr rfl (fun c _ => hA c)
      _ = ∑ o : E → Bool, ∑ c : V → ZMod 3, (ZMod.stdAddChar ((∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e)))) : ℂ) := Finset.sum_comm
      _ = ∑ o : E → Bool, (if (∀ c : V → ZMod 3, (∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e))) = 0) then (3 : ℂ) ^ Fintype.card V else 0) := Finset.sum_congr rfl (fun o _ => hB o)
      _ = ((3 ^ Fintype.card V * ((Finset.univ.filter (fun o : E → Bool => (∀ c : V → ZMod 3, (∑ e, (if o e then (1 : ZMod 3) else -1) * (c (tail e) - c (head e))) = 0))).card : ℤ) : ℤ) : ℂ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          push_cast
          ring
  exact_mod_cast hC
