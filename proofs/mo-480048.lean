import OMAStatements.S_mo_480048
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

namespace OMA.S_mo_480048
theorem t1 : IsZero Obj.singleton := by
  constructor
  · intro Y
    refine ⟨⟨⟨⟨fun _ => 0, rfl⟩⟩, fun f => ?_⟩⟩
    apply Subtype.ext; funext t
    have : t = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst this; exact f.property
  · intro Y
    refine ⟨⟨⟨⟨fun _ => 0, rfl⟩⟩, fun f => ?_⟩⟩
    apply Subtype.ext; funext t; exact Subsingleton.elim (α := Fin 1) _ _

theorem t_id_ne : (𝟙 Obj.pair : Obj.pair ⟶ Obj.pair) ≠ 0 := by
  intro h
  have := congrArg (fun g : Obj.pair ⟶ Obj.pair => g.val 1) h
  exact absurd this (by decide)

theorem t_hom (Y : Obj) (f : Y ⟶ Obj.pair) : f = 0 ∨ (Y = Obj.pair ∧ HEq f (𝟙 Obj.pair)) := by
  cases Y with
  | singleton => left; exact t1.eq_of_src _ _
  | pair =>
    have h0 : f.val 0 = 0 := f.property
    rcases (show ∀ a : Fin 2, a = 0 ∨ a = 1 by decide) (f.val 1) with h | h
    · left; apply Subtype.ext; funext t
      rcases (show ∀ a : Fin 2, a = 0 ∨ a = 1 by decide) t with rfl | rfl
      · exact h0
      · exact h
    · right; refine ⟨rfl, heq_of_eq ?_⟩
      apply Subtype.ext; funext t
      rcases (show ∀ a : Fin 2, a = 0 ∨ a = 1 by decide) t with rfl | rfl
      · exact h0
      · exact h

theorem t2 : ∀ X : Obj, Simple X ↔ X = Obj.pair := by
  intro X
  cases X with
  | singleton =>
    simp only [reduceCtorEq, iff_false]
    intro hs
    have := (hs.mono_isIso_iff_nonzero (𝟙 Obj.singleton)).mp inferInstance
    exact this (t1.eq_of_src _ _)
  | pair =>
    simp only [iff_true]
    constructor
    intro Y f _
    constructor
    · intro hi h0
      apply t_id_ne
      have : (𝟙 Obj.pair : Obj.pair ⟶ Obj.pair) = inv f ≫ f := by simp
      rw [this]; subst h0; simp
    · intro hne
      rcases t_hom Y f with h | ⟨rfl, h⟩
      · exact absurd h hne
      · rw [eq_of_heq h]; infer_instance

theorem t3 : Fintype.card ((Obj.pair : Obj) ⟶ Obj.pair) = 2 := by decide

theorem t4 : (𝟭 Obj).IsLocalization awayFromPair := by
  apply Functor.IsLocalization.for_id
  intro X Y f hf
  obtain ⟨hX, hY⟩ := hf
  cases X with
  | pair => exact absurd rfl hX
  | singleton =>
  cases Y with
  | pair => exact absurd rfl hY
  | singleton =>
    have : f = 𝟙 _ := t1.eq_of_src _ _
    rw [this]; exact MorphismProperty.isomorphisms.infer_property _

theorem t_chain (D : Type) [Category D] [Fintype D] [∀ X Y : D, Fintype (X ⟶ Y)] (m : ℕ) :
    chainCount D m ≤ (Fintype.card D * (∑ p : D × D, Fintype.card (p.1 ⟶ p.2)) +
      Fintype.card D + 1) ^ (m + 1) := by
  set n := Fintype.card D
  set T := ∑ p : D × D, Fintype.card (p.1 ⟶ p.2)
  have hle : ∀ a b : D, Fintype.card (a ⟶ b) ≤ T := fun a b =>
    Finset.single_le_sum (f := fun p : D × D => Fintype.card (p.1 ⟶ p.2))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (a, b))
  have h1 : chainCount D m ≤ n ^ (m + 1) * T ^ m := by
    unfold chainCount
    calc _ ≤ ∑ _X : Fin (m + 1) → D, T ^ m := by
          apply Finset.sum_le_sum; intro X _
          calc _ ≤ T ^ (Finset.univ : Finset (Fin m)).card :=
                Finset.prod_le_pow_card _ _ _ (fun j _ => hle _ _)
            _ = T ^ m := by simp
      _ = n ^ (m + 1) * T ^ m := by simp [Finset.card_univ, n]
  calc chainCount D m ≤ n ^ (m + 1) * T ^ m := h1
    _ = n * (n * T) ^ m := by rw [mul_pow, pow_succ]; ring
    _ ≤ (n * T + n + 1) * (n * T + n + 1) ^ m := by
        apply Nat.mul_le_mul (by omega)
        apply Nat.pow_le_pow_left; omega
    _ = _ := by ring

theorem t5 (D : Type) [Category D] [Fintype D] [∀ X Y : D, Fintype (X ⟶ Y)] :
    ∃ s : ℝ, 0 < s ∧ Summable (noguchiTerms D s) ∧ eulerFactor s ≠ noguchi D s := by
  set B : ℕ := Fintype.card D * (∑ p : D × D, Fintype.card (p.1 ⟶ p.2)) + Fintype.card D + 1
  have hB : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hB0 : (0 : ℝ) < B := by linarith
  set s : ℝ := 1 / (4 * (B : ℝ) ^ 2) with hs
  have hs0 : 0 < s := by positivity
  have hs4 : s ≤ 1 / 4 := by
    rw [hs]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have hbound : ∀ m, 0 ≤ noguchiTerms D s m ∧ noguchiTerms D s m ≤ (1 / 4 : ℝ) ^ (m + 1) := by
    intro m
    unfold noguchiTerms
    constructor
    · positivity
    have hc : (chainCount D (m + 1) : ℝ) ≤ (B : ℝ) ^ (2 * (m + 1)) := by
      have := t_chain D (m + 1)
      have h2 : B ^ (m + 1 + 1) ≤ B ^ (2 * (m + 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast this.trans h2
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
    calc (chainCount D (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) * s ^ (m + 1)
        ≤ (chainCount D (m + 1) : ℝ) * s ^ (m + 1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact div_le_self (by positivity) hm1
      _ ≤ (B : ℝ) ^ (2 * (m + 1)) * s ^ (m + 1) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ((B : ℝ) ^ 2 * s) ^ (m + 1) := by rw [mul_pow, pow_mul]
      _ = (1 / 4 : ℝ) ^ (m + 1) := by
          congr 1; rw [hs]; field_simp
  have hgeo : Summable (fun m : ℕ => (1 / 4 : ℝ) ^ (m + 1)) := by
    have := summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    exact (summable_nat_add_iff 1).mpr this
  have hsum : Summable (noguchiTerms D s) :=
    Summable.of_nonneg_of_le (fun m => (hbound m).1) (fun m => (hbound m).2) hgeo
  refine ⟨s, hs0, hsum, ?_⟩
  have htsum : ∑' m, noguchiTerms D s m ≤ 1 := by
    calc ∑' m, noguchiTerms D s m ≤ ∑' m : ℕ, (1 / 4 : ℝ) ^ (m + 1) :=
          hsum.tsum_le_tsum (fun m => (hbound m).2) hgeo
      _ = 1 / 3 := by
          simp_rw [pow_succ]; rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      _ ≤ 1 := by norm_num
  have hN : noguchi D s < 3 := by
    unfold noguchi
    calc Real.exp (∑' m, noguchiTerms D s m) ≤ Real.exp 1 := Real.exp_le_exp.mpr htsum
      _ < 3 := by have := Real.exp_one_lt_d9; linarith
  have hE : 3 < eulerFactor s := by
    unfold eulerFactor
    rw [t3]
    push_cast
    have hp : (2 : ℝ) ^ (-s) = Real.exp (Real.log 2 * (-s)) := Real.rpow_def_of_pos (by norm_num) _
    have hl := Real.log_two_lt_d9
    have hl0 := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have hlow : 1 - Real.log 2 * s ≤ (2 : ℝ) ^ (-s) := by
      rw [hp]; have := Real.add_one_le_exp (Real.log 2 * (-s)); linarith
    have hup : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hpos : 0 < 1 - (2 : ℝ) ^ (-s) := by linarith
    have hsmall : 1 - (2 : ℝ) ^ (-s) < 1 / 3 := by nlinarith
    rw [lt_inv_comm₀ (by norm_num) hpos]
    linarith
  linarith

end OMA.S_mo_480048

theorem OMA.solution : type_of% @OMA.S_mo_480048.main :=
  ⟨OMA.S_mo_480048.t1, OMA.S_mo_480048.t2, OMA.S_mo_480048.t3, OMA.S_mo_480048.t4,
    fun D _ _ _ => OMA.S_mo_480048.t5 D⟩
