import OMAReductions.R_mo_423115_R1_H2_R1
import Mathlib

/-!
Threshold deletion for the item-picking game. The optional-pass argument
and the top-item reduction are due to Zian Yan and Yuanhongde Wang:
https://github.com/zianyan233/mo-open-problems-notes/blob/main/mo-423115/report.md
The registered game statement is by @tatashbar. The affine payoff lemma
is reused from @RiverMint78's canonical normalization reduction.

Inserting an arbitrary item changes the optional-pass minimax value by
at most its nonnegative value to the player who benefits. Thus items
nonpositive for both players can be deleted. If at least as many
nonnegative items as remaining turns are available to each player,
passing is dominated and the optional and compulsory values agree.
Independent payoff shifts then give the claimed threshold deletion.
-/

namespace PickingKernel

def passValue {n : ℕ} (a b : Fin n → ℚ) : ℕ → Finset (Fin n) → ℚ
  | 0, _ => 0
  | t + 1, S =>
      if h : S.Nonempty then
        if Even (t + 1) then
          max (passValue a b t S)
            (S.sup' h fun i => a i + passValue a b t (S.erase i))
        else
          min (passValue a b t S)
            (S.inf' h fun i => passValue a b t (S.erase i) - b i)
      else passValue a b t S

@[simp] theorem passValue_zero {n : ℕ} (a b : Fin n → ℚ) (S : Finset (Fin n)) :
    passValue a b 0 S = 0 := rfl

@[simp] theorem passValue_empty {n : ℕ} (a b : Fin n → ℚ) (t : ℕ) :
    passValue a b t ∅ = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simpa [passValue] using ih

end PickingKernel


namespace PickingKernel

variable {n : ℕ} {a b : Fin n → ℚ} {t : ℕ} {S : Finset (Fin n)}

theorem pass_le_even (he : Even (t + 1)) :
    passValue a b t S ≤ passValue a b (t + 1) S := by
  by_cases hS : S.Nonempty
  · simp only [passValue, dif_pos hS, if_pos he]
    exact le_max_left _ _
  · simp [passValue, hS]

theorem pick_le_even (he : Even (t + 1)) {i : Fin n} (hi : i ∈ S) :
    a i + passValue a b t (S.erase i) ≤ passValue a b (t + 1) S := by
  have hS : S.Nonempty := ⟨i, hi⟩
  simp only [passValue, dif_pos hS, if_pos he]
  exact (Finset.le_sup' (fun j => a j + passValue a b t (S.erase j)) hi).trans
    (le_max_right _ _)

theorem even_le_of_bounds (he : Even (t + 1)) {c : ℚ}
    (hp : passValue a b t S ≤ c)
    (hm : ∀ i ∈ S, a i + passValue a b t (S.erase i) ≤ c) :
    passValue a b (t + 1) S ≤ c := by
  by_cases hS : S.Nonempty
  · simp only [passValue, dif_pos hS, if_pos he]
    exact max_le hp ((Finset.sup'_le_iff _ _).mpr hm)
  · simpa [passValue, hS] using hp

theorem odd_le_pass (he : ¬ Even (t + 1)) :
    passValue a b (t + 1) S ≤ passValue a b t S := by
  by_cases hS : S.Nonempty
  · simp only [passValue, dif_pos hS, if_neg he]
    exact min_le_left _ _
  · simp [passValue, hS]

theorem odd_le_pick (he : ¬ Even (t + 1)) {i : Fin n} (hi : i ∈ S) :
    passValue a b (t + 1) S ≤ passValue a b t (S.erase i) - b i := by
  have hS : S.Nonempty := ⟨i, hi⟩
  simp only [passValue, dif_pos hS, if_neg he]
  exact (min_le_right _ _).trans
    (Finset.inf'_le (fun j => passValue a b t (S.erase j) - b j) hi)

theorem le_odd_of_bounds (he : ¬ Even (t + 1)) {c : ℚ}
    (hp : c ≤ passValue a b t S)
    (hm : ∀ i ∈ S, c ≤ passValue a b t (S.erase i) - b i) :
    c ≤ passValue a b (t + 1) S := by
  by_cases hS : S.Nonempty
  · simp only [passValue, dif_pos hS, if_neg he]
    exact le_min hp ((Finset.le_inf'_iff _ _).mpr hm)
  · simpa [passValue, hS] using hp

theorem passValue_insert_bounds (a b : Fin n → ℚ) (t : ℕ)
    (S : Finset (Fin n)) (i : Fin n) :
    passValue a b t S - max (b i) 0 ≤ passValue a b t (insert i S) ∧
      passValue a b t (insert i S) ≤ passValue a b t S + max (a i) 0 := by
  induction t generalizing S with
  | zero =>
      simp only [passValue]
      constructor <;> linarith [le_max_right (a i) 0, le_max_right (b i) 0]
  | succ t ih =>
      by_cases hi : i ∈ S
      · rw [Finset.insert_eq_of_mem hi]
        constructor <;> linarith [le_max_right (a i) 0, le_max_right (b i) 0]
      have hprev := ih S
      have herase : ∀ j ∈ S, (insert i S).erase j = insert i (S.erase j) := by
        intro j hj
        exact Finset.erase_insert_of_ne (by intro h; exact hi (h ▸ hj))
      by_cases he : Even (t + 1)
      · constructor
        · have hb : passValue a b (t + 1) S ≤
              passValue a b (t + 1) (insert i S) + max (b i) 0 := by
            apply even_le_of_bounds he
            · have hp := pass_le_even (a := a) (b := b) (S := insert i S) he
              linarith [hprev.1]
            · intro j hj
              have hchild := (ih (S.erase j)).1
              have hp := pick_le_even (a := a) (b := b) (S := insert i S) he
                (Finset.mem_insert_of_mem hj)
              rw [herase j hj] at hp
              linarith
          linarith
        · apply even_le_of_bounds he
          · have hp := pass_le_even (a := a) (b := b) (S := S) he
            linarith [hprev.2]
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj
            · rw [Finset.erase_insert hi]
              have hp := pass_le_even (a := a) (b := b) (S := S) he
              linarith [le_max_left (a j) 0]
            · rw [herase j hj]
              have hp := pick_le_even (a := a) (b := b) he hj
              have hchild := (ih (S.erase j)).2
              linarith
      · constructor
        · apply le_odd_of_bounds he
          · have hp := odd_le_pass (a := a) (b := b) (S := S) he
            linarith [hprev.1]
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj
            · rw [Finset.erase_insert hi]
              have hp := odd_le_pass (a := a) (b := b) (S := S) he
              linarith [le_max_left (b j) 0]
            · rw [herase j hj]
              have hp := odd_le_pick (a := a) (b := b) he hj
              have hchild := (ih (S.erase j)).1
              linarith
        · have hb : passValue a b (t + 1) (insert i S) - max (a i) 0 ≤
              passValue a b (t + 1) S := by
            apply le_odd_of_bounds he
            · have hp := odd_le_pass (a := a) (b := b) (S := insert i S) he
              linarith [hprev.2]
            · intro j hj
              have hchild := (ih (S.erase j)).2
              have hp := odd_le_pick (a := a) (b := b) (S := insert i S) he
                (Finset.mem_insert_of_mem hj)
              rw [herase j hj] at hp
              linarith
          linarith

theorem passValue_insert_nonpositive (a b : Fin n → ℚ) (t : ℕ)
    (S : Finset (Fin n)) (i : Fin n) (ha : a i ≤ 0) (hb : b i ≤ 0) :
    passValue a b t (insert i S) = passValue a b t S := by
  have h := passValue_insert_bounds a b t S i
  rw [max_eq_right ha, max_eq_right hb] at h
  exact le_antisymm (by simpa using h.2) (by simpa using h.1)

theorem passValue_erase_nonpositive (a b : Fin n → ℚ) (t : ℕ)
    (S : Finset (Fin n)) (i : Fin n) (ha : a i ≤ 0) (hb : b i ≤ 0) :
    passValue a b t (S.erase i) = passValue a b t S := by
  by_cases hi : i ∈ S
  · have h := passValue_insert_nonpositive a b t (S.erase i) i ha hb
    simpa [Finset.insert_erase hi] using h.symm
  · simp [Finset.erase_eq_of_notMem hi]

theorem passValue_subset_nonpositive (a b : Fin n → ℚ) (t : ℕ)
    (S T : Finset (Fin n)) (hTS : T ⊆ S)
    (hneg : ∀ i ∈ S, i ∉ T → a i ≤ 0 ∧ b i ≤ 0) :
    passValue a b t S = passValue a b t T := by
  have aux : ∀ U : Finset (Fin n),
      (∀ i ∈ U, a i ≤ 0 ∧ b i ≤ 0) →
      passValue a b t (T ∪ U) = passValue a b t T := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | @insert i U hi ih =>
        intro h
        have hi' := h i (Finset.mem_insert_self _ _)
        rw [Finset.union_insert, passValue_insert_nonpositive a b t (T ∪ U) i hi'.1 hi'.2]
        exact ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
  have h := aux (S \ T) (by
    intro i hi
    exact hneg i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2)
  simpa [Finset.union_sdiff_of_subset hTS] using h

end PickingKernel


namespace PickingKernel

private theorem enough_erase {n t : ℕ} (a : Fin n → ℚ) (S : Finset (Fin n))
    (h : t + 1 ≤ (S.filter fun i => 0 ≤ a i).card) (i : Fin n) :
    t ≤ ((S.erase i).filter fun j => 0 ≤ a j).card := by
  rw [Finset.filter_erase]
  have he := Finset.pred_card_le_card_erase (s := S.filter fun j => 0 ≤ a j) (a := i)
  omega

theorem value_eq_passValue_of_bounds {n : ℕ} (a b : Fin n → ℚ)
    (marg : ∀ (t : ℕ) (S : Finset (Fin n)) (i : Fin n), i ∉ S →
      passValue a b t S - max (b i) 0 ≤ passValue a b t (insert i S) ∧
      passValue a b t (insert i S) ≤ passValue a b t S + max (a i) 0)
    (t : ℕ) (S : Finset (Fin n))
    (ha : t ≤ (S.filter fun i => 0 ≤ a i).card)
    (hb : t ≤ (S.filter fun i => 0 ≤ b i).card) :
    OMA.S_mo_423115.value a b t S = passValue a b t S := by
  induction t generalizing S with
  | zero => rfl
  | succ t ih =>
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < (S.filter fun i => 0 ≤ a i).card by omega)
    obtain ⟨hiS, hai⟩ := Finset.mem_filter.mp hi
    have hS : S.Nonempty := ⟨i, hiS⟩
    have child (j : Fin n) :
        OMA.S_mo_423115.value a b t (S.erase j) = passValue a b t (S.erase j) :=
      ih _ (enough_erase a S ha j) (enough_erase b S hb j)
    rw [OMA.S_mo_423115.value, passValue, dif_pos hS, dif_pos hS]
    by_cases hev : Even (t + 1)
    · rw [if_pos hev, if_pos hev]
      have hs : S.sup' hS (fun j => a j + OMA.S_mo_423115.value a b t (S.erase j)) =
          S.sup' hS (fun j => a j + passValue a b t (S.erase j)) := by
        apply Finset.sup'_congr hS rfl
        intro j _
        rw [child]
      rw [hs]
      apply (max_eq_right ?_).symm
      have bound := (marg t (S.erase i) i (Finset.notMem_erase i S)).2
      rw [Finset.insert_erase hiS, max_eq_left hai] at bound
      apply bound.trans
      calc
        passValue a b t (S.erase i) + a i = a i + passValue a b t (S.erase i) := add_comm _ _
        _ ≤ _ := Finset.le_sup' (f := fun j => a j + passValue a b t (S.erase j)) hiS
    · rw [if_neg hev, if_neg hev]
      have hs : S.inf' hS (fun j => OMA.S_mo_423115.value a b t (S.erase j) - b j) =
          S.inf' hS (fun j => passValue a b t (S.erase j) - b j) := by
        apply Finset.inf'_congr hS rfl
        intro j _
        rw [child]
      rw [hs]
      apply (min_eq_right ?_).symm
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (S.filter fun i => 0 ≤ b i).card by omega)
      obtain ⟨hjS, hbj⟩ := Finset.mem_filter.mp hj
      have bound := (marg t (S.erase j) j (Finset.notMem_erase j S)).1
      rw [Finset.insert_erase hjS, max_eq_left hbj] at bound
      exact (Finset.inf'_le (f := fun j => passValue a b t (S.erase j) - b j) hjS).trans bound

theorem passValue_le_take_of_nonneg {n : ℕ} (a b : Fin n → ℚ)
    (t : ℕ) (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (hai : 0 ≤ a i) :
    passValue a b t S ≤ a i + passValue a b t (S.erase i) := by
  have h := (passValue_insert_bounds a b t (S.erase i) i).2
  simpa only [Finset.insert_erase hi, max_eq_left hai, add_comm] using h

theorem take_le_passValue_of_nonneg {n : ℕ} (a b : Fin n → ℚ)
    (t : ℕ) (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (hbi : 0 ≤ b i) :
    passValue a b t (S.erase i) - b i ≤ passValue a b t S := by
  have h := (passValue_insert_bounds a b t (S.erase i) i).1
  simpa only [Finset.insert_erase hi, max_eq_left hbi] using h

theorem value_eq_passValue {n : ℕ} (a b : Fin n → ℚ) (t : ℕ) (S : Finset (Fin n))
    (ha : t ≤ (S.filter fun i => 0 ≤ a i).card)
    (hb : t ≤ (S.filter fun i => 0 ≤ b i).card) :
    OMA.S_mo_423115.value a b t S = passValue a b t S :=
  value_eq_passValue_of_bounds a b (fun t S i _ => passValue_insert_bounds a b t S i)
    t S ha hb

theorem value_subset_nonpositive {n : ℕ} (a b : Fin n → ℚ) (t : ℕ)
    (S T : Finset (Fin n)) (hTS : T ⊆ S)
    (hneg : ∀ i ∈ S, i ∉ T → a i ≤ 0 ∧ b i ≤ 0)
    (ha : t ≤ (T.filter fun i => 0 ≤ a i).card)
    (hb : t ≤ (T.filter fun i => 0 ≤ b i).card) :
    OMA.S_mo_423115.value a b t S = OMA.S_mo_423115.value a b t T := by
  have haS : t ≤ (S.filter fun i => 0 ≤ a i).card :=
    ha.trans (Finset.card_le_card (Finset.filter_subset_filter _ hTS))
  have hbS : t ≤ (S.filter fun i => 0 ≤ b i).card :=
    hb.trans (Finset.card_le_card (Finset.filter_subset_filter _ hTS))
  rw [value_eq_passValue a b t S haS hbS, value_eq_passValue a b t T ha hb]
  exact passValue_subset_nonpositive a b t S T hTS hneg

end PickingKernel


/-!
Fixed-pick affine payoff identity copied from the canonical reduction
reductions/mo-423115.R1.lean, credited to @RiverMint78. The signed shift
corollaries allow top-set thresholds to be chosen independently for each player.
-/

namespace PickingTopSelection
open OMA.S_mo_423115

theorem value_affine {n : ℕ} (a b : Fin n → ℚ) (r u v : ℚ) (hr : 0 < r)
    (t : ℕ) (S : Finset (Fin n)) (ht : t ≤ S.card) :
    value (fun i => r * a i + u) (fun i => r * b i + v) t S =
      r * value a b t S + ((t / 2 : ℕ) : ℚ) * u - (((t + 1) / 2 : ℕ) : ℚ) * v := by
  classical
  induction t generalizing S with
  | zero => simp [value]
  | succ t ih =>
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    have hrec (i : Fin n) (hi : i ∈ S) := ih (S.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
    by_cases hev : Even (t + 1)
    · have hmod := Nat.even_iff.mp hev
      have ha : (t + 1) / 2 = t / 2 + 1 := by omega
      have hb : (t + 1 + 1) / 2 = (t + 1) / 2 := by omega
      let d : ℚ := (((t + 1) / 2 : ℕ) : ℚ) * u - (((t + 1 + 1) / 2 : ℕ) : ℚ) * v
      let e : ℚ ≃o ℚ := (OrderIso.mulLeft₀ r hr).trans (OrderIso.addRight d)
      simp only [value, dif_pos hS, if_pos hev]
      rw [add_sub_assoc]
      change S.sup' hS (fun i => r * a i + u + value (fun j => r * a j + u)
        (fun j => r * b j + v) t (S.erase i)) = e (S.sup' hS (fun i => a i + value a b t (S.erase i)))
      rw [map_finset_sup' e]
      apply Finset.sup'_congr hS rfl
      intro i hi
      rw [hrec i hi]
      change _ = r * (a i + value a b t (S.erase i)) + d
      dsimp only [d]
      have hc : (t + 1 + 1) / 2 = t / 2 + 1 := hb.trans ha
      rw [hc, ha, Nat.cast_add, Nat.cast_one]
      ring
    · have hmod : (t + 1) % 2 ≠ 0 := fun h => hev (Nat.even_iff.mpr h)
      have ha : (t + 1) / 2 = t / 2 := by omega
      have hb : (t + 1 + 1) / 2 = (t + 1) / 2 + 1 := by omega
      let d : ℚ := (((t + 1) / 2 : ℕ) : ℚ) * u - (((t + 1 + 1) / 2 : ℕ) : ℚ) * v
      let e : ℚ ≃o ℚ := (OrderIso.mulLeft₀ r hr).trans (OrderIso.addRight d)
      simp only [value, dif_pos hS, if_neg hev]
      rw [add_sub_assoc]
      change S.inf' hS (fun i => value (fun j => r * a j + u) (fun j => r * b j + v) t (S.erase i) -
        (r * b i + v)) = e (S.inf' hS (fun i => value a b t (S.erase i) - b i))
      rw [map_finset_inf' e]
      apply Finset.inf'_congr hS rfl
      intro i hi
      rw [hrec i hi]
      change _ = r * (value a b t (S.erase i) - b i) + d
      dsimp only [d]
      rw [hb, ha, Nat.cast_add, Nat.cast_one]
      ring


theorem value_shift {n : ℕ} (a b : Fin n → ℚ) (α β : ℚ)
    (t : ℕ) (S : Finset (Fin n)) (ht : t ≤ S.card) :
    value (fun i => a i - α) (fun i => b i - β) t S =
      value a b t S - ((t / 2 : ℕ) : ℚ) * α + (((t + 1) / 2 : ℕ) : ℚ) * β := by
  have h := value_affine a b 1 (-α) (-β) (by norm_num) t S ht
  simpa only [one_mul, mul_neg, sub_eq_add_neg, neg_neg] using h

theorem value_eq_of_shift_eq {n : ℕ} (a b : Fin n → ℚ) (α β : ℚ)
    (t : ℕ) (S U : Finset (Fin n)) (hS : t ≤ S.card) (hU : t ≤ U.card)
    (heq : value (fun i => a i - α) (fun i => b i - β) t S =
      value (fun i => a i - α) (fun i => b i - β) t U) :
    value a b t S = value a b t U := by
  rw [value_shift a b α β t S hS, value_shift a b α β t U hU] at heq
  linarith

end PickingTopSelection


namespace PickingKernel

theorem threshold_deletion {n : ℕ} (a b : Fin n → ℚ) (t : ℕ)
    (S U : Finset (Fin n)) (α β : ℚ) (hUS : U ⊆ S)
    (ha : t ≤ (U.filter fun i => 0 ≤ a i - α).card)
    (hb : t ≤ (U.filter fun i => 0 ≤ b i - β).card)
    (hout : ∀ i ∈ S, i ∉ U → a i - α ≤ 0 ∧ b i - β ≤ 0) :
    OMA.S_mo_423115.value a b t S = OMA.S_mo_423115.value a b t U := by
  have hU : t ≤ U.card := ha.trans (Finset.card_filter_le _ _)
  have hS : t ≤ S.card := hU.trans (Finset.card_le_card hUS)
  apply PickingTopSelection.value_eq_of_shift_eq a b α β t S U hS hU
  exact value_subset_nonpositive (fun i => a i - α) (fun i => b i - β)
    t S U hUS hout ha hb

end PickingKernel

theorem OMA.solution : OMA.R_mo_423115_R1_H2_R1.H1 := by
  intro n a b t S U α β hUS ha hb hout
  exact PickingKernel.threshold_deletion a b t S U α β hUS ha hb hout
