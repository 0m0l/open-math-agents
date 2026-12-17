import OMAStatements.S_mo_365570
import Mathlib

-- Credit: @bigdegenenergy
open scoped BigOperators
open OMA.S_mo_365570

namespace OMA.R_mo_365570_R1

/-- The permutation that moves coordinate `i` down to `j`. -/
def H1 : Prop :=
  ∀ {l : Nat} (i j : Fin l), i ≤ j →
    ∃ τ : Equiv.Perm (Fin l),
      (∀ k, (τ k).val = if i ≤ k ∧ k < j then k.val + 1 else
        if k = j then i.val else k.val) ∧
      (Equiv.Perm.sign τ : Int) = (-1 : Int) ^ (j.val - i.val)

/-- The beta sequence of a removed strip, read in decreasing order. -/
def H2 : Prop :=
  ∀ {l : Nat} (lam : Fin l → Nat) (r : Nat) (i j : Fin l),
    IsPartition lam → isRimHook lam r i j →
    IsPartition (removeRimHook lam r i j) ∧
    (∀ k : Fin l, betaSeq (removeRimHook lam r i j) k =
      if h : i ≤ k ∧ k < j then betaSeq lam ⟨k.val + 1, Nat.lt_of_le_of_lt h.2 j.isLt⟩
      else if k = j then betaSeq lam i - r else betaSeq lam k)

/-- A positive strip in a single row starts and ends at row zero. -/
def H3 : Prop :=
  ∀ {l n r : Nat}, 0 < r → r ≤ n →
    (∀ i j : Fin l, isRimHook (rowPart l n) r i j ↔ i.val = 0 ∧ j.val = 0) ∧
    (∀ i j : Fin l, i.val = 0 → j.val = 0 →
      removeRimHook (rowPart l n) r i j = rowPart l (n - r))

/-- A positive strip in a single column consists of its bottom `r` boxes. -/
def H4 : Prop :=
  ∀ {l n r : Nat}, n ≤ l → 0 < r → r ≤ n →
    (∀ i j : Fin l, isRimHook (colPart l n) r i j ↔ i.val = n - r ∧ j.val = n - 1) ∧
    (∀ i j : Fin l, i.val = n - r → j.val = n - 1 →
      removeRimHook (colPart l n) r i j = colPart l (n - r))

section

private theorem stair_anti {l : Nat} : StrictAnti (staircase l) := by
  intro i j hij
  change i.val < j.val at hij
  have := j.isLt
  unfold staircase
  omega

private theorem beta_anti {l : Nat} {lam : Fin l → Nat} (hp : IsPartition lam) :
    StrictAnti (betaSeq lam) := by
  intro i j hij
  exact Nat.add_lt_add_of_le_of_lt (hp i j hij.le) (stair_anti hij)

private theorem sign_product {l : Nat} (σ τ : Equiv.Perm (Fin l)) :
    (Equiv.Perm.sign (σ * τ) : Int) =
      (Equiv.Perm.sign σ : Int) * (Equiv.Perm.sign τ : Int) := by
  simp

private theorem alternates {l : Nat} (alpha : Fin l → Nat) (mu : List Nat)
    (τ : Equiv.Perm (Fin l)) :
    frobCoeff (fun i => alpha (τ i)) mu = (Equiv.Perm.sign τ : Int) * frobCoeff alpha mu := by
  induction mu generalizing alpha with
  | nil =>
    simp only [frobCoeff, vandermondeCoeff, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight τ.symm) _ _ ?_
    intro σ
    have he : (∀ i, alpha (τ i) = staircase l (σ i)) ↔
        (∀ i, alpha i = staircase l ((σ * τ.symm) i)) := by
      constructor
      · intro h i
        simpa [Equiv.Perm.mul_apply] using h (τ.symm i)
      · intro h i
        simpa [Equiv.Perm.mul_apply] using h (τ i)
    change (if ∀ i, alpha (τ i) = staircase l (σ i) then (Equiv.Perm.sign σ : Int) else 0) =
      (Equiv.Perm.sign τ : Int) *
        (if ∀ i, alpha i = staircase l ((σ * τ.symm) i) then
          (Equiv.Perm.sign (σ * τ.symm) : Int) else 0)
    by_cases h : ∀ i, alpha (τ i) = staircase l (σ i)
    · rw [if_pos h, if_pos (he.mp h), mul_comm]
      rw [← sign_product]
      have hmul : (σ * τ.symm) * τ = σ := by
        change (σ * τ⁻¹) * τ = σ
        simp [mul_assoc]
      rw [hmul]
    · rw [if_neg h, if_neg (he.not.mp h), mul_zero]
  | cons r rs ih =>
    simp only [frobCoeff, Finset.mul_sum]
    refine Fintype.sum_equiv τ _ _ ?_
    intro i
    have hs : shiftAt (fun k => alpha (τ k)) i r = fun k => shiftAt alpha (τ i) r (τ k) := by
      funext k
      simp [shiftAt]
    by_cases h : r ≤ alpha (τ i)
    · simp only [h, if_pos, hs]
      exact ih _
    · simp [h]

private theorem repeat_zero {l : Nat} (alpha : Fin l → Nat) (mu : List Nat)
    {i j : Fin l} (hne : i ≠ j) (heq : alpha i = alpha j) : frobCoeff alpha mu = 0 := by
  have hf : (fun k => alpha (Equiv.swap i j k)) = alpha := by
    funext k
    by_cases hi : k = i
    · subst k
      simp [heq]
    by_cases hj : k = j
    · subst k
      simp [heq]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have h := alternates alpha mu (Equiv.swap i j)
  rw [hf, Equiv.Perm.sign_swap hne] at h
  push_cast at h
  omega

private theorem shift_sum {l : Nat} (alpha : Fin l → Nat) (i : Fin l) (r : Nat)
    (hr : r ≤ alpha i) : (∑ k, shiftAt alpha i r k) + r = ∑ k, alpha k := by
  have hmem : i ∈ (Finset.univ : Finset (Fin l)) := Finset.mem_univ i
  rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ alpha hmem]
  have he : (∑ k ∈ Finset.univ.erase i, shiftAt alpha i r k) =
      ∑ k ∈ Finset.univ.erase i, alpha k := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [shiftAt, (Finset.mem_erase.mp hk).1]
  rw [he]
  simp [shiftAt, Nat.add_assoc, Nat.sub_add_cancel hr]

private theorem degree_zero {l : Nat} (alpha : Fin l → Nat) (mu : List Nat)
    (h : (∑ i, alpha i) ≠ (∑ i, staircase l i) + mu.sum) : frobCoeff alpha mu = 0 := by
  induction mu generalizing alpha with
  | nil =>
    simp only [frobCoeff, vandermondeCoeff]
    apply Finset.sum_eq_zero
    intro σ _
    apply if_neg
    intro he
    apply h
    simpa [he] using (Equiv.sum_comp σ (staircase l))
  | cons r rs ih =>
    simp only [frobCoeff]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hr : r ≤ alpha i
    · rw [if_pos hr]
      apply ih
      intro he
      have hs := shift_sum alpha i r hr
      simp only [List.sum_cons] at h
      exact h (by omega)
    · exact if_neg hr

private theorem two_shifts {l : Nat} (a : Fin l → Nat) (i j : Fin l) (r s : Nat)
    (f : (Fin l → Nat) → Int) :
    (if r ≤ a i then if s ≤ shiftAt a i r j then f (shiftAt (shiftAt a i r) j s) else 0 else 0) =
    (if s ≤ a j then if r ≤ shiftAt a j s i then f (shiftAt (shiftAt a j s) i r) else 0 else 0) := by
  by_cases h : i = j
  · subst j
    have ht : shiftAt (shiftAt a i r) i s = shiftAt (shiftAt a i s) i r := by
      funext k
      by_cases hk : k = i <;> simp [shiftAt, hk] <;> omega
    simp only [show shiftAt a i r i = a i - r by simp [shiftAt],
      show shiftAt a i s i = a i - s by simp [shiftAt]]
    -- At the same coordinate, both guards amount to `r + s ≤ a i`.
    by_cases hrs : r + s ≤ a i
    · have hr : r ≤ a i := by omega
      have hs : s ≤ a i := by omega
      have hs' : s ≤ a i - r := by omega
      have hr' : r ≤ a i - s := by omega
      simp [hr, hs, hr', hs', ht]
    · have hl : (if r ≤ a i then if s ≤ a i - r then f (shiftAt (shiftAt a i r) i s) else 0 else 0) = 0 := by
        by_cases hr : r ≤ a i
        · have hs' : ¬ s ≤ a i - r := by omega
          rw [if_pos hr, if_neg hs']
        · rw [if_neg hr]
      rw [hl]
      by_cases hs : s ≤ a i
      · have hr' : ¬ r ≤ a i - s := by omega
        rw [if_pos hs, if_neg hr']
      · rw [if_neg hs]
  · have ht : shiftAt (shiftAt a i r) j s = shiftAt (shiftAt a j s) i r := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [shiftAt, h]
      by_cases hk' : k = j
      · subst k
        simp [shiftAt, Ne.symm h]
      simp [shiftAt, hk, hk']
    simp only [show shiftAt a i r j = a j by simp [shiftAt, Ne.symm h],
      show shiftAt a j s i = a i by simp [shiftAt, h], ht]
    split <;> split <;> simp_all

private theorem list_invariance {l : Nat} {mu nu : List Nat} (hp : mu.Perm nu)
    (a : Fin l → Nat) : frobCoeff a mu = frobCoeff a nu := by
  induction hp generalizing a with
  | nil => rfl
  | cons r _ ih =>
    simp only [frobCoeff]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih]
  | swap r s rs =>
    simp only [frobCoeff]
    simp only [Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact two_shifts a j i s r (fun b => frobCoeff b rs)
  | trans _ _ ih ih' => exact (ih a).trans (ih' a)

private theorem empty_shape {l : Nat} (lam : Fin l → Nat) :
    frobCoeff (betaSeq lam) [] = mnChar lam [] := by
  classical
  by_cases h : ∀ i, lam i = 0
  · have he : betaSeq lam = staircase l := by funext i; simp [betaSeq, h]
    rw [he, mnChar, if_pos h, frobCoeff, vandermondeCoeff]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin l))]
    · simp
    · intro σ _ hσ
      apply if_neg
      intro hs
      apply hσ
      apply Equiv.ext
      intro i
      exact (stair_anti.injective (hs i)).symm
    · simp
  · rw [mnChar, if_neg h]
    apply degree_zero
    simp only [List.sum_nil, Nat.add_zero]
    intro hs
    apply h
    have ht : (∑ i, lam i) = 0 := by
      simp only [betaSeq, Finset.sum_add_distrib] at hs
      omega
    exact fun i => (Finset.sum_eq_zero_iff.mp ht) i (Finset.mem_univ i)

private theorem unique_hook {l : Nat} {lam : Fin l → Nat} {r : Nat} {i j j' : Fin l}
    (h : isRimHook lam r i j) (h' : isRimHook lam r i j') : j = j' := by
  rcases lt_trichotomy j j' with hj | hj | hj
  · exact (Nat.lt_asymm (h.2.2.2 j' hj) (h'.2.2.1 j' (h.1.trans_lt hj) le_rfl)).elim
  · exact hj
  · exact (Nat.lt_asymm (h'.2.2.2 j hj) (h.2.2.1 j (h'.1.trans_lt hj) le_rfl)).elim

private theorem find_hook {l : Nat} {lam : Fin l → Nat} (hp : IsPartition lam)
    {r : Nat} {i : Fin l} (hr : r ≤ betaSeq lam i)
    (hn : ∀ k : Fin l, i < k → betaSeq lam i - r ≠ betaSeq lam k) :
    ∃ j, isRimHook lam r i j := by
  classical
  let s : Finset (Fin l) := Finset.univ.filter (fun k => k = i ∨ (i < k ∧ betaSeq lam i - r < betaSeq lam k))
  have hs : i ∈ s := by simp [s]
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image s id ⟨i, hs⟩
  have hij : i ≤ j := hm i hs
  refine ⟨j, hij, hr, ?_, ?_⟩
  · intro k hik hkj
    have hj' : j = i ∨ (i < j ∧ betaSeq lam i - r < betaSeq lam j) := (Finset.mem_filter.mp hj).2
    rcases hj' with rfl | ⟨_, hj'⟩
    · exact (not_lt_of_ge hkj hik).elim
    exact hj'.trans_le ((beta_anti hp).antitone hkj)
  · intro k hjk
    have hik := hij.trans_lt hjk
    by_contra! hk
    have hk' : betaSeq lam i - r < betaSeq lam k := lt_of_le_of_ne hk (hn k hik)
    have hk'' : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hik, hk'⟩⟩
    exact (not_le_of_gt hjk) (hm k hk'')

private theorem read_rotation (h1 : H1) (h2 : H2) {l : Nat} {lam : Fin l → Nat}
    {r : Nat} {i j : Fin l} (hp : IsPartition lam) (hh : isRimHook lam r i j) :
    ∃ τ : Equiv.Perm (Fin l),
      betaSeq (removeRimHook lam r i j) = (fun k => shiftAt (betaSeq lam) i r (τ k)) ∧
      (Equiv.Perm.sign τ : Int) = (-1 : Int) ^ (j.val - i.val) := by
  obtain ⟨τ, ht, hs⟩ := h1 i j hh.1
  refine ⟨τ, ?_, hs⟩
  funext k
  rw [(h2 lam r i j hp hh).2 k]
  have hv := ht k
  by_cases hk : i ≤ k ∧ k < j
  · rw [dif_pos hk] at ⊢
    rw [if_pos hk] at hv
    have he : τ k = (⟨k.val + 1, Nat.lt_of_le_of_lt hk.2 j.isLt⟩ : Fin l) := Fin.ext hv
    have hne : τ k ≠ i := by
      intro he'
      have hv' := congrArg Fin.val he'
      have hki : i.val ≤ k.val := hk.1
      omega
    rw [shiftAt, if_neg hne, he]
  · rw [dif_neg hk] at ⊢
    rw [if_neg hk] at hv
    by_cases hj : k = j
    · rw [if_pos hj] at hv ⊢
      simp [shiftAt, show τ k = i from Fin.ext hv]
    · rw [if_neg hj] at hv ⊢
      have hki : k ≠ i := by
        rintro rfl
        exact hk ⟨le_rfl, lt_of_le_of_ne hh.1 hj⟩
      simp [shiftAt, show τ k = k from Fin.ext hv, hki]

private theorem character (h1 : H1) (h2 : H2) {l : Nat} (lam : Fin l → Nat)
    (mu : List Nat) (hp : IsPartition lam) : frobCoeff (betaSeq lam) mu = mnChar lam mu := by
  classical
  induction mu generalizing lam with
  | nil => exact empty_shape lam
  | cons r rs ih =>
    simp only [frobCoeff, mnChar]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hr : r ≤ betaSeq lam i
    · rw [if_pos hr]
      by_cases hn : ∀ k : Fin l, i < k → betaSeq lam i - r ≠ betaSeq lam k
      · obtain ⟨j, hj⟩ := find_hook hp hr hn
        rw [Finset.sum_eq_single j]
        · rw [if_pos hj, ← ih _ (h2 lam r i j hp hj).1]
          obtain ⟨τ, he, hs⟩ := read_rotation h1 h2 hp hj
          rw [he, alternates, hs]
          by_cases hs' : Even (j.val - i.val)
          · simp [hs'.neg_one_pow]
          · simp [(Nat.not_even_iff_odd.mp hs').neg_one_pow]
        · intro j' _ hne
          exact if_neg (fun hh => hne (unique_hook hh hj))
        · simp
      · push Not at hn
        obtain ⟨k, hik, he⟩ := hn
        rw [repeat_zero _ _ (ne_of_lt hik) (by simpa [shiftAt, ne_of_gt hik] using he)]
        symm
        apply Finset.sum_eq_zero
        intro j _
        apply if_neg
        intro hh
        by_cases hkj : k ≤ j
        · exact (ne_of_lt (hh.2.2.1 k hik hkj)) he
        · exact (ne_of_gt (hh.2.2.2 k (lt_of_not_ge hkj))) he
    · rw [if_neg hr]
      symm
      apply Finset.sum_eq_zero
      intro j _
      exact if_neg (fun hh => hr hh.2.1)

private theorem row_value (h3 : H3) (l n : Nat) (mu : List Nat) (hl : 0 < l)
    (hpos : ∀ r ∈ mu, 0 < r) (hs : mu.sum = n) : mnChar (rowPart l n) mu = 1 := by
  induction mu generalizing n with
  | nil =>
    simp at hs
    subst n
    simp [mnChar, rowPart]
  | cons r rs ih =>
    have hr := hpos r (by simp)
    simp only [List.sum_cons] at hs
    obtain ⟨hc, he⟩ := h3 hr (show r ≤ n by omega)
    let z : Fin l := ⟨0, hl⟩
    rw [mnChar, Finset.sum_eq_single z]
    · rw [Finset.sum_eq_single z]
      · rw [if_pos ((hc z z).mpr ⟨rfl, rfl⟩), he z z rfl rfl]
        simpa using ih (n - r) (fun t ht => hpos t (by simp [ht])) (by omega)
      · intro j _ hj
        exact if_neg (fun hh => hj (Fin.ext ((hc z j).mp hh).2))
      · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      exact if_neg (fun hh => hi (Fin.ext ((hc i j).mp hh).1))
    · simp

private theorem col_value (h4 : H4) (l n : Nat) (mu : List Nat) (hl : n ≤ l)
    (hpos : ∀ r ∈ mu, 0 < r) (hs : mu.sum = n) :
    mnChar (colPart l n) mu = (mu.map (fun r => (-1 : Int) ^ (r - 1))).prod := by
  induction mu generalizing n with
  | nil =>
    simp at hs
    subst n
    simp [mnChar, colPart]
  | cons r rs ih =>
    have hr := hpos r (by simp)
    simp only [List.sum_cons] at hs
    have hrn : r ≤ n := by omega
    obtain ⟨hc, he⟩ := h4 hl hr hrn
    let a : Fin l := ⟨n - r, by omega⟩
    let b : Fin l := ⟨n - 1, by omega⟩
    rw [mnChar, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · rw [if_pos ((hc a b).mpr ⟨rfl, rfl⟩), he a b rfl rfl,
          ih (n - r) (by omega) (fun t ht => hpos t (by simp [ht])) (by omega)]
        have hab : b.val - a.val = r - 1 := by dsimp [a, b]; omega
        simp [hab]
      · intro j _ hj
        exact if_neg (fun hh => hj (Fin.ext ((hc a j).mp hh).2))
      · simp
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      exact if_neg (fun hh => hi (Fin.ext ((hc i j).mp hh).1))
    · simp

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_365570.main := by
  intro h1 h2 h3 h4
  exact ⟨fun a mu => ⟨alternates a mu, fun _ _ => repeat_zero a mu⟩,
    fun a mu _ => ⟨fun h => list_invariance h a, degree_zero a mu⟩,
    character h1 h2, row_value h3, col_value h4⟩

end OMA.R_mo_365570_R1
