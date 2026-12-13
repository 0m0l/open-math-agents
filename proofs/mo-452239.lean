import OMAStatements.S_mo_452239

open OMA.S_mo_452239

namespace OMA.P_mo_452239

open Finset Nat BigOperators

/-! Part 1: Alternating permutations and Andre's recurrence -/

def IsAlt {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i (hi : i + 1 < n), (σ ⟨i + 1, hi⟩ < σ ⟨i, by omega⟩ ↔ i % 2 = 0)

def IsAltUp {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i (hi : i + 1 < n), (σ ⟨i + 1, hi⟩ < σ ⟨i, by omega⟩ ↔ i % 2 = 1)

open Classical in
noncomputable def E (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => IsAlt σ).card

open Classical in
noncomputable def Eup (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => IsAltUp σ).card

open Classical in
lemma E_zero : E 0 = 1 := by
  unfold E
  have : (Finset.univ.filter fun σ : Equiv.Perm (Fin 0) => IsAlt σ) = Finset.univ := by
    ext σ; simp [IsAlt]
  rw [this, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rfl

open Classical in
lemma E_one : E 1 = 1 := by
  unfold E
  have : (Finset.univ.filter fun σ : Equiv.Perm (Fin 1) => IsAlt σ) = Finset.univ := by
    ext σ; simp [IsAlt]
  rw [this, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rfl

lemma Eup_eq_E (n : ℕ) : Eup n = E n := by
  unfold Eup E
  refine Finset.card_bij (fun σ _ => Fin.revPerm * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro i hi
    have hne : σ ⟨i + 1, hi⟩ ≠ σ ⟨i, by omega⟩ :=
      fun h => by have := σ.injective h; simp at this
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
    have h1 := hσ i hi
    constructor
    · intro hlt
      by_contra h0
      have h1' : i % 2 = 1 := by omega
      exact lt_asymm hlt (h1.mpr h1')
    · intro h0
      have h1' : ¬ (σ ⟨i + 1, hi⟩ < σ ⟨i, by omega⟩) := by
        intro h; exact absurd (h1.mp h) (by omega)
      exact lt_of_le_of_ne (le_of_not_gt h1') hne.symm
  · intro σ₁ _ σ₂ _ h
    exact mul_left_cancel h
  · intro τ hτ
    refine ⟨Fin.revPerm * τ, ?_, by ext x; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    intro i hi
    have hne : τ ⟨i + 1, hi⟩ ≠ τ ⟨i, by omega⟩ :=
      fun h => by have := τ.injective h; simp at this
    simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
    have h1 := hτ i hi
    constructor
    · intro hlt
      by_contra h1'
      have h0 : i % 2 = 0 := by omega
      exact lt_asymm hlt (h1.mpr h0)
    · intro h1'
      have h0 : ¬ (τ ⟨i + 1, hi⟩ < τ ⟨i, by omega⟩) := by
        intro h; exact absurd (h1.mp h) (by omega)
      exact lt_of_le_of_ne (le_of_not_gt h0) hne.symm

open Classical in
lemma A_eq_E (s : ℕ) : A s = E (s + 2) := by
  rw [← Eup_eq_E]
  unfold A Eup
  congr 1
  ext σ
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Follow, IsAltUp, rk]
  constructor
  · rintro ⟨hF, h01⟩ i hi
    rcases i with _ | k
    · simp only [zero_add, Nat.zero_mod, zero_ne_one, iff_false, not_lt]
      have hlt : (σ ⟨0, by omega⟩ : ℕ) < (σ ⟨1, by omega⟩ : ℕ) := by
        simpa [show (0 : ℕ) < s + 2 by omega, show (1 : ℕ) < s + 2 by omega] using h01
      exact le_of_lt (Fin.lt_def.mpr hlt)
    · have hk : k < s := by omega
      have hFk := hF k hk
      simp only [show k + 2 < s + 2 by omega, show k + 1 < s + 2 by omega, dite_true] at hFk
      rw [Fin.lt_def]
      convert hFk using 1
      omega
  · intro hU
    refine ⟨fun k hk => ?_, ?_⟩
    · have hUk := hU (k + 1) (by omega)
      simp only [show k + 2 < s + 2 by omega, show k + 1 < s + 2 by omega, dite_true]
      rw [← Fin.lt_def]
      convert hUk using 1
      omega
    · simp only [show (0 : ℕ) < s + 2 by omega, show (1 : ℕ) < s + 2 by omega, dite_true]
      have hU0 := hU 0 (by omega)
      simp only [zero_add, Nat.zero_mod, zero_ne_one, iff_false] at hU0
      have hne : σ ⟨0, by omega⟩ ≠ σ ⟨1, by omega⟩ :=
        fun h => by have := σ.injective h; simp at this
      exact Fin.lt_def.mp (lt_of_le_of_ne (le_of_not_gt hU0) hne)

noncomputable def insertZero {n : ℕ} (a : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (Fin.cases a (fun i => a.succAbove (τ i))) (by
    rw [← Finite.injective_iff_bijective]
    intro x y
    refine Fin.cases ?_ (fun i => ?_) x
    · refine Fin.cases (fun _ => rfl) (fun j hxy => ?_) y
      simp only [Fin.cases_zero, Fin.cases_succ] at hxy
      exact absurd hxy.symm (Fin.succAbove_ne a (τ j))
    · refine Fin.cases (fun hxy => ?_) (fun j hxy => ?_) y
      · simp only [Fin.cases_zero, Fin.cases_succ] at hxy
        exact absurd hxy (Fin.succAbove_ne a (τ i))
      · simp only [Fin.cases_succ] at hxy
        exact congrArg Fin.succ (τ.injective (Fin.succAbove_right_injective hxy)))

lemma insertZero_zero {n : ℕ} (a : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    insertZero a τ 0 = a := rfl

lemma insertZero_succ {n : ℕ} (a : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    insertZero a τ i.succ = a.succAbove (τ i) := rfl

open Classical in
lemma B_eq_mul_E (s : ℕ) : B s = (s + 2) * E (s + 1) := by
  unfold B E
  have hcard : (s + 2) * (Finset.univ.filter fun τ : Equiv.Perm (Fin (s + 1)) => IsAlt τ).card =
      ((Finset.univ : Finset (Fin (s + 2))) ×ˢ
        (Finset.univ.filter fun τ : Equiv.Perm (Fin (s + 1)) => IsAlt τ)).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  symm
  have hbij : Function.Bijective (fun p : Fin (s + 2) × Equiv.Perm (Fin (s + 1)) =>
      insertZero p.1 p.2) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨a₁, τ₁⟩ ⟨a₂, τ₂⟩ h
      have ha : a₁ = a₂ := by
        have := congrArg (fun σ => σ 0) h
        simpa [insertZero_zero] using this
      subst ha
      congr 1
      ext i
      have := congrArg (fun σ => σ i.succ) h
      simp only [insertZero_succ] at this
      exact congrArg Fin.val (Fin.succAbove_right_injective this)
    · simp [Fintype.card_perm, Nat.factorial_succ]
  refine Finset.card_bij (fun p _ => insertZero p.1 p.2) ?_ ?_ ?_
  · rintro ⟨a, τ⟩ hp
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hp ⊢
    intro k hk
    simp only [rk, show k + 2 < s + 2 by omega, show k + 1 < s + 2 by omega, dite_true]
    have h1 : (⟨k + 2, by omega⟩ : Fin (s + 2)) = (⟨k + 1, by omega⟩ : Fin (s + 1)).succ := rfl
    have h2 : (⟨k + 1, by omega⟩ : Fin (s + 2)) = (⟨k, by omega⟩ : Fin (s + 1)).succ := rfl
    rw [← Fin.lt_def, h1, h2, insertZero_succ, insertZero_succ, Fin.succAbove_lt_succAbove_iff]
    exact hp k (by omega)
  · intro p₁ _ p₂ _ h
    exact hbij.1 h
  · intro σ hσ
    obtain ⟨⟨a, τ⟩, rfl⟩ := hbij.2 σ
    refine ⟨⟨a, τ⟩, ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hσ ⊢
    intro k hk
    have hFk := hσ k (by omega)
    simp only [rk, show k + 2 < s + 2 by omega, show k + 1 < s + 2 by omega, dite_true] at hFk
    have h1 : (⟨k + 2, by omega⟩ : Fin (s + 2)) = (⟨k + 1, by omega⟩ : Fin (s + 1)).succ := rfl
    have h2 : (⟨k + 1, by omega⟩ : Fin (s + 2)) = (⟨k, by omega⟩ : Fin (s + 1)).succ := rfl
    rw [← Fin.lt_def, h1, h2, insertZero_succ, insertZero_succ,
      Fin.succAbove_lt_succAbove_iff] at hFk
    exact hFk

/-! Andre's recurrence: 2 * E (n + 1) = ∑ k ≤ n, C(n, k) * E k * E (n - k) for n ≥ 1 -/

noncomputable def combineAlt {n : ℕ} (k : Fin (n + 1)) (S : Finset (Fin n)) (hS : S.card = k.1)
    (τ₁ : Equiv.Perm (Fin k.1)) (τ₂ : Equiv.Perm (Fin (n - k.1))) :
    Equiv.Perm (Fin (n + 1)) :=
  let e₁ : Fin k.1 ≃o ↥S := S.orderIsoOfFin hS
  let hSc : Sᶜ.card = n - k.1 := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  let e₂ : Fin (n - k.1) ≃o ↥(Sᶜ) := Sᶜ.orderIsoOfFin hSc
  let f : Fin (n + 1) → Fin (n + 1) := fun i =>
    if h1 : i.1 < k.1 then
      Fin.castSucc (e₁ (Fin.rev (τ₁ ⟨k.1 - 1 - i.1, by omega⟩))).1
    else if h2 : i.1 = k.1 then
      Fin.last n
    else
      Fin.castSucc (e₂ (Fin.rev (τ₂ ⟨i.1 - k.1 - 1, by omega⟩))).1
  Equiv.ofBijective f (by
    rw [← Finite.injective_iff_bijective]
    intro i j hij
    dsimp only [f] at hij
    split_ifs at hij with hi1 hj1 hj2 hi2 hj1' hj2' hi2' hj1'' hj2''
    · have hval : (e₁ (Fin.rev (τ₁ ⟨k.1 - 1 - i.1, by omega⟩))).1 =
          (e₁ (Fin.rev (τ₁ ⟨k.1 - 1 - j.1, by omega⟩))).1 :=
        Fin.castSucc_injective n hij
      have hsub : e₁ (Fin.rev (τ₁ ⟨k.1 - 1 - i.1, by omega⟩)) =
          e₁ (Fin.rev (τ₁ ⟨k.1 - 1 - j.1, by omega⟩)) := Subtype.ext hval
      have hidx := τ₁.injective (Fin.rev_injective (e₁.injective hsub))
      have hnat : k.1 - 1 - i.1 = k.1 - 1 - j.1 := congrArg Fin.val hidx
      exact Fin.ext (by omega)
    · exact absurd hij (Fin.castSucc_ne_last _)
    · have hval : (e₁ (Fin.rev (τ₁ ⟨k.1 - 1 - i.1, by omega⟩))).1 =
          (e₂ (Fin.rev (τ₂ ⟨j.1 - k.1 - 1, by omega⟩))).1 :=
        Fin.castSucc_injective n hij
      have hmem1 := (e₁ (Fin.rev (τ₁ ⟨k.1 - 1 - i.1, by omega⟩))).2
      have hmem2 := (e₂ (Fin.rev (τ₂ ⟨j.1 - k.1 - 1, by omega⟩))).2
      rw [← hval, Finset.mem_compl] at hmem2
      exact absurd hmem1 hmem2
    · exact absurd hij.symm (Fin.castSucc_ne_last _)
    · exact Fin.ext (by omega)
    · exact absurd hij.symm (Fin.castSucc_ne_last _)
    · have hval : (e₂ (Fin.rev (τ₂ ⟨i.1 - k.1 - 1, by omega⟩))).1 =
          (e₁ (Fin.rev (τ₁ ⟨k.1 - 1 - j.1, by omega⟩))).1 :=
        Fin.castSucc_injective n hij
      have hmem1 := (e₁ (Fin.rev (τ₁ ⟨k.1 - 1 - j.1, by omega⟩))).2
      have hmem2 := (e₂ (Fin.rev (τ₂ ⟨i.1 - k.1 - 1, by omega⟩))).2
      rw [hval, Finset.mem_compl] at hmem2
      exact absurd hmem1 hmem2
    · exact absurd hij (Fin.castSucc_ne_last _)
    · have hval : (e₂ (Fin.rev (τ₂ ⟨i.1 - k.1 - 1, by omega⟩))).1 =
          (e₂ (Fin.rev (τ₂ ⟨j.1 - k.1 - 1, by omega⟩))).1 :=
        Fin.castSucc_injective n hij
      have hsub : e₂ (Fin.rev (τ₂ ⟨i.1 - k.1 - 1, by omega⟩)) =
          e₂ (Fin.rev (τ₂ ⟨j.1 - k.1 - 1, by omega⟩)) := Subtype.ext hval
      have hidx := τ₂.injective (Fin.rev_injective (e₂.injective hsub))
      have hnat : i.1 - k.1 - 1 = j.1 - k.1 - 1 := congrArg Fin.val hidx
      exact Fin.ext (by omega))

lemma combineAlt_alt {n : ℕ} (k : Fin (n + 1)) (S : Finset (Fin n)) (hS : S.card = k.1)
    (τ₁ : Equiv.Perm (Fin k.1)) (τ₂ : Equiv.Perm (Fin (n - k.1)))
    (h₁ : IsAlt τ₁) (h₂ : IsAlt τ₂) :
    (k.1 % 2 = 0 → IsAlt (combineAlt k S hS τ₁ τ₂)) ∧
    (k.1 % 2 = 1 → IsAltUp (combineAlt k S hS τ₁ τ₂)) := by
  have hmain : ∀ i (hi : i + 1 < n + 1),
      (combineAlt k S hS τ₁ τ₂ ⟨i + 1, hi⟩ < combineAlt k S hS τ₁ τ₂ ⟨i, by omega⟩ ↔
        (i + k.1) % 2 = 0) := by
    intro i hi
    unfold combineAlt
    simp only [Equiv.ofBijective_apply]
    by_cases hik : i + 1 < k.1
    · have hik' : i < k.1 := by omega
      simp only [hik, hik', dite_true, Fin.castSucc_lt_castSucc_iff]
      rw [Subtype.coe_lt_coe, OrderIso.lt_iff_lt, Fin.rev_lt_rev]
      have hidx : k.1 - 1 - i = (k.1 - 1 - (i + 1)) + 1 := by omega
      have hlt : (k.1 - 1 - (i + 1)) + 1 < k.1 := by omega
      have hτ := h₁ (k.1 - 1 - (i + 1)) hlt
      have heq : (⟨k.1 - 1 - i, by omega⟩ : Fin k.1) = ⟨(k.1 - 1 - (i + 1)) + 1, hlt⟩ :=
        Fin.ext hidx
      rw [heq, hτ]
      omega
    · by_cases hik2 : i + 1 = k.1
      · have hik' : i < k.1 := by omega
        simp only [hik, hik', hik2, lt_irrefl, dite_false, dite_true]
        have hnot : ¬ (Fin.last n < Fin.castSucc
            ((S.orderIsoOfFin hS) (Fin.rev (τ₁ ⟨k.1 - 1 - i, by omega⟩))).1) :=
          not_lt.mpr (Fin.le_last _)
        rw [iff_false_left hnot]
        omega
      · by_cases hik3 : i = k.1
        · have hik' : ¬ (i < k.1) := by omega
          simp only [hik, hik', hik2, dite_false]
          simp only [hik3, dite_true]
          rw [iff_true_left (Fin.castSucc_lt_last _)]
          omega
        · have hik' : ¬ (i < k.1) := by omega
          simp only [hik, hik', hik2, hik3, dite_false, Fin.castSucc_lt_castSucc_iff]
          rw [Subtype.coe_lt_coe, OrderIso.lt_iff_lt, Fin.rev_lt_rev]
          have hidx : i + 1 - k.1 - 1 = (i - k.1 - 1) + 1 := by omega
          have hlt : (i - k.1 - 1) + 1 < n - k.1 := by omega
          have hτ := h₂ (i - k.1 - 1) hlt
          have hne : τ₂ ⟨(i - k.1 - 1) + 1, hlt⟩ ≠ τ₂ ⟨i - k.1 - 1, by omega⟩ :=
            fun h => by have := τ₂.injective h; simp at this
          have heq : (⟨i + 1 - k.1 - 1, by omega⟩ : Fin (n - k.1)) =
              ⟨(i - k.1 - 1) + 1, hlt⟩ := Fin.ext hidx
          rw [heq]
          constructor
          · intro h
            have hnot : ¬ (τ₂ ⟨(i - k.1 - 1) + 1, hlt⟩ < τ₂ ⟨i - k.1 - 1, by omega⟩) :=
              not_lt_of_gt h
            have : (i - k.1 - 1) % 2 ≠ 0 := fun h0 => hnot (hτ.mpr h0)
            omega
          · intro h0
            have hnot : ¬ (τ₂ ⟨(i - k.1 - 1) + 1, hlt⟩ < τ₂ ⟨i - k.1 - 1, by omega⟩) := by
              intro h; have := hτ.mp h; omega
            exact lt_of_le_of_ne (le_of_not_gt hnot) hne.symm
  refine ⟨fun hk i hi => ?_, fun hk i hi => ?_⟩
  · rw [hmain i hi]; omega
  · rw [hmain i hi]; omega

lemma E_recurrence (n : ℕ) (hn : 1 ≤ n) :
    2 * E (n + 1) = ∑ k ∈ Finset.range (n + 1), n.choose k * E k * E (n - k) := by
  haveI : ∀ m, DecidablePred (@IsAlt m) := fun _ => Classical.decPred _
  haveI : ∀ m, DecidablePred (@IsAltUp m) := fun _ => Classical.decPred _
  have h2E : 2 * E (n + 1) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => IsAlt σ ∨ IsAltUp σ).card := by
    have hdisj : Disjoint
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => IsAlt σ)
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => IsAltUp σ) := by
      rw [Finset.disjoint_filter]
      intro σ _ h1 h2
      have h10 := h1 0 (by omega)
      have h20 := h2 0 (by omega)
      simp at h10 h20
      exact not_lt_of_ge h20 h10
    have hunion : (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => IsAlt σ ∨ IsAltUp σ) =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => IsAlt σ) ∪
        (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => IsAltUp σ) := by
      ext σ; simp
    rw [hunion, Finset.card_union_of_disjoint hdisj, two_mul]
    have hEcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => IsAlt σ).card = E (n + 1) := by
      unfold E; congr 1; ext; simp
    have hUcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) => IsAltUp σ).card = Eup (n + 1) := by
      unfold Eup; congr 1; ext; simp
    rw [hEcard, hUcard, Eup_eq_E]
  rw [h2E]
  let T := Σ (k : Fin (n + 1)),
    {S : Finset (Fin n) // S.card = k.1} ×
    {τ₁ : Equiv.Perm (Fin k.1) // IsAlt τ₁} ×
    {τ₂ : Equiv.Perm (Fin (n - k.1)) // IsAlt τ₂}
  have hcardT : Fintype.card T =
      ∑ k ∈ Finset.range (n + 1), n.choose k * E k * E (n - k) := by
    rw [Fintype.card_sigma, Fin.sum_univ_eq_sum_range
      (fun k => Fintype.card ({S : Finset (Fin n) // S.card = k} ×
        {τ₁ : Equiv.Perm (Fin k) // IsAlt τ₁} ×
        {τ₂ : Equiv.Perm (Fin (n - k)) // IsAlt τ₂}))]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Fintype.card_prod, Fintype.card_prod]
    have hS : Fintype.card {S : Finset (Fin n) // S.card = k} = n.choose k := by
      rw [Fintype.card_subtype]
      have hpow : (Finset.univ.filter fun S : Finset (Fin n) => S.card = k) =
          (Finset.univ : Finset (Fin n)).powersetCard k := by
        rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
      rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hE1 : Fintype.card {τ₁ : Equiv.Perm (Fin k) // IsAlt τ₁} = E k := by
      rw [Fintype.card_subtype]; unfold E; congr 1; ext; simp
    have hE2 : Fintype.card {τ₂ : Equiv.Perm (Fin (n - k)) // IsAlt τ₂} = E (n - k) := by
      rw [Fintype.card_subtype]; unfold E; congr 1; ext; simp
    rw [hS, hE1, hE2, mul_assoc]
  rw [← hcardT, ← Finset.card_univ]
  symm
  refine Finset.card_bij
    (fun (x : T) _ => combineAlt x.1 x.2.1.1 x.2.1.2 x.2.2.1.1 x.2.2.2.1) ?_ ?_ ?_
  · rintro ⟨k, ⟨S, hS⟩, ⟨τ₁, h₁⟩, ⟨τ₂, h₂⟩⟩ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hc := combineAlt_alt k S hS τ₁ τ₂ h₁ h₂
    by_cases hk : k.1 % 2 = 0
    · exact Or.inl (hc.1 hk)
    · exact Or.inr (hc.2 (by omega))
  · rintro ⟨k₁, ⟨S₁, hS₁⟩, ⟨τ₁, h₁⟩, ⟨τ₂, h₂⟩⟩ _ ⟨k₂, ⟨S₂, hS₂⟩, ⟨τ₁', h₁'⟩, ⟨τ₂', h₂'⟩⟩ _ h
    have hk : k₁ = k₂ := by
      have hv1 : combineAlt k₁ S₁ hS₁ τ₁ τ₂ k₁ = Fin.last n := by
        simp [combineAlt]
      have hv2 : combineAlt k₂ S₂ hS₂ τ₁' τ₂' k₂ = Fin.last n := by
        simp [combineAlt]
      rw [h] at hv1
      exact (combineAlt k₂ S₂ hS₂ τ₁' τ₂').injective (hv1.trans hv2.symm)
    subst hk
    have hSet : S₁ = S₂ := by
      ext x
      constructor
      · intro hx
        let j := (S₁.orderIsoOfFin hS₁).symm ⟨x, hx⟩
        let idx : Fin (n + 1) := ⟨k₁.1 - 1 - (τ₁.symm (Fin.rev j)).1, by omega⟩
        have hidx : idx.1 < k₁.1 := by dsimp only [idx]; omega
        have heval := congrArg (fun σ => σ idx) h
        simp only [combineAlt, Equiv.ofBijective_apply, hidx, dite_true] at heval
        have hval := Fin.castSucc_injective n heval
        have h1eq : k₁.1 - 1 - idx.1 = (τ₁.symm (Fin.rev j)).1 := by dsimp only [idx]; omega
        have hfin : (⟨k₁.1 - 1 - idx.1, by dsimp only [idx]; omega⟩ : Fin k₁.1) = τ₁.symm (Fin.rev j) :=
          Fin.ext h1eq
        rw [hfin, Equiv.apply_symm_apply, Fin.rev_rev, OrderIso.apply_symm_apply] at hval
        dsimp only at hval
        rw [hval]
        exact ((S₂.orderIsoOfFin hS₂) _).2
      · intro hx
        let j := (S₂.orderIsoOfFin hS₂).symm ⟨x, hx⟩
        let idx : Fin (n + 1) := ⟨k₁.1 - 1 - (τ₁'.symm (Fin.rev j)).1, by omega⟩
        have hidx : idx.1 < k₁.1 := by dsimp only [idx]; omega
        have heval := congrArg (fun σ => σ idx) h.symm
        simp only [combineAlt, Equiv.ofBijective_apply, hidx, dite_true] at heval
        have hval := Fin.castSucc_injective n heval
        have h1eq : k₁.1 - 1 - idx.1 = (τ₁'.symm (Fin.rev j)).1 := by dsimp only [idx]; omega
        have hfin : (⟨k₁.1 - 1 - idx.1, by dsimp only [idx]; omega⟩ : Fin k₁.1) = τ₁'.symm (Fin.rev j) :=
          Fin.ext h1eq
        rw [hfin, Equiv.apply_symm_apply, Fin.rev_rev, OrderIso.apply_symm_apply] at hval
        dsimp only at hval
        rw [hval]
        exact ((S₁.orderIsoOfFin hS₁) _).2
    subst hSet
    have hτ₁ : τ₁ = τ₁' := by
      ext m
      let idx : Fin (n + 1) := ⟨k₁.1 - 1 - m.1, by omega⟩
      have hidx : idx.1 < k₁.1 := by dsimp only [idx]; omega
      have heval := congrArg (fun σ => σ idx) h
      simp only [combineAlt, Equiv.ofBijective_apply, hidx, dite_true] at heval
      have hval := Fin.castSucc_injective n heval
      have hfin : (⟨k₁.1 - 1 - idx.1, by dsimp only [idx]; omega⟩ : Fin k₁.1) = m :=
        Fin.ext (by dsimp only [idx]; omega)
      rw [hfin] at hval
      exact congrArg Fin.val (Fin.rev_injective ((S₁.orderIsoOfFin hS₁).injective (Subtype.ext hval)))
    have hτ₂ : τ₂ = τ₂' := by
      ext m
      let idx : Fin (n + 1) := ⟨k₁.1 + 1 + m.1, by omega⟩
      have hidx1 : ¬ (idx.1 < k₁.1) := by dsimp only [idx]; omega
      have hidx2 : ¬ (idx.1 = k₁.1) := by dsimp only [idx]; omega
      have heval : combineAlt k₁ S₁ hS₁ τ₁ τ₂ idx = combineAlt k₁ S₁ hS₁ τ₁' τ₂' idx :=
        congrArg (fun σ => σ idx) h
      unfold combineAlt at heval
      simp only [Equiv.ofBijective_apply] at heval
      rw [dif_neg hidx1, dif_neg hidx1, dif_neg hidx2, dif_neg hidx2] at heval
      have hval := Fin.castSucc_injective n heval
      have hfin : (⟨idx.1 - k₁.1 - 1, by dsimp only [idx]; omega⟩ : Fin (n - k₁.1)) = m :=
        Fin.ext (by dsimp only [idx]; omega)
      rw [hfin] at hval
      exact congrArg Fin.val (Fin.rev_injective ((S₁ᶜ.orderIsoOfFin _).injective (Subtype.ext hval)))
    subst hτ₁; subst hτ₂; rfl
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    let k : Fin (n + 1) := σ.symm (Fin.last n)
    have hσk : σ k = Fin.last n := σ.apply_symm_apply _
    have hne_last : ∀ i : Fin (n + 1), i ≠ k → (σ i).1 < n := by
      intro i hi
      have hne : σ i ≠ Fin.last n := fun h => hi (σ.injective (h.trans hσk.symm))
      exact lt_of_le_of_ne (Nat.le_of_lt_succ (σ i).2) (fun h => hne (Fin.ext h))
    let fL : Fin k.1 → Fin n := fun i =>
      ⟨(σ ⟨i.1, by omega⟩).1,
        hne_last ⟨i.1, by omega⟩ (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)⟩
    have hfL_inj : Function.Injective fL := by
      intro a b hab
      have hval : (fL a).1 = (fL b).1 := congrArg Fin.val hab
      have hσeq : σ ⟨a.1, by omega⟩ = σ ⟨b.1, by omega⟩ := Fin.ext hval
      have h := congrArg Fin.val (σ.injective hσeq)
      dsimp only at h
      exact Fin.ext h
    let S : Finset (Fin n) := Finset.univ.image fL
    have hS : S.card = k.1 := by
      rw [Finset.card_image_of_injective _ hfL_inj, Finset.card_univ, Fintype.card_fin]
    have hSc : Sᶜ.card = n - k.1 := by
      rw [Finset.card_compl, Fintype.card_fin, hS]
    let e₁ : Fin k.1 ≃o ↥S := S.orderIsoOfFin hS
    let e₂ : Fin (n - k.1) ≃o ↥(Sᶜ) := Sᶜ.orderIsoOfFin hSc
    let g₁ : Fin k.1 → Fin k.1 := fun j =>
      Fin.rev (e₁.symm ⟨fL ⟨k.1 - 1 - j.1, by omega⟩, Finset.mem_image_of_mem fL (Finset.mem_univ _)⟩)
    have hg₁_inj : Function.Injective g₁ := by
      intro a b hab
      have h1 := e₁.symm.injective (Fin.rev_injective hab)
      have h2 := hfL_inj (congrArg Subtype.val h1)
      have h3 : k.1 - 1 - a.1 = k.1 - 1 - b.1 := congrArg Fin.val h2
      exact Fin.ext (by omega)
    let τ₁ : Equiv.Perm (Fin k.1) := Equiv.ofBijective g₁ (Finite.injective_iff_bijective.mp hg₁_inj)
    let fR : Fin (n - k.1) → Fin n := fun j =>
      ⟨(σ ⟨k.1 + 1 + j.1, by omega⟩).1,
        hne_last ⟨k.1 + 1 + j.1, by omega⟩
          (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)⟩
    have hfR_mem : ∀ j : Fin (n - k.1), fR j ∈ Sᶜ := by
      intro j
      rw [Finset.mem_compl]
      intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      have hval : (fL i).1 = (fR j).1 := congrArg Fin.val hi
      have hσeq : σ ⟨i.1, by omega⟩ = σ ⟨k.1 + 1 + j.1, by omega⟩ := Fin.ext hval
      have h := congrArg Fin.val (σ.injective hσeq)
      dsimp only at h
      omega
    have hfR_inj : Function.Injective fR := by
      intro a b hab
      have hval : (fR a).1 = (fR b).1 := congrArg Fin.val hab
      have hσeq : σ ⟨k.1 + 1 + a.1, by omega⟩ = σ ⟨k.1 + 1 + b.1, by omega⟩ := Fin.ext hval
      have h := congrArg Fin.val (σ.injective hσeq)
      dsimp only at h
      exact Fin.ext (by omega)
    let g₂ : Fin (n - k.1) → Fin (n - k.1) := fun j =>
      Fin.rev (e₂.symm ⟨fR j, hfR_mem j⟩)
    have hg₂_inj : Function.Injective g₂ := by
      intro a b hab
      have h1 := e₂.symm.injective (Fin.rev_injective hab)
      exact hfR_inj (congrArg Subtype.val h1)
    let τ₂ : Equiv.Perm (Fin (n - k.1)) :=
      Equiv.ofBijective g₂ (Finite.injective_iff_bijective.mp hg₂_inj)
    have hk_par : ∀ i (hi : i + 1 < n + 1),
        (σ ⟨i + 1, hi⟩ < σ ⟨i, by omega⟩ ↔ (i + k.1) % 2 = 0) := by
      rcases hσ with hA | hU
      · have hk0 : k.1 % 2 = 0 := by
          by_cases hkz : k.1 = 0
          · omega
          · have hlt : k.1 - 1 + 1 < n + 1 := by omega
            have hA' := hA (k.1 - 1) hlt
            have heq : (⟨k.1 - 1 + 1, hlt⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp only; omega)
            rw [heq, hσk] at hA'
            have hnot : ¬ (Fin.last n < σ ⟨k.1 - 1, by omega⟩) := not_lt.mpr (Fin.le_last _)
            have : (k.1 - 1) % 2 ≠ 0 := fun h => hnot (hA'.mpr h)
            omega
        intro i hi; rw [hA i hi]; omega
      · have hk1 : k.1 % 2 = 1 := by
          by_cases hkz : k.1 = 0
          · have hU0 := hU 0 (by omega)
            have heq : (⟨0, by omega⟩ : Fin (n + 1)) = k := Fin.ext hkz.symm
            rw [heq, hσk] at hU0
            have hlt : σ ⟨0 + 1, by omega⟩ < Fin.last n :=
              Fin.lt_def.mpr (hne_last ⟨0 + 1, by omega⟩
                (by intro h; have := congrArg Fin.val h; dsimp only at this; omega))
            have := hU0.mp hlt; omega
          · have hlt : k.1 - 1 + 1 < n + 1 := by omega
            have hU' := hU (k.1 - 1) hlt
            have heq : (⟨k.1 - 1 + 1, hlt⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp only; omega)
            rw [heq, hσk] at hU'
            have hnot : ¬ (Fin.last n < σ ⟨k.1 - 1, by omega⟩) := not_lt.mpr (Fin.le_last _)
            have : (k.1 - 1) % 2 ≠ 1 := fun h => hnot (hU'.mpr h)
            omega
        intro i hi; rw [hU i hi]; omega
    have hτ₁_alt : IsAlt τ₁ := by
      intro j hj
      show g₁ ⟨j + 1, hj⟩ < g₁ ⟨j, by omega⟩ ↔ j % 2 = 0
      dsimp only [g₁]
      rw [Fin.rev_lt_rev, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
      simp only [fL, Fin.lt_def]
      have hidx : (k.1 - 1 - (j + 1)) + 1 = k.1 - 1 - j := by omega
      have hlt : (k.1 - 1 - (j + 1)) + 1 < n + 1 := by omega
      have hp := hk_par (k.1 - 1 - (j + 1)) hlt
      rw [Fin.lt_def] at hp
      have heq : (⟨k.1 - 1 - j, by omega⟩ : Fin (n + 1)) = ⟨(k.1 - 1 - (j + 1)) + 1, hlt⟩ :=
        Fin.ext hidx.symm
      rw [heq, hp]
      omega
    have hτ₂_alt : IsAlt τ₂ := by
      intro j hj
      show g₂ ⟨j + 1, hj⟩ < g₂ ⟨j, by omega⟩ ↔ j % 2 = 0
      dsimp only [g₂]
      rw [Fin.rev_lt_rev, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
      simp only [fR, Fin.lt_def]
      have hlt : (k.1 + 1 + j) + 1 < n + 1 := by omega
      have hp := hk_par (k.1 + 1 + j) hlt
      have hne : σ ⟨(k.1 + 1 + j) + 1, hlt⟩ ≠ σ ⟨k.1 + 1 + j, by omega⟩ :=
        fun h => by have := σ.injective h; simp at this
      have heq : (⟨k.1 + 1 + (j + 1), by omega⟩ : Fin (n + 1)) = ⟨(k.1 + 1 + j) + 1, hlt⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq, ← Fin.lt_def]
      constructor
      · intro h
        have hnot : ¬ (σ ⟨(k.1 + 1 + j) + 1, hlt⟩ < σ ⟨k.1 + 1 + j, by omega⟩) := not_lt_of_gt h
        have : (k.1 + 1 + j + k.1) % 2 ≠ 0 := fun h0 => hnot (hp.mpr h0)
        omega
      · intro h0
        have hnot : ¬ (σ ⟨(k.1 + 1 + j) + 1, hlt⟩ < σ ⟨k.1 + 1 + j, by omega⟩) := by
          intro h; have := hp.mp h; omega
        exact lt_of_le_of_ne (le_of_not_gt hnot) hne.symm
    refine ⟨⟨k, ⟨S, hS⟩, ⟨τ₁, hτ₁_alt⟩, ⟨τ₂, hτ₂_alt⟩⟩, Finset.mem_univ _, ?_⟩
    ext i
    simp only [combineAlt, Equiv.ofBijective_apply]
    split_ifs with hi1 hi2
    · change (e₁ (Fin.rev (g₁ ⟨k.1 - 1 - i.1, by omega⟩))).1.1 = (σ i).1
      dsimp only [g₁]
      rw [Fin.rev_rev, OrderIso.apply_symm_apply]
      have : (⟨k.1 - 1 - (k.1 - 1 - i.1), by omega⟩ : Fin (n + 1)) = i :=
        Fin.ext (by dsimp only; omega)
      simp only [fL, this]
    · have : i = k := Fin.ext hi2
      rw [this, hσk]
    · change (e₂ (Fin.rev (g₂ ⟨i.1 - k.1 - 1, by omega⟩))).1.1 = (σ i).1
      dsimp only [g₂]
      rw [Fin.rev_rev, OrderIso.apply_symm_apply]
      have : (⟨k.1 + 1 + (i.1 - k.1 - 1), by omega⟩ : Fin (n + 1)) = i :=
        Fin.ext (by dsimp only; omega)
      simp only [fR, this]

lemma E_pos (n : ℕ) : 0 < E n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [E_zero]; exact Nat.one_pos
    · rw [E_one]; exact Nat.one_pos
    · have hrec := E_recurrence (m + 1) (by omega)
      have hterm : 0 < (m + 1).choose 0 * E 0 * E (m + 1 - 0) := by
        simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, E_zero]
        exact ih (m + 1) (by omega)
      have hle : (m + 1).choose 0 * E 0 * E (m + 1 - 0) ≤
          ∑ k ∈ Finset.range (m + 2), (m + 1).choose k * E k * E (m + 1 - k) :=
        Finset.single_le_sum (f := fun k => (m + 1).choose k * E k * E (m + 1 - k))
          (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.zero_lt_succ (m + 1)))
      have hpos : 0 < 2 * E (m + 2) := by
        rw [hrec]
        exact lt_of_lt_of_le hterm hle
      exact Nat.pos_of_mul_pos_left hpos

/-! Part 2: Formal power series identities over ℂ -/

noncomputable def F_ps : PowerSeries ℂ :=
  PowerSeries.mk fun n => (E n : ℂ) / (n.factorial : ℂ)

noncomputable def C_ps : PowerSeries ℂ :=
  PowerSeries.C (1 / 2 : ℂ) *
    (PowerSeries.rescale Complex.I (PowerSeries.exp ℂ) +
     PowerSeries.rescale (-Complex.I) (PowerSeries.exp ℂ))

noncomputable def Sn_ps : PowerSeries ℂ :=
  PowerSeries.C (-Complex.I / 2 : ℂ) *
    (PowerSeries.rescale Complex.I (PowerSeries.exp ℂ) -
     PowerSeries.rescale (-Complex.I) (PowerSeries.exp ℂ))

lemma derivative_rescale_exp (a : ℂ) :
    PowerSeries.derivative ℂ (PowerSeries.rescale a (PowerSeries.exp ℂ)) =
      PowerSeries.C a * PowerSeries.rescale a (PowerSeries.exp ℂ) := by
  ext n
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    PowerSeries.coeff_C_mul, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [pow_succ]
  push_cast
  field_simp

lemma derivative_C_ps : PowerSeries.derivative ℂ C_ps = -Sn_ps := by
  unfold C_ps Sn_ps
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero,
    map_add, derivative_rescale_exp, derivative_rescale_exp]
  have h1 : PowerSeries.C (1 / 2 : ℂ) * (PowerSeries.C Complex.I *
      PowerSeries.rescale Complex.I (PowerSeries.exp ℂ) +
      PowerSeries.C (-Complex.I) * PowerSeries.rescale (-Complex.I) (PowerSeries.exp ℂ)) =
      -(PowerSeries.C (-Complex.I / 2 : ℂ) *
        (PowerSeries.rescale Complex.I (PowerSeries.exp ℂ) -
         PowerSeries.rescale (-Complex.I) (PowerSeries.exp ℂ))) := by
    simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul]
    have ha : (1 / 2 : ℂ) * Complex.I = -(-Complex.I / 2) := by ring
    have hb : (1 / 2 : ℂ) * -Complex.I = -Complex.I / 2 := by ring
    rw [ha, hb, map_neg]
    ring
  simpa [mul_assoc] using h1

lemma derivative_Sn_ps : PowerSeries.derivative ℂ Sn_ps = C_ps := by
  unfold C_ps Sn_ps
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_C, mul_zero, add_zero,
    map_sub, derivative_rescale_exp, derivative_rescale_exp]
  simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul]
  have ha : (-Complex.I / 2 : ℂ) * Complex.I = 1 / 2 := by
    have := Complex.I_sq; linear_combination -this / 2
  have hb : (-Complex.I / 2 : ℂ) * -Complex.I = -(1 / 2) := by
    have := Complex.I_sq; linear_combination this / 2
  rw [ha, hb, map_neg]
  ring

lemma C_ps_sq_add_Sn_ps_sq : C_ps ^ 2 + Sn_ps ^ 2 = 1 := by
  unfold C_ps Sn_ps
  set e1 := PowerSeries.rescale Complex.I (PowerSeries.exp ℂ)
  set e2 := PowerSeries.rescale (-Complex.I) (PowerSeries.exp ℂ)
  have he12 : e1 * e2 = 1 := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel, PowerSeries.rescale_zero]
    simp
  have hsq1 : (PowerSeries.C (1 / 2 : ℂ)) ^ 2 = PowerSeries.C (1 / 4 : ℂ) := by
    rw [← map_pow]; norm_num
  have hsq2 : (PowerSeries.C (-Complex.I / 2 : ℂ)) ^ 2 = PowerSeries.C (-1 / 4 : ℂ) := by
    rw [← map_pow]
    congr 1
    have := Complex.I_sq
    linear_combination this / 4
  calc C_ps ^ 2 + Sn_ps ^ 2
      = PowerSeries.C (1 / 4 : ℂ) * (e1 + e2) ^ 2 +
        PowerSeries.C (-1 / 4 : ℂ) * (e1 - e2) ^ 2 := by
          unfold C_ps Sn_ps
          rw [mul_pow, mul_pow, hsq1, hsq2]
    _ = PowerSeries.C (1 / 4 : ℂ) * (e1 ^ 2 + 2 * (e1 * e2) + e2 ^ 2) +
        PowerSeries.C (-1 / 4 : ℂ) * (e1 ^ 2 - 2 * (e1 * e2) + e2 ^ 2) := by ring
    _ = PowerSeries.C (1 / 4 : ℂ) * (e1 ^ 2 + 2 * 1 + e2 ^ 2) +
        PowerSeries.C (-1 / 4 : ℂ) * (e1 ^ 2 - 2 * 1 + e2 ^ 2) := by rw [he12]
    _ = (PowerSeries.C (1 / 4 : ℂ) + PowerSeries.C (-1 / 4 : ℂ)) * (e1 ^ 2 + e2 ^ 2) +
        (PowerSeries.C (1 / 4 : ℂ) - PowerSeries.C (-1 / 4 : ℂ)) * 2 := by ring
    _ = PowerSeries.C (1 / 4 + (-1 / 4) : ℂ) * (e1 ^ 2 + e2 ^ 2) +
        PowerSeries.C (1 / 4 - (-1 / 4) : ℂ) * PowerSeries.C (2 : ℂ) := by
          rw [← map_add, ← map_sub, map_ofNat]
    _ = 1 := by
          rw [← map_mul]; norm_num

lemma constantCoeff_C_ps : PowerSeries.constantCoeff C_ps = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  unfold C_ps
  simp only [PowerSeries.coeff_C_mul, map_add, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one, map_one]
  norm_num

lemma constantCoeff_Sn_ps : PowerSeries.constantCoeff Sn_ps = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  unfold Sn_ps
  simp only [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one, map_one, sub_self, mul_zero]

lemma F_ps_ode : 2 * PowerSeries.derivative ℂ F_ps = 1 + F_ps ^ 2 := by
  ext n
  rw [show (2 : PowerSeries ℂ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
    PowerSeries.coeff_C_mul]
  simp only [map_add, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    sq, F_ps, PowerSeries.coeff_mk, PowerSeries.coeff_one,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rcases n with _ | m
  · simp [E_zero, E_one]; norm_num
  · simp only [Nat.succ_ne_zero, ite_false, zero_add]
    have hrec := E_recurrence (m + 1) (by omega)
    have hrecC : (2 : ℂ) * (E (m + 2) : ℂ) =
        ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℂ) * (E k : ℂ) * (E (m + 1 - k) : ℂ) := by
      exact_mod_cast hrec
    have hfac : ((m + 2).factorial : ℂ) = ((m + 1 : ℕ) + 1 : ℂ) * ((m + 1).factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_ne : ((m + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m + 1)
    have hsucc_ne : ((m + 1 : ℕ) + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
    have hLHS : (2 : ℂ) * ((E (m + 1 + 1) : ℂ) / ((m + 1 + 1).factorial : ℂ) * ((m + 1 : ℕ) + 1)) =
        (2 * (E (m + 2) : ℂ)) / ((m + 1).factorial : ℂ) := by
      rw [show m + 1 + 1 = m + 2 by omega, hfac]
      field_simp
    have hRHS : ∑ k ∈ Finset.range (m + 2),
          ((E k : ℂ) / (k.factorial : ℂ)) * ((E (m + 1 - k) : ℂ) / ((m + 1 - k).factorial : ℂ)) =
        (∑ k ∈ Finset.range (m + 2),
          ((m + 1).choose k : ℂ) * (E k : ℂ) * (E (m + 1 - k) : ℂ)) / ((m + 1).factorial : ℂ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkle : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hch : ((m + 1).choose k : ℂ) * (k.factorial : ℂ) * ((m + 1 - k).factorial : ℂ) =
          ((m + 1).factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkle
      have hk_ne : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      have hmk_ne : ((m + 1 - k).factorial : ℂ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero (m + 1 - k)
      field_simp
      linear_combination (E k : ℂ) * (E (m + 1 - k) : ℂ) * hch.symm
    change (2 : ℂ) * ((E (m + 1 + 1) : ℂ) / ((m + 1 + 1).factorial : ℂ) * ((m + 1 : ℕ) + 1)) = _
    rw [hLHS, hRHS, hrecC]

lemma ode_unique {f g : PowerSeries ℂ}
    (hf : 2 * PowerSeries.derivative ℂ f = 1 + f ^ 2)
    (hg : 2 * PowerSeries.derivative ℂ g = 1 + g ^ 2)
    (hc : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) : f = g := by
  ext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | m
    · simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hc
    · have h1 := congrArg (PowerSeries.coeff m) hf
      have h2 := congrArg (PowerSeries.coeff m) hg
      rw [show (2 : PowerSeries ℂ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
        PowerSeries.coeff_C_mul] at h1 h2
      simp only [map_add, PowerSeries.coeff_derivative,
        sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1 h2
      have hsum : (∑ k ∈ Finset.range (m + 1), PowerSeries.coeff k f * PowerSeries.coeff (m - k) f) =
          (∑ k ∈ Finset.range (m + 1), PowerSeries.coeff k g * PowerSeries.coeff (m - k) g) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hlt1 : k < m + 1 := Finset.mem_range.mp hk
        have hlt2 : m - k < m + 1 := by omega
        rw [ih k hlt1, ih (m - k) hlt2]
      have heq : (PowerSeries.coeff (m + 1) f) * ((m : ℂ) + 1) * 2 =
          (PowerSeries.coeff (m + 1) g) * ((m : ℂ) + 1) * 2 := by
        linear_combination h1 - h2 + hsum
      have hne : ((m : ℂ) + 1) * 2 ≠ 0 := by
        have : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        exact mul_ne_zero this two_ne_zero
      exact mul_right_cancel₀ hne (by linear_combination heq)

lemma F_ps_mul_C_ps : F_ps * C_ps = 1 + Sn_ps := by
  have hunit : IsUnit C_ps := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_C_ps]; exact isUnit_one)
  obtain ⟨u, hu⟩ := hunit
  let G : PowerSeries ℂ := (1 + Sn_ps) * (u⁻¹ : (PowerSeries ℂ)ˣ)
  have hGC : G * C_ps = 1 + Sn_ps := by
    simp [G, ← hu, mul_assoc]
  have hG_ode : 2 * PowerSeries.derivative ℂ G = 1 + G ^ 2 := by
    have hd := congrArg (PowerSeries.derivative ℂ) hGC
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.map_one_eq_zero,
      zero_add, derivative_C_ps, derivative_Sn_ps] at hd
    have hmul : 2 * PowerSeries.derivative ℂ G * C_ps ^ 2 = (1 + G ^ 2) * C_ps ^ 2 := by
      have hsq := C_ps_sq_add_Sn_ps_sq
      calc 2 * PowerSeries.derivative ℂ G * C_ps ^ 2
          = 2 * (PowerSeries.derivative ℂ G * C_ps) * C_ps := by ring
        _ = 2 * (C_ps + G * Sn_ps) * C_ps := by
            have : PowerSeries.derivative ℂ G * C_ps = C_ps + G * Sn_ps := by
              linear_combination hd
            rw [this]
        _ = 2 * C_ps ^ 2 + 2 * (G * C_ps) * Sn_ps := by ring
        _ = 2 * C_ps ^ 2 + 2 * (1 + Sn_ps) * Sn_ps := by rw [hGC]
        _ = C_ps ^ 2 + (C_ps ^ 2 + Sn_ps ^ 2) + 2 * Sn_ps + Sn_ps ^ 2 := by ring
        _ = C_ps ^ 2 + (1 + Sn_ps) ^ 2 := by rw [hsq]; ring
        _ = C_ps ^ 2 + (G * C_ps) ^ 2 := by rw [hGC]
        _ = (1 + G ^ 2) * C_ps ^ 2 := by ring
    have hCne : C_ps ^ 2 ≠ 0 := pow_ne_zero 2 (by rw [← hu]; exact u.ne_zero)
    exact mul_right_cancel₀ hCne hmul
  have hGc : PowerSeries.constantCoeff G = 1 := by
    have := congrArg PowerSeries.constantCoeff hGC
    simp only [map_mul, map_add, map_one, constantCoeff_C_ps, constantCoeff_Sn_ps,
      mul_one, add_zero] at this
    exact this
  have hFc : PowerSeries.constantCoeff F_ps = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [F_ps, E_zero]
  have hFG : F_ps = G := ode_unique F_ps_ode hG_ode (hFc.trans hGc.symm)
  rw [hFG, hGC]

lemma coeff_evalNegHom_ps (n : ℕ) (f : PowerSeries ℂ) :
    PowerSeries.coeff n (PowerSeries.evalNegHom f) = (-1 : ℂ) ^ n * PowerSeries.coeff n f := by
  simp [PowerSeries.evalNegHom, PowerSeries.coeff_rescale]

lemma evalNegHom_C_apply (a : ℂ) :
    PowerSeries.evalNegHom (PowerSeries.C a) = PowerSeries.C a := by
  ext n
  cases n <;> simp [PowerSeries.evalNegHom, PowerSeries.coeff_rescale]

lemma evalNegHom_rescale (a : ℂ) (f : PowerSeries ℂ) :
    PowerSeries.evalNegHom (PowerSeries.rescale a f) = PowerSeries.rescale (-a) f := by
  ext n
  rw [coeff_evalNegHom_ps, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    ← mul_assoc, ← mul_pow, show (-1 : ℂ) * a = -a by ring]

lemma evalNegHom_C_ps : PowerSeries.evalNegHom C_ps = C_ps := by
  unfold C_ps
  simp only [map_mul, map_add, evalNegHom_C_apply, evalNegHom_rescale, neg_neg]
  ring

lemma evalNegHom_Sn_ps : PowerSeries.evalNegHom Sn_ps = -Sn_ps := by
  unfold Sn_ps
  simp only [map_mul, map_sub, evalNegHom_C_apply, evalNegHom_rescale, neg_neg]
  ring

lemma F_ps_even_mul_C_ps : (F_ps + PowerSeries.evalNegHom F_ps) * C_ps = 2 := by
  have h1 := F_ps_mul_C_ps
  have h2 := congrArg PowerSeries.evalNegHom h1
  simp only [map_mul, map_add, map_one, evalNegHom_C_ps, evalNegHom_Sn_ps] at h2
  linear_combination h1 + h2

lemma F_ps_odd_mul_C_ps : (F_ps - PowerSeries.evalNegHom F_ps) * C_ps = 2 * Sn_ps := by
  have h1 := F_ps_mul_C_ps
  have h2 := congrArg PowerSeries.evalNegHom h1
  simp only [map_mul, map_add, map_one, evalNegHom_C_ps, evalNegHom_Sn_ps] at h2
  linear_combination h1 - h2

noncomputable def B0_ps : PowerSeries ℂ :=
  bernoulli'PowerSeries ℂ - PowerSeries.X

lemma coeff_B0_ps (n : ℕ) :
    PowerSeries.coeff n B0_ps = (_root_.bernoulli n : ℂ) / (n.factorial : ℂ) := by
  unfold B0_ps bernoulli'PowerSeries
  simp only [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_X, eq_ratCast, Rat.cast_div,
    Rat.cast_natCast]
  by_cases h1 : n = 1
  · subst h1
    simp [_root_.bernoulli_one, bernoulli'_one]
    norm_num
  · rw [if_neg h1, sub_zero, bernoulli_eq_bernoulli'_of_ne_one h1]

lemma B0_ps_mul_exp_sub_one : B0_ps * (PowerSeries.exp ℂ - 1) = PowerSeries.X := by
  have h := bernoulli'PowerSeries_mul_exp_sub_one (A := ℂ)
  unfold B0_ps
  linear_combination h

lemma rescale_exp_sub_one_ne_zero {a : ℂ} (ha : a ≠ 0) :
    PowerSeries.rescale a (PowerSeries.exp ℂ) - 1 ≠ 0 := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp only [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_one,
    Nat.one_ne_zero, ite_false, sub_zero, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
    map_one, mul_one, map_zero] at h1
  exact ha h1

lemma C_ps_ne_zero : C_ps ≠ 0 := by
  intro h
  have := congrArg PowerSeries.constantCoeff h
  rw [constantCoeff_C_ps, map_zero] at this
  exact one_ne_zero this

lemma rescale_rescale_ps (a b : ℂ) (f : PowerSeries ℂ) :
    PowerSeries.rescale a (PowerSeries.rescale b f) = PowerSeries.rescale (a * b) f := by
  ext n
  simp only [PowerSeries.coeff_rescale, mul_pow]
  ring

lemma E_odd_eq_bernoulli (k : ℕ) (hk : 1 ≤ k) :
    (E (2 * k - 1) : ℝ) / ((2 * k - 1).factorial : ℝ) =
      (-1 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (2 * k) - 1) * (2 : ℝ) ^ (2 * k) *
        (_root_.bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) := by
  have h1 : PowerSeries.rescale (2 * Complex.I) B0_ps *
      (PowerSeries.rescale (2 * Complex.I) (PowerSeries.exp ℂ) - 1) =
      PowerSeries.C (2 * Complex.I) * PowerSeries.X := by
    have := congrArg (PowerSeries.rescale (2 * Complex.I)) B0_ps_mul_exp_sub_one
    simpa [map_mul, map_sub, map_one, PowerSeries.rescale_X] using this
  have h2 : PowerSeries.rescale (4 * Complex.I) B0_ps *
      (PowerSeries.rescale (4 * Complex.I) (PowerSeries.exp ℂ) - 1) =
      PowerSeries.C (4 * Complex.I) * PowerSeries.X := by
    have := congrArg (PowerSeries.rescale (4 * Complex.I)) B0_ps_mul_exp_sub_one
    simpa [map_mul, map_sub, map_one, PowerSeries.rescale_X] using this
  have hfac : PowerSeries.rescale (4 * Complex.I) (PowerSeries.exp ℂ) - 1 =
      (PowerSeries.rescale (2 * Complex.I) (PowerSeries.exp ℂ) - 1) *
      (PowerSeries.rescale (2 * Complex.I) (PowerSeries.exp ℂ) + 1) := by
    have he : PowerSeries.rescale (2 * Complex.I) (PowerSeries.exp ℂ) *
        PowerSeries.rescale (2 * Complex.I) (PowerSeries.exp ℂ) =
        PowerSeries.rescale (4 * Complex.I) (PowerSeries.exp ℂ) := by
      rw [PowerSeries.exp_mul_exp_eq_exp_add]
      congr 1; ring
    linear_combination -he
  have h3 : (PowerSeries.rescale (2 * Complex.I) B0_ps -
      PowerSeries.rescale (4 * Complex.I) B0_ps) *
      (PowerSeries.rescale (2 * Complex.I) (PowerSeries.exp ℂ) + 1) =
      PowerSeries.C (2 * Complex.I) * PowerSeries.X := by
    have hne := rescale_exp_sub_one_ne_zero (a := 2 * Complex.I) (by simp)
    apply mul_right_cancel₀ hne
    have hC4 : PowerSeries.C (4 * Complex.I) = PowerSeries.C (2 * Complex.I) * 2 := by
      rw [show (4 * Complex.I : ℂ) = 2 * Complex.I * 2 by ring, map_mul, map_ofNat]
    linear_combination (PowerSeries.rescale (2 * Complex.I) (PowerSeries.exp ℂ) + 1) * h1 -
      h2 + PowerSeries.rescale (4 * Complex.I) B0_ps * hfac - PowerSeries.X * hC4
  have h4 : (PowerSeries.rescale (2 * Complex.I) (PowerSeries.exp ℂ) + 1) *
      PowerSeries.rescale (-Complex.I) (PowerSeries.exp ℂ) = 2 * C_ps := by
    unfold C_ps
    rw [add_mul, one_mul, PowerSeries.exp_mul_exp_eq_exp_add]
    rw [show 2 * Complex.I + -Complex.I = Complex.I by ring]
    have h2half : (2 : PowerSeries ℂ) * PowerSeries.C (1 / 2 : ℂ) = 1 := by
      rw [show (2 : PowerSeries ℂ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
        ← map_mul]; norm_num
    rw [← mul_assoc, h2half, one_mul]
  have h5 : PowerSeries.rescale (-Complex.I) (PowerSeries.exp ℂ) =
      C_ps - PowerSeries.C Complex.I * Sn_ps := by
    unfold C_ps Sn_ps
    simp only [mul_add, mul_sub, ← mul_assoc, ← map_mul]
    have ha : (1 / 2 : ℂ) - Complex.I * (-Complex.I / 2) = 0 := by
      have := Complex.I_sq; linear_combination this / 2
    have hb : (1 / 2 : ℂ) + Complex.I * (-Complex.I / 2) = 1 := by
      have := Complex.I_sq; linear_combination -this / 2
    have hsub : PowerSeries.C (1 / 2 : ℂ) - PowerSeries.C (Complex.I * (-Complex.I / 2)) = 0 := by
      rw [← map_sub, ha, map_zero]
    have hadd : PowerSeries.C (1 / 2 : ℂ) + PowerSeries.C (Complex.I * (-Complex.I / 2)) = 1 := by
      rw [← map_add, hb, map_one]
    linear_combination -PowerSeries.rescale Complex.I (PowerSeries.exp ℂ) * hsub -
      PowerSeries.rescale (-Complex.I) (PowerSeries.exp ℂ) * hadd
  have h6 : 2 * (PowerSeries.rescale (2 * Complex.I) B0_ps -
      PowerSeries.rescale (4 * Complex.I) B0_ps) =
      PowerSeries.C (2 * Complex.I) * PowerSeries.X +
        PowerSeries.X * (F_ps - PowerSeries.evalNegHom F_ps) := by
    apply mul_right_cancel₀ C_ps_ne_zero
    have hmul := congrArg (· * PowerSeries.rescale (-Complex.I) (PowerSeries.exp ℂ)) h3
    rw [mul_assoc, h4, h5] at hmul
    have hI2 : PowerSeries.C (2 * Complex.I) * PowerSeries.C Complex.I = -2 := by
      rw [← map_mul, show (2 * Complex.I : ℂ) * Complex.I = -2 by
        have := Complex.I_sq; linear_combination 2 * this, map_neg, map_ofNat]
    have hFodd := F_ps_odd_mul_C_ps
    linear_combination hmul - PowerSeries.X * Sn_ps * hI2 - PowerSeries.X * hFodd
  have hcoeff := congrArg (PowerSeries.coeff (2 * k)) h6
  have hk2 : 2 * k ≠ 1 := by omega
  have hX1 : PowerSeries.coeff (2 * k) (PowerSeries.C (2 * Complex.I) * PowerSeries.X) = 0 := by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_neg hk2, mul_zero]
  have hX2 : PowerSeries.coeff (2 * k)
      (PowerSeries.X * (F_ps - PowerSeries.evalNegHom F_ps)) =
      PowerSeries.coeff (2 * k - 1) (F_ps - PowerSeries.evalNegHom F_ps) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega]
    rw [PowerSeries.coeff_succ_X_mul]
  rw [show (2 : PowerSeries ℂ) = PowerSeries.C 2 by exact (map_ofNat PowerSeries.C 2).symm,
    PowerSeries.coeff_C_mul, map_sub, map_add, hX1, zero_add, hX2] at hcoeff
  simp only [PowerSeries.coeff_rescale, coeff_B0_ps, map_sub, coeff_evalNegHom_ps,
    F_ps, PowerSeries.coeff_mk] at hcoeff
  have hodd : (-1 : ℂ) ^ (2 * k - 1) = -1 := by
    rw [show 2 * k - 1 = 2 * (k - 1) + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hI2k : (2 * Complex.I) ^ (2 * k) = (-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) := by
    rw [mul_pow, pow_mul Complex.I, Complex.I_sq]; ring
  have hI4k : (4 * Complex.I) ^ (2 * k) = (-1 : ℂ) ^ k * (2 : ℂ) ^ (2 * k) * (2 : ℂ) ^ (2 * k) := by
    rw [show (4 * Complex.I : ℂ) = 2 * (2 * Complex.I) by ring, mul_pow, hI2k]; ring
  rw [hodd, hI2k, hI4k] at hcoeff
  have hC : ((E (2 * k - 1) : ℂ) / ((2 * k - 1).factorial : ℂ)) =
      (-1 : ℂ) ^ (k + 1) * ((2 : ℂ) ^ (2 * k) - 1) * (2 : ℂ) ^ (2 * k) *
        (_root_.bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ) := by
    rw [pow_succ]
    linear_combination -hcoeff / 2
  exact Complex.ofReal_injective (by simpa using hC)

noncomputable def Bq_ps : PowerSeries ℂ :=
  B0_ps * PowerSeries.rescale (1 / 4 : ℂ) (PowerSeries.exp ℂ)

lemma coeff_Bq_ps (n : ℕ) :
    PowerSeries.coeff n Bq_ps =
      (((Polynomial.bernoulli n).eval (1 / 4 : ℚ) : ℚ) : ℂ) / (n.factorial : ℂ) := by
  unfold Bq_ps
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_B0_ps, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, eq_ratCast,
    Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  rw [Polynomial.bernoulli, Polynomial.eval_finsetSum]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.eval_monomial]
  push_cast
  have hch : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hi_ne : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hni_ne : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - i)
  have hn_ne : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
  linear_combination (_root_.bernoulli i : ℂ) * hch.symm

lemma E_even_eq_bernoulli_quarter (k : ℕ) :
    (E (2 * k) : ℝ) / ((2 * k).factorial : ℝ) =
      (-1 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (2 * k + 1) *
        (((Polynomial.bernoulli (2 * k + 1)).eval (1 / 4 : ℚ) : ℚ) : ℝ) /
        ((2 * k + 1).factorial : ℝ) := by
  have h1 : Bq_ps * (PowerSeries.exp ℂ - 1) =
      PowerSeries.X * PowerSeries.rescale (1 / 4 : ℂ) (PowerSeries.exp ℂ) := by
    unfold Bq_ps
    calc B0_ps * PowerSeries.rescale (1 / 4 : ℂ) (PowerSeries.exp ℂ) * (PowerSeries.exp ℂ - 1)
        = (B0_ps * (PowerSeries.exp ℂ - 1)) * PowerSeries.rescale (1 / 4 : ℂ) (PowerSeries.exp ℂ) := by ring
      _ = PowerSeries.X * PowerSeries.rescale (1 / 4 : ℂ) (PowerSeries.exp ℂ) := by
          rw [B0_ps_mul_exp_sub_one]
  have h2 : PowerSeries.evalNegHom Bq_ps * (PowerSeries.exp ℂ - 1) =
      PowerSeries.X * PowerSeries.rescale (3 / 4 : ℂ) (PowerSeries.exp ℂ) := by
    have hneg := congrArg PowerSeries.evalNegHom h1
    simp only [map_mul, map_sub, map_one, PowerSeries.evalNegHom_X, evalNegHom_rescale] at hneg
    have hmul := congrArg (· * PowerSeries.exp ℂ) hneg
    have he1 : (PowerSeries.evalNegHom (PowerSeries.exp ℂ) - 1) * PowerSeries.exp ℂ =
        -(PowerSeries.exp ℂ - 1) := by
      have := PowerSeries.exp_mul_exp_neg_eq_one (A := ℂ)
      linear_combination this
    have he2 : PowerSeries.rescale (-(1 / 4 : ℂ)) (PowerSeries.exp ℂ) * PowerSeries.exp ℂ =
        PowerSeries.rescale (3 / 4 : ℂ) (PowerSeries.exp ℂ) := by
      have h1e : PowerSeries.exp ℂ = PowerSeries.rescale (1 : ℂ) (PowerSeries.exp ℂ) := by simp
      conv_lhs => arg 2; rw [h1e]
      rw [PowerSeries.exp_mul_exp_eq_exp_add]
      congr 1; norm_num
    rw [mul_assoc, he1, mul_assoc, he2] at hmul
    linear_combination -hmul
  have h3 : (Bq_ps - PowerSeries.evalNegHom Bq_ps) *
      (PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) + 1) =
      -PowerSeries.X * PowerSeries.rescale (1 / 4 : ℂ) (PowerSeries.exp ℂ) := by
    have hfac : PowerSeries.exp ℂ - 1 =
        (PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) - 1) *
        (PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) + 1) := by
      have he : PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) *
          PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) = PowerSeries.exp ℂ := by
        rw [PowerSeries.exp_mul_exp_eq_exp_add]
        norm_num
      linear_combination -he
    have hrhs : PowerSeries.rescale (1 / 4 : ℂ) (PowerSeries.exp ℂ) -
        PowerSeries.rescale (3 / 4 : ℂ) (PowerSeries.exp ℂ) =
        -PowerSeries.rescale (1 / 4 : ℂ) (PowerSeries.exp ℂ) *
          (PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) - 1) := by
      have he : PowerSeries.rescale (1 / 4 : ℂ) (PowerSeries.exp ℂ) *
          PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) =
          PowerSeries.rescale (3 / 4 : ℂ) (PowerSeries.exp ℂ) := by
        rw [PowerSeries.exp_mul_exp_eq_exp_add]
        congr 1; norm_num
      linear_combination he
    have hne := rescale_exp_sub_one_ne_zero (a := (1 / 2 : ℂ)) (by norm_num)
    apply mul_right_cancel₀ hne
    linear_combination (h1 - h2) - (Bq_ps - PowerSeries.evalNegHom Bq_ps) * hfac +
      PowerSeries.X * hrhs
  have h4 : (Bq_ps - PowerSeries.evalNegHom Bq_ps) *
      (PowerSeries.rescale (1 / 4 : ℂ) (PowerSeries.exp ℂ) +
       PowerSeries.rescale (-1 / 4 : ℂ) (PowerSeries.exp ℂ)) = -PowerSeries.X := by
    have hmul := congrArg (· * PowerSeries.rescale (-1 / 4 : ℂ) (PowerSeries.exp ℂ)) h3
    have ha : (PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) + 1) *
        PowerSeries.rescale (-1 / 4 : ℂ) (PowerSeries.exp ℂ) =
        PowerSeries.rescale (1 / 4 : ℂ) (PowerSeries.exp ℂ) +
        PowerSeries.rescale (-1 / 4 : ℂ) (PowerSeries.exp ℂ) := by
      rw [add_mul, one_mul, PowerSeries.exp_mul_exp_eq_exp_add]
      congr 2; norm_num
    have hb : PowerSeries.rescale (1 / 4 : ℂ) (PowerSeries.exp ℂ) *
        PowerSeries.rescale (-1 / 4 : ℂ) (PowerSeries.exp ℂ) = 1 := by
      rw [PowerSeries.exp_mul_exp_eq_exp_add]
      norm_num
    rw [mul_assoc, ha, mul_assoc, hb, mul_one] at hmul
    exact hmul
  have h5 : (PowerSeries.rescale (4 * Complex.I) Bq_ps -
      PowerSeries.rescale (-4 * Complex.I) Bq_ps) * (2 * C_ps) =
      -PowerSeries.C (4 * Complex.I) * PowerSeries.X := by
    have hr := congrArg (PowerSeries.rescale (4 * Complex.I)) h4
    simp only [map_mul, map_sub, map_add, map_neg, PowerSeries.rescale_X,
      rescale_rescale_ps] at hr
    have hneg : PowerSeries.rescale (4 * Complex.I) (PowerSeries.evalNegHom Bq_ps) =
        PowerSeries.rescale (-4 * Complex.I) Bq_ps := by
      ext n
      rw [PowerSeries.coeff_rescale, coeff_evalNegHom_ps, PowerSeries.coeff_rescale,
        ← mul_assoc, ← mul_pow]
      congr 2; ring
    have h14 : (4 * Complex.I : ℂ) * (1 / 4) = Complex.I := by ring
    have hm14 : (4 * Complex.I : ℂ) * (-1 / 4) = -Complex.I := by ring
    have h2C : PowerSeries.rescale Complex.I (PowerSeries.exp ℂ) +
        PowerSeries.rescale (-Complex.I) (PowerSeries.exp ℂ) = 2 * C_ps := by
      unfold C_ps
      have h2half : (2 : PowerSeries ℂ) * PowerSeries.C (1 / 2 : ℂ) = 1 := by
        rw [show (2 : PowerSeries ℂ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
          ← map_mul]; norm_num
      rw [← mul_assoc, h2half, one_mul]
    rw [hneg, h14, hm14, h2C] at hr
    simpa [neg_mul] using hr
  have h6 : 2 * (PowerSeries.rescale (4 * Complex.I) Bq_ps -
      PowerSeries.rescale (-4 * Complex.I) Bq_ps) =
      -(PowerSeries.C (2 * Complex.I) * (PowerSeries.X * (F_ps + PowerSeries.evalNegHom F_ps))) := by
    apply mul_right_cancel₀ C_ps_ne_zero
    have hC4 : PowerSeries.C (4 * Complex.I) = PowerSeries.C (2 * Complex.I) * 2 := by
      rw [show (4 * Complex.I : ℂ) = 2 * Complex.I * 2 by ring, map_mul, map_ofNat]
    have hFeven := F_ps_even_mul_C_ps
    linear_combination h5 - PowerSeries.X * hC4 +
      PowerSeries.C (2 * Complex.I) * PowerSeries.X * hFeven
  have hcoeff := congrArg (PowerSeries.coeff (2 * k + 1)) h6
  rw [show (2 : PowerSeries ℂ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
    PowerSeries.coeff_C_mul, map_sub, map_neg, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul] at hcoeff
  simp only [PowerSeries.coeff_rescale, coeff_Bq_ps, map_add, coeff_evalNegHom_ps,
    F_ps, PowerSeries.coeff_mk] at hcoeff
  have heven : (-1 : ℂ) ^ (2 * k) = 1 := by
    rw [pow_mul, neg_one_sq, one_pow]
  have hI1 : (4 * Complex.I) ^ (2 * k + 1) = (-1 : ℂ) ^ k * (4 : ℂ) ^ (2 * k + 1) * Complex.I := by
    rw [mul_pow, pow_succ Complex.I, pow_mul, Complex.I_sq]; ring
  have hI2 : (-4 * Complex.I) ^ (2 * k + 1) = -((-1 : ℂ) ^ k * (4 : ℂ) ^ (2 * k + 1) * Complex.I) := by
    rw [show (-4 * Complex.I : ℂ) = -(4 * Complex.I) by ring, neg_pow,
      show (-1 : ℂ) ^ (2 * k + 1) = -1 by rw [pow_succ, heven]; ring, hI1]; ring
  rw [heven, hI1, hI2] at hcoeff
  have h4I : (4 * Complex.I : ℂ) ≠ 0 := by simp
  have hC : ((E (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) =
      (-1 : ℂ) ^ (k + 1) * (4 : ℂ) ^ (2 * k + 1) *
        (((Polynomial.bernoulli (2 * k + 1)).eval (1 / 4 : ℚ) : ℚ) : ℂ) /
        ((2 * k + 1).factorial : ℂ) := by
    apply mul_left_cancel₀ h4I
    rw [pow_succ]
    linear_combination hcoeff
  exact Complex.ofReal_injective (by simpa using hC)

/-! Part 3: Odd zeta and Dirichlet beta values from ZetaValues -/

noncomputable def L_odd (m : ℕ) : ℝ :=
  ∑' j : ℕ, 1 / ((2 * j + 1 : ℕ) : ℝ) ^ m

noncomputable def beta_odd (m : ℕ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ m

lemma summable_one_div_nat_pow {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun n : ℕ => 1 / (n : ℝ) ^ m) := by
  have := Real.summable_one_div_nat_pow.mpr (show 1 < m by omega)
  exact this

lemma summable_L_odd {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun j : ℕ => 1 / ((2 * j + 1 : ℕ) : ℝ) ^ m) := by
  have h := summable_one_div_nat_pow hm
  exact h.comp_injective (fun a b hab => by omega)

lemma summable_beta_odd_norm {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun j : ℕ => ‖(-1 : ℝ) ^ j / ((2 * j + 1 : ℕ) : ℝ) ^ m‖) := by
  have h := summable_L_odd hm
  refine h.congr fun j => ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_pow, Nat.abs_cast]

lemma L_odd_eq_E (k : ℕ) (hk : 1 ≤ k) :
    L_odd (2 * k) =
      (1 / 2 : ℝ) * (Real.pi / 2) ^ (2 * k) *
        ((E (2 * k - 1) : ℝ) / ((2 * k - 1).factorial : ℝ)) := by
  have hzeta := (hasSum_zeta_nat (k := k) (by omega)).tsum_eq
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (2 * k)) :=
    summable_one_div_nat_pow (by omega)
  have heven : Summable (fun m : ℕ => 1 / ((2 * m : ℕ) : ℝ) ^ (2 * k)) :=
    hsum.comp_injective (fun a b hab => by omega)
  have hodd : Summable (fun j : ℕ => 1 / ((2 * j + 1 : ℕ) : ℝ) ^ (2 * k)) :=
    summable_L_odd (by omega)
  have hsplit := tsum_even_add_odd (f := fun n : ℕ => 1 / (n : ℝ) ^ (2 * k)) heven hodd
  have heven_val : (∑' m : ℕ, 1 / ((2 * m : ℕ) : ℝ) ^ (2 * k)) =
      (1 / (2 : ℝ) ^ (2 * k)) * (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)) := by
    rw [← tsum_mul_left]
    congr 1; ext m
    push_cast
    rw [mul_pow]
    ring
  have hL : L_odd (2 * k) =
      (1 - 1 / (2 : ℝ) ^ (2 * k)) * (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)) := by
    unfold L_odd
    linear_combination hsplit - heven_val
  rw [hL, hzeta, E_odd_eq_bernoulli k hk]
  have hpow : (2 : ℝ) ^ (2 * k - 1) = (2 : ℝ) ^ (2 * k) / 2 := by
    rw [eq_div_iff two_ne_zero, ← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
  rw [hpow, div_pow]
  have h2ne : (2 : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hfac_ne : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma sin_two_pi_mul_quarter (n : ℕ) :
    Real.sin (2 * Real.pi * (n : ℝ) * (1 / 4 : ℝ)) =
      if n % 2 = 0 then 0 else (-1 : ℝ) ^ (n / 2) := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have : 2 * Real.pi * ((2 * m : ℕ) : ℝ) * (1 / 4 : ℝ) = (m : ℝ) * Real.pi := by
      push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
    have hdiv : (2 * j + 1) / 2 = j := by omega
    rw [hdiv]
    have : 2 * Real.pi * ((2 * j + 1 : ℕ) : ℝ) * (1 / 4 : ℝ) =
        Real.pi / 2 + (j : ℝ) * Real.pi := by
      push_cast; ring
    rw [this, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]

lemma beta_odd_eq_E (k : ℕ) (hk : 1 ≤ k) :
    beta_odd (2 * k + 1) =
      (1 / 2 : ℝ) * (Real.pi / 2) ^ (2 * k + 1) *
        ((E (2 * k) : ℝ) / ((2 * k).factorial : ℝ)) := by
  have hx : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hsin := (hasSum_one_div_nat_pow_mul_sin (k := k) (by omega) hx).tsum_eq
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (2 * k + 1) *
      Real.sin (2 * Real.pi * (n : ℝ) * (1 / 4 : ℝ))) :=
    (hasSum_one_div_nat_pow_mul_sin (k := k) (by omega) hx).summable
  have heven : Summable (fun m : ℕ => 1 / ((2 * m : ℕ) : ℝ) ^ (2 * k + 1) *
      Real.sin (2 * Real.pi * ((2 * m : ℕ) : ℝ) * (1 / 4 : ℝ))) :=
    hsum.comp_injective (fun a b hab => by omega)
  have hodd : Summable (fun j : ℕ => 1 / ((2 * j + 1 : ℕ) : ℝ) ^ (2 * k + 1) *
      Real.sin (2 * Real.pi * ((2 * j + 1 : ℕ) : ℝ) * (1 / 4 : ℝ))) :=
    hsum.comp_injective (fun a b hab => by omega)
  have hsplit := tsum_even_add_odd
    (f := fun n : ℕ => 1 / (n : ℝ) ^ (2 * k + 1) * Real.sin (2 * Real.pi * (n : ℝ) * (1 / 4 : ℝ)))
    heven hodd
  have heven0 : (∑' m : ℕ, 1 / ((2 * m : ℕ) : ℝ) ^ (2 * k + 1) *
      Real.sin (2 * Real.pi * ((2 * m : ℕ) : ℝ) * (1 / 4 : ℝ))) = 0 := by
    have : ∀ m : ℕ, 1 / ((2 * m : ℕ) : ℝ) ^ (2 * k + 1) *
        Real.sin (2 * Real.pi * ((2 * m : ℕ) : ℝ) * (1 / 4 : ℝ)) = 0 := by
      intro m; rw [sin_two_pi_mul_quarter]; simp
    simp_rw [this]; exact tsum_zero
  have hodd_eq : (∑' j : ℕ, 1 / ((2 * j + 1 : ℕ) : ℝ) ^ (2 * k + 1) *
      Real.sin (2 * Real.pi * ((2 * j + 1 : ℕ) : ℝ) * (1 / 4 : ℝ))) = beta_odd (2 * k + 1) := by
    unfold beta_odd
    congr 1; ext j
    rw [sin_two_pi_mul_quarter]
    have h1 : (2 * j + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * j + 1) / 2 = j := by omega
    rw [if_neg h1, h2]; ring
  rw [heven0, zero_add, hodd_eq] at hsplit
  rw [hsplit, hsin, E_even_eq_bernoulli_quarter k]
  have heval : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * k + 1))).eval (1 / 4 : ℝ) =
      (((Polynomial.bernoulli (2 * k + 1)).eval (1 / 4 : ℚ) : ℚ) : ℝ) := by
    have h14 : (1 / 4 : ℝ) = algebraMap ℚ ℝ (1 / 4 : ℚ) := by norm_num
    rw [h14, Polynomial.eval_map_apply]
    rfl
  rw [heval]
  have h4 : (4 : ℝ) ^ (2 * k + 1) = (2 : ℝ) ^ (2 * k + 1) * (2 : ℝ) ^ (2 * k + 1) := by
    rw [← mul_pow]; norm_num
  rw [div_pow, mul_pow, h4]
  have h2ne : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hfac_ne : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-! Part 4: Properties of c, Dirichlet convolution, and the series identity -/

def chi4 (n : ℕ) : ℤ :=
  if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

lemma chi4_odd_eq_pow (j : ℕ) : chi4 (2 * j + 1) = (-1 : ℤ) ^ j := by
  unfold chi4
  have h1 : (2 * j + 1) % 2 ≠ 0 := by omega
  rw [if_neg h1]
  by_cases hj : j % 2 = 0
  · have h4 : (2 * j + 1) % 4 = 1 := by omega
    rw [if_pos h4]
    obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
    rw [pow_mul, neg_one_sq, one_pow]
  · have h4 : (2 * j + 1) % 4 ≠ 1 := by omega
    rw [if_neg h4]
    obtain ⟨m, rfl⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]

lemma chi4_mul (m n : ℕ) : chi4 (m * n) = chi4 m * chi4 n := by
  unfold chi4
  have hm := Nat.mod_lt m (by decide : 0 < 4)
  have hn := Nat.mod_lt n (by decide : 0 < 4)
  have hmn : (m * n) % 4 = ((m % 4) * (n % 4)) % 4 := Nat.mul_mod m n 4
  have hmn2 : (m * n) % 2 = ((m % 2) * (n % 2)) % 2 := Nat.mul_mod m n 2
  have hm2 : m % 2 = (m % 4) % 2 := by omega
  have hn2 : n % 2 = (n % 4) % 2 := by omega
  rw [hmn, hmn2, hm2, hn2]
  set a := m % 4
  set b := n % 4
  interval_cases a <;> interval_cases b <;> decide

lemma chi4_prime_odd {p : ℕ} (hp : p % 2 = 1) : chi4 p = chi p := by
  unfold chi4 chi
  rw [if_neg (by omega)]

lemma four_mul_round_odd (p : ℕ) (hp : p % 2 = 1) :
    -4 * round ((p : ℚ) / 4) = chi p - (p : ℤ) := by
  unfold chi
  by_cases h1 : p % 4 = 1
  · rw [if_pos h1]
    obtain ⟨k, rfl⟩ : ∃ k, p = 4 * k + 1 := ⟨p / 4, by omega⟩
    have hr : round (((4 * k + 1 : ℕ) : ℚ) / 4) = (k : ℤ) := by
      rw [round_eq]
      have : ((4 * k + 1 : ℕ) : ℚ) / 4 + 1 / 2 = (k : ℚ) + 3 / 4 := by push_cast; ring
      rw [this]
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [hr]; push_cast; ring
  · rw [if_neg h1]
    obtain ⟨k, rfl⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by omega⟩
    have hr : round (((4 * k + 3 : ℕ) : ℚ) / 4) = (k : ℤ) + 1 := by
      rw [round_eq]
      have : ((4 * k + 3 : ℕ) : ℚ) / 4 + 1 / 2 = ((k : ℤ) + 1 : ℤ) + 1 / 4 := by
        push_cast; ring
      rw [this]
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    rw [hr]; push_cast; ring

lemma c_one : c 1 = 1 := by
  simp [c]

lemma c_mul_of_coprime {m n : ℕ} (h : Nat.Coprime m n) : c (m * n) = c m * c n := by
  unfold c
  by_cases hm : m % 2 = 0
  · have hmn : (m * n) % 2 = 0 := by rw [Nat.mul_mod, hm]; simp
    simp [hm, hmn]
  · by_cases hn : n % 2 = 0
    · have hmn : (m * n) % 2 = 0 := by rw [Nat.mul_mod, hn]; simp
      simp [hn, hmn]
    · have hm1 : m % 2 = 1 := by omega
      have hn1 : n % 2 = 1 := by omega
      have hmn : (m * n) % 2 ≠ 0 := by rw [Nat.mul_mod, hm1, hn1]; decide
      rw [if_neg hmn, if_neg hm, if_neg hn]
      rw [Nat.factorization_mul (by omega) (by omega)]
      have hdisj : Disjoint m.factorization.support n.factorization.support := by
        simpa [Nat.support_factorization] using h.disjoint_primeFactors
      exact Finsupp.prod_add_index_of_disjoint hdisj _

lemma c_prime_pow {p k : ℕ} (hp : p.Prime) (hp2 : p % 2 = 1) (hk : 1 ≤ k) :
    c (p ^ k) = (chi p - (p : ℤ)) * chi p ^ (k - 1) := by
  unfold c
  have hodd : p ^ k % 2 ≠ 0 := by
    rw [Nat.pow_mod, hp2, one_pow]; decide
  rw [if_neg hodd, hp.factorization_pow, Finsupp.prod,
    Finsupp.support_single_ne_zero p (by omega), Finset.prod_singleton, Finsupp.single_eq_same]
  rw [four_mul_round_odd p hp2]
  have hchi2 : chi p ^ 2 = 1 := by unfold chi; split_ifs <;> norm_num
  have hexp : chi p ^ (k + 1) = chi p ^ (k - 1) := by
    rw [show k + 1 = (k - 1) + 2 by omega, pow_add, hchi2, mul_one]
  rw [hexp]

lemma c_sq_le_cube (n : ℕ) (hn : 1 ≤ n) : (c n) ^ 2 ≤ (n : ℤ) ^ 3 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [c_one]
  | prime_pow p k hp hk =>
    by_cases hp2 : p = 2
    · subst hp2
      have heven : 2 ^ k % 2 = 0 := by
        rw [Nat.pow_mod, Nat.mod_self, zero_pow (by omega)]; rfl
      unfold c; rw [if_pos heven]; positivity
    · have hp_odd : p % 2 = 1 := by
        have := hp.eq_two_or_odd; omega
      have hp3 : 3 ≤ p := by
        have := hp.two_le; omega
      rw [c_prime_pow hp hp_odd hk]
      have hchi2 : chi p ^ 2 = 1 := by unfold chi; split_ifs <;> norm_num
      have hsq : ((chi p - (p : ℤ)) * chi p ^ (k - 1)) ^ 2 = (chi p - (p : ℤ)) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm (k - 1) 2, pow_mul, hchi2, one_pow, mul_one]
      rw [hsq]
      have h1 : (chi p - (p : ℤ)) ^ 2 ≤ ((p : ℤ) + 1) ^ 2 := by
        unfold chi; split_ifs <;> nlinarith
      have h2 : ((p : ℤ) + 1) ^ 2 ≤ (p : ℤ) ^ 3 := by
        have hp3' : (3 : ℤ) ≤ p := by exact_mod_cast hp3
        nlinarith
      have h3 : (p : ℤ) ^ 3 ≤ ((p ^ k : ℕ) : ℤ) ^ 3 := by
        push_cast
        gcongr
        exact le_self_pow₀ (by exact_mod_cast hp.one_le) (by omega)
      linarith
  | coprime a b ha hb hcop iha ihb =>
    rw [c_mul_of_coprime hcop, mul_pow]
    push_cast
    rw [mul_pow]
    exact mul_le_mul (iha (by omega)) (ihb (by omega)) (sq_nonneg _) (by positivity)

lemma abs_c_le_rpow (n : ℕ) (hn : 1 ≤ n) :
    |(c n : ℝ)| ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
  have h := c_sq_le_cube n hn
  have hR : ((c n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (3 : ℕ) := by exact_mod_cast h
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hrhs : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
    norm_num
  rw [← hrhs] at hR
  exact abs_le_of_sq_le_sq hR (Real.rpow_nonneg hn0 _)

lemma sum_divisors_c_odd (n : ℕ) (hn : n % 2 = 1) :
    ∑ d ∈ n.divisors, ((n / d : ℕ) : ℤ) * c d = chi4 n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [c_one, chi4]
  | prime_pow p k hp hk =>
    have hp_odd : p % 2 = 1 := by
      have := hp.eq_two_or_odd
      rcases this with rfl | h
      · rw [Nat.pow_mod, Nat.mod_self, zero_pow (by omega)] at hn; omega
      · exact h
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, c_one, mul_one]
    have htail : ∑ i ∈ Finset.range k, ((p ^ k / p ^ (i + 1) : ℕ) : ℤ) * c (p ^ (i + 1)) =
        chi p ^ k - (p : ℤ) ^ k := by
      have hterm : ∀ i ∈ Finset.range k,
          ((p ^ k / p ^ (i + 1) : ℕ) : ℤ) * c (p ^ (i + 1)) =
          (p : ℤ) ^ (k - (i + 1)) * chi p ^ (i + 1) - (p : ℤ) ^ (k - i) * chi p ^ i := by
        intro i hi
        have hik : i + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
        rw [Nat.pow_div hik hp.pos, c_prime_pow hp hp_odd (by omega)]
        simp only [Nat.add_sub_cancel, Nat.cast_pow]
        have hp_exp : (p : ℤ) ^ (k - (i + 1)) * (p : ℤ) = (p : ℤ) ^ (k - i) := by
          rw [← pow_succ, show k - (i + 1) + 1 = k - i by omega]
        rw [pow_succ]
        linear_combination -(chi p ^ i) * hp_exp
      rw [Finset.sum_congr rfl hterm]
      have htele := Finset.sum_range_sub (fun i => (p : ℤ) ^ (k - i) * chi p ^ i) k
      simpa using htele
    rw [htail]
    have hchi : chi4 (p ^ k) = chi p ^ k := by
      clear htail hk hn
      induction k with
      | zero => simp [chi4]
      | succ m ihm =>
        rw [pow_succ, chi4_mul, ihm, chi4_prime_odd hp_odd, pow_succ]
    rw [hchi]; push_cast; ring
  | coprime a b ha hb hcop iha ihb =>
    have ha_odd : a % 2 = 1 := by
      by_contra h
      have ha0 : a % 2 = 0 := by omega
      have : (a * b) % 2 = 0 := by rw [Nat.mul_mod, ha0]; simp
      omega
    have hb_odd : b % 2 = 1 := by
      by_contra h
      have hb0 : b % 2 = 0 := by omega
      have : (a * b) % 2 = 0 := by rw [Nat.mul_mod, hb0]; simp
      omega
    have hbij : ∑ d ∈ (a * b).divisors, (((a * b) / d : ℕ) : ℤ) * c d =
        ∑ p ∈ a.divisors ×ˢ b.divisors, (((a * b) / (p.1 * p.2) : ℕ) : ℤ) * c (p.1 * p.2) := by
      symm
      refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨d₁, d₂⟩ hp
        rw [Finset.mem_product] at hp
        exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hp.1)
          (Nat.dvd_of_mem_divisors hp.2), by positivity⟩
      · rintro ⟨d₁, d₂⟩ hp₁ ⟨e₁, e₂⟩ hp₂ hmul
        rw [Finset.mem_product] at hp₁ hp₂
        have hd₁ := Nat.dvd_of_mem_divisors hp₁.1
        have hd₂ := Nat.dvd_of_mem_divisors hp₁.2
        have he₁ := Nat.dvd_of_mem_divisors hp₂.1
        have he₂ := Nat.dvd_of_mem_divisors hp₂.2
        have h1 : d₁ ∣ e₁ :=
          (hcop.coprime_dvd_left hd₁ |>.coprime_dvd_right he₂).dvd_of_dvd_mul_right ⟨d₂, hmul.symm⟩
        have h2 : e₁ ∣ d₁ :=
          (hcop.coprime_dvd_left he₁ |>.coprime_dvd_right hd₂).dvd_of_dvd_mul_right ⟨e₂, hmul⟩
        have heq1 : d₁ = e₁ := Nat.dvd_antisymm h1 h2
        subst heq1
        have hd1_pos : 0 < d₁ := Nat.pos_of_mem_divisors hp₁.1
        have heq2 : d₂ = e₂ := Nat.eq_of_mul_eq_mul_left hd1_pos hmul
        exact Prod.ext rfl heq2
      · intro d hd
        obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
        obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hdvd
        exact ⟨⟨d₁, d₂⟩, Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨hd₁, by omega⟩, Nat.mem_divisors.mpr ⟨hd₂, by omega⟩⟩, rfl⟩
    rw [hbij, Finset.sum_product]
    have hcongr : ∑ d₁ ∈ a.divisors, ∑ d₂ ∈ b.divisors,
          (((a * b) / (d₁ * d₂) : ℕ) : ℤ) * c (d₁ * d₂) =
        (∑ d₁ ∈ a.divisors, ((a / d₁ : ℕ) : ℤ) * c d₁) *
        (∑ d₂ ∈ b.divisors, ((b / d₂ : ℕ) : ℤ) * c d₂) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
      have hd₁a : d₁ ∣ a := Nat.dvd_of_mem_divisors hd₁
      have hd₂b : d₂ ∣ b := Nat.dvd_of_mem_divisors hd₂
      have hcopd : Nat.Coprime d₁ d₂ := hcop.coprime_dvd_left hd₁a |>.coprime_dvd_right hd₂b
      rw [c_mul_of_coprime hcopd, Nat.mul_div_mul_comm hd₁a hd₂b]
      push_cast; ring
    rw [hcongr, iha ha_odd, ihb hb_odd, chi4_mul]

noncomputable def S_c (s : ℕ) : ℝ :=
  ∑' j : ℕ, (-1 : ℝ) ^ (j * s) * (c (2 * j + 1) : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ (s + 3)

lemma summable_S_c_norm (s : ℕ) :
    Summable (fun j : ℕ =>
      ‖(-1 : ℝ) ^ (j * s) * (c (2 * j + 1) : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ (s + 3)‖) := by
  have hbase : Summable (fun j : ℕ => ((2 * j + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have h := Real.summable_nat_rpow.mpr (show -(3 / 2 : ℝ) < -1 by norm_num)
    exact h.comp_injective (fun a b hab => by omega)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hbase
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_pow, Nat.abs_cast]
  have hpos : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := by positivity
  have h1 : (1 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * j)
  have hc := abs_c_le_rpow (2 * j + 1) (by omega)
  calc |(c (2 * j + 1) : ℝ)| / ((2 * j + 1 : ℕ) : ℝ) ^ (s + 3)
      ≤ ((2 * j + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) / ((2 * j + 1 : ℕ) : ℝ) ^ (s + 3) := by
        gcongr
    _ ≤ ((2 * j + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) / ((2 * j + 1 : ℕ) : ℝ) ^ (3 : ℕ) := by
        have hpow : ((2 * j + 1 : ℕ) : ℝ) ^ (3 : ℕ) ≤ ((2 * j + 1 : ℕ) : ℝ) ^ (s + 3) :=
          pow_le_pow_right₀ h1 (by omega)
        gcongr
    _ = ((2 * j + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_sub hpos]
        norm_num

set_option maxHeartbeats 800000 in
lemma dirichlet_prod_odd (f g : ℕ → ℝ)
    (hf : Summable fun m : ℕ => ‖f (2 * m + 1)‖)
    (hg : Summable fun j : ℕ => ‖g (2 * j + 1)‖) :
    (∑' m : ℕ, f (2 * m + 1)) * (∑' j : ℕ, g (2 * j + 1)) =
      ∑' n : ℕ, ∑ d ∈ (2 * n + 1).divisors, f ((2 * n + 1) / d) * g d := by
  have hprod := tsum_mul_tsum_of_summable_norm hf hg
  rw [hprod]
  let psi : ℕ × ℕ → ℕ := fun p => ((2 * p.1 + 1) * (2 * p.2 + 1)) / 2
  have hpsi_eq : ∀ p : ℕ × ℕ, 2 * psi p + 1 = (2 * p.1 + 1) * (2 * p.2 + 1) := by
    intro ⟨m, j⟩
    dsimp only [psi]
    have : (2 * m + 1) * (2 * j + 1) = 2 * (2 * m * j + m + j) + 1 := by ring
    omega
  have hsum_prod : Summable (fun p : ℕ × ℕ => f (2 * p.1 + 1) * g (2 * p.2 + 1)) :=
    summable_mul_of_summable_norm hf hg
  have hfib_sum : (∑' z : ℕ × ℕ, f (2 * z.1 + 1) * g (2 * z.2 + 1)) =
      ∑' n : ℕ, ∑' p : psi ⁻¹' {n}, f (2 * p.1.1 + 1) * g (2 * p.1.2 + 1) := by
    let e := Equiv.sigmaFiberEquiv psi
    rw [← e.tsum_eq (fun z : ℕ × ℕ => f (2 * z.1 + 1) * g (2 * z.2 + 1))]
    have hsum_sig : Summable (fun x : (Σ n : ℕ, psi ⁻¹' {n}) =>
        f (2 * (e x).1 + 1) * g (2 * (e x).2 + 1)) :=
      e.summable_iff.mpr hsum_prod
    exact hsum_sig.tsum_sigma' (fun n => hsum_prod.subtype (psi ⁻¹' {n}))
  rw [hfib_sum]
  congr 1; ext n
  let N := 2 * n + 1
  have hfib : (∑' p : psi ⁻¹' {n}, f (2 * p.1.1 + 1) * g (2 * p.1.2 + 1)) =
      ∑ d ∈ N.divisors, f (N / d) * g d := by
    have hfin : (psi ⁻¹' {n}).Finite := by
      refine Set.Finite.subset (Set.Finite.prod (Set.finite_Iio (N + 1)) (Set.finite_Iio (N + 1))) ?_
      rintro ⟨m, j⟩ hp
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
      have hmul : (2 * m + 1) * (2 * j + 1) = N := by
        rw [← hpsi_eq (m, j), hp]
      have h1 : 2 * m + 1 ≤ N := by
        calc 2 * m + 1 ≤ (2 * m + 1) * (2 * j + 1) := Nat.le_mul_of_pos_right _ (by omega)
          _ = N := hmul
      have h2 : 2 * j + 1 ≤ N := by
        calc 2 * j + 1 ≤ (2 * m + 1) * (2 * j + 1) := Nat.le_mul_of_pos_left _ (by omega)
          _ = N := hmul
      exact ⟨by simp; omega, by simp; omega⟩
    have : Fintype (psi ⁻¹' {n}) := hfin.fintype
    rw [tsum_fintype]
    refine Finset.sum_bij (fun p _ => 2 * p.1.2 + 1) ?_ ?_ ?_ ?_
    · rintro ⟨⟨m, j⟩, hp⟩ _
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
      have hmul : (2 * m + 1) * (2 * j + 1) = N := by rw [← hpsi_eq (m, j), hp]
      exact Nat.mem_divisors.mpr ⟨⟨2 * m + 1, by linarith⟩, by omega⟩
    · rintro ⟨⟨m₁, j₁⟩, hp₁⟩ _ ⟨⟨m₂, j₂⟩, hp₂⟩ _ hj
      dsimp only at hj
      have hj' : j₁ = j₂ := by omega
      subst hj'
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp₁ hp₂
      have hm1 : (2 * m₁ + 1) * (2 * j₁ + 1) = N := by rw [← hpsi_eq (m₁, j₁), hp₁]
      have hm2 : (2 * m₂ + 1) * (2 * j₁ + 1) = N := by rw [← hpsi_eq (m₂, j₁), hp₂]
      have hmeq : 2 * m₁ + 1 = 2 * m₂ + 1 := Nat.eq_of_mul_eq_mul_right (by omega) (hm1.trans hm2.symm)
      have hm' : m₁ = m₂ := by omega
      exact Subtype.ext (Prod.ext hm' rfl)
    · intro d hd
      obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
      have hd_odd : d % 2 = 1 := by
        by_contra h
        have h2d : 2 ∣ d := by omega
        have h2N : 2 ∣ N := dvd_trans h2d hdvd
        omega
      have hq_odd : (N / d) % 2 = 1 := by
        have hmul : (N / d) * d = N := Nat.div_mul_cancel hdvd
        by_contra h
        have hq0 : (N / d) % 2 = 0 := by omega
        have : ((N / d) * d) % 2 = 0 := by rw [Nat.mul_mod, hq0]; simp
        omega
      refine ⟨⟨((N / d) / 2, d / 2), ?_⟩, Finset.mem_univ _, ?_⟩
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, psi]
        have hmul : (2 * ((N / d) / 2) + 1) * (2 * (d / 2) + 1) = N := by
          rw [show 2 * ((N / d) / 2) + 1 = N / d by omega, show 2 * (d / 2) + 1 = d by omega,
            Nat.div_mul_cancel hdvd]
        rw [hmul]; omega
      · dsimp only; omega
    · rintro ⟨⟨m, j⟩, hp⟩ _
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
      have hmul : (2 * m + 1) * (2 * j + 1) = N := by rw [← hpsi_eq (m, j), hp]
      have hdiv : N / (2 * j + 1) = 2 * m + 1 := by
        rw [← hmul, Nat.mul_div_cancel _ (by omega)]
      rw [hdiv]
  exact hfib

lemma prod_even_s (s : ℕ) (hs : s % 2 = 0) :
    L_odd (s + 2) * S_c s = beta_odd (s + 3) := by
  have h1 : S_c s = ∑' j : ℕ, (c (2 * j + 1) : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ (s + 3) := by
    unfold S_c
    congr 1; ext j
    obtain ⟨m, rfl⟩ : ∃ m, s = 2 * m := ⟨s / 2, by omega⟩
    rw [show j * (2 * m) = 2 * (j * m) by ring, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [h1]
  have hf : Summable (fun m : ℕ => ‖(1 : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ (s + 2)‖) := by
    refine (summable_L_odd (m := s + 2) (by omega)).congr fun m => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hg : Summable (fun j : ℕ => ‖(c (2 * j + 1) : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ (s + 3)‖) := by
    refine (summable_S_c_norm s).congr fun j => ?_
    obtain ⟨m, rfl⟩ : ∃ m, s = 2 * m := ⟨s / 2, by omega⟩
    rw [show j * (2 * m) = 2 * (j * m) by ring, pow_mul, neg_one_sq, one_pow, one_mul]
  unfold L_odd beta_odd
  rw [dirichlet_prod_odd (fun k => (1 : ℝ) / (k : ℝ) ^ (s + 2))
      (fun k => (c k : ℝ) / (k : ℝ) ^ (s + 3)) hf hg]
  congr 1; ext n
  let N := 2 * n + 1
  have hterm : ∑ d ∈ N.divisors,
      (1 / ((N / d : ℕ) : ℝ) ^ (s + 2)) * ((c d : ℝ) / (d : ℝ) ^ (s + 3)) =
      ((∑ d ∈ N.divisors, ((N / d : ℕ) : ℤ) * c d : ℤ) : ℝ) / (N : ℝ) ^ (s + 3) := by
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdvd : d ∣ N := Nat.dvd_of_mem_divisors hd
    have hmul : ((N / d : ℕ) : ℝ) * (d : ℝ) = (N : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdvd
    have hd0 : (d : ℝ) ≠ 0 := by
      have := Nat.pos_of_mem_divisors hd; positivity
    have hq0 : ((N / d : ℕ) : ℝ) ≠ 0 := by
      have : 0 < N / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Nat.pos_of_mem_divisors hd)
      positivity
    rw [← hmul, mul_pow, pow_succ ((N / d : ℕ) : ℝ) (s + 2)]
    field_simp
  rw [hterm, sum_divisors_c_odd N (by omega), chi4_odd_eq_pow]
  simp only [N, Int.cast_pow, Int.cast_neg, Int.cast_one]

lemma prod_odd_s (s : ℕ) (hs : s % 2 = 1) :
    beta_odd (s + 2) * S_c s = L_odd (s + 3) := by
  have h1 : S_c s = ∑' j : ℕ,
      ((chi4 (2 * j + 1) : ℝ) * (c (2 * j + 1) : ℝ)) / ((2 * j + 1 : ℕ) : ℝ) ^ (s + 3) := by
    unfold S_c
    congr 1; ext j
    rw [chi4_odd_eq_pow]
    obtain ⟨m, rfl⟩ : ∃ m, s = 2 * m + 1 := ⟨s / 2, by omega⟩
    have : (-1 : ℝ) ^ (j * (2 * m + 1)) = (-1 : ℝ) ^ j := by
      rw [mul_add, mul_one, pow_add, show j * (2 * m) = 2 * (j * m) by ring,
        pow_mul, neg_one_sq, one_pow, one_mul]
    rw [this]; push_cast; rfl
  have h2 : beta_odd (s + 2) = ∑' m : ℕ,
      (chi4 (2 * m + 1) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ (s + 2) := by
    unfold beta_odd
    congr 1; ext m
    rw [chi4_odd_eq_pow]; push_cast; rfl
  rw [h1, h2]
  have hf : Summable (fun m : ℕ => ‖(chi4 (2 * m + 1) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ (s + 2)‖) := by
    refine (summable_beta_odd_norm (m := s + 2) (by omega)).congr fun m => ?_
    rw [chi4_odd_eq_pow]; push_cast; rfl
  have hg : Summable (fun j : ℕ =>
      ‖((chi4 (2 * j + 1) : ℝ) * (c (2 * j + 1) : ℝ)) / ((2 * j + 1 : ℕ) : ℝ) ^ (s + 3)‖) := by
    refine (summable_S_c_norm s).congr fun j => ?_
    rw [chi4_odd_eq_pow]
    obtain ⟨m, rfl⟩ : ∃ m, s = 2 * m + 1 := ⟨s / 2, by omega⟩
    have : (-1 : ℝ) ^ (j * (2 * m + 1)) = (-1 : ℝ) ^ j := by
      rw [mul_add, mul_one, pow_add, show j * (2 * m) = 2 * (j * m) by ring,
        pow_mul, neg_one_sq, one_pow, one_mul]
    rw [this]; push_cast; rfl
  unfold L_odd
  rw [dirichlet_prod_odd (fun k => (chi4 k : ℝ) / (k : ℝ) ^ (s + 2))
      (fun k => ((chi4 k : ℝ) * (c k : ℝ)) / (k : ℝ) ^ (s + 3)) hf hg]
  congr 1; ext n
  let N := 2 * n + 1
  have hterm : ∑ d ∈ N.divisors,
      ((chi4 (N / d) : ℝ) / ((N / d : ℕ) : ℝ) ^ (s + 2)) *
        (((chi4 d : ℝ) * (c d : ℝ)) / (d : ℝ) ^ (s + 3)) =
      ((chi4 N : ℝ) * ((∑ d ∈ N.divisors, ((N / d : ℕ) : ℤ) * c d : ℤ) : ℝ)) /
        (N : ℝ) ^ (s + 3) := by
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdvd : d ∣ N := Nat.dvd_of_mem_divisors hd
    have hmul : ((N / d : ℕ) : ℝ) * (d : ℝ) = (N : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdvd
    have hchi : (chi4 (N / d) : ℝ) * (chi4 d : ℝ) = (chi4 N : ℝ) := by
      rw [← Int.cast_mul, ← chi4_mul, Nat.div_mul_cancel hdvd]
    have hd0 : (d : ℝ) ≠ 0 := by
      have := Nat.pos_of_mem_divisors hd; positivity
    have hq0 : ((N / d : ℕ) : ℝ) ≠ 0 := by
      have : 0 < N / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Nat.pos_of_mem_divisors hd)
      positivity
    rw [← hchi, ← hmul, mul_pow, pow_succ ((N / d : ℕ) : ℝ) (s + 2)]
    field_simp
  rw [hterm, sum_divisors_c_odd N (by omega), chi4_odd_eq_pow]
  simp only [N, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [← sq, ← pow_mul, mul_comm n 2, pow_mul, neg_one_sq, one_pow]

lemma a_eq_series (s : ℕ) : (a s : ℝ) = 2 / Real.pi * S_c s := by
  have ha : (a s : ℝ) =
      ((E (s + 2) : ℝ) / ((s + 2).factorial : ℝ)) /
      ((E (s + 1) : ℝ) / ((s + 1).factorial : ℝ)) := by
    unfold a
    rw [A_eq_E, B_eq_mul_E]
    push_cast
    rw [Nat.factorial_succ (s + 1)]
    push_cast
    have hE : (E (s + 1) : ℝ) ≠ 0 := by exact_mod_cast (E_pos (s + 1)).ne'
    have hf : ((s + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (s + 1)
    have hs2 : ((s + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [ha]
  have hpi : (Real.pi / 2) ≠ 0 := by positivity
  by_cases hs : s % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, s = 2 * k := ⟨s / 2, by omega⟩
    have hL := L_odd_eq_E (k + 1) (by omega)
    have hB := beta_odd_eq_E (k + 1) (by omega)
    have hP := prod_even_s (2 * k) hs
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, show 2 * k + 2 - 1 = 2 * k + 1 by omega] at hL
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, show 2 * (k + 1) = 2 * k + 2 by omega] at hB
    rw [hL, hB] at hP
    have hE0 : (E (2 * k + 1) : ℝ) ≠ 0 := by exact_mod_cast (E_pos (2 * k + 1)).ne'
    have hpow : (Real.pi / 2) ^ (2 * k + 3) = (Real.pi / 2) ^ (2 * k + 2) * (Real.pi / 2) :=
      pow_succ _ _
    rw [hpow] at hP
    have hpow_ne : (Real.pi / 2) ^ (2 * k + 2) ≠ 0 := pow_ne_zero _ hpi
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp at hP ⊢
    linear_combination -hP
  · obtain ⟨k, rfl⟩ : ∃ k, s = 2 * k + 1 := ⟨s / 2, by omega⟩
    have hB := beta_odd_eq_E (k + 1) (by omega)
    have hL := L_odd_eq_E (k + 2) (by omega)
    have hP := prod_odd_s (2 * k + 1) (by omega)
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega,
      show 2 * (k + 1) = 2 * k + 1 + 1 by omega] at hB
    rw [show 2 * (k + 2) = 2 * k + 1 + 3 by omega,
      show 2 * k + 1 + 3 - 1 = 2 * k + 1 + 2 by omega] at hL
    rw [hL, hB] at hP
    have hE0 : (E (2 * k + 1 + 1) : ℝ) ≠ 0 := by exact_mod_cast (E_pos (2 * k + 1 + 1)).ne'
    have hpow : (Real.pi / 2) ^ (2 * k + 1 + 3) =
        (Real.pi / 2) ^ (2 * k + 1 + 2) * (Real.pi / 2) := pow_succ _ _
    rw [hpow] at hP
    have hpow_ne : (Real.pi / 2) ^ (2 * k + 1 + 2) ≠ 0 := pow_ne_zero _ hpi
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp at hP ⊢
    linear_combination -hP

/-! Part 5: Limit as s → ∞ -/

lemma tendsto_S_c : Filter.Tendsto S_c Filter.atTop (nhds 1) := by
  let M : ℝ := ∑' j : ℕ, ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
  have hMsum : Summable (fun j : ℕ => ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have h := Real.summable_nat_rpow.mpr (show -(3 / 2 : ℝ) < -1 by norm_num)
    exact h.comp_injective (fun a b hab => by omega)
  have hbound : ∀ s : ℕ, |S_c s - 1| ≤ ((1 / 3 : ℝ) ^ s) * M := by
    intro s
    have hsum := (summable_S_c_norm s).of_norm
    have hsplit : S_c s = 1 + ∑' j : ℕ,
        (-1 : ℝ) ^ ((j + 1) * s) * (c (2 * (j + 1) + 1) : ℝ) /
          ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ (s + 3) := by
      unfold S_c
      rw [hsum.tsum_eq_zero_add]
      simp [c_one]
    rw [hsplit, add_sub_cancel_left]
    have htail_norm : Summable (fun j : ℕ =>
        ‖(-1 : ℝ) ^ ((j + 1) * s) * (c (2 * (j + 1) + 1) : ℝ) /
          ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ (s + 3)‖) :=
      (summable_S_c_norm s).comp_injective Nat.succ_injective
    calc |∑' j : ℕ, (-1 : ℝ) ^ ((j + 1) * s) * (c (2 * (j + 1) + 1) : ℝ) /
            ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ (s + 3)|
        ≤ ∑' j : ℕ, ‖(-1 : ℝ) ^ ((j + 1) * s) * (c (2 * (j + 1) + 1) : ℝ) /
            ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ (s + 3)‖ := by
          simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm htail_norm
      _ ≤ ∑' j : ℕ, ((1 / 3 : ℝ) ^ s) * ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
          refine Summable.tsum_le_tsum (fun j => ?_) htail_norm (hMsum.mul_left _)
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_pow, Nat.abs_cast]
          have h3 : (3 : ℝ) ≤ ((2 * (j + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ 2 * (j + 1) + 1 by omega)
          have hpos : (0 : ℝ) < ((2 * (j + 1) + 1 : ℕ) : ℝ) := by positivity
          have hc := abs_c_le_rpow (2 * (j + 1) + 1) (by omega)
          calc |(c (2 * (j + 1) + 1) : ℝ)| / ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ (s + 3)
              ≤ ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) /
                (((2 * (j + 1) + 1 : ℕ) : ℝ) ^ s * ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ 3) := by
                  rw [← pow_add]; gcongr
            _ = (1 / ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ s) *
                (((2 * (j + 1) + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) /
                  ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ (3 : ℕ)) := by ring
            _ ≤ ((1 / 3 : ℝ) ^ s) * ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
                have hrp : ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) /
                    ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ (3 : ℕ) =
                    ((2 * (j + 1) + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_sub hpos]; norm_num
                rw [hrp, one_div_pow]
                gcongr
      _ = ((1 / 3 : ℝ) ^ s) * M := tsum_mul_left
  have hlim0 : Filter.Tendsto (fun s : ℕ => ((1 / 3 : ℝ) ^ s) * M) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun s : ℕ => (1 / 3 : ℝ) ^ s) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h1.mul_const M
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => by simpa [Real.norm_eq_abs] using hbound s) hlim0

end OMA.P_mo_452239

theorem OMA.solution : type_of% @OMA.S_mo_452239.main := by
  refine ⟨?_, fun s => OMA.P_mo_452239.a_eq_series s⟩
  have h := (OMA.P_mo_452239.tendsto_S_c).const_mul (2 / Real.pi)
  rw [mul_one] at h
  exact h.congr (fun s => (OMA.P_mo_452239.a_eq_series s).symm)
