import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1_H1_R1_H1_R1
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Little (1975), Easy Direction: Det-Extremal Bipartite Graphs Are Central-`K_{3,3}`-Subdivision-Free

Proof of `OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1_H1_R1_H1_R1.H3`.

Given a central bipartite subdivision of `K_{3,3}` in `adj`, define:
- the base bijection `B : Equiv.Perm (Fin k)` sending `u i ↦ v i`, `pA i j t ↦ pB i j t`, and
  remaining vertices `a ↦ σ a`;
- for each path `(i, j)`, the shift cycle `C i j : Equiv.Perm (Fin k)` cycling
  `u i ↦ pA i j 0 ↦ ... ↦ pA i j (r i j - 1) ↦ u i` (or `1` if `r i j = 0`).

For each of the 6 permutations `π ∈ S_3` realized on `{u 0, u 1, u 2}` as a product `U_π` of swaps,
`M_π = B * U_π * C 0 (π 0) * C 1 (π 1) * C 2 (π 2)` is a valid perfect matching of `adj`.
Taking the product of `(Equiv.Perm.sign M_π : ℤ) = s` over all 6 permutations `π ∈ S_3`:
`sign(B)` appears 6 times, every `sign(C i j)` appears twice (once for each `π` with `π i = j`),
and the 6 permutations `U_π` have 3 signs `+1` and 3 signs `-1`. Since `(x : ℤ)^2 = 1` for every
`x : ℤˣ`, this yields `s^6 = -1`, contradicting `0 ≤ (s^3)^2 = s^6`.
-/

namespace LittleH3Proof

open scoped Classical

private lemma units_int_sq (x : ℤˣ) : (x : ℤ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> rfl

theorem little_k33 :
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1_H1_R1_H1_R1.H3 := by
  intro k adj ⟨s, hs⟩ ⟨u, v, r, pA, pB, σ, hu_inj, hv_inj, hadj, hdisj, hp_inj, hσ⟩
  let Idx := Σ p : Fin 3 × Fin 3, Fin (r p.1 p.2)
  let pA' : Idx → Fin k := fun x => pA x.1.1 x.1.2 x.2
  let pB' : Idx → Fin k := fun x => pB x.1.1 x.1.2 x.2
  have hpA'_inj : Function.Injective pA' := by
    rintro ⟨⟨i₁, j₁⟩, t₁⟩ ⟨⟨i₂, j₂⟩, t₂⟩ h
    obtain ⟨rfl, rfl, ht⟩ := hp_inj i₁ j₁ t₁ i₂ j₂ t₂ (Or.inl h)
    exact Sigma.ext rfl (heq_of_eq (Fin.ext ht))
  have hpB'_inj : Function.Injective pB' := by
    rintro ⟨⟨i₁, j₁⟩, t₁⟩ ⟨⟨i₂, j₂⟩, t₂⟩ h
    obtain ⟨rfl, rfl, ht⟩ := hp_inj i₁ j₁ t₁ i₂ j₂ t₂ (Or.inr h)
    exact Sigma.ext rfl (heq_of_eq (Fin.ext ht))
  let B_fun (a : Fin k) : Fin k :=
    if hu : ∃ i, a = u i then v (Classical.choose hu)
    else if hp : ∃ x : Idx, a = pA' x then pB' (Classical.choose hp)
    else σ a
  have hB_u : ∀ i, B_fun (u i) = v i := by
    intro i
    have hu : ∃ i', u i = u i' := ⟨i, rfl⟩
    simp only [B_fun, dif_pos hu]
    congr 1
    exact hu_inj (Classical.choose_spec hu).symm
  have hB_pA : ∀ (i j : Fin 3) (t : Fin (r i j)), B_fun (pA i j t) = pB i j t := by
    intro i j t
    have hnu : ¬ ∃ i', pA i j t = u i' := by
      rintro ⟨i', hi'⟩
      exact (hdisj i j t).1 i' hi'
    have hp : ∃ x : Idx, pA i j t = pA' x := ⟨⟨⟨i, j⟩, t⟩, rfl⟩
    simp only [B_fun, dif_neg hnu, dif_pos hp]
    have hx : Classical.choose hp = ⟨⟨i, j⟩, t⟩ :=
      hpA'_inj (Classical.choose_spec hp).symm
    rw [hx]
  have hB_rem : ∀ a, (∀ i, a ≠ u i) → (∀ i j t, a ≠ pA i j t) → B_fun a = σ a := by
    intro a hau hap
    have hnu : ¬ ∃ i, a = u i := by rintro ⟨i, rfl⟩; exact hau i rfl
    have hnp : ¬ ∃ x : Idx, a = pA' x := by
      rintro ⟨⟨⟨i, j⟩, t⟩, rfl⟩; exact hap i j t rfl
    simp only [B_fun, dif_neg hnu, dif_neg hnp]
  have hB_inj : Function.Injective B_fun := by
    intro a₁ a₂ h
    by_cases hu₁ : ∃ i, a₁ = u i
    · obtain ⟨i₁, rfl⟩ := hu₁
      rw [hB_u] at h
      by_cases hu₂ : ∃ i, a₂ = u i
      · obtain ⟨i₂, rfl⟩ := hu₂
        rw [hB_u] at h
        rw [hv_inj h]
      · by_cases hp₂ : ∃ x : Idx, a₂ = pA' x
        · obtain ⟨⟨⟨i₂, j₂⟩, t₂⟩, rfl⟩ := hp₂
          change v i₁ = B_fun (pA i₂ j₂ t₂) at h
          rw [hB_pA] at h
          exact False.elim ((hdisj i₂ j₂ t₂).2 i₁ h.symm)
        · have hrem₂ : B_fun a₂ = σ a₂ := hB_rem a₂
            (fun i hi => hu₂ ⟨i, hi⟩)
            (fun i j t ht => hp₂ ⟨⟨⟨i, j⟩, t⟩, ht⟩)
          rw [hrem₂] at h
          have hσ₂ := hσ a₂ (fun i hi => hu₂ ⟨i, hi⟩) (fun i j t ht => hp₂ ⟨⟨⟨i, j⟩, t⟩, ht⟩)
          exact False.elim (hσ₂.2.1 i₁ h.symm)
    · by_cases hp₁ : ∃ x : Idx, a₁ = pA' x
      · obtain ⟨⟨⟨i₁, j₁⟩, t₁⟩, rfl⟩ := hp₁
        change B_fun (pA i₁ j₁ t₁) = B_fun a₂ at h
        rw [hB_pA] at h
        by_cases hu₂ : ∃ i, a₂ = u i
        · obtain ⟨i₂, rfl⟩ := hu₂
          rw [hB_u] at h
          exact False.elim ((hdisj i₁ j₁ t₁).2 i₂ h)
        · by_cases hp₂ : ∃ x : Idx, a₂ = pA' x
          · obtain ⟨⟨⟨i₂, j₂⟩, t₂⟩, rfl⟩ := hp₂
            change pB i₁ j₁ t₁ = B_fun (pA i₂ j₂ t₂) at h
            rw [hB_pA] at h
            have hx := hpB'_inj (a₁ := ⟨⟨i₁, j₁⟩, t₁⟩) (a₂ := ⟨⟨i₂, j₂⟩, t₂⟩) h
            exact congrArg pA' hx
          · have hrem₂ : B_fun a₂ = σ a₂ := hB_rem a₂
              (fun i hi => hu₂ ⟨i, hi⟩)
              (fun i j t ht => hp₂ ⟨⟨⟨i, j⟩, t⟩, ht⟩)
            rw [hrem₂] at h
            have hσ₂ := hσ a₂ (fun i hi => hu₂ ⟨i, hi⟩) (fun i j t ht => hp₂ ⟨⟨⟨i, j⟩, t⟩, ht⟩)
            exact False.elim (hσ₂.2.2 i₁ j₁ t₁ h.symm)
      · have hrem₁ : B_fun a₁ = σ a₁ := hB_rem a₁
          (fun i hi => hu₁ ⟨i, hi⟩)
          (fun i j t ht => hp₁ ⟨⟨⟨i, j⟩, t⟩, ht⟩)
        have hσ₁ := hσ a₁ (fun i hi => hu₁ ⟨i, hi⟩) (fun i j t ht => hp₁ ⟨⟨⟨i, j⟩, t⟩, ht⟩)
        rw [hrem₁] at h
        by_cases hu₂ : ∃ i, a₂ = u i
        · obtain ⟨i₂, rfl⟩ := hu₂
          rw [hB_u] at h
          exact False.elim (hσ₁.2.1 i₂ h)
        · by_cases hp₂ : ∃ x : Idx, a₂ = pA' x
          · obtain ⟨⟨⟨i₂, j₂⟩, t₂⟩, rfl⟩ := hp₂
            change σ a₁ = B_fun (pA i₂ j₂ t₂) at h
            rw [hB_pA] at h
            exact False.elim (hσ₁.2.2 i₂ j₂ t₂ h)
          · have hrem₂ : B_fun a₂ = σ a₂ := hB_rem a₂
              (fun i hi => hu₂ ⟨i, hi⟩)
              (fun i j t ht => hp₂ ⟨⟨⟨i, j⟩, t⟩, ht⟩)
            rw [hrem₂] at h
            exact σ.injective h
  let B : Equiv.Perm (Fin k) := Equiv.ofBijective B_fun (Finite.injective_iff_bijective.mp hB_inj)
  let C_fun (i j : Fin 3) (a : Fin k) : Fin k :=
    if hr : 0 < r i j then
      if a = u i then pA i j ⟨0, hr⟩
      else if ht : ∃ t : Fin (r i j), a = pA i j t then
        let t := Classical.choose ht
        if ht1 : t.1 + 1 < r i j then pA i j ⟨t.1 + 1, ht1⟩ else u i
      else a
    else a
  have hC_zero : ∀ i j, r i j = 0 → ∀ a, C_fun i j a = a := by
    intro i j hr0 a
    simp only [C_fun, hr0, Nat.lt_irrefl, dite_false]
  have hC_u : ∀ i j (hr : 0 < r i j), C_fun i j (u i) = pA i j ⟨0, hr⟩ := by
    intro i j hr
    simp only [C_fun, dif_pos hr, ite_true]
  have hC_pA : ∀ i j (t : Fin (r i j)),
      C_fun i j (pA i j t) = if ht1 : t.1 + 1 < r i j then pA i j ⟨t.1 + 1, ht1⟩ else u i := by
    intro i j t
    have hr : 0 < r i j := Nat.lt_of_le_of_lt (Nat.zero_le t.1) t.2
    have hne : pA i j t ≠ u i := (hdisj i j t).1 i
    have ht : ∃ t' : Fin (r i j), pA i j t = pA i j t' := ⟨t, rfl⟩
    simp only [C_fun, dif_pos hr, if_neg hne, dif_pos ht]
    have hchoose : Classical.choose ht = t := by
      have hspec := (Classical.choose_spec ht).symm
      obtain ⟨_, _, hval⟩ := hp_inj i j (Classical.choose ht) i j t (Or.inl hspec)
      exact Fin.ext hval
    rw [hchoose]
  have hC_other : ∀ i j a, a ≠ u i → (∀ t : Fin (r i j), a ≠ pA i j t) → C_fun i j a = a := by
    intro i j a hau hap
    by_cases hr : 0 < r i j
    · have hnt : ¬ ∃ t : Fin (r i j), a = pA i j t := by rintro ⟨t, rfl⟩; exact hap t rfl
      simp only [C_fun, dif_pos hr, if_neg hau, dif_neg hnt]
    · simp only [C_fun, dif_neg hr]
  have hC_inj : ∀ i j, Function.Injective (C_fun i j) := by
    intro i j a₁ a₂ h
    by_cases hr : 0 < r i j
    · by_cases hu₁ : a₁ = u i
      · subst hu₁
        rw [hC_u i j hr] at h
        by_cases hu₂ : a₂ = u i
        · exact hu₂.symm
        · by_cases ht₂ : ∃ t : Fin (r i j), a₂ = pA i j t
          · obtain ⟨t₂, rfl⟩ := ht₂
            rw [hC_pA] at h
            split_ifs at h with ht2
            · obtain ⟨_, _, hval⟩ := hp_inj i j ⟨0, hr⟩ i j ⟨t₂.1 + 1, ht2⟩ (Or.inl h)
              simp at hval
            · exact False.elim ((hdisj i j ⟨0, hr⟩).1 i h)
          · rw [hC_other i j a₂ hu₂ (fun t ht => ht₂ ⟨t, ht⟩)] at h
            exact False.elim (ht₂ ⟨⟨0, hr⟩, h.symm⟩)
      · by_cases ht₁ : ∃ t : Fin (r i j), a₁ = pA i j t
        · obtain ⟨t₁, rfl⟩ := ht₁
          rw [hC_pA] at h
          by_cases hu₂ : a₂ = u i
          · subst hu₂
            rw [hC_u i j hr] at h
            split_ifs at h with ht1
            · obtain ⟨_, _, hval⟩ := hp_inj i j ⟨t₁.1 + 1, ht1⟩ i j ⟨0, hr⟩ (Or.inl h)
              simp at hval
            · exact False.elim ((hdisj i j ⟨0, hr⟩).1 i h.symm)
          · by_cases ht₂ : ∃ t : Fin (r i j), a₂ = pA i j t
            · obtain ⟨t₂, rfl⟩ := ht₂
              rw [hC_pA] at h
              by_cases ht1 : t₁.1 + 1 < r i j <;> by_cases ht2 : t₂.1 + 1 < r i j
              · simp only [dif_pos ht1, dif_pos ht2] at h
                obtain ⟨_, _, hval⟩ := hp_inj i j ⟨t₁.1 + 1, ht1⟩ i j ⟨t₂.1 + 1, ht2⟩ (Or.inl h)
                have : t₁ = t₂ := Fin.ext (by simpa using hval)
                rw [this]
              · simp only [dif_pos ht1, dif_neg ht2] at h
                exact False.elim ((hdisj i j ⟨t₁.1 + 1, ht1⟩).1 i h)
              · simp only [dif_neg ht1, dif_pos ht2] at h
                exact False.elim ((hdisj i j ⟨t₂.1 + 1, ht2⟩).1 i h.symm)
              · have h1lt := t₁.2
                have h2lt := t₂.2
                have : t₁ = t₂ := Fin.ext (by omega)
                rw [this]
            · rw [hC_other i j a₂ hu₂ (fun t ht => ht₂ ⟨t, ht⟩)] at h
              split_ifs at h with ht1
              · exact False.elim (ht₂ ⟨⟨t₁.1 + 1, ht1⟩, h.symm⟩)
              · exact False.elim (hu₂ h.symm)
        · rw [hC_other i j a₁ hu₁ (fun t ht => ht₁ ⟨t, ht⟩)] at h
          by_cases hu₂ : a₂ = u i
          · subst hu₂
            rw [hC_u i j hr] at h
            exact False.elim (ht₁ ⟨⟨0, hr⟩, h⟩)
          · by_cases ht₂ : ∃ t : Fin (r i j), a₂ = pA i j t
            · obtain ⟨t₂, rfl⟩ := ht₂
              rw [hC_pA] at h
              split_ifs at h with ht2
              · exact False.elim (ht₁ ⟨⟨t₂.1 + 1, ht2⟩, h⟩)
              · exact False.elim (hu₁ h)
            · rw [hC_other i j a₂ hu₂ (fun t ht => ht₂ ⟨t, ht⟩)] at h
              exact h
    · have hr0 : r i j = 0 := by omega
      rw [hC_zero i j hr0 a₁, hC_zero i j hr0 a₂] at h
      exact h
  let C (i j : Fin 3) : Equiv.Perm (Fin k) :=
    Equiv.ofBijective (C_fun i j) (Finite.injective_iff_bijective.mp (hC_inj i j))
  have hC_fix_u : ∀ i j i', i' ≠ i → C i j (u i') = u i' := by
    intro i j i' hne
    exact hC_other i j (u i') (fun h => hne (hu_inj h)) (fun t h => (hdisj i j t).1 i' h.symm)
  have hC_fix_pA : ∀ i j i' j' (t' : Fin (r i' j')), (i' ≠ i ∨ j' ≠ j) →
      C i j (pA i' j' t') = pA i' j' t' := by
    intro i j i' j' t' hne
    refine hC_other i j (pA i' j' t') ((hdisj i' j' t').1 i) (fun t h => ?_)
    obtain ⟨hi, hj, _⟩ := hp_inj i' j' t' i j t (Or.inl h)
    rcases hne with hne | hne
    · exact hne hi
    · exact hne hj
  have hM_adj : ∀ (j0 j1 j2 : Fin 3) (U : Equiv.Perm (Fin k)),
      U (u 0) = u j0 → U (u 1) = u j1 → U (u 2) = u j2 →
      (∀ i j t, U (pA i j t) = pA i j t) →
      (∀ a, (∀ i, a ≠ u i) → (∀ i j t, a ≠ pA i j t) → U a = a) →
      ∀ a, adj a ((B * U * C 0 j0 * C 1 j1 * C 2 j2) a) := by
    intro j0 j1 j2 U hU0 hU1 hU2 hUpA hUrem a
    have eval_u : ∀ (i ji : Fin 3), U (u i) = u ji →
        adj (u i) (B (U (C i ji (u i)))) := by
      intro i ji hUi
      by_cases hr : r i ji = 0
      · change adj (u i) (B_fun (U (C_fun i ji (u i))))
        rw [hC_zero i ji hr, hUi, hB_u]
        exact (hadj i ji).1 hr
      · have hrpos : 0 < r i ji := Nat.pos_of_ne_zero hr
        change adj (u i) (B_fun (U (C_fun i ji (u i))))
        rw [hC_u i ji hrpos, hUpA, hB_pA]
        exact ((hadj i ji).2.1 hrpos).1
    have eval_pA : ∀ (i ji : Fin 3) (t : Fin (r i ji)), U (u i) = u ji →
        adj (pA i ji t) (B (U (C i ji (pA i ji t)))) := by
      intro i ji t hUi
      change adj (pA i ji t) (B_fun (U (C_fun i ji (pA i ji t))))
      rw [hC_pA]
      split_ifs with ht1
      · rw [hUpA, hB_pA]
        exact (hadj i ji).2.2.2 t.1 ht1
      · rw [hUi, hB_u]
        have ht_lt : t.1 < r i ji := t.2
        have hrpos : 0 < r i ji := by omega
        have hteq : t = ⟨r i ji - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hteq]
        exact ((hadj i ji).2.1 hrpos).2
    by_cases hau : ∃ i, a = u i
    · obtain ⟨i, rfl⟩ := hau
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      rcases hi3 with rfl | rfl | rfl
      · simp only [Equiv.Perm.mul_apply]
        rw [hC_fix_u 2 j2 0 (by decide), hC_fix_u 1 j1 0 (by decide)]
        exact eval_u 0 j0 hU0
      · simp only [Equiv.Perm.mul_apply]
        rw [hC_fix_u 2 j2 1 (by decide)]
        have hstep : C 0 j0 (C 1 j1 (u 1)) = C 1 j1 (u 1) := by
          by_cases hr : r 1 j1 = 0
          · change C 0 j0 (C_fun 1 j1 (u 1)) = C_fun 1 j1 (u 1)
            rw [hC_zero 1 j1 hr]
            exact hC_fix_u 0 j0 1 (by decide)
          · have hrpos : 0 < r 1 j1 := Nat.pos_of_ne_zero hr
            change C 0 j0 (C_fun 1 j1 (u 1)) = C_fun 1 j1 (u 1)
            rw [hC_u 1 j1 hrpos]
            exact hC_fix_pA 0 j0 1 j1 ⟨0, hrpos⟩ (Or.inl (by decide))
        rw [hstep]
        exact eval_u 1 j1 hU1
      · simp only [Equiv.Perm.mul_apply]
        have hstep1 : C 1 j1 (C 2 j2 (u 2)) = C 2 j2 (u 2) := by
          by_cases hr : r 2 j2 = 0
          · change C 1 j1 (C_fun 2 j2 (u 2)) = C_fun 2 j2 (u 2)
            rw [hC_zero 2 j2 hr]
            exact hC_fix_u 1 j1 2 (by decide)
          · have hrpos : 0 < r 2 j2 := Nat.pos_of_ne_zero hr
            change C 1 j1 (C_fun 2 j2 (u 2)) = C_fun 2 j2 (u 2)
            rw [hC_u 2 j2 hrpos]
            exact hC_fix_pA 1 j1 2 j2 ⟨0, hrpos⟩ (Or.inl (by decide))
        have hstep0 : C 0 j0 (C 2 j2 (u 2)) = C 2 j2 (u 2) := by
          by_cases hr : r 2 j2 = 0
          · change C 0 j0 (C_fun 2 j2 (u 2)) = C_fun 2 j2 (u 2)
            rw [hC_zero 2 j2 hr]
            exact hC_fix_u 0 j0 2 (by decide)
          · have hrpos : 0 < r 2 j2 := Nat.pos_of_ne_zero hr
            change C 0 j0 (C_fun 2 j2 (u 2)) = C_fun 2 j2 (u 2)
            rw [hC_u 2 j2 hrpos]
            exact hC_fix_pA 0 j0 2 j2 ⟨0, hrpos⟩ (Or.inl (by decide))
        rw [hstep1, hstep0]
        exact eval_u 2 j2 hU2
    · by_cases hap : ∃ x : Idx, a = pA' x
      · obtain ⟨⟨⟨i, j⟩, t⟩, rfl⟩ := hap
        simp only [Equiv.Perm.mul_apply]
        change adj (pA i j t) (B (U (C 0 j0 (C 1 j1 (C 2 j2 (pA i j t))))))
        have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
        rcases hi3 with rfl | rfl | rfl
        · by_cases hj : j = j0
          · subst hj
            rw [hC_fix_pA 2 j2 0 j t (Or.inl (by decide)),
                hC_fix_pA 1 j1 0 j t (Or.inl (by decide))]
            exact eval_pA 0 j t hU0
          · rw [hC_fix_pA 2 j2 0 j t (Or.inl (by decide)),
                hC_fix_pA 1 j1 0 j t (Or.inl (by decide)),
                hC_fix_pA 0 j0 0 j t (Or.inr hj),
                hUpA]
            change adj (pA 0 j t) (B_fun (pA 0 j t))
            rw [hB_pA]
            exact (hadj 0 j).2.2.1 t
        · by_cases hj : j = j1
          · subst hj
            rw [hC_fix_pA 2 j2 1 j t (Or.inl (by decide))]
            have hstep : C 0 j0 (C 1 j (pA 1 j t)) = C 1 j (pA 1 j t) := by
              change C 0 j0 (C_fun 1 j (pA 1 j t)) = C_fun 1 j (pA 1 j t)
              rw [hC_pA]
              split_ifs with ht1
              · exact hC_fix_pA 0 j0 1 j ⟨t.1 + 1, ht1⟩ (Or.inl (by decide))
              · exact hC_fix_u 0 j0 1 (by decide)
            rw [hstep]
            exact eval_pA 1 j t hU1
          · rw [hC_fix_pA 2 j2 1 j t (Or.inl (by decide)),
                hC_fix_pA 1 j1 1 j t (Or.inr hj),
                hC_fix_pA 0 j0 1 j t (Or.inl (by decide)),
                hUpA]
            change adj (pA 1 j t) (B_fun (pA 1 j t))
            rw [hB_pA]
            exact (hadj 1 j).2.2.1 t
        · by_cases hj : j = j2
          · subst hj
            have hstep1 : C 1 j1 (C 2 j (pA 2 j t)) = C 2 j (pA 2 j t) := by
              change C 1 j1 (C_fun 2 j (pA 2 j t)) = C_fun 2 j (pA 2 j t)
              rw [hC_pA]
              split_ifs with ht1
              · exact hC_fix_pA 1 j1 2 j ⟨t.1 + 1, ht1⟩ (Or.inl (by decide))
              · exact hC_fix_u 1 j1 2 (by decide)
            have hstep0 : C 0 j0 (C 2 j (pA 2 j t)) = C 2 j (pA 2 j t) := by
              change C 0 j0 (C_fun 2 j (pA 2 j t)) = C_fun 2 j (pA 2 j t)
              rw [hC_pA]
              split_ifs with ht1
              · exact hC_fix_pA 0 j0 2 j ⟨t.1 + 1, ht1⟩ (Or.inl (by decide))
              · exact hC_fix_u 0 j0 2 (by decide)
            rw [hstep1, hstep0]
            exact eval_pA 2 j t hU2
          · rw [hC_fix_pA 2 j2 2 j t (Or.inr hj),
                hC_fix_pA 1 j1 2 j t (Or.inl (by decide)),
                hC_fix_pA 0 j0 2 j t (Or.inl (by decide)),
                hUpA]
            change adj (pA 2 j t) (B_fun (pA 2 j t))
            rw [hB_pA]
            exact (hadj 2 j).2.2.1 t
      · have hau' : ∀ i, a ≠ u i := fun i hi => hau ⟨i, hi⟩
        have hap' : ∀ i j t, a ≠ pA i j t := fun i j t ht => hap ⟨⟨⟨i, j⟩, t⟩, ht⟩
        simp only [Equiv.Perm.mul_apply]
        have hc2 : C 2 j2 a = a := hC_other 2 j2 a (hau' 2) (hap' 2 j2)
        have hc1 : C 1 j1 a = a := hC_other 1 j1 a (hau' 1) (hap' 1 j1)
        have hc0 : C 0 j0 a = a := hC_other 0 j0 a (hau' 0) (hap' 0 j0)
        rw [hc2, hc1, hc0, hUrem a hau' hap']
        change adj a (B_fun a)
        rw [hB_rem a hau' hap']
        exact (hσ a hau' hap').1
  have hu01 : u 0 ≠ u 1 := fun h => by have := hu_inj h; contradiction
  have hu02 : u 0 ≠ u 2 := fun h => by have := hu_inj h; contradiction
  have hu12 : u 1 ≠ u 2 := fun h => by have := hu_inj h; contradiction
  have hswap_pA : ∀ (x y : Fin 3) (i j : Fin 3) (t : Fin (r i j)),
      Equiv.swap (u x) (u y) (pA i j t) = pA i j t := fun x y i j t =>
    Equiv.swap_apply_of_ne_of_ne ((hdisj i j t).1 x) ((hdisj i j t).1 y)
  have hswap_rem : ∀ (x y : Fin 3) (a : Fin k),
      (∀ i, a ≠ u i) → Equiv.swap (u x) (u y) a = a := fun x y a ha =>
    Equiv.swap_apply_of_ne_of_ne (ha x) (ha y)
  let b : ℤ := (Equiv.Perm.sign B : ℤ)
  let c : Fin 3 → Fin 3 → ℤ := fun i j => (Equiv.Perm.sign (C i j) : ℤ)
  have hb_sq : b ^ 2 = 1 := units_int_sq (Equiv.Perm.sign B)
  have hc_sq : ∀ i j, c i j ^ 2 = 1 := fun i j => units_int_sq (Equiv.Perm.sign (C i j))
  have hs1 : b * c 0 0 * c 1 1 * c 2 2 = s := by
    have h := hs (B * 1 * C 0 0 * C 1 1 * C 2 2)
      (hM_adj 0 1 2 1 rfl rfl rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl))
    simpa [b, c, map_mul, Units.val_mul, mul_assoc] using h
  have hs2 : -(b * c 0 1 * c 1 0 * c 2 2) = s := by
    have h := hs (B * Equiv.swap (u 0) (u 1) * C 0 1 * C 1 0 * C 2 2)
      (hM_adj 1 0 2 (Equiv.swap (u 0) (u 1))
        (Equiv.swap_apply_left _ _)
        (Equiv.swap_apply_right _ _)
        (Equiv.swap_apply_of_ne_of_ne hu02.symm hu12.symm)
        (hswap_pA 0 1) (fun a hau _ => hswap_rem 0 1 a hau))
    have hsign : Equiv.Perm.sign (Equiv.swap (u 0) (u 1)) = -1 := Equiv.Perm.sign_swap hu01
    simpa [b, c, map_mul, hsign, Units.val_mul, mul_assoc] using h
  have hs3 : -(b * c 0 0 * c 1 2 * c 2 1) = s := by
    have h := hs (B * Equiv.swap (u 1) (u 2) * C 0 0 * C 1 2 * C 2 1)
      (hM_adj 0 2 1 (Equiv.swap (u 1) (u 2))
        (Equiv.swap_apply_of_ne_of_ne hu01 hu02)
        (Equiv.swap_apply_left _ _)
        (Equiv.swap_apply_right _ _)
        (hswap_pA 1 2) (fun a hau _ => hswap_rem 1 2 a hau))
    have hsign : Equiv.Perm.sign (Equiv.swap (u 1) (u 2)) = -1 := Equiv.Perm.sign_swap hu12
    simpa [b, c, map_mul, hsign, Units.val_mul, mul_assoc] using h
  have hs4 : -(b * c 0 2 * c 1 1 * c 2 0) = s := by
    have h := hs (B * Equiv.swap (u 0) (u 2) * C 0 2 * C 1 1 * C 2 0)
      (hM_adj 2 1 0 (Equiv.swap (u 0) (u 2))
        (Equiv.swap_apply_left _ _)
        (Equiv.swap_apply_of_ne_of_ne hu01.symm hu12)
        (Equiv.swap_apply_right _ _)
        (hswap_pA 0 2) (fun a hau _ => hswap_rem 0 2 a hau))
    have hsign : Equiv.Perm.sign (Equiv.swap (u 0) (u 2)) = -1 := Equiv.Perm.sign_swap hu02
    simpa [b, c, map_mul, hsign, Units.val_mul, mul_assoc] using h
  have hs5 : b * c 0 1 * c 1 2 * c 2 0 = s := by
    let U5 : Equiv.Perm (Fin k) := Equiv.swap (u 0) (u 1) * Equiv.swap (u 1) (u 2)
    have h := hs (B * U5 * C 0 1 * C 1 2 * C 2 0)
      (hM_adj 1 2 0 U5
        (by simp [U5, Equiv.swap_apply_of_ne_of_ne hu01 hu02, Equiv.swap_apply_left])
        (by simp [U5, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hu02.symm hu12.symm])
        (by simp [U5, Equiv.swap_apply_right])
        (fun i j t => by simp [U5, hswap_pA])
        (fun a hau _ => by simp [U5, hswap_rem 1 2 a hau, hswap_rem 0 1 a hau]))
    have hsign : Equiv.Perm.sign U5 = 1 := by
      simp [U5, map_mul, Equiv.Perm.sign_swap hu01, Equiv.Perm.sign_swap hu12]
    simpa [b, c, map_mul, hsign, Units.val_mul, mul_assoc] using h
  have hs6 : b * c 0 2 * c 1 0 * c 2 1 = s := by
    let U6 : Equiv.Perm (Fin k) := Equiv.swap (u 1) (u 2) * Equiv.swap (u 0) (u 1)
    have h := hs (B * U6 * C 0 2 * C 1 0 * C 2 1)
      (hM_adj 2 0 1 U6
        (by simp [U6, Equiv.swap_apply_left])
        (by simp [U6, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hu01 hu02])
        (by simp [U6, Equiv.swap_apply_of_ne_of_ne hu02.symm hu12.symm, Equiv.swap_apply_right])
        (fun i j t => by simp [U6, hswap_pA])
        (fun a hau _ => by simp [U6, hswap_rem 0 1 a hau, hswap_rem 1 2 a hau]))
    have hsign : Equiv.Perm.sign U6 = 1 := by
      simp [U6, map_mul, Equiv.Perm.sign_swap hu01, Equiv.Perm.sign_swap hu12]
    simpa [b, c, map_mul, hsign, Units.val_mul, mul_assoc] using h
  have hprod : s ^ 6 = -1 := by
    have hmul :
        (b * c 0 0 * c 1 1 * c 2 2) *
        (-(b * c 0 1 * c 1 0 * c 2 2)) *
        (-(b * c 0 0 * c 1 2 * c 2 1)) *
        (-(b * c 0 2 * c 1 1 * c 2 0)) *
        (b * c 0 1 * c 1 2 * c 2 0) *
        (b * c 0 2 * c 1 0 * c 2 1) = s ^ 6 := by
      rw [hs1, hs2, hs3, hs4, hs5, hs6]
      ring
    calc s ^ 6
        = (b * c 0 0 * c 1 1 * c 2 2) *
          (-(b * c 0 1 * c 1 0 * c 2 2)) *
          (-(b * c 0 0 * c 1 2 * c 2 1)) *
          (-(b * c 0 2 * c 1 1 * c 2 0)) *
          (b * c 0 1 * c 1 2 * c 2 0) *
          (b * c 0 2 * c 1 0 * c 2 1) := hmul.symm
      _ = -((b ^ 2) ^ 3 * (c 0 0 ^ 2) * (c 0 1 ^ 2) * (c 0 2 ^ 2) *
            (c 1 0 ^ 2) * (c 1 1 ^ 2) * (c 1 2 ^ 2) *
            (c 2 0 ^ 2) * (c 2 1 ^ 2) * (c 2 2 ^ 2)) := by ring
      _ = -1 := by
          rw [hb_sq, hc_sq 0 0, hc_sq 0 1, hc_sq 0 2, hc_sq 1 0, hc_sq 1 1, hc_sq 1 2,
              hc_sq 2 0, hc_sq 2 1, hc_sq 2 2]
          norm_num
  have hnonneg : 0 ≤ s ^ 6 := by
    have : s ^ 6 = (s ^ 3) * (s ^ 3) := by ring
    rw [this]
    exact mul_self_nonneg (s ^ 3)
  linarith

end LittleH3Proof

theorem OMA.solution :
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R2_H2_R1_H1_R1_H1_R1.H3 :=
  LittleH3Proof.little_k33
