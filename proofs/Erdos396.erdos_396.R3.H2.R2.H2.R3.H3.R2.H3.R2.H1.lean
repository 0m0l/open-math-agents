import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R2

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R2.H3.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R2.H3.R2
-- Credit: @ryanchard

namespace OMA.E396R2H1

open Finset

/-- A subset of `range T` whose elements are pairwise congruent mod `q` has at most
`T / q + 1` elements. -/
lemma sep_card (T q : ℕ) (_hq : 0 < q) (S : Finset ℕ) (hS : S ⊆ range T)
    (hmod : ∀ a ∈ S, ∀ b ∈ S, a % q = b % q) : S.card ≤ T / q + 1 := by
  have h : S.card ≤ (range (T / q + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun t => t / q)
    · intro a ha
      have haT := mem_range.mp (hS ha)
      have hlt : a / q < T / q + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
      simpa using hlt
    · intro a ha b hb hab
      have hab' : a / q = b / q := hab
      have h1 := Nat.div_add_mod a q
      have h2 := Nat.div_add_mod b q
      rw [← h1, ← h2, hab', hmod a ha b hb]
  simpa using h

lemma sum_div_sq (T B : ℕ) (hB : 1 ≤ B) :
    ∀ S, B ≤ S → ∑ n ∈ Ioc B S, T / n ^ 2 + T / S ≤ T / B := by
  intro S hS
  induction S, hS using Nat.le_induction with
  | base => simp
  | succ S hBS ih =>
    rw [Finset.sum_Ioc_succ_top (by omega)]
    have key : T / (S + 1) ^ 2 + T / (S + 1) ≤ T / S := by
      have hS0 : 0 < S := by omega
      rw [Nat.le_div_iff_mul_le hS0]
      have e : T / (S + 1) ^ 2 = T / (S + 1) / (S + 1) := by
        rw [Nat.div_div_eq_div_mul, sq]
      rw [e]
      have h1 := Nat.div_mul_le_self (T / (S + 1)) (S + 1)
      have h2 := Nat.div_mul_le_self T (S + 1)
      generalize T / (S + 1) / (S + 1) = x at h1 ⊢
      generalize T / (S + 1) = y at h1 h2 ⊢
      have h3 : x * S ≤ x * (S + 1) := Nat.mul_le_mul_left _ (by omega)
      have h4 : y * S + y = y * (S + 1) := by ring
      have h5 : (x + y) * S = x * S + y * S := by ring
      omega
    omega

end OMA.E396R2H1

open Finset OMA.E396R2H1 in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R2.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R2.H1
  intro k B T hB M
  have hBfac : B ≤ B.factorial := Nat.self_le_factorial B
  have hMfac : B.factorial ≤ M := Nat.le_self_pow (by omega) _
  set s := Nat.sqrt (M * T) with hs
  let A : ℕ → ℕ → Finset ℕ := fun i p =>
    (range T).filter (fun t => p.Prime ∧ p ^ 2 ∣ (M * (t + 1) - 1) - i)
  have hsub : (range T).filter (fun t => ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ k,
      p ^ 2 ∣ (M * (t + 1) - 1) - i) ⊆
      (range (k + 1)).biUnion (fun i => (Ioc B s).biUnion (fun p => A i p)) := by
    intro t ht
    obtain ⟨htT, p, hp, hBp, i, hi, hdvd⟩ := mem_filter.mp ht
    have htT' := mem_range.mp htT
    rw [mem_biUnion]
    refine ⟨i, mem_range.mpr (by omega), ?_⟩
    rw [mem_biUnion]
    refine ⟨p, mem_Ioc.mpr ⟨hBp, ?_⟩, mem_filter.mpr ⟨htT, hp, hdvd⟩⟩
    have hN : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hNT : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left _ htT'
    have hpos : 0 < M * (t + 1) - 1 - i := by
      generalize M * (t + 1) = N at hN ⊢
      omega
    have hle := Nat.le_of_dvd hpos hdvd
    have hle2 : p ^ 2 ≤ M * T :=
      le_trans hle (le_trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _)) hNT)
    rw [hs, Nat.le_sqrt, ← sq]
    exact hle2
  have hA : ∀ i ∈ range (k + 1), ∀ p ∈ Ioc B s, (A i p).card ≤ T / p ^ 2 + 1 := by
    intro i hi p hp
    have hi' := mem_range.mp hi
    have hp' := mem_Ioc.mp hp
    by_cases hpr : p.Prime
    · apply sep_card T (p ^ 2) (pow_pos hpr.pos 2) _ (filter_subset _ _)
      intro a ha b hb
      have ha' := (mem_filter.mp ha).2.2
      have hb' := (mem_filter.mp hb).2.2
      have hcop : Nat.Coprime (p ^ 2) M := by
        apply Nat.Coprime.pow_left
        rw [hpr.coprime_iff_not_dvd]
        intro h
        have h2 := hpr.dvd_of_dvd_pow h
        rw [hpr.dvd_factorial] at h2
        omega
      have key : ∀ t, p ^ 2 ∣ M * (t + 1) - 1 - i → M * (t + 1) ≡ 1 + i [MOD p ^ 2] := by
        intro t ht
        have hN : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
        have e : M * (t + 1) = (M * (t + 1) - 1 - i) + (1 + i) := by
          generalize M * (t + 1) = N at hN ⊢
          omega
        rw [e]
        calc (M * (t + 1) - 1 - i) + (1 + i) ≡ 0 + (1 + i) [MOD p ^ 2] :=
              Nat.ModEq.add_right _ ((Nat.modEq_zero_iff_dvd).mpr ht)
          _ = 1 + i := zero_add _
      have h1 := (key a ha').trans (key b hb').symm
      have h2 := Nat.ModEq.cancel_left_of_coprime hcop h1
      exact Nat.ModEq.add_right_cancel' 1 h2
    · have he : A i p = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro t _ h
        exact hpr h.1
      rw [he]
      simp
  have hsum : ∑ p ∈ Ioc B s, T / p ^ 2 ≤ T / B := by
    by_cases h : B ≤ s
    · exact le_trans (Nat.le_add_right _ _) (sum_div_sq T B (by omega) s h)
    · rw [Ioc_eq_empty (by omega)]
      simp
  calc _ ≤ ((range (k + 1)).biUnion (fun i => (Ioc B s).biUnion (fun p => A i p))).card :=
        card_le_card hsub
    _ ≤ ∑ i ∈ range (k + 1), ((Ioc B s).biUnion (fun p => A i p)).card := card_biUnion_le
    _ ≤ ∑ i ∈ range (k + 1), ∑ p ∈ Ioc B s, (A i p).card :=
        sum_le_sum (fun i _ => card_biUnion_le)
    _ ≤ ∑ i ∈ range (k + 1), ∑ p ∈ Ioc B s, (T / p ^ 2 + 1) :=
        sum_le_sum (fun i hi => sum_le_sum (fun p hp => hA i hi p hp))
    _ = (k + 1) * (∑ p ∈ Ioc B s, T / p ^ 2 + (s - B)) := by
        rw [sum_const, card_range, smul_eq_mul, sum_add_distrib, sum_const, Nat.card_Ioc,
          smul_eq_mul, mul_one]
    _ ≤ (k + 1) * (T / B + s + 1) := by
        apply Nat.mul_le_mul_left
        omega
