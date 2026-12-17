import OMAReductions.R_Erdos396_erdos_396_R10_H2_R3
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R10.H2.R3.H1

For each `i ≤ k` and each prime `p > B`, any `t < T` with `p ^ 2 ∣ M * (t + 1) - 1 - i`
satisfies `p ≤ Nat.sqrt (M * T)`. Moreover, `Nat.Coprime (p ^ 2) M`, so all such `t < T`
lie in a single residue class modulo `p ^ 2`, giving at most `T / p ^ 2 + 1` solutions.
Summing over `p ∈ Finset.Icc (B + 1) (Nat.sqrt (M * T))` yields at most
`T / B + Nat.sqrt (M * T)` bad `t` per `i` via the telescoping bound
`∑_{p = B+1}^N (1 / p ^ 2) ≤ ∑_{p = B+1}^N (1 / (p - 1) - 1 / p) ≤ 1 / B`.
Summing over `i ∈ Finset.range (k + 1)` gives `(k + 1) * (T / B + Nat.sqrt (M * T) + 1)`.
-/

open Finset
open scoped Classical

private lemma card_filter_modEq_le (T q r : ℕ) (hq : 0 < q) :
    ((Finset.range T).filter (fun t => t % q = r)).card ≤ T / q + 1 := by
  let f : ℕ → ℕ := fun t => t / q
  have hinj : Set.InjOn f ((Finset.range T).filter (fun t => t % q = r)) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    dsimp only [f] at hab
    rw [← Nat.div_add_mod a q, ← Nat.div_add_mod b q, hab, ha', hb']
  have hsub : ((Finset.range T).filter (fun t => t % q = r)).image f ⊆ Finset.range (T / q + 1) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
    have htT : t < T := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    have hle : t / q ≤ T / q := Nat.div_le_div_right (le_of_lt htT)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  calc ((Finset.range T).filter (fun t => t % q = r)).card
      = (((Finset.range T).filter (fun t => t % q = r)).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (T / q + 1)).card := Finset.card_le_card hsub
    _ = T / q + 1 := Finset.card_range _

private lemma sum_inv_sq_le (B N : ℕ) (hB : 0 < B) :
    ∑ p ∈ Finset.Icc (B + 1) N, (1 : ℚ) / (p : ℚ) ^ 2 ≤ 1 / (B : ℚ) := by
  have hsum_eq : ∀ m : ℕ, B ≤ m →
      ∑ p ∈ Finset.Icc (B + 1) m, ((1 : ℚ) / ((p - 1 : ℕ) : ℚ) - 1 / (p : ℚ)) =
        1 / (B : ℚ) - 1 / (m : ℚ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hmB : B = m + 1
      · rw [hmB, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
      · have hsp : Finset.Icc (B + 1) (m + 1) = insert (m + 1) (Finset.Icc (B + 1) m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp), ih (by omega), Nat.add_sub_cancel]
        ring
  have htel : ∑ p ∈ Finset.Icc (B + 1) N, ((1 : ℚ) / ((p - 1 : ℕ) : ℚ) - 1 / (p : ℚ)) ≤
      1 / (B : ℚ) := by
    by_cases hBN : B ≤ N
    · rw [hsum_eq N hBN]
      have : (0 : ℚ) ≤ 1 / (N : ℚ) := by positivity
      linarith
    · simp only [Finset.Icc_eq_empty (by omega : ¬ B + 1 ≤ N), Finset.sum_empty]
      positivity
  calc ∑ p ∈ Finset.Icc (B + 1) N, (1 : ℚ) / (p : ℚ) ^ 2
      ≤ ∑ p ∈ Finset.Icc (B + 1) N, ((1 : ℚ) / ((p - 1 : ℕ) : ℚ) - 1 / (p : ℚ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp2 : 2 ≤ p := by
          have := (Finset.mem_Icc.mp hp).1
          omega
        have hp_pos : (0 : ℚ) < (p : ℚ) := by positivity
        have hp1_pos : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by
          have : 0 < p - 1 := by omega
          exact_mod_cast this
        have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub (by omega)
        rw [div_sub_div _ _ hp1_pos.ne' hp_pos.ne', hcast]
        have hnum : (1 : ℚ) * (p : ℚ) - ((p : ℚ) - 1) * 1 = 1 := by ring
        have hden_pos : (0 : ℚ) < ((p : ℚ) - 1) * (p : ℚ) := by rw [← hcast]; positivity
        rw [hnum, div_le_div_iff₀ (by positivity) hden_pos]
        nlinarith
    _ ≤ 1 / (B : ℚ) := htel

private lemma sum_div_sq_le (B N T : ℕ) (hB : 0 < B) :
    ∑ p ∈ Finset.Icc (B + 1) N, (T / p ^ 2) ≤ T / B := by
  have hQ : ((∑ p ∈ Finset.Icc (B + 1) N, (T / p ^ 2) : ℕ) : ℚ) ≤ (T : ℚ) / (B : ℚ) := by
    calc ((∑ p ∈ Finset.Icc (B + 1) N, (T / p ^ 2) : ℕ) : ℚ)
        = ∑ p ∈ Finset.Icc (B + 1) N, ((T / p ^ 2 : ℕ) : ℚ) := by push_cast; rfl
      _ ≤ ∑ p ∈ Finset.Icc (B + 1) N, (T : ℚ) / (p : ℚ) ^ 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have hp0 : (0 : ℚ) < (p : ℚ) ^ 2 := by
            have hp_pos : 0 < p := by have := (Finset.mem_Icc.mp hp).1; omega
            positivity
          rw [le_div_iff₀ hp0]
          have hnat : T / p ^ 2 * p ^ 2 ≤ T := Nat.div_mul_le_self T (p ^ 2)
          exact_mod_cast hnat
      _ = (T : ℚ) * ∑ p ∈ Finset.Icc (B + 1) N, (1 : ℚ) / (p : ℚ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (T : ℚ) * (1 / (B : ℚ)) := by
          gcongr
          exact sum_inv_sq_le B N hB
      _ = (T : ℚ) / (B : ℚ) := by ring
  have hB0 : (0 : ℚ) < (B : ℚ) := by positivity
  rw [le_div_iff₀ hB0] at hQ
  have hnat : (∑ p ∈ Finset.Icc (B + 1) N, (T / p ^ 2)) * B ≤ T := by exact_mod_cast hQ
  exact (Nat.le_div_iff_mul_le hB).mpr hnat

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R3.H1 := by
  intro k B M T hkB hM hM_smooth
  let N : ℕ := Nat.sqrt (M * T)
  let bad_i : ℕ → Finset ℕ := fun i =>
    (Finset.range T).filter (fun t => ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ M * (t + 1) - 1 - i)
  let bad : Finset ℕ := (Finset.range (k + 1)).biUnion bad_i
  refine ⟨bad, ?_, ?_⟩
  · calc bad.card ≤ ∑ i ∈ Finset.range (k + 1), (bad_i i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ Finset.range (k + 1), (T / B + N + 1) := by
          apply Finset.sum_le_sum
          intro i hi
          have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
          let P : Finset ℕ := (Finset.Icc (B + 1) N).filter Nat.Prime
          let hit : ℕ → Finset ℕ := fun p =>
            (Finset.range T).filter (fun t => p ^ 2 ∣ M * (t + 1) - 1 - i)
          have hsub : bad_i i ⊆ P.biUnion hit := by
            intro t ht
            rcases Finset.mem_filter.mp ht with ⟨htT, p, hp, hpB, hdvd⟩
            have ht_lt : t < T := Finset.mem_range.mp htT
            have hpos : 0 < M * (t + 1) - 1 - i := by
              have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
              omega
            have hp2_le : p ^ 2 ≤ M * T := by
              have h1 : p ^ 2 ≤ M * (t + 1) - 1 - i := Nat.le_of_dvd hpos hdvd
              have h2 : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
              omega
            have hpN : p ≤ N := Nat.le_sqrt.mpr (by simpa [pow_two] using hp2_le)
            refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpN⟩, hp⟩,
              Finset.mem_filter.mpr ⟨htT, hdvd⟩⟩
          have hhit_le : ∀ p ∈ P, (hit p).card ≤ T / p ^ 2 + 1 := by
            intro p hpP
            have hp : p.Prime := (Finset.mem_filter.mp hpP).2
            have hpB : B < p := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).1; omega
            by_cases hne : (hit p).Nonempty
            · obtain ⟨t0, ht0⟩ := hne
              have ht0_dvd : p ^ 2 ∣ M * (t0 + 1) - 1 - i := (Finset.mem_filter.mp ht0).2
              have hcop : Nat.Coprime (p ^ 2) M := by
                apply Nat.Coprime.pow_left
                rw [hp.coprime_iff_not_dvd]
                intro hd
                have := hM_smooth p hp hd
                omega
              have hsub_mod : hit p ⊆ (Finset.range T).filter (fun t => t % p ^ 2 = t0 % p ^ 2) := by
                intro t ht
                rcases Finset.mem_filter.mp ht with ⟨htT, ht_dvd⟩
                refine Finset.mem_filter.mpr ⟨htT, ?_⟩
                have hMt : 1 + i ≤ M * (t + 1) := by
                  have : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
                  omega
                have hMt0 : 1 + i ≤ M * (t0 + 1) := by
                  have : M ≤ M * (t0 + 1) := Nat.le_mul_of_pos_right M (by omega)
                  omega
                have hZ : ((p ^ 2 : ℕ) : ℤ) ∣ (M : ℤ) * ((t : ℤ) - (t0 : ℤ)) := by
                  have h1 : ((p ^ 2 : ℕ) : ℤ) ∣ ((M * (t + 1) - 1 - i : ℕ) : ℤ) :=
                    Int.natCast_dvd_natCast.mpr ht_dvd
                  have h2 : ((p ^ 2 : ℕ) : ℤ) ∣ ((M * (t0 + 1) - 1 - i : ℕ) : ℤ) :=
                    Int.natCast_dvd_natCast.mpr ht0_dvd
                  have hc1 : ((M * (t + 1) - 1 - i : ℕ) : ℤ) = (M : ℤ) * ((t : ℤ) + 1) - 1 - (i : ℤ) := by
                    rw [Nat.sub_sub, Int.ofNat_sub hMt]; push_cast; ring
                  have hc2 : ((M * (t0 + 1) - 1 - i : ℕ) : ℤ) = (M : ℤ) * ((t0 : ℤ) + 1) - 1 - (i : ℤ) := by
                    rw [Nat.sub_sub, Int.ofNat_sub hMt0]; push_cast; ring
                  rw [hc1] at h1
                  rw [hc2] at h2
                  have hsub := dvd_sub h1 h2
                  rwa [show ((M : ℤ) * ((t : ℤ) + 1) - 1 - (i : ℤ)) -
                      ((M : ℤ) * ((t0 : ℤ) + 1) - 1 - (i : ℤ)) =
                      (M : ℤ) * ((t : ℤ) - (t0 : ℤ)) by ring] at hsub
                have hcopZ : IsCoprime ((p ^ 2 : ℕ) : ℤ) (M : ℤ) :=
                  Nat.isCoprime_iff_coprime.mpr hcop
                have hdZ : ((p ^ 2 : ℕ) : ℤ) ∣ (t : ℤ) - (t0 : ℤ) :=
                  hcopZ.dvd_of_dvd_mul_left hZ
                have hmodEq : t ≡ t0 [MOD p ^ 2] :=
                  Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using dvd_neg.mpr hdZ))
                exact hmodEq
              exact (Finset.card_le_card hsub_mod).trans (card_filter_modEq_le T (p ^ 2) (t0 % p ^ 2) (pow_pos hp.pos 2))
            · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
              exact Nat.zero_le _
          calc (bad_i i).card ≤ (P.biUnion hit).card := Finset.card_le_card hsub
            _ ≤ ∑ p ∈ P, (hit p).card := Finset.card_biUnion_le
            _ ≤ ∑ p ∈ P, (T / p ^ 2 + 1) := Finset.sum_le_sum hhit_le
            _ ≤ ∑ p ∈ Finset.Icc (B + 1) N, (T / p ^ 2 + 1) :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ = (∑ p ∈ Finset.Icc (B + 1) N, (T / p ^ 2)) + (Finset.Icc (B + 1) N).card := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
            _ ≤ T / B + N := by
                have h1 := sum_div_sq_le B N T (by omega)
                have h2 : (Finset.Icc (B + 1) N).card ≤ N := by
                  rw [Nat.card_Icc]; omega
                omega
            _ ≤ T / B + N + 1 := by omega
      _ = (k + 1) * (T / B + N + 1) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  · intro t htT i hik p hp hpB hdvd
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htT, p, hp, hpB, hdvd⟩⟩
