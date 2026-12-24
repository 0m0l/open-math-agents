import OMAReductions.R_oeis_a174161_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a174161.R1 at B = 2.
  Computing the first steps gives terms 0 = [2], terms 1 = [3, 2], terms 2 = [5, 3, 2],
  and k 4 = kmin [5, 3, 2] = 2 (since 2 * 1 * 5 - 1 = 9 = 3^2 has only prime factor 3 ∈ [5, 3, 2],
  while 2 * 2 * 5 - 1 = 19 is a fresh prime). Thus n = 4 witnesses every B ≤ 2.
  The leftover is every B > 2.
-/

namespace OMA.R_oeis_a174161_R1_H1_R1

open OMA.S_oeis_a174161

private lemma kmin_0 : kmin [2] = 1 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨le_rfl, 3, by norm_num, by norm_num, by decide⟩
  · exact le_csInf ⟨1, le_rfl, 3, by norm_num, by norm_num, by decide⟩ (fun _ hk => hk.1)

private lemma next_0 : next [2] = 3 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨by norm_num, by rw [kmin_0]; norm_num, by decide⟩
  · refine le_csInf ⟨3, by norm_num, by rw [kmin_0]; norm_num, by decide⟩ ?_
    rintro p ⟨hp, _, hnot⟩
    have h2 := hp.two_le
    simp only [List.mem_singleton] at hnot
    omega

private lemma terms_1 : terms 1 = [3, 2] := by
  change next [2] :: [2] = [3, 2]
  rw [next_0]

private lemma kmin_1 : kmin [3, 2] = 1 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨le_rfl, 5, by norm_num, by norm_num, by decide⟩
  · exact le_csInf ⟨1, le_rfl, 5, by norm_num, by norm_num, by decide⟩ (fun _ hk => hk.1)

private lemma next_1 : next [3, 2] = 5 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨by norm_num, by rw [kmin_1]; norm_num, by decide⟩
  · refine le_csInf ⟨5, by norm_num, by rw [kmin_1]; norm_num, by decide⟩ ?_
    rintro p ⟨hp, hdvd, _⟩
    rw [kmin_1] at hdvd
    change p ∣ 5 at hdvd
    have hle : p ≤ 5 := Nat.le_of_dvd (by decide) hdvd
    have h2 := hp.two_le
    interval_cases p
    all_goals first | exact le_rfl | (norm_num at hdvd; done) | (norm_num at hp; done)

private lemma terms_2 : terms 2 = [5, 3, 2] := by
  change next (terms 1) :: terms 1 = [5, 3, 2]
  rw [terms_1, next_1]

private lemma kmin_2 : kmin [5, 3, 2] = 2 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨by omega, 19, by norm_num, by norm_num, by decide⟩
  · refine le_csInf ⟨2, by omega, 19, by norm_num, by norm_num, by decide⟩ ?_
    rintro j ⟨hj, p, hp, hdvd, hnot⟩
    by_contra hlt
    have hj1 : j = 1 := by omega
    subst hj1
    change p ∣ 9 at hdvd
    have hle : p ≤ 9 := Nat.le_of_dvd (by decide) hdvd
    interval_cases p
    all_goals first | (exfalso; exact hnot (by decide)) | (norm_num at hdvd; done) | (norm_num at hp; done)

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 2 → ∃ n : ℕ, 2 ≤ n ∧ B ≤ k n

def H2 : Prop :=
  ∀ B : ℕ, 2 < B → ∃ n : ℕ, 2 ≤ n ∧ B ≤ k n

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨4, by omega, ?_⟩
  change B ≤ kmin (terms 2)
  rw [terms_2, kmin_2]
  exact hB

theorem main : H1 → H2 → OMA.R_oeis_a174161_R1.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 2 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a174161_R1_H1_R1
