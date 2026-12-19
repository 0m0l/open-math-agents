import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1_H1_R1
import Mathlib

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R2_H1_R1_H1_R1.H2 := by
  classical
  intro k N S hk hN hS hcount
  let F := (S ×ˢ Finset.range (4 * N)).filter (fun p => ∀ i ∈ Finset.range k,
    (p.1 + i * p.2) % (4 * N) ∈ S)
  have hcountF : S.card < F.card := by simpa [F] using hcount
  have hex : ∃ p ∈ F, p.2 ≠ 0 := by
    by_contra hnone
    push_neg at hnone
    have hsub : F ⊆ S ×ˢ {0} := by
      intro p hp
      have hpF := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hp0 := hnone p hp
      rw [Finset.mem_product]
      exact ⟨hpF.1, by simpa [hp0]⟩
    have hc := Finset.card_le_card hsub
    have hc0 : (S ×ˢ {0}).card = S.card := by simp
    have : F.card ≤ S.card := by simpa [hc0] using hc
    omega
  obtain ⟨⟨x, r⟩, hpF, hr0⟩ := hex
  have hpf := Finset.mem_filter.mp hpF
  have hpprod := Finset.mem_product.mp hpf.1
  have hxS : x ∈ S := hpprod.1
  have hrM : r < 4 * N := Finset.mem_range.mp hpprod.2
  have hall : ∀ i ∈ Finset.range k, (x + i * r) % (4 * N) ∈ S := hpf.2
  let f (i : ℕ) := (x + i * r) % (4 * N)
  have hfS : ∀ i < k, f i ∈ S := by
    intro i hi
    exact hall i (Finset.mem_range.mpr hi)
  have hbnd : ∀ i < k, N ≤ f i ∧ f i < 2 * N := by
    intro i hi
    exact Finset.mem_Ico.mp (hS (hfS i hi))
  have ef (i : ℕ) : ((f i : ℕ) : ZMod (4 * N)) =
      (x : ZMod (4 * N)) + (i : ZMod (4 * N)) * (r : ZMod (4 * N)) := by
    simp [f, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
  have key i : i < k → (f i : ℤ) = f 0 + i * (f 1 - f 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro j
      have c := ih (by omega)
      have bi := hbnd i (by omega)
      have bs := hbnd (i + 1) j
      have b0 := hbnd 0 (by omega)
      have b1 := hbnd 1 (by omega)
      have z : ((4 * N : ℕ) : ℤ) ∣ f (i + 1) - f i - (f 1 - f 0) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ef (i + 1), ef i, ef 1, ef 0]
        push_cast
        ring
      have := Int.eq_zero_of_abs_lt_dvd z (by rw [abs_lt]; omega)
      push_cast
      linarith
  rcases lt_trichotomy (f 0) (f 1) with l | l | l
  · refine ⟨f 0, f 1 - f 0, by omega, fun i hi => ?_⟩
    have hnateq : f 0 + i * (f 1 - f 0) = f i := by
      zify [l.le]
      rw [key i hi]
    simpa [hnateq] using hfS i hi
  · exfalso
    have hcst : ((f 0 : ℕ) : ZMod (4 * N)) = ((f 1 : ℕ) : ZMod (4 * N)) := by
      exact congrArg Nat.cast l
    rw [ef 0, ef 1] at hcst
    have hzr : (r : ZMod (4 * N)) = 0 := by
      have hxx : (x : ZMod (4 * N)) = (x : ZMod (4 * N)) + (r : ZMod (4 * N)) := by
        simpa using hcst
      have hsub := congrArg (fun z => z - (x : ZMod (4 * N))) hxx
      simp at hsub
      exact hsub.symm
    have hdvd : 4 * N ∣ r := (ZMod.natCast_eq_zero_iff r (4 * N)).mp hzr
    have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    have hle := Nat.le_of_dvd hrpos hdvd
    omega
  · refine ⟨f (k - 1), f 0 - f 1, by omega, fun i hi => ?_⟩
    have hnateq : f (k - 1) + i * (f 0 - f 1) = f (k - 1 - i) := by
      zify [l.le]
      rw [key _ (by omega), key (k - 1 - i) (by omega), (by omega : ((k - 1 - i : ℕ) : ℤ) = (k - 1 : ℕ) - i)]
      ring
    simpa [hnateq] using hfS (k - 1 - i) (by omega)
