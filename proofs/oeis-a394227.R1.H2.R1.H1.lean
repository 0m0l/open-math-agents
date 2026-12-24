import OMAReductions.R_oeis_a394227_R1_H2_R1
import Mathlib

private lemma digits_ofDigits_236 (ds : List ℕ)
    (hmem : ∀ d ∈ ds, d = 2 ∨ d = 3 ∨ d = 6) :
    Nat.digits 10 (Nat.ofDigits 10 ds) = ds := by
  have hbd : ∀ d ∈ ds, d < 10 := by
    intro d hd
    rcases hmem d hd with rfl | rfl | rfl <;> norm_num
  have hlast_ne : ∀ h : ds ≠ [], ds.getLast h ≠ 0 := by
    intro h
    have hm : ds.getLast h ∈ ds := List.getLast_mem h
    rcases hmem _ hm with heq | heq | heq <;> omega
  exact Nat.digits_ofDigits 10 (by norm_num) ds hbd hlast_ne

private lemma gauge_cap_bridge (stem cap : List ℕ)
    (hne : stem ++ cap ≠ [])
    (hsmem : ∀ d ∈ stem, d = 2 ∨ d = 3 ∨ d = 6)
    (hcmem : ∀ d ∈ cap, d = 2 ∨ d = 3 ∨ d = 6)
    (hbal : cap.count 2 + cap.count 6 = stem.count 3)
    (hd2 : 2 ^ stem.length ∣ Nat.ofDigits 10 stem)
    (hd3 : 3 ^ (cap.length + stem.count 6 + cap.count 6) ∣
      (Nat.ofDigits 10 stem + 10 ^ stem.length * Nat.ofDigits 10 cap)) :
    OMA.S_oeis_a394227.T (Nat.ofDigits 10 (stem ++ cap)) := by
  set ds := stem ++ cap
  have hmem : ∀ d ∈ ds, d = 2 ∨ d = 3 ∨ d = 6 := by
    intro d hd
    rw [List.mem_append] at hd
    rcases hd with hs | hc
    · exact hsmem d hs
    · exact hcmem d hc
  have hspart := OMA.R_oeis_a394227_R1_H2_R1.count_partition_236 stem hsmem
  have hcpart := OMA.R_oeis_a394227_R1_H2_R1.count_partition_236 cap hcmem
  have hc2 : ds.count 2 = stem.count 2 + cap.count 2 := List.count_append
  have hc3 : ds.count 3 = stem.count 3 + cap.count 3 := List.count_append
  have hc6 : ds.count 6 = stem.count 6 + cap.count 6 := List.count_append
  have hM_eq : ds.count 2 + ds.count 6 = stem.length := by omega
  have hB_eq : ds.count 3 + ds.count 6 = cap.length + stem.count 6 + cap.count 6 := by omega
  have hval_app : Nat.ofDigits 10 ds = Nat.ofDigits 10 stem + 10 ^ stem.length * Nat.ofDigits 10 cap :=
    Nat.ofDigits_append
  have h2_full : 2 ^ (ds.count 2 + ds.count 6) ∣ Nat.ofDigits 10 ds := by
    rw [hM_eq]
    exact (OMA.R_oeis_a394227_R1_H2_R1.cap_perm_preserves_2adic stem cap cap (List.Perm.refl cap) hd2).2
  have h3_full : 3 ^ (ds.count 3 + ds.count 6) ∣ Nat.ofDigits 10 ds := by
    rw [hB_eq, hval_app]
    exact hd3
  have hdig := digits_ofDigits_236 ds hmem
  have hpos : 0 < Nat.ofDigits 10 ds := by
    by_contra h0
    have hz : Nat.ofDigits 10 ds = 0 := by omega
    rw [hz, Nat.digits_zero] at hdig
    exact hne hdig.symm
  refine ⟨hpos, ?_, ?_⟩
  · rw [hdig]
    exact hmem
  · rw [hdig, OMA.R_oeis_a394227_R1_H2_R1.fock_prod_factorization ds hmem]
    have hcop : (2 ^ (ds.count 2 + ds.count 6)).Coprime (3 ^ (ds.count 3 + ds.count 6)) :=
      (Nat.Coprime.pow_left _ (by decide : Nat.Coprime 2 3)).pow_right _
    exact hcop.mul_dvd_of_dvd_of_dvd h2_full h3_full

private lemma digits_cert_66 :
    Nat.digits 10 223332222263233222262232626322222222336226232236222262323326222336 = [6, 3, 3, 2, 2, 2, 6, 2, 3, 3, 2, 3, 2, 6, 2, 2, 2, 2, 6, 3, 2, 2, 3, 2, 6, 2, 2, 6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 6, 2, 6, 2, 3, 2, 2, 6, 2, 2, 2, 2, 3, 3, 2, 3, 6, 2, 2, 2, 2, 2, 3, 3, 3, 2, 2] := by
  have hval : Nat.ofDigits 10 [6, 3, 3, 2, 2, 2, 6, 2, 3, 3, 2, 3, 2, 6, 2, 2, 2, 2, 6, 3, 2, 2, 3, 2, 6, 2, 2, 6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 6, 2, 6, 2, 3, 2, 2, 6, 2, 2, 2, 2, 3, 3, 2, 3, 6, 2, 2, 2, 2, 2, 3, 3, 3, 2, 2] = 223332222263233222262232626322222222336226232236222262323326222336 := by norm_num [Nat.ofDigits]
  have hlast : ([6, 3, 3, 2, 2, 2, 6, 2, 3, 3, 2, 3, 2, 6, 2, 2, 2, 2, 6, 3, 2, 2, 3, 2, 6, 2, 2, 6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 6, 2, 6, 2, 3, 2, 2, 6, 2, 2, 2, 2, 3, 3, 2, 3, 6, 2, 2, 2, 2, 2, 3, 3, 3, 2, 2] : List ℕ).getLast (by decide) ≠ 0 := by decide
  rw [← hval]
  exact Nat.digits_ofDigits 10 (by norm_num) [6, 3, 3, 2, 2, 2, 6, 2, 3, 3, 2, 3, 2, 6, 2, 2, 2, 2, 6, 3, 2, 2, 3, 2, 6, 2, 2, 6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 6, 2, 6, 2, 3, 2, 2, 6, 2, 2, 2, 2, 3, 3, 2, 3, 6, 2, 2, 2, 2, 2, 3, 3, 3, 2, 2] (by decide) (fun _ => hlast)

private lemma witness_66_is_term : OMA.S_oeis_a394227.T 223332222263233222262232626322222222336226232236222262323326222336 := by
  unfold OMA.S_oeis_a394227.T
  rw [digits_cert_66]
  refine ⟨by norm_num, by decide, ?_⟩
  have hp : ([6, 3, 3, 2, 2, 2, 6, 2, 3, 3, 2, 3, 2, 6, 2, 2, 2, 2, 6, 3, 2, 2, 3, 2, 6, 2, 2, 6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 6, 2, 6, 2, 3, 2, 2, 6, 2, 2, 2, 2, 3, 3, 2, 3, 6, 2, 2, 2, 2, 2, 3, 3, 3, 2, 2] : List ℕ).prod = 4292829748983105583205842944 := by decide
  rw [hp]
  exact ⟨52024476935321421119576749594320401244, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a394227_R1_H2_R1.H1 := by
  refine ⟨?_, gauge_cap_bridge⟩
  intro m _hlo _hhi
  exact ⟨223332222263233222262232626322222222336226232236222262323326222336, by omega, witness_66_is_term⟩
