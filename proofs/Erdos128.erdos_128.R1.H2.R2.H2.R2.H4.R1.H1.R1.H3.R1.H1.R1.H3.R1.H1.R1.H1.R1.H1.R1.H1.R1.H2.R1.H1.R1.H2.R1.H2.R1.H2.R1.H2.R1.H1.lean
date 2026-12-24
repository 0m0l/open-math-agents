import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Bound degrees on two disjoint subsets of the shared color class. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ c u v N R g n d B A L hmax hdeg hreplace
  classical
  let K := 3*(n:ℚ)/10
  let F := B.toFinite.toFinset
  let T := A.toFinite.toFinset
  let S := L.toFinite.toFinset
  have hT (z : V) : z ∈ T ↔ z ∈ A := Set.Finite.mem_toFinset _
  have hS (z : V) : z ∈ S ↔ z ∈ L := Set.Finite.mem_toFinset _
  have hF (z : V) : z ∈ F ↔ z ∈ B := Set.Finite.mem_toFinset _
  have tsub : T ⊆ F := fun z hz => (hF z).mpr ((hT z).mp hz).1
  have ssub : S ⊆ F := fun z hz => (hF z).mpr ((hS z).mp hz).1.1
  have dis (z : V) (hz : z ∈ T) : z ∉ S :=
    fun hs => ((hS z).mp hs).2 ((hT z).mp hz).2
  have ht (z : V) (hz : z ∈ T) : d z ≤ d u := by
    have h := hmax v z ((hT z).mp hz).2
    omega
  have hs (z : V) (hz : z ∈ S) : d z ≤ d (g 0).1 := by
    have h := (hS z).mp hz
    have hnu : z ∉ N u := fun hAdj => c.valid hAdj h.1.1.symm
    have hr : z ∈ R := ⟨Set.mem_univ _, fun h' => h'.elim hnu h.2⟩
    have h4 : (0:Fin 5)-1=4 := by decide
    have h1 : (0:Fin 5)+1=1 := by decide
    simpa only using hreplace ⟨z, hr⟩ 0 (by rw [h4]; exact h.1.2.2)
      (by rw [h1]; exact h.1.2.1)
  have pointwise (z : V) : (d z:ℚ) ≤
      K - (if z ∈ T then K-(d u:ℚ) else 0) - (if z ∈ S then K-(d (g 0).1:ℚ) else 0) := by
    by_cases h : z ∈ T
    · simpa [h, dis z h] using (show (d z:ℚ) ≤ d u by exact_mod_cast ht z h)
    · by_cases h' : z ∈ S
      · simpa [h, h'] using (show (d z:ℚ) ≤ d (g 0).1 by exact_mod_cast hs z h')
      · have hq : (10:ℚ)*d z < 3*n := by exact_mod_cast hdeg z
        simp only [h, h', if_false, sub_zero]
        dsimp only [K]
        linarith only [hq]
  have total := Finset.sum_le_sum (s := F) (fun z _ => pointwise z)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_ite, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero, add_zero, add_zero,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at total
  have eqT : F.filter (· ∈ T) = T := by
    ext z
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hz => tsub hz
  have eqS : F.filter (· ∈ S) = S := by
    ext z
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hz => ssub hz
  rw [eqT, eqS] at total
  have cf : F.card = B.ncard := (Set.ncard_eq_toFinset_card B B.toFinite).symm
  have ct : T.card = A.ncard := (Set.ncard_eq_toFinset_card A A.toFinite).symm
  have cs : S.card = L.ncard := (Set.ncard_eq_toFinset_card L L.toFinite).symm
  rw [cf, ct, cs] at total
  dsimp only [K] at total
  linarith only [total]
