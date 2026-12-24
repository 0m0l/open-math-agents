import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Sum the individual degree bounds on the disjoint replacement classes. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ c u v N R g n d B M A L Y Z hmax hdeg hreplace hfilter K
  classical
  let F := B.toFinite.toFinset
  let T := A.toFinite.toFinset
  let S := L.toFinite.toFinset
  let J := Y.toFinite.toFinset
  let I := Z.toFinite.toFinset
  have hT (z : V) : z ∈ T ↔ z ∈ A := Set.Finite.mem_toFinset _
  have hS (z : V) : z ∈ S ↔ z ∈ L := Set.Finite.mem_toFinset _
  have hJ (z : V) : z ∈ J ↔ z ∈ Y := Set.Finite.mem_toFinset _
  have hI (z : V) : z ∈ I ↔ z ∈ Z := Set.Finite.mem_toFinset _
  have hF (z : V) : z ∈ F ↔ z ∈ B := Set.Finite.mem_toFinset _
  have forbid (z : V) (i j k : Fin 5) (hc : ({i,j,k} : Finset (Fin 5)).card = 3)
      (hi : G.Adj (g i).1 z) (hj : G.Adj (g j).1 z) (hk : G.Adj (g k).1 z) : False := by
    have sub : ({i,j,k} : Finset (Fin 5)) ⊆ univ.filter (fun r => G.Adj z (g r).1) := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hr with rfl | rfl | rfl
      · exact hi.symm
      · exact hj.symm
      · exact hk.symm
    have hi := Finset.card_le_card sub
    rw [hc] at hi
    have hcap := hfilter z
    exact (by omega : False)
  have replacement (z : V) (hz : z ∈ B) (hv : z ∉ N v) (i : Fin 5)
      (ha : G.Adj (g (i-1)).1 z) (hb : G.Adj (g (i+1)).1 z) : (d z:ℚ) ≤ d (g i).1 := by
    have hnu : z ∉ N u := fun hAdj => c.valid hAdj hz.symm
    have hr : z ∈ R := ⟨Set.mem_univ _, fun h' => h'.elim hnu hv⟩
    exact_mod_cast hreplace ⟨z, hr⟩ i ha hb
  have pointwise (z : V) : (d z:ℚ) ≤
      K - (if z ∈ T then K-(d u:ℚ) else 0) - (if z ∈ S then K-(d (g 0).1:ℚ) else 0) -
        (if z ∈ J then K-(d (g 2).1:ℚ) else 0) - (if z ∈ I then K-(d (g 3).1:ℚ) else 0) := by
    by_cases hz : z ∈ T
    · have ha := (hT z).mp hz
      have hs : z ∉ S := fun h => ((hS z).mp h).2 ha.2
      have hj : z ∉ J := fun h => ((hJ z).mp h).2 ha.2
      have hi : z ∉ I := fun h => ((hI z).mp h).2 ha.2
      have h := hmax v z ha.2
      have hd : d z ≤ d u := by omega
      simpa [hz, hs, hj, hi] using (show (d z:ℚ) ≤ d u by exact_mod_cast hd)
    · by_cases hs : z ∈ S
      · have ha := (hS z).mp hs
        have hj : z ∉ J := fun h => forbid z 1 3 4 (by decide) ha.1.2.1 ((hJ z).mp h).1.2.2 ha.1.2.2
        have hi : z ∉ I := fun h => forbid z 1 2 4 (by decide) ha.1.2.1 ((hI z).mp h).1.2.1 ha.1.2.2
        have h4 : (0:Fin 5)-1=4 := by decide
        have h1 : (0:Fin 5)+1=1 := by decide
        have hd := replacement z ha.1.1 ha.2 0 (by rw [h4]; exact ha.1.2.2) (by rw [h1]; exact ha.1.2.1)
        simpa [hz, hs, hj, hi] using hd
      · by_cases hj : z ∈ J
        · have ha := (hJ z).mp hj
          have hi : z ∉ I := fun h => forbid z 1 2 3 (by decide) ha.1.2.1 ((hI z).mp h).1.2.1 ha.1.2.2
          have h1 : (2:Fin 5)-1=1 := by decide
          have h3 : (2:Fin 5)+1=3 := by decide
          have hd := replacement z ha.1.1 ha.2 2 (by rw [h1]; exact ha.1.2.1) (by rw [h3]; exact ha.1.2.2)
          simpa [hz, hs, hj, hi] using hd
        · by_cases hi : z ∈ I
          · have ha := (hI z).mp hi
            have h2 : (3:Fin 5)-1=2 := by decide
            have h4 : (3:Fin 5)+1=4 := by decide
            have hd := replacement z ha.1.1 ha.2 3 (by rw [h2]; exact ha.1.2.1) (by rw [h4]; exact ha.1.2.2)
            simpa [hz, hs, hj, hi] using hd
          · have hq : (10:ℚ)*d z < 3*n := by exact_mod_cast hdeg z
            simp only [hz, hs, hj, hi, if_false, sub_zero, K]
            linarith only [hq]
  have total := Finset.sum_le_sum (s := F) (fun z _ => pointwise z)
  simp only [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul] at total
  have filtered (J' : Finset V) (h : J' ⊆ F) : F.filter (· ∈ J') = J' := by
    ext z
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hz => h hz
  rw [filtered T (fun z hz => (hF z).mpr ((hT z).mp hz).1),
    filtered S (fun z hz => (hF z).mpr ((hS z).mp hz).1.1),
    filtered J (fun z hz => (hF z).mpr ((hJ z).mp hz).1.1),
    filtered I (fun z hz => (hF z).mpr ((hI z).mp hz).1.1)] at total
  have cards (S' : Set V) : S'.toFinite.toFinset.card = S'.ncard :=
    (Set.ncard_eq_toFinset_card S' S'.toFinite).symm
  dsimp only [F, T, S, J, I] at total
  rw [cards B, cards A, cards L, cards Y, cards Z] at total
  linarith only [total]
