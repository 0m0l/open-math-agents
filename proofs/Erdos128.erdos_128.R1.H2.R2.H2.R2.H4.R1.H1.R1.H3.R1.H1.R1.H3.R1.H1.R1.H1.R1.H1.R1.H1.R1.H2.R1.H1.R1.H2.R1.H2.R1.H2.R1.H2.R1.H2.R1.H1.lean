import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Bound degrees using the three possible pairs of nonadjacent cycle neighbors. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G _ c u v N R g n d B A L Y hmax hdeg hreplace hlow hfilter
  classical
  let K := 3*(n:ℚ)/10
  let F := B.toFinite.toFinset
  let T := A.toFinite.toFinset
  let S := L.toFinite.toFinset
  let J := Y.toFinite.toFinset
  have hY (z : V) : z ∈ J ↔ z ∈ Y := Set.Finite.mem_toFinset _
  have hT (z : V) : z ∈ T ↔ z ∈ A := Set.Finite.mem_toFinset _
  have hS (z : V) : z ∈ S ↔ z ∈ L := Set.Finite.mem_toFinset _
  have hF (z : V) : z ∈ F ↔ z ∈ B := Set.Finite.mem_toFinset _
  have tsub : T ⊆ F := fun z hz => (hF z).mpr ((hT z).mp hz).1
  have ssub : S ⊆ F := fun z hz => (hF z).mpr ((hS z).mp hz).1.1
  have ysub : J ⊆ F := fun z hz => (hF z).mpr ((hY z).mp hz).1.1
  have dis (z : V) (hz : z ∈ T) : z ∉ S :=
    fun hs => ((hS z).mp hs).2 ((hT z).mp hz).2
  have ty (z : V) (hz : z ∈ T) : z ∉ J :=
    fun hj => ((hY z).mp hj).2 ((hT z).mp hz).2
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
  have sy (z : V) (hz : z ∈ S) : z ∉ J := by
    intro hj
    have hz' := (hS z).mp hz
    rcases ((hY z).mp hj).1.2 with h13 | h24
    · exact forbid z 1 3 4 (by decide) hz'.1.2.1 h13.2 hz'.1.2.2
    · exact forbid z 1 2 4 (by decide) hz'.1.2.1 h24.1 hz'.1.2.2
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
  have hy (z : V) (hz : z ∈ J) : (d z:ℚ) ≤ (n:ℚ)/4 := by
    have h := (hY z).mp hz
    have hnu : z ∉ N u := fun hAdj => c.valid hAdj h.1.1.symm
    have hr : z ∈ R := ⟨Set.mem_univ _, fun h' => h'.elim hnu h.2⟩
    have step (i : Fin 5) (ha : G.Adj (g (i-1)).1 z) (hb : G.Adj (g (i+1)).1 z) :
        (d z:ℚ) ≤ (n:ℚ)/4 := by
      have hnat : 4*d z ≤ n := le_trans (Nat.mul_le_mul_left 4 (hreplace ⟨z, hr⟩ i ha hb)) (hlow i)
      have hrat : (4:ℚ)*d z ≤ n := by exact_mod_cast hnat
      linarith
    rcases h.1.2 with h13 | h24
    · have h1 : (2:Fin 5)-1=1 := by decide
      have h3 : (2:Fin 5)+1=3 := by decide
      exact step 2 (by rw [h1]; exact h13.1) (by rw [h3]; exact h13.2)
    · have h2 : (3:Fin 5)-1=2 := by decide
      have h4 : (3:Fin 5)+1=4 := by decide
      exact step 3 (by rw [h2]; exact h24.1) (by rw [h4]; exact h24.2)
  have pointwise (z : V) : (d z:ℚ) ≤
      K - (if z ∈ T then K-(d u:ℚ) else 0) - (if z ∈ S then K-(d (g 0).1:ℚ) else 0) -
        (if z ∈ J then (n:ℚ)/20 else 0) := by
    by_cases h : z ∈ T
    · simpa [h, dis z h, ty z h] using (show (d z:ℚ) ≤ d u by exact_mod_cast ht z h)
    · by_cases h' : z ∈ S
      · simpa [h, h', sy z h'] using (show (d z:ℚ) ≤ d (g 0).1 by exact_mod_cast hs z h')
      · by_cases hj : z ∈ J
        · simp only [h, h', hj, if_false, if_true, sub_zero, K]
          linarith only [hy z hj]
        · have hq : (10:ℚ)*d z < 3*n := by exact_mod_cast hdeg z
          simp only [h, h', hj, if_false, sub_zero, K]
          linarith only [hq]
  have total := Finset.sum_le_sum (s := F) (fun z _ => pointwise z)
  simp only [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul] at total
  have eqT : F.filter (· ∈ T) = T := by
    ext z
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hz => tsub hz
  have eqS : F.filter (· ∈ S) = S := by
    ext z
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hz => ssub hz
  have eqJ : F.filter (· ∈ J) = J := by
    ext z
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hz => ysub hz
  rw [eqT, eqS, eqJ] at total
  have cf : F.card = B.ncard := (Set.ncard_eq_toFinset_card B B.toFinite).symm
  have ct : T.card = A.ncard := (Set.ncard_eq_toFinset_card A A.toFinite).symm
  have cs : S.card = L.ncard := (Set.ncard_eq_toFinset_card L L.toFinite).symm
  have cj : J.card = Y.ncard := (Set.ncard_eq_toFinset_card Y Y.toFinite).symm
  rw [cf, ct, cs, cj] at total
  dsimp only [K] at total
  linarith only [total]
