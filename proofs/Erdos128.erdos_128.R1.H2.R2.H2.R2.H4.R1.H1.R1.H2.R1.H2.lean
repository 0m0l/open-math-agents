import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H2_R1

/-! The six color-class cuts force too many edges when the largest class reaches
half the graph together with each of the other classes. -/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace Erdos128LargeClassCuts

private lemma sum_fibers {V : Type} [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 4)) (f : V → ℕ) :
    ∑ v : V, f v = ∑ i : Fin 4, ∑ v ∈ univ.filter (fun v => c v = i), f v := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun v => c v)
    (t := (univ : Finset (Fin 4))) (fun _ _ => mem_univ _)]

private lemma edge_total {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.Coloring (Fin 4)) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      (∑ u ∈ univ.filter (fun u => c u = i),
        #((univ.filter (fun v => c v = j)).filter (G.Adj u)))) =
      2 * G.edgeSet.ncard := by
  rw [two_mul_edgeSet_ncard G]
  symm
  rw [sum_fibers c]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [ncard_neighborSet_eq_card_filter, card_filter, sum_fibers c]
  apply sum_congr rfl
  intro j _
  rw [card_filter]

private lemma cast_pair {B x f A e : ℕ} (hA : A ≤ f)
    (h : B * x ≤ (f - A) * e) :
    (B : ℚ) * x ≤ ((f : ℚ) - A) * e := by
  have h' : (B : ℚ) * x ≤ ((f - A : ℕ) : ℚ) * e := by exact_mod_cast h
  rwa [Nat.cast_sub hA] at h'

private lemma cast_triple {B x y z f e p q : ℕ} (hyz : y + z ≤ f)
    (h : B * x ≤ e * x + (f - (y + z)) * (p + q)) :
    (B : ℚ) * x ≤ (e : ℚ) * x + ((f : ℚ) - (y + z)) * (p + q) := by
  have h' : (B : ℚ) * x ≤ (e : ℚ) * x + ((f - (y + z) : ℕ) : ℚ) * (p + q) := by
    exact_mod_cast h
  rwa [Nat.cast_sub hyz, Nat.cast_add] at h'

/-- Sum the three cuts through the largest class, then the three cuts within its complement. -/
private lemma cut_contradiction (n A B f e x y z P X Y Z : ℚ)
    (hn : 0 < n) (hA : 0 < A) (hAh : A < n / 2) (hB : n ^ 2 ≤ 50 * B)
    (hf : f ≤ n / 2) (hS : x + y + z + A = n) (hSn : 0 ≤ x + y + z)
    (hP : 0 ≤ P) (hT : 0 ≤ X + Y + Z)
    (he : P + (X + Y + Z) = e) (he_hi : 10000 * e < 1145 * n ^ 2)
    (hp : B * (x + y + z) ≤ (f - A) * P)
    (hx : B * x ≤ X * x + (f - (y + z)) * (Z + Y))
    (hy : B * y ≤ Y * y + (f - (x + z)) * (Z + X))
    (hz : B * z ≤ Z * z + (f - (x + y)) * (Y + X)) : False := by
  have hstar : B * (x + y + z) ≤ (n / 2 - A) * P :=
    hp.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hf A) hP)
  -- Each inner edge has the same coefficient after summing the three cuts.
  have hinner : B * (x + y + z) ≤ (2 * f - (x + y + z)) * (X + Y + Z) := by
    linear_combination hx + hy + hz
  have hcoef : 2 * f - (x + y + z) ≤ A := by linarith only [hf, hS]
  have hinner' : B * (x + y + z) ≤ A * (X + Y + Z) :=
    hinner.trans (mul_le_mul_of_nonneg_right hcoef hT)
  have hgap : 0 < n / 2 - A := sub_pos.mpr hAh
  have hprod : 0 < A * (n / 2 - A) := mul_pos hA hgap
  have hcombine : B * (x + y + z) * (n / 2) ≤ A * (n / 2 - A) * e := by
    have hs := mul_le_mul_of_nonneg_left hstar hA.le
    have ht := mul_le_mul_of_nonneg_left hinner' hgap.le
    rw [← he]
    linear_combination hs + ht
  have hfloor := mul_le_mul_of_nonneg_right hB
    (mul_nonneg hSn (show 0 ≤ n / 2 by positivity))
  have hupper := mul_lt_mul_of_pos_left he_hi hprod
  have hscaled : n ^ 2 * (100 * n * (n - A)) <
      n ^ 2 * (1145 * A * (n / 2 - A)) := by
    rw [show n - A = x + y + z by linarith only [hS]]
    linear_combination 200 * hfloor + 10000 * hcombine + hupper
  have hbad := lt_of_mul_lt_mul_left hscaled (sq_nonneg n)
  nlinarith only [hbad, sq_nonneg (4580 * A - 1345 * n), sq_nonneg n]

end Erdos128LargeClassCuts

open Erdos128LargeClassCuts in
set_option maxHeartbeats 750000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H2_R1.H2 := by
  intro V _ _ G _ c n e d C a E _ hn _ _ he_hi _ _ hα _ _ _ _ _ _ _ _ _
    hmono hbranch hpair htriple
  exfalso
  have hind (i : Fin 4) : G.IsIndepSet (C i : Set V) := by
    intro u hu v hv _ hadj
    exact c.valid hadj ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  have hα₃ : 1000 * a 3 < 356 * n := by
    simpa only [a, Set.ncard_coe_finset] using hα (C 3 : Set V) (hind 3)
  have hsum : a 0 + a 1 + a 2 + a 3 = n := by
    simpa only [Fin.sum_univ_four, sum_const, smul_eq_mul, mul_one, card_univ] using
      (sum_fibers c (fun _ => 1)).symm
  have hsym (i j : Fin 4) : E i j = E j i := by
    simp only [E, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    simp [G.adj_comm]
  have hdiag (i : Fin 4) : E i i = 0 := by
    apply sum_eq_zero
    intro u hu
    rw [card_eq_zero, filter_eq_empty_iff]
    intro v hv hadj
    exact hind i hu hv (G.ne_of_adj hadj) hadj
  have hedge : (E 3 0 + E 3 1 + E 3 2) + (E 1 2 + E 0 2 + E 0 1) = e := by
    have h : (∑ i, ∑ j, E i j) = 2 * e := edge_total G c
    simp only [Fin.sum_univ_four, hdiag, hsym 0 3, hsym 1 3, hsym 2 3,
      hsym 1 0, hsym 2 0, hsym 2 1, zero_add, add_zero] at h
    omega
  have h01 : a 0 ≤ a 1 := hmono (by decide)
  have h12 : a 1 ≤ a 2 := hmono (by decide)
  have h23 : a 2 ≤ a 3 := hmono (by decide)
  have hA : a 3 ≤ n / 2 := by omega
  have hApos : 0 < a 3 := by omega
  have hcover : n / 2 ≤ a 0 + a 1 + a 2 := by omega
  have hxy : a 0 + a 1 ≤ n / 2 := by omega
  have hxz : a 0 + a 2 ≤ n / 2 := by omega
  have hyz : a 1 + a 2 ≤ n / 2 := by omega
  let B := n ^ 2 / 50 + 1
  have hB : n ^ 2 ≤ 50 * B := by dsimp [B]; omega
  have hp₀ := cast_pair hA (hpair 3 0 (by decide) hA (by omega))
  have hp₁ := cast_pair hA (hpair 3 1 (by decide) hA (by omega))
  have hp₂ := cast_pair hA (hpair 3 2 (by decide) hA (by omega))
  have hp : (B : ℚ) * ((a 0 : ℚ) + a 1 + a 2) ≤
      ((↑(n / 2 : ℕ) : ℚ) - a 3) * ((E 3 0 : ℚ) + E 3 1 + E 3 2) := by
    dsimp only [B]
    linear_combination hp₀ + hp₁ + hp₂
  have hx := cast_triple hyz (htriple 1 2 0 (by decide) (by decide) (by decide) hyz (by omega))
  have hy := cast_triple hxz (htriple 0 2 1 (by decide) (by decide) (by decide) hxz (by omega))
  have hz := cast_triple hxy (htriple 0 1 2 (by decide) (by decide) (by decide) hxy hcover)
  rw [hsym 1 0, hsym 2 0] at hx
  rw [hsym 2 1] at hy
  have hαq : (1000 : ℚ) * a 3 < 356 * (n : ℚ) := by exact_mod_cast hα₃
  have hf : (2 : ℚ) * (↑(n / 2 : ℕ) : ℚ) ≤ n := by
    exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
  apply cut_contradiction n (a 3) B (↑(n / 2 : ℕ)) e (a 0) (a 1) (a 2)
    ((E 3 0 : ℚ) + E 3 1 + E 3 2) (E 1 2) (E 0 2) (E 0 1)
  · exact_mod_cast (show 0 < n by omega)
  · exact_mod_cast hApos
  · linarith only [hαq, Nat.cast_nonneg (α := ℚ) n]
  · exact_mod_cast hB
  · linarith only [hf]
  · exact_mod_cast hsum
  · exact add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · exact add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · exact add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

  · exact_mod_cast hedge
  · exact_mod_cast he_hi
  · exact hp
  · exact hx
  · exact hy
  · exact hz
