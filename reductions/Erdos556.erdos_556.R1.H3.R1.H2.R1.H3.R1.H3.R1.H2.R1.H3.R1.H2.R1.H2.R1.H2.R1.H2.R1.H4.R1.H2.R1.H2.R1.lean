import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1`

Splits Regime `2B-SubA` (`41 <= n <= 63` odd, `n + 2 <= L1 <= L2 <= n + 12`) cleanly into two
sub-512 KiB proof leaves:
* `H1`: Sharp O-O v3 oracle (`4*L2, 8*L2, 11*L2, 14*L2, L1*L2/4`) + Sharp `P_2` `d >= 6, 8` oracle (`7*(A+B) <= 4*L`, `2*(A+B) <= L`).
* `H2`: Regime `2B-SubA` (`41 <= n <= 63` odd) closure via `OddCycleLibD1` + `OddCycleLibC1` + `willCrNew` + exact `decide`.
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1

open SimpleGraph Finset

/-- Sharp O-O v3 (`4, 8, 11, 14, L1*L2/4`) + Sharp `P_2` `d >= 6, 8` (`7*(A+B) <= 4*L`, `2*(A+B) <= L`). -/
def H1 : Prop :=
  (∀ (m L1 L2 : ℕ) [NeZero L1] [NeZero L2] (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
      (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
      13 ≤ L1 → L1 ≤ L2 → L2 ≤ 2 * L1 - 7 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
      (∀ j, G.Adj (f1 j) (f1 (j + 1))) → (∀ j, G.Adj (f2 j) (f2 (j + 1))) →
      ¬ (cycleGraph (L1 - 2) ⊑ G) →
      let cr := (Finset.univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card
      (L2 = L1 → cr ≤ 4 * L2) ∧ (L2 = L1 + 2 → cr ≤ 8 * L2) ∧
        (L2 = L1 + 4 → cr ≤ 11 * L2) ∧ (L2 = L1 + 6 → cr ≤ 14 * L2) ∧ 4 * cr ≤ L1 * L2) ∧
  (∀ (m L : ℕ) [NeZero L] (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (U : Set (Fin m))
      (f : Fin L ↪ Fin m), 15 ≤ L → Odd L → (∀ j, f j ∈ U) → (∀ j, G.Adj (f j) (f (j + 1))) →
      ¬ (cycleGraph (L - 2) ⊑ G.induce U) → ¬ (cycleGraph (L - 4) ⊑ G.induce U) → ¬ (cycleGraph (L - 6) ⊑ G.induce U) →
      ∀ u w v : Fin m, u ∈ U → w ∈ U → v ∈ U → u ≠ v → u ≠ w → w ≠ v →
      (∀ j, f j ≠ u) → (∀ j, f j ≠ w) → (∀ j, f j ≠ v) → G.Adj u w → G.Adj w v →
      let du := ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj u (f x))).card
      let dv := ((Finset.univ : Finset (Fin L)).filter (fun x => G.Adj v (f x))).card
      7 * (du + dv) ≤ 4 * L ∧ (¬ (cycleGraph (L - 8) ⊑ G.induce U) → 2 * (du + dv) ≤ L))

/-- Regime `2B-SubA` (`41 <= n <= 63` odd, `L2 <= n + 12`) given specialized O-O v3 and `P_2` `d >= 6, 8` bounds. -/
def H2 : Prop :=
  ∀ n m : ℕ, 41 ≤ n → n ≤ 63 → Odd n → 2*n+1 ≤ m → m ≤ 4*n-3 →
  ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj], ¬ (cycleGraph n ⊑ G) →
  ∀ (L1 L2 : ℕ) [NeZero L1] [NeZero L2] (f1 : Fin L1 ↪ Fin m) (f2 : Fin L2 ↪ Fin m),
  n+2 ≤ L1 → L1 ≤ L2 → L2 ≤ n+12 → Odd L1 → Odd L2 → (∀ i j, f1 i ≠ f2 j) →
  (∀ j, G.Adj (f1 j) (f1 (j+1))) → (∀ j, G.Adj (f2 j) (f2 (j+1))) →
  (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
  (∀ L', n ≤ L' → L' < L2 → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
  let cr := (univ.filter (fun p : Fin L1 × Fin L2 => G.Adj (f1 p.1) (f2 p.2))).card
  (L2 = L1 → cr ≤ 4*L2) → (L2 = L1+2 → cr ≤ 8*L2) →
  (L2 = L1+4 → cr ≤ 11*L2) → (L2 = L1+6 → cr ≤ 14*L2) → 4*cr ≤ L1*L2 →
  let k := (n-1)/2
  let fa := (fun t x => if x ≤ t then x*(x-1)/2 else if x ≤ 2*k then t*(t-1)/2 + ((x+1)/2)*((x+2)/2) - ((t+1)/2)*((t+2)/2) else t*(t-1)/2 + k*(k+1) - ((t+1)/2)*((t+2)/2) + k*(x-2*k))
  let S := univ.filter (fun v : Fin m => v ∉ Set.range f1 ∧ v ∉ Set.range f2)
  let d1f := fun u => ((univ : Finset (Fin L1)).filter (fun x => G.Adj u (f1 x))).card
  let d2f := fun u => ((univ : Finset (Fin L2)).filter (fun x => G.Adj u (f2 x))).card
  (∀ u ∈ S, ∀ w ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u w → G.Adj w v →
    (n+6 ≤ L1 → 7*(d1f u + d1f v) ≤ 4*L1) ∧ (n+8 ≤ L1 → 2*(d1f u + d1f v) ≤ L1) ∧
    (n+6 ≤ L2 → 7*(d2f u + d2f v) ≤ 4*L2) ∧ (n+8 ≤ L2 → 2*(d2f u + d2f v) ≤ L2)) →
  let eI := fun A : Finset (Fin m) => (G.induce (A : Set (Fin m))).edgeFinset.card
  ((S.card ≤ 2*k ∧ eI S ≤ k*S.card) ∨
   (2*k ≤ S.card ∧ ∃ t : ℕ, 3 ≤ t ∧ t ≤ 2*k ∧ eI S ≤ fa t S.card ∧
     (∀ U : Finset (Fin m), U ⊆ S → 2*eI S ≤ 2*eI (S \ U) + 2*(S.card - U.card) + U.card →
       2*eI S ≤ 2*fa t (S.card - U.card) + 2*(S.card - U.card) + U.card) ∧
     (4 ≤ t → ∃ H0 : Finset (Fin m), H0 ⊆ S ∧ H0.card = t ∧
       ∀ u ∈ H0, (t+1)/2 + 1 ≤ (H0.filter (G.Adj u)).card))) →
  6 * (G.edgeFinset.card + k * (4*n-3-m)) < (4*n-3) * (4*n-4)

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n m hn hn63 hodd hm_lo hm_hi G _ hno L1 L2 hne1 hne2 f1 f2
    hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2
  dsimp only
  intro hsubA
  have hno_pred1 : ¬ (cycleGraph (L1 - 2) ⊑ G) := by
    refine hm1 (L1 - 2) (by omega) (by omega) ?_
    rcases ho1 with ⟨j, hj⟩; exact ⟨j - 1, by omega⟩
  obtain ⟨heq, hgap2, hgap4, hgap6, h4c⟩ := h1.1 m L1 L2 G f1 f2 (by omega) hL12 (by omega) ho1 ho2 hd hf1 hf2 hno_pred1
  have hcopy_univ : ∀ L', ¬ (cycleGraph L' ⊑ G) → ¬ (cycleGraph L' ⊑ G.induce (Set.univ : Set (Fin m))) := by
    intro L' hnc ⟨c⟩
    exact hnc ⟨⟨⟨fun x => (c x).val, fun h => c.toHom.map_rel' h⟩, fun _ _ h => c.injective (Subtype.ext h)⟩⟩
  have hp2_S : ∀ u ∈ Finset.univ.filter (fun v : Fin m => v ∉ Set.range f1 ∧ v ∉ Set.range f2),
      ∀ w ∈ Finset.univ.filter (fun v : Fin m => v ∉ Set.range f1 ∧ v ∉ Set.range f2),
      ∀ v ∈ Finset.univ.filter (fun v : Fin m => v ∉ Set.range f1 ∧ v ∉ Set.range f2),
      u ≠ v → G.Adj u w → G.Adj w v →
      let d1f := fun u => ((Finset.univ : Finset (Fin L1)).filter (fun x => G.Adj u (f1 x))).card
      let d2f := fun u => ((Finset.univ : Finset (Fin L2)).filter (fun x => G.Adj u (f2 x))).card
      (n + 6 ≤ L1 → 7 * (d1f u + d1f v) ≤ 4 * L1) ∧ (n + 8 ≤ L1 → 2 * (d1f u + d1f v) ≤ L1) ∧
      (n + 6 ≤ L2 → 7 * (d2f u + d2f v) ≤ 4 * L2) ∧ (n + 8 ≤ L2 → 2 * (d2f u + d2f v) ≤ L2) := by
    intro u hu w hw v hv huv huw hwv
    have hu1 : ∀ i, f1 i ≠ u := fun i h => (Finset.mem_filter.mp hu).2.1 ⟨i, h⟩
    have hw1 : ∀ i, f1 i ≠ w := fun i h => (Finset.mem_filter.mp hw).2.1 ⟨i, h⟩
    have hv1 : ∀ i, f1 i ≠ v := fun i h => (Finset.mem_filter.mp hv).2.1 ⟨i, h⟩
    have hu2 : ∀ j, f2 j ≠ u := fun j h => (Finset.mem_filter.mp hu).2.2 ⟨j, h⟩
    have hw2 : ∀ j, f2 j ≠ w := fun j h => (Finset.mem_filter.mp hw).2.2 ⟨j, h⟩
    have hv2 : ∀ j, f2 j ≠ v := fun j h => (Finset.mem_filter.mp hv).2.2 ⟨j, h⟩
    have huU1 : u ∈ {x : Fin m | x ∉ Set.range f1} := (Finset.mem_filter.mp hu).2.1
    have hwU1 : w ∈ {x : Fin m | x ∉ Set.range f1} := (Finset.mem_filter.mp hw).2.1
    have hvU1 : v ∈ {x : Fin m | x ∉ Set.range f1} := (Finset.mem_filter.mp hv).2.1
    have hf2U1 : ∀ j, f2 j ∈ {x : Fin m | x ∉ Set.range f1} := fun j ⟨i, hi⟩ => hd i j hi
    refine ⟨fun h6 => ?_, fun h8 => ?_, fun h6 => ?_, fun h8 => ?_⟩
    · exact (h1.2 m L1 G Set.univ f1 (by omega) ho1 (fun _ => Set.mem_univ _) hf1
        (hcopy_univ _ (hm1 (L1 - 2) (by omega) (by omega) (by rcases ho1 with ⟨q, rfl⟩; exact ⟨q - 1, by omega⟩)))
        (hcopy_univ _ (hm1 (L1 - 4) (by omega) (by omega) (by rcases ho1 with ⟨q, rfl⟩; exact ⟨q - 2, by omega⟩)))
        (hcopy_univ _ (hm1 (L1 - 6) (by omega) (by omega) (by rcases ho1 with ⟨q, rfl⟩; exact ⟨q - 3, by omega⟩)))
        u w v (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) huv (G.ne_of_adj huw) (G.ne_of_adj hwv)
        hu1 hw1 hv1 huw hwv).1
    · exact (h1.2 m L1 G Set.univ f1 (by omega) ho1 (fun _ => Set.mem_univ _) hf1
        (hcopy_univ _ (hm1 (L1 - 2) (by omega) (by omega) (by rcases ho1 with ⟨q, rfl⟩; exact ⟨q - 1, by omega⟩)))
        (hcopy_univ _ (hm1 (L1 - 4) (by omega) (by omega) (by rcases ho1 with ⟨q, rfl⟩; exact ⟨q - 2, by omega⟩)))
        (hcopy_univ _ (hm1 (L1 - 6) (by omega) (by omega) (by rcases ho1 with ⟨q, rfl⟩; exact ⟨q - 3, by omega⟩)))
        u w v (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) huv (G.ne_of_adj huw) (G.ne_of_adj hwv)
        hu1 hw1 hv1 huw hwv).2
        (hcopy_univ _ (hm1 (L1 - 8) (by omega) (by omega) (by rcases ho1 with ⟨q, rfl⟩; exact ⟨q - 4, by omega⟩)))
    · exact (h1.2 m L2 G {x | x ∉ Set.range f1} f2 (by omega) ho2 hf2U1 hf2
        (hm2 (L2 - 2) (by omega) (by omega) (by rcases ho2 with ⟨q, rfl⟩; exact ⟨q - 1, by omega⟩))
        (hm2 (L2 - 4) (by omega) (by omega) (by rcases ho2 with ⟨q, rfl⟩; exact ⟨q - 2, by omega⟩))
        (hm2 (L2 - 6) (by omega) (by omega) (by rcases ho2 with ⟨q, rfl⟩; exact ⟨q - 3, by omega⟩))
        u w v huU1 hwU1 hvU1 huv (G.ne_of_adj huw) (G.ne_of_adj hwv)
        hu2 hw2 hv2 huw hwv).1
    · exact (h1.2 m L2 G {x | x ∉ Set.range f1} f2 (by omega) ho2 hf2U1 hf2
        (hm2 (L2 - 2) (by omega) (by omega) (by rcases ho2 with ⟨q, rfl⟩; exact ⟨q - 1, by omega⟩))
        (hm2 (L2 - 4) (by omega) (by omega) (by rcases ho2 with ⟨q, rfl⟩; exact ⟨q - 2, by omega⟩))
        (hm2 (L2 - 6) (by omega) (by omega) (by rcases ho2 with ⟨q, rfl⟩; exact ⟨q - 3, by omega⟩))
        u w v huU1 hwU1 hvU1 huv (G.ne_of_adj huw) (G.ne_of_adj hwv)
        hu2 hw2 hv2 huw hwv).2
        (hm2 (L2 - 8) (by omega) (by omega) (by rcases ho2 with ⟨q, rfl⟩; exact ⟨q - 4, by omega⟩))
  exact @h2 n m hn hn63 hodd hm_lo hm_hi G _ hno L1 L2 hne1 hne2 f1 f2
    hL1 hL12 hL2 ho1 ho2 hd hf1 hf2 hm1 hm2 heq hgap2 hgap4 hgap6 h4c hp2_S hsubA

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
