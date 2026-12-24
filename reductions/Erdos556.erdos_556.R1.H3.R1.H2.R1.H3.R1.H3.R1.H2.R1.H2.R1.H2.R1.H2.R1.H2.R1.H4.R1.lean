import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Reduction `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1`

Splits Main Assembly `Erdos556.erdos_556.R1.H3.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4` (`11 <= n <= 53` odd) into four modular sub-512 KiB leaves:
* `H1`: AsymDFLY cross-edge oracle (`asym_dfly_cross_hi_a_any`, `asym_dfly_R_cluster_cap`,
  `asym_dfly_dp2_hi_a_ext_deg4`, `asym_dfly_dp2_hi_a_sharp`, `dfly_L19_44`).
* `H2`: Williamson panconnected cross-edge oracle (`williamson_cross_edge_bound_cap`,
  `will_sym_1shift_bound`, `will_L19_tge5`).
* `H3`: Block-cut + closed-form DP closure for `11 <= n <= 29` odd (`10` orders).
* `H4`: Block-cut + closed-form DP closure for `31 <= n <= 53` odd (`12` orders).
-/

namespace OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

open SimpleGraph Finset

private def rClusterEff (L p q : ℕ) : ℕ :=
  if q < p then L
  else if L / 2 ≤ q ∧ 3 * (p - 1) < L then min (p - 1) L
  else if q < 2 * p - 1 then min L ((p * L) / (q + 1))
  else
    let pm := p - 1
    let t0 := L / (pm + q)
    let r := L % (pm + q)
    max (min pm L) (t0 * pm + (r - q))

private def DFLYCrossOracle : Prop :=
  ∀ (m k d : ℕ), 5 ≤ k → 2 ≤ d → Even d →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      ¬ (cycleGraph (2 * k + 1) ⊑ G) →
      ∀ (f : Fin (2 * k + 1 + d) → Fin m), Function.Injective f →
        (∀ i, G.Adj (f i) (f (i + 1))) →
        ∀ (A B : Finset (Fin m)), Disjoint A B →
          (∀ u ∈ A ∪ B, ∀ i, u ≠ f i) →
          3 ≤ A.card → A.card ≤ B.card →
          (∀ a ∈ A, (B.card + 1) / 2 + 1 ≤ (B.filter (G.Adj a)).card) →
          (∀ b ∈ B, (A.card + 1) / 2 + 1 ≤ (A.filter (G.Adj b)).card) →
          let L := 2 * k + 1 + d
          let dO : Fin m → ℕ := fun u => (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card
          let eA := ∑ u ∈ A, dO u
          let eB := ∑ v ∈ B, dO v
          let eAB := ∑ u ∈ A, (B.filter (G.Adj u)).card
          let eO := (G.induce ((Finset.univ.image f : Finset (Fin m)) : Set (Fin m))).edgeFinset.card
          (k + 1 ≤ A.card → 2 * (eA + eB) ≤ 2 * B.card * (d + 4) + L) ∧
          (∀ cap : ℕ, (∀ u ∈ A ∪ B, dO u ≤ cap) →
            let p := d / 2 + 2
            let qA := min (d / 2 + A.card) ((L - 1) / 2)
            let qB := min (d / 2 + A.card + (if A.card < B.card then 1 else 0)) ((L - 1) / 2)
            let wA := rClusterEff L p qA
            let wB := rClusterEff L p qB
            let ncap := L - 2 * min (A.card - 1) (k - 2)
            let wA2 := min wA ncap
            let wB2 := min wB ncap
            (eB = 0 → eA + eB ≤ min (wA * A.card + (L - wA)) (A.card * cap)) ∧
            (eA = 0 → eA + eB ≤ min (wB * B.card + (L - wB)) (B.card * cap)) ∧
            (0 < eA → 0 < eB → eA + eB ≤
              min (wA2 * A.card + (ncap - wA2)) (A.card * cap) +
              min (wB2 * B.card + (ncap - wB2)) (B.card * cap))) ∧
          (d = 2 → k + 1 ≤ A.card → 0 < eA → 0 < eB →
            (∀ w : Fin m, w ∉ A ∪ B → (∀ i, w ≠ f i) → (∃ u ∈ A ∪ B, G.Adj w u) → dO w ≤ 4) ∧
            eA ≤ 2 * A.card ∧ eB ≤ 2 * B.card ∧
            (∀ hi : ℕ,
              (∀ I : Finset (Fin m), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ hi) →
              (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) →
              (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) →
              (B.card = hi → False) ∧
              (B.card + 1 = hi → eO < (2 * k - 1) * (2 * k - 2) / 2 → eB ≤ B.card + 4) ∧
              (B.card + 2 = hi → A.card = B.card →
                ((k = 5 ∧ eO ≤ 26) ∨ (k = 6 ∧ eO ≤ 39) ∨ (k = 7 ∧ eO ≤ 52)) →
                eAB + eA + eB ≤ A.card * B.card + 2 * A.card + B.card + 4))) ∧
          (k = 8 → d = 2 → A.card = 4 → B.card = 4 → eA + eB ≤ 40)

private def WillCrossOracle : Prop :=
  ∀ (m k d : ℕ), 5 ≤ k → 2 ≤ d →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      ¬ (cycleGraph (2 * k + 1) ⊑ G) →
      ∀ (f : Fin (2 * k + 1 + d) → Fin m), Function.Injective f →
        (∀ i, G.Adj (f i) (f (i + 1))) →
        ∀ (H0 : Finset (Fin m)), (∀ u ∈ H0, ∀ i, u ≠ f i) →
          4 ≤ H0.card →
          (∀ u ∈ H0, (H0.card + 1) / 2 + 1 ≤ (H0.filter (G.Adj u)).card) →
          let L := 2 * k + 1 + d
          let dO : Fin m → ℕ := fun u => (Finset.univ.filter (fun x : Fin L => G.Adj u (f x))).card
          let eH := ∑ u ∈ H0, dO u
          (d ≤ 12 → d + 7 ≤ 2 * k → d + 6 ≤ H0.card → H0.card ≤ 2 * k →
            ∀ a0, (∀ u ∈ H0, dO u ≤ a0) → 3 * eH ≤ (H0.card - 1) * (L - H0.card + d + 7) + 3 * a0) ∧
          (H0.card ≤ L → ∀ a0, (∀ u ∈ H0, dO u ≤ a0) →
            ∀ lo hi : ℕ, 1 ≤ lo → hi ≤ L - 1 → lo ≤ hi →
              (∀ r, lo ≤ r → r ≤ hi → (d + 4 ≤ r ∧ r ≤ d + H0.card + 1) ∨ (2 * k + 1 - H0.card - 1 ≤ r ∧ r ≤ 2 * k - 3)) →
              2 * eH ≤ (H0.card - 1) * (L - (hi - lo + 1) + 1) + 2 * a0) ∧
          (k = 8 → d = 2 → 5 ≤ H0.card → eH ≤ 5 * H0.card)

private def VZ11_L : Prop :=
  ∀ n m : ℕ, 11 ≤ n → Odd n → n ≤ m →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      (∀ v : Fin m, (G.induce {u | u ≠ v}).Connected) → ¬ G.IsBipartite →
      (∀ L, n ≤ L → Odd L → ¬ (cycleGraph L ⊑ G)) →
      ∃ v : Fin m, G.degree v ≤ (n - 1) / 2

private def EOOracle_L : Prop :=
  ∀ n m : ℕ, 11 ≤ n → n ≤ 53 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      ∀ (L1 : ℕ) [NeZero L1] (f1 : Fin L1 ↪ Fin m), n + 2 ≤ L1 → Odd L1 →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        let O : Finset (Fin m) := Finset.univ.image f1
        let M := (n - 5) / 2
        (G.induce (O : Set (Fin m))).edgeFinset.card ≤
          min ((n - 1) / 2 * L1) (L1 + 2 + (M / 3) * L1 + (M % 3) * ((L1 - 1) / 2)) ∧
        (n = 11 → L1 = 13 → (G.induce (O : Set (Fin m))).edgeFinset.card ≤ 26)

private def CrossOracle_L : Prop :=
  ∀ n m : ℕ, 11 ≤ n → n ≤ 53 → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
    ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
      ∀ (L1 : ℕ) [NeZero L1] (f1 : Fin L1 ↪ Fin m), n + 2 ≤ L1 → Odd L1 →
        (∀ j, G.Adj (f1 j) (f1 (j + 1))) →
        (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
        let dO : Fin m → ℕ := fun u => (Finset.univ.filter (fun x : Fin L1 => G.Adj u (f1 x))).card
        (∀ u, u ∉ Set.range f1 → dO u ≤ min ((L1 - 1) / 2) ((4 * L1) / (L1 - n + 6))) ∧
        (∀ u v, u ∉ Set.range f1 → v ∉ Set.range f1 → u ≠ v →
          min (dO u) (dO v) ≤ (3 * L1 + 14) / 8 ∧
          (L1 = 13 → min (dO u) (dO v) ≤ 4) ∧
          (L1 = 19 → min (dO u) (dO v) ≤ 7 ∧ (8 ≤ max (dO u) (dO v) → min (dO u) (dO v) ≤ 6))) ∧
        (∀ u w v, u ∉ Set.range f1 → w ∉ Set.range f1 → v ∉ Set.range f1 →
          u ≠ v → G.Adj u w → G.Adj w v →
          min (dO u) (dO v) ≤ (if 4 ≤ L1 - n then L1 / 3 else (L1 + 4) / 3) ∧
          (L1 = 15 → min (dO u) (dO v) ≤ 4) ∧
          (L1 = 17 → min (dO u) (dO v) ≤ 5) ∧
          ((L1 = 21 ∨ L1 = 23 ∨ L1 = 29) → 3 * min (dO u) (dO v) ≤ L1 + 2))

private def BandGoal (lo hi : ℕ) : Prop :=
  VZ11_L → EOOracle_L → CrossOracle_L →
    ∀ n m : ℕ, lo ≤ n → n ≤ hi → Odd n → 2 * n + 1 ≤ m → m ≤ 4 * n - 3 →
      ∀ (G : SimpleGraph (Fin m)) [DecidableRel G.Adj],
        (∀ S : Finset (Fin m), (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → S.card ≤ (3 * n - 1) / 2) →
        ¬ (cycleGraph n ⊑ G) →
        ∀ (L1 : ℕ) [NeZero L1] (f1 : Fin L1 ↪ Fin m), n + 2 ≤ L1 → Odd L1 →
          (∀ j, G.Adj (f1 j) (f1 (j + 1))) →
          (∀ L', n ≤ L' → L' < L1 → Odd L' → ¬ (cycleGraph L' ⊑ G)) →
          (∀ L', n ≤ L' → Odd L' → ¬ (cycleGraph L' ⊑ G.induce {v | v ∉ Set.range f1})) →
          6 * (G.edgeFinset.card + ((n - 1) / 2) * (4 * n - 3 - m)) < (4 * n - 3) * (4 * n - 4)

/-- AsymDFLY cross-edge oracle (`11 <= n <= 53` odd). -/
def H1 : Prop := DFLYCrossOracle

/-- Williamson panconnected cross-edge oracle (`11 <= n <= 53` odd). -/
def H2 : Prop := WillCrossOracle

/-- Block-cut + closed-form DP closure for `11 <= n <= 29` odd (`10` orders). -/
def H3 : Prop := DFLYCrossOracle → WillCrossOracle → BandGoal 11 29

/-- Block-cut + closed-form DP closure for `31 <= n <= 53` odd (`12` orders). -/
def H4 : Prop := DFLYCrossOracle → WillCrossOracle → BandGoal 31 53

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 hvz heo hcr n m hn hn53 hodd hm_lo hm_hi G hdec hind hno L1 hne1 f1 hL1_ge hL1_odd hf1 hmin1 hrem
  by_cases h29 : n ≤ 29
  · exact @h3 h1 h2 hvz heo hcr n m hn h29 hodd hm_lo hm_hi G hdec hind hno L1 hne1 f1 hL1_ge hL1_odd hf1 hmin1 hrem
  · have h31 : 31 ≤ n := by rcases hodd with ⟨k, rfl⟩; omega
    exact @h4 h1 h2 hvz heo hcr n m h31 hn53 hodd hm_lo hm_hi G hdec hind hno L1 hne1 f1 hL1_ge hL1_odd hf1 hmin1 hrem

end OMA.R_Erdos556_erdos_556_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
