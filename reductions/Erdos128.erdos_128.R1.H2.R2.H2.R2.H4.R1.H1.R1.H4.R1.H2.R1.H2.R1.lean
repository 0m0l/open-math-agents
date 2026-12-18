import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1

/-!
Root the cycle at a pair of maximum codegree and split at one tenth of the
order. A counterexample must exclude every rational half cut, with its mass
rounded down before the comparison.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c z : V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d := fun v => (N v).ncard
    let C := fun x y => (N x ∩ N y).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let U := fun x y => N x ∪ N y
    let R := fun x y => Set.univ \ U x y
    let D := ∑ v, d v ^ 2
    G.CliqueFree 3 → 17 ≤ n → ¬ G.Colorable 4 →
    934 * n ^ 2 < 10000 * e → 8 * e ≤ n ^ 2 →
    2 * D ≤ n * e → 11240 * D + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n ∧
      2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2 * (U x y).ncard < n) →
    (∃ x y w, x ≠ y ∧ x ≠ w ∧ y ≠ w ∧ ¬ G.Adj x y ∧ ¬ G.Adj x w ∧
      ¬ G.Adj y w ∧ n ≤ 2 * (U x y ∪ N w).ncard) →
    10 * n * e < 6 * D + n ^ 3 →
    3 * n * D + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v, 4 * E (Set.univ \ N v) < (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v, 16 * d v < 5 * n) → (∃ v, 4 * d v ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (∀ S : Set V, n ≤ 2 * S.ncard → 2 * S.ncard ^ 2 < 25 * E S) →
    (∀ x y, ¬ (G.induce (R x y)).Colorable 2) →
    (∃ u v, G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧ 625 * (R u v).ncard < 392 * n ∧
      1000 * E (R u v) < 47 * n ^ 2 ∧ 3 * n ^ 2 < 400 * E (U u v) ∧ 250 * E (U u v) < 11 * n ^ 2) →
    (∀ x y, x ≠ y → C x y ≤ C a c) →
    (a ≠ c ∧ b ≠ z ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c z ∧ G.Adj z a ∧
      Disjoint (U a c) (U b z) ∧ 2 * (R a c).ncard ^ 2 < 25 * E (R a c) ∧
      2 * (R b z).ncard ^ 2 < 25 * E (R b z)) →
    10 * C a c < n →
    (∀ w : V → ℚ, (∀ v, 0 ≤ w v ∧ w v ≤ 1) → (↑(n / 2) : ℚ) ≤ ∑ v, w v →
      (n : ℚ) ^ 2 < 25 * (∑ x, ∑ y, if G.Adj x y then w x * w y else 0)) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b c z : V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d := fun v => (N v).ncard
    let C := fun x y => (N x ∩ N y).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let U := fun x y => N x ∪ N y
    let R := fun x y => Set.univ \ U x y
    let D := ∑ v, d v ^ 2
    G.CliqueFree 3 → 17 ≤ n → ¬ G.Colorable 4 →
    934 * n ^ 2 < 10000 * e → 8 * e ≤ n ^ 2 →
    2 * D ≤ n * e → 11240 * D + 931 * n ^ 3 < 14163 * n * e →
    (∀ I, G.IsIndepSet I → 8 * I.ncard < 3 * n ∧
      2 * n * (n - I.ncard) ^ 2 < 25 * (n - 2 * I.ncard) * e) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2 * (U x y).ncard < n) →
    (∃ x y w, x ≠ y ∧ x ≠ w ∧ y ≠ w ∧ ¬ G.Adj x y ∧ ¬ G.Adj x w ∧
      ¬ G.Adj y w ∧ n ≤ 2 * (U x y ∪ N w).ncard) →
    10 * n * e < 6 * D + n ^ 3 →
    3 * n * D + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ v, d v ^ 3) →
    (∀ v, 4 * E (Set.univ \ N v) < (n - 1 - d v) * (n - 2 * d v)) →
    (∀ v, 16 * d v < 5 * n) → (∃ v, 4 * d v ≤ n) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n) →
    (∀ S : Set V, n ≤ 2 * S.ncard → 2 * S.ncard ^ 2 < 25 * E S) →
    (∀ x y, ¬ (G.induce (R x y)).Colorable 2) →
    (∃ u v, G.Adj u v ∧ d u ≤ d v ∧ 41 * n < 250 * d u ∧ 4 * e ≤ n * (d u + d v) ∧
      (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) ∧ 625 * (R u v).ncard < 392 * n ∧
      1000 * E (R u v) < 47 * n ^ 2 ∧ 3 * n ^ 2 < 400 * E (U u v) ∧ 250 * E (U u v) < 11 * n ^ 2) →
    (∀ x y, x ≠ y → C x y ≤ C a c) →
    (a ≠ c ∧ b ≠ z ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c z ∧ G.Adj z a ∧
      Disjoint (U a c) (U b z) ∧ 2 * (R a c).ncard ^ 2 < 25 * E (R a c) ∧
      2 * (R b z).ncard ^ 2 < 25 * E (R b z)) →
    n ≤ 10 * C a c ∧ 8 * C a c < n →
    (∀ w : V → ℚ, (∀ v, 0 ≤ w v ∧ w v ≤ 1) → (↑(n / 2) : ℚ) ≤ ∑ v, w v →
      (n : ℚ) ^ 2 < 25 * (∑ x, ∑ y, if G.Adj x y then w x * w y else 0)) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
  classical
  intro hLow hHigh V _ G
  dsimp only
  intro hTF hn hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5 hUnion hTriple
    hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge hCodegree hC4
  by_contra hNoHalf
  let N := G.neighborSet
  let C : V → V → ℕ := fun x y => (N x ∩ N y).ncard
  let U : V → V → Set V := fun x y => N x ∪ N y
  let R : V → V → Set V := fun x y => Set.univ \ U x y
  let n := Fintype.card V
  obtain ⟨a₀, b₀, c₀, z₀, hac₀, hbz₀, hab₀, hbc₀, hcz₀, hza₀, _, _, _, _⟩ := hC4
  have two_le_codegree : 2 ≤ C a₀ c₀ := by
    apply Nat.succ_le_of_lt
    exact (Set.one_lt_ncard_iff (s := N a₀ ∩ N c₀)).mpr ⟨b₀, z₀, ⟨hab₀, hbc₀.symm⟩, ⟨hza₀.symm, hcz₀⟩, hbz₀⟩
  let P : Finset (V × V) := univ.filter (fun p => p.1 ≠ p.2)
  have hmem (x y : V) : (x, y) ∈ P ↔ x ≠ y := by simp [P]
  obtain ⟨⟨a, c⟩, hp, hmax⟩ :=
    P.exists_max_image (fun p => C p.1 p.2) ⟨(a₀, c₀), (hmem _ _).mpr hac₀⟩
  have hac := (hmem a c).mp hp
  have hmax' : ∀ x y, x ≠ y → C x y ≤ C a c :=
    fun x y hxy => hmax (x, y) ((hmem x y).mpr hxy)
  have htwo : 1 < C a c := lt_of_lt_of_le two_le_codegree (hmax' a₀ c₀ hac₀)
  have hcap : 8 * C a c < n := hCodegree a c hac
  have hn' : 17 ≤ n := by omega
  obtain ⟨b, z, hb, hz, hbz⟩ := (Set.one_lt_ncard_iff (s := N a ∩ N c)).mp htwo
  have hab : G.Adj a b := hb.1
  have hbc : G.Adj b c := hb.2.symm
  have hcz : G.Adj c z := hz.2
  have hza : G.Adj z a := hz.1.symm
  have hdiag {x y w : V} (hxy : G.Adj x y) (hwy : G.Adj w y) : ¬ G.Adj x w :=
    not_adj_of_cliqueFree_three hTF hxy hwy.symm
  have hd : Disjoint (U a c) (U b z) := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    rcases hx with ha | hc <;> rcases hy with hb | hz
    · exact hdiag ha hb hab
    · exact hdiag ha hz hza.symm
    · exact hdiag hc hb hbc.symm
    · exact hdiag hc hz hcz
  have hrem {x y : V} (hxy : ¬ G.Adj x y) :
      2 * (R x y).ncard ^ 2 < 25 * (G.induce (R x y)).edgeSet.ncard := by
    apply hDensity
    have hsize := Set.ncard_compl_add_ncard (U x y)
    rw [Nat.card_eq_fintype_card, Set.compl_eq_univ_sdiff] at hsize
    have hsmall : 2 * (U x y).ncard < n := hUnion x y hxy
    change n ≤ 2 * (R x y).ncard
    change (R x y).ncard + (U x y).ncard = n at hsize
    omega
  have hcut : ∀ w : V → ℚ, (∀ v, 0 ≤ w v ∧ w v ≤ 1) →
      (↑(n / 2) : ℚ) ≤ ∑ v, w v →
      (n : ℚ) ^ 2 < 25 * (∑ x, ∑ y, if G.Adj x y then w x * w y else 0) := by
    intro w hbox hmass
    apply lt_of_not_ge
    intro hedge
    exact hNoHalf (fractional_sparse_half G w hbox hmass hedge)
  have hcycle : a ≠ c ∧ b ≠ z ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c z ∧ G.Adj z a ∧
      Disjoint (U a c) (U b z) ∧
      2 * (R a c).ncard ^ 2 < 25 * (G.induce (R a c)).edgeSet.ncard ∧
      2 * (R b z).ncard ^ 2 < 25 * (G.induce (R b z)).edgeSet.ncard := ⟨hac, hbz, hab, hbc, hcz, hza, hd, hrem (hdiag hab hbc.symm),
    hrem (hdiag hab.symm hza)⟩
  by_cases hk : 10 * C a c < n
  · exact hLow V G a b c z hTF hn' hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5
      hUnion hTriple hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge
      hmax' hcycle hk hcut
  · exact hHigh V G a b c z hTF hn' hNot4 heLow heHigh hMoment hMomentSharp hIndep hNotC5
      hUnion hTriple hWalk hCubic hDelete hMaxDeg hLowDeg hEdgeDeg hDensity hR hMaxEdge
      hmax' hcycle ⟨le_of_not_gt hk, hcap⟩ hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
