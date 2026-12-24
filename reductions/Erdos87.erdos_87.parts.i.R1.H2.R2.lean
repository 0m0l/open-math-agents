import OMAReductions.R_Erdos87_erdos_87_parts_i_R1

-- Reduction Erdos87.erdos_87.parts.i.R1.H2.R2
-- Credit: @Falcury

namespace OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R2

open SimpleGraph Filter Finset

/-- Finite smoothness estimate. At each step of the two-colour recursion
charge a factor δ to a target above m and at most 1−δ to the other.
Stop when both targets are ≤ m. -/
def H1 : Prop := ∀ (m k : ℕ), 1 ≤ m → m ≤ k → ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 →
    ((1-δ)^k * δ^(k-m))^2 * (diagonalRamsey k : ℝ) ≤ (diagonalRamsey m : ℝ)

/-- Only graphs with both a linear clique deficit and a linear surplus
of vertices remain. The fraction 1/D can be arbitrarily small but is
fixed before the eventual quantifier. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ε < 1 → ∀ D : ℕ, 2 ≤ D → ∀ᶠ k : ℕ in atTop,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.chromaticNumber = (k : ℕ∞) →
      ¬ completeGraph (Fin (k - k/D)) ⊑ G →
      k + k/D < Fintype.card V →
      (Fintype.card V : ℝ) ≤ (1 - ε) ^ k * (diagonalRamsey k : ℝ) →
      (diagonalGraphRamsey G : ℝ) > (1 - ε) ^ k * (diagonalRamsey k : ℝ)

/-- Choose one representative of each colour. At most |V|−k colours
are used by the remaining vertices. The other representatives form a
clique, since two nonadjacent singleton classes could be merged. -/
theorem singles {V : Type} [Fintype V] (G : SimpleGraph V) {k m : ℕ}
    (hc : G.chromaticNumber = (k : ℕ∞)) (hv : Fintype.card V + m ≤ k+k) :
    completeGraph (Fin m) ⊑ G := by
  classical
  have sur := SimpleGraph.le_chromaticNumber_iff_forall_surjective.mp hc.ge
  obtain ⟨C⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hc.le
  obtain ⟨g,hg⟩ := (sur C).hasRightInverse
  let X := (univ : Finset V) \ univ.image g
  let I := (univ : Finset (Fin k)) \ X.image C
  have card : m ≤ I.card := by
    have gcard : (univ.image g).card = k := by
      rw [card_image_of_injective _ hg.injective, card_univ, Fintype.card_fin]
    have kg := Fintype.card_le_of_injective g hg.injective
    rw [Fintype.card_fin] at kg
    have xc : X.card = Fintype.card V - k := by
      unfold X
      rw [card_sdiff_of_subset (subset_univ _), card_univ, gcard]
    have im : (X.image C).card ≤ X.card := card_image_le
    unfold I
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  have unique {i : Fin k} (hi : i ∈ I) (x : V) (hx : C x = i) : x = g i := by
    have mem : x ∈ univ.image g := by
      by_contra hn
      exact (mem_sdiff.mp hi).2 (mem_image.mpr ⟨x, mem_sdiff.mpr ⟨mem_univ _,hn⟩, hx⟩)
    obtain ⟨j,_,rfl⟩ := mem_image.mp mem
    rw [← hx, hg j]
  have adj {i j : Fin k} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j) : G.Adj (g i) (g j) := by
    by_contra missing
    let D : G.Coloring (Fin k) := ⟨fun x => if C x = i then j else C x, by
      intro x y edge
      change (if C x = i then j else C x) ≠ (if C y = i then j else C y)
      have diff := C.valid edge
      split_ifs with a b b
      · exact (diff (a.trans b.symm)).elim
      · intro e
        rw [unique hi x a, unique hj y e.symm] at edge
        exact missing edge
      · intro e
        rw [unique hj x e, unique hi y b] at edge
        exact missing edge.symm
      · exact diff⟩
    obtain ⟨x,eq⟩ := sur D i
    change (if C x = i then j else C x) = i at eq
    split_ifs at eq with h
    · exact ne eq.symm
    · exact h eq
  let f : Fin m → I := fun i => I.equivFin.symm (Fin.castLE card i)
  have fi : Function.Injective f := I.equivFin.symm.injective.comp (Fin.castLE_injective card)
  refine ⟨⟨⟨fun i => g (f i), ?_⟩, hg.injective.comp (Subtype.val_injective.comp fi)⟩⟩
  intro i j e
  exact adj (f i).property (f j).property (fun h => e (fi (Subtype.ext h)))

/-- A positive fraction of the clique order can be lost. -/
theorem scale (ε : ℝ) (hp : 0 < ε) (hs : ε < 1) :
    ∃ D : ℕ, 2 ≤ D ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
      ∀ k : ℕ, 1 ≤ k → (1-ε)^k < ((1-δ)^k * δ^(k/D))^2 := by
  let δ := ε/8
  have dp : 0 < δ := by unfold δ; linarith
  have ds : δ ≤ 1/2 := by unfold δ; linarith
  have pos : 0 < 1-δ := by linarith
  have small : 1-δ < 1 := by linarith
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one dp small
  refine ⟨r+2,by omega,δ,dp,ds,?_⟩
  intro k hk
  have step : (1-δ)^(r+2) ≤ δ :=
    (pow_le_pow_of_le_one pos.le small.le (by omega : r ≤ r+2)).trans hr.le
  have bound : (1-δ)^k ≤ δ^(k/(r+2)) := by
    apply le_trans (pow_le_pow_of_le_one pos.le small.le (Nat.mul_div_le k (r+2)))
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) step _
  have gap : 1-ε < (1-δ)^4 := by
    have aux := one_add_mul_le_pow (show (-2:ℝ) ≤ -δ by linarith) 4
    norm_num at aux
    change 1-ε < (1 + -δ)^4
    unfold δ at *
    linarith
  calc
    _ < ((1-δ)^4)^k := pow_lt_pow_left₀ gap (by linarith) (by omega)
    _ = ((1-δ)^k * (1-δ)^k)^2 := by rw [← pow_mul, mul_comm 4, pow_mul]; ring
    _ ≤ _ := by gcongr

theorem main : H1 → H2 → OMA.R_Erdos87_erdos_87_parts_i_R1.H2 := by
  intro smooth rest ε hp hs
  obtain ⟨D,hD,δ,dp,ds,gap⟩ := scale ε hp hs
  filter_upwards [rest ε hp hs D hD, eventually_ge_atTop 1] with k hk big V _ G hc _ size
  have divlt := Nat.div_lt_self (by omega : 0 < k) (by omega : 1 < D)
  by_cases clique : completeGraph (Fin (k - k/D)) ⊑ G
  · have lower : (k : ℝ) ≤ (diagonalRamsey k : ℝ) := by
      have aux := OMA.R_Erdos87_erdos_87_parts_i_R1.card_le_graphRamsey (completeGraph (Fin k))
      rw [Fintype.card_fin] at aux
      exact_mod_cast aux
    have pos : (0 : ℝ) < diagonalRamsey k := lt_of_lt_of_le (by exact_mod_cast big : (0:ℝ) < k) lower
    have ratio := smooth (k-k/D) k (Nat.sub_pos_of_lt divlt) (Nat.sub_le k _) δ dp ds
    rw [Nat.sub_sub_self divlt.le] at ratio
    exact (mul_lt_mul_of_pos_right (gap k big) pos).trans_le (ratio.trans
      (by exact_mod_cast OMA.R_Erdos87_erdos_87_parts_i_R1.graphRamsey_mono clique :
        (diagonalRamsey (k-k/D) : ℝ) ≤ (diagonalGraphRamsey G : ℝ)))
  · exact hk V G hc clique (by by_contra! h; exact clique (singles G hc (by omega))) size

end OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R2
