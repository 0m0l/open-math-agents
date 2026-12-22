import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1

/-!
For a maximum-degree-sum edge, split each color class by the two root neighborhoods.
If every half is dense, each rational weight vector on these blocks with at least
`⌊n/2⌋` total mass has normalized edge cost greater than `1/50`.
Split according to whether the edge meets the smallest color class.
-/

open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1

/-- The edge meets the smallest color class. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let a := fun i => ({x | c x = i} : Set V).ncard
    let p := fun x => (c x, decide (G.Adj u x), decide (G.Adj v x))
    G.CliqueFree 3 → 12 ≤ n → n ^ 2 < 8 * e → 500 * e < 79 * n ^ 2 →
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ x y, G.Adj x y → c x ≠ c y) →
    a 2 ≤ a 1 → a 1 ≤ a 0 → 5 * a 0 < 2 * n → n < 5 * a 2 →
    (c u = 2 ∨ c v = 2) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n ^ 3 →
    3 * n * (∑ x, d x ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ x, d x ^ 3) →
    (∀ x, 4 * E (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
    (∃ x, 4 * d x < n) →
    (∀ x y, G.Adj x y → 500 * (d x + d y) < 361 * n) →
    G.Adj u v → d u ≤ d v → n < 2 * (d u + d v) → 26 * n < 125 * d u →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    1000 * E (Set.univ \ (N u ∪ N v)) < 43 * n ^ 2 →
    (∃ x y, G.Adj x y ∧ 2 * (d x + d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧
      n ≤ 2 * (N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ w : Fin 3 × Bool × Bool → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
      (n : ℚ) ^ 2 < 25 * (∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0)) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ n ∧ 50 * E S ≤ n ^ 2

/-- Both endpoints belong to the two larger color classes. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let a := fun i => ({x | c x = i} : Set V).ncard
    let p := fun x => (c x, decide (G.Adj u x), decide (G.Adj v x))
    G.CliqueFree 3 → 12 ≤ n → n ^ 2 < 8 * e → 500 * e < 79 * n ^ 2 →
    11240 * (∑ x, d x ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (∀ x y, G.Adj x y → c x ≠ c y) →
    a 2 ≤ a 1 → a 1 ≤ a 0 → 5 * a 0 < 2 * n → n < 5 * a 2 →
    (¬ (c u = 2 ∨ c v = 2)) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
    10 * n * e < 6 * (∑ x, d x ^ 2) + n ^ 3 →
    3 * n * (∑ x, d x ^ 2) + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ x, d x ^ 3) →
    (∀ x, 4 * E (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
    (∃ x, 4 * d x < n) →
    (∀ x y, G.Adj x y → 500 * (d x + d y) < 361 * n) →
    G.Adj u v → d u ≤ d v → n < 2 * (d u + d v) → 26 * n < 125 * d u →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    1000 * E (Set.univ \ (N u ∪ N v)) < 43 * n ^ 2 →
    (∃ x y, G.Adj x y ∧ 2 * (d x + d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧
      n ≤ 2 * (N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ w : Fin 3 × Bool × Bool → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
      (n : ℚ) ^ 2 < 25 * (∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0)) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ n ∧ 50 * E S ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1.H3 := by
  classical
  intro h1 h2 V _ G n e d hTF hn helo hehi hm hind hcolors hcycle hpair
    hm2 hm3 hcompl hδ hsum hmax hlight htriple hC4
  rcases hcolors with ⟨A, B, C, hABC, hAB, hAC, hBC, hiA, hiB, hiC,
    hCB, hBA, hAmax, hCmin⟩
  rcases hmax with ⟨u, v, huv, horder, hheavy, hdu, hmax, hR⟩
  let c : V → Fin 3 := fun x => if x ∈ A then 0 else if x ∈ B then 1 else 2
  have hmem (x : V) : x ∈ A ∨ x ∈ B ∨ x ∈ C := by
    have hx : x ∈ A ∪ B ∪ C := by rw [hABC]; trivial
    simp only [Set.mem_union] at hx
    tauto
  have ha : {x | c x = 0} = A := by
    ext x
    by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;> simp [c, hx, hy]
  have hb : {x | c x = 1} = B := by
    ext x
    by_cases hx : x ∈ A <;> by_cases hy : x ∈ B
    · exact (Set.disjoint_left.mp hAB hx hy).elim
    all_goals simp [c, hx, hy]
  have hc : {x | c x = 2} = C := by
    ext x
    by_cases hx : x ∈ A
    · have hz (hz : x ∈ C) : False := Set.disjoint_left.mp hAC hx hz
      simp [c, hx, show x ∉ C from hz]
    · by_cases hy : x ∈ B
      · have hz (hz : x ∈ C) : False := Set.disjoint_left.mp hBC hy hz
        simp [c, hx, hy, show x ∉ C from hz]
      · have hz : x ∈ C := (hmem x).resolve_left hx |>.resolve_left hy
        simp [c, hx, hy, hz]
  have hproper (x y : V) (hxy : G.Adj x y) : c x ≠ c y := by
    intro h
    rcases hmem x with hx | hx | hx
    · rw [← ha] at hx
      exact hiA (ha ▸ hx) (ha ▸ (show y ∈ {t | c t = 0} from h.symm.trans hx)) hxy.ne hxy
    · rw [← hb] at hx
      exact hiB (hb ▸ hx) (hb ▸ (show y ∈ {t | c t = 1} from h.symm.trans hx)) hxy.ne hxy
    · rw [← hc] at hx
      exact hiC (hc ▸ hx) (hc ▸ (show y ∈ {t | c t = 2} from h.symm.trans hx)) hxy.ne hxy
  let p : V → Fin 3 × Bool × Bool :=
    fun x => (c x, decide (G.Adj u x), decide (G.Adj v x))
  by_contra hno
  have hcut (w : Fin 3 × Bool × Bool → ℚ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
      (hmass : ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x)) :
      (n : ℚ) ^ 2 < 25 * (∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) := by
    apply lt_of_not_ge
    intro hcost
    exact hno (fractional_sparse_half G (w ∘ p) (fun x => hw (p x)) hmass hcost)
  have hCB' : ({x | c x = 2} : Set V).ncard ≤ ({x | c x = 1} : Set V).ncard := by
    rw [hc, hb]
    exact hCB
  have hBA' : ({x | c x = 1} : Set V).ncard ≤ ({x | c x = 0} : Set V).ncard := by
    rw [hb, ha]
    exact hBA
  have hAmax' : 5 * ({x | c x = 0} : Set V).ncard < 2 * n := by
    rw [ha]
    exact hAmax
  have hCmin' : n < 5 * ({x | c x = 2} : Set V).ncard := by
    rw [hc]
    exact hCmin
  by_cases hsmall : c u = 2 ∨ c v = 2
  · exact hno (h1 V G c u v hTF hn helo hehi hm hind hproper
      hCB' hBA' hAmax' hCmin' hsmall
      hcycle hpair hm2 hm3 hcompl hδ hsum huv horder hheavy hdu hmax hR
      hlight htriple hC4 hcut)
  · exact hno (h2 V G c u v hTF hn helo hehi hm hind hproper
      hCB' hBA' hAmax' hCmin' hsmall
      hcycle hpair hm2 hm3 hcompl hδ hsum huv horder hheavy hdu hmax hR
      hlight htriple hC4 hcut)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1
