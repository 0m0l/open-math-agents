import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1

/-!
Split the remainder into independent sides. Refine the resulting four classes
by the original colors and membership in two neighborhoods and one independent set.
Weights constant on the resulting at most 96 cells round without increasing
the edge count. This includes the parent cuts with a common fractional weight
on one independent set. The first case has a residual coloring whose larger side can
reach a half with the smaller endpoint neighborhood. In the second case,
both sides fall short with that neighborhood in every residual coloring.
-/

open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let A := G.Adj
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let K := (G.induce R).Coloring (Fin 2)
    let m := fun q : K => max ({x : R | q x = 0} : Set R).ncard ({x : R | q x = 1} : Set R).ncard
    ∀ q : K,
    let p : V → ℕ := fun x => if hx : x ∈ R then (q ⟨x,hx⟩).val else if x ∈ N u then 2 else 3
    G.CliqueFree 3 → 36 ≤ n → (∀ i, n < 4 * ({x | c x = i} : Set V).ncard) →
    3 * n^2 < 25 * e → 8 * e ≤ n^2 →
    2 * (∑ x, d x^2) ≤ n * e →
    11240 * (∑ x, d x^2) + 931 * n^3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, A x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ A x y → 2 * (N x ∪ N y).ncard < n) →
    (∃ a b k, let S := N a ∪ N b ∪ N k
      a ≠ b ∧ a ≠ k ∧ b ≠ k ∧ ¬ A a b ∧ ¬ A a k ∧ ¬ A b k ∧
      n ≤ 2 * S.ncard ∧ n^2 < 50 * E S) →
    10 * n * e < 6 * (∑ x, d x^2) + n^3 →
    3 * n * (∑ x, d x^2) + 8 * e^2 < 2 * n^2 * e + 6 * (∑ x, d x^3) →
    (∀ x, 4 * E (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
    (∀ x, 10 * d x < 3 * n) → (∃ x, 4 * d x ≤ n) →
    A u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
    (∀ x y, A x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2 * R.ncard → n^2 < 50 * E R →
    25 * R.ncard < 13 * n → 200 * E R < 9 * n^2 → 2 * n^2 < 125 * E (N u ∪ N v) →
    (∃ a b k l, a ≠ k ∧ b ≠ l ∧ A a b ∧ A b k ∧ A k l ∧ A l a) →
    n / 2 ≤ d u + m q →
    (∀ a b (T : Set V) (w : V → ℚ), G.IsIndepSet T →
      (∀ x y, c x = c y → p x = p y → (A a x ↔ A a y) →
        (A b x ↔ A b y) → (x ∈ T ↔ y ∈ T) → w x = w y) →
      (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25 * (∑ x, ∑ y, if A x y then w x * w y else 0)) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : G.Coloring (Fin 3)) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let A := G.Adj
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let K := (G.induce R).Coloring (Fin 2)
    let m := fun q : K => max ({x : R | q x = 0} : Set R).ncard ({x : R | q x = 1} : Set R).ncard
    ∀ q : K,
    let p : V → ℕ := fun x => if hx : x ∈ R then (q ⟨x,hx⟩).val else if x ∈ N u then 2 else 3
    G.CliqueFree 3 → 36 ≤ n → (∀ i, n < 4 * ({x | c x = i} : Set V).ncard) →
    3 * n^2 < 25 * e → 8 * e ≤ n^2 →
    2 * (∑ x, d x^2) ≤ n * e →
    11240 * (∑ x, d x^2) + 931 * n^3 < 14163 * n * e →
    (∀ I : Set V, G.IsIndepSet I → 8 * I.ncard < 3 * n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, A x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ A x y → 2 * (N x ∪ N y).ncard < n) →
    (∃ a b k, let S := N a ∪ N b ∪ N k
      a ≠ b ∧ a ≠ k ∧ b ≠ k ∧ ¬ A a b ∧ ¬ A a k ∧ ¬ A b k ∧
      n ≤ 2 * S.ncard ∧ n^2 < 50 * E S) →
    10 * n * e < 6 * (∑ x, d x^2) + n^3 →
    3 * n * (∑ x, d x^2) + 8 * e^2 < 2 * n^2 * e + 6 * (∑ x, d x^3) →
    (∀ x, 4 * E (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
    (∀ x, 10 * d x < 3 * n) → (∃ x, 4 * d x ≤ n) →
    A u v → d u ≤ d v → 41 * n < 250 * d u → 4 * e ≤ n * (d u + d v) →
    (∀ x y, A x y → d x + d y ≤ d u + d v) →
    d u + d v + R.ncard = n → n ≤ 2 * R.ncard → n^2 < 50 * E R →
    25 * R.ncard < 13 * n → 200 * E R < 9 * n^2 → 2 * n^2 < 125 * E (N u ∪ N v) →
    (∃ a b k l, a ≠ k ∧ b ≠ l ∧ A a b ∧ A b k ∧ A k l ∧ A l a) →
    (∀ r : K, d u + m r < n / 2) →
    (∀ a b (T : Set V) (w : V → ℚ), G.IsIndepSet T →
      (∀ x y, c x = c y → p x = p y → (A a x ↔ A a y) →
        (A b x ↔ A b y) → (x ∈ T ↔ y ∈ T) → w x = w y) →
      (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25 * (∑ x, ∑ y, if A x y then w x * w y else 0)) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 V _ G c n e N d E hTF hn hcolor heLow heHigh hD hMom hInd hC5 hPair
    hTriple hQuad hCube hComp hDeg hMin _hSum hEdge hC4
  classical
  obtain ⟨u, v, huv, hduv, hu, he, hmax, hRcard, hRhalf, hRlo, hRsize, hRhi, hUV, hBip,
    _hCoarse⟩ := hEdge
  by_contra hNo
  have hf (w : V → ℚ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
      (hm : ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x) :
      (n : ℚ)^2 < 25 * (∑ x, ∑ y, if G.Adj x y then w x * w y else 0) := by
    by_contra! hcost
    exact hNo (fractional_sparse_half G w hw hm hcost)
  let R := Set.univ \ (N u ∪ N v)
  let K := (G.induce R).Coloring (Fin 2)
  let m := fun q : K =>
    max ({x : R | q x = 0} : Set R).ncard ({x : R | q x = 1} : Set R).ncard
  by_cases hsize : ∃ q : K, n / 2 ≤ d u + m q
  · obtain ⟨q, hsize⟩ := hsize
    exact h1 V G c u v q hTF hn hcolor heLow heHigh hD hMom hInd hC5 hPair
      hTriple hQuad hCube hComp hDeg hMin huv hduv hu he hmax hRcard hRhalf hRlo hRsize
      hRhi hUV hC4 hsize (fun _ _ _ w _ _ hw hm => hf w hw hm)
  · obtain ⟨q⟩ := hBip
    exact h2 V G c u v q hTF hn hcolor heLow heHigh hD hMom hInd hC5 hPair
      hTriple hQuad hCube hComp hDeg hMin huv hduv hu he hmax hRcard hRhalf hRlo hRsize
      hRhi hUV hC4 (fun r => Nat.lt_of_not_ge (fun hr => hsize ⟨r, hr⟩)) (fun _ _ _ w _ _ hw hm => hf w hw hm)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
