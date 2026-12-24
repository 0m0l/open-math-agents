import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H1_R1

/-!
Choose a maximum-degree vertex in the remainder of the maximum-degree-sum
edge. The degree budget on its two neighborhoods gives a lower bound on
the degree of this vertex. Split by its color and keep all rational cuts
constant on the cells determined by color and the three neighborhoods.
-/

open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1

private lemma sum_le_card_mul {V : Type} (S : Finset V) (d : V → ℕ) (m : ℕ)
    (h : ∀ x ∈ S, d x ≤ m) : (∑ x ∈ S, d x) ≤ S.card * m := by
  calc
    (∑ x ∈ S, d x) ≤ ∑ _x ∈ S, m := Finset.sum_le_sum h
    _ = _ := by simp

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v z : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let A := fun i => {x | c x = i}
    let C := fun i => (A i).ncard
    let M := ∑ x, d x ^ 2
    let R := Set.univ \ (N u ∪ N v)
    let p := fun x => (c x, decide (G.Adj u x), decide (G.Adj v x), decide (G.Adj z x))
    G.CliqueFree 3 → 12 ≤ n → n ^ 2 < 8 * e → 25 * e < 4 * n ^ 2 →
    C 2 ≤ C 1 → C 1 ≤ C 0 → 9 * n < 40 * C 2 → 3 * n < 10 * C 1 →
    80 * C 0 < 31 * n → 3 * E (A 0 ∪ A 1) ≤ e →
    G.Adj u v → c u = 0 → c v = 1 → c z = 0 → z ∈ R →
    d u + d v + R.ncard = n → d z < R.ncard → (∀ x ∈ R, d x ≤ d z) →
    2 * e ≤ 2 * d u * d v + R.ncard * d z →
    1000 * E R < 43 * n ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x, 23 * n < 200 * d x) → (∃ x, 1000 * d x < 313 * n) →
    n * e ≤ 2 * M → 10 * n * e < 6 * M + n ^ 3 →
    3 * n * M + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ x, d x ^ 3) →
    11240 * M + 931 * n ^ 3 < 14163 * n * e →
    (∀ x, 4 * E (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
    (∀ x y, ¬ G.Adj x y → 2 * (d x + (N y \ N x).ncard) < n) →
    (∀ x y, G.Adj x y → n ≤ 2 * (d x + d y) ∧ 500 * (d x + d y) < 361 * n) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    (16 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ i j, i ≠ j → n ^ 2 * C j < 25 * E (A i ∪ A j) * (n - 2 * C i)) →
    (∀ x y, G.Adj x y → n ^ 2 * d y < 25 * E (N x ∪ N y) * (n - 2 * d x)) →
    (∀ w : Fin 3 × Bool × Bool × Bool → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
      (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v z : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let A := fun i => {x | c x = i}
    let C := fun i => (A i).ncard
    let M := ∑ x, d x ^ 2
    let R := Set.univ \ (N u ∪ N v)
    let p := fun x => (c x, decide (G.Adj u x), decide (G.Adj v x), decide (G.Adj z x))
    G.CliqueFree 3 → 12 ≤ n → n ^ 2 < 8 * e → 25 * e < 4 * n ^ 2 →
    C 2 ≤ C 1 → C 1 ≤ C 0 → 9 * n < 40 * C 2 → 3 * n < 10 * C 1 →
    80 * C 0 < 31 * n → 3 * E (A 0 ∪ A 1) ≤ e →
    G.Adj u v → c u = 0 → c v = 1 → c z = 1 → z ∈ R →
    d u + d v + R.ncard = n → d z < R.ncard → (∀ x ∈ R, d x ≤ d z) →
    2 * e ≤ 2 * d u * d v + R.ncard * d z →
    1000 * E R < 43 * n ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x, 23 * n < 200 * d x) → (∃ x, 1000 * d x < 313 * n) →
    n * e ≤ 2 * M → 10 * n * e < 6 * M + n ^ 3 →
    3 * n * M + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ x, d x ^ 3) →
    11240 * M + 931 * n ^ 3 < 14163 * n * e →
    (∀ x, 4 * E (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
    (∀ x y, ¬ G.Adj x y → 2 * (d x + (N y \ N x).ncard) < n) →
    (∀ x y, G.Adj x y → n ≤ 2 * (d x + d y) ∧ 500 * (d x + d y) < 361 * n) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    (16 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ i j, i ≠ j → n ^ 2 * C j < 25 * E (A i ∪ A j) * (n - 2 * C i)) →
    (∀ x y, G.Adj x y → n ^ 2 * d y < 25 * E (N x ∪ N y) * (n - 2 * d x)) →
    (∀ w : Fin 3 × Bool × Bool × Bool → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
      (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) → False

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v z : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let A := fun i => {x | c x = i}
    let C := fun i => (A i).ncard
    let M := ∑ x, d x ^ 2
    let R := Set.univ \ (N u ∪ N v)
    let p := fun x => (c x, decide (G.Adj u x), decide (G.Adj v x), decide (G.Adj z x))
    G.CliqueFree 3 → 12 ≤ n → n ^ 2 < 8 * e → 25 * e < 4 * n ^ 2 →
    C 2 ≤ C 1 → C 1 ≤ C 0 → 9 * n < 40 * C 2 → 3 * n < 10 * C 1 →
    80 * C 0 < 31 * n → 3 * E (A 0 ∪ A 1) ≤ e →
    G.Adj u v → c u = 0 → c v = 1 → c z = 2 → z ∈ R →
    d u + d v + R.ncard = n → d z < R.ncard → (∀ x ∈ R, d x ≤ d z) →
    2 * e ≤ 2 * d u * d v + R.ncard * d z →
    1000 * E R < 43 * n ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x, 23 * n < 200 * d x) → (∃ x, 1000 * d x < 313 * n) →
    n * e ≤ 2 * M → 10 * n * e < 6 * M + n ^ 3 →
    3 * n * M + 8 * e ^ 2 < 2 * n ^ 2 * e + 6 * (∑ x, d x ^ 3) →
    11240 * M + 931 * n ^ 3 < 14163 * n * e →
    (∀ x, 4 * E (Set.univ \ N x) < (n - 1 - d x) * (n - 2 * d x)) →
    (∀ x y, ¬ G.Adj x y → 2 * (d x + (N y \ N x).ncard) < n) →
    (∀ x y, G.Adj x y → n ≤ 2 * (d x + d y) ∧ 500 * (d x + d y) < 361 * n) →
    (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
    (16 ≤ n → ∃ a b c d, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∀ i j, i ≠ j → n ^ 2 * C j < 25 * E (A i ∪ A j) * (n - 2 * C i)) →
    (∀ x y, G.Adj x y → n ^ 2 * d y < 25 * E (N x ∪ N y) * (n - 2 * d x)) →
    (∀ w : Fin 3 × Bool × Bool × Bool → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
      (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0) → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h0 h1 h2 V hV hEq G hAdj c u v
  dsimp only
  intro hTF hn heLow heHigh h21 h10 _ hc1 hInd hC5 hunion hdMin hlow
    hedge hM hM2 hM3 hM4 hcomp huv hcu hcv hmax hER _ hcycle hcolor hneigh hRdeg he01 hc0 hfrac
  classical
  let n := Fintype.card V
  let d := fun x => (G.neighborSet x).ncard
  let U := (Finset.univ : Finset V).filter (G.Adj u)
  let W := (Finset.univ : Finset V).filter (G.Adj v)
  let T := (Finset.univ : Finset V) \ (U ∪ W)
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  have hU (x : V) : x ∈ U ↔ G.Adj u x := by simp [U]
  have hW (x : V) : x ∈ W ↔ G.Adj v x := by simp [W]
  have hT (x : V) : x ∈ T ↔ ¬ G.Adj u x ∧ ¬ G.Adj v x := by
    simp [T, hU, hW]
  have hTR (x : V) : x ∈ T ↔ x ∈ R := by
    simp [hT, R, SimpleGraph.mem_neighborSet]
  have hTc : (T : Set V) = R := Set.ext hTR
  have hcT : T.card = R.ncard := by rw [← hTc, Set.ncard_coe_finset]
  have hcU : U.card = d u := (ncard_neighborSet_eq_card_filter G u).symm
  have hcW : W.card = d v := (ncard_neighborSet_eq_card_filter G v).symm
  have hUW : Disjoint U W := Finset.disjoint_left.mpr fun x hx hy =>
    not_adj_of_cliqueFree_three hTF huv ((hW x).mp hy) ((hU x).mp hx)
  have hcount : d u + d v + R.ncard = n := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (U ∪ W))
    change T.card + (U ∪ W).card = n at h
    rw [Finset.card_union_of_disjoint hUW, hcT, hcU, hcW] at h
    omega
  have hpos : 0 < T.card := by
    have h := (hedge u v huv).2
    change 500 * (d u + d v) < 361 * n at h
    change 12 ≤ n at hn
    omega
  obtain ⟨z, hz, hzMax⟩ := Finset.exists_max_image T d (Finset.card_pos.mp hpos)
  have hzR : z ∈ R := (hTR z).mp hz
  have hzCap : d z < R.ncard := by
    have hz' := (hT z).mp hz
    have h := hRdeg z hz'.1 hz'.2
    change d z + d u + d v < n at h
    omega
  have hzMaxR (x : V) (hx : x ∈ R) : d x ≤ d z := hzMax x ((hTR x).mpr hx)
  have hSumU := sum_le_card_mul U d (d v) (fun x hx => by
    have h := hmax u x ((hU x).mp hx)
    change d u + d x ≤ d u + d v at h
    omega)
  have hSumW := sum_le_card_mul W d (d u) (fun x hx => by
    have h := hmax v x ((hW x).mp hx)
    change d v + d x ≤ d u + d v at h
    omega)
  have hSumT := sum_le_card_mul T d (d z) hzMax
  have hcover : (U ∪ W) ∪ T = Finset.univ := by
    ext x
    simp [T]
  have hdis : Disjoint (U ∪ W) T := Finset.disjoint_sdiff
  have hsum : 2 * G.edgeSet.ncard =
      (∑ x ∈ U, d x) + (∑ x ∈ W, d x) + ∑ x ∈ T, d x := by
    calc
      _ = ∑ x : V, d x := two_mul_edgeSet_ncard G
      _ = _ := by rw [← hcover, Finset.sum_union hdis, Finset.sum_union hUW]
  have hBudget : 2 * G.edgeSet.ncard ≤ 2 * d u * d v + R.ncard * d z := by
    rw [hcU] at hSumU
    rw [hcW, Nat.mul_comm (d v) (d u)] at hSumW
    rw [hcT] at hSumT
    calc
      _ ≤ d u * d v + d u * d v + R.ncard * d z :=
        hsum.le.trans (Nat.add_le_add (Nat.add_le_add hSumU hSumW) hSumT)
      _ = _ := by ring
  let C := fun i : Fin 3 => ({x | c x = i} : Set V).ncard
  have hC (i : Fin 3) : C i = ((Finset.univ : Finset V).filter (fun x => c x = i)).card := by
    have hs : ({x | c x = i} : Set V) =
        (((Finset.univ : Finset V).filter (fun x => c x = i)) : Set V) := by
      ext x
      simp
    exact (congrArg Set.ncard hs).trans (Set.ncard_coe_finset _)
  have hcolors : C 0 + C 1 + C 2 = n := by
    have h := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Fin 3)))
      (g := fun x => c x) (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ))
    simpa [← hC, Fin.sum_univ_three, n] using h
  have hc2 : 9 * n < 40 * C 2 := by
    change C 1 ≤ C 0 at h10
    change 80 * C 0 < 31 * n at hc0
    omega
  let p := fun x : V => (c x, decide (G.Adj u x), decide (G.Adj v x), decide (G.Adj z x))
  have hcut (w : Fin 3 × Bool × Bool × Bool → ℚ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
      (hm : ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x)) :
      (n : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x) * w (p y) else 0 :=
    hfrac (fun x => w (p x)) (fun x => hw (p x)) hm
  have hzColor : c z = 0 ∨ c z = 1 ∨ c z = 2 := by
    generalize c z = i
    fin_cases i <;> simp
  rcases hzColor with hzColor | hzColor | hzColor
  · exact h0 V G c u v z hTF hn heLow heHigh h21 h10 hc2 hc1 hc0 he01
      huv hcu hcv hzColor hzR hcount hzCap hzMaxR hBudget hER hInd hC5 hdMin hlow hM hM2 hM3 hM4 hcomp hunion hedge hmax hcycle
      hcolor hneigh hcut
  · exact h1 V G c u v z hTF hn heLow heHigh h21 h10 hc2 hc1 hc0 he01
      huv hcu hcv hzColor hzR hcount hzCap hzMaxR hBudget hER hInd hC5 hdMin hlow hM hM2 hM3 hM4 hcomp hunion hedge hmax hcycle
      hcolor hneigh hcut
  · exact h2 V G c u v z hTF hn heLow heHigh h21 h10 hc2 hc1 hc0 he01
      huv hcu hcv hzColor hzR hcount hzCap hzMaxR hBudget hER hInd hC5 hdMin hlow hM hM2 hM3 hM4 hcomp hunion hedge hmax hcycle
      hcolor hneigh hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
