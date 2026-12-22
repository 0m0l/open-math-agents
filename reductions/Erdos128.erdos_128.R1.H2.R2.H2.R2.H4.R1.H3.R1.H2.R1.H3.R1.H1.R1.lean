import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H3_R1

/-!
The three cases order the independent parts of the partition from the
maximum degree-sum edge. A cut with weight one on one part and constant
weight on a second gives a product bound from the nonedge union condition.
-/

open scoped BigOperators
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1

private lemma cross_cap {V : Type} [Fintype V] (G : SimpleGraph V)
    (z x : V) (S : Set V) (hS : Disjoint S (G.neighborSet z))
    (hpair : ∀ x y, ¬ G.Adj x y →
      2 * (G.neighborSet x ∪ G.neighborSet y).ncard < Fintype.card V)
    (hx : ¬ G.Adj x z) :
    2 * (G.neighborSet x ∩ S).ncard + 2 * (G.neighborSet z).ncard < Fintype.card V := by
  have hc := hpair x z hx
  rw [← Set.ncard_sdiff_add_ncard (G.neighborSet x) (G.neighborSet z)
    (Set.toFinite _) (Set.toFinite _)] at hc
  have hm : (G.neighborSet x ∩ S).ncard ≤ (G.neighborSet x \ G.neighborSet z).ncard :=
    Set.ncard_le_ncard (fun y hy => ⟨hy.1, fun hz => Set.disjoint_left.mp hS hy.2 hz⟩)
  omega

private lemma gap_product {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Set V) (hS : G.IsIndepSet S) (hT : G.IsIndepSet T) (hST : Disjoint S T)
    (hcover : Fintype.card V ≤ 2 * (S.ncard + T.ncard))
    (hs : 2 * S.ncard < Fintype.card V)
    (m : ℕ) (hm : 2 * m < Fintype.card V)
    (hcap : ∀ x ∈ T, 2 * (G.neighborSet x ∩ S).ncard + 2 * m ≤ Fintype.card V)
    (hcut : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      (Fintype.card V : ℚ) / 2 ≤ ∑ x, w x →
      (Fintype.card V : ℚ)^2 < 25 * (∑ x, ∑ y, if G.Adj x y then w x * w y else 0)) :
    2 * (Fintype.card V : ℚ)^2 <
      25 * ((Fintype.card V : ℚ) - 2 * S.ncard) * ((Fintype.card V : ℚ) - 2 * m) := by
  classical
  let A := S.toFinset
  let B := T.toFinset
  have hA : (#A : ℚ) = S.ncard := by simp [A, Set.ncard_eq_toFinset_card']
  have hB : (#B : ℚ) = T.ncard := by simp [B, Set.ncard_eq_toFinset_card']
  have hdis : Disjoint A B := by simpa [A, B] using hST
  let n : ℚ := Fintype.card V
  have hsQ : 2 * (S.ncard : ℚ) < n := by dsimp only [n]; exact_mod_cast hs
  have hmQ : 2 * (m : ℚ) < n := by dsimp only [n]; exact_mod_cast hm
  have hcovQ : n ≤ 2 * ((S.ncard : ℚ) + T.ncard) := by dsimp only [n]; exact_mod_cast hcover
  have hbQ : 0 < (#B : ℚ) := by linarith
  let t : ℚ := (n - 2 * (#A : ℚ)) / (2 * (#B : ℚ))
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have ht_eq : 2 * (#B : ℚ) * t = n - 2 * (#A : ℚ) := by
    dsimp only [t]
    field_simp [ne_of_gt hbQ]
  let w : V → ℚ := fun x => if x ∈ A then 1 else if x ∈ B then t else 0
  have hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := by
    intro x
    dsimp only [w]
    split_ifs <;> constructor <;> linarith
  have hwa (x : V) (hx : x ∈ A) : w x = 1 := by simp [w, hx]
  have hwb (x : V) (hx : x ∈ B) : w x = t := by
    simp [w, hx, Finset.disjoint_left.mp hdis.symm hx]
  have hw_out (x : V) (hx : x ∉ A ∪ B) : w x = 0 := by
    simp only [Finset.mem_union, not_or] at hx
    simp [w, hx.1, hx.2]
  have hmass : n / 2 ≤ ∑ x, w x := by
    rw [← Finset.sum_subset (Finset.subset_univ (A ∪ B)) (fun x _ hx => hw_out x hx),
      Finset.sum_union hdis]
    rw [Finset.sum_congr rfl hwa, Finset.sum_congr rfl hwb]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  let f : V → V → ℚ := fun x y => if G.Adj x y then w x * w y else 0
  have hf_sym (x y : V) : f x y = f y x := by simp [f, G.adj_comm, mul_comm]
  have hf_out_l (x y : V) (hx : x ∉ A ∪ B) : f x y = 0 := by simp [f, hw_out x hx]
  have hf_out_r (x y : V) (hy : y ∉ A ∪ B) : f x y = 0 := by
    rw [hf_sym]
    exact hf_out_l y x hy
  have hfA : ∑ x ∈ A, ∑ y ∈ A, f x y = 0 := by
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    have hna : ¬ G.Adj x y := by
      by_cases hxy : x = y
      · simp [hxy]
      · exact hS (by simpa [A] using hx) (by simpa [A] using hy) hxy
    simp [f, hna]
  have hfB : ∑ x ∈ B, ∑ y ∈ B, f x y = 0 := by
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    have hna : ¬ G.Adj x y := by
      by_cases hxy : x = y
      · simp [hxy]
      · exact hT (by simpa [B] using hx) (by simpa [B] using hy) hxy
    simp [f, hna]
  have hfAB : (∑ x ∈ A, ∑ y ∈ B, f x y) = ∑ y ∈ B, ∑ x ∈ A, f y x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => hf_sym x y
  have hcost : (∑ x, ∑ y, f x y) = 2 * (∑ x ∈ B, ∑ y ∈ A, f x y) := by
    have hrestrict : (∑ x, ∑ y, f x y) = ∑ x ∈ A ∪ B, ∑ y ∈ A ∪ B, f x y := by
      rw [← Finset.sum_subset (Finset.subset_univ (A ∪ B))]
      · exact Finset.sum_congr rfl fun x _ =>
          (Finset.sum_subset (Finset.subset_univ (A ∪ B)) (fun y _ hy => hf_out_r x y hy)).symm
      · exact fun x _ hx => Finset.sum_eq_zero fun y _ => hf_out_l x y hx
    rw [hrestrict, Finset.sum_union hdis]
    simp_rw [Finset.sum_union hdis, Finset.sum_add_distrib]
    rw [hfA, hfB, hfAB]
    ring
  have hrow (x : V) (hx : x ∈ B) : (∑ y ∈ A, f x y) ≤ t * ((n - 2*m) / 2) := by
    have hexact : (∑ y ∈ A, f x y) = t * (G.neighborSet x ∩ S).ncard := by
      have hfilter : A.filter (G.Adj x) = (G.neighborSet x ∩ S).toFinset := by
        ext y
        simp [A, SimpleGraph.mem_neighborSet, and_comm]
      calc
        (∑ y ∈ A, f x y) = ∑ y ∈ A, if G.Adj x y then t else 0 := by
          exact Finset.sum_congr rfl fun y hy => by simp [f, hwb x hx, hwa y hy]
        _ = ∑ _y ∈ A.filter (G.Adj x), t := by rw [Finset.sum_filter]
        _ = _ := by rw [hfilter]; simp [Set.ncard_eq_toFinset_card', mul_comm]
    have hdeg := hcap x (by simpa [B] using hx)
    have hdegQ : 2 * ((G.neighborSet x ∩ S).ncard : ℚ) + 2 * m ≤ n := by
      dsimp only [n]
      exact_mod_cast hdeg
    rw [hexact]
    exact mul_le_mul_of_nonneg_left (by linarith) ht0
  have htotal : (∑ x ∈ B, ∑ y ∈ A, f x y) ≤ (#B : ℚ) * (t * ((n - 2*m) / 2)) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using (Finset.sum_le_sum hrow)
  have hl := hcut w hw hmass
  change n^2 < 25 * (∑ x, ∑ y, f x y) at hl
  rw [hcost] at hl
  calc
    2 * n^2 < 100 * (∑ x ∈ B, ∑ y ∈ A, f x y) := by linarith
    _ ≤ 100 * ((#B : ℚ) * (t * ((n - 2*m) / 2))) := by gcongr
    _ = _ := by
      rw [← hA]
      calc
        _ = 25 * (2 * (#B : ℚ) * t) * (n - 2*m) := by ring
        _ = _ := by rw [ht_eq]

private lemma large_part {n a b c : ℕ} (hn : 0 < n) (hsum : a+b+c = n)
    (hp : 2 * (n : ℚ)^2 < 25 * ((n : ℚ)-2*b) * ((n : ℚ)-2*c)) :
    707*n < 2500*a := by
  by_contra! h
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hsQ : (a : ℚ)+b+c = n := by exact_mod_cast hsum
  have hQ : 2500*(a : ℚ) ≤ 707*n := by exact_mod_cast h
  have hm := mul_nonneg (show 0 ≤ 707*(n : ℚ)-2500*a by linarith)
    (show 0 ≤ 707*(n : ℚ)+2500*a by positivity)
  nlinarith [sq_nonneg ((b : ℚ)-c), sq_nonneg (n : ℚ)]

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let C := fun i => ({x | c x = i} : Set V).ncard
    let R := Set.univ \ (N u ∪ N v)
    let a := d u
    let b := d v
    let r := R.ncard
    let q := fun m : ℕ => (n : ℚ)-2*m
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 25*e < 4*n^2 →
    C 2 ≤ C 1 → C 1 ≤ C 0 → n < 5*C 2 → 3*n < 10*C 1 →
    (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    (∀ x, 23*n < 200*d x) → (∃ x, 1000*d x < 313*n) →
    G.Adj u v → c u = 1 → c v = 2 → 500*(d u+d v) < 361*n →
    (∀ x y, G.Adj x y → n ≤ 2*(d x+d y) ∧ d x+d y ≤ d u+d v) →
    n*e ≤ 2*(∑ x, d x^2) → 10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ a b z, ¬ G.Adj a b ∧ ¬ G.Adj a z ∧ ¬ G.Adj b z ∧
      n ≤ 2*(N a ∪ N b ∪ N z).ncard) →
    (16 ≤ n → ∃ a b z t, a ≠ z ∧ b ≠ t ∧ G.Adj a b ∧ G.Adj b z ∧ G.Adj z t ∧ G.Adj t a) →
    (∀ x ∈ R, d x < r) → G.IsIndepSet R →
    (∀ x ∈ R, 2*(N x ∩ N u).ncard+2*b < n ∧ 2*(N x ∩ N v).ncard+2*a < n) →
    (∀ x ∈ N u, 2*(N x ∩ R).ncard+2*b < n) → (∀ x ∈ N v, 2*(N x ∩ R).ncard+2*a < n) →
    a+b+r = n → (707*n < 2500*a ∧ 707*n < 2500*b ∧ 707*n < 2500*r) →
    (2*(n : ℚ)^2 < 25*q a*q b ∧ 2*(n : ℚ)^2 < 25*q a*q r ∧ 2*(n : ℚ)^2 < 25*q b*q r) →
    (a ≤ r ∧ b ≤ r) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (n : ℚ)/2 ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let C := fun i => ({x | c x = i} : Set V).ncard
    let R := Set.univ \ (N u ∪ N v)
    let a := d u
    let b := d v
    let r := R.ncard
    let q := fun m : ℕ => (n : ℚ)-2*m
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 25*e < 4*n^2 →
    C 2 ≤ C 1 → C 1 ≤ C 0 → n < 5*C 2 → 3*n < 10*C 1 →
    (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    (∀ x, 23*n < 200*d x) → (∃ x, 1000*d x < 313*n) →
    G.Adj u v → c u = 1 → c v = 2 → 500*(d u+d v) < 361*n →
    (∀ x y, G.Adj x y → n ≤ 2*(d x+d y) ∧ d x+d y ≤ d u+d v) →
    n*e ≤ 2*(∑ x, d x^2) → 10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ a b z, ¬ G.Adj a b ∧ ¬ G.Adj a z ∧ ¬ G.Adj b z ∧
      n ≤ 2*(N a ∪ N b ∪ N z).ncard) →
    (16 ≤ n → ∃ a b z t, a ≠ z ∧ b ≠ t ∧ G.Adj a b ∧ G.Adj b z ∧ G.Adj z t ∧ G.Adj t a) →
    (∀ x ∈ R, d x < r) → G.IsIndepSet R →
    (∀ x ∈ R, 2*(N x ∩ N u).ncard+2*b < n ∧ 2*(N x ∩ N v).ncard+2*a < n) →
    (∀ x ∈ N u, 2*(N x ∩ R).ncard+2*b < n) → (∀ x ∈ N v, 2*(N x ∩ R).ncard+2*a < n) →
    a+b+r = n → (707*n < 2500*a ∧ 707*n < 2500*b ∧ 707*n < 2500*r) →
    (2*(n : ℚ)^2 < 25*q a*q b ∧ 2*(n : ℚ)^2 < 25*q a*q r ∧ 2*(n : ℚ)^2 < 25*q b*q r) →
    (b ≤ a ∧ r < a) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (n : ℚ)/2 ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) → False

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S : Set V => (G.induce S).edgeSet.ncard
    let C := fun i => ({x | c x = i} : Set V).ncard
    let R := Set.univ \ (N u ∪ N v)
    let a := d u
    let b := d v
    let r := R.ncard
    let q := fun m : ℕ => (n : ℚ)-2*m
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 25*e < 4*n^2 →
    C 2 ≤ C 1 → C 1 ≤ C 0 → n < 5*C 2 → 3*n < 10*C 1 →
    (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    (∀ x, 23*n < 200*d x) → (∃ x, 1000*d x < 313*n) →
    G.Adj u v → c u = 1 → c v = 2 → 500*(d u+d v) < 361*n →
    (∀ x y, G.Adj x y → n ≤ 2*(d x+d y) ∧ d x+d y ≤ d u+d v) →
    n*e ≤ 2*(∑ x, d x^2) → 10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ a b z, ¬ G.Adj a b ∧ ¬ G.Adj a z ∧ ¬ G.Adj b z ∧
      n ≤ 2*(N a ∪ N b ∪ N z).ncard) →
    (16 ≤ n → ∃ a b z t, a ≠ z ∧ b ≠ t ∧ G.Adj a b ∧ G.Adj b z ∧ G.Adj z t ∧ G.Adj t a) →
    (∀ x ∈ R, d x < r) → G.IsIndepSet R →
    (∀ x ∈ R, 2*(N x ∩ N u).ncard+2*b < n ∧ 2*(N x ∩ N v).ncard+2*a < n) →
    (∀ x ∈ N u, 2*(N x ∩ R).ncard+2*b < n) → (∀ x ∈ N v, 2*(N x ∩ R).ncard+2*a < n) →
    a+b+r = n → (707*n < 2500*a ∧ 707*n < 2500*b ∧ 707*n < 2500*r) →
    (2*(n : ℚ)^2 < 25*q a*q b ∧ 2*(n : ℚ)^2 < 25*q a*q r ∧ 2*(n : ℚ)^2 < 25*q b*q r) →
    (a < b ∧ r < b) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (n : ℚ)/2 ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 V _ _ G _ c u v
  dsimp only
  intro htf hn hLo hHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin
    huv hu hv hsum hmax hD hquad hcub hmom hcomp _ htriple hC4 hlocal hR _
  classical
  by_contra hno
  let n := Fintype.card V
  let A := G.neighborSet u
  let B := G.neighborSet v
  let R := Set.univ \ (A ∪ B)
  let a := A.ncard
  let b := B.ncard
  let r := R.ncard
  let q := fun m : ℕ => (n : ℚ) - 2*m
  have hiA := G.isIndepSet_neighborSet_of_triangleFree htf u
  have hiB := G.isIndepSet_neighborSet_of_triangleFree htf v
  have hdAB : Disjoint A B := by
    refine Set.disjoint_left.mpr fun x hxA hxB => ?_
    exact htf {u, v, x} (SimpleGraph.is3Clique_triple_iff.mpr ⟨huv, hxA, hxB⟩)
  have hdRA : Disjoint R A :=
    Set.disjoint_left.mpr fun _ hx hy => hx.2 (Or.inl hy)
  have hdRB : Disjoint R B :=
    Set.disjoint_left.mpr fun _ hx hy => hx.2 (Or.inr hy)
  have hpartition : a+b+r = n := by
    have hc := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ (A ∪ B))
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Set.ncard_union_eq hdAB] at hc
    change r + (a+b) = n at hc
    omega
  have ha : 5*a < 2*n := hα A hiA
  have hb : 5*b < 2*n := hα B hiB
  have hr : 5*r < 2*n := hα R hR
  have hcut (w : V → ℚ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
      (hmass : (n : ℚ)/2 ≤ ∑ x, w x) :
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0) := by
    by_contra! hcost
    have hfloor : 2*((n/2 : ℕ) : ℚ) ≤ (n : ℚ) := by
      exact_mod_cast (show 2*(n/2) ≤ n by omega)
    exact hno (OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.fractional_sparse_half G w hw
      (by linarith) hcost)
  have haCap (x : V) (hx : x ∈ R) : 2*(G.neighborSet x ∩ A).ncard + 2*b < n :=
    cross_cap G v x A hdAB hpair (fun h => hx.2 (Or.inr h.symm))
  have hbCap (x : V) (hx : x ∈ R) : 2*(G.neighborSet x ∩ B).ncard + 2*a < n :=
    cross_cap G u x B hdAB.symm hpair (fun h => hx.2 (Or.inl h.symm))
  have hRaCap (x : V) (hx : x ∈ A) : 2*(G.neighborSet x ∩ R).ncard + 2*b < n :=
    cross_cap G v x R hdRB hpair (fun h => Set.disjoint_left.mp hdAB hx h.symm)
  have hRbCap (x : V) (hx : x ∈ B) : 2*(G.neighborSet x ∩ R).ncard + 2*a < n :=
    cross_cap G u x R hdRA hpair (fun h => Set.disjoint_left.mp hdAB h.symm hx)
  have hab : 2*(n : ℚ)^2 < 25*q a*q b :=
    gap_product G A R hiA hR hdRA.symm (by change n ≤ 2*(a+r); omega)
      (by change 2*a < n; omega) b (by omega)
      (fun x hx => le_of_lt (haCap x hx)) hcut
  have har : 2*(n : ℚ)^2 < 25*q a*q r := by
    have h := gap_product G R B hR hiB hdRB (by change n ≤ 2*(r+b); omega)
      (by change 2*r < n; omega) a (by omega)
      (fun x hx => le_of_lt (hRbCap x hx)) hcut
    change 2*(n : ℚ)^2 < 25*q r*q a at h
    linarith only [h, show 25*q r*q a = 25*q a*q r by ring]
  have hbr : 2*(n : ℚ)^2 < 25*q b*q r := by
    have h := gap_product G R A hR hiA hdRA (by change n ≤ 2*(r+a); omega)
      (by change 2*r < n; omega) b (by omega)
      (fun x hx => le_of_lt (hRaCap x hx)) hcut
    change 2*(n : ℚ)^2 < 25*q r*q b at h
    linarith only [h, show 25*q r*q b = 25*q b*q r by ring]
  have haLo : 707*n < 2500*a := large_part (by omega) hpartition hbr
  have hbLo : 707*n < 2500*b := large_part (by omega) (by omega) har
  have hrLo : 707*n < 2500*r := large_part (by omega) (by omega) hab
  have hRdeg (x : V) (hx : x ∈ R) : (G.neighborSet x).ncard < r := by
    have hh := hlocal x hx
    change (G.neighborSet x).ncard + (G.neighborSet x ∩ R).ncard < r at hh
    omega
  have horder : (a ≤ r ∧ b ≤ r) ∨ (b ≤ a ∧ r < a) ∨ (a < b ∧ r < b) := by
    omega
  rcases horder with h | h | h
  · exact h1 V G c u v htf hn hLo hHi h21 h10 h2small h1mid hα hC5 hpair
      hdeg hmin huv hu hv hsum hmax hD hquad hcub hmom hcomp htriple hC4 hRdeg hR
      (fun x hx => ⟨haCap x hx, hbCap x hx⟩) hRaCap hRbCap
      hpartition ⟨haLo, hbLo, hrLo⟩ ⟨hab, har, hbr⟩ h hcut
  · exact h2 V G c u v htf hn hLo hHi h21 h10 h2small h1mid hα hC5 hpair
      hdeg hmin huv hu hv hsum hmax hD hquad hcub hmom hcomp htriple hC4 hRdeg hR
      (fun x hx => ⟨haCap x hx, hbCap x hx⟩) hRaCap hRbCap
      hpartition ⟨haLo, hbLo, hrLo⟩ ⟨hab, har, hbr⟩ h hcut
  · exact h3 V G c u v htf hn hLo hHi h21 h10 h2small h1mid hα hC5 hpair
      hdeg hmin huv hu hv hsum hmax hD hquad hcub hmom hcomp htriple hC4 hRdeg hR
      (fun x hx => ⟨haCap x hx, hbCap x hx⟩) hRaCap hRbCap
      hpartition ⟨haLo, hbLo, hrLo⟩ ⟨hab, har, hbr⟩ h hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1
