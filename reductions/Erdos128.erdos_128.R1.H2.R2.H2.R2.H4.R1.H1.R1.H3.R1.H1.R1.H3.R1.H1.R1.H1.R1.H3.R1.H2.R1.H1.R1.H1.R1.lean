import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1

/-!
Apply uniform fractional cuts to both extensions, their intersection, and their union.
Split according to whether at most half of the smaller extension outside the base
also belongs to the larger extension.
-/

open scoped Classical
open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1

private lemma uniform_cut {V K : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → K)
    (cut : ∀ w : K → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
      (Fintype.card V : ℚ)^2 <
        25 * ∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0)
    (A : Set V) (label : K → Prop) (hlabel : ∀ x, label (p x) ↔ x ∈ A)
    (hn : Fintype.card V / 2 ≤ A.ncard) (hpos : 0 < A.ncard) :
    Fintype.card V^2*A.ncard^2 <
      50*(Fintype.card V/2)^2*(G.induce A).edgeSet.ncard := by
  classical
  let m := Fintype.card V/2
  let a : ℚ := (m : ℚ) / A.ncard
  let w (i : K) : ℚ := if label i then a else 0
  have ha : 0 ≤ a ∧ a ≤ 1 := by
    unfold a
    exact ⟨by positivity, (div_le_one (by exact_mod_cast hpos)).mpr (by exact_mod_cast hn)⟩
  have hw (x : V) : w (p x) = if x ∈ A then a else 0 := by
    simp only [w, hlabel]
  have hmass : (m : ℚ) = ∑ x, w (p x) := by
    simp only [hw, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : #(univ.filter (· ∈ A)) = A.ncard := by
      rw [← Set.ncard_coe_finset]
      congr
      ext x
      simp
    rw [hc]
    dsimp [a]
    field_simp
  have hbounds (i : K) : 0 ≤ w i ∧ w i ≤ 1 := by
    unfold w
    split
    · exact ha
    · exact ⟨le_rfl, zero_le_one⟩
  have hcut := cut w hbounds hmass.le
  let S : Finset V := A.toFinset
  have hS : (S : Set V) = A := Set.coe_toFinset A
  have hwS (x : V) : w (p x) = if x ∈ S then a else 0 := by
    simpa only [S, Set.mem_toFinset] using hw x
  have hsum :
      (∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0) =
        a^2 * (2 * ((G.induce A).edgeSet.ncard : ℚ)) := by
    calc
      _ = ∑ x ∈ S, ∑ y ∈ S, if G.Adj x y then a^2 else 0 := by
        calc
          _ = ∑ x ∈ S, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0 := by
            symm
            apply Finset.sum_subset (Finset.subset_univ S)
            intro x _ hx
            simp [hwS, hx]
          _ = _ := by
            apply Finset.sum_congr rfl
            intro x hx
            calc
              _ = ∑ y ∈ S, if G.Adj x y then w (p x)*w (p y) else 0 := by
                symm
                apply Finset.sum_subset (Finset.subset_univ S)
                intro y _ hy
                simp [hwS, hy]
              _ = _ := by
                apply Finset.sum_congr rfl
                intro y hy
                simp [hwS, hx, hy, pow_two]
      _ = a^2 * (2 * ((G.induce A).edgeSet.ncard : ℚ)) := by
        have hcount := congrArg (fun z : ℕ => (z : ℚ))
          (OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.two_mul_induce_edgeSet_ncard G S)
        rw [hS] at hcount
        push_cast at hcount
        rw [hcount, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum] at hcut
  have hA : (0 : ℚ) < A.ncard := by exact_mod_cast hpos
  have hmul := mul_lt_mul_of_pos_right hcut (pow_pos hA 2)
  have hcancel : a^2 * (A.ncard : ℚ)^2 = (m : ℚ)^2 := by
    dsimp [a]
    rw [← mul_pow]
    congr 1
    exact div_mul_cancel₀ _ hA.ne'
  have target :
      (Fintype.card V : ℚ)^2 * (A.ncard : ℚ)^2 <
        50 * (m : ℚ)^2 * ((G.induce A).edgeSet.ncard : ℚ) := by
    calc
      _ < (25 * (a^2 * (2 * ((G.induce A).edgeSet.ncard : ℚ)))) *
          (A.ncard : ℚ)^2 := hmul
      _ = _ := by
        calc
          _ = 50 * (a^2 * (A.ncard : ℚ)^2) * ((G.induce A).edgeSet.ncard : ℚ) := by ring
          _ = _ := by rw [hcancel]
  exact_mod_cast target

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u∪G.neighborSet v) : Set V)),
  let n:=Fintype.card V; let m:=n/2; let N:=G.neighborSet; let d x:=(N x).ncard
  let s := @Set.ncard V
  let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
  let K := Fin 3 × Fin 3
  let p x := (q x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
  let C := {x | c x = c v}; let B := C ∪ N v
  let X := B ∪ N (g 2).1; let Y := B ∪ N (g 4).1
  let U := {x | c x=c u} ∪ N u ∪ N (g 1).1 ∪ N (g 3).1
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41*n < 250*d u →
  let e := G.edgeSet.ncard
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n*(d u+d v) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u+d v+s R = n → n ≤ 2*s R → 25*s R < 13*n → n^2 < 50*E R → 200*E R < 9*n^2 →
  (∀ x, 10*d x < 3*n) → (∀ i, n < 4*({x | c x=i} : Set V).ncard) →
  (∀ I : Set V, G.IsIndepSet I → 8*s I < 3*n) →
  (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  (∀ i, G.Adj (g i).1 (g (i+1)).1) → Function.Injective g →
  let k i := c (g i).1
  k 0 ≠ c u ∧ k 0 ≠ c v ∧ k 1 = c u ∧ k 2 = c v ∧ k 3 = c u ∧ k 4 = c v →
  (∀ i, 4*d (g i).1 ≤ n) →
  (∀ x, #(univ.filter fun i : Fin 5 => G.Adj x (g i).1) ≤ 2) →
  (∀ (x : R) i, G.Adj (g (i-1)).1 x.1 → G.Adj (g (i+1)).1 x.1 → d x.1 ≤ d (g i).1) →
  (∀ w : K × (Fin 5 → Bool) → ℚ,
   (∀ i, 0 ≤ w i ∧ w i ≤ 1) → (m : ℚ) ≤ ∑ x, w (p x) →
   (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0) →
  (∀ I : Set K, let S := {x | q x ∈ I}
   ∀ T : Set V, Disjoint S T → G.IsIndepSet T → s S ≤ m → m ≤ s S+s T →
   (n^2/50+1)*s T ≤ s T*E S + (m-s S)*(E (S∪T)-E S)) →
  s U < s (X ∪ Y) → s Y ≤ s X → 221*n < 400*s X →
  m ≤ s B → (n^2/50+1)*d v ≤ (m-s C)*E B →
  (∀ S ∈ [X,Y,X∩Y,X∪Y], n^2*s S^2 < 50*m^2*E S) →
  2*s (X∩Y) ≤ s B+s Y →
  ∃ S : Set V, n ≤ 2*s S+1 ∧ 50*E S ≤ n^2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u∪G.neighborSet v) : Set V)),
  let n:=Fintype.card V; let m:=n/2; let N:=G.neighborSet; let d x:=(N x).ncard
  let s := @Set.ncard V
  let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
  let K := Fin 3 × Fin 3
  let p x := (q x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
  let C := {x | c x = c v}; let B := C ∪ N v
  let X := B ∪ N (g 2).1; let Y := B ∪ N (g 4).1
  let U := {x | c x=c u} ∪ N u ∪ N (g 1).1 ∪ N (g 3).1
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41*n < 250*d u →
  let e := G.edgeSet.ncard
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n*(d u+d v) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u+d v+s R = n → n ≤ 2*s R → 25*s R < 13*n → n^2 < 50*E R → 200*E R < 9*n^2 →
  (∀ x, 10*d x < 3*n) → (∀ i, n < 4*({x | c x=i} : Set V).ncard) →
  (∀ I : Set V, G.IsIndepSet I → 8*s I < 3*n) →
  (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  (∀ i, G.Adj (g i).1 (g (i+1)).1) → Function.Injective g →
  let k i := c (g i).1
  k 0 ≠ c u ∧ k 0 ≠ c v ∧ k 1 = c u ∧ k 2 = c v ∧ k 3 = c u ∧ k 4 = c v →
  (∀ i, 4*d (g i).1 ≤ n) →
  (∀ x, #(univ.filter fun i : Fin 5 => G.Adj x (g i).1) ≤ 2) →
  (∀ (x : R) i, G.Adj (g (i-1)).1 x.1 → G.Adj (g (i+1)).1 x.1 → d x.1 ≤ d (g i).1) →
  (∀ w : K × (Fin 5 → Bool) → ℚ,
   (∀ i, 0 ≤ w i ∧ w i ≤ 1) → (m : ℚ) ≤ ∑ x, w (p x) →
   (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0) →
  (∀ I : Set K, let S := {x | q x ∈ I}
   ∀ T : Set V, Disjoint S T → G.IsIndepSet T → s S ≤ m → m ≤ s S+s T →
   (n^2/50+1)*s T ≤ s T*E S + (m-s S)*(E (S∪T)-E S)) →
  s U < s (X ∪ Y) → s Y ≤ s X → 221*n < 400*s X →
  m ≤ s B → (n^2/50+1)*d v ≤ (m-s C)*E B →
  (∀ S ∈ [X,Y,X∩Y,X∪Y], n^2*s S^2 < 50*m^2*E S) →
  s B+s Y < 2*s (X∩Y) →
  ∃ S : Set V, n ≤ 2*s S+1 ∧ 50*E S ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro scant shared V instV G instG c u v g n m N d E R q p C B X Y U
    ht huv hdu h41 e hlo hhi h4e hmax hcard hhalf hsize hrlo hrhi hdeg hc
    hind hnonadj hcycle hinj k hcolors hlow hfilter hrep hp hq hUW hYX hX _
    hB hEB
  classical
  let K := (Fin 3 × Fin 3) × (Fin 5 → Bool)
  let base (a : K) : Prop := a.1.1 = c v ∨ a.1.2 = 1
  have hb (x : V) : base (p x) ↔ x ∈ B := by
    change (c x = c v ∨
      (if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2) = 1) ↔
      (c x = c v ∨ x ∈ N v)
    by_cases hNu : x ∈ N u
    · have hNv : x ∉ N v := fun h =>
        OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.not_adj_of_cliqueFree_three ht huv h hNu
      simp [hNu, hNv]
    · by_cases hNv : x ∈ N v <;> simp [hNu, hNv]
  let lx (a : K) : Prop := base a ∨ a.2 2 = true
  let ly (a : K) : Prop := base a ∨ a.2 4 = true
  have hx (x : V) : lx (p x) ↔ x ∈ X := by
    change (base (p x) ∨ decide (G.Adj (g 2).1 x) = true) ↔
      (x ∈ B ∨ G.Adj (g 2).1 x)
    rw [hb x, decide_eq_true_eq]
  have hy (x : V) : ly (p x) ↔ x ∈ Y := by
    change (base (p x) ∨ decide (G.Adj (g 4).1 x) = true) ↔
      (x ∈ B ∨ G.Adj (g 4).1 x)
    rw [hb x, decide_eq_true_eq]
  have bX : B ⊆ X := Set.subset_union_left
  have bY : B ⊆ Y := Set.subset_union_left
  have dense (S : Set V) (L : K → Prop) (hL : ∀ x, L (p x) ↔ x ∈ S)
      (hBS : B ⊆ S) : n^2*S.ncard^2 < 50*m^2*E S := by
    have hcardBS := Set.ncard_le_ncard hBS
    exact uniform_cut G p hp S L hL (hB.trans hcardBS) (by rw [Set.ncard_pos]; exact ⟨v, hBS (Or.inl rfl)⟩)
  have hDense : ∀ S ∈ [X,Y,X∩Y,X∪Y], n^2*S.ncard^2 < 50*m^2*E S := by
    intro S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact dense X lx hx bX
    · exact dense Y ly hy bY
    · exact dense (X∩Y) (fun a => lx a ∧ ly a)
        (fun x => and_congr (hx x) (hy x)) (Set.subset_inter bX bY)
    · exact dense (X∪Y) (fun a => lx a ∨ ly a)
        (fun x => or_congr (hx x) (hy x)) (bX.trans Set.subset_union_left)
  by_cases hc' : 2*(X∩Y).ncard ≤ B.ncard+Y.ncard
  · exact scant V G c u v g ht huv hdu h41 hlo hhi h4e hmax hcard hhalf hsize hrlo hrhi
      hdeg hc hind hnonadj hcycle hinj hcolors hlow hfilter hrep hp hq hUW hYX hX hB hEB
      hDense hc'
  · exact shared V G c u v g ht huv hdu h41 hlo hhi h4e hmax hcard hhalf hsize hrlo hrhi
      hdeg hc hind hnonadj hcycle hinj hcolors hlow hfilter hrep hp hq hUW hYX hX hB hEB
      hDense (lt_of_not_ge hc')

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
