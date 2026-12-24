import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1

/-!
Thin the whole set to a fractional half. Then use the mixed cut from
the color class or from its union with the neighborhood of v, according
to which base can be completed by an independent set inside X.
-/

open scoped Classical
open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1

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

private lemma no_induced_edges {V : Type} {G : SimpleGraph V} {C : Set V}
    (hc : G.IsIndepSet C) : (G.induce C).edgeSet.ncard = 0 := by
  have hbot : G.induce C = ⊥ := by
    ext x y
    exact ⟨fun h => (hc x.property y.property (G.ne_of_adj h) h).elim, False.elim⟩
  simp [hbot]

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
  let n := Fintype.card V; let m := n/2; let N := G.neighborSet; let d x := (N x).ncard
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
  let p x := (q x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
  let C := {x | c x = c v}; let B := C ∪ N v
  let X := B ∪ N (g 2).1; let Y := B ∪ N (g 4).1
  let U := {x | c x=c u} ∪ N u ∪ N (g 1).1 ∪ N (g 3).1
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41*n < 250*d u →
  let e := G.edgeSet.ncard
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n*(d u+d v) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u+d v+R.ncard = n → n ≤ 2*R.ncard → 25*R.ncard < 13*n → n^2 < 50*E R → 200*E R < 9*n^2 →
  (∀ x, 10*d x < 3*n) → (∀ i, n < 4*({x | c x=i} : Set V).ncard) →
  (∀ I : Set V, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  (∀ i, G.Adj (g i).1 (g (i+1)).1) → Function.Injective g →
  let k i := c (g i).1
  k 0 ≠ c u ∧ k 0 ≠ c v ∧ k 1 = c u ∧ k 2 = c v ∧ k 3 = c u ∧ k 4 = c v →
  (∀ i, 4*d (g i).1 ≤ n) →
  (∀ x, #(univ.filter fun i : Fin 5 => G.Adj x (g i).1) ≤ 2) →
  (∀ (x : R) i, G.Adj (g (i-1)).1 x.1 → G.Adj (g (i+1)).1 x.1 → d x.1 ≤ d (g i).1) →
  (∀ w : (Fin 3 × Fin 3) × (Fin 5 → Bool) → ℚ,
   (∀ i, 0 ≤ w i ∧ w i ≤ 1) → (m : ℚ) ≤ ∑ x, w (p x) →
   (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0) →
  (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
   ∀ T : Set V, Disjoint S T → G.IsIndepSet T → S.ncard ≤ m → m ≤ S.ncard+T.ncard →
   (n^2/50+1)*T.ncard ≤ T.ncard*E S + (m-S.ncard)*(E (S∪T)-E S)) →
  U.ncard < (X ∪ Y).ncard → Y.ncard ≤ X.ncard → 221*n < 400*X.ncard → n^2*X.ncard^2 < 50*m^2*E X →
  m ≤ B.ncard → (n^2/50+1)*d v ≤ (m-C.ncard)*E B →
  ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
 (c : G.Coloring (Fin 3)) (u v : V)
 (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
 let n := Fintype.card V; let m := n/2; let N := G.neighborSet; let d x := (N x).ncard
 let E (S : Set V) := (G.induce S).edgeSet.ncard
 let R := Set.univ \ (N u ∪ N v)
 let q x := (c x, if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2)
 let p x := (q x, fun i : Fin 5 => decide (G.Adj (g i).1 x))
 let C := {x | c x = c v}; let B := C ∪ N v
 let X := B ∪ N (g 2).1; let Y := B ∪ N (g 4).1
 let U := {x | c x=c u} ∪ N u ∪ N (g 1).1 ∪ N (g 3).1
 G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41*n < 250*d u →
 let e := G.edgeSet.ncard
 3*n^2<25*e → 8*e ≤ n^2 → 4*e ≤ n*(d u+d v) →
 (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
 d u+d v+R.ncard = n → n ≤ 2*R.ncard → 25*R.ncard < 13*n → n^2<50*E R → 200*E R < 9*n^2 →
 (∀ x, 10*d x < 3*n) → (∀ i, n < 4*({x | c x=i} : Set V).ncard) →
 (∀ I : Set V, G.IsIndepSet I → 8*I.ncard < 3*n) →
 (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
 (∀ i, G.Adj (g i).1 (g (i+1)).1) → Function.Injective g →
 let k i := c (g i).1
 k 0 ≠ c u ∧ k 0 ≠ c v ∧ k 1 = c u ∧ k 2 = c v ∧ k 3 = c u ∧ k 4 = c v →
 (∀ i, 4*d (g i).1 ≤ n) →
 (∀ x, #(univ.filter fun i : Fin 5 => G.Adj x (g i).1) ≤ 2) →
 (∀ (x : R) i, G.Adj (g (i-1)).1 x.1 → G.Adj (g (i+1)).1 x.1 → d x.1 ≤ d (g i).1) →
 (∀ w : (Fin 3 × Fin 3) × (Fin 5 → Bool) → ℚ,
  (∀ i, 0 ≤ w i ∧ w i ≤ 1) → (m : ℚ) ≤ ∑ x, w (p x) →
  (n : ℚ)^2<25 * ∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0) →
 (∀ I : Set (Fin 3 × Fin 3), let S := {x | q x ∈ I}
  ∀ T : Set V, Disjoint S T → G.IsIndepSet T → S.ncard ≤ m → m ≤ S.ncard+T.ncard →
  (n^2/50+1)*T.ncard ≤ T.ncard*E S + (m-S.ncard)*(E (S∪T)-E S)) →
 U.ncard < (X ∪ Y).ncard → Y.ncard ≤ X.ncard → 221*n < 400*X.ncard → n^2*X.ncard^2<50*m^2*E X →
 B.ncard < m → 4*d v < n → let t := (X \ B).ncard
 (n^2/50+1)*t ≤ t*E B+(m-B.ncard)*(E X-E B) →
 ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro cover short V instV G instG c u v g n N d E R q p B X Y U
    ht huv hdu h41 e hlo hhi h4e hmax hcard hhalf hsize hrlo hrhi hdeg hc
    hind hnonadj hcycle hinj hcolors hlow hfilter hrep hp hq hUW hYX hX _
  classical
  let C : Set V := {x | c x = c v}
  let m := n/2
  let L := n^2/50+1
  have hC : G.IsIndepSet C := by
    intro x hx y hy _ hxy
    exact c.valid hxy (hx.trans hy.symm)
  have hCB : Disjoint C (N v) :=
    Set.disjoint_left.mpr fun _ hc' hn => c.valid hn hc'.symm
  have hB : B.ncard = C.ncard + d v := Set.ncard_union_eq hCB
  have hcountC : C.ncard ≤ m := by
    have hc' := hind C hC
    omega
  have triangle {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) :
      False :=
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.not_adj_of_cliqueFree_three ht hxy hyz hxz
  have hCq : {x | q x ∈ {i : Fin 3 × Fin 3 | i.1 = c v}} = C := rfl
  have hBq : {x | q x ∈ {i : Fin 3 × Fin 3 | i.1 = c v ∨ i.2 = 1}} = B := by
    ext x
    change (c x = c v ∨ (if x ∈ N u then (0 : Fin 3) else if x ∈ N v then 1 else 2) = 1)
      ↔ (c x = c v ∨ x ∈ N v)
    by_cases hu : x ∈ N u
    · have hv : x ∉ N v := fun h => triangle huv h hu
      simp [hu, hv]
    · by_cases hv : x ∈ N v <;> simp [hu, hv]
  let T := X \ B
  have hT : G.IsIndepSet T := by
    have hmem {x : V} (hx : x ∈ T) : x ∈ N (g 2).1 := by
      rcases hx.1 with hb | hg
      · exact (hx.2 hb).elim
      · exact hg
    intro x hx y hy _ hxy
    exact triangle (hmem hx) hxy (hmem hy)
  have hNv : G.IsIndepSet (N v) := by
    intro x hx y hy _ hxy
    exact triangle hx hxy hy
  have hdis : Disjoint B T := Set.disjoint_left.mpr fun _ hb ht' => ht'.2 hb
  have hUnion : B ∪ T = X := by
    ext x
    change (x ∈ B ∨ ((x ∈ B ∨ x ∈ N (g 2).1) ∧ x ∉ B)) ↔
      (x ∈ B ∨ x ∈ N (g 2).1)
    tauto
  have hsizeX : X.ncard = B.ncard + T.ncard := by
    rw [← hUnion, Set.ncard_union_eq hdis]
  let label : (Fin 3 × Fin 3) × (Fin 5 → Bool) → Prop :=
    fun i => i.1.1 = c v ∨ i.1.2 = 1 ∨ i.2 2 = true
  have hlabel (x : V) : label (p x) ↔ x ∈ X := by
    change (c x = c v ∨ (q x).2 = 1 ∨ decide (G.Adj (g 2).1 x) = true) ↔
      (x ∈ B ∨ x ∈ N (g 2).1)
    have hb : c x = c v ∨ (q x).2 = 1 ↔ x ∈ B :=
      Set.ext_iff.mp hBq x
    simp only [decide_eq_true_eq, ← or_assoc, hb]
    rfl
  have hfloorX : m ≤ X.ncard := by omega
  have hposX : 0 < X.ncard := by omega
  have huniform : n^2*X.ncard^2 < 50*m^2*E X :=
    uniform_cut G p hp X label hlabel hfloorX hposX
  have mixed (S : Set V) (I : Set (Fin 3 × Fin 3)) (hs : {x | q x ∈ I} = S)
      (D : Set V) (hd : Disjoint S D) (hi : G.IsIndepSet D)
      (hm : S.ncard ≤ m) (hfill : m ≤ S.ncard + D.ncard) :
      L*D.ncard ≤ D.ncard*E S + (m-S.ncard)*(E (S ∪ D)-E S) := by
    subst S
    exact hq I D hd hi hm hfill
  by_cases hb : m ≤ B.ncard
  · have hfill : m ≤ C.ncard + (N v).ncard := by
      change m ≤ C.ncard + d v
      omega
    have h := mixed C {i | i.1 = c v} hCq (N v) hCB hNv hcountC hfill
    change L*d v ≤ d v*E C + (m-C.ncard)*(E B-E C) at h
    have hCE : E C = 0 := no_induced_edges hC
    rw [hCE, Nat.mul_zero, Nat.zero_add, Nat.sub_zero] at h
    exact cover V G c u v g ht huv hdu h41 hlo hhi h4e hmax hcard hhalf hsize hrlo hrhi
      hdeg hc hind hnonadj hcycle hinj hcolors hlow hfilter hrep hp hq
      hUW hYX hX huniform hb h
  · have h := mixed B {i | i.1 = c v ∨ i.2 = 1} hBq T hdis hT (by omega) (by omega)
    rw [hUnion] at h
    have hClo : n < 4*C.ncard := hc (c v)
    have hvlo : 4*d v < n := by omega
    exact short V G c u v g ht huv hdu h41 hlo hhi h4e hmax hcard hhalf hsize hrlo hrhi
      hdeg hc hind hnonadj hcycle hinj hcolors hlow hfilter hrep hp hq
      hUW hYX hX huniform (lt_of_not_ge hb) hvlo h

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
