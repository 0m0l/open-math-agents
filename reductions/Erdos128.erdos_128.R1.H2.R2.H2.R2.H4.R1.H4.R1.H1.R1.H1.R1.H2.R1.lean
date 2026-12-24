import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1

/-!
Use adjacency to the maximal edge and the residual cycle to form the
classes for fractional cuts. Give each of these seven vertices its own class. Split by whether a vertex outside the
cycle meets two cycle vertices. In that case the pair has cyclic distance
two, and the vertex closes a four-cycle with the intervening cycle vertex.
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (not_adj_of_cliqueFree_three)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d := fun x => (N x).ncard
  let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  G.CliqueFree 3 → 26 ≤ n → 197*n^2 < 2000*e → 9*e ≤ n^2 → ¬ G.Colorable 4 →
  11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (¬ ∃ c : V → Fin 5, ∀ x y, G.Adj x y → c x+1 = c y ∨ c y+1 = c x) →
  (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  10*n*e < 6*(∑ x, d x^2) + n^3 →
  3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
  (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
  (∀ x, 200*d x < 69*n) → (∃ x, 4*d x < n) →
  (∀ x y, G.Adj x y → 8*(d x+d y) < 5*n) →
  G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
  (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
  3*n^2 < 500*E R → 250*E R < 11*n^2 →
  (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
  (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
  (∃ a b c t, a ≠ c ∧ b ≠ t ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c t ∧ G.Adj t a) →
  (let q := E (N u ∪ N v)
  n^2*d v < 25*q*(n-2*d u) ∧ n^2*d u < 25*q*(n-2*d v)) →
  ∀ f : Fin 5 → R, Function.Injective f →
  (∀ i, G.Adj (f i).1 (f (i+1)).1) →
  (∀ x : V, ((univ : Finset (Fin 5)).filter fun i => G.Adj x (f i).1).card ≤ 2) →
  2*(∑ i, d (f i).1) ≤ 5*(d u+d v) →
  (∀ x i j, i ≠ j → G.Adj x (f i).1 → G.Adj x (f j).1 → ∃ k, x = (f k).1) →
  (∀ S : Set V, n ≤ 2*S.ncard+1 → n^2/50 < E S) →
  let c (x : V) : Fin 5 := if x=u then 3 else if x=v then 4 else
   if G.Adj u x then 0 else if G.Adj v x then 1 else 2
  let p (x : V) := (c x,fun i : Fin 5 => (decide (x=(f i).1),decide (G.Adj x (f i).1)))
  (∀ w : Fin 5 × (Fin 5 → Bool × Bool) → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
   ((n/2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
   (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d := fun x => (N x).ncard
  let E := fun S : Set V => (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v)
  G.CliqueFree 3 → 26 ≤ n → 197*n^2 < 2000*e → 9*e ≤ n^2 → ¬ G.Colorable 4 →
  11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (¬ ∃ c : V → Fin 5, ∀ x y, G.Adj x y → c x+1 = c y ∨ c y+1 = c x) →
  (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  10*n*e < 6*(∑ x, d x^2) + n^3 →
  3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
  (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
  (∀ x, 200*d x < 69*n) → (∃ x, 4*d x < n) →
  (∀ x y, G.Adj x y → 8*(d x+d y) < 5*n) →
  G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
  (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
  3*n^2 < 500*E R → 250*E R < 11*n^2 →
  (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
  (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
  (∃ a b c t, a ≠ c ∧ b ≠ t ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c t ∧ G.Adj t a) →
  (let q := E (N u ∪ N v)
  n^2*d v < 25*q*(n-2*d u) ∧ n^2*d u < 25*q*(n-2*d v)) →
  ∀ f : Fin 5 → R, Function.Injective f →
  (∀ i, G.Adj (f i).1 (f (i+1)).1) →
  (∀ x : V, ((univ : Finset (Fin 5)).filter fun i => G.Adj x (f i).1).card ≤ 2) →
  2*(∑ i, d (f i).1) ≤ 5*(d u+d v) →
  (∃ x i, (∀ k, x ≠ (f k).1) ∧ G.Adj x (f i).1 ∧ G.Adj x (f (i+2)).1) →
  (∀ S : Set V, n ≤ 2*S.ncard+1 → n^2/50 < E S) →
  let c (x : V) : Fin 5 := if x=u then 3 else if x=v then 4 else
   if G.Adj u x then 0 else if G.Adj v x then 1 else 2
  let p (x : V) := (c x,fun i : Fin 5 => (decide (x=(f i).1),decide (G.Adj x (f i).1)))
  (∀ w : Fin 5 × (Fin 5 → Bool × Bool) → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
   ((n/2 : ℕ) : ℚ) ≤ ∑ x, w (p x) →
   (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro h₁ h₂ V _ G _ u v n e N d E R hTF hn hlo hhi hnot4 hmom hα hC5 hpair
    hquad hcub hcompl hΔ hδ hmaxEdge huv hord hheavy hdu hmax hRlo hRhi _ hlight htriple hC4
    hq f hloop hf hinj _ hcap _ hInt hcut
  classical
  let g (i : Fin 5) : R := f i.val
  have hg : Function.Injective g := by
    intro i j hij
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (hinj _ _ h j.isLt hij).elim
    · exact Fin.ext h
    · exact (hinj _ _ h i.isLt hij.symm).elim
  have hgAdj (i : Fin 5) : G.Adj (g i).1 (g (i+1)).1 := by
    fin_cases i <;> change G.Adj (f _).1 (f _).1
    · exact hf 0 (by decide)
    · exact hf 1 (by decide)
    · exact hf 2 (by decide)
    · exact hf 3 (by decide)
    · change G.Adj (f 4).1 (f 0).1
      rw [← hloop]
      exact hf 4 (by decide)
  have hgCap (x : V) : ((univ : Finset (Fin 5)).filter fun i => G.Adj x (g i).1).card ≤ 2 := by
    have hmap : (((univ : Finset (Fin 5)).filter fun i => G.Adj x (g i).1).map
        Fin.valEmbedding) = (range 5).filter (fun i => G.Adj x (f i).1) := by
      ext i
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j.isLt, hj⟩
      · rintro ⟨hi, hx⟩
        exact ⟨⟨i, hi⟩, hx, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, hmap]
    exact hcap x
  have hsum : 2*(∑ i : Fin 5, d (g i).1) ≤ 5*(d u+d v) := by
    have h0 := hmax _ _ (hgAdj 0)
    have h1 := hmax _ _ (hgAdj 1)
    have h2 := hmax _ _ (hgAdj 2)
    have h3 := hmax _ _ (hgAdj 3)
    have h4 := hmax _ _ (hgAdj 4)
    change d (g 0).1 + d (g 1).1 ≤ d u + d v at h0
    change d (g 1).1 + d (g 2).1 ≤ d u + d v at h1
    change d (g 2).1 + d (g 3).1 ≤ d u + d v at h2
    change d (g 3).1 + d (g 4).1 ≤ d u + d v at h3
    change d (g 4).1 + d (g 0).1 ≤ d u + d v at h4
    rw [Fin.sum_univ_five]
    omega
  let c (x : V) : Fin 5 := if x=u then 3 else if x=v then 4 else
    if G.Adj u x then 0 else if G.Adj v x then 1 else 2
  let p (x : V) := (c x, fun i : Fin 5 => (decide (x=(g i).1), decide (G.Adj x (g i).1)))
  have hprofile (w : Fin 5 × (Fin 5 → Bool × Bool) → ℚ)
      (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hm : ((n/2 : ℕ) : ℚ) ≤ ∑ x, w (p x)) :
      (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0 :=
    hcut (fun x => w (p x)) (fun x => hw (p x)) hm
  by_cases hsingle : ∀ x i j, i ≠ j → G.Adj x (g i).1 → G.Adj x (g j).1 → ∃ k, x = (g k).1
  · exact h₁ V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      hmaxEdge huv hord hheavy hdu hmax hRlo hRhi hlight htriple hC4 hq g hg hgAdj hgCap hsum
      hsingle hInt hprofile
  · push Not at hsingle
    obtain ⟨x, i, j, hij, hxi, hxj, hx⟩ := hsingle
    have hNoAdj : ¬ G.Adj (g i).1 (g j).1 :=
      not_adj_of_cliqueFree_three hTF hxi.symm hxj
    have cyclicGap (a b : Fin 5) (hab : a ≠ b) (hnab : ¬ G.Adj (g a).1 (g b).1) :
        b = a+2 ∨ a = b+2 := by
      fin_cases a <;> fin_cases b
      all_goals first
        | exact Or.inl rfl
        | exact Or.inr rfl
        | exact (hab rfl).elim
        | exact (hnab (hgAdj 0)).elim
        | exact (hnab (hgAdj 1)).elim
        | exact (hnab (hgAdj 2)).elim
        | exact (hnab (hgAdj 3)).elim
        | exact (hnab (hgAdj 4)).elim
        | exact (hnab (hgAdj 0).symm).elim
        | exact (hnab (hgAdj 1).symm).elim
        | exact (hnab (hgAdj 2).symm).elim
        | exact (hnab (hgAdj 3).symm).elim
        | exact (hnab (hgAdj 4).symm).elim
    have hwitness : ∃ x i, (∀ k, x ≠ (g k).1) ∧ G.Adj x (g i).1 ∧ G.Adj x (g (i+2)).1 := by
      rcases cyclicGap i j hij hNoAdj with rfl | rfl
      · exact ⟨x, i, hx, hxi, hxj⟩
      · exact ⟨x, j, hx, hxj, hxi⟩
    exact h₂ V G u v hTF hn hlo hhi hnot4 hmom hα hC5 hpair hquad hcub hcompl hΔ hδ
      hmaxEdge huv hord hheavy hdu hmax hRlo hRhi hlight htriple hC4 hq g hg hgAdj hgCap hsum
      hwitness hInt hprofile

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
