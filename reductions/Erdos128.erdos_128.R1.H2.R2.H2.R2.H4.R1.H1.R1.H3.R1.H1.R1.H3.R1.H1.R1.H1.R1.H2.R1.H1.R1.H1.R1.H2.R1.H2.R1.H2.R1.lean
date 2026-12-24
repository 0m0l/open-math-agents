import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-! Couple the half-set cuts through the ordered edge counts of four disjoint blocks. -/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
 let n := Fintype.card V
 (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x, w x →
   (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) →
 ∀ D : Fin 4 → Set V, (∀ x, ∃! i, x ∈ D i) →
 let M i j : ℚ := ((∑ x ∈ (D i).toFinset, #((D j).toFinset.filter (G.Adj x)) : ℕ) : ℚ)
 (∑ i, ∑ j, M i j) = 2*(G.edgeSet.ncard : ℚ) ∧
 (∀ (i : Fin 4) (L : ℚ), (∀ x ∈ D i, ((G.neighborSet x).ncard : ℚ) ≤ L) →
   ∑ j, M i j ≤ L*(D i).ncard) ∧
 (∀ w : Fin 4 → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) → (n : ℚ)/2 ≤ ∑ i, w i*(D i).ncard →
   (n : ℚ)^2 < 25*∑ i, ∑ j, M i j*w i*w j)

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard; let E S := (G.induce S).edgeSet.ncard
  let R : Set V := Set.univ \ (N u ∪ N v)
  ∀ g : Fin 5 → R, let z := (g 0).1
  let A := N v ∪ N z; let C i := {x | c x = i}; let B := C (c v); let P := N v; let S := (P ∪ B)ᶜ
  let F (X Y : Set V) := ∑ x ∈ X.toFinset, #(Y.toFinset.filter (G.Adj x))
  let k : ℚ := n
  let D : Fin 4 → Set V := ![B,P,N z,(A ∪ B)ᶜ]
  let M i j : ℚ := F (D i) (D j)
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v →
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n*(d u+d v) →
  (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
  d u+d v+R.ncard = n → n ≤ 2*R.ncard → n^2 < 50*E R → 200*E R < 9*n^2 →
  (∀ x, 10*d x < 3*n) → (∀ i, 4*n < 13*(C i).ncard) →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  (∀ i, G.Adj (g i).1 (g (i+1)).1) → Function.Injective g →
  (∀ x, #(univ.filter fun i => G.Adj x (g i).1) ≤ 2) →
  (∀ (x : R) i, G.Adj (g (i-1)).1 x.1 → G.Adj (g (i+1)).1 x.1 → d x.1 ≤ d (g i).1) →
  (∀ i, 4*d (g i).1 ≤ n) →
  c z = c v → c (g 1).1 = c u → c (g 3).1 = c u →
  c (g 2).1 = c (g 4).1 → c (g 2).1 ≠ c u → c (g 2).1 ≠ c v →
  (∀ w : V → ℚ, (∀ x, 0≤w x ∧ w x≤1) → (↑(n/2) : ℚ) ≤ ∑ x, w x →
   k^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) →
  (∀ i, n < 2*(d u+(C i).ncard)) →
  Disjoint (N v) (N z) → A.ncard = d v+d z → 2*A.ncard < n → 178*n < 325*(B.ncard+d v) →
  k^2 * B.ncard < 50*(E A*B.ncard+(k/2-A.ncard)*F A B) →
  2*(B.ncard+d z) < n → 26*d z < 5*n →
  k^2 < 50*(E S+(k/2-S.ncard)*(k/2-d v)) →
  M 3 3 = 2*(E (D 3) : ℚ) →
  (∑ i, ∑ j, M i j) = 2*(e : ℚ) →
  (∑ j, M 1 j) ≤ (d u : ℚ)*d v →
  (∀ i, 10*(∑ j, M i j) ≤ 3*k*(D i).ncard) →
  (∀ w : Fin 4 → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) → k/2 ≤ ∑ i, w i*(D i).ncard →
   k^2 < 25*∑ i, ∑ j, M i j*w i*w j) →
  ∃ T : Set V, n ≤ 2*T.ncard+1 ∧ 50*E T ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro lift residual V _ G _ c u v n e N d E R g z A C B P S F k
    htri huv hdu he hupper h4 hmax hR hhalf hRE hREupper hdeg hclasses hind
    hpair hcycle hinj hfilter hreplace hlow h0 h1 h3 h4c h2u h2v hcut hroom
    hdisj hAsize hAsmall hcoverage hanchor hshort hz _ hComplement _ _
  classical
  let D : Fin 4 → Set V := ![B,P,N z,(A ∪ B)ᶜ]
  have partition (x : V) : ∃! i, x ∈ D i := by
    have bp : x ∈ B → x ∉ P := fun hb hp => c.valid hp hb.symm
    have bq : x ∈ B → x ∉ N z := fun hb hq => c.valid hq (h0.trans hb.symm)
    have pq : x ∈ P → x ∉ N z := fun hp hq => Set.disjoint_left.mp hdisj hp hq
    have hw : x ∈ (A ∪ B)ᶜ ↔ ¬(x ∈ P ∨ x ∈ N z) ∧ x ∉ B := by
      change ¬((x ∈ P ∨ x ∈ N z) ∨ x ∈ B) ↔ _
      tauto
    have cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
      fin_cases j <;> decide
    by_cases hb : x ∈ B
    · refine ⟨0, hb, ?_⟩
      intro j hj
      rcases cases j with rfl | rfl | rfl | rfl
      · rfl
      · exact (bp hb hj).elim
      · exact (bq hb hj).elim
      · exact ((hw.mp hj).2 hb).elim
    · by_cases hp : x ∈ P
      · refine ⟨1, hp, ?_⟩
        intro j hj
        rcases cases j with rfl | rfl | rfl | rfl
        · exact (hb hj).elim
        · rfl
        · exact (pq hp hj).elim
        · exact ((hw.mp hj).1 (Or.inl hp)).elim
      · by_cases hq : x ∈ N z
        · refine ⟨2, hq, ?_⟩
          intro j hj
          rcases cases j with rfl | rfl | rfl | rfl
          · exact (hb hj).elim
          · exact (hp hj).elim
          · rfl
          · exact ((hw.mp hj).1 (Or.inr hq)).elim
        · refine ⟨3, hw.mpr ⟨not_or.mpr ⟨hp, hq⟩, hb⟩, ?_⟩
          intro j hj
          rcases cases j with rfl | rfl | rfl | rfl
          · exact (hb hj).elim
          · exact (hp hj).elim
          · exact (hq hj).elim
          · rfl
  obtain ⟨htotal, hrow, hcuts⟩ := lift V G hcut D partition
  have hp : ∑ j, (F (D 1) (D j) : ℚ) ≤ (d u : ℚ)*d v := by
    apply hrow 1 (d u)
    intro x hx
    have hx' : G.Adj v x := hx
    have hm := hmax v x hx'
    change d v + d x ≤ d u + d v at hm
    change (d x : ℚ) ≤ d u
    exact_mod_cast (show d x ≤ d u by omega)
  have hrows (i : Fin 4) : 10*(∑ j, (F (D i) (D j) : ℚ)) ≤ 3*k*(D i).ncard := by
    have hm := hrow i (3*k/10) (fun x _ => by
      have hh : (10 : ℚ)*d x ≤ 3*k := by
        dsimp only [k]
        exact_mod_cast (hdeg x).le
      change (d x : ℚ) ≤ 3*k/10
      linarith only [hh])
    calc
      _ ≤ 10*((3*k/10)*(D i).ncard) := mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = _ := by ring
  have hcore : (F (D 3) (D 3) : ℚ) = 2*(E (D 3) : ℚ) := by
    have h := (OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2.two_mul_induce_edgeSet_ncard
      G (D 3).toFinset).symm
    rw [Set.coe_toFinset] at h
    exact_mod_cast h
  exact residual V G c u v g htri huv hdu he hupper h4 hmax hR hhalf hRE hREupper
    hdeg hclasses hind hpair hcycle hinj hfilter hreplace hlow h0 h1 h3 h4c h2u h2v
    hcut hroom hdisj hAsize hAsmall hcoverage hanchor hshort hz hComplement hcore htotal hp hrows hcuts

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
