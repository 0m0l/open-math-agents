import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Bound the complement edges by its two color classes and its remaining degree budget. -/

open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (U W A : Set V) (M : ℕ),
  Disjoint U W → Disjoint (U∪W) A →
  G.IsIndepSet U → G.IsIndepSet W → G.IsIndepSet A →
  (∀ z ∈ U∪W, (G.neighborSet z ∩ ((U∪W)∪A)).ncard ≤ M) →
  let E (T : Set V) := (G.induce T).edgeSet.ncard
  E (U∪W) ≤ U.ncard*W.ncard ∧ E (U∪W)+E ((U∪W)∪A) ≤ (U∪W).ncard*M

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V),
  let N := G.neighborSet; let R := Set.univ \ (N u∪N v)
  ∀ (g : Fin 5 → R),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let d z := (N z).ncard
  let E (S : Set V):= (G.induce S).edgeSet.ncard; let C i := {z | c z=i}
  let P := N u; let Q := N (g 0).1; let B := C (c u)
  let p := P.ncard; let q := Q.ncard; let b := B.ncard
  let m := E (P∪Q); let x := E (P∪B); let y := E (Q∪B)
  G.CliqueFree 3 → G.Adj u v → d u≤ d v → 9*n<50*p→
  3*n^2<25*e → 8*e≤ n^2 → 4*e≤ n*(p+d v)→ 2*(p+d v)≤ n→
  (∀ a z, G.Adj a z → d a+d z≤ p+d v)→ (∀ z, 10*d z<3*n)→
  (∀ I, G.IsIndepSet I → 8*I.ncard<3*n)→
  (∀ i, n<2*(p+(C i).ncard))→ 25*R.ncard<13*n→
  (∀ i, 4*n<13*(C i).ncard)→
  (∀ a z, ¬ G.Adj a z → 2*(N a ∪ N z).ncard< n)→
  n^2<50*E R → 200*E R<9*n^2→
  (∀ i, G.Adj (g i).1 (g (i+1)).1)→ Function.Injective g→
  (∀ z : V, #(univ.filter fun i : Fin 5 => G.Adj z (g i).1)≤2)→
  (∀ (z : R) i, G.Adj (g (i-1)).1 z.1 → G.Adj (g (i+1)).1 z.1 → d z.1≤ d (g i).1)→
  (∀ i : Fin 5, c (g i).1 = ![c u,c v,c (g 2).1,c v,c (g 2).1] i)→
  c (g 2).1≠ c u → c (g 2).1≠ c v→
  (∀ w : V → ℚ, (∀ z, 0≤ w z ∧ w z≤1)→ ((n/2 : ℕ): ℚ)≤∑ z, w z→
    (n:ℚ)^2<25*∑ a, ∑ z, if G.Adj a z then w a*w z else 0)→
  (∀ i, 4*d (g i).1≤ n)→ Disjoint P Q → 2*(p+q)< n→
  n^2<50*x → (n^2/50+1)*b≤ (n/2-p)*x → (n:ℚ)^2*p<50*(x:ℚ)*(n/2-b)→
  m+x≤ p*d v → m+y≤ q*(p+d v-q)→
  (n:ℚ)^2*b<50*((m:ℚ)*b+(n/2-(p+q))*(x+y))→
  2*(q+b)< n → 26*q<5*n→
  (n:ℚ)^2*p<50*((y:ℚ)*p+(n/2-(q+b))*(m+x))→
  400*(p+b)≤221*n → 5200*p<1273*n→
  let A := C (c v); let D := N v; let S := (A∪D)ᶜ
  let s := E S; let f := E (S∪D); let j := E (A∪D)
  221*n<400*(A∪D).ncard → 4*n^2<165*j→
  (∀ T, T = A ∨ T = D → (n:ℚ)^2*T.ncard<50*((s:ℚ)*T.ncard +
    (n/2-S.ncard)*(E (S∪T)-(s:ℚ))))→
  E (S∪A)+f+j = e+s → f+j ≤ s+d v*p→
  s≤ (S∩B).ncard*(S.ncard-(S∩B).ncard)→ s+E (S∪A)≤ S.ncard*((n-1)/2-d v)→ e+s≤ S.ncard*((n-1)/2-d v)+d v*p → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro countBounds residual V _ G _ c u v N R g n e d E C P Q B p q b m x y
    ht huv hdu hp18 hlo hhi h4 hsmall hmax hdeg hind hroom hRsize hc13 hpair hERlo hERhi
    hcycle hinj hfilter hreplace hc hc2u hc2v hcut hlow hdis hsize
    hx50 hmixP hcutBP hbudgetP hbudgetQ hanchor hqb hq26 hcutQBP hSmallU hpCap
    A D S s f j hBigV hBv165 hPad hSum hBudget
  classical
  let U := S ∩ B
  let W := S \ B
  have hUWS : U∪W = S := by
    ext z
    simp only [U, W, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  have hUW : Disjoint U W := Set.disjoint_left.mpr fun _ hz hw => hw.2 hz.2
  have hSA : Disjoint (U∪W) A := by
    rw [hUWS]
    exact Set.disjoint_left.mpr fun _ hz ha => hz (Or.inl ha)
  have hUi : G.IsIndepSet U :=
    fun _ ha _ hb _ hab => c.valid hab (ha.2.trans hb.2.symm)
  have hWi : G.IsIndepSet W := by
    intro a ha z hz _ haz
    have hav : c a ≠ c v := fun h => ha.1 (Or.inl h)
    have hzv : c z ≠ c v := fun h => hz.1 (Or.inl h)
    have hau : c a ≠ c u := ha.2
    have hzu : c z ≠ c u := hz.2
    have huv' : c u ≠ c v := c.valid huv
    have haz' : c a ≠ c z := c.valid haz
    have three : ∀ a z i j : Fin 3,
        a ≠ i → a ≠ j → z ≠ i → z ≠ j → i ≠ j → a = z := by decide
    exact haz' (three _ _ _ _ hau hav hzu hzv huv')
  have hAi : G.IsIndepSet A :=
    fun _ ha _ hb _ hab => c.valid hab (ha.trans hb.symm)
  let M := (n-1)/2-d v
  have hM (z : V) (hz : z ∈ U∪W) :
      (N z ∩ ((U∪W)∪A)).ncard ≤ M := by
    rw [hUWS] at hz ⊢
    have hnadj : ¬ G.Adj v z := fun hvz => hz (Or.inr hvz)
    have hu := hpair v z hnadj
    have hset : D ∪ (N z ∩ (S∪A)) = N v ∪ N z := by
      ext a
      simp only [S, D, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    have hsep : Disjoint D (N z ∩ (S∪A)) := by
      apply Set.disjoint_left.mpr
      intro a hd ha
      rcases ha.2 with hs | ha
      · exact hs (Or.inr hd)
      · exact c.valid hd ha.symm
    rw [← hset, Set.ncard_union_eq hsep] at hu
    change 2*(d v + (N z ∩ (S∪A)).ncard) < n at hu
    dsimp [M]
    omega
  obtain ⟨hProd, hRow⟩ := countBounds V G U W A M hUW hSA hUi hWi hAi hM
  rw [hUWS] at hProd hRow
  change E S + E (S∪A) ≤ S.ncard*M at hRow
  have hParts : U.ncard+W.ncard = S.ncard := by
    rw [← Set.ncard_union_eq hUW, hUWS]
  have hProd' : E S ≤ U.ncard*(S.ncard-U.ncard) := by
    rwa [show S.ncard-U.ncard = W.ncard by omega]
  have hNew : e+E S ≤ S.ncard*M+d v*p := by
    change E (S∪A)+E (S∪D)+E (A∪D) = e+E S at hSum
    change E (S∪D)+E (A∪D) ≤ E S+d v*p at hBudget
    calc
      e+E S = E (S∪A)+(E (S∪D)+E (A∪D)) := by
        simpa only [Nat.add_assoc] using hSum.symm
      _ ≤ E (S∪A)+(E S+d v*p) := Nat.add_le_add_left hBudget _
      _ = (E S+E (S∪A))+d v*p := by ac_rfl
      _ ≤ S.ncard*M+d v*p := Nat.add_le_add_right hRow _
  exact residual V G c u v g ht huv hdu hp18 hlo hhi h4 hsmall hmax hdeg hind hroom hRsize
    hc13 hpair hERlo hERhi hcycle hinj hfilter hreplace hc hc2u hc2v hcut hlow hdis hsize
    hx50 hmixP hcutBP hbudgetP hbudgetQ hanchor hqb hq26 hcutQBP hSmallU hpCap
    hBigV hBv165 hPad hSum hBudget hProd' hRow hNew

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
