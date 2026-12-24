import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Keep the two replacement classes separate to use their exact degree bounds. -/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (u v : V),
  let N := G.neighborSet; let R := Set.univ \ (N u ∪ N v)
  ∀ (g : Fin 5 → R),
  let n := Fintype.card V; let d z := (N z).ncard
  let B := {z | c z = c u}
  let M i := N (g i).1
  let A := B ∩ N v; let L := (B ∩ (M 1 ∩ M 4)) \ N v
  let Y := (B ∩ (M 1 ∩ M 3)) \ N v
  let Z := (B ∩ (M 2 ∩ M 4)) \ N v
  (∀ a z, G.Adj a z → d a+d z ≤ d u+d v) → (∀ z, 10*d z < 3*n) →
  (∀ (z : R) i, G.Adj (g (i-1)).1 z.1 → G.Adj (g (i+1)).1 z.1 → d z.1 ≤ d (g i).1) →
  (∀ z : V, #(univ.filter fun i : Fin 5 => G.Adj z (g i).1) ≤ 2) →
  let K := 3*(n:ℚ)/10
  ∑ z ∈ B.toFinite.toFinset, (d z:ℚ) ≤
    K*B.ncard - (K-d u)*A.ncard - (K-d (g 0).1)*L.ncard -
      (K-d (g 2).1)*Y.ncard - (K-d (g 3).1)*Z.ncard

def H2 : Prop :=
 ∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj]
  (c:G.Coloring (Fin 3)) (u v:V),
  let N:=G.neighborSet;let R:=Set.univ\(N u∪N v)
  ∀ (g:Fin 5→R),
  let o:=c (g 2).1
  let n:=Fintype.card V;let e:=G.edgeSet.ncard;let d z:=(N z).ncard
  let E (S:Set V):=(G.induce S).edgeSet.ncard;let C i:={z | c z=i}
  let P:=N u;let Q:=N (g 0).1;let B:=C (c u)
  let p:=P.ncard;let q:=Q.ncard;let b:=B.ncard
  let m:=E (P∪Q);let x:=E (P∪B);let y:=E (Q∪B)
  G.CliqueFree 3→G.Adj u v→d u≤d v→
  3*n^2<25*e→8*e≤n^2→4*e≤n*(p+d v)→2*(p+d v)≤n→
  (∀ a z, G.Adj a z→d a+d z≤p+d v)→(∀ z, 10*d z<3*n)→
  (∀ I, G.IsIndepSet I→8*I.ncard<3*n)→
  (∀ i, n<2*(p+(C i).ncard))→
  (∀ i, 4*n<13*(C i).ncard)→
  (∀ a z, ¬G.Adj a z→2*(N a∪N z).ncard<n)→
  n^2<50*E R→200*E R<9*n^2→
  (∀ i, G.Adj (g i).1 (g (i+1)).1)→Function.Injective g→
  (∀ z:V, #(univ.filter fun i:Fin 5=> G.Adj z (g i).1)≤2)→
  (∀ (z:R) i, G.Adj (g (i-1)).1 z.1→G.Adj (g (i+1)).1 z.1→d z.1≤d (g i).1)→
  c (g 0).1=c u → c (g 1).1=c v → o ≠ c u → o ≠ c v→
  c (g 3).1=c v→c (g 4).1=o→
  (∀ w:V→ℚ, (∀ z, 0≤w z ∧ w z≤1)→((n/2:ℕ):ℚ)≤∑ z, w z→
    (n:ℚ)^2<25*∑ a, ∑ z, if G.Adj a z then w a*w z else 0)→
  (∀ i, 4*d (g i).1≤n)→Disjoint P Q→
  (n:ℚ)^2*p<50*(x:ℚ)*((n:ℚ)/2-b)→
  m+x≤p*d v→m+y≤q*(p+d v-q)→
  (n:ℚ)^2*b<50*((m:ℚ)*b+(n/2-((p:ℚ)+q))*(x+y))→
  2*(q+b)<n→26*q<5*n→
  (n:ℚ)^2*p<50*((y:ℚ)*p+(n/2-((q:ℚ)+b))*(m+x))→
  221*n<400*(p+b)→2*n^2<79*x→
  (∀ i j k, i ≠ j→i ≠ k→j ≠ k→
    let a:=((C i).ncard:ℚ);let s r:=(n:ℚ)/2 - (C r).ncard
    (n:ℚ)^2*(a^3+(n-a)*s j*s k)<50*(e:ℚ)*a*s j*s k)→
  let t:=((n:ℚ)/2-b)/(n-((p:ℚ)+q+b))
  let j:ℚ:=(C (c v)).ncard;let k:ℚ:=(C o).ncard
  let D:=(e:ℚ)-(n:ℚ)^2/50*max (k/(n/2-j)) (j/(n/2-k))
  let K:=3*(n:ℚ)/10
  let M i:=N (g i).1
  let W:=K*b-(K-p)*(B∩N v).ncard-(K-q)*((B∩(M 1∩M 4)) \ N v).ncard
  let Y:=(B∩(M 1∩M 3))\N v
  let Z:=(B∩(M 2∩M 4))\N v
  (n:ℚ)^2<50*(t^2*((e:ℚ)-m-x-y)+t*(1-t)*(min D (W-(K-(d (g 2).1:ℚ))*Y.ncard-(K-(d (g 3).1:ℚ))*Z.ncard)-x-y))→False

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro sharpen residual V _ G _ c u v N R g o n e d E C P Q B p q b m x y
    ht huv hdu hlo hhi h4 hsmall hmax hdeg hind hroom hc13 hpair hERlo hERhi
    hcycle hinj hfilter hreplace hc0 hc1 hc2u hc2v hc3 hc4 hcut hlow hdis
    hcutBP hbudgetP hbudgetQ hanchor hqb hq26 hcutQBP hBigU hx79 hgap t j k D K W Y hproj
  classical
  let M i := N (g i).1
  let Y13 := (B ∩ (M 1 ∩ M 3)) \ N v
  let Y24 := (B ∩ (M 2 ∩ M 4)) \ N v
  let W' := W-(K-(d (g 2).1:ℚ))*Y13.ncard-(K-(d (g 3).1:ℚ))*Y24.ncard
  let S := ∑ z ∈ B.toFinite.toFinset, (d z:ℚ)
  have hbnd : S ≤ W' := sharpen V G c u v g hmax hdeg hreplace hfilter

  have omitAnchors : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (P Q B : Set V),
    let n := Fintype.card V
    let E (S : Set V) := ((G.induce S).edgeSet.ncard : ℚ)
    let p := (P.ncard:ℚ); let q := (Q.ncard:ℚ); let b := (B.ncard:ℚ)
    let t := ((n:ℚ)/2-b)/(n-(p+q+b))
    let D := ∑ z ∈ B.toFinite.toFinset, ((G.neighborSet z).ncard:ℚ)
    let m := E (P ∪ Q); let x := E (P ∪ B); let y := E (Q ∪ B)
    G.IsIndepSet P → G.IsIndepSet Q → G.IsIndepSet B →
    Disjoint P Q → Disjoint P B → Disjoint Q B →
    b < (n:ℚ)/2 → p+q < (n:ℚ)/2 →
    (∀ w : V → ℚ, (∀ z, 0 ≤ w z ∧ w z ≤ 1) → ((n/2:ℕ):ℚ) ≤ ∑ z, w z →
      (n:ℚ)^2 < 25*∑ a, ∑ z, if G.Adj a z then w a*w z else 0) →
    (n:ℚ)^2 < 50*(t^2*((G.edgeSet.ncard:ℚ)-m-x-y)+t*(1-t)*(D-x-y)) := by
    intro V _ G _ P Q B n E p q b t D m x y iP iQ iB dPQ dPB dQB hb hpq cut
    classical
    have cross_comm {V : Type} [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (A B : Finset V) :
      ∑ x ∈ A, #(B.filter (G.Adj x)) = ∑ x ∈ B, #(A.filter (G.Adj x)) := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [G.adj_comm]

    have cross_zero {V : Type} [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (A : Finset V) (hA : G.IsIndepSet (A : Set V)) :
      ∑ x ∈ A, #(A.filter (G.Adj x)) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun y hy hxy => hA hx hy hxy.ne hxy

    have weight_term {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (A B : Finset V) (s t : ℚ) :
      (∑ x : V, ∑ y : V, if G.Adj x y then
        (if x ∈ A then s else 0) * (if y ∈ B then t else 0) else 0) =
          ((∑ x ∈ A, #(B.filter (G.Adj x)) : ℕ) : ℚ) * s * t := by
      have step (x y : V) :
          (if G.Adj x y then (if x ∈ A then s else 0) * (if y ∈ B then t else 0) else 0) =
          (if x ∈ A then if y ∈ B then if G.Adj x y then s * t else 0 else 0 else 0) := by
        split_ifs <;> simp_all
      calc
        _ = ∑ x : V, if x ∈ A then ∑ y ∈ B, if G.Adj x y then s * t else 0 else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp_rw [step]
          by_cases hx : x ∈ A
          · simp only [hx, if_true]
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          · simp [hx]
        _ = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then s * t else 0 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = _ := by
          simp only [Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]

    have weighted_pair {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (A B : Finset V) (s t : ℚ) :
      let w := fun x => (if x ∈ A then s else 0) + (if x ∈ B then t else 0)
      (∑ x : V, ∑ y : V, if G.Adj x y then w x * w y else 0) =
        ((∑ x ∈ A, #(A.filter (G.Adj x)) : ℕ) : ℚ) * s ^ 2 +
          2 * ((∑ x ∈ A, #(B.filter (G.Adj x)) : ℕ) : ℚ) * s * t +
          ((∑ x ∈ B, #(B.filter (G.Adj x)) : ℕ) : ℚ) * t ^ 2 := by
      intro w
      dsimp only [w]
      simp_rw [add_mul, mul_add, ite_add_zero, Finset.sum_add_distrib, weight_term, cross_comm G B A]
      ring

    have cross_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (A B C : Finset V) (h : Disjoint A B) :
      ∑ x ∈ A ∪ B, #(C.filter (G.Adj x)) =
        ∑ x ∈ A, #(C.filter (G.Adj x)) + ∑ x ∈ B, #(C.filter (G.Adj x)) :=
      Finset.sum_union h

    have cross_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (A B C : Finset V) (h : Disjoint B C) :
      ∑ x ∈ A, #((B ∪ C).filter (G.Adj x)) =
        ∑ x ∈ A, #(B.filter (G.Adj x)) + ∑ x ∈ A, #(C.filter (G.Adj x)) := by
      rw [cross_comm G A, cross_union_left G B C A h, cross_comm G B A, cross_comm G C A]

    let F (T : Set V) := T.toFinite.toFinset
    have coeF (T : Set V) : (F T : Set V) = T := Set.Finite.coe_toFinset _
    have cardF (T : Set V) : (F T).card = T.ncard := by rw [← Set.ncard_coe_finset, coeF]
    let A := F P
    let C := F Q
    let I := F B
    let S := (A ∪ C) ∪ I
    let W := univ \ S
    have d_fin {T U : Set V} (h : Disjoint T U) : Disjoint (F T) (F U) := by
      rw [← Finset.disjoint_coe, coeF, coeF]; exact h
    have dAC : Disjoint A C := d_fin dPQ
    have dAI : Disjoint A I := d_fin dPB
    have dCI : Disjoint C I := d_fin dQB
    have dACI : Disjoint (A ∪ C) I := Finset.disjoint_union_left.mpr ⟨dAI, dCI⟩
    have dSW : Disjoint S W := Finset.disjoint_sdiff
    have dIW : Disjoint I W := dSW.mono_left Finset.subset_union_right
    have un : S ∪ W = univ := by ext z; by_cases h : z ∈ S <;> simp [W, h]
    have ha : (A.card:ℚ) = p := by
      change ((F P).card:ℚ) = (P.ncard:ℚ)
      rw [cardF]
    have hc : (C.card:ℚ) = q := by
      change ((F Q).card:ℚ) = (Q.ncard:ℚ)
      rw [cardF]
    have hi : (I.card:ℚ) = b := by
      change ((F B).card:ℚ) = (B.ncard:ℚ)
      rw [cardF]
    have hw : (W.card:ℚ) = n-(p+q+b) := by
      have hs : S.card + W.card = Fintype.card V := by
        rw [← Finset.card_union_of_disjoint dSW, un, Finset.card_univ]
      have hS : S.card = A.card + C.card + I.card := by
        rw [Finset.card_union_of_disjoint dACI, Finset.card_union_of_disjoint dAC]
      have h : (S.card:ℚ) + W.card = n := by exact_mod_cast hs
      have h' : (S.card:ℚ) = A.card+C.card+I.card := by exact_mod_cast hS
      linarith
    have hwpos : (0:ℚ) < W.card := by linarith
    have htw : t * W.card = (n:ℚ)/2-b := by
      dsimp only [t]
      rw [← hw, div_mul_cancel₀ _ hwpos.ne']
    have ht0 : 0 ≤ t := by
      exact div_nonneg (by linarith) (hw ▸ hwpos.le)
    have ht1 : t ≤ 1 := by
      apply (div_le_one (show 0 < (n:ℚ)-(p+q+b) from hw ▸ hwpos)).mpr
      linarith
    let w : V → ℚ := fun z => (if z ∈ I then 1 else 0) + (if z ∈ W then t else 0)
    have hbox (z : V) : 0 ≤ w z ∧ w z ≤ 1 := by
      by_cases hz : z ∈ I
      · have hz' : z ∉ W := fun hz' => Finset.disjoint_left.mp dIW hz hz'
        simp [w, hz, hz']
      · by_cases hz' : z ∈ W <;> simp [w, hz, hz', ht0, ht1]
    have hmass : ∑ z, w z = (n:ℚ)/2 := by
      simp [w, Finset.sum_add_distrib, hi, mul_comm (W.card:ℚ) t, htw]
    have hhalf : ((n/2:ℕ):ℚ) ≤ (n:ℚ)/2 := by
      have h : 2 * (n/2) ≤ n := by omega
      have h' : (2:ℚ) * ((n/2:ℕ):ℚ) ≤ n := by exact_mod_cast h
      linarith
    let L (T U : Finset V) : ℕ := ∑ z ∈ T, #(U.filter (G.Adj z))
    have lcomm (T U : Finset V) : L T U = L U T := cross_comm G T U
    have luL (T U Y : Finset V) (h : Disjoint T U) :
        L (T ∪ U) Y = L T Y + L U Y := cross_union_left G T U Y h
    have luR (T U Y : Finset V) (h : Disjoint U Y) :
        L T (U ∪ Y) = L T U + L T Y := cross_union_right G T U Y h
    have lA : L A A = 0 := cross_zero G A (by change G.IsIndepSet (F P : Set V); rwa [coeF])
    have lC : L C C = 0 := cross_zero G C (by change G.IsIndepSet (F Q : Set V); rwa [coeF])
    have lI : L I I = 0 := cross_zero G I (by change G.IsIndepSet (F B : Set V); rwa [coeF])
    have lE (T : Finset V) : L T T = 2*(G.induce (T : Set V)).edgeSet.ncard :=
      (two_mul_induce_edgeSet_ncard G T).symm
    have lpair (T U : Finset V) (h : Disjoint T U) (hT : L T T = 0) (hU : L U U = 0) :
        L T U = (G.induce ((T : Set V) ∪ (U : Set V))).edgeSet.ncard := by
      have he := lE (T ∪ U)
      rw [Finset.coe_union, luL _ _ _ h, luR _ _ _ h, luR _ _ _ h, hT, hU, lcomm U T] at he
      omega
    have lm : (L A C:ℚ) = m := by
      rw [lpair A C dAC lA lC]
      change ((G.induce ((F P : Set V) ∪ (F Q : Set V))).edgeSet.ncard:ℚ) = m
      rw [coeF, coeF]
    have lx : (L A I:ℚ) = x := by
      rw [lpair A I dAI lA lI]
      change ((G.induce ((F P : Set V) ∪ (F B : Set V))).edgeSet.ncard:ℚ) = x
      rw [coeF, coeF]
    have ly : (L C I:ℚ) = y := by
      rw [lpair C I dCI lC lI]
      change ((G.induce ((F Q : Set V) ∪ (F B : Set V))).edgeSet.ncard:ℚ) = y
      rw [coeF, coeF]
    have ll : L S S = 2*(L A C + L A I + L C I) := by
      dsimp only [S]
      simp only [luL _ _ _ dACI, luR _ _ _ dACI, luL _ _ _ dAC, luR _ _ _ dAC,
        lA, lC, lI, lcomm C A, lcomm I A, lcomm I C]
      omega
    have ld : (L I univ:ℚ) = D := by
      dsimp only [L, D, I, F]
      push_cast
      exact Finset.sum_congr rfl fun z _ => by rw [ncard_neighborSet_eq_card_filter G z]
    have ldu : L I univ = L A I + L C I + L I W := by
      rw [← un, luR _ _ _ dSW]
      dsimp only [S]
      rw [luR _ _ _ dACI, luR _ _ _ dAC, lI, add_zero, lcomm I A, lcomm I C]
    have lcross : (L I W:ℚ) = D-x-y := by
      have h : (L I univ:ℚ) = (L A I:ℚ)+(L C I:ℚ)+(L I W:ℚ) := by exact_mod_cast ldu
      linarith
    have lglobal : L univ univ = 2*G.edgeSet.ncard := by
      dsimp only [L]
      rw [two_mul_edgeSet_ncard G]
      exact Finset.sum_congr rfl fun z _ => (ncard_neighborSet_eq_card_filter G z).symm
    have lbudget : L W W + 2*L I W + 2*(L A C + L A I + L C I) ≤ 2*G.edgeSet.ncard := by
      rw [← lglobal, ← un, luL _ _ _ dSW, luR _ _ _ dSW, luR _ _ _ dSW, lcomm W S, ll]
      have h : L I W ≤ L S W := by
        dsimp only [S]
        rw [luL _ _ _ dACI]
        omega
      omega
    have lbudgetQ : (L W W:ℚ)+2*(L I W:ℚ) ≤ 2*((G.edgeSet.ncard:ℚ)-m-x-y) := by
      have h : (L W W:ℚ)+2*(L I W:ℚ)+2*((L A C:ℚ)+(L A I:ℚ)+(L C I:ℚ)) ≤
          2*(G.edgeSet.ncard:ℚ) := by exact_mod_cast lbudget
      linarith
    have hcut := cut w hbox (hmass ▸ hhalf)
    rw [weighted_pair G I W 1 t] at hcut
    change (n:ℚ)^2 < 25*((L I I:ℚ)*1^2+2*(L I W:ℚ)*1*t+(L W W:ℚ)*t^2) at hcut
    simp only [lI, Nat.cast_zero, zero_mul, zero_add, mul_one] at hcut
    have hbudget := mul_le_mul_of_nonneg_right lbudgetQ (sq_nonneg t)
    rw [lcross] at hcut hbudget
    nlinarith only [hcut, hbudget]
  have ip : G.IsIndepSet P := fun a ha z hz _ haz =>
    not_adj_of_cliqueFree_three ht ((show G.Adj u a from ha).symm) hz haz
  have iq : G.IsIndepSet Q := fun a ha z hz _ haz =>
    not_adj_of_cliqueFree_three ht ((show G.Adj (g 0).1 a from ha).symm) hz haz
  have ib : G.IsIndepSet B := fun _ ha _ hz _ haz => c.valid haz (ha.trans hz.symm)
  have dpb : Disjoint P B := Set.disjoint_left.mpr fun _ ha hb => c.valid ha hb.symm
  have dqb : Disjoint Q B := Set.disjoint_left.mpr fun _ ha hb => c.valid ha (hc0.trans hb.symm)
  have hb : (b:ℚ) < (n:ℚ)/2 := by
    have h : (8:ℚ)*b < 3*n := by exact_mod_cast hind B ib
    linarith
  have hpq : (p:ℚ)+q < (n:ℚ)/2 := by
    have h1 : (2:ℚ)*((p:ℚ)+d v) ≤ n := by exact_mod_cast hsmall
    have h2 : (p:ℚ) ≤ d v := by exact_mod_cast hdu
    have h3 : (26:ℚ)*q < 5*n := by exact_mod_cast hq26
    linarith only [h1,h2,h3]
  have hden : (0:ℚ) < n-((p:ℚ)+q+b) := by linarith only [hb,hpq]
  have ht0 : 0 < t := div_pos (sub_pos.mpr hb) hden
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith only [hpq])
  have hwc : (n:ℚ)^2 < 50*(t^2*((e:ℚ)-m-x-y)+t*(1-t)*(S-x-y)) :=
    omitAnchors V G P Q B ip iq ib hdis dpb dqb hb hpq hcut
  have hnew : (n:ℚ)^2 < 50*(t^2*((e:ℚ)-m-x-y)+t*(1-t)*(min D W'-x-y)) := by
    rcases le_total D W' with h | h
    · rw [min_eq_left h]
      have hold : min D (W-(n:ℚ)/20*Y.ncard) ≤ D := min_le_left _ _
      have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right (sub_le_sub_right hold x) y)
        (mul_nonneg ht0.le (sub_nonneg.mpr ht1))
      linarith only [hproj, hmul]
    · rw [min_eq_right h]
      have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right (sub_le_sub_right hbnd x) y)
        (mul_nonneg ht0.le (sub_nonneg.mpr ht1))
      linarith only [hwc,hmul]
  exact residual V G c u v g ht huv hdu hlo hhi h4 hsmall hmax hdeg hind hroom hc13 hpair
    hERlo hERhi hcycle hinj hfilter hreplace hc0 hc1 hc2u hc2v hc3 hc4 hcut hlow hdis
    hcutBP hbudgetP hbudgetQ hanchor hqb hq26 hcutQBP hBigU hx79 hgap hnew

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
