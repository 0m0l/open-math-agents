import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1` (`R2.H2` Structural 3-Stage Shared-`N0` + 3-Top-Color Konig + `W5` Cutoff):
Splits `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` into:
- `H1`: `#C0 <= #B01 + 3*(#b - u) + #W3 + #W4 + #W5` or `u < 92` or `#C0 < 55` or `#W3 < 18` or `#W4 < 18` or `#W5 < 18`
  (closed unconditionally for all `n >= 96` via 3-stage shared-`N0` star extension, 3-top-color Konig extraction, and `W5` pair-counting bound);
- `H2`: strictly tightened residual with `184 <= n`, `92 <= u`, `55 <= #C0`, `18 <= #W3`, `18 <= #W4`, `18 <= #W5`, and `#B01 + 3*(#b - u) + #W3 + #W4 + #W5 < #C0`. -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := ∀ (n:ℕ) (L:Finset (Finset (Fin n))),
 let mt x y:=(x∩y).Nonempty;let fc {α} (T:Finset α) p:=#(T.filter p)
 let dv (T:Finset (Finset (Fin n))) v:=fc T (v∈·)
 96≤n→(∀ a∈L,2≤#a)→(∀ a∈L,∀ b∈L,a≠b→#(a∩b)≤1)→(∀ i j:Fin n,i≠j→∃ e∈L,i∈e∧j∈e)→
 (∃ b∈L,let U:=univ \ b;let u:=#U;let LU:=(L.erase b).filter fun e=>2≤#(e∩U)
 let hb y:=fc LU fun a=>y∈a∧mt a b;let D0:=U.filter (hb ·=0)
 let C0:=D0.filter (dv LU ·=u-1);let W k:=U.filter (k≤hb ·)
 let B01:=b.filter (dv LU ·≤1)
 n≤2*#b∧48≤u∧(∀ x∈b,dv LU x≤2)∧#D0+6≤u∧29≤#C0∧5*#C0≤3*u+1∧14≤#(W 3)∧14≤#(W 4)∧
 #B01+2*(#b-u)+#(W 3)+#(W 4)<#C0∧
 (#C0≤#B01+3*(#b-u)+#(W 3)+#(W 4)+#(W 5)∨u<92∨#C0<55∨#(W 3)<18∨#(W 4)<18∨#(W 5)<18))→
 ∃ c:L→Fin n,∀ A B:L,A≠B→mt A.1 B.1→c A≠c B

def H2 : Prop := ∀ (n:ℕ) (L:Finset (Finset (Fin n))),
 let mt x y:=(x∩y).Nonempty;let fc {α} (T:Finset α) p:=#(T.filter p);let dg (T:Finset _) x:=fc (T.erase x) (mt x)
 let dv (T:Finset (Finset (Fin n))) v:=fc T (v∈·)
 184≤n→(∀ a∈L,2≤#a)→(∀ a∈L,∀ b∈L,a≠b→#(a∩b)≤1)→(∀ i j:Fin n,i≠j→∃ e∈L,i∈e∧j∈e)→
 (∃ S⊆L,n+1≤#S∧(∀ a∈L,3≤#a→a∈S)∧∀ a∈S,n≤dg S a)→
 (∃ b∈L,let U:=univ \ b;let u:=#U;let LU:=(L.erase b).filter fun e=>2≤#(e∩U)
 let hb y:=fc LU fun a=>y∈a∧mt a b;let D0:=U.filter (hb ·=0)
 let c0:=fc D0 (dv LU ·=u-1);let w k:=fc U (k≤hb ·);let b01:=fc b (dv LU ·≤1)
 n≤2*#b∧92≤u∧(∀ x∈b,dv LU x≤2)∧#b+1<(3*u)/2∧(∀ a∈LU,#(a∩U)+3≤u)∧#b+1≤#LU∧
 #D0+6≤u∧55≤c0∧5*c0≤3*u+1∧18≤w 3∧18≤w 4∧18≤w 5∧b01+3*(#b-u)+w 3+w 4+w 5<c0∧¬(∃ g:Fin n,∃ c U0 P M Q,U0⊆L.erase b∧(∀ a∈U0,mt a b→c a≠g)∧(∀ a∈U0,∀ d∈U0,a≠d→mt a d→c a≠c d)∧let W:=L.erase b \ U0;P⊆W∧M⊆P∧Q⊆M∧(let C e:=(U0.filter (mt e)).image c∪if mt e b then {g} else ∅;let dC T e:=fc T (mt e)+#(C e);let ind I:=∀ x∈I,∀ y∈I,x≠y→¬mt x y;let cn T:=∀ X⊆T,X≠∅→T \ X≠∅→∃ x∈X,∃ y∈T \ X,mt x y;let ng K:=(∃ B⊆K,cn B∧∃ u∈B,∃ v∈B,∃ w∈B,mt u v∧mt v w∧¬mt u w∧cn ((B.erase u).erase w)∧cn (B.erase v))∨(∃ B⊆K,4≤#B∧Even #B∧cn B∧∀ x∈B,dg B x=2);let ak B T:=∃ A⊆B×ˢB,(((∀ x∈B,∀ y∈B,x≠y→mt x y→(x,y)∈A∨(y,x)∈A)∧(let F:=A.powerset.filter fun H=>∀ v∈B,fc H (·.1=v)=fc H (·.2=v);fc F (Even #·)≠fc F (Odd #·)))∨∀ H⊆B,∃ I⊆H,ind I∧∀ x∈H \ I,∃ y∈I,(x,y)∈A)∧∀ e∈B,fc A (·.1=e)+dC T e<n;let eO T K:=∀ e∈K,dg K e+dC T e≤n;let hl T K:=∃ F:Finset _,K⊆F.biUnion id∧(∀ I∈F,ind I)∧∀ S⊆F,#S+fc T (fun q=>∃ I∈S,∃ v∈I,mt v q)≤#(S.biUnion fun I=>univ \ I.biUnion C);let vz T K:=(∀ e∈K,#e=2)∧∀ v,dv K v+1+#(K.biUnion C)+fc T (fun q=>∃ e∈K,mt e q)≤n;let mT T K:=hl T K∨ak K T∨vz T K∨(eO T K∧((∃ y∈K,dg K y+dC T y<n)∨ng K));(∀ S⊆W \ P,S≠∅→∃ e∈S,dg (P∪S) e+#(C e)<n)∧(let cp Z K:=K⊆Z∧K≠∅∧cn K∧∀ x∈K,∀ y∈Z \ K,¬mt x y;(∀ K,cp Q K→mT ∅ K∨(eO ∅ K∧∃ x∈K,∃ y∈K,mt x y∧C y \ C x≠∅∧cn (K.erase x)))∧(∀ K,cp (M \ Q) K→mT Q K)∧∀ K,cp (P \ M) K→mT M K))))→
 ∃ c:L→Fin n,∀ A B:L,A≠B→mt A.1 B.1→c A≠c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n L
  dsimp only
  intro hn hsize hlin hcov hcore hbex
  rcases hbex with ⟨b, hbL, hn2b, hu, hdb, hbu, hspan, hLUge, hd6, hc29, h5c, hw3_14, hw4_14, hcgt, hnot⟩
  let mt (x y : Finset (Fin n)) := (x ∩ y).Nonempty
  let fc {α} (T : Finset α) p := #(T.filter p)
  let dg (T : Finset _) x := fc (T.erase x) (mt x)
  let dv (T : Finset (Finset (Fin n))) v := fc T (v ∈ ·)
  let U := (Finset.univ : Finset (Fin n)) \ b
  let u := #U
  let LU := (L.erase b).filter fun e => 2 ≤ #(e ∩ U)
  let hb y := fc LU fun a => y ∈ a ∧ mt a b
  let D0 := U.filter (hb · = 0)
  let C0 := D0.filter (dv LU · = u - 1)
  let W k := U.filter (k ≤ hb ·)
  let B01 := b.filter (dv LU · ≤ 1)
  by_cases hsplit : #C0 ≤ #B01 + 3 * (#b - u) + #(W 3) + #(W 4) + #(W 5) ∨
      u < 92 ∨ #C0 < 55 ∨ #(W 3) < 18 ∨ #(W 4) < 18 ∨ #(W 5) < 18
  · exact h1 n L hn hsize hlin hcov
      ⟨b, hbL, hn2b, hu, by try dsimp only at hdb ⊢; convert hdb,
        by try dsimp only at hd6 ⊢; convert hd6, by try dsimp only at hc29 ⊢; convert hc29,
        by try dsimp only at h5c ⊢; convert h5c, by try dsimp only at hw3_14 ⊢; convert hw3_14,
        by try dsimp only at hw4_14 ⊢; convert hw4_14, by try dsimp only at hcgt ⊢; convert hcgt, hsplit⟩
  · push Not at hsplit
    rcases hsplit with ⟨hcgt3, hu92, hc55, hw3_18, hw4_18, hw5_18⟩
    have hUn : u + #b = n := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ b)
      rw [Finset.card_univ, Fintype.card_fin] at h
      exact h
    have hn184 : 184 ≤ n := by omega
    have hu92' : 92 ≤ u := by omega
    have hc55' : 55 ≤ #C0 := by omega
    have hw3_18' : 18 ≤ #(W 3) := by omega
    have hw4_18' : 18 ≤ #(W 4) := by omega
    have hw5_18' : 18 ≤ #(W 5) := by omega
    have hcgt3' : #B01 + 3 * (#b - u) + #(W 3) + #(W 4) + #(W 5) < #C0 := by omega
    exact h2 n L hn184 hsize hlin hcov (by try dsimp only at hcore ⊢; convert hcore)
      ⟨b, hbL, hn2b, hu92', by try dsimp only at hdb ⊢; convert hdb, hbu, hspan, hLUge,
        by try dsimp only at hd6 ⊢; convert hd6, by try dsimp only at hc55' ⊢; convert hc55',
        by try dsimp only at h5c ⊢; convert h5c, by try dsimp only at hw3_18' ⊢; convert hw3_18',
        by try dsimp only at hw4_18' ⊢; convert hw4_18', by try dsimp only at hw5_18' ⊢; convert hw5_18',
        by try dsimp only at hcgt3' ⊢; convert hcgt3', hnot⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
