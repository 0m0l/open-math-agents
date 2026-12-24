import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Reduction `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1` (`R2.H2` `n ≥ 42` cutoff leaf Wave 18):
Splits `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H3.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` on Per-Component Misra-Gries Vizing Edge Coloring (`vz T K`) + 12-Color Extended Precoloring
outside `LU` + Exact-`c` Peeling + Bidir Q-Deficit Unbounded Hall SDR + Local AT + Full ERT. -/

open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- H1: `R2.H2` `n ≥ 42` regime closed by Per-Component Vizing + 12-Color Ext-`LU` + Bidir Hall SDR + Local AT + Full ERT. -/
def H1 : Prop := ∀ (n:ℕ) (L:Finset (Finset (Fin n))),
  42≤n →
  (∃ b∈L, let mt x y:=(x∩y).Nonempty; let fc {α} (T:Finset α) p:=#(T.filter p); let dg (T:Finset _) x:=fc (T.erase x) (mt x)
    let dv (T:Finset (Finset (Fin n))) v:=fc T (v∈·); let U:=univ \ b; let LU:=(L.erase b).filter fun e=>2≤#(e∩U)
    ∃ (g:Fin n) (c:_→Fin n) (U0 P Q:Finset _),U0⊆L.erase b∧#((U0 \ LU).image c)≤12∧(∀ a∈U0,mt a b→c a≠g)∧(∀ a∈U0,∀ d∈U0,a≠d→mt a d→c a≠c d)∧let W:=L.erase b \ U0;P⊆W∧Q⊆P∧(let C e:=(U0.filter (mt e)).image c∪if mt e b then {g} else ∅;let R:=P \ Q;let cn T:=∀ X⊆T,X≠∅→T \ X≠∅→∃ x∈X,∃ y∈T \ X,mt x y;let ng K:=(∃ B⊆K,cn B∧∃ u∈B,∃ v∈B,∃ w∈B,mt u v∧mt v w∧¬mt u w∧cn ((B.erase u).erase w)∧cn (B.erase v))∨(∃ B⊆K,4≤#B∧Even #B∧cn B∧∀ x∈B,dg B x=2);let sl T K:=∃ y∈K,dg K y+fc T (mt y)+#(C y)<n;let aT B T:=∃ A⊆B×ˢB,(∀ x∈B,∀ y∈B,x≠y→mt x y→(x,y)∈A∨(y,x)∈A)∧(let F:=A.powerset.filter fun H=>∀ v∈B,fc H (·.1=v)=fc H (·.2=v);fc F (Even #·)≠fc F (Odd #·))∧∀ e∈B,fc A (·.1=e)+fc T (mt e)+#(C e)<n;let eO T K:=∀ e∈K,dg K e+fc T (mt e)+#(C e)≤n;let hl T K:=∃ F:Finset _,K⊆F.biUnion id∧(∀ I∈F,∀ x∈I,∀ y∈I,x≠y→¬mt x y)∧∀ S⊆F,#S+fc T (fun q=>∃ I∈S,∃ v∈I,mt v q)≤#(S.biUnion fun I=>univ \ I.biUnion C);let vz T K:=(∀ e∈K,#e=2)∧∀ v,dv K v+1+#(K.biUnion C)+fc T (fun q=>∃ e∈K,mt e q)≤n;(∀ S⊆W \ P,S≠∅→∃ e∈S,dg (P∪S) e+#(C e)<n)∧(let cp K:=K⊆R∧K≠∅∧cn K∧∀ x∈K,∀ y∈R \ K,¬mt x y;(aT Q ∅∧∀ K,cp K→hl Q K∨aT K Q∨vz Q K∨(eO Q K∧(sl Q K∨ng K)))∨((∀ K,cp K→hl ∅ K∨aT K ∅∨vz ∅ K∨(eO ∅ K∧(sl ∅ K∨ng K∨∃ x∈K,∃ y∈K,mt x y∧C y \ C x≠∅∧cn (K.erase x))))∧aT Q R)))) →
  ∃ c:L→Fin n, ∀ A B:L, A≠B → (A.1∩B.1).Nonempty → c A≠c B

/-- H2: `R2.H2` `n ≥ 42` residual failing Per-Component Vizing + 12-Color Ext-`LU` + Bidir Hall SDR + Local AT + Full ERT. -/
def H2 : Prop := ∀ (n:ℕ) (L:Finset (Finset (Fin n))),
 let mt x y:=(x∩y).Nonempty;let fc {α} (T:Finset α) p:=#(T.filter p);let dg (T:Finset _) x:=fc (T.erase x) (mt x)
 let dv (T:Finset (Finset (Fin n))) v:=fc T (v∈·)
 42≤n→(∀ a∈L,2≤#a)→(∀ a∈L,∀ b∈L,a≠b→#(a∩b)≤1)→(∀ i j:Fin n,i≠j→∃ e∈L,i∈e∧j∈e)→
 (∃ S⊆L,n+1≤#S∧(∀ a∈L,3≤#a→a∈S)∧∀ a∈S,n≤dg S a)→
 (∃ b∈L,let U:=univ \ b;let u:=#U;let LU:=(L.erase b).filter fun e=>2≤#(e∩U)
 let hb y:=fc LU fun a=>y∈a∧mt a b;let D0:=U.filter fun y=>hb y=0
 let C0:=D0.filter fun y=>dv LU y=u-1;let W3:=U.filter fun y=>3≤hb y
 let B01:=b.filter fun x=>dv LU x≤1
 n≤2*#b∧21≤u∧(∀ x∈b,dv LU x≤2)∧#b+1<(3*u)/2∧(∀ a∈LU,#(a∩U)+3≤u)∧#b+1≤#LU∧
 #D0+6≤u∧11≤#C0∧5*#C0≤3*u+1∧10≤#W3∧#B01+(#b-u)+#W3<#C0∧¬(∃ (g:Fin n) (c:_→Fin n) (U0 P Q:Finset _),U0⊆L.erase b∧#((U0 \ LU).image c)≤12∧(∀ a∈U0,mt a b→c a≠g)∧(∀ a∈U0,∀ d∈U0,a≠d→mt a d→c a≠c d)∧let W:=L.erase b \ U0;P⊆W∧Q⊆P∧(let C e:=(U0.filter (mt e)).image c∪if mt e b then {g} else ∅;let R:=P \ Q;let cn T:=∀ X⊆T,X≠∅→T \ X≠∅→∃ x∈X,∃ y∈T \ X,mt x y;let ng K:=(∃ B⊆K,cn B∧∃ u∈B,∃ v∈B,∃ w∈B,mt u v∧mt v w∧¬mt u w∧cn ((B.erase u).erase w)∧cn (B.erase v))∨(∃ B⊆K,4≤#B∧Even #B∧cn B∧∀ x∈B,dg B x=2);let sl T K:=∃ y∈K,dg K y+fc T (mt y)+#(C y)<n;let aT B T:=∃ A⊆B×ˢB,(∀ x∈B,∀ y∈B,x≠y→mt x y→(x,y)∈A∨(y,x)∈A)∧(let F:=A.powerset.filter fun H=>∀ v∈B,fc H (·.1=v)=fc H (·.2=v);fc F (Even #·)≠fc F (Odd #·))∧∀ e∈B,fc A (·.1=e)+fc T (mt e)+#(C e)<n;let eO T K:=∀ e∈K,dg K e+fc T (mt e)+#(C e)≤n;let hl T K:=∃ F:Finset _,K⊆F.biUnion id∧(∀ I∈F,∀ x∈I,∀ y∈I,x≠y→¬mt x y)∧∀ S⊆F,#S+fc T (fun q=>∃ I∈S,∃ v∈I,mt v q)≤#(S.biUnion fun I=>univ \ I.biUnion C);let vz T K:=(∀ e∈K,#e=2)∧∀ v,dv K v+1+#(K.biUnion C)+fc T (fun q=>∃ e∈K,mt e q)≤n;(∀ S⊆W \ P,S≠∅→∃ e∈S,dg (P∪S) e+#(C e)<n)∧(let cp K:=K⊆R∧K≠∅∧cn K∧∀ x∈K,∀ y∈R \ K,¬mt x y;(aT Q ∅∧∀ K,cp K→hl Q K∨aT K Q∨vz Q K∨(eO Q K∧(sl Q K∨ng K)))∨((∀ K,cp K→hl ∅ K∨aT K ∅∨vz ∅ K∨(eO ∅ K∧(sl ∅ K∨ng K∨∃ x∈K,∃ y∈K,mt x y∧C y \ C x≠∅∧cn (K.erase x))))∧aT Q R)))))→
 ∃ c:L→Fin n,∀ A B:L,A≠B→mt A.1 B.1→c A≠c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n L
  dsimp only
  intro hn hsize hlin hcov hcore hbex
  rcases hbex with ⟨b, hbL, hn2b, hu, hdb, hbu, hspan, hLUge, hd6, hc11, h5c, hw10, hcgt, _⟩
  let mt (x y : Finset (Fin n)) := (x ∩ y).Nonempty
  let fc {α} (T : Finset α) p := #(T.filter p)
  let dg (T : Finset _) x := fc (T.erase x) (mt x)
  let dv (T : Finset (Finset (Fin n))) v := fc T (v ∈ ·)
  let U := univ \ b; let LU := (L.erase b).filter fun e => 2 ≤ #(e ∩ U)
  by_cases hcond : ∃ (g:Fin n) (c:_→Fin n) (U0 P Q:Finset _),U0⊆L.erase b∧#((U0 \ LU).image c)≤12∧(∀ a∈U0,mt a b→c a≠g)∧(∀ a∈U0,∀ d∈U0,a≠d→mt a d→c a≠c d)∧let W:=L.erase b \ U0;P⊆W∧Q⊆P∧(let C e:=(U0.filter (mt e)).image c∪if mt e b then {g} else ∅;let R:=P \ Q;let cn T:=∀ X⊆T,X≠∅→T \ X≠∅→∃ x∈X,∃ y∈T \ X,mt x y;let ng K:=(∃ B⊆K,cn B∧∃ u∈B,∃ v∈B,∃ w∈B,mt u v∧mt v w∧¬mt u w∧cn ((B.erase u).erase w)∧cn (B.erase v))∨(∃ B⊆K,4≤#B∧Even #B∧cn B∧∀ x∈B,dg B x=2);let sl T K:=∃ y∈K,dg K y+fc T (mt y)+#(C y)<n;let aT B T:=∃ A⊆B×ˢB,(∀ x∈B,∀ y∈B,x≠y→mt x y→(x,y)∈A∨(y,x)∈A)∧(let F:=A.powerset.filter fun H=>∀ v∈B,fc H (·.1=v)=fc H (·.2=v);fc F (Even #·)≠fc F (Odd #·))∧∀ e∈B,fc A (·.1=e)+fc T (mt e)+#(C e)<n;let eO T K:=∀ e∈K,dg K e+fc T (mt e)+#(C e)≤n;let hl T K:=∃ F:Finset _,K⊆F.biUnion id∧(∀ I∈F,∀ x∈I,∀ y∈I,x≠y→¬mt x y)∧∀ S⊆F,#S+fc T (fun q=>∃ I∈S,∃ v∈I,mt v q)≤#(S.biUnion fun I=>univ \ I.biUnion C);let vz T K:=(∀ e∈K,#e=2)∧∀ v,dv K v+1+#(K.biUnion C)+fc T (fun q=>∃ e∈K,mt e q)≤n;(∀ S⊆W \ P,S≠∅→∃ e∈S,dg (P∪S) e+#(C e)<n)∧(let cp K:=K⊆R∧K≠∅∧cn K∧∀ x∈K,∀ y∈R \ K,¬mt x y;(aT Q ∅∧∀ K,cp K→hl Q K∨aT K Q∨vz Q K∨(eO Q K∧(sl Q K∨ng K)))∨((∀ K,cp K→hl ∅ K∨aT K ∅∨vz ∅ K∨(eO ∅ K∧(sl ∅ K∨ng K∨∃ x∈K,∃ y∈K,mt x y∧C y \ C x≠∅∧cn (K.erase x))))∧aT Q R)))
  · exact h1 n L hn ⟨b, hbL, hcond⟩
  · exact h2 n L hn hsize hlin hcov (by try dsimp only at hcore ⊢; convert hcore)
      ⟨b, hbL, hn2b, hu, by try dsimp only at hdb ⊢; convert hdb, hbu, hspan, hLUge,
        by try dsimp only at hd6 ⊢; convert hd6, by try dsimp only at hc11 ⊢; convert hc11,
        by try dsimp only at h5c ⊢; convert h5c, by try dsimp only at hw10 ⊢; convert hw10,
        by try dsimp only at hcgt ⊢; convert hcgt, hcond⟩

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
