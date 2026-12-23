import OMAReductions.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1
import Mathlib

namespace OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H4_R1

open Finset Real
open scoped ArithmeticFunction.vonMangoldt
open OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1 (cr ef)

/-- The squarefree, coprime-to-M sum of 1/φ(n) up to Q is φ(M)/M·log Q up to a uniform error. -/
def H1 : Prop := ∃K:ℝ,0<K∧∀M Q:ℕ,0<M→|(∑n∈Icc 1 Q,if Squarefree n∧n.Coprime M then 1/(n.totient:ℝ) else 0)-M.totient/M*log Q|≤10*(M.totient/M)*(K+∑p∈M.primeFactors,log p/p+log 2)

/-- SL + BV + SAS + UCM imply: The admissible-triplet statement H1 of the parent reduction. -/
def H2 : Prop := (∀k c:ℕ,1≤k→1≤c→∀ε:ℝ,0<ε→∃Y:ℝ,2≤Y∧∀N p L U:ℕ,1≤N→0<p→Y≤N/p→p*L≤k*N+c-1→k*(2*N)+c-1≤p*U→|(#{r∈filter Nat.Prime (Ioc L U)|k*N+c-1<p*r∧p*r≤k*(2*N)+c-1}:ℝ)-k*(N/p)/log (N/p)|≤ε*(N/p/log (N/p)))→(∀A:ℝ,0≤A→∃C:ℝ,0≤C∧∃X0:ℕ,4≤X0∧∀x:ℕ,X0≤x→∀Q:ℕ,Q≤√x/log x^(A+5)→∑q∈Icc 1 Q,(if h:0<q then sup' _ (cr h) fun a=>|(#{n∈range (x+1)|n.Prime∧n%q=a%q}:ℝ)-x.primeCounting/q.totient| else 0)≤C*x/log x^A)→(∀a:ℕ,∀η θ:ℝ,0<η→0<θ→θ<1→∃C:ℝ,0≤C∧∃L0:ℕ,16≤L0∧∀L:ℕ,L0≤L→∀P:Finset ℕ,(∀p∈P,p.Prime)→(∀p∈P,p≤L)→(∀p∈P,(L:ℝ)^η<p)→let Q:=⌊(L:ℝ)^θ⌋₊;let f:=fun z=>image (fun pq:ℕ×ℕ=>pq.1*pq.2) {pq∈P×ˢfilter Nat.Prime (Ioc L (L^2))|pq.1*pq.2≤z};∀X:ℕ→ℕ,(∀q,0<q→q≤Q→X q∈Icc 1 (L^2))→∀r:ℕ→ℕ,(∀q,0<q→q≤Q→(r q).Coprime q)→∑q∈Ioc 0 Q,|(#{n∈f (X q)|n≡r q[MOD q]}:ℝ)-#(f (X q))/q.totient|≤C*L^2/log L^a)→(∃K:ℝ,0<K∧∀M Q:ℕ,0<M→|(∑n∈Icc 1 Q,if Squarefree n∧n.Coprime M then 1/(n.totient:ℝ) else 0)-M.totient/M*log Q|≤10*(M.totient/M)*(K+∑p∈M.primeFactors,log p/p+log 2))→∀b:Fin 3→ℕ,(∀i,0<b i)→Function.Injective b→(∀p:ℕ,p.Prime→∃t:ℕ,∀i,¬p∣t+b i)→∃i j:Fin 3,i<j∧{t:ℕ|(∃p q:ℕ,p.Prime∧q.Prime∧p≠q∧2<p∧2<q∧t+b i=p*q)∧∃p q:ℕ,p.Prime∧q.Prime∧p≠q∧2<p∧2<q∧t+b j=p*q}.Infinite

theorem main : H1 → H2 → OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1.H4 := by
  unfold H1 H2 OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1.H4
  exact fun u t l b a=>t l b a u

end OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H4_R1
