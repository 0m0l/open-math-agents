import OMAReductions.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1
import Mathlib

namespace OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H3_R1

open Finset Real
open scoped ArithmeticFunction.vonMangoldt
open OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1 (cr ef)

/-- EF + CIS imply: Prime number theorem in short affine slices p·r ∈ (kN+c-1, 2kN+c-1]. -/
def H1 : Prop := (∃K:ℕ,1≤K∧∀(q:ℕ)[NeZero q](χ:DirichletCharacter ℂ q)(T:ℝ),2≤T→∀x:ℕ,4≤x→T≤x→‖∑n∈Icc 1 x,χ n*Λ n-((if χ=1 then ((x:ℝ):ℂ) else 0)-∑ρ∈(ef χ (0-|T| *Complex.I) (1+|T| *Complex.I)).toFinset with χ.LFunction ρ=0∧0<ρ.re∧ρ.re<1,(analyticOrderNatAt χ.LFunction ρ:ℂ)*dslope (fun s=>Complex.exp (s*log x)) 0 ρ)‖≤K*(x*log (x*q)^2/T))→(∀{q:ℕ},1<q→∀χ:DirichletCharacter ℂ q,χ.IsPrimitive→∀a b:ℕ,‖∑h∈Icc a b,χ h‖<√q*log q)→(∀k c:ℕ,1≤k→1≤c→∀ε:ℝ,0<ε→∃Y:ℝ,2≤Y∧∀N p L U:ℕ,1≤N→0<p→Y≤N/p→p*L≤k*N+c-1→k*(2*N)+c-1≤p*U→|(#{r∈filter Nat.Prime (Ioc L U)|k*N+c-1<p*r∧p*r≤k*(2*N)+c-1}:ℝ)-k*(N/p)/log (N/p)|≤ε*(N/p/log (N/p)))

/-- BV imply: Bombieri–Vinogradov type bound for the products p·r, p ∈ P, r prime in (L, L²]. -/
def H2 : Prop := (∀A:ℝ,0≤A→∃C:ℝ,0≤C∧∃X0:ℕ,4≤X0∧∀x:ℕ,X0≤x→∀Q:ℕ,Q≤√x/log x^(A+5)→∑q∈Icc 1 Q,(if h:0<q then sup' _ (cr h) fun a=>|(#{n∈range (x+1)|n.Prime∧n%q=a%q}:ℝ)-x.primeCounting/q.totient| else 0)≤C*x/log x^A)→(∀a:ℕ,∀η θ:ℝ,0<η→0<θ→θ<1→∃C:ℝ,0≤C∧∃L0:ℕ,16≤L0∧∀L:ℕ,L0≤L→∀P:Finset ℕ,(∀p∈P,p.Prime)→(∀p∈P,p≤L)→(∀p∈P,(L:ℝ)^η<p)→let Q:=⌊(L:ℝ)^θ⌋₊;let f:=fun z=>image (fun pq:ℕ×ℕ=>pq.1*pq.2) {pq∈P×ˢfilter Nat.Prime (Ioc L (L^2))|pq.1*pq.2≤z};∀X:ℕ→ℕ,(∀q,0<q→q≤Q→X q∈Icc 1 (L^2))→∀r:ℕ→ℕ,(∀q,0<q→q≤Q→(r q).Coprime q)→∑q∈Ioc 0 Q,|(#{n∈f (X q)|n≡r q[MOD q]}:ℝ)-#(f (X q))/q.totient|≤C*L^2/log L^a)

theorem main : H1 → H2 → OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1.H3 := by
  unfold H1 H2 OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1.H3
  exact fun l a c e b=>⟨l e c,a b⟩

end OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H3_R1
