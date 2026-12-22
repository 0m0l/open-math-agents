import OMAReductions.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1
import Mathlib

namespace OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H2_R1

open Finset Real
open scoped ArithmeticFunction.vonMangoldt
open OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1 (cr ef)

/-- CIS imply: Siegel: a real nonprincipal character has no real zero above 1 - c(ε)·q^(-ε). -/
def H1 : Prop := (∀{q:ℕ},1<q→∀χ:DirichletCharacter ℂ q,χ.IsPrimitive→∀a b:ℕ,‖∑h∈Icc a b,χ h‖<√q*log q)→(∀ε:ℝ,0<ε→∃c:ℝ,0<c∧∀(q:ℕ)[NeZero q](χ:DirichletCharacter ℂ q),χ≠1→χ^2=1→∀σ:ℝ,1-c*q^(-ε)<σ→χ.LFunction σ≠0)

/-- EF + SG + CIS imply: Siegel–Walfisz for the twisted Chebyshev sum of a nonprincipal character. -/
def H2 : Prop := (∃K:ℕ,1≤K∧∀(q:ℕ)[NeZero q](χ:DirichletCharacter ℂ q)(T:ℝ),2≤T→∀x:ℕ,4≤x→T≤x→‖∑n∈Icc 1 x,χ n*Λ n-((if χ=1 then ((x:ℝ):ℂ) else 0)-∑ρ∈(ef χ (0-|T| *Complex.I) (1+|T| *Complex.I)).toFinset with χ.LFunction ρ=0∧0<ρ.re∧ρ.re<1,(analyticOrderNatAt χ.LFunction ρ:ℂ)*dslope (fun s=>Complex.exp (s*log x)) 0 ρ)‖≤K*(x*log (x*q)^2/T))→(∀ε:ℝ,0<ε→∃c:ℝ,0<c∧∀(q:ℕ)[NeZero q](χ:DirichletCharacter ℂ q),χ≠1→χ^2=1→∀σ:ℝ,1-c*q^(-ε)<σ→χ.LFunction σ≠0)→(∀{q:ℕ},1<q→∀χ:DirichletCharacter ℂ q,χ.IsPrimitive→∀a b:ℕ,‖∑h∈Icc a b,χ h‖<√q*log q)→(∀D:ℝ,0<D→∃C c:ℝ,0<C∧0<c∧∃X0:ℕ,4≤X0∧∀x:ℕ,X0≤x→∀(q:ℕ)[NeZero q](χ:DirichletCharacter ℂ q),χ≠1→q≤log x^D→‖∑n∈Icc 1 x,χ n*Λ n‖≤C*(x*exp (-c*√(log x))))

/-- CIS imply: Large-sieve mean value of primitive twisted Chebyshev maxima (equation (1.1) of the source), given ψ(z) ≤ A·z. -/
def H3 : Prop := (∀{q:ℕ},1<q→∀χ:DirichletCharacter ℂ q,χ.IsPrimitive→∀a b:ℕ,‖∑h∈Icc a b,χ h‖<√q*log q)→(∀{A t:ℝ},1≤A→(∀z:ℝ,0≤z→Chebyshev.psi z≤A*z)→∀{x:ℕ},4≤x→0≤t→t≤√x→let c:=2/π*(2+log (log 2/log (4/3)))/log 2;(∑q∈Icc 0 ⌊t⌋₊,(q:ℝ)/q.totient*haveI:=Fintype.ofFinite {ψ:DirichletCharacter ℂ q//ψ.IsPrimitive};∑ψ:{ψ:DirichletCharacter ℂ q//ψ.IsPrimitive},if hx:2≤x then sup' (Icc 2 x) (nonempty_Icc.2 hx) fun y=>‖∑n∈Icc 1 y,ψ.1 n*Λ n‖ else 0)≤ max A (max (c/log 2) (2*√2*√A*c/√3/log 2))*(2*(4/3)*√(4/3)*(1/3+3/(2*log 2)))*(4*x+2*√x*t^2+6*((x:ℝ)^(1/3:ℝ))^2*(t*√t)+5*(√x*(x:ℝ)^(1/3:ℝ))*t)*(log x^3*√(log x)))

/-- SW + RMV imply: Bombieri–Vinogradov with a power-of-log saving, for every cutoff Q ≤ √x/log^(A+5) x. -/
def H4 : Prop := (∀D:ℝ,0<D→∃C c:ℝ,0<C∧0<c∧∃X0:ℕ,4≤X0∧∀x:ℕ,X0≤x→∀(q:ℕ)[NeZero q](χ:DirichletCharacter ℂ q),χ≠1→q≤log x^D→‖∑n∈Icc 1 x,χ n*Λ n‖≤C*(x*exp (-c*√(log x))))→(∀{A t:ℝ},1≤A→(∀z:ℝ,0≤z→Chebyshev.psi z≤A*z)→∀{x:ℕ},4≤x→0≤t→t≤√x→let c:=2/π*(2+log (log 2/log (4/3)))/log 2;(∑q∈Icc 0 ⌊t⌋₊,(q:ℝ)/q.totient*haveI:=Fintype.ofFinite {ψ:DirichletCharacter ℂ q//ψ.IsPrimitive};∑ψ:{ψ:DirichletCharacter ℂ q//ψ.IsPrimitive},if hx:2≤x then sup' (Icc 2 x) (nonempty_Icc.2 hx) fun y=>‖∑n∈Icc 1 y,ψ.1 n*Λ n‖ else 0)≤ max A (max (c/log 2) (2*√2*√A*c/√3/log 2))*(2*(4/3)*√(4/3)*(1/3+3/(2*log 2)))*(4*x+2*√x*t^2+6*((x:ℝ)^(1/3:ℝ))^2*(t*√t)+5*(√x*(x:ℝ)^(1/3:ℝ))*t)*(log x^3*√(log x)))→(∀A:ℝ,0≤A→∃C:ℝ,0≤C∧∃X0:ℕ,4≤X0∧∀x:ℕ,X0≤x→∀Q:ℕ,Q≤√x/log x^(A+5)→∑q∈Icc 1 Q,(if h:0<q then sup' _ (cr h) fun a=>|(#{n∈range (x+1)|n.Prime∧n%q=a%q}:ℝ)-x.primeCounting/q.totient| else 0)≤C*x/log x^A)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1.H2 := by
  unfold H1 H2 H3 H4 OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1.H2
  exact fun g w r b c e=>b (w e (g c) c) (r c)

end OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H2_R1
