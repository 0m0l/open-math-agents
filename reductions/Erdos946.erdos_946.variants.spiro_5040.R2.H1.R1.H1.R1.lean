import OMAReductions.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1
import Mathlib

namespace OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H1_R1

open Finset Real
open scoped ArithmeticFunction.vonMangoldt
open OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1 (cr ef)

/-- Pólya–Vinogradov for a primitive character: every interval sum is below √q·log q. -/
def H1 : Prop := ∀{q:ℕ},1<q→∀χ:DirichletCharacter ℂ q,χ.IsPrimitive→∀a b:ℕ,‖∑h∈Icc a b,χ h‖<√q*log q

/-- CIS imply: Truncated explicit formula for the twisted Chebyshev sum. -/
def H2 : Prop := (∀{q:ℕ},1<q→∀χ:DirichletCharacter ℂ q,χ.IsPrimitive→∀a b:ℕ,‖∑h∈Icc a b,χ h‖<√q*log q)→(∃K:ℕ,1≤K∧∀(q:ℕ)[NeZero q](χ:DirichletCharacter ℂ q)(T:ℝ),2≤T→∀x:ℕ,4≤x→T≤x→‖∑n∈Icc 1 x,χ n*Λ n-((if χ=1 then ((x:ℝ):ℂ) else 0)-∑ρ∈(ef χ (0-|T| *Complex.I) (1+|T| *Complex.I)).toFinset with χ.LFunction ρ=0∧0<ρ.re∧ρ.re<1,(analyticOrderNatAt χ.LFunction ρ:ℂ)*dslope (fun s=>Complex.exp (s*log x)) 0 ρ)‖≤K*(x*log (x*q)^2/T))

theorem main : H1 → H2 → OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1.H1 := by
  unfold H1 H2 OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1.H1
  exact fun c e=>⟨c,e c⟩

end OMA.R_Erdos946_erdos_946_variants_spiro_5040_R2_H1_R1_H1_R1
