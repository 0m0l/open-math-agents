import OMAReductions.R_mo_507347_R1_H2_R1
import Mathlib

/-! # The real Euler primitive for Gaussian Hermite moments
Work with the plain (unintegrated) signed Gaussian moment series S. Its
coefficients do not contain the factor 1/(n+1) present in the original problem.
The first obligation isolates the analytic identification and the explicit
one-radius lower margin and the exact convergent value at half radius. The remaining obligations involve only S and a scalar
initial-value problem beyond the radius. They do not refer to an analytic
continuation of the original series. The low ranges reflect different
certificates: individual lobes (3–14), finite root windows (15–76), and the
uniform tail with grouped Jacobi enclosures (all higher degrees).
-/

open MeasureTheory ProbabilityTheory Set
namespace OMA.R_mo_507347_R1_H2_R1_H2_R2

def H1 : Prop :=
  ∀ k:ℕ,3≤k→∀ F:ℝ→ℝ, AnalyticOnNhd ℝ F (Ici 0)→
  (∀ t:ℝ,0≤t→Summable (fun n=>OMA.S_mo_507347.term k n t)→F t=1+2*(k:ℝ)*∑' n:ℕ,OMA.S_mo_507347.term k n t)→
  let R:ℝ:=Real.sqrt ((2*k).factorial:ℝ)/(2:ℝ)^k
  (∀ t:ℝ,0≤t→t≤R→0≤F t) ∧ F (R/2)=1+2*(k:ℝ)*∑' n:ℕ,OMA.S_mo_507347.term k n (R/2) ∧ 1-2*Real.sqrt (k:ℝ)*Real.exp (-((k:ℝ)-1/2))≤F R ∧
  ∃ S:ℝ→ℝ, AnalyticOnNhd ℝ S (Ici 0) ∧
    (∀ t:ℝ,0<t→t<R/2→S t=(∑' j:ℕ, ((-1:ℂ)^j*(((∫ x:ℝ,(OMA.S_mo_507347.H (2*k) x)^j ∂(gaussianReal 0 1)):ℝ):ℂ)/((k*j).factorial:ℂ))*(t:ℂ)^j).re) ∧
    ∀ y:ℝ,0<y→HasDerivAt (fun x:ℝ=>F (R*x)/x) ((2*(k:ℝ)*(S (R*y)-1)-1)/y^2) y

def H2 : Prop :=
  ∀ k:ℕ,3≤k→k≤14→
  let R:ℝ:=Real.sqrt ((2*k).factorial:ℝ)/(2:ℝ)^k
  ∀ S:ℝ→ℝ, AnalyticOnNhd ℝ S (Ici 0)→(∀ t:ℝ,0<t→t<R/2→S t=(∑' j:ℕ, ((-1:ℂ)^j*(((∫ x:ℝ,(OMA.S_mo_507347.H (2*k) x)^j ∂(gaussianReal 0 1)):ℝ):ℂ)/((k*j).factorial:ℂ))*(t:ℂ)^j).re)→
  ∀ f:ℝ→ℝ, 1-2*Real.sqrt (k:ℝ)*Real.exp (-((k:ℝ)-1/2))≤f 1→f (1/2)=1+2*(k:ℝ)*∑' n:ℕ,OMA.S_mo_507347.term k n (R/2)→
    (∀ y:ℝ,0<y→HasDerivAt (fun x:ℝ=>f x/x) ((2*(k:ℝ)*(S (R*y)-1)-1)/y^2) y)→
    ∀ y:ℝ,1≤y→0≤f y

def H3 : Prop :=
  ∀ k:ℕ,15≤k→k≤76→
  let R:ℝ:=Real.sqrt ((2*k).factorial:ℝ)/(2:ℝ)^k
  ∀ S:ℝ→ℝ, AnalyticOnNhd ℝ S (Ici 0)→(∀ t:ℝ,0<t→t<R/2→S t=(∑' j:ℕ, ((-1:ℂ)^j*(((∫ x:ℝ,(OMA.S_mo_507347.H (2*k) x)^j ∂(gaussianReal 0 1)):ℝ):ℂ)/((k*j).factorial:ℂ))*(t:ℂ)^j).re)→
  ∀ f:ℝ→ℝ, 1-2*Real.sqrt (k:ℝ)*Real.exp (-((k:ℝ)-1/2))≤f 1→f (1/2)=1+2*(k:ℝ)*∑' n:ℕ,OMA.S_mo_507347.term k n (R/2)→
    (∀ y:ℝ,0<y→HasDerivAt (fun x:ℝ=>f x/x) ((2*(k:ℝ)*(S (R*y)-1)-1)/y^2) y)→
    ∀ y:ℝ,1≤y→0≤f y

def H4 : Prop :=
  ∀ k:ℕ,77≤k→
  let R:ℝ:=Real.sqrt ((2*k).factorial:ℝ)/(2:ℝ)^k
  ∀ S:ℝ→ℝ, AnalyticOnNhd ℝ S (Ici 0)→(∀ t:ℝ,0<t→t<R/2→S t=(∑' j:ℕ, ((-1:ℂ)^j*(((∫ x:ℝ,(OMA.S_mo_507347.H (2*k) x)^j ∂(gaussianReal 0 1)):ℝ):ℂ)/((k*j).factorial:ℂ))*(t:ℂ)^j).re)→
  ∀ f:ℝ→ℝ, 1-2*Real.sqrt (k:ℝ)*Real.exp (-((k:ℝ)-1/2))≤f 1→f (1/2)=1+2*(k:ℝ)*∑' n:ℕ,OMA.S_mo_507347.term k n (R/2)→
    (∀ y:ℝ,0<y→HasDerivAt (fun x:ℝ=>f x/x) ((2*(k:ℝ)*(S (R*y)-1)-1)/y^2) y)→
    ∀ y:ℝ,1≤y→0≤f y

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_507347_R1_H2_R1.H2 := by
 intro origin low mid high k hk F an eq t ht _
 let R:ℝ:=Real.sqrt ((2*k).factorial:ℝ)/(2:ℝ)^k
 have rp:0<R:=by dsimp only [R];positivity
 have nn:0≤t:=(show 0≤(k:ℝ)^k/(2*Real.exp 1^k*Real.sqrt (k:ℝ)) by positivity).trans ht
 obtain ⟨small,half,initial,S,sa,series,der⟩:=origin k hk F an eq
 rcases le_total t R with smallT|large
 · exact small t nn smallT
 let f:=fun y:ℝ=>F (R*y)
 have ini:1-2*Real.sqrt (k:ℝ)*Real.exp (-((k:ℝ)-1/2))≤f 1:=by simpa only [f,mul_one] using initial
 have base:f (1/2)=1+2*(k:ℝ)*∑' n:ℕ,OMA.S_mo_507347.term k n (R/2):=by
   change F (R*(1/2))=_
   rw [show R*(1/2)=R/2 by ring];exact half
 have run:∀ y:ℝ,1≤y→0≤f y:=by
   by_cases u:k≤14
   · exact low k hk u S sa series f ini base der
   by_cases v:k≤76
   · exact mid k (by omega) v S sa series f ini base der
   exact high k (by omega) S sa series f ini base der
 have h:=run (t/R) ((one_le_div rp).mpr large)
 change 0≤F (R*(t/R)) at h
 rwa [show R*(t/R)=t by field_simp [rp.ne']] at h

end OMA.R_mo_507347_R1_H2_R1_H2_R2
