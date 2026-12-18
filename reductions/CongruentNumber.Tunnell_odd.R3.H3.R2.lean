-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean of this repository (pull request 28654); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean of this repository (pull request 8494); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean of this repository (pull request 8496); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean of this repository (pull request 8499); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.lean of this repository (pull request 8492); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean of this repository (pull request 32560); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean of this repository (pull request 8497); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean of this repository (pull request 8582); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.lean of this repository (pull request 7733); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean of this repository (pull request 8498); changed for the odd case.
-- Adapted from reductions/CongruentNumber.Tunnell_even.R1.H2.R1.lean of this repository (pull request 1578); changed for the odd case.
import OMAReductions.R_CongruentNumber_Tunnell_odd_R3
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib

/-!
# The Gaussian zeta trace at the central point

The analytic continuation of the Euler product determines a finite trace of
regularized Weierstrass zeta values on the square lattice. The arithmetic
step says that for a congruent-number curve with a point of infinite order,
a rational multiple of the real period giving this trace must vanish.

# The first derivative of the translated elliptic unit

Integer multiplication on the period lattice expresses the finite zeta trace
as a logarithmic derivative of a product of Weierstrass functions. The
arithmetic input excludes a nonzero rational derivative in the presence
of a point of infinite order on the congruent-number curve.

# Universal elliptic-unit norms in the Gaussian division fields

The coordinates of the primitive point with complex parameter ω/qʳ generate
the r-th division field. A nonzero rational logarithmic derivative produces,
at arbitrarily large split primes, a unit of the first field which is a norm
of a unit at every higher level. Its difference from a ground-field value
generates the local maximal ideal. A rational point of infinite order excludes
that combination for all sufficiently large primes.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.

# The one-prime norm obstruction
A point of infinite order gives a depth in the Gaussian division tower at which a local norm from a Kummer extension has vanishing linear coefficient. Global reciprocity supplies those local norms for every global unit when the extension can ramify at only one finite prime.

# Detection on the first principal units
A sufficiently deep division field provides a tame eigencharacter on the integral units of the first completion. The filtration by powers of its maximal ideal detects a unit ratio with nonzero first coefficient.

Global Artin reciprocity says that the product of the local symbols of a principal
idele is one. Unramified extensions of local fields have surjective norm on units.
For a global unit over a totally imaginary base, these facts leave only the
specified finite place in the product.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.

For a cyclic extension the adelic norm index and the norm-one classes give the class formation. Its finite-place reciprocity maps satisfy the product formula on principal elements. Restrict these maps to global integral units.

This file merges the odd counterparts of several consecutive reductions of the even case
(the tree under CongruentNumber.Tunnell_even.R1) into one step: the intermediate statements are
proved here from the hypotheses below, with the original arguments.

Several statements of the argument are carried by one hypothesis where they are needed together; each such
hypothesis is equivalent to the conjunction of the statements it replaces, and the lemmas `provider` and
`consumer` in the `B` namespaces below prove the equivalence in both directions.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2
section
open Set MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing Ideal
open scoped Classical NumberField ComplexConjugate
def H1 : Prop :=
  let H (F:Type) [Field F]:=HeightOneSpectrum (𝓞 F)
let Y(O:Type)[CommRing O][IsLocalRing O](p:ℕ)(u u₀:Oˣ):=∃(τ:O)(δ:O≃+*O)(k:ℕ)(χ:Additive Oˣ→+ZMod p),Nonempty (ResidueField O≃+*ZMod p)∧(∀ c,∃ y,(1+τ*y)^p=1+τ^p*c)∧maximalIdeal O=span {τ}∧δ τ-k*τ∈maximalIdeal O^2∧orderOf (k:ZMod p)=p-1∧(∃ v:Oˣ,χ v≠0)∧(∀ v:Oˣ,χ (Units.map δ.toMonoidHom v)=k*χ v)∧χ (u/u₀)=0
(∀ n:ℕ,(let k:=4*n;let a:ℂ:=1+3*k;let ζ (z:ℂ):=∑' w:GaussianInt,((z-k*w)⁻¹+(k*w:ℂ)⁻¹+z/(k*w)^2);∀ L:ℂ→ℂ,Differentiable ℂ L→(∀ s:ℝ,2<s→HasProd (fun p:Nat.Primes=>if (p:ℕ)∣2*n then 1 else let T:ℂ:=p^(-s:ℂ);(1-(p-Nat.card {x:ZMod p×ZMod p//x.2^2=x.1^3-n^2*x.1}:ℤ)*T+p*T^2)⁻¹) (L s))→(a^2-a)*L 1=∑ v:Fin k×Fin k,let b:GaussianInt:=⟨v.1,v.2⟩;if ⟨2,2⟩∣b-1 then jacobiSym n b.norm.natAbs*conj (a^2*ζ b-a*ζ (a*b)) else 0)∧(0<n→let ω:=∫ x in Ioi (n:ℝ),(√(x^3-n^2*x))⁻¹
∀ M:PeriodPair,M.ω₁=ω→M.ω₂=I*ω→∀ P:(⟨0,0,0,-n^2,0⟩:WeierstrassCurve ℚ).toAffine.Point,¬IsOfFinAddOrder P→∃ B,∀ p:ℕ,p.Prime→B<p→p%4=1→¬p∣2*n→∀ q:GaussianInt,q.norm.natAbs=p→let K:=ℚ⟮I⟯
let Ω:=algebraicClosure K ℂ
let A(r:ℕ):=let t:=M.ω₁/q^r
(adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap Ω.val
let T:=A 1
∀[NumberField T](w:H T)(z:𝓞 T),z∈w.asIdeal→(z:T).1.1=q→let O:=w.adicCompletionIntegers T
let L:=w.adicCompletion T
∃(r:ℕ)(h:T≤A (r+1)),let D:=A (r+1)
letI:=(IntermediateField.inclusion h).toAlgebra
∃(_:NumberField D)(v:H D)(N:Type)(_:Field N)(_:NumberField N)(_:Algebra D N),IsAbelianGalois D N∧(∀ i:InfinitePlace D,i.IsComplex)∧(∀ s≠v,∀ t:H N,t.asIdeal.LiesOver s.asIdeal→t.asIdeal.ramificationIdx (𝓞 D)=1)∧∀(x:(𝓞 D)ˣ)(b:K)(u u₀:Oˣ),(u:L)=Algebra.norm T x.val.val→(u₀:L)=algebraMap K T b→let V:=v.adicCompletion D
(∃ t:H N,let W:=t.adicCompletion N
t.asIdeal.LiesOver v.asIdeal∧∃ f:V→+*W,Continuous f∧(∀ c:D,f c=algebraMap D N c)∧letI:=f.toAlgebra
∃ y:Wˣ,Algebra.norm V y.1=x.val.val)→Y O p u u₀))∧∀(O:Type)[CommRing O][IsDomain O][IsLocalRing O](p:ℕ)(u u₀:Oˣ),p.Prime→p≠2→maximalIdeal O=span {u.1-u₀.1}→¬Y O p u u₀

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2
section
open Complex MeasureTheory NumberField IsDedekindDomain
open Submodule (span)
open Set (Ioi)
open Subgroup (zpowers)
open Module (finrank)
open Algebra.TensorProduct (includeRight)
open scoped Classical ComplexConjugate NumberField TensorProduct IsMulCommutative
def H2 : Prop :=
  (∀ (n:ℕ) (hn:0<n),letI:NeZero (4*n):=⟨by omega⟩
let a:=1+3*(4*n)
let ω:=∫ x in Ioi (n:ℝ),(√(x^3-n^2*x))⁻¹
let b (v:ZMod (4*n)×ZMod (4*n)):GaussianInt:=⟨v.1.val,v.2.val⟩
let χ v:ℤ:=let m:=(b v).norm.natAbs;if ⟨2,2⟩∣b v-1 then (if Odd m then jacobiSym n m else 0) else 0
∀ M:PeriodPair,M.ω₁=ω→M.ω₂=I*ω→
let t (j:Fin a×Fin a):ℂ:=(j.1*M.ω₁+j.2*M.ω₂)/a
let D z:=∏ j with t j∉M.lattice,(M.weierstrassP z-M.weierstrassP (t j))
let G z:=∏ v with χ v≠0,D (z+(ω/(4*n):ℝ)*b v)^χ v
let f:ℂ:=(4*n:ℕ)
let ζ (z:ℂ):=∑' w:span ℤ {f,f*I},((z-w)⁻¹+(w:ℂ)⁻¹+z/w^2)
∀ r:ℚ,r≠0→(a^2-a:ℂ)*(r*ω)=∑ v,χ v*-conj (a*ζ (a*b v)-a^2*ζ (b v))→∃ c:ℚ,c≠0∧logDeriv G 0=c)∧
(∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N] [FiniteDimensional D N] [IsGalois D N] (g:Gal(N/D)),(∀ s,s∈zpowers g)→
let A:=AdeleRing (𝓞 D) D
let T:=A⊗[D]N
let q:=QuotientGroup.mk' (Units.map (includeRight:N→ₐ[D]T).toMonoidHom).range
let a (s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (.refl:A≃ₐ[A]A) s).toMulEquiv
((Units.map (algebraMap D A).toMonoidHom).range⊔(Units.map (Algebra.norm A (S:=T))).range).index=finrank D N∧∀ z:Tˣ,∏ s,q (a s z)=1→∃ y:Tˣ,q (a g y/y)=q z)∧
∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N] [FiniteDimensional D N] [IsAbelianGalois D N] (v:HeightOneSpectrum (𝓞 D)) (t:HeightOneSpectrum (𝓞 N)),t.asIdeal.LiesOver v.asIdeal→t.asIdeal.ramificationIdx (𝓞 D)=1→
let V:=v.adicCompletion D
let W:=t.adicCompletion N
∀ f:V→+*W,Continuous f→(∀ c:D,f (algebraMap D V c)=algebraMap N W (algebraMap D N c))→letI:=f.toAlgebra;∀ u:(𝓞 D)ˣ,∃ y:Wˣ,Algebra.norm V y.1=algebraMap D V u.val.val

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2
section
open Complex MeasureTheory NumberField IsDedekindDomain IntermediateField IsLocalRing
open Set (Ioi)
open Subgroup (zpowers)
open Module (finrank)
open Algebra.TensorProduct (includeRight)
open scoped Classical NumberField TensorProduct IsMulCommutative
def H3 : Prop :=
  let P (D B:Type) [Field D] [NumberField D] [Field B] [Algebra D B]:=let A:=AdeleRing (𝓞 D) D;(Units.map (algebraMap D A).toMonoidHom).range⊔(Units.map (Algebra.norm A (S:=A⊗[D]B))).range
(∀ n:ℕ,let a:=1+3*(4*n)
let ω:=∫ x in Ioi (n:ℝ),(√(x^3-n^2*x))⁻¹
let b (v:Fin (4*n)×Fin (4*n)):GaussianInt:=⟨v.1,v.2⟩
let χ v:ℤ:=if ⟨2,2⟩∣b v-1 then jacobiSym n (b v).norm.natAbs else 0
∀ M:PeriodPair,M.ω₁=ω→M.ω₂=I*ω→
let ℘:=M.weierstrassP
let t (j:Fin a×Fin a):ℂ:=(j.1*M.ω₁+j.2*M.ω₂)/a
let D z:=∏ j with t j∉M.lattice,(℘ z-℘ (t j))
(n%8=1∨n%8=3)→Squarefree n→1<n→∀ c:ℚ,c≠0→logDeriv (fun z=>∏ v,D (z+(ω/(4*n):ℝ)*b v)^χ v) 0=c→∀ B,∃ q:GaussianInt,Prime q.norm∧B<q.norm∧
let K:=ℚ⟮I⟯
let Ω:=algebraicClosure K ℂ
let A (r:ℕ):=let t:=M.ω₁/q^r;(adjoin K {℘ t,M.derivWeierstrassP t/2}).comap Ω.val
let T:=A 1
∃ (_:NumberField T) (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T),z∈w.asIdeal∧(z:ℂ)=q∧∃ (a:(𝓞 T)ˣ) (b:K),w.valuation T (a-algebraMap K T b)=.exp (-1)∧∀ r,∃ h:T≤A (r+1),letI:=(inclusion h).toAlgebra;∃ x:(𝓞 (A (r+1)))ˣ,Algebra.norm T x.val.val=a.val.val)∧
((∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N] [IsGalois D N] (g:Gal(N/D)),(∀ s,s∈zpowers g)→
let A:=AdeleRing (𝓞 D) D
let T:=A⊗[D]N
let q:=QuotientGroup.mk' (Units.map (includeRight:N→ₐ[D]T).toMonoidHom).range
let a (s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (.refl:A≃ₐ[A]A) s).toMulEquiv
(P D N).index=finrank D N∧∀ z:Tˣ,∏ s,q (a s z)=1→∃ y:Tˣ,q (a g y/y)=q z)→
(∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M] [IsAbelianGalois D M],Nonempty ((AdeleRing (𝓞 D) D)ˣ⧸P D M≃*Gal(M/D))∧(P D M).index=finrank D M∧∀ E F:IntermediateField D M,E⊔F=⊤→P D M=P D E⊓P D F)∧
∀ m>2,∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),let q:=v.asIdeal.absNorm;∀ z∈P ℚ (CyclotomicField m ℚ),z.1.1=1→(∀ w≠v,z.1.2 w=1)→q.Coprime m→-WithZero.log (Valued.v (z.1.2 v))=n→m∣q^n-1)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2
section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
def H4 : Prop :=
  ((∀(D M:Type)[Field D][NumberField D][Field M][NumberField M][Algebra D M]
[FiniteDimensional D M][IsAbelianGalois D M],let A:=AdeleRing (𝓞 D) D
let P (B:Type) [Field B] [Algebra D B]:=(Units.map (algebraMap D A).toMonoidHom).range⊔
(Units.map (Algebra.norm A (S:=A⊗[D]B))).range
(P M).index=Module.finrank D M∧∀E F:IntermediateField D M,E⊔F=⊤→ P M=P E⊓P F)→ (∀(m:ℕ),(2 < m)→ ∀(v:HeightOneSpectrum (𝓞 ℚ))(n:ℕ),
let A:=AdeleRing (𝓞 ℚ) ℚ
∀z:Aˣ,z.val.1=1→ (∀w:HeightOneSpectrum (𝓞 ℚ),w≠v→ z.val.2 w=1)→
v.asIdeal.absNorm.Coprime m→ -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ)→
z∈(Units.map (algebraMap ℚ A).toMonoidHom).range⊔
(Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range→
m∣v.asIdeal.absNorm^n-1)→
∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
[FiniteDimensional D N][IsAbelianGalois D N](v:HeightOneSpectrum (𝓞 D)),
let A:=AdeleRing (𝓞 D) D
let P:=(Units.map (algebraMap D A).toMonoidHom).range⊔(Units.map (Algebra.norm A (S:=A⊗[D] N))).range
let V:=v.adicCompletion D
∃t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal∧∃f:V→+*t.adicCompletion N,
Continuous f∧(∀c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N))∧
letI:Algebra V (t.adicCompletion N):=f.toAlgebra
∀(x:Vˣ)(z:Aˣ),z.val.1=1→ z.val.2 v=x.val→
(∀w:HeightOneSpectrum (𝓞 D),w≠v→ z.val.2 w=1)→
(z∈P↔∃y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=x.val)) ∧
(∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
[FiniteDimensional D N][IsAbelianGalois D N],(∀i:InfinitePlace D,i.IsComplex)→
let A:=AdeleRing (𝓞 D) D
let P:=(Units.map (algebraMap D A).toMonoidHom).range⊔(Units.map (Algebra.norm A (S:=A⊗[D] N))).range
∀j:∀v:HeightOneSpectrum (𝓞 D),(v.adicCompletion D)ˣ→*Aˣ,
(∀v x,(j v x).val.1=1∧(j v x).val.2 v=x.val∧
∀w:HeightOneSpectrum (𝓞 D),w≠v→ (j v x).val.2 w=1)→
∀x:Dˣ,∏ᶠ v,QuotientGroup.mk' P (j v (Units.map (algebraMap D (v.adicCompletion D)).toMonoidHom x))=1)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G1
section
open Set MeasureTheory
open scoped ComplexConjugate Classical

section
end

theorem st_H2_R1_H2_R1_H2 : ∃ B : Prop, B = (
  ∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let f : ℂ := (4*n:ℕ)
  let a : ℂ := (1+3*(4*n):ℕ)
  let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
  let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
  let U := ∑ v : ZMod (4*n) × ZMod (4*n),
    let b : GaussianInt := ⟨v.1.val,v.2.val⟩
    let m := b.norm.natAbs
    let χ : ℤ := if (⟨2,2⟩:GaussianInt) ∣ b-1 then
      (if Odd m then jacobiSym n m else 0) else 0
    (χ:ℂ)*(-conj (a*ζ (a*(b:ℂ))-a^2*ζ (b:ℂ)))
  (n%8=1 ∨ n%8=3) → (Squarefree n ∧ 1<n) →
    ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬IsOfFinAddOrder P →
    ∀ r : ℚ, (a^2-a)*((r:ℂ)*(((∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹):ℝ):ℂ))=U → r=0) := ⟨_, rfl⟩

set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1 : (open _root_.Set _root_.MeasureTheory in open scoped _root_.ComplexConjugate _root_.Classical in (
  ∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let f : ℂ := (4*n:ℕ)
  let a : ℂ := (1+3*(4*n):ℕ)
  let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
  let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
  let U := ∑ v : ZMod (4*n) × ZMod (4*n),
    let b : GaussianInt := ⟨v.1.val,v.2.val⟩
    let m := b.norm.natAbs
    let χ : ℤ := if (⟨2,2⟩:GaussianInt) ∣ b-1 then
      (if Odd m then jacobiSym n m else 0) else 0
    (χ:ℂ)*(-conj (a*ζ (a*(b:ℂ))-a^2*ζ (b:ℂ)))
  ∀ L : ℂ→ℂ, AnalyticOnNhd ℂ L Set.univ → (∀ s : ℝ, 2<s →
    HasProd (fun p : Nat.Primes => if p.val ∣ 2*n then (1:ℂ) else
      letI : NeZero p.val := ⟨p.property.ne_zero⟩
      let t : ℤ := (p.val:ℤ)-(Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2=xy.1^3-(n:ZMod p.val)^2*xy.1)).card
      let T : ℂ := (p.val:ℂ)^(-(s:ℂ))
      (1-(t:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) → (a^2-a)*L 1=U)) → st_H2_R1_H2_R1_H2.choose → (open _root_.CongruentNumber in open _root_.MatrixGroups _root_.UpperHalfPlane _root_.Finset in (
  ∀ n : ℕ, Squarefree n → (n%8=1 ∨ n%8=3) →
    n≠1 → ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬ IsOfFinAddOrder P →
    ∀ L : ℂ → ℂ, (AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s →
    HasProd (fun p : Nat.Primes =>
      if p.val ∣ 2*n then (1 : ℂ) else
        letI : NeZero p.val := ⟨p.property.ne_zero⟩
        let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
          xy.2^2=xy.1^3-(n : ZMod p.val)^2*xy.1)).card
        let T : ℂ := (p.val : ℂ)^(-(s : ℂ))
        (1-(a:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) → ∀ r : ℚ, L 1 = (r:ℂ)*(((∫ x in Set.Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹) : ℝ) : ℂ) →
      ∃ B : ℕ, ∀ p : ℕ, ∀ hp : p.Prime, B<p → p%4=1 → ¬ p ∣ 2*n →
        (letI : Fact p.Prime := ⟨hp⟩
         let N := (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
           xy.2^2=xy.1^3-(n : ZMod p)^2*xy.1)).card
         (¬ p ∣ N+1) ∧ ¬ (p : ℤ) ∣ (p : ℤ)-(N : ℤ)) → p ∣ r.num.natAbs)) := by
  intro x1 x2
  replace x2 := (st_H2_R1_H2_R1_H2.choose_spec).mp x2
  revert x2
  revert x1
  intro htrace hrank n hsq hmod hex P hP L hL r hR
  have hn : 0<n := by omega
  have hn2 : 1<n := by omega
  have h := htrace n hn L hL.1 hL.2
  rw [hR] at h
  have hr := hrank n hn hmod ⟨hsq,hn2⟩ P hP r h
  refine ⟨0,fun _ _ _ _ _ _ => ?_⟩
  simp [hr]

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G1
section
open Complex MeasureTheory Set
open scoped Classical ComplexConjugate
lemma square_period (x : ℝ) (hx : x≠0) : ∃ M : PeriodPair, M.ω₁=(x:ℂ) ∧ M.ω₂=I*(x:ℂ) := by
  refine ⟨⟨(x:ℂ),I*(x:ℂ),?_⟩,rfl,rfl⟩
  apply LinearIndependent.pair_iff.mpr
  intro u v h
  have hr:=congrArg re h
  have hi:=congrArg im h
  simp [Complex.mul_re,Complex.mul_im,hx] at hr hi
  exact ⟨hr,hi⟩


section
end

theorem st_H2_R1_H2_R1_H2_R1_H2 : ∃ B : Prop, B = (
  ∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let a := 1+3*(4*n)
  let ω : ℝ := (∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹)
  let b (v : ZMod (4*n) × ZMod (4*n)) : GaussianInt := ⟨v.1.val,v.2.val⟩
  let χ (v : ZMod (4*n) × ZMod (4*n)) : ℤ :=
    let m := (b v).norm.natAbs
    if (⟨2,2⟩:GaussianInt) ∣ b v-1 then (if Odd m then jacobiSym n m else 0) else 0
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=Complex.I*(ω:ℂ) →
  let t (j : Fin a × Fin a) : ℂ := ((j.1.val:ℂ)*M.ω₁+(j.2.val:ℂ)*M.ω₂)/(a:ℂ)
  let D (z : ℂ) := ∏ j ∈ Finset.univ.filter (fun j => t j ∉ M.lattice),
    (M.weierstrassP z-M.weierstrassP (t j))
  let G (z : ℂ) := ∏ v ∈ Finset.univ.filter (fun v => χ v≠0),
    D (z+((ω/(4*n):ℝ):ℂ)*(b v:ℂ))^χ v
  (n%8=1 ∨ n%8=3) → (Squarefree n ∧ 1<n) → ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point,
    ¬IsOfFinAddOrder P → ¬(∃ c : ℚ, c≠0 ∧ logDeriv G 0=(c:ℂ))) := ⟨_, rfl⟩

set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1_H2_R1 : (open _root_.Complex _root_.MeasureTheory _root_.Set in open scoped _root_.Classical _root_.ComplexConjugate in (
  ∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let a := 1+3*(4*n)
  let ω : ℝ := (∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹)
  let b (v : ZMod (4*n) × ZMod (4*n)) : GaussianInt := ⟨v.1.val,v.2.val⟩
  let χ (v : ZMod (4*n) × ZMod (4*n)) : ℤ :=
    let m := (b v).norm.natAbs
    if (⟨2,2⟩:GaussianInt) ∣ b v-1 then (if Odd m then jacobiSym n m else 0) else 0
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=Complex.I*(ω:ℂ) →
  let t (j : Fin a × Fin a) : ℂ := ((j.1.val:ℂ)*M.ω₁+(j.2.val:ℂ)*M.ω₂)/(a:ℂ)
  let D (z : ℂ) := ∏ j ∈ Finset.univ.filter (fun j => t j ∉ M.lattice),
    (M.weierstrassP z-M.weierstrassP (t j))
  let G (z : ℂ) := ∏ v ∈ Finset.univ.filter (fun v => χ v≠0),
    D (z+((ω/(4*n):ℝ):ℂ)*(b v:ℂ))^χ v
  let f : ℂ := (4*n:ℕ)
  let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
  let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
  let U := ∑ v : ZMod (4*n) × ZMod (4*n), (χ v:ℂ)*(-conj
    ((a:ℂ)*ζ ((a:ℂ)*(b v:ℂ))-(a:ℂ)^2*ζ (b v:ℂ)))
  ∀ r : ℚ, r≠0 → ((a:ℂ)^2-(a:ℂ))*((r:ℂ)*(ω:ℂ))=U → ∃ c : ℚ, c≠0 ∧ logDeriv G 0=(c:ℂ))) → st_H2_R1_H2_R1_H2_R1_H2.choose → st_H2_R1_H2_R1_H2.choose := by
  intro x1 x2
  replace x2 := (st_H2_R1_H2_R1_H2_R1_H2.choose_spec).mp x2
  refine (st_H2_R1_H2_R1_H2.choose_spec).mpr ?_
  revert x2
  revert x1
  intro hG hP
  refine fun n hn h8 hlarge P hInf r hv => ?_
  by_contra hr
  have hpos:=TunnellCoates.realPeriod_pos (show (0:ℝ)<n by exact_mod_cast hn)
  have obg_1 := square_period _ hpos.ne'
  obtain ⟨M,h₁,h₂⟩ := obg_1
  exact hP n hn M h₁ h₂ h8 hlarge P hInf (hG n hn M h₁ h₂ r hr hv)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G1
section
open Complex NumberField IsDedekindDomain IntermediateField IsLocalRing Set MeasureTheory
open scoped Classical NumberField

section
end


section
end

set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1 : (open _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing _root_.Set _root_.MeasureTheory in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let a := 1+3*(4*n)
  let ω : ℝ := (∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹)
  let b (v : ZMod (4*n) × ZMod (4*n)) : GaussianInt := ⟨v.1.val,v.2.val⟩
  let χ (v : ZMod (4*n) × ZMod (4*n)) : ℤ :=
    let m := (b v).norm.natAbs
    if (⟨2,2⟩:GaussianInt) ∣ b v-1 then (if Odd m then jacobiSym n m else 0) else 0
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=Complex.I*(ω:ℂ) →
  let t (j : Fin a × Fin a) : ℂ := ((j.1.val:ℂ)*M.ω₁+(j.2.val:ℂ)*M.ω₂)/(a:ℂ)
  let D (z : ℂ) := ∏ j ∈ Finset.univ.filter (fun j => t j ∉ M.lattice),
    (M.weierstrassP z-M.weierstrassP (t j))
  let G (z : ℂ) := ∏ v ∈ Finset.univ.filter (fun v => χ v≠0),
    D (z+((ω/(4*n):ℝ):ℂ)*(b v:ℂ))^χ v
  (n%8=1 ∨ n%8=3) → (Squarefree n ∧ 1<n) → ∀ c : ℚ, c≠0 → logDeriv G 0=(c:ℂ) → ∀ B : ℕ,
  ∃ p : ℕ, p.Prime ∧ B<p ∧ 3<p ∧ p%4=1 ∧ ¬p∣2*n ∧ ∃ q : GaussianInt, q.norm.natAbs=p ∧
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let A (r : ℕ) :=
    let t:=M.ω₁/(q:ℂ)^r
    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  let T:=A 1
  let V (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F) :=
    let O:=v.adicCompletionIntegers F
    let L:=v.adicCompletion F
    ∃ u b : Oˣ, ((u:O):L)=algebraMap F L x ∧ ((b:O):L)=algebraMap F L y ∧
      maximalIdeal O=Ideal.span {(u:O)-(b:O)}
  ∃ hT : NumberField T, letI:=hT;
    ∃ (w : HeightOneSpectrum (𝓞 T)) (z : 𝓞 T), z∈w.asIdeal ∧ (((z:T):Ω):ℂ)=(q:ℂ) ∧
    ∃ (a : (𝓞 T)ˣ) (b : K), @V T _ hT w a.val.val (algebraMap K T b) ∧
      ∀ r : ℕ, ∃ h : T≤A (r+1), letI : Algebra T (A (r+1)):=(IntermediateField.inclusion h).toAlgebra;
        ∃ x : (𝓞 (A (r+1)))ˣ, Algebra.norm T x.val.val=a.val.val)) → (open _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing _root_.Set _root_.MeasureTheory in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n : ℕ) (hn : 0<n), let ω : ℝ := ∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹;
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬IsOfFinAddOrder P →
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → B<p → p%4=1 → ¬p∣2*n → ∀ q : GaussianInt, q.norm.natAbs=p → ¬(
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let A (r : ℕ) :=
    let t:=M.ω₁/(q:ℂ)^r
    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  let T:=A 1
  let V (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F) :=
    let O:=v.adicCompletionIntegers F
    let L:=v.adicCompletion F
    ∃ u b : Oˣ, ((u:O):L)=algebraMap F L x ∧ ((b:O):L)=algebraMap F L y ∧
      maximalIdeal O=Ideal.span {(u:O)-(b:O)}
  ∃ hT : NumberField T, letI:=hT;
    ∃ (w : HeightOneSpectrum (𝓞 T)) (z : 𝓞 T), z∈w.asIdeal ∧ (((z:T):Ω):ℂ)=(q:ℂ) ∧
    ∃ (a : (𝓞 T)ˣ) (b : K), @V T _ hT w a.val.val (algebraMap K T b) ∧
      ∀ r : ℕ, ∃ h : T≤A (r+1), letI : Algebra T (A (r+1)):=(IntermediateField.inclusion h).toAlgebra;
        ∃ x : (𝓞 (A (r+1)))ˣ, Algebra.norm T x.val.val=a.val.val))) → st_H2_R1_H2_R1_H2_R1_H2.choose := by
  intro x1 x2
  refine (st_H2_R1_H2_R1_H2_R1_H2.choose_spec).mpr ?_
  revert x2
  revert x1
  intro production exclusion
  refine fun n hn M h₁ h₂ hmod hlarge P hP ⟨c,hc,hder⟩ => ?_
  have obg_2 := exclusion n hn M h₁ h₂ P hP
  obtain ⟨B,hB⟩ := obg_2
  have obg_3 := production n hn M h₁ h₂ hmod hlarge c hc hder B
  obtain ⟨p,hp,hb,_,hs,hg,q,hq,witness⟩ := obg_3
  exact hB p hp hb hs hg q hq witness

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G1

set_option maxHeartbeats 4000000 in
theorem glue : (open _root_.Set _root_.MeasureTheory in open scoped _root_.ComplexConjugate _root_.Classical in (
  ∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let f : ℂ := (4*n:ℕ)
  let a : ℂ := (1+3*(4*n):ℕ)
  let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
  let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
  let U := ∑ v : ZMod (4*n) × ZMod (4*n),
    let b : GaussianInt := ⟨v.1.val,v.2.val⟩
    let m := b.norm.natAbs
    let χ : ℤ := if (⟨2,2⟩:GaussianInt) ∣ b-1 then
      (if Odd m then jacobiSym n m else 0) else 0
    (χ:ℂ)*(-conj (a*ζ (a*(b:ℂ))-a^2*ζ (b:ℂ)))
  ∀ L : ℂ→ℂ, AnalyticOnNhd ℂ L Set.univ → (∀ s : ℝ, 2<s →
    HasProd (fun p : Nat.Primes => if p.val ∣ 2*n then (1:ℂ) else
      letI : NeZero p.val := ⟨p.property.ne_zero⟩
      let t : ℤ := (p.val:ℤ)-(Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2=xy.1^3-(n:ZMod p.val)^2*xy.1)).card
      let T : ℂ := (p.val:ℂ)^(-(s:ℂ))
      (1-(t:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) → (a^2-a)*L 1=U)) → (open _root_.Complex _root_.MeasureTheory _root_.Set in open scoped _root_.Classical _root_.ComplexConjugate in (
  ∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let a := 1+3*(4*n)
  let ω : ℝ := (∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹)
  let b (v : ZMod (4*n) × ZMod (4*n)) : GaussianInt := ⟨v.1.val,v.2.val⟩
  let χ (v : ZMod (4*n) × ZMod (4*n)) : ℤ :=
    let m := (b v).norm.natAbs
    if (⟨2,2⟩:GaussianInt) ∣ b v-1 then (if Odd m then jacobiSym n m else 0) else 0
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=Complex.I*(ω:ℂ) →
  let t (j : Fin a × Fin a) : ℂ := ((j.1.val:ℂ)*M.ω₁+(j.2.val:ℂ)*M.ω₂)/(a:ℂ)
  let D (z : ℂ) := ∏ j ∈ Finset.univ.filter (fun j => t j ∉ M.lattice),
    (M.weierstrassP z-M.weierstrassP (t j))
  let G (z : ℂ) := ∏ v ∈ Finset.univ.filter (fun v => χ v≠0),
    D (z+((ω/(4*n):ℝ):ℂ)*(b v:ℂ))^χ v
  let f : ℂ := (4*n:ℕ)
  let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
  let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
  let U := ∑ v : ZMod (4*n) × ZMod (4*n), (χ v:ℂ)*(-conj
    ((a:ℂ)*ζ ((a:ℂ)*(b v:ℂ))-(a:ℂ)^2*ζ (b v:ℂ)))
  ∀ r : ℚ, r≠0 → ((a:ℂ)^2-(a:ℂ))*((r:ℂ)*(ω:ℂ))=U → ∃ c : ℚ, c≠0 ∧ logDeriv G 0=(c:ℂ))) → (open _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing _root_.Set _root_.MeasureTheory in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let a := 1+3*(4*n)
  let ω : ℝ := (∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹)
  let b (v : ZMod (4*n) × ZMod (4*n)) : GaussianInt := ⟨v.1.val,v.2.val⟩
  let χ (v : ZMod (4*n) × ZMod (4*n)) : ℤ :=
    let m := (b v).norm.natAbs
    if (⟨2,2⟩:GaussianInt) ∣ b v-1 then (if Odd m then jacobiSym n m else 0) else 0
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=Complex.I*(ω:ℂ) →
  let t (j : Fin a × Fin a) : ℂ := ((j.1.val:ℂ)*M.ω₁+(j.2.val:ℂ)*M.ω₂)/(a:ℂ)
  let D (z : ℂ) := ∏ j ∈ Finset.univ.filter (fun j => t j ∉ M.lattice),
    (M.weierstrassP z-M.weierstrassP (t j))
  let G (z : ℂ) := ∏ v ∈ Finset.univ.filter (fun v => χ v≠0),
    D (z+((ω/(4*n):ℝ):ℂ)*(b v:ℂ))^χ v
  (n%8=1 ∨ n%8=3) → (Squarefree n ∧ 1<n) → ∀ c : ℚ, c≠0 → logDeriv G 0=(c:ℂ) → ∀ B : ℕ,
  ∃ p : ℕ, p.Prime ∧ B<p ∧ 3<p ∧ p%4=1 ∧ ¬p∣2*n ∧ ∃ q : GaussianInt, q.norm.natAbs=p ∧
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let A (r : ℕ) :=
    let t:=M.ω₁/(q:ℂ)^r
    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  let T:=A 1
  let V (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F) :=
    let O:=v.adicCompletionIntegers F
    let L:=v.adicCompletion F
    ∃ u b : Oˣ, ((u:O):L)=algebraMap F L x ∧ ((b:O):L)=algebraMap F L y ∧
      maximalIdeal O=Ideal.span {(u:O)-(b:O)}
  ∃ hT : NumberField T, letI:=hT;
    ∃ (w : HeightOneSpectrum (𝓞 T)) (z : 𝓞 T), z∈w.asIdeal ∧ (((z:T):Ω):ℂ)=(q:ℂ) ∧
    ∃ (a : (𝓞 T)ˣ) (b : K), @V T _ hT w a.val.val (algebraMap K T b) ∧
      ∀ r : ℕ, ∃ h : T≤A (r+1), letI : Algebra T (A (r+1)):=(IntermediateField.inclusion h).toAlgebra;
        ∃ x : (𝓞 (A (r+1)))ˣ, Algebra.norm T x.val.val=a.val.val)) → (open _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing _root_.Set _root_.MeasureTheory in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n : ℕ) (hn : 0<n), let ω : ℝ := ∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹;
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬IsOfFinAddOrder P →
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → B<p → p%4=1 → ¬p∣2*n → ∀ q : GaussianInt, q.norm.natAbs=p → ¬(
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let A (r : ℕ) :=
    let t:=M.ω₁/(q:ℂ)^r
    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  let T:=A 1
  let V (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F) :=
    let O:=v.adicCompletionIntegers F
    let L:=v.adicCompletion F
    ∃ u b : Oˣ, ((u:O):L)=algebraMap F L x ∧ ((b:O):L)=algebraMap F L y ∧
      maximalIdeal O=Ideal.span {(u:O)-(b:O)}
  ∃ hT : NumberField T, letI:=hT;
    ∃ (w : HeightOneSpectrum (𝓞 T)) (z : 𝓞 T), z∈w.asIdeal ∧ (((z:T):Ω):ℂ)=(q:ℂ) ∧
    ∃ (a : (𝓞 T)ˣ) (b : K), @V T _ hT w a.val.val (algebraMap K T b) ∧
      ∀ r : ℕ, ∃ h : T≤A (r+1), letI : Algebra T (A (r+1)):=(IntermediateField.inclusion h).toAlgebra;
        ∃ x : (𝓞 (A (r+1)))ˣ, Algebra.norm T x.val.val=a.val.val))) → (open _root_.CongruentNumber in open _root_.MatrixGroups _root_.UpperHalfPlane _root_.Finset in (
  ∀ n : ℕ, Squarefree n → (n%8=1 ∨ n%8=3) →
    n≠1 → ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬ IsOfFinAddOrder P →
    ∀ L : ℂ → ℂ, (AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s →
    HasProd (fun p : Nat.Primes =>
      if p.val ∣ 2*n then (1 : ℂ) else
        letI : NeZero p.val := ⟨p.property.ne_zero⟩
        let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
          xy.2^2=xy.1^3-(n : ZMod p.val)^2*xy.1)).card
        let T : ℂ := (p.val : ℂ)^(-(s : ℂ))
        (1-(a:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) → ∀ r : ℚ, L 1 = (r:ℂ)*(((∫ x in Set.Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹) : ℝ) : ℂ) →
      ∃ B : ℕ, ∀ p : ℕ, ∀ hp : p.Prime, B<p → p%4=1 → ¬ p ∣ 2*n →
        (letI : Fact p.Prime := ⟨hp⟩
         let N := (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
           xy.2^2=xy.1^3-(n : ZMod p)^2*xy.1)).card
         (¬ p ∣ N+1) ∧ ¬ (p : ℤ) ∣ (p : ℤ)-(N : ℤ)) → p ∣ r.num.natAbs)) :=
  fun h1 h2 h3 h4 => step_H2_R1_H2_R1 h1 (step_H2_R1_H2_R1_H2_R1 h2 (step_H2_R1_H2_R1_H2_R1_H2_R1 h3 h4))

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G2
section
open Set MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing
open scoped Classical NumberField
set_option maxHeartbeats 1200000 in
theorem st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 : ∃ B : Prop, B = (
  ∀ (n : ℕ) (hn : 0<n), let ω : ℝ := ∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹;
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬IsOfFinAddOrder P →
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → B<p → p%4=1 → ¬p∣2*n → ∀ q : GaussianInt, q.norm.natAbs=p →
  let K:=ℚ⟮I⟯;
  let Ω:=algebraicClosure K ℂ;
  let A (r : ℕ) := (let t:=M.ω₁/(q:ℂ)^r;
                    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val);
  let T:=A 1;
  ∀ hT:NumberField T, letI:=hT;
  ∀ (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T), z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T; let L:=w.adicCompletion T; let e (x:T):L:=x;
  ∃ (r:ℕ) (h:T≤A (r+1)), let D:=A (r+1);
    letI : Algebra T D:=(IntermediateField.inclusion h).toAlgebra;
    ∃ hd:NumberField D, letI:=hd;
    ∃ (v:HeightOneSpectrum (𝓞 D)) (N:Type) (hn:Field N), letI:=hn;
    ∃ hN:NumberField N, letI:=hN;
    ∃ g:Algebra D N, letI:=g;
    FiniteDimensional D N ∧ IsAbelianGalois D N ∧ (∀ i:InfinitePlace D,i.IsComplex) ∧
    (∀ s:HeightOneSpectrum (𝓞 D),s≠v → ∀ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver s.asIdeal →
      t.asIdeal.ramificationIdx (𝓞 D)=1) ∧
    ∀ (x:(𝓞 D)ˣ) (b:K),
    ∀ u u₀:Oˣ, ((u:O):L)=e (Algebra.norm T x.val.val) →
      ((u₀:O):L)=e (algebraMap K T b) → maximalIdeal O=Ideal.span {(u:O)-(u₀:O)} →
    let V:=v.adicCompletion D;
    ¬∃ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
      Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
      letI:Algebra V (t.adicCompletion N):=f.toAlgebra;
      ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=(x.val.val:V)) := ⟨_, rfl⟩

theorem st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2 : ∃ B : Prop, B = (
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N] (v:HeightOneSpectrum (𝓞 D)),
  (∀ i:InfinitePlace D,i.IsComplex) →
  (∀ s:HeightOneSpectrum (𝓞 D),s≠v → ∀ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver s.asIdeal →
    t.asIdeal.ramificationIdx (𝓞 D)=1) →
  ∀ x:(𝓞 D)ˣ,let V:=v.adicCompletion D
  ∃ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
    Continuous f ∧ (∀ c:D,f (algebraMap D V c)=algebraMap N (t.adicCompletion N) (algebraMap D N c)) ∧
    letI:Algebra V (t.adicCompletion N):=f.toAlgebra
    ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=algebraMap D V x.val.val) := ⟨_, rfl⟩

set_option maxHeartbeats 9600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1 : st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.choose → st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.choose → (open _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing _root_.Set _root_.MeasureTheory in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n : ℕ) (hn : 0<n), let ω : ℝ := ∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹;
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬IsOfFinAddOrder P →
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → B<p → p%4=1 → ¬p∣2*n → ∀ q : GaussianInt, q.norm.natAbs=p → ¬(
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let A (r : ℕ) :=
    let t:=M.ω₁/(q:ℂ)^r
    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  let T:=A 1
  let V (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F) :=
    let O:=v.adicCompletionIntegers F
    let L:=v.adicCompletion F
    ∃ u b : Oˣ, ((u:O):L)=algebraMap F L x ∧ ((b:O):L)=algebraMap F L y ∧
      maximalIdeal O=Ideal.span {(u:O)-(b:O)}
  ∃ hT : NumberField T, letI:=hT;
    ∃ (w : HeightOneSpectrum (𝓞 T)) (z : 𝓞 T), z∈w.asIdeal ∧ (((z:T):Ω):ℂ)=(q:ℂ) ∧
    ∃ (a : (𝓞 T)ˣ) (b : K), @V T _ hT w a.val.val (algebraMap K T b) ∧
      ∀ r : ℕ, ∃ h : T≤A (r+1), letI : Algebra T (A (r+1)):=(IntermediateField.inclusion h).toAlgebra;
        ∃ x : (𝓞 (A (r+1)))ˣ, Algebra.norm T x.val.val=a.val.val))) := by
  intro x1 x2
  replace x1 := (st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.choose_spec).mp x1
  replace x2 := (st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.choose_spec).mp x2
  revert x2
  revert x1
  intro geometric reciprocity
  refine fun n hn M h₁ h₂ P hP => ?_
  have obt_1 := geometric n hn M h₁ h₂ P hP
  obtain ⟨B,hB⟩ := obt_1
  refine ⟨B,?_⟩
  intro p hp hb hm hg q hq witness
  obtain ⟨hT,w,z,hz,he,a,b,⟨u,u₀,hu,h₀,hspan⟩,upper⟩:=witness
  have obt_2 :=
    hB p hp hb hm hg q hq hT w z hz he
  obtain ⟨r,h,hd,v,N,hfield,hN,g,fd,ab,complex,unramified,obstruct⟩ := obt_2
  have obt_3 := upper r
  obtain ⟨h',x,hx⟩ := obt_3
  exact obstruct x b u u₀ (hx ▸ hu) h₀ hspan (@reciprocity _ N _ hd hfield hN g fd ab v complex unramified x)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G2
section
open Set MeasureTheory Complex NumberField IsDedekindDomain IntermediateField IsLocalRing
open scoped Classical NumberField

section
end


section
end

set_option maxHeartbeats 9600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1 : (set_option maxHeartbeats 1200000 in open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n : ℕ) (hn : 0<n), let ω : ℝ := ∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹;
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬IsOfFinAddOrder P →
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → B<p → p%4=1 → ¬p∣2*n → ∀ q : GaussianInt, q.norm.natAbs=p →
  let K:=ℚ⟮I⟯;
  let Ω:=algebraicClosure K ℂ;
  let A (r : ℕ) := (let t:=M.ω₁/(q:ℂ)^r;
                    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val);
  let T:=A 1;
  ∀ hT:NumberField T, letI:=hT;
  ∀ (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T), z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T; let L:=w.adicCompletion T; let e (x:T):L:=x;
  ∃ (r:ℕ) (h:T≤A (r+1)), let D:=A (r+1);
    letI : Algebra T D:=(IntermediateField.inclusion h).toAlgebra;
    ∃ hd:NumberField D, letI:=hd;
    ∃ (v:HeightOneSpectrum (𝓞 D)) (N:Type) (hn:Field N), letI:=hn;
    ∃ hN:NumberField N, letI:=hN;
    ∃ g:Algebra D N, letI:=g;
    FiniteDimensional D N ∧ IsAbelianGalois D N ∧ (∀ i:InfinitePlace D,i.IsComplex) ∧
    (∀ s:HeightOneSpectrum (𝓞 D),s≠v → ∀ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver s.asIdeal →
      t.asIdeal.ramificationIdx (𝓞 D)=1) ∧
    ∀ (x:(𝓞 D)ˣ) (b:K),
    ∀ u u₀:Oˣ, ((u:O):L)=e (Algebra.norm T x.val.val) →
      ((u₀:O):L)=e (algebraMap K T b) →
    let V:=v.adicCompletion D;
    (∃ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
      Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
      letI:Algebra V (t.adicCompletion N):=f.toAlgebra;
      ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=(x.val.val:V)) →
    ∃ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
      Nonempty (ResidueField O≃+*ZMod p) ∧ (∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) ∧
      maximalIdeal O=Ideal.span {τ} ∧ δ τ-k*τ∈maximalIdeal O^2 ∧ orderOf (k:ZMod p)=p-1 ∧
      (∃ v:Oˣ,χ v≠0) ∧ (∀ v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) ∧ χ (u/u₀)=0)) → (open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (O:Type) [CommRing O] [IsDomain O] [IsLocalRing O] (p:ℕ),p.Prime → p≠2 →
  ∀ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
    Nonempty (ResidueField O≃+*ZMod p) → (∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) →
    maximalIdeal O=Ideal.span {τ} → δ τ-k*τ∈maximalIdeal O^2 → orderOf (k:ZMod p)=p-1 →
    (∃v:Oˣ,χ v≠0) → (∀v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) →
    ∀u u₀:Oˣ,maximalIdeal O=Ideal.span {(u:O)-(u₀:O)} → χ (u/u₀)≠0)) → st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.choose := by
  intro x1 x2
  refine (st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.choose_spec).mpr ?_
  revert x2
  revert x1
  intro geometry detection
  refine fun n hn M h₁ h₂ P hP => ?_
  have obt_4 := geometry n hn M h₁ h₂ P hP
  obtain ⟨B,hB⟩ := obt_4
  refine ⟨B,?_⟩
  intro p hp hb hmod good q hq
  dsimp only
  intro hT w z hz he
  have obt_5 := hB p hp hb hmod good q hq hT w z hz he
  obtain ⟨r,le,hd,v,N,field,hN,g,fd,ab,hC,hu,detect⟩ := obt_5
  refine ⟨r,le,hd,v,N,field,hN,g,fd,ab,hC,hu,?_⟩
  intro x b u u₀ h h₀ hspan localNorm
  have obt_6 := detect x b u u₀ h h₀ localNorm
  obtain ⟨τ,δ,k,χ,ρ,power,uniformizer,tangent,ord,nonzero,eigen,kernel⟩ := obt_6
  exact detection _ p hp (by omega) τ δ k χ ρ power uniformizer tangent ord nonzero eigen u u₀ hspan kernel

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G2
section
open NumberField IsDedekindDomain
open scoped Classical NumberField IsMulCommutative

section
end


section
end

set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1 : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.Classical _root_.NumberField _root_.IsMulCommutative in (
  ∀ (D N : Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N],
  (∀ i : InfinitePlace D, i.IsComplex) →
  ∃ σ : HeightOneSpectrum (𝓞 D) → (𝓞 D)ˣ → Gal(N/D),
    (∀ u, ∏ᶠ v, σ v u = 1) ∧
    ∀ v : HeightOneSpectrum (𝓞 D), let V := v.adicCompletion D
      ∃ t : HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧
        ∃ f : V →+* t.adicCompletion N, Continuous f ∧
          (∀ c : D, f (algebraMap D V c) = algebraMap N (t.adicCompletion N) (algebraMap D N c)) ∧
          letI : Algebra V (t.adicCompletion N) := f.toAlgebra
          ∀ u : (𝓞 D)ˣ, σ v u = 1 ↔ ∃ y : (t.adicCompletion N)ˣ,
            Algebra.norm V (y : t.adicCompletion N) = algebraMap D V u.val.val)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.Classical _root_.NumberField _root_.IsMulCommutative in (
  ∀ (D N : Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N],
  ∀ (v : HeightOneSpectrum (𝓞 D)) (t : HeightOneSpectrum (𝓞 N)),
    t.asIdeal.LiesOver v.asIdeal → t.asIdeal.ramificationIdx (𝓞 D) = 1 →
    let V := v.adicCompletion D
    ∀ f : V →+* t.adicCompletion N, Continuous f →
      (∀ c : D, f (algebraMap D V c) = algebraMap N (t.adicCompletion N) (algebraMap D N c)) →
      letI : Algebra V (t.adicCompletion N) := f.toAlgebra
      ∀ u : (𝓞 D)ˣ, ∃ y : (t.adicCompletion N)ˣ,
        Algebra.norm V (y : t.adicCompletion N) = algebraMap D V u.val.val)) → st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.choose := by
  intro x1 x2
  refine (st_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2.choose_spec).mpr ?_
  revert x2
  revert x1
  intro symbols units D N _ _ _ _ _ _ _ v complex unramified x
  have obt_7 := symbols D N complex
  obtain ⟨σ, product, kernel⟩ := obt_7
  have outside (s : HeightOneSpectrum (𝓞 D)) (hs : s ≠ v) : σ s x = 1 := by
    have obt_8 := kernel s
    obtain ⟨t, ht, f, hf, hc, norm⟩ := obt_8
    exact (norm x).2 (units D N s t ht (unramified s hs t ht) f hf hc x)
  have obt_9 := kernel v
  obtain ⟨t, ht, f, hf, hc, norm⟩ := obt_9
  refine ⟨t, ht, f, hf, hc, (norm x).1 ?_⟩
  exact (finprod_eq_single (fun s => σ s x) v outside).symm.trans (product x)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G2

set_option maxHeartbeats 4000000 in
theorem glue : (set_option maxHeartbeats 1200000 in open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n : ℕ) (hn : 0<n), let ω : ℝ := ∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹;
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬IsOfFinAddOrder P →
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → B<p → p%4=1 → ¬p∣2*n → ∀ q : GaussianInt, q.norm.natAbs=p →
  let K:=ℚ⟮I⟯;
  let Ω:=algebraicClosure K ℂ;
  let A (r : ℕ) := (let t:=M.ω₁/(q:ℂ)^r;
                    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val);
  let T:=A 1;
  ∀ hT:NumberField T, letI:=hT;
  ∀ (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T), z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T; let L:=w.adicCompletion T; let e (x:T):L:=x;
  ∃ (r:ℕ) (h:T≤A (r+1)), let D:=A (r+1);
    letI : Algebra T D:=(IntermediateField.inclusion h).toAlgebra;
    ∃ hd:NumberField D, letI:=hd;
    ∃ (v:HeightOneSpectrum (𝓞 D)) (N:Type) (hn:Field N), letI:=hn;
    ∃ hN:NumberField N, letI:=hN;
    ∃ g:Algebra D N, letI:=g;
    FiniteDimensional D N ∧ IsAbelianGalois D N ∧ (∀ i:InfinitePlace D,i.IsComplex) ∧
    (∀ s:HeightOneSpectrum (𝓞 D),s≠v → ∀ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver s.asIdeal →
      t.asIdeal.ramificationIdx (𝓞 D)=1) ∧
    ∀ (x:(𝓞 D)ˣ) (b:K),
    ∀ u u₀:Oˣ, ((u:O):L)=e (Algebra.norm T x.val.val) →
      ((u₀:O):L)=e (algebraMap K T b) →
    let V:=v.adicCompletion D;
    (∃ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
      Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
      letI:Algebra V (t.adicCompletion N):=f.toAlgebra;
      ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=(x.val.val:V)) →
    ∃ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
      Nonempty (ResidueField O≃+*ZMod p) ∧ (∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) ∧
      maximalIdeal O=Ideal.span {τ} ∧ δ τ-k*τ∈maximalIdeal O^2 ∧ orderOf (k:ZMod p)=p-1 ∧
      (∃ v:Oˣ,χ v≠0) ∧ (∀ v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) ∧ χ (u/u₀)=0)) → (open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (O:Type) [CommRing O] [IsDomain O] [IsLocalRing O] (p:ℕ),p.Prime → p≠2 →
  ∀ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
    Nonempty (ResidueField O≃+*ZMod p) → (∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) →
    maximalIdeal O=Ideal.span {τ} → δ τ-k*τ∈maximalIdeal O^2 → orderOf (k:ZMod p)=p-1 →
    (∃v:Oˣ,χ v≠0) → (∀v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) →
    ∀u u₀:Oˣ,maximalIdeal O=Ideal.span {(u:O)-(u₀:O)} → χ (u/u₀)≠0)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.Classical _root_.NumberField _root_.IsMulCommutative in (
  ∀ (D N : Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N],
  (∀ i : InfinitePlace D, i.IsComplex) →
  ∃ σ : HeightOneSpectrum (𝓞 D) → (𝓞 D)ˣ → Gal(N/D),
    (∀ u, ∏ᶠ v, σ v u = 1) ∧
    ∀ v : HeightOneSpectrum (𝓞 D), let V := v.adicCompletion D
      ∃ t : HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧
        ∃ f : V →+* t.adicCompletion N, Continuous f ∧
          (∀ c : D, f (algebraMap D V c) = algebraMap N (t.adicCompletion N) (algebraMap D N c)) ∧
          letI : Algebra V (t.adicCompletion N) := f.toAlgebra
          ∀ u : (𝓞 D)ˣ, σ v u = 1 ↔ ∃ y : (t.adicCompletion N)ˣ,
            Algebra.norm V (y : t.adicCompletion N) = algebraMap D V u.val.val)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.Classical _root_.NumberField _root_.IsMulCommutative in (
  ∀ (D N : Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N],
  ∀ (v : HeightOneSpectrum (𝓞 D)) (t : HeightOneSpectrum (𝓞 N)),
    t.asIdeal.LiesOver v.asIdeal → t.asIdeal.ramificationIdx (𝓞 D) = 1 →
    let V := v.adicCompletion D
    ∀ f : V →+* t.adicCompletion N, Continuous f →
      (∀ c : D, f (algebraMap D V c) = algebraMap N (t.adicCompletion N) (algebraMap D N c)) →
      letI : Algebra V (t.adicCompletion N) := f.toAlgebra
      ∀ u : (𝓞 D)ˣ, ∃ y : (t.adicCompletion N)ˣ,
        Algebra.norm V (y : t.adicCompletion N) = algebraMap D V u.val.val)) → (open _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing _root_.Set _root_.MeasureTheory in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n : ℕ) (hn : 0<n), let ω : ℝ := ∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹;
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬IsOfFinAddOrder P →
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → B<p → p%4=1 → ¬p∣2*n → ∀ q : GaussianInt, q.norm.natAbs=p → ¬(
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let A (r : ℕ) :=
    let t:=M.ω₁/(q:ℂ)^r
    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  let T:=A 1
  let V (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F) :=
    let O:=v.adicCompletionIntegers F
    let L:=v.adicCompletion F
    ∃ u b : Oˣ, ((u:O):L)=algebraMap F L x ∧ ((b:O):L)=algebraMap F L y ∧
      maximalIdeal O=Ideal.span {(u:O)-(b:O)}
  ∃ hT : NumberField T, letI:=hT;
    ∃ (w : HeightOneSpectrum (𝓞 T)) (z : 𝓞 T), z∈w.asIdeal ∧ (((z:T):Ω):ℂ)=(q:ℂ) ∧
    ∃ (a : (𝓞 T)ˣ) (b : K), @V T _ hT w a.val.val (algebraMap K T b) ∧
      ∀ r : ℕ, ∃ h : T≤A (r+1), letI : Algebra T (A (r+1)):=(IntermediateField.inclusion h).toAlgebra;
        ∃ x : (𝓞 (A (r+1)))ˣ, Algebra.norm T x.val.val=a.val.val))) :=
  fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1 (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1 h1 h2) (step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1 h3 h4)

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G3
section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative

section
end


section
end


section
end


section
end

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G3

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G3
section
open NumberField IsDedekindDomain
open scoped NumberField Classical TensorProduct IsMulCommutative
private theorem fromProduct : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z)) → ((∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsAbelianGalois D N],(∀ i:InfinitePlace D,i.IsComplex) →
   ∃ σ : ∀ v:HeightOneSpectrum (𝓞 D),(v.adicCompletion D)ˣ →* Gal(N/D),
    (∀ x:Dˣ, ∏ᶠ v,σ v (Units.map (algebraMap D (v.adicCompletion D)).toMonoidHom x)=1) ∧
    ∀ v:HeightOneSpectrum (𝓞 D),let V:=v.adicCompletion D
     ∃ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
      Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
      letI : Algebra V (t.adicCompletion N):=f.toAlgebra
      ∀ x:Vˣ, σ v x=1 ↔ ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=x.val) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.Classical _root_.NumberField _root_.IsMulCommutative in (
  ∀ (D N : Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N],
  (∀ i : InfinitePlace D, i.IsComplex) →
  ∃ σ : HeightOneSpectrum (𝓞 D) → (𝓞 D)ˣ → Gal(N/D),
    (∀ u, ∏ᶠ v, σ v u = 1) ∧
    ∀ v : HeightOneSpectrum (𝓞 D), let V := v.adicCompletion D
      ∃ t : HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧
        ∃ f : V →+* t.adicCompletion N, Continuous f ∧
          (∀ c : D, f (algebraMap D V c) = algebraMap N (t.adicCompletion N) (algebraMap D N c)) ∧
          letI : Algebra V (t.adicCompletion N) := f.toAlgebra
          ∀ u : (𝓞 D)ˣ, σ v u = 1 ↔ ∃ y : (t.adicCompletion N)ˣ,
            Algebra.norm V (y : t.adicCompletion N) = algebraMap D V u.val.val)) := by
  intro classes build
  obtain product := build classes
  intro D N _ _ _ _ _ _ _ complex
  have obg_4 := product D N complex
  obtain ⟨σ,hprod,hnorm⟩ := obg_4
  let x (u:(𝓞 D)ˣ) := Units.map (algebraMap (𝓞 D) D).toMonoidHom u
  let loc (v:HeightOneSpectrum (𝓞 D)) (u:(𝓞 D)ˣ) :=
    Units.map (algebraMap D (v.adicCompletion D)).toMonoidHom (x u)
  refine ⟨fun v u => σ v (loc v u),fun u => hprod (x u),?_⟩
  intro v
  have obg_5 := hnorm v
  obtain ⟨t,ht,f,hf,hc,hk⟩ := obg_5
  exact ⟨t,ht,f,hf,hc,fun u=>hk (loc v u)⟩

private theorem product : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z) →
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  Nonempty ((Aˣ ⧸ P M) ≃* Gal(M/D)) ∧ (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) ∧ (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) → (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1) →
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N] (v : HeightOneSpectrum (𝓞 D)),
  let A := AdeleRing (𝓞 D) D
  let P := (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A ⊗[D] N))).range
  let V := v.adicCompletion D
  ∃ t:HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
    Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
    letI : Algebra V (t.adicCompletion N):=f.toAlgebra
    ∀ (x:Vˣ) (z:Aˣ),z.val.1=1 → z.val.2 v=x.val →
      (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
      (z∈P ↔ ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=x.val))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N],(∀ i:InfinitePlace D,i.IsComplex) →
  let A := AdeleRing (𝓞 D) D
  let P := (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A ⊗[D] N))).range
  ∀ j : ∀ v:HeightOneSpectrum (𝓞 D),(v.adicCompletion D)ˣ →* Aˣ,
    (∀ v x,(j v x).val.1=1 ∧ (j v x).val.2 v=x.val ∧
      ∀ w:HeightOneSpectrum (𝓞 D), w≠v → (j v x).val.2 w=1) →
    ∀ x:Dˣ, ∏ᶠ v, QuotientGroup.mk' P (j v (Units.map (algebraMap D (v.adicCompletion D)).toMonoidHom x))=1)) → ((∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z) →
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsAbelianGalois D N],(∀ i:InfinitePlace D,i.IsComplex) →
   ∃ σ : ∀ v:HeightOneSpectrum (𝓞 D),(v.adicCompletion D)ˣ →* Gal(N/D),
    (∀ x:Dˣ, ∏ᶠ v,σ v (Units.map (algebraMap D (v.adicCompletion D)).toMonoidHom x)=1) ∧
    ∀ v:HeightOneSpectrum (𝓞 D),let V:=v.adicCompletion D
     ∃ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
      Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
      letI : Algebra V (t.adicCompletion N):=f.toAlgebra
      ∀ x:Vˣ, σ v x=1 ↔ ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=x.val) := by
  intro makeGroup makeKernel product classes
  have group:=makeGroup classes
  have localKer := makeKernel (fun D N _ _ _ _ _ _ _ => (group.1 D N).2) group.2
  classical
  intro D N _ _ _ _ _ _ _ hc
  have obg_6 := (group.1 D N).1
  obtain ⟨e⟩ := obg_6
  let A := AdeleRing (𝓞 D) D
  let P := (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A ⊗[D] N))).range
  let q := QuotientGroup.mk' P
  let place (v:HeightOneSpectrum (𝓞 D)) : v.adicCompletion D →* A :=
    { toFun := fun x => (1,RestrictedProduct.mulSingle (fun w:HeightOneSpectrum (𝓞 D)=>w.adicCompletionIntegers D) v x)
      map_one' := Prod.ext rfl (RestrictedProduct.mulSingle_one _ _)
      map_mul' := fun x y=>Prod.ext (one_mul _).symm (RestrictedProduct.mulSingle_mul _ _ _ _) }
  let j (v:HeightOneSpectrum (𝓞 D)) := Units.map (place v)
  have supp (v:HeightOneSpectrum (𝓞 D)) (x:(v.adicCompletion D)ˣ) :
      (j v x).val.1=1 ∧ (j v x).val.2 v=x.val ∧ ∀ w:HeightOneSpectrum (𝓞 D),w≠v → (j v x).val.2 w=1 :=
    ⟨rfl,RestrictedProduct.mulSingle_eq_same _ v x.val,fun _ h=>RestrictedProduct.mulSingle_eq_of_ne _ x.val h⟩
  let σ (v:HeightOneSpectrum (𝓞 D)) := e.toMonoidHom.comp (q.comp (j v))
  refine ⟨σ,?_,?_⟩
  · intro x
    have h:=product D N hc j supp x
    let a (v:HeightOneSpectrum (𝓞 D)) : Aˣ ⧸ P := q (j v (Units.map (algebraMap D (v.adicCompletion D)).toMonoidHom x))
    let E : (Aˣ ⧸ P) ≃* Gal(N/D) := e
    change (∏ᶠ v,E (a v))=1
    rw [← MulEquiv.map_finprod E a,show (∏ᶠ v,a v)=1 from h,map_one]
  · intro v
    have obg_7 := localKer D N v
    obtain ⟨t,ht,f,hf,hc',hk⟩ := obg_7
    refine ⟨t,ht,f,hf,hc',?_⟩
    intro x
    have obg_8 := supp v x
    obtain ⟨h1,h2,h3⟩ := obg_8
    change e (q (j v x))=1 ↔ _
    exact (map_eq_one_iff e e.injective).trans ((QuotientGroup.eq_one_iff _).trans (hk x (j v x) h1 h2 h3))

set_option maxHeartbeats 1600000 in
theorem step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1 : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z) →
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  Nonempty ((Aˣ ⧸ P M) ≃* Gal(M/D)) ∧ (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) ∧ (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) → (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1) →
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N] (v : HeightOneSpectrum (𝓞 D)),
  let A := AdeleRing (𝓞 D) D
  let P := (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A ⊗[D] N))).range
  let V := v.adicCompletion D
  ∃ t:HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
    Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
    letI : Algebra V (t.adicCompletion N):=f.toAlgebra
    ∀ (x:Vˣ) (z:Aˣ),z.val.1=1 → z.val.2 v=x.val →
      (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
      (z∈P ↔ ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=x.val))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N],(∀ i:InfinitePlace D,i.IsComplex) →
  let A := AdeleRing (𝓞 D) D
  let P := (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A ⊗[D] N))).range
  ∀ j : ∀ v:HeightOneSpectrum (𝓞 D),(v.adicCompletion D)ˣ →* Aˣ,
    (∀ v x,(j v x).val.1=1 ∧ (j v x).val.2 v=x.val ∧
      ∀ w:HeightOneSpectrum (𝓞 D), w≠v → (j v x).val.2 w=1) →
    ∀ x:Dˣ, ∏ᶠ v, QuotientGroup.mk' P (j v (Units.map (algebraMap D (v.adicCompletion D)).toMonoidHom x))=1)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.Classical _root_.NumberField _root_.IsMulCommutative in (
  ∀ (D N : Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N],
  (∀ i : InfinitePlace D, i.IsComplex) →
  ∃ σ : HeightOneSpectrum (𝓞 D) → (𝓞 D)ˣ → Gal(N/D),
    (∀ u, ∏ᶠ v, σ v u = 1) ∧
    ∀ v : HeightOneSpectrum (𝓞 D), let V := v.adicCompletion D
      ∃ t : HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧
        ∃ f : V →+* t.adicCompletion N, Continuous f ∧
          (∀ c : D, f (algebraMap D V c) = algebraMap N (t.adicCompletion N) (algebraMap D N c)) ∧
          letI : Algebra V (t.adicCompletion N) := f.toAlgebra
          ∀ u : (𝓞 D)ˣ, σ v u = 1 ↔ ∃ y : (t.adicCompletion N)ˣ,
            Algebra.norm V (y : t.adicCompletion N) = algebraMap D V u.val.val)) := fun a b c d => fromProduct a (product b c d)

end
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G3

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G3

set_option maxHeartbeats 4000000 in
theorem glue : (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z) →
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  Nonempty ((Aˣ ⧸ P M) ≃* Gal(M/D)) ∧ (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) ∧ (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) → (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1) →
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N] (v : HeightOneSpectrum (𝓞 D)),
  let A := AdeleRing (𝓞 D) D
  let P := (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A ⊗[D] N))).range
  let V := v.adicCompletion D
  ∃ t:HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
    Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
    letI : Algebra V (t.adicCompletion N):=f.toAlgebra
    ∀ (x:Vˣ) (z:Aˣ),z.val.1=1 → z.val.2 v=x.val →
      (∀ w:HeightOneSpectrum (𝓞 D),w≠v → z.val.2 w=1) →
      (z∈P ↔ ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=x.val))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  ∀ (D N:Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N],(∀ i:InfinitePlace D,i.IsComplex) →
  let A := AdeleRing (𝓞 D) D
  let P := (Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=A ⊗[D] N))).range
  ∀ j : ∀ v:HeightOneSpectrum (𝓞 D),(v.adicCompletion D)ˣ →* Aˣ,
    (∀ v x,(j v x).val.1=1 ∧ (j v x).val.2 v=x.val ∧
      ∀ w:HeightOneSpectrum (𝓞 D), w≠v → (j v x).val.2 w=1) →
    ∀ x:Dˣ, ∏ᶠ v, QuotientGroup.mk' P (j v (Units.map (algebraMap D (v.adicCompletion D)).toMonoidHom x))=1)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.Classical _root_.NumberField _root_.IsMulCommutative in (
  ∀ (D N : Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N],
  (∀ i : InfinitePlace D, i.IsComplex) →
  ∃ σ : HeightOneSpectrum (𝓞 D) → (𝓞 D)ˣ → Gal(N/D),
    (∀ u, ∏ᶠ v, σ v u = 1) ∧
    ∀ v : HeightOneSpectrum (𝓞 D), let V := v.adicCompletion D
      ∃ t : HeightOneSpectrum (𝓞 N), t.asIdeal.LiesOver v.asIdeal ∧
        ∃ f : V →+* t.adicCompletion N, Continuous f ∧
          (∀ c : D, f (algebraMap D V c) = algebraMap N (t.adicCompletion N) (algebraMap D N c)) ∧
          letI : Algebra V (t.adicCompletion N) := f.toAlgebra
          ∀ u : (𝓞 D)ˣ, σ v u = 1 ↔ ∃ y : (t.adicCompletion N)ˣ,
            Algebra.norm V (y : t.adicCompletion N) = algebraMap D V u.val.val)) :=
  fun h1 h2 h3 h4 => step_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1 h1 h2 h3 h4

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.G3

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.B1

section
open scoped ComplexConjugate Classical

lemma sum_fin (k : ℕ) [NeZero k] (F : ℕ → ℕ → ℂ) :
    ∑ v : ZMod k × ZMod k, F v.1.val v.2.val = ∑ v : Fin k × Fin k, F v.1 v.2 := by
  cases k with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k => rfl

lemma odd_norm {b : GaussianInt} (h : (⟨2,2⟩ : GaussianInt) ∣ b-1) : Odd b.norm.natAbs := by
  obtain ⟨c,hc⟩ := h
  have hb : b = 1+⟨2,2⟩*c := by rw [←hc]; ring
  rw [Int.natAbs_odd,hb]
  refine ⟨2*(c.re-c.im)^2+2*(c.re-c.im)+2*(c.re+c.im)^2,?_⟩
  simp [Zsqrtd.norm_def]
  ring

lemma U_eq (k : ℕ) [NeZero k] (n : ℕ) (a : ℂ) (ζ : ℂ → ℂ) :
    (∑ v : ZMod k × ZMod k,
      let b : GaussianInt := ⟨v.1.val,v.2.val⟩
      let m := b.norm.natAbs
      let χ : ℤ := if (⟨2,2⟩:GaussianInt) ∣ b-1 then (if Odd m then jacobiSym n m else 0) else 0
      (χ:ℂ)*(-conj (a*ζ (a*(b:ℂ))-a^2*ζ (b:ℂ)))) =
    ∑ v : Fin k × Fin k, let b : GaussianInt := ⟨v.1,v.2⟩
      if ⟨2,2⟩ ∣ b-1 then jacobiSym n b.norm.natAbs*conj (a^2*ζ b-a*ζ (a*b)) else 0 := by
  refine (sum_fin k (fun x y =>
      let b : GaussianInt := ⟨x,y⟩
      let m := b.norm.natAbs
      let χ : ℤ := if (⟨2,2⟩:GaussianInt) ∣ b-1 then (if Odd m then jacobiSym n m else 0) else 0
      (χ:ℂ)*(-conj (a*ζ (a*(b:ℂ))-a^2*ζ (b:ℂ))))).trans (Finset.sum_congr rfl fun v _ => ?_)
  dsimp only
  by_cases h : (⟨2,2⟩ : GaussianInt) ∣ (⟨(v.1:ℕ),(v.2:ℕ)⟩ : GaussianInt)-1
  · rw [if_pos h,if_pos h,if_pos (odd_norm h),←map_neg,neg_sub]
  · rw [if_neg h,if_neg h,Int.cast_zero,zero_mul]

lemma zeta_eq (f : ℂ) (hf : f ≠ 0) (g : ℂ → ℂ) :
    ∑' w : Submodule.span ℤ {f,f*Complex.I}, g (w:ℂ) = ∑' w : GaussianInt, g (f*(w:ℂ)) := by
  have hm (w : GaussianInt) : f*(w:ℂ) ∈ Submodule.span ℤ {f,f*Complex.I} :=
    Submodule.mem_span_pair.mpr ⟨w.re,w.im,by
      rw [GaussianInt.toComplex_def,zsmul_eq_mul,zsmul_eq_mul]; ring⟩
  let e : GaussianInt ≃ Submodule.span ℤ {f,f*Complex.I} :=
    Equiv.ofBijective (fun w => ⟨f*(w:ℂ),hm w⟩) ⟨fun w w' h => by
      have h' := congrArg Subtype.val h
      exact GaussianInt.toComplex_inj.mp (mul_left_cancel₀ hf h'),fun x => by
      have obg_9 := Submodule.mem_span_pair.mp x.property
      obtain ⟨c,d,h⟩ := obg_9
      refine ⟨⟨c,d⟩,Subtype.ext ?_⟩
      change f*((⟨c,d⟩:GaussianInt):ℂ)=x.val
      rw [←h,GaussianInt.toComplex_def,zsmul_eq_mul,zsmul_eq_mul]; ring⟩
  exact (e.tsum_eq (fun w => g (w:ℂ))).symm

lemma card_eq (p : ℕ) [NeZero p] (P : ZMod p × ZMod p → Prop) [DecidablePred P] :
    Nat.card {x // P x} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]

end


lemma fd (D M : Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M] :
    FiniteDimensional D M := Module.Finite.of_restrictScalars_finite ℚ D M

set_option maxHeartbeats 16000000 in
theorem provider : (open _root_.Set _root_.MeasureTheory in open scoped _root_.ComplexConjugate _root_.Classical in (
  ∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let f : ℂ := (4*n:ℕ)
  let a : ℂ := (1+3*(4*n):ℕ)
  let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
  let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
  let U := ∑ v : ZMod (4*n) × ZMod (4*n),
    let b : GaussianInt := ⟨v.1.val,v.2.val⟩
    let m := b.norm.natAbs
    let χ : ℤ := if (⟨2,2⟩:GaussianInt) ∣ b-1 then
      (if Odd m then jacobiSym n m else 0) else 0
    (χ:ℂ)*(-conj (a*ζ (a*(b:ℂ))-a^2*ζ (b:ℂ)))
  ∀ L : ℂ→ℂ, AnalyticOnNhd ℂ L Set.univ → (∀ s : ℝ, 2<s →
    HasProd (fun p : Nat.Primes => if p.val ∣ 2*n then (1:ℂ) else
      letI : NeZero p.val := ⟨p.property.ne_zero⟩
      let t : ℤ := (p.val:ℤ)-(Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2=xy.1^3-(n:ZMod p.val)^2*xy.1)).card
      let T : ℂ := (p.val:ℂ)^(-(s:ℂ))
      (1-(t:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) → (a^2-a)*L 1=U)) → (set_option maxHeartbeats 1200000 in open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n : ℕ) (hn : 0<n), let ω : ℝ := ∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹;
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬IsOfFinAddOrder P →
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → B<p → p%4=1 → ¬p∣2*n → ∀ q : GaussianInt, q.norm.natAbs=p →
  let K:=ℚ⟮I⟯;
  let Ω:=algebraicClosure K ℂ;
  let A (r : ℕ) := (let t:=M.ω₁/(q:ℂ)^r;
                    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val);
  let T:=A 1;
  ∀ hT:NumberField T, letI:=hT;
  ∀ (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T), z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T; let L:=w.adicCompletion T; let e (x:T):L:=x;
  ∃ (r:ℕ) (h:T≤A (r+1)), let D:=A (r+1);
    letI : Algebra T D:=(IntermediateField.inclusion h).toAlgebra;
    ∃ hd:NumberField D, letI:=hd;
    ∃ (v:HeightOneSpectrum (𝓞 D)) (N:Type) (hn:Field N), letI:=hn;
    ∃ hN:NumberField N, letI:=hN;
    ∃ g:Algebra D N, letI:=g;
    FiniteDimensional D N ∧ IsAbelianGalois D N ∧ (∀ i:InfinitePlace D,i.IsComplex) ∧
    (∀ s:HeightOneSpectrum (𝓞 D),s≠v → ∀ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver s.asIdeal →
      t.asIdeal.ramificationIdx (𝓞 D)=1) ∧
    ∀ (x:(𝓞 D)ˣ) (b:K),
    ∀ u u₀:Oˣ, ((u:O):L)=e (Algebra.norm T x.val.val) →
      ((u₀:O):L)=e (algebraMap K T b) →
    let V:=v.adicCompletion D;
    (∃ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
      Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
      letI:Algebra V (t.adicCompletion N):=f.toAlgebra;
      ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=(x.val.val:V)) →
    ∃ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
      Nonempty (ResidueField O≃+*ZMod p) ∧ (∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) ∧
      maximalIdeal O=Ideal.span {τ} ∧ δ τ-k*τ∈maximalIdeal O^2 ∧ orderOf (k:ZMod p)=p-1 ∧
      (∃ v:Oˣ,χ v≠0) ∧ (∀ v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) ∧ χ (u/u₀)=0)) → (open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (O:Type) [CommRing O] [IsDomain O] [IsLocalRing O] (p:ℕ),p.Prime → p≠2 →
  ∀ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
    Nonempty (ResidueField O≃+*ZMod p) → (∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) →
    maximalIdeal O=Ideal.span {τ} → δ τ-k*τ∈maximalIdeal O^2 → orderOf (k:ZMod p)=p-1 →
    (∃v:Oˣ,χ v≠0) → (∀v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) →
    ∀u u₀:Oˣ,maximalIdeal O=Ideal.span {(u:O)-(u₀:O)} → χ (u/u₀)≠0)) → H1 := by
  intro h1 h2 h3
  unfold H1
  intro H Y
  refine ⟨fun n => ⟨?_,?_⟩,fun O _ _ _ p u u₀ hp hp2 hm ⟨τ,δ,k,χ,c1,c2,c3,c4,c5,c6,c7,h0⟩ =>
    h3 O p hp hp2 τ δ k χ c1 c2 c3 c4 c5 c6 c7 u u₀ hm h0⟩
  · intro k a ζ L hL hP
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [a,k]
    have hk : (4*n) ≠ 0 := by omega
    have : NeZero (4*n) := ⟨hk⟩
    have hf : ((4*n:ℕ):ℂ) ≠ 0 := by exact_mod_cast hk
    have h := h1 n hn L (Complex.analyticOnNhd_univ_iff_differentiable.mpr hL) (fun s hs => by
      have e := hP s hs
      convert e using 4
      rename_i p hp
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      rw [card_eq])
    have ea : ((1+3*(4*n):ℕ):ℂ)=a := by simp only [a,k]; push_cast; ring
    have eζ : (fun z : ℂ => ∑' w : Submodule.span ℤ {((4*n:ℕ):ℂ),((4*n:ℕ):ℂ)*Complex.I},
        ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2))=ζ :=
      funext fun z => zeta_eq _ hf (fun l => (z-l)⁻¹+l⁻¹+z/l^2)
    have hU := U_eq (4*n) n a ζ
    rw [←hU,←ea,←eζ]
    exact h
  · intro hn ω M e1 e2 P hP
    have obg_10 := h2 n hn M e1 e2 P hP
    obtain ⟨B,hB⟩ := obg_10
    refine ⟨B,fun p hp hBp h4 hnd q hq => ?_⟩
    intro K Ω A T hT w z hz hzq O L
    have obg_11 := hB p hp hBp h4 hnd q hq hT w z hz hzq
    obtain ⟨r,h,hd,v,N,i1,i2,i3,-,rest⟩ := obg_11
    exact ⟨r,h,hd,v,N,i1,i2,i3,rest⟩

set_option maxHeartbeats 16000000 in
theorem consumer : H1 → (open _root_.Set _root_.MeasureTheory in open scoped _root_.ComplexConjugate _root_.Classical in (
  ∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let f : ℂ := (4*n:ℕ)
  let a : ℂ := (1+3*(4*n):ℕ)
  let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
  let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
  let U := ∑ v : ZMod (4*n) × ZMod (4*n),
    let b : GaussianInt := ⟨v.1.val,v.2.val⟩
    let m := b.norm.natAbs
    let χ : ℤ := if (⟨2,2⟩:GaussianInt) ∣ b-1 then
      (if Odd m then jacobiSym n m else 0) else 0
    (χ:ℂ)*(-conj (a*ζ (a*(b:ℂ))-a^2*ζ (b:ℂ)))
  ∀ L : ℂ→ℂ, AnalyticOnNhd ℂ L Set.univ → (∀ s : ℝ, 2<s →
    HasProd (fun p : Nat.Primes => if p.val ∣ 2*n then (1:ℂ) else
      letI : NeZero p.val := ⟨p.property.ne_zero⟩
      let t : ℤ := (p.val:ℤ)-(Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
        xy.2^2=xy.1^3-(n:ZMod p.val)^2*xy.1)).card
      let T : ℂ := (p.val:ℂ)^(-(s:ℂ))
      (1-(t:ℂ)*T+(p.val:ℂ)*T^2)⁻¹) (L s)) → (a^2-a)*L 1=U)) ∧ (set_option maxHeartbeats 1200000 in open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n : ℕ) (hn : 0<n), let ω : ℝ := ∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹;
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=I*(ω:ℂ) →
  ∀ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬IsOfFinAddOrder P →
  ∃ B : ℕ, ∀ p : ℕ, p.Prime → B<p → p%4=1 → ¬p∣2*n → ∀ q : GaussianInt, q.norm.natAbs=p →
  let K:=ℚ⟮I⟯;
  let Ω:=algebraicClosure K ℂ;
  let A (r : ℕ) := (let t:=M.ω₁/(q:ℂ)^r;
                    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val);
  let T:=A 1;
  ∀ hT:NumberField T, letI:=hT;
  ∀ (w:HeightOneSpectrum (𝓞 T)) (z:𝓞 T), z∈w.asIdeal → (((z:T):Ω):ℂ)=(q:ℂ) →
  let O:=w.adicCompletionIntegers T; let L:=w.adicCompletion T; let e (x:T):L:=x;
  ∃ (r:ℕ) (h:T≤A (r+1)), let D:=A (r+1);
    letI : Algebra T D:=(IntermediateField.inclusion h).toAlgebra;
    ∃ hd:NumberField D, letI:=hd;
    ∃ (v:HeightOneSpectrum (𝓞 D)) (N:Type) (hn:Field N), letI:=hn;
    ∃ hN:NumberField N, letI:=hN;
    ∃ g:Algebra D N, letI:=g;
    FiniteDimensional D N ∧ IsAbelianGalois D N ∧ (∀ i:InfinitePlace D,i.IsComplex) ∧
    (∀ s:HeightOneSpectrum (𝓞 D),s≠v → ∀ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver s.asIdeal →
      t.asIdeal.ramificationIdx (𝓞 D)=1) ∧
    ∀ (x:(𝓞 D)ˣ) (b:K),
    ∀ u u₀:Oˣ, ((u:O):L)=e (Algebra.norm T x.val.val) →
      ((u₀:O):L)=e (algebraMap K T b) →
    let V:=v.adicCompletion D;
    (∃ t:HeightOneSpectrum (𝓞 N),t.asIdeal.LiesOver v.asIdeal ∧ ∃ f:V→+*t.adicCompletion N,
      Continuous f ∧ (∀ c:D,f (c:V)=((algebraMap D N c:N):t.adicCompletion N)) ∧
      letI:Algebra V (t.adicCompletion N):=f.toAlgebra;
      ∃ y:(t.adicCompletion N)ˣ,Algebra.norm V (y:t.adicCompletion N)=(x.val.val:V)) →
    ∃ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
      Nonempty (ResidueField O≃+*ZMod p) ∧ (∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) ∧
      maximalIdeal O=Ideal.span {τ} ∧ δ τ-k*τ∈maximalIdeal O^2 ∧ orderOf (k:ZMod p)=p-1 ∧
      (∃ v:Oˣ,χ v≠0) ∧ (∀ v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) ∧ χ (u/u₀)=0)) ∧ (open _root_.Set _root_.MeasureTheory _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing in open scoped _root_.Classical _root_.NumberField in (
  ∀ (O:Type) [CommRing O] [IsDomain O] [IsLocalRing O] (p:ℕ),p.Prime → p≠2 →
  ∀ (τ:O) (δ:O≃+*O) (k:ℕ) (χ:Additive Oˣ→+ZMod p),
    Nonempty (ResidueField O≃+*ZMod p) → (∀c:O,∃y:O,(1+τ*y)^p=1+τ^p*c) →
    maximalIdeal O=Ideal.span {τ} → δ τ-k*τ∈maximalIdeal O^2 → orderOf (k:ZMod p)=p-1 →
    (∃v:Oˣ,χ v≠0) → (∀v:Oˣ,χ (Units.map δ.toMonoidHom v)=(k:ZMod p)*χ v) →
    ∀u u₀:Oˣ,maximalIdeal O=Ideal.span {(u:O)-(u₀:O)} → χ (u/u₀)≠0)) := by
  intro h
  unfold H1 at h
  obtain ⟨h12,h3⟩ := h
  refine ⟨?_,?_,fun O _ _ _ p hp hp2 τ δ k χ c1 c2 c3 c4 c5 c6 c7 u u₀ hm h0 =>
    h3 O p u u₀ hp hp2 hm ⟨τ,δ,k,χ,c1,c2,c3,c4,c5,c6,c7,h0⟩⟩
  · skip
    intro n hn f a Λ ζ U L hL hP
    have hk : (4*n) ≠ 0 := by omega
    have : NeZero (4*n) := ⟨hk⟩
    have hf : ((4*n:ℕ):ℂ) ≠ 0 := by exact_mod_cast hk
    have h := (h12 n).1 L (Complex.analyticOnNhd_univ_iff_differentiable.mp hL) (fun s hs => by
      have e := hP s hs
      convert e using 4
      rename_i p hp
      have : NeZero p.val := ⟨p.property.ne_zero⟩
      rw [card_eq])
    have ea : a=1+3*((4*n:ℕ):ℂ) := by simp only [a]; push_cast; ring
    have eζ : ζ=fun z : ℂ => ∑' w : GaussianInt, ((z-((4*n:ℕ):ℂ)*(w:ℂ))⁻¹+
        (((4*n:ℕ):ℂ)*(w:ℂ))⁻¹+z/(((4*n:ℕ):ℂ)*(w:ℂ))^2) :=
      funext fun z => zeta_eq _ hf (fun l => (z-l)⁻¹+l⁻¹+z/l^2)
    refine Eq.trans ?_ (U_eq (4*n) n a ζ).symm
    rw [ea,eζ]
    exact h
  · intro n hn ω M e1 e2 P hP
    have obg_12 := (h12 n).2 hn M e1 e2 P hP
    obtain ⟨B,hB⟩ := obg_12
    refine ⟨B,fun p hp hBp h4 hnd q hq => ?_⟩
    intro K Ω A T hT w z hz hzq O L e
    have obg_13 := hB p hp hBp h4 hnd q hq w z hz hzq
    obtain ⟨r,h,hd,v,N,i1,i2,i3,rest⟩ := obg_13
    refine ⟨r,h,hd,v,N,i1,i2,i3,?_,rest⟩
    exact fd _ N
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.B1

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.B2

set_option maxHeartbeats 16000000 in
theorem provider : (open _root_.Complex _root_.MeasureTheory _root_.Set in open scoped _root_.Classical _root_.ComplexConjugate in (
  ∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let a := 1+3*(4*n)
  let ω : ℝ := (∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹)
  let b (v : ZMod (4*n) × ZMod (4*n)) : GaussianInt := ⟨v.1.val,v.2.val⟩
  let χ (v : ZMod (4*n) × ZMod (4*n)) : ℤ :=
    let m := (b v).norm.natAbs
    if (⟨2,2⟩:GaussianInt) ∣ b v-1 then (if Odd m then jacobiSym n m else 0) else 0
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=Complex.I*(ω:ℂ) →
  let t (j : Fin a × Fin a) : ℂ := ((j.1.val:ℂ)*M.ω₁+(j.2.val:ℂ)*M.ω₂)/(a:ℂ)
  let D (z : ℂ) := ∏ j ∈ Finset.univ.filter (fun j => t j ∉ M.lattice),
    (M.weierstrassP z-M.weierstrassP (t j))
  let G (z : ℂ) := ∏ v ∈ Finset.univ.filter (fun v => χ v≠0),
    D (z+((ω/(4*n):ℝ):ℂ)*(b v:ℂ))^χ v
  let f : ℂ := (4*n:ℕ)
  let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
  let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
  let U := ∑ v : ZMod (4*n) × ZMod (4*n), (χ v:ℂ)*(-conj
    ((a:ℂ)*ζ ((a:ℂ)*(b v:ℂ))-(a:ℂ)^2*ζ (b v:ℂ)))
  ∀ r : ℚ, r≠0 → ((a:ℂ)^2-(a:ℂ))*((r:ℂ)*(ω:ℂ))=U → ∃ c : ℚ, c≠0 ∧ logDeriv G 0=(c:ℂ))) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.Classical _root_.NumberField _root_.IsMulCommutative in (
  ∀ (D N : Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N],
  ∀ (v : HeightOneSpectrum (𝓞 D)) (t : HeightOneSpectrum (𝓞 N)),
    t.asIdeal.LiesOver v.asIdeal → t.asIdeal.ramificationIdx (𝓞 D) = 1 →
    let V := v.adicCompletion D
    ∀ f : V →+* t.adicCompletion N, Continuous f →
      (∀ c : D, f (algebraMap D V c) = algebraMap N (t.adicCompletion N) (algebraMap D N c)) →
      letI : Algebra V (t.adicCompletion N) := f.toAlgebra
      ∀ u : (𝓞 D)ˣ, ∃ y : (t.adicCompletion N)ˣ,
        Algebra.norm V (y : t.adicCompletion N) = algebraMap D V u.val.val)) → H2 := by
  intro h1 h2 h3
  exact ⟨h1,h2,h3⟩

set_option maxHeartbeats 16000000 in
theorem consumer : H2 → (open _root_.Complex _root_.MeasureTheory _root_.Set in open scoped _root_.Classical _root_.ComplexConjugate in (
  ∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let a := 1+3*(4*n)
  let ω : ℝ := (∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹)
  let b (v : ZMod (4*n) × ZMod (4*n)) : GaussianInt := ⟨v.1.val,v.2.val⟩
  let χ (v : ZMod (4*n) × ZMod (4*n)) : ℤ :=
    let m := (b v).norm.natAbs
    if (⟨2,2⟩:GaussianInt) ∣ b v-1 then (if Odd m then jacobiSym n m else 0) else 0
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=Complex.I*(ω:ℂ) →
  let t (j : Fin a × Fin a) : ℂ := ((j.1.val:ℂ)*M.ω₁+(j.2.val:ℂ)*M.ω₂)/(a:ℂ)
  let D (z : ℂ) := ∏ j ∈ Finset.univ.filter (fun j => t j ∉ M.lattice),
    (M.weierstrassP z-M.weierstrassP (t j))
  let G (z : ℂ) := ∏ v ∈ Finset.univ.filter (fun v => χ v≠0),
    D (z+((ω/(4*n):ℝ):ℂ)*(b v:ℂ))^χ v
  let f : ℂ := (4*n:ℕ)
  let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
  let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
  let U := ∑ v : ZMod (4*n) × ZMod (4*n), (χ v:ℂ)*(-conj
    ((a:ℂ)*ζ ((a:ℂ)*(b v:ℂ))-(a:ℂ)^2*ζ (b v:ℂ)))
  ∀ r : ℚ, r≠0 → ((a:ℂ)^2-(a:ℂ))*((r:ℂ)*(ω:ℂ))=U → ∃ c : ℚ, c≠0 ∧ logDeriv G 0=(c:ℂ))) ∧ (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  ∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z)) ∧ (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.Classical _root_.NumberField _root_.IsMulCommutative in (
  ∀ (D N : Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N],
  ∀ (v : HeightOneSpectrum (𝓞 D)) (t : HeightOneSpectrum (𝓞 N)),
    t.asIdeal.LiesOver v.asIdeal → t.asIdeal.ramificationIdx (𝓞 D) = 1 →
    let V := v.adicCompletion D
    ∀ f : V →+* t.adicCompletion N, Continuous f →
      (∀ c : D, f (algebraMap D V c) = algebraMap N (t.adicCompletion N) (algebraMap D N c)) →
      letI : Algebra V (t.adicCompletion N) := f.toAlgebra
      ∀ u : (𝓞 D)ˣ, ∃ y : (t.adicCompletion N)ˣ,
        Algebra.norm V (y : t.adicCompletion N) = algebraMap D V u.val.val)) := by
  intro h
  exact h
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.B2

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.B3

section
open NumberField IsDedekindDomain IsLocalRing
open scoped NumberField Classical

lemma lt_one_iff (x : WithZero (Multiplicative ℤ)) : x < 1 ↔ x ≤ WithZero.exp (-1) := by
  rcases eq_or_ne x 0 with rfl|h
  · simp
  · obtain ⟨k,rfl⟩ : ∃ k : ℤ, x = WithZero.exp k := ⟨WithZero.log x,(WithZero.exp_log h).symm⟩
    rw [← WithZero.exp_zero,WithZero.exp_lt_exp,WithZero.exp_le_exp]
    omega

variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

lemma val_map (x : F) : Valued.v (algebraMap F (v.adicCompletion F) x) = v.valuation F x :=
  HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v x

lemma mem_max (z : v.adicCompletionIntegers F) :
    z ∈ maximalIdeal (v.adicCompletionIntegers F) ↔ Valued.v z.1 ≤ WithZero.exp (-1) := by
  rw [mem_maximalIdeal,mem_nonunits_iff,HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one,
    ← lt_one_iff]
  exact ⟨fun h => lt_of_le_of_ne z.2 h,fun h => h.ne⟩

lemma dvd_iff (a b : v.adicCompletionIntegers F) : a ∣ b ↔ Valued.v b.1 ≤ Valued.v a.1 :=
  (HeightOneSpectrum.adicCompletionIntegers.integers F v).dvd_iff_le

/-- A unit of the ring of integers has valuation one at every prime. -/
lemma val_unit (a : (𝓞 F)ˣ) : v.valuation F (a.val.val) = 1 := by
  have h1 : v.valuation F (algebraMap (𝓞 F) F a.val) ≤ 1 := v.valuation_le_one a.val
  have h2 : v.valuation F (algebraMap (𝓞 F) F a.inv) ≤ 1 := v.valuation_le_one a.inv
  have h3 : v.valuation F (algebraMap (𝓞 F) F a.val)*v.valuation F (algebraMap (𝓞 F) F a.inv)=1 := by
    rw [← map_mul,← map_mul,a.val_inv,map_one,map_one]
  change v.valuation F (algebraMap (𝓞 F) F a.val) = 1
  refine le_antisymm h1 ?_
  rw [← h3]
  exact mul_le_of_le_one_right' h2

/-- Two elements of a number field, the first of valuation one at `v`, lift to units of the completed
integers whose difference generates the maximal ideal exactly when their difference is a uniformizer. -/
lemma V_iff (x y : F) (hx : v.valuation F x = 1) :
    (let O := v.adicCompletionIntegers F
     let L := v.adicCompletion F
     ∃ u b : Oˣ, ((u:O):L)=algebraMap F L x ∧ ((b:O):L)=algebraMap F L y ∧
       maximalIdeal O=Ideal.span {(u:O)-(b:O)}) ↔ v.valuation F (x-y)=WithZero.exp (-1) := by
  let O := v.adicCompletionIntegers F
  let L := v.adicCompletion F
  change (∃ u b : Oˣ, ((u:O):L)=algebraMap F L x ∧ ((b:O):L)=algebraMap F L y ∧
    maximalIdeal O=Ideal.span {(u:O)-(b:O)}) ↔ _
  have key : Valued.v (algebraMap F L x-algebraMap F L y)=v.valuation F (x-y) := by
    rw [← map_sub]; exact val_map F v _
  constructor
  · rintro ⟨u,b,hu,hb,hm⟩
    rw [← key,← hu,← hb]
    have e : ((u:O):L)-((b:O):L)=(((u:O)-(b:O):O):L) := rfl
    rw [e]
    apply le_antisymm
    · exact (mem_max F v _).mp (hm ▸ Ideal.subset_span rfl)
    · have obg_14 := HeightOneSpectrum.valuedAdicCompletion_surjective F v (WithZero.exp (-1))
      obtain ⟨ϖ,hϖ⟩ := obg_14
      have hmem : ϖ ∈ O := (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr (by
        rw [hϖ]; exact ((lt_one_iff _).mpr le_rfl).le)
      have h1 : (⟨ϖ,hmem⟩ : O) ∈ maximalIdeal O := (mem_max F v _).mpr hϖ.le
      rw [hm,Ideal.mem_span_singleton] at h1
      have h2 := (dvd_iff F v _ _).mp h1
      rwa [hϖ] at h2
  · intro h
    rw [← key] at h
    have hx' : Valued.v (algebraMap F L x)=1 := by rw [val_map,hx]
    have hy' : Valued.v (algebraMap F L y)=1 := by
      rw [← hx']
      apply Valuation.map_eq_of_sub_lt
      rw [← Valuation.map_neg,neg_sub,h,hx']
      exact (lt_one_iff _).mpr le_rfl
    let u₀ : O := ⟨algebraMap F L x,hx'.le⟩
    let b₀ : O := ⟨algebraMap F L y,hy'.le⟩
    have iu : IsUnit u₀ := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hx'
    have ib : IsUnit b₀ := HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hy'
    refine ⟨iu.unit,ib.unit,rfl,rfl,?_⟩
    ext z
    rw [mem_max,Ideal.mem_span_singleton,dvd_iff,← h]
    rfl

lemma fd (D M : Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M] :
    FiniteDimensional D M := Module.Finite.of_restrictScalars_finite ℚ D M

lemma prod_fin (k : ℕ) [NeZero k] (G : ℕ → ℕ → ℂ) :
    ∏ v : ZMod k × ZMod k, G v.1.val v.2.val = ∏ v : Fin k × Fin k, G v.1 v.2 := by
  cases k with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ k => rfl

lemma odd_norm {b : GaussianInt} (h : (⟨2,2⟩ : GaussianInt) ∣ b-1) : Odd b.norm.natAbs := by
  obtain ⟨c,hc⟩ := h
  have hb : b = 1+⟨2,2⟩*c := by rw [←hc]; ring
  rw [Int.natAbs_odd,hb]
  refine ⟨2*(c.re-c.im)^2+2*(c.re-c.im)+2*(c.re+c.im)^2,?_⟩
  simp [Zsqrtd.norm_def]
  ring

/-- The product over the residues modulo `k` with nonzero character is the product over all pairs of
`Fin k`, and the test for an odd norm is implied by the congruence modulo `2+2i`. -/
lemma G_eq (k n : ℕ) [NeZero k] (D : ℂ → ℂ) (c : ℂ) :
    (fun z : ℂ => ∏ v ∈ Finset.univ.filter (fun v : ZMod k × ZMod k =>
        (let b : GaussianInt := ⟨v.1.val,v.2.val⟩
         let m := b.norm.natAbs
         if (⟨2,2⟩:GaussianInt) ∣ b-1 then (if Odd m then jacobiSym n m else 0) else 0) ≠ 0),
      D (z+c*(((⟨v.1.val,v.2.val⟩:GaussianInt)):ℂ))^
        (let b : GaussianInt := ⟨v.1.val,v.2.val⟩
         let m := b.norm.natAbs
         if (⟨2,2⟩:GaussianInt) ∣ b-1 then (if Odd m then jacobiSym n m else 0) else 0)) =
    fun z : ℂ => ∏ v : Fin k × Fin k, D (z+c*(((⟨v.1,v.2⟩:GaussianInt)):ℂ))^
      (if (⟨2,2⟩:GaussianInt) ∣ (⟨v.1,v.2⟩:GaussianInt)-1 then
        jacobiSym n (⟨v.1,v.2⟩:GaussianInt).norm.natAbs else 0) := by
  funext z
  refine Eq.trans (Finset.prod_filter_of_ne ?_) ?_
  · intro v _ h h0
    exact h (by rw [h0,zpow_zero])
  refine (prod_fin k (fun x y => D (z+c*(((⟨x,y⟩:GaussianInt)):ℂ))^
    (let b : GaussianInt := ⟨x,y⟩
     let m := b.norm.natAbs
     if (⟨2,2⟩:GaussianInt) ∣ b-1 then (if Odd m then jacobiSym n m else 0) else 0))).trans
    (Finset.prod_congr rfl fun v _ => ?_)
  dsimp only
  by_cases h : (⟨2,2⟩ : GaussianInt) ∣ (⟨(v.1:ℕ),(v.2:ℕ)⟩ : GaussianInt)-1
  · rw [if_pos h,if_pos h,if_pos (odd_norm h)]
  · rw [if_neg h,if_neg h]

lemma mod_four (q : GaussianInt) (hp : q.norm.natAbs.Prime) (h3 : 3 < q.norm.natAbs) :
    q.norm.natAbs%4=1 := by
  have hs : ∀ a : ℤ, a^2%4=0 ∨ a^2%4=1 := fun a => by
    rcases Int.even_or_odd' a with ⟨k,rfl|rfl⟩ <;> ring_nf <;> omega
  have hn : q.norm=q.re^2+q.im^2 := by simp [Zsqrtd.norm_def]; ring
  have ho : q.norm.natAbs%2=1 := by
    rcases hp.eq_two_or_odd with h|h <;> omega
  have h1 := hs q.re
  have h2 := hs q.im
  have h4 := sq_nonneg q.re
  have h5 := sq_nonneg q.im
  omega
end

set_option maxHeartbeats 16000000 in
theorem provider : (open _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing _root_.Set _root_.MeasureTheory in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let a := 1+3*(4*n)
  let ω : ℝ := (∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹)
  let b (v : ZMod (4*n) × ZMod (4*n)) : GaussianInt := ⟨v.1.val,v.2.val⟩
  let χ (v : ZMod (4*n) × ZMod (4*n)) : ℤ :=
    let m := (b v).norm.natAbs
    if (⟨2,2⟩:GaussianInt) ∣ b v-1 then (if Odd m then jacobiSym n m else 0) else 0
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=Complex.I*(ω:ℂ) →
  let t (j : Fin a × Fin a) : ℂ := ((j.1.val:ℂ)*M.ω₁+(j.2.val:ℂ)*M.ω₂)/(a:ℂ)
  let D (z : ℂ) := ∏ j ∈ Finset.univ.filter (fun j => t j ∉ M.lattice),
    (M.weierstrassP z-M.weierstrassP (t j))
  let G (z : ℂ) := ∏ v ∈ Finset.univ.filter (fun v => χ v≠0),
    D (z+((ω/(4*n):ℝ):ℂ)*(b v:ℂ))^χ v
  (n%8=1 ∨ n%8=3) → (Squarefree n ∧ 1<n) → ∀ c : ℚ, c≠0 → logDeriv G 0=(c:ℂ) → ∀ B : ℕ,
  ∃ p : ℕ, p.Prime ∧ B<p ∧ 3<p ∧ p%4=1 ∧ ¬p∣2*n ∧ ∃ q : GaussianInt, q.norm.natAbs=p ∧
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let A (r : ℕ) :=
    let t:=M.ω₁/(q:ℂ)^r
    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  let T:=A 1
  let V (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F) :=
    let O:=v.adicCompletionIntegers F
    let L:=v.adicCompletion F
    ∃ u b : Oˣ, ((u:O):L)=algebraMap F L x ∧ ((b:O):L)=algebraMap F L y ∧
      maximalIdeal O=Ideal.span {(u:O)-(b:O)}
  ∃ hT : NumberField T, letI:=hT;
    ∃ (w : HeightOneSpectrum (𝓞 T)) (z : 𝓞 T), z∈w.asIdeal ∧ (((z:T):Ω):ℂ)=(q:ℂ) ∧
    ∃ (a : (𝓞 T)ˣ) (b : K), @V T _ hT w a.val.val (algebraMap K T b) ∧
      ∀ r : ℕ, ∃ h : T≤A (r+1), letI : Algebra T (A (r+1)):=(IntermediateField.inclusion h).toAlgebra;
        ∃ x : (𝓞 (A (r+1)))ˣ, Algebra.norm T x.val.val=a.val.val)) → (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z) →
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  Nonempty ((Aˣ ⧸ P M) ≃* Gal(M/D)) ∧ (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) ∧ (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1))) → H3 := by
  intro h1 h2
  unfold H3
  intro P
  refine ⟨?_,?_⟩
  · intro n a ω b χ M e1 e2 ℘ t D h8 hsq h1n c hc hG B
    have hn : 0 < n := by omega
    have : NeZero (4*n) := ⟨by omega⟩
    have obg_15 := h1 n hn M e1 e2 h8 ⟨hsq,h1n⟩ c hc
      ((congrArg (fun G : ℂ → ℂ => logDeriv G 0) (G_eq (4*n) n D ((ω/(4*n):ℝ):ℂ))).trans hG) B.toNat
    obtain ⟨p,hp,hBp,-,-,-,q,hq,hT,w,z,hz,hzq,a',b',hV,hr⟩ := obg_15
    have hq0 : (q.norm.natAbs:ℤ)=q.norm := Int.natAbs_of_nonneg (GaussianInt.norm_nonneg q)
    refine ⟨q,Int.prime_iff_natAbs_prime.mpr (hq ▸ hp),by omega,hT,w,z,hz,hzq,a',b',?_,hr⟩
    exact (V_iff _ w _ _ (val_unit _ w a')).mp hV
  · intro hX
    have obg_16 := h2 (fun D N _ _ _ _ _ _ _ g hg => hX D N g hg)
    obtain ⟨hY,hZ⟩ := obg_16
    refine ⟨fun D M _ _ _ _ _ _ => have := fd D M; hY D M,?_⟩
    intro m hm v n q z hz h1 hw hq hl
    exact hZ m hm v n z h1 hw hq hl hz

set_option maxHeartbeats 16000000 in
theorem consumer : H3 → (open _root_.Complex _root_.NumberField _root_.IsDedekindDomain _root_.IntermediateField _root_.IsLocalRing _root_.Set _root_.MeasureTheory in open scoped _root_.Classical _root_.NumberField in (
  ∀ (n : ℕ) (hn : 0<n),
  letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
  let a := 1+3*(4*n)
  let ω : ℝ := (∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹)
  let b (v : ZMod (4*n) × ZMod (4*n)) : GaussianInt := ⟨v.1.val,v.2.val⟩
  let χ (v : ZMod (4*n) × ZMod (4*n)) : ℤ :=
    let m := (b v).norm.natAbs
    if (⟨2,2⟩:GaussianInt) ∣ b v-1 then (if Odd m then jacobiSym n m else 0) else 0
  ∀ M : PeriodPair, M.ω₁=(ω:ℂ) → M.ω₂=Complex.I*(ω:ℂ) →
  let t (j : Fin a × Fin a) : ℂ := ((j.1.val:ℂ)*M.ω₁+(j.2.val:ℂ)*M.ω₂)/(a:ℂ)
  let D (z : ℂ) := ∏ j ∈ Finset.univ.filter (fun j => t j ∉ M.lattice),
    (M.weierstrassP z-M.weierstrassP (t j))
  let G (z : ℂ) := ∏ v ∈ Finset.univ.filter (fun v => χ v≠0),
    D (z+((ω/(4*n):ℝ):ℂ)*(b v:ℂ))^χ v
  (n%8=1 ∨ n%8=3) → (Squarefree n ∧ 1<n) → ∀ c : ℚ, c≠0 → logDeriv G 0=(c:ℂ) → ∀ B : ℕ,
  ∃ p : ℕ, p.Prime ∧ B<p ∧ 3<p ∧ p%4=1 ∧ ¬p∣2*n ∧ ∃ q : GaussianInt, q.norm.natAbs=p ∧
  let K:=ℚ⟮I⟯
  let Ω:=algebraicClosure K ℂ
  let A (r : ℕ) :=
    let t:=M.ω₁/(q:ℂ)^r
    (adjoin K {M.weierstrassP t,M.derivWeierstrassP t/2}).comap (algebraicClosure K ℂ).val
  let T:=A 1
  let V (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x y : F) :=
    let O:=v.adicCompletionIntegers F
    let L:=v.adicCompletion F
    ∃ u b : Oˣ, ((u:O):L)=algebraMap F L x ∧ ((b:O):L)=algebraMap F L y ∧
      maximalIdeal O=Ideal.span {(u:O)-(b:O)}
  ∃ hT : NumberField T, letI:=hT;
    ∃ (w : HeightOneSpectrum (𝓞 T)) (z : 𝓞 T), z∈w.asIdeal ∧ (((z:T):Ω):ℂ)=(q:ℂ) ∧
    ∃ (a : (𝓞 T)ˣ) (b : K), @V T _ hT w a.val.val (algebraMap K T b) ∧
      ∀ r : ℕ, ∃ h : T≤A (r+1), letI : Algebra T (A (r+1)):=(IntermediateField.inclusion h).toAlgebra;
        ∃ x : (𝓞 (A (r+1)))ˣ, Algebra.norm T x.val.val=a.val.val)) ∧ (open _root_.NumberField _root_.IsDedekindDomain in open scoped _root_.NumberField _root_.Classical _root_.TensorProduct _root_.IsMulCommutative in (
  (∀(D N:Type)[Field D][NumberField D][Field N][NumberField N][Algebra D N]
   [FiniteDimensional D N][IsGalois D N](g:Gal(N/D)),(∀ s,s∈Subgroup.zpowers g) →
   let A:=AdeleRing (𝓞 D) D
   let T:=A⊗[D]N
   let P:=(Units.map (algebraMap D A).toMonoidHom).range ⊔ (Units.map (Algebra.norm A (S:=T))).range
   let q:=QuotientGroup.mk' (Units.map (Algebra.TensorProduct.includeRight (R:=D) (A:=A) (B:=N)).toMonoidHom).range
   let a(s:Gal(N/D)):=Units.mapEquiv (Algebra.TensorProduct.congr (AlgEquiv.refl (R:=A) (A₁:=A)) s).toMulEquiv
   P.index=Module.finrank D N ∧ ∀ z:Tˣ,(∏ s:Gal(N/D),q (a s z))=1 → ∃ y:Tˣ,q (a g y / y)=q z) →
  (∀ (D M:Type) [Field D] [NumberField D] [Field M] [NumberField M] [Algebra D M]
  [FiniteDimensional D M] [IsAbelianGalois D M], let A:=AdeleRing (𝓞 D) D
  let P (B:Type) [Field B] [Algebra D B] := (Units.map (algebraMap D A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[D]B))).range
  Nonempty ((Aˣ ⧸ P M) ≃* Gal(M/D)) ∧ (P M).index=Module.finrank D M ∧ ∀ E F:IntermediateField D M, E⊔F=⊤ → P M=P E ⊓ P F) ∧ (∀ (m : ℕ), (2 < m) → ∀ (v:HeightOneSpectrum (𝓞 ℚ)) (n:ℕ),
  let A:=AdeleRing (𝓞 ℚ) ℚ
  ∀ z:Aˣ, z.val.1=1 → (∀ w:HeightOneSpectrum (𝓞 ℚ), w≠v → z.val.2 w=1) →
  v.asIdeal.absNorm.Coprime m → -WithZero.log (Valued.v (z.val.2 v))=(n:ℤ) →
  z∈(Units.map (algebraMap ℚ A).toMonoidHom).range ⊔
    (Units.map (Algebra.norm A (S:=A⊗[ℚ]CyclotomicField m ℚ))).range →
  m ∣ v.asIdeal.absNorm ^ n - 1))) := by
  intro h
  unfold H3 at h
  obtain ⟨h1,h2⟩ := h
  refine ⟨?_,?_⟩
  · intro n hn a ω b χ M e1 e2 t D G h8 hsq c hc hG B
    have : NeZero (4*n) := ⟨by omega⟩
    have obg_17 := h1 n M e1 e2 h8 hsq.1 hsq.2 c hc
      ((congrArg (fun G : ℂ → ℂ => logDeriv G 0) (G_eq (4*n) n D ((ω/(4*n):ℝ):ℂ))).symm.trans hG)
      ((B+3+2*n:ℕ):ℤ)
    obtain ⟨q,hpr,hB,hT,w,z,hz,hzq,a',b',hv,hr⟩ := obg_17
    have hp := Int.prime_iff_natAbs_prime.mp hpr
    have hq0 : (q.norm.natAbs:ℤ)=q.norm := Int.natAbs_of_nonneg (GaussianInt.norm_nonneg q)
    have h3 : 3 < q.norm.natAbs := by omega
    refine ⟨q.norm.natAbs,hp,by omega,h3,mod_four q hp h3,fun hd => ?_,q,rfl,hT,w,z,hz,hzq,a',b',?_,hr⟩
    · have := Nat.le_of_dvd (by omega) hd
      omega
    · exact (V_iff _ w _ _ (val_unit _ w a')).mpr hv
  · intro hX
    have obg_18 := h2 (fun D N _ _ _ _ _ _ g hg => have := fd D N; hX D N g hg)
    obtain ⟨hY,hZ⟩ := obg_18
    refine ⟨fun D M _ _ _ _ _ _ _ => hY D M,?_⟩
    intro m hm v n A z h1 hw hq hl hz
    exact hZ m hm v n z hz h1 hw hq hl
end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2.B3

namespace OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_R3.H3 :=
  fun h1 h2 h3 h4 =>
    (G1.glue (B1.consumer h1).1 (B2.consumer h2).1 (B3.consumer h3).1 (G2.glue (B1.consumer h1).2.1 (B1.consumer h1).2.2 (G3.glue (B2.consumer h2).2.1 (B3.consumer h3).2 h4.1 h4.2) (B2.consumer h2).2.2))

end OMA.R_CongruentNumber_Tunnell_odd_R3_H3_R2
