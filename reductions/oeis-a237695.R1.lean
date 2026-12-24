import OMAStatements.S_oeis_a237695
import Mathlib
-- Problem: A237695: Maximum length of a +- 1 sequence of discrepancy n
-- Reduction oeis-a237695.R1 of oeis-a237695
-- Credit: @gearashi
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c105b9ba5ecb2fb4a274f29894cdea056c3da215/reductions/Erdos67.erdos_67.R2.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/tree/c105b9ba5ecb2fb4a274f29894cdea056c3da215 (files named below)
/-!
# The finite discrepancy theorem from Tao's two theorems, in four parts

If for some `C` no length `N` worked, a limit of bad sequences along an ultrafilter would be one infinite sequence of
signs with all sums at most `C`. Tao's argument (arXiv 1509.05363) excludes it with two theorems, both for completely
multiplicative functions with values on the unit circle: his logarithmically averaged nonasymptotic two-point Elliott
theorem (Theorem 1.5) and his generalized Borwein-Choi-Coons theorem (Section 4).

The statements `H1`, `H2`, `H3` and `H4` are the parts from which these two theorems follow; each is described at its
definition. The Fourier reduction, the passage to a limit law, the van der Corput step and the assembly of the parts are
proved here.

Most of this file is not new. It repeats accepted files of this repository for Erdős Problem 67 (the Erdős discrepancy
problem), because a proof for one problem cannot import the files of another. With `E` for
`Erdos67.erdos_67.R2.H2.R1.H1` the repeated files are the reductions
E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1, E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1,
E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1.H1.R1, E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1,
E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1, E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1,
E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1, E.R1 and the proofs E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1,
E.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H2.

Changes: merged into one file, one copy of repeated lemmas, unused lemmas dropped, shorter names and layout, named
hypotheses in slow `nlinarith` calls, no private definitions.
-/

namespace OMA.R_oeis_a237695_R1

section
open Finset (Icc Ioc)
open Real (log exp sqrt)
open Complex (I)
open scoped Classical

/--
* **Small-`Q_{v, H}` integral (`𝒰_S`)**: `∫_{𝒰_S} |Q_{v, H} R_{v, H}|^2 ≤ C / (log X)^199`.
* **Brun–Titchmarsh** (short-interval prime count): `π(B) - π(A) ≤ C * (B - A) / log(B - A)` for `2 ≤ B - A`, bounding
  the diagonal and near off-diagonal `|t₁ - t₂| ≤ H_U`.
* Euler–Maclaurin summation for the zeta function.
* Tao's generalized Borwein–Choi–Coons theorem (Tao 2016, Section 4): no probability distribution over completely
  multiplicative functions with values on the unit circle and bounded mean square partial sums is pretentious with
  probability `1 - ε` for every `ε > 0`.
-/
def H1 : Prop :=
  (∃C P₀ X₁:ℝ,0<C∧∀X P₁ Q₁ T:ℝ,X₁≤X→ P₀≤P₁→ log Q₁^(480:ℕ)≤P₁→ P₁≤Q₁→ Q₁≤exp (sqrt (log X))→1≤T→ T≤X/2→ let Pj:=fun j:ℕ=> if j=1 then P₁ else exp ((j:ℝ)^(4*j)*log Q₁^(j-1)*log P₁); let Qj:=fun j:ℕ=> if j=1 then Q₁ else exp ((j:ℝ)^(4*j+2)*log Q₁^j); let Jset:=(Icc 1 ⌊sqrt (log X)⌋₊).filter (fun j=> Qj j≤exp (sqrt (log X))); let PU:=exp (log X^(9799/10000:ℝ)); let QU:=exp (log X/log (log X)); let HU:=log X^(201/10000:ℝ);∀f b:ℕ→ ℂ,(∀n,‖f n‖≤1)→(∀n,‖b n‖≤1)→∀T₁:Set ℝ,MeasurableSet T₁→ T₁ ⊆ Set.Icc (-T) T→ let sm:=fun (j:ℕ) (t:ℝ)=> let Hj:=(j:ℝ)^2*P₁^(1/12:ℝ)/log Q₁^(1/3:ℝ);∀v∈Icc ⌊Hj*log (Pj j)⌋₊ ⌊Hj*log (Qj j)⌋₊,‖∑p∈(Icc ⌈max (Pj j) (exp ((v:ℝ)/Hj))⌉₊ ⌊min (Qj j) (exp (((v+1:ℕ):ℝ)/Hj))⌋₊).filter Nat.Prime,f p*(p:ℂ)^(-(1+I*t))‖≤exp (-(1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ))))*(v:ℝ)/Hj);∀v∈Icc ⌊HU*log PU⌋₊ ⌊HU*log QU⌋₊,let Qp:=fun t:ℝ=>∑p∈(Icc ⌈max PU (exp ((v:ℝ)/HU))⌉₊ ⌊min QU (exp (((v+1:ℕ):ℝ)/HU))⌋₊).filter Nat.Prime,f p*(p:ℂ)^(-(1+I*t));∫t in {t∈T₁ | (∀j∈Jset,¬ sm j t)∧‖Qp t‖<1/log X^(100:ℕ)},‖Qp t*∑m∈Icc ⌈X*exp (-(v:ℝ)/HU)⌉₊ ⌊2*X*exp (-(v:ℝ)/HU)⌋₊,b m*(m:ℂ)^(-(1+I*t))‖^2≤C/log X^(199:ℕ)) ∧
  (∃C:ℝ,0<C∧∀A B:ℝ,2≤A→2≤B-A→(((Icc ⌈A⌉₊ ⌊B⌋₊).filter Nat.Prime).card:ℝ)≤C*(B-A)/log (B-A)) ∧
  (∃C:ℝ,0<C∧∀σ τ:ℝ,1/2≤σ→ σ≤2→3≤|τ|→‖riemannZeta (σ+I*τ)-∑n∈Icc 1 ⌊|τ|^2⌋₊,(n:ℂ)^(-((σ:ℂ)+I*(τ:ℂ)))‖≤C) ∧
  (let mulEval:(ℕ→ Metric.sphere (0:ℂ) 1)→ ℕ→ ℂ:=fun z n=> if n=0 then 0 else n.factorization.prod fun p a=> (z p).1^a;∀(μ:MeasureTheory.ProbabilityMeasure (ℕ→ Metric.sphere (0:ℂ) 1)) (B:ℝ),0≤B→(∀n:ℕ,∫z,‖∑k∈Icc 1 n,mulEval z k‖^2 ∂(μ:MeasureTheory.Measure (ℕ→ Metric.sphere (0:ℂ) 1))≤B)→(∀ε:ℝ,0<ε→∃Q:ℝ,1≤Q∧∀X:ℕ,Q≤(X:ℝ)→(μ:MeasureTheory.Measure (ℕ→ Metric.sphere (0:ℂ) 1)) {z:ℕ→ Metric.sphere (0:ℂ) 1 | ¬∃(q:ℕ) (χ:DirichletCharacter ℂ q) (t:ℝ),1≤q∧(q:ℝ)≤Q∧|t|≤Q*(X:ℝ)∧∑p∈(Icc 1 X).filter Nat.Prime,(1-(mulEval z p*star (χ (p:ZMod q))*Complex.exp (-I*t*log (p:ℝ))).re)/(p:ℝ)≤Q}≤ENNReal.ofReal ε)→ False)

/--
* Large-values cardinality bound `|𝒯_L| ≤ exp((log X)^(1/40))` for 1-well-spaced `𝒯_L ⊆ 𝒰_L`.
* Classical de la Vallée Poussin PNT `|ψ(x) - x| ≤ C * x / (log x)^45`.
* Integral Halász bound for multiplicative functions supported on `gcd(n, 6) = 1`: `∫_{e^2}^x ‖S(y)‖ / y^2 dy ≤ C * log
  x * (exp (-M) * (M + 1) + 1 / T)`.
* **Prime reciprocal density and Green–Tao/Selberg `L⁴` restriction for primes** (Lemma 3.5 of Tao 2016): on `P_H = {p
  prime : δ H / 2 ≤ p ≤ δ H}`, the reciprocal sum `∑_{p ∈ P_H} 1 / p` is comparable to `1 / log H` and the discrete `L⁴`
  moment `∑_{k < H} ‖∑_{p ∈ P_H} (1/p) e(-k p / H)‖⁴ ≪_δ 1 / (log H)⁴`.
* (assumed for what follows) the exponential sum bound behind the Richert type bound.
* (assumed for what follows) Euler–Maclaurin summation for the zeta function.
* a Richert type bound for the Riemann zeta function near the line `Re s = 1`.
-/
def H2 : Prop :=
  (∃ X₁ : ℝ, ∀ X T : ℝ, X₁≤X → 1≤T → T≤X/2 → let PU := exp (log X^(9799/10000:ℝ)); let QU := exp (log X/log (log X)); let HU := log X^(201/10000:ℝ); ∀ f : ℕ → ℂ, (∀ n, ‖f n‖≤1) → ∀ v ∈ Icc ⌊HU*log PU⌋₊ ⌊HU*log QU⌋₊, ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, t ∈ Set.Icc (-T) T ∧ 1/log X^(100:ℕ)≤‖∑ p ∈ (Icc ⌈max PU (exp ((v:ℝ)/HU))⌉₊ ⌊min QU (exp (((v + 1:ℕ):ℝ)/HU))⌋₊).filter Nat.Prime, f p*(p:ℂ)^(-(1 + I*t))‖) → (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) → (𝒯.card:ℝ)≤exp (log X^(1/40:ℝ))) ∧
  (∃ C : ℝ, 0<C ∧ ∀ x : ℝ, 3≤x → |∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n - x|≤C*x/log x^(45:ℕ)) ∧
  (∃ C x₀ : ℝ, 0<C ∧ ∀ x T M : ℝ, x₀≤x → 1≤T → T≤log x → 0≤M → ∀ h : ℕ → ℂ, h 1 = 1 → (∀ m n : ℕ, Nat.Coprime m n → h (m*n) = h m*h n) → (∀ n : ℕ, ‖h n‖≤1) → (∀ n : ℕ, 2 ∣ n ∨ 3 ∣ n → h n = 0) → (∀ τ : ℝ, |τ|≤T → M≤∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - (h p*Complex.exp (-I*τ*log (p:ℝ))).re)/(p:ℝ)) → ∫ y in Set.Icc (exp 2) x, ‖∑ n ∈ Icc 1 ⌊y⌋₊, h n‖/y^2≤C*log x*(exp (-M)*(M + 1) + 1/T)) ∧
  (∀ δ : ℝ, 0<δ → δ≤1/4 → ∃ (C:ℝ) (H₀:ℕ), 0<C ∧ 2≤H₀ ∧ ∀ H : ℕ, H₀≤H → let P_H : Finset ℕ := (Icc (Nat.ceil (δ*(H:ℝ)/2)) (Nat.floor (δ*(H:ℝ)))).filter Nat.Prime; 1/(4*log (H:ℝ))≤(∑ p ∈ P_H, (1:ℝ)/(p:ℝ)) ∧ (∑ p ∈ P_H, (1:ℝ)/(p:ℝ))≤2/log (H:ℝ) ∧ ∑ k ∈ Finset.range H, ‖∑ p ∈ P_H, ((1:ℂ)/(p:ℂ))*Complex.exp (-2*Real.pi*I*((k:ℂ)*(p:ℂ)/(H:ℂ)))‖^4≤C/log (H:ℝ)^4) ∧
  ((∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ (τ:ℝ) (N M:ℕ), 3 ≤ |τ| → 2≤N → N≤M → M≤2*N → (N:ℝ) ≤ |τ|^2 → ‖∑ n ∈ Ioc N M, (n:ℂ)^(-I*(τ:ℂ))‖≤C*(N:ℝ)*exp (-c*(log (N:ℝ))^3/(log |τ|)^2)) →
  (∃ C : ℝ, 0<C ∧ ∀ σ τ : ℝ, 1/2≤σ → σ≤2 → 3 ≤ |τ| → ‖riemannZeta (σ + I*τ) - ∑ n ∈ Icc 1 ⌊|τ|^2⌋₊, (n:ℂ)^(-((σ:ℂ) + I*(τ:ℂ)))‖≤C) →
  (∃ B C : ℝ, 0<B ∧ 0<C ∧ ∀ σ τ : ℝ, 1/2≤σ → σ≤2 → 3 ≤ |τ| → ‖riemannZeta (σ + I*τ)‖≤C*|τ|^(B*(max (1 - σ) 0)^(3/2:ℝ))*log |τ|))

/--
* Mertens second theorem and prime-power `Λ` bound.
* **Tao's entropy decrement and bilinear Hoeffding decoupling** (Section 3 of Tao 2016): for any `h ≥ 1`, `δ ∈ (0,
  1/4]`, `η > 0`, and `H₀ ≥ 2`, there exist `H₁ ≥ H₀` and `A ≥ 1` such that for any `X ≥ A` and any 1-bounded `g : ℕ →
  ℂ`, there is a scale `H ∈ [H₀, H₁]` where replacing `1_{p ∣ n + j}` by `1 / p` in the prime-averaged bilinear form
  changes the logarithmic expectation by at most `η H / log H`.
* (assumed for what follows) a Richert type bound for the Riemann zeta function near the line `Re s = 1`.
* **Tent-weighted Vinogradov–Korobov prime exponential sum**: for `exp((log T)^(97/100)) ≤ A ≤ B ≤ 2 A`, `A / log T ≤ Δ
  ≤ A / 4`, and `1 ≤ |τ| ≤ T`, `‖∑_{p ∈ [A - Δ, B + Δ]} w(p) p^{-i τ}‖ ≤ C * (A^2 / (Δ τ^2 log A) + A exp(-(log
  T)^(1/20)))`, bounding the far off-diagonal `H_U < |t₁ - t₂| ≤ X`.
* Large frequency: `(log X)^20 < |α| ≤ 2 * X`.
* (assumed for what follows) Brun–Titchmarsh prime count in short intervals `(u, u + h]`: `#{p prime : u < p ≤ u + h} ≤
  C * h / log h` for `u ≥ 2`, `h ≥ 2`.
* (assumed for what follows) Integral Halász bound for multiplicative functions supported on `gcd(n, 6) = 1`: `∫_{e^2}^x
  ‖S(y)‖ / y^2 dy ≤ C * log x * (exp (-M) * (M + 1) + 1 / T)`.
* Standard Halász theorem for a single 1-bounded multiplicative function `h`.
-/
def H3 : Prop :=
  ((∀a b:ℕ,2≤a→ a≤b→|∑p∈(Ioc a b).filter Nat.Prime,(1:ℝ)/(p:ℝ)-log (log (b:ℝ)/log (a:ℝ))|≤160/log (a:ℝ))∧(∀N:ℕ,∑n∈(Icc 1 N).filter (fun n=> ¬ n.Prime),ArithmeticFunction.vonMangoldt n/(n:ℝ)≤40)) ∧
  (∀(h:ℕ),1≤h→∀(δ η:ℝ),0<δ→ δ≤1/4→0<η→∀H₀:ℕ,2≤H₀→∃(H₁:ℕ) (A:ℝ),H₀≤H₁∧1≤A∧∀X:ℕ,A≤(X:ℝ)→∀g:ℕ→ ℂ,(∀n:ℕ,‖g n‖≤1)→∃H∈Icc H₀ H₁,let P_H:Finset ℕ:=(Icc (Nat.ceil (δ*(H:ℝ)/2)) (Nat.floor (δ*(H:ℝ)))).filter Nat.Prime; let L:ℝ:=∑n∈Icc (Nat.sqrt X+1) X,(1:ℝ)/(n:ℝ); ‖(1/(L:ℂ))*∑n∈Icc (Nat.sqrt X+1) X,(1/(n:ℂ))*∑p∈P_H,∑j∈Icc 1 H,if j+p*h≤H then ((if p ∣ n+j then (1:ℂ) else 0)-1/(p:ℂ))*g (n+j)*star (g (n+j+p*h)) else 0‖≤η*(H:ℝ)/log (H:ℝ)) ∧
  ((∃B C:ℝ,0<B∧0<C∧∀σ τ:ℝ,1/2≤σ→ σ≤2→3≤|τ|→‖riemannZeta (σ+I*τ)‖≤C*|τ|^(B*(max (1-σ) 0)^(3/2:ℝ))*log |τ|) →
  (∃C T₀:ℝ,0<C∧∀T A B Δ τ:ℝ,T₀≤T→ exp (log T^(97/100:ℝ))≤A→ A≤B→ B≤2*A→ A/log T≤Δ→ Δ≤A/4→1≤|τ|→|τ|≤T→‖∑p∈(Icc ⌈A-Δ⌉₊ ⌊B+Δ⌋₊).filter Nat.Prime,((max 0 (min 1 (min (((p:ℝ)-(A-Δ))/Δ) (((B+Δ)-(p:ℝ))/Δ))):ℝ):ℂ)*(p:ℂ)^(-I*τ)‖≤C*(A^2/(Δ*τ^2*log A)+A*exp (-log T^(1/20:ℝ)))) ∧
  (∃C X₁:ℝ,0<C∧∀X α:ℝ,X₁≤X→ log X^(20:ℕ)< |α|→|α|≤2*X→(1210/10000:ℝ)*log (log X)-C≤∑p∈(Icc 1 ⌊X⌋₊).filter Nat.Prime,(1- |Real.cos (α*log (p:ℝ)/2)|)/(p:ℝ)) ∧
  ((∃C:ℝ,0<C∧∀u h:ℝ,2≤u→2≤h→(((Icc 1 ⌊u+h⌋₊).filter (fun p=> Nat.Prime p∧u<(p:ℝ))).card:ℝ)≤C*h/log h) →
  (∃C x₀:ℝ,0<C∧∀x T M:ℝ,x₀≤x→1≤T→ T≤log x→0≤M→∀h:ℕ→ ℂ,h 1=1→(∀m n:ℕ,Nat.Coprime m n→ h (m*n)=h m*h n)→(∀n:ℕ,‖h n‖≤1)→(∀n:ℕ,2 ∣ n∨3 ∣ n→ h n=0)→(∀τ:ℝ,|τ|≤T→ M≤∑p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(1-(h p*Complex.exp (-I*τ*log (p:ℝ))).re)/(p:ℝ))→∫y in Set.Icc (exp 2) x,‖∑n∈Icc 1 ⌊y⌋₊,h n‖/y^2≤C*log x*(exp (-M)*(M+1)+1/T)) →
  (∃C x₀:ℝ,0<C∧∀x T M:ℝ,x₀≤x→1≤T→ T≤log x→0≤M→∀h:ℕ→ ℂ,h 1=1→(∀m n:ℕ,Nat.Coprime m n→ h (m*n)=h m*h n)→(∀n:ℕ,‖h n‖≤1)→(∀τ:ℝ,|τ|≤T→ M≤∑p∈(Icc 1 ⌊x⌋₊).filter Nat.Prime,(1-(h p*Complex.exp (-I*τ*log (p:ℝ))).re)/(p:ℝ))→‖∑n∈Icc 1 ⌊x⌋₊,h n‖≤C*x*(exp (-M)*(M+1)+1/T))))

/--
* the exponential sum bound behind the Richert type bound.
* Brun–Titchmarsh prime count in short intervals `(u, u + h]`: `#{p prime : u < p ≤ u + h} ≤ C * h / log h` for `u ≥ 2`,
  `h ≥ 2`.
* (assumed for what follows) **Exceptional set `𝒰`**: bounded via large-value / Halász–Montgomery estimates + MRT Lemma
  A.5.
* **Matomäki–Radziwiłł–Tao Fourier uniformity in short intervals** (Proposition 2.4 of Tao 2016; Theorem 2.3 of
  Matomäki–Radziwiłł–Tao 2015): non-pretentious `S¹`-valued completely multiplicative functions have small
  logarithmically averaged short-interval exponential sums uniformly in the frequency `α ∈ ℝ`.
-/
def H4 : Prop :=
  (∃c C:ℝ,0<c∧0<C∧∀(τ:ℝ) (N M:ℕ),3≤|τ|→2≤N→ N≤M→ M≤2*N→(N:ℝ)≤|τ|^2→‖∑n∈Ioc N M,(n:ℂ)^(-I*(τ:ℂ))‖≤C*(N:ℝ)*exp (-c*(log (N:ℝ))^3/(log |τ|)^2)) ∧
  (∃C:ℝ,0<C∧∀u h:ℝ,2≤u→2≤h→(((Icc 1 ⌊u+h⌋₊).filter (fun p=> Nat.Prime p∧u<(p:ℝ))).card:ℝ)≤C*h/log h) ∧
  ((∃C P₀ X₁:ℝ,0<C∧∀X P₁ Q₁ T:ℝ,X₁≤X→ P₀≤P₁→ log Q₁^(480:ℕ)≤P₁→ P₁≤Q₁→ Q₁≤exp (sqrt (log X))→1≤T→ T≤X/2→ let Pj:ℕ→ ℝ:=fun j=> if j=1 then P₁ else exp ((j:ℝ)^(4*j)*log Q₁^(j-1)*log P₁); let Qj:ℕ→ ℝ:=fun j=> if j=1 then Q₁ else exp ((j:ℝ)^(4*j+2)*log Q₁^j); let Jset:=(Icc 1 ⌊sqrt (log X)⌋₊).filter (fun j=> Qj j≤exp (sqrt (log X))); let S:Set ℕ:={n | X≤n∧(n:ℝ)≤2*X∧∀j≥1,Qj j≤exp (sqrt (log X))→∃p,p.Prime∧p ∣ n∧Pj j≤p∧(p:ℝ)≤Qj j};∀f:ℕ→ ℂ,f 1=1→(∀m n,f (m*n)=f m*f n)→(∀n,‖f n‖≤1)→∀t₁:ℝ,|t₁|≤X→ let dF:ℝ→ ℝ:=fun t=>∑p∈(Icc 1 ⌊X⌋₊).filter Nat.Prime,(1-(f p*Complex.exp (-I*t*log (p:ℝ))).re)/(p:ℝ); (∀t,|t|≤X→ dF t₁≤dF t)→ let T₁:Set ℝ:=if (1/8:ℝ)*log (log X)≤dF t₁ then Set.Icc (-T) T else {t∈Set.Icc (-T) T | log X^(1/16:ℝ)< |t-t₁|}; let sm:ℕ→ ℝ→ Prop:=fun j t=> let Hj:=(j:ℝ)^2*P₁^(1/12:ℝ)/log Q₁^(1/3:ℝ); let αj:=1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ)));∀v∈Icc ⌊Hj*log (Pj j)⌋₊ ⌊Hj*log (Qj j)⌋₊,‖∑p∈(Icc ⌈max (Pj j) (exp ((v:ℝ)/Hj))⌉₊ ⌊min (Qj j) (exp (((v+1:ℕ):ℝ)/Hj))⌋₊).filter Nat.Prime,f p*(p:ℂ)^(-(1+I*t))‖≤exp (-αj*(v:ℝ)/Hj);∫t in {t∈T₁ | ∀j∈Jset,¬ sm j t},‖∑n∈Icc ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+I*t))‖^2≤C*(T/(X/Q₁)+1)*(1/log X^(1/50:ℝ))) →
  (∀η:ℝ,0<η→∃H₀:ℕ,2≤H₀∧∀H₁:ℕ,H₀≤H₁→∃A:ℝ,1≤A∧∀X:ℕ,A≤(X:ℝ)→∀H∈Icc H₀ H₁,∀z:ℕ→ Metric.sphere (0:ℂ) 1,let g:ℕ→ ℂ:=fun n=> if n=0 then 0 else n.factorization.prod fun p e=> (z p).1^e; (∀(q:ℕ) (χ:DirichletCharacter ℂ q) (t:ℝ),1≤q→(q:ℝ)≤A→|t|≤A*(X:ℝ)→ A<∑p∈(Icc 1 X).filter Nat.Prime,(1-(g p*star (χ (p:ZMod q))*Complex.exp (-I*t*log (p:ℝ))).re)/(p:ℝ))→∀α:ℝ,∑n∈Icc (Nat.sqrt X+1) X,(1/((H:ℝ)*(n:ℝ)))*‖∑j∈Icc 1 H,g (n+j)*Complex.exp (2*Real.pi*I*α*(j:ℂ))‖≤η*log (X:ℝ)))

end

section
open ArithmeticFunction renaming vonMangoldt_apply_prime→ba,vonMangoldt_nonneg→Ą
open Complex renaming I→Ã,abs_re_le_norm→Υ,conj_I→bB,conj_natCast→Š,conj_ofReal→ŉ,cpow_def_of_ne_zero→ā,exp_add→Ę,exp_conj→aH,exp→Æ,log→Ź,mul_conj'→ϋ,normSq_eq_norm_sq→bU,norm_conj→ϊ,norm_exp_ofReal_mul_I→ì,norm_natCast→é,norm_real→Č,ofReal_exp→bA,ofReal_log→Τ,ofReal_mul→d',ofReal_natCast→Ĳ,ofReal_pow→d_,re_le_norm→Ρ,star_def→Ė
open Continuous renaming mul→Ϯ
open ContinuousOn renaming intervalIntegrable_of_Icc→ν
open ENNReal renaming ofReal→bz
open Filter renaming hyperfilter→bG
open Filter.Eventually renaming of_forall→ò
open Finset renaming Icc_eq_empty→ř,Icc→Á,Ico→Χ,Ioc→Ø,abs_sum_le_sum_abs→ı,card_eq_zero→dN,card_filter_le→c1,card_le_card_of_injOn→a_,card_le_card→ī,card_pos→a9,disjoint_filter→Φ,disjoint_left→Ŀ,filter_eq_empty_iff→Ř,filter_subset→ľ,measurableSet_biInter→κ,mem_Icc→Ä,mem_Ico→ao,mem_Ioc→Ĉ,mem_biUnion→eg,mem_coe→bF,mem_filter→Å,mem_image→ď,mem_insert_of_mem→Ϩ,mem_insert→à,mem_powersetCard→ĩ,mem_powerset→ķ,mem_product→bE,mem_range→ė,mem_union→ģ,mem_univ→Ē,mul_sum→Ð,prod_congr→an,prod_eq_one→ef,prod_mul_distrib→ϲ,prod_nonneg→ee,range→Ý,subset_univ→ec,sum_add_distrib→ċ,sum_bij→ŗ,sum_comm→ÿ,sum_congr→Ç,sum_const→ø,sum_empty→Ď,sum_eq_single→aQ,sum_eq_zero→eb,sum_filter_add_sum_filter_not→ϟ,sum_filter→ĝ,sum_image→ŭ,sum_insert→è,sum_le_sum_of_subset_of_nonneg→Î,sum_le_sum→Ê,sum_mul_sq_le_sq_mul_sq→aL,sum_mul→ć,sum_nonneg→ô,sum_range_succ→Ċ,sum_singleton→ϕ,sum_sub_distrib→ú,sum_subset→ύ,sum_union_inter→cS,sum_union→ĭ,univ→í
open HasCompactSupport renaming of_compactSpace→ŋ
open Int renaming add_one_le_iff→cd
open MeasureTheory renaming IntegrableOn→Ě,Integrable→Ű,Measure→Ŏ,ProbabilityMeasure→ť,integral_Icc_eq_integral_Ioc→Ő,integral_add→ũ,integral_const_mul→ê,integral_finset_sum→Ϟ,integral_nonneg→al,setIntegral_mono_on→į,setIntegral_mono_set→Ũ
open MeasureTheory.MeasureSpace renaming volume→Þ
open Metric renaming sphere→Û
open MulZeroClass renaming mul_zero→dE
open Nat renaming Prime→Ó,add_sub_cancel→Ī,card_Icc→Ň,cast_mul→bT,cast_ne_zero→Ϥ,cast_nonneg→ë,cast_ofNat→d9,cast_one→dp,cast_sub→ņ,ceil_le→ğ,ceil_lt_add_one→bD,ceil_pos→Ĵ,div_add_mod→ό,factorial→ð,floor_le→ü,floor_mono→Ť,floor_natCast→aF,le_ceil→ŕ,le_div_iff_mul_le→Ĺ,le_floor_iff→ă,le_induction→ş,le_of_dvd→cP,le_sqrt→cw,le_succ→ϝ,lt_floor_add_one→Ă,mod_lt→dn,mul_div_cancel'→ĕ,pos_of_ne_zero→đ,pow_le_pow_right→d8,prime_dvd_prime_iff_eq→Ŵ,sqrt_le→bk,sqrt→È,sub_add_cancel→ak,sub_le→a5,sub_one_lt_floor→Ž,support_factorization→ϧ
open NeZero renaming ne→cv
open NormOneClass renaming norm_one→bS
open Real renaming abs_cos_le_one→Η,abs_sin_le_one→bw,add_one_le_exp→Ï,exp_add→ļ,exp_le_exp→ö,exp_log→û,exp_nat_mul→Ń,exp_neg→ι,exp_one_lt_d9→ĳ,exp_pos→Ñ,exp→Â,fourier_real_eq_integral_exp_smul→dM,hasDerivAt_log→bv,log_div→ý,log_exp→á,log_le_log_iff→Ϧ,log_le_log→Ì,log_le_sub_one_of_pos→Õ,log_mul→c0,log_nonneg→ĥ,log_pos→ě,log_pow→η,log_rpow→a4,log_sqrt→ž,log→À,mul_self_sqrt→Ų,norm_eq_abs→Ş,norm_of_nonneg→Ġ,one_le_exp→υ,pi→Ò,rpow_add→Į,rpow_def_of_pos→Ħ,rpow_le_rpow_of_exponent_le→Ô,rpow_le_rpow→Ļ,rpow_mul→ϭ,rpow_natCast→ĺ,rpow_one→eA,rpow_pos_of_pos→þ,sin→as,sqrt_le_sqrt→Ś,sqrt_pos→š,sqrt→Ë,sum_le_exp_of_nonneg→Ģ
open RingHomCompTriple renaming comp_apply→dm
open Set renaming Icc→ś,Ico→Ū,indicator_of_mem→ĉ,indicator_of_notMem→ó,mem_setOf_eq→ϣ,uIcc_of_le→d7
open Star renaming star→Í
open ZMod renaming card→cR,val_injective→ű,val_natCast_of_lt→ł,val_zero→ez
open _root_ renaming ContinuousOn→Θ,Continuous→ň,DirichletCharacter→aG,Disjoint→ρ,Finset→ù,Fin→Ÿ,HasDerivAt→bx,IntervalIntegrable→cQ,MeasurableSet→Ŷ,NeZero→aE,ZMod→â,abs_add_le→d6,abs_div→cu,abs_le→Ο,abs_mul→ζ,abs_nonneg→Ϭ,abs_of_nonneg→Ĭ,abs_of_nonpos→dl,abs_of_pos→ħ,abs_sub_comm→ϱ,add_le_add→Ķ,continuous_const→İ,continuous_finsetSum→ϫ,continuous_finset_sum→Ż,div_eq_mul_inv→Œ,div_le_div_iff₀→Ĕ,div_le_div_of_nonneg_left→ñ,div_le_div_of_nonneg_right→Ù,div_le_div₀→ap,div_le_iff₀→Ā,div_le_one→Ņ,div_nonneg→Ξ,div_pos→Ζ,dvd_mul_of_dvd_right→bR,dvd_mul_right→bC,if_neg→ū,if_pos→ů,le_div_iff₀→Ĥ,le_max_left→ä,le_max_right→ß,le_rfl→cc,le_trans→Ö,lt_of_lt_of_le→ç,lt_or_gt_of_ne→aZ,map_mul→ϰ,measurableSet_le→dD,measurable_const→bu,mem_sphere_zero_iff_norm→dk,mul_add→d5,mul_assoc→ϯ,mul_comm→ţ,mul_le_mul_of_nonneg_left→É,mul_le_mul_of_nonneg_right→Ú,mul_le_mul→Ľ,mul_left_cancel₀→aD,mul_ne_zero→cZ,mul_nonneg→Ů,mul_one_div_cancel→cO,mul_one→ġ,mul_pow→d4,norm_add_le→aK,norm_div→Ţ,norm_mul→õ,norm_nonneg→ē,norm_sub_le→cY,norm_sum_le→ą,norm_zero→ϙ,nsmul_eq_mul→Đ,one_div_le_one_div_of_le→Ü,one_le_div→cN,one_le_pow₀→dj,one_mul→Ŕ,pow_le_pow_left₀→ã,pow_le_pow_right₀→aj,pow_pos→d3,pow_succ→dC,smul_eq_mul→aJ,sq_nonneg→Ć,sq_pos_of_pos→di,starRingEnd→î,sub_nonneg→aC,sub_self→aY,zero_le_one→ŵ
open intervalIntegral renaming integral_of_le→ő,norm_integral_le_of_norm_le_const→ar
section
open Filter Finset Complex
open scoped Topology Classical BigOperators
lemma eV(z:ℕ→Û (0:ℂ) 1)(a b:ℕ):(if a*b=0 then(0:ℂ)else(a*b).factorization.prod fun p e=>(z p).1^e)=(if a=0 then(0:ℂ)else a.factorization.prod fun p e=>(z p).1^e)*(if b=0 then(0:ℂ)else b.factorization.prod fun p e=>(z p).1^e):=by
 by_cases ha:a=0;·simp[ha]
 by_cases hb:b=0;·simp[hb]
 have bM:a*b≠0:=cZ ha hb;simp only[ha,hb,bM,↓reduceIte,Nat.factorization_mul ha hb];exact Finsupp.prod_add_index' (fun _=>pow_zero _) (fun _ _ _=>pow_add _ _ _)
lemma cg(z:ℕ→Û (0:ℂ) 1){n:ℕ}(hn:1≤n):‖if n=0 then(0:ℂ)else n.factorization.prod fun p e=>(z p).1^e‖=1:=by rw[ū (by omega:n≠0),Finsupp.prod,norm_prod];exact ef fun p _=>by rw[norm_pow,dk.mp (z p).2,one_pow]
lemma cf(z:ℕ→Û (0:ℂ) 1)(n:ℕ):‖if n=0 then(0:ℂ)else n.factorization.prod fun p e=>(z p).1^e‖≤1:=by
 by_cases hn:n=0;·simp[hn]
 ·rw[cg z (by omega)]
lemma aT(r:ℝ):‖Æ (2*Ò*Ã*(r:ℂ))‖=1:=by
 have:2*(Ò:ℂ)*Ã*(r:ℂ)=((2*Ò*r:ℝ):ℂ)*Ã:=by push_cast;ring
 rw[this,ì]
lemma f6(k:ℤ):Æ (2*Ò*Ã*(k:ℂ))=1:=by
 have:2*(Ò:ℂ)*Ã*(k:ℂ)=(k:ℂ)*(2*Ò*Ã):=by ring
 rw[this,Complex.exp_int_mul_two_pi_mul_I]
lemma ϵ{H:ℕ}[aE H](r:â H):(∑j:â H,Æ (2*Ò*Ã*(((r.val:ℕ):ℂ)*((j.val:ℕ):ℂ)/(H:ℂ))))=if r=0 then(H:ℂ)else 0:=by
 have hH:1≤H:=đ (cv H);have gZ:(H:ℂ)≠0:=by exact_mod_cast(show H≠0 by omega)
 by_cases hr:r=0;·subst hr;simp only[ez,Nat.cast_zero,zero_mul,zero_div,dE,Complex.exp_zero,ø,Finset.card_univ,cR,Đ,ġ,↓reduceIte]
 ·rw[ū hr];set ω:ℂ:=Æ (2*Ò*Ã*(((r.val:ℕ):ℂ)/(H:ℂ)));have mS:ω≠1:=by
   intro h1;rw[Complex.exp_eq_one_iff]at h1;obtain⟨k,hk⟩:=h1;have wn:(2*Ò*Ã:ℂ)≠0:=by simp[Real.pi_ne_zero,Complex.I_ne_zero]
   have eZ:((r.val:ℕ):ℂ)/(H:ℂ)=(k:ℂ):=by
    apply aD wn;calc 2*Ò*Ã*(((r.val:ℕ):ℂ)/(H:ℂ))=(k:ℂ)*(2*Ò*Ã):=hk
    _=2*Ò*Ã*(k:ℂ):=by ring
   have be:((r.val:ℕ):ℂ)=(k:ℂ)*(H:ℂ):=(div_eq_iff gZ).mp eZ;have sk:(r.val:ℤ)=k*(H:ℤ):=by exact_mod_cast be
   have pm:0<r.val:=đ fun h0=>hr (by rw[←ZMod.natCast_zmod_val r,h0,Nat.cast_zero]);have kY:r.val<H:=r.val_lt;have eF:0<k:=by nlinarith
   have wW:k<1:=by nlinarith
   omega
  have iu:∑j:â H,Æ (2*Ò*Ã*(((r.val:ℕ):ℂ)*((j.val:ℕ):ℂ)/(H:ℂ)))=∑k∈Ý H,ω^k:=by
   refine ŗ (fun j _=>j.val) ?_ ?_ ?_ ?_;·intro j _;exact ė.mpr j.val_lt
   ·intro ŀ _ ō _ h;exact ű H h
   ·intro k hk;refine⟨(k:â H),Ē _,ł (ė.mp hk)⟩
   ·intro j _;dsimp[ω];rw[←Complex.exp_nat_mul];congr 1;ring
  rw[iu,geom_sum_eq mS];have uw:ω^H=1:=by
   dsimp[ω];rw[←Complex.exp_nat_mul];have:(H:ℂ)*(2*Ò*Ã*(((r.val:ℕ):ℂ)/(H:ℂ)))=2*Ò*Ã*(((r.val:ℤ):ℂ)):=by push_cast;field_simp[gZ]
   rw[this,f6]
  rw[uw,aY,zero_div]
lemma av{H:ℕ}[aE H](a b:ℤ):Æ (2*Ò*Ã*((((a:â H).val:ℕ):ℂ)*(b:ℂ)/(H:ℂ)))=Æ (2*Ò*Ã*((a:ℂ)*(b:ℂ)/(H:ℂ))):=by
 have hH:1≤H:=đ (cv H);have gZ:(H:ℂ)≠0:=by exact_mod_cast(show H≠0 by omega)
 have eY:(((a:â H).val:ℤ):â H)=(a:â H):=by simp
 have cK:(H:ℤ)∣(((a:â H).val:ℤ)-a):=by rwa[←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
 obtain⟨q,hq⟩:=cK;have Ϡ:2*Ò*Ã*((((a:â H).val:ℕ):ℂ)*(b:ℂ)/(H:ℂ))=2*Ò*Ã*((a:ℂ)*(b:ℂ)/(H:ℂ))+2*Ò*Ã*(((q*b:ℤ):ℂ)):=by
  have x3:(((a:â H).val:ℕ):ℂ)=(a:ℂ)+(H:ℂ)*(q:ℂ):=by
   have:(((a:â H).val:ℤ):ℂ)=(a:ℂ)+(H:ℂ)*(q:ℂ):=by exact_mod_cast(show((a:â H).val:ℤ)=a+(H:ℤ)*q by linarith)
   simpa using this
  rw[x3];push_cast;field_simp[gZ]
 rw[Ϡ,Ę,f6,ġ]
lemma a6{H:ℕ}[aE H](x:â H→ℂ):∑ξ:â H,‖(1/(H:ℂ))*∑j:â H,x j*Æ (-2*Ò*Ã*(((j.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)))‖^2=(1/(H:ℝ))*∑j:â H,‖x j‖^2:=by
 have hH:1≤H:=đ (cv H);have gZ:(H:ℂ)≠0:=by exact_mod_cast(show H≠0 by omega)
 apply Complex.ofReal_injective;push_cast;have cH:∀z:ℂ,(‖z‖:ℂ)^2=z*Í z:=fun z=>by rw[Ė,ϋ]
 simp_rw[cH];have m6:∀(j ξ:â H),Í (Æ (-2*Ò*Ã*(((j.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ))))=Æ (2*Ò*Ã*(((j.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ))):=by intro j ξ;rw[Ė,←aH];congr 1;simp only[map_neg,ϰ,map_div₀,map_ofNat,ŉ,bB,Š];ring
 have pb:Í (H:ℂ)=(H:ℂ):=by rw[Ė,Š]
 have er:∀ξ:â H,((1/(H:ℂ))*∑j:â H,x j*Æ (-2*Ò*Ã*(((j.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ))))*Í ((1/(H:ℂ))*∑j:â H,x j*Æ (-2*Ò*Ã*(((j.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ))))=(1/((H:ℂ)^2))*∑ŀ:â H,∑ō:â H,(x ŀ*Í (x ō))*Æ (2*Ò*Ã*((((ō-ŀ).val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ))):=by
  intro ξ;rw[star_mul',star_div₀,star_one,pb,star_sum];let s₁:ℂ:=∑ŀ:â H,x ŀ*Æ (-2*Ò*Ã*(((ŀ.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)));let s₂:ℂ:=∑ō:â H,Í (x ō*Æ (-2*Ò*Ã*(((ō.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ))));have be:(1/(H:ℂ))*s₁*((1/(H:ℂ))*s₂)=(1/((H:ℂ)^2))*(s₁*s₂):=by ring
  change(1/(H:ℂ))*s₁*((1/(H:ℂ))*s₂)=_;rw[be];congr 1;dsimp only[s₁,s₂];rw[ć];refine Ç rfl fun ŀ _=>?_;rw[Ð];refine Ç rfl fun ō _=>?_;rw[star_mul',m6];have am:Æ (-2*Ò*Ã*(((ŀ.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)))*Æ (2*Ò*Ã*(((ō.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)))=Æ (2*Ò*Ã*((((ō-ŀ).val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ))):=by
   rw[←Ę];have bZ:(((ō.val:ℤ)-(ŀ.val:ℤ):ℤ):â H)=ō-ŀ:=by simp
   have eY:=av (H:=H) ((ō.val:ℤ)-(ŀ.val:ℤ)) (ξ.val:ℤ);rw[bZ]at eY;simp only[Int.cast_natCast]at eY;rw[eY];congr 1;push_cast;ring
  calc x ŀ*Æ (-2*Ò*Ã*(((ŀ.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)))*(Í (x ō)*Æ (2*Ò*Ã*(((ō.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ))))=(x ŀ*Í (x ō))*(Æ (-2*Ò*Ã*(((ŀ.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)))*Æ (2*Ò*Ã*(((ō.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)))):=by ring
  _=_:=by rw[am]
 simp_rw[er,←Ð];rw[ÿ];have fp:∀ŀ:â H,∑ξ:â H,∑ō:â H,(x ŀ*Í (x ō))*Æ (2*Ò*Ã*((((ō-ŀ).val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)))=(H:ℂ)*(x ŀ*Í (x ŀ)):=by
  intro ŀ;rw[ÿ];calc∑ō:â H,∑ξ:â H,(x ŀ*Í (x ō))*_=∑ō:â H,(x ŀ*Í (x ō))*∑ξ:â H,Æ (2*Ò*Ã*((((ō-ŀ).val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ))):=by refine Ç rfl fun ō _=>(Ð _ _ _).symm
  _=∑ō:â H,(x ŀ*Í (x ō))*(if ō-ŀ=0 then(H:ℂ)else 0):=by refine Ç rfl fun ō _=>by rw[ϵ]
  _=(x ŀ*Í (x ŀ))*(H:ℂ):=by
   rw[aQ ŀ];·simp
   ·intro ō _ bJ;rw[ū (sub_ne_zero.mpr bJ),dE]
   ·intro h;exact absurd (Ē ŀ) h
  _=(H:ℂ)*(x ŀ*Í (x ŀ)):=ţ _ _
 simp_rw[fp,←Ð];field_simp[gZ]
lemma aR{H:ℕ}[aE H](Ι Ε:â H→ℂ)(d:ℕ):∑j:â H,Ι j*Ε (j+(d:â H))=(H:ℂ)*∑ξ:â H,((1/(H:ℂ))*∑j:â H,Ι j*Æ (-2*Ò*Ã*(((j.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ))))*((1/(H:ℂ))*∑j:â H,Ε j*Æ (2*Ò*Ã*(((j.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ))))*Æ (-2*Ò*Ã*((d:ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ))):=by
 have hH:1≤H:=đ (cv H);have gZ:(H:ℂ)≠0:=by exact_mod_cast(show H≠0 by omega)
 have er:∀ξ:â H,((1/(H:ℂ))*∑ŀ:â H,Ι ŀ*Æ (-2*Ò*Ã*(((ŀ.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ))))*((1/(H:ℂ))*∑ō:â H,Ε ō*Æ (2*Ò*Ã*(((ō.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ))))*Æ (-2*Ò*Ã*((d:ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)))=(1/((H:ℂ)^2))*∑ŀ:â H,∑ō:â H,(Ι ŀ*Ε ō)*Æ (2*Ò*Ã*((((ō-(ŀ+(d:â H))).val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ))):=by
  intro ξ;let s₁:ℂ:=∑ŀ:â H,Ι ŀ*Æ (-2*Ò*Ã*(((ŀ.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)));let s₂:ℂ:=∑ō:â H,Ε ō*Æ (2*Ò*Ã*(((ō.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)));let ed:ℂ:=Æ (-2*Ò*Ã*((d:ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)));have io:(1/(H:ℂ))*s₁*((1/(H:ℂ))*s₂)*ed=(1/((H:ℂ)^2))*((s₁*s₂)*ed):=by ring
  change(1/(H:ℂ))*s₁*((1/(H:ℂ))*s₂)*ed=_;rw[io];congr 1;dsimp only[s₁,s₂,ed];rw[ć,ć];refine Ç rfl fun ŀ _=>?_;rw[Ð,ć];refine Ç rfl fun ō _=>?_;have am:Æ (-2*Ò*Ã*(((ŀ.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)))*Æ (2*Ò*Ã*(((ō.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)))*Æ (-2*Ò*Ã*((d:ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)))=Æ (2*Ò*Ã*((((ō-(ŀ+(d:â H))).val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ))):=by
   rw[←Ę,←Ę];have bZ:(((ō.val:ℤ)-(ŀ.val:ℤ)-(d:ℤ):ℤ):â H)=ō-(ŀ+(d:â H)):=by simp[sub_sub]
   have eY:=av (H:=H) ((ō.val:ℤ)-(ŀ.val:ℤ)-(d:ℤ)) (ξ.val:ℤ);rw[bZ]at eY;simp only[Int.cast_natCast]at eY;rw[eY];congr 1;push_cast;ring
  calc Ι ŀ*Æ (-2*Ò*Ã*(((ŀ.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)))*(Ε ō*Æ (2*Ò*Ã*(((ō.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ))))*Æ (-2*Ò*Ã*((d:ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)))=(Ι ŀ*Ε ō)*(Æ (-2*Ò*Ã*(((ŀ.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)))*Æ (2*Ò*Ã*(((ō.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)))*Æ (-2*Ò*Ã*((d:ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)))):=by ring
  _=_:=by rw[am]
 simp_rw[er,←Ð];rw[ÿ];have fp:∀ŀ:â H,∑ξ:â H,∑ō:â H,(Ι ŀ*Ε ō)*Æ (2*Ò*Ã*((((ō-(ŀ+(d:â H))).val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)))=(H:ℂ)*(Ι ŀ*Ε (ŀ+(d:â H))):=by
  intro ŀ;rw[ÿ];calc∑ō:â H,∑ξ:â H,(Ι ŀ*Ε ō)*_=∑ō:â H,(Ι ŀ*Ε ō)*∑ξ:â H,Æ (2*Ò*Ã*((((ō-(ŀ+(d:â H))).val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ))):=by refine Ç rfl fun ō _=>(Ð _ _ _).symm
  _=∑ō:â H,(Ι ŀ*Ε ō)*(if ō-(ŀ+(d:â H))=0 then(H:ℂ)else 0):=by refine Ç rfl fun ō _=>by rw[ϵ]
  _=(Ι ŀ*Ε (ŀ+(d:â H)))*(H:ℂ):=by
   rw[aQ (ŀ+(d:â H))];·simp
   ·intro ō _ bJ;rw[ū (sub_ne_zero.mpr bJ),dE]
   ·intro h;exact absurd (Ē _) h
  _=(H:ℂ)*(Ι ŀ*Ε (ŀ+(d:â H))):=ţ _ _
 simp_rw[fp,←Ð];field_simp[gZ]
lemma Α{a b:ℕ}(ha:1≤a)(bM:a≤b):À ((b+1:ℕ):ℝ)-À (a:ℝ)≤(∑n∈Á a b,(1:ℝ)/(n:ℝ))∧(∑n∈Á a b,(1:ℝ)/(n:ℝ))≤1/(a:ℝ)+À (b:ℝ)-À (a:ℝ):=by
 have jW:∀n:ℕ,1≤n→À ((n+1:ℕ):ℝ)-À (n:ℝ)≤1/(n:ℝ):=by
  intro n hn;have ϩ:(0:ℝ)<(n:ℝ):=by exact_mod_cast hn
  rw[←ý (by positivity) ϩ.ne'];calc À (((n+1:ℕ):ℝ)/(n:ℝ))≤((n+1:ℕ):ℝ)/(n:ℝ)-1:=Õ (by positivity)
  _=1/(n:ℝ):=by push_cast;field_simp[ϩ.ne'];ring
 have xV:∀n:ℕ,2≤n→1/(n:ℝ)≤À (n:ℝ)-À ((n-1:ℕ):ℝ):=by
  intro n hn;have ϩ:(0:ℝ)<(n:ℝ):=by exact_mod_cast(show 0<n by omega)
  have i2:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast(show 0<n-1 by omega)
  rw[←ý ϩ.ne' i2.ne'];have ek:=Õ (Ζ i2 ϩ);have u6:-À (((n-1:ℕ):ℝ)/(n:ℝ))=À ((n:ℝ)/((n-1:ℕ):ℝ)):=by rw[←Real.log_inv,inv_div]
  have Ŭ:1-((n-1:ℕ):ℝ)/(n:ℝ)=1/(n:ℝ):=by
   have bZ:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw[ņ (by omega:1≤n),dp]
   rw[bZ];field_simp[ϩ.ne'];ring
  linarith
 constructor
 ·have fU:∀k:ℕ,À ((a+k+1:ℕ):ℝ)-À (a:ℝ)≤∑n∈Á a (a+k),(1:ℝ)/(n:ℝ):=by
   intro k;induction k with
   |zero=>simpa using jW a ha
   |succ k ih=>
    have ϐ:Á a (a+(k+1))=insert (a+k+1) (Á a (a+k)):=by ext m;simp only[Ä,à];omega
    have oh:a+k+1∉Á a (a+k):=by rw[Ä];omega
    rw[ϐ,è oh];have a7:=jW (a+k+1) (by omega);have:a+(k+1)+1=a+k+1+1:=by omega
    rw[this];linarith
  have:=fU (b-a);rwa[Nat.add_sub_of_le bM]at this
 ·have fU:∀k:ℕ,∑n∈Á a (a+k),(1:ℝ)/(n:ℝ)≤1/(a:ℝ)+À ((a+k:ℕ):ℝ)-À (a:ℝ):=by
   intro k;induction k with
   |zero=>simp
   |succ k ih=>
    have ϐ:Á a (a+(k+1))=insert (a+k+1) (Á a (a+k)):=by ext m;simp only[Ä,à];omega
    have oh:a+k+1∉Á a (a+k):=by rw[Ä];omega
    rw[ϐ,è oh];have a7:=xV (a+k+1) (by omega);have Ŭ:a+k+1-1=a+k:=by omega
    have kW:a+(k+1)=a+k+1:=by omega
    rw[Ŭ]at a7;rw[kW];linarith
  have:=fU (b-a);rwa[Nat.add_sub_of_le bM]at this
lemma dw{X s:ℕ}(hX:16≤X)(hs:s≤È X)(f:ℕ→ℂ)(hf:∀n,‖f n‖≤1):‖(∑n∈Á (È X+1) X,f (n+s)/(n:ℂ))-(∑n∈Á (È X+1) X,f n/(n:ℂ))‖≤3*(s:ℝ)/(È X:ℝ):=by
 have m7:4≤È X:=cw.mpr (by omega);have iU:1≤È X:=by omega
 have dI:(0:ℝ)<(È X:ℝ):=by exact_mod_cast iU
 have zJ:È X+1+s≤X:=by have:È X*È X≤X:=bk X;nlinarith
 have kX:∑n∈Á (È X+1) X,f (n+s)/(n:ℂ)=∑m∈Á (È X+1+s) (X+s),f m/((m-s:ℕ):ℂ):=by
  refine ŗ (fun n _=>n+s) ?_ ?_ ?_ ?_;·intro n hn;rw[Ä]at hn⊢;omega
  ·intro _ _ _ _ h;omega
  ·intro m hm;rw[Ä]at hm;exact⟨m-s,Ä.mpr (by omega),by omega⟩
  ·intro n _;simp
 rw[kX];have hS1:Á (È X+1+s) (X+s)=Á (È X+1+s) X∪Á (X+1) (X+s):=by ext m;simp only[Ä,ģ];omega
 have yH:ρ (Á (È X+1+s) X) (Á (X+1) (X+s)):=by rw[Ŀ];intro m h1 h2;rw[Ä]at h1 h2;omega
 have hS2:Á (È X+1) X=Á (È X+1) (È X+s)∪Á (È X+1+s) X:=by ext m;simp only[Ä,ģ];omega
 have w9:ρ (Á (È X+1) (È X+s)) (Á (È X+1+s) X):=by rw[Ŀ];intro m h1 h2;rw[Ä]at h1 h2;omega
 rw[hS1,ĭ yH,hS2,ĭ w9];have kW:(∑m∈Á (È X+1+s) X,f m/((m-s:ℕ):ℂ))+(∑m∈Á (X+1) (X+s),f m/((m-s:ℕ):ℂ))-((∑m∈Á (È X+1) (È X+s),f m/(m:ℂ))+(∑m∈Á (È X+1+s) X,f m/(m:ℂ)))=(∑m∈Á (È X+1+s) X,f m*(1/((m-s:ℕ):ℂ)-1/(m:ℂ)))+(∑m∈Á (X+1) (X+s),f m/((m-s:ℕ):ℂ))-(∑m∈Á (È X+1) (È X+s),f m/(m:ℂ)):=by
  have:∑m∈Á (È X+1+s) X,f m*(1/((m-s:ℕ):ℂ)-1/(m:ℂ))=(∑m∈Á (È X+1+s) X,f m/((m-s:ℕ):ℂ))-(∑m∈Á (È X+1+s) X,f m/(m:ℂ)):=by rw[←ú];exact Ç rfl fun m _=>by ring
  rw[this];ring
 rw[kW];have tP:‖∑m∈Á (È X+1+s) X,f m*(1/((m-s:ℕ):ℂ)-1/(m:ℂ))‖≤(s:ℝ)/(È X:ℝ):=by
  calc‖∑m∈Á (È X+1+s) X,_‖≤∑m∈Á (È X+1+s) X,‖f m*(1/((m-s:ℕ):ℂ)-1/(m:ℂ))‖:=ą _ _
  _≤∑m∈Á (È X+1+s) X,(1/((m-s:ℕ):ℝ)-1/(m:ℝ)):=by
   refine Ê fun m hm=>?_;have wT:=Ä.mp hm;have h_:0≤1/((m-s:ℕ):ℝ)-1/(m:ℝ):=by rw[aC];exact Ü (by exact_mod_cast(show 0< m-s by omega)) (by exact_mod_cast a5 m s)
   rw[õ];have h1:‖1/((m-s:ℕ):ℂ)-1/(m:ℂ)‖=1/((m-s:ℕ):ℝ)-1/(m:ℝ):=by
    have:(1/((m-s:ℕ):ℂ)-1/(m:ℂ))=((1/((m-s:ℕ):ℝ)-1/(m:ℝ):ℝ):ℂ):=by push_cast;ring
    rw[this,Č,Ġ h_]
   rw[h1];exact mul_le_of_le_one_left h_ (hf m)
  _≤(s:ℝ)/(È X:ℝ):=by
   rw[ú];have x0:∑m∈Á (È X+1+s) X,(1:ℝ)/((m-s:ℕ):ℝ)=∑k∈Á (È X+1) (X-s),(1:ℝ)/(k:ℝ):=by
    refine ŗ (fun m _=>m-s) ?_ ?_ ?_ ?_;·intro m hm;rw[Ä]at hm⊢;omega
    ·intro xF i3 xE la h;rw[Ä]at i3 la;omega
    ·intro k hk;rw[Ä]at hk;exact⟨k+s,Ä.mpr (by omega),by omega⟩
    ·intro _ _;rfl
   rw[x0];have fe:Á (È X+1) (X-s)⊆Á (È X+1) (È X+s)∪Á (È X+1+s) X:=by intro k hk;rw[Ä]at hk;simp only[ģ,Ä];omega
   have sx:∑k∈Á (È X+1) (X-s),(1:ℝ)/(k:ℝ)≤(∑k∈Á (È X+1) (È X+s),(1:ℝ)/(k:ℝ))+(∑k∈Á (È X+1+s) X,(1:ℝ)/(k:ℝ)):=by rw[←ĭ w9];exact Î fe fun _ _ _=>by positivity
   have w2:∑k∈Á (È X+1) (È X+s),(1:ℝ)/(k:ℝ)≤(s:ℝ)/(È X:ℝ):=by
    calc _≤∑_k∈Á (È X+1) (È X+s),(1:ℝ)/(È X:ℝ):=by refine Ê fun k hk=>?_;exact Ü dI (by exact_mod_cast(show È X≤k by have:=(Ä.mp hk).1;omega))
    _=((Á (È X+1) (È X+s)).card:ℝ)*(1/(È X:ℝ)):=by simp
    _=(s:ℝ)/(È X:ℝ):=by
     have Ψ:(Á (È X+1) (È X+s)).card=s:=by simp[Ň]
     rw[Ψ];ring
   linarith
 have wi:‖∑m∈Á (X+1) (X+s),f m/((m-s:ℕ):ℂ)‖≤(s:ℝ)/(È X:ℝ):=by
  calc _≤∑m∈Á (X+1) (X+s),‖f m/((m-s:ℕ):ℂ)‖:=ą _ _
  _≤∑_m∈Á (X+1) (X+s),(1:ℝ)/(È X:ℝ):=by
   refine Ê fun m hm=>?_;have wT:=Ä.mp hm;rw[Ţ,é];calc‖f m‖/((m-s:ℕ):ℝ)≤1/((m-s:ℕ):ℝ):=Ù (hf m) (ë _)
   _≤1/(È X:ℝ):=Ü dI (by exact_mod_cast(show È X≤ m-s by omega))
  _=(s:ℝ)/(È X:ℝ):=by
   have Ψ:(Á (X+1) (X+s)).card=s:=by simp[Ň]
   simp[Ψ,Œ]
 have wj:‖∑m∈Á (È X+1) (È X+s),f m/(m:ℂ)‖≤(s:ℝ)/(È X:ℝ):=by
  calc _≤∑m∈Á (È X+1) (È X+s),‖f m/(m:ℂ)‖:=ą _ _
  _≤∑_m∈Á (È X+1) (È X+s),(1:ℝ)/(È X:ℝ):=by
   refine Ê fun m hm=>?_;have wT:=Ä.mp hm;rw[Ţ,é];calc‖f m‖/(m:ℝ)≤1/(m:ℝ):=Ù (hf m) (ë _)
   _≤1/(È X:ℝ):=Ü dI (by exact_mod_cast(show È X≤ m by omega))
  _=(s:ℝ)/(È X:ℝ):=by
   have Ψ:(Á (È X+1) (È X+s)).card=s:=by simp[Ň]
   simp[Ψ,Œ]
 calc‖_+_-_‖≤‖_+_‖+‖_‖:=cY _ _
 _≤(‖_‖+‖_‖)+‖_‖:=by gcongr;exact aK _ _
 _≤((s:ℝ)/(È X:ℝ)+(s:ℝ)/(È X:ℝ))+(s:ℝ)/(È X:ℝ):=Ķ (Ķ tP wi) wj
 _=3*(s:ℝ)/(È X:ℝ):=by ring
lemma bH{X p j:ℕ}(hX:16≤X)(hp:2≤p)(gH:2*p*(j+1)≤È X)(f:ℕ→ℂ)(hf:∀n,‖f n‖≤1):‖(∑n∈Á (È X+1) X,(if p∣n+j then f ((n+j)/p)/(n:ℂ)else 0))-(1/(p:ℂ))*(∑m∈Á (È X+1) X,f m/(m:ℂ))‖≤(4*À (p:ℝ)+8)/(p:ℝ):=by
 have Ϻ:(0:ℝ)<(p:ℝ):=by exact_mod_cast(show 0<p by omega)
 have iU:4≤È X:=cw.mpr (by omega);have rU:È X≤X:=Nat.sqrt_le_self X;have rx:2*p≤È X:=by nlinarith
 have sD:j≤È X:=by nlinarith
 let lo:ℕ:=(È X+j+p)/p;let hi:ℕ:=(X+j)/p;have iu:∑n∈Á (È X+1) X,(if p∣n+j then f ((n+j)/p)/(n:ℂ)else 0)=∑m∈Á lo hi,f m/((p*m-j:ℕ):ℂ):=by
  rw[←ĝ];refine ŗ (fun n _=>(n+j)/p) ?_ ?_ ?_ ?_
  ·intro n hn;have wQ:=Å.mp hn;have wO:=Ä.mp wQ.1;rw[Ä];obtain⟨m,hm⟩:=wQ.2;have eZ:(n+j)/p=m:=by rw[hm,Nat.mul_div_right m (by omega)]
   rw[eZ];refine⟨?_,?_⟩;·dsimp[lo];exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by nlinarith))
   ·dsimp[hi];exact(Ĺ (by omega)).mpr (by nlinarith)
  ·intro xD sd xC sc nY;have h1:=(Å.mp sd).2;have h2:=(Å.mp sc).2;have lQ:=ĕ h1;have sU:=ĕ h2;rw[nY]at lQ;omega
  ·intro m hm;have kl:=Ä.mp hm;have uY:È X+1+j≤p*m:=by dsimp[lo]at kl;have h1:p*((È X+j+p)/p)≤p*m:=Nat.mul_le_mul_left p kl.1;have h2:=ό (È X+j+p) p;have h3:=dn (È X+j+p) (by omega:0<p);omega
   have uZ:p*m≤X+j:=by dsimp[hi]at kl;have:=(Ĺ (by omega:0<p)).mp kl.2;linarith
   refine⟨p*m-j,Å.mpr ⟨Ä.mpr ⟨by omega,by omega⟩,?_⟩,?_⟩;·rw[ak (by omega)];exact bC p m
   ·rw[ak (by omega),Nat.mul_div_right m (by omega)]
  ·intro n hn;have hd:=(Å.mp hn).2;have be:p*((n+j)/p)=n+j:=ĕ hd;rw[be,Ī]
 rw[iu];have el:1≤lo:=by dsimp[lo];exact(Ĺ (by omega)).mpr (by omega)
 have ro:lo≤È X+1:=by dsimp[lo];exact Nat.div_le_of_le_mul (by nlinarith)
 have sI:hi≤X:=by dsimp[hi];exact Nat.div_le_of_le_mul (by nlinarith)
 have fj:∀m∈Á lo hi,È X+1≤p*m-j∧1≤p*m-j:=by intro m hm;have km:=(Ä.mp hm).1;dsimp[lo]at km;have h1:p*((È X+j+p)/p)≤p*m:=Nat.mul_le_mul_left p km;have h2:=ό (È X+j+p) p;have h3:=dn (È X+j+p) (by omega:0<p);omega
 have ly:((È X:ℝ))/(p:ℝ)≤(lo:ℝ):=by
  rw[Ā Ϻ];dsimp[lo];have h1:=ό (È X+j+p) p;have h2:=dn (È X+j+p) (by omega:0<p);have h3:È X≤p*((È X+j+p)/p):=by omega
  have h4:(È X:ℝ)≤(p:ℝ)*(((È X+j+p)/p:ℕ):ℝ):=by exact_mod_cast h3
  linarith
 have hV:‖(∑m∈Á lo hi,f m/((p*m-j:ℕ):ℂ))-(1/(p:ℂ))*(∑m∈Á lo hi,f m/(m:ℂ))‖≤4/(p:ℝ):=by
  rw[Ð,←ú];calc‖∑m∈Á lo hi,_‖≤∑m∈Á lo hi,‖f m/((p*m-j:ℕ):ℂ)-(1/(p:ℂ))*(f m/(m:ℂ))‖:=ą _ _
  _≤∑m∈Á lo hi,(j:ℝ)/(((p*m-j:ℕ):ℝ)*((p*m:ℕ):ℝ)):=by
   refine Ê fun m hm=>?_;have kl:=Ä.mp hm;have oj:1≤ m:=Ö el kl.1;have rf:=(fj m hm).2;have vr:j≤p*m:=by omega
   have kW:f m/((p*m-j:ℕ):ℂ)-(1/(p:ℂ))*(f m/(m:ℂ))=f m*(((j:ℝ)/(((p*m-j:ℕ):ℝ)*((p*m:ℕ):ℝ)):ℝ):ℂ):=by
    have u9:((p*m-j:ℕ):ℂ)≠0:=by exact_mod_cast(by omega:p*m-j≠0)
    have u8:(p:ℂ)≠0:=by exact_mod_cast(by omega:p≠0)
    have u7:(m:ℂ)≠0:=by exact_mod_cast(by omega:m≠0)
    have Ŭ:((p*m-j:ℕ):ℂ)=(p:ℂ)*(m:ℂ)-(j:ℂ):=by rw[ņ vr,bT]
    push_cast;field_simp[u9,u8,u7];rw[Ŭ];ring
   rw[kW,õ,Č,Ġ (by positivity)];exact mul_le_of_le_one_left (by positivity) (hf m)
  _≤∑m∈Á lo hi,(4*(j:ℝ)/((p:ℝ)^2))*(1/(m:ℝ)-1/((m+1:ℕ):ℝ)):=by
   refine Ê fun m hm=>?_;have kl:=Ä.mp hm;have oj:1≤ m:=Ö el kl.1;have rf:=(fj m hm).1;have yc:(p*m:ℕ)≤2*(p*m-j):=by omega
   have sp:(m+1:ℕ)≤2*m:=by omega
   have vf:(0:ℝ)<(m:ℝ):=by exact_mod_cast oj
   have sr:(0:ℝ)<((m+1:ℕ):ℝ):=by positivity
   have Ϡ:1/(m:ℝ)-1/((m+1:ℕ):ℝ)=1/((m:ℝ)*((m+1:ℕ):ℝ)):=by push_cast;field_simp[vf.ne',sr.ne'];ring
   rw[Ϡ];have lW:((p:ℝ)^2)*((m:ℝ)*((m+1:ℕ):ℝ))≤4*(((p*m-j:ℕ):ℝ)*((p*m:ℕ):ℝ)):=by
    have h1:(p:ℝ)*(m:ℝ)≤2*((p*m-j:ℕ):ℝ):=by exact_mod_cast yc
    have h2:((m+1:ℕ):ℝ)≤2*(m:ℝ):=by exact_mod_cast sp
    calc((p:ℝ)^2)*((m:ℝ)*((m+1:ℕ):ℝ))=((p:ℝ)*(m:ℝ))*((p:ℝ)*((m+1:ℕ):ℝ)):=by ring
    _≤(2*((p*m-j:ℕ):ℝ))*((p:ℝ)*(2*(m:ℝ))):=by gcongr
    _=4*(((p*m-j:ℕ):ℝ)*((p*m:ℕ):ℝ)):=by push_cast;ring
   have r7:(0:ℝ)<((p*m-j:ℕ):ℝ):=by exact_mod_cast(fj m hm).2
   have t7:(0:ℝ)<((p*m:ℕ):ℝ):=by positivity
   have tV:(4*(j:ℝ)/((p:ℝ)^2))*(1/((m:ℝ)*((m+1:ℕ):ℝ)))=4*(j:ℝ)/(((p:ℝ)^2)*((m:ℝ)*((m+1:ℕ):ℝ))):=by ring
   rw[tV,Ĕ (by positivity) (by positivity)];calc(j:ℝ)*(((p:ℝ)^2)*((m:ℝ)*((m+1:ℕ):ℝ)))≤(j:ℝ)*(4*(((p*m-j:ℕ):ℝ)*((p*m:ℕ):ℝ))):=É lW (ë j)
   _=4*(j:ℝ)*(((p*m-j:ℕ):ℝ)*((p*m:ℕ):ℝ)):=by ring
  _≤4/(p:ℝ):=by
   rw[←Ð];have fU:∑m∈Á lo hi,((1:ℝ)/(m:ℝ)-1/((m+1:ℕ):ℝ))≤1/(lo:ℝ):=by
    by_cases bK:lo≤hi
    ·have uN:∀k:ℕ,∑m∈Á lo (lo+k),((1:ℝ)/(m:ℝ)-1/((m+1:ℕ):ℝ))=1/(lo:ℝ)-1/((lo+k+1:ℕ):ℝ):=by
      intro k;induction k with
      |zero=>simp
      |succ k ih=>
       have uF:Á lo (lo+(k+1))=insert (lo+k+1) (Á lo (lo+k)):=by ext m;simp only[Ä,à];omega
       have oh:lo+k+1∉Á lo (lo+k):=by rw[Ä];omega
       rw[uF,è oh,ih];have:lo+(k+1)+1=lo+k+1+1:=by omega
       rw[this];ring
     have jH:=uN (hi-lo);rw[Nat.add_sub_of_le bK]at jH;rw[jH];linarith[show(0:ℝ)≤1/((hi+1:ℕ):ℝ)by positivity]
    ·have cJ:Á lo hi=∅:=ř bK;rw[cJ,Ď];positivity
   have dI:(0:ℝ)<(È X:ℝ):=by exact_mod_cast(show 0<È X by omega)
   have uc:1/(lo:ℝ)≤(p:ℝ)/(È X:ℝ):=by have:=Ü (Ζ dI Ϻ) ly;simpa[one_div_div]using this
   have sE:(j:ℝ)/(È X:ℝ)≤1/(p:ℝ):=by
    rw[Ĕ dI Ϻ,Ŕ];have:j*p≤È X:=by nlinarith
    exact_mod_cast this
   calc(4*(j:ℝ)/((p:ℝ)^2))*∑m∈Á lo hi,_≤(4*(j:ℝ)/((p:ℝ)^2))*(1/(lo:ℝ)):=by gcongr
   _≤(4*(j:ℝ)/((p:ℝ)^2))*((p:ℝ)/(È X:ℝ)):=by gcongr
   _=(4/(p:ℝ))*((j:ℝ)/(È X:ℝ)):=by field_simp[Ϻ.ne',dI.ne']
   _≤(4/(p:ℝ))*(1/(p:ℝ)):=by gcongr
   _≤(4/(p:ℝ))*1:=by gcongr;rw[Ņ Ϻ];exact_mod_cast(show 1≤p by omega)
   _=4/(p:ℝ):=ġ _
 have rp:lo≤hi:=by
  have l_:È X*È X≤X:=bk X;have h1:È X+j+p≤X+j:=by nlinarith
  exact Nat.div_le_div_right h1
 have pe:È X+1≤hi:=by
  dsimp[hi];have l_:È X*È X≤X:=bk X;have h1:(È X+1)*p≤X+j:=by nlinarith
  exact(Ĺ (by omega)).mpr (by linarith)
 have j2:‖(∑m∈Á lo hi,f m/(m:ℂ))-(∑m∈Á (È X+1) X,f m/(m:ℂ))‖≤2*À (p:ℝ)+4:=by
  have hA:Á lo hi=Á lo (È X)∪Á (È X+1) hi:=by ext m;simp only[Ä,ģ];omega
  have yG:ρ (Á lo (È X)) (Á (È X+1) hi):=by rw[Ŀ];intro m h1 h2;rw[Ä]at h1 h2;omega
  have hB:Á (È X+1) X=Á (È X+1) hi∪Á (hi+1) X:=by ext m;simp only[Ä,ģ];omega
  have yF:ρ (Á (È X+1) hi) (Á (hi+1) X):=by rw[Ŀ];intro m h1 h2;rw[Ä]at h1 h2;omega
  rw[hA,ĭ yG,hB,ĭ yF];have nI:(∑m∈Á lo (È X),f m/(m:ℂ))+(∑m∈Á (È X+1) hi,f m/(m:ℂ))-((∑m∈Á (È X+1) hi,f m/(m:ℂ))+(∑m∈Á (hi+1) X,f m/(m:ℂ)))=(∑m∈Á lo (È X),f m/(m:ℂ))-(∑m∈Á (hi+1) X,f m/(m:ℂ)):=by ring
  rw[nI];have hL:‖∑m∈Á lo (È X),f m/(m:ℂ)‖≤À (p:ℝ)+2:=by
   by_cases bK:lo≤È X
   ·calc‖∑m∈Á lo (È X),f m/(m:ℂ)‖≤∑m∈Á lo (È X),‖f m/(m:ℂ)‖:=ą _ _
    _≤∑m∈Á lo (È X),(1:ℝ)/(m:ℝ):=by refine Ê fun m _=>?_;rw[Ţ,é];exact Ù (hf m) (ë _)
    _≤1/(lo:ℝ)+À (È X:ℝ)-À (lo:ℝ):=(Α el bK).2
    _≤1+À (p:ℝ):=by
     have dI:(0:ℝ)<(È X:ℝ):=by exact_mod_cast(show 0<È X by omega)
     have bW:=Ì (Ζ dI Ϻ) ly;rw[ý dI.ne' Ϻ.ne']at bW;have dU:1/(lo:ℝ)≤1:=by rw[Ņ (by exact_mod_cast el)];exact_mod_cast el
     linarith
    _≤À (p:ℝ)+2:=by linarith
   ·rw[ř bK,Ď,ϙ];have:0≤À (p:ℝ):=ĥ (by exact_mod_cast(show 1≤p by omega));linarith
  have hR:‖∑m∈Á (hi+1) X,f m/(m:ℂ)‖≤À (p:ℝ)+2:=by
   by_cases bK:hi+1≤X
   ·calc‖∑m∈Á (hi+1) X,f m/(m:ℂ)‖≤∑m∈Á (hi+1) X,‖f m/(m:ℂ)‖:=ą _ _
    _≤∑m∈Á (hi+1) X,(1:ℝ)/(m:ℝ):=by refine Ê fun m _=>?_;rw[Ţ,é];exact Ù (hf m) (ë _)
    _≤1/((hi+1:ℕ):ℝ)+À (X:ℝ)-À ((hi+1:ℕ):ℝ):=(Α (by omega) bK).2
    _≤1+À (p:ℝ):=by
     have p2:(X:ℝ)/(p:ℝ)≤((hi+1:ℕ):ℝ):=by
      rw[Ā Ϻ];dsimp[hi];have h1:=ό (X+j) p;have h2:=dn (X+j) (by omega:0<p);have h3:X≤((X+j)/p+1)*p:=by nlinarith
      exact_mod_cast h3
     have tg:(0:ℝ)<(X:ℝ):=by exact_mod_cast(show 0<X by omega)
     have bW:=Ì (Ζ tg Ϻ) p2;rw[ý tg.ne' Ϻ.ne']at bW;have dU:1/((hi+1:ℕ):ℝ)≤1:=by rw[Ņ (by positivity)];exact_mod_cast(show 1≤hi+1 by omega)
     linarith
    _≤À (p:ℝ)+2:=by linarith
   ·rw[ř bK,Ď,ϙ];have:0≤À (p:ℝ):=ĥ (by exact_mod_cast(show 1≤p by omega));linarith
  exact(cY _ _).trans (by linarith)
 have ff:‖(1/(p:ℂ))*(∑m∈Á lo hi,f m/(m:ℂ))-(1/(p:ℂ))*(∑m∈Á (È X+1) X,f m/(m:ℂ))‖≤(2*À (p:ℝ)+4)/(p:ℝ):=by rw[←mul_sub,õ,Ţ,bS,é,one_div_mul_eq_div];exact Ù j2 Ϻ.le
 have bm:=aK ((∑m∈Á lo hi,f m/((p*m-j:ℕ):ℂ))-(1/(p:ℂ))*(∑m∈Á lo hi,f m/(m:ℂ))) ((1/(p:ℂ))*(∑m∈Á lo hi,f m/(m:ℂ))-(1/(p:ℂ))*(∑m∈Á (È X+1) X,f m/(m:ℂ)));have ua:0≤À (p:ℝ):=ĥ (by exact_mod_cast(show 1≤p by omega));calc‖(∑m∈Á lo hi,f m/((p*m-j:ℕ):ℂ))-(1/(p:ℂ))*(∑m∈Á (È X+1) X,f m/(m:ℂ))‖≤4/(p:ℝ)+(2*À (p:ℝ)+4)/(p:ℝ):=by have:=bm.trans (Ķ hV ff);simpa[sub_add_sub_cancel]using this
 _=(2*À (p:ℝ)+8)/(p:ℝ):=by ring
 _≤(4*À (p:ℝ)+8)/(p:ℝ):=by gcongr;linarith
lemma ϡ{X:ℕ}(hX:16≤X)(bX:4≤À (X:ℝ)):(1/4)*À (X:ℝ)≤(∑n∈Á (È X+1) X,(1:ℝ)/(n:ℝ))∧(∑n∈Á (È X+1) X,(1:ℝ)/(n:ℝ))≤(3/4)*À (X:ℝ):=by
 have m7:4≤È X:=cw.mpr (by omega);have jR:È X+1≤X:=by have:È X*È X≤X:=bk X;nlinarith
 obtain⟨tz,xj⟩:=Α (by omega:1≤È X+1) jR;have Ϫ:(0:ℝ)<(X:ℝ):=by exact_mod_cast(show 0<X by omega)
 have pQ:À ((È X+1:ℕ):ℝ)≤(1/2)*À (X:ℝ)+1:=by
  have h1:((È X+1:ℕ):ℝ)≤2*Ë (X:ℝ):=by
   have fg:(È X:ℝ)≤Ë (X:ℝ):=by rw[Real.le_sqrt (ë _) (ë _),sq];exact_mod_cast bk X
   have xu:(1:ℝ)≤Ë (X:ℝ):=by
    have:(1:ℝ)≤(È X:ℝ):=by exact_mod_cast(show 1≤È X by omega)
    linarith
   push_cast;linarith
  have h2:=Ì (by positivity) h1;rw[c0 (by norm_num) (š.mpr Ϫ).ne',ž Ϫ.le]at h2;have bY:À 2≤1:=by have:=Õ (by norm_num:(0:ℝ)<2);linarith
  linarith
 have pP:(1/2)*À (X:ℝ)≤À ((È X+1:ℕ):ℝ):=by
  have h1:Ë (X:ℝ)≤((È X+1:ℕ):ℝ):=by rw[Real.sqrt_le_left (by positivity),sq];exact_mod_cast(Nat.lt_succ_sqrt X).le
  have h2:=Ì (š.mpr Ϫ) h1;rw[ž Ϫ.le]at h2;linarith
 have ub:À (X:ℝ)≤À ((X+1:ℕ):ℝ):=Ì Ϫ (by exact_mod_cast ϝ X);have sG:(1:ℝ)/((È X+1:ℕ):ℝ)≤1:=by rw[Ņ (by positivity)];exact_mod_cast(show 1≤È X+1 by omega)
 constructor<;>linarith
lemma cz{X H H₁ h:ℕ}{ε δ:ℝ}(j8:16≤X)(bX:4≤À (X:ℝ))(b9:1≤H)(bq:H≤H₁)(β:0<À (H:ℝ))(iN:0<ε)(cD:δ*(h:ℝ)≤1/4)(fy:2*H₁*(H₁+1)≤È X)(gS:8*(4*À (H₁:ℝ)+8)/À (X:ℝ)≤ε/64)(ai:ù ℕ)(ϥ:∀p∈ai,2≤p∧(p:ℝ)≤δ*(H:ℝ)∧p≤H)(oG:1/(4*À (H:ℝ))≤∑p∈ai,(1:ℝ)/(p:ℝ))(f4:∑p∈ai,(1:ℝ)/(p:ℝ)≤2/À (H:ℝ))(g:ℕ→ℂ)(gj:∀a b,g (a*b)=g a*g b)(gi:∀n,1≤n→‖g n‖=1)(ϻ:∀n,‖g n‖≤1)(gl:(3*ε/4)*À (X:ℝ)≤‖∑n∈Á (È X+1) X,g n*Í (g (n+h))/(n:ℂ)‖):let L:ℝ:=∑n∈Á (È X+1) X,(1:ℝ)/(n:ℝ);(11*ε/64)*(H:ℝ)/À (H:ℝ)≤‖(1/(L:ℂ))*∑n∈Á (È X+1) X,(1/(n:ℂ))*∑p∈ai,∑j∈Á 1 H,if j+p*h≤H then(if p∣n+j then(1:ℂ)else 0)*g (n+j)*Í (g (n+j+p*h))else 0‖:=by
 intro L;have ï:0<À (X:ℝ):=by linarith
 have cp:(1/4)*À (X:ℝ)≤L∧L≤(3/4)*À (X:ℝ):=ϡ j8 bX;have de:0<L:=by linarith[cp.1]
 let S_corr:ℂ:=∑n∈Á (È X+1) X,g n*Í (g (n+h))/(n:ℂ);have gn:ε≤‖S_corr/(L:ℂ)‖:=by
  rw[Ţ,Č,Ġ de.le,Ĥ de];calc ε*L≤ε*((3/4)*À (X:ℝ)):=É cp.2 iN.le
  _=(3*ε/4)*À (X:ℝ):=by ring
  _≤‖S_corr‖:=gl
 let Μ:ℝ:=∑p∈ai,((H-p*h:ℕ):ℝ)/(p:ℝ);have j3:(3/16)*(H:ℝ)/À (H:ℝ)≤Μ:=by
  calc(3/16)*(H:ℝ)/À (H:ℝ)=(3/4)*(H:ℝ)*(1/(4*À (H:ℝ))):=by ring
  _≤(3/4)*(H:ℝ)*(∑p∈ai,(1:ℝ)/(p:ℝ)):=by gcongr
  _=∑p∈ai,((3/4)*(H:ℝ))/(p:ℝ):=by rw[Ð];refine Ç rfl fun p _=>by ring
  _≤Μ:=by
   refine Ê fun p hp=>?_;have gH:=(ϥ p hp).2.1;have u0:(p:ℝ)*(h:ℝ)≤(1/4)*(H:ℝ):=by nlinarith
   have iX:p*h≤H:=by
    have:((p*h:ℕ):ℝ)≤(H:ℝ):=by push_cast;linarith
    exact_mod_cast this
   have m5:(3/4)*(H:ℝ)≤((H-p*h:ℕ):ℝ):=by rw[ņ iX,bT];linarith
   exact Ù m5 (ë p)
 have kJ:(1/(L:ℂ))*∑n∈Á (È X+1) X,(1/(n:ℂ))*∑p∈ai,∑j∈Á 1 H,(if j+p*h≤H then(if p∣n+j then(1:ℂ)else 0)*g (n+j)*Í (g (n+j+p*h))else 0)-(Μ:ℂ)*(S_corr/(L:ℂ))=(1/(L:ℂ))*∑p∈ai,∑j∈(Á 1 H).filter (fun j=>j+p*h≤H),((∑n∈Á (È X+1) X,if p∣n+j then(g ((n+j)/p)*Í (g ((n+j)/p+h)))/(n:ℂ)else 0)-(1/(p:ℂ))*S_corr):=by
  have h1:∑n∈Á (È X+1) X,(1/(n:ℂ))*∑p∈ai,∑j∈Á 1 H,(if j+p*h≤H then(if p∣n+j then(1:ℂ)else 0)*g (n+j)*Í (g (n+j+p*h))else 0)=∑p∈ai,∑j∈(Á 1 H).filter (fun j=>j+p*h≤H),∑n∈Á (È X+1) X,if p∣n+j then(g ((n+j)/p)*Í (g ((n+j)/p+h)))/(n:ℂ)else 0:=by
   simp_rw[Ð];rw[ÿ];refine Ç rfl fun p hp=>?_;rw[ÿ,ĝ];refine Ç rfl fun j _=>?_;by_cases uf:j+p*h≤H
   ·rw[ů uf];refine Ç rfl fun n _=>?_;rw[ů uf];by_cases hd:p∣n+j
    ·rw[ů hd,ů hd,Ŕ];set m:ℕ:=(n+j)/p;have rf:n+j=p*m:=(ĕ hd).symm;have uX:n+j+p*h=p*(m+h):=by rw[d5,←rf]
     have yv:g p*Í (g p)=1:=by rw[Ė,ϋ,gi p (by have:=(ϥ p hp).1;omega)];norm_num
     rw[uX,rf,gj,gj,star_mul'];calc(1/(n:ℂ))*(g p*g m*(Í (g p)*Í (g (m+h))))=(g p*Í (g p))*(g m*Í (g (m+h))/(n:ℂ)):=by ring
     _=g m*Í (g (m+h))/(n:ℂ):=by rw[yv,Ŕ]
    ·simp[hd]
   ·rw[ū uf];exact eb fun n _=>by simp[uf]
  have h2:(Μ:ℂ)*S_corr=∑p∈ai,∑_j∈(Á 1 H).filter (fun j=>j+p*h≤H),(1/(p:ℂ))*S_corr:=by
   dsimp[Μ];push_cast;rw[ć];refine Ç rfl fun p hp=>?_;have gH:=(ϥ p hp).2.1;have iX:p*h≤H:=by
    have:((p*h:ℕ):ℝ)≤(H:ℝ):=by push_cast;nlinarith
    exact_mod_cast this
   have Ψ:((Á 1 H).filter (fun j=>j+p*h≤H)).card=H-p*h:=by
    have:(Á 1 H).filter (fun j=>j+p*h≤H)=Á 1 (H-p*h):=by ext j;simp only[Å,Ä];omega
    rw[this,Ň];omega
   rw[ø,Ψ,Đ];ring
  rw[h1];simp_rw[ú,mul_sub];rw[←h2];ring
 have j0:‖(1/(L:ℂ))*∑p∈ai,∑j∈(Á 1 H).filter (fun j=>j+p*h≤H),((∑n∈Á (È X+1) X,if p∣n+j then(g ((n+j)/p)*Í (g ((n+j)/p+h)))/(n:ℂ)else 0)-(1/(p:ℂ))*S_corr)‖≤(ε/64)*(H:ℝ)/À (H:ℝ):=by
  rw[õ,Ţ,bS,Č,Ġ de.le];calc(1/L)*‖∑p∈ai,∑j∈_,_‖≤(1/L)*∑p∈ai,∑j∈(Á 1 H).filter (fun j=>j+p*h≤H),‖(∑n∈Á (È X+1) X,if p∣n+j then(g ((n+j)/p)*Í (g ((n+j)/p+h)))/(n:ℂ)else 0)-(1/(p:ℂ))*S_corr‖:=by gcongr;exact(ą _ _).trans (Ê fun p _=>ą _ _)
  _≤(1/L)*∑p∈ai,∑_j∈(Á 1 H).filter (fun j=>j+p*h≤H),((4*À (H₁:ℝ)+8)/(p:ℝ)):=by
   gcongr with p hp j hj;have sa:=(ϥ p hp).1;have wJ:=(ϥ p hp).2.2;have zO:j≤H:=(Ä.mp (Å.mp hj).1).2;have py:2*p*(j+1)≤È X:=by
    calc 2*p*(j+1)≤2*H₁*(H₁+1):=by have sx:2*p≤2*H₁:=Nat.mul_le_mul_left 2 (Ö wJ bq);exact Nat.mul_le_mul sx (by omega)
    _≤È X:=fy
   have vQ:=bH j8 sa py (fun m=>g m*Í (g (m+h))) (fun m=>by rw[õ,norm_star];exact mul_le_one₀ (ϻ _) (ē _) (ϻ _));refine vQ.trans ?_;gcongr;exact_mod_cast Ö wJ bq
  _≤(1/L)*((H:ℝ)*(4*À (H₁:ℝ)+8)*(∑p∈ai,(1:ℝ)/(p:ℝ))):=by
   gcongr;calc
   ∑p∈ai,∑_j∈(Á 1 H).filter (fun j=>j+p*h≤H),((4*À (H₁:ℝ)+8)/(p:ℝ))≤∑p∈ai,(H:ℝ)*((4*À (H₁:ℝ)+8)/(p:ℝ)):=by
    refine Ê fun p _=>?_;rw[ø,Đ];have Ψ:((Á 1 H).filter (fun j=>j+p*h≤H)).card≤H:=by have:=c1 (Á 1 H) (fun j=>j+p*h≤H);simpa[Ň]using this
    have h_:0≤(4*À (H₁:ℝ)+8)/(p:ℝ):=by apply Ξ _ (ë _);have:0≤À (H₁:ℝ):=ĥ (by exact_mod_cast(show 1≤H₁ by omega));linarith
    exact Ú (by exact_mod_cast Ψ) h_
   _=(H:ℝ)*(4*À (H₁:ℝ)+8)*(∑p∈ai,(1:ℝ)/(p:ℝ)):=by rw[Ð];refine Ç rfl fun p _=>by ring
  _≤(4/À (X:ℝ))*((H:ℝ)*(4*À (H₁:ℝ)+8)*(2/À (H:ℝ))):=by
   have qL:1/L≤4/À (X:ℝ):=by
    have:=Ü (by positivity) cp.1;have nY:1/((1/4)*À (X:ℝ))=4/À (X:ℝ):=by field_simp[ï.ne']
    linarith
   have rh:0≤4*À (H₁:ℝ)+8:=by have:0≤À (H₁:ℝ):=ĥ (by exact_mod_cast(show 1≤H₁ by omega));linarith
   exact Ľ qL (É f4 (by positivity)) (by positivity) (by positivity)
  _=(8*(4*À (H₁:ℝ)+8)/À (X:ℝ))*((H:ℝ)/À (H:ℝ)):=by ring
  _≤(ε/64)*((H:ℝ)/À (H:ℝ)):=by gcongr
  _=(ε/64)*(H:ℝ)/À (H:ℝ):=by ring
 have lf:(3*ε/16)*(H:ℝ)/À (H:ℝ)≤‖(Μ:ℂ)*(S_corr/(L:ℂ))‖:=by
  have lc:0≤Μ:=ô fun _ _=>by positivity
  rw[õ,Č,Ġ lc];calc(3*ε/16)*(H:ℝ)/À (H:ℝ)=((3/16)*(H:ℝ)/À (H:ℝ))*ε:=by ring
  _≤Μ*‖S_corr/(L:ℂ)‖:=Ľ j3 gn iN.le lc
 have bm:=norm_sub_norm_le ((Μ:ℂ)*(S_corr/(L:ℂ))) ((1/(L:ℂ))*∑n∈Á (È X+1) X,(1/(n:ℂ))*∑p∈ai,∑j∈Á 1 H,if j+p*h≤H then(if p∣n+j then(1:ℂ)else 0)*g (n+j)*Í (g (n+j+p*h))else 0);rw[norm_sub_rev,kJ]at bm;have zC:(11*ε/64)*(H:ℝ)/À (H:ℝ)=(3*ε/16)*(H:ℝ)/À (H:ℝ)-(ε/64)*(H:ℝ)/À (H:ℝ):=by ring
 linarith[lf,j0,bm,zC]
lemma ay{H h:ℕ}[aE H](dV:1≤h){C γ:ℝ}(β:0<À (H:ℝ))(f8:0<γ)(S_H:ℕ→ℂ)(xk:∑k∈Ý H,‖S_H k‖^4≤C/À (H:ℝ)^4):((í.filter fun ξ:â H=>γ/À (H:ℝ)≤‖S_H (((h:â H)*ξ).val)‖).card:ℝ)≤(h:ℝ)*C/γ^4:=by
 have b9:1≤H:=đ (cv H);let ų:ù (â H):=í.filter fun ξ:â H=>γ/À (H:ℝ)≤‖S_H (((h:â H)*ξ).val)‖;have p':∀k:â H,(í.filter fun ξ:â H=>(h:â H)*ξ=k).card≤h:=by
  intro k;by_cases bJ:(í.filter fun ξ:â H=>(h:â H)*ξ=k).Nonempty
  ·obtain⟨c2,oS⟩:=bJ;have fR:(h:â H)*c2=k:=(Å.mp oS).2;let φ:â H→ℕ:=fun ξ=>(h*(ξ-c2).val)/H;have fq:Set.InjOn φ ((í.filter fun ξ:â H=>(h:â H)*ξ=k):Set (â H)):=by
    intro gw c9 gv c8 nY;have sQ:(h:â H)*(gw-c2)=0:=by rw[mul_sub,(Å.mp c9).2,fR,aY]
    have sP:(h:â H)*(gv-c2)=0:=by rw[mul_sub,(Å.mp c8).2,fR,aY]
    have sW:H∣h*(gw-c2).val:=by rw[←ZMod.natCast_eq_zero_iff];simpa using sQ
    have sV:H∣h*(gv-c2).val:=by rw[←ZMod.natCast_eq_zero_iff];simpa using sP
    have i3:H*φ gw=h*(gw-c2).val:=ĕ sW;have la:H*φ gv=h*(gv-c2).val:=ĕ sV;rw[nY]at i3;have jH:(gw-c2).val=(gv-c2).val:=Nat.eq_of_mul_eq_mul_left dV (i3.symm.trans la);exact sub_left_inj.mp (ű H jH)
   have vt:(í.filter fun ξ:â H=>(h:â H)*ξ=k).image φ⊆Ý h:=by intro t ht;obtain⟨ξ,_,rfl⟩:=ď.mp ht;rw[ė];exact(Nat.div_lt_iff_lt_mul b9).mpr (Nat.mul_lt_mul_of_pos_left (ξ-c2).val_lt dV)
   calc _=((í.filter fun ξ:â H=>(h:â H)*ξ=k).image φ).card:=(Finset.card_image_of_injOn fq).symm
   _≤(Ý h).card:=ī vt
   _=h:=Finset.card_range h
  ·rw[Finset.not_nonempty_iff_eq_empty.mp bJ,Finset.card_empty];omega
 have tU:∑ξ:â H,‖S_H (((h:â H)*ξ).val)‖^4≤(h:ℝ)*(C/À (H:ℝ)^4):=by
  have p3:∑ξ:â H,‖S_H (((h:â H)*ξ).val)‖^4=∑k:â H,((í.filter fun ξ:â H=>(h:â H)*ξ=k).card:ℝ)*‖S_H k.val‖^4:=by
   rw[←Finset.sum_fiberwise_of_maps_to (g:=fun ξ:â H=>(h:â H)*ξ) (fun _ _=>Ē _)];refine Ç rfl fun k _=>?_;trans∑xw∈í.filter (fun ξ:â H=>(h:â H)*ξ=k),‖S_H k.val‖^4;·exact Ç rfl fun ξ mK=>by rw[(Å.mp mK).2]
   ·simp
  rw[p3];calc∑k:â H,((í.filter fun ξ:â H=>(h:â H)*ξ=k).card:ℝ)*‖S_H k.val‖^4≤∑k:â H,(h:ℝ)*‖S_H k.val‖^4:=by refine Ê fun k _=>Ú (by exact_mod_cast p' k) (by positivity)
  _=(h:ℝ)*∑k:â H,‖S_H k.val‖^4:=(Ð _ _ _).symm
  _=(h:ℝ)*∑k∈Ý H,‖S_H k‖^4:=by
   congr 1;refine ŗ (fun k _=>k.val) ?_ ?_ ?_ ?_;·intro k _;exact ė.mpr k.val_lt
   ·intro aV _ aU _ h;exact ű H h
   ·intro k hk;exact⟨(k:â H),Ē _,ł (ė.mp hk)⟩
   ·intro _ _;rfl
  _≤(h:ℝ)*(C/À (H:ℝ)^4):=by gcongr
 have e3:(ų.card:ℝ)*(γ/À (H:ℝ))^4≤(h:ℝ)*(C/À (H:ℝ)^4):=by
  calc(ų.card:ℝ)*(γ/À (H:ℝ))^4=∑xw∈ų,(γ/À (H:ℝ))^4:=by simp
  _≤∑ξ∈ų,‖S_H (((h:â H)*ξ).val)‖^4:=Ê fun ξ mK=>ã (by positivity) (Å.mp mK).2 4
  _≤∑ξ:â H,‖S_H (((h:â H)*ξ).val)‖^4:=Î (ec _) fun _ _ _=>by positivity
  _≤(h:ℝ)*(C/À (H:ℝ)^4):=tU
 rw[div_pow]at e3;have r4:0<γ^4/À (H:ℝ)^4:=by positivity
 have h1:=(Ĥ r4).mpr e3;have h2:(h:ℝ)*(C/À (H:ℝ)^4)/(γ^4/À (H:ℝ)^4)=(h:ℝ)*C/γ^4:=by field_simp[β.ne',f8.ne']
 linarith
lemma bg{H h:ℕ}[aE H]{ε δ:ℝ}(β:0<À (H:ℝ))(iN:0<ε)(cD:δ*(h:ℝ)≤1/4)(ej:δ*(h:ℝ)≤ε/128)(ai:ù ℕ)(ϥ:∀p∈ai,2≤p∧(p:ℝ)≤δ*(H:ℝ)∧p≤H)(f4:∑p∈ai,(1:ℝ)/(p:ℝ)≤2/À (H:ℝ))(g:ℕ→ℂ)(ϻ:∀n,‖g n‖≤1)(n:ℕ):let S_H:ℕ→ℂ:=fun k=>∑p∈ai,((1:ℂ)/(p:ℂ))*Æ (-2*Ò*Ã*((k:ℂ)*(p:ℂ)/(H:ℂ)));let ų:ù (â H):=í.filter fun ξ:â H=>(ε/64)/À (H:ℝ)≤‖S_H (((h:â H)*ξ).val)‖;‖∑p∈ai,((1:ℂ)/(p:ℂ))*∑j∈Á 1 H,if j+p*h≤H then g (n+j)*Í (g (n+j+p*h))else 0‖≤(ε/32)*(H:ℝ)/À (H:ℝ)+(2/À (H:ℝ))*∑ξ∈ų,‖∑j∈Á 1 H,g (n+j)*Æ (2*Ò*Ã*(((-((ξ.val:ℕ):ℝ)/(H:ℝ):ℝ):ℂ))*(j:ℂ))‖:=by
 intro S_H ų;have b9:1≤H:=đ (cv H);have fz:(0:ℝ)<(H:ℝ):=by exact_mod_cast b9
 let Ι:â H→ℂ:=fun j=>g (n+j.val+1);let Ε:â H→ℂ:=fun j=>Í (g (n+j.val+1));have n9:‖(∑p∈ai,((1:ℂ)/(p:ℂ))*∑j∈Á 1 H,if j+p*h≤H then g (n+j)*Í (g (n+j+p*h))else 0)-(∑p∈ai,((1:ℂ)/(p:ℂ))*∑j:â H,Ι j*Ε (j+((p*h:ℕ):â H)))‖≤(ε/64)*(H:ℝ)/À (H:ℝ):=by
  rw[←ú];calc‖∑p∈ai,_‖≤∑p∈ai,‖((1:ℂ)/(p:ℂ))*((∑j∈Á 1 H,if j+p*h≤H then g (n+j)*Í (g (n+j+p*h))else 0)-∑j:â H,Ι j*Ε (j+((p*h:ℕ):â H)))‖:=by refine(ą _ _).trans (Ê fun p _=>by rw[←mul_sub])
  _≤∑p∈ai,(1/(p:ℝ))*((p*h:ℕ):ℝ):=by
   refine Ê fun p hp=>?_;have gH:=(ϥ p hp).2.1;have r8:p*h≤H:=by
    have:((p*h:ℕ):ℝ)≤(H:ℝ):=by push_cast;nlinarith
    exact_mod_cast this
   rw[õ,Ţ,bS,é];gcongr;have iu:∑j:â H,Ι j*Ε (j+((p*h:ℕ):â H))=∑k∈Á 1 H,Ι ((k-1:ℕ):â H)*Ε (((k-1+p*h:ℕ):â H)):=by
    refine ŗ (fun j _=>j.val+1) ?_ ?_ ?_ ?_;·intro j _;rw[Ä];exact⟨by omega,j.val_lt⟩
    ·intro ŀ _ ō _ h;exact ű H (by omega)
    ·intro k hk;rw[Ä]at hk;exact⟨((k-1:ℕ):â H),Ē _,by rw[ł (by omega)];omega⟩
    ·intro j _;have h1:((j.val+1-1:ℕ):â H)=j:=by simp
     have h2:((j.val+1-1+p*h:ℕ):â H)=j+((p*h:ℕ):â H):=by simp
     rw[h1,h2]
   rw[iu,←ú];calc‖∑k∈Á 1 H,_‖≤∑k∈Á 1 H,‖(if k+p*h≤H then g (n+k)*Í (g (n+k+p*h))else 0)-Ι ((k-1:ℕ):â H)*Ε (((k-1+p*h:ℕ):â H))‖:=ą _ _
   _≤∑k∈(Á 1 H).filter (fun k=>¬(k+p*h≤H)),(1:ℝ):=by
    rw[ĝ];refine Ê fun k hk=>?_;have zN:=Ä.mp hk;by_cases bK:k+p*h≤H
    ·rw[ů bK,ū (not_not.mpr bK)];have rH:(((k-1:ℕ):â H).val)=k-1:=ł (by omega);have rG:(((k-1+p*h:ℕ):â H).val)=k-1+p*h:=ł (by omega);dsimp[Ι,Ε];rw[rH,rG];have lQ:n+(k-1)+1=n+k:=by omega
     have sU:n+(k-1+p*h)+1=n+k+p*h:=by omega
     rw[lQ,sU,aY,ϙ]
    ·rw[ū bK,ů bK,zero_sub,norm_neg,õ];dsimp[Ι,Ε];rw[ϊ];exact mul_le_one₀ (ϻ _) (ē _) (ϻ _)
   _=((p*h:ℕ):ℝ):=by
    have vD:(Á 1 H).filter (fun k=>¬(k+p*h≤H))=Á (H-p*h+1) H:=by ext k;simp only[Å,Ä];omega
    rw[vD,ø,Ň,Đ,ġ];exact_mod_cast(show H+1-(H-p*h+1)=p*h by omega)
  _≤(δ*(h:ℝ))*(H:ℝ)*(∑p∈ai,(1:ℝ)/(p:ℝ)):=by
   rw[Ð];refine Ê fun p hp=>?_;have gH:=(ϥ p hp).2.1;have Ϻ:(0:ℝ)<(p:ℝ):=by exact_mod_cast(show 0<p by have:=(ϥ p hp).1;omega)
   push_cast;calc 1/(p:ℝ)*((p:ℝ)*(h:ℝ))=(h:ℝ):=by field_simp[Ϻ.ne']
   _≤(δ*(H:ℝ)/(p:ℝ))*(h:ℝ):=by have:1≤δ*(H:ℝ)/(p:ℝ):=(cN Ϻ).mpr gH;nlinarith
   _=δ*(h:ℝ)*(H:ℝ)*(1/(p:ℝ)):=by ring
  _≤(ε/128)*(H:ℝ)*(2/À (H:ℝ)):=by gcongr
  _=(ε/64)*(H:ℝ)/À (H:ℝ):=by ring
 let cb:â H→ℂ:=fun ξ=>(1/(H:ℂ))*∑j:â H,Ι j*Æ (-2*Ò*Ã*(((j.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)));let ca:â H→ℂ:=fun ξ=>(1/(H:ℂ))*∑j:â H,Ε j*Æ (2*Ò*Ã*(((j.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)));have oz:∑p∈ai,((1:ℂ)/(p:ℂ))*∑j:â H,Ι j*Ε (j+((p*h:ℕ):â H))=(H:ℂ)*∑ξ:â H,cb ξ*ca ξ*S_H (((h:â H)*ξ).val):=by
  have h1:∀p∈ai,((1:ℂ)/(p:ℂ))*∑j:â H,Ι j*Ε (j+((p*h:ℕ):â H))=(H:ℂ)*∑ξ:â H,cb ξ*ca ξ*(((1:ℂ)/(p:ℂ))*Æ (-2*Ò*Ã*((((h:â H)*ξ).val:ℕ):ℂ)*(p:ℂ)/(H:ℂ))):=by
   intro p _;rw[aR Ι Ε (p*h)];rw[←ϯ,ţ ((1:ℂ)/(p:ℂ)) (H:ℂ),ϯ,Ð];congr 1;refine Ç rfl fun ξ _=>?_;have nc:Æ (-2*Ò*Ã*(((p*h:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)))=Æ (-2*Ò*Ã*((((h:â H)*ξ).val:ℕ):ℂ)*(p:ℂ)/(H:ℂ)):=by
    have eY:=av (H:=H) ((h:ℤ)*(ξ.val:ℤ)) (-(p:ℤ));have bZ:(((h:ℤ)*(ξ.val:ℤ):ℤ):â H)=(h:â H)*ξ:=by simp
    rw[bZ]at eY;convert eY.symm using 2<;>(push_cast;ring)
   dsimp[cb,ca];rw[nc];ring
  rw[Ç rfl h1,←Ð,ÿ];congr 1;refine Ç rfl fun ξ _=>?_;rw[←Ð];congr 1;dsimp[S_H];refine Ç rfl fun p _=>by congr 2;ring
 have iI:∑ξ:â H,‖cb ξ‖*‖ca ξ‖≤1:=by
  have mu:∑ξ:â H,‖cb ξ‖^2≤1:=by
   rw[a6 Ι];calc(1/(H:ℝ))*∑j:â H,‖Ι j‖^2≤(1/(H:ℝ))*∑_j:â H,(1:ℝ):=by gcongr with j _;have:‖Ι j‖≤1:=ϻ _;nlinarith[ē (Ι j)]
   _=1:=by simp[cR]
  have mr:∑ξ:â H,‖ca ξ‖^2≤1:=by
   have ms:∀ξ:â H,‖ca ξ‖=‖(1/(H:ℂ))*∑j:â H,Í (Ε j)*Æ (-2*Ò*Ã*(((j.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)))‖:=by intro ξ;rw[←norm_star];congr 1;dsimp[ca];rw[ϰ,map_div₀,map_one,Š,map_sum];congr 1;refine Ç rfl fun j _=>?_;rw[ϰ,←aH];congr 2;simp only[ϰ,map_div₀,map_ofNat,ŉ,bB,Š];ring
   simp_rw[ms];rw[a6 (fun j=>Í (Ε j))];calc
   (1/(H:ℝ))*∑j:â H,‖Í (Ε j)‖^2≤(1/(H:ℝ))*∑_j:â H,(1:ℝ):=by
    gcongr with j _;have:‖Í (Ε j)‖≤1:=by rw[norm_star];dsimp[Ε];rw[ϊ];exact ϻ _
    nlinarith[ē (Í (Ε j))]
   _=1:=by simp[cR]
  have uk:=aL í (fun ξ=>‖cb ξ‖) (fun ξ=>‖ca ξ‖);have fg:(∑ξ:â H,‖cb ξ‖*‖ca ξ‖)^2≤1:=by
   calc(∑ξ:â H,‖cb ξ‖*‖ca ξ‖)^2≤(∑ξ:â H,‖cb ξ‖^2)*(∑ξ:â H,‖ca ξ‖^2):=uk
   _≤1*1:=Ľ mu mr (ô fun _ _=>Ć _) ŵ
   _=1:=Ŕ 1
  nlinarith[ô fun ξ(_:ξ∈í)=>Ů (ē (cb ξ)) (ē (ca ξ))]
 have lJ:‖(H:ℂ)*∑ξ:â H,cb ξ*ca ξ*S_H (((h:â H)*ξ).val)‖≤(ε/64)*(H:ℝ)/À (H:ℝ)+(2/À (H:ℝ))*∑ξ∈ų,‖∑j∈Á 1 H,g (n+j)*Æ (2*Ò*Ã*(((-((ξ.val:ℕ):ℝ)/(H:ℝ):ℝ):ℂ))*(j:ℂ))‖:=by
  have cE:(í:ù (â H))=ų∪(í\ų):=(Finset.union_sdiff_of_subset (ec _)).symm;rw[õ,é,cE,ĭ Finset.disjoint_sdiff];have pG:(H:ℝ)*‖∑ξ∈í\ų,cb ξ*ca ξ*S_H (((h:â H)*ξ).val)‖≤(ε/64)*(H:ℝ)/À (H:ℝ):=by
   calc(H:ℝ)*‖∑ξ∈í\ų,_‖≤(H:ℝ)*∑ξ∈í\ų,‖cb ξ‖*‖ca ξ‖*‖S_H (((h:â H)*ξ).val)‖:=by gcongr;exact(ą _ _).trans (Ê fun ξ _=>by rw[õ,õ])
   _≤(H:ℝ)*∑ξ∈í\ų,‖cb ξ‖*‖ca ξ‖*((ε/64)/À (H:ℝ)):=by
    gcongr with ξ mK;have fL:¬((ε/64)/À (H:ℝ)≤‖S_H (((h:â H)*ξ).val)‖):=by have:=(Finset.mem_sdiff.mp mK).2;simpa[ų]using this
    exact le_of_lt (not_le.mp fL)
   _=((ε/64)*(H:ℝ)/À (H:ℝ))*∑ξ∈í\ų,‖cb ξ‖*‖ca ξ‖:=by rw[←ć];ring
   _≤((ε/64)*(H:ℝ)/À (H:ℝ))*1:=by gcongr;exact(Î (ec _) fun _ _ _=>by positivity).trans iI
   _=(ε/64)*(H:ℝ)/À (H:ℝ):=ġ _
  have pJ:(H:ℝ)*‖∑ξ∈ų,cb ξ*ca ξ*S_H (((h:â H)*ξ).val)‖≤(2/À (H:ℝ))*∑ξ∈ų,‖∑j∈Á 1 H,g (n+j)*Æ (2*Ò*Ã*(((-((ξ.val:ℕ):ℝ)/(H:ℝ):ℝ):ℂ))*(j:ℂ))‖:=by
   have kf:∀ξ,‖ca ξ‖≤1:=fun ξ=>by
    dsimp[ca];rw[õ,Ţ,bS,é];calc(1/(H:ℝ))*‖∑j:â H,_‖≤(1/(H:ℝ))*∑j:â H,‖Ε j*Æ _‖:=by gcongr;exact ą _ _
    _≤(1/(H:ℝ))*∑_j:â H,(1:ℝ):=by
     gcongr with j _;rw[õ];have lQ:‖Æ (2*Ò*Ã*(((j.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)))‖=1:=by
      have:(2*(Ò:ℂ)*Ã*(((j.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ)))=2*Ò*Ã*(((((j.val:ℕ):ℝ)*((ξ.val:ℕ):ℝ)/(H:ℝ):ℝ):ℂ)):=by push_cast;ring
      rw[this];exact aT _
     rw[lQ,ġ];dsimp[Ε];rw[ϊ];exact ϻ _
    _=1:=by simp[cR]
   have qv:∀k,‖S_H k‖≤2/À (H:ℝ):=fun k=>by
    dsimp[S_H];calc‖∑p∈ai,_‖≤∑p∈ai,‖((1:ℂ)/(p:ℂ))*Æ _‖:=ą _ _
    _=∑p∈ai,(1:ℝ)/(p:ℝ):=by
     refine Ç rfl fun p _=>?_;rw[õ,Ţ,bS,é];have lQ:‖Æ (-2*Ò*Ã*((k:ℂ)*(p:ℂ)/(H:ℂ)))‖=1:=by
      have:(-2*(Ò:ℂ)*Ã*((k:ℂ)*(p:ℂ)/(H:ℂ)))=2*Ò*Ã*(((-((k:ℝ)*(p:ℝ)/(H:ℝ)):ℝ):ℂ)):=by push_cast;ring
      rw[this];exact aT _
     rw[lQ,ġ]
    _≤2/À (H:ℝ):=f4
   have kg:∀ξ:â H,(H:ℝ)*‖cb ξ‖=‖∑j∈Á 1 H,g (n+j)*Æ (2*Ò*Ã*(((-((ξ.val:ℕ):ℝ)/(H:ℝ):ℝ):ℂ))*(j:ℂ))‖:=by
    intro ξ;dsimp[cb];rw[õ,Ţ,bS,é,←ϯ,cO fz.ne',Ŕ];have pA:‖Æ (-2*Ò*Ã*(((ξ.val:ℕ):ℂ)/(H:ℂ)))‖=1:=by
     have:(-2*(Ò:ℂ)*Ã*(((ξ.val:ℕ):ℂ)/(H:ℂ)))=2*Ò*Ã*(((-((ξ.val:ℕ):ℝ)/(H:ℝ):ℝ):ℂ)):=by push_cast;ring
     rw[this];exact aT _
    rw[←Ŕ (‖∑j:â H,_‖),←pA,←õ,Ð];congr 1;refine ŗ (fun j _=>j.val+1) ?_ ?_ ?_ ?_;·intro j _;rw[Ä];exact⟨by omega,j.val_lt⟩
    ·intro ŀ _ ō _ h;exact ű H (by omega)
    ·intro k hk;rw[Ä]at hk;exact⟨((k-1:ℕ):â H),Ē _,by rw[ł (by omega)];omega⟩
    ·intro j _;dsimp[Ι];have:Æ (-2*Ò*Ã*(((ξ.val:ℕ):ℂ)/(H:ℂ)))*(g (n+j.val+1)*Æ (-2*Ò*Ã*(((j.val:ℕ):ℂ)*((ξ.val:ℕ):ℂ)/(H:ℂ))))=g (n+(j.val+1))*Æ (2*Ò*Ã*(((-((ξ.val:ℕ):ℝ)/(H:ℝ):ℝ):ℂ))*((j.val+1:ℕ):ℂ)):=by rw[mul_left_comm,←Ę,Nat.add_assoc];congr 2;push_cast;ring
     exact this
   calc(H:ℝ)*‖∑ξ∈ų,_‖≤(H:ℝ)*∑ξ∈ų,‖cb ξ‖*‖ca ξ‖*‖S_H (((h:â H)*ξ).val)‖:=by gcongr;exact(ą _ _).trans (Ê fun ξ _=>by rw[õ,õ])
   _≤(H:ℝ)*∑ξ∈ų,‖cb ξ‖*1*(2/À (H:ℝ)):=by
    gcongr with ξ _;·exact kf ξ
    ·exact qv _
   _=(2/À (H:ℝ))*∑ξ∈ų,((H:ℝ)*‖cb ξ‖):=by rw[Ð,Ð];exact Ç rfl fun ξ _=>by ring
   _=_:=by congr 1;exact Ç rfl fun ξ _=>kg ξ
  calc(H:ℝ)*‖(∑ξ∈ų,_)+(∑ξ∈í\ų,_)‖≤(H:ℝ)*(‖∑ξ∈ų,_‖+‖∑ξ∈í\ų,_‖):=by gcongr;exact aK _ _
  _=(H:ℝ)*‖∑ξ∈ų,_‖+(H:ℝ)*‖∑ξ∈í\ų,_‖:=d5 _ _ _
  _≤_:=by linarith[pG,pJ]
 have bm:=aK ((∑p∈ai,((1:ℂ)/(p:ℂ))*∑j∈Á 1 H,if j+p*h≤H then g (n+j)*Í (g (n+j+p*h))else 0)-(∑p∈ai,((1:ℂ)/(p:ℂ))*∑j:â H,Ι j*Ε (j+((p*h:ℕ):â H)))) (∑p∈ai,((1:ℂ)/(p:ℂ))*∑j:â H,Ι j*Ε (j+((p*h:ℕ):â H)));rw[sub_add_cancel,oz]at bm;rw[oz]at n9;have zs:(ε/32)*(H:ℝ)/À (H:ℝ)=(ε/64)*(H:ℝ)/À (H:ℝ)+(ε/64)*(H:ℝ)/À (H:ℝ):=by ring
 linarith[bm,n9,lJ,zs]
lemma d0{fQ A₂ ε:ℝ}{s₀ H₁:ℕ}(eL:1≤fQ)(iN:0<ε):∃A:ℝ,1≤A∧fQ≤A∧A₂≤A∧(16:ℝ)≤A∧∀X:ℕ,A≤(X:ℝ)→4≤À (X:ℝ)∧s₀≤È X∧3*(s₀:ℝ)/(È X:ℝ)≤(ε/4)*À (X:ℝ)∧2*H₁*(H₁+1)≤È X∧8*(4*À (H₁:ℝ)+8)/À (X:ℝ)≤ε/64:=by
 have lj:Tendsto (fun n:ℕ=>À (n:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop;have h1:∀ᶠn:ℕ in atTop,max (max 4 (12*(s₀:ℝ)/ε)) (512*(4*À (H₁:ℝ)+8)/ε)≤À (n:ℝ):=lj.eventually (Filter.eventually_ge_atTop _);obtain⟨N₁,tt⟩:=Filter.eventually_atTop.mp h1;let t1:ℕ:=max (max N₁ 16) ((max s₀ (2*H₁*(H₁+1)))^2);let A:ℝ:=max (max fQ A₂) (t1:ℝ);refine⟨A,Ö eL (Ö (ä _ _) (ä _ _)),Ö (ä _ _) (ä _ _),Ö (ß _ _) (ä _ _),Ö (by exact_mod_cast Ö (ß N₁ 16) (ä _ _)) (ß _ _),fun X hX=>?_⟩;have iv:t1≤X:=by exact_mod_cast(ß _ _).trans hX
 have qn:N₁≤X:=Ö (Ö (ä _ _) (ä _ _)) iv;have gf:=tt X qn;have bX:4≤À (X:ℝ):=Ö (Ö (ä _ _) (ä _ _)) gf;have fh:max s₀ (2*H₁*(H₁+1))≤È X:=by refine cw.mpr ?_;rw[←sq];exact Ö (ß _ _) iv
 refine⟨bX,Ö (ä _ _) fh,?_,Ö (ß _ _) fh,?_⟩
 ·have pj:12*(s₀:ℝ)/ε≤À (X:ℝ):=Ö (Ö (ß _ _) (ä _ _)) gf;have uE:(1:ℝ)≤(È X:ℝ):=by exact_mod_cast cw.mpr (by have:16≤X:=Ö (Ö (ß _ _) (ä _ _)) iv;omega)
  calc 3*(s₀:ℝ)/(È X:ℝ)≤3*(s₀:ℝ)/1:=ñ (by positivity) zero_lt_one uE
  _=3*(s₀:ℝ):=div_one _
  _≤(ε/4)*À (X:ℝ):=by have:=(Ā iN).mp pj;linarith
 ·have ll:512*(4*À (H₁:ℝ)+8)/ε≤À (X:ℝ):=Ö (ß _ _) gf;have ï:0<À (X:ℝ):=by linarith
  rw[Ā ï];have:=(Ā iN).mp ll;linarith
lemma bc{X H h:ℕ}[aE H]{ε cX ce:ℝ}(bX:4≤À (X:ℝ))(β:0<À (H:ℝ))(iN:0<ε)(f5:0<cX)(fS:ce=ε/(512*(cX+1)))(ai:ù ℕ)(ų:ù (â H))(g:ℕ→ℂ)(tz:(1/4)*À (X:ℝ)≤∑n∈Á (È X+1) X,(1:ℝ)/(n:ℝ))(gA:(ų.card:ℝ)≤cX)(gt:∀n:ℕ,‖∑p∈ai,((1:ℂ)/(p:ℂ))*∑j∈Á 1 H,if j+p*h≤H then g (n+j)*Í (g (n+j+p*h))else 0‖≤(ε/32)*(H:ℝ)/À (H:ℝ)+(2/À (H:ℝ))*∑ξ∈ų,‖∑j∈Á 1 H,g (n+j)*Æ (2*Ò*Ã*(((-((ξ.val:ℕ):ℝ)/(H:ℝ):ℝ):ℂ))*(j:ℂ))‖)(gq:∀ξ∈ų,∑n∈Á (È X+1) X,(1/((H:ℝ)*(n:ℝ)))*‖∑j∈Á 1 H,g (n+j)*Æ (2*Ò*Ã*(((-((ξ.val:ℕ):ℝ)/(H:ℝ):ℝ):ℂ))*(j:ℂ))‖≤ce*À (X:ℝ)):let L:ℝ:=∑n∈Á (È X+1) X,(1:ℝ)/(n:ℝ);‖(1/(L:ℂ))*∑n∈Á (È X+1) X,(1/(n:ℂ))*∑p∈ai,((1:ℂ)/(p:ℂ))*∑j∈Á 1 H,if j+p*h≤H then g (n+j)*Í (g (n+j+p*h))else 0‖≤(3*ε/64)*(H:ℝ)/À (H:ℝ):=by
 intro L;have b9:1≤H:=đ (cv H);have fz:(0:ℝ)<(H:ℝ):=by exact_mod_cast b9
 have de:0<L:=by linarith
 have fa:0<ce:=by rw[fS];positivity
 have iC:(1/L)*∑n∈Á (È X+1) X,(1/(n:ℝ))*((2/À (H:ℝ))*∑ξ∈ų,‖∑j∈Á 1 H,g (n+j)*Æ (2*Ò*Ã*(((-((ξ.val:ℕ):ℝ)/(H:ℝ):ℝ):ℂ))*(j:ℂ))‖)≤(ε/64)*(H:ℝ)/À (H:ℝ):=by
  have kI:(1/L)*∑n∈Á (È X+1) X,(1/(n:ℝ))*((2/À (H:ℝ))*∑ξ∈ų,‖∑j∈Á 1 H,g (n+j)*Æ (2*Ò*Ã*(((-((ξ.val:ℕ):ℝ)/(H:ℝ):ℝ):ℂ))*(j:ℂ))‖)=(2*(H:ℝ)/(L*À (H:ℝ)))*∑ξ∈ų,∑n∈Á (È X+1) X,(1/((H:ℝ)*(n:ℝ)))*‖∑j∈Á 1 H,g (n+j)*Æ (2*Ò*Ã*(((-((ξ.val:ℕ):ℝ)/(H:ℝ):ℝ):ℂ))*(j:ℂ))‖:=by simp_rw[←ϯ,Ð];rw[ÿ];refine Ç rfl fun ξ _=>?_;refine Ç rfl fun n _=>?_;field_simp[de.ne',β.ne',fz.ne']
  rw[kI];calc(2*(H:ℝ)/(L*À (H:ℝ)))*∑ξ∈ų,_≤(2*(H:ℝ)/(L*À (H:ℝ)))*∑xw∈ų,(ce*À (X:ℝ)):=by gcongr with ξ mK;exact gq ξ mK
  _=(2*(H:ℝ)/À (H:ℝ))*(À (X:ℝ)/L)*((ų.card:ℝ)*ce):=by simp;ring
  _≤(2*(H:ℝ)/À (H:ℝ))*4*(cX*ce):=by
   have rl:À (X:ℝ)/L≤4:=by rw[Ā de];linarith
   gcongr
  _≤(ε/64)*(H:ℝ)/À (H:ℝ):=by
   have y5:8*(cX*ce)≤ε/64:=by
    rw[fS];have h1:cX/(cX+1)≤1:=(Ņ (by positivity)).mpr (by linarith);calc 8*(cX*(ε/(512*(cX+1))))=(ε/64)*(cX/(cX+1)):=by field_simp[(by positivity:cX+1≠0)];ring
    _≤(ε/64)*1:=by gcongr
    _=ε/64:=ġ _
   calc(2*(H:ℝ)/À (H:ℝ))*4*(cX*ce)=(8*(cX*ce))*((H:ℝ)/À (H:ℝ)):=by ring
   _≤(ε/64)*((H:ℝ)/À (H:ℝ)):=by gcongr
   _=(ε/64)*(H:ℝ)/À (H:ℝ):=by ring
 rw[õ,Ţ,bS,Č,Ġ de.le];calc(1/L)*‖∑n∈Á (È X+1) X,_‖≤(1/L)*∑n∈Á (È X+1) X,(1/(n:ℝ))*‖∑p∈ai,((1:ℂ)/(p:ℂ))*∑j∈Á 1 H,if j+p*h≤H then g (n+j)*Í (g (n+j+p*h))else 0‖:=by gcongr;exact(ą _ _).trans (Ê fun n _=>by rw[õ,Ţ,bS,é])
 _≤(1/L)*∑n∈Á (È X+1) X,(1/(n:ℝ))*((ε/32)*(H:ℝ)/À (H:ℝ)+(2/À (H:ℝ))*∑ξ∈ų,‖∑j∈Á 1 H,g (n+j)*Æ (2*Ò*Ã*(((-((ξ.val:ℕ):ℝ)/(H:ℝ):ℝ):ℂ))*(j:ℂ))‖):=by gcongr with n _;exact gt n
 _=((ε/32)*(H:ℝ)/À (H:ℝ))+(1/L)*∑n∈Á (È X+1) X,(1/(n:ℝ))*((2/À (H:ℝ))*∑ξ∈ų,‖∑j∈Á 1 H,g (n+j)*Æ (2*Ò*Ã*(((-((ξ.val:ℕ):ℝ)/(H:ℝ):ℝ):ℂ))*(j:ℂ))‖):=by simp_rw[d5,ċ,d5];congr 1;rw[←ć];change(1/L)*(L*((ε/32)*(H:ℝ)/À (H:ℝ)))=_;field_simp[de.ne']
 _≤(ε/32)*(H:ℝ)/À (H:ℝ)+(ε/64)*(H:ℝ)/À (H:ℝ):=by linarith[iC]
 _=(3*ε/64)*(H:ℝ)/À (H:ℝ):=by ring
end
section
open Finset MeasureTheory Set
lemma cA(f:ℕ→ℂ)(a b:ℕ):ň (fun t:ℝ=>‖∑p∈(Á a b).filter Ó,f p*(p:ℂ)^(-(1+Ã*t))‖):=by
 apply Continuous.norm;apply Ż;intro p hp;apply Ϯ İ;have rg:(p:ℂ)≠0:=by exact_mod_cast(Å.1 hp).2.pos.ne'
 have:(fun t:ℝ=>(p:ℂ)^(-(1+Ã*t)))=fun t:ℝ=>Æ (Ź p*(-(1+Ã*t))):=by funext t;rw[ā rg]
 rw[this];fun_prop
lemma cT(s:ù ℕ)(hs:∀j∈s,2≤j):∑j∈s,(1:ℝ)/(j:ℝ)^2≤1:=by
 by_cases bJ:s.Nonempty
 ·set M:=s.max' bJ;have Ŭ:s⊆Á 2 M:=fun j hj=>Ä.2 ⟨hs j hj,Finset.le_max' s j hj⟩;calc∑j∈s,(1:ℝ)/(j:ℝ)^2≤∑j∈Á 2 M,(1:ℝ)/(j:ℝ)^2:=Î Ŭ fun _ _ _=>by positivity
  _≤∑j∈Á 2 M,(1/((j-1:ℕ):ℝ)-1/(j:ℝ)):=by
   refine Ê fun j hj=>?_;rw[Ä]at hj;have i8:(0:ℝ)<(j-1:ℕ):=by exact_mod_cast(by omega:0<j-1)
   have wY:(0:ℝ)<j:=by exact_mod_cast(by omega:0<j)
   have ga:(1:ℝ)/((j-1:ℕ):ℝ)-1/(j:ℝ)=1/(((j-1:ℕ):ℝ)*(j:ℝ)):=by
    have h1:((j-1:ℕ):ℝ)+1=(j:ℝ):=by exact_mod_cast ak (by omega:1≤j)
    field_simp;linarith
   rw[ga];refine Ü (by positivity) ?_;have bK:((j-1:ℕ):ℝ)≤(j:ℝ):=by exact_mod_cast a5 j 1
   nlinarith
  _≤1:=by
   have y7:2≤M:=hs M (Finset.max'_mem s bJ);have jL:∀M':ℕ,2≤M'→∑j∈Á 2 M',(1/((j-1:ℕ):ℝ)-1/(j:ℝ))=1-1/(M':ℝ):=by
    intro M' y8;induction M',y8 using ş with
    |base=>norm_num
    |succ k hk ih=>
     have cq:Á 2 (k+1)=insert (k+1) (Á 2 k):=by ext x;simp only[Ä,à];omega
     rw[cq,è (by simp),ih,Ī];ring
   rw[jL M y7];have:(0:ℝ)≤1/(M:ℝ):=by positivity
   linarith
 ·rw[Finset.not_nonempty_iff_eq_empty.1 bJ];norm_num
end
section
open Finset
open scoped Classical
lemma cs{X Ĝ:ℝ}(hX:Â 16≤X)(os:1≤À Ĝ)(j:ℕ):j∈(Á (1:ℕ) ⌊Ë (À X)⌋₊).filter (fun j:ℕ=>(if j=1 then Ĝ else Â ((j:ℝ)^(4*j+2)*À Ĝ^j))≤Â (Ë (À X)))↔1≤j∧(if j=1 then Ĝ else Â ((j:ℝ)^(4*j+2)*À Ĝ^j))≤Â (Ë (À X)):=by
 have or:16≤À X:=by rw[←á 16];exact Ì (Ñ 16) hX
 have xY:4≤Ë (À X):=by rw[show(4:ℝ)=Ë 16 by norm_num];exact Ś or
 simp only[Å,Ä];constructor;·rintro⟨⟨i8,_⟩,hQ⟩;exact⟨i8,hQ⟩
 ·rintro⟨i8,hQ⟩;refine⟨⟨i8,?_⟩,hQ⟩;rw[ă (by linarith)];by_cases hj:j=1;·subst hj;norm_num;linarith
  ·have zP:2≤j:=by omega
   have y1:Â ((j:ℝ)^(4*j+2)*À Ĝ^j)≤Â (Ë (À X)):=by simpa[hj]using hQ
   have ek:=ö.1 y1;have sE:(j:ℝ)≤(j:ℝ)^(4*j+2):=by
    have vs:(1:ℝ)≤j:=by exact_mod_cast i8
    calc(j:ℝ)=(j:ℝ)^1:=(pow_one _).symm
    _≤(j:ℝ)^(4*j+2):=aj vs (by omega)
   have wI:(1:ℝ)≤À Ĝ^j:=dj os;nlinarith
lemma dx{X P₁ Ĝ:ℝ}(hX:Â 16≤X)(os:1≤À Ĝ)(n:ℕ):let ż:ù ℕ:=(Á 1 ⌊Ë (À X)⌋₊).filter (fun j=>(if j=1 then Ĝ else Â ((j:ℝ)^(4*j+2)*À Ĝ^j))≤Â (Ë (À X)));let Ĩ:Set ℕ:={n|∀j:ℕ,1≤j→(if j=1 then Ĝ else Â ((j:ℝ)^(4*j+2)*À Ĝ^j))≤Â (Ë (À X))→∃p:ℕ,p.Prime∧p∣n∧(if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Ĝ^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Ĝ else Â ((j:ℝ)^(4*j+2)*À Ĝ^j))};∑ŏ∈ż.powerset,(-1:ℂ)^ŏ.card*(if∀j∈ŏ,∀p:ℕ,p.Prime→p∣n→¬((if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Ĝ^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Ĝ else Â ((j:ℝ)^(4*j+2)*À Ĝ^j)))then(1:ℂ)else 0)=Ĩ.indicator (fun _=>(1:ℂ)) n:=by
 classical
  dsimp only;set ż:ù ℕ:=(Á 1 ⌊Ë (À X)⌋₊).filter (fun j=>(if j=1 then Ĝ else Â ((j:ℝ)^(4*j+2)*À Ĝ^j))≤Â (Ë (À X)));set Ĩ:Set ℕ:={n|∀j:ℕ,1≤j→(if j=1 then Ĝ else Â ((j:ℝ)^(4*j+2)*À Ĝ^j))≤Â (Ë (À X))→∃p:ℕ,p.Prime∧p∣n∧(if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Ĝ^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Ĝ else Â ((j:ℝ)^(4*j+2)*À Ĝ^j))};set B:ù ℕ:=ż.filter (fun j=>∀p:ℕ,p.Prime→p∣n→¬((if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Ĝ^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Ĝ else Â ((j:ℝ)^(4*j+2)*À Ĝ^j))))with jw;have hg:∀ŏ∈ż.powerset,(if∀j∈ŏ,∀p:ℕ,p.Prime→p∣n→¬((if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Ĝ^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Ĝ else Â ((j:ℝ)^(4*j+2)*À Ĝ^j)))then(1:ℂ)else 0)=if ŏ⊆B then(1:ℂ)else 0:=by
   intro ŏ dG;have kq:ŏ⊆ż:=ķ.1 dG;simp only[jw,Finset.subset_iff,Å];by_cases h:∀j∈ŏ,∀p:ℕ,p.Prime→p∣n→¬((if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Ĝ^(j-1)*À P₁))≤(p:ℝ)∧(p:ℝ)≤(if j=1 then Ĝ else Â ((j:ℝ)^(4*j+2)*À Ĝ^j)));·rw[ů h,ů (fun j hj=>⟨kq hj,h j hj⟩)]
   ·rw[ū h,ū (fun h'=>h (fun j hj=>(h' hj).2))]
  rw[Ç rfl fun ŏ dG=>by rw[hg ŏ dG]];have iT:B.powerset⊆ż.powerset:=Finset.powerset_mono.2 (ľ _ _);have bI:∑ŏ∈ż.powerset,(-1:ℂ)^ŏ.card*(if ŏ⊆B then(1:ℂ)else 0)=∑ŏ∈B.powerset,(-1:ℂ)^ŏ.card:=by
   rw[←ύ iT];·refine Ç rfl fun ŏ dG=>by rw[ů (ķ.1 dG),ġ]
   ·intro ŏ _ ks;rw[ķ]at ks;rw[ū ks,dE]
  rw[bI];have g4:B=∅↔n∈Ĩ:=by
   simp only[jw,Ř,Ĩ,ϣ];constructor;·intro h j i8 hQ;have sC:j∈ż:=(cs hX os j).2 ⟨i8,hQ⟩;have:=h sC;push_neg at this;exact this
   ·intro h j hj;obtain⟨i8,hQ⟩:=(cs hX os j).1 hj;push_neg;exact h j i8 hQ
  by_cases ut:B=∅;·rw[ut,Finset.powerset_empty,ϕ,Finset.card_empty,pow_zero];rw[ĉ (g4.1 ut)]
  ·rw[ó (fun hn=>ut (g4.2 hn))];have dT:=Finset.sum_powerset_neg_one_pow_card (x:=B);have bZ:(∑ŏ∈B.powerset,(-1:ℤ)^ŏ.card:ℤ)=0:=by simpa[ut]using dT
   have:(∑ŏ∈B.powerset,(-1:ℂ)^ŏ.card)=((∑ŏ∈B.powerset,(-1:ℤ)^ŏ.card:ℤ):ℂ):=by push_cast;rfl
   rw[this,bZ,Int.cast_zero]
end
section
open Finset MeasureTheory Set
open scoped Classical
lemma aO(I:ù ℕ)(c:ℕ→ℂ)(hI:∀m∈I,0< m):ň (fun t:ℝ=>∑m∈I,c m*(m:ℂ)^(-(1+Ã*t))):=by
 apply Ż;intro m hm;apply Ϯ İ;have dy:(m:ℂ)≠0:=by exact_mod_cast(hI m hm).ne'
 have:(fun t:ℝ=>(m:ℂ)^(-(1+Ã*t)))=fun t:ℝ=>Æ (Ź m*(-(1+Ã*t))):=by funext t;rw[ā dy]
 rw[this];fun_prop
lemma cr(J:ù ℕ)(a:ℕ→ℂ)(db:∀m∈J,0< m):ň (fun t:ℝ=>∑m∈J,a m*(m:ℂ)^(-(1+Ã*t))):=by
 apply Ż;intro m hm;apply Ϯ İ;have s6:(fun t:ℝ=>(m:ℂ)^(-(1+Ã*t)))=fun t=>(m:ℂ)⁻¹*Æ (↑(-(t*À m))*Ã):=by
  funext t;have dy:(0:ℝ)< m:=by exact_mod_cast db m hm
  have pL:(m:ℂ)≠0:=by exact_mod_cast(db m hm).ne'
  rw[ā pL,←Ĳ,←Τ dy.le];have qk:(À m:ℂ)*-(1+Ã*t)=-(À m:ℂ)+↑(-(t*À m))*Ã:=by push_cast;ring
  rw[qk,Ę,Complex.exp_neg,←bA,û dy,Ĳ]
 rw[s6];fun_prop
lemma bf{T δ:ℝ}(hT:1≤T)(zG:0<δ){E:Set ℝ}(e5:Ŷ E)(dZ:E⊆ś (-T) T){g:ℝ→ℝ}(jb:ň g)(sN:∀t,0≤g t):∃ϴ ϳ:ù ℝ,(∀t∈ϴ,t∈E)∧(∀æ∈ϴ,∀å∈ϴ,æ≠å→1≤|æ-å|)∧(∀t∈ϳ,t∈E)∧(∀æ∈ϳ,∀å∈ϳ,æ≠å→1≤|æ-å|)∧∫t in E,g t≤(∑t∈ϴ,g t)+(∑t∈ϳ,g t)+δ:=by
 set K:ℕ:=⌈T⌉₊;set mP:ù ℤ:=Á (-(K:ℤ)) (K:ℤ);have rr:1≤ mP.card:=a9.2 ⟨0,Ä.2 ⟨by omega,by omega⟩⟩;have qf:E⊆⋃k∈mP,(E∩Ū (k:ℝ) ((k:ℝ)+1)):=by
  intro t ht;have t4:=dZ ht;simp only[Set.mem_iUnion];refine⟨⌊t⌋,?_,ht,Int.floor_le t,Int.lt_floor_add_one t⟩;rw[Ä];have hK:T≤(K:ℝ):=ŕ T;have h1:((-(K:ℤ):ℤ):ℝ)≤t:=by push_cast;linarith[t4.1]
  have h2:t≤(K:ℝ):=by linarith[t4.2]
  exact⟨Int.le_floor.2 h1,by exact_mod_cast(Int.floor_le t).trans h2⟩
 set ε:ℝ:=δ/(mP.card:ℝ);have t3:0<ε:=by positivity
 have vO:BddAbove (g '' ś (-T) T):=isCompact_Icc.bddAbove_image jb.continuousOn;have og:∀k∈mP,(E∩Ū (k:ℝ) ((k:ℝ)+1)).Nonempty→∃t∈E∩Ū (k:ℝ) ((k:ℝ)+1),∀x∈E∩Ū (k:ℝ) ((k:ℝ)+1),g x≤g t+ε:=by intro k _ bJ;set S:=g ''(E∩Ū (k:ℝ) ((k:ℝ)+1));have vY:S.Nonempty:=bJ.image g;have tk:BddAbove S:=vO.mono (Set.image_mono fun x hx=>dZ hx.1);obtain⟨y,xN,xM⟩:=exists_lt_of_lt_csSup vY (by linarith:sSup S-ε<sSup S);rcases xN with⟨t,ht,rfl⟩;refine⟨t,ht,fun x hx=>?_⟩;linarith[le_csSup tk ⟨x,hx,rfl⟩]
 let ο:ù ℤ:=mP.filter (fun k:ℤ=>(E∩Ū (k:ℝ) ((k:ℝ)+1)).Nonempty);let b5:ℤ→ℝ:=fun k=>if h:k∈mP∧(E∩Ū (k:ℝ) ((k:ℝ)+1)).Nonempty then Classical.choose (og k h.1 h.2)else 0;have aA:∀k∈ο,b5 k∈E∩Ū (k:ℝ) ((k:ℝ)+1)∧∀x∈E∩Ū (k:ℝ) ((k:ℝ)+1),g x≤g (b5 k)+ε:=by intro k hk;have h1:k∈mP∧(E∩Ū (k:ℝ) ((k:ℝ)+1)).Nonempty:=Å.1 hk;simp only[b5,dif_pos h1];exact Classical.choose_spec (og k h1.1 h1.2)
 let q6:=ο.filter (fun k=>Even k);let q5:=ο.filter (fun k=>¬Even k);let ϴ:=q6.image b5;let ϳ:=q5.image b5;have mL:∀(A:ù ℤ),A⊆ο→(∀aV∈A,∀aU∈A,aV≠aU→2≤|aV-aU|)→(∀t∈A.image b5,t∈E)∧(∀æ∈A.image b5,∀å∈A.image b5,æ≠å→1≤|æ-å|)∧(∑k∈A,g (b5 k)=∑t∈A.image b5,g t):=by
  intro A hA vz;have fq:∀aV∈A,∀aU∈A,b5 aV=b5 aU→aV=aU:=by
   intro aV dL aU dK am;by_contra bJ;have h1:=(aA aV (hA dL)).1.2;have h2:=(aA aU (hA dK)).1.2;rw[am]at h1;rcases aZ bJ with eP|lG
   ·have:(aV:ℝ)+1≤(aU:ℝ):=by exact_mod_cast cd.2 eP
    linarith[h1.2,h2.1]
   ·have:(aU:ℝ)+1≤(aV:ℝ):=by exact_mod_cast cd.2 lG
    linarith[h2.2,h1.1]
  refine⟨?_,?_,(ŭ fq).symm⟩;·intro t ht;rcases ď.1 ht with⟨k,hk,rfl⟩;exact(aA k (hA hk)).1.1
  ·intro æ c_ å ſ bJ;rcases ď.1 c_ with⟨aV,dL,rfl⟩;rcases ď.1 ſ with⟨aU,dK,rfl⟩;have sA:aV≠aU:=fun h=>bJ (by rw[h]);have h1:=(aA aV (hA dL)).1.2;have h2:=(aA aU (hA dK)).1.2;have w4:2≤|aV-aU|:=vz aV dL aU dK sA;rcases aZ sA with eP|lG
   ·have bK:(aV:ℝ)+2≤(aU:ℝ):=by
     have:aV+2≤aU:=by rw[abs_of_neg (sub_neg.2 eP)]at w4;omega
     exact_mod_cast this
    rw[ϱ,Ĭ (by linarith[h1.2,h2.1])];linarith[h1.2,h2.1]
   ·have bK:(aU:ℝ)+2≤(aV:ℝ):=by
     have:aU+2≤aV:=by rw[ħ (sub_pos.2 lG)]at w4;omega
     exact_mod_cast this
    rw[Ĭ (by linarith[h2.2,h1.1])];linarith[h2.2,h1.1]
 have o1:=mL q6 (ľ _ _) fun aV dL aU dK bJ=>by
  rcases(Å.1 dL).2 with⟨a,rfl⟩;rcases(Å.1 dK).2 with⟨b,rfl⟩;have:a≠b:=fun h=>bJ (by rw[h]);have:(a+a)-(b+b)=2*(a-b):=by ring
  rw[this,ζ,Ĭ (by norm_num:(0:ℤ)≤2)];have:1≤|a-b|:=by
   rcases aZ ‹a≠b›with h|h;·rw[abs_of_neg (by omega)];omega
   ·rw[ħ (by omega)];omega
  omega
 have o0:=mL q5 (ľ _ _) fun aV dL aU dK bJ=>by
  rcases Int.not_even_iff_odd.1 (Å.1 dL).2 with⟨a,rfl⟩;rcases Int.not_even_iff_odd.1 (Å.1 dK).2 with⟨b,rfl⟩;have:a≠b:=fun h=>bJ (by rw[h]);have:(2*a+1)-(2*b+1)=2*(a-b):=by ring
  rw[this,ζ,Ĭ (by norm_num:(0:ℤ)≤2)];have:1≤|a-b|:=by
   rcases aZ ‹a≠b›with h|h;·rw[abs_of_neg (by omega)];omega
   ·rw[ħ (by omega)];omega
  omega
 refine⟨ϴ,ϳ,o1.1,o1.2.1,o0.1,o0.2.1,?_⟩;have lD:Ě g E Þ:=jb.continuousOn.integrableOn_Icc.mono_set dZ;have kO:∫t in E,g t≤∑k∈ο,∫t in(E∩Ū (k:ℝ) ((k:ℝ)+1)),g t:=by
  have cE:E=⋃k∈ο,(E∩Ū (k:ℝ) ((k:ℝ)+1)):=by
   ext t;constructor;·intro ht;have:=qf ht;simp only[Set.mem_iUnion]at this⊢;rcases this with⟨k,hk,fN⟩;exact⟨k,Å.2 ⟨hk,⟨t,fN⟩⟩,fN⟩
   ·intro ht;simp only[Set.mem_iUnion]at ht;rcases ht with⟨_,_,fN⟩;exact fN.1
  have aa:(ο:Set ℤ).PairwiseDisjoint (fun k=>E∩Ū (k:ℝ) ((k:ℝ)+1)):=by
   intro aV _ aU _ bJ;rw[Function.onFun,Set.disjoint_left];intro t h1 h2;rcases aZ bJ with eP|lG
   ·have:(aV:ℝ)+1≤(aU:ℝ):=by exact_mod_cast cd.2 eP
    linarith[h1.2.2,h2.2.1]
   ·have:(aU:ℝ)+1≤(aV:ℝ):=by exact_mod_cast cd.2 lG
    linarith[h2.2.2,h1.2.1]
  conv_lhs=>rw[cE]
  rw[MeasureTheory.integral_biUnion_finset ο (fun k _=>e5.inter measurableSet_Ico) aa (fun k _=>lD.mono_set Set.inter_subset_left)]
 have pz:∀k∈ο,∫t in(E∩Ū (k:ℝ) ((k:ℝ)+1)),g t≤g (b5 k)+ε:=by
  intro k hk;have gK:Þ (E∩Ū (k:ℝ) ((k:ℝ)+1))≤1:=by
   calc Þ (E∩Ū (k:ℝ) ((k:ℝ)+1))≤Þ (Ū (k:ℝ) ((k:ℝ)+1)):=measure_mono Set.inter_subset_right
   _=bz (((k:ℝ)+1)-(k:ℝ)):=Real.volume_Ico
   _=1:=by simp
  have p_:Þ (E∩Ū (k:ℝ) ((k:ℝ)+1))≠⊤:=ne_top_of_le_ne_top ENNReal.one_ne_top gK;calc∫t in(E∩Ū (k:ℝ) ((k:ℝ)+1)),g t≤∫_t in(E∩Ū (k:ℝ) ((k:ℝ)+1)),(g (b5 k)+ε):=į (lD.mono_set Set.inter_subset_left) (integrableOn_const p_) (e5.inter measurableSet_Ico) (aA k hk).2
  _=(Þ (E∩Ū (k:ℝ) ((k:ℝ)+1))).toReal*(g (b5 k)+ε):=by rw[MeasureTheory.setIntegral_const,aJ];rfl
  _≤1*(g (b5 k)+ε):=by apply Ú _ (by linarith[sN (b5 k)]);exact ENNReal.toReal_le_of_le_ofReal ŵ (by simpa using gK)
  _=g (b5 k)+ε:=Ŕ _
 have hO:∑k∈ο,g (b5 k)=(∑t∈ϴ,g t)+(∑t∈ϳ,g t):=by have aa:ρ q6 q5:=Φ.2 fun _ _ h1 h2=>h2 h1;rw[←Finset.filter_union_filter_not_eq (fun k=>Even k) ο,ĭ aa,o1.2.2,o0.2.2]
 have t2:∑_k∈ο,ε≤δ:=by
  rw[ø,Đ];have bK:(ο.card:ℝ)≤(mP.card:ℝ):=by exact_mod_cast ī (ľ _ _)
  calc(ο.card:ℝ)*ε≤(mP.card:ℝ)*(δ/(mP.card:ℝ)):=by gcongr
  _=δ:=by field_simp
 calc∫t in E,g t≤∑k∈ο,∫t in(E∩Ū (k:ℝ) ((k:ℝ)+1)),g t:=kO
 _≤∑k∈ο,(g (b5 k)+ε):=Ê pz
 _=(∑k∈ο,g (b5 k))+∑_k∈ο,ε:=ċ
 _≤(∑t∈ϴ,g t)+(∑t∈ϳ,g t)+δ:=by rw[hO];linarith
end
section
open Finset
open scoped Classical
lemma bb{X Ĝ:ℝ}(hX:Â 16≤X)(os:1≤À Ĝ):let ż:ù ℕ:=(Á (1:ℕ) ⌊Ë (À X)⌋₊).filter (fun j:ℕ=>(if j=1 then Ĝ else Â ((j:ℝ)^(4*j+2)*À Ĝ^j))≤Â (Ë (À X)));(2:ℝ)^ż.card≤(2:ℝ)^(2^10000)*À X^(1/40000:ℝ):=by
 dsimp only;set ż:ù ℕ:=(Á (1:ℕ) ⌊Ë (À X)⌋₊).filter (fun j:ℕ=>(if j=1 then Ĝ else Â ((j:ℝ)^(4*j+2)*À Ĝ^j))≤Â (Ë (À X)));have or:16≤À X:=by rw[←á 16];exact Ì (Ñ 16) hX
 have fn:0<À X:=by linarith
 have pk:1≤À X^(1/40000:ℝ):=Real.one_le_rpow (by linarith) (by norm_num);by_cases kS:ż.card≤2^10000
 ·calc(2:ℝ)^ż.card≤(2:ℝ)^(2^10000):=aj (by norm_num) kS
  _≤(2:ℝ)^(2^10000)*À X^(1/40000:ℝ):=le_mul_of_one_le_right (by positivity) pk
 ·push_neg at kS;have bJ:ż.Nonempty:=a9.1 (by omega);set M:=ż.max' bJ;have qJ:M∈ż:=Finset.max'_mem ż bJ;have gP:ż.card≤M:=by have Ŭ:ż⊆Á 1 M:=fun j hj=>Ä.2 ⟨(Ä.1 (Å.1 hj).1).1,Finset.le_max' ż j hj⟩;have:=ī Ŭ;simpa[Ň]using this
  have gY:2^10000≤M:=by omega
  have qI:M≠1:=by
   have:2≤2^10000:=by
    calc 2=2^1:=(pow_one 2).symm
    _≤2^10000:=d8 (by norm_num) (by norm_num)
   omega
  have hQ:=(Å.1 qJ).2;rw[ū qI]at hQ;have eR:=ö.1 hQ;have h1:(1:ℝ)≤À Ĝ^M:=dj os;have tw:((2:ℝ)^10000)^(4*M)≤Ë (À X):=by have Aa:((2:ℝ)^10000)^(4*M)≤(M:ℝ)^(4*M):=ã (by positivity) (by exact_mod_cast gY) (4*M);have xt:(M:ℝ)^(4*M)≤(M:ℝ)^(4*M+2):=aj (by exact_mod_cast(by omega:1≤M)) (by omega);have z7:(M:ℝ)^(4*M+2)≤(M:ℝ)^(4*M+2)*À Ĝ^M:=le_mul_of_one_le_right (by positivity) h1;linarith
  have n3:((2:ℝ)^M)^40000≤Ë (À X):=by
   have am:((2:ℝ)^M)^40000=((2:ℝ)^10000)^(4*M):=by rw[←pow_mul,←pow_mul];congr 1;ring
   rw[am];exact tw
  have q1:(2:ℝ)^M≤À X^(1/40000:ℝ):=by
   have fg:Ë (À X)≤À X:=by rw[Real.sqrt_le_left fn.le];nlinarith
   have h1:=Ļ (by positivity) (n3.trans fg) (by norm_num:(0:ℝ)≤1/40000);rw[←ĺ,←ϭ (by positivity)]at h1;simpa using h1
  calc(2:ℝ)^ż.card≤(2:ℝ)^M:=aj (by norm_num) gP
  _≤À X^(1/40000:ℝ):=q1
  _≤(2:ℝ)^(2^10000)*À X^(1/40000:ℝ):=by have:(1:ℝ)≤(2:ℝ)^(2^10000):=dj (by norm_num);nlinarith
end
section
open Finset Set Complex
open scoped Classical
lemma bL(I J:ù ℕ)(rs:I⊆J)(df:∀m∈J,0< m)(w:ℕ→ℝ)(dH:∀m∈J,0≤w m)(f9:∀m∈I,1≤w m)(b:ℕ→ℂ)(č:ù ℝ)(K:ℝ)(hK:0≤K)(ns:∀æ∈č,∑å∈č,‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Ã*(æ-å))‖≤K):∑t∈č,‖∑m∈I,b m*(m:ℂ)^(-(1+Ã*t))‖^2≤K*∑m∈I,‖b m‖^2/(m:ℝ)^2:=by
 let D:ℝ→ℂ:=fun t=>∑m∈I,b m*(m:ℂ)^(-(1+Ã*t));let a:ℕ→ℂ:=fun m=>if m∈I then b m*(m:ℂ)⁻¹else 0;have h1:(∑t∈č,‖D t‖^2:ℝ)=(∑m∈J,a m*(∑t∈č,(î ℂ (D t))*(m:ℂ)^(-Ã*t))).re:=by
  have jU:(∑t∈č,‖D t‖^2:ℝ)=(∑t∈č,(î ℂ (D t))*D t).re:=by
   rw[Complex.re_sum];refine Ç rfl fun t _=>?_;have be:(î ℂ (D t))*D t=((‖D t‖^2:ℝ):ℂ):=by rw[ţ,Complex.mul_conj,bU]
   rw[be,Complex.ofReal_re]
  rw[jU];congr 1;calc∑t∈č,(î ℂ (D t))*D t=∑t∈č,∑m∈I,(î ℂ (D t))*(b m*(m:ℂ)^(-(1+Ã*t))):=by refine Ç rfl fun t _=>by simp only[D,Ð]
  _=∑m∈I,∑t∈č,(î ℂ (D t))*(b m*(m:ℂ)^(-(1+Ã*t))):=ÿ
  _=∑m∈I,(b m*(m:ℂ)⁻¹)*(∑t∈č,(î ℂ (D t))*(m:ℂ)^(-Ã*t)):=by
   refine Ç rfl fun m hm=>?_;rw[Ð];refine Ç rfl fun t _=>?_;have dy:(m:ℂ)≠0:=Ϥ.2 (df m (rs hm)).ne';have dT:(m:ℂ)^(-(1+Ã*t))=(m:ℂ)⁻¹*(m:ℂ)^(-Ã*t):=by rw[show-(1+Ã*(t:ℂ))=(-1:ℂ)+(-Ã*t)by ring,Complex.cpow_add _ _ dy,Complex.cpow_neg_one]
   rw[dT];ring
  _=∑m∈J,a m*(∑t∈č,(î ℂ (D t))*(m:ℂ)^(-Ã*t)):=by
   rw[←ύ rs];·refine Ç rfl fun m hm=>by simp[a,hm]
   ·intro m _ hm;simp[a,hm]
 set S_lhs:ℝ:=∑t∈č,‖D t‖^2;set L2:ℝ:=∑m∈I,‖b m‖^2/(m:ℝ)^2;set Q:ℝ:=∑m∈J,w m*‖∑t∈č,(î ℂ (D t))*(m:ℂ)^(-Ã*t)‖^2;have uk:S_lhs^2≤L2*Q:=by
  have tm:S_lhs≤∑m∈J,‖a m‖*‖∑t∈č,(î ℂ (D t))*(m:ℂ)^(-Ã*t)‖:=by
   calc S_lhs=(∑m∈J,a m*(∑t∈č,(î ℂ (D t))*(m:ℂ)^(-Ã*t))).re:=h1
   _≤‖∑m∈J,a m*(∑t∈č,(î ℂ (D t))*(m:ℂ)^(-Ã*t))‖:=(le_abs_self _).trans (Υ _)
   _≤∑m∈J,‖a m*(∑t∈č,(î ℂ (D t))*(m:ℂ)^(-Ã*t))‖:=ą _ _
   _=∑m∈J,‖a m‖*‖∑t∈č,(î ℂ (D t))*(m:ℂ)^(-Ã*t)‖:=by refine Ç rfl fun m _=>õ _ _
  have qt:S_lhs≤∑m∈J,(‖a m‖/Ë (if m∈I then w m else 1))*(Ë (w m)*‖∑t∈č,(î ℂ (D t))*(m:ℂ)^(-Ã*t)‖):=by
   refine tm.trans (Ê fun m hm=>?_);by_cases kl:m∈I;·have o4:0<w m:=ç one_pos (f9 m kl);have cH:Ë (w m)≠0:=(š.2 o4).ne';simp only[ů kl];rw[show‖a m‖/Ë (w m)*(Ë (w m)*‖∑t∈č,(î ℂ (D t))*(m:ℂ)^(-Ã*t)‖)=‖a m‖*‖∑t∈č,(î ℂ (D t))*(m:ℂ)^(-Ã*t)‖by field_simp[cH]]
   ·simp[a,kl]
  have tl:0≤S_lhs:=ô fun _ _=>Ć _;have cH:=ã tl qt 2;have jf:=aL J (fun m=>‖a m‖/Ë (if m∈I then w m else 1)) (fun m=>Ë (w m)*‖∑t∈č,(î ℂ (D t))*(m:ℂ)^(-Ã*t)‖);have qM:∑m∈J,(‖a m‖/Ë (if m∈I then w m else 1))^2≤L2:=by
   calc
   ∑m∈J,(‖a m‖/Ë (if m∈I then w m else 1))^2=∑m∈I,(‖b m*(m:ℂ)⁻¹‖/Ë (w m))^2:=by
    rw[←ύ rs];·refine Ç rfl fun m hm=>by simp[a,hm]
    ·intro m _ hm;simp[a,hm]
   _≤∑m∈I,‖b m‖^2/(m:ℝ)^2:=by
    refine Ê fun m hm=>?_;have o4:1≤w m:=f9 m hm;rw[div_pow,Real.sq_sqrt (by linarith only[o4]),õ,norm_inv,é,d4,inv_pow,Œ,Œ,ϯ];have:((m:ℝ)^2)⁻¹*(w m)⁻¹≤((m:ℝ)^2)⁻¹:=by have o3:(w m)⁻¹≤1:=inv_le_one_of_one_le₀ o4;nlinarith only[inv_nonneg.2 (Ć (m:ℝ)),o3]
    exact É this (Ć _)
  have mg:∑m∈J,(Ë (w m)*‖∑t∈č,(î ℂ (D t))*(m:ℂ)^(-Ã*t)‖)^2=Q:=by refine Ç rfl fun m hm=>?_;rw[d4,Real.sq_sqrt (dH m hm)]
  rw[mg]at jf;have tp:0≤Q:=ô fun m hm=>Ů (dH m hm) (Ć _);exact cH.trans (jf.trans (Ú qM tp))
 have mg:Q=(∑æ∈č,∑å∈č,(î ℂ (D æ))*(D å)*(∑m∈J,(w m:ℂ)*(m:ℂ)^(-Ã*(æ-å)))).re:=by
  have ci:∀m∈J,(w m:ℝ)*‖∑t∈č,(î ℂ (D t))*(m:ℂ)^(-Ã*t)‖^2=(∑æ∈č,∑å∈č,(î ℂ (D æ))*(D å)*((w m:ℂ)*(m:ℂ)^(-Ã*(æ-å)))).re:=by
   intro m hm;set Z:ℂ:=∑t∈č,(î ℂ (D t))*(m:ℂ)^(-Ã*t);have yU:((w m:ℝ)*‖Z‖^2:ℝ)=((w m:ℂ)*(Z*î ℂ Z)).re:=by rw[Complex.mul_conj,bU,←d',Complex.ofReal_re]
   rw[yU];congr 1;have l2:î ℂ Z=∑å∈č,(D å)*(m:ℂ)^(Ã*å):=by
    simp only[Z,map_sum,ϰ,dm,RingHom.id_apply];refine Ç rfl fun å _=>?_;congr 1;have dy:(0:ℝ)<(m:ℝ):=Nat.cast_pos.2 (df m hm);have qe:(m:ℂ)^(-Ã*(å:ℂ))=Æ (Ź (m:ℂ)*(-Ã*å)):=ā (Ϥ.2 (df m hm).ne') _;have qd:(m:ℂ)^(Ã*(å:ℂ))=Æ (Ź (m:ℂ)*(Ã*å)):=ā (Ϥ.2 (df m hm).ne') _;rw[qe,qd,←aH];congr 1;rw[ϰ,ϰ,map_neg,bB,ŉ];have lq:î ℂ (Ź (m:ℂ))=Ź (m:ℂ):=by rw[←Ĳ,←Τ dy.le,ŉ]
    rw[lq];ring
   rw[l2,ć,Ð];refine Ç rfl fun æ _=>?_;rw[Ð,Ð];refine Ç rfl fun å _=>?_;have dy:(m:ℂ)≠0:=Ϥ.2 (df m hm).ne';have dT:(m:ℂ)^(-Ã*(æ:ℂ))*(m:ℂ)^(Ã*(å:ℂ))=(m:ℂ)^(-Ã*((æ:ℂ)-(å:ℂ))):=by rw[←Complex.cpow_add _ _ dy];congr 1;ring
   calc(w m:ℂ)*(î ℂ (D æ)*(m:ℂ)^(-Ã*↑æ)*(D å*(m:ℂ)^(Ã*↑å)))=î ℂ (D æ)*D å*((w m:ℂ)*((m:ℂ)^(-Ã*↑æ)*(m:ℂ)^(Ã*↑å))):=by ring
   _=î ℂ (D æ)*D å*((w m:ℂ)*(m:ℂ)^(-Ã*(↑æ-↑å))):=by rw[dT]
  calc Q=∑m∈J,(∑æ∈č,∑å∈č,(î ℂ (D æ))*(D å)*((w m:ℂ)*(m:ℂ)^(-Ã*(æ-å)))).re:=Ç rfl ci
  _=(∑m∈J,∑æ∈č,∑å∈č,(î ℂ (D æ))*(D å)*((w m:ℂ)*(m:ℂ)^(-Ã*(æ-å)))).re:=(Complex.re_sum _ _).symm
  _=(∑æ∈č,∑å∈č,(î ℂ (D æ))*(D å)*(∑m∈J,(w m:ℂ)*(m:ℂ)^(-Ã*(æ-å)))).re:=by congr 1;rw[ÿ];refine Ç rfl fun æ _=>?_;rw[ÿ];refine Ç rfl fun å _=>by rw[←Ð]
 have rP:∀æ å:ℝ,‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Ã*(æ-å))‖=‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Ã*(å-æ))‖:=by
  intro æ å;rw[←ϊ];congr 1;simp only[map_sum,ϰ,ŉ];refine Ç rfl fun m hm=>?_;congr 1;have dy:(0:ℝ)<(m:ℝ):=Nat.cast_pos.2 (df m hm);have qe:(m:ℂ)^(-Ã*((æ:ℂ)-(å:ℂ)))=Æ (Ź (m:ℂ)*(-Ã*(æ-å))):=ā (Ϥ.2 (df m hm).ne') _;have qd:(m:ℂ)^(-Ã*((å:ℂ)-(æ:ℂ)))=Æ (Ź (m:ℂ)*(-Ã*(å-æ))):=ā (Ϥ.2 (df m hm).ne') _;rw[qe,qd,←aH];congr 1;rw[ϰ,ϰ,map_neg,bB,map_sub,ŉ,ŉ];have lq:î ℂ (Ź (m:ℂ))=Ź (m:ℂ):=by rw[←Ĳ,←Τ dy.le,ŉ]
  rw[lq];ring
 have tq:Q≤K*S_lhs:=by
  calc Q≤‖∑æ∈č,∑å∈č,(î ℂ (D æ))*(D å)*(∑m∈J,(w m:ℂ)*(m:ℂ)^(-Ã*(æ-å)))‖:=by rw[mg];exact(le_abs_self _).trans (Υ _)
  _≤∑æ∈č,∑å∈č,‖D æ‖*‖D å‖*‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Ã*(æ-å))‖:=by refine(ą _ _).trans (Ê fun æ _=>(ą _ _).trans (Ê fun å _=>?_));rw[õ,õ,ϊ]
  _≤∑æ∈č,∑å∈č,((1/2:ℝ)*(‖D æ‖^2+‖D å‖^2))*‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Ã*(æ-å))‖:=by refine Ê fun æ _=>Ê fun å _=>?_;exact Ú (by nlinarith only[Ć (‖D æ‖-‖D å‖)]) (ē _)
  _=(1/2:ℝ)*(∑æ∈č,‖D æ‖^2*∑å∈č,‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Ã*(æ-å))‖)+(1/2:ℝ)*(∑å∈č,‖D å‖^2*∑æ∈č,‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Ã*(æ-å))‖):=by
   have vm:∀æ∈č,∑å∈č,((1/2:ℝ)*(‖D æ‖^2+‖D å‖^2))*‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Ã*(æ-å))‖=(1/2:ℝ)*(‖D æ‖^2*∑å∈č,‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Ã*(æ-å))‖)+(1/2:ℝ)*(∑å∈č,‖D å‖^2*‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Ã*(æ-å))‖):=by intro æ _;rw[Ð,Ð,Ð,←ċ];refine Ç rfl fun å _=>by ring
   rw[Ç rfl vm,ċ,←Ð,←Ð];congr 2;rw[ÿ];refine Ç rfl fun å _=>by rw[←Ð]
  _≤(1/2:ℝ)*(∑æ∈č,‖D æ‖^2*K)+(1/2:ℝ)*(∑å∈č,‖D å‖^2*K):=by
   gcongr with æ c_ å ſ;·exact ns æ c_
   ·have h2:∑æ∈č,‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Ã*(æ-å))‖=∑æ∈č,‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Ã*(å-æ))‖:=Ç rfl fun æ _=>rP æ å;rw[h2];exact ns å ſ
  _=K*S_lhs:=by rw[←ć];simp only[S_lhs];ring
 by_cases hS0:S_lhs=0;·rw[hS0];exact Ů hK (ô fun _ _=>by positivity)
 ·have qs:0<S_lhs:=lt_of_le_of_ne (ô fun _ _=>Ć _) (Ne.symm hS0);have bn:S_lhs*S_lhs≤(K*L2)*S_lhs:=by
   calc S_lhs*S_lhs=S_lhs^2:=(sq S_lhs).symm
   _≤L2*Q:=uk
   _≤L2*(K*S_lhs):=É tq (ô fun _ _=>by positivity)
   _=(K*L2)*S_lhs:=by ring
  exact le_of_mul_le_mul_right bn qs
lemma bP(č:ù ℝ)(mL:∀æ∈č,∀å∈č,æ≠å→1≤|æ-å|)(æ:ℝ){H:ℝ}(hH:1≤H):((č.filter (fun å=>|æ-å|≤H)).card:ℝ)≤5*H:=by
 let S:=č.filter (fun å=>|æ-å|≤H);let N:ℕ:=⌊H⌋₊;have ve:∀å∈S,⌊å-(æ-(N:ℝ)-1)⌋₊∈Á 0 (2*N+2):=by intro å ſ;have qm:|æ-å|≤H:=(Å.1 ſ).2;have h1:=(Ο.1 qm).1;have h2:=(Ο.1 qm).2;have mh:(N:ℝ)≤H:=ü (by linarith);have oK:H<(N:ℝ)+1:=Ă H;rw[Ä];refine⟨Nat.zero_le _,?_⟩;exact Nat.floor_le_of_le (by push_cast;linarith)
 have fq:Set.InjOn (fun å:ℝ=>⌊å-(æ-(N:ℝ)-1)⌋₊) (S:Set ℝ):=by
  intro a ha b hb am;by_contra bJ;have eX:1≤|a-b|:=mL a (Å.1 ha).1 b (Å.1 hb).1 bJ;have gU:0≤a-(æ-(N:ℝ)-1):=by have h1:=(Ο.1 (Å.1 ha).2).2;have oK:H<(N:ℝ)+1:=Ă H;linarith
  have gR:0≤b-(æ-(N:ℝ)-1):=by have h1:=(Ο.1 (Å.1 hb).2).2;have oK:H<(N:ℝ)+1:=Ă H;linarith
  have mN:=ü gU;have nM:=Ă (a-(æ-(N:ℝ)-1));have qj:=ü gR;have um:=Ă (b-(æ-(N:ℝ)-1));dsimp only at am;rw[am]at mN nM;rcases le_or_gt a b with bM|bM;·rw[dl (by linarith)]at eX;linarith
  ·rw[ħ (by linarith)]at eX;linarith only[eX,nM,qj]
 have Ψ:S.card≤(Á 0 (2*N+2)).card:=a_ _ ve fq;rw[Ň]at Ψ;have mh:(N:ℝ)≤H:=ü (by linarith only[hH]);have h1:(S.card:ℝ)≤2*(N:ℝ)+3:=by
  have:S.card≤2*N+3:=by omega
  exact_mod_cast this
 linarith only[hH,mh,h1]
lemma aq(a b:ℕ)(ha:1≤a):∑k∈Á a b,(1:ℝ)/(k:ℝ)^2≤2/(a:ℝ):=by
 by_cases bM:b<a;·rw[ř (by omega),Ď];positivity
 push Not at bM;have a7:∀k:ℕ,2≤k→(1:ℝ)/(k:ℝ)^2≤1/((k:ℝ)-1)-1/(k:ℝ):=by
  intro k hk;have ij:(2:ℝ)≤(k:ℝ):=by exact_mod_cast hk
  rw[div_sub_div _ _ (by linarith only[ij]) (by linarith only[ij]),Ĕ (by positivity) (by nlinarith only[ij])];nlinarith only[ij]
 have fU:∀n:ℕ,a≤n→∑k∈Á (a+1) n,((1:ℝ)/((k:ℝ)-1)-1/(k:ℝ))=1/(a:ℝ)-1/(n:ℝ):=by
  intro n yP;induction n,yP using ş with
  |base=>rw[ř (by omega),Ď,aY]
  |succ j zR xH=>
   have hI:Á (a+1) (j+1)=insert (j+1) (Á (a+1) j):=by ext k;simp only[Ä,à];omega
   rw[hI,è (by simp),xH];push_cast;ring
 have iF:Á a b=insert a (Á (a+1) b):=by ext k;simp only[Ä,à];omega
 rw[iF,è (by simp)];have kF:∑k∈Á (a+1) b,(1:ℝ)/(k:ℝ)^2≤1/(a:ℝ)-1/(b:ℝ):=by rw[←fU b bM];refine Ê fun k hk=>a7 k (by have:=(Ä.1 hk).1;omega)
 have mN:(1:ℝ)≤(a:ℝ):=by exact_mod_cast ha
 have p8:(1:ℝ)/(a:ℝ)^2≤1/(a:ℝ):=by rw[Ĕ (by positivity) (by positivity)];nlinarith only[mN]
 have l5:(0:ℝ)<(b:ℝ):=by exact_mod_cast(by omega:0<b)
 have zu:(1:ℝ)/(a:ℝ)+1/(a:ℝ)=2/(a:ℝ):=by ring
 linarith only[Ζ one_pos l5,kF,p8,zu,l5]
lemma aw(č:ù ℝ)(mL:∀æ∈č,∀å∈č,æ≠å→1≤|æ-å|)(æ:ℝ){H:ℝ}(hH:2≤H):∑å∈č.filter (fun å=>H< |æ-å|),(1:ℝ)/(æ-å)^2≤8/H:=by
 let S_pos:=č.filter (fun å=>H<å-æ);let S_neg:=č.filter (fun å=>H<æ-å);have Ŭ:č.filter (fun å=>H< |æ-å|)⊆S_pos∪S_neg:=by
  intro å ſ;simp only[Å,ģ,S_pos,S_neg]at ſ⊢;rcases le_or_gt æ å with bK|eP;·left;refine⟨ſ.1,?_⟩;have:=ſ.2;rw[dl (by linarith)]at this;linarith
  ·right;refine⟨ſ.1,?_⟩;have:=ſ.2;rw[ħ (by linarith)]at this;linarith
 have lF:∀S:ù ℝ,S⊆č→(∀å∈S,H<å-æ)→∑å∈S,(1:ℝ)/(æ-å)^2≤4/H:=by
  intro S xe j_;let f:ℝ→ℕ:=fun å=>⌊å-æ⌋₊;have fq:Set.InjOn f (S:Set ℝ):=by
   intro a ha b hb am;by_contra bJ;have eX:1≤|a-b|:=mL a (xe ha) b (xe hb) bJ;have gU:0≤a-æ:=by linarith[j_ a ha]
   have gR:0≤b-æ:=by linarith[j_ b hb]
   have mN:=ü gU;have nM:=Ă (a-æ);have qj:=ü gR;have um:=Ă (b-æ);dsimp only[f]at am;rw[am]at mN nM;rcases le_or_gt a b with bM|bM;·rw[dl (by linarith)]at eX;linarith
   ·rw[ħ (by linarith)]at eX;linarith
  let M:ℕ:=(S.image f).sup id;have fd:S.image f⊆Á ⌊H⌋₊ M:=by intro k hk;rcases ď.1 hk with⟨å,ſ,rfl⟩;rw[Ä];refine⟨Ť (j_ å ſ).le,?_⟩;exact Finset.le_sup (f:=id) (Finset.mem_image_of_mem f ſ)
  have fs:2≤⌊H⌋₊:=(ă (by linarith)).2 (by norm_num;linarith);have il:H/2≤(⌊H⌋₊:ℝ):=by have:=Ă H;linarith only[hH,this]
  calc
  ∑å∈S,(1:ℝ)/(æ-å)^2≤∑å∈S,(1:ℝ)/((f å:ℝ))^2:=by
   refine Ê fun å ſ=>?_;have ft:(0:ℝ)<(f å:ℝ):=by have h1:2≤f å:=Ö fs (Ť (j_ å ſ).le);exact_mod_cast(by omega:0<f å)
   have lL:(f å:ℝ)≤å-æ:=ü (by linarith only[j_ å ſ,hH,j_,ſ]);rw[show(æ-å)^2=(å-æ)^2 by ring];exact Ü (di ft) (ã ft.le lL 2)
  _=∑k∈S.image f,(1:ℝ)/(k:ℝ)^2:=(ŭ (f:=fun k:ℕ=>(1:ℝ)/(k:ℝ)^2) (fun a ha b hb am=>fq ha hb am)).symm
  _≤∑k∈Á ⌊H⌋₊ M,(1:ℝ)/(k:ℝ)^2:=Î fd fun _ _ _=>by positivity
  _≤2/(⌊H⌋₊:ℝ):=aq ⌊H⌋₊ M (by omega)
  _≤4/H:=by rw[Ĕ (by linarith only[hH,il]) (by linarith)];linarith
 have h1:=lF S_pos (ľ _ _) (fun å ſ=>(Å.1 ſ).2);have h2:∑å∈S_neg,(1:ℝ)/(æ-å)^2≤4/H:=by
  let e7:=č.image (fun x=>2*æ-x);have mW:∀a∈e7,∀b∈e7,a≠b→1≤|a-b|:=by intro a ha b hb bJ;rcases ď.1 ha with⟨a',vS,rfl⟩;rcases ď.1 hb with⟨b',vP,rfl⟩;have u_:a'≠b':=fun h=>bJ (by rw[h]);have:=mL a' vS b' vP u_;rw[show(2*æ-a')-(2*æ-b')=-(a'-b')by ring,abs_neg];exact this
  let S':=S_neg.image (fun x=>2*æ-x);have fq:Set.InjOn (fun x:ℝ=>2*æ-x) (S_neg:Set ℝ):=fun a _ b _ h=>by linarith only[h]
  have am:∑å∈S_neg,(1:ℝ)/(æ-å)^2=∑u∈S',(1:ℝ)/(æ-u)^2:=by rw[ŭ (fun a ha b hb h=>fq ha hb h)];refine Ç rfl fun å _=>by congr 1;ring
  rw[am];have md:S'⊆e7:=Finset.image_subset_image (ľ _ _);have fw:∀u∈S',H<u-æ:=by intro u hu;rcases ď.1 hu with⟨å,ſ,rfl⟩;linarith[(Å.1 ſ).2]
  let f:ℝ→ℕ:=fun u=>⌊u-æ⌋₊;have pZ:Set.InjOn f (S':Set ℝ):=by
   intro a ha b hb am;by_contra bJ;have eX:1≤|a-b|:=mW a (md ha) b (md hb) bJ;have gU:0≤a-æ:=by linarith only[fw a ha,hH,fw,ha]
   have gR:0≤b-æ:=by linarith only[fw b hb,hH,fw,hb]
   have mN:=ü gU;have nM:=Ă (a-æ);have qj:=ü gR;have um:=Ă (b-æ);dsimp only[f]at am;rw[am]at mN nM;rcases le_or_gt a b with bM|bM;·rw[dl (by linarith only[bM])]at eX;linarith only[eX,mN,um]
   ·rw[ħ (by linarith)]at eX;linarith
  let M:ℕ:=(S'.image f).sup id;have fd:S'.image f⊆Á ⌊H⌋₊ M:=by intro k hk;rcases ď.1 hk with⟨u,hu,rfl⟩;exact Ä.2 ⟨Ť (fw u hu).le,Finset.le_sup (f:=id) (Finset.mem_image_of_mem f hu)⟩
  have fs:2≤⌊H⌋₊:=(ă (by linarith)).2 (by norm_num;linarith);have il:H/2≤(⌊H⌋₊:ℝ):=by have:=Ă H;linarith
  calc
  ∑u∈S',(1:ℝ)/(æ-u)^2≤∑u∈S',(1:ℝ)/((f u:ℝ))^2:=by
   refine Ê fun u hu=>?_;have ft:(0:ℝ)<(f u:ℝ):=by have h1:2≤f u:=Ö fs (Ť (fw u hu).le);exact_mod_cast(by omega:0<f u)
   have lL:(f u:ℝ)≤u-æ:=ü (by linarith[fw u hu]);rw[show(æ-u)^2=(u-æ)^2 by ring];exact Ü (di ft) (ã ft.le lL 2)
  _=∑k∈S'.image f,(1:ℝ)/(k:ℝ)^2:=(ŭ (f:=fun k:ℕ=>(1:ℝ)/(k:ℝ)^2) (fun a ha b hb h=>pZ ha hb h)).symm
  _≤∑k∈Á ⌊H⌋₊ M,(1:ℝ)/(k:ℝ)^2:=Î fd fun _ _ _=>by positivity
  _≤2/(⌊H⌋₊:ℝ):=aq ⌊H⌋₊ M (by omega)
  _≤4/H:=by rw[Ĕ (by linarith) (by linarith only[hH])];linarith only[il]
 calc∑å∈č.filter (fun å=>H< |æ-å|),(1:ℝ)/(æ-å)^2≤∑å∈S_pos∪S_neg,(1:ℝ)/(æ-å)^2:=Î Ŭ fun _ _ _=>by positivity
 _≤(∑å∈S_pos,(1:ℝ)/(æ-å)^2)+(∑å∈S_neg,(1:ℝ)/(æ-å)^2):=by
  have q3:=cS (s₁:=S_pos) (s₂:=S_neg) (f:=fun å=>(1:ℝ)/(æ-å)^2);have h_:0≤∑å∈S_pos∩S_neg,(1:ℝ)/(æ-å)^2:=ô fun _ _=>by positivity
  linarith only[q3,h_]
 _≤4/H+4/H:=Ķ h1 h2
 _=8/H:=by ring
end
section
open Finset
open scoped Classical
lemma ϸ{g z:ℂ}(hg:g=0∨g=1)(hz:‖z‖≤1):1-z.re≤2*(1-(g*z).re):=by
 have jU:z.re≤1:=(Ρ z).trans hz;have uO:-1≤z.re:=by have:=(Ρ (-z)).trans (show‖-z‖≤1 by rwa[norm_neg]);simp at this;linarith
 rcases hg with rfl|rfl;·simp;linarith
 ·simp;linarith
lemma cU{z:ℂ}(hz:‖z‖≤1)(a b:ℝ):2*(1-|Real.cos ((a-b)/2)|)≤(1-(z*Æ (-Ã*a)).re)+(1-(z*Æ (-Ã*b)).re):=by
 have bI:Æ (-Ã*a)+Æ (-Ã*b)=Æ (-Ã*((a+b)/2:ℝ))*(2*Real.cos ((a-b)/2):ℝ):=by
  have h1:Æ (-Ã*a)=Æ (-Ã*((a+b)/2:ℝ))*Æ (-Ã*((a-b)/2:ℝ)):=by rw[←Ę];congr 1;push_cast;ring
  have h2:Æ (-Ã*b)=Æ (-Ã*((a+b)/2:ℝ))*Æ (Ã*((a-b)/2:ℝ)):=by rw[←Ę];congr 1;push_cast;ring
  rw[h1,h2,←d5];congr 1;have hc:(2*Real.cos ((a-b)/2):ℂ)=Æ (Ã*((a-b)/2:ℝ))+Æ (-Ã*((a-b)/2:ℝ)):=by rw[Complex.ofReal_cos,Complex.two_cos];congr 1<;>congr 1<;>ring
  push_cast at hc⊢;rw[add_comm];exact hc.symm
 have eC:‖z*(Æ (-Ã*a)+Æ (-Ã*b))‖≤2*|Real.cos ((a-b)/2)|:=by
  rw[bI,õ,õ];have lN:‖Æ (-Ã*((a+b)/2:ℝ))‖=1:=by
   have:-Ã*((a+b)/2:ℝ)=↑(-((a+b)/2))*Ã:=by push_cast;ring
   rw[this,ì]
  rw[lN,Ŕ,Č,Ş,ζ,Ĭ (by norm_num:(0:ℝ)≤2)];calc‖z‖*(2*|Real.cos ((a-b)/2)|)≤1*(2*|Real.cos ((a-b)/2)|):=Ú hz (by positivity)
  _=2*|Real.cos ((a-b)/2)|:=Ŕ _
 have pl:(z*Æ (-Ã*a)).re+(z*Æ (-Ã*b)).re≤2*|Real.cos ((a-b)/2)|:=by rw[←Complex.add_re,←d5];exact(Ρ _).trans eC
 linarith
end
section
open Finset Real
open scoped Classical
lemma c7(k:ℕ):∫α in(0:ℝ)..1,(α:ℂ)^k=1/((k+1:ℕ):ℂ):=by
 have hR:∫α in(0:ℝ)..1,α^k=1/((k+1:ℕ):ℝ):=by rw[integral_pow];simp
 have hC:∫α in(0:ℝ)..1,((α^k:ℝ):ℂ)=((∫α in(0:ℝ)..1,α^k:ℝ):ℂ):=intervalIntegral.integral_ofReal;simpa[hR]using hC
lemma dQ(A B m n:ℕ)(l0:Nat.Coprime m n):((Á A B).filter (fun p=>p.Prime∧p∣m*n)).card=((Á A B).filter (fun p=>p.Prime∧p∣m)).card+((Á A B).filter (fun p=>p.Prime∧p∣n)).card:=by
 have aa:ρ ((Á A B).filter (fun p=>p.Prime∧p∣m)) ((Á A B).filter (fun p=>p.Prime∧p∣n)):=by refine Φ.2 fun p _⟨hp,rf⟩⟨_,r6⟩=>?_;have hd:p∣Nat.gcd m n:=Nat.dvd_gcd rf r6;rw[l0.gcd_eq_one]at hd;exact hp.not_dvd_one hd
 rw[←Finset.card_union_of_disjoint aa];congr 1;ext p;simp only[Å,ģ];constructor
 ·rintro⟨hI,hp,uW⟩;rcases hp.dvd_mul.1 uW with hm|hn;·left;exact⟨hI,hp,hm⟩
  ·right;exact⟨hI,hp,hn⟩
 ·rintro(⟨hI,hp,hm⟩|⟨hI,hp,hn⟩);·exact⟨hI,hp,dvd_mul_of_dvd_left hm n⟩
  ·exact⟨hI,hp,bR hn m⟩
lemma eO(h:ℕ→ℂ){A B:ℕ}(hA:2≤A)(oN:A≤B):let S:=fun N:ℕ=>∑n∈Á 1 N,h n;∑m∈Á A B,h m/(m:ℂ)=S B/(B:ℂ)-S (A-1)/(A:ℂ)+∑m∈Á A (B-1),S m*(1/(m:ℂ)-1/((m+1:ℕ):ℂ)):=by
 intro S;induction B,oN using ş with
 |base=>
  have cq:Á 1 A=insert A (Á 1 (A-1)):=by ext k;simp only[Ä,à];omega
  have yZ:S A=h A+S (A-1):=by simp only[S,cq];rw[è (by simp only[Ä];omega)]
  have cJ:Á A (A-1)=∅:=ř (by omega);simp only[Finset.Icc_self,ϕ,cJ,Ď,add_zero,yZ];ring
 |succ k hk ih=>
  have tE:Á A (k+1)=insert (k+1) (Á A k):=by ext x;simp only[Ä,à];omega
  have tD:Á A k=insert k (Á A (k-1)):=by ext x;simp only[Ä,à];omega
  have tC:Á 1 (k+1)=insert (k+1) (Á 1 k):=by ext x;simp only[Ä,à];omega
  have yY:S (k+1)=h (k+1)+S k:=by simp only[S,tC];rw[è (by simp only[Ä];omega)]
  have yt:h (k+1)=S (k+1)-S k:=by linear_combination-yY
  rw[tE,è (by simp only[Ä];omega),ih,show k+1-1=k by omega,tD,è (by simp only[Ä];omega),yt];ring
lemma dz{M Δ:ℝ}(hM:0≤M)(xJ:0≤Δ):Â (-max 0 (M-Δ))*(max 0 (M-Δ)+1)≤Â Δ*(Â (-M)*(M+1)):=by
 by_cases h:M≤Δ
 ·rw[max_eq_left (by linarith),neg_zero,Real.exp_zero,zero_add,ġ];have h1:1≤Â Δ*Â (-M):=by rw[←ļ];exact υ (by linarith)
  nlinarith
 ·push_neg at h;rw[max_eq_right (by linarith)];have h1:Â (-(M-Δ))=Â Δ*Â (-M):=by rw[←ļ];congr 1;ring
  rw[h1];have db:0≤Â Δ*Â (-M):=by positivity
  nlinarith only[xJ,db]
end
section
open Finset Real
open scoped ArithmeticFunction.vonMangoldt Classical
lemma cB(θ:ℝ):(1-Real.cos (2*θ))/4≤1-|Real.cos θ|:=by
 have h1:|Real.cos θ|≤1:=Η θ;have h2:0≤|Real.cos θ|:=Ϭ _;have h3:(1-|Real.cos θ|)*(1+|Real.cos θ|)=1-Real.cos θ^2:=by rw[←sq_abs (Real.cos θ)];ring
 have h4:1-Real.cos θ^2=(1-Real.cos (2*θ))/2:=by have:=Real.cos_two_mul θ;linarith
 nlinarith
lemma Ŝ(α:ℝ){t:ℝ}(ht:2≤t):bx (fun x:ℝ=>Real.cos (α*À x)/(x*À x)) ((-α*as (α*À t)*À t-Real.cos (α*À t)*(À t+1))/(t^2*À t^2)) t:=by
 have kH:t≠0:=by linarith
 have gM:0<À t:=ě (by linarith);have lW:t*À t≠0:=cZ kH gM.ne';have gd:bx (fun x:ℝ=>Real.cos (α*À x)) (-as (α*À t)*(α*t⁻¹)) t:=by have h1:bx (fun x:ℝ=>α*À x) (α*t⁻¹) t:=(bv kH).const_mul α;exact(Real.hasDerivAt_cos (α*À t)).comp t h1
 have vN:bx (fun x:ℝ=>x*À x) (À t+1) t:=by have h1:=(hasDerivAt_id t).mul (bv kH);refine h1.congr_deriv ?_;simp[mul_inv_cancel₀ kH,add_comm]
 refine(gd.div vN lW).congr_deriv ?_;field_simp[kH,gM.ne']
lemma ϔ(α:ℝ){x y:ℝ}(hx:3≤x)(xP:x≤y):|Real.cos (α*À x)/(x*À x)-Real.cos (α*À y)/(y*À y)|≤(|α|+2)*(y-x)/(x^2*À x):=by
 rcases eq_or_lt_of_le xP with rfl|eP;·simp
 let g:ℝ→ℝ:=fun t=>Real.cos (α*À t)/(t*À t);let g':ℝ→ℝ:=fun t=>(-α*as (α*À t)*À t-Real.cos (α*À t)*(À t+1))/(t^2*À t^2);have l1:Θ g (ś x y):=fun t ht=>(Ŝ α (by linarith[ht.1])).continuousAt.continuousWithinAt;have Ϡ:∀t∈Set.Ioo x y,bx g (g' t) t:=fun t ht=>Ŝ α (by linarith[ht.1]);obtain⟨c,hc,pf⟩:=exists_hasDerivAt_eq_slope g g' eP l1 Ϡ;have w':3≤c:=by linarith[hc.1]
 have rk:1≤À c:=by
  have qc:Â 1≤3:=by linarith[ĳ]
  rw[←á 1];exact Ì (Ñ 1) (by linarith)
 have jX:0<À x:=ě (by linarith);have ie:À x≤À c:=Ì (by linarith) hc.1.le;have p6:|g' c|≤(|α|+2)/(x^2*À x):=by
  simp only[g',cu,ħ (by positivity:0<c^2*À c^2)];have gd:|-α*as (α*À c)*À c-Real.cos (α*À c)*(À c+1)|≤(|α|+2)*À c:=by
   have h1:|-α*as (α*À c)*À c|≤|α| *À c:=by rw[ζ,ζ,abs_neg,ħ (by linarith:0<À c)];exact Ú (mul_le_of_le_one_right (Ϭ α) (bw _)) (by linarith)
   have h2:|Real.cos (α*À c)*(À c+1)|≤2*À c:=by rw[ζ,ħ (by linarith:0<À c+1)];have:=Η (α*À c);nlinarith
   have bm:=abs_sub (-α*as (α*À c)*À c) (Real.cos (α*À c)*(À c+1));linarith
  calc _≤((|α|+2)*À c)/(c^2*À c^2):=Ù gd (by positivity)
  _=(|α|+2)/(c^2*À c):=by field_simp[(by linarith:c≠0),(by linarith:À c≠0)]
  _≤(|α|+2)/(x^2*À x):=ñ (by positivity) (by positivity) (Ľ (ã (by linarith) hc.1.le 2) ie jX.le (by positivity))
 have dd:g y-g x=g' c*(y-x):=by rw[pf];field_simp[(by linarith:y-x≠0)]
 rw[ϱ,dd,ζ,ħ (by linarith:0<y-x)];calc|g' c| *(y-x)≤((|α|+2)/(x^2*À x))*(y-x):=Ú p6 (by linarith)
 _=(|α|+2)*(y-x)/(x^2*À x):=by ring
lemma bd{α a b:ℝ}(n8:α≠0)(ha:3≤a)(bM:a≤b):|∫t in a..b,Real.cos (α*À t)/(t*À t)|≤3/(|α| *À a):=by
 have yT:0<a:=by linarith
 have i4:0<À a:=ě (by linarith);have ol:0<À b:=ě (by linarith);have bW:À a≤À b:=Ì yT bM;let u:ℝ→ℝ:=fun t=>1/À t;let u':ℝ→ℝ:=fun t=>-(1/(t*À t^2));let v:ℝ→ℝ:=fun t=>as (α*À t)/α;let v':ℝ→ℝ:=fun t=>Real.cos (α*À t)/t;have rL:∀t∈Set.uIcc a b,bx u (u' t) t:=fun t ht=>by
  rw[d7 bM]at ht;have kH:t≠0:=by linarith[ht.1]
  have eP:À t≠0:=(ě (by linarith[ht.1])).ne';have h1:=(bv kH).inv eP;refine(h1.congr_of_eventuallyEq (ò fun x=>by simp[u,one_div])).congr_deriv ?_;simp only[u'];field_simp[kH,eP]
 have rI:∀t∈Set.uIcc a b,bx v (v' t) t:=fun t ht=>by
  rw[d7 bM]at ht;have kH:t≠0:=by linarith[ht.1]
  have h1:=((Real.hasDerivAt_sin (α*À t)).comp t ((bv kH).const_mul α)).div_const α;refine h1.congr_deriv ?_;simp only[v'];field_simp[n8,kH]
 have kD:Θ u' (Set.uIcc a b):=by
  rw[d7 bM];refine ContinuousOn.neg (continuousOn_const.div (continuousOn_id.mul ((Real.continuousOn_log.mono ?_).pow 2)) ?_);·intro t ht;exact(by linarith[ht.1]:t≠0)
  ·intro t ht;exact cZ (by linarith[ht.1]) (pow_ne_zero 2 (ě (by linarith[ht.1])).ne')
 have rK:Θ v' (Set.uIcc a b):=by rw[d7 bM];refine(Real.continuous_cos.comp_continuousOn (continuousOn_const.mul (Real.continuousOn_log.mono ?_))).div continuousOn_id (fun t ht=>by linarith[ht.1]);intro t ht;exact(by linarith[ht.1]:t≠0)
 have vu:=intervalIntegral.integral_mul_deriv_eq_deriv_mul rL rI (kD.intervalIntegrable) (rK.intervalIntegrable);have qg:∫t in a..b,Real.cos (α*À t)/(t*À t)=∫t in a..b,u t*v' t:=by refine intervalIntegral.integral_congr fun t _=>by simp only[u,v'];ring
 rw[qg,vu];have s9:|u b*v b|≤1/(|α| *À a):=by
  simp only[u,v,ζ,cu,abs_one,ħ ol];calc 1/À b*(|as (α*À b)|/|α|)≤1/À a*(1/|α|):=Ľ (Ü i4 bW) (Ù (bw _) (Ϭ α)) (by positivity) (by positivity)
  _=1/(|α| *À a):=by ring
 have ji:|u a*v a|≤1/(|α| *À a):=by
  simp only[u,v,ζ,cu,abs_one,ħ i4];calc 1/À a*(|as (α*À a)|/|α|)≤1/À a*(1/|α|):=É (Ù (bw _) (Ϭ α)) (by positivity)
  _=1/(|α| *À a):=by ring
 have rF:Θ (fun t:ℝ=>1/(t*À t^2)) (Set.uIcc a b):=kD.neg.congr (fun t _=>by simp only[u',Pi.neg_apply,neg_neg]);have nK:|∫t in a..b,u' t*v t|≤1/(|α| *À a):=by
  have cj:=intervalIntegral.norm_integral_le_integral_norm (f:=fun t=>u' t*v t) (μ:=Þ) bM;rw[Ş]at cj;have i_:∫t in a..b,‖u' t*v t‖≤∫t in a..b,(1/|α|)*(1/(t*À t^2)):=by
   refine intervalIntegral.integral_mono_on bM ?_ ?_ fun t ht=>?_;·exact(kD.mul (fun t ht=>(rI t ht).continuousAt.continuousWithinAt)).norm.intervalIntegrable
   ·exact(continuousOn_const.mul rF).intervalIntegrable
   ·have zI:3≤t:=by linarith[ht.1]
    have db:0<t*À t^2:=mul_pos (by linarith) (d3 (ě (by linarith)) 2);show‖-(1/(t*À t^2))*(as (α*À t)/α)‖≤1/|α| *(1/(t*À t^2));rw[Ş,ζ,abs_neg,cu,cu,abs_one,ħ db];calc 1/(t*À t^2)*(|as (α*À t)|/|α|)≤1/(t*À t^2)*(1/|α|):=É (Ù (bw _) (Ϭ α)) (by positivity)
    _=1/|α| *(1/(t*À t^2)):=by ring
  have vC:∫t in a..b,(1/(t*À t^2))=1/À a-1/À b:=by have hd:∀t∈Set.uIcc a b,bx (fun x:ℝ=>-(1/À x)) (1/(t*À t^2)) t:=fun t ht=>HasDerivAt.congr_deriv (f:=fun x:ℝ=>-(1/À x)) (rL t ht).neg (by simp only[u',neg_neg]);have hc:cQ (fun t:ℝ=>1/(t*À t^2)) Þ a b:=rF.intervalIntegrable;rw[intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc];ring
  rw[intervalIntegral.integral_const_mul,vC]at i_;have z_:0≤1/À b:=by positivity
  calc|∫t in a..b,u' t*v t|≤(1/|α|)*(1/À a-1/À b):=cj.trans i_
  _≤(1/|α|)*(1/À a):=É (by linarith) (by positivity)
  _=1/(|α| *À a):=by ring
 calc|u b*v b-u a*v a-∫t in a..b,u' t*v t|≤|u b*v b-u a*v a|+|∫t in a..b,u' t*v t|:=abs_sub _ _
 _≤(|u b*v b|+|u a*v a|)+|∫t in a..b,u' t*v t|:=Ķ (abs_sub _ _) cc
 _≤(1/(|α| *À a)+1/(|α| *À a))+1/(|α| *À a):=Ķ (Ķ s9 ji) nK
 _=3/(|α| *À a):=by ring
end
section
open Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.vonMangoldt Classical
lemma c4(ς:ℕ→ℝ)(kU:∀k:ℕ,ς k=(k:ℝ)*log (k:ℝ)-(k:ℝ))(k:ℕ)(hk:1≤k):ς k-ς (k-1)≤log (k:ℝ):=by
 rcases eq_or_lt_of_le hk with rfl|ij;·simp[kU]
 ·have gg:(1:ℝ)≤(k-1:ℕ):=by exact_mod_cast(show 1≤k-1 by omega)
  have eF:(0:ℝ)<(k:ℝ):=by positivity
  have eo:(0:ℝ)<((k-1:ℕ):ℝ):=by positivity
  have bZ:((k-1:ℕ):ℝ)=(k:ℝ)-1:=by rw[ņ (by omega:1≤k),dp]
  have ek:log ((k:ℝ)/((k-1:ℕ):ℝ))≤(k:ℝ)/((k-1:ℕ):ℝ)-1:=Õ (Ζ eF eo);have be:((k-1:ℕ):ℝ)*log ((k:ℝ)/((k-1:ℕ):ℝ))≤1:=by
   have h1:=É ek eo.le;have h2:((k-1:ℕ):ℝ)*((k:ℝ)/((k-1:ℕ):ℝ)-1)=1:=by field_simp[eo.ne'];linarith[bZ]
   linarith
  rw[ý eF.ne' eo.ne']at be;simp only[kU];rw[bZ]at be⊢;linarith
lemma c3(ς:ℕ→ℝ)(kU:∀k:ℕ,ς k=(k:ℝ)*log (k:ℝ)-(k:ℝ))(k:ℕ)(hk:1≤k):log (k:ℝ)≤ς (k+1)-ς k:=by
 have eF:(0:ℝ)<(k:ℝ):=by positivity
 have en:(0:ℝ)<((k+1:ℕ):ℝ):=by positivity
 have ek:log ((k:ℝ)/((k+1:ℕ):ℝ))≤(k:ℝ)/((k+1:ℕ):ℝ)-1:=Õ (Ζ eF en);have be:((k+1:ℕ):ℝ)*log ((k:ℝ)/((k+1:ℕ):ℝ))≤-1:=by
  have h1:=É ek en.le;have h2:((k+1:ℕ):ℝ)*((k:ℝ)/((k+1:ℕ):ℝ)-1)=-1:=by field_simp[en.ne'];push_cast;ring
  linarith
 rw[ý eF.ne' en.ne']at be;simp only[kU];push_cast at be⊢;linarith
lemma dP(N:ℕ)(hN:1≤N):(N:ℝ)*log (N:ℝ)-(N:ℝ)≤∑n∈Á 1 N,log (n:ℝ)∧∑n∈Á 1 N,log (n:ℝ)≤(N:ℝ)*log (N:ℝ)-(N:ℝ)+log (N:ℝ)+2:=by
 obtain⟨ς,kU⟩:∃s:ℕ→ℝ,∀k:ℕ,s k=(k:ℝ)*log (k:ℝ)-(k:ℝ):=⟨_,fun _=>rfl⟩;have jW:∑n∈Á 1 N,(ς n-ς (n-1))≤∑n∈Á 1 N,log (n:ℝ):=Ê fun k hk=>c4 ς kU k (Ä.mp hk).1;have ja:∑n∈Á 1 N,log (n:ℝ)≤∑n∈Á 1 N,(ς (n+1)-ς n):=Ê fun k hk=>c3 ς kU k (Ä.mp hk).1;have jK:∀M:ℕ,∑n∈Á 1 M,(ς n-ς (n-1))=ς M-ς 0:=by
  intro M;induction M with
  |zero=>simp
  |succ m ih=>
   have cq:Á 1 (m+1)=insert (m+1) (Á 1 m):=by ext k;simp only[Ä,à];omega
   rw[cq,è (by simp only[Ä];omega),ih];simp only[Ī];ring
 have jJ:∀M:ℕ,∑n∈Á 1 M,(ς (n+1)-ς n)=ς (M+1)-ς 1:=by
  intro M;induction M with
  |zero=>simp
  |succ m ih=>
   have cq:Á 1 (m+1)=insert (m+1) (Á 1 m):=by ext k;simp only[Ä,à];omega
   rw[cq,è (by simp only[Ä];omega),ih];ring
 have rN:=jK N;have kE:=jJ N;have zf:ς 0=0:=by simp[kU]
 have ze:ς 1=-1:=by simp[kU]
 constructor;·rw[rN,zf,sub_zero]at jW;rw[←kU];exact jW
 ·rw[kE,ze]at ja;have bp:(0:ℝ)<(N:ℝ):=by positivity
  have eE:log ((N:ℝ)+1)-log (N:ℝ)≤1/(N:ℝ):=by
   rw[←ý (by positivity) bp.ne'];have:=Õ (Ζ (by positivity:(0:ℝ)<(N:ℝ)+1) bp);have eZ:((N:ℝ)+1)/(N:ℝ)-1=1/(N:ℝ):=by field_simp[bp.ne'];ring
   linarith
  have v_:(N:ℝ)*(log ((N:ℝ)+1)-log (N:ℝ))≤1:=by have:=É eE bp.le;rwa[cO bp.ne']at this
  have z':(1:ℝ)/(N:ℝ)≤1:=by rw[Ņ bp];exact_mod_cast hN
  simp only[kU]at ja;push_cast at ja;nlinarith
lemma ώ(N:ℕ):∑n∈Á 1 N,log (n:ℝ)=∑d∈Á 1 N,Λ d*((N/d:ℕ):ℝ):=by
 have h1:∑n∈Á 1 N,log (n:ℝ)=∑n∈Á 1 N,∑d∈Á 1 N,if d∣n then Λ d else 0:=by
  refine Ç rfl fun n hn=>?_;have ϩ:0<n:=(Ä.mp hn).1;have si:n≤N:=(Ä.mp hn).2;rw[←ArithmeticFunction.vonMangoldt_sum,←ĝ];refine Ç ?_ fun _ _=>rfl;ext d;simp only[Nat.mem_divisors,Å,Ä];constructor;·rintro⟨sY,-⟩;exact⟨⟨Nat.pos_of_dvd_of_pos sY ϩ,Ö (cP ϩ sY) si⟩,sY⟩
  ·rintro⟨-,sY⟩;exact⟨sY,ϩ.ne'⟩
 rw[h1,ÿ];refine Ç rfl fun d hd=>?_;rw[←ĝ,ø,Đ,ţ];congr 1;norm_cast;have b8:0<d:=(Ä.mp hd).1;have Ψ:((Á 1 N).filter (fun n=>d∣n)).card=N/d:=by
  have iu:((Á 1 N).filter (fun n=>d∣n))=(Á 1 (N/d)).image (fun k=>d*k):=by
   ext n;simp only[Å,Ä,ď];constructor
   ·rintro⟨⟨oi,ya⟩,k,rfl⟩;refine⟨k,⟨?_,?_⟩,rfl⟩;·by_contra ou;push Not at ou;interval_cases k;simp at oi
    ·exact(Ĺ b8).mpr (by rw[ţ];exact ya)
   ·rintro⟨k,⟨gg,lA⟩,rfl⟩;exact⟨⟨Nat.mul_pos b8 gg,by rw[ţ];exact(Ĺ b8).mp lA⟩,bC d k⟩
  rw[iu,card_image_of_injective _ (mul_right_injective₀ b8.ne'),Ň];exact Ī (N/d) 1
 exact Ψ
lemma aM(N:ℕ)(hN:1≤N):|∑d∈Á 1 N,Λ d/(d:ℝ)-log (N:ℝ)|≤12:=by
 have bp:(0:ℝ)<(N:ℝ):=by positivity
 have bI:=ώ N;have jh:=dP N hN;have uV:∑d∈Á 1 N,Λ d≤(log 4+4)*(N:ℝ):=by
  have nY:∑d∈Á 1 N,Λ d=Chebyshev.psi (N:ℝ):=by rw[Chebyshev.psi,aF];refine Ç ?_ fun _ _=>rfl;ext d;simp only[Ä,Ĉ];omega
  rw[nY];exact Chebyshev.psi_le_const_mul_self bp.le
 have bX:log 4≤2:=by
  have h4:(4:ℝ)=(2:ℝ)^2:=by norm_num
  rw[h4,η];push_cast;have h2:log 2≤1:=by have:=Õ (by norm_num:(0:ℝ)<2);linarith
  linarith
 have o5:∑d∈Á 1 N,Λ d*((N/d:ℕ):ℝ)≤(N:ℝ)*∑d∈Á 1 N,Λ d/(d:ℝ):=by
  rw[Ð];refine Ê fun d hd=>?_;have b8:(0:ℝ)<(d:ℝ):=by have:=(Ä.mp hd).1;positivity
  have nD:((N/d:ℕ):ℝ)≤(N:ℝ)/(d:ℝ):=by rw[Ĥ b8];exact_mod_cast Nat.div_mul_le_self N d
  have uz:0≤Λ d:=Ą;calc Λ d*((N/d:ℕ):ℝ)≤Λ d*((N:ℝ)/(d:ℝ)):=É nD uz
  _=(N:ℝ)*(Λ d/(d:ℝ)):=by ring
 have pN:(N:ℝ)*∑d∈Á 1 N,Λ d/(d:ℝ)-∑d∈Á 1 N,Λ d≤∑d∈Á 1 N,Λ d*((N/d:ℕ):ℝ):=by
  rw[Ð,←ú];refine Ê fun d hd=>?_;have b8:(0:ℝ)<(d:ℝ):=by have:=(Ä.mp hd).1;positivity
  have nE:(N:ℝ)/(d:ℝ)-1≤((N/d:ℕ):ℝ):=by
   have h1:N<(N/d+1)*d:=by have:=ό N d;have eY:N%d<d:=dn N (Ä.mp hd).1;nlinarith
   have h2:(N:ℝ)<(((N/d:ℕ):ℝ)+1)*(d:ℝ):=by exact_mod_cast h1
   have h3:(N:ℝ)/(d:ℝ)<((N/d:ℕ):ℝ)+1:=(div_lt_iff₀ b8).mpr h2;linarith
  have uz:0≤Λ d:=Ą;calc(N:ℝ)*(Λ d/(d:ℝ))-Λ d=Λ d*((N:ℝ)/(d:ℝ)-1):=by ring
  _≤Λ d*((N/d:ℕ):ℝ):=É nE uz
 have lr:log (N:ℝ)≤(N:ℝ):=by have:=Õ bp;linarith
 have h1:(N:ℝ)*log (N:ℝ)-(N:ℝ)≤(N:ℝ)*∑d∈Á 1 N,Λ d/(d:ℝ):=by linarith[jh.1,bI,o5]
 have h2:(N:ℝ)*∑d∈Á 1 N,Λ d/(d:ℝ)≤(N:ℝ)*log (N:ℝ)+10*(N:ℝ):=by
  have zv:(2:ℝ)≤2*(N:ℝ):=by
   have:(1:ℝ)≤(N:ℝ):=by exact_mod_cast hN
   linarith
  nlinarith[jh.2,bI,pN,uV,bX,lr,zv]
 rw[Ο];constructor
 ·have:(N:ℝ)*(-12)≤(N:ℝ)*(∑d∈Á 1 N,Λ d/(d:ℝ)-log (N:ℝ)):=by nlinarith
  exact le_of_mul_le_mul_left this bp
 ·have:(N:ℝ)*(∑d∈Á 1 N,Λ d/(d:ℝ)-log (N:ℝ))≤(N:ℝ)*12:=by nlinarith
  exact le_of_mul_le_mul_left this bp
lemma Ϛ(N:ℕ):∑d∈(Á 1 N).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤40:=by
 have qf:(Á 1 N).filter (fun d=>¬d.Prime)⊆(Ý (N+1)).biUnion fun k=>(Χ (2^k) (2^(k+1))).filter (fun d=>¬d.Prime):=by intro d hd;simp only[Å,Ä]at hd;simp only[eg,ė,Å,ao];refine⟨Nat.log 2 d,?_,⟨Nat.pow_log_le_self 2 (by omega),Nat.lt_pow_succ_log_self (by norm_num) d⟩,hd.2⟩;have eP:Nat.log 2 d<d:=Nat.log_lt_self 2 (by omega);omega
 have aa:Set.PairwiseDisjoint (Ý (N+1):Set ℕ) fun k=>(Χ (2^k) (2^(k+1))).filter (fun d=>¬d.Prime):=by
  intro a _ b _ bM;change ρ _ _;rw[Ŀ];intro d yE yD;simp only[Å,ao]at yE yD;rcases aZ bM with eP|eP;·have:2^(a+1)≤2^b:=d8 (by norm_num) eP;omega
  ·have:2^(b+1)≤2^a:=d8 (by norm_num) eP;omega
 have h1:∑d∈(Á 1 N).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤∑k∈Ý (N+1),∑d∈(Χ (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d/(d:ℝ):=by rw[←sum_biUnion aa];exact Î qf fun d _ _=>Ξ Ą (ë d)
 have a7:∀k:ℕ,∑d∈(Χ (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤2*Ë 2*((k+1:ℝ)*(Ë 2)⁻¹^k):=by
  intro k;have fi:(0:ℝ)<((2^k:ℕ):ℝ):=by positivity
  have nr:∑d∈(Χ (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤(∑d∈(Χ (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d)/((2^k:ℕ):ℝ):=by rw[sum_div];refine Ê fun d hd=>?_;have s2:2^k≤d:=(ao.mp (Å.mp hd).1).1;exact ñ Ą fi (by exact_mod_cast s2)
  have kN:∑d∈(Χ (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d≤Chebyshev.psi ((2^(k+1):ℕ):ℝ)-Chebyshev.theta ((2^(k+1):ℕ):ℝ):=by rw[Chebyshev.psi_sub_theta_eq_sum_not_prime,aF];refine Î ?_ fun _ _ _=>Ą;intro d hd;simp only[Å,ao,Ĉ]at hd⊢;have z8:0<2^k:=Nat.two_pow_pos k;exact⟨⟨by omega,le_of_lt hd.1.2⟩,hd.2⟩
  have Ϡ:=Chebyshev.psi_sub_theta_le (x:=((2^(k+1):ℕ):ℝ)) (by have:1≤2^(k+1):=Nat.one_le_pow _ _ (by norm_num);exact_mod_cast this);have bY:log 2≤1:=by have:=Õ (by norm_num:(0:ℝ)<2);linarith
  have fK:∀j:ℕ,Ë ((2:ℝ)^j)=(Ë 2)^j:=by intro j;induction j with|zero=>simp|succ m ih=>rw[dC,sqrt_mul (by positivity),ih,dC]
  have jQ:Ë ((2^(k+1):ℕ):ℝ)=Ë 2*(Ë 2)^k:=by rw[Nat.cast_pow,d9,pow_succ',sqrt_mul (by norm_num),fK]
  have r3:((2^k:ℕ):ℝ)=(Ë 2)^k*(Ë 2)^k:=by rw[←d4,Ų (by norm_num)];norm_cast
  have st:log ((2^(k+1):ℕ):ℝ)≤(k+1:ℝ):=by rw[Nat.cast_pow,d9,η];push_cast;nlinarith
  have gd:2*Ë ((2^(k+1):ℕ):ℝ)*log ((2^(k+1):ℕ):ℝ)≤2*Ë 2*(Ë 2)^k*(k+1:ℝ):=by
   rw[jQ];have oe:0≤2*(Ë 2*(Ë 2)^k):=by positivity
   nlinarith
  calc∑d∈(Χ (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤(2*Ë ((2^(k+1):ℕ):ℝ)*log ((2^(k+1):ℕ):ℝ))/((2^k:ℕ):ℝ):=by exact Ö nr (Ù (Ö kN Ϡ) fi.le)
  _≤(2*Ë 2*(Ë 2)^k*(k+1:ℝ))/((2^k:ℕ):ℝ):=Ù gd fi.le
  _=2*Ë 2*((k+1:ℝ)*(Ë 2)⁻¹^k):=by
   rw[r3,inv_pow];have rX:(Ë 2)^k≠0:=by positivity
   field_simp[rX]
 set r:ℝ:=(Ë 2)⁻¹;have uK:(7:ℝ)/5<Ë 2:=(lt_sqrt (by norm_num)).mpr (by norm_num);have uJ:Ë 2<(3:ℝ)/2:=(sqrt_lt' (by norm_num)).mpr (by norm_num);have pm:0<r:=by positivity
 have kY:r<5/7:=by rw[show r=(Ë 2)⁻¹from rfl,inv_lt_comm₀ (by positivity) (by norm_num)];linarith
 have uu:(2:ℝ)/7<1-r:=by linarith
 have fD:0<1-r:=by linarith
 have p1:∀M:ℕ,(1-r)*∑k∈Ý M,((k+1:ℝ)*r^k)=(∑k∈Ý M,r^k)-(M:ℝ)*r^M:=by intro M;induction M with|zero=>simp|succ m ih=>rw[Ċ,Ċ,d5,ih];push_cast;rw[dC];ring
 have p4:∀M:ℕ,(1-r)*∑k∈Ý M,r^k=1-r^M:=by intro M;induction M with|zero=>simp|succ m ih=>rw[Ċ,d5,ih,dC];ring
 have sL:∑k∈Ý (N+1),((k+1:ℝ)*r^k)≤1/(1-r)^2:=by
  rw[Ĥ (d3 fD 2)];have hA:(1-r)*∑k∈Ý (N+1),((k+1:ℝ)*r^k)≤∑k∈Ý (N+1),r^k:=by
   rw[p1];have:(0:ℝ)≤((N+1:ℕ):ℝ)*r^(N+1):=by positivity
   linarith
  have hB:(1-r)*∑k∈Ý (N+1),r^k≤1:=by
   rw[p4];have:(0:ℝ)≤r^(N+1):=by positivity
   linarith
  have be:=É hA fD.le;calc(∑k∈Ý (N+1),((k+1:ℝ)*r^k))*(1-r)^2=(1-r)*((1-r)*∑k∈Ý (N+1),((k+1:ℝ)*r^k)):=by ring
  _≤(1-r)*∑k∈Ý (N+1),r^k:=be
  _≤1:=hB
 have jM:∑k∈Ý (N+1),∑d∈(Χ (2^k) (2^(k+1))).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)≤2*Ë 2*(1/(1-r)^2):=by
  calc _≤∑k∈Ý (N+1),(2*Ë 2*((k+1:ℝ)*r^k)):=Ê fun k _=>a7 k
  _=2*Ë 2*∑k∈Ý (N+1),((k+1:ℝ)*r^k):=by rw[Ð]
  _≤2*Ë 2*(1/(1-r)^2):=É sL (by positivity)
 have p9:2*Ë 2*(1/(1-r)^2)≤40:=by
  have cH:(4:ℝ)/49≤(1-r)^2:=by nlinarith
  have dU:1/(1-r)^2≤49/4:=by rw[Ā (d3 fD 2)];nlinarith
  nlinarith
 exact Ö (Ö h1 jM) p9
lemma cW(N:ℕ)(hN:1≤N):|∑p∈(Á 1 N).filter Ó,log (p:ℝ)/(p:ℝ)-log (N:ℝ)|≤52:=by
 have ϐ:∑d∈Á 1 N,Λ d/(d:ℝ)=(∑p∈(Á 1 N).filter Ó,log (p:ℝ)/(p:ℝ))+(∑d∈(Á 1 N).filter (fun d=>¬d.Prime),Λ d/(d:ℝ)):=by rw[←ϟ (Á 1 N) Ó (fun d=>Λ d/(d:ℝ))];congr 1;refine Ç rfl fun p hp=>?_;rw[ba (Å.mp hp).2]
 have h1:=aM N hN;have h2:=Ϛ N;have h3:0≤∑d∈(Á 1 N).filter (fun d=>¬d.Prime),Λ d/(d:ℝ):=ô fun d _=>Ξ Ą (ë d);rw[ϐ]at h1;rw[Ο]at h1⊢;constructor<;>linarith
lemma Ϗ{a b:ℕ}(ha:2≤a)(bM:a≤b):|∑p∈(Ø a b).filter Ó,(1:ℝ)/(p:ℝ)-log (log (b:ℝ)/log (a:ℝ))|≤160/log (a:ℝ):=by
 have dW:(0:ℝ)<(a:ℝ):=by positivity
 have Ω:0<log (a:ℝ):=ě (by exact_mod_cast(by omega:1<a));rcases eq_or_lt_of_le bM with rfl|eP;·simp[div_self Ω.ne'];positivity
 let A:ℕ→ℝ:=fun n=>∑p∈(Á 1 n).filter Ó,log (p:ℝ)/(p:ℝ);let R:ℕ→ℝ:=fun n=>A n-log (n:ℝ);have hR:∀n:ℕ,1≤n→|R n|≤52:=fun n hn=>cW n hn;have Ϡ:∀n:ℕ,2≤n→(if n.Prime then(1:ℝ)/(n:ℝ)else 0)=(A n-A (n-1))/log (n:ℝ):=by
  intro n hn;have lg:log (n:ℝ)≠0:=(ě (by exact_mod_cast(by omega:1<n))).ne';have cq:Á 1 n=insert n (Á 1 (n-1)):=by ext k;simp only[Ä,à];omega
  have nh:n∉Á 1 (n-1):=by simp only[Ä];omega
  have qW:A n-A (n-1)=if n.Prime then log (n:ℝ)/(n:ℝ)else 0:=by
   simp only[A,cq];by_cases hp:n.Prime
   ·rw[filter_insert,ů hp,è];·simp[hp]
    ·intro h;exact nh (Å.mp h).1
   ·rw[filter_insert,ū hp];simp[hp]
  rw[qW];split_ifs with hp;·field_simp[lg]
  ·simp
 have m3:∑p∈(Ø a b).filter Ó,(1:ℝ)/(p:ℝ)=∑n∈Á (a+1) b,(A n-A (n-1))/log (n:ℝ):=by
  rw[ĝ];have iE:Ø a b=Á (a+1) b:=by ext k;simp only[Ĉ,Ä];omega
  rw[iE];refine Ç rfl fun n hn=>?_;exact Ϡ n (by have:=(Ä.mp hn).1;omega)
 have j7:∀m:ℕ,∑n∈Á (a+1) (a+1+m),(A n-A (n-1))/log (n:ℝ)=A (a+1+m)/log ((a+1+m:ℕ):ℝ)-A a/log ((a+1:ℕ):ℝ)+∑n∈Á (a+1) (a+m),A n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by
  intro m;induction m with
  |zero=>
   simp only[add_zero,Icc_self,ϕ,Ī];have iG:Á (a+1) a=∅:=by ext k;simp only[Ä,notMem_empty,iff_false];omega
   rw[iG,Ď,add_zero];ring
  |succ m ih=>
   have h1:Á (a+1) (a+1+(m+1))=insert (a+1+(m+1)) (Á (a+1) (a+1+m)):=by ext k;simp only[Ä,à];omega
   have h2:Á (a+1) (a+(m+1))=insert (a+1+m) (Á (a+1) (a+m)):=by ext k;simp only[Ä,à];omega
   rw[h1,è (by simp only[Ä];omega),ih];rw[h2,è (by simp only[Ä];omega)];have fe:a+1+(m+1)-1=a+1+m:=by omega
   have gT:a+1+m+1=a+1+(m+1):=by omega
   rw[fe,gT];ring
 have td:∑n∈Á (a+1) b,(A n-A (n-1))/log (n:ℝ)=A b/log (b:ℝ)-A a/log ((a+1:ℕ):ℝ)+∑n∈Á (a+1) (b-1),A n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by
  have hm:=j7 (b-(a+1));have s8:a+1+(b-(a+1))=b:=by omega
  have l4:a+(b-(a+1))=b-1:=by omega
  rwa[s8,l4]at hm
 have mH:∀n,A n=log (n:ℝ)+R n:=fun n=>by simp[R]
 have dr:0<log (b:ℝ):=ě (by exact_mod_cast(by omega:1<b));have ϑ:0<log ((a+1:ℕ):ℝ):=ě (by exact_mod_cast(by omega:1<a+1));have fW:∀n∈Á (a+1) (b-1),0≤1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ):=by
  intro n hn;have ri:2≤n:=by have:=(Ä.mp hn).1;omega
  have yj:0<log (n:ℝ):=ě (by exact_mod_cast(by omega:1<n));have bK:log (n:ℝ)≤log ((n+1:ℕ):ℝ):=Ì (by positivity) (by exact_mod_cast(by omega:n≤n+1));exact aC.mpr (Ü yj bK)
 have f':∀m:ℕ,∑n∈Á (a+1) (a+m),(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))=1/log ((a+1:ℕ):ℝ)-1/log ((a+1+m:ℕ):ℝ):=by
  intro m;induction m with
  |zero=>
   have:Á (a+1) (a+0)=∅:=by ext k;simp only[Ä,notMem_empty,iff_false];omega
   rw[this,Ď];simp
  |succ m ih=>
   have h2:Á (a+1) (a+(m+1))=insert (a+1+m) (Á (a+1) (a+m)):=by ext k;simp only[Ä,à];omega
   rw[h2,è (by simp only[Ä];omega),ih];have gT:a+1+m+1=a+1+(m+1):=by omega
   rw[gT];ring
 have gC:∑n∈Á (a+1) (b-1),(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))=1/log ((a+1:ℕ):ℝ)-1/log (b:ℝ):=by
  have hm:=f' (b-(a+1));have s8:a+1+(b-(a+1))=b:=by omega
  have l4:a+(b-(a+1))=b-1:=by omega
  rwa[s8,l4]at hm
 have gB:∀m:ℕ,∑n∈Á (a+1) (a+m),(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))=log (log ((a+1+m:ℕ):ℝ))-log (log ((a+1:ℕ):ℝ)):=by
  intro m;induction m with
  |zero=>
   have:Á (a+1) (a+0)=∅:=by ext k;simp only[Ä,notMem_empty,iff_false];omega
   rw[this,Ď];simp
  |succ m ih=>
   have h2:Á (a+1) (a+(m+1))=insert (a+1+m) (Á (a+1) (a+m)):=by ext k;simp only[Ä,à];omega
   rw[h2,è (by simp only[Ä];omega),ih];have gT:a+1+m+1=a+1+(m+1):=by omega
   rw[gT];ring
 have m0:∑n∈Á (a+1) (b-1),(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))=log (log (b:ℝ))-log (log ((a+1:ℕ):ℝ)):=by
  have hm:=gB (b-(a+1));have s8:a+1+(b-(a+1))=b:=by omega
  have l4:a+(b-(a+1))=b-1:=by omega
  rwa[s8,l4]at hm
 have jI:∀n∈Á (a+1) (b-1),|log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))-(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))|≤1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ):=by
  intro n hn;have ri:2≤n:=by have:=(Ä.mp hn).1;omega
  have Ν:0<log (n:ℝ):=ě (by exact_mod_cast(by omega:1<n));have ϒ:0<log ((n+1:ℕ):ℝ):=ě (by exact_mod_cast(by omega:1<n+1));have pV:log (n:ℝ)≤log ((n+1:ℕ):ℝ):=Ì (by positivity) (by exact_mod_cast(by omega:n≤n+1));have jW:1-log (n:ℝ)/log ((n+1:ℕ):ℝ)≤log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)):=by rw[←ý ϒ.ne' Ν.ne'];have h1:=Õ (Ζ Ν ϒ);rw[ý Ν.ne' ϒ.ne']at h1;rw[ý ϒ.ne' Ν.ne'];linarith
  have ja:log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ))≤log ((n+1:ℕ):ℝ)/log (n:ℝ)-1:=by rw[←ý ϒ.ne' Ν.ne'];exact Õ (Ζ ϒ Ν)
  have we:log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))=1-log (n:ℝ)/log ((n+1:ℕ):ℝ):=by field_simp[Ν.ne',ϒ.ne']
  have sM:log ((n+1:ℕ):ℝ)-log (n:ℝ)≤1:=by
   rw[←ý (by positivity:((n+1:ℕ):ℝ)≠0) (by positivity:(n:ℝ)≠0)];have h1:=Õ (Ζ (by positivity:(0:ℝ)<((n+1:ℕ):ℝ)) (by positivity:(0:ℝ)<(n:ℝ)));have h2:((n+1:ℕ):ℝ)/(n:ℝ)-1≤1:=by rw[sub_le_iff_le_add,Ā (by positivity:(0:ℝ)<(n:ℝ))];push_cast;linarith[show(2:ℝ)≤(n:ℝ)by exact_mod_cast ri]
   linarith
  have oB:(log ((n+1:ℕ):ℝ)/log (n:ℝ)-1)-(1-log (n:ℝ)/log ((n+1:ℕ):ℝ))≤1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ):=by
   have yq:(log ((n+1:ℕ):ℝ)/log (n:ℝ)-1)-(1-log (n:ℝ)/log ((n+1:ℕ):ℝ))=(log ((n+1:ℕ):ℝ)-log (n:ℝ))*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by field_simp[Ν.ne',ϒ.ne']
   rw[yq];have t9:0≤1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ):=aC.mpr (Ü Ν pV);nlinarith
  rw[we,Ο];constructor<;>linarith
 have eQ:log ((a+1:ℕ):ℝ)-log (a:ℝ)≤1:=by
  rw[←ý (by positivity:((a+1:ℕ):ℝ)≠0) dW.ne'];have h1:=Õ (Ζ (by positivity:(0:ℝ)<((a+1:ℕ):ℝ)) dW);have h2:((a+1:ℕ):ℝ)/(a:ℝ)-1≤1:=by rw[sub_le_iff_le_add,Ā dW];push_cast;linarith[show(2:ℝ)≤(a:ℝ)by exact_mod_cast ha]
  linarith
 have oq:0≤log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ))∧log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ))≤1/log (a:ℝ):=by
  have bK:log (a:ℝ)≤log ((a+1:ℕ):ℝ):=Ì dW (by exact_mod_cast(by omega:a≤a+1));constructor;·exact aC.mpr (Ì Ω bK)
  ·rw[←ý ϑ.ne' Ω.ne'];have h1:=Õ (Ζ ϑ Ω);have h2:log ((a+1:ℕ):ℝ)/log (a:ℝ)-1=(log ((a+1:ℕ):ℝ)-log (a:ℝ))/log (a:ℝ):=by field_simp[Ω.ne']
   rw[h2]at h1;exact Ö h1 (Ù eQ Ω.le)
 have ji:0≤1-log (a:ℝ)/log ((a+1:ℕ):ℝ)∧1-log (a:ℝ)/log ((a+1:ℕ):ℝ)≤1/log (a:ℝ):=by
  have bK:log (a:ℝ)≤log ((a+1:ℕ):ℝ):=Ì dW (by exact_mod_cast(by omega:a≤a+1));constructor;·rw[aC,Ņ ϑ];exact bK
  ·have h1:1-log (a:ℝ)/log ((a+1:ℕ):ℝ)=(log ((a+1:ℕ):ℝ)-log (a:ℝ))/log ((a+1:ℕ):ℝ):=by field_simp[ϑ.ne']
   rw[h1];calc(log ((a+1:ℕ):ℝ)-log (a:ℝ))/log ((a+1:ℕ):ℝ)≤1/log ((a+1:ℕ):ℝ):=Ù eQ ϑ.le
   _≤1/log (a:ℝ):=Ü Ω bK
 have lk:log (log (b:ℝ)/log (a:ℝ))=log (log (b:ℝ))-log (log (a:ℝ)):=ý dr.ne' Ω.ne';rw[m3,td,lk];have gk:A b/log (b:ℝ)-A a/log ((a+1:ℕ):ℝ)+(∑n∈Á (a+1) (b-1),A n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)))-(log (log (b:ℝ))-log (log (a:ℝ)))=(R b/log (b:ℝ)-R a/log ((a+1:ℕ):ℝ)+∑n∈Á (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)))+((1-log (a:ℝ)/log ((a+1:ℕ):ℝ))-(log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ))))+∑n∈Á (a+1) (b-1),(log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))-(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))):=by
  have hW:∑n∈Á (a+1) (b-1),A n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))=(∑n∈Á (a+1) (b-1),log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)))+(∑n∈Á (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))):=by rw[←ċ];refine Ç rfl fun n _=>?_;rw[mH n];ring
  rw[hW,ú,m0,mH b,mH a];have yO:(log (b:ℝ)+R b)/log (b:ℝ)=1+R b/log (b:ℝ):=by field_simp[dr.ne']
  have yQ:(log (a:ℝ)+R a)/log ((a+1:ℕ):ℝ)=log (a:ℝ)/log ((a+1:ℕ):ℝ)+R a/log ((a+1:ℕ):ℝ):=by ring
  rw[yO,yQ];ring
 rw[gk];have ug:1/log (b:ℝ)≤1/log (a:ℝ):=Ü Ω (Ì dW (by exact_mod_cast bM));have ov:1/log ((a+1:ℕ):ℝ)≤1/log (a:ℝ):=Ü Ω (Ì dW (by exact_mod_cast(by omega:a≤a+1)));have v2:|∑n∈Á (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))|≤52/log (a:ℝ):=by
  calc _≤∑n∈Á (a+1) (b-1),|R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))|:=ı _ _
  _≤∑n∈Á (a+1) (b-1),52*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=by refine Ê fun n hn=>?_;rw[ζ,Ĭ (fW n hn)];exact Ú (hR n (by have:=(Ä.mp hn).1;omega)) (fW n hn)
  _=52*(1/log ((a+1:ℕ):ℝ)-1/log (b:ℝ)):=by rw[←Ð,gC]
  _≤52/log (a:ℝ):=by
   have:0≤1/log (b:ℝ):=by positivity
   linarith[show 52*(1/log ((a+1:ℕ):ℝ))≤52*(1/log (a:ℝ))by linarith,show 52*(1/log (a:ℝ))=52/log (a:ℝ)by ring]
 have rj:|∑n∈Á (a+1) (b-1),(log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))-(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ))))|≤1/log (a:ℝ):=by
  calc _≤∑n∈Á (a+1) (b-1),|log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))-(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))|:=ı _ _
  _≤∑n∈Á (a+1) (b-1),(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)):=Ê jI
  _=1/log ((a+1:ℕ):ℝ)-1/log (b:ℝ):=gC
  _≤1/log (a:ℝ):=by
   have:0≤1/log (b:ℝ):=by positivity
   linarith
 have zT:|R b/log (b:ℝ)|≤52/log (a:ℝ):=by
  rw[cu,ħ dr];calc|R b|/log (b:ℝ)≤52/log (b:ℝ):=Ù (hR b (by omega)) dr.le
  _≤52/log (a:ℝ):=by
   have:52/log (b:ℝ)=52*(1/log (b:ℝ)):=by ring
   have:52/log (a:ℝ)=52*(1/log (a:ℝ)):=by ring
   linarith
 have zU:|R a/log ((a+1:ℕ):ℝ)|≤52/log (a:ℝ):=by
  rw[cu,ħ ϑ];calc|R a|/log ((a+1:ℕ):ℝ)≤52/log ((a+1:ℕ):ℝ):=Ù (hR a (by omega)) ϑ.le
  _≤52/log (a:ℝ):=by
   have:52/log ((a+1:ℕ):ℝ)=52*(1/log ((a+1:ℕ):ℝ)):=by ring
   have:52/log (a:ℝ)=52*(1/log (a:ℝ)):=by ring
   linarith
 have yd:|(1-log (a:ℝ)/log ((a+1:ℕ):ℝ))-(log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ)))|≤1/log (a:ℝ):=by rw[Ο];constructor<;>linarith[ji.1,ji.2,oq.1,oq.2]
 have n':=d6 ((R b/log (b:ℝ)-R a/log ((a+1:ℕ):ℝ)+∑n∈Á (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)))+((1-log (a:ℝ)/log ((a+1:ℕ):ℝ))-(log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ))))) (∑n∈Á (a+1) (b-1),(log (n:ℝ)*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))-(log (log ((n+1:ℕ):ℝ))-log (log (n:ℝ)))));have rM:=d6 (R b/log (b:ℝ)-R a/log ((a+1:ℕ):ℝ)+∑n∈Á (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ))) ((1-log (a:ℝ)/log ((a+1:ℕ):ℝ))-(log (log ((a+1:ℕ):ℝ))-log (log (a:ℝ))));have wA:=d6 (R b/log (b:ℝ)-R a/log ((a+1:ℕ):ℝ)) (∑n∈Á (a+1) (b-1),R n*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)));have wz:=abs_sub (R b/log (b:ℝ)) (R a/log ((a+1:ℕ):ℝ));have wp:52/log (a:ℝ)+52/log (a:ℝ)+52/log (a:ℝ)+1/log (a:ℝ)+1/log (a:ℝ)≤160/log (a:ℝ):=by
  have:0≤(log (a:ℝ))⁻¹:=by positivity
  ring_nf;linarith
 linarith
lemma bt(r m:ℕ)(hr:1≤r):∑k∈Ý (m+1),((-1:ℝ)^k*(Nat.choose r k:ℝ))=(-1:ℝ)^m*(Nat.choose (r-1) m:ℝ):=by
 induction m with
 |zero=>simp
 |succ m ih=>
  rw[Ċ,ih];have nd:Nat.choose r (m+1)=Nat.choose (r-1) m+Nat.choose (r-1) (m+1):=by
   have:r=(r-1)+1:=by omega
   conv_lhs=>rw[this]
   rw[Nat.choose_succ_succ,add_comm]
  rw[nd,Nat.cast_add,dC];ring
lemma Ϣ(r Ł:ℕ):∑k∈Ý (2*Ł+2),((-1:ℝ)^k*(Nat.choose r k:ℝ))≤(if r=0 then(1:ℝ)else 0)∧(if r=0 then(1:ℝ)else 0)≤∑k∈Ý (2*Ł+1),((-1:ℝ)^k*(Nat.choose r k:ℝ)):=by
 rcases eq_or_ne r 0 with rfl|wH
 ·constructor
  ·rw[aQ 0];·simp
   ·intro k _ hk;simp[Nat.choose_eq_zero_of_lt (đ hk)]
   ·simp
  ·rw[aQ 0];·simp
   ·intro k _ hk;simp[Nat.choose_eq_zero_of_lt (đ hk)]
   ·simp
 ·have wG:1≤r:=đ wH;simp only[ū wH];constructor
  ·rw[bt r (2*Ł+1) wG];have dT:(-1:ℝ)^(2*Ł+1)=-1:=by rw[dC,pow_mul];norm_num
   rw[dT];have:(0:ℝ)≤(Nat.choose (r-1) (2*Ł+1):ℝ):=ë _;linarith
  ·rw[bt r (2*Ł) wG];have dT:(-1:ℝ)^(2*Ł)=1:=by rw[pow_mul];norm_num
   rw[dT,Ŕ];exact ë _
lemma aS{α:Type*}[DecidableEq α](S:ù α)(f:α→ℝ)(hf:∀x∈S,0≤f x)(k:ℕ):∑A∈S.powersetCard k,(∏x∈A,f x)≤(∑x∈S,f x)^k/(ð k:ℝ):=by
 rw[Ĥ (by positivity:(0:ℝ)<(ð k:ℝ))];induction k with
 |zero=>simp
 |succ k ih=>
  have a7:((k+1:ℕ):ℝ)*∑A∈S.powersetCard (k+1),(∏x∈A,f x)≤(∑x∈S,f x)*∑B∈S.powersetCard k,(∏x∈B,f x):=by
   have h1:((k+1:ℕ):ℝ)*∑A∈S.powersetCard (k+1),(∏x∈A,f x)=∑A∈S.powersetCard (k+1),∑x∈A,f x*∏y∈A.erase x,f y:=by rw[Ð];refine Ç rfl fun A hA=>?_;have Ψ:A.card=k+1:=(ĩ.mp hA).2;have ci:∀x∈A,f x*∏y∈A.erase x,f y=∏y∈A,f y:=fun x hx=>mul_prod_erase A f hx;rw[Ç rfl ci,ø,Ψ,Đ]
   rw[h1,ć];have h2:∑A∈S.powersetCard (k+1),∑x∈A,f x*∏y∈A.erase x,f y=∑x∈S,f x*∑B∈(S.erase x).powersetCard k,(∏y∈B,f y):=by
    trans∑p∈(S.powersetCard (k+1)).sigma (fun A=>A),f p.2*∏y∈p.1.erase p.2,f y;·rw[sum_sigma]
    trans∑p∈S.sigma (fun x=>(S.erase x).powersetCard k),f p.1*∏y∈p.2,f y
    ·refine sum_nbij (fun p=>⟨p.2,p.1.erase p.2⟩) ?_ ?_ ?_ ?_
     ·intro⟨A,x⟩hp;simp only[mem_sigma,ĩ]at hp⊢;refine⟨hp.1.1 hp.2,?_,?_⟩;·intro y hy;rw[mem_erase]at hy⊢;exact⟨hy.1,hp.1.1 hy.2⟩
      ·rw[card_erase_of_mem hp.2,hp.1.2];omega
     ·intro⟨fQ,Ι⟩iW⟨A₂,Ε⟩iV am;simp only[bF,mem_sigma,ĩ]at iW iV;simp only[Sigma.mk.inj_iff]at am;obtain⟨rfl,hB⟩:=am;have zl:fQ.erase Ι=A₂.erase Ι:=eq_of_heq hB;have hA:fQ=A₂:=by rw[←insert_erase iW.2,zl,insert_erase iV.2]
      subst hA;rfl
     ·intro⟨x,B⟩hp;simp only[bF,mem_sigma,ĩ]at hp;have wv:x∉B:=fun hx=>(mem_erase.mp (hp.2.1 hx)).1 rfl;refine⟨⟨insert x B,x⟩,?_,?_⟩
      ·simp only[bF,mem_sigma,ĩ,à,true_or,and_true];refine⟨?_,?_⟩
       ·intro y hy;rcases à.mp hy with rfl|xO;·exact hp.1
        ·exact(mem_erase.mp (hp.2.1 xO)).2
       ·rw[card_insert_of_notMem wv,hp.2.2]
      ·simp[erase_insert wv]
     ·intro⟨A,x⟩_;rfl
    ·rw[sum_sigma];refine Ç rfl fun x _=>?_;rw[Ð]
   rw[h2];refine Ê fun x hx=>?_;refine É ?_ (hf x hx);refine Î ?_ fun B hB _=>ee fun y hy=>hf y ((ĩ.mp hB).1 hy);intro B hB;simp only[ĩ]at hB⊢;exact⟨Subset.trans hB.1 (erase_subset x S),hB.2⟩
  have io:(ð (k+1):ℝ)=((k+1:ℕ):ℝ)*(ð k:ℝ):=by rw[Nat.factorial_succ,bT]
  rw[io,pow_succ'];calc(∑A∈S.powersetCard (k+1),(∏x∈A,f x))*(((k+1:ℕ):ℝ)*(ð k:ℝ))=(ð k:ℝ)*(((k+1:ℕ):ℝ)*∑A∈S.powersetCard (k+1),(∏x∈A,f x)):=by ring
  _≤(ð k:ℝ)*((∑x∈S,f x)*∑B∈S.powersetCard k,(∏x∈B,f x)):=É a7 (ë _)
  _=(∑x∈S,f x)*((∑B∈S.powersetCard k,(∏x∈B,f x))*(ð k:ℝ)):=by ring
  _≤(∑x∈S,f x)*(∑x∈S,f x)^k:=É ih (ô hf)
lemma ϛ{α:Type*}[DecidableEq α](S:ù α)(f:α→ℝ):∏x∈S,(1-f x)=∑k∈Ý (S.card+1),(-1:ℝ)^k*∑A∈S.powersetCard k,(∏x∈A,f x):=by
 have h1:∏x∈S,(1-f x)=∑A∈S.powerset,(-1:ℝ)^A.card*(∏x∈A,f x):=by
  have Ŭ:∀x,(1-f x)=(-f x)+1:=fun x=>by ring
  simp_rw[Ŭ,prod_add];refine Ç rfl fun A _=>?_;simp only[prod_const_one,ġ,prod_neg]
 rw[h1];have yN:S.powerset=(Ý (S.card+1)).biUnion (fun k=>S.powersetCard k):=by
  ext A;simp only[ķ,eg,ė,ĩ];constructor;·intro hA;exact⟨A.card,Nat.lt_succ_of_le (ī hA),hA,rfl⟩
  ·rintro⟨_,_,hA,_⟩;exact hA
 have aa:Set.PairwiseDisjoint (Ý (S.card+1):Set ℕ) (fun k=>S.powersetCard k):=by intro a _ b _ bM;change ρ _ _;rw[Ŀ];intro A zn zm;exact bM ((ĩ.mp zn).2.symm.trans (ĩ.mp zm).2)
 rw[yN,sum_biUnion aa];refine Ç rfl fun k _=>?_;rw[Ð];refine Ç rfl fun A hA=>?_;rw[(ĩ.mp hA).2]
lemma aX(S:ù ℕ)(hS:∀p∈S,p.Prime)(M Ł:ℕ):let kj:ℝ:=∑p∈S,(1:ℝ)/(p:ℝ);|(((Á 1 M).filter (fun m=>∀p∈S,¬p∣m)).card:ℝ)-(M:ℝ)*∏p∈S,(1-(1:ℝ)/(p:ℝ))|≤(M:ℝ)*(∑k∈Á (2*Ł+1) S.card,kj^k/(ð k:ℝ))+∑k∈Ý (2*Ł+2),(S.card:ℝ)^k:=by
 intro kj;have gN:∀m:ℕ,∀A∈S.powerset,(∏p∈A,p)∣m↔∀p∈A,p∣m:=by
  intro m A hA;have xp:∀p∈A,p.Prime:=fun p hp=>hS p (ķ.mp hA hp);induction A using Finset.induction_on with
  |empty=>simp
  |insert a B ha ih=>
   rw[prod_insert ha];have yR:a.Prime:=xp a (mem_insert_self a B);have wh:∀p∈B,p.Prime:=fun p hp=>xp p (Ϩ hp);have l0:Nat.Coprime a (∏p∈B,p):=by refine Nat.Coprime.prod_right fun p hp=>?_;have bJ:a≠p:=fun h=>ha (h▸hp);exact(Nat.coprime_primes yR (wh p hp)).mpr bJ
   have iT:B∈S.powerset:=ķ.mpr (Subset.trans (subset_insert a B) (ķ.mp hA));constructor
   ·intro h;intro p hp;rcases à.mp hp with rfl|x';·exact dvd_trans (bC p _) h
    ·exact(ih iT wh).mp (dvd_trans (dvd_mul_left _ a) h) p x'
   ·intro gm;exact l0.mul_dvd_of_dvd_of_dvd (gm a (mem_insert_self a B)) ((ih iT wh).mpr fun p hp=>gm p (Ϩ hp))
 have iq:∀A∈S.powerset,(((Á 1 M).filter (fun m=>∀p∈A,p∣m)).card:ℝ)=((M/∏p∈A,p:ℕ):ℝ):=by
  intro A hA;have az:0<∏p∈A,p:=prod_pos fun p hp=>(hS p (ķ.mp hA hp)).pos;have sO:(Á 1 M).filter (fun m=>∀p∈A,p∣m)=(Á 1 (M/∏p∈A,p)).image (fun k=>(∏p∈A,p)*k):=by
   ext m;simp only[Å,Ä,ď];constructor
   ·rintro⟨⟨km,ye⟩,gm⟩;have cK:(∏p∈A,p)∣m:=(gN m A hA).mpr gm;obtain⟨k,rfl⟩:=cK;refine⟨k,⟨?_,?_⟩,rfl⟩;·by_contra ou;push Not at ou;interval_cases k;simp at km
    ·exact(Ĺ az).mpr (by rw[ţ];exact ye)
   ·rintro⟨k,⟨gg,lA⟩,rfl⟩;refine⟨⟨Nat.mul_pos az gg,by rw[ţ];exact(Ĺ az).mp lA⟩,?_⟩;exact(gN _ A hA).mp (bC _ k)
  rw[sO,card_image_of_injective _ (mul_right_injective₀ az.ne'),Ň,Ī]
 have f3:∀K:ℕ,∑m∈Á 1 M,∑k∈Ý K,((-1:ℝ)^k*(Nat.choose (S.filter (·∣m)).card k:ℝ))=∑k∈Ý K,(-1:ℝ)^k*∑A∈S.powersetCard k,((M/∏p∈A,p:ℕ):ℝ):=by
  intro K;rw[ÿ];refine Ç rfl fun k _=>?_;rw[←Ð];congr 1;have vL:∀m∈Á 1 M,(Nat.choose (S.filter (·∣m)).card k:ℝ)=∑A∈S.powersetCard k,if∀p∈A,p∣m then(1:ℝ)else 0:=by
   intro m _;rw[←ĝ,ø,Đ,ġ];congr 1;rw[←card_powersetCard];congr 1;ext A;simp only[ĩ,Å,subset_iff];constructor;·rintro⟨hA,Ψ⟩;exact⟨⟨fun p hp=>(hA hp).1,Ψ⟩,fun p hp=>(hA hp).2⟩
   ·rintro⟨⟨hA,Ψ⟩,gm⟩;exact⟨fun p hp=>⟨hA hp,gm p hp⟩,Ψ⟩
  rw[Ç rfl vL,ÿ];refine Ç rfl fun A hA=>?_;rw[←ĝ,ø,Đ,ġ];exact iq A (ķ.mpr (ĩ.mp hA).1)
 have fr:∀K:ℕ,K≤2*Ł+2→|(∑k∈Ý K,(-1:ℝ)^k*∑A∈S.powersetCard k,((M/∏p∈A,p:ℕ):ℝ))-(M:ℝ)*∑k∈Ý K,(-1:ℝ)^k*∑A∈S.powersetCard k,(∏p∈A,(1:ℝ)/(p:ℝ))|≤∑k∈Ý (2*Ł+2),(S.card:ℝ)^k:=by
  intro K hK;rw[Ð,←ú];calc _≤∑k∈Ý K,|(-1:ℝ)^k*∑A∈S.powersetCard k,((M/∏p∈A,p:ℕ):ℝ)-(M:ℝ)*((-1:ℝ)^k*∑A∈S.powersetCard k,(∏p∈A,(1:ℝ)/(p:ℝ)))|:=ı _ _
  _≤∑k∈Ý K,(S.card:ℝ)^k:=by
   refine Ê fun k _=>?_;have io:(-1:ℝ)^k*∑A∈S.powersetCard k,((M/∏p∈A,p:ℕ):ℝ)-(M:ℝ)*((-1:ℝ)^k*∑A∈S.powersetCard k,(∏p∈A,(1:ℝ)/(p:ℝ)))=(-1:ℝ)^k*∑A∈S.powersetCard k,(((M/∏p∈A,p:ℕ):ℝ)-(M:ℝ)*(∏p∈A,(1:ℝ)/(p:ℝ))):=by rw[ú,←Ð];ring
   rw[io,ζ,abs_pow,abs_neg,abs_one,one_pow,Ŕ];calc _≤∑A∈S.powersetCard k,|((M/∏p∈A,p:ℕ):ℝ)-(M:ℝ)*(∏p∈A,(1:ℝ)/(p:ℝ))|:=ı _ _
   _≤∑_A∈S.powersetCard k,(1:ℝ):=by
    refine Ê fun A hA=>?_;have az:0<∏p∈A,p:=prod_pos fun p hp=>(hS p ((ĩ.mp hA).1 hp)).pos;have da:(∏p∈A,(1:ℝ)/(p:ℝ))=1/((∏p∈A,p:ℕ):ℝ):=by rw[prod_div_distrib,prod_const_one,Nat.cast_prod]
    rw[da,mul_one_div,Ο];have od:(0:ℝ)<((∏p∈A,p:ℕ):ℝ):=by exact_mod_cast az
    constructor
    ·have h1:M<(M/∏p∈A,p+1)*(∏p∈A,p):=by have:=ό M (∏p∈A,p);have:=dn M az;nlinarith
     have h2:(M:ℝ)<(((M/∏p∈A,p:ℕ):ℝ)+1)*((∏p∈A,p:ℕ):ℝ):=by exact_mod_cast h1
     have h3:(M:ℝ)/((∏p∈A,p:ℕ):ℝ)<((M/∏p∈A,p:ℕ):ℝ)+1:=(div_lt_iff₀ od).mpr h2;linarith
    ·have h1:((M/∏p∈A,p:ℕ):ℝ)≤(M:ℝ)/((∏p∈A,p:ℕ):ℝ):=by rw[Ĥ od];exact_mod_cast Nat.div_mul_le_self M (∏p∈A,p)
     linarith
   _=((S.powersetCard k).card:ℝ):=by simp
   _≤(S.card:ℝ)^k:=by
    rw[card_powersetCard];have oA:(1:ℝ)≤(ð k:ℝ):=by exact_mod_cast Nat.factorial_pos k
    exact Ö (Nat.choose_le_pow_div k S.card) (div_le_self (by positivity) oA)
  _≤∑k∈Ý (2*Ł+2),(S.card:ℝ)^k:=Î (range_mono hK) fun _ _ _=>by positivity
 have fV:∀K:ℕ,2*Ł+1≤K→|(∑k∈Ý K,(-1:ℝ)^k*∑A∈S.powersetCard k,(∏p∈A,(1:ℝ)/(p:ℝ)))-∏p∈S,(1-(1:ℝ)/(p:ℝ))|≤∑k∈Á (2*Ł+1) S.card,kj^k/(ð k:ℝ):=by
  intro K hK;rw[ϛ];have kw:∀k,S.card<k→(-1:ℝ)^k*∑A∈S.powersetCard k,(∏p∈A,(1:ℝ)/(p:ℝ))=0:=by intro k hk;rw[powersetCard_eq_empty.mpr hk,Ď,dE]
  have dd:(∑k∈Ý K,(-1:ℝ)^k*∑A∈S.powersetCard k,(∏p∈A,(1:ℝ)/(p:ℝ)))-(∑k∈Ý (S.card+1),(-1:ℝ)^k*∑A∈S.powersetCard k,(∏p∈A,(1:ℝ)/(p:ℝ)))=-∑k∈Á K S.card,(-1:ℝ)^k*∑A∈S.powersetCard k,(∏p∈A,(1:ℝ)/(p:ℝ)):=by
   by_cases y_:K≤S.card+1
   ·have ϐ:Ý (S.card+1)=Ý K∪Á K S.card:=by ext k;simp only[ė,ģ,Ä];omega
    have hd:ρ (Ý K) (Á K S.card):=by rw[Ŀ];intro k gg ij;simp only[ė,Ä]at gg ij;omega
    rw[ϐ,ĭ hd];ring
   ·push Not at y_;have cq:Á K S.card=∅:=by ext k;simp only[Ä,notMem_empty,iff_false];omega
    rw[cq,Ď,neg_zero];have ϐ:Ý K=Ý (S.card+1)∪Á (S.card+1) (K-1):=by ext k;simp only[ė,ģ,Ä];omega
    have hd:ρ (Ý (S.card+1)) (Á (S.card+1) (K-1)):=by rw[Ŀ];intro k gg ij;simp only[ė,Ä]at gg ij;omega
    rw[ϐ,ĭ hd];have rS:∑k∈Á (S.card+1) (K-1),(-1:ℝ)^k*∑A∈S.powersetCard k,(∏p∈A,(1:ℝ)/(p:ℝ))=0:=eb fun k hk=>kw k (by have:=(Ä.mp hk).1;omega);rw[rS,add_zero,aY]
  rw[dd,abs_neg];calc _≤∑k∈Á K S.card,|(-1:ℝ)^k*∑A∈S.powersetCard k,(∏p∈A,(1:ℝ)/(p:ℝ))|:=ı _ _
  _≤∑k∈Á K S.card,kj^k/(ð k:ℝ):=by refine Ê fun k _=>?_;rw[ζ,abs_pow,abs_neg,abs_one,one_pow,Ŕ,Ĭ (ô fun A _=>ee fun p _=>by positivity)];exact aS S (fun p=>(1:ℝ)/(p:ℝ)) (fun p _=>by positivity) k
  _≤∑k∈Á (2*Ł+1) S.card,kj^k/(ð k:ℝ):=by
   refine Î ?_ fun k _ _=>?_;·intro k hk;simp only[Ä]at hk⊢;omega
   ·have:0≤kj:=ô fun p _=>by positivity
    positivity
 have f2:(((Á 1 M).filter (fun m=>∀p∈S,¬p∣m)).card:ℝ)=∑m∈Á 1 M,if(S.filter (·∣m)).card=0 then(1:ℝ)else 0:=by rw[←ĝ,ø,Đ,ġ];congr 1;congr 1;ext m;simp only[Å,dN,Ř]
 have jV:∑k∈Ý (2*Ł+2),(-1:ℝ)^k*∑A∈S.powersetCard k,((M/∏p∈A,p:ℕ):ℝ)≤(((Á 1 M).filter (fun m=>∀p∈S,¬p∣m)).card:ℝ):=by rw[f2,←f3];exact Ê fun m _=>(Ϣ (S.filter (·∣m)).card Ł).1
 have ik:(((Á 1 M).filter (fun m=>∀p∈S,¬p∣m)).card:ℝ)≤∑k∈Ý (2*Ł+1),(-1:ℝ)^k*∑A∈S.powersetCard k,((M/∏p∈A,p:ℕ):ℝ):=by rw[f2,←f3];exact Ê fun m _=>(Ϣ (S.filter (·∣m)).card Ł).2
 have ko:=fr (2*Ł+2) cc;have w5:=fr (2*Ł+1) (by omega);have wB:=fV (2*Ł+2) (by omega);have uC:=fV (2*Ł+1) cc;rw[Ο]at ko w5 wB uC⊢;have tx:(0:ℝ)≤(M:ℝ):=ë M;constructor;·have km:=É wB.1 tx;linarith[jV,ko.1,km]
 ·have pM:=É uC.2 tx;linarith[ik,w5.2,pM]
lemma fJ(L:ℝ)(hL:0≤L)(k:ℕ)(hk:2*Â 1*L≤k)(gg:1≤k):L^k/(ð k:ℝ)≤(1/2)^k:=by
 have ot:(0:ℝ)<k:=by exact_mod_cast gg
 have io:(k:ℝ)^k/(ð k:ℝ)≤Â k:=Real.pow_div_factorial_le_exp (x:=(k:ℝ)) ot.le k;have oy:(0:ℝ)<ð k:=by exact_mod_cast Nat.factorial_pos k
 have h1:L^k/(ð k:ℝ)≤L^k*Â k/(k:ℝ)^k:=by
  rw[Ĕ oy (by positivity)];rw[Ā oy]at io;calc L^k*(k:ℝ)^k≤L^k*(Â k*ð k):=by gcongr
  _=L^k*Â k*ð k:=by ring
 refine h1.trans ?_;have yC:Â (k:ℝ)=Â 1^k:=by rw[←Ń,ġ]
 rw[yC,←d4,←div_pow];apply ã (by positivity);rw[Ā ot];linarith
lemma e8(L:ℝ)(hL:0≤L)(s n:ℕ)(hs:2*Â 1*L≤ s)(wE:1≤ s):∑k∈Á s n,L^k/(ð k:ℝ)≤2*(1/2)^s:=by
 calc∑k∈Á s n,L^k/(ð k:ℝ)≤∑k∈Á s n,((1:ℝ)/2)^k:=by refine Ê fun k hk=>?_;rw[Ä]at hk;exact fJ L hL k (Ö hs (by exact_mod_cast hk.1)) (Ö wE hk.1)
 _≤2*(1/2)^s:=by
  rcases le_or_gt s n with uG|uG
  ·have e:∑k∈Á s n,((1:ℝ)/2)^k=(1/2)^s*∑i∈Ý (n+1-s),((1:ℝ)/2)^i:=by
    have cq:Á s n=Χ s (n+1):=by ext x;simp only[Ä,ao];omega
    rw[Ð,cq,Finset.sum_Ico_eq_sum_range];refine Ç rfl fun i _=>by rw[pow_add]
   rw[e,ţ 2];gcongr;rw[geom_sum_eq (by norm_num)];have:(0:ℝ)≤(1/2)^(n+1-s):=by positivity
   rw[div_le_iff_of_neg (by norm_num)];linarith
  ·rw[ř (by omega),Ď];positivity
lemma e9(P Q:ℝ)(hP:10<P)(jr:P^2<Q):∏p∈(Á 1 ⌊Q⌋₊).filter (fun p:ℕ=>p.Prime∧P≤(p:ℝ)),(1-(1:ℝ)/p)≤4*Â 80*(À P/À Q)∧∑p∈(Á 1 ⌊Q⌋₊).filter (fun p:ℕ=>p.Prime∧P≤(p:ℝ)),(1:ℝ)/p≤À (À Q)+81:=by
 set S:=(Á 1 ⌊Q⌋₊).filter (fun p:ℕ=>p.Prime∧P≤(p:ℝ))with hS;set a:=⌈P⌉₊with ha;set b:=⌊Q⌋₊with hb;have ts:0<P:=by linarith
 have tr:100<Q:=by nlinarith
 have mN:P≤a:=ŕ P;have nM:(a:ℝ)<P+1:=bD ts.le;have qj:(b:ℝ)≤Q:=ü (by linarith);have um:Q-1<b:=Ž Q;have yS:(10:ℝ)<a:=ç hP mN;have bM:a≤b:=by
  have:(a:ℝ)≤b:=by nlinarith
  exact_mod_cast this
 have vR:2≤a:=by exact_mod_cast(show(2:ℝ)≤a by linarith)
 have ok:=Ϗ vR bM;have zK:2≤À (a:ℝ):=by
  rw[←á 2];exact Ì (Ñ 2) (by
   have:=ĳ;have h2:Â 2=Â 1*Â 1:=by rw[←ļ];norm_num
   nlinarith[Ñ 1])
 have wp:160/À (a:ℝ)≤80:=by rw[Ā (by linarith)];linarith
 set T:=(Ø a b).filter Ó with hT;have yW:T⊆S:=by
  intro p hp;simp only[hT,hS,Å,Ĉ,Ä]at hp⊢;refine⟨⟨by omega,hp.1.2⟩,hp.2,?_⟩;have:(a:ℝ)<p:=by exact_mod_cast hp.1.1
  linarith
 have h_:∀p∈S,(0:ℝ)≤1/p:=fun p _=>by positivity
 have zW:∑p∈T,(1:ℝ)/p≤∑p∈S,(1:ℝ)/p:=Î yW (fun p hp _=>h_ p hp);rw[Ο]at ok;have ym:(b:ℝ)≥Ë Q:=by
  have cH:Ë Q*Ë Q=Q:=Ų (by linarith);have x1:10≤Ë Q:=by rw[show(10:ℝ)=Ë 100 by rw[show(100:ℝ)=10^2 by norm_num,Real.sqrt_sq (by norm_num)]];exact Ś tr.le
  nlinarith
 have ol:À Q/2≤À (b:ℝ):=by have:À (Ë Q)=À Q/2:=ž (by linarith);rw[←this];exact Ì (š.2 (by linarith)) ym
 have i4:À (a:ℝ)≤2*À P:=by
  have h1:(a:ℝ)≤P^2:=by nlinarith
  have:À (P^2)=2*À P:=by rw[η];norm_num
  rw[←this];exact Ì (by linarith) h1
 have zL:0<À P:=ě (by linarith);have os:0<À Q:=ě (by linarith);have ig:0<À (b:ℝ):=by linarith
 have pX:0<À (a:ℝ):=by linarith
 constructor
 ·have bn:∏p∈S,(1-(1:ℝ)/p)≤∏p∈S,Â (-(1/(p:ℝ))):=by
   apply Finset.prod_le_prod
   ·intro p hp;have sa:2≤p:=(Å.1 hp).2.1.two_le;have:(1:ℝ)/p≤1:=by rw[Ņ (by positivity)];exact_mod_cast(by omega:1≤p)
    linarith
   ·intro p _;have:=Ï (-(1/(p:ℝ)));linarith
  rw[←Real.exp_sum]at bn;refine bn.trans ?_;have hL:À (À (b:ℝ)/À (a:ℝ))-80≤∑p∈S,(1:ℝ)/p:=by linarith
  have h1:Â (∑p∈S,-(1/(p:ℝ)))≤Â (80-À (À (b:ℝ)/À (a:ℝ))):=by apply ö.2;rw[Finset.sum_neg_distrib];linarith
  refine h1.trans ?_;rw[Real.exp_sub,û (by positivity)];rw[div_div_eq_mul_div,mul_div_assoc];have h2:À (a:ℝ)/À (b:ℝ)≤4*(À P/À Q):=by
   rw[Ā ig];calc À (a:ℝ)≤2*À P:=i4
   _=4*(À P/À Q)*(À Q/2):=by field_simp;ring
   _≤4*(À P/À Q)*À (b:ℝ):=by gcongr
  calc Â 80*(À (a:ℝ)/À (b:ℝ))≤Â 80*(4*(À P/À Q)):=by gcongr
  _=4*Â 80*(À P/À Q):=by ring
 ·have v0:∑p∈S,(1:ℝ)/p≤∑p∈T,(1:ℝ)/p+1:=by
   have Ŭ:S⊆insert a T:=by
    intro p hp;simp only[hS,hT,Å,Ä,à,Ĉ]at hp⊢;by_cases x8:p=a;·exact Or.inl x8
    ·right;refine⟨⟨?_,hp.1.2⟩,hp.2.1⟩;have h1:P≤(p:ℝ):=hp.2.2;have h2:a≤p:=ğ.2 h1;omega
   calc∑p∈S,(1:ℝ)/p≤∑p∈insert a T,(1:ℝ)/p:=Î Ŭ (fun _ _ _=>by positivity)
   _≤(1:ℝ)/a+∑p∈T,(1:ℝ)/p:=by
    by_cases xb:a∈T
    ·rw[Finset.insert_eq_of_mem xb];have:(0:ℝ)≤1/a:=by positivity
     linarith
    ·rw[è xb]
   _≤∑p∈T,(1:ℝ)/p+1:=by
    have:(1:ℝ)/a≤1:=by rw[Ņ (by linarith)];linarith
    linarith
  have h1:À (À (b:ℝ)/À (a:ℝ))≤À (À Q):=by rw[ý ig.ne' pX.ne'];have h2:À (À (b:ℝ))≤À (À Q):=Ì ig (Ì (by linarith) qj);have h3:0≤À (À (a:ℝ)):=ĥ (by linarith);linarith
  linarith
lemma dR(X P Q:ℝ)(hX:0≤X)(hP:10<P)(jr:P^2<Q)(Ł:ℕ)(hd:2*Â 1*(À (À Q)+81)≤2*Ł+1):(((Á 1 ⌊X⌋₊).filter (fun n=>¬∃p:ℕ,p.Prime∧p∣n∧P≤(p:ℝ)∧(p:ℝ)≤Q)).card:ℝ)≤X*(4*Â 80*(À P/À Q))+X*(2*(1/2)^(2*Ł+1))+(2*Ł+2)*(Q+1)^(2*Ł+1):=by
 set S:=(Á 1 ⌊Q⌋₊).filter (fun p:ℕ=>p.Prime∧P≤(p:ℝ))with hS;have xd:∀p∈S,p.Prime:=fun p hp=>(Å.1 hp).2.1;have uo:0<Q:=by nlinarith
 have vG:(Á 1 ⌊X⌋₊).filter (fun n=>¬∃p:ℕ,p.Prime∧p∣n∧P≤(p:ℝ)∧(p:ℝ)≤Q)=(Á 1 ⌊X⌋₊).filter (fun m=>∀p∈S,¬p∣m):=by
  apply Finset.filter_congr;intro n _;constructor;·intro h p hp r6;simp only[hS,Å,Ä]at hp;exact h ⟨p,hp.2.1,r6,hp.2.2,Ö (by exact_mod_cast hp.1.2) (ü uo.le)⟩
  ·rintro h⟨p,hp,r6,h1,h2⟩;refine h p ?_ r6;simp only[hS,Å,Ä];exact⟨⟨hp.one_lt.le,Nat.le_floor h2⟩,hp,h1⟩
 rw[vG];have hb:=aX S xd ⌊X⌋₊ Ł;simp only at hb;rw[Ο]at hb;obtain⟨bn,bI⟩:=e9 P Q hP jr;rw[←hS]at bn bI;have hM:(⌊X⌋₊:ℝ)≤X:=ü hX;have pv:0≤∏p∈S,(1-(1:ℝ)/p):=by
  apply ee;intro p hp;have sa:=(xd p hp).two_le;have:(1:ℝ)/p≤1:=by rw[Ņ (by positivity)];exact_mod_cast(by omega:1≤p)
  linarith
 have wf:0≤∑p∈S,(1:ℝ)/p:=ô fun p _=>by positivity
 have os:0≤À (À Q):=ĥ (by rw[←á 1];exact Ì (Ñ 1) (by have:=ĳ;nlinarith));have kF:=e8 (∑p∈S,(1:ℝ)/p) wf (2*Ł+1) S.card (by
  have:2*Â 1*(∑p∈S,(1:ℝ)/p)≤2*Â 1*(À (À Q)+81):=by gcongr
  push_cast;linarith) (by omega);have o8:0≤∑k∈Á (2*Ł+1) S.card,(∑p∈S,(1:ℝ)/p)^k/(ð k:ℝ):=ô fun k _=>by positivity
 have vM:(S.card:ℝ)≤Q:=by
  have h1:S.card≤⌊Q⌋₊:=by
   calc S.card≤(Á 1 ⌊Q⌋₊).card:=c1 _ _
   _=⌊Q⌋₊:=by simp
  exact Ö (by exact_mod_cast h1) (ü uo.le)
 have dT:∑k∈Ý (2*Ł+2),(S.card:ℝ)^k≤(2*Ł+2)*(Q+1)^(2*Ł+1):=by
  calc
  ∑k∈Ý (2*Ł+2),(S.card:ℝ)^k≤∑k∈Ý (2*Ł+2),(Q+1)^(2*Ł+1):=by
   refine Ê fun k hk=>?_;rw[ė]at hk;calc(S.card:ℝ)^k≤(Q+1)^k:=by gcongr;linarith
   _≤(Q+1)^(2*Ł+1):=aj (by linarith) (by omega)
  _=(2*Ł+2)*(Q+1)^(2*Ł+1):=by rw[ø,Finset.card_range,Đ];push_cast;ring
 have h1:(⌊X⌋₊:ℝ)*∏p∈S,(1-(1:ℝ)/p)≤X*(4*Â 80*(À P/À Q)):=Ľ hM bn pv hX;have h2:(⌊X⌋₊:ℝ)*∑k∈Á (2*Ł+1) S.card,(∑p∈S,(1:ℝ)/p)^k/(ð k:ℝ)≤X*(2*(1/2)^(2*Ł+1)):=Ľ hM kF o8 hX;linarith[hb.2]
end
section
open MeasureTheory Set Complex
open scoped FourierTransform
lemma e'(c:ℝ):(1:ℂ)+c*I≠0:=by intro h;have:=congrArg Complex.re h;simp at this
lemma e_(c:ℝ):(1:ℂ)-c*I≠0:=by intro h;have:=congrArg Complex.re h;simp at this
lemma eU:ň (fun x:ℝ=>((Â (-|x|):ℝ):ℂ)):=by fun_prop
lemma fE(x:ℝ)(hx:0<x):(fun x:ℝ=>((Â (-|x|):ℝ):ℂ)) x=Æ ((-1:ℂ)*x):=by simp[ħ hx,bA]
lemma fF(x:ℝ)(hx:x≤0):(fun x:ℝ=>((Â (-|x|):ℝ):ℂ)) x=Æ ((1:ℂ)*x):=by simp[dl hx,bA]
lemma b1:Ű (fun x:ℝ=>((Â (-|x|):ℝ):ℂ)):=by
 have h1:Ě (fun x:ℝ=>((Â (-|x|):ℝ):ℂ)) (Ioi 0):=by have:=integrableOn_exp_mul_complex_Ioi (a:=-1) (by simp) 0;exact this.congr_fun (fun x hx=>(fE x hx).symm) measurableSet_Ioi
 have h2:Ě (fun x:ℝ=>((Â (-|x|):ℝ):ℂ)) (Iic 0):=by have:=integrableOn_exp_mul_complex_Iic (a:=1) (by simp) 0;exact this.congr_fun (fun x hx=>(fF x hx).symm) measurableSet_Iic
 have:=h2.union h1;rwa[Iic_union_Ioi,integrableOn_univ]at this
lemma dg(ξ:ℝ):𝓕 (fun x:ℝ=>((Â (-|x|):ℝ):ℂ)) ξ=((2/(1+(2*Ò*ξ)^2):ℝ):ℂ):=by
 rw[dM];set g:ℝ→ℂ:=fun v=>Æ (↑(-2*Ò*v*ξ)*Ã)•(fun x:ℝ=>((Â (-|x|):ℝ):ℂ)) v with hg;have p5:Ű g:=by
  refine b1.norm.mono' ?_ (ò fun v=>?_);·exact(Continuous.smul (by fun_prop:ň fun v:ℝ=>Æ (↑(-2*Ò*v*ξ)*Ã)) eU).aestronglyMeasurable
  ·simp only[hg,aJ,õ];rw[ì,Ŕ]
 rw[←integral_add_compl (measurableSet_Ioi (a:=(0:ℝ))) p5,compl_Ioi];set c:ℝ:=2*Ò*ξ with hc;have e1:∫v in Ioi (0:ℝ),g v=∫v in Ioi (0:ℝ),Æ ((-1-c*I)*v):=by refine setIntegral_congr_fun measurableSet_Ioi fun v hv=>?_;simp only[hg,aJ,fE v hv,←Ę];congr 1;rw[hc];push_cast;ring
 have e2:∫v in Iic (0:ℝ),g v=∫v in Iic (0:ℝ),Æ ((1-c*I)*v):=by refine setIntegral_congr_fun measurableSet_Iic fun v hv=>?_;simp only[hg,aJ,fF v hv,←Ę];congr 1;rw[hc];push_cast;ring
 rw[e1,e2,integral_exp_mul_complex_Ioi (by simp) 0,integral_exp_mul_complex_Iic (by simp) 0];have h1:=e' c;have h2:=e_ c;have h3:(-1:ℂ)-c*I≠0:=by intro h;apply h1;linear_combination-h
 have lW:((1+c^2:ℝ):ℂ)≠0:=by exact_mod_cast(by positivity:(1+c^2:ℝ)≠0)
 have w8:(1:ℂ)+(c:ℂ)^2≠0:=by exact_mod_cast lW
 have yL:((2/(1+c^2):ℝ):ℂ)=2/(1+(c:ℂ)^2):=by push_cast;ring
 rw[yL];simp only[Complex.ofReal_zero,dE,Complex.exp_zero];field_simp;linear_combination(-2*(c:ℂ)^2)*Complex.I_sq
lemma bN:Ű (𝓕 (fun x:ℝ=>((Â (-|x|):ℝ):ℂ))):=by
 have h:Ű fun ξ:ℝ=>((2*(1+(2*Ò*ξ)^2)⁻¹:ℝ):ℂ):=by have:=(integrable_inv_one_add_sq.comp_mul_left' (by positivity:(2*Ò)≠0));exact(this.const_mul 2).ofReal
 refine h.congr (ò fun ξ=>?_);rw[dg];push_cast;ring
lemma dB(x:ℝ):∫t:ℝ,Æ (↑(t*x)*I)*((1+t^2:ℝ):ℂ)⁻¹=Ò*Â (-|x|):=by
 have dU:=congrFun (Continuous.fourierInv_fourier_eq eU b1 bN) x;rw[Real.fourierInv_eq_fourier_neg,dM]at dU;simp only[dg,aJ]at dU;set G:ℝ→ℂ:=fun t=>Æ (↑(t*x)*I)*((1+t^2:ℝ):ℂ)⁻¹with hG;have Ŭ:(fun v:ℝ=>Æ (↑(-2*Ò*v*-x)*I)*((2/(1+(2*Ò*v)^2):ℝ):ℂ))=fun v=>2*G (2*Ò*v):=by funext v;simp only[hG];push_cast;ring_nf
 rw[Ŭ,ê,Measure.integral_comp_mul_left G (2*Ò)]at dU;have x7:0<Ò:=Real.pi_pos;rw[ħ (inv_pos.2 (by positivity:(0:ℝ)<2*Ò))]at dU;rw[Complex.real_smul]at dU;have bJ:((2*Ò)⁻¹:ℝ)≠0:=by positivity
 have:(2:ℂ)*(((2*Ò)⁻¹:ℝ):ℂ)=((Ò:ℝ):ℂ)⁻¹:=by push_cast;field_simp
 calc∫t,G t=(Ò:ℂ)*(2*((((2*Ò)⁻¹:ℝ):ℂ)*∫t,G t)):=by rw[←ϯ,←ϯ,ϯ (Ò:ℂ),this,mul_inv_cancel₀ (by exact_mod_cast x7.ne'),Ŕ]
 _=_:=by rw[dU]
end
section
open MeasureTheory Set Complex Finset
open scoped FourierTransform
lemma bs(T x:ℝ)(hT:0<T):∫t:ℝ,Æ (↑(t*x)*I)*((1+(t/T)^2:ℝ):ℂ)⁻¹=(T:ℂ)*Ò*Â (-(T*|x|)):=by
 have Ŭ:=Measure.integral_comp_mul_left (fun u:ℝ=>Æ (↑(u*(T*x))*I)*((1+u^2:ℝ):ℂ)⁻¹) T⁻¹;have kT:(fun t:ℝ=>Æ (↑(T⁻¹*t*(T*x))*I)*((1+(T⁻¹*t)^2:ℝ):ℂ)⁻¹)=fun t:ℝ=>Æ (↑(t*x)*I)*((1+(t/T)^2:ℝ):ℂ)⁻¹:=by
  funext t;have h1:T⁻¹*t*(T*x)=t*x:=by field_simp
  have h2:T⁻¹*t=t/T:=by ring
  rw[h1,h2]
 rw[kT]at Ŭ;rw[Ŭ,inv_inv,ħ hT,dB (T*x),ζ,ħ hT,Complex.real_smul];push_cast;ring
lemma ŝ(m:ℕ)(hm:0< m)(t:ℝ):(m:ℂ)^(-(1+Ã*t))=(m:ℂ)⁻¹*Æ (↑(-(t*À m))*I):=by
 have dy:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
 have wR:(0:ℝ)< m:=by exact_mod_cast hm
 rw[ā dy,←Ĳ,←Τ wR.le];have he:(À m:ℂ)*-(1+Ã*t)=(-(À m:ℝ):ℂ)+↑(-(t*À m))*I:=by push_cast;ring
 rw[he,Ę,←Complex.ofReal_neg,←bA,ι,û wR,Complex.ofReal_inv]
lemma eM(α:ℝ)(n8:0<α)(N:ℕ):∑k∈Ý N,Â (-(α*k))≤1+1/α:=by
 have oc:0≤Â (-α):=(Ñ _).le;have kY:Â (-α)<1:=by rw[Real.exp_lt_one_iff];linarith
 have ci:∀k∈Ý N,Â (-(α*k))=(Â (-α))^k:=by intro k _;rw[←Ń];congr 1;ring
 rw[Ç rfl ci,geom_sum_eq kY.ne];have gd:(Â (-α))^N-1≥-1:=by have:0≤(Â (-α))^N:=pow_nonneg oc N;linarith
 have s1:0<1-Â (-α):=by linarith
 have bK:((Â (-α))^N-1)/(Â (-α)-1)≤1/(1-Â (-α)):=by
  have am:((Â (-α))^N-1)/(Â (-α)-1)=(1-(Â (-α))^N)/(1-Â (-α)):=by rw[←neg_div_neg_eq];congr 1<;>ring
  rw[am];have:0≤(Â (-α))^N:=pow_nonneg oc N;gcongr;linarith
 refine bK.trans ?_;have er:1+α≤Â α:=by linarith[Ï α]
 have dU:Â (-α)≤1/(1+α):=by rw[ι,one_div];exact inv_anti₀ (by positivity) er
 have tY:α/(1+α)≤1-Â (-α):=by
  have:1-1/(1+α)=α/(1+α):=by field_simp;ring
  linarith
 calc 1/(1-Â (-α))≤1/(α/(1+α)):=Ü (by positivity) tY
 _=1+1/α:=by field_simp;ring
lemma dA(I:ù ℕ)(m:ℕ)(α:ℝ)(n8:0<α):∑n∈I,Â (-(α*|(n:ℝ)-m|))≤2*(1+1/α):=by
 set I1:=I.filter (fun n=>m≤n);set I2:=I.filter (fun n=>n< m);have aa:ρ I1 I2:=Φ.2 fun _ _ h1 h2=>not_lt.2 h1 h2;have cE:I=I1∪I2:=by
  ext n;simp only[I1,I2,ģ,Å];constructor;·intro hn;rcases le_or_gt m n with h|h;exact Or.inl ⟨hn,h⟩;exact Or.inr ⟨hn,h⟩
  ·rintro(⟨hn,_⟩|⟨hn,_⟩)<;>exact hn
 rw[cE,ĭ aa];set N:=(I.sup id)+m+1;have h1:∑n∈I1,Â (-(α*|(n:ℝ)-m|))≤∑k∈Ý N,Â (-(α*k)):=by
  refine Ö ?_ (Î (s:=I1.image (fun n:ℕ=>n-m)) (t:=Ý N) (f:=fun k:ℕ=>Â (-(α*(k:ℝ)))) ?_ (fun _ _ _=>(Ñ _).le))
  ·rw[ŭ]
   ·refine le_of_eq (Ç rfl fun n hn=>?_);have pF:m≤n:=(Å.1 hn).2;have vc:(m:ℝ)≤n:=by exact_mod_cast pF
    rw[Ĭ (aC.2 vc),ņ pF]
   ·intro a ha b hb bM;dsimp only at bM;have vS:m≤a:=(Å.1 ha).2;have vP:m≤b:=(Å.1 hb).2;omega
  ·intro k hk;rcases ď.1 hk with⟨n,hn,rfl⟩;rw[ė];have wO:n∈I:=(Å.1 hn).1;have bK:n≤I.sup id:=Finset.le_sup (f:=id) wO;omega
 have h2:∑n∈I2,Â (-(α*|(n:ℝ)-m|))≤∑k∈Ý N,Â (-(α*k)):=by
  refine Ö ?_ (Î (s:=I2.image (fun n:ℕ=>m-n)) (t:=Ý N) (f:=fun k:ℕ=>Â (-(α*(k:ℝ)))) ?_ (fun _ _ _=>(Ñ _).le))
  ·rw[ŭ]
   ·refine le_of_eq (Ç rfl fun n hn=>?_);have oh:n< m:=(Å.1 hn).2;have u5:(n:ℝ)≤ m:=by exact_mod_cast oh.le
    rw[ϱ,Ĭ (aC.2 u5),ņ oh.le]
   ·intro a ha b hb bM;dsimp only at bM;have vS:a< m:=(Å.1 ha).2;have vP:b< m:=(Å.1 hb).2;omega
  ·intro k hk;rcases ď.1 hk with⟨n,hn,rfl⟩;rw[ė];omega
 linarith[eM α n8 N]
lemma eW{A B:ℝ}(hA:0<A)(hB:0<B){m n:ℕ}(km:A≤ m)(pM:(m:ℝ)≤B)(oi:A≤n)(ri:(n:ℝ)≤B):|(n:ℝ)-m|/B≤|À n-À m|:=by
 wlog pF:(m:ℝ)≤n generalizing m n;·push_neg at pF;have:=this oi ri km pM pF.le;rwa[ϱ (m:ℝ) n,ϱ (À m) (À n)]at this
 rw[Ĭ (aC.2 pF)];have dy:(0:ℝ)< m:=by linarith
 have eD:(0:ℝ)<n:=by linarith
 have bW:À m≤À n:=Ì dy pF;rw[Ĭ (aC.2 bW)];have h1:((n:ℝ)-m)/(n:ℝ)≤À ((n:ℝ)/m):=by
  have dU:=Õ (show 0<(m:ℝ)/n by positivity);have u6:-À ((m:ℝ)/n)=À ((n:ℝ)/m):=by rw[ý dy.ne' eD.ne',ý eD.ne' dy.ne'];ring
  have Ŭ:1-(m:ℝ)/n=((n:ℝ)-m)/n:=by field_simp
  linarith
 rw[ý eD.ne' dy.ne']at h1;calc((n:ℝ)-m)/B≤((n:ℝ)-m)/(n:ℝ):=by gcongr
 _≤À n-À m:=h1
lemma cC(J:ù ℕ)(A B T:ℝ)(hA:0<A)(hB:0<B)(hT:0<T)(hI:∀m∈J,A≤(m:ℝ)∧(m:ℝ)≤B)(c:ℕ→ℂ):∫t in(-T)..T,‖∑n∈J,c n*(n:ℂ)^(-(1+Ã*t))‖^2≤16*(T+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by
 have mm:∀m∈J,0< m:=fun m hm=>by have:(0:ℝ)< m:=ç hA (hI m hm).1;exact_mod_cast this
 set D:ℝ→ℂ:=fun t=>∑n∈J,c n*(n:ℂ)^(-(1+Ã*t))with xm;set w:ℝ→ℝ:=fun t=>(1+(t/T)^2)⁻¹with ky;have dH:∀t,0≤w t:=fun t=>by positivity
 have rE:∀t∈Set.Ioc (-T) T,(1:ℝ)/2≤w t:=by
  intro t ht;have uC:(t/T)^2≤1:=by
   have:|t/T|≤1:=by rw[cu,ħ hT,Ņ hT,Ο];exact⟨ht.1.le,ht.2⟩
   nlinarith only[sq_abs (t/T),Ϭ (t/T),this]
  rw[ky,one_div];exact inv_anti₀ (by positivity) (by linarith)
 have jv:ň D:=by apply Ż;intro m hm;apply Ϯ İ;have:(fun t:ℝ=>(m:ℂ)^(-(1+Ã*t)))=fun t=>(m:ℂ)⁻¹*Æ (↑(-(t*À m))*Ã):=funext (ŝ m (mm m hm));rw[this];fun_prop
 set ws:ℝ:=∑n∈J,‖c n‖/(n:ℝ);have tK:∀t:ℝ,‖D t‖≤ws:=fun t=>by
  calc‖D t‖≤∑n∈J,‖c n*(n:ℂ)^(-(1+Ã*t))‖:=ą _ _
  _=ws:=by refine Ç rfl fun n hn=>?_;rw[ŝ n (mm n hn),õ,õ,ì,ġ,norm_inv,é,Œ]
 have mX:ň w:=Continuous.inv₀ (İ.add ((continuous_id.div_const T).pow 2)) (fun t=>by positivity);have kz:Ű w:=by simpa[ky,div_eq_inv_mul]using integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hT.ne')
 have iQ:Ű (fun t=>w t*‖D t‖^2):=by refine(kz.const_mul (ws^2)).mono' ((mX.mul (jv.norm.pow 2)).aestronglyMeasurable) (ò fun t=>?_);rw[Ġ (Ů (dH t) (Ć _)),ţ (w t)];exact Ú (ã (ē _) (tK t) 2) (dH t)
 have hV:∫t in(-T)..T,‖D t‖^2≤2*∫t:ℝ,w t*‖D t‖^2:=by
  rw[ő (by linarith)];have h1:∫t in Set.Ioc (-T) T,‖D t‖^2≤∫t in Set.Ioc (-T) T,2*(w t*‖D t‖^2):=by refine į ((jv.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) ((iQ.const_mul 2).integrableOn) measurableSet_Ioc fun t ht=>?_;have:=rE t ht;nlinarith only[Ć ‖D t‖,this]
  rw[ê]at h1;refine h1.trans (É ?_ (by norm_num));exact setIntegral_le_integral iQ (ò fun t=>Ů (dH t) (Ć _))
 have jc:((∫t:ℝ,w t*‖D t‖^2:ℝ):ℂ)=∑m∈J,∑n∈J,(c m*(m:ℂ)⁻¹*(î ℂ (c n)*(n:ℂ)⁻¹))*((T:ℂ)*Ò*Â (-(T*|À n-À m|))):=by
  have u4:((∫t:ℝ,w t*‖D t‖^2:ℝ):ℂ)=∫t:ℝ,((w t*‖D t‖^2:ℝ):ℂ):=(integral_ofReal (f:=fun t=>w t*‖D t‖^2)).symm;rw[u4];have g8:∀t:ℝ,((w t*‖D t‖^2:ℝ):ℂ)=∑m∈J,∑n∈J,(c m*(m:ℂ)⁻¹*(î ℂ (c n)*(n:ℂ)⁻¹))*(Æ (↑(t*(À n-À m))*Ã)*((1+(t/T)^2:ℝ):ℂ)⁻¹):=by
   intro t;have tJ:D t=∑m∈J,(c m*(m:ℂ)⁻¹)*Æ (↑(-(t*À m))*Ã):=by refine Ç rfl fun m hm=>?_;rw[ŝ m (mm m hm)];ring
   have cj:((‖D t‖^2:ℝ):ℂ)=D t*î ℂ (D t):=by rw[Complex.mul_conj,bU,d_]
   rw[d',cj,tJ,map_sum,ć,Ð];refine Ç rfl fun m _=>?_;rw[Ð,Ð];refine Ç rfl fun n _=>?_;rw[ϰ,ϰ,map_inv₀,Š,←aH];have l2:î ℂ (↑(-(t*À n))*Ã)=↑(t*À n)*Ã:=by rw[ϰ,ŉ,bB];push_cast;ring
   rw[l2];have lM:Æ (↑(-(t*À m))*Ã)*Æ (↑(t*À n)*Ã)=Æ (↑(t*(À n-À m))*Ã):=by rw[←Ę];congr 1;push_cast;ring
   have xT:(w t:ℂ)=((1+(t/T)^2:ℝ):ℂ)⁻¹:=by simp[ky]
   rw[xT];calc((1+(t/T)^2:ℝ):ℂ)⁻¹*(c m*(m:ℂ)⁻¹*Æ (↑(-(t*À m))*Ã)*(î ℂ (c n)*(n:ℂ)⁻¹*Æ (↑(t*À n)*Ã)))=(c m*(m:ℂ)⁻¹*(î ℂ (c n)*(n:ℂ)⁻¹))*((Æ (↑(-(t*À m))*Ã)*Æ (↑(t*À n)*Ã))*((1+(t/T)^2:ℝ):ℂ)⁻¹):=by ring
   _=_:=by rw[lM]
  simp_rw[g8];have dq:∀m∈J,∀n∈J,Ű (fun t:ℝ=>(c m*(m:ℂ)⁻¹*(î ℂ (c n)*(n:ℂ)⁻¹))*(Æ (↑(t*(À n-À m))*Ã)*((1+(t/T)^2:ℝ):ℂ)⁻¹)):=by
   intro m _ n _;refine Integrable.const_mul ?_ _;have w_:ň (fun t:ℝ=>Æ (↑(t*(À n-À m))*Ã)):=by fun_prop
   have jY:ň (fun t:ℝ=>((1+(t/T)^2:ℝ):ℂ)⁻¹):=Continuous.inv₀ (Complex.continuous_ofReal.comp (İ.add ((continuous_id.div_const T).pow 2))) (fun t=>by exact_mod_cast(by positivity:(1+(t/T)^2:ℝ)≠0));refine kz.mono' ?_ (ò fun t=>?_);·exact(w_.mul jY).aestronglyMeasurable
   ·rw[õ,ì,Ŕ,norm_inv,Č,Ġ (by positivity)]
  rw[Ϟ J fun m hm=>integrable_finset_sum J (dq m hm)];refine Ç rfl fun m hm=>?_;rw[Ϟ J (dq m hm)];refine Ç rfl fun n hn=>?_;rw[ê,bs T (À n-À m) hT]
 have ff:∫t:ℝ,w t*‖D t‖^2≤Ò*T*∑m∈J,(‖c m‖^2/(m:ℝ)^2)*(2*(1+B/T)):=by
  have h_:0≤∫t:ℝ,w t*‖D t‖^2:=al fun t=>Ů (dH t) (Ć _);have eC:∫t:ℝ,w t*‖D t‖^2≤Ò*T*∑m∈J,∑n∈J,((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Â (-(T/B*|(n:ℝ)-m|)):=by
   calc∫t:ℝ,w t*‖D t‖^2=‖((∫t:ℝ,w t*‖D t‖^2:ℝ):ℂ)‖:=by rw[Č,Ġ h_]
   _≤∑m∈J,∑n∈J,‖(c m*(m:ℂ)⁻¹*(î ℂ (c n)*(n:ℂ)⁻¹))*((T:ℂ)*Ò*Â (-(T*|À n-À m|)))‖:=by rw[jc];exact(ą _ _).trans (Ê fun m _=>ą _ _)
   _≤∑m∈J,∑n∈J,Ò*T*(((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Â (-(T/B*|(n:ℝ)-m|))):=by
    refine Ê fun m hm=>Ê fun n hn=>?_;obtain⟨km,pM⟩:=hI m hm;obtain⟨oi,ri⟩:=hI n hn;rw[õ,õ,õ,õ,õ,õ,ϊ,norm_inv,norm_inv,é,é,Č,Č,Č,Ġ hT.le,Ġ Real.pi_pos.le,Ġ (Ñ _).le];have xa:‖c m‖*(m:ℝ)⁻¹*(‖c n‖*(n:ℝ)⁻¹)≤(‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2:=by
     have cH:0≤(‖c m‖/(m:ℝ)-‖c n‖/(n:ℝ))^2:=Ć _;have lQ:‖c m‖*(m:ℝ)⁻¹*(‖c n‖*(n:ℝ)⁻¹)=(‖c m‖/(m:ℝ))*(‖c n‖/(n:ℝ)):=by ring
     have sU:‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2=(‖c m‖/(m:ℝ))^2+(‖c n‖/(n:ℝ))^2:=by ring
     rw[lQ,sU];nlinarith
    have uh:Â (-(T*|À n-À m|))≤Â (-(T/B*|(n:ℝ)-m|)):=by
     apply ö.2;have yl:=eW hA hB km pM oi ri;have:T/B*|(n:ℝ)-m|=T*(|(n:ℝ)-m|/B):=by ring
     rw[this];nlinarith only[hT,yl]
    calc‖c m‖*(m:ℝ)⁻¹*(‖c n‖*(n:ℝ)⁻¹)*(T*Ò*Â (-(T*|À n-À m|)))≤((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*(T*Ò*Â (-(T/B*|(n:ℝ)-m|))):=by gcongr
    _=Ò*T*(((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Â (-(T/B*|(n:ℝ)-m|))):=by ring
   _=Ò*T*∑m∈J,∑n∈J,((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Â (-(T/B*|(n:ℝ)-m|)):=by simp_rw[←Ð]
  refine eC.trans (É ?_ (by positivity));have rQ:∑m∈J,∑n∈J,((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Â (-(T/B*|(n:ℝ)-m|))=∑m∈J,(‖c m‖^2/(m:ℝ)^2)*∑n∈J,Â (-(T/B*|(n:ℝ)-m|)):=by
   have uF:∀m∈J,∀n∈J,((‖c m‖^2/(m:ℝ)^2+‖c n‖^2/(n:ℝ)^2)/2)*Â (-(T/B*|(n:ℝ)-m|))=(1/2)*(‖c m‖^2/(m:ℝ)^2*Â (-(T/B*|(n:ℝ)-m|)))+(1/2)*(‖c n‖^2/(n:ℝ)^2*Â (-(T/B*|(m:ℝ)-n|))):=by intro m _ n _;rw[ϱ (m:ℝ) n];ring
   rw[Ç rfl fun m hm=>Ç rfl fun n hn=>uF m hm n hn];simp_rw[ċ];rw[ÿ (s:=J) (t:=J) (f:=fun m n=>(1/2)*(‖c n‖^2/(n:ℝ)^2*Â (-(T/B*|(m:ℝ)-n|))))];simp_rw[←Ð];ring
  rw[rQ];refine Ê fun m _=>É ?_ (by positivity);have h1:=dA J m (T/B) (by positivity);have h2:1/(T/B)=B/T:=by field_simp
  rwa[h2]at h1
 have x6:Ò≤4:=by have:=Real.pi_lt_four;linarith only[this]
 have iS:0≤∑n∈J,‖c n‖^2/(n:ℝ)^2:=ô fun _ _=>by positivity
 calc∫t in(-T)..T,‖D t‖^2≤2*(Ò*T*∑m∈J,(‖c m‖^2/(m:ℝ)^2)*(2*(1+B/T))):=hV.trans (É ff (by norm_num))
 _=4*Ò*(T+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by rw[←ć];field_simp;ring
 _≤4*4*(T+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by gcongr
 _=16*(T+B)*∑n∈J,‖c n‖^2/(n:ℝ)^2:=by ring
lemma ϓ{u:ℝ}(wy:0≤u)(xW:u≤1):Â u-1≤2*u:=by have:=Real.exp_bound (x:=u) (n:=2) (by rw[Ĭ wy];exact xW) (by norm_num);simp only[Ċ,Finset.sum_range_zero,ð,pow_zero,pow_one,dp,div_one,zero_add]at this;have qm:=Ο.1 this;nlinarith[Ĭ wy]
lemma dv(a b c:ℂ):‖a+b+c‖^2≤3*‖a‖^2+3*‖b‖^2+3*‖c‖^2:=by have h1:‖a+b+c‖≤‖a‖+‖b‖+‖c‖:=(aK _ _).trans (by linarith[aK a b]);have h0:0≤‖a+b+c‖:=ē _;nlinarith only[Ć (‖a‖-‖b‖),Ć (‖b‖-‖c‖),Ć (‖c‖-‖a‖),h1,h0]
lemma eN(p m:ℕ)(hp:0<p)(hm:0< m)(t:ℝ):((p*m:ℕ):ℂ)^(-(1+Ã*t))=(p:ℂ)^(-(1+Ã*t))*(m:ℂ)^(-(1+Ã*t)):=by
 rw[ŝ (p*m) (Nat.mul_pos hp hm) t,ŝ p hp t,ŝ m hm t];have fY:(0:ℝ)<p:=by exact_mod_cast hp
 have dy:(0:ℝ)< m:=by exact_mod_cast hm
 rw[bT,bT,c0 fY.ne' dy.ne',mul_inv];have he:Æ (↑(-(t*(À p+À m)))*I)=Æ (↑(-(t*À p))*I)*Æ (↑(-(t*À m))*I):=by rw[←Ę];congr 1;push_cast;ring
 rw[he];ring
end
section
open MeasureTheory Set Complex Finset
open scoped FourierTransform Classical
lemma Ϲ(A M:ℕ)(hA:1≤A):∑k∈Á A M,(1:ℝ)/(k:ℝ)^2≤2/(A:ℝ):=by
 by_cases zo:A≤M
 ·by_cases wm:A=1
  ·subst wm;have ϐ:Á 1 M=insert 1 (Á 2 M):=by ext k;simp only[Ä,à];omega
   rw[ϐ,è (by simp)];have h2:∑k∈Á 2 M,(1:ℝ)/(k:ℝ)^2≤1:=by exact cT (Á 2 M) fun j hj=>(Ä.1 hj).1
   rw[show(1:ℝ)/((1:ℕ):ℝ)^2=1 by norm_num,show(2:ℝ)/((1:ℕ):ℝ)=2 by norm_num];linarith
  ·have xs:2≤A:=by omega
   have jL:∑k∈Á A M,(1:ℝ)/(k:ℝ)^2≤1/((A-1:ℕ):ℝ)-1/(M:ℝ):=by
    calc
    ∑k∈Á A M,(1:ℝ)/(k:ℝ)^2≤∑k∈Á A M,(1/((k-1:ℕ):ℝ)-1/(k:ℝ)):=by
     refine Ê fun k hk=>?_;rw[Ä]at hk;have ij:2≤k:=Ö xs hk.1;have gg:(0:ℝ)<(k-1:ℕ):=by exact_mod_cast(by omega:0<k-1)
     have ou:(0:ℝ)<k:=by exact_mod_cast(by omega:0<k)
     have ga:(1:ℝ)/((k-1:ℕ):ℝ)-1/(k:ℝ)=1/(((k-1:ℕ):ℝ)*(k:ℝ)):=by
      have h1:((k-1:ℕ):ℝ)+1=(k:ℝ):=by exact_mod_cast ak (by omega:1≤k)
      field_simp;linarith only[h1]
     rw[ga];refine Ü (by positivity) ?_;have bK:((k-1:ℕ):ℝ)≤(k:ℝ):=by exact_mod_cast a5 k 1
     nlinarith only[bK]
    _=1/((A-1:ℕ):ℝ)-1/(M:ℝ):=by
     induction M,zo using ş with
     |base=>simp
     |succ m hm ih=>
      have cq:Á A (m+1)=insert (m+1) (Á A m):=by ext x;simp only[Ä,à];omega
      rw[cq,è (by simp),ih,Ī];ring
   have h1:(A:ℝ)/2≤((A-1:ℕ):ℝ):=by
    have zp:(2:ℝ)≤A:=by exact_mod_cast xs
    have Ŭ:((A-1:ℕ):ℝ)=(A:ℝ)-1:=by rw[ņ (by omega:1≤A),dp]
    linarith
   have xi:(0:ℝ)≤1/(M:ℝ):=by positivity
   calc∑k∈Á A M,(1:ℝ)/(k:ℝ)^2≤1/((A-1:ℕ):ℝ):=by linarith
   _≤1/((A:ℝ)/2):=Ü (by positivity) h1
   _=2/(A:ℝ):=by ring
 ·have:Á A M=∅:=ř (by omega);rw[this,Ď];positivity
lemma b3(X:ℝ)(hX:1≤X)(N L:ℕ)(hL:1≤L):∑n∈(Á ⌈X⌉₊ N).filter (fun n=>L∣n),(1:ℝ)/(n:ℝ)^2≤2/(X*(L:ℝ)):=by
 have eS:0<X:=by linarith
 have wf:(0:ℝ)<L:=by exact_mod_cast hL
 set A:=max 1 ⌈X/(L:ℝ)⌉₊;have Ŭ:(Á ⌈X⌉₊ N).filter (fun n=>L∣n)⊆(Á A (N/L)).image (fun k=>L*k):=by
  intro n hn;rw[Å,Ä]at hn;rcases hn.2 with⟨k,rfl⟩;refine ď.2 ⟨k,Ä.2 ⟨?_,?_⟩,rfl⟩
  ·apply max_le;·have se:0<L*k:=ç (Ĵ.2 eS) hn.1.1;exact Nat.pos_of_mul_pos_left se
   ·apply ğ.2;rw[Ā wf];have:X≤((L*k:ℕ):ℝ):=ğ.1 hn.1.1;push_cast at this;linarith
  ·exact(Ĺ hL).2 (by linarith[hn.1.2])
 calc∑n∈(Á ⌈X⌉₊ N).filter (fun n=>L∣n),(1:ℝ)/(n:ℝ)^2≤∑n∈(Á A (N/L)).image (fun k=>L*k),(1:ℝ)/(n:ℝ)^2:=Î Ŭ fun _ _ _=>by positivity
 _=∑k∈Á A (N/L),(1:ℝ)/((L*k:ℕ):ℝ)^2:=by rw[ŭ (fun a _ b _ bM=>aD (by omega:L≠0) bM)]
 _=(1/(L:ℝ)^2)*∑k∈Á A (N/L),(1:ℝ)/(k:ℝ)^2:=by rw[Ð];refine Ç rfl fun k _=>by push_cast;ring
 _≤(1/(L:ℝ)^2)*(2/(A:ℝ)):=by gcongr;exact Ϲ A (N/L) (ä _ _)
 _≤2/(X*(L:ℝ)):=by
  have xq:X/(L:ℝ)≤(A:ℝ):=by
   have:(⌈X/(L:ℝ)⌉₊:ℝ)≤(A:ℝ):=by exact_mod_cast ß 1 ⌈X/(L:ℝ)⌉₊
   exact Ö (ŕ _) this
  have ea:(0:ℝ)<A:=by exact_mod_cast(ç Nat.zero_lt_one (ä 1 _))
  have eZ:2/(A:ℝ)≤2/(X/(L:ℝ)):=by gcongr
  calc(1/(L:ℝ)^2)*(2/(A:ℝ))≤(1/(L:ℝ)^2)*(2/(X/(L:ℝ))):=by gcongr
  _=2/(X*(L:ℝ)):=by field_simp
end
section
open Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius Classical
section
open MeasureTheory Set Complex
open scoped FourierTransform
lemma cV(œ:ù ℕ)(hP:∀q∈œ,q.Prime){p m:ℕ}(hp:p∈œ)(k9:¬p∣m):(œ.filter (fun q=>q∣p*m)).card=(œ.filter (fun q=>q∣m)).card+1:=by
 have am:œ.filter (fun q=>q∣p*m)=insert p (œ.filter (fun q=>q∣m)):=by
  ext q;simp only[Å,à];constructor
  ·rintro⟨hq,cK⟩;have g7:=hP q hq;rcases g7.dvd_mul.1 cK with uT|ps;·left;exact(Ŵ g7 (hP p hp)).1 uT
   ·right;exact⟨hq,ps⟩
  ·rintro(rfl|⟨hq,ps⟩);·exact⟨hp,bC _ m⟩
   ·exact⟨hq,bR ps p⟩
 rw[am,Finset.card_insert_of_notMem (by simp[k9])]
set_option maxHeartbeats 1600000 in lemma b4{X T P Q H:ℝ}(hX:10≤X)(hT:1≤T)(hP:2≤P)(jr:P≤Q)(hH:2≤H)(za:H≤X)(S0:Set ℕ)(jn:∀p m:ℕ,p.Prime→P≤(p:ℝ)→(p:ℝ)≤Q→(p*m∈S0↔m∈S0))(f:ℕ→ℂ)(kn:∀m n,f (m*n)=f m*f n)(eG:∀n,‖f n‖≤1)(U:Set ℝ)(b0:Ŷ U)(Β:U⊆ś (-T) T):let œ:=(Á ⌈P⌉₊ ⌊Q⌋₊).filter Ó;let om:=fun m=>(œ.filter (fun p=>p∣m)).card;let I:=Á ⌊H*À P⌋₊ ⌊H*À Q⌋₊;let S_hasP:Set ℕ:={n|n∈S0∧∃p∈œ,p∣n};∫t in U,‖∑n∈Á ⌈X⌉₊ ⌊2*X⌋₊,S_hasP.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2≤(3*(I.card:ℝ)*∑v∈I,∫t in U,‖(∑p∈œ.filter (fun p:ℕ=>⌊H*À (p:ℝ)⌋₊=v),f p*(p:ℂ)^(-(1+Ã*t)))*(∑m∈Á ⌈X*Â (-(v:ℝ)/H)⌉₊ ⌊2*X*Â (-(v:ℝ)/H)⌋₊,(S0.indicator f m/((om m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t)))‖^2)+3000*(T/X+1)*(1/P+1/H):=by
 classical
  intro œ om I S_hasP;have eS:0<X:=by linarith
  have tj:0<T:=by linarith
  have ts:0<P:=by linarith
  have uo:0<Q:=by linarith
  have mO:0<H:=by linarith
  have ĵ:∀p∈œ,p.Prime:=fun p hp=>(Å.1 hp).2;have aN:∀p∈œ,P≤(p:ℝ)∧(p:ℝ)≤Q:=fun p hp=>⟨ğ.1 (Ä.1 (Å.1 hp).1).1,(ă uo.le).1 (Ä.1 (Å.1 hp).1).2⟩;have vK:Â (1/H)≤2:=by have h1:=ϓ (by positivity:(0:ℝ)≤1/H) ((Ņ mO).2 (by linarith));have h2:1/H≤1/2:=Ü (by norm_num) hH;linarith
  let d2:ℕ→ℝ→ℂ:=fun v t=>∑p∈œ.filter (fun p:ℕ=>⌊H*À (p:ℝ)⌋₊=v),f p*(p:ℂ)^(-(1+Ã*t));let Rp:ℕ→ℝ→ℂ:=fun v t=>∑m∈Á ⌈X*Â (-(v:ℝ)/H)⌉₊ ⌊2*X*Â (-(v:ℝ)/H)⌋₊,(S0.indicator f m/((om m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t));let cM:ℝ→ℂ:=fun t=>∑v∈I,d2 v t*Rp v t;let dh:=Á ⌈X⌉₊ ⌊2*X*Â (1/H)⌋₊;let ń:=Á ⌈X⌉₊ ⌊2*X⌋₊;let cF:ℕ→ℂ:=fun n=>if n∈ń then S_hasP.indicator f n else 0;let aP:ℕ→ℂ:=fun n=>if n∈ń then∑p∈œ.filter (fun p=>p∣n),f p*S0.indicator f (n/p)/((om (n/p)+1:ℕ):ℂ)else 0;let b2:ℕ→ℂ:=fun n=>∑p∈œ.filter (fun p=>p∣n),let v:=⌊H*À (p:ℝ)⌋₊;if n/p∈Á ⌈X*Â (-(v:ℝ)/H)⌉₊ ⌊2*X*Â (-(v:ℝ)/H)⌋₊then f p*S0.indicator f (n/p)/((om (n/p)+1:ℕ):ℂ)else 0;let fH:ℝ→ℂ:=fun t=>∑n∈ń,S_hasP.indicator f n*(n:ℂ)^(-(1+Ã*t));let g6:ℝ→ℂ:=fun t=>∑n∈ń,(cF n-aP n)*(n:ℂ)^(-(1+Ã*t));let a8:ℝ→ℂ:=fun t=>∑n∈dh,(aP n-b2 n)*(n:ℂ)^(-(1+Ã*t));have mj:∀t:ℝ,cM t=∑n∈dh,b2 n*(n:ℂ)^(-(1+Ã*t)):=by
   intro t;have nf:∀p∈œ,⌊H*À (p:ℝ)⌋₊∈I:=fun p hp=>by have hr:=aN p hp;exact Ä.2 ⟨Ť (É (Ì ts hr.1) mO.le),Ť (É (Ì (by linarith) hr.2) mO.le)⟩
   have wd:cM t=∑p∈œ,let v:=⌊H*À (p:ℝ)⌋₊;∑m∈Á ⌈X*Â (-(v:ℝ)/H)⌉₊ ⌊2*X*Â (-(v:ℝ)/H)⌋₊,(f p*S0.indicator f m/((om m+1:ℕ):ℂ))*((p*m:ℕ):ℂ)^(-(1+Ã*t)):=by
    simp only[cM,d2,Rp];have a7:∀v∈I,(∑p∈œ.filter (fun p:ℕ=>⌊H*À (p:ℝ)⌋₊=v),f p*(p:ℂ)^(-(1+Ã*t)))*(∑m∈Á ⌈X*Â (-(v:ℝ)/H)⌉₊ ⌊2*X*Â (-(v:ℝ)/H)⌋₊,(S0.indicator f m/((om m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t)))=∑p∈œ.filter (fun p:ℕ=>⌊H*À (p:ℝ)⌋₊=v),∑m∈Á ⌈X*Â (-(v:ℝ)/H)⌉₊ ⌊2*X*Â (-(v:ℝ)/H)⌋₊,(f p*S0.indicator f m/((om m+1:ℕ):ℂ))*((p*m:ℕ):ℂ)^(-(1+Ã*t)):=by intro v _;rw[ć];refine Ç rfl fun p hp=>?_;rw[Ð];refine Ç rfl fun m hm=>?_;have fY:0<p:=(ĵ p (Å.1 hp).1).pos;have dy:0< m:=ç (Ĵ.2 (by positivity)) (Ä.1 hm).1;rw[eN p m fY dy t];ring
    rw[Ç rfl a7,←Finset.sum_fiberwise_of_maps_to nf];refine Ç rfl fun v _=>Ç rfl fun p hp=>?_;simp only[(Å.1 hp).2]
   rw[wd];have kJ:∀p∈œ,let v:=⌊H*À (p:ℝ)⌋₊;(∑m∈Á ⌈X*Â (-(v:ℝ)/H)⌉₊ ⌊2*X*Â (-(v:ℝ)/H)⌋₊,(f p*S0.indicator f m/((om m+1:ℕ):ℂ))*((p*m:ℕ):ℂ)^(-(1+Ã*t)))=∑n∈dh,if p∣n then(if n/p∈Á ⌈X*Â (-(v:ℝ)/H)⌉₊ ⌊2*X*Â (-(v:ℝ)/H)⌋₊then f p*S0.indicator f (n/p)/((om (n/p)+1:ℕ):ℂ)else 0)*(n:ℂ)^(-(1+Ã*t))else 0:=by
    intro p hp;dsimp only;set v:=⌊H*À (p:ℝ)⌋₊;have fY:0<p:=(ĵ p hp).pos;have kk:(0:ℝ)<(p:ℝ):=by exact_mod_cast fY
    have iY:Â ((v:ℝ)/H)≤(p:ℝ):=by
     rw[←û kk];apply ö.2;rw[Ā mO];have mM:(1:ℝ)≤(p:ℝ):=by exact_mod_cast(ĵ p hp).one_lt.le
     have:=ü (Ů mO.le (ĥ mM));linarith only[this]
    have iZ:(p:ℝ)≤Â (((v:ℝ)+1)/H):=by rw[←û kk];apply ö.2;rw[Ĥ mO];have:=(Ă (H*À (p:ℝ))).le;linarith only[this]
    set wr:=Á ⌈X*Â (-(v:ℝ)/H)⌉₊ ⌊2*X*Â (-(v:ℝ)/H)⌋₊;have sn:∀m∈wr,p*m∈dh:=by
     intro m hm;have km:X*Â (-(v:ℝ)/H)≤(m:ℝ):=ğ.1 (Ä.1 hm).1;have pM:(m:ℝ)≤2*X*Â (-(v:ℝ)/H):=(ă (by positivity)).1 (Ä.1 hm).2;refine Ä.2 ⟨ğ.2 ?_,(ă (by positivity)).2 ?_⟩
     ·push_cast;calc X=Â ((v:ℝ)/H)*(X*Â (-(v:ℝ)/H)):=by rw[show Â ((v:ℝ)/H)*(X*Â (-(v:ℝ)/H))=X*(Â ((v:ℝ)/H)*Â (-(v:ℝ)/H))by ring,←ļ];simp[neg_div]
      _≤(p:ℝ)*(m:ℝ):=Ľ iY km (by positivity) kk.le
     ·push_cast;calc(p:ℝ)*(m:ℝ)≤Â (((v:ℝ)+1)/H)*(2*X*Â (-(v:ℝ)/H)):=Ľ iZ pM (ë _) (Ñ _).le
      _=2*X*Â (1/H):=by rw[show Â (((v:ℝ)+1)/H)*(2*X*Â (-(v:ℝ)/H))=2*X*(Â (((v:ℝ)+1)/H)*Â (-(v:ℝ)/H))by ring,←ļ];congr 2;ring
    symm;rw[←ύ (Finset.image_subset_iff.2 sn)];·rw[ŭ (fun a _ b _ bM=>aD fY.ne' bM)];refine Ç rfl fun m hm=>?_;rw[ů (bC p m),Nat.mul_div_cancel_left m fY,ů hm]
    ·intro n _ fL;split_ifs with cK hm;·exfalso;apply fL;exact ď.2 ⟨n/p,hm,ĕ cK⟩
     ·simp
     ·rfl
   rw[Ç rfl kJ,ÿ];refine Ç rfl fun n _=>?_;simp only[b2,ć,ĝ];refine Ç rfl fun p _=>by split_ifs<;>simp
  have gk:∀t:ℝ,fH t=cM t+g6 t+a8 t:=by
   intro t;have oL:ń⊆dh:=Finset.Icc_subset_Icc_right (Ť (by have h1:(1:ℝ)≤Â (1/H):=υ (by positivity);nlinarith only[h1,hX]));have wg:fH t=∑n∈dh,cF n*(n:ℂ)^(-(1+Ã*t)):=by
    rw[←ύ oL];·refine Ç rfl fun n hn=>by simp[cF,hn]
    ·intro n _ fL;simp[cF,fL]
   have qU:g6 t=∑n∈dh,(cF n-aP n)*(n:ℂ)^(-(1+Ã*t)):=by exact ύ oL fun n _ fL=>by simp[cF,aP,fL]
   rw[wg,mj t,qU];simp only[a8,←ċ];refine Ç rfl fun n _=>by ring
  have nX:∫t in(-T)..T,‖g6 t‖^2≤512*(T/X+1)*(1/P):=by
   have fA:∀n∈ń,X≤(n:ℝ)∧(n:ℝ)≤2*X:=fun n hn=>⟨ğ.1 (Ä.1 hn).1,(ă (by linarith)).1 (Ä.1 hn).2⟩;have ib:=cC ń X (2*X) T eS (by linarith) tj fA (fun n=>cF n-aP n);have qh:∀n∈ń,‖cF n-aP n‖^2≤ if∃p∈œ,p^2∣n then 4 else 0:=by
    intro n hn;by_cases cH:∃p∈œ,p^2∣n
    ·rw[ů cH];have h1:‖cF n‖≤1:=by
      simp only[cF,hn,ite_true];by_cases h:n∈S_hasP;·rw[ĉ h];exact eG n
      ·rw[ó h,ϙ];exact ŵ
     have h2:‖aP n‖≤1:=by
      simp only[aP,hn,ite_true];calc‖∑p∈œ.filter (fun p=>p∣n),f p*S0.indicator f (n/p)/((om (n/p)+1:ℕ):ℂ)‖≤∑p∈œ.filter (fun p=>p∣n),‖f p*S0.indicator f (n/p)/((om (n/p)+1:ℕ):ℂ)‖:=ą _ _
      _≤∑_p∈œ.filter (fun p=>p∣n),(1:ℝ)/((om n:ℕ):ℝ):=by
       refine Ê fun p hp=>?_;have gd:‖f p*S0.indicator f (n/p)‖≤1:=by
        rw[õ];have hS1:‖S0.indicator f (n/p)‖≤1:=by
         by_cases h:n/p∈S0;·rw[ĉ h];exact eG _
         ·rw[ó h,ϙ];exact ŵ
        exact(Ľ (eG p) hS1 (ē _) ŵ).trans (by norm_num)
       have h7:om n≤om (n/p)+1:=by
        have Ŭ:œ.filter (fun q=>q∣n)⊆insert p (œ.filter (fun q=>q∣n/p)):=by
         intro q hq;rcases Å.1 hq with⟨k0,x2⟩;have cK:p∣n:=(Å.1 hp).2;have pn:q∣p*(n/p):=by rwa[ĕ cK]
         rcases(ĵ q k0).dvd_mul.1 pn with g7|po;·exact à.2 (Or.inl ((Ŵ (ĵ q k0) (ĵ p (Å.1 hp).1)).1 g7))
         ·exact Ϩ (Å.2 ⟨k0,po⟩)
        exact(ī Ŭ).trans (Finset.card_insert_le _ _)
       have gc:0<om n:=a9.2 ⟨p,hp⟩;rw[Ţ,é];calc‖f p*S0.indicator f (n/p)‖/((om (n/p)+1:ℕ):ℝ)≤1/((om (n/p)+1:ℕ):ℝ):=by gcongr
       _≤1/((om n:ℕ):ℝ):=Ü (by exact_mod_cast gc) (by exact_mod_cast h7)
      _=(om n:ℝ)*(1/(om n:ℝ)):=by rw[ø,Đ]
      _≤1:=by
       by_cases h0:om n=0;·simp[h0]
       ·have:(om n:ℝ)≠0:=by exact_mod_cast h0
        rw[cO this]
     have h3:‖cF n-aP n‖≤2:=(cY _ _).trans (by linarith);nlinarith only[ē (cF n-aP n),h3]
    ·rw[ū cH];have am:cF n=aP n:=by
      simp only[cF,aP,hn,ite_true];by_cases nv:∃p∈œ,p∣n
      ·by_cases qw:n∈S0
       ·rw[ĉ (show n∈S_hasP from⟨qw,nv⟩)];have ci:∀p∈œ.filter (fun p=>p∣n),f p*S0.indicator f (n/p)/((om (n/p)+1:ℕ):ℂ)=f n/((om n:ℕ):ℂ):=by
         intro p hp;have fX:p∈œ:=(Å.1 hp).1;have dJ:p∣n:=(Å.1 hp).2;have k9:¬p∣n/p:=by intro h2;apply cH;refine⟨p,fX,?_⟩;rcases h2 with⟨k,hk⟩;exact⟨k,by rw[←ĕ dJ,hk];ring⟩
         have v1:n/p∈S0:=(jn p (n/p) (ĵ p fX) (aN p fX).1 (aN p fX).2).1 (by rwa[ĕ dJ]);have h8:om (n/p)+1=om n:=by have:=cV œ ĵ fX k9;rw[ĕ dJ]at this;exact this.symm
         rw[ĉ v1,←kn p (n/p),ĕ dJ,h8]
        rw[Ç rfl ci,ø,Đ];have pC:((om n:ℕ):ℂ)≠0:=by rcases nv with⟨p,fX,dJ⟩;have:0<om n:=a9.2 ⟨p,Å.2 ⟨fX,dJ⟩⟩;exact_mod_cast this.ne'
        field_simp[pC];rfl
       ·rw[ó (fun h=>qw h.1)];symm;refine eb fun p hp=>?_;have fX:p∈œ:=(Å.1 hp).1;have dJ:p∣n:=(Å.1 hp).2;have sg:n/p∉S0:=fun hm=>qw ((ĕ dJ)▸(jn p (n/p) (ĵ p fX) (aN p fX).1 (aN p fX).2).2 hm);rw[ó sg,dE,zero_div]
      ·rw[ó (fun h=>nv h.2)];have cJ:œ.filter (fun p=>p∣n)=∅:=Ř.2 fun p hp cK=>nv ⟨p,hp,cK⟩;rw[cJ,Ď]
     rw[am,aY,ϙ,zero_pow two_ne_zero]
   have m1:∑n∈ń,‖cF n-aP n‖^2/(n:ℝ)^2≤16/(X*P):=by
    calc∑n∈ń,‖cF n-aP n‖^2/(n:ℝ)^2≤∑n∈ń,(if∃p∈œ,p^2∣n then(4:ℝ)else 0)/(n:ℝ)^2:=Ê fun n hn=>Ù (qh n hn) (Ć _)
    _≤∑n∈ń,∑p∈œ,if p^2∣n then(4:ℝ)/(n:ℝ)^2 else 0:=by
     refine Ê fun n _=>?_;by_cases h:∃p∈œ,p^2∣n
     ·rw[ů h];rcases h with⟨p0,fY,yI⟩;have h1:(4:ℝ)/(n:ℝ)^2=(if p0^2∣n then(4:ℝ)/(n:ℝ)^2 else 0):=by rw[ů yI]
      calc(4:ℝ)/(n:ℝ)^2=(if p0^2∣n then(4:ℝ)/(n:ℝ)^2 else 0):=h1
      _≤∑p∈œ,if p^2∣n then(4:ℝ)/(n:ℝ)^2 else 0:=Finset.single_le_sum (f:=fun p=>if p^2∣n then(4:ℝ)/(n:ℝ)^2 else 0) (fun p _=>by split_ifs<;>positivity) fY
     ·rw[ū h,zero_div];exact ô fun _ _=>by split_ifs<;>positivity
    _=4*∑p∈œ,∑n∈ń.filter (fun n=>p^2∣n),(1:ℝ)/(n:ℝ)^2:=by rw[ÿ,Ð];refine Ç rfl fun p _=>?_;rw[ĝ,Ð];refine Ç rfl fun n _=>by split_ifs<;>ring
    _≤4*∑p∈œ,2/(X*((p^2:ℕ):ℝ)):=by
     gcongr with p hp;have sa:1≤p^2:=by have:=(ĵ p hp).pos;nlinarith only[this]
     exact b3 X (by linarith) ⌊2*X⌋₊ (p^2) sa
    _=(8/X)*∑p∈œ,(1:ℝ)/(p:ℝ)^2:=by rw[Ð,Ð];refine Ç rfl fun p _=>by push_cast;ring
    _≤(8/X)*(2/P):=by
     gcongr;calc∑p∈œ,(1:ℝ)/(p:ℝ)^2≤∑k∈Á ⌈P⌉₊ ⌊Q⌋₊,(1:ℝ)/(k:ℝ)^2:=Î (ľ _ _) fun _ _ _=>by positivity
     _≤2/(⌈P⌉₊:ℝ):=Ϲ ⌈P⌉₊ ⌊Q⌋₊ (Ĵ.2 ts)
     _≤2/P:=ñ (by norm_num) ts (ŕ P)
    _=16/(X*P):=by ring
   calc∫t in(-T)..T,‖g6 t‖^2≤16*(T+2*X)*∑n∈ń,‖cF n-aP n‖^2/(n:ℝ)^2:=ib
   _≤16*(T+2*X)*(16/(X*P)):=É m1 (by positivity)
   _=256*(T/X+2)*(1/P):=by field_simp;ring
   _≤512*(T/X+1)*(1/P):=by
    have:0≤T/X:=by positivity
    have:0≤1/P:=by positivity
    nlinarith
  have ki:∫t in(-T)..T,‖a8 t‖^2≤400*(T/X+1)*(1/H):=by
   have ma:∀n∈dh,X≤(n:ℝ)∧(n:ℝ)≤4*X:=fun n hn=>⟨ğ.1 (Ä.1 hn).1,((ă (by positivity)).1 (Ä.1 hn).2).trans (by nlinarith only[vK,hX])⟩;have ib:=cC dh X (4*X) T eS (by linarith) tj ma (fun n=>aP n-b2 n);set B1:=Á ⌈X⌉₊ ⌊X*Â (1/H)⌋₊;set B2:=Á ⌈2*X⌉₊ ⌊2*X*Â (1/H)⌋₊;have gQ:∀n∈dh,‖aP n-b2 n‖^2≤ if n∈B1∪B2 then 1 else 0:=by
    intro n hn;have wN:X≤(n:ℝ):=ğ.1 (Ä.1 hn).1;by_cases hB:n∈B1∪B2
    ·rw[ů hB];have lT:‖aP n-b2 n‖≤1:=by
      have fb:∀p∈œ.filter (fun p=>p∣n),‖((if n∈ń then f p*S0.indicator f (n/p)/((om (n/p)+1:ℕ):ℂ)else 0)-(if n/p∈Á ⌈X*Â (-(⌊H*À (p:ℝ)⌋₊:ℝ)/H)⌉₊ ⌊2*X*Â (-(⌊H*À (p:ℝ)⌋₊:ℝ)/H)⌋₊then f p*S0.indicator f (n/p)/((om (n/p)+1:ℕ):ℂ)else 0))‖≤(1:ℝ)/((om n:ℕ):ℝ):=by
       intro p hp;have h9:‖f p*S0.indicator f (n/p)/((om (n/p)+1:ℕ):ℂ)‖≤(1:ℝ)/((om n:ℕ):ℝ):=by
        have gd:‖f p*S0.indicator f (n/p)‖≤1:=by
         rw[õ];have hS1:‖S0.indicator f (n/p)‖≤1:=by
          by_cases h:n/p∈S0;·rw[ĉ h];exact eG _
          ·rw[ó h,ϙ];exact ŵ
         exact(Ľ (eG p) hS1 (ē _) ŵ).trans (by norm_num)
        have h7:om n≤om (n/p)+1:=by
         have Ŭ:œ.filter (fun q=>q∣n)⊆insert p (œ.filter (fun q=>q∣n/p)):=by
          intro q hq;rcases Å.1 hq with⟨k0,x2⟩;have cK:p∣n:=(Å.1 hp).2;have pn:q∣p*(n/p):=by rwa[ĕ cK]
          rcases(ĵ q k0).dvd_mul.1 pn with g7|po;·exact à.2 (Or.inl ((Ŵ (ĵ q k0) (ĵ p (Å.1 hp).1)).1 g7))
          ·exact Ϩ (Å.2 ⟨k0,po⟩)
         exact(ī Ŭ).trans (Finset.card_insert_le _ _)
        have gc:0<om n:=a9.2 ⟨p,hp⟩;rw[Ţ,é];exact(Ù gd (by positivity)).trans (Ü (by exact_mod_cast gc) (by exact_mod_cast h7))
       split_ifs<;>simp only[aY,ϙ,zero_sub,sub_zero,norm_neg];all_goals first|positivity|exact h9
      have kV:aP n-b2 n=∑p∈œ.filter (fun p=>p∣n),((if n∈ń then f p*S0.indicator f (n/p)/((om (n/p)+1:ℕ):ℂ)else 0)-(if n/p∈Á ⌈X*Â (-(⌊H*À (p:ℝ)⌋₊:ℝ)/H)⌉₊ ⌊2*X*Â (-(⌊H*À (p:ℝ)⌋₊:ℝ)/H)⌋₊then f p*S0.indicator f (n/p)/((om (n/p)+1:ℕ):ℂ)else 0)):=by
       simp only[aP,b2];by_cases hF:n∈ń;·simp only[hF,ite_true,ú]
       ·simp only[hF,ite_false,zero_sub,zero_sub,Finset.sum_neg_distrib]
      rw[kV];calc‖∑p∈œ.filter (fun p=>p∣n),_‖≤∑p∈œ.filter (fun p=>p∣n),_:=ą _ _
      _≤∑_p∈œ.filter (fun p=>p∣n),(1:ℝ)/((om n:ℕ):ℝ):=Ê fb
      _=(om n:ℝ)*(1/(om n:ℝ)):=by rw[ø,Đ]
      _≤1:=by
       by_cases h0:om n=0;·simp[h0]
       ·have:(om n:ℝ)≠0:=by exact_mod_cast h0
        rw[cO this]
     nlinarith only[ē (aP n-b2 n),lT]
    ·rw[ū hB];have k_:X*Â (1/H)<(n:ℝ):=by by_contra bK;push_neg at bK;apply hB;exact Finset.mem_union_left _ (Ä.2 ⟨(Ä.1 hn).1,(ă (by positivity)).2 bK⟩)
     have ia:(n:ℝ)<2*X:=by by_contra w3;push_neg at w3;apply hB;exact Finset.mem_union_right _ (Ä.2 ⟨ğ.2 w3,(Ä.1 hn).2⟩)
     have t_:n∈ń:=Ä.2 ⟨(Ä.1 hn).1,(ă (by linarith)).2 ia.le⟩;have am:aP n=b2 n:=by
      simp only[aP,b2,t_,ite_true];refine Ç rfl fun p hp=>?_;have fX:p∈œ:=(Å.1 hp).1;have dJ:p∣n:=(Å.1 hp).2;have fY:0<p:=(ĵ p fX).pos;have kk:(0:ℝ)<(p:ℝ):=by exact_mod_cast fY
      set v:=⌊H*À (p:ℝ)⌋₊;have iY:Â ((v:ℝ)/H)≤(p:ℝ):=by
       rw[←û kk];apply ö.2;rw[Ā mO];have mM:(1:ℝ)≤(p:ℝ):=by exact_mod_cast(ĵ p fX).one_lt.le
       have:=ü (Ů mO.le (ĥ mM));linarith only[this]
      have iZ:(p:ℝ)≤Â (((v:ℝ)+1)/H):=by rw[←û kk];apply ö.2;rw[Ĥ mO];have:=(Ă (H*À (p:ℝ))).le;linarith only[this]
      have jd:((n/p:ℕ):ℝ)*(p:ℝ)=(n:ℝ):=by exact_mod_cast Nat.div_mul_cancel dJ
      have pK:n/p∈Á ⌈X*Â (-(v:ℝ)/H)⌉₊ ⌊2*X*Â (-(v:ℝ)/H)⌋₊:=by
       refine Ä.2 ⟨ğ.2 ?_,(ă (by positivity)).2 ?_⟩
       ·have u1:Â (-(v:ℝ)/H)*(p:ℝ)≤Â (1/H):=by
         calc Â (-(v:ℝ)/H)*(p:ℝ)≤Â (-(v:ℝ)/H)*Â (((v:ℝ)+1)/H):=by gcongr
         _=Â (1/H):=by rw[←ļ];congr 1;ring
        have:X*Â (-(v:ℝ)/H)*(p:ℝ)≤(n:ℝ):=by
         calc X*Â (-(v:ℝ)/H)*(p:ℝ)=X*(Â (-(v:ℝ)/H)*(p:ℝ)):=by ring
         _≤X*Â (1/H):=by gcongr
         _≤(n:ℝ):=k_.le
        nlinarith only[k_,jd,u1,hX]
       ·have u1:(1:ℝ)≤Â (-(v:ℝ)/H)*(p:ℝ):=by
         calc(1:ℝ)=Â (-(v:ℝ)/H)*Â ((v:ℝ)/H):=by rw[←ļ];simp[neg_div]
         _≤Â (-(v:ℝ)/H)*(p:ℝ):=by gcongr
        have:(n:ℝ)≤2*X*Â (-(v:ℝ)/H)*(p:ℝ):=by
         calc(n:ℝ)≤2*X:=ia.le
         _=2*X*1:=(ġ _).symm
         _≤2*X*(Â (-(v:ℝ)/H)*(p:ℝ)):=by gcongr
         _=2*X*Â (-(v:ℝ)/H)*(p:ℝ):=by ring
        nlinarith only[ia,jd,u1,hX]
      rw[ů pK]
     rw[am,aY,ϙ,zero_pow two_ne_zero]
   have kP:∀A:ℝ,X≤A→∑n∈Á ⌈A⌉₊ ⌊A*Â (1/H)⌋₊,(1:ℝ)/(n:ℝ)^2≤3/(H*X):=by
    intro A wl;have ea:0<A:=ç eS wl;have Ψ:((Á ⌈A⌉₊ ⌊A*Â (1/H)⌋₊).card:ℝ)≤A*(2/H)+1:=by
     have h1:(Á ⌈A⌉₊ ⌊A*Â (1/H)⌋₊).card≤⌊A*Â (1/H)⌋₊+1-⌈A⌉₊:=by rw[Ň]
     have h2:((Á ⌈A⌉₊ ⌊A*Â (1/H)⌋₊).card:ℝ)≤(⌊A*Â (1/H)⌋₊:ℝ)+1-(⌈A⌉₊:ℝ):=by
      by_cases bK:⌈A⌉₊≤⌊A*Â (1/H)⌋₊+1
      ·have nj:(Á ⌈A⌉₊ ⌊A*Â (1/H)⌋₊).card+⌈A⌉₊≤⌊A*Â (1/H)⌋₊+1:=by omega
       have hR:((Á ⌈A⌉₊ ⌊A*Â (1/H)⌋₊).card:ℝ)+(⌈A⌉₊:ℝ)≤(⌊A*Â (1/H)⌋₊:ℝ)+1:=by exact_mod_cast nj
       linarith only[hR]
      ·push_neg at bK;exfalso;have zA:(1:ℝ)≤Â (1/H):=υ (by positivity);have p7:=Ă (A*Â (1/H));have s7:⌈A⌉₊≤⌊A*Â (1/H)⌋₊+1:=ğ.2 (by push_cast;nlinarith only[zA,p7,hX,wl]);omega
     have p7:(⌊A*Â (1/H)⌋₊:ℝ)≤A*Â (1/H):=ü (by positivity);have w_:A≤(⌈A⌉₊:ℝ):=ŕ A;have er:=ϓ (by positivity:(0:ℝ)≤1/H) ((Ņ mO).2 (by linarith only[hH]));have sl:A*(Â (1/H)-1)≤A*(2*(1/H)):=É er ea.le;linarith[show A*(2*(1/H))=A*(2/H)by ring]
    calc∑n∈Á ⌈A⌉₊ ⌊A*Â (1/H)⌋₊,(1:ℝ)/(n:ℝ)^2≤∑_n∈Á ⌈A⌉₊ ⌊A*Â (1/H)⌋₊,(1:ℝ)/A^2:=by refine Ê fun n hn=>Ü (di ea) ?_;exact ã ea.le (ğ.1 (Ä.1 hn).1) 2
    _=((Á ⌈A⌉₊ ⌊A*Â (1/H)⌋₊).card:ℝ)/A^2:=by rw[ø,Đ,mul_one_div]
    _≤(A*(2/H)+1)/A^2:=by gcongr
    _=2/(H*A)+1/A^2:=by field_simp
    _≤2/(H*X)+1/(H*X):=by
     apply Ķ;·exact ñ (by norm_num) (by positivity) (by gcongr)
     ·exact ñ ŵ (by positivity) (by nlinarith only[za,wl,hX])
    _=3/(H*X):=by ring
   have jO:∑n∈dh,‖aP n-b2 n‖^2/(n:ℝ)^2≤6/(H*X):=by
    calc∑n∈dh,‖aP n-b2 n‖^2/(n:ℝ)^2≤∑n∈dh,(if n∈B1∪B2 then(1:ℝ)else 0)/(n:ℝ)^2:=Ê fun n hn=>Ù (gQ n hn) (Ć _)
    _≤∑n∈B1∪B2,(1:ℝ)/(n:ℝ)^2:=by
     have h1:∑n∈dh,(if n∈B1∪B2 then(1:ℝ)else 0)/(n:ℝ)^2=∑n∈dh.filter (fun n=>n∈B1∪B2),(1:ℝ)/(n:ℝ)^2:=by rw[ĝ];refine Ç rfl fun n _=>by split_ifs<;>simp
     rw[h1];exact Î (fun n hn=>(Å.1 hn).2) fun _ _ _=>by positivity
    _≤(∑n∈B1,(1:ℝ)/(n:ℝ)^2)+(∑n∈B2,(1:ℝ)/(n:ℝ)^2):=by
     have h:=cS (s₁:=B1) (s₂:=B2) (f:=fun n:ℕ=>(1:ℝ)/(n:ℝ)^2);have hi:0≤∑n∈B1∩B2,(1:ℝ)/(n:ℝ)^2:=ô fun _ _=>by positivity
     linarith
    _≤3/(H*X)+3/(H*X):=Ķ (kP X cc) (kP (2*X) (by linarith))
    _=6/(H*X):=by ring
   calc∫t in(-T)..T,‖a8 t‖^2≤16*(T+4*X)*∑n∈dh,‖aP n-b2 n‖^2/(n:ℝ)^2:=ib
   _≤16*(T+4*X)*(6/(H*X)):=É jO (by positivity)
   _=96*(T/X+4)*(1/H):=by field_simp;ring
   _≤400*(T/X+1)*(1/H):=by
    have:0≤T/X:=by positivity
    have:0≤1/H:=by positivity
    nlinarith
  have Ŧ:∀(J:ù ℕ)(a:ℕ→ℂ),(∀m∈J,0< m)→ň (fun t:ℝ=>∑m∈J,a m*(m:ℂ)^(-(1+Ã*t))):=by intro J a db;apply Ż;intro m hm;apply Ϯ İ;have:(fun t:ℝ=>(m:ℂ)^(-(1+Ã*t)))=fun t=>(m:ℂ)⁻¹*Æ (↑(-(t*À m))*Ã):=funext (ŝ m (db m hm));rw[this];fun_prop
  have qT:Ě (fun t=>‖fH t‖^2) U Þ:=((Ŧ ń _ fun m hm=>ç (Ĵ.2 eS) (Ä.1 hm).1).norm.pow 2).continuousOn.integrableOn_Icc.mono_set Β;have g0:Ě (fun t=>‖g6 t‖^2) (ś (-T) T) Þ:=((Ŧ ń _ fun m hm=>ç (Ĵ.2 eS) (Ä.1 hm).1).norm.pow 2).continuousOn.integrableOn_Icc;have fB:Ě (fun t=>‖a8 t‖^2) (ś (-T) T) Þ:=((Ŧ dh _ fun m hm=>ç (Ĵ.2 eS) (Ä.1 hm).1).norm.pow 2).continuousOn.integrableOn_Icc;have jp:∀v∈I,Ě (fun t=>‖d2 v t*Rp v t‖^2) U Þ:=by intro v _;have hQ:=Ŧ (œ.filter (fun p:ℕ=>⌊H*À (p:ℝ)⌋₊=v)) f fun p hp=>(ĵ p (Å.1 hp).1).pos;have hR:=Ŧ (Á ⌈X*Â (-(v:ℝ)/H)⌉₊ ⌊2*X*Â (-(v:ℝ)/H)⌋₊) (fun m=>S0.indicator f m/((om m+1:ℕ):ℂ)) fun m hm=>ç (Ĵ.2 (by positivity)) (Ä.1 hm).1;exact((hQ.mul hR).norm.pow 2).continuousOn.integrableOn_Icc.mono_set Β
  have g8:∀t:ℝ,‖fH t‖^2≤3*(I.card:ℝ)*(∑v∈I,‖d2 v t*Rp v t‖^2)+3*‖g6 t‖^2+3*‖a8 t‖^2:=by
   intro t;have h1:=dv (cM t) (g6 t) (a8 t);rw[←gk t]at h1;have uk:‖cM t‖^2≤(I.card:ℝ)*∑v∈I,‖d2 v t*Rp v t‖^2:=by have bm:‖cM t‖≤∑v∈I,‖d2 v t*Rp v t‖:=ą _ _;have cH:=ã (ē _) bm 2;have s4:=aL I (fun _=>(1:ℝ)) (fun v=>‖d2 v t*Rp v t‖);simp only[Ŕ,one_pow,ø,Đ,ġ]at s4;exact cH.trans s4
   linarith
  have eI:Ě (fun t=>3*(I.card:ℝ)*(∑v∈I,‖d2 v t*Rp v t‖^2)) U Þ:=(integrable_finset_sum I jp).const_mul _;have eK:Ě (fun t=>3*‖g6 t‖^2) U Þ:=(g0.mono_set Β).const_mul 3;have eT:Ě (fun t=>3*‖a8 t‖^2) U Þ:=(fB.mono_set Β).const_mul 3;have me:Ě (fun t=>3*(I.card:ℝ)*(∑v∈I,‖d2 v t*Rp v t‖^2)+3*‖g6 t‖^2+3*‖a8 t‖^2) U Þ:=(eI.add eK).add eT;have i9:∫t in U,‖fH t‖^2≤3*(I.card:ℝ)*(∑v∈I,∫t in U,‖d2 v t*Rp v t‖^2)+3*(∫t in U,‖g6 t‖^2)+3*(∫t in U,‖a8 t‖^2):=by
   calc∫t in U,‖fH t‖^2≤∫t in U,(3*(I.card:ℝ)*(∑v∈I,‖d2 v t*Rp v t‖^2)+3*‖g6 t‖^2+3*‖a8 t‖^2):=į qT me b0 fun t _=>g8 t
   _=(∫t in U,3*(I.card:ℝ)*(∑v∈I,‖d2 v t*Rp v t‖^2))+(∫t in U,3*‖g6 t‖^2)+(∫t in U,3*‖a8 t‖^2):=by have q3:Ű (fun t=>3*(I.card:ℝ)*(∑v∈I,‖d2 v t*Rp v t‖^2)+3*‖g6 t‖^2) (Þ.restrict U):=eI.add eK;rw[ũ q3 eT,ũ eI eK]
   _=3*(I.card:ℝ)*(∑v∈I,∫t in U,‖d2 v t*Rp v t‖^2)+3*(∫t in U,‖g6 t‖^2)+3*(∫t in U,‖a8 t‖^2):=by rw[ê,ê,ê,Ϟ I jp]
  have kh:∫t in U,‖g6 t‖^2≤∫t in(-T)..T,‖g6 t‖^2:=by rw[ő (by linarith:-T≤T),←Ő];exact Ũ g0 (ò fun _=>Ć _) (ò Β)
  have g1:∫t in U,‖a8 t‖^2≤∫t in(-T)..T,‖a8 t‖^2:=by rw[ő (by linarith:-T≤T),←Ő];exact Ũ fB (ò fun _=>Ć _) (ò Β)
  have jl:0≤T/X+1:=by positivity
  have qC:0≤1/P:=by positivity
  have b9:0≤1/H:=by positivity
  dsimp only[fH,d2,Rp,ń]at i9;have z3:∫t in U,‖g6 t‖^2≤512*(T/X+1)*(1/P):=kh.trans nX;have z2:∫t in U,‖a8 t‖^2≤400*(T/X+1)*(1/H):=g1.trans ki;have xl:3*(512*(T/X+1)*(1/P))+3*(400*(T/X+1)*(1/H))≤3000*(T/X+1)*(1/P+1/H):=by have h1:0≤(T/X+1)*(1/P):=Ů jl qC;have h2:0≤(T/X+1)*(1/H):=Ů jl b9;nlinarith only[h1,h2]
  exact i9.trans (by linarith)
set_option maxHeartbeats 2400000 in lemma c6:(∃C d1:ℝ,0<C∧∀X T:ℝ,d1≤X→1≤T→T≤X/2→let PU:=Â (À X^(9799/10000:ℝ));let QU:=Â (À X/À (À X));let HU:=À X^(201/10000:ℝ);let IU:=Á ⌊HU*À PU⌋₊ ⌊HU*À QU⌋₊;let om:=fun m=>((Á ⌈PU⌉₊ ⌊QU⌋₊).filter (fun p=>p.Prime∧p∣m)).card;∀(Ĩ:Set ℕ),(∀p m:ℕ,p.Prime→PU≤(p:ℝ)→(p:ℝ)≤QU→(p*m∈Ĩ↔m∈Ĩ))→∀f:ℕ→ℂ,f 1=1→(∀m n,f (m*n)=f m*f n)→(∀n,‖f n‖≤1)→∀U:Set ℝ,Ŷ U→U⊆ś (-T) T→∫t in U,‖∑n∈Á ⌈X⌉₊ ⌊2*X⌋₊,Ĩ.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2≤C*((HU*À X*∑v∈IU,∫t in U,‖(∑p∈(Á ⌈Max.max PU (Â ((v:ℝ)/HU))⌉₊ ⌊Min.min QU (Â (((v+1:ℕ):ℝ)/HU))⌋₊).filter Ó,f p*(p:ℂ)^(-(1+Ã*t)))*(∑m∈Á ⌈X*Â (-(v:ℝ)/HU)⌉₊ ⌊2*X*Â (-(v:ℝ)/HU)⌋₊,(Ĩ.indicator f m/((om m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t)))‖^2)+(T/X+1)*(1/À X^(1/50:ℝ)))):=by
 classical
  refine⟨10^40,Â (Â 1000000),by positivity,?_⟩;intro X T hX jm nP PU QU HU IU om Ĩ dX f ko kn eG U b0 Β;have Ŗ:Â 1000000≤À X:=by rw[←á (Â 1000000)];exact Ì (Ñ _) hX
  have σ:(1000000:ℝ)≤À (À X):=by rw[←á 1000000];exact Ì (Ñ _) Ŗ
  have ï:0<À X:=ç (Ñ _) Ŗ;have Ϫ:0<X:=ç (Ñ _) hX;have tj:0<T:=by linarith
  have l_:(1000:ℝ)≤X:=by have h1:=Ï (1000000:ℝ);have h2:=Ï (À X);rw[û Ϫ]at h2;linarith
  have ϗ:100*À (À X)≤À X^(1/10000:ℝ):=by
   set u:ℝ:=À X^(1/20000:ℝ);have f_:0<u:=þ ï _;have kB:u*u=À X^(1/10000:ℝ):=by simp only[u,←Į ï];norm_num
   have fT:Â 50≤u:=by
    calc Â 50=(Â 1000000)^(1/20000:ℝ):=by rw[Ħ (Ñ _),á];ring_nf
    _≤À X^(1/20000:ℝ):=Ļ (Ñ _).le Ŗ (by norm_num)
   have kC:(2000000:ℝ)≤u:=by
    have tX:(2:ℝ)≤Â 1:=by linarith only[Ï (1:ℝ)]
    have z5:(2000000:ℝ)≤Â 50:=by
     calc(2000000:ℝ)≤(2:ℝ)^50:=by norm_num
     _≤(Â 1)^50:=ã (by norm_num) tX 50
     _=Â 50:=by rw[←Ń];norm_num
    linarith
   have li:À u≤u:=by have:=Ï (À u);rw[û f_]at this;linarith only[this]
   have fZ:À u=(1/20000:ℝ)*À (À X):=by simp only[u,a4 ï]
   have pW:À (À X)≤20000*u:=by linarith only[li,fZ]
   rw[←kB];nlinarith only[li,fZ,f_,kC]
  have dt:2≤HU:=by have h1:À X^(1/10000:ℝ)≤HU:=Ô (by linarith[Ï (1000000:ℝ)]) (by norm_num);linarith
  have Ϙ:0<HU:=by linarith only[dt]
  have mq:HU≤X:=by
   have h1:HU≤À X:=by
    have b7:(1:ℝ)≤À X:=by linarith only[Ï (1000000:ℝ),Ŗ,ï]
    have:=Ô b7 (by norm_num:(201/10000:ℝ)≤1);simpa[HU]using this
   have h2:=Ï (À X);rw[û Ϫ]at h2;linarith
  have eu:11≤PU:=by have h1:À X^(1/10000:ℝ)≤À X^(9799/10000:ℝ):=Ô (by linarith only[Ï (1000000:ℝ),Ŗ,ï]) (by norm_num);have h2:=Ï (À X^(9799/10000:ℝ));linarith
  have cL:0<PU:=by linarith
  set Q':ℝ:=Â (À X/(10*À (À X)));have kb:Q'≤QU:=by apply ö.2;exact ñ ï.le (by linarith) (by linarith)
  have gp:PU^2<Q':=by
   simp only[PU,Q',←Ń,d9];apply Real.exp_lt_exp.2;rw[lt_div_iff₀ (by linarith)];have bn:À X^(9799/10000:ℝ)*À X^(201/10000:ℝ)=À X:=by rw[←Į ï];norm_num
   have zy:20*À (À X)<À X^(201/10000:ℝ):=by have h1:À X^(1/10000:ℝ)≤À X^(201/10000:ℝ):=Ô (by linarith only[Ï (1000000:ℝ),Ŗ,ï]) (by norm_num);linarith only[σ,ϗ,h1]
   have rv:0<À X^(9799/10000:ℝ):=þ ï _;nlinarith only[bn,σ,ï,zy,dt]
  have eH:PU≤QU:=by
   have h1:PU≤PU^2:=by nlinarith only[eu]
   linarith
  set œ:=(Á ⌈PU⌉₊ ⌊QU⌋₊).filter Ó;set S_hasP:Set ℕ:={n|n∈Ĩ∧∃p∈œ,p∣n};set S_noP:Set ℕ:={n|n∈Ĩ∧¬∃p∈œ,p∣n};set ń:=Á ⌈X⌉₊ ⌊2*X⌋₊;have mw:∀t:ℝ,(∑n∈ń,Ĩ.indicator f n*(n:ℂ)^(-(1+Ã*t)))=(∑n∈ń,S_hasP.indicator f n*(n:ℂ)^(-(1+Ã*t)))+(∑n∈ń,S_noP.indicator f n*(n:ℂ)^(-(1+Ã*t))):=by
   intro t;rw[←ċ];refine Ç rfl fun n _=>?_;by_cases hS:n∈Ĩ
   ·by_cases hP:∃p∈œ,p∣n;·rw[ĉ hS,ĉ (show n∈S_hasP from⟨hS,hP⟩),ó (fun h=>h.2 hP),zero_mul,add_zero]
    ·rw[ĉ hS,ó (fun h=>hP h.2),ĉ (show n∈S_noP from⟨hS,hP⟩),zero_mul,zero_add]
   ·rw[ó hS,ó (fun h=>hS h.1),ó (fun h=>hS h.1),zero_mul,add_zero]
  have Ŧ:∀(J:ù ℕ)(a:ℕ→ℂ),(∀m∈J,0< m)→ň (fun t:ℝ=>∑m∈J,a m*(m:ℂ)^(-(1+Ã*t))):=by intro J a db;apply Ż;intro m hm;apply Ϯ İ;have:(fun t:ℝ=>(m:ℂ)^(-(1+Ã*t)))=fun t=>(m:ℂ)⁻¹*Æ (↑(-(t*À m))*Ã):=funext (ŝ m (db m hm));rw[this];fun_prop
  have gs:∫t in U,‖∑n∈ń,Ĩ.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2≤2*(∫t in U,‖∑n∈ń,S_hasP.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2)+2*(∫t in U,‖∑n∈ń,S_noP.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2):=by
   have k3:∀m∈ń,0< m:=fun m hm=>ç (Ĵ.2 Ϫ) (Ä.1 hm).1;have yr:Ě (fun t:ℝ=>‖∑n∈ń,Ĩ.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2) U Þ:=((((Ŧ ń _ k3).norm.pow 2).continuousOn:Θ _ (ś (-T) T)).integrableOn_Icc).mono_set Β;have w0:Ě (fun t:ℝ=>‖∑n∈ń,S_hasP.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2) U Þ:=((((Ŧ ń _ k3).norm.pow 2).continuousOn:Θ _ (ś (-T) T)).integrableOn_Icc).mono_set Β;have wZ:Ě (fun t:ℝ=>‖∑n∈ń,S_noP.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2) U Þ:=((((Ŧ ń _ k3).norm.pow 2).continuousOn:Θ _ (ś (-T) T)).integrableOn_Icc).mono_set Β;calc∫t in U,‖∑n∈ń,Ĩ.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2≤∫t in U,(2*‖∑n∈ń,S_hasP.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2+2*‖∑n∈ń,S_noP.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2):=by refine į yr ((w0.const_mul 2).add (wZ.const_mul 2)) b0 fun t _=>?_;rw[mw t];have h1:=aK (∑n∈ń,S_hasP.indicator f n*(n:ℂ)^(-(1+Ã*t))) (∑n∈ń,S_noP.indicator f n*(n:ℂ)^(-(1+Ã*t)));nlinarith only[Ć (‖∑n∈ń,S_hasP.indicator f n*(n:ℂ)^(-(1+Ã*t))‖-‖∑n∈ń,S_noP.indicator f n*(n:ℂ)^(-(1+Ã*t))‖),ē (∑n∈ń,S_hasP.indicator f n*(n:ℂ)^(-(1+Ã*t))+∑n∈ń,S_noP.indicator f n*(n:ℂ)^(-(1+Ã*t))),h1]
   _=2*(∫t in U,‖∑n∈ń,S_hasP.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2)+2*(∫t in U,‖∑n∈ń,S_noP.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2):=by rw[ũ (w0.const_mul 2) (wZ.const_mul 2),ê,ê]
  have i1:∫t in U,‖∑n∈ń,S_noP.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2≤10^39*(T/X+1)*(1/À X^(1/50:ℝ)):=by
   have fA:∀n∈ń,X≤(n:ℝ)∧(n:ℝ)≤2*X:=fun n hn=>⟨ğ.1 (Ä.1 hn).1,(ă (by linarith)).1 (Ä.1 hn).2⟩;have ib:=cC ń X (2*X) T Ϫ (by linarith) tj fA (S_noP.indicator f);have mb:∫t in U,‖∑n∈ń,S_noP.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2≤∫t in(-T)..T,‖∑n∈ń,S_noP.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2:=by rw[ő (by linarith:-T≤T),←Ő];exact Ũ (((Ŧ ń _ fun m hm=>ç (Ĵ.2 Ϫ) (Ä.1 hm).1).norm.pow 2).continuousOn.integrableOn_Icc) (ò fun _=>Ć _) (ò Β)
   set Ł:ℕ:=⌈3*À (À X)+300⌉₊;have ip:2*Â 1*(À (À Q')+81)≤2*(Ł:ℝ)+1:=by
    have pS:À Q'≤À X:=by simp only[Q',á];exact div_le_self ï.le (by linarith)
    have sv:À (À Q')≤À (À X):=by refine Ì ?_ pS;simp only[Q',á];positivity
    have qc:Â 1≤3:=by linarith[ĳ]
    have fv:3*À (À X)+300≤(Ł:ℝ):=ŕ _;have no:0≤À (À Q')+81:=by
     have h1:(1:ℝ)≤À Q':=by
      simp only[Q',á];rw[cN (by positivity)];have b7:(1:ℝ)≤À X:=by linarith[Ï (1000000:ℝ)]
      have h2:À X^(1/10000:ℝ)≤À X:=by simpa using Ô b7 (by norm_num:(1/10000:ℝ)≤1)
      linarith only[σ,ϗ,h2]
     linarith[ĥ h1]
    nlinarith only[sv,fv,qc,no]
   have ph:=dR (2*X) PU Q' (by linarith only[l_]) (by linarith:10<PU) gp Ł ip;have cG:À PU/À Q'≤1/À X^(1/50:ℝ):=by
    simp only[PU,Q',á];rw[div_div_eq_mul_div,Ĕ ï (þ ï _),Ŕ];have bn:À X^(9799/10000:ℝ)*À X^(1/10000:ℝ)*À X^(1/50:ℝ)=À X:=by rw[←Į ï,←Į ï];norm_num
    calc À X^(9799/10000:ℝ)*(10*À (À X))*À X^(1/50:ℝ)≤À X^(9799/10000:ℝ)*À X^(1/10000:ℝ)*À X^(1/50:ℝ):=by gcongr;linarith only[σ,ϗ]
    _=À X:=bn
   have dS:(1/2:ℝ)^(2*Ł+1)≤1/À X^(1/50:ℝ):=by
    have fv:6*À (À X)≤(2*Ł+1:ℕ):=by have h1:3*À (À X)+300≤(Ł:ℝ):=ŕ _;push_cast;linarith only[h1]
    have bY:(1/2:ℝ)≤À 2:=by linarith only[Real.log_two_gt_d9]
    have h1:(1/2:ℝ)^(2*Ł+1)=Â (-((2*Ł+1:ℕ):ℝ)*À 2):=by rw[show(1/2:ℝ)=Â (-À 2)by rw[ι,û (by norm_num),one_div],←Ń];congr 1;ring
    rw[h1,show 1/À X^(1/50:ℝ)=Â (-(1/50:ℝ)*À (À X))by rw[Ħ ï,one_div,←ι];congr 1;ring];apply ö.2;nlinarith only[σ,fv,bY]
   have eB:((2*Ł+2:ℕ):ℝ)*(Q'+1)^(2*Ł+1)≤X/À X^(1/50:ℝ):=by
    have fu:((2*Ł+1:ℕ):ℝ)≤7*À (À X):=by have h1:(Ł:ℝ)≤(3*À (À X)+300)+1:=(bD (by linarith[σ])).le;push_cast;linarith only[h1,σ]
    have v4:Q'+1≤Â (À X/(9*À (À X))):=by
     have xf:1≤Q':=υ (by positivity);have tX:(2:ℝ)≤Â 1:=by linarith only[Ï (1:ℝ)]
     have a7:À X/(10*À (À X))+1≤À X/(9*À (À X)):=by
      have:90*À (À X)≤À X:=by
       have b7:(1:ℝ)≤À X:=by linarith only[Ï (1000000:ℝ),Ŗ,ï]
       have h1:À X^(1/10000:ℝ)≤À X:=by simpa using Ô b7 (by norm_num:(1/10000:ℝ)≤1)
       linarith only[σ,ϗ,h1]
      have Ϡ:À X/(9*À (À X))-À X/(10*À (À X))=À X/(90*À (À X)):=by field_simp;ring
      have h1:1≤À X/(90*À (À X)):=(cN (by positivity)).2 this;linarith only[Ϡ,h1]
     calc Q'+1≤2*Q':=by linarith
     _≤Â 1*Q':=by gcongr
     _=Â (À X/(10*À (À X))+1):=by simp only[Q',←ļ];congr 1;ring
     _≤Â (À X/(9*À (À X))):=ö.2 a7
    have na:(Q'+1)^(2*Ł+1)≤Â ((7/9:ℝ)*À X):=by
     calc(Q'+1)^(2*Ł+1)≤(Â (À X/(9*À (À X))))^(2*Ł+1):=ã (by positivity) v4 _
     _=Â (((2*Ł+1:ℕ):ℝ)*(À X/(9*À (À X)))):=by rw[←Ń]
     _≤Â ((7/9:ℝ)*À X):=by
      apply ö.2;have h1:=Ú fu (by positivity:0≤À X/(9*À (À X)));have am:7*À (À X)*(À X/(9*À (À X)))=(7/9:ℝ)*À X:=by field_simp
      linarith only[h1,am]
    have nx:((2*Ł+2:ℕ):ℝ)*À X^(1/50:ℝ)≤Â ((2/9:ℝ)*À X):=by
     have h1:((2*Ł+2:ℕ):ℝ)≤À X:=by
      have b7:(1:ℝ)≤À X:=by linarith only[Ï (1000000:ℝ),Ŗ,ï]
      have:À X^(1/10000:ℝ)≤À X:=by simpa using Ô b7 (by norm_num:(1/10000:ℝ)≤1)
      push_cast at fu⊢;linarith only[σ,ϗ,this,fu]
     have h2:À X^(1/50:ℝ)≤À X:=by
      have b7:(1:ℝ)≤À X:=by linarith only[Ï (1000000:ℝ),Ŗ,ï]
      simpa using Ô b7 (by norm_num:(1/50:ℝ)≤1)
     have h3:(À X)^2≤Â ((2/9:ℝ)*À X):=by
      have bI:=Ģ (by positivity:(0:ℝ)≤(2/9:ℝ)*À X) 4;simp[Ċ,ð]at bI;have:(1000:ℝ)≤À X:=by linarith only[Ï (1000000:ℝ),Ŗ]
      nlinarith only[Ć (À X),bI,this,ï]
     calc((2*Ł+2:ℕ):ℝ)*À X^(1/50:ℝ)≤À X*À X:=by gcongr
     _=(À X)^2:=(sq _).symm
     _≤Â ((2/9:ℝ)*À X):=h3
    rw[Ĥ (þ ï _)];calc((2*Ł+2:ℕ):ℝ)*(Q'+1)^(2*Ł+1)*À X^(1/50:ℝ)=(((2*Ł+2:ℕ):ℝ)*À X^(1/50:ℝ))*(Q'+1)^(2*Ł+1):=by ring
    _≤Â ((2/9:ℝ)*À X)*Â ((7/9:ℝ)*À X):=by gcongr
    _=Â (À X):=by rw[←ļ];congr 1;ring
    _=X:=û Ϫ
   have qa:Â 80≤(10:ℝ)^35:=by
    have h1:Â 1≤(2.72:ℝ):=by linarith only[ĳ]
    calc Â 80=(Â 1)^80:=by rw[←Ń];norm_num
    _≤(2.72:ℝ)^80:=ã (Ñ 1).le h1 80
    _≤(10:ℝ)^35:=by norm_num
   have ir:(ń.filter (fun n=>n∈S_noP)).card≤((Á 1 ⌊2*X⌋₊).filter (fun n=>¬∃p:ℕ,p.Prime∧p∣n∧PU≤(p:ℝ)∧(p:ℝ)≤Q')).card:=by refine ī fun n hn=>?_;rcases Å.1 hn with⟨t_,va⟩;refine Å.2 ⟨Ä.2 ⟨ç (Ĵ.2 Ϫ) (Ä.1 t_).1,(Ä.1 t_).2⟩,?_⟩;rintro⟨p,hp,cK,h1,h2⟩;apply va.2;exact⟨p,Å.2 ⟨Ä.2 ⟨ğ.2 h1,(ă (by linarith only[eu,eH])).2 (h2.trans kb)⟩,hp⟩,cK⟩
   have kL:∑n∈ń,‖S_noP.indicator f n‖^2/(n:ℝ)^2≤(10:ℝ)^37*(1/(X*À X^(1/50:ℝ))):=by
    have h1:∑n∈ń,‖S_noP.indicator f n‖^2/(n:ℝ)^2≤((ń.filter (fun n=>n∈S_noP)).card:ℝ)/X^2:=by
     calc
     ∑n∈ń,‖S_noP.indicator f n‖^2/(n:ℝ)^2=∑n∈ń.filter (fun n=>n∈S_noP),‖f n‖^2/(n:ℝ)^2:=by
      rw[ĝ];refine Ç rfl fun n _=>?_;by_cases h:n∈S_noP;·rw[ů h,ĉ h]
      ·rw[ū h,ó h,ϙ,zero_pow two_ne_zero,zero_div]
     _≤∑_n∈ń.filter (fun n=>n∈S_noP),(1:ℝ)/X^2:=by
      refine Ê fun n hn=>?_;have sj:X≤(n:ℝ):=ğ.1 (Ä.1 (Å.1 hn).1).1;have yA:‖f n‖^2≤1:=by nlinarith only[eG n,ē (f n),eG]
      exact(Ù yA (Ć _)).trans (Ü (di Ϫ) (ã Ϫ.le sj 2))
     _=((ń.filter (fun n=>n∈S_noP)).card:ℝ)/X^2:=by rw[ø,Đ,mul_one_div]
    have ui:Â 80≤(10:ℝ)^35:=by
     have h1:Â 1≤(272/100:ℝ):=by linarith only[ĳ]
     calc Â 80=(Â 1)^80:=by rw[←Ń];norm_num
     _≤(272/100:ℝ)^80:=ã (Ñ 1).le h1 80
     _≤(10:ℝ)^35:=by norm_num
    have gP:((ń.filter (fun n=>n∈S_noP)).card:ℝ)≤(10^37)*(X/À X^(1/50:ℝ)):=by
     have bK:=(Nat.cast_le.2 ir).trans ph;have h1:2*X*(4*Â 80*(À PU/À Q'))≤8*(10:ℝ)^35*(X/À X^(1/50:ℝ)):=by have bn:4*Â 80*(À PU/À Q')≤4*(10:ℝ)^35*(1/À X^(1/50:ℝ)):=Ľ (É qa (by norm_num)) cG (Ξ (ĥ (by linarith only[eu])) (by simp only[Q',á];positivity)) (by positivity);have:=É bn (by positivity:0≤2*X);linarith only[show 2*X*(4*(10:ℝ)^35*(1/À X^(1/50:ℝ)))=8*(10:ℝ)^35*(X/À X^(1/50:ℝ))by ring,this]
     have h2:2*X*(2*(1/2:ℝ)^(2*Ł+1))≤4*(X/À X^(1/50:ℝ)):=by have:=É (É dS (by norm_num:(0:ℝ)≤2)) (by positivity:0≤2*X);linarith only[show 2*X*(2*(1/À X^(1/50:ℝ)))=4*(X/À X^(1/50:ℝ))by ring,this]
     have k2:0≤X/À X^(1/50:ℝ):=by positivity
     have mZ:(2*(Ł:ℝ)+2)*(Q'+1)^(2*Ł+1)≤X/À X^(1/50:ℝ):=by push_cast at eB;exact eB
     linarith only[bK,h1,h2,mZ,k2]
    calc∑n∈ń,‖S_noP.indicator f n‖^2/(n:ℝ)^2≤((10:ℝ)^37*(X/À X^(1/50:ℝ)))/X^2:=h1.trans (by gcongr)
    _=(10:ℝ)^37*(1/(X*À X^(1/50:ℝ))):=by field_simp
   calc∫t in U,‖∑n∈ń,S_noP.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2≤16*(T+2*X)*∑n∈ń,‖S_noP.indicator f n‖^2/(n:ℝ)^2:=mb.trans ib
   _≤16*(T+2*X)*((10:ℝ)^37*(1/(X*À X^(1/50:ℝ)))):=É kL (by positivity)
   _=(16*(10:ℝ)^37)*(T/X+2)*(1/À X^(1/50:ℝ)):=by field_simp
   _≤10^39*(T/X+1)*(1/À X^(1/50:ℝ)):=by
    have:0≤T/X:=by positivity
    have:0≤1/À X^(1/50:ℝ):=by positivity
    nlinarith
  have r1:=b4 (by linarith:10≤X) jm (by linarith:2≤PU) eH dt mq Ĩ dX f kn eG U b0 Β;have fx:(IU.card:ℝ)≤2*HU*À X:=by
   have h1:IU.card≤⌊HU*À QU⌋₊+1:=by simp only[IU,Ň];omega
   have pR:À QU≤À X:=by simp only[QU,á];exact div_le_self ï.le (by linarith only[σ])
   have p7:=ü (by simp only[QU,á];positivity:0≤HU*À QU);have:1≤HU*À X:=by nlinarith only[Ï (1000000:ℝ),Ŗ,ï,dt]
   exact(Nat.cast_le.2 h1).trans (by push_cast;nlinarith only[pR,p7,this,dt])
  have mY:∀v∈IU,∫t in U,‖(∑p∈œ.filter (fun p:ℕ=>⌊HU*À (p:ℝ)⌋₊=v),f p*(p:ℂ)^(-(1+Ã*t)))*(∑m∈Á ⌈X*Â (-(v:ℝ)/HU)⌉₊ ⌊2*X*Â (-(v:ℝ)/HU)⌋₊,(Ĩ.indicator f m/((om m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t)))‖^2≤2*(∫t in U,‖(∑p∈(Á ⌈max PU (Â ((v:ℝ)/HU))⌉₊ ⌊min QU (Â (((v+1:ℕ):ℝ)/HU))⌋₊).filter Ó,f p*(p:ℂ)^(-(1+Ã*t)))*(∑m∈Á ⌈X*Â (-(v:ℝ)/HU)⌉₊ ⌊2*X*Â (-(v:ℝ)/HU)⌋₊,(Ĩ.indicator f m/((om m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t)))‖^2)+128*(T/X+1)/PU:=by
   intro v hv;set ę:=(Á ⌈max PU (Â ((v:ℝ)/HU))⌉₊ ⌊min QU (Â (((v+1:ℕ):ℝ)/HU))⌋₊).filter Ó;set Ō:=œ.filter (fun p:ℕ=>⌊HU*À (p:ℝ)⌋₊=v);set Mv:=Á ⌈X*Â (-(v:ℝ)/HU)⌉₊ ⌊2*X*Â (-(v:ℝ)/HU)⌋₊;set Rp:ℝ→ℂ:=fun t=>∑m∈Mv,(Ĩ.indicator f m/((om m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t));have Ŭ:Ō⊆ę:=by
    intro p hp;have fX:=(Å.1 hp).1;have n_:=(Å.1 hp).2;have g9:=(Å.1 fX).2;have kk:(0:ℝ)<(p:ℝ):=by exact_mod_cast g9.pos
    have gE:PU≤(p:ℝ)∧(p:ℝ)≤QU:=⟨ğ.1 (Ä.1 (Å.1 fX).1).1,(ă (by linarith only[eu,eH])).1 (Ä.1 (Å.1 fX).1).2⟩;have iY:Â ((v:ℝ)/HU)≤(p:ℝ):=by
     rw[←û kk];apply ö.2;rw[Ā Ϙ,←n_];have mM:(1:ℝ)≤(p:ℝ):=by exact_mod_cast g9.one_lt.le
     have p7:=ü (Ů Ϙ.le (ĥ mM));linarith
    have iZ:(p:ℝ)≤Â (((v+1:ℕ):ℝ)/HU):=by rw[←û kk];apply ö.2;rw[Ĥ Ϙ,←n_];have eP:=(Ă (HU*À (p:ℝ))).le;push_cast;linarith
    exact Å.2 ⟨Ä.2 ⟨ğ.2 (max_le gE.1 iY),(ă (by positivity)).2 (le_min gE.2 iZ)⟩,g9⟩
   have jT:∀t:ℝ,‖∑p∈ę\Ō,f p*(p:ℂ)^(-(1+Ã*t))‖≤Â (-(((v+1:ℕ):ℝ)/HU)):=by
    intro t;have ge:∀p∈ę\Ō,(p:ℝ)=Â (((v+1:ℕ):ℝ)/HU):=by
     intro p hp;rcases Finset.mem_sdiff.1 hp with⟨rg,x9⟩;have g9:=(Å.1 rg).2;have cq:=Ä.1 (Å.1 rg).1;have k7:=ğ.1 cq.1;have k6:=(ă (by positivity)).1 cq.2;have fX:p∈œ:=Å.2 ⟨Ä.2 ⟨ğ.2 (Ö (ä _ _) k7),(ă (by linarith)).2 (Ö k6 (min_le_left _ _))⟩,g9⟩;have bJ:⌊HU*À (p:ℝ)⌋₊≠v:=fun h=>x9 (Å.2 ⟨fX,h⟩);have kk:(0:ℝ)<(p:ℝ):=by exact_mod_cast g9.pos
     have yh:(v:ℝ)≤HU*À (p:ℝ):=by have:=Ì (Ñ _) (Ö (ß _ _) k7);rw[á]at this;have h:=(Ā Ϙ).1 this;linarith only[h]
     have w1:HU*À (p:ℝ)≤((v+1:ℕ):ℝ):=by have:=Ì kk (Ö k6 (min_le_right _ _));rw[á]at this;have h:=(Ĥ Ϙ).1 this;linarith only[h]
     have vE:v≤⌊HU*À (p:ℝ)⌋₊:=(ă (by positivity)).2 yh;have nw:v+1≤⌊HU*À (p:ℝ)⌋₊:=by omega
     have b7:((v+1:ℕ):ℝ)≤HU*À (p:ℝ):=(Nat.cast_le.2 nw).trans (ü (by positivity));have nC:À (p:ℝ)=((v+1:ℕ):ℝ)/HU:=by have:HU*À (p:ℝ)=((v+1:ℕ):ℝ):=le_antisymm w1 b7;field_simp[Ϙ.ne'];linarith only[b7,w1]
     rw[←û kk,nC]
    have j5:(ę\Ō).card≤1:=Finset.card_le_one.2 fun a ha b hb=>by exact_mod_cast(ge a ha).trans (ge b hb).symm
    calc‖∑p∈ę\Ō,f p*(p:ℂ)^(-(1+Ã*t))‖≤∑p∈ę\Ō,‖f p*(p:ℂ)^(-(1+Ã*t))‖:=ą _ _
    _≤∑_p∈ę\Ō,Â (-(((v+1:ℕ):ℝ)/HU)):=by refine Ê fun p hp=>?_;have g9:=(Å.1 (Finset.mem_sdiff.1 hp).1).2;rw[ŝ p g9.pos,õ,õ,ì,ġ,norm_inv,é,ge p hp,←ι];nlinarith only[eG p,Ñ (-(((v+1:ℕ):ℝ)/HU)),eG]
    _=((ę\Ō).card:ℝ)*Â (-(((v+1:ℕ):ℝ)/HU)):=by rw[ø,Đ]
    _≤1*Â (-(((v+1:ℕ):ℝ)/HU)):=by gcongr;exact_mod_cast j5
    _=Â (-(((v+1:ℕ):ℝ)/HU)):=Ŕ _
   set Z:ℝ:=X*Â (-(v:ℝ)/HU);have aW:0<Z:=by positivity
   have v3:∫t in U,‖Rp t‖^2≤64*(T/X+1)*Â ((v:ℝ)/HU):=by
    have mb:∫t in U,‖Rp t‖^2≤∫t in(-T)..T,‖Rp t‖^2:=by rw[ő (by linarith:-T≤T),←Ő];exact Ũ (((Ŧ Mv _ fun m hm=>ç (Ĵ.2 aW) (Ä.1 hm).1).norm.pow 2).continuousOn.integrableOn_Icc) (ò fun _=>Ć _) (ò Β)
    have ib:=cC Mv Z (2*Z) T aW (by linarith) tj (fun m hm=>⟨ğ.1 (Ä.1 hm).1,by rw[show 2*Z=2*X*Â (-(v:ℝ)/HU)by simp only[Z];ring];exact(ă (by positivity)).1 (Ä.1 hm).2⟩) (fun m=>Ĩ.indicator f m/((om m+1:ℕ):ℂ));have o':∑m∈Mv,‖Ĩ.indicator f m/((om m+1:ℕ):ℂ)‖^2/(m:ℝ)^2≤2/Z:=by
     calc
     _≤∑m∈Mv,(1:ℝ)/(m:ℝ)^2:=by
      refine Ê fun m _=>?_;have h1:‖Ĩ.indicator f m/((om m+1:ℕ):ℂ)‖≤1:=by
       rw[Ţ,é];have hn:‖Ĩ.indicator f m‖≤1:=by
        by_cases h:m∈Ĩ;·rw[ĉ h];exact eG m
        ·rw[ó h,ϙ];exact ŵ
       exact(Ņ (by positivity)).2 (hn.trans (by exact_mod_cast Nat.succ_pos (om m)))
      have cH:‖Ĩ.indicator f m/((om m+1:ℕ):ℂ)‖^2≤1:=by nlinarith only[ē (Ĩ.indicator f m/((om m+1:ℕ):ℂ)),h1]
      exact Ù cH (Ć _)
     _≤2/(⌈Z⌉₊:ℝ):=by
      have qE:Mv=Á ⌈Z⌉₊ ⌊2*Z⌋₊:=by simp only[Mv,Z];congr 2;ring
      rw[qE];exact Ϲ ⌈Z⌉₊ ⌊2*Z⌋₊ (Ĵ.2 aW)
     _≤2/Z:=ñ (by norm_num) aW (ŕ Z)
    calc∫t in U,‖Rp t‖^2≤16*(T+2*Z)*(2/Z):=(mb.trans ib).trans (É o' (by positivity))
    _=32*(T/Z+2):=by field_simp;ring
    _=32*(T/X*Â ((v:ℝ)/HU)+2):=by simp only[Z];rw[div_mul_eq_div_div,Œ,←ι];congr 3;ring
    _≤64*(T/X+1)*Â ((v:ℝ)/HU):=by
     have h1:(1:ℝ)≤Â ((v:ℝ)/HU):=υ (by positivity);have:0≤T/X:=by positivity
     nlinarith only[h1,this]
   have j':Ě (fun t:ℝ=>‖(∑p∈Ō,f p*(p:ℂ)^(-(1+Ã*t)))*Rp t‖^2) U Þ:=(((((Ŧ Ō _ fun p hp=>(Å.1 (Å.1 hp).1).2.pos).mul (Ŧ Mv _ fun m hm=>ç (Ĵ.2 aW) (Ä.1 hm).1)).norm.pow 2).continuousOn:Θ _ (ś (-T) T)).integrableOn_Icc).mono_set Β;have mf:Ě (fun t:ℝ=>‖(∑p∈ę,f p*(p:ℂ)^(-(1+Ã*t)))*Rp t‖^2) U Þ:=(((((Ŧ ę _ fun p hp=>(Å.1 hp).2.pos).mul (Ŧ Mv _ fun m hm=>ç (Ĵ.2 aW) (Ä.1 hm).1)).norm.pow 2).continuousOn:Θ _ (ś (-T) T)).integrableOn_Icc).mono_set Β;have qz:Ě (fun t:ℝ=>‖Rp t‖^2) U Þ:=((((Ŧ Mv _ fun m hm=>ç (Ĵ.2 aW) (Ä.1 hm).1).norm.pow 2).continuousOn:Θ _ (ś (-T) T)).integrableOn_Icc).mono_set Β;have g8:∀t∈U,‖(∑p∈Ō,f p*(p:ℂ)^(-(1+Ã*t)))*Rp t‖^2≤2*‖(∑p∈ę,f p*(p:ℂ)^(-(1+Ã*t)))*Rp t‖^2+2*Â (-2*(((v+1:ℕ):ℝ)/HU))*‖Rp t‖^2:=by
    intro t _;have ϐ:∑p∈Ō,f p*(p:ℂ)^(-(1+Ã*t))=(∑p∈ę,f p*(p:ℂ)^(-(1+Ã*t)))-(∑p∈ę\Ō,f p*(p:ℂ)^(-(1+Ã*t))):=eq_sub_of_add_eq' (Finset.sum_sdiff Ŭ (f:=fun p=>f p*(p:ℂ)^(-(1+Ã*t))));rw[ϐ,sub_mul];have h1:=cY ((∑p∈ę,f p*(p:ℂ)^(-(1+Ã*t)))*Rp t) ((∑p∈ę\Ō,f p*(p:ℂ)^(-(1+Ã*t)))*Rp t);have h2:‖(∑p∈ę\Ō,f p*(p:ℂ)^(-(1+Ã*t)))*Rp t‖^2≤Â (-2*(((v+1:ℕ):ℝ)/HU))*‖Rp t‖^2:=by rw[õ,d4];have cH:=ã (ē _) (jT t) 2;rw[←Ń]at cH;exact Ú (by convert cH using 2;ring) (Ć _)
    nlinarith only[Ć (‖(∑p∈ę,f p*(p:ℂ)^(-(1+Ã*t)))*Rp t‖-‖(∑p∈ę\Ō,f p*(p:ℂ)^(-(1+Ã*t)))*Rp t‖),ē ((∑p∈ę,f p*(p:ℂ)^(-(1+Ã*t)))*Rp t-(∑p∈ę\Ō,f p*(p:ℂ)^(-(1+Ã*t)))*Rp t),h2,h1]
   have nA:Â (-2*(((v+1:ℕ):ℝ)/HU))*Â ((v:ℝ)/HU)≤1/PU:=by
    rw[←ļ,show 1/PU=Â (-À PU)by rw[ι,û cL,one_div]];apply ö.2;have wx:HU*À PU-1<(v:ℝ):=by
     have h1:=Ă (HU*À PU);have h2:(⌊HU*À PU⌋₊:ℝ)≤(v:ℝ):=by exact_mod_cast(Ä.1 hv).1
     linarith
    have eZ:À PU≤((v+1:ℕ):ℝ)/HU:=by rw[Ĥ Ϙ];push_cast;linarith
    have yx:(0:ℝ)≤((v+1:ℕ):ℝ)/HU:=by positivity
    have:-2*(((v+1:ℕ):ℝ)/HU)+(v:ℝ)/HU≤-(((v+1:ℕ):ℝ)/HU):=by
     have:(v:ℝ)/HU≤((v+1:ℕ):ℝ)/HU:=by gcongr;push_cast;linarith only[]
     linarith only[this]
    linarith
   have f1:Ě (fun t:ℝ=>2*‖(∑p∈ę,f p*(p:ℂ)^(-(1+Ã*t)))*Rp t‖^2) U Þ:=mf.const_mul 2;have fo:Ě (fun t:ℝ=>2*Â (-2*(((v+1:ℕ):ℝ)/HU))*‖Rp t‖^2) U Þ:=qz.const_mul _;have pY:Ě (fun t:ℝ=>2*‖(∑p∈ę,f p*(p:ℂ)^(-(1+Ã*t)))*Rp t‖^2+2*Â (-2*(((v+1:ℕ):ℝ)/HU))*‖Rp t‖^2) U Þ:=f1.add fo;calc∫t in U,‖(∑p∈Ō,f p*(p:ℂ)^(-(1+Ã*t)))*Rp t‖^2≤∫t in U,(2*‖(∑p∈ę,f p*(p:ℂ)^(-(1+Ã*t)))*Rp t‖^2+2*Â (-2*(((v+1:ℕ):ℝ)/HU))*‖Rp t‖^2):=į j' pY b0 g8
   _=2*(∫t in U,‖(∑p∈ę,f p*(p:ℂ)^(-(1+Ã*t)))*Rp t‖^2)+2*Â (-2*(((v+1:ℕ):ℝ)/HU))*(∫t in U,‖Rp t‖^2):=by rw[ũ f1 fo,ê,ê]
   _≤2*(∫t in U,‖(∑p∈ę,f p*(p:ℂ)^(-(1+Ã*t)))*Rp t‖^2)+2*Â (-2*(((v+1:ℕ):ℝ)/HU))*(64*(T/X+1)*Â ((v:ℝ)/HU)):=by gcongr
   _=2*(∫t in U,‖(∑p∈ę,f p*(p:ℂ)^(-(1+Ã*t)))*Rp t‖^2)+128*(T/X+1)*(Â (-2*(((v+1:ℕ):ℝ)/HU))*Â ((v:ℝ)/HU)):=by ring
   _≤2*(∫t in U,‖(∑p∈ę,f p*(p:ℂ)^(-(1+Ã*t)))*Rp t‖^2)+128*(T/X+1)*(1/PU):=Ķ cc (É nA (by positivity))
   _=2*(∫t in U,‖(∑p∈ę,f p*(p:ℂ)^(-(1+Ã*t)))*Rp t‖^2)+128*(T/X+1)/PU:=by ring
  have kc:(À X)^5≤PU:=by
   have h1:(À X)^(1/2:ℝ)≤À X^(9799/10000:ℝ):=Ô (by linarith[Ï (1000000:ℝ)]) (by norm_num);have h2:5*À (À X)≤À X^(9799/10000:ℝ):=by have:À X^(1/10000:ℝ)≤À X^(9799/10000:ℝ):=Ô (by linarith[Ï (1000000:ℝ)]) (by norm_num);linarith
   calc(À X)^5=Â (5*À (À X)):=by rw[show(À X)^5=Â (À ((À X)^5))from(û (d3 ï 5)).symm,η];push_cast;ring_nf
   _≤PU:=ö.2 h2
  have uv:4*(HU*À X)^2/PU≤1/À X^(1/50:ℝ):=by
   have b7:(1:ℝ)≤À X:=by linarith only[Ï (1000000:ℝ),Ŗ,ï]
   have qR:HU≤À X:=by simpa[HU]using Ô b7 (by norm_num:(201/10000:ℝ)≤1)
   have rZ:À X^(1/50:ℝ)≤À X:=by simpa using Ô b7 (by norm_num:(1/50:ℝ)≤1)
   rw[Ĕ cL (þ ï _),Ŕ];have h4:4*(HU*À X)^2*À X^(1/50:ℝ)≤4*(À X)^5:=by
    calc 4*(HU*À X)^2*À X^(1/50:ℝ)≤4*(À X*À X)^2*À X:=by gcongr
    _=4*(À X)^5:=by ring
   have h6:4*(À X)^5≤PU:=by
    have bX:À 4≤À (À X):=Ì (by norm_num) (by linarith only[Ï (1000000:ℝ),Ŗ]);have h2:6*À (À X)≤À X^(9799/10000:ℝ):=by have:À X^(1/10000:ℝ)≤À X^(9799/10000:ℝ):=Ô (by linarith only[Ï (1000000:ℝ),dt,qR]) (by norm_num);linarith only[σ,ϗ,this]
    calc 4*(À X)^5=Â (À 4+5*À (À X)):=by rw[ļ,û (by norm_num),show 5*À (À X)=À ((À X)^5)by rw[η];push_cast;ring,û (d3 ï 5)]
    _≤PU:=ö.2 (by linarith only[bX,h2])
   linarith only[h4,h6]
  have n4:1/HU≤1/À X^(1/50:ℝ):=Ü (þ ï _) (Ô (by linarith[Ï (1000000:ℝ)]) (by norm_num));have iJ:1/PU≤1/À X^(1/50:ℝ):=by
   have:À X^(1/50:ℝ)≤PU:=by
    have h1:À X^(1/50:ℝ)≤(À X)^5:=by
     have b7:(1:ℝ)≤À X:=by linarith[Ï (1000000:ℝ)]
     simpa using Ô b7 (by norm_num:(1/50:ℝ)≤5)
    linarith only[kc,h1]
   exact Ü (þ ï _) this
  have o_:3*(IU.card:ℝ)*∑v∈IU,∫t in U,‖(∑p∈œ.filter (fun p:ℕ=>⌊HU*À (p:ℝ)⌋₊=v),f p*(p:ℂ)^(-(1+Ã*t)))*(∑m∈Á ⌈X*Â (-(v:ℝ)/HU)⌉₊ ⌊2*X*Â (-(v:ℝ)/HU)⌋₊,(Ĩ.indicator f m/((om m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t)))‖^2≤12*(HU*À X*∑v∈IU,∫t in U,‖(∑p∈(Á ⌈max PU (Â ((v:ℝ)/HU))⌉₊ ⌊min QU (Â (((v+1:ℕ):ℝ)/HU))⌋₊).filter Ó,f p*(p:ℂ)^(-(1+Ã*t)))*(∑m∈Á ⌈X*Â (-(v:ℝ)/HU)⌉₊ ⌊2*X*Â (-(v:ℝ)/HU)⌋₊,(Ĩ.indicator f m/((om m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t)))‖^2)+384*(T/X+1)*(1/À X^(1/50:ℝ)):=by
   have h1:=Ê mY;rw[ċ,←Ð,ø,Đ]at h1;have h2:3*(IU.card:ℝ)*((IU.card:ℝ)*(128*(T/X+1)/PU))≤384*(T/X+1)*(1/À X^(1/50:ℝ)):=by
    have cH:(IU.card:ℝ)^2≤4*(HU*À X)^2:=by have:=ã (ë _) fx 2;linarith only[show(2*HU*À X)^2=4*(HU*À X)^2 by ring,this]
    calc 3*(IU.card:ℝ)*((IU.card:ℝ)*(128*(T/X+1)/PU))=384*(T/X+1)*((IU.card:ℝ)^2/PU):=by ring
    _≤384*(T/X+1)*(4*(HU*À X)^2/PU):=by gcongr
    _≤384*(T/X+1)*(1/À X^(1/50:ℝ)):=by gcongr
   have iS:0≤∑v∈IU,∫t in U,‖(∑p∈(Á ⌈max PU (Â ((v:ℝ)/HU))⌉₊ ⌊min QU (Â (((v+1:ℕ):ℝ)/HU))⌋₊).filter Ó,f p*(p:ℂ)^(-(1+Ã*t)))*(∑m∈Á ⌈X*Â (-(v:ℝ)/HU)⌉₊ ⌊2*X*Â (-(v:ℝ)/HU)⌋₊,(Ĩ.indicator f m/((om m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t)))‖^2:=ô fun _ _=>al fun _=>Ć _;have h3:3*(IU.card:ℝ)*(2*∑v∈IU,∫t in U,‖(∑p∈(Á ⌈max PU (Â ((v:ℝ)/HU))⌉₊ ⌊min QU (Â (((v+1:ℕ):ℝ)/HU))⌋₊).filter Ó,f p*(p:ℂ)^(-(1+Ã*t)))*(∑m∈Á ⌈X*Â (-(v:ℝ)/HU)⌉₊ ⌊2*X*Â (-(v:ℝ)/HU)⌋₊,(Ĩ.indicator f m/((om m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t)))‖^2)≤12*(HU*À X*∑v∈IU,∫t in U,‖(∑p∈(Á ⌈max PU (Â ((v:ℝ)/HU))⌉₊ ⌊min QU (Â (((v+1:ℕ):ℝ)/HU))⌋₊).filter Ó,f p*(p:ℂ)^(-(1+Ã*t)))*(∑m∈Á ⌈X*Â (-(v:ℝ)/HU)⌉₊ ⌊2*X*Â (-(v:ℝ)/HU)⌋₊,(Ĩ.indicator f m/((om m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t)))‖^2):=by nlinarith only[fx,iS]
   have h4:=É h1 (by positivity:0≤3*(IU.card:ℝ));linarith only[h2,h3,h4]
  have ld:0≤HU*À X*∑v∈IU,∫t in U,‖(∑p∈(Á ⌈max PU (Â ((v:ℝ)/HU))⌉₊ ⌊min QU (Â (((v+1:ℕ):ℝ)/HU))⌋₊).filter Ó,f p*(p:ℂ)^(-(1+Ã*t)))*(∑m∈Á ⌈X*Â (-(v:ℝ)/HU)⌉₊ ⌊2*X*Â (-(v:ℝ)/HU)⌋₊,(Ĩ.indicator f m/((om m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t)))‖^2:=Ů (by positivity) (ô fun _ _=>al fun _=>Ć _);have nB:0≤(T/X+1)*(1/À X^(1/50:ℝ)):=by positivity
  have vX:0≤T/X+1:=by positivity
  have g5:(T/X+1)*(1/PU+1/HU)≤2*((T/X+1)*(1/À X^(1/50:ℝ))):=by
   have bI:1/PU+1/HU≤2*(1/À X^(1/50:ℝ)):=by linarith only[n4,iJ]
   have:=É bI vX;linarith only[this]
  dsimp only at r1;have r0:∫t in U,‖∑n∈ń,S_hasP.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2≤12*(HU*À X*∑v∈IU,∫t in U,‖(∑p∈(Á ⌈max PU (Â ((v:ℝ)/HU))⌉₊ ⌊min QU (Â (((v+1:ℕ):ℝ)/HU))⌋₊).filter Ó,f p*(p:ℂ)^(-(1+Ã*t)))*(∑m∈Á ⌈X*Â (-(v:ℝ)/HU)⌉₊ ⌊2*X*Â (-(v:ℝ)/HU)⌋₊,(Ĩ.indicator f m/((om m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t)))‖^2)+6384*((T/X+1)*(1/À X^(1/50:ℝ))):=by
   have h1:3000*(T/X+1)*(1/PU+1/HU)≤6000*((T/X+1)*(1/À X^(1/50:ℝ))):=by linarith only[g5]
   have h2:384*(T/X+1)*(1/À X^(1/50:ℝ))=384*((T/X+1)*(1/À X^(1/50:ℝ))):=by ring
   have h8:∀m:ℕ,((Finset.filter Ó (Á ⌈PU⌉₊ ⌊QU⌋₊)).filter (fun p=>p∣m)).card=om m:=by intro m;congr 1;ext p;simp only[Å,and_assoc]
   have hY:∫t in U,‖∑n∈ń,S_hasP.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2≤(3*(IU.card:ℝ)*∑v∈IU,∫t in U,‖(∑p∈œ.filter (fun p:ℕ=>⌊HU*À (p:ℝ)⌋₊=v),f p*(p:ℂ)^(-(1+Ã*t)))*(∑m∈Á ⌈X*Â (-(v:ℝ)/HU)⌉₊ ⌊2*X*Â (-(v:ℝ)/HU)⌋₊,(Ĩ.indicator f m/((om m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t)))‖^2)+3000*(T/X+1)*(1/PU+1/HU):=by simp only[←h8];exact r1
   linarith only[hY,o_,h1,h2,g5]
  have k8:∫t in U,‖∑n∈ń,S_noP.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2≤10^39*((T/X+1)*(1/À X^(1/50:ℝ))):=by linarith only[i1,show 10^39*(T/X+1)*(1/À X^(1/50:ℝ))=10^39*((T/X+1)*(1/À X^(1/50:ℝ)))by ring]
  linarith only[gs,r0,k8,ld,nB,i1]
end
end
section
open Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.vonMangoldt Classical
lemma sol_L26:(∀a b:ℕ,2≤a→a≤b→|∑p∈(Ø a b).filter Ó,(1:ℝ)/(p:ℝ)-À (À (b:ℝ)/À (a:ℝ))|≤160/À (a:ℝ)):=fun _ _ ha bM=>Ϗ ha bM
end
lemma sol_L14:type_of%@c6:=@c6
section
open Finset Set Complex
open scoped Classical
set_option maxHeartbeats 1200000 in lemma main_R17(hS1:H1)(hS2:H2)(hS3:H3)(hS4:H4):(∃C d1:ℝ,0<C∧∀X T:ℝ,d1≤X→1≤T→T≤X/2→let PU:=Â (À X^(9799/10000:ℝ));let QU:=Â (À X/À (À X));let HU:=À X^(201/10000:ℝ);∀f:ℕ→ℂ,(∀n,‖f n‖≤1)→∀v∈Á ⌊HU*À PU⌋₊ ⌊HU*À QU⌋₊,∀č:ù ℝ,(∀t∈č,t∈ś (-T) T)→(∀æ∈č,∀å∈č,æ≠å→1≤|æ-å|)→(č.card:ℝ)≤Â (À X^(1/40:ℝ))→∑t∈č,‖∑p∈(Á ⌈Max.max PU (Â ((v:ℝ)/HU))⌉₊ ⌊Min.min QU (Â (((v+1:ℕ):ℝ)/HU))⌋₊).filter Ó,f p*(p:ℂ)^(-(1+Ã*t))‖^2≤C/(HU*À PU^2)):=by
 have h1:=hS1.2.1;have h2:=(hS3.2.2 ((hS2.2.2.2.2 hS4.1) hS1.2.2.1)).1;rcases h1 with⟨ĸ,ev,zj⟩;rcases h2 with⟨Ğ,t0,g2,yV⟩;refine⟨1000*ĸ^2+1000*ĸ*Ğ+1000*Ğ+1000,max (Â (Â 1000)) (max t0 (Â 10000)),by positivity,fun X T hX jm j9 f hf v hv č n7 mL Ψ=>?_⟩;set PU:=Â (À X^(9799/10000:ℝ));set QU:=Â (À X/À (À X));set HU:=À X^(201/10000:ℝ);set A:=max PU (Â ((v:ℝ)/HU));set B:=min QU (Â (((v+1:ℕ):ℝ)/HU));set I:=(Á ⌈A⌉₊ ⌊B⌋₊).filter Ó;have l':Â (Â 1000)≤X:=Ö (ä _ _) hX;have th:t0≤X:=Ö (Ö (ä _ _) (ß _ _)) hX;have cm:Â 10000≤X:=Ö (Ö (ß _ _) (ß _ _)) hX;have eS:0<X:=ç (Ñ _) cm;have Ϝ:Â 1000≤À X:=by rw[←á (Â 1000)];exact Ì (Ñ _) l'
 have cl:10000≤À X:=by rw[←á 10000];exact Ì (Ñ _) cm
 have Ŋ:0<À X:=by linarith only[cl]
 have fO:À PU=À X^(9799/10000:ℝ):=á _;have ab:4≤HU:=by
  calc(4:ℝ)≤(Â 1000)^(201/10000:ℝ):=by rw[Ħ (Ñ _),á];have:=Ï (1000*(201/10000:ℝ));linarith only[this]
  _≤À X^(201/10000:ℝ):=Ļ (Ñ _).le Ϝ (by norm_num)
 have eJ:HU≤À X:=by
  calc HU=À X^(201/10000:ℝ):=rfl
  _≤À X^(1:ℝ):=Ô (by linarith only[cl]) (by norm_num)
  _=À X:=eA _
 have ŷ:100≤À PU:=by
  rw[fO];calc(100:ℝ)≤(Â 1000)^(9799/10000:ℝ):=by rw[Ħ (Ñ _),á];have:=Ï (1000*(9799/10000:ℝ));linarith only[this]
  _≤À X^(9799/10000:ℝ):=Ļ (Ñ _).le Ϝ (by norm_num)
 have co:16≤PU:=by have:=Ï (À PU);rw[û (Ñ _)]at this;linarith only[ŷ,this]
 have Γ:PU≤A:=ä _ _;have jx:16≤A:=Ö co Γ;have ea:0<A:=by linarith only[co,Γ]
 by_cases oN:B<A
 ·have cJ:I=∅:=by
   simp only[I,Ř];intro p hp;have h1:A≤(p:ℝ):=Nat.le_of_ceil_le (Ä.1 hp).1;have h2:(p:ℝ)≤B:=by
    by_cases tQ:0≤B;·exact(by exact_mod_cast(Ä.1 hp).2:(p:ℝ)≤(⌊B⌋₊:ℝ)).trans (ü tQ)
    ·push_neg at tQ;have vF:⌊B⌋₊=0:=Nat.floor_of_nonpos tQ.le;have:=(Ä.1 hp).2;rw[vF]at this;have fY:p=0:=Nat.eq_zero_of_le_zero this;subst fY;simp at h1;linarith only[co,Γ,h1]
   linarith only[oN,h1,h2]
  simp[cJ];positivity
 push_neg at oN;have tO:B-A≤2*A/HU:=by
  have h1:B≤Â (((v+1:ℕ):ℝ)/HU):=min_le_right _ _;have h2:Â ((v:ℝ)/HU)≤A:=ß _ _;have er:Â (((v+1:ℕ):ℝ)/HU)=Â ((v:ℝ)/HU)*Â (1/HU):=by rw[←ļ];congr 1;push_cast;ring
  have lQ:Â (1/HU)-1≤2/HU:=by
   have fm:1/HU≤1/2:=by rw[Ĕ (by linarith only[ab]) (by norm_num)];linarith only[ab]
   have db:0<1-1/HU:=by linarith only[fm]
   have be:(1-1/HU)*Â (1/HU)≤1:=by
    calc(1-1/HU)*Â (1/HU)≤Â (-(1/HU))*Â (1/HU):=Ú (by linarith only[Ï (-(1/HU))]) (Ñ _).le
    _=1:=by rw[←ļ];simp
   have dU:Â (1/HU)≤1/(1-1/HU):=(Ĥ db).2 (by rw[ţ];exact be);have Ŭ:1/(1-1/HU)-1≤2/HU:=by
    rw[div_sub_one db.ne',Ĕ db (by linarith only[ab])];have:(1-(1-1/HU))*HU=1:=by field_simp[(by linarith only[ab]:HU≠0)];ring
    nlinarith only[fm,this]
   linarith only[dU,Ŭ]
  calc B-A≤Â ((v:ℝ)/HU)*Â (1/HU)-Â ((v:ℝ)/HU):=by linarith only[er,h1,h2]
  _=Â ((v:ℝ)/HU)*(Â (1/HU)-1):=by ring
  _≤A*(2/HU):=Ľ h2 lQ (by linarith only[υ (by positivity:(0:ℝ)≤1/HU),cl]) ea.le
  _=2*A/HU:=by ring
 have g3:B≤2*A:=by
  have:2*A/HU≤A:=by rw[Ā (by linarith)];nlinarith only[ab,co,Γ]
  linarith
 let Δ:ℝ:=A/HU;have e0:0<Δ:=by positivity
 have oX:A/À X≤Δ:=ñ ea.le (by linarith) eJ;have oY:Δ≤A/4:=ñ ea.le (by norm_num) ab;set J:=(Á ⌈A-Δ⌉₊ ⌊B+Δ⌋₊).filter Ó;have rs:I⊆J:=by intro p hp;simp only[I,J,Å,Ä]at hp⊢;refine⟨⟨Ö (Nat.ceil_mono (by linarith)) hp.1.1,Ö hp.1.2 (Ť (by linarith only[e0]))⟩,hp.2⟩
 have df:∀m∈J,0< m:=fun m hm=>(Å.1 hm).2.pos;let w:ℕ→ℝ:=fun p=>max 0 (min 1 (min (((p:ℝ)-(A-Δ))/Δ) (((B+Δ)-(p:ℝ))/Δ)));have dH:∀m∈J,0≤w m:=fun _ _=>ä _ _;have o2:∀m∈J,w m≤1:=fun _ _=>max_le (by norm_num) (min_le_left _ _);have f9:∀m∈I,1≤w m:=by intro m hm;have vg:A≤(m:ℝ):=Nat.le_of_ceil_le (Ä.1 (Å.1 hm).1).1;have wS:(m:ℝ)≤B:=(by exact_mod_cast(Ä.1 (Å.1 hm).1).2:(m:ℝ)≤(⌊B⌋₊:ℝ)).trans (ü (by linarith));have h1:1≤((m:ℝ)-(A-Δ))/Δ:=(cN e0).2 (by linarith);have h2:1≤((B+Δ)-(m:ℝ))/Δ:=(cN e0).2 (by linarith only[wS]);dsimp only[w];exact Ö (le_min cc (le_min h1 h2)) (ß _ _)
 have qN:(B+Δ)-(A-Δ)≤4*A/HU:=by
  have am:(B+Δ)-(A-Δ)=(B-A)+2*A/HU:=by dsimp only[Δ];ring
  have bI:2*A/HU+2*A/HU=4*A/HU:=by ring
  linarith
 have jt:(J.card:ℝ)≤(8*ĸ+2)*A/(HU*À PU):=by
  have n1:2≤A-Δ:=by linarith
  have nq:2≤(B+Δ)-(A-Δ):=by
   have cH:Ë A≤Δ:=by
    dsimp only[Δ];rw[Ĥ (by linarith)];have h1:HU≤Ë A:=by
     have i6:À PU≤À A:=Ì (Ñ _) Γ;have pU:À HU≤À PU/2:=by
      have yk:À (À X)≤À PU/2:=by
       have h1:À (À X)≤2*À X^(1/2:ℝ):=by have hr:À (À X^(1/2:ℝ))≤À X^(1/2:ℝ):=(Õ (þ Ŋ _)).trans (by linarith);rw[a4 Ŋ]at hr;linarith only[hr]
       have h2:4*À X^(1/2:ℝ)≤À X^(9799/10000:ℝ):=by
        have h3:(4:ℝ)≤À X^(4799/10000:ℝ):=by
         calc(4:ℝ)≤(Â 1000)^(4799/10000:ℝ):=by rw[Ħ (Ñ _),á];have:=Ï (1000*(4799/10000:ℝ));linarith
         _≤À X^(4799/10000:ℝ):=Ļ (Ñ _).le Ϝ (by norm_num)
        calc 4*À X^(1/2:ℝ)≤À X^(4799/10000:ℝ)*À X^(1/2:ℝ):=by gcongr
        _=À X^(9799/10000:ℝ):=by rw[←Į Ŋ];congr 1;norm_num
       rw[fO];linarith only[h1,h2]
      have bK:À HU≤À (À X):=Ì (by linarith) eJ;linarith
     have nl:À (Ë A)=À A/2:=ž ea.le;exact(Ϧ (by linarith) (š.2 ea)).1 (by linarith)
    have pd:Ë A*Ë A=A:=Ų ea.le;nlinarith only[Real.sqrt_nonneg A,h1,pd,ab]
   have xZ:2≤Ë A:=by rw[show(2:ℝ)=Ë 4 by norm_num];exact Ś (by linarith)
   linarith
  have yM:=zj (A-Δ) (B+Δ) n1 nq;have i5:À PU/2≤À ((B+Δ)-(A-Δ)):=by
   have fg:Ë A≤(B+Δ)-(A-Δ):=by
    have h1:Ë A≤Δ:=by
     dsimp only[Δ];rw[Ĥ (by linarith)];have i6:À PU≤À A:=Ì (Ñ _) Γ;have pU:À HU≤À PU/2:=by
      have h1:À (À X)≤2*À X^(1/2:ℝ):=by have hr:À (À X^(1/2:ℝ))≤À X^(1/2:ℝ):=(Õ (þ Ŋ _)).trans (by linarith only[]);rw[a4 Ŋ]at hr;linarith only[hr]
      have h2:4*À X^(1/2:ℝ)≤À X^(9799/10000:ℝ):=by
       have h3:(4:ℝ)≤À X^(4799/10000:ℝ):=by
        calc(4:ℝ)≤(Â 1000)^(4799/10000:ℝ):=by rw[Ħ (Ñ _),á];have:=Ï (1000*(4799/10000:ℝ));linarith
        _≤À X^(4799/10000:ℝ):=Ļ (Ñ _).le Ϝ (by norm_num)
       calc 4*À X^(1/2:ℝ)≤À X^(4799/10000:ℝ)*À X^(1/2:ℝ):=by gcongr
       _=À X^(9799/10000:ℝ):=by rw[←Į Ŋ];congr 1;norm_num
      have bK:À HU≤À (À X):=Ì (by linarith) eJ;rw[fO];linarith
     have nl:À (Ë A)=À A/2:=ž ea.le;have qQ:HU≤Ë A:=(Ϧ (by linarith) (š.2 ea)).1 (by linarith);have pd:Ë A*Ë A=A:=Ų ea.le;nlinarith only[Real.sqrt_nonneg A,qQ,pd,ab]
    linarith
   have h1:À (Ë A)≤À ((B+Δ)-(A-Δ)):=Ì (š.2 ea) fg;rw[ž ea.le]at h1;have h2:À PU≤À A:=Ì (Ñ _) Γ;linarith only[h1,h2]
  calc(J.card:ℝ)≤ĸ*((B+Δ)-(A-Δ))/À ((B+Δ)-(A-Δ)):=yM
  _≤ĸ*(4*A/HU)/(À PU/2):=ap (by positivity) (É qN ev.le) (by linarith) i5
  _=8*ĸ*A/(HU*À PU):=by field_simp[(by linarith:HU≠0),(by linarith:À PU≠0)];ring
  _≤(8*ĸ+2)*A/(HU*À PU):=Ù (by nlinarith only[co,Γ]) (by positivity)
 have nS:(I.card:ℝ)≤(8*ĸ+2)*A/(HU*À PU):=(by exact_mod_cast ī rs:(I.card:ℝ)≤(J.card:ℝ)).trans jt;have tR:Â (À X^(97/100:ℝ))≤A:=Ö (ö.2 (Ô (by linarith only[cl]) (by norm_num))) Γ;set K:ℝ:=5*HU*(J.card:ℝ)+8*Ğ*A/À PU+(č.card:ℝ)*(Ğ*A*Â (-À X^(1/20:ℝ)));have ns:∀æ∈č,∑å∈č,‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Ã*(æ-å))‖≤K:=by
  intro æ c_;rw[←ϟ č (fun å=>|æ-å|≤HU)];have wM:∑å∈č.filter (fun å=>|æ-å|≤HU),‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Ã*(æ-å))‖≤5*HU*(J.card:ℝ):=by
   calc
   _≤∑tZ∈č.filter (fun å=>|æ-å|≤HU),(J.card:ℝ):=by
    refine Ê fun å _=>?_;calc‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Ã*(æ-å))‖≤∑m∈J,‖(w m:ℂ)*(m:ℂ)^(-Ã*(æ-å))‖:=ą _ _
    _≤∑_m∈J,(1:ℝ):=by refine Ê fun m hm=>?_;rw[õ,Č,Ş,Ĭ (dH m hm),Complex.norm_natCast_cpow_of_pos (df m hm),show(-Ã*((æ:ℂ)-(å:ℂ))).re=0 by simp,Real.rpow_zero,ġ];exact o2 m hm
    _=(J.card:ℝ):=by simp
   _=((č.filter (fun å=>|æ-å|≤HU)).card:ℝ)*(J.card:ℝ):=by simp
   _≤(5*HU)*(J.card:ℝ):=Ú (bP č mL æ (by linarith only[ab])) (ë _)
  have yB:∑å∈č.filter (fun å=>¬(|æ-å|≤HU)),‖∑m∈J,(w m:ℂ)*(m:ℂ)^(-Ã*(æ-å))‖≤8*Ğ*A/À PU+(č.card:ℝ)*(Ğ*A*Â (-À X^(1/20:ℝ))):=by
   have lK:č.filter (fun å=>¬(|æ-å|≤HU))=č.filter (fun å=>HU< |æ-å|):=by ext å;simp[not_le]
   rw[lK];calc
   _≤∑å∈č.filter (fun å=>HU< |æ-å|),(Ğ*(A^2/(Δ*(æ-å)^2*À A)+A*Â (-À X^(1/20:ℝ)))):=by
    refine Ê fun å ſ=>?_;have o6:å∈č:=(Å.1 ſ).1;have lG:HU< |æ-å|:=(Å.1 ſ).2;have eX:1≤|æ-å|:=by linarith only[ab,lG]
    have vn:|æ-å|≤X:=by have h1:=n7 æ c_;have h2:=n7 å o6;rw[Ο];constructor<;>linarith only[h1.1,h1.2,h2.1,h2.2,j9,h1,h2]
    have bZ:∑m∈J,(w m:ℂ)*(m:ℂ)^(-Ã*((æ:ℂ)-(å:ℂ)))=∑m∈J,(w m:ℂ)*(m:ℂ)^(-Ã*((æ-å:ℝ):ℂ)):=Ç rfl fun _ _=>by push_cast;rfl
    rw[bZ];exact yV X A B Δ (æ-å) th tR oN g3 oX oY eX vn
   _=(Ğ*A^2/(Δ*À A))*(∑å∈č.filter (fun å=>HU< |æ-å|),(1:ℝ)/(æ-å)^2)+((č.filter (fun å=>HU< |æ-å|)).card:ℝ)*(Ğ*A*Â (-À X^(1/20:ℝ))):=by
    rw[Ð];have j4:((č.filter (fun å=>HU< |æ-å|)).card:ℝ)*(Ğ*A*Â (-À X^(1/20:ℝ)))=∑tZ∈č.filter (fun å=>HU< |æ-å|),(Ğ*A*Â (-À X^(1/20:ℝ))):=by simp
    rw[j4,←ċ];refine Ç rfl fun å ſ=>?_;have sh:æ-å≠0:=by have lG:HU< |æ-å|:=(Å.1 ſ).2;intro h;rw[h,abs_zero]at lG;linarith
    have lu:À A≠0:=(ç (by linarith only[ŷ]) (Ì (Ñ _) Γ)).ne';field_simp[e0.ne',lu,sh]
   _≤(Ğ*A^2/(Δ*À A))*(8/HU)+(č.card:ℝ)*(Ğ*A*Â (-À X^(1/20:ℝ))):=by
    have rn:0<À A:=ç (by linarith) (Ì (Ñ _) Γ);refine Ķ ?_ ?_;·exact É (aw č mL æ (by linarith)) (by positivity)
    ·exact Ú (by exact_mod_cast ī (ľ _ _)) (by positivity)
   _≤8*Ğ*A/À PU+(č.card:ℝ)*(Ğ*A*Â (-À X^(1/20:ℝ))):=by
    have i6:À PU≤À A:=Ì (Ñ _) Γ;have cG:(Ğ*A^2/(Δ*À A))*(8/HU)≤8*Ğ*A/À PU:=by
     have am:(Ğ*A^2/(Δ*À A))*(8/HU)=8*Ğ*A/À A:=by dsimp only[Δ];field_simp[ea.ne',(by linarith:HU≠0),(by linarith only[ŷ,i6]:À A≠0)]
     rw[am];exact ñ (by positivity) (by linarith only[ŷ]) i6
    linarith only[cG]
  simp only[K];linarith
 have sX:=bL I J rs df w dH f9 f č K (by positivity) ns;have ur:∑m∈I,‖f m‖^2/(m:ℝ)^2≤(I.card:ℝ)/A^2:=by
  calc
  _≤∑_m∈I,(1/A^2:ℝ):=Ê fun m hm=>by
   have vg:A≤(m:ℝ):=Nat.le_of_ceil_le (Ä.1 (Å.1 hm).1).1;have vH:‖f m‖^2≤1:=by have:=hf m;nlinarith only[ē (f m),this]
   exact ap (by norm_num) vH (di ea) (ã ea.le vg 2)
  _=(I.card:ℝ)/A^2:=by simp[Œ]
 have zZ:(I.card:ℝ)/A≤(8*ĸ+2)/(HU*À PU):=by rw[Ā ea];exact nS.trans (le_of_eq (by ring))
 have zY:(J.card:ℝ)/A≤(8*ĸ+2)/(HU*À PU):=by rw[Ā ea];exact jt.trans (le_of_eq (by ring))
 have cG:(5*HU*(J.card:ℝ))*((I.card:ℝ)/A^2)≤5*(8*ĸ+2)^2/(HU*À PU^2):=by
  have am:(5*HU*(J.card:ℝ))*((I.card:ℝ)/A^2)=5*HU*((J.card:ℝ)/A)*((I.card:ℝ)/A):=by ring
  rw[am];calc 5*HU*((J.card:ℝ)/A)*((I.card:ℝ)/A)≤5*HU*((8*ĸ+2)/(HU*À PU))*((8*ĸ+2)/(HU*À PU)):=by gcongr
  _=5*(8*ĸ+2)^2/(HU*À PU^2):=by field_simp[(by linarith only[ab]:HU≠0)]
 have dS:(8*Ğ*A/À PU)*((I.card:ℝ)/A^2)≤8*Ğ*(8*ĸ+2)/(HU*À PU^2):=by
  have am:(8*Ğ*A/À PU)*((I.card:ℝ)/A^2)=(8*Ğ/À PU)*((I.card:ℝ)/A):=by field_simp[ea.ne']
  rw[am];calc(8*Ğ/À PU)*((I.card:ℝ)/A)≤(8*Ğ/À PU)*((8*ĸ+2)/(HU*À PU)):=by gcongr
  _=8*Ğ*(8*ĸ+2)/(HU*À PU^2):=by ring
 have eB:(č.card:ℝ)*(Ğ*A*Â (-À X^(1/20:ℝ)))*((I.card:ℝ)/A^2)≤2*Ğ/(HU*À PU^2):=by
  have tF:(I.card:ℝ)≤2*A:=by
   have h1:I.card≤⌊B⌋₊:=by have Ŭ:I.card≤(Á ⌈A⌉₊ ⌊B⌋₊).card:=ī (ľ _ _);rw[Ň]at Ŭ;have yK:1≤⌈A⌉₊:=Ĵ.2 ea;omega
   exact(by exact_mod_cast h1:(I.card:ℝ)≤(⌊B⌋₊:ℝ)).trans ((ü (by linarith only[co,Γ,oN])).trans g3)
  have z4:A*((I.card:ℝ)/A^2)≤2:=by
   calc A*((I.card:ℝ)/A^2)≤A*((2*A)/A^2):=by gcongr
   _=2:=by field_simp[ea.ne']
  have sR:Â (À X^(1/40:ℝ))*Â (-À X^(1/20:ℝ))≤1/(HU*À PU^2):=by
   rw[←ļ,Ĥ (by positivity)];have qi:HU*À PU^2≤À X^2:=by
    have h1:HU*À PU=À X:=by rw[fO];simp only[HU,←Į Ŋ];norm_num
    have h2:À PU≤À X:=by
     rw[fO];calc À X^(9799/10000:ℝ)≤À X^(1:ℝ):=Ô (by linarith only[cl]) (by norm_num)
     _=À X:=eA _
    calc HU*À PU^2=(HU*À PU)*À PU:=by ring
    _=À X*À PU:=by rw[h1]
    _≤À X*À X:=by gcongr
    _=À X^2:=by ring
   suffices h:À X^2≤Â (À X^(1/20:ℝ)-À X^(1/40:ℝ))by
    have bn:Â (À X^(1/40:ℝ)+-À X^(1/20:ℝ))*Â (À X^(1/20:ℝ)-À X^(1/40:ℝ))=1:=by rw[←ļ,show À X^(1/40:ℝ)+-À X^(1/20:ℝ)+(À X^(1/20:ℝ)-À X^(1/40:ℝ))=0 by ring,Real.exp_zero]
    nlinarith only[Ñ (À X^(1/40:ℝ)+-À X^(1/20:ℝ)),bn,qi,h]
   set u:=À X^(1/40:ℝ);have uA:u^2=À X^(1/20:ℝ):=by simp only[u,←ĺ,←ϭ Ŋ.le];norm_num
   have fT:1000≤u:=by
    calc(1000:ℝ)≤(Â 1000)^(1/40:ℝ):=by rw[Ħ (Ñ _),á];have bI:=Ģ (by norm_num:(0:ℝ)≤1000*(1/40:ℝ)) 4;simp only[Ċ,Finset.range_zero,Ď,ð]at bI;norm_num at bI;linarith only[bI]
    _≤u:=Ļ (Ñ _).le Ϝ (by norm_num)
   have Ϡ:À X^(1/20:ℝ)-À X^(1/40:ℝ)≥2*À (À X):=by
    have h1:2*À (À X)=80*À u:=by simp only[u,a4 Ŋ];ring
    have h2:À u≤u:=by have:=Ï (À u);rw[û (by linarith only[fT])]at this;linarith only[this]
    rw[←uA,h1];nlinarith only[fT,h2]
   calc À X^2=Â (2*À (À X)):=by rw[ţ,Real.exp_mul,û Ŋ,←ĺ];norm_num
   _≤Â (À X^(1/20:ℝ)-À X^(1/40:ℝ)):=ö.2 Ϡ
  calc(č.card:ℝ)*(Ğ*A*Â (-À X^(1/20:ℝ)))*((I.card:ℝ)/A^2)=Ğ*(A*((I.card:ℝ)/A^2))*((č.card:ℝ)*Â (-À X^(1/20:ℝ))):=by ring
  _≤Ğ*2*(Â (À X^(1/40:ℝ))*Â (-À X^(1/20:ℝ))):=by gcongr
  _≤Ğ*2*(1/(HU*À PU^2)):=by gcongr
  _=2*Ğ/(HU*À PU^2):=by ring
 have nR:K*((I.card:ℝ)/A^2)≤(1000*ĸ^2+1000*ĸ*Ğ+1000*Ğ+1000)/(HU*À PU^2):=by
  have er:K*((I.card:ℝ)/A^2)=(5*HU*(J.card:ℝ))*((I.card:ℝ)/A^2)+(8*Ğ*A/À PU)*((I.card:ℝ)/A^2)+(č.card:ℝ)*(Ğ*A*Â (-À X^(1/20:ℝ)))*((I.card:ℝ)/A^2):=by simp only[K];ring
  rw[er];have is:5*(8*ĸ+2)^2+8*Ğ*(8*ĸ+2)+2*Ğ≤1000*ĸ^2+1000*ĸ*Ğ+1000*Ğ+1000:=by nlinarith only[Ć (ĸ-1),g2,ev]
  have eZ:(5*(8*ĸ+2)^2+8*Ğ*(8*ĸ+2)+2*Ğ)/(HU*À PU^2)≤(1000*ĸ^2+1000*ĸ*Ğ+1000*Ğ+1000)/(HU*À PU^2):=Ù is (by positivity);have bI:5*(8*ĸ+2)^2/(HU*À PU^2)+8*Ğ*(8*ĸ+2)/(HU*À PU^2)+2*Ğ/(HU*À PU^2)=(5*(8*ĸ+2)^2+8*Ğ*(8*ĸ+2)+2*Ğ)/(HU*À PU^2):=by ring
  linarith only[cG,dS,eB,eZ,bI]
 exact sX.trans ((É ur (by positivity)).trans nR)
end
section
open Finset MeasureTheory Set
open scoped Classical
set_option maxHeartbeats 800000 in lemma main_R14(hS1:H1)(hS2:H2)(hS3:H3)(hS4:H4):(∃C iK d1:ℝ,0<C∧∀X P₁ Ĝ T:ℝ,d1≤X→iK≤P₁→À Ĝ^(480:ℕ)≤P₁→P₁≤Ĝ→Ĝ≤Â (Ë (À X))→1≤T→T≤X/2→let Pj:ℕ→ℝ:=fun j=>if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Ĝ^(j-1)*À P₁);let Qj:ℕ→ℝ:=fun j=>if j=1 then Ĝ else Â ((j:ℝ)^(4*j+2)*À Ĝ^j);let ż:ù ℕ:=(Á 1 ⌊Ë (À X)⌋₊).filter (fun j=>Qj j≤Â (Ë (À X)));let PU:ℝ:=Â (À X^(9799/10000:ℝ));let QU:ℝ:=Â (À X/À (À X));let HU:ℝ:=À X^(201/10000:ℝ);let IU:ù ℕ:=Á ⌊HU*À PU⌋₊ ⌊HU*À QU⌋₊;∀f:ℕ→ℂ,f 1=1→(∀m n:ℕ,f (m*n)=f m*f n)→(∀n:ℕ,‖f n‖≤1)→∀bQ:Set ℝ,Ŷ bQ→bQ⊆ś (-T) T→let ϖ:ℕ→ℝ→Prop:=fun j t=>let Hj:ℝ:=(j:ℝ)^2*P₁^(1/12:ℝ)/À Ĝ^(1/3:ℝ);let mQ:ℝ:=1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ)));∀v∈Á ⌊Hj*À (Pj j)⌋₊ ⌊Hj*À (Qj j)⌋₊,‖∑p∈((Á ⌈Max.max (Pj j) (Â ((v:ℝ)/Hj))⌉₊ ⌊Min.min (Qj j) (Â (((v+1:ℕ):ℝ)/Hj))⌋₊).filter Ó),f p*(p:ℂ)^(-(1+Ã*t))‖≤Â (-mQ*(v:ℝ)/Hj);let b_:Set ℝ:={t∈bQ|∀j∈ż,¬ϖ j t};let ex:ℕ→ℝ→ℂ:=fun v t=>∑p∈((Á ⌈Max.max PU (Â ((v:ℝ)/HU))⌉₊ ⌊Min.min QU (Â (((v+1:ℕ):ℝ)/HU))⌋₊).filter Ó),f p*(p:ℂ)^(-(1+Ã*t));∀v∈IU,∫t in{t∈b_|1/À X^(100:ℕ)≤‖ex v t‖},‖ex v t‖^2≤C/(HU*À PU^2)):=by
 have a0:=hS2.1;have a1:=(main_R17 hS1 hS2 hS3 hS4);revert a0 a1;rintro⟨ah,tM⟩⟨Ğ,ag,g2,zd⟩;refine⟨2*Ğ+1,3,max (max ah ag) (Â (Â 2)),by positivity,?_⟩;intro X P₁ Ĝ T hX et eR jr qB jm nP Pj Qj ż PU QU HU IU f ko kn eG bQ bo cn ϖ b_ ex v hv;have ix:ah≤X:=Ö (Ö (ä _ _) (ä _ _)) hX;have iw:ag≤X:=Ö (Ö (ß _ _) (ä _ _)) hX;have nN:Â (Â 2)≤X:=Ö (ß _ _) hX;have ï:0<À X:=ç (Ñ 2) (by rw[←á (Â 2)];exact Ì (Ñ _) nN);have Ϙ:0<HU:=þ ï _;have pT:0<À PU:=by simp only[PU,á];positivity
 set E:Set ℝ:={t∈b_|1/À X^(100:ℕ)≤‖ex v t‖};have jo:ň (ex v):=cr _ _ fun p hp=>(Å.1 hp).2.pos;have b6:∀j:ℕ,Ŷ {t:ℝ|ϖ j t}:=by
  intro j;let Hj:=(j:ℝ)^2*P₁^(1/12:ℝ)/À Ĝ^(1/3:ℝ);let mQ:=1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ)));have am:{t:ℝ|ϖ j t}=⋂w∈Á ⌊Hj*À (Pj j)⌋₊ ⌊Hj*À (Qj j)⌋₊,{t:ℝ|‖∑p∈((Á ⌈max (Pj j) (Â ((w:ℝ)/Hj))⌉₊ ⌊min (Qj j) (Â (((w+1:ℕ):ℝ)/Hj))⌋₊).filter Ó),f p*(p:ℂ)^(-(1+Ã*t))‖≤Â (-mQ*(w:ℝ)/Hj)}:=by ext t;simp[ϖ,Hj,mQ]
  rw[am];exact κ _ fun w _=>dD (cr _ _ fun p hp=>(Å.1 hp).2.pos).norm.measurable bu
 have e5:Ŷ E:=by
  have am:E=bQ∩(⋂j∈ż,({t|ϖ j t})ᶜ)∩{t|1/À X^(100:ℕ)≤‖ex v t‖}:=by ext t;simp only[E,b_,ϣ,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff]
  rw[am];exact(bo.inter (κ _ fun j _=>(b6 j).compl)).inter (dD bu jo.norm.measurable)
 have dZ:E⊆ś (-T) T:=fun t ht=>cn ht.1.1;set δ:ℝ:=1/(HU*À PU^2);obtain⟨ϴ,ϳ,jF,ho,jE,g_,sZ⟩:=bf jm (by positivity:0<δ) e5 dZ (jo.norm.pow 2) (fun _=>Ć _);have gy:∀č:ù ℝ,(∀t∈č,t∈E)→(∀æ∈č,∀å∈č,æ≠å→1≤|æ-å|)→∑t∈č,‖ex v t‖^2≤Ğ/(HU*À PU^2):=by intro č hw iM;have Ψ:=tM X T ix jm nP f eG v hv č (fun t ht=>⟨dZ (hw t ht),(hw t ht).2⟩) iM;exact zd X T iw jm nP f eG v hv č (fun t ht=>dZ (hw t ht)) iM Ψ
 calc∫t in E,‖ex v t‖^2≤(∑t∈ϴ,‖ex v t‖^2)+(∑t∈ϳ,‖ex v t‖^2)+δ:=sZ
 _≤Ğ/(HU*À PU^2)+Ğ/(HU*À PU^2)+1/(HU*À PU^2):=Ķ (Ķ (gy ϴ jF ho) (gy ϳ jE g_)) cc
 _=(2*Ğ+1)/(HU*À PU^2):=by ring
end
section
open Finset Real
open scoped ArithmeticFunction.vonMangoldt Classical
set_option maxHeartbeats 800000 in lemma main_R21(hS1:H1)(hS2:H2)(hS3:H3)(hS4:H4):(∃C d1:ℝ,0<C∧∀X α:ℝ,d1≤X→À X^(1/16:ℝ)/2≤|α|→|α|≤À X^(20:ℕ)→(1210/10000:ℝ)*À (À X)-C≤∑p∈(Á 1 ⌊X⌋₊).filter Ó,(1-|Real.cos (α*À (p:ℝ)/2)|)/(p:ℝ)):=by
 have a0:=hS2.2.1;have a1:=hS3.1;revert a0 a1;rintro⟨C,hC,v5⟩⟨js,qD⟩;refine⟨100*C+200,Â (Â 1000),by positivity,fun X α hX hD kv=>?_⟩;have eS:0<X:=ç (Ñ _) hX;have Ϝ:Â 1000≤À X:=by rw[←á (Â 1000)];exact Ì (Ñ _) hX
 have Ŋ:0<À X:=ç (Ñ _) Ϝ;have ck:1000≤À (À X):=by rw[←á 1000];exact Ì (Ñ _) Ϝ
 have iP:0< |α|:=ç (by positivity) hD;have oT:α≠0:=abs_pos.1 iP;set A:ℕ:=⌊Â (Ë (À X))⌋₊;set N:ℕ:=⌊X⌋₊;have fh:1000≤Ë (À X):=by
  have h1:(1000:ℝ)^2≤À X:=by have:=Ģ (by norm_num:(0:ℝ)≤1000) 4;simp[Ċ,ð]at this;linarith
  rw[show(1000:ℝ)=Ë ((1000:ℝ)^2)by norm_num];exact Ś h1
 have oM:Â 1000/2≤(A:ℝ):=by
  have h1:Â 1000≤Â (Ë (À X)):=ö.2 fh;have h2:=Ž (Â (Ë (À X)));have h3:(2:ℝ)≤Â 1000:=by linarith[Ï (1000:ℝ)]
  linarith
 have xr:3≤A:=by
  have h3:(3:ℝ)≤(A:ℝ):=by
   have:(6:ℝ)≤Â 1000:=by linarith[Ï (1000:ℝ)]
   linarith
  exact_mod_cast h3
 have n2:(3:ℝ)≤(A:ℝ):=by exact_mod_cast xr
 have tT:A≤N:=by
  refine Ť ?_;have h1:Ë (À X)≤À X:=by have cH:Ë (À X)*Ë (À X)=À X:=Ų Ŋ.le;nlinarith
  calc Â (Ë (À X))≤Â (À X):=ö.2 h1
  _=X:=û eS
 have lw:Ë (À X)/2≤À (A:ℝ):=by
  have h1:Â (Ë (À X))/2≤(A:ℝ):=by
   have p7:=Ž (Â (Ë (À X)));have sU:(2:ℝ)≤Â (Ë (À X)):=by have:=Ï (Ë (À X));linarith
   linarith
  have h2:À (Â (Ë (À X))/2)≤À (A:ℝ):=Ì (by positivity) h1;rw[ý (Ñ _).ne' (by norm_num),á]at h2;have bY:À 2≤1:=by linarith[Õ (by norm_num:(0:ℝ)<2)]
  linarith
 have lv:À (A:ℝ)≤Ë (À X):=by have h1:(A:ℝ)≤Â (Ë (À X)):=ü (Ñ _).le;rw[←á (Ë (À X))];exact Ì (by exact_mod_cast(by omega:0<A)) h1
 have w6:(1/4:ℝ)*(∑p∈(Ø A N).filter Ó,(1:ℝ)/(p:ℝ))-(1/4:ℝ)*(∑p∈(Ø A N).filter Ó,Real.cos (α*À (p:ℝ))/(p:ℝ))≤∑p∈(Á 1 N).filter Ó,(1-|Real.cos (α*À (p:ℝ)/2)|)/(p:ℝ):=by
  have Ŭ:(Ø A N).filter Ó⊆(Á 1 N).filter Ó:=fun p hp=>by simp only[Å,Ĉ,Ä]at hp⊢;exact⟨⟨by omega,hp.1.2⟩,hp.2⟩
  have h_:∀p:ℕ,0≤(1-|Real.cos (α*À (p:ℝ)/2)|)/(p:ℝ):=fun p=>Ξ (by linarith[Η (α*À (p:ℝ)/2)]) (ë p);calc(1/4:ℝ)*(∑p∈(Ø A N).filter Ó,(1:ℝ)/(p:ℝ))-(1/4:ℝ)*(∑p∈(Ø A N).filter Ó,Real.cos (α*À (p:ℝ))/(p:ℝ))=∑p∈(Ø A N).filter Ó,((1-Real.cos (2*(α*À (p:ℝ)/2)))/4)/(p:ℝ):=by rw[←mul_sub,←ú,Ð];refine Ç rfl fun p _=>by rw[show 2*(α*À (p:ℝ)/2)=α*À (p:ℝ)by ring];ring
  _≤∑p∈(Ø A N).filter Ó,(1-|Real.cos (α*À (p:ℝ)/2)|)/(p:ℝ):=Ê fun p _=>Ù (cB _) (ë p)
  _≤∑p∈(Á 1 N).filter Ó,(1-|Real.cos (α*À (p:ℝ)/2)|)/(p:ℝ):=Î Ŭ (fun p _ _=>h_ p)
 have ok:(1/2:ℝ)*À (À X)-10≤∑p∈(Ø A N).filter Ó,(1:ℝ)/(p:ℝ):=by
  have hm:=js _ _ (by omega:2≤A) tT;rw[Ο]at hm;have lt:À X/2≤À (N:ℝ):=by
   have h1:X/2≤(N:ℝ):=by
    have h0:X-1<(N:ℝ):=Ž X;have:(2:ℝ)≤X:=by linarith[Ï (Â 1000),Ï (1000:ℝ)]
    linarith
   have h2:=Ì (by positivity) h1;rw[ý eS.ne' (by norm_num)]at h2;have bY:À 2≤1:=by linarith[Õ (by norm_num:(0:ℝ)<2)]
   linarith[Ï (1000:ℝ)]
  have m_:À (À (N:ℝ)/À (A:ℝ))≥(1/2:ℝ)*À (À X)-1:=by
   have h1:À X/(2*Ë (À X))≤À (N:ℝ)/À (A:ℝ):=by rw[show À X/(2*Ë (À X))=(À X/2)/Ë (À X)by ring];exact ap (by linarith) lt (by linarith) lv
   have h2:À X/(2*Ë (À X))=Ë (À X)/2:=by have cH:Ë (À X)*Ë (À X)=À X:=Ų Ŋ.le;field_simp[(š.2 Ŋ).ne'];linarith
   rw[h2]at h1;have h3:=Ì (by positivity) h1;rw[ý (š.2 Ŋ).ne' (by norm_num),ž Ŋ.le]at h3;have bY:À 2≤1:=by linarith[Õ (by norm_num:(0:ℝ)<2)]
   linarith
  have qb:160/À (A:ℝ)≤1:=by rw[Ņ (by linarith)];linarith
  linarith[hm.1]
 let g:ℕ→ℝ:=fun n=>Real.cos (α*À (n:ℝ))/((n:ℝ)*À (n:ℝ));let ψ:ℕ→ℝ:=fun n=>∑k∈Á 1 n,Λ k;let E:ℕ→ℝ:=fun n=>ψ n-(n:ℝ);have mx:∀n:ℕ,3≤n→|E n|≤C*(n:ℝ)/À (n:ℝ)^(45:ℕ):=fun n hn=>by have h:=v5 (n:ℝ) (by exact_mod_cast hn);simpa[E,ψ,aF]using h
 have gb:|∑p∈(Ø A N).filter Ó,Real.cos (α*À (p:ℝ))/(p:ℝ)-∑n∈Ø A N,Λ n*g n|≤40:=by
  have ϐ:∑n∈Ø A N,Λ n*g n=(∑p∈(Ø A N).filter Ó,Real.cos (α*À (p:ℝ))/(p:ℝ))+(∑n∈(Ø A N).filter (fun n=>¬n.Prime),Λ n*g n):=by rw[←ϟ (Ø A N) Ó (fun n=>Λ n*g n)];congr 1;refine Ç rfl fun p hp=>?_;have g9:=(Å.1 hp).2;have yg:À (p:ℝ)≠0:=(ě (by exact_mod_cast g9.one_lt)).ne';simp only[g,ba g9];field_simp[yg]
  rw[ϐ,sub_add_cancel_left,abs_neg];calc|∑n∈(Ø A N).filter (fun n=>¬n.Prime),Λ n*g n|≤∑n∈(Ø A N).filter (fun n=>¬n.Prime),|Λ n*g n|:=ı _ _
  _≤∑n∈(Ø A N).filter (fun n=>¬n.Prime),Λ n/(n:ℝ):=by
   refine Ê fun n hn=>?_;have vb:A<n:=(Ĉ.1 (Å.1 hn).1).1;have eD:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
   have yi:1≤À (n:ℝ):=by
    have qc:Â 1≤3:=by linarith[ĳ]
    rw[←á 1];exact Ì (Ñ 1) (Ö qc (by exact_mod_cast(show 3≤n by omega)))
   simp only[g,ζ,cu,Ĭ Ą,ħ (mul_pos eD (by linarith:0<À (n:ℝ)))];calc Λ n*(|Real.cos (α*À (n:ℝ))|/((n:ℝ)*À (n:ℝ)))≤Λ n*(1/((n:ℝ)*1)):=by gcongr;exact Η _
   _=Λ n/(n:ℝ):=by ring
  _≤∑n∈(Á 1 N).filter (fun n=>¬n.Prime),Λ n/(n:ℝ):=by refine Î (fun n hn=>?_) (fun n _ _=>Ξ Ą (ë n));simp only[Å,Ĉ,Ä]at hn⊢;exact⟨⟨by omega,hn.1.2⟩,hn.2⟩
  _≤40:=qD N
 have oV:∀n:ℕ,1≤n→Λ n=1+(E n-E (n-1)):=by
  intro n hn;have cq:Á 1 n=insert n (Á 1 (n-1)):=by ext k;simp only[Ä,à];omega
  have zF:ψ n-ψ (n-1)=Λ n:=by simp only[ψ,cq];rw[è (by simp only[Ä];omega)];ring
  have Ŭ:(n:ℝ)-((n-1:ℕ):ℝ)=1:=by rw[ņ hn];push_cast;ring
  simp only[E];linarith
 have jS:∑n∈Ø A N,Λ n*g n=(∑n∈Ø A N,g n)+(∑n∈Ø A N,(E n-E (n-1))*g n):=by
  rw[←ċ];refine Ç rfl fun n hn=>?_;have oi:1≤n:=by have:=(Ĉ.1 hn).1;omega
  rw[oV n oi];ring
 have so:|∑n∈Ø A N,g n|≤10:=by
  have wF:|∑n∈Ø A N,g n-∫t in(A:ℝ)..(N:ℝ),Real.cos (α*À t)/(t*À t)|≤1:=by
   have jL:∀M:ℕ,A≤M→∑n∈Ø A M,g n-∫t in(A:ℝ)..(M:ℝ),Real.cos (α*À t)/(t*À t)=∑n∈Ø A M,(g n-∫t in((n-1:ℕ):ℝ)..(n:ℝ),Real.cos (α*À t)/(t*À t)):=by
    intro M hM;induction M,hM using ş with
    |base=>simp
    |succ k hk ih=>
     have iE:Ø A (k+1)=insert (k+1) (Ø A k):=by ext x;simp only[Ĉ,à];omega
     have yo:(3:ℝ)≤(k:ℝ):=Ö n2 (by exact_mod_cast hk);have f1:cQ (fun t:ℝ=>Real.cos (α*À t)/(t*À t)) Þ (A:ℝ) (k:ℝ):=by refine ν (by exact_mod_cast hk) (fun t ht=>?_);exact(Ŝ α (by linarith[(Set.mem_Icc.1 ht).1,n2])).continuousAt.continuousWithinAt
     have fo:cQ (fun t:ℝ=>Real.cos (α*À t)/(t*À t)) Þ (k:ℝ) ((k+1:ℕ):ℝ):=by refine ν (by exact_mod_cast ϝ k) (fun t ht=>?_);exact(Ŝ α (by linarith[(Set.mem_Icc.1 ht).1,yo])).continuousAt.continuousWithinAt
     rw[iE,è (by simp),è (by simp),←intervalIntegral.integral_add_adjacent_intervals f1 fo,Ī];linarith
   rw[jL N tT];have ci:∀n∈Ø A N,|g n-∫t in((n-1:ℕ):ℝ)..(n:ℝ),Real.cos (α*À t)/(t*À t)|≤(|α|+2)/((n-1:ℕ):ℝ)^2:=by
    intro n hn;have vb:A<n:=(Ĉ.1 hn).1;have nk:3≤n-1:=by omega
    have gJ:(3:ℝ)≤((n-1:ℕ):ℝ):=by exact_mod_cast nk
    have k':((n-1:ℕ):ℝ)≤(n:ℝ):=by exact_mod_cast a5 n 1
    have sw:(n:ℝ)-((n-1:ℕ):ℝ)=1:=by rw[ņ (by omega)];push_cast;ring
    have is:g n=∫_t in((n-1:ℕ):ℝ)..(n:ℝ),g n:=by rw[intervalIntegral.integral_const,aJ,sw,Ŕ]
    have hint:cQ (fun t:ℝ=>Real.cos (α*À t)/(t*À t)) Þ ((n-1:ℕ):ℝ) (n:ℝ):=by refine ν k' (fun t ht=>?_);exact(Ŝ α (by linarith[(Set.mem_Icc.1 ht).1,gJ])).continuousAt.continuousWithinAt
    rw[is,←intervalIntegral.integral_sub intervalIntegrable_const hint];have cj:=ar (C:=(|α|+2)/((n-1:ℕ):ℝ)^2) (f:=fun t=>g n-Real.cos (α*À t)/(t*À t)) (a:=((n-1:ℕ):ℝ)) (b:=(n:ℝ)) fun t ht=>by
     rw[Set.uIoc_of_le k']at ht;rw[Ş,ϱ];have h3:(3:ℝ)≤t:=by linarith[(Set.mem_Ioc.1 ht).1,gJ]
     have hb:=ϔ α h3 ht.2;have pO:1≤À t:=by
      have qc:Â 1≤3:=by linarith[ĳ]
      rw[←á 1];exact Ì (Ñ 1) (by linarith)
     have rO:((n-1:ℕ):ℝ)≤t:=ht.1.le;have fe:(n:ℝ)-t≤1:=by linarith
     calc _≤(|α|+2)*((n:ℝ)-t)/(t^2*À t):=hb
     _≤(|α|+2)*1/(((n-1:ℕ):ℝ)^2*1):=ap (by positivity) (É fe (by positivity)) (by positivity) (Ľ (ã (by positivity) rO 2) pO (by norm_num) (by positivity))
     _=(|α|+2)/((n-1:ℕ):ℝ)^2:=by ring
    rw[Ş,sw,abs_one,ġ]at cj;exact cj
   have sH:∑n∈Ø A N,(1:ℝ)/((n-1:ℕ):ℝ)^2≤2/(A:ℝ):=by
    have kE:∀M:ℕ,A≤M→∑n∈Ø A M,(1:ℝ)/((n-1:ℕ):ℝ)^2≤1/((A-1:ℕ):ℝ)-1/((M-1:ℕ):ℝ):=by
     intro M hM;induction M,hM using ş with
     |base=>simp
     |succ k hk ih=>
      have iE:Ø A (k+1)=insert (k+1) (Ø A k):=by ext x;simp only[Ĉ,à];omega
      rw[iE,è (by simp),Ī];have ou:(0:ℝ)<(k:ℝ):=by exact_mod_cast(by omega:0<k)
      have vq:(0:ℝ)<((k-1:ℕ):ℝ):=by exact_mod_cast(by omega:0<k-1)
      have wC:(1:ℝ)/(k:ℝ)^2≤1/((k-1:ℕ):ℝ)-1/(k:ℝ):=by
       have Ϡ:1/((k-1:ℕ):ℝ)-1/(k:ℝ)=1/(((k-1:ℕ):ℝ)*(k:ℝ)):=by
        have h1:((k-1:ℕ):ℝ)+1=(k:ℝ):=by exact_mod_cast ak (by omega:1≤k)
        field_simp[vq.ne',ou.ne'];linarith
       rw[Ϡ];refine Ü (by positivity) ?_;have bK:((k-1:ℕ):ℝ)≤(k:ℝ):=by exact_mod_cast a5 k 1
       nlinarith
      linarith
    have h1:=kE N tT;have h2:(A:ℝ)/2≤((A-1:ℕ):ℝ):=by rw[ņ (by omega)];push_cast;linarith[n2]
    have h3:(0:ℝ)≤1/((N-1:ℕ):ℝ):=by positivity
    calc _≤1/((A-1:ℕ):ℝ):=by linarith
    _≤1/((A:ℝ)/2):=Ü (by positivity) h2
    _=2/(A:ℝ):=by ring
   have uy:(|α|+2)*(2/(A:ℝ))≤1:=by
    have h1:|α|+2≤2*À X^(20:ℕ):=by
     have:(2:ℝ)≤À X^(20:ℕ):=by
      calc
      (2:ℝ)≤(Â 1000)^(20:ℕ):=by
       have h2:(2:ℝ)≤Â 1000:=by linarith[Ï (1000:ℝ)]
       exact Ö h2 (le_self_pow₀ (by linarith) (by norm_num))
      _≤À X^(20:ℕ):=ã (Ñ _).le Ϝ 20
     linarith
    have h2:4*À X^(20:ℕ)≤(A:ℝ):=by
     have ek:À (4*À X^(20:ℕ))≤Ë (À X)/2:=by
      rw[c0 (by norm_num) (d3 Ŋ 20).ne',η];have bX:À 4≤4:=by linarith[Õ (by norm_num:(0:ℝ)<4)]
      have pW:À (À X)≤Ë (À X)/100:=by
       set u:=Ë (À X);have uB:1000≤u:=fh;have h1:À (À X)=2*À u:=by have cH:u^2=À X:=Real.sq_sqrt Ŋ.le;rw[←cH,η];ring
       have h2:À u≤Ë u*2:=by have:=Ï (À (Ë u));rw[û (š.2 (by linarith)),ž (by linarith)]at this;linarith
       have kC:160000≤u:=by
        have h1:(160000:ℝ)^2≤À X:=by have:=Ģ (by norm_num:(0:ℝ)≤1000) 5;simp[Ċ,ð]at this;linarith
        rw[show(160000:ℝ)=Ë ((160000:ℝ)^2)by norm_num];exact Ś h1
       have h3:Ë u≤u/400:=by
        have cH:Ë u*Ë u=u:=Ų (by linarith);have wD:400≤Ë u:=by rw[show(400:ℝ)=Ë ((400:ℝ)^2)by norm_num];exact Ś (by linarith)
        nlinarith[Real.sqrt_nonneg u]
       linarith
      push_cast;linarith
     exact(Ϧ (by positivity) (by exact_mod_cast(by omega:0<A))).1 (by linarith)
    rw[show(|α|+2)*(2/(A:ℝ))=(2*(|α|+2))/(A:ℝ)by ring,Ņ (by exact_mod_cast(by omega:0<A))];linarith
   calc|∑n∈Ø A N,(g n-∫t in((n-1:ℕ):ℝ)..(n:ℝ),Real.cos (α*À t)/(t*À t))|≤∑n∈Ø A N,|g n-∫t in((n-1:ℕ):ℝ)..(n:ℝ),Real.cos (α*À t)/(t*À t)|:=ı _ _
   _≤∑n∈Ø A N,(|α|+2)/((n-1:ℕ):ℝ)^2:=Ê ci
   _=(|α|+2)*∑n∈Ø A N,(1:ℝ)/((n-1:ℕ):ℝ)^2:=by rw[Ð];refine Ç rfl fun _ _=>by ring
   _≤(|α|+2)*(2/(A:ℝ)):=É sH (by positivity)
   _≤1:=uy
  have hint:=bd (a:=(A:ℝ)) (b:=(N:ℝ)) oT n2 (by exact_mod_cast tT);have zr:3/(|α| *À (A:ℝ))≤9:=by
   have oU:1≤|α|:=by
    have h2:(2:ℝ)≤À X^(1/16:ℝ):=by
     have wq:(2:ℝ)^(16:ℕ)≤À X:=by have:=Ģ (by norm_num:(0:ℝ)≤1000) 4;simp[Ċ,ð]at this;linarith
     calc(2:ℝ)=((2:ℝ)^(16:ℕ))^(1/16:ℝ):=by rw[←ĺ,←ϭ (by norm_num)];norm_num
     _≤À X^(1/16:ℝ):=Ļ (by positivity) wq (by norm_num)
    linarith
   rw[Ā (mul_pos iP (by linarith))];nlinarith
  have bm:=abs_sub_abs_le_abs_sub (∑n∈Ø A N,g n) (∫t in(A:ℝ)..(N:ℝ),Real.cos (α*À t)/(t*À t));linarith
 have uj:|∑n∈Ø A N,(E n-E (n-1))*g n|≤10*C:=by
  by_cases nY:A=N;·rw[nY,Finset.Ioc_self,Ď,abs_zero];linarith
  have qZ:A<N:=lt_of_le_of_ne tT nY;have uI:∀M:ℕ,A<M→∑n∈Ø A M,(E n-E (n-1))*g n=E M*g M-E A*g (A+1)+∑n∈Ø A (M-1),E n*(g n-g (n+1)):=by
   intro M hM;induction M,hM using ş with
   |base=>rw[show Ø A (A+1)={A+1}by ext x;simp only[Ĉ,Finset.mem_singleton];omega,ϕ,Ī,Finset.Ioc_self,Ď];ring
   |succ k hk ih=>
    have tB:Ø A (k+1)=insert (k+1) (Ø A k):=by ext x;simp only[Ĉ,à];omega
    have tA:Ø A k=insert k (Ø A (k-1)):=by ext x;simp only[Ĉ,à];omega
    rw[tB,è (by simp only[Ĉ];omega),ih];simp only[Ī];rw[tA,è (by simp only[Ĉ];omega)];ring
  rw[uI N qZ];have s_:|E N*g N|≤C:=by
   rw[ζ];have zh:=mx N (by omega);have ls:1≤À (N:ℝ):=by
    have qc:Â 1≤3:=by linarith[ĳ]
    rw[←á 1];exact Ì (Ñ 1) (Ö qc (by exact_mod_cast(by omega:3≤N)))
   have yy:|g N|≤1/(N:ℝ):=by
    have xh:(0:ℝ)<(N:ℝ):=by exact_mod_cast(show 0<N by omega)
    have tu:0<(N:ℝ)*À (N:ℝ):=mul_pos xh (by linarith);simp only[g,cu,ħ tu];calc|Real.cos (α*À (N:ℝ))|/((N:ℝ)*À (N:ℝ))≤1/((N:ℝ)*1):=ap (by norm_num) (Η _) (mul_pos xh one_pos) (É ls (ë N))
    _=1/(N:ℝ):=by ring
   calc|E N| *|g N|≤(C*(N:ℝ)/À (N:ℝ)^(45:ℕ))*(1/(N:ℝ)):=Ľ zh yy (Ϭ _) (by positivity)
   _=C/À (N:ℝ)^(45:ℕ):=by field_simp[(by exact_mod_cast(by omega:N≠0):(N:ℝ)≠0)]
   _≤C/1:=ñ hC.le (by norm_num) (dj ls)
   _=C:=div_one C
  have s':|E A*g (A+1)|≤C:=by
   rw[ζ];have zi:=mx A xr;have lx:1≤À (A:ℝ):=by linarith
   have nn:1≤À ((A+1:ℕ):ℝ):=lx.trans (Ì (by exact_mod_cast(by omega:0<A)) (by exact_mod_cast ϝ A));have yz:|g (A+1)|≤1/(A:ℝ):=by
    have ea:(0:ℝ)<(A:ℝ):=by exact_mod_cast(show 0<A by omega)
    have q0:0<((A+1:ℕ):ℝ)*À ((A+1:ℕ):ℝ):=mul_pos (by positivity) (by linarith);simp only[g,cu,ħ q0];calc|Real.cos (α*À ((A+1:ℕ):ℝ))|/(((A+1:ℕ):ℝ)*À ((A+1:ℕ):ℝ))≤1/((A:ℝ)*1):=ap (by norm_num) (Η _) (mul_pos ea one_pos) (Ľ (by push_cast;linarith) nn (by norm_num) (by positivity))
    _=1/(A:ℝ):=by ring
   calc|E A| *|g (A+1)|≤(C*(A:ℝ)/À (A:ℝ)^(45:ℕ))*(1/(A:ℝ)):=Ľ zi yz (Ϭ _) (by positivity)
   _=C/À (A:ℝ)^(45:ℕ):=by field_simp[(by exact_mod_cast(by omega:A≠0):(A:ℝ)≠0)]
   _≤C/1:=ñ hC.le (by norm_num) (dj lx)
   _=C:=div_one C
  have nJ:|∑n∈Ø A (N-1),E n*(g n-g (n+1))|≤8*C:=by
   have ci:∀n∈Ø A (N-1),|E n*(g n-g (n+1))|≤C*(|α|+2)/((n:ℝ)*À (n:ℝ)^(46:ℕ)):=by
    intro n hn;have vb:A<n:=(Ĉ.1 hn).1;have wP:3≤n:=by omega
    have eD:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
    have zg:=mx n wP;have w7:=ϔ α (x:=(n:ℝ)) (y:=((n+1:ℕ):ℝ)) (by exact_mod_cast wP) (by push_cast;linarith);have fe:((n+1:ℕ):ℝ)-(n:ℝ)=1:=by push_cast;ring
    rw[fe,ġ]at w7;rw[ζ];calc|E n| *|g n-g (n+1)|≤(C*(n:ℝ)/À (n:ℝ)^(45:ℕ))*((|α|+2)/((n:ℝ)^2*À (n:ℝ))):=Ľ zg w7 (Ϭ _) (by positivity)
    _=C*(|α|+2)/((n:ℝ)*À (n:ℝ)^(46:ℕ)):=by have vk:À (n:ℝ)≠0:=(ě (by exact_mod_cast(by omega:1<n))).ne';field_simp[eD.ne',vk]
   have kM:∑n∈Ø A (N-1),(1:ℝ)/((n:ℝ)*À (n:ℝ)^(46:ℕ))≤2/À (A:ℝ)^(45:ℕ):=by
    have a7:∀n∈Ø A (N-1),(1:ℝ)/((n:ℝ)*À (n:ℝ)^(46:ℕ))≤(2/À (A:ℝ)^(44:ℕ))*(1/À ((n-1:ℕ):ℝ)-1/À (n:ℝ)):=by
     intro n hn;have vb:A<n:=(Ĉ.1 hn).1;have eD:(0:ℝ)<(n:ℝ):=by exact_mod_cast(by omega:0<n)
     have pE:(0:ℝ)<((n-1:ℕ):ℝ):=by exact_mod_cast(by omega:0<n-1)
     have vj:À (A:ℝ)≤À ((n-1:ℕ):ℝ):=Ì (by exact_mod_cast(by omega:0<A)) (by exact_mod_cast(by omega:A≤n-1));have i7:À ((n-1:ℕ):ℝ)≤À (n:ℝ):=Ì pE (by exact_mod_cast a5 n 1);have Ν:0<À (n:ℝ):=by linarith
     have ϒ:0<À ((n-1:ℕ):ℝ):=by linarith
     have eE:1/(n:ℝ)≤À (n:ℝ)-À ((n-1:ℕ):ℝ):=by
      have h1:=Õ (Ζ pE eD);rw[ý pE.ne' eD.ne']at h1;have h2:1-((n-1:ℕ):ℝ)/(n:ℝ)=1/(n:ℝ):=by rw[ņ (by omega)];push_cast;field_simp[eD.ne'];ring
      linarith
     have Ϡ:1/À ((n-1:ℕ):ℝ)-1/À (n:ℝ)=(À (n:ℝ)-À ((n-1:ℕ):ℝ))/(À ((n-1:ℕ):ℝ)*À (n:ℝ)):=by field_simp[ϒ.ne',Ν.ne']
     rw[Ϡ];have pw:À (A:ℝ)^(44:ℕ)≤À (n:ℝ)^(44:ℕ):=ã (by linarith) (vj.trans i7) 44;have h1:(1:ℝ)/((n:ℝ)*À (n:ℝ)^(46:ℕ))≤(1/À (A:ℝ)^(44:ℕ))*(1/((n:ℝ)*À (n:ℝ)^(2:ℕ))):=by
      have am:(1:ℝ)/((n:ℝ)*À (n:ℝ)^(46:ℕ))=(1/À (n:ℝ)^(44:ℕ))*(1/((n:ℝ)*À (n:ℝ)^(2:ℕ))):=by field_simp[eD.ne',Ν.ne']
      rw[am];exact Ú (Ü (d3 (by linarith) 44) pw) (by positivity)
     have h2:(1:ℝ)/((n:ℝ)*À (n:ℝ)^(2:ℕ))≤(À (n:ℝ)-À ((n-1:ℕ):ℝ))/(À ((n-1:ℕ):ℝ)*À (n:ℝ)):=by
      calc(1:ℝ)/((n:ℝ)*À (n:ℝ)^(2:ℕ))=(1/(n:ℝ))/(À (n:ℝ)*À (n:ℝ)):=by field_simp[eD.ne',Ν.ne']
      _≤(À (n:ℝ)-À ((n-1:ℕ):ℝ))/(À ((n-1:ℕ):ℝ)*À (n:ℝ)):=ap (by linarith) eE (mul_pos ϒ Ν) (Ú i7 Ν.le)
     have h3:(1/À (A:ℝ)^(44:ℕ))*((À (n:ℝ)-À ((n-1:ℕ):ℝ))/(À ((n-1:ℕ):ℝ)*À (n:ℝ)))≤(2/À (A:ℝ)^(44:ℕ))*((À (n:ℝ)-À ((n-1:ℕ):ℝ))/(À ((n-1:ℕ):ℝ)*À (n:ℝ))):=by refine Ú (Ù (by norm_num) (pow_nonneg (by linarith) 44)) (Ξ (by linarith) (by positivity))
     exact h1.trans ((É h2 (by positivity)).trans h3)
    have jL:∀M:ℕ,A≤M→∑n∈Ø A M,(1/À ((n-1:ℕ):ℝ)-1/À (n:ℝ))=1/À (A:ℝ)-1/À (M:ℝ):=by
     intro M hM;induction M,hM using ş with
     |base=>simp
     |succ k hk ih=>
      have iE:Ø A (k+1)=insert (k+1) (Ø A k):=by ext x;simp only[Ĉ,à];omega
      rw[iE,è (by simp),Ī,ih];ring
    have gY:A≤N-1:=by omega
    calc∑n∈Ø A (N-1),(1:ℝ)/((n:ℝ)*À (n:ℝ)^(46:ℕ))≤∑n∈Ø A (N-1),(2/À (A:ℝ)^(44:ℕ))*(1/À ((n-1:ℕ):ℝ)-1/À (n:ℝ)):=Ê a7
    _=(2/À (A:ℝ)^(44:ℕ))*(1/À (A:ℝ)-1/À ((N-1:ℕ):ℝ)):=by rw[←Ð,jL (N-1) gY]
    _≤(2/À (A:ℝ)^(44:ℕ))*(1/À (A:ℝ)):=by have h_:0≤1/À ((N-1:ℕ):ℝ):=Ξ ŵ (ĥ (by exact_mod_cast(by omega:1≤N-1)));exact É (by linarith) (by positivity)
    _=2/À (A:ℝ)^(45:ℕ):=by field_simp[(by linarith:À (A:ℝ)≠0)]
   have ku:(|α|+2)*(2/À (A:ℝ)^(45:ℕ))≤8:=by
    have h1:|α|+2≤2*À X^(20:ℕ):=by
     have:(2:ℝ)≤À X^(20:ℕ):=by
      have h2:(2:ℝ)≤À X:=by linarith[Ï (1000:ℝ)]
      exact Ö h2 (le_self_pow₀ (by linarith) (by norm_num))
     linarith
    have h2:À X^(20:ℕ)≤À (A:ℝ)^(45:ℕ):=by
     have rV:À X^(20:ℕ)=Ë (À X)^(40:ℕ):=by rw[show(40:ℕ)=2*20 by norm_num,pow_mul,Real.sq_sqrt Ŋ.le]
     have lF:Ë (À X)^(40:ℕ)≤(Ë (À X)/2)^(45:ℕ):=by
      rw[div_pow,Ĥ (by positivity)];have zx:(2:ℝ)^(45:ℕ)≤Ë (À X)^(5:ℕ):=by
       have kR:Â 500≤Ë (À X):=by
        have cH:Â 500^2=Â 1000:=by rw[←Ń];norm_num
        rw[←Real.sqrt_sq (Ñ 500).le,cH];exact Ś Ϝ
       have zw:(2:ℝ)^(9:ℕ)≤Â 500:=by
        have:=Ï (500:ℝ);have h2:(512:ℝ)≤Â 500:=by have:=Ģ (by norm_num:(0:ℝ)≤500) 3;simp[Ċ,ð]at this;linarith
        norm_num;linarith
       calc(2:ℝ)^(45:ℕ)=((2:ℝ)^(9:ℕ))^(5:ℕ):=by norm_num
       _≤Â 500^(5:ℕ):=ã (by positivity) zw 5
       _≤Ë (À X)^(5:ℕ):=ã (Ñ _).le kR 5
      calc Ë (À X)^(40:ℕ)*(2:ℝ)^(45:ℕ)≤Ë (À X)^(40:ℕ)*Ë (À X)^(5:ℕ):=by gcongr
      _=Ë (À X)^(45:ℕ):=by rw[←pow_add]
     exact rV.le.trans (lF.trans (ã (by positivity) lw 45))
    calc(|α|+2)*(2/À (A:ℝ)^(45:ℕ))≤(2*À X^(20:ℕ))*(2/À (A:ℝ)^(45:ℕ)):=by gcongr
    _=4*(À X^(20:ℕ)/À (A:ℝ)^(45:ℕ)):=by ring
    _≤4*1:=by gcongr;exact(Ņ (d3 (by linarith) 45)).2 h2
    _≤8:=by norm_num
   calc|∑n∈Ø A (N-1),E n*(g n-g (n+1))|≤∑n∈Ø A (N-1),|E n*(g n-g (n+1))|:=ı _ _
   _≤∑n∈Ø A (N-1),C*(|α|+2)/((n:ℝ)*À (n:ℝ)^(46:ℕ)):=Ê ci
   _=C*(|α|+2)*∑n∈Ø A (N-1),(1:ℝ)/((n:ℝ)*À (n:ℝ)^(46:ℕ)):=by rw[Ð];refine Ç rfl fun _ _=>by ring
   _≤C*(|α|+2)*(2/À (A:ℝ)^(45:ℕ)):=É kM (by positivity)
   _=C*((|α|+2)*(2/À (A:ℝ)^(45:ℕ))):=by ring
   _≤C*8:=É ku hC.le
   _=8*C:=by ring
  calc|E N*g N-E A*g (A+1)+∑n∈Ø A (N-1),E n*(g n-g (n+1))|≤|E N*g N-E A*g (A+1)|+|∑n∈Ø A (N-1),E n*(g n-g (n+1))|:=d6 _ _
  _≤(|E N*g N|+|E A*g (A+1)|)+|∑n∈Ø A (N-1),E n*(g n-g (n+1))|:=Ķ (abs_sub _ _) cc
  _≤(C+C)+8*C:=Ķ (Ķ s_ s') nJ
  _≤10*C:=by linarith
 have ul:∑p∈(Ø A N).filter Ó,Real.cos (α*À (p:ℝ))/(p:ℝ)≤10*C+50:=by have n':=abs_sub_abs_le_abs_sub (∑p∈(Ø A N).filter Ó,Real.cos (α*À (p:ℝ))/(p:ℝ)) (∑n∈Ø A N,Λ n*g n);have rM:=d6 (∑n∈Ø A N,g n) (∑n∈Ø A N,(E n-E (n-1))*g n);have bK:=le_abs_self (∑p∈(Ø A N).filter Ó,Real.cos (α*À (p:ℝ))/(p:ℝ));rw[jS]at n' gb;linarith
 linarith
end
section
open Finset
open scoped Classical
set_option maxHeartbeats 800000 in lemma main_R18(hS1:H1)(hS2:H2)(hS3:H3)(hS4:H4):(∃C iK d1:ℝ,0<C∧∀X P₁ Ĝ T:ℝ,d1≤X→iK≤P₁→À Ĝ^(480:ℕ)≤P₁→P₁≤Ĝ→Ĝ≤Â (Ë (À X))→1≤T→T≤X/2→let Pj:=fun j:ℕ=>if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Ĝ^(j-1)*À P₁);let Qj:=fun j:ℕ=>if j=1 then Ĝ else Â ((j:ℝ)^(4*j+2)*À Ĝ^j);let ż:=(Á (1:ℕ) ⌊Ë (À X)⌋₊).filter (fun j=>Qj j≤Â (Ë (À X)));∀f:ℕ→ℂ,f 1=1→(∀m n:ℕ,f (m*n)=f m*f n)→(∀n:ℕ,‖f n‖≤1)→∀æ:ℝ,|æ|≤X→let dF:=fun s:ℝ=>∑p∈(Á 1 ⌊X⌋₊).filter Ó,(1-(f p*Æ (-Ã*s*À (p:ℝ))).re)/(p:ℝ);(∀s:ℝ,|s|≤X→dF æ≤dF s)→∀t:ℝ,t∈(if(1/8:ℝ)*À (À X)≤dF æ then ś (-T) T else{s∈ś (-T) T|À X^(1/16:ℝ)< |s-æ|})→∀ŏ:ù ℕ,ŏ⊆ż→let aB:ℕ→ℂ:=fun n=>if∀j∈ŏ,∀p:ℕ,p.Prime→p∣n→¬(Pj j≤(p:ℝ)∧(p:ℝ)≤Qj j)then 1 else 0;∀t':ℝ,|t'-t|≤À X^(1/16:ℝ)/2→(605/10000:ℝ)*À (À X)-C≤∑p∈(Á 1 ⌊X⌋₊).filter Ó,(1-(aB p*f p*Æ (-Ã*t'*À (p:ℝ))).re)/(p:ℝ)):=by
 have a0:=(main_R21 hS1 hS2 hS3 hS4);have a1:=(hS3.2.2 ((hS2.2.2.2.2 hS4.1) hS1.2.2.1)).2.1;revert a0 a1;rintro⟨ĸ,ah,ev,wb⟩⟨Ğ,ag,g2,iD⟩;refine⟨max ĸ Ğ/2+1,3,max (max ah ag) (Â 100),by positivity,?_⟩;intro X P₁ Ĝ T hX et eR jr qB jm nP Pj Qj ż f ko kn eG æ c_ dF ch t ht ŏ dG aB t' uD;have ix:ah≤X:=Ö (Ö (ä _ _) (ä _ _)) hX;have iw:ag≤X:=Ö (Ö (ß _ _) (ä _ _)) hX;have l8:Â 100≤X:=Ö (ß _ _) hX;have ln:100≤À X:=by rw[←á 100];exact Ì (Ñ 100) l8
 have eS:0<X:=ç (Ñ 100) l8;have k4:(1/2:ℝ)*dF t'≤∑p∈(Á 1 ⌊X⌋₊).filter Ó,(1-(aB p*f p*Æ (-Ã*t'*À (p:ℝ))).re)/(p:ℝ):=by
  simp only[dF,Ð];refine Ê fun p hp=>?_;have fY:(0:ℝ)<(p:ℝ):=by exact_mod_cast(Å.1 hp).2.pos
  have vB:aB p=0∨aB p=1:=by simp only[aB];split_ifs<;>simp
  have xL:‖f p*Æ (-Ã*t'*À (p:ℝ))‖≤1:=by
   rw[õ];have lN:‖Æ (-Ã*t'*À (p:ℝ))‖=1:=by
    have:-Ã*t'*À (p:ℝ)=↑(-(t'*À (p:ℝ)))*Ã:=by push_cast;ring
    rw[this,ì]
   rw[lN,ġ];exact eG p
  have g8:=ϸ vB xL;rw[←ϯ]at g8;rw[show(1/2:ℝ)*((1-(f p*Æ (-Ã*t'*À (p:ℝ))).re)/(p:ℝ))=(1-(f p*Æ (-Ã*t'*À (p:ℝ))).re)/(2*(p:ℝ))by ring];rw[Ĕ (by positivity) fY];nlinarith only[g8]
 have kG:|t|≤X/2:=by
  by_cases hM:(1/8:ℝ)*À (À X)≤dF æ;·rw[ů hM]at ht;exact(Ο.2 ht).trans nP
  ·rw[ū hM]at ht;exact(Ο.2 ht.1).trans nP
 have iR:|t'|≤X:=by
  have bW:À X^(1/16:ℝ)≤X:=by
   have h1:À X^(1/16:ℝ)≤À X:=by have:=Ô (by linarith:(1:ℝ)≤À X) (by norm_num:(1/16:ℝ)≤1);simpa using this
   have h2:=Ï (À X);rw[û eS]at h2;linarith only[h1,h2]
  have bm:|t'|≤|t|+|t'-t|:=by
   calc|t'|=|t+(t'-t)|:=by congr 1;ring
   _≤|t|+|t'-t|:=d6 _ _
  linarith
 have je:dF æ≤dF t':=ch t' iR;by_cases hM:(1/8:ℝ)*À (À X)≤dF æ
 ·have vl:0≤À (À X):=ĥ (by linarith only[ln]);have mA:0≤ max ĸ Ğ/2+1:=by positivity
  linarith only[k4,je,hM,vl,mA]
 ·rw[ū hM]at ht;have lU:À X^(1/16:ℝ)< |t-æ|:=ht.2;set α:ℝ:=t'-æ;have hD:À X^(1/16:ℝ)/2≤|α|:=by
   have bm:|t-æ|≤|t-t'|+|t'-æ|:=by exact abs_sub_le t t' æ
   rw[ϱ t t']at bm;linarith only[uD,lU,bm]
  have kv:|α|≤2*X:=by have:|t'-æ|≤|t'|+|æ|:=abs_sub t' æ;linarith only[c_,iR,this]
  have lZ:∑p∈(Á 1 ⌊X⌋₊).filter Ó,(1-|Real.cos (α*À (p:ℝ)/2)|)/(p:ℝ)≤dF t':=by
   have rR:2*∑p∈(Á 1 ⌊X⌋₊).filter Ó,(1-|Real.cos (α*À (p:ℝ)/2)|)/(p:ℝ)≤dF t'+dF æ:=by
    simp only[dF,Ð,←ċ];refine Ê fun p hp=>?_;have fY:(0:ℝ)<(p:ℝ):=by exact_mod_cast(Å.1 hp).2.pos
    have g8:=cU (eG p) (t'*À (p:ℝ)) (æ*À (p:ℝ));have qk:(t'*À (p:ℝ)-æ*À (p:ℝ))/2=α*À (p:ℝ)/2:=by simp only[α];ring
    rw[qk]at g8;simp only[d']at g8;have vJ:-Ã*t'*À (p:ℝ)=-Ã*(t'*À (p:ℝ)):=by ring
    have vI:-Ã*æ*À (p:ℝ)=-Ã*(æ*À (p:ℝ)):=by ring
    rw[vJ,vI,←add_div,mul_div_assoc'];exact Ù g8 fY.le
   linarith only[je,rR]
  have nG:(1210/10000:ℝ)*À (À X)-max ĸ Ğ≤∑p∈(Á 1 ⌊X⌋₊).filter Ó,(1-|Real.cos (α*À (p:ℝ)/2)|)/(p:ℝ):=by
   by_cases pH:|α|≤À X^(20:ℕ);·have h1:=wb X α ix hD pH;linarith only[ä ĸ Ğ,h1]
   ·push_neg at pH;have h2:=iD X α iw pH kv;linarith only[ß ĸ Ğ,h2]
  linarith only[k4,lZ,nG]
end
section
open Finset Real
open scoped Classical
set_option maxHeartbeats 800000 in lemma main_R19(hS1:H1)(hS2:H2)(hS3:H3)(hS4:H4):(∃C d1:ℝ,0<C∧∀X Z M t:ℝ,d1≤X→let PU:=Â (À X^(9799/10000:ℝ));let QU:=Â (À X/À (À X));let om:=fun m=>((Á ⌈PU⌉₊ ⌊QU⌋₊).filter (fun p=>p.Prime∧p∣m)).card;X/QU≤Z→Z≤X→0≤M→|t|≤X/2→∀g:ℕ→ℂ,g 1=1→(∀m n:ℕ,g (m*n)=g m*g n)→(∀n:ℕ,‖g n‖≤1)→(∀t':ℝ,|t'-t|≤À X^(1/16:ℝ)/2→M≤∑p∈(Á 1 ⌊X⌋₊).filter Ó,(1-(g p*Æ (-Ã*t'*À (p:ℝ))).re)/(p:ℝ))→‖∑m∈Á ⌈Z⌉₊ ⌊2*Z⌋₊,(g m/((om m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t))‖≤C*(À QU/À PU)*(Â (-M)*(M+1)+1/À X^(1/16:ℝ))):=by
 have a0:=(((hS3.2.2 ((hS2.2.2.2.2 hS4.1) hS1.2.2.1)).2.2 hS4.2.1) hS2.2.2.1);have a1:=sol_L26;revert a0 a1;rintro⟨ĸ,x₀,ev,mn⟩js;refine⟨100*ĸ*Â 1000,max (Â (Â 1000)) (max ((4*max x₀ 4)^2) (Â 10000)),by positivity,fun X Z M t hX jj oE hM ht g vA vy rq lR=>?_⟩;set PU:=Â (À X^(9799/10000:ℝ));set QU:=Â (À X/À (À X));set om:=fun m=>((Á ⌈PU⌉₊ ⌊QU⌋₊).filter (fun p=>p.Prime∧p∣m)).card;have l':Â (Â 1000)≤X:=Ö (ä _ _) hX;have tf:(4*max x₀ 4)^2≤X:=Ö (Ö (ä _ _) (ß _ _)) hX;have cm:Â 10000≤X:=Ö (Ö (ß _ _) (ß _ _)) hX;have eS:0<X:=ç (Ñ _) cm;have Ϝ:Â 1000≤À X:=by rw[←á (Â 1000)];exact Ì (Ñ _) l'
 have cl:10000≤À X:=by rw[←á 10000];exact Ì (Ñ _) cm
 have Ŋ:0<À X:=by linarith
 have ck:1000≤À (À X):=by rw[←á 1000];exact Ì (Ñ _) Ϝ
 have lz:0<À (À X):=by linarith
 have fO:À PU=À X^(9799/10000:ℝ):=á _;have ii:À QU=À X/À (À X):=á _;have cL:0<PU:=Ñ _;have go:0<QU:=Ñ _;have ŷ:1000≤À PU:=by
  rw[fO];calc(1000:ℝ)≤(Â 1000)^(9799/10000:ℝ):=by rw[Ħ (Ñ _),á];have h2:=Ģ (by norm_num:(0:ℝ)≤1000*(9799/10000:ℝ)) 3;simp[Ċ,ð]at h2;linarith
  _≤À X^(9799/10000:ℝ):=Ļ (Ñ _).le Ϝ (by norm_num)
 have ź:À PU≤À QU:=by
  rw[fO,ii,Ĥ lz];have yk:À (À X)≤À X^(201/10000:ℝ):=by
   have hu:0<À X^(201/10000:ℝ):=þ Ŋ _;have ek:À (À X^(201/10000:ℝ))=(201/10000:ℝ)*À (À X):=a4 Ŋ _;have er:=Ï (À (À X^(201/10000:ℝ)));rw[û hu]at er;set y:=(201/10000:ℝ)*À (À X);have rC:20≤y:=by simp only[y];linarith[ck]
   have s3:y^3/6≤Â y:=by
    have:=Ģ (by linarith:0≤y) 4;simp[Ċ,ð]at this;have cH:0≤y^2/2:=by positivity
    linarith only[rC,this,cH]
   have jU:Â y=À X^(201/10000:ℝ):=by rw[Ħ Ŋ];congr 1;simp only[y];ring
   rw[←jU];have kx:À (À X)=(10000/201:ℝ)*y:=by simp only[y];ring
   have rW:400≤y^2:=by nlinarith only[ck,ek,kx,rC,hu,er]
   have lX:60*y≤y^3/6:=by nlinarith only[show y^3=y*y^2 by ring,kx,rW,ck]
   linarith only[kx,s3,lX,ck]
  calc À X^(9799/10000:ℝ)*À (À X)≤À X^(9799/10000:ℝ)*À X^(201/10000:ℝ):=by gcongr
  _=À X^((9799/10000:ℝ)+(201/10000:ℝ)):=(Į Ŋ _ _).symm
  _=À X:=by norm_num
 have cI:1≤À QU/À PU:=(cN (by linarith)).2 ź;have aI:À QU≤À X/1000:=by rw[ii];exact ñ Ŋ.le (by norm_num) ck
 have aW:0<Z:=ç (by positivity) jj;have fl:(9/10:ℝ)*À X≤À Z:=by have h1:À (X/QU)≤À Z:=Ì (by positivity) jj;rw[ý eS.ne' go.ne']at h1;linarith
 have es:4*max x₀ 4≤Z:=by
  have h1:À (4*max x₀ 4)≤À Z:=by
   have db:0<4*max x₀ 4:=by positivity
   have cH:À ((4*max x₀ 4)^2)≤À X:=Ì (by positivity) tf;rw[η]at cH;push_cast at cH;linarith only[ŷ,ź,aI,fl,cH]
  exact(Ϧ (by positivity) aW).1 h1
 set T:=À X^(1/16:ℝ)/2;set Δ:=À (À QU/À PU)+1000;have oW:0≤Δ:=by have:0≤À (À QU/À PU):=ĥ cI;linarith
 have qq:1≤T:=by
  have h1:(2:ℝ)≤À X^(1/16:ℝ):=by
   have wq:(2:ℝ)^(16:ℕ)≤À X:=by
    have tX:(2:ℝ)^(16:ℕ)=65536:=by norm_num
    have lP:(65536:ℝ)≤Â 1000:=by have:=Ģ (by norm_num:(0:ℝ)≤1000) 4;simp[Ċ,ð]at this;linarith
    linarith
   calc(2:ℝ)=((2:ℝ)^(16:ℕ))^(1/16:ℝ):=by rw[←ĺ,←ϭ (by norm_num)];norm_num
   _≤À X^(1/16:ℝ):=Ļ (by positivity) wq (by norm_num)
  simp only[T];linarith
 have jq:4≤PU:=by have:=Ï (À PU);rw[û cL]at this;linarith
 have ka:PU≤QU:=(Ϧ cL go).1 ź;have lb:∑p∈(Á ⌈PU⌉₊ ⌊QU⌋₊).filter Ó,(1:ℝ)/(p:ℝ)≤À (À QU/À PU)+10:=by
  set a:=⌈PU⌉₊-1;set b:=⌊QU⌋₊;have nM:2≤a:=by
   have h4:4≤⌈PU⌉₊:=by exact_mod_cast Ö jq (ŕ PU)
   omega
  have bM:a≤b:=by
   have h1:⌈PU⌉₊-1≤⌊PU⌋₊:=by
    have p7:PU-1<(⌊PU⌋₊:ℝ):=Ž PU;have zQ:(⌈PU⌉₊:ℝ)<PU+1:=bD cL.le;have:(⌈PU⌉₊:ℝ)-1<(⌊PU⌋₊:ℝ)+1:=by linarith
    have nj:⌈PU⌉₊-1<⌊PU⌋₊+1:=by
     have b7:1≤⌈PU⌉₊:=by omega
     exact_mod_cast(by rw[ņ b7];push_cast;linarith:((⌈PU⌉₊-1:ℕ):ℝ)<((⌊PU⌋₊+1:ℕ):ℝ))
    omega
   exact h1.trans (Ť ka)
  have Ŭ:(Á ⌈PU⌉₊ ⌊QU⌋₊).filter Ó⊆(Ø a b).filter Ó:=by intro p hp;simp only[Å,Ä,Ĉ,a,b]at hp⊢;exact⟨⟨by omega,hp.1.2⟩,hp.2⟩
  have hm:=js _ _ nM bM;rw[Ο]at hm;have te:PU/2≤(a:ℝ):=by
   have h1:PU≤(⌈PU⌉₊:ℝ):=ŕ PU;have b7:1≤⌈PU⌉₊:=by omega
   have h2:(a:ℝ)=(⌈PU⌉₊:ℝ)-1:=by simp[a,ņ b7]
   linarith only[jq,h1,h2]
  have tb:(b:ℝ)≤QU:=ü go.le;have gL:À PU/2≤À (a:ℝ):=by
   have h1:À (PU/2)≤À (a:ℝ):=Ì (by positivity) te;rw[ý cL.ne' (by norm_num)]at h1;have bY:À 2≤1:=by linarith only[Õ (by norm_num:(0:ℝ)<2)]
   linarith only[ŷ,h1,bY]
  have lh:À (b:ℝ)≤À QU:=Ì (by exact_mod_cast(by omega:0<b)) tb;have t6:À (À (b:ℝ)/À (a:ℝ))≤À (À QU/À PU)+1:=by
   have h1:À (b:ℝ)/À (a:ℝ)≤2*(À QU/À PU):=by
    rw[Ā (by linarith)];have:2*(À QU/À PU)*À (a:ℝ)≥À QU:=by
     have:0≤À QU/À PU:=by positivity
     calc 2*(À QU/À PU)*À (a:ℝ)≥2*(À QU/À PU)*(À PU/2):=by gcongr
     _=À QU:=by field_simp[(by linarith only[ŷ]:À PU≠0)]
    linarith only[lh,this]
   have h2:À (À (b:ℝ)/À (a:ℝ))≤À (2*(À QU/À PU)):=Ì (Ζ (ě (by exact_mod_cast(by omega:1<b))) (by linarith only[ŷ,gL])) h1;rw[c0 (by norm_num) (by positivity)]at h2;have bY:À 2≤1:=by linarith only[Õ (by norm_num:(0:ℝ)<2)]
   linarith
  have qb:160/À (a:ℝ)≤1:=by rw[Ņ (by linarith)];linarith only[ŷ,gL]
  calc∑p∈(Á ⌈PU⌉₊ ⌊QU⌋₊).filter Ó,(1:ℝ)/(p:ℝ)≤∑p∈(Ø a b).filter Ó,(1:ℝ)/(p:ℝ):=Î Ŭ (fun _ _ _=>by positivity)
  _≤À (À (b:ℝ)/À (a:ℝ))+160/À (a:ℝ):=by linarith only[hm.2,hm]
  _≤À (À QU/À PU)+10:=by linarith
 have fk:∀u:ℕ,⌈Z⌉₊-1≤u→∑p∈(Ø u ⌊X⌋₊).filter Ó,(1:ℝ)/(p:ℝ)≤10:=by
  intro u hu;by_cases bK:u≤⌊X⌋₊
  ·have fT:Z/2≤(u:ℝ):=by
    have h1:Z≤(⌈Z⌉₊:ℝ):=ŕ Z;have yw:2≤⌈Z⌉₊:=by
     have:(2:ℝ)≤(⌈Z⌉₊:ℝ):=by linarith only[ß x₀ 4,es,h1]
     exact_mod_cast this
    have h2:(⌈Z⌉₊-1:ℕ)≤u:=hu;have h3:((⌈Z⌉₊-1:ℕ):ℝ)≤(u:ℝ):=by exact_mod_cast h2
    rw[ņ (by omega)]at h3;push_cast at h3;linarith only[ß x₀ 4,es,h1,h3]
   have uA:2≤u:=by
    have:(2:ℝ)≤(u:ℝ):=by linarith[ß x₀ 4]
    exact_mod_cast this
   have hm:=js _ _ uA bK;rw[Ο]at hm;have dc:À X/2≤À (u:ℝ):=by
    have h1:À (Z/2)≤À (u:ℝ):=Ì (by positivity) fT;rw[ý aW.ne' (by norm_num)]at h1;have bY:À 2≤1:=by linarith only[Õ (by norm_num:(0:ℝ)<2)]
    linarith only[ŷ,ź,aI,fl,h1,bY]
   have lm:À (⌊X⌋₊:ℝ)≤À X:=Ì (by exact_mod_cast(by omega:0<⌊X⌋₊)) (ü eS.le);have m_:À (À (⌊X⌋₊:ℝ)/À (u:ℝ))≤1:=by
    have h1:À (⌊X⌋₊:ℝ)/À (u:ℝ)≤2:=by rw[Ā (by linarith only[ŷ,ź,aI,dc])];linarith only[dc,lm]
    calc À (À (⌊X⌋₊:ℝ)/À (u:ℝ))≤À 2:=Ì (Ζ (ě (by exact_mod_cast(by omega:1<⌊X⌋₊))) (by linarith only[ŷ,ź,aI,dc])) h1
    _≤1:=by linarith only[Õ (by norm_num:(0:ℝ)<2)]
   have qb:160/À (u:ℝ)≤1:=by rw[Ņ (by linarith only[ŷ,ź,aI,dc])];linarith only[ŷ,ź,aI,dc]
   linarith only[hm.2,hm,m_,qb]
  ·have cJ:Ø u ⌊X⌋₊=∅:=Finset.Ioc_eq_empty (by omega);simp[cJ]
 set A:=⌈Z⌉₊;set B:=⌊2*Z⌋₊;have qX:2≤A:=by have:(2:ℝ)≤(A:ℝ):=Ö (by linarith[ß x₀ 4]) (ŕ Z);exact_mod_cast this
 have oN:A≤B:=by
  have h1:(A:ℝ)<Z+1:=bD aW.le;have h2:2*Z-1<(B:ℝ):=Ž (2*Z);have h3:(A:ℝ)<(B:ℝ)+1:=by linarith[ß x₀ 4]
  have h4:A<B+1:=by exact_mod_cast(by push_cast;linarith:(A:ℝ)<((B+1:ℕ):ℝ))
  omega
 have gh:∑m∈Á A B,(g m/((om m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t))=∫α in(0:ℝ)..1,∑m∈Á A B,((α:ℂ)^om m*g m*(m:ℂ)^(-Ã*t))/(m:ℂ):=by
  rw[intervalIntegral.integral_finset_sum]
  ·refine Ç rfl fun m hm=>?_;have ic:0< m:=by have:=(Ä.1 hm).1;omega
   have pL:(m:ℂ)≠0:=by exact_mod_cast ic.ne'
   have lY:(m:ℂ)^(-(1+Ã*t))=(m:ℂ)^(-Ã*t)/(m:ℂ):=by rw[ā pL,ā pL,Œ,show(m:ℂ)⁻¹=Æ (-Ź (m:ℂ))by rw[Complex.exp_neg,Complex.exp_log pL],←Ę];congr 1;ring
   have r2:(fun α:ℝ=>((α:ℂ)^om m*g m*(m:ℂ)^(-Ã*t))/(m:ℂ))=fun α:ℝ=>(α:ℂ)^om m*(g m*(m:ℂ)^(-Ã*t)/(m:ℂ)):=by funext α;ring
   rw[r2,intervalIntegral.integral_mul_const,c7,lY];ring
  ·intro m _;exact(Continuous.intervalIntegrable (by fun_prop) 0 1)
 rw[gh];have g8:∀α∈Set.uIoc (0:ℝ) 1,‖∑m∈Á A B,((α:ℂ)^om m*g m*(m:ℂ)^(-Ã*t))/(m:ℂ)‖≤100*ĸ*Â 1000*(À QU/À PU)*(Â (-M)*(M+1)+1/À X^(1/16:ℝ)):=by
  intro α n8;rw[Set.uIoc_of_le (by norm_num:(0:ℝ)≤1)]at n8;have mV:0≤α:=n8.1.le;have oU:α≤1:=n8.2;let h:ℕ→ℂ:=fun n=>if n=0 then 0 else(α:ℂ)^om n*g n*(n:ℂ)^(-Ã*t);have yu:h 1=1:=by
   simp only[h,one_ne_zero,ite_false,vA,dp,Complex.one_cpow,ġ];have u2:om 1=0:=by simp only[om,dN,Ř];intro p _⟨hp,hd⟩;exact hp.not_dvd_one hd
   simp[u2]
  have sJ:∀m n:ℕ,Nat.Coprime m n→h (m*n)=h m*h n:=by
   intro m n l0;by_cases dy:m=0;·subst dy;simp[h]
   ·by_cases eD:n=0;·subst eD;simp[h]
    ·have vd:m*n≠0:=cZ dy eD;have pD:om (m*n)=om m+om n:=dQ ⌈PU⌉₊ ⌊QU⌋₊ m n l0;simp only[h,dy,eD,vd,ite_false,pD,pow_add,vy m n];have lY:((m*n:ℕ):ℂ)^(-Ã*t)=(m:ℂ)^(-Ã*t)*(n:ℂ)^(-Ã*t):=by
      have ic:(0:ℝ)< m:=by exact_mod_cast đ dy
      have ϩ:(0:ℝ)<n:=by exact_mod_cast đ eD
      rw[bT,show(m:ℂ)=((m:ℝ):ℂ)by push_cast;rfl,show(n:ℂ)=((n:ℝ):ℂ)by push_cast;rfl,Complex.mul_cpow_ofReal_nonneg ic.le ϩ.le]
     rw[lY];ring
  have vv:∀n:ℕ,‖h n‖≤1:=fun n=>by
   by_cases eD:n=0;·simp[h,eD]
   ·simp only[h,eD,ite_false,õ,norm_pow,Č,Ş,Ĭ mV];have yJ:‖(n:ℂ)^(-Ã*t)‖=1:=by
     have ϩ:(0:ℝ)<n:=by exact_mod_cast đ eD
     have yb:(n:ℂ)≠0:=by exact_mod_cast ϩ.ne'
     rw[ā yb,←Ĳ,←Τ ϩ.le];have:(À n:ℂ)*(-Ã*t)=↑(-(t*À n))*Ã:=by push_cast;ring
     rw[this,ì]
    rw[yJ,ġ];calc α^om n*‖g n‖≤1*1:=Ľ (pow_le_one₀ mV oU) (rq n) (ē _) (by norm_num)
    _=1:=Ŕ 1
  set M':=max 0 (M-Δ);have mc:∀N:ℕ,A-1≤N→N≤B→‖∑n∈Á 1 N,h n‖≤ĸ*(N:ℝ)*(Â (-M')*(M'+1)+1/T):=by
   intro N wa y2;have oH:Z/2≤(N:ℝ):=by
    have h1:Z≤(A:ℝ):=ŕ Z;have h2:((A-1:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast wa
    rw[ņ (by omega)]at h2;push_cast at h2;linarith only[ß x₀ 4,es,h1,h2]
   have tv:x₀≤(N:ℝ):=by linarith only[ä x₀ 4,es,oH]
   have mh:(N:ℝ)≤2*Z:=(by exact_mod_cast y2:(N:ℝ)≤(B:ℝ)).trans (ü (by positivity));have iy:T≤À (N:ℝ):=by
    have lt:À X/2≤À (N:ℝ):=by
     have h1:À (Z/2)≤À (N:ℝ):=Ì (by positivity) oH;rw[ý aW.ne' (by norm_num)]at h1;have bY:À 2≤1:=by linarith[Õ (by norm_num:(0:ℝ)<2)]
     linarith only[ŷ,ź,aI,fl,h1,bY]
    have dT:À X^(1/16:ℝ)≤À X:=by
     calc À X^(1/16:ℝ)≤À X^(1:ℝ):=Ô (by linarith only[ŷ,ź,aI]) (by norm_num)
     _=À X:=eA _
    simp only[T];linarith only[lt,dT]
   have nF:∀τ:ℝ,|τ|≤T→M'≤∑p∈(Á 1 ⌊(N:ℝ)⌋₊).filter Ó,(1-(h p*Æ (-Ã*τ*À (p:ℝ))).re)/(p:ℝ):=by
    intro τ xI;rw[aF];by_cases qH:M≤Δ
    ·simp only[M',max_eq_left (by linarith only[qH]:M-Δ≤0)];refine ô fun p _=>Ξ ?_ (ë p);have jU:(h p*Æ (-Ã*τ*À (p:ℝ))).re≤1:=by
      calc(h p*Æ (-Ã*τ*À (p:ℝ))).re≤‖h p*Æ (-Ã*τ*À (p:ℝ))‖:=Ρ _
      _=‖h p‖*‖Æ (↑(-(τ*À (p:ℝ)))*Ã)‖:=by rw[õ];congr 2;push_cast;ring
      _=‖h p‖:=by rw[ì,ġ]
      _≤1:=vv p
     linarith only[jU]
    ·push_neg at qH;simp only[M',max_eq_right (by linarith only[qH]:0≤M-Δ)];have ux:|(t+τ)-t|≤À X^(1/16:ℝ)/2:=by simpa[add_sub_cancel_left,T]using xI
     have ty:=lR (t+τ) ux;have fc:∀p:ℕ,0≤(1-(g p*Æ (-Ã*(t+τ)*À (p:ℝ))).re)/(p:ℝ):=fun p=>by
      refine Ξ ?_ (ë p);have jU:(g p*Æ (-Ã*(t+τ)*À (p:ℝ))).re≤1:=by
       calc _≤‖g p*Æ (-Ã*(t+τ)*À (p:ℝ))‖:=Ρ _
       _=‖g p‖*‖Æ (↑(-((t+τ)*À (p:ℝ)))*Ã)‖:=by rw[õ];congr 2;push_cast;ring
       _=‖g p‖:=by rw[ì,ġ]
       _≤1:=rq p
      linarith only[jU]
     have hJ:∀p:ℕ,0≤(1-(h p*Æ (-Ã*τ*À (p:ℝ))).re)/(p:ℝ):=fun p=>by
      refine Ξ ?_ (ë p);have jU:(h p*Æ (-Ã*τ*À (p:ℝ))).re≤1:=by
       calc _≤‖h p*Æ (-Ã*τ*À (p:ℝ))‖:=Ρ _
       _=‖h p‖*‖Æ (↑(-(τ*À (p:ℝ)))*Ã)‖:=by rw[õ];congr 2;push_cast;ring
       _=‖h p‖:=by rw[ì,ġ]
       _≤1:=vv p
      linarith only[jU]
     have lS:∀p∈(Á 1 (min N ⌊X⌋₊)).filter Ó,(1-(g p*Æ (-Ã*(t+τ)*À (p:ℝ))).re)/(p:ℝ)-(1-(h p*Æ (-Ã*τ*À (p:ℝ))).re)/(p:ℝ)≤ if p∈Á ⌈PU⌉₊ ⌊QU⌋₊then(1:ℝ)/(p:ℝ)else 0:=by
      intro p hp;have g9:p.Prime:=(Å.1 hp).2;have fY:(0:ℝ)<(p:ℝ):=by exact_mod_cast g9.pos
      have rg:(p:ℂ)≠0:=by exact_mod_cast g9.ne_zero
      set z:ℂ:=g p*Æ (-Ã*(t+τ)*À (p:ℝ));have ys:h p*Æ (-Ã*τ*À (p:ℝ))=(α:ℂ)^om p*z:=by
       simp only[h,g9.ne_zero,ite_false,z];rw[ā rg,←Ĳ,←Τ fY.le];have be:Æ ((À (p:ℝ):ℂ)*(-Ã*t))*Æ (-Ã*τ*(À (p:ℝ):ℂ))=Æ (-Ã*(t+τ)*(À (p:ℝ):ℂ)):=by rw[←Ę];congr 1;push_cast;ring
       calc(α:ℂ)^om p*g p*Æ ((À (p:ℝ):ℂ)*(-Ã*t))*Æ (-Ã*τ*(À (p:ℝ):ℂ))=(α:ℂ)^om p*g p*(Æ ((À (p:ℝ):ℂ)*(-Ã*t))*Æ (-Ã*τ*(À (p:ℝ):ℂ))):=by ring
       _=(α:ℂ)^om p*(g p*Æ (-Ã*(t+τ)*(À (p:ℝ):ℂ))):=by rw[be];ring
      have oa:(h p*Æ (-Ã*τ*À (p:ℝ))).re=α^om p*z.re:=by rw[ys,←d_,Complex.re_ofReal_mul]
      have oZ:|z.re|≤1:=by
       calc|z.re|≤‖z‖:=Υ z
       _=‖g p‖*‖Æ (↑(-((t+τ)*À (p:ℝ)))*Ã)‖:=by simp only[z,õ];congr 2;push_cast;ring
       _=‖g p‖:=by rw[ì,ġ]
       _≤1:=rq p
      split_ifs with jr;·rw[oa,←sub_div];refine Ù ?_ fY.le;have dT:0≤α^om p∧α^om p≤1:=⟨pow_nonneg mV _,pow_le_one₀ mV oU⟩;have xK:=Ο.1 oZ;nlinarith only[xK,dT]
      ·have u3:om p=0:=by simp only[om,dN,Ř];intro q hq⟨uP,g7⟩;have uS:q=p:=(Ŵ uP g9).1 g7;exact jr (uS▸hq)
       rw[oa,u3,pow_zero,Ŕ,aY]
     have l9:∑p∈(Á 1 ⌊X⌋₊).filter Ó,(1-(g p*Æ (-Ã*(t+τ)*À (p:ℝ))).re)/(p:ℝ)≤(∑p∈(Á 1 (min N ⌊X⌋₊)).filter Ó,(1-(g p*Æ (-Ã*(t+τ)*À (p:ℝ))).re)/(p:ℝ))+(∑p∈(Ø N ⌊X⌋₊).filter Ó,(2:ℝ)/(p:ℝ)):=by
      have Ŭ:(Á 1 ⌊X⌋₊).filter Ó⊆(Á 1 (min N ⌊X⌋₊)).filter Ó∪(Ø N ⌊X⌋₊).filter Ó:=by
       intro p hp;simp only[ģ,Å,Ä,Ĉ]at hp⊢;by_cases bK:p≤N;·left;exact⟨⟨hp.1.1,le_min bK hp.1.2⟩,hp.2⟩
       ·right;exact⟨⟨by omega,hp.1.2⟩,hp.2⟩
      calc∑p∈(Á 1 ⌊X⌋₊).filter Ó,(1-(g p*Æ (-Ã*(t+τ)*À (p:ℝ))).re)/(p:ℝ)≤∑p∈(Á 1 (min N ⌊X⌋₊)).filter Ó∪(Ø N ⌊X⌋₊).filter Ó,(1-(g p*Æ (-Ã*(t+τ)*À (p:ℝ))).re)/(p:ℝ):=Î Ŭ (fun p _ _=>fc p)
      _≤(∑p∈(Á 1 (min N ⌊X⌋₊)).filter Ó,(1-(g p*Æ (-Ã*(t+τ)*À (p:ℝ))).re)/(p:ℝ))+(∑p∈(Ø N ⌊X⌋₊).filter Ó,(1-(g p*Æ (-Ã*(t+τ)*À (p:ℝ))).re)/(p:ℝ)):=by have hi:=cS (s₁:=(Á 1 (min N ⌊X⌋₊)).filter Ó) (s₂:=(Ø N ⌊X⌋₊).filter Ó) (f:=fun p:ℕ=>(1-(g p*Æ (-Ã*(t+τ)*À (p:ℝ))).re)/(p:ℝ));have h_:0≤∑p∈(Á 1 (min N ⌊X⌋₊)).filter Ó∩(Ø N ⌊X⌋₊).filter Ó,(1-(g p*Æ (-Ã*(t+τ)*À (p:ℝ))).re)/(p:ℝ):=ô fun p _=>fc p;linarith only[hi,h_]
      _≤(∑p∈(Á 1 (min N ⌊X⌋₊)).filter Ó,(1-(g p*Æ (-Ã*(t+τ)*À (p:ℝ))).re)/(p:ℝ))+(∑p∈(Ø N ⌊X⌋₊).filter Ó,(2:ℝ)/(p:ℝ)):=by
       refine Ķ cc (Ê fun p _=>?_);have rB:-1≤(g p*Æ (-Ã*(t+τ)*À (p:ℝ))).re:=by
        have:=(Ο.1 (Υ (g p*Æ (-Ã*(t+τ)*À (p:ℝ))))).1;have cj:‖g p*Æ (-Ã*(t+τ)*À (p:ℝ))‖≤1:=by
         calc _=‖g p‖*‖Æ (↑(-((t+τ)*À (p:ℝ)))*Ã)‖:=by rw[õ];congr 2;push_cast;ring
         _=‖g p‖:=by rw[ì,ġ]
         _≤1:=rq p
        linarith only[this,cj]
       exact Ù (by linarith only[rB]) (ë p)
     have jN:(∑p∈(Á 1 (min N ⌊X⌋₊)).filter Ó,(1-(g p*Æ (-Ã*(t+τ)*À (p:ℝ))).re)/(p:ℝ))-(∑p∈(Á 1 (min N ⌊X⌋₊)).filter Ó,(1-(h p*Æ (-Ã*τ*À (p:ℝ))).re)/(p:ℝ))≤∑p∈(Á ⌈PU⌉₊ ⌊QU⌋₊).filter Ó,(1:ℝ)/(p:ℝ):=by
      rw[←ú];calc _≤∑p∈(Á 1 (min N ⌊X⌋₊)).filter Ó,(if p∈Á ⌈PU⌉₊ ⌊QU⌋₊then(1:ℝ)/(p:ℝ)else 0):=Ê lS
      _=∑p∈((Á 1 (min N ⌊X⌋₊)).filter Ó).filter (fun p=>p∈Á ⌈PU⌉₊ ⌊QU⌋₊),(1:ℝ)/(p:ℝ):=(ĝ _ _).symm
      _≤∑p∈(Á ⌈PU⌉₊ ⌊QU⌋₊).filter Ó,(1:ℝ)/(p:ℝ):=by refine Î (fun p hp=>?_) (fun _ _ _=>by positivity);simp only[Å]at hp⊢;exact⟨hp.2,hp.1.2⟩
     have pa:∑p∈(Á 1 (min N ⌊X⌋₊)).filter Ó,(1-(h p*Æ (-Ã*τ*À (p:ℝ))).re)/(p:ℝ)≤∑p∈(Á 1 N).filter Ó,(1-(h p*Æ (-Ã*τ*À (p:ℝ))).re)/(p:ℝ):=by refine Î (fun p hp=>?_) (fun p _ _=>hJ p);simp only[Å,Ä]at hp⊢;exact⟨⟨hp.1.1,hp.1.2.trans (min_le_left _ _)⟩,hp.2⟩
     have o7:∑p∈(Ø N ⌊X⌋₊).filter Ó,(2:ℝ)/(p:ℝ)≤20:=by
      have wo:∑p∈(Ø N ⌊X⌋₊).filter Ó,(2:ℝ)/(p:ℝ)=2*∑p∈(Ø N ⌊X⌋₊).filter Ó,(1:ℝ)/(p:ℝ):=by rw[Ð];refine Ç rfl fun p _=>by ring
      rw[wo];linarith only[fk N wa,fk,wa]
     have qK:M≤∑p∈(Á 1 ⌊X⌋₊).filter Ó,(1-(g p*Æ (-Ã*((t:ℂ)+(τ:ℂ))*À (p:ℝ))).re)/(p:ℝ):=by simpa only[Complex.ofReal_add]using ty
     have lI:M-(À (À QU/À PU)+1000)≤∑p∈(Á 1 N).filter Ó,(1-(h p*Æ (-Ã*τ*À (p:ℝ))).re)/(p:ℝ):=by linarith only[qK,l9,jN,pa,o7,lb]
     simpa only[Δ]using lI
   have uM:=mn (N:ℝ) T M' tv qq iy (ä _ _) h yu sJ vv nF;rwa[aF]at uM
  have l3:∑m∈Á A B,((α:ℂ)^om m*g m*(m:ℂ)^(-Ã*t))/(m:ℂ)=∑m∈Á A B,h m/(m:ℂ):=by
   refine Ç rfl fun m hm=>?_;have dy:m≠0:=by have:=(Ä.1 hm).1;omega
   simp[h,dy]
  rw[l3,eO h qX oN];set bj:=ĸ*(Â (-M')*(M'+1)+1/T);have ew:0≤bj:=by positivity
  have cG:‖(∑n∈Á 1 B,h n)/(B:ℂ)‖≤bj:=by
   rw[Ţ,é];have tQ:(0:ℝ)<(B:ℝ):=by exact_mod_cast(by omega:0<B)
   rw[Ā tQ];have:=mc B (by omega) cc;linarith only[show ĸ*(B:ℝ)*(Â (-M')*(M'+1)+1/T)=bj*(B:ℝ)by simp only[bj];ring,this]
  have dS:‖(∑n∈Á 1 (A-1),h n)/(A:ℂ)‖≤bj:=by
   rw[Ţ,é];have ea:(0:ℝ)<(A:ℝ):=by exact_mod_cast(by omega:0<A)
   rw[Ā ea];have h1:=mc (A-1) cc (by omega);have vo:((A-1:ℕ):ℝ)≤(A:ℝ):=by exact_mod_cast a5 A 1
   calc‖∑n∈Á 1 (A-1),h n‖≤bj*((A-1:ℕ):ℝ):=by linarith only[show ĸ*((A-1:ℕ):ℝ)*(Â (-M')*(M'+1)+1/T)=bj*((A-1:ℕ):ℝ)by simp only[bj];ring,h1]
   _≤bj*(A:ℝ):=É vo ew
  have eB:‖∑m∈Á A (B-1),(∑n∈Á 1 m,h n)*(1/(m:ℂ)-1/((m+1:ℕ):ℂ))‖≤2*bj:=by
   calc _≤∑m∈Á A (B-1),‖(∑n∈Á 1 m,h n)*(1/(m:ℂ)-1/((m+1:ℕ):ℂ))‖:=ą _ _
   _≤∑m∈Á A (B-1),(bj/(m:ℝ)):=by
    refine Ê fun m hm=>?_;have vg:A≤ m:=(Ä.1 hm).1;have wS:m≤B-1:=(Ä.1 hm).2;have dy:(0:ℝ)<(m:ℝ):=by exact_mod_cast(by omega:0< m)
    have pL:(m:ℂ)≠0:=by exact_mod_cast(by omega:m≠0)
    have vh:((m+1:ℕ):ℂ)≠0:=by exact_mod_cast(by omega:m+1≠0)
    have Ϡ:(1:ℂ)/(m:ℂ)-1/((m+1:ℕ):ℂ)=1/((m:ℂ)*((m+1:ℕ):ℂ)):=by field_simp[pL,vh];push_cast;ring
    rw[õ,Ϡ,Ţ,bS,õ,é,é];have yX:=mc m (by omega) (by omega);have vZ:‖∑n∈Á 1 m,h n‖≤bj*(m:ℝ):=by linarith only[show ĸ*(m:ℝ)*(Â (-M')*(M'+1)+1/T)=bj*(m:ℝ)by simp only[bj];ring,yX]
    calc‖∑n∈Á 1 m,h n‖*(1/((m:ℝ)*((m+1:ℕ):ℝ)))≤(bj*(m:ℝ))*(1/((m:ℝ)*((m+1:ℕ):ℝ))):=Ú vZ (by positivity)
    _=bj/((m+1:ℕ):ℝ):=by field_simp[dy.ne']
    _≤bj/(m:ℝ):=ñ ew dy (by exact_mod_cast ϝ m)
   _≤∑_m∈Á A (B-1),(bj/(A:ℝ)):=Ê fun m hm=>ñ ew (by exact_mod_cast(by omega:0<A)) (by exact_mod_cast(Ä.1 hm).1)
   _=((Á A (B-1)).card:ℝ)*(bj/(A:ℝ)):=by simp
   _≤(2*(A:ℝ))*(bj/(A:ℝ)):=by
    have Ψ:((Á A (B-1)).card:ℝ)≤2*(A:ℝ):=by
     have h1:(Á A (B-1)).card≤B:=by rw[Ň];omega
     have h2:(B:ℝ)≤2*Z:=ü (by positivity);have h3:Z≤(A:ℝ):=ŕ Z;calc((Á A (B-1)).card:ℝ)≤(B:ℝ):=by exact_mod_cast h1
     _≤2*(A:ℝ):=by linarith only[h2,h3]
    exact Ú Ψ (by positivity)
   _=2*bj:=by
    have ea:(A:ℝ)≠0:=by exact_mod_cast(by omega:A≠0)
    field_simp[ea]
  have bm:‖(∑n∈Á 1 B,h n)/(B:ℂ)-(∑n∈Á 1 (A-1),h n)/(A:ℂ)+∑m∈Á A (B-1),(∑n∈Á 1 m,h n)*(1/(m:ℂ)-1/((m+1:ℕ):ℂ))‖≤4*bj:=by have h1:=aK ((∑n∈Á 1 B,h n)/(B:ℂ)-(∑n∈Á 1 (A-1),h n)/(A:ℂ)) (∑m∈Á A (B-1),(∑n∈Á 1 m,h n)*(1/(m:ℂ)-1/((m+1:ℕ):ℂ)));have h2:=cY ((∑n∈Á 1 B,h n)/(B:ℂ)) ((∑n∈Á 1 (A-1),h n)/(A:ℂ));linarith only[cG,dS,eB,h1,h2]
  have ny:Â Δ=Â 1000*(À QU/À PU):=by simp only[Δ,ļ,û (ç zero_lt_one cI)];ring
  have c':=dz hM oW;rw[ny]at c';have zB:1/T=2*(1/À X^(1/16:ℝ)):=by simp only[T];field_simp[(þ Ŋ _).ne']
  have mB:4*bj≤100*ĸ*Â 1000*(À QU/À PU)*(Â (-M)*(M+1)+1/À X^(1/16:ℝ)):=by
   simp only[bj];have h1:Â (-M')*(M'+1)+1/T≤2*Â 1000*(À QU/À PU)*(Â (-M)*(M+1)+1/À X^(1/16:ℝ)):=by
    have lP:(1:ℝ)≤Â 1000:=υ (by norm_num);have oe:0≤Â (-M)*(M+1):=by positivity
    have r5:0≤1/À X^(1/16:ℝ):=by positivity
    have q2:1/T≤2*Â 1000*(À QU/À PU)*(1/À X^(1/16:ℝ)):=by
     rw[zB];have:1≤Â 1000*(À QU/À PU):=by nlinarith only[cI,lP]
     nlinarith only[r5,this]
    have k1:0≤Â 1000*(À QU/À PU):=by positivity
    have m8:Â (-M')*(M'+1)≤2*Â 1000*(À QU/À PU)*(Â (-M)*(M+1)):=by nlinarith only[c',oe,k1]
    linarith only[q2,m8]
   nlinarith only[ew,ev,h1]
  exact bm.trans mB
 have hb:=ar g8;rw[sub_zero,Ĭ (by norm_num:(0:ℝ)≤1),ġ]at hb;exact hb
end
section
open Finset
open scoped Classical
set_option maxHeartbeats 800000 in lemma main_R15(hS1:H1)(hS2:H2)(hS3:H3)(hS4:H4):(∃C iK d1:ℝ,0<C∧∀X P₁ Ĝ T:ℝ,d1≤X→iK≤P₁→À Ĝ^(480:ℕ)≤P₁→P₁≤Ĝ→Ĝ≤Â (Ë (À X))→1≤T→T≤X/2→let Pj:ℕ→ℝ:=fun j=>if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Ĝ^(j-1)*À P₁);let Qj:ℕ→ℝ:=fun j=>if j=1 then Ĝ else Â ((j:ℝ)^(4*j+2)*À Ĝ^j);let Ĩ:Set ℕ:={n|∀j:ℕ,1≤j→Qj j≤Â (Ë (À X))→∃p:ℕ,p.Prime∧p∣n∧Pj j≤(p:ℝ)∧(p:ℝ)≤Qj j};let PU:ℝ:=Â (À X^(9799/10000:ℝ));let QU:ℝ:=Â (À X/À (À X));let HU:ℝ:=À X^(201/10000:ℝ);let IU:ù ℕ:=Á ⌊HU*À PU⌋₊ ⌊HU*À QU⌋₊;let ax:ℕ→ℕ:=fun m=>((Á ⌈PU⌉₊ ⌊QU⌋₊).filter (fun p=>p.Prime∧p∣m)).card;∀f:ℕ→ℂ,f 1=1→(∀m n:ℕ,f (m*n)=f m*f n)→(∀n:ℕ,‖f n‖≤1)→∀æ:ℝ,|æ|≤X→(∀t:ℝ,|t|≤X→∑p∈(Á 1 ⌊X⌋₊).filter Ó,(1-(f p*Æ (-Ã*æ*À (p:ℝ))).re)/(p:ℝ)≤∑p∈(Á 1 ⌊X⌋₊).filter Ó,(1-(f p*Æ (-Ã*t*À (p:ℝ))).re)/(p:ℝ))→let q9:ℝ:=∑p∈(Á 1 ⌊X⌋₊).filter Ó,(1-(f p*Æ (-Ã*æ*À (p:ℝ))).re)/(p:ℝ);let bQ:Set ℝ:=if(1/8:ℝ)*À (À X)≤q9 then ś (-T) T else{t∈ś (-T) T|À X^(1/16:ℝ)< |t-æ|};let gu:ℕ→ℝ→ℂ:=fun v t=>∑m∈Á ⌈X*Â (-(v:ℝ)/HU)⌉₊ ⌊2*X*Â (-(v:ℝ)/HU)⌋₊,(Ĩ.indicator f m/((ax m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t));∀v∈IU,∀t∈bQ,‖gu v t‖≤C*(À QU/(À X^(604/10000:ℝ)*À PU))):=by
 have a0:=(main_R18 hS1 hS2 hS3 hS4);have a1:=(main_R19 hS1 hS2 hS3 hS4);revert a0 a1;rintro⟨ĸ,jD,ah,ev,tI⟩⟨Ğ,ag,g2,mn⟩;set oO:=Â (Â (max (200*ĸ+1000000) 1000000));refine⟨Ğ*(2:ℝ)^(2^10000)*(2*Â ĸ+1),max jD 3,max (max ah ag) oO,by positivity,?_⟩;intro X P₁ Ĝ T hX et eR jr qB jm nP Pj Qj Ĩ PU QU HU IU ax f ko kn eG æ c_ ch q9 bQ gu v hv t ht;have ix:ah≤X:=Ö (Ö (ä _ _) (ä _ _)) hX;have iw:ag≤X:=Ö (Ö (ß _ _) (ä _ _)) hX;have jk:oO≤X:=Ö (ß _ _) hX;have v9:jD≤P₁:=Ö (ä _ _) et;have xg:3≤P₁:=Ö (ß _ _) et;have Ŗ:Â (max (200*ĸ+1000000) 1000000)≤À X:=by rw[←á (Â _)];exact Ì (Ñ _) jk
 have σ:max (200*ĸ+1000000) 1000000≤À (À X):=by rw[←á (max _ _)];exact Ì (Ñ _) Ŗ
 have su:(1000000:ℝ)≤À (À X):=Ö (ß _ _) σ;have ud:200*ĸ+1000000≤À (À X):=Ö (ä _ _) σ;have ï:0<À X:=ç (Ñ _) Ŗ;have oF:Â 16≤X:=by
  have h1:(16:ℝ)≤À X:=by
   have:(16:ℝ)≤Â 1000000:=by linarith[Ï (1000000:ℝ)]
   exact this.trans ((ö.2 (ß _ _)).trans Ŗ)
  have eS:0<X:=ç (Ñ _) jk;rw[←û eS];exact ö.2 h1
 have sz:1≤À Ĝ:=by
  have h3:Â 1≤3:=by linarith[ĳ]
  rw[←á 1];exact Ì (Ñ 1) (by linarith)
 set ż:ù ℕ:=(Á (1:ℕ) ⌊Ë (À X)⌋₊).filter (fun j:ℕ=>Qj j≤Â (Ë (À X)));let aB:ù ℕ→ℕ→ℂ:=fun ŏ n=>if∀j∈ŏ,∀p:ℕ,p.Prime→p∣n→¬(Pj j≤(p:ℝ)∧(p:ℝ)≤Qj j)then 1 else 0;set Z:ℝ:=X*Â (-(v:ℝ)/HU);have nT:gu v t=∑ŏ∈ż.powerset,(-1:ℂ)^ŏ.card*∑m∈Á ⌈Z⌉₊ ⌊2*Z⌋₊,(aB ŏ m*f m/((ax m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t)):=by
  simp only[gu,Z];have g8:∀m∈Á ⌈X*Â (-(v:ℝ)/HU)⌉₊ ⌊2*X*Â (-(v:ℝ)/HU)⌋₊,(Ĩ.indicator f m/((ax m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t))=∑ŏ∈ż.powerset,(-1:ℂ)^ŏ.card*((aB ŏ m*f m/((ax m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t))):=by
   intro m _;have y':=dx (P₁:=P₁) oF sz m;have qu:Ĩ.indicator f m=Ĩ.indicator (fun _=>(1:ℂ)) m*f m:=by by_cases hm:m∈Ĩ<;>simp[hm]
   rw[qu,←y',ć,Finset.sum_div,ć];refine Ç rfl fun ŏ _=>by simp only[aB,Pj,Qj];ring
  rw[Ç rfl g8,ÿ];refine Ç rfl fun ŏ _=>by rw[Ð,show 2*(X*Â (-(v:ℝ)/HU))=2*X*Â (-(v:ℝ)/HU)by ring]
 have jj:X/QU≤Z:=by
  simp only[Z];have Ϙ:0<HU:=þ ï _;have ww:(v:ℝ)/HU≤À QU:=by
   rw[Ā Ϙ];have xU:(v:ℝ)≤(⌊HU*À QU⌋₊:ℝ):=by exact_mod_cast(Ä.1 hv).2
   have nm:0≤À QU:=by simp only[QU,á];positivity
   have zH:=xU.trans (ü (Ů Ϙ.le nm));linarith
  have h1:Â (-À QU)≤Â (-(v:ℝ)/HU):=by apply ö.2;rw[neg_div];linarith
  rw[ι,û (Ñ _)]at h1;have eS:0<X:=ç (Ñ _) jk;rw[Œ];exact É h1 eS.le
 have oE:Z≤X:=by
  have h1:Â (-(v:ℝ)/HU)≤1:=Real.exp_le_one_iff.2 (by have Ϙ:0<HU:=þ ï _;rw[neg_div];exact neg_nonpos.2 (Ξ (ë _) Ϙ.le));have eS:0<X:=ç (Ñ _) jk;calc Z=X*Â (-(v:ℝ)/HU):=rfl
  _≤X*1:=É h1 eS.le
  _=X:=ġ X
 have kG:|t|≤X/2:=by
  have t4:t∈ś (-T) T:=by
   by_cases hM:(1/8:ℝ)*À (À X)≤q9;·simp only[bQ,ů hM]at ht;exact ht
   ·simp only[bQ,ū hM]at ht;exact ht.1
  exact(Ο.2 t4).trans nP
 set M:ℝ:=(605/10000:ℝ)*À (À X)-ĸ;have xi:0≤M:=by simp only[M];linarith
 have kr:∀ŏ∈ż.powerset,‖∑m∈Á ⌈Z⌉₊ ⌊2*Z⌋₊,(aB ŏ m*f m/((ax m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t))‖≤Ğ*(À QU/À PU)*(Â (-M)*(M+1)+1/À X^(1/16:ℝ)):=by
  intro ŏ dG;have vA:aB ŏ 1*f 1=1:=by rw[ko,ġ];simp only[aB];rw[ů];intro j _ p hp cK;exact absurd (cP one_pos cK) (not_le.2 hp.one_lt)
  have sK:∀m n:ℕ,(aB ŏ (m*n)*f (m*n))=(aB ŏ m*f m)*(aB ŏ n*f n):=by
   intro m n;have vy:aB ŏ (m*n)=aB ŏ m*aB ŏ n:=by
    simp only[aB];by_cases h1:∀j∈ŏ,∀p:ℕ,p.Prime→p∣m→¬(Pj j≤(p:ℝ)∧(p:ℝ)≤Qj j)
    ·by_cases h2:∀j∈ŏ,∀p:ℕ,p.Prime→p∣n→¬(Pj j≤(p:ℝ)∧(p:ℝ)≤Qj j)
     ·rw[ů h1,ů h2,ġ,ů];intro j hj p hp cK;rcases hp.dvd_mul.1 cK with hm|hn;·exact h1 j hj p hp hm
      ·exact h2 j hj p hp hn
     ·rw[ů h1,ū h2,dE,ū];intro q3;exact h2 fun j hj p hp hn=>q3 j hj p hp (bR hn m)
    ·rw[ū h1,zero_mul,ū];intro q3;exact h1 fun j hj p hp hm=>q3 j hj p hp (dvd_mul_of_dvd_left hm n)
   rw[vy,kn m n];ring
  have rq:∀n:ℕ,‖aB ŏ n*f n‖≤1:=by
   intro n;rw[õ];have h1:‖aB ŏ n‖≤1:=by simp only[aB];split_ifs<;>simp
   exact(Ľ h1 (eG n) (ē _) ŵ).trans (by norm_num)
  have j1:∀t':ℝ,|t'-t|≤À X^(1/16:ℝ)/2→M≤∑p∈(Á 1 ⌊X⌋₊).filter Ó,(1-(aB ŏ p*f p*Æ (-Ã*t'*À (p:ℝ))).re)/(p:ℝ):=fun t' uD=>tI X P₁ Ĝ T ix v9 eR jr qB jm nP f ko kn eG æ c_ ch t ht ŏ (ķ.1 dG) t' uD;exact mn X Z M t iw jj oE xi kG (fun n=>aB ŏ n*f n) vA sK rq j1
 have np:À (À X)+1≤À X^(1/20000:ℝ):=by
  set u:=À X^(1/40000:ℝ);have f_:0<u:=þ ï _;have kB:u*u=À X^(1/20000:ℝ):=by simp only[u,←Į ï];norm_num
  have wU:À u≤u:=by have:=Ï (À u);rw[û f_]at this;linarith
  have ss:À u=(1/40000:ℝ)*À (À X):=by simp only[u,a4 ï]
  have fT:(100000:ℝ)≤u:=by
   have h1:Â 25≤u:=by
    calc Â 25=(Â 1000000)^(1/40000:ℝ):=by rw[Ħ (Ñ _),á];ring_nf
    _≤À X^(1/40000:ℝ):=Ļ (Ñ _).le ((ö.2 (ß _ _)).trans Ŗ) (by norm_num)
   have tX:(2:ℝ)≤Â 1:=by linarith[Ï (1:ℝ)]
   have z9:(100000:ℝ)≤Â 25:=by
    calc(100000:ℝ)≤(2:ℝ)^25:=by norm_num
    _≤(Â 1)^25:=ã (by norm_num) tX 25
    _=Â 25:=by rw[←Ń];norm_num
   linarith
  rw[←kB];nlinarith
 have uq:À X^(1/40000:ℝ)*(Â (-M)*(M+1)+1/À X^(1/16:ℝ))≤(2*Â ĸ+1)/À X^(604/10000:ℝ):=by
  have sS:Â (-M)=Â ĸ*À X^(-(605/10000:ℝ)):=by simp only[M,neg_sub,Real.exp_sub,Ħ ï,Œ,←ι];congr 2;ring
  have wd:M+1≤À (À X)+1:=by simp only[M];linarith
  have f0:1≤À X:=Ö (by linarith[Ï (1000000:ℝ)]) ((ö.2 (ß _ _)).trans Ŗ);have h1:À X^(1/40000:ℝ)*(Â (-M)*(M+1))≤Â ĸ/À X^(604/10000:ℝ):=by
   rw[sS];calc À X^(1/40000:ℝ)*(Â ĸ*À X^(-(605/10000:ℝ))*(M+1))≤À X^(1/40000:ℝ)*(Â ĸ*À X^(-(605/10000:ℝ))*À X^(1/20000:ℝ)):=É (É (wd.trans np) (by positivity)) (by positivity)
   _=Â ĸ*(À X^(1/40000:ℝ)*À X^(1/20000:ℝ)*À X^(-(605/10000:ℝ))):=by ring
   _=Â ĸ*À X^(-(60425/1000000:ℝ)):=by rw[←Į ï,←Į ï];congr 2;norm_num
   _≤Â ĸ*À X^(-(604/10000:ℝ)):=É (Ô f0 (by norm_num)) (Ñ _).le
   _=Â ĸ/À X^(604/10000:ℝ):=by rw[Real.rpow_neg ï.le,←Œ]
  have h2:À X^(1/40000:ℝ)*(1/À X^(1/16:ℝ))≤1/À X^(604/10000:ℝ):=by rw[mul_one_div,Ĕ (þ ï _) (þ ï _),Ŕ,←Į ï];exact Ô f0 (by norm_num)
  have h3:Â ĸ/À X^(604/10000:ℝ)+1/À X^(604/10000:ℝ)≤(2*Â ĸ+1)/À X^(604/10000:ℝ):=by rw[←add_div];gcongr;linarith[Ñ ĸ]
  linarith[d5 (À X^(1/40000:ℝ)) (Â (-M)*(M+1)) (1/À X^(1/16:ℝ))]
 rw[nT];have oo:0≤À QU/À PU:=by simp only[QU,PU,á];positivity
 calc‖∑ŏ∈ż.powerset,(-1:ℂ)^ŏ.card*∑m∈Á ⌈Z⌉₊ ⌊2*Z⌋₊,(aB ŏ m*f m/((ax m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t))‖≤∑ŏ∈ż.powerset,‖(-1:ℂ)^ŏ.card*∑m∈Á ⌈Z⌉₊ ⌊2*Z⌋₊,(aB ŏ m*f m/((ax m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t))‖:=ą _ _
 _≤∑xv∈ż.powerset,Ğ*(À QU/À PU)*(Â (-M)*(M+1)+1/À X^(1/16:ℝ)):=by refine Ê fun ŏ dG=>?_;rw[õ,norm_pow,norm_neg,bS,one_pow,Ŕ];exact kr ŏ dG
 _=(2:ℝ)^ż.card*(Ğ*(À QU/À PU)*(Â (-M)*(M+1)+1/À X^(1/16:ℝ))):=by rw[ø,Finset.card_powerset,Đ,Nat.cast_pow,d9]
 _≤((2:ℝ)^(2^10000)*À X^(1/40000:ℝ))*(Ğ*(À QU/À PU)*(Â (-M)*(M+1)+1/À X^(1/16:ℝ))):=by gcongr;exact bb oF sz
 _=Ğ*(2:ℝ)^(2^10000)*(À QU/À PU)*(À X^(1/40000:ℝ)*(Â (-M)*(M+1)+1/À X^(1/16:ℝ))):=by ring
 _≤Ğ*(2:ℝ)^(2^10000)*(À QU/À PU)*((2*Â ĸ+1)/À X^(604/10000:ℝ)):=by gcongr
 _=Ğ*(2:ℝ)^(2^10000)*(2*Â ĸ+1)*(À QU/(À X^(604/10000:ℝ)*À PU)):=by ring
end
section
open Finset MeasureTheory Set
open scoped Classical
set_option maxHeartbeats 800000 in lemma main_R10(hS1:H1)(hS2:H2)(hS3:H3)(hS4:H4):(∃C iK d1:ℝ,0<C∧∀X P₁ Ĝ T:ℝ,d1≤X→iK≤P₁→À Ĝ^(480:ℕ)≤P₁→P₁≤Ĝ→Ĝ≤Â (Ë (À X))→1≤T→T≤X/2→let Pj:ℕ→ℝ:=fun j=>if j=1 then P₁ else Â ((j:ℝ)^(4*j)*À Ĝ^(j-1)*À P₁);let Qj:ℕ→ℝ:=fun j=>if j=1 then Ĝ else Â ((j:ℝ)^(4*j+2)*À Ĝ^j);let ż:=(Á 1 ⌊Ë (À X)⌋₊).filter (fun j=>Qj j≤Â (Ë (À X)));let S:Set ℕ:={n|X≤n∧(n:ℝ)≤2*X∧∀j≥1,Qj j≤Â (Ë (À X))→∃p,p.Prime∧p∣n∧Pj j≤p∧(p:ℝ)≤Qj j};∀f:ℕ→ℂ,f 1=1→(∀m n,f (m*n)=f m*f n)→(∀n,‖f n‖≤1)→∀æ:ℝ,|æ|≤X→let dF:ℝ→ℝ:=fun t=>∑p∈(Á 1 ⌊X⌋₊).filter Ó,(1-(f p*Æ (-Ã*t*À (p:ℝ))).re)/(p:ℝ);(∀t,|t|≤X→dF æ≤dF t)→let bQ:Set ℝ:=if(1/8:ℝ)*À (À X)≤dF æ then ś (-T) T else{t∈ś (-T) T|À X^(1/16:ℝ)< |t-æ|};let sm:ℕ→ℝ→Prop:=fun j t=>let Hj:=(j:ℝ)^2*P₁^(1/12:ℝ)/À Ĝ^(1/3:ℝ);let mQ:=1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ)));∀v∈Á ⌊Hj*À (Pj j)⌋₊ ⌊Hj*À (Qj j)⌋₊,‖∑p∈(Á ⌈Max.max (Pj j) (Â ((v:ℝ)/Hj))⌉₊ ⌊Min.min (Qj j) (Â (((v+1:ℕ):ℝ)/Hj))⌋₊).filter Ó,f p*(p:ℂ)^(-(1+Ã*t))‖≤Â (-mQ*(v:ℝ)/Hj);∫t in{t∈bQ|∀j∈ż,¬sm j t},‖∑n∈Á ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2≤C*(T/(X/Ĝ)+1)*(1/À X^(1/50:ℝ))):=by
 have a0:=sol_L14;have a1:=hS1.1;have a2:=(main_R14 hS1 hS2 hS3 hS4);have a3:=(main_R15 hS1 hS2 hS3 hS4);revert a0 a1 a2 a3;rintro⟨ĸ,ah,ev,qV⟩⟨Ğ,jC,ag,g2,qr⟩⟨bi,jB,jz,xo,iD⟩⟨bh,jA,jy,xn,mn⟩;set C:ℝ:=ĸ*(2*Ğ+2*bi*bh^2+2)with tL;refine⟨C,max jC (max jB (max jA 3)),max (max ah ag) (max jz (max jy (Â (Â 2)))),by positivity,fun X P₁ Ĝ T hX et eR jr qB jm j9=>?_⟩;intro Pj Qj ż S f ko kn eG æ c_ dF ch bQ ϖ;have ix:ah≤X:=Ö (Ö (ä _ _) (ä _ _)) hX;have iw:ag≤X:=Ö (Ö (ß _ _) (ä _ _)) hX;have vU:jz≤X:=Ö (Ö (ä _ _) (ß _ _)) hX;have vT:jy≤X:=Ö (Ö (ä _ _) (Ö (ß _ _) (ß _ _))) hX;have nN:Â (Â 2)≤X:=Ö (Ö (ß _ _) (Ö (ß _ _) (ß _ _))) hX;have eS:0<X:=ç (Ñ _) nN;have Ϝ:Â 2≤À X:=by rw[←á (Â 2)];exact Ì (Ñ _) nN
 have e4:1≤À X:=Ö (by have:=Ï (2:ℝ);linarith) Ϝ;have fn:0<À X:=by linarith
 have wV:2≤À (À X):=by rw[←á 2];exact Ì (Ñ 2) Ϝ
 have v8:jC≤P₁:=Ö (ä _ _) et;have v7:jB≤P₁:=Ö (ä _ _) (Ö (ß _ _) et);have v6:jA≤P₁:=Ö (ä _ _) (Ö (ß _ _) (Ö (ß _ _) et));have xg:3≤P₁:=Ö (ß _ _) (Ö (ß _ _) (Ö (ß _ _) et));have zV:3≤Ĝ:=Ö xg jr;have bo:Ŷ bQ:=by
  dsimp only[bQ];split_ifs;·exact measurableSet_Icc
  ·exact measurableSet_Icc.inter (measurableSet_lt bu (continuous_abs.comp (continuous_id.sub İ)).measurable)
 have cn:bQ⊆ś (-T) T:=by
  dsimp only[bQ];split_ifs;·exact Set.Subset.rfl
  ·exact fun t ht=>ht.1
 let b_:Set ℝ:={t∈bQ|∀j∈ż,¬ϖ j t};have b6:∀j:ℕ,Ŷ {t:ℝ|ϖ j t}:=by
  intro j;let Hj:ℝ:=(j:ℝ)^2*P₁^(1/12:ℝ)/À Ĝ^(1/3:ℝ);let mQ:ℝ:=1/4-(1/12:ℝ)*(1+1/(2*(j:ℝ)));have am:{t:ℝ|ϖ j t}=⋂v∈Á ⌊Hj*À (Pj j)⌋₊ ⌊Hj*À (Qj j)⌋₊,{t:ℝ|‖∑p∈((Á ⌈max (Pj j) (Â ((v:ℝ)/Hj))⌉₊ ⌊min (Qj j) (Â (((v+1:ℕ):ℝ)/Hj))⌋₊).filter Ó),f p*(p:ℂ)^(-(1+Ã*t))‖≤Â (-mQ*(v:ℝ)/Hj)}:=by ext t;simp[ϖ,Hj,mQ]
  rw[am];exact κ _ fun v _=>dD (cA f _ _).measurable bu
 have b0:Ŷ b_:=by
  have am:b_=bQ∩⋂j∈ż,({t|ϖ j t})ᶜ:=by ext t;simp[b_]
  rw[am];exact bo.inter (κ _ fun j _=>(b6 j).compl)
 have Β:b_⊆ś (-T) T:=fun t ht=>cn ht.1;let Ĩ:Set ℕ:={n|∀j:ℕ,1≤j→Qj j≤Â (Ë (À X))→∃p:ℕ,p.Prime∧p∣n∧Pj j≤(p:ℝ)∧(p:ℝ)≤Qj j};let PU:ℝ:=Â (À X^(9799/10000:ℝ));let QU:ℝ:=Â (À X/À (À X));let HU:ℝ:=À X^(201/10000:ℝ);let IU:ù ℕ:=Á ⌊HU*À PU⌋₊ ⌊HU*À QU⌋₊;let ax:ℕ→ℕ:=fun m=>((Á ⌈PU⌉₊ ⌊QU⌋₊).filter (fun p=>p.Prime∧p∣m)).card;let ex:ℕ→ℝ→ℂ:=fun v t=>∑p∈((Á ⌈max PU (Â ((v:ℝ)/HU))⌉₊ ⌊min QU (Â (((v+1:ℕ):ℝ)/HU))⌋₊).filter Ó),f p*(p:ℂ)^(-(1+Ã*t));let gu:ℕ→ℝ→ℂ:=fun v t=>∑m∈Á ⌈X*Â (-(v:ℝ)/HU)⌉₊ ⌊2*X*Â (-(v:ℝ)/HU)⌋₊,(Ĩ.indicator f m/((ax m+1:ℕ):ℂ))*(m:ℂ)^(-(1+Ã*t));have dX:∀p m:ℕ,p.Prime→PU≤(p:ℝ)→(p:ℝ)≤QU→(p*m∈Ĩ↔m∈Ĩ):=by
  intro p m hp mM _;have rT:Â (Ë (À X))<PU:=by apply Real.exp_lt_exp.2;rw[Real.sqrt_eq_rpow];exact Real.rpow_lt_rpow_of_exponent_lt (by linarith[Ï (2:ℝ)]) (by norm_num)
  simp only[Ĩ,ϣ];constructor
  ·intro h j i8 hQ;obtain⟨q,hq,uQ,pu,uU⟩:=h j i8 hQ;have uR:q≠p:=by intro am;subst am;linarith
   rcases hq.dvd_mul.1 uQ with g7|po;·exact absurd ((Ŵ hq hp).1 g7) uR
   ·exact⟨q,hq,po,pu,uU⟩
  ·intro h j i8 hQ;obtain⟨q,hq,po,pu,uU⟩:=h j i8 hQ;exact⟨q,hq,bR po p,pu,uU⟩
 have h1:=qV X T ix jm j9 Ĩ dX f ko kn eG b_ b0 Β;have gW:∀t:ℝ,∑n∈Á ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+Ã*t))=∑n∈Á ⌈X⌉₊ ⌊2*X⌋₊,Ĩ.indicator f n*(n:ℂ)^(-(1+Ã*t)):=by
  intro t;refine Ç rfl fun n hn=>?_;rw[Ä]at hn;have fN:n∈S↔n∈Ĩ:=by simp only[S,Ĩ,ϣ];exact⟨fun h=>h.2.2,fun h=>⟨ğ.1 hn.1,(ă (by linarith)).1 hn.2,h⟩⟩
  by_cases h:n∈Ĩ;·rw[ĉ (fN.2 h),ĉ h]
  ·rw[ó (fun hs=>h (fN.1 hs)),ó h]
 simp_rw[←gW]at h1;have rJ:∀v∈IU,∫t in b_,‖ex v t*gu v t‖^2≤Ğ/À X^(199:ℕ)+bi*bh^2*(À QU^2/(HU*À X^(1208/10000:ℝ)*À PU^4)):=by
  intro v hv;set US:={t∈b_|‖ex v t‖<1/À X^(100:ℕ)};set UL:={t∈b_|1/À X^(100:ℕ)≤‖ex v t‖};have iA:ň (ex v):=aO _ _ fun p hp=>(Å.1 hp).2.pos;have qy:ň (gu v):=aO _ _ fun m hm=>ç (Ĵ.2 (by positivity)) (Ä.1 hm).1;have gV:Ŷ UL:=b0.inter (dD bu iA.norm.measurable);have aa:ρ US UL:=Set.disjoint_left.2 fun t hS hL=>not_le.2 hS.2 hL.2;have cE:b_=US∪UL:=by
   ext t;simp only[US,UL,Set.mem_union,ϣ];constructor;·intro ht;rcases lt_or_ge ‖ex v t‖ (1/À X^(100:ℕ))with h|h;exact Or.inl ⟨ht,h⟩;exact Or.inr ⟨ht,h⟩
   ·rintro(⟨ht,_⟩|⟨ht,_⟩)<;>exact ht
  have lE:Ě (fun t=>‖ex v t*gu v t‖^2) b_ Þ:=((iA.mul qy).norm.pow 2).continuousOn.integrableOn_Icc.mono_set Β;have ϐ:∫t in b_,‖ex v t*gu v t‖^2=(∫t in US,‖ex v t*gu v t‖^2)+∫t in UL,‖ex v t*gu v t‖^2:=by
   conv_lhs=>rw[cE]
   exact MeasureTheory.setIntegral_union aa gV (lE.mono_set fun t ht=>ht.1) (lE.mono_set fun t ht=>ht.1)
  rw[ϐ];have hs:∫t in US,‖ex v t*gu v t‖^2≤Ğ/À X^(199:ℕ):=by
   have qj:∀m,‖Ĩ.indicator f m/((ax m+1:ℕ):ℂ)‖≤1:=fun m=>by
    rw[Ţ,é];have h1:‖Ĩ.indicator f m‖≤1:=by
     by_cases h:m∈Ĩ;·rw[ĉ h];exact eG m
     ·rw[ó h,ϙ];norm_num
    have h2:(1:ℝ)≤((ax m+1:ℕ):ℝ):=by exact_mod_cast Nat.succ_pos _
    exact div_le_one_of_le₀ (Ö h1 h2) (ë _)
   have xt:=qr X P₁ Ĝ T iw v8 eR jr qB jm j9 f (fun m=>Ĩ.indicator f m/((ax m+1:ℕ):ℂ)) eG qj bQ bo cn v hv;have uH:US={t∈bQ|(∀j∈ż,¬ϖ j t)∧‖ex v t‖<1/À X^(100:ℕ)}:=by ext t;simp only[US,b_,ϣ,and_assoc]
   rw[uH];exact xt
  have hl:=iD X P₁ Ĝ T vU v7 eR jr qB jm j9 f ko kn eG bQ bo cn v hv;set B:=bh*(À QU/(À X^(604/10000:ℝ)*À PU))with jw;have tn:Ě (fun t=>‖ex v t‖^2) UL Þ:=(iA.norm.pow 2).continuousOn.integrableOn_Icc.mono_set (fun t ht=>Β ht.1);have qp:∫t in UL,‖ex v t*gu v t‖^2≤B^2*∫t in UL,‖ex v t‖^2:=by rw[←ê];refine į (lE.mono_set fun t ht=>ht.1) (tn.const_mul (B^2)) gV fun t ht=>?_;rw[õ,d4,ţ (B^2)];have vw:=mn X P₁ Ĝ T vT v6 eR jr qB jm j9 f ko kn eG æ c_ ch v hv t ht.1.1;have cH:‖gu v t‖^2≤B^2:=ã (ē _) vw 2;gcongr
  have zk:B^2*(bi/(HU*À PU^2))=bi*bh^2*(À QU^2/(HU*À X^(1208/10000:ℝ)*À PU^4)):=by
   have hp:(À X^(604/10000:ℝ))^2=À X^(1208/10000:ℝ):=by rw[←ĺ,←ϭ fn.le];norm_num
   rw[jw,d4,div_pow,d4,hp];ring
  have un:∫t in UL,‖ex v t*gu v t‖^2≤bi*bh^2*(À QU^2/(HU*À X^(1208/10000:ℝ)*À PU^4)):=by rw[←zk];exact qp.trans (É hl (Ć B))
  linarith
 have fO:À PU=À X^(9799/10000:ℝ):=á _;have ii:À QU=À X/À (À X):=á _;have aI:À QU≤À X:=by rw[ii];exact div_le_self fn.le (by linarith)
 have us:1≤HU:=Real.one_le_rpow e4 (by norm_num);have fx:(IU.card:ℝ)≤2*HU*À QU:=by
  simp only[IU,Ň];have h1:(⌊HU*À QU⌋₊+1-⌊HU*À PU⌋₊:ℕ)≤⌊HU*À QU⌋₊+1:=a5 _ _;have sy:1≤À QU:=by rw[ii,cN (by linarith)];linarith[Õ fn]
  have h2:((⌊HU*À QU⌋₊+1:ℕ):ℝ)≤HU*À QU+1:=by push_cast;linarith[ü (by positivity:(0:ℝ)≤HU*À QU)]
  have h3:(1:ℝ)≤HU*À QU:=by nlinarith
  calc((⌊HU*À QU⌋₊+1-⌊HU*À PU⌋₊:ℕ):ℝ)≤((⌊HU*À QU⌋₊+1:ℕ):ℝ):=by exact_mod_cast h1
  _≤HU*À QU+1:=h2
  _≤2*HU*À QU:=by linarith
 have cG:HU*À X*(2*HU*À QU)*(Ğ/À X^(199:ℕ))≤2*Ğ*(1/À X^(1/50:ℝ)):=by
  have zb:HU^2≤À X:=by
   show(À X^(201/10000:ℝ))^2≤À X;rw[←ĺ,←ϭ fn.le];calc À X^((201/10000:ℝ)*(2:ℕ))≤À X^(1:ℝ):=Ô e4 (by norm_num)
   _=À X:=eA _
  have zX:À X^(3:ℕ)/À X^(199:ℕ)≤1/À X^(1/50:ℝ):=by rw[Ĕ (by positivity) (by positivity),Ŕ,←ĺ,←ĺ,←Į fn];exact Ô e4 (by norm_num)
  have ue:0≤À QU:=by rw[ii];positivity
  calc HU*À X*(2*HU*À QU)*(Ğ/À X^(199:ℕ))=2*Ğ*(HU^2*À X*À QU/À X^(199:ℕ)):=by ring
  _≤2*Ğ*(À X*À X*À X/À X^(199:ℕ)):=by gcongr
  _=2*Ğ*(À X^(3:ℕ)/À X^(199:ℕ)):=by ring
  _≤2*Ğ*(1/À X^(1/50:ℝ)):=by gcongr
 have dS:HU*À X*(2*HU*À QU)*(bi*bh^2*(À QU^2/(HU*À X^(1208/10000:ℝ)*À PU^4)))≤2*bi*bh^2*(1/À X^(1/50:ℝ)):=by
  have zc:0<HU:=by positivity
  have kT:HU*À X*(2*HU*À QU)*(bi*bh^2*(À QU^2/(HU*À X^(1208/10000:ℝ)*À PU^4)))=2*bi*bh^2*(HU*À X*À QU^3/(À X^(1208/10000:ℝ)*À PU^4)):=by field_simp
  rw[kT];have dT:HU*À X*À X^3/(À X^(1208/10000:ℝ)*À PU^4)≤1/À X^(1/50:ℝ):=by
   rw[fO];show À X^(201/10000:ℝ)*À X*À X^3/(À X^(1208/10000:ℝ)*(À X^(9799/10000:ℝ))^4)≤1/À X^(1/50:ℝ);rw[Ĕ (by positivity) (by positivity),Ŕ];have hL:À X^(201/10000:ℝ)*À X*À X^3*À X^(1/50:ℝ)=À X^(40401/10000:ℝ):=by
    have h1:À X*À X^3=À X^(4:ℝ):=by rw[show(4:ℝ)=((4:ℕ):ℝ)by norm_num,ĺ];ring
    calc À X^(201/10000:ℝ)*À X*À X^3*À X^(1/50:ℝ)=À X^(201/10000:ℝ)*(À X*À X^3)*À X^(1/50:ℝ):=by ring
    _=À X^(201/10000:ℝ)*À X^(4:ℝ)*À X^(1/50:ℝ):=by rw[h1]
    _=À X^(40401/10000:ℝ):=by rw[←Į fn,←Į fn];congr 1;norm_num
   have hR:À X^(1208/10000:ℝ)*(À X^(9799/10000:ℝ))^4=À X^(40404/10000:ℝ):=by rw[←ĺ,←ϭ fn.le,←Į fn];congr 1;norm_num
   rw[hL,hR];exact Ô e4 (by norm_num)
  have y0:À QU^3≤À X^3:=ã (by rw[ii];positivity) aI 3;calc 2*bi*bh^2*(HU*À X*À QU^3/(À X^(1208/10000:ℝ)*À PU^4))≤2*bi*bh^2*(HU*À X*À X^3/(À X^(1208/10000:ℝ)*À PU^4)):=by gcongr
  _≤2*bi*bh^2*(1/À X^(1/50:ℝ)):=by gcongr
 have m4:HU*À X*∑v∈IU,∫t in b_,‖ex v t*gu v t‖^2≤(2*Ğ+2*bi*bh^2)*(1/À X^(1/50:ℝ)):=by
  calc HU*À X*∑v∈IU,∫t in b_,‖ex v t*gu v t‖^2≤HU*À X*∑_v∈IU,(Ğ/À X^(199:ℕ)+bi*bh^2*(À QU^2/(HU*À X^(1208/10000:ℝ)*À PU^4))):=by exact É (Ê rJ) (by positivity)
  _=HU*À X*(IU.card:ℝ)*(Ğ/À X^(199:ℕ)+bi*bh^2*(À QU^2/(HU*À X^(1208/10000:ℝ)*À PU^4))):=by rw[ø,Đ];ring
  _≤HU*À X*(2*HU*À QU)*(Ğ/À X^(199:ℕ)+bi*bh^2*(À QU^2/(HU*À X^(1208/10000:ℝ)*À PU^4))):=by gcongr
  _=HU*À X*(2*HU*À QU)*(Ğ/À X^(199:ℕ))+HU*À X*(2*HU*À QU)*(bi*bh^2*(À QU^2/(HU*À X^(1208/10000:ℝ)*À PU^4))):=by ring
  _≤2*Ğ*(1/À X^(1/50:ℝ))+2*bi*bh^2*(1/À X^(1/50:ℝ)):=Ķ cG dS
  _=(2*Ğ+2*bi*bh^2)*(1/À X^(1/50:ℝ)):=by ring
 have vW:T/X+1≤2*(T/(X/Ĝ)+1):=by
  have h1:T/X≤T/(X/Ĝ):=by rw[Ĕ eS (by positivity)];have:X/Ĝ≤X:=div_le_self eS.le (by linarith);nlinarith
  have h2:0≤T/(X/Ĝ):=by positivity
  linarith
 have oA:1≤T/(X/Ĝ)+1:=by
  have:0≤T/(X/Ĝ):=by positivity
  linarith
 have y9:0≤1/À X^(1/50:ℝ):=by positivity
 calc∫t in b_,‖∑n∈Á ⌈X⌉₊ ⌊2*X⌋₊,S.indicator f n*(n:ℂ)^(-(1+Ã*t))‖^2≤ĸ*((HU*À X*∑v∈IU,∫t in b_,‖ex v t*gu v t‖^2)+(T/X+1)*(1/À X^(1/50:ℝ))):=h1
 _≤ĸ*((2*Ğ+2*bi*bh^2)*(1/À X^(1/50:ℝ))+(T/X+1)*(1/À X^(1/50:ℝ))):=É (Ķ m4 cc) ev.le
 _≤ĸ*((2*Ğ+2*bi*bh^2)*(T/(X/Ĝ)+1)*(1/À X^(1/50:ℝ))+2*(T/(X/Ĝ)+1)*(1/À X^(1/50:ℝ))):=by
  refine É (Ķ ?_ ?_) ev.le
  ·calc(2*Ğ+2*bi*bh^2)*(1/À X^(1/50:ℝ))=(2*Ğ+2*bi*bh^2)*1*(1/À X^(1/50:ℝ)):=by ring
   _≤(2*Ğ+2*bi*bh^2)*(T/(X/Ĝ)+1)*(1/À X^(1/50:ℝ)):=by gcongr
  ·gcongr
 _=C*(T/(X/Ĝ)+1)*(1/À X^(1/50:ℝ)):=by rw[tL];ring
end
section
open Filter Finset Complex
open scoped Topology Classical BigOperators
lemma main_R00(hS1:H1)(hS2:H2)(hS3:H3)(hS4:H4):(∀(c9 c8:ℕ),c9≠c8→∀ε:ℝ,0<ε→∃A:ℝ,1≤A∧∀X:ℕ,A≤(X:ℝ)→∀z:ℕ→Û (0:ℂ) 1,let g:ℕ→ℂ:=fun n=>if n=0 then 0 else n.factorization.prod fun p a=>(z p).1^a;ε*À (X:ℝ)<‖∑n∈Á (È X+1) X,g (n+c9)*Í (g (n+c8))/(n:ℂ)‖→∃(q:ℕ)(χ:aG ℂ q)(t:ℝ),1≤q∧(q:ℝ)≤A∧|t|≤A*(X:ℝ)∧∑p∈(Á 1 X).filter Ó,(1-(g p*Í (χ (p:â q))*Æ (-Ã*t*À (p:ℝ))).re)/(p:ℝ)≤A):=by
 have a0:=(hS4.2.2 (main_R10 hS1 hS2 hS3 hS4));have a1:=hS3.2.1;have a2:=hS2.2.2.2.1;revert a0 a1 a2;intro ml my iz;intro c9 c8 bJ ε iN;set h:ℕ:=if c9<c8 then c8-c9 else c9-c8;set s₀:ℕ:=min c9 c8;have dV:1≤h:=by dsimp[h];split_ifs<;>omega
 have ep:(0:ℝ)<(h:ℝ):=by exact_mod_cast dV
 set δ:ℝ:=min (1/(4*(h:ℝ))) (ε/(128*(h:ℝ)));have iO:0<δ:=lt_min (by positivity) (by positivity);have cD:δ*(h:ℝ)≤1/4:=by
  calc δ*(h:ℝ)≤(1/(4*(h:ℝ)))*(h:ℝ):=Ú (min_le_left _ _) ep.le
  _=1/4:=by field_simp[ep.ne']
 have gz:δ≤1/4:=by
  have h1:(1:ℝ)≤(h:ℝ):=by exact_mod_cast dV
  nlinarith
 have ej:δ*(h:ℝ)≤ε/128:=by
  calc δ*(h:ℝ)≤(ε/(128*(h:ℝ)))*(h:ℝ):=Ú (min_le_right _ _) ep.le
  _=ε/128:=by field_simp[ep.ne']
 obtain⟨C,mI,mA,oI,qx⟩:=iz δ iO gz;set γ:ℝ:=ε/64;have f8:0<γ:=by positivity
 set cX:ℝ:=(h:ℝ)*C/γ^4;have f5:0<cX:=by positivity
 set ce:ℝ:=ε/(512*(cX+1));have fa:0<ce:=by positivity
 obtain⟨mJ,oJ,kd⟩:=ml ce fa;set q_:ℕ:=max (max mJ mI) (Nat.ceil (4/δ)+4);have ke:2≤q_:=by omega
 obtain⟨H₁,A₂,fP,ru,qV⟩:=my h dV δ (ε/64) iO gz (by positivity) q_ ke;obtain⟨fQ,eL,wc⟩:=kd H₁ (Ö (Ö (ä _ _) (ä _ _)) fP);obtain⟨A,qY,fC,mE,jx,mG⟩:=d0 (A₂:=A₂) (s₀:=s₀) (H₁:=H₁) eL iN;refine⟨A,qY,fun X hX z s5=>?_⟩;let g:ℕ→ℂ:=fun n=>if n=0 then 0 else n.factorization.prod fun p e=>(z p).1^e;have gj:∀a b,g (a*b)=g a*g b:=eV z;have gi:∀n,1≤n→‖g n‖=1:=fun n hn=>cg z hn;have ϻ:∀n,‖g n‖≤1:=cf z;have j8:16≤X:=by exact_mod_cast jx.trans hX
 obtain⟨bX,gD,rd,fy,gS⟩:=mG X hX;by_contra gI;push Not at gI;have gl:(3*ε/4)*À (X:ℝ)≤‖∑n∈Á (È X+1) X,g n*Í (g (n+h))/(n:ℂ)‖:=by
  have rQ:‖∑n∈Á (È X+1) X,g (n+s₀)*Í (g (n+s₀+h))/(n:ℂ)‖=‖∑n∈Á (È X+1) X,g (n+c9)*Í (g (n+c8))/(n:ℂ)‖:=by
   by_cases eP:c9<c8
   ·have hs:s₀=c9:=min_eq_left eP.le;have vx:s₀+h=c8:=by dsimp[h];rw[ů eP,hs];omega
    congr 1;refine Ç rfl fun n _=>by rw[hs,Nat.add_assoc,←hs,vx]
   ·have lG:c8<c9:=by omega
    have hs:s₀=c8:=min_eq_right lG.le;have vx:s₀+h=c9:=by dsimp[h];rw[ū eP,hs];omega
    rw[←norm_star,star_sum];congr 1;refine Ç rfl fun n _=>?_;have uG:Í (n:ℂ)=(n:ℂ):=by rw[Ė,Š]
    rw[star_div₀,star_mul',star_star,uG,ţ,hs,Nat.add_assoc,←hs,vx]
  have c':=dw j8 gD (fun n=>g n*Í (g (n+h))) (fun n=>by rw[õ,norm_star];exact mul_le_one₀ (ϻ _) (ē _) (ϻ _));have bm:=norm_sub_norm_le (∑n∈Á (È X+1) X,g (n+s₀)*Í (g (n+s₀+h))/(n:ℂ)) (∑n∈Á (È X+1) X,g n*Í (g (n+h))/(n:ℂ));have m9:∑n∈Á (È X+1) X,(fun n=>g n*Í (g (n+h))) (n+s₀)/(n:ℂ)=∑n∈Á (È X+1) X,g (n+s₀)*Í (g (n+s₀+h))/(n:ℂ):=rfl;rw[m9]at c';linarith[s5]
 let L:ℝ:=∑n∈Á (È X+1) X,(1:ℝ)/(n:ℝ);have cp:(1/4)*À (X:ℝ)≤L∧L≤(3/4)*À (X:ℝ):=ϡ j8 bX;obtain⟨H,mo,mz⟩:=qV X (mE.trans hX) g ϻ;have dY:q_≤H:=(Ä.mp mo).1;have bq:H≤H₁:=(Ä.mp mo).2;have qO:4≤H:=Ö (Ö (by omega:4≤Nat.ceil (4/δ)+4) (ß _ _)) dY;have b9:1≤H:=by omega
 have rm:1≤À (H:ℝ):=by
  have h4:(Â 1:ℝ)≤(H:ℝ):=by
   have he:=ĳ;have z6:(4:ℝ)≤(H:ℝ):=by exact_mod_cast qO
   linarith
  have:=Ì (Ñ 1) h4;rwa[á]at this
 have β:0<À (H:ℝ):=by linarith
 have gr:mI≤H:=Ö (Ö (ß _ _) (ä _ _)) dY;obtain⟨oG,f4,xk⟩:=qx H gr;let ai:ù ℕ:=(Á (Nat.ceil (δ*(H:ℝ)/2)) (Nat.floor (δ*(H:ℝ)))).filter Ó;have ϥ:∀p∈ai,2≤p∧(p:ℝ)≤δ*(H:ℝ)∧p≤H:=by
  intro p hp;have wK:=Å.mp hp;have x_:=Ä.mp wK.1;have gG:(p:ℝ)≤δ*(H:ℝ):=(by exact_mod_cast x_.2:(p:ℝ)≤(Nat.floor (δ*(H:ℝ)):ℝ)).trans (ü (by positivity));have ng:p≤H:=by have:(p:ℝ)≤(H:ℝ):=gG.trans (by nlinarith);exact_mod_cast this
  exact⟨wK.2.two_le,gG,ng⟩
 have nQ:(11*ε/64)*(H:ℝ)/À (H:ℝ)≤‖(1/(L:ℂ))*∑n∈Á (È X+1) X,(1/(n:ℂ))*∑p∈ai,∑j∈Á 1 H,if j+p*h≤H then(if p∣n+j then(1:ℂ)else 0)*g (n+j)*Í (g (n+j+p*h))else 0‖:=cz j8 bX b9 bq β iN cD fy gS ai ϥ oG f4 g gj gi ϻ gl;have nZ:(10*ε/64)*(H:ℝ)/À (H:ℝ)≤‖(1/(L:ℂ))*∑n∈Á (È X+1) X,(1/(n:ℂ))*∑p∈ai,((1:ℂ)/(p:ℂ))*∑j∈Á 1 H,if j+p*h≤H then g (n+j)*Í (g (n+j+p*h))else 0‖:=by
  have dd:((1/(L:ℂ))*∑n∈Á (È X+1) X,(1/(n:ℂ))*∑p∈ai,∑j∈Á 1 H,if j+p*h≤H then(if p∣n+j then(1:ℂ)else 0)*g (n+j)*Í (g (n+j+p*h))else 0)-((1/(L:ℂ))*∑n∈Á (È X+1) X,(1/(n:ℂ))*∑p∈ai,((1:ℂ)/(p:ℂ))*∑j∈Á 1 H,if j+p*h≤H then g (n+j)*Í (g (n+j+p*h))else 0)=(1/(L:ℂ))*∑n∈Á (È X+1) X,(1/(n:ℂ))*∑p∈ai,∑j∈Á 1 H,if j+p*h≤H then((if p∣n+j then(1:ℂ)else 0)-1/(p:ℂ))*g (n+j)*Í (g (n+j+p*h))else 0:=by rw[←mul_sub,←ú];congr 1;refine Ç rfl fun n _=>?_;rw[←mul_sub,←ú];congr 1;refine Ç rfl fun p _=>?_;rw[Ð,←ú];refine Ç rfl fun j _=>?_;split_ifs<;>ring
  have bm:=norm_sub_norm_le ((1/(L:ℂ))*∑n∈Á (È X+1) X,(1/(n:ℂ))*∑p∈ai,∑j∈Á 1 H,if j+p*h≤H then(if p∣n+j then(1:ℂ)else 0)*g (n+j)*Í (g (n+j+p*h))else 0) ((1/(L:ℂ))*∑n∈Á (È X+1) X,(1/(n:ℂ))*∑p∈ai,((1:ℂ)/(p:ℂ))*∑j∈Á 1 H,if j+p*h≤H then g (n+j)*Í (g (n+j+p*h))else 0);rw[dd]at bm;change‖(1/(L:ℂ))*∑n∈Á (È X+1) X,(1/(n:ℂ))*∑p∈ai,∑j∈Á 1 H,if j+p*h≤H then((if p∣n+j then(1:ℂ)else 0)-1/(p:ℂ))*g (n+j)*Í (g (n+j+p*h))else 0‖≤(ε/64)*(H:ℝ)/À (H:ℝ)at mz;have zD:(10*ε/64)*(H:ℝ)/À (H:ℝ)=(11*ε/64)*(H:ℝ)/À (H:ℝ)-(ε/64)*(H:ℝ)/À (H:ℝ):=by ring
  linarith[nQ,mz,bm,zD]
 have:aE H:=⟨by omega⟩;let S_H:ℕ→ℂ:=fun k=>∑p∈ai,((1:ℂ)/(p:ℂ))*Æ (-2*Ò*Ã*((k:ℂ)*(p:ℂ)/(H:ℂ)));let ų:ù (â H):=í.filter fun ξ:â H=>γ/À (H:ℝ)≤‖S_H (((h:â H)*ξ).val)‖;have gA:(ų.card:ℝ)≤cX:=ay dV β f8 S_H xk;have gt:∀n:ℕ,‖∑p∈ai,((1:ℂ)/(p:ℂ))*∑j∈Á 1 H,if j+p*h≤H then g (n+j)*Í (g (n+j+p*h))else 0‖≤(ε/32)*(H:ℝ)/À (H:ℝ)+(2/À (H:ℝ))*∑ξ∈ų,‖∑j∈Á 1 H,g (n+j)*Æ (2*Ò*Ã*(((-((ξ.val:ℕ):ℝ)/(H:ℝ):ℝ):ℂ))*(j:ℂ))‖:=fun n=>bg β iN cD ej ai ϥ f4 g ϻ n;have iH:H∈Á mJ H₁:=Ä.mpr ⟨Ö (Ö (ä _ _) (ä _ _)) dY,bq⟩;have fM:∀(q:ℕ)(χ:aG ℂ q)(t:ℝ),1≤q→(q:ℝ)≤fQ→|t|≤fQ*(X:ℝ)→fQ<∑p∈(Á 1 X).filter Ó,(1-(g p*Í (χ (p:â q))*Æ (-Ã*t*À (p:ℝ))).re)/(p:ℝ):=by intro q χ t pu pt o9;have h1:=gI q χ t pu (pt.trans fC) (o9.trans (Ú fC (ë X)));linarith
 have gq:∀ξ∈ų,∑n∈Á (È X+1) X,(1/((H:ℝ)*(n:ℝ)))*‖∑j∈Á 1 H,g (n+j)*Æ (2*Ò*Ã*(((-((ξ.val:ℕ):ℝ)/(H:ℝ):ℝ):ℂ))*(j:ℂ))‖≤ce*À (X:ℝ):=fun ξ _=>wc X (fC.trans hX) H iH z fM (-((ξ.val:ℕ):ℝ)/(H:ℝ));have qo:=bc bX β iN f5 rfl ai ų g cp.1 gA gt gq;have hZ:0<ε*(H:ℝ)/À (H:ℝ):=by positivity
 have nH:(10*ε/64)*(H:ℝ)/À (H:ℝ)-(3*ε/64)*(H:ℝ)/À (H:ℝ)=(7/64)*(ε*(H:ℝ)/À (H:ℝ)):=by ring
 linarith[nZ,qo,hZ,nH]
end
section
open Filter Finset MeasureTheory Complex
open scoped Topology Classical BigOperators
lemma f7(z:ℕ→Û (0:ℂ) 1){n:ℕ}(hn:1≤n):‖if n=0 then(0:ℂ)else n.factorization.prod fun p a=>(z p).1^a‖=1:=by
 have eD:n≠0:=by omega
 rw[ū eD,Finsupp.prod,norm_prod];refine ef fun p _=>?_;rw[norm_pow,dk.mp (z p).2,one_pow]
lemma Κ(n:ℕ):ň (fun z:ℕ→Û (0:ℂ) 1=>if n=0 then(0:ℂ)else n.factorization.prod fun p a=>(z p).1^a):=by
 by_cases hn:n=0;·simp[hn];exact İ
 ·simp only[hn,↓reduceIte,Finsupp.prod];exact continuous_finsetProd _ fun p _=>(continuous_subtype_val.comp (continuous_apply p)).pow _
lemma af(n:ℕ):ň (fun z:ℕ→Û (0:ℂ) 1=>‖∑k∈Á 1 n,(if k=0 then(0:ℂ)else k.factorization.prod fun p a=>(z p).1^a)‖^2):=((ϫ _ fun k _=>Κ k).norm).pow 2
lemma Ϸ{M:ℕ}[aE M](a b:â M):Æ (2*Ò*Ã*(((a+b).val:ℝ)/(M:ℝ)))=Æ (2*Ò*Ã*((a.val:ℝ)/(M:ℝ)))*Æ (2*Ò*Ã*((b.val:ℝ)/(M:ℝ))):=by
 rw[←Ę];have mi:0<M:=NeZero.pos M;have qG:(M:ℂ)≠0:=by exact_mod_cast mi.ne'
 have eZ:=ό (a.val+b.val) M;have jH:(a+b).val=(a.val+b.val)%M:=ZMod.val_add a b;have hq:((a+b).val:ℂ)=(a.val:ℂ)+(b.val:ℂ)-(((a.val+b.val)/M:ℕ):ℂ)*(M:ℂ):=by
  have h1:(M:ℂ)*(((a.val+b.val)/M:ℕ):ℂ)+(((a.val+b.val)%M:ℕ):ℂ)=(a.val:ℂ)+(b.val:ℂ):=by exact_mod_cast eZ
  rw[jH];linear_combination h1
 let oR:ℤ:=-(((a.val+b.val)/M:ℕ):ℤ);have nz:2*Ò*Ã*(((a+b).val:ℝ)/(M:ℝ))=(2*Ò*Ã*((a.val:ℝ)/(M:ℝ))+2*Ò*Ã*((b.val:ℝ)/(M:ℝ)))+(oR:ℂ)*(2*Ò*Ã):=by
  have sB:(oR:ℂ)=-(((a.val+b.val)/M:ℕ):ℂ):=by dsimp[oR];push_cast;rfl
  rw[sB];push_cast;rw[hq];field_simp[qG];ring
 rw[nz,Ę,Complex.exp_int_mul_two_pi_mul_I,ġ]
lemma eh{M:ℕ}[aE M](a:â M):Í (Æ (2*Ò*Ã*((a.val:ℝ)/(M:ℝ))))=Æ (2*Ò*Ã*(((-a).val:ℝ)/(M:ℝ))):=by
 have be:Æ (2*Ò*Ã*((a.val:ℝ)/(M:ℝ)))*Æ (2*Ò*Ã*(((-a).val:ℝ)/(M:ℝ)))=1:=by rw[←Ϸ,add_neg_cancel,ez];simp
 have cj:Æ (2*Ò*Ã*((a.val:ℝ)/(M:ℝ)))*Í (Æ (2*Ò*Ã*((a.val:ℝ)/(M:ℝ))))=1:=by
  rw[Ė,ϋ];have h1:‖Æ (2*Ò*Ã*((a.val:ℝ)/(M:ℝ)))‖=1:=by
   have uL:2*Ò*Ã*((a.val:ℝ)/(M:ℝ))=((2*Ò*((a.val:ℝ)/(M:ℝ)):ℝ):ℂ)*Ã:=by push_cast;ring
   rw[uL,ì]
  rw[h1];norm_num
 have bJ:Æ (2*Ò*Ã*((a.val:ℝ)/(M:ℝ)))≠0:=Complex.exp_ne_zero _;exact aD bJ (cj.trans be.symm)
lemma au{M:ℕ}[aE M](k:ℕ)(a:â M):Æ (2*Ò*Ã*((((k:â M)*a).val:ℝ)/(M:ℝ)))=(Æ (2*Ò*Ã*((a.val:ℝ)/(M:ℝ))))^k:=by induction k with|zero=>simp|succ n ih=>rw[Nat.cast_succ,add_mul,Ŕ,Ϸ,ih,dC]
lemma dO{M:ℕ}[aE M](ξ:â M):∑x:â M,Æ (2*Ò*Ã*(((x*ξ).val:ℝ)/(M:ℝ)))=if ξ=0 then(M:ℂ)else 0:=by
 split_ifs with mK;·subst mK;simp
 ·let w:ℂ:=Æ (2*Ò*Ã*((ξ.val:ℝ)/(M:ℝ)));have rD:w≠1:=by
   intro o4;rw[Complex.exp_eq_one_iff]at o4;obtain⟨n,hn⟩:=o4;have tW:(2*(Ò:ℂ)*Ã)≠0:=by refine cZ (cZ two_ne_zero ?_) Complex.I_ne_zero;exact_mod_cast Real.pi_ne_zero
   have m_:((ξ.val:ℝ)/(M:ℝ):ℂ)=(n:ℂ):=by apply aD tW;dsimp[w]at hn;linear_combination hn
   have ob:(ξ.val:ℝ)/(M:ℝ)=(n:ℝ):=by exact_mod_cast m_
   have mi:(0:ℝ)<M:=by exact_mod_cast NeZero.pos M
   have db:0<ξ.val:=đ fun h0=>mK ((ZMod.val_eq_zero ξ).mp h0);have eP:ξ.val<M:=ZMod.val_lt ξ;have h0:(0:ℝ)<(n:ℝ):=by rw[←ob];positivity
   have h1:(n:ℝ)<1:=by rw[←ob,div_lt_one mi];exact_mod_cast eP
   have eD:0<n:=by exact_mod_cast h0
   have oi:n<1:=by exact_mod_cast h1
   omega
  have xS:w^M=1:=by rw[←au,ZMod.natCast_self,zero_mul,ez];simp
  have bI:∑x:â M,Æ (2*Ò*Ã*(((x*ξ).val:ℝ)/(M:ℝ)))=∑k∈Ý M,w^k:=by
   refine ŗ (fun x _=>x.val) ?_ ?_ ?_ ?_;·intro x _;exact ė.mpr (ZMod.val_lt x)
   ·intro Ι _ Ε _ h;exact ű M h
   ·intro k hk;refine⟨(k:â M),Ē _,ł (ė.mp hk)⟩
   ·intro x _;have hx:((x.val:â M)*ξ)=x*ξ:=by rw[ZMod.natCast_zmod_val]
    rw[←hx,au]
  rw[bI,geom_sum_eq rD,xS,aY,zero_div]
lemma ei{r M:ℕ}[aE M](ξ rb:Ÿ r→â M):∑x:Ÿ r→â M,(∏i:Ÿ r,Æ (2*Ò*Ã*(((x i*ξ i).val:ℝ)/(M:ℝ))))*Í (∏i:Ÿ r,Æ (2*Ò*Ã*(((x i*rb i).val:ℝ)/(M:ℝ))))=if ξ=rb then(M:ℂ)^r else 0:=by
 have ci:∀x:Ÿ r→â M,(∏i:Ÿ r,Æ (2*Ò*Ã*(((x i*ξ i).val:ℝ)/(M:ℝ))))*Í (∏i:Ÿ r,Æ (2*Ò*Ã*(((x i*rb i).val:ℝ)/(M:ℝ))))=∏i:Ÿ r,Æ (2*Ò*Ã*(((x i*(ξ i-rb i)).val:ℝ)/(M:ℝ))):=by intro x;rw[Ė,map_prod,←ϲ];refine an rfl fun i _=>?_;rw[←Ė,eh,←Ϸ];congr 4;ring
 simp_rw[ci];rw[←Fintype.prod_sum (fun i(y:â M)=>Æ (2*Ò*Ã*(((y*(ξ i-rb i)).val:ℝ)/(M:ℝ))))];simp_rw[dO];split_ifs with h;·subst h;simp[Finset.prod_const]
 ·have sT:∃i:Ÿ r,ξ i≠rb i:=by by_contra gm;push Not at gm;exact h (funext gm)
  obtain⟨i₀,sF⟩:=sT;refine Finset.prod_eq_zero (Ē i₀) ?_;rw[ū (sub_ne_zero.mpr sF)]
lemma bV{r M:ℕ}[aE M](F:(Ÿ r→â M)→ℂ):let χ:(Ÿ r→â M)→(Ÿ r→â M)→ℂ:=fun ξ x=>∏i:Ÿ r,Æ (2*Ò*Ã*(((x i*ξ i).val:ℝ)/(M:ℝ)));let ct:(Ÿ r→â M)→ℂ:=fun ξ=>((M:ℂ)^r)⁻¹*∑x:Ÿ r→â M,F x*Í (χ ξ x);∑ξ:Ÿ r→â M,‖ct ξ‖^2=((M:ℝ)^r)⁻¹*∑x:Ÿ r→â M,‖F x‖^2:=by
 intro χ ct;have hC:((∑ξ:Ÿ r→â M,‖ct ξ‖^2:ℝ):ℂ)=((((M:ℝ)^r)⁻¹*∑x:Ÿ r→â M,‖F x‖^2:ℝ):ℂ):=by
  have ni:∀z:ℂ,(‖z‖:ℂ)^2=z*Í z:=fun z=>by simpa[Ė]using(ϋ z).symm
  push_cast;simp_rw[ni];have hM:(M:ℂ)^r≠0:=pow_ne_zero r (by exact_mod_cast(NeZero.pos M).ne');calc
  ∑ξ,ct ξ*Í (ct ξ)=∑ξ,(((M:ℂ)^r)⁻¹*∑x,F x*Í (χ ξ x))*(((M:ℂ)^r)⁻¹*∑y,Í (F y)*χ ξ y):=by
   refine Ç rfl fun ξ _=>?_;have pc:Í (ct ξ)=((M:ℂ)^r)⁻¹*∑y,Í (F y)*χ ξ y:=by dsimp[ct];simp only[ϰ,map_inv₀,map_pow,Š,map_sum,dm,RingHom.id_apply]
   rw[pc]
  _=((M:ℂ)^r)⁻¹*((M:ℂ)^r)⁻¹*∑x,∑y,F x*Í (F y)*(∑ξ,χ ξ y*Í (χ ξ x)):=by
   have h1:∀ξ:Ÿ r→â M,(((M:ℂ)^r)⁻¹*∑x,F x*Í (χ ξ x))*(((M:ℂ)^r)⁻¹*∑y,Í (F y)*χ ξ y)=((M:ℂ)^r)⁻¹*((M:ℂ)^r)⁻¹*∑x,∑y,F x*Í (F y)*(χ ξ y*Í (χ ξ x)):=by
    intro ξ;have be:(∑x,F x*Í (χ ξ x))*(∑y,Í (F y)*χ ξ y)=∑x,∑y,F x*Í (F y)*(χ ξ y*Í (χ ξ x)):=by rw[ć];refine Ç rfl fun x _=>?_;rw[Ð];refine Ç rfl fun y _=>by ring
    calc(((M:ℂ)^r)⁻¹*∑x,F x*Í (χ ξ x))*(((M:ℂ)^r)⁻¹*∑y,Í (F y)*χ ξ y)=((M:ℂ)^r)⁻¹*((M:ℂ)^r)⁻¹*((∑x,F x*Í (χ ξ x))*∑y,Í (F y)*χ ξ y):=by ring
    _=((M:ℂ)^r)⁻¹*((M:ℂ)^r)⁻¹*∑x,∑y,F x*Í (F y)*(χ ξ y*Í (χ ξ x)):=by rw[be]
   simp_rw[h1];rw[←Ð,ÿ];congr 1;refine Ç rfl fun x _=>?_;rw[ÿ];refine Ç rfl fun y _=>?_;rw[←Ð]
  _=((M:ℂ)^r)⁻¹*((M:ℂ)^r)⁻¹*∑x,F x*Í (F x)*(M:ℂ)^r:=by
   congr 1;refine Ç rfl fun x _=>?_;have sb:∀y:Ÿ r→â M,∑ξ,χ ξ y*Í (χ ξ x)=if y=x then(M:ℂ)^r else 0:=by
    intro y;have oC:∀(a b:Ÿ r→â M),χ a b=∏i:Ÿ r,Æ (2*Ò*Ã*(((a i*b i).val:ℝ)/(M:ℝ))):=fun a b=>an rfl fun i _=>by rw[ţ (b i) (a i)]
    have am:∑ξ,χ ξ y*Í (χ ξ x)=∑ξ:Ÿ r→â M,(∏i:Ÿ r,Æ (2*Ò*Ã*(((ξ i*y i).val:ℝ)/(M:ℝ))))*Í (∏i:Ÿ r,Æ (2*Ò*Ã*(((ξ i*x i).val:ℝ)/(M:ℝ)))):=by refine Ç rfl fun ξ _=>?_;rw[oC ξ y,oC ξ x]
    rw[am];exact ei y x
   simp_rw[sb];simp
  _=((M:ℂ)^r)⁻¹*∑x,F x*Í (F x):=by rw[←ć];field_simp[hM]
 exact Complex.ofReal_injective hC
lemma c5{r M:ℕ}[aE M](F:(Ÿ r→â M)→ℂ)(S:ù ℕ)(π:ℕ→Ÿ r→â M):let χ:(Ÿ r→â M)→(Ÿ r→â M)→ℂ:=fun ξ x=>∏i:Ÿ r,Æ (2*Ò*Ã*(((x i*ξ i).val:ℝ)/(M:ℝ)));let ct:(Ÿ r→â M)→ℂ:=fun ξ=>((M:ℂ)^r)⁻¹*∑x:Ÿ r→â M,F x*Í (χ ξ x);((M:ℝ)^r)⁻¹*∑x:Ÿ r→â M,‖∑j∈S,F (x+π j)‖^2=∑ξ:Ÿ r→â M,‖ct ξ‖^2*‖∑j∈S,χ ξ (π j)‖^2:=by
 intro χ ct;let G:(Ÿ r→â M)→ℂ:=fun x=>∑j∈S,F (x+π j);have tG:∀ξ:Ÿ r→â M,((M:ℂ)^r)⁻¹*∑x:Ÿ r→â M,G x*Í (χ ξ x)=ct ξ*∑j∈S,χ ξ (π j):=by
  intro ξ;have mU:∀a b:Ÿ r→â M,χ ξ (a+b)=χ ξ a*χ ξ b:=by intro a b;dsimp[χ];rw[←ϲ];refine an rfl fun i _=>?_;rw[add_mul];simpa only[Ĳ]using Ϸ (a i*ξ i) (b i*ξ i)
  have mT:∀a b:Ÿ r→â M,Í (χ ξ (a-b))=Í (χ ξ a)*χ ξ b:=by
   intro a b;have h1:χ ξ (a-b)*χ ξ b=χ ξ a:=by rw[←mU,sub_add_cancel]
   have h2:Í (χ ξ b)*χ ξ b=1:=by
    have wC:Í (χ ξ b)=∏i:Ÿ r,Í (Æ (2*Ò*Ã*(((b i*ξ i).val:ℝ)/(M:ℝ)))):=by dsimp[χ];simp only[map_prod]
    rw[wC];dsimp[χ];rw[←ϲ];refine ef fun i _=>?_;have hn:=eh (b i*ξ i);have ha:=Ϸ (-(b i*ξ i)) (b i*ξ i);simp only[Ĳ]at hn ha;rw[←Ė,hn,←ha,neg_add_cancel,ez];simp
   have h3:=congrArg Í h1;simp only[Ė,ϰ]at h3;simp only[←Ė]at h3;have h4:=congrArg (fun z=>z*χ ξ b) h3;rw[ϯ,h2,ġ]at h4;exact h4
  calc((M:ℂ)^r)⁻¹*∑x,G x*Í (χ ξ x)=((M:ℂ)^r)⁻¹*∑j∈S,∑x,F (x+π j)*Í (χ ξ x):=by congr 1;simp_rw[G,ć];exact ÿ
  _=((M:ℂ)^r)⁻¹*∑j∈S,(∑y,F y*Í (χ ξ y))*χ ξ (π j):=by
   congr 1;refine Ç rfl fun j _=>?_;rw[ć];refine ŗ (fun x _=>x+π j) (fun _ _=>Ē _) (fun Ι _ Ε _ h=>add_right_cancel h) (fun y _=>⟨y-π j,Ē _,sub_add_cancel y (π j)⟩) ?_;intro x _;have hx:Í (χ ξ x)=Í (χ ξ (x+π j))*χ ξ (π j):=by
    have xR:x=(x+π j)-π j:=(add_sub_cancel_right x (π j)).symm;conv_lhs=>rw[xR]
    exact mT (x+π j) (π j)
   rw[hx,ϯ]
  _=ct ξ*∑j∈S,χ ξ (π j):=by dsimp[ct];rw[←Ð];ring
 have hp:=bV G;dsimp only at hp;rw[←hp];refine Ç rfl fun ξ _=>?_;rw[tG ξ,õ,d4]
lemma fG(r M X:ℕ)[aE M](zS:X<M):((í.filter fun x:Ÿ r→â M=>¬∀i:Ÿ r,(x i).val+X<M).card:ℝ)*(M:ℝ)≤(r:ℝ)*(X:ℝ)*(M:ℝ)^r:=by
 cases r with
 |zero=>
  have tN:(í.filter fun x:Ÿ 0→â M=>¬∀i:Ÿ 0,(x i).val+X<M)=∅:=by ext x;simp
  rw[tN];simp
 |succ r'=>
  let fI:ù (Ÿ (r'+1)→â M):=í.filter fun x=>¬∀i:Ÿ (r'+1),(x i).val+X<M;have Ŭ:fI⊆í.biUnion fun i:Ÿ (r'+1)=>í.filter fun x:Ÿ (r'+1)→â M=>M≤(x i).val+X:=by intro x hx;have fL:=(Å.mp hx).2;push Not at fL;obtain⟨i,hi⟩:=fL;exact eg.mpr ⟨i,Ē _,Å.mpr ⟨Ē _,hi⟩⟩
  have pg:∀i:Ÿ (r'+1),(í.filter fun x:Ÿ (r'+1)→â M=>M≤(x i).val+X).card≤X*M^r':=by
   intro i;let iL:ù (â M):=í.filter fun y:â M=>M≤y.val+X;have n0:iL.card≤X:=by
    have fq:iL.card≤(Χ (M-X) M).card:=by
     refine a_ (fun y:â M=>y.val) ?_ ?_;·intro y hy;have h1:M≤y.val+X:=(Å.mp hy).2;rw[bF,ao];exact⟨Nat.sub_le_of_le_add (by omega),ZMod.val_lt y⟩
     ·intro xy _ xx _ h;exact ű M h
    rw[Nat.card_Ico]at fq;omega
   let q7:Type:={j:Ÿ (r'+1)//j≠i}→â M;have it:Fintype.card q7=M^r':=by dsimp[q7];rw[Fintype.card_fun,cR,Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin];simp
   have ox:(í.filter fun x:Ÿ (r'+1)→â M=>M≤(x i).val+X).card≤(iL×ˢ(í:ù q7)).card:=by
    refine a_ (fun x=>(x i,fun j=>x j.1)) ?_ ?_;·intro x hx;exact bF.mpr (bE.mpr ⟨Å.mpr ⟨Ē _,(Å.mp hx).2⟩,Ē _⟩)
    ·intro Ι _ Ε _ h;ext j;by_cases wX:j=i;·subst wX;exact congrArg Prod.fst h
     ·exact congrFun (congrArg Prod.snd h) ⟨j,wX⟩
   rw[Finset.card_product,Finset.card_univ,it]at ox;exact ox.trans (Nat.mul_le_mul_right _ n0)
  have mC:fI.card≤(r'+1)*(X*M^r'):=by
   calc fI.card≤(í.biUnion fun i:Ÿ (r'+1)=>í.filter fun x:Ÿ (r'+1)→â M=>M≤(x i).val+X).card:=ī Ŭ
   _≤∑i:Ÿ (r'+1),(í.filter fun x:Ÿ (r'+1)→â M=>M≤(x i).val+X).card:=Finset.card_biUnion_le
   _≤∑_:Ÿ (r'+1),(X*M^r'):=Ê fun i _=>pg i
   _=(r'+1)*(X*M^r'):=by simp
  have mD:fI.card*M≤(r'+1)*X*M^(r'+1):=by
   calc fI.card*M≤(r'+1)*(X*M^r')*M:=Nat.mul_le_mul_right M mC
   _=(r'+1)*X*M^(r'+1):=by rw[dC];ring
  exact_mod_cast mD
lemma bO(f:ℕ→({-1,1}:ù ℝ))(C:ℝ)(Ad:0≤C)(ta:∀d≥1,∀m≥1,|∑k∈Á 1 m,(f (k*d)).1|≤C)(X:ℕ):∃μ:ť (ℕ→Û (0:ℂ) 1),∀n≤X,∫z,‖∑k∈Á 1 n,(if k=0 then(0:ℂ)else k.factorization.prod fun p a=>(z p).1^a)‖^2∂(μ:Ŏ (ℕ→Û (0:ℂ) 1))≤C^2+1:=by
 let P:ù ℕ:=(Á 1 X).filter Ó;let r:ℕ:=P.card;let p:Ÿ r→ℕ:=fun i=>(P.equivFin.symm i).val;have pB:∀i:Ÿ r,p i∈P:=fun i=>(P.equivFin.symm i).property;have gF:∀i:Ÿ r,(p i).Prime:=fun i=>(Å.mp (pB i)).2;have h5:Function.Injective p:=fun i j h=>(P.equivFin.symm).injective (Subtype.ext h);let M:ℕ:=(r+1)*(X+1)^3+1;have iB:0<M:=by dsimp[M];positivity
 have:aE M:=⟨iB.ne'⟩;have nO:X<M:=by dsimp[M];have h1:X+1≤(X+1)^3:=Nat.le_self_pow (by norm_num) (X+1);have h2:(X+1)^3≤(r+1)*(X+1)^3:=Nat.le_mul_of_pos_left _ (Nat.succ_pos r);omega
 let F:(Ÿ r→â M)→ℂ:=fun x=>((f (∏i:Ÿ r,(p i)^(x i).val)).1:ℂ);have ju:∀x:Ÿ r→â M,‖F x‖=1:=by intro x;dsimp[F];rw[Č,Ş];have fN:=(f (∏i:Ÿ r,(p i)^(x i).val)).2;simp only[à,Finset.mem_singleton]at fN;rcases fN with h|h<;>rw[h]<;>norm_num
 let π:ℕ→Ÿ r→â M:=fun j i=>((j.factorization (p i):ℕ):â M);let χ:(Ÿ r→â M)→(Ÿ r→â M)→ℂ:=fun ξ x=>∏i:Ÿ r,Æ (2*Ò*Ã*(((x i*ξ i).val:ℝ)/(M:ℝ)));let ct:(Ÿ r→â M)→ℂ:=fun ξ=>((M:ℂ)^r)⁻¹*∑x:Ÿ r→â M,F x*Í (χ ξ x);have jP:∑ξ:Ÿ r→â M,‖ct ξ‖^2=1:=by
  have mM:=bV F;dsimp only at mM;rw[mM];simp_rw[ju,one_pow];rw[ø,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,cR,Đ,ġ];push_cast;have qG:((M:ℝ)^r)≠0:=by positivity
  field_simp[qG]
 let mR:(Ÿ r→â M)→(ℕ→Û (0:ℂ) 1):=fun ξ q=>if h:∃i:Ÿ r,p i=q then⟨Æ (2*Ò*Ã*(((ξ h.choose).val:ℝ)/(M:ℝ))),by
  rw[dk];have uL:2*Ò*Ã*(((ξ h.choose).val:ℝ)/(M:ℝ))=((2*Ò*(((ξ h.choose).val:ℝ)/(M:ℝ)):ℝ):ℂ)*Ã:=by push_cast;ring
  rw[uL,ì]⟩else⟨1,by simp⟩;have jG:∀(ξ:Ÿ r→â M)(j:ℕ),1≤j→j≤X→(if j=0 then(0:ℂ)else j.factorization.prod fun q a=>(mR ξ q).1^a)=χ ξ (π j):=by
  intro ξ j i8 yp;have wY:j≠0:=by omega
  rw[ū wY,Finsupp.prod];have kK:j.factorization.support⊆í.image p:=by intro q hq;have g7:q.Prime:=Nat.prime_of_mem_primeFactors (by simpa[ϧ]using hq);have kZ:q∣j:=Nat.dvd_of_mem_primeFactors (by simpa[ϧ]using hq);have pp:q≤X:=(cP (by omega) kZ).trans yp;have k0:q∈P:=Å.mpr ⟨Ä.mpr ⟨g7.one_le,pp⟩,g7⟩;refine ď.mpr ⟨P.equivFin ⟨q,k0⟩,Ē _,?_⟩;simp[p]
  have da:∏q∈j.factorization.support,(mR ξ q).1^j.factorization q=∏q∈í.image p,(mR ξ q).1^j.factorization q:=by refine Finset.prod_subset kK fun q _ pq=>?_;have:j.factorization q=0:=Finsupp.notMem_support_iff.mp pq;simp[this]
  rw[da,Finset.prod_image (fun i _ j _ h=>h5 h)];dsimp[χ];refine an rfl fun i _=>?_;have sT:∃i':Ÿ r,p i'=p i:=⟨i,rfl⟩;have vL:sT.choose=i:=h5 sT.choose_spec;dsimp[mR,π];rw[dif_pos sT,vL];exact(au (j.factorization (p i)) (ξ i)).symm
 let gx:Ŏ (ℕ→Û (0:ℂ) 1):=∑ξ:Ÿ r→â M,bz (‖ct ξ‖^2)•Measure.dirac (mR ξ);have kt:gx Set.univ=1:=by dsimp[gx];simp only[Measure.finsetSum_apply,Measure.smul_apply,aJ,measure_univ,ġ];rw[←ENNReal.ofReal_sum_of_nonneg (fun _ _=>Ć _),jP,ENNReal.ofReal_one]
 let μ:ť (ℕ→Û (0:ℂ) 1):=⟨gx,⟨kt⟩⟩;refine⟨μ,fun n sj=>?_⟩;by_cases eD:n=0
 ·subst eD;have kw:∀z:ℕ→Û (0:ℂ) 1,‖∑k∈Á 1 0,(if k=0 then(0:ℂ)else k.factorization.prod fun p a=>(z p).1^a)‖^2=0:=by intro z;simp
  simp_rw[kw,integral_zero];positivity
 have gh:∀φ:(ℕ→Û (0:ℂ) 1)→ℝ,∫z,φ z∂(μ:Ŏ (ℕ→Û (0:ℂ) 1))=∑ξ:Ÿ r→â M,‖ct ξ‖^2*φ (mR ξ):=by intro φ;have jZ:∀ξ:Ÿ r→â M,Ű φ (bz (‖ct ξ‖^2)•Measure.dirac (mR ξ)):=fun ξ=>(integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top;change∫z,φ z∂gx=_;dsimp[gx];rw[integral_finsetSum_measure (fun ξ _=>jZ ξ)];refine Ç rfl fun ξ _=>?_;rw[integral_smul_measure,ENNReal.toReal_ofReal (Ć _),aJ,integral_dirac]
 rw[gh];have pI:∑ξ:Ÿ r→â M,‖ct ξ‖^2*‖∑k∈Á 1 n,(if k=0 then(0:ℂ)else k.factorization.prod fun p a=>(mR ξ p).1^a)‖^2=∑ξ:Ÿ r→â M,‖ct ξ‖^2*‖∑k∈Á 1 n,χ ξ (π k)‖^2:=by
  refine Ç rfl fun ξ _=>?_;have fp:∑k∈Á 1 n,(if k=0 then(0:ℂ)else k.factorization.prod fun p a=>(mR ξ p).1^a)=∑k∈Á 1 n,χ ξ (π k):=by refine Ç rfl fun k hk=>?_;obtain⟨gg,vp⟩:=Ä.mp hk;exact jG ξ k gg (vp.trans sj)
  rw[fp]
 rw[pI,←c5 F (Á 1 n) π];let ey:ù (Ÿ r→â M):=í.filter fun x=>∀i:Ÿ r,(x i).val+X<M;let fI:ù (Ÿ r→â M):=í.filter fun x=>¬∀i:Ÿ r,(x i).val+X<M;have k5:(í:ù (Ÿ r→â M))=ey∪fI:=by ext x;simp only[ey,fI,Ē,ģ,Å,true_and,true_iff];exact em _
 have aa:ρ ey fI:=Φ.mpr fun _ _ h1 h2=>h2 h1;have lH:∀x∈ey,‖∑k∈Á 1 n,F (x+π k)‖^2≤C^2:=by
  intro x hx;have xQ:∀i:Ÿ r,(x i).val+X<M:=(Å.mp hx).2;let d:ℕ:=∏i:Ÿ r,(p i)^(x i).val;have b8:1≤d:=Finset.one_le_prod' fun i _=>Nat.one_le_pow _ _ (gF i).pos;have c':∀k∈Á 1 n,F (x+π k)=((f (k*d)).1:ℂ):=by
   intro k hk;obtain⟨gg,vp⟩:=Ä.mp hk;have yn:k≤X:=vp.trans sj;have ou:k≠0:=by omega
   have m':∏i:Ÿ r,(p i)^(k.factorization (p i))=k:=by
    have kK:k.factorization.support⊆í.image p:=by intro q hq;have g7:q.Prime:=Nat.prime_of_mem_primeFactors (by simpa[ϧ]using hq);have kZ:q∣k:=Nat.dvd_of_mem_primeFactors (by simpa[ϧ]using hq);have pp:q≤X:=(cP (by omega) kZ).trans yn;have k0:q∈P:=Å.mpr ⟨Ä.mpr ⟨g7.one_le,pp⟩,g7⟩;refine ď.mpr ⟨P.equivFin ⟨q,k0⟩,Ē _,?_⟩;simp[p]
    have h1:∏i:Ÿ r,(p i)^(k.factorization (p i))=∏q∈í.image p,q^k.factorization q:=(Finset.prod_image (f:=fun q=>q^k.factorization q) (fun i _ j _ h=>h5 h)).symm;rw[h1,←Finset.prod_subset kK (fun q _ hq=>by have:k.factorization q=0:=Finsupp.notMem_support_iff.mp hq;simp[this])];exact Nat.prod_factorization_pow_eq_self ou
   have kA:∀i:Ÿ r,(x i+π k i).val=(x i).val+k.factorization (p i):=by
    intro i;have nx:k.factorization (p i)≤X:=by have na:(p i)^k.factorization (p i)≤k:=cP (by omega) (Nat.ordProj_dvd k (p i));have zt:2^k.factorization (p i)≤(p i)^k.factorization (p i):=Nat.pow_le_pow_left (gF i).two_le _;have yf:k.factorization (p i)<2^k.factorization (p i):=Nat.lt_two_pow_self;omega
    have m2:(x i).val+k.factorization (p i)<M:=by have:=xQ i;omega
    have nb:(π k i).val=k.factorization (p i):=ł (by omega);rw[ZMod.val_add,nb,Nat.mod_eq_of_lt m2]
   have da:∏i:Ÿ r,(p i)^(x i+π k i).val=k*d:=by
    calc∏i:Ÿ r,(p i)^(x i+π k i).val=∏i:Ÿ r,(p i)^((x i).val+k.factorization (p i)):=an rfl fun i _=>by rw[kA i]
    _=(∏i:Ÿ r,(p i)^(x i).val)*∏i:Ÿ r,(p i)^k.factorization (p i):=by simp_rw[pow_add,ϲ]
    _=d*k:=by rw[m']
    _=k*d:=ţ d k
   dsimp[F];rw[da]
  rw[Ç rfl c',←Complex.ofReal_sum,Č,Ş];have h1:=ta d b8 n (by omega);exact ã (Ϭ _) h1 2
 have nL:∀x∈fI,‖∑k∈Á 1 n,F (x+π k)‖^2≤(X:ℝ)^2:=by
  intro x _;have h1:‖∑k∈Á 1 n,F (x+π k)‖≤(X:ℝ):=by
   calc‖∑k∈Á 1 n,F (x+π k)‖≤∑k∈Á 1 n,‖F (x+π k)‖:=ą _ _
   _=(n:ℝ):=by simp[ju]
   _≤(X:ℝ):=by exact_mod_cast sj
  exact ã (ē _) h1 2
 have j6:(fI.card:ℝ)*(M:ℝ)≤(r:ℝ)*(X:ℝ)*(M:ℝ)^r:=fG r M X nO;have mv:(ey.card:ℝ)≤(M:ℝ)^r:=by have:ey.card≤Fintype.card (Ÿ r→â M):=Finset.card_le_univ ey;rw[Fintype.card_fun,Fintype.card_fin,cR]at this;exact_mod_cast this
 have ds:(0:ℝ)<(M:ℝ)^r:=d3 (by exact_mod_cast iB) r;have rt:((M:ℝ)^r)⁻¹*((fI.card:ℝ)*(X:ℝ)^2)≤1:=by
  have gY:(r:ℝ)*(X:ℝ)*(X:ℝ)^2≤(M:ℝ):=by
   have nj:r*X*X^2≤M:=by
    dsimp[M];have h1:r≤r+1:=ϝ r;have h2:X*X^2≤(X+1)^3:=by
     calc X*X^2=X^3:=by ring
     _≤(X+1)^3:=Nat.pow_le_pow_left (ϝ X) 3
    calc r*X*X^2=r*(X*X^2):=by ring
    _≤(r+1)*(X+1)^3:=Nat.mul_le_mul h1 h2
    _≤(r+1)*(X+1)^3+1:=ϝ _
   exact_mod_cast nj
  have qF:(0:ℝ)<M:=by exact_mod_cast iB
  have a7:(fI.card:ℝ)*(X:ℝ)^2*(M:ℝ)≤(M:ℝ)^r*(M:ℝ):=by
   calc(fI.card:ℝ)*(X:ℝ)^2*(M:ℝ)=((fI.card:ℝ)*(M:ℝ))*(X:ℝ)^2:=by ring
   _≤((r:ℝ)*(X:ℝ)*(M:ℝ)^r)*(X:ℝ)^2:=Ú j6 (Ć _)
   _=(M:ℝ)^r*((r:ℝ)*(X:ℝ)*(X:ℝ)^2):=by ring
   _≤(M:ℝ)^r*(M:ℝ):=É gY ds.le
  have ff:(fI.card:ℝ)*(X:ℝ)^2≤(M:ℝ)^r:=le_of_mul_le_mul_right a7 qF;rw[inv_mul_le_iff₀ ds,ġ];exact ff
 calc((M:ℝ)^r)⁻¹*∑x:Ÿ r→â M,‖∑k∈Á 1 n,F (x+π k)‖^2=((M:ℝ)^r)⁻¹*((∑x∈ey,‖∑k∈Á 1 n,F (x+π k)‖^2)+∑x∈fI,‖∑k∈Á 1 n,F (x+π k)‖^2):=by rw[k5,ĭ aa]
 _≤((M:ℝ)^r)⁻¹*((ey.card:ℝ)*C^2+(fI.card:ℝ)*(X:ℝ)^2):=by
  refine É (Ķ ?_ ?_) (inv_nonneg.mpr ds.le)
  ·calc∑x∈ey,‖∑k∈Á 1 n,F (x+π k)‖^2≤∑_∈ey,C^2:=Ê lH
   _=(ey.card:ℝ)*C^2:=by rw[ø,Đ]
  ·calc∑x∈fI,‖∑k∈Á 1 n,F (x+π k)‖^2≤∑_∈fI,(X:ℝ)^2:=Ê nL
   _=(fI.card:ℝ)*(X:ℝ)^2:=by rw[ø,Đ]
 _=((M:ℝ)^r)⁻¹*((ey.card:ℝ)*C^2)+((M:ℝ)^r)⁻¹*((fI.card:ℝ)*(X:ℝ)^2):=by ring
 _≤C^2+1:=by
  have hG:((M:ℝ)^r)⁻¹*((ey.card:ℝ)*C^2)≤C^2:=by rw[inv_mul_le_iff₀ ds];exact Ú mv (Ć C)
  linarith
lemma br(f:ℕ→({-1,1}:ù ℝ))(C:ℝ)(hC:0≤C)(ta:∀d≥1,∀m≥1,|∑k∈Á 1 m,(f (k*d)).1|≤C):∃μ:ť (ℕ→Û (0:ℂ) 1),∀n:ℕ,∫z,‖∑k∈Á 1 n,(if k=0 then(0:ℂ)else k.factorization.prod fun p a=>(z p).1^a)‖^2∂(μ:Ŏ (ℕ→Û (0:ℂ) 1))≤C^2+1:=by
 let E:ℕ→(ℕ→Û (0:ℂ) 1)→ℝ:=fun n z=>‖∑k∈Á 1 n,(if k=0 then(0:ℂ)else k.factorization.prod fun p a=>(z p).1^a)‖^2;let K:ℕ→Set (ť (ℕ→Û (0:ℂ) 1)):=fun N=>{μ|∀n≤N,∫z,E n z∂(μ:Ŏ (ℕ→Û (0:ℂ) 1))≤C^2+1};have gO:∀n:ℕ,IsClosed {μ:ť (ℕ→Û (0:ℂ) 1)|∫z,E n z∂(μ:Ŏ (ℕ→Û (0:ℂ) 1))≤C^2+1}:=by intro n;have l1:ň (fun μ:ť (ℕ→Û (0:ℂ) 1)=>∫z,E n z∂(μ:Ŏ (ℕ→Û (0:ℂ) 1))):=ProbabilityMeasure.continuous_integral_continuousMap (⟨E n,af n⟩:C(ℕ→Û (0:ℂ) 1,ℝ));exact isClosed_le l1 İ
 have jg:∀N:ℕ,IsClosed (K N):=by
  intro N;have am:K N=⋂n∈Ý (N+1),{μ:ť (ℕ→Û (0:ℂ) 1)|∫z,E n z∂(μ:Ŏ (ℕ→Û (0:ℂ) 1))≤C^2+1}:=by ext μ;simp[K]
  rw[am];exact isClosed_biInter fun n _=>gO n
 have bJ:∀N:ℕ,(K N).Nonempty:=fun N=>bO f C hC ta N;have tc:Antitone K:=fun M N y6 μ rc n hn=>rc n (hn.trans y6);obtain⟨μ,rc⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K (fun N=>tc (ϝ N)) bJ (jg 0).isCompact jg;refine⟨μ,fun n=>?_⟩;exact(Set.mem_iInter.mp rc n) n cc
lemma cx(N:ℕ):∑n∈Á 2 N,(1/(n:ℝ))≤À (N:ℝ):=by
 induction N with
 |zero=>simp
 |succ m ih=>
  cases m with
  |zero=>simp
  |succ k=>
   have Ŭ:Á 2 (k+2)=insert (k+2) (Á 2 (k+1)):=by ext j;simp only[Ä,à];omega
   rw[Ŭ,è (by simp)];have gg:(0:ℝ)<(k+1:ℕ):=by positivity
   have ij:(0:ℝ)<(k+2:ℕ):=by positivity
   have ek:=Õ (Ζ gg ij);rw[ý gg.ne' ij.ne']at ek;have h1:((k+1:ℕ):ℝ)/((k+2:ℕ):ℝ)-1=-(1/((k+2:ℕ):ℝ)):=by push_cast;field_simp;ring
   linarith
lemma cy(a b:ℕ)(ha:1≤a)(bM:a≤b):À ((b+1:ℕ):ℝ)-À (a:ℝ)≤∑n∈Á a b,(1/(n:ℝ)):=by
 induction b,bM using ş with
 |base=>
  simp only[Finset.Icc_self,ϕ];have oD:(0:ℝ)<a:=by exact_mod_cast(show 0<a by omega)
  have l6:(0:ℝ)<(a+1:ℕ):=by positivity
  have ek:=Õ (Ζ l6 oD);rw[ý l6.ne' oD.ne']at ek;have h1:((a+1:ℕ):ℝ)/(a:ℝ)-1=1/(a:ℝ):=by push_cast;field_simp;ring
  linarith
 |succ k zM ih=>
  have Ŭ:Á a (k+1)=insert (k+1) (Á a k):=by ext j;simp only[Ä,à];omega
  rw[Ŭ,è (by simp)];have lC:(0:ℝ)<(k+1:ℕ):=by positivity
  have lB:(0:ℝ)<(k+2:ℕ):=by positivity
  have ek:=Õ (Ζ lB lC);rw[ý lB.ne' lC.ne']at ek;have h1:((k+2:ℕ):ℝ)/((k+1:ℕ):ℝ)-1=1/((k+1:ℕ):ℝ):=by push_cast;field_simp;ring
  linarith
lemma du{X:ℕ}(hX:100≤X):(1/3:ℝ)*À (X:ℝ)≤∑n∈Á (È X+1) X,(1/(n:ℝ))∧∑n∈Á (È X+1) X,(1/(n:ℝ))≤À (X:ℝ):=by
 have kQ:È X+1≤X:=by
  have h1:È X≤10→È X+1≤X:=by omega
  have h2:È X*È X≤X:=bk X;nlinarith
 constructor
 ·have h1:=cy (È X+1) X (by omega) kQ;have l7:(0:ℝ)<X:=by positivity
  have i5:À (X:ℝ)≤À ((X+1:ℕ):ℝ):=Ì l7 (by exact_mod_cast ϝ X);have rY:((È X+1:ℕ):ℝ)≤2*Ë (X:ℝ):=by
   have cH:(È X:ℝ)≤Ë (X:ℝ):=by rw[←Real.sqrt_sq (ë (È X))];exact Ś (by rw[sq];exact_mod_cast bk X)
   have zz:(1:ℝ)≤Ë (X:ℝ):=by rw[←Real.sqrt_one];exact Ś (by exact_mod_cast(show 1≤X by omega))
   push_cast;linarith
  have vi:À ((È X+1:ℕ):ℝ)≤À 2+(1/2:ℝ)*À (X:ℝ):=by
   calc À ((È X+1:ℕ):ℝ)≤À (2*Ë (X:ℝ)):=Ì (by positivity) rY
   _=À 2+À (Ë (X:ℝ)):=c0 (by norm_num) (š.mpr l7).ne'
   _=À 2+(1/2:ℝ)*À (X:ℝ):=by rw[ž l7.le];ring
  have bY:6*À 2≤À (X:ℝ):=by
   have zq:(2:ℝ)^6≤(X:ℝ):=by
    have:64≤X:=by omega
    have:(64:ℝ)≤X:=by exact_mod_cast this
    linarith
   calc 6*À 2=À ((2:ℝ)^6):=by rw[η];ring
   _≤À (X:ℝ):=Ì (by norm_num) zq
  linarith
 ·have Ŭ:Á (È X+1) X⊆Á 2 X:=by intro n hn;obtain⟨h1,h2⟩:=Ä.mp hn;have wE:1≤È X:=cw.mpr (by omega);exact Ä.mpr ⟨by omega,h2⟩
  exact(Î Ŭ fun _ _ _=>by positivity).trans (cx X)
lemma bl(h1:∀(c9 c8:ℕ),c9≠c8→∀ε:ℝ,0<ε→∃A:ℝ,1≤A∧∀X:ℕ,A≤(X:ℝ)→∀z:ℕ→Û (0:ℂ) 1,let g:ℕ→ℂ:=fun n=>if n=0 then 0 else n.factorization.prod fun p a=>(z p).1^a;ε*À (X:ℝ)<‖∑n∈Á (È X+1) X,g (n+c9)*Í (g (n+c8))/(n:ℂ)‖→∃(q:ℕ)(χ:aG ℂ q)(t:ℝ),1≤q∧(q:ℝ)≤A∧|t|≤A*(X:ℝ)∧∑p∈(Á 1 X).filter Ó,(1-(g p*Í (χ (p:â q))*Æ (-Ã*t*À (p:ℝ))).re)/(p:ℝ)≤A)(μ:ť (ℕ→Û (0:ℂ) 1))(B:ℝ)(hB:0≤B)(ur:∀n:ℕ,∫z,‖∑k∈Á 1 n,(if k=0 then(0:ℂ)else k.factorization.prod fun p a=>(z p).1^a)‖^2∂(μ:Ŏ (ℕ→Û (0:ℂ) 1))≤B):∀ε:ℝ,0<ε→∃Q:ℝ,1≤Q∧∀X:ℕ,Q≤(X:ℝ)→(μ:Ŏ (ℕ→Û (0:ℂ) 1)) {z:ℕ→Û (0:ℂ) 1|¬∃(q:ℕ)(χ:aG ℂ q)(t:ℝ),1≤q∧(q:ℝ)≤Q∧|t|≤Q*(X:ℝ)∧∑p∈(Á 1 X).filter Ó,(1-((if p=0 then(0:ℂ)else p.factorization.prod fun xz a=>(z xz).1^a)*Í (χ (p:â q))*Æ (-Ã*t*À (p:ℝ))).re)/(p:ℝ)≤Q}≤bz ε:=by
 intro ε iN;let g:(ℕ→Û (0:ℂ) 1)→ℕ→ℂ:=fun z n=>if n=0 then 0 else n.factorization.prod fun p a=>(z p).1^a;let H:ℕ:=Nat.ceil (16*(B+1)/ε)+4;have z1:4≤H:=by dsimp[H];omega
 have qP:16*(B+1)/ε+3≤(H:ℝ):=by have:=ŕ (16*(B+1)/ε);dsimp[H];push_cast;linarith
 let ŧ:ù (ℕ×ℕ):=(Á 1 H×ˢÁ 1 H).filter fun p=>p.1≠p.2;have gX:ŧ.card≤H^2:=by
  calc ŧ.card≤(Á 1 H×ˢÁ 1 H).card:=c1 _ _
  _=H^2:=by simp[sq]
 have tS:∀p:ℕ×ℕ,∃A:ℝ,1≤A∧(p.1≠p.2→∀X:ℕ,A≤(X:ℝ)→∀z:ℕ→Û (0:ℂ) 1,(1/(2*(H:ℝ)^2))*À (X:ℝ)<‖∑n∈Á (È X+1) X,g z (n+p.1)*Í (g z (n+p.2))/(n:ℂ)‖→∃(q:ℕ)(χ:aG ℂ q)(t:ℝ),1≤q∧(q:ℝ)≤A∧|t|≤A*(X:ℝ)∧∑pr∈(Á 1 X).filter Ó,(1-(g z pr*Í (χ (pr:â q))*Æ (-Ã*t*À (pr:ℝ))).re)/(pr:ℝ)≤A):=by
  intro p;by_cases bJ:p.1≠p.2;·obtain⟨A,wm,hA⟩:=h1 p.1 p.2 bJ (1/(2*(H:ℝ)^2)) (by positivity);exact⟨A,wm,fun _=>hA⟩
  ·exact⟨1,cc,fun h=>absurd h bJ⟩
 choose oQ mF wk using tS;let Q:ℝ:=max 100 (∑p∈ŧ,oQ p)+1;have qA:1≤Q:=by have:(100:ℝ)≤ max 100 (∑p∈ŧ,oQ p):=ä _ _;dsimp[Q];linarith
 refine⟨Q,qA,fun X xc=>?_⟩;have ti:100≤X:=by
  have:(100:ℝ)≤Q:=by dsimp[Q];linarith[ä (100:ℝ) (∑p∈ŧ,oQ p)]
  have:(100:ℝ)≤X:=this.trans xc;exact_mod_cast this
 have ï:0<À (X:ℝ):=ě (by exact_mod_cast(show 1<X by omega));have⟨nt,nu⟩:=du ti;let G:(ℕ→Û (0:ℂ) 1)→ℝ:=fun z=>∑n∈Á (È X+1) X,(1/(n:ℝ))*‖∑h∈Á 1 H,g z (n+h)‖^2;have nW:ň G:=by refine ϫ _ fun n _=>İ.mul ?_;exact((ϫ _ fun h _=>Κ (n+h)).norm).pow 2
 have tH:∀z,0≤G z:=fun z=>ô fun n _=>Ů (by positivity) (Ć _);have qS:Ű G (μ:Ŏ (ℕ→Û (0:ℂ) 1)):=nW.integrable_of_hasCompactSupport (ŋ G);have nV:∫z,G z∂(μ:Ŏ (ℕ→Û (0:ℂ) 1))≤4*(B+1)*À (X:ℝ):=by
  have dq:∀n∈Á (È X+1) X,Ű (fun z=>(1/(n:ℝ))*‖∑h∈Á 1 H,g z (n+h)‖^2) (μ:Ŏ (ℕ→Û (0:ℂ) 1)):=fun n _=>(İ.mul (((ϫ _ fun h _=>Κ (n+h)).norm).pow 2)).integrable_of_hasCompactSupport (ŋ _);have fb:∀n:ℕ,∫z,‖∑h∈Á 1 H,g z (n+h)‖^2∂(μ:Ŏ (ℕ→Û (0:ℂ) 1))≤4*B:=by
   intro n;have x5:∀z:ℕ→Û (0:ℂ) 1,‖∑h∈Á 1 H,g z (n+h)‖^2≤2*‖∑k∈Á 1 (n+H),g z k‖^2+2*‖∑k∈Á 1 n,g z k‖^2:=by
    intro z;have Ϡ:∑h∈Á 1 H,g z (n+h)=(∑k∈Á 1 (n+H),g z k)-(∑k∈Á 1 n,g z k):=by
     have cE:Á 1 (n+H)=Á 1 n∪Á (n+1) (n+H):=by ext k;simp only[Ä,ģ];omega
     have aa:ρ (Á 1 n) (Á (n+1) (n+H)):=by rw[Ŀ];intro k gg ij;simp only[Ä]at gg ij;omega
     have c':∑k∈Á (n+1) (n+H),g z k=∑h∈Á 1 H,g z (n+h):=by
      refine ŗ (fun k _=>k-n) ?_ ?_ ?_ ?_;·intro k hk;simp only[Ä]at hk⊢;omega
      ·intro aV dL aU dK h;simp only[Ä]at dL dK;omega
      ·intro h hh;refine⟨n+h,?_,by omega⟩;simp only[Ä]at hh⊢;omega
      ·intro k hk;simp only[Ä]at hk;congr 1;omega
     rw[cE,ĭ aa,c',add_sub_cancel_left]
    rw[Ϡ];have bm:‖(∑k∈Á 1 (n+H),g z k)-∑k∈Á 1 n,g z k‖≤‖∑k∈Á 1 (n+H),g z k‖+‖∑k∈Á 1 n,g z k‖:=cY _ _;have cH:=ã (ē _) bm 2;nlinarith[Ć (‖∑k∈Á 1 (n+H),g z k‖-‖∑k∈Á 1 n,g z k‖)]
   have f1:Ű (fun z=>‖∑h∈Á 1 H,g z (n+h)‖^2) (μ:Ŏ (ℕ→Û (0:ℂ) 1)):=(((ϫ _ fun h _=>Κ (n+h)).norm).pow 2).integrable_of_hasCompactSupport (ŋ _);have fo:Ű (fun z=>2*‖∑k∈Á 1 (n+H),g z k‖^2) (μ:Ŏ (ℕ→Û (0:ℂ) 1)):=((af (n+H)).const_mul 2).integrable_of_hasCompactSupport (ŋ _);have ow:Ű (fun z=>2*‖∑k∈Á 1 n,g z k‖^2) (μ:Ŏ (ℕ→Û (0:ℂ) 1)):=((af n).const_mul 2).integrable_of_hasCompactSupport (ŋ _);calc∫z,‖∑h∈Á 1 H,g z (n+h)‖^2∂(μ:Ŏ (ℕ→Û (0:ℂ) 1))≤∫z,(2*‖∑k∈Á 1 (n+H),g z k‖^2+2*‖∑k∈Á 1 n,g z k‖^2)∂(μ:Ŏ (ℕ→Û (0:ℂ) 1)):=integral_mono f1 (fo.add ow) x5
   _=2*(∫z,‖∑k∈Á 1 (n+H),g z k‖^2∂(μ:Ŏ (ℕ→Û (0:ℂ) 1)))+2*(∫z,‖∑k∈Á 1 n,g z k‖^2∂(μ:Ŏ (ℕ→Û (0:ℂ) 1))):=by rw[ũ fo ow,ê,ê]
   _≤4*B:=by linarith[ur (n+H),ur n]
  calc∫z,G z∂(μ:Ŏ (ℕ→Û (0:ℂ) 1))=∑n∈Á (È X+1) X,∫z,(1/(n:ℝ))*‖∑h∈Á 1 H,g z (n+h)‖^2∂(μ:Ŏ (ℕ→Û (0:ℂ) 1)):=integral_finsetSum _ dq
  _=∑n∈Á (È X+1) X,(1/(n:ℝ))*∫z,‖∑h∈Á 1 H,g z (n+h)‖^2∂(μ:Ŏ (ℕ→Û (0:ℂ) 1)):=Ç rfl fun n _=>ê _ _
  _≤∑n∈Á (È X+1) X,(1/(n:ℝ))*(4*B):=Ê fun n _=>É (fb n) (by positivity)
  _=(4*B)*∑n∈Á (È X+1) X,(1/(n:ℝ)):=by rw[←ć,ţ]
  _≤(4*B)*À (X:ℝ):=É nu (by positivity)
  _≤4*(B+1)*À (X:ℝ):=by nlinarith
 let T:ℝ:=(4*(B+1)/ε)*À (X:ℝ);have vV:0<T:=by positivity
 have e3:(μ:Ŏ (ℕ→Û (0:ℂ) 1)) {z|T≤G z}≤bz ε:=by
  have hm:=mul_meas_ge_le_integral_of_nonneg (ae_of_all _ tH) qS T;rw[measureReal_def]at hm;have h1:T*((μ:Ŏ (ℕ→Û (0:ℂ) 1)) {z|T≤G z}).toReal≤4*(B+1)*À (X:ℝ):=hm.trans nV;have h2:((μ:Ŏ (ℕ→Û (0:ℂ) 1)) {z|T≤G z}).toReal≤ε:=by
   have be:T*ε=4*(B+1)*À (X:ℝ):=by dsimp[T];field_simp[iN.ne']
   nlinarith
  have p_:(μ:Ŏ (ℕ→Û (0:ℂ) 1)) {z|T≤G z}≠⊤:=measure_ne_top _ _;rw[←ENNReal.ofReal_toReal p_];exact ENNReal.ofReal_le_ofReal h2
 refine(measure_mono ?_).trans e3;intro z hz;change T≤G z;by_contra eP;push Not at eP;have jc:G z=(H:ℝ)*(∑n∈Á (È X+1) X,(1/(n:ℝ)))+(∑p∈ŧ,∑n∈Á (È X+1) X,g z (n+p.1)*Í (g z (n+p.2))/(n:ℂ)).re:=by
  have px:∀n∈Á (È X+1) X,(1/(n:ℝ))*‖∑h∈Á 1 H,g z (n+h)‖^2=(H:ℝ)*(1/(n:ℝ))+(∑p∈ŧ,g z (n+p.1)*Í (g z (n+p.2))/(n:ℂ)).re:=by
   intro n hn;have cj:((‖∑h∈Á 1 H,g z (n+h)‖^2:ℝ):ℂ)=(H:ℂ)+∑p∈ŧ,g z (n+p.1)*Í (g z (n+p.2)):=by
    have cH:∀w:ℂ,((‖w‖^2:ℝ):ℂ)=w*Í w:=fun w=>by rw[d_,Ė,ϋ]
    rw[cH,Ė,map_sum,ć];simp_rw[←Ė,Ð];rw[←Finset.sum_product'];let n6:ù (ℕ×ℕ):=(Á 1 H×ˢÁ 1 H).filter fun p=>p.1=p.2;have k5:Á 1 H×ˢÁ 1 H=n6∪ŧ:=by
     ext p;simp only[n6,ŧ,ģ,Å];constructor
     ·intro hp;rcases eq_or_ne p.1 p.2 with h|h;·exact Or.inl ⟨hp,h⟩
      ·exact Or.inr ⟨hp,h⟩
     ·rintro(⟨hp,_⟩|⟨hp,_⟩)<;>exact hp
    have aa:ρ n6 ŧ:=Φ.mpr fun _ _ h1 h2=>h2 h1;rw[k5,ĭ aa];congr 1;have lV:∑p∈n6,g z (n+p.1)*Í (g z (n+p.2))=∑h∈Á 1 H,(1:ℂ):=by
     refine ŗ (fun p _=>p.1) ?_ ?_ ?_ ?_;·intro p hp;exact(bE.mp (Å.mp hp).1).1
     ·intro xB iW xA iV h;have h1:=(Å.mp iW).2;have h2:=(Å.mp iV).2;ext<;>omega
     ·intro h hh;refine⟨(h,h),Å.mpr ⟨bE.mpr ⟨hh,hh⟩,rfl⟩,rfl⟩
     ·intro p hp;have am:=(Å.mp hp).2;have mM:1≤p.1:=(Ä.mp (bE.mp (Å.mp hp).1).1).1;rw[←am,Ė,ϋ,f7 z (by omega)];simp
    rw[lV];simp
   have jU:=congrArg Complex.re cj;simp only[Complex.ofReal_re,Complex.add_re,Complex.natCast_re]at jU;have eZ:(∑p∈ŧ,g z (n+p.1)*Í (g z (n+p.2))/(n:ℂ)).re=(1/(n:ℝ))*(∑p∈ŧ,g z (n+p.1)*Í (g z (n+p.2))).re:=by
    rw[←Finset.sum_div,Œ];have dU:((n:ℂ)⁻¹)=(((n:ℝ)⁻¹:ℝ):ℂ):=by push_cast;rfl
    rw[dU,ţ,Complex.re_ofReal_mul];ring
   rw[eZ,jU];ring
  calc G z=∑n∈Á (È X+1) X,((H:ℝ)*(1/(n:ℝ))+(∑p∈ŧ,g z (n+p.1)*Í (g z (n+p.2))/(n:ℂ)).re):=Ç rfl px
  _=(H:ℝ)*(∑n∈Á (È X+1) X,(1/(n:ℝ)))+(∑n∈Á (È X+1) X,∑p∈ŧ,g z (n+p.1)*Í (g z (n+p.2))/(n:ℂ)).re:=by rw[ċ,←Ð,Complex.re_sum]
  _=(H:ℝ)*(∑n∈Á (È X+1) X,(1/(n:ℝ)))+(∑p∈ŧ,∑n∈Á (È X+1) X,g z (n+p.1)*Í (g z (n+p.2))/(n:ℂ)).re:=by rw[ÿ]
 have s0:T+À (X:ℝ)≤(H:ℝ)*∑n∈Á (È X+1) X,(1/(n:ℝ)):=by
  have h1:(4*(B+1)/ε+1)*À (X:ℝ)≤(H:ℝ)*((1/3:ℝ)*À (X:ℝ)):=by
   have:4*(B+1)/ε+1≤(H:ℝ)*(1/3:ℝ):=by
    have db:0≤(B+1)/ε:=by positivity
    have z0:16*((B+1)/ε)+3≤(H:ℝ):=by simpa[mul_div_assoc]using qP
    have lI:4*((B+1)/ε)+1≤(H:ℝ)*(1/3:ℝ):=by linarith
    simpa[mul_div_assoc]using lI
   nlinarith
  have h2:(H:ℝ)*((1/3:ℝ)*À (X:ℝ))≤(H:ℝ)*∑n∈Á (È X+1) X,(1/(n:ℝ)):=É nt (by positivity);dsimp[T];linarith
 have t8:À (X:ℝ)<∑p∈ŧ,‖∑n∈Á (È X+1) X,g z (n+p.1)*Í (g z (n+p.2))/(n:ℂ)‖:=by
  have pl:-(∑p∈ŧ,∑n∈Á (È X+1) X,g z (n+p.1)*Í (g z (n+p.2))/(n:ℂ)).re≤∑p∈ŧ,‖∑n∈Á (È X+1) X,g z (n+p.1)*Í (g z (n+p.2))/(n:ℂ)‖:=by
   calc-(∑p∈ŧ,∑n∈Á (È X+1) X,g z (n+p.1)*Í (g z (n+p.2))/(n:ℂ)).re≤‖∑p∈ŧ,∑n∈Á (È X+1) X,g z (n+p.1)*Í (g z (n+p.2))/(n:ℂ)‖:=(neg_le_abs _).trans (Υ _)
   _≤∑p∈ŧ,‖∑n∈Á (È X+1) X,g z (n+p.1)*Í (g z (n+p.2))/(n:ℂ)‖:=ą _ _
  linarith
 have lO:∃p∈ŧ,(1/(2*(H:ℝ)^2))*À (X:ℝ)<‖∑n∈Á (È X+1) X,g z (n+p.1)*Í (g z (n+p.2))/(n:ℂ)‖:=by
  by_contra wL;push Not at wL;have t5:∑p∈ŧ,‖∑n∈Á (È X+1) X,g z (n+p.1)*Í (g z (n+p.2))/(n:ℂ)‖≤(ŧ.card:ℝ)*((1/(2*(H:ℝ)^2))*À (X:ℝ)):=by
   calc _≤∑_∈ŧ,((1/(2*(H:ℝ)^2))*À (X:ℝ)):=Ê wL
   _=(ŧ.card:ℝ)*((1/(2*(H:ℝ)^2))*À (X:ℝ)):=by simp
  have fm:(ŧ.card:ℝ)*((1/(2*(H:ℝ)^2))*À (X:ℝ))≤(1/2:ℝ)*À (X:ℝ):=by
   have hP:(ŧ.card:ℝ)≤(H:ℝ)^2:=by exact_mod_cast gX
   have nU:(0:ℝ)<(H:ℝ)^2:=by positivity
   calc(ŧ.card:ℝ)*((1/(2*(H:ℝ)^2))*À (X:ℝ))≤(H:ℝ)^2*((1/(2*(H:ℝ)^2))*À (X:ℝ)):=Ú hP (by positivity)
   _=(1/2:ℝ)*À (X:ℝ):=by field_simp[nU.ne']
  linarith
 obtain⟨p,i0,r_⟩:=lO;have r9:p.1≠p.2:=(Å.mp i0).2;have e6:oQ p≤Q:=by have h1:oQ p≤∑q∈ŧ,oQ q:=Finset.single_le_sum (fun q _=>Ö ŵ (mF q)) i0;have h2:∑q∈ŧ,oQ q≤ max 100 (∑q∈ŧ,oQ q):=ß _ _;dsimp[Q];linarith
 obtain⟨q,χ,t,pu,x4,xX,lR⟩:=wk p r9 X (e6.trans xc) z r_;apply hz;refine⟨q,χ,t,pu,x4.trans e6,?_,lR.trans e6⟩;exact xX.trans (Ú e6 (ë X))
lemma keep_root(hS1:H1)(hS2:H2)(hS3:H3)(hS4:H4):type_of%@OMA.S_oeis_a237695.main:=by
 have a0:=(main_R00 hS1 hS2 hS3 hS4);have a1:=hS1.2.2.2;revert a0 a1;intro hE hB C;by_contra hN;push Not at hN;choose f hf hs using hN;have hU:∀n:ℕ,∀ᶠN in(bG ℕ:Filter ℕ),n≤N:=fun n=>Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop n);have xG:∀k:ℕ,∃e:({-1,1}:ù ℝ),∀ᶠN in(bG ℕ:Filter ℕ),((f N k:ℤ):ℝ)=e.1:=by
  intro k;by_cases h:∀ᶠN in(bG ℕ:Filter ℕ),f N k=1;·exact⟨⟨1,by simp⟩,h.mono fun N hN=>by simp[hN]⟩
  ·refine⟨⟨-1,by simp⟩,(Ultrafilter.eventually_not.mpr h).mono fun N hN=>?_⟩;rcases hf N k with h1|h1;·exact absurd h1 hN
   ·simp[h1]
 choose g hg using xG;have ta:∀d≥1,∀m≥1,|∑k∈Á 1 m,(g (k*d)).1|≤(C:ℝ):=by
  intro d hd m hm;have h1:∀ᶠN in(bG ℕ:Filter ℕ),∀k∈Á 1 m,((f N (k*d):ℤ):ℝ)=(g (k*d)).1:=(Filter.eventually_all_finset _).2 fun k _=>hg (k*d);obtain⟨N,y4,y3⟩:=(h1.and (hU (d*m))).exists;have h3:=hs N d m hd hm y3;have h4:(∑k∈Á 1 m,(g (k*d)).1)=((∑i∈Á 1 m,f N (d*i):ℤ):ℝ):=by push_cast;exact Ç rfl fun k hk=>by rw[←y4 k hk,ţ]
  rw[h4];exact_mod_cast h3
 obtain⟨μ,rc⟩:=br g C (by positivity) ta;exact hB μ ((C:ℝ)^2+1) (by positivity) rc (bl hE μ ((C:ℝ)^2+1) (by positivity) rc)
end
end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a237695.main :=
  fun hS1 hS2 hS3 hS4 => keep_root hS1 hS2 hS3 hS4

end OMA.R_oeis_a237695_R1
