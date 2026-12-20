import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1
import Mathlib

/-! Combine contour height, truncation, and zero-sum bounds for prime progressions. -/
-- Credit: @ZJU-LAPUTA

open Finset Real Set
open scoped BigOperators Classical Interval

namespace OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H3_R1

def H1 : Prop :=
  (
    let zeros (f : ℂ → ℂ) := {p : (Σ z : ℂ,
      Fin (Int.toNat (MeromorphicOn.divisor f Set.univ z))) // p.1≠0}
    let factor (m : ℕ) (z : ℂ) := (1-z)*Complex.exp (-Complex.logTaylor (m+1) (-z))
    ∀ (f : ℂ → ℂ) (r : ℝ), 0≤r → (∃ z, f z≠0) → Differentiable ℂ f →
      (∀ e : ℝ, 0<e → ∃ C > (0:ℝ), ∀ z, ‖f z‖≤exp (C*(1+‖z‖)^(r+e))) →
      ∃ p : Polynomial ℂ, p.degree≤⌊r⌋₊ ∧ ∀ z,
        f z=Complex.exp (p.eval z)*z^(analyticOrderNatAt f 0)*
          ∏' w : zeros f, factor ⌊r⌋₊ (z/w.1.1)
  ) → (
    let Z {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :=
      {p : (Σ z : ℂ, Fin (Int.toNat (MeromorphicOn.divisor
        (fun s => (q:ℂ)^(s/2)*χ.completedLFunction s) Set.univ z))) // p.1≠0}
    (
      ∃ C > (0:ℝ), ∀ {q : ℕ} [NeZero q], 3≤q → ∀ {χ : DirichletCharacter ℂ q},
        χ≠1 → DirichletCharacter.IsPrimitive χ → ∀ T : ℝ, 2≤T → ∃ U : ℝ, T≤U ∧ U≤T+1 ∧
          ∀ s : ℂ, abs s.im=U → -(1:ℝ)/2 ≤ s.re → s.re ≤ 2 →
            χ.LFunction s≠0 ∧ ‖logDeriv χ.LFunction s‖≤C*(log q+log (T+3)+1)^2
    ) ∧ (
      ∃ A > (0:ℝ), ∀ {q : ℕ} [NeZero q], 3≤q → ∀ {χ : DirichletCharacter ℂ q},
        χ≠1 → DirichletCharacter.IsPrimitive χ → ∀ {s : ℂ}, 1 < s.re → s.re ≤ 2 → ∀ S : Set (Z χ),
          -(logDeriv χ.LFunction s).re ≤ -(∑' p : S, (1/(s-p.1.1.1)).re)+A*(log q+log (abs s.im+2))
    )
  )

def H2 : Prop :=
  let zeros (f : ℂ → ℂ) := {p : (Σ z : ℂ,
    Fin (Int.toNat (MeromorphicOn.divisor f Set.univ z))) // p.1≠0}
  let Z {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) := zeros (fun s => (q:ℂ)^(s/2)*χ.completedLFunction s)
  let prim {q : ℕ} (χ : DirichletCharacter ℂ q) :=
    3≤q ∧ χ≠1 ∧ χ.IsPrimitive
  let L (q : ℕ) (u : ℝ) := log q+log (u+2)
  let R {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (t : ℝ) (e : Option ℂ) (S : Finset (Z χ)) :=
    ∀ p, p∈S ↔ let z := p.1.1; (0<z.re ∧ z.re<1 ∧ abs z.im<t) ∧
      match e with | none => True | some b => z≠b ∧ z≠1-b
  let K (x : ℕ) (z : ℂ) := ((x:ℂ)^z-1)/z
  (let factor (m : ℕ) (z : ℂ) := (1-z)*Complex.exp (-Complex.logTaylor (m+1) (-z))
  ∀ (f : ℂ → ℂ) (r : ℝ), 0≤r → (∃ z, f z≠0) → Differentiable ℂ f →
    (∀ e : ℝ, 0<e → ∃ C > (0:ℝ), ∀ z, ‖f z‖≤exp (C*(1+‖z‖)^(r+e))) →
    ∃ p : Polynomial ℂ, p.degree≤⌊r⌋₊ ∧ ∀ z,
      f z=Complex.exp (p.eval z)*z^(analyticOrderNatAt f 0)*
        ∏' w : zeros f, factor ⌊r⌋₊ (z/w.1.1)) → (∃ A > (0:ℝ), ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, prim χ →
    ∀ {s : ℂ}, 1 < s.re → s.re ≤ 2 → ∀ S : Set (Z χ),
      -(logDeriv χ.LFunction s).re ≤ -(∑' p : S, (1/(s-p.1.1.1)).re)+A*L q (abs s.im)) →
  ∃ A>(0:ℝ), ∀ c>(0:ℝ), ∃ B>(0:ℝ), ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, prim χ →
    ∀ e t, ∃ S : Finset (Z χ), R t e S ∧
    (∀ {x : ℕ} {u : ℝ} (U : Finset (Z χ)), 2<x → 2≤t → t≤x → t≤u → u≤t+1 → R u e U →
      ‖(∑ p∈U,K x p.1.1)-(∑ p∈S,K x p.1.1)‖≤A*((x:ℝ)/t*(log ((q*x:ℕ):ℝ))^2)) ∧
    (let normal (z : ℂ) := 0<z.re ∧ χ.LFunction z=0
     let real (z : ℂ) := normal z ∧ z.im=0
     let isolated (z : ℂ) := real z ∧ 1-z.re≤c/log q
     let E (z : ℂ) := real z ∧ z.re<1 ∧ 1-c/log q<z.re
     (∀ z, normal z → (χ^2≠1 ∨ z.im≠0) → c/L q (abs z.im)≤1-z.re) →
     (∀ z w, isolated z → isolated w → z=w) →
     (match e with | none => ¬∃ z, E z | some z => E z) → 0<t →
      (∑ p∈S,‖1/p.1.1‖)≤B*(L q ⌈t⌉₊)^2)

def H3 : Prop :=
  let Z {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :=
    {p : (Σ z : ℂ, Fin (Int.toNat (MeromorphicOn.divisor
      (fun s => (q:ℂ)^(s/2)*χ.completedLFunction s) Set.univ z))) // p.1≠0}
  let prim {q : ℕ} (χ : DirichletCharacter ℂ q) :=
    3≤q ∧ χ≠1 ∧ χ.IsPrimitive
  let R {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (t : ℝ) (e : Option ℂ) (S : Finset (Z χ)) :=
    ∀ p, p∈S ↔ let z := p.1.1; (0<z.re ∧ z.re<1 ∧ abs z.im<t) ∧
      match e with | none => True | some b => z≠b ∧ z≠1-b
  let K (x : ℕ) (z : ℂ) := ((x:ℂ)^z-1)/z
  let Λ {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) := χ n*(ArithmeticFunction.vonMangoldt n:ℂ)
  let H {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ) := (∑ n∈Ico 1 x, Λ χ n)+(1/2:ℂ)*Λ χ x
  let P (q x : ℕ) (t : ℝ) := (x:ℝ)/t*(log ↑(q*x))^2
  (∃ C>(0:ℝ), ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, prim χ →
    ∀ t : ℝ, 2≤t → ∃ u : ℝ, t≤u ∧ u≤t+1 ∧ ∀ s : ℂ, abs s.im=u → -(1:ℝ)/2 ≤ s.re → s.re ≤ 2 →
      χ.LFunction s≠0 ∧ ‖logDeriv χ.LFunction s‖≤C*(log q+log (t+3)+1)^2) →
  (let V {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℕ) (s t : ℝ) :=
    (1/(2*Real.pi*Complex.I):ℂ) • (Complex.I • ∫ y in -t..t,
      let z : ℂ := (s:ℂ)+y*Complex.I
      logDeriv χ.LFunction z * (-((x:ℂ)^z/z)))
  ∃ C>(0:ℝ), ∀ {q : ℕ} [NeZero q], 3≤q → ∀ χ : DirichletCharacter ℂ q, ∀ {x : ℕ}, 2<x →
    ∀ {t u : ℝ}, 2≤t → t≤x → t≤u → let s := 1+1/log (x:ℝ); ‖V χ x s u-V χ 1 s u-H χ x‖≤C*P q x t) →
  (∃ C>(0:ℝ), ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, prim χ → ∀ {x : ℕ}, 2<x →
    ∀ {t : ℝ}, 2≤t → t≤x → ∀ (c : ℝ) e,
    let E (b : ℂ) := χ.LFunction b=0 ∧ b.im=0 ∧ 0<b.re ∧ b.re<1 ∧ 1-c/log q<b.re
    (match e with
     | none => ¬∃ b, E b
     | some b => E b ∧ χ^2=1 ∧ analyticOrderNatAt χ.LFunction b=1 ∧ b≠1-b) →
    ∃ u, t≤u ∧ u≤t+1 ∧ ∀ S : Finset (Z χ), R u e S →
      let W := match e with | none => 0 | some b => -K x b-K x (1-b)
      ‖(∑ n∈Icc 1 x, (ArithmeticFunction.vonMangoldt n:ℂ)*χ n)+(∑ p∈S,K x p.1.1)-W‖≤C*P q x t)

def H4 : Prop :=
  let ψ {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ) :=
    ∑ n ∈ Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ)*χ (n:ZMod q)
  let K (x : ℕ) (z : ℂ) := ((x:ℂ)^z-1)/z
  (∀ e > (0:ℝ), ∃ c > 0,
    ∀ q [NeZero q] (χ : DirichletCharacter ℂ q), χ^2=1 → χ≠1 →
      ∀ t : ℝ, 1-c*(q:ℝ)^(-e)<t → χ.LFunction t≠0) →
  (∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    χ≠1 → χ.IsPrimitive → ∀ {x : ℕ}, 3≤x →
    let t := exp (sqrt (log x))
    (q:ℝ)≤t → ∃ (S : Multiset ℂ) (e : Option ℂ),
    (∀ z ∈ S, c/(log q+log (t+2))≤1-z.re) ∧
    (S.map (fun z => ‖(1:ℂ)/z‖)).sum≤C*(log q+log ((⌈t⌉₊:ℝ)+2))^2 ∧
    (match e with
     | none => True
     | some b => χ^2=1 ∧ χ.LFunction b=0 ∧ b.im=0 ∧ 3/4≤b.re ∧ b.re<1) ∧
    let W := match e with | none => 0 | some b => -K x b-K x (1-b)
    ‖ψ χ x+(S.map (K x)).sum-W‖≤C*((x:ℝ)/t*(log ((q*x:ℕ):ℝ))^2)) →
  (∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
    ∀ q : ℕ, 0 < q → (q:ℝ) ≤ x^(1/3:ℝ) → ∀ a : (ZMod q)ˣ,
      |({p : ℕ | p.Prime ∧ (p : ZMod q) = (a : ZMod q) ∧ p ≤ x}.ncard : ℝ) -
        (Nat.primeCounting ⌊x⌋₊ : ℝ)/q.totient| ≤ C*x/(log x)^A)

section

private theorem nonprincipalLevel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ≠1) : 3≤q := by
  by_contra! hq
  interval_cases q
  · exact (NeZero.ne 0) rfl
  · exact hχ (Subsingleton.elim _ _)
  · apply hχ
    ext x
    have hx : x=1 := Subsingleton.elim _ _
    subst x
    simp

private theorem divisorIndexedZero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ}
    (i : Fin (Int.toNat (MeromorphicOn.divisor f univ z))) : f z=0 := by
  have ha : AnalyticAt ℂ f z := hf.analyticAt z
  have hM : MeromorphicOn f univ := fun w _ => (hf.analyticAt w).meromorphicAt
  by_contra hne
  have hOrder : meromorphicOrderAt f z=0 := by
    simp [ha.meromorphicOrderAt_eq,ha.analyticOrderAt_eq_zero.mpr hne]
  have hDiv : MeromorphicOn.divisor f univ z=0 := by
    simp [MeromorphicOn.divisor_apply hM (mem_univ z),hOrder]
  have hlt : 0 < Int.toNat (MeromorphicOn.divisor f univ z) := Nat.zero_lt_of_lt i.isLt
  rw [hDiv] at hlt
  omega

private theorem indexedLZero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ≠1)
    {z : ℂ} (hz : 0<z.re) (i : Fin (Int.toNat (MeromorphicOn.divisor
      (fun w => (q:ℂ)^(w/2)*χ.completedLFunction w) univ z))) : χ.LFunction z=0 := by
  have hq : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have ha : Differentiable ℂ (fun w : ℂ => (q:ℂ)^(w/2)) :=
    (differentiable_id.div_const 2).const_cpow (.inl hq)
  have h := divisorIndexedZero (ha.mul (χ.differentiable_completedLFunction hχ)) i
  have hpow : (q:ℂ)^(z/2)≠0 := by simp [hq]
  have hCompleted : χ.completedLFunction z=0 := (mul_eq_zero.mp h).resolve_left hpow
  have hz0 : z≠0 := fun h => by simpa [h] using hz
  rw [χ.LFunction_eq_completed_div_gammaFactor z (.inl hz0), hCompleted, zero_div]

private theorem heightWindow {x : ℕ} (hx : 3≤x) :
    2≤exp (sqrt (log (x:ℝ))) ∧ exp (sqrt (log (x:ℝ)))≤x := by
  have hx3 : (3:ℝ)≤x := by exact_mod_cast hx
  have hxPos : (0:ℝ)<x := by linarith
  have hLogThree : 1≤log (3:ℝ) := by
    have h := le_log_one_add_of_nonneg (x := (2:ℝ)) (by norm_num)
    norm_num at h
    exact h
  have hLog : 1≤log (x:ℝ) := hLogThree.trans (log_le_log (by norm_num) hx3)
  have hRoot : 1 ≤ sqrt (log (x:ℝ)) := by simpa only [sqrt_one] using sqrt_le_sqrt hLog
  have hSquare := sq_sqrt (zero_le_one.trans hLog)
  have hRootLe : sqrt (log (x:ℝ))≤log (x:ℝ) := by
    have h := mul_nonneg (show 0 ≤ sqrt (log (x:ℝ))-1 by linarith) (sqrt_nonneg (log (x:ℝ)))
    nlinarith
  have hExpOne : (2:ℝ)≤exp 1 := by
    have hh := add_one_le_exp (1:ℝ)
    norm_num at hh
    exact hh
  exact ⟨hExpOne.trans (exp_le_exp.mpr hRoot),
    by simpa only [exp_log hxPos] using exp_le_exp.mpr hRootLe⟩

set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1.H3 := by
  intro hHeight hCut hExplicit hTreatment hZeroFree hPerron hHadamard hSiegel
  obtain ⟨hHeight,hSelectable⟩ := hHeight hHadamard
  have hSelection := hCut hHadamard (by
    obtain ⟨A,hA,h⟩ := hSelectable
    refine ⟨A,hA,?_⟩
    intro q inst χ hχ s hs hs2 S
    exact h hχ.1 hχ.2.1 hχ.2.2 hs hs2 S)
  have hFormula := hExplicit (by
    obtain ⟨A,hA,h⟩ := hHeight
    refine ⟨A,hA,?_⟩
    intro q inst χ hχ t hT
    exact h hχ.1 hχ.2.1 hχ.2.2 t hT) hPerron
  obtain ⟨a,ha,hZero⟩ := hZeroFree
  let c := min (a/4) (log 3/4)
  have hc : 0<c := lt_min (by positivity) (div_pos (log_pos (by norm_num)) (by norm_num))
  have hca : c≤a/4 := min_le_left _ _
  have hc3 : c≤log 3/4 := min_le_right _ _
  obtain ⟨A,hA,hS⟩ := hSelection
  obtain ⟨B,hB,hS⟩ := hS c hc
  obtain ⟨D,hD,hFormula⟩ := hFormula
  let C := A+B+D
  apply hTreatment hSiegel
  refine ⟨c,hc,C,by dsimp [C]; positivity,?_⟩
  intro q inst χ hχ hPrim x hx
  dsimp only
  intro hqRange
  let t := exp (sqrt (log (x:ℝ)))
  let Z := {p : (Σ z : ℂ, Fin (Int.toNat (MeromorphicOn.divisor
    (fun s => (q:ℂ)^(s/2)*χ.completedLFunction s) univ z))) // p.1≠0}
  let K (z : ℂ) := ((x:ℂ)^z-1)/z
  let E (z : ℂ) := χ.LFunction z=0 ∧ z.im=0 ∧ 0<z.re ∧ z.re<1 ∧ 1-c/log q<z.re
  let T (z : ℂ) := (0<z.re ∧ χ.LFunction z=0) ∧ z.im=0 ∧ 1-z.re≤c/log q
  have q3 := nonprincipalLevel χ hχ
  have hq3 : (3:ℝ)≤q := by exact_mod_cast q3
  have hqLog := log_le_log (by norm_num : (0:ℝ)<3) hq3
  have hqPos : 0<log (q:ℝ) := (log_pos (by norm_num : (1:ℝ)<3)).trans_le hqLog
  have hcSmall : c/log (q:ℝ)≤1/4 := by
    apply (div_le_iff₀ hqPos).2
    linarith
  have hShrink : c/log (q:ℝ)≤a/log (q:ℝ) := div_le_div_of_nonneg_right (by linarith) hqPos.le
  have hDenom (v : ℝ) (hv : 0≤v) : 0<log (q:ℝ)+log (v+2) :=
    add_pos_of_pos_of_nonneg hqPos (log_nonneg (by linarith))
  obtain ⟨hRegular,hUnique,hSimple⟩ := hZero χ hχ
  have hT' (z : ℂ) (hz : T z) :
      (0<z.re ∧ χ.LFunction z=0) ∧ z.im=0 ∧ 1-z.re≤a/log q :=
    ⟨hz.1,hz.2.1,hz.2.2.trans hShrink⟩
  have hUni (z w : ℂ) (hz : T z) (hw : T w) : z=w := hUnique z w (hT' z hz) (hT' w hw)
  have hReg (z : ℂ) (hz : 0<z.re ∧ χ.LFunction z=0) (hr : χ^2≠1 ∨ z.im≠0) :
      c/(log q+log (abs z.im+2))≤1-z.re :=
    (div_le_div_of_nonneg_right (by linarith) (hDenom _ (abs_nonneg _)).le).trans (hRegular z hz hr)
  have hEToT (z : ℂ) (hz : E z) : T z := ⟨⟨hz.2.2.1,hz.1⟩,hz.2.1,by linarith [hz.2.2.2.2]⟩
  have hExceptional (z : ℂ) (hz : E z) :
      χ^2=1 ∧ analyticOrderNatAt χ.LFunction z=1 ∧ 3/4≤z.re ∧ z≠1-z := by
    have hLower : 3/4≤z.re := by linarith [hz.2.2.2.2]
    refine ⟨?_,hSimple z (hT' z (hEToT z hz)),hLower,?_⟩
    · by_contra hNot
      have h := hRegular z ⟨hz.2.2.1,hz.1⟩ (.inl hNot)
      rw [hz.2.1,abs_zero,zero_add] at h
      have hLogTwo : log (2:ℝ)≤log q :=
        (log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤3)).trans hqLog
      have hD : 0<log (q:ℝ)+log 2 := by linarith [log_nonneg (by norm_num : (1:ℝ)≤2)]
      have hRatio : c/log (q:ℝ) < a/(log (q:ℝ)+log 2) := calc
        _ ≤ (a/4)/log (q:ℝ) := div_le_div_of_nonneg_right hca hqPos.le
        _ = a/(4*log (q:ℝ)) := by ring
        _ < _ := div_lt_div_of_pos_left ha hD (by linarith)
      linarith [hz.2.2.2.2]
    · intro h
      have hRe := congrArg Complex.re h
      simp only [Complex.sub_re,Complex.one_re] at hRe
      linarith
  have hEither : ∃ e : Option ℂ, match e with | none => ¬∃ z, E z | some b => E b := by
    by_cases h : ∃ z, E z
    · obtain ⟨b,hb⟩ := h
      exact ⟨some b,hb⟩
    · exact ⟨none,h⟩
  obtain ⟨e,hEither⟩ := hEither
  obtain ⟨ht,htx⟩ := heightWindow hx
  change 2 ≤ t at ht
  change t≤(x:ℝ) at htx
  have hPrimData : 3≤q ∧ χ≠1 ∧ χ.IsPrimitive := ⟨q3,hχ,hPrim⟩
  obtain ⟨u,htu,hu1,hAtHeight⟩ := hFormula hPrimData (show 2<x by omega) ht htx c e (by
    cases e with
    | none => exact hEither
    | some b =>
      obtain ⟨hsq,hs,_,hDistinct⟩ := hExceptional b hEither
      exact ⟨hEither,hsq,hs,hDistinct⟩)
  obtain ⟨S,hMem,hTrunc,hBand⟩ := hS hPrimData e t
  obtain ⟨U,hMemU,_,_⟩ := hS hPrimData e u
  let L : ℝ := (x:ℝ)/t*(log ((q*x:ℕ):ℝ))^2
  let exceptionalTerm (o : Option ℂ) : ℂ := match o with | none => 0 | some b => -K b-K (1-b)
  let W := exceptionalTerm e
  let ψ : ℂ := ∑ n∈Icc 1 x, (ArithmeticFunction.vonMangoldt n:ℂ)*χ n
  let f (p : Z) := p.1.1
  let zeroSum (R : Finset Z) : ℂ := ∑ p∈R,K (f p)
  let recip (R : Finset Z) : ℝ := ∑ p∈R,‖(1:ℂ)/f p‖
  have hTrunc' : ‖zeroSum U-zeroSum S‖≤A*L := hTrunc U (show 2<x by omega) ht htx htu hu1 hMemU
  have hSelected : ‖ψ+zeroSum U-W‖≤D*L := by
    cases e <;> exact hAtHeight U hMemU
  have hRecip : recip S≤B*(log q+log ((⌈t⌉₊:ℝ)+2))^2 := by
    refine hBand hReg (fun z w hz hw => hUni z w ⟨hz.1.1,hz.1.2,hz.2⟩
      ⟨hw.1.1,hw.1.2,hw.2⟩) ?_ (by linarith)
    have hEquiv (z : ℂ) : E z ↔ ((0<z.re ∧ χ.LFunction z=0) ∧ z.im=0) ∧ z.re<1 ∧ 1-c/log q<z.re := by
      dsimp [E]
      tauto
    cases e with
    | none => exact fun ⟨z,hz⟩ => hEither ⟨z,(hEquiv z).mpr hz⟩
    | some z => exact (hEquiv z).mp hEither
  have hL : 0≤L := by dsimp [L]; positivity
  have hAtT : ‖ψ+zeroSum S-W‖≤C*L := by
    calc
      _ = ‖(ψ+zeroSum U-W)-(zeroSum U-zeroSum S)‖ := congrArg norm (by ring)
      _ ≤ ‖ψ+zeroSum U-W‖+‖zeroSum U-zeroSum S‖ := norm_sub_le _ _
      _ ≤ D*L+A*L := add_le_add hSelected hTrunc'
      _ = (D+A)*L := by ring
      _ ≤ C*L := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hL
  have hRootGap (p : Z) (hp : p∈S) : c/(log q+log (t+2))≤1-(f p).re := by
    let z := f p
    have hpInfo := (hMem p).mp hp
    have hz : 0<z.re ∧ χ.LFunction z=0 := ⟨hpInfo.1.1,indexedLZero hχ hpInfo.1.1 p.1.2⟩
    have hDen : log q+log (abs z.im+2)≤log q+log (t+2) :=
      add_le_add le_rfl (log_le_log (by linarith [abs_nonneg z.im]) (by linarith [hpInfo.1.2.2]))
    by_cases hr : χ^2≠1 ∨ z.im≠0
    · exact (div_le_div_of_nonneg_left hc.le (hDenom _ (abs_nonneg _)) hDen).trans (hReg z hz hr)
    · have hIm : z.im=0 := by push Not at hr; exact hr.2
      have hOutside : z.re≤1-c/log q := by
        by_contra! hClose
        have hE : E z := ⟨hz.2,hIm,hz.1,hpInfo.1.2.1,hClose⟩
        cases e with
        | none => exact hEither ⟨z,hE⟩
        | some b => exact hpInfo.2.1 (hUni z b (hEToT z hE) (hEToT b hEither))
      have hDen' : log (q:ℝ)≤log (q:ℝ)+log (t+2) := by
        linarith [log_nonneg (show (1:ℝ) ≤ t+2 by linarith)]
      exact (div_le_div_of_nonneg_left hc.le hqPos hDen').trans (by linarith)
  refine ⟨S.val.map f,e,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hz
    exact hRootGap p hp
  · change (Multiset.map (fun z => ‖(1:ℂ)/z‖) (Multiset.map f S.val)).sum≤_
    rw [Multiset.map_map]
    exact hRecip.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg _))
  · cases e with
    | none => trivial
    | some b => exact ⟨(hExceptional b hEither).1,hEither.1,hEither.2.1,
        (hExceptional b hEither).2.2.1,hEither.2.2.2.1⟩
  · rw [Multiset.map_map]
    cases e <;> exact hAtT

end

end OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H3_R1
