import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1
import Mathlib

/-! Combine the nonquadratic and quadratic zero-free regions with the auxiliary bounds. -/
-- Credit: @ZJU-LAPUTA
open Finset Filter Real
open scoped BigOperators Classical Interval Topology

namespace OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H4_R1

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
  ) ∧ (
    ∃ C > (0:ℝ), ∀ {q : ℕ} [NeZero q] {s : ℂ}, 1<s.re → s.re≤2 →
      -(logDeriv (1 : DirichletCharacter ℂ q).LFunction s).re ≤
        (1/(s-1)).re+log q+C*log (|s.im|+2)
  )

def H2 : Prop :=
  (
    (
      let zeros (f : ℂ → ℂ) := {p : (Σ z : ℂ,
        Fin (Int.toNat (MeromorphicOn.divisor f Set.univ z))) // p.1≠0}
      let factor (m : ℕ) (z : ℂ) := (1-z)*Complex.exp (-Complex.logTaylor (m+1) (-z))
      ∀ (f : ℂ → ℂ) (r : ℝ), 0≤r → (∃ z, f z≠0) → Differentiable ℂ f →
        (∀ e : ℝ, 0<e → ∃ C > (0:ℝ), ∀ z, ‖f z‖≤exp (C*(1+‖z‖)^(r+e))) →
        ∃ p : Polynomial ℂ, p.degree≤⌊r⌋₊ ∧ ∀ z,
          f z=Complex.exp (p.eval z)*z^(analyticOrderNatAt f 0)*
            ∏' w : zeros f, factor ⌊r⌋₊ (z/w.1.1)
    ) ∧ (
      ∃ C > (0:ℝ), ∀ {q : ℕ} [NeZero q] {s : ℂ}, 1<s.re → s.re≤2 →
        -(logDeriv (1 : DirichletCharacter ℂ q).LFunction s).re ≤
          (1/(s-1)).re+log q+C*log (|s.im|+2)
    )
  ) → (
    ∃ c > (0:ℝ), ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 → χ^2≠1 →
      ∀ {s : ℂ}, 0<s.re → χ.LFunction s=0 → c/(log q+log (|s.im|+2))≤1-s.re
  )

def H3 : Prop :=
  (
    (
      let zeros (f : ℂ → ℂ) := {p : (Σ z : ℂ,
        Fin (Int.toNat (MeromorphicOn.divisor f Set.univ z))) // p.1≠0}
      let factor (m : ℕ) (z : ℂ) := (1-z)*Complex.exp (-Complex.logTaylor (m+1) (-z))
      ∀ (f : ℂ → ℂ) (r : ℝ), 0≤r → (∃ z, f z≠0) → Differentiable ℂ f →
        (∀ e : ℝ, 0<e → ∃ C > (0:ℝ), ∀ z, ‖f z‖≤exp (C*(1+‖z‖)^(r+e))) →
        ∃ p : Polynomial ℂ, p.degree≤⌊r⌋₊ ∧ ∀ z,
          f z=Complex.exp (p.eval z)*z^(analyticOrderNatAt f 0)*
            ∏' w : zeros f, factor ⌊r⌋₊ (z/w.1.1)
    ) ∧ (
      ∃ C > (0:ℝ), ∀ {q : ℕ} [NeZero q] {s : ℂ}, 1<s.re → s.re≤2 →
        -(logDeriv (1 : DirichletCharacter ℂ q).LFunction s).re ≤
          (1/(s-1)).re+log q+C*log (|s.im|+2)
    )
  ) → (
    ∃ c > (0:ℝ), ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 → χ^2=1 →
      let zero (s : ℂ) := 0<s.re ∧ χ.LFunction s=0
      let exceptional (s : ℂ) := zero s ∧ s.im=0 ∧ 1-s.re≤c/log q
      (∀ s : ℂ, zero s → s.im≠0 → c/(log q+log (|s.im|+2))≤1-s.re) ∧
      (∀ s t, exceptional s → exceptional t → s=t) ∧
      (∀ s, exceptional s → analyticOrderNatAt χ.LFunction s=1)
  )

def H4 : Prop :=
  (
    let L : ℕ → ℝ → ℝ := Nat.rec (fun _ => 0) (fun n f s =>
      if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ x in
        min (max s (2+(((n+1)%2:ℕ):ℝ))) (2+((n+1:ℕ):ℝ))..(2+((n+1:ℕ):ℝ)), f (x-1))
    ∀ (m : ℕ) (s : ℝ), 2≤ s →
      (∑ n∈Icc 1 (2*m+1), if n%2=1 then L n s else 0)≤ exp eulerMascheroniConstant-1
  ) ∧ (
    let V {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℕ) (s t : ℝ) :=
      (1/(2*Real.pi*Complex.I):ℂ) • (Complex.I • ∫ y in -t..t,
        let z : ℂ := (s:ℂ)+y*Complex.I
        logDeriv χ.LFunction z * (-((x:ℂ)^z/z)))
    let Λ {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) := χ n*(ArithmeticFunction.vonMangoldt n:ℂ)
    ∃ C > (0:ℝ), ∀ {q : ℕ} [NeZero q], 3≤q → ∀ χ : DirichletCharacter ℂ q,
      ∀ {x : ℕ}, 2<x → ∀ {t u : ℝ}, 2≤t → t≤x → t≤u →
      let s := 1+1/log (x:ℝ)
      ‖V χ x s u-V χ 1 s u-((∑ n ∈ Ico 1 x, Λ χ n)+(1/2:ℂ)*Λ χ x)‖ ≤
        C*((x:ℝ)/t*(log ((q*x:ℕ):ℝ))^2)
  )

section

private theorem nonprincipalModulus {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ≠1) : 3≤q := by
  by_contra hq
  have hq' : q≤2 := by omega
  interval_cases q
  · exact (NeZero.ne 0) rfl
  · exact hχ (Subsingleton.elim _ _)
  · apply hχ
    ext x
    have hx : x=1 := Subsingleton.elim _ _
    subst x
    simp

private theorem combineZeroFree (inputs : H1) (regular : H2) (quadratic : H3) :
    ∃ c > (0:ℝ), ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      let zero (s : ℂ) := 0<s.re ∧ χ.LFunction s=0
      let exceptional (s : ℂ) := zero s ∧ s.im=0 ∧ 1-s.re≤c/log q
      (∀ s : ℂ, zero s → (χ^2≠1 ∨ s.im≠0) → c/(log q+log (|s.im|+2))≤1-s.re) ∧
      (∀ s t, exceptional s → exceptional t → s=t) ∧
      (∀ s, exceptional s → analyticOrderNatAt χ.LFunction s=1) := by
  dsimp only
  obtain ⟨a,ha,hA⟩ := regular inputs
  obtain ⟨b,hb,hB⟩ := quadratic inputs
  let c := min (a/4) b
  have hc : 0<c := lt_min (by positivity) hb
  have hca : c≤a/4 := min_le_left _ _
  have hcb : c≤b := min_le_right _ _
  refine ⟨c,hc,?_⟩
  intro q inst χ hχ
  have hq3 := nonprincipalModulus χ hχ
  have hlog2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hlog : log (2:ℝ)<log q := log_lt_log (by norm_num) (by exact_mod_cast (by omega : 2<q))
  have hlogpos := hlog2.trans hlog
  have hclose (s : ℂ) (hz : (0<s.re ∧ χ.LFunction s=0) ∧ s.im=0 ∧ 1-s.re≤c/log q) : χ^2=1 := by
    by_contra hsq
    have hgap := hA χ hχ hsq hz.1.1 hz.1.2
    rw [hz.2.1, abs_zero, zero_add] at hgap
    have hlt : c/log q < a/(log q+log 2) := calc
      _ ≤ (a/4)/log q := div_le_div_of_nonneg_right hca hlogpos.le
      _ = a/(4*log q) := by ring
      _ < _ := div_lt_div_of_pos_left ha (by linarith) (by linarith)
    exact (not_lt_of_ge (hgap.trans hz.2.2)) hlt
  have hscale (s : ℂ) : 0 < log q+log (|s.im|+2) := by
    have h := log_nonneg (show (1:ℝ)≤|s.im|+2 by linarith [abs_nonneg s.im])
    linarith
  have htransfer (s : ℂ) : c/(log q+log (|s.im|+2)) ≤ a/(log q+log (|s.im|+2)) :=
    div_le_div_of_nonneg_right (by linarith) (hscale s).le
  have hcbLog : c/log q≤b/log q := div_le_div_of_nonneg_right hcb hlogpos.le
  refine ⟨?_, ?_, ?_⟩
  · intro s hs hr
    by_cases hsq : χ^2=1
    · have hnonreal : s.im≠0 := hr.resolve_left (not_not_intro hsq)
      exact (div_le_div_of_nonneg_right hcb (hscale s).le).trans ((hB χ hχ hsq).1 s hs hnonreal)
    · exact (htransfer s).trans (hA χ hχ hsq hs.1 hs.2)
  · intro s t hs ht
    exact (hB χ hχ (hclose s hs)).2.1 s t
      ⟨hs.1,hs.2.1,hs.2.2.trans hcbLog⟩ ⟨ht.1,ht.2.1,ht.2.2.trans hcbLog⟩
  · intro s hs
    exact (hB χ hχ (hclose s hs)).2.2 s ⟨hs.1,hs.2.1,hs.2.2.trans hcbLog⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1.H4 := by
  intro inputs hRegular hQuadratic hAuxiliary
  obtain ⟨oddMass,perron⟩ := hAuxiliary
  exact ⟨oddMass,combineZeroFree inputs hRegular hQuadratic,perron,inputs.1⟩

end

end OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H4_R1
