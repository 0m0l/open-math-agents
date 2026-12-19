import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1
import Mathlib

/-! Derive the box estimate from the conditional discrepancy, the upper sieve,
the uniform prime-residue bound, and auxiliary estimates for prime boxes. -/
-- Credit: @ZJU-LAPUTA
open Filter Finset Real
open scoped BigOperators Classical Interval Topology

namespace OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1

def H1 : Prop :=
  let residue : Prop :=
    ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ x^(1/3:ℝ) → ∀ a : (ZMod q)ˣ,
        |({p : ℕ | p.Prime ∧ (p : ZMod q) = (a : ZMod q) ∧ p ≤ x}.ncard : ℝ) -
          (Nat.primeCounting ⌊x⌋₊ : ℝ)/q.totient| ≤ C*x/(log x)^A
  (
    residue → (
      let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
      let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
      let prod (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
      let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
      let err (Y a b c : ℝ) (d : ℕ) : ℂ :=
        (((box Y a b c).filter (fun t => prod t % d = 2 % d)).card : ℂ) -
        (((box Y a b c).filter (fun t => (prod t).Coprime d)).card : ℂ)/(d.totient : ℂ)
      let one (Q : ℝ) (w : ArithmeticFunction ℂ) :=
        (∀ n : ℕ, Q<n → w n=0) ∧ (∀ n : ℕ, ‖w n‖≤1)
      ∃ C : ℝ, 0≤C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a u v : ℝ,
        9/100≤a → a≤21/100 → 39/100≤u → u≤v → u+a+v=1 →
        ∀ f g : ArithmeticFunction ℂ, one (Y^(u-1/1000)) f → one (Y^(542/1000-u)) g →
          ‖∑ d ∈ mods (Y^(541/1000:ℝ)), (f*g) d * err Y u a v d‖ ≤ C*Y/(log Y)^30
    )
  ) ∧ (
    ∀ e > (0:ℝ), ∃ c > 0,
      ∀ q [NeZero q] (χ : DirichletCharacter ℂ q), χ^2=1 → χ≠1 →
        ∀ t : ℝ, 1-c*(q:ℝ)^(-e)<t → χ.LFunction t≠0
  ) ∧ (
    let ps (z : ℝ) := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<z)
    let V (z : ℝ) := ∏ p ∈ ps z, (1-1/((p:ℝ)-1))
    ∃ τ : ℝ, 0<τ ∧ ∀ᶠ Y : ℝ in atTop,
      V (sqrt (Y^(541/1000:ℝ)))*(exp eulerMascheroniConstant+τ) ≤
        (4*(6603/10000:ℝ)/(541/1000)+1/10000)/log Y
  ) ∧ (
    let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
    let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
    ∀ η ε : ℝ, 0<η → 0<ε → ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ,
      η≤a → η≤b → η≤c → a+b+c=1 →
      ((box Y a b c).card : ℝ) ≤ (1+ε)*Y/((a*log Y)*(b*log Y)*(c*log Y))
  )

def H2 : Prop :=
  (
    let L : ℕ → ℝ → ℝ := Nat.rec (fun _ => 0) (fun n f s =>
      if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ x in
        min (max s (2+(((n+1)%2:ℕ):ℝ))) (2+((n+1:ℕ):ℝ))..(2+((n+1:ℕ):ℝ)), f (x-1))
    ∀ (m : ℕ) (s : ℝ), 2≤ s →
      (∑ n∈Icc 1 (2*m+1), if n%2=1 then L n s else 0)≤ exp eulerMascheroniConstant-1
  ) →
  (
    let ps (z : ℝ) := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<z)
    let V (z : ℝ) := ∏ p ∈ ps z, (1-1/((p:ℝ)-1))
    ∃ τ : ℝ, 0<τ ∧ ∀ᶠ Y : ℝ in atTop,
      V (sqrt (Y^(541/1000:ℝ)))*(exp eulerMascheroniConstant+τ) ≤
        (4*(6603/10000:ℝ)/(541/1000)+1/10000)/log Y
  ) →
  (
    let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
    let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
    let angles (a b c : ℝ) := 9/100≤a ∧ a≤21/100 ∧ 39/100≤b ∧ 39/100≤c ∧ a+b+c=1
    let prod (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
    let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
    let err (Y a b c : ℝ) (d : ℕ) : ℂ :=
      (((box Y a b c).filter (fun t => prod t % d = 2 % d)).card : ℂ) -
      (((box Y a b c).filter (fun t => (prod t).Coprime d)).card : ℂ)/(d.totient : ℂ)
    let one (Q : ℝ) (w : ArithmeticFunction ℂ) :=
      (∀ n : ℕ, Q<n → w n=0) ∧ (∀ n : ℕ, ‖w n‖≤1)
    let factorable (Q : ℝ) (w : ArithmeticFunction ℂ) :=
      one Q w ∧ ∀ A B : ℝ, 1≤A → 1≤B → Q=A*B →
        ∃ f g : ArithmeticFunction ℂ, one A f ∧ one B g ∧ w=f*g
    let K := 4*(6603/10000:ℝ)/(541/1000)
    (∃ C : ℝ, 0≤C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, angles a b c →
      let Q := Y^(541/1000:ℝ)
      ∀ w : ArithmeticFunction ℂ, factorable Q w →
        ‖∑ d ∈ mods Q, w d * err Y a b c d‖ ≤ C*Y/(log Y)^30) →
    ∃ R : ℝ, 0≤R ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, angles a b c →
      (((box Y a b c).filter (fun t => (prod t-2).Prime)).card : ℝ) ≤
        ((box Y a b c).card:ℝ)*((K+1/10000)/log Y)+R*Y/(log Y)^6
  )

def H3 : Prop :=
  (
    ∃ c > (0:ℝ), ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      let zero (s : ℂ) := 0<s.re ∧ χ.LFunction s=0
      let exceptional (s : ℂ) := zero s ∧ s.im=0 ∧ 1-s.re≤c/log q
      (∀ s : ℂ, zero s → (χ^2≠1 ∨ s.im≠0) → c/(log q+log (|s.im|+2))≤1-s.re) ∧
      (∀ s t, exceptional s → exceptional t → s=t) ∧
      (∀ s, exceptional s → analyticOrderNatAt χ.LFunction s=1)
  ) →
  (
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
  ) →
  (
    let zeros (f : ℂ → ℂ) := {p : (Σ z : ℂ,
      Fin (Int.toNat (MeromorphicOn.divisor f Set.univ z))) // p.1≠0}
    let factor (m : ℕ) (z : ℂ) := (1-z)*Complex.exp (-Complex.logTaylor (m+1) (-z))
    ∀ (f : ℂ → ℂ) (r : ℝ), 0≤r → (∃ z, f z≠0) → Differentiable ℂ f →
      (∀ e : ℝ, 0<e → ∃ C > (0:ℝ), ∀ z, ‖f z‖≤exp (C*(1+‖z‖)^(r+e))) →
      ∃ p : Polynomial ℂ, p.degree≤⌊r⌋₊ ∧ ∀ z,
        f z=Complex.exp (p.eval z)*z^(analyticOrderNatAt f 0)*
          ∏' w : zeros f, factor ⌊r⌋₊ (z/w.1.1)
  ) →
  (
    ∀ e > (0:ℝ), ∃ c > 0,
      ∀ q [NeZero q] (χ : DirichletCharacter ℂ q), χ^2=1 → χ≠1 →
        ∀ t : ℝ, 1-c*(q:ℝ)^(-e)<t → χ.LFunction t≠0
  ) →
  (
    ∀ A : ℝ, 1 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      ∀ q : ℕ, 0 < q → (q:ℝ) ≤ x^(1/3:ℝ) → ∀ a : (ZMod q)ˣ,
        |({p : ℕ | p.Prime ∧ (p : ZMod q) = (a : ZMod q) ∧ p ≤ x}.ncard : ℝ) -
          (Nat.primeCounting ⌊x⌋₊ : ℝ)/q.totient| ≤ C*x/(log x)^A
  )

def H4 : Prop :=
  (
    let L : ℕ → ℝ → ℝ := Nat.rec (fun _ => 0) (fun n f s =>
      if n=0 then s⁻¹*(3-min s 3) else s⁻¹*∫ x in
        min (max s (2+(((n+1)%2:ℕ):ℝ))) (2+((n+1:ℕ):ℝ))..(2+((n+1:ℕ):ℝ)), f (x-1))
    ∀ (m : ℕ) (s : ℝ), 2≤ s →
      (∑ n∈Icc 1 (2*m+1), if n%2=1 then L n s else 0)≤ exp eulerMascheroniConstant-1
  ) ∧ (
    ∃ c > (0:ℝ), ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ≠1 →
      let zero (s : ℂ) := 0<s.re ∧ χ.LFunction s=0
      let exceptional (s : ℂ) := zero s ∧ s.im=0 ∧ 1-s.re≤c/log q
      (∀ s : ℂ, zero s → (χ^2≠1 ∨ s.im≠0) → c/(log q+log (|s.im|+2))≤1-s.re) ∧
      (∀ s t, exceptional s → exceptional t → s=t) ∧
      (∀ s, exceptional s → analyticOrderNatAt χ.LFunction s=1)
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
  ) ∧ (
    let zeros (f : ℂ → ℂ) := {p : (Σ z : ℂ,
      Fin (Int.toNat (MeromorphicOn.divisor f Set.univ z))) // p.1≠0}
    let factor (m : ℕ) (z : ℂ) := (1-z)*Complex.exp (-Complex.logTaylor (m+1) (-z))
    ∀ (f : ℂ → ℂ) (r : ℝ), 0≤r → (∃ z, f z≠0) → Differentiable ℂ f →
      (∀ e : ℝ, 0<e → ∃ C > (0:ℝ), ∀ z, ‖f z‖≤exp (C*(1+‖z‖)^(r+e))) →
      ∃ p : Polynomial ℂ, p.degree≤⌊r⌋₊ ∧ ∀ z,
        f z=Complex.exp (p.eval z)*z^(analyticOrderNatAt f 0)*
          ∏' w : zeros f, factor ⌊r⌋₊ (z/w.1.1)
  )

section

private theorem boxCoordinates :
    let boundary (n : ℕ) := (2:ℕ)^(2^n)
    let scale (u : ℝ × ℝ × ℝ) := u.1*u.2.1*u.2.2
    let win (E X : ℕ) (u : ℝ × ℝ × ℝ) :=
      1≤u.1 ∧ 1≤u.2.1 ∧ 1≤u.2.2 ∧ (E:ℝ)<8*scale u ∧ scale u≤(X:ℝ)+2 ∧
      scale u/2<(2*u.1)^10 ∧ (scale u/2)^2<(2*u.2.1)^5 ∧ u.2.1≤2*u.2.2
    let angles (a b c : ℝ) := 9/100≤a ∧ a≤21/100 ∧ 39/100≤b ∧ 39/100≤c ∧ a+b+c=1
    ∀ T : ℝ, ∀ᶠ n : ℕ in atTop, ∀ u, win (boundary n) (boundary (n+1)) u →
      let Y := scale u
      let a := log u.1 / log Y
      let b := log u.2.1 / log Y
      let c := log u.2.2 / log Y
      T≤Y ∧ 1<Y ∧ angles a b c ∧ Y^a=u.1 ∧ Y^b=u.2.1 ∧ Y^c=u.2.2 := by
  dsimp only
  intro T
  obtain ⟨N,hN⟩ := exists_nat_ge (max T (exp (400*log 2)))
  have grow (n : ℕ) : n ≤ 2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      have hp : 0 < 2^n := by positivity
      omega
  filter_upwards [eventually_ge_atTop (8*N)] with n hn
  intro u hw
  let Y := u.1*u.2.1*u.2.2
  obtain ⟨hu1,hu2,hu3,hwindow,_,ha,hb,hbc⟩ := hw
  change (_:ℝ) < 8*Y at hwindow
  change Y/2 < (2*u.1)^10 at ha
  change (Y/2)^2 < (2*u.2.1)^5 at hb
  have hu : 0 < u.1 := by linarith
  have hv : 0 < u.2.1 := by linarith
  have hw : 0 < u.2.2 := by linarith
  have hprev : 8*(N:ℝ) ≤ (((2:ℕ)^(2^n):ℕ):ℝ) := by
    exact_mod_cast hn.trans ((grow n).trans (grow (2^n)))
  have hNY : (N:ℝ) ≤ Y := by linarith
  have hYbig := ((le_max_right T (exp (400*log 2))).trans hN).trans hNY
  have hYpos : 0 < Y := (exp_pos _).trans_le hYbig
  have hTbig : 400*log 2 ≤ log Y := by
    simpa only [log_exp] using (log_le_log (exp_pos (400*log 2)) hYbig)
  have hlog : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hTpos : 0 < log Y := by linarith
  have hY1 : 1 < Y := by
    by_contra! h
    linarith [log_nonpos hYpos.le h]
  have hA := log_lt_log (by positivity : 0 < Y/2) ha
  have hB := log_lt_log (by positivity : 0 < (Y/2)^2) hb
  have hC := log_le_log hv hbc
  rw [log_div hYpos.ne' (by norm_num), log_pow, log_mul (by norm_num) hu.ne'] at hA
  rw [log_pow, log_pow, log_div hYpos.ne' (by norm_num), log_mul (by norm_num) hv.ne'] at hB
  rw [log_mul (by norm_num) hw.ne'] at hC
  norm_num at hA hB
  have hs : log Y = log u.1 + log u.2.1 + log u.2.2 := by
    dsimp only [Y]
    rw [log_mul (mul_pos hu hv).ne' hw.ne', log_mul hu.ne' hv.ne']
  have hsum : log u.1/log Y + log u.2.1/log Y + log u.2.2/log Y = 1 := by
    rw [←add_div, ←add_div, ←hs, div_self hTpos.ne']
  have rep (v : ℝ) (hv : 0 < v) : Y^(log v/log Y) = v := by
    rw [rpow_def_of_pos hYpos, show log Y*(log v/log Y)=log v by field_simp [hTpos.ne'], exp_log hv]
  change T ≤ Y ∧ 1 < Y ∧ _
  exact ⟨((le_max_left T _).trans hN).trans hNY, hY1,
    ⟨(le_div_iff₀ hTpos).2 (by linarith), (div_le_iff₀ hTpos).2 (by linarith),
      (le_div_iff₀ hTpos).2 (by linarith), (le_div_iff₀ hTpos).2 (by linarith), hsum⟩,
    rep _ hu, rep _ hv, rep _ hw⟩


private theorem filtered_count (A B C : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((A.product (B.product C)).filter (fun t => P (t.1*t.2.1*t.2.2))).card =
    ∑ x ∈ A, ∑ y ∈ B, ∑ z ∈ C, if P (x*y*z) then 1 else 0 := by
  rw [card_eq_sum_ones, sum_filter]
  refine (sum_product' A (B.product C)
    (fun x yz => if P (x*yz.1*yz.2) then (1:ℕ) else 0)).trans ?_
  exact sum_congr rfl fun x _ =>
    sum_product' B C (fun y z => if P (x*y*z) then (1:ℕ) else 0)

private theorem count_first (A B C : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((A.product (B.product C)).filter (fun t => P (t.1*t.2.1*t.2.2))).card =
    ((B.product (A.product C)).filter (fun t => P (t.1*t.2.1*t.2.2))).card := by
  rw [filtered_count, filtered_count, sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [Nat.mul_comm x y]

private theorem count_last (A B C : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((A.product (B.product C)).filter (fun t => P (t.1*t.2.1*t.2.2))).card =
    ((A.product (C.product B)).filter (fun t => P (t.1*t.2.1*t.2.2))).card := by
  rw [filtered_count, filtered_count]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro y _
  rw [Nat.mul_right_comm x y z]

private theorem boxPermutation :
    let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
    let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
    let prod (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
    let err (Y a b c : ℝ) (d : ℕ) : ℂ :=
      (((box Y a b c).filter (fun t => prod t % d = 2 % d)).card : ℂ) -
      (((box Y a b c).filter (fun t => (prod t).Coprime d)).card : ℂ)/(d.totient : ℂ)
    ∀ Y a b c : ℝ, ∀ d : ℕ, err Y a b c d = err Y (min b c) a (max b c) d := by
  dsimp only
  intro Y a b c d
  let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
  let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
  let prod (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
  let err (Y a b c : ℝ) (d : ℕ) : ℂ :=
    (((box Y a b c).filter (fun t => prod t % d = 2 % d)).card : ℂ) -
    (((box Y a b c).filter (fun t => (prod t).Coprime d)).card : ℂ)/(d.totient : ℂ)
  change err Y a b c d = err Y (min b c) a (max b c) d
  have first (i j k : ℝ) : err Y i j k d = err Y j i k d := by
    unfold err box prod
    rw [count_first (primes (Y^i)) (primes (Y^j)) (primes (Y^k)) (fun n => n % d = 2 % d),
      count_first (primes (Y^i)) (primes (Y^j)) (primes (Y^k)) (fun n => n.Coprime d)]
  have last (i j k : ℝ) : err Y i j k d = err Y i k j d := by
    unfold err box prod
    rw [count_last (primes (Y^i)) (primes (Y^j)) (primes (Y^k)) (fun n => n % d = 2 % d),
      count_last (primes (Y^i)) (primes (Y^j)) (primes (Y^k)) (fun n => n.Coprime d)]
  rcases le_total b c with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact first a b c
  · rw [min_eq_right h,max_eq_left h]
    exact (last a b c).trans (first a c b)


private theorem siftedContainsPrimes :
    let primes (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
    let B (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
    let f (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
    let ps (z : ℝ) := (range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<z)
    let P (z : ℝ) := ∏ p ∈ ps z, p
    ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, a+b+c=1 →
      let Q := Y^(541/1000:ℝ)
      (((B Y a b c).filter (fun t => (f t-2).Prime)).card:ℝ) ≤ (((B Y a b c).filter (fun t => (f t-2).Coprime (P (sqrt Q)))).card:ℝ) := by
  classical
  dsimp only
  filter_upwards [eventually_ge_atTop (4:ℝ)] with Y hY
  intro a b c hsum
  let primes (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
  let B := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
  let f (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
  let Q := Y^(541/1000:ℝ)
  let S := (range (⌊sqrt Q⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q)
  let P := ∏ p ∈ S, p
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hroot : sqrt Q ≤ Y-2 := by
    apply (sqrt_le_sqrt (rpow_le_rpow_of_exponent_le hY1 (show (541/1000:ℝ) ≤ 1 by norm_num))).trans
    rw [rpow_one]
    apply sqrt_le_iff.mpr
    refine ⟨by linarith, ?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr hY) (sub_nonneg.mpr hY1)]
  have hs (q : ℕ) (hq : q ∈ S) : q.Prime ∧ 2 < q ∧ (q:ℝ) < sqrt Q := (mem_filter.mp hq).2
  have hP : 0 < P := prod_pos (fun q hq => (hs q hq).1.pos)
  change ((B.filter (fun t => (f t-2).Prime)).card:ℝ) ≤
    ((B.filter (fun t => (f t-2).Coprime P)).card:ℝ)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro t ht
  obtain ⟨hB, hp⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨hB, hp.coprime_iff_not_dvd.mpr ?_⟩
  intro hdiv
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, hdiv, hP.ne'⟩
  rw [show P.primeFactors = S from Nat.primeFactors_prod (fun q hq => (hs q hq).1)] at hmem
  have hsmall := (hs _ hmem).2.2
  obtain ⟨h1,h23⟩ := mem_product.mp hB
  obtain ⟨h2,h3⟩ := mem_product.mp h23
  have info (x : ℝ) {p : ℕ} (h : p ∈ primes x) : x ≤ (p:ℝ) ∧ 2 ≤ p :=
    ⟨(mem_filter.mp h).2.1.le, (mem_filter.mp h).2.2.two_le⟩
  have h1' := info _ h1
  have h2' := info _ h2
  have h3' := info _ h3
  have hge : 2 ≤ f t :=
    (by decide : 2 ≤ 2*2*2).trans (Nat.mul_le_mul (Nat.mul_le_mul h1'.2 h2'.2) h3'.2)
  have hprod : Y ≤ (f t:ℝ) := by
    conv_lhs => rw [←rpow_one Y, ←hsum, rpow_add hY0, rpow_add hY0]
    dsimp only [f]
    push_cast
    exact mul_le_mul (mul_le_mul h1'.1 h2'.1 (rpow_nonneg hY0.le _) (Nat.cast_nonneg _))
      h3'.1 (rpow_nonneg hY0.le _) (by positivity)
  rw [Nat.cast_sub hge, Nat.cast_ofNat] at hsmall
  linarith

private theorem rotateDiscrepancy
    (bound :
      let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
      let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
      let prod (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
      let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
      let err (Y a b c : ℝ) (d : ℕ) : ℂ :=
        (((box Y a b c).filter (fun t => prod t % d = 2 % d)).card : ℂ) -
        (((box Y a b c).filter (fun t => (prod t).Coprime d)).card : ℂ)/(d.totient : ℂ)
      let one (Q : ℝ) (w : ArithmeticFunction ℂ) :=
        (∀ n : ℕ, Q<n → w n=0) ∧ (∀ n : ℕ, ‖w n‖≤1)
      ∃ C : ℝ, 0≤C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a u v : ℝ,
        9/100≤a → a≤21/100 → 39/100≤u → u≤v → u+a+v=1 →
        ∀ f g : ArithmeticFunction ℂ, one (Y^(u-1/1000)) f → one (Y^(542/1000-u)) g →
          ‖∑ d ∈ mods (Y^(541/1000:ℝ)), (f*g) d * err Y u a v d‖ ≤ C*Y/(log Y)^30)
    (permute :
      let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
      let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
      let prod (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
      let err (Y a b c : ℝ) (d : ℕ) : ℂ :=
        (((box Y a b c).filter (fun t => prod t % d = 2 % d)).card : ℂ) -
        (((box Y a b c).filter (fun t => (prod t).Coprime d)).card : ℂ)/(d.totient : ℂ)
      ∀ Y a b c : ℝ, ∀ d : ℕ, err Y a b c d = err Y (min b c) a (max b c) d)
    :
      let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
      let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
      let angles (a b c : ℝ) := 9/100≤a ∧ a≤21/100 ∧ 39/100≤b ∧ 39/100≤c ∧ a+b+c=1
      let prod (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
      let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
      let err (Y a b c : ℝ) (d : ℕ) : ℂ :=
        (((box Y a b c).filter (fun t => prod t % d = 2 % d)).card : ℂ) -
        (((box Y a b c).filter (fun t => (prod t).Coprime d)).card : ℂ)/(d.totient : ℂ)
      let one (Q : ℝ) (w : ArithmeticFunction ℂ) :=
        (∀ n : ℕ, Q<n → w n=0) ∧ (∀ n : ℕ, ‖w n‖≤1)
      let factorable (Q : ℝ) (w : ArithmeticFunction ℂ) :=
        one Q w ∧ ∀ A B : ℝ, 1≤A → 1≤B → Q=A*B →
          ∃ f g : ArithmeticFunction ℂ, one A f ∧ one B g ∧ w=f*g
      ∃ C : ℝ, 0≤C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, angles a b c →
        let Q := Y^(541/1000:ℝ)
        ∀ w : ArithmeticFunction ℂ, factorable Q w →
          ‖∑ d ∈ mods Q, w d * err Y a b c d‖ ≤ C*Y/(log Y)^30 := by
  obtain ⟨C,hC,hbound⟩ := bound
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,eventually_ge_atTop (1:ℝ)] with Y hb hY
  intro a b c hang
  dsimp only
  intro w hw
  obtain ⟨ha,hA,hb₀,hc₀,hsum⟩ := hang
  let u := min b c
  let v := max b c
  have hu : 39/100≤u := le_min hb₀ hc₀
  have huv : u≤v := (min_le_left b c).trans (le_max_left b c)
  have hsum' : u+a+v=1 := by
    change min b c+a+max b c=1
    linarith only [min_add_max b c,hsum]
  have hu' : u≤455/1000 := by linarith
  have hpos : 0<Y := by linarith
  have hR : 1≤Y^(u-1/1000) := one_le_rpow hY (by linarith)
  have hS : 1≤Y^(542/1000-u) := one_le_rpow hY (by linarith)
  have hprod : Y^(541/1000:ℝ)=Y^(u-1/1000)*Y^(542/1000-u) := by
    rw [← rpow_add hpos]
    congr 1
    ring
  obtain ⟨f,g,hf,hg,hwfg⟩ := hw.2 _ _ hR hS hprod
  have bound' := hb a u v ha hA hu huv hsum' f g hf hg
  let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
  let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
  let prod (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
  let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
  let err (Y a b c : ℝ) (d : ℕ) : ℂ :=
    (((box Y a b c).filter (fun t => prod t % d = 2 % d)).card : ℂ) -
    (((box Y a b c).filter (fun t => (prod t).Coprime d)).card : ℂ)/(d.totient : ℂ)
  change ‖∑ d ∈ mods (Y^(541/1000:ℝ)), w d * err Y a b c d‖ ≤ _
  rw [hwfg]
  calc
    _ = ‖∑ d ∈ mods (Y^(541/1000:ℝ)), (f*g) d * err Y u a v d‖ := by
      congr 1
      exact sum_congr rfl fun d _ => congrArg (fun x : ℂ => (f*g) d * x) (permute Y a b c d)
    _ ≤ _ := bound'

private theorem assembleBoxBound
    (hDistribution :
      let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
      let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
      let angles (a b c : ℝ) := 9/100≤a ∧ a≤21/100 ∧ 39/100≤b ∧ 39/100≤c ∧ a+b+c=1
      let prod (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
      let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
      let err (Y a b c : ℝ) (d : ℕ) : ℂ :=
        (((box Y a b c).filter (fun t => prod t % d = 2 % d)).card : ℂ) -
        (((box Y a b c).filter (fun t => (prod t).Coprime d)).card : ℂ)/(d.totient : ℂ)
      let one (Q : ℝ) (w : ArithmeticFunction ℂ) :=
        (∀ n : ℕ, Q<n → w n=0) ∧ (∀ n : ℕ, ‖w n‖≤1)
      let factorable (Q : ℝ) (w : ArithmeticFunction ℂ) :=
        one Q w ∧ ∀ A B : ℝ, 1≤A → 1≤B → Q=A*B →
          ∃ f g : ArithmeticFunction ℂ, one A f ∧ one B g ∧ w=f*g
      ∃ C : ℝ, 0≤C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, angles a b c →
        let Q := Y^(541/1000:ℝ)
        ∀ w : ArithmeticFunction ℂ, factorable Q w →
          ‖∑ d ∈ mods Q, w d * err Y a b c d‖ ≤ C*Y/(log Y)^30)
    (hSieve :
      let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
      let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
      let angles (a b c : ℝ) := 9/100≤a ∧ a≤21/100 ∧ 39/100≤b ∧ 39/100≤c ∧ a+b+c=1
      let prod (t : ℕ × ℕ × ℕ) := t.1*t.2.1*t.2.2
      let mods (Q : ℝ) := (Icc 1 ⌊Q⌋₊).filter (fun d : ℕ => d.Coprime 2)
      let err (Y a b c : ℝ) (d : ℕ) : ℂ :=
        (((box Y a b c).filter (fun t => prod t % d = 2 % d)).card : ℂ) -
        (((box Y a b c).filter (fun t => (prod t).Coprime d)).card : ℂ)/(d.totient : ℂ)
      let one (Q : ℝ) (w : ArithmeticFunction ℂ) :=
        (∀ n : ℕ, Q<n → w n=0) ∧ (∀ n : ℕ, ‖w n‖≤1)
      let factorable (Q : ℝ) (w : ArithmeticFunction ℂ) :=
        one Q w ∧ ∀ A B : ℝ, 1≤A → 1≤B → Q=A*B →
          ∃ f g : ArithmeticFunction ℂ, one A f ∧ one B g ∧ w=f*g
      let K := 4*(6603/10000:ℝ)/(541/1000)
      (∃ C : ℝ, 0≤C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, angles a b c →
        let Q := Y^(541/1000:ℝ)
        ∀ w : ArithmeticFunction ℂ, factorable Q w →
          ‖∑ d ∈ mods Q, w d * err Y a b c d‖ ≤ C*Y/(log Y)^30) →
      ∃ R : ℝ, 0≤R ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, angles a b c →
        (((box Y a b c).filter (fun t => (prod t-2).Prime)).card : ℝ) ≤
          ((box Y a b c).card:ℝ)*((K+1/10000)/log Y)+R*Y/(log Y)^6)
    (hDensity :
      let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
      let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
      ∀ η ε : ℝ, 0<η → 0<ε → ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ,
        η≤a → η≤b → η≤c → a+b+c=1 →
        ((box Y a b c).card : ℝ) ≤ (1+ε)*Y/((a*log Y)*(b*log Y)*(c*log Y)))
    (hWindow :
      let boundary (n : ℕ) := (2:ℕ)^(2^n)
      let scale (u : ℝ × ℝ × ℝ) := u.1*u.2.1*u.2.2
      let win (E X : ℕ) (u : ℝ × ℝ × ℝ) :=
        1≤u.1 ∧ 1≤u.2.1 ∧ 1≤u.2.2 ∧ (E:ℝ)<8*scale u ∧ scale u≤(X:ℝ)+2 ∧
        scale u/2<(2*u.1)^10 ∧ (scale u/2)^2<(2*u.2.1)^5 ∧ u.2.1≤2*u.2.2
      let angles (a b c : ℝ) := 9/100≤a ∧ a≤21/100 ∧ 39/100≤b ∧ 39/100≤c ∧ a+b+c=1
      ∀ T : ℝ, ∀ᶠ n : ℕ in atTop, ∀ u, win (boundary n) (boundary (n+1)) u →
        let Y := scale u
        let a := log u.1 / log Y
        let b := log u.2.1 / log Y
        let c := log u.2.2 / log Y
        T≤Y ∧ 1<Y ∧ angles a b c ∧ Y^a=u.1 ∧ Y^b=u.2.1 ∧ Y^c=u.2.2)
    : OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1.H1 := by
  obtain ⟨R,hR,hMass⟩ := hSieve hDistribution
  have hP := hDensity (9/100) (1/10000) (by norm_num) (by norm_num)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hMass.and hP)
  refine ⟨R,hR,?_⟩
  filter_upwards [hWindow T] with n hn
  intro u hu
  let Y := u.1*u.2.1*u.2.2
  let a := log u.1/log Y
  let b := log u.2.1/log Y
  let c := log u.2.2/log Y
  let primes (v : ℝ) := (Icc 1 ⌊2*v⌋₊).filter (fun p : ℕ => v<(p:ℝ) ∧ p.Prime)
  let box (Y a b c : ℝ) := (primes (Y^a)).product ((primes (Y^b)).product (primes (Y^c)))
  let K := 4*(6603/10000:ℝ)/(541/1000)
  obtain ⟨hTY,hY,hang,h1,h2,h3⟩ := hn u hu
  change T≤Y at hTY
  change 1<Y at hY
  change 9/100≤a ∧ a≤21/100 ∧ 39/100≤b ∧ 39/100≤c ∧ a+b+c=1 at hang
  change Y^a=u.1 at h1
  change Y^b=u.2.1 at h2
  change Y^c=u.2.2 at h3
  obtain ⟨hm,hp⟩ := hT Y hTY
  have hshift := hm a b c hang
  have hdensity := hp a b c hang.1 (by linarith [hang.2.2.1]) (by linarith [hang.2.2.2.1]) hang.2.2.2.2
  change (((box Y a b c).filter (fun t => (t.1*t.2.1*t.2.2-2).Prime)).card : ℝ) ≤
    ((box Y a b c).card:ℝ)*((K+1/10000)/log Y)+R*Y/(log Y)^6 at hshift
  change ((box Y a b c).card:ℝ) ≤ (1+1/10000)*Y/((a*log Y)*(b*log Y)*(c*log Y)) at hdensity
  have hpos := Real.log_pos hY
  have hypos : 0<Y := zero_lt_one.trans hY
  have ha : 0<a := by linarith [hang.1]
  have hb : 0<b := by linarith [hang.2.2.1]
  have hc : 0<c := by linarith [hang.2.2.2.1]
  have hk : 0≤K+1/10000 := by norm_num [K]
  have hcoef : (1+1/10000)*(K+1/10000)≤K+1/1000 := by norm_num [K]
  have hmain : ((1+1/10000)*Y/((a*log Y)*(b*log Y)*(c*log Y)))*((K+1/10000)/log Y) =
      ((1+1/10000)*(K+1/10000))*Y/(log Y*(a*log Y)*(b*log Y)*(c*log Y)) := by
    field_simp [ha.ne',hb.ne',hc.ne',hpos.ne'] <;> ring
  have h := hshift.trans (add_le_add
    (mul_le_mul_of_nonneg_right hdensity (div_nonneg hk hpos.le)) (le_refl _))
  rw [hmain] at h
  have hd : 0≤log Y*(a*log Y)*(b*log Y)*(c*log Y) := by positivity
  have hh := h.trans (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef hypos.le) hd) (le_refl _))
  have he (v : ℝ) : (log v/log Y)*log Y = log v := by field_simp [hpos.ne']
  dsimp only [box] at hh
  rw [h1,h2,h3] at hh
  simpa only [a,b,c,he] using hh

theorem main : H1 → H2 → H3 → H4 → OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1.H1 := by
  intro rotation sieve densityEndpoint auxiliary
  obtain ⟨conditionalDiscrepancy,exclusion,euler,density⟩ := rotation
  obtain ⟨oddMass,hZeroFree,hPerron,hHadamard⟩ := auxiliary
  have hEndpoint := densityEndpoint hZeroFree hPerron hHadamard exclusion
  exact assembleBoxBound
    (rotateDiscrepancy (conditionalDiscrepancy hEndpoint) boxPermutation)
    (sieve oddMass euler) density boxCoordinates

end

end OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1
