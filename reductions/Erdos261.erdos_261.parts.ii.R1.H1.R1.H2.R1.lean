import OMAReductions.R_Erdos261_erdos_261_parts_ii_R1_H1_R1
import Mathlib

/-!
Put `v = n+1+q` and `G = 4*2^q`. The balance `64*G = 73*v+32`
certifies a canonical hit. Take `q` times, skip at `v`, take twice,
skip at `v+3`, then take twice and hit at `v+6`.

The solution `q = 6`, `v = 224` gives the start `n = 217`.
The update `q ↦ q+9`, `v ↦ 512*v+224` preserves the equation. Two
updates preserve odd starting parity. We also check the odd starts
below 21 directly in the canonical orbit.
-/

namespace OMA.R_Erdos261_erdos_261_parts_ii_R1_H1_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/230757
private theorem two_pow_mul_lower (g t : ℕ) (hg : 0 < g) :
    2 * g + 2 * t ≤ 2 ^ (t + 1) * g := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hnext : (2 : ℕ) ^ (t + 1 + 1) * g = 2 * (2 ^ (t + 1) * g) := by
      rw [pow_succ]
      ring
    change 2 * g + 2 * (t + 1) ≤ 2 ^ (t + 1 + 1) * g
    rw [hnext]
    omega

/-- The terminal gap bound forces every move in the specified run to be a take. -/
private theorem take_steps (step : ℕ × ℕ → ℕ × ℕ)
    (hstep : ∀ k r : ℕ, step (k, r) = (k + 1, if k + 1 < r then 2 * (r - k) else 2 * r))
    (steps k r g : ℕ) (hgap : r + g = 2 * k + 2) (hg : 0 < g)
    (hbound : 2 ^ steps * g < 2 * (k + steps)) :
    (step^[steps] (k, r)).1 = k + steps ∧
      (step^[steps] (k, r)).2 + 2 ^ steps * g = 2 * (k + steps) + 2 := by
  induction steps generalizing k r g with
  | zero => exact ⟨rfl, by simpa using hgap⟩
  | succ t ih =>
    change 2 ^ (t + 1) * g < 2 * (k + (t + 1)) at hbound
    have htake : k + 1 < r := by
      have hlarge := two_pow_mul_lower g t hg
      omega
    have hscale : 2 ^ t * (2 * g) = 2 ^ (t + 1) * g := by
      rw [pow_succ]
      ring
    have hnextGap : 2 * (r - k) + 2 * g = 2 * (k + 1) + 2 := by omega
    have hnextBound : 2 ^ t * (2 * g) < 2 * (k + 1 + t) := by
      rw [hscale]
      omega
    obtain ⟨hk, hr⟩ := ih (k + 1) (2 * (r - k)) (2 * g) hnextGap (by omega) hnextBound
    have hn : step (k, r) = (k + 1, 2 * (r - k)) := by rw [hstep, if_pos htake]
    rw [Function.iterate_succ_apply, hn]
    constructor
    · omega
    · rw [hscale] at hr
      change (step^[t] (k + 1, 2 * (r - k))).2 + 2 ^ (t + 1) * g =
        2 * (k + (t + 1)) + 2
      omega

private theorem skip_step (step : ℕ × ℕ → ℕ × ℕ)
    (hstep : ∀ k r : ℕ, step (k,r) = (k+1, if k+1 < r then 2*(r-k) else 2*r))
    {k r g : ℕ} (hgap : r+g = 2*k+2) (hg : k < g) :
    step (k,r) = (k+1,2*r) ∧ 2*r+2*(g-k) = 2*(k+1)+2 := by
  have hr : ¬ k+1 < r := by omega
  exact ⟨by rw [hstep, if_neg hr], by omega⟩

private theorem two_skip_hit (step : ℕ × ℕ → ℕ × ℕ)
    (hstep : ∀ k r : ℕ, step (k,r) = (k+1, if k+1 < r then 2*(r-k) else 2*r))
    {n q : ℕ} (hn : 0 < n) (hbal : 64*(2^q*4) = 73*(n+1+q)+32) :
    (step^[q+6] (n+1,2*n)).2 = n+1+(q+6) := by
  let v := n+1+q
  let G := 2^q*4
  change 64*G = 73*v+32 at hbal
  have hv : 0 < v := by dsimp only [v]; omega
  have hGv : v < G := by omega
  have hG : G < 2*v := by omega
  obtain ⟨hkv, hgv⟩ := take_steps step hstep q (n+1) (2*n) 4 (by omega) (by decide) hG
  let r := (step^[q] (n+1,2*n)).2
  have hstate : (step^[q] (n+1,2*n)) = (v,r) := Prod.ext hkv rfl
  have hskip₁ := skip_step step hstep (show r+G = 2*v+2 from hgv) hGv
  let g := 2*(G-v)
  let X := 2^2*g
  let w := v+3
  have hg : 0 < g := by dsimp only [g]; omega
  have hX : 8*X = 9*v+32 := by
    change 8*(4*(2*(G-v))) = 9*v+32
    omega
  have hmidBound : 2^2*g < 2*(v+1+2) := by change X < _; omega
  have hmid := take_steps step hstep 2 (v+1) (2*r) g hskip₁.2 hg hmidBound
  let s := (step^[2] (v+1,2*r)).2
  have hmidState : (step^[2] (v+1,2*r)) = (w,s) := Prod.ext hmid.1 rfl
  have hw : w < X := by dsimp only [w]; omega
  have hskip₂ := skip_step step hstep (show s+X = 2*w+2 from hmid.2) hw
  let g' := 2*(X-w)
  have hg' : 0 < g' := by dsimp only [g']; omega
  have hfinish : 2^2*g' = v+8 := by
    change 4*(2*(X-(v+3))) = v+8
    omega
  have hfinalBound : 2^2*g' < 2*(w+1+2) := by rw [hfinish]; dsimp only [w]; omega
  have hfinal := (take_steps step hstep 2 (w+1) (2*s) g' hskip₂.2 hg' hfinalBound).2
  rw [hfinish] at hfinal
  have hhit : (step^[2] (w+1,2*s)).2 = v+6 := by
    have hwv : w = v+3 := rfl
    omega
  calc
    _ = (step^[2] (w+1,2*s)).2 := by
      rw [show q+6 = 2+(1+(2+(1+q))) by omega,
        Function.iterate_add_apply step 2 (1+(2+(1+q))),
        Function.iterate_add_apply step 1 (2+(1+q)),
        Function.iterate_add_apply step 2 (1+q), Function.iterate_add_apply step 1 q]
      simp only [Function.iterate_one, hstate, hskip₁.1, hmidState, hskip₂.1]
    _ = _ := by simpa only [v, Nat.add_assoc] using hhit

private theorem small_odd_hit {n : ℕ} (hlo : 0 < n) (hhi : n < 21) (hn : Odd n) :
    let step := fun p : ℕ × ℕ =>
      (p.1+1, if p.1+1 < p.2 then 2*(p.2-p.1) else 2*p.2)
    ∃ j : ℕ, (step^[2*j+2] (n+1,2*n)).2 = n+1+(2*j+2) := by
  have hmod := Nat.odd_iff.mp hn
  interval_cases n <;> try omega
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨12, by decide +kernel⟩
  · exact ⟨18, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨0, by decide +kernel⟩
  · exact ⟨4, by decide +kernel⟩
  · exact ⟨2, by decide +kernel⟩
  · exact ⟨6, by decide +kernel⟩
  · exact ⟨5, by decide +kernel⟩

/-- Starts congruent to `1` modulo `4` outside the three families. -/
def H1 : Prop :=
  ∀ n : ℕ, 21 ≤ n → n%4 = 1 →
    ¬ (∃ q : ℕ, 0 < q ∧ 2^q*4 = n+1+q+2) →
    ¬ (∃ q e : ℕ, 0 < q ∧ 0 < e ∧
      let v := n+1+q
      let b := v+e+1
      let s : ℕ := 2^(e+1)
      s ≤ b+2 ∧ (2^q*4)*s = b+2+s*v) →
    ¬ (∃ q : ℕ, 64*(2^q*4) = 73*(n+1+q)+32) →
    let step := fun p : ℕ × ℕ =>
      (p.1+1, if p.1+1 < p.2 then 2*(p.2-p.1) else 2*p.2)
    ∃ j : ℕ, (step^[2*j+2] (n+1,2*n)).2 = n+1+(2*j+2)

/-- Starts congruent to `3` modulo `4` outside the three families. -/
def H2 : Prop :=
  ∀ n : ℕ, 21 ≤ n → n%4 = 3 →
    ¬ (∃ q : ℕ, 0 < q ∧ 2^q*4 = n+1+q+2) →
    ¬ (∃ q e : ℕ, 0 < q ∧ 0 < e ∧
      let v := n+1+q
      let b := v+e+1
      let s : ℕ := 2^(e+1)
      s ≤ b+2 ∧ (2^q*4)*s = b+2+s*v) →
    ¬ (∃ q : ℕ, 64*(2^q*4) = 73*(n+1+q)+32) →
    let step := fun p : ℕ × ℕ =>
      (p.1+1, if p.1+1 < p.2 then 2*(p.2-p.1) else 2*p.2)
    ∃ j : ℕ, (step^[2*j+2] (n+1,2*n)).2 = n+1+(2*j+2)

theorem main : H1 → H2 → OMA.R_Erdos261_erdos_261_parts_ii_R1_H1_R1.H2 := by
  classical
  intro h1 h2 n hlo hn hc hs
  let step := fun p : ℕ × ℕ =>
    (p.1+1, if p.1+1 < p.2 then 2*(p.2-p.1) else 2*p.2)
  have hstep (k r : ℕ) : step (k,r) = (k+1, if k+1 < r then 2*(r-k) else 2*r) := rfl
  change ∃ j : ℕ, (step^[2*j+2] (n+1,2*n)).2 = n+1+(2*j+2)
  have hmod := Nat.odd_iff.mp hn
  by_cases hsmall : n < 21
  · exact small_odd_hit hlo hsmall hn
  by_cases htwo : ∃ q : ℕ, 64*(2^q*4) = 73*(n+1+q)+32
  · obtain ⟨q, hq⟩ := htwo
    have hqmod : (q+4)%2 = 0 := by omega
    have hindex : 2*((q+4)/2)+2 = q+6 := by
      have h := Nat.mod_add_div (q+4) 2
      omega
    refine ⟨(q+4)/2, ?_⟩
    rw [hindex]
    exact two_skip_hit step hstep hlo hq
  have hres : n%4 = 1 ∨ n%4 = 3 := by omega
  exact hres.elim (fun h => h1 n (by omega) h hc hs htwo) (fun h => h2 n (by omega) h hc hs htwo)

end OMA.R_Erdos261_erdos_261_parts_ii_R1_H1_R1_H2_R1

