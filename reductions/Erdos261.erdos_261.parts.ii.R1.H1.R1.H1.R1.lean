import OMAReductions.R_Erdos261_erdos_261_parts_ii_R1_H1_R1
import Mathlib

/-!
The gap `g = 2*k+2-r` doubles on a take and becomes `2*(g-k)`
on a skip. For two skips at indices `v` and `w`, the two crossing
inequalities and a terminal linear gap equation certify the hit.
The two later take counts can be zero. The certificates `(q,e,f) =
(5,4,0)` and `(9,2,0)` give starts `116` and `1714`.

Every positive-time hit from a positive start occurs at a position congruent
to zero or six modulo eight. At the move from an even index, the
next residual is divisible by four; comparing the second move with
the terminal index gives the two residues. The single-move case
gives `n = 4` directly.
-/

namespace OMA.R_Erdos261_erdos_261_parts_ii_R1_H1_R1_H1_R1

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
    {n q e f : ℕ} (hn : 0 < n)
    (hcert : let v := n+1+q
             let G := 2^q*4
             let w := v+1+e
             let X := 2^(e+1)*(G-v)
             let b := w+1+f
             v < G ∧ G < 2*v ∧ w < X ∧ X < 2*w ∧ 2^(f+1)*(X-w) = b+2) :
    (step^[q+e+f+2] (n+1,2*n)).2 = n+1+(q+e+f+2) := by
  let v := n+1+q
  let G := 2^q*4
  let w := v+1+e
  let X := 2^(e+1)*(G-v)
  let b := w+1+f
  change v < G ∧ G < 2*v ∧ w < X ∧ X < 2*w ∧ 2^(f+1)*(X-w) = b+2 at hcert
  obtain ⟨hG₁,hG₂,hX₁,hX₂,hbal⟩ := hcert
  have hscale (j g : ℕ) : 2^j*(2*g) = 2^(j+1)*g := by rw [pow_succ]; ring
  have hv := take_steps step hstep q (n+1) (2*n) 4 (by omega) (by decide) hG₂
  let r := (step^[q] (n+1,2*n)).2
  have hstate : (step^[q] (n+1,2*n)) = (v,r) := Prod.ext hv.1 rfl
  have hskip₁ := skip_step step hstep (show r+G = 2*v+2 from hv.2) hG₁
  have hmidBound : 2^e*(2*(G-v)) < 2*(v+1+e) := by
    rw [hscale]
    exact hX₂
  have hw := take_steps step hstep e (v+1) (2*r) (2*(G-v)) hskip₁.2 (by omega) hmidBound
  let s := (step^[e] (v+1,2*r)).2
  have hmidState : (step^[e] (v+1,2*r)) = (w,s) := Prod.ext hw.1 rfl
  have hmidGap : s+X = 2*w+2 := by
    have h := hw.2
    rw [hscale] at h
    exact h
  have hskip₂ := skip_step step hstep hmidGap hX₁
  have hfinish : 2^f*(2*(X-w)) = b+2 := (hscale _ _).trans hbal
  have hb : 2 < b := by dsimp only [b, w, v]; omega
  have hfinalBound : 2^f*(2*(X-w)) < 2*(w+1+f) := by rw [hfinish]; change b+2 < 2*b; omega
  have hf := (take_steps step hstep f (w+1) (2*s) (2*(X-w)) hskip₂.2 (by omega) hfinalBound).2
  rw [hfinish] at hf
  have hhit : (step^[f] (w+1,2*s)).2 = b := by
    change (step^[f] (w+1,2*s)).2 + (b+2) = 2*b+2 at hf
    omega
  calc
    _ = (step^[f] (w+1,2*s)).2 := by
      rw [show q+e+f+2 = f+(1+(e+(1+q))) by omega,
        Function.iterate_add_apply step f (1+(e+(1+q))),
        Function.iterate_add_apply step 1 (e+(1+q)),
        Function.iterate_add_apply step e (1+q), Function.iterate_add_apply step 1 q]
      simp only [Function.iterate_one, hstate, hskip₁.1, hmidState, hskip₂.1]
    _ = _ := by dsimp only [b, w, v] at hhit ⊢; omega

private theorem orbit_shape (step : ℕ × ℕ → ℕ × ℕ)
    (hstep : ∀ k r : ℕ, step (k,r) = (k+1, if k+1 < r then 2*(r-k) else 2*r))
    (n j : ℕ) :
    (step^[j] (n+1,2*n)).1 = n+1+j ∧ (step^[j] (n+1,2*n)).2 % 2 = 0 := by
  induction j with
  | zero =>
    change n+1 = n+1+0 ∧ (2*n)%2 = 0
    exact ⟨rfl, by omega⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    let s := (step^[j] (n+1,2*n))
    change (step (s.1,s.2)).1 = n+1+j.succ ∧ (step (s.1,s.2)).2%2 = 0
    rw [hstep]
    constructor
    · have h := ih.1
      change s.1 = n+1+j at h
      change s.1+1 = n+1+j.succ
      omega
    · change (if s.1+1 < s.2 then 2*(s.2-s.1) else 2*s.2)%2 = 0
      split <;> omega

private theorem two_move_hit_residue (step : ℕ × ℕ → ℕ × ℕ)
    (hstep : ∀ k r : ℕ, step (k,r) = (k+1, if k+1 < r then 2*(r-k) else 2*r))
    {k r : ℕ} (hk : k%2 = 0) (hr : r%2 = 0)
    (h : (step (step (k,r))).2 = k+2) : (k+2)%8 = 0 ∨ (k+2)%8 = 6 := by
  let u := if k+1 < r then 2*(r-k) else 2*r
  have hu : u%4 = 0 := by dsimp only [u]; split <;> omega
  rw [show step (k,r) = (k+1,u) from hstep k r, hstep] at h
  change (if k+1+1 < u then 2*(u-(k+1)) else 2*u) = k+2 at h
  split at h <;> omega

private theorem hit_residue (step : ℕ × ℕ → ℕ × ℕ)
    (hstep : ∀ k r : ℕ, step (k,r) = (k+1, if k+1 < r then 2*(r-k) else 2*r))
    {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (hhit : (step^[j] (n+1,2*n)).2 = n+1+j) :
    (n+1+j)%8 = 0 ∨ (n+1+j)%8 = 6 := by
  have he := (orbit_shape step hstep n j).2
  rw [hhit] at he
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero =>
      rw [Function.iterate_succ_apply', Function.iterate_zero_apply, hstep] at hhit
      change (if n+1+1 < 2*n then 2*(2*n-(n+1)) else 2*(2*n)) = n+2 at hhit
      split at hhit <;> omega
    | succ j =>
      let s := (step^[j] (n+1,2*n))
      have h := orbit_shape step hstep n j
      have hs : s = (n+1+j,s.2) := Prod.ext h.1 rfl
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hhit
      change (step (step s)).2 = n+1+j+2 at hhit
      rw [hs] at hhit
      have hk : (n+1+j)%2 = 0 := by omega
      exact two_move_hit_residue step hstep (k := n+1+j) (r := s.2) hk h.2 hhit

private theorem small_even_hit {n : ℕ} (hn : 0 < n) (hsmall : n < 10) (he : Even n) :
    let step := fun p : ℕ × ℕ =>
      (p.1+1, if p.1+1 < p.2 then 2*(p.2-p.1) else 2*p.2)
    ∃ j : ℕ, (step^[2*j+1] (n+1,2*n)).2 = n+1+(2*j+1) := by
  obtain ⟨k, hk⟩ := he
  interval_cases n <;> try omega
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨0, by decide +kernel⟩
  · exact ⟨3, by decide +kernel⟩
  · exact ⟨11, by decide +kernel⟩

/-- Positive even starting indices divisible by four beyond the certified starts. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n%4 = 0 →
    ¬ (∃ q : ℕ, 0 < q ∧ 2^q*4 = n+1+q+2) →
    ¬ (∃ q e : ℕ, 0 < q ∧ 0 < e ∧
      let v := n+1+q
      let b := v+e+1
      let s : ℕ := 2^(e+1)
      s ≤ b+2 ∧ (2^q*4)*s = b+2+s*v) →
    ¬ (∃ q e f : ℕ,
      let v := n+1+q
      let G := 2^q*4
      let w := v+1+e
      let X := 2^(e+1)*(G-v)
      let b := w+1+f
      v < G ∧ G < 2*v ∧ w < X ∧ X < 2*w ∧ 2^(f+1)*(X-w) = b+2) →
    let step := fun p : ℕ × ℕ =>
      (p.1+1, if p.1+1 < p.2 then 2*(p.2-p.1) else 2*p.2)
    ∃ j : ℕ, let b := n+1+(2*j+1)
      (b%8 = 0 ∨ b%8 = 6) ∧ (step^[2*j+1] (n+1,2*n)).2 = b

/-- Positive even starting indices congruent to two modulo four beyond the certified starts. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n%4 = 2 →
    ¬ (∃ q : ℕ, 0 < q ∧ 2^q*4 = n+1+q+2) →
    ¬ (∃ q e : ℕ, 0 < q ∧ 0 < e ∧
      let v := n+1+q
      let b := v+e+1
      let s : ℕ := 2^(e+1)
      s ≤ b+2 ∧ (2^q*4)*s = b+2+s*v) →
    ¬ (∃ q e f : ℕ,
      let v := n+1+q
      let G := 2^q*4
      let w := v+1+e
      let X := 2^(e+1)*(G-v)
      let b := w+1+f
      v < G ∧ G < 2*v ∧ w < X ∧ X < 2*w ∧ 2^(f+1)*(X-w) = b+2) →
    let step := fun p : ℕ × ℕ =>
      (p.1+1, if p.1+1 < p.2 then 2*(p.2-p.1) else 2*p.2)
    ∃ j : ℕ, let b := n+1+(2*j+1)
      (b%8 = 0 ∨ b%8 = 6) ∧ (step^[2*j+1] (n+1,2*n)).2 = b

theorem main : H1 → H2 → OMA.R_Erdos261_erdos_261_parts_ii_R1_H1_R1.H1 := by
  classical
  intro h1 h2 n hn he hc hs
  let step := fun p : ℕ × ℕ =>
    (p.1+1, if p.1+1 < p.2 then 2*(p.2-p.1) else 2*p.2)
  have hstep (k r : ℕ) : step (k,r) = (k+1, if k+1 < r then 2*(r-k) else 2*r) := rfl
  change ∃ j : ℕ, (step^[2*j+1] (n+1,2*n)).2 = n+1+(2*j+1)
  by_cases hsmall : n < 10
  · exact small_even_hit hn hsmall he
  have hmod : n%2 = 0 := by obtain ⟨k,hk⟩ := he; omega
  by_cases htwo : ∃ q e f : ℕ,
      let v := n+1+q
      let G := 2^q*4
      let w := v+1+e
      let X := 2^(e+1)*(G-v)
      let b := w+1+f
      v < G ∧ G < 2*v ∧ w < X ∧ X < 2*w ∧ 2^(f+1)*(X-w) = b+2
  · obtain ⟨q,e,f,hcert⟩ := htwo
    have hhit := two_skip_hit step hstep (q := q) (e := e) (f := f) hn hcert
    have hpos : 0 < q+e+f+2 := by omega
    have hres := hit_residue step hstep hn hpos hhit
    have hindex : 2*((q+e+f+1)/2)+1 = q+e+f+2 := by omega
    exact ⟨(q+e+f+1)/2, by rw [hindex]; exact hhit⟩
  have hclass : n%4 = 0 ∨ n%4 = 2 := by omega
  rcases hclass with h | h
  · obtain ⟨j,_,hj⟩ := h1 n (by omega) h hc hs htwo
    exact ⟨j,hj⟩
  · obtain ⟨j,_,hj⟩ := h2 n (by omega) h hc hs htwo
    exact ⟨j,hj⟩

end OMA.R_Erdos261_erdos_261_parts_ii_R1_H1_R1_H1_R1


