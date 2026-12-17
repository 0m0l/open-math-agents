import OMAReductions.R_Erdos261_erdos_261_parts_ii_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @TheBeems
/-!
# Three skips for odd starts congruent to one

The gap from the equation for the residual doubles on a take and
becomes `2*(g-k)` on a skip at index `k`. Iterating these two rules
gives a certificate with three crossings. The later take runs can
have any lengths, including zero.

Taking zero, one and two steps after the three skips gives the
balance `64*G = 105*v+64`. It holds at `q=10, v=2496`,
and advancing `q` by twelve replaces `v` by `4096*v+2496`.
This certifies arbitrarily large starts in the target residue class.
-/

namespace OMA.R_Erdos261_erdos_261_parts_ii_R1_H1_R1_H2_R1_H1_R1

-- The two transition lemmas come from the earlier canonical-gap reductions.
-- https://github.com/lefttosolve2/open-math-agents/pull/230757
-- https://github.com/lefttosolve2/open-math-agents/pull/232394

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

/-- The crossing and terminal conditions for three skips. -/
private def threeSkip (n : ℕ) : Prop :=
  ∃ q e f g : ℕ,
    let v := n+1+q
    let G := 2^q*4
    let w := v+1+e
    let X := 2^(e+1)*(G-v)
    let z := w+1+f
    let Y := 2^(f+1)*(X-w)
    let b := z+1+g
    v < G ∧ G < 2*v ∧ w < X ∧ X < 2*w ∧ z < Y ∧ Y < 2*z ∧ 2^(g+1)*(Y-z) = b+2

private theorem three_skip_hit (step : ℕ × ℕ → ℕ × ℕ)
    (hstep : ∀ k r : ℕ, step (k,r) = (k+1, if k+1 < r then 2*(r-k) else 2*r))
    {n : ℕ} (hn : 21 ≤ n) (hcert : threeSkip n) :
    ∃ t : ℕ, 0 < t ∧ (step^[t] (n+1,2*n)).2 = n+1+t := by
  obtain ⟨q,e,f,g,h⟩ := hcert
  let v := n+1+q
  let G := 2^q*4
  let w := v+1+e
  let X := 2^(e+1)*(G-v)
  let z := w+1+f
  let Y := 2^(f+1)*(X-w)
  let b := z+1+g
  change v < G ∧ G < 2*v ∧ w < X ∧ X < 2*w ∧ z < Y ∧ Y < 2*z ∧
    2^(g+1)*(Y-z) = b+2 at h
  obtain ⟨hG₁,hG₂,hX₁,hX₂,hY₁,hY₂,htail⟩ := h
  have hscale (j d : ℕ) : 2^j*(2*d) = 2^(j+1)*d := by rw [pow_succ]; ring
  have hv := take_steps step hstep q (n+1) (2*n) 4 (by omega) (by decide) hG₂
  let r := (step^[q] (n+1,2*n)).2
  have hr : (step^[q] (n+1,2*n)) = (v,r) := Prod.ext hv.1 rfl
  have hskip₁ := skip_step step hstep (show r+G = 2*v+2 from hv.2) hG₁
  have he : 2^e*(2*(G-v)) < 2*(v+1+e) := by rw [hscale]; exact hX₂
  have hw := take_steps step hstep e (v+1) (2*r) (2*(G-v)) hskip₁.2 (by omega) he
  let s := (step^[e] (v+1,2*r)).2
  have hs : (step^[e] (v+1,2*r)) = (w,s) := Prod.ext hw.1 rfl
  have hsGap : s+X = 2*w+2 := by
    have hh := hw.2
    rw [hscale] at hh
    exact hh
  have hskip₂ := skip_step step hstep hsGap hX₁
  have hf : 2^f*(2*(X-w)) < 2*(w+1+f) := by rw [hscale]; exact hY₂
  have hz := take_steps step hstep f (w+1) (2*s) (2*(X-w)) hskip₂.2 (by omega) hf
  let t := (step^[f] (w+1,2*s)).2
  have ht : (step^[f] (w+1,2*s)) = (z,t) := Prod.ext hz.1 rfl
  have htGap : t+Y = 2*z+2 := by
    have hh := hz.2
    rw [hscale] at hh
    exact hh
  have hskip₃ := skip_step step hstep htGap hY₁
  have hfinal : 2^g*(2*(Y-z)) = b+2 := (hscale _ _).trans htail
  have hg : 2^g*(2*(Y-z)) < 2*(z+1+g) := by
    rw [hfinal]
    change b+2 < 2*b
    dsimp only [b,z,w,v]
    omega
  have hlast := (take_steps step hstep g (z+1) (2*t) (2*(Y-z)) hskip₃.2 (by omega) hg).2
  rw [hfinal] at hlast
  have hhit : (step^[g] (z+1,2*t)).2 = b := by
    change (step^[g] (z+1,2*t)).2+(b+2) = 2*b+2 at hlast
    omega
  refine ⟨q+e+f+g+3, by omega, ?_⟩
  calc
    _ = (step^[g] (z+1,2*t)).2 := by
      rw [show q+e+f+g+3 = g+(1+(f+(1+(e+(1+q))))) by omega,
        Function.iterate_add_apply step g (1+(f+(1+(e+(1+q))))),
        Function.iterate_add_apply step 1 (f+(1+(e+(1+q)))),
        Function.iterate_add_apply step f (1+(e+(1+q))),
        Function.iterate_add_apply step 1 (e+(1+q)),
        Function.iterate_add_apply step e (1+q), Function.iterate_add_apply step 1 q]
      simp only [Function.iterate_one, hr, hskip₁.1, hs, hskip₂.1, ht, hskip₃.1]
    _ = _ := by dsimp only [b,z,w,v] at hhit ⊢; omega

private theorem periodic_balance (j : ℕ) :
    ∃ v : ℕ, (10+12*j)+22+j ≤ v ∧ v%8 = 0 ∧
      64*(2^(10+12*j)*4) = 105*v+64 := by
  induction j with
  | zero => exact ⟨2496, by decide +kernel, by decide +kernel, by decide +kernel⟩
  | succ j ih =>
    obtain ⟨v,hv,hm,he⟩ := ih
    refine ⟨4096*v+2496, by omega, by omega, ?_⟩
    rw [show 10+12*j.succ = (10+12*j)+12 by omega, pow_add,
      show (2 : ℕ)^12 = 4096 by decide +kernel]
    calc
      _ = 4096*(64*(2^(10+12*j)*4)) := by ring
      _ = _ := by rw [he]; ring

/-- The exclusions carried over from the parent odd-start reduction. -/
private def admissible (n : ℕ) : Prop :=
  21 ≤ n ∧ n%4 = 1 ∧
    ¬ (∃ q : ℕ, 0 < q ∧ 2^q*4 = n+1+q+2) ∧
    ¬ (∃ q e : ℕ, 0 < q ∧ 0 < e ∧
      let v := n+1+q
      let b := v+e+1
      let s : ℕ := 2^(e+1)
      s ≤ b+2 ∧ (2^q*4)*s = b+2+s*v) ∧
    ¬ (∃ q : ℕ, 64*(2^q*4) = 73*(n+1+q)+32)

private theorem crossing_unique {n q q' : ℕ}
    (hq₁ : n+1+q < 2^q*4) (hq₂ : 2^q*4 < 2*(n+1+q))
    (hq'₁ : n+1+q' < 2^q'*4) (hq'₂ : 2^q'*4 < 2*(n+1+q')) : q = q' := by
  have impossible (a b : ℕ) (hab : a < b) (ha : n+1+a < 2^a*4)
      (hb : 2^b*4 < 2*(n+1+b)) : False := by
    let d := b-a-1
    have hid : d+1+a = b := by dsimp only [d]; omega
    have hbound := two_pow_mul_lower (2^a*4) d (by positivity)
    have hscale : 2^(d+1)*(2^a*4) = 2^b*4 := by rw [← mul_assoc, ← pow_add, hid]
    rw [hscale] at hbound
    dsimp only [d] at hbound
    omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact impossible q q' h hq₁ hq'₂
  · exact impossible q' q h hq'₁ hq₂

private theorem balance_exclusions {n q : ℕ} (hn : 21 ≤ n) (hmod : n%4 = 1)
    (hbal : 64*(2^q*4) = 105*(n+1+q)+64) : admissible n := by
  let v := n+1+q
  let G := 2^q*4
  change 64*G = 105*v+64 at hbal
  have hv : 22 ≤ v := by dsimp only [v]; omega
  have hG₁ : v < G := by omega
  have hG₂ : G < 2*v := by omega
  refine ⟨hn,hmod,?_,?_,?_⟩
  · rintro ⟨a, _, ha⟩
    have hlt : n+1+a < 2^a*4 := by omega
    have hgt : 2^a*4 < 2*(n+1+a) := by omega
    have he := crossing_unique hlt hgt hG₁ hG₂
    subst a
    change G = v+2 at ha
    omega
  · rintro ⟨a,e,_,hepos,h⟩
    let V := n+1+a
    let D := 2^a*4
    let S := 2^(e+1)
    change S ≤ V+e+3 ∧ D*S = V+e+3+S*V at h
    obtain ⟨hS,hEq⟩ := h
    have hS0 : 0 < S := by dsimp only [S]; positivity
    have hV : 3 ≤ V := by dsimp only [V]; omega
    have hMin : e+2 ≤ S := by
      have hh := two_pow_mul_lower 1 e (by decide)
      simp only [mul_one] at hh
      change 2+2*e ≤ S at hh
      omega
    have hlt : V < D := by
      apply Nat.lt_of_mul_lt_mul_right (a := S)
      calc
        V*S = S*V := mul_comm _ _
        _ < V+e+3+S*V := by omega
        _ = D*S := hEq.symm
    have hgt : D < 2*V := by
      have hB : V+e+3 < S*V := calc
        _ < (e+2)*V := by
          have hh := Nat.mul_le_mul_right (e+1) hV
          rw [show (e+2)*V = V*(e+1)+V by ring]
          omega
        _ ≤ _ := Nat.mul_le_mul_right _ hMin
      apply Nat.lt_of_mul_lt_mul_right (a := S)
      rw [hEq]
      have hsum : (2*V)*S = S*V+S*V := by ring
      omega
    have he := crossing_unique hlt hgt hG₁ hG₂
    subst a
    change G*S = v+e+3+S*v at hEq
    let t := e-1
    have ht : t+1 = e := by dsimp only [t]; omega
    have hsum : S*(G-v)+S*v = G*S := by
      rw [← mul_add, Nat.sub_add_cancel hG₁.le, mul_comm]
    have hlow := two_pow_mul_lower (2*(G-v)) t (by omega)
    have hrep : 2^(t+1)*(2*(G-v)) = S*(G-v) := calc
      _ = 2^((t+1)+1)*(G-v) := by rw [pow_succ]; ring
      _ = _ := by simp [S, ht]
    rw [hrep] at hlow
    omega
  · rintro ⟨a, ha⟩
    have hlt : n+1+a < 2^a*4 := by omega
    have hgt : 2^a*4 < 2*(n+1+a) := by omega
    have he := crossing_unique hlt hgt hG₁ hG₂
    subst a
    change 64*G = 73*v+32 at ha
    omega

/-- Both residue branches lose arbitrarily large starts beyond the earlier families. -/
theorem three_skip_unbounded (N ρ : ℕ) (hρ : ρ = 1 ∨ ρ = 5) :
    ∃ n ≥ N, n%8 = ρ ∧ admissible n ∧ threeSkip n := by
  let j := 2*N + if ρ = 1 then 1 else 0
  obtain ⟨v,hv,hv8,hbal⟩ := periodic_balance j
  let q := 10+12*j
  let n := v-(q+1)
  let G := 2^q*4
  change q+22+j ≤ v at hv
  change 64*G = 105*v+64 at hbal
  have hN : N ≤ j := by dsimp only [j]; split <;> omega
  have hn : n+1+q = v := by dsimp only [n]; omega
  have hmod : n%8 = ρ := by
    rcases hρ with rfl | rfl
    · have hq8 : q%8 = 6 := by dsimp [q,j]; omega
      dsimp only [n]
      omega
    · have hq8 : q%8 = 2 := by dsimp [q,j]; omega
      dsimp only [n]
      omega
  have hnr : n%4 = 1 := by rcases hρ with rfl | rfl <;> omega
  have h21 : 21 ≤ n := by dsimp only [n]; omega
  have hEq : 64*(2^q*4) = 105*(n+1+q)+64 := by rw [hn]; exact hbal
  refine ⟨n, by dsimp only [n]; omega, hmod, balance_exclusions h21 hnr hEq, ⟨q,0,1,2,?_⟩⟩
  simp only [hn]
  change v < G ∧ G < 2*v ∧ v+1 < 2*(G-v) ∧ 2*(G-v) < 2*(v+1) ∧
    v+3 < 4*(2*(G-v)-(v+1)) ∧ 4*(2*(G-v)-(v+1)) < 2*(v+3) ∧
    8*(4*(2*(G-v)-(v+1))-(v+3)) = v+8
  omega

/-- Starts congruent to one modulo eight outside the named families. -/
def H1 : Prop :=
  ∀ n : ℕ, admissible n → n%8 = 1 → ¬ threeSkip n →
    let step := fun p : ℕ × ℕ =>
      (p.1+1, if p.1+1 < p.2 then 2*(p.2-p.1) else 2*p.2)
    ∃ j : ℕ, (step^[2*j+2] (n+1,2*n)).2 = n+1+(2*j+2)

/-- Starts congruent to five modulo eight outside the named families. -/
def H2 : Prop :=
  ∀ n : ℕ, admissible n → n%8 = 5 → ¬ threeSkip n →
    let step := fun p : ℕ × ℕ =>
      (p.1+1, if p.1+1 < p.2 then 2*(p.2-p.1) else 2*p.2)
    ∃ j : ℕ, (step^[2*j+2] (n+1,2*n)).2 = n+1+(2*j+2)

theorem main : H1 → H2 → OMA.R_Erdos261_erdos_261_parts_ii_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hn hmod hc hs htwo
  let step := fun p : ℕ × ℕ =>
    (p.1+1, if p.1+1 < p.2 then 2*(p.2-p.1) else 2*p.2)
  change ∃ j : ℕ, (step^[2*j+2] (n+1,2*n)).2 = n+1+(2*j+2)
  have hAdm : admissible n := ⟨hn,hmod,hc,hs,htwo⟩
  by_cases h : threeSkip n
  · obtain ⟨j,hj,hHit⟩ := three_skip_hit step (by intro k r; rfl) hn h
    have hEven (k r : ℕ) : (step (k,r)).2 % 2 = 0 := by
      change (if k+1 < r then 2*(r-k) else 2*r)%2 = 0
      split <;> omega
    cases j with
    | zero => omega
    | succ j =>
      have hhh := hHit
      rw [Function.iterate_succ_apply'] at hhh
      have hh := hEven ((step^[j] (n+1,2*n)).1) ((step^[j] (n+1,2*n)).2)
      have hpar : (n+1+j.succ)%2 = 0 := by
        change (step (step^[j] (n+1,2*n))).2 % 2 = 0 at hh
        rwa [hhh] at hh
      let l := (j.succ-2)/2
      have hl : 2*l+2 = j.succ := by dsimp only [l]; omega
      exact ⟨l, by rw [hl]; exact hHit⟩
  · have hcases : n%8 = 1 ∨ n%8 = 5 := by omega
    exact hcases.elim (fun hres => h1 n hAdm hres h) (fun hres => h2 n hAdm hres h)

end OMA.R_Erdos261_erdos_261_parts_ii_R1_H1_R1_H2_R1_H1_R1
