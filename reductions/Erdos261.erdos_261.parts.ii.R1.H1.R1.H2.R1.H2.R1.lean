import OMAReductions.R_Erdos261_erdos_261_parts_ii_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @TheBeems
/-!
# Return to one in the odd-start greedy orbit

At index `k` with residual `r`, encode the state by `x` with
`2*x + r = 2*k` and `x < k`. Each transition is then
`x ↦ (2*x+1) % k`, starting from one. The desired equality is `2*x = k`.

A positive-time return to one either follows such a hit or follows
a zero residue. For these starts the zero index must be divisible by four.
The next step in that case starts the canonical even-start orbit, so
the second possible return can be handled by the even-start problem
restricted to those transferred starts. The hypotheses keep all three
previously certified exclusions and the original residue class.
-/

namespace OMA.R_Erdos261_erdos_261_parts_ii_R1_H1_R1_H2_R1_H2_R1

private def step (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1+1, if p.1+1 < p.2 then 2*(p.2-p.1) else 2*p.2)

/-- Modular form of the canonical greedy state started at `n`. -/
private def residue (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => (2 * residue n t + 1) % (n+1+t)

private theorem mod_of_second_interval {x k : ℕ} (h₁ : k ≤ x) (h₂ : x < 2*k) :
    x % k = x-k := by
  rw [Nat.mod_eq_sub_mod h₁, Nat.mod_eq_of_lt (by omega : x-k < k)]

private theorem orbit_residue {n : ℕ} (hn : 0 < n) (t : ℕ) :
    let s := (step^[t]) (n+1,2*n)
    s.1 = n+1+t ∧ residue n t < n+1+t ∧ s.2 + 2 * residue n t = 2*(n+1+t) := by
  induction t with
  | zero => simp [residue] <;> omega
  | succ t ih =>
    let s := (step^[t]) (n+1,2*n)
    let k := n+1+t
    let x := residue n t
    let r := s.2
    obtain ⟨hk, hx, hr⟩ := ih
    change s.1 = k at hk
    change x < k at hx
    change r + 2*x = 2*k at hr
    have hs : s = (k,r) := Prod.ext hk rfl
    rw [Function.iterate_succ_apply', show (step^[t]) (n+1,2*n) = (k,r) from hs]
    by_cases h : k+1 < r
    · have hsmall : 2*x+1 < k := by omega
      have hnext : residue n (t+1) = 2*x+1 := Nat.mod_eq_of_lt hsmall
      change (step (k,r)).1 = k+1 ∧ residue n (t+1) < k+1 ∧
        (step (k,r)).2 + 2 * residue n (t+1) = 2*(k+1)
      rw [hnext]
      refine ⟨rfl, by omega, ?_⟩
      change (if k+1 < r then 2*(r-k) else 2*r) + 2*(2*x+1) = 2*(k+1)
      rw [if_pos h]
      omega
    · have hlarge : k ≤ 2*x+1 := by omega
      have htop : 2*x+1 < 2*k := by omega
      have hnext : residue n (t+1) = 2*x+1-k := mod_of_second_interval hlarge htop
      change (step (k,r)).1 = k+1 ∧ residue n (t+1) < k+1 ∧
        (step (k,r)).2 + 2 * residue n (t+1) = 2*(k+1)
      rw [hnext]
      refine ⟨rfl, by omega, ?_⟩
      change (if k+1 < r then 2*(r-k) else 2*r) + 2*(2*x+1-k) = 2*(k+1)
      rw [if_neg h]
      omega

private theorem residue_zero_index {n t : ℕ} (hn : 21 ≤ n) (hzero : residue n t = 0) :
    (n+1+t) % 4 = 0 := by
  cases t with
  | zero => simp [residue] at hzero
  | succ t =>
    cases t with
    | zero =>
      change 3 % (n+1) = 0 at hzero
      rw [Nat.mod_eq_of_lt (by omega : 3 < n+1)] at hzero
      omega
    | succ t =>
      let k := n+1+t
      let y := residue n (t+1)
      have hY : y < k+1 := (orbit_residue (by omega : 0 < n) (t+1)).2.1
      have hZ : (2*y+1) % (k+1) = 0 := hzero
      have hlarge : k+1 ≤ 2*y+1 := by
        by_contra h
        rw [Nat.mod_eq_of_lt (by omega : 2*y+1 < k+1)] at hZ
        omega
      rw [mod_of_second_interval hlarge (by omega : 2*y+1 < 2*(k+1))] at hZ
      have hk : k = 2*y := by omega
      let x := residue n t
      have hX : x < k := (orbit_residue (by omega : 0 < n) t).2.1
      have hstep : y = (2*x+1) % k := rfl
      change (k+2)%4 = 0
      by_cases h : 2*x+1 < k
      · rw [Nat.mod_eq_of_lt h] at hstep
        omega
      · rw [mod_of_second_interval (by omega : k ≤ 2*x+1) (by omega : 2*x+1 < 2*k)] at hstep
        omega

private theorem residue_shift {n t : ℕ} (hone : residue n t = 1) (j : ℕ) :
    residue n (t+j) = residue (n+t) j := by
  induction j with
  | zero => simpa [residue] using hone
  | succ j ih =>
    change (2*residue n (t+j)+1) % (n+1+(t+j)) =
      (2*residue (n+t) j+1) % ((n+t)+1+j)
    rw [ih, show n+1+(t+j) = (n+t)+1+j by omega]

private theorem return_one_cases {x k : ℕ} (hx : x < k) (hm : (2*x+1) % k = 1) :
    x = 0 ∨ 2*x = k := by
  by_cases h : 2*x+1 < k
  · rw [Nat.mod_eq_of_lt h] at hm
    omega
  · rw [mod_of_second_interval (by omega : k ≤ 2*x+1) (by omega : 2*x+1 < 2*k)] at hm
    omega

private theorem hit_of_modular {n t : ℕ} (hn : 21 ≤ n) (hmod : n%4 = 3)
    (ht : 0 < t) (hh : 2*residue n t = n+1+t) :
    ∃ j : ℕ, (step^[2*j+2] (n+1,2*n)).2 = n+1+(2*j+2) := by
  have h := (orbit_residue (by omega : 0 < n) t).2.2
  have hhit : (step^[t] (n+1,2*n)).2 = n+1+t := by omega
  have hParity : t % 2 = 0 := by omega
  let j := (t-2)/2
  have hj : 2*j+2 = t := by dsimp [j]; omega
  exact ⟨j, by rw [hj]; exact hhit⟩

/-- The surviving starts from the parent, including all its exclusions. -/
private def admissible (n : ℕ) : Prop :=
  21 ≤ n ∧ n%4 = 3 ∧
    ¬ (∃ q : ℕ, 0 < q ∧ 2^q*4 = n+1+q+2) ∧
    ¬ (∃ q e : ℕ, 0 < q ∧ 0 < e ∧
      let v := n+1+q
      let b := v+e+1
      let s : ℕ := 2^(e+1)
      s ≤ b+2 ∧ (2^q*4)*s = b+2+s*v) ∧
    ¬ (∃ q : ℕ, 64*(2^q*4) = 73*(n+1+q)+32)

/-- The required hit for starts divisible by four actually reached by a zero
residue from an admissible odd start. -/
def H1 : Prop :=
  ∀ n : ℕ, admissible n → ∀ t : ℕ, residue n t = 0 → (n+1+t)%4 = 0 →
    ∃ j : ℕ, 0 < j ∧ 2*residue (n+1+t) j = n+1+t+1+j

/-- Each admissible odd-start modular orbit returns to one at positive time. -/
def H2 : Prop :=
  ∀ n : ℕ, admissible n → ∃ t : ℕ, 0 < t ∧ residue n t = 1

theorem main : H1 → H2 → OMA.R_Erdos261_erdos_261_parts_ii_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hn hmod hc hs htwo
  change ∃ j : ℕ, (step^[2*j+2] (n+1,2*n)).2 = n+1+(2*j+2)
  have hAdm : admissible n := ⟨hn, hmod, hc, hs, htwo⟩
  obtain ⟨u, hu, hret⟩ := h2 n hAdm
  cases u with
  | zero => omega
  | succ t =>
    have hx := (orbit_residue (by omega : 0 < n) t).2.1
    have hr : residue n (t+1) = 1 := hret
    have hmodEq : (2*residue n t+1) % (n+1+t) = 1 := hr
    rcases return_one_cases hx hmodEq with hzero | hh
    · obtain ⟨j, hj, hjHit⟩ := h1 n hAdm t hzero (residue_zero_index hn hzero)
      have hShift := residue_shift hr j
      rw [show n+(t+1) = n+1+t by omega] at hShift
      rw [← hShift] at hjHit
      exact hit_of_modular hn hmod (t := t+1+j) (by omega) (by omega)
    · have ht : 0 < t := by
        by_contra h
        have he : t = 0 := by omega
        rw [he, residue] at hh
        omega
      exact hit_of_modular hn hmod ht hh

end OMA.R_Erdos261_erdos_261_parts_ii_R1_H1_R1_H2_R1_H2_R1
