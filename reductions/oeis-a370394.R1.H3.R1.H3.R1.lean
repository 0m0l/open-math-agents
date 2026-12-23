import OMAReductions.R_oeis_a370394_R1_H3_R1

/-!
Certified finite-prefix descent in the 3933 mod 4374 case.
Check the affine orbit for 243 subprogressions; 222 have an exact
descent in 15, 18 or 20 steps. Seven classes of the quotient modulo
81 remain. The affine refinement approach is discussed in the desk
notes by @karnati-praveen; the previous reduction is by @Cameron-Lyons.
Credit: @kimihiro64
Source: https://oeis.org/A370394
-/

namespace OMA.R_oeis_a370394_R1_H3_R1_H3_R1

open OMA.S_oeis_a370394

private def value (p : ℕ × ℕ) (t : ℕ) : ℕ := p.1*t+p.2

private def advance (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if p.1 % 2 = 0 then
    if p.2 % 2 = 1 then some (5*p.1,5*p.2+1)
    else if p.1 % 3 = 0 then some (p.1/3,p.2/3) else none
  else none

private theorem advance_ok {p q : ℕ × ℕ} (e : advance p = some q) (t : ℕ) :
    f (value p t) = value q t := by
  obtain ⟨a,b⟩ := p
  by_cases ha : a%2=0
  · have hpar : (a*t+b)%2 = b%2 := by
      rw [Nat.add_mod, Nat.mul_mod, ha]
      simp
    by_cases hb : b%2=1
    · have hq : (5*a,5*b+1) = q := by simpa [advance,ha,hb] using e
      rw [← hq]
      change f (a*t+b) = 5*a*t+(5*b+1)
      rw [f,hpar,if_pos hb]
      ring
    · by_cases hc : a%3=0
      · have hq : (a/3,b/3) = q := by simpa [advance,ha,hb,hc] using e
        rw [← hq]
        change f (a*t+b) = a/3*t+b/3
        rw [f,hpar,if_neg hb]
        have ea : a = 3*(a/3) := by omega
        have em : a*t = 3*((a/3)*t) := calc
          a*t = (3*(a/3))*t := congrArg (fun x : ℕ => x*t) ea
          _ = _ := by ring
        rw [em]
        omega
      · simp [advance,ha,hb,hc] at e
  · simp [advance,ha] at e

private def run : ℕ → (ℕ × ℕ) → Option (ℕ × ℕ)
  | 0, p => some p
  | k+1, p => (advance p).bind (run k)

private theorem run_ok (k : ℕ) (p q : ℕ × ℕ) (e : run k p = some q) (t : ℕ) :
    f^[k] (value p t) = value q t := by
  induction k generalizing p with
  | zero =>
    have hp : p = q := by simpa [run] using e
    simp [hp]
  | succ k ih =>
    cases h : advance p with
    | none => simp [run,h] at e
    | some r =>
      have er : run k r = some q := by simpa [run,h] using e
      rw [Function.iterate_succ_apply, advance_ok h]
      exact ih r er

private abbrev D := 1062882
private abbrev seed (q : ℕ) := 4374*q+3933

private def pass (q k : ℕ) : Bool :=
  match run k (D,seed q) with
  | none => false
  | some p => decide (p.1 ≤ D ∧ p.2 < seed q)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem certificate (q : Fin 243) :
    q.val % 81 ∉ ([6,15,33,51,60,66,72] : List ℕ) →
    ([15,18,20] : List ℕ).any (pass q.val) = true := by
  revert q
  decide +kernel

private theorem certified_descent (q : Fin 243) (t : ℕ)
    (hq : q.val % 81 ∉ ([6,15,33,51,60,66,72] : List ℕ)) :
    ∃ k, f^[k] (D*t+seed q.val) < D*t+seed q.val := by
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp (certificate q hq)
  cases hg : run k (D,seed q.val) with
  | none => simp [pass,hg] at hk
  | some p =>
    have hh : p.1 ≤ D ∧ p.2 < seed q.val := by simpa [pass,hg] using hk
    refine ⟨k,?_⟩
    change f^[k] (value (D,seed q.val) t) < value (D,seed q.val) t
    rw [run_ok k _ _ hg]
    change p.1*t+p.2 < D*t+seed q.val
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t hh.1) hh.2

/-- The five longer-lived classes whose quotient is 6 modulo 9. -/
def H1 : Prop := ∀ n : ℕ, n % 4374 = 3933 →
    (n / 4374) % 81 ∈ ([6,15,33,51,60] : List ℕ) → ∃ k : ℕ, f^[k] n < n

/-- The other two longer-lived classes. -/
def H2 : Prop := ∀ n : ℕ, n % 4374 = 3933 →
    (n / 4374) % 81 ∈ ([66,72] : List ℕ) → ∃ k : ℕ, f^[k] n < n

theorem main : H1 → H2 → OMA.R_oeis_a370394_R1_H3_R1.H3 := by
  intro h1 h2 n hn
  by_cases hleft : (n/4374)%81 ∈ ([6,15,33,51,60] : List ℕ)
  · exact h1 n hn hleft
  by_cases hright : (n/4374)%81 ∈ ([66,72] : List ℕ)
  · exact h2 n hn hright
  have hb : (n/4374)%81 ∉ ([6,15,33,51,60,66,72] : List ℕ) := by
    rw [show ([6,15,33,51,60,66,72] : List ℕ) = [6,15,33,51,60] ++ [66,72] by rfl,
      List.mem_append]
    exact not_or_intro hleft hright
  let q : Fin 243 := ⟨(n/4374)%243, Nat.mod_lt _ (by decide)⟩
  let t := (n/4374)/243
  have hq : q.val%81 = (n/4374)%81 := by dsimp [q]; omega
  have hform : n = D*t+seed q.val := by dsimp [D,t,seed,q]; omega
  obtain ⟨k,hk⟩ := certified_descent q t (hq ▸ hb)
  exact ⟨k, by rwa [hform]⟩

end OMA.R_oeis_a370394_R1_H3_R1_H3_R1

