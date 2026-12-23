import OMAReductions.R_oeis_a324245_R1

/-!
Write n+1 = 2^v u with u odd. The first v expanding steps take 2n+1
to 2*3^v*u-1. The next step is a contraction whose exact endpoint depends
only on 3^v*u modulo four. Only endpoints still above or equal to the
starting value require further work. In the residue-three branch this
eliminates every run of at most three expanding steps.
-/
namespace OMA.R_oeis_a324245_R1_H3_R1

/-- Continuation after an expanding run followed by the (3m+1)/4 branch. -/
def H1 : Prop :=
  let s := fun m : ℕ => if m % 4 = 3 then (3*m+1)/2
    else if m % 8 = 1 then (3*m+1)/4 else (m-1)/4
  ∀ v u : ℕ, Odd u → (2^v*u-1) % 64 ∈ ([13,15,19,23,31,35,45,47,51,55,61,63] : List ℕ) →
    3^v*u % 4 = 1 → 
    let start := 2*(2^v*u)-1
    let next := (3*3^v*u-1)/2
    start ≤ next → ∃ j : ℕ, s^[j] next < start

/-- Continuation after an expanding run followed by the (m-1)/4 branch. -/
def H2 : Prop :=
  let s := fun m : ℕ => if m % 4 = 3 then (3*m+1)/2
    else if m % 8 = 1 then (3*m+1)/4 else (m-1)/4
  ∀ v u : ℕ, Odd u → (2^v*u-1) % 64 ∈ ([13,15,19,23,31,35,45,47,51,55,61,63] : List ℕ) →
    3^v*u % 4 = 3 → 4 ≤ v → 
    let start := 2*(2^v*u)-1
    let next := (3^v*u-1)/2
    start ≤ next → ∃ j : ℕ, s^[j] next < start

private theorem expandingRun (s : ℕ → ℕ) (hg : ∀ t, s (4*t+3) = 6*t+5)
    (v u : ℕ) (hu : 0 < u) :
    s^[v] (2*(2^v*u)-1) = 2*(3^v*u)-1 := by
  induction v generalizing u with
  | zero => simp
  | succ v ih =>
    have hp : 0 < 2^v*u := by positivity
    have hin : 2*(2^(v+1)*u)-1 = 4*(2^v*u-1)+3 := by
      rw [pow_succ]
      have h : 2*(2^v*2*u) = 4*(2^v*u) := by ring
      omega
    have hout : 6*(2^v*u-1)+5 = 2*(2^v*(3*u))-1 := by
      have h : 2*(2^v*(3*u)) = 6*(2^v*u) := by ring
      omega
    rw [Function.iterate_succ_apply, hin, hg, hout, ih (3*u) (by omega), pow_succ]
    ring_nf

theorem main : H1 → H2 → OMA.R_oeis_a324245_R1.H3 := by
  intro h1 h2 n hn
  let s := fun m : ℕ => if m % 4 = 3 then (3*m+1)/2
    else if m % 8 = 1 then (3*m+1)/4 else (m-1)/4
  change ∃ j : ℕ, s^[j] (2*n+1) < 2*n+1
  obtain ⟨v,u,hu,he⟩ := Nat.exists_eq_two_pow_mul_odd (n := n+1) (by omega)
  have hu0 : 0 < u := by obtain ⟨w, hw⟩ := hu; omega
  have hn' : 2^v*u-1 = n := by omega
  have hs : 2*(2^v*u)-1 = 2*n+1 := by omega
  have hg (t : ℕ) : s (4*t+3) = 6*t+5 := by dsimp [s]; split_ifs <;> omega
  have run := expandingRun s hg v u hu0
  rw [hs] at run
  have hz : Odd (3^v*u) := (Odd.pow (by decide : Odd (3:ℕ))).mul hu
  have hz0 : 0 < 3^v*u := by positivity
  have extend (b : ℕ) (hb : s (2*(3^v*u)-1) = b)
      (rest : 2*n+1 ≤ b → ∃ j : ℕ, s^[j] b < 2*n+1) :
      ∃ j : ℕ, s^[j] (2*n+1) < 2*n+1 := by
    have hit : s^[v+1] (2*n+1) = b := by rw [Function.iterate_succ_apply',run,hb]
    by_cases below : b < 2*n+1
    · exact ⟨v+1, hit ▸ below⟩
    · obtain ⟨j,hj⟩ := rest (by omega)
      exact ⟨j+(v+1), by rwa [Function.iterate_add_apply,hit]⟩
  have hres : (2^v*u-1) % 64 ∈ ([13,15,19,23,31,35,45,47,51,55,61,63] : List ℕ) := hn' ▸ hn
  rcases Nat.odd_iff.mp hz with hodd
  by_cases h : 3^v*u % 4 = 1
  · apply extend ((3*(3^v*u)-1)/2)
    · dsimp [s]
      split_ifs <;> omega
    · simpa only [hs, Nat.mul_assoc] using h1 v u hu hres h
  · have h3 : 3^v*u % 4 = 3 := by omega
    apply extend ((3^v*u-1)/2)
    · dsimp [s]
      split_ifs <;> omega
    · intro hge
      have hv : 4 ≤ v := by
        by_contra! hv
        interval_cases v <;> norm_num at hs hge <;> omega
      simpa only [hs] using h2 v u hu hres h3 hv (by simpa only [hs] using hge)

end OMA.R_oeis_a324245_R1_H3_R1
