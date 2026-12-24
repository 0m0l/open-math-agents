import OMAReductions.R_oeis_a261304_R1

/-!
The first crossing of 2a = 4n+3. We monitor the defect 2a−(4n+3) only
immediately after a restart or a nonunit step. It suffices to keep this
odd number at least −1. The step which first breaks this bound must be a
strictly partial jump on one of three rays. The initial jump at n=22
actually lies on the negative ray, hence the cut at the zero n=62.

Credit to @alinamuliak (PR #193217) for the phase lemmas used below,
and to M. F. Hasler's OEIS note on Rowland–Cloître sequences for the
accelerated calculation of the early jumps.
-/
namespace OMA.R_oeis_a261304_R1_H1_R1
open OMA.S_oeis_a261304 (a)
open OMA.R_oeis_a261304_R1

/-- The negative ray for strictly partial jumps. -/
def H1 : Prop := ∀ n : ℕ, 63 ≤ n →
  let g := (a n).gcd (4*n+3)
  1 < g → g < a n → 4*n+3+g ≠ 2*a n

/-- The two positive rays. Even here only candidates with no small divisor matter. -/
def H2 : Prop := ∀ n t : ℕ, 63 ≤ n → (t = 1 ∨ t = 5) →
  let g := (a n).gcd (4*n+3)
  1 < g → g < a n →
  (∀ q : ℕ, 2 ≤ q → q ∣ 4*a n + (4*n+3) → t*g + 5 ≤ 6*q) →
  4*n+3 ≠ 2*a n + t*g

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem initial : (∀ n : Fin 63, 1 < a n → ¬a n ∣ 4*(n:ℕ)+3) ∧ a 62 = 0 := by
  decide +kernel

/-- The gap leading into a full jump would be bounded by the cofactor
of a in the candidate, as well as by a itself. -/
private theorem partial_jump (n j : ℕ) (hn : 63 ≤ n) (ha : 1 < a n)
    (he : 4*n+3 ≤ 2*a n+6*j+1) (hj : j < a n)
    (gap : ∀ q : ℕ, 2 ≤ q → q ∣ 4*a n+(4*n+3) → j < q) :
    ¬a n ∣ 4*n+3 := by
  rintro ⟨l, hl⟩
  have hlt := remainder_lt n (by omega)
  have h₁ : 3 ≤ l := by
    by_contra! h
    interval_cases l <;> omega
  have h₂ : l < 8 := by
    by_contra! h
    have := Nat.mul_le_mul_left (a n) h
    omega
  have h₃ := gap (4+l) (by omega) ⟨a n, by rw [hl]; ring⟩
  have := Nat.mul_le_mul_left (a n) h₁
  omega

/-- At ratio +3 the gap is exactly two. The previous event would have
to subtract seven, but both its arguments are multiples of three. -/
private theorem exclude_three (n k : ℕ) (hk : 62 ≤ k) (hkn : k < n)
    (kind : a k = 0 ∨ (0 < a k ∧ 1 < (a k).gcd (4*k+3)))
    (start : a (k+1) = a n+(n-(k+1))) (prev : 4*(k+1)+3 ≤ 2*a (k+1)+1)
    (gap : ∀ q : ℕ, 2 ≤ q → q ∣ 4*a n+(4*n+3) → n-(k+1) < q)
    (g : ℕ) (hg : 3 ≤ g) (hd : g ∣ a n) (hx : 4*n+3 = 2*a n+3*g) : False := by
  have hgap := gap 3 (by decide) (by omega)
  have h3 : g = 3 := by omega
  subst g
  rcases kind with hz | ⟨hp,hu⟩
  · have := restart k (by omega) hz
    omega
  set h := (a k).gcd (4*k+3) with hh
  have hs := step k (by omega) hp
  rw [← hh] at hs
  have hl : h ≤ a k := Nat.gcd_le_left _ hp
  have ha : h ∣ a k := Nat.gcd_dvd_left _ _
  have hb : h ∣ 4*k+3 := Nat.gcd_dvd_right _ _
  have hd7 : h ∣ 7 := by
    have := Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.dvd_sub ha (dvd_refl h)) 2) hb
    rwa [show 2*(a k-h)-(4*k+3) = 7 by omega] at this
  have h7 : h = 7 := ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hd7).resolve_left (by omega)
  have : 3 ∣ h := Nat.dvd_gcd (by omega : 3 ∣ a k) (by omega : 3 ∣ 4*k+3)
  omega

/-- The defect divided by g is odd, and the gap bounds it on one side. -/
private theorem rays (n x g : ℕ) (hg : 3 ≤ g) (hga : g ∣ x) (hgn : g ∣ 4*n+3)
    (lo : 2*x < 4*n+3+2*g+3) (hi : 4*n+3 ≤ 2*x+6*(g-1)+1) :
    4*n+3+g = 2*x ∨ 4*n+3 = 2*x+g ∨ 4*n+3 = 2*x+3*g ∨ 4*n+3 = 2*x+5*g := by
  obtain ⟨m,hm⟩ := Nat.dvd_sub (dvd_add hgn (dvd_mul_left g 3)) (dvd_mul_of_dvd_right hga 2)
  have hm' : m < 9 := by
    by_contra! h
    have := Nat.mul_le_mul_left g h
    omega
  interval_cases m <;> omega

private theorem after_jump (h₁ : OMA.R_oeis_a261304_R1_H1_R1.H1)
    (h₂ : OMA.R_oeis_a261304_R1_H1_R1.H2) (n : ℕ) (hn : 63 ≤ n)
    (ha : 0 < a n) (hj : 1 < (a n).gcd (4*n+3)) :
    0 < a (n+1) ∧ 4*(n+1)+3 ≤ 2*a (n+1)+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases unit_stretch n (by omega) ha with ⟨k,hk,hkn,kind,start,_,units⟩ | h
    · have hk' : 62 ≤ k := by
        by_contra! h
        have := (units 62 h (by omega)).1
        have := initial.2
        omega
      have prev : 4*(k+1)+3 ≤ 2*a (k+1)+1 := by
        rcases kind with hz | ⟨hp,hj'⟩
        · have := restart k hk hz
          omega
        · have hne : k ≠ 62 := by rintro rfl; exact (ne_of_gt hp) initial.2
          exact (ih k hkn (by omega) hp hj').2
      have gap : ∀ q : ℕ, 2 ≤ q → q ∣ 4*a n+(4*n+3) → n-(k+1) < q := by
        intro q hq hd
        have := gap_before n k q hkn hq hd start units
        omega
      have hs := step n (by omega) ha
      have hg := jump_ge_three n hj
      set g := (a n).gcd (4*n+3) with hgdef
      have hga : g ∣ a n := Nat.gcd_dvd_left _ _
      have hgn : g ∣ 4*n+3 := Nat.gcd_dvd_right _ _
      have hgap := gap g (by omega) (gcd_dvd_candidate (a n) n)
      have hle : g ≤ a n := Nat.gcd_le_left _ ha
      have hlt : g < a n := by
        by_contra! h
        rw [show g = a n by omega] at hgn
        exact partial_jump n (n-(k+1)) hn (by omega) (by omega) (by omega) gap hgn
      refine ⟨by omega, ?_⟩
      by_contra! hc
      have xpos (t : ℕ) (ht : t=1 ∨ t=5) (he : 4*n+3 = 2*a n+t*g) : False := by
        apply h₂ n t hn ht hj hlt _ he
        intro q hq hd
        have := gap q hq hd
        change t*g+5 ≤ 6*q
        omega
      rcases rays n (a n) g hg hga hgn (by omega) (by omega) with h | h | h | h
      · exact h₁ n hn hj hlt h
      · exact xpos 1 (by simp) (by omega)
      · exact exclude_three n k hk' hkn kind start prev gap g hg hga h
      · exact xpos 5 (by simp) h
    · omega

theorem main : H1 → H2 → OMA.R_oeis_a261304_R1.H1 := by
  intro h₁ h₂ n hn ha hd
  by_cases h : n < 63
  · exact initial.1 ⟨n,h⟩ ha hd
  have hj := Nat.gcd_eq_left hd
  have hp := (after_jump h₁ h₂ n (by omega) (by omega) (by omega)).1
  have := step n hn (by omega)
  omega

end OMA.R_oeis_a261304_R1_H1_R1
