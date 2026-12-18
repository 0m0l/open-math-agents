import OMAReductions.R_OeisA64313_conjecture_R2

/-!
# Single candidate for the negative modular window

A least approximation denominator makes the fraction primitive.
The width of the window is below one, so the only candidate is the
ceiling of its lower endpoint. Every divisor of the modulus must
pass the Jacobi test for the resulting square congruence. Separate
the unit-residue and nonunit-residue cases.

Credit: @pRizz.
-/

namespace PolygonWindow

/-- A least denominator satisfying a positive approximation tolerance is primitive. -/
theorem least_denominator_coprime {α ε : ℝ} {q : ℕ} {a : ℤ}
    (hq : 0 < q) (ha : 0 < a)
    (h : |(q:ℝ)*α-(a:ℝ)| ≤ ε)
    (hmin : ∀ s : ℕ, 0 < s → s < q → ε < |(s:ℝ)*α-(round ((s:ℝ)*α):ℝ)|) :
    q.Coprime a.toNat := by
  by_contra hcop
  let g := q.gcd a.toNat
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hq
  have hg2 : 1 < g := by
    have hne : g ≠ 1 := hcop
    omega
  have hgd : g ∣ q := Nat.gcd_dvd_left _ _
  let s := q/g
  let b := a.toNat/g
  have hsq : g*s=q := Nat.mul_div_cancel' hgd
  have hba : g*b=a.toNat := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hs : 0 < s := Nat.div_pos (Nat.le_of_dvd hq hgd) hg
  have hlt : s < q := Nat.div_lt_self hq hg2
  have hs' : (g:ℝ)*(s:ℝ)=q := by exact_mod_cast hsq
  have hb' : (g:ℝ)*(b:ℝ)=(a:ℝ) := by
    have ha' : ((a.toNat:ℕ):ℤ)=a := Int.toNat_of_nonneg ha.le
    exact_mod_cast (show ((g*b:ℕ):ℤ)=a by rw [hba,ha'])
  have hgR : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have hmul : |(s:ℝ)*α-(b:ℝ)| * (g:ℝ)=|(q:ℝ)*α-(a:ℝ)| := by
    rw [←abs_of_nonneg (show (0:ℝ) ≤ (g:ℝ) by positivity),←abs_mul]
    congr 1
    linear_combination α*hs' - hb'
  have hle : |(s:ℝ)*α-(b:ℝ)| ≤ |(q:ℝ)*α-(a:ℝ)| := by
    rw [←hmul]
    exact le_mul_of_one_le_right (abs_nonneg _) hgR
  have hround : |(s:ℝ)*α-(round ((s:ℝ)*α):ℝ)| ≤ |(s:ℝ)*α-(b:ℝ)| := by
    simpa only [Int.cast_natCast] using round_le ((s:ℝ)*α) (b:ℤ)
  exact (not_le_of_gt (hmin s hs hlt)) (hround.trans (hle.trans h))

theorem window_width {N q : ℝ} (hN : 25 ≤ N) (hq : q ≤ 2*N) :
    181*q/(1000*N) + (N+4)/(2*N+1) < 1 := by
  have hN0 : 0 < N := by linarith
  have hD : 181*q/(1000*N) ≤ (181:ℝ)/500 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hE : (N+4)/(2*N+1) ≤ (29:ℝ)/51 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  linarith

/-- The entire negative window contains at most one integer. -/
theorem window_integer_eq_ceil {N q R : ℝ} (hN : 25 ≤ N) (hq : q ≤ 2*N) {w : ℤ}
    (hw₁ : R ≤ (w:ℝ)) (hw₂ : (w:ℝ) < R+181*q/(1000*N)+(N+4)/(2*N+1)) :
    w = ⌈R⌉ := by
  apply le_antisymm _ (Int.ceil_le.mpr hw₁)
  by_contra! hgt
  have hle : ⌈R⌉ + 1 ≤ w := by omega
  have hle' : (⌈R⌉:ℝ)+1 ≤ (w:ℝ) := by exact_mod_cast hle
  linarith [Int.le_ceil R,window_width hN hq]

/-- If the ceiling is above the half-integer, entry to the window gives
an explicit strict upper bound on the stage size. -/
theorem window_size_cap {N q R : ℝ} (hN : 0 < N) {w : ℤ}
    (hw : (w:ℝ) < R+181*q/(1000*N)+(N+4)/(2*N+1)) :
    ((w:ℝ)-R-1/2)*N < 181*q/1000+7/4 := by
  have hden : 0 < 2*N+1 := by positivity
  have hE : (N+4)/(2*N+1)*N < N/2+7/4 := by
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  have hD : 181*q/(1000*N)*N = 181*q/1000 := by
    field_simp
  have hmul := mul_lt_mul_of_pos_right hw hN
  linarith

end PolygonWindow

namespace OMA.R_OeisA64313_conjecture_R2_H2_R1

open PolygonWindow

private theorem congruence_jacobi_nonneg {a w : ℤ} {q n : ℕ}
    (hm : w ≡ a*(n:ℤ)^2 [ZMOD q]) {d : ℕ} (hd : d ∣ q) :
    0 ≤ jacobiSym (a*w) d := by
  have hi : (d:ℤ) ∣ (q:ℤ) := by exact_mod_cast hd
  have he : a*w ≡ (a*(n:ℤ))^2 [ZMOD d] := by
    have hb := (hm.of_dvd hi).mul_left a
    convert hb using 1
    ring
  rw [jacobiSym.mod_left' he, jacobiSym.pow_left]
  exact sq_nonneg _

/-- Unit-residue case after discarding every negative Jacobi witness. -/
def H1 : Prop :=
  ∀ n q : ℕ, 5 ≤ n → 0 < q → q ≤ 2*n^2 →
    let α : ℝ := 1/(4*Real.pi)
    let N : ℝ := (n:ℝ)^2
    let a : ℤ := round ((q:ℝ)*α)
    let ε : ℝ := 1/(2*N+1)
    |(q:ℝ)*α-(a:ℝ)| ≤ ε →
    (∀ s : ℕ, 0 < s → s < q → ε < |(s:ℝ)*α-(round ((s:ℝ)*α):ℝ)|) →
    0 < a → (q:ℝ)*α-(a:ℝ) < 0 → q.Coprime a.toNat →
    let R : ℝ := (q:ℝ)^2/(48*(a:ℝ))
    let w : ℤ := ⌈R⌉
    (w:ℝ) < R+181*(q:ℝ)/(1000*N)+(N+4)/(2*N+1) →
    (∀ d : ℕ, d ∣ q → 0 ≤ jacobiSym (a*w) d) →
    q.Coprime w.natAbs → ¬ w ≡ a*(n:ℤ)^2 [ZMOD q]

/-- Nonunit-residue case after discarding every negative Jacobi witness. -/
def H2 : Prop :=
  ∀ n q : ℕ, 5 ≤ n → 0 < q → q ≤ 2*n^2 →
    let α : ℝ := 1/(4*Real.pi)
    let N : ℝ := (n:ℝ)^2
    let a : ℤ := round ((q:ℝ)*α)
    let ε : ℝ := 1/(2*N+1)
    |(q:ℝ)*α-(a:ℝ)| ≤ ε →
    (∀ s : ℕ, 0 < s → s < q → ε < |(s:ℝ)*α-(round ((s:ℝ)*α):ℝ)|) →
    0 < a → (q:ℝ)*α-(a:ℝ) < 0 → q.Coprime a.toNat →
    let R : ℝ := (q:ℝ)^2/(48*(a:ℝ))
    let w : ℤ := ⌈R⌉
    (w:ℝ) < R+181*(q:ℝ)/(1000*N)+(N+4)/(2*N+1) →
    (∀ d : ℕ, d ∣ q → 0 ≤ jacobiSym (a*w) d) →
    ¬q.Coprime w.natAbs → ¬ w ≡ a*(n:ℤ)^2 [ZMOD q]

theorem main : H1 → H2 → OMA.R_OeisA64313_conjecture_R2.H2 := by
  intro h₁ h₂ n q hn hq hbound
  dsimp only
  intro herror hmin ha hneg w hw hgap
  let α : ℝ := 1/(4*Real.pi)
  let a : ℤ := round ((q:ℝ)*α)
  let R : ℝ := (q:ℝ)^2/(48*(a:ℝ))
  have hc := least_denominator_coprime hq ha herror hmin
  have hnR : 5 ≤ (n:ℝ) := by exact_mod_cast hn
  have hN : 25 ≤ (n:ℝ)^2 := by nlinarith
  have hqR : (q:ℝ) ≤ 2*(n:ℝ)^2 := by exact_mod_cast hbound
  have hceil : w=⌈R⌉ := window_integer_eq_ceil hN hqR hgap.1 hgap.2
  subst w
  have hj (d : ℕ) (hd : d ∣ q) : 0 ≤ jacobiSym (a*⌈R⌉) d :=
    congruence_jacobi_nonneg hw hd
  by_cases hunit : q.Coprime (⌈R⌉:ℤ).natAbs
  · exact h₁ n q hn hq hbound herror hmin ha hneg hc hgap.2 hj hunit hw
  · exact h₂ n q hn hq hbound herror hmin ha hneg hc hgap.2 hj hunit hw

end OMA.R_OeisA64313_conjecture_R2_H2_R1
