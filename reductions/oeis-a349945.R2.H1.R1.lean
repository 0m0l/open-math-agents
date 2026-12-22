import OMAReductions.R_oeis_a349945_R2

/-!
For a fixed odd integer, first find a representation. A prime of the form
`p = u² + 5v²` dividing its binary norm `5y² + w²` gives another representation
unless the coordinates lie on one of two rational lines. The second hypothesis
asks for multiplicity only when every such prime satisfies the slope restriction.
For example, the binary coordinates `(9,28)` and `(15,8)` share the norm
`1189 = 29 · 41` and give two representations of `x⁴ + 238` with `z = 1`.

The finite-count and integral-norm helpers are due to @Deldor14.
Uses: #1088001.
-/

namespace OMA.R_oeis_a349945_R2_H1_R1

open OMA.S_oeis_a349945
open OMA.R_oeis_a349945_R2 (cleared)

/-- Every odd integer admits a representation of the required form. -/
def H1 : Prop := ∀ n : ℕ, Odd n → ∃ x y z w : ℕ, P n x y z w

/-- Find a companion in the remaining case where every represented prime divisor
of the binary norm forces the original coordinates onto an exceptional line. -/
def H2 : Prop := ∀ n x y z w : ℕ, Odd n → P n x y z w →
    (∀ p u v : ℕ, p.Prime → 0 < u → 0 < v → p = u^2 + 5*v^2 →
      p ∣ 5*y^2 + w^2 → u*y = v*w ∨ u*w = 5*v*y) →
    ∃ x' y' z' w' : ℕ, P n x' y' z' w' ∧ (x',y',z',w') ≠ (x,y,z,w)

theorem finite_reps (n : ℕ) :
    Set.Finite {t : ℕ×ℕ×ℕ×ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
  let B := {j : ℕ | j < 5*n+1}
  have fin : B.Finite := Set.finite_lt_nat _
  apply (fin.prod (fin.prod (fin.prod fin))).subset
  rintro ⟨x,b,c,d⟩ rep
  have eq := (cleared n x b c d).mp rep
  change x < 5*n+1 ∧ b < 5*n+1 ∧ c < 5*n+1 ∧ d < 5*n+1
  have hx := Nat.le_self_pow (by decide : (4:ℕ)≠0) x
  have hb := Nat.le_self_pow (by decide : (2:ℕ)≠0) b
  have hc := Nat.le_self_pow (by decide : (4:ℕ)≠0) c
  have hd := Nat.le_self_pow (by decide : (2:ℕ)≠0) d
  omega

private theorem two {n : ℕ} {u v : ℕ×ℕ×ℕ×ℕ}
    (hu : P n u.1 u.2.1 u.2.2.1 u.2.2.2) (hv : P n v.1 v.2.1 v.2.2.1 v.2.2.2)
    (diff : u ≠ v) : 2 ≤ a n := (Set.one_lt_ncard (finite_reps n)).mpr ⟨u,hu,v,hv,diff⟩

private theorem integral_norm {u v : ℤ} {b d : ℕ}
    (h : 5*u^2+v^2 = 5*(b:ℤ)^2+(d:ℤ)^2) :
    5*u.natAbs^2+v.natAbs^2 = 5*b^2+d^2 := by
  exact_mod_cast (show 5*(u.natAbs:ℤ)^2+(v.natAbs:ℤ)^2=5*(b:ℤ)^2+(d:ℤ)^2 by
    simpa only [Int.natCast_natAbs,sq_abs] using h)

private theorem rotated {n x b c d : ℕ} (rep : P n x b c d) (u v : ℤ)
    (hn : 5*u^2+v^2=5*(b:ℤ)^2+(d:ℤ)^2) (diff : b ≠ u.natAbs ∨ d ≠ v.natAbs) : 2 ≤ a n := by
  have norm := integral_norm hn
  have equivalent := (cleared n x b c d).mp rep
  have rep2 := (cleared n x u.natAbs c v.natAbs).mpr (by omega)
  apply two (u:=(x,b,c,d)) (v:=(x,u.natAbs,c,v.natAbs)) rep rep2
  simp only [ne_eq,Prod.mk.injEq,true_and] at *
  tauto

/-- Dividing a binary norm by a prime of the form `u² + 5v²` and changing the
sign of one factor gives a second representation away from two explicit slopes. -/
private theorem norm_companion {p u v y w : ℤ} (hp : Prime p) (hu : 0 < u)
    (hv : 0 < v) (hy : 0 ≤ y) (hw : 0 ≤ w) (form : p = u^2+5*v^2)
    (hnv : ¬ p ∣ v) (hn : p ∣ 5*y^2+w^2)
    (off₁ : u*y ≠ v*w) (off₂ : u*w ≠ 5*v*y) :
    ∃ Y W : ℤ, 5*Y^2 + W^2 = 5*y^2 + w^2 ∧ Y^2 ≠ y^2 := by
  have pair : p ∣ (u*y+v*w)*(u*y-v*w) := by
    obtain ⟨k, hk⟩ := hn
    refine ⟨y^2 - v^2*k, ?_⟩
    calc
      (u*y+v*w)*(u*y-v*w) = p*y^2-v^2*(5*y^2+w^2) := by rw [form]; ring
      _ = p*(y^2-v^2*k) := by rw [hk]; ring
  obtain ⟨z, sign, hdiv⟩ : ∃ z : ℤ, (z = w ∨ z = -w) ∧ p ∣ u*y+v*z := by
    rcases hp.dvd_or_dvd pair with plus | minus
    · exact ⟨w, Or.inl rfl, plus⟩
    · exact ⟨-w, Or.inr rfl, by simpa only [mul_neg, ← sub_eq_add_neg] using minus⟩
  obtain ⟨c, hc⟩ := hdiv
  have prod : p ∣ v*(u*z-5*v*y) := by
    refine ⟨u*c-y, ?_⟩
    calc
      _ = u*(u*y+v*z)-p*y := by rw [form]; ring
      _ = p*(u*c-y) := by rw [hc]; ring
  obtain ⟨d, hd⟩ := (hp.dvd_or_dvd prod).resolve_left hnv
  have ry : y = u*c-v*d := by
    apply mul_left_cancel₀ hp.ne_zero
    calc
      p*y = u*(u*y+v*z)-v*(u*z-5*v*y) := by rw [form]; ring
      _ = p*(u*c-v*d) := by rw [hc, hd]; ring
  have rz : z = u*d+5*v*c := by
    apply mul_left_cancel₀ hp.ne_zero
    calc
      p*z = u*(u*z-5*v*y)+5*v*(u*y+v*z) := by rw [form]; ring
      _ = p*(u*d+5*v*c) := by rw [hc, hd]; ring
  have uy := mul_nonneg hu.le hy
  have vw := mul_nonneg hv.le hw
  have uw := mul_nonneg hu.le hw
  have vy := mul_nonneg hv.le hy
  have cpos : c ≠ 0 := by
    intro zero
    rw [zero, mul_zero] at hc
    rcases sign with h | h <;> rw [h] at hc
    · omega
    · rw [mul_neg] at hc
      omega
  have dpos : d ≠ 0 := by
    intro zero
    rw [zero, mul_zero] at hd
    rcases sign with h | h <;> rw [h] at hd
    · omega
    · rw [mul_neg] at hd
      have hneg : 0 ≤ 5*v*y := by positivity
      omega
  have zsq : z^2=w^2 := by
    rcases sign with h | h
    · rw [h]
    · rw [h]
      ring
  refine ⟨u*c+v*d, u*d-5*v*c, ?_, ?_⟩
  · rw [← zsq, ry, rz]
    ring
  · rw [ry]
    intro same
    have nonzero : 4*u*v*c*d ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hu.ne') hv.ne') cpos) dpos
    apply nonzero
    linear_combination same

/-- A split prime divisor of the binary quadratic component yields a
second natural representation by taking absolute values. -/
private theorem split_companion {n x y z w p u v : ℕ} (rep : P n x y z w)
    (hp : p.Prime) (hu : 0 < u) (hv : 0 < v) (form : p = u ^ 2 + 5 * v ^ 2)
    (dvdN : p ∣ 5 * y ^ 2 + w ^ 2) (huv : u * y ≠ v * w) (huw : u * w ≠ 5 * v * y) :
    2 ≤ a n := by
  have hvp : v < p := by
    have := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) v
    omega
  have hnv : ¬ (p : ℤ) ∣ (v : ℤ) :=
    fun h => (Nat.not_dvd_of_pos_of_lt hv hvp) (Int.natCast_dvd_natCast.mp h)
  obtain ⟨Y, W, hnorm, hdiff⟩ :=
    norm_companion (y := (y : ℤ)) (w := (w : ℤ)) (u := (u : ℤ)) (v := (v : ℤ))
      (Nat.prime_iff_prime_int.mp hp) (by exact_mod_cast hu) (by exact_mod_cast hv)
      (by positivity) (by positivity) (by exact_mod_cast form) hnv
      (by exact_mod_cast dvdN) (by exact_mod_cast huv) (by exact_mod_cast huw)
  apply rotated rep Y W hnorm (Or.inl ?_)
  intro heq
  apply hdiff
  rw [heq, Int.natCast_natAbs, sq_abs]

theorem main : H1 → H2 → OMA.R_oeis_a349945_R2.H1 := by
  intro exists_rep companions n odd
  obtain ⟨x, y, z, w, rep⟩ := exists_rep n odd
  by_cases exceptional : ∀ p u v : ℕ, p.Prime → 0 < u → 0 < v →
      p = u^2 + 5*v^2 → p ∣ 5*y^2 + w^2 → u*y = v*w ∨ u*w = 5*v*y
  · obtain ⟨x', y', z', w', rep', diff⟩ := companions n x y z w odd rep exceptional
    exact two (u := (x',y',z',w')) (v := (x,y,z,w)) rep' rep diff
  · push Not at exceptional
    obtain ⟨p, u, v, hp, hu, hv, form, div, off₁, off₂⟩ := exceptional
    exact split_companion rep hp hu hv form div off₁ off₂

end OMA.R_oeis_a349945_R2_H1_R1
