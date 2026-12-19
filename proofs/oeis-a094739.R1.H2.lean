import OMAReductions.R_oeis_a094739_R1

/-!
Prime-square lifting for the ternary sum of squares in OEIS A094739.
Reduction #177098 suggests an Euler–Rodrigues rotation. Permuting the
four squares makes its first diagonal entry a unit modulo p. Two sign
choices then suffice, after removing any common factors of p by descent.
-/

namespace ThreeSquareLift

private def PrimitiveRep (p k : ℕ) : Prop :=
  ∃ u v w : ℕ, u^2 + v^2 + w^2 = k ∧ ¬ (p ∣ u ∧ p ∣ v ∧ p ∣ w)

private lemma split_four {p : ℕ} (hp : p.Prime) :
    ∃ a b c d : ℕ, a^2 + b^2 + c^2 + d^2 = p ∧
      0 < a^2 + b^2 ∧ a^2 + b^2 < p := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares p
  have ns (t : ℕ) : t^2 ≠ p := fun e =>
    hp.prime.not_isSquare ⟨t, by simpa [sq] using e.symm⟩
  by_cases hpair : 0 < a^2 + b^2 ∧ a^2 + b^2 < p
  · exact ⟨a,b,c,d,h,hpair⟩
  · have := ns a
    have := ns b
    have := ns c
    have := ns d
    exact ⟨a,c,b,d,by omega,by omega,by omega⟩

private def first (a b c d x y z : ℤ) : ℤ :=
  (a^2+b^2-c^2-d^2)*x + 2*(b*c-a*d)*y + 2*(b*d+a*c)*z

private lemma rotate (a b c d x y z : ℤ) :
    ∃ v w : ℤ, (first a b c d x y z)^2 + v^2 + w^2 =
      (a^2+b^2+c^2+d^2)^2 * (x^2+y^2+z^2) := by
  refine ⟨2*(b*c+a*d)*x + (a^2-b^2+c^2-d^2)*y + 2*(c*d-a*b)*z,
    2*(b*d-a*c)*x + 2*(c*d+a*b)*y + (a^2-b^2-c^2+d^2)*z, ?_⟩
  unfold first
  ring

private lemma to_nat {p k : ℕ} {u v w : ℤ}
    (h : u^2+v^2+w^2 = (k : ℤ)) (hu : ¬ (p : ℤ) ∣ u) : PrimitiveRep p k := by
  refine ⟨u.natAbs,v.natAbs,w.natAbs,?_,fun hh =>
    hu (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hh.1))⟩
  exact_mod_cast (show (u.natAbs : ℤ)^2 + (v.natAbs : ℤ)^2 + (w.natAbs : ℤ)^2 = k by
    simpa only [Int.natCast_natAbs, sq_abs] using h)

private lemma lift_unit {p k x y z : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hx : ¬ p ∣ x) (hn : x^2+y^2+z^2 = k) : PrimitiveRep p (p^2*k) := by
  obtain ⟨a,b,c,d,hs,hpos,hlt⟩ := split_four hp
  have htwo : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < 2) (Int.natCast_dvd_natCast.mp h)
    have := hp.two_le
    omega
  have hz := Nat.prime_iff_prime_int.mp hp
  have hs' : (a : ℤ)^2+b^2+c^2+d^2 = p := by exact_mod_cast hs
  have hn' : (x : ℤ)^2+y^2+z^2 = k := by exact_mod_cast hn
  let A : ℤ := (a : ℤ)^2+b^2-c^2-d^2
  have hA : ¬ (p : ℤ) ∣ A := by
    intro h
    have he : 2*((a : ℤ)^2+b^2) = A+p := by dsimp [A]; linarith
    have hd : (p : ℤ) ∣ 2*((a : ℤ)^2+b^2) := he ▸ dvd_add h (dvd_refl _)
    have hnats : p ∣ a^2+b^2 := by exact_mod_cast (hz.dvd_mul.mp hd).resolve_left htwo
    exact (Nat.not_dvd_of_pos_of_lt hpos hlt) hnats
  have hsums : first a b c d x y z + first a b c d x (-y : ℤ) (-z : ℤ) = 2*A*x := by
    dsimp [first,A]
    ring
  by_cases hf : (p : ℤ) ∣ first a b c d x y z
  · have hg : ¬ (p : ℤ) ∣ first a b c d x (-y : ℤ) (-z : ℤ) := by
      intro hh
      have hprod := dvd_add hf hh
      rw [hsums] at hprod
      rcases hz.dvd_mul.mp hprod with h | h
      · exact ((hz.dvd_mul.mp h).elim htwo hA)
      · exact hx (Int.natCast_dvd_natCast.mp h)
    obtain ⟨v,w,he⟩ := rotate a b c d x (-y : ℤ) (-z : ℤ)
    apply to_nat (v := v) (w := w) _ hg
    simpa only [neg_sq, hs', hn', Nat.cast_mul, Nat.cast_pow] using he
  · obtain ⟨v,w,he⟩ := rotate a b c d x y z
    apply to_nat (v := v) (w := w) _ hf
    simpa only [hs', hn', Nat.cast_mul, Nat.cast_pow] using he

private lemma lift_rep {p k : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (h : PrimitiveRep p k) : PrimitiveRep p (p^2*k) := by
  obtain ⟨x,y,z,he,hu⟩ := h
  by_cases hx : p ∣ x
  · by_cases hy : p ∣ y
    · exact lift_unit hp ho (fun hz => hu ⟨hx,hy,hz⟩)
        (show z^2+x^2+y^2 = k by omega)
    · exact lift_unit hp ho hy (show y^2+x^2+z^2 = k by omega)
  · exact lift_unit hp ho hx he

private lemma lift_all {p : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (k x y z : ℕ) (hk : 0 < k) (hs : x^2+y^2+z^2 = k) : PrimitiveRep p (p^2*k) := by
  induction k using Nat.strong_induction_on generalizing x y z with
  | h k ih =>
    apply lift_rep hp ho
    by_cases hd : p ∣ x ∧ p ∣ y ∧ p ∣ z
    · obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,⟨c,rfl⟩⟩ := hd
      let m := a^2+b^2+c^2
      have hm : p^2*m = k := by simpa only [m, mul_add, mul_pow] using hs
      have hmpos : 0 < m := by
        by_contra! he
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm
        omega
      have hp2 : 1 < p^2 := one_lt_pow₀ hp.one_lt (by decide)
      have hmk : m < k := by nlinarith
      rw [← hm]
      exact ih m hmk a b c hmpos rfl
    · exact ⟨x,y,z,hs,hd⟩

end ThreeSquareLift

theorem OMA.solution : OMA.R_oeis_a094739_R1.H2 := by
  intro p k x y z hp ho hk hs
  exact ThreeSquareLift.lift_all hp ho k x y z hk hs
