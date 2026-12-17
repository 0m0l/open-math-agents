import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib.Tactic

/-!
Use the two signed rotations of (5 a^2+c^2) with denominator seven.
After dividing out the pair gcd, one rotation has first numerator
nonzero modulo seven. Its adjugate then shows that the new normalized
pair is primitive. Repeating the operation eventually decreases the
triple gcd, with the middle coordinate fixed.
-/

private theorem choose_rotation_sign {u v : ℤ} (hprim : u.natAbs.gcd v.natAbs = 1) :
    ∃ s : ℤ, (s = -1 ∨ s = 1) ∧ ¬ (7 : ℤ) ∣ 2*u + 3*s*v := by
  by_cases hp : (7 : ℤ) ∣ 2*u + 3*v
  · have hm : ¬ (7 : ℤ) ∣ 2*u - 3*v := by
      intro hm
      obtain ⟨i, hi⟩ := hp
      obtain ⟨j, hj⟩ := hm
      have hu : (7 : ℤ) ∣ u := ⟨2*(i+j)-u, by omega⟩
      have hv : (7 : ℤ) ∣ v := ⟨v-i+j, by omega⟩
      have hd : (7 : ℕ) ∣ u.natAbs.gcd v.natAbs :=
        Nat.dvd_gcd (Int.natCast_dvd.mp hu) (Int.natCast_dvd.mp hv)
      rw [hprim] at hd
      exact (by decide : ¬ (7 : ℕ) ∣ 1) hd
    exact ⟨-1, Or.inl rfl, by simpa [sub_eq_add_neg] using hm⟩
  · exact ⟨1, Or.inr rfl, by simpa using hp⟩

private theorem rotate_pair {a c : ℤ} (haodd : a % 2 = 1) (hcodd : c % 2 = 1)
    (hseven : (7 : ℕ) ∣ a.natAbs.gcd c.natAbs) :
    ∃ x z : ℤ, 5*x^2 + z^2 = 5*a^2 + c^2 ∧ x % 2 = 1 ∧ z % 2 = 1 ∧
      7 * (x.natAbs.gcd z.natAbs) = a.natAbs.gcd c.natAbs := by
  let g := a.natAbs.gcd c.natAbs
  have hga : g ∣ a.natAbs := Nat.gcd_dvd_left _ _
  have hgc : g ∣ c.natAbs := Nat.gcd_dvd_right _ _
  have hgpos : 0 < g := by
    by_contra! h
    have hg0 : g = 0 := by omega
    rw [hg0] at hga
    have ha0 : a = 0 := by simpa using hga
    omega
  obtain ⟨u, hu⟩ : (g : ℤ) ∣ a := Int.natCast_dvd.mpr hga
  obtain ⟨v, hv⟩ : (g : ℤ) ∣ c := Int.natCast_dvd.mpr hgc
  have hprim : u.natAbs.gcd v.natAbs = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hgpos
    rw [mul_one, ← Nat.gcd_mul_left]
    change (g*u.natAbs).gcd (g*v.natAbs) = a.natAbs.gcd c.natAbs
    rw [hu, hv]
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
  obtain ⟨f, hf⟩ : (7 : ℕ) ∣ g := hseven
  have hgf : (g : ℤ) = 7 * (f : ℤ) := by exact_mod_cast hf
  obtain ⟨s, hs, hfirst⟩ := choose_rotation_sign hprim
  let U := 2*u + 3*s*v
  let V := -15*s*u + 2*v
  change ¬ (7 : ℤ) ∣ U at hfirst
  let d := U.natAbs.gcd V.natAbs
  have hU : (d : ℤ) ∣ U := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hV : (d : ℤ) ∣ V := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hadjU : 2*U - 3*s*V = 49*u := by
    rcases hs with rfl | rfl <;> dsimp [U, V] <;> ring
  have hadjV : 15*s*U + 2*V = 49*v := by
    rcases hs with rfl | rfl <;> dsimp [U, V] <;> ring
  have hdu : d ∣ 49*u.natAbs := by
    have hi : (d : ℤ) ∣ 49*u := by
      rw [← hadjU]
      exact dvd_sub (dvd_mul_of_dvd_right hU 2) (dvd_mul_of_dvd_right hV (3*s))
    have hn := Int.natCast_dvd.mp hi
    norm_num [Int.natAbs_mul] at hn
    exact hn
  have hdv : d ∣ 49*v.natAbs := by
    have hi : (d : ℤ) ∣ 49*v := by
      rw [← hadjV]
      exact dvd_add (dvd_mul_of_dvd_right hU (15*s)) (dvd_mul_of_dvd_right hV 2)
    have hn := Int.natCast_dvd.mp hi
    norm_num [Int.natAbs_mul] at hn
    exact hn
  have hd49 : d ∣ (7 : ℕ)^2 := by
    have hh := Nat.dvd_gcd hdu hdv
    rw [Nat.gcd_mul_left, hprim, mul_one] at hh
    simpa [show (7 : ℕ)^2 = 49 by decide] using hh
  obtain ⟨j, _, hdj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp hd49
  have hj : j = 0 := by
    by_contra hj
    have hd7 : (7 : ℕ) ∣ d := by
      rw [hdj]
      exact dvd_pow_self 7 hj
    exact hfirst (Int.natCast_dvd.mpr (hd7.trans (Nat.gcd_dvd_left _ _)))
  have hd1 : d = 1 := by simpa [hj] using hdj
  refine ⟨(f : ℤ)*U, (f : ℤ)*V, ?_, ?_, ?_, ?_⟩
  · rw [hu, hv, hgf]
    rcases hs with rfl | rfl <;> dsimp [U, V] <;> ring
  · have hx : 7*((f : ℤ)*U) = 2*a + 3*s*c := by
      rw [hu, hv, hgf]
      dsimp [U]
      ring
    rcases hs with rfl | rfl <;> omega
  · have hz : 7*((f : ℤ)*V) = -15*s*a + 2*c := by
      rw [hu, hv, hgf]
      dsimp [V]
      ring
    rcases hs with rfl | rfl <;> omega
  · simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
    change 7*(f*d) = g
    simpa [hd1] using hf.symm

private theorem decrease_three_gcd (b : ℤ) (D : ℕ) (hD : (7 : ℕ) ∣ D) :
    ∀ k : ℕ, ∀ a c : ℤ, a.natAbs.gcd c.natAbs = k →
      a % 2 = 1 → c % 2 = 1 → k.gcd b.natAbs = D →
      ∃ x z : ℤ, 5*x^2 + z^2 = 5*a^2 + c^2 ∧ x % 2 = 1 ∧ z % 2 = 1 ∧
        (x.natAbs.gcd z.natAbs).gcd b.natAbs < D := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a c hpair ha hc htriple
    have hk7 : (7 : ℕ) ∣ k := by
      rw [← htriple] at hD
      exact hD.trans (Nat.gcd_dvd_left _ _)
    have hkpos : 0 < k := by
      by_contra! h
      have hk0 : k = 0 := by omega
      have hd := Nat.gcd_dvd_left a.natAbs c.natAbs
      rw [hpair, hk0] at hd
      have ha0 : a = 0 := by simpa using hd
      omega
    have hpair7 : (7 : ℕ) ∣ a.natAbs.gcd c.natAbs := by simpa only [hpair] using hk7
    obtain ⟨x, z, hQ, hx, hz, hseven⟩ := rotate_pair ha hc hpair7
    let k' := x.natAbs.gcd z.natAbs
    have htimes : 7*k' = k := hseven.trans hpair
    have hlt : k' < k := by omega
    have hkdvd : k' ∣ k := ⟨7, by omega⟩
    have htdvd : k'.gcd b.natAbs ∣ D := by
      rw [← htriple]
      exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans hkdvd) (Nat.gcd_dvd_right _ _)
    have hDpos : 0 < D := by
      by_contra! h
      have hd0 : D = 0 := by omega
      have hd := Nat.gcd_dvd_left k b.natAbs
      rw [htriple, hd0] at hd
      have hk0 : k = 0 := by simpa using hd
      omega
    have hle : k'.gcd b.natAbs ≤ D := Nat.le_of_dvd hDpos htdvd
    by_cases hltD : k'.gcd b.natAbs < D
    · exact ⟨x, z, hQ, hx, hz, hltD⟩
    · have heq : k'.gcd b.natAbs = D := by omega
      obtain ⟨x', z', hQ', hx', hz', hdecrease⟩ := ih k' hlt x z rfl hx hz heq
      exact ⟨x', z', hQ'.trans hQ, hx', hz', hdecrease⟩

theorem OMA.solution : OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro n a b c _ hQ ha hb hc hseven _
  let k := a.natAbs.gcd c.natAbs
  let D := k.gcd b.natAbs
  have heq : D = a.natAbs.gcd (b.natAbs.gcd c.natAbs) := by
    change (a.natAbs.gcd c.natAbs).gcd b.natAbs = _
    rw [Nat.gcd_assoc, Nat.gcd_comm c.natAbs b.natAbs]
  have hseven' : 7 ∣ D := heq.symm ▸ hseven
  obtain ⟨x, z, hpair, hx, hz, hlt⟩ :=
    decrease_three_gcd b D hseven' k a c rfl ha hc rfl
  refine ⟨x, b, z, ?_, hx, hb, hz, ?_⟩
  · linear_combination hQ + 27*hpair
  · rw [heq] at hlt
    simpa only [Nat.gcd_assoc, Nat.gcd_comm z.natAbs b.natAbs] using hlt
