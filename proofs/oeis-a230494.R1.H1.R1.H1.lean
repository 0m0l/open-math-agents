import OMAReductions.R_oeis_a230494_R1_H1_R1
import Mathlib

namespace A230494Quartic

theorem q4_sq_mod_odd (z : Nat) (h : z % 2 = 1) : z^2 % 4 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, z = 2*k+1 := ⟨z/2, by omega⟩
  have : (2*k+1)^2 = 4*(k*k+k) + 1 := by grind
  omega

theorem q4_sq_mod_even (z : Nat) (h : z % 2 = 0) : z^2 % 4 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, z = 2*k := ⟨z/2, by omega⟩
  have : (2*k)^2 = 4*(k*k) := by grind
  omega

theorem q4_sq_mod2 (z : Nat) : z^2 % 2 = z % 2 := by
  rcases Nat.mod_two_eq_zero_or_one z with h | h
  · have := q4_sq_mod_even z h; omega
  · have := q4_sq_mod_odd z h; omega

theorem q4_le_sq (a : Nat) (h : 0 < a) : a ≤ a^2 := by
  have : a^2 = a*a := Nat.pow_two a
  rw [this]; exact Nat.le_mul_of_pos_left a h

theorem q4_sq_pos (a : Nat) (h : 0 < a) : 0 < a^2 := Nat.pow_pos h

theorem q4_dsq (a : Nat) : a ∣ a^2 := ⟨a, Nat.pow_two a⟩

theorem q4_lt_of_sq_lt {a b : Nat} (h : a^2 < b^2) : a < b := by
  apply Nat.lt_of_not_le
  intro hle
  have := Nat.pow_le_pow_left hle 2
  omega

/-- coprime factors of a square are squares -/
theorem q4_sq_of_coprime {a b c : Nat} (h : Nat.gcd a b = 1) (e : a*b = c^2) :
    a = (Nat.gcd a c)^2 := by
  rw [← Nat.pow_gcd_pow, ← e, Nat.pow_two, Nat.gcd_mul_left, h, Nat.mul_one]

def q4_PT : Prop := ∀ a b c : Nat, Nat.gcd a b = 1 → a % 2 = 1 → 0 < b → a^2 + b^2 = c^2 →
  ∃ m n : Nat, a + n^2 = m^2 ∧ b = 2*m*n ∧ c = m^2 + n^2 ∧ Nat.gcd m n = 1 ∧ 0 < n ∧ n < m ∧
    (m + n) % 2 = 1

theorem q4_gcd_one_of_dvd {a b : Nat} (h : ∀ d, d ∣ a → d ∣ b → d ∣ 1) : Nat.gcd a b = 1 :=
  Nat.eq_one_of_dvd_one (h _ (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b))

theorem q4_dvd_one_of_cop {a b d : Nat} (h : Nat.gcd a b = 1) (ha : d ∣ a) (hb : d ∣ b) : d ∣ 1 := by
  rw [← h]; exact Nat.dvd_gcd ha hb

theorem q4_step (pt : q4_PT) (x y z : Nat) (hc : Nat.gcd x y = 1) (hy : 0 < y) (hz : 0 < z)
    (e : x^4 = y^4 + z^2) :
    ∃ x' y' z', x' < x ∧ Nat.gcd x' y' = 1 ∧ 0 < y' ∧ 0 < z' ∧ x'^4 = y'^4 + z'^2 := by
  have e4 : ∀ t : Nat, t^4 = (t^2)^2 := fun t => by grind
  have hx4 : Nat.Coprime (x^4) (y^2) := Nat.Coprime.pow 4 2 hc
  -- x odd
  have hxo : x % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rcases Nat.mod_two_eq_zero_or_one y with h' | h'
      · have : 2 ∣ Nat.gcd x y := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_of_mod_eq_zero h')
        rw [hc] at this; omega
      · have a1 := q4_sq_mod_even (x^2) (by rw [q4_sq_mod2]; exact h)
        have a2 := q4_sq_mod_odd (y^2) (by rw [q4_sq_mod2]; exact h')
        have a3 : z^2 % 4 = 0 ∨ z^2 % 4 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one z with h'' | h''
          · exact Or.inl (q4_sq_mod_even z h'')
          · exact Or.inr (q4_sq_mod_odd z h'')
        rw [e4, e4] at e
        omega
    · exact h
  have hx : 0 < x := by omega
  rcases Nat.mod_two_eq_zero_or_one y with hye | hyo
  · -- y even, z odd
    have hzo : z % 2 = 1 := by
      have a1 := q4_sq_mod2 (x^2); have a2 := q4_sq_mod2 x; have a3 := q4_sq_mod2 (y^2)
      have a4 := q4_sq_mod2 y; have a5 := q4_sq_mod2 z
      rw [e4, e4] at e
      omega
    have hg : Nat.gcd z (y^2) = 1 := by
      apply q4_gcd_one_of_dvd; intro d h1 h2
      have : d ∣ x^4 := by
        rw [e, e4]
        exact Nat.dvd_add (Nat.dvd_trans h2 (q4_dsq _))
          (Nat.dvd_trans h1 (q4_dsq _))
      exact q4_dvd_one_of_cop hx4 this h2
    obtain ⟨m, n, h1, h2, h3, h4, h5, h6, h7⟩ :=
      pt z (y^2) (x^2) hg hzo (q4_sq_pos y hy) (by rw [← e4, ← e4, e]; grind)
    obtain ⟨w, rfl⟩ : ∃ w, y = 2*w := ⟨y/2, by omega⟩
    have hmn : m*n = 2*w^2 := by grind
    have hm : 0 < m := by omega
    -- find q odd, p > 0, coprime, x^2 = q^4 + 4 p^4
    obtain ⟨p, q, hp, hqo, hpq, hxpq⟩ : ∃ p q : Nat, 0 < p ∧ q % 2 = 1 ∧ Nat.gcd q p = 1 ∧
        x^2 = q^4 + 4*p^4 := by
      rcases Nat.mod_two_eq_zero_or_one m with hme | hmo
      · obtain ⟨k, rfl⟩ : ∃ k, m = 2*k := ⟨m/2, by omega⟩
        have hkn : k*n = w^2 := by grind
        have hk : Nat.gcd k n = 1 := by
          apply q4_gcd_one_of_dvd; intro d d1 d2
          exact q4_dvd_one_of_cop h4 (Nat.dvd_trans d1 (Nat.dvd_mul_left k 2)) d2
        have sk := q4_sq_of_coprime hk hkn
        have sn := q4_sq_of_coprime (by rw [Nat.gcd_comm]; exact hk) (by rw [Nat.mul_comm]; exact hkn)
        refine ⟨Nat.gcd k w, Nat.gcd n w, ?_, ?_, ?_, ?_⟩
        · apply Nat.pos_of_ne_zero; intro h0; rw [h0] at sk; simp at sk; omega
        · have := q4_sq_mod2 (Nat.gcd n w); rw [← sn] at this; omega
        · apply q4_gcd_one_of_dvd; intro d d1 d2
          exact q4_dvd_one_of_cop hk (Nat.dvd_trans d2 (Nat.gcd_dvd_left _ _))
            (Nat.dvd_trans d1 (Nat.gcd_dvd_left _ _))
        · rw [h3]; rw [sk, sn] at *; grind
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2*k := ⟨n/2, by omega⟩
        have hkn : m*k = w^2 := by grind
        have hk : Nat.gcd m k = 1 := by
          apply q4_gcd_one_of_dvd; intro d d1 d2
          exact q4_dvd_one_of_cop h4 d1 (Nat.dvd_trans d2 (Nat.dvd_mul_left k 2))
        have sm := q4_sq_of_coprime hk hkn
        have sk := q4_sq_of_coprime (by rw [Nat.gcd_comm]; exact hk) (by rw [Nat.mul_comm]; exact hkn)
        refine ⟨Nat.gcd k w, Nat.gcd m w, ?_, ?_, ?_, ?_⟩
        · apply Nat.pos_of_ne_zero; intro h0; rw [h0] at sk; simp at sk; omega
        · have := q4_sq_mod2 (Nat.gcd m w); rw [← sm] at this; omega
        · apply q4_gcd_one_of_dvd; intro d d1 d2
          exact q4_dvd_one_of_cop hk (Nat.dvd_trans d1 (Nat.gcd_dvd_left _ _))
            (Nat.dvd_trans d2 (Nat.gcd_dvd_left _ _))
        · rw [h3]; rw [sk, sm] at *; grind
    -- second triple (q^2, 2 p^2, x)
    have hq2 : Nat.gcd (q^2) (2*p^2) = 1 := by
      have c1 : Nat.Coprime q 2 := by
        apply q4_gcd_one_of_dvd; intro d d1 d2
        have : d ≤ 2 := Nat.le_of_dvd (by decide) d2
        have : d ≠ 0 := by intro h0; rw [h0] at d2; omega
        rcases (show d = 1 ∨ d = 2 by omega) with h | h
        · exact h ▸ Nat.dvd_refl 1
        · rw [h] at d1; have := Nat.mod_eq_zero_of_dvd d1; omega
      have c2 : Nat.Coprime q (2*p^2) := Nat.Coprime.mul_right c1 (Nat.Coprime.pow_right 2 hpq)
      exact Nat.Coprime.pow_left 2 c2
    obtain ⟨r, t, g1, g2, g3, g4, g5, g6, _⟩ :=
      pt (q^2) (2*p^2) x hq2 (by rw [q4_sq_mod2]; exact hqo) (by have := q4_sq_pos p hp; omega)
        (by rw [hxpq]; grind)
    have hrt : r*t = p^2 := by grind
    have sr := q4_sq_of_coprime g4 hrt
    have st := q4_sq_of_coprime (by rw [Nat.gcd_comm]; exact g4) (by rw [Nat.mul_comm]; exact hrt)
    refine ⟨Nat.gcd r p, Nat.gcd t p, q, ?_, ?_, ?_, ?_, ?_⟩
    · have hr : 0 < r := by omega
      have a1 : Nat.gcd r p ≤ r := Nat.le_of_dvd hr (Nat.gcd_dvd_left r p)
      have a2 := q4_le_sq r hr
      have a3 := q4_sq_pos t g5
      omega
    · apply q4_gcd_one_of_dvd; intro d d1 d2
      exact q4_dvd_one_of_cop g4 (Nat.dvd_trans d1 (Nat.gcd_dvd_left r p))
        (Nat.dvd_trans d2 (Nat.gcd_dvd_left t p))
    · apply Nat.pos_of_ne_zero; intro h0; rw [h0] at st; simp at st; omega
    · omega
    · rw [e4, e4, ← sr, ← st]; omega
  · -- y odd, z even
    have hg : Nat.gcd (y^2) z = 1 := by
      apply q4_gcd_one_of_dvd; intro d h1 h2
      have : d ∣ x^4 := by
        rw [e, e4]
        exact Nat.dvd_add (Nat.dvd_trans h1 (q4_dsq _))
          (Nat.dvd_trans h2 (q4_dsq _))
      exact q4_dvd_one_of_cop hx4 this h1
    have hyo2 : (y^2) % 2 = 1 := by rw [q4_sq_mod2]; exact hyo
    obtain ⟨m, n, h1, h2, h3, h4, h5, h6, _⟩ :=
      pt (y^2) z (x^2) hg hyo2 hz (by rw [← e4, ← e4, e])
    refine ⟨m, n, x*y, ?_, h4, h5, Nat.mul_pos hx hy, ?_⟩
    · apply q4_lt_of_sq_lt; have := q4_sq_pos n h5; omega
    · grind

theorem q4_descent (pt : q4_PT) : ∀ N x y z, x < N → Nat.gcd x y = 1 → 0 < y → 0 < z →
    x^4 = y^4 + z^2 → False := by
  intro N
  induction N with
  | zero => intro x y z h; exact absurd h (Nat.not_lt_zero x)
  | succ N ih =>
    intro x y z hN hc hy hz e
    obtain ⟨x', y', z', h1, h2, h3, h4, h5⟩ := q4_step pt x y z hc hy hz e
    exact ih x' y' z' (by omega) h2 h3 h4 h5

theorem q4_main (pt : q4_PT) (x y : Nat) (hx : 1 < x) : x^4 + 1 ≠ 2*y^2 := by
  intro e
  have e4 : ∀ t : Nat, t^4 = (t^2)^2 := fun t => by grind
  have hxo : x % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have a1 := q4_sq_mod2 (x^2); have a2 := q4_sq_mod2 x
      rw [e4] at e; omega
    · exact h
  have hx4 : 16 ≤ x^4 := by
    have h2 : 2 ≤ x := hx
    have h3 : 2^4 ≤ x^4 := Nat.pow_le_pow_left h2 4
    have h16 : (2:Nat)^4 = 16 := by decide
    rw [h16] at h3
    exact h3
  obtain ⟨u, hu⟩ : ∃ u, x^4 = 2*u+1 := by
    have a1 := q4_sq_mod2 (x^2); have a2 := q4_sq_mod2 x
    rw [e4]; exact ⟨(x^2)^2/2, by rw [e4] at hx4; omega⟩
  have hy2 : y^2 = u + 1 := by omega
  have hc : Nat.gcd y x = 1 := by
    apply q4_gcd_one_of_dvd; intro d d1 d2
    have a1 : d ∣ 2*y^2 := Nat.dvd_trans d1 (Nat.dvd_trans (q4_dsq y) (Nat.dvd_mul_left _ 2))
    have a2 : d ∣ x^4 := Nat.dvd_trans d2 ⟨x^3, by grind⟩
    rw [← e] at a1
    exact (Nat.dvd_add_right a2).mp a1
  exact q4_descent pt _ y x u (Nat.lt_succ_self y) hc (by omega) (by omega)
    (by rw [hu, e4, hy2]; grind)

end A230494Quartic

namespace A230494QuarticBridge

theorem pt_holds : A230494Quartic.q4_PT := by
  intro a b c hab ha hb hc
  have hpt : PythagoreanTriple (a:ℤ) (b:ℤ) (c:ℤ) := by
    unfold PythagoreanTriple
    have h' : ((a^2 + b^2 : ℕ) : ℤ) = ((c^2 : ℕ) : ℤ) := by rw [hc]
    push_cast at h'
    linear_combination h'
  have hgcd : Int.gcd (a:ℤ) (b:ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]; exact hab
  have hodd : (a:ℤ) % 2 = 1 := by omega
  have hcpos : (0:ℤ) < c := by
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · have hb2 : 0 < b^2 := Nat.pow_pos hb
        have h0 : c^2 = 0 := by simp [h]
        omega
      · exact h
    exact_mod_cast hc0
  obtain ⟨m, n, h1, h2, h3, h4, h5, h6⟩ :=
    PythagoreanTriple.coprime_classification' hpt hgcd hodd hcpos
  have hb' : (0:ℤ) < b := by exact_mod_cast hb
  have ha1 : (1:ℤ) ≤ a := by omega
  have hn : 0 < n := by
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_nonneg h6 (neg_nonneg.mpr hcon)]
  have hmn : n < m := by
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_self_le_mul_self h6 hcon]
  lift m to ℕ using h6
  lift n to ℕ using hn.le
  refine ⟨m, n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1' : (a:ℤ) + (n:ℤ)^2 = (m:ℤ)^2 := by linarith [h1]
    exact_mod_cast h1'
  · exact_mod_cast h2
  · exact_mod_cast h3
  · rw [Int.gcd_natCast_natCast] at h4; exact h4
  · exact_mod_cast hn
  · exact_mod_cast hmn
  · omega

end A230494QuarticBridge

theorem OMA.solution : OMA.R_oeis_a230494_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a230494_R1_H1_R1.H1
  intro x y hx _
  exact A230494Quartic.q4_main A230494QuarticBridge.pt_holds x y (by omega)
