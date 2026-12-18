import OMAReductions.R_BealConjecture_beal_conjecture_R3_H1_R1

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
# Proof of `BealConjecture.beal_conjecture.R3.H1.R1.H1`

Derives pairwise coprimality via `Nat.coprime_self_add_right`, base bounds, exponent ordering,
and reduces both the parity partition and all mod-8 obstructions directly to `(a + b) % 2 = c % 2`
together with `a % 2 + b % 2 ≠ 0`.
-/

private lemma hsq {x : ℕ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  rw [Nat.pow_mod]
  rcases (by omega : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7) with h | h | h | h <;> rw [h]

private lemma hodd8 {x k : ℕ} (hx : x % 2 = 1) (hk : Odd k) : x ^ k % 8 = x % 8 := by
  obtain ⟨m, rfl⟩ := hk
  rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod (x ^ 2), hsq hx]; simp

private lemma hev8 {x k : ℕ} (hx : Even x) (hk : 3 ≤ k) : x ^ k % 8 = 0 :=
  Nat.mod_eq_zero_of_dvd ((pow_dvd_pow_of_dvd (even_iff_two_dvd.mp hx) 3).trans (pow_dvd_pow x hk))

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H1_R1.H1 := by
  intro a b c i j r ha hb hc hab hi hj hr hij heq
  have h3 : ∀ {k : ℕ}, k = 4 ∨ (k.Prime ∧ Odd k) → 3 ≤ k := by
    rintro k (rfl | ⟨p, m, hm⟩)
    · decide
    · have := p.two_le; omega
  have hi3 := h3 hi; have hj3 := h3 hj; have hr3 := h3 hr
  have hcop : ∀ {u v k l : ℕ}, 3 ≤ k → u.Coprime v → u ^ k + v ^ l = c ^ r → u.Coprime c :=
    fun {u v k l} hk huv h => by
      have h1 : (u ^ k).Coprime (c ^ r) :=
        h ▸ Nat.coprime_self_add_right.mpr ((huv.pow_left k).pow_right l)
      rwa [Nat.coprime_pow_left_iff (by omega : 0 < k),
        Nat.coprime_pow_right_iff (by omega : 0 < r)] at h1
  have hc2 : 2 ≤ c := by
    have := Nat.one_le_pow i a ha; have := Nat.one_le_pow j b hb
    by_contra h; rw [(by omega : c = 1), one_pow] at heq; omega
  have hmax : 2 ≤ max a b := by
    by_contra h
    rw [(by omega : a = 1), (by omega : b = 1), one_pow, one_pow] at heq
    have : 8 ≤ c ^ r :=
      (Nat.pow_le_pow_left hc2 3).trans (Nat.pow_le_pow_right (by omega) hr3)
    omega
  have hp2 : ∀ {x k : ℕ}, 3 ≤ k → x ^ k % 2 = x % 2 := fun {x k} hk => by
    rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h]
    · rw [zero_pow (by omega)]; rfl
    · rw [one_pow]; rfl
  have h2 : (a + b) % 2 = c % 2 := by
    have := congrArg (· % 2) heq
    rwa [Nat.add_mod, hp2 hi3, hp2 hj3, hp2 hr3, ← Nat.add_mod] at this
  have hab2 : a % 2 + b % 2 ≠ 0 := fun h => by
    have hg : 2 ∣ a.gcd b := Nat.dvd_gcd ⟨a / 2, by omega⟩ ⟨b / 2, by omega⟩
    rw [hab.gcd_eq_one] at hg; exact absurd hg (by decide)
  have h4 : ∀ {x : ℕ}, x % 2 = 1 → x ^ 4 % 8 = 1 := fun hx => by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Nat.pow_mod, hsq hx]
  refine ⟨⟨hcop hi3 hab heq, hcop hj3 hab.symm (by rw [add_comm]; exact heq)⟩,
    ⟨hc2, hmax⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro rfl; rcases hi with rfl | ⟨_, _⟩ <;> omega
  · rintro rfl; rcases hj with rfl | ⟨hp, _⟩
    · omega
    · exact ⟨hp, by omega⟩
  · simp only [Nat.even_iff, Nat.odd_iff]; omega
  · intro hce
    have := Nat.even_iff.mp hce; have h8c := hev8 hce hr3
    have ha1 : a % 2 = 1 := by omega
    have hb1 : b % 2 = 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl; rcases hj with rfl | ⟨_, ho⟩
      · omega
      · have := h4 ha1; have := hodd8 hb1 ho; omega
    · rintro rfl; rcases hi with rfl | ⟨_, ho⟩
      · omega
      · have := h4 hb1; have := hodd8 ha1 ho; omega
    · intro hio hjo
      have := hodd8 ha1 hio; have := hodd8 hb1 hjo
      exact Nat.dvd_of_mod_eq_zero (by omega)
  · rintro rfl
    refine ⟨fun hae ho => ?_, fun hbe ho => ?_⟩
    · have := Nat.even_iff.mp hae; have := hev8 hae hi3
      have := hodd8 (x := b) (by omega) ho; have := h4 (x := c) (by omega); omega
    · have := Nat.even_iff.mp hbe; have := hev8 hbe hj3
      have := hodd8 (x := a) (by omega) ho; have := h4 (x := c) (by omega); omega
