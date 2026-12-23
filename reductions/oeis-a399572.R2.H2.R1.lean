import OMAReductions.R_oeis_a399572_R2

/-! The coordinate boundary and all three diagonals of the norm equation
have small coordinates (the same bounds as in #326394). In the second
projection, the two equations jointly leave ten residue triples modulo 3. -/
namespace OMA.R_oeis_a399572_R2_H2_R1

private lemma small_cube {x : ℤ} (h : x ^ 3 ≤ 1) : x ≤ 1 := by
  by_contra! hx
  have hle := pow_le_pow_left₀ (show (0 : ℤ) ≤ 2 by decide) (show 2 ≤ x by omega) 3
  norm_num at hle
  omega

private lemma cubic_pair {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u ^ 3 + v ^ 3 = 1 + u * v ^ 2) : u ≤ 1 ∧ v ≤ 1 := by
  by_cases huv : u ≤ v
  · have h₁ := mul_nonneg (sub_nonneg.mpr huv) (sq_nonneg v)
    have hu₁ := small_cube (show u ^ 3 ≤ 1 by nlinarith only [h,h₁])
    refine ⟨hu₁, ?_⟩
    by_contra! hv₁
    have ht := mul_nonneg (show 0 ≤ v - u - 1 by omega) (sq_nonneg v)
    have hu₀ : 0 ≤ u ^ 3 := by positivity
    have hsq := pow_le_pow_left₀ (show (0 : ℤ) ≤ 2 by decide) (show 2 ≤ v by omega) 2
    nlinarith only [h,ht,hu₀,hsq]
  · have h₁ := mul_nonneg (show 0 ≤ u - v - 1 by omega)
      (mul_nonneg hu (show 0 ≤ u + v by omega))
    have huv₀ := mul_nonneg hu hv
    have hv₀ : 0 ≤ v ^ 3 := by positivity
    have hu₁ : u ≤ 1 := by
      by_contra! hu₂
      have hsq := pow_le_pow_left₀ (show (0 : ℤ) ≤ 2 by decide) (show 2 ≤ u by omega) 2
      nlinarith only [h,h₁,huv₀,hv₀,hsq]
    exact ⟨hu₁, by omega⟩

private lemma two_squares {u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u * (u - v) ^ 2 + v * (2 * u - v) ^ 2 = 1) :
    u ≤ 1 ∧ v ≤ 2 := by
  have h1 := mul_nonneg hu (sq_nonneg (u - v))
  have h2 := mul_nonneg hv (sq_nonneg (2*u - v))
  have hu₁ : u ≤ 1 := by
    by_contra! hu₂
    have he : u = v := by
      by_contra hne
      have ho : 1 ≤ (u-v)^2 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hsq := pow_le_pow_left₀ (show (0 : ℤ) ≤ 1 by decide) (show 1 ≤ v-u by omega) 2
          nlinarith only [hsq]
        · have hsq := pow_le_pow_left₀ (show (0 : ℤ) ≤ 1 by decide) (show 1 ≤ u-v by omega) 2
          nlinarith only [hsq]
      have hm := mul_le_mul_of_nonneg_left ho hu
      nlinarith only [hm,h2,h,hu₂]
    subst v
    have hc : u ^ 3 = 1 := by nlinarith only [h]
    exact (not_le_of_gt hu₂) (small_cube hc.le)
  refine ⟨hu₁, ?_⟩
  by_contra! hv₃
  have hsq := pow_le_pow_left₀ (show (0 : ℤ) ≤ 1 by decide) (show 1 ≤ v - 2*u by omega) 2
  have ho : 1 ≤ (2*u-v)^2 := by nlinarith only [hsq]
  have hm := mul_le_mul_of_nonneg_left ho hv
  nlinarith only [hm,h1,h,hv₃]

private lemma boundary {a b c : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a ^ 3 + 2 * a ^ 2 * c + a * c ^ 2 + b ^ 3 + c ^ 3 = 1 + a * b ^ 2 + 3 * a * b * c + b * c ^ 2)
    (hcase : a = 0 ∨ b = 0 ∨ c = 0 ∨ a = b ∨ a = c ∨ b = c) :
    a ≤ 2 ∧ b ≤ 3 ∧ c ≤ 2 := by
  rcases hcase with h0 | h0 | h0 | he | he | he
  · subst a
    obtain ⟨h₁,h₂⟩ := cubic_pair hb hc (by nlinarith only [h])
    omega
  · subst b
    have h₁ := mul_nonneg (sq_nonneg a) hc
    have h₂ := mul_nonneg ha (sq_nonneg c)
    have ha₀ : 0 ≤ a ^ 3 := by positivity
    have hc₀ : 0 ≤ c ^ 3 := by positivity
    have := small_cube (show a^3 ≤ 1 by nlinarith only [h,h₁,h₂,hc₀])
    have := small_cube (show c^3 ≤ 1 by nlinarith only [h,h₁,h₂,ha₀])
    omega
  · subst c
    obtain ⟨h₁,h₂⟩ := cubic_pair ha hb (by nlinarith only [h])
    omega
  · subst b
    obtain ⟨h₁,h₂⟩ := cubic_pair hc ha (by nlinarith only [h])
    omega
  · subst c
    by_cases hab : a ≤ b
    · obtain ⟨h₁,h₂⟩ := two_squares (show 0 ≤ b-a by omega) ha (by nlinarith only [h])
      omega
    · have h₁ := mul_nonneg (show 0 ≤ a-b by omega)
        (mul_nonneg (show 0 ≤ 2*a-b by omega) (show 0 ≤ 2*a+b by omega))
      have ha₁ := small_cube (show a^3 ≤ 1 by nlinarith only [h,h₁])
      omega
  · subst c
    obtain ⟨h₁,h₂⟩ := two_squares ha hb (by nlinarith only [h])
    omega

private lemma small_projection (a : Fin 3) (b : Fin 4) (c : Fin 3) (k : Fin 7)
    (h : a.val ^ 3 + 2 * a.val ^ 2 * c.val + a.val * c.val ^ 2 + b.val ^ 3 + c.val ^ 3 = 1 + a.val * b.val ^ 2 + 3 * a.val * b.val * c.val + b.val * c.val ^ 2)
    (ht : 2 * (b.val ^ 2 + 2 * a.val * c.val + c.val ^ 2) = k.val * (k.val + 1)) :
    b.val ^ 2 + 2 * a.val * c.val + c.val ^ 2 = 0 ∨
      b.val ^ 2 + 2 * a.val * c.val + c.val ^ 2 = 1 ∨ b.val ^ 2 + 2 * a.val * c.val + c.val ^ 2 = 21 := by
  have tab : ∀ (a : Fin 3) (b : Fin 4) (c : Fin 3) (k : Fin 7),
      a.val ^ 3 + 2 * a.val ^ 2 * c.val + a.val * c.val ^ 2 + b.val ^ 3 + c.val ^ 3 = 1 + a.val * b.val ^ 2 + 3 * a.val * b.val * c.val + b.val * c.val ^ 2 →
      2 * (b.val ^ 2 + 2 * a.val * c.val + c.val ^ 2) = k.val * (k.val + 1) →
      b.val ^ 2 + 2 * a.val * c.val + c.val ^ 2 = 0 ∨
      b.val ^ 2 + 2 * a.val * c.val + c.val ^ 2 = 1 ∨ b.val ^ 2 + 2 * a.val * c.val + c.val ^ 2 = 21 := by
    decide +kernel
  exact tab a b c k h ht

private lemma residue_table (a b c k : Fin 3)
    (hn : a.val ^ 3 + 2 * a.val ^ 2 * c.val + a.val * c.val ^ 2 + b.val ^ 3 + c.val ^ 3 ≡
      1 + a.val * b.val ^ 2 + 3 * a.val * b.val * c.val + b.val * c.val ^ 2 [MOD 3])
    (ht : 2 * (b.val ^ 2 + 2 * a.val * c.val + c.val ^ 2) ≡ k.val * (k.val + 1) [MOD 3]) :
    (a.val, b.val, c.val) ∈ ({(0,1,0), (1,0,0), (1,1,0), (2,1,0)} : Finset (ℕ × ℕ × ℕ)) ∨
    (a.val, b.val, c.val) ∈ ({(0,0,1), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,2)} : Finset (ℕ × ℕ × ℕ)) := by
  have tab : ∀ a b c k : Fin 3,
      a.val ^ 3 + 2 * a.val ^ 2 * c.val + a.val * c.val ^ 2 + b.val ^ 3 + c.val ^ 3 ≡
        1 + a.val * b.val ^ 2 + 3 * a.val * b.val * c.val + b.val * c.val ^ 2 [MOD 3] →
      2 * (b.val ^ 2 + 2 * a.val * c.val + c.val ^ 2) ≡ k.val * (k.val + 1) [MOD 3] →
      (((a.val = 0 ∧ b.val = 1 ∧ c.val = 0) ∨
        (a.val = 1 ∧ b.val = 0 ∧ c.val = 0) ∨
        (a.val = 1 ∧ b.val = 1 ∧ c.val = 0) ∨
        (a.val = 2 ∧ b.val = 1 ∧ c.val = 0)) ∨
       ((a.val = 0 ∧ b.val = 0 ∧ c.val = 1) ∨
        (a.val = 1 ∧ b.val = 1 ∧ c.val = 1) ∨
        (a.val = 1 ∧ b.val = 1 ∧ c.val = 2) ∨
        (a.val = 1 ∧ b.val = 2 ∧ c.val = 1) ∨
        (a.val = 1 ∧ b.val = 2 ∧ c.val = 2) ∨
        (a.val = 2 ∧ b.val = 0 ∧ c.val = 2))) := by
    simp only [Nat.ModEq]
    decide +kernel
  simpa only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] using tab a b c k hn ht


private lemma residues {a b c k : ℕ}
    (hn : a ^ 3 + 2 * a ^ 2 * c + a * c ^ 2 + b ^ 3 + c ^ 3 =
      1 + a * b ^ 2 + 3 * a * b * c + b * c ^ 2)
    (ht : 2 * (b ^ 2 + 2 * a * c + c ^ 2) = k * (k + 1)) :
    (a % 3, b % 3, c % 3) ∈ ({(0,1,0), (1,0,0), (1,1,0), (2,1,0)} : Finset (ℕ × ℕ × ℕ)) ∨
    (a % 3, b % 3, c % 3) ∈ ({(0,0,1), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,2)} : Finset (ℕ × ℕ × ℕ)) := by
  have ea := Nat.mod_modEq a 3
  have eb := Nat.mod_modEq b 3
  have ec := Nat.mod_modEq c 3
  have ek := Nat.mod_modEq k 3
  have e1 : 1 ≡ 1 [MOD 3] := Nat.ModEq.refl _
  have e2 : 2 ≡ 2 [MOD 3] := Nat.ModEq.refl _
  have e3 : 3 ≡ 3 [MOD 3] := Nat.ModEq.refl _
  have dL := (((((ea.pow 3).add ((e2.mul (ea.pow 2)).mul ec)).add (ea.mul (ec.pow 2))).add
    (eb.pow 3)).add (ec.pow 3))
  have dR := ((e1.add (ea.mul (eb.pow 2))).add (((e3.mul ea).mul eb).mul ec)).add
    (eb.mul (ec.pow 2))
  have tL := e2.mul (((eb.pow 2).add ((e2.mul ea).mul ec)).add (ec.pow 2))
  have tR := ek.mul (ek.add e1)
  rw [hn] at dL
  rw [ht] at tL
  exact residue_table ⟨a%3, by omega⟩ ⟨b%3, by omega⟩ ⟨c%3, by omega⟩ ⟨k%3, by omega⟩
    (dL.trans dR.symm) (tL.trans tR.symm)

def H1 : Prop :=
  ∀ a b c k : ℕ, 0 < a → 0 < b → 0 < c → a ≠ b → a ≠ c → b ≠ c →
    (a % 3, b % 3, c % 3) ∈ ({(0,1,0), (1,0,0), (1,1,0), (2,1,0)} : Finset (ℕ × ℕ × ℕ)) →
    a ^ 3 + 2 * a ^ 2 * c + a * c ^ 2 + b ^ 3 + c ^ 3 = 1 + a * b ^ 2 + 3 * a * b * c + b * c ^ 2 →
    2 * (b ^ 2 + 2 * a * c + c ^ 2) = k * (k + 1) →
    b ^ 2 + 2 * a * c + c ^ 2 ∈ ({0, 1, 3, 21, 28, 351, 465, 1081} : Set ℕ)

def H2 : Prop :=
  ∀ a b c k : ℕ, 0 < a → 0 < b → 0 < c → a ≠ b → a ≠ c → b ≠ c →
    (a % 3, b % 3, c % 3) ∈ ({(0,0,1), (1,1,1), (1,1,2), (1,2,1), (1,2,2), (2,0,2)} : Finset (ℕ × ℕ × ℕ)) →
    a ^ 3 + 2 * a ^ 2 * c + a * c ^ 2 + b ^ 3 + c ^ 3 = 1 + a * b ^ 2 + 3 * a * b * c + b * c ^ 2 →
    2 * (b ^ 2 + 2 * a * c + c ^ 2) = k * (k + 1) →
    b ^ 2 + 2 * a * c + c ^ 2 ∈ ({0, 1, 3, 21, 28, 351, 465, 1081} : Set ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a399572_R2.H2 := by
  intro h1 h2 a b c k h ht
  by_cases hb : a = 0 ∨ b = 0 ∨ c = 0 ∨ a = b ∨ a = c ∨ b = c
  · have hz : (a : ℤ) ^ 3 + 2 * (a : ℤ) ^ 2 * (c : ℤ) + (a : ℤ) * (c : ℤ) ^ 2 + (b : ℤ) ^ 3 + (c : ℤ) ^ 3 = 1 + (a : ℤ) * (b : ℤ) ^ 2 + 3 * (a : ℤ) * (b : ℤ) * (c : ℤ) + (b : ℤ) * (c : ℤ) ^ 2 := by
      exact_mod_cast h
    have hzb : (a : ℤ) = 0 ∨ (b : ℤ) = 0 ∨ (c : ℤ) = 0 ∨
        (a : ℤ) = b ∨ (a : ℤ) = c ∨ (b : ℤ) = c := by exact_mod_cast hb
    obtain ⟨ha,hb',hc⟩ := boundary (by positivity) (by positivity) (by positivity) hz hzb
    have ha' : a ≤ 2 := by exact_mod_cast ha
    have hb'' : b ≤ 3 := by exact_mod_cast hb'
    have hc' : c ≤ 2 := by exact_mod_cast hc
    have hk : k < 7 := by
      by_contra! hk
      have hl := Nat.mul_le_mul hk (show 8 ≤ k+1 by omega)
      have hb2 := Nat.mul_le_mul hb'' hb''
      have hc2 := Nat.mul_le_mul hc' hc'
      have hac := Nat.mul_le_mul ha' hc'
      nlinarith only [hl,hb2,hc2,hac,ht]
    have hx := small_projection ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨k,hk⟩ h ht
    rcases hx with h0 | h1' | h3
    · simp [h0]
    · simp [h1']
    · simp [h3]
  · push Not at hb
    obtain ⟨ha,hb,hc,hab,hac,hbc⟩ := hb
    rcases residues h ht with hr | hr
    · exact h1 a b c k (by omega) (by omega) (by omega) hab hac hbc hr h ht
    · exact h2 a b c k (by omega) (by omega) (by omega) hab hac hbc hr h ht

end OMA.R_oeis_a399572_R2_H2_R1
