import OMAReductions.R_oeis_a399572_R2

/-! The coordinate boundary and all three diagonals of the norm equation
have small coordinates. Only positive, pairwise distinct triples remain. -/
namespace OMA.R_oeis_a399572_R2_H1_R1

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

private lemma small_projection (a : Fin 3) (b : Fin 4) (c : Fin 3) (k : Fin 6)
    (h : a.val ^ 3 + 2 * a.val ^ 2 * c.val + a.val * c.val ^ 2 + b.val ^ 3 + c.val ^ 3 = 1 + a.val * b.val ^ 2 + 3 * a.val * b.val * c.val + b.val * c.val ^ 2)
    (ht : 2 * (a.val ^ 2 + 2 * b.val * c.val) = k.val * (k.val + 1)) :
    a.val ^ 2 + 2 * b.val * c.val = 0 ∨
      a.val ^ 2 + 2 * b.val * c.val = 1 ∨ a.val ^ 2 + 2 * b.val * c.val = 3 := by
  have tab : ∀ (a : Fin 3) (b : Fin 4) (c : Fin 3) (k : Fin 6),
      a.val ^ 3 + 2 * a.val ^ 2 * c.val + a.val * c.val ^ 2 + b.val ^ 3 + c.val ^ 3 = 1 + a.val * b.val ^ 2 + 3 * a.val * b.val * c.val + b.val * c.val ^ 2 →
      2 * (a.val ^ 2 + 2 * b.val * c.val) = k.val * (k.val + 1) →
      a.val ^ 2 + 2 * b.val * c.val = 0 ∨
      a.val ^ 2 + 2 * b.val * c.val = 1 ∨ a.val ^ 2 + 2 * b.val * c.val = 3 := by
    decide +kernel
  exact tab a b c k h ht

def H1 : Prop :=
  ∀ a b c k : ℕ, 0 < a → 0 < b → 0 < c → a < b → a ≠ c → b ≠ c →
    a ^ 3 + 2 * a ^ 2 * c + a * c ^ 2 + b ^ 3 + c ^ 3 = 1 + a * b ^ 2 + 3 * a * b * c + b * c ^ 2 →
    2 * (a ^ 2 + 2 * b * c) = k * (k + 1) →
    a ^ 2 + 2 * b * c ∈ ({0, 1, 3, 21, 28, 351, 465, 1081} : Set ℕ)

def H2 : Prop :=
  ∀ a b c k : ℕ, 0 < a → 0 < b → 0 < c → b < a → a ≠ c → b ≠ c →
    a ^ 3 + 2 * a ^ 2 * c + a * c ^ 2 + b ^ 3 + c ^ 3 = 1 + a * b ^ 2 + 3 * a * b * c + b * c ^ 2 →
    2 * (a ^ 2 + 2 * b * c) = k * (k + 1) →
    a ^ 2 + 2 * b * c ∈ ({0, 1, 3, 21, 28, 351, 465, 1081} : Set ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a399572_R2.H1 := by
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
    have hk : k < 6 := by
      by_contra! hk
      have hl := Nat.mul_le_mul hk (show 7 ≤ k+1 by omega)
      have ha2 := Nat.mul_le_mul ha' ha'
      have hbc := Nat.mul_le_mul hb'' hc'
      nlinarith only [hl,ha2,hbc,ht]
    have hx := small_projection ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨k,hk⟩ h ht
    rcases hx with h0 | h1' | h3
    · simp [h0]
    · simp [h1']
    · simp [h3]
  · push_neg at hb
    obtain ⟨ha,hb,hc,hab,hac,hbc⟩ := hb
    rcases lt_or_gt_of_ne hab with hab | hba
    · exact h1 a b c k (by omega) (by omega) (by omega) hab hac hbc h ht
    · exact h2 a b c k (by omega) (by omega) (by omega) hba hac hbc h ht

end OMA.R_oeis_a399572_R2_H1_R1
