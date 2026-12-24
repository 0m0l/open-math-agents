import OMAReductions.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R1_H2_R1

/-!
Four period certificates enlarge the covered families of Sierpiński coefficients
divisible by three. The moduli for periods 360 and 720 are both prime to fifteen,
so these families also include coefficients divisible by fifteen. A common
divisor in a seed certificate transfers to every rotation of that seed.
-/

namespace OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R1_H2_R1_H1_R1

open Erdos1113

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1113.erdos_1113.variants.filaseta_finch_kozek.R1.H2.R1.lean
private theorem period_reduction {M d : ℕ} (hper : 2 ^ d ≡ 1 [MOD M]) (n : ℕ) :
    2 ^ n ≡ 2 ^ (n % d) [MOD M] := by
  have hpow : (2 : ℕ) ^ n = (2 ^ d) ^ (n / d) * 2 ^ (n % d) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [hpow]
  have h := hper.pow (n / d)
  simpa only [one_pow, one_mul] using h.mul_right ((2 : ℕ) ^ (n % d))

private theorem period_of_rotation {k c j M d : ℕ} (hd : 0 < d)
    (hdiv : M ∣ 2 ^ d - 1) (hper : 2 ^ d ≡ 1 [MOD M])
    (hcert : ∀ t < d, 1 < Nat.gcd M (c * 2 ^ t + 1))
    (hk : k ≡ c * 2 ^ j [MOD M]) :
    ∃ d : ℕ, 0 < d ∧ ∀ r < d, 1 < Nat.gcd (2 ^ d - 1) (k * 2 ^ r + 1) := by
  refine ⟨d, hd, fun r _ => ?_⟩
  let t := (r + j) % d
  let g := Nat.gcd M (c * 2 ^ t + 1)
  have hg : 1 < g := hcert t (Nat.mod_lt _ hd)
  have hgM : g ∣ M := Nat.gcd_dvd_left _ _
  have hgSeed : g ∣ c * 2 ^ t + 1 := Nat.gcd_dvd_right _ _
  have hs := (hk.mul_right ((2 : ℕ) ^ r)).add_right 1
  rw [show (c * 2 ^ j) * 2 ^ r + 1 = c * 2 ^ (r + j) + 1 by rw [pow_add]; ring] at hs
  have hred := ((period_reduction hper (r + j)).mul_left c).add_right 1
  have hgTerm : g ∣ k * 2 ^ r + 1 := (Nat.ModEq.dvd_iff (hs.trans hred) hgM).mpr hgSeed
  have hpos : 0 < Nat.gcd (2 ^ d - 1) (k * 2 ^ r + 1) :=
    Nat.gcd_pos_of_pos_right _ (by omega)
  exact hg.trans_le (Nat.le_of_dvd hpos (Nat.dvd_gcd (hgM.trans hdiv) hgTerm))

private theorem period_180 {k j : ℕ}
    (hk : k ≡ 101345286113710317963544588914 * 2 ^ j [MOD 2108056141441724737652316632705]) :
    ∃ d : ℕ, 0 < d ∧ ∀ r < d, 1 < Nat.gcd (2 ^ d - 1) (k * 2 ^ r + 1) :=
  period_of_rotation (d := 180) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hk

private theorem period_240 {k j : ℕ}
    (hk : k ≡ 39001040633162853267110035366879 * 2 ^ j [MOD 108623681498875852958886787745195]) :
    ∃ d : ℕ, 0 < d ∧ ∀ r < d, 1 < Nat.gcd (2 ^ d - 1) (k * 2 ^ r + 1) :=
  period_of_rotation (d := 240) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hk

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem period_360 {k j : ℕ}
    (hk : k ≡ 141443938111659565810037752913804647937645334 * 2 ^ j
      [MOD 654010156958181256567593530560951941959048369]) :
    ∃ d : ℕ, 0 < d ∧ ∀ r < d, 1 < Nat.gcd (2 ^ d - 1) (k * 2 ^ r + 1) :=
  period_of_rotation (d := 360) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hk

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem period_720 {k j : ℕ}
    (hk : k ≡ 10135329729861189910907872174462518685244063290630262 * 2 ^ j
      [MOD 18679607596569177282037839271891776005948682420954943]) :
    ∃ d : ℕ, 0 < d ∧ ∀ r < d, 1 < Nat.gcd (2 ^ d - 1) (k * 2 ^ r + 1) :=
  period_of_rotation (d := 720) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hk

/-- Coefficients divisible by fifteen outside the certified rotations with periods 360 and 720. -/
def H1 : Prop := ∀ k : ℕ, k.IsSierpinskiNumber → 3 ∣ k → 5 ∣ k →
  (¬ k ≡ 78557 [MOD 70050435]) → (¬ k ≡ 271129 [MOD 5592405]) →
  (¬ ∃ j : ℕ, k ≡ 21484572547591559649 * 2 ^ j [MOD 444482897840456965274785]) →
  (¬ ∃ j : ℕ, k ≡ 141443938111659565810037752913804647937645334 * 2 ^ j
    [MOD 654010156958181256567593530560951941959048369]) →
  (¬ ∃ j : ℕ, k ≡ 10135329729861189910907872174462518685244063290630262 * 2 ^ j
    [MOD 18679607596569177282037839271891776005948682420954943]) →
  k.IsPerfectPower ∨ ∃ d : ℕ, 0 < d ∧ ∀ r < d, 1 < Nat.gcd (2 ^ d - 1) (k * 2 ^ r + 1)

/-- Coefficients divisible by three and prime to five outside the four certified rotations. -/
def H2 : Prop := ∀ k : ℕ, k.IsSierpinskiNumber → 3 ∣ k → ¬ 5 ∣ k →
  (¬ k ≡ 78557 [MOD 70050435]) → (¬ k ≡ 271129 [MOD 5592405]) →
  (¬ ∃ j : ℕ, k ≡ 21484572547591559649 * 2 ^ j [MOD 444482897840456965274785]) →
  (¬ ∃ j : ℕ, k ≡ 101345286113710317963544588914 * 2 ^ j [MOD 2108056141441724737652316632705]) →
  (¬ ∃ j : ℕ, k ≡ 39001040633162853267110035366879 * 2 ^ j [MOD 108623681498875852958886787745195]) →
  (¬ ∃ j : ℕ, k ≡ 141443938111659565810037752913804647937645334 * 2 ^ j
    [MOD 654010156958181256567593530560951941959048369]) →
  (¬ ∃ j : ℕ, k ≡ 10135329729861189910907872174462518685244063290630262 * 2 ^ j
    [MOD 18679607596569177282037839271891776005948682420954943]) →
  k.IsPerfectPower ∨ ∃ d : ℕ, 0 < d ∧ ∀ r < d, 1 < Nat.gcd (2 ^ d - 1) (k * 2 ^ r + 1)

theorem main : H1 → H2 → OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R1_H2_R1.H1 := by
  intro h1 h2 k hk h3 hfirst hsecond hold
  by_cases h360 : ∃ j : ℕ, k ≡ 141443938111659565810037752913804647937645334 * 2 ^ j
    [MOD 654010156958181256567593530560951941959048369]
  · obtain ⟨j, hj⟩ := h360
    exact Or.inr (period_360 hj)
  by_cases h720 : ∃ j : ℕ, k ≡ 10135329729861189910907872174462518685244063290630262 * 2 ^ j
    [MOD 18679607596569177282037839271891776005948682420954943]
  · obtain ⟨j, hj⟩ := h720
    exact Or.inr (period_720 hj)
  by_cases h5 : 5 ∣ k
  · exact h1 k hk h3 h5 hfirst hsecond hold h360 h720
  by_cases h180 : ∃ j : ℕ, k ≡ 101345286113710317963544588914 * 2 ^ j
    [MOD 2108056141441724737652316632705]
  · obtain ⟨j, hj⟩ := h180
    exact Or.inr (period_180 hj)
  by_cases h240 : ∃ j : ℕ, k ≡ 39001040633162853267110035366879 * 2 ^ j
    [MOD 108623681498875852958886787745195]
  · obtain ⟨j, hj⟩ := h240
    exact Or.inr (period_240 hj)
  exact h2 k hk h3 h5 hfirst hsecond hold h180 h240 h360 h720

end OMA.R_Erdos1113_erdos_1113_variants_filaseta_finch_kozek_R1_H2_R1_H1_R1
