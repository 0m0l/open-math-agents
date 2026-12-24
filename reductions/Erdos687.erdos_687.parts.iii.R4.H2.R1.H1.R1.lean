import OMAReductions.R_Erdos687_erdos_687_parts_iii_R4_H2_R1

-- Reduction Erdos687.erdos_687.parts.iii.R4.H2.R1.H1.R1 of step Erdos687.erdos_687.parts.iii.R4.H2.R1.H1

/-!
Splits the `1 ≤ ε` regime of `Erdos687.erdos_687.parts.iii.R4.H2.R1.H1` into two complementary
components:
1. `H1`: Iwaniec's quadratic upper bound `(fun x : ℕ ↦ (Erdos687.Y x : ℝ)) =O[atTop] (fun x : ℕ ↦ (x : ℝ) ^ 2)`,
   which closes the entire superquadratic regime `1 < ε` via CRT (`Y_lt_iff_uniform_coprime`).
2. `H2`: the exact quadratic boundary `ε = 1` (`L = x ^ 2`), which lies at the `s = 2` linear
   sieve limit and is not implied by `Y(x) = O(x^2)` alone.
-/

open Filter Erdos687
open scoped Asymptotics

namespace OMA.R_Erdos687_erdos_687_parts_iii_R4_H2_R1_H1_R1

private lemma add_residue_complement {p : ℕ} (hp : 0 < p) (a : ℕ) :
    a + (p - a % p) ≡ 0 [MOD p] := by
  have hmod : a ≡ a % p [MOD p] := by simp [Nat.ModEq]
  have hsum : a % p + (p - a % p) = p := by
    have := Nat.mod_lt a hp
    omega
  refine (hmod.add_right _).trans ?_
  simpa only [hsum] using (Nat.modulus_modEq_zero (n := p))

private lemma covered_iff_shifted_nonCoprime (x y : ℕ) :
    Green46.IsCoveredByResidues x y ↔
      ∃ b < primorial x, ∀ m ∈ Finset.Icc 1 y, ¬ (b + m).Coprime (primorial x) := by
  constructor
  · rintro ⟨a, ha⟩
    let ps := (Finset.range (x + 1)).filter Nat.Prime
    have hmem (p : ℕ) : p ∈ ps ↔ p ≤ x ∧ p.Prime := by simp [ps]
    have hn (p : ℕ) (hp : p ∈ ps) : p ≠ 0 := ((hmem p).mp hp).2.ne_zero
    have hpair : Set.Pairwise (ps : Set ℕ) (Function.onFun Nat.Coprime id) := by
      intro p hp q hq hpq
      exact (Nat.coprime_primes ((hmem p).mp hp).2 ((hmem q).mp hq).2).mpr hpq
    let b := Nat.chineseRemainderOfFinset (fun p ↦ p - a p % p) id ps hn hpair
    refine ⟨b, Nat.chineseRemainderOfFinset_lt_prod _ _ hn hpair, ?_⟩
    intro m hm
    obtain ⟨p, hpx, hp, hma⟩ := ha m hm
    have hba := b.property p ((hmem p).mpr ⟨hpx, hp⟩)
    have hsum : (b : ℕ) + m ≡ 0 [MOD p] := by
      refine (hba.add hma).trans ?_
      rw [add_comm]
      exact add_residue_complement hp.pos (a p)
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p, hp, Nat.modEq_zero_iff_dvd.mp hsum, hp.dvd_primorial_iff.mpr hpx⟩
  · rintro ⟨b, _, hb⟩
    refine ⟨fun p ↦ p - b % p, ?_⟩
    intro m hm
    obtain ⟨p, hp, hpbm, hpx⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hb m hm)
    refine ⟨p, hp.dvd_primorial_iff.mp hpx, hp, Nat.ModEq.add_left_cancel' b ?_⟩
    exact (Nat.modEq_zero_iff_dvd.mpr hpbm).trans (add_residue_complement hp.pos b).symm

private lemma covered_iff_le_Y (x y : ℕ) : Green46.IsCoveredByResidues x y ↔ y ≤ Y x := by
  let S : Set ℕ := {n | Green46.IsCoveredByResidues x n}
  have hbounded : BddAbove S :=
    ⟨primorial x, fun n hn ↦ (lt_primorial_of_isCoveredByResidues (x := x) (y := n) hn).le⟩
  have hn : (0 : ℕ) ∈ S := ⟨id, by simp⟩
  change y ∈ S ↔ y ≤ sSup S
  refine ⟨le_csSup hbounded, fun hy ↦ ?_⟩
  obtain ⟨a, ha⟩ : sSup S ∈ S := Nat.sSup_mem ⟨0, hn⟩ hbounded
  exact ⟨a, fun m hm ↦ ha m (Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans hy⟩)⟩

private lemma Y_lt_iff_uniform_coprime (x y : ℕ) :
    Y x < y ↔
      ∀ b < primorial x, ∃ m ∈ Finset.Icc 1 y, (b + m).Coprime (primorial x) := by
  classical
  rw [← not_le, ← covered_iff_le_Y, covered_iff_shifted_nonCoprime]
  push Not
  rfl

/-- Iwaniec's `O(x^2)` upper bound for `Erdos687.Y`. -/
def H1 : Prop :=
  (fun x : ℕ ↦ (Erdos687.Y x : ℝ)) =O[atTop] (fun x : ℕ ↦ (x : ℝ) ^ 2)

/-- Exact quadratic boundary `ε = 1` (`L = x^2`) of `Erdos687.erdos_687.parts.iii.R4.H2.R1.H1`. -/
def H2 : Prop :=
  ∀ᶠ x : ℕ in atTop,
    ∀ b : ℕ, (x ^ 2) ^ 3 < b ^ 2 →
      2 * b + x ^ 2 < primorial x → b.Coprime (primorial x) →
      (∀ c ≤ primorial x, b ≤ c + x ^ 2 →
        c ≤ b + 2 * x ^ 2 + 1 →
        x ^ 2 < 4 * (primorial x / (primorial x).gcd c) * x) →
      (∀ c ≤ primorial x,
        (b < c + primorial x / (primorial x).gcd c →
          b + x ^ 2 < c + primorial x / (primorial x).gcd c) ∧
        (b < c - primorial x / (primorial x).gcd c →
          b + x ^ 2 < c - primorial x / (primorial x).gcd c)) →
      (∀ p k : ℕ, p.Prime → x < p → 1 ≤ k →
        b < p ^ k → b + x ^ 2 < p ^ k) →
      (∀ p q : ℕ, p.Prime → q.Prime → x < p → x < q →
        b < p * q → b + x ^ 2 < p * q) →
      (∀ u a d : ℕ, u ∣ primorial x → primorial x / u ≤ x ^ 2 → a * u ≤ primorial x →
        1 ≤ d → d ≤ x → a.Coprime (primorial x / u) → d.Coprime u →
        (b < a * u + d * (primorial x / u) →
          b + x ^ 2 < a * u + d * (primorial x / u)) ∧
        (d * (primorial x / u) ≤ a * u → b < a * u - d * (primorial x / u) →
          b + x ^ 2 < a * u - d * (primorial x / u))) →
      ∃ m ∈ Finset.Icc 1 (x ^ 2), (b + m).Coprime (primorial x)

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R4_H2_R1.H1 := by
  intro h1 h2 ε hε
  rcases eq_or_lt_of_le hε with rfl | hε1
  · filter_upwards [h2] with x hx
    have hceil : ⌈(x : ℝ) ^ (1 + (1 : ℝ))⌉₊ = x ^ 2 := by
      have hr : (x : ℝ) ^ (1 + (1 : ℝ)) = ((x ^ 2 : ℕ) : ℝ) := by
        rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
        push_cast
        ring
      rw [hr, Nat.ceil_natCast]
    simpa only [hceil] using hx
  · obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp h1
    have hgrowth : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (ε - 1)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hε1)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hC, (tendsto_atTop.mp hgrowth) (C + 1), eventually_ge_atTop 1]
      with x hx hlarge hx1
    intro b _ hhalf _ _ _ _ _ _
    have hb : b < primorial x := by omega
    refine (Y_lt_iff_uniform_coprime x ⌈(x : ℝ) ^ (1 + ε)⌉₊).mp ?_ b hb
    apply Nat.lt_ceil.mpr
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (Nat.zero_lt_of_lt hx1 : 0 < x)
    have hnonneg : (0 : ℝ) ≤ (x : ℝ) ^ 2 := sq_nonneg (x : ℝ)
    have hbound : (Y x : ℝ) ≤ C * (x : ℝ) ^ 2 := by
      simpa only [Real.norm_of_nonneg (Nat.cast_nonneg (Y x)),
        Real.norm_of_nonneg hnonneg] using hx
    calc
      (Y x : ℝ) ≤ C * (x : ℝ) ^ 2 := hbound
      _ < (x : ℝ) ^ (ε - 1) * (x : ℝ) ^ 2 :=
        mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hxpos)
      _ = (x : ℝ) ^ (1 + ε) := by
        rw [← Real.rpow_natCast (x : ℝ) 2, ← Real.rpow_add hxpos]
        congr 1
        norm_num
        ring

end OMA.R_Erdos687_erdos_687_parts_iii_R4_H2_R1_H1_R1
