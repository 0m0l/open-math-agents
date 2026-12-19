import OMAStatements.S_mo_461354

/-!
Credit: @bigdegenenergy.

For an even polynomial, a root at `x` gives a root at `p - x`, and
choosing the smaller representative gives a root at most `p / 2`.
This handles the root-size condition for `ε > 1/2` as soon as a prime
is available. The remaining inputs concern prime placement and the
location of roots within the residue interval, respectively.
-/

namespace OMA.R_mo_461354_R1

/-- Reflection at a fixed modulus: the nearer endpoint gives a representative
of a root for an even polynomial. In particular this works at a prime `p = N`. -/
def H1 : Prop :=
  ∀ (f : Polynomial ℤ) (p x : ℕ), Function.Even f.eval → x < p →
    (p : ℤ) ∣ f.eval (x : ℤ) →
    2 * min x (p - x) ≤ p ∧ (p : ℤ) ∣ f.eval (min x (p - x) : ℕ)

/-- The prime-placement input for the even, large-tolerance case. -/
def H2 : Prop :=
  ∀ (f : Polynomial ℤ) (q r : ℕ), Irreducible f → 2 ≤ f.natDegree → 0 < q →
    Function.Even f.eval →
    {p : ℕ | p.Prime ∧ p ≡ r [MOD q] ∧
      ((Finset.range p).filter (fun x : ℕ => (p : ℤ) ∣ f.eval (x : ℤ))).card =
        f.natDegree}.Infinite →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ p : ℕ, p.Prime ∧ p ≡ r [MOD q] ∧ N ≤ p ∧ (p : ℝ) < (3 / 2) * N ∧
        ((Finset.range p).filter (fun x : ℕ => (p : ℤ) ∣ f.eval (x : ℤ))).card =
          f.natDegree

/-- In the complementary range, locate a root near the left endpoint, or
near either endpoint when reflection is available. -/
def H3 : Prop :=
  ∀ (f : Polynomial ℤ) (q r : ℕ), Irreducible f → 2 ≤ f.natDegree → 0 < q →
    {p : ℕ | p.Prime ∧ p ≡ r [MOD q] ∧
      ((Finset.range p).filter (fun x : ℕ => (p : ℤ) ∣ f.eval (x : ℤ))).card =
        f.natDegree}.Infinite →
    ∀ ε : ℝ, 0 < ε → (¬ Function.Even f.eval ∨ ε ≤ 1 / 2) →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ p : ℕ, p.Prime ∧ p ≡ r [MOD q] ∧ N ≤ p ∧ (p : ℝ) < (1 + ε) * N ∧
        ∃ x : ℕ, x < p ∧ (p : ℤ) ∣ f.eval (x : ℤ) ∧
          ((x : ℝ) < ε * p ∨ (Function.Even f.eval ∧ ((p - x : ℕ) : ℝ) < ε * p))

theorem reflection : H1 := by
  intro f p x he hx hr
  have hxp : x ≤ p := hx.le
  have hbound : 2 * min x (p - x) ≤ p := by
    have hleft := min_le_left x (p - x)
    have hright := min_le_right x (p - x)
    omega
  refine ⟨hbound, ?_⟩
  by_cases h : x ≤ p - x
  · simpa [min_eq_left h] using hr
  · rw [min_eq_right (le_of_not_ge h)]
    have hsub : ((p - x : ℕ) : ℤ) - (-(x : ℤ)) = (p : ℤ) := by
      rw [Nat.cast_sub hxp]
      ring
    have hd := f.sub_dvd_eval_sub ((p - x : ℕ) : ℤ) (-(x : ℤ))
    have heval : f.eval (-(x : ℤ)) = f.eval (x : ℤ) := he (x : ℤ)
    rw [hsub, heval] at hd
    simpa only [sub_add_cancel] using dvd_add hd hr

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_461354.main := by
  classical
  intro h1 h2 h3 f q r hf hd hq hinf ε hε
  by_cases he : Function.Even f.eval ∧ (1 / 2 : ℝ) < ε
  · obtain ⟨N₀, hN₀⟩ := h2 f q r hf hd hq he.1 hinf
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨p, hp, hpq, hpN, hpU, hcount⟩ := hN₀ N hN
    have hcount_pos : 0 <
        ((Finset.range p).filter (fun x : ℕ => (p : ℤ) ∣ f.eval (x : ℤ))).card :=
      hcount.symm ▸ (by omega : 0 < f.natDegree)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hcount_pos
    obtain ⟨hxrange, hxroot⟩ := Finset.mem_filter.mp hx
    obtain ⟨hb, hr⟩ := h1 f p x he.1 (Finset.mem_range.mp hxrange) hxroot
    have hbr : 2 * ((min x (p - x) : ℕ) : ℝ) ≤ (p : ℝ) := by
      have hc : ((2 * min x (p - x) : ℕ) : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hb
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hmul := mul_lt_mul_of_pos_right he.2 hp_pos
    have hscale : (3 / 2 : ℝ) ≤ 1 + ε := by linarith [he.2]
    refine ⟨p, hp, hpq, hpN, hpU.trans_le (mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg N)),
      min x (p - x), ?_, hr⟩
    linarith
  · have hc : ¬ Function.Even f.eval ∨ ε ≤ 1 / 2 := by
      by_cases hv : Function.Even f.eval
      · exact Or.inr (le_of_not_gt (fun ht => he ⟨hv, ht⟩))
      · exact Or.inl hv
    obtain ⟨N₀, hN₀⟩ := h3 f q r hf hd hq hinf ε hε hc
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨p, hp, hpq, hpN, hpU, x, hx, hr, hsmall⟩ := hN₀ N hN
    refine ⟨p, hp, hpq, hpN, hpU, ?_⟩
    rcases hsmall with hl | ⟨hv, hh⟩
    · exact ⟨x, hl, hr⟩
    · have hm : ((min x (p - x) : ℕ) : ℝ) ≤ ((p - x : ℕ) : ℝ) :=
        Nat.cast_le.mpr (min_le_right x (p - x))
      exact ⟨min x (p - x), hm.trans_lt hh, (h1 f p x hv hx hr).2⟩

end OMA.R_mo_461354_R1
