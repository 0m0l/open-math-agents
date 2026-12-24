import OMAStatements.S_mo_491174

/-!
Credit: @bigdegenenergy

Modulo two, if only the prime two contributes, each block starting at a
multiple of four contains each residue twice. The initial point zero and the
last incomplete block contribute only a bounded counting error. This argument
needs no surjectivity. For the target, all moduli and functions outside this
case are left to the complementary hypothesis.
-/

namespace OMA.R_mo_491174_R2

open Filter Finset
open scoped Topology

/-- The parity case in which the values at positive odd arguments vanish modulo two
and the value at two is odd. -/
def H1 : Prop :=
  ∀ f : ℕ → ℤ,
    (∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) →
    (f 2 : ZMod 2) = 1 →
    (∀ m : ℕ, m % 2 = 1 → (f m : ZMod 2) = 0) →
    ∀ r : ZMod 2,
      Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun j =>
        ((∑ i ∈ Icc 1 j, f i : ℤ) : ZMod 2) = r)).card : ℝ) / N)
        atTop (𝓝 (1 / (2 : ℝ)))

/-- The remaining cases: moduli at least three, or modulus two without the
specified parity pattern on the completely additive function. -/
def H2 : Prop :=
  ∀ f : ℕ → ℤ,
    (∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) →
    (∀ z : ℤ, ∃ m : ℕ, 0 < m ∧ f m = z) →
    ∀ n : ℕ,
      (2 < n ∨ (n = 2 ∧ ¬ ((f 2 : ZMod 2) = 1 ∧
        (∀ m : ℕ, m % 2 = 1 → (f m : ZMod 2) = 0)))) →
      ∀ r : ZMod n,
        Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun j =>
          ((∑ i ∈ Icc 1 j, f i : ℤ) : ZMod n) = r)).card : ℝ) / N)
          atTop (𝓝 (1 / (n : ℝ)))

theorem block_density (x : ℕ → ZMod 2)
    (hfirst : ∀ k, x (4 * k + 1) = x (4 * k))
    (hsecond : ∀ k, x (4 * k + 2) = x (4 * k) + 1)
    (hthird : ∀ k, x (4 * k + 3) = x (4 * k + 2)) (r : ZMod 2) :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun j => x j = r)).card : ℝ) / N)
      atTop (𝓝 (1 / (2 : ℝ))) := by
  let u (j : ℕ) : ℝ := if x j = r then 1 else 0
  have hu (j : ℕ) : 0 ≤ u j ∧ u j ≤ 1 := by
    dsimp [u]
    split <;> norm_num
  have hfour (k : ℕ) : ∑ j ∈ range 4, u (4 * k + j) = 2 := by
    have hflip : ∀ a b : ZMod 2, a + 1 = b ↔ a ≠ b := by decide
    have hpair : u (4 * k) + u (4 * k + 2) = 1 := by
      by_cases h : x (4 * k) = r <;> simp [u, hsecond, hflip, h]
    have hcopy₁ : u (4 * k + 1) = u (4 * k) := by simp only [u, hfirst]
    have hcopy₂ : u (4 * k + 3) = u (4 * k + 2) := by simp only [u, hthird]
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.add_zero, hcopy₁, hcopy₂]
    linarith
  have hblocks (q : ℕ) : ∑ j ∈ range (4 * q), u j = 2 * (q : ℝ) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show 4 * (q + 1) = 4 * q + 4 by omega, sum_range_add, ih, hfour, Nat.cast_succ]
      ring
  let C (N : ℕ) : ℝ := ((Icc 1 N).filter (fun j => x j = r)).card
  have herr (N : ℕ) : |C N - (N : ℝ) / 2| ≤ 3 := by
    let q := (N + 1) / 4
    let t := (N + 1) % 4
    have hdecomp : 4 * q + t = N + 1 := Nat.div_add_mod _ _
    have ht : t < 4 := Nat.mod_lt _ (by decide)
    have ht' : (t : ℝ) ≤ 3 := by exact_mod_cast (show t ≤ 3 by omega)
    have hreal : 4 * (q : ℝ) + (t : ℝ) = (N : ℝ) + 1 := by exact_mod_cast hdecomp
    have htail₀ : 0 ≤ ∑ j ∈ range t, u (4 * q + j) :=
      sum_nonneg fun j _ => (hu _).1
    have htail₁ : (∑ j ∈ range t, u (4 * q + j)) ≤ (t : ℝ) := by
      calc
        _ ≤ ∑ _j ∈ range t, (1 : ℝ) := sum_le_sum fun j _ => (hu _).2
        _ = _ := by simp
    have hsplit : ∑ j ∈ range (N + 1), u j =
        2 * (q : ℝ) + ∑ j ∈ range t, u (4 * q + j) := by
      rw [← hdecomp, sum_range_add, hblocks]
    have hset : insert 0 (Icc 1 N) = range (N + 1) := by
      ext j
      simp only [mem_insert, mem_Icc, mem_range]
      omega
    have hcount : u 0 + C N = ∑ j ∈ range (N + 1), u j := by
      rw [← hset, sum_insert (by simp)]
      simp only [C, natCast_card_filter, u]
    rw [← hcount] at hsplit
    have hzero := hu 0
    exact abs_le.mpr ⟨by linarith [hzero.2], by linarith [hzero.1]⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change dist (C N / (N : ℝ)) (1 / 2) ≤ 3 / (N : ℝ)
  rw [Real.dist_eq, show C N / (N : ℝ) - 1 / 2 = (C N - (N : ℝ) / 2) / (N : ℝ) by
    field_simp, abs_div, abs_of_nonneg hpos.le]
  exact div_le_div_of_nonneg_right (herr N) hpos.le

/-- The increment is zero at odd indices and is one at indices congruent to two
modulo four, giving the pattern `a, a, a + 1, a + 1` in each block. -/
theorem parity_special_case : H1 := by
  intro f hadd htwo hodd r
  let x (j : ℕ) : ZMod 2 := ((∑ i ∈ Icc 1 j, f i : ℤ) : ZMod 2)
  have hstep (j : ℕ) : x (j + 1) = x j + (f (j + 1) : ZMod 2) := by
    have hset : Icc 1 (j + 1) = insert (j + 1) (Icc 1 j) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    dsimp only [x]
    rw [hset, sum_insert (by simp), Int.cast_add, add_comm]
  have hfirst (k : ℕ) : x (4 * k + 1) = x (4 * k) := by
    rw [hstep, hodd _ (by omega), add_zero]
  have hsecond (k : ℕ) : x (4 * k + 2) = x (4 * k) + 1 := by
    have hval : (f (4 * k + 2) : ZMod 2) = 1 := by
      rw [show 4 * k + 2 = 2 * (2 * k + 1) by omega,
        hadd _ _ (by omega) (by omega), Int.cast_add, htwo, hodd _ (by omega), add_zero]
    calc
      x (4 * k + 2) = x (4 * k + 1) + (f (4 * k + 2) : ZMod 2) := hstep (4 * k + 1)
      _ = x (4 * k) + 1 := by rw [hfirst, hval]
  have hthird (k : ℕ) : x (4 * k + 3) = x (4 * k + 2) := by
    calc
      x (4 * k + 3) = x (4 * k + 2) + (f (4 * k + 3) : ZMod 2) := hstep (4 * k + 2)
      _ = x (4 * k + 2) := by rw [hodd _ (by omega), add_zero]
  exact block_density x hfirst hsecond hthird r

theorem main : H1 → H2 → type_of% @OMA.S_mo_491174.main := by
  intro h₁ h₂ f hadd hsurj n hn
  by_cases hn₂ : n = 2
  · subst n
    by_cases hp : (f 2 : ZMod 2) = 1 ∧ (∀ m : ℕ, m % 2 = 1 → (f m : ZMod 2) = 0)
    · exact h₁ f hadd hp.1 hp.2
    · exact h₂ f hadd hsurj 2 (Or.inr ⟨rfl, hp⟩)
  · exact h₂ f hadd hsurj n (Or.inl (by omega))

end OMA.R_mo_491174_R2
