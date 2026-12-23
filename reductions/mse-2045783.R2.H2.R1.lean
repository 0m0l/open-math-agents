import OMAReductions.R_mse_2045783_R2

/-!
For a prime divisor `p` of an odd candidate `n`, reduce the original
power sum in `ZMod p`. It consists of `n / p` complete residue blocks.
The standard finite-field sum is zero unless `p - 1 ∣ n - 1`, at which
point it is `-1`. Thus both local divisor conditions are necessary.
In particular, the branch divisible by three lies in the class `3 mod 9`.
-/

namespace OMA.R_mse_2045783_R2_H2_R1

/-- Odd candidates divisible by three, with the necessary local constraints. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → 3 ∣ n → n % 9 = 3 →
    (∀ p : ℕ, p.Prime → p ∣ n →
      (p - 1) ∣ (n - 1) ∧ Nat.ModEq p (n / p) 1) →
    n.Prime

/-- Odd candidates coprime to three, with the necessary local constraints. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ 3 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n →
      (p - 1) ∣ (n - 1) ∧ Nat.ModEq p (n / p) 1) →
    n.Prime

theorem sum_blocks (p q r : ℕ) :
    (∑ k ∈ Finset.range (p * q), (k : ZMod p) ^ r) =
      (q : ZMod p) * ∑ k ∈ Finset.range p, (k : ZMod p) ^ r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show p * (q + 1) = p * q + p by ring]
    rw [Finset.sum_range_add (fun k : ℕ ↦ (k : ZMod p) ^ r), ih]
    have hshift :
        (∑ k ∈ Finset.range p, ((p * q + k : ℕ) : ZMod p) ^ r) =
          ∑ k ∈ Finset.range p, (k : ZMod p) ^ r := by
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
    rw [hshift]
    push_cast
    ring

theorem range_eq_field_sum (p r : ℕ) [NeZero p] :
    (∑ k ∈ Finset.range p, (k : ZMod p) ^ r) = ∑ x : ZMod p, x ^ r := by
  classical
  -- Reindex by the canonical representatives, as in the parent reduction.
  refine Finset.sum_bij (fun k _ ↦ (k : ZMod p)) (by simp) ?_ ?_ (by simp)
  · intro a ha b hb hab
    have h := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at h
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩

theorem local_constraints (n : ℕ) (hn : 1 < n)
    (hd : n ∣ 1 + ∑ k ∈ Finset.range n, k ^ (n - 1)) :
    ∀ p : ℕ, p.Prime → p ∣ n →
      (p - 1) ∣ (n - 1) ∧ Nat.ModEq p (n / p) 1 := by
  intro p hp hpn
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hb :
      (∑ k ∈ Finset.range n, (k : ZMod p) ^ (n - 1)) =
        (↑(n / p) : ZMod p) * ∑ x : ZMod p, x ^ (n - 1) := by
    calc
      _ = ∑ k ∈ Finset.range (p * (n / p)), (k : ZMod p) ^ (n - 1) := by
        rw [Nat.mul_div_cancel' hpn]
      _ = (↑(n / p) : ZMod p) * ∑ k ∈ Finset.range p, (k : ZMod p) ^ (n - 1) :=
        sum_blocks p (n / p) (n - 1)
      _ = _ := by rw [range_eq_field_sum]
  have hf :
      (∑ x : ZMod p, x ^ (n - 1)) =
        if (p - 1) ∣ (n - 1) then -1 else 0 := by
    let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
    have hmap : Finset.univ.map φ = Finset.univ.erase 0 := by
      ext x
      simpa only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
        Finset.mem_erase, and_true, φ] using! isUnit_iff_ne_zero (a := x)
    have hsum : (∑ x : ZMod p, x ^ (n - 1)) = ∑ x : (ZMod p)ˣ, (x ^ (n - 1) : ZMod p) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), zero_pow (by omega),
        zero_add, ← hmap, Finset.sum_map]
      simp [φ]
    rw [hsum]
    simpa only [ZMod.card p] using FiniteField.sum_pow_units (K := ZMod p) (n - 1)
  have hz := (ZMod.natCast_eq_zero_iff (1 + ∑ k ∈ Finset.range n, k ^ (n - 1)) p).2
    (dvd_trans hpn hd)
  push_cast at hz
  rw [hb, hf] at hz
  by_cases h : (p - 1) ∣ (n - 1)
  · refine ⟨h, (ZMod.natCast_eq_natCast_iff (n / p) 1 p).mp ?_⟩
    rw [if_pos h, mul_neg, mul_one] at hz
    push_cast
    linear_combination -hz
  · rw [if_neg h, mul_zero, add_zero] at hz
    exact (one_ne_zero hz).elim

theorem main : H1 → H2 → OMA.R_mse_2045783_R2.H2 := by
  intro h1 h2 n hn ho hd
  have hc := local_constraints n hn hd
  by_cases h3 : 3 ∣ n
  · have hq := (hc 3 (by norm_num) h3).2
    change (n / 3) % 3 = 1 % 3 at hq
    have hq' : (n / 3) % 3 = 1 := by simpa using hq
    have hrem : n % 9 = 3 := by
      calc
        n % 9 = (3 * (n / 3)) % (3 * 3) := by rw [Nat.mul_div_cancel' h3]
        _ = 3 * ((n / 3) % 3) := Nat.mul_mod_mul_left 3 (n / 3) 3
        _ = 3 := by rw [hq', mul_one]
    exact h1 n hn ho h3 hrem hc
  · exact h2 n hn ho h3 hc

end OMA.R_mse_2045783_R2_H2_R1
