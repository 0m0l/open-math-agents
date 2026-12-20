import Mathlib

/-!
# The norm system on F_{p^n}^x indexed by all n, versus mu_d for d prime to p
Source: https://mathoverflow.net/questions/477685

Setting: `K` is an algebraic closure of `F_p`, and `F_{p^n}^x` is the group of units `x` of `K` with
`x^(p^n) = x` (the nonzero elements of the subfield with `p^n` elements).  The asker considers the
maps `N_{mn} : F_{p^n}^x -> F_{p^m}^x`, `x |-> x^((p^n-1)/(p^m-1))` (this is the exponent
`1 + q + ... + q^(n/m - 1)`, `q = p^m`) for `m ∣ n` and asks whether they form an inverse system
indexed by ALL positive integers (not only those prime to `p`), and whether its limit is the limit
of the system `mu_d`, `d` prime to `p`, with transition maps `zeta |-> zeta^(d'/d)`.

Claim proved here:
1. for `l ∣ m ∣ n` one has `N_{lm} ∘ N_{mn} = N_{ln}` on `F_{p^n}^x` (so it is an inverse system
   indexed by all positive integers under divisibility), and
2. the group `lim_n F_{p^n}^x` of compatible families (indexed by all positive integers) is
   isomorphic to the group `lim_d mu_d` of compatible families indexed by the positive integers
   `d` prime to `p`, where `mu_d` is the group of `d`-th roots of unity in `K`.
(The identification of `lim mu_d` with the tame inertia group is not part of the claim.)
-/

namespace OMA.S_mo_477685

/-- The units of the algebraic closure of `F_p` lying in the subfield with `p^n` elements. -/
def Fq (p n : ℕ) [Fact p.Prime] : Subgroup (AlgebraicClosure (ZMod p))ˣ where
  carrier := {x | x ^ (p ^ n) = x}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [mul_pow, ha, hb]
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [inv_pow, ha]

/-- The norm map `N_{mn}` as a function on units of `K`: `x |-> x^((p^n-1)/(p^m-1))`. -/
noncomputable def normMap (p m n : ℕ) [Fact p.Prime] (x : (AlgebraicClosure (ZMod p))ˣ) : (AlgebraicClosure (ZMod p))ˣ :=
  x ^ ((p ^ n - 1) / (p ^ m - 1))

/-- The inverse limit of the `F_{p^n}^x` along the norm maps, indexed by all positive integers:
compatible families. -/
def normLimit (p : ℕ) [Fact p.Prime] : Subgroup (∀ _ : ℕ+, (AlgebraicClosure (ZMod p))ˣ) where
  carrier := {x | (∀ n : ℕ+, x n ∈ Fq p n) ∧
    ∀ m n : ℕ+, (m : ℕ) ∣ n → normMap p m n (x n) = x m}
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun n => (Fq p n).mul_mem (ha.1 n) (hb.1 n), fun m n h => ?_⟩
    simp only [normMap, Pi.mul_apply, mul_pow] at *
    rw [ha.2 m n h, hb.2 m n h]
  one_mem' := by
    refine ⟨fun n => (Fq p n).one_mem, fun m n _ => ?_⟩
    simp [normMap]
  inv_mem' := by
    intro a ha
    refine ⟨fun n => (Fq p n).inv_mem (ha.1 n), fun m n h => ?_⟩
    simp only [normMap, Pi.inv_apply, inv_pow] at *
    rw [ha.2 m n h]

/-- The inverse limit of the groups `mu_d` of `d`-th roots of unity, `d` prime to `p`,
along `zeta |-> zeta^(d'/d)`: compatible families. -/
def rootLimit (p : ℕ) [Fact p.Prime] :
    Subgroup (∀ _ : {d : ℕ // 0 < d ∧ Nat.Coprime d p}, (AlgebraicClosure (ZMod p))ˣ) where
  carrier := {y | (∀ d, y d ^ (d : ℕ) = 1) ∧
    ∀ d d' : {d : ℕ // 0 < d ∧ Nat.Coprime d p}, (d : ℕ) ∣ d' → y d' ^ ((d' : ℕ) / d) = y d}
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun d => ?_, fun d d' h => ?_⟩
    · simp only [Pi.mul_apply, mul_pow, ha.1 d, hb.1 d, one_mul]
    · simp only [Pi.mul_apply, mul_pow]
      rw [ha.2 d d' h, hb.2 d d' h]
  one_mem' := by
    refine ⟨fun d => ?_, fun d d' _ => ?_⟩ <;> simp
  inv_mem' := by
    intro a ha
    refine ⟨fun d => ?_, fun d d' h => ?_⟩
    · simp only [Pi.inv_apply, inv_pow, ha.1 d, inv_one]
    · simp only [Pi.inv_apply, inv_pow]
      rw [ha.2 d d' h]

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    (∀ l m n : ℕ+, (l : ℕ) ∣ m → (m : ℕ) ∣ n → ∀ x ∈ Fq p n,
        normMap p l m (normMap p m n x) = normMap p l n x) ∧
    Nonempty (normLimit p ≃* rootLimit p) := by
  sorry

end OMA.S_mo_477685
