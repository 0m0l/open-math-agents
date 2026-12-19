import OMAReductions.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Data.Int.GCD

-- Reduction SymbolLengthMilnorKTheory.symbol_length_problem.variants.degree_two_isLeast.R1.H2.R1 of step SymbolLengthMilnorKTheory.symbol_length_problem.variants.degree_two_isLeast.R1.H2
-- Credit: @joce

/-!
# Independent slots in a pair of Milnor symbols

Length one is equivalent to closure of individual symbols under addition.
For an odd prime modulus, a nontrivial linear combination of a symbol's
two slots can be used as its first slot. A dependence within one symbol
therefore makes it zero, and a dependence between two symbols lets their
first slots match modulo prime powers. The residual compression is for
four independent slots, separated into the cases p = 5 and p ≥ 7.
-/

namespace OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1_H2_R1

open MilnorK

private theorem all_grade_is_symbol {F : Type*} [Field F] {m ℓ : ℕ}
    (hm : 0 < m) (h : 1 ∈ symbolLengthBounds F ℓ m) :
    ∀ x ∈ MilnorK.grade F ℓ m, ∃ a : Fin m → Fˣ, x = symbol ℓ a := by
  intro x hx
  obtain ⟨k, hk, s, heq⟩ := h x hx
  have hc : k = 0 ∨ k = 1 := by omega
  rcases hc with rfl | rfl
  · refine ⟨fun _ => 1, ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [heq, symbol_succ, of_one, zero_mul]
    simp
  · exact ⟨s 0, by simpa using heq⟩

/-- At positive degree a uniform bound one is equivalent to closure of
individual symbols under addition. -/
theorem length_one_iff_pair_compression {F : Type*} [Field F] {ℓ m : ℕ} (hm : 0 < m) :
    1 ∈ symbolLengthBounds F ℓ m ↔
      ∀ a b : Fin m → Fˣ, ∃ c : Fin m → Fˣ, symbol ℓ a + symbol ℓ b = symbol ℓ c := by
  constructor
  · intro h a b
    exact all_grade_is_symbol hm h _ (AddSubgroup.add_mem (MilnorK.grade F ℓ m)
      (symbol_mem_grade F ℓ a) (symbol_mem_grade F ℓ b))
  · intro h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    let symbols : AddSubgroup (MilnorK F ℓ) :=
      { carrier := Set.range (symbol ℓ : (Fin (m + 1) → Fˣ) → MilnorK F ℓ)
        zero_mem' := ⟨fun _ => 1, by rw [symbol_succ, of_one, zero_mul]⟩
        add_mem' := by
          rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
          obtain ⟨c, hc⟩ := h a b
          exact ⟨c, hc.symm⟩
        neg_mem' := by
          rintro _ ⟨a, rfl⟩
          refine ⟨Fin.cons (a 0)⁻¹ (fun i => a i.succ), ?_⟩
          simpa only [symbol_succ, Fin.cons_zero, Fin.cons_succ, of_inv] using
            neg_mul (of ℓ (a 0)) (symbol ℓ (fun i => a i.succ)) }
    have hle : MilnorK.grade F ℓ (m + 1) ≤ symbols := by
      rw [MilnorK.grade, AddSubgroup.closure_le]
      exact fun _ hx => hx
    intro x hx
    obtain ⟨a, ha⟩ := hle hx
    exact ⟨1, Nat.le_refl 1, fun _ => a, by simp [ha]⟩

/-- A power of the quotient modulus represents zero in degree one. -/
private theorem of_modulus_power {F : Type*} [Field F] (ℓ : ℕ) (a : Fˣ) :
    of ℓ (a ^ ℓ) = 0 := by
  rw [of_pow, nsmul_eq_mul, MilnorK.natCast_eq_zero, zero_mul]

/-- Two degree-two symbols combine if their first slots differ by an ℓth power. -/
theorem common_first_slot {F : Type*} [Field F] (ℓ : ℕ) (a b c u : Fˣ) :
    symbol ℓ ![a, b] + symbol ℓ ![a * u ^ ℓ, c] = symbol ℓ ![a, b * c] := by
  simp only [symbol_pair, of_mul, of_modulus_power, add_zero, mul_add]

private theorem negative_left_mul {F : Type*} [Field F] {ℓ : ℕ} (x y : MilnorK F ℓ) :
    (-x) * y = -(x * y) := by
  have h : (-x) * y + x * y = 0 := by rw [← add_mul, neg_add_cancel, zero_mul]
  calc
    (-x) * y = ((-x) * y + x * y) - x * y := by abel
    _ = -(x * y) := by rw [h, zero_sub]

private theorem negative_right_mul {F : Type*} [Field F] {ℓ : ℕ} (x y : MilnorK F ℓ) :
    x * (-y) = -(x * y) := by
  have h : x * (-y) + x * y = 0 := by rw [← mul_add, neg_add_cancel, mul_zero]
  calc
    x * (-y) = (x * (-y) + x * y) - x * y := by abel
    _ = -(x * y) := by rw [h, zero_sub]

/-- The Steinberg relations for a and its inverse imply {a,-a}=0. -/
private theorem of_mul_neg_self {F : Type*} [Field F] (ℓ : ℕ) (a : Fˣ) :
    of ℓ a * of ℓ (-a) = 0 := by
  by_cases ha : a = 1
  · rw [ha, of_one, zero_mul]
  have ha1 : (a : F) ≠ 1 := fun h => ha (Units.ext h)
  have hai1 : ((a⁻¹ : Fˣ) : F) ≠ 1 := by
    intro hh
    apply ha
    have he : a⁻¹ = 1 := Units.ext hh
    simpa using congrArg Inv.inv he
  let t : Fˣ := Units.mk0 (1 - (a : F)) (sub_ne_zero.mpr ha1.symm)
  let u : Fˣ := Units.mk0 (1 - ((a⁻¹ : Fˣ) : F)) (sub_ne_zero.mpr hai1.symm)
  have ht : (a : F) + (t : F) = 1 := by
    change (a : F) + (1 - (a : F)) = 1
    ring
  have hu : ((a⁻¹ : Fˣ) : F) + (u : F) = 1 := by
    change ((a⁻¹ : Fˣ) : F) + (1 - ((a⁻¹ : Fˣ) : F)) = 1
    ring
  have htu : u = t * (-a)⁻¹ := by
    apply Units.ext
    change 1 - ((a⁻¹ : Fˣ) : F) = (1 - (a : F)) * (((-a)⁻¹ : Fˣ) : F)
    simp only [Units.val_inv_eq_inv_val, Units.val_neg, inv_neg]
    field_simp [Units.ne_zero a]
    ring
  have hzero := of_mul_of_eq_zero ℓ a⁻¹ u hu
  rw [of_inv, negative_left_mul, neg_eq_zero] at hzero
  rw [htu, of_mul, of_inv, mul_add, of_mul_of_eq_zero ℓ a t ht, zero_add, negative_right_mul,
    neg_eq_zero] at hzero
  exact hzero

/-- Anticommutativity of degree-one classes. -/
theorem degree_one_anticomm {F : Type*} [Field F] (ℓ : ℕ) (a b : Fˣ) :
    of ℓ a * of ℓ b + of ℓ b * of ℓ a = 0 := by
  have hneg_ab : -(a * b) = (-a) * b := Units.ext (by simp)
  have hneg_a : -a = (-1 : Fˣ) * a := Units.ext (by simp)
  have hneg_b : -b = (-1 : Fˣ) * b := Units.ext (by simp)
  have hab := of_mul_neg_self ℓ (a * b)
  calc
    of ℓ a * of ℓ b + of ℓ b * of ℓ a =
        of ℓ (a * b) * of ℓ (-(a * b)) - of ℓ a * of ℓ (-a) - of ℓ b * of ℓ (-b) := by
      rw [hneg_ab, hneg_a, hneg_b]
      simp only [of_mul]
      noncomm_ring
    _ = 0 := by rw [hab, of_mul_neg_self, of_mul_neg_self, sub_zero, sub_zero]

private theorem of_zpow {F : Type*} [Field F] (ℓ : ℕ) (a : Fˣ) (t : ℤ) :
    of ℓ (a ^ t) = t • of ℓ a := by
  cases t with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul] using of_pow ℓ a n
  | negSucc n =>
    rw [zpow_negSucc, of_inv, of_pow, Int.negSucc_eq, neg_zsmul, ← Int.natCast_succ, natCast_zsmul]

private theorem left_nsmul {F : Type*} [Field F] {ℓ : ℕ} (x y : MilnorK F ℓ) (n : ℕ) :
    (n • x) * y = n • (x * y) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, add_mul, ih, succ_nsmul]

private theorem right_zsmul {F : Type*} [Field F] {ℓ : ℕ} (x y : MilnorK F ℓ) (t : ℤ) :
    x * (t • y) = t • (x * y) := by
  rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, (Int.cast_commute t x).eq.symm, mul_assoc]

private theorem of_square {F : Type*} [Field F] {ℓ : ℕ} (hodd : Odd ℓ) (b : Fˣ) :
    of ℓ b * of ℓ b = 0 := by
  have hn : of ℓ (-1 : Fˣ) = 0 := by
    rw [← hodd.neg_one_pow, of_modulus_power]
  have h := of_mul_neg_self ℓ b
  rwa [show -b = (-1 : Fˣ) * b by simp, of_mul, hn, zero_add] at h

/-- A nonzero coefficient of the first slot allows us to replace it by
the specified linear combination of the two slots modulo the prime. -/
private theorem replace_first_slot {F : Type*} [Field F] {p : ℕ}
    (hp : Nat.Prime p) (hodd : Odd p) (a b : Fˣ) {i j : ℕ} (hi : ¬ p ∣ i) :
    ∃ v : Fˣ, symbol p ![a, b] = symbol p ![a ^ i * b ^ j, v] := by
  have hcop := (hp.coprime_iff_not_dvd.2 hi).symm
  have hbez := Nat.gcd_eq_gcd_ab i p
  rw [hcop.gcd_eq_one] at hbez
  refine ⟨b ^ (Nat.gcdA i p), ?_⟩
  rw [symbol_pair, symbol_pair, of_mul, of_pow, of_pow, of_zpow, right_zsmul,
    add_mul, left_nsmul, left_nsmul, of_square hodd, nsmul_zero, add_zero,
    ← natCast_zsmul, ← mul_zsmul]
  let x := of p a * of p b
  have hkill : (p : ℤ) • x = 0 := by
    rw [zsmul_eq_mul, Int.cast_natCast, MilnorK.natCast_eq_zero, zero_mul]
  change x = ((Nat.gcdA i p) * (i : ℤ)) • x
  calc
    x = (1 : ℤ) • x := (one_zsmul x).symm
    _ = ((i : ℤ) * Nat.gcdA i p + (p : ℤ) * Nat.gcdB i p) • x := by rw [← hbez]; rfl
    _ = (Nat.gcdA i p * (i : ℤ)) • x := by
      rw [add_zsmul, mul_comm (p : ℤ), mul_zsmul x (Nat.gcdB i p) (p : ℤ), hkill,
        smul_zero, add_zero, mul_comm]

private theorem replace_by_combination {F : Type*} [Field F] {p : ℕ}
    (hp : Nat.Prime p) (hodd : Odd p) (a b : Fˣ) {i j : ℕ} (h : ¬ p ∣ i ∨ ¬ p ∣ j) :
    ∃ v : Fˣ, symbol p ![a, b] = symbol p ![a ^ i * b ^ j, v] := by
  rcases h with hi | hj
  · exact replace_first_slot hp hodd a b hi
  obtain ⟨v, hv⟩ := replace_first_slot hp hodd b a (j := i) hj
  refine ⟨v⁻¹, ?_⟩
  rw [mul_comm (a ^ i)]
  have hneg := congrArg Neg.neg hv
  simp only [symbol_pair, of_inv, negative_right_mul] at hneg ⊢
  apply Eq.trans _ hneg
  have hs := degree_one_anticomm p a b
  calc
    of p a * of p b =
        (of p a * of p b + of p b * of p a) - of p b * of p a := by abel
    _ = -(of p b * of p a) := by rw [hs, zero_sub]

private theorem symbol_eq_zero_of_dependent_slots {F : Type*} [Field F] {p : ℕ}
    (hp : Nat.Prime p) (hodd : Odd p) {a b : Fˣ}
    (h : ¬ (∀ i j : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → ∀ u, a ^ i * b ^ j ≠ u ^ p)) :
    symbol p ![a, b] = 0 := by
  classical
  push Not at h
  obtain ⟨i, j, hc, u, heq⟩ := h
  obtain ⟨v, hv⟩ := replace_by_combination hp hodd a b hc
  rw [hv, heq, symbol_pair, of_modulus_power, zero_mul]

theorem length_one_of_disjoint_combinations {F : Type*} [Field F] {p : ℕ}
    (hp : Nat.Prime p) (hodd : Odd p)
    (compress : ∀ a b c d : Fˣ,
      (∀ i j : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → ∀ u, a ^ i * b ^ j ≠ u ^ p) →
      (∀ i j : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → ∀ u, c ^ i * d ^ j ≠ u ^ p) →
      (∀ i j k l : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → (¬ p ∣ k ∨ ¬ p ∣ l) →
        ∀ u, c ^ k * d ^ l ≠ a ^ i * b ^ j * u ^ p) →
      ∃ e f : Fˣ, symbol p ![a, b] + symbol p ![c, d] = symbol p ![e, f]) :
    1 ∈ symbolLengthBounds F p 2 := by
  classical
  apply (length_one_iff_pair_compression (by decide : 0 < 2)).2
  intro x y
  have hx : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
  have hy : ![y 0, y 1] = y := by funext i; fin_cases i <;> rfl
  rw [← hx, ← hy]
  generalize x 0 = a, x 1 = b, y 0 = c, y 1 = d
  by_cases hab : (∀ i j : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → ∀ u, a ^ i * b ^ j ≠ u ^ p)
  swap
  · exact ⟨![c, d], by rw [symbol_eq_zero_of_dependent_slots hp hodd hab, zero_add]⟩
  by_cases hcd : (∀ i j : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → ∀ u, c ^ i * d ^ j ≠ u ^ p)
  swap
  · exact ⟨![a, b], by rw [symbol_eq_zero_of_dependent_slots hp hodd hcd, add_zero]⟩
  by_cases hnone : (∀ i j k l : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → (¬ p ∣ k ∨ ¬ p ∣ l) →
        ∀ u, c ^ k * d ^ l ≠ a ^ i * b ^ j * u ^ p)
  · obtain ⟨e, f, h⟩ := compress a b c d hab hcd hnone
    exact ⟨![e, f], h⟩
  push Not at hnone
  obtain ⟨i, j, k, l, hi, hk, u, heq⟩ := hnone
  obtain ⟨s, hs⟩ := replace_by_combination hp hodd a b hi
  obtain ⟨t, ht⟩ := replace_by_combination hp hodd c d hk
  refine ⟨![a ^ i * b ^ j, s * t], ?_⟩
  rw [hs, ht, heq, common_first_slot]

/-- Compression for independent slots modulo five. -/
def H1 : Prop :=
  ∀ a b c d : (MvRatFunc (Fin 2) ℂ)ˣ,
    (∀ i j : ℕ, (¬ 5 ∣ i ∨ ¬ 5 ∣ j) → ∀ u, a ^ i * b ^ j ≠ u ^ 5) →
    (∀ i j : ℕ, (¬ 5 ∣ i ∨ ¬ 5 ∣ j) → ∀ u, c ^ i * d ^ j ≠ u ^ 5) →
    (∀ i j k l : ℕ, (¬ 5 ∣ i ∨ ¬ 5 ∣ j) → (¬ 5 ∣ k ∨ ¬ 5 ∣ l) →
        ∀ u, c ^ k * d ^ l ≠ a ^ i * b ^ j * u ^ 5) →
    ∃ e f : (MvRatFunc (Fin 2) ℂ)ˣ, symbol 5 ![a, b] + symbol 5 ![c, d] = symbol 5 ![e, f]

/-- Compression for independent slots at the remaining primes. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    ∀ a b c d : (MvRatFunc (Fin 2) ℂ)ˣ,
      (∀ i j : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → ∀ u, a ^ i * b ^ j ≠ u ^ p) →
      (∀ i j : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → ∀ u, c ^ i * d ^ j ≠ u ^ p) →
      (∀ i j k l : ℕ, (¬ p ∣ i ∨ ¬ p ∣ j) → (¬ p ∣ k ∨ ¬ p ∣ l) →
        ∀ u, c ^ k * d ^ l ≠ a ^ i * b ^ j * u ^ p) →
      ∃ e f : (MvRatFunc (Fin 2) ℂ)ˣ, symbol p ![a, b] + symbol p ![c, d] = symbol p ![e, f]

theorem main : H1 → H2 → OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1.H2 := by
  intro h1 h2 p hp hp5
  apply length_one_of_disjoint_combinations hp (hp.odd_of_ne_two (by omega))
  by_cases hfive : p = 5
  · subst p
    exact h1
  have hsix : p ≠ 6 := by
    rintro rfl
    exact (by decide : ¬ Nat.Prime 6) hp
  exact h2 p hp (by omega)

end OMA.R_SymbolLengthMilnorKTheory_symbol_length_problem_variants_degree_two_isLeast_R1_H2_R1
