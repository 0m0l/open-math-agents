import OMAStatements.S_arxiv_1902_02008
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Reduction of the ℓ-torsion conjecture to prime exponents and separation of (n, ℓ) = (2, 2)

We unconditionally prove the Section 7.1 prime-factorization reduction:
1. The trivial case ℓ = 1 holds with constant C = 1 using nonvanishing of the discriminant.
2. Submultiplicativity of torsion counts in finite commutative groups:
   |G[ℓ₁ * ℓ₂]| ≤ |G[ℓ₁]| * |G[ℓ₂]|.
3. Strong induction on ℓ reduces all ℓ ≥ 1 to prime ℓ, splitting ε = ε / 2 + ε / 2.
4. We isolate H1 (Gauss genus theory, degree 2 and 2-torsion) from H2 (all remaining prime cases).
-/

namespace OMA.R_arxiv_1902_02008_R1

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K = 2 →
      (Nat.card {a : ClassGroup (NumberField.RingOfIntegers K) // a ^ 2 = 1} : ℝ) ≤
        C * ((NumberField.discr K).natAbs : ℝ) ^ ε

def H2 : Prop :=
  ∀ (n ℓ : ℕ), 2 ≤ n → ℓ.Prime → ¬ (n = 2 ∧ ℓ = 2) → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K = n →
      (Nat.card {a : ClassGroup (NumberField.RingOfIntegers K) // a ^ ℓ = 1} : ℝ) ≤
        C * ((NumberField.discr K).natAbs : ℝ) ^ ε

section

private lemma discr_natAbs_pos (K : Type) [Field K] [NumberField K] :
    1 ≤ (NumberField.discr K).natAbs := by
  exact Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)

private lemma card_torsion_one (G : Type*) [Group G] :
    Nat.card {a : G // a ^ 1 = 1} = 1 := by
  have : Unique {a : G // a ^ 1 = 1} :=
    { default := ⟨1, pow_one 1⟩
      uniq := fun ⟨a, ha⟩ => Subtype.ext (by simpa using ha) }
  exact Nat.card_unique

private lemma card_torsion_mul_le (G : Type*) [CommGroup G] [Finite G] (ℓ₁ ℓ₂ : ℕ) :
    Nat.card {a : G // a ^ (ℓ₁ * ℓ₂) = 1} ≤
      Nat.card {a : G // a ^ ℓ₁ = 1} * Nat.card {a : G // a ^ ℓ₂ = 1} := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let f : {a : G // a ^ (ℓ₁ * ℓ₂) = 1} → {b : G // b ^ ℓ₂ = 1} :=
    fun a => ⟨a.1 ^ ℓ₁, by rw [← pow_mul, a.2]⟩
  have hsum :
      Fintype.card {a : G // a ^ (ℓ₁ * ℓ₂) = 1} =
        ∑ b : {b : G // b ^ ℓ₂ = 1}, (Finset.univ.filter (fun a => f a = b)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun a _ => Finset.mem_univ (f a))
  rw [hsum]
  have hfiber :
      ∀ b : {b : G // b ^ ℓ₂ = 1},
        (Finset.univ.filter (fun a => f a = b)).card ≤ Fintype.card {c : G // c ^ ℓ₁ = 1} := by
    intro b
    by_cases hne : (Finset.univ.filter (fun a => f a = b)).Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      have ha₀' : a₀.1 ^ ℓ₁ = b.1 := congrArg Subtype.val (Finset.mem_filter.mp ha₀).2
      have hcard :
          (Finset.univ.filter (fun a => f a = b)).card ≤
            (Finset.univ : Finset {c : G // c ^ ℓ₁ = 1}).card := by
        refine Finset.card_le_card_of_injOn
          (fun a => if h : a.1 ^ ℓ₁ = b.1 then
            ⟨a.1 * a₀.1⁻¹, by rw [mul_pow, inv_pow, h, ha₀', mul_inv_cancel]⟩
          else ⟨1, one_pow ℓ₁⟩)
          (fun _ _ => Finset.mem_univ _) ?_
        intro a₁ ha₁ a₂ ha₂ heq
        have h₁ : a₁.1 ^ ℓ₁ = b.1 := congrArg Subtype.val (Finset.mem_filter.mp ha₁).2
        have h₂ : a₂.1 ^ ℓ₁ = b.1 := congrArg Subtype.val (Finset.mem_filter.mp ha₂).2
        simp only [dif_pos h₁, dif_pos h₂, Subtype.mk.injEq] at heq
        exact Subtype.ext (mul_right_cancel heq)
      simpa using hcard
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  calc
    ∑ b : {b : G // b ^ ℓ₂ = 1}, (Finset.univ.filter (fun a => f a = b)).card
      ≤ ∑ _b : {b : G // b ^ ℓ₂ = 1}, Fintype.card {c : G // c ^ ℓ₁ = 1} :=
        Finset.sum_le_sum (fun b _ => hfiber b)
    _ = Fintype.card {b : G // b ^ ℓ₂ = 1} * Fintype.card {c : G // c ^ ℓ₁ = 1} := by
        simp [Finset.sum_const, smul_eq_mul]
    _ = Fintype.card {c : G // c ^ ℓ₁ = 1} * Fintype.card {b : G // b ^ ℓ₂ = 1} :=
        mul_comm _ _

private lemma reduce_to_prime
    (hprime : ∀ (n p : ℕ), 2 ≤ n → p.Prime → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K = n →
        (Nat.card {a : ClassGroup (NumberField.RingOfIntegers K) // a ^ p = 1} : ℝ) ≤
          C * ((NumberField.discr K).natAbs : ℝ) ^ ε) :
    ∀ (n ℓ : ℕ), 2 ≤ n → 1 ≤ ℓ → ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K],
        Module.finrank ℚ K = n →
        (Nat.card {a : ClassGroup (NumberField.RingOfIntegers K) // a ^ ℓ = 1} : ℝ) ≤
          C * ((NumberField.discr K).natAbs : ℝ) ^ ε := by
  intro n ℓ hn
  induction ℓ using Nat.strong_induction_on with
  | h ℓ ih =>
    intro hℓ ε hε
    by_cases hℓ1 : ℓ = 1
    · subst hℓ1
      refine ⟨1, one_pos, ?_⟩
      intro K _ _ _
      rw [card_torsion_one, Nat.cast_one, one_mul]
      have hd : (1 : ℝ) ≤ ((NumberField.discr K).natAbs : ℝ) := by
        exact_mod_cast discr_natAbs_pos K
      exact Real.one_le_rpow hd (le_of_lt hε)
    · have hℓ2 : 2 ≤ ℓ := by omega
      let p : ℕ := ℓ.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ ℓ := Nat.minFac_dvd ℓ
      let m : ℕ := ℓ / p
      have hpm : p * m = ℓ := Nat.mul_div_cancel' hpdvd
      have hm_lt : m < ℓ := Nat.div_lt_self (by omega) hp.one_lt
      have hm_pos : 1 ≤ m := by
        have hpos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp.pos
        omega
      obtain ⟨C₁, hC₁, hbound₁⟩ := hprime n p hn hp (ε / 2) (by linarith)
      obtain ⟨C₂, hC₂, hbound₂⟩ := ih m hm_lt hm_pos (ε / 2) (by linarith)
      refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
      intro K _ _ hdeg
      have hd_pos : (0 : ℝ) < ((NumberField.discr K).natAbs : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((NumberField.discr K).natAbs : ℝ) := by
          exact_mod_cast discr_natAbs_pos K
        linarith
      have hcard_nat :
          Nat.card {a : ClassGroup (NumberField.RingOfIntegers K) // a ^ ℓ = 1} ≤
            Nat.card {a : ClassGroup (NumberField.RingOfIntegers K) // a ^ p = 1} *
              Nat.card {a : ClassGroup (NumberField.RingOfIntegers K) // a ^ m = 1} := by
        rw [← hpm]
        exact card_torsion_mul_le (ClassGroup (NumberField.RingOfIntegers K)) p m
      have hcard_real :
          (Nat.card {a : ClassGroup (NumberField.RingOfIntegers K) // a ^ ℓ = 1} : ℝ) ≤
            (Nat.card {a : ClassGroup (NumberField.RingOfIntegers K) // a ^ p = 1} : ℝ) *
              (Nat.card {a : ClassGroup (NumberField.RingOfIntegers K) // a ^ m = 1} : ℝ) := by
        exact_mod_cast hcard_nat
      have hb₁ := hbound₁ K hdeg
      have hb₂ := hbound₂ K hdeg
      calc
        (Nat.card {a : ClassGroup (NumberField.RingOfIntegers K) // a ^ ℓ = 1} : ℝ)
          ≤ (Nat.card {a : ClassGroup (NumberField.RingOfIntegers K) // a ^ p = 1} : ℝ) *
              (Nat.card {a : ClassGroup (NumberField.RingOfIntegers K) // a ^ m = 1} : ℝ) := hcard_real
        _ ≤ (C₁ * ((NumberField.discr K).natAbs : ℝ) ^ (ε / 2)) *
              (C₂ * ((NumberField.discr K).natAbs : ℝ) ^ (ε / 2)) :=
            mul_le_mul hb₁ hb₂ (Nat.cast_nonneg _)
              (mul_nonneg (le_of_lt hC₁) (Real.rpow_nonneg (le_of_lt hd_pos) _))
        _ = (C₁ * C₂) *
              (((NumberField.discr K).natAbs : ℝ) ^ (ε / 2) *
                ((NumberField.discr K).natAbs : ℝ) ^ (ε / 2)) := by ring
        _ = (C₁ * C₂) * ((NumberField.discr K).natAbs : ℝ) ^ (ε / 2 + ε / 2) := by
            rw [← Real.rpow_add hd_pos]
        _ = (C₁ * C₂) * ((NumberField.discr K).natAbs : ℝ) ^ ε := by
            rw [add_halves]

end

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1902_02008.main := by
  intro h1 h2
  refine reduce_to_prime ?_
  intro n p hn hp ε hε
  by_cases h22 : n = 2 ∧ p = 2
  · rcases h22 with ⟨rfl, rfl⟩
    exact h1 ε hε
  · exact h2 n p hn hp h22 ε hε

end OMA.R_arxiv_1902_02008_R1
