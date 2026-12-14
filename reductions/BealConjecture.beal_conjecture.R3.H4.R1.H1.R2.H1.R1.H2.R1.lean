import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1_H1_R2_H1_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H1_R2_H1_R1_H2_R1


private lemma sign_flip_mod4 (X Y Z : ℤ) (hXYZ : X + Y = Z) (hcop : IsCoprime X Y)
    (hXodd : ¬ (2 : ℤ) ∣ X) (hY32 : (32 : ℤ) ∣ Y) :
    ∃ A B C : ℤ, A + B = C ∧ IsCoprime A B ∧ (4 : ℤ) ∣ A + 1 ∧ (32 : ℤ) ∣ B ∧
      (A * B * C) ^ 2 = (X * Y * Z) ^ 2 := by
  have hmod2 : X % 2 = 1 := by omega
  by_cases h4 : X % 4 = 3
  · exact ⟨X, Y, Z, hXYZ, hcop, Int.dvd_of_emod_eq_zero (by omega), hY32, rfl⟩
  · have h41 : X % 4 = 1 := by omega
    refine ⟨-X, -Y, -Z, by linarith, hcop.neg_left.neg_right,
      Int.dvd_of_emod_eq_zero (by omega), dvd_neg.mpr hY32, by ring⟩

private lemma exists_frey_triple_of_flt {p a b c : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (heq : a ^ p + b ^ p = c ^ p) (h2 : 2 ∣ a * b * c) :
    ∃ A B C : ℤ, A + B = C ∧ IsCoprime A B ∧ (4 : ℤ) ∣ A + 1 ∧ (32 : ℤ) ∣ B ∧
      (A * B * C) ^ 2 = ((a ^ p * b ^ p * c ^ p : ℕ) : ℤ) ^ 2 := by
  have heqZ : (a : ℤ) ^ p + (b : ℤ) ^ p = (c : ℤ) ^ p := by exact_mod_cast heq
  have h5le : 5 ≤ p := by omega
  rcases Nat.prime_two.dvd_mul.mp h2 with h2ab | h2c
  · rcases Nat.prime_two.dvd_mul.mp h2ab with h2a | h2b
    · have h2ndvd_b : ¬ 2 ∣ b := fun hb =>
        Nat.prime_two.ne_one (Nat.dvd_one.mp (hab.gcd_eq_one ▸ Nat.dvd_gcd h2a hb))
      have hXodd : ¬ (2 : ℤ) ∣ (b : ℤ) ^ p := by
        intro h
        have hn : 2 ∣ b ^ p := by exact_mod_cast h
        exact h2ndvd_b (Nat.prime_two.dvd_of_dvd_pow hn)
      have hY32 : (32 : ℤ) ∣ (a : ℤ) ^ p := by
        have h32 : 2 ^ 5 ∣ a ^ p := dvd_trans (pow_dvd_pow 2 h5le) (pow_dvd_pow_of_dvd h2a p)
        exact_mod_cast h32
      have hcop : IsCoprime ((b : ℤ) ^ p) ((a : ℤ) ^ p) := by
        rw [Int.isCoprime_iff_nat_coprime]; simpa using (hab.symm.pow p p)
      obtain ⟨A, B, C, h1, h2', h3, h4, h5⟩ :=
        sign_flip_mod4 ((b : ℤ) ^ p) ((a : ℤ) ^ p) ((c : ℤ) ^ p) (by linarith) hcop hXodd hY32
      exact ⟨A, B, C, h1, h2', h3, h4, by rw [h5]; push_cast; ring⟩
    · have h2ndvd_a : ¬ 2 ∣ a := fun ha =>
        Nat.prime_two.ne_one (Nat.dvd_one.mp (hab.gcd_eq_one ▸ Nat.dvd_gcd ha h2b))
      have hXodd : ¬ (2 : ℤ) ∣ (a : ℤ) ^ p := by
        intro h
        have hn : 2 ∣ a ^ p := by exact_mod_cast h
        exact h2ndvd_a (Nat.prime_two.dvd_of_dvd_pow hn)
      have hY32 : (32 : ℤ) ∣ (b : ℤ) ^ p := by
        have h32 : 2 ^ 5 ∣ b ^ p := dvd_trans (pow_dvd_pow 2 h5le) (pow_dvd_pow_of_dvd h2b p)
        exact_mod_cast h32
      have hcop : IsCoprime ((a : ℤ) ^ p) ((b : ℤ) ^ p) := by
        rw [Int.isCoprime_iff_nat_coprime]; simpa using (hab.pow p p)
      obtain ⟨A, B, C, h1, h2', h3, h4, h5⟩ :=
        sign_flip_mod4 ((a : ℤ) ^ p) ((b : ℤ) ^ p) ((c : ℤ) ^ p) heqZ hcop hXodd hY32
      exact ⟨A, B, C, h1, h2', h3, h4, by rw [h5]; push_cast; ring⟩
  · have h2ndvd_a : ¬ 2 ∣ a := fun ha =>
      Nat.prime_two.ne_one (Nat.dvd_one.mp (hac.gcd_eq_one ▸ Nat.dvd_gcd ha h2c))
    have hXodd : ¬ (2 : ℤ) ∣ (a : ℤ) ^ p := by
      intro h
      have hn : 2 ∣ a ^ p := by exact_mod_cast h
      exact h2ndvd_a (Nat.prime_two.dvd_of_dvd_pow hn)
    have hY32 : (32 : ℤ) ∣ -((c : ℤ) ^ p) := by
      have h32 : 2 ^ 5 ∣ c ^ p := dvd_trans (pow_dvd_pow 2 h5le) (pow_dvd_pow_of_dvd h2c p)
      exact dvd_neg.mpr (by exact_mod_cast h32)
    have hcop : IsCoprime ((a : ℤ) ^ p) (-((c : ℤ) ^ p)) := by
      have h1 : IsCoprime ((a : ℤ) ^ p) ((c : ℤ) ^ p) := by
        rw [Int.isCoprime_iff_nat_coprime]; simpa using (hac.pow p p)
      exact h1.neg_right
    obtain ⟨A, B, C, h1, h2', h3, h4, h5⟩ :=
      sign_flip_mod4 ((a : ℤ) ^ p) (-((c : ℤ) ^ p)) (-((b : ℤ) ^ p)) (by linarith) hcop hXodd hY32
    exact ⟨A, B, C, h1, h2', h3, h4, by rw [h5]; push_cast; ring⟩


def H1 : Prop :=
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) ∧
  (∀ A B C : ℤ, A + B = C → IsCoprime A B → (4 : ℤ) ∣ A + 1 → (32 : ℤ) ∣ B →
    ∃ E : WeierstrassCurve ℤ,
      256 * E.Δ = (A * B * C) ^ 2 ∧
      E.c₄ = A ^ 2 + A * B + B ^ 2 ∧
      IsCoprime (E.c₄ ^ 3) E.Δ ∧
      (∀ l : ℕ, l.Prime →
        (¬ (l : ℤ) ∣ A * B * C → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ A * B * C →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0))) ∧
  (∀ p a b c : ℕ, p.Prime → 5 ≤ p → 0 < a → 0 < b → 0 < c → 2 ∣ a * b * c →
    ∏ l ∈ (((a ^ p * b ^ p * c ^ p) ^ 2 / 2 ^ 8).primeFactors.filter
      (fun l => ¬ p ∣ padicValNat l ((a ^ p * b ^ p * c ^ p) ^ 2 / 2 ^ 8))), l = 2)

def H2 : Prop :=
  (∀ f : CuspForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) 2, f = 0) →
  ∀ p a b c : ℕ, p.Prime → 11 ≤ p → 0 < a → 0 < b → 0 < c →
    a.Coprime b → a.Coprime c → b.Coprime c → 2 ∣ a * b * c →
    a ^ p + b ^ p = c ^ p →
    (∏ l ∈ (((a ^ p * b ^ p * c ^ p) ^ 2 / 2 ^ 8).primeFactors.filter
      (fun l => ¬ p ∣ padicValNat l ((a ^ p * b ^ p * c ^ p) ^ 2 / 2 ^ 8))), l = 2) →
    ∀ A B C : ℤ, A + B = C → (A * B * C) ^ 2 = ((a ^ p * b ^ p * c ^ p : ℕ) : ℤ) ^ 2 →
    ∀ E : WeierstrassCurve ℤ,
      256 * E.Δ = (A * B * C) ^ 2 →
      IsCoprime (E.c₄ ^ 3) E.Δ →
      (∀ l : ℕ, l.Prime →
        (¬ (l : ℤ) ∣ A * B * C → (E.baseChange (ZMod l)).Δ ≠ 0) ∧
        ((l : ℤ) ∣ A * B * C →
          (E.baseChange (ZMod l)).Δ = 0 ∧ (E.baseChange (ZMod l)).c₄ ≠ 0)) →
      False


theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H1_R2_H1_R1.H2 := by
  intro ⟨hS2, hFrey, hSerre⟩ hMod p a b c s t hp hp11 ha hb hne hac hab hac_cop hbc hpb hpa hpc hpab hpca hs ht htodd htm hst has hbs hps hpt hq hup hlo hpar hab_eq hc_eq hdiv
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hdvd : a + b ∣ a ^ p + b ^ p := hp_odd.nat_add_dvd_pow_add_pow a b
  have hflt : a ^ p + b ^ p = c ^ p := by
    have hmul := Nat.mul_div_cancel' hdvd
    rw [hdiv, hab_eq] at hmul
    rw [← hmul, hc_eq, mul_pow]
  have h2abc : 2 ∣ a * b * c := by
    rcases hpar with ⟨_, _, ⟨k, hk⟩, _⟩ | ⟨_, ⟨⟨k, hk⟩, _⟩ | ⟨_, ⟨k, hk⟩⟩⟩
    · refine ⟨t * k * (a * b), ?_⟩; rw [hc_eq, hk]; ring
    · refine ⟨k * b * c, ?_⟩; rw [hk]; ring
    · refine ⟨a * k * c, ?_⟩; rw [hk]; ring
  have hc_pos : 0 < c := by omega
  obtain ⟨A, B, C, hABC, hcop, hA4, hB32, hsq⟩ :=
    exists_frey_triple_of_flt hp hp11 hab hac_cop hbc hflt h2abc
  obtain ⟨E, hΔ, _, hcopj, hsemi⟩ := hFrey A B C hABC hcop hA4 hB32
  have hcond := hSerre p a b c hp (by omega) ha hb hc_pos h2abc
  exact hMod hS2 p a b c hp hp11 ha hb hc_pos hab hac_cop hbc h2abc hflt hcond A B C hABC hsq E hΔ hcopj hsemi

end OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H1_R2_H1_R1_H2_R1
