import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R2
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

-- Reduction Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R2.H4.R1
-- Credit: @Falcury

/-
For s dividing n, the integer part of log₂ of the odd part of s is at most m - v₂(n).
Localizing the simple-group inputs to these divisors permits a growing exponent
in both estimates. The two terms split the available deficit equally, since
324 * 2 / 1296 = 324 * 9 / 5832 = 1/2.
-/

open CategoryTheory Finset Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R2_H4_R1

/-- The automorphism exponent may grow with the log of the odd part. -/
def H1 : Prop := ∃ A : ℕ, ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
  ¬ IsMulCommutative S →
    Nat.card (MulAut S) ≤ (Nat.card S) ^ (A + (Nat.log 2 (Nat.card S) - (Nat.card S).factorization 2) / 1296)

/-- The census may have a small cubic term, suppressed for large 2-parts. -/
def H2 : Prop := ∃ B : ℕ, ∀ s r : ℕ, s < 2 ^ r →
  Nat.card {z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = s} //
    IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose} ≤
    2 ^ ((B + (Nat.log 2 s - s.factorization 2) / 5832) * (r + 1) ^ 2)

/-- Finite assembly at n. Only simple orders dividing n enter the socles of its sections. -/
def H3 : Prop :=
  let simples := fun s : ℕ =>
    {z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = s} //
      IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}
  ∀ n m b a : ℕ, 0 < n → n < 2 ^ m →
    (∀ s r : ℕ, s ∣ n → s < 2 ^ r → Nat.card (simples s) ≤ 2 ^ (b * (r + 1) ^ 2)) →
    (∀ (s : ℕ) (z : simples s), s ∣ n → Nat.card (MulAut z.val.property.choose) ≤ s ^ a) →
    g n ≤ 2 ^ ((9 * b + 2 * a + 19) * (m + 1) ^ 2) * ∏ p ∈ n.primeFactors, g (p ^ n.factorization p)

lemma odd_log_le {s n m : ℕ} (hn : 0 < n) (hlt : n < 2 ^ m) (hs : s ∣ n) :
    Nat.log 2 s - s.factorization 2 ≤ m - n.factorization 2 := by
  obtain ⟨t, rfl⟩ := hs
  have hs0 := Nat.pos_of_dvd_of_pos (dvd_mul_right s t) hn
  have ht0 := Nat.pos_of_dvd_of_pos (dvd_mul_left t s) hn
  have hp : 2 ^ (Nat.log 2 s + t.factorization 2) < 2 ^ m := by
    rw [pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_log_le_self _ hs0.ne')
      (Nat.le_of_dvd ht0 (Nat.ordProj_dvd t 2))) hlt
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hp
  rw [Nat.factorization_mul hs0.ne' ht0.ne', Finsupp.add_apply]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/75bb8ae25a25aa01fb59fcd8baab2801d671c7ca/reductions/Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H4.R1.lean (via LTS Wiki)
lemma classes_finite (n : ℕ) :
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).Finite := by
  classical
  let S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}
  have hcard : ∀ x : S, Nat.card (Quotient.out x.1 : FiniteGrp.{0}) = n := by
    rintro ⟨_, G, hG, rfl⟩
    obtain ⟨i⟩ := Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G
    let e : (Quotient.out (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G) : FiniteGrp.{0}) ≃* G :=
      Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)
    exact (Nat.card_congr e.toEquiv).trans hG
  let e : ∀ x : S, (Quotient.out x.1 : FiniteGrp.{0}) ≃ Fin n := fun x =>
    (Finite.equivFin _).trans (finCongr (hcard x))
  let tab : S → Fin n → Fin n → Fin n := fun x a b => e x ((e x).symm a * (e x).symm b)
  have hinj : Function.Injective tab := by
    intro x y hxy
    let f : (Quotient.out x.1 : FiniteGrp.{0}) ≃* (Quotient.out y.1 : FiniteGrp.{0}) :=
      { toEquiv := (e x).trans (e y).symm
        map_mul' := fun a b => by
          have h := congrFun (congrFun hxy (e x a)) (e x b)
          simp only [tab, Equiv.symm_apply_apply] at h
          show (e y).symm (e x (a * b)) = (e y).symm (e x a) * (e y).symm (e x b)
          rw [h, Equiv.symm_apply_apply] }
    apply Subtype.ext
    calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
          (Quotient.out_eq _).symm
      _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
          Quotient.sound ⟨InducedCategory.isoMk (MulEquiv.toGrpIso
            (X := (Quotient.out x.1).toGrp) (Y := (Quotient.out y.1).toGrp) f)⟩
      _ = y.1 := Quotient.out_eq _
  have : Finite S := Finite.of_injective tab hinj
  exact Set.toFinite S

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R2.H4 := by
  classical
  rintro ⟨A, aut⟩ ⟨B, census⟩ assembly
  refine ⟨324 * (9 * B + 2 * A + 19), fun n m hn hlt => ?_⟩
  let d := m - n.factorization 2
  let a := A + d / 1296
  let b := B + d / 5832
  have upper := assembly n m b a hn hlt (by
    intro s r hs hsr
    apply (census s r hsr).trans
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.div_le_div_right (odd_log_le hn hlt hs)) B))
    (by
      intro s z hs
      let S := z.val.property.choose
      have hcard : Nat.card S = s := z.val.property.choose_spec.1
      have : IsSimpleGroup S := z.property.1
      have h := aut S z.property.2
      rw [hcard] at h
      exact h.trans (Nat.pow_le_pow_right (Nat.pos_of_dvd_of_pos hs hn)
        (Nat.add_le_add_left (Nat.div_le_div_right (odd_log_le hn hlt hs)) A)))
  have hsub :
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G} ⊆
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = n} := by
    rintro _ ⟨G, ⟨hG, _⟩, rfl⟩
    exact ⟨G, hG, rfl⟩
  apply (Nat.pow_le_pow_left ((Set.ncard_le_ncard hsub (classes_finite n)).trans upper) 324).trans
  rw [mul_pow, ← pow_mul]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  have hc : (9 * b + 2 * a + 19) * 324 ≤ 324 * (9 * B + 2 * A + 19) + d := by
    unfold a b
    omega
  rw [mul_right_comm _ _ 324, ← Nat.add_mul]
  exact Nat.mul_le_mul_right _ hc

end OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H1_R1_H2_R1_H1_R2_H4_R1
