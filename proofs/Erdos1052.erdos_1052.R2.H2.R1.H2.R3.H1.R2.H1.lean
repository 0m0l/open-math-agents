import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2
import Mathlib
/-!
# Reusable stripped-residual lemmas for Erdos1052 Wave 5B (13 slots)
-/
namespace Scratch1052W5B
open scoped BigOperators
private lemma prod_odd_of_forall_odd {S : Finset ℕ} (h : ∀ q ∈ S, Odd q) :
    Odd (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq]
    exact (h q (Finset.mem_insert_self _ _)).mul
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))
private lemma two_pow_sub_one_dvd {d e : ℕ} : 2 ^ d - 1 ∣ 2 ^ (d * e) - 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.mul_succ, pow_add]
    have h1 : 1 ≤ 2 ^ (d * e) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide)
    have h12 : 1 ≤ 2 ^ (d * e) * 2 ^ d := Nat.mul_pos h1 h2
    have hEq : 2 ^ (d * e) * 2 ^ d - 1 = (2 ^ (d * e) - 1) * 2 ^ d + (2 ^ d - 1) := by
      zify [h1, h2, h12]; ring
    rw [hEq]
    exact dvd_add (dvd_mul_of_dvd_left ih _) dvd_rfl
private lemma prime_of_mersenne {t k : ℕ} (ht : t.Prime) (hk : 1 + t = 2 ^ k) :
    2 ≤ k ∧ k.Prime := by
  have ht2 : 2 ≤ t := ht.two_le
  have hk2 : 2 ≤ k := by
    by_contra hklt; push Not at hklt; interval_cases k <;> omega
  refine ⟨hk2, Nat.prime_def.mpr ⟨hk2, ?_⟩⟩
  intro d hd
  obtain ⟨e, rfl⟩ := hd
  have hdiv : 2 ^ d - 1 ∣ t := by
    have hsub : 2 ^ (d * e) - 1 = t := by omega
    rw [← hsub]; exact two_pow_sub_one_dvd
  rcases ht.eq_one_or_self_of_dvd _ hdiv with h1 | hself
  · left
    have h2d : 2 ^ d = 2 ^ 1 := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide); omega
    exact Nat.pow_right_injective (by decide : 1 < 2) h2d
  · right
    have h2eq : 2 ^ d = 2 ^ (d * e) := by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by decide); omega
    exact Nat.pow_right_injective (by decide : 1 < 2) h2eq
private lemma distinct_sum_ge_two_bound :
    ∀ n : ℕ, ∀ E : Finset ℕ, E.card = n → (∀ x ∈ E, 2 ≤ x) →
      n * (n + 3) ≤ 2 * ∑ x ∈ E, x := by
  intro n
  induction n with
  | zero => intro E hE _; simp [Finset.card_eq_zero.mp hE]
  | succ n ih =>
    intro E hE hge
    have hne : E.Nonempty := Finset.card_pos.mp (by omega)
    let m := E.max' hne
    have hmE : m ∈ E := Finset.max'_mem E hne
    let E' := E.erase m
    have hcard' : E'.card = n := by
      change (E.erase m).card = n
      rw [Finset.card_erase_of_mem hmE, hE]; omega
    have hsub : E' ⊆ Finset.Ico 2 m := by
      intro x hx
      have hxm : x ≠ m := (Finset.mem_erase.mp hx).1
      have hxE : x ∈ E := Finset.mem_of_mem_erase hx
      exact Finset.mem_Ico.mpr ⟨hge x hxE, lt_of_le_of_ne (Finset.le_max' E x hxE) hxm⟩
    have hm_ge : n + 2 ≤ m := by
      have h1 := Finset.card_le_card hsub
      rw [hcard', Nat.card_Ico] at h1
      have hm2 : 2 ≤ m := hge m hmE
      omega
    have hih := ih E' hcard' (fun x hx => hge x (Finset.mem_of_mem_erase hx))
    have hsum : ∑ x ∈ E, x = (∑ x ∈ E', x) + m := by
      rw [add_comm]; exact (Finset.add_sum_erase E id hmE).symm
    rw [hsum]; nlinarith
theorem mersenne_prime_char :
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      (∀ t ∈ T, ordCompl[2] (1 + t) = 1 →
        2 ≤ (1 + t).factorization 2 ∧ ((1 + t).factorization 2).Prime ∧
          1 + t = 2 ^ (1 + t).factorization 2) ∧
      Set.InjOn (fun t => (1 + t).factorization 2)
        ((T.filter (fun t => ordCompl[2] (1 + t) = 1) : Finset ℕ) : Set ℕ) := by
  intro T hT
  have hchar : ∀ t ∈ T, ordCompl[2] (1 + t) = 1 →
      2 ≤ (1 + t).factorization 2 ∧ ((1 + t).factorization 2).Prime ∧
        1 + t = 2 ^ (1 + t).factorization 2 := by
    intro t ht hoc
    have heq : 1 + t = 2 ^ (1 + t).factorization 2 := by
      have h := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
      rw [hoc, mul_one] at h; exact h.symm
    obtain ⟨h2, hp⟩ := prime_of_mersenne (hT t ht).1 heq
    exact ⟨h2, hp, heq⟩
  refine ⟨hchar, ?_⟩
  intro x hx y hy hxy
  obtain ⟨hxT, hxoc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
  obtain ⟨hyT, hyoc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
  have hxEq := (hchar x hxT hxoc).2.2
  have hyEq := (hchar y hyT hyoc).2.2
  dsimp only at hxy; rw [hxy] at hxEq; omega
-- Family 3A: (1 + 2^a) * (1 + q^e) * ∏ (1+p) = 2^(a+1) * q^e * ∏ p
theorem strip_two_adic :
    ∀ D k a : ℕ, ∀ T : Finset ℕ,
      Odd D → 1 ≤ a →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * D * (∏ p ∈ T, p) →
      (∑ p ∈ T, (1 + p).factorization 2) = a + 1 - k ∧ T.card ≤ a + 1 - k := by
  intro D k a T hD ha hT hbal
  have h2a_not2 : ¬ 2 ∣ 2 ^ a + 1 := by
    have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega); omega
  have hTodd : Odd (∏ p ∈ T, p) := prod_odd_of_forall_odd fun p hp =>
    (hT p hp).1.odd_of_ne_two (hT p hp).2
  have hrhs_not2 : ¬ 2 ∣ D * ∏ p ∈ T, p := by
    rcases hD.mul hTodd with ⟨m, hm⟩; omega
  have hP0 : (∏ p ∈ T, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hQ0 : (∏ p ∈ T, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hT p hp).1.ne_zero
  have hD0 : D ≠ 0 := hD.pos.ne'
  have hfac := congrArg (fun x => x.factorization 2) hbal
  rw [Nat.factorization_mul (by omega) hP0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h2a_not2, zero_add,
    Nat.factorization_prod (g := fun p => 1 + p) (fun _ _ => by omega), Finsupp.finsetSum_apply] at hfac
  rw [Nat.mul_assoc (2 ^ (a + 1 - k)), Nat.factorization_mul (by positivity) (mul_ne_zero hD0 hQ0),
    Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hrhs_not2, add_zero] at hfac
  have hTcard : T.card ≤ ∑ p ∈ T, (1 + p).factorization 2 := by
    calc T.card = ∑ _p ∈ T, 1 := by simp
      _ ≤ ∑ p ∈ T, (1 + p).factorization 2 := Finset.sum_le_sum fun p hp => by
        have hpo : Odd p := (hT p hp).1.odd_of_ne_two (hT p hp).2
        have h2p : 2 ∣ 1 + p := by rcases hpo with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
        exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp h2p
  exact ⟨hfac, hfac ▸ hTcard⟩
theorem strip_mersenne_tri :
    ∀ D k a : ℕ, ∀ T : Finset ℕ,
      Odd D → 1 ≤ a →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * D * (∏ p ∈ T, p) →
      let M := T.filter (fun t => ordCompl[2] (1 + t) = 1)
      M.card * (M.card + 3) ≤ 2 * (a + 1 - k) := by
  intro D k a T hD ha hT hbal M
  have hsum := (strip_two_adic D k a T hD ha hT hbal).1
  obtain ⟨hchar, hinj⟩ := mersenne_prime_char T hT
  let E := M.image (fun t => (1 + t).factorization 2)
  have hEcard : E.card = M.card := Finset.card_image_of_injOn hinj
  have hEge : ∀ x ∈ E, 2 ≤ x := by
    intro x hx
    obtain ⟨t, htM, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨htT, htoc⟩ := Finset.mem_filter.mp htM
    exact (hchar t htT htoc).1
  have htri := distinct_sum_ge_two_bound M.card E hEcard hEge
  have hEsum : ∑ x ∈ E, x = ∑ t ∈ M, (1 + t).factorization 2 :=
    Finset.sum_image fun x hx y hy hxy => hinj hx hy hxy
  have hMle : ∑ t ∈ M, (1 + t).factorization 2 ≤ ∑ t ∈ T, (1 + t).factorization 2 :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ T)
  omega
end Scratch1052W5B
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R2.H1 := Scratch1052W5B.strip_mersenne_tri