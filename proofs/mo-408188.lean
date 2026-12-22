import OMAStatements.S_mo_408188
import Mathlib
-- Credit: @pankajarm

namespace OMA.X239w3A
open OMA.S_mo_408188 Polynomial

theorem part1 (r1 r2 n : ℕ) :
    ((r1 + 2 * r2 : ℕ) : ℤ) - (archInvDim r1 r2 n : ℤ) = (borelRank r1 r2 n : ℤ) := by
  unfold archInvDim borelRank
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> ring

theorem diff {r1 r2 : ℕ} (S : QLTateSystem r1 r2) (n : ℕ) (hn : 2 ≤ n) :
    (S.hEt 1 n : ℤ) - (S.hEt 2 n : ℤ) = (borelRank r1 r2 n : ℤ) := by
  have h1 := S.tate_euler n hn
  have h0 := S.h0_vanish n hn
  have := part1 r1 r2 n
  rw [h0] at h1
  push_cast at h1 this ⊢
  linarith

theorem part2 {r1 r2 : ℕ} (S : QLTateSystem r1 r2) (n : ℕ) (hn : 2 ≤ n) :
      ((S.kRank (2 * n - 1) : ℤ) - (S.kRank (2 * n - 2) : ℤ) = (borelRank r1 r2 n : ℤ)) ∧
      (borelRank r1 r2 n ≤ S.kRank (2 * n - 1)) ∧
      ((S.kRank (2 * n - 2) = 0 ∧ S.kRank (2 * n - 1) = borelRank r1 r2 n) ↔ S.hEt 2 n = 0) := by
  have d := diff S n hn
  rw [S.ql_odd n hn, S.ql_even n hn]
  refine ⟨d, ?_, ?_⟩
  · omega
  · constructor
    · rintro ⟨h, -⟩; exact h
    · intro h; refine ⟨h, ?_⟩; rw [h] at d; omega

theorem part3 (S : QLTateSystem 1 0) :
      (∀ m : ℕ, 1 ≤ m → 1 ≤ S.kRank (4 * m + 1)) ∧
      ((∀ n : ℕ, 2 ≤ n → S.hEt 2 n = 0) →
        ∀ i : ℕ, 2 ≤ i → S.kRank i = if i % 4 = 1 then 1 else 0) := by
  constructor
  · intro m hm
    have h := (part2 S (2 * m + 1) (by omega)).2.1
    have e : 2 * (2 * m + 1) - 1 = 4 * m + 1 := by omega
    rw [e] at h
    have hb : borelRank 1 0 (2 * m + 1) = 1 := by unfold borelRank; simp [Nat.add_mod]
    omega
  · intro hv i hi
    rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h := ((part2 S (k + 1) (by omega)).2.2).2 (hv _ (by omega))
      have e : 2 * (k + 1) - 2 = i := by omega
      rw [e] at h
      rw [h.1]
      have : i % 4 ≠ 1 := by omega
      simp [this]
    · have h := ((part2 S (k + 1) (by omega)).2.2).2 (hv _ (by omega))
      have e : 2 * (k + 1) - 1 = i := by omega
      rw [e] at h
      rw [h.2]
      unfold borelRank
      rcases Nat.mod_two_eq_zero_or_one (k + 1) with h2 | h2
      · have : i % 4 ≠ 1 := by omega
        simp [h2, this]
      · have : i % 4 = 1 := by omega
        simp [h2, this]

def mkSys (r1 r2 : ℕ) (δ : ℕ → ℕ) : QLTateSystem r1 r2 where
  kRank k := if k % 2 = 0 then δ (k / 2 + 1) else borelRank r1 r2 ((k + 1) / 2) + δ ((k + 1) / 2)
  hEt j n := if j = 0 then 0 else if j = 1 then borelRank r1 r2 n + δ n else δ n
  ql_odd n hn := by
    have h1 : (2 * n - 1) % 2 ≠ 0 := by omega
    have h2 : (2 * n - 1 + 1) / 2 = n := by omega
    simp [h1, h2]
  ql_even n hn := by
    have h1 : (2 * n - 2) % 2 = 0 := by omega
    have h2 : (2 * n - 2) / 2 + 1 = n := by omega
    simp [h1, h2]
  h0_vanish n hn := by simp
  tate_euler n hn := by
    have := part1 r1 r2 n
    simp only [if_true, one_ne_zero, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    push_cast at this ⊢
    linarith

theorem part4 (r1 r2 : ℕ) (δ : ℕ → ℕ) :
      ∃ S : QLTateSystem r1 r2,
        ∀ n : ℕ, 2 ≤ n →
          S.hEt 2 n = δ n ∧
          S.kRank (2 * n - 2) = δ n ∧
          S.kRank (2 * n - 1) = borelRank r1 r2 n + δ n := by
  refine ⟨mkSys r1 r2 δ, fun n hn => ⟨?_, ?_, ?_⟩⟩
  · simp [mkSys]
  · rw [(mkSys r1 r2 δ).ql_even n hn]; simp [mkSys]
  · rw [(mkSys r1 r2 δ).ql_odd n hn]; simp [mkSys]

theorem part4b : ∃ S : QLTateSystem 1 0, S.kRank 2 = 1 ∧ S.kRank 3 = 1 := by
  obtain ⟨S, hS⟩ := part4 1 0 (fun n => if n = 2 then 1 else 0)
  refine ⟨S, ?_, ?_⟩
  · have := (hS 2 le_rfl).2.1; simpa using this
  · have := (hS 2 le_rfl).2.2; simpa [borelRank] using this

theorem part5a (K : Type*) [Field K] (f : Polynomial K) (a : K) :
    CoinvTrivial f a ↔ f.eval a ≠ 0 := by
  constructor
  · rintro ⟨u, v, h⟩ h0
    have := congrArg (Polynomial.eval a) h
    simp [h0] at this
  · intro h
    have hm := Polynomial.modByMonic_add_div f (X - C a)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hm
    refine ⟨C (f.eval a)⁻¹, -(C (f.eval a)⁻¹ * (f /ₘ (X - C a))), ?_⟩
    have : C (f.eval a)⁻¹ * C (f.eval a) = 1 := by
      rw [← C_mul, inv_mul_cancel₀ h, C_1]
    linear_combination (-C (f.eval a)⁻¹) * hm + this

theorem part5b (K : Type*) [Field K] (r1 r2 : ℕ) (f : Polynomial K) (κ : ℕ → K)
      (S : QLTateSystem r1 r2) (hf : f ≠ 0) (hκ : Function.Injective κ)
      (hS : ∀ n : ℕ, 2 ≤ n → CoinvTrivial f (κ n) → S.hEt 2 n = 0) :
      ∃ bad : Finset ℕ, bad.card ≤ f.natDegree ∧
        ∀ n : ℕ, 2 ≤ n → n ∉ bad →
          S.kRank (2 * n - 2) = 0 ∧ S.kRank (2 * n - 1) = borelRank r1 r2 n := by
  classical
  refine ⟨f.roots.toFinset.preimage κ hκ.injOn, ?_, ?_⟩
  · calc (f.roots.toFinset.preimage κ hκ.injOn).card ≤ f.roots.toFinset.card :=
          Finset.card_le_card_of_injOn κ (fun x hx => by simpa using hx) hκ.injOn
      _ ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
  · intro n hn hb
    have hne : f.eval (κ n) ≠ 0 := by
      intro h0; apply hb
      simp [Finset.mem_preimage, Multiset.mem_toFinset, Polynomial.mem_roots hf, h0]
    exact ((part2 S n hn).2.2).2 (hS n hn ((part5a K f (κ n)).2 hne))

end OMA.X239w3A

theorem OMA.solution : type_of% @OMA.S_mo_408188.main :=
  ⟨OMA.X239w3A.part1, fun _ _ S n hn => OMA.X239w3A.part2 S n hn, OMA.X239w3A.part3,
    OMA.X239w3A.part4, OMA.X239w3A.part4b, OMA.X239w3A.part5a, OMA.X239w3A.part5b⟩
