import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1
import Mathlib

/-! Nested balances exclude the deep-even exponents with a nontrivial odd part. The remaining bounds treat odd exponents and powers of two. -/

namespace OMA.NestedOddQuotient

lemma eleven_dvd_small_parent {s u : ℕ} (hs : 3 ≤ s) (hu : u = 2 ^ s)
    (hprime : (u + 1).Prime) : 11 ∣ 2 ^ (u + 2) - 3 := by
  have uge : 8 ≤ u := by
    rw [hu]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have hsodd : s % 2 = 0 := by
    by_contra h
    have hexp : s = 2 * (s / 2) + 1 := by omega
    have hpow : (2 : ℕ) ^ s ≡ 2 [MOD 3] := by
      rw [hexp, pow_succ, pow_mul]
      simpa using ((show (2 : ℕ) ^ 2 ≡ 1 [MOD 3] by decide).pow (s / 2)).mul_right 2
    have hdiv : 3 ∣ u + 1 := Nat.modEq_zero_iff_dvd.mp (by
      rw [hu]
      exact (hpow.add_right 1).trans (by decide))
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp hdiv
    omega
  have hs4 : s % 4 = 0 := by
    by_contra h
    have hexp : s = 4 * (s / 4) + 2 := by omega
    have hpow : (2 : ℕ) ^ s ≡ 4 [MOD 5] := by
      rw [hexp, pow_add, pow_mul]
      change ((2 : ℕ)^4)^(s / 4) * 4 ≡ 4 [MOD 5]
      simpa only [one_pow, one_mul] using
        ((show (2 : ℕ)^4 ≡ 1 [MOD 5] by decide).pow (s / 4)).mul_right 4
    have hdiv : 5 ∣ u + 1 := Nat.modEq_zero_iff_dvd.mp (by
      rw [hu]
      exact (hpow.add_right 1).trans (by decide))
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hprime).mp hdiv
    omega
  have hexp : s = 4 * (s / 4) := by omega
  have hu5 : u % 5 = 1 := by
    change u ≡ 1 [MOD 5]
    rw [hu, hexp, pow_mul]
    simpa using (show (2 : ℕ) ^ 4 ≡ 1 [MOD 5] by decide).pow (s / 4)
  have hu2 : 2 ∣ u := by
    rw [hu]
    exact dvd_pow_self 2 (by omega)
  have hpow : (2 : ℕ) ^ (u + 2) ≡ 3 [MOD 11] := by
    have e : u + 2 = 10 * ((u + 2) / 10) + 8 := by omega
    conv_lhs => rw [e, pow_add, pow_mul]
    exact (((show (2 : ℕ) ^ 10 ≡ 1 [MOD 11] by decide).pow ((u + 2) / 10)).mul_right
      ((2 : ℕ) ^ 8)).trans (by rw [one_pow, one_mul]; decide)
  exact hpow.symm.dvd'

lemma abundance_gap {Y D : ℚ} (hY : 64 ≤ Y) (hD : Y ^ 2 ≤ D) :
    (8 * Y / (8 * Y - 5)) * (3 * Y / (3 * Y - 1)) <
      ((Y + 1) * D) / (Y * D + 1) := by
  have hpos : 0 < D := by nlinarith [sq_nonneg (Y-64)]
  have hcoef : 24 < Y ^ 2 - 18 * Y + 5 := by
    nlinarith [mul_nonneg (show 0 ≤ Y by linarith) (show 0 ≤ Y - 64 by linarith)]
  have hcoefD := mul_lt_mul_of_pos_right hcoef hpos
  have hD24 := mul_le_mul_of_nonneg_left hD (by norm_num : (0 : ℚ) ≤ 24)
  rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos (by linarith) (by linarith))
    (by positivity)]
  nlinarith only [hcoefD, hD24]


open Finset

lemma cancel_nested_balance {a u t C K : ℕ} (ha : a = u * t) (ht : Odd t)
    (hau : u ≤ a) (hK : 0 < K) {V W : Finset ℕ} (hWV : W ⊆ V)
    (hV : (2 ^ a + 1) * K * (∏ p ∈ V, (p + 1)) =
      2 ^ (a + 1) * C * ∏ p ∈ V, p)
    (hW : (2 ^ u + 1) * K * (∏ p ∈ W, (p + 1)) =
      2 ^ (u + 1) * C * ∏ p ∈ W, p) :
    ∃ F : ℕ, F * (2 ^ u + 1) = 2 ^ u * 2 ^ (a - u) + 1 ∧
      F * (∏ p ∈ V \ W, (p + 1)) = 2 ^ (a - u) * ∏ p ∈ V \ W, p := by
  let T := V \ W
  have split (f : ℕ → ℕ) : (∏ p ∈ V, f p) = (∏ p ∈ W, f p) * ∏ p ∈ T, f p := by
    rw [mul_comm]
    exact (Finset.prod_sdiff hWV).symm
  have hpow : (2 : ℕ) ^ (a + 1) = 2 ^ (u + 1) * 2 ^ (a - u) := by
    rw [← pow_add, show u + 1 + (a - u) = a + 1 by omega]
  have common :
      (K * ∏ p ∈ W, (p + 1)) * ((2 ^ a + 1) * ∏ p ∈ T, (p + 1)) =
        (K * ∏ p ∈ W, (p + 1)) * ((2 ^ u + 1) * (2 ^ (a - u) * ∏ p ∈ T, p)) := by
    calc
      _ = (2 ^ a + 1) * K * (∏ p ∈ V, (p + 1)) := by
        rw [split (fun p => p + 1)]
        ring
      _ = 2 ^ (a + 1) * C * ∏ p ∈ V, p := hV
      _ = (2 ^ (u + 1) * C * ∏ p ∈ W, p) * (2 ^ (a - u) * ∏ p ∈ T, p) := by
        rw [hpow, split (fun p : ℕ => p)]
        ring
      _ = _ := by
        rw [← hW]
        ring
  have hpos : 0 < K * ∏ p ∈ W, (p + 1) :=
    Nat.mul_pos hK (Finset.prod_pos (fun p _ => Nat.succ_pos p))
  have raw := Nat.eq_of_mul_eq_mul_left hpos common
  have hdvd : 2 ^ u + 1 ∣ 2 ^ a + 1 := by
    rw [ha, pow_mul]
    simpa using ht.nat_add_dvd_pow_add_pow (x := (2 : ℕ) ^ u) (y := 1)
  obtain ⟨F, hF⟩ := hdvd
  refine ⟨F, ?_, ?_⟩
  · rw [mul_comm, ← hF, ← pow_add, show u + (a - u) = a by omega]
  · rw [hF] at raw
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ u + 1)
    simpa only [mul_assoc] using raw


/- The path and prime-support lemmas are reused from the LayerBudget reduction credited to PRs 46557 and 65946. -/
theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩

theorem two_pow_of_no_odd_prime {M : ℕ} (h : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ M) :
    ∃ k, M = 2 ^ k := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd M with hk | ⟨p, hp, hpd, hodd⟩
  · exact hk
  · refine absurd hpd (h p hp ?_)
    rintro rfl
    exact absurd hodd (by decide)
theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
    (∏ q∈T,(1+1/(q:ℚ))) =
      ((∏ q∈T,(q+1) : ℕ):ℚ)/((∏ q∈T,q : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h : (0:ℚ)<q := by exact_mod_cast (hT q hq).pos
  field_simp


namespace Generic
open Finset
theorem S_mem {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ V * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ V * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ k * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ V) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * (V * ∏ p ∈ P, (p + 1)) = V * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      V
    rwa [← mul_assoc] at h

end Generic
private theorem point_weight {u r : ℕ} (hr : 2 ≤ r) :
    1 + 1 / (r : ℚ) ≤ (if r + 1 = 2 ^ (u + 1) then ((r : ℚ) + 1) / ((r : ℚ) - 1/4) else ((r : ℚ) + 1) / ((r : ℚ) - 1)) := by
  by_cases hrx : r + 1 = 2 ^ (u + 1)
  · rw [if_pos hrx]
    have h : (2 : ℚ) ≤ r := by exact_mod_cast hr
    rw [show 1 + 1/(r : ℚ) = ((r : ℚ)+1)/r by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  · simpa [hrx] using one_add_le_B hr

private theorem long_step {p r : ℕ} (hp : 2 ≤ p) (hr : 2 ≤ r) (h : 8 * r ≤ p+1) :
    (1 + 1 / (r : ℚ)) * (((p : ℚ)+1)/((p : ℚ)-1)) ≤
      ((r : ℚ)+1)/((r : ℚ)-1/4) := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hrq : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hq : 8*(r : ℚ) ≤ (p : ℚ)+1 := by exact_mod_cast h
  have hdiv : ((p : ℚ)+1)/((p : ℚ)-1) ≤ (r : ℚ)/((r : ℚ)-1/4) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [hq]
  calc
    _ ≤ (1 + 1/(r : ℚ))*((r : ℚ)/((r : ℚ)-1/4)) :=
      mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = _ := by field_simp

private theorem weighted_forest {u s : ℕ} (hs : 3 ≤ s) (hu : u = 2 ^ s)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 11)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    let β (r : ℕ) : ℚ := if r + 1 = 2 ^ (u + 1) then ((r : ℚ) + 1) / ((r : ℚ) - 1/4) else ((r : ℚ) + 1) / ((r : ℚ) - 1)
    ∃ L : Finset ℕ, L ⊆ Q ∧ (∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e) ∧
      (∏ p∈Q,(1+1/(p:ℚ))) ≤ ∏ q∈L,β q := by
  intro β
  classical
  have mod6 (p : ℕ) (hp : p ∈ Q) : p % 6 = 1 := by
    obtain ⟨pr,h2,h3,_⟩ := hQ p hp
    have hnos : ¬3∣p+1 := fun h => (hQ 3 (closed p hp 3 Nat.prime_three (by decide) h)).2.2.1 rfl
    have hnop : ¬3∣p := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp h).symm
    have hodd := Nat.odd_iff.mp (pr.odd_of_ne_two h2)
    rw [Nat.dvd_iff_mod_eq_zero] at hnos hnop
    have hp3 : p % 3 = 1 := by
      have hlt := Nat.mod_lt p (by decide : 0 < 3)
      by_contra h
      have htwo : p % 3 = 2 := by omega
      exact hnos (by norm_num [Nat.add_mod, htwo])
    have hm2 : p % 6 % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6), hodd]
    have hm3 : p % 6 % 3 = 1 := by
      rw [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6), hp3]
    have hm6 := Nat.mod_lt p (by decide : 0 < 6)
    omega
  have long (p r : ℕ) (hp : p ∈ Q) (hr : r ∈ Q) (hq : r+1 = 2^(u+1))
      (hd : r ∣ p+1) : 8*r ≤ p+1 := by
    obtain ⟨k,hk⟩ := hd
    have hm := congrArg (fun n : ℕ => n % 6) hk
    change (p+1)%6 = (r*k)%6 at hm
    rw [Nat.mul_mod, mod6 r hr, one_mul, Nat.mod_mod] at hm
    have hp6 := mod6 p hp
    have hk6 : k%6 = 2 := by omega
    have hkne : k ≠ 2 := by
      intro hk2
      have hrm : r = mersenne (u+1) := by unfold mersenne; omega
      have hpr := Nat.Prime.of_mersenne (hrm ▸ (hQ r hr).1)
      have hpval : p = 2^(u+2)-3 := by
        have hpow : (2 : ℕ)^(u+2) = (r+1)*2 := by
          rw [show u+2=(u+1)+1 by omega,pow_succ,← hq]
        rw [hk2] at hk
        omega
      have hp11 : 11 ∣ p := by
        rw [hpval]
        exact eleven_dvd_small_parent hs hu hpr
      exact (hQ p hp).2.2.2
        ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) (hQ p hp).1).mp hp11).symm
    have hkleast : 8 ≤ k := by omega
    rw [hk, mul_comm 8 r]
    exact Nat.mul_le_mul_left _ hkleast
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let L := Q.filter (fun q => g q ∉ Q)
  have step (p : ℕ) (hp : p∈Q) (hc : g p∈Q) :
      (1+1/(g p:ℚ)) * β p ≤ β (g p) := by
    have hpnot : p+1 ≠ 2^(u+1) := by
      intro he
      have h := (hg p).1
      rw [he] at h
      exact (hQ (g p) hc).2.1 ((Nat.prime_dvd_prime_iff_eq
        (hQ (g p) hc).1 Nat.prime_two).mp ((hQ (g p) hc).1.dvd_of_dvd_pow h))
    rw [show β p = ((p:ℚ)+1)/((p:ℚ)-1) by simp [β,hpnot]]
    by_cases hsx : g p+1=2^(u+1)
    · simp only [β, if_pos hsx]
      exact long_step (hQ p hp).1.two_le (hQ _ hc).1.two_le (long p (g p) hp hc hsx (hg p).1)
    · simp only [β, if_neg hsx]
      exact B_step (hQ _ hc).1.two_le (two_mul_le (hQ _ hc).1 (hQ _ hc).2.1
        (hQ p hp).1 (hQ p hp).2.1 (hg p).1)
  have path := path_bound g (β) Q.card Q rfl
    (fun p hp => (hQ p hp).1.pos)
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2.1 (hQ p hp).1 (hQ p hp).2.1 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => point_weight (hQ p hp).1.two_le) step
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hqQ,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hqQ (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hqQ).1,two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  exact ⟨L,Finset.filter_subset ..,hleaves,path⟩

private theorem geometric_product_bound {v : ℚ} (hv : 8 ≤ v) :
    ∀ (n : ℕ) (T : Finset ℕ) (i : ℕ), T.card = n → (∀ j ∈ T, i ≤ j) →
      (∏ j ∈ T, (v * 4^j)/(v * 4^j - 2)) ≤ (v * 4^i)/(v * 4^i - 8/3) := by
  have hv0 : 0 ≤ v := by linarith
  have hv8 (j : ℕ) : 8 ≤ v * 4^j := by
    calc
      _ ≤ v := hv
      _ = v * 4^0 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤4) (Nat.zero_le j)) hv0
  intro n
  induction n with
  | zero =>
    intro T i hT _
    have h := hv8 i
    rw [Finset.card_eq_zero.mp hT, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro T i hT hmin
    have hn : T.Nonempty := Finset.card_pos.mp (by omega)
    let j := T.min' hn
    have hj : j ∈ T := T.min'_mem hn
    have hrest : ∀ k ∈ T.erase j, j+1 ≤ k := by
      intro k hk
      have hle : j ≤ k := T.min'_le k (Finset.mem_of_mem_erase hk)
      have hne := Finset.ne_of_mem_erase hk
      omega
    have hb := ih (T.erase j) (j+1)
      (by rw [Finset.card_erase_of_mem hj, hT]; rfl) hrest
    let X : ℚ := v * 4^j
    let Y : ℚ := v * 4^i
    have hX : 8 ≤ X := hv8 j
    have hY : 8 ≤ Y := hv8 i
    have hYX : Y ≤ X :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hmin j hj)) hv0
    have hpow : v * (4:ℚ)^(j+1) = 4 * X := by dsimp [X]; rw [pow_succ]; ring
    rw [hpow] at hb
    rw [← Finset.mul_prod_erase T _ hj]
    change X/(X-2)*(∏ k ∈ T.erase j, (v*4^k)/(v*4^k-2)) ≤ Y/(Y-8/3)
    calc
      _ ≤ X/(X-2)*(4*X/(4*X-8/3)) :=
        mul_le_mul_of_nonneg_left hb (div_nonneg (by linarith) (by linarith))
      _ ≤ X/(X-8/3) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith))
          (by linarith)]
        nlinarith only [hX]
      _ ≤ Y/(Y-8/3) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith only [hYX]

private theorem other_leaf_bound {u : ℕ} (hu : 3 ≤ u) (heu : Even u)
    (L : Finset ℕ)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^u < q ∧ q+1 ≠ 2^(u+1) ∧ ∃ e, q+1 = 2^e) :
    let β (r : ℕ) : ℚ := if r + 1 = 2 ^ (u + 1) then ((r : ℚ) + 1) / ((r : ℚ) - 1/4) else ((r : ℚ) + 1) / ((r : ℚ) - 1)
    (∏ q ∈ L, β q) ≤ (3*(2:ℚ)^u)/(3*(2:ℚ)^u-1) := by
  intro β
  classical
  have exponents : ∀ q ∈ L, ∃ j : ℕ, q+1=(8*2^u)*4^j := by
    intro q hq
    obtain ⟨hqpr,hfar,hn,e,he⟩ := leaves q hq
    have hlt : u < e := by
      by_contra! h
      have hp := Nat.pow_le_pow_right (by decide : 0<2) h
      omega
    have hne : e ≠ u+1 := fun h => hn (he.trans (congrArg (fun k : ℕ => 2^k) h))
    have hm : q = mersenne e := by unfold mersenne; omega
    have hodd := Nat.odd_iff.mp ((Nat.Prime.of_mersenne (hm ▸ hqpr)).odd_of_ne_two (by omega))
    have heven := Nat.even_iff.mp heu
    let j := (e-u-3)/2
    have hj : e = u+3+2*j := by dsimp [j]; omega
    refine ⟨j,?_⟩
    rw [he,hj,pow_add,pow_add,pow_mul]
    norm_num
    ring
  choose! J hJ using exponents
  let v : ℚ := 8*(2:ℚ)^u
  let weight (j : ℕ) : ℚ := (v*4^j)/(v*4^j-2)
  have hinj : Set.InjOn J L := by
    intro p hp q hq he
    have h := hJ p hp
    rw [he, ← hJ q hq] at h
    omega
  have one : (1:ℚ) ≤ (2:ℚ)^u := by
    simpa only [pow_zero] using (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (Nat.zero_le u))
  have hv : 8 ≤ v := by dsimp [v]; linarith
  calc
    _ = ∏ q ∈ L, weight (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have h : (q:ℚ)+1=v*4^(J q) := by dsimp [v]; exact_mod_cast hJ q hq
      have h' : (q:ℚ)-1=v*4^(J q)-2 := by linarith
      simp only [β, if_neg (leaves q hq).2.2.1, weight, h, h']
    _ = ∏ j ∈ L.image J, weight j := (Finset.prod_image hinj).symm
    _ ≤ v/(v-8/3) := by
      simpa [weight] using geometric_product_bound hv (L.image J).card (L.image J) 0 rfl
        (fun j _ => Nat.zero_le j)
    _ = _ := by
      dsimp [v]
      field_simp
      <;> ring

private theorem pure_balance_impossible {s u a F : ℕ} (hs : 3 ≤ s) (hu : u = 2^s)
    (ha : 3*u ≤ a) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 11)
    (source : F*(2^u+1) = 2^u*2^(a-u)+1)
    (balance : F*(∏ p ∈ Q, (p+1)) = 2^(a-u)*(∏ p ∈ Q, p)) : False := by
  classical
  let Y : ℚ := 2^u
  let D : ℚ := 2^(a-u)
  let A : ℚ := ∏ p ∈ Q, (1+1/(p:ℚ))
  let β (r : ℕ) : ℚ := if r + 1 = 2 ^ (u + 1) then ((r : ℚ) + 1) / ((r : ℚ) - 1/4) else ((r : ℚ) + 1) / ((r : ℚ) - 1)
  have hu8 : 8 ≤ u := by
    rw [hu]
    exact Nat.pow_le_pow_right (by decide : 0<2) hs
  have hY : 64 ≤ Y := by
    change (64:ℚ) ≤ (2:ℚ)^u
    rw [show (64:ℚ) = 2^6 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have heu : Even u := by
    apply Nat.even_iff.mpr
    apply Nat.dvd_iff_mod_eq_zero.mp
    rw [hu]
    exact dvd_pow_self 2 (by omega)
  have hD : Y^2 ≤ D := by
    change (((2:ℚ)^u)^2) ≤ 2^(a-u)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hsource : (F:ℚ)*(Y+1) = Y*D+1 := by
    dsimp [Y,D]
    exact_mod_cast source
  have hab : A*(F:ℚ) = D := by
    have pos : (0:ℚ) < ((∏ p ∈ Q, p : ℕ):ℚ) := by
      exact_mod_cast (Finset.prod_pos (fun p hp => (hQ p hp).1.pos))
    change (∏ p ∈ Q, (1+1/(p:ℚ))) * (F:ℚ) = D
    rw [abundance (fun p hp => (hQ p hp).1), div_mul_eq_mul_div]
    apply (div_eq_iff pos.ne').mpr
    rw [mul_comm _ (F:ℚ)]
    dsimp [D]
    exact_mod_cast balance
  have hratio : A = ((Y+1)*D)/(Y*D+1) := by
    have hp : 0 < Y*D+1 := by dsimp [Y,D]; positivity
    apply (eq_div_iff hp.ne').mpr
    rw [← hsource]
    calc
      _ = (A*F)*(Y+1) := by ring
      _ = _ := by rw [hab]; ring
  have hlt : A < (Y+1)/Y := by
    have hp : 0 < Y*D+1 := by dsimp [Y,D]; positivity
    rw [hratio, div_lt_div_iff₀ hp (by linarith)]
    nlinarith
  have hfar (q : ℕ) (hq : q ∈ Q) : 2^u < q := by
    by_contra! hle
    have hq0 : (0:ℚ) < q := by exact_mod_cast (hQ q hq).1.pos
    have hqY : (q:ℚ) ≤ Y := by dsimp [Y]; exact_mod_cast hle
    have hqA : 1+1/(q:ℚ) ≤ A := by
      dsimp [A]
      rw [← Finset.mul_prod_erase Q (fun p : ℕ => (1:ℚ)+1/(p:ℚ)) hq]
      exact le_mul_of_one_le_right (by positivity)
        (Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity)))
    have hyq := one_div_le_one_div_of_le hq0 hqY
    have hy : (Y+1)/Y = 1+1/Y := by field_simp
    linarith only [hlt, hqA, hyq, hy]
  have hbal : F*1*(∏ p ∈ Q,(p+1)) = 2^(a-u)*1*(∏ p ∈ Q,p) := by simpa using balance
  have hf := Generic.facts (N := (∅ : Finset ℕ)) (fun p hp => ⟨(hQ p hp).1,(hQ p hp).2.1⟩)
    (fun _ hpr hh => (hpr.not_dvd_one hh).elim) hbal
  obtain ⟨L,hL,leaves,hpath⟩ := weighted_forest hs hu Q hQ
    (fun p hp q hpr hq2 hdiv => hf.1 q hpr hq2 (Finset.notMem_empty q) p hp hdiv)
    (fun q hq p hp r hr hd he =>
      hf.2.2.1 q (hQ q hq).1 (hQ q hq).2.1 (Finset.notMem_empty q) p hp r hr hd he)
  let r : ℕ := 2^(u+1)-1
  have hr : r+1=2^(u+1) := by
    dsimp [r]
    have hpos : 0 < (2:ℕ)^(u+1) := by positivity
    omega
  have hback := other_leaf_bound (by omega : 3 ≤ u) heu (L.erase r) (by
    intro p hp
    have hmem := Finset.mem_of_mem_erase hp
    refine ⟨(leaves p hmem).1,hfar p (hL hmem),?_,(leaves p hmem).2⟩
    intro h
    exact (Finset.ne_of_mem_erase hp) (by omega))
  have hback' : (∏ p ∈ L.erase r, β p) ≤ 3*Y/(3*Y-1) := hback
  have hfront : β r = 8*Y/(8*Y-5) := by
    simp only [β, if_pos hr]
    have h : (r:ℚ)+1=(2:ℚ)^(u+1) := by exact_mod_cast hr
    rw [pow_succ] at h
    change (r:ℚ)+1 = Y*2 at h
    have eq : (r:ℚ)=2*Y-1 := by linarith
    rw [eq]
    field_simp
    <;> ring
  have hlim : (∏ p ∈ L, β p) ≤ (8*Y/(8*Y-5))*(3*Y/(3*Y-1)) := by
    by_cases hmem : r ∈ L
    · rw [← Finset.mul_prod_erase L (β) hmem, hfront]
      exact mul_le_mul_of_nonneg_left hback' (div_nonneg (by linarith) (by linarith))
    · rw [Finset.erase_eq_of_notMem hmem] at hback'
      have hf1 : (1:ℚ) ≤ 8*Y/(8*Y-5) := (le_div_iff₀ (by linarith)).mpr (by linarith)
      have hn : 0 ≤ 3*Y/(3*Y-1) := div_nonneg (by linarith) (by linarith)
      exact hback'.trans (by simpa using mul_le_mul_of_nonneg_right hf1 hn)
  have hgap := abundance_gap hY hD
  rw [← hratio] at hgap
  exact (not_lt_of_ge (hpath.trans hlim)) hgap

theorem no_nested_even_extension {a u t s C K : ℕ} (hs : 3 ≤ s) (hu : u=2^s)
    (ha : a=u*t) (ht : Odd t) (ht1 : 1<t) (hK : 0<K)
    {V W : Finset ℕ} (hWV : W ⊆ V)
    (hpr : ∀ p ∈ V, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 11)
    (hV : (2^a+1)*K*(∏ p ∈ V,(p+1)) = 2^(a+1)*C*(∏ p ∈ V,p))
    (hW : (2^u+1)*K*(∏ p ∈ W,(p+1)) = 2^(u+1)*C*(∏ p ∈ W,p)) : False := by
  have hthree : 3*u ≤ a := by
    have hmod := Nat.odd_iff.mp ht
    have h3 : 3 ≤ t := by omega
    rw [ha, mul_comm 3 u]
    exact Nat.mul_le_mul_left _ h3
  obtain ⟨F,hF,hbalance⟩ := cancel_nested_balance ha ht (by omega) hK hWV hV hW
  exact pure_balance_impossible hs hu hthree (V \ W)
    (fun p hp => hpr p (Finset.mem_sdiff.mp hp).1) hF hbalance


end OMA.NestedOddQuotient

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H2_R2

open Finset

def H1 : Prop :=
  ∃M:ℕ, ∀(a q:ℕ)(V:Finset ℕ),
    let K := (q+1)/43
    let P := (K.primeFactors.erase 2).erase 3
    let B (u:ℕ) (W:Finset ℕ) := (2^u+1)*2^19*K*(∏p∈W,(p+1))=2^(u+1)*(3^8*q)*(∏p∈W,p)
    q.Prime → (q=1031 ∨ 2063≤q) → 43∣q+1 → ¬43∣(q+1)/43 → ¬11∣q+1 →
    16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    Odd a →
    (∀p∈V,p.Prime ∧ p∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ) ∧ p≠q) →
    (¬11∣2^a+1 ∧ ¬43∣2^a+1) →
    B a V →
    (∀p∈V,¬11∣p+1 ∧ ¬43∣p+1) → (23∈V ∨ 31∈V ∨ 47∈V) → 
    (q+1=43*2^(K.factorization 2)*3^(K.factorization 3)*(∏r∈P,r) ∧
      (∀r∈P,r∈V ∧ K.factorization r=1 ∧ ¬r∣2^a+1 ∧ ∀p∈V,¬r∣p+1) ∧
      (let m:=P.card-(8-K.factorization 3-(2^a+1).factorization 3); 2^(m*(m+3))≤∏r∈P,r) ∧
      (∀u t:ℕ,14≤u → u<a → a=u*t → Odd t → (∃W⊆V,B u W) ∧ (q∣2^a+1 ↔ q∣2^u+1))) →
    (q∣2^a+1 ∧ q%8≠7 ∧ q≠2^a+1 ∧ 3*q≠2^a+1 ∧
      (Odd a → a.Prime ∧ 2*a∣q-1 ∧ ∃r∈V,r≠q ∧ q*r∣(2^a+1)/3 ∧ 2*a∣r-1) ∧
      (∀h:ℕ,3≤h → 2^h∣a → 2^(h+2)∣q-1) ∧ (1048576∣a → 20384317441≤q)) → a≤M

def H2 : Prop :=
  ∃M:ℕ, ∀(a q:ℕ)(V:Finset ℕ),
    let K := (q+1)/43
    let P := (K.primeFactors.erase 2).erase 3
    let B (u:ℕ) (W:Finset ℕ) := (2^u+1)*2^19*K*(∏p∈W,(p+1))=2^(u+1)*(3^8*q)*(∏p∈W,p)
    q.Prime → (q=1031 ∨ 2063≤q) → 43∣q+1 → ¬43∣(q+1)/43 → ¬11∣q+1 →
    16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (∃ s : ℕ, 20 ≤ s ∧ a = 2^s) →
    (∀p∈V,p.Prime ∧ p∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ) ∧ p≠q) →
    (¬11∣2^a+1 ∧ ¬43∣2^a+1) →
    B a V →
    (∀p∈V,¬11∣p+1 ∧ ¬43∣p+1) → (23∈V ∨ 31∈V ∨ 47∈V) → 
    (q+1=43*2^(K.factorization 2)*3^(K.factorization 3)*(∏r∈P,r) ∧
      (∀r∈P,r∈V ∧ K.factorization r=1 ∧ ¬r∣2^a+1 ∧ ∀p∈V,¬r∣p+1) ∧
      (let m:=P.card-(8-K.factorization 3-(2^a+1).factorization 3); 2^(m*(m+3))≤∏r∈P,r) ∧
      (∀u t:ℕ,14≤u → u<a → a=u*t → Odd t → (∃W⊆V,B u W) ∧ (q∣2^a+1 ↔ q∣2^u+1))) →
    (q∣2^a+1 ∧ q%8≠7 ∧ q≠2^a+1 ∧ 3*q≠2^a+1 ∧
      (Odd a → a.Prime ∧ 2*a∣q-1 ∧ ∃r∈V,r≠q ∧ q*r∣(2^a+1)/3 ∧ 2*a∣r-1) ∧
      (∀h:ℕ,3≤h → 2^h∣a → 2^(h+2)∣q-1) ∧ (1048576∣a → 20384317441≤q)) → a≤M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1.H2 := by
  rintro ⟨Mo, odd_bound⟩ ⟨Me, even_bound⟩
  refine ⟨max Mo Me, ?_⟩
  intro a q V K P B hq hqrange h43 h43once h11q ha hblocked hcase hV hseed hbalance hcuts hsmall hshape hdirect
  rcases hcase with ho | he
  · exact (odd_bound a q V hq hqrange h43 h43once h11q ha hblocked ho hV hseed hbalance
      hcuts hsmall hshape hdirect).trans (le_max_left _ _)
  · let s := a.factorization 2
    let u : ℕ := 2^s
    let t := ordCompl[2] a
    have hs : 20 ≤ s :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : a ≠ 0)).mp (show 2^20 ∣ a from he)
    have haeq : a=u*t := (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
    have htodd : Odd t := by
      apply Nat.not_even_iff_odd.mp
      intro ht
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : a ≠ 0) (even_iff_two_dvd.mp ht)
    by_cases ht : t=1
    · have hp : a=2^s := by simpa [ht,u] using haeq
      exact (even_bound a q V hq hqrange h43 h43once h11q ha hblocked ⟨s,hs,hp⟩ hV
        hseed hbalance hcuts hsmall hshape hdirect).trans (le_max_right _ _)
    · exfalso
      have ht1 : 1<t := by
        obtain ⟨k, hk⟩ := htodd
        omega
      have hu14 : 14≤u := (by decide : 14≤2^20).trans (Nat.pow_le_pow_right (by decide) hs)
      have hul : u<a := by
        calc
          u = u * 1 := (Nat.mul_one _).symm
          _ < u * t := Nat.mul_lt_mul_of_pos_left ht1 (by omega)
          _ = a := haeq.symm
      obtain ⟨W,hWV,hW⟩ := (hshape.2.2.2 u t hu14 hul haeq htodd).1
      have hk : 0<K := by
        dsimp [K]
        rcases hqrange with heq | hl <;> omega
      have hpr : ∀ p∈V, p.Prime ∧ p≠2 ∧ p≠3 ∧ p≠11 := by
        intro p hp
        obtain ⟨pp, hnot, _⟩ := hV p hp
        refine ⟨pp, fun h => hnot (by simp [h]), fun h => hnot (by simp [h]),
          fun h => hnot (by simp [h])⟩
      have hK : 0 < (2:ℕ)^19*K := Nat.mul_pos (by decide) hk
      exact OMA.NestedOddQuotient.no_nested_even_extension (C := 3^8 * q) (by omega : 3 ≤ s) rfl haeq htodd ht1 hK
        hWV hpr (by simpa only [B, mul_assoc] using hbalance) (by simpa only [B, mul_assoc] using hW)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H2_R2
