import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.HLaux

open Finset

/-- Counting through the Chinese remainder theorem. -/
theorem crt_count (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred (fun x => P x ∧ Q x)]
    (hP : ∀ x, P x ↔ P (x % m)) (hQ : ∀ x, Q x ↔ Q (x % n)) :
    ((range (m * n)).filter (fun x => P x ∧ Q x)).card =
      ((range m).filter P).card * ((range n).filter Q).card := by
  rw [← card_product]
  apply card_bij (fun x _ => (x % m, x % n))
  · intro x hx
    rw [mem_filter] at hx
    rw [mem_product, mem_filter, mem_filter, mem_range, mem_range]
    exact ⟨⟨Nat.mod_lt _ hm, (hP x).mp hx.2.1⟩, ⟨Nat.mod_lt _ hn, (hQ x).mp hx.2.2⟩⟩
  · intro x hx y hy h
    rw [mem_filter, mem_range] at hx hy
    rw [Prod.mk.injEq] at h
    have h1 : x ≡ y [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨h.1, h.2⟩
    unfold Nat.ModEq at h1
    rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at h1
  · rintro ⟨u, v⟩ huv
    rw [mem_product, mem_filter, mem_filter, mem_range, mem_range] at huv
    obtain ⟨⟨hu, hPu⟩, ⟨hv, hQv⟩⟩ := huv
    have hc1 : (Nat.chineseRemainder co u v : ℕ) % m = u := by
      have h := (Nat.chineseRemainder co u v).2.1
      unfold Nat.ModEq at h
      rw [h, Nat.mod_eq_of_lt hu]
    have hc2 : (Nat.chineseRemainder co u v : ℕ) % n = v := by
      have h := (Nat.chineseRemainder co u v).2.2
      unfold Nat.ModEq at h
      rw [h, Nat.mod_eq_of_lt hv]
    refine ⟨(Nat.chineseRemainder co u v : ℕ), ?_, ?_⟩
    · rw [mem_filter, mem_range]
      exact ⟨Nat.chineseRemainder_lt_mul co u v hm.ne' hn.ne',
        (hP _).mpr (by rw [hc1]; exact hPu), (hQ _).mpr (by rw [hc2]; exact hQv)⟩
    · rw [hc1, hc2]

/-- Number of roots of `(x + a) * (x + b)` modulo `q`. -/
def R (a b q : ℕ) : ℕ := ((range q).filter (fun x => q ∣ (x + a) * (x + b))).card

theorem Q_per (a b q x : ℕ) :
    q ∣ (x + a) * (x + b) ↔ q ∣ (x % q + a) * (x % q + b) := by
  have h : (x % q + a) * (x % q + b) ≡ (x + a) * (x + b) [MOD q] :=
    ((Nat.mod_modEq x q).add_right a).mul ((Nat.mod_modEq x q).add_right b)
  exact (h.dvd_iff (dvd_refl q)).symm

theorem R_mul (a b m n : ℕ) (hm : 0 < m) (hn : 0 < n) (co : m.Coprime n) :
    R a b (m * n) = R a b m * R a b n := by
  unfold R
  rw [← crt_count m n hm hn co (fun x => m ∣ (x + a) * (x + b)) (fun x => n ∣ (x + a) * (x + b))
    (Q_per a b m) (Q_per a b n)]
  congr 1
  apply filter_congr
  intro x _
  exact ⟨fun h => ⟨dvd_trans (dvd_mul_right m n) h, dvd_trans (dvd_mul_left n m) h⟩,
    fun h => co.mul_dvd_of_dvd_of_dvd h.1 h.2⟩

theorem dvd_small (p x a : ℕ) (hx : x < p) (ha : a < p) (h : p ∣ x + a) :
    x + a = 0 ∨ x + a = p := by
  obtain ⟨c, hc⟩ := h
  rcases c with _ | _ | c
  · left; simpa using hc
  · right; simpa using hc
  · exfalso
    have : p * (c + 1 + 1) = p * c + 2 * p := by ring
    nlinarith [Nat.zero_le (p * c)]

theorem R_prime (a b p : ℕ) (hab : a ≠ b) (hp : p.Prime) (hlt : a + b < p) : R a b p = 2 := by
  unfold R
  have hp0 := hp.pos
  have key : (range p).filter (fun x => p ∣ (x + a) * (x + b))
      = {(if a = 0 then 0 else p - a), (if b = 0 then 0 else p - b)} := by
    ext x
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hx, hd⟩
      rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
      · left
        rcases dvd_small p x a hx (by omega) h with h | h <;> split_ifs <;> omega
      · right
        rcases dvd_small p x b hx (by omega) h with h | h <;> split_ifs <;> omega
    · rintro (h | h)
      · refine ⟨by split_ifs at h <;> omega, dvd_mul_of_dvd_left ?_ _⟩
        split_ifs at h with h0
        · subst h; subst h0; exact dvd_zero p
        · have : x + a = p := by omega
          rw [this]
      · refine ⟨by split_ifs at h <;> omega, dvd_mul_of_dvd_right ?_ _⟩
        split_ifs at h with h0
        · subst h; subst h0; exact dvd_zero p
        · have : x + b = p := by omega
          rw [this]
  rw [key, card_pair]
  split_ifs <;> omega

theorem R_sqfree (a b : ℕ) (hab : a ≠ b) : ∀ q : ℕ, q ≠ 0 → Squarefree q →
    (∀ p, p.Prime → p ∣ q → a + b < p) → R a b q = 2 ^ q.primeFactors.card := by
  intro q
  induction q using Nat.recOnPrimeCoprime with
  | zero => intro h; exact absurd rfl h
  | prime_pow p n hp =>
    intro _ hsq hpr
    rcases n with _ | _ | n
    · simp [R]
    · rw [pow_one, R_prime a b p hab hp (hpr p hp (by simp)), hp.primeFactors]
      simp
    · exfalso
      have hd : p * p ∣ p ^ (n + 1 + 1) := ⟨p ^ n, by ring⟩
      have hu := hsq p hd
      rw [Nat.isUnit_iff] at hu
      exact hp.one_lt.ne' hu
  | coprime m n hm hn co ihm ihn =>
    intro _ hsq hpr
    have hm0 : m ≠ 0 := by omega
    have hn0 : n ≠ 0 := by omega
    rw [R_mul a b m n (by omega) (by omega) co,
      ihm hm0 (Squarefree.of_mul_left hsq) (fun p hp hd => hpr p hp (dvd_mul_of_dvd_left hd n)),
      ihn hn0 (Squarefree.of_mul_right hsq) (fun p hp hd => hpr p hp (dvd_mul_of_dvd_right hd m)),
      Nat.Coprime.primeFactors_mul co, card_union_of_disjoint co.disjoint_primeFactors, pow_add]

theorem unit_count (W : ℕ) (hW : 0 < W) (r : ZMod W) :
    ((range W).filter (fun x : ℕ => (x : ZMod W) = r)).card = 1 := by
  have : NeZero W := ⟨hW.ne'⟩
  have key : (range W).filter (fun x : ℕ => (x : ZMod W) = r) = {r.val} := by
    ext x
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨hx, rfl⟩
      exact (ZMod.val_natCast_of_lt hx).symm
    · rintro rfl
      exact ⟨ZMod.val_lt r, ZMod.natCast_zmod_val r⟩
  rw [key, card_singleton]

theorem core (a b W q : ℕ) (hab : a ≠ b) (hW : 0 < W)
    (hp : ∀ p, p.Prime → p ≤ a + b → p ∣ W) (r : ZMod W) (hq : 0 < q) (hsq : Squarefree q)
    (hc : q.Coprime W)
    [DecidablePred (fun x : ℕ => (x : ZMod W) = r ∧ q ∣ (x + a) * (x + b))] :
    ((range (W * q)).filter (fun x : ℕ =>
      (x : ZMod W) = r ∧ q ∣ (x + a) * (x + b))).card = 2 ^ q.primeFactors.card := by
  rw [crt_count W q hW hq hc.symm (fun x : ℕ => (x : ZMod W) = r)
    (fun x => q ∣ (x + a) * (x + b)) (fun x => by rw [ZMod.natCast_mod]) (Q_per a b q),
    unit_count W hW r, one_mul]
  have h := R_sqfree a b hab q hq.ne' hsq (fun p hpp hd => by
    by_contra hle
    have hpW := hp p hpp (by omega)
    have h1 : p ∣ Nat.gcd q W := Nat.dvd_gcd hd hpW
    rw [hc] at h1
    exact hpp.one_lt.ne' (Nat.dvd_one.mp h1))
  exact h

end OMA.HLaux

open OMA.HLaux in
theorem OMA.solution : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro k m hm i₁ i₂ hi W hW hp r q hq hsq hc
  exact core (m i₁) (m i₂) W q (fun h => hi (hm h)) hW hp r hq hsq hc
