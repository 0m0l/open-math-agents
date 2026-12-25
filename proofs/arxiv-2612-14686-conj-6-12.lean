import OMAStatements.S_arxiv_2612_14686_conj_6_12
import Mathlib

/-!
Sarmah–Kalita Conjecture 6.12. Write c(N) = T(N) - 2D(N), where T counts x² + ab = N and D the
solutions with x odd. Odd quadruples ab + cd = 2ⁿ show D(2ⁿ) ≡ 2 (mod 4); recurrences for T(4M) and
for the solutions with a odd then give c(2ⁿ) mod 4 by induction in steps of two.

Agent: claude-code
Model: claude-opus-5-5
-/

namespace C612

open Finset

lemma card_swap {α : Type*} (s : Finset α) (R P : α → Prop) [DecidablePred R] [DecidablePred P]
    (f : α → α) (hf : ∀ x ∈ s, R x → f x ∈ s ∧ R (f x) ∧ (P (f x) ↔ ¬ P x) ∧ f (f x) = x)
    (hPR : ∀ x ∈ s, P x → R x) :
    (s.filter R).card = 2 * (s.filter P).card := by
  have h1 := card_filter_add_card_filter_not (s := s.filter R) P
  rw [filter_filter, filter_filter] at h1
  have h2 : s.filter (fun x => R x ∧ P x) = s.filter P :=
    filter_congr (fun x hx => ⟨fun h => h.2, fun h => ⟨hPR x hx h, h⟩⟩)
  have h3 : (s.filter (fun x => R x ∧ ¬ P x)).card = (s.filter P).card := by
    apply card_nbij' f f
    · intro x hx
      simp only [mem_coe, mem_filter] at hx ⊢
      obtain ⟨h1, -, h3, -⟩ := hf x hx.1 hx.2.1
      exact ⟨h1, h3.2 hx.2.2⟩
    · intro x hx
      simp only [mem_coe, mem_filter] at hx ⊢
      obtain ⟨h1, h2, h3, -⟩ := hf x hx.1 (hPR x hx.1 hx.2)
      exact ⟨h1, h2, fun h => h3.1 h hx.2⟩
    · intro x hx
      simp only [mem_coe, mem_filter] at hx
      exact (hf x hx.1 hx.2.1).2.2.2
    · intro x hx
      simp only [mem_coe, mem_filter] at hx
      exact (hf x hx.1 (hPR x hx.1 hx.2)).2.2.2
  rw [h2] at h1
  omega

lemma odd_mul {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (a % 4 = b % 4 ∧ a * b % 4 = 1) ∨ (a % 4 ≠ b % 4 ∧ a * b % 4 = 3) := by
  have h1 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have h2 : b % 4 = 1 ∨ b % 4 = 3 := by omega
  rw [Int.mul_emod]
  rcases h1 with h | h <;> rcases h2 with h' | h' <;> simp [h, h']

lemma mul_four {a b : ℤ} (ha : a % 2 = 1) (h : a * b % 4 = 0) : b % 4 = 0 := by
  have h1 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  have h2 : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rw [Int.mul_emod] at h
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> simp [h1, h2] at h ⊢

lemma sq_even {x : ℤ} (hx : x % 2 = 0) : x * x % 4 = 0 := by
  obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
  have : 2 * y * (2 * y) = 4 * (y * y) := by ring
  omega

lemma odd_of_mul {a b : ℤ} (h : a * b % 2 = 1) : a % 2 = 1 ∧ b % 2 = 1 := by
  have h1 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have h2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rw [Int.mul_emod] at h
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2] at h ⊢

/-! Quadruples. -/

noncomputable def Qs (N : ℤ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N).filter fun p =>
    p.1 % 2 = 1 ∧ p.2.1 % 2 = 1 ∧ p.2.2.1 % 2 = 1 ∧ p.2.2.2 % 2 = 1 ∧
      p.1 * p.2.1 + p.2.2.1 * p.2.2.2 = N

lemma mem_Qs {N a b c d : ℤ} : (a, b, c, d) ∈ Qs N ↔
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ c % 2 = 1 ∧ d % 2 = 1 ∧
      a * b + c * d = N := by
  simp only [Qs, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, ⟨h4, -⟩⟩, h⟩
    exact ⟨by omega, by omega, by omega, by omega, h⟩
  · rintro ⟨h1, h2, h3, h4, h⟩
    have e := h.2.2.2.2
    refine ⟨⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩, h⟩ <;>
      nlinarith [mul_pos h1 h2, mul_pos h3 h4]

/-- In a quadruple for `N ≡ 0 (mod 4)`, exactly one of `a ≡ b`, `c ≡ d` holds mod 4. -/
lemma Q_res {N a b c d : ℤ} (hN : N % 4 = 0) (h : (a, b, c, d) ∈ Qs N) :
    (a % 4 = b % 4 ↔ c % 4 ≠ d % 4) ∧ (b % 4 = d % 4 ↔ a % 4 ≠ c % 4) ∧
      a * b % 2 = 1 ∧ c * d % 2 = 1 := by
  rw [mem_Qs] at h
  obtain ⟨-, -, -, -, ha, hb, hc, hd, e⟩ := h
  have := odd_mul ha hb
  have := odd_mul hc hd
  omega


lemma card_split {α : Type*} (s : Finset α) (R P : α → Prop) [DecidablePred R] [DecidablePred P] :
    (s.filter R).card = (s.filter (fun x => R x ∧ P x)).card +
      (s.filter (fun x => R x ∧ ¬ P x)).card := by
  rw [← card_filter_add_card_filter_not (s := s.filter R) P, filter_filter, filter_filter]

lemma card_congr' {α : Type*} (s : Finset α) (R P : α → Prop) [DecidablePred R] [DecidablePred P]
    (h : ∀ x ∈ s, R x ↔ P x) : (s.filter R).card = (s.filter P).card := by
  rw [filter_congr h]

lemma Q_half {N : ℤ} (hN : N % 4 = 0) :
    (Qs N).card = 2 * ((Qs N).filter fun p => p.1 * p.2.1 < p.2.2.1 * p.2.2.2).card := by
  rw [← card_swap (Qs N) (fun _ => True) _ (fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1)), filter_true_of_mem (fun _ _ => trivial)]
  · rintro ⟨a, b, c, d⟩ h -
    obtain ⟨-, -, r3, r4⟩ := Q_res hN h
    rw [mem_Qs] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, e⟩ := h
    refine ⟨?_, trivial, ?_, rfl⟩
    · rw [mem_Qs]; refine ⟨h3, h4, h1, h2, h7, h8, h5, h6, by linarith⟩
    · simp only; omega
  · intros; trivial

lemma Q_X {N : ℤ} (hN : N % 4 = 0) :
    (Qs N).card = 4 * ((Qs N).filter fun p => p.2.2.1 % 4 = 1 ∧ p.2.2.2 % 4 = 3).card := by
  have s1 : (Qs N).card = 2 * ((Qs N).filter fun p => p.2.2.1 % 4 ≠ p.2.2.2 % 4).card := by
    rw [← card_swap (Qs N) (fun _ => True) _ (fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1)), filter_true_of_mem (fun _ _ => trivial)]
    · rintro ⟨a, b, c, d⟩ h -
      obtain ⟨r1, -, -, -⟩ := Q_res hN h
      rw [mem_Qs] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, e⟩ := h
      refine ⟨?_, trivial, ?_, rfl⟩
      · rw [mem_Qs]; refine ⟨h3, h4, h1, h2, h7, h8, h5, h6, by linarith⟩
      · simp only; omega
    · intros; trivial
  have s2 : ((Qs N).filter fun p => p.2.2.1 % 4 ≠ p.2.2.2 % 4).card =
      2 * ((Qs N).filter fun p => p.2.2.1 % 4 = 1 ∧ p.2.2.2 % 4 = 3).card := by
    apply card_swap _ _ _ (fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1))
    · rintro ⟨a, b, c, d⟩ h hR
      rw [mem_Qs] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, e⟩ := h
      simp only at hR ⊢
      refine ⟨?_, by omega, by omega, trivial⟩
      rw [mem_Qs]; exact ⟨h1, h2, h4, h3, h5, h6, h8, h7, by linarith [mul_comm c d]⟩
    · rintro ⟨a, b, c, d⟩ - h; simp only at h ⊢; omega
  omega

lemma Q_H {N : ℤ} (hN : N % 4 = 0) :
    (Qs N).card = 4 * ((Qs N).filter fun p => p.2.1 % 4 = p.2.2.2 % 4 ∧ p.2.2.1 < p.1).card := by
  have s1 : (Qs N).card = 2 * ((Qs N).filter fun p => p.2.1 % 4 = p.2.2.2 % 4).card := by
    rw [← card_swap (Qs N) (fun _ => True) _ (fun p => (p.2.1, p.1, p.2.2.2, p.2.2.1)), filter_true_of_mem (fun _ _ => trivial)]
    · rintro ⟨a, b, c, d⟩ h -
      obtain ⟨-, r2, -, -⟩ := Q_res hN h
      rw [mem_Qs] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, e⟩ := h
      refine ⟨?_, trivial, ?_, rfl⟩
      · rw [mem_Qs]
        exact ⟨h2, h1, h4, h3, h6, h5, h8, h7, by linarith [mul_comm a b, mul_comm c d]⟩
      · simp only; omega
    · intros; trivial
  have s2 : ((Qs N).filter fun p => p.2.1 % 4 = p.2.2.2 % 4).card =
      2 * ((Qs N).filter fun p => p.2.1 % 4 = p.2.2.2 % 4 ∧ p.2.2.1 < p.1).card := by
    apply card_swap _ _ _ (fun p => (p.2.2.1, p.2.2.2, p.1, p.2.1))
    · rintro ⟨a, b, c, d⟩ h hR
      obtain ⟨-, r2, -, -⟩ := Q_res hN h
      rw [mem_Qs] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, e⟩ := h
      simp only at hR ⊢
      refine ⟨?_, by omega, by omega, trivial⟩
      rw [mem_Qs]; exact ⟨h3, h4, h1, h2, h7, h8, h5, h6, by linarith⟩
    · rintro ⟨a, b, c, d⟩ - h; simp only at h ⊢; omega
  omega

/-! Triples. -/

noncomputable def Ts (N : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N).filter fun t => t.1 * t.1 + t.2.1 * t.2.2 = N

lemma mem_Ts {N x a b : ℤ} : (x, a, b) ∈ Ts N ↔ 0 < x ∧ 0 < a ∧ 0 < b ∧ x * x + a * b = N := by
  simp only [Ts, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩⟩, h⟩
    exact ⟨by omega, by omega, by omega, h⟩
  · rintro ⟨h1, h2, h3, h⟩
    refine ⟨⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩, h⟩ <;>
      nlinarith [mul_pos h1 h1, mul_pos h2 h3]

/-- `W N` counts `x² + ab = N` with `x` odd; its size is `D(N)`. -/
noncomputable def W (N : ℤ) : Finset (ℤ × ℤ × ℤ) := (Ts N).filter fun t => t.1 % 2 = 1

lemma W_X {N : ℤ} (hN : N % 4 = 0) : (W N).card =
    2 * ((Qs N).filter fun p => p.2.2.1 % 4 = 1 ∧ p.2.2.2 % 4 = 3 ∧ p.1 = p.2.1).card := by
  have s1 : (W N).card = 2 * ((Ts N).filter fun t => t.1 % 2 = 1 ∧ t.2.1 % 4 = 1).card := by
    apply card_swap _ _ _ (fun t => (t.1, t.2.2, t.2.1))
    · rintro ⟨x, a, b⟩ h hR
      rw [mem_Ts] at h
      obtain ⟨h1, h2, h3, e⟩ := h
      simp only at hR ⊢
      obtain ⟨-, hx⟩ | ⟨hx, -⟩ := odd_mul hR hR
      · obtain ⟨ha, hb⟩ := odd_of_mul (a := a) (b := b) (by omega)
        have := odd_mul ha hb
        refine ⟨?_, hR, by omega, trivial⟩
        rw [mem_Ts]; exact ⟨h1, h3, h2, by linarith [mul_comm a b]⟩
      · exact absurd rfl hx
    · rintro ⟨x, a, b⟩ - h; exact h.1
  rw [s1]
  congr 1
  apply card_nbij' (fun t => (t.1, t.1, t.2.1, t.2.2)) (fun p => (p.1, p.2.2.1, p.2.2.2))
  · rintro ⟨x, a, b⟩ h
    simp only [mem_coe, mem_filter, mem_Ts] at h ⊢
    obtain ⟨⟨h1, h2, h3, e⟩, hx, ha⟩ := h
    obtain ⟨-, hxx⟩ | ⟨hx', -⟩ := odd_mul hx hx
    · obtain ⟨ha', hb'⟩ := odd_of_mul (a := a) (b := b) (by omega)
      have := odd_mul ha' hb'
      rw [mem_Qs]; exact ⟨⟨h1, h1, h2, h3, hx, hx, ha', hb', e⟩, ha, by omega, trivial⟩
    · exact absurd rfl hx'
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_coe, mem_filter, mem_Ts, mem_Qs] at h ⊢
    obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, e⟩, hc, hd, rfl⟩ := h
    exact ⟨⟨h1, h3, h4, e⟩, h5, hc⟩
  · rintro ⟨x, a, b⟩ -; rfl
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_coe, mem_filter] at h
    simp only [h.2.2.2]

lemma X_split {N : ℤ} :
    ((Qs N).filter fun p => p.2.2.1 % 4 = 1 ∧ p.2.2.2 % 4 = 3).card % 2 =
    ((Qs N).filter fun p => p.2.2.1 % 4 = 1 ∧ p.2.2.2 % 4 = 3 ∧ p.1 = p.2.1).card % 2 := by
  rw [card_split _ _ (fun p => p.1 = p.2.1)]
  have : ((Qs N).filter fun p => (p.2.2.1 % 4 = 1 ∧ p.2.2.2 % 4 = 3) ∧ ¬ p.1 = p.2.1).card =
      2 * ((Qs N).filter fun p => (p.2.2.1 % 4 = 1 ∧ p.2.2.2 % 4 = 3) ∧ p.1 < p.2.1).card := by
    apply card_swap _ _ _ (fun p => (p.2.1, p.1, p.2.2.1, p.2.2.2))
    · rintro ⟨a, b, c, d⟩ h hR
      rw [mem_Qs] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, e⟩ := h
      simp only at hR ⊢
      refine ⟨?_, by omega, by omega, trivial⟩
      rw [mem_Qs]; exact ⟨h2, h1, h3, h4, h6, h5, h7, h8, by linarith [mul_comm a b]⟩
    · rintro ⟨a, b, c, d⟩ - h; simp only at h ⊢; omega
  rw [this, card_congr' (Qs N) (fun p => (p.2.2.1 % 4 = 1 ∧ p.2.2.2 % 4 = 3) ∧ p.1 = p.2.1)
    (fun p => p.2.2.1 % 4 = 1 ∧ p.2.2.2 % 4 = 3 ∧ p.1 = p.2.1) (fun _ _ => and_assoc)]
  omega

/-- The halving step: `b ≡ d (mod 4)`, `c < a` at `2M` matches `b < 2d` at `M`. -/
lemma H_match {M : ℤ} (hM : M % 2 = 0) :
    ((Qs (2 * M)).filter fun p => p.2.1 % 4 = p.2.2.2 % 4 ∧ p.2.2.1 < p.1).card =
    ((Qs M).filter fun p => p.2.1 < 2 * p.2.2.2).card := by
  apply card_nbij' (fun p => ((p.1 - p.2.2.1) / 2, p.2.1, p.2.2.1, (p.2.1 + p.2.2.2) / 2))
    (fun p => (2 * p.1 + p.2.2.1, p.2.1, p.2.2.1, 2 * p.2.2.2 - p.2.1))
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_coe, mem_filter] at h ⊢
    obtain ⟨h, hbd, hca⟩ := h
    obtain ⟨-, r2, -, -⟩ := Q_res (by omega) h
    rw [mem_Qs] at h ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, e⟩ := h
    obtain ⟨u, hu⟩ : ∃ u, a = 2 * u + c := ⟨(a - c) / 2, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, d = 2 * v - b := ⟨(b + d) / 2, by omega⟩
    subst hu hv
    have k1 : (2 * u + c - c) / 2 = u := by omega
    have k2 : (b + (2 * v - b)) / 2 = v := by omega
    rw [k1, k2]
    have : 2 * (u * b + c * v) = 2 * M := by linear_combination e
    refine ⟨⟨by omega, h2, h3, by omega, by omega, h6, h7, by omega, by omega⟩, by omega⟩
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_coe, mem_filter] at h ⊢
    obtain ⟨h, hb⟩ := h
    rw [mem_Qs] at h ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, e⟩ := h
    refine ⟨⟨by omega, h2, h3, by omega, by omega, h6, h7, by omega, by linear_combination 2 * e⟩,
      by omega, by omega⟩
  · rintro ⟨a, b, c, d⟩ h
    simp only [mem_coe, mem_filter] at h
    obtain ⟨h, hbd, hca⟩ := h
    obtain ⟨-, r2, -, -⟩ := Q_res (by omega) h
    have := r2.1 hbd
    rw [mem_Qs] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, e⟩ := h
    simp only [Prod.mk.injEq]
    and_intros <;> first | trivial | omega
  · rintro ⟨a, b, c, d⟩ -
    simp only [Prod.mk.injEq]
    and_intros <;> first | trivial | omega

lemma odd_dvd {a : ℤ} {k : ℕ} (h0 : 0 < a) (ha : a % 2 = 1) (h : a ∣ 2 ^ k) : a = 1 := by
  have h1 : a.natAbs ∣ 2 ^ k := by
    have := Int.natAbs_dvd_natAbs.2 h
    simpa [Int.natAbs_pow] using this
  obtain ⟨i, -, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
  cases i with
  | zero => omega
  | succ i => rw [pow_succ] at he; omega

lemma card_swap' {α : Type*} (s : Finset α) (R P : α → Prop) [DecidablePred R] [DecidablePred P]
    (f : α → α) (hf : ∀ x ∈ s, R x → f x ∈ s ∧ R (f x) ∧ (P (f x) ↔ ¬ P x) ∧ f (f x) = x) :
    (s.filter R).card = 2 * (s.filter (fun x => R x ∧ P x)).card :=
  card_swap s R (fun x => R x ∧ P x) f (fun x hx hR =>
    let ⟨h1, h2, h3, h4⟩ := hf x hx hR
    ⟨h1, h2, ⟨fun h h' => h3.1 h.2 h'.2, fun h => ⟨h2, h3.2 (fun h' => h ⟨hR, h'⟩)⟩⟩, h4⟩)
    (fun _ _ h => h.1)

/-- `b > 2d` at `4·2^j` has an odd number of elements: an involution with one fixed point. -/
lemma F_odd (j : ℕ) :
    ((Qs (4 * 2 ^ j)).filter fun p => ¬ p.2.1 < 2 * p.2.2.2).card % 2 = 1 := by
  set t : ℤ := 2 ^ j with ht
  have t0 : 0 < t := by positivity
  set p0 : ℤ × ℤ × ℤ × ℤ := (1, 2 * t + 1, 2 * t - 1, 1) with hp0
  have fix : ∀ a b c d : ℤ, (a, b, c, d) ∈ Qs (4 * t) → a = d → c = b - 2 * d →
      (a, b, c, d) = p0 := by
    intro a b c d h e1 e2
    rw [mem_Qs] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, e⟩ := h
    subst e1
    have h4t : (2 : ℤ) ^ (j + 2) = 4 * t := by rw [pow_add, ht]; ring
    have : a = 1 := odd_dvd h1 h5 ⟨b + c, by rw [h4t]; linear_combination -e⟩
    subst this
    simp only [hp0, Prod.mk.injEq]
    and_intros <;> first | trivial | omega
  have hp0m : p0 ∈ Qs (4 * t) := by
    rw [hp0, mem_Qs]; refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by ring⟩
  rw [card_split _ _ (fun p => p ≠ p0)]
  have one : ((Qs (4 * t)).filter fun p => ¬ p.2.1 < 2 * p.2.2.2 ∧ ¬ p ≠ p0).card = 1 := by
    rw [card_eq_one]
    refine ⟨p0, ?_⟩
    ext x
    simp only [mem_filter, mem_singleton, not_not]
    constructor
    · rintro ⟨-, -, rfl⟩; rfl
    · rintro rfl; exact ⟨hp0m, by simp only [hp0]; omega, rfl⟩
  rw [one, card_swap' _ _ (fun p => p.1 < p.2.2.2 ∨ (p.1 = p.2.2.2 ∧ p.2.2.1 < p.2.1 - 2 * p.2.2.2))
    (fun p => (p.2.2.2, p.2.2.1 + 2 * p.1, p.2.1 - 2 * p.2.2.2, p.1))]
  · omega
  · rintro ⟨a, b, c, d⟩ h ⟨hb, hne⟩
    have hfix := fix a b c d h
    rw [mem_Qs] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, e⟩ := h
    simp only at hb ⊢
    refine ⟨?_, ⟨by omega, ?_⟩, ?_, ?_⟩
    · rw [mem_Qs]
      exact ⟨h4, by omega, by omega, h1, h8, by omega, by omega, h5, by linear_combination e⟩
    · intro heq
      apply hne
      simp only [hp0, Prod.mk.injEq] at heq ⊢
      omega
    · by_cases hz : a = d ∧ c = b - 2 * d
      · exact absurd (hfix hz.1 hz.2) hne
      · omega
    · simp only [Prod.mk.injEq]; and_intros <;> first | trivial | omega


lemma Q2 : ((Qs 2).filter fun p => p.2.1 < 2 * p.2.2.2).card = 1 := by
  rw [card_eq_one]
  refine ⟨(1, 1, 1, 1), ?_⟩
  ext ⟨a, b, c, d⟩
  simp only [mem_filter, mem_singleton, mem_Qs, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, -, -, -, -, e⟩, -⟩
    have k1 : a * b = 1 := by nlinarith [mul_pos h1 h2, mul_pos h3 h4]
    have k2 : c * d = 1 := by nlinarith [mul_pos h1 h2, mul_pos h3 h4]
    have := Int.eq_one_of_mul_eq_one_right h1.le k1
    have := Int.eq_one_of_mul_eq_one_left h2.le k1
    have := Int.eq_one_of_mul_eq_one_right h3.le k2
    have := Int.eq_one_of_mul_eq_one_left h4.le k2
    and_intros <;> assumption
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    norm_num

/-- `D(2^n) ≡ 2 (mod 4)` for `n ≥ 2`. -/
lemma W_mod (n : ℕ) (hn : 2 ≤ n) : (W (2 ^ n)).card % 4 = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e : (2 : ℤ) ^ (m + 2) = 2 * (2 * 2 ^ m) := by ring
  rw [e]
  have hN : 2 * (2 * (2 : ℤ) ^ m) % 4 = 0 := by omega
  have h1 := W_X hN
  have h2 := X_split (N := 2 * (2 * 2 ^ m))
  have h3 := Q_X hN
  have h4 := Q_H hN
  have h5 := H_match (M := 2 * 2 ^ m) (by omega)
  have h6 : ((Qs (2 * 2 ^ m)).filter fun p => p.2.1 < 2 * p.2.2.2).card % 2 = 1 := by
    cases m with
    | zero => simp only [pow_zero, mul_one]; rw [Q2]
    | succ j =>
      have e' : (2 : ℤ) * 2 ^ (j + 1) = 4 * 2 ^ j := by ring
      rw [e']
      have := Q_half (N := 4 * 2 ^ j) (by omega)
      have := card_filter_add_card_filter_not (s := Qs (4 * 2 ^ j))
        (fun p => p.2.1 < 2 * p.2.2.2)
      have := F_odd j
      omega
  omega

/-! The recurrences for `T(4M)` and `L(4M)`. -/

noncomputable def L (N : ℤ) : Finset (ℤ × ℤ × ℤ) := (Ts N).filter fun t => t.2.1 % 2 = 1

lemma B_L (M : ℤ) :
    ((Ts (4 * M)).filter fun t => ¬ t.1 % 2 = 1 ∧ t.2.1 % 2 = 1).card = (L M).card := by
  have key : ∀ x a b : ℤ, (x, a, b) ∈ (Ts (4 * M)).filter (fun t => ¬ t.1 % 2 = 1 ∧ t.2.1 % 2 = 1) →
      x % 2 = 0 ∧ b % 4 = 0 := by
    intro x a b h
    simp only [mem_filter, mem_Ts] at h
    obtain ⟨⟨-, -, -, e⟩, hx, ha⟩ := h
    have := sq_even (x := x) (by omega)
    exact ⟨by omega, mul_four ha (by omega)⟩
  apply card_nbij' (fun t => (t.1 / 2, t.2.1, t.2.2 / 4)) (fun t => (2 * t.1, t.2.1, 4 * t.2.2))
  · rintro ⟨x, a, b⟩ h
    obtain ⟨hx, hb⟩ := key x a b h
    simp only [mem_coe, L, mem_filter, mem_Ts] at h ⊢
    obtain ⟨⟨h1, h2, h3, e⟩, -, ha⟩ := h
    obtain ⟨u, rfl⟩ : ∃ u, x = 2 * u := ⟨x / 2, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, b = 4 * v := ⟨b / 4, by omega⟩
    have k1 : 2 * u / 2 = u := by omega
    have k2 : 4 * v / 4 = v := by omega
    rw [k1, k2]
    have : 4 * (u * u + a * v) = 4 * M := by linear_combination e
    exact ⟨⟨by omega, h2, by omega, by omega⟩, ha⟩
  · rintro ⟨x, a, b⟩ h
    simp only [mem_coe, L, mem_filter, mem_Ts] at h ⊢
    obtain ⟨⟨h1, h2, h3, e⟩, ha⟩ := h
    exact ⟨⟨by omega, h2, by omega, by linear_combination 4 * e⟩, by omega, ha⟩
  · rintro ⟨x, a, b⟩ h
    obtain ⟨hx, hb⟩ := key x a b h
    simp only [Prod.mk.injEq]
    and_intros <;> first | trivial | omega
  · rintro ⟨x, a, b⟩ -
    simp only [Prod.mk.injEq]
    and_intros <;> first | trivial | omega

lemma B_T (M : ℤ) : ((Ts (4 * M)).filter fun t =>
    ¬ t.1 % 2 = 1 ∧ (t.2.1 % 2 = 0 ∧ t.2.2 % 2 = 0)).card = (Ts M).card := by
  apply card_nbij' (fun t => (t.1 / 2, t.2.1 / 2, t.2.2 / 2)) (fun t => (2 * t.1, 2 * t.2.1, 2 * t.2.2))
  · rintro ⟨x, a, b⟩ h
    simp only [mem_coe, mem_filter, mem_Ts] at h ⊢
    obtain ⟨⟨h1, h2, h3, e⟩, hx, ha, hb⟩ := h
    obtain ⟨u, rfl⟩ : ∃ u, x = 2 * u := ⟨x / 2, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, a = 2 * v := ⟨a / 2, by omega⟩
    obtain ⟨w, rfl⟩ : ∃ w, b = 2 * w := ⟨b / 2, by omega⟩
    have k1 : ∀ y : ℤ, 2 * y / 2 = y := by intro y; omega
    rw [k1, k1, k1]
    have : 4 * (u * u + v * w) = 4 * M := by linear_combination e
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rintro ⟨x, a, b⟩ h
    simp only [mem_coe, mem_filter, mem_Ts] at h ⊢
    obtain ⟨h1, h2, h3, e⟩ := h
    exact ⟨⟨by omega, by omega, by omega, by linear_combination 4 * e⟩, by omega, by omega, by omega⟩
  · rintro ⟨x, a, b⟩ h
    simp only [mem_coe, mem_filter] at h
    simp only [Prod.mk.injEq]
    and_intros <;> first | trivial | omega
  · rintro ⟨x, a, b⟩ -
    simp only [Prod.mk.injEq]
    and_intros <;> first | trivial | omega

lemma rec_T (M : ℤ) :
    (Ts (4 * M)).card = (W (4 * M)).card + (Ts M).card + 2 * (L M).card := by
  have s0 := card_filter_add_card_filter_not (s := Ts (4 * M)) (fun t => t.1 % 2 = 1)
  have s1 := card_split (Ts (4 * M)) (fun t => ¬ t.1 % 2 = 1)
    (fun t => t.2.1 % 2 = 0 ∧ t.2.2 % 2 = 0)
  have s2 := card_swap' (Ts (4 * M)) (fun t => ¬ t.1 % 2 = 1 ∧ ¬ (t.2.1 % 2 = 0 ∧ t.2.2 % 2 = 0))
    (fun t => t.2.1 % 2 = 1) (fun t => (t.1, t.2.2, t.2.1)) (by
      rintro ⟨x, a, b⟩ h hR
      rw [mem_Ts] at h
      obtain ⟨h1, h2, h3, e⟩ := h
      simp only at hR ⊢
      have := sq_even (x := x) (by omega)
      have hno : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
        rintro ⟨ha, hb⟩
        rcases odd_mul ha hb with h | h <;> omega
      refine ⟨?_, by omega, by omega, trivial⟩
      rw [mem_Ts]; exact ⟨h1, h3, h2, by linarith [mul_comm a b]⟩)
  have s3 := card_congr' (Ts (4 * M))
    (fun t => (¬ t.1 % 2 = 1 ∧ ¬ (t.2.1 % 2 = 0 ∧ t.2.2 % 2 = 0)) ∧ t.2.1 % 2 = 1)
    (fun t => ¬ t.1 % 2 = 1 ∧ t.2.1 % 2 = 1) (by
      rintro ⟨x, a, b⟩ -
      simp only
      omega)
  rw [W, ← B_T M, ← B_L M]
  omega

lemma rec_L (M : ℤ) : (L (4 * M)).card = (W (4 * M)).card + (L M).card := by
  have s1 := card_split (Ts (4 * M)) (fun t => t.2.1 % 2 = 1) (fun t => t.1 % 2 = 1)
  have s2 := card_congr' (Ts (4 * M)) (fun t => t.2.1 % 2 = 1 ∧ t.1 % 2 = 1)
    (fun t => t.1 % 2 = 1) (by
      rintro ⟨x, a, b⟩ h
      rw [mem_Ts] at h
      obtain ⟨h1, h2, h3, e⟩ := h
      simp only
      constructor
      · exact fun h => h.2
      · intro hx
        rcases odd_mul hx hx with ⟨-, h⟩ | ⟨h, -⟩
        · exact ⟨(odd_of_mul (a := a) (b := b) (by omega)).1, hx⟩
        · exact absurd rfl h)
  have s3 := card_congr' (Ts (4 * M)) (fun t => t.2.1 % 2 = 1 ∧ ¬ t.1 % 2 = 1)
    (fun t => ¬ t.1 % 2 = 1 ∧ t.2.1 % 2 = 1) (fun _ _ => and_comm)
  rw [L, W, ← B_L M]
  omega

lemma TL (n : ℕ) : (Ts (2 ^ n)).card % 4 + 2 * (n % 4 / 3) = n % 4 ∧
    (L (2 ^ n)).card % 2 = n % 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      have : Ts 1 = ∅ := by
        ext ⟨x, a, b⟩
        simp only [mem_Ts, notMem_empty, iff_false]
        rintro ⟨h1, h2, h3, e⟩
        nlinarith [mul_pos h1 h1, mul_pos h2 h3]
      simp [L, this]
    | 1, _ =>
      have : Ts 2 = {(1, 1, 1)} := by
        ext ⟨x, a, b⟩
        simp only [mem_Ts, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨h1, h2, h3, e⟩
          have k1 : x * x = 1 := by nlinarith [mul_pos h1 h1, mul_pos h2 h3]
          have k2 : a * b = 1 := by nlinarith [mul_pos h1 h1, mul_pos h2 h3]
          exact ⟨Int.eq_one_of_mul_eq_one_right h1.le k1, Int.eq_one_of_mul_eq_one_right h2.le k2,
            Int.eq_one_of_mul_eq_one_left h3.le k2⟩
        · rintro ⟨rfl, rfl, rfl⟩; norm_num
      simp [L, this, filter_singleton]
    | m + 2, ih =>
      obtain ⟨i1, i2⟩ := ih m (by omega)
      have e : (2 : ℤ) ^ (m + 2) = 4 * 2 ^ m := by ring
      have hw := W_mod (m + 2) (by omega)
      rw [e] at hw ⊢
      rw [rec_T, rec_L]
      generalize (W (4 * 2 ^ m)).card = w at *
      generalize (Ts (2 ^ m)).card = x at *
      generalize (L (2 ^ m)).card = y at *
      have hm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
      exact ⟨by rcases hm with h | h | h | h <;> rcases hy with h' | h' <;> omega, by omega⟩

/-! From divisor sums to triples. -/

lemma conv (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ k ∈ ((Icc 1 N).filter (fun k => k ^ 2 < N)).filter P, (N - k ^ 2).divisors.card =
    ((Ts (N : ℤ)).filter (fun t => P t.1.toNat)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun t => t.1.toNat)
    (t := ((Icc 1 N).filter (fun k => k ^ 2 < N)).filter P)]
  · refine sum_congr rfl (fun k hk => ?_)
    simp only [mem_filter, mem_Icc] at hk
    obtain ⟨⟨⟨hk1, -⟩, hk2⟩, hk3⟩ := hk
    have hmul : ∀ x a b : ℤ, 0 < x → 0 < a → 0 < b → x * x + a * b = N → x.toNat = k →
        a.toNat * b.toNat = N - k ^ 2 := by
      intro x a b h1 h2 h3 e hx
      have : ((a.toNat * b.toNat : ℕ) : ℤ) = ((N - k ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hk2.le]
        push_cast
        rw [Int.toNat_of_nonneg h2.le, Int.toNat_of_nonneg h3.le, ← hx,
          Int.toNat_of_nonneg h1.le]
        linear_combination e
      exact_mod_cast this
    symm
    apply card_nbij' (fun t => t.2.1.toNat)
      (fun a : ℕ => ((k : ℤ), (a : ℤ), (Nat.cast ((N - k ^ 2) / a : ℕ) : ℤ)))
    · rintro ⟨x, a, b⟩ h
      simp only [mem_coe, mem_filter, mem_Ts] at h
      obtain ⟨⟨⟨h1, h2, h3, e⟩, -⟩, hx⟩ := h
      have := hmul x a b h1 h2 h3 e hx
      simp only [mem_coe, Nat.mem_divisors]
      exact ⟨⟨b.toNat, this.symm⟩, by omega⟩
    · intro a ha
      simp only [mem_coe, Nat.mem_divisors] at ha
      obtain ⟨⟨q, hq⟩, hne⟩ := ha
      have ha0 : a ≠ 0 := by rintro rfl; simp at hq; omega
      have hq0 : q ≠ 0 := by rintro rfl; simp at hq; omega
      have hdiv : (N - k ^ 2) / a = q := by rw [hq, Nat.mul_div_cancel_left _ (by omega)]
      simp only [mem_coe, mem_filter, mem_Ts, hdiv, Int.toNat_natCast]
      have : ((a * q : ℕ) : ℤ) = ((N - k ^ 2 : ℕ) : ℤ) := by rw [hq]
      rw [Nat.cast_sub hk2.le] at this
      push_cast at this
      refine ⟨⟨⟨by omega, by omega, by omega, by linear_combination this⟩, hk3⟩, trivial⟩
    · rintro ⟨x, a, b⟩ h
      simp only [mem_coe, mem_filter, mem_Ts] at h
      obtain ⟨⟨⟨h1, h2, h3, e⟩, -⟩, hx⟩ := h
      have := hmul x a b h1 h2 h3 e hx
      have hd : (N - k ^ 2) / a.toNat = b.toNat := by
        rw [← this, Nat.mul_div_cancel_left _ (by omega)]
      simp only [hd, Prod.mk.injEq]
      and_intros <;> omega
    · intro a _
      simp only [Int.toNat_natCast]
  · rintro ⟨x, a, b⟩ h
    simp only [coe_filter, mem_filter, mem_Ts, Set.mem_ofPred_eq, mem_Icc] at h ⊢
    obtain ⟨⟨h1, h2, h3, e⟩, hp⟩ := h
    have hxN : x * x < N := by nlinarith [mul_pos h2 h3]
    have hxN' : ((x.toNat ^ 2 : ℕ) : ℤ) < N := by
      push_cast; rw [Int.toNat_of_nonneg h1.le]; nlinarith
    have hx' : x ≤ N := by nlinarith
    refine ⟨⟨⟨by omega, by omega⟩, by exact_mod_cast hxN'⟩, hp⟩

lemma sign (k : ℕ) (x : ℤ) : (-1 : ℤ) ^ k * x = x - 2 * (if k % 2 = 1 then x else 0) := by
  rcases Nat.even_or_odd k with h | h
  · have : ¬ k % 2 = 1 := by rcases h with ⟨r, rfl⟩; omega
    rw [h.neg_one_pow, if_neg this]; ring
  · have : k % 2 = 1 := by rcases h with ⟨r, rfl⟩; omega
    rw [h.neg_one_pow, if_pos this]; ring

lemma c_eq (N : ℕ) : OMA.S_arxiv_2612_14686_conj_6_12.c N =
    ((Ts (N : ℤ)).card : ℤ) - 2 * ((W (N : ℤ)).card : ℤ) := by
  unfold OMA.S_arxiv_2612_14686_conj_6_12.c
  have hT := conv N (fun _ => True)
  rw [filter_true_of_mem (fun _ _ => trivial), filter_true_of_mem (fun _ _ => trivial)] at hT
  have hD := conv N (fun k => k % 2 = 1)
  have hW : ((Ts (N : ℤ)).filter fun t => t.1.toNat % 2 = 1) = W N := by
    apply filter_congr
    rintro ⟨x, a, b⟩ h
    rw [mem_Ts] at h
    simp only
    omega
  rw [hW] at hD
  simp_rw [sign]
  rw [sum_sub_distrib, ← mul_sum, ← sum_filter, ← hT, ← hD]
  push_cast
  rfl

end C612

theorem OMA.solution : type_of% @OMA.S_arxiv_2612_14686_conj_6_12.main := by
  intro n hn
  rw [Int.ModEq, C612.c_eq]
  push_cast
  have h1 := (C612.TL n).1
  have h2 := C612.W_mod n hn
  unfold OMA.S_arxiv_2612_14686_conj_6_12.residue
  split_ifs <;> omega
