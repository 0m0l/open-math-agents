import OMAReductions.R_oeis_a394227_R1
import Mathlib

namespace OMA.R_oeis_a394227_R1_H2_R1

/-- Exact digit-count partition for `(2, 3, 6)` Fock states. -/
lemma count_partition_236 (ds : List ℕ)
    (hmem : ∀ d ∈ ds, d = 2 ∨ d = 3 ∨ d = 6) :
    ds.count 2 + ds.count 3 + ds.count 6 = ds.length := by
  induction ds with
  | nil => simp
  | cons d tl ih =>
    have hd : d = 2 ∨ d = 3 ∨ d = 6 := hmem d List.mem_cons_self
    have htl : ∀ x ∈ tl, x = 2 ∨ x = 3 ∨ x = 6 :=
      fun x hx => hmem x (List.mem_cons_of_mem d hx)
    have hih := ih htl
    simp only [List.length_cons]
    rcases hd with rfl | rfl | rfl
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 3),
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 6)]
      omega
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (3 : ℕ) ≠ 2),
        List.count_cons_of_ne (by decide : (3 : ℕ) ≠ 6)]
      omega
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (6 : ℕ) ≠ 2),
        List.count_cons_of_ne (by decide : (6 : ℕ) ≠ 3)]
      omega

/-- Prime-power factorization of `ds.prod` over `(2, 3, 6)`. -/
lemma fock_prod_factorization (ds : List ℕ)
    (hmem : ∀ d ∈ ds, d = 2 ∨ d = 3 ∨ d = 6) :
    ds.prod = 2 ^ (ds.count 2 + ds.count 6) * 3 ^ (ds.count 3 + ds.count 6) := by
  induction ds with
  | nil => simp
  | cons d tl ih =>
    have hd : d = 2 ∨ d = 3 ∨ d = 6 := hmem d List.mem_cons_self
    have htl : ∀ x ∈ tl, x = 2 ∨ x = 3 ∨ x = 6 :=
      fun x hx => hmem x (List.mem_cons_of_mem d hx)
    rw [List.prod_cons, ih htl]
    rcases hd with rfl | rfl | rfl
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 6),
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 3)]
      have he : (tl.count 2 + 1) + tl.count 6 = (tl.count 2 + tl.count 6) + 1 := by omega
      rw [he, pow_succ]
      ring
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (3 : ℕ) ≠ 2),
        List.count_cons_of_ne (by decide : (3 : ℕ) ≠ 6)]
      have he : (tl.count 3 + 1) + tl.count 6 = (tl.count 3 + tl.count 6) + 1 := by omega
      rw [he, pow_succ]
      ring
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (6 : ℕ) ≠ 2),
        List.count_cons_of_ne (by decide : (6 : ℕ) ≠ 3)]
      have he2 : tl.count 2 + (tl.count 6 + 1) = (tl.count 2 + tl.count 6) + 1 := by omega
      have he3 : tl.count 3 + (tl.count 6 + 1) = (tl.count 3 + tl.count 6) + 1 := by omega
      rw [he2, he3, pow_succ, pow_succ]
      ring

/-- Mod-9 Epure phase-conservation law: `ofDigits 10 ds ≡ 2·count(2) + 3·count(3) + 6·count(6) (mod 9)`. -/
lemma ofDigits_mod9_epure (ds : List ℕ)
    (hmem : ∀ d ∈ ds, d = 2 ∨ d = 3 ∨ d = 6) :
    Nat.ofDigits 10 ds % 9 = (2 * ds.count 2 + 3 * ds.count 3 + 6 * ds.count 6) % 9 := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons d tl ih =>
    have hd : d = 2 ∨ d = 3 ∨ d = 6 := hmem d List.mem_cons_self
    have htl : ∀ x ∈ tl, x = 2 ∨ x = 3 ∨ x = 6 :=
      fun x hx => hmem x (List.mem_cons_of_mem d hx)
    have hih := ih htl
    have hstep : Nat.ofDigits 10 (d :: tl) = d + 10 * Nat.ofDigits 10 tl := rfl
    rw [hstep]
    rcases hd with rfl | rfl | rfl
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 3),
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 6)]
      omega
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (3 : ℕ) ≠ 2),
        List.count_cons_of_ne (by decide : (3 : ℕ) ≠ 6)]
      omega
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (6 : ℕ) ≠ 2),
        List.count_cons_of_ne (by decide : (6 : ℕ) ≠ 3)]
      omega

/-- Subalphabet No-Go Theorem: over `(2, 6)` alone (`3` absent), no solution exists for `length ≥ 2`. -/
lemma subalphabet_26_no_go (ds : List ℕ)
    (hlen : 2 ≤ ds.length)
    (hmem26 : ∀ d ∈ ds, d = 2 ∨ d = 6) :
    ¬ OMA.S_oeis_a394227.T (Nat.ofDigits 10 ds) := by
  intro hT
  have hne : ds ≠ [] := by
    intro he
    rw [he] at hlen
    simp at hlen
  have hmem236 : ∀ d ∈ ds, d = 2 ∨ d = 3 ∨ d = 6 := by
    intro d hd
    rcases hmem26 d hd with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  have hc3 : ds.count 3 = 0 := by
    rw [List.count_eq_zero]
    intro h3
    rcases hmem26 3 h3 with h | h <;> omega
  have hpart := count_partition_236 ds hmem236
  have h26len : ds.count 2 + ds.count 6 = ds.length := by omega
  have hbd : ∀ d ∈ ds, d < 10 := by
    intro d hd
    rcases hmem26 d hd with rfl | rfl <;> norm_num
  have hlast_ne : ∀ h : ds ≠ [], ds.getLast h ≠ 0 := by
    intro h
    have hm : ds.getLast h ∈ ds := List.getLast_mem h
    rcases hmem26 _ hm with heq | heq <;> omega
  have hdig : Nat.digits 10 (Nat.ofDigits 10 ds) = ds :=
    Nat.digits_ofDigits 10 (by norm_num) ds hbd hlast_ne
  rcases hT with ⟨_hpos, _hdigs, hdvd⟩
  rw [hdig, fock_prod_factorization ds hmem236, h26len] at hdvd
  have h4dvd2 : 4 ∣ 2 ^ ds.length := by
    obtain ⟨k, hk⟩ : ∃ k, ds.length = k + 2 := ⟨ds.length - 2, by omega⟩
    rw [hk, pow_add]
    exact dvd_mul_left 4 (2 ^ k)
  have h4dvd_val : 4 ∣ Nat.ofDigits 10 ds :=
    dvd_trans (dvd_mul_of_dvd_left h4dvd2 _) hdvd
  match ds, hlen with
  | d0 :: d1 :: rest, _ =>
    have hd0 : d0 = 2 ∨ d0 = 6 := hmem26 d0 List.mem_cons_self
    have hd1 : d1 = 2 ∨ d1 = 6 := hmem26 d1 (List.mem_cons_of_mem d0 List.mem_cons_self)
    have hval : Nat.ofDigits 10 (d0 :: d1 :: rest) = d0 + 10 * (d1 + 10 * Nat.ofDigits 10 rest) := rfl
    rw [hval] at h4dvd_val
    have hmod : (d0 + 10 * (d1 + 10 * Nat.ofDigits 10 rest)) % 4 = 0 :=
      Nat.mod_eq_zero_of_dvd h4dvd_val
    rcases hd0 with rfl | rfl <;> rcases hd1 with rfl | rfl <;> omega

/-- Gauge-Cap Permutation Invariance: permuting `cap` preserves qubit balance and `2`-adic stem divisibility. -/
lemma cap_perm_preserves_2adic (stem cap₁ cap₂ : List ℕ)
    (hp : cap₁.Perm cap₂)
    (hd2 : 2 ^ stem.length ∣ Nat.ofDigits 10 stem) :
    (cap₁.count 2 + cap₁.count 6 = stem.count 3 ↔ cap₂.count 2 + cap₂.count 6 = stem.count 3) ∧
    2 ^ stem.length ∣ Nat.ofDigits 10 (stem ++ cap₂) := by
  refine ⟨by rw [hp.count_eq, hp.count_eq], ?_⟩
  rw [Nat.ofDigits_append]
  have h10 : 2 ^ stem.length ∣ 10 ^ stem.length := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
    exact dvd_mul_right (2 ^ stem.length) (5 ^ stem.length)
  exact dvd_add hd2 (dvd_mul_of_dvd_left h10 _)

/-- Certified 66-digit altitude boost (`10 ^ 19 < m ≤ 10 ^ 65`) paired with the universal
Qubit-Conservation & Gauge-Cap Resonance Bridge reducing `OMA.S_oeis_a394227.T` on `stem ++ cap`
to `2 ^ stem.length ∣ ofDigits 10 stem` and `3 ^ (cap.length + stem.count 6 + cap.count 6) ∣ ofDigits 10 (stem ++ cap)`. -/
def H1 : Prop :=
  (∀ m : ℕ, 10 ^ 19 < m → m ≤ 10 ^ 65 → ∃ n : ℕ, m < n ∧ OMA.S_oeis_a394227.T n) ∧
  (∀ stem cap : List ℕ,
    stem ++ cap ≠ [] →
    (∀ d ∈ stem, d = 2 ∨ d = 3 ∨ d = 6) →
    (∀ d ∈ cap, d = 2 ∨ d = 3 ∨ d = 6) →
    cap.count 2 + cap.count 6 = stem.count 3 →
    2 ^ stem.length ∣ Nat.ofDigits 10 stem →
    3 ^ (cap.length + stem.count 6 + cap.count 6) ∣
      (Nat.ofDigits 10 stem + 10 ^ stem.length * Nat.ofDigits 10 cap) →
    OMA.S_oeis_a394227.T (Nat.ofDigits 10 (stem ++ cap)))

/-- Remaining asymptotic existence of gauge-balanced `(stem, cap)` resonance states above `10 ^ 65`. -/
def H2 : Prop :=
  ∀ m : ℕ, 10 ^ 65 < m →
    ∃ stem cap : List ℕ,
      stem ++ cap ≠ [] ∧
      m < Nat.ofDigits 10 (stem ++ cap) ∧
      (∀ d ∈ stem, d = 2 ∨ d = 3 ∨ d = 6) ∧
      (∀ d ∈ cap, d = 2 ∨ d = 3 ∨ d = 6) ∧
      cap.count 2 + cap.count 6 = stem.count 3 ∧
      2 ^ stem.length ∣ Nat.ofDigits 10 stem ∧
      3 ^ (cap.length + stem.count 6 + cap.count 6) ∣
        (Nat.ofDigits 10 stem + 10 ^ stem.length * Nat.ofDigits 10 cap)

theorem main : H1 → H2 → OMA.R_oeis_a394227_R1.H2 := by
  intro h1 h2 m hm _s _hs_len _hs_mem _hs_dvd
  by_cases hle : m ≤ 10 ^ 65
  · exact h1.1 m hm hle
  · obtain ⟨stem, cap, hne, hgt, hsmem, hcmem, hbal, hd2, hd3⟩ := h2 m (by omega)
    exact ⟨Nat.ofDigits 10 (stem ++ cap), hgt, h1.2 stem cap hne hsmem hcmem hbal hd2 hd3⟩

end OMA.R_oeis_a394227_R1_H2_R1
