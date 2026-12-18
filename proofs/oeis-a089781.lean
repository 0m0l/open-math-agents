import OMAStatements.S_oeis_a089781
import Mathlib

open Finset OMA.S_oeis_a089781

noncomputable def ch (i : ℕ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ Nat.Coprime d (state i).1 ∧ d ∉ (state i).2}

lemma ss (i : ℕ) : state (i + 1) = ((state i).1 + ch i, insert (ch i) (state i).2) := rfl

lemma C (i d : ℕ) (h : 0 < d ∧ Nat.Coprime d (state i).1 ∧ d ∉ (state i).2)
    (hb : ∀ j, 0 < j → j < d → ¬Nat.Coprime j (state i).1 ∨ j ∈ (state i).2) : ch i = d :=
  le_antisymm (Nat.sInf_le h) (not_lt.1 fun hlt => by
    have : ch i ∈ {d : ℕ | 0 < d ∧ Nat.Coprime d (state i).1 ∧ d ∉ (state i).2} := Nat.sInf_mem ⟨d, h⟩
    rcases hb _ this.1 hlt with h' | h'
    exacts [h' this.2.1, this.2.2 h'])

lemma block (q : ℕ) (h : state (4 * q) = (1 + 2 * q * (4 * q + 1), Icc 1 (4 * q))) :
    ch (4 * q) = 4 * q + 1 ∧ ch (4 * q + 1) = 4 * q + 3 ∧ ch (4 * q + 2) = 4 * q + 2 ∧
    ch (4 * q + 3) = 4 * q + 4 ∧
    state (4 * (q + 1)) = (1 + 2 * (q + 1) * (4 * (q + 1) + 1), Icc 1 (4 * (q + 1))) := by
  have o (n : ℕ) (h : Odd n) : Nat.Coprime 2 n := Nat.coprime_two_left.2 h
  have h1 : ch (4 * q) = 4 * q + 1 := C _ _ ⟨by omega, by
    rw [h]; exact (Nat.coprime_add_mul_right_right _ _ _).2 (Nat.coprime_one_right _), by simp [h]⟩
    fun j _ _ => .inr (by simp [h]; omega)
  have s1 : state (4 * q + 1) = (2 + 2 * q * (4 * q + 3), Icc 1 (4 * q + 1)) := by
    rw [ss, h, h1]; exact Prod.ext (by ring) (by ext; simp; omega)
  have h3 : ch (4 * q + 1) = 4 * q + 3 := C _ _ ⟨by omega, by
    rw [s1]; exact (Nat.coprime_add_mul_right_right _ _ _).2 (o _ ⟨2 * q + 1, by ring⟩).symm,
    by simp [s1]⟩ fun j _ _ => by
      rw [s1]; by_cases e : j = 4 * q + 2
      · subst e; exact .inl (Nat.not_coprime_of_dvd_of_dvd (by norm_num : 1 < 2)
          ⟨2 * q + 1, by ring⟩ ⟨1 + q * (4 * q + 3), by ring⟩)
      · exact .inr (by simp; omega)
  have s2 : state (4 * q + 2) = (2 + (4 * q + 3) * (2 * q + 1), insert (4 * q + 3) (Icc 1 (4 * q + 1))) := by
    rw [ss, s1, h3]; exact Prod.ext (by ring) rfl
  have h2 : ch (4 * q + 2) = 4 * q + 2 := C _ _ ⟨by omega, by
    rw [s2, show 4 * q + 2 = 2 * (2 * q + 1) by ring, Nat.coprime_mul_iff_left]
    exact ⟨o _ ⟨q * (4 * q + 5) + 2, by ring⟩,
      (Nat.coprime_add_mul_right_right _ _ _).2 (o _ ⟨q, by ring⟩).symm⟩, by simp [s2]⟩
    fun j _ _ => .inr (by simp [s2]; omega)
  have s3 : state (4 * q + 3) = (1 + (4 * q + 3) * (2 * q + 2), Icc 1 (4 * q + 3)) := by
    rw [ss, s2, h2]; exact Prod.ext (by ring) (by ext; simp; omega)
  have h4 : ch (4 * q + 3) = 4 * q + 4 := C _ _ ⟨by omega, by
    rw [s3, show 4 * q + 4 = 2 * (2 * q + 2) by ring, Nat.coprime_mul_iff_left]
    exact ⟨o _ ⟨(4 * q + 3) * (q + 1), by ring⟩,
      (Nat.coprime_add_mul_right_right _ _ _).2 (Nat.coprime_one_right _)⟩, by simp [s3]⟩
    fun j _ _ => .inr (by simp [s3]; omega)
  refine ⟨h1, h3, h2, h4, ?_⟩
  rw [show 4 * (q + 1) = 4 * q + 3 + 1 by ring, ss, s3, h4]
  exact Prod.ext (by ring) (by ext; simp; omega)

lemma sb (q : ℕ) : state (4 * q) = (1 + 2 * q * (4 * q + 1), Icc 1 (4 * q)) := by
  induction q with
  | zero => rfl
  | succ q ih => exact (block q ih).2.2.2.2

theorem OMA.solution : type_of% @OMA.S_oeis_a089781.main := by
  refine ⟨2, fun k hk n hn => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have : a (i + 1 + 1) - a (i + 1) = ch i := by
    simp only [a, Nat.add_sub_cancel]; rw [ss]; exact Nat.add_sub_cancel_left _ _
  subst hn; rw [this]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ i = 4 * q + r :=
    ⟨i / 4, i % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod i 4).symm⟩
  obtain ⟨h1, h3, h2, h4, -⟩ := block q (sb q)
  interval_cases r <;> simp_all <;> omega
