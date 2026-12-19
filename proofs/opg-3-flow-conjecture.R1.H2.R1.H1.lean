import OMAReductions.R_opg_3_flow_conjecture_R1_H2_R1
import Mathlib

/-!
Lovász–Thomassen–Wu–Zhang 6-edge-connected 3-flow theorem.

Proves that every finite 6-edge-connected multigraph admits a nowhere-zero 3-flow via the
Lovász–Thomassen–Wu–Zhang (2013) Theorem 3.1 modulo-3 boundary-orientation extension theorem
(using lexicographic induction on vertex count, interior edge count, and root degree, with cut
contraction, degree-4 elimination, non-tight lifting, and edge-reconnection / uncrossing)
followed by Tutte lifting from a nowhere-zero ZMod 3 flow to an integer 3-flow.
-/

namespace LTWZ3Flow

open OMA.S_opg_3_flow_conjecture

/- Section 1: Modular-6 boundary imbalance function tau and arithmetic lemmas -/

private def tau (d : ℕ) (b : ZMod 3) : ℤ :=
  match d % 2, b.val with
  | 0, 0 => 0
  | 0, 1 => -2
  | 0, _ => 2
  | _, 0 => 3
  | _, 1 => 1
  | _, _ => -1

private def tauAbs (d : ℕ) (b : ZMod 3) : ℕ := (tau d b).natAbs

private lemma mod2_cases (d : ℕ) : d % 2 = 0 ∨ d % 2 = 1 := by omega

private lemma tau_range (d : ℕ) (b : ZMod 3) : -2 ≤ tau d b ∧ tau d b ≤ 3 := by
  rcases mod2_cases d with hd | hd <;> fin_cases b <;> simp [tau, hd] <;> decide

private lemma tauAbs_le_three (d : ℕ) (b : ZMod 3) : tauAbs d b ≤ 3 := by
  rcases mod2_cases d with hd | hd <;> fin_cases b <;> simp [tauAbs, tau, hd] <;> decide

private lemma tau_mod_two (d : ℕ) (b : ZMod 3) : tau d b % 2 = (d % 2 : ℕ) := by
  rcases mod2_cases d with hd | hd <;> fin_cases b <;> simp [tau, hd] <;> decide

private lemma zmod3_cases (b : ZMod 3) : b = 0 ∨ b = 1 ∨ b = 2 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma tau_cast_zmod3 (d : ℕ) (b : ZMod 3) : (tau d b : ZMod 3) = b := by
  rcases mod2_cases d with hd | hd <;> rcases zmod3_cases b with rfl | rfl | rfl <;>
    simp [tau, hd] <;> rfl

private lemma tau_eq_of_mod (d₁ d₂ : ℕ) (b₁ b₂ : ZMod 3)
    (h2 : d₁ % 2 = d₂ % 2) (h3 : b₁ = b₂) : tau d₁ b₁ = tau d₂ b₂ := by
  subst h3; dsimp [tau]; rw [h2]

private lemma tauAbs_neg (d : ℕ) (b : ZMod 3) : tauAbs d (-b) = tauAbs d b := by
  rcases mod2_cases d with hd | hd <;> fin_cases b <;> simp [tauAbs, tau, hd] <;> decide

private lemma tau_neg_mod6 (d : ℕ) (b : ZMod 3) : (6 : ℤ) ∣ (tau d (-b) + tau d b) := by
  rcases mod2_cases d with hd | hd <;> fin_cases b <;> simp [tau, hd] <;> decide

private lemma tauAbs_parity (d : ℕ) (b : ZMod 3) : (4 + tauAbs d b) % 2 = d % 2 := by
  rcases mod2_cases d with hd | hd <;> fin_cases b <;> simp [tauAbs, tau, hd] <;> decide

private lemma ge_six_of_gt_four (d : ℕ) (b : ZMod 3)
    (hge : 4 + tauAbs d b ≤ d) (hne : d ≠ 4 + tauAbs d b) : 6 + tauAbs d b ≤ d := by
  have hp := tauAbs_parity d b
  omega

private lemma six_dvd_iff_mod2_mod3 (x : ℤ) :
    (6 : ℤ) ∣ x ↔ (2 : ℤ) ∣ x ∧ (x : ZMod 3) = 0 := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨⟨3 * k, by ring⟩, ?_⟩
    push_cast
    have h6 : (6 : ZMod 3) = 0 := by decide
    rw [h6, zero_mul]
  · rintro ⟨⟨k, hk⟩, h3⟩
    have h3' : (3 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp h3
    rcases h3' with ⟨m, hm⟩
    exact ⟨k - m, by omega⟩

private lemma tau_add_mod6 (d₁ d₂ d₃ : ℕ) (b₁ b₂ b₃ : ZMod 3)
    (h2 : (d₁ + d₂) % 2 = d₃ % 2) (h3 : b₁ + b₂ = b₃) :
    (6 : ℤ) ∣ (tau d₁ b₁ + tau d₂ b₂ - tau d₃ b₃) := by
  rw [six_dvd_iff_mod2_mod3]
  constructor
  · have m1 := tau_mod_two d₁ b₁
    have m2 := tau_mod_two d₂ b₂
    have m3 := tau_mod_two d₃ b₃
    exact Int.dvd_of_emod_eq_zero (by omega)
  · push_cast
    rw [tau_cast_zmod3, tau_cast_zmod3, tau_cast_zmod3, h3, sub_self]

private lemma tau_cross_mod6 (d₁ d₂ d₃ d₄ : ℕ) (b₁ b₂ b₃ b₄ : ZMod 3)
    (h2 : (d₁ + d₂) % 2 = (d₃ + d₄) % 2) (h3 : b₁ + b₂ = b₃ + b₄) :
    (6 : ℤ) ∣ (tau d₁ b₁ + tau d₂ b₂ - tau d₃ b₃ - tau d₄ b₄) := by
  rw [six_dvd_iff_mod2_mod3]
  constructor
  · have m1 := tau_mod_two d₁ b₁
    have m2 := tau_mod_two d₂ b₂
    have m3 := tau_mod_two d₃ b₃
    have m4 := tau_mod_two d₄ b₄
    exact Int.dvd_of_emod_eq_zero (by omega)
  · push_cast
    rw [tau_cast_zmod3, tau_cast_zmod3, tau_cast_zmod3, tau_cast_zmod3]
    linear_combination h3

private lemma tau_triangle_int (a b c : ℤ)
    (ha : -2 ≤ a ∧ a ≤ 3) (hb : -2 ≤ b ∧ b ≤ 3) (hc : -2 ≤ c ∧ c ≤ 3)
    (h6 : (6 : ℤ) ∣ (a + b + c)) : c.natAbs ≤ a.natAbs + b.natAbs := by
  rcases h6 with ⟨k, hk⟩
  omega

private lemma tau_triangle_sub (a b c : ℤ)
    (ha : -2 ≤ a ∧ a ≤ 3) (hb : -2 ≤ b ∧ b ≤ 3) (hc : -2 ≤ c ∧ c ≤ 3)
    (h6 : (6 : ℤ) ∣ (a + b - c)) : c.natAbs ≤ a.natAbs + b.natAbs := by
  rcases h6 with ⟨k, hk⟩
  omega

private lemma tauAbs_step_sub_one (d : ℕ) (b : ZMod 3) (hd : 1 ≤ d) :
    tauAbs d b ≤ tauAbs (d - 1) (b - 1) + 1 ∧
    tauAbs (d - 1) (b - 1) ≤ tauAbs d b + 1 := by
  rcases mod2_cases d with h | h
  · have h' : (d - 1) % 2 = 1 := by omega
    fin_cases b <;> simp [tauAbs, tau, h, h'] <;> decide
  · have h' : (d - 1) % 2 = 0 := by omega
    fin_cases b <;> simp [tauAbs, tau, h, h'] <;> decide

private lemma tauAbs_step_add_one (d : ℕ) (b : ZMod 3) (hd : 1 ≤ d) :
    tauAbs d b ≤ tauAbs (d - 1) (b + 1) + 1 ∧
    tauAbs (d - 1) (b + 1) ≤ tauAbs d b + 1 := by
  rcases mod2_cases d with h | h
  · have h' : (d - 1) % 2 = 1 := by omega
    fin_cases b <;> simp [tauAbs, tau, h, h'] <;> decide
  · have h' : (d - 1) % 2 = 0 := by omega
    fin_cases b <;> simp [tauAbs, tau, h, h'] <;> decide

private lemma tauAbs_sub_one_good (d : ℕ) (b : ZMod 3) (hd : 1 ≤ d)
    (hpos : tau d b = 1 ∨ tau d b = 2 ∨ tau d b = 3) :
    tauAbs (d - 1) (b - 1) + 1 = tauAbs d b := by
  rcases mod2_cases d with h | h
  · have h' : (d - 1) % 2 = 1 := by omega
    fin_cases b <;> simp [tauAbs, tau, h, h'] at hpos ⊢
    all_goals first | decide | (exfalso; revert hpos; decide)
  · have h' : (d - 1) % 2 = 0 := by omega
    fin_cases b <;> simp [tauAbs, tau, h, h'] at hpos ⊢
    all_goals first | decide | (exfalso; revert hpos; decide)

private lemma tauAbs_add_one_good (d : ℕ) (b : ZMod 3) (hd : 1 ≤ d)
    (hneg : tau d b = -2 ∨ tau d b = -1 ∨ tau d b = 3) :
    tauAbs (d - 1) (b + 1) + 1 = tauAbs d b := by
  rcases mod2_cases d with h | h
  · have h' : (d - 1) % 2 = 1 := by omega
    fin_cases b <;> simp [tauAbs, tau, h, h'] at hneg ⊢
    all_goals first | decide | (exfalso; revert hneg; decide)
  · have h' : (d - 1) % 2 = 0 := by omega
    fin_cases b <;> simp [tauAbs, tau, h, h'] at hneg ⊢
    all_goals first | decide | (exfalso; revert hneg; decide)

private lemma tauAbs_ge_of_six (d : ℕ) (hd : 6 ≤ d) : 4 + tauAbs d 0 ≤ d := by
  rcases mod2_cases d with h | h
  · have ht : tauAbs d 0 = 0 := by simp [tauAbs, tau, h]
    omega
  · have ht : tauAbs d 0 = 3 := by simp [tauAbs, tau, h]
    omega

private lemma tauAbs_inc_d (d : ℕ) (b : ZMod 3)
    (h : 4 + tauAbs d b ≤ d) (hne : tau d b ≠ 0 ∨ 6 ≤ d) :
    4 + tauAbs (d + 1) b ≤ d + 1 := by
  rcases mod2_cases d with he | he
  · have he' : (d + 1) % 2 = 1 := by omega
    rcases zmod3_cases b with rfl | rfl | rfl
    · have t0 : tau d 0 = 0 := by simp [tau, he]
      have t1 : tauAbs (d + 1) 0 = 3 := by simp [tauAbs, tau, he']
      rcases hne with hne | h6
      · exact absurd t0 hne
      · omega
    · have t0 : tauAbs d 1 = 2 := by simp [tauAbs, tau, he]; decide
      have t1 : tauAbs (d + 1) 1 = 1 := by simp [tauAbs, tau, he']; decide
      omega
    · have t0 : tauAbs d 2 = 2 := by simp [tauAbs, tau, he]; decide
      have t1 : tauAbs (d + 1) 2 = 1 := by simp [tauAbs, tau, he']; decide
      omega
  · have he' : (d + 1) % 2 = 0 := by omega
    rcases zmod3_cases b with rfl | rfl | rfl
    · have t0 : tauAbs d 0 = 3 := by simp [tauAbs, tau, he]
      have t1 : tauAbs (d + 1) 0 = 0 := by simp [tauAbs, tau, he']
      omega
    · have t0 : tauAbs d 1 = 1 := by simp [tauAbs, tau, he]; decide
      have t1 : tauAbs (d + 1) 1 = 2 := by simp [tauAbs, tau, he']; decide
      omega
    · have t0 : tauAbs d 2 = 1 := by simp [tauAbs, tau, he]; decide
      have t1 : tauAbs (d + 1) 2 = 2 := by simp [tauAbs, tau, he']; decide
      omega

private lemma tauAbs_dec_d_opY (d : ℕ) (b : ZMod 3)
    (hge : 4 + tauAbs d b ≤ d)
    (hbig : tau d b = 2 ∨ tau d b = -2 ∨ tau d b = 3 ∨
            (6 + tauAbs d b ≤ d ∧ (tau d b ≠ 0 ∨ 8 ≤ d))) :
    4 + tauAbs (d - 1) b ≤ d - 1 := by
  rcases mod2_cases d with he | he
  · have he' : (d - 1) % 2 = 1 := by omega
    rcases zmod3_cases b with rfl | rfl | rfl
    · have t0 : tau d 0 = 0 := by simp [tau, he]
      have t1 : tauAbs (d - 1) 0 = 3 := by simp [tauAbs, tau, he']
      rcases hbig with h1 | h1 | h1 | ⟨_, h2 | h8⟩
      · omega
      · omega
      · omega
      · exact absurd t0 h2
      · omega
    · have t0 : tauAbs d 1 = 2 := by simp [tauAbs, tau, he]; decide
      have t1 : tauAbs (d - 1) 1 = 1 := by simp [tauAbs, tau, he']; decide
      omega
    · have t0 : tauAbs d 2 = 2 := by simp [tauAbs, tau, he]; decide
      have t1 : tauAbs (d - 1) 2 = 1 := by simp [tauAbs, tau, he']; decide
      omega
  · have he' : (d - 1) % 2 = 0 := by omega
    rcases zmod3_cases b with rfl | rfl | rfl
    · have t0 : tauAbs d 0 = 3 := by simp [tauAbs, tau, he]
      have t1 : tauAbs (d - 1) 0 = 0 := by simp [tauAbs, tau, he']
      omega
    · have t0 : tau d 1 = 1 := by simp [tau, he]; decide
      have ta0 : tauAbs d 1 = 1 := by simp [tauAbs, tau, he]; decide
      have t1 : tauAbs (d - 1) 1 = 2 := by simp [tauAbs, tau, he']; decide
      rcases hbig with h1 | h1 | h1 | ⟨h6, _⟩ <;> omega
    · have t0 : tau d 2 = -1 := by simp [tau, he]; decide
      have ta0 : tauAbs d 2 = 1 := by simp [tauAbs, tau, he]; decide
      have t1 : tauAbs (d - 1) 2 = 2 := by simp [tauAbs, tau, he']; decide
      rcases hbig with h1 | h1 | h1 | ⟨h6, _⟩ <;> omega

/- Section 2: Loopless multigraphs, cuts, orientations, and ValidInst -/

private def cut {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (A : Finset V) : Finset E :=
  Finset.univ.filter (fun e => (tail e ∈ A ∧ head e ∉ A) ∨ (tail e ∉ A ∧ head e ∈ A))

private def deg {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (A : Finset V) : ℕ :=
  (cut tail head A).card

private def ebtw {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (A B : Finset V) : ℕ :=
  (Finset.univ.filter (fun e => (tail e ∈ A ∧ head e ∈ B) ∨ (tail e ∈ B ∧ head e ∈ A))).card

private def bsum {V : Type} (β : V → ZMod 3) (A : Finset V) : ZMod 3 :=
  ∑ v ∈ A, β v

private def outEnd {V E : Type} (tail head : E → V) (dir : E → Bool) (e : E) : V :=
  if dir e then tail e else head e

private def inEnd {V E : Type} (tail head : E → V) (dir : E → Bool) (e : E) : V :=
  if dir e then head e else tail e

private def netOut {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (dir : E → Bool) (v : V) : ZMod 3 :=
  ∑ e : E, ((if outEnd tail head dir e = v then (1 : ZMod 3) else 0) -
    (if inEnd tail head dir e = v then (1 : ZMod 3) else 0))

private lemma deg_compl {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (A : Finset V) :
    deg tail head (Finset.univ \ A) = deg tail head A := by
  dsimp [deg, cut]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  tauto

private lemma bsum_compl {V : Type} [Fintype V] [DecidableEq V]
    (β : V → ZMod 3) (hsum : ∑ v : V, β v = 0) (A : Finset V) :
    bsum β (Finset.univ \ A) = - bsum β A := by
  have h := Finset.sum_sdiff (f := β) (Finset.subset_univ A)
  dsimp [bsum]
  rw [hsum] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma deg_empty {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) : deg tail head (∅ : Finset V) = 0 := by
  simp [deg, cut]

private lemma deg_univ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) : deg tail head (Finset.univ : Finset V) = 0 := by
  simp [deg, cut]

private lemma deg_disjoint_union {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) {A B : Finset V} (hd : Disjoint A B) :
    deg tail head (A ∪ B) + 2 * ebtw tail head A B = deg tail head A + deg tail head B := by
  classical
  have h1 : ∀ e : E,
      ((if e ∈ cut tail head (A ∪ B) then (1 : ℕ) else 0) +
       2 * (if (tail e ∈ A ∧ head e ∈ B) ∨ (tail e ∈ B ∧ head e ∈ A) then 1 else 0)) =
      (if e ∈ cut tail head A then 1 else 0) + (if e ∈ cut tail head B then 1 else 0) := by
    intro e
    have hAB := Finset.disjoint_left.mp hd
    simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases htA : tail e ∈ A <;> by_cases htB : tail e ∈ B <;>
      by_cases hhA : head e ∈ A <;> by_cases hhB : head e ∈ B
    all_goals first
      | exact absurd htB (hAB htA)
      | exact absurd hhB (hAB hhA)
      | simp [htA, htB, hhA, hhB]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset E)) rfl (fun e _ => h1 e)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] at hsum
  simpa [deg, ebtw, Finset.filter_mem_eq_inter, Finset.univ_inter] using hsum

private lemma deg_submod_inter_union {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (A B : Finset V) :
    deg tail head (A ∩ B) + deg tail head (A ∪ B) + 2 * ebtw tail head (A \ B) (B \ A) =
      deg tail head A + deg tail head B := by
  classical
  have h1 : ∀ e : E,
      ((if e ∈ cut tail head (A ∩ B) then (1 : ℕ) else 0) +
       (if e ∈ cut tail head (A ∪ B) then 1 else 0) +
       2 * (if (tail e ∈ A \ B ∧ head e ∈ B \ A) ∨ (tail e ∈ B \ A ∧ head e ∈ A \ B) then 1 else 0)) =
      (if e ∈ cut tail head A then 1 else 0) + (if e ∈ cut tail head B then 1 else 0) := by
    intro e
    simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    by_cases htA : tail e ∈ A <;> by_cases htB : tail e ∈ B <;>
      by_cases hhA : head e ∈ A <;> by_cases hhB : head e ∈ B <;>
      simp [htA, htB, hhA, hhB] <;> omega
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset E)) rfl (fun e _ => h1 e)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] at hsum
  simpa [deg, ebtw, Finset.filter_mem_eq_inter, Finset.univ_inter] using hsum

private lemma deg_submod_sdiff {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (A B : Finset V) :
    deg tail head (A \ B) + deg tail head (B \ A) +
      2 * ebtw tail head (A ∩ B) (Finset.univ \ (A ∪ B)) =
      deg tail head A + deg tail head B := by
  classical
  have h1 : ∀ e : E,
      ((if e ∈ cut tail head (A \ B) then (1 : ℕ) else 0) +
       (if e ∈ cut tail head (B \ A) then 1 else 0) +
       2 * (if (tail e ∈ A ∩ B ∧ head e ∈ Finset.univ \ (A ∪ B)) ∨
               (tail e ∈ Finset.univ \ (A ∪ B) ∧ head e ∈ A ∩ B) then 1 else 0)) =
      (if e ∈ cut tail head A then 1 else 0) + (if e ∈ cut tail head B then 1 else 0) := by
    intro e
    simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    by_cases htA : tail e ∈ A <;> by_cases htB : tail e ∈ B <;>
      by_cases hhA : head e ∈ A <;> by_cases hhB : head e ∈ B <;>
      simp [htA, htB, hhA, hhB] <;> omega
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset E)) rfl (fun e _ => h1 e)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] at hsum
  simpa [deg, ebtw, Finset.filter_mem_eq_inter, Finset.univ_inter] using hsum

private lemma bsum_disjoint_union {V : Type} [DecidableEq V]
    (β : V → ZMod 3) {A B : Finset V} (hd : Disjoint A B) :
    bsum β (A ∪ B) = bsum β A + bsum β B :=
  Finset.sum_union hd

private lemma bsum_inter_union {V : Type} [DecidableEq V]
    (β : V → ZMod 3) (A B : Finset V) :
    bsum β (A ∩ B) + bsum β (A ∪ B) = bsum β A + bsum β B := by
  dsimp [bsum]
  rw [add_comm]
  exact Finset.sum_union_inter

private lemma sum_netOut_eq_zero {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (dir : E → Bool) :
    ∑ v : V, netOut tail head dir v = 0 := by
  dsimp [netOut]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  simp [Finset.sum_sub_distrib]

private lemma netOut_rev {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (dir : E → Bool) (v : V) :
    netOut tail head (fun e => !(dir e)) v = - netOut tail head dir v := by
  dsimp [netOut, outEnd, inEnd]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : dir e = true
  · simp [h]
  · have hf : dir e = false := Bool.eq_false_iff.mpr h
    simp [hf]

private structure ValidInst (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool) : Prop where
  loopless : ∀ e : E, tail e ≠ head e
  card_ge3 : 3 ≤ Fintype.card V
  sum_beta : ∑ v : V, β v = 0
  root_deg : deg tail head {z₀} ≤ 4 + tauAbs (deg tail head {z₀}) (β z₀)
  root_net : netOut tail head dir₀ z₀ = β z₀
  cut_cond : ∀ A : Finset V, A.Nonempty → z₀ ∉ A → 2 ≤ (Finset.univ \ A).card →
    4 + tauAbs (deg tail head A) (bsum β A) ≤ deg tail head A

private def Extends {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ dir : E → Bool) : Prop :=
  (∀ e : E, (tail e = z₀ ∨ head e = z₀) → dir e = dir₀ e) ∧
  ∀ v : V, netOut tail head dir v = β v

private def intEdges {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (z₀ : V) : ℕ :=
  (Finset.univ.filter (fun e => tail e ≠ z₀ ∧ head e ≠ z₀)).card

/- Section 3: Base case |V| = 3 -/

private lemma orient_fin_hit_zmod3 (m : ℕ) (hm : 2 ≤ m) (target : ZMod 3) :
    ∃ s : Fin m → Bool, (∑ i : Fin m, (if s i then (1 : ZMod 3) else -1)) = target := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have h2 : ∀ t : ZMod 3, ∃ b0 b1 : Bool,
      ((if b0 then (1 : ZMod 3) else -1) + (if b1 then (1 : ZMod 3) else -1)) = t := by
    intro t
    rcases zmod3_cases t with rfl | rfl | rfl
    · exact ⟨true, false, by rfl⟩
    · exact ⟨false, false, by rfl⟩
    · exact ⟨true, true, by rfl⟩
  obtain ⟨b0, b1, hb⟩ := h2 (target - (k : ZMod 3))
  refine ⟨fun i => if i.val = 0 then b0 else if i.val = 1 then b1 else true, ?_⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : (∑ x : Fin k,
      if (if (x.succ.succ : Fin (k + 2)).val = 0 then b0
          else if (x.succ.succ : Fin (k + 2)).val = 1 then b1 else true)
      then (1 : ZMod 3) else -1) = (k : ZMod 3) := by
    have : ∀ x : Fin k,
        (if (if (x.succ.succ : Fin (k + 2)).val = 0 then b0
            else if (x.succ.succ : Fin (k + 2)).val = 1 then b1 else true)
        then (1 : ZMod 3) else -1) = 1 := by
      intro x
      simp only [Fin.val_succ]
      have hx0 : x.val + 1 + 1 ≠ 0 := by omega
      have hx1 : x.val + 1 + 1 ≠ 1 := by omega
      rw [if_neg hx0, if_neg hx1, if_pos rfl]
    simp [this]
  have h00 : (0 : Fin (k + 2)).val = 0 := rfl
  have h11 : (Fin.succ (0 : Fin (k + 1)) : Fin (k + 2)).val = 1 := rfl
  have ht0 : (if (if (0 : Fin (k + 2)).val = 0 then b0
      else if (0 : Fin (k + 2)).val = 1 then b1 else true) then (1 : ZMod 3) else -1) =
      (if b0 then 1 else -1) := by simp [h00]
  have ht1 : (if (if (Fin.succ (0 : Fin (k + 1)) : Fin (k + 2)).val = 0 then b0
      else if (Fin.succ (0 : Fin (k + 1)) : Fin (k + 2)).val = 1 then b1 else true)
      then (1 : ZMod 3) else -1) = (if b1 then 1 else -1) := by simp [h11]
  rw [ht0, ht1, hrest, ← add_assoc, hb]
  ring

private lemma base_card_three {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool)
    (hV : ValidInst V E tail head β z₀ dir₀) (h3 : Fintype.card V = 3) :
    ∃ dir : E → Bool, Extends tail head β z₀ dir₀ dir := by
  classical
  have hcard_sdiff : (Finset.univ.erase z₀).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_univ, h3]
  obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hcard_sdiff
  have huz : u ≠ z₀ := by
    have hm : u ∈ Finset.univ.erase z₀ := by rw [huv_eq]; simp
    exact (Finset.mem_erase.mp hm).1
  have hvz : v ≠ z₀ := by
    have hm : v ∈ Finset.univ.erase z₀ := by rw [huv_eq]; simp
    exact (Finset.mem_erase.mp hm).1
  have hv_all : ∀ x : V, x = z₀ ∨ x = u ∨ x = v := by
    intro x
    by_cases hx : x = z₀
    · exact Or.inl hx
    · have hm : x ∈ ({u, v} : Finset V) := by
        rw [← huv_eq]; exact Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Finset.mem_singleton.mp hm'))
  have hdu := hV.cut_cond {u} (Finset.singleton_nonempty u)
    (by simp [huz.symm]) (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h3]; simp)
  have hdv := hV.cut_cond {v} (Finset.singleton_nonempty v)
    (by simp [hvz.symm]) (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h3]; simp)
  have hdz := hV.root_deg
  have hdisj : Disjoint ({u} : Finset V) {v} := Finset.disjoint_singleton.mpr huv
  have hunion : ({u} ∪ {v} : Finset V) = Finset.univ \ {z₀} := by
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_univ, true_and]
    rcases hv_all x with rfl | rfl | rfl
    · simp [huz.symm, hvz.symm]
    · simp [huz]
    · simp [hvz]
  have hdeg_uv : deg tail head {z₀} + 2 * ebtw tail head {u} {v} =
      deg tail head {u} + deg tail head {v} := by
    have h := deg_disjoint_union tail head hdisj
    rw [hunion, deg_compl] at h
    exact h
  have hbuv : β u + β v + β z₀ = 0 := by
    have h1 := bsum_compl β hV.sum_beta {z₀}
    rw [← hunion, bsum_disjoint_union β hdisj] at h1
    simp only [bsum, Finset.sum_singleton] at h1
    linear_combination h1
  have htau6 : (6 : ℤ) ∣
      (tau (deg tail head {u}) (β u) + tau (deg tail head {v}) (β v) +
       tau (deg tail head {z₀}) (β z₀)) := by
    have h1 := tau_add_mod6 (deg tail head {u}) (deg tail head {v}) (deg tail head {z₀})
      (β u) (β v) (-β z₀) (by omega) (by linear_combination hbuv)
    have h2 := tau_neg_mod6 (deg tail head {z₀}) (β z₀)
    have h3' := dvd_add h1 h2
    have hring : tau (deg tail head {u}) (β u) + tau (deg tail head {v}) (β v) -
        tau (deg tail head {z₀}) (-β z₀) +
        (tau (deg tail head {z₀}) (-β z₀) + tau (deg tail head {z₀}) (β z₀)) =
        tau (deg tail head {u}) (β u) + tau (deg tail head {v}) (β v) +
        tau (deg tail head {z₀}) (β z₀) := by ring
    rwa [hring] at h3'
  have htri := tau_triangle_int _ _ _ (tau_range _ _) (tau_range _ _) (tau_range _ _) htau6
  simp only [bsum, Finset.sum_singleton] at hdu hdv
  have hm_ge2 : 2 ≤ ebtw tail head {u} {v} := by
    dsimp [tauAbs] at hdu hdv hdz
    omega
  let M : Finset E := Finset.univ.filter (fun e =>
    (tail e ∈ ({u} : Finset V) ∧ head e ∈ ({v} : Finset V)) ∨
    (tail e ∈ ({v} : Finset V) ∧ head e ∈ ({u} : Finset V)))
  have hM_card : 2 ≤ M.card := hm_ge2
  let base_u : ZMod 3 := ∑ e ∈ Finset.univ \ M,
    ((if outEnd tail head dir₀ e = u then (1 : ZMod 3) else 0) -
     (if inEnd tail head dir₀ e = u then (1 : ZMod 3) else 0))
  obtain ⟨s_fin, hs_sum⟩ := orient_fin_hit_zmod3 M.card hM_card (β u - base_u)
  let eM : M ≃ Fin M.card := (Fintype.equivFin M).trans (Fin.castOrderIso (Fintype.card_coe M)).toEquiv
  let dir : E → Bool := fun e =>
    if he : e ∈ M then
      if tail e = u then s_fin (eM ⟨e, he⟩) else !(s_fin (eM ⟨e, he⟩))
    else dir₀ e
  refine ⟨dir, ?_, ?_⟩
  · intro e hez
    have hnot : e ∉ M := by
      intro hm
      rcases (Finset.mem_filter.mp hm).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · simp only [Finset.mem_singleton] at ht hh
        rcases hez with h | h
        · exact huz (ht.symm.trans h)
        · exact hvz (hh.symm.trans h)
      · simp only [Finset.mem_singleton] at ht hh
        rcases hez with h | h
        · exact hvz (ht.symm.trans h)
        · exact huz (hh.symm.trans h)
    simp [dir, hnot]
  · have hnet_z0 : netOut tail head dir z₀ = β z₀ := by
      rw [← hV.root_net]
      dsimp [netOut]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : e ∈ M
      · rcases (Finset.mem_filter.mp he).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · simp only [Finset.mem_singleton] at ht hh
          have h1 : outEnd tail head dir e ≠ z₀ := by
            dsimp [outEnd]; split_ifs <;> simp [ht, hh, huz, hvz]
          have h2 : inEnd tail head dir e ≠ z₀ := by
            dsimp [inEnd]; split_ifs <;> simp [ht, hh, huz, hvz]
          have h3 : outEnd tail head dir₀ e ≠ z₀ := by
            dsimp [outEnd]; split_ifs <;> simp [ht, hh, huz, hvz]
          have h4 : inEnd tail head dir₀ e ≠ z₀ := by
            dsimp [inEnd]; split_ifs <;> simp [ht, hh, huz, hvz]
          simp [h1, h2, h3, h4]
        · simp only [Finset.mem_singleton] at ht hh
          have h1 : outEnd tail head dir e ≠ z₀ := by
            dsimp [outEnd]; split_ifs <;> simp [ht, hh, huz, hvz]
          have h2 : inEnd tail head dir e ≠ z₀ := by
            dsimp [inEnd]; split_ifs <;> simp [ht, hh, huz, hvz]
          have h3 : outEnd tail head dir₀ e ≠ z₀ := by
            dsimp [outEnd]; split_ifs <;> simp [ht, hh, huz, hvz]
          have h4 : inEnd tail head dir₀ e ≠ z₀ := by
            dsimp [inEnd]; split_ifs <;> simp [ht, hh, huz, hvz]
          simp [h1, h2, h3, h4]
      · have hdir : dir e = dir₀ e := by dsimp only [dir]; exact dif_neg he
        unfold outEnd inEnd; rw [hdir]
    have hnet_u : netOut tail head dir u = β u := by
      dsimp [netOut]
      rw [← Finset.sum_sdiff (Finset.subset_univ M)]
      have hout : (∑ e ∈ Finset.univ \ M,
          ((if outEnd tail head dir e = u then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir e = u then (1 : ZMod 3) else 0))) = base_u := by
        refine Finset.sum_congr rfl fun e he => ?_
        have hnot : e ∉ M := (Finset.mem_sdiff.mp he).2
        have hdir : dir e = dir₀ e := by dsimp only [dir]; exact dif_neg hnot
        unfold outEnd inEnd; rw [hdir]
      have hin : (∑ e ∈ M,
          ((if outEnd tail head dir e = u then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir e = u then (1 : ZMod 3) else 0))) = β u - base_u := by
        calc (∑ e ∈ M, ((if outEnd tail head dir e = u then (1 : ZMod 3) else 0) -
                (if inEnd tail head dir e = u then (1 : ZMod 3) else 0)))
            = ∑ e : M, ((if outEnd tail head dir e.1 = u then (1 : ZMod 3) else 0) -
                (if inEnd tail head dir e.1 = u then (1 : ZMod 3) else 0)) :=
              (Finset.sum_coe_sort M _).symm
          _ = ∑ e : M, (if s_fin (eM e) then (1 : ZMod 3) else -1) := by
              refine Finset.sum_congr rfl fun ⟨e, he⟩ _ => ?_
              rcases (Finset.mem_filter.mp he).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
              · simp only [Finset.mem_singleton] at ht hh
                have hdir : dir e = s_fin (eM ⟨e, he⟩) := by dsimp only [dir]; rw [dif_pos he, if_pos ht]
                unfold outEnd inEnd
                rw [hdir]
                by_cases hb : s_fin (eM ⟨e, he⟩) = true
                · simp [hb, ht, hh, huv.symm]
                · have hbf : s_fin (eM ⟨e, he⟩) = false := Bool.eq_false_iff.mpr hb
                  simp [hbf, ht, hh, huv.symm]
              · simp only [Finset.mem_singleton] at ht hh
                have hdir : dir e = !(s_fin (eM ⟨e, he⟩)) := by
                  dsimp only [dir]; rw [dif_pos he, if_neg (by rw [ht]; exact huv.symm)]
                unfold outEnd inEnd
                rw [hdir]
                by_cases hb : s_fin (eM ⟨e, he⟩) = true
                · simp [hb, ht, hh, huv.symm]
                · have hbf : s_fin (eM ⟨e, he⟩) = false := Bool.eq_false_iff.mpr hb
                  simp [hbf, ht, hh, huv.symm]
          _ = ∑ i : Fin M.card, (if s_fin i then (1 : ZMod 3) else -1) :=
              Fintype.sum_equiv eM _ _ (fun _ => rfl)
          _ = β u - base_u := hs_sum
      rw [hout, hin]
      ring
    intro x
    rcases hv_all x with hxz | hxu | hxv
    · rw [hxz]; exact hnet_z0
    · rw [hxu]; exact hnet_u
    · rw [hxv]
      have hsum0 := sum_netOut_eq_zero tail head dir
      have huniv3 : (Finset.univ : Finset V) = ({z₀} : Finset V) ∪ (({u} : Finset V) ∪ ({v} : Finset V)) := by
        ext y; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, true_iff]
        exact hv_all y
      have hd1 : Disjoint ({z₀} : Finset V) (({u} : Finset V) ∪ ({v} : Finset V)) := by
        simp [huz.symm, hvz.symm]
      rw [huniv3, Finset.sum_union hd1, Finset.sum_union hdisj,
        Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton,
        hnet_z0, hnet_u] at hsum0
      linear_combination hsum0 - hbuv

/- Section 4: Lovasz-Thomassen-Wu-Zhang Theorem 3.1 reductions and uncrossing -/

private def IH (N M D : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool),
    ValidInst V E tail head β z₀ dir₀ →
    (Fintype.card V < N ∨
      (Fintype.card V = N ∧ intEdges tail head z₀ < M) ∨
      (Fintype.card V = N ∧ intEdges tail head z₀ = M ∧ deg tail head {z₀} < D)) →
    ∃ dir : E → Bool, Extends tail head β z₀ dir₀ dir

private lemma deg_singleton_eq_inc {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (hloop : ∀ e, tail e ≠ head e) (v : V) :
    deg tail head {v} = (Finset.univ.filter (fun e => tail e = v ∨ head e = v)).card := by
  dsimp [deg, cut]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ⟨h, fun h' => hloop e (h.trans h'.symm)⟩
    · exact Or.inr ⟨fun h' => hloop e (h'.trans h.symm), h⟩

private lemma ebtw_singletons {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (u v : V) :
    ebtw tail head {u} {v} =
      (Finset.univ.filter (fun e => (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u))).card := by
  dsimp [ebtw]
  congr 1
  ext e
  simp

private lemma ebtw_comm {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (A B : Finset V) :
    ebtw tail head A B = ebtw tail head B A := by
  dsimp [ebtw]; congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto

private lemma ebtw_mono_right {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (A B₁ B₂ : Finset V) (hsub : B₁ ⊆ B₂) :
    ebtw tail head A B₁ ≤ ebtw tail head A B₂ := by
  dsimp [ebtw]
  refine Finset.card_le_card fun e he => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, hsub h2⟩
  · exact Or.inr ⟨hsub h1, h2⟩

private lemma ebtw_union_right {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (A B₁ B₂ : Finset V)
    (hd : Disjoint B₁ B₂) (hd₁ : Disjoint A B₁) (hd₂ : Disjoint A B₂) :
    ebtw tail head A (B₁ ∪ B₂) = ebtw tail head A B₁ + ebtw tail head A B₂ := by
  classical
  dsimp [ebtw]
  have h1 : Finset.univ.filter (fun e => (tail e ∈ A ∧ head e ∈ B₁ ∪ B₂) ∨
      (tail e ∈ B₁ ∪ B₂ ∧ head e ∈ A)) =
      Finset.univ.filter (fun e => (tail e ∈ A ∧ head e ∈ B₁) ∨ (tail e ∈ B₁ ∧ head e ∈ A)) ∪
      Finset.univ.filter (fun e => (tail e ∈ A ∧ head e ∈ B₂) ∨ (tail e ∈ B₂ ∧ head e ∈ A)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  have hdisj : Disjoint
      (Finset.univ.filter (fun e => (tail e ∈ A ∧ head e ∈ B₁) ∨ (tail e ∈ B₁ ∧ head e ∈ A)))
      (Finset.univ.filter (fun e => (tail e ∈ A ∧ head e ∈ B₂) ∨ (tail e ∈ B₂ ∧ head e ∈ A))) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
    have h12 := Finset.disjoint_left.mp hd
    have hA1 := Finset.disjoint_left.mp hd₁
    have hA2 := Finset.disjoint_left.mp hd₂
    rcases he1 with ⟨htA, hh1⟩ | ⟨ht1, hhA⟩ <;> rcases he2 with ⟨htA', hh2⟩ | ⟨ht2, hhA'⟩
    · exact h12 hh1 hh2
    · exact hA2 htA ht2
    · exact hA1 htA' ht1
    · exact h12 ht1 ht2
  rw [h1, Finset.card_union_of_disjoint hdisj]

private lemma ebtw_compl_eq_deg {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (A : Finset V) :
    ebtw tail head A (Finset.univ \ A) = deg tail head A := by
  dsimp [ebtw, deg, cut]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]

private lemma sum_netOut_finset {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (dir : E → Bool) (A : Finset V) :
    ∑ v ∈ A, netOut tail head dir v =
      ∑ e : E, ((if outEnd tail head dir e ∈ A then (1 : ZMod 3) else 0) -
        (if inEnd tail head dir e ∈ A then (1 : ZMod 3) else 0)) := by
  dsimp [netOut]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_sub_distrib]
  simp

private lemma claim1_no_tight_cut {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool)
    (hV : ValidInst V E tail head β z₀ dir₀)
    (hih : IH (Fintype.card V) (intEdges tail head z₀) (deg tail head {z₀}))
    (hno : ¬ ∃ dir : E → Bool, Extends tail head β z₀ dir₀ dir)
    (A : Finset V) (hA2 : 2 ≤ A.card) (hzA : z₀ ∉ A) (hcA : 2 ≤ (Finset.univ \ A).card) :
    6 + tauAbs (deg tail head A) (bsum β A) ≤ deg tail head A := by
  classical
  have hge := hV.cut_cond A (Finset.card_pos.mp (by omega)) hzA hcA
  apply ge_six_of_gt_four _ _ hge
  intro htight
  apply hno
  -- Step 1: G₁ = G / A on Option {v : V // v ∉ A}
  let V₁ := Option {v : V // v ∉ A}
  let E₁ := {e : E // ¬ (tail e ∈ A ∧ head e ∈ A)}
  let proj₁ : V → V₁ := fun v => if hv : v ∈ A then none else some ⟨v, hv⟩
  let tail₁ : E₁ → V₁ := fun e => proj₁ (tail e.1)
  let head₁ : E₁ → V₁ := fun e => proj₁ (head e.1)
  let β₁ : V₁ → ZMod 3 := fun x => match x with | none => bsum β A | some v => β v.1
  let z₁ : V₁ := some ⟨z₀, hzA⟩
  let dir₁₀ : E₁ → Bool := fun e => dir₀ e.1
  have hproj₁_eq_none : ∀ v : V, proj₁ v = none ↔ v ∈ A := by
    intro v; dsimp [proj₁]; split_ifs with hv <;> simp [hv]
  have hproj₁_some : ∀ x (v : V) (hv : v ∉ A), proj₁ x = some ⟨v, hv⟩ ↔ x = v := by
    intro x v hv
    dsimp [proj₁]
    split_ifs with hx
    · constructor
      · intro h; exact absurd h (by simp)
      · intro h; exact absurd (h ▸ hx) hv
    · exact ⟨fun h => congrArg Subtype.val (Option.some.inj h), fun h => congrArg some (Subtype.ext h)⟩
  have hcardV₁ : Fintype.card V₁ = (Finset.univ \ A).card + 1 := by
    dsimp [V₁]
    rw [Fintype.card_option, Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun v : V => v ∉ A) = Finset.univ \ A := by
      ext v; simp
    rw [hfilt]
  have hcardV₁_lt : Fintype.card V₁ < Fintype.card V := by
    have hle : A.card ≤ Fintype.card V := Finset.card_le_univ A
    rw [hcardV₁, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
    omega
  have hcardV₁_ge3 : 3 ≤ Fintype.card V₁ := by rw [hcardV₁]; omega
  -- Helper lifting B₁ : Finset V₁ to B : Finset V
  let lift₁ : Finset V₁ → Finset V := fun B₁ => Finset.univ.filter (fun v => proj₁ v ∈ B₁)
  have hlift₁_card : ∀ B₁ : Finset V₁, none ∉ B₁ → (lift₁ B₁).card = B₁.card := by
    intro B₁ hnot
    dsimp [lift₁]
    refine Finset.card_bij (fun v _ => proj₁ v) ?_ ?_ ?_
    · intro v hv; exact (Finset.mem_filter.mp hv).2
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 : proj₁ v₁ ≠ none := fun h => hnot (h ▸ (Finset.mem_filter.mp hv₁).2)
      have h2 : proj₁ v₂ ≠ none := fun h => hnot (h ▸ (Finset.mem_filter.mp hv₂).2)
      have hn1 : v₁ ∉ A := by rwa [← hproj₁_eq_none]
      have hn2 : v₂ ∉ A := by rwa [← hproj₁_eq_none]
      dsimp [proj₁] at heq
      rw [dif_neg hn1, dif_neg hn2] at heq
      exact congrArg Subtype.val (Option.some.inj heq)
    · intro x hx
      cases x with
      | none => exact absurd hx hnot
      | some w =>
        refine ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp [proj₁]; rw [dif_neg w.2]; exact hx
        · dsimp [proj₁]; rw [dif_neg w.2]
  have hlift₁_compl : ∀ B₁ : Finset V₁, lift₁ (Finset.univ \ B₁) = Finset.univ \ lift₁ B₁ := by
    intro B₁; ext v; simp [lift₁]
  have hlift₁_deg : ∀ B₁ : Finset V₁, deg tail₁ head₁ B₁ = deg tail head (lift₁ B₁) := by
    intro B₁
    dsimp [deg, cut]
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, tail₁, head₁] at he
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [lift₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact he
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lift₁] at he
      have hne_both : ¬ (tail e ∈ A ∧ head e ∈ A) := by
        rintro ⟨ht, hh⟩
        have h1 : proj₁ (tail e) = none := (hproj₁_eq_none _).mpr ht
        have h2 : proj₁ (head e) = none := (hproj₁_eq_none _).mpr hh
        rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [h1] at ha; rw [h2] at hb; exact hb ha
        · rw [h1] at ha; rw [h2] at hb; exact ha hb
      refine ⟨⟨e, hne_both⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
  have hlift₁_bsum : ∀ B₁ : Finset V₁, bsum β₁ B₁ = bsum β (lift₁ B₁) := by
    intro B₁
    by_cases hn : none ∈ B₁
    · have hsub : A ⊆ lift₁ B₁ := fun v hv =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [(hproj₁_eq_none v).mpr hv]; exact hn⟩
      dsimp [bsum]
      rw [← Finset.add_sum_erase B₁ β₁ hn, ← Finset.sum_sdiff hsub]
      dsimp only [β₁]
      rw [add_comm]
      congr 1
      symm
      refine Finset.sum_bij (fun v _ => proj₁ v) ?_ ?_ ?_ ?_
      · intro v hv
        have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
        have h2 : v ∉ A := (Finset.mem_sdiff.mp hv).2
        exact Finset.mem_erase.mpr ⟨by rwa [ne_eq, hproj₁_eq_none], h1⟩
      · intro v₁ hv₁ v₂ hv₂ heq
        have hn1 : v₁ ∉ A := (Finset.mem_sdiff.mp hv₁).2
        have hn2 : v₂ ∉ A := (Finset.mem_sdiff.mp hv₂).2
        dsimp [proj₁] at heq
        rw [dif_neg hn1, dif_neg hn2] at heq
        exact congrArg Subtype.val (Option.some.inj heq)
      · intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hxne, hxB⟩
        cases x with
        | none => exact absurd rfl hxne
        | some w =>
          refine ⟨w.1, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, w.2⟩, ?_⟩
          · dsimp [proj₁]; rw [dif_neg w.2]; exact hxB
          · dsimp [proj₁]; rw [dif_neg w.2]
      · intro v hv
        have hnv : v ∉ A := (Finset.mem_sdiff.mp hv).2
        dsimp [proj₁]; rw [dif_neg hnv]
    · dsimp [bsum]
      symm
      refine Finset.sum_bij (fun v _ => proj₁ v) ?_ ?_ ?_ ?_
      · intro v hv; exact (Finset.mem_filter.mp hv).2
      · intro v₁ hv₁ v₂ hv₂ heq
        have hn1 : v₁ ∉ A := by
          rw [← hproj₁_eq_none]; intro h; exact hn (h ▸ (Finset.mem_filter.mp hv₁).2)
        have hn2 : v₂ ∉ A := by
          rw [← hproj₁_eq_none]; intro h; exact hn (h ▸ (Finset.mem_filter.mp hv₂).2)
        dsimp [proj₁] at heq
        rw [dif_neg hn1, dif_neg hn2] at heq
        exact congrArg Subtype.val (Option.some.inj heq)
      · intro x hx
        cases x with
        | none => exact absurd hx hn
        | some w =>
          refine ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · dsimp [proj₁]; rw [dif_neg w.2]; exact hx
          · dsimp [proj₁]; rw [dif_neg w.2]
      · intro v hv
        have hnv : v ∉ A := by
          rw [← hproj₁_eq_none]; intro h; exact hn (h ▸ (Finset.mem_filter.mp hv).2)
        dsimp [proj₁]; rw [dif_neg hnv]
  have hlift₁_z1 : lift₁ {z₁} = {z₀} := by
    ext v
    simp only [lift₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, z₁, proj₁]
    split_ifs with hv
    · simp only [reduceCtorEq, false_iff]; intro h; exact hzA (h ▸ hv)
    · exact ⟨fun h => congrArg Subtype.val (Option.some.inj h), fun h => congrArg some (Subtype.ext h)⟩
  have hV₁ : ValidInst V₁ E₁ tail₁ head₁ β₁ z₁ dir₁₀ := by
    refine ⟨?_, hcardV₁_ge3, ?_, ?_, ?_, ?_⟩
    · intro ⟨e, he⟩ hEq
      dsimp only [tail₁, head₁, proj₁] at hEq
      split_ifs at hEq with ht hh
      · exact he ⟨ht, hh⟩
      · exact hV.loopless e (congrArg Subtype.val (Option.some.inj hEq))
    · have h := hlift₁_bsum Finset.univ
      have hu : lift₁ Finset.univ = Finset.univ := by ext v; simp [lift₁]
      rw [hu] at h
      exact h.trans hV.sum_beta
    · have hd := hlift₁_deg {z₁}
      rw [hlift₁_z1] at hd
      rw [hd]
      exact hV.root_deg
    · dsimp only [β₁, z₁]
      rw [← hV.root_net]
      dsimp [netOut]
      have hsub : (∑ e : E₁, ((if outEnd tail₁ head₁ dir₁₀ e = z₁ then (1 : ZMod 3) else 0) -
            (if inEnd tail₁ head₁ dir₁₀ e = z₁ then (1 : ZMod 3) else 0))) =
          ∑ e ∈ Finset.univ.filter (fun e : E => ¬ (tail e ∈ A ∧ head e ∈ A)),
            ((if outEnd tail head dir₀ e = z₀ then (1 : ZMod 3) else 0) -
             (if inEnd tail head dir₀ e = z₀ then (1 : ZMod 3) else 0)) := by
        refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
        · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
        · intro e₁ _ e₂ _ h; exact Subtype.ext h
        · intro e he; exact ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩
        · intro e _
          have hout : (outEnd tail₁ head₁ dir₁₀ e = z₁) ↔ (outEnd tail head dir₀ e.1 = z₀) := by
            dsimp [outEnd, tail₁, head₁, dir₁₀, z₁]
            split_ifs <;> exact hproj₁_some _ z₀ hzA
          have hin : (inEnd tail₁ head₁ dir₁₀ e = z₁) ↔ (inEnd tail head dir₀ e.1 = z₀) := by
            dsimp [inEnd, tail₁, head₁, dir₁₀, z₁]
            split_ifs <;> exact hproj₁_some _ z₀ hzA
          simp only [hout, hin]
      rw [hsub]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he => ?_
      have hboth : tail e ∈ A ∧ head e ∈ A := by
        by_contra hn; exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      have h1 : outEnd tail head dir₀ e ≠ z₀ := by
        dsimp [outEnd]; split_ifs <;> intro h
        · exact hzA (h ▸ hboth.1)
        · exact hzA (h ▸ hboth.2)
      have h2 : inEnd tail head dir₀ e ≠ z₀ := by
        dsimp [inEnd]; split_ifs <;> intro h
        · exact hzA (h ▸ hboth.2)
        · exact hzA (h ▸ hboth.1)
      simp [h1, h2]
    · intro B₁ hB₁ne hz₁B₁ hcB₁
      rw [hlift₁_deg B₁, hlift₁_bsum B₁]
      refine hV.cut_cond (lift₁ B₁) ?_ ?_ ?_
      · rcases hB₁ne with ⟨x, hx⟩
        cases x with
        | none =>
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
          exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [(hproj₁_eq_none a).mpr ha]; exact hx⟩⟩
        | some w =>
          exact ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [proj₁]; rw [dif_neg w.2]; exact hx⟩⟩
      · intro hmem
        have := (Finset.mem_filter.mp hmem).2
        dsimp [proj₁] at this
        rw [dif_neg hzA] at this
        exact hz₁B₁ this
      · rw [← hlift₁_compl]
        by_cases hn : none ∈ Finset.univ \ B₁
        · have hsub : A ⊆ lift₁ (Finset.univ \ B₁) := fun v hv =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [(hproj₁_eq_none v).mpr hv]; exact hn⟩
          exact hA2.trans (Finset.card_le_card hsub)
        · rw [hlift₁_card _ hn]; exact hcB₁
  obtain ⟨dir₁, hdir₁_z, hdir₁_net⟩ := hih V₁ E₁ tail₁ head₁ β₁ z₁ dir₁₀ hV₁ (Or.inl hcardV₁_lt)
  -- Step 2: G₂ = G / (V \ A) on Option {v : V // v ∈ A}
  let V₂ := Option {v : V // v ∈ A}
  let E₂ := {e : E // tail e ∈ A ∨ head e ∈ A}
  let proj₂ : V → V₂ := fun v => if hv : v ∈ A then some ⟨v, hv⟩ else none
  let tail₂ : E₂ → V₂ := fun e => proj₂ (tail e.1)
  let head₂ : E₂ → V₂ := fun e => proj₂ (head e.1)
  let β₂ : V₂ → ZMod 3 := fun x => match x with | none => -bsum β A | some v => β v.1
  let z₂ : V₂ := none
  let dir₂₀ : E₂ → Bool := fun e =>
    if h : ¬ (tail e.1 ∈ A ∧ head e.1 ∈ A) then dir₁ ⟨e.1, h⟩ else true
  have hproj₂_eq_none : ∀ v : V, proj₂ v = none ↔ v ∉ A := by
    intro v; dsimp [proj₂]; split_ifs with hv <;> simp [hv]
  have hproj₂_some : ∀ x (v : V) (hv : v ∈ A), proj₂ x = some ⟨v, hv⟩ ↔ x = v := by
    intro x v hv
    dsimp [proj₂]
    split_ifs with hx
    · exact ⟨fun h => congrArg Subtype.val (Option.some.inj h), fun h => congrArg some (Subtype.ext h)⟩
    · constructor
      · intro h; exact absurd h (by simp)
      · intro h; exact absurd (h.symm ▸ hv) hx
  have hcardV₂ : Fintype.card V₂ = A.card + 1 := by
    dsimp [V₂]; rw [Fintype.card_option, Fintype.card_coe]
  have hcardV₂_lt : Fintype.card V₂ < Fintype.card V := by
    rw [hcardV₂]
    have hs := Finset.card_sdiff_of_subset (Finset.subset_univ A)
    rw [Finset.card_univ] at hs
    omega
  have hcardV₂_ge3 : 3 ≤ Fintype.card V₂ := by rw [hcardV₂]; omega
  let lift₂ : Finset V₂ → Finset V := fun B₂ => Finset.univ.filter (fun v => proj₂ v ∈ B₂)
  have hlift₂_card_no_none : ∀ B₂ : Finset V₂, none ∉ B₂ → (lift₂ B₂).card = B₂.card := by
    intro B₂ hnot
    dsimp [lift₂]
    refine Finset.card_bij (fun v _ => proj₂ v) ?_ ?_ ?_
    · intro v hv; exact (Finset.mem_filter.mp hv).2
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 : v₁ ∈ A := by
        by_contra hn; exact hnot (((hproj₂_eq_none v₁).mpr hn) ▸ (Finset.mem_filter.mp hv₁).2)
      have h2 : v₂ ∈ A := by
        by_contra hn; exact hnot (((hproj₂_eq_none v₂).mpr hn) ▸ (Finset.mem_filter.mp hv₂).2)
      dsimp [proj₂] at heq
      rw [dif_pos h1, dif_pos h2] at heq
      exact congrArg Subtype.val (Option.some.inj heq)
    · intro x hx
      cases x with
      | none => exact absurd hx hnot
      | some w =>
        refine ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp [proj₂, w.2, hx]
        · simp [proj₂, w.2]
  have hlift₂_subA : ∀ B₂ : Finset V₂, none ∉ B₂ → lift₂ B₂ ⊆ A := by
    intro B₂ hnot v hv
    by_contra hn
    exact hnot (((hproj₂_eq_none v).mpr hn) ▸ (Finset.mem_filter.mp hv).2)
  have hlift₂_deg : ∀ B₂ : Finset V₂, deg tail₂ head₂ B₂ = deg tail head (lift₂ B₂) := by
    intro B₂
    dsimp [deg, cut]
    refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, tail₂, head₂] at he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [lift₂] using he⟩
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lift₂] at he
      have hor : tail e ∈ A ∨ head e ∈ A := by
        by_contra hno
        push_neg at hno
        have h1 : proj₂ (tail e) = none := (hproj₂_eq_none _).mpr hno.1
        have h2 : proj₂ (head e) = none := (hproj₂_eq_none _).mpr hno.2
        rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [h1] at ha; rw [h2] at hb; exact hb ha
        · rw [h1] at ha; rw [h2] at hb; exact ha hb
      exact ⟨⟨e, hor⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
  have hlift₂_bsum_no_none : ∀ B₂ : Finset V₂, none ∉ B₂ → bsum β₂ B₂ = bsum β (lift₂ B₂) := by
    intro B₂ hnot
    dsimp [bsum]
    symm
    refine Finset.sum_bij (fun v _ => proj₂ v) ?_ ?_ ?_ ?_
    · intro v hv; exact (Finset.mem_filter.mp hv).2
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 : v₁ ∈ A := hlift₂_subA B₂ hnot hv₁
      have h2 : v₂ ∈ A := hlift₂_subA B₂ hnot hv₂
      dsimp [proj₂] at heq; rw [dif_pos h1, dif_pos h2] at heq
      exact congrArg Subtype.val (Option.some.inj heq)
    · intro x hx
      cases x with
      | none => exact absurd hx hnot
      | some w =>
        refine ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp [proj₂, w.2, hx]
        · simp [proj₂, w.2]
    · intro v hv
      have h1 : v ∈ A := hlift₂_subA B₂ hnot hv
      dsimp [proj₂]; rw [dif_pos h1]
  have hlift₂_none : lift₂ {z₂} = Finset.univ \ A := by
    ext v; simp [lift₂, z₂, hproj₂_eq_none]
  have hV₂ : ValidInst V₂ E₂ tail₂ head₂ β₂ z₂ dir₂₀ := by
    refine ⟨?_, hcardV₂_ge3, ?_, ?_, ?_, ?_⟩
    · intro ⟨e, he⟩ hEq
      dsimp only [tail₂, head₂, proj₂] at hEq
      by_cases ht : tail e ∈ A <;> by_cases hh : head e ∈ A <;> simp [ht, hh] at hEq
      · exact hV.loopless e (congrArg Subtype.val (Option.some.inj hEq))
      · rcases he with h | h
        · exact ht h
        · exact hh h
    · have h1 := Finset.add_sum_erase (Finset.univ : Finset V₂) β₂ (Finset.mem_univ none)
      have h2 := hlift₂_bsum_no_none (Finset.univ.erase none) (Finset.notMem_erase _ _)
      have h3 : lift₂ (Finset.univ.erase none) = A := by
        ext v; simp [lift₂, hproj₂_eq_none]
      rw [h3] at h2
      dsimp [bsum] at h2
      rw [← h1, h2]
      dsimp [β₂, bsum]
      ring
    · have hd := hlift₂_deg {z₂}
      rw [hlift₂_none, deg_compl] at hd
      rw [hd]
      dsimp [β₂, z₂]
      rw [tauAbs_neg]
      exact le_of_eq htight
    · have hnetA : netOut tail₁ head₁ dir₁ none = bsum β A := hdir₁_net none
      dsimp [β₂, z₂]
      rw [← hnetA]
      dsimp [netOut]
      rw [← Finset.sum_neg_distrib]
      have hcut_sub1 : ∀ e : E₁, e.1 ∉ cut tail head A →
          ((if outEnd tail₁ head₁ dir₁ e = none then (1 : ZMod 3) else 0) -
           (if inEnd tail₁ head₁ dir₁ e = none then (1 : ZMod 3) else 0)) = 0 := by
        intro ⟨e, he⟩ hnc
        have hnt : tail e ∉ A := by
          intro ht
          have hh : head e ∉ A := fun hh => he ⟨ht, hh⟩
          exact hnc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ht, hh⟩⟩)
        have hnh : head e ∉ A := by
          intro hh
          exact hnc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hnt, hh⟩⟩)
        have h1 : outEnd tail₁ head₁ dir₁ ⟨e, he⟩ ≠ none := by
          dsimp [outEnd, tail₁, head₁]; split_ifs <;> simp [hproj₁_eq_none, hnt, hnh]
        have h2 : inEnd tail₁ head₁ dir₁ ⟨e, he⟩ ≠ none := by
          dsimp [inEnd, tail₁, head₁]; split_ifs <;> simp [hproj₁_eq_none, hnt, hnh]
        simp [h1, h2]
      have hcut_sub2 : ∀ e : E₂, e.1 ∉ cut tail head A →
          ((if outEnd tail₂ head₂ dir₂₀ e = none then (1 : ZMod 3) else 0) -
           (if inEnd tail₂ head₂ dir₂₀ e = none then (1 : ZMod 3) else 0)) = 0 := by
        intro ⟨e, he⟩ hnc
        have hboth : tail e ∈ A ∧ head e ∈ A := by
          rcases he with ht | hh
          · refine ⟨ht, ?_⟩
            by_contra hnh; exact hnc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ht, hnh⟩⟩)
          · refine ⟨?_, hh⟩
            by_contra hnt; exact hnc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hnt, hh⟩⟩)
        have h1 : outEnd tail₂ head₂ dir₂₀ ⟨e, he⟩ ≠ none := by
          dsimp [outEnd, tail₂, head₂]; split_ifs <;> simp [hproj₂_eq_none, hboth.1, hboth.2]
        have h2 : inEnd tail₂ head₂ dir₂₀ ⟨e, he⟩ ≠ none := by
          dsimp [inEnd, tail₂, head₂]; split_ifs <;> simp [hproj₂_eq_none, hboth.1, hboth.2]
        simp [h1, h2]
      have hs1 : (∑ e : E₁, -((if outEnd tail₁ head₁ dir₁ e = none then (1 : ZMod 3) else 0) -
            (if inEnd tail₁ head₁ dir₁ e = none then (1 : ZMod 3) else 0))) =
          ∑ e ∈ Finset.univ.filter (fun e : E₁ => e.1 ∈ cut tail head A),
            -((if outEnd tail₁ head₁ dir₁ e = none then (1 : ZMod 3) else 0) -
              (if inEnd tail₁ head₁ dir₁ e = none then (1 : ZMod 3) else 0)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he => ?_
        have hnc : e.1 ∉ cut tail head A := fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [hcut_sub1 e hnc, neg_zero]
      have hs2 : (∑ e : E₂, ((if outEnd tail₂ head₂ dir₂₀ e = none then (1 : ZMod 3) else 0) -
            (if inEnd tail₂ head₂ dir₂₀ e = none then (1 : ZMod 3) else 0))) =
          ∑ e ∈ Finset.univ.filter (fun e : E₂ => e.1 ∈ cut tail head A),
            ((if outEnd tail₂ head₂ dir₂₀ e = none then (1 : ZMod 3) else 0) -
             (if inEnd tail₂ head₂ dir₂₀ e = none then (1 : ZMod 3) else 0)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he => ?_
        have hnc : e.1 ∉ cut tail head A := fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact hcut_sub2 e hnc
      rw [hs1, hs2]
      refine Finset.sum_bij (fun e he => ⟨e.1, by
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he).2).2 with ⟨_, hh⟩ | ⟨ht, _⟩
        · exact fun h => hh h.2
        · exact fun h => ht h.1⟩) ?_ ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
      · intro e₁ _ e₂ _ h; exact Subtype.ext (Subtype.mk.inj h)
      · intro e he
        have hc := (Finset.mem_filter.mp he).2
        refine ⟨⟨e.1, by
          rcases (Finset.mem_filter.mp hc).2 with ⟨ht, _⟩ | ⟨_, hh⟩
          · exact Or.inl ht
          · exact Or.inr hh⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, Subtype.ext rfl⟩
      · intro e he
        have hc := (Finset.mem_filter.mp he).2
        have hne_both : ¬ (tail e.1 ∈ A ∧ head e.1 ∈ A) := by
          rcases (Finset.mem_filter.mp hc).2 with ⟨_, hh⟩ | ⟨ht, _⟩
          · exact fun h => hh h.2
          · exact fun h => ht h.1
        have hdir : dir₂₀ e = dir₁ ⟨e.1, hne_both⟩ := dif_pos hne_both
        simp only [outEnd, inEnd, tail₁, head₁, tail₂, head₂, hdir]
        rcases (Finset.mem_filter.mp hc).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · by_cases hd : dir₁ ⟨e.1, hne_both⟩ = true
          · simp [hd, hproj₁_eq_none, hproj₂_eq_none, ht, hh]
          · have hdf : dir₁ ⟨e.1, hne_both⟩ = false := Bool.eq_false_iff.mpr hd
            simp [hdf, hproj₁_eq_none, hproj₂_eq_none, ht, hh]
        · by_cases hd : dir₁ ⟨e.1, hne_both⟩ = true
          · simp [hd, hproj₁_eq_none, hproj₂_eq_none, ht, hh]
          · have hdf : dir₁ ⟨e.1, hne_both⟩ = false := Bool.eq_false_iff.mpr hd
            simp [hdf, hproj₁_eq_none, hproj₂_eq_none, ht, hh]
    · intro B₂ hB₂ne hz₂B₂ hcB₂
      rw [hlift₂_deg B₂, hlift₂_bsum_no_none B₂ hz₂B₂]
      have hsubA : lift₂ B₂ ⊆ A := hlift₂_subA B₂ hz₂B₂
      refine hV.cut_cond (lift₂ B₂) ?_ ?_ ?_
      · rcases hB₂ne with ⟨x, hx⟩
        cases x with
        | none => exact absurd hx hz₂B₂
        | some w =>
          exact ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [proj₂, w.2, hx]⟩⟩
      · exact fun hz => hzA (hsubA hz)
      · exact hcA.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hsubA))
  obtain ⟨dir₂, hdir₂_z, hdir₂_net⟩ := hih V₂ E₂ tail₂ head₂ β₂ z₂ dir₂₀ hV₂ (Or.inl hcardV₂_lt)
  -- Step 3: Glue dir₁ and dir₂ into dir on E!
  let dir : E → Bool := fun e =>
    if h : tail e ∈ A ∨ head e ∈ A then dir₂ ⟨e, h⟩
    else dir₁ ⟨e, fun hboth => h (Or.inl hboth.1)⟩
  have hdir_eq1 : ∀ e : E₁, dir e.1 = dir₁ e := by
    intro ⟨e, he⟩
    dsimp only [dir]
    by_cases h : tail e ∈ A ∨ head e ∈ A
    · rw [dif_pos h]
      have hinc : tail₂ ⟨e, h⟩ = z₂ ∨ head₂ ⟨e, h⟩ = z₂ := by
        dsimp [tail₂, head₂, z₂]
        rw [hproj₂_eq_none, hproj₂_eq_none]
        by_contra hno
        push_neg at hno
        exact he hno
      have hz := hdir₂_z ⟨e, h⟩ hinc
      dsimp only [dir₂₀] at hz
      rw [dif_pos he] at hz
      exact hz
    · rw [dif_neg h]
  have hdir_eq2 : ∀ e : E₂, dir e.1 = dir₂ e := by
    intro ⟨e, he⟩; dsimp only [dir]; rw [dif_pos he]
  refine ⟨dir, ?_, ?_⟩
  · intro e hez
    have hnot : ¬ (tail e ∈ A ∧ head e ∈ A) := by
      rintro ⟨ht, hh⟩
      rcases hez with h | h
      · exact hzA (h ▸ ht)
      · exact hzA (h ▸ hh)
    rw [hdir_eq1 ⟨e, hnot⟩]
    have hinc : tail₁ ⟨e, hnot⟩ = z₁ ∨ head₁ ⟨e, hnot⟩ = z₁ := by
      dsimp [tail₁, head₁, z₁, proj₁]
      rcases hez with h | h
      · left; rw [h, dif_neg hzA]
      · right; rw [h, dif_neg hzA]
    exact hdir₁_z ⟨e, hnot⟩ hinc
  · intro v
    by_cases hv : v ∈ A
    · have h2 := hdir₂_net (some ⟨v, hv⟩)
      dsimp [β₂] at h2
      rw [← h2]
      dsimp [netOut]
      have hsub : (∑ e : E₂, ((if outEnd tail₂ head₂ dir₂ e = some ⟨v, hv⟩ then (1 : ZMod 3) else 0) -
            (if inEnd tail₂ head₂ dir₂ e = some ⟨v, hv⟩ then (1 : ZMod 3) else 0))) =
          ∑ e ∈ Finset.univ.filter (fun e : E => tail e ∈ A ∨ head e ∈ A),
            ((if outEnd tail head dir e = v then (1 : ZMod 3) else 0) -
             (if inEnd tail head dir e = v then (1 : ZMod 3) else 0)) := by
        refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
        · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
        · intro e₁ _ e₂ _ h; exact Subtype.ext h
        · intro e he; exact ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩
        · intro e _
          have hd := hdir_eq2 e
          have hout : (outEnd tail₂ head₂ dir₂ e = some ⟨v, hv⟩) ↔ (outEnd tail head dir e.1 = v) := by
            dsimp [outEnd, tail₂, head₂]; rw [hd]
            split_ifs <;> exact hproj₂_some _ v hv
          have hin : (inEnd tail₂ head₂ dir₂ e = some ⟨v, hv⟩) ↔ (inEnd tail head dir e.1 = v) := by
            dsimp [inEnd, tail₂, head₂]; rw [hd]
            split_ifs <;> exact hproj₂_some _ v hv
          simp only [hout, hin]
      rw [hsub]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he => ?_
      have hno : ¬ (tail e ∈ A ∨ head e ∈ A) := fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h1 : outEnd tail head dir e ≠ v := by
        dsimp [outEnd]; split_ifs <;> intro h
        · exact hno (Or.inl (h.symm ▸ hv))
        · exact hno (Or.inr (h.symm ▸ hv))
      have h2' : inEnd tail head dir e ≠ v := by
        dsimp [inEnd]; split_ifs <;> intro h
        · exact hno (Or.inr (h.symm ▸ hv))
        · exact hno (Or.inl (h.symm ▸ hv))
      simp [h1, h2']
    · have h1 := hdir₁_net (some ⟨v, hv⟩)
      dsimp [β₁] at h1
      rw [← h1]
      dsimp [netOut]
      have hsub : (∑ e : E₁, ((if outEnd tail₁ head₁ dir₁ e = some ⟨v, hv⟩ then (1 : ZMod 3) else 0) -
            (if inEnd tail₁ head₁ dir₁ e = some ⟨v, hv⟩ then (1 : ZMod 3) else 0))) =
          ∑ e ∈ Finset.univ.filter (fun e : E => ¬ (tail e ∈ A ∧ head e ∈ A)),
            ((if outEnd tail head dir e = v then (1 : ZMod 3) else 0) -
             (if inEnd tail head dir e = v then (1 : ZMod 3) else 0)) := by
        refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
        · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩
        · intro e₁ _ e₂ _ h; exact Subtype.ext h
        · intro e he; exact ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩
        · intro e _
          have hd := hdir_eq1 e
          have hout : (outEnd tail₁ head₁ dir₁ e = some ⟨v, hv⟩) ↔ (outEnd tail head dir e.1 = v) := by
            dsimp [outEnd, tail₁, head₁]; rw [hd]
            split_ifs <;> exact hproj₁_some _ v hv
          have hin : (inEnd tail₁ head₁ dir₁ e = some ⟨v, hv⟩) ↔ (inEnd tail head dir e.1 = v) := by
            dsimp [inEnd, tail₁, head₁]; rw [hd]
            split_ifs <;> exact hproj₁_some _ v hv
          simp only [hout, hin]
      rw [hsub]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he => ?_
      have hboth : tail e ∈ A ∧ head e ∈ A := by
        by_contra hn; exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      have h1' : outEnd tail head dir e ≠ v := by
        dsimp [outEnd]; split_ifs <;> intro h
        · exact hv (h ▸ hboth.1)
        · exact hv (h ▸ hboth.2)
      have h2' : inEnd tail head dir e ≠ v := by
        dsimp [inEnd]; split_ifs <;> intro h
        · exact hv (h ▸ hboth.2)
        · exact hv (h ▸ hboth.1)
      simp [h1', h2']

/- Helper primitives for single-edge deletion, pair lifting, and Claims 2-5 -/

private lemma delete_one_edge_lift {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool)
    (hV : ValidInst V E tail head β z₀ dir₀)
    (e₀ : E) (b₀ : Bool)
    (hb₀_z : (tail e₀ = z₀ ∨ head e₀ = z₀) → b₀ = dir₀ e₀)
    (hih : IH (Fintype.card V) (intEdges tail head z₀) (deg tail head {z₀}))
    (hred : (tail e₀ ≠ z₀ ∧ head e₀ ≠ z₀) ∨ (tail e₀ = z₀ ∨ head e₀ = z₀))
    (hcut_ok : ∀ A : Finset V, A.Nonempty → z₀ ∉ A → 2 ≤ (Finset.univ \ A).card →
      let u := outEnd tail head (fun _ => b₀) e₀
      let w := inEnd tail head (fun _ => b₀) e₀
      let d' := deg tail head A - if e₀ ∈ cut tail head A then 1 else 0
      let b' := bsum β A - (if u ∈ A ∧ w ∉ A then 1 else 0) + (if w ∈ A ∧ u ∉ A then 1 else 0)
      4 + tauAbs d' b' ≤ d') :
    ∃ dir : E → Bool, Extends tail head β z₀ dir₀ dir := by
  classical
  let E' := {e : E // e ≠ e₀}
  let tail' : E' → V := fun e => tail e.1
  let head' : E' → V := fun e => head e.1
  let u : V := outEnd tail head (fun _ => b₀) e₀
  let w : V := inEnd tail head (fun _ => b₀) e₀
  have huw : u ≠ w := by
    dsimp [u, w, outEnd, inEnd]; split_ifs
    · exact hV.loopless e₀
    · exact (hV.loopless e₀).symm
  let β' : V → ZMod 3 := fun v => β v - (if v = u then 1 else 0) + (if v = w then 1 else 0)
  let dir'₀ : E' → Bool := fun e => dir₀ e.1
  have hdeg' : ∀ A : Finset V, deg tail' head' A = deg tail head A - if e₀ ∈ cut tail head A then 1 else 0 := by
    intro A
    have hcard : (cut tail' head' A).card = ((cut tail head A).erase e₀).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        exact Finset.mem_erase.mpr ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩⟩
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        rcases Finset.mem_erase.mp he with ⟨hne, hc⟩
        exact ⟨⟨e, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩, rfl⟩
    dsimp [deg]
    rw [hcard]
    by_cases hm : e₀ ∈ cut tail head A
    · rw [if_pos hm, Finset.card_erase_of_mem hm]
    · rw [if_neg hm, Finset.erase_eq_of_notMem hm, Nat.sub_zero]
  have hbsum' : ∀ A : Finset V, bsum β' A =
      bsum β A - (if u ∈ A ∧ w ∉ A then 1 else 0) + (if w ∈ A ∧ u ∉ A then 1 else 0) := by
    intro A
    dsimp [bsum, β']
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    by_cases hu : u ∈ A <;> by_cases hw : w ∈ A <;> simp [hu, hw]
  have hsum_beta' : ∑ v : V, β' v = 0 := by
    have h := hbsum' Finset.univ
    simp only [Finset.mem_univ, not_true_eq_false, and_false, ↓reduceIte, sub_zero, add_zero] at h
    exact h.trans hV.sum_beta
  have hroot_net' : netOut tail' head' dir'₀ z₀ = β' z₀ := by
    have hsplit : netOut tail head dir₀ z₀ =
        netOut tail' head' dir'₀ z₀ +
        ((if outEnd tail head dir₀ e₀ = z₀ then (1 : ZMod 3) else 0) -
         (if inEnd tail head dir₀ e₀ = z₀ then (1 : ZMod 3) else 0)) := by
      dsimp [netOut]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀), add_comm]
      congr 1
      symm
      refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
      · intro e _; exact Finset.mem_erase.mpr ⟨e.2, Finset.mem_univ _⟩
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        exact ⟨⟨e, (Finset.mem_erase.mp he).1⟩, Finset.mem_univ _, rfl⟩
      · intro e _; rfl
    have hterm : ((if outEnd tail head dir₀ e₀ = z₀ then (1 : ZMod 3) else 0) -
        (if inEnd tail head dir₀ e₀ = z₀ then (1 : ZMod 3) else 0)) =
        (if z₀ = u then (1 : ZMod 3) else 0) - (if z₀ = w then 1 else 0) := by
      by_cases hinc : tail e₀ = z₀ ∨ head e₀ = z₀
      · have hbe := hb₀_z hinc
        have hu' : outEnd tail head dir₀ e₀ = u := by dsimp [u, outEnd]; simp [hbe]
        have hw' : inEnd tail head dir₀ e₀ = w := by dsimp [w, inEnd]; simp [hbe]
        simp only [hu', hw', eq_comm]
      · have h1 : outEnd tail head dir₀ e₀ ≠ z₀ := by
          dsimp [outEnd]; split_ifs <;> intro h <;> exact hinc (by simp [h])
        have h2 : inEnd tail head dir₀ e₀ ≠ z₀ := by
          dsimp [inEnd]; split_ifs <;> intro h <;> exact hinc (by simp [h])
        have h3 : z₀ ≠ u := by
          dsimp [u, outEnd]; split_ifs <;> intro h <;> exact hinc (by simp [h])
        have h4 : z₀ ≠ w := by
          dsimp [w, inEnd]; split_ifs <;> intro h <;> exact hinc (by simp [h])
        simp [h1, h2, h3, h4]
    have hrn := hV.root_net
    rw [hsplit, hterm] at hrn
    dsimp [β']
    linear_combination hrn
  have hroot_deg' : deg tail' head' {z₀} ≤ 4 + tauAbs (deg tail' head' {z₀}) (β' z₀) := by
    rw [hdeg' {z₀}]
    have hrz := hV.root_deg
    by_cases hm : e₀ ∈ cut tail head {z₀}
    · rw [if_pos hm]
      have hpos : 1 ≤ deg tail head {z₀} := Finset.card_pos.mpr ⟨e₀, hm⟩
      have hinc : tail e₀ = z₀ ∨ head e₀ = z₀ := by
        rcases (Finset.mem_filter.mp hm).2 with ⟨ht, _⟩ | ⟨_, hh⟩
        · exact Or.inl (Finset.mem_singleton.mp ht)
        · exact Or.inr (Finset.mem_singleton.mp hh)
      have hzuw : z₀ = u ∨ z₀ = w := by
        dsimp [u, w, outEnd, inEnd]; split_ifs <;> tauto
      rcases hzuw with rfl | rfl
      · have hb' : β' u = β u - 1 := by dsimp [β']; rw [if_pos rfl, if_neg huw]; ring
        rw [hb']
        have hst := (tauAbs_step_sub_one (deg tail head {u}) (β u) hpos).1
        omega
      · have hb' : β' w = β w + 1 := by dsimp [β']; rw [if_neg huw.symm, if_pos rfl]; ring
        rw [hb']
        have hst := (tauAbs_step_add_one (deg tail head {w}) (β w) hpos).1
        omega
    · rw [if_neg hm, Nat.sub_zero]
      have hnot_inc : ¬ (tail e₀ = z₀ ∨ head e₀ = z₀) := by
        intro hinc
        apply hm
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hinc with ht | hh
        · exact Or.inl ⟨Finset.mem_singleton.mpr ht, by simp [Ne.symm (ht ▸ hV.loopless e₀)]⟩
        · exact Or.inr ⟨by simp [hh ▸ hV.loopless e₀], Finset.mem_singleton.mpr hh⟩
      have h3 : z₀ ≠ u := by dsimp [u, outEnd]; split_ifs <;> intro h <;> exact hnot_inc (by simp [h])
      have h4 : z₀ ≠ w := by dsimp [w, inEnd]; split_ifs <;> intro h <;> exact hnot_inc (by simp [h])
      have hb' : β' z₀ = β z₀ := by dsimp [β']; rw [if_neg h3, if_neg h4]; ring
      rw [hb']
      exact hrz
  have hV' : ValidInst V E' tail' head' β' z₀ dir'₀ := by
    refine ⟨fun e => hV.loopless e.1, hV.card_ge3, hsum_beta', hroot_deg', hroot_net', ?_⟩
    intro A hAne hzA hcA
    rw [hdeg' A, hbsum' A]
    exact hcut_ok A hAne hzA hcA
  have hint_eq : intEdges tail' head' z₀ =
      intEdges tail head z₀ - if tail e₀ ≠ z₀ ∧ head e₀ ≠ z₀ then 1 else 0 := by
    dsimp [intEdges]
    have hcard : (Finset.univ.filter (fun e : E' => tail' e ≠ z₀ ∧ head' e ≠ z₀)).card =
        ((Finset.univ.filter (fun e : E => tail e ≠ z₀ ∧ head e ≠ z₀)).erase e₀).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he
        exact Finset.mem_erase.mpr ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩⟩
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he
        rcases Finset.mem_erase.mp he with ⟨hne, hf⟩
        exact ⟨⟨e, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩, rfl⟩
    rw [hcard]
    by_cases hi : tail e₀ ≠ z₀ ∧ head e₀ ≠ z₀
    · have hm : e₀ ∈ Finset.univ.filter (fun e : E => tail e ≠ z₀ ∧ head e ≠ z₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [if_pos hi, Finset.card_erase_of_mem hm]
    · have hnot : e₀ ∉ Finset.univ.filter (fun e : E => tail e ≠ z₀ ∧ head e ≠ z₀) := by
        simp [hi]
      rw [if_neg hi, Finset.erase_eq_of_notMem hnot, Nat.sub_zero]
  have hmeas : Fintype.card V < Fintype.card V ∨
      (Fintype.card V = Fintype.card V ∧ intEdges tail' head' z₀ < intEdges tail head z₀) ∨
      (Fintype.card V = Fintype.card V ∧ intEdges tail' head' z₀ = intEdges tail head z₀ ∧
        deg tail' head' {z₀} < deg tail head {z₀}) := by
    by_cases hi : tail e₀ ≠ z₀ ∧ head e₀ ≠ z₀
    · right; left
      refine ⟨rfl, ?_⟩
      have hpos : 1 ≤ intEdges tail head z₀ :=
        Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      rw [hint_eq, if_pos hi]; omega
    · right; right
      refine ⟨rfl, by rw [hint_eq, if_neg hi]; omega, ?_⟩
      have hinc : tail e₀ = z₀ ∨ head e₀ = z₀ := by tauto
      have hmem : e₀ ∈ cut tail head {z₀} := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hinc with ht | hh
        · exact Or.inl ⟨Finset.mem_singleton.mpr ht, by simp [Ne.symm (ht ▸ hV.loopless e₀)]⟩
        · exact Or.inr ⟨by simp [hh ▸ hV.loopless e₀], Finset.mem_singleton.mpr hh⟩
      have hpos : 1 ≤ deg tail head {z₀} := Finset.card_pos.mpr ⟨e₀, hmem⟩
      rw [hdeg' {z₀}, if_pos hmem]; omega
  obtain ⟨dir', hdir'_z, hdir'_net⟩ := hih V E' tail' head' β' z₀ dir'₀ hV' hmeas
  let dir : E → Bool := fun e => if h : e = e₀ then b₀ else dir' ⟨e, h⟩
  refine ⟨dir, ?_, ?_⟩
  · intro e hez
    dsimp only [dir]
    by_cases h : e = e₀
    · rw [dif_pos h]; subst h; exact hb₀_z hez
    · rw [dif_neg h]; exact hdir'_z ⟨e, h⟩ hez
  · intro v
    have hsplit : netOut tail head dir v =
        netOut tail' head' dir' v +
        ((if outEnd tail head dir e₀ = v then (1 : ZMod 3) else 0) -
         (if inEnd tail head dir e₀ = v then (1 : ZMod 3) else 0)) := by
      dsimp [netOut]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀), add_comm]
      congr 1
      symm
      refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
      · intro e _; exact Finset.mem_erase.mpr ⟨e.2, Finset.mem_univ _⟩
      · intro e₁ _ e₂ _ h; exact Subtype.ext h
      · intro e he; exact ⟨⟨e, (Finset.mem_erase.mp he).1⟩, Finset.mem_univ _, rfl⟩
      · intro e _
        have hde : dir e.1 = dir' e := dif_neg e.2
        simp only [outEnd, inEnd, tail', head', hde]
    have hde0 : dir e₀ = b₀ := dif_pos rfl
    have hu' : outEnd tail head dir e₀ = u := by dsimp [u, outEnd]; simp [hde0]
    have hw' : inEnd tail head dir e₀ = w := by dsimp [w, inEnd]; simp [hde0]
    rw [hsplit, hdir'_net v]
    simp only [hu', hw', eq_comm, β']
    ring

private lemma claim_deg_z0_pos {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool)
    (hV : ValidInst V E tail head β z₀ dir₀) (hV4 : 4 ≤ Fintype.card V)
    (hih : IH (Fintype.card V) (intEdges tail head z₀) (deg tail head {z₀}))
    (hno : ¬ ∃ dir : E → Bool, Extends tail head β z₀ dir₀ dir) :
    1 ≤ deg tail head {z₀} := by
  classical
  by_contra h0
  have hdz0 : deg tail head {z₀} = 0 := by omega
  have hno_inc : ∀ e : E, tail e ≠ z₀ ∧ head e ≠ z₀ := by
    intro e
    have hmem : e ∉ cut tail head {z₀} := by
      intro hm; have := Finset.card_pos.mpr ⟨e, hm⟩; exact absurd this (by dsimp [deg] at hdz0; omega)
    constructor
    · intro ht
      exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨by simp [ht], by simp [Ne.symm (ht ▸ hV.loopless e)]⟩⟩)
    · intro hh
      exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨by simp [hh ▸ hV.loopless e], by simp [hh]⟩⟩)
  have hbz0 : β z₀ = 0 := by
    rw [← hV.root_net]
    dsimp [netOut]
    refine Finset.sum_eq_zero fun e _ => ?_
    have h1 : outEnd tail head dir₀ e ≠ z₀ := by
      dsimp [outEnd]; split_ifs
      · exact (hno_inc e).1
      · exact (hno_inc e).2
    have h2 : inEnd tail head dir₀ e ≠ z₀ := by
      dsimp [inEnd]; split_ifs
      · exact (hno_inc e).2
      · exact (hno_inc e).1
    simp [h1, h2]
  by_cases htight_ex : ∃ v : V, v ≠ z₀ ∧ deg tail head {v} = 4 + tauAbs (deg tail head {v}) (β v)
  · rcases htight_ex with ⟨v₀, hv₀z, hv₀_deg⟩
    apply hno
    let V' := {x : V // x ≠ z₀}
    let tail' : E → V' := fun e => ⟨tail e, (hno_inc e).1⟩
    let head' : E → V' := fun e => ⟨head e, (hno_inc e).2⟩
    let β' : V' → ZMod 3 := fun x => β x.1
    let z' : V' := ⟨v₀, hv₀z⟩
    let Inc : Finset E := Finset.univ.filter (fun e => tail e = v₀ ∨ head e = v₀)
    have hInc_card : 2 ≤ Inc.card := by
      have hdeg := deg_singleton_eq_inc tail head hV.loopless v₀
      dsimp only [Inc]
      rw [← hdeg, hv₀_deg]; omega
    obtain ⟨s_fin, hs_sum⟩ := orient_fin_hit_zmod3 Inc.card hInc_card (β v₀)
    let eI : Inc ≃ Fin Inc.card := (Fintype.equivFin Inc).trans (Fin.castOrderIso (Fintype.card_coe Inc)).toEquiv
    let dir'₀ : E → Bool := fun e =>
      if he : e ∈ Inc then
        if tail e = v₀ then s_fin (eI ⟨e, he⟩) else !(s_fin (eI ⟨e, he⟩))
      else true
    have hcardV' : Fintype.card V' = Fintype.card V - 1 := by
      dsimp [V']
      rw [Fintype.card_subtype]
      have hf : Finset.univ.filter (fun x : V => x ≠ z₀) = Finset.univ.erase z₀ := by
        ext x; simp
      rw [hf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hV' : ValidInst V' E tail' head' β' z' dir'₀ := by
      refine ⟨fun e h => hV.loopless e (congrArg Subtype.val h), by omega, ?_, ?_, ?_, ?_⟩
      · have h1 := Finset.add_sum_erase (Finset.univ : Finset V) β (Finset.mem_univ z₀)
        rw [hV.sum_beta, hbz0, zero_add] at h1
        rw [← h1]
        refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro x hx; exact ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      · have hd : deg tail' head' {z'} = deg tail head {v₀} := by
          dsimp [deg, cut]; congr 1; ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            tail', head', z']
          have h1 : (⟨tail e, (hno_inc e).1⟩ : V') = ⟨v₀, hv₀z⟩ ↔ tail e = v₀ :=
            ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
          have h2 : (⟨head e, (hno_inc e).2⟩ : V') = ⟨v₀, hv₀z⟩ ↔ head e = v₀ :=
            ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
          simp only [h1, h2]
        rw [hd]; exact le_of_eq hv₀_deg
      · dsimp [netOut, β', z']
        have hout : ∑ e ∈ Finset.univ \ Inc,
            ((if outEnd tail' head' dir'₀ e = ⟨v₀, hv₀z⟩ then (1 : ZMod 3) else 0) -
             (if inEnd tail' head' dir'₀ e = ⟨v₀, hv₀z⟩ then (1 : ZMod 3) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          have hnot : ¬ (tail e = v₀ ∨ head e = v₀) := by
            intro h; exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have h1 : outEnd tail' head' dir'₀ e ≠ ⟨v₀, hv₀z⟩ := by
            dsimp [outEnd, tail', head']; split_ifs <;> intro h
            · exact hnot (Or.inl (congrArg Subtype.val h))
            · exact hnot (Or.inr (congrArg Subtype.val h))
          have h2 : inEnd tail' head' dir'₀ e ≠ ⟨v₀, hv₀z⟩ := by
            dsimp [inEnd, tail', head']; split_ifs <;> intro h
            · exact hnot (Or.inr (congrArg Subtype.val h))
            · exact hnot (Or.inl (congrArg Subtype.val h))
          simp [h1, h2]
        rw [← Finset.sum_sdiff (Finset.subset_univ Inc), hout, zero_add]
        calc (∑ e ∈ Inc, ((if outEnd tail' head' dir'₀ e = ⟨v₀, hv₀z⟩ then (1 : ZMod 3) else 0) -
                (if inEnd tail' head' dir'₀ e = ⟨v₀, hv₀z⟩ then (1 : ZMod 3) else 0)))
            = ∑ e : Inc, ((if outEnd tail' head' dir'₀ e.1 = ⟨v₀, hv₀z⟩ then (1 : ZMod 3) else 0) -
                (if inEnd tail' head' dir'₀ e.1 = ⟨v₀, hv₀z⟩ then (1 : ZMod 3) else 0)) :=
              (Finset.sum_coe_sort Inc _).symm
          _ = ∑ e : Inc, (if s_fin (eI e) then (1 : ZMod 3) else -1) := by
              refine Finset.sum_congr rfl fun ⟨e, he⟩ _ => ?_
              have hor := (Finset.mem_filter.mp he).2
              by_cases ht : tail e = v₀
              · have hh : head e ≠ v₀ := fun h => hV.loopless e (ht.trans h.symm)
                have hdir : dir'₀ e = s_fin (eI ⟨e, he⟩) := by
                  dsimp only [dir'₀]; rw [dif_pos he, if_pos ht]
                unfold outEnd inEnd; rw [hdir]
                have hht : tail' e = ⟨v₀, hv₀z⟩ := Subtype.ext ht
                have hhh : head' e ≠ ⟨v₀, hv₀z⟩ := fun h => hh (congrArg Subtype.val h)
                by_cases hb : s_fin (eI ⟨e, he⟩) = true
                · simp [hb, hht, hhh]
                · have hbf : s_fin (eI ⟨e, he⟩) = false := Bool.eq_false_iff.mpr hb
                  simp [hbf, hht, hhh]
              · have hh : head e = v₀ := hor.resolve_left ht
                have hdir : dir'₀ e = !(s_fin (eI ⟨e, he⟩)) := by
                  dsimp only [dir'₀]; rw [dif_pos he, if_neg ht]
                unfold outEnd inEnd; rw [hdir]
                have hht : tail' e ≠ ⟨v₀, hv₀z⟩ := fun h => ht (congrArg Subtype.val h)
                have hhh : head' e = ⟨v₀, hv₀z⟩ := Subtype.ext hh
                by_cases hb : s_fin (eI ⟨e, he⟩) = true
                · simp [hb, hht, hhh]
                · have hbf : s_fin (eI ⟨e, he⟩) = false := Bool.eq_false_iff.mpr hb
                  simp [hbf, hht, hhh]
          _ = ∑ i : Fin Inc.card, (if s_fin i then (1 : ZMod 3) else -1) :=
              Fintype.sum_equiv eI _ _ (fun _ => rfl)
          _ = β v₀ := hs_sum
      · intro A' hA'ne hz'A' hcA'
        let A : Finset V := A'.map ⟨Subtype.val, Subtype.val_injective⟩
        have hdeg_eq : deg tail' head' A' = deg tail head A := by
          dsimp [deg, cut, A]; congr 1; ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          have h1 : (∃ a ∈ A', a.1 = tail e) ↔ tail' e ∈ A' := by
            constructor
            · rintro ⟨a, ha, h⟩; convert ha using 1; exact Subtype.ext h.symm
            · intro hm; exact ⟨tail' e, hm, rfl⟩
          have h2 : (∃ a ∈ A', a.1 = head e) ↔ head' e ∈ A' := by
            constructor
            · rintro ⟨a, ha, h⟩; convert ha using 1; exact Subtype.ext h.symm
            · intro hm; exact ⟨head' e, hm, rfl⟩
          rw [h1, h2]
        have hbsum_eq : bsum β' A' = bsum β A := by
          dsimp [bsum, A, β']; rw [Finset.sum_map]; rfl
        rw [hdeg_eq, hbsum_eq]
        refine hV.cut_cond A ?_ ?_ ?_
        · rcases hA'ne with ⟨x, hx⟩; exact ⟨x.1, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
        · intro hz; rcases Finset.mem_map.mp hz with ⟨x, _, hx⟩; exact x.2 hx
        · have hcardA : A.card = A'.card := Finset.card_map _
          have hle1 : A.card ≤ Fintype.card V := Finset.card_le_univ A
          have hle2 : A'.card ≤ Fintype.card V' := Finset.card_le_univ A'
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ A'), Finset.card_univ] at hcA'
          omega
    obtain ⟨dir, _, hdir_net⟩ := hih V' E tail' head' β' z' dir'₀ hV' (Or.inl (by omega))
    refine ⟨dir, ?_, ?_⟩
    · intro e hez
      rcases hez with h | h
      · exact absurd h (hno_inc e).1
      · exact absurd h (hno_inc e).2
    · intro v
      by_cases hv : v = z₀
      · rw [hv, hbz0]
        dsimp [netOut]
        refine Finset.sum_eq_zero fun e _ => ?_
        have h1 : outEnd tail head dir e ≠ z₀ := by
          dsimp [outEnd]; split_ifs
          · exact (hno_inc e).1
          · exact (hno_inc e).2
        have h2 : inEnd tail head dir e ≠ z₀ := by
          dsimp [inEnd]; split_ifs
          · exact (hno_inc e).2
          · exact (hno_inc e).1
        simp [h1, h2]
      · have h := hdir_net ⟨v, hv⟩
        dsimp [netOut, β'] at h ⊢
        rw [← h]
        refine Finset.sum_congr rfl fun e _ => ?_
        have h1 : (outEnd tail head dir e = v) ↔ (outEnd tail' head' dir e = ⟨v, hv⟩) := by
          dsimp [outEnd, tail', head']; split_ifs <;>
            exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
        have h2 : (inEnd tail head dir e = v) ↔ (inEnd tail' head' dir e = ⟨v, hv⟩) := by
          dsimp [inEnd, tail', head']; split_ifs <;>
            exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
        congr 1
        · exact if_congr h1 rfl rfl
        · exact if_congr h2 rfl rfl
  · -- Every v ≠ z₀ is non-tight, so pick ANY edge e₀ and delete it!
    push_neg at htight_ex
    have hall_big : ∀ v : V, v ≠ z₀ → 6 + tauAbs (deg tail head {v}) (β v) ≤ deg tail head {v} := by
      intro v hv
      have hge := hV.cut_cond {v} (Finset.singleton_nonempty v) (by simp [hv.symm])
        (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; simp; omega)
      simp only [bsum, Finset.sum_singleton] at hge
      exact ge_six_of_gt_four _ _ hge (htight_ex v hv)
    have hv_ex : ∃ v : V, v ≠ z₀ := by
      have hc : 1 ≤ (Finset.univ.erase z₀).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hc
      exact ⟨v, (Finset.mem_erase.mp hv).1⟩
    rcases hv_ex with ⟨v₁, hv₁z⟩
    have hdv₁ : 1 ≤ deg tail head {v₁} := by have := hall_big v₁ hv₁z; omega
    obtain ⟨e₀, _⟩ := Finset.card_pos.mp hdv₁
    apply hno
    refine delete_one_edge_lift tail head β z₀ dir₀ hV e₀ true (fun h => by
      rcases h with h | h
      · exact absurd h (hno_inc e₀).1
      · exact absurd h (hno_inc e₀).2) hih (Or.inl (hno_inc e₀)) ?_
    intro A hAne hzA hcA
    dsimp only
    have hbigA : 6 + tauAbs (deg tail head A) (bsum β A) ≤ deg tail head A := by
      by_cases hA1 : A.card = 1
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hA1
        have hvz : v ≠ z₀ := fun h => hzA (by simp [h])
        simpa [bsum] using hall_big v hvz
      · have hA2 : 2 ≤ A.card := by have := Finset.card_pos.mpr hAne; omega
        exact claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno A hA2 hzA hcA
    by_cases hm : e₀ ∈ cut tail head A
    · rw [if_pos hm]
      have hpos : 1 ≤ deg tail head A := Finset.card_pos.mpr ⟨e₀, hm⟩
      rcases (Finset.mem_filter.mp hm).2 with ⟨htA, hhA⟩ | ⟨htA, hhA⟩
      · simp only [outEnd, inEnd, ↓reduceIte, htA, hhA, not_false_eq_true, and_self, and_false,
          not_true_eq_false, add_zero]
        have hst := (tauAbs_step_sub_one (deg tail head A) (bsum β A) hpos).2
        omega
      · simp only [outEnd, inEnd, ↓reduceIte, htA, hhA, not_false_eq_true, and_self, and_false,
          not_true_eq_false, sub_zero]
        have hst := (tauAbs_step_add_one (deg tail head A) (bsum β A) hpos).2
        omega
    · rw [if_neg hm, Nat.sub_zero]
      have hsame : ¬ (tail e₀ ∈ A ∧ head e₀ ∉ A) ∧ ¬ (head e₀ ∈ A ∧ tail e₀ ∉ A) := by
        constructor
        · intro h; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
        · rintro ⟨hh, ht⟩; exact hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨ht, hh⟩⟩)
      simp only [outEnd, inEnd, ↓reduceIte, hsame.1, hsame.2, sub_zero, add_zero]
      omega

/- Claims 2, 3, 4, and 5: tightness, no tau = 0, uniform sign, and all edges out of z₀ -/

private lemma card_filter_sum {α β : Type} [Fintype α] [Fintype β]
    (p : α ⊕ β → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter (fun a => p (Sum.inl a))).card +
      (Finset.univ.filter (fun b => p (Sum.inr b))).card := by
  classical
  simp only [Finset.card_filter, Fintype.sum_sum_type]

private def otherEnd {V E : Type} [DecidableEq V] (tail head : E → V) (v : V) (e : E) : V :=
  if tail e = v then head e else tail e

private lemma otherEnd_spec {V E : Type} [DecidableEq V] (tail head : E → V)
    (hloop : ∀ e, tail e ≠ head e) {v : V} {e : E} (hinc : tail e = v ∨ head e = v) :
    otherEnd tail head v e ≠ v ∧
    ((tail e = v ∧ head e = otherEnd tail head v e) ∨
     (head e = v ∧ tail e = otherEnd tail head v e)) := by
  dsimp [otherEnd]
  by_cases ht : tail e = v
  · rw [if_pos ht]
    exact ⟨fun h => hloop e (ht.trans h.symm), Or.inl ⟨ht, rfl⟩⟩
  · rw [if_neg ht]
    have hh : head e = v := hinc.resolve_left ht
    exact ⟨ht, Or.inr ⟨hh, rfl⟩⟩

private lemma lift_pair_at_v {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool)
    (hV : ValidInst V E tail head β z₀ dir₀)
    (hih : IH (Fintype.card V) (intEdges tail head z₀) (deg tail head {z₀}))
    {v : V} (hvz : v ≠ z₀) {e₁ e₂ : E} (he12 : e₁ ≠ e₂)
    (hinc₁ : tail e₁ = v ∨ head e₁ = v) (hinc₂ : tail e₂ = v ∨ head e₂ = v)
    (hnotz₂ : otherEnd tail head v e₂ ≠ z₀)
    (hcut_ok : ∀ A : Finset V, A.Nonempty → z₀ ∉ A → 2 ≤ (Finset.univ \ A).card →
      let x₁ := otherEnd tail head v e₁
      let x₂ := otherEnd tail head v e₂
      let d' := deg tail head A -
        if (v ∈ A ∧ x₁ ∉ A ∧ x₂ ∉ A) ∨ (v ∉ A ∧ x₁ ∈ A ∧ x₂ ∈ A) then 2 else 0
      4 + tauAbs d' (bsum β A) ≤ d') :
    ∃ dir : E → Bool, Extends tail head β z₀ dir₀ dir := by
  classical
  let x₁ : V := otherEnd tail head v e₁
  let x₂ : V := otherEnd tail head v e₂
  have hx₁ := otherEnd_spec tail head hV.loopless hinc₁
  have hx₂ := otherEnd_spec tail head hV.loopless hinc₂
  have h1_cut : ∀ A : Finset V, e₁ ∈ cut tail head A ↔ (v ∈ A ∧ x₁ ∉ A) ∨ (v ∉ A ∧ x₁ ∈ A) := by
    intro A
    simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx₁.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> rw [ht, hh] <;> tauto
  have h2_cut : ∀ A : Finset V, e₂ ∈ cut tail head A ↔ (v ∈ A ∧ x₂ ∉ A) ∨ (v ∉ A ∧ x₂ ∈ A) := by
    intro A
    simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx₂.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> rw [ht, hh] <;> tauto
  let E' := {e : E // e ≠ e₁ ∧ e ≠ e₂} ⊕ {u : Unit // x₁ ≠ x₂}
  let tail' : E' → V := fun e => match e with | Sum.inl e => tail e.1 | Sum.inr _ => x₁
  let head' : E' → V := fun e => match e with | Sum.inl e => head e.1 | Sum.inr _ => x₂
  let bstar : Bool := decide (outEnd tail head dir₀ e₁ = z₀)
  let dir'₀ : E' → Bool := fun e => match e with | Sum.inl e => dir₀ e.1 | Sum.inr _ => bstar
  have hdeg' : ∀ A : Finset V, deg tail' head' A = deg tail head A -
      if (v ∈ A ∧ x₁ ∉ A ∧ x₂ ∉ A) ∨ (v ∉ A ∧ x₁ ∈ A ∧ x₂ ∈ A) then 2 else 0 := by
    intro A
    have hsplit_old : deg tail head A =
        (Finset.univ.filter (fun e : {e : E // e ≠ e₁ ∧ e ≠ e₂} => e.1 ∈ cut tail head A)).card +
        (if e₁ ∈ cut tail head A then 1 else 0) + (if e₂ ∈ cut tail head A then 1 else 0) := by
      have hcard_rest : (Finset.univ.filter (fun e : {e : E // e ≠ e₁ ∧ e ≠ e₂} => e.1 ∈ cut tail head A)).card =
          (((cut tail head A).erase e₁).erase e₂).card := by
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he
          exact Finset.mem_erase.mpr ⟨e.2.2, Finset.mem_erase.mpr ⟨e.2.1, (Finset.mem_filter.mp he).2⟩⟩
        · intro e₁' _ e₂' _ h; exact Subtype.ext h
        · intro e he
          rcases Finset.mem_erase.mp he with ⟨h2, he'⟩
          rcases Finset.mem_erase.mp he' with ⟨h1, hc⟩
          exact ⟨⟨e, h1, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩
      rw [hcard_rest]
      dsimp [deg]
      by_cases hc1 : e₁ ∈ cut tail head A <;> by_cases hc2 : e₂ ∈ cut tail head A
      · have h2' : e₂ ∈ (cut tail head A).erase e₁ := Finset.mem_erase.mpr ⟨he12.symm, hc2⟩
        have hle2 : 2 ≤ (cut tail head A).card := by
          have hsub : ({e₁, e₂} : Finset E) ⊆ cut tail head A := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl <;> assumption
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair he12] at hc; exact hc
        rw [Finset.card_erase_of_mem h2', Finset.card_erase_of_mem hc1, if_pos hc1, if_pos hc2]
        omega
      · have h2' : e₂ ∉ (cut tail head A).erase e₁ := fun h => hc2 (Finset.mem_of_mem_erase h)
        have hc1_pos : 1 ≤ (cut tail head A).card := Finset.card_pos.mpr ⟨e₁, hc1⟩
        rw [Finset.erase_eq_of_notMem h2', Finset.card_erase_of_mem hc1, if_pos hc1, if_neg hc2]
        omega
      · have hc2_pos : 1 ≤ (cut tail head A).card := Finset.card_pos.mpr ⟨e₂, hc2⟩
        rw [Finset.erase_eq_of_notMem hc1, Finset.card_erase_of_mem hc2, if_neg hc1, if_pos hc2]
        omega
      · have h2' : e₂ ∉ (cut tail head A).erase e₁ := fun h => hc2 (Finset.mem_of_mem_erase h)
        rw [Finset.erase_eq_of_notMem h2', Finset.erase_eq_of_notMem hc1, if_neg hc1, if_neg hc2]
        omega
    have hsplit_new : deg tail' head' A =
        (Finset.univ.filter (fun e : {e : E // e ≠ e₁ ∧ e ≠ e₂} => e.1 ∈ cut tail head A)).card +
        (if (x₁ ∈ A ∧ x₂ ∉ A) ∨ (x₁ ∉ A ∧ x₂ ∈ A) then 1 else 0) := by
      dsimp only [deg, cut]
      rw [card_filter_sum]
      congr 1
      · congr 1; ext e; simp [tail', head']
      · by_cases h12 : (x₁ ∈ A ∧ x₂ ∉ A) ∨ (x₁ ∉ A ∧ x₂ ∈ A)
        · have hne : x₁ ≠ x₂ := fun h => by rw [h] at h12; tauto
          rw [if_pos h12]
          have heq : Finset.univ.filter (fun b : {u : Unit // x₁ ≠ x₂} =>
              (tail' (Sum.inr b) ∈ A ∧ head' (Sum.inr b) ∉ A) ∨
              (tail' (Sum.inr b) ∉ A ∧ head' (Sum.inr b) ∈ A)) = {⟨(), hne⟩} := by
            ext ⟨⟨⟩, _⟩; simp [tail', head', h12]
          rw [heq, Finset.card_singleton]
        · rw [if_neg h12]
          have heq : Finset.univ.filter (fun b : {u : Unit // x₁ ≠ x₂} =>
              (tail' (Sum.inr b) ∈ A ∧ head' (Sum.inr b) ∉ A) ∨
              (tail' (Sum.inr b) ∉ A ∧ head' (Sum.inr b) ∈ A)) = ∅ := by
            ext ⟨⟨⟩, _⟩; simp [tail', head', h12]
          rw [heq, Finset.card_empty]
    rw [hsplit_new, hsplit_old]
    simp only [h1_cut A, h2_cut A]
    by_cases hvA : v ∈ A <;> by_cases hx1A : x₁ ∈ A <;> by_cases hx2A : x₂ ∈ A <;>
      simp [hvA, hx1A, hx2A] <;> omega
  have hroot_deg' : deg tail' head' {z₀} = deg tail head {z₀} := by
    rw [hdeg' {z₀}]
    have : ¬ ((v ∈ ({z₀} : Finset V) ∧ x₁ ∉ ({z₀} : Finset V) ∧ x₂ ∉ ({z₀} : Finset V)) ∨
        (v ∉ ({z₀} : Finset V) ∧ x₁ ∈ ({z₀} : Finset V) ∧ x₂ ∈ ({z₀} : Finset V))) := by
      simp [hvz, x₂, hnotz₂]
    rw [if_neg this, Nat.sub_zero]
  have hroot_net' : netOut tail' head' dir'₀ z₀ = β z₀ := by
    rw [← hV.root_net]
    have hsplit_old : netOut tail head dir₀ z₀ =
        (∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂},
          ((if outEnd tail head dir₀ e.1 = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ e.1 = z₀ then (1 : ZMod 3) else 0))) +
        ((if outEnd tail head dir₀ e₁ = z₀ then (1 : ZMod 3) else 0) -
         (if inEnd tail head dir₀ e₁ = z₀ then (1 : ZMod 3) else 0)) +
        ((if outEnd tail head dir₀ e₂ = z₀ then (1 : ZMod 3) else 0) -
         (if inEnd tail head dir₀ e₂ = z₀ then (1 : ZMod 3) else 0)) := by
      dsimp [netOut]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₁)]
      rw [← Finset.add_sum_erase (Finset.univ.erase e₁) _ (Finset.mem_erase.mpr ⟨he12.symm, Finset.mem_univ e₂⟩)]
      have hrest : (∑ e ∈ (Finset.univ.erase e₁).erase e₂,
          ((if outEnd tail head dir₀ e = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ e = z₀ then (1 : ZMod 3) else 0))) =
          ∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂},
          ((if outEnd tail head dir₀ e.1 = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ e.1 = z₀ then (1 : ZMod 3) else 0)) := by
        symm
        refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
        · intro e _; exact Finset.mem_erase.mpr ⟨e.2.2, Finset.mem_erase.mpr ⟨e.2.1, Finset.mem_univ _⟩⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro e he
          rcases Finset.mem_erase.mp he with ⟨h2, he'⟩
          rcases Finset.mem_erase.mp he' with ⟨h1, _⟩
          exact ⟨⟨e, h1, h2⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hrest]; ring
    have hsplit_new : netOut tail' head' dir'₀ z₀ =
        (∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂},
          ((if outEnd tail head dir₀ e.1 = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ e.1 = z₀ then (1 : ZMod 3) else 0))) +
        ∑ u : {u : Unit // x₁ ≠ x₂},
          ((if outEnd tail' head' dir'₀ (Sum.inr u) = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail' head' dir'₀ (Sum.inr u) = z₀ then (1 : ZMod 3) else 0)) := by
      dsimp [netOut]; rw [Fintype.sum_sum_type]; rfl
    have he2_0 : ((if outEnd tail head dir₀ e₂ = z₀ then (1 : ZMod 3) else 0) -
        (if inEnd tail head dir₀ e₂ = z₀ then (1 : ZMod 3) else 0)) = 0 := by
      have h1 : outEnd tail head dir₀ e₂ ≠ z₀ := by
        dsimp [outEnd]; rcases hx₂.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> split_ifs <;>
          simp [ht, hh, hvz, hnotz₂]
      have h2 : inEnd tail head dir₀ e₂ ≠ z₀ := by
        dsimp [inEnd]; rcases hx₂.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> split_ifs <;>
          simp [ht, hh, hvz, hnotz₂]
      simp [h1, h2]
    rw [hsplit_new, hsplit_old, he2_0, add_zero]
    congr 1
    by_cases hx1z : x₁ = z₀
    · have hne : x₁ ≠ x₂ := fun h => hnotz₂ (h.symm.trans hx1z)
      have huniv : (Finset.univ : Finset {u : Unit // x₁ ≠ x₂}) = {⟨(), hne⟩} := by
        ext ⟨⟨⟩, _⟩; simp
      rw [huniv, Finset.sum_singleton]
      have he1_ends : (outEnd tail head dir₀ e₁ = z₀ ∧ inEnd tail head dir₀ e₁ = v) ∨
          (outEnd tail head dir₀ e₁ = v ∧ inEnd tail head dir₀ e₁ = z₀) := by
        dsimp [outEnd, inEnd]
        rcases hx₁.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> split_ifs <;> simp [ht, hh, x₁, hx1z]
      rcases he1_ends with ⟨ho, hi⟩ | ⟨ho, hi⟩
      · have hbs : bstar = true := by dsimp [bstar]; simp [ho]
        have ho' : outEnd tail' head' dir'₀ (Sum.inr ⟨(), hne⟩) = z₀ := by
          dsimp [outEnd, tail', head', dir'₀]; rw [hbs]; simp [hx1z]
        have hi' : inEnd tail' head' dir'₀ (Sum.inr ⟨(), hne⟩) ≠ z₀ := by
          dsimp [inEnd, tail', head', dir'₀]; rw [hbs]; simp [x₂, hnotz₂]
        simp [ho, hi, hvz, ho', hi']
      · have hbs : bstar = false := by dsimp [bstar]; simp [ho, hvz]
        have ho' : outEnd tail' head' dir'₀ (Sum.inr ⟨(), hne⟩) ≠ z₀ := by
          dsimp [outEnd, tail', head', dir'₀]; rw [hbs]; simp [x₂, hnotz₂]
        have hi' : inEnd tail' head' dir'₀ (Sum.inr ⟨(), hne⟩) = z₀ := by
          dsimp [inEnd, tail', head', dir'₀]; rw [hbs]; simp [hx1z]
        simp [ho, hi, hvz, ho', hi']
    · have he1_0 : ((if outEnd tail head dir₀ e₁ = z₀ then (1 : ZMod 3) else 0) -
          (if inEnd tail head dir₀ e₁ = z₀ then (1 : ZMod 3) else 0)) = 0 := by
        have h1 : outEnd tail head dir₀ e₁ ≠ z₀ := by
          dsimp [outEnd]; rcases hx₁.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> split_ifs <;>
            simp [ht, hh, x₁, hvz, hx1z]
        have h2 : inEnd tail head dir₀ e₁ ≠ z₀ := by
          dsimp [inEnd]; rcases hx₁.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> split_ifs <;>
            simp [ht, hh, x₁, hvz, hx1z]
        simp [h1, h2]
      rw [he1_0]
      refine Finset.sum_eq_zero fun u _ => ?_
      have h1 : outEnd tail' head' dir'₀ (Sum.inr u) ≠ z₀ := by
        dsimp [outEnd, tail', head']; split_ifs
        · exact hx1z
        · exact hnotz₂
      have h2 : inEnd tail' head' dir'₀ (Sum.inr u) ≠ z₀ := by
        dsimp [inEnd, tail', head']; split_ifs
        · exact hnotz₂
        · exact hx1z
      simp [h1, h2]
  have hV' : ValidInst V E' tail' head' β z₀ dir'₀ := by
    refine ⟨?_, hV.card_ge3, hV.sum_beta, ?_, hroot_net', ?_⟩
    · intro e; cases e with
      | inl a => exact hV.loopless a.1
      | inr b => exact b.2
    · rw [hroot_deg']; exact hV.root_deg
    · intro A hAne hzA hcA
      rw [hdeg' A]
      exact hcut_ok A hAne hzA hcA
  have hint_lt : intEdges tail' head' z₀ < intEdges tail head z₀ := by
    have he2_int : tail e₂ ≠ z₀ ∧ head e₂ ≠ z₀ := by
      rcases hx₂.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> exact ⟨by simp [ht, hh, hvz, hnotz₂], by simp [ht, hh, hvz, hnotz₂]⟩
    have hsplit_old : intEdges tail head z₀ =
        (Finset.univ.filter (fun e : {e : E // e ≠ e₁ ∧ e ≠ e₂} => tail e.1 ≠ z₀ ∧ head e.1 ≠ z₀)).card +
        (if tail e₁ ≠ z₀ ∧ head e₁ ≠ z₀ then 1 else 0) + 1 := by
      let I : Finset E := Finset.univ.filter (fun e : E => tail e ≠ z₀ ∧ head e ≠ z₀)
      have hcard_rest : (Finset.univ.filter (fun e : {e : E // e ≠ e₁ ∧ e ≠ e₂} => tail e.1 ≠ z₀ ∧ head e.1 ≠ z₀)).card =
          ((I.erase e₁).erase e₂).card := by
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he
          exact Finset.mem_erase.mpr ⟨e.2.2, Finset.mem_erase.mpr ⟨e.2.1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩⟩⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro e he
          rcases Finset.mem_erase.mp he with ⟨h2, he'⟩
          rcases Finset.mem_erase.mp he' with ⟨h1, hf⟩
          exact ⟨⟨e, h1, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩, rfl⟩
      rw [hcard_rest]
      change I.card = ((I.erase e₁).erase e₂).card + (if tail e₁ ≠ z₀ ∧ head e₁ ≠ z₀ then 1 else 0) + 1
      have hm2 : e₂ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2_int⟩
      have hm2' : e₂ ∈ I.erase e₁ := Finset.mem_erase.mpr ⟨he12.symm, hm2⟩
      by_cases hi1 : tail e₁ ≠ z₀ ∧ head e₁ ≠ z₀
      · have hm1 : e₁ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩
        have hle : 2 ≤ I.card := by
          have hsub : ({e₁, e₂} : Finset E) ⊆ I := by
            intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl <;> assumption
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair he12] at hc; exact hc
        rw [Finset.card_erase_of_mem hm2', Finset.card_erase_of_mem hm1, if_pos hi1]
        omega
      · have hnot1 : e₁ ∉ I := by simp [I, hi1]
        have hpos2 : 1 ≤ I.card := Finset.card_pos.mpr ⟨e₂, hm2⟩
        rw [Finset.erase_eq_of_notMem hnot1, Finset.card_erase_of_mem hm2, if_neg hi1]
        omega
    have hsplit_new : intEdges tail' head' z₀ =
        (Finset.univ.filter (fun e : {e : E // e ≠ e₁ ∧ e ≠ e₂} => tail e.1 ≠ z₀ ∧ head e.1 ≠ z₀)).card +
        (Finset.univ.filter (fun _ : {u : Unit // x₁ ≠ x₂} => x₁ ≠ z₀ ∧ x₂ ≠ z₀)).card := by
      dsimp [intEdges]
      rw [card_filter_sum]
    rw [hsplit_new, hsplit_old]
    by_cases hx1z : x₁ = z₀
    · have h0 : (Finset.univ.filter (fun _ : {u : Unit // x₁ ≠ x₂} => x₁ ≠ z₀ ∧ x₂ ≠ z₀)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro _ _; simp [hx1z]
      omega
    · have hi1 : tail e₁ ≠ z₀ ∧ head e₁ ≠ z₀ := by
        rcases hx₁.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
        · exact ⟨ht.symm ▸ hvz, hh.symm ▸ hx1z⟩
        · exact ⟨ht.symm ▸ hx1z, hh.symm ▸ hvz⟩
      have hle : (Finset.univ.filter (fun _ : {u : Unit // x₁ ≠ x₂} => x₁ ≠ z₀ ∧ x₂ ≠ z₀)).card ≤ 1 := by
        calc _ ≤ Fintype.card {u : Unit // x₁ ≠ x₂} := Finset.card_le_univ _
          _ ≤ Fintype.card Unit := Fintype.card_subtype_le _
          _ = 1 := Fintype.card_unit
      rw [if_pos hi1]; omega
  obtain ⟨dir', hdir'_z, hdir'_net⟩ := hih V E' tail' head' β z₀ dir'₀ hV' (Or.inr (Or.inl ⟨rfl, hint_lt⟩))
  let b12 : Bool := if h : x₁ ≠ x₂ then dir' (Sum.inr ⟨(), h⟩) else true
  let d1 : Bool := if tail e₁ = x₁ then b12 else !b12
  let d2 : Bool := if tail e₂ = v then b12 else !b12
  let dir : E → Bool := fun e =>
    if h1 : e = e₁ then d1 else if h2 : e = e₂ then d2 else dir' (Sum.inl ⟨e, h1, h2⟩)
  have hout1 : outEnd tail head dir e₁ = if b12 then x₁ else v := by
    have hd : dir e₁ = d1 := dif_pos rfl
    unfold outEnd; rw [hd]
    rcases hx₁.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · have hne : tail e₁ ≠ x₁ := by rw [ht]; exact hx₁.1.symm
      have hd1 : d1 = !b12 := if_neg hne
      rw [hd1, ht, hh]
      cases b12 <;> rfl
    · have hd1 : d1 = b12 := if_pos ht
      rw [hd1, ht, hh]
  have hin1 : inEnd tail head dir e₁ = if b12 then v else x₁ := by
    have hd : dir e₁ = d1 := dif_pos rfl
    unfold inEnd; rw [hd]
    rcases hx₁.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · have hne : tail e₁ ≠ x₁ := by rw [ht]; exact hx₁.1.symm
      have hd1 : d1 = !b12 := if_neg hne
      rw [hd1, ht, hh]
      cases b12 <;> rfl
    · have hd1 : d1 = b12 := if_pos ht
      rw [hd1, ht, hh]
  have hout2 : outEnd tail head dir e₂ = if b12 then v else x₂ := by
    have hd : dir e₂ = d2 := by dsimp only [dir]; rw [dif_neg he12.symm, dif_pos rfl]
    unfold outEnd; rw [hd]
    rcases hx₂.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · have hd2 : d2 = b12 := if_pos ht
      rw [hd2, ht, hh]
    · have hne : tail e₂ ≠ v := by rw [ht]; exact hx₂.1
      have hd2 : d2 = !b12 := if_neg hne
      rw [hd2, ht, hh]
      cases b12 <;> rfl
  have hin2 : inEnd tail head dir e₂ = if b12 then x₂ else v := by
    have hd : dir e₂ = d2 := by dsimp only [dir]; rw [dif_neg he12.symm, dif_pos rfl]
    unfold inEnd; rw [hd]
    rcases hx₂.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · have hd2 : d2 = b12 := if_pos ht
      rw [hd2, ht, hh]
    · have hne : tail e₂ ≠ v := by rw [ht]; exact hx₂.1
      have hd2 : d2 = !b12 := if_neg hne
      rw [hd2, ht, hh]
      cases b12 <;> rfl
  refine ⟨dir, ?_, ?_⟩
  · intro e hez
    by_cases h1 : e = e₁
    · rw [h1] at hez ⊢
      have hx1z : x₁ = z₀ := by
        rcases hx₁.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> rcases hez with h | h
        · exact absurd (ht.symm.trans h) hvz
        · exact hh.symm.trans h
        · exact ht.symm.trans h
        · exact absurd (hh.symm.trans h) hvz
      have hne : x₁ ≠ x₂ := fun h => hnotz₂ (h.symm.trans hx1z)
      have hb12_eq : b12 = bstar := by
        dsimp only [b12]; rw [dif_pos hne]
        exact hdir'_z (Sum.inr ⟨(), hne⟩) (Or.inl hx1z)
      have hdir_e1 : dir e₁ = d1 := dif_pos rfl
      rw [hdir_e1]; dsimp [d1]; rw [hb12_eq]
      rcases hx₁.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
      · rw [if_neg (by rw [ht]; exact hx₁.1.symm)]
        by_cases h : dir₀ e₁ = true
        · have ho : outEnd tail head dir₀ e₁ = v := by dsimp [outEnd]; rw [if_pos h, ht]
          have hbs : bstar = false := by dsimp [bstar]; rw [ho]; exact decide_eq_false hvz
          rw [hbs, h]; rfl
        · have hf : dir₀ e₁ = false := Bool.eq_false_iff.mpr h
          have ho : outEnd tail head dir₀ e₁ = z₀ := by dsimp [outEnd]; rw [if_neg h, hh]; exact hx1z
          have hbs : bstar = true := by dsimp [bstar]; rw [ho]; exact decide_eq_true rfl
          rw [hbs, hf]; rfl
      · rw [if_pos ht]
        by_cases h : dir₀ e₁ = true
        · have ho : outEnd tail head dir₀ e₁ = z₀ := by dsimp [outEnd]; rw [if_pos h, ht]; exact hx1z
          have hbs : bstar = true := by dsimp [bstar]; rw [ho]; exact decide_eq_true rfl
          rw [hbs, h]
        · have hf : dir₀ e₁ = false := Bool.eq_false_iff.mpr h
          have ho : outEnd tail head dir₀ e₁ = v := by dsimp [outEnd]; rw [if_neg h, hh]
          have hbs : bstar = false := by dsimp [bstar]; rw [ho]; exact decide_eq_false hvz
          rw [hbs, hf]
    · by_cases h2 : e = e₂
      · subst h2
        exfalso
        rcases hx₂.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> rcases hez with h | h
        · exact hvz (ht.symm.trans h)
        · exact hnotz₂ (hh.symm.trans h)
        · exact hnotz₂ (ht.symm.trans h)
        · exact hvz (hh.symm.trans h)
      · dsimp [dir]; rw [dif_neg h1, dif_neg h2]
        exact hdir'_z (Sum.inl ⟨e, h1, h2⟩) hez
  · intro w
    rw [← hdir'_net w]
    have hLHS : netOut tail head dir w =
        (∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂},
          ((if outEnd tail head dir e.1 = w then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir e.1 = w then (1 : ZMod 3) else 0))) +
        ((if outEnd tail head dir e₁ = w then (1 : ZMod 3) else 0) -
         (if inEnd tail head dir e₁ = w then (1 : ZMod 3) else 0)) +
        ((if outEnd tail head dir e₂ = w then (1 : ZMod 3) else 0) -
         (if inEnd tail head dir e₂ = w then (1 : ZMod 3) else 0)) := by
      dsimp [netOut]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₁)]
      rw [← Finset.add_sum_erase (Finset.univ.erase e₁) _ (Finset.mem_erase.mpr ⟨he12.symm, Finset.mem_univ e₂⟩)]
      have hrest : (∑ e ∈ (Finset.univ.erase e₁).erase e₂,
          ((if outEnd tail head dir e = w then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir e = w then (1 : ZMod 3) else 0))) =
          ∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂},
          ((if outEnd tail head dir e.1 = w then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir e.1 = w then (1 : ZMod 3) else 0)) := by
        symm
        refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
        · intro e _; exact Finset.mem_erase.mpr ⟨e.2.2, Finset.mem_erase.mpr ⟨e.2.1, Finset.mem_univ _⟩⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro e he
          rcases Finset.mem_erase.mp he with ⟨h2, he'⟩
          rcases Finset.mem_erase.mp he' with ⟨h1, _⟩
          exact ⟨⟨e, h1, h2⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [hrest]; ring
    have hRHS : netOut tail' head' dir' w =
        (∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂},
          ((if outEnd tail head dir e.1 = w then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir e.1 = w then (1 : ZMod 3) else 0))) +
        ∑ u : {u : Unit // x₁ ≠ x₂},
          ((if outEnd tail' head' dir' (Sum.inr u) = w then (1 : ZMod 3) else 0) -
           (if inEnd tail' head' dir' (Sum.inr u) = w then (1 : ZMod 3) else 0)) := by
      dsimp [netOut]; rw [Fintype.sum_sum_type]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      have hd : dir e.1 = dir' (Sum.inl e) := by dsimp [dir]; rw [dif_neg e.2.1, dif_neg e.2.2]
      simp only [outEnd, inEnd, tail', head', hd]
    rw [hLHS, hRHS, add_assoc]
    congr 1
    rw [hout1, hin1, hout2, hin2]
    by_cases hne : x₁ ≠ x₂
    · have huniv : (Finset.univ : Finset {u : Unit // x₁ ≠ x₂}) = {⟨(), hne⟩} := by
        ext ⟨⟨⟩, _⟩; simp
      rw [huniv, Finset.sum_singleton]
      have hb : dir' (Sum.inr ⟨(), hne⟩) = b12 := by dsimp [b12]; rw [dif_pos hne]
      simp only [outEnd, inEnd, tail', head', hb]
      by_cases hbt : b12 = true
      · simp only [hbt, ↓reduceIte]; ring
      · have hbf : b12 = false := Bool.eq_false_iff.mpr hbt
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]; ring
    · push_neg at hne
      have hempty : (Finset.univ : Finset {u : Unit // x₁ ≠ x₂}) = ∅ := by
        ext ⟨⟨⟩, h⟩; exact absurd hne h
      rw [hempty, Finset.sum_empty, hne]
      by_cases hbt : b12 = true
      · simp only [hbt, ↓reduceIte]; ring
      · have hbf : b12 = false := Bool.eq_false_iff.mpr hbt
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]; ring

private lemma claim2_all_tight {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool)
    (hV : ValidInst V E tail head β z₀ dir₀) (hV4 : 4 ≤ Fintype.card V)
    (hih : IH (Fintype.card V) (intEdges tail head z₀) (deg tail head {z₀}))
    (hno : ¬ ∃ dir : E → Bool, Extends tail head β z₀ dir₀ dir)
    (v : V) (hvz : v ≠ z₀) :
    deg tail head {v} = 4 + tauAbs (deg tail head {v}) (β v) := by
  classical
  have hge := hV.cut_cond {v} (Finset.singleton_nonempty v) (by simp [hvz.symm])
    (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; simp; omega)
  simp only [bsum, Finset.sum_singleton] at hge
  by_contra hne
  have hbig : 6 + tauAbs (deg tail head {v}) (β v) ≤ deg tail head {v} :=
    ge_six_of_gt_four _ _ hge hne
  -- Show v has an edge e₂ with otherEnd v e₂ ≠ z₀
  have he2_ex : ∃ e₂ : E, (tail e₂ = v ∨ head e₂ = v) ∧ otherEnd tail head v e₂ ≠ z₀ := by
    by_contra hallz
    push_neg at hallz
    have heqv : ebtw tail head {z₀} {v} = deg tail head {v} := by
      rw [ebtw_singletons, deg_singleton_eq_inc tail head hV.loopless v]
      congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, hh⟩ | ⟨ht, _⟩)
        · exact Or.inr hh
        · exact Or.inl ht
      · intro hinc
        have hz := hallz e hinc
        rcases (otherEnd_spec tail head hV.loopless hinc).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
        · exact Or.inr ⟨ht, hh.trans hz⟩
        · exact Or.inl ⟨ht.trans hz, hh⟩
    let B : Finset V := Finset.univ \ ({z₀} ∪ {v})
    have hdisj : Disjoint ({z₀} : Finset V) {v} := Finset.disjoint_singleton.mpr hvz.symm
    have hB_card : 2 ≤ B.card := by
      dsimp only [B]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_union_of_disjoint hdisj]
      simp; omega
    have hBc_card : 2 ≤ (Finset.univ \ B).card := by
      have : Finset.univ \ B = {z₀} ∪ {v} := by ext x; simp [B]
      rw [this, Finset.card_union_of_disjoint hdisj]; simp
    have hB_big := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno B hB_card (by simp [B]) hBc_card
    have hdB : deg tail head B + 2 * ebtw tail head {z₀} {v} =
        deg tail head {z₀} + deg tail head {v} := by
      dsimp [B]; rw [deg_compl]; exact deg_disjoint_union tail head hdisj
    have hdz := hV.root_deg
    have htle := tauAbs_le_three (deg tail head {z₀}) (β z₀)
    omega
  rcases he2_ex with ⟨e₂, hinc₂, hx2z⟩
  let x₂ : V := otherEnd tail head v e₂
  have hx2v : x₂ ≠ v := (otherEnd_spec tail head hV.loopless hinc₂).1
  by_cases hdiff : ∃ e₁ : E, (tail e₁ = v ∨ head e₁ = v) ∧ otherEnd tail head v e₁ ≠ x₂
  · rcases hdiff with ⟨e₁, hinc₁, hx12⟩
    have he12 : e₁ ≠ e₂ := fun h => hx12 (by subst h; rfl)
    apply hno
    refine lift_pair_at_v tail head β z₀ dir₀ hV hih hvz he12 hinc₁ hinc₂ hx2z ?_
    intro A hAne hzA hcA
    dsimp only
    by_cases hdrop : (v ∈ A ∧ otherEnd tail head v e₁ ∉ A ∧ x₂ ∉ A) ∨
        (v ∉ A ∧ otherEnd tail head v e₁ ∈ A ∧ x₂ ∈ A)
    · rw [if_pos hdrop]
      have hbigA : 6 + tauAbs (deg tail head A) (bsum β A) ≤ deg tail head A := by
        by_cases hA1 : A.card = 1
        · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hA1
          rcases hdrop with ⟨hwv, _, _⟩ | ⟨_, h1, h2⟩
          · rw [← Finset.mem_singleton.mp hwv]; simpa [bsum] using hbig
          · exact absurd ((Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm) hx12
        · have hA2 : 2 ≤ A.card := by have := Finset.card_pos.mpr hAne; omega
          exact claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno A hA2 hzA hcA
      have hmod : (deg tail head A - 2) % 2 = deg tail head A % 2 := by omega
      have hteq : tauAbs (deg tail head A - 2) (bsum β A) = tauAbs (deg tail head A) (bsum β A) := by
        dsimp [tauAbs]; rw [tau_eq_of_mod _ _ _ _ hmod rfl]
      rw [hteq]; omega
    · rw [if_neg hdrop, Nat.sub_zero]
      exact hV.cut_cond A hAne hzA hcA
  · -- All edges incident to v go to x₂! Show x₂ is ALSO non-tight and lift two parallel edges!
    push_neg at hdiff
    have heqv : ebtw tail head {v} {x₂} = deg tail head {v} := by
      rw [ebtw_singletons, deg_singleton_eq_inc tail head hV.loopless v]
      congr 1; ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨ht, _⟩ | ⟨_, hh⟩)
        · exact Or.inl ht
        · exact Or.inr hh
      · intro hinc
        have hx := hdiff e hinc
        rcases (otherEnd_spec tail head hV.loopless hinc).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
        · exact Or.inl ⟨ht, hh.trans hx⟩
        · exact Or.inr ⟨ht.trans hx, hh⟩
    have hdisj : Disjoint ({v} : Finset V) {x₂} := Finset.disjoint_singleton.mpr hx2v.symm
    let P : Finset V := {v} ∪ {x₂}
    have hP_card : P.card = 2 := by rw [Finset.card_union_of_disjoint hdisj]; simp
    have hPc_card : 2 ≤ (Finset.univ \ P).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hP_card]; omega
    have hzP : z₀ ∉ P := by simp [P, x₂, hvz.symm, hx2z.symm]
    have hP_big := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno P (by omega) hzP hPc_card
    have hdP : deg tail head P + 2 * ebtw tail head {v} {x₂} =
        deg tail head {v} + deg tail head {x₂} := deg_disjoint_union tail head hdisj
    have hbx : bsum β P = β v + β x₂ := by
      dsimp only [P]; rw [bsum_disjoint_union β hdisj]; simp [bsum]
    have htau6 : (6 : ℤ) ∣
        (tau (deg tail head P) (bsum β P) + tau (deg tail head {v}) (-β v) -
         tau (deg tail head {x₂}) (β x₂)) :=
      tau_add_mod6 _ _ _ _ _ _ (by omega) (by rw [hbx]; ring)
    have htri := tau_triangle_sub _ _ _ (tau_range _ _) (tau_range _ _) (tau_range _ _) htau6
    have hneg : (tau (deg tail head {v}) (-β v)).natAbs = tauAbs (deg tail head {v}) (β v) :=
      tauAbs_neg _ _
    have hx2_big : 6 + tauAbs (deg tail head {x₂}) (β x₂) ≤ deg tail head {x₂} := by
      dsimp [tauAbs] at hP_big hbig hneg ⊢
      omega
    have hinc_card : 2 ≤ (Finset.univ.filter (fun e : E => tail e = v ∨ head e = v)).card := by
      rw [← deg_singleton_eq_inc tail head hV.loopless v]; omega
    obtain ⟨e₁, he₁, e₁', he₁', hne11'⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter (fun e : E => tail e = v ∨ head e = v)).card)
    have hinc₁ := (Finset.mem_filter.mp he₁).2
    have hinc₁' := (Finset.mem_filter.mp he₁').2
    have hx1 : otherEnd tail head v e₁ = x₂ := hdiff e₁ hinc₁
    have hx1' : otherEnd tail head v e₁' = x₂ := hdiff e₁' hinc₁'
    apply hno
    refine lift_pair_at_v tail head β z₀ dir₀ hV hih hvz hne11' hinc₁ hinc₁' (by rw [hx1']; exact hx2z) ?_
    intro A hAne hzA hcA
    dsimp only
    rw [hx1, hx1']
    by_cases hdrop : (v ∈ A ∧ x₂ ∉ A ∧ x₂ ∉ A) ∨ (v ∉ A ∧ x₂ ∈ A ∧ x₂ ∈ A)
    · rw [if_pos hdrop]
      have hbigA : 6 + tauAbs (deg tail head A) (bsum β A) ≤ deg tail head A := by
        by_cases hA1 : A.card = 1
        · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hA1
          rcases hdrop with ⟨hwv, _, _⟩ | ⟨_, hwx, _⟩
          · rw [← Finset.mem_singleton.mp hwv]; simpa [bsum] using hbig
          · rw [← Finset.mem_singleton.mp hwx]; simpa [bsum] using hx2_big
        · have hA2 : 2 ≤ A.card := by have := Finset.card_pos.mpr hAne; omega
          exact claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno A hA2 hzA hcA
      have hmod : (deg tail head A - 2) % 2 = deg tail head A % 2 := by omega
      have hteq : tauAbs (deg tail head A - 2) (bsum β A) = tauAbs (deg tail head A) (bsum β A) := by
        dsimp [tauAbs]; rw [tau_eq_of_mod _ _ _ _ hmod rfl]
      rw [hteq]; omega
    · rw [if_neg hdrop, Nat.sub_zero]
      exact hV.cut_cond A hAne hzA hcA

private lemma deg4_cut_arith (r dAv tA : ℕ) (b0 b1 b2 b3 : Bool)
    (hge : 4 + tA ≤ r + (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0))
    (hbig : 6 + tA ≤ dAv)
    (hdAv : dAv + 2 * ((if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0)) =
      r + (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0) + 4) :
    4 + tA ≤ r + (if b0 != b1 then 1 else 0) + (if b2 != b3 then 1 else 0) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp at hge hdAv ⊢ <;> omega

private lemma deg4_mod2_arith (r : ℕ) (b0 b1 b2 b3 : Bool) :
    (r + (if b0 != b1 then 1 else 0) + (if b2 != b3 then 1 else 0)) % 2 =
    (r + (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) + (if b3 then 1 else 0)) % 2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp <;> omega

private lemma deg4_delete_valid {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool)
    (hV : ValidInst V E tail head β z₀ dir₀) (hV4 : 4 ≤ Fintype.card V)
    (hih : IH (Fintype.card V) (intEdges tail head z₀) (deg tail head {z₀}))
    (hno : ¬ ∃ dir : E → Bool, Extends tail head β z₀ dir₀ dir)
    (v : V) (hvz : v ≠ z₀) (hdv : deg tail head {v} = 4) (hbv : β v = 0)
    (Inc : Finset E) (hInc_def : Inc = Finset.univ.filter (fun e => tail e = v ∨ head e = v))
    (e₀ e₁ e₂ e₃ : E)
    (he₀ : e₀ ∈ Inc) (he₁ : e₁ ∈ Inc) (he₂ : e₂ ∈ Inc) (he₃ : e₃ ∈ Inc)
    (hinc₀ : tail e₀ = v ∨ head e₀ = v) (hinc₁ : tail e₁ = v ∨ head e₁ = v)
    (hinc₂ : tail e₂ = v ∨ head e₂ = v) (hinc₃ : tail e₃ = v ∨ head e₃ = v)
    (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h03 : e₀ ≠ e₃)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hInc_eq : ∀ e : E, e ∈ Inc ↔ e = e₀ ∨ e = e₁ ∨ e = e₂ ∨ e = e₃)
    (hx1z : otherEnd tail head v e₁ ≠ z₀)
    (hx2z : otherEnd tail head v e₂ ≠ z₀)
    (hx3z : otherEnd tail head v e₃ ≠ z₀) :
    let x₀ := otherEnd tail head v e₀
    let x₁ := otherEnd tail head v e₁
    let x₂ := otherEnd tail head v e₂
    let x₃ := otherEnd tail head v e₃
    let V' := {w : V // w ≠ v}
    let E' := {e : E // e ∉ Inc} ⊕ {b : Bool // (b = true ∧ x₀ ≠ x₁) ∨ (b = false ∧ x₂ ≠ x₃)}
    let hnot_v : ∀ e : {e : E // e ∉ Inc}, tail e.1 ≠ v ∧ head e.1 ≠ v := fun ⟨e, he⟩ => by
      have h : ¬(tail e = v ∨ head e = v) := fun h => he (hInc_def ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact ⟨fun ht => h (Or.inl ht), fun hh => h (Or.inr hh)⟩
    let hx₀ := otherEnd_spec tail head hV.loopless hinc₀
    let hx₁ := otherEnd_spec tail head hV.loopless hinc₁
    let hx₂ := otherEnd_spec tail head hV.loopless hinc₂
    let hx₃ := otherEnd_spec tail head hV.loopless hinc₃
    let tail' : E' → V' := fun e => match e with
      | Sum.inl e => ⟨tail e.1, (hnot_v e).1⟩
      | Sum.inr ⟨true, _⟩ => ⟨x₀, hx₀.1⟩
      | Sum.inr ⟨false, _⟩ => ⟨x₂, hx₂.1⟩
    let head' : E' → V' := fun e => match e with
      | Sum.inl e => ⟨head e.1, (hnot_v e).2⟩
      | Sum.inr ⟨true, _⟩ => ⟨x₁, hx₁.1⟩
      | Sum.inr ⟨false, _⟩ => ⟨x₃, hx₃.1⟩
    let β' : V' → ZMod 3 := fun w => β w.1
    let z' : V' := ⟨z₀, hvz.symm⟩
    let bstar : Bool := decide (outEnd tail head dir₀ e₀ = z₀)
    let dir'₀ : E' → Bool := fun e => match e with
      | Sum.inl e => dir₀ e.1
      | Sum.inr ⟨true, _⟩ => bstar
      | Sum.inr ⟨false, _⟩ => true
    ValidInst V' E' tail' head' β' z' dir'₀ := by
  classical
  intro x₀ x₁ x₂ x₃ V' E' hnot_v hx₀ hx₁ hx₂ hx₃ tail' head' β' z' bstar dir'₀
  have hcardV' : Fintype.card V' = Fintype.card V - 1 := by
    dsimp [V']; rw [Fintype.card_subtype]
    have hf : Finset.univ.filter (fun w : V => w ≠ v) = Finset.univ.erase v := by ext w; simp
    rw [hf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hInc4 : Inc = insert e₀ (insert e₁ (insert e₂ {e₃})) := by
    ext e; simp only [hInc_eq, Finset.mem_insert, Finset.mem_singleton]
  have hdeg' : ∀ A' : Finset V',
      deg tail' head' A' =
        (Finset.univ.filter (fun e : {e : E // e ∉ Inc} =>
          e.1 ∈ cut tail head (A'.map ⟨Subtype.val, Subtype.val_injective⟩))).card +
        (if (x₀ ∈ A'.map ⟨Subtype.val, Subtype.val_injective⟩ ∧ x₁ ∉ A'.map ⟨Subtype.val, Subtype.val_injective⟩) ∨
            (x₀ ∉ A'.map ⟨Subtype.val, Subtype.val_injective⟩ ∧ x₁ ∈ A'.map ⟨Subtype.val, Subtype.val_injective⟩) then 1 else 0) +
        (if (x₂ ∈ A'.map ⟨Subtype.val, Subtype.val_injective⟩ ∧ x₃ ∉ A'.map ⟨Subtype.val, Subtype.val_injective⟩) ∨
            (x₂ ∉ A'.map ⟨Subtype.val, Subtype.val_injective⟩ ∧ x₃ ∈ A'.map ⟨Subtype.val, Subtype.val_injective⟩) then 1 else 0) := by
    intro A'
    dsimp only [deg, cut]
    rw [card_filter_sum]
    set A : Finset V := A'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hL : (Finset.univ.filter (fun a : {e : E // e ∉ Inc} =>
        (tail' (Sum.inl a) ∈ A' ∧ head' (Sum.inl a) ∉ A') ∨
        (tail' (Sum.inl a) ∉ A' ∧ head' (Sum.inl a) ∈ A'))).card =
        (Finset.univ.filter (fun e : {e : E // e ∉ Inc} => e.1 ∈ cut tail head A)).card := by
      congr 1; ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, tail', head', cut, A,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      have h1 : (∃ w ∈ A', w.1 = tail a.1) ↔ ⟨tail a.1, (hnot_v a).1⟩ ∈ A' :=
        ⟨fun ⟨w, hw, he⟩ => by convert hw using 1; exact Subtype.ext he.symm,
         fun hm => ⟨⟨tail a.1, (hnot_v a).1⟩, hm, rfl⟩⟩
      have h2 : (∃ w ∈ A', w.1 = head a.1) ↔ ⟨head a.1, (hnot_v a).2⟩ ∈ A' :=
        ⟨fun ⟨w, hw, he⟩ => by convert hw using 1; exact Subtype.ext he.symm,
         fun hm => ⟨⟨head a.1, (hnot_v a).2⟩, hm, rfl⟩⟩
      rw [h1, h2]
    have hR : (Finset.univ.filter (fun b : {b : Bool // (b = true ∧ x₀ ≠ x₁) ∨ (b = false ∧ x₂ ≠ x₃)} =>
        (tail' (Sum.inr b) ∈ A' ∧ head' (Sum.inr b) ∉ A') ∨
        (tail' (Sum.inr b) ∉ A' ∧ head' (Sum.inr b) ∈ A'))).card =
        (if (x₀ ∈ A ∧ x₁ ∉ A) ∨ (x₀ ∉ A ∧ x₁ ∈ A) then 1 else 0) +
        (if (x₂ ∈ A ∧ x₃ ∉ A) ∨ (x₂ ∉ A ∧ x₃ ∈ A) then 1 else 0) := by
      have hm_iff : ∀ (w : V) (hw : w ≠ v), (⟨w, hw⟩ : V') ∈ A' ↔ w ∈ A := fun w hw => by
        simp only [A, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact ⟨fun h => ⟨⟨w, hw⟩, h, rfl⟩, fun ⟨a, ha, he⟩ => by convert ha using 1; exact Subtype.ext he.symm⟩
      rw [Finset.card_filter]
      have hsum : (∑ b : {b : Bool // (b = true ∧ x₀ ≠ x₁) ∨ (b = false ∧ x₂ ≠ x₃)},
          if (tail' (Sum.inr b) ∈ A' ∧ head' (Sum.inr b) ∉ A') ∨
             (tail' (Sum.inr b) ∉ A' ∧ head' (Sum.inr b) ∈ A') then 1 else 0) =
          (∑ b ∈ Finset.univ.filter (fun b : Bool => (b = true ∧ x₀ ≠ x₁) ∨ (b = false ∧ x₂ ≠ x₃)),
            if b = true then (if (x₀ ∈ A ∧ x₁ ∉ A) ∨ (x₀ ∉ A ∧ x₁ ∈ A) then 1 else 0)
            else (if (x₂ ∈ A ∧ x₃ ∉ A) ∨ (x₂ ∉ A ∧ x₃ ∈ A) then 1 else 0)) := by
        refine Finset.sum_bij (fun b _ => b.1) ?_ ?_ ?_ ?_
        · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro b hb; exact ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩
        · intro ⟨b, hb⟩ _
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, tail', head', hm_iff]
          · simp only [↓reduceIte, tail', head', hm_iff]
      rw [hsum]
      have hbool : (Finset.univ : Finset Bool) = {true, false} := rfl
      rw [Finset.sum_filter, hbool, Finset.sum_pair (by decide)]
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, or_false, false_or]
      congr 1
      · by_cases h01' : (x₀ ∈ A ∧ x₁ ∉ A) ∨ (x₀ ∉ A ∧ x₁ ∈ A)
        · have hne : x₀ ≠ x₁ := fun h => by rw [h] at h01'; exact h01'.elim (fun p => p.2 p.1) (fun p => p.1 p.2)
          rw [if_pos hne, if_pos h01']
        · rw [if_neg h01']; split_ifs <;> rfl
      · by_cases h23' : (x₂ ∈ A ∧ x₃ ∉ A) ∨ (x₂ ∉ A ∧ x₃ ∈ A)
        · have hne : x₂ ≠ x₃ := fun h => by rw [h] at h23'; exact h23'.elim (fun p => p.2 p.1) (fun p => p.1 p.2)
          rw [if_pos hne, if_pos h23']
        · rw [if_neg h23']; split_ifs <;> rfl
    rw [hL, hR, ← add_assoc]; congr 2
  have hdeg_old : ∀ A : Finset V, v ∉ A →
      deg tail head A =
        (Finset.univ.filter (fun e : {e : E // e ∉ Inc} => e.1 ∈ cut tail head A)).card +
        (if x₀ ∈ A then 1 else 0) + (if x₁ ∈ A then 1 else 0) +
        (if x₂ ∈ A then 1 else 0) + (if x₃ ∈ A then 1 else 0) := by
    intro A hvA
    have hsplit : deg tail head A =
        (Finset.univ.filter (fun e : E => e ∉ Inc ∧ e ∈ cut tail head A)).card +
        (Finset.univ.filter (fun e : E => e ∈ Inc ∧ e ∈ cut tail head A)).card := by
      dsimp [deg]
      rw [← Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1)]
      congr 1; ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hm : e ∈ Inc <;> simp [hm]
    have hL : (Finset.univ.filter (fun e : E => e ∉ Inc ∧ e ∈ cut tail head A)).card =
        (Finset.univ.filter (fun e : {e : E // e ∉ Inc} => e.1 ∈ cut tail head A)).card := by
      symm
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2, (Finset.mem_filter.mp he).2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro e he
        rcases (Finset.mem_filter.mp he).2 with ⟨hn, hc⟩
        exact ⟨⟨e, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩
    have hR : (Finset.univ.filter (fun e : E => e ∈ Inc ∧ e ∈ cut tail head A)).card =
        (if x₀ ∈ A then 1 else 0) + (if x₁ ∈ A then 1 else 0) +
        (if x₂ ∈ A then 1 else 0) + (if x₃ ∈ A then 1 else 0) := by
      have hfilt : Finset.univ.filter (fun e : E => e ∈ Inc ∧ e ∈ cut tail head A) =
          Inc.filter (fun e => e ∈ cut tail head A) := by ext e; simp
      rw [hfilt, Finset.card_filter, hInc4,
        Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
      have hmem : ∀ (e : E) (hinc : tail e = v ∨ head e = v),
          (e ∈ cut tail head A) ↔ otherEnd tail head v e ∈ A := by
        intro e hinc
        simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases (otherEnd_spec tail head hV.loopless hinc).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;>
          rw [ht, hh] <;> simp [hvA]
      have m0 := hmem e₀ hinc₀
      have m1 := hmem e₁ hinc₁
      have m2 := hmem e₂ hinc₂
      have m3 := hmem e₃ hinc₃
      simp only [m0, m1, m2, m3, x₀, x₁, x₂, x₃]; ring
    rw [hsplit, hL, hR]; omega
  have hroot_deg' : deg tail' head' {z'} = deg tail head {z₀} := by
    have h1 := hdeg' {z'}
    have hmap : ({z'} : Finset V').map ⟨Subtype.val, Subtype.val_injective⟩ = {z₀} := by
      ext w; simp [z']
    rw [hmap] at h1
    have h2 := hdeg_old {z₀} (by simp [hvz])
    rw [h1, h2]
    have hx1z' : x₁ ≠ z₀ := hx1z
    have hx2z' : x₂ ≠ z₀ := hx2z
    have hx3z' : x₃ ≠ z₀ := hx3z
    by_cases h0z : x₀ = z₀ <;> simp [h0z, hx1z', hx2z', hx3z', hx1z'.symm, hx2z'.symm, hx3z'.symm]
  have hroot_net' : netOut tail' head' dir'₀ z' = β' z' := by
    dsimp only [β', z']
    rw [← hV.root_net]
    have hx1z' : x₁ ≠ z₀ := hx1z
    have hx2z' : x₂ ≠ z₀ := hx2z
    have hx3z' : x₃ ≠ z₀ := hx3z
    have hLHS : netOut tail' head' dir'₀ ⟨z₀, hvz.symm⟩ =
        (∑ e : {e : E // e ∉ Inc},
          ((if outEnd tail head dir₀ e.1 = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ e.1 = z₀ then (1 : ZMod 3) else 0))) +
        (if x₀ = z₀ then (if bstar then (1 : ZMod 3) else -1) else 0) := by
      dsimp [netOut]; rw [Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun e _ => ?_
        have h1 : (outEnd tail' head' dir'₀ (Sum.inl e) = ⟨z₀, hvz.symm⟩) ↔ (outEnd tail head dir₀ e.1 = z₀) := by
          dsimp [outEnd, tail', head', dir'₀]; split_ifs <;>
            exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
        have h2 : (inEnd tail' head' dir'₀ (Sum.inl e) = ⟨z₀, hvz.symm⟩) ↔ (inEnd tail head dir₀ e.1 = z₀) := by
          dsimp [inEnd, tail', head', dir'₀]; split_ifs <;>
            exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
        exact congrArg₂ (· - ·) (if_congr h1 rfl rfl) (if_congr h2 rfl rfl)
      · have hsum : (∑ b : {b : Bool // (b = true ∧ x₀ ≠ x₁) ∨ (b = false ∧ x₂ ≠ x₃)},
            ((if outEnd tail' head' dir'₀ (Sum.inr b) = ⟨z₀, hvz.symm⟩ then (1 : ZMod 3) else 0) -
             (if inEnd tail' head' dir'₀ (Sum.inr b) = ⟨z₀, hvz.symm⟩ then (1 : ZMod 3) else 0))) =
            ∑ b ∈ Finset.univ.filter (fun b : Bool => (b = true ∧ x₀ ≠ x₁) ∨ (b = false ∧ x₂ ≠ x₃)),
              if b = true then (if x₀ = z₀ then (if bstar then (1 : ZMod 3) else -1) else 0)
              else 0 := by
          refine Finset.sum_bij (fun b _ => b.1) ?_ ?_ ?_ ?_
          · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
          · intro a _ b _ h; exact Subtype.ext h
          · intro b hb; exact ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩
          · intro ⟨b, hb⟩ _
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, outEnd, inEnd, tail', head', dir'₀]
              have h2 : (⟨x₂, hx₂.1⟩ : V') ≠ ⟨z₀, hvz.symm⟩ := fun h => hx2z' (congrArg Subtype.val h)
              have h3 : (⟨x₃, hx₃.1⟩ : V') ≠ ⟨z₀, hvz.symm⟩ := fun h => hx3z' (congrArg Subtype.val h)
              simp [h2, h3]
            · simp only [↓reduceIte, outEnd, inEnd, tail', head', dir'₀]
              have h1 : (⟨x₁, hx₁.1⟩ : V') ≠ ⟨z₀, hvz.symm⟩ := fun h => hx1z' (congrArg Subtype.val h)
              by_cases h0z : x₀ = z₀
              · have h0 : (⟨x₀, hx₀.1⟩ : V') = ⟨z₀, hvz.symm⟩ := Subtype.ext h0z
                cases bstar <;> simp [h0z, h0, h1]
              · have h0 : (⟨x₀, hx₀.1⟩ : V') ≠ ⟨z₀, hvz.symm⟩ := fun h => h0z (congrArg Subtype.val h)
                cases bstar <;> simp [h0z, h0, h1]
        rw [hsum, Finset.sum_filter]
        have hbool : (Finset.univ : Finset Bool) = {true, false} := rfl
        rw [hbool, Finset.sum_pair (by decide)]
        simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, or_false, false_or, add_zero]
        by_cases h0z : x₀ = z₀
        · have hne : x₀ ≠ x₁ := fun h => hx1z' (h.symm.trans h0z)
          rw [if_pos h0z, if_pos hne]; simp
        · rw [if_neg h0z]; split_ifs <;> simp
    have hRHS : netOut tail head dir₀ z₀ =
        (∑ e : {e : E // e ∉ Inc},
          ((if outEnd tail head dir₀ e.1 = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ e.1 = z₀ then (1 : ZMod 3) else 0))) +
        (if x₀ = z₀ then (if bstar then (1 : ZMod 3) else -1) else 0) := by
      dsimp [netOut]
      rw [← Finset.sum_sdiff (Finset.subset_univ Inc)]
      have hpart1 : ∑ e ∈ Finset.univ \ Inc,
          ((if outEnd tail head dir₀ e = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ e = z₀ then (1 : ZMod 3) else 0)) =
          ∑ e : {e : E // e ∉ Inc},
          ((if outEnd tail head dir₀ e.1 = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ e.1 = z₀ then (1 : ZMod 3) else 0)) := by
        symm
        refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
        · intro e _; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, e.2⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro e he; exact ⟨⟨e, (Finset.mem_sdiff.mp he).2⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      have hpart2 : ∑ e ∈ Inc,
          ((if outEnd tail head dir₀ e = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ e = z₀ then (1 : ZMod 3) else 0)) =
          (if x₀ = z₀ then (if bstar then (1 : ZMod 3) else -1) else 0) := by
        rw [hInc4,
          Finset.sum_insert (by simp [h01, h02, h03]),
          Finset.sum_insert (by simp [h12, h13]),
          Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton]
        have hzero : ∀ (e : E) (hinc : tail e = v ∨ head e = v), otherEnd tail head v e ≠ z₀ →
            ((if outEnd tail head dir₀ e = z₀ then (1 : ZMod 3) else 0) -
             (if inEnd tail head dir₀ e = z₀ then (1 : ZMod 3) else 0)) = 0 := by
          intro e hinc hnz
          have hs := (otherEnd_spec tail head hV.loopless hinc).2
          have h1 : outEnd tail head dir₀ e ≠ z₀ := by
            dsimp [outEnd]; rcases hs with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> split_ifs <;>
              simp [ht, hh, hvz, hnz]
          have h2 : inEnd tail head dir₀ e ≠ z₀ := by
            dsimp [inEnd]; rcases hs with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> split_ifs <;>
              simp [ht, hh, hvz, hnz]
          simp [h1, h2]
        rw [hzero e₁ hinc₁ hx1z,
            hzero e₂ hinc₂ hx2z,
            hzero e₃ hinc₃ hx3z,
            add_zero, add_zero, add_zero]
        by_cases h0z : x₀ = z₀
        · rw [if_pos h0z]
          have he0_ends : (outEnd tail head dir₀ e₀ = z₀ ∧ inEnd tail head dir₀ e₀ = v) ∨
              (outEnd tail head dir₀ e₀ = v ∧ inEnd tail head dir₀ e₀ = z₀) := by
            dsimp [outEnd, inEnd]
            rcases hx₀.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> split_ifs <;> simp [ht, hh, x₀, h0z]
          rcases he0_ends with ⟨ho, hi⟩ | ⟨ho, hi⟩
          · have hbs : bstar = true := by dsimp [bstar]; simp [ho]
            simp [ho, hi, hvz, hbs]
          · have hbs : bstar = false := by dsimp [bstar]; simp [ho, hvz]
            simp [ho, hi, hvz, hbs]
        · rw [if_neg h0z]
          exact hzero e₀ hinc₀ h0z
      rw [hpart1, hpart2]
    rw [hLHS, hRHS]
  refine ⟨?_, by omega, ?_, ?_, hroot_net', ?_⟩
  · intro e; cases e with
    | inl a => exact fun h => hV.loopless a.1 (congrArg Subtype.val h)
    | inr b =>
      rcases b with ⟨b, hb⟩
      cases b
      · simp only [Bool.false_eq_true, false_and, false_or, true_and] at hb
        exact fun h => hb (congrArg Subtype.val h)
      · simp only [true_and, Bool.true_eq_false, false_and, or_false] at hb
        exact fun h => hb (congrArg Subtype.val h)
  · have h1 := Finset.add_sum_erase (Finset.univ : Finset V) β (Finset.mem_univ v)
    rw [hV.sum_beta, hbv, zero_add] at h1
    rw [← h1]
    refine Finset.sum_bij (fun w _ => w.1) ?_ ?_ ?_ ?_
    · intro w _; exact Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro w hw; exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  · rw [hroot_deg']; exact hV.root_deg
  · intro A' hA'ne hz'A' hcA'
    set A : Finset V := A'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hvA : v ∉ A := by intro hm; rcases Finset.mem_map.mp hm with ⟨w, _, hw⟩; exact w.2 hw
    have hzA : z₀ ∉ A := by
      intro hm; rcases Finset.mem_map.mp hm with ⟨w, hw, he⟩
      exact hz'A' (by convert hw using 1; exact Subtype.ext he.symm)
    have hbsumA : bsum β' A' = bsum β A := by dsimp [bsum, A, β']; rw [Finset.sum_map]; rfl
    have hcardA : A.card = A'.card := Finset.card_map _
    have hA_ne : A.Nonempty := by rcases hA'ne with ⟨w, hw⟩; exact ⟨w.1, Finset.mem_map.mpr ⟨w, hw, rfl⟩⟩
    have hdisj_v : Disjoint A {v} := Finset.disjoint_singleton_right.mpr hvA
    have hAv_card : 2 ≤ (A ∪ {v}).card := by
      rw [Finset.card_union_of_disjoint hdisj_v, Finset.card_singleton]
      have := Finset.card_pos.mpr hA_ne; omega
    have hAv_compl : 2 ≤ (Finset.univ \ (A ∪ {v})).card := by
      have hle1 : (A ∪ {v}).card ≤ Fintype.card V := Finset.card_le_univ _
      have hle2 : A'.card ≤ Fintype.card V' := Finset.card_le_univ _
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_union_of_disjoint hdisj_v, Finset.card_singleton]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hcA'
      omega
    have hAv_big := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno (A ∪ {v})
      hAv_card (by simp [hzA, hvz.symm]) hAv_compl
    have hA_ge := hV.cut_cond A hA_ne hzA (by
      have hle : A.card ≤ Fintype.card V := Finset.card_le_univ _
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hcA'
      have hle2 : A'.card ≤ Fintype.card V' := Finset.card_le_univ _
      omega)
    have heb_Av : ebtw tail head A {v} =
        (if x₀ ∈ A then 1 else 0) + (if x₁ ∈ A then 1 else 0) +
        (if x₂ ∈ A then 1 else 0) + (if x₃ ∈ A then 1 else 0) := by
      have hfilt : Finset.univ.filter (fun e : E => (tail e ∈ A ∧ head e ∈ ({v} : Finset V)) ∨
          (tail e ∈ ({v} : Finset V) ∧ head e ∈ A)) =
          Inc.filter (fun e => e ∈ cut tail head A) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hInc_def, cut]
        constructor
        · rintro (⟨ht, hh⟩ | ⟨ht, hh⟩)
          · exact ⟨Or.inr hh, Or.inl ⟨ht, by rw [hh]; exact hvA⟩⟩
          · exact ⟨Or.inl ht, Or.inr ⟨by rw [ht]; exact hvA, hh⟩⟩
        · rintro ⟨(ht | hh), (⟨htA, hhA⟩ | ⟨htA, hhA⟩)⟩
          · exact absurd (ht ▸ htA) hvA
          · exact Or.inr ⟨ht, hhA⟩
          · exact Or.inl ⟨htA, hh⟩
          · exact absurd (hh ▸ hhA) hvA
      dsimp [ebtw]; rw [hfilt, Finset.card_filter, hInc4,
        Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
      have hmem : ∀ (e : E) (hinc : tail e = v ∨ head e = v),
          (e ∈ cut tail head A) ↔ otherEnd tail head v e ∈ A := by
        intro e hinc
        simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases (otherEnd_spec tail head hV.loopless hinc).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;>
          rw [ht, hh] <;> simp [hvA]
      have m0 := hmem e₀ hinc₀
      have m1 := hmem e₁ hinc₁
      have m2 := hmem e₂ hinc₂
      have m3 := hmem e₃ hinc₃
      simp only [m0, m1, m2, m3, x₀, x₁, x₂, x₃]; ring
    have hdAv : deg tail head (A ∪ {v}) + 2 * ebtw tail head A {v} = deg tail head A + 4 := by
      rw [← hdv]; exact deg_disjoint_union tail head hdisj_v
    have hbAv : bsum β (A ∪ {v}) = bsum β A := by
      rw [bsum_disjoint_union β hdisj_v]; simp [bsum, hbv]
    have hd1 := hdeg' A'
    have hd2 := hdeg_old A hvA
    let b0 : Bool := decide (x₀ ∈ A)
    let b1 : Bool := decide (x₁ ∈ A)
    let b2 : Bool := decide (x₂ ∈ A)
    let b3 : Bool := decide (x₃ ∈ A)
    have h01_xor : (if (x₀ ∈ A ∧ x₁ ∉ A) ∨ (x₀ ∉ A ∧ x₁ ∈ A) then (1 : ℕ) else 0) = if b0 != b1 then 1 else 0 := by
      dsimp [b0, b1]; by_cases h0 : x₀ ∈ A <;> by_cases h1 : x₁ ∈ A <;> simp [h0, h1]
    have h23_xor : (if (x₂ ∈ A ∧ x₃ ∉ A) ∨ (x₂ ∉ A ∧ x₃ ∈ A) then (1 : ℕ) else 0) = if b2 != b3 then 1 else 0 := by
      dsimp [b2, b3]; by_cases h2 : x₂ ∈ A <;> by_cases h3 : x₃ ∈ A <;> simp [h2, h3]
    have hi0 : (if x₀ ∈ A then (1 : ℕ) else 0) = if b0 then 1 else 0 := by dsimp [b0]; by_cases h : x₀ ∈ A <;> simp [h]
    have hi1 : (if x₁ ∈ A then (1 : ℕ) else 0) = if b1 then 1 else 0 := by dsimp [b1]; by_cases h : x₁ ∈ A <;> simp [h]
    have hi2 : (if x₂ ∈ A then (1 : ℕ) else 0) = if b2 then 1 else 0 := by dsimp [b2]; by_cases h : x₂ ∈ A <;> simp [h]
    have hi3 : (if x₃ ∈ A then (1 : ℕ) else 0) = if b3 then 1 else 0 := by dsimp [b3]; by_cases h : x₃ ∈ A <;> simp [h]
    rw [h01_xor, h23_xor] at hd1
    rw [hi0, hi1, hi2, hi3] at hd2 heb_Av
    have hmod1 : deg tail' head' A' % 2 = deg tail head A % 2 := by
      rw [hd1, hd2]; exact deg4_mod2_arith _ b0 b1 b2 b3
    have hmod2 : deg tail head (A ∪ {v}) % 2 = deg tail head A % 2 := by omega
    have hta1 : tauAbs (deg tail' head' A') (bsum β' A') = tauAbs (deg tail head A) (bsum β A) := by
      rw [hbsumA]; dsimp [tauAbs]; rw [tau_eq_of_mod _ _ _ _ hmod1 rfl]
    have hta2 : tauAbs (deg tail head (A ∪ {v})) (bsum β (A ∪ {v})) = tauAbs (deg tail head A) (bsum β A) := by
      rw [hbAv]; dsimp [tauAbs]; rw [tau_eq_of_mod _ _ _ _ hmod2 rfl]
    rw [hta1]; rw [hta2] at hAv_big
    generalize tauAbs (deg tail head A) (bsum β A) = t at hA_ge hAv_big ⊢
    rw [hd1]; rw [hd2] at hA_ge hdAv; rw [heb_Av] at hdAv
    exact deg4_cut_arith _ _ _ b0 b1 b2 b3 hA_ge hAv_big hdAv

private lemma deg4_delete_reconstruct {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool)
    (hloopless : ∀ e, tail e ≠ head e)
    (v : V) (hvz : v ≠ z₀) (hbv : β v = 0)
    (Inc : Finset E) (hInc_def : Inc = Finset.univ.filter (fun e => tail e = v ∨ head e = v))
    (e₀ e₁ e₂ e₃ : E)
    (he₀ : e₀ ∈ Inc) (he₁ : e₁ ∈ Inc) (he₂ : e₂ ∈ Inc) (he₃ : e₃ ∈ Inc)
    (hinc₀ : tail e₀ = v ∨ head e₀ = v) (hinc₁ : tail e₁ = v ∨ head e₁ = v)
    (hinc₂ : tail e₂ = v ∨ head e₂ = v) (hinc₃ : tail e₃ = v ∨ head e₃ = v)
    (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h03 : e₀ ≠ e₃)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hInc_eq : ∀ e : E, e ∈ Inc ↔ e = e₀ ∨ e = e₁ ∨ e = e₂ ∨ e = e₃)
    (hx1z : otherEnd tail head v e₁ ≠ z₀)
    (hx2z : otherEnd tail head v e₂ ≠ z₀)
    (hx3z : otherEnd tail head v e₃ ≠ z₀)
    (dir' : ({e : E // e ∉ Inc} ⊕
      {b : Bool // (b = true ∧ otherEnd tail head v e₀ ≠ otherEnd tail head v e₁) ∨
                   (b = false ∧ otherEnd tail head v e₂ ≠ otherEnd tail head v e₃)}) → Bool)
    (hdir'_ext :
      let x₀ := otherEnd tail head v e₀
      let x₁ := otherEnd tail head v e₁
      let x₂ := otherEnd tail head v e₂
      let x₃ := otherEnd tail head v e₃
      let V' := {w : V // w ≠ v}
      let E' := {e : E // e ∉ Inc} ⊕ {b : Bool // (b = true ∧ x₀ ≠ x₁) ∨ (b = false ∧ x₂ ≠ x₃)}
      let hnot_v : ∀ e : {e : E // e ∉ Inc}, tail e.1 ≠ v ∧ head e.1 ≠ v := fun ⟨e, he⟩ => by
        have h : ¬(tail e = v ∨ head e = v) := fun h => he (hInc_def ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact ⟨fun ht => h (Or.inl ht), fun hh => h (Or.inr hh)⟩
      let hx₀ := otherEnd_spec tail head hloopless hinc₀
      let hx₁ := otherEnd_spec tail head hloopless hinc₁
      let hx₂ := otherEnd_spec tail head hloopless hinc₂
      let hx₃ := otherEnd_spec tail head hloopless hinc₃
      let tail' : E' → V' := fun e => match e with
        | Sum.inl e => ⟨tail e.1, (hnot_v e).1⟩
        | Sum.inr ⟨true, _⟩ => ⟨x₀, hx₀.1⟩
        | Sum.inr ⟨false, _⟩ => ⟨x₂, hx₂.1⟩
      let head' : E' → V' := fun e => match e with
        | Sum.inl e => ⟨head e.1, (hnot_v e).2⟩
        | Sum.inr ⟨true, _⟩ => ⟨x₁, hx₁.1⟩
        | Sum.inr ⟨false, _⟩ => ⟨x₃, hx₃.1⟩
      let β' : V' → ZMod 3 := fun w => β w.1
      let z' : V' := ⟨z₀, hvz.symm⟩
      let bstar : Bool := decide (outEnd tail head dir₀ e₀ = z₀)
      let dir'₀ : E' → Bool := fun e => match e with
        | Sum.inl e => dir₀ e.1
        | Sum.inr ⟨true, _⟩ => bstar
        | Sum.inr ⟨false, _⟩ => true
      Extends tail' head' β' z' dir'₀ dir') :
    ∃ dir : E → Bool, Extends tail head β z₀ dir₀ dir := by
  classical
  let x₀ := otherEnd tail head v e₀
  let x₁ := otherEnd tail head v e₁
  let x₂ := otherEnd tail head v e₂
  let x₃ := otherEnd tail head v e₃
  let V' := {w : V // w ≠ v}
  let E' := {e : E // e ∉ Inc} ⊕ {b : Bool // (b = true ∧ x₀ ≠ x₁) ∨ (b = false ∧ x₂ ≠ x₃)}
  let hnot_v : ∀ e : {e : E // e ∉ Inc}, tail e.1 ≠ v ∧ head e.1 ≠ v := fun ⟨e, he⟩ => by
    have h : ¬(tail e = v ∨ head e = v) := fun h => he (hInc_def ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact ⟨fun ht => h (Or.inl ht), fun hh => h (Or.inr hh)⟩
  let hx₀ := otherEnd_spec tail head hloopless hinc₀
  let hx₁ := otherEnd_spec tail head hloopless hinc₁
  let hx₂ := otherEnd_spec tail head hloopless hinc₂
  let hx₃ := otherEnd_spec tail head hloopless hinc₃
  let tail' : E' → V' := fun e => match e with
    | Sum.inl e => ⟨tail e.1, (hnot_v e).1⟩
    | Sum.inr ⟨true, _⟩ => ⟨x₀, hx₀.1⟩
    | Sum.inr ⟨false, _⟩ => ⟨x₂, hx₂.1⟩
  let head' : E' → V' := fun e => match e with
    | Sum.inl e => ⟨head e.1, (hnot_v e).2⟩
    | Sum.inr ⟨true, _⟩ => ⟨x₁, hx₁.1⟩
    | Sum.inr ⟨false, _⟩ => ⟨x₃, hx₃.1⟩
  let β' : V' → ZMod 3 := fun w => β w.1
  let z' : V' := ⟨z₀, hvz.symm⟩
  let bstar : Bool := decide (outEnd tail head dir₀ e₀ = z₀)
  let dir'₀ : E' → Bool := fun e => match e with
    | Sum.inl e => dir₀ e.1
    | Sum.inr ⟨true, _⟩ => bstar
    | Sum.inr ⟨false, _⟩ => true
  rcases hdir'_ext with ⟨hdir'_z, hdir'_net⟩
  let b01 : Bool := if h : x₀ ≠ x₁ then dir' (Sum.inr ⟨true, Or.inl ⟨rfl, h⟩⟩) else true
  let b23 : Bool := if h : x₂ ≠ x₃ then dir' (Sum.inr ⟨false, Or.inr ⟨rfl, h⟩⟩) else true
  let d0 : Bool := if tail e₀ = x₀ then b01 else !b01
  let d1 : Bool := if tail e₁ = v then b01 else !b01
  let d2 : Bool := if tail e₂ = x₂ then b23 else !b23
  let d3 : Bool := if tail e₃ = v then b23 else !b23
  let dir : E → Bool := fun e =>
    if h : e ∈ Inc then
      if e = e₀ then d0 else if e = e₁ then d1 else if e = e₂ then d2 else d3
    else dir' (Sum.inl ⟨e, h⟩)
  have hdir_e0 : dir e₀ = d0 := by dsimp [dir]; rw [dif_pos he₀, if_pos rfl]
  have hdir_e1 : dir e₁ = d1 := by dsimp [dir]; rw [dif_pos he₁, if_neg h01.symm, if_pos rfl]
  have hdir_e2 : dir e₂ = d2 := by
    dsimp [dir]; rw [dif_pos he₂, if_neg h02.symm, if_neg h12.symm, if_pos rfl]
  have hdir_e3 : dir e₃ = d3 := by
    dsimp [dir]; rw [dif_pos he₃, if_neg h03.symm, if_neg h13.symm, if_neg h23.symm]
  have ho0 : outEnd tail head dir e₀ = if b01 then x₀ else v := by
    unfold outEnd; rw [hdir_e0]
    rcases hx₀.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · have hd : d0 = !b01 := if_neg (by rw [ht]; exact hx₀.1.symm)
      rw [hd, ht, hh]; cases b01 <;> rfl
    · have hd : d0 = b01 := if_pos ht; rw [hd, ht, hh]
  have hi0 : inEnd tail head dir e₀ = if b01 then v else x₀ := by
    unfold inEnd; rw [hdir_e0]
    rcases hx₀.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · have hd : d0 = !b01 := if_neg (by rw [ht]; exact hx₀.1.symm)
      rw [hd, ht, hh]; cases b01 <;> rfl
    · have hd : d0 = b01 := if_pos ht; rw [hd, ht, hh]
  have ho1 : outEnd tail head dir e₁ = if b01 then v else x₁ := by
    unfold outEnd; rw [hdir_e1]
    rcases hx₁.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · have hd : d1 = b01 := if_pos ht; rw [hd, ht, hh]
    · have hd : d1 = !b01 := if_neg (by rw [ht]; exact hx₁.1)
      rw [hd, ht, hh]; cases b01 <;> rfl
  have hi1 : inEnd tail head dir e₁ = if b01 then x₁ else v := by
    unfold inEnd; rw [hdir_e1]
    rcases hx₁.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · have hd : d1 = b01 := if_pos ht; rw [hd, ht, hh]
    · have hd : d1 = !b01 := if_neg (by rw [ht]; exact hx₁.1)
      rw [hd, ht, hh]; cases b01 <;> rfl
  have ho2 : outEnd tail head dir e₂ = if b23 then x₂ else v := by
    unfold outEnd; rw [hdir_e2]
    rcases hx₂.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · have hd : d2 = !b23 := if_neg (by rw [ht]; exact hx₂.1.symm)
      rw [hd, ht, hh]; cases b23 <;> rfl
    · have hd : d2 = b23 := if_pos ht; rw [hd, ht, hh]
  have hi2 : inEnd tail head dir e₂ = if b23 then v else x₂ := by
    unfold inEnd; rw [hdir_e2]
    rcases hx₂.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · have hd : d2 = !b23 := if_neg (by rw [ht]; exact hx₂.1.symm)
      rw [hd, ht, hh]; cases b23 <;> rfl
    · have hd : d2 = b23 := if_pos ht; rw [hd, ht, hh]
  have ho3 : outEnd tail head dir e₃ = if b23 then v else x₃ := by
    unfold outEnd; rw [hdir_e3]
    rcases hx₃.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · have hd : d3 = b23 := if_pos ht; rw [hd, ht, hh]
    · have hd : d3 = !b23 := if_neg (by rw [ht]; exact hx₃.1)
      rw [hd, ht, hh]; cases b23 <;> rfl
  have hi3 : inEnd tail head dir e₃ = if b23 then x₃ else v := by
    unfold inEnd; rw [hdir_e3]
    rcases hx₃.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · have hd : d3 = b23 := if_pos ht; rw [hd, ht, hh]
    · have hd : d3 = !b23 := if_neg (by rw [ht]; exact hx₃.1)
      rw [hd, ht, hh]; cases b23 <;> rfl
  refine ⟨dir, ?_, ?_⟩
  · intro e hez
    by_cases hm : e ∈ Inc
    · rcases (hInc_eq e).mp hm with h0 | h1 | h2 | h3
      · rw [h0] at hez ⊢
        have h0z : x₀ = z₀ := by
          rcases hx₀.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> rcases hez with h | h
          · exact absurd (ht.symm.trans h) hvz
          · exact hh.symm.trans h
          · exact ht.symm.trans h
          · exact absurd (hh.symm.trans h) hvz
        have hne : x₀ ≠ x₁ := fun h => hx1z (h.symm.trans h0z)
        have hb : b01 = bstar := by
          dsimp only [b01]; rw [dif_pos hne]
          exact hdir'_z (Sum.inr ⟨true, Or.inl ⟨rfl, hne⟩⟩) (Or.inl (Subtype.ext h0z))
        rw [hdir_e0]; dsimp only [d0]; rw [hb]
        rcases hx₀.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
        · rw [if_neg (by rw [ht]; exact hx₀.1.symm)]
          by_cases h : dir₀ e₀ = true
          · have ho : outEnd tail head dir₀ e₀ = v := by dsimp [outEnd]; rw [if_pos h, ht]
            have hbs : bstar = false := by dsimp [bstar]; rw [ho]; exact decide_eq_false hvz
            rw [hbs, h]; rfl
          · have hf : dir₀ e₀ = false := Bool.eq_false_iff.mpr h
            have ho : outEnd tail head dir₀ e₀ = z₀ := by dsimp [outEnd]; rw [if_neg h, hh]; exact h0z
            have hbs : bstar = true := by dsimp [bstar]; rw [ho]; exact decide_eq_true rfl
            rw [hbs, hf]; rfl
        · rw [if_pos ht]
          by_cases h : dir₀ e₀ = true
          · have ho : outEnd tail head dir₀ e₀ = z₀ := by dsimp [outEnd]; rw [if_pos h, ht]; exact h0z
            have hbs : bstar = true := by dsimp [bstar]; rw [ho]; exact decide_eq_true rfl
            rw [hbs, h]
          · have hf : dir₀ e₀ = false := Bool.eq_false_iff.mpr h
            have ho : outEnd tail head dir₀ e₀ = v := by dsimp [outEnd]; rw [if_neg h, hh]
            have hbs : bstar = false := by dsimp [bstar]; rw [ho]; exact decide_eq_false hvz
            rw [hbs, hf]
      · exfalso; rw [h1] at hez; rcases hx₁.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> rcases hez with h | h
        · exact hvz (ht.symm.trans h)
        · exact hx1z (hh.symm.trans h)
        · exact hx1z (ht.symm.trans h)
        · exact hvz (hh.symm.trans h)
      · exfalso; rw [h2] at hez; rcases hx₂.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> rcases hez with h | h
        · exact hvz (ht.symm.trans h)
        · exact hx2z (hh.symm.trans h)
        · exact hx2z (ht.symm.trans h)
        · exact hvz (hh.symm.trans h)
      · exfalso; rw [h3] at hez; rcases hx₃.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> rcases hez with h | h
        · exact hvz (ht.symm.trans h)
        · exact hx3z (hh.symm.trans h)
        · exact hx3z (ht.symm.trans h)
        · exact hvz (hh.symm.trans h)
    · have hd : dir e = dir' (Sum.inl ⟨e, hm⟩) := dif_neg hm
      rw [hd]
      exact hdir'_z (Sum.inl ⟨e, hm⟩) (by rcases hez with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)])
  · intro w
    have hInc4 : Inc = insert e₀ (insert e₁ (insert e₂ {e₃})) := by
      ext e; simp only [hInc_eq, Finset.mem_insert, Finset.mem_singleton]
    by_cases hwv : w = v
    · rw [hwv, hbv]
      dsimp [netOut]
      rw [← Finset.sum_sdiff (Finset.subset_univ Inc)]
      have hout : ∑ e ∈ Finset.univ \ Inc,
          ((if outEnd tail head dir e = v then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir e = v then (1 : ZMod 3) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have hnv := hnot_v ⟨e, (Finset.mem_sdiff.mp he).2⟩
        have h1 : outEnd tail head dir e ≠ v := by dsimp [outEnd]; split_ifs <;> [exact hnv.1; exact hnv.2]
        have h2 : inEnd tail head dir e ≠ v := by dsimp [inEnd]; split_ifs <;> [exact hnv.2; exact hnv.1]
        simp [h1, h2]
      rw [hout, zero_add, hInc4,
        Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton, ho0, hi0, ho1, hi1, ho2, hi2, ho3, hi3]
      have hx0v : x₀ ≠ v := hx₀.1
      have hx1v : x₁ ≠ v := hx₁.1
      have hx2v : x₂ ≠ v := hx₂.1
      have hx3v : x₃ ≠ v := hx₃.1
      cases b01 <;> cases b23 <;> simp [hx0v, hx1v, hx2v, hx3v] <;> ring
    · have hnetw := hdir'_net ⟨w, hwv⟩
      dsimp only [β'] at hnetw
      rw [← hnetw]
      have hLHS : netOut tail head dir w =
          (∑ e : {e : E // e ∉ Inc},
            ((if outEnd tail head dir e.1 = w then (1 : ZMod 3) else 0) -
             (if inEnd tail head dir e.1 = w then (1 : ZMod 3) else 0))) +
          (((if (if b01 then x₀ else v) = w then (1 : ZMod 3) else 0) -
            (if (if b01 then v else x₀) = w then (1 : ZMod 3) else 0)) +
           ((if (if b01 then v else x₁) = w then (1 : ZMod 3) else 0) -
            (if (if b01 then x₁ else v) = w then (1 : ZMod 3) else 0))) +
          (((if (if b23 then x₂ else v) = w then (1 : ZMod 3) else 0) -
            (if (if b23 then v else x₂) = w then (1 : ZMod 3) else 0)) +
           ((if (if b23 then v else x₃) = w then (1 : ZMod 3) else 0) -
            (if (if b23 then x₃ else v) = w then (1 : ZMod 3) else 0))) := by
        dsimp [netOut]
        rw [← Finset.sum_sdiff (Finset.subset_univ Inc)]
        have hrest : ∑ e ∈ Finset.univ \ Inc,
            ((if outEnd tail head dir e = w then (1 : ZMod 3) else 0) -
             (if inEnd tail head dir e = w then (1 : ZMod 3) else 0)) =
            ∑ e : {e : E // e ∉ Inc},
            ((if outEnd tail head dir e.1 = w then (1 : ZMod 3) else 0) -
             (if inEnd tail head dir e.1 = w then (1 : ZMod 3) else 0)) := by
          symm
          refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
          · intro e _; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, e.2⟩
          · intro a _ b _ h; exact Subtype.ext h
          · intro e he; exact ⟨⟨e, (Finset.mem_sdiff.mp he).2⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        rw [hrest, hInc4,
          Finset.sum_insert (by simp [h01, h02, h03]),
          Finset.sum_insert (by simp [h12, h13]),
          Finset.sum_insert (by simp [h23]),
          Finset.sum_singleton, ho0, hi0, ho1, hi1, ho2, hi2, ho3, hi3]
        ring
      have hRHS : netOut tail' head' dir' ⟨w, hwv⟩ =
          (∑ e : {e : E // e ∉ Inc},
            ((if outEnd tail head dir e.1 = w then (1 : ZMod 3) else 0) -
             (if inEnd tail head dir e.1 = w then (1 : ZMod 3) else 0))) +
          ((if (if b01 then x₀ else x₁) = w then (1 : ZMod 3) else 0) -
           (if (if b01 then x₁ else x₀) = w then (1 : ZMod 3) else 0)) +
          ((if (if b23 then x₂ else x₃) = w then (1 : ZMod 3) else 0) -
           (if (if b23 then x₃ else x₂) = w then (1 : ZMod 3) else 0)) := by
        dsimp [netOut]; rw [Fintype.sum_sum_type, add_assoc]
        congr 1
        · refine Finset.sum_congr rfl fun e _ => ?_
          have hd : dir e.1 = dir' (Sum.inl e) := dif_neg e.2
          have h1 : (outEnd tail' head' dir' (Sum.inl e) = ⟨w, hwv⟩) ↔ (outEnd tail head dir e.1 = w) := by
            dsimp [outEnd, tail', head']; rw [hd]; split_ifs <;>
              exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
          have h2 : (inEnd tail' head' dir' (Sum.inl e) = ⟨w, hwv⟩) ↔ (inEnd tail head dir e.1 = w) := by
            dsimp [inEnd, tail', head']; rw [hd]; split_ifs <;>
              exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
          exact congrArg₂ (· - ·) (if_congr h1 rfl rfl) (if_congr h2 rfl rfl)
        · have hsum : (∑ b : {b : Bool // (b = true ∧ x₀ ≠ x₁) ∨ (b = false ∧ x₂ ≠ x₃)},
              ((if outEnd tail' head' dir' (Sum.inr b) = ⟨w, hwv⟩ then (1 : ZMod 3) else 0) -
               (if inEnd tail' head' dir' (Sum.inr b) = ⟨w, hwv⟩ then (1 : ZMod 3) else 0))) =
              ∑ b ∈ Finset.univ.filter (fun b : Bool => (b = true ∧ x₀ ≠ x₁) ∨ (b = false ∧ x₂ ≠ x₃)),
                if b = true then
                  ((if (if b01 then x₀ else x₁) = w then (1 : ZMod 3) else 0) -
                   (if (if b01 then x₁ else x₀) = w then (1 : ZMod 3) else 0))
                else
                  ((if (if b23 then x₂ else x₃) = w then (1 : ZMod 3) else 0) -
                   (if (if b23 then x₃ else x₂) = w then (1 : ZMod 3) else 0)) := by
            refine Finset.sum_bij (fun b _ => b.1) ?_ ?_ ?_ ?_
            · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
            · intro a _ b _ h; exact Subtype.ext h
            · intro b hb; exact ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩
            · intro ⟨b, hb⟩ _
              cases b
              · simp only [Bool.false_eq_true, false_and, false_or, true_and] at hb
                have hd : dir' (Sum.inr ⟨false, Or.inr ⟨rfl, hb⟩⟩) = b23 := by
                  dsimp [b23]; rw [dif_pos hb]
                simp only [Bool.false_eq_true, ↓reduceIte, outEnd, inEnd, tail', head', hd]
                cases b23 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
                  exact congrArg₂ (· - ·)
                    (if_congr ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩ rfl rfl)
                    (if_congr ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩ rfl rfl)
              · simp only [true_and, Bool.true_eq_false, false_and, or_false] at hb
                have hd : dir' (Sum.inr ⟨true, Or.inl ⟨rfl, hb⟩⟩) = b01 := by
                  dsimp [b01]; rw [dif_pos hb]
                simp only [↓reduceIte, outEnd, inEnd, tail', head', hd]
                cases b01 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
                  exact congrArg₂ (· - ·)
                    (if_congr ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩ rfl rfl)
                    (if_congr ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩ rfl rfl)
          rw [hsum, Finset.sum_filter]
          have hbool : (Finset.univ : Finset Bool) = {true, false} := rfl
          rw [hbool, Finset.sum_pair (by decide)]
          simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, or_false, false_or]
          congr 1
          · by_cases hne : x₀ ≠ x₁
            · rw [if_pos hne]
            · push_neg at hne
              rw [if_neg (by simp [hne])]
              have hiff : (x₁ = w) ↔ (x₀ = w) := by rw [hne]
              by_cases h0w : x₀ = w
              · have h1w : x₁ = w := hiff.mpr h0w
                generalize b01 = c01; cases c01 <;> simp [h0w, h1w]
              · have h1w : x₁ ≠ w := fun h => h0w (hiff.mp h)
                generalize b01 = c01; cases c01 <;> simp [h0w, h1w]
          · by_cases hne : x₂ ≠ x₃
            · rw [if_pos hne]
            · push_neg at hne
              rw [if_neg (by simp [hne])]
              have hiff : (x₃ = w) ↔ (x₂ = w) := by rw [hne]
              by_cases h2w : x₂ = w
              · have h3w : x₃ = w := hiff.mpr h2w
                generalize b23 = c23; cases c23 <;> simp [h2w, h3w]
              · have h3w : x₃ ≠ w := fun h => h2w (hiff.mp h)
                generalize b23 = c23; cases c23 <;> simp [h2w, h3w]
      rw [hLHS, hRHS]
      have hvw : v ≠ w := Ne.symm hwv
      have hp1 :
          (((if (if b01 then x₀ else v) = w then (1 : ZMod 3) else 0) -
            (if (if b01 then v else x₀) = w then (1 : ZMod 3) else 0)) +
           ((if (if b01 then v else x₁) = w then (1 : ZMod 3) else 0) -
            (if (if b01 then x₁ else v) = w then (1 : ZMod 3) else 0))) =
          ((if (if b01 then x₀ else x₁) = w then (1 : ZMod 3) else 0) -
           (if (if b01 then x₁ else x₀) = w then (1 : ZMod 3) else 0)) := by
        generalize b01 = c01; cases c01 <;> simp [hvw] <;> ring
      have hp2 :
          (((if (if b23 then x₂ else v) = w then (1 : ZMod 3) else 0) -
            (if (if b23 then v else x₂) = w then (1 : ZMod 3) else 0)) +
           ((if (if b23 then v else x₃) = w then (1 : ZMod 3) else 0) -
            (if (if b23 then x₃ else v) = w then (1 : ZMod 3) else 0))) =
          ((if (if b23 then x₂ else x₃) = w then (1 : ZMod 3) else 0) -
           (if (if b23 then x₃ else x₂) = w then (1 : ZMod 3) else 0)) := by
        generalize b23 = c23; cases c23 <;> simp [hvw] <;> ring
      rw [hp1, hp2]

private lemma claim3_no_tau_zero {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool)
    (hV : ValidInst V E tail head β z₀ dir₀) (hV4 : 4 ≤ Fintype.card V)
    (hih : IH (Fintype.card V) (intEdges tail head z₀) (deg tail head {z₀}))
    (hno : ¬ ∃ dir : E → Bool, Extends tail head β z₀ dir₀ dir)
    (v : V) (hvz : v ≠ z₀) :
    tau (deg tail head {v}) (β v) ≠ 0 := by
  classical
  intro htz0
  have hdv : deg tail head {v} = 4 := by
    have ht := claim2_all_tight tail head β z₀ dir₀ hV hV4 hih hno v hvz
    have ha : tauAbs (deg tail head {v}) (β v) = 0 := by dsimp [tauAbs]; rw [htz0]; rfl
    omega
  have hbv : β v = 0 := by
    have h := tau_cast_zmod3 (deg tail head {v}) (β v)
    rw [htz0] at h; simpa using h.symm
  have heb_le1 : ebtw tail head {z₀} {v} ≤ 1 := by
    have hdisj : Disjoint ({z₀} : Finset V) {v} := Finset.disjoint_singleton.mpr hvz.symm
    let B : Finset V := Finset.univ \ (({z₀} : Finset V) ∪ {v})
    have hB_card : 2 ≤ B.card := by
      dsimp only [B]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_union_of_disjoint hdisj]
      simp; omega
    have hBc_card : 2 ≤ (Finset.univ \ B).card := by
      have : Finset.univ \ B = ({z₀} : Finset V) ∪ {v} := by ext x; simp [B]
      rw [this, Finset.card_union_of_disjoint hdisj]; simp
    have hB_big := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno B hB_card (by simp [B]) hBc_card
    have hdB : deg tail head B + 2 * ebtw tail head {z₀} {v} =
        deg tail head {z₀} + 4 := by
      dsimp only [B]; rw [deg_compl, ← hdv]; exact deg_disjoint_union tail head hdisj
    have hbB : bsum β B = -β z₀ := by
      dsimp only [B]; rw [bsum_compl β hV.sum_beta, bsum_disjoint_union β hdisj]
      simp [bsum, hbv]
    have hta : tauAbs (deg tail head B) (bsum β B) = tauAbs (deg tail head {z₀}) (β z₀) := by
      rw [hbB, tauAbs_neg]
      dsimp [tauAbs]
      rw [tau_eq_of_mod (deg tail head B) (deg tail head {z₀}) (β z₀) (β z₀) (by omega) rfl]
    have hdz := hV.root_deg
    omega
  let Inc : Finset E := Finset.univ.filter (fun e => tail e = v ∨ head e = v)
  have hInc_card : Inc.card = 4 := by
    rw [← deg_singleton_eq_inc tail head hV.loopless v]; exact hdv
  have he0_ex : ∃ e₀ ∈ Inc, ∀ e ∈ Inc, e ≠ e₀ → otherEnd tail head v e ≠ z₀ := by
    by_cases h1 : ∃ e ∈ Inc, otherEnd tail head v e = z₀
    · rcases h1 with ⟨e₀, he₀, hx₀⟩
      refine ⟨e₀, he₀, fun e he hne hx => ?_⟩
      have hsub : ({e₀, e} : Finset E) ⊆ Finset.univ.filter (fun e' =>
          (tail e' = z₀ ∧ head e' = v) ∨ (tail e' = v ∧ head e' = z₀)) := by
        intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases (otherEnd_spec tail head hV.loopless (Finset.mem_filter.mp he₀).2).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
          · exact Or.inr ⟨ht, hh.trans hx₀⟩
          · exact Or.inl ⟨ht.trans hx₀, hh⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases (otherEnd_spec tail head hV.loopless (Finset.mem_filter.mp he).2).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
          · exact Or.inr ⟨ht, hh.trans hx⟩
          · exact Or.inl ⟨ht.trans hx, hh⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hne.symm, ← ebtw_singletons] at hc
      omega
    · push_neg at h1
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < Inc.card)
      exact ⟨e₀, he₀, fun e he _ => h1 e he⟩
  rcases he0_ex with ⟨e₀, he₀, hrest_notz⟩
  have herase_card : (Inc.erase e₀).card = 3 := by
    rw [Finset.card_erase_of_mem he₀, hInc_card]
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, h3eq⟩ := Finset.card_eq_three.mp herase_card
  have he₁ : e₁ ∈ Inc := Finset.mem_of_mem_erase (by rw [h3eq]; simp)
  have he₂ : e₂ ∈ Inc := Finset.mem_of_mem_erase (by rw [h3eq]; simp)
  have he₃ : e₃ ∈ Inc := Finset.mem_of_mem_erase (by rw [h3eq]; simp)
  have h01 : e₀ ≠ e₁ := (Finset.mem_erase.mp (by rw [h3eq]; simp : e₁ ∈ Inc.erase e₀)).1.symm
  have h02 : e₀ ≠ e₂ := (Finset.mem_erase.mp (by rw [h3eq]; simp : e₂ ∈ Inc.erase e₀)).1.symm
  have h03 : e₀ ≠ e₃ := (Finset.mem_erase.mp (by rw [h3eq]; simp : e₃ ∈ Inc.erase e₀)).1.symm
  have hInc_eq : ∀ e : E, e ∈ Inc ↔ e = e₀ ∨ e = e₁ ∨ e = e₂ ∨ e = e₃ := by
    intro e
    constructor
    · intro hm
      by_cases h : e = e₀
      · exact Or.inl h
      · have hm' : e ∈ ({e₁, e₂, e₃} : Finset E) := by rw [← h3eq]; exact Finset.mem_erase.mpr ⟨h, hm⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
        tauto
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  have hx1z : otherEnd tail head v e₁ ≠ z₀ := hrest_notz e₁ he₁ h01.symm
  have hx2z : otherEnd tail head v e₂ ≠ z₀ := hrest_notz e₂ he₂ h02.symm
  have hx3z : otherEnd tail head v e₃ ≠ z₀ := hrest_notz e₃ he₃ h03.symm
  have hinc₀ : tail e₀ = v ∨ head e₀ = v := (Finset.mem_filter.mp he₀).2
  have hinc₁ : tail e₁ = v ∨ head e₁ = v := (Finset.mem_filter.mp he₁).2
  have hinc₂ : tail e₂ = v ∨ head e₂ = v := (Finset.mem_filter.mp he₂).2
  have hinc₃ : tail e₃ = v ∨ head e₃ = v := (Finset.mem_filter.mp he₃).2
  apply hno
  have hV' := deg4_delete_valid tail head β z₀ dir₀ hV hV4 hih hno v hvz hdv hbv
    Inc rfl e₀ e₁ e₂ e₃ he₀ he₁ he₂ he₃ hinc₀ hinc₁ hinc₂ hinc₃ h01 h02 h03 h12 h13 h23 hInc_eq hx1z hx2z hx3z
  have hcardV' : Fintype.card {w : V // w ≠ v} < Fintype.card V := by
    rw [Fintype.card_subtype]
    have hf : Finset.univ.filter (fun w : V => w ≠ v) = Finset.univ.erase v := by ext w; simp
    rw [hf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨dir', hdir'⟩ := hih _ _ _ _ _ _ _ hV' (Or.inl hcardV')
  exact deg4_delete_reconstruct tail head β z₀ dir₀ hV.loopless v hvz hbv
    Inc rfl e₀ e₁ e₂ e₃ he₀ he₁ he₂ he₃ hinc₀ hinc₁ hinc₂ hinc₃ h01 h02 h03 h12 h13 h23 hInc_eq hx1z hx2z hx3z dir' hdir'

private lemma claim4_same_sign {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool)
    (hV : ValidInst V E tail head β z₀ dir₀) (hV4 : 4 ≤ Fintype.card V)
    (hih : IH (Fintype.card V) (intEdges tail head z₀) (deg tail head {z₀}))
    (hno : ¬ ∃ dir : E → Bool, Extends tail head β z₀ dir₀ dir) :
    (∀ v : V, v ≠ z₀ → tau (deg tail head {v}) (β v) = 1 ∨ tau (deg tail head {v}) (β v) = 2) ∨
    (∀ v : V, v ≠ z₀ → tau (deg tail head {v}) (β v) = -1 ∨ tau (deg tail head {v}) (β v) = -2) := by
  classical
  have htight := fun v hv => claim2_all_tight tail head β z₀ dir₀ hV hV4 hih hno v hv
  have hne0 := fun v hv => claim3_no_tau_zero tail head β z₀ dir₀ hV hV4 hih hno v hv
  -- No interior edge e₀ can go from a {1, 2, 3} vertex to a {-2, -1, 3} vertex
  have hno_del : ∀ (e₀ : E) (b₀ : Bool),
      tail e₀ ≠ z₀ → head e₀ ≠ z₀ →
      let u := outEnd tail head (fun _ => b₀) e₀
      let w := inEnd tail head (fun _ => b₀) e₀
      (tau (deg tail head {u}) (β u) = 1 ∨ tau (deg tail head {u}) (β u) = 2 ∨ tau (deg tail head {u}) (β u) = 3) →
      (tau (deg tail head {w}) (β w) = -2 ∨ tau (deg tail head {w}) (β w) = -1 ∨ tau (deg tail head {w}) (β w) = 3) →
      False := by
    intro e₀ b₀ htz hhz u w hu_good hw_good
    apply hno
    refine delete_one_edge_lift tail head β z₀ dir₀ hV e₀ b₀ (fun h => by
      rcases h with h | h <;> [exact absurd h htz; exact absurd h hhz]) hih (Or.inl ⟨htz, hhz⟩) ?_
    intro A hAne hzA hcA
    dsimp only
    by_cases hm : e₀ ∈ cut tail head A
    · rw [if_pos hm]
      have hpos : 1 ≤ deg tail head A := Finset.card_pos.mpr ⟨e₀, hm⟩
      have hsep : (u ∈ A ∧ w ∉ A) ∨ (w ∈ A ∧ u ∉ A) := by
        dsimp [u, w, outEnd, inEnd]
        rcases (Finset.mem_filter.mp hm).2 with ⟨htA, hhA⟩ | ⟨htA, hhA⟩ <;> split_ifs <;> tauto
      by_cases hA1 : A.card = 1
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA1
        have hxz : x ≠ z₀ := fun h => hzA (by simp [h])
        have hdx := htight x hxz
        simp only [bsum, Finset.sum_singleton]
        rcases hsep with ⟨huA, hwA⟩ | ⟨hwA, huA⟩
        · have hxu : u = x := Finset.mem_singleton.mp huA
          have h1 : (outEnd tail head (fun _ => b₀) e₀ ∈ ({x} : Finset V) ∧
              inEnd tail head (fun _ => b₀) e₀ ∉ ({x} : Finset V)) := ⟨huA, hwA⟩
          have h2 : ¬ (inEnd tail head (fun _ => b₀) e₀ ∈ ({x} : Finset V) ∧
              outEnd tail head (fun _ => b₀) e₀ ∉ ({x} : Finset V)) := fun h => h.2 huA
          rw [if_pos h1, if_neg h2, add_zero]
          have hg := tauAbs_sub_one_good (deg tail head {x}) (β x) hpos (hxu ▸ hu_good)
          omega
        · have hxw : w = x := Finset.mem_singleton.mp hwA
          have h1 : ¬ (outEnd tail head (fun _ => b₀) e₀ ∈ ({x} : Finset V) ∧
              inEnd tail head (fun _ => b₀) e₀ ∉ ({x} : Finset V)) := fun h => h.2 hwA
          have h2 : (inEnd tail head (fun _ => b₀) e₀ ∈ ({x} : Finset V) ∧
              outEnd tail head (fun _ => b₀) e₀ ∉ ({x} : Finset V)) := ⟨hwA, huA⟩
          rw [if_neg h1, if_pos h2, sub_zero]
          have hg := tauAbs_add_one_good (deg tail head {x}) (β x) hpos (hxw ▸ hw_good)
          omega
      · have hA2 : 2 ≤ A.card := by have := Finset.card_pos.mpr hAne; omega
        have hbig := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno A hA2 hzA hcA
        rcases hsep with ⟨huA, hwA⟩ | ⟨hwA, huA⟩
        · have hnot : ¬ (w ∈ A ∧ u ∉ A) := fun h => h.2 huA
          rw [if_pos ⟨huA, hwA⟩, if_neg hnot, add_zero]
          have hst := (tauAbs_step_sub_one (deg tail head A) (bsum β A) hpos).2
          omega
        · have hnot : ¬ (u ∈ A ∧ w ∉ A) := fun h => h.2 hwA
          rw [if_neg hnot, if_pos ⟨hwA, huA⟩, sub_zero]
          have hst := (tauAbs_step_add_one (deg tail head A) (bsum β A) hpos).2
          omega
    · rw [if_neg hm, Nat.sub_zero]
      have hsame : ¬ (u ∈ A ∧ w ∉ A) ∧ ¬ (w ∈ A ∧ u ∉ A) := by
        dsimp [u, w, outEnd, inEnd]
        constructor <;> intro h <;> apply hm <;>
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩ <;>
          split_ifs at h <;> tauto
      rw [if_neg hsame.1, if_neg hsame.2, sub_zero, add_zero]
      exact hV.cut_cond A hAne hzA hcA
  -- Deduce no v ≠ z₀ has tau = 3
  have hne3 : ∀ v : V, v ≠ z₀ → tau (deg tail head {v}) (β v) ≠ 3 := by
    intro v hvz ht3
    have hdv : deg tail head {v} = 7 := by
      have ht := htight v hvz
      have ha : tauAbs (deg tail head {v}) (β v) = 3 := by dsimp [tauAbs]; rw [ht3]; rfl
      omega
    -- v must have an interior edge (since ebtw {z₀} {v} ≤ 3 by Claim 1 on V \ {z₀, v})
    have he_ex : ∃ e : E, (tail e = v ∨ head e = v) ∧ otherEnd tail head v e ≠ z₀ := by
      by_contra hallz
      push_neg at hallz
      have heqv : ebtw tail head {z₀} {v} = 7 := by
        rw [← hdv, ebtw_singletons, deg_singleton_eq_inc tail head hV.loopless v]
        congr 1; ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, hh⟩ | ⟨ht, _⟩) <;> [exact Or.inr hh; exact Or.inl ht]
        · intro hinc; have hz := hallz e hinc
          rcases (otherEnd_spec tail head hV.loopless hinc).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
          · exact Or.inr ⟨ht, hh.trans hz⟩
          · exact Or.inl ⟨ht.trans hz, hh⟩
      have hdisj : Disjoint ({z₀} : Finset V) {v} := Finset.disjoint_singleton.mpr hvz.symm
      let B : Finset V := Finset.univ \ (({z₀} : Finset V) ∪ {v})
      have hB_card : 2 ≤ B.card := by
        dsimp only [B]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_union_of_disjoint hdisj]; simp; omega
      have hBc_card : 2 ≤ (Finset.univ \ B).card := by
        have : Finset.univ \ B = ({z₀} : Finset V) ∪ {v} := by ext x; simp [B]
        rw [this, Finset.card_union_of_disjoint hdisj]; simp
      have hB_big := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno B hB_card (by simp [B]) hBc_card
      have hdB : deg tail head B + 2 * ebtw tail head {z₀} {v} = deg tail head {z₀} + 7 := by
        dsimp only [B]; rw [deg_compl, ← hdv]; exact deg_disjoint_union tail head hdisj
      have hdz := hV.root_deg
      have htle := tauAbs_le_three (deg tail head {z₀}) (β z₀)
      omega
    rcases he_ex with ⟨e, hinc, hxz⟩
    let w := otherEnd tail head v e
    have hsp := otherEnd_spec tail head hV.loopless hinc
    have htz : tail e ≠ z₀ := by rcases hsp.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> simp [ht, hh, hvz, w, hxz]
    have hhz : head e ≠ z₀ := by rcases hsp.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> simp [ht, hh, hvz, w, hxz]
    have htr := tau_range (deg tail head {w}) (β w)
    have hwn0 := hne0 w hxz
    have hwc : (tau (deg tail head {w}) (β w) = -2 ∨ tau (deg tail head {w}) (β w) = -1 ∨ tau (deg tail head {w}) (β w) = 3) ∨
        (tau (deg tail head {w}) (β w) = 1 ∨ tau (deg tail head {w}) (β w) = 2) := by omega
    rcases hwc with hw_neg | hw_pos
    · rcases hsp.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
      · exact hno_del e true htz hhz (by simp [outEnd, ht, ht3]) (by simp [inEnd, hh, w, hw_neg])
      · exact hno_del e false htz hhz (by simp [outEnd, hh, ht3]) (by simp [inEnd, ht, w, hw_neg])
    · rcases hsp.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
      · exact hno_del e false htz hhz (by simp [outEnd, hh, w]; tauto) (by simp [inEnd, ht, ht3])
      · exact hno_del e true htz hhz (by simp [outEnd, ht, w]; tauto) (by simp [inEnd, hh, ht3])
  -- Partition V \ {z₀} into P (tau in {1, 2}) and Q (tau in {-2, -1})
  let P : Finset V := (Finset.univ.erase z₀).filter (fun v => tau (deg tail head {v}) (β v) = 1 ∨ tau (deg tail head {v}) (β v) = 2)
  let Q : Finset V := (Finset.univ.erase z₀).filter (fun v => tau (deg tail head {v}) (β v) = -1 ∨ tau (deg tail head {v}) (β v) = -2)
  have hPQ_disj : Disjoint P Q := by
    rw [Finset.disjoint_left]; intro v hvP hvQ
    have h1 := (Finset.mem_filter.mp hvP).2
    have h2 := (Finset.mem_filter.mp hvQ).2
    omega
  have hPQ_union : P ∪ Q = Finset.univ \ {z₀} := by
    ext v
    simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true, true_and, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (⟨hvz, _⟩ | ⟨hvz, _⟩) <;> exact hvz
    · intro hvz
      have hr := tau_range (deg tail head {v}) (β v)
      have h0 := hne0 v hvz
      have h3 := hne3 v hvz
      have hor : (tau (deg tail head {v}) (β v) = 1 ∨ tau (deg tail head {v}) (β v) = 2) ∨
          (tau (deg tail head {v}) (β v) = -1 ∨ tau (deg tail head {v}) (β v) = -2) := by omega
      rcases hor with hp | hq
      · exact Or.inl ⟨hvz, hp⟩
      · exact Or.inr ⟨hvz, hq⟩
  have hno_PQ : ebtw tail head P Q = 0 := by
    dsimp [ebtw]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e _ h
    rcases h with ⟨htP, hhQ⟩ | ⟨htQ, hhP⟩
    · have htz : tail e ≠ z₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp htP).1).1
      have hhz : head e ≠ z₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hhQ).1).1
      have hp := (Finset.mem_filter.mp htP).2
      have hq := (Finset.mem_filter.mp hhQ).2
      exact hno_del e true htz hhz (by dsimp [outEnd]; tauto) (by dsimp [inEnd]; tauto)
    · have htz : tail e ≠ z₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp htQ).1).1
      have hhz : head e ≠ z₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hhP).1).1
      have hp := (Finset.mem_filter.mp hhP).2
      have hq := (Finset.mem_filter.mp htQ).2
      exact hno_del e false htz hhz (by dsimp [outEnd]; tauto) (by dsimp [inEnd]; tauto)
  by_cases hQ0 : Q = ∅
  · left; intro v hvz
    have hm : v ∈ P ∪ Q := by rw [hPQ_union]; simp [hvz]
    rw [hQ0, Finset.union_empty] at hm
    exact (Finset.mem_filter.mp hm).2
  · by_cases hP0 : P = ∅
    · right; intro v hvz
      have hm : v ∈ P ∪ Q := by rw [hPQ_union]; simp [hvz]
      rw [hP0, Finset.empty_union] at hm
      exact (Finset.mem_filter.mp hm).2
    · exfalso
      have hPne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hP0
      have hQne : Q.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQ0
      have hdeg_ge5 : ∀ X : Finset V, X.Nonempty → z₀ ∉ X → 2 ≤ (Finset.univ \ X).card →
          5 ≤ deg tail head X := by
        intro X hXne hzX hcX
        by_cases h1 : X.card = 1
        · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
          have hxz : x ≠ z₀ := fun h => hzX (by simp [h])
          have ht := htight x hxz
          have h0 := hne0 x hxz
          have ha : 1 ≤ tauAbs (deg tail head {x}) (β x) := by dsimp [tauAbs]; omega
          omega
        · have h2 : 2 ≤ X.card := by have := Finset.card_pos.mpr hXne; omega
          have hb := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno X h2 hzX hcX
          omega
      have hzP : z₀ ∉ P := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      have hzQ : z₀ ∉ Q := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      have hcP : 2 ≤ (Finset.univ \ P).card := by
        obtain ⟨q, hq⟩ := hQne
        have hqz : q ≠ z₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).1
        have hsub : ({z₀, q} : Finset V) ⊆ Finset.univ \ P := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzP⟩
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_right.mp hPQ_disj hq⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hqz.symm] at hc; exact hc
      have hcQ : 2 ≤ (Finset.univ \ Q).card := by
        obtain ⟨p, hp⟩ := hPne
        have hpz : p ≠ z₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).1
        have hsub : ({z₀, p} : Finset V) ⊆ Finset.univ \ Q := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzQ⟩
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hPQ_disj hp⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hpz.symm] at hc; exact hc
      have hdP := hdeg_ge5 P hPne hzP hcP
      have hdQ := hdeg_ge5 Q hQne hzQ hcQ
      have hdu := deg_disjoint_union tail head hPQ_disj
      rw [hPQ_union, deg_compl, hno_PQ] at hdu
      have hdz := hV.root_deg
      have htle := tauAbs_le_three (deg tail head {z₀}) (β z₀)
      omega

private lemma neg_inst_valid {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool)
    (hV : ValidInst V E tail head β z₀ dir₀) :
    ValidInst V E tail head (fun v => -β v) z₀ (fun e => !(dir₀ e)) := by
  refine ⟨hV.loopless, hV.card_ge3, ?_, ?_, ?_, ?_⟩
  · simp [Finset.sum_neg_distrib, hV.sum_beta]
  · rw [tauAbs_neg]; exact hV.root_deg
  · rw [netOut_rev, hV.root_net]
  · intro A hAne hzA hcA
    have hb : bsum (fun v => -β v) A = -bsum β A := by dsimp [bsum]; rw [Finset.sum_neg_distrib]
    rw [hb, tauAbs_neg]
    exact hV.cut_cond A hAne hzA hcA

private lemma claim5_z0_all_out {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool)
    (hV : ValidInst V E tail head β z₀ dir₀) (hV4 : 4 ≤ Fintype.card V)
    (hih : IH (Fintype.card V) (intEdges tail head z₀) (deg tail head {z₀}))
    (hno : ¬ ∃ dir : E → Bool, Extends tail head β z₀ dir₀ dir)
    (hpos : ∀ v : V, v ≠ z₀ → tau (deg tail head {v}) (β v) = 1 ∨ tau (deg tail head {v}) (β v) = 2) :
    (∀ e : E, (tail e = z₀ ∨ head e = z₀) → outEnd tail head dir₀ e = z₀) ∧
    β z₀ = (deg tail head {z₀} : ZMod 3) ∧
    1 ≤ deg tail head {z₀} ∧ deg tail head {z₀} ≤ 5 := by
  classical
  have htight := fun v hv => claim2_all_tight tail head β z₀ dir₀ hV hV4 hih hno v hv
  have hall_out : ∀ e : E, (tail e = z₀ ∨ head e = z₀) → outEnd tail head dir₀ e = z₀ := by
    intro e₀ he₀
    by_contra hnot
    have hin_z : inEnd tail head dir₀ e₀ = z₀ := by
      dsimp [outEnd, inEnd] at hnot ⊢
      split_ifs at hnot ⊢
      · exact he₀.resolve_left hnot
      · exact he₀.resolve_right hnot
    let u := outEnd tail head dir₀ e₀
    have huz : u ≠ z₀ := hnot
    apply hno
    refine delete_one_edge_lift tail head β z₀ dir₀ hV e₀ (dir₀ e₀) (fun _ => rfl) hih (Or.inr he₀) ?_
    intro A hAne hzA hcA
    dsimp only
    have hu_eq : outEnd tail head (fun _ => dir₀ e₀) e₀ = u := by dsimp [u, outEnd]
    have hw_eq : inEnd tail head (fun _ => dir₀ e₀) e₀ = z₀ := by simpa [inEnd] using hin_z
    rw [hu_eq, hw_eq]
    by_cases hm : e₀ ∈ cut tail head A
    · rw [if_pos hm]
      have hposA : 1 ≤ deg tail head A := Finset.card_pos.mpr ⟨e₀, hm⟩
      have huA : u ∈ A := by
        have hs : (tail e₀ = u ∧ head e₀ = z₀) ∨ (tail e₀ = z₀ ∧ head e₀ = u) := by
          dsimp [u, outEnd, inEnd] at hin_z ⊢
          by_cases hd : dir₀ e₀ = true
          · rw [if_pos hd] at hin_z ⊢; exact Or.inl ⟨rfl, hin_z⟩
          · rw [if_neg hd] at hin_z ⊢; exact Or.inr ⟨hin_z, rfl⟩
        rcases (Finset.mem_filter.mp hm).2 with ⟨htA, hhA⟩ | ⟨htA, hhA⟩ <;>
          rcases hs with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · exact ht ▸ htA
        · exact absurd (ht ▸ htA) hzA
        · exact absurd (hh ▸ hhA) hzA
        · exact hh ▸ hhA
      rw [if_pos ⟨huA, hzA⟩, if_neg (by simp [hzA]), add_zero]
      by_cases hA1 : A.card = 1
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA1
        have hxu : u = x := Finset.mem_singleton.mp huA
        simp only [bsum, Finset.sum_singleton]
        have ht := htight x (hxu ▸ huz)
        have hp := hpos x (hxu ▸ huz)
        have hg := tauAbs_sub_one_good (deg tail head {x}) (β x) hposA (hp.elim Or.inl (fun h => Or.inr (Or.inl h)))
        omega
      · have hA2 : 2 ≤ A.card := by have := Finset.card_pos.mpr hAne; omega
        have hbig := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno A hA2 hzA hcA
        have hst := (tauAbs_step_sub_one (deg tail head A) (bsum β A) hposA).2
        omega
    · rw [if_neg hm, Nat.sub_zero]
      have hu_notA : u ∉ A := by
        intro huA
        apply hm
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp [u, outEnd, inEnd] at hin_z huA
        by_cases hd : dir₀ e₀ = true
        · rw [if_pos hd] at hin_z huA; exact Or.inl ⟨huA, hin_z.symm ▸ hzA⟩
        · rw [if_neg hd] at hin_z huA; exact Or.inr ⟨hin_z.symm ▸ hzA, huA⟩
      rw [if_neg (by simp [hu_notA]), if_neg (by simp [hzA]), sub_zero, add_zero]
      exact hV.cut_cond A hAne hzA hcA
  have hbz : β z₀ = (deg tail head {z₀} : ZMod 3) := by
    rw [← hV.root_net, deg_singleton_eq_inc tail head hV.loopless z₀]
    dsimp [netOut]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hinc : tail e = z₀ ∨ head e = z₀
    · have ho := hall_out e hinc
      have hi : inEnd tail head dir₀ e ≠ z₀ := by
        dsimp [outEnd, inEnd] at ho ⊢
        split_ifs at ho ⊢
        · exact fun h => hV.loopless e (ho.trans h.symm)
        · exact fun h => hV.loopless e (h.trans ho.symm)
      simp [hinc, ho, hi]
    · have ho : outEnd tail head dir₀ e ≠ z₀ := by
        dsimp [outEnd]; split_ifs <;> intro h <;> exact hinc (by simp [h])
      have hi : inEnd tail head dir₀ e ≠ z₀ := by
        dsimp [inEnd]; split_ifs <;> intro h <;> exact hinc (by simp [h])
      simp [hinc, ho, hi]
  have hdz_pos := claim_deg_z0_pos tail head β z₀ dir₀ hV hV4 hih hno
  have hdz_le5 : deg tail head {z₀} ≤ 5 := by
    have hdz := hV.root_deg
    rw [hbz] at hdz
    have h6 : ∀ d : ℕ, 6 ≤ d → ¬ (d ≤ 4 + tauAbs d (d : ZMod 3)) := by
      intro d hd hle
      have hta := tauAbs_le_three d (d : ZMod 3)
      have hd67 : d = 6 ∨ d = 7 := by omega
      rcases hd67 with rfl | rfl
      · have h0 : tauAbs 6 ((6 : ℕ) : ZMod 3) = 0 := by decide
        omega
      · have h1 : tauAbs 7 ((7 : ℕ) : ZMod 3) = 1 := by decide
        omega
    by_contra hgt
    exact h6 (deg tail head {z₀}) (by omega) hdz
  exact ⟨hall_out, hbz, hdz_pos, hdz_le5⟩

/- Section 4b: Submodularity equalities, Theorem A, Theorem B, and Theorem C -/

private lemma deg_inter_union_eq {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (A B : Finset V) :
    deg tail head (A ∩ B) + deg tail head (A ∪ B) + 2 * ebtw tail head (A \ B) (B \ A) =
      deg tail head A + deg tail head B := by
  classical
  dsimp [deg, cut, ebtw]
  simp only [Finset.card_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases htA : tail e ∈ A <;> by_cases htB : tail e ∈ B <;>
    by_cases hhA : head e ∈ A <;> by_cases hhB : head e ∈ B <;>
    simp [htA, htB, hhA, hhB]

private lemma deg_sdiff_eq {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (A B : Finset V) :
    deg tail head (A \ B) + deg tail head (B \ A) +
      2 * ebtw tail head (A ∩ B) (Finset.univ \ (A ∪ B)) =
      deg tail head A + deg tail head B := by
  classical
  dsimp [deg, cut, ebtw]
  simp only [Finset.card_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases htA : tail e ∈ A <;> by_cases htB : tail e ∈ B <;>
    by_cases hhA : head e ∈ A <;> by_cases hhB : head e ∈ B <;>
    simp [htA, htB, hhA, hhB]

private lemma pos_deg_beta_of_tight {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (β : V → ZMod 3) (v : V)
    (htight : deg tail head {v} = 4 + tauAbs (deg tail head {v}) (β v))
    (hpos : tau (deg tail head {v}) (β v) = 1 ∨ tau (deg tail head {v}) (β v) = 2) :
    (deg tail head {v} = 5 ∧ β v = 1) ∨ (deg tail head {v} = 6 ∧ β v = 2) := by
  have hcast := tau_cast_zmod3 (deg tail head {v}) (β v)
  rcases hpos with h1 | h2
  · left
    have ha : tauAbs (deg tail head {v}) (β v) = 1 := by dsimp [tauAbs]; rw [h1]; rfl
    rw [h1] at hcast
    exact ⟨by omega, by simpa using hcast.symm⟩
  · right
    have ha : tauAbs (deg tail head {v}) (β v) = 2 := by dsimp [tauAbs]; rw [h2]; rfl
    rw [h2] at hcast
    exact ⟨by omega, by simpa using hcast.symm⟩

private lemma claim5_ebtw_bounds {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool)
    (hV : ValidInst V E tail head β z₀ dir₀) (hV4 : 4 ≤ Fintype.card V)
    (hih : IH (Fintype.card V) (intEdges tail head z₀) (deg tail head {z₀}))
    (hno : ¬ ∃ dir : E → Bool, Extends tail head β z₀ dir₀ dir)
    (hpos : ∀ v : V, v ≠ z₀ → tau (deg tail head {v}) (β v) = 1 ∨ tau (deg tail head {v}) (β v) = 2) :
    3 ≤ deg tail head {z₀} ∧ deg tail head {z₀} ≤ 5 ∧
    (∀ v : V, v ≠ z₀ → 1 ≤ ebtw tail head {z₀} {v} →
      ebtw tail head {z₀} {v} ≤ 2 ∧
      (deg tail head {v} = 5 → ebtw tail head {z₀} {v} = 2 → deg tail head {z₀} = 5) ∧
      (deg tail head {z₀} = 3 → deg tail head {v} = 6 ∧ ebtw tail head {z₀} {v} = 1)) := by
  classical
  have ⟨_, hbz, hdz_pos, hdz_le5⟩ := claim5_z0_all_out tail head β z₀ dir₀ hV hV4 hih hno hpos
  have hbound : ∀ v : V, v ≠ z₀ → 1 ≤ ebtw tail head {z₀} {v} →
      3 ≤ deg tail head {z₀} ∧ ebtw tail head {z₀} {v} ≤ 2 ∧
      (deg tail head {v} = 5 → ebtw tail head {z₀} {v} = 2 → deg tail head {z₀} = 5) ∧
      (deg tail head {z₀} = 3 → deg tail head {v} = 6 ∧ ebtw tail head {z₀} {v} = 1) := by
    intro v hvz heb1
    have hdisj : Disjoint ({z₀} : Finset V) {v} := Finset.disjoint_singleton.mpr hvz.symm
    let B : Finset V := Finset.univ \ (({z₀} : Finset V) ∪ {v})
    have hB_card : 2 ≤ B.card := by
      dsimp only [B]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_union_of_disjoint hdisj]
      simp; omega
    have hBc_card : 2 ≤ (Finset.univ \ B).card := by
      have : Finset.univ \ B = ({z₀} : Finset V) ∪ {v} := by ext x; simp [B]
      rw [this, Finset.card_union_of_disjoint hdisj]; simp
    have hB_big := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno B hB_card (by simp [B]) hBc_card
    have hdB : deg tail head B + 2 * ebtw tail head {z₀} {v} =
        deg tail head {z₀} + deg tail head {v} := by
      dsimp only [B]; rw [deg_compl]; exact deg_disjoint_union tail head hdisj
    have hbB : bsum β B = -(β z₀ + β v) := by
      dsimp only [B]; rw [bsum_compl β hV.sum_beta, bsum_disjoint_union β hdisj]
      simp [bsum]
    have hdv_db := pos_deg_beta_of_tight tail head β v
      (claim2_all_tight tail head β z₀ dir₀ hV hV4 hih hno v hvz) (hpos v hvz)
    have hcases : deg tail head {z₀} = 1 ∨ deg tail head {z₀} = 2 ∨
        deg tail head {z₀} = 3 ∨ deg tail head {z₀} = 4 ∨ deg tail head {z₀} = 5 := by omega
    rcases hdv_db with ⟨hdv5, hbv1⟩ | ⟨hdv6, hbv2⟩ <;>
    rcases hcases with hdz1 | hdz2 | hdz3 | hdz4 | hdz5
    · exfalso; omega
    · exfalso; omega
    · exfalso
      have he1 : ebtw tail head {z₀} {v} = 1 := by omega
      have h6 : deg tail head B = 6 := by omega
      have hb : bsum β B = 2 := by rw [hbB, hbz, hdz3, hbv1]; decide
      have hta : tauAbs (deg tail head B) (bsum β B) = 2 := by rw [h6, hb]; decide
      omega
    · have he1 : ebtw tail head {z₀} {v} = 1 := by omega
      exact ⟨by omega, by omega, fun _ h => by omega, fun h => by omega⟩
    · have he12 : ebtw tail head {z₀} {v} ≤ 2 := by omega
      exact ⟨by omega, he12, fun _ _ => hdz5, fun h => by omega⟩
    · exfalso; omega
    · exfalso
      have he1 : ebtw tail head {z₀} {v} = 1 := by omega
      have h6 : deg tail head B = 6 := by omega
      have hb : bsum β B = 2 := by rw [hbB, hbz, hdz2, hbv2]; decide
      have hta : tauAbs (deg tail head B) (bsum β B) = 2 := by rw [h6, hb]; decide
      omega
    · have he1 : ebtw tail head {z₀} {v} = 1 := by omega
      exact ⟨by omega, by omega, fun h _ => by omega, fun _ => ⟨hdv6, he1⟩⟩
    · have he12 : ebtw tail head {z₀} {v} ≤ 2 := by omega
      exact ⟨by omega, he12, fun h _ => by omega, fun h => by omega⟩
    · have he12 : ebtw tail head {z₀} {v} ≤ 2 := by omega
      exact ⟨by omega, he12, fun h _ => by omega, fun h => by omega⟩
  -- Pick some neighbor v of z₀ using 1 ≤ deg {z₀}
  have hex_nb : ∃ v : V, v ≠ z₀ ∧ 1 ≤ ebtw tail head {z₀} {v} := by
    have hpos_cut : 0 < (cut tail head {z₀}).card := by dsimp [deg] at hdz_pos; omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos_cut
    have hinc : tail e = z₀ ∨ head e = z₀ := by
      simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at he
      tauto
    refine ⟨otherEnd tail head z₀ e, (otherEnd_spec tail head hV.loopless hinc).1, ?_⟩
    rw [ebtw_singletons]
    refine Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rcases (otherEnd_spec tail head hV.loopless hinc).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · exact Or.inl ⟨ht, hh⟩
    · exact Or.inr ⟨ht, hh⟩
  rcases hex_nb with ⟨v₀, hv₀z, hv₀e⟩
  exact ⟨(hbound v₀ hv₀z hv₀e).1, hdz_le5, fun v hvz heb => (hbound v hvz heb).2⟩

private lemma opX_delete_valid {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool)
    (hV : ValidInst V E tail head β z₀ dir₀) (hV4 : 4 ≤ Fintype.card V)
    (hall_out : ∀ e : E, tail e = z₀ ∨ head e = z₀ → outEnd tail head dir₀ e = z₀)
    (u : V) (huz : u ≠ z₀) (hdu : deg tail head {u} = 5) (hbu : β u = 1)
    (Inc : Finset E) (hInc_def : Inc = Finset.univ.filter (fun e => tail e = u ∨ head e = u))
    (e₀ e₁ e₂ e₃ e₄ : E)
    (he₀ : e₀ ∈ Inc) (he₁ : e₁ ∈ Inc) (he₂ : e₂ ∈ Inc) (he₃ : e₃ ∈ Inc) (he₄ : e₄ ∈ Inc)
    (hinc₀ : tail e₀ = u ∨ head e₀ = u) (hinc₁ : tail e₁ = u ∨ head e₁ = u)
    (hinc₂ : tail e₂ = u ∨ head e₂ = u) (hinc₃ : tail e₃ = u ∨ head e₃ = u)
    (hinc₄ : tail e₄ = u ∨ head e₄ = u)
    (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h03 : e₀ ≠ e₃) (h04 : e₀ ≠ e₄)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄)
    (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄)
    (hInc_eq : ∀ e : E, e ∈ Inc ↔ e = e₀ ∨ e = e₁ ∨ e = e₂ ∨ e = e₃ ∨ e = e₄)
    (hy0z : otherEnd tail head u e₀ = z₀)
    (hy1z : otherEnd tail head u e₁ ≠ z₀)
    (hy2z : otherEnd tail head u e₂ ≠ z₀)
    (hy4z : otherEnd tail head u e₄ ≠ z₀)
    (hroot_ok :
      let dz' := deg tail head {z₀} + 1 - if otherEnd tail head u e₃ = z₀ then 1 else 0
      let bz' := β z₀ - if otherEnd tail head u e₃ = z₀ then 1 else 0
      dz' ≤ 4 + tauAbs dz' bz')
    (hcut_ok : ∀ A : Finset V, A.Nonempty → z₀ ∉ A → u ∉ A → 2 ≤ (Finset.univ \ (A ∪ {u})).card →
      let b := (if otherEnd tail head u e₃ ∈ A then 1 else 0) +
               (if otherEnd tail head u e₄ ∈ A then 1 else 0)
      4 + tauAbs (deg tail head A - b) (bsum β A - (b : ZMod 3)) ≤ deg tail head A - b) :
    let y₁ := otherEnd tail head u e₁
    let y₂ := otherEnd tail head u e₂
    let y₃ := otherEnd tail head u e₃
    let y₄ := otherEnd tail head u e₄
    let V' := {w : V // w ≠ u}
    let E' := {e : E // e ∉ Inc} ⊕ Bool
    let hnot_u : ∀ e : {e : E // e ∉ Inc}, tail e.1 ≠ u ∧ head e.1 ≠ u := fun ⟨e, he⟩ => by
      have h : ¬(tail e = u ∨ head e = u) := fun h => he (hInc_def ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact ⟨fun ht => h (Or.inl ht), fun hh => h (Or.inr hh)⟩
    let hy₁ := otherEnd_spec tail head hV.loopless hinc₁
    let hy₂ := otherEnd_spec tail head hV.loopless hinc₂
    let z' : V' := ⟨z₀, huz.symm⟩
    let tail' : E' → V' := fun e => match e with
      | Sum.inl e => ⟨tail e.1, (hnot_u e).1⟩
      | Sum.inr true => ⟨y₁, hy₁.1⟩
      | Sum.inr false => ⟨y₂, hy₂.1⟩
    let head' : E' → V' := fun e => match e with
      | Sum.inl e => ⟨head e.1, (hnot_u e).2⟩
      | Sum.inr true => z'
      | Sum.inr false => z'
    let β' : V' → ZMod 3 := fun w =>
      β w.1 - (if w.1 = y₃ then 1 else 0) - (if w.1 = y₄ then 1 else 0)
    let dir'₀ : E' → Bool := fun e => match e with
      | Sum.inl e => dir₀ e.1
      | Sum.inr _ => true
    ValidInst V' E' tail' head' β' z' dir'₀ := by
  classical
  intro y₁ y₂ y₃ y₄ V' E' hnot_u hy₁ hy₂ z' tail' head' β' dir'₀
  have hy₀ := otherEnd_spec tail head hV.loopless hinc₀
  have hy₃ := otherEnd_spec tail head hV.loopless hinc₃
  have hy₄ := otherEnd_spec tail head hV.loopless hinc₄
  have hcardV' : Fintype.card V' = Fintype.card V - 1 := by
    dsimp [V']; rw [Fintype.card_subtype]
    have hf : Finset.univ.filter (fun w : V => w ≠ u) = Finset.univ.erase u := by ext w; simp
    rw [hf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hInc5 : Inc = insert e₀ (insert e₁ (insert e₂ (insert e₃ {e₄}))) := by
    ext e; simp only [hInc_eq, Finset.mem_insert, Finset.mem_singleton]
  have hdeg' : ∀ A' : Finset V',
      deg tail' head' A' =
        (Finset.univ.filter (fun e : {e : E // e ∉ Inc} =>
          e.1 ∈ cut tail head (A'.map ⟨Subtype.val, Subtype.val_injective⟩))).card +
        (if (y₁ ∈ A'.map ⟨Subtype.val, Subtype.val_injective⟩ ∧ z₀ ∉ A'.map ⟨Subtype.val, Subtype.val_injective⟩) ∨
            (y₁ ∉ A'.map ⟨Subtype.val, Subtype.val_injective⟩ ∧ z₀ ∈ A'.map ⟨Subtype.val, Subtype.val_injective⟩) then 1 else 0) +
        (if (y₂ ∈ A'.map ⟨Subtype.val, Subtype.val_injective⟩ ∧ z₀ ∉ A'.map ⟨Subtype.val, Subtype.val_injective⟩) ∨
            (y₂ ∉ A'.map ⟨Subtype.val, Subtype.val_injective⟩ ∧ z₀ ∈ A'.map ⟨Subtype.val, Subtype.val_injective⟩) then 1 else 0) := by
    intro A'
    dsimp only [deg, cut]
    rw [card_filter_sum]
    set A : Finset V := A'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hm_iff : ∀ (w : V) (hw : w ≠ u), (⟨w, hw⟩ : V') ∈ A' ↔ w ∈ A := fun w hw => by
      simp only [A, Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun h => ⟨⟨w, hw⟩, h, rfl⟩, fun ⟨a, ha, he⟩ => by convert ha using 1; exact Subtype.ext he.symm⟩
    have hL : (Finset.univ.filter (fun a : {e : E // e ∉ Inc} =>
        (tail' (Sum.inl a) ∈ A' ∧ head' (Sum.inl a) ∉ A') ∨
        (tail' (Sum.inl a) ∉ A' ∧ head' (Sum.inl a) ∈ A'))).card =
        (Finset.univ.filter (fun e : {e : E // e ∉ Inc} => e.1 ∈ cut tail head A)).card := by
      congr 1; ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, tail', head', cut, hm_iff]
    have hR : (Finset.univ.filter (fun b : Bool =>
        (tail' (Sum.inr b) ∈ A' ∧ head' (Sum.inr b) ∉ A') ∨
        (tail' (Sum.inr b) ∉ A' ∧ head' (Sum.inr b) ∈ A'))).card =
        (if (y₁ ∈ A ∧ z₀ ∉ A) ∨ (y₁ ∉ A ∧ z₀ ∈ A) then 1 else 0) +
        (if (y₂ ∈ A ∧ z₀ ∉ A) ∨ (y₂ ∉ A ∧ z₀ ∈ A) then 1 else 0) := by
      rw [Finset.card_filter]
      have hbool : (Finset.univ : Finset Bool) = {true, false} := rfl
      rw [hbool, Finset.sum_pair (by decide)]
      dsimp only [tail', head', z']
      simp only [hm_iff]
    rw [hL, hR, ← add_assoc]; congr 2
  have hdeg_old : ∀ A : Finset V, u ∉ A →
      deg tail head A =
        (Finset.univ.filter (fun e : {e : E // e ∉ Inc} => e.1 ∈ cut tail head A)).card +
        (if z₀ ∈ A then 1 else 0) + (if y₁ ∈ A then 1 else 0) +
        (if y₂ ∈ A then 1 else 0) + (if y₃ ∈ A then 1 else 0) + (if y₄ ∈ A then 1 else 0) := by
    intro A huA
    have hsplit : deg tail head A =
        (Finset.univ.filter (fun e : E => e ∉ Inc ∧ e ∈ cut tail head A)).card +
        (Finset.univ.filter (fun e : E => e ∈ Inc ∧ e ∈ cut tail head A)).card := by
      dsimp [deg]
      rw [← Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1)]
      congr 1; ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hm : e ∈ Inc <;> simp [hm]
    have hL : (Finset.univ.filter (fun e : E => e ∉ Inc ∧ e ∈ cut tail head A)).card =
        (Finset.univ.filter (fun e : {e : E // e ∉ Inc} => e.1 ∈ cut tail head A)).card := by
      symm
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2, (Finset.mem_filter.mp he).2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro e he
        rcases (Finset.mem_filter.mp he).2 with ⟨hn, hc⟩
        exact ⟨⟨e, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩
    have hR : (Finset.univ.filter (fun e : E => e ∈ Inc ∧ e ∈ cut tail head A)).card =
        (if z₀ ∈ A then 1 else 0) + (if y₁ ∈ A then 1 else 0) +
        (if y₂ ∈ A then 1 else 0) + (if y₃ ∈ A then 1 else 0) + (if y₄ ∈ A then 1 else 0) := by
      have hfilt : Finset.univ.filter (fun e : E => e ∈ Inc ∧ e ∈ cut tail head A) =
          Inc.filter (fun e => e ∈ cut tail head A) := by ext e; simp
      rw [hfilt, Finset.card_filter, hInc5,
        Finset.sum_insert (by simp [h01, h02, h03, h04]),
        Finset.sum_insert (by simp [h12, h13, h14]),
        Finset.sum_insert (by simp [h23, h24]),
        Finset.sum_insert (by simp [h34]),
        Finset.sum_singleton]
      have hmem : ∀ (e : E) (hinc : tail e = u ∨ head e = u),
          (e ∈ cut tail head A) ↔ otherEnd tail head u e ∈ A := by
        intro e hinc
        simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases (otherEnd_spec tail head hV.loopless hinc).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;>
          rw [ht, hh] <;> simp [huA]
      have m0 := hmem e₀ hinc₀; rw [hy0z] at m0
      have m1 := hmem e₁ hinc₁
      have m2 := hmem e₂ hinc₂
      have m3 := hmem e₃ hinc₃
      have m4 := hmem e₄ hinc₄
      simp only [m0, m1, m2, m3, m4, y₁, y₂, y₃, y₄]; ring
    rw [hsplit, hL, hR]; omega
  have hroot_deg' : deg tail' head' {z'} =
      deg tail head {z₀} + 1 - (if y₃ = z₀ then 1 else 0) := by
    have h1 := hdeg' {z'}
    have hmap : ({z'} : Finset V').map ⟨Subtype.val, Subtype.val_injective⟩ = {z₀} := by
      ext w; simp [z']
    rw [hmap] at h1
    have h2 := hdeg_old {z₀} (by simp [huz])
    rw [h1, h2]
    have h1z : y₁ ≠ z₀ := hy1z
    have h2z : y₂ ≠ z₀ := hy2z
    have h4z : y₄ ≠ z₀ := hy4z
    by_cases h3z : y₃ = z₀ <;> simp [h1z, h2z, h3z, h4z, h1z.symm, h2z.symm, h4z.symm] <;> omega
  have hroot_beta' : β' z' = β z₀ - (if y₃ = z₀ then 1 else 0) := by
    dsimp only [β', z']
    have h4z : z₀ ≠ y₄ := Ne.symm hy4z
    by_cases h3z : y₃ = z₀
    · rw [if_pos h3z, if_pos h3z.symm, if_neg h4z, sub_zero]
    · rw [if_neg h3z, if_neg (Ne.symm h3z), if_neg h4z, sub_zero, sub_zero]
  have hroot_net' : netOut tail' head' dir'₀ z' = β' z' := by
    rw [hroot_beta', ← hV.root_net]
    have hLHS : netOut tail' head' dir'₀ z' =
        (∑ e : {e : E // e ∉ Inc},
          ((if outEnd tail head dir₀ e.1 = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ e.1 = z₀ then (1 : ZMod 3) else 0))) - 2 := by
      dsimp [netOut]; rw [Fintype.sum_sum_type]
      have hL : (∑ a : {e : E // e ∉ Inc},
          ((if outEnd tail' head' dir'₀ (Sum.inl a) = z' then (1 : ZMod 3) else 0) -
           (if inEnd tail' head' dir'₀ (Sum.inl a) = z' then (1 : ZMod 3) else 0))) =
          ∑ e : {e : E // e ∉ Inc},
          ((if outEnd tail head dir₀ e.1 = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ e.1 = z₀ then (1 : ZMod 3) else 0)) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        have h1 : (outEnd tail' head' dir'₀ (Sum.inl e) = z') ↔ (outEnd tail head dir₀ e.1 = z₀) := by
          dsimp [outEnd, tail', head', dir'₀, z']; split_ifs <;>
            exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
        have h2 : (inEnd tail' head' dir'₀ (Sum.inl e) = z') ↔ (inEnd tail head dir₀ e.1 = z₀) := by
          dsimp [inEnd, tail', head', dir'₀, z']; split_ifs <;>
            exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
        exact congrArg₂ (· - ·) (if_congr h1 rfl rfl) (if_congr h2 rfl rfl)
      have hR : (∑ b : Bool,
          ((if outEnd tail' head' dir'₀ (Sum.inr b) = z' then (1 : ZMod 3) else 0) -
           (if inEnd tail' head' dir'₀ (Sum.inr b) = z' then (1 : ZMod 3) else 0))) = -2 := by
        have hbool : (Finset.univ : Finset Bool) = {true, false} := rfl
        rw [hbool, Finset.sum_pair (by decide)]
        have h1 : (⟨y₁, hy₁.1⟩ : V') ≠ z' := fun h => hy1z (congrArg Subtype.val h)
        have h2 : (⟨y₂, hy₂.1⟩ : V') ≠ z' := fun h => hy2z (congrArg Subtype.val h)
        simp only [outEnd, inEnd, tail', head', dir'₀, ↓reduceIte, h1, h2]
        ring
      rw [hL, hR]; ring
    have hRHS : netOut tail head dir₀ z₀ =
        (∑ e : {e : E // e ∉ Inc},
          ((if outEnd tail head dir₀ e.1 = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ e.1 = z₀ then (1 : ZMod 3) else 0))) +
        1 + (if y₃ = z₀ then (1 : ZMod 3) else 0) := by
      dsimp [netOut]
      rw [← Finset.sum_sdiff (Finset.subset_univ Inc), add_comm]
      have hpart1 : ∑ e ∈ Finset.univ \ Inc,
          ((if outEnd tail head dir₀ e = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ e = z₀ then (1 : ZMod 3) else 0)) =
          ∑ e : {e : E // e ∉ Inc},
          ((if outEnd tail head dir₀ e.1 = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ e.1 = z₀ then (1 : ZMod 3) else 0)) := by
        symm
        refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
        · intro e _; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, e.2⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro e he; exact ⟨⟨e, (Finset.mem_sdiff.mp he).2⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      have hcontrib : ∀ (e : E) (hinc : tail e = u ∨ head e = u),
          ((if outEnd tail head dir₀ e = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ e = z₀ then (1 : ZMod 3) else 0)) =
          if otherEnd tail head u e = z₀ then 1 else 0 := by
        intro e hinc
        have hs := (otherEnd_spec tail head hV.loopless hinc).2
        by_cases hz : otherEnd tail head u e = z₀
        · rw [if_pos hz]
          have hincz : tail e = z₀ ∨ head e = z₀ := by
            rcases hs with ⟨ht, hh⟩ | ⟨hh, ht⟩
            · exact Or.inr (hh.trans hz)
            · exact Or.inl (ht.trans hz)
          have ho : outEnd tail head dir₀ e = z₀ := hall_out e hincz
          have hi : inEnd tail head dir₀ e ≠ z₀ := by
            dsimp [outEnd, inEnd] at ho ⊢; split_ifs at ho ⊢
            · exact fun h => hV.loopless e (ho.trans h.symm)
            · exact fun h => hV.loopless e (h.trans ho.symm)
          simp [ho, hi]
        · rw [if_neg hz]
          have ho : outEnd tail head dir₀ e ≠ z₀ := by
            dsimp [outEnd]; rcases hs with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> split_ifs <;> simp [ht, hh, huz, hz]
          have hi : inEnd tail head dir₀ e ≠ z₀ := by
            dsimp [inEnd]; rcases hs with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> split_ifs <;> simp [ht, hh, huz, hz]
          simp [ho, hi]
      have hpart2 : ∑ e ∈ Inc,
          ((if outEnd tail head dir₀ e = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ e = z₀ then (1 : ZMod 3) else 0)) =
          1 + (if y₃ = z₀ then (1 : ZMod 3) else 0) := by
        rw [hInc5,
          Finset.sum_insert (by simp [h01, h02, h03, h04]),
          Finset.sum_insert (by simp [h12, h13, h14]),
          Finset.sum_insert (by simp [h23, h24]),
          Finset.sum_insert (by simp [h34]),
          Finset.sum_singleton,
          hcontrib e₀ hinc₀, hcontrib e₁ hinc₁, hcontrib e₂ hinc₂, hcontrib e₃ hinc₃, hcontrib e₄ hinc₄]
        simp only [hy0z, ↓reduceIte, hy1z, hy2z, hy4z, y₃]; ring
      rw [hpart1, hpart2]; ring
    rw [hLHS, hRHS]
    have h3 : (3 : ZMod 3) = 0 := by decide
    by_cases h3z : y₃ = z₀ <;> simp only [h3z, ↓reduceIte] <;> linear_combination -h3
  refine ⟨?_, by omega, ?_, ?_, hroot_net', ?_⟩
  · intro e; cases e with
    | inl a => exact fun h => hV.loopless a.1 (congrArg Subtype.val h)
    | inr b => cases b with
      | false => exact fun h => hy2z (congrArg Subtype.val h)
      | true => exact fun h => hy1z (congrArg Subtype.val h)
  · dsimp only [β']
    simp only [Finset.sum_sub_distrib]
    have hsum_b : ∑ w : V', β w.1 = -1 := by
      have h1 := Finset.add_sum_erase (Finset.univ : Finset V) β (Finset.mem_univ u)
      rw [hV.sum_beta, hbu] at h1
      have h2 : ∑ w : V', β w.1 = ∑ w ∈ Finset.univ.erase u, β w := by
        refine Finset.sum_bij (fun w _ => w.1) ?_ ?_ ?_ ?_
        · intro w _; exact Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro w hw; exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      rw [h2]; linear_combination h1
    have hsum3 : (∑ w : V', if w.1 = y₃ then (1 : ZMod 3) else 0) = 1 := by
      have h := Finset.sum_ite_eq' (Finset.univ : Finset V') ⟨y₃, hy₃.1⟩ (fun _ => (1 : ZMod 3))
      simp only [Finset.mem_univ, ↓reduceIte] at h
      trans (∑ w : V', if w = ⟨y₃, hy₃.1⟩ then (1 : ZMod 3) else 0)
      · refine Finset.sum_congr rfl fun w _ => ?_
        exact if_congr ⟨fun hw => Subtype.ext hw, fun hw => congrArg Subtype.val hw⟩ rfl rfl
      · exact h
    have hsum4 : (∑ w : V', if w.1 = y₄ then (1 : ZMod 3) else 0) = 1 := by
      have h := Finset.sum_ite_eq' (Finset.univ : Finset V') ⟨y₄, hy₄.1⟩ (fun _ => (1 : ZMod 3))
      simp only [Finset.mem_univ, ↓reduceIte] at h
      trans (∑ w : V', if w = ⟨y₄, hy₄.1⟩ then (1 : ZMod 3) else 0)
      · refine Finset.sum_congr rfl fun w _ => ?_
        exact if_congr ⟨fun hw => Subtype.ext hw, fun hw => congrArg Subtype.val hw⟩ rfl rfl
      · exact h
    rw [hsum_b, hsum3, hsum4]; decide
  · rw [hroot_deg', hroot_beta']; exact hroot_ok
  · intro A' hA'ne hz'A' hcA'
    set A : Finset V := A'.map ⟨Subtype.val, Subtype.val_injective⟩
    have huA : u ∉ A := by intro hm; rcases Finset.mem_map.mp hm with ⟨w, _, hw⟩; exact w.2 hw
    have hzA : z₀ ∉ A := by
      intro hm; rcases Finset.mem_map.mp hm with ⟨w, hw, he⟩
      exact hz'A' (by convert hw using 1; exact Subtype.ext he.symm)
    have hA_ne : A.Nonempty := by rcases hA'ne with ⟨w, hw⟩; exact ⟨w.1, Finset.mem_map.mpr ⟨w, hw, rfl⟩⟩
    have hcardA : A.card = A'.card := Finset.card_map _
    have hcompl_Au : 2 ≤ (Finset.univ \ (A ∪ {u})).card := by
      have hdisj : Disjoint A {u} := Finset.disjoint_singleton_right.mpr huA
      have hle1 : (A ∪ {u}).card ≤ Fintype.card V := Finset.card_le_univ _
      have hle2 : A'.card ≤ Fintype.card V' := Finset.card_le_univ _
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hcA'
      omega
    have hdeg_eq : deg tail' head' A' =
        deg tail head A - ((if y₃ ∈ A then 1 else 0) + (if y₄ ∈ A then 1 else 0)) := by
      have h1 := hdeg' A'
      have h2 := hdeg_old A huA
      change deg tail' head' A' =
        (Finset.univ.filter (fun e : {e : E // e ∉ Inc} => e.1 ∈ cut tail head A)).card +
        (if (y₁ ∈ A ∧ z₀ ∉ A) ∨ (y₁ ∉ A ∧ z₀ ∈ A) then 1 else 0) +
        (if (y₂ ∈ A ∧ z₀ ∉ A) ∨ (y₂ ∉ A ∧ z₀ ∈ A) then 1 else 0) at h1
      rw [h1, h2]
      simp only [hzA, not_false_eq_true, and_true, and_false, or_false, ↓reduceIte, add_zero]
      omega
    have hbsum_eq : bsum β' A' =
        bsum β A - (((if y₃ ∈ A then (1 : ℕ) else 0) + (if y₄ ∈ A then 1 else 0) : ℕ) : ZMod 3) := by
      dsimp only [bsum, β']
      simp only [Finset.sum_sub_distrib]
      have hsb : ∑ w ∈ A', β w.1 = ∑ w ∈ A, β w := by dsimp [A]; rw [Finset.sum_map]; rfl
      have hs3 : (∑ w ∈ A', if w.1 = y₃ then (1 : ZMod 3) else 0) = if y₃ ∈ A then 1 else 0 := by
        have hm : (⟨y₃, hy₃.1⟩ : V') ∈ A' ↔ y₃ ∈ A := by
          simp only [A, Finset.mem_map, Function.Embedding.coeFn_mk]
          exact ⟨fun h => ⟨⟨y₃, hy₃.1⟩, h, rfl⟩, fun ⟨a, ha, he⟩ => by convert ha using 1; exact Subtype.ext he.symm⟩
        have h := Finset.sum_ite_eq' A' ⟨y₃, hy₃.1⟩ (fun _ => (1 : ZMod 3))
        trans (∑ w ∈ A', if w = ⟨y₃, hy₃.1⟩ then (1 : ZMod 3) else 0)
        · refine Finset.sum_congr rfl fun w _ => ?_
          exact if_congr ⟨fun hw => Subtype.ext hw, fun hw => congrArg Subtype.val hw⟩ rfl rfl
        · rw [h]; exact if_congr hm rfl rfl
      have hs4 : (∑ w ∈ A', if w.1 = y₄ then (1 : ZMod 3) else 0) = if y₄ ∈ A then 1 else 0 := by
        have hm : (⟨y₄, hy₄.1⟩ : V') ∈ A' ↔ y₄ ∈ A := by
          simp only [A, Finset.mem_map, Function.Embedding.coeFn_mk]
          exact ⟨fun h => ⟨⟨y₄, hy₄.1⟩, h, rfl⟩, fun ⟨a, ha, he⟩ => by convert ha using 1; exact Subtype.ext he.symm⟩
        have h := Finset.sum_ite_eq' A' ⟨y₄, hy₄.1⟩ (fun _ => (1 : ZMod 3))
        trans (∑ w ∈ A', if w = ⟨y₄, hy₄.1⟩ then (1 : ZMod 3) else 0)
        · refine Finset.sum_congr rfl fun w _ => ?_
          exact if_congr ⟨fun hw => Subtype.ext hw, fun hw => congrArg Subtype.val hw⟩ rfl rfl
        · rw [h]; exact if_congr hm rfl rfl
      rw [hsb, hs3, hs4]
      by_cases h3 : y₃ ∈ A <;> by_cases h4 : y₄ ∈ A <;> simp [h3, h4] <;> ring
    rw [hdeg_eq, hbsum_eq]
    exact hcut_ok A hA_ne hzA huA hcompl_Au

private lemma opX_delete_reconstruct {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool)
    (hloopless : ∀ e, tail e ≠ head e)
    (hall_out : ∀ e : E, tail e = z₀ ∨ head e = z₀ → outEnd tail head dir₀ e = z₀)
    (u : V) (huz : u ≠ z₀) (hbu : β u = 1)
    (Inc : Finset E) (hInc_def : Inc = Finset.univ.filter (fun e => tail e = u ∨ head e = u))
    (e₀ e₁ e₂ e₃ e₄ : E)
    (he₀ : e₀ ∈ Inc) (he₁ : e₁ ∈ Inc) (he₂ : e₂ ∈ Inc) (he₃ : e₃ ∈ Inc) (he₄ : e₄ ∈ Inc)
    (hinc₀ : tail e₀ = u ∨ head e₀ = u) (hinc₁ : tail e₁ = u ∨ head e₁ = u)
    (hinc₂ : tail e₂ = u ∨ head e₂ = u) (hinc₃ : tail e₃ = u ∨ head e₃ = u)
    (hinc₄ : tail e₄ = u ∨ head e₄ = u)
    (h01 : e₀ ≠ e₁) (h02 : e₀ ≠ e₂) (h03 : e₀ ≠ e₃) (h04 : e₀ ≠ e₄)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄)
    (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄)
    (hInc_eq : ∀ e : E, e ∈ Inc ↔ e = e₀ ∨ e = e₁ ∨ e = e₂ ∨ e = e₃ ∨ e = e₄)
    (hy0z : otherEnd tail head u e₀ = z₀)
    (hy1z : otherEnd tail head u e₁ ≠ z₀)
    (hy2z : otherEnd tail head u e₂ ≠ z₀)
    (hy4z : otherEnd tail head u e₄ ≠ z₀)
    (dir' : ({e : E // e ∉ Inc} ⊕ Bool) → Bool)
    (hdir'_ext :
      let y₁ := otherEnd tail head u e₁
      let y₂ := otherEnd tail head u e₂
      let y₃ := otherEnd tail head u e₃
      let y₄ := otherEnd tail head u e₄
      let V' := {w : V // w ≠ u}
      let E' := {e : E // e ∉ Inc} ⊕ Bool
      let hnot_u : ∀ e : {e : E // e ∉ Inc}, tail e.1 ≠ u ∧ head e.1 ≠ u := fun ⟨e, he⟩ => by
        have h : ¬(tail e = u ∨ head e = u) := fun h => he (hInc_def ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        exact ⟨fun ht => h (Or.inl ht), fun hh => h (Or.inr hh)⟩
      let hy₁ := otherEnd_spec tail head hloopless hinc₁
      let hy₂ := otherEnd_spec tail head hloopless hinc₂
      let z' : V' := ⟨z₀, huz.symm⟩
      let tail' : E' → V' := fun e => match e with
        | Sum.inl e => ⟨tail e.1, (hnot_u e).1⟩
        | Sum.inr true => ⟨y₁, hy₁.1⟩
        | Sum.inr false => ⟨y₂, hy₂.1⟩
      let head' : E' → V' := fun e => match e with
        | Sum.inl e => ⟨head e.1, (hnot_u e).2⟩
        | Sum.inr true => z'
        | Sum.inr false => z'
      let β' : V' → ZMod 3 := fun w =>
        β w.1 - (if w.1 = y₃ then 1 else 0) - (if w.1 = y₄ then 1 else 0)
      let dir'₀ : E' → Bool := fun e => match e with
        | Sum.inl e => dir₀ e.1
        | Sum.inr _ => true
      Extends tail' head' β' z' dir'₀ dir') :
    ∃ dir : E → Bool, Extends tail head β z₀ dir₀ dir := by
  classical
  set y₁ := otherEnd tail head u e₁
  set y₂ := otherEnd tail head u e₂
  set y₃ := otherEnd tail head u e₃
  set y₄ := otherEnd tail head u e₄
  let V' := {w : V // w ≠ u}
  let E' := {e : E // e ∉ Inc} ⊕ Bool
  have hnot_u : ∀ e : {e : E // e ∉ Inc}, tail e.1 ≠ u ∧ head e.1 ≠ u := fun ⟨e, he⟩ => by
    have h : ¬(tail e = u ∨ head e = u) := fun h => he (hInc_def ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact ⟨fun ht => h (Or.inl ht), fun hh => h (Or.inr hh)⟩
  have hy₀ := otherEnd_spec tail head hloopless hinc₀
  have hy₁ := otherEnd_spec tail head hloopless hinc₁
  have hy₂ := otherEnd_spec tail head hloopless hinc₂
  have hy₃ := otherEnd_spec tail head hloopless hinc₃
  have hy₄ := otherEnd_spec tail head hloopless hinc₄
  let z' : V' := ⟨z₀, huz.symm⟩
  let tail' : E' → V' := fun e => match e with
    | Sum.inl e => ⟨tail e.1, (hnot_u e).1⟩
    | Sum.inr true => ⟨y₁, hy₁.1⟩
    | Sum.inr false => ⟨y₂, hy₂.1⟩
  let head' : E' → V' := fun e => match e with
    | Sum.inl e => ⟨head e.1, (hnot_u e).2⟩
    | Sum.inr true => z'
    | Sum.inr false => z'
  let β' : V' → ZMod 3 := fun w =>
    β w.1 - (if w.1 = y₃ then 1 else 0) - (if w.1 = y₄ then 1 else 0)
  let dir'₀ : E' → Bool := fun e => match e with
    | Sum.inl e => dir₀ e.1
    | Sum.inr _ => true
  rcases hdir'_ext with ⟨hdir'_z, hdir'_net⟩
  have hdir'_t : dir' (Sum.inr true) = true := hdir'_z (Sum.inr true) (Or.inr rfl)
  have hdir'_f : dir' (Sum.inr false) = true := hdir'_z (Sum.inr false) (Or.inr rfl)
  -- Orient every edge in Inc INTO u (i.e., head = u → true, tail = u → false)
  let dir : E → Bool := fun e =>
    if h : e ∈ Inc then decide (head e = u) else dir' (Sum.inl ⟨e, h⟩)
  have hinc_ends : ∀ (e : E), e ∈ Inc → (tail e = u ∨ head e = u) →
      outEnd tail head dir e = otherEnd tail head u e ∧ inEnd tail head dir e = u := by
    intro e hm hinc
    have hd : dir e = decide (head e = u) := dif_pos hm
    rcases (otherEnd_spec tail head hloopless hinc).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · have hhu : head e ≠ u := fun h => hloopless e (ht.trans h.symm)
      dsimp [outEnd, inEnd]; rw [hd, decide_eq_false hhu]; simp [ht, hh]
    · dsimp [outEnd, inEnd]; rw [hd, decide_eq_true hh]; simp [ht, hh]
  have hInc5 : Inc = insert e₀ (insert e₁ (insert e₂ (insert e₃ {e₄}))) := by
    ext e; simp only [hInc_eq, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨dir, ?_, ?_⟩
  · intro e hez
    by_cases hm : e ∈ Inc
    · have hm' : e ∈ Finset.univ.filter (fun e => tail e = u ∨ head e = u) := hInc_def ▸ hm
      have hinc : tail e = u ∨ head e = u := (Finset.mem_filter.mp hm').2
      have ho0 : outEnd tail head dir₀ e = z₀ := hall_out e hez
      have hother_z : otherEnd tail head u e = z₀ := by
        rcases (otherEnd_spec tail head hloopless hinc).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;>
          rcases hez with h | h
        · exact absurd (ht.symm.trans h) huz
        · exact hh.symm.trans h
        · exact ht.symm.trans h
        · exact absurd (hh.symm.trans h) huz
      have ho1 := (hinc_ends e hm hinc).1
      rw [hother_z] at ho1
      -- Both dir e and dir₀ e have outEnd = z₀ on a non-loop edge e
      by_cases h1 : dir e = true <;> by_cases h2 : dir₀ e = true
      · rw [h1, h2]
      · exfalso
        have h2f : dir₀ e = false := Bool.eq_false_iff.mpr h2
        dsimp [outEnd] at ho0 ho1
        rw [h1] at ho1; rw [h2f] at ho0
        exact hloopless e (ho1.trans ho0.symm)
      · exfalso
        have h1f : dir e = false := Bool.eq_false_iff.mpr h1
        dsimp [outEnd] at ho0 ho1
        rw [h1f] at ho1; rw [h2] at ho0
        exact hloopless e (ho0.trans ho1.symm)
      · rw [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2]
    · have hd : dir e = dir' (Sum.inl ⟨e, hm⟩) := dif_neg hm
      rw [hd]
      exact hdir'_z (Sum.inl ⟨e, hm⟩)
        (by rcases hez with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)])
  · intro w
    by_cases hwu : w = u
    · rw [hwu, hbu]
      dsimp [netOut]
      rw [← Finset.sum_sdiff (Finset.subset_univ Inc)]
      have hout : ∑ e ∈ Finset.univ \ Inc,
          ((if outEnd tail head dir e = u then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir e = u then (1 : ZMod 3) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have hnu := hnot_u ⟨e, (Finset.mem_sdiff.mp he).2⟩
        have h1 : outEnd tail head dir e ≠ u := by dsimp [outEnd]; split_ifs <;> [exact hnu.1; exact hnu.2]
        have h2 : inEnd tail head dir e ≠ u := by dsimp [inEnd]; split_ifs <;> [exact hnu.2; exact hnu.1]
        simp [h1, h2]
      have hterm : ∀ e ∈ Inc, (tail e = u ∨ head e = u) →
          ((if outEnd tail head dir e = u then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir e = u then (1 : ZMod 3) else 0)) = -1 := by
        intro e hm hinc
        have ⟨ho, hi⟩ := hinc_ends e hm hinc
        have hne : otherEnd tail head u e ≠ u := (otherEnd_spec tail head hloopless hinc).1
        rw [ho, hi]; simp [hne]
      rw [hout, zero_add, hInc5,
        Finset.sum_insert (by simp [h01, h02, h03, h04]),
        Finset.sum_insert (by simp [h12, h13, h14]),
        Finset.sum_insert (by simp [h23, h24]),
        Finset.sum_insert (by simp [h34]),
        Finset.sum_singleton,
        hterm e₀ he₀ hinc₀, hterm e₁ he₁ hinc₁, hterm e₂ he₂ hinc₂,
        hterm e₃ he₃ hinc₃, hterm e₄ he₄ hinc₄]
      decide
    · have hnetw := hdir'_net ⟨w, hwu⟩
      dsimp only [β'] at hnetw
      have hLHS : netOut tail head dir w =
          (∑ e : {e : E // e ∉ Inc},
            ((if outEnd tail head dir e.1 = w then (1 : ZMod 3) else 0) -
             (if inEnd tail head dir e.1 = w then (1 : ZMod 3) else 0))) +
          (if z₀ = w then (1 : ZMod 3) else 0) + (if y₁ = w then 1 else 0) +
          (if y₂ = w then 1 else 0) + (if y₃ = w then 1 else 0) + (if y₄ = w then 1 else 0) := by
        dsimp [netOut]
        rw [← Finset.sum_sdiff (Finset.subset_univ Inc)]
        have hrest : ∑ e ∈ Finset.univ \ Inc,
            ((if outEnd tail head dir e = w then (1 : ZMod 3) else 0) -
             (if inEnd tail head dir e = w then (1 : ZMod 3) else 0)) =
            ∑ e : {e : E // e ∉ Inc},
            ((if outEnd tail head dir e.1 = w then (1 : ZMod 3) else 0) -
             (if inEnd tail head dir e.1 = w then (1 : ZMod 3) else 0)) := by
          symm
          refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
          · intro e _; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, e.2⟩
          · intro a _ b _ h; exact Subtype.ext h
          · intro e he; exact ⟨⟨e, (Finset.mem_sdiff.mp he).2⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        have hterm : ∀ e ∈ Inc, (tail e = u ∨ head e = u) →
            ((if outEnd tail head dir e = w then (1 : ZMod 3) else 0) -
             (if inEnd tail head dir e = w then (1 : ZMod 3) else 0)) =
            if otherEnd tail head u e = w then 1 else 0 := by
          intro e hm hinc
          have ⟨ho, hi⟩ := hinc_ends e hm hinc
          rw [ho, hi]; simp [Ne.symm hwu]
        rw [hrest, hInc5,
          Finset.sum_insert (by simp [h01, h02, h03, h04]),
          Finset.sum_insert (by simp [h12, h13, h14]),
          Finset.sum_insert (by simp [h23, h24]),
          Finset.sum_insert (by simp [h34]),
          Finset.sum_singleton,
          hterm e₀ he₀ hinc₀, hterm e₁ he₁ hinc₁, hterm e₂ he₂ hinc₂,
          hterm e₃ he₃ hinc₃, hterm e₄ he₄ hinc₄, hy0z]
        simp only [y₁, y₂, y₃, y₄]; ring
      have hRHS : netOut tail' head' dir' ⟨w, hwu⟩ =
          (∑ e : {e : E // e ∉ Inc},
            ((if outEnd tail head dir e.1 = w then (1 : ZMod 3) else 0) -
             (if inEnd tail head dir e.1 = w then (1 : ZMod 3) else 0))) +
          (if y₁ = w then (1 : ZMod 3) else 0) + (if y₂ = w then 1 else 0) -
          (if z₀ = w then (2 : ZMod 3) else 0) := by
        dsimp [netOut]; rw [Fintype.sum_sum_type]
        have hL : (∑ a : {e : E // e ∉ Inc},
            ((if outEnd tail' head' dir' (Sum.inl a) = ⟨w, hwu⟩ then (1 : ZMod 3) else 0) -
             (if inEnd tail' head' dir' (Sum.inl a) = ⟨w, hwu⟩ then (1 : ZMod 3) else 0))) =
            ∑ e : {e : E // e ∉ Inc},
            ((if outEnd tail head dir e.1 = w then (1 : ZMod 3) else 0) -
             (if inEnd tail head dir e.1 = w then (1 : ZMod 3) else 0)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          have hd : dir e.1 = dir' (Sum.inl e) := dif_neg e.2
          have h1 : (outEnd tail' head' dir' (Sum.inl e) = ⟨w, hwu⟩) ↔ (outEnd tail head dir e.1 = w) := by
            dsimp [outEnd, tail', head']; rw [hd]; split_ifs <;>
              exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
          have h2 : (inEnd tail' head' dir' (Sum.inl e) = ⟨w, hwu⟩) ↔ (inEnd tail head dir e.1 = w) := by
            dsimp [inEnd, tail', head']; rw [hd]; split_ifs <;>
              exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
          exact congrArg₂ (· - ·) (if_congr h1 rfl rfl) (if_congr h2 rfl rfl)
        have hR : (∑ b : Bool,
            ((if outEnd tail' head' dir' (Sum.inr b) = ⟨w, hwu⟩ then (1 : ZMod 3) else 0) -
             (if inEnd tail' head' dir' (Sum.inr b) = ⟨w, hwu⟩ then (1 : ZMod 3) else 0))) =
            (if y₁ = w then (1 : ZMod 3) else 0) + (if y₂ = w then 1 else 0) -
            (if z₀ = w then (2 : ZMod 3) else 0) := by
          have hbool : (Finset.univ : Finset Bool) = {true, false} := rfl
          rw [hbool, Finset.sum_pair (by decide)]
          simp only [outEnd, inEnd, tail', head', z', hdir'_t, hdir'_f, ↓reduceIte]
          have e1 : ((⟨y₁, hy₁.1⟩ : V') = ⟨w, hwu⟩) ↔ y₁ = w :=
            ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
          have e2 : ((⟨y₂, hy₂.1⟩ : V') = ⟨w, hwu⟩) ↔ y₂ = w :=
            ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
          have ez : ((⟨z₀, huz.symm⟩ : V') = ⟨w, hwu⟩) ↔ z₀ = w :=
            ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
          rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl, if_congr ez rfl rfl]
          by_cases hz : z₀ = w <;> simp [hz] <;> ring
        rw [hL, hR]; ring
      rw [hRHS] at hnetw
      have h3 : (3 : ZMod 3) = 0 := by decide
      have he3 : (if y₃ = w then (1 : ZMod 3) else 0) = (if w = y₃ then 1 else 0) :=
        if_congr eq_comm rfl rfl
      have he4 : (if y₄ = w then (1 : ZMod 3) else 0) = (if w = y₄ then 1 else 0) :=
        if_congr eq_comm rfl rfl
      have hzm : (if z₀ = w then (1 : ZMod 3) else 0) + (if z₀ = w then (2 : ZMod 3) else 0) = 0 := by
        by_cases hz : z₀ = w <;> simp [hz]
        calc (1 : ZMod 3) + 2 = 3 := by ring
          _ = 0 := h3
      rw [hLHS, he3, he4]
      linear_combination hnetw + hzm

private lemma theorem_A {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool)
    (hV : ValidInst V E tail head β z₀ dir₀) (hV4 : 4 ≤ Fintype.card V)
    (hih : IH (Fintype.card V) (intEdges tail head z₀) (deg tail head {z₀}))
    (hno : ¬ ∃ dir : E → Bool, Extends tail head β z₀ dir₀ dir)
    (hpos : ∀ v : V, v ≠ z₀ → tau (deg tail head {v}) (β v) = 1 ∨ tau (deg tail head {v}) (β v) = 2)
    (u : V) (huz : u ≠ z₀) (hdu : deg tail head {u} = 5) :
    ebtw tail head {z₀} {u} ≤ 1 := by
  classical
  by_contra hgt
  push_neg at hgt
  have ⟨hall_out, hbz, _, _⟩ := claim5_z0_all_out tail head β z₀ dir₀ hV hV4 hih hno hpos
  have ⟨_, _, hbounds⟩ := claim5_ebtw_bounds tail head β z₀ dir₀ hV hV4 hih hno hpos
  have ⟨hle2, hdz5_of, _⟩ := hbounds u huz (by omega)
  have heb2 : ebtw tail head {z₀} {u} = 2 := by omega
  have hdz5 : deg tail head {z₀} = 5 := hdz5_of hdu heb2
  have hbz2 : β z₀ = 2 := by rw [hbz, hdz5]; decide
  have hbu1 : β u = 1 := by
    have hdb := pos_deg_beta_of_tight tail head β u
      (claim2_all_tight tail head β z₀ dir₀ hV hV4 hih hno u huz) (hpos u huz)
    rcases hdb with ⟨_, h1⟩ | ⟨h6, _⟩
    · exact h1
    · omega
  -- Enumerate the 5 edges incident to u: 2 to z₀ (e₀, e₃) and 3 not to z₀ (e₁, e₂, e₄)
  let Inc : Finset E := Finset.univ.filter (fun e => tail e = u ∨ head e = u)
  let ZInc : Finset E := Inc.filter (fun e => otherEnd tail head u e = z₀)
  let NInc : Finset E := Inc.filter (fun e => otherEnd tail head u e ≠ z₀)
  have hInc_card : Inc.card = 5 := by
    rw [← deg_singleton_eq_inc tail head hV.loopless u]; exact hdu
  have hZInc_card : ZInc.card = 2 := by
    have hEq : ZInc = Finset.univ.filter (fun e =>
        (tail e = z₀ ∧ head e = u) ∨ (tail e = u ∧ head e = z₀)) := by
      ext e
      simp only [ZInc, Inc, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hinc, hz⟩
        rcases (otherEnd_spec tail head hV.loopless hinc).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
        · exact Or.inr ⟨ht, hh.trans hz⟩
        · exact Or.inl ⟨ht.trans hz, hh⟩
      · rintro (⟨ht, hh⟩ | ⟨ht, hh⟩)
        · refine ⟨Or.inr hh, ?_⟩
          have hs := (otherEnd_spec tail head hV.loopless (Or.inr hh)).2
          rcases hs with ⟨ht', _⟩ | ⟨_, ht'⟩
          · exact absurd (ht'.symm.trans ht) huz
          · exact ht'.symm.trans ht
        · refine ⟨Or.inl ht, ?_⟩
          have hs := (otherEnd_spec tail head hV.loopless (Or.inl ht)).2
          rcases hs with ⟨_, hh'⟩ | ⟨hh', _⟩
          · exact hh'.symm.trans hh
          · exact absurd (hh'.symm.trans hh) huz
    rw [hEq, ← ebtw_singletons]; exact heb2
  have hNInc_card : NInc.card = 3 := by
    have hdisj : Disjoint ZInc NInc := by
      rw [Finset.disjoint_left]; intro e h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : ZInc ∪ NInc = Inc := by
      ext e; simp only [ZInc, NInc, Finset.mem_union, Finset.mem_filter]; tauto
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hc; omega
  obtain ⟨e₀, e₃, h03, hZeq⟩ := Finset.card_eq_two.mp hZInc_card
  obtain ⟨e₁, e₂, e₄, h12, h14, h24, hNeq⟩ := Finset.card_eq_three.mp hNInc_card
  have he₀Z : e₀ ∈ ZInc := by rw [hZeq]; simp
  have he₃Z : e₃ ∈ ZInc := by rw [hZeq]; simp
  have he₁N : e₁ ∈ NInc := by rw [hNeq]; simp
  have he₂N : e₂ ∈ NInc := by rw [hNeq]; simp
  have he₄N : e₄ ∈ NInc := by rw [hNeq]; simp
  have he₀ : e₀ ∈ Inc := (Finset.mem_filter.mp he₀Z).1
  have he₃ : e₃ ∈ Inc := (Finset.mem_filter.mp he₃Z).1
  have he₁ : e₁ ∈ Inc := (Finset.mem_filter.mp he₁N).1
  have he₂ : e₂ ∈ Inc := (Finset.mem_filter.mp he₂N).1
  have he₄ : e₄ ∈ Inc := (Finset.mem_filter.mp he₄N).1
  have hy0z : otherEnd tail head u e₀ = z₀ := (Finset.mem_filter.mp he₀Z).2
  have hy3z : otherEnd tail head u e₃ = z₀ := (Finset.mem_filter.mp he₃Z).2
  have hy1z : otherEnd tail head u e₁ ≠ z₀ := (Finset.mem_filter.mp he₁N).2
  have hy2z : otherEnd tail head u e₂ ≠ z₀ := (Finset.mem_filter.mp he₂N).2
  have hy4z : otherEnd tail head u e₄ ≠ z₀ := (Finset.mem_filter.mp he₄N).2
  have h01 : e₀ ≠ e₁ := fun h => hy1z (h ▸ hy0z)
  have h02 : e₀ ≠ e₂ := fun h => hy2z (h ▸ hy0z)
  have h04 : e₀ ≠ e₄ := fun h => hy4z (h ▸ hy0z)
  have h13 : e₁ ≠ e₃ := fun h => hy1z (h.symm ▸ hy3z)
  have h23 : e₂ ≠ e₃ := fun h => hy2z (h.symm ▸ hy3z)
  have h34 : e₃ ≠ e₄ := fun h => hy4z (h ▸ hy3z)
  have hInc_eq : ∀ e : E, e ∈ Inc ↔ e = e₀ ∨ e = e₁ ∨ e = e₂ ∨ e = e₃ ∨ e = e₄ := by
    intro e
    constructor
    · intro hm
      by_cases hz : otherEnd tail head u e = z₀
      · have : e ∈ ({e₀, e₃} : Finset E) := by rw [← hZeq]; exact Finset.mem_filter.mpr ⟨hm, hz⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
      · have : e ∈ ({e₁, e₂, e₄} : Finset E) := by rw [← hNeq]; exact Finset.mem_filter.mpr ⟨hm, hz⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> assumption
  have hinc₀ : tail e₀ = u ∨ head e₀ = u := (Finset.mem_filter.mp he₀).2
  have hinc₁ : tail e₁ = u ∨ head e₁ = u := (Finset.mem_filter.mp he₁).2
  have hinc₂ : tail e₂ = u ∨ head e₂ = u := (Finset.mem_filter.mp he₂).2
  have hinc₃ : tail e₃ = u ∨ head e₃ = u := (Finset.mem_filter.mp he₃).2
  have hinc₄ : tail e₄ = u ∨ head e₄ = u := (Finset.mem_filter.mp he₄).2
  have hroot_ok :
      let dz' := deg tail head {z₀} + 1 - if otherEnd tail head u e₃ = z₀ then 1 else 0
      let bz' := β z₀ - if otherEnd tail head u e₃ = z₀ then 1 else 0
      dz' ≤ 4 + tauAbs dz' bz' := by
    dsimp only; rw [hdz5, hbz2, hy3z]; simp only [↓reduceIte]; decide
  have hcut_ok : ∀ A : Finset V, A.Nonempty → z₀ ∉ A → u ∉ A → 2 ≤ (Finset.univ \ (A ∪ {u})).card →
      let b := (if otherEnd tail head u e₃ ∈ A then 1 else 0) +
               (if otherEnd tail head u e₄ ∈ A then 1 else 0)
      4 + tauAbs (deg tail head A - b) (bsum β A - (b : ZMod 3)) ≤ deg tail head A - b := by
    intro A hAne hzA huA hcAu
    dsimp only
    rw [hy3z, if_neg hzA, zero_add]
    have hcA : 2 ≤ (Finset.univ \ A).card :=
      hcAu.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left))
    by_cases h4A : otherEnd tail head u e₄ ∈ A
    · rw [if_pos h4A]
      simp only [Nat.cast_one]
      have hposA : 0 < deg tail head A := by have := hV.cut_cond A hAne hzA hcA; omega
      by_cases hA1 : A.card = 1
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA1
        have hxz : x ≠ z₀ := fun h => hzA (by simp [h])
        have ht := claim2_all_tight tail head β z₀ dir₀ hV hV4 hih hno x hxz
        have hp := hpos x hxz
        simp only [bsum, Finset.sum_singleton]
        have hg := tauAbs_sub_one_good (deg tail head {x}) (β x) hposA (hp.elim Or.inl (fun h => Or.inr (Or.inl h)))
        omega
      · have hA2 : 2 ≤ A.card := by have := Finset.card_pos.mpr hAne; omega
        have hbig := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno A hA2 hzA hcA
        have hst := (tauAbs_step_sub_one (deg tail head A) (bsum β A) hposA).2
        omega
    · rw [if_neg h4A]; simp only [Nat.sub_zero, Nat.cast_zero, sub_zero]
      exact hV.cut_cond A hAne hzA hcA
  apply hno
  have hV' := opX_delete_valid tail head β z₀ dir₀ hV hV4 hall_out u huz hdu hbu1
    Inc rfl e₀ e₁ e₂ e₃ e₄ he₀ he₁ he₂ he₃ he₄ hinc₀ hinc₁ hinc₂ hinc₃ hinc₄
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hInc_eq hy0z hy1z hy2z hy4z hroot_ok hcut_ok
  have hcardV' : Fintype.card {w : V // w ≠ u} < Fintype.card V := by
    rw [Fintype.card_subtype]
    have hf : Finset.univ.filter (fun w : V => w ≠ u) = Finset.univ.erase u := by ext w; simp
    rw [hf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
  obtain ⟨dir', hdir'⟩ := hih _ _ _ _ _ _ _ hV' (Or.inl hcardV')
  exact opX_delete_reconstruct tail head β z₀ dir₀ hV.loopless hall_out u huz hbu1
    Inc rfl e₀ e₁ e₂ e₃ e₄ he₀ he₁ he₂ he₃ he₄ hinc₀ hinc₁ hinc₂ hinc₃ hinc₄
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hInc_eq hy0z hy1z hy2z hy4z dir' hdir'

private lemma opY_split_lift {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool)
    (hV : ValidInst V E tail head β z₀ dir₀)
    (hih : IH (Fintype.card V) (intEdges tail head z₀) (deg tail head {z₀}))
    (hall_out : ∀ e : E, tail e = z₀ ∨ head e = z₀ → outEnd tail head dir₀ e = z₀)
    (v : V) (hvz : v ≠ z₀)
    (e₀ e₁ : E) (he01 : e₀ ≠ e₁)
    (hinc₀ : tail e₀ = v ∨ head e₀ = v) (hinc₁ : tail e₁ = v ∨ head e₁ = v)
    (hx0z : otherEnd tail head v e₀ = z₀)
    (hx1z : otherEnd tail head v e₁ ≠ z₀)
    (hroot_ok : deg tail head {z₀} + 1 ≤ 4 + tauAbs (deg tail head {z₀} + 1) (β z₀))
    (hcut_ok : ∀ A : Finset V, A.Nonempty → z₀ ∉ A → 2 ≤ (Finset.univ \ A).card →
      let x₁ := otherEnd tail head v e₁
      let d' := deg tail head A + (if v ∈ A ∧ x₁ ∈ A then 1 else 0) -
                (if v ∈ A ∧ x₁ ∉ A then 1 else 0)
      4 + tauAbs d' (bsum β A) ≤ d') :
    ∃ dir : E → Bool, Extends tail head β z₀ dir₀ dir := by
  classical
  set x₁ := otherEnd tail head v e₁
  have hx₀ := otherEnd_spec tail head hV.loopless hinc₀
  have hx₁ := otherEnd_spec tail head hV.loopless hinc₁
  let E' := {e : E // e ≠ e₀ ∧ e ≠ e₁} ⊕ Bool
  let tail' : E' → V := fun e => match e with
    | Sum.inl a => tail a.1
    | Sum.inr true => v
    | Sum.inr false => x₁
  let head' : E' → V := fun e => match e with
    | Sum.inl a => head a.1
    | Sum.inr true => z₀
    | Sum.inr false => z₀
  let dir'₀ : E' → Bool := fun e => match e with
    | Sum.inl a => dir₀ a.1
    | Sum.inr _ => true
  have he0_z : tail e₀ = z₀ ∨ head e₀ = z₀ := by
    rcases hx₀.2 with ⟨_, hh⟩ | ⟨_, ht⟩
    · exact Or.inr (hh.trans hx0z)
    · exact Or.inl (ht.trans hx0z)
  have he0_ends : outEnd tail head dir₀ e₀ = z₀ ∧ inEnd tail head dir₀ e₀ = v := by
    have ho : outEnd tail head dir₀ e₀ = z₀ := hall_out e₀ he0_z
    refine ⟨ho, ?_⟩
    dsimp [outEnd, inEnd] at ho ⊢
    rcases hx₀.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> split_ifs at ho ⊢
    · exact absurd (ht.symm.trans ho) hvz
    · exact ht
    · exact hh
    · exact absurd (hh.symm.trans ho) hvz
  have he1_int : tail e₁ ≠ z₀ ∧ head e₁ ≠ z₀ := by
    rcases hx₁.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · exact ⟨ht.symm ▸ hvz, hh.symm ▸ hx1z⟩
    · exact ⟨ht.symm ▸ hx1z, hh.symm ▸ hvz⟩
  have hdeg' : ∀ A : Finset V,
      deg tail' head' A =
        (Finset.univ.filter (fun a : {e : E // e ≠ e₀ ∧ e ≠ e₁} => a.1 ∈ cut tail head A)).card +
        (if (v ∈ A ∧ z₀ ∉ A) ∨ (v ∉ A ∧ z₀ ∈ A) then 1 else 0) +
        (if (x₁ ∈ A ∧ z₀ ∉ A) ∨ (x₁ ∉ A ∧ z₀ ∈ A) then 1 else 0) := by
    intro A
    dsimp only [deg, cut]
    rw [card_filter_sum]
    have hL : (Finset.univ.filter (fun a : {e : E // e ≠ e₀ ∧ e ≠ e₁} =>
        (tail' (Sum.inl a) ∈ A ∧ head' (Sum.inl a) ∉ A) ∨
        (tail' (Sum.inl a) ∉ A ∧ head' (Sum.inl a) ∈ A))).card =
        (Finset.univ.filter (fun a : {e : E // e ≠ e₀ ∧ e ≠ e₁} => a.1 ∈ cut tail head A)).card := by
      congr 1; ext a; simp [tail', head', cut]
    have hR : (Finset.univ.filter (fun b : Bool =>
        (tail' (Sum.inr b) ∈ A ∧ head' (Sum.inr b) ∉ A) ∨
        (tail' (Sum.inr b) ∉ A ∧ head' (Sum.inr b) ∈ A))).card =
        (if (v ∈ A ∧ z₀ ∉ A) ∨ (v ∉ A ∧ z₀ ∈ A) then 1 else 0) +
        (if (x₁ ∈ A ∧ z₀ ∉ A) ∨ (x₁ ∉ A ∧ z₀ ∈ A) then 1 else 0) := by
      rw [Finset.card_filter]
      have hbool : (Finset.univ : Finset Bool) = {true, false} := rfl
      rw [hbool, Finset.sum_pair (by decide)]
    rw [hL, hR, ← add_assoc]; congr 2
  have hdeg_old : ∀ A : Finset V,
      deg tail head A =
        (Finset.univ.filter (fun a : {e : E // e ≠ e₀ ∧ e ≠ e₁} => a.1 ∈ cut tail head A)).card +
        (if (v ∈ A ∧ z₀ ∉ A) ∨ (v ∉ A ∧ z₀ ∈ A) then 1 else 0) +
        (if (v ∈ A ∧ x₁ ∉ A) ∨ (v ∉ A ∧ x₁ ∈ A) then 1 else 0) := by
    intro A
    let S : Finset E := {e₀, e₁}
    have hsplit : deg tail head A =
        (Finset.univ.filter (fun e : E => e ∉ S ∧ e ∈ cut tail head A)).card +
        (Finset.univ.filter (fun e : E => e ∈ S ∧ e ∈ cut tail head A)).card := by
      dsimp [deg]
      rw [← Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1)]
      congr 1; ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hm : e ∈ S <;> simp [hm]
    have hL : (Finset.univ.filter (fun e : E => e ∉ S ∧ e ∈ cut tail head A)).card =
        (Finset.univ.filter (fun a : {e : E // e ≠ e₀ ∧ e ≠ e₁} => a.1 ∈ cut tail head A)).card := by
      symm
      refine Finset.card_bij (fun a _ => a.1) ?_ ?_ ?_
      · intro a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [S, a.2.1, a.2.2], (Finset.mem_filter.mp ha).2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro e he
        rcases (Finset.mem_filter.mp he).2 with ⟨hn, hc⟩
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        exact ⟨⟨e, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩
    have hR : (Finset.univ.filter (fun e : E => e ∈ S ∧ e ∈ cut tail head A)).card =
        (if (v ∈ A ∧ z₀ ∉ A) ∨ (v ∉ A ∧ z₀ ∈ A) then 1 else 0) +
        (if (v ∈ A ∧ x₁ ∉ A) ∨ (v ∉ A ∧ x₁ ∈ A) then 1 else 0) := by
      have hfilt : Finset.univ.filter (fun e : E => e ∈ S ∧ e ∈ cut tail head A) =
          S.filter (fun e => e ∈ cut tail head A) := by ext e; simp
      rw [hfilt, Finset.card_filter, Finset.sum_pair he01]
      have m0 : (e₀ ∈ cut tail head A) ↔ (v ∈ A ∧ z₀ ∉ A) ∨ (v ∉ A ∧ z₀ ∈ A) := by
        simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx₀.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> rw [ht, hh, hx0z] <;>
          (by_cases hvA : v ∈ A <;> by_cases hzA : z₀ ∈ A <;> simp [hvA, hzA])
      have m1 : (e₁ ∈ cut tail head A) ↔ (v ∈ A ∧ x₁ ∉ A) ∨ (v ∉ A ∧ x₁ ∈ A) := by
        simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx₁.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;> rw [ht, hh] <;>
          (by_cases hvA : v ∈ A <;> by_cases hxA : otherEnd tail head v e₁ ∈ A <;> simp [hvA, hxA, x₁])
      rw [if_congr m0 rfl rfl, if_congr m1 rfl rfl]
    rw [hsplit, hL, hR, add_assoc]
  have hroot_deg' : deg tail' head' {z₀} = deg tail head {z₀} + 1 := by
    rw [hdeg' {z₀}, hdeg_old {z₀}]
    simp [hvz, hx1z]
  have hroot_net' : netOut tail' head' dir'₀ z₀ = β z₀ := by
    rw [← hV.root_net]
    let S : Finset E := {e₀, e₁}
    have hLHS : netOut tail' head' dir'₀ z₀ =
        (∑ a : {e : E // e ≠ e₀ ∧ e ≠ e₁},
          ((if outEnd tail head dir₀ a.1 = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ a.1 = z₀ then (1 : ZMod 3) else 0))) - 2 := by
      dsimp [netOut]; rw [Fintype.sum_sum_type]
      have hL : (∑ a : {e : E // e ≠ e₀ ∧ e ≠ e₁},
          ((if outEnd tail' head' dir'₀ (Sum.inl a) = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail' head' dir'₀ (Sum.inl a) = z₀ then (1 : ZMod 3) else 0))) =
          ∑ a : {e : E // e ≠ e₀ ∧ e ≠ e₁},
          ((if outEnd tail head dir₀ a.1 = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ a.1 = z₀ then (1 : ZMod 3) else 0)) := rfl
      have hR : (∑ b : Bool,
          ((if outEnd tail' head' dir'₀ (Sum.inr b) = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail' head' dir'₀ (Sum.inr b) = z₀ then (1 : ZMod 3) else 0))) = -2 := by
        have hbool : (Finset.univ : Finset Bool) = {true, false} := rfl
        rw [hbool, Finset.sum_pair (by decide)]
        simp [outEnd, inEnd, tail', head', dir'₀, hvz, hx1z]
        ring
      rw [hL, hR]; ring
    have hRHS : netOut tail head dir₀ z₀ =
        (∑ a : {e : E // e ≠ e₀ ∧ e ≠ e₁},
          ((if outEnd tail head dir₀ a.1 = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ a.1 = z₀ then (1 : ZMod 3) else 0))) + 1 := by
      dsimp [netOut]
      rw [← Finset.sum_sdiff (Finset.subset_univ S)]
      have hpart1 : ∑ e ∈ Finset.univ \ S,
          ((if outEnd tail head dir₀ e = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ e = z₀ then (1 : ZMod 3) else 0)) =
          ∑ a : {e : E // e ≠ e₀ ∧ e ≠ e₁},
          ((if outEnd tail head dir₀ a.1 = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ a.1 = z₀ then (1 : ZMod 3) else 0)) := by
        symm
        refine Finset.sum_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
        · intro a _; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [S, a.2.1, a.2.2]⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro e he
          have hn := (Finset.mem_sdiff.mp he).2
          simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
          exact ⟨⟨e, hn⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      have hpart2 : ∑ e ∈ S,
          ((if outEnd tail head dir₀ e = z₀ then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir₀ e = z₀ then (1 : ZMod 3) else 0)) = 1 := by
        rw [Finset.sum_pair he01, he0_ends.1, he0_ends.2]
        have ho1 : outEnd tail head dir₀ e₁ ≠ z₀ := by
          dsimp [outEnd]; split_ifs <;> [exact he1_int.1; exact he1_int.2]
        have hi1 : inEnd tail head dir₀ e₁ ≠ z₀ := by
          dsimp [inEnd]; split_ifs <;> [exact he1_int.2; exact he1_int.1]
        simp [hvz, ho1, hi1]
      rw [hpart1, hpart2]
    rw [hLHS, hRHS]
    have h3 : (3 : ZMod 3) = 0 := by decide
    linear_combination -h3
  have hV' : ValidInst V E' tail' head' β z₀ dir'₀ := by
    refine ⟨?_, hV.card_ge3, hV.sum_beta, ?_, hroot_net', ?_⟩
    · intro e; cases e with
      | inl a => exact hV.loopless a.1
      | inr b => cases b with
        | false => exact hx1z
        | true => exact hvz
    · rw [hroot_deg']; exact hroot_ok
    · intro A hAne hzA hcA
      have h1 := hdeg' A
      have h2 := hdeg_old A
      have hd_eq : deg tail' head' A =
          deg tail head A + (if v ∈ A ∧ x₁ ∈ A then 1 else 0) -
          (if v ∈ A ∧ x₁ ∉ A then 1 else 0) := by
        rw [h1, h2]
        by_cases hvA : v ∈ A <;> by_cases hxA : x₁ ∈ A <;> simp [hzA, hvA, hxA] <;> omega
      rw [hd_eq]
      exact hcut_ok A hAne hzA hcA
  have hint_lt : intEdges tail' head' z₀ < intEdges tail head z₀ := by
    dsimp [intEdges]
    rw [card_filter_sum]
    have hR0 : (Finset.univ.filter (fun b : Bool => tail' (Sum.inr b) ≠ z₀ ∧ head' (Sum.inr b) ≠ z₀)).card = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun b _ => ?_)
      cases b <;> simp [head']
    rw [hR0, add_zero]
    have he1_mem : e₁ ∈ Finset.univ.filter (fun e : E => tail e ≠ z₀ ∧ head e ≠ z₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1_int⟩
    have hle : (Finset.univ.filter (fun a : {e : E // e ≠ e₀ ∧ e ≠ e₁} =>
        tail' (Sum.inl a) ≠ z₀ ∧ head' (Sum.inl a) ≠ z₀)).card ≤
        ((Finset.univ.filter (fun e : E => tail e ≠ z₀ ∧ head e ≠ z₀)).erase e₁).card := by
      refine Finset.card_le_card_of_injOn (fun a => a.1) ?_ ?_
      · intro a ha
        have h := (Finset.mem_filter.mp ha).2
        exact Finset.mem_erase.mpr ⟨a.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      · intro a _ b _ h; exact Subtype.ext h
    rw [Finset.card_erase_of_mem he1_mem] at hle
    have hpos := Finset.card_pos.mpr ⟨e₁, he1_mem⟩
    exact Nat.lt_of_le_of_lt hle (Nat.sub_lt hpos Nat.zero_lt_one)
  obtain ⟨dir', hdir'_z, hdir'_net⟩ := hih V E' tail' head' β z₀ dir'₀ hV' (Or.inr (Or.inl ⟨rfl, hint_lt⟩))
  have hdir'_t : dir' (Sum.inr true) = true := hdir'_z (Sum.inr true) (Or.inr rfl)
  have hdir'_f : dir' (Sum.inr false) = true := hdir'_z (Sum.inr false) (Or.inr rfl)
  let dir : E → Bool := fun e =>
    if h0 : e = e₀ then dir₀ e₀
    else if h1 : e = e₁ then decide (head e₁ = v)
    else dir' (Sum.inl ⟨e, h0, h1⟩)
  have hdir_e0 : dir e₀ = dir₀ e₀ := dif_pos rfl
  have hdir_e1 : dir e₁ = decide (head e₁ = v) := by
    dsimp [dir]; rw [dif_neg he01.symm, dif_pos rfl]
  have he1_ends : outEnd tail head dir e₁ = x₁ ∧ inEnd tail head dir e₁ = v := by
    dsimp [outEnd, inEnd]; rw [hdir_e1]
    rcases hx₁.2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · have hhv : head e₁ ≠ v := fun h => hV.loopless e₁ (ht.trans h.symm)
      rw [decide_eq_false hhv]; simp [ht, hh, x₁]
    · rw [decide_eq_true hh]; simp [ht, hh, x₁]
  refine ⟨dir, ?_, ?_⟩
  · intro e hez
    by_cases h0 : e = e₀
    · rw [h0]; exact hdir_e0
    · by_cases h1 : e = e₁
      · exfalso; rw [h1] at hez; rcases hez with h | h <;> [exact he1_int.1 h; exact he1_int.2 h]
      · have hd : dir e = dir' (Sum.inl ⟨e, h0, h1⟩) := by
          dsimp [dir]; rw [dif_neg h0, dif_neg h1]
        rw [hd]
        exact hdir'_z (Sum.inl ⟨e, h0, h1⟩) hez
  · intro w
    rw [← hdir'_net w]
    let S : Finset E := {e₀, e₁}
    have hLHS : netOut tail head dir w =
        (∑ a : {e : E // e ≠ e₀ ∧ e ≠ e₁},
          ((if outEnd tail head dir a.1 = w then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir a.1 = w then (1 : ZMod 3) else 0))) +
        ((if z₀ = w then (1 : ZMod 3) else 0) - (if v = w then 1 else 0)) +
        ((if x₁ = w then (1 : ZMod 3) else 0) - (if v = w then 1 else 0)) := by
      dsimp [netOut]
      rw [← Finset.sum_sdiff (Finset.subset_univ S)]
      have hpart1 : ∑ e ∈ Finset.univ \ S,
          ((if outEnd tail head dir e = w then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir e = w then (1 : ZMod 3) else 0)) =
          ∑ a : {e : E // e ≠ e₀ ∧ e ≠ e₁},
          ((if outEnd tail head dir a.1 = w then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir a.1 = w then (1 : ZMod 3) else 0)) := by
        symm
        refine Finset.sum_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
        · intro a _; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [S, a.2.1, a.2.2]⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro e he
          have hn := (Finset.mem_sdiff.mp he).2
          simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
          exact ⟨⟨e, hn⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      have hpart2 : ∑ e ∈ S,
          ((if outEnd tail head dir e = w then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir e = w then (1 : ZMod 3) else 0)) =
          ((if z₀ = w then (1 : ZMod 3) else 0) - (if v = w then 1 else 0)) +
          ((if x₁ = w then (1 : ZMod 3) else 0) - (if v = w then 1 else 0)) := by
        rw [Finset.sum_pair he01]
        have ho0 : outEnd tail head dir e₀ = z₀ := by dsimp [outEnd]; rw [hdir_e0]; exact he0_ends.1
        have hi0 : inEnd tail head dir e₀ = v := by dsimp [inEnd]; rw [hdir_e0]; exact he0_ends.2
        rw [ho0, hi0, he1_ends.1, he1_ends.2]
      rw [hpart1, hpart2]; ring
    have hRHS : netOut tail' head' dir' w =
        (∑ a : {e : E // e ≠ e₀ ∧ e ≠ e₁},
          ((if outEnd tail head dir a.1 = w then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir a.1 = w then (1 : ZMod 3) else 0))) +
        ((if v = w then (1 : ZMod 3) else 0) - (if z₀ = w then 1 else 0)) +
        ((if x₁ = w then (1 : ZMod 3) else 0) - (if z₀ = w then 1 else 0)) := by
      dsimp [netOut]; rw [Fintype.sum_sum_type]
      have hL : (∑ a : {e : E // e ≠ e₀ ∧ e ≠ e₁},
          ((if outEnd tail' head' dir' (Sum.inl a) = w then (1 : ZMod 3) else 0) -
           (if inEnd tail' head' dir' (Sum.inl a) = w then (1 : ZMod 3) else 0))) =
          ∑ a : {e : E // e ≠ e₀ ∧ e ≠ e₁},
          ((if outEnd tail head dir a.1 = w then (1 : ZMod 3) else 0) -
           (if inEnd tail head dir a.1 = w then (1 : ZMod 3) else 0)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hd : dir a.1 = dir' (Sum.inl a) := by
          dsimp [dir]; rw [dif_neg a.2.1, dif_neg a.2.2]
        simp only [outEnd, inEnd, tail', head', hd]
      have hR : (∑ b : Bool,
          ((if outEnd tail' head' dir' (Sum.inr b) = w then (1 : ZMod 3) else 0) -
           (if inEnd tail' head' dir' (Sum.inr b) = w then (1 : ZMod 3) else 0))) =
          ((if v = w then (1 : ZMod 3) else 0) - (if z₀ = w then 1 else 0)) +
          ((if x₁ = w then (1 : ZMod 3) else 0) - (if z₀ = w then 1 else 0)) := by
        have hbool : (Finset.univ : Finset Bool) = {true, false} := rfl
        rw [hbool, Finset.sum_pair (by decide)]
        simp [outEnd, inEnd, tail', head', hdir'_t, hdir'_f]
      rw [hL, hR]; ring
    rw [hLHS, hRHS]
    have h3 : (3 : ZMod 3) = 0 := by decide
    have hz3 : (if z₀ = w then (1 : ZMod 3) else 0) + (if z₀ = w then 1 else 0) + (if z₀ = w then 1 else 0) = 0 := by
      by_cases h : z₀ = w <;> simp [h]
      calc (1 : ZMod 3) + 1 + 1 = 3 := by ring
        _ = 0 := h3
    have hv3 : (if v = w then (1 : ZMod 3) else 0) + (if v = w then 1 else 0) + (if v = w then 1 else 0) = 0 := by
      by_cases h : v = w <;> simp [h]
      calc (1 : ZMod 3) + 1 + 1 = 3 := by ring
        _ = 0 := h3
    linear_combination hz3 - hv3

private lemma theorem_B {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool)
    (hV : ValidInst V E tail head β z₀ dir₀) (hV4 : 4 ≤ Fintype.card V)
    (hih : IH (Fintype.card V) (intEdges tail head z₀) (deg tail head {z₀}))
    (hno : ¬ ∃ dir : E → Bool, Extends tail head β z₀ dir₀ dir)
    (hpos : ∀ v : V, v ≠ z₀ → tau (deg tail head {v}) (β v) = 1 ∨ tau (deg tail head {v}) (β v) = 2) :
    4 ≤ deg tail head {z₀} ∧ deg tail head {z₀} ≤ 5 ∧
    (∀ v : V, v ≠ z₀ → 1 ≤ ebtw tail head {z₀} {v} →
      deg tail head {v} = 5 ∧ β v = 1 ∧ ebtw tail head {z₀} {v} = 1) := by
  classical
  have ⟨hall_out, hbz, _, _⟩ := claim5_z0_all_out tail head β z₀ dir₀ hV hV4 hih hno hpos
  have ⟨hdz_ge3, hdz_le5, hbounds⟩ := claim5_ebtw_bounds tail head β z₀ dir₀ hV hV4 hih hno hpos
  -- First prove no neighbor v of z₀ has deg {v} = 6
  have hno6 : ∀ v : V, v ≠ z₀ → 1 ≤ ebtw tail head {z₀} {v} → deg tail head {v} ≠ 6 := by
    intro v hvz heb1 hdv6
    have hbv2 : β v = 2 := by
      have hdb := pos_deg_beta_of_tight tail head β v
        (claim2_all_tight tail head β z₀ dir₀ hV hV4 hih hno v hvz) (hpos v hvz)
      rcases hdb with ⟨h5, _⟩ | ⟨_, h2⟩
      · omega
      · exact h2
    -- Pick an edge e₀ between z₀ and v
    have he0_ex : ∃ e₀ : E, (tail e₀ = v ∨ head e₀ = v) ∧ otherEnd tail head v e₀ = z₀ := by
      rw [ebtw_singletons] at heb1
      obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one heb1)
      rcases (Finset.mem_filter.mp he₀).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · refine ⟨e₀, Or.inr hh, ?_⟩
        rcases (otherEnd_spec tail head hV.loopless (Or.inr hh)).2 with ⟨ht', _⟩ | ⟨_, ht'⟩
        · exact absurd (ht'.symm.trans ht) hvz
        · exact ht'.symm.trans ht
      · refine ⟨e₀, Or.inl ht, ?_⟩
        rcases (otherEnd_spec tail head hV.loopless (Or.inl ht)).2 with ⟨_, hh'⟩ | ⟨hh', _⟩
        · exact hh'.symm.trans hh
        · exact absurd (hh'.symm.trans hh) hvz
    rcases he0_ex with ⟨e₀, hinc₀, hx0z⟩
    -- Root condition for opY holds for all deg {z₀} ∈ {3, 4, 5}
    have hroot_ok : deg tail head {z₀} + 1 ≤ 4 + tauAbs (deg tail head {z₀} + 1) (β z₀) := by
      rw [hbz]
      have hcases : deg tail head {z₀} = 3 ∨ deg tail head {z₀} = 4 ∨ deg tail head {z₀} = 5 := by omega
      rcases hcases with h3 | h4 | h5
      · rw [h3]; decide
      · rw [h4]; decide
      · rw [h5]; decide
    -- Any interior edge e₁ at v produces a blocking set A with v ∈ A, x₁ ∉ A, deg A = 6, tau = 0
    have hblocker : ∀ e₁ : E, (tail e₁ = v ∨ head e₁ = v) → otherEnd tail head v e₁ ≠ z₀ →
        ∃ A : Finset V, z₀ ∉ A ∧ 2 ≤ (Finset.univ \ A).card ∧ v ∈ A ∧
          otherEnd tail head v e₁ ∉ A ∧ deg tail head A = 6 ∧ tau (deg tail head A) (bsum β A) = 0 := by
      intro e₁ hinc₁ hx1z
      by_contra hnone
      push_neg at hnone
      have he01 : e₀ ≠ e₁ := fun h => hx1z (h ▸ hx0z)
      apply hno
      refine opY_split_lift tail head β z₀ dir₀ hV hih hall_out v hvz e₀ e₁ he01 hinc₀ hinc₁ hx0z hx1z hroot_ok ?_
      intro A hAne hzA hcA
      dsimp only
      set x₁ := otherEnd tail head v e₁
      by_cases hvA : v ∈ A
      · by_cases hxA : x₁ ∈ A
        · simp only [hvA, hxA, and_self, ↓reduceIte, not_true_eq_false, and_false, Nat.sub_zero]
          have hge := hV.cut_cond A hAne hzA hcA
          have hne06 : tau (deg tail head A) (bsum β A) ≠ 0 ∨ 6 ≤ deg tail head A := by
            by_cases hA1 : A.card = 1
            · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hA1
              have hwz : w ≠ z₀ := fun h => hzA (by simp [h])
              simp only [bsum, Finset.sum_singleton]
              exact Or.inl (claim3_no_tau_zero tail head β z₀ dir₀ hV hV4 hih hno w hwz)
            · have hA2 : 2 ≤ A.card := by have := Finset.card_pos.mpr hAne; omega
              have hbig := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno A hA2 hzA hcA
              exact Or.inr (by omega)
          exact tauAbs_inc_d (deg tail head A) (bsum β A) hge hne06
        · simp only [hvA, hxA, and_false, ↓reduceIte, Nat.add_zero, not_false_eq_true, and_self]
          by_cases hA1 : A.card = 1
          · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hA1
            have hwv : w = v := (Finset.mem_singleton.mp hvA).symm
            rw [hwv, hdv6]; simp only [bsum, Finset.sum_singleton, hbv2]; decide
          · have hA2 : 2 ≤ A.card := by have := Finset.card_pos.mpr hAne; omega
            have hbig := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno A hA2 hzA hcA
            by_contra hbad
            have h60 : deg tail head A = 6 ∧ tau (deg tail head A) (bsum β A) = 0 := by
              by_contra hne
              have hcond : tau (deg tail head A) (bsum β A) ≠ 0 ∨ 8 ≤ deg tail head A := by
                by_cases ht0 : tau (deg tail head A) (bsum β A) = 0
                · right
                  have hpar : deg tail head A % 2 = 0 := by
                    have hm := tau_mod_two (deg tail head A) (bsum β A); rw [ht0] at hm; omega
                  have hne6 : deg tail head A ≠ 6 := fun h6 => hne ⟨h6, ht0⟩
                  omega
                · exact Or.inl ht0
              exact hbad (tauAbs_dec_d_opY (deg tail head A) (bsum β A) (by omega)
                (Or.inr (Or.inr (Or.inr ⟨hbig, hcond⟩))))
            exact hnone A hzA hcA hvA hxA h60.1 h60.2
      · simp only [hvA, false_and, ↓reduceIte, Nat.add_zero, Nat.sub_zero]
        exact hV.cut_cond A hAne hzA hcA
    -- Family F of blocking sets for v is nonempty since v has ≥ 4 interior edges
    let F : Finset (Finset V) := Finset.univ.filter (fun A : Finset V =>
      z₀ ∉ A ∧ 2 ≤ (Finset.univ \ A).card ∧ v ∈ A ∧ deg tail head A = 6 ∧
      tau (deg tail head A) (bsum β A) = 0)
    have hF_ne : F.Nonempty := by
      let Inc : Finset E := Finset.univ.filter (fun e => tail e = v ∨ head e = v)
      let ZInc : Finset E := Inc.filter (fun e => otherEnd tail head v e = z₀)
      have hInc_card : Inc.card = 6 := by
        rw [← deg_singleton_eq_inc tail head hV.loopless v]; exact hdv6
      have hZ_le : ZInc.card ≤ 2 := by
        have hsub : ZInc ⊆ Finset.univ.filter (fun e =>
            (tail e = z₀ ∧ head e = v) ∨ (tail e = v ∧ head e = z₀)) := by
          intro e he
          rcases Finset.mem_filter.mp he with ⟨hi, hz⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases (otherEnd_spec tail head hV.loopless (Finset.mem_filter.mp hi).2).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
          · exact Or.inr ⟨ht, hh.trans hz⟩
          · exact Or.inl ⟨ht.trans hz, hh⟩
        have hc := Finset.card_le_card hsub
        rw [← ebtw_singletons] at hc
        have := (hbounds v hvz heb1).1
        omega
      have hZsub : ZInc ⊆ Inc := Finset.filter_subset _ _
      have hsdiff_pos : 0 < (Inc \ ZInc).card := by
        rw [Finset.card_sdiff_of_subset hZsub, hInc_card]; omega
      obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp hsdiff_pos
      rcases Finset.mem_sdiff.mp he₁ with ⟨hi1, hnz1⟩
      have hinc₁ : tail e₁ = v ∨ head e₁ = v := (Finset.mem_filter.mp hi1).2
      have hx1z : otherEnd tail head v e₁ ≠ z₀ := fun hz => hnz1 (Finset.mem_filter.mpr ⟨hi1, hz⟩)
      obtain ⟨A, hzA, hcA, hvA, _, hd6, ht0⟩ := hblocker e₁ hinc₁ hx1z
      exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzA, hcA, hvA, hd6, ht0⟩⟩
    obtain ⟨A₁, hA₁F, hA₁min⟩ := Finset.exists_min_image F Finset.card hF_ne
    rcases (Finset.mem_filter.mp hA₁F).2 with ⟨hzA₁, hcA₁, hvA₁, hdA₁, htA₁⟩
    have hbA₁ : bsum β A₁ = 0 := by
      have h := tau_cast_zmod3 (deg tail head A₁) (bsum β A₁)
      rw [htA₁] at h; simpa using h.symm
    -- Show there is an edge e₂ between v and some x₂ ∈ A₁ \ {v}
    have hA₁_sdiff_ne : (A₁ \ {v}).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hEq : A₁ = {v} := by
        ext w; simp only [Finset.mem_singleton]
        constructor
        · intro hw
          by_contra hne'
          have : w ∈ A₁ \ {v} := Finset.mem_sdiff.mpr ⟨hw, by simp [hne']⟩
          rw [hne] at this; exact Finset.notMem_empty _ this
        · rintro rfl; exact hvA₁
      rw [hEq] at htA₁
      simp only [bsum, Finset.sum_singleton] at htA₁
      exact claim3_no_tau_zero tail head β z₀ dir₀ hV hV4 hih hno v hvz htA₁
    have heb_vA₁ : 0 < ebtw tail head {v} (A₁ \ {v}) := by
      by_contra h0; push_neg at h0
      have he0 : ebtw tail head {v} (A₁ \ {v}) = 0 := by omega
      have hdisj : Disjoint ({v} : Finset V) (A₁ \ {v}) := by simp
      have hunion : ({v} : Finset V) ∪ (A₁ \ {v}) = A₁ := by
        ext w; by_cases hw : w = v <;> simp [hw, hvA₁]
      have hd := deg_disjoint_union tail head hdisj
      rw [hunion, hdA₁, hdv6, he0] at hd
      have hcut := hV.cut_cond (A₁ \ {v}) hA₁_sdiff_ne
        (fun h => hzA₁ (Finset.mem_sdiff.mp h).1)
        (hcA₁.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.sdiff_subset)))
      omega
    obtain ⟨e₂, he₂⟩ := Finset.card_pos.mp heb_vA₁
    have hinc₂_x₂ : (tail e₂ = v ∨ head e₂ = v) ∧ otherEnd tail head v e₂ ∈ A₁ \ {v} := by
      rcases (Finset.mem_filter.mp he₂).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · simp only [Finset.mem_singleton] at ht
        refine ⟨Or.inl ht, ?_⟩
        rcases (otherEnd_spec tail head hV.loopless (Or.inl ht)).2 with ⟨_, hh'⟩ | ⟨hh', _⟩
        · exact hh' ▸ hh
        · exfalso; exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_singleton.mpr hh')
      · simp only [Finset.mem_singleton] at hh
        refine ⟨Or.inr hh, ?_⟩
        rcases (otherEnd_spec tail head hV.loopless (Or.inr hh)).2 with ⟨ht', _⟩ | ⟨_, ht'⟩
        · exfalso; exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_singleton.mpr ht')
        · exact ht' ▸ ht
    have hx₂A₁ : otherEnd tail head v e₂ ∈ A₁ := (Finset.mem_sdiff.mp hinc₂_x₂.2).1
    have hx₂z : otherEnd tail head v e₂ ≠ z₀ := fun h => hzA₁ (h ▸ hx₂A₁)
    obtain ⟨A₂, hzA₂, hcA₂, hvA₂, hx₂A₂, hdA₂, htA₂⟩ := hblocker e₂ hinc₂_x₂.1 hx₂z
    have hbA₂ : bsum β A₂ = 0 := by
      have h := tau_cast_zmod3 (deg tail head A₂) (bsum β A₂)
      rw [htA₂] at h; simpa using h.symm
    -- Uncross A₁ and A₂!
    let I : Finset V := A₁ ∩ A₂
    let U : Finset V := A₁ ∪ A₂
    have hvI : v ∈ I := Finset.mem_inter.mpr ⟨hvA₁, hvA₂⟩
    have hzI : z₀ ∉ I := fun h => hzA₁ (Finset.mem_inter.mp h).1
    have hzU : z₀ ∉ U := by simp [U, hzA₁, hzA₂]
    have hI_lt : I.card < A₁.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun h =>
        hx₂A₂ (Finset.mem_inter.mp (h ▸ hx₂A₁)).2⟩)
    have hIU_eq := deg_inter_union_eq tail head A₁ A₂
    rw [hdA₁, hdA₂] at hIU_eq
    change deg tail head I + deg tail head U + 2 * ebtw tail head (A₁ \ A₂) (A₂ \ A₁) = 6 + 6 at hIU_eq
    have hbIU : bsum β I + bsum β U = 0 := by
      have h := bsum_inter_union β A₁ A₂; rw [hbA₁, hbA₂] at h; simpa [I, U] using h
    have htaIU : tauAbs (deg tail head U) (bsum β U) = tauAbs (deg tail head I) (bsum β I) := by
      have hbU : bsum β U = -bsum β I := eq_neg_of_add_eq_zero_right hbIU
      rw [hbU, tauAbs_neg]
      dsimp [tauAbs]
      rw [tau_eq_of_mod (deg tail head U) (deg tail head I) (bsum β I) (bsum β I) (by omega) rfl]
    have hcI : 2 ≤ (Finset.univ \ I).card :=
      hcA₁.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.inter_subset_left))
    by_cases hI1 : I.card = 1
    · have hIv : I = {v} := by
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hI1
        rw [hw] at hvI; rw [hw, (Finset.mem_singleton.mp hvI).symm]
      have hdI6 : deg tail head I = 6 := by rw [hIv]; exact hdv6
      have hbI2 : bsum β I = 2 := by rw [hIv]; simp [bsum, hbv2]
      have htaU2 : tauAbs (deg tail head U) (bsum β U) = 2 := by
        rw [htaIU, hdI6, hbI2]; decide
      by_cases hcU : 2 ≤ (Finset.univ \ U).card
      · have hU2 : 2 ≤ U.card := by
          have : A₁.card ≤ U.card := Finset.card_le_card Finset.subset_union_left
          have : 1 ≤ I.card := Finset.card_pos.mpr ⟨v, hvI⟩
          omega
        have hU_big := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno U hU2 hzU hcU
        omega
      · have hcomplU : Finset.univ \ U = {z₀} := by
          have hz_in : z₀ ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzU⟩
          have hc1 : (Finset.univ \ U).card = 1 := by
            have := Finset.card_pos.mpr ⟨z₀, hz_in⟩; omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
          rw [hw] at hz_in; rw [hw, (Finset.mem_singleton.mp hz_in).symm]
        have hdU_z : deg tail head {z₀} = deg tail head U := by
          rw [← hcomplU, deg_compl]
        have hbU_z : β z₀ = -bsum β U := by
          have := bsum_compl β hV.sum_beta U
          rw [hcomplU] at this; simpa [bsum] using this
        have hbz2 : β z₀ = 2 := by rw [hbU_z, eq_neg_of_add_eq_zero_right hbIU, neg_neg, hbI2]
        have hdz_even : deg tail head {z₀} % 2 = 0 := by rw [hdU_z]; omega
        have hdz4 : deg tail head {z₀} = 4 := by omega
        rw [hbz, hdz4] at hbz2; revert hbz2; decide
    · have hI2 : 2 ≤ I.card := by have := Finset.card_pos.mpr ⟨v, hvI⟩; omega
      by_cases hcU : 2 ≤ (Finset.univ \ U).card
      · have hU2 : 2 ≤ U.card := hI2.trans (Finset.card_le_card (Finset.inter_subset_left.trans Finset.subset_union_left))
        have hI_big := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno I hI2 hzI hcI
        have hU_big := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno U hU2 hzU hcU
        have hdI6 : deg tail head I = 6 := by omega
        have htaI0 : tauAbs (deg tail head I) (bsum β I) = 0 := by omega
        have htI0 : tau (deg tail head I) (bsum β I) = 0 := Int.natAbs_eq_zero.mp htaI0
        have hIF : I ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzI, hcI, hvI, hdI6, htI0⟩
        have := hA₁min I hIF
        omega
      · -- V \ U = {z₀}, uncross P = A₁ \ A₂ and R = A₂ \ A₁!
        have hcomplU : Finset.univ \ U = {z₀} := by
          have hz_in : z₀ ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzU⟩
          have hc1 : (Finset.univ \ U).card = 1 := by
            have := Finset.card_pos.mpr ⟨z₀, hz_in⟩; omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
          rw [hw] at hz_in; rw [hw, (Finset.mem_singleton.mp hz_in).symm]
        let P : Finset V := A₁ \ A₂
        let R : Finset V := A₂ \ A₁
        have hP_ne : P.Nonempty := ⟨otherEnd tail head v e₂, Finset.mem_sdiff.mpr ⟨hx₂A₁, hx₂A₂⟩⟩
        have hR_ne : R.Nonempty := by
          by_contra hne
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          have hsub : A₂ ⊆ A₁ := Finset.sdiff_eq_empty_iff_subset.mp hne
          have hUeq : U = A₁ := Finset.union_eq_left.mpr hsub
          rw [hUeq] at hcU; exact hcU hcA₁
        have hPR_eq := deg_sdiff_eq tail head A₁ A₂
        rw [hdA₁, hdA₂] at hPR_eq
        change deg tail head P + deg tail head R + 2 * ebtw tail head I (Finset.univ \ U) = 6 + 6 at hPR_eq
        rw [hcomplU] at hPR_eq
        have hebIz_ge1 : 1 ≤ ebtw tail head I {z₀} := by
          rw [ebtw_comm]
          have hle := ebtw_mono_right tail head {z₀} {v} I (Finset.singleton_subset_iff.mpr hvI)
          omega
        have hge5 : ∀ X : Finset V, X.Nonempty → z₀ ∉ X → 2 ≤ (Finset.univ \ X).card →
            5 ≤ deg tail head X ∧ (deg tail head X = 5 → ∃ u : V, X = {u} ∧ u ≠ z₀ ∧ deg tail head {u} = 5 ∧ β u = 1) := by
          intro X hXne hzX hcX
          by_cases hX1 : X.card = 1
          · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hX1
            have huz : u ≠ z₀ := fun h => hzX (by simp [h])
            have hdb := pos_deg_beta_of_tight tail head β u
              (claim2_all_tight tail head β z₀ dir₀ hV hV4 hih hno u huz) (hpos u huz)
            rcases hdb with ⟨h5, hb1⟩ | ⟨h6, _⟩
            · exact ⟨by omega, fun _ => ⟨u, rfl, huz, h5, hb1⟩⟩
            · exact ⟨by omega, fun h => by omega⟩
          · have hX2 : 2 ≤ X.card := by have := Finset.card_pos.mpr hXne; omega
            have hbig := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno X hX2 hzX hcX
            exact ⟨by omega, fun h => by omega⟩
        have hcP : 2 ≤ (Finset.univ \ P).card := by
          have hsub : ({z₀, v} : Finset V) ⊆ Finset.univ \ P := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hzA₁ (Finset.mem_sdiff.mp h).1⟩
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp h).2 hvA₂⟩
          have := Finset.card_le_card hsub; rw [Finset.card_pair hvz.symm] at this; exact this
        have hcR : 2 ≤ (Finset.univ \ R).card := by
          have hsub : ({z₀, v} : Finset V) ⊆ Finset.univ \ R := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hzA₂ (Finset.mem_sdiff.mp h).1⟩
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => (Finset.mem_sdiff.mp h).2 hvA₁⟩
          have := Finset.card_le_card hsub; rw [Finset.card_pair hvz.symm] at this; exact this
        have hP5 := hge5 P hP_ne (fun h => hzA₁ (Finset.mem_sdiff.mp h).1) hcP
        have hR5 := hge5 R hR_ne (fun h => hzA₂ (Finset.mem_sdiff.mp h).1) hcR
        have hdP5 : deg tail head P = 5 := by omega
        have hdR5 : deg tail head R = 5 := by omega
        have hebIz1 : ebtw tail head I {z₀} = 1 := by omega
        obtain ⟨u₁, hPu₁, hu₁z, hdu₁, hbu₁⟩ := hP5.2 hdP5
        obtain ⟨u₂, hRu₂, hu₂z, hdu₂, hbu₂⟩ := hR5.2 hdR5
        -- Compute deg {z₀} = 5 from β z₀ = 2 and 3 ≤ deg {z₀} ≤ 5
        have hbz2 : β z₀ = 2 := by
          have hdisj1 : Disjoint I P := by
            rw [Finset.disjoint_left]; intro w h1 h2
            exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
          have hunion1 : I ∪ P = A₁ := by
            ext w; simp only [I, P, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
            by_cases h1 : w ∈ A₁ <;> by_cases h2 : w ∈ A₂ <;> simp [h1, h2]
          have hb1 := bsum_disjoint_union β hdisj1
          rw [hunion1, hbA₁, hPu₁] at hb1; simp only [bsum, Finset.sum_singleton, hbu₁] at hb1
          have hbI2 : bsum β I = 2 := by
            have : bsum β I + 1 = 0 := hb1.symm
            calc bsum β I = (bsum β I + 1) - 1 := by ring
              _ = 0 - 1 := by rw [this]
              _ = 2 := by decide
          have hbU_z : β z₀ = -bsum β U := by
            have := bsum_compl β hV.sum_beta U
            rw [hcomplU] at this; simpa [bsum] using this
          rw [hbU_z, eq_neg_of_add_eq_zero_right hbIU, neg_neg, hbI2]
        have hdz5 : deg tail head {z₀} = 5 := by
          have hcases : deg tail head {z₀} = 3 ∨ deg tail head {z₀} = 4 ∨ deg tail head {z₀} = 5 := by omega
          rcases hcases with h3 | h4 | h5
          · exfalso; rw [hbz, h3] at hbz2; revert hbz2; decide
          · exfalso; rw [hbz, h4] at hbz2; revert hbz2; decide
          · exact h5
        -- Partition U = V \ {z₀} into disjoint I ∪ {u₁} ∪ {u₂}
        have hU_part : Finset.univ \ ({z₀} : Finset V) = (I ∪ {u₁}) ∪ {u₂} := by
          ext w
          have hwU : w ∈ Finset.univ \ ({z₀} : Finset V) ↔ w ∈ U := by
            have h1 : w ∈ Finset.univ \ U ↔ w = z₀ := by rw [hcomplU]; simp
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton] at h1 ⊢
            exact ⟨fun hne => Classical.byContradiction fun hn => hne (h1.mp hn), fun hw hz => (h1.mpr hz) hw⟩
          rw [hwU, ← hPu₁, ← hRu₂]
          simp only [U, I, P, R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          by_cases h1 : w ∈ A₁ <;> by_cases h2 : w ∈ A₂ <;> simp [h1, h2]
        have hdz_sum : deg tail head {z₀} =
            ebtw tail head {z₀} I + ebtw tail head {z₀} {u₁} + ebtw tail head {z₀} {u₂} := by
          rw [← ebtw_compl_eq_deg tail head {z₀}, hU_part]
          have hd_zI : Disjoint ({z₀} : Finset V) I := Finset.disjoint_singleton_left.mpr hzI
          have hd_zu1 : Disjoint ({z₀} : Finset V) {u₁} := Finset.disjoint_singleton.mpr hu₁z.symm
          have hd_zu2 : Disjoint ({z₀} : Finset V) {u₂} := Finset.disjoint_singleton.mpr hu₂z.symm
          have hd_Iu1 : Disjoint I {u₁} := by
            rw [← hPu₁, Finset.disjoint_left]; intro w h1 h2
            exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
          have hd_Iu1_u2 : Disjoint (I ∪ {u₁}) {u₂} := by
            rw [← hPu₁, ← hRu₂, Finset.disjoint_left]; intro w h1 h2
            rcases Finset.mem_union.mp h1 with hi | hp
            · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp hi).1
            · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp hp).1
          rw [ebtw_union_right tail head {z₀} (I ∪ {u₁}) {u₂} hd_Iu1_u2
                (Finset.disjoint_union_right.mpr ⟨hd_zI, hd_zu1⟩) hd_zu2,
              ebtw_union_right tail head {z₀} I {u₁} hd_Iu1 hd_zI hd_zu1]
        have heb1_u1 := theorem_A tail head β z₀ dir₀ hV hV4 hih hno hpos u₁ hu₁z hdu₁
        have heb1_u2 := theorem_A tail head β z₀ dir₀ hV hV4 hih hno hpos u₂ hu₂z hdu₂
        rw [ebtw_comm] at hebIz1
        omega
  -- Now deduce 4 ≤ deg {z₀} ≤ 5 and all neighbors have (5, 1) with ebtw = 1!
  have hnb_prop : ∀ v : V, v ≠ z₀ → 1 ≤ ebtw tail head {z₀} {v} →
      deg tail head {v} = 5 ∧ β v = 1 ∧ ebtw tail head {z₀} {v} = 1 := by
    intro v hvz heb1
    have hne6 := hno6 v hvz heb1
    have hdb := pos_deg_beta_of_tight tail head β v
      (claim2_all_tight tail head β z₀ dir₀ hV hV4 hih hno v hvz) (hpos v hvz)
    rcases hdb with ⟨h5, hb1⟩ | ⟨h6, _⟩
    · have hle1 := theorem_A tail head β z₀ dir₀ hV hV4 hih hno hpos v hvz h5
      exact ⟨h5, hb1, by omega⟩
    · exact absurd h6 hne6
  have hdz_ge4 : 4 ≤ deg tail head {z₀} := by
    by_contra hlt
    have hdz3 : deg tail head {z₀} = 3 := by omega
    have hpos_cut : 0 < (cut tail head {z₀}).card := by dsimp [deg] at hdz3; omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos_cut
    have hinc : tail e = z₀ ∨ head e = z₀ := by
      simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at he
      tauto
    let v := otherEnd tail head z₀ e
    have hvz : v ≠ z₀ := (otherEnd_spec tail head hV.loopless hinc).1
    have heb1 : 1 ≤ ebtw tail head {z₀} {v} := by
      rw [ebtw_singletons]
      refine Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rcases (otherEnd_spec tail head hV.loopless hinc).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
      · exact Or.inl ⟨ht, hh⟩
      · exact Or.inr ⟨ht, hh⟩
    have h6 := ((hbounds v hvz heb1).2.2 hdz3).1
    exact hno6 v hvz heb1 h6
  exact ⟨hdz_ge4, hdz_le5, hnb_prop⟩

private lemma opX_arith (d eb b : ℕ) (beta : ZMod 3)
    (hb_le : b ≤ eb) (heb_le : eb ≤ 4) (hb2 : b ≤ 2)
    (hbig : 6 + tauAbs d beta ≤ d)
    (h2eb : 2 * eb ≤ d + 5)
    (hbig_v : 6 + tauAbs (d + 5 - 2 * eb) (beta + 1) ≤ d + 5 - 2 * eb)
    (hfail : ¬ (4 + tauAbs (d - b) (beta - (b : ZMod 3)) ≤ d - b)) :
    b = 2 ∧
      ((d = 6 ∧ beta = 0 ∧ eb = 2) ∨
       (d = 7 ∧ beta = 2 ∧ eb = 2) ∨
       (d = 7 ∧ beta = 2 ∧ eb = 3)) := by
  have hta_le := tauAbs_le_three (d - b) (beta - (b : ZMod 3))
  have hb_eq2 : b = 2 := by
    by_contra hne
    have h01 : b = 0 ∨ b = 1 := by omega
    rcases h01 with rfl | rfl
    · simp only [Nat.sub_zero, Nat.cast_zero, sub_zero] at hfail
      omega
    · simp only [Nat.cast_one] at hfail
      have hst := (tauAbs_step_sub_one d beta (by omega)).2
      omega
  subst hb_eq2
  have hd_cases : d = 6 ∨ d = 7 ∨ d = 8 := by omega
  have heb_cases : eb = 2 ∨ eb = 3 ∨ eb = 4 := by omega
  rcases hd_cases with rfl | rfl | rfl <;>
  rcases zmod3_cases beta with rfl | rfl | rfl <;>
  rcases heb_cases with rfl | rfl | rfl <;>
  · first
    | exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    | exact ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    | exact ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
    | (exfalso; revert hbig hbig_v hfail; decide)

private lemma c1_arith_Ua (dA dB dI dU : ℕ) (bA bB bI bU : ZMod 3)
    (hA : (dA = 6 ∧ bA = 0) ∨ (dA = 7 ∧ bA = 2))
    (hB : (dB = 6 ∧ bB = 0) ∨ (dB = 7 ∧ bB = 2))
    (hI : (dI = 5 ∧ bI = 1) ∨ (dI = 6 ∧ bI = 2) ∨ 6 + tauAbs dI bI ≤ dI)
    (hU : 9 ≤ dU ∧ 6 + tauAbs (dU - 3) (bU + 1) ≤ dU - 3)
    (hsum : dI + dU ≤ dA + dB)
    (hpar : (dI + dU) % 2 = (dA + dB) % 2)
    (hb : bI + bU = bA + bB) : False := by
  have hdI_ge5 : 5 ≤ dI := by rcases hI with ⟨h, _⟩ | ⟨h, _⟩ | h <;> omega
  have hdU_ge9 : 9 ≤ dU := hU.1
  rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · omega
  · omega
  · omega
  · have hdI5 : dI = 5 := by omega
    have hdU9 : dU = 9 := by omega
    subst hdI5; subst hdU9
    have hbI1 : bI = 1 := by
      rcases hI with ⟨_, h1⟩ | ⟨h6, _⟩ | h6
      · exact h1
      · omega
      · omega
    subst hbI1
    have hbU0 : bU = 0 := by
      rcases zmod3_cases bU with rfl | rfl | rfl
      · rfl
      · exfalso; revert hb; decide
      · exfalso; revert hb; decide
    subst hbU0
    have h6 := hU.2
    revert h6; decide

private lemma c1_arith_Ub (dA dB dI dU : ℕ) (bA bB bI bU : ZMod 3)
    (hA : (dA = 6 ∧ bA = 0) ∨ (dA = 7 ∧ bA = 2))
    (hB : (dB = 6 ∧ bB = 0) ∨ (dB = 7 ∧ bB = 2))
    (hI : (dI = 5 ∧ bI = 1) ∨ (dI = 6 ∧ bI = 2) ∨ 6 + tauAbs dI bI ≤ dI)
    (hU : (dU = 7 ∧ bU = 1) ∨ (dU = 8 ∧ bU = 0))
    (hsum : dI + dU ≤ dA + dB)
    (hpar : (dI + dU) % 2 = (dA + dB) % 2)
    (hb : bI + bU = bA + bB) : False := by
  have hdI_ge5 : 5 ≤ dI := by rcases hI with ⟨h, _⟩ | ⟨h, _⟩ | h <;> omega
  have hdI_le7 : dI ≤ 7 := by
    rcases hA with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hB with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      rcases hU with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hdI_cases : dI = 5 ∨ dI = 6 ∨ dI = 7 := by omega
  rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hU with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hdI_cases with rfl | rfl | rfl <;>
  rcases zmod3_cases bI with rfl | rfl | rfl <;>
  · revert hI hsum hpar hb; decide

private lemma c2_arith (dA dB dI dU dP dR : ℕ) (bA bB bI bU bP bR : ZMod 3)
    (hA : (dA = 6 ∧ bA = 0) ∨ (dA = 7 ∧ bA = 2))
    (hB : (dB = 6 ∧ bB = 0) ∨ (dB = 7 ∧ bB = 2))
    (hI : (dI = 5 ∧ bI = 1) ∨ (dI = 6 ∧ bI = 2) ∨ 6 + tauAbs dI bI ≤ dI)
    (hU1 : 6 + tauAbs dU bU ≤ dU)
    (hU2 : 7 + tauAbs (dU - 1) (bU + 1) ≤ dU)
    (hP : (dP = 5 ∧ bP = 1) ∨ (dP = 6 ∧ bP = 2) ∨ 6 + tauAbs dP bP ≤ dP)
    (hR : (dR = 5 ∧ bR = 1) ∨ (dR = 6 ∧ bR = 2) ∨ 6 + tauAbs dR bR ≤ dR)
    (hsumIU : dI + dU ≤ dA + dB)
    (hparIU : (dI + dU) % 2 = (dA + dB) % 2)
    (hbIU : bI + bU = bA + bB)
    (hsumPR : dP + dR + 2 ≤ dA + dB)
    (hparP : dP % 2 = (dA + dI) % 2)
    (hparR : dR % 2 = (dB + dI) % 2)
    (hbP : bI + bP = bA)
    (hbR : bI + bR = bB) :
    dU = 7 ∧ bU = 2 := by
  have hdI_ge5 : 5 ≤ dI := by rcases hI with ⟨h, _⟩ | ⟨h, _⟩ | h <;> omega
  have hdP_ge5 : 5 ≤ dP := by rcases hP with ⟨h, _⟩ | ⟨h, _⟩ | h <;> omega
  have hdR_ge5 : 5 ≤ dR := by rcases hR with ⟨h, _⟩ | ⟨h, _⟩ | h <;> omega
  have hdA_le7 : dA ≤ 7 := by rcases hA with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hdB_le7 : dB ≤ 7 := by rcases hB with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hdU_ge7 : 7 ≤ dU := by omega
  have hdI_le7 : dI ≤ 7 := by omega
  have hdU_le9 : dU ≤ 9 := by omega
  have hdP_le7 : dP ≤ 7 := by omega
  have hdR_le7 : dR ≤ 7 := by omega
  have hI_c : dI = 5 ∨ dI = 6 ∨ dI = 7 := by omega
  have hU_c : dU = 7 ∨ dU = 8 ∨ dU = 9 := by omega
  have hP_c : dP = 5 ∨ dP = 6 ∨ dP = 7 := by omega
  have hR_c : dR = 5 ∨ dR = 6 ∨ dR = 7 := by omega
  have h1 : ∀ (dI' : ℕ) (bI' : ZMod 3),
      (dI' = 5 ∨ dI' = 6 ∨ dI' = 7) →
      ((dI' = 5 ∧ bI' = 1) ∨ (dI' = 6 ∧ bI' = 2) ∨ 6 + tauAbs dI' bI' ≤ dI') →
      ((dI' = 5 ∧ bI' = 1) ∨ (dI' = 6 ∧ bI' = 0) ∨ (dI' = 6 ∧ bI' = 2) ∨
       (dI' = 7 ∧ bI' = 1) ∨ (dI' = 7 ∧ bI' = 2)) := by
    intro d' b' hd' hvalid
    rcases hd' with rfl | rfl | rfl <;> rcases zmod3_cases b' with rfl | rfl | rfl <;>
      revert hvalid <;> decide
  have hI_s := h1 dI bI hI_c hI
  have hP_s := h1 dP bP hP_c hP
  have hR_s := h1 dR bR hR_c hR
  -- First eliminate all cases where (dU, bU) ≠ (7, 2)
  have hU_s : (dU = 7 ∧ bU = 2) ∨ (dU = 8 ∧ bU = 0) ∨ (dU = 8 ∧ bU = 1) ∨
      (dU = 9 ∧ bU = 0) ∨ (dU = 9 ∧ bU = 1) ∨ (dU = 9 ∧ bU = 2) := by
    rcases hU_c with rfl | rfl | rfl <;> rcases zmod3_cases bU with rfl | rfl | rfl <;>
      first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
      | (exfalso; revert hU1 hU2; decide)
  rcases hU_s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  all_goals
    exfalso
    rcases hA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hI_s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first
    | (revert hsumIU hparIU hbIU; decide)
    | (rcases hP_s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
       rcases hR_s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
         (revert hsumPR hparP hparR hbP hbR; decide))

private lemma theorem_C {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool)
    (hV : ValidInst V E tail head β z₀ dir₀) (hV4 : 4 ≤ Fintype.card V)
    (hih : IH (Fintype.card V) (intEdges tail head z₀) (deg tail head {z₀}))
    (hno : ¬ ∃ dir : E → Bool, Extends tail head β z₀ dir₀ dir)
    (hpos : ∀ v : V, v ≠ z₀ → tau (deg tail head {v}) (β v) = 1 ∨ tau (deg tail head {v}) (β v) = 2) :
    False := by
  classical
  have ⟨hall_out, hbz, _, _⟩ := claim5_z0_all_out tail head β z₀ dir₀ hV hV4 hih hno hpos
  have ⟨hdz_ge4, hdz_le5, hnb_prop⟩ := theorem_B tail head β z₀ dir₀ hV hV4 hih hno hpos
  -- Pick a neighbor v of z₀
  have hpos_cut : 0 < (cut tail head {z₀}).card := by dsimp [deg] at hdz_ge4; omega
  obtain ⟨e₀, he₀_cut⟩ := Finset.card_pos.mp hpos_cut
  have he₀_incz : tail e₀ = z₀ ∨ head e₀ = z₀ := by
    simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at he₀_cut
    tauto
  set v : V := otherEnd tail head z₀ e₀
  have hvz : v ≠ z₀ := (otherEnd_spec tail head hV.loopless he₀_incz).1
  have hinc₀ : tail e₀ = v ∨ head e₀ = v := by
    rcases (otherEnd_spec tail head hV.loopless he₀_incz).2 with ⟨_, hh⟩ | ⟨_, ht⟩
    · exact Or.inr hh
    · exact Or.inl ht
  have hx0z : otherEnd tail head v e₀ = z₀ := by
    rcases (otherEnd_spec tail head hV.loopless he₀_incz).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · rcases (otherEnd_spec tail head hV.loopless hinc₀).2 with ⟨ht', _⟩ | ⟨_, ht'⟩
      · exact absurd (ht'.symm.trans ht) hvz
      · exact ht'.symm.trans ht
    · rcases (otherEnd_spec tail head hV.loopless hinc₀).2 with ⟨_, hh'⟩ | ⟨hh', _⟩
      · exact hh'.symm.trans hh
      · exact absurd (hh'.symm.trans hh) hvz
  have heb_zv_pos : 1 ≤ ebtw tail head {z₀} {v} := by
    rw [ebtw_singletons]
    refine Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rcases (otherEnd_spec tail head hV.loopless he₀_incz).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
    · exact Or.inl ⟨ht, hh⟩
    · exact Or.inr ⟨ht, hh⟩
  have ⟨hdv5, hbv1, heb_zv1⟩ := hnb_prop v hvz heb_zv_pos
  -- Enumerate the 5 edges incident to v: e₀ (to z₀) and e₁, e₂, e₃, e₄ (not to z₀)
  let Inc : Finset E := Finset.univ.filter (fun e => tail e = v ∨ head e = v)
  have hInc_card : Inc.card = 5 := by
    rw [← deg_singleton_eq_inc tail head hV.loopless v]; exact hdv5
  have he₀ : e₀ ∈ Inc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc₀⟩
  have herase_card : (Inc.erase e₀).card = 4 := by
    rw [Finset.card_erase_of_mem he₀, hInc_card]
  obtain ⟨e₁, he₁_er⟩ := Finset.card_pos.mp (by omega : 0 < (Inc.erase e₀).card)
  have herase3 : ((Inc.erase e₀).erase e₁).card = 3 := by
    rw [Finset.card_erase_of_mem he₁_er, herase_card]
  obtain ⟨e₂, e₃, e₄, h23, h24, h34, h3eq⟩ := Finset.card_eq_three.mp herase3
  have he₁ : e₁ ∈ Inc := Finset.mem_of_mem_erase he₁_er
  have h01 : e₀ ≠ e₁ := (Finset.mem_erase.mp he₁_er).1.symm
  have he₂_er : e₂ ∈ (Inc.erase e₀).erase e₁ := by rw [h3eq]; simp
  have he₃_er : e₃ ∈ (Inc.erase e₀).erase e₁ := by rw [h3eq]; simp
  have he₄_er : e₄ ∈ (Inc.erase e₀).erase e₁ := by rw [h3eq]; simp
  have h12 : e₁ ≠ e₂ := (Finset.mem_erase.mp he₂_er).1.symm
  have h13 : e₁ ≠ e₃ := (Finset.mem_erase.mp he₃_er).1.symm
  have h14 : e₁ ≠ e₄ := (Finset.mem_erase.mp he₄_er).1.symm
  have h02 : e₀ ≠ e₂ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase he₂_er)).1.symm
  have h03 : e₀ ≠ e₃ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase he₃_er)).1.symm
  have h04 : e₀ ≠ e₄ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase he₄_er)).1.symm
  have he₂ : e₂ ∈ Inc := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he₂_er)
  have he₃ : e₃ ∈ Inc := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he₃_er)
  have he₄ : e₄ ∈ Inc := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he₄_er)
  have hInc_eq : ∀ e : E, e ∈ Inc ↔ e = e₀ ∨ e = e₁ ∨ e = e₂ ∨ e = e₃ ∨ e = e₄ := by
    intro e
    constructor
    · intro hm
      by_cases h0 : e = e₀
      · exact Or.inl h0
      · by_cases h1 : e = e₁
        · exact Or.inr (Or.inl h1)
        · have hm' : e ∈ ({e₂, e₃, e₄} : Finset E) := by
            rw [← h3eq]; exact Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, hm⟩⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm'; tauto
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> assumption
  have hinc₁ : tail e₁ = v ∨ head e₁ = v := (Finset.mem_filter.mp he₁).2
  have hinc₂ : tail e₂ = v ∨ head e₂ = v := (Finset.mem_filter.mp he₂).2
  have hinc₃ : tail e₃ = v ∨ head e₃ = v := (Finset.mem_filter.mp he₃).2
  have hinc₄ : tail e₄ = v ∨ head e₄ = v := (Finset.mem_filter.mp he₄).2
  set x₁ := otherEnd tail head v e₁
  set x₂ := otherEnd tail head v e₂
  set x₃ := otherEnd tail head v e₃
  set x₄ := otherEnd tail head v e₄
  -- Since ebtw {z₀} {v} = 1, none of e₁..e₄ go to z₀
  have hother_nz : ∀ e ∈ Inc, e ≠ e₀ → otherEnd tail head v e ≠ z₀ := by
    intro e hm hne hz
    have hsub : ({e₀, e} : Finset E) ⊆ Finset.univ.filter (fun e' =>
        (tail e' = z₀ ∧ head e' = v) ∨ (tail e' = v ∧ head e' = z₀)) := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases (otherEnd_spec tail head hV.loopless hinc₀).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
        · exact Or.inr ⟨ht, hh.trans hx0z⟩
        · exact Or.inl ⟨ht.trans hx0z, hh⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases (otherEnd_spec tail head hV.loopless (Finset.mem_filter.mp hm).2).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
        · exact Or.inr ⟨ht, hh.trans hz⟩
        · exact Or.inl ⟨ht.trans hz, hh⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne.symm, ← ebtw_singletons] at hc
    omega
  have hx1z : x₁ ≠ z₀ := hother_nz e₁ he₁ h01.symm
  have hx2z : x₂ ≠ z₀ := hother_nz e₂ he₂ h02.symm
  have hx3z : x₃ ≠ z₀ := hother_nz e₃ he₃ h03.symm
  have hx4z : x₄ ≠ z₀ := hother_nz e₄ he₄ h04.symm
  -- Claim 1 on {v, x} gives ebtw {v} {x} ≤ 1 for every x ∉ {z₀, v}, so x₁..x₄ are pairwise distinct!
  have heb_vx_le1 : ∀ x : V, x ≠ z₀ → x ≠ v → ebtw tail head {v} {x} ≤ 1 := by
    intro x hxz hxv
    have hdisj : Disjoint ({v} : Finset V) {x} := Finset.disjoint_singleton.mpr hxv.symm
    have hcard2 : ({v} ∪ {x} : Finset V).card = 2 := by
      rw [Finset.card_union_of_disjoint hdisj]; simp
    have hc2 : 2 ≤ (Finset.univ \ (({v} : Finset V) ∪ {x})).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard2]; omega
    have hbig := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno ({v} ∪ {x}) (by omega)
      (by simp [hvz.symm, hxz.symm]) hc2
    have hdu := deg_disjoint_union tail head hdisj
    have hbu := bsum_disjoint_union β hdisj
    simp only [bsum, Finset.sum_singleton] at hbu
    have hdb := pos_deg_beta_of_tight tail head β x
      (claim2_all_tight tail head β z₀ dir₀ hV hV4 hih hno x hxz) (hpos x hxz)
    rcases hdb with ⟨hdx5, hbx1⟩ | ⟨hdx6, hbx2⟩
    · rw [hdv5, hdx5] at hdu
      have hbu2 : bsum β ({v} ∪ {x}) = 2 := by
        rw [bsum_disjoint_union β hdisj]; simp [bsum, hbv1, hbx1]; decide
      have hta : tauAbs (deg tail head ({v} ∪ {x})) (bsum β ({v} ∪ {x})) = 2 := by
        have hmod : deg tail head ({v} ∪ {x}) % 2 = 0 % 2 := by omega
        rw [hbu2]; unfold tauAbs
        rw [tau_eq_of_mod _ 0 _ 2 hmod rfl]; decide
      omega
    · rw [hdv5, hdx6] at hdu
      have hbu0 : bsum β ({v} ∪ {x}) = 0 := by
        rw [bsum_disjoint_union β hdisj]; simp [bsum, hbv1, hbx2]; decide
      have hta : tauAbs (deg tail head ({v} ∪ {x})) (bsum β ({v} ∪ {x})) = 3 := by
        have hmod : deg tail head ({v} ∪ {x}) % 2 = 1 % 2 := by omega
        rw [hbu0]; unfold tauAbs
        rw [tau_eq_of_mod _ 1 _ 0 hmod rfl]; decide
      omega
  have hother_inj : ∀ e e' : E, e ∈ Inc → e' ∈ Inc → e ≠ e' →
      otherEnd tail head v e ≠ z₀ → otherEnd tail head v e ≠ otherEnd tail head v e' := by
    intro e e' hm hm' hne hnz heq
    set x := otherEnd tail head v e
    have hxv : x ≠ v := (otherEnd_spec tail head hV.loopless (Finset.mem_filter.mp hm).2).1
    have hle1 := heb_vx_le1 x hnz hxv
    have hsub : ({e, e'} : Finset E) ⊆ Finset.univ.filter (fun a =>
        (tail a = v ∧ head a = x) ∨ (tail a = x ∧ head a = v)) := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases (otherEnd_spec tail head hV.loopless (Finset.mem_filter.mp hm).2).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
        · exact Or.inl ⟨ht, hh⟩
        · exact Or.inr ⟨ht, hh⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases (otherEnd_spec tail head hV.loopless (Finset.mem_filter.mp hm').2).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩
        · exact Or.inl ⟨ht, hh.trans heq.symm⟩
        · exact Or.inr ⟨ht.trans heq.symm, hh⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne, ← ebtw_singletons] at hc
    omega
  have hx12 : x₁ ≠ x₂ := hother_inj e₁ e₂ he₁ he₂ h12 hx1z
  have hx13 : x₁ ≠ x₃ := hother_inj e₁ e₃ he₁ he₃ h13 hx1z
  have hx14 : x₁ ≠ x₄ := hother_inj e₁ e₄ he₁ he₄ h14 hx1z
  have hx23 : x₂ ≠ x₃ := hother_inj e₂ e₃ he₂ he₃ h23 hx2z
  have hx24 : x₂ ≠ x₄ := hother_inj e₂ e₄ he₂ he₄ h24 hx2z
  have hx34 : x₃ ≠ x₄ := hother_inj e₃ e₄ he₃ he₄ h34 hx3z
  -- Exact formula for ebtw A {v} when z₀ ∉ A and v ∉ A
  have heb_Av_eq : ∀ A : Finset V, z₀ ∉ A → v ∉ A →
      ebtw tail head A {v} =
        (if x₁ ∈ A then 1 else 0) + (if x₂ ∈ A then 1 else 0) +
        (if x₃ ∈ A then 1 else 0) + (if x₄ ∈ A then 1 else 0) := by
    intro A hzA hvA
    have hfilt : Finset.univ.filter (fun e : E => (tail e ∈ A ∧ head e ∈ ({v} : Finset V)) ∨
        (tail e ∈ ({v} : Finset V) ∧ head e ∈ A)) =
        Inc.filter (fun e => e ∈ cut tail head A) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Inc, cut]
      constructor
      · rintro (⟨ht, hh⟩ | ⟨ht, hh⟩)
        · exact ⟨Or.inr hh, Or.inl ⟨ht, by rw [hh]; exact hvA⟩⟩
        · exact ⟨Or.inl ht, Or.inr ⟨by rw [ht]; exact hvA, hh⟩⟩
      · rintro ⟨(ht | hh), (⟨htA, hhA⟩ | ⟨htA, hhA⟩)⟩
        · exact absurd (ht ▸ htA) hvA
        · exact Or.inr ⟨ht, hhA⟩
        · exact Or.inl ⟨htA, hh⟩
        · exact absurd (hh ▸ hhA) hvA
    have hInc5 : Inc = insert e₀ (insert e₁ (insert e₂ (insert e₃ {e₄}))) := by
      ext e; simp only [hInc_eq, Finset.mem_insert, Finset.mem_singleton]
    dsimp [ebtw]; rw [hfilt, Finset.card_filter, hInc5,
      Finset.sum_insert (by simp [h01, h02, h03, h04]),
      Finset.sum_insert (by simp [h12, h13, h14]),
      Finset.sum_insert (by simp [h23, h24]),
      Finset.sum_insert (by simp [h34]),
      Finset.sum_singleton]
    have hmem : ∀ (e : E) (hinc : tail e = v ∨ head e = v),
        (e ∈ cut tail head A) ↔ otherEnd tail head v e ∈ A := by
      intro e hinc
      simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases (otherEnd_spec tail head hV.loopless hinc).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;>
        rw [ht, hh] <;> simp [hvA]
    have m0 := hmem e₀ hinc₀; rw [hx0z] at m0
    have m1 := hmem e₁ hinc₁
    have m2 := hmem e₂ hinc₂
    have m3 := hmem e₃ hinc₃
    have m4 := hmem e₄ hinc₄
    simp only [m0, m1, m2, m3, m4, hzA, ↓reduceIte, zero_add, x₁, x₂, x₃, x₄]; ring
  -- Valid-set characterization for any nonempty X ⊆ V \ {z₀} with 2 ≤ |V \ X|
  have hvalid_set : ∀ X : Finset V, X.Nonempty → z₀ ∉ X → 2 ≤ (Finset.univ \ X).card →
      (deg tail head X = 5 ∧ bsum β X = 1) ∨
      (deg tail head X = 6 ∧ bsum β X = 2) ∨
      6 + tauAbs (deg tail head X) (bsum β X) ≤ deg tail head X := by
    intro X hXne hzX hcX
    by_cases hX1 : X.card = 1
    · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hX1
      have hwz : w ≠ z₀ := fun h => hzX (by simp [h])
      have hdb := pos_deg_beta_of_tight tail head β w
        (claim2_all_tight tail head β z₀ dir₀ hV hV4 hih hno w hwz) (hpos w hwz)
      simp only [bsum, Finset.sum_singleton]
      rcases hdb with ⟨h5, hb1⟩ | ⟨h6, hb2⟩
      · exact Or.inl ⟨h5, hb1⟩
      · exact Or.inr (Or.inl ⟨h6, hb2⟩)
    · have hX2 : 2 ≤ X.card := by have := Finset.card_pos.mpr hXne; omega
      exact Or.inr (Or.inr (claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno X hX2 hzX hcX))
  let IsBlocker : Finset V → Prop := fun A =>
    z₀ ∉ A ∧ v ∉ A ∧ 2 ≤ A.card ∧ 2 ≤ (Finset.univ \ (A ∪ {v})).card ∧
    ((deg tail head A = 6 ∧ bsum β A = 0 ∧ ebtw tail head A {v} = 2) ∨
     (deg tail head A = 7 ∧ bsum β A = 2 ∧ ebtw tail head A {v} = 2) ∨
     (deg tail head A = 7 ∧ bsum β A = 2 ∧ ebtw tail head A {v} = 3))
  -- Operation X blocker lemma for any permutation (a₁, a₂, a₃, a₄) of (e₁, e₂, e₃, e₄)
  have hblocker : ∀ (a₁ a₂ a₃ a₄ : E),
      a₁ ∈ Inc → a₂ ∈ Inc → a₃ ∈ Inc → a₄ ∈ Inc →
      e₀ ≠ a₁ → e₀ ≠ a₂ → e₀ ≠ a₃ → e₀ ≠ a₄ →
      a₁ ≠ a₂ → a₁ ≠ a₃ → a₁ ≠ a₄ → a₂ ≠ a₃ → a₂ ≠ a₄ → a₃ ≠ a₄ →
      (∀ e : E, e ∈ Inc ↔ e = e₀ ∨ e = a₁ ∨ e = a₂ ∨ e = a₃ ∨ e = a₄) →
      ∃ A : Finset V, IsBlocker A ∧ otherEnd tail head v a₃ ∈ A ∧ otherEnd tail head v a₄ ∈ A := by
    intro a₁ a₂ a₃ a₄ ha₁ ha₂ ha₃ ha₄ h0a1 h0a2 h0a3 h0a4 ha12 ha13 ha14 ha23 ha24 ha34 hEqA
    have hi1 : tail a₁ = v ∨ head a₁ = v := (Finset.mem_filter.mp ha₁).2
    have hi2 : tail a₂ = v ∨ head a₂ = v := (Finset.mem_filter.mp ha₂).2
    have hi3 : tail a₃ = v ∨ head a₃ = v := (Finset.mem_filter.mp ha₃).2
    have hi4 : tail a₄ = v ∨ head a₄ = v := (Finset.mem_filter.mp ha₄).2
    have hnz1 : otherEnd tail head v a₁ ≠ z₀ := hother_nz a₁ ha₁ h0a1.symm
    have hnz2 : otherEnd tail head v a₂ ≠ z₀ := hother_nz a₂ ha₂ h0a2.symm
    have hnz3 : otherEnd tail head v a₃ ≠ z₀ := hother_nz a₃ ha₃ h0a3.symm
    have hnz4 : otherEnd tail head v a₄ ≠ z₀ := hother_nz a₄ ha₄ h0a4.symm
    have hne34 : otherEnd tail head v a₃ ≠ otherEnd tail head v a₄ :=
      hother_inj a₃ a₄ ha₃ ha₄ ha34 hnz3
    by_contra hnone
    push_neg at hnone
    have hroot_ok :
        let dz' := deg tail head {z₀} + 1 - if otherEnd tail head v a₃ = z₀ then 1 else 0
        let bz' := β z₀ - if otherEnd tail head v a₃ = z₀ then 1 else 0
        dz' ≤ 4 + tauAbs dz' bz' := by
      dsimp only; rw [if_neg hnz3, if_neg hnz3, Nat.sub_zero, sub_zero, hbz]
      have h45 : deg tail head {z₀} = 4 ∨ deg tail head {z₀} = 5 := by omega
      rcases h45 with h4 | h5
      · rw [h4]; decide
      · rw [h5]; decide
    have hcut_ok : ∀ A : Finset V, A.Nonempty → z₀ ∉ A → v ∉ A → 2 ≤ (Finset.univ \ (A ∪ {v})).card →
        let b := (if otherEnd tail head v a₃ ∈ A then 1 else 0) +
                 (if otherEnd tail head v a₄ ∈ A then 1 else 0)
        4 + tauAbs (deg tail head A - b) (bsum β A - (b : ZMod 3)) ≤ deg tail head A - b := by
      intro A hAne hzA hvA hcAv
      dsimp only
      set b := (if otherEnd tail head v a₃ ∈ A then 1 else 0) +
               (if otherEnd tail head v a₄ ∈ A then 1 else 0)
      have hcA : 2 ≤ (Finset.univ \ A).card :=
        hcAv.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left))
      by_cases hA1 : A.card = 1
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hA1
        have hwz : w ≠ z₀ := fun h => hzA (by simp [h])
        have hb_le1 : b ≤ 1 := by
          dsimp [b]
          by_cases h3 : otherEnd tail head v a₃ ∈ ({w} : Finset V) <;>
          by_cases h4 : otherEnd tail head v a₄ ∈ ({w} : Finset V)
          · exfalso
            exact hne34 ((Finset.mem_singleton.mp h3).trans (Finset.mem_singleton.mp h4).symm)
          · simp [h3, h4]
          · simp [h3, h4]
          · simp [h3, h4]
        have hb01 : b = 0 ∨ b = 1 := by omega
        rcases hb01 with hb0 | hb1
        · rw [hb0]; simp only [Nat.sub_zero, Nat.cast_zero, sub_zero]
          exact hV.cut_cond {w} hAne hzA hcA
        · rw [hb1]; simp only [Nat.cast_one, bsum, Finset.sum_singleton]
          have ht := claim2_all_tight tail head β z₀ dir₀ hV hV4 hih hno w hwz
          have hp := hpos w hwz
          have hposw : 0 < deg tail head {w} := by have := hV.cut_cond {w} hAne hzA hcA; omega
          have hg := tauAbs_sub_one_good (deg tail head {w}) (β w) hposw (hp.elim Or.inl (fun h => Or.inr (Or.inl h)))
          omega
      · have hA2 : 2 ≤ A.card := by have := Finset.card_pos.mpr hAne; omega
        by_contra hfail
        have hbig := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno A hA2 hzA hcA
        have hdisj_v : Disjoint A {v} := Finset.disjoint_singleton_right.mpr hvA
        have hAv2 : 2 ≤ (A ∪ {v}).card := hA2.trans (Finset.card_le_card Finset.subset_union_left)
        have hbig_v := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno (A ∪ {v}) hAv2
          (by simp [hzA, hvz.symm]) hcAv
        have hdAv := deg_disjoint_union tail head hdisj_v
        rw [hdv5] at hdAv
        have hbAv : bsum β (A ∪ {v}) = bsum β A + 1 := by
          rw [bsum_disjoint_union β hdisj_v]; simp [bsum, hbv1]
        have heb_le4 : ebtw tail head A {v} ≤ 4 := by
          rw [heb_Av_eq A hzA hvA]; split_ifs <;> omega
        have hb_le_eb : b ≤ ebtw tail head A {v} := by
          have hsub : ({a₃, a₄} : Finset E).filter (fun e => e ∈ cut tail head A) ⊆
              Finset.univ.filter (fun e : E => (tail e ∈ A ∧ head e ∈ ({v} : Finset V)) ∨
                (tail e ∈ ({v} : Finset V) ∧ head e ∈ A)) := by
            intro e he
            rcases Finset.mem_filter.mp he with ⟨hmem, hcut⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            have hinc : tail e = v ∨ head e = v := by rcases hmem with rfl | rfl <;> assumption
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases (Finset.mem_filter.mp hcut).2 with ⟨htA, hhA⟩ | ⟨htA, hhA⟩
            · rcases hinc with ht | hh
              · exact absurd (ht ▸ htA) hvA
              · exact Or.inl ⟨htA, Finset.mem_singleton.mpr hh⟩
            · rcases hinc with ht | hh
              · exact Or.inr ⟨Finset.mem_singleton.mpr ht, hhA⟩
              · exact absurd (hh ▸ hhA) hvA
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_filter, Finset.sum_pair ha34] at hcard
          have hm3 : (a₃ ∈ cut tail head A) ↔ otherEnd tail head v a₃ ∈ A := by
            simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases (otherEnd_spec tail head hV.loopless hi3).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;>
              rw [ht, hh] <;> simp [hvA]
          have hm4 : (a₄ ∈ cut tail head A) ↔ otherEnd tail head v a₄ ∈ A := by
            simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases (otherEnd_spec tail head hV.loopless hi4).2 with ⟨ht, hh⟩ | ⟨hh, ht⟩ <;>
              rw [ht, hh] <;> simp [hvA]
          rw [if_congr hm3 rfl rfl, if_congr hm4 rfl rfl] at hcard
          exact hcard
        have hdAv_eq : deg tail head (A ∪ {v}) = deg tail head A + 5 - 2 * ebtw tail head A {v} := by omega
        rw [hdAv_eq, hbAv] at hbig_v
        have ⟨hb2, hblock⟩ := opX_arith (deg tail head A) (ebtw tail head A {v}) b (bsum β A)
          hb_le_eb heb_le4 (by dsimp [b]; split_ifs <;> omega) hbig (by omega) hbig_v hfail
        have h3A : otherEnd tail head v a₃ ∈ A := by
          by_contra h3; dsimp [b] at hb2; rw [if_neg h3] at hb2; split_ifs at hb2 <;> omega
        have h4A : otherEnd tail head v a₄ ∈ A := by
          by_contra h4; dsimp [b] at hb2; rw [if_neg h4] at hb2; split_ifs at hb2 <;> omega
        exact hnone A ⟨hzA, hvA, hA2, hcAv, hblock⟩ h3A h4A
    apply hno
    have hV' := opX_delete_valid tail head β z₀ dir₀ hV hV4 hall_out v hvz hdv5 hbv1
      Inc rfl e₀ a₁ a₂ a₃ a₄ he₀ ha₁ ha₂ ha₃ ha₄ hinc₀ hi1 hi2 hi3 hi4
      h0a1 h0a2 h0a3 h0a4 ha12 ha13 ha14 ha23 ha24 ha34 hEqA hx0z hnz1 hnz2 hnz4 hroot_ok hcut_ok
    have hcardV' : Fintype.card {w : V // w ≠ v} < Fintype.card V := by
      rw [Fintype.card_subtype]
      have hf : Finset.univ.filter (fun w : V => w ≠ v) = Finset.univ.erase v := by ext w; simp
      rw [hf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
    obtain ⟨dir', hdir'⟩ := hih _ _ _ _ _ _ _ hV' (Or.inl hcardV')
    exact opX_delete_reconstruct tail head β z₀ dir₀ hV.loopless hall_out v hvz hbv1
      Inc rfl e₀ a₁ a₂ a₃ a₄ he₀ ha₁ ha₂ ha₃ ha₄ hinc₀ hi1 hi2 hi3 hi4
      h0a1 h0a2 h0a3 h0a4 ha12 ha13 ha14 ha23 ha24 ha34 hEqA hx0z hnz1 hnz2 hnz4 dir' hdir'
  -- Lemma C1: Any two blockers A, B with x₁, x₂, x₃, x₄ ∈ A ∪ B are disjoint and have ebtw = 2!
  have hc1 : ∀ A B : Finset V, IsBlocker A → IsBlocker B →
      x₁ ∈ A ∪ B → x₂ ∈ A ∪ B → x₃ ∈ A ∪ B → x₄ ∈ A ∪ B →
      Disjoint A B ∧ ebtw tail head A {v} = 2 ∧ ebtw tail head B {v} = 2 := by
    intro A B hA hB hx1U hx2U hx3U hx4U
    rcases hA with ⟨hzA, hvA, hA2, hcAv, hA_ty⟩
    rcases hB with ⟨hzB, hvB, hB2, hcBv, hB_ty⟩
    let I := A ∩ B
    let U := A ∪ B
    have hzI : z₀ ∉ I := fun h => hzA (Finset.mem_inter.mp h).1
    have hvI : v ∉ I := fun h => hvA (Finset.mem_inter.mp h).1
    have hzU : z₀ ∉ U := by simp [U, hzA, hzB]
    have hvU : v ∉ U := by simp [U, hvA, hvB]
    have hebU : ebtw tail head U {v} = 4 := by
      rw [heb_Av_eq U hzU hvU]; simp [U, hx1U, hx2U, hx3U, hx4U]
    have hIU_eq := deg_inter_union_eq tail head A B
    change deg tail head I + deg tail head U + 2 * ebtw tail head (A \ B) (B \ A) =
      deg tail head A + deg tail head B at hIU_eq
    have hbIU := bsum_inter_union β A B
    have hA_db : (deg tail head A = 6 ∧ bsum β A = 0) ∨ (deg tail head A = 7 ∧ bsum β A = 2) := by
      rcases hA_ty with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    have hB_db : (deg tail head B = 6 ∧ bsum β B = 0) ∨ (deg tail head B = 7 ∧ bsum β B = 2) := by
      rcases hB_ty with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
    have hI_empty : I = ∅ := by
      by_contra hne
      have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      have hcI : 2 ≤ (Finset.univ \ I).card := by
        have hsub : ({z₀, v} : Finset V) ⊆ Finset.univ \ I := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by assumption⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hvz.symm] at this; exact this
      have hI_val := hvalid_set I hIne hzI hcI
      have hdisj_Uv : Disjoint U {v} := Finset.disjoint_singleton_right.mpr hvU
      have hdUv := deg_disjoint_union tail head hdisj_Uv
      rw [hdv5, hebU] at hdUv
      have hbUv : bsum β (U ∪ {v}) = bsum β U + 1 := by
        rw [bsum_disjoint_union β hdisj_Uv]; simp [bsum, hbv1]
      by_cases hcUv : 2 ≤ (Finset.univ \ (U ∪ {v})).card
      · have hUv2 : 2 ≤ (U ∪ {v}).card :=
          hA2.trans (Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_left))
        have hbig_Uv := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno (U ∪ {v}) hUv2
          (by simp [hzU, hvz.symm]) hcUv
        have hdUv_eq : deg tail head (U ∪ {v}) = deg tail head U - 3 := by omega
        rw [hdUv_eq, hbUv] at hbig_Uv
        exact c1_arith_Ua (deg tail head A) (deg tail head B) (deg tail head I) (deg tail head U)
          (bsum β A) (bsum β B) (bsum β I) (bsum β U) hA_db hB_db hI_val ⟨by omega, hbig_Uv⟩
          (by omega) (by omega) hbIU
      · have hcomplUv : Finset.univ \ (U ∪ {v}) = {z₀} := by
          have hz_in : z₀ ∈ Finset.univ \ (U ∪ {v}) :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hzU, hvz.symm]⟩
          have hc1' : (Finset.univ \ (U ∪ {v})).card = 1 := by
            have := Finset.card_pos.mpr ⟨z₀, hz_in⟩; omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1'
          rw [hw] at hz_in; rw [hw, (Finset.mem_singleton.mp hz_in).symm]
        have hdUv_z : deg tail head (U ∪ {v}) = deg tail head {z₀} := by
          rw [← hcomplUv, deg_compl]
        have hbUv_z : bsum β (U ∪ {v}) = -β z₀ := by
          have := bsum_compl β hV.sum_beta (U ∪ {v})
          rw [hcomplUv] at this
          have : β z₀ = -bsum β (U ∪ {v}) := by simpa [bsum] using this
          rw [this, neg_neg]
        have hU_db : (deg tail head U = 7 ∧ bsum β U = 1) ∨ (deg tail head U = 8 ∧ bsum β U = 0) := by
          have h45 : deg tail head {z₀} = 4 ∨ deg tail head {z₀} = 5 := by omega
          rcases h45 with h4 | h5
          · left
            refine ⟨by omega, ?_⟩
            have hbz1 : β z₀ = 1 := by rw [hbz, h4]; decide
            have : bsum β U + 1 = -1 := by rw [← hbUv, hbUv_z, hbz1]
            calc bsum β U = (bsum β U + 1) - 1 := by ring
              _ = -1 - 1 := by rw [this]
              _ = 1 := by decide
          · right
            refine ⟨by omega, ?_⟩
            have hbz2 : β z₀ = 2 := by rw [hbz, h5]; decide
            have : bsum β U + 1 = -2 := by rw [← hbUv, hbUv_z, hbz2]
            calc bsum β U = (bsum β U + 1) - 1 := by ring
              _ = -2 - 1 := by rw [this]
              _ = 0 := by decide
        exact c1_arith_Ub (deg tail head A) (deg tail head B) (deg tail head I) (deg tail head U)
          (bsum β A) (bsum β B) (bsum β I) (bsum β U) hA_db hB_db hI_val hU_db
          (by omega) (by omega) hbIU
    have hdisjAB : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hI_empty
    have heb_add : ebtw tail head U {v} = ebtw tail head A {v} + ebtw tail head B {v} := by
      rw [ebtw_comm, ebtw_union_right tail head {v} A B hdisjAB
        (Finset.disjoint_singleton_left.mpr hvA) (Finset.disjoint_singleton_left.mpr hvB),
        ebtw_comm, ebtw_comm _ _ {v} B]
    have hAge2 : 2 ≤ ebtw tail head A {v} := by
      rcases hA_ty with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
    have hBge2 : 2 ≤ ebtw tail head B {v} := by
      rcases hB_ty with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
    exact ⟨hdisjAB, by omega, by omega⟩
  -- Apply hblocker to the 4 pairs {x₁, x₂}, {x₃, x₄}, {x₁, x₃}, {x₂, x₄}
  obtain ⟨A₁₂, hA₁₂, hx1_12, hx2_12⟩ := hblocker e₃ e₄ e₁ e₂ he₃ he₄ he₁ he₂
    h03 h04 h01 h02 h34 h13.symm h23.symm h14.symm h24.symm h12
    (fun e => by rw [hInc_eq]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp))
  obtain ⟨A₃₄, hA₃₄, hx3_34, hx4_34⟩ := hblocker e₁ e₂ e₃ e₄ he₁ he₂ he₃ he₄
    h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 hInc_eq
  obtain ⟨A₁₃, hA₁₃, hx1_13, hx3_13⟩ := hblocker e₂ e₄ e₁ e₃ he₂ he₄ he₁ he₃
    h02 h04 h01 h03 h24 h12.symm h23 h14.symm h34.symm h13
    (fun e => by rw [hInc_eq]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp))
  obtain ⟨A₂₄, hA₂₄, hx2_24, hx4_24⟩ := hblocker e₁ e₃ e₂ e₄ he₁ he₃ he₂ he₄
    h01 h03 h02 h04 h13 h12 h14 h23.symm h34 h24
    (fun e => by rw [hInc_eq]; constructor <;> (rintro (rfl | rfl | rfl | rfl | rfl) <;> simp))
  have ⟨hdisj_12_34, heb_12, _⟩ := hc1 A₁₂ A₃₄ hA₁₂ hA₃₄
    (Finset.mem_union_left _ hx1_12) (Finset.mem_union_left _ hx2_12)
    (Finset.mem_union_right _ hx3_34) (Finset.mem_union_right _ hx4_34)
  have ⟨hdisj_13_24, heb_13, _⟩ := hc1 A₁₃ A₂₄ hA₁₃ hA₂₄
    (Finset.mem_union_left _ hx1_13) (Finset.mem_union_right _ hx2_24)
    (Finset.mem_union_left _ hx3_13) (Finset.mem_union_right _ hx4_24)
  -- Uncross A₁₂ and A₁₃!
  rcases hA₁₂ with ⟨hz12, hv12, h12_2, hc12v, h12_ty⟩
  rcases hA₁₃ with ⟨hz13, hv13, h13_2, hc13v, h13_ty⟩
  let I := A₁₂ ∩ A₁₃
  let U := A₁₂ ∪ A₁₃
  let P := A₁₂ \ A₁₃
  let R := A₁₃ \ A₁₂
  have hx1_I : x₁ ∈ I := Finset.mem_inter.mpr ⟨hx1_12, hx1_13⟩
  have hx2_not13 : x₂ ∉ A₁₃ := Finset.disjoint_right.mp hdisj_13_24 hx2_24
  have hx3_not12 : x₃ ∉ A₁₂ := Finset.disjoint_right.mp hdisj_12_34 hx3_34
  have hx4_not12 : x₄ ∉ A₁₂ := Finset.disjoint_right.mp hdisj_12_34 hx4_34
  have hx4_not13 : x₄ ∉ A₁₃ := Finset.disjoint_right.mp hdisj_13_24 hx4_24
  have hx2_P : x₂ ∈ P := Finset.mem_sdiff.mpr ⟨hx2_12, hx2_not13⟩
  have hx3_R : x₃ ∈ R := Finset.mem_sdiff.mpr ⟨hx3_13, hx3_not12⟩
  have hzI : z₀ ∉ I := fun h => hz12 (Finset.mem_inter.mp h).1
  have hzU : z₀ ∉ U := by simp [U, hz12, hz13]
  have hvU : v ∉ U := by simp [U, hv12, hv13]
  have hzP : z₀ ∉ P := fun h => hz12 (Finset.mem_sdiff.mp h).1
  have hzR : z₀ ∉ R := fun h => hz13 (Finset.mem_sdiff.mp h).1
  have hvP : v ∉ P := fun h => hv12 (Finset.mem_sdiff.mp h).1
  have hvR : v ∉ R := fun h => hv13 (Finset.mem_sdiff.mp h).1
  have hx4_notUv : x₄ ∉ U ∪ {v} := by
    have hx4v : x₄ ≠ v := (otherEnd_spec tail head hV.loopless hinc₄).1
    simp [U, hx4_not12, hx4_not13, hx4v]
  have hcUv : 2 ≤ (Finset.univ \ (U ∪ {v})).card := by
    have hsub : ({z₀, x₄} : Finset V) ⊆ Finset.univ \ (U ∪ {v}) := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hzU, hvz.symm]⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx4_notUv⟩
    have := Finset.card_le_card hsub; rw [Finset.card_pair hx4z.symm] at this; exact this
  have hcU : 2 ≤ (Finset.univ \ U).card :=
    hcUv.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_left))
  have hcI : 2 ≤ (Finset.univ \ I).card :=
    hcU.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.inter_subset_left.trans Finset.subset_union_left)))
  have hcP : 2 ≤ (Finset.univ \ P).card :=
    hcU.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.sdiff_subset.trans Finset.subset_union_left)))
  have hcR : 2 ≤ (Finset.univ \ R).card :=
    hcU.trans (Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.sdiff_subset.trans Finset.subset_union_right)))
  have hU2 : 2 ≤ U.card := h12_2.trans (Finset.card_le_card Finset.subset_union_left)
  have hU_big := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno U hU2 hzU hcU
  have hebU3 : ebtw tail head U {v} = 3 := by
    rw [heb_Av_eq U hzU hvU]
    have h1 : x₁ ∈ U := Finset.mem_union_left _ hx1_12
    have h2 : x₂ ∈ U := Finset.mem_union_left _ hx2_12
    have h3 : x₃ ∈ U := Finset.mem_union_right _ hx3_13
    have h4 : x₄ ∉ U := by simp [U, hx4_not12, hx4_not13]
    simp [h1, h2, h3, h4]
  have hdisj_Uv : Disjoint U {v} := Finset.disjoint_singleton_right.mpr hvU
  have hdUv := deg_disjoint_union tail head hdisj_Uv
  rw [hdv5, hebU3] at hdUv
  have hbUv : bsum β (U ∪ {v}) = bsum β U + 1 := by
    rw [bsum_disjoint_union β hdisj_Uv]; simp [bsum, hbv1]
  have hUv2 : 2 ≤ (U ∪ {v}).card := hU2.trans (Finset.card_le_card Finset.subset_union_left)
  have hUv_big := claim1_no_tight_cut tail head β z₀ dir₀ hV hih hno (U ∪ {v}) hUv2
    (by simp [hzU, hvz.symm]) hcUv
  have hdUv_eq : deg tail head (U ∪ {v}) = deg tail head U - 1 := by omega
  rw [hdUv_eq, hbUv] at hUv_big
  have hIU_eq := deg_inter_union_eq tail head A₁₂ A₁₃
  change deg tail head I + deg tail head U + 2 * ebtw tail head P R =
    deg tail head A₁₂ + deg tail head A₁₃ at hIU_eq
  have hbIU := bsum_inter_union β A₁₂ A₁₃
  have hPR_eq := deg_sdiff_eq tail head A₁₂ A₁₃
  change deg tail head P + deg tail head R + 2 * ebtw tail head I (Finset.univ \ U) =
    deg tail head A₁₂ + deg tail head A₁₃ at hPR_eq
  have hebI_compl : 1 ≤ ebtw tail head I (Finset.univ \ U) := by
    have hv_in : v ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvU⟩
    have hle := ebtw_mono_right tail head I {v} (Finset.univ \ U) (Finset.singleton_subset_iff.mpr hv_in)
    have hebIv : ebtw tail head I {v} = 1 := by
      rw [heb_Av_eq I hzI (fun h => hv12 (Finset.mem_inter.mp h).1)]
      have hx2I : x₂ ∉ I := fun h => hx2_not13 (Finset.mem_inter.mp h).2
      have hx3I : x₃ ∉ I := fun h => hx3_not12 (Finset.mem_inter.mp h).1
      have hx4I : x₄ ∉ I := fun h => hx4_not12 (Finset.mem_inter.mp h).1
      simp [hx1_I, hx2I, hx3I, hx4I]
    omega
  have hdisj_IP : Disjoint I P := by
    rw [Finset.disjoint_left]; intro w h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion_IP : I ∪ P = A₁₂ := by
    ext w; simp only [I, P, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h1 : w ∈ A₁₂ <;> by_cases h2 : w ∈ A₁₃ <;> simp [h1, h2]
  have hdisj_IR : Disjoint I R := by
    rw [Finset.disjoint_left]; intro w h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
  have hunion_IR : I ∪ R = A₁₃ := by
    ext w; simp only [I, R, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h1 : w ∈ A₁₂ <;> by_cases h2 : w ∈ A₁₃ <;> simp [h1, h2]
  have hdIP := deg_disjoint_union tail head hdisj_IP; rw [hunion_IP] at hdIP
  have hdIR := deg_disjoint_union tail head hdisj_IR; rw [hunion_IR] at hdIR
  have hbIP := bsum_disjoint_union β hdisj_IP; rw [hunion_IP] at hbIP
  have hbIR := bsum_disjoint_union β hdisj_IR; rw [hunion_IR] at hbIR
  have h12_db : (deg tail head A₁₂ = 6 ∧ bsum β A₁₂ = 0) ∨ (deg tail head A₁₂ = 7 ∧ bsum β A₁₂ = 2) := by
    rcases h12_ty with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have h13_db : (deg tail head A₁₃ = 6 ∧ bsum β A₁₃ = 0) ∨ (deg tail head A₁₃ = 7 ∧ bsum β A₁₃ = 2) := by
    rcases h13_ty with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have ⟨hdU7, hbU2⟩ := c2_arith (deg tail head A₁₂) (deg tail head A₁₃)
    (deg tail head I) (deg tail head U) (deg tail head P) (deg tail head R)
    (bsum β A₁₂) (bsum β A₁₃) (bsum β I) (bsum β U) (bsum β P) (bsum β R)
    h12_db h13_db (hvalid_set I ⟨x₁, hx1_I⟩ hzI hcI) hU_big (by omega)
    (hvalid_set P ⟨x₂, hx2_P⟩ hzP hcP) (hvalid_set R ⟨x₃, hx3_R⟩ hzR hcR)
    (by omega) (by omega) hbIU (by omega) (by omega) (by omega) hbIP.symm hbIR.symm
  -- U is a (7, 2, 3) blocker containing x₁, x₂, contradicting hc1 on (U, A₃₄)!
  have hU_blocker : IsBlocker U := ⟨hzU, hvU, hU2, hcUv, Or.inr (Or.inr ⟨hdU7, hbU2, hebU3⟩)⟩
  have ⟨_, hebU2, _⟩ := hc1 U A₃₄ hU_blocker hA₃₄
    (Finset.mem_union_left _ (Finset.mem_union_left _ hx1_12))
    (Finset.mem_union_left _ (Finset.mem_union_left _ hx2_12))
    (Finset.mem_union_right _ hx3_34)
    (Finset.mem_union_right _ hx4_34)
  omega

private lemma ltwz_thm_3_1 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (β : V → ZMod 3) (z₀ : V) (dir₀ : E → Bool)
    (hV : ValidInst V E tail head β z₀ dir₀) :
    ∃ dir : E → Bool, Extends tail head β z₀ dir₀ dir := by
  suffices hstrong : ∀ N M D : ℕ,
      ∀ (V' E' : Type) [Fintype V'] [Fintype E'] [DecidableEq V']
        (tail' head' : E' → V') (β' : V' → ZMod 3) (z' : V') (dir'₀ : E' → Bool),
      ValidInst V' E' tail' head' β' z' dir'₀ →
      Fintype.card V' = N → intEdges tail' head' z' = M → deg tail' head' {z'} = D →
      ∃ dir : E' → Bool, Extends tail' head' β' z' dir'₀ dir from
    hstrong (Fintype.card V) (intEdges tail head z₀) (deg tail head {z₀})
      V E tail head β z₀ dir₀ hV rfl rfl rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ihN =>
    intro M
    induction M using Nat.strong_induction_on with
    | h M ihM =>
      intro D
      induction D using Nat.strong_induction_on with
      | h D ihD =>
        intro V' E' _ _ _ tail' head' β' z' dir'₀ hV' hN hM hD
        by_cases h3 : Fintype.card V' = 3
        · exact base_card_three tail' head' β' z' dir'₀ hV' h3
        · have hV4 : 4 ≤ Fintype.card V' := by have := hV'.card_ge3; omega
          have hih : IH (Fintype.card V') (intEdges tail' head' z') (deg tail' head' {z'}) := by
            intro V'' E'' _ _ _ tail'' head'' β'' z'' dir''₀ hV'' hlt
            rcases hlt with hltN | ⟨heqN, hltM⟩ | ⟨heqN, heqM, hltD⟩
            · exact ihN (Fintype.card V'') (hN ▸ hltN) (intEdges tail'' head'' z'')
                (deg tail'' head'' {z''}) V'' E'' tail'' head'' β'' z'' dir''₀ hV'' rfl rfl rfl
            · exact ihM (intEdges tail'' head'' z'') (hM ▸ hltM) (deg tail'' head'' {z''})
                V'' E'' tail'' head'' β'' z'' dir''₀ hV'' (heqN.trans hN) rfl rfl
            · exact ihD (deg tail'' head'' {z''}) (hD ▸ hltD)
                V'' E'' tail'' head'' β'' z'' dir''₀ hV'' (heqN.trans hN) (heqM.trans hM) rfl
          by_contra hno
          rcases claim4_same_sign tail' head' β' z' dir'₀ hV' hV4 hih hno with hpos | hneg
          · exact theorem_C tail' head' β' z' dir'₀ hV' hV4 hih hno hpos
          · have hV'_neg := neg_inst_valid tail' head' β' z' dir'₀ hV'
            have hno_neg : ¬ ∃ dir : E' → Bool,
                Extends tail' head' (fun v => -β' v) z' (fun e => !dir'₀ e) dir := by
              rintro ⟨dir, hdz, hdn⟩
              apply hno
              refine ⟨fun e => !dir e, ?_, ?_⟩
              · intro e hez
                dsimp only
                have h := hdz e hez
                rw [h, Bool.not_not]
              · intro v
                rw [netOut_rev, hdn v, neg_neg]
            have hpos_neg : ∀ v : V', v ≠ z' →
                tau (deg tail' head' {v}) (-β' v) = 1 ∨ tau (deg tail' head' {v}) (-β' v) = 2 := by
              intro v hvz
              have h6 := tau_neg_mod6 (deg tail' head' {v}) (β' v)
              have hr := tau_range (deg tail' head' {v}) (-β' v)
              rcases h6 with ⟨q, hq⟩
              rcases hneg v hvz with h1 | h2
              · left; omega
              · right; omega
            exact theorem_C tail' head' (fun v => -β' v) z' (fun e => !dir'₀ e)
              hV'_neg hV4 hih hno_neg hpos_neg

/- Section 5: Tutte lifting from ZMod 3 flow to integer 3-flow -/

private def netFlowZ {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (g : E → ℤ) (v : V) : ℤ :=
  ∑ e : E, ((if head e = v then g e else 0) - (if tail e = v then g e else 0))

private lemma sum_netFlowZ_eq_zero {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (g : E → ℤ) :
    ∑ v : V, netFlowZ tail head g v = 0 := by
  dsimp [netFlowZ]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  simp [Finset.sum_sub_distrib]

private def ResStep {V E : Type} (tail head : E → V) (g : E → ℤ) (u w : V) : Prop :=
  ∃ e : E, (head e = u ∧ tail e = w ∧ 0 < g e) ∨ (tail e = u ∧ head e = w ∧ g e < 0)

private lemma tutte_lift_3 {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (g₀ : E → ℤ)
    (hbd₀ : ∀ e, 0 < |g₀ e| ∧ |g₀ e| < 3)
    (hmod₀ : ∀ v, (3 : ℤ) ∣ netFlowZ tail head g₀ v) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f := by
  classical
  let P : (E → ℤ) → Prop := fun g =>
    (∀ e, 0 < |g e| ∧ |g e| < 3) ∧ (∀ v, (3 : ℤ) ∣ netFlowZ tail head g v)
  let phi : (E → ℤ) → ℕ := fun g => ∑ v : V, (netFlowZ tail head g v).natAbs
  suffices hstrong : ∀ N : ℕ, ∀ g : E → ℤ, P g → phi g ≤ N →
      ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f from
    hstrong (phi g₀) g₀ ⟨hbd₀, hmod₀⟩ le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro g hg hphi
    by_cases h0 : phi g = 0
    · refine ⟨g, hg.1, fun v => ?_⟩
      have hv0 : (netFlowZ tail head g v).natAbs = 0 :=
        (Finset.sum_eq_zero_iff.mp h0) v (Finset.mem_univ v)
      have hv : netFlowZ tail head g v = 0 := Int.natAbs_eq_zero.mp hv0
      rw [← sub_eq_zero, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      exact hv
    · have hex_pos : ∃ s : V, 0 < netFlowZ tail head g s := by
        by_contra hno
        push_neg at hno
        have hall0 : ∀ v : V, netFlowZ tail head g v = 0 := by
          intro v
          have hsum := sum_netFlowZ_eq_zero tail head g
          have hle := Finset.sum_le_sum (s := Finset.univ.erase v) (fun w _ => hno w)
          rw [Finset.sum_const_zero] at hle
          have hsplit := Finset.add_sum_erase Finset.univ (netFlowZ tail head g) (Finset.mem_univ v)
          have := hno v
          omega
        apply h0
        dsimp [phi]
        exact Finset.sum_eq_zero fun v _ => by rw [hall0 v]; rfl
      rcases hex_pos with ⟨s, hs_pos⟩
      let R : Finset V := Finset.univ.filter (fun v => Relation.ReflTransGen (ResStep tail head g) s v)
      have hsR : s ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ s, Relation.ReflTransGen.refl⟩
      have hsumR_le : ∑ v ∈ R, netFlowZ tail head g v ≤ 0 := by
        dsimp [netFlowZ]
        rw [Finset.sum_comm]
        refine Finset.sum_nonpos fun e _ => ?_
        have hsum_e : (∑ v ∈ R, ((if head e = v then g e else 0) - (if tail e = v then g e else 0))) =
            (if head e ∈ R then g e else 0) - (if tail e ∈ R then g e else 0) := by
          rw [Finset.sum_sub_distrib]
          simp
        rw [hsum_e]
        by_cases hhR : head e ∈ R <;> by_cases htR : tail e ∈ R
        · simp [hhR, htR]
        · simp only [hhR, htR, if_pos, if_neg, not_false_eq_true, sub_zero]
          by_contra hpos
          push_neg at hpos
          have hne0 : g e ≠ 0 := by have := (hg.1 e).1; omega
          have hgt : 0 < g e := by omega
          have hr : Relation.ReflTransGen (ResStep tail head g) s (head e) :=
            (Finset.mem_filter.mp hhR).2
          have hr' : Relation.ReflTransGen (ResStep tail head g) s (tail e) :=
            Relation.ReflTransGen.tail hr ⟨e, Or.inl ⟨rfl, rfl, hgt⟩⟩
          exact htR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩)
        · simp only [hhR, htR, if_pos, if_neg, not_false_eq_true, zero_sub]
          by_contra hpos
          push_neg at hpos
          have hne0 : g e ≠ 0 := by have := (hg.1 e).1; omega
          have hlt : g e < 0 := by omega
          have hr : Relation.ReflTransGen (ResStep tail head g) s (tail e) :=
            (Finset.mem_filter.mp htR).2
          have hr' : Relation.ReflTransGen (ResStep tail head g) s (head e) :=
            Relation.ReflTransGen.tail hr ⟨e, Or.inr ⟨rfl, rfl, hlt⟩⟩
          exact hhR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩)
        · simp [hhR, htR]
      have hex_neg : ∃ t ∈ R, netFlowZ tail head g t < 0 := by
        by_contra hno
        push_neg at hno
        have hsplit := Finset.add_sum_erase R (netFlowZ tail head g) hsR
        have hrest : 0 ≤ ∑ v ∈ R.erase s, netFlowZ tail head g v :=
          Finset.sum_nonneg fun v hv => hno v (Finset.mem_of_mem_erase hv)
        omega
      rcases hex_neg with ⟨t, htR, ht_neg⟩
      have hreach : Relation.ReflTransGen (ResStep tail head g) s t := (Finset.mem_filter.mp htR).2
      let IsPath : List V → Prop := fun l =>
        l.head? = some s ∧ l.getLast? = some t ∧
        ∀ i : ℕ, (hi : i + 1 < l.length) → ResStep tail head g (l[i]'(by omega)) (l[i + 1]'hi)
      have hraw : ∃ l : List V, IsPath l := by
        clear htR ht_neg hsumR_le hsR R
        induction hreach with
        | refl =>
          refine ⟨[s], rfl, rfl, fun i hi => by simp at hi⟩
        | @tail b c _ hstep ihp =>
          rcases ihp with ⟨l, hlh, hlt, hlc⟩
          refine ⟨l ++ [c], ?_, ?_, ?_⟩
          · cases l with
            | nil => simp at hlh
            | cons a as => simpa using hlh
          · simp
          · intro i hi
            simp only [List.length_append, List.length_singleton] at hi
            by_cases hlt_i : i + 1 < l.length
            · have := hlc i hlt_i
              simpa [List.getElem_append_left (by omega : i < l.length),
                List.getElem_append_left hlt_i] using this
            · have hi_eq : i + 1 = l.length := by omega
              have hne : l ≠ [] := by intro h; simp [h] at hlh
              have hlast : l[i]'(by omega) = b := by
                rw [List.getLast?_eq_some_getLast hne] at hlt
                simp only [Option.some.injEq] at hlt
                rw [← hlt, List.getLast_eq_getElem]
                congr 1; omega
              rw [List.getElem_append_left (by omega : i < l.length),
                List.getElem_append_right (by omega : l.length ≤ i + 1)]
              simp only [show i + 1 - l.length = 0 by omega, List.getElem_singleton, hlast]
              exact hstep
      have hpath_ex : ∃ l : List V, l.Nodup ∧ IsPath l := by
        have hex_n : ∃ n, ∃ l : List V, l.length = n ∧ IsPath l := by
          rcases hraw with ⟨l, hl⟩; exact ⟨l.length, l, rfl, hl⟩
        obtain ⟨l, hlen, hlh, hlt, hlc⟩ := Nat.find_spec hex_n
        refine ⟨l, ?_, hlh, hlt, hlc⟩
        by_contra hnd
        have hex_dup : ∃ i j : Fin l.length, i.val < j.val ∧ l[i.val] = l[j.val] := by
          by_contra hno
          push_neg at hno
          apply hnd
          rw [List.nodup_iff_injective_get]
          intro i j hij
          by_contra hne
          rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt_ij | hgt_ij
          · exact hno i j hlt_ij (by simpa using hij)
          · exact hno j i hgt_ij (by simpa using hij.symm)
        obtain ⟨a, b, hab, heq⟩ := hex_dup
        let l' := l.take a.val ++ l.drop b.val
        have hlen' : l'.length < l.length := by
          dsimp [l']; simp only [List.length_append, List.length_take, List.length_drop]
          omega
        have hl'h : l'.head? = some s := by
          dsimp [l']
          by_cases ha0 : a.val = 0
          · have hdrop_ne : l.drop b.val ≠ [] := by
              intro h; have := congrArg List.length h; simp at this; omega
            rw [ha0, List.take_zero, List.nil_append, List.head?_eq_some_head hdrop_ne]
            rw [List.head_eq_getElem]
            simp only [List.getElem_drop, Nat.add_zero]
            have h0 : l[b.val]'(b.isLt) = l[0]'(by omega) := by
              have : l[a.val] = l[0]'(by omega) := by congr 1
              exact heq.symm.trans this
            rw [h0]
            have hne : l ≠ [] := by intro h; simp [h] at hlh
            rw [List.head?_eq_some_head hne] at hlh
            rw [← List.head_eq_getElem]
            exact hlh
          · have htake_ne : l.take a.val ≠ [] := by
              intro h; have := congrArg List.length h; simp at this; omega
            rw [List.head?_append_of_ne_nil _ htake_ne, List.head?_eq_some_head htake_ne,
              List.head_eq_getElem]
            simp only [List.getElem_take]
            have hne : l ≠ [] := by intro h; simp [h] at hlh
            rw [List.head?_eq_some_head hne] at hlh
            rw [← List.head_eq_getElem]
            exact hlh
        have hl't : l'.getLast? = some t := by
          dsimp [l']
          have hdrop_ne : l.drop b.val ≠ [] := by
            intro h; have := congrArg List.length h; simp at this; omega
          rw [List.getLast?_append_of_ne_nil _ hdrop_ne]
          have hsplit := List.take_append_drop b.val l
          have hlast := congrArg List.getLast? hsplit
          rw [List.getLast?_append_of_ne_nil _ hdrop_ne] at hlast
          rw [hlast, hlt]
        have hl'c : ∀ i : ℕ, (hi : i + 1 < l'.length) →
            ResStep tail head g (l'[i]'(by omega)) (l'[i + 1]'hi) := by
          intro i hi
          have htl : (l.take a.val).length = a.val := by
            rw [List.length_take]; exact Nat.min_eq_left (le_of_lt a.isLt)
          dsimp only [l'] at hi ⊢
          by_cases h1 : i + 1 < a.val
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
            simp only [List.getElem_take]
            exact hlc i (by omega)
          · by_cases h2 : i + 1 = a.val
            · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              simp only [List.getElem_take, List.getElem_drop, htl, show i + 1 - a.val = 0 by omega,
                Nat.add_zero, ← heq]
              have := hlc i (by omega)
              simpa [h2] using this
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              simp only [List.getElem_drop, htl]
              have hlen_l' : (l.take a.val ++ l.drop b.val).length = a.val + (l.length - b.val) := by
                rw [List.length_append, htl, List.length_drop]
              have hstep := hlc (b.val + (i - a.val)) (by omega)
              have heq1 : b.val + (i + 1 - a.val) = b.val + (i - a.val) + 1 := by omega
              simpa [heq1] using hstep
        exact Nat.find_min hex_n (by rw [← hlen]; exact hlen') ⟨l', rfl, hl'h, hl't, hl'c⟩
      rcases hpath_ex with ⟨l, hlnd, hlh, hlt, hlc⟩
      have hst_ne : s ≠ t := fun h => by subst h; omega
      have hlen_ge2 : 2 ≤ l.length := by
        cases l with
        | nil => simp at hlh
        | cons a as =>
          cases as with
          | nil =>
            simp at hlh hlt
            exact absurd (hlh.symm.trans hlt) hst_ne
          | cons b bs => simp
      let m := l.length - 1
      have hm_pos : 1 ≤ m := by omega
      have hstep_ex : ∀ i : Fin m, ∃ e : E,
          (head e = l[i.val]'(by omega) ∧ tail e = l[i.val + 1]'(by omega) ∧ 0 < g e) ∨
          (tail e = l[i.val]'(by omega) ∧ head e = l[i.val + 1]'(by omega) ∧ g e < 0) :=
        fun i => hlc i.val (by omega)
      let pe : Fin m → E := fun i => Classical.choose (hstep_ex i)
      have hpe : ∀ i : Fin m,
          (head (pe i) = l[i.val]'(by omega) ∧ tail (pe i) = l[i.val + 1]'(by omega) ∧ 0 < g (pe i)) ∨
          (tail (pe i) = l[i.val]'(by omega) ∧ head (pe i) = l[i.val + 1]'(by omega) ∧ g (pe i) < 0) :=
        fun i => Classical.choose_spec (hstep_ex i)
      have hpe_inj : Function.Injective pe := by
        intro i j hij
        by_contra hne
        have hnd_get : ∀ a b : Fin l.length, l[a.val] = l[b.val] → a = b := by
          intro a b hab
          exact (List.nodup_iff_injective_get.mp hlnd) (by simpa using hab)
        have hpi := hpe i
        have hpj := hpe j
        rw [hij] at hpi
        rcases hpi with ⟨h1, h2, hpos⟩ | ⟨h1, h2, hneg⟩ <;>
          rcases hpj with ⟨h3, h4, hpos'⟩ | ⟨h3, h4, hneg'⟩
        · have heq := hnd_get ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (h1.symm.trans h3)
          exact hne (Fin.ext (by simpa using congrArg Fin.val heq))
        · omega
        · omega
        · have heq := hnd_get ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (h1.symm.trans h3)
          exact hne (Fin.ext (by simpa using congrArg Fin.val heq))
      let delta : E → ℤ := fun e =>
        if ∃ i : Fin m, pe i = e then (if 0 < g e then -3 else 3) else 0
      let g' : E → ℤ := fun e => g e + delta e
      have hbd' : ∀ e, 0 < |g' e| ∧ |g' e| < 3 := by
        intro e
        have hbe := hg.1 e
        dsimp only [g', delta]
        split_ifs with h1 h2
        · have hge1 : 1 ≤ g e := by omega
          have hle2 : g e ≤ 2 := by
            have := abs_lt.mp hbe.2; omega
          rw [abs_of_neg (by omega)]; omega
        · have hne0 : g e ≠ 0 := by intro hz; rw [hz] at hbe; norm_num at hbe
          have hle1 : g e ≤ -1 := by omega
          have hge2 : -2 ≤ g e := by
            have := abs_lt.mp hbe.2; omega
          rw [abs_of_pos (by omega)]; omega
        · simpa using hbe
      have hnet' : ∀ v : V, netFlowZ tail head g' v =
          netFlowZ tail head g v + (if v = t then 3 else 0) - (if v = s then 3 else 0) := by
        intro v
        have hlin : netFlowZ tail head g' v =
            netFlowZ tail head g v + netFlowZ tail head delta v := by
          dsimp [netFlowZ, g']
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> ring
        rw [hlin]
        suffices hd : netFlowZ tail head delta v =
            (if v = t then (3 : ℤ) else 0) - (if v = s then 3 else 0) by
          rw [hd]; ring
        have hsupp : netFlowZ tail head delta v =
            ∑ i : Fin m, ((if head (pe i) = v then delta (pe i) else 0) -
              (if tail (pe i) = v then delta (pe i) else 0)) := by
          dsimp [netFlowZ]
          rw [← Finset.sum_image (f := fun e => (if head e = v then delta e else 0) -
                (if tail e = v then delta e else 0)) (g := pe) (fun i _ j _ h => hpe_inj h)]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
          have hno : ¬ ∃ i : Fin m, pe i = e := by
            rintro ⟨i, rfl⟩
            exact he (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
          simp [delta, hno]
        rw [hsupp]
        have hterm : ∀ i : Fin m,
            ((if head (pe i) = v then delta (pe i) else 0) -
             (if tail (pe i) = v then delta (pe i) else 0)) =
            (if l[i.val + 1]'(by omega) = v then (3 : ℤ) else 0) -
            (if l[i.val]'(by omega) = v then 3 else 0) := by
          intro i
          have hex : ∃ j : Fin m, pe j = pe i := ⟨i, rfl⟩
          rcases hpe i with ⟨hh, ht, hpos⟩ | ⟨ht, hh, hneg⟩
          · have hdel : delta (pe i) = -3 := by dsimp only [delta]; rw [if_pos hex, if_pos hpos]
            rw [hdel, hh, ht]
            by_cases h1 : l[i.val + 1]'(by omega) = v <;> by_cases h2 : l[i.val]'(by omega) = v <;>
              simp [h1, h2]
          · have hnotpos : ¬ (0 < g (pe i)) := by omega
            have hdel : delta (pe i) = 3 := by
              dsimp only [delta]; rw [if_pos hex, if_neg hnotpos]
            rw [hdel, hh, ht]
        have htele : ∀ k : ℕ, (hk : k ≤ m) →
            (∑ i : Fin k, ((if l[i.val + 1]'(by omega) = v then (3 : ℤ) else 0) -
              (if l[i.val]'(by omega) = v then 3 else 0))) =
            (if l[k]'(by omega) = v then (3 : ℤ) else 0) -
            (if l[0]'(by omega) = v then 3 else 0) := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ihk (by omega)]
            ring
        have hsum_eq : (∑ i : Fin m, ((if head (pe i) = v then delta (pe i) else 0) -
            (if tail (pe i) = v then delta (pe i) else 0))) =
            (if l[m]'(by omega) = v then (3 : ℤ) else 0) -
            (if l[0]'(by omega) = v then 3 else 0) := by
          rw [Finset.sum_congr rfl (fun i _ => hterm i)]
          exact htele m le_rfl
        rw [hsum_eq]
        have hne : l ≠ [] := by intro h; simp [h] at hlh
        have hl0 : l[0]'(by omega) = s := by
          rw [List.head?_eq_some_head hne] at hlh
          simp only [Option.some.injEq] at hlh
          rw [← hlh, List.head_eq_getElem]
        have hlm : l[m]'(by omega) = t := by
          rw [List.getLast?_eq_some_getLast hne] at hlt
          simp only [Option.some.injEq] at hlt
          rw [← hlt, List.getLast_eq_getElem]
        rw [hl0, hlm]
        by_cases hvt : v = t <;> by_cases hvs : v = s
        · exact absurd (hvt.symm.trans hvs) hst_ne.symm
        · subst hvt; simp [hst_ne, hst_ne.symm]
        · subst hvs; simp [hst_ne, hst_ne.symm]
        · simp [hvt, hvs, Ne.symm hvt, Ne.symm hvs]
      have hmod' : ∀ v, (3 : ℤ) ∣ netFlowZ tail head g' v := by
        intro v
        rw [hnet' v]
        rcases hg.2 v with ⟨q, hq⟩
        split_ifs
        · exact ⟨q, by omega⟩
        · exact ⟨q + 1, by omega⟩
        · exact ⟨q - 1, by omega⟩
        · exact ⟨q, by omega⟩
      have hs_ge3 : 3 ≤ netFlowZ tail head g s := by
        rcases hg.2 s with ⟨q, hq⟩; omega
      have ht_le3 : netFlowZ tail head g t ≤ -3 := by
        rcases hg.2 t with ⟨q, hq⟩; omega
      have hphi_lt : phi g' < phi g := by
        dsimp [phi]
        have hsub : ({s, t} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub]
        have hrest : ∑ v ∈ Finset.univ \ {s, t}, (netFlowZ tail head g' v).natAbs =
            ∑ v ∈ Finset.univ \ {s, t}, (netFlowZ tail head g v).natAbs := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have hns : v ≠ s := fun h => (Finset.mem_sdiff.mp hv).2 (by simp [h])
          have hnt : v ≠ t := fun h => (Finset.mem_sdiff.mp hv).2 (by simp [h])
          rw [hnet' v, if_neg hnt, if_neg hns]
          simp
        rw [hrest, Finset.sum_pair hst_ne, Finset.sum_pair hst_ne]
        have hns : (netFlowZ tail head g' s).natAbs + 3 = (netFlowZ tail head g s).natAbs := by
          rw [hnet' s, if_neg hst_ne, if_pos rfl]; omega
        have hnt : (netFlowZ tail head g' t).natAbs + 3 = (netFlowZ tail head g t).natAbs := by
          rw [hnet' t, if_pos rfl, if_neg hst_ne.symm]; omega
        omega
      exact ih (phi g') (lt_of_lt_of_le hphi_lt hphi) g' ⟨hbd', hmod'⟩ le_rfl

/- Section 6: 6-edge-connected multigraphs admit nowhere-zero 3-flows -/

private lemma cut_ge_of_edgeConnected {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (k : ℕ) (hconn : EdgeConnected tail head k)
    (A : Finset V) (hAne : A.Nonempty) (hAnu : A ≠ Finset.univ) :
    k ≤ deg tail head A := by
  classical
  by_contra hlt
  push_neg at hlt
  obtain ⟨u, huA⟩ := hAne
  have hex_out : ∃ w : V, w ∉ A := by
    by_contra hall
    push_neg at hall
    exact hAnu (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨w, hwA⟩ := hex_out
  have hreach := hconn (cut tail head A) hlt u w
  have hstay : ∀ x : V, Relation.ReflTransGen (AdjAvoiding tail head (cut tail head A)) u x → x ∈ A := by
    intro x hx
    induction hx with
    | refl => exact huA
    | tail _ hstep ih =>
      rcases hstep with ⟨e, henot, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩
      · by_contra hnot
        apply henot
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨ht ▸ ih, hh ▸ hnot⟩⟩
      · by_contra hnot
        apply henot
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨ht ▸ hnot, hh ▸ ih⟩⟩
  exact hwA (hstay w hreach)

private lemma six_ec_has_3_flow {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hV4 : 4 ≤ Fintype.card V) (hconn6 : EdgeConnected tail head 6) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f := by
  classical
  let V' := Option V
  let E' := {e : E // tail e ≠ head e}
  let tail' : E' → V' := fun e => some (tail e.1)
  let head' : E' → V' := fun e => some (head e.1)
  let β' : V' → ZMod 3 := fun _ => 0
  let z' : V' := none
  let dir'₀ : E' → Bool := fun _ => true
  have hV' : ValidInst V' E' tail' head' β' z' dir'₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e h; exact e.2 (Option.some.inj h)
    · dsimp [V']; rw [Fintype.card_option]; omega
    · simp [β']
    · have hd0 : deg tail' head' {z'} = 0 := by
        dsimp [deg, cut]
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun e _ => ?_)
        simp [tail', head', z']
      rw [hd0]; decide
    · dsimp [netOut, β']
      refine Finset.sum_eq_zero fun e _ => ?_
      simp [outEnd, inEnd, tail', head', z', dir'₀]
    · intro A' hA'ne hz'A' hcA'
      let A : Finset V := Finset.univ.filter (fun v : V => some v ∈ A')
      have hAne : A.Nonempty := by
        rcases hA'ne with ⟨x, hx⟩
        cases x with
        | none => exact absurd hx hz'A'
        | some v => exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
      have hAnu : A ≠ Finset.univ := by
        intro hEq
        have hsub : Finset.univ \ A' ⊆ ({none} : Finset V') := by
          intro x hx
          cases x with
          | none => simp
          | some v =>
            have hv : v ∈ A := hEq ▸ Finset.mem_univ v
            exact absurd (Finset.mem_filter.mp hv).2 (Finset.mem_sdiff.mp hx).2
        have := Finset.card_le_card hsub
        simp at this; omega
      have hdeg_eq : deg tail' head' A' = deg tail head A := by
        dsimp [deg, cut]
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he
          have hc := (Finset.mem_filter.mp he).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [tail', head'] at hc
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hc
        · intro a _ b _ h; exact Subtype.ext h
        · intro e he
          have hc := (Finset.mem_filter.mp he).2
          have hne : tail e ≠ head e := by
            intro h; rw [h] at hc; tauto
          refine ⟨⟨e, hne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          exact hc
      have hge6 : 6 ≤ deg tail' head' A' := by
        rw [hdeg_eq]; exact cut_ge_of_edgeConnected tail head 6 hconn6 A hAne hAnu
      have hb0 : bsum β' A' = 0 := by simp [bsum, β']
      rw [hb0]
      rcases mod2_cases (deg tail' head' A') with h0 | h1
      · have hta : tauAbs (deg tail' head' A') 0 = 0 := by
          dsimp [tauAbs, tau]; rw [h0]; rfl
        omega
      · have hta : tauAbs (deg tail' head' A') 0 = 3 := by
          dsimp [tauAbs, tau]; rw [h1]; rfl
        omega
  obtain ⟨dir, _, hdir_net⟩ := ltwz_thm_3_1 tail' head' β' z' dir'₀ hV'
  let g₀ : E → ℤ := fun e => if h : tail e = head e then 1 else if dir ⟨e, h⟩ then -1 else 1
  refine tutte_lift_3 tail head g₀ ?_ ?_
  · intro e
    dsimp only [g₀]
    split_ifs <;> norm_num
  · intro v
    have hmod : (netFlowZ tail head g₀ v : ZMod 3) = 0 := by
      have hnet0 : netOut tail' head' dir (some v) = 0 := hdir_net (some v)
      rw [← hnet0]
      dsimp [netFlowZ, netOut]
      rw [Int.cast_sum]
      let Loops : Finset E := Finset.univ.filter (fun e => tail e = head e)
      rw [← Finset.sum_sdiff (Finset.subset_univ Loops)]
      have hloops0 : ∑ e ∈ Loops,
          ((((if head e = v then g₀ e else 0) - (if tail e = v then g₀ e else 0) : ℤ) : ZMod 3)) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have hEq : tail e = head e := (Finset.mem_filter.mp he).2
        rw [hEq, sub_self, Int.cast_zero]
      rw [hloops0, add_zero]
      symm
      refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
      · intro e _; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [Loops, e.2]⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro e he
        have hne : tail e ≠ head e := by simpa [Loops] using (Finset.mem_sdiff.mp he).2
        exact ⟨⟨e, hne⟩, Finset.mem_univ _, rfl⟩
      · intro e _
        have hhs : (some (head e.1) = some v) ↔ head e.1 = v := ⟨Option.some.inj, congrArg some⟩
        have hts : (some (tail e.1) = some v) ↔ tail e.1 = v := ⟨Option.some.inj, congrArg some⟩
        by_cases hd : dir e = true
        · have ho : outEnd tail' head' dir e = some (tail e.1) := by dsimp [outEnd, tail', head']; rw [if_pos hd]
          have hi : inEnd tail' head' dir e = some (head e.1) := by dsimp [inEnd, tail', head']; rw [if_pos hd]
          have hg : g₀ e.1 = -1 := by dsimp [g₀]; rw [dif_neg e.2, if_pos hd]
          rw [ho, hi, hg, if_congr hts rfl rfl, if_congr hhs rfl rfl]
          by_cases hh : head e.1 = v <;> by_cases ht : tail e.1 = v <;> simp [hh, ht]
        · have ho : outEnd tail' head' dir e = some (head e.1) := by dsimp [outEnd, tail', head']; rw [if_neg hd]
          have hi : inEnd tail' head' dir e = some (tail e.1) := by dsimp [inEnd, tail', head']; rw [if_neg hd]
          have hg : g₀ e.1 = 1 := by dsimp [g₀]; rw [dif_neg e.2, if_neg hd]
          rw [ho, hi, hg, if_congr hhs rfl rfl, if_congr hts rfl rfl]
          by_cases hh : head e.1 = v <;> by_cases ht : tail e.1 = v <;> simp [hh, ht]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (netFlowZ tail head g₀ v) 3).mp hmod

end LTWZ3Flow

theorem OMA.solution : OMA.R_opg_3_flow_conjecture_R1_H2_R1.H1 :=
  fun _ _ _ _ _ tail head hV4 _ hconn8 =>
    LTWZ3Flow.six_ec_has_3_flow tail head hV4 (fun S hS => hconn8 S (by omega))
