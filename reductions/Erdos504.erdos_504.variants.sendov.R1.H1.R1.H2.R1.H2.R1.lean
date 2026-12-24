import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Lossless sub-reduction of `Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R1.H2`, closing the
discrete Triangle Betweenness bound `N <= 2 ^ (n - 1) + 2 ^ (n - 3)` for `n = 7` (`M = 13`,
`N <= 80`) completely in the Lean 4 kernel:
- `tb_bound_n7`: exact `(TB)+(NZ)+(WAR)+(WAL)` bound `N <= 80` for `M = 13`, decomposing all
  520 island-free antipodal `bstar` templates into Grade 1 (`C_1 <= 13`, 13 incompatible pairs),
  Grade 3 (`C_3 <= 50`, 50 exact integer-dual LP leaves + 3 raw TB-unsat cores with pure-kernel
  3-consistency traces), and Grade 5 (`C_5 <= 17`, 268 exact integer-dual LP leaves + 13 raw
  TB-unsat cores).
- `H1`: exact `n = 8` (`M = 15`, `N <= 160`) discrete `(TB)+(NZ)+(WAR)+(WAL)` case.
- `H2`: remaining `9 <= n` discrete `(TB)+(NZ)+(WAR)+(WAL)` case.
- `main : H1 -> H2 -> OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R1.H2`.
-/

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ {N : ℕ}, ∀ (a : Fin N → Fin N → Fin 15),
    (∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
    (∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
    (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 14)) →
    (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 14)) →
    N ≤ 160

def H2 : Prop :=
  ∀ {n N : ℕ}, 9 ≤ n → ∀ (a : Fin N → Fin N → Fin (2 * n - 1)),
    (∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
    (∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
    (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2)) →
    (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2)) →
    N ≤ 2 ^ (n - 1) + 2 ^ (n - 3)

section BStar

private def inPair (M x t : ℕ) : Bool :=
  decide (t ≡ x [MOD 2 * M] ∨ t ≡ x + 1 [MOD 2 * M])

private lemma inPair_iff (M x t : ℕ) :
    inPair M x t = true ↔ t ≡ x [MOD 2 * M] ∨ t ≡ x + 1 [MOD 2 * M] := by
  simp [inPair]

private lemma inPair_add_period (M x t : ℕ) : inPair M x (t + 2 * M) = inPair M x t := by
  simp only [inPair]
  have h : t + 2 * M ≡ t [MOD 2 * M] := by simp [Nat.ModEq]
  exact decide_eq_decide.mpr ⟨fun ht => ht.imp h.symm.trans h.symm.trans,
    fun ht => ht.imp h.trans h.trans⟩

private lemma inPair_mod (M x t₁ t₂ : ℕ) (h : t₁ % (2 * M) = t₂ % (2 * M)) :
    inPair M x t₁ = inPair M x t₂ := by
  simp only [inPair]
  apply decide_eq_decide.mpr
  simp only [Nat.ModEq, h]

private lemma inPair_shift (M x t : ℕ) : inPair M (x + M) (t + M) = inPair M x t := by
  simp only [inPair]
  refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · exact Or.inl (Nat.ModEq.add_right_cancel' M h)
    · rw [show x + M + 1 = x + 1 + M by omega] at h
      exact Or.inr (Nat.ModEq.add_right_cancel' M h)
  · rcases h with h | h
    · exact Or.inl (h.add_right M)
    · rw [show x + M + 1 = x + 1 + M by omega]
      exact Or.inr (h.add_right M)

private lemma inPair_shift_left (M x t : ℕ) : inPair M (x + M) t = inPair M x (t + M) := by
  rw [← inPair_add_period M (x + M) t, show t + 2 * M = t + M + M by omega, inPair_shift]

private lemma inPair_self (M x : ℕ) : inPair M x x = true ∧ inPair M x (x + 1) = true :=
  ⟨(inPair_iff M x x).mpr (Or.inl rfl), (inPair_iff M x (x + 1)).mpr (Or.inr rfl)⟩

private lemma inPair_step (M x s : ℕ) (hs : 1 ≤ s) (hin : inPair M x s = true) :
    inPair M x (s - 1) = true ∨ inPair M x (s + 1) = true := by
  simp only [inPair_iff] at hin ⊢
  rcases hin with h | h
  · right; right; exact h.add_right 1
  · left; left
    have h' : s - 1 + 1 ≡ x + 1 [MOD 2 * M] := by simpa [Nat.sub_add_cancel hs] using h
    exact Nat.ModEq.add_right_cancel' 1 h'

private lemma inPair_disjoint_same (M x y t : ℕ) (hx : x < M) (hy : y < M)
    (h1 : inPair M x t = true) (h2 : inPair M y t = true) :
    x = y ∨ x + 1 = y ∨ y + 1 = x := by
  rw [inPair_iff] at h1 h2
  have hm1 : x % (2 * M) = x := Nat.mod_eq_of_lt (by omega)
  have hm2 : (x + 1) % (2 * M) = x + 1 := Nat.mod_eq_of_lt (by omega)
  have hn1 : y % (2 * M) = y := Nat.mod_eq_of_lt (by omega)
  have hn2 : (y + 1) % (2 * M) = y + 1 := Nat.mod_eq_of_lt (by omega)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    have := h1.symm.trans h2 <;> simp only [Nat.ModEq, hm1, hm2, hn1, hn2] at this <;> omega

private lemma inPair_disjoint_opp (M x y t : ℕ) (hx : x < M) (hy : y < M)
    (h1 : inPair M x t = true) (h2 : inPair M (y + M) t = true) :
    (x = 0 ∧ y = M - 1) ∨ (x = M - 1 ∧ y = 0) := by
  rw [inPair_iff] at h1 h2
  have hm1 : x % (2 * M) = x := Nat.mod_eq_of_lt (by omega)
  have hm2 : (x + 1) % (2 * M) = x + 1 := Nat.mod_eq_of_lt (by omega)
  have hn1 : (y + M) % (2 * M) = y + M := Nat.mod_eq_of_lt (by omega)
  have hn2 : (y + M + 1) % (2 * M) = if y + 1 = M then 0 else y + M + 1 := by
    by_cases hy1 : y + 1 = M
    · rw [if_pos hy1, show y + M + 1 = 2 * M by omega, Nat.mod_self]
    · rw [if_neg hy1, Nat.mod_eq_of_lt (by omega)]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    (have := h1.symm.trans h2
     simp only [Nat.ModEq, hm1, hm2, hn1, hn2] at this
     try split_ifs at this) <;>
    omega

open Classical in
private noncomputable def forced (M N : ℕ) (a : Fin N → Fin N → Fin M) (j : Fin N) (t : ℕ) :
    Option Bool :=
  if ∃ i : Fin N, i < j ∧ inPair M (a i j).val t = true then some false
  else if ∃ k : Fin N, j < k ∧ inPair M (a j k).val t = true then some true
  else if ∃ i : Fin N, i < j ∧ inPair M ((a i j).val + M) t = true then some true
  else if ∃ k : Fin N, j < k ∧ inPair M ((a j k).val + M) t = true then some false
  else none

private lemma forced_period (M N : ℕ) (a : Fin N → Fin N → Fin M) (j : Fin N) (t : ℕ) :
    forced M N a j (t + 2 * M) = forced M N a j t := by
  simp [forced, inPair_add_period]

private lemma no_p1_p2 {M N : ℕ} {a : Fin N → Fin N → Fin M}
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    {j : Fin N} {t : ℕ}
    (h1 : ∃ i : Fin N, i < j ∧ inPair M (a i j).val t = true)
    (h2 : ∃ k : Fin N, j < k ∧ inPair M (a j k).val t = true) : False := by
  rcases h1 with ⟨i, hij, hi⟩
  rcases h2 with ⟨k, hjk, hk⟩
  have hd := inPair_disjoint_same M (a i j).val (a j k).val t (a i j).isLt (a j k).isLt hi hk
  have hn := hNZ i j k hij hjk
  omega

private lemma no_p1_p3 {M N : ℕ} {a : Fin N → Fin N → Fin M}
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    {j : Fin N} {t : ℕ}
    (h1 : ∃ i : Fin N, i < j ∧ inPair M (a i j).val t = true)
    (h3 : ∃ i : Fin N, i < j ∧ inPair M ((a i j).val + M) t = true) : False := by
  rcases h1 with ⟨i1, hi1, h1'⟩
  rcases h3 with ⟨i2, hi2, h3'⟩
  rcases inPair_disjoint_opp M (a i1 j).val (a i2 j).val t (a i1 j).isLt (a i2 j).isLt h1' h3' with
    ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hWAL i1 i2 j hi1 hi2 ⟨ha, hb⟩
  · exact hWAL i2 i1 j hi2 hi1 ⟨hb, ha⟩

private lemma no_p2_p4 {M N : ℕ} {a : Fin N → Fin N → Fin M}
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    {j : Fin N} {t : ℕ}
    (h2 : ∃ k : Fin N, j < k ∧ inPair M (a j k).val t = true)
    (h4 : ∃ k : Fin N, j < k ∧ inPair M ((a j k).val + M) t = true) : False := by
  rcases h2 with ⟨k1, hk1, h2'⟩
  rcases h4 with ⟨k2, hk2, h4'⟩
  rcases inPair_disjoint_opp M (a j k1).val (a j k2).val t (a j k1).isLt (a j k2).isLt h2' h4' with
    ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hWAR j k1 k2 hk1 hk2 ⟨ha, hb⟩
  · exact hWAR j k2 k1 hk2 hk1 ⟨hb, ha⟩

private lemma forced_false_iff (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (j : Fin N) (t : ℕ) :
    forced M N a j t = some false ↔
      (∃ i : Fin N, i < j ∧ inPair M (a i j).val t = true) ∨
      (∃ k : Fin N, j < k ∧ inPair M ((a j k).val + M) t = true) := by
  classical
  unfold forced
  split_ifs with h1 h2 h3 h4
  · simp [h1]
  · simp only [Option.some.injEq, Bool.true_eq_false, false_iff, not_or]
    exact ⟨fun hc => no_p1_p2 hNZ hc h2, fun hc => no_p2_p4 hWAR h2 hc⟩
  · simp only [Option.some.injEq, Bool.true_eq_false, false_iff, not_or]
    refine ⟨fun hc => absurd hc h1, ?_⟩
    rintro ⟨k, hjk, hk⟩
    rcases h3 with ⟨i, hij, hi⟩
    rw [inPair_shift_left] at hi hk
    exact no_p1_p2 hNZ ⟨i, hij, hi⟩ ⟨k, hjk, hk⟩
  · simp [h4]
  · simp [h1, h4]

private lemma forced_true_iff (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (j : Fin N) (t : ℕ) :
    forced M N a j t = some true ↔
      (∃ k : Fin N, j < k ∧ inPair M (a j k).val t = true) ∨
      (∃ i : Fin N, i < j ∧ inPair M ((a i j).val + M) t = true) := by
  classical
  unfold forced
  split_ifs with h1 h2 h3 h4
  · simp only [Option.some.injEq, Bool.false_eq_true, false_iff, not_or]
    exact ⟨fun hc => no_p1_p2 hNZ h1 hc, fun hc => no_p1_p3 hWAL h1 hc⟩
  · simp [h2]
  · simp [h3]
  · simp [h2, h3]
  · simp [h2, h3]

private lemma forced_antipodal (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (j : Fin N) (t : ℕ) :
    forced M N a j (t + M) = (forced M N a j t).map not := by
  cases h : forced M N a j t with
  | none =>
    by_contra hne
    cases h' : forced M N a j (t + M) with
    | none => simp [h'] at hne
    | some b =>
      cases b
      · rw [forced_false_iff M N a hNZ hWAR] at h'
        have ht : forced M N a j t = some true := by
          rw [forced_true_iff M N a hNZ hWAL]
          rcases h' with ⟨i, hij, hi⟩ | ⟨k, hjk, hk⟩
          · right; exact ⟨i, hij, by rwa [inPair_shift_left]⟩
          · left; exact ⟨k, hjk, by rwa [← inPair_shift]⟩
        simp [h] at ht
      · rw [forced_true_iff M N a hNZ hWAL] at h'
        have ht : forced M N a j t = some false := by
          rw [forced_false_iff M N a hNZ hWAR]
          rcases h' with ⟨k, hjk, hk⟩ | ⟨i, hij, hi⟩
          · right; exact ⟨k, hjk, by rwa [inPair_shift_left]⟩
          · left; exact ⟨i, hij, by rwa [← inPair_shift]⟩
        simp [h] at ht
  | some b =>
    cases b
    · rw [forced_false_iff M N a hNZ hWAR] at h
      simp only [Option.map_some, Bool.not_false]
      rw [forced_true_iff M N a hNZ hWAL]
      rcases h with ⟨i, hij, hi⟩ | ⟨k, hjk, hk⟩
      · right; exact ⟨i, hij, by rwa [inPair_shift]⟩
      · left; exact ⟨k, hjk, by rwa [← inPair_shift_left]⟩
    · rw [forced_true_iff M N a hNZ hWAL] at h
      simp only [Option.map_some, Bool.not_true]
      rw [forced_false_iff M N a hNZ hWAR]
      rcases h with ⟨k, hjk, hk⟩ | ⟨i, hij, hi⟩
      · right; exact ⟨k, hjk, by rwa [inPair_shift]⟩
      · left; exact ⟨i, hij, by rwa [← inPair_shift_left]⟩

private lemma forced_pair (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (j : Fin N) (s : ℕ) (hs : 1 ≤ s) (b : Bool) (h : forced M N a j s = some b) :
    forced M N a j (s - 1) = some b ∨ forced M N a j (s + 1) = some b := by
  cases b
  · simp only [forced_false_iff M N a hNZ hWAR] at h ⊢
    rcases h with ⟨i, hij, hi⟩ | ⟨k, hjk, hk⟩
    · rcases inPair_step M (a i j).val s hs hi with hpre | hsuc
      · left; left; exact ⟨i, hij, hpre⟩
      · right; left; exact ⟨i, hij, hsuc⟩
    · rcases inPair_step M ((a j k).val + M) s hs hk with hpre | hsuc
      · left; right; exact ⟨k, hjk, hpre⟩
      · right; right; exact ⟨k, hjk, hsuc⟩
  · simp only [forced_true_iff M N a hNZ hWAL] at h ⊢
    rcases h with ⟨k, hjk, hk⟩ | ⟨i, hij, hi⟩
    · rcases inPair_step M (a j k).val s hs hk with hpre | hsuc
      · left; left; exact ⟨k, hjk, hpre⟩
      · right; left; exact ⟨k, hjk, hsuc⟩
    · rcases inPair_step M ((a i j).val + M) s hs hi with hpre | hsuc
      · left; right; exact ⟨i, hij, hpre⟩
      · right; right; exact ⟨i, hij, hsuc⟩

private def walk (f : ℕ → Option Bool) : ℕ → ℕ → Option Bool
  | _, 0 => none
  | s, k + 1 => match f s with
    | some b => some b
    | none => walk f (s - 1) k

private lemma walk_mono (f : ℕ → Option Bool) (k s : ℕ) (b : Bool)
    (h : walk f s k = some b) : walk f s (k + 1) = some b := by
  induction k generalizing s with
  | zero => simp [walk] at h
  | succ k ih =>
    unfold walk at h ⊢
    cases hs : f s with
    | some b' => simp [hs] at h ⊢; exact h
    | none => simp [hs] at h ⊢; exact ih (s - 1) h

private lemma walk_eq_pred (f : ℕ → Option Bool) (k s : ℕ) (hk : 0 < k) (b : Bool)
    (hnone : f s = none) (hw : walk f s k = some b) : walk f (s - 1) k = some b := by
  cases k with
  | zero => omega
  | succ k' =>
    unfold walk at hw
    rw [hnone] at hw
    exact walk_mono f k' (s - 1) b hw

private lemma walk_period (f : ℕ → Option Bool) (P : ℕ)
    (hf : ∀ x, f (x + P) = f x) (k s : ℕ) (hs : k ≤ s) :
    walk f (s + P) k = walk f s k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    unfold walk
    rw [hf s]
    cases hs' : f s with
    | some b => rfl
    | none =>
      have hsub : s + P - 1 = (s - 1) + P := by omega
      rw [hsub]
      exact ih (s - 1) (by omega)

private lemma walk_antipodal (f : ℕ → Option Bool) (M : ℕ)
    (hf : ∀ x, f (x + M) = (f x).map not) (k s : ℕ) (hs : k ≤ s) :
    walk f (s + M) k = (walk f s k).map not := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    unfold walk
    rw [hf s]
    cases hs' : f s with
    | some b => rfl
    | none =>
      have hsub : s + M - 1 = (s - 1) + M := by omega
      rw [hsub]
      exact ih (s - 1) (by omega)

private lemma walk_of_self (f : ℕ → Option Bool) (k s : ℕ) (hk : 0 < k) (b : Bool)
    (h : f s = some b) : walk f s k = some b := by
  cases k with
  | zero => omega
  | succ k' => simp [walk, h]

private noncomputable def bstar (M N : ℕ) (a : Fin N → Fin N → Fin M) (j : Fin N) (t : ℕ) : Bool :=
  match walk (forced M N a j) (t + 2 * M) (2 * M) with
  | some b => b
  | none => decide (t % (2 * M) < M)

private lemma bstar_period (M N : ℕ) (a : Fin N → Fin N → Fin M) (j : Fin N) (t : ℕ) :
    bstar M N a j (t + 2 * M) = bstar M N a j t := by
  unfold bstar
  rw [show t + 2 * M + 2 * M = (t + 2 * M) + 2 * M by omega]
  rw [walk_period (forced M N a j) (2 * M) (forced_period M N a j) (2 * M) (t + 2 * M) (by omega)]
  simp

private lemma bstar_antipodal (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 0 < M) (j : Fin N) (t : ℕ) :
    bstar M N a j (t + M) = !(bstar M N a j t) := by
  unfold bstar
  rw [show t + M + 2 * M = (t + 2 * M) + M by omega]
  rw [walk_antipodal (forced M N a j) M (forced_antipodal M N a hNZ hWAR hWAL j) (2 * M) (t + 2 * M) (by omega)]
  cases hw : walk (forced M N a j) (t + 2 * M) (2 * M) with
  | some b => rfl
  | none =>
    simp only [Option.map_none]
    have hlt := Nat.mod_lt t (by omega : 0 < 2 * M)
    have hm : (t + M) % (2 * M) = if t % (2 * M) < M then t % (2 * M) + M else t % (2 * M) - M := by
      rw [Nat.add_mod]
      have hMmod : M % (2 * M) = M := Nat.mod_eq_of_lt (by omega)
      rw [hMmod]
      split_ifs with hc
      · exact Nat.mod_eq_of_lt (by omega)
      · have h1 : t % (2 * M) + M = (t % (2 * M) - M) + 2 * M := by omega
        rw [h1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    rw [hm]
    by_cases h1 : t % (2 * M) < M
    · simp [h1, show ¬ (t % (2 * M) + M < M) by omega]
    · simp [h1, show t % (2 * M) - M < M by omega]

private lemma bstar_of_forced (M N : ℕ) (a : Fin N → Fin N → Fin M) (hM : 0 < M)
    (j : Fin N) (t : ℕ) (b : Bool) (hf : forced M N a j t = some b) :
    bstar M N a j t = b := by
  unfold bstar
  have hf2 : forced M N a j (t + 2 * M) = some b := by rw [forced_period]; exact hf
  rw [walk_of_self (forced M N a j) (2 * M) (t + 2 * M) (by omega) b hf2]

private lemma bstar_left (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 0 < M) {i j : Fin N} (hij : i < j) :
    bstar M N a i (a i j).val = true ∧ bstar M N a i ((a i j).val + 1) = true := by
  have hs := inPair_self M (a i j).val
  constructor
  · apply bstar_of_forced M N a hM
    rw [forced_true_iff M N a hNZ hWAL]
    exact Or.inl ⟨j, hij, hs.1⟩
  · apply bstar_of_forced M N a hM
    rw [forced_true_iff M N a hNZ hWAL]
    exact Or.inl ⟨j, hij, hs.2⟩

private lemma bstar_right (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hM : 0 < M) {i j : Fin N} (hij : i < j) :
    bstar M N a j (a i j).val = false ∧ bstar M N a j ((a i j).val + 1) = false := by
  have hs := inPair_self M (a i j).val
  constructor
  · apply bstar_of_forced M N a hM
    rw [forced_false_iff M N a hNZ hWAR]
    exact Or.inl ⟨i, hij, hs.1⟩
  · apply bstar_of_forced M N a hM
    rw [forced_false_iff M N a hNZ hWAR]
    exact Or.inl ⟨i, hij, hs.2⟩

private lemma bstar_no_island (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 2 ≤ M) (j : Fin N) (t : ℕ)
    (hflip : bstar M N a j t ≠ bstar M N a j (t + 1)) :
    bstar M N a j (t + 1) = bstar M N a j (t + 2) := by
  unfold bstar at hflip ⊢
  cases hw : walk (forced M N a j) (t + 1 + 2 * M) (2 * M) with
  | none =>
    have hnone_all : ∀ d < 2 * M, forced M N a j (t + 1 + 2 * M - d) = none := by
      intro d hd
      by_contra hne
      cases hfd : forced M N a j (t + 1 + 2 * M - d) with
      | none => exact hne hfd
      | some b =>
        have hstep : ∀ m ≤ d, ∃ bm, walk (forced M N a j) (t + 1 + 2 * M - (d - m)) (m + 1) = some bm := by
          intro m hm
          induction m with
          | zero =>
            simp only [Nat.sub_zero]
            exact ⟨b, by simp [walk, hfd]⟩
          | succ m ih =>
            rcases ih (by omega) with ⟨bm, hbm⟩
            have hlt : t + 1 + 2 * M - (d - m) = (t + 1 + 2 * M - (d - (m + 1))) - 1 := by omega
            cases hfcur : forced M N a j (t + 1 + 2 * M - (d - (m + 1))) with
            | some b' => exact ⟨b', by simp [walk, hfcur]⟩
            | none =>
              refine ⟨bm, ?_⟩
              unfold walk
              rw [hfcur, ← hlt]
              exact hbm
        rcases hstep d (le_refl d) with ⟨bm, hbm⟩
        simp only [Nat.sub_self, Nat.sub_zero] at hbm
        have hle : d + 1 ≤ 2 * M := by omega
        have hreach : ∀ k, d + 1 ≤ k → walk (forced M N a j) (t + 1 + 2 * M) k = some bm := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ihk =>
            by_cases heq : d + 1 = k + 1
            · have hkd : k = d := by omega
              subst hkd
              exact hbm
            · exact walk_mono _ k _ bm (ihk (by omega))
        rw [hreach (2 * M) hle] at hw
        simp at hw
    have hnone_t : walk (forced M N a j) (t + 2 * M) (2 * M) = none := by
      by_contra hne
      cases hwt : walk (forced M N a j) (t + 2 * M) (2 * M) with
      | none => exact hne hwt
      | some b =>
        have hex : ∃ d < 2 * M, (forced M N a j (t + 2 * M - d)).isSome := by
          have : ∀ k s, (walk (forced M N a j) s k).isSome → ∃ d < k, (forced M N a j (s - d)).isSome := by
            intro k
            induction k with
            | zero => intro s hs; simp [walk] at hs
            | succ k ih =>
              intro s hs
              unfold walk at hs
              cases hfs : forced M N a j s with
              | some b' => exact ⟨0, by omega, by simp [hfs]⟩
              | none =>
                rw [hfs] at hs
                rcases ih (s - 1) hs with ⟨d, hd, hfd⟩
                exact ⟨d + 1, by omega, by rwa [show s - (d + 1) = s - 1 - d by omega]⟩
          exact this (2 * M) (t + 2 * M) (by simp [hwt])
        rcases hex with ⟨d, hd, hfd⟩
        cases hval : forced M N a j (t + 2 * M - d) with
        | none => simp [hval] at hfd
        | some b' =>
          have h0 := hnone_all (d + 1)
          by_cases hd1 : d + 1 < 2 * M
          · have heq : t + 1 + 2 * M - (d + 1) = t + 2 * M - d := by omega
            rw [heq, hval] at h0
            specialize h0 hd1
            simp at h0
          · have hdM : d = 2 * M - 1 := by omega
            have hper : forced M N a j (t + 1 + 2 * M - 0) = forced M N a j (t + 2 * M - d) := by
              rw [hdM, show t + 1 + 2 * M - 0 = (t + 2 * M - (2 * M - 1)) + 2 * M by omega, forced_period]
            have h00 := hnone_all 0 (by omega)
            rw [hper, hval] at h00
            simp at h00
    have hnone_t2 : walk (forced M N a j) (t + 2 + 2 * M) (2 * M) = none := by
      by_contra hne
      cases hwt2 : walk (forced M N a j) (t + 2 + 2 * M) (2 * M) with
      | none => exact hne hwt2
      | some b =>
        have hf_all_none : ∀ s, forced M N a j s = none := by
          intro s
          have hmod : s % (2 * M) < 2 * M := Nat.mod_lt s (by omega)
          have hrange : ∃ d < 2 * M, (t + 1 + 2 * M - d) % (2 * M) = s % (2 * M) := by
            let r1 := (t + 1) % (2 * M)
            let r2 := s % (2 * M)
            have hr1_lt : r1 < 2 * M := Nat.mod_lt (t + 1) (by omega)
            have hr2_lt : r2 < 2 * M := Nat.mod_lt s (by omega)
            have hr1_le : r1 ≤ t + 1 := Nat.mod_le (t + 1) (2 * M)
            have hdiv : t + 1 = (t + 1) / (2 * M) * (2 * M) + r1 := by
              rw [mul_comm]
              exact (Nat.div_add_mod (t + 1) (2 * M)).symm
            by_cases hle : r2 ≤ r1
            · refine ⟨r1 - r2, by omega, ?_⟩
              have hmul_eq : ((t + 1) / (2 * M) + 1) * (2 * M) = (t + 1) / (2 * M) * (2 * M) + 2 * M := by ring
              have hfull : t + 1 + 2 * M - (r1 - r2) = ((t + 1) / (2 * M) + 1) * (2 * M) + r2 := by
                rw [hmul_eq]; omega
              rw [hfull, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmod]
            · refine ⟨2 * M + r1 - r2, by omega, ?_⟩
              have hfull : t + 1 + 2 * M - (2 * M + r1 - r2) = ((t + 1) / (2 * M)) * (2 * M) + r2 := by omega
              rw [hfull, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmod]
          rcases hrange with ⟨d, hd, hmod_eq⟩
          have hmod_fn : ∀ x y, x % (2 * M) = y % (2 * M) → forced M N a j x = forced M N a j y := by
            intro x y hxy
            unfold forced
            simp only [inPair_mod M _ x y hxy]
          rw [← hmod_fn _ _ hmod_eq]
          exact hnone_all d hd
        have : ∀ k s, walk (forced M N a j) s k = none := by
          intro k
          induction k with
          | zero => intro s; rfl
          | succ k ih => intro s; simp [walk, hf_all_none s, ih]
        rw [this] at hwt2
        simp at hwt2
    rw [hw, hnone_t] at hflip
    rw [hnone_t2]
    set r := t % (2 * M)
    have hr_lt : r < 2 * M := Nat.mod_lt t (by omega)
    have hmod1 : (t + 1) % (2 * M) = (r + 1) % (2 * M) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * M)]
    have hmod2 : (t + 2) % (2 * M) = (r + 2) % (2 * M) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < 2 * M)]
    dsimp only at hflip ⊢
    simp only [ne_eq, decide_eq_decide] at hflip ⊢
    rw [hmod1] at hflip ⊢
    rw [hmod2]
    rcases lt_trichotomy (r + 1) M with hlt | heq | hgt
    · have hm1 : (r + 1) % (2 * M) = r + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm1] at hflip
      exact absurd (iff_of_true (by omega) (by omega)) hflip
    · have hm1 : (r + 1) % (2 * M) = M := by rw [heq, Nat.mod_eq_of_lt (by omega)]
      have hm2 : (r + 2) % (2 * M) = M + 1 := by
        rw [show r + 2 = M + 1 by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hm1, hm2]
      exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · by_cases htop : r + 1 = 2 * M
      · have hm1 : (r + 1) % (2 * M) = 0 := by rw [htop, Nat.mod_self]
        have hm2 : (r + 2) % (2 * M) = 1 := by
          rw [show r + 2 = 1 + 2 * M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm1, hm2]
        exact ⟨fun _ => by omega, fun _ => by omega⟩
      · have hm1 : (r + 1) % (2 * M) = r + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm1] at hflip
        exact absurd (iff_of_false (by omega) (by omega)) hflip
  | some b =>
    have hft1 : forced M N a j (t + 1 + 2 * M) = some b := by
      by_contra hne
      cases hfc : forced M N a j (t + 1 + 2 * M) with
      | some b' =>
        have hws : walk (forced M N a j) (t + 1 + 2 * M) (2 * M) = some b' :=
          walk_of_self _ (2 * M) _ (by omega) b' hfc
        rw [hws] at hw
        injection hw with hbb
        rw [hbb] at hfc
        exact hne hfc
      | none =>
        have hpred := walk_eq_pred (forced M N a j) (2 * M) (t + 1 + 2 * M) (by omega) b hfc hw
        rw [show t + 1 + 2 * M - 1 = t + 2 * M by omega] at hpred
        rw [hpred, hw] at hflip
        exact hflip rfl
    have hpair := forced_pair M N a hNZ hWAR hWAL j (t + 1 + 2 * M) (by omega) b hft1
    rcases hpair with hpre | hsuc
    · rw [show t + 1 + 2 * M - 1 = t + 2 * M by omega] at hpre
      have hwt := walk_of_self (forced M N a j) (2 * M) (t + 2 * M) (by omega) b hpre
      rw [hwt, hw] at hflip
      exact False.elim (hflip rfl)
    · rw [show t + 1 + 2 * M + 1 = t + 2 + 2 * M by omega] at hsuc
      have hwt2 := walk_of_self (forced M N a j) (2 * M) (t + 2 + 2 * M) (by omega) b hsuc
      rw [hwt2]

private lemma bstar_mod (M N : ℕ) (a : Fin N → Fin N → Fin M) (_hM : 0 < M) (j : Fin N) (t : ℕ) :
    bstar M N a j (t % (2 * M)) = bstar M N a j t := by
  have hdiv : t = t % (2 * M) + (t / (2 * M)) * (2 * M) := by
    have := (Nat.div_add_mod t (2 * M)).symm
    nlinarith
  conv_rhs => rw [hdiv]
  generalize t / (2 * M) = q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show t % (2 * M) + (q + 1) * (2 * M) = (t % (2 * M) + q * (2 * M)) + 2 * M by ring]
    rw [bstar_period, ih]

private def encodeBits : (k : ℕ) → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | k + 1, f => encodeBits k f + if f k then 2 ^ k else 0

private lemma encodeBits_lt (k : ℕ) (f : ℕ → Bool) : encodeBits k f < 2 ^ k := by
  induction k with
  | zero => simp [encodeBits]
  | succ k ih =>
    unfold encodeBits
    rw [pow_succ']
    split_ifs <;> omega

private lemma testBit_encodeBits (k : ℕ) (f : ℕ → Bool) (i : ℕ) (hi : i < k) :
    (encodeBits k f).testBit i = f i := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold encodeBits
    have hlt := encodeBits_lt k f
    by_cases heq : i = k
    · subst heq
      rw [Nat.testBit_eq_decide_div_mod_eq]
      split_ifs with hfk
      · have hq : (encodeBits i f + 2 ^ i) / 2 ^ i = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hlt]
        simp [hq, hfk]
      · have hq : encodeBits i f / 2 ^ i = 0 := Nat.div_eq_of_lt hlt
        simp [hq, hfk]
    · have hik : i < k := by omega
      have hhi : (encodeBits k f + if f k then 2 ^ k else 0).testBit i = (encodeBits k f).testBit i := by
        split_ifs
        · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hik)]
          have hev : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
          rcases hev with ⟨c, hc⟩
          have hdiv : (encodeBits k f + 2 ^ k) / 2 ^ i = encodeBits k f / 2 ^ i + 2 * c := by
            rw [hpow, hc, ← mul_assoc, mul_comm (2 ^ i) 2, mul_assoc, mul_comm (2 ^ i) c, ← mul_assoc]
            rw [show 2 * c * 2 ^ i = (2 * c) * 2 ^ i by ring]
            exact Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)
          rw [hdiv, Nat.add_mul_mod_self_left]
        · simp
      rw [hhi, ih hik]

end BStar

/-! ### Section 2: `M = 13` 26-bit mask algebra, `TBClique`, and `D_26` symmetry -/

section Core13

private def bit13 (m : Fin 8192) (t : ℕ) : Bool :=
  let r := t % 26
  if r < 13 then m.val.testBit r else !(m.val.testBit (r - 13))

private def word39 (m : ℕ) : ℕ :=
  m + (8191 - m) * 8192 + m * 67108864

private def mask26 (m : ℕ) : ℕ :=
  let w := word39 m
  encodeBits 26 (fun d => (w / 2 ^ d) % 4 == 3)

private def opp26 (x : ℕ) : ℕ :=
  (x % 8192) * 8192 + x / 8192

private def pairMask (x y : ℕ) : ℕ :=
  x &&& opp26 y

private def hasCommonBit : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | d + 1, x, y =>
    if x == 0 || y == 0 then false
    else (x % 2 == 1 && y % 2 == 1) || hasCommonBit d (x / 2) (y / 2)

private def pairCompat (x y : ℕ) : Bool :=
  hasCommonBit 26 x (opp26 y)

private def hasIsland : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, w => (w % 8 == 2 || w % 8 == 5) || hasIsland k (w / 2)

private def valid13 (m : ℕ) : Bool :=
  !hasIsland 13 (word39 m)

private def checkTri26 (d1 d2 d3 : ℕ) : Bool :=
  let a := d1 % 26
  let b := d2 % 26
  let c := d3 % 26
  let t1 := (b + 26 - a) % 26
  let t2 := (c + 26 - b) % 26
  let t3 := (a + 26 - c) % 26
  let ok1 := decide (2 ≤ t1 ∧ t1 ≤ 13 ∧ 2 ≤ t2 ∧ t2 ≤ 13 ∧ 2 ≤ t3 ∧ t3 ≤ 13 ∧ t1 + t2 + t3 = 26)
  let s1 := (26 - t1) % 26
  let s2 := (26 - t2) % 26
  let s3 := (26 - t3) % 26
  let ok2 := decide (2 ≤ s1 ∧ s1 ≤ 13 ∧ 2 ≤ s2 ∧ s2 ≤ 13 ∧ 2 ≤ s3 ∧ s3 ≤ 13 ∧ s1 + s2 + s3 = 26)
  ok1 || ok2

private lemma testBit_compl_13 (m i : ℕ) (hm : m < 8192) (hi : i < 13) :
    (8191 - m).testBit i = !(m.testBit i) := by
  have hp_pos : 0 < 2 ^ i := Nat.two_pow_pos i
  have hpow : 2 ^ 13 = 2 ^ i * 2 ^ (13 - i) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hi)]
  have hpow2 : 2 ≤ 2 ^ (13 - i) := by
    have : 1 ≤ 13 - i := by omega
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (13 - i) := Nat.pow_le_pow_right (by omega) this
  have h8191 : 8191 = (2 ^ (13 - i) - 1) * 2 ^ i + (2 ^ i - 1) := by
    have hmul : (2 ^ (13 - i) - 1) * 2 ^ i = 2 ^ 13 - 2 ^ i := by
      rw [Nat.sub_mul, one_mul, mul_comm, ← hpow]
    have hlt : 2 ^ i ≤ 2 ^ 13 := Nat.pow_le_pow_right (by omega) (le_of_lt hi)
    have h213 : 2 ^ 13 = 8192 := by decide
    omega
  have hm_eq : m = (m / 2 ^ i) * 2 ^ i + m % 2 ^ i := by
    rw [mul_comm]; exact (Nat.div_add_mod m (2 ^ i)).symm
  have hm_mod : m % 2 ^ i < 2 ^ i := Nat.mod_lt m hp_pos
  have hm_div : m / 2 ^ i ≤ 2 ^ (13 - i) - 1 := by
    have : m / 2 ^ i < 2 ^ (13 - i) := by
      rw [Nat.div_lt_iff_lt_mul hp_pos, mul_comm, ← hpow]; exact hm
    omega
  have hsub : 8191 - m = (2 ^ (13 - i) - 1 - m / 2 ^ i) * 2 ^ i + (2 ^ i - 1 - m % 2 ^ i) := by
    have : (2 ^ (13 - i) - 1 - m / 2 ^ i) * 2 ^ i + (m / 2 ^ i) * 2 ^ i = (2 ^ (13 - i) - 1) * 2 ^ i := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hm_div]
    omega
  have hdiv : (8191 - m) / 2 ^ i = 2 ^ (13 - i) - 1 - m / 2 ^ i := by
    rw [hsub, Nat.add_comm, Nat.add_mul_div_right _ _ hp_pos,
      Nat.div_eq_of_lt (by omega : 2 ^ i - 1 - m % 2 ^ i < 2 ^ i), zero_add]
  have hev : 2 ∣ 2 ^ (13 - i) := dvd_pow_self 2 (by omega)
  rcases hev with ⟨k, hk⟩
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
  have hmod1 : (2 ^ (13 - i) - 1 - m / 2 ^ i) % 2 = 1 - (m / 2 ^ i) % 2 := by omega
  rw [hmod1]
  have hlt2 : (m / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h : (m / 2 ^ i) % 2 with
  | zero => simp
  | succ r =>
    have hr : r = 0 := by omega
    subst hr; simp

private lemma word39_testBit (m : Fin 8192) (t : ℕ) (ht : t < 39) :
    (word39 m.val).testBit t = bit13 m t := by
  unfold word39 bit13
  dsimp only
  have hm : m.val < 8192 := m.isLt
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h13 : t < 13
  · have hpow13 : 8192 = 2 ^ t * 2 ^ (13 - t) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt h13)]; decide
    have hpow26 : 67108864 = 2 ^ t * 2 ^ (26 - t) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]; decide
    have hdiv : (m.val + (8191 - m.val) * 8192 + m.val * 67108864) / 2 ^ t =
        m.val / 2 ^ t + (8191 - m.val) * 2 ^ (13 - t) + m.val * 2 ^ (26 - t) := by
      rw [show m.val + (8191 - m.val) * 8192 + m.val * 67108864 =
          m.val + ((8191 - m.val) * 2 ^ (13 - t) + m.val * 2 ^ (26 - t)) * 2 ^ t by
        rw [Nat.add_mul, mul_assoc, mul_comm (2 ^ (13 - t)), ← hpow13, mul_assoc, mul_comm (2 ^ (26 - t)), ← hpow26]; ring]
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos t)]; omega
    have hev1 : 2 ∣ 2 ^ (13 - t) := dvd_pow_self 2 (by omega)
    have hev2 : 2 ∣ 2 ^ (26 - t) := dvd_pow_self 2 (by omega)
    rcases hev1 with ⟨k1, hk1⟩; rcases hev2 with ⟨k2, hk2⟩
    rw [hdiv, hk1, hk2, show m.val / 2 ^ t + (8191 - m.val) * (2 * k1) + m.val * (2 * k2) =
        m.val / 2 ^ t + 2 * ((8191 - m.val) * k1 + m.val * k2) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : t < 26), if_pos h13,
      Nat.testBit_eq_decide_div_mod_eq]
  · by_cases h26 : t < 26
    · have ht13 : t - 13 < 13 := by omega
      have hpowt : 2 ^ t = 8192 * 2 ^ (t - 13) := by
        rw [show (8192 : ℕ) = 2 ^ 13 by decide, ← pow_add, show 13 + (t - 13) = t by omega]
      have hpow26 : 67108864 = 2 ^ t * 2 ^ (26 - t) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt h26)]; decide
      have hdiv : (m.val + (8191 - m.val) * 8192 + m.val * 67108864) / 2 ^ t =
          (8191 - m.val) / 2 ^ (t - 13) + m.val * 2 ^ (26 - t) := by
        rw [show m.val + (8191 - m.val) * 8192 + m.val * 67108864 =
            (m.val + (8191 - m.val) * 8192) + (m.val * 2 ^ (26 - t)) * 2 ^ t by
          rw [mul_assoc, mul_comm (2 ^ (26 - t)), ← hpow26]]
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos t), hpowt, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (by omega : 0 < 8192), Nat.div_eq_of_lt hm, zero_add]
      have hev2 : 2 ∣ 2 ^ (26 - t) := dvd_pow_self 2 (by omega)
      rcases hev2 with ⟨k2, hk2⟩
      rw [hdiv, hk2, show (8191 - m.val) / 2 ^ (t - 13) + m.val * (2 * k2) =
          (8191 - m.val) / 2 ^ (t - 13) + 2 * (m.val * k2) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h26, if_neg h13,
        ← Nat.testBit_eq_decide_div_mod_eq, testBit_compl_13 m.val (t - 13) hm ht13]
    · have ht26 : t - 26 < 13 := by omega
      have hpowt : 2 ^ t = 67108864 * 2 ^ (t - 26) := by
        rw [show (67108864 : ℕ) = 2 ^ 26 by decide, ← pow_add, show 26 + (t - 26) = t by omega]
      have hlt26 : m.val + (8191 - m.val) * 8192 < 67108864 := by omega
      have hdiv : (m.val + (8191 - m.val) * 8192 + m.val * 67108864) / 2 ^ t = m.val / 2 ^ (t - 26) := by
        rw [hpowt, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by omega : 0 < 67108864),
          Nat.div_eq_of_lt hlt26, zero_add]
      rw [hdiv, show t % 26 = t - 26 by omega, if_pos ht26, ← Nat.testBit_eq_decide_div_mod_eq]

private lemma mask26_testBit (m : Fin 8192) (d : ℕ) (hd : d < 26) :
    (mask26 m.val).testBit d = (bit13 m d && bit13 m (d + 1)) := by
  unfold mask26
  rw [testBit_encodeBits 26 _ d hd]
  have h0 := word39_testBit m d (by omega)
  have h1 := word39_testBit m (d + 1) (by omega)
  rw [Nat.testBit_eq_decide_div_mod_eq] at h0 h1
  set q := word39 m.val / 2 ^ d
  have hq1 : word39 m.val / 2 ^ (d + 1) = q / 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
  rw [hq1] at h1
  rw [← h0, ← h1]
  have h4 : q % 4 < 4 := Nat.mod_lt q (by omega)
  have hq0 : q % 2 = (q % 4) % 2 := by omega
  have hq2 : (q / 2) % 2 = (q % 4) / 2 := by omega
  rw [hq0, hq2]
  have : ∀ r : Fin 4, (r.val == 3) = (decide (r.val % 2 = 1) && decide (r.val / 2 = 1)) := by decide
  exact this ⟨q % 4, h4⟩

private lemma mask26_lt (m : ℕ) : mask26 m < 2 ^ 26 :=
  encodeBits_lt 26 _

private lemma opp26_testBit (x : ℕ) (hx : x < 2 ^ 26) (d : ℕ) (hd : d < 26) :
    (opp26 x).testBit d = x.testBit ((d + 13) % 26) := by
  unfold opp26
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have h26 : (2 ^ 26 : ℕ) = 8192 * 8192 := by decide
  by_cases h13 : d < 13
  · have hpow : 8192 = 2 ^ d * 2 ^ (13 - d) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt h13)]; decide
    have hdiv : ((x % 8192) * 8192 + x / 8192) / 2 ^ d =
        (x % 8192) * 2 ^ (13 - d) + x / 2 ^ (d + 13) := by
      rw [show (x % 8192) * 8192 + x / 8192 = x / 8192 + ((x % 8192) * 2 ^ (13 - d)) * 2 ^ d by
        rw [mul_assoc, mul_comm (2 ^ (13 - d)), ← hpow]; omega]
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos d), Nat.div_div_eq_div_mul,
        show (8192 : ℕ) * 2 ^ d = 2 ^ (d + 13) by rw [show (8192 : ℕ) = 2 ^ 13 by decide, ← pow_add, Nat.add_comm]]
      omega
    have hev : 2 ∣ 2 ^ (13 - d) := dvd_pow_self 2 (by omega)
    rcases hev with ⟨k, hk⟩
    rw [hdiv, hk, show (x % 8192) * (2 * k) + x / 2 ^ (d + 13) = x / 2 ^ (d + 13) + 2 * ((x % 8192) * k) by ring,
      Nat.add_mul_mod_self_left, show (d + 13) % 26 = d + 13 by omega]
  · have hpow : 2 ^ d = 8192 * 2 ^ (d - 13) := by
      rw [show (8192 : ℕ) = 2 ^ 13 by decide, ← pow_add, show 13 + (d - 13) = d by omega]
    have hlt : x / 8192 < 8192 := by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    have hdiv : ((x % 8192) * 8192 + x / 8192) / 2 ^ d = (x % 8192) / 2 ^ (d - 13) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < 8192),
        Nat.div_eq_of_lt hlt, zero_add]
    have hmod_div : ((x % 8192) / 2 ^ (d - 13)) % 2 = (x / 2 ^ (d - 13)) % 2 := by
      have hd13 : d - 13 < 13 := by omega
      have hpow13 : 8192 = 2 ^ (d - 13) * 2 ^ (13 - (d - 13)) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hd13)]; decide
      have hx_eq : x = x % 8192 + (x / 8192) * 8192 := by
        have := (Nat.div_add_mod x 8192).symm; nlinarith
      have hxd : x / 2 ^ (d - 13) = (x % 8192) / 2 ^ (d - 13) + (x / 8192) * 2 ^ (13 - (d - 13)) := by
        conv_lhs => rw [hx_eq]
        rw [show x % 8192 + (x / 8192) * 8192 = x % 8192 + ((x / 8192) * 2 ^ (13 - (d - 13))) * 2 ^ (d - 13) by
          rw [mul_assoc, mul_comm (2 ^ (13 - (d - 13))), ← hpow13]]
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
      have hev : 2 ∣ 2 ^ (13 - (d - 13)) := dvd_pow_self 2 (by omega)
      rcases hev with ⟨k, hk⟩
      rw [hxd, hk, show (x % 8192) / 2 ^ (d - 13) + (x / 8192) * (2 * k) =
          (x % 8192) / 2 ^ (d - 13) + 2 * ((x / 8192) * k) by ring, Nat.add_mul_mod_self_left]
    rw [hdiv, hmod_div, show (d + 13) % 26 = d - 13 by omega]

private lemma opp26_lt (x : ℕ) (hx : x < 2 ^ 26) : opp26 x < 2 ^ 26 := by
  unfold opp26
  have h1 : x % 8192 < 8192 := Nat.mod_lt x (by omega)
  have h2 : x / 8192 < 8192 := by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  omega

private lemma pairMask_testBit (x y : ℕ) (hy : y < 2 ^ 26) (d : ℕ) (hd : d < 26) :
    (pairMask x y).testBit d = (x.testBit d && y.testBit ((d + 13) % 26)) := by
  unfold pairMask
  rw [Nat.testBit_and, opp26_testBit y hy d hd]

private lemma hasCommonBit_iff (d x y : ℕ) (hx : x < 2 ^ d) (hy : y < 2 ^ d) :
    hasCommonBit d x y = true ↔ x &&& y ≠ 0 := by
  induction d generalizing x y with
  | zero =>
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [hasCommonBit]
  | succ d ih =>
    unfold hasCommonBit
    by_cases hxy0 : x == 0 || y == 0
    · rw [if_pos hxy0]
      simp only [Bool.or_eq_true, beq_iff_eq] at hxy0
      rcases hxy0 with rfl | rfl <;> simp
    · rw [if_neg hxy0]
      have hx2 : x / 2 < 2 ^ d := by rw [pow_succ'] at hx; omega
      have hy2 : y / 2 < 2 ^ d := by rw [pow_succ'] at hy; omega
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, ih (x / 2) (y / 2) hx2 hy2]
      constructor
      · intro h hzero
        rcases h with ⟨h1, h2⟩ | hrec
        · have hb := congrArg (fun n => n.testBit 0) hzero
          rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at hb
          simp [h1, h2] at hb
        · apply hrec
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two]
          have hb := congrArg (fun n => n.testBit (k + 1)) hzero
          rwa [Nat.zero_testBit, Nat.testBit_and] at hb
      · intro hne
        by_cases h0 : x % 2 = 1 ∧ y % 2 = 1
        · exact Or.inl h0
        · right; intro hdiv0; apply hne
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.zero_testBit, Nat.testBit_and]
          cases k with
          | zero =>
            rw [Nat.testBit_zero, Nat.testBit_zero]
            have : x % 2 < 2 := Nat.mod_lt x (by omega)
            have : y % 2 < 2 := Nat.mod_lt y (by omega)
            by_cases hx1 : x % 2 = 1 <;> by_cases hy1 : y % 2 = 1 <;> simp_all
          | succ k =>
            have hb := congrArg (fun n => n.testBit k) hdiv0
            rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two] at hb
            exact hb

private lemma pairCompat_iff (x y : ℕ) (hx : x < 2 ^ 26) (hy : y < 2 ^ 26) :
    pairCompat x y = true ↔ pairMask x y ≠ 0 :=
  hasCommonBit_iff 26 x (opp26 y) hx (opp26_lt y hy)

private lemma hasIsland_iff (k w : ℕ) :
    hasIsland k w = true ↔ ∃ i < k, w.testBit i ≠ w.testBit (i + 1) ∧ w.testBit (i + 1) ≠ w.testBit (i + 2) := by
  induction k generalizing w with
  | zero => simp [hasIsland]
  | succ k ih =>
    unfold hasIsland
    simp only [Bool.or_eq_true, beq_iff_eq, ih (w / 2)]
    have h0 : (w % 8 = 2 ∨ w % 8 = 5) ↔ (w.testBit 0 ≠ w.testBit 1 ∧ w.testBit 1 ≠ w.testBit 2) := by
      have hb0 : w.testBit 0 = decide ((w % 8) % 2 = 1) := by
        rw [Nat.testBit_eq_decide_div_mod_eq]; show decide (w / 1 % 2 = 1) = _; congr 2; omega
      have hb1 : w.testBit 1 = decide (((w % 8) / 2) % 2 = 1) := by
        rw [Nat.testBit_eq_decide_div_mod_eq]; show decide (w / 2 % 2 = 1) = _; congr 2; omega
      have hb2 : w.testBit 2 = decide (((w % 8) / 4) % 2 = 1) := by
        rw [Nat.testBit_eq_decide_div_mod_eq]; show decide (w / 4 % 2 = 1) = _; congr 2; omega
      rw [hb0, hb1, hb2]
      have h8 : w % 8 < 8 := Nat.mod_lt w (by omega)
      have : ∀ r : Fin 8, (r.val = 2 ∨ r.val = 5) ↔
          (decide (r.val % 2 = 1) ≠ decide ((r.val / 2) % 2 = 1) ∧
           decide ((r.val / 2) % 2 = 1) ≠ decide ((r.val / 4) % 2 = 1)) := by decide
      exact this ⟨w % 8, h8⟩
    constructor
    · intro h
      rcases h with hhead | ⟨i, hi, h1, h2⟩
      · exact ⟨0, Nat.zero_lt_succ k, h0.mp hhead⟩
      · refine ⟨i + 1, by omega, ?_, ?_⟩
        · simpa [Nat.testBit_div_two] using h1
        · simpa [Nat.testBit_div_two] using h2
    · rintro ⟨i, hi, h1, h2⟩
      cases i with
      | zero => exact Or.inl (h0.mpr ⟨h1, h2⟩)
      | succ i =>
        right
        refine ⟨i, by omega, ?_, ?_⟩
        · simpa [Nat.testBit_div_two] using h1
        · simpa [Nat.testBit_div_two] using h2

private lemma valid13_of_no_island (m : Fin 8192)
    (hni : ∀ t < 13, bit13 m t ≠ bit13 m (t + 1) → bit13 m (t + 1) = bit13 m (t + 2)) :
    valid13 m.val = true := by
  unfold valid13
  rw [Bool.not_eq_true']
  cases h : hasIsland 13 (word39 m.val) with
  | false => rfl
  | true =>
    rcases (hasIsland_iff 13 (word39 m.val)).mp h with ⟨i, hi, h1, h2⟩
    rw [word39_testBit m i (by omega), word39_testBit m (i + 1) (by omega)] at h1
    rw [word39_testBit m (i + 1) (by omega), word39_testBit m (i + 2) (by omega)] at h2
    exact absurd (hni i hi h1) h2

private lemma bit13_antipodal (m : Fin 8192) (t : ℕ) :
    bit13 m ((t + 13) % 26) = !(bit13 m t) := by
  unfold bit13
  dsimp only
  rw [Nat.mod_mod]
  by_cases h13 : t % 26 < 13
  · have hm : (t + 13) % 26 = t % 26 + 13 := by omega
    rw [hm, if_neg (by omega), if_pos h13, show t % 26 + 13 - 13 = t % 26 by omega]
  · have hm : (t + 13) % 26 = t % 26 - 13 := by omega
    rw [hm, if_pos (by omega), if_neg h13, Bool.not_not]

private lemma pairMask_mask26_self (m : Fin 8192) :
    pairMask (mask26 m.val) (mask26 m.val) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro d
  rw [Nat.zero_testBit]
  by_cases hd : d < 26
  · rw [pairMask_testBit _ _ (mask26_lt _) d hd, mask26_testBit m d hd,
      mask26_testBit m ((d + 13) % 26) (Nat.mod_lt _ (by omega)), bit13_antipodal]
    cases bit13 m d <;> simp
  · unfold pairMask
    rw [Nat.testBit_and]
    have hhi : (mask26 m.val).testBit d = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (mask26_lt _) (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hhi]

/-- Abstract TB-realizable clique of 26-bit masks. -/
private structure TBClique (N : ℕ) where
  mask : Fin N → ℕ
  dir  : Fin N → Fin N → Fin 26
  hlt  : ∀ i, mask i < 2 ^ 26
  hopp : ∀ i j, i ≠ j → (dir j i).val = ((dir i j).val + 13) % 26
  hmem : ∀ i j, i ≠ j → (pairMask (mask i) (mask j)).testBit (dir i j).val = true
  htri : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
    checkTri26 (dir i j).val (dir j k).val (dir k i).val = true

private lemma checkTri26_cyc (a b c : ℕ) (h : checkTri26 a b c = true) :
    checkTri26 b c a = true := by
  unfold checkTri26 at h ⊢
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with ⟨h1, h2, h3, h4, h5, h6, hs⟩ | ⟨h1, h2, h3, h4, h5, h6, hs⟩
  · left; exact ⟨h3, h4, h5, h6, h1, h2, by omega⟩
  · right; exact ⟨h3, h4, h5, h6, h1, h2, by omega⟩

private lemma mod26_rev_sub (x y : ℕ) (hx : x < 26) (hy : y < 26) :
    ((x + 13) % 26 + 26 - (y + 13) % 26) % 26 = (26 - (y + 26 - x) % 26) % 26 := by
  have h : ∀ x0 y0 : Fin 26,
      ((x0.val + 13) % 26 + 26 - (y0.val + 13) % 26) % 26 = (26 - (y0.val + 26 - x0.val) % 26) % 26 := by decide
  exact h ⟨x, hx⟩ ⟨y, hy⟩

private lemma checkTri26_rev (a b c : ℕ) (ha : a < 26) (hb : b < 26) (hc : c < 26)
    (h : checkTri26 a b c = true) :
    checkTri26 ((c + 13) % 26) ((b + 13) % 26) ((a + 13) % 26) = true := by
  unfold checkTri26 at h ⊢
  simp only [Bool.or_eq_true, decide_eq_true_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hc, Nat.mod_mod] at h ⊢
  rw [mod26_rev_sub b c hb hc, mod26_rev_sub a b ha hb, mod26_rev_sub c a hc ha]
  rcases h with ⟨h1, h2, h3, h4, h5, h6, hs⟩ | ⟨h1, h2, h3, h4, h5, h6, hs⟩
  · right; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private lemma checkTri26_of_ordered (x y z : ℕ) (hx : x < 13) (hy : y < 13) (hz : z < 13)
    (hTB : (x ≤ z ∧ z ≤ y) ∨ (y ≤ z ∧ z ≤ x))
    (hNZ : x + 2 ≤ y ∨ y + 2 ≤ x)
    (hWAR1 : ¬ (x = 0 ∧ z = 12)) (hWAR2 : ¬ (z = 0 ∧ x = 12))
    (hWAL1 : ¬ (z = 0 ∧ y = 12)) (hWAL2 : ¬ (y = 0 ∧ z = 12)) :
    checkTri26 x y (z + 13) = true := by
  unfold checkTri26
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rcases hNZ with hxy | hyx
  · rcases hTB with ⟨hxz, hzy⟩ | ⟨hyz, hzx⟩
    · left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · omega
  · rcases hTB with ⟨hxz, hzy⟩ | ⟨hyz, hzx⟩
    · omega
    · right; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Build a `TBClique N` directly from any `M = 13` `(TB)+(NZ)+(WAR)+(WAL)` configuration. -/
private noncomputable def mkTBClique13 {N : ℕ} (a : Fin N → Fin N → Fin 13)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 12))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 12)) :
    { T : TBClique N // ∀ i : Fin N, ∃ c : Fin 8192, valid13 c.val = true ∧ T.mask i = mask26 c.val } := by
  let code : Fin N → Fin 8192 := fun j => ⟨encodeBits 13 (bstar 13 N a j), encodeBits_lt 13 _⟩
  have hbit : ∀ (j : Fin N) (t : ℕ), bit13 (code j) t = bstar 13 N a j t := by
    intro j t
    unfold bit13
    dsimp only
    have hmod : bstar 13 N a j (t % 26) = bstar 13 N a j t := bstar_mod 13 N a (by omega) j t
    rw [← hmod]
    have hlt : t % 26 < 26 := Nat.mod_lt t (by omega)
    split_ifs with h13
    · exact testBit_encodeBits 13 (bstar 13 N a j) (t % 26) h13
    · rw [testBit_encodeBits 13 (bstar 13 N a j) (t % 26 - 13) (by omega)]
      have hant := bstar_antipodal 13 N a hNZ hWAR hWAL (by omega) j (t % 26 - 13)
      rw [show t % 26 - 13 + 13 = t % 26 by omega] at hant
      exact hant.symm
  have hval : ∀ j : Fin N, valid13 (code j).val = true := by
    intro j
    apply valid13_of_no_island
    intro t _ hflip
    simp only [hbit] at hflip ⊢
    exact bstar_no_island 13 N a hNZ hWAR hWAL (by omega) j t hflip
  let dir : Fin N → Fin N → Fin 26 := fun i j =>
    if i < j then ⟨(a i j).val, by omega⟩ else ⟨(a j i).val + 13, by omega⟩
  have hopp : ∀ i j : Fin N, i ≠ j → (dir j i).val = ((dir i j).val + 13) % 26 := by
    intro i j hij
    dsimp only [dir]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [if_neg (not_lt_of_gt hlt), if_pos hlt]
      dsimp only; have := (a i j).isLt; omega
    · rw [if_pos hgt, if_neg (not_lt_of_gt hgt)]
      dsimp only; have := (a j i).isLt; omega
  have hmem : ∀ i j : Fin N, i ≠ j →
      (pairMask (mask26 (code i).val) (mask26 (code j).val)).testBit (dir i j).val = true := by
    intro i j hij
    rw [pairMask_testBit _ _ (mask26_lt _) (dir i j).val (dir i j).isLt]
    rw [mask26_testBit (code i) (dir i j).val (dir i j).isLt]
    rw [mask26_testBit (code j) (((dir i j).val + 13) % 26) (Nat.mod_lt _ (by omega))]
    dsimp only [dir]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [if_pos hlt]
      dsimp only
      have hL := bstar_left 13 N a hNZ hWAL (by omega) hlt
      have hR := bstar_right 13 N a hNZ hWAR (by omega) hlt
      have haLt := (a i j).isLt
      have hmod : ((a i j).val + 13) % 26 = (a i j).val + 13 := by omega
      have hant1 := bstar_antipodal 13 N a hNZ hWAR hWAL (by omega) j (a i j).val
      have hant2 := bstar_antipodal 13 N a hNZ hWAR hWAL (by omega) j ((a i j).val + 1)
      rw [hmod, hbit, hbit, hbit, hbit, hL.1, hL.2, hant1, hR.1,
        show (a i j).val + 13 + 1 = (a i j).val + 1 + 13 by omega, hant2, hR.2]
      rfl
    · rw [if_neg (not_lt_of_gt hgt)]
      dsimp only
      have hL := bstar_left 13 N a hNZ hWAL (by omega) hgt
      have hR := bstar_right 13 N a hNZ hWAR (by omega) hgt
      have haLt := (a j i).isLt
      have hmod : ((a j i).val + 13 + 13) % 26 = (a j i).val := by omega
      have hant1 := bstar_antipodal 13 N a hNZ hWAR hWAL (by omega) i (a j i).val
      have hant2 := bstar_antipodal 13 N a hNZ hWAR hWAL (by omega) i ((a j i).val + 1)
      rw [hmod, hbit, hbit, hbit, hbit, hant1, hR.1,
        show (a j i).val + 13 + 1 = (a j i).val + 1 + 13 by omega, hant2, hR.2, hL.1, hL.2]
      rfl
  have hord : ∀ p q r : Fin N, p < q → q < r →
      checkTri26 (dir p q).val (dir q r).val (dir r p).val = true := by
    intro p q r hpq hqr
    have hpr : p < r := lt_trans hpq hqr
    dsimp only [dir]
    rw [if_pos hpq, if_pos hqr, if_neg (not_lt_of_gt hpr)]
    dsimp only
    exact checkTri26_of_ordered (a p q).val (a q r).val (a p r).val
      (a p q).isLt (a q r).isLt (a p r).isLt (hTB p q r hpq hqr) (hNZ p q r hpq hqr)
      (hWAR p q r hpq hpr) (hWAR p r q hpr hpq) (hWAL p q r hpr hqr) (hWAL q p r hqr hpr)
  have htri : ∀ i j k : Fin N, i ≠ j → j ≠ k → i ≠ k →
      checkTri26 (dir i j).val (dir j k).val (dir k i).val = true := by
    intro i j k hij hjk hik
    have hrev_app : ∀ x y z : Fin N, x ≠ y → y ≠ z → x ≠ z →
        checkTri26 (dir x y).val (dir y z).val (dir z x).val = true →
        checkTri26 (dir x z).val (dir z y).val (dir y x).val = true := by
      intro x y z hxy hyz hxz h
      have h1 := checkTri26_rev _ _ _ (dir x y).isLt (dir y z).isLt (dir z x).isLt h
      rw [← hopp z x hxz.symm, ← hopp y z hyz, ← hopp x y hxy] at h1
      exact h1
    rcases lt_or_gt_of_ne hij with h1 | h1 <;>
    rcases lt_or_gt_of_ne hjk with h2 | h2 <;>
    rcases lt_or_gt_of_ne hik with h3 | h3
    · exact hord i j k h1 h2
    · exact absurd (lt_trans h1 h2) (not_lt_of_gt h3)
    · exact hrev_app i k j hik hjk.symm hij (hord i k j h3 h2)
    · exact checkTri26_cyc _ _ _ (hord k i j h3 h1)
    · exact hrev_app i k j hik hjk.symm hij (checkTri26_cyc _ _ _ (hord j i k h1 h3))
    · exact checkTri26_cyc _ _ _ (checkTri26_cyc _ _ _ (hord j k i h2 h3))
    · exact absurd (lt_trans h2 h1) (not_lt_of_gt h3)
    · exact hrev_app i k j hik hjk.symm hij (checkTri26_cyc _ _ _ (checkTri26_cyc _ _ _ (hord k j i h2 h1)))
  exact ⟨⟨fun i => mask26 (code i).val, dir, fun i => mask26_lt _, hopp, hmem, htri⟩,
    fun i => ⟨code i, hval i, rfl⟩⟩

/-! ### Section 3: `D_26` Dihedral Action on `TBClique` -/

private def actDir (s : ℕ) (refl : Bool) (d : ℕ) : ℕ :=
  ((if refl then (26 - d % 26) % 26 else d % 26) + s) % 26

private def invActDir (s : ℕ) (refl : Bool) (d : ℕ) : ℕ :=
  let u := (d % 26 + 26 - s % 26) % 26
  if refl then (26 - u) % 26 else u

private def actMask26 (s : ℕ) (refl : Bool) (m : ℕ) : ℕ :=
  encodeBits 26 (fun d => (m / 2 ^ invActDir s refl d) % 2 == 1)

private def rot1 (m : ℕ) : ℕ :=
  (m % 33554432) * 2 + m / 33554432

private lemma actDir_lt (s : ℕ) (refl : Bool) (d : ℕ) : actDir s refl d < 26 :=
  Nat.mod_lt _ (by omega)

private lemma actDir_mod (s : ℕ) (refl : Bool) (d : ℕ) :
    actDir s refl d = actDir (s % 26) refl d := by
  cases refl <;> simp [actDir, Nat.add_mod]

private lemma invActDir_actDir (s : ℕ) (refl : Bool) (d : ℕ) (hd : d < 26) :
    invActDir s refl (actDir s refl d) = d := by
  have h : ∀ (r : Bool) (s0 d0 : Fin 26), invActDir s0.val r (actDir s0.val r d0.val) = d0.val := by decide
  have hs : s % 26 < 26 := Nat.mod_lt s (by omega)
  rw [actDir_mod s refl d]
  have heq2 : invActDir s refl (actDir (s % 26) refl d) = invActDir (s % 26) refl (actDir (s % 26) refl d) := by
    unfold invActDir; simp
  rw [heq2]
  exact h refl ⟨s % 26, hs⟩ ⟨d, hd⟩

private lemma actDir_opp (s : ℕ) (refl : Bool) (d : ℕ) (hd : d < 26) :
    actDir s refl ((d + 13) % 26) = (actDir s refl d + 13) % 26 := by
  have h : ∀ (r : Bool) (s0 d0 : Fin 26),
      actDir s0.val r ((d0.val + 13) % 26) = (actDir s0.val r d0.val + 13) % 26 := by decide
  have hs : s % 26 < 26 := Nat.mod_lt s (by omega)
  rw [actDir_mod s refl, actDir_mod s refl]
  exact h refl ⟨s % 26, hs⟩ ⟨d, hd⟩

private lemma mod26_sub_shift (a b s : ℕ) (ha : a < 26) (hb : b < 26) (hs : s < 26) :
    ((b + s) % 26 + 26 - (a + s) % 26) % 26 = (b + 26 - a) % 26 := by
  by_cases h1 : b + s < 26 <;> by_cases h2 : a + s < 26
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega
  · rw [Nat.mod_eq_of_lt h1, show (a + s) % 26 = a + s - 26 by omega]; omega
  · rw [show (b + s) % 26 = b + s - 26 by omega, Nat.mod_eq_of_lt h2]; omega
  · rw [show (b + s) % 26 = b + s - 26 by omega, show (a + s) % 26 = a + s - 26 by omega]; omega

private lemma mod26_sub_refl (a b s : ℕ) (ha : a < 26) (hb : b < 26) (hs : s < 26) :
    (((26 - b) % 26 + s) % 26 + 26 - ((26 - a) % 26 + s) % 26) % 26 = (26 - (b + 26 - a) % 26) % 26 := by
  have hb' : (26 - b) % 26 < 26 := Nat.mod_lt _ (by omega)
  have ha' : (26 - a) % 26 < 26 := Nat.mod_lt _ (by omega)
  rw [mod26_sub_shift ((26 - a) % 26) ((26 - b) % 26) s ha' hb' hs]
  by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
  · subst ha0; subst hb0; decide
  · subst ha0; rw [show (26 - 0) % 26 = 0 by decide, show (26 - b) % 26 = 26 - b by omega]; omega
  · subst hb0; rw [show (26 - 0) % 26 = 0 by decide, show (26 - a) % 26 = 26 - a by omega]
  · rw [show (26 - a) % 26 = 26 - a by omega, show (26 - b) % 26 = 26 - b by omega]; omega

private lemma actDir_tri (s : ℕ) (refl : Bool) (a b c : ℕ) (ha : a < 26) (hb : b < 26) (hc : c < 26)
    (h : checkTri26 a b c = true) :
    checkTri26 (actDir s refl a) (actDir s refl b) (actDir s refl c) = true := by
  have hs : s % 26 < 26 := Nat.mod_lt s (by omega)
  rw [actDir_mod s refl a, actDir_mod s refl b, actDir_mod s refl c]
  set s0 := s % 26
  unfold checkTri26 at h ⊢
  unfold actDir
  simp only [Bool.or_eq_true, decide_eq_true_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hc, Nat.mod_mod] at h ⊢
  cases refl
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [mod26_sub_shift a b s0 ha hb hs, mod26_sub_shift b c s0 hb hc hs, mod26_sub_shift c a s0 hc ha hs]
    exact h
  · simp only [↓reduceIte]
    rw [mod26_sub_refl a b s0 ha hb hs, mod26_sub_refl b c s0 hb hc hs, mod26_sub_refl c a s0 hc ha hs]
    rcases h with ⟨h1, h2, h3, h4, h5, h6, hsum⟩ | ⟨h1, h2, h3, h4, h5, h6, hsum⟩
    · right; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    · left; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private lemma actMask26_lt (s : ℕ) (refl : Bool) (m : ℕ) : actMask26 s refl m < 2 ^ 26 :=
  encodeBits_lt 26 _

private lemma actMask26_testBit (s : ℕ) (refl : Bool) (m d : ℕ) (hd : d < 26) :
    (actMask26 s refl m).testBit d = m.testBit (invActDir s refl d) := by
  unfold actMask26
  rw [testBit_encodeBits 26 _ d hd, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : m / 2 ^ invActDir s refl d % 2 = 1 <;> simp [h]

private lemma rot1_lt (m : ℕ) (hm : m < 2 ^ 26) : rot1 m < 2 ^ 26 := by
  unfold rot1
  have h1 : m % 33554432 < 33554432 := Nat.mod_lt m (by omega)
  have h2 : m / 33554432 < 2 := by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  omega

private lemma actMask26_one (m : ℕ) (hm : m < 2 ^ 26) : actMask26 1 false m = rot1 m := by
  apply Nat.eq_of_testBit_eq
  intro d
  by_cases hd : d < 26
  · rw [actMask26_testBit 1 false m d hd]
    unfold rot1
    have h2 : m / 33554432 < 2 := by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    cases d with
    | zero =>
      have hi0 : invActDir 1 false 0 = 25 := by decide
      rw [hi0, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_zero]
      have h25 : (2 ^ 25 : ℕ) = 33554432 := by decide
      rw [h25, show ((m % 33554432) * 2 + m / 33554432) % 2 = (m / 33554432) % 2 by omega]
    | succ d =>
      have hid : invActDir 1 false (d + 1) = d := by
        unfold invActDir; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      rw [hid, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : ((m % 33554432) * 2 + m / 33554432) / 2 ^ (d + 1) = (m % 33554432) / 2 ^ d := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < 2),
          Nat.div_eq_of_lt h2, zero_add]
      rw [hdiv]
      have hd25 : d < 25 := by omega
      have hpow25 : 33554432 = 2 ^ d * 2 ^ (25 - d) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hd25)]; decide
      have hm_eq : m = m % 33554432 + (m / 33554432) * 33554432 := by
        have := (Nat.div_add_mod m 33554432).symm; nlinarith
      have hmd : m / 2 ^ d = (m % 33554432) / 2 ^ d + (m / 33554432) * 2 ^ (25 - d) := by
        conv_lhs => rw [hm_eq]
        rw [show m % 33554432 + (m / 33554432) * 33554432 =
            m % 33554432 + ((m / 33554432) * 2 ^ (25 - d)) * 2 ^ d by
          rw [mul_assoc, mul_comm (2 ^ (25 - d)), ← hpow25]]
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos d)]
      have hev : 2 ∣ 2 ^ (25 - d) := dvd_pow_self 2 (by omega)
      rcases hev with ⟨k, hk⟩
      rw [hmd, hk, show (m % 33554432) / 2 ^ d + (m / 33554432) * (2 * k) =
          (m % 33554432) / 2 ^ d + 2 * ((m / 33554432) * k) by ring, Nat.add_mul_mod_self_left]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (actMask26_lt 1 false m) (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (rot1_lt m hm) (Nat.pow_le_pow_right (by omega) (by omega)))]

private lemma actMask26_zero (m : ℕ) (hm : m < 2 ^ 26) : actMask26 0 false m = m := by
  apply Nat.eq_of_testBit_eq; intro d
  by_cases hd : d < 26
  · rw [actMask26_testBit 0 false m d hd]
    have : invActDir 0 false d = d := by unfold invActDir; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    rw [this]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (actMask26_lt 0 false m) (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))]

private lemma actMask26_succ (s m : ℕ) : actMask26 (s + 1) false m = rot1 (actMask26 s false m) := by
  rw [← actMask26_one _ (actMask26_lt s false m)]
  apply Nat.eq_of_testBit_eq; intro d
  by_cases hd : d < 26
  · rw [actMask26_testBit (s + 1) false m d hd, actMask26_testBit 1 false _ d hd]
    have hi1 : invActDir 1 false d < 26 := by unfold invActDir; dsimp only; exact Nat.mod_lt _ (by omega)
    rw [actMask26_testBit s false m _ hi1]
    have hcomp : invActDir s false (invActDir 1 false d) = invActDir (s + 1) false d := by
      have h : ∀ (s0 d0 : Fin 26), invActDir s0.val false (invActDir 1 false d0.val) = invActDir (s0.val + 1) false d0.val := by decide
      have hs : s % 26 < 26 := Nat.mod_lt s (by omega)
      have h1 : invActDir s false (invActDir 1 false d) = invActDir (s % 26) false (invActDir 1 false d) := by
        unfold invActDir; simp
      have h2 : invActDir (s + 1) false d = invActDir (s % 26 + 1) false d := by
        unfold invActDir; simp [Nat.add_mod]
      rw [h1, h2]; exact h ⟨s % 26, hs⟩ ⟨d, hd⟩
    rw [hcomp]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (actMask26_lt (s + 1) false m) (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (actMask26_lt 1 false _) (Nat.pow_le_pow_right (by omega) (by omega)))]

private def actTBClique {N : ℕ} (s : ℕ) (refl : Bool) (T : TBClique N) : TBClique N where
  mask := fun i => actMask26 s refl (T.mask i)
  dir  := fun i j => ⟨actDir s refl (T.dir i j).val, actDir_lt s refl _⟩
  hlt  := fun i => actMask26_lt s refl (T.mask i)
  hopp := fun i j hij => by
    dsimp only
    rw [T.hopp i j hij, actDir_opp s refl (T.dir i j).val (T.dir i j).isLt]
  hmem := fun i j hij => by
    dsimp only
    rw [pairMask_testBit _ _ (actMask26_lt s refl _) _ (actDir_lt s refl _)]
    rw [actMask26_testBit s refl _ _ (actDir_lt s refl _)]
    rw [actMask26_testBit s refl _ _ (Nat.mod_lt _ (by omega))]
    rw [← actDir_opp s refl (T.dir i j).val (T.dir i j).isLt]
    rw [invActDir_actDir s refl _ (T.dir i j).isLt]
    rw [invActDir_actDir s refl _ (Nat.mod_lt _ (by omega))]
    have hm := T.hmem i j hij
    rw [pairMask_testBit _ _ (T.hlt j) _ (T.dir i j).isLt] at hm
    exact hm
  htri := fun i j k hij hjk hik =>
    actDir_tri s refl _ _ _ (T.dir i j).isLt (T.dir j k).isLt (T.dir k i).isLt (T.htri i j k hij hjk hik)

/-! ### Section 4: Pure-kernel 3-consistency trace verifier for TB cores -/

private def activeBitsAux : ℕ → ℕ → ℕ → List ℕ
  | _, 0, _ => []
  | off, k + 1, m =>
    if m == 0 then []
    else if m % 2 == 1 then off :: activeBitsAux (off + 1) k (m / 2)
    else activeBitsAux (off + 1) k (m / 2)

private def activeBits (m : ℕ) : List ℕ :=
  activeBitsAux 0 26 m

private lemma mem_activeBitsAux (off k m d : ℕ) :
    d ∈ activeBitsAux off k m ↔ off ≤ d ∧ d < off + k ∧ m.testBit (d - off) = true := by
  induction k generalizing off m with
  | zero => simp [activeBitsAux]; omega
  | succ k ih =>
    unfold activeBitsAux
    by_cases hm0 : (m == 0) = true
    · rw [if_pos hm0]
      have hm : m = 0 := beq_iff_eq.mp hm0
      subst hm; simp
    · rw [if_neg hm0]
      by_cases h1 : (m % 2 == 1) = true
      · rw [if_pos h1, List.mem_cons, ih (off + 1) (m / 2)]
        have hmod : m % 2 = 1 := beq_iff_eq.mp h1
        constructor
        · rintro (rfl | ⟨hge, hlt, htb⟩)
          · refine ⟨le_refl _, by omega, ?_⟩
            rw [Nat.sub_self, Nat.testBit_zero]; simp [hmod]
          · refine ⟨by omega, by omega, ?_⟩
            have hsub : d - off = (d - (off + 1)) + 1 := by omega
            rw [hsub]; simpa [Nat.testBit_div_two] using htb
        · rintro ⟨hge, hlt, htb⟩
          by_cases heq : d = off
          · exact Or.inl heq
          · right; refine ⟨by omega, by omega, ?_⟩
            have hsub : d - off = (d - (off + 1)) + 1 := by omega
            rw [hsub] at htb; simpa [Nat.testBit_div_two] using htb
      · rw [if_neg h1, ih (off + 1) (m / 2)]
        have hmod : m % 2 ≠ 1 := fun h => h1 (beq_iff_eq.mpr h)
        constructor
        · rintro ⟨hge, hlt, htb⟩
          refine ⟨by omega, by omega, ?_⟩
          have hsub : d - off = (d - (off + 1)) + 1 := by omega
          rw [hsub]; simpa [Nat.testBit_div_two] using htb
        · rintro ⟨hge, hlt, htb⟩
          have hne : d ≠ off := by
            intro heq; subst heq
            rw [Nat.sub_self, Nat.testBit_zero] at htb
            simp [hmod] at htb
          refine ⟨by omega, by omega, ?_⟩
          have hsub : d - off = (d - (off + 1)) + 1 := by omega
          rw [hsub] at htb; simpa [Nat.testBit_div_two] using htb

private lemma mem_activeBits (m d : ℕ) :
    d ∈ activeBits m ↔ d < 26 ∧ m.testBit d = true := by
  simpa [activeBits] using mem_activeBitsAux 0 26 m d

private def commonBitsAux : ℕ → ℕ → ℕ → ℕ → List ℕ
  | _, 0, _, _ => []
  | off, k + 1, x, y =>
    if x == 0 || y == 0 then []
    else if x % 2 == 1 && y % 2 == 1 then off :: commonBitsAux (off + 1) k (x / 2) (y / 2)
    else commonBitsAux (off + 1) k (x / 2) (y / 2)

private def commonBits (x y : ℕ) : List ℕ :=
  commonBitsAux 0 26 x (opp26 y)

private lemma mem_commonBitsAux (off k x y d : ℕ) :
    d ∈ commonBitsAux off k x y ↔ off ≤ d ∧ d < off + k ∧ (x &&& y).testBit (d - off) = true := by
  induction k generalizing off x y with
  | zero => simp [commonBitsAux]; omega
  | succ k ih =>
    unfold commonBitsAux
    by_cases hxy0 : (x == 0 || y == 0) = true
    · rw [if_pos hxy0]
      simp only [Bool.or_eq_true, beq_iff_eq] at hxy0
      rcases hxy0 with rfl | rfl <;> simp
    · rw [if_neg hxy0]
      by_cases h1 : (x % 2 == 1 && y % 2 == 1) = true
      · rw [if_pos h1, List.mem_cons, ih (off + 1) (x / 2) (y / 2)]
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        constructor
        · rintro (rfl | ⟨hge, hlt, htb⟩)
          · refine ⟨le_refl _, by omega, ?_⟩
            rw [Nat.sub_self, Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero]; simp [h1.1, h1.2]
          · refine ⟨by omega, by omega, ?_⟩
            have hsub : d - off = (d - (off + 1)) + 1 := by omega
            rw [hsub, Nat.testBit_and]; rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two] at htb; exact htb
        · rintro ⟨hge, hlt, htb⟩
          by_cases heq : d = off
          · exact Or.inl heq
          · right; refine ⟨by omega, by omega, ?_⟩
            have hsub : d - off = (d - (off + 1)) + 1 := by omega
            rw [hsub, Nat.testBit_and] at htb; rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two]; exact htb
      · rw [if_neg h1, ih (off + 1) (x / 2) (y / 2)]
        have hnot1 : ¬(x % 2 = 1 ∧ y % 2 = 1) := by
          rintro ⟨hx1, hy1⟩; exact h1 (by simp [hx1, hy1])
        constructor
        · rintro ⟨hge, hlt, htb⟩
          refine ⟨by omega, by omega, ?_⟩
          have hsub : d - off = (d - (off + 1)) + 1 := by omega
          rw [hsub, Nat.testBit_and]; rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two] at htb; exact htb
        · rintro ⟨hge, hlt, htb⟩
          have hne : d ≠ off := by
            intro heq; subst heq
            rw [Nat.sub_self, Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at htb
            simp only [Bool.and_eq_true, decide_eq_true_eq] at htb
            exact hnot1 htb
          refine ⟨by omega, by omega, ?_⟩
          have hsub : d - off = (d - (off + 1)) + 1 := by omega
          rw [hsub, Nat.testBit_and] at htb; rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two]; exact htb

private lemma mem_commonBits (x y d : ℕ) :
    d ∈ commonBits x y ↔ d < 26 ∧ (pairMask x y).testBit d = true := by
  simpa [commonBits, pairMask] using mem_commonBitsAux 0 26 x (opp26 y) d

private def isBad3 (m1 m2 m3 : ℕ) : Bool :=
  let d12 := commonBits m1 m2
  let d23 := commonBits m2 m3
  let d31 := commonBits m3 m1
  !(d12.any fun a => d23.any fun b => d31.any fun c => checkTri26 a b c)

private lemma isBad3_unsat {N : ℕ} (T : TBClique N) (u v w : Fin N)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hbad : isBad3 (T.mask u) (T.mask v) (T.mask w) = true) : False := by
  unfold isBad3 at hbad
  simp only [Bool.not_eq_true', List.any_eq_false, mem_commonBits, Bool.not_eq_true] at hbad
  have h1 := T.hmem u v huv
  have h2 := T.hmem v w hvw
  have h3 := T.hmem w u huw.symm
  have ht := T.htri u v w huv hvw huw
  have hfalse := hbad (T.dir u v).val ⟨(T.dir u v).isLt, h1⟩
    (T.dir v w).val ⟨(T.dir v w).isLt, h2⟩
    (T.dir w u).val ⟨(T.dir w u).isLt, h3⟩
  rw [ht] at hfalse
  simp at hfalse

private def triFilter (m_ij m_jk m_ki : ℕ) : ℕ :=
  let b2 := activeBits m_jk
  let b3 := activeBits m_ki
  encodeBits 26 (fun d1 =>
    ((m_ij / 2 ^ d1) % 2 == 1) &&
      b2.any fun d2 => b3.any fun d3 => checkTri26 d1 d2 d3)

private lemma triFilter_mem (m_ij m_jk m_ki d1 d2 d3 : ℕ)
    (hd1 : d1 < 26) (hd2 : d2 < 26) (hd3 : d3 < 26)
    (h1 : m_ij.testBit d1 = true) (h2 : m_jk.testBit d2 = true) (h3 : m_ki.testBit d3 = true)
    (ht : checkTri26 d1 d2 d3 = true) :
    (triFilter m_ij m_jk m_ki).testBit d1 = true := by
  unfold triFilter
  rw [testBit_encodeBits 26 _ d1 hd1]
  have h1' : (m_ij / 2 ^ d1) % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h1; exact h1
  simp only [h1', beq_self_eq_true, Bool.true_and, List.any_eq_true, mem_activeBits]
  exact ⟨d2, ⟨hd2, h2⟩, d3, ⟨hd3, h3⟩, ht⟩

private lemma triFilter_lt (m_ij m_jk m_ki : ℕ) : triFilter m_ij m_jk m_ki < 2 ^ 26 :=
  encodeBits_lt 26 _

private def bitAndAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, x, y =>
    if x == 0 || y == 0 then 0
    else (if x % 2 == 1 && y % 2 == 1 then 1 else 0) + 2 * bitAndAux k (x / 2) (y / 2)

private lemma bitAndAux_testBit (k x y d : ℕ) (hd : d < k) :
    (bitAndAux k x y).testBit d = (x.testBit d && y.testBit d) := by
  induction k generalizing x y d with
  | zero => omega
  | succ k ih =>
    unfold bitAndAux
    by_cases hxy0 : (x == 0 || y == 0) = true
    · rw [if_pos hxy0]
      simp only [Bool.or_eq_true, beq_iff_eq] at hxy0
      rcases hxy0 with rfl | rfl <;> simp
    · rw [if_neg hxy0]
      cases d with
      | zero =>
        rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
        by_cases h1 : (x % 2 == 1 && y % 2 == 1) = true
        · rw [if_pos h1]
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          simp [h1.1, h1.2]
        · rw [if_neg h1]
          have hnot1 : ¬(x % 2 = 1 ∧ y % 2 = 1) := by rintro ⟨hx1, hy1⟩; exact h1 (by simp [hx1, hy1])
          by_cases hx1 : x % 2 = 1 <;> by_cases hy1 : y % 2 = 1 <;> simp_all
      | succ d =>
        have hlt : (if x % 2 == 1 && y % 2 == 1 then 1 else 0) < 2 := by split_ifs <;> omega
        rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
          Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.div_eq_of_lt hlt, zero_add]
        exact ih (x / 2) (y / 2) d (by omega)

private def pairMaskFast (x y : ℕ) : ℕ :=
  bitAndAux 26 x (opp26 y)

private lemma pairMaskFast_testBit (x y d : ℕ) (hd : d < 26) :
    (pairMaskFast x y).testBit d = (pairMask x y).testBit d := by
  unfold pairMaskFast pairMask
  rw [bitAndAux_testBit 26 x (opp26 y) d hd, Nat.testBit_and]

private def initDM (ms : List ℕ) : List (List ℕ) :=
  ms.map fun m1 => ms.map fun m2 => pairMaskFast m1 m2

private def getDM (dm : List (List ℕ)) (i j : ℕ) : ℕ :=
  (dm.getD i []).getD j 0

private def setDM1 (dm : List (List ℕ)) (i j v : ℕ) : List (List ℕ) :=
  dm.set i ((dm.getD i []).set j v)

private def stepDM (dm : List (List ℕ)) (st : ℕ × ℕ × ℕ) : List (List ℕ) :=
  let (i, j, k) := st
  let nval := triFilter (getDM dm i j) (getDM dm j k) (getDM dm k i)
  setDM1 (setDM1 dm i j nval) j i (opp26 nval)

private def runTrace (ms : List ℕ) (steps : List (ℕ × ℕ × ℕ)) : List (List ℕ) :=
  steps.foldl stepDM (initDM ms)

private def verifyTBTrace (ms : List ℕ) (steps : List (ℕ × ℕ × ℕ)) (z0 z1 : ℕ) : Bool :=
  let n := ms.length
  decide (z0 < n ∧ z1 < n ∧ z0 ≠ z1) &&
  steps.all (fun (i, j, k) => decide (i < n ∧ j < n ∧ k < n ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k)) &&
  (getDM (runTrace ms steps) z0 z1 == 0)

private lemma length_setDM1 (dm : List (List ℕ)) (i j v : ℕ) :
    (setDM1 dm i j v).length = dm.length := by
  simp [setDM1]

private lemma length_row_setDM1 (dm : List (List ℕ)) (i j v r : ℕ)
    (hr : ∀ x < dm.length, (dm.getD x []).length = dm.length) (hrlt : r < dm.length) :
    ((setDM1 dm i j v).getD r []).length = dm.length := by
  unfold setDM1
  by_cases hri : r = i
  · subst hri
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hrlt]
    simp only [Option.getD_some, List.length_set]
    exact hr r hrlt
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hri), ← List.getD_eq_getElem?_getD]
    exact hr r hrlt

private lemma getDM_setDM1 (dm : List (List ℕ)) (i j v p q : ℕ)
    (hi : i < dm.length) (hj : j < (dm.getD i []).length) :
    getDM (setDM1 dm i j v) p q = if p = i ∧ q = j then v else getDM dm p q := by
  unfold getDM setDM1
  by_cases hpi : p = i
  · subst hpi
    have hrow : ((dm.set p ((dm.getD p []).set j v)).getD p []) = (dm.getD p []).set j v := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]; rfl
    rw [hrow]
    simp only [true_and]
    by_cases hqj : q = j
    · subst hqj
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hj]; simp
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hqj), ← List.getD_eq_getElem?_getD]
      simp [hqj]
  · have hrow : ((dm.set i ((dm.getD i []).set j v)).getD p []) = dm.getD p [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hpi), ← List.getD_eq_getElem?_getD]
    rw [hrow]
    simp [hpi]

private lemma verifyTBTrace_unsat {N : ℕ} (T : TBClique N) (ms : List ℕ)
    (steps : List (ℕ × ℕ × ℕ)) (z0 z1 : ℕ)
    (hnodup : ms.Nodup)
    (hver : verifyTBTrace ms steps z0 z1 = true)
    (hreal : ∀ r : Fin ms.length, ∃ u : Fin N, T.mask u = ms[r]) : False := by
  unfold verifyTBTrace at hver
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hver
  rcases hver with ⟨⟨⟨hz0, hz1, hz01⟩, hsteps⟩, hzero⟩
  classical
  let idx : Fin ms.length → Fin N := fun r => (hreal r).choose
  have hmask : ∀ r : Fin ms.length, T.mask (idx r) = ms[r] := fun r => (hreal r).choose_spec
  have hinj : ∀ r1 r2 : Fin ms.length, r1 ≠ r2 → idx r1 ≠ idx r2 := by
    intro r1 r2 hne heq
    have hm : ms[r1] = ms[r2] := by rw [← hmask r1, ← hmask r2, heq]
    exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hm))
  have hinv_init : (initDM ms).length = ms.length ∧
      (∀ r < ms.length, ((initDM ms).getD r []).length = ms.length) ∧
      (∀ (i j : Fin ms.length), i ≠ j →
        (getDM (initDM ms) i.val j.val).testBit (T.dir (idx i) (idx j)).val = true) := by
    refine ⟨by simp [initDM], ?_, ?_⟩
    · intro r hr
      unfold initDM
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hr]
      simp
    · intro i j hij
      unfold getDM initDM
      have h1 : ((ms.map fun m1 => ms.map fun m2 => pairMaskFast m1 m2).getD i.val []) =
          ms.map (fun m2 => pairMaskFast ms[i.val] m2) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem i.isLt]; rfl
      rw [h1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem j.isLt]
      simp only [Option.map_some, Option.getD_some]
      rw [pairMaskFast_testBit _ _ _ (T.dir _ _).isLt]
      have hmi : ms[i.val] = T.mask (idx i) := (hmask i).symm
      have hmj : ms[j.val] = T.mask (idx j) := (hmask j).symm
      rw [hmi, hmj]
      exact T.hmem (idx i) (idx j) (hinj i j hij)
  have hinv_fold : ∀ (ss : List (ℕ × ℕ × ℕ)) (dm : List (List ℕ)),
      (∀ st ∈ ss, st.1 < ms.length ∧ st.2.1 < ms.length ∧ st.2.2 < ms.length ∧
        st.1 ≠ st.2.1 ∧ st.2.1 ≠ st.2.2 ∧ st.1 ≠ st.2.2) →
      dm.length = ms.length →
      (∀ r < ms.length, (dm.getD r []).length = ms.length) →
      (∀ (i j : Fin ms.length), i ≠ j →
        (getDM dm i.val j.val).testBit (T.dir (idx i) (idx j)).val = true) →
      ∀ (i j : Fin ms.length), i ≠ j →
        (getDM (ss.foldl stepDM dm) i.val j.val).testBit (T.dir (idx i) (idx j)).val = true := by
    intro ss
    induction ss with
    | nil => intro dm _ _ _ hmem; exact hmem
    | cons st tl ih =>
      intro dm hss hlen hrow hmem
      rcases st with ⟨a, b, c⟩
      have hst := hss (a, b, c) (by simp)
      dsimp only at hst
      rcases hst with ⟨ha, hb, hc, hab, hbc, hac⟩
      have hstep_len : (stepDM dm (a, b, c)).length = ms.length := by
        simp [stepDM, length_setDM1, hlen]
      have hstep_row : ∀ r < ms.length, ((stepDM dm (a, b, c)).getD r []).length = ms.length := by
        intro r hr
        dsimp only [stepDM]
        set nv := triFilter (getDM dm a b) (getDM dm b c) (getDM dm c a)
        have hlen1 : (setDM1 dm a b nv).length = dm.length := length_setDM1 dm a b nv
        rw [← hlen, ← hlen1]
        exact length_row_setDM1 (setDM1 dm a b nv) b a (opp26 nv) r
          (fun x hx => by
            rw [hlen1] at hx ⊢
            exact length_row_setDM1 dm a b nv x (fun y hy => by rw [hlen]; exact hrow y (by omega)) hx)
          (by rw [hlen1, hlen]; exact hr)
      have hstep_mem : ∀ (i j : Fin ms.length), i ≠ j →
          (getDM (stepDM dm (a, b, c)) i.val j.val).testBit (T.dir (idx i) (idx j)).val = true := by
        intro i j hij
        dsimp only [stepDM]
        set nv := triFilter (getDM dm a b) (getDM dm b c) (getDM dm c a)
        have hdm1_len : (setDM1 dm a b nv).length = ms.length := by rw [length_setDM1, hlen]
        have hdm1_row : ((setDM1 dm a b nv).getD b []).length = ms.length := by
          rw [← hlen]
          exact length_row_setDM1 dm a b nv b (fun y hy => by rw [hlen]; exact hrow y (by omega)) (by omega)
        rw [getDM_setDM1 _ b a (opp26 nv) i.val j.val (by rw [hdm1_len]; exact hb) (by rw [hdm1_row]; exact ha)]
        by_cases hji : i.val = b ∧ j.val = a
        · rw [if_pos hji]
          have hi_eq : i = ⟨b, hb⟩ := Fin.ext hji.1
          have hj_eq : j = ⟨a, ha⟩ := Fin.ext hji.2
          rw [hi_eq, hj_eq, opp26_testBit nv (triFilter_lt _ _ _) _ (T.dir _ _).isLt]
          have hopp1 : ((T.dir (idx ⟨b, hb⟩) (idx ⟨a, ha⟩)).val + 13) % 26 =
              (T.dir (idx ⟨a, ha⟩) (idx ⟨b, hb⟩)).val := by
            have := T.hopp (idx ⟨b, hb⟩) (idx ⟨a, ha⟩) (hinj ⟨b, hb⟩ ⟨a, ha⟩ (by intro h; exact hab (Fin.mk.inj h).symm))
            exact this.symm
          rw [hopp1]
          exact triFilter_mem _ _ _ _ _ _ (T.dir _ _).isLt (T.dir _ _).isLt (T.dir _ _).isLt
            (hmem ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (Fin.mk.inj h)))
            (hmem ⟨b, hb⟩ ⟨c, hc⟩ (fun h => hbc (Fin.mk.inj h)))
            (hmem ⟨c, hc⟩ ⟨a, ha⟩ (fun h => hac (Fin.mk.inj h).symm))
            (T.htri _ _ _
              (hinj ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (Fin.mk.inj h)))
              (hinj ⟨b, hb⟩ ⟨c, hc⟩ (fun h => hbc (Fin.mk.inj h)))
              (hinj ⟨a, ha⟩ ⟨c, hc⟩ (fun h => hac (Fin.mk.inj h))))
        · rw [if_neg hji]
          rw [getDM_setDM1 dm a b nv i.val j.val (by omega) (by rw [hrow a ha]; exact hb)]
          by_cases hij2 : i.val = a ∧ j.val = b
          · rw [if_pos hij2]
            have hi_eq : i = ⟨a, ha⟩ := Fin.ext hij2.1
            have hj_eq : j = ⟨b, hb⟩ := Fin.ext hij2.2
            rw [hi_eq, hj_eq]
            exact triFilter_mem _ _ _ _ _ _ (T.dir _ _).isLt (T.dir _ _).isLt (T.dir _ _).isLt
              (hmem ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (Fin.mk.inj h)))
              (hmem ⟨b, hb⟩ ⟨c, hc⟩ (fun h => hbc (Fin.mk.inj h)))
              (hmem ⟨c, hc⟩ ⟨a, ha⟩ (fun h => hac (Fin.mk.inj h).symm))
              (T.htri _ _ _
                (hinj ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (Fin.mk.inj h)))
                (hinj ⟨b, hb⟩ ⟨c, hc⟩ (fun h => hbc (Fin.mk.inj h)))
                (hinj ⟨a, ha⟩ ⟨c, hc⟩ (fun h => hac (Fin.mk.inj h))))
          · rw [if_neg hij2]
            exact hmem i j hij
      exact ih (stepDM dm (a, b, c)) (fun s hs => hss s (List.mem_cons_of_mem _ hs)) hstep_len hstep_row hstep_mem
  have hfin := hinv_fold steps (initDM ms) (fun s hs => hsteps s hs) hinv_init.1 hinv_init.2.1 hinv_init.2.2
    ⟨z0, hz0⟩ ⟨z1, hz1⟩ (fun h => hz01 (Fin.mk.inj h))
  unfold runTrace at hzero
  rw [hzero, Nat.zero_testBit] at hfin
  exact Bool.false_ne_true hfin

/-! ### Section 5: Generic Exact-Integer LP Dual & GMP Packed-Lane SIMD Verifier -/

private lemma lt_of_blt {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h
private lemma blt_of_lt {a b : ℕ} (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

private lemma finset_mul_sum {α : Type*} (s : Finset α) (f : α → ℕ) (a : ℕ) :
    a * ∑ x ∈ s, f x = ∑ x ∈ s, a * f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, mul_add, ih]

private lemma finset_sum_mul {α : Type*} (s : Finset α) (f : α → ℕ) (a : ℕ) :
    (∑ x ∈ s, f x) * a = ∑ x ∈ s, f x * a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_mul, ih]

private lemma finset_sum_ite_eq {α : Type*} [DecidableEq α] (s : Finset α) (a : α) (f : α → ℕ) :
    ∑ x ∈ s, (if x = a then f x else 0) = if a ∈ s then f a else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, ih]
    by_cases hxa : x = a
    · subst hxa; simp [hx]
    · have hax : a ≠ x := Ne.symm hxa
      simp [hxa, hax]

/-- A node in the integer-dual LP branch-and-bound certificate tree. -/
private inductive ProofTree
  | coreKill (cid : ℕ)
  | triv
  | lpLeaf (D : ℕ) (dual : List ℕ)
  | branch (v : ℕ) (tin tout : ProofTree)

/-- Generic depth-`d` binary lookup tree (`BMap`) for O(log n) kernel table reads. -/
private inductive BMap (α : Type)
  | leaf (v : α)
  | node (l r : BMap α)

private def BMap.mkConst {α : Type} (v : α) : ℕ → BMap α
  | 0 => .leaf v
  | d + 1 => let t := BMap.mkConst v d; .node t t

private def BMap.set {α : Type} : ℕ → BMap α → ℕ → α → BMap α
  | 0, .leaf _, _, v => .leaf v
  | d + 1, .node l r, i, v =>
    if i % 2 == 0 then .node (BMap.set d l (i / 2) v) r
    else .node l (BMap.set d r (i / 2) v)
  | _, t, _, _ => t

private def BMap.get {α : Type} (defv : α) : ℕ → BMap α → ℕ → α
  | 0, .leaf v, _ => v
  | d + 1, .node l r, i =>
    if i % 2 == 0 then BMap.get defv d l (i / 2) else BMap.get defv d r (i / 2)
  | _, _, _ => defv

private def BMap.WF {α : Type} : ℕ → BMap α → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => BMap.WF d l ∧ BMap.WF d r
  | _, _ => False

private def BMap.ofList {α : Type} (d : ℕ) (defv : α) (L : List α) : BMap α :=
  (L.foldl (fun (acc : ℕ × BMap α) x => (acc.1 + 1, BMap.set d acc.2 acc.1 x)) (0, BMap.mkConst defv d)).2

private lemma BMap.wf_mkConst {α : Type} (v : α) (d : ℕ) : BMap.WF d (BMap.mkConst v d) := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

private lemma BMap.get_mkConst {α : Type} (defv v : α) (d u : ℕ) :
    BMap.get defv d (BMap.mkConst v d) u = v := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih => simp only [BMap.mkConst, BMap.get]; split_ifs <;> exact ih _

private lemma BMap.wf_set {α : Type} (d : ℕ) (t : BMap α) (x : ℕ) (v : α) (ht : BMap.WF d t) :
    BMap.WF d (BMap.set d t x v) := by
  induction d generalizing t x with
  | zero =>
    cases t with
    | leaf _ => trivial
    | node _ _ => exact False.elim ht
  | succ d ih =>
    cases t with
    | leaf _ => exact False.elim ht
    | node l r =>
      simp only [BMap.set]; split_ifs
      · exact ⟨ih l _ ht.1, ht.2⟩
      · exact ⟨ht.1, ih r _ ht.2⟩

private lemma BMap.get_set {α : Type} (defv : α) (d : ℕ) (t : BMap α) (x : ℕ) (v : α) (u : ℕ)
    (ht : BMap.WF d t) (hx : x < 2 ^ d) (hu : u < 2 ^ d) :
    BMap.get defv d (BMap.set d t x v) u = if x = u then v else BMap.get defv d t u := by
  induction d generalizing t x u with
  | zero =>
    cases t with
    | leaf _ =>
      have hxu : x = u := by simp at hx hu; omega
      simp [BMap.set, BMap.get, hxu]
    | node _ _ => exact False.elim ht
  | succ d ih =>
    cases t with
    | leaf _ => exact False.elim ht
    | node l r =>
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
      have hx2 : x / 2 < 2 ^ d := by omega
      have hu2 : u / 2 < 2 ^ d := by omega
      simp only [BMap.set]
      by_cases hxb : (x % 2 == 0) = true <;> by_cases hub : (u % 2 == 0) = true
      · rw [if_pos hxb]; simp only [BMap.get, if_pos hub]
        rw [ih l (x / 2) (u / 2) ht.1 hx2 hu2]
        have hiff : (x / 2 = u / 2) ↔ (x = u) := by simp only [beq_iff_eq] at hxb hub; omega
        simp [hiff]
      · rw [if_pos hxb]; simp only [BMap.get, if_neg hub]
        have hne : x ≠ u := by simp only [beq_iff_eq] at hxb hub; omega
        simp [hne]
      · rw [if_neg hxb]; simp only [BMap.get, if_pos hub]
        have hne : x ≠ u := by simp only [beq_iff_eq] at hxb hub; omega
        simp [hne]
      · rw [if_neg hxb]; simp only [BMap.get, if_neg hub]
        rw [ih r (x / 2) (u / 2) ht.2 hx2 hu2]
        have hiff : (x / 2 = u / 2) ↔ (x = u) := by simp only [beq_iff_eq] at hxb hub; omega
        simp [hiff]

private lemma BMap.get_ofList_aux {α : Type} (d : ℕ) (defv : α) (L : List α) (idx : ℕ) (bm : BMap α)
    (hwf : BMap.WF d bm) (hlen : idx + L.length ≤ 2 ^ d) (u : ℕ) (hu : u < 2 ^ d) :
    BMap.get defv d (L.foldl (fun (acc : ℕ × BMap α) x => (acc.1 + 1, BMap.set d acc.2 acc.1 x)) (idx, bm)).2 u =
    if idx ≤ u ∧ u < idx + L.length then L.getD (u - idx) defv else BMap.get defv d bm u := by
  induction L generalizing idx bm with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldl_cons, List.length_cons] at hlen ⊢
    rw [ih (idx + 1) (BMap.set d bm idx x) (BMap.wf_set d bm idx x hwf) (by omega)]
    by_cases h1 : idx + 1 ≤ u ∧ u < idx + 1 + tl.length
    · rw [if_pos h1, if_pos (by omega)]
      have hsub : u - idx = (u - (idx + 1)) + 1 := by omega
      rw [hsub]; rfl
    · rw [if_neg h1, BMap.get_set defv d bm idx x u hwf (by omega) hu]
      by_cases hiu : idx = u
      · subst hiu; rw [if_pos rfl, if_pos (by omega), Nat.sub_self]; rfl
      · rw [if_neg hiu, if_neg (by omega)]

private lemma BMap.get_ofList {α : Type} (d : ℕ) (defv : α) (L : List α)
    (hlen : L.length ≤ 2 ^ d) (u : ℕ) (hu : u < 2 ^ d) :
    BMap.get defv d (BMap.ofList d defv L) u = L.getD u defv := by
  unfold BMap.ofList
  rw [BMap.get_ofList_aux d defv L 0 (BMap.mkConst defv d) (BMap.wf_mkConst defv d) (by omega) u hu]
  by_cases hlt : u < L.length
  · rw [if_pos ⟨Nat.zero_le u, by omega⟩, Nat.sub_zero]
  · rw [if_neg (by omega), BMap.get_mkConst, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega), Option.getD_none]

/-- Binary search tree on `ℕ` for O(n log n) `nodupFast` and O(log n) `cover13` membership. -/
private inductive NatBST
  | empty
  | node (v : ℕ) (l r : NatBST)

private def NatBST.contains : NatBST → ℕ → Bool
  | .empty, _ => false
  | .node v l r, x =>
    if x == v then true
    else if Nat.blt x v then NatBST.contains l x
    else NatBST.contains r x

private def NatBST.insert : NatBST → ℕ → NatBST
  | .empty, x => .node x .empty .empty
  | .node v l r, x =>
    if x == v then .node v l r
    else if Nat.blt x v then .node v (NatBST.insert l x) r
    else .node v l (NatBST.insert r x)

private def NatBST.ofList (L : List ℕ) : NatBST :=
  L.foldl NatBST.insert .empty

private def NatBST.insertUnique : NatBST → ℕ → Option NatBST
  | .empty, x => some (.node x .empty .empty)
  | .node v l r, x =>
    if x == v then none
    else if Nat.blt x v then
      match NatBST.insertUnique l x with
      | none => none
      | some l' => some (.node v l' r)
    else
      match NatBST.insertUnique r x with
      | none => none
      | some r' => some (.node v l r')

private def nodupFast (L : List ℕ) : Bool :=
  (L.foldl (fun acc x =>
    match acc with
    | none => none
    | some t => NatBST.insertUnique t x) (some .empty)).isSome

private def NatBST.Mem (x : ℕ) : NatBST → Prop
  | .empty => False
  | .node v l r => x = v ∨ NatBST.Mem x l ∨ NatBST.Mem x r

private def NatBST.WF : NatBST → Prop
  | .empty => True
  | .node v l r => (∀ y, l.Mem y → y < v) ∧ (∀ y, r.Mem y → v < y) ∧ l.WF ∧ r.WF

private lemma NatBST.mem_of_contains (t : NatBST) (x : ℕ) (h : t.contains x = true) : t.Mem x := by
  induction t with
  | empty => simp [NatBST.contains] at h
  | node v l r ihl ihr =>
    unfold NatBST.contains at h
    by_cases heq : (x == v) = true
    · exact Or.inl (beq_iff_eq.mp heq)
    · rw [if_neg heq] at h
      by_cases hlt : Nat.blt x v = true
      · rw [if_pos hlt] at h; exact Or.inr (Or.inl (ihl h))
      · rw [if_neg hlt] at h; exact Or.inr (Or.inr (ihr h))

private lemma NatBST.mem_insert (t : NatBST) (a x : ℕ) : (t.insert a).Mem x ↔ x = a ∨ t.Mem x := by
  induction t with
  | empty => simp [NatBST.insert, NatBST.Mem]
  | node v l r ihl ihr =>
    unfold NatBST.insert
    by_cases heq : (a == v) = true
    · rw [if_pos heq]
      have hav : a = v := beq_iff_eq.mp heq
      subst hav; simp only [NatBST.Mem]; tauto
    · rw [if_neg heq]
      by_cases hlt : Nat.blt a v = true
      · rw [if_pos hlt]; simp only [NatBST.Mem, ihl]; tauto
      · rw [if_neg hlt]; simp only [NatBST.Mem, ihr]; tauto

private lemma NatBST.mem_ofList_aux (L : List ℕ) (t : NatBST) (x : ℕ) :
    (L.foldl NatBST.insert t).Mem x → x ∈ L ∨ t.Mem x := by
  induction L generalizing t with
  | nil => intro h; exact Or.inr h
  | cons a tl ih =>
    intro h
    simp only [List.foldl_cons] at h
    rcases ih (t.insert a) h with htl | hins
    · exact Or.inl (List.mem_cons_of_mem a htl)
    · rcases (NatBST.mem_insert t a x).mp hins with rfl | ht
      · exact Or.inl (by simp)
      · exact Or.inr ht

private lemma NatBST.contains_ofList_mem (L : List ℕ) (x : ℕ) (h : (NatBST.ofList L).contains x = true) : x ∈ L := by
  rcases NatBST.mem_ofList_aux L .empty x (NatBST.mem_of_contains _ x h) with hm | hf
  · exact hm
  · exact False.elim hf

private lemma NatBST.insertUnique_spec (t : NatBST) (x : ℕ) (t' : NatBST)
    (hwf : t.WF) (h : t.insertUnique x = some t') :
    t'.WF ∧ ¬t.Mem x ∧ ∀ y, t'.Mem y ↔ y = x ∨ t.Mem y := by
  induction t generalizing t' with
  | empty =>
    simp only [NatBST.insertUnique, Option.some.injEq] at h
    subst h
    exact ⟨⟨fun _ hy => False.elim hy, fun _ hy => False.elim hy, trivial, trivial⟩,
      fun hm => hm, fun y => by simp [NatBST.Mem]⟩
  | node v l r ihl ihr =>
    unfold NatBST.insertUnique at h
    rcases hwf with ⟨hlv, hrv, hwfL, hwfR⟩
    by_cases heq : (x == v) = true
    · rw [if_pos heq] at h; simp at h
    · rw [if_neg heq] at h
      have hxv : x ≠ v := fun h1 => heq (beq_iff_eq.mpr h1)
      by_cases hlt : Nat.blt x v = true
      · rw [if_pos hlt] at h
        have hxlv : x < v := lt_of_blt hlt
        cases hl' : l.insertUnique x with
        | none => rw [hl'] at h; simp at h
        | some l' =>
          rw [hl'] at h; simp only [Option.some.injEq] at h; subst h
          rcases ihl l' hwfL hl' with ⟨hwfL', hnl, hmemL'⟩
          refine ⟨⟨?_, hrv, hwfL', hwfR⟩, ?_, ?_⟩
          · intro y hy
            rcases (hmemL' y).mp hy with rfl | hyl
            · exact hxlv
            · exact hlv y hyl
          · intro hm
            rcases hm with rfl | hml | hmr
            · exact hxv rfl
            · exact hnl hml
            · exact absurd (hrv x hmr) (by omega)
          · intro y; simp only [NatBST.Mem, hmemL']; tauto
      · rw [if_neg hlt] at h
        have hvx : v < x := by
          have : ¬(x < v) := fun h1 => hlt (blt_of_lt h1)
          omega
        cases hr' : r.insertUnique x with
        | none => rw [hr'] at h; simp at h
        | some r' =>
          rw [hr'] at h; simp only [Option.some.injEq] at h; subst h
          rcases ihr r' hwfR hr' with ⟨hwfR', hnr, hmemR'⟩
          refine ⟨⟨hlv, ?_, hwfL, hwfR'⟩, ?_, ?_⟩
          · intro y hy
            rcases (hmemR' y).mp hy with rfl | hyr
            · exact hvx
            · exact hrv y hyr
          · intro hm
            rcases hm with rfl | hml | hmr
            · exact hxv rfl
            · exact absurd (hlv x hml) (by omega)
            · exact hnr hmr
          · intro y; simp only [NatBST.Mem, hmemR']; tauto

private lemma nodup_of_nodupFast (L : List ℕ) (h : nodupFast L = true) : L.Nodup := by
  have haux : ∀ (M : List ℕ) (t : NatBST), t.WF →
      (M.foldl (fun acc x => match acc with | none => none | some s => NatBST.insertUnique s x) (some t)).isSome = true →
      M.Nodup ∧ ∀ y ∈ M, ¬t.Mem y := by
    intro M
    induction M with
    | nil => intro t _ _; exact ⟨List.nodup_nil, fun _ hy => by simp at hy⟩
    | cons x tl ih =>
      intro t hwf hsome
      simp only [List.foldl_cons] at hsome
      cases hiu : t.insertUnique x with
      | none =>
        rw [hiu] at hsome
        have hnone : ∀ (K : List ℕ),
            (K.foldl (fun acc y => match acc with | none => none | some s => NatBST.insertUnique s y) none) = none := by
          intro K; induction K with
          | nil => rfl
          | cons _ kt ik => simp only [List.foldl_cons]; exact ik
        rw [hnone] at hsome; simp at hsome
      | some t' =>
        rw [hiu] at hsome
        rcases NatBST.insertUnique_spec t x t' hwf hiu with ⟨hwf', hnx, hmem'⟩
        rcases ih t' hwf' hsome with ⟨hnd_tl, hnot_tl⟩
        refine ⟨List.nodup_cons.mpr ⟨fun hxtl => hnot_tl x hxtl ((hmem' x).mpr (Or.inl rfl)), hnd_tl⟩, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hytl
        · exact hnx
        · intro hyt; exact hnot_tl y hytl ((hmem' y).mpr (Or.inr hyt))
  exact (haux L .empty trivial h).1

/-- Packed-lane radix `B20 = 2^20 = 1048576` for GMP SIMD LP-dual coverage verification. -/
private def B20 : ℕ := 1048576

private def pB0 : ℕ := B20
private def pB1 : ℕ := pB0 * pB0
private def pB2 : ℕ := pB1 * pB1
private def pB3 : ℕ := pB2 * pB2
private def pB4 : ℕ := pB3 * pB3
private def pB5 : ℕ := pB4 * pB4
private def pB6 : ℕ := pB5 * pB5
private def pB7 : ℕ := pB6 * pB6
private def pB8 : ℕ := pB7 * pB7

private def pow2BLookup : ℕ → ℕ
  | 0 => pB0 | 1 => pB1 | 2 => pB2 | 3 => pB3
  | 4 => pB4 | 5 => pB5 | 6 => pB6 | 7 => pB7
  | _ => pB8

private lemma pB0_eq : pB0 = B20 ^ (2 ^ 0) := by simp [pB0]
private lemma pB1_eq : pB1 = B20 ^ (2 ^ 1) := by rw [pB1, pB0_eq, ← pow_add]; rfl
private lemma pB2_eq : pB2 = B20 ^ (2 ^ 2) := by rw [pB2, pB1_eq, ← pow_add]; rfl
private lemma pB3_eq : pB3 = B20 ^ (2 ^ 3) := by rw [pB3, pB2_eq, ← pow_add]; rfl
private lemma pB4_eq : pB4 = B20 ^ (2 ^ 4) := by rw [pB4, pB3_eq, ← pow_add]; rfl
private lemma pB5_eq : pB5 = B20 ^ (2 ^ 5) := by rw [pB5, pB4_eq, ← pow_add]; rfl
private lemma pB6_eq : pB6 = B20 ^ (2 ^ 6) := by rw [pB6, pB5_eq, ← pow_add]; rfl
private lemma pB7_eq : pB7 = B20 ^ (2 ^ 7) := by rw [pB7, pB6_eq, ← pow_add]; rfl
private lemma pB8_eq : pB8 = B20 ^ (2 ^ 8) := by rw [pB8, pB7_eq, ← pow_add]; rfl

private lemma pow2BLookup_eq (d : ℕ) (hd : d ≤ 8) : pow2BLookup d = B20 ^ (2 ^ d) := by
  match d, hd with
  | 0, _ => exact pB0_eq
  | 1, _ => exact pB1_eq
  | 2, _ => exact pB2_eq
  | 3, _ => exact pB3_eq
  | 4, _ => exact pB4_eq
  | 5, _ => exact pB5_eq
  | 6, _ => exact pB6_eq
  | 7, _ => exact pB7_eq
  | 8, _ => exact pB8_eq
  | d + 9, h => omega

private def powB : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | f + 1, k =>
    let h := powB f (k / 2)
    let sq := h * h
    if k % 2 == 0 then sq else sq * B20

private lemma powB_eq (f k : ℕ) (hk : k < 2 ^ f) : powB f k = B20 ^ k := by
  induction f generalizing k with
  | zero =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; rfl
  | succ f ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [powB]
      have hk2 : (k' + 1) / 2 < 2 ^ f := by rw [pow_succ'] at hk; omega
      have hih := ih ((k' + 1) / 2) hk2
      rw [hih, ← pow_add]
      by_cases hev : ((k' + 1) % 2 == 0) = true
      · rw [if_pos hev]
        have hm : (k' + 1) % 2 = 0 := beq_iff_eq.mp hev
        congr 1; omega
      · rw [if_neg hev, ← pow_succ]
        have hm : (k' + 1) % 2 = 1 := by
          have : (k' + 1) % 2 ≠ 0 := fun h => hev (beq_iff_eq.mpr h)
          omega
        congr 1; omega

private def packSet (vs : List ℕ) : ℕ :=
  vs.foldl (fun acc v => acc + powB 9 v) 0

private lemma packSet_eq_sum (vs : List ℕ) (hnd : vs.Nodup) (hlt : ∀ u ∈ vs, u < 512) :
    packSet vs = ∑ u ∈ Finset.range 512, (if u ∈ vs then 1 else 0) * B20 ^ u := by
  have hfold : ∀ (L : List ℕ) (init : ℕ), L.foldl (fun acc v => acc + powB 9 v) init = init + (L.map (powB 9)).sum := by
    intro L; induction L with
    | nil => intro _; simp
    | cons x tl ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  unfold packSet
  rw [hfold vs 0, zero_add]
  induction vs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.nodup_cons] at hnd
    have hx512 : x < 512 := hlt x (by simp)
    have htl512 : ∀ u ∈ tl, u < 512 := fun u hu => hlt u (List.mem_cons_of_mem x hu)
    simp only [List.map_cons, List.sum_cons, ih hnd.2 htl512]
    rw [powB_eq 9 x (by simpa using hx512)]
    have hsplit : ∀ u ∈ Finset.range 512,
        (if u ∈ x :: tl then 1 else 0) * B20 ^ u =
        (if u = x then B20 ^ u else 0) + (if u ∈ tl then 1 else 0) * B20 ^ u := by
      intro u _
      by_cases hux : u = x
      · subst hux; simp [hnd.1]
      · simp [hux]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, finset_sum_ite_eq,
      if_pos (Finset.mem_range.mpr hx512)]

private lemma base_sum_lt (B K : ℕ) (c : ℕ → ℕ) (hsmall : ∀ u < K, c u < B) :
    ∑ u ∈ Finset.range K, c u * B ^ u < B ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hprev := ih (fun u hu => hsmall u (by omega))
    have hlast : c K + 1 ≤ B := hsmall K (by omega)
    have hmul : (c K + 1) * B ^ K ≤ B * B ^ K := Nat.mul_le_mul_right _ hlast
    rw [Nat.add_mul, one_mul, mul_comm B (B ^ K)] at hmul
    omega

private lemma base_digit_extract (B K : ℕ) (hB : 0 < B) (c : ℕ → ℕ)
    (hsmall : ∀ u < K, c u < B) (v : ℕ) (hv : v < K) :
    (∑ u ∈ Finset.range K, c u * B ^ u) / B ^ v % B = c v := by
  have hK : K = (v + 1) + (K - (v + 1)) := by omega
  have hsplit : ∑ u ∈ Finset.range K, c u * B ^ u =
      (∑ u ∈ Finset.range v, c u * B ^ u) + c v * B ^ v +
      (∑ j ∈ Finset.range (K - (v + 1)), c (v + 1 + j) * B ^ (v + 1 + j)) := by
    conv_lhs => rw [hK]
    rw [Finset.sum_range_add, Finset.sum_range_succ]
  have hhi : ∑ j ∈ Finset.range (K - (v + 1)), c (v + 1 + j) * B ^ (v + 1 + j) =
      (B * ∑ j ∈ Finset.range (K - (v + 1)), c (v + 1 + j) * B ^ j) * B ^ v := by
    rw [finset_mul_sum, finset_sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add, pow_succ]; ring
  have hlo_lt : ∑ u ∈ Finset.range v, c u * B ^ u < B ^ v :=
    base_sum_lt B v c (fun u hu => hsmall u (by omega))
  set Q := ∑ j ∈ Finset.range (K - (v + 1)), c (v + 1 + j) * B ^ j
  have hsum_eq : ∑ u ∈ Finset.range K, c u * B ^ u =
      (∑ u ∈ Finset.range v, c u * B ^ u) + (c v + B * Q) * B ^ v := by
    rw [hsplit, hhi]; ring
  rw [hsum_eq, Nat.add_mul_div_right _ _ (Nat.pow_pos hB), Nat.div_eq_of_lt hlo_lt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hsmall v hv)]

private lemma mod_pow_div_mod (B cov m k : ℕ) (hB : 0 < B) (hk : k < m) :
    (cov % B ^ m) / B ^ k % B = (cov / B ^ k) % B := by
  have hm : m = (k + 1) + (m - (k + 1)) := by omega
  have hpow : B ^ m = (B * B ^ (m - (k + 1))) * B ^ k := by
    conv_lhs => rw [hm]
    rw [pow_add, pow_succ]; ring
  have hcov : cov = cov % B ^ m + (cov / B ^ m) * B ^ m := by
    have := (Nat.div_add_mod cov (B ^ m)).symm; nlinarith
  have hdiv : cov / B ^ k = (cov % B ^ m) / B ^ k + B * ((cov / B ^ m) * B ^ (m - (k + 1))) := by
    conv_lhs => rw [hcov]
    rw [show cov % B ^ m + (cov / B ^ m) * B ^ m =
        cov % B ^ m + (B * ((cov / B ^ m) * B ^ (m - (k + 1)))) * B ^ k by rw [hpow]; ring]
    rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hB)]
  rw [hdiv, Nat.add_mul_mod_self_left]

/-- Double-counting lemma on a finite set `S ⊆ Fin n` with integer-weighted valid inequalities. -/
private lemma dual_double_count {n target : ℕ} (S : Finset (Fin n)) (fixed : List ℕ)
    (D : ℕ) (_hD : 0 < D)
    (items : List (List ℕ × ℕ × ℕ))
    (hitems_valid : ∀ it ∈ items,
      it.1.Nodup ∧
      (S.filter fun v => v.val ∈ it.1 ∧ v.val ∉ fixed).card ≤ it.2.1)
    (hrhs : (items.foldl (fun acc it => acc + it.2.2 * it.2.1) 0) < D * (target + 1 - fixed.length))
    (hcov : ∀ v ∈ S, v.val ∉ fixed →
      D ≤ items.foldl (fun acc it => acc + if v.val ∈ it.1 then it.2.2 else 0) 0) :
    S.card ≤ target := by
  classical
  let A : Finset (Fin n) := S.filter (fun v => v.val ∉ fixed)
  let Fset : Finset (Fin n) := S.filter (fun v => v.val ∈ fixed)
  have hpart : S.card = A.card + Fset.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun v : Fin n => v.val ∈ fixed)
    dsimp only [A, Fset]
    omega
  have hF_le : Fset.card ≤ fixed.length := by
    have hsub : Fset.image Fin.val ⊆ fixed.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective] at hcard
    exact hcard.trans (List.toFinset_card_le fixed)
  have hfold_eq : ∀ (L : List (List ℕ × ℕ × ℕ)) (init : ℕ),
      L.foldl (fun acc it => acc + it.2.2 * it.2.1) init =
      init + (L.map fun it => it.2.2 * it.2.1).sum := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons x tl ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  have hfold_v : ∀ (v : Fin n) (L : List (List ℕ × ℕ × ℕ)) (init : ℕ),
      L.foldl (fun acc it => acc + if v.val ∈ it.1 then it.2.2 else 0) init =
      init + (L.map fun it => if v.val ∈ it.1 then it.2.2 else 0).sum := by
    intro v L
    induction L with
    | nil => intro init; simp
    | cons x tl ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  have hlower : D * A.card ≤ ∑ v ∈ A, (items.map fun it => if v.val ∈ it.1 then it.2.2 else 0).sum := by
    have h1 : D * A.card = ∑ _v ∈ A, D := by simp [mul_comm]
    rw [h1]
    refine Finset.sum_le_sum fun v hv => ?_
    have hvS := (Finset.mem_filter.mp hv).1
    have hvnf := (Finset.mem_filter.mp hv).2
    have hc := hcov v hvS hvnf
    rw [hfold_v v items 0, zero_add] at hc
    exact hc
  have hswap_aux : ∀ (L : List (List ℕ × ℕ × ℕ)),
      ∑ v ∈ A, (L.map fun it => if v.val ∈ it.1 then it.2.2 else 0).sum =
      (L.map fun it => it.2.2 * (A.filter fun v => v.val ∈ it.1).card).sum := by
    intro L
    induction L with
    | nil => simp
    | cons it tl ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Finset.sum_add_distrib, ih]
      congr 1
      rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]
  have hswap := hswap_aux items
  have hupper' : ∀ (L : List (List ℕ × ℕ × ℕ)),
      (∀ it ∈ L, (S.filter fun v => v.val ∈ it.1 ∧ v.val ∉ fixed).card ≤ it.2.1) →
      (L.map fun it => it.2.2 * (A.filter fun v => v.val ∈ it.1).card).sum ≤
      (L.map fun it => it.2.2 * it.2.1).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons it tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have hfilt : A.filter (fun v => v.val ∈ it.1) = S.filter (fun v => v.val ∈ it.1 ∧ v.val ∉ fixed) := by
        ext v; simp only [A, Finset.mem_filter]; tauto
      rw [hfilt]
      exact Nat.add_le_add (Nat.mul_le_mul_left it.2.2 (hL it (by simp)))
        (ih fun x hx => hL x (List.mem_cons_of_mem _ hx))
  have hup := hupper' items (fun it hit => (hitems_valid it hit).2)
  rw [hfold_eq items 0, zero_add] at hrhs
  have hstrict : D * A.card < D * (target + 1 - fixed.length) := lt_of_le_of_lt (hlower.trans (hswap ▸ hup)) hrhs
  have hAlt : A.card < target + 1 - fixed.length := Nat.lt_of_mul_lt_mul_left hstrict
  by_cases hfl : fixed.length ≤ target + 1
  · omega
  · have : target + 1 - fixed.length = 0 := by omega
    rw [this, mul_zero] at hstrict
    omega

/-! ### Section 6: Fast `BMap` + GMP-SIMD Tree Verifier & Grade-Bound Soundness -/

private def allRange (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, x => P x
  | d + 1, x => allRange P d x && allRange P d (x + 2 ^ d)

private lemma allRange_spec (P : ℕ → Bool) (d lo x : ℕ)
    (h : allRange P d lo = true) (hlo : lo ≤ x) (hhi : x < lo + 2 ^ d) : P x = true := by
  induction d generalizing lo with
  | zero =>
    have hx : x = lo := by simp at hhi; omega
    subst hx; exact h
  | succ d ih =>
    simp only [allRange, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    by_cases hmid : x < lo + 2 ^ d
    · exact ih lo h.1 hlo hmid
    · exact ih (lo + 2 ^ d) h.2 (by omega) (by omega)

private lemma pairMask_eq_zero_symm (x y : ℕ) (hx : x < 2 ^ 26) (hy : y < 2 ^ 26)
    (h : pairMask x y = 0) : pairMask y x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro d
  rw [Nat.zero_testBit]
  by_cases hd : d < 26
  · rw [pairMask_testBit y x hx d hd]
    have h0 := congrArg (fun n => n.testBit ((d + 13) % 26)) h
    rw [Nat.zero_testBit, pairMask_testBit x y hy ((d + 13) % 26) (Nat.mod_lt _ (by omega)),
      show ((d + 13) % 26 + 13) % 26 = d by omega] at h0
    rw [Bool.and_comm]; exact h0
  · unfold pairMask
    rw [Nat.testBit_and, Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))]
    rfl

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: tl => !tl.contains x && nodupBool tl

private lemma nodup_of_nodupBool (L : List ℕ) (h : nodupBool L = true) : L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x tl ih =>
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hnot : x ∉ tl := by
      intro hmem
      have : tl.contains x = true := List.contains_iff_mem.mpr hmem
      rw [this] at h
      exact Bool.false_ne_true h.1.symm
    exact List.nodup_cons.mpr ⟨hnot, ih h.2⟩

private def allPairsIncompatBM (mBM : BMap ℕ) : List ℕ → Bool
  | [] => true
  | u :: tl =>
    let mu := BMap.get 0 9 mBM u
    tl.all (fun v => !pairCompat mu (BMap.get 0 9 mBM v)) && allPairsIncompatBM mBM tl

private lemma allPairsIncompatBM_spec (masks : Array ℕ) (mBM : BMap ℕ)
    (hmBM : ∀ w < masks.size, BMap.get 0 9 mBM w = masks.getD w 0)
    (hmlt : ∀ i < masks.size, masks[i]! < 2 ^ 26)
    (L : List ℕ) (hLlt : ∀ v ∈ L, v < masks.size)
    (h : allPairsIncompatBM mBM L = true) (u v : ℕ) (hu : u ∈ L) (hv : v ∈ L) (hne : u ≠ v) :
    pairMask (masks.getD u 0) (masks.getD v 0) = 0 := by
  have hget_lt : ∀ w < masks.size, masks.getD w 0 < 2 ^ 26 := by
    intro w hw; simpa [Array.getD, hw] using hmlt w hw
  induction L with
  | nil => simp at hu
  | cons x tl ih =>
    simp only [allPairsIncompatBM, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · exact absurd rfl hne
    · by_contra hnz
      have hc := (pairCompat_iff _ _ (hget_lt u (hLlt u (by simp))) (hget_lt v (hLlt v (List.mem_cons_of_mem _ hv')))).mpr hnz
      have h1 := h.1 v hv'
      rw [hmBM u (hLlt u (by simp)), hmBM v (hLlt v (List.mem_cons_of_mem _ hv'))] at h1
      rw [h1] at hc; exact Bool.false_ne_true hc
    · apply pairMask_eq_zero_symm _ _ (hget_lt v (hLlt v (by simp))) (hget_lt u (hLlt u (List.mem_cons_of_mem _ hu')))
      by_contra hnz
      have hc := (pairCompat_iff _ _ (hget_lt v (hLlt v (by simp))) (hget_lt u (hLlt u (List.mem_cons_of_mem _ hu')))).mpr hnz
      have h1 := h.1 u hu'
      rw [hmBM v (hLlt v (by simp)), hmBM u (hLlt u (List.mem_cons_of_mem _ hu'))] at h1
      rw [h1] at hc; exact Bool.false_ne_true hc
    · exact ih (fun w hw => hLlt w (List.mem_cons_of_mem _ hw)) h.2 hu' hv'

private def clqPairValidBM (mBM : BMap ℕ) (fixed : List ℕ) (u v : ℕ) : Bool :=
  let mu := BMap.get 0 9 mBM u
  let mv := BMap.get 0 9 mBM v
  (!pairCompat mu mv) ||
  fixed.any (fun f => f != u && f != v && isBad3 (BMap.get 0 9 mBM f) mu mv)

private def clqValidBM (mBM : BMap ℕ) (fixed : List ℕ) : List ℕ → Bool
  | [] => true
  | u :: tl => tl.all (fun v => clqPairValidBM mBM fixed u v) && clqValidBM mBM fixed tl

private def allCompatBM (mBM : BMap ℕ) (fixed : List ℕ) (v : ℕ) : Bool :=
  let mv := BMap.get 0 9 mBM v
  fixed.all (fun f => pairCompat (BMap.get 0 9 mBM f) mv)

private def checkRawCores (rawCores : Array (List ℕ × List (ℕ × ℕ × ℕ) × ℕ × ℕ)) : Bool :=
  rawCores.toList.all fun (ms, steps, z0, z1) => nodupBool ms && verifyTBTrace ms steps z0 z1

private def checkCoreProvsBM (n : ℕ) (mBM : BMap ℕ)
    (rawCores : Array (List ℕ × List (ℕ × ℕ × ℕ) × ℕ × ℕ))
    (coreProvs : Array (List ℕ × ℕ × ℕ × ℕ × Bool)) : Bool :=
  coreProvs.toList.all fun (verts, tag, rid, s_inv, refl_inv) =>
    nodupBool verts && verts.all (fun v => Nat.blt v n) &&
    if tag == 0 then
      match verts with
      | [a, b, c] => isBad3 (BMap.get 0 9 mBM a) (BMap.get 0 9 mBM b) (BMap.get 0 9 mBM c)
      | _ => false
    else if tag == 1 then
      if h : rid < rawCores.size then
        let raw_ms := (rawCores[rid]).1
        raw_ms.all fun rm => verts.any fun v => actMask26 s_inv refl_inv (BMap.get 0 9 mBM v) == rm
      else false
    else false

private def checkCanonISBM (n : ℕ) (mBM : BMap ℕ) (canonIS : Array (List ℕ)) : Bool :=
  canonIS.toList.all fun cl => nodupBool cl && cl.all (fun v => Nat.blt v n) && allPairsIncompatBM mBM cl

private def checkClqsStaticBM (n : ℕ) (mBM : BMap ℕ) (clqs : Array (List ℕ × List ℕ)) : Bool :=
  clqs.toList.all fun (cl, req) =>
    nodupBool cl && cl.all (fun v => Nat.blt v n) &&
    req.all (fun f => Nat.blt f n) && clqValidBM mBM req cl

private def checkCovDC : ℕ → ℕ → ℕ → ℕ → ℕ → BMap ℕ → List ℕ → List ℕ → Bool
  | 0, lo, n, cov, D, mBM, fixed, forb =>
    if Nat.ble n lo then true
    else Nat.ble D (cov % B20) || fixed.contains lo || forb.contains lo || !allCompatBM mBM fixed lo
  | d + 1, lo, n, cov, D, mBM, fixed, forb =>
    if Nat.ble n lo then true
    else
      let mid := lo + 2 ^ d
      if Nat.ble n mid then checkCovDC d lo n cov D mBM fixed forb
      else
        let p := pow2BLookup d
        checkCovDC d lo n (cov % p) D mBM fixed forb &&
        checkCovDC d mid n (cov / p) D mBM fixed forb

private lemma checkCovDC_spec (d lo n cov D : ℕ) (mBM : BMap ℕ) (fixed forb : List ℕ)
    (hd : d ≤ 9) (h : checkCovDC d lo n cov D mBM fixed forb = true)
    (v : ℕ) (hlo : lo ≤ v) (hhi : v < lo + 2 ^ d) (hvn : v < n) :
    D ≤ (cov / B20 ^ (v - lo)) % B20 ∨
      fixed.contains v = true ∨ forb.contains v = true ∨ allCompatBM mBM fixed v = false := by
  induction d generalizing lo cov with
  | zero =>
    have hv : v = lo := by simp at hhi; omega
    subst hv
    unfold checkCovDC at h
    have hnlo : Nat.ble n v = false := by
      cases hb : Nat.ble n v with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true hb) (by omega)
    rw [if_neg (by simp [hnlo])] at h
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
    rw [Nat.sub_self, pow_zero, Nat.div_one]
    rcases h with ((hD | hfx) | hfb) | hnc
    · exact Or.inl (Nat.le_of_ble_eq_true hD)
    · exact Or.inr (Or.inl hfx)
    · exact Or.inr (Or.inr (Or.inl hfb))
    · exact Or.inr (Or.inr (Or.inr hnc))
  | succ d ih =>
    unfold checkCovDC at h
    have hnlo : Nat.ble n lo = false := by
      cases hb : Nat.ble n lo with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true hb) (by omega)
    rw [if_neg (by simp [hnlo])] at h
    dsimp only at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    by_cases hmid : Nat.ble n (lo + 2 ^ d) = true
    · rw [if_pos hmid] at h
      have hnmid : n ≤ lo + 2 ^ d := Nat.le_of_ble_eq_true hmid
      exact ih lo cov (by omega) h hlo (by omega)
    · rw [if_neg hmid] at h
      simp only [Bool.and_eq_true] at h
      have hp : pow2BLookup d = B20 ^ (2 ^ d) := pow2BLookup_eq d (by omega)
      rw [hp] at h
      by_cases hv_lo : v < lo + 2 ^ d
      · have hres := ih lo (cov % B20 ^ (2 ^ d)) (by omega) h.1 hlo hv_lo
        rwa [mod_pow_div_mod B20 cov (2 ^ d) (v - lo) (by decide) (by omega)] at hres
      · have hres := ih (lo + 2 ^ d) (cov / B20 ^ (2 ^ d)) (by omega) h.2 (by omega) (by omega)
        rw [Nat.div_div_eq_div_mul, ← pow_add, show 2 ^ d + (v - (lo + 2 ^ d)) = v - lo by omega] at hres
        exact hres

private def checkLeafSIMD (n cisSz cpSz clqSz : ℕ) (mBM cisPk : BMap ℕ) (cpBM : BMap (List ℕ))
    (clqPk : BMap (ℕ × List ℕ)) (target : ℕ) (fixed forbid : List ℕ) (D : ℕ) (dual : List ℕ) : Bool :=
  if D == 0 then false
  else
    let res := dual.foldl (fun (acc : Bool × ℕ × ℕ × ℕ) code =>
      if !acc.1 then acc
      else
        let tag := code % 4
        let rid := (code / 4) % 1024
        let w := code / 4096
        if tag == 0 then
          if Nat.blt rid cisSz then (true, acc.2.1 + w, acc.2.2.1 + w, acc.2.2.2 + w * BMap.get 0 9 cisPk rid)
          else (false, 0, 0, 0)
        else if tag == 1 then
          if Nat.blt rid cpSz then
            let rem := (BMap.get [] 9 cpBM rid).filter (fun v => !fixed.contains v)
            if Nat.ble 1 rem.length then
              (true, acc.2.1 + w * (rem.length - 1), acc.2.2.1 + w, acc.2.2.2 + w * packSet rem)
            else (false, 0, 0, 0)
          else (false, 0, 0, 0)
        else if tag == 2 then
          if Nat.blt rid clqSz then
            let entry := BMap.get (0, []) 9 clqPk rid
            if entry.2.all (fun f => fixed.contains f) then
              (true, acc.2.1 + w, acc.2.2.1 + w, acc.2.2.2 + w * entry.1)
            else (false, 0, 0, 0)
          else (false, 0, 0, 0)
        else (false, 0, 0, 0)
    ) (true, 0, 0, 0)
    res.1 && Nat.blt res.2.1 (D * (target + 1 - fixed.length)) && Nat.blt res.2.2.1 B20 &&
    checkCovDC 9 0 n res.2.2.2 D mBM fixed forbid

private def checkTreeSIMD (n cisSz cpSz clqSz : ℕ) (mBM cisPk : BMap ℕ) (cpBM : BMap (List ℕ))
    (clqPk : BMap (ℕ × List ℕ)) (target : ℕ) : ProofTree → List ℕ → List ℕ → Bool
  | .coreKill cid, fixed, _ =>
    if Nat.blt cid cpSz then (BMap.get [] 9 cpBM cid).all (fun v => fixed.contains v) else false
  | .triv, fixed, forbid =>
    let cnt := (List.range n).foldl (fun acc v =>
      if fixed.contains v || forbid.contains v || !allCompatBM mBM fixed v then acc else acc + 1) 0
    Nat.ble (fixed.length + cnt) target
  | .lpLeaf D dual, fixed, forbid =>
    checkLeafSIMD n cisSz cpSz clqSz mBM cisPk cpBM clqPk target fixed forbid D dual
  | .branch v tin tout, fixed, forbid =>
    Nat.blt v n &&
    checkTreeSIMD n cisSz cpSz clqSz mBM cisPk cpBM clqPk target tin (v :: fixed) forbid &&
    checkTreeSIMD n cisSz cpSz clqSz mBM cisPk cpBM clqPk target tout fixed (v :: forbid)

/-- Realizability of a subset `S ⊆ Fin masks.size` inside a `TBClique N`. -/
private structure GradeReal {N : ℕ} (T : TBClique N) (masks : Array ℕ) (S : Finset (Fin masks.size)) where
  witness : ∀ v ∈ S, ∃ u : Fin N, T.mask u = masks[v.val]'v.isLt

private lemma gradeReal_compat {N : ℕ} {T : TBClique N} {masks : Array ℕ} {S : Finset (Fin masks.size)}
    (hR : GradeReal T masks S) (hnd : masks.toList.Nodup)
    (v1 v2 : Fin masks.size) (hv1 : v1 ∈ S) (hv2 : v2 ∈ S) (hne : v1 ≠ v2) :
    pairMask (masks.getD v1.val 0) (masks.getD v2.val 0) ≠ 0 := by
  rcases hR.witness v1 hv1 with ⟨u1, hu1⟩
  rcases hR.witness v2 hv2 with ⟨u2, hu2⟩
  have hu : u1 ≠ u2 := by
    intro heq
    have hm : masks[v1.val]'v1.isLt = masks[v2.val]'v2.isLt := by rw [← hu1, ← hu2, heq]
    have hlt1 : v1.val < masks.toList.length := by simp [v1.isLt]
    have hlt2 : v2.val < masks.toList.length := by simp [v2.isLt]
    have hm' : masks.toList[v1.val]'hlt1 = masks.toList[v2.val]'hlt2 := hm
    exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hm'))
  have hmem := T.hmem u1 u2 hu
  intro hzero
  have h1 : masks.getD v1.val 0 = masks[v1.val]'v1.isLt := by simp [Array.getD, v1.isLt]
  have h2 : masks.getD v2.val 0 = masks[v2.val]'v2.isLt := by simp [Array.getD, v2.isLt]
  rw [h1, h2, ← hu1, ← hu2] at hzero
  rw [hzero, Nat.zero_testBit] at hmem
  exact Bool.false_ne_true hmem

private lemma core_unsat_of_check {N : ℕ} {T : TBClique N} {masks : Array ℕ} {mBM : BMap ℕ}
    {rawCores : Array (List ℕ × List (ℕ × ℕ × ℕ) × ℕ × ℕ)}
    {coreProvs : Array (List ℕ × ℕ × ℕ × ℕ × Bool)}
    {S : Finset (Fin masks.size)}
    (hR : GradeReal T masks S) (hnd : masks.toList.Nodup)
    (hmBM : ∀ w < masks.size, BMap.get 0 9 mBM w = masks.getD w 0)
    (hraw : checkRawCores rawCores = true)
    (hcp : checkCoreProvsBM masks.size mBM rawCores coreProvs = true)
    (cid : ℕ) (hcid : cid < coreProvs.size)
    (hall : ∀ v ∈ (coreProvs[cid]).1, ∃ h : v < masks.size, (⟨v, h⟩ : Fin masks.size) ∈ S) : False := by
  have hcp_i :
      let (verts, tag, rid, s_inv, refl_inv) := coreProvs[cid]
      (nodupBool verts && verts.all (fun v => Nat.blt v masks.size) &&
      if tag == 0 then
        match verts with
        | [a, b, c] => isBad3 (BMap.get 0 9 mBM a) (BMap.get 0 9 mBM b) (BMap.get 0 9 mBM c)
        | _ => false
      else if tag == 1 then
        if h : rid < rawCores.size then
          let raw_ms := (rawCores[rid]).1
          raw_ms.all fun rm => verts.any fun v => actMask26 s_inv refl_inv (BMap.get 0 9 mBM v) == rm
        else false
      else false) = true := by
    unfold checkCoreProvsBM at hcp
    rw [List.all_eq_true] at hcp
    exact hcp coreProvs[cid] (by rw [← Array.mem_def]; exact Array.getElem_mem hcid)
  rcases hci : coreProvs[cid] with ⟨verts, tag, rid, s_inv, refl_inv⟩
  rw [hci] at hcp_i hall
  dsimp only at hcp_i hall
  simp only [Bool.and_eq_true, List.all_eq_true] at hcp_i
  rcases hcp_i with ⟨⟨hvnd, hvlt⟩, htag⟩
  have hvnodup : verts.Nodup := nodup_of_nodupBool verts hvnd
  by_cases ht0 : tag == 0
  · rw [if_pos ht0] at htag
    match verts with
    | [a, b, c] =>
      rcases hall a (by simp) with ⟨ha, haS⟩
      rcases hall b (by simp) with ⟨hb, hbS⟩
      rcases hall c (by simp) with ⟨hc, hcS⟩
      rcases hR.witness ⟨a, ha⟩ haS with ⟨ua, hua⟩
      rcases hR.witness ⟨b, hb⟩ hbS with ⟨ub, hub⟩
      rcases hR.witness ⟨c, hc⟩ hcS with ⟨uc, huc⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hvnodup
      have hne_ab : a ≠ b := hvnodup.1.1
      have hne_ac : a ≠ c := hvnodup.1.2
      have hne_bc : b ≠ c := hvnodup.2.1
      have hinj : ∀ x y (hx : x < masks.size) (hy : y < masks.size) ux uy,
          T.mask ux = masks[x] → T.mask uy = masks[y] → x ≠ y → ux ≠ uy := by
        intro x y hx hy ux uy hux huy hxy heq
        have hm : masks.toList[x]'(by simpa using hx) = masks.toList[y]'(by simpa using hy) := by
          simpa using hux.symm.trans (heq ▸ huy)
        exact hxy ((List.Nodup.getElem_inj_iff hnd).mp hm)
      dsimp only at htag
      rw [hmBM a ha, hmBM b hb, hmBM c hc] at htag
      have hga : masks.getD a 0 = T.mask ua := by simp [Array.getD, ha, hua]
      have hgb : masks.getD b 0 = T.mask ub := by simp [Array.getD, hb, hub]
      have hgc : masks.getD c 0 = T.mask uc := by simp [Array.getD, hc, huc]
      rw [hga, hgb, hgc] at htag
      exact isBad3_unsat T ua ub uc (hinj a b ha hb ua ub hua hub hne_ab)
        (hinj b c hb hc ub uc hub huc hne_bc) (hinj a c ha hc ua uc hua huc hne_ac) htag
    | [] => simp at htag
    | [_] => simp at htag
    | [_, _] => simp at htag
    | _ :: _ :: _ :: _ :: _ => simp at htag
  · rw [if_neg ht0] at htag
    by_cases ht1 : tag == 1
    · rw [if_pos ht1] at htag
      split_ifs at htag with hrid
      have hraw_r : nodupBool (rawCores[rid]).1 = true ∧
          verifyTBTrace (rawCores[rid]).1 (rawCores[rid]).2.1 (rawCores[rid]).2.2.1 (rawCores[rid]).2.2.2 = true := by
        unfold checkRawCores at hraw
        rw [List.all_eq_true] at hraw
        have hr := hraw rawCores[rid] (by rw [← Array.mem_def]; exact Array.getElem_mem hrid)
        simpa [Bool.and_eq_true] using hr
      rw [List.all_eq_true] at htag
      apply verifyTBTrace_unsat (actTBClique s_inv refl_inv T)
        (rawCores[rid]).1 (rawCores[rid]).2.1 (rawCores[rid]).2.2.1 (rawCores[rid]).2.2.2
        (nodup_of_nodupBool _ hraw_r.1) hraw_r.2
      intro r
      have hmem_rm := htag (rawCores[rid]).1[r] (List.getElem_mem r.isLt)
      rw [List.any_eq_true] at hmem_rm
      rcases hmem_rm with ⟨v, hv_in, hv_eq⟩
      rw [beq_iff_eq] at hv_eq
      rcases hall v hv_in with ⟨hvlt', hvS⟩
      rcases hR.witness ⟨v, hvlt'⟩ hvS with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      dsimp only [actTBClique]
      rw [hmBM v hvlt'] at hv_eq
      have hgv : masks.getD v 0 = masks[v]'hvlt' := by simp [Array.getD, hvlt']
      rw [hu, ← hgv, hv_eq]
    · rw [if_neg ht1] at htag; simp at htag

private lemma clqValidBM_card_le {N : ℕ} {T : TBClique N} {masks : Array ℕ} {mBM : BMap ℕ}
    {S : Finset (Fin masks.size)}
    (hR : GradeReal T masks S) (hnd : masks.toList.Nodup)
    (hmBM : ∀ w < masks.size, BMap.get 0 9 mBM w = masks.getD w 0)
    (hmlt : ∀ i < masks.size, masks[i]! < 2 ^ 26)
    (req fixed : List ℕ) (hreq : ∀ f ∈ req, ∃ h : f < masks.size, (⟨f, h⟩ : Fin masks.size) ∈ S)
    (cl : List ℕ) (hcl : clqValidBM mBM req cl = true) :
    (S.filter fun v => v.val ∈ cl ∧ v.val ∉ fixed).card ≤ 1 := by
  have hpair_bad : ∀ u v : Fin masks.size, u ∈ S → v ∈ S → u ≠ v →
      clqPairValidBM mBM req u.val v.val = true → False := by
    intro u v hu hv huv hcp
    unfold clqPairValidBM at hcp
    dsimp only at hcp
    rw [hmBM u.val u.isLt, hmBM v.val v.isLt] at hcp
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, Bool.and_eq_true, bne_iff_ne] at hcp
    rcases hcp with hnc | ⟨f, hf_in, ⟨hfu, hfv⟩, hbad⟩
    · have hlt_u : masks.getD u.val 0 < 2 ^ 26 := by simpa [Array.getD, u.isLt] using hmlt u.val u.isLt
      have hlt_v : masks.getD v.val 0 < 2 ^ 26 := by simpa [Array.getD, v.isLt] using hmlt v.val v.isLt
      have hnz := gradeReal_compat hR hnd u v hu hv huv
      have hc := (pairCompat_iff _ _ hlt_u hlt_v).mpr hnz
      rw [hnc] at hc; exact Bool.false_ne_true hc
    · rcases hreq f hf_in with ⟨hflt, hfS⟩
      rcases hR.witness ⟨f, hflt⟩ hfS with ⟨uf, huf⟩
      rcases hR.witness u hu with ⟨uu, huu⟩
      rcases hR.witness v hv with ⟨uv, huv'⟩
      have hinj : ∀ x y (hx : x < masks.size) (hy : y < masks.size) ux uy,
          T.mask ux = masks[x] → T.mask uy = masks[y] → x ≠ y → ux ≠ uy := by
        intro x y hx hy ux uy hux huy hxy heq
        have hm : masks.toList[x]'(by simp [hx]) = masks.toList[y]'(by simp [hy]) := by
          simpa using hux.symm.trans (heq ▸ huy)
        exact hxy ((List.Nodup.getElem_inj_iff hnd).mp hm)
      rw [hmBM f hflt] at hbad
      have hgf : masks.getD f 0 = T.mask uf := by simp [Array.getD, hflt, huf]
      have hgu : masks.getD u.val 0 = T.mask uu := by simp [Array.getD, u.isLt, huu]
      have hgv : masks.getD v.val 0 = T.mask uv := by simp [Array.getD, v.isLt, huv']
      rw [hgf, hgu, hgv] at hbad
      exact isBad3_unsat T uf uu uv
        (hinj f u.val hflt u.isLt uf uu huf huu hfu)
        (hinj u.val v.val u.isLt v.isLt uu uv huu huv' (fun h => huv (Fin.ext h)))
        (hinj f v.val hflt v.isLt uf uv huf huv' hfv) hbad
  have hcl_pair : ∀ L, clqValidBM mBM req L = true →
      ∀ u v : Fin masks.size, u ∈ S → v ∈ S → u ≠ v → u.val ∈ L → v.val ∈ L → False := by
    intro L
    induction L with
    | nil => intro _ _ _ _ _ _ hu; simp at hu
    | cons x tl ih =>
      intro hL u v hu hv huv huL hvL
      simp only [clqValidBM, Bool.and_eq_true, List.all_eq_true] at hL
      rcases List.mem_cons.mp huL with hux | hu' <;> rcases List.mem_cons.mp hvL with hvx | hv'
      · exact huv (Fin.ext (hux.trans hvx.symm))
      · exact hpair_bad u v hu hv huv (hux ▸ hL.1 v.val hv')
      · exact hpair_bad v u hv hu huv.symm (hvx ▸ hL.1 u.val hu')
      · exact ih hL.2 u v hu hv huv hu' hv'
  rw [Finset.card_le_one]
  intro u hu v hv
  by_contra hne
  exact hcl_pair cl hcl u v (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 hne
    (Finset.mem_filter.mp hu).2.1 (Finset.mem_filter.mp hv).2.1

private lemma core_rem_card_le {N : ℕ} {T : TBClique N} {masks : Array ℕ} {mBM : BMap ℕ}
    {rawCores : Array (List ℕ × List (ℕ × ℕ × ℕ) × ℕ × ℕ)}
    {coreProvs : Array (List ℕ × ℕ × ℕ × ℕ × Bool)}
    {S : Finset (Fin masks.size)}
    (hR : GradeReal T masks S) (hnd : masks.toList.Nodup)
    (hmBM : ∀ w < masks.size, BMap.get 0 9 mBM w = masks.getD w 0)
    (hraw : checkRawCores rawCores = true)
    (hcp : checkCoreProvsBM masks.size mBM rawCores coreProvs = true)
    (fixed : List ℕ) (hfix : ∀ f ∈ fixed, ∃ h : f < masks.size, (⟨f, h⟩ : Fin masks.size) ∈ S)
    (cid : ℕ) (hcid : cid < coreProvs.size)
    (hpos : 1 ≤ ((coreProvs[cid]).1.filter (fun v => !fixed.contains v)).length) :
    (S.filter fun v => v.val ∈ (coreProvs[cid]).1.filter (fun x => !fixed.contains x) ∧ v.val ∉ fixed).card ≤
      ((coreProvs[cid]).1.filter (fun v => !fixed.contains v)).length - 1 := by
  classical
  set verts := (coreProvs[cid]).1
  set rem := verts.filter (fun v => !fixed.contains v)
  set F := S.filter (fun v => v.val ∈ rem ∧ v.val ∉ fixed)
  have hle : F.card ≤ rem.length := by
    have hsub : F.image Fin.val ⊆ rem.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2.1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective] at hc
    exact hc.trans (List.toFinset_card_le rem)
  have hvnd : verts.Nodup := by
    unfold checkCoreProvsBM at hcp
    rw [List.all_eq_true] at hcp
    have hci := hcp coreProvs[cid] (by rw [← Array.mem_def]; exact Array.getElem_mem hcid)
    simp only [Bool.and_eq_true] at hci
    exact nodup_of_nodupBool verts hci.1.1
  have hrem_nd : rem.Nodup := List.Nodup.filter _ hvnd
  have hne : F.card ≠ rem.length := by
    intro heq
    have hsub : F.image Fin.val ⊆ rem.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2.1
    have hcard_eq : (F.image Fin.val).card = rem.toFinset.card := by
      rw [Finset.card_image_of_injective _ Fin.val_injective, List.toFinset_card_of_nodup hrem_nd, heq]
    have hset_eq : F.image Fin.val = rem.toFinset := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    apply core_unsat_of_check hR hnd hmBM hraw hcp cid hcid
    intro v hv
    by_cases hvf : v ∈ fixed
    · exact hfix v hvf
    · have hv_rem : v ∈ rem := by
        simp only [rem, List.mem_filter, Bool.not_eq_true']
        refine ⟨hv, ?_⟩
        cases hc : fixed.contains v with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.mp hc) hvf
      have hv_img : v ∈ F.image Fin.val := by rw [hset_eq]; exact List.mem_toFinset.mpr hv_rem
      rcases Finset.mem_image.mp hv_img with ⟨w, hwF, hwv⟩
      refine ⟨hwv ▸ w.isLt, ?_⟩
      have hweq : (⟨v, hwv ▸ w.isLt⟩ : Fin masks.size) = w := Fin.ext hwv.symm
      rw [hweq]; exact (Finset.mem_filter.mp hwF).1
  omega

private def decodeDualItem (canonIS : Array (List ℕ)) (coreProvs : Array (List ℕ × ℕ × ℕ × ℕ × Bool))
    (clqs : Array (List ℕ × List ℕ)) (fixed : List ℕ) (code : ℕ) : List ℕ × ℕ × ℕ :=
  let tag := code % 4
  let rid := (code / 4) % 1024
  let w := code / 4096
  if tag == 0 then (canonIS.getD rid [], 1, w)
  else if tag == 1 then
    let rem := (coreProvs.getD rid ([], 0, 0, 0, false)).1.filter (fun v => !fixed.contains v)
    (rem, rem.length - 1, w)
  else ((clqs.getD rid ([], [])).1, 1, w)

private lemma checkLeafSIMD_sound {N target : ℕ} {T : TBClique N} {masks : Array ℕ}
    {rawCores : Array (List ℕ × List (ℕ × ℕ × ℕ) × ℕ × ℕ)}
    {coreProvs : Array (List ℕ × ℕ × ℕ × ℕ × Bool)}
    {canonIS : Array (List ℕ)} {clqs : Array (List ℕ × List ℕ)}
    {mBM cisPk : BMap ℕ} {cpBM : BMap (List ℕ)} {clqPk : BMap (ℕ × List ℕ)}
    {S : Finset (Fin masks.size)}
    (hR : GradeReal T masks S) (hnd : masks.toList.Nodup)
    (hmlt : ∀ i < masks.size, masks[i]! < 2 ^ 26)
    (hsz : masks.size ≤ 512)
    (hmBM : ∀ w < masks.size, BMap.get 0 9 mBM w = masks.getD w 0)
    (hcisPk : ∀ rid (h : rid < canonIS.size), BMap.get 0 9 cisPk rid = packSet canonIS[rid])
    (hcpBM : ∀ rid (h : rid < coreProvs.size), BMap.get [] 9 cpBM rid = (coreProvs[rid]).1)
    (hclqPk : ∀ rid (h : rid < clqs.size), BMap.get (0, []) 9 clqPk rid = (packSet (clqs[rid]).1, (clqs[rid]).2))
    (hraw : checkRawCores rawCores = true)
    (hcp : checkCoreProvsBM masks.size mBM rawCores coreProvs = true)
    (hcis : checkCanonISBM masks.size mBM canonIS = true)
    (hclqs : checkClqsStaticBM masks.size mBM clqs = true)
    (fixed forbid : List ℕ)
    (hfix : ∀ f ∈ fixed, ∃ h : f < masks.size, (⟨f, h⟩ : Fin masks.size) ∈ S)
    (hforb : ∀ f ∈ forbid, ∀ h : f < masks.size, (⟨f, h⟩ : Fin masks.size) ∉ S)
    (D : ℕ) (dual : List ℕ)
    (hleaf : checkLeafSIMD masks.size canonIS.size coreProvs.size clqs.size mBM cisPk cpBM clqPk target fixed forbid D dual = true) :
    S.card ≤ target := by
  unfold checkLeafSIMD at hleaf
  by_cases hD0 : (D == 0) = true
  · rw [if_pos hD0] at hleaf; simp at hleaf
  rw [if_neg hD0] at hleaf
  have hDpos : 0 < D := by have : D ≠ 0 := fun h => hD0 (beq_iff_eq.mpr h); omega
  set stepFn : (Bool × ℕ × ℕ × ℕ) → ℕ → (Bool × ℕ × ℕ × ℕ) := fun acc code =>
    if !acc.1 then acc
    else
      let tag := code % 4
      let rid := (code / 4) % 1024
      let w := code / 4096
      if tag == 0 then
        if Nat.blt rid canonIS.size then (true, acc.2.1 + w, acc.2.2.1 + w, acc.2.2.2 + w * BMap.get 0 9 cisPk rid)
        else (false, 0, 0, 0)
      else if tag == 1 then
        if Nat.blt rid coreProvs.size then
          let rem := (BMap.get [] 9 cpBM rid).filter (fun v => !fixed.contains v)
          if Nat.ble 1 rem.length then
            (true, acc.2.1 + w * (rem.length - 1), acc.2.2.1 + w, acc.2.2.2 + w * packSet rem)
          else (false, 0, 0, 0)
        else (false, 0, 0, 0)
      else if tag == 2 then
        if Nat.blt rid clqs.size then
          let entry := BMap.get (0, []) 9 clqPk rid
          if entry.2.all (fun f => fixed.contains f) then
            (true, acc.2.1 + w, acc.2.2.1 + w, acc.2.2.2 + w * entry.1)
          else (false, 0, 0, 0)
        else (false, 0, 0, 0)
      else (false, 0, 0, 0)
  dsimp only at hleaf
  simp only [Bool.and_eq_true] at hleaf
  rcases hleaf with ⟨⟨⟨hok, hrhs_b⟩, htot_b⟩, hcov_dc⟩
  have hrhs_lt : (dual.foldl stepFn (true, 0, 0, 0)).2.1 < D * (target + 1 - fixed.length) :=
    lt_of_blt hrhs_b
  have htot_lt : (dual.foldl stepFn (true, 0, 0, 0)).2.2.1 < B20 :=
    lt_of_blt htot_b
  have hfalse_stay : ∀ (M : List ℕ) (r t c : ℕ), (M.foldl stepFn (false, r, t, c)).1 = false := by
    intro M; induction M with
    | nil => intro _ _ _; rfl
    | cons _ tl ih => intro r t c; simp only [List.foldl_cons, stepFn, Bool.not_false, ↓reduceIte]; exact ih r t c
  have hfold_inv : ∀ (L : List ℕ) (b0 : Bool) (r0 t0 c0 : ℕ),
      (L.foldl stepFn (b0, r0, t0, c0)).1 = true →
      b0 = true ∧
      (∀ it ∈ L.map (decodeDualItem canonIS coreProvs clqs fixed),
        it.1.Nodup ∧ (∀ u ∈ it.1, u < 512) ∧
        (S.filter fun v => v.val ∈ it.1 ∧ v.val ∉ fixed).card ≤ it.2.1) ∧
      (L.foldl stepFn (b0, r0, t0, c0)).2.1 =
        (L.map (decodeDualItem canonIS coreProvs clqs fixed)).foldl (fun acc it => acc + it.2.2 * it.2.1) r0 ∧
      (L.foldl stepFn (b0, r0, t0, c0)).2.2.1 =
        (L.map (decodeDualItem canonIS coreProvs clqs fixed)).foldl (fun acc it => acc + it.2.2) t0 ∧
      (L.foldl stepFn (b0, r0, t0, c0)).2.2.2 =
        (L.map (decodeDualItem canonIS coreProvs clqs fixed)).foldl (fun acc it => acc + it.2.2 * packSet it.1) c0 := by
    intro L
    induction L with
    | nil =>
      intro b0 r0 t0 c0 htrue
      exact ⟨htrue, fun _ hm => by simp at hm, rfl, rfl, rfl⟩
    | cons code tl ih =>
      intro b0 r0 t0 c0 htrue
      simp only [List.foldl_cons] at htrue ⊢
      have hb0 : b0 = true := by
        cases b0
        · simp only [stepFn, Bool.not_false, ↓reduceIte] at htrue
          rw [hfalse_stay] at htrue; exact htrue
        · rfl
      subst hb0
      have hfail_contra : ∀ (r t c : ℕ), (tl.foldl stepFn (false, r, t, c)).1 = true → False := by
        intro r t c h1; rw [hfalse_stay] at h1; exact Bool.false_ne_true h1
      set it0 := decodeDualItem canonIS coreProvs clqs fixed code
      have hstep_ok :
          (it0.1.Nodup ∧ (∀ u ∈ it0.1, u < 512) ∧
            (S.filter fun v => v.val ∈ it0.1 ∧ v.val ∉ fixed).card ≤ it0.2.1) ∧
          stepFn (true, r0, t0, c0) code = (true, r0 + it0.2.2 * it0.2.1, t0 + it0.2.2, c0 + it0.2.2 * packSet it0.1) := by
        have htrue' := htrue
        generalize hnxt : stepFn (true, r0, t0, c0) code = nxt at htrue'
        simp only [stepFn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnxt
        simp only [it0, decodeDualItem]
        cases ht0 : (code % 4 == 0)
        · simp only [ht0, Bool.false_eq_true, ↓reduceIte] at hnxt ⊢
          cases ht1 : (code % 4 == 1)
          · simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hnxt ⊢
            cases ht2 : (code % 4 == 2)
            · simp only [ht2, Bool.false_eq_true, ↓reduceIte] at hnxt
              subst hnxt; exact False.elim (hfail_contra 0 0 0 htrue')
            · simp only [ht2, ↓reduceIte] at hnxt
              cases hrid_b : Nat.blt ((code / 4) % 1024) clqs.size
              · simp only [hrid_b, Bool.false_eq_true, ↓reduceIte] at hnxt
                subst hnxt; exact False.elim (hfail_contra 0 0 0 htrue')
              · simp only [hrid_b, ↓reduceIte] at hnxt
                have hrid : (code / 4) % 1024 < clqs.size := lt_of_blt hrid_b
                rw [hclqPk ((code / 4) % 1024) hrid] at hnxt
                cases hreq_b : (clqs[(code / 4) % 1024]).2.all (fun f => fixed.contains f)
                · simp only [hreq_b, Bool.false_eq_true, ↓reduceIte] at hnxt
                  subst hnxt; exact False.elim (hfail_contra 0 0 0 htrue')
                · simp only [hreq_b, ↓reduceIte] at hnxt
                  have hqst : nodupBool (clqs[(code / 4) % 1024]).1 = true ∧
                      (∀ v ∈ (clqs[(code / 4) % 1024]).1, v < masks.size) ∧ clqValidBM mBM (clqs[(code / 4) % 1024]).2 (clqs[(code / 4) % 1024]).1 = true := by
                    unfold checkClqsStaticBM at hclqs
                    rw [List.all_eq_true] at hclqs
                    have h1 := hclqs clqs[(code / 4) % 1024] (by rw [← Array.mem_def]; exact Array.getElem_mem hrid)
                    simp only [Bool.and_eq_true, List.all_eq_true] at h1
                    exact ⟨h1.1.1.1, fun v hv => lt_of_blt (h1.1.1.2 v hv), h1.2⟩
                  have hgd : (clqs.getD ((code / 4) % 1024) ([], [])).1 = (clqs[(code / 4) % 1024]).1 := by simp [Array.getD, hrid]
                  rw [hgd, ← hnxt]
                  rw [List.all_eq_true] at hreq_b
                  have hreq : ∀ f ∈ (clqs[(code / 4) % 1024]).2, ∃ h : f < masks.size, (⟨f, h⟩ : Fin masks.size) ∈ S :=
                    fun f hf => hfix f (List.contains_iff_mem.mp (hreq_b f hf))
                  exact ⟨⟨nodup_of_nodupBool _ hqst.1, fun u hu => lt_of_lt_of_le (hqst.2.1 u hu) hsz,
                    clqValidBM_card_le hR hnd hmBM hmlt (clqs[(code / 4) % 1024]).2 fixed hreq (clqs[(code / 4) % 1024]).1 hqst.2.2⟩,
                    by simp [mul_one]⟩
          · simp only [ht1, ↓reduceIte] at hnxt ⊢
            cases hrid_b : Nat.blt ((code / 4) % 1024) coreProvs.size
            · simp only [hrid_b, Bool.false_eq_true, ↓reduceIte] at hnxt
              subst hnxt; exact False.elim (hfail_contra 0 0 0 htrue')
            · simp only [hrid_b, ↓reduceIte] at hnxt
              have hrid : (code / 4) % 1024 < coreProvs.size := lt_of_blt hrid_b
              rw [hcpBM ((code / 4) % 1024) hrid] at hnxt
              cases hpos_b : Nat.ble 1 ((coreProvs[(code / 4) % 1024]).1.filter (fun v => !fixed.contains v)).length
              · simp only [hpos_b, Bool.false_eq_true, ↓reduceIte] at hnxt
                subst hnxt; exact False.elim (hfail_contra 0 0 0 htrue')
              · simp only [hpos_b, ↓reduceIte] at hnxt
                have hpos : 1 ≤ ((coreProvs[(code / 4) % 1024]).1.filter (fun v => !fixed.contains v)).length :=
                  Nat.le_of_ble_eq_true hpos_b
                have hcp_r : nodupBool (coreProvs[(code / 4) % 1024]).1 = true ∧ ∀ v ∈ (coreProvs[(code / 4) % 1024]).1, v < masks.size := by
                  unfold checkCoreProvsBM at hcp
                  rw [List.all_eq_true] at hcp
                  have h1 := hcp coreProvs[(code / 4) % 1024] (by rw [← Array.mem_def]; exact Array.getElem_mem hrid)
                  simp only [Bool.and_eq_true, List.all_eq_true] at h1
                  exact ⟨h1.1.1, fun v hv => lt_of_blt (h1.1.2 v hv)⟩
                have hgd : (coreProvs.getD ((code / 4) % 1024) ([], 0, 0, 0, false)).1 = (coreProvs[(code / 4) % 1024]).1 := by simp [Array.getD, hrid]
                rw [hgd, ← hnxt]
                exact ⟨⟨List.Nodup.filter _ (nodup_of_nodupBool _ hcp_r.1),
                  fun u hu => lt_of_lt_of_le (hcp_r.2 u (List.mem_of_mem_filter hu)) hsz,
                  core_rem_card_le hR hnd hmBM hraw hcp fixed hfix ((code / 4) % 1024) hrid hpos⟩, rfl⟩
        · simp only [ht0, ↓reduceIte] at hnxt ⊢
          cases hrid_b : Nat.blt ((code / 4) % 1024) canonIS.size
          · simp only [hrid_b, Bool.false_eq_true, ↓reduceIte] at hnxt
            subst hnxt; exact False.elim (hfail_contra 0 0 0 htrue')
          · simp only [hrid_b, ↓reduceIte] at hnxt
            have hrid : (code / 4) % 1024 < canonIS.size := lt_of_blt hrid_b
            have hcis_r : nodupBool canonIS[(code / 4) % 1024] = true ∧
                (∀ v ∈ canonIS[(code / 4) % 1024], v < masks.size) ∧ allPairsIncompatBM mBM canonIS[(code / 4) % 1024] = true := by
              unfold checkCanonISBM at hcis
              rw [List.all_eq_true] at hcis
              have h1 := hcis canonIS[(code / 4) % 1024] (by rw [← Array.mem_def]; exact Array.getElem_mem hrid)
              simp only [Bool.and_eq_true, List.all_eq_true] at h1
              exact ⟨h1.1.1, fun v hv => lt_of_blt (h1.1.2 v hv), h1.2⟩
            have hgd : canonIS.getD ((code / 4) % 1024) [] = canonIS[(code / 4) % 1024] := by simp [Array.getD, hrid]
            rw [hgd]
            rw [hcisPk ((code / 4) % 1024) hrid] at hnxt
            rw [← hnxt]
            refine ⟨⟨nodup_of_nodupBool _ hcis_r.1, fun u hu => lt_of_lt_of_le (hcis_r.2.1 u hu) hsz, ?_⟩, by simp [mul_one]⟩
            rw [Finset.card_le_one]
            intro u hu v hv
            by_contra hne
            have hp := allPairsIncompatBM_spec masks mBM hmBM hmlt canonIS[(code / 4) % 1024] hcis_r.2.1 hcis_r.2.2 u.val v.val
              (Finset.mem_filter.mp hu).2.1 (Finset.mem_filter.mp hv).2.1 (fun h => hne (Fin.ext h))
            exact gradeReal_compat hR hnd u v (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hv).1 hne hp
      rcases hstep_ok with ⟨hit0_valid, hstep_eq⟩
      rw [hstep_eq] at htrue ⊢
      rcases ih true (r0 + it0.2.2 * it0.2.1) (t0 + it0.2.2) (c0 + it0.2.2 * packSet it0.1) htrue with
        ⟨_, htl_valid, hr_tl, ht_tl, hc_tl⟩
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hit0_valid
        · exact htl_valid x hx'
      · simp only [List.map_cons, List.foldl_cons]; exact hr_tl
      · simp only [List.map_cons, List.foldl_cons]; exact ht_tl
      · simp only [List.map_cons, List.foldl_cons]; exact hc_tl
  rcases hfold_inv dual true 0 0 0 hok with ⟨_, hall_valid, hr_eq, ht_eq, hc_eq⟩
  set items := dual.map (decodeDualItem canonIS coreProvs clqs fixed)
  -- Express packed SIMD sum as ∑_{u < 512} laneVal(u) * B20^u
  have hlane_le : ∀ (L : List (List ℕ × ℕ × ℕ)) (u init1 init2 : ℕ), init1 ≤ init2 →
      L.foldl (fun acc it => acc + if u ∈ it.1 then it.2.2 else 0) init1 ≤
      L.foldl (fun acc it => acc + it.2.2) init2 := by
    intro L u
    induction L with
    | nil => intro _ _ h; exact h
    | cons it tl ih =>
      intro i1 i2 h12
      simp only [List.foldl_cons]
      apply ih
      split_ifs <;> omega
  have hpack_eq : ∀ (L : List (List ℕ × ℕ × ℕ)) (init : ℕ),
      (∀ it ∈ L, it.1.Nodup ∧ ∀ u ∈ it.1, u < 512) →
      L.foldl (fun acc it => acc + it.2.2 * packSet it.1) init =
      init + ∑ u ∈ Finset.range 512, (L.foldl (fun acc it => acc + if u ∈ it.1 then it.2.2 else 0) 0) * B20 ^ u := by
    have hfold_add : ∀ (L : List (List ℕ × ℕ × ℕ)) (u a b : ℕ),
        L.foldl (fun acc it => acc + if u ∈ it.1 then it.2.2 else 0) (a + b) =
        a + L.foldl (fun acc it => acc + if u ∈ it.1 then it.2.2 else 0) b := by
      intro L u; induction L with
      | nil => intro _ _; rfl
      | cons it tl ih =>
        intro a b; simp only [List.foldl_cons]
        rw [show a + b + (if u ∈ it.1 then it.2.2 else 0) = a + (b + if u ∈ it.1 then it.2.2 else 0) by omega]
        exact ih a _
    intro L
    induction L with
    | nil => intro init _ ; simp
    | cons it tl ih =>
      intro init hL
      simp only [List.foldl_cons]
      have h0 := hL it (by simp)
      rw [ih (init + it.2.2 * packSet it.1) (fun x hx => hL x (List.mem_cons_of_mem _ hx))]
      rw [packSet_eq_sum it.1 h0.1 h0.2, finset_mul_sum]
      have hterm : ∀ u ∈ Finset.range 512,
          (tl.foldl (fun acc x => acc + if u ∈ x.1 then x.2.2 else 0) (0 + if u ∈ it.1 then it.2.2 else 0)) * B20 ^ u =
          it.2.2 * ((if u ∈ it.1 then 1 else 0) * B20 ^ u) +
          (tl.foldl (fun acc x => acc + if u ∈ x.1 then x.2.2 else 0) 0) * B20 ^ u := by
        intro u _
        rw [zero_add, show (if u ∈ it.1 then it.2.2 else 0) = (if u ∈ it.1 then it.2.2 else 0) + 0 by omega,
          hfold_add tl u _ 0, Nat.add_mul]
        congr 1
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      omega
  have hcov_sum : (dual.foldl stepFn (true, 0, 0, 0)).2.2.2 =
      ∑ u ∈ Finset.range 512, (items.foldl (fun acc it => acc + if u ∈ it.1 then it.2.2 else 0) 0) * B20 ^ u := by
    rw [hc_eq, hpack_eq items 0 (fun it hit => ⟨(hall_valid it hit).1, (hall_valid it hit).2.1⟩), zero_add]
  apply dual_double_count S fixed D hDpos items (fun it hit => ⟨(hall_valid it hit).1, (hall_valid it hit).2.2⟩)
  · rwa [← hr_eq]
  · intro v hvS hvnf
    have hspec := checkCovDC_spec 9 0 masks.size (dual.foldl stepFn (true, 0, 0, 0)).2.2.2 D mBM fixed forbid
      (le_refl 9) hcov_dc v.val (Nat.zero_le _) (by simpa using lt_of_lt_of_le v.isLt hsz) v.isLt
    have hnf_c : fixed.contains v.val = false := by
      cases hc : fixed.contains v.val
      · rfl
      · exact absurd (List.contains_iff_mem.mp hc) hvnf
    have hnf_fb : forbid.contains v.val = false := by
      cases hc : forbid.contains v.val
      · rfl
      · exact absurd hvS (hforb v.val (List.contains_iff_mem.mp hc) v.isLt)
    have hcomp_v : allCompatBM mBM fixed v.val = true := by
      unfold allCompatBM; dsimp only
      rw [hmBM v.val v.isLt, List.all_eq_true]
      intro f hf
      rcases hfix f hf with ⟨hflt, hfS⟩
      rw [hmBM f hflt]
      have hne : (⟨f, hflt⟩ : Fin masks.size) ≠ v := by
        intro heq; exact hvnf (by rw [← congrArg Fin.val heq]; exact hf)
      have hnz := gradeReal_compat hR hnd ⟨f, hflt⟩ v hfS hvS hne
      have hlt_f : masks.getD f 0 < 2 ^ 26 := by simpa [Array.getD, hflt] using hmlt f hflt
      have hlt_v : masks.getD v.val 0 < 2 ^ 26 := by simpa [Array.getD, v.isLt] using hmlt v.val v.isLt
      exact (pairCompat_iff _ _ hlt_f hlt_v).mpr hnz
    rcases hspec with hD | hfx | hfb | hnc
    · rw [Nat.sub_zero, hcov_sum] at hD
      have hsmall : ∀ u < 512, items.foldl (fun acc it => acc + if u ∈ it.1 then it.2.2 else 0) 0 < B20 := by
        intro u _
        have h1 := hlane_le items u 0 0 (le_refl 0)
        rw [← ht_eq] at h1
        exact lt_of_le_of_lt h1 htot_lt
      rwa [base_digit_extract B20 512 (by decide) _ hsmall v.val (lt_of_lt_of_le v.isLt hsz)] at hD
    · rw [hnf_c] at hfx; exact absurd hfx Bool.false_ne_true
    · rw [hnf_fb] at hfb; exact absurd hfb Bool.false_ne_true
    · rw [hcomp_v] at hnc; exact absurd hnc.symm Bool.false_ne_true

private lemma checkTreeSIMD_sound {N target : ℕ} {T : TBClique N} {masks : Array ℕ}
    {rawCores : Array (List ℕ × List (ℕ × ℕ × ℕ) × ℕ × ℕ)}
    {coreProvs : Array (List ℕ × ℕ × ℕ × ℕ × Bool)}
    {canonIS : Array (List ℕ)} {clqs : Array (List ℕ × List ℕ)}
    {mBM cisPk : BMap ℕ} {cpBM : BMap (List ℕ)} {clqPk : BMap (ℕ × List ℕ)}
    {S : Finset (Fin masks.size)}
    (hR : GradeReal T masks S) (hnd : masks.toList.Nodup)
    (hmlt : ∀ i < masks.size, masks[i]! < 2 ^ 26)
    (hsz : masks.size ≤ 512)
    (hmBM : ∀ w < masks.size, BMap.get 0 9 mBM w = masks.getD w 0)
    (hcisPk : ∀ rid (h : rid < canonIS.size), BMap.get 0 9 cisPk rid = packSet canonIS[rid])
    (hcpBM : ∀ rid (h : rid < coreProvs.size), BMap.get [] 9 cpBM rid = (coreProvs[rid]).1)
    (hclqPk : ∀ rid (h : rid < clqs.size), BMap.get (0, []) 9 clqPk rid = (packSet (clqs[rid]).1, (clqs[rid]).2))
    (hraw : checkRawCores rawCores = true)
    (hcp : checkCoreProvsBM masks.size mBM rawCores coreProvs = true)
    (hcis : checkCanonISBM masks.size mBM canonIS = true)
    (hclqs : checkClqsStaticBM masks.size mBM clqs = true)
    (t : ProofTree) (fixed forbid : List ℕ)
    (hfix : ∀ f ∈ fixed, ∃ h : f < masks.size, (⟨f, h⟩ : Fin masks.size) ∈ S)
    (hforb : ∀ f ∈ forbid, ∀ h : f < masks.size, (⟨f, h⟩ : Fin masks.size) ∉ S)
    (htree : checkTreeSIMD masks.size canonIS.size coreProvs.size clqs.size mBM cisPk cpBM clqPk target t fixed forbid = true) :
    S.card ≤ target := by
  induction t generalizing fixed forbid with
  | coreKill cid =>
    unfold checkTreeSIMD at htree
    by_cases hcid_b : Nat.blt cid coreProvs.size = true
    · rw [if_pos hcid_b] at htree
      have hcid : cid < coreProvs.size := lt_of_blt hcid_b
      rw [hcpBM cid hcid, List.all_eq_true] at htree
      exact False.elim (core_unsat_of_check hR hnd hmBM hraw hcp cid hcid
        fun v hv => hfix v (List.contains_iff_mem.mp (htree v hv)))
    · rw [if_neg hcid_b] at htree; simp at htree
  | triv =>
    classical
    unfold checkTreeSIMD at htree
    dsimp only at htree
    have htree' : fixed.length + (List.range masks.size).foldl
        (fun acc v => if fixed.contains v || forbid.contains v || !allCompatBM mBM fixed v then acc else acc + 1) 0 ≤ target :=
      Nat.le_of_ble_eq_true htree
    let A : Finset (Fin masks.size) := S.filter (fun v => v.val ∉ fixed)
    let Fset : Finset (Fin masks.size) := S.filter (fun v => v.val ∈ fixed)
    have hpart : S.card = A.card + Fset.card := by
      have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun v : Fin masks.size => v.val ∈ fixed)
      dsimp only [A, Fset]; omega
    have hF_le : Fset.card ≤ fixed.length := by
      have hsub : Fset.image Fin.val ⊆ fixed.toFinset := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Fin.val_injective] at hc
      exact hc.trans (List.toFinset_card_le fixed)
    have hcnt_eq : ∀ (L : List ℕ) (init : ℕ),
        L.foldl (fun acc v => if fixed.contains v || forbid.contains v || !allCompatBM mBM fixed v then acc else acc + 1) init =
        init + (L.filter fun v => !(fixed.contains v || forbid.contains v || !allCompatBM mBM fixed v)).length := by
      intro L; induction L with
      | nil => intro init; simp
      | cons x tl ih =>
        intro init; simp only [List.foldl_cons, List.filter_cons]
        cases h1 : (fixed.contains x || forbid.contains x || !allCompatBM mBM fixed x)
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons]
          rw [ih (init + 1)]; omega
        · simp only [↓reduceIte, Bool.not_true]
          exact ih init
    rw [hcnt_eq, zero_add] at htree'
    have hA_le : A.card ≤ ((List.range masks.size).filter fun v => !(fixed.contains v || forbid.contains v || !allCompatBM mBM fixed v)).length := by
      have hsub : A.image Fin.val ⊆ ((List.range masks.size).filter fun v => !(fixed.contains v || forbid.contains v || !allCompatBM mBM fixed v)).toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, hvA, rfl⟩
        have hvS := (Finset.mem_filter.mp hvA).1
        have hvnf := (Finset.mem_filter.mp hvA).2
        rw [List.mem_toFinset, List.mem_filter, List.mem_range]
        refine ⟨v.isLt, ?_⟩
        have hnf_c : fixed.contains v.val = false := by
          cases hc : fixed.contains v.val with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp hc) hvnf
        have hnf_fb : forbid.contains v.val = false := by
          cases hc : forbid.contains v.val with
          | false => rfl
          | true => exact absurd hvS (hforb v.val (List.contains_iff_mem.mp hc) v.isLt)
        have hcomp_v : allCompatBM mBM fixed v.val = true := by
          unfold allCompatBM; dsimp only; rw [hmBM v.val v.isLt, List.all_eq_true]; intro f hf
          rcases hfix f hf with ⟨hflt, hfS⟩
          rw [hmBM f hflt]
          have hne : (⟨f, hflt⟩ : Fin masks.size) ≠ v := by intro heq; exact hvnf (by rw [← congrArg Fin.val heq]; exact hf)
          have hlt_f : masks.getD f 0 < 2 ^ 26 := by simpa [Array.getD, hflt] using hmlt f hflt
          have hlt_v : masks.getD v.val 0 < 2 ^ 26 := by simpa [Array.getD, v.isLt] using hmlt v.val v.isLt
          exact (pairCompat_iff _ _ hlt_f hlt_v).mpr (gradeReal_compat hR hnd ⟨f, hflt⟩ v hfS hvS hne)
        simp only [hnf_c, hnf_fb, hcomp_v, Bool.or_false, Bool.not_true, Bool.not_false]
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Fin.val_injective] at hc
      exact hc.trans (List.toFinset_card_le _)
    omega
  | lpLeaf D dual =>
    exact checkLeafSIMD_sound hR hnd hmlt hsz hmBM hcisPk hcpBM hclqPk hraw hcp hcis hclqs fixed forbid hfix hforb D dual htree
  | branch v tin tout ih_in ih_out =>
    unfold checkTreeSIMD at htree
    simp only [Bool.and_eq_true] at htree
    rcases htree with ⟨⟨hvlt_b, htin⟩, htout⟩
    have hvlt : v < masks.size := lt_of_blt hvlt_b
    by_cases hv : (⟨v, hvlt⟩ : Fin masks.size) ∈ S
    · apply ih_in (v :: fixed) forbid _ hforb htin
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact ⟨hvlt, hv⟩
      · exact hfix f hf'
    · apply ih_out fixed (v :: forbid) hfix _ htout
      intro f hf hflt
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact hv
      · exact hforb f hf' hflt

private lemma actMask26_inj (s : ℕ) (refl : Bool) (x y : ℕ) (hx : x < 2 ^ 26) (hy : y < 2 ^ 26)
    (heq : actMask26 s refl x = actMask26 s refl y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro d
  by_cases hd : d < 26
  · have h := congrArg (fun n => n.testBit (actDir s refl d)) heq
    rw [actMask26_testBit s refl x _ (actDir_lt s refl d),
      actMask26_testBit s refl y _ (actDir_lt s refl d),
      invActDir_actDir s refl d hd] at h
    exact h
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))]

private def checkOrb0BM (n : ℕ) (mBM rBM : BMap ℕ) (orb0 : Array ℕ) : Bool :=
  (orb0.size == 26) && Nat.ble 26 n && Nat.ble n 512 &&
  ((List.range n).all fun i =>
    let j := BMap.get 0 9 rBM i
    Nat.blt j n && (rot1 (BMap.get 0 9 mBM i) == BMap.get 0 9 mBM j)) &&
  ((List.range 26).all fun i =>
    actMask26 (orb0.getD i 0) false (BMap.get 0 9 mBM i) == BMap.get 0 9 mBM 0)

private lemma grade_bound_simd {N target : ℕ} (T : TBClique N)
    (hinjT : Function.Injective T.mask) (masks : Array ℕ)
    (rawCores : Array (List ℕ × List (ℕ × ℕ × ℕ) × ℕ × ℕ))
    (coreProvs : Array (List ℕ × ℕ × ℕ × ℕ × Bool))
    (canonIS : Array (List ℕ)) (clqs : Array (List ℕ × List ℕ))
    (orb0 rot1Idx : Array ℕ)
    (mBM cisPk : BMap ℕ) (cpBM : BMap (List ℕ)) (clqPk : BMap (ℕ × List ℕ)) (rBM : BMap ℕ)
    (tree_no0 tree_v0 : ProofTree)
    (hmBM_def : mBM = BMap.ofList 9 0 masks.toList)
    (hcisPk_def : cisPk = BMap.ofList 9 0 (canonIS.toList.map packSet))
    (hcpBM_def : cpBM = BMap.ofList 9 [] (coreProvs.toList.map Prod.fst))
    (hclqPk_def : clqPk = BMap.ofList 9 (0, []) (clqs.toList.map (fun p => (packSet p.1, p.2))))
    (_hrBM_def : rBM = BMap.ofList 9 0 rot1Idx.toList)
    (hsz_cis : canonIS.size ≤ 512) (hsz_cp : coreProvs.size ≤ 512) (hsz_clq : clqs.size ≤ 512)
    (hnd : nodupFast masks.toList = true)
    (hmlt : masks.toList.all (fun m => Nat.blt m 67108864) = true)
    (hraw : checkRawCores rawCores = true)
    (hcp : checkCoreProvsBM masks.size mBM rawCores coreProvs = true)
    (hcis : checkCanonISBM masks.size mBM canonIS = true)
    (hclqs : checkClqsStaticBM masks.size mBM clqs = true)
    (horb0 : checkOrb0BM masks.size mBM rBM orb0 = true)
    (ht0 : checkTreeSIMD masks.size canonIS.size coreProvs.size clqs.size mBM cisPk cpBM clqPk target tree_no0 [] (List.range 26) = true)
    (ht1 : checkTreeSIMD masks.size canonIS.size coreProvs.size clqs.size mBM cisPk cpBM clqPk target tree_v0 [0] [] = true) :
    (Finset.univ.filter fun u : Fin N => T.mask u ∈ masks.toList).card ≤ target := by
  classical
  have hnd' : masks.toList.Nodup := nodup_of_nodupFast _ hnd
  have hmlt' : ∀ i < masks.size, masks[i]! < 2 ^ 26 := by
    intro i hi
    rw [List.all_eq_true] at hmlt
    have h1 := lt_of_blt (hmlt masks[i] (by rw [← Array.mem_def]; exact Array.getElem_mem hi))
    have h26 : (2 ^ 26 : ℕ) = 67108864 := by decide
    simpa [hi, h26] using h1
  let U : Finset (Fin N) := Finset.univ.filter fun u => T.mask u ∈ masks.toList
  let S : Finset (Fin masks.size) := Finset.univ.filter fun v => ∃ u : Fin N, T.mask u = masks[v.val]'v.isLt
  have hR : GradeReal T masks S := ⟨fun v hv => (Finset.mem_filter.mp hv).2⟩
  have horb0' := horb0
  unfold checkOrb0BM at horb0'
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at horb0'
  rcases horb0' with ⟨⟨⟨⟨_, h26_b⟩, hsz_b⟩, hrot_all⟩, hmap0_all⟩
  have h26 : 26 ≤ masks.size := Nat.le_of_ble_eq_true h26_b
  have hsz : masks.size ≤ 512 := Nat.le_of_ble_eq_true hsz_b
  have hmBM_get : ∀ v < masks.size, BMap.get 0 9 mBM v = masks.getD v 0 := by
    intro v hv; rw [hmBM_def, BMap.get_ofList 9 0 masks.toList (by simpa using hsz) v (by omega)]
    simp [Array.getD, hv, List.getD_eq_getElem?_getD]
  have hcisPk_get : ∀ rid (h : rid < canonIS.size), BMap.get 0 9 cisPk rid = packSet canonIS[rid] := by
    intro rid hrid
    rw [hcisPk_def, BMap.get_ofList 9 0 (canonIS.toList.map packSet) (by simpa using hsz_cis) rid (by omega)]
    have hltL : rid < (canonIS.toList.map packSet).length := by simpa using hrid
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltL]; simp
  have hcpBM_get : ∀ rid (h : rid < coreProvs.size), BMap.get [] 9 cpBM rid = (coreProvs[rid]).1 := by
    intro rid hrid
    rw [hcpBM_def, BMap.get_ofList 9 [] (coreProvs.toList.map Prod.fst) (by simpa using hsz_cp) rid (by omega)]
    have hltL : rid < (coreProvs.toList.map Prod.fst).length := by simpa using hrid
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltL]; simp
  have hclqPk_get : ∀ rid (h : rid < clqs.size), BMap.get (0, []) 9 clqPk rid = (packSet (clqs[rid]).1, (clqs[rid]).2) := by
    intro rid hrid
    rw [hclqPk_def, BMap.get_ofList 9 (0, []) (clqs.toList.map (fun p => (packSet p.1, p.2))) (by simpa using hsz_clq) rid (by omega)]
    have hltL : rid < (clqs.toList.map (fun p => (packSet p.1, p.2))).length := by simpa using hrid
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltL]; simp
  have hU_le_S : U.card ≤ S.card := by
    have hex : ∀ u ∈ U, ∃ v : Fin masks.size, T.mask u = masks[v.val]'v.isLt := by
      intro u hu
      have hmem : T.mask u ∈ masks.toList := (Finset.mem_filter.mp hu).2
      rcases List.mem_iff_getElem.mp hmem with ⟨i, hi, hget⟩
      have hi' : i < masks.size := by simpa using hi
      exact ⟨⟨i, hi'⟩, hget.symm⟩
    refine Finset.card_le_card_of_injOn (fun u => if h : u ∈ U then (hex u h).choose else ⟨0, by omega⟩) ?_ ?_
    · intro u hu
      have hu' : u ∈ U := Finset.mem_coe.mp hu
      dsimp only; rw [dif_pos hu']
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, (hex u hu').choose_spec⟩⟩)
    · intro u1 hu1 u2 hu2 heq
      have hu1' : u1 ∈ U := Finset.mem_coe.mp hu1
      have hu2' : u2 ∈ U := Finset.mem_coe.mp hu2
      dsimp only at heq; rw [dif_pos hu1', dif_pos hu2'] at heq
      have h1 := (hex u1 hu1').choose_spec
      have h2 := (hex u2 hu2').choose_spec
      exact hinjT (h1.trans (heq ▸ h2.symm))
  have hrot1_closed : ∀ v : Fin masks.size, ∃ w : Fin masks.size,
      rot1 (masks[v.val]'v.isLt) = masks[w.val]'w.isLt := by
    intro v
    rcases hrot_all v.val v.isLt with ⟨hjlt_b, hreq⟩
    have hjlt : BMap.get 0 9 rBM v.val < masks.size := lt_of_blt hjlt_b
    set j := BMap.get 0 9 rBM v.val
    rw [hmBM_get v.val v.isLt, hmBM_get j hjlt] at hreq
    refine ⟨⟨j, hjlt⟩, ?_⟩
    simpa [Array.getD, v.isLt, hjlt] using hreq
  have hrots_closed : ∀ (s : ℕ) (v : Fin masks.size), ∃ w : Fin masks.size,
      actMask26 s false (masks[v.val]'v.isLt) = masks[w.val]'w.isLt := by
    intro s
    induction s with
    | zero =>
      intro v; refine ⟨v, actMask26_zero _ ?_⟩
      simpa [v.isLt] using hmlt' v.val v.isLt
    | succ s ih =>
      intro v
      rcases ih v with ⟨w, hw⟩
      rcases hrot1_closed w with ⟨w', hw'⟩
      refine ⟨w', ?_⟩; rw [actMask26_succ, hw, hw']
  have hS_le : S.card ≤ target := by
    by_cases hhit : ∃ i : Fin 26, (⟨i.val, by omega⟩ : Fin masks.size) ∈ S
    · rcases hhit with ⟨i, hiS⟩
      have hmap0 := hmap0_all i.val i.isLt
      set s := orb0.getD i.val 0
      rw [hmBM_get i.val (by omega), hmBM_get 0 (by omega)] at hmap0
      let T' := actTBClique s false T
      let S' : Finset (Fin masks.size) := Finset.univ.filter fun v => ∃ u : Fin N, T'.mask u = masks[v.val]'v.isLt
      have hR' : GradeReal T' masks S' := ⟨fun v hv => (Finset.mem_filter.mp hv).2⟩
      have hS_le_S' : S.card ≤ S'.card := by
        have hstep := hrots_closed s
        refine Finset.card_le_card_of_injOn (fun v => (hstep v).choose) ?_ ?_
        · intro v hv
          rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2 with ⟨u, hu⟩
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, ?_⟩⟩)
          dsimp only [T', actTBClique]; rw [hu]; exact (hstep v).choose_spec
        · intro v1 _ v2 _ heq
          dsimp only at heq
          have hm1 : actMask26 s false (masks[v1.val]'v1.isLt) = actMask26 s false (masks[v2.val]'v2.isLt) := by
            rw [(hstep v1).choose_spec, (hstep v2).choose_spec, heq]
          have hlt1 : masks[v1.val]'v1.isLt < 2 ^ 26 := by simpa [v1.isLt] using hmlt' v1.val v1.isLt
          have hlt2 : masks[v2.val]'v2.isLt < 2 ^ 26 := by simpa [v2.isLt] using hmlt' v2.val v2.isLt
          have hmeq := actMask26_inj s false _ _ hlt1 hlt2 hm1
          have hlt1L : v1.val < masks.toList.length := by simp [v1.isLt]
          have hlt2L : v2.val < masks.toList.length := by simp [v2.isLt]
          have hmeqL : masks.toList[v1.val]'hlt1L = masks.toList[v2.val]'hlt2L := hmeq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnd').mp hmeqL)
      have h0in : (⟨0, by omega⟩ : Fin masks.size) ∈ S' := by
        rcases (Finset.mem_filter.mp hiS).2 with ⟨u, hu⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, ?_⟩⟩
        dsimp only [T', actTBClique]
        have hgi : masks.getD i.val 0 = masks[i.val]'(by omega) := by simp [Array.getD, show i.val < masks.size by omega]
        have hg0 : masks.getD 0 0 = masks[0]'(by omega) := by simp [Array.getD, show 0 < masks.size by omega]
        rw [hu, ← hgi, hmap0, hg0]
      have hS'_le : S'.card ≤ target := by
        apply checkTreeSIMD_sound hR' hnd' hmlt' hsz hmBM_get hcisPk_get hcpBM_get hclqPk_get hraw hcp hcis hclqs tree_v0 [0] [] _ _ ht1
        · intro f hf
          simp only [List.mem_singleton] at hf; subst hf; exact ⟨by omega, h0in⟩
        · intro f hf; simp at hf
      exact hS_le_S'.trans hS'_le
    · push Not at hhit
      apply checkTreeSIMD_sound hR hnd' hmlt' hsz hmBM_get hcisPk_get hcpBM_get hclqPk_get hraw hcp hcis hclqs tree_no0 [] (List.range 26) _ _ ht0
      · intro f hf; simp at hf
      · intro f hf hflt
        rw [List.mem_range] at hf; exact hhit ⟨f, hf⟩
  exact hU_le_S.trans hS_le

private lemma grade1_card_le {N : ℕ} (T : TBClique N) (hinjT : Function.Injective T.mask)
    (pairs : List (ℕ × ℕ)) (hinc : pairs.all (fun p => !pairCompat p.1 p.2) = true) :
    (Finset.univ.filter fun u : Fin N => ∃ p ∈ pairs, T.mask u = p.1 ∨ T.mask u = p.2).card ≤ pairs.length := by
  classical
  induction pairs with
  | nil => simp
  | cons p tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hinc
    have hsplit : (Finset.univ.filter fun u : Fin N => ∃ q ∈ p :: tl, T.mask u = q.1 ∨ T.mask u = q.2) ⊆
        (Finset.univ.filter fun u : Fin N => T.mask u = p.1 ∨ T.mask u = p.2) ∪
        (Finset.univ.filter fun u : Fin N => ∃ q ∈ tl, T.mask u = q.1 ∨ T.mask u = q.2) := by
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨q, hq, hqm⟩
      rw [Finset.mem_union]
      rcases List.mem_cons.mp hq with rfl | hq'
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hqm⟩
      · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨q, hq', hqm⟩⟩
    have hp_le : (Finset.univ.filter fun u : Fin N => T.mask u = p.1 ∨ T.mask u = p.2).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro u1 hu1 u2 hu2
      by_contra hne
      have h1 := (Finset.mem_filter.mp hu1).2
      have h2 := (Finset.mem_filter.mp hu2).2
      have hmem := T.hmem u1 u2 hne
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hne (hinjT (h1.trans h2.symm))
      · have hzero : pairMask p.1 p.2 = 0 := by
          by_contra hnz
          have hc := (pairCompat_iff p.1 p.2 (h1 ▸ T.hlt u1) (h2 ▸ T.hlt u2)).mpr hnz
          rw [hinc.1] at hc; exact Bool.false_ne_true hc
        rw [h1, h2, hzero, Nat.zero_testBit] at hmem
        exact Bool.false_ne_true hmem
      · have hzero : pairMask p.1 p.2 = 0 := by
          by_contra hnz
          have hc := (pairCompat_iff p.1 p.2 (h2 ▸ T.hlt u2) (h1 ▸ T.hlt u1)).mpr hnz
          rw [hinc.1] at hc; exact Bool.false_ne_true hc
        have hsym := pairMask_eq_zero_symm p.1 p.2 (h2 ▸ T.hlt u2) (h1 ▸ T.hlt u1) hzero
        rw [h1, h2, hsym, Nat.zero_testBit] at hmem
        exact Bool.false_ne_true hmem
      · exact hne (hinjT (h1.trans h2.symm))
    calc (Finset.univ.filter fun u : Fin N => ∃ q ∈ p :: tl, T.mask u = q.1 ∨ T.mask u = q.2).card
        ≤ ((Finset.univ.filter fun u : Fin N => T.mask u = p.1 ∨ T.mask u = p.2) ∪
           (Finset.univ.filter fun u : Fin N => ∃ q ∈ tl, T.mask u = q.1 ∨ T.mask u = q.2)).card :=
          Finset.card_le_card hsplit
      _ ≤ (Finset.univ.filter fun u : Fin N => T.mask u = p.1 ∨ T.mask u = p.2).card +
          (Finset.univ.filter fun u : Fin N => ∃ q ∈ tl, T.mask u = q.1 ∨ T.mask u = q.2).card :=
          Finset.card_union_le _ _
      _ ≤ 1 + tl.length := Nat.add_le_add hp_le (ih hinc.2)
      _ = (p :: tl).length := by simp [Nat.add_comm]

private def coverOne (pairs1 : List (ℕ × ℕ)) (bst3 bst5 : NatBST) (c : ℕ) : Bool :=
  if !valid13 c then true
  else
    let m := mask26 c
    bst3.contains m || bst5.contains m || pairs1.any (fun p => m == p.1 || m == p.2)

private lemma tb_bound_from_grades {N : ℕ} (a : Fin N → Fin N → Fin 13)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 12))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 12))
    (pairs1 : List (ℕ × ℕ)) (masks3 masks5 : Array ℕ) (bst3 bst5 : NatBST)
    (hbst3 : bst3 = NatBST.ofList masks3.toList)
    (hbst5 : bst5 = NatBST.ofList masks5.toList)
    (hpairs1_len : pairs1.length = 13)
    (hpairs1_inc : pairs1.all (fun p => !pairCompat p.1 p.2) = true)
    (hcover : allRange (coverOne pairs1 bst3 bst5) 13 0 = true)
    (hbound3 : ∀ (T : TBClique N), Function.Injective T.mask →
      (Finset.univ.filter fun u : Fin N => T.mask u ∈ masks3.toList).card ≤ 50)
    (hbound5 : ∀ (T : TBClique N), Function.Injective T.mask →
      (Finset.univ.filter fun u : Fin N => T.mask u ∈ masks5.toList).card ≤ 17) :
    N ≤ 80 := by
  classical
  rcases mkTBClique13 a hTB hNZ hWAR hWAL with ⟨T, hTval⟩
  have hinjT : Function.Injective T.mask := by
    intro i j hij
    by_contra hne
    rcases hTval i with ⟨c, _, hc⟩
    have hmem := T.hmem i j hne
    rw [← hij, hc, pairMask_mask26_self c, Nat.zero_testBit] at hmem
    exact Bool.false_ne_true hmem
  let U1 : Finset (Fin N) := Finset.univ.filter fun u => ∃ p ∈ pairs1, T.mask u = p.1 ∨ T.mask u = p.2
  let U3 : Finset (Fin N) := Finset.univ.filter fun u => T.mask u ∈ masks3.toList
  let U5 : Finset (Fin N) := Finset.univ.filter fun u => T.mask u ∈ masks5.toList
  have hunion : (Finset.univ : Finset (Fin N)) ⊆ (U1 ∪ U3) ∪ U5 := by
    intro u _
    rcases hTval u with ⟨c, hvc, hcm⟩
    have hcov := allRange_spec _ 13 0 c.val hcover (Nat.zero_le _) (by simp [c.isLt])
    unfold coverOne at hcov
    rw [hvc] at hcov
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hcov
    rw [Finset.mem_union, Finset.mem_union]
    rcases hcov with (h3 | h5) | h1
    · left; right
      rw [hbst3] at h3
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcm ▸ NatBST.contains_ofList_mem _ _ h3⟩
    · right
      rw [hbst5] at h5
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcm ▸ NatBST.contains_ofList_mem _ _ h5⟩
    · left; left
      rcases h1 with ⟨p, hp, hpm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨p, hp, hcm ▸ hpm⟩⟩
  have h1 : U1.card ≤ pairs1.length := grade1_card_le T hinjT pairs1 hpairs1_inc
  have h3 : U3.card ≤ 50 := hbound3 T hinjT
  have h5 : U5.card ≤ 17 := hbound5 T hinjT
  have hN : N = (Finset.univ : Finset (Fin N)).card := by simp
  have hcard : (Finset.univ : Finset (Fin N)).card ≤ U1.card + U3.card + U5.card :=
    (Finset.card_le_card hunion).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega



/-! ### Section 7: `n = 7` (`M = 13`, `N ≤ 80`) Certificate Data & Pure-Kernel Verification -/

private lemma checkTreeSIMD_branch (n cisSz cpSz clqSz : ℕ) (mBM cisPk : BMap ℕ)
    (cpBM : BMap (List ℕ)) (clqPk : BMap (ℕ × List ℕ))
    (target v : ℕ) (tin tout : ProofTree) (fixed forbid : List ℕ)
    (hv : Nat.blt v n = true)
    (h1 : checkTreeSIMD n cisSz cpSz clqSz mBM cisPk cpBM clqPk target tin (v :: fixed) forbid = true)
    (h2 : checkTreeSIMD n cisSz cpSz clqSz mBM cisPk cpBM clqPk target tout fixed (v :: forbid) = true) :
    checkTreeSIMD n cisSz cpSz clqSz mBM cisPk cpBM clqPk target (.branch v tin tout) fixed forbid = true := by
  simp [checkTreeSIMD, hv, h1, h2]

private def pairs1 : List (ℕ × ℕ) :=
  [(4095, 8190), (16380, 32760), (65520, 131040), (262080, 524160), (1048320, 2096640), (4193280, 8386560), (16773120, 33546240), (67092480, 67076097), (67043331, 66977799), (66846735, 66584607), (66060351, 65011839), (62914815, 58720767), (50332671, 33556479)]

private lemma pairs1_len : pairs1.length = 13 := rfl
private lemma pairs1_inc : pairs1.all (fun p => !pairCompat p.1 p.2) = true := rfl

-- Grade 3 certificate data (312 masks, target = 50)
set_option maxRecDepth 8192 in
private def masks3 : Array ℕ := #[
  33431556, 66863112, 66617361, 66125859, 65142855, 63176847, 59244831, 18866688, 51380799, 16786428, 37733376, 35652735,
  33572856, 16715778, 9433344, 8393214, 8357889, 4716672, 4196607, 2358336, 1179168, 589584, 294792, 147396,
  73698, 36849, 33316872, 33300492, 33087504, 66633744, 33054744, 66600984, 33038364, 32628768, 66175008, 66158625,
  32563248, 66109488, 66093105, 32530488, 66076728, 32514108, 31711296, 65257536, 65241153, 65208387, 31580256, 65126496,
  65110113, 65077347, 31514736, 65060976, 65044593, 31481976, 65028216, 31465596, 29876352, 63422592, 63406209, 63373443,
  63307911, 29614272, 63160512, 63144129, 63111363, 63045831, 29483232, 63029472, 63013089, 62980323, 29417712, 62963952,
  62947569, 29384952, 62931192, 29368572, 26206464, 59752704, 59736321, 59703555, 59638023, 59506959, 25682304, 59228544,
  59212161, 59179395, 59113863, 58982799, 25420224, 58966464, 58950081, 58917315, 58851783, 25289184, 58835424, 58819041,
  58786275, 25223664, 58769904, 58753521, 25190904, 58737144, 25174524, 52412928, 52396545, 52363779, 52298247, 52167183,
  51905055, 17818368, 51364608, 51348225, 51315459, 51249927, 51118863, 50856735, 17294208, 50840448, 50824065, 50791299,
  50725767, 50594703, 17032128, 50578368, 50561985, 50529219, 50463687, 16901088, 50447328, 50430945, 50398179, 16835568,
  50381808, 50365425, 16802808, 50349048, 37716993, 37684227, 37618695, 37487631, 37225503, 36701247, 35636736, 35620353,
  35587587, 35522055, 35390991, 35128863, 34604607, 34588416, 34572033, 34539267, 34473735, 34342671, 34080543, 34064256,
  34047873, 34015107, 33949575, 33818511, 33802176, 33785793, 33753027, 33687495, 33671136, 33654753, 33621987, 33605616,
  33589233, 16658436, 16650246, 16543752, 16527372, 16519182, 16314384, 16281624, 16265244, 16257054, 15855648, 15790128,
  15757368, 15740988, 15732798, 14938176, 14807136, 14741616, 14708856, 14692476, 14684286, 13103232, 12841152, 12710112,
  12644592, 12611832, 12595452, 12587262, 8909184, 8647104, 8516064, 8450544, 8417784, 8401404, 8329218, 8325123,
  8271876, 8263686, 8259591, 8157192, 8140812, 8132622, 8128527, 7927824, 7895064, 7878684, 7870494, 7866399,
  7469088, 7403568, 7370808, 7354428, 7346238, 7342143, 6551616, 6420576, 6355056, 6322296, 6305916, 6297726,
  6293631, 4454592, 4323552, 4258032, 4225272, 4208892, 4200702, 4164609, 4135938, 4131843, 4078596, 4070406,
  4066311, 3963912, 3947532, 3939342, 3935247, 3734544, 3701784, 3685404, 3677214, 3673119, 3275808, 3210288,
  3177528, 3161148, 3152958, 3148863, 2227296, 2161776, 2129016, 2112636, 2104446, 2100351, 2067969, 2039298,
  2035203, 1981956, 1973766, 1969671, 1867272, 1850892, 1842702, 1838607, 1637904, 1605144, 1588764, 1580574,
  1576479, 1113648, 1080888, 1064508, 1056318, 1052223, 1019649, 990978, 986883, 933636, 925446, 921351,
  818952, 802572, 794382, 790287, 556824, 540444, 532254, 528159, 495489, 466818, 462723, 409476,
  401286, 397191, 278412, 270222, 266127, 233409, 204738, 200643, 139206, 135111, 102369, 69603
]
private def rawCores3 : Array (List ℕ × List (ℕ × ℕ × ℕ) × ℕ × ℕ) := #[
  ([65241153,31580256,65044593,31481976,29876352,59212161,58819041,58737144], [(0,3,2),(0,7,2),(1,5,0),(1,5,4),(1,6,5),(1,7,5),(2,4,0),(2,5,0),(3,5,0),(3,5,1),(3,5,2),(3,5,7),(3,6,1),(3,6,2),(3,6,5)], 3, 6),
  ([66076728,63373443,63160512,62980323,62963952,29368572,59752704,52363779,15740988], [(0,3,4),(0,7,6),(1,4,3),(1,8,5),(2,7,1),(2,7,6),(2,8,0),(2,8,5),(3,6,1),(3,8,0),(3,8,5),(4,7,0),(4,7,3),(4,8,0),(4,8,5),(5,7,0),(6,8,0),(6,8,2),(6,8,7),(7,4,8),(7,5,4),(7,8,0),(8,1,4),(8,1,6),(8,2,1),(8,3,2),(8,3,4)], 8, 3),
  ([66125859,66109488,65257536,63111363,62947569], [(1,3,0),(1,3,2),(1,3,4)], 1, 3)
]
set_option maxRecDepth 8192 in
private def coreProvs3 : Array (List ℕ × ℕ × ℕ × ℕ × Bool) := #[
  ([28,32,42,140,145,206,212,214,216], 1, 1, 3, false),
  ([52,53,93,95,101,200,225,230], 1, 0, 18, false),
  ([92,93,95,116,156,158,164,166], 1, 0, 16, false),
  ([140,145,154,158,206,214,275,303], 1, 0, 22, false),
  ([44,46,52,53,56,84,95,101], 1, 0, 0, false),
  ([33,44,56,84,116,156,262,266,297], 1, 1, 14, true),
  ([52,53,80,84,92,95,101,104,138], 1, 1, 25, false),
  ([52,53,95,101,188,225,260,278,294], 1, 1, 2, true),
  ([204,212,225,260,266,268,275,278], 1, 0, 12, false),
  ([28,46,106,140,204,206,212,214,216], 1, 1, 18, true),
  ([32,54,154,158,188,214,260,275,303], 1, 1, 21, false),
  ([44,46,56,84,104,156,262,265,297], 1, 1, 7, false),
  ([156,232,260,262,266,268,275,278,297], 1, 1, 13, false),
  ([0,30,177,205,207], 1, 2, 3, false),
  ([24,163,165,296,300], 1, 2, 15, false),
  ([22,265,273,294,300], 1, 2, 13, false),
  ([44,52,55,80,84,95,101,104,145], 1, 1, 22, true),
  ([80,84,104,145,204,206,211,266,268], 1, 1, 5, false),
  ([92,93,95,159,164,166,200,225,230], 1, 1, 17, false),
  ([11,147,215,227,280], 1, 2, 21, false),
  ([80,84,92,95,104,145,158,166], 1, 0, 24, false),
  ([28,46,56,93,116,164,212,216,296], 1, 1, 9, false),
  ([92,93,95,101,158,166,200,230,258], 1, 1, 4, true),
  ([17,42,82,198,223], 1, 2, 9, false),
  ([92,95,140,145,154,158,166,177,206], 1, 1, 23, false),
  ([2,30,33,48,54], 1, 2, 1, false),
  ([58,80,104,145,204,212,262,266,268], 1, 1, 16, true),
  ([127,200,204,212,216,225,230,266,268], 1, 1, 11, false),
  ([7,78,82,143,155], 1, 2, 7, false),
  ([12,99,100,127,165], 1, 2, 17, false),
  ([16,138,143,205,263], 1, 2, 5, false),
  ([32,44,46,52,53,56,78,188,214], 1, 1, 1, false),
  ([15,55,100,227,232], 1, 2, 19, false),
  ([28,46,93,116,156,164,207,216,230], 1, 1, 12, true),
  ([80,92,99,140,145,158,166,206,214], 1, 1, 24, true),
  ([28,46,93,200,212,216,225,230], 1, 0, 10, false),
  ([44,46,56,84,93,116,156,164], 1, 0, 8, false),
  ([80,84,104,145,156,262,266,297], 1, 0, 6, false),
  ([52,53,96,101,200,225,260,275,278], 1, 1, 19, false),
  ([116,154,156,158,164,166,198,275,303], 1, 1, 6, true),
  ([20,211,223,258,273], 1, 2, 11, false),
  ([6,86,106,147,159], 1, 2, 23, false),
  ([28,32,44,46,53,56,84,188,215], 1, 1, 20, true),
  ([4,48,58,86,96], 1, 2, 25, false),
  ([93,116,154,156,158,164,280,297,303], 1, 1, 15, false),
  ([93,200,204,212,225,230,263,268,278], 1, 1, 10, true),
  ([155,225,260,262,266,275,278,297,303], 1, 1, 8, true)
]
set_option maxRecDepth 8192 in
private def canonIS3 : Array (List ℕ) := #[
  [0,13,169,170],
  [0,1,26,27],
  [1,2,29,31],
  [2,3,35,38],
  [3,4,45,49],
  [4,5,60,65],
  [5,6,81,87],
  [7,14,76,109],
  [6,8,108,115],
  [9,15,102,201],
  [7,10,103,142],
  [8,11,141,148],
  [9,12,134,135],
  [13,16,202,203],
  [14,17,189,196],
  [15,18,195,234],
  [10,16,136,235],
  [17,19,222,229],
  [11,18,228,261],
  [19,20,250,256],
  [20,21,272,277],
  [21,22,288,292],
  [22,23,299,302],
  [23,24,306,308],
  [24,25,310,311],
  [12,25,167,168],
  [0,26,27,169,171,172],
  [0,27,169,170,172,173],
  [26,28,30,171,174,175],
  [1,26,28,29,30,31],
  [26,27,30,32,171,172,175,176],
  [1,26,27,30,31,32],
  [27,32,172,173,176,177],
  [28,33,36,174,178,179],
  [28,29,33,34,36,37],
  [2,29,34,35,37,38],
  [28,30,36,39,174,175,179,180],
  [28,29,30,31,36,37,39,40],
  [2,29,31,37,38,40],
  [30,32,39,41,175,176,180,181],
  [30,31,32,39,40,41],
  [32,41,176,177,181,182],
  [33,42,46,178,183,184],
  [33,34,42,43,46,47],
  [34,35,43,44,47,48],
  [3,35,44,45,48,49],
  [33,36,46,50,178,179,184,185],
  [33,34,36,37,46,47,50,51],
  [34,35,37,38,47,48,51,52],
  [3,35,38,48,49,52],
  [36,39,50,53,179,180,185,186],
  [36,37,39,40,50,51,53,54],
  [37,38,40,51,52,54],
  [39,41,53,55,180,181,186,187],
  [39,40,41,53,54,55],
  [41,55,181,182,187,188],
  [42,56,61,183,189,190],
  [42,43,56,57,61,62],
  [43,44,57,58,62,63],
  [44,45,58,59,63,64],
  [4,45,59,60,64,65],
  [42,46,61,66,183,184,190,191],
  [42,43,46,47,61,62,66,67],
  [43,44,47,48,62,63,67,68],
  [44,45,48,49,63,64,68,69],
  [4,45,49,64,65,69],
  [46,50,66,70,184,185,191,192],
  [46,47,50,51,66,67,70,71],
  [47,48,51,52,67,68,71,72],
  [48,49,52,68,69,72],
  [50,53,70,73,185,186,192,193],
  [50,51,53,54,70,71,73,74],
  [51,52,54,71,72,74],
  [53,55,73,75,186,187,193,194],
  [53,54,55,73,74,75],
  [55,75,187,188,194,195],
  [14,56,76,82,189,196],
  [56,57,76,77,82,83],
  [57,58,77,78,83,84],
  [58,59,78,79,84,85],
  [59,60,79,80,85,86],
  [5,60,80,81,86,87],
  [56,61,82,88,189,190,196,197],
  [56,57,61,62,82,83,88,89],
  [57,58,62,63,83,84,89,90],
  [58,59,63,64,84,85,90,91],
  [59,60,64,65,85,86,91,92],
  [5,60,65,86,87,92],
  [61,66,88,93,190,191,197,198],
  [61,62,66,67,88,89,93,94],
  [62,63,67,68,89,90,94,95],
  [63,64,68,69,90,91,95,96],
  [64,65,69,91,92,96],
  [66,70,93,97,191,192,198,199],
  [66,67,70,71,93,94,97,98],
  [67,68,71,72,94,95,98,99],
  [68,69,72,95,96,99],
  [70,73,97,100,192,193,199,200],
  [70,71,73,74,97,98,100,101],
  [71,72,74,98,99,101],
  [73,75,100,102,193,194,200,201],
  [73,74,75,100,101,102],
  [15,75,102,194,195,201],
  [7,76,77,103,109,110],
  [77,78,103,104,110,111],
  [78,79,104,105,111,112],
  [79,80,105,106,112,113],
  [80,81,106,107,113,114],
  [6,81,107,108,114,115],
  [14,76,82,109,116,196],
  [76,77,82,83,109,110,116,117],
  [77,78,83,84,110,111,117,118],
  [78,79,84,85,111,112,118,119],
  [79,80,85,86,112,113,119,120],
  [80,81,86,87,113,114,120,121],
  [6,81,87,114,115,121],
  [82,88,116,122,196,197],
  [82,83,88,89,116,117,122,123],
  [83,84,89,90,117,118,123,124],
  [84,85,90,91,118,119,124,125],
  [85,86,91,92,119,120,125,126],
  [86,87,92,120,121,126],
  [88,93,122,127,197,198],
  [88,89,93,94,122,123,127,128],
  [89,90,94,95,123,124,128,129],
  [90,91,95,96,124,125,129,130],
  [91,92,96,125,126,130],
  [93,97,127,131,198,199],
  [93,94,97,98,127,128,131,132],
  [94,95,98,99,128,129,132,133],
  [95,96,99,129,130,133],
  [97,100,131,134,199,200],
  [97,98,100,101,131,132,134,135],
  [98,99,101,132,133,135],
  [9,100,102,134,200,201],
  [9,100,101,102,134,135],
  [10,103,104,136,142,143],
  [104,105,136,137,143,144],
  [105,106,137,138,144,145],
  [106,107,138,139,145,146],
  [107,108,139,140,146,147],
  [8,108,140,141,147,148],
  [7,103,109,110,142,149],
  [103,104,110,111,142,143,149,150],
  [104,105,111,112,143,144,150,151],
  [105,106,112,113,144,145,151,152],
  [106,107,113,114,145,146,152,153],
  [107,108,114,115,146,147,153,154],
  [8,108,115,147,148,154],
  [109,110,116,117,149,155],
  [110,111,117,118,149,150,155,156],
  [111,112,118,119,150,151,156,157],
  [112,113,119,120,151,152,157,158],
  [113,114,120,121,152,153,158,159],
  [114,115,121,153,154,159],
  [116,117,122,123,155,160],
  [117,118,123,124,155,156,160,161],
  [118,119,124,125,156,157,161,162],
  [119,120,125,126,157,158,162,163],
  [120,121,126,158,159,163],
  [122,123,127,128,160,164],
  [123,124,128,129,160,161,164,165],
  [124,125,129,130,161,162,165,166],
  [125,126,130,162,163,166],
  [127,128,131,132,164,167],
  [128,129,132,133,164,165,167,168],
  [129,130,133,165,166,168],
  [12,131,132,134,135,167],
  [12,132,133,135,167,168],
  [13,169,170,202,204,205],
  [13,170,202,203,205,206],
  [169,171,172,204,207,208],
  [169,170,172,173,204,205,208,209],
  [170,173,205,206,209,210],
  [171,174,175,207,211,212],
  [171,172,175,176,207,208,212,213],
  [172,173,176,177,208,209,213,214],
  [173,177,209,210,214,215],
  [174,178,179,211,216,217],
  [174,175,179,180,211,212,217,218],
  [175,176,180,181,212,213,218,219],
  [176,177,181,182,213,214,219,220],
  [177,182,214,215,220,221],
  [178,183,184,216,222,223],
  [178,179,184,185,216,217,223,224],
  [179,180,185,186,217,218,224,225],
  [180,181,186,187,218,219,225,226],
  [181,182,187,188,219,220,226,227],
  [182,188,220,221,227,228],
  [17,183,189,190,222,229],
  [183,184,190,191,222,223,229,230],
  [184,185,191,192,223,224,230,231],
  [185,186,192,193,224,225,231,232],
  [186,187,193,194,225,226,232,233],
  [187,188,194,195,226,227,233,234],
  [18,188,195,227,228,234],
  [17,189,190,196,197,229],
  [190,191,197,198,229,230],
  [191,192,198,199,230,231],
  [192,193,199,200,231,232],
  [193,194,200,201,232,233],
  [15,194,195,201,233,234],
  [16,202,203,235,236,237],
  [16,136,137,203,235,237],
  [202,204,205,236,238,239],
  [202,203,205,206,236,237,239,240],
  [137,138,203,206,237,240],
  [204,207,208,238,241,242],
  [204,205,208,209,238,239,242,243],
  [205,206,209,210,239,240,243,244],
  [138,139,206,210,240,244],
  [207,211,212,241,245,246],
  [207,208,212,213,241,242,246,247],
  [208,209,213,214,242,243,247,248],
  [209,210,214,215,243,244,248,249],
  [139,140,210,215,244,249],
  [211,216,217,245,250,251],
  [211,212,217,218,245,246,251,252],
  [212,213,218,219,246,247,252,253],
  [213,214,219,220,247,248,253,254],
  [214,215,220,221,248,249,254,255],
  [140,141,215,221,249,255],
  [19,216,222,223,250,256],
  [216,217,223,224,250,251,256,257],
  [217,218,224,225,251,252,257,258],
  [218,219,225,226,252,253,258,259],
  [219,220,226,227,253,254,259,260],
  [220,221,227,228,254,255,260,261],
  [11,141,221,228,255,261],
  [19,222,223,229,230,256],
  [223,224,230,231,256,257],
  [224,225,231,232,257,258],
  [225,226,232,233,258,259],
  [226,227,233,234,259,260],
  [18,227,228,234,260,261],
  [10,136,142,143,235,262],
  [235,236,237,262,263,264],
  [136,137,143,144,235,237,262,264],
  [236,238,239,263,265,266],
  [236,237,239,240,263,264,266,267],
  [137,138,144,145,237,240,264,267],
  [238,241,242,265,268,269],
  [238,239,242,243,265,266,269,270],
  [239,240,243,244,266,267,270,271],
  [138,139,145,146,240,244,267,271],
  [241,245,246,268,272,273],
  [241,242,246,247,268,269,273,274],
  [242,243,247,248,269,270,274,275],
  [243,244,248,249,270,271,275,276],
  [139,140,146,147,244,249,271,276],
  [20,245,250,251,272,277],
  [245,246,251,252,272,273,277,278],
  [246,247,252,253,273,274,278,279],
  [247,248,253,254,274,275,279,280],
  [248,249,254,255,275,276,280,281],
  [140,141,147,148,249,255,276,281],
  [20,250,251,256,257,277],
  [251,252,257,258,277,278],
  [252,253,258,259,278,279],
  [253,254,259,260,279,280],
  [254,255,260,261,280,281],
  [11,141,148,255,261,281],
  [142,143,149,150,262,282],
  [262,263,264,282,283,284],
  [143,144,150,151,262,264,282,284],
  [263,265,266,283,285,286],
  [263,264,266,267,283,284,286,287],
  [144,145,151,152,264,267,284,287],
  [265,268,269,285,288,289],
  [265,266,269,270,285,286,289,290],
  [266,267,270,271,286,287,290,291],
  [145,146,152,153,267,271,287,291],
  [21,268,272,273,288,292],
  [268,269,273,274,288,289,292,293],
  [269,270,274,275,289,290,293,294],
  [270,271,275,276,290,291,294,295],
  [146,147,153,154,271,276,291,295],
  [21,272,273,277,278,292],
  [273,274,278,279,292,293],
  [274,275,279,280,293,294],
  [275,276,280,281,294,295],
  [147,148,154,276,281,295],
  [149,150,155,156,282,296],
  [282,283,284,296,297,298],
  [150,151,156,157,282,284,296,298],
  [283,285,286,297,299,300],
  [283,284,286,287,297,298,300,301],
  [151,152,157,158,284,287,298,301],
  [22,285,288,289,299,302],
  [285,286,289,290,299,300,302,303],
  [286,287,290,291,300,301,303,304],
  [152,153,158,159,287,291,301,304],
  [22,288,289,292,293,302],
  [289,290,293,294,302,303],
  [290,291,294,295,303,304],
  [153,154,159,291,295,304],
  [155,156,160,161,296,305],
  [296,297,298,305,306,307],
  [156,157,161,162,296,298,305,307],
  [23,297,299,300,306,308],
  [297,298,300,301,306,307,308,309],
  [157,158,162,163,298,301,307,309],
  [23,299,300,302,303,308],
  [300,301,303,304,308,309],
  [158,159,163,301,304,309],
  [160,161,164,165,305,310],
  [24,305,306,307,310,311],
  [161,162,165,166,305,307,310,311],
  [24,306,307,308,309,311],
  [162,163,166,307,309,311],
  [25,164,165,167,168,310],
  [25,165,166,168,310,311]
]
set_option maxRecDepth 8192 in
private def clqs3 : Array (List ℕ × List ℕ) := #[
  ([79,80,106,107], [158]),
  ([107,146,147,154,295], [158]),
  ([105,144,145,152,287], [156]),
  ([42,56,57,183], [93]),
  ([178,211,216,245], [225]),
  ([59,85,86,92,126], [95]),
  ([283,297,300,301,309], [156]),
  ([55,75,182,188], [225]),
  ([77,78,104,105], [156]),
  ([70,73,100,200,201], [225]),
  ([43,44,58,59], [95]),
  ([203,205,206,239,243], [145]),
  ([121,154,159,295], [145]),
  ([79,80,86,120,121], [145]),
  ([77,82,83,116,122], [156]),
  ([70,97,100,101,135], [95]),
  ([178,216,223,224,257], [212]),
  ([185,216,223,224,250], [212]),
  ([74,97,100,101,131], [95]),
  ([257,258,278,279], [212]),
  ([287,297,300,301,306], [156]),
  ([127,131,160,164], [95]),
  ([78,111,118,119,157], [106]),
  ([116,122,149,155], [84]),
  ([139,140,215,221], [275]),
  ([104,105,143,149,150], [84]),
  ([120,126,151,157,158], [84]),
  ([208,212,213,246,252], [275]),
  ([28,30,39,40,174], [46]),
  ([175,179,180,212,213], [258]),
  ([213,247,248,254,280], [258]),
  ([276,290,294,295,303], [152]),
  ([6,81,87,108,115], [152]),
  ([86,87,92,125,126], [152]),
  ([77,78,84,118,119], [143]),
  ([78,79,84,117,118], [143]),
  ([247,248,270,271,275], [205]),
  ([130,163,166,309], [156]),
  ([109,116,142], [78]),
  ([60,65,91,92,96], [44]),
  ([198,222,229,230], [56]),
  ([106,145,152,153,291], [140]),
  ([35,38,52,54], [28]),
  ([41,53,54,55,181], [28]),
  ([199,200,232,233], [53]),
  ([34,47,48,52,72], [53])
]
private def orb0_3 : Array ℕ := #[0, 25, 24, 23, 22, 21, 20, 4, 19, 15, 3, 18, 14, 1, 5, 16, 2, 6, 17, 7, 8, 9, 10, 11, 12, 13]
set_option maxRecDepth 8192 in
private def rot1_3 : Array ℕ := #[
  1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 16, 18, 25, 0, 7, 9, 13, 14, 15, 17, 19, 20, 21, 22,
  23, 24, 29, 31, 34, 35, 37, 38, 40, 43, 44, 45, 47, 48, 49, 51, 52, 54, 57, 58, 59, 60, 62, 63,
  64, 65, 67, 68, 69, 71, 72, 74, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 89, 90, 91, 92, 94, 95,
  96, 98, 99, 101, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 123, 124, 125,
  126, 128, 129, 130, 132, 133, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152,
  153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 203, 206, 210, 215, 221, 228, 235, 237,
  240, 244, 249, 255, 261, 262, 264, 267, 271, 276, 281, 282, 284, 287, 291, 295, 296, 298, 301, 304, 305, 307, 309, 310,
  311, 26, 27, 28, 30, 32, 33, 36, 39, 41, 42, 46, 50, 53, 55, 56, 61, 66, 70, 73, 75, 76, 82, 88,
  93, 97, 100, 102, 109, 116, 122, 127, 131, 134, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182,
  183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 204, 205, 207, 208,
  209, 211, 212, 213, 214, 216, 217, 218, 219, 220, 222, 223, 224, 225, 226, 227, 229, 230, 231, 232, 233, 234, 236, 238,
  239, 241, 242, 243, 245, 246, 247, 248, 250, 251, 252, 253, 254, 256, 257, 258, 259, 260, 263, 265, 266, 268, 269, 270,
  272, 273, 274, 275, 277, 278, 279, 280, 283, 285, 286, 288, 289, 290, 292, 293, 294, 297, 299, 300, 302, 303, 306, 308
]

private def mBM3 : BMap ℕ := BMap.ofList 9 0 masks3.toList
private def cisPk3 : BMap ℕ := BMap.ofList 9 0 (canonIS3.toList.map packSet)
private def cpBM3 : BMap (List ℕ) := BMap.ofList 9 [] (coreProvs3.toList.map Prod.fst)
private def clqPk3 : BMap (ℕ × List ℕ) := BMap.ofList 9 (0, []) (clqs3.toList.map (fun p => (packSet p.1, p.2)))
private def rBM3 : BMap ℕ := BMap.ofList 9 0 rot1_3.toList
private def bst3 : NatBST := NatBST.ofList masks3.toList

set_option maxRecDepth 16384 in
private def tree3_no0 : ProofTree :=
  .lpLeaf 20 [16488,16492,16500,45176,16508,28804,20620,45204,8344,8352,20644,24744,28844,8368,8376,32960,28868,12488,4308,28888,28892,4320,24804,20712,28908,20720,8440,33024,12548,24840,20748,20756,28956,12576,20776,8492,24880,4404,12600,8512,28996,33096,29008,33112,20836,12648,24944,16756,29052,4480,29068,57744,16800,24996,20904,20908,12720,4532,53688,33216,12744,20940,25040,16860,29156,8680,25068,4592,33268,20988,29192,21004,33296,29212,29216,4644,12844,4656,29236,29240,16956,37444,49740,4688,12904,4716,29296,12916,29304,21116,29312,12940,12944,25236,17048,8860,21152,17060,17064,29356,21168,29364,29380,29384,33484,21200,25300,17112,25320,25332,33528,49920,25352,29452,4880,25364,25368,8988,29476,29480,17200,17204,29496,17212,4936,29516,21328,13140,4952,29532,13160,9068,17268,25464,33660,4996,58252,5008,5012,5016,5020,29600,9124,5032,5040,58292,25528,5060,29640,50128,25556,21468,25568,9192,29676,25588,21500,21504,25604,29704,25612,29716,17432,13340,21540,29736,9264,13368,21568,33860,5196,9300,17500,29792,17508,29800,33904,29812,21628,33924,33932,29840,17556,29848,17564,29856,17580,46256,17592,17600,17608,46284,17616,17620,29912]

set_option maxRecDepth 16384 in
private def tree3_v0_sub0 : ProofTree :=
  .branch 225
    (
    .branch 93
      (
      .branch 158
        (
        .lpLeaf 500 [294920,1318924,1024016,1024020,1024028,1024032,1024036,1024040,1318956,1024060,733252,294988,1904724,147544,1024096,295036,442508,585872,1319060,147616,1466532,880808,585904,1024180,147640,1024188,1024208,1024220,1024228,442620,880924,147752,880940,1024304,1024312,1024316,1024324,1024344,1024404,147880,1024440,1024460,1024536,1024544,1024548,1024552,148016,442956,442960,1024668,1024672,148140,1467060,1172152,295612,295624,295636,295640,1024732,148212,148236,1172240,2048808,295736,1905472,443216,148312,1610588,586592,1024876,1024908,734096,1024916,881576,1024964,1024972,734160,734164,1025000,148460,734192,295924,586744,734208,148496,2049052,295984,734260,295992,148560,148564,1025112,1025120,296036,1025140,1025172,1025196,881848,881864,1025228,148688,1025240,147457,1024005,1024009,147469,880642,585734]
        )
        (
        .lpLeaf 240 [245768,286732,663568,557080,16412,430112,245796,737320,77872,970808,663612,16452,532556,442448,286804,323676,663648,245872,245884,221316,28808,221324,233616,262292,233624,737444,245932,196784,41140,442552,53436,245952,491724,737500,16608,53476,245992,299248,246012,16640,28932,246036,246048,246056,16696,725308,28992,233816,430428,737684,233884,16800,233892,299436,737720,664008,16848,233940,324068,664088,737828,143920,557620,143940,545352,557672,664204,246428,664224,365220,623292,287428,287432,545528,246540,324380,78628,983848,246584,623424,738120,365392,377688,664416,324464,664460,443284,78760,246700,365508,365516,17364,246744,287716,275436,95216,287732,17408,246796,984084,738332,246820,246828,365616,17460,365624,17468,246860,263252,365656,455776,324736,42116,324744,378000,246932,42136,431260,664748,324784,341180,664772,324820,324824,245777,40970,675854,40978]
        )
      )
      (
      .lpLeaf 5000 [6017036,7479312,7479316,5529624,13328412,5201952,978984,15282220,13328432,7155768,13328444,5365828,651340,11219024,6017108,10244184,12193884,13492356,6017160,979088,14467224,13492380,6017184,979108,7803056,5689524,6664384,1302724,3903696,9429208,7479520,10080484,1790188,3252464,2928884,2277636,11542792,5042444,979216,3739924,3903772,3252520,9429304,6017340,2277696,979276,7479644,979296,13328776,6177168,7156120,6177180,11055528,4878764,2601392,979384,1139136,328136,7156172,9429456,9105876,7156192,7156236,3904024,3252764,13656608,979492,4555332,13005388,13005436,7156352,13329040,7156384,4555428,6017720,12354240,7156436,6017756,4555504,4068084,7156492,3904272,6177556,13329176,12354344,8131372,1626928,1954612,11379512,979772,12354368,7156552,13493068,979796,13329244,7156596,13493112,8778636,979860,5854124,13657008,6505412,4555724,2765780,1303516,7480288,3253224,13005808,5202932,5530616,5366784,9753616,5202964,6829092,14955564,7156788,980028,10245188,7480400,3253332,2278488,2765940,4555896,2765952,980100,1467536,6505620,13005976,3740844,7480512,3740872,4555984,20481244,978965,978961,1953817,978973,978977,3903510,8454170,7802910,3903522,3252262,978962,3252266]
      )
    )
    (
    .branch 145
      (
      .lpLeaf 240 [61448,307212,245776,430100,184344,798748,552992,491568,983092,553020,479300,491592,340044,647248,307288,491612,61560,663684,323720,110732,508056,508060,417952,553136,430260,61640,61648,368860,368868,553204,61688,307460,368908,553240,921888,368932,246060,614712,368956,368960,368964,614728,246104,61844,430488,184732,184740,184756,184776,246220,184784,492000,184808,553468,492060,799264,430672,217704,246396,246400,246412,492188,492204,492212,737984,324300,94928,246488,324320,369388,508660,185084,246552,430876,553760,185140,492348,492380,570208,418660,156520,246644,95096,369544,492432,78740,480152,431012,185260,799664,492488,492504,185312,340980,463864,246780,525316,463880,185356,185380,308276,341056,156740,308324,308340,492664,185472,492688,341140,648344,185516,492736,492752,492760,492764,245769,307246,32818,61494,368698,430142]
      )
      (
      .branch 32
        (
        .branch 212
          (
          .lpLeaf 500 [962576,462868,1040408,696348,520224,1544228,1355816,167980,876596,1011768,507964,905284,1380424,520268,1531984,737368,413788,1863812,905356,1147032,962736,815284,188604,274628,774368,954596,139496,631024,327924,311560,905484,651544,1777952,1401124,651564,905528,1012028,131400,61772,414040,549212,8548,508276,852392,1012140,491952,348596,1012152,188868,426448,82388,442848,463332,1352168,1270288,508444,696864,1085988,119344,483892,434764,881232,512612,1077884,701056,74380,2048668,189108,275164,234220,680696,852732,729864,168716,140048,8980,189208,1356572,697120,967464,213804,213808,111416,1655616,1569608,213848,90972,90976,1381232,377716,303992,906108,443272,508816,328596,652196,603056,275380,414648,377792,492488,140236,283620,463860,521212,521220,963592,689168,1041436,320556,1012788,1221692,521280,1532996,414796,62556,844896,1041536,1041544,275600,189588,550040,464028,906412,906440,738512,906452,1164504,890076,188453,274473,139309,188425,61506,241734,274506,1011738,139298,573518]
          )
          (
          .lpLeaf 36 [131080,16396,73744,57364,73752,32796,65568,90152,49196,147504,24628,65592,49212,49216,65604,98376,49228,90192,57428,57436,90244,57480,73904,57524,16576,114896,16600,49372,73952,41188,16616,16628,16632,16644,73992,41228,16664,16668,82212,24884,57656,74044,16704,8524,57688,16732,49556,98712,8608,8612,49576,65964,8624,49588,41400,41424,57828,98792,49660,16908,25120,90660,33324,25144,41548,33360,90724,90764,82604,82612,58056,49892,33520,8948,49912,8956,66312,8976,82716,49952,74536,49972,66364,17220,50004,50012,90976,99180,99188,33664,66436,17292,33684,58264,33700,9132,25520,25524,33728,50116,33736,50124,66512,58324,9176,82928,9216,50180,50188,33808,74780,50212,17456,42056,25676,9296,17500,50272,66660,25716,58500,74888,58508,91280,17560,91308,91344,58580,148696,16409,16433,16442,81994,16466]
          )
        )
        (
        .lpLeaf 1000 [2007048,1757196,1339408,2760724,1171480,1757212,2342944,839716,1757224,1171500,2928688,2261048,585788,86080,585796,2342984,2592844,1089616,2093140,168024,3932252,1421424,585844,585860,336012,1507476,168104,753836,753840,422068,336056,1675452,585920,585924,1421520,1421524,1171672,1507548,2592996,585964,585972,1757440,585996,1507608,1507616,86320,1171768,2343228,504136,336204,1171800,168284,1171808,1757556,1171848,1421716,2679192,504220,586148,1757608,2343340,1757624,586188,922064,168404,586208,2175460,1171944,1171984,336412,1757728,1757732,754224,422452,86584,1004108,168528,168548,1172092,1172096,168588,1757840,1172124,586412,1757872,754360,422588,840384,1340104,1508048,1340116,1340120,1004252,672480,1172196,922356,1422072,422652,1422088,1172236,336656,2343708,1757984,3261224,754476,840496,586552,922428,922436,2593608,336716,504656,586584,1090400,586596,2175860,504704,336772,1422216,586640,922516,1340312,922532,504748,86964,1090488,922560,1258440,1340372,1004504,422876,922592,754660,422888,336876,2175988,2262020,1004552,422924,1340432,2929692,87076,1340460,840752,840756,255032,1590332,922688,422988,169040,504920,169056,2593892,2761844,1172608,169096,1004684,672912,2929812,586904,169116,754864,423100,1758400,169168,1004756,1172696,2929884,585781,585749,671802]
        )
      )
    )

set_option maxRecDepth 16384 in
private def tree3_v0_sub1 : ProofTree :=
  .branch 15
    (
    .branch 5
      (
      .lpLeaf 20 [12304,36904,32812,65592,24640,36936,32844,61520,69720,12380,12388,65664,16516,65680,82072,16540,20648,49324,69812,12472,32960,24776,69852,20708,28952,20764,49440,12584,16692,65852,45388,4436,82272,24964,45468,16804,16820,4536,16828,12768,25116,25120,4656,21044,8764,37440,33348,49736,29260,29264,49748,8792,25192,12908,57972,12920,57980,70272,4744,70300,4772,8880,12992,4804,29404,4832,8932,17128,13040,17140,17144,8960,58140,25384,37676,54064,45880,17212,17220,21320,54092,13136,41812,41820,29536,17256,25456,13172,21372,29568,17284,37768,37772,50068,17304,17312,5048,9160,50124,17360,5084,5092,9204,5112,5116,21508,5128,13324,17428,17432,50204,17440,13348,17448,58416,21568,5188,9288,13388,58456,58464,13428,66696,13456,13464,13472,70820,13492,5308,5320,9420,66768,70876,57406,12374,12330]
      )
      (
      .branch 163
        (
        .lpLeaf 4 [4104,12304,8216,4124,4128,12328,8236,4148,8248,4160,8260,4172,8272,8284,16484,12420,4240,12440,8348,4256,4260,4268,12480,4292,12508,4320,12520,4332,4336,8436,4360,12572,4392,8500,4424,8536,4444,4468,8616,8620,4528,4532,8636,8640,4580,12776,16912,4644,4668,8768,4684,4688,12884,4736,4796,8896,4804,4828,4832,4836,13032,4848,4860,4884,4888,8988,8992,9004,13104,4920,4928,13128,13132,4948,13148,4960,4988,5000,9100,5008,5012,5040,5064,5080,5088,5092,9204,5120,9220,9224,5132,5140,9244,5152,5156,5164,9268,13372,9280,5188,5216,9316,9324,5248,5252,13456,13464,5280,9388,13508,5320,4153]
        )
        (
        .branch 106
          (
          .branch 275
            (
            .lpLeaf 10 [8200,4108,28688,12308,24604,16448,20556,12372,24664,16476,20576,20580,8320,24708,4240,4244,28824,32924,4264,12460,28848,12468,8392,8400,41180,8420,16628,33048,33056,8496,24888,12604,4424,20812,4432,29016,24928,12676,16796,16804,8628,41420,12768,8680,8700,21008,12820,4640,8756,21052,33360,21076,21084,12908,8816,12916,8824,21116,21120,4752,4760,21148,8880,12980,4796,17092,13000,17108,21236,21244,21264,29468,25384,17204,25404,4932,9036,4944,9052,21344,17256,17268,9088,21380,5000,21388,21392,21396,13212,17316,21420,17348,21452,13292,21504,21524,21532,21544,25648,29780,21612,5248,13444,9352,13452,9372,21668,21692,21708,5328,17620,17624,8229,8266]
            )
            (
            .lpLeaf 48 [32776,86032,147484,196640,49192,49208,147520,61516,73808,36948,86104,36956,163940,155760,41104,163992,196772,86184,82092,82100,32956,86208,32964,123080,32984,123100,32992,110824,110832,41244,82208,41256,164148,33084,49492,86364,196960,123268,33160,33208,115136,111076,164368,197180,16980,37480,148076,33392,37496,49788,49792,33436,86696,62152,17116,33504,41700,33512,41708,62200,33548,148240,74524,49964,49968,62260,148284,49988,74576,148312,86880,50020,74600,50028,50036,107400,164752,136084,123804,17316,86960,86988,33764,62440,115708,74756,74764,33812,111644,160816,111672,37956,87124,37976,123996,50276,87148,74876,38016,87176,38040,111772,111780,38068,74936,165068,160976,34012,36925,8234,147542,49242]
            )
          )
          (
          .branch 84
            (
            .branch 165
              (
              .lpLeaf 240 [282640,704532,245788,528416,737320,245804,389172,458816,598084,389192,245836,282704,352340,389208,598108,106612,389240,352384,635012,352396,245908,635032,245916,245932,282800,704692,106684,389332,106712,352476,245984,143588,352504,635144,106776,143644,737568,143660,352560,246088,213336,74076,246148,491912,246164,246184,528812,459184,389556,213448,704996,737768,246268,389668,213556,246332,352832,352852,74344,283256,983708,246440,144052,246468,352968,352976,389848,246504,246508,389876,353016,246528,738076,144172,246576,107316,246584,492348,246592,246600,492368,353112,635744,144232,246656,107400,246668,353168,144276,492440,390052,983984,213952,390088,492496,353240,246756,353256,246772,390136,529404,107520,246788,492552,37932,599092,246844,353344,283716,283740,74848,390248,599148,390260,705660,214144,38032,390292,914588,599228,390352,245789,245854]
              )
              (
              .branch 275
                (
                .lpLeaf 1000 [294924,1171472,3514408,1171500,585780,585784,2928708,1171532,1171536,1171540,1757272,1757276,3805284,2343044,1466508,1757332,2343064,2343068,1757348,295080,1466540,1171632,2633908,1466588,2928880,880884,1466616,295188,3514648,586012,3514656,2343212,3514672,586056,1171804,1466720,295284,586140,881064,4096432,2343368,2048480,586212,2048488,295436,3514896,881200,2929204,3220032,295500,3514964,881248,1172072,586348,295544,2048640,1172108,295580,881316,586428,295616,1467076,1757896,1172176,586456,586472,295660,586484,2343672,586492,295700,3515164,3515180,295728,2343732,295736,1467196,586560,881480,2048848,1758040,1758048,586620,2343808,2048904,1172364,2929552,586648,586656,586660,586668,2343856,295860,881604,881608,2929616,586708,1758188,1758208,1172488,586776,295968,1467428,881704,295980,881712,881728,881748,4097132,2929788,1758340,1172624,2634908,586936,1758396,1467588,2634956,2344144,296152,294977,585797,294985,294945,294974,295010]
                )
                (
                .branch 42
                  (
                  .branch 140
                    (
                    .lpLeaf 3 [12308,12328,4140,4144,4148,4160,12356,8264,4176,4180,4184,8284,8292,4224,8336,12440,4252,12468,4288,4300,8412,8472,8480,4396,4488,12720,12724,12744,12768,12776,8720,8740,4704,4740,4776,4780,4784,4800,4808,4820,4840,4860,13084,4904,4920,4928,4940,4944,4960,4992,4996,9096,9112,5032,9136,9152,5060,9160,5096,9200,13300,5120,5124,5148,5168,5176,5184,9320,9332,9340,5264,9364,5272,13468,5280,5296,5320,5324,9428,5336,4097,4182,4198]
                    )
                    (
                    .lpLeaf 16 [24592,40980,8220,40992,57384,24620,36928,65604,41040,49240,65636,65664,65680,65688,65716,65756,65816,65824,24920,12716,25008,57780,53704,8656,20960,12772,57832,66064,37412,8764,21056,8772,21064,8780,4708,29304,4732,17068,17072,13000,25340,8984,58140,17192,13100,29488,21300,17208,4924,29512,50000,50008,37728,17252,17260,17276,50052,9096,41868,25488,25496,9120,33736,37840,13268,33776,17404,25600,9224,17420,66588,29744,5172,29752,25668,25684,9308,25696,25700,58472,38012,33924,17552,17556,17560,33948,9376,17580,50352,17600,66760,58572,16461,8265,57430]
                    )
                  )
                  (
                  .lpLeaf 500 [598028,622612,692252,905248,786472,1146924,1265728,1146948,905292,548944,598100,1384536,73820,667744,2048100,835712,1454224,598164,1454232,1216676,217256,622764,1429680,622772,1216696,835780,835804,835824,598276,835868,1216800,1216804,1360176,598340,692552,1360224,692596,598440,311724,1147312,25056,1479140,1528336,524824,574000,574008,692796,811584,643652,25160,787028,455264,25188,549480,1266284,787072,123532,74428,598728,525008,25308,385764,549612,668400,905972,905976,455424,1528604,787244,1528624,525108,1217336,525116,312136,25420,1430352,25428,2028376,25436,1430368,1147780,361352,480140,906128,1147800,74652,50112,74692,480208,668644,599016,599024,787452,836612,549900,668688,1504284,549920,549928,1147952,836660,668728,312380,836672,549960,74836,549976,361564,480352,124004,504956,74880,717960,99468,599188,74904,1385628,1385636,668840,599212,74928,668860,1385676,1311952,548945,524350,1265750,430186]
                  )
                )
              )
            )
            (
            .branch 275
              (
              .lpLeaf 30 [32780,73744,8220,57384,16428,106552,49216,57420,49232,41044,57432,65628,16484,8320,73860,32904,8336,90264,82076,32928,8364,8376,82112,16580,73948,16612,8424,57580,41200,65780,33016,8452,24852,114972,8488,41260,82228,8512,16716,74072,24928,8604,8608,106916,8616,74156,33200,8628,16824,8636,33220,90572,33252,82408,8716,8720,16944,49716,49720,8768,57936,57940,16984,25180,8804,49768,33388,17008,57972,33400,17020,41600,33420,107164,49840,33468,74436,41672,41684,107236,8940,8948,49912,8960,8964,8976,8980,8984,107292,49960,25388,33584,41780,66360,41788,9032,17228,33616,50012,50016,17252,17272,9084,107400,17292,107408,50068,17324,33716,50104,9156,50128,33748,9196,17408,99332,17416,74784,66596,9256,9260,58428,83008,50284,9332,9340,25728,42116,42124,9372,66724,74940,50372,9416,50384,25816,83164,8277,8281,8205,16494,8214,98378,8254,57386]
              )
              (
              .branch 198
                (
                .lpLeaf 500 [1073164,978960,421920,466988,1957936,745528,1957952,655428,327756,979024,1073236,979032,94308,561264,794740,655488,422032,282772,979096,1396900,1396904,700592,655544,1351872,700616,282832,655576,327904,934120,1073412,700700,422176,1397036,1306928,422196,700728,1212736,422232,561500,422276,934280,328092,422308,1630640,934332,422340,422344,1073636,1118736,234020,328244,1724984,1397312,422472,840272,94804,512608,283236,94824,1958508,1118836,189052,94852,795276,1073848,283364,656104,94956,561904,328436,422656,1631004,95016,1631024,328500,1631032,422716,95044,561996,1631060,328536,1631068,328544,95076,328552,95084,1074040,656252,701312,1307528,1491856,95148,95156,95168,422860,422864,656340,422872,422888,95228,328704,373764,979976,189452,562192,234520,1631260,422948,234540,422960,1213492,885820,562244,189512,234572,328784,701528,189532,1025120,373860,840812,423024,423032,1074316,423060,423068,795812,1074360,562364,1258700,2049232,1959128,94285,327773,421930]
                )
                (
                .branch 46
                  (
                  .lpLeaf 16 [28680,20492,16408,12316,20512,41000,45100,36916,16440,28736,36932,4168,41040,24660,20568,32860,16480,49252,12400,12432,20628,16536,4252,61604,65732,12504,65768,65776,53544,37168,12596,8512,12620,37216,4484,12680,12700,45476,12712,25008,20920,20924,45512,4556,33248,16872,4604,49680,12832,21040,8768,21068,21076,21080,21084,8800,17000,21100,4724,45696,8844,17048,17052,25252,8876,29372,21192,4812,4816,21220,37608,21228,41712,8964,4876,13072,58140,25392,13108,41784,4924,4928,9032,13132,13136,17236,45912,13148,29536,4972,9076,13176,17296,17300,45976,21424,25524,29624,5064,5068,21456,5076,33752,5092,21480,5104,17404,5120,17412,46088,21516,46096,21528,17444,42028,5168,13364,25668,5192,42060,5220,5224,42092,9336,5248,29828,17548,17552,21652,21660,5284,13480,13484,21684,17596,13504,17604,33996,17616,4181,4185,4193,16498,24598]
                  )
                  (
                  .branch 258
                    (
                    .lpLeaf 100 [65548,147472,184340,73756,335912,409644,225336,184388,225356,196692,147544,147548,344164,389248,82052,196752,131220,278680,16540,4260,262316,184500,147648,12484,73940,315612,147680,82152,12528,65796,315672,94492,250144,20772,225588,184632,65856,37192,147800,336224,74100,65932,111012,74152,410032,111028,115136,45508,225736,37328,37344,184804,336396,344604,74272,225856,262740,148056,37468,66144,111220,148092,373376,66204,144040,21168,33464,17092,164552,90844,74464,90864,226040,21244,4876,74528,185128,226092,226096,148280,164668,119620,131916,82768,144212,246616,127836,82784,4972,21364,316300,164760,111540,74688,66504,189392,33748,164824,95204,164840,168956,21504,95248,300060,111652,234548,148540,214080,111688,300124,148580,345196,197756,66688,66696,263324,66724,197816,148668,345292,263376,66780,65637,143402,36950,163958,40982,16506]
                    )
                    (
                    .branch 30
                      (
                      .lpLeaf 1000 [4096012,49180,2002976,3096616,200748,184368,1945652,2322488,1003584,1777732,184396,1228880,1048660,1957976,1093724,139360,3780708,2457768,819372,319664,819388,2142400,319696,3277020,819424,2597096,1638640,2457860,1638676,319768,2961692,819496,1732912,1503540,1413440,1048900,49480,4051296,49524,319880,364964,364968,958892,2097584,819640,1778108,1958336,3052004,594444,3326480,1262116,684592,1581620,959032,49724,2110016,365128,320080,2277972,365144,2003552,410212,594536,1004140,139896,184956,3097216,139936,397988,746164,3748548,1049288,33492,594652,2048740,819944,791280,230136,819964,914176,33548,275224,3187484,1155884,1762100,1004344,1868604,1200960,275272,914252,1323856,1520468,320348,2143072,1229672,33652,3277704,3277712,2143124,320408,1762224,684980,533432,50108,566216,2823120,820192,1049580,533488,1762296,1172476,2688000,1094660,201736,623628,201744,623636,1336348,201764,230440,50220,1639472,1172532,730168,230460,1823808,820296,1229912,1520732,353380,459880,2339948,1127536,656508,1094784,1823880,398476,533652,1229976,2520220,185512,533676,1230000,517304,140484,3781836,2868432,185560,319593,319585,319597,458814,1183786,684118,729110]
                      )
                      (
                      .lpLeaf 1000 [294924,3514384,1757216,2633768,585780,2342968,1466432,1757252,1466444,2048080,294996,2343000,1466460,1171552,2048100,1466496,2052228,1757328,295060,3805336,2633892,1171624,295084,585912,3805376,295108,585932,1466584,1466592,1171684,1757416,295152,295172,880904,2048284,2634028,295216,1171764,586048,880984,2634076,3219808,586116,1466760,295324,586148,295336,1757612,1466800,1466804,881080,2048444,1171904,1466820,881100,586212,881128,881164,2048528,586276,295472,2343476,881208,295484,2634304,586312,1757780,881240,2634344,2634360,3220096,881292,295576,1172124,881312,881316,881340,295624,1467088,2634468,1467120,1467128,1467140,2634524,2048812,1172272,1467188,1467196,586560,2634568,1758032,3515224,3806048,586608,2634632,2634640,881556,1758104,1758128,1467328,586692,881608,295892,1172452,2343920,295932,586752,1758212,1467404,1467412,295960,2053148,295972,2343988,586808,2053180,1758272,1467460,296012,296028,2344032,1758316,1172596,1467516,296064,1172624,1172628,1467548,1172640,1172644,296120,2634940,2929868,1467600,881880,295025,2342954,585802]
                      )
                    )
                  )
                )
              )
            )
          )
        )
      )
    )
    (
    .lpLeaf 24 [98320,49176,94236,4136,90156,4152,36928,94276,4168,98384,98392,16480,82020,16516,82064,98456,16540,82084,28840,45232,53432,53440,53472,49384,16628,45336,45344,53544,45356,4404,45368,45376,41288,49496,49500,82292,49576,4524,49584,49596,4544,53712,4584,12796,8728,90652,57888,49712,8756,37436,4672,45636,8788,45656,16992,94824,37484,78456,4732,4736,17028,17036,17056,17112,49896,4868,54028,4888,90912,41768,25388,58160,54072,9020,33600,17220,29512,90960,50008,4956,95072,4964,4968,4972,29552,4988,41860,50060,5008,5012,91032,5020,5028,41896,66480,5044,17344,41956,17400,54280,5136,29724,5156,33836,46128,50228,46136,9276,54340,5196,5200,46168,78944,13416,66668,5232,83080,17560,17572,17584,83148,83152,77910,8266,4138]
    )

set_option maxRecDepth 16384 in
private def tree3_v0_sub2 : ProofTree :=
  .branch 152
    (
    .branch 127
      (
      .lpLeaf 20 [16396,49168,32788,49176,16412,20516,65576,32812,20528,20532,16440,61500,49220,16456,16460,16464,49240,12380,20576,20580,65668,16520,16524,49304,49308,32928,49344,16580,49376,32996,49384,33004,49416,33036,16660,82216,49496,82336,49588,16824,82372,16852,49624,33244,61976,16940,49744,21112,29324,21152,41636,21168,17084,45760,17092,17100,4820,17112,17116,17124,4840,29420,33520,17144,33532,17152,45828,17160,4876,17168,21280,62252,4912,17204,66360,17212,33612,17232,66396,50016,17272,45956,33680,33688,21420,62392,17368,66524,17376,17392,17404,50176,37896,17420,66576,62488,21540,50240,17476,33872,17492,13400,21608,62580,33936,33940,33944,62624,21676,21708,50384,34004,42200,20597,16510,32898,32902]
      )
      (
      .branch 143
        (
        .lpLeaf 36 [81928,98320,81944,65564,32800,16432,81976,65596,81992,65612,82000,131160,16484,49288,49292,98448,16536,49312,82084,49332,82104,16572,49344,82128,16604,131300,33000,49392,16632,49404,16652,33048,33060,65832,33068,49464,65860,65872,98648,82292,33144,16784,82332,16800,65956,82344,147920,82392,49632,33276,131608,115280,66160,98956,115356,17072,66240,33480,17100,33488,33504,17128,33516,49904,66292,82680,66308,33560,82724,82728,66356,131900,82760,17228,66388,66396,82788,82804,82808,66440,17296,33688,82844,17336,66504,17364,82908,33772,33796,33800,82956,50196,66596,66624,66628,50264,66656,33892,66668,17524,17536,66692,33940,83104,66732,17604,50376,99536,50388,132312,65657,16509,49278,32898]
        )
        (
        .lpLeaf 2000 [4767752,1675276,6520848,5517336,5267484,585760,4681764,2342952,2093100,1757240,1171516,1171520,6103108,2342984,5517392,2424916,5771352,1257564,5185632,3010660,4518020,1339528,1257616,1089684,1757336,503964,5353632,2343076,254120,336044,585904,1757368,5935296,6271200,1339620,5935336,1675500,1675504,4518152,1339660,1675540,586012,586016,586020,7024936,586028,586036,586052,586064,4850008,2093404,586084,1757556,7610784,586148,2343348,7610820,3764688,1507796,5517784,2093532,1257952,2343400,3514880,4682252,3514904,586296,5517904,586328,586348,1172100,6939276,5186208,1258148,168636,1675972,2425548,3846864,1340116,2843352,1675996,168676,1925868,1004272,1757952,5686020,4682508,336656,1757972,2343704,168736,2343716,4682536,2343724,2261812,3597112,2261820,4682560,2343752,3429196,2343760,1839960,5854044,2343776,504684,2093944,2093948,1172352,586628,586636,3765136,4101016,4682668,1258424,2261952,1840088,3515356,2261984,1840104,586732,87032,2343932,840704,6439944,1590284,5436432,586776,2343964,4600868,586800,1758260,255040,4936772,672844,586840,1090652,336996,7025768,1258612,586888,1590420,2344092,1172644,5186736,1172664,7025860,1758416,1258708,585777,2093186,4849790]
        )
      )
    )
    (
    .branch 205
      (
      .branch 143
        (
        .branch 42
          (
          .lpLeaf 3 [4116,8216,8220,4140,4144,12340,4152,8260,8264,4176,8280,4188,8292,12432,12440,12452,12468,8432,12568,12576,8492,4416,12624,4464,8564,4504,4508,4520,4528,4552,12752,8672,4604,8728,8748,8756,4704,8808,8816,8824,4740,8848,4840,8956,4876,4896,4900,13136,13152,13168,9092,5012,5020,5028,5072,9200,5116,9216,5132,5136,9252,5160,5168,5176,5184,5188,5192,5196,5204,5216,5224,5248,5256,5268,5276,9380,5296,5308,9416,5324,5332,5340,4225,8330,4238]
          )
          (
          .lpLeaf 10 [20488,4108,28688,8212,24600,24604,16416,20516,8236,24624,41012,8248,20548,28744,20556,20560,12372,28760,12380,16484,8312,8320,24708,16524,4240,4244,8348,16544,8368,4280,12476,4288,8388,8392,28880,4308,8408,4316,8416,8420,8424,4332,4336,16636,4352,16648,16676,4392,16696,16700,16712,8524,8532,20824,8540,24948,20880,16796,25000,4524,8628,12744,8656,33240,12768,8680,16908,29228,16948,8780,21096,17004,21112,8828,8832,8840,25232,4796,13004,4816,8916,25304,13020,13036,13044,8952,13056,13064,13068,8980,4896,17188,13132,17232,17248,9064,9072,9076,4988,9088,9092,17304,13212,9120,9148,13252,13264,13276,17376,13292,17404,5128,21516,21520,5140,13348,21544,17456,13380,9292,9300,17496,9324,9328,13428,21624,13460,21656,13468,25760,13492,9404,9416,9420,21712,25820,4225,8325,4242,8330]
          )
        )
        (
        .lpLeaf 8 [4104,32784,28696,4128,28708,12328,24620,4144,4152,20544,28740,8264,32848,28760,4188,24676,4216,20612,12432,28824,16540,12452,4264,8376,32960,4312,28896,33000,20744,4380,24872,4396,4400,4420,33112,12640,8580,4504,29088,4516,25000,25012,4536,4548,33240,20968,25100,4648,8748,25136,4660,21048,16992,33384,4716,12920,8832,8836,21132,4752,4764,21208,4840,4864,25348,8968,21260,13100,4940,29520,29536,4968,13168,4988,25476,5012,29592,5032,17328,17344,5072,13280,9208,5116,9224,5132,21520,13344,13348,5160,17456,5172,9272,13380,9292,21592,21608,5228,13432,5244,5248,9352,25752,9376,13488,5316,9416,13516,21712,9432,4145]
        )
      )
      (
      .branch 147
        (
        .lpLeaf 4 [8204,8208,16408,4124,12324,4140,12344,4156,4160,4164,12360,8268,8272,4180,8284,8288,16484,8324,8340,8344,8348,8356,8364,8384,8416,8424,8432,8448,8456,4376,4380,8480,4388,4392,8492,8500,8528,8536,8544,4508,4512,8612,8616,8648,4560,8664,8672,4584,4604,12812,4632,4640,8744,4664,12884,8796,8828,8832,8840,8904,8912,8920,4848,8952,8960,4872,13096,4916,17212,13124,4952,9056,9064,4976,5012,5016,5020,5024,9124,9132,9152,5076,5100,9204,9220,5132,5136,9244,9252,9264,9272,5184,9288,5208,9328,9344,9356,5264,9368,9380,9392,9400,9412,9428,4209]
        )
        (
        .lpLeaf 10000 [438284,38342672,2183188,36368408,23891996,2891808,17072164,4284456,35098668,1560632,23892028,5886016,37032004,3412040,2183244,38781008,438356,40423512,540764,35598436,28758148,438408,1749132,11772048,38781080,27009180,2183328,11772068,1040552,9691312,10731704,29089984,2183364,37740768,2183396,29090024,2183404,438532,27009288,2183436,1040664,9691424,8651044,31273256,1040684,1810756,1040716,8651088,1040724,37740888,606556,6406496,5366132,5366148,6386076,34578848,5865892,35099048,1708464,15511988,1978824,22041040,1851860,29422040,1851868,336352,209380,10670568,18526716,11706892,23892504,5866028,33395248,2974260,5886520,520768,1561172,2769496,1561180,24601184,38781544,5366384,13849208,6406784,4326020,26575500,5366416,5366428,21811908,438984,2183888,7385816,23892720,520948,1667832,520956,1667840,29610756,2372360,13665036,1852176,27636520,7447340,13329204,6406968,40960828,19153732,2081628,40526688,38781800,9692016,1749908,37032856,1749916,7947168,1041316,30794668,7947196,27116480,541640,1582032,439260,30835680,439276,1750000,439292,2184196,29090824,2892812,37032976,2454548,1041436,9131040,31982628,4203564,7947312,500788,128060,1479744,31544388,8651852,271444,7238744,1041504,30753896,4326508,521328,439412,30835832,439420,107648,5366920,2184340,29090968,2184348,5366948,4326588,24872132,4326600,6407372,36099280,541908,5367004,520305,2080905]
        )
      )
    )

set_option maxRecDepth 16384 in
private def tree3_v0_sub3 : ProofTree :=
  .branch 22
    (
    .branch 16
      (
      .branch 56
        (
        .branch 28
          (
          .branch 46
            (
            .branch 156
              (
              .branch 78
                (
                .lpLeaf 10 [40972,40980,32800,8228,8236,16432,16444,41028,8288,8292,32924,8356,41216,41248,41252,8536,16744,16776,16792,8620,33224,8652,33232,16880,8692,33272,25084,8704,8720,8724,8728,8732,8744,16940,41528,8776,8780,8828,8832,8852,8856,17056,8880,25268,8904,33492,8940,8968,25356,17176,25376,9012,9016,33596,9036,9044,33628,25444,9076,9080,17276,17284,33680,17304,9116,9120,9132,33716,9144,25532,33732,9168,9172,9180,25568,33768,33776,9216,9224,33804,9232,9256,9292,33892,33908,33932,33940,9388,9404,9416,25808,25816,8333,32918,8346]
                )
                (
                .branch 44
                  (
                  .branch 80
                    (
                    .lpLeaf 12 [49164,49168,16408,32800,32804,16428,16432,8248,16444,41028,32840,36960,12412,4224,32932,16596,49440,33060,33104,49520,16788,41424,8680,16876,16880,16896,33296,41508,49720,16972,12900,17020,8832,17028,33420,17048,33440,12972,17072,29368,8904,13012,17136,33544,25364,17176,33564,17184,9008,17208,4924,25412,9032,4940,17236,17244,9060,21356,33652,41852,9088,33668,9108,9140,5052,25540,13256,25552,17368,13280,50152,9196,13296,9220,25612,17424,33820,13348,9260,5176,9276,13384,9292,13400,9312,33892,5240,29832,21644,21652,38064,13520,17624,8337,8341,8225]
                    )
                    (
                    .lpLeaf 16 [65548,61456,4116,61464,57380,49192,53292,65604,12360,65616,12388,65700,61728,57636,4392,4396,37180,4416,12624,53592,4464,4484,4492,16796,20900,4528,49588,4548,16848,4580,61932,53748,4608,57872,37400,29220,49708,16964,16972,45648,45668,17020,49804,4752,12948,53920,12976,8964,8968,54028,66328,21276,8996,49980,4928,49988,17224,17228,50020,66412,66420,66428,9088,9092,37792,5028,17324,21428,13252,13260,13320,5132,54288,13340,54312,37936,17476,54348,50264,9312,5220,46188,5236,62600,5260,5268,13508,66768,38104,17628,16429,4249,4254]
                    )
                  )
                  (
                  .branch 140
                    (
                    .lpLeaf 6 [8200,16396,8212,8216,4132,20528,24632,24648,16460,8272,20576,8320,12452,8372,8396,12500,8412,4336,12548,16660,4392,8528,16724,4440,8540,12656,8576,20884,12712,12740,16844,20944,4588,4596,20992,4620,4628,25124,8744,25144,4684,4708,4712,8828,17036,17044,4760,4768,8876,4808,4812,4820,4836,4856,8960,13064,21276,21284,17208,17216,9028,17228,4968,17260,9080,13180,13188,5000,9124,13252,9172,5080,5104,9204,13316,5132,5136,25628,13356,13364,13368,9300,9308,5220,5260,17560,5276,5292,21680,5328,5336,4137,4253,20642,4262,8362]
                    )
                    (
                    .lpLeaf 36 [65544,81936,81952,65580,147504,16440,147516,131140,82016,131200,82060,16548,65732,65796,82192,65852,98628,82260,49500,16744,49516,33136,65932,65936,82324,33188,49576,65968,147920,66040,16892,131584,115236,82476,148024,16964,82532,66172,82572,148116,82612,33464,66276,66284,66288,17152,66308,17160,131864,82720,82748,66368,66376,33616,33620,33624,33628,66400,82792,82800,82812,82832,17300,50092,17332,50104,66492,99268,17356,33748,50152,50176,33796,66568,82956,66576,82972,17464,50236,17472,115784,66640,50260,33884,83044,50292,17528,66696,83108,83132,66768,66780,49313,147630]
                    )
                  )
                )
              )
              (
              .branch 44
                (
                .lpLeaf 1000 [2342920,1757196,2928656,1171476,1171480,1839136,585764,1171500,1757240,2342972,1798212,585800,1757260,1171548,2928736,1171556,3514532,2343120,585948,1757472,3514660,586048,1757508,2343308,586132,2929060,254380,840112,1171904,1507784,2343388,1757680,1171960,1757692,2343424,2343448,1171996,586276,1925676,1421876,4096568,586300,586308,1090120,922208,1172068,1421928,4096620,586356,504440,2343556,2425484,1757844,504472,1090204,1839776,86692,586424,1798856,1675980,672464,586452,545508,45800,2343664,586504,545552,586520,1757980,1172260,1090352,1676088,2343740,586560,2425668,1172304,1090392,672604,1676140,754544,1004404,545656,1758076,45952,1131396,1758104,2343840,1172392,1172400,86980,504784,504792,586716,1004516,2302952,1799148,1758192,545796,2929676,2343956,2929696,504868,2425896,3515440,1172536,422984,1926220,840796,336992,1422436,586860,586864,586872,337020,586904,1258652,2929828,1172660,3515580,1172684,254117,45217,585897,2928798,1757346]
                )
                (
                .lpLeaf 36 [122892,24592,40984,98336,65572,49196,32824,114756,81992,32844,65632,82020,24716,147620,32980,41200,24832,57604,57616,41236,49440,16676,33064,57668,123220,49500,24940,65928,33168,65944,57756,123300,82348,25024,8648,98808,147968,66060,82460,57900,90680,25152,49740,41564,16992,82532,17000,148076,82548,8824,41596,66180,33428,49816,66208,98988,12984,4808,90828,29404,74496,25348,107272,41740,33560,49948,17188,49984,99140,49992,37708,9064,140140,9072,140148,115580,33664,17284,25512,25520,41908,41912,9152,58308,9164,33744,91096,9188,111592,13296,95240,99340,25616,17428,58392,25632,50212,33832,50220,17464,42056,83020,37972,5208,25696,83044,66668,50312,83108,99516,50372,33992,50384,99540,24749,8357,4257,65710,114850]
                )
              )
            )
            (
            .lpLeaf 60 [245772,147472,57364,245792,245796,61480,208964,65608,41052,184416,57444,245924,57524,12524,176380,41220,37128,57612,12560,151832,233760,82212,12584,151852,119100,184644,115028,4444,49504,102756,65896,20844,184688,115108,61868,12736,57828,74220,4592,41460,246288,66092,184888,131648,119368,62036,57948,66148,180844,4720,172660,4728,156284,25220,29324,172688,4756,176792,123548,66208,49848,33480,176864,13032,37620,33532,66312,29452,197400,66332,164640,181048,49980,181056,66372,131916,17232,181084,33636,230252,17264,50036,37752,37760,164740,181136,17312,152488,58292,41912,185284,46036,37864,37872,17404,209920,29704,95244,132124,58400,21540,37928,148536,62524,62536,37964,164948,148572,230500,58476,42120,13468,181412,9384,5296,5300,17592,185532,13504,38084,21704,42196,5336,4273,16565]
            )
          )
          (
          .lpLeaf 500 [1609744,1024024,1024044,2048048,2048068,294984,1904736,1609852,147584,1609868,147600,442520,295068,147628,442548,1171640,733372,295120,442580,1319128,295132,880872,585964,295152,147712,1171728,147732,295192,442656,295228,733504,295236,147796,733532,295268,295276,1171824,1757560,295296,1757588,295320,1024412,733600,1024420,1024428,1024432,1610204,147940,147976,295440,1024568,295484,1024580,1024592,2048620,442996,1905276,2048656,1905304,1905336,148160,1757908,881376,1319656,1757964,2048792,1757980,295712,1757988,1024824,2048832,1024840,148300,1024860,148332,1024884,1172348,734084,295820,734096,881604,881620,295896,1024988,734176,1172456,734192,148472,881664,1319944,1758224,734232,295964,1025056,1025060,734248,295992,1025084,1025104,148576,1758360,443556,1610920,1610928,296124,148672,148688,148700,147629,147517]
          )
        )
        (
        .branch 19
          (
          .lpLeaf 2 [8208,8216,8228,8264,8324,8332,8352,4296,8436,8444,4376,8480,8492,8496,8504,8512,8560,4484,8680,8688,8720,4644,4652,8760,4672,4680,8784,4700,4708,8812,4724,4732,4744,4748,8864,4780,4788,4792,4812,8916,4892,4928,4936,9076,4992,5020,9124,9156,5068,9196,9204,9244,5176,9312,5228,5256,5284,5308,5320,5328,9432]
          )
          (
          .branch 186
            (
            .lpLeaf 10 [40976,16408,24608,40996,8236,24632,16464,41056,24688,16524,16532,24728,41124,41128,24752,16636,41248,24884,24892,16708,16720,16728,8540,41316,24940,16752,16796,8608,8612,8616,16812,16820,41484,41492,8752,8756,25144,25152,16968,16984,25180,17000,25196,17016,25212,17024,41608,25232,41632,8888,8892,8904,17140,41740,41748,25392,25400,17216,17224,17228,9040,25428,25436,17264,25464,9084,17288,9100,17296,17348,17364,9192,9200,9216,25604,9224,17420,17428,17432,25628,17444,17452,9268,17464,9276,9284,17480,17488,9308,17504,9316,42148,42172,8353]
            )
            (
            .branch 53
              (
              .branch 145
                (
                .lpLeaf 16 [32780,32784,45080,16412,20512,36900,24632,16444,49224,20572,45152,12388,45172,20604,16512,20612,32908,28836,12456,32940,8384,65768,33008,20724,24848,33044,8508,24896,20804,45408,45416,45424,8588,12696,4508,8608,4516,25012,20920,33212,12736,8644,8656,12756,12764,8688,20984,8700,12800,45584,16920,12828,41524,45624,53820,8784,8792,41576,33400,12924,45696,45704,12948,53920,21164,41652,12984,25276,53960,29392,21208,4844,13040,33524,33528,49928,8976,4884,8984,33564,17204,9020,37696,9028,4952,13148,13164,29552,13180,17280,21380,5008,21400,17308,9132,13252,9160,33748,21464,21472,33768,41968,13308,33792,13320,33804,21520,13332,9240,42012,25636,21556,9288,13388,13408,9316,13416,9324,21640,33944,13468,33952,13480,46256,21684,21708,9432,12473,16562,12342]
                )
                (
                .lpLeaf 240 [368652,462864,192532,221208,16412,380960,966692,221228,749624,381000,192588,614496,614516,16504,352380,368772,602252,16536,614564,426152,192684,135344,151732,655592,327920,368884,41216,602384,327956,131380,180536,160060,221504,557380,16716,274772,16732,602468,16748,602480,16760,16800,586148,16808,192940,221620,614840,41404,192972,328156,369128,369136,369144,967184,16924,16928,57900,369204,967224,369216,16964,512584,221772,16976,471640,369248,557672,148076,148084,381560,234108,602752,615048,17040,983712,58028,58036,602808,307900,148168,58064,193236,176856,45788,221940,148216,381704,602892,17168,602900,17176,688924,17188,926528,926536,17228,222048,426860,193392,615284,574328,705408,222084,86920,222104,58268,295844,369596,984004,193500,177120,791528,193516,791536,381964,222224,381972,381980,603168,234536,382008,234572,193616,382048,369784,87164,369816,369824,615588,615612,369872,369876,369880,192677,53430,295090]
                )
              )
              (
              .branch 104
                (
                .lpLeaf 12 [12300,36880,8212,40984,40988,32804,8232,16428,28720,16440,8252,24648,8268,49248,4232,28812,4240,41108,8344,4252,45220,8364,8368,37048,8416,8420,16628,33020,8448,4356,12552,49440,49452,41280,41296,8532,16740,37232,4472,8572,33160,16784,8624,8632,8648,33232,20968,12792,20992,16912,41516,33332,8772,8780,41568,33384,8812,41584,8820,8828,41612,8848,41620,8856,4764,17056,4792,37576,4812,37584,4820,25332,21272,33564,8996,9016,41788,9024,41796,4940,9044,9052,41840,13180,33664,9096,9104,25492,5016,17312,25508,17320,5060,41960,5100,41968,9212,50204,46128,50232,5204,9308,42080,9372,50340,50364,8285]
                )
                (
                .branch 156
                  (
                  .lpLeaf 36 [32780,114704,16404,98328,16412,16416,114724,49196,16432,49208,16444,98376,98384,16476,114784,49284,32904,49296,114840,65692,32928,32932,114864,82104,16604,32996,16616,82164,16632,16640,16644,33032,16656,16664,16668,131360,131372,98616,49468,82240,33092,16728,16736,115048,115056,115080,16792,16796,33192,33200,82356,33208,16848,16852,16868,82408,16876,33268,16896,16912,16924,16928,82468,16936,82476,115256,16964,33356,82512,98916,33404,17024,98956,17040,115348,98972,33440,66224,33468,17096,33484,115412,17120,66292,33552,49944,99100,33568,66364,82756,49992,49996,17244,50016,17264,115572,50044,82816,33668,17292,82836,17312,99236,33704,17324,17328,33716,82884,66508,17364,17368,33768,115696,17396,115704,17408,17416,82972,17444,17448,17456,33844,50232,17468,17488,17504,17508,33912,17544,17548,17556,115864,115888,17616,34012,16385,16565,16534]
                  )
                  (
                  .lpLeaf 2000 [1638412,4919312,1404948,6320152,471068,1876000,3043364,1171496,3747884,5152816,2809912,471100,2809928,4681808,704604,7491680,5152896,1876108,4681872,3514516,4681880,3043492,1638572,4681904,1638580,6553784,5152988,1876200,1876208,4915444,1638648,237840,1638676,1638684,6320416,237864,2810156,5386552,6320448,471364,938320,1405280,237924,6320488,6553968,6553988,704916,4448664,1171868,4915636,1638840,1876416,1405384,471504,238036,5853672,938480,1638904,705024,6791696,705044,3748392,2810412,3748400,2576948,4448824,1405500,4448832,1638984,1172056,5153376,6791784,938604,5153392,1639032,938624,2110084,705160,5853836,705168,4448916,3044000,6554284,938680,705212,2577096,3277520,471776,238308,5386996,938748,238344,471828,471832,1172252,471840,238372,1639232,6554436,1639240,4682592,3281768,938860,7258992,471924,471928,938880,471940,238472,471952,2343828,3982232,1639324,4916128,2343844,4916136,238516,238520,7959492,705484,238548,238564,2110440,1172460,3982320,1172476,1405952,238596,238604,472080,705556,1172504,6792220,1172520,6321208,238664,939084,2810968,1172572,5854304,238700,1406076,705668,1406108,7959716,7492796,238796,705748,705756,938097,471117]
                  )
                )
              )
            )
          )
        )
      )
      (
      .lpLeaf 1000 [323596,3776528,3936280,2813980,81952,1208356,1286184,2732076,81976,2891836,3616836,405576,81996,1527904,2572388,2089092,323720,2973836,1687700,807064,807068,1609888,1687716,1687720,807088,164040,2330848,82148,1044712,82156,82160,2171132,241924,2330888,82188,1044752,82196,1528088,2973984,1286436,1126696,1687852,1208624,82228,1446200,82236,2892096,82244,405832,1446224,967000,82268,807264,885092,807276,2974064,164228,1847712,1126824,82352,725436,2089424,324052,324056,82396,82400,1126896,324084,324092,2089472,1045004,483856,1528340,807448,2089500,807456,1208868,725544,1286700,1610288,406068,164412,82496,967236,1126988,885328,1528404,1045080,1286748,643680,1368676,2011752,164460,643700,1368696,725628,1528448,885380,725640,2011788,164496,1045144,1528480,2011820,1286840,82624,1446596,1127112,885452,1127120,885460,82652,82660,1045224,1528560,82696,807692,406288,406292,2573080,2089760,2089776,2011956,2089784,807756,2011988,566104,2089820,406392,2491260,967556,82824,1610636,967568,1127320,406428,1610656,324516,2012076,2012080,82868,2253764,324556,1045464,82908,1127392,4019176,2253808,324600,82948,1045512,82956,2012176,1127460,967720,1045548,726064,1688632,83004,83008,885836,726104,1688672,83044,1369192,2573420,164976,324744,1528984,1529008,2254012,1529028,2254024,324812,324816]
      )
    )
    (
    .lpLeaf 36 [32780,147476,147488,147492,147496,147512,147528,147532,114784,32868,32904,114832,114840,32928,114852,114860,114868,32996,33004,33036,49428,98584,16668,98592,33064,114988,114996,98620,16724,115044,16744,82284,16752,33188,82348,33208,16832,65992,16860,82404,33256,16880,49656,33292,115216,33300,115236,33324,33352,115284,115292,115328,33412,98952,17036,115360,33480,33488,33496,115420,49892,33528,33544,115476,115484,148264,33596,115520,33604,115528,115532,115564,115572,66432,33692,115620,33716,33756,33772,33788,50180,33804,115740,33828,66608,50228,66616,83004,83008,66644,115804,115812,33896,33916,33940,33948,115876,33964,115896,115904,17608,17612,17616,17620]
    )

private def tree3_v0 : ProofTree := (.branch 95 (.branch 156 tree3_v0_sub0 tree3_v0_sub1) (.branch 99 tree3_v0_sub2 tree3_v0_sub3))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma g3_nd_ok : nodupFast masks3.toList = true := rfl
set_option maxRecDepth 32768 in
private lemma g3_lt_ok : masks3.toList.all (fun m => Nat.blt m 67108864) = true := rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma g3_raw_ok : checkRawCores rawCores3 = true := rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma g3_cp_ok : checkCoreProvsBM masks3.size mBM3 rawCores3 coreProvs3 = true := rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma g3_cis_ok : checkCanonISBM masks3.size mBM3 canonIS3 = true := rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma g3_clq_ok : checkClqsStaticBM masks3.size mBM3 clqs3 = true := rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma g3_orb0_ok : checkOrb0BM masks3.size mBM3 rBM3 orb0_3 = true := rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma g3_no0_ok : checkTreeSIMD masks3.size canonIS3.size coreProvs3.size clqs3.size mBM3 cisPk3 cpBM3 clqPk3 50 tree3_no0 [] (List.range 26) = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree3_v0_sub0_ok : checkTreeSIMD masks3.size canonIS3.size coreProvs3.size clqs3.size mBM3 cisPk3 cpBM3 clqPk3 50 tree3_v0_sub0 [156,95,0] [] = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree3_v0_sub1_ok : checkTreeSIMD masks3.size canonIS3.size coreProvs3.size clqs3.size mBM3 cisPk3 cpBM3 clqPk3 50 tree3_v0_sub1 [95,0] [156] = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree3_v0_sub2_ok : checkTreeSIMD masks3.size canonIS3.size coreProvs3.size clqs3.size mBM3 cisPk3 cpBM3 clqPk3 50 tree3_v0_sub2 [99,0] [95] = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree3_v0_sub3_ok : checkTreeSIMD masks3.size canonIS3.size coreProvs3.size clqs3.size mBM3 cisPk3 cpBM3 clqPk3 50 tree3_v0_sub3 [0] [99,95] = true := rfl

set_option maxRecDepth 8192 in
private lemma tree3_v0_ok : checkTreeSIMD masks3.size canonIS3.size coreProvs3.size clqs3.size mBM3 cisPk3 cpBM3 clqPk3 50 tree3_v0 [0] [] = true :=
  (checkTreeSIMD_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl (checkTreeSIMD_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl tree3_v0_sub0_ok tree3_v0_sub1_ok) (checkTreeSIMD_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl tree3_v0_sub2_ok tree3_v0_sub3_ok))

-- Grade 5 certificate data (182 masks, target = 17)
set_option maxRecDepth 8192 in
private def masks5 : Array ℕ := #[
  31596612, 63193224, 59277585, 18752004, 17949216, 51446307, 17834556, 16917444, 37504008, 35898432, 35783751, 35669112,
  33834888, 15798306, 9376002, 8974608, 8917278, 8458722, 7899153, 4688001, 4487304, 4458639, 4229361, 2243652,
  1121826, 560913, 29761668, 29646984, 29630604, 29499588, 26091780, 25977096, 59523336, 25960716, 25747728, 59293968,
  25714968, 59261208, 25698588, 25567620, 25452936, 58999176, 25436556, 25305540, 18637320, 52183560, 18620940, 18407952,
  51954192, 51937809, 18375192, 51921432, 18358812, 51495456, 51479073, 17883696, 51429936, 51413553, 17850936, 51397176,
  17703684, 17589000, 51135240, 17572620, 17359632, 50905872, 50889489, 17326872, 50873112, 17310492, 17179524, 17064840,
  50611080, 17048460, 37274640, 37258257, 37241880, 36815904, 36799521, 36766755, 36750384, 36734001, 36717624, 35882049,
  35849283, 35767392, 35751009, 35718243, 35701872, 35685489, 35407368, 35178000, 35161617, 35145240, 34719264, 34702881,
  34670115, 34653744, 34637361, 34620984, 34359048, 34129680, 34113297, 34096920, 14880834, 14823492, 14815302, 14749794,
  13045890, 12988548, 12980358, 12873864, 12857484, 12849294, 12783810, 12726468, 12718278, 12652770, 9318660, 9310470,
  9203976, 9187596, 9179406, 8941848, 8925468, 8851842, 8794500, 8786310, 8679816, 8663436, 8655246, 8589762,
  8532420, 8524230, 7440417, 7411746, 7407651, 7374897, 6522945, 6494274, 6490179, 6436932, 6428742, 6424647,
  6391905, 6363234, 6359139, 6326385, 4659330, 4655235, 4601988, 4593798, 4589703, 4470924, 4462734, 4425921,
  4397250, 4393155, 4339908, 4331718, 4327623, 4294881, 4266210, 4262115, 3705873, 3247137, 3218466, 3214371,
  3181617, 2329665, 2300994, 2296899, 2235462, 2231367, 2198625, 2169954, 2165859, 2133105, 1609233, 1150497,
  1117731, 1084977
]
private def rawCores5 : Array (List ℕ × List (ℕ × ℕ × ℕ) × ℕ × ℕ) := #[
  ([33834888,59293968,18620940], [(0,1,2)], 0, 1),
  ([33834888,25747728,18620940], [(0,1,2)], 0, 1),
  ([35898432,33834888,18407952,34637361], [(0,1,2),(0,1,3)], 0, 1),
  ([59277585,33834888,25436556,18620940,35161617], [(0,3,1),(2,0,3),(2,4,0),(2,4,1),(2,4,3)], 2, 4),
  ([59277585,35898432,33834888,17883696], [(0,1,2),(0,1,3),(1,2,0),(1,2,3)], 1, 2),
  ([17834556,37504008,25747728,17572620,36750384], [(1,2,0),(2,4,1),(3,4,0),(3,4,1),(3,4,2)], 3, 4),
  ([17834556,37504008,25747728,36750384,9187596], [(1,2,0),(1,4,2),(2,3,1),(3,4,0),(3,4,1),(3,4,2)], 3, 4),
  ([17834556,8974608,34653744,34359048,9187596], [(1,3,0),(2,1,3),(2,4,0),(2,4,1),(2,4,3)], 2, 4),
  ([17834556,8974608,59523336,51429936,9187596], [(3,4,0),(3,4,1),(3,4,2)], 3, 4),
  ([18752004,58999176,8941848], [(0,1,2)], 0, 1),
  ([63193224,16917444,51135240,12718278,9187596], [(0,3,4),(2,3,0),(2,3,1),(2,3,4)], 2, 3),
  ([63193224,16917444,9376002,51135240,12726468], [(0,2,1),(2,3,0),(3,4,0),(3,4,1),(3,4,2)], 3, 4),
  ([63193224,9376002,17572620,12726468], [(0,1,2),(2,3,0),(2,3,1)], 2, 3)
]
set_option maxRecDepth 8192 in
private def coreProvs5 : Array (List ℕ × ℕ × ℕ × ℕ × Bool) := #[
  ([2,3,12,40,92], 1, 11, 25, false),
  ([3,16,20,50,127], 1, 11, 5, false),
  ([4,11,18,50,86], 1, 11, 12, true),
  ([2,11,50,95], 1, 12, 19, false),
  ([12,16,39,50], 1, 12, 15, false),
  ([0,17,19,39,145], 1, 11, 1, false),
  ([10,18,24,92,145], 1, 11, 18, true),
  ([0,16,40,151], 1, 12, 21, false),
  ([11,18,24,92,145], 1, 11, 13, false),
  ([0,16,20,40,142], 1, 11, 20, true),
  ([0,17,20,40,142], 1, 11, 11, false),
  ([2,4,11,50,86], 1, 11, 19, false),
  ([3,12,16,50,127], 1, 11, 0, true),
  ([16,40,150], 0, 0, 0, false),
  ([2,4,12,40,92], 1, 11, 6, true),
  ([2,12,42,50,92], 1, 10, 25, false),
  ([24,83,147], 0, 0, 0, false),
  ([4,11,18,93,144], 1, 11, 3, false),
  ([10,18,95,145], 1, 12, 23, false),
  ([11,18,24,93,144], 1, 11, 2, true),
  ([11,47,95], 0, 0, 0, false),
  ([18,95,175], 0, 0, 0, false),
  ([2,4,11,36,95], 1, 11, 22, true),
  ([10,19,24,95,142], 1, 11, 8, true),
  ([11,18,51,95,144], 1, 10, 3, false),
  ([10,24,95,144,159], 1, 10, 8, true),
  ([10,24,95,159,161], 1, 7, 3, false),
  ([20,43,119], 0, 0, 0, false),
  ([3,12,16,39,93], 1, 11, 15, false),
  ([10,19,24,86,151], 1, 11, 7, false),
  ([11,24,92,144], 1, 12, 13, false),
  ([17,20,39,142], 1, 12, 11, false),
  ([4,12,36,92], 1, 12, 9, false),
  ([3,16,20,36,151], 1, 11, 10, true),
  ([3,20,36,127], 1, 12, 5, false),
  ([4,18,86,93], 1, 12, 3, false),
  ([2,3,40,93], 1, 12, 25, false),
  ([10,17,19,127,144], 1, 11, 17, false),
  ([0,19,127,145], 1, 12, 1, false),
  ([2,3,12,39,93], 1, 11, 16, true),
  ([10,17,144,151], 1, 12, 17, false),
  ([0,16,20,36,151], 1, 11, 21, false),
  ([11,18,51,54,144], 1, 7, 8, true),
  ([0,17,19,127,144], 1, 11, 14, true),
  ([3,41,123], 0, 0, 0, false),
  ([3,72,123], 0, 0, 0, false),
  ([19,24,86,142], 1, 12, 7, false),
  ([11,18,23,180], 1, 4, 4, false),
  ([11,23,146,179], 1, 2, 4, false),
  ([17,141,152], 0, 0, 0, false),
  ([5,11,178], 0, 0, 0, false),
  ([3,16,41,51,127], 1, 7, 11, false),
  ([4,37,92], 0, 0, 0, false),
  ([4,37,102], 0, 0, 0, false),
  ([11,18,51,53,144], 1, 3, 4, false),
  ([11,18,93,144,179], 1, 8, 8, true),
  ([5,18,85], 0, 0, 0, false),
  ([11,15,18,53], 1, 4, 3, true),
  ([11,18,93,94,144], 1, 8, 9, false),
  ([15,18,51,94], 1, 2, 3, true),
  ([11,18,53,93,144], 1, 5, 25, false),
  ([3,5,12,35], 1, 4, 16, false),
  ([0,17,20,39,145], 1, 11, 4, true),
  ([17,19,126,141,144], 1, 7, 23, false),
  ([3,12,39,93,124], 1, 5, 11, false),
  ([3,12,93,124,126], 1, 3, 16, false),
  ([3,12,21,124], 1, 4, 17, true),
  ([3,12,38,39,93], 1, 8, 21, false),
  ([12,21,38,126], 1, 2, 17, true),
  ([18,85,96], 0, 0, 0, false),
  ([18,85,180], 0, 0, 0, false),
  ([24,86,143], 0, 0, 0, false),
  ([20,38,127], 0, 0, 0, false),
  ([3,12,34,39,91], 1, 7, 21, false),
  ([12,34,52], 0, 0, 0, false),
  ([3,12,37,39,93], 1, 8, 22, true),
  ([11,18,93,96,146], 1, 7, 9, false),
  ([14,20,43], 0, 0, 0, false),
  ([10,18,24,95,142], 1, 11, 23, false),
  ([0,21,125], 0, 0, 0, false),
  ([0,125,154], 0, 0, 0, false),
  ([0,125,161], 0, 0, 0, false),
  ([0,125,162], 0, 0, 0, false),
  ([0,125,163], 0, 0, 0, false),
  ([3,36,130], 0, 0, 0, false),
  ([0,14,154], 0, 0, 0, false),
  ([10,144,148], 0, 0, 0, false),
  ([0,21,131], 0, 0, 0, false),
  ([9,18,96], 0, 0, 0, false),
  ([9,18,180], 0, 0, 0, false),
  ([0,9,17,149], 1, 4, 5, true),
  ([20,52,119], 0, 0, 0, false),
  ([2,12,14,46], 1, 4, 7, true),
  ([12,34,46], 0, 0, 0, false),
  ([0,15,17,153], 1, 4, 2, false),
  ([0,17,39,145,148], 1, 8, 7, false),
  ([0,17,39,145,149], 1, 5, 23, false),
  ([17,23,149], 0, 0, 0, false),
  ([18,21,24,84], 1, 4, 14, false),
  ([16,20,36,39,159], 1, 10, 21, false),
  ([16,20,36,43,159], 1, 7, 16, true),
  ([2,4,12,36,95], 1, 11, 9, false),
  ([24,75,144], 0, 0, 0, false),
  ([4,8,102], 0, 0, 0, false),
  ([4,76,102], 0, 0, 0, false),
  ([10,19,78,135,151], 1, 7, 4, true),
  ([10,135,161], 0, 0, 0, false),
  ([4,8,66], 0, 0, 0, false),
  ([8,16,20,60], 1, 4, 22, false),
  ([5,9,12,178], 1, 4, 24, true),
  ([5,9,17,147], 1, 4, 9, false),
  ([0,6,15,41], 1, 4, 12, true),
  ([5,9,22,80,157], 1, 11, 18, false),
  ([14,21,24,141], 1, 4, 0, true),
  ([14,21,121,157,158], 1, 8, 12, false),
  ([14,24,140,158], 1, 2, 0, true),
  ([6,12,35], 0, 0, 0, false),
  ([6,15,32,56,121], 1, 8, 0, false),
  ([9,137,180], 0, 0, 0, false),
  ([12,14,21,43], 1, 4, 7, false),
  ([12,15,46], 0, 0, 0, false),
  ([14,21,121,132,157], 1, 8, 5, true),
  ([0,6,32,129], 1, 2, 12, true),
  ([6,15,97,100,121], 1, 7, 0, false),
  ([0,20,22,131], 1, 4, 21, true),
  ([0,6,20,122], 1, 4, 12, false),
  ([8,10,24,137], 1, 4, 9, true),
  ([0,9,22,135], 1, 4, 19, false),
  ([2,9,22,96], 1, 4, 14, true),
  ([9,22,80,96,157], 1, 5, 14, false),
  ([2,4,31,95,100], 1, 3, 10, false),
  ([2,4,36,95,99], 1, 8, 2, true),
  ([10,24,95,134,142], 1, 8, 3, false),
  ([10,24,95,155,159], 1, 3, 9, true),
  ([2,4,22,82], 1, 4, 10, false),
  ([2,4,36,82,95], 1, 5, 18, true),
  ([2,4,7,100], 1, 4, 23, true),
  ([0,14,153], 0, 0, 0, false),
  ([6,18,24,88], 1, 4, 19, true),
  ([0,20,40,130,142], 1, 8, 0, true),
  ([2,6,90], 0, 0, 0, false),
  ([2,6,100], 0, 0, 0, false),
  ([2,9,12,55], 1, 4, 0, false),
  ([2,12,40,44,92], 1, 8, 5, false),
  ([2,14,42,44], 1, 2, 7, true),
  ([2,12,40,47,92], 1, 8, 12, true),
  ([9,24,137], 0, 0, 0, false),
  ([9,24,147], 0, 0, 0, false),
  ([18,24,89,92,145], 1, 8, 19, false),
  ([2,12,40,46,92], 1, 5, 21, false),
  ([0,20,40,133,142], 1, 8, 17, false),
  ([10,22,166], 0, 0, 0, false),
  ([2,4,31,90,95], 1, 7, 2, true),
  ([2,58,90], 0, 0, 0, false),
  ([10,22,135], 0, 0, 0, false),
  ([12,36,49], 0, 0, 0, false),
  ([12,36,57], 0, 0, 0, false),
  ([4,89,93], 0, 0, 0, false),
  ([2,12,40,58,98], 1, 7, 5, false),
  ([0,20,40,131,142], 1, 5, 7, false),
  ([12,30,51], 0, 0, 0, false),
  ([10,135,178], 0, 0, 0, false),
  ([10,135,179], 0, 0, 0, false),
  ([10,135,181], 0, 0, 0, false),
  ([10,145,179], 0, 0, 0, false),
  ([10,145,181], 0, 0, 0, false),
  ([18,24,83,92,139], 1, 7, 19, false),
  ([18,24,88,92,145], 1, 5, 9, false),
  ([18,24,84,92,145], 1, 5, 14, true)
]
set_option maxRecDepth 8192 in
private def canonIS5 : Array (List ℕ) := #[
  [0,13,104,105,106,107],
  [0,1,26,27,28,29],
  [1,2,32,35,37,41],
  [3,14,30,60,118,119],
  [4,15,34,47,55,64],
  [2,5,49,54,57,66],
  [6,16,38,52,69,124],
  [7,17,43,131,132,133],
  [3,8,44,45,46,90],
  [4,9,53,77,85,94],
  [5,10,79,84,87,96],
  [6,11,58,59,82,99],
  [7,12,70,71,72,73],
  [13,18,134,135,136,137],
  [14,19,108,125,148,149],
  [15,20,111,120,123,128],
  [16,21,113,122,130,154],
  [17,22,117,161,162,163],
  [8,18,74,75,76,164],
  [9,19,83,138,155,169],
  [20,23,141,150,153,158],
  [10,21,143,152,160,173],
  [11,22,88,89,147,177],
  [23,24,166,170,172,175],
  [24,25,178,179,180,181],
  [12,25,100,101,102,103],
  [0,26,29,104,105,106,108,109,110,114,115,116],
  [0,26,27,28,29,105,109,111,112,115],
  [0,26,28,29,105,106,109,110,112,113,115,116],
  [0,29,104,105,106,107,114,115,116,117],
  [14,26,30,39,108,109,110,118,119,125,126,127],
  [26,27,28,30,31,33,39,40,42,109,111,112,118,120,121,126,128,129],
  [1,26,27,28,30,31,32,33,39,40,41,42],
  [26,28,30,33,39,42,109,110,112,113,118,119,121,122,126,127,129,130],
  [15,27,31,34,36,40,111,120,123,128],
  [1,27,31,32,34,35,36,37,40,41],
  [27,28,31,33,36,38,40,42,111,112,120,121,123,124,128,129],
  [1,27,28,31,32,33,36,37,38,40,41,42],
  [16,28,33,38,42,112,113,121,122,124,129,130],
  [26,29,39,43,108,109,110,114,115,116,125,126,127,131,132,133],
  [26,27,28,29,39,40,42,43,109,111,112,115,126,128,129,132],
  [1,26,27,28,29,39,40,41,42,43],
  [26,28,29,39,42,43,109,110,112,113,115,116,126,127,129,130,132,133],
  [17,29,43,114,115,116,117,131,132,133],
  [3,30,31,33,44,46,60,61,63,118,120,121],
  [3,30,31,32,33,44,45,46,60,61,62,63],
  [3,30,33,46,60,63,118,119,121,122],
  [15,31,34,36,44,47,50,61,64,67,120,123],
  [31,32,34,35,36,37,44,45,47,48,50,51,61,62,64,65,67,68],
  [2,32,35,37,45,48,49,51,62,65,66,68],
  [31,33,36,38,44,46,50,52,61,63,67,69,120,121,123,124],
  [31,32,33,36,37,38,44,45,46,50,51,52,61,62,63,67,68,69],
  [16,33,38,46,52,63,69,121,122,124],
  [4,34,35,47,48,53,55,56,64,65],
  [2,35,48,49,53,54,56,57,65,66],
  [15,34,36,47,50,55,58,64,67,123],
  [34,35,36,37,47,48,50,51,55,56,58,59,64,65,67,68],
  [2,35,37,48,49,51,56,57,59,65,66,68],
  [6,36,38,50,52,58,67,69,123,124],
  [6,36,37,38,50,51,52,58,59,67,68,69],
  [14,30,39,60,70,118,119,125,126,127],
  [30,31,33,39,40,42,60,61,63,70,71,73,118,120,121,126,128,129],
  [30,31,32,33,39,40,41,42,60,61,62,63,70,71,72,73],
  [30,33,39,42,60,63,70,73,118,119,121,122,126,127,129,130],
  [15,31,34,36,40,61,64,67,71,120,123,128],
  [31,32,34,35,36,37,40,41,61,62,64,65,67,68,71,72],
  [2,32,35,37,41,62,65,66,68,72],
  [31,33,36,38,40,42,61,63,67,69,71,73,120,121,123,124,128,129],
  [31,32,33,36,37,38,40,41,42,61,62,63,67,68,69,71,72,73],
  [16,33,38,42,63,69,73,121,122,124,129,130],
  [7,39,43,70,125,126,127,131,132,133],
  [7,39,40,42,43,70,71,73,126,128,129,132],
  [7,39,40,41,42,43,70,71,72,73],
  [7,39,42,43,70,73,126,127,129,130,132,133],
  [8,44,45,47,48,50,51,74,76,90,91,93],
  [8,45,48,49,51,74,75,76,90,91,92,93],
  [8,44,45,46,50,51,52,76,90,93],
  [4,47,48,53,55,56,74,77,80,91,94,97],
  [48,49,53,54,56,57,74,75,77,78,80,81,91,92,94,95,97,98],
  [5,49,54,57,75,78,79,81,92,95,96,98],
  [47,48,50,51,55,56,58,59,74,76,80,82,91,93,97,99],
  [48,49,51,56,57,59,74,75,76,80,81,82,91,92,93,97,98,99],
  [6,50,51,52,58,59,76,82,93,99],
  [9,53,54,77,78,83,85,86,94,95],
  [5,54,78,79,83,84,86,87,95,96],
  [4,53,55,56,77,80,85,88,94,97],
  [53,54,56,57,77,78,80,81,85,86,88,89,94,95,97,98],
  [5,54,57,78,79,81,86,87,89,95,96,98],
  [11,55,56,58,59,80,82,88,97,99],
  [11,56,57,59,80,81,82,88,89,97,98,99],
  [3,44,45,46,60,61,62,63,90,100],
  [44,45,47,48,50,51,61,62,64,65,67,68,90,91,93,100,101,103],
  [45,48,49,51,62,65,66,68,90,91,92,93,100,101,102,103],
  [44,45,46,50,51,52,61,62,63,67,68,69,90,93,100,103],
  [4,47,48,53,55,56,64,65,91,94,97,101],
  [48,49,53,54,56,57,65,66,91,92,94,95,97,98,101,102],
  [5,49,54,57,66,92,95,96,98,102],
  [47,48,50,51,55,56,58,59,64,65,67,68,91,93,97,99,101,103],
  [48,49,51,56,57,59,65,66,68,91,92,93,97,98,99,101,102,103],
  [6,50,51,52,58,59,67,68,69,93,99,103],
  [12,60,61,62,63,70,71,72,73,100],
  [12,61,62,64,65,67,68,71,72,100,101,103],
  [12,62,65,66,68,72,100,101,102,103],
  [12,61,62,63,67,68,69,71,72,73,100,103],
  [13,104,107,134,135,136,138,139,140,144,145,146],
  [13,104,105,106,107,135,139,141,142,145],
  [13,104,106,107,135,136,139,140,142,143,145,146],
  [13,107,134,135,136,137,144,145,146,147],
  [19,104,108,114,138,139,140,148,149,155,156,157],
  [104,105,106,108,109,110,114,115,116,139,141,142,148,150,151,156,158,159],
  [104,106,108,110,114,116,139,140,142,143,148,149,151,152,156,157,159,160],
  [20,105,109,111,112,115,141,150,153,158],
  [105,106,109,110,112,113,115,116,141,142,150,151,153,154,158,159],
  [21,106,110,113,116,142,143,151,152,154,159,160],
  [104,107,114,117,138,139,140,144,145,146,155,156,157,161,162,163],
  [104,105,106,107,114,115,116,117,139,141,142,145,156,158,159,162],
  [104,106,107,114,116,117,139,140,142,143,145,146,156,157,159,160,162,163],
  [22,107,117,144,145,146,147,161,162,163],
  [14,108,109,110,118,119,125,126,127,148,150,151],
  [14,108,110,119,125,127,148,149,151,152],
  [20,109,111,112,118,120,121,126,128,129,150,153],
  [109,110,112,113,118,119,121,122,126,127,129,130,150,151,153,154],
  [21,110,113,119,122,127,130,151,152,154],
  [20,111,112,120,121,123,124,128,129,153],
  [16,112,113,121,122,124,129,130,153,154],
  [19,108,114,125,131,148,149,155,156,157],
  [108,109,110,114,115,116,125,126,127,131,132,133,148,150,151,156,158,159],
  [108,110,114,116,125,127,131,133,148,149,151,152,156,157,159,160],
  [20,109,111,112,115,126,128,129,132,150,153,158],
  [109,110,112,113,115,116,126,127,129,130,132,133,150,151,153,154,158,159],
  [21,110,113,116,127,130,133,151,152,154,159,160],
  [17,114,117,131,155,156,157,161,162,163],
  [17,114,115,116,117,131,132,133,156,158,159,162],
  [17,114,116,117,131,133,156,157,159,160,162,163],
  [18,74,75,77,78,80,81,134,137,164,165,168],
  [18,134,135,136,137,164,165,166,167,168],
  [18,75,78,79,81,134,136,137,164,165,167,168],
  [18,74,75,76,80,81,82,137,164,168],
  [9,77,78,83,85,86,134,138,144,165,169,174],
  [134,135,136,138,139,140,144,145,146,165,166,167,169,170,171,174,175,176],
  [78,79,83,84,86,87,134,136,138,140,144,146,165,167,169,171,174,176],
  [23,135,139,141,142,145,166,170,172,175],
  [135,136,139,140,142,143,145,146,166,167,170,171,172,173,175,176],
  [10,79,84,87,136,140,143,146,167,171,173,176],
  [77,78,80,81,85,86,88,89,134,137,144,147,165,168,174,177],
  [134,135,136,137,144,145,146,147,165,166,167,168,174,175,176,177],
  [78,79,81,86,87,89,134,136,137,144,146,147,165,167,168,174,176,177],
  [11,80,81,82,88,89,137,147,168,177],
  [19,138,139,140,148,149,155,156,157,169,170,171],
  [19,83,84,138,140,149,155,157,169,171],
  [23,139,141,142,148,150,151,156,158,159,170,172],
  [139,140,142,143,148,149,151,152,156,157,159,160,170,171,172,173],
  [10,84,140,143,149,152,157,160,171,173],
  [23,141,142,150,151,153,154,158,159,172],
  [21,142,143,151,152,154,159,160,172,173],
  [9,83,85,86,138,144,155,161,169,174],
  [138,139,140,144,145,146,155,156,157,161,162,163,169,170,171,174,175,176],
  [83,84,86,87,138,140,144,146,155,157,161,163,169,171,174,176],
  [23,139,141,142,145,156,158,159,162,170,172,175],
  [139,140,142,143,145,146,156,157,159,160,162,163,170,171,172,173,175,176],
  [10,84,87,140,143,146,157,160,163,171,173,176],
  [22,85,86,88,89,144,147,161,174,177],
  [22,144,145,146,147,161,162,163,174,175,176,177],
  [22,86,87,89,144,146,147,161,163,174,176,177],
  [8,74,75,76,90,91,92,93,164,178],
  [74,75,77,78,80,81,91,92,94,95,97,98,164,165,168,178,179,181],
  [24,164,165,166,167,168,178,179,180,181],
  [75,78,79,81,92,95,96,98,164,165,167,168,178,179,180,181],
  [74,75,76,80,81,82,91,92,93,97,98,99,164,168,178,181],
  [9,77,78,83,85,86,94,95,165,169,174,179],
  [24,165,166,167,169,170,171,174,175,176,179,180],
  [78,79,83,84,86,87,95,96,165,167,169,171,174,176,179,180],
  [24,166,167,170,171,172,173,175,176,180],
  [10,79,84,87,96,167,171,173,176,180],
  [77,78,80,81,85,86,88,89,94,95,97,98,165,168,174,177,179,181],
  [24,165,166,167,168,174,175,176,177,179,180,181],
  [78,79,81,86,87,89,95,96,98,165,167,168,174,176,177,179,180,181],
  [11,80,81,82,88,89,97,98,99,168,177,181],
  [25,90,91,92,93,100,101,102,103,178],
  [25,91,92,94,95,97,98,101,102,178,179,181],
  [25,92,95,96,98,102,178,179,180,181],
  [25,91,92,93,97,98,99,101,102,103,178,181]
]
set_option maxRecDepth 8192 in
private def clqs5 : Array (List ℕ × List ℕ) := #[
  ([85,86,88,89,95,96,98,174,177,179,180,181], [18]),
  ([2,49,53,54,57,66,94], [50]),
  ([5,54,57,85,86,88,89,95,96,98], [18]),
  ([12,30,60,70,71,72], [50]),
  ([7,39,42,43,70,73,119,122,127,130], [20]),
  ([12,30,60,70,71,72,73], [50]),
  ([2,49,53,54,57,66,77,94], [50]),
  ([126,128,129,132,150,151,153,154,158,159], [0]),
  ([12,30,60,70,71,72,73,118], [50]),
  ([2,49,53,54,66,77,94], [50]),
  ([12,30,60,70,71,72,118], [50]),
  ([49,53,54,57,66,77,92,94,95,98,102], [50]),
  ([119,122,127,130,150,151,153,154,158], [40]),
  ([21,125,127,131,133,151,152,154,159,160], [0]),
  ([145,174,175,179], [10]),
  ([25,54,92,102,178], [11]),
  ([37,49,51,66,68,92,102], [4]),
  ([36,40,41,67,71,72,123], [3]),
  ([126,128,132,150,151,158,159], [0]),
  ([34,35,47,48,53,54,64,65], [11]),
  ([30,31,39,44,60,61,70,118,120,126], [16]),
  ([132,133,145,158,159,162], [19]),
  ([17,133,152,160], [23]),
  ([5,54,92,95,96,102,178], [11]),
  ([17,133,152,160], [141]),
  ([25,54,92,95,96,102,178], [11]),
  ([25,53,54,91,92,94,95,101,102,178], [11]),
  ([85,86,95,96,174,179,180], [18]),
  ([25,53,91,94,101,178], [11]),
  ([87,96,172,173,176,180], [19]),
  ([47,48,53,54,91,94,95,101], [11]),
  ([54,85,86,95,96], [18]),
  ([47,48,53,54,64,65,91,94,95,101], [11]),
  ([7,39,43,70,119,127], [20]),
  ([3,30,32,41,60,62,72], [15]),
  ([85,86,95,96], [18]),
  ([40,126,128,132,150,158], [16]),
  ([31,40,118,120,126,128,150], [16]),
  ([32,33,37,38,41,46,52,62,63,68,69,72], [15]),
  ([12,46,52,62,63,68,69,72,100,103], [15]),
  ([3,30,32,33,41,46,60,62,63,72], [15]),
  ([17,141,158,162], [21]),
  ([12,34,35,64,65,71,72], [52]),
  ([46,52,119,122], [40]),
  ([3,44,46,90,100,103], [40]),
  ([47,64,91,94,95,101], [11]),
  ([12,34,64,71], [52]),
  ([87,142,143,146,159,160,163], [19]),
  ([31,34,36,44,46,52], [12]),
  ([33,38,46,52,63,69,119,122], [20]),
  ([141,142,151,152,154], [17]),
  ([86,87,143,146,160,163], [24]),
  ([36,38,44,45,46,52,67,69,123,124], [39]),
  ([47,64,67,91,94,101], [2]),
  ([5,54,83,85,86,95,96], [18]),
  ([9,83,85,86,95,96,169,174,179,180], [18]),
  ([7,42,43,73,122,130], [20]),
  ([3,44,45,46,90,100,103], [40]),
  ([21,127,131,133,151,152,154,159,160], [0]),
  ([12,46,52,63,69,100,103], [34]),
  ([33,38,42,63,69,73,119,122,127,130], [20]),
  ([14,119,125,127,151,152,154], [0]),
  ([125,127,131,133,151,152,154,159,160], [0]),
  ([5,92,96,102,178], [11]),
  ([83,85,86,95,96,169,174,179,180], [18]),
  ([138,139,144,148,169,170,174], [10]),
  ([38,42,69,73,127,130], [20]),
  ([125,127,151,154], [0]),
  ([119,125,127,151,154], [0]),
  ([125,127,151,152,154], [0]),
  ([119,125,127,151,152,154], [0]),
  ([17,131,141,156,158,162], [21]),
  ([14,118,125,126,150,153], [0]),
  ([14,118,119,125,126,127,150,151,153,154], [0]),
  ([125,126,127,131,132,133,150,151,153,154,158,159], [0]),
  ([135,144,145,161], [10]),
  ([40,41,123], [3]),
  ([15,34,36,40,41,123], [3]),
  ([36,38,40,41,42,123,124], [3]),
  ([40,41,67,68,71,72,103], [3]),
  ([49,51,66,76,92,93,102], [4]),
  ([41,66,68,72,102,103], [3]),
  ([36,38,40,41,42,67,69,71,72,73,123,124], [3]),
  ([41,65,66,68,72,101,102,103], [3]),
  ([15,34,36,40,41,64,67,71,72,123], [3]),
  ([5,54,75,78,79,92,95,96,164,178], [11]),
  ([125,126,127,132,133,150,151,153,154,158,159], [0]),
  ([134,135,136,164,165,166,167,178], [11]),
  ([10,135,136,143,166,167,173], [161]),
  ([74,75,77,78,91,92,134,164,165,178], [11]),
  ([30,33,46,52,118,119,121,122], [12]),
  ([127,133,159,160,162,163], [0]),
  ([133,145,146,159,160,162,163], [19]),
  ([75,78,79,92,134,136,164,165,167,178], [11]),
  ([30,31,32,33,44,45,46,51,52], [12]),
  ([125,126,127,131,132,133,156,158,159,162], [0]),
  ([53,54,74,75,77,78,91,92,94,95,164,178], [11]),
  ([20,118,119,121,122,150,153], [7]),
  ([25,76,90,92,93,102,178], [4]),
  ([75,79,92,134,136,164,165,167,178], [11]),
  ([18,77,80,85,88,134,137,164,165,168], [5]),
  ([9,77,85,134,137,144,147], [24]),
  ([12,35,62,65,72,100], [6]),
  ([77,80,85,88,94,97,164,165,168,178,179,181], [5]),
  ([35,45,48,62,65,90,100], [6]),
  ([125,131,155,156,157,161,162,163], [0]),
  ([4,53,55,56,65,66,94,97,101,102], [8]),
  ([12,34,35,61,62,64,65,71,72,100], [6]),
  ([22,135,144,145,147,161,166,174,175,177], [10]),
  ([22,83,84,86,87,144,146,147,161,163], [24]),
  ([9,77,78,83,85,86,134,137,144,147], [24]),
  ([78,79,83,84,86,87,134,136,137,144,146,147], [24]),
  ([66,95,96,98,102,179,180,181], [8]),
  ([10,84,135,136,140,143,166,167,171,173], [22]),
  ([24,83,84,165,166,167,169,171,179,180], [22]),
  ([66,68,98,99,102,103,181], [8]),
  ([2,37,58,59,66,68], [8]),
  ([57,59,66,82,98,99,102], [4]),
  ([58,59,66,68,99,102,103], [8]),
  ([25,82,98,99,102,181], [4]),
  ([2,35,37,55,56,58,59,65,66,68], [8]),
  ([12,46,62,63,72,100], [15]),
  ([2,35,45,48,49,62,65,66,90,100], [6]),
  ([45,48,49,62,74,75,90,91,92,100], [6]),
  ([12,34,61,64,71,100], [6]),
  ([44,47,61,74,90,91,100], [6]),
  ([20,43,128,129,132,153], [14]),
  ([18,75,79,81,96,137], [9]),
  ([3,44,46,90,100,101], [40]),
  ([14,119,125,127,150,151,153,154], [0]),
  ([24,83,165,166,169,179], [22]),
  ([76,81,82,89,93,98,99,168,177,181], [4]),
  ([76,81,82,89,137,147,168,177], [4]),
  ([135,138,139,144,145,155,161,166,169,170,174,175], [10]),
  ([51,57,59,76,81,82,89,93,98,99], [4]),
  ([36,38,42,123,124,129,130], [3]),
  ([135,138,139,144,145,155,161,166,170,175], [10]),
  ([134,135,137,144,145,147,166,170,175], [95]),
  ([30,31,33,44,46,52,118,120,121], [12]),
  ([118,119,125,126,127,150,151,153,154], [0]),
  ([86,89,98,99], [18]),
  ([16,122,130,150,153,154], [40]),
  ([52,58,90,93], [2]),
  ([138,139,148,151], [17]),
  ([83,86,144,147], [24]),
  ([89,93,98,99], [4]),
  ([52,58,76,90,93], [2]),
  ([2,45,49,90], [58]),
  ([57,59,86,89,98,99], [18]),
  ([138,139,144,148,155,156,161,169,170,174], [10]),
  ([14,20,118,119,150,153], [43]),
  ([49,51,57,59,66,76,82,92,93,98,99,102], [4]),
  ([56,57,59,85,86,88,89,97,98,99], [18]),
  ([24,147,175,177], [9]),
  ([125,126,127,150,151,153,154], [0]),
  ([22,83,85,86,144,147,161], [24]),
  ([85,86,88,89,97,98,99,174,177,181], [18]),
  ([24,137,147,166,168,175,177], [9]),
  ([125,131,148,155,156,161], [10]),
  ([44,45,60,61,62,70,90,100], [16]),
  ([18,75,79,81,96,137,164,167,168,180], [9]),
  ([24,137,147,166,167,168,175,176,177,180], [9]),
  ([57,79,81,87,89,96,98,167,176,180], [9]),
  ([88,89,136,137,147,177], [92]),
  ([46,51,52,59,76,82,93,99], [15]),
  ([47,55,58,64,67,91,94,97,101], [2]),
  ([138,139,140,148,149,151,152], [17]),
  ([83,84,86,87,144,146,147], [24]),
  ([85,86,88,89,95,96,98], [18]),
  ([54,57,85,86,88,89,95,96,98], [18])
]
private def orb0_5 : Array ℕ := #[0, 25, 24, 4, 8, 23, 19, 15, 3, 7, 22, 18, 14, 1, 5, 9, 20, 16, 2, 6, 10, 21, 17, 11, 12, 13]
set_option maxRecDepth 8192 in
private def rot1_5 : Array ℕ := #[
  1, 2, 5, 8, 9, 10, 11, 12, 18, 19, 21, 22, 25, 0, 3, 4, 6, 7, 13, 14, 15, 16, 17, 20,
  23, 24, 32, 35, 37, 41, 45, 48, 49, 51, 53, 54, 56, 57, 59, 62, 65, 66, 68, 72, 74, 75, 76, 77,
  78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101,
  102, 103, 134, 136, 137, 138, 140, 143, 144, 146, 147, 149, 152, 155, 157, 160, 161, 163, 164, 165, 167, 168, 169, 171,
  173, 174, 176, 177, 178, 179, 180, 181, 26, 27, 28, 29, 30, 31, 33, 34, 36, 38, 39, 40, 42, 43, 44, 46,
  47, 50, 52, 55, 58, 60, 61, 63, 64, 67, 69, 70, 71, 73, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113,
  114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 135, 139, 141, 142,
  145, 148, 150, 151, 153, 154, 156, 158, 159, 162, 166, 170, 172, 175
]

private def mBM5 : BMap ℕ := BMap.ofList 9 0 masks5.toList
private def cisPk5 : BMap ℕ := BMap.ofList 9 0 (canonIS5.toList.map packSet)
private def cpBM5 : BMap (List ℕ) := BMap.ofList 9 [] (coreProvs5.toList.map Prod.fst)
private def clqPk5 : BMap (ℕ × List ℕ) := BMap.ofList 9 (0, []) (clqs5.toList.map (fun p => (packSet p.1, p.2)))
private def rBM5 : BMap ℕ := BMap.ofList 9 0 rot1_5.toList
private def bst5 : NatBST := NatBST.ofList masks5.toList

set_option maxRecDepth 16384 in
private def tree5_no0 : ProofTree :=
  .lpLeaf 2 [4240,4252,4256,4296,4320,4344,4348,4356,4416,4440,4464,4468,4476,4544,4552,4556,4580,4604,4664,4672,4676,4700,4724,4764,4768,4780]

set_option maxRecDepth 16384 in
private def tree5_v0_sub0 : ProofTree :=
  .branch 19
    (
    .branch 20
      (
      .branch 18
        (
        .branch 16
          (
          .branch 3
            (
            .branch 4
              (
              .branch 11
                (
                .lpLeaf 4 [4104,16412,4136,16480,4312,12536,12672,4496,4504,12860,16988,17008,4097,16389,16393,4109,4113]
                )
                (
                .lpLeaf 6 [12296,12308,16412,12336,20564,8284,16480,4344,8480,4444,12672,4504,4600,8720,8796,17016,4744,21132,8912,4117,20485,4121,12317,8209]
                )
              )
              (
              .lpLeaf 8 [8200,28700,28712,28716,24672,12388,20728,4384,16764,8592,4536,16860,4624,12892,17020,4736,21124,12936,4784,8908,8193,16389,4129,8209,4098,16390,8202]
              )
            )
            (
            .lpLeaf 8 [12296,20500,20508,16420,12328,12380,20576,4336,8440,12576,20860,29148,12816,16972,4700,17020,12928,17028,17032,8884,13008,16393,12325,8209,24590]
            )
          )
          (
          .lpLeaf 10 [12296,12308,12316,4128,28712,24644,8280,36960,12416,28856,16672,24916,8548,29052,8600,29192,8748,12904,25212,4736,17028,8840,8844,4784,8884,4816,4137,8193,8205,16393,12306,24598]
          )
        )
        (
        .lpLeaf 12 [36876,32808,8236,4144,36928,41028,4180,20576,28772,4264,8376,8456,41248,4388,12600,8508,29012,20836,8576,12696,4584,33276,8720,8728,29240,12864,21060,8776,4696,4704,4708,4712,8832,8836,21140,21144,8880,8229,20525,4101,20506,4118]
        )
      )
      (
      .lpLeaf 10 [20488,12316,41004,16452,41044,41056,8344,28856,4340,20744,28956,12604,41300,29056,12696,12772,4592,16900,12816,12828,12832,16932,29236,16968,12920,25228,4125,12337,8209,4149,8222,8226]
      )
    )
    (
    .branch 11
      (
      .lpLeaf 120 [139272,454668,139284,36892,454692,106536,208944,491584,385096,106576,421984,69732,36984,176292,106780,176416,37180,37224,283008,139672,37304,37344,455164,352768,455180,70172,455216,352820,70200,37484,37496,385664,70300,37552,36921,36925,36897,106509,36902]
      )
      (
      .branch 16
        (
        .lpLeaf 16 [57356,24596,16412,28708,36932,28744,36940,8272,20564,49248,33032,16668,33056,16700,37204,24960,8592,24984,8668,49632,37368,20988,8716,4624,16924,21024,8748,41524,21052,29248,21076,16992,17016,8832,29324,8880,8896,17104,8229,8193,8257,16401,8234]
        )
        (
        .branch 40
          (
          .lpLeaf 8 [32780,20500,16420,8232,8240,8244,24640,8260,24656,8276,24664,8288,12388,4412,8532,4504,33276,16908,25112,8748,8752,16948,16956,17004,8828,4756,8856,8880,8896,13008,8233,8249,8257,4142,4122,8242]
          )
          (
          .lpLeaf 6 [20492,4112,8212,4124,4132,4152,16448,16452,4176,4188,16480,4196,4280,4348,12552,4380,12576,4388,8508,16724,4444,4480,12696,4532,4576,4596,8700,16896,4628,8732,12832,4656,16948,16960,4700,4704,21100,17024,4740,4744,4764,4816,4121,8226,4122,8246]
          )
        )
      )
    )

set_option maxRecDepth 16384 in
private def tree5_v0_sub1 : ProofTree :=
  .branch 95
    (
    .branch 3
      (
      .branch 2
        (
        .lpLeaf 4 [4112,4156,16452,4188,12388,12544,12568,4380,4500,12732,4600,12888,8261,16457,8269,12369,12373,4185,4189]
        )
        (
        .lpLeaf 2 [4132,8252,8260,8288,8332,8472,4392,8596,8792,4165,8265,4177,8277,4193]
        )
      )
      (
      .lpLeaf 10 [12304,36892,16420,4144,24636,12380,8288,28792,8320,16520,4340,12548,28936,41324,37264,12732,37320,8664,4600,4628,29272,12377,4169,4197,4201,28757,4205,12381]
      )
    )
    (
    .branch 3
      (
      .branch 2
        (
        .branch 17
          (
          .branch 24
            (
            .branch 39
              (
              .lpLeaf 2 [4132,4176,4196,8380,4404,4464,4532,4648,8213,4209,4213,4217,4221]
              )
              (
              .branch 12
                (
                .branch 4
                  (
                  .branch 36
                    (
                    .lpLeaf 2 [8612,4568,4576,4648,8321,4229,4233,4173,4237]
                    )
                    (
                    .lpLeaf 2 [8252,4396,8612,8664,8744,4153,4241]
                    )
                  )
                  (
                  .branch 40
                    (
                    .lpLeaf 2 [4176,4392,4404,4428,4516,4648,8221,8193,4241,4149,4137,4245,4249]
                    )
                    (
                    .lpLeaf 2 [8380,8492,8524,4512,8628,8672,4245,4249]
                    )
                  )
                )
                (
                .lpLeaf 3 [4132,8252,4176,4284,8432,4340,8448,12656,8568,4512,4520,8628,8744,4249,4213]
                )
              )
            )
            (
            .branch 4
              (
              .branch 36
                (
                .lpLeaf 3 [4144,4196,8432,4576,12840,4660,8792,8904,4812,4253,4229,4233,8250]
                )
                (
                .lpLeaf 2 [8252,8436,8596,4568,4652,4660,4696,8868,8904,4245]
                )
              )
              (
              .lpLeaf 2 [8240,4220,4284,4336,4352,4460,4568,8672,4648,8756,4772,4808,4812,4257]
              )
            )
          )
          (
          .lpLeaf 6 [4112,4132,20576,20580,4284,16640,16664,8476,16684,16692,4464,4500,8672,12780,8696,8792,17004,8816,17016,4752,4772,4261,4213]
          )
        )
        (
        .branch 24
          (
          .branch 39
            (
            .lpLeaf 2 [8228,8252,4164,8384,4428,4464,4476,4500,8628,4552,4656,4117,4209]
            )
            (
            .lpLeaf 6 [20528,24636,8260,4196,4252,16556,24836,4376,24884,16716,20848,4476,8628,8648,16844,16888,8812,4265,4173]
            )
          )
          (
          .branch 4
            (
            .branch 20
              (
              .branch 39
                (
                .lpLeaf 4 [4116,12316,4164,4192,4288,8452,8560,8596,4648,12888,12912,4728,12964,4229,8305,12350,4162]
                )
                (
                .lpLeaf 4 [8220,16432,4164,8348,16644,12620,16752,4568,12888,12912,4728,4772,13004,4269,4158]
                )
              )
              (
              .branch 23
                (
                .lpLeaf 6 [20488,4116,16452,8288,20616,4268,20760,4380,16752,24980,8812,17060,4269,4265,8261,4166,16446,4162]
                )
                (
                .branch 123
                  (
                  .lpLeaf 4 [8220,8260,12388,4336,8472,12620,4496,4600,4660,12888,8816,8852,4772,4808,4209,16561,12469,8261,4158,16450,4154]
                  )
                  (
                  .lpLeaf 8 [4116,16452,33028,24856,8476,8524,29040,33176,8724,8792,17004,25208,8868,17100,8365,4265,4165,24650,16446,8250]
                  )
                )
              )
            )
            (
            .lpLeaf 2 [8220,8252,8292,4288,4344,4356,4376,4428,8560,4568,4696,4716,4720,4728,8852,4174]
            )
          )
        )
      )
      (
      .branch 2
        (
        .branch 4
          (
          .branch 24
            (
            .branch 17
              (
              .branch 36
                (
                .lpLeaf 2 [4176,8292,8432,8560,8608,4532,4261,4213,4281]
                )
                (
                .lpLeaf 4 [12348,4176,8292,8436,4352,8556,8560,4500,12708,16856,12840,4153,4129,4217,4281,8274]
                )
              )
              (
              .branch 30
                (
                .lpLeaf 3 [12316,8240,4156,8380,12656,4500,4532,4552,8652,8672,8812,4261,4213]
                )
                (
                .lpLeaf 6 [4124,8252,8272,4196,12476,8384,4336,4352,8472,12572,4392,20848,20880,16844,20952,4600,25196,8229,4153,8278]
                )
              )
            )
            (
            .lpLeaf 2 [8220,8240,4232,4284,4336,4340,4460,8636,4572,4696,4716,4720,4728,4772,4808,4812]
            )
          )
          (
          .lpLeaf 2 [8220,8240,4156,4188,4192,4236,4284,4336,4340,4460,4464,4532,4552,4568,4608,4716,4728,4772,4812]
          )
        )
        (
        .lpLeaf 2 [8220,4132,8252,8288,4224,4288,4308,4336,4368,4392,4412,4428,4464,4496,4504,4568,4696,4720,4724,4728]
        )
      )
    )

set_option maxRecDepth 16384 in
private def tree5_v0_sub2 : ProofTree :=
  .branch 4
    (
    .branch 3
      (
      .branch 23
        (
        .lpLeaf 4 [8260,12372,4192,12388,4232,4292,8448,12552,12568,4380,4412,12656,4500,4668,8820,4772,4780,4269,8381,4165,4289,4186,4166,12382]
        )
        (
        .branch 2
          (
          .branch 20
            (
            .branch 36
              (
              .lpLeaf 4 [16412,4144,4192,4196,12528,4432,12728,12744,4700,4720,12972,12976,13000,4253,4233,4225]
              )
              (
              .lpLeaf 4 [4124,12356,4340,4376,8476,16788,8608,4520,8632,4560,8700,4724,12972,17072,13000,4816,4269,4241]
              )
            )
            (
            .branch 39
              (
              .lpLeaf 2 [4164,8380,4500,8628,8632,4552,4656,4780,8880,4808,4816,4117,4209]
              )
              (
              .lpLeaf 4 [8220,4164,12372,12380,4192,8292,16640,8472,4396,8592,8628,8648,4556,4568,4600,4724,4732,12972,8904,4816,4293,4165]
              )
            )
          )
          (
          .branch 24
            (
            .branch 141
              (
              .lpLeaf 8 [24624,12356,20564,24712,24732,8388,24836,8476,8508,24912,24944,8600,12712,21108,8365,8269,8262,12386]
              )
              (
              .lpLeaf 3 [4144,8252,8260,4196,4268,8452,4376,4380,12624,8560,12728,12744,8696,4608,4209,4162,4166]
              )
            )
            (
            .branch 5
              (
              .branch 37
                (
                .lpLeaf 4 [4124,16444,4164,12384,8292,12568,8556,4496,12724,4568,4624,12892,12912,4732,4776,4209,4297,4293,4165]
                )
                (
                .lpLeaf 8 [12316,12356,32848,20576,12388,12532,8448,8472,12572,12584,12652,20884,12796,21084,21104,12924,12968,8365,8397,12489,8261,24646]
                )
              )
              (
              .branch 37
                (
                .lpLeaf 4 [4124,16444,8260,12368,12384,8292,12568,12624,8556,4496,4600,12892,12912,4732,4780,4209,12497,4309,4293,4165,4198]
                )
                (
                .lpLeaf 8 [4116,16452,32848,8288,33052,29040,33176,25084,8720,8796,8816,8820,25212,25260,8365,4265,4165,24678,32838]
                )
              )
            )
          )
        )
      )
      (
      .lpLeaf 2 [8200,8240,8272,8288,4232,8364,4284,4336,4340,4432,4460,4464,4480,4572,4700,4720,4724,4732]
      )
    )
    (
    .branch 23
      (
      .lpLeaf 8 [28684,16404,4124,4128,16432,16444,8260,12372,4192,16484,16520,16540,4336,16644,16648,12568,12584,4404,16748,16764,8764,12908,12916,12928,4812,8381,4313,4317,8298,20590,16478,20570]
      )
      (
      .branch 5
        (
        .branch 15
          (
          .lpLeaf 6 [12300,16412,8224,12336,4164,20564,12384,8292,12528,24836,8472,8500,16748,4600,21080,21104,4732,8856,4776,4209,24801,12517,4329,4293,8429,4210]
          )
          (
          .branch 37
            (
            .lpLeaf 12 [24588,32796,8240,49212,8260,32868,24816,16664,16744,16748,45432,41396,41416,8696,41564,8828,49832,17096,8305,32969,49377,4337,4329,8389]
            )
            (
            .lpLeaf 36 [65548,98332,98364,16452,49232,82004,65656,98444,32948,16624,16628,33024,16644,33048,16672,147820,65936,49560,16888,82520,49756,131696,17020,148136,16557,33013,16561,147681,16581,147570]
            )
          )
        )
        (
        .branch 20
          (
          .branch 40
            (
            .lpLeaf 6 [8288,16484,8388,8552,16748,16764,25052,25104,12908,12912,12924,12928,17048,12325,8193,8337,12398,12406,8314]
            )
            (
            .branch 12
              (
              .branch 24
                (
                .branch 39
                  (
                  .lpLeaf 2 [4128,4136,8384,4312,4408,8632,4552,4624,4724,4752,4772,4253,4345,4222]
                  )
                  (
                  .lpLeaf 4 [16392,12300,12316,4128,4164,4216,4252,16576,12588,4408,12620,12624,8632,8648,8656,8668,4724,4173,4222]
                  )
                )
                (
                .lpLeaf 6 [8200,8204,24604,8224,4216,12416,4236,20672,16600,4392,8504,20956,4700,4720,21108,21116,12944,12956,17060,4780,8305,8302]
                )
              )
              (
              .lpLeaf 2 [8220,8288,8368,4288,4352,8456,4380,4428,8560,4572,4700,4716,4720,4732,8876,4226,4230]
              )
            )
          )
          (
          .branch 143
            (
            .lpLeaf 36 [114700,49180,32800,65604,131152,98400,16484,16512,147592,16580,16612,33008,114952,82200,16672,16700,115052,98684,98704,33172,49608,16888,33388,17048,17104,16557,32845,16637,32898,16490,114798]
            )
            (
            .branch 24
              (
              .branch 15
                (
                .lpLeaf 10 [36872,28684,20508,4128,36900,4136,32816,24656,4292,12528,20760,4408,33104,37232,4504,8628,33208,37320,8696,8724,4724,4117,4209,8389,4234,4222]
                )
                (
                .branch 2
                  (
                  .branch 39
                    (
                    .lpLeaf 2 [4132,4136,4164,8276,4196,8380,4408,4456,4464,8628,4552,4724,4253,4117,4238]
                    )
                    (
                    .lpLeaf 10 [40972,24604,16420,24616,41008,16520,24764,16664,8524,16748,24944,16764,8612,16820,8632,25032,8652,25084,8724,17012,8389,24722,16526]
                    )
                  )
                  (
                  .branch 39
                    (
                    .lpLeaf 2 [4128,8252,8276,8384,4408,4428,4464,4504,8628,4552,4628,4724,4780,4209,4117,4222]
                    )
                    (
                    .lpLeaf 10 [40972,24604,24616,16484,8328,24764,8448,41224,8472,8476,8488,16700,41292,8556,24944,24976,16820,8632,25032,16844,8696,25084,8724,17012,8389,16534]
                    )
                  )
                )
              )
              (
              .branch 15
                (
                .lpLeaf 1 [4124,4292,4336,4428,4496,4532,4700,4720,4780,4808,4234]
                )
                (
                .branch 141
                  (
                  .lpLeaf 1 [4104,4108,4352,4376,4408,4460,4504,4716,4736,4816,4194]
                  )
                  (
                  .lpLeaf 6 [8204,8220,4164,16564,20668,20708,4336,4344,4352,4360,16672,4396,4408,16716,4460,24984,12764,12768,4600,8704,12816,12892,12912,8820,12924,17068,17096,4269,8298,8302]
                  )
                )
              )
            )
          )
        )
      )
    )

set_option maxRecDepth 16384 in
private def tree5_v0_sub3 : ProofTree :=
  .branch 5
    (
    .lpLeaf 36 [16396,131100,49184,16432,16452,16464,131156,82016,49252,16536,16568,98504,114940,114948,16676,49460,98668,16904,16952,131684,131696,66200,17060,17100,33013,16641,16645,131297,98533,16617,49389,32922,16542]
    )
    (
    .branch 21
      (
      .lpLeaf 16 [45064,36888,45084,8224,16432,53328,12380,53344,16528,24752,12484,28916,8456,20764,57676,4432,53616,12768,57968,8820,53940,4808,4812,8213,12553,8461,4325,4369,12450,8302,28830,4202,12454]
      )
      (
      .branch 85
        (
        .lpLeaf 3 [4104,4108,8216,4124,4144,12372,8284,4192,4248,4256,8388,4388,4464,4496,4556,8676,4628,4656,4708,8820,4728,8904,4117,12565,8473,4254,8354]
        )
        (
        .lpLeaf 240 [671752,155660,671768,466972,311328,155688,516144,155716,827476,155740,671840,53368,233624,311464,209068,311480,53444,467196,258312,258360,155980,516432,672112,156104,156164,828004,672368,156284,311980,78093,78081,258277,155725,155845,258285,311454,311402,53410]
        )
      )
    )

set_option maxRecDepth 16384 in
private def tree5_v0_sub4 : ProofTree :=
  .branch 5
    (
    .lpLeaf 1 [4124,4176,4192,4236,4240,4348,4404,4456,4492,4500,4712,4720,4321]
    )
    (
    .branch 21
      (
      .branch 52
        (
        .lpLeaf 3 [12300,12308,4188,4192,4196,4308,12576,8568,12800,8756,12916,4812,4816,4129,8362,12398,12454]
        )
        (
        .lpLeaf 36 [16396,98320,114716,16416,131108,131152,16476,131168,49328,49340,16580,82120,82164,131336,16652,16656,33052,131408,131440,33168,33180,16864,131696,17012,16405,49417,16653,16657,16494,16490,16550]
        )
      )
      (
      .branch 24
        (
        .branch 2
          (
          .branch 4
            (
            .branch 40
              (
              .lpLeaf 2 [4176,4180,4196,4400,4432,4480,4516,4552,4616,4628,4668,4716,4137,4241,4153,4146,4270,4274]
              )
              (
              .branch 20
                (
                .branch 86
                  (
                  .lpLeaf 2 [4124,4128,4136,4144,4196,4280,8392,4348,4380,4464,4552,8712,4624,4237,4121,8377,8477]
                  )
                  (
                  .lpLeaf 16 [45084,28704,36904,20548,8368,20664,49352,8424,37116,8460,16676,16720,29040,8564,20860,16768,29072,29076,57796,45512,8656,8712,16956,8349,16457,20557,8210]
                  )
                )
                (
                .lpLeaf 2 [8220,8240,8276,4228,4240,4296,4340,4432,8552,4464,4468,4480,4544,4552,4556,4580,4724]
                )
              )
            )
            (
            .branch 10
              (
              .branch 52
                (
                .lpLeaf 4 [12300,8208,4124,4128,8272,8292,4348,12572,8572,4544,8652,4608,12804,8720,17004,4137,8225,8374,8378]
                )
                (
                .branch 39
                  (
                  .lpLeaf 2 [8208,4128,4164,4196,8392,4408,4428,4464,8640,4552,8672,4716,4253,4117]
                  )
                  (
                  .lpLeaf 10 [4112,36892,32816,4164,16464,16524,37048,20668,4348,24844,8468,4388,20812,4456,16748,20848,20860,8604,4516,16836,16840,20940,8672,8684,25092,21100,8481,4173]
                  )
                )
              )
              (
              .branch 20
                (
                .branch 92
                  (
                  .lpLeaf 1 [4196,4280,4284,4296,4380,4616,4624,4716,4129,4286]
                  )
                  (
                  .branch 12
                    (
                    .branch 38
                      (
                      .lpLeaf 10 [16396,8208,40988,8224,24696,24712,33064,41292,41296,41412,41416,8349,8485,16673]
                      )
                      (
                      .lpLeaf 2 [8220,4136,4228,4232,4256,8368,4392,4400,4404,4428,4548,4552,4560,4584,4724,4290,4238]
                      )
                    )
                    (
                    .lpLeaf 2 [4108,8220,4128,8232,4316,4340,4352,4428,4460,4464,4476,4548,4552,4560,4584,4716,4114,8390]
                    )
                  )
                )
                (
                .branch 39
                  (
                  .lpLeaf 2 [4136,4164,4196,8380,8392,4428,4456,4464,4476,8640,8644,4552,4724,4253,4117,4238]
                  )
                  (
                  .branch 17
                    (
                    .branch 3
                      (
                      .branch 12
                        (
                        .branch 34
                          (
                          .lpLeaf 2 [4132,8336,4396,4408,8528,8616,8676,4648,8489,4173,8394]
                          )
                          (
                          .lpLeaf 2 [8336,8496,8500,4520,8676,4656,4668,4129,4217,8394,8334]
                          )
                        )
                        (
                        .lpLeaf 2 [8216,4136,8276,4284,4340,4348,4352,4428,8560,4512,4516,4544,4580,4656,4278,4238]
                        )
                      )
                      (
                      .lpLeaf 2 [4136,8276,8292,8392,8444,8448,4428,8556,4476,4512,8640,4656,4129,4238]
                      )
                    )
                    (
                    .lpLeaf 2 [4108,4136,4180,4280,8380,4304,4364,4380,4388,4428,4464,4468,4476,8592,8640,8648,4616,4302,4238]
                    )
                  )
                )
              )
            )
          )
          (
          .branch 10
            (
            .lpLeaf 2 [4108,4124,4164,4280,4300,8404,4348,4368,4384,4428,4464,4468,4476,8592,4516,4544,4552,8684,4612,4716]
            )
            (
            .branch 39
              (
              .lpLeaf 8 [24588,8224,24612,24624,16452,32848,28864,4308,4404,4408,4412,20816,24944,8600,33220,16840,12848,4397,4401,16405,4173,32978,8318]
              )
              (
              .lpLeaf 10 [24604,8224,8228,32816,16452,16464,16552,32952,24776,8416,8440,33028,16652,16692,24944,8564,16760,16768,8588,8592,16836,16840,25036,8672,25064,16896,8744,8752,8820,24702,24766]
              )
            )
          )
        )
        (
        .branch 10
          (
          .lpLeaf 2 [8208,4124,4164,8292,4276,4280,8408,4332,4348,4368,4384,4400,8684,4612,4652,4708,4716,4728,4752,4756,4772]
          )
          (
          .branch 4
            (
            .lpLeaf 6 [12308,16412,16416,4144,8260,12368,12372,12384,8320,4240,4264,8376,8392,12492,8436,12552,4384,4424,8560,4488,8592,8596,4508,8676,8680,12780,4612,4660,4712,4720,12916,8824,8828,12972,8261,12390]
            )
            (
            .branch 2
              (
              .lpLeaf 6 [16396,24604,8224,12324,12336,24656,8292,12456,16572,16592,8436,4352,8460,4380,4424,4484,8680,4616,12904,12912,12916,12924,8852,4780,8884,17096,4393,12398,4310]
              )
              (
              .lpLeaf 4 [12316,8224,4144,8272,8292,4260,4272,8384,16616,8436,4344,8452,4396,4456,12680,4504,4576,16872,4608,4628,4660,4668,17004,4728,8828,4736,8860,8876,8322,8298]
              )
            )
          )
        )
      )
    )

set_option maxRecDepth 16384 in
private def tree5_v0_sub5 : ProofTree :=
  .branch 16
    (
    .branch 14
      (
      .lpLeaf 2 [4104,4116,8228,8240,4188,4192,4236,4288,4460,4464,8724,4660,8764,4720,4724,4816,8501,4133,4314]
      )
      (
      .branch 3
        (
        .branch 10
          (
          .branch 39
            (
            .lpLeaf 6 [4104,12304,4116,12356,12384,4196,8384,12484,4300,4356,12620,4472,8572,8596,25176,12908,12912,12968,13000,4185,4225,12537,12401]
            )
            (
            .lpLeaf 24 [8200,61456,28692,90140,28708,90160,20572,57440,8292,8388,41176,90372,8472,29004,37228,57712,70104,20984,8716,8744,8792,37484,29296,29300,70264,8852,37580,8337,8281,20793]
            )
          )
          (
          .lpLeaf 2 [4104,4116,8228,8288,4284,4356,4376,4384,4396,4460,8600,4604,8720,4664,4700,4720,4724,4780,4190]
          )
        )
        (
        .lpLeaf 2 [4104,4112,4116,8220,4132,4136,8240,4180,8288,4240,4288,4336,4344,4464,4468,4572,4700,4720,4724,4728,4202,4318]
        )
      )
    )
    (
    .branch 4
      (
      .branch 125
        (
        .lpLeaf 12 [20488,20500,36892,20528,12352,12380,28768,20580,16536,16560,16568,4296,4348,28944,12624,4464,45428,8572,16768,12844,37424,29236,8760,41532,8856,12956,8884,12329,37181,37185,49477,49481,49485,8249,16721]
        )
        (
        .branch 14
          (
          .lpLeaf 1 [4116,4124,4180,4196,4368,4400,4724,4728,4796,4437,4198,4322]
          )
          (
          .branch 40
            (
            .lpLeaf 2 [4116,4124,8232,8288,4196,8520,4480,8680,4604,4620,4656,4664,4700,4720,4780,4153,8422]
            )
            (
            .lpLeaf 36 [32776,114700,65556,65564,16448,32864,65636,32952,131276,49400,49416,16656,49452,16688,131408,33136,82320,16872,33288,33292,33300,33340,33360,82524,82528,66152,115312,66200,33448,17068,49864,16633,33113,16417,81938,16618]
            )
          )
        )
      )
      (
      .branch 9
        (
        .branch 21
          (
          .lpLeaf 4 [12300,4112,8212,4124,8232,4152,8284,4192,4196,4280,4288,8388,12488,4308,4368,12576,4392,4496,4500,12720,8716,8752,8816,13000,4345,12605,4445,8545,12645,4129,4393]
          )
          (
          .branch 34
            (
            .lpLeaf 3 [8200,4116,8232,4144,4188,8288,4268,12464,4296,4376,8560,4536,8700,4620,8828,4736,4808,4345,4449,4453,8430,4114,8434,12534]
            )
            (
            .lpLeaf 12 [8200,12300,12316,4128,41000,8240,32824,8284,32864,16484,4228,8356,24752,16572,12488,32972,32984,8416,8440,24864,4388,4416,20844,16752,4496,4500,8600,4568,41448,4596,16912,8724,8764,8792,41596,8848,8193,16741,8225,12649,8442,8446,4294]
            )
          )
        )
        (
        .branch 21
          (
          .branch 34
            (
            .lpLeaf 6 [20488,8204,4116,12312,16412,4128,20516,8240,20536,20576,8336,8368,8436,8476,20816,20848,4528,4624,21104,4724,4784,4812,4345,4413,4445,4365,4314,12526]
            )
            (
            .lpLeaf 3 [4108,4116,8220,8224,8228,4144,8248,8292,4260,8388,4300,4308,8424,8440,8528,8580,4536,4620,4656,8816,4760,4776,4808,4812,4413,4129,4354]
            )
          )
          (
          .branch 52
            (
            .lpLeaf 6 [4104,20492,4116,4124,20520,4152,20544,16480,8292,12484,4344,16672,4388,4404,8572,16892,21004,21032,16952,4668,4700,4716,4732,4776,4816,4097,4129,4461,8322,4202,4346,12458,12366]
            )
            (
            .branch 17
              (
              .branch 14
                (
                .lpLeaf 1 [4136,4192,4356,4372,4460,4476,4648,4664,4437,4465]
                )
                (
                .branch 10
                  (
                  .branch 3
                    (
                    .branch 40
                      (
                      .lpLeaf 2 [4144,8256,8288,4196,4292,4464,8664,8744,8756,4097,4241,8314]
                      )
                      (
                      .lpLeaf 3 [8200,8240,4188,4192,4196,12480,4312,4348,4368,8524,8560,8748,8792,4760,4772,4808,4345,4221,4358,8458,12558]
                      )
                    )
                    (
                    .lpLeaf 8 [20488,4144,12344,4188,24672,8292,20668,12484,16592,12532,20732,16656,20812,20848,12660,16792,12804,12840,21036,8756,21080,8852,4121,4469,4137,20754,4226,8270]
                    )
                  )
                  (
                  .branch 3
                    (
                    .branch 38
                      (
                      .lpLeaf 4 [4104,12308,8240,4192,4196,8436,4476,12740,12764,12844,4656,4700,12964,12972,12976,13000,4365,4345,16462,4374,4314]
                      )
                      (
                      .lpLeaf 4 [8248,16480,8380,4288,8436,8444,4356,12552,8524,16720,4460,8560,8572,16796,8680,8744,8748,8760,8796,4241,8470]
                      )
                    )
                    (
                    .lpLeaf 4 [4116,8228,4152,4160,8288,8292,8388,4296,4340,12540,4360,12560,4392,8496,12624,4464,4500,4648,8748,4656,4664,12892,4776,8908,4129,4469,12366,4354,12570]
                    )
                  )
                )
              )
              (
              .lpLeaf 2 [4108,8212,4192,4196,4272,8464,4396,4400,4428,4504,4560,8700,4712,4716,4720,4756,4784,8884,8210,4342,8270]
              )
            )
          )
        )
      )
    )

set_option maxRecDepth 16384 in
private def tree5_v0_sub6 : ProofTree :=
  .branch 21
    (
    .branch 9
      (
      .lpLeaf 500 [1466376,880652,294932,1757224,1683504,1097784,954448,295004,1609824,147556,221348,221356,1097904,1609916,147648,295108,954568,147668,954600,73976,147728,1466652,147744,147820,1466736,74220,512512,807512,1757808,295540,443080,442745,147837,880957,1536349,73993,295265,442725,147489,147753,954729,295198,74018]
      )
      (
      .branch 15
        (
        .lpLeaf 120 [282632,45068,299032,299036,45088,90160,417848,16452,417872,446560,90256,209072,45252,209140,164104,192796,446800,446832,29144,45656,447088,45684,447140,45744,45441,45373,164189,102665,45325,446693,61713,29061,74105,192670,45162,45218,28958,45274]
        )
        (
        .branch 2
          (
          .branch 34
            (
            .lpLeaf 120 [356380,90144,266280,45104,356408,356432,135260,266336,45216,266416,356552,225524,135436,90396,266572,45436,135568,45464,135600,90580,356976,45708,180900,180916,402120,90269,45349,45089,45449,45314,135406,135454,135458]
            )
            (
            .lpLeaf 3 [12300,4112,8220,8228,4136,4144,4164,12368,4196,4256,12488,8436,4392,4432,4500,12720,4656,8816,4760,4776,8904,12605,4445,4129,4354,4278]
            )
          )
          (
          .lpLeaf 2 [4124,8228,4144,8248,4176,8288,4236,4260,8368,4288,8424,4340,4432,4460,4464,4480,4508,4576,4624,4660,4720,4724]
          )
        )
      )
    )
    (
    .branch 9
      (
      .lpLeaf 2 [4124,4136,8292,8376,4284,8400,4340,4352,8456,4388,4396,4412,4460,8668,4612,4628,4660,4668,4708,4732,8856]
      )
      (
      .branch 4
        (
        .lpLeaf 4 [16392,8204,12316,8224,16480,8392,4336,8436,8460,4376,8492,8508,8520,8528,16792,4568,16880,4600,4628,4660,8792,16992,8816,8820,4728]
        )
        (
        .branch 10
          (
          .lpLeaf 2 [8220,4152,8292,4284,4300,4304,4340,4348,4352,8456,4408,4416,4420,4428,8552,4592,4696,4716,4720,4728,8856,4390]
          )
          (
          .branch 15
            (
            .lpLeaf 1 [4104,4108,4124,4132,4192,4336,4372,4432,4464,4700,4708,4720,4254]
            )
            (
            .branch 16
              (
              .lpLeaf 4 [16412,12324,16480,4196,12464,8380,8432,8448,16648,8476,4412,4416,12624,4456,12656,12688,4568,4572,8792,12896,4708,4716,12912,4728,4736,4226]
              )
              (
              .branch 34
                (
                .lpLeaf 1 [4108,4116,4124,4132,4336,4372,4700,4708,4720,4780,4784,4808,4334]
                )
                (
                .lpLeaf 2 [8200,4108,4124,4132,8288,4280,4296,4340,4364,4388,4400,8508,4460,4472,8600,4572,4580,4628,4660,4668,4700,4716,4724,4728,4394]
                )
              )
            )
          )
        )
      )
    )

set_option maxRecDepth 16384 in
private def tree5_v0_sub7 : ProofTree :=
  .branch 24
    (
    .branch 10
      (
      .branch 12
        (
        .branch 19
          (
          .branch 16
            (
            .branch 4
              (
              .branch 36
                (
                .lpLeaf 8 [16404,28740,8272,28828,33068,16716,16800,12708,20916,4608,4628,16936,4493,4497,12421,16789,4233,4398]
                )
                (
                .lpLeaf 8 [28680,4116,20540,32836,8272,4236,20636,12448,33068,29004,29088,4516,20916,12792,4648,4133,4189,12594]
                )
              )
              (
              .lpLeaf 2 [4104,4156,8260,4176,4252,4256,4288,4292,4392,4396,4408,4428,4512,4516,4532,4600,4648,4406]
              )
            )
            (
            .lpLeaf 2 [8200,8252,8260,4256,4264,4296,8404,4396,4400,4408,4428,4512,4516,4544,4612,4648,4410]
            )
          )
          (
          .lpLeaf 2 [4104,8208,4156,4176,4240,4252,4260,4300,4312,4400,4408,4512,4516,4536,8688,4600,8716,4648,4752,4772]
          )
        )
        (
        .branch 19
          (
          .branch 16
            (
            .branch 4
              (
              .branch 17
                (
                .branch 75
                  (
                  .lpLeaf 1 [4292,4336,4464,4516,4576,4505,4213,4166]
                  )
                  (
                  .lpLeaf 6 [4116,16444,16456,24816,4352,8452,16648,20812,16752,20896,4516,20916,4576,4648,4261,4185,4166,8510,8514]
                  )
                )
                (
                .branch 36
                  (
                  .lpLeaf 2 [4116,4164,8264,4176,8472,4428,8560,4512,4532,4556,4648,4229,4185,4398]
                  )
                  (
                  .lpLeaf 3 [8252,8260,4176,12484,4352,12568,4396,8504,4428,12704,8628,4560,4716,4213,4422,8510,8514]
                  )
                )
              )
              (
              .lpLeaf 2 [8200,8252,8260,4288,4356,4376,4384,4392,4396,4408,4428,8560,4512,4516,4532,4600,4648]
              )
            )
            (
            .lpLeaf 2 [8200,8252,8260,4168,4296,8404,4384,4388,4400,4408,4428,8560,4512,4516,4544,4612,4648,4426]
            )
          )
          (
          .lpLeaf 2 [8200,8208,8252,4296,4376,4380,4396,4400,4408,4428,4512,4516,4532,8688,4600,8716,4648,4426,8526]
          )
        )
      )
      (
      .lpLeaf 2 [8200,8216,4132,8248,8272,4284,4352,4380,4388,8492,4404,8528,8600,4512,4520,4548,4616,8716,4648]
      )
    )
    (
    .lpLeaf 4 [12308,16408,12324,16440,12348,12372,16484,4288,4292,8452,4384,12580,8488,4404,4608,4616,16908,4648,12844,4660,4668,12900,8848,4764,12972,4434,4438]
    )

set_option maxRecDepth 16384 in
private def tree5_v0_sub8 : ProofTree :=
  .branch 12
    (
    .branch 161
      (
      .lpLeaf 16 [45064,8208,8212,45092,20520,61496,20540,4160,36944,32852,4216,4220,37000,20620,4240,61608,61648,8408,49448,16688,12600,37180,8568,4588,4700,29284,29288,58008,8860,4784,4185,4189,4205,4442,57694,8546,8550,57706]
      )
      (
      .branch 4
        (
        .branch 17
          (
          .lpLeaf 4 [8200,8212,8248,12348,4176,16468,8284,4220,4224,8324,4236,8344,8380,4300,8400,8492,4400,4432,4516,12844,4656,8784,8804,4752,8856,8876,4137,4438,8486]
          )
          (
          .branch 16
            (
            .branch 19
              (
              .branch 8
                (
                .lpLeaf 20 [81928,57356,24604,24636,36944,69716,24700,57480,57500,82256,12760,12764,82476,37464,12920,37500,12928,82584,24741,37230]
                )
                (
                .branch 30
                  (
                  .lpLeaf 3 [4124,4156,4176,12372,8328,8352,12484,12624,12844,8792,4732,12944,12952,4261,8562]
                  )
                  (
                  .lpLeaf 2 [8200,4176,4180,4232,4252,4256,4284,4392,4396,4412,4432,4568,4572,4576,4648,4652,4664,4728,4736,8856,4466]
                  )
                )
              )
              (
              .lpLeaf 4 [4108,4116,12316,12348,8312,4224,8332,4260,8380,8388,4312,8488,12624,12744,4568,4604,4608,12844,4660,8792,12896,4716,4728,4736,8848,17048,4764,4470]
              )
            )
            (
            .lpLeaf 4 [12296,4116,16440,12368,16468,12420,12432,4252,4260,8360,4300,8492,8496,4412,8528,4580,4588,8716,16940,12904,8820,4728,17048,4764,4474,4478]
            )
          )
        )
        (
        .lpLeaf 4 [16392,4124,16424,8248,16464,8312,8316,4232,4256,8360,12476,16592,4392,12588,4408,12620,8624,8680,8716,4628,4648,12844,4664,8808,4732,17048]
        )
      )
    )
    (
    .branch 7
      (
      .branch 161
        (
        .lpLeaf 36 [131084,16400,16404,16408,98340,49192,16440,49212,82000,65620,16480,16564,98492,32960,98500,131280,16612,16748,16760,16768,131504,115244,66148,82536,148112,131752,131784,16473,16742,33122,16758,33154,82262,16774]
        )
        (
        .lpLeaf 500 [1851404,876560,98324,196632,974884,1073192,196664,98364,487488,1851464,98380,1560656,290900,1851488,196784,975036,98496,1949892,684232,1171664,98560,98604,975180,876880,98668,98708,291272,197072,1270248,197100,2048556,1659472,197208,488032,291428,1561212,98968,98980,98996,1852104,196773,98717,98721,98421,98690]
        )
      )
      (
      .branch 44
        (
        .lpLeaf 1 [4112,4120,4136,4152,4176,4192,4360,4380,4476,4584,4628,4632,4664,4716]
        )
        (
        .branch 4
          (
          .branch 19
            (
            .branch 78
              (
              .lpLeaf 3 [4104,4108,8220,12352,4164,8272,4192,8292,4296,8444,8456,8460,4384,8496,4464,4536,4552,4604,4608,4660,4704,4732,4752,4760,4784,4517,4521]
              )
              (
              .branch 8
                (
                .branch 30
                  (
                  .lpLeaf 20 [12308,81948,57396,45120,12368,69716,24672,57444,24728,57540,37064,24780,69968,24948,70088,45548,12800,12828,12844,12892,57956,12916,12920,58024,12980,12453,12377,12717,24989]
                  )
                  (
                  .lpLeaf 10 [24588,12308,4124,4136,4148,12348,16448,36932,8272,32852,4188,32864,8292,16536,8444,28936,28940,12560,33048,29008,33172,4540,4568,4576,4612,37420,4696,8796,21092,4724,4728,8876,33181,8625,4189,4205]
                  )
                )
                (
                .branch 151
                  (
                  .lpLeaf 3 [8232,4156,12356,4284,8400,4312,8432,4340,8456,4368,12572,8492,8528,4468,4588,12844,8856,4764,8904,4261,4213,4490]
                  )
                  (
                  .branch 16
                    (
                    .lpLeaf 500 [315412,1892380,315432,946236,159812,1892424,475216,1577044,159836,1736800,159844,159940,315608,1892592,159992,1106176,790788,1106184,1421648,160108,1737072,160188,1421768,160224,160252,160256,2048556,1106520,315996,475764,316024,160380,160412,160428,159833,159837,159853,160138]
                    )
                    (
                    .lpLeaf 12 [16404,8220,41028,28744,12368,41044,32864,16484,41144,28876,8436,33032,20748,20768,20772,20784,33104,33136,8656,8680,37356,20996,4640,33324,12848,16948,21092,4716,4724,12956,4776,12976,4788,4189,4494]
                    )
                  )
                )
              )
            )
            (
            .lpLeaf 2 [4124,4156,4160,4180,4192,8292,4292,4300,8432,4360,4364,4384,4396,4400,4432,4592,4604,4608,8716,4652,4656,4660,4696,4704,4760,4438]
            )
          )
          (
          .lpLeaf 2 [4108,8232,4152,8264,8272,8288,4264,4284,8400,4348,4352,8456,4380,4428,8560,4528,8716,4648,4652,4664,4712,4226,4150]
          )
        )
      )
    )

set_option maxRecDepth 16384 in
private def tree5_v0_sub9 : ProofTree :=
  .branch 15
    (
    .branch 17
      (
      .lpLeaf 4 [8200,8216,12320,8228,8248,4168,16468,12384,4196,8432,8444,8452,8468,4404,8512,4424,4456,4472,4492,8596,8748,8772,4684,8784,16996,4796,4533,4537,12690]
      )
      (
      .branch 6
        (
        .branch 24
          (
          .lpLeaf 24 [36896,98356,4152,90188,77904,4180,94308,4276,57528,37116,94468,37144,4380,57636,57640,37172,57684,4472,4528,41400,12740,4552,8652,41424,53716,49628,4584,41604,4752,4541,4545,12741,4553,8653,61494,20774,4502,4506]
          )
          (
          .branch 12
            (
            .lpLeaf 100 [303116,36892,73764,36920,106560,266316,180308,335968,131200,266372,323740,12448,106676,409896,336212,37348,373276,37420,143952,229980,373348,37496,373384,37516,278973,410065,74197,37221,37337,37341,303585,37349,98793,74142,49206]
            )
            (
            .branch 32
              (
              .lpLeaf 240 [983068,229412,684084,684088,303176,454732,303184,684116,758100,78252,303576,684516,303592,152108,78404,684632,303708,533104,152196,684680,684688,758424,78524,910024,78540,303593,152001,78317,152025,229845,78238]
              )
              (
              .lpLeaf 10 [8224,4132,16440,12356,20552,24652,12372,41056,32952,8444,20740,8472,33060,12584,8500,12628,20856,20884,16860,21020,4648,12856,12864,8772,8792,8796,33380,12912,8828,17028,4744,20925,8641,8486,20898,4518,28726]
              )
            )
          )
        )
        (
        .lpLeaf 2 [8204,8228,8244,8272,8292,4304,8452,4372,4376,4388,4392,4400,4416,4448,4596,4688,8808,4720,4740,4744,8856]
        )
      )
    )
    (
    .lpLeaf 2 [8220,8224,8244,8256,8268,8272,8292,4328,4336,4340,8452,4364,4404,4416,4424,4436,4572,4700,4732,4740,4744,8856]
    )

set_option maxRecDepth 16384 in
private def tree5_v0_sub10 : ProofTree :=
  .branch 6
    (
    .branch 10
      (
      .lpLeaf 4 [12304,4116,8220,8248,4156,4164,12364,12384,12388,12532,4344,12552,8484,4408,8536,8676,4620,4636,4648,4672,4676,8792,8824,4792,4593,8693,4601,4522,4526,8486,8626]
      )
      (
      .branch 24
        (
        .lpLeaf 1000 [1978384,3391516,1413160,2261044,1413176,426044,708676,2687052,3674192,143448,3674212,1978612,143608,1978620,1696000,282884,3674376,565528,143652,143676,1978708,1978712,1978716,283032,143776,143784,991660,709048,1556932,1413576,283084,1696208,1978844,2122216,565757,426497,143877,143813,143817,2122166,143786,143414,283066,143790,426278,565694]
        )
        (
        .lpLeaf 2 [8208,8220,8256,8268,4176,8292,4312,4340,4344,4360,4440,4564,4568,4572,4576,8732,4704,4728,4732,4740,4756,4780,4800]
        )
      )
    )
    (
    .branch 23
      (
      .lpLeaf 1 [4108,4112,4160,4164,4172,4196,4360,4364,4376,4416,4440,4680,4704,4546]
      )
      (
      .branch 4
        (
        .branch 22
          (
          .lpLeaf 5000 [1757192,5562388,19898396,17264684,294960,16093236,294968,880700,18726976,5267532,8192080,12582996,2048096,18432100,1757336,19898608,295156,295160,880896,7610632,7901452,10826000,295196,14922044,1757596,1171888,295384,10826220,295424,2048536,1171996,295464,881232,12874324,11121240,7316060,1172068,12874392,3220124,2048672,295592,881328,2343604,295433,881165,3805613,1757597,1171961,881169,295445,295021,1171993,3219910,2048458,295374,3219922,585782]
          )
          (
          .branch 7
            (
            .lpLeaf 500 [1658892,147476,1171500,1511476,389176,1609792,290892,438352,1609812,389216,1658980,389300,975044,975048,684236,291024,98536,438608,1462620,291172,291204,197040,98760,147924,98784,975340,148016,389700,148044,1172052,1024600,438876,438884,291440,148088,148096,1364616,1512088,148136,148148,148164,147621,147997,291245,147869,147881,389665,389510,147926,98778,389586]
            )
            (
            .branch 30
              (
              .lpLeaf 16 [8212,65564,8232,16444,41024,24656,49236,57440,16484,32912,16536,16620,33104,24924,33124,49564,16876,57868,57924,8776,33360,33364,16984,16988,25188,8828,8856,8357,4637,4621,8621,20893,8617,49618,29150]
              )
              (
              .lpLeaf 100 [73748,335900,290860,73784,360512,311372,118864,49236,24668,360544,409700,311536,49404,217352,217356,192784,49432,98640,242012,98660,49620,25048,25056,193004,49676,25104,242204,143940,25160,217688,98908,266848,74340,98928,25216,193160,25268,49856,49585,24669,25001,24685,25046,119250]
              )
            )
          )
        )
        (
        .lpLeaf 4 [12328,4160,16452,4172,12368,16480,16484,4316,16624,12544,12552,4368,12564,16664,12620,4440,4444,8544,8548,4588,16964,12880,4696,4704,12904,4578]
        )
      )
    )

set_option maxRecDepth 16384 in
private def tree5_v0_sub11 : ProofTree :=
  .branch 24
    (
    .branch 15
      (
      .branch 14
        (
        .lpLeaf 4 [12296,4124,16424,4144,16436,8376,8444,4360,8484,16696,16752,4544,16848,12816,17004,17028,12837,12629,4573,12741,8678]
        )
        (
        .lpLeaf 3 [4124,8232,8244,4164,8268,4176,4180,12388,8376,4348,8456,8484,4408,8536,4520,4532,4536,4544,8660,4604,4692,4800,4473,4649,4258,4586,8246,8686,4538]
        )
      )
      (
      .branch 2
        (
        .branch 14
          (
          .lpLeaf 500 [1384464,389148,57380,1495080,221232,499764,1937472,1605712,110676,1937496,610404,1659056,389364,1437980,389428,57656,442684,110936,221560,1327484,110976,57764,1495464,111048,389580,57872,1606164,1548824,111164,1938028,332416,221733,110933,111149,1991217,721461,57913,111165,111093,389489,221761,664050,57846,111030,221690]
          )
          (
          .branch 9
            (
            .lpLeaf 120 [311312,401448,45108,356416,135236,90184,446544,356440,225380,446640,45240,45248,446748,45348,90420,135480,90456,266620,45476,401832,45496,356828,45536,90600,90620,45580,45584,266772,180760,45628,45696,492081,135733,45637,180809,135757,45649,90681,45609,90622,135666,45110]
            )
            (
            .branch 40
              (
              .lpLeaf 24 [32808,32820,32824,32836,32840,65612,65616,32852,65636,98612,33084,33112,33152,33188,33192,33224,66024,66044,33296,33312,33340,33344,33412,32809,12289,12849,12861,12885,33206,32818,86530]
              )
              (
              .lpLeaf 36 [98320,32796,98344,49204,32836,114768,98404,147632,33020,114972,16692,82232,16732,33144,16764,33152,33188,65960,16816,16836,33232,98776,115176,16884,16888,33280,33296,49684,49688,16928,16960,115284,17004,33408,115332,148017,16409,16937,16830,16438,49650]
              )
            )
          )
        )
        (
        .lpLeaf 3 [8220,4136,8244,12344,12364,4176,4272,4308,8440,4356,4380,8500,8508,8552,4464,4476,8600,4520,8652,8672,12776,4628,4632,8832,12932,4526]
        )
      )
    )
    (
    .lpLeaf 2 [8208,8220,8224,8256,8268,4176,8292,4312,4340,4344,4360,4408,8668,4576,8732,4728,4732,4736,8836,4756,4764,4788]
    )

set_option maxRecDepth 16384 in
private def tree5_v0_sub12 : ProofTree :=
  .branch 40
    (
    .lpLeaf 3 [12308,12320,12340,8268,4176,4188,4192,12440,12616,4528,8700,8792,12948,4697,4701,4593,12806,4618]
    )
    (
    .lpLeaf 24 [28680,98316,40980,77868,98364,69708,69780,28824,98460,20684,78128,57656,8512,12612,70128,98840,29264,70232,29284,29332,70296,8597,8801,12901,98921,29194]
    )

set_option maxRecDepth 16384 in
private def tree5_v0_sub13 : ProofTree :=
  .branch 19
    (
    .branch 95
      (
      .lpLeaf 3 [8200,4120,4148,8252,8260,4176,4192,4240,4244,4252,8360,12616,4592,4624,8772,8804,4740,4784,4125,4409,4501,4169]
      )
      (
      .branch 2
        (
        .branch 39
          (
          .lpLeaf 2 [8216,8252,4164,8412,4552,8732,8768,8804,8864,8872,4117]
          )
          (
          .lpLeaf 10 [8216,24604,8244,16452,8272,8284,32864,8332,24728,16544,33000,8512,8660,16864,8684,41476,16920,16924,16948,16960,17016,17028,33440,8888,8229,8249]
          )
        )
        (
        .lpLeaf 2 [8244,8256,8260,4244,4252,4260,4332,4408,4420,4424,4440,8684,4612,4672,4676,4696,4728,8856]
        )
      )
    )
    (
    .branch 16
      (
      .branch 36
        (
        .lpLeaf 4 [8212,8220,16444,8312,8348,8524,4524,4552,8716,8728,8732,4652,16984,8812,4744,8856,8864,8872,8321,8813,8817,8597,8718,8722]
        )
        (
        .branch 2
          (
          .branch 20
            (
            .branch 39
              (
              .lpLeaf 4 [4140,8260,12364,16476,4316,8512,16820,4552,4564,16924,12864,4752,12948,4772,8441,4622]
              )
              (
              .lpLeaf 3 [8220,4148,4188,4192,4256,12676,12792,4620,4636,4644,4648,4716,8824,8852,4792,4161,4133,4153,8722,4630]
              )
            )
            (
            .lpLeaf 2 [4124,4148,4188,4192,4216,4232,4256,4316,4476,4484,4532,4600,4620,4632,4652,4716,4728,4740,4768,4772,4626]
            )
          )
          (
          .lpLeaf 2 [8252,8288,4236,4252,4260,4320,4416,8572,4600,8716,8728,8744,4660,4672,4676,4696,4634]
          )
        )
      )
      (
      .branch 89
        (
        .lpLeaf 6 [4104,8220,20540,16452,8264,24652,8320,12452,4264,16580,20712,4332,8492,20964,4588,20984,12828,12852,4696,8824,8848,17048,4776,4097,8821,4121,4394]
        )
        (
        .branch 95
          (
          .lpLeaf 4 [16392,4156,8284,12432,4252,12456,16712,8636,4564,12812,8728,12880,4696,4708,4137,8505,12586,4638,4642,12838]
          )
          (
          .lpLeaf 8 [12296,20500,4148,20552,4176,4188,8336,12436,20636,8356,4264,4328,8428,12600,8516,20808,25068,8696,29192,29196,8728,8756,4672,21060,4688,21080,29292,4744,8852,21144,4768,4796,4137,4161,4394]
          )
        )
      )
    )

set_option maxRecDepth 16384 in
private def tree5_v0_sub14 : ProofTree :=
  .branch 17
    (
    .branch 14
      (
      .branch 40
        (
        .lpLeaf 4 [12308,16416,8252,16448,12360,4176,4408,16712,4636,12840,4652,12852,8856,4784,4792,8908,12837,4161,4137,4153,12818]
        )
        (
        .lpLeaf 8 [12296,12308,4148,8252,24640,8268,4176,24672,4240,20628,8344,8396,24880,16696,8516,4428,24964,20972,25116,21032,4652,8768,29304,8852,4784,8741,8533,8805,4409,25106]
        )
      )
      (
      .branch 92
        (
        .lpLeaf 4 [12296,16428,8244,8252,8256,16460,8272,4216,8316,4224,4248,12488,8628,8664,4592,8756,16960,8880,4225,4305,8217,4153,4650,4654]
        )
        (
        .branch 2
          (
          .branch 24
            (
            .branch 19
              (
              .branch 18
                (
                .branch 40
                  (
                  .lpLeaf 4 [12368,16688,12608,8536,4516,12716,16868,4672,4137,4729,8285,4658,16950]
                  )
                  (
                  .lpLeaf 3 [4140,4156,8256,4176,4220,8324,8392,4304,4392,4440,12716,8640,4568,4576,4501,4189,8754,8762]
                  )
                )
                (
                .lpLeaf 2 [4120,8224,4160,8316,4328,4408,4416,4420,8612,4568,4576,4584,4588,8768,4501]
                )
              )
              (
              .branch 18
                (
                .branch 95
                  (
                  .lpLeaf 1 [4128,4176,4216,4240,4424,4524,4592,4409,4670]
                  )
                  (
                  .lpLeaf 3 [4156,4160,4176,4216,8316,4248,4296,4316,4332,8496,4516,8620,4528,4532,4572,4592,8744,4137,4674,4666,4654,12870]
                  )
                )
                (
                .lpLeaf 2 [8224,8256,4216,4220,4240,4328,4408,4420,4424,4428,8612,4568,8704,8768,4716,4670]
                )
              )
            )
            (
            .lpLeaf 2 [4128,4140,4156,4160,8268,4176,4216,4220,4244,4296,4568,4592,4632,4636,4660,4672,4700,4744,4768,4792,4812,4682]
            )
          )
          (
          .lpLeaf 2 [8224,4148,8256,8268,4216,4224,4244,4332,4408,4420,4424,4440,4568,8684,4632,4660,4696,4740,4744,8856]
          )
        )
      )
    )
    (
    .branch 58
      (
      .lpLeaf 1000 [1200136,401428,2199580,2199584,200756,602172,3297344,3899468,200784,3899488,303228,1900672,802968,802972,102560,999588,901296,999604,3498296,201048,201136,3899864,3101152,401944,3498524,401972,3498616,3900036,201352,201364,201380,201392,103037,103001,401465,201337,602410,200998,1901134,401790]
      )
      (
      .branch 14
        (
        .lpLeaf 10 [16392,24596,32796,16436,24636,24652,8284,16528,24724,24900,16716,41332,8588,8636,41456,8724,16920,8772,33400,25220,17044,25240,8505,8730,16918,8698,8722]
        )
        (
        .branch 18
          (
          .branch 19
            (
            .branch 30
              (
              .lpLeaf 3 [4104,4116,12312,12316,8224,12384,8332,8516,8536,12780,12900,12936,4752,4501,4737,4690]
              )
              (
              .lpLeaf 6 [12296,12308,4120,4128,4176,4188,16480,4228,12424,12428,20648,20688,20776,4408,24900,8536,4576,16868,12780,4612,4708,17016,17028,8840,8852,4409,4205]
              )
            )
            (
            .branch 40
              (
              .lpLeaf 6 [16404,12320,4160,8268,12368,16472,12380,8288,12444,12496,8420,12592,8516,8524,4568,12792,8792,4716,12912,4728,8840,8852,8864,8868,12325,4409,20530,8786]
              )
              (
              .lpLeaf 24 [53256,20500,53276,98364,77920,53368,45188,45204,12440,45212,12488,32972,12588,53552,65860,12620,65880,20948,86512,86616,12900,86636,78472,21136,21180,12693,12897,12886,33362]
              )
            )
          )
          (
          .branch 19
            (
            .branch 135
              (
              .lpLeaf 6 [24584,12316,24608,8252,8256,8260,4176,24668,12420,12432,12452,4296,8400,24900,24920,8676,4608,8708,16912,8357,16809,25221,25225,25229,8746,4458]
              )
              (
              .lpLeaf 8 [12296,16404,32800,24636,4164,4176,4220,20620,8336,20632,28828,4304,12600,33092,4440,4564,8688,4612,29248,4676,29284,25200,8852,25240,4784,4501,4189,4205,29034]
              )
            )
            (
            .lpLeaf 2 [8200,4128,8256,4240,4252,4256,4296,4396,4420,8524,4452,8636,4672,4676,8792,4720,8856,8554,4630,4478]
            )
          )
        )
      )
    )

set_option maxRecDepth 16384 in
private def tree5_v0_sub15 : ProofTree :=
  .branch 17
    (
    .lpLeaf 2 [8256,8268,4176,8288,4324,4328,4336,4340,4360,4368,4440,8552,4476,4492,4568,4588,8740,4660,4672,4676,4696,4820]
    )
    (
    .branch 7
      (
      .lpLeaf 2 [4104,4108,8256,8268,8288,4272,4300,4324,4328,4408,4416,4420,4440,8560,4572,4588,8732,4696,4728,4740,4744,4486]
      )
      (
      .branch 18
        (
        .lpLeaf 2 [4116,8220,4156,8268,4188,4192,4324,4328,4336,4344,4368,8552,4476,4492,4556,4572,4576,8688,4696,4740,4744,4792,4820]
        )
        (
        .branch 3
          (
          .lpLeaf 2 [4116,4156,8260,8268,4176,4188,4332,4360,4376,4380,4408,4424,4524,8688,4600,4660,4672,4700,4760,4768,4792,8904,4426]
          )
          (
          .branch 22
            (
            .lpLeaf 2 [4116,4156,4172,4192,4252,4304,8432,4356,4360,4364,4388,8512,4460,4468,4476,4592,8728,4688,4696,4708,4812,8809,4701,4593,4618]
            )
            (
            .branch 43
              (
              .lpLeaf 1 [4160,4172,4272,4292,4328,4420,4440,4524,4696,4744,4760,4808,4698]
              )
              (
              .lpLeaf 2 [4116,4156,4160,8268,4176,8288,4328,4336,4340,4360,4368,4416,8564,4476,4568,4592,8720,4632,4664,4672,4696,4740,4756,4702,4630]
              )
            )
          )
        )
      )
    )

set_option maxRecDepth 16384 in
private def tree5_v0_sub16 : ProofTree :=
  .branch 18
    (
    .branch 14
      (
      .lpLeaf 1 [4144,4184,4192,4232,4248,4360,4468,4476,4484,4624,4660,4716,4437,4602]
      )
      (
      .branch 3
        (
        .branch 145
          (
          .lpLeaf 3 [4104,8216,8220,4144,8248,4156,4160,4172,4192,4196,4292,4312,8412,4344,4368,4380,8524,4440,4484,4488,8676,4588,4600,4760,4808,4345,4753,4757,4393,4121,8802]
          )
          (
          .branch 9
            (
            .lpLeaf 10 [8200,40984,24604,41020,16452,24664,24672,8388,32988,16612,24824,8452,16676,8512,8548,16776,24980,8600,25048,25072,16984,25208,8888,8904,8916,8193,16682,16998]
            )
            (
            .branch 2
              (
              .branch 24
                (
                .branch 17
                  (
                  .branch 19
                    (
                    .lpLeaf 1 [4120,4156,4196,4348,4352,4408,4484,4544,4672]
                    )
                    (
                    .branch 83
                      (
                      .lpLeaf 8 [32792,8248,8272,20568,12388,20700,8440,24828,12544,12632,12676,20872,12692,25012,20960,8676,8233,8193,12353,8857,25194]
                      )
                      (
                      .lpLeaf 3 [8216,8240,4156,4172,4176,4216,4248,4316,8444,8448,4424,12668,8580,4508,8624,4532,4544,12864,4137,8810]
                      )
                    )
                  )
                  (
                  .lpLeaf 6 [16408,8240,4156,8268,20560,12388,4232,8360,20700,8468,16668,8504,12620,4440,4484,12680,8588,16816,8632,16844,8708,21124,4097,4718,16682,8574]
                  )
                )
                (
                .lpLeaf 2 [4112,4120,4124,4152,4156,4164,4172,4176,4196,4320,4364,4380,4388,4492,4496,4592,4664,4672,4696,4720,4740,4756,4772,4820,4394]
                )
              )
              (
              .lpLeaf 2 [4120,4144,4152,8252,4164,4172,4184,8288,4196,4224,4268,8416,4388,4424,4428,4476,4488,4592,4660,4672,4696,4720,4394,4426]
              )
            )
          )
        )
        (
        .branch 9
          (
          .lpLeaf 4 [8200,16412,16444,8280,16480,8312,4224,8336,8392,12508,4320,4340,4360,8548,8560,8564,8584,12688,8664,16880,8792,8824,8840,4665]
          )
          (
          .branch 34
            (
            .lpLeaf 1 [4116,4124,4156,4188,4336,4372,4528,4544,4564,4772,4808,4722,4334]
            )
            (
            .lpLeaf 2 [8220,4144,8252,8268,4188,4192,4196,4300,4312,4336,4344,4360,4364,4400,4408,8580,4532,4564,4568,8688,4728,4740,4792,4808]
            )
          )
        )
      )
    )
    (
    .branch 9
      (
      .lpLeaf 1 [4108,4116,4156,4164,4196,4300,4320,4384,4592,4600,4660,4752,4804,4726]
      )
      (
      .branch 3
        (
        .lpLeaf 8 [12296,20496,8216,12348,20544,32836,24652,12384,20580,20696,20716,4372,4376,20768,8484,12600,12608,4424,12696,8624,20972,20984,25140,25152,8772,8804,4756,12952,17056,8868,8872,8888,4394,12626,4730]
        )
        (
        .branch 22
          (
          .lpLeaf 1 [4108,4156,4196,4312,4356,4372,4376,4400,4416,4632,4688,4708,4812,4713,4618]
          )
          (
          .branch 16
            (
            .lpLeaf 2 [8220,8252,8268,4192,8292,4288,4292,4336,4340,4356,4360,4408,8512,4440,4564,4568,4636,4672,4696,4728,4752,4796,4630,4734]
            )
            (
            .lpLeaf 4 [4104,4116,12316,16440,4156,12384,4196,4292,4296,8396,4312,12508,4344,12540,4356,4368,4384,4400,4408,4416,12620,12644,12696,4580,12780,4624,4660,4672,12868,12900,4716,12912,12944,4760]
            )
          )
        )
      )
    )

set_option maxRecDepth 16384 in
private def tree5_v0_sub17 : ProofTree :=
  .branch 9
    (
    .branch 15
      (
      .lpLeaf 3 [12296,12300,8232,4164,12384,12496,12580,12588,12644,12696,8732,4676,4696,8796,8804,4736,8840,4457,4473,12342,4738]
      )
      (
      .branch 21
        (
        .lpLeaf 1000 [3035144,3338252,532504,909340,757792,2883624,606264,2199620,3035216,606296,3260512,835684,151748,3338440,78040,3866844,78048,757988,78056,758008,151824,3035420,151840,78120,2580780,78144,3187044,532848,151952,151956,2732440,151980,152024,606688,152044,303616,303628,2126364,533028,303664,303668,1516100,2957904,229976,78448,758388,533112,1213064,78476,152208,684704,152260,151933,3338557,2883933,78393,151849,151945,152221,532841,533126,1139330,78474]
        )
        (
        .branch 3
          (
          .branch 92
            (
            .lpLeaf 10 [24584,24600,24624,16436,24636,8256,32836,8272,8288,8352,16552,16596,8412,16608,16616,16672,8632,8672,8680,8688,25084,8732,16948,25148,8792,8824,8832,8844,17072,16385,8865,8861,8553,33422,16682]
            )
            (
            .lpLeaf 12 [16404,8216,4124,41024,8260,8264,28752,41048,41056,41060,41184,37096,4352,33032,28956,12576,4388,4416,33092,4484,4496,4584,4588,45564,12800,29196,16924,4644,16948,16952,21052,4696,12924,29356,8900,8916,4345,4393,4457,4394,4426,8838,21122]
            )
          )
          (
          .lpLeaf 2 [8200,8220,8272,4184,8288,4300,4316,4320,4336,4340,4364,4396,4420,4452,4468,8600,4572,8688,8732,4700,4732,4744,8884]
          )
        )
      )
    )
    (
    .branch 14
      (
      .lpLeaf 2 [4112,8220,8244,4160,8272,8292,4352,8456,4364,4372,8496,4408,4412,8512,4436,4712,4720,4724,4732,4740,4748,8856,4780]
      )
      (
      .branch 16
        (
        .lpLeaf 2 [8220,8224,8244,8272,8292,4316,4336,4340,4352,8456,4412,4416,4420,8532,4444,4572,8788,4700,4732,4744,4748,8856]
        )
        (
        .branch 24
          (
          .branch 4
            (
            .lpLeaf 2 [8220,8244,8272,8292,4328,4340,4348,8456,4364,4412,4420,4424,4432,8552,4536,4552,4560,4584,4596,4692,4740,4748,4150]
            )
            (
            .branch 15
              (
              .lpLeaf 2 [8200,4120,8220,8224,8244,4152,8276,4336,4348,4372,4408,4420,4440,8600,4528,8640,4552,4564,4740,8876,4754]
              )
              (
              .branch 18
                (
                .branch 21
                  (
                  .lpLeaf 1 [4124,4176,4304,4316,4340,4360,4432,4440,4456,4488,4500,4528,4564,4413]
                  )
                  (
                  .branch 17
                    (
                    .branch 2
                      (
                      .branch 19
                        (
                        .lpLeaf 4 [12328,16464,16484,16584,8412,8436,8444,8448,12632,16744,4480,4484,12680,8616,8620,8644,8680,4672,4680,4758]
                        )
                        (
                        .branch 34
                          (
                          .lpLeaf 1 [4176,4336,4372,4432,4440,4456,4488,4524,4548,4762,4334]
                          )
                          (
                          .lpLeaf 2 [4152,8272,8292,4296,4336,4340,4364,4412,4424,8552,4472,4476,4484,4512,4520,4536,4580,4584,4656,4672,4766,4770]
                          )
                        )
                      )
                      (
                      .lpLeaf 2 [8224,4152,8272,4216,8332,4240,4328,4340,8568,4480,4488,4492,8592,8616,4528,8680,4656,4672,4774,4766]
                      )
                    )
                    (
                    .lpLeaf 2 [4108,4128,8272,8292,4248,8412,4340,8456,4364,8472,4400,4408,4432,4440,4488,4492,8624,4548,4560,4564,4584,4774,4534]
                    )
                  )
                )
                (
                .lpLeaf 4 [16392,12320,16452,16464,4280,4296,4308,12508,12540,12556,8472,4380,4388,4396,8504,4420,12616,4432,4440,16792,4512,4520,8620,12720,12740,4596,8768,12972,4792,4150]
                )
              )
            )
          )
          (
          .lpLeaf 4 [16400,16412,4152,12368,16484,4324,4328,4344,12540,12552,12556,12600,12616,4440,16744,4576,4584,8692,16924,8752,4688,8808,4724,4728,8828,12932,4744,4764,4768,4780,8912,4150]
          )
        )
      )
    )

private def tree5_v0 : ProofTree := (.branch 50 tree5_v0_sub0 (.branch 11 (.branch 18 (.branch 19 (.branch 16 (.branch 10 tree5_v0_sub1 tree5_v0_sub2) (.branch 15 tree5_v0_sub3 tree5_v0_sub4)) (.branch 20 tree5_v0_sub5 tree5_v0_sub6)) (.branch 3 tree5_v0_sub7 tree5_v0_sub8)) (.branch 5 tree5_v0_sub9 (.branch 8 tree5_v0_sub10 (.branch 6 tree5_v0_sub11 (.branch 10 (.branch 4 (.branch 12 (.branch 22 tree5_v0_sub12 (.branch 3 tree5_v0_sub13 tree5_v0_sub14)) tree5_v0_sub15) tree5_v0_sub16) tree5_v0_sub17))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma g5_nd_ok : nodupFast masks5.toList = true := rfl
set_option maxRecDepth 32768 in
private lemma g5_lt_ok : masks5.toList.all (fun m => Nat.blt m 67108864) = true := rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma g5_raw_ok : checkRawCores rawCores5 = true := rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma g5_cp_ok : checkCoreProvsBM masks5.size mBM5 rawCores5 coreProvs5 = true := rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma g5_cis_ok : checkCanonISBM masks5.size mBM5 canonIS5 = true := rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma g5_clq_ok : checkClqsStaticBM masks5.size mBM5 clqs5 = true := rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma g5_orb0_ok : checkOrb0BM masks5.size mBM5 rBM5 orb0_5 = true := rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma g5_no0_ok : checkTreeSIMD masks5.size canonIS5.size coreProvs5.size clqs5.size mBM5 cisPk5 cpBM5 clqPk5 17 tree5_no0 [] (List.range 26) = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree5_v0_sub0_ok : checkTreeSIMD masks5.size canonIS5.size coreProvs5.size clqs5.size mBM5 cisPk5 cpBM5 clqPk5 17 tree5_v0_sub0 [50,0] [] = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree5_v0_sub1_ok : checkTreeSIMD masks5.size canonIS5.size coreProvs5.size clqs5.size mBM5 cisPk5 cpBM5 clqPk5 17 tree5_v0_sub1 [10,16,19,18,11,0] [50] = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree5_v0_sub2_ok : checkTreeSIMD masks5.size canonIS5.size coreProvs5.size clqs5.size mBM5 cisPk5 cpBM5 clqPk5 17 tree5_v0_sub2 [16,19,18,11,0] [10,50] = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree5_v0_sub3_ok : checkTreeSIMD masks5.size canonIS5.size coreProvs5.size clqs5.size mBM5 cisPk5 cpBM5 clqPk5 17 tree5_v0_sub3 [15,19,18,11,0] [16,50] = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree5_v0_sub4_ok : checkTreeSIMD masks5.size canonIS5.size coreProvs5.size clqs5.size mBM5 cisPk5 cpBM5 clqPk5 17 tree5_v0_sub4 [19,18,11,0] [15,16,50] = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree5_v0_sub5_ok : checkTreeSIMD masks5.size canonIS5.size coreProvs5.size clqs5.size mBM5 cisPk5 cpBM5 clqPk5 17 tree5_v0_sub5 [20,18,11,0] [19,50] = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree5_v0_sub6_ok : checkTreeSIMD masks5.size canonIS5.size coreProvs5.size clqs5.size mBM5 cisPk5 cpBM5 clqPk5 17 tree5_v0_sub6 [18,11,0] [20,19,50] = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree5_v0_sub7_ok : checkTreeSIMD masks5.size canonIS5.size coreProvs5.size clqs5.size mBM5 cisPk5 cpBM5 clqPk5 17 tree5_v0_sub7 [3,11,0] [18,50] = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree5_v0_sub8_ok : checkTreeSIMD masks5.size canonIS5.size coreProvs5.size clqs5.size mBM5 cisPk5 cpBM5 clqPk5 17 tree5_v0_sub8 [11,0] [3,18,50] = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree5_v0_sub9_ok : checkTreeSIMD masks5.size canonIS5.size coreProvs5.size clqs5.size mBM5 cisPk5 cpBM5 clqPk5 17 tree5_v0_sub9 [5,0] [11,50] = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree5_v0_sub10_ok : checkTreeSIMD masks5.size canonIS5.size coreProvs5.size clqs5.size mBM5 cisPk5 cpBM5 clqPk5 17 tree5_v0_sub10 [8,0] [5,11,50] = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree5_v0_sub11_ok : checkTreeSIMD masks5.size canonIS5.size coreProvs5.size clqs5.size mBM5 cisPk5 cpBM5 clqPk5 17 tree5_v0_sub11 [6,0] [8,5,11,50] = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree5_v0_sub12_ok : checkTreeSIMD masks5.size canonIS5.size coreProvs5.size clqs5.size mBM5 cisPk5 cpBM5 clqPk5 17 tree5_v0_sub12 [22,12,4,10,0] [6,8,5,11,50] = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree5_v0_sub13_ok : checkTreeSIMD masks5.size canonIS5.size coreProvs5.size clqs5.size mBM5 cisPk5 cpBM5 clqPk5 17 tree5_v0_sub13 [3,12,4,10,0] [22,6,8,5,11,50] = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree5_v0_sub14_ok : checkTreeSIMD masks5.size canonIS5.size coreProvs5.size clqs5.size mBM5 cisPk5 cpBM5 clqPk5 17 tree5_v0_sub14 [12,4,10,0] [3,22,6,8,5,11,50] = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree5_v0_sub15_ok : checkTreeSIMD masks5.size canonIS5.size coreProvs5.size clqs5.size mBM5 cisPk5 cpBM5 clqPk5 17 tree5_v0_sub15 [4,10,0] [12,6,8,5,11,50] = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree5_v0_sub16_ok : checkTreeSIMD masks5.size canonIS5.size coreProvs5.size clqs5.size mBM5 cisPk5 cpBM5 clqPk5 17 tree5_v0_sub16 [10,0] [4,6,8,5,11,50] = true := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma tree5_v0_sub17_ok : checkTreeSIMD masks5.size canonIS5.size coreProvs5.size clqs5.size mBM5 cisPk5 cpBM5 clqPk5 17 tree5_v0_sub17 [0] [10,6,8,5,11,50] = true := rfl

set_option maxRecDepth 8192 in
private lemma tree5_v0_ok : checkTreeSIMD masks5.size canonIS5.size coreProvs5.size clqs5.size mBM5 cisPk5 cpBM5 clqPk5 17 tree5_v0 [0] [] = true :=
  (checkTreeSIMD_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl tree5_v0_sub0_ok (checkTreeSIMD_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl (checkTreeSIMD_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl (checkTreeSIMD_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl (checkTreeSIMD_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl (checkTreeSIMD_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl tree5_v0_sub1_ok tree5_v0_sub2_ok) (checkTreeSIMD_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl tree5_v0_sub3_ok tree5_v0_sub4_ok)) (checkTreeSIMD_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl tree5_v0_sub5_ok tree5_v0_sub6_ok)) (checkTreeSIMD_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl tree5_v0_sub7_ok tree5_v0_sub8_ok)) (checkTreeSIMD_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl tree5_v0_sub9_ok (checkTreeSIMD_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl tree5_v0_sub10_ok (checkTreeSIMD_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl tree5_v0_sub11_ok (checkTreeSIMD_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl (checkTreeSIMD_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl (checkTreeSIMD_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl (checkTreeSIMD_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl tree5_v0_sub12_ok (checkTreeSIMD_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl tree5_v0_sub13_ok tree5_v0_sub14_ok)) tree5_v0_sub15_ok) tree5_v0_sub16_ok) tree5_v0_sub17_ok))))))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma cover13_ok : allRange (coverOne pairs1 bst3 bst5) 13 0 = true := rfl

set_option maxRecDepth 8192 in
private lemma tb_bound_n7 {N : ℕ} (a : Fin N → Fin N → Fin 13)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 12))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 12)) :
    N ≤ 80 :=
  tb_bound_from_grades a hTB hNZ hWAR hWAL pairs1 masks3 masks5 bst3 bst5 rfl rfl
    pairs1_len pairs1_inc cover13_ok
    (fun T hinj => grade_bound_simd T hinj masks3 rawCores3 coreProvs3 canonIS3 clqs3 orb0_3 rot1_3
      mBM3 cisPk3 cpBM3 clqPk3 rBM3 tree3_no0 tree3_v0
      rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
      g3_nd_ok g3_lt_ok g3_raw_ok g3_cp_ok g3_cis_ok g3_clq_ok g3_orb0_ok g3_no0_ok tree3_v0_ok)
    (fun T hinj => grade_bound_simd T hinj masks5 rawCores5 coreProvs5 canonIS5 clqs5 orb0_5 rot1_5
      mBM5 cisPk5 cpBM5 clqPk5 rBM5 tree5_no0 tree5_v0
      rfl rfl rfl rfl rfl (by decide) (by decide) (by decide)
      g5_nd_ok g5_lt_ok g5_raw_ok g5_cp_ok g5_cis_ok g5_clq_ok g5_orb0_ok g5_no0_ok tree5_v0_ok)

end Core13


theorem main : H1 → H2 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n N hn a hTB hNZ hWAR hWAL
  by_cases hn7 : n = 7
  · subst hn7
    have hle := tb_bound_n7 a hTB hNZ hWAR hWAL
    have hpow : 2 ^ (7 - 1) + 2 ^ (7 - 3) = 80 := by decide
    omega
  · by_cases hn8 : n = 8
    · subst hn8
      have hle := h1 a hTB hNZ hWAR hWAL
      have hpow : 2 ^ (8 - 1) + 2 ^ (8 - 3) = 160 := by decide
      omega
    · exact h2 (by omega) a hTB hNZ hWAR hWAL

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R1_H2_R1
