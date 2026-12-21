import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1
import Mathlib

/-!
Lossless sub-reduction of `Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2`, closing the
discrete Triangle Betweenness bound `N <= 2 ^ (n - 1) + 2 ^ (n - 3)` for `n = 4` (`M = 7`,
`N <= 10`) and `n = 5` (`M = 9`, `N <= 20`) completely in the kernel:
- `tb_bound_n4`: pure `(NZ)+(WA)` bound `N <= 10` for `M = 7` via `G_7` independent-set
  double counting (`2 * c1 + c3 = 4` across the 28 island-free antipodal `bstar` strings).
- `tb_bound_n5`: exact `(TB)+(NZ)+(WA)` bound `N <= 20` for `M = 9` via `G_9` independent-set
  double counting (`3 * c0 + 2 * c1 + c2 = 6` and `c2 = c1 + 3 * c3` across the 78 strings),
  unit propagation on `S3(0)` forcing a 5-vertex `(TB)`-unsatisfiable core, and a 3-line
  betweenness contradiction on the forced core.
- `H1`: exact `n = 6` (`M = 11`, `N <= 40`) discrete `(TB)+(NZ)+(WA)` case.
- `H2`: remaining `7 <= n` discrete `(TB)+(NZ)+(WA)` case.
- `main : H1 -> H2 -> OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1.H2`.

-- Credit: @dynamicwebpaige
-/

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ {N : ℕ}, ∀ (a : Fin N → Fin N → Fin 11),
    (∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
    (∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
    (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10)) →
    (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10)) →
    N ≤ 40

def H2 : Prop :=
  ∀ {n N : ℕ}, 7 ≤ n → ∀ (a : Fin N → Fin N → Fin (2 * n - 1)),
    (∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
    (∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
    (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2)) →
    (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2)) →
    N ≤ 2 ^ (n - 1) + 2 ^ (n - 3)

section Helpers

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

/- ### Part 1: Exact `n = 4` (`M = 7`, `N <= 10`) bound via `G_7` independent-set double counting -/

private def bit7 (m : Fin 128) (t : ℕ) : Bool :=
  let r := t % 14
  if r < 7 then m.val.testBit r else !(m.val.testBit (r - 7))

private lemma bit7_mod (m : Fin 128) (t : ℕ) : bit7 m (t % 14) = bit7 m t := by
  simp [bit7]

private def valid7 (m : Fin 128) : Bool :=
  decide (∀ t : Fin 14, bit7 m t.val ≠ bit7 m (t.val + 1) → bit7 m (t.val + 1) = bit7 m (t.val + 2))

private def compat7 (m₁ m₂ : Fin 128) : Bool :=
  decide (∃ r : Fin 7, bit7 m₁ r.val = bit7 m₁ (r.val + 1) ∧
    bit7 m₂ r.val = bit7 m₂ (r.val + 1) ∧ bit7 m₁ r.val ≠ bit7 m₂ r.val)

private def rot7_1 (m : Fin 128) : Fin 128 :=
  ⟨m.val / 2 + if m.val % 2 = 0 then 64 else 0, by split_ifs <;> omega⟩

private def rot7 (m : Fin 128) (k : ℕ) : Fin 128 :=
  rot7_1^[k] m

private lemma bit7_rot7_1 : ∀ m : Fin 128, ∀ t : Fin 14,
    bit7 (rot7_1 m) t.val = bit7 m (t.val + 1) := by
  decide

private lemma bit7_rot7_1_nat (m : Fin 128) (t : ℕ) :
    bit7 (rot7_1 m) t = bit7 m (t + 1) := by
  rw [← bit7_mod (rot7_1 m) t, bit7_rot7_1 m ⟨t % 14, Nat.mod_lt t (by omega)⟩]
  have hm : (t % 14 + 1) % 14 = (t + 1) % 14 := by omega
  rw [← bit7_mod m (t % 14 + 1), hm, bit7_mod]

private lemma bit7_rot7 (m : Fin 128) (k t : ℕ) :
    bit7 (rot7 m k) t = bit7 m (t + k) := by
  induction k generalizing m with
  | zero => simp [rot7]
  | succ k ih =>
    unfold rot7 at ih ⊢
    rw [Function.iterate_succ_apply, ih, bit7_rot7_1_nat]
    congr 1

private lemma valid7_rot7 (m : Fin 128) (k : ℕ) (hm : valid7 m = true) :
    valid7 (rot7 m k) = true := by
  simp only [valid7, decide_eq_true_eq] at hm ⊢
  intro t ht
  rw [bit7_rot7, bit7_rot7] at ht ⊢
  have h1 := hm ⟨(t.val + k) % 14, Nat.mod_lt _ (by omega)⟩
  have he1 : (t.val + k) % 14 + 1 ≡ t.val + 1 + k [MOD 14] := by
    change ((t.val + k) % 14 + 1) % 14 = (t.val + 1 + k) % 14; omega
  have he2 : (t.val + k) % 14 + 2 ≡ t.val + 2 + k [MOD 14] := by
    change ((t.val + k) % 14 + 2) % 14 = (t.val + 2 + k) % 14; omega
  have hb0 : bit7 m ((t.val + k) % 14) = bit7 m (t.val + k) := bit7_mod m _
  have hb1 : bit7 m ((t.val + k) % 14 + 1) = bit7 m (t.val + 1 + k) := by
    rw [← bit7_mod m (_ + 1), he1, bit7_mod]
  have hb2 : bit7 m ((t.val + k) % 14 + 2) = bit7 m (t.val + 2 + k) := by
    rw [← bit7_mod m (_ + 2), he2, bit7_mod]
  rw [hb0, hb1, hb2] at h1
  exact h1 ht

private lemma bit7_antipodal (m : Fin 128) (t : ℕ) : bit7 m (t + 7) = !(bit7 m t) := by
  unfold bit7
  dsimp only
  by_cases h : t % 14 < 7
  · have hm : (t + 7) % 14 = t % 14 + 7 := by omega
    rw [hm, if_pos h, if_neg (by omega), show t % 14 + 7 - 7 = t % 14 by omega]
  · have hm : (t + 7) % 14 = t % 14 - 7 := by omega
    rw [hm, if_neg h, if_pos (by omega), Bool.not_not]

private lemma compat7_iff_14 (m₁ m₂ : Fin 128) :
    compat7 m₁ m₂ = true ↔
      ∃ r : Fin 14, bit7 m₁ r.val = bit7 m₁ (r.val + 1) ∧
        bit7 m₂ r.val = bit7 m₂ (r.val + 1) ∧ bit7 m₁ r.val ≠ bit7 m₂ r.val := by
  simp only [compat7, decide_eq_true_eq]
  constructor
  · rintro ⟨r, h1, h2, h3⟩; exact ⟨⟨r.val, by omega⟩, h1, h2, h3⟩
  · rintro ⟨r, h1, h2, h3⟩
    by_cases hr : r.val < 7
    · exact ⟨⟨r.val, hr⟩, h1, h2, h3⟩
    · refine ⟨⟨r.val - 7, by omega⟩, ?_, ?_, ?_⟩
      · have ha := bit7_antipodal m₁ (r.val - 7)
        have hb := bit7_antipodal m₁ (r.val - 7 + 1)
        rw [show r.val - 7 + 7 = r.val by omega] at ha
        rw [show r.val - 7 + 1 + 7 = r.val + 1 by omega] at hb
        have h1' : (!bit7 m₁ (r.val - 7)) = (!bit7 m₁ (r.val - 7 + 1)) := by rw [← ha, ← hb, h1]
        simpa using congrArg (!·) h1'
      · have ha := bit7_antipodal m₂ (r.val - 7)
        have hb := bit7_antipodal m₂ (r.val - 7 + 1)
        rw [show r.val - 7 + 7 = r.val by omega] at ha
        rw [show r.val - 7 + 1 + 7 = r.val + 1 by omega] at hb
        have h2' : (!bit7 m₂ (r.val - 7)) = (!bit7 m₂ (r.val - 7 + 1)) := by rw [← ha, ← hb, h2]
        simpa using congrArg (!·) h2'
      · have ha := bit7_antipodal m₁ (r.val - 7)
        have hb := bit7_antipodal m₂ (r.val - 7)
        rw [show r.val - 7 + 7 = r.val by omega] at ha hb
        intro heq
        exact h3 (by rw [ha, hb, heq])

private lemma compat7_rot7 (m₁ m₂ : Fin 128) (k : ℕ) (h : compat7 m₁ m₂ = true) :
    compat7 (rot7 m₁ k) (rot7 m₂ k) = true := by
  rw [compat7_iff_14] at h ⊢
  rcases h with ⟨r, h1, h2, h3⟩
  let r' : Fin 14 := ⟨(r.val + 14 - k % 14) % 14, Nat.mod_lt _ (by omega)⟩
  refine ⟨r', ?_, ?_, ?_⟩
  · rw [bit7_rot7, bit7_rot7]
    have ha : (r'.val + k) % 14 = r.val % 14 := by dsimp [r']; omega
    have hb : (r'.val + 1 + k) % 14 = (r.val + 1) % 14 := by dsimp [r']; omega
    rw [← bit7_mod m₁ (r'.val + k), ha, bit7_mod, ← bit7_mod m₁ (r'.val + 1 + k), hb, bit7_mod]
    exact h1
  · rw [bit7_rot7, bit7_rot7]
    have ha : (r'.val + k) % 14 = r.val % 14 := by dsimp [r']; omega
    have hb : (r'.val + 1 + k) % 14 = (r.val + 1) % 14 := by dsimp [r']; omega
    rw [← bit7_mod m₂ (r'.val + k), ha, bit7_mod, ← bit7_mod m₂ (r'.val + 1 + k), hb, bit7_mod]
    exact h2
  · rw [bit7_rot7, bit7_rot7]
    have ha : (r'.val + k) % 14 = r.val % 14 := by dsimp [r']; omega
    rw [← bit7_mod m₁ (r'.val + k), ha, bit7_mod, ← bit7_mod m₂ (r'.val + k), ha, bit7_mod]
    exact h3

private def is1_7 (m : Fin 128) (s : Fin 14) : Bool :=
  !bit7 m s.val && !bit7 m (s.val + 1) && !bit7 m (s.val + 2) &&
  !bit7 m (s.val + 3) && !bit7 m (s.val + 4) && !bit7 m (s.val + 5)

private def is3_7 (m : Fin 128) (s : Fin 14) : Bool :=
  !bit7 m s.val && !bit7 m (s.val + 1) && bit7 m (s.val + 3) && !bit7 m (s.val + 5)

private lemma is1_7_eq_rot (m : Fin 128) (s : Fin 14) :
    is1_7 m s = is1_7 (rot7 m s.val) 0 := by
  simp only [is1_7, Fin.val_zero, zero_add, bit7_rot7]
  simp only [Nat.add_comm]

private lemma is3_7_eq_rot (m : Fin 128) (s : Fin 14) :
    is3_7 m s = is3_7 (rot7 m s.val) 0 := by
  simp only [is3_7, Fin.val_zero, zero_add, bit7_rot7]
  simp only [Nat.add_comm]

private lemma is1_7_zero_mem : ∀ m : Fin 128, valid7 m = true → is1_7 m 0 = true →
    m = 0 ∨ m = 64 := by
  decide

private lemma is3_7_zero_mem : ∀ m : Fin 128, valid7 m = true → is3_7 m 0 = true →
    m = 12 ∨ m = 24 ∨ m = 28 ∨ m = 76 := by
  decide

private lemma is1_7_zero_indep : ∀ m₁ ∈ ([0, 64] : List (Fin 128)),
    ∀ m₂ ∈ ([0, 64] : List (Fin 128)), compat7 m₁ m₂ = false := by
  have h : ([0, 64] : List (Fin 128)).all
      (fun m₁ => ([0, 64] : List (Fin 128)).all (fun m₂ => !compat7 m₁ m₂)) = true := by decide
  intro m₁ hm₁ m₂ hm₂
  simpa using List.all_eq_true.mp (List.all_eq_true.mp h m₁ hm₁) m₂ hm₂

private lemma is3_7_zero_indep : ∀ m₁ ∈ ([12, 24, 28, 76] : List (Fin 128)),
    ∀ m₂ ∈ ([12, 24, 28, 76] : List (Fin 128)), compat7 m₁ m₂ = false := by
  have h : ([12, 24, 28, 76] : List (Fin 128)).all
      (fun m₁ => ([12, 24, 28, 76] : List (Fin 128)).all (fun m₂ => !compat7 m₁ m₂)) = true := by decide
  intro m₁ hm₁ m₂ hm₂
  simpa using List.all_eq_true.mp (List.all_eq_true.mp h m₁ hm₁) m₂ hm₂

private lemma is1_7_indep (s : Fin 14) (m₁ m₂ : Fin 128)
    (hv1 : valid7 m₁ = true) (hv2 : valid7 m₂ = true)
    (h1 : is1_7 m₁ s = true) (h2 : is1_7 m₂ s = true) :
    compat7 m₁ m₂ = false := by
  rw [is1_7_eq_rot] at h1 h2
  have hm1 := is1_7_zero_mem _ (valid7_rot7 m₁ s.val hv1) h1
  have hm2 := is1_7_zero_mem _ (valid7_rot7 m₂ s.val hv2) h2
  by_contra hne
  have hc : compat7 m₁ m₂ = true := Bool.eq_true_of_not_eq_false hne
  have hcr := compat7_rot7 m₁ m₂ s.val hc
  have hind := is1_7_zero_indep (rot7 m₁ s.val) (by simpa using hm1) (rot7 m₂ s.val) (by simpa using hm2)
  rw [hcr] at hind
  simp at hind

private lemma is3_7_indep (s : Fin 14) (m₁ m₂ : Fin 128)
    (hv1 : valid7 m₁ = true) (hv2 : valid7 m₂ = true)
    (h1 : is3_7 m₁ s = true) (h2 : is3_7 m₂ s = true) :
    compat7 m₁ m₂ = false := by
  rw [is3_7_eq_rot] at h1 h2
  have hm1 := is3_7_zero_mem _ (valid7_rot7 m₁ s.val hv1) h1
  have hm2 := is3_7_zero_mem _ (valid7_rot7 m₂ s.val hv2) h2
  by_contra hne
  have hc : compat7 m₁ m₂ = true := Bool.eq_true_of_not_eq_false hne
  have hcr := compat7_rot7 m₁ m₂ s.val hc
  have hind := is3_7_zero_indep (rot7 m₁ s.val) (by simpa using hm1) (rot7 m₂ s.val) (by simpa using hm2)
  rw [hcr] at hind
  simp at hind

private lemma valid7_double_count : ∀ m : Fin 128, valid7 m = true →
    2 * (Finset.univ.filter (fun s : Fin 14 => is1_7 m s = true)).card +
      (Finset.univ.filter (fun s : Fin 14 => is3_7 m s = true)).card = 4 := by
  decide

private lemma card_filter_le_one_of_clique {α : Type*} [DecidableEq α]
    (C : Finset α) (P : α → Bool) (hpair : ∀ x ∈ C, ∀ y ∈ C, P x = true → P y = true → x = y) :
    (C.filter (fun x => P x = true)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_filter] at hx hy
  exact hpair x hx.1 y hy.1 hx.2 hy.2

private lemma sum_card_filter_comm {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    (C : Finset α) (P : α → β → Bool) :
    ∑ x ∈ C, (Finset.univ.filter (fun s : β => P x s = true)).card =
      ∑ s : β, (C.filter (fun x => P x s = true)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem tb_bound_n4 {N : ℕ} (a : Fin N → Fin N → Fin 7)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 6))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 6)) :
    N ≤ 10 := by
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 7 - 1) := hWAR
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 7 - 1) := hWAL
  let code : Fin N → Fin 128 := fun j => ⟨encodeBits 7 (bstar 7 N a j), encodeBits_lt 7 _⟩
  have hbit : ∀ (j : Fin N) (t : ℕ), bit7 (code j) t = bstar 7 N a j t := by
    intro j t
    unfold bit7
    dsimp only
    have hmod : bstar 7 N a j (t % 14) = bstar 7 N a j t := bstar_mod 7 N a (by omega) j t
    rw [← hmod]
    have hlt : t % 14 < 14 := Nat.mod_lt t (by omega)
    split_ifs with h7
    · exact testBit_encodeBits 7 (bstar 7 N a j) (t % 14) h7
    · rw [testBit_encodeBits 7 (bstar 7 N a j) (t % 14 - 7) (by omega)]
      have hant := bstar_antipodal 7 N a hNZ hWAR' hWAL' (by omega) j (t % 14 - 7)
      rw [show t % 14 - 7 + 7 = t % 14 by omega] at hant
      exact hant.symm
  have hval : ∀ j : Fin N, valid7 (code j) = true := by
    intro j
    simp only [valid7, decide_eq_true_eq]
    intro t ht
    simp only [hbit] at ht ⊢
    exact bstar_no_island 7 N a hNZ hWAR' hWAL' (by omega) j t.val ht
  have hcompat : ∀ i j : Fin N, i ≠ j → compat7 (code i) (code j) = true := by
    intro i j hij
    simp only [compat7, decide_eq_true_eq]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨a i j, ?_, ?_, ?_⟩
      · have hL := bstar_left 7 N a hNZ hWAL' (by omega) hlt
        rw [hbit, hbit, hL.1, hL.2]
      · have hR := bstar_right 7 N a hNZ hWAR' (by omega) hlt
        rw [hbit, hbit, hR.1, hR.2]
      · have hL := bstar_left 7 N a hNZ hWAL' (by omega) hlt
        have hR := bstar_right 7 N a hNZ hWAR' (by omega) hlt
        rw [hbit, hbit, hL.1, hR.1]; decide
    · refine ⟨a j i, ?_, ?_, ?_⟩
      · have hR := bstar_right 7 N a hNZ hWAR' (by omega) hgt
        rw [hbit, hbit, hR.1, hR.2]
      · have hL := bstar_left 7 N a hNZ hWAL' (by omega) hgt
        rw [hbit, hbit, hL.1, hL.2]
      · have hL := bstar_left 7 N a hNZ hWAL' (by omega) hgt
        have hR := bstar_right 7 N a hNZ hWAR' (by omega) hgt
        rw [hbit, hbit, hR.1, hL.1]; decide
  have hinj : Function.Injective code := by
    intro i j hxy
    by_contra hne
    have hc := hcompat i j hne
    rw [hxy] at hc
    simp [compat7] at hc
  let C : Finset (Fin 128) := Finset.univ.image code
  have hCcard : C.card = N := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hCval : ∀ m ∈ C, valid7 m = true := by
    intro m hm; rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩; exact hval j
  have hCcliq : ∀ m₁ ∈ C, ∀ m₂ ∈ C, m₁ ≠ m₂ → compat7 m₁ m₂ = true := by
    intro m₁ hm₁ m₂ hm₂ hne
    rcases Finset.mem_image.mp hm₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hm₂ with ⟨j, _, rfl⟩
    exact hcompat i j (fun hij => hne (congrArg code hij))
  have h4N : 4 * C.card =
      2 * (∑ s : Fin 14, (C.filter (fun m => is1_7 m s = true)).card) +
        ∑ s : Fin 14, (C.filter (fun m => is3_7 m s = true)).card := by
    calc 4 * C.card = ∑ _m ∈ C, 4 := by simp [mul_comm]
      _ = ∑ m ∈ C, (2 * (Finset.univ.filter (fun s : Fin 14 => is1_7 m s = true)).card +
            (Finset.univ.filter (fun s : Fin 14 => is3_7 m s = true)).card) := by
          refine Finset.sum_congr rfl fun m hm => (valid7_double_count m (hCval m hm)).symm
      _ = 2 * (∑ m ∈ C, (Finset.univ.filter (fun s : Fin 14 => is1_7 m s = true)).card) +
            ∑ m ∈ C, (Finset.univ.filter (fun s : Fin 14 => is3_7 m s = true)).card := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * (∑ s : Fin 14, (C.filter (fun m => is1_7 m s = true)).card) +
            ∑ s : Fin 14, (C.filter (fun m => is3_7 m s = true)).card := by
          rw [sum_card_filter_comm C is1_7, sum_card_filter_comm C is3_7]
  have hle1 : ∑ s : Fin 14, (C.filter (fun m => is1_7 m s = true)).card ≤ 14 := by
    calc ∑ s : Fin 14, (C.filter (fun m => is1_7 m s = true)).card
        ≤ ∑ _s : Fin 14, 1 := Finset.sum_le_sum fun s _ =>
          card_filter_le_one_of_clique C (fun m => is1_7 m s) fun x hx y hy hx1 hy1 => by
            by_contra hne
            have hc := hCcliq x hx y hy hne
            have hi := is1_7_indep s x y (hCval x hx) (hCval y hy) hx1 hy1
            rw [hc] at hi; simp at hi
      _ = 14 := by simp
  have hle3 : ∑ s : Fin 14, (C.filter (fun m => is3_7 m s = true)).card ≤ 14 := by
    calc ∑ s : Fin 14, (C.filter (fun m => is3_7 m s = true)).card
        ≤ ∑ _s : Fin 14, 1 := Finset.sum_le_sum fun s _ =>
          card_filter_le_one_of_clique C (fun m => is3_7 m s) fun x hx y hy hx3 hy3 => by
            by_contra hne
            have hc := hCcliq x hx y hy hne
            have hi := is3_7_indep s x y (hCval x hx) (hCval y hy) hx3 hy3
            rw [hc] at hi; simp at hi
      _ = 14 := by simp
  omega

/- ### Part 2: Exact `n = 5` (`M = 9`, `N <= 20`) bound via `G_9` duality + 5-vertex `(TB)` core -/

private def bit9 (m : Fin 512) (t : ℕ) : Bool :=
  let r := t % 18
  if r < 9 then m.val.testBit r else !(m.val.testBit (r - 9))

private lemma bit9_mod (m : Fin 512) (t : ℕ) : bit9 m (t % 18) = bit9 m t := by
  simp [bit9]

private lemma bit9_antipodal (m : Fin 512) (t : ℕ) : bit9 m (t + 9) = !(bit9 m t) := by
  unfold bit9
  dsimp only
  by_cases h : t % 18 < 9
  · have hm : (t + 9) % 18 = t % 18 + 9 := by omega
    rw [hm, if_pos h, if_neg (by omega), show t % 18 + 9 - 9 = t % 18 by omega]
  · have hm : (t + 9) % 18 = t % 18 - 9 := by omega
    rw [hm, if_neg h, if_pos (by omega), Bool.not_not]

private def valid9 (m : Fin 512) : Bool :=
  decide (∀ t : Fin 18, bit9 m t.val ≠ bit9 m (t.val + 1) → bit9 m (t.val + 1) = bit9 m (t.val + 2))

private def compat9 (m₁ m₂ : Fin 512) : Bool :=
  decide (∃ r : Fin 9, bit9 m₁ r.val = bit9 m₁ (r.val + 1) ∧
    bit9 m₂ r.val = bit9 m₂ (r.val + 1) ∧ bit9 m₁ r.val ≠ bit9 m₂ r.val)

private def rot9_1 (m : Fin 512) : Fin 512 :=
  ⟨m.val / 2 + if m.val % 2 = 0 then 256 else 0, by split_ifs <;> omega⟩

private def rot9 (m : Fin 512) (k : ℕ) : Fin 512 :=
  rot9_1^[k] m

private def refl9 (m : Fin 512) : Fin 512 :=
  ⟨encodeBits 9 (fun t => if t = 0 then m.val.testBit 0 else !(m.val.testBit (9 - t))),
    encodeBits_lt 9 _⟩

private lemma forall_fin512 {P : Fin 512 → Prop}
    (h : ∀ (a b c : Fin 8), P ⟨64 * a.val + 8 * b.val + c.val, by omega⟩) :
    ∀ m : Fin 512, P m := by
  intro m
  have h1 := h ⟨m.val / 64, by omega⟩ ⟨(m.val % 64) / 8, by omega⟩ ⟨m.val % 8, by omega⟩
  convert h1 using 1
  apply Fin.ext
  dsimp only
  omega

private lemma testBit_rot9_1 (m : Fin 512) (i : ℕ) (hi : i < 9) :
    (rot9_1 m).val.testBit i = if i < 8 then m.val.testBit (i + 1) else !(m.val.testBit 0) := by
  unfold rot9_1
  dsimp only
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi8 : i < 8
  · rw [if_pos hi8, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (m.val / 2 + if m.val % 2 = 0 then 256 else 0) / 2 ^ i % 2 = m.val / 2 ^ (i + 1) % 2 := by
      have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
      rw [hpow, ← Nat.div_div_eq_div_mul]
      split_ifs
      · have h256 : 256 = (2 * 2 ^ (7 - i)) * 2 ^ i := by
          have h8 : 2 ^ 8 = 2 * 2 ^ (7 - i) * 2 ^ i := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : i ≤ 7), ← pow_succ']
          exact (show 256 = 2 ^ 8 by decide).trans h8
        rw [h256, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.add_mul_mod_self_left]
      · simp
    rw [hdiv]
  · have hi_eq : i = 8 := by omega
    subst hi_eq
    rw [if_neg hi8, Nat.testBit_eq_decide_div_mod_eq]
    have hq : m.val / 2 / 256 = 0 := Nat.div_eq_of_lt (by omega)
    split_ifs with hmod
    · simp [hq, hmod]
    · simp [hq, show m.val % 2 = 1 by omega]

private lemma bit9_rot9_1 (m : Fin 512) (t : Fin 18) :
    bit9 (rot9_1 m) t.val = bit9 m (t.val + 1) := by
  unfold bit9
  dsimp only
  rw [Nat.mod_eq_of_lt t.isLt]
  by_cases h8 : t.val < 8
  · rw [if_pos (by omega), testBit_rot9_1 m t.val (by omega), if_pos h8,
        Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  · by_cases h8eq : t.val = 8
    · rw [h8eq]
      simp [testBit_rot9_1]
    · by_cases h17 : t.val < 17
      · rw [if_neg (by omega), testBit_rot9_1 m (t.val - 9) (by omega), if_pos (by omega),
            Nat.mod_eq_of_lt (by omega), if_neg (by omega),
            show t.val - 9 + 1 = t.val + 1 - 9 by omega]
      · have h17eq : t.val = 17 := by omega
        rw [h17eq]
        simp [testBit_rot9_1]

private lemma bit9_refl9 (m : Fin 512) (t : Fin 18) :
    bit9 (refl9 m) t.val = bit9 m ((18 - t.val) % 18) := by
  unfold bit9 refl9
  dsimp only
  rw [Nat.mod_eq_of_lt t.isLt, Nat.mod_mod]
  by_cases h0 : t.val = 0
  · rw [h0, if_pos (by omega), testBit_encodeBits 9 _ 0 (by omega)]
    simp
  · by_cases h9 : t.val < 9
    · rw [if_pos h9, testBit_encodeBits 9 _ t.val h9, if_neg h0]
      have hm : (18 - t.val) % 18 = 18 - t.val := Nat.mod_eq_of_lt (by omega)
      rw [hm, if_neg (by omega), show 18 - t.val - 9 = 9 - t.val by omega]
    · rw [if_neg h9, testBit_encodeBits 9 _ (t.val - 9) (by omega)]
      by_cases h9eq : t.val = 9
      · rw [h9eq]
        simp
      · rw [if_neg (by omega)]
        have hm : (18 - t.val) % 18 = 18 - t.val := Nat.mod_eq_of_lt (by omega)
        rw [hm, if_pos (by omega), Bool.not_not, show 9 - (t.val - 9) = 18 - t.val by omega]

private lemma bit9_rot9_1_nat (m : Fin 512) (t : ℕ) :
    bit9 (rot9_1 m) t = bit9 m (t + 1) := by
  rw [← bit9_mod (rot9_1 m) t, bit9_rot9_1 m ⟨t % 18, Nat.mod_lt t (by omega)⟩]
  have hm : (t % 18 + 1) % 18 = (t + 1) % 18 := by omega
  rw [← bit9_mod m (t % 18 + 1), hm, bit9_mod]

private lemma bit9_rot9 (m : Fin 512) (k t : ℕ) :
    bit9 (rot9 m k) t = bit9 m (t + k) := by
  induction k generalizing m with
  | zero => simp [rot9]
  | succ k ih =>
    unfold rot9 at ih ⊢
    rw [Function.iterate_succ_apply, ih, bit9_rot9_1_nat]
    congr 1

private lemma bit9_refl9_nat (m : Fin 512) (t : ℕ) :
    bit9 (refl9 m) t = bit9 m (18 - t % 18) := by
  rw [← bit9_mod (refl9 m) t, bit9_refl9 m ⟨t % 18, Nat.mod_lt t (by omega)⟩, bit9_mod]

private lemma fin512_eq_of_bit9 {a b : Fin 512}
    (h : ∀ t : Fin 9, bit9 a t.val = bit9 b t.val) : a = b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 9
  · have h1 := h ⟨i, hi⟩
    simpa [bit9, Nat.mod_eq_of_lt (show i < 18 by omega), hi] using h1
  · have hpow : 512 ≤ 2 ^ i :=
      le_trans (by decide : 512 ≤ 2 ^ 9) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt hpow)]

private lemma rot9_1_inj : Function.Injective rot9_1 := by
  intro a b h
  apply fin512_eq_of_bit9
  intro t
  have h1 := congrArg (fun x => bit9 x ((t.val + 17) % 18)) h
  rw [bit9_rot9_1_nat, bit9_rot9_1_nat] at h1
  have hm : ((t.val + 17) % 18 + 1) % 18 = t.val := by omega
  rw [← bit9_mod a, hm, ← bit9_mod b, hm] at h1
  exact h1

private lemma rot9_inj (k : ℕ) : Function.Injective (fun m => rot9 m k) := by
  unfold rot9
  exact rot9_1_inj.iterate k

private lemma rot9_add (m : Fin 512) (k l : ℕ) : rot9 (rot9 m k) l = rot9 m (k + l) := by
  apply fin512_eq_of_bit9
  intro t
  rw [bit9_rot9, bit9_rot9, bit9_rot9]
  congr 1; omega

private lemma rot9_18 (m : Fin 512) : rot9 m 18 = m := by
  apply fin512_eq_of_bit9
  intro t
  rw [bit9_rot9, ← bit9_mod m (t.val + 18), ← bit9_mod m t.val]
  congr 1; omega

private lemma refl9_invol (m : Fin 512) : refl9 (refl9 m) = m := by
  apply fin512_eq_of_bit9
  intro t
  rw [bit9_refl9_nat, bit9_refl9_nat, ← bit9_mod m (18 - _), ← bit9_mod m t.val]
  congr 1; omega

private lemma refl9_inj : Function.Injective refl9 :=
  Function.LeftInverse.injective refl9_invol

private lemma valid9_rot9 (m : Fin 512) (k : ℕ) (hm : valid9 m = true) :
    valid9 (rot9 m k) = true := by
  simp only [valid9, decide_eq_true_eq] at hm ⊢
  intro t ht
  rw [bit9_rot9, bit9_rot9] at ht ⊢
  have h1 := hm ⟨(t.val + k) % 18, Nat.mod_lt _ (by omega)⟩
  have he1 : ((t.val + k) % 18 + 1) % 18 = (t.val + 1 + k) % 18 := by omega
  have he2 : ((t.val + k) % 18 + 2) % 18 = (t.val + 2 + k) % 18 := by omega
  rw [bit9_mod, ← bit9_mod m (_ + 1), he1, bit9_mod, ← bit9_mod m (_ + 2), he2, bit9_mod] at h1
  exact h1 ht

private lemma valid9_refl9 (m : Fin 512) (hm : valid9 m = true) :
    valid9 (refl9 m) = true := by
  simp only [valid9, decide_eq_true_eq] at hm ⊢
  intro t ht
  simp only [bit9_refl9_nat] at ht ⊢
  -- If b(18 - t) != b(18 - (t+1)), then b(18 - (t+2)) = b(18 - (t+1)), by reversing no-island!
  let u : Fin 18 := ⟨(18 - (t.val + 2) % 18) % 18, Nat.mod_lt _ (by omega)⟩
  have h1 := hm u
  have hu0 : (u.val) % 18 = (18 - (t.val + 2) % 18) % 18 := by dsimp [u]; omega
  have hu1 : (u.val + 1) % 18 = (18 - (t.val + 1) % 18) % 18 := by dsimp [u]; omega
  have hu2 : (u.val + 2) % 18 = (18 - t.val % 18) % 18 := by dsimp [u]; omega
  rw [← bit9_mod m u.val, hu0, bit9_mod, ← bit9_mod m (u.val + 1), hu1, bit9_mod,
      ← bit9_mod m (u.val + 2), hu2, bit9_mod] at h1
  by_contra hne
  exact ht (h1 (Ne.symm hne)).symm

private lemma compat9_iff_18 (m₁ m₂ : Fin 512) :
    compat9 m₁ m₂ = true ↔
      ∃ r : Fin 18, bit9 m₁ r.val = bit9 m₁ (r.val + 1) ∧
        bit9 m₂ r.val = bit9 m₂ (r.val + 1) ∧ bit9 m₁ r.val ≠ bit9 m₂ r.val := by
  simp only [compat9, decide_eq_true_eq]
  constructor
  · rintro ⟨r, h1, h2, h3⟩; exact ⟨⟨r.val, by omega⟩, h1, h2, h3⟩
  · rintro ⟨r, h1, h2, h3⟩
    by_cases hr : r.val < 9
    · exact ⟨⟨r.val, hr⟩, h1, h2, h3⟩
    · refine ⟨⟨r.val - 9, by omega⟩, ?_, ?_, ?_⟩
      · have ha := bit9_antipodal m₁ (r.val - 9)
        have hb := bit9_antipodal m₁ (r.val - 9 + 1)
        rw [show r.val - 9 + 9 = r.val by omega] at ha
        rw [show r.val - 9 + 1 + 9 = r.val + 1 by omega] at hb
        have h1' : (!bit9 m₁ (r.val - 9)) = (!bit9 m₁ (r.val - 9 + 1)) := by rw [← ha, ← hb, h1]
        simpa using congrArg (!·) h1'
      · have ha := bit9_antipodal m₂ (r.val - 9)
        have hb := bit9_antipodal m₂ (r.val - 9 + 1)
        rw [show r.val - 9 + 9 = r.val by omega] at ha
        rw [show r.val - 9 + 1 + 9 = r.val + 1 by omega] at hb
        have h2' : (!bit9 m₂ (r.val - 9)) = (!bit9 m₂ (r.val - 9 + 1)) := by rw [← ha, ← hb, h2]
        simpa using congrArg (!·) h2'
      · have ha := bit9_antipodal m₁ (r.val - 9)
        have hb := bit9_antipodal m₂ (r.val - 9)
        rw [show r.val - 9 + 9 = r.val by omega] at ha hb
        intro heq
        exact h3 (by rw [ha, hb, heq])

private lemma compat9_rot9 (m₁ m₂ : Fin 512) (k : ℕ) (h : compat9 m₁ m₂ = true) :
    compat9 (rot9 m₁ k) (rot9 m₂ k) = true := by
  rw [compat9_iff_18] at h ⊢
  rcases h with ⟨r, h1, h2, h3⟩
  let r' : Fin 18 := ⟨(r.val + 18 - k % 18) % 18, Nat.mod_lt _ (by omega)⟩
  refine ⟨r', ?_, ?_, ?_⟩
  · rw [bit9_rot9, bit9_rot9]
    have ha : (r'.val + k) % 18 = r.val % 18 := by dsimp [r']; omega
    have hb : (r'.val + 1 + k) % 18 = (r.val + 1) % 18 := by dsimp [r']; omega
    rw [← bit9_mod m₁ (r'.val + k), ha, bit9_mod, ← bit9_mod m₁ (r'.val + 1 + k), hb, bit9_mod]
    exact h1
  · rw [bit9_rot9, bit9_rot9]
    have ha : (r'.val + k) % 18 = r.val % 18 := by dsimp [r']; omega
    have hb : (r'.val + 1 + k) % 18 = (r.val + 1) % 18 := by dsimp [r']; omega
    rw [← bit9_mod m₂ (r'.val + k), ha, bit9_mod, ← bit9_mod m₂ (r'.val + 1 + k), hb, bit9_mod]
    exact h2
  · rw [bit9_rot9, bit9_rot9]
    have ha : (r'.val + k) % 18 = r.val % 18 := by dsimp [r']; omega
    rw [← bit9_mod m₁ (r'.val + k), ha, bit9_mod, ← bit9_mod m₂ (r'.val + k), ha, bit9_mod]
    exact h3

private lemma compat9_refl9 (m₁ m₂ : Fin 512) (h : compat9 m₁ m₂ = true) :
    compat9 (refl9 m₁) (refl9 m₂) = true := by
  rw [compat9_iff_18] at h ⊢
  rcases h with ⟨r, h1, h2, h3⟩
  let r' : Fin 18 := ⟨(17 - r.val) % 18, Nat.mod_lt _ (by omega)⟩
  refine ⟨r', ?_, ?_, ?_⟩
  · rw [bit9_refl9_nat, bit9_refl9_nat]
    have ha : (18 - r'.val % 18) % 18 = (r.val + 1) % 18 := by dsimp [r']; omega
    have hb : (18 - (r'.val + 1) % 18) % 18 = r.val % 18 := by dsimp [r']; omega
    rw [← bit9_mod m₁ (18 - _), ha, bit9_mod, ← bit9_mod m₁ (18 - _), hb, bit9_mod]
    exact h1.symm
  · rw [bit9_refl9_nat, bit9_refl9_nat]
    have ha : (18 - r'.val % 18) % 18 = (r.val + 1) % 18 := by dsimp [r']; omega
    have hb : (18 - (r'.val + 1) % 18) % 18 = r.val % 18 := by dsimp [r']; omega
    rw [← bit9_mod m₂ (18 - _), ha, bit9_mod, ← bit9_mod m₂ (18 - _), hb, bit9_mod]
    exact h2.symm
  · rw [bit9_refl9_nat, bit9_refl9_nat]
    have ha : (18 - r'.val % 18) % 18 = (r.val + 1) % 18 := by dsimp [r']; omega
    rw [← bit9_mod m₁ (18 - _), ha, bit9_mod, ← bit9_mod m₂ (18 - _), ha, bit9_mod, ← h1, ← h2]
    exact h3

private def is0_9 (m : Fin 512) (s : Fin 18) : Bool :=
  !bit9 m s.val && !bit9 m (s.val + 1) && !bit9 m (s.val + 2) && !bit9 m (s.val + 3) &&
  !bit9 m (s.val + 4) && !bit9 m (s.val + 5) && !bit9 m (s.val + 6) && !bit9 m (s.val + 7)

private def is1_9 (m : Fin 512) (s : Fin 18) : Bool :=
  !bit9 m s.val && !bit9 m (s.val + 1) && !bit9 m (s.val + 2) && !bit9 m (s.val + 3) &&
  bit9 m (s.val + 5) && !bit9 m (s.val + 7)

private def is2_9 (m : Fin 512) (sf : Fin 18 × Bool) : Bool :=
  let s := sf.1.val
  if sf.2 = false then
    !bit9 m (s + 1) && !bit9 m (s + 2) && !bit9 m (s + 3) &&
    bit9 m (s + 5) && !bit9 m (s + 7) && !bit9 m (s + 8)
  else
    !bit9 m (s + 17) && !bit9 m (s + 16) && !bit9 m (s + 15) &&
    bit9 m (s + 13) && !bit9 m (s + 11) && !bit9 m (s + 10)

private def is3_9 (m : Fin 512) (s : Fin 6) : Bool :=
  !bit9 m (s.val + 1) && !bit9 m (s.val + 2) && bit9 m (s.val + 4) &&
  bit9 m (s.val + 5) && !bit9 m (s.val + 7) && !bit9 m (s.val + 8)

private lemma is0_9_eq_rot (m : Fin 512) (s : Fin 18) :
    is0_9 m s = is0_9 (rot9 m s.val) 0 := by
  simp only [is0_9, Fin.val_zero, zero_add, bit9_rot9]
  simp only [Nat.add_comm]

private lemma is1_9_eq_rot (m : Fin 512) (s : Fin 18) :
    is1_9 m s = is1_9 (rot9 m s.val) 0 := by
  simp only [is1_9, Fin.val_zero, zero_add, bit9_rot9]
  simp only [Nat.add_comm]

private lemma is2_9_eq_rot_refl (m : Fin 512) (sf : Fin 18 × Bool) :
    is2_9 m sf = is2_9 (if sf.2 = false then rot9 m sf.1.val else refl9 (rot9 m sf.1.val)) (0, false) := by
  rcases sf with ⟨s, f⟩
  cases f
  · simp only [is2_9, Fin.val_zero, zero_add, bit9_rot9, ↓reduceIte]
    simp only [Nat.add_comm]
  · simp only [is2_9, Fin.val_zero, zero_add, Bool.true_eq_false, ↓reduceIte, bit9_refl9_nat, bit9_rot9]
    have h1 : (18 - 1 % 18) + s.val = s.val + 17 := by omega
    have h2 : (18 - 2 % 18) + s.val = s.val + 16 := by omega
    have h3 : (18 - 3 % 18) + s.val = s.val + 15 := by omega
    have h5 : (18 - 5 % 18) + s.val = s.val + 13 := by omega
    have h7 : (18 - 7 % 18) + s.val = s.val + 11 := by omega
    have h8 : (18 - 8 % 18) + s.val = s.val + 10 := by omega
    rw [h1, h2, h3, h5, h7, h8]

private lemma is3_9_eq_rot (m : Fin 512) (s : Fin 6) :
    is3_9 m s = is3_9 (rot9 m s.val) 0 := by
  simp only [is3_9, Fin.val_zero, zero_add, bit9_rot9]
  simp only [Nat.add_comm]

private lemma is1_9_rot9 (m : Fin 512) (k : ℕ) (s : Fin 18) :
    is1_9 (rot9 m k) s = is1_9 m ⟨(s.val + k) % 18, Nat.mod_lt _ (by omega)⟩ := by
  simp only [is1_9, bit9_rot9]
  have hm : ∀ d : ℕ, bit9 m (s.val + d + k) = bit9 m ((s.val + k) % 18 + d) := by
    intro d
    rw [← bit9_mod m (s.val + d + k), ← bit9_mod m ((s.val + k) % 18 + d)]
    congr 1; omega
  have hm0 : bit9 m (s.val + k) = bit9 m ((s.val + k) % 18) := (bit9_mod m _).symm
  rw [hm0, hm 1, hm 2, hm 3, hm 5, hm 7]

private lemma is1_9_refl9 (m : Fin 512) (s : Fin 18) :
    is1_9 (refl9 m) s = is1_9 m ⟨(15 + 18 - s.val) % 18, Nat.mod_lt _ (by omega)⟩ := by
  simp only [is1_9, bit9_refl9_nat]
  have h0 : bit9 m (18 - s.val % 18) = bit9 m ((15 + 18 - s.val) % 18 + 3) := by
    rw [← bit9_mod m (18 - _), ← bit9_mod m (_ + 3)]; congr 1; omega
  have h1 : bit9 m (18 - (s.val + 1) % 18) = bit9 m ((15 + 18 - s.val) % 18 + 2) := by
    rw [← bit9_mod m (18 - _), ← bit9_mod m (_ + 2)]; congr 1; omega
  have h2 : bit9 m (18 - (s.val + 2) % 18) = bit9 m ((15 + 18 - s.val) % 18 + 1) := by
    rw [← bit9_mod m (18 - _), ← bit9_mod m (_ + 1)]; congr 1; omega
  have h3 : bit9 m (18 - (s.val + 3) % 18) = bit9 m ((15 + 18 - s.val) % 18) := by
    rw [← bit9_mod m (18 - _), ← bit9_mod m ((15 + 18 - s.val) % 18)]; congr 1; omega
  have h5 : bit9 m (18 - (s.val + 5) % 18) = !(bit9 m ((15 + 18 - s.val) % 18 + 7)) := by
    rw [← bit9_antipodal m ((15 + 18 - s.val) % 18 + 7)]
    rw [← bit9_mod m (18 - _), ← bit9_mod m (_ + 9)]; congr 1; omega
  have h7 : bit9 m (18 - (s.val + 7) % 18) = !(bit9 m ((15 + 18 - s.val) % 18 + 5)) := by
    rw [← bit9_antipodal m ((15 + 18 - s.val) % 18 + 5)]
    rw [← bit9_mod m (18 - _), ← bit9_mod m (_ + 9)]; congr 1; omega
  rw [h0, h1, h2, h3, h5, h7]
  cases bit9 m ((15 + 18 - s.val) % 18) <;>
  cases bit9 m ((15 + 18 - s.val) % 18 + 1) <;>
  cases bit9 m ((15 + 18 - s.val) % 18 + 2) <;>
  cases bit9 m ((15 + 18 - s.val) % 18 + 3) <;>
  cases bit9 m ((15 + 18 - s.val) % 18 + 5) <;>
  cases bit9 m ((15 + 18 - s.val) % 18 + 7) <;> decide

private lemma is2_9_rot9 (m : Fin 512) (k : ℕ) (sf : Fin 18 × Bool) :
    is2_9 (rot9 m k) sf = is2_9 m (⟨(sf.1.val + k) % 18, Nat.mod_lt _ (by omega)⟩, sf.2) := by
  rcases sf with ⟨s, f⟩
  have hm : ∀ d : ℕ, bit9 m (s.val + d + k) = bit9 m ((s.val + k) % 18 + d) := by
    intro d
    rw [← bit9_mod m (s.val + d + k), ← bit9_mod m ((s.val + k) % 18 + d)]
    congr 1; omega
  cases f <;> simp only [is2_9, bit9_rot9, ↓reduceIte, Bool.true_eq_false] <;>
    simp only [hm]

private lemma is2_9_refl9 (m : Fin 512) (sf : Fin 18 × Bool) :
    is2_9 (refl9 m) sf = is2_9 m (⟨(18 - sf.1.val) % 18, Nat.mod_lt _ (by omega)⟩, !sf.2) := by
  rcases sf with ⟨s, f⟩
  have hmf : ∀ d : ℕ, d ≤ 18 → bit9 m (18 - (s.val + d) % 18) = bit9 m ((18 - s.val) % 18 + (18 - d)) := by
    intro d hd
    rw [← bit9_mod m (18 - _), ← bit9_mod m (_ + (18 - d))]
    congr 1; omega
  cases f
  · simp only [is2_9, bit9_refl9_nat, ↓reduceIte, Bool.not_false, Bool.true_eq_false]
    rw [hmf 1 (by omega), hmf 2 (by omega), hmf 3 (by omega),
        hmf 5 (by omega), hmf 7 (by omega), hmf 8 (by omega)]
  · simp only [is2_9, bit9_refl9_nat, ↓reduceIte, Bool.not_true, Bool.true_eq_false]
    rw [hmf 17 (by omega), hmf 16 (by omega), hmf 15 (by omega),
        hmf 13 (by omega), hmf 11 (by omega), hmf 10 (by omega)]

private lemma is0_9_zero_mem : ∀ m : Fin 512, valid9 m = true → is0_9 m 0 = true →
    m = 0 ∨ m = 256 := by
  apply forall_fin512
  decide

private lemma is1_9_zero_mem : ∀ m : Fin 512, valid9 m = true → is1_9 m 0 = true →
    m = 48 ∨ m = 96 ∨ m = 112 ∨ m = 304 := by
  apply forall_fin512
  decide

private lemma is2_9_zero_mem : ∀ m : Fin 512, valid9 m = true → is2_9 m (0, false) = true →
    m = 48 ∨ m = 49 ∨ m = 96 ∨ m = 97 ∨ m = 112 ∨ m = 113 := by
  apply forall_fin512
  decide

private lemma is3_9_zero_mem : ∀ m : Fin 512, valid9 m = true → is3_9 m 0 = true →
    m = 48 ∨ m = 49 ∨ m = 56 ∨ m = 57 ∨ m = 112 ∨ m = 113 ∨ m = 120 ∨ m = 121 := by
  apply forall_fin512
  decide

private lemma is0_9_zero_indep : ∀ m₁ ∈ ([0, 256] : List (Fin 512)),
    ∀ m₂ ∈ ([0, 256] : List (Fin 512)), compat9 m₁ m₂ = false := by
  have h : ([0, 256] : List (Fin 512)).all
      (fun m₁ => ([0, 256] : List (Fin 512)).all (fun m₂ => !compat9 m₁ m₂)) = true := by decide
  intro m₁ hm₁ m₂ hm₂
  simpa using List.all_eq_true.mp (List.all_eq_true.mp h m₁ hm₁) m₂ hm₂

private lemma is1_9_zero_indep : ∀ m₁ ∈ ([48, 96, 112, 304] : List (Fin 512)),
    ∀ m₂ ∈ ([48, 96, 112, 304] : List (Fin 512)), compat9 m₁ m₂ = false := by
  have h : ([48, 96, 112, 304] : List (Fin 512)).all
      (fun m₁ => ([48, 96, 112, 304] : List (Fin 512)).all (fun m₂ => !compat9 m₁ m₂)) = true := by decide
  intro m₁ hm₁ m₂ hm₂
  simpa using List.all_eq_true.mp (List.all_eq_true.mp h m₁ hm₁) m₂ hm₂

private lemma is2_9_zero_indep : ∀ m₁ ∈ ([48, 49, 96, 97, 112, 113] : List (Fin 512)),
    ∀ m₂ ∈ ([48, 49, 96, 97, 112, 113] : List (Fin 512)), compat9 m₁ m₂ = false := by
  have h : ([48, 49, 96, 97, 112, 113] : List (Fin 512)).all
      (fun m₁ => ([48, 49, 96, 97, 112, 113] : List (Fin 512)).all (fun m₂ => !compat9 m₁ m₂)) = true := by decide
  intro m₁ hm₁ m₂ hm₂
  simpa using List.all_eq_true.mp (List.all_eq_true.mp h m₁ hm₁) m₂ hm₂

private lemma is3_9_zero_indep : ∀ m₁ ∈ ([48, 49, 56, 57, 112, 113, 120, 121] : List (Fin 512)),
    ∀ m₂ ∈ ([48, 49, 56, 57, 112, 113, 120, 121] : List (Fin 512)), compat9 m₁ m₂ = false := by
  have h : ([48, 49, 56, 57, 112, 113, 120, 121] : List (Fin 512)).all
      (fun m₁ => ([48, 49, 56, 57, 112, 113, 120, 121] : List (Fin 512)).all (fun m₂ => !compat9 m₁ m₂)) = true := by decide
  intro m₁ hm₁ m₂ hm₂
  simpa using List.all_eq_true.mp (List.all_eq_true.mp h m₁ hm₁) m₂ hm₂

private lemma is0_9_indep (s : Fin 18) (m₁ m₂ : Fin 512)
    (hv1 : valid9 m₁ = true) (hv2 : valid9 m₂ = true)
    (h1 : is0_9 m₁ s = true) (h2 : is0_9 m₂ s = true) :
    compat9 m₁ m₂ = false := by
  rw [is0_9_eq_rot] at h1 h2
  have hm1 := is0_9_zero_mem _ (valid9_rot9 m₁ s.val hv1) h1
  have hm2 := is0_9_zero_mem _ (valid9_rot9 m₂ s.val hv2) h2
  by_contra hne
  have hcr := compat9_rot9 m₁ m₂ s.val (Bool.eq_true_of_not_eq_false hne)
  have hind := is0_9_zero_indep _ (by simpa using hm1) _ (by simpa using hm2)
  rw [hcr] at hind; simp at hind

private lemma is1_9_indep (s : Fin 18) (m₁ m₂ : Fin 512)
    (hv1 : valid9 m₁ = true) (hv2 : valid9 m₂ = true)
    (h1 : is1_9 m₁ s = true) (h2 : is1_9 m₂ s = true) :
    compat9 m₁ m₂ = false := by
  rw [is1_9_eq_rot] at h1 h2
  have hm1 := is1_9_zero_mem _ (valid9_rot9 m₁ s.val hv1) h1
  have hm2 := is1_9_zero_mem _ (valid9_rot9 m₂ s.val hv2) h2
  by_contra hne
  have hcr := compat9_rot9 m₁ m₂ s.val (Bool.eq_true_of_not_eq_false hne)
  have hind := is1_9_zero_indep _ (by simpa using hm1) _ (by simpa using hm2)
  rw [hcr] at hind; simp at hind

private lemma is2_9_indep (sf : Fin 18 × Bool) (m₁ m₂ : Fin 512)
    (hv1 : valid9 m₁ = true) (hv2 : valid9 m₂ = true)
    (h1 : is2_9 m₁ sf = true) (h2 : is2_9 m₂ sf = true) :
    compat9 m₁ m₂ = false := by
  rw [is2_9_eq_rot_refl] at h1 h2
  by_contra hne
  have hc := Bool.eq_true_of_not_eq_false hne
  rcases sf with ⟨s, f⟩
  cases f
  · simp only [↓reduceIte] at h1 h2
    have hm1 := is2_9_zero_mem _ (valid9_rot9 m₁ s.val hv1) h1
    have hm2 := is2_9_zero_mem _ (valid9_rot9 m₂ s.val hv2) h2
    have hcr := compat9_rot9 m₁ m₂ s.val hc
    have hind := is2_9_zero_indep _ (by simpa using hm1) _ (by simpa using hm2)
    rw [hcr] at hind; simp at hind
  · simp only [Bool.true_eq_false, ↓reduceIte] at h1 h2
    have hm1 := is2_9_zero_mem _ (valid9_refl9 _ (valid9_rot9 m₁ s.val hv1)) h1
    have hm2 := is2_9_zero_mem _ (valid9_refl9 _ (valid9_rot9 m₂ s.val hv2)) h2
    have hcr := compat9_refl9 _ _ (compat9_rot9 m₁ m₂ s.val hc)
    have hind := is2_9_zero_indep _ (by simpa using hm1) _ (by simpa using hm2)
    rw [hcr] at hind; simp at hind

private lemma is3_9_indep (s : Fin 6) (m₁ m₂ : Fin 512)
    (hv1 : valid9 m₁ = true) (hv2 : valid9 m₂ = true)
    (h1 : is3_9 m₁ s = true) (h2 : is3_9 m₂ s = true) :
    compat9 m₁ m₂ = false := by
  rw [is3_9_eq_rot] at h1 h2
  have hm1 := is3_9_zero_mem _ (valid9_rot9 m₁ s.val hv1) h1
  have hm2 := is3_9_zero_mem _ (valid9_rot9 m₂ s.val hv2) h2
  by_contra hne
  have hcr := compat9_rot9 m₁ m₂ s.val (Bool.eq_true_of_not_eq_false hne)
  have hind := is3_9_zero_indep _ (by simpa using hm1) _ (by simpa using hm2)
  rw [hcr] at hind; simp at hind

private lemma valid9_double_count : ∀ m : Fin 512, valid9 m = true →
    3 * (Finset.univ.filter (fun s : Fin 18 => is0_9 m s = true)).card +
    2 * (Finset.univ.filter (fun s : Fin 18 => is1_9 m s = true)).card +
    (Finset.univ.filter (fun sf : Fin 18 × Bool => is2_9 m sf = true)).card = 6 ∧
    (Finset.univ.filter (fun sf : Fin 18 × Bool => is2_9 m sf = true)).card =
      (Finset.univ.filter (fun s : Fin 18 => is1_9 m s = true)).card +
      3 * (Finset.univ.filter (fun s : Fin 6 => is3_9 m s = true)).card := by
  apply forall_fin512
  decide

private def TightClique9 (C : Finset (Fin 512)) : Prop :=
  (∀ m ∈ C, valid9 m = true) ∧
  (∀ m₁ ∈ C, ∀ m₂ ∈ C, m₁ ≠ m₂ → compat9 m₁ m₂ = true) ∧
  (∀ s : Fin 18, ∃ m ∈ C, is1_9 m s = true) ∧
  (∀ sf : Fin 18 × Bool, ∃ m ∈ C, is2_9 m sf = true)

private lemma tightClique9_rot9 {C : Finset (Fin 512)} (hC : TightClique9 C) (k : ℕ) :
    TightClique9 (C.image (fun m => rot9 m k)) := by
  rcases hC with ⟨hv, hc, h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm; rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩; exact valid9_rot9 x k (hv x hx)
  · intro m₁ hm₁ m₂ hm₂ hne
    rcases Finset.mem_image.mp hm₁ with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hm₂ with ⟨y, hy, rfl⟩
    exact compat9_rot9 x y k (hc x hx y hy (fun hxy => hne (congrArg (fun z => rot9 z k) hxy)))
  · intro s
    rcases h1 ⟨(s.val + k) % 18, Nat.mod_lt _ (by omega)⟩ with ⟨x, hx, hxs⟩
    refine ⟨rot9 x k, Finset.mem_image_of_mem _ hx, ?_⟩
    rw [is1_9_rot9]; exact hxs
  · intro sf
    rcases h2 (⟨(sf.1.val + k) % 18, Nat.mod_lt _ (by omega)⟩, sf.2) with ⟨x, hx, hxs⟩
    refine ⟨rot9 x k, Finset.mem_image_of_mem _ hx, ?_⟩
    rw [is2_9_rot9]; exact hxs

private lemma tightClique9_refl9 {C : Finset (Fin 512)} (hC : TightClique9 C) :
    TightClique9 (C.image refl9) := by
  rcases hC with ⟨hv, hc, h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm; rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩; exact valid9_refl9 x (hv x hx)
  · intro m₁ hm₁ m₂ hm₂ hne
    rcases Finset.mem_image.mp hm₁ with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hm₂ with ⟨y, hy, rfl⟩
    exact compat9_refl9 x y (hc x hx y hy (fun hxy => hne (congrArg refl9 hxy)))
  · intro s
    rcases h1 ⟨(15 + 18 - s.val) % 18, Nat.mod_lt _ (by omega)⟩ with ⟨x, hx, hxs⟩
    refine ⟨refl9 x, Finset.mem_image_of_mem _ hx, ?_⟩
    rw [is1_9_refl9]; exact hxs
  · intro sf
    rcases h2 (⟨(18 - sf.1.val) % 18, Nat.mod_lt _ (by omega)⟩, !sf.2) with ⟨x, hx, hxs⟩
    refine ⟨refl9 x, Finset.mem_image_of_mem _ hx, ?_⟩
    rw [is2_9_refl9]; exact hxs

private def candS1 (s : Fin 18) : List (Fin 512) :=
  ([48, 96, 112, 304] : List (Fin 512)).map (fun x => rot9 x (18 - s.val))

private def candS2 (sf : Fin 18 × Bool) : List (Fin 512) :=
  if sf.2 = false then
    ([48, 49, 96, 97, 112, 113] : List (Fin 512)).map (fun x => rot9 x (18 - sf.1.val))
  else
    ([48, 49, 96, 97, 112, 113] : List (Fin 512)).map (fun x => rot9 (refl9 x) (18 - sf.1.val))

private lemma mem_candS1_of_is1 {m : Fin 512} {s : Fin 18}
    (hv : valid9 m = true) (h1 : is1_9 m s = true) : m ∈ candS1 s := by
  rw [is1_9_eq_rot] at h1
  have hmem := is1_9_zero_mem _ (valid9_rot9 m s.val hv) h1
  have hin : rot9 m s.val ∈ ([48, 96, 112, 304] : List (Fin 512)) := by simpa using hmem
  have hinv : rot9 (rot9 m s.val) (18 - s.val) = m := by
    rw [rot9_add, show s.val + (18 - s.val) = 18 by omega, rot9_18]
  rw [← hinv]
  exact List.mem_map.mpr ⟨rot9 m s.val, hin, rfl⟩

private lemma mem_candS2_of_is2 {m : Fin 512} {sf : Fin 18 × Bool}
    (hv : valid9 m = true) (h2 : is2_9 m sf = true) : m ∈ candS2 sf := by
  rw [is2_9_eq_rot_refl] at h2
  rcases sf with ⟨s, f⟩
  cases f
  · simp only [↓reduceIte] at h2
    have hmem := is2_9_zero_mem _ (valid9_rot9 m s.val hv) h2
    have hin : rot9 m s.val ∈ ([48, 49, 96, 97, 112, 113] : List (Fin 512)) := by simpa using hmem
    have hinv : rot9 (rot9 m s.val) (18 - s.val) = m := by
      rw [rot9_add, show s.val + (18 - s.val) = 18 by omega, rot9_18]
    rw [← hinv]
    simp only [candS2, ↓reduceIte]
    exact List.mem_map.mpr ⟨rot9 m s.val, hin, rfl⟩
  · simp only [Bool.true_eq_false, ↓reduceIte] at h2
    have hmem := is2_9_zero_mem _ (valid9_refl9 _ (valid9_rot9 m s.val hv)) h2
    have hin : refl9 (rot9 m s.val) ∈ ([48, 49, 96, 97, 112, 113] : List (Fin 512)) := by simpa using hmem
    have hinv : rot9 (refl9 (refl9 (rot9 m s.val))) (18 - s.val) = m := by
      rw [refl9_invol, rot9_add, show s.val + (18 - s.val) = 18 by omega, rot9_18]
    rw [← hinv]
    simp only [candS2, Bool.true_eq_false, ↓reduceIte]
    exact List.mem_map.mpr ⟨refl9 (rot9 m s.val), hin, rfl⟩

private lemma known_all_compat {C : Finset (Fin 512)} (hC : TightClique9 C)
    (known : List (Fin 512)) (hknown : ∀ u ∈ known, u ∈ C) {m : Fin 512} (hmC : m ∈ C) :
    known.all (fun u => decide (u = m) || compat9 u m) = true := by
  rw [List.all_eq_true]
  intro u hu
  by_cases hum : u = m
  · simp [hum]
  · simp [hC.2.1 u (hknown u hu) m hmC hum]

private lemma force_S1 {C : Finset (Fin 512)} (hC : TightClique9 C)
    (s : Fin 18) (known : List (Fin 512)) (target : Fin 512)
    (hknown : ∀ u ∈ known, u ∈ C)
    (hcheck : (candS1 s).all (fun m =>
      !(known.all (fun u => decide (u = m) || compat9 u m)) || decide (m = target)) = true) :
    target ∈ C := by
  rcases hC.2.2.1 s with ⟨m, hmC, hms⟩
  have hm := mem_candS1_of_is1 (hC.1 m hmC) hms
  have hall := List.all_eq_true.mp hcheck m hm
  have hk := known_all_compat hC known hknown hmC
  simp only [hk, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hall
  rwa [← hall]

private lemma force_S2 {C : Finset (Fin 512)} (hC : TightClique9 C)
    (sf : Fin 18 × Bool) (known : List (Fin 512)) (target : Fin 512)
    (hknown : ∀ u ∈ known, u ∈ C)
    (hcheck : (candS2 sf).all (fun m =>
      !(known.all (fun u => decide (u = m) || compat9 u m)) || decide (m = target)) = true) :
    target ∈ C := by
  rcases hC.2.2.2 sf with ⟨m, hmC, hms⟩
  have hm := mem_candS2_of_is2 (hC.1 m hmC) hms
  have hall := List.all_eq_true.mp hcheck m hm
  have hk := known_all_compat hC known hknown hmC
  simp only [hk, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hall
  rwa [← hall]

private lemma split2_S1 {C : Finset (Fin 512)} (hC : TightClique9 C)
    (s : Fin 18) (known : List (Fin 512)) (t₁ t₂ : Fin 512)
    (hknown : ∀ u ∈ known, u ∈ C)
    (hcheck : (candS1 s).all (fun m =>
      !(known.all (fun u => decide (u = m) || compat9 u m)) ||
        decide (m = t₁) || decide (m = t₂)) = true) :
    t₁ ∈ C ∨ t₂ ∈ C := by
  rcases hC.2.2.1 s with ⟨m, hmC, hms⟩
  have hm := mem_candS1_of_is1 (hC.1 m hmC) hms
  have hall := List.all_eq_true.mp hcheck m hm
  have hk := known_all_compat hC known hknown hmC
  simp only [hk, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hall
  rcases hall with rfl | rfl
  · exact Or.inl hmC
  · exact Or.inr hmC

private lemma split2_S2 {C : Finset (Fin 512)} (hC : TightClique9 C)
    (sf : Fin 18 × Bool) (known : List (Fin 512)) (t₁ t₂ : Fin 512)
    (hknown : ∀ u ∈ known, u ∈ C)
    (hcheck : (candS2 sf).all (fun m =>
      !(known.all (fun u => decide (u = m) || compat9 u m)) ||
        decide (m = t₁) || decide (m = t₂)) = true) :
    t₁ ∈ C ∨ t₂ ∈ C := by
  rcases hC.2.2.2 sf with ⟨m, hmC, hms⟩
  have hm := mem_candS2_of_is2 (hC.1 m hmC) hms
  have hall := List.all_eq_true.mp hcheck m hm
  have hk := known_all_compat hC known hknown hmC
  simp only [hk, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hall
  rcases hall with rfl | rfl
  · exact Or.inl hmC
  · exact Or.inr hmC

private lemma dead_S1 {C : Finset (Fin 512)} (hC : TightClique9 C)
    (s : Fin 18) (known : List (Fin 512))
    (hknown : ∀ u ∈ known, u ∈ C)
    (hcheck : (candS1 s).all (fun m =>
      !(known.all (fun u => decide (u = m) || compat9 u m))) = true) :
    False := by
  rcases hC.2.2.1 s with ⟨m, hmC, hms⟩
  have hm := mem_candS1_of_is1 (hC.1 m hmC) hms
  have hall := List.all_eq_true.mp hcheck m hm
  have hk := known_all_compat hC known hknown hmC
  simp [hk] at hall

private lemma dead_S2 {C : Finset (Fin 512)} (hC : TightClique9 C)
    (sf : Fin 18 × Bool) (known : List (Fin 512))
    (hknown : ∀ u ∈ known, u ∈ C)
    (hcheck : (candS2 sf).all (fun m =>
      !(known.all (fun u => decide (u = m) || compat9 u m))) = true) :
    False := by
  rcases hC.2.2.2 sf with ⟨m, hmC, hms⟩
  have hm := mem_candS2_of_is2 (hC.1 m hmC) hms
  have hall := List.all_eq_true.mp hcheck m hm
  have hk := known_all_compat hC known hknown hmC
  simp [hk] at hall

private lemma tightClique9_no_48 {C : Finset (Fin 512)} (hC : TightClique9 C) (h48 : (48 : Fin 512) ∈ C) :
    False := by
  have h51 : (51 : Fin 512) ∈ C :=
    force_S1 hC 6 [48] 51 (by simp [h48]) (by decide)
  have h408 : (408 : Fin 512) ∈ C :=
    force_S1 hC 17 [48, 51] 408 (by simp [h48, h51]) (by decide)
  rcases split2_S1 hC 1 [48, 51, 408] 193 225 (by simp [h48, h51, h408]) (by decide) with h193 | h225
  · have h241 : (241 : Fin 512) ∈ C :=
      force_S2 hC (4, true) [48, 51, 408, 193] 241 (by simp [h48, h51, h408, h193]) (by decide)
    have h124 : (124 : Fin 512) ∈ C :=
      force_S1 hC 12 [48, 51, 408, 193, 241] 124 (by simp [h48, h51, h408, h193, h241]) (by decide)
    have h28 : (28 : Fin 512) ∈ C :=
      force_S2 hC (5, false) [48, 51, 408, 193, 241, 124] 28
        (by simp [h48, h51, h408, h193, h241, h124]) (by decide)
    have h262 : (262 : Fin 512) ∈ C :=
      force_S1 hC 4 [48, 51, 408, 193, 241, 124, 28] 262
        (by simp [h48, h51, h408, h193, h241, h124, h28]) (by decide)
    have h231 : (231 : Fin 512) ∈ C :=
      force_S2 hC (7, false) [48, 51, 408, 193, 241, 124, 28, 262] 231
        (by simp [h48, h51, h408, h193, h241, h124, h28, h262]) (by decide)
    have h415 : (415 : Fin 512) ∈ C :=
      force_S1 hC 9 [48, 51, 408, 193, 241, 124, 28, 262, 231] 415
        (by simp [h48, h51, h408, h193, h241, h124, h28, h262, h231]) (by decide)
    have h486 : (486 : Fin 512) ∈ C :=
      force_S1 hC 14 [48, 51, 408, 193, 241, 124, 28, 262, 231, 415] 486
        (by simp [h48, h51, h408, h193, h241, h124, h28, h262, h231, h415]) (by decide)
    exact dead_S2 hC (1, true) [48, 51, 408, 193, 241, 124, 28, 262, 231, 415, 486]
      (by simp [h48, h51, h408, h193, h241, h124, h28, h262, h231, h415, h486]) (by decide)
  · have h387 : (387 : Fin 512) ∈ C :=
      force_S1 hC 2 [48, 51, 408, 225] 387 (by simp [h48, h51, h408, h225]) (by decide)
    have h249 : (249 : Fin 512) ∈ C :=
      force_S1 hC 13 [48, 51, 408, 225, 387] 249 (by simp [h48, h51, h408, h225, h387]) (by decide)
    have h231 : (231 : Fin 512) ∈ C :=
      force_S2 hC (7, false) [48, 51, 408, 225, 387, 249] 231
        (by simp [h48, h51, h408, h225, h387, h249]) (by decide)
    have h486 : (486 : Fin 512) ∈ C :=
      force_S1 hC 14 [48, 51, 408, 225, 387, 249, 231] 486
        (by simp [h48, h51, h408, h225, h387, h249, h231]) (by decide)
    have h60 : (60 : Fin 512) ∈ C :=
      force_S2 hC (11, false) [48, 51, 408, 225, 387, 249, 231, 486] 60
        (by simp [h48, h51, h408, h225, h387, h249, h231, h486]) (by decide)
    have h12 : (12 : Fin 512) ∈ C :=
      force_S1 hC 5 [48, 51, 408, 225, 387, 249, 231, 486, 60] 12
        (by simp [h48, h51, h408, h225, h387, h249, h231, h486, h60]) (by decide)
    have h398 : (398 : Fin 512) ∈ C :=
      force_S2 hC (7, true) [48, 51, 408, 225, 387, 249, 231, 486, 60, 12] 398
        (by simp [h48, h51, h408, h225, h387, h249, h231, h486, h60, h12]) (by decide)
    exact dead_S1 hC 9 [48, 51, 408, 225, 387, 249, 231, 486, 60, 12, 398]
      (by simp [h48, h51, h408, h225, h387, h249, h231, h486, h60, h12, h398]) (by decide)

private lemma tightClique9_force_core5_of_56 {C : Finset (Fin 512)} (hC : TightClique9 C)
    (h56 : (56 : Fin 512) ∈ C) :
    (96 : Fin 512) ∈ C ∧ (249 : Fin 512) ∈ C ∧ (51 : Fin 512) ∈ C ∧
      (56 : Fin 512) ∈ C ∧ (227 : Fin 512) ∈ C := by
  have h96 : (96 : Fin 512) ∈ C :=
    force_S1 hC 0 [56] 96 (by simp [h56]) (by decide)
  have h12 : (12 : Fin 512) ∈ C :=
    force_S1 hC 5 [56, 96] 12 (by simp [h56, h96]) (by decide)
  have h51 : (51 : Fin 512) ∈ C :=
    force_S1 hC 6 [56, 96, 12] 51 (by simp [h56, h96, h12]) (by decide)
  have h318 : (318 : Fin 512) ∈ C :=
    force_S1 hC 11 [56, 96, 12, 51] 318 (by simp [h56, h96, h12, h51]) (by decide)
  have h249 : (249 : Fin 512) ∈ C :=
    force_S1 hC 12 [56, 96, 12, 51, 318] 249 (by simp [h56, h96, h12, h51, h318]) (by decide)
  have h408 : (408 : Fin 512) ∈ C :=
    force_S1 hC 17 [56, 96, 12, 51, 318, 249] 408
      (by simp [h56, h96, h12, h51, h318, h249]) (by decide)
  rcases split2_S2 hC (1, false) [56, 96, 12, 51, 318, 249, 408] 195 227
      (by simp [h56, h96, h12, h51, h318, h249, h408]) (by decide) with h195 | h227
  · have h390 : (390 : Fin 512) ∈ C :=
      force_S1 hC 3 [56, 96, 12, 51, 318, 249, 408, 195] 390
        (by simp [h56, h96, h12, h51, h318, h249, h408, h195]) (by decide)
    have h207 : (207 : Fin 512) ∈ C :=
      force_S1 hC 8 [56, 96, 12, 51, 318, 249, 408, 195, 390] 207
        (by simp [h56, h96, h12, h51, h318, h249, h408, h195, h390]) (by decide)
    have h486 : (486 : Fin 512) ∈ C :=
      force_S1 hC 14 [56, 96, 12, 51, 318, 249, 408, 195, 390, 207] 486
        (by simp [h56, h96, h12, h51, h318, h249, h408, h195, h390, h207]) (by decide)
    exact False.elim (dead_S2 hC (1, true) [56, 96, 12, 51, 318, 249, 408, 195, 390, 207, 486]
      (by simp [h56, h96, h12, h51, h318, h249, h408, h195, h390, h207, h486]) (by decide))
  · exact ⟨h96, h249, h51, h56, h227⟩

private lemma pair_dir_of_code9 {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 8))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 8))
    (code : Fin N → Fin 512)
    (hbit : ∀ (j : Fin N) (t : ℕ), bit9 (code j) t = bstar 9 N a j t)
    {x y : Fin N} (hxy : x < y) :
    bit9 (code x) (a x y).val = true ∧ bit9 (code x) ((a x y).val + 1) = true ∧
    bit9 (code y) (a x y).val = false ∧ bit9 (code y) ((a x y).val + 1) = false := by
  have hL := bstar_left 9 N a hNZ hWAL (by omega) hxy
  have hR := bstar_right 9 N a hNZ hWAR (by omega) hxy
  rw [hbit, hbit, hbit, hbit]
  exact ⟨hL.1, hL.2, hR.1, hR.2⟩

private lemma core5_tb_unsat {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 8))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 8))
    (code : Fin N → Fin 512)
    (hbit : ∀ (j : Fin N) (t : ℕ), bit9 (code j) t = bstar 9 N a j t)
    (c0 c1 c2 c3 c4 : Fin 512) (d : ℕ)
    (h_14 : (∀ r : Fin 9, bit9 c4 r.val = true → bit9 c4 (r.val + 1) = true →
      bit9 c1 r.val = false → bit9 c1 (r.val + 1) = false → False) ∧
      (∀ r : Fin 9, bit9 c1 r.val = true → bit9 c1 (r.val + 1) = true →
      bit9 c4 r.val = false → bit9 c4 (r.val + 1) = false → r.val = 3 + d))
    (h_42 : (∀ r : Fin 9, bit9 c2 r.val = true → bit9 c2 (r.val + 1) = true →
      bit9 c4 r.val = false → bit9 c4 (r.val + 1) = false → False) ∧
      (∀ r : Fin 9, bit9 c4 r.val = true → bit9 c4 (r.val + 1) = true →
      bit9 c2 r.val = false → bit9 c2 (r.val + 1) = false → r.val = 6 + d))
    (h_23 : (∀ r : Fin 9, bit9 c3 r.val = true → bit9 c3 (r.val + 1) = true →
      bit9 c2 r.val = false → bit9 c2 (r.val + 1) = false → False) ∧
      (∀ r : Fin 9, bit9 c2 r.val = true → bit9 c2 (r.val + 1) = true →
      bit9 c3 r.val = false → bit9 c3 (r.val + 1) = false → r.val = d))
    (h_30 : (∀ r : Fin 9, bit9 c0 r.val = true → bit9 c0 (r.val + 1) = true →
      bit9 c3 r.val = false → bit9 c3 (r.val + 1) = false → False) ∧
      (∀ r : Fin 9, bit9 c3 r.val = true → bit9 c3 (r.val + 1) = true →
      bit9 c0 r.val = false → bit9 c0 (r.val + 1) = false → r.val = 3 + d))
    (h_13 : ∀ r : Fin 9, bit9 c1 r.val = true → bit9 c1 (r.val + 1) = true →
      bit9 c3 r.val = false → bit9 c3 (r.val + 1) = false → r.val = 6 + d)
    (h_40 : ∀ r : Fin 9, bit9 c4 r.val = true → bit9 c4 (r.val + 1) = true →
      bit9 c0 r.val = false → bit9 c0 (r.val + 1) = false → r.val = d)
    (h_43 : ∀ r : Fin 9, bit9 c4 r.val = true → bit9 c4 (r.val + 1) = true →
      bit9 c3 r.val = false → bit9 c3 (r.val + 1) = false → r.val = d ∨ r.val = 6 + d)
    (hdistinct : c0 ≠ c1 ∧ c0 ≠ c2 ∧ c0 ≠ c3 ∧ c0 ≠ c4 ∧ c1 ≠ c2 ∧ c1 ≠ c3 ∧ c1 ≠ c4 ∧
      c2 ≠ c3 ∧ c2 ≠ c4 ∧ c3 ≠ c4)
    {v0 v1 v2 v3 v4 : Fin N}
    (hv0 : code v0 = c0) (hv1 : code v1 = c1) (hv2 : code v2 = c2)
    (hv3 : code v3 = c3) (hv4 : code v4 = c4) : False := by
  have h14_lt : v1 < v4 := by
    have hne : v1 ≠ v4 := fun h => hdistinct.2.2.2.2.2.2.1 (by rw [← hv1, ← hv4, h])
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · have hp := pair_dir_of_code9 a hNZ hWAR hWAL code hbit h
      rw [hv4, hv1] at hp
      exact False.elim (h_14.1 (a v4 v1) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)
  have h42_lt : v4 < v2 := by
    have hne : v4 ≠ v2 := fun h => hdistinct.2.2.2.2.2.2.2.2.1 (by rw [← hv2, ← hv4, h])
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · have hp := pair_dir_of_code9 a hNZ hWAR hWAL code hbit h
      rw [hv2, hv4] at hp
      exact False.elim (h_42.1 (a v2 v4) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)
  have h23_lt : v2 < v3 := by
    have hne : v2 ≠ v3 := fun h => hdistinct.2.2.2.2.2.2.2.1 (by rw [← hv2, ← hv3, h])
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · have hp := pair_dir_of_code9 a hNZ hWAR hWAL code hbit h
      rw [hv3, hv2] at hp
      exact False.elim (h_23.1 (a v3 v2) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)
  have h30_lt : v3 < v0 := by
    have hne : v3 ≠ v0 := fun h => hdistinct.2.2.1 (by rw [← hv0, ← hv3, h])
    rcases lt_or_gt_of_ne hne with h | h
    · exact h
    · have hp := pair_dir_of_code9 a hNZ hWAR hWAL code hbit h
      rw [hv0, hv3] at hp
      exact False.elim (h_30.1 (a v0 v3) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2)
  have h43_lt : v4 < v3 := lt_trans h42_lt h23_lt
  have h13_lt : v1 < v3 := lt_trans h14_lt h43_lt
  have h40_lt : v4 < v0 := lt_trans h43_lt h30_lt
  have ha14 : (a v1 v4).val = 3 + d := by
    have hp := pair_dir_of_code9 a hNZ hWAR hWAL code hbit h14_lt
    rw [hv1, hv4] at hp; exact h_14.2 _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have ha30 : (a v3 v0).val = 3 + d := by
    have hp := pair_dir_of_code9 a hNZ hWAR hWAL code hbit h30_lt
    rw [hv3, hv0] at hp; exact h_30.2 _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have ha13 : (a v1 v3).val = 6 + d := by
    have hp := pair_dir_of_code9 a hNZ hWAR hWAL code hbit h13_lt
    rw [hv1, hv3] at hp; exact h_13 _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have ha40 : (a v4 v0).val = d := by
    have hp := pair_dir_of_code9 a hNZ hWAR hWAL code hbit h40_lt
    rw [hv4, hv0] at hp; exact h_40 _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have ha43 : (a v4 v3).val = d ∨ (a v4 v3).val = 6 + d := by
    have hp := pair_dir_of_code9 a hNZ hWAR hWAL code hbit h43_lt
    rw [hv4, hv3] at hp; exact h_43 _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  rcases ha43 with ha43 | ha43
  · have htb := hTB v1 v4 v3 h14_lt h43_lt
    rcases htb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [Fin.le_def, ha14, ha13, ha43] at h1 h2 <;> omega
  · have htb := hTB v4 v3 v0 h43_lt h30_lt
    rcases htb with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [Fin.le_def, ha43, ha40, ha30] at h1 h2 <;> omega

private lemma sum_eq_card_of_le_one {β : Type*} [Fintype β] (f : β → ℕ)
    (hle : ∀ x : β, f x ≤ 1) (hsum : ∑ x : β, f x = Fintype.card β) :
    ∀ x : β, f x = 1 := by
  intro x
  by_contra hne
  have hlt : f x < 1 := lt_of_le_of_ne (hle x) hne
  have hstrict : ∑ y : β, f y < ∑ _y : β, 1 := by
    apply Finset.sum_lt_sum (fun y _ => hle y)
    exact ⟨x, Finset.mem_univ x, hlt⟩
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hstrict
  omega

theorem tb_bound_n5 {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 8))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 8)) :
    N ≤ 20 := by
  by_contra hgt
  push Not at hgt
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 9 - 1) := hWAR
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 9 - 1) := hWAL
  let code : Fin N → Fin 512 := fun j => ⟨encodeBits 9 (bstar 9 N a j), encodeBits_lt 9 _⟩
  have hbit : ∀ (j : Fin N) (t : ℕ), bit9 (code j) t = bstar 9 N a j t := by
    intro j t
    unfold bit9
    dsimp only
    have hmod : bstar 9 N a j (t % 18) = bstar 9 N a j t := bstar_mod 9 N a (by omega) j t
    rw [← hmod]
    have hlt : t % 18 < 18 := Nat.mod_lt t (by omega)
    split_ifs with h9
    · exact testBit_encodeBits 9 (bstar 9 N a j) (t % 18) h9
    · rw [testBit_encodeBits 9 (bstar 9 N a j) (t % 18 - 9) (by omega)]
      have hant := bstar_antipodal 9 N a hNZ hWAR' hWAL' (by omega) j (t % 18 - 9)
      rw [show t % 18 - 9 + 9 = t % 18 by omega] at hant
      exact hant.symm
  have hval : ∀ j : Fin N, valid9 (code j) = true := by
    intro j
    simp only [valid9, decide_eq_true_eq]
    intro t ht
    simp only [hbit] at ht ⊢
    exact bstar_no_island 9 N a hNZ hWAR' hWAL' (by omega) j t.val ht
  have hcompat : ∀ i j : Fin N, i ≠ j → compat9 (code i) (code j) = true := by
    intro i j hij
    simp only [compat9, decide_eq_true_eq]
    rcases lt_or_gt_of_ne hij with hlt | hgt'
    · refine ⟨a i j, ?_, ?_, ?_⟩
      · have hL := bstar_left 9 N a hNZ hWAL' (by omega) hlt
        rw [hbit, hbit, hL.1, hL.2]
      · have hR := bstar_right 9 N a hNZ hWAR' (by omega) hlt
        rw [hbit, hbit, hR.1, hR.2]
      · have hL := bstar_left 9 N a hNZ hWAL' (by omega) hlt
        have hR := bstar_right 9 N a hNZ hWAR' (by omega) hlt
        rw [hbit, hbit, hL.1, hR.1]; decide
    · refine ⟨a j i, ?_, ?_, ?_⟩
      · have hR := bstar_right 9 N a hNZ hWAR' (by omega) hgt'
        rw [hbit, hbit, hR.1, hR.2]
      · have hL := bstar_left 9 N a hNZ hWAL' (by omega) hgt'
        rw [hbit, hbit, hL.1, hL.2]
      · have hL := bstar_left 9 N a hNZ hWAL' (by omega) hgt'
        have hR := bstar_right 9 N a hNZ hWAR' (by omega) hgt'
        rw [hbit, hbit, hR.1, hL.1]; decide
  have hinj : Function.Injective code := by
    intro i j hxy
    by_contra hne
    have hc := hcompat i j hne
    rw [hxy] at hc
    simp [compat9] at hc
  let C : Finset (Fin 512) := Finset.univ.image code
  have hCcard : C.card = N := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hCval : ∀ m ∈ C, valid9 m = true := by
    intro m hm; rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩; exact hval j
  have hCcliq : ∀ m₁ ∈ C, ∀ m₂ ∈ C, m₁ ≠ m₂ → compat9 m₁ m₂ = true := by
    intro m₁ hm₁ m₂ hm₂ hne
    rcases Finset.mem_image.mp hm₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hm₂ with ⟨j, _, rfl⟩
    exact hcompat i j (fun hij => hne (congrArg code hij))
  have hle0_pt : ∀ s : Fin 18, (C.filter (fun m => is0_9 m s = true)).card ≤ 1 := fun s =>
    card_filter_le_one_of_clique C (fun m => is0_9 m s) fun x hx y hy hx0 hy0 => by
      by_contra hne
      have hc := hCcliq x hx y hy hne
      have hi := is0_9_indep s x y (hCval x hx) (hCval y hy) hx0 hy0
      rw [hc] at hi; simp at hi
  have hle1_pt : ∀ s : Fin 18, (C.filter (fun m => is1_9 m s = true)).card ≤ 1 := fun s =>
    card_filter_le_one_of_clique C (fun m => is1_9 m s) fun x hx y hy hx1 hy1 => by
      by_contra hne
      have hc := hCcliq x hx y hy hne
      have hi := is1_9_indep s x y (hCval x hx) (hCval y hy) hx1 hy1
      rw [hc] at hi; simp at hi
  have hle2_pt : ∀ sf : Fin 18 × Bool, (C.filter (fun m => is2_9 m sf = true)).card ≤ 1 := fun sf =>
    card_filter_le_one_of_clique C (fun m => is2_9 m sf) fun x hx y hy hx2 hy2 => by
      by_contra hne
      have hc := hCcliq x hx y hy hne
      have hi := is2_9_indep sf x y (hCval x hx) (hCval y hy) hx2 hy2
      rw [hc] at hi; simp at hi
  have hle3_pt : ∀ s : Fin 6, (C.filter (fun m => is3_9 m s = true)).card ≤ 1 := fun s =>
    card_filter_le_one_of_clique C (fun m => is3_9 m s) fun x hx y hy hx3 hy3 => by
      by_contra hne
      have hc := hCcliq x hx y hy hne
      have hi := is3_9_indep s x y (hCval x hx) (hCval y hy) hx3 hy3
      rw [hc] at hi; simp at hi
  let S0 := ∑ s : Fin 18, (C.filter (fun m => is0_9 m s = true)).card
  let S1 := ∑ s : Fin 18, (C.filter (fun m => is1_9 m s = true)).card
  let S2 := ∑ sf : Fin 18 × Bool, (C.filter (fun m => is2_9 m sf = true)).card
  let S3 := ∑ s : Fin 6, (C.filter (fun m => is3_9 m s = true)).card
  have hS0_le : S0 ≤ 18 := by
    calc S0 ≤ ∑ _s : Fin 18, 1 := Finset.sum_le_sum fun s _ => hle0_pt s
      _ = 18 := by simp
  have hS1_le : S1 ≤ 18 := by
    calc S1 ≤ ∑ _s : Fin 18, 1 := Finset.sum_le_sum fun s _ => hle1_pt s
      _ = 18 := by simp
  have hS2_le : S2 ≤ 36 := by
    calc S2 ≤ ∑ _sf : Fin 18 × Bool, 1 := Finset.sum_le_sum fun sf _ => hle2_pt sf
      _ = 36 := by simp
  have h6N : 6 * C.card = 3 * S0 + 2 * S1 + S2 := by
    calc 6 * C.card = ∑ _m ∈ C, 6 := by simp [mul_comm]
      _ = ∑ m ∈ C, (3 * (Finset.univ.filter (fun s : Fin 18 => is0_9 m s = true)).card +
            2 * (Finset.univ.filter (fun s : Fin 18 => is1_9 m s = true)).card +
            (Finset.univ.filter (fun sf : Fin 18 × Bool => is2_9 m sf = true)).card) :=
          Finset.sum_congr rfl fun m hm => (valid9_double_count m (hCval m hm)).1.symm
      _ = 3 * (∑ m ∈ C, (Finset.univ.filter (fun s : Fin 18 => is0_9 m s = true)).card) +
          2 * (∑ m ∈ C, (Finset.univ.filter (fun s : Fin 18 => is1_9 m s = true)).card) +
          ∑ m ∈ C, (Finset.univ.filter (fun sf : Fin 18 × Bool => is2_9 m sf = true)).card := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 3 * S0 + 2 * S1 + S2 := by
          rw [sum_card_filter_comm C is0_9, sum_card_filter_comm C is1_9, sum_card_filter_comm C is2_9]
  have hS2_eq : S2 = S1 + 3 * S3 := by
    calc S2 = ∑ m ∈ C, (Finset.univ.filter (fun sf : Fin 18 × Bool => is2_9 m sf = true)).card :=
          (sum_card_filter_comm C is2_9).symm
      _ = ∑ m ∈ C, ((Finset.univ.filter (fun s : Fin 18 => is1_9 m s = true)).card +
            3 * (Finset.univ.filter (fun s : Fin 6 => is3_9 m s = true)).card) :=
          Finset.sum_congr rfl fun m hm => (valid9_double_count m (hCval m hm)).2
      _ = (∑ m ∈ C, (Finset.univ.filter (fun s : Fin 18 => is1_9 m s = true)).card) +
          3 * (∑ m ∈ C, (Finset.univ.filter (fun s : Fin 6 => is3_9 m s = true)).card) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = S1 + 3 * S3 := by
          rw [sum_card_filter_comm C is1_9, sum_card_filter_comm C is3_9]
  have hS1_eq18 : S1 = 18 := by omega
  have hS2_eq36 : S2 = 36 := by omega
  have hS3_eq6 : S3 = 6 := by omega
  have hhit1 : ∀ s : Fin 18, ∃ m ∈ C, is1_9 m s = true := by
    intro s
    have hcard1 := sum_eq_card_of_le_one
      (fun s : Fin 18 => (C.filter (fun m => is1_9 m s = true)).card)
      hle1_pt (by simpa [S1] using hS1_eq18) s
    rcases Finset.card_pos.mp (by omega : 0 < (C.filter (fun m => is1_9 m s = true)).card) with ⟨m, hm⟩
    exact ⟨m, (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩
  have hhit2 : ∀ sf : Fin 18 × Bool, ∃ m ∈ C, is2_9 m sf = true := by
    intro sf
    have hcard1 := sum_eq_card_of_le_one
      (fun sf : Fin 18 × Bool => (C.filter (fun m => is2_9 m sf = true)).card)
      hle2_pt (by simpa [S2] using hS2_eq36) sf
    rcases Finset.card_pos.mp (by omega : 0 < (C.filter (fun m => is2_9 m sf = true)).card) with ⟨m, hm⟩
    exact ⟨m, (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩
  have hhit3 : ∃ m ∈ C, is3_9 m 0 = true := by
    have hcard1 := sum_eq_card_of_le_one
      (fun s : Fin 6 => (C.filter (fun m => is3_9 m s = true)).card)
      hle3_pt (by simpa [S3] using hS3_eq6) 0
    rcases Finset.card_pos.mp (by omega : 0 < (C.filter (fun m => is3_9 m 0 = true)).card) with ⟨m, hm⟩
    exact ⟨m, (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩
  have hTC : TightClique9 C := ⟨hCval, hCcliq, hhit1, hhit2⟩
  rcases hhit3 with ⟨m0, hm0C, hm03⟩
  have hm0_cases := is3_9_zero_mem m0 (hCval m0 hm0C) hm03
  rcases hm0_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tightClique9_no_48 hTC hm0C
  · have himg : (48 : Fin 512) ∈ (C.image refl9).image (fun m => rot9 m 9) := by
      have hr : rot9 (refl9 (49 : Fin 512)) 9 = (48 : Fin 512) := by decide
      rw [← hr]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hm0C)
    exact tightClique9_no_48 (tightClique9_rot9 (tightClique9_refl9 hTC) 9) himg
  · rcases tightClique9_force_core5_of_56 hTC hm0C with ⟨h96, h249, h51, h56, h227⟩
    rcases Finset.mem_image.mp h96 with ⟨v0, _, hv0⟩
    rcases Finset.mem_image.mp h249 with ⟨v1, _, hv1⟩
    rcases Finset.mem_image.mp h51 with ⟨v2, _, hv2⟩
    rcases Finset.mem_image.mp h56 with ⟨v3, _, hv3⟩
    rcases Finset.mem_image.mp h227 with ⟨v4, _, hv4⟩
    exact core5_tb_unsat a hTB hNZ hWAR' hWAL' code hbit 96 249 51 56 227 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hv0 hv1 hv2 hv3 hv4
  · have himg : (48 : Fin 512) ∈ C.image (fun m => rot9 m 6) := by
      have hr : rot9 (57 : Fin 512) 6 = (48 : Fin 512) := by decide
      rw [← hr]
      exact Finset.mem_image_of_mem _ hm0C
    exact tightClique9_no_48 (tightClique9_rot9 hTC 6) himg
  · have himg : (48 : Fin 512) ∈ (C.image refl9).image (fun m => rot9 m 15) := by
      have hr : rot9 (refl9 (112 : Fin 512)) 15 = (48 : Fin 512) := by decide
      rw [← hr]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hm0C)
    exact tightClique9_no_48 (tightClique9_rot9 (tightClique9_refl9 hTC) 15) himg
  · have himg56 : (56 : Fin 512) ∈ C.image (fun m => rot9 m 1) := by
      have hr : rot9 (113 : Fin 512) 1 = (56 : Fin 512) := by decide
      rw [← hr]
      exact Finset.mem_image_of_mem _ hm0C
    rcases tightClique9_force_core5_of_56 (tightClique9_rot9 hTC 1) himg56 with
      ⟨h96, h249, h51, h56, h227⟩
    have pull : ∀ (x y : Fin 512), rot9 x 1 = y → y ∈ C.image (fun m => rot9 m 1) → x ∈ C := by
      intro x y hxy hy
      rcases Finset.mem_image.mp hy with ⟨z, hzC, hzy⟩
      have hxz : x = z := rot9_inj 1 (hxy.trans hzy.symm)
      rwa [hxz]
    have h193 : (193 : Fin 512) ∈ C := pull 193 96 (by decide) h96
    have h499 : (499 : Fin 512) ∈ C := pull 499 249 (by decide) h249
    have h103 : (103 : Fin 512) ∈ C := pull 103 51 (by decide) h51
    have h113 : (113 : Fin 512) ∈ C := pull 113 56 (by decide) h56
    have h455 : (455 : Fin 512) ∈ C := pull 455 227 (by decide) h227
    rcases Finset.mem_image.mp h193 with ⟨v0, _, hv0⟩
    rcases Finset.mem_image.mp h499 with ⟨v1, _, hv1⟩
    rcases Finset.mem_image.mp h103 with ⟨v2, _, hv2⟩
    rcases Finset.mem_image.mp h113 with ⟨v3, _, hv3⟩
    rcases Finset.mem_image.mp h455 with ⟨v4, _, hv4⟩
    exact core5_tb_unsat a hTB hNZ hWAR' hWAL' code hbit 193 499 103 113 455 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hv0 hv1 hv2 hv3 hv4
  · have himg : (48 : Fin 512) ∈ C.image (fun m => rot9 m 12) := by
      have hr : rot9 (120 : Fin 512) 12 = (48 : Fin 512) := by decide
      rw [← hr]
      exact Finset.mem_image_of_mem _ hm0C
    exact tightClique9_no_48 (tightClique9_rot9 hTC 12) himg
  · have himg : (48 : Fin 512) ∈ (C.image refl9).image (fun m => rot9 m 3) := by
      have hr : rot9 (refl9 (121 : Fin 512)) 3 = (48 : Fin 512) := by decide
      rw [← hr]
      exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hm0C)
    exact tightClique9_no_48 (tightClique9_rot9 (tightClique9_refl9 hTC) 3) himg

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1.H2 := by
  intro h1 h2 n N hn a hTB hNZ hWAR hWAL
  by_cases hn4 : n = 4
  · subst hn4
    have hle := tb_bound_n4 a hNZ hWAR hWAL
    norm_num
    omega
  · by_cases hn5 : n = 5
    · subst hn5
      have hle := tb_bound_n5 a hTB hNZ hWAR hWAL
      norm_num
      omega
    · by_cases hn6 : n = 6
      · subst hn6
        have hle := h1 a hTB hNZ hWAR hWAL
        norm_num
        omega
      · exact h2 (by omega) a hTB hNZ hWAR hWAL

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R1
