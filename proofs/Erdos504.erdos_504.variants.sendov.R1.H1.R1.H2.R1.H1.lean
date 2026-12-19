import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R1
import Mathlib

/-!
Exact `n = 6` (`M = 11`, `N <= 40`) discrete Triangle Betweenness bound `(TB)+(NZ)+(WA)`:
1. Construct the antipodal island-free `bstar` encoding `code : Fin N -> Fin 2048` into `G_11`
   (198 valid vertices, decomposing in the complement into three components `Comp0` of size 22,
   `Comp1` of size 154, and `Comp2` of size 22).
2. Pure `(NZ)+(WA)` independent-set double counting on the seven `D_22` orbits of maximal
   independent sets yields `|C0| <= 11`, `|C2| <= 3`, and `|C1| <= 27`, so `N <= 41` immediately,
   with equality forcing `|C1| = 27` and one of four tight slack profiles on `(S1, S2, S3, S4, S5)`.
3. After `D_22` normalization, a compact kernel-verified unit-propagation/branching certificate
   refutes two slack profiles outright and forces every `27`-clique in the remaining two profiles
   to contain a rotation of the universal `5`-vertex core `[207, 227, 387, 911, 999]`.
4. All `22` rotations of that `5`-vertex core violate Triangle Betweenness `(TB)` via a forced
   `5`-vertex linear order `v1 < v4 < v2 < v3 < v0` whose choices for `a v4 v3` break `(TB)`
   on `(v1, v4, v3)` or `(v4, v3, v0)`.

-- Credit: @dynamicwebpaige
-/

namespace OMA.SendovN6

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

section GraphG11

private def bit11 (m : Fin 2048) (t : ℕ) : Bool :=
  let r := t % 22
  if r < 11 then m.val.testBit r else !(m.val.testBit (r - 11))

private lemma bit11_mod (m : Fin 2048) (t : ℕ) : bit11 m (t % 22) = bit11 m t := by
  simp [bit11]

private lemma bit11_antipodal (m : Fin 2048) (t : ℕ) : bit11 m (t + 11) = !(bit11 m t) := by
  unfold bit11
  dsimp only
  by_cases h : t % 22 < 11
  · have hm : (t + 11) % 22 = t % 22 + 11 := by omega
    rw [hm, if_pos h, if_neg (by omega), show t % 22 + 11 - 11 = t % 22 by omega]
  · have hm : (t + 11) % 22 = t % 22 - 11 := by omega
    rw [hm, if_neg h, if_pos (by omega), Bool.not_not]

private def word33 (m : ℕ) : ℕ :=
  m ||| ((m ^^^ 2047) <<< 11) ||| (m <<< 22)

private lemma testBit_2047 (i : ℕ) (hi : i < 11) : (2047 : ℕ).testBit i = true := by
  have : ∀ k : Fin 11, (2047 : ℕ).testBit k.val = true := by decide
  exact this ⟨i, hi⟩

private lemma testBit_2047_ge (i : ℕ) (hi : 11 ≤ i) : (2047 : ℕ).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact lt_of_lt_of_le (by decide : 2047 < 2 ^ 11) (Nat.pow_le_pow_right (by omega) hi)

private lemma testBit_4095 (i : ℕ) (hi : i < 12) : (4095 : ℕ).testBit i = true := by
  have : ∀ k : Fin 12, (4095 : ℕ).testBit k.val = true := by decide
  exact this ⟨i, hi⟩

private lemma testBit_4095_ge (i : ℕ) (hi : 12 ≤ i) : (4095 : ℕ).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact lt_of_lt_of_le (by decide : 4095 < 2 ^ 12) (Nat.pow_le_pow_right (by omega) hi)

private lemma testBit_fin2048_ge (m : Fin 2048) (i : ℕ) (hi : 11 ≤ i) : m.val.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact lt_of_lt_of_le m.isLt (le_trans (by decide : 2048 ≤ 2 ^ 11) (Nat.pow_le_pow_right (by omega) hi))

private lemma word33_testBit (m : Fin 2048) (t : ℕ) (ht : t < 33) :
    (word33 m.val).testBit t = bit11 m t := by
  unfold word33 bit11
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_xor]
  by_cases h11 : t < 11
  · have hge1 : ¬ (11 ≤ t) := by omega
    have hge2 : ¬ (22 ≤ t) := by omega
    simp [h11, hge1, hge2, Nat.mod_eq_of_lt (show t < 22 by omega)]
  · by_cases h22 : t < 22
    · have hge1 : 11 ≤ t := by omega
      have hge2 : ¬ (22 ≤ t) := by omega
      have hlt : t - 11 < 11 := by omega
      simp [h11, hge1, hge2, testBit_fin2048_ge m t hge1, testBit_2047 (t - 11) hlt,
        Nat.mod_eq_of_lt h22]
    · have hge1 : 11 ≤ t := by omega
      have hge2 : 22 ≤ t := by omega
      have hge3 : 11 ≤ t - 11 := by omega
      have hmod : t % 22 = t - 22 := by omega
      simp [hge1, hge2, testBit_fin2048_ge m t hge1, testBit_fin2048_ge m (t - 11) hge3,
        testBit_2047_ge (t - 11) hge3, hmod, show t - 22 < 11 by omega]

private def valid11 (m : ℕ) : Bool :=
  let w := word33 m
  let d1 := w ^^^ (w >>> 1)
  let d2 := (w >>> 1) ^^^ (w >>> 2)
  ((d1 &&& d2) &&& 4194303) == 0

private lemma valid11_iff (m : Fin 2048) :
    valid11 m.val = true ↔
      ∀ t : Fin 22, bit11 m t.val ≠ bit11 m (t.val + 1) → bit11 m (t.val + 1) = bit11 m (t.val + 2) := by
  unfold valid11
  simp only [beq_iff_eq]
  constructor
  · intro h t hne
    have ht : (((word33 m.val ^^^ (word33 m.val >>> 1)) &&&
        ((word33 m.val >>> 1) ^^^ (word33 m.val >>> 2))) &&& 4194303).testBit t.val = false := by
      rw [h]; simp
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight] at ht
    have h4 : (4194303 : ℕ).testBit t.val = true := by
      have : ∀ k : Fin 22, (4194303 : ℕ).testBit k.val = true := by decide
      exact this t
    rw [h4, word33_testBit m t.val (by omega),
      show 1 + t.val = t.val + 1 by omega, word33_testBit m (t.val + 1) (by omega),
      show 2 + t.val = t.val + 2 by omega, word33_testBit m (t.val + 2) (by omega)] at ht
    cases hb0 : bit11 m t.val <;> cases hb1 : bit11 m (t.val + 1) <;> cases hb2 : bit11 m (t.val + 2) <;>
      simp_all
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight]
    by_cases hi : i < 22
    · rw [word33_testBit m i (by omega),
        show 1 + i = i + 1 by omega, word33_testBit m (i + 1) (by omega),
        show 2 + i = i + 2 by omega, word33_testBit m (i + 2) (by omega)]
      have ht := h ⟨i, hi⟩
      cases hb0 : bit11 m i <;> cases hb1 : bit11 m (i + 1) <;> cases hb2 : bit11 m (i + 2) <;>
        simp_all
    · have h4 : (4194303 : ℕ).testBit i = false := by
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le (by decide : 4194303 < 2 ^ 22) (Nat.pow_le_pow_right (by omega) (by omega))
      simp [h4]

private def ext12 (m : Fin 2048) : ℕ :=
  m.val ||| ((if m.val.testBit 0 then 0 else 1) <<< 11)

private def ones11 (m : Fin 2048) : ℕ :=
  (ext12 m) &&& ((ext12 m) >>> 1)

private def zeros11 (m : Fin 2048) : ℕ :=
  ((ext12 m) ^^^ 4095) &&& (((ext12 m) ^^^ 4095) >>> 1)

private def compat11 (m₁ m₂ : Fin 2048) : Bool :=
  ((ones11 m₁ &&& zeros11 m₂) ||| (zeros11 m₁ &&& ones11 m₂)) != 0

private lemma ext12_testBit (m : Fin 2048) (t : ℕ) (ht : t < 12) :
    (ext12 m).testBit t = bit11 m t := by
  unfold ext12 bit11
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h11 : t < 11
  · simp [h11, show ¬ (11 ≤ t) by omega, Nat.mod_eq_of_lt (show t < 22 by omega)]
  · have ht11 : t = 11 := by omega
    subst ht11
    simp only [Nat.mod_eq_of_lt (by omega : 11 < 22), show ¬ (11 < 11) by omega, ↓reduceIte,
      Nat.sub_self, testBit_fin2048_ge m 11 (le_refl 11), Bool.false_or, le_refl,
      decide_true, Bool.true_and]
    cases m.val.testBit 0 <;> decide

private lemma ext12_testBit_ge (m : Fin 2048) (t : ℕ) (ht : 12 ≤ t) :
    (ext12 m).testBit t = false := by
  unfold ext12
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_fin2048_ge m t (by omega), Bool.false_or]
  split_ifs
  · simp
  · have h1 : (1 : ℕ).testBit (t - 11) = false := by
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
    simp [h1]

private lemma ones11_testBit (m : Fin 2048) (r : ℕ) :
    (ones11 m).testBit r = if r < 11 then bit11 m r && bit11 m (r + 1) else false := by
  unfold ones11
  simp only [Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hr : r < 11
  · rw [if_pos hr, ext12_testBit m r (by omega), show 1 + r = r + 1 by omega,
      ext12_testBit m (r + 1) (by omega)]
  · rw [if_neg hr, show 1 + r = r + 1 by omega, ext12_testBit_ge m (r + 1) (by omega), Bool.and_false]

private lemma zeros11_testBit (m : Fin 2048) (r : ℕ) :
    (zeros11 m).testBit r = if r < 11 then !(bit11 m r) && !(bit11 m (r + 1)) else false := by
  unfold zeros11
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor]
  by_cases hr : r < 11
  · rw [if_pos hr, ext12_testBit m r (by omega), testBit_4095 r (by omega),
      show 1 + r = r + 1 by omega, ext12_testBit m (r + 1) (by omega),
      testBit_4095 (r + 1) (by omega)]
    cases bit11 m r <;> cases bit11 m (r + 1) <;> rfl
  · rw [if_neg hr, show 1 + r = r + 1 by omega, ext12_testBit_ge m (r + 1) (by omega),
      testBit_4095_ge (r + 1) (by omega)]
    simp

private lemma compat11_iff (m₁ m₂ : Fin 2048) :
    compat11 m₁ m₂ = true ↔
      ∃ r : Fin 11, bit11 m₁ r.val = bit11 m₁ (r.val + 1) ∧
        bit11 m₂ r.val = bit11 m₂ (r.val + 1) ∧ bit11 m₁ r.val ≠ bit11 m₂ r.val := by
  unfold compat11
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hne
    by_contra hno
    push Not at hno
    apply hne
    apply Nat.eq_of_testBit_eq
    intro r
    simp only [Nat.zero_testBit, Nat.testBit_or, Nat.testBit_and, ones11_testBit, zeros11_testBit]
    by_cases hr : r < 11
    · rw [if_pos hr]
      have hr' := hno ⟨r, hr⟩
      cases hb1 : bit11 m₁ r <;> cases hb2 : bit11 m₁ (r + 1) <;>
        cases hc1 : bit11 m₂ r <;> cases hc2 : bit11 m₂ (r + 1) <;> simp_all
    · simp [hr]
  · rintro ⟨r, h1, h2, h3⟩ heq
    have hbit := congrArg (fun n => n.testBit r.val) heq
    simp only [Nat.zero_testBit, Nat.testBit_or, Nat.testBit_and, ones11_testBit, zeros11_testBit,
      r.isLt, ↓reduceIte] at hbit
    cases hb1 : bit11 m₁ r.val <;> cases hb2 : bit11 m₁ (r.val + 1) <;>
      cases hc1 : bit11 m₂ r.val <;> cases hc2 : bit11 m₂ (r.val + 1) <;> simp_all

private lemma compat11_self (m : Fin 2048) : compat11 m m = false := by
  rw [Bool.eq_false_iff, ne_eq, compat11_iff]
  rintro ⟨r, _, _, hne⟩
  exact hne rfl

private lemma compat11_iff_22 (m₁ m₂ : Fin 2048) :
    compat11 m₁ m₂ = true ↔
      ∃ r : Fin 22, bit11 m₁ r.val = bit11 m₁ (r.val + 1) ∧
        bit11 m₂ r.val = bit11 m₂ (r.val + 1) ∧ bit11 m₁ r.val ≠ bit11 m₂ r.val := by
  rw [compat11_iff]
  constructor
  · rintro ⟨r, h1, h2, h3⟩; exact ⟨⟨r.val, by omega⟩, h1, h2, h3⟩
  · rintro ⟨r, h1, h2, h3⟩
    by_cases hr : r.val < 11
    · exact ⟨⟨r.val, hr⟩, h1, h2, h3⟩
    · refine ⟨⟨r.val - 11, by omega⟩, ?_, ?_, ?_⟩
      · have ha := bit11_antipodal m₁ (r.val - 11)
        have hb := bit11_antipodal m₁ (r.val - 11 + 1)
        rw [show r.val - 11 + 11 = r.val by omega] at ha
        rw [show r.val - 11 + 1 + 11 = r.val + 1 by omega] at hb
        have h1' : (!bit11 m₁ (r.val - 11)) = (!bit11 m₁ (r.val - 11 + 1)) := by rw [← ha, ← hb, h1]
        simpa using congrArg (!·) h1'
      · have ha := bit11_antipodal m₂ (r.val - 11)
        have hb := bit11_antipodal m₂ (r.val - 11 + 1)
        rw [show r.val - 11 + 11 = r.val by omega] at ha
        rw [show r.val - 11 + 1 + 11 = r.val + 1 by omega] at hb
        have h2' : (!bit11 m₂ (r.val - 11)) = (!bit11 m₂ (r.val - 11 + 1)) := by rw [← ha, ← hb, h2]
        simpa using congrArg (!·) h2'
      · have ha := bit11_antipodal m₁ (r.val - 11)
        have hb := bit11_antipodal m₂ (r.val - 11)
        rw [show r.val - 11 + 11 = r.val by omega] at ha hb
        intro heq
        exact h3 (by rw [ha, hb, heq])

/- ### Dihedral symmetries `rot11` and `refl11` -/

private def rot11_1 (m : Fin 2048) : Fin 2048 :=
  ⟨m.val / 2 + if m.val % 2 = 0 then 1024 else 0, by split_ifs <;> omega⟩

private def rot11 (m : Fin 2048) (k : ℕ) : Fin 2048 :=
  rot11_1^[k] m

private def refl11 (m : Fin 2048) : Fin 2048 :=
  ⟨encodeBits 11 (fun t => if t = 0 then m.val.testBit 0 else !(m.val.testBit (11 - t))),
    encodeBits_lt 11 _⟩

private lemma testBit_rot11_1 (m : Fin 2048) (i : ℕ) (hi : i < 11) :
    (rot11_1 m).val.testBit i = if i < 10 then m.val.testBit (i + 1) else !(m.val.testBit 0) := by
  unfold rot11_1
  dsimp only
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hi10 : i < 10
  · rw [if_pos hi10, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (m.val / 2 + if m.val % 2 = 0 then 1024 else 0) / 2 ^ i % 2 = m.val / 2 ^ (i + 1) % 2 := by
      have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
      rw [hpow, ← Nat.div_div_eq_div_mul]
      split_ifs
      · have h1024 : 1024 = (2 * 2 ^ (9 - i)) * 2 ^ i := by
          have h10 : 2 ^ 10 = 2 * 2 ^ (9 - i) * 2 ^ i := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : i ≤ 9), ← pow_succ']
          exact (show 1024 = 2 ^ 10 by decide).trans h10
        rw [h1024, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.add_mul_mod_self_left]
      · simp
    rw [hdiv]
  · have hi_eq : i = 10 := by omega
    subst hi_eq
    rw [if_neg hi10, Nat.testBit_eq_decide_div_mod_eq]
    have hq : m.val / 2 / 1024 = 0 := Nat.div_eq_of_lt (by omega)
    split_ifs with hmod
    · simp [hq, hmod]
    · simp [hq, show m.val % 2 = 1 by omega]

private lemma bit11_rot11_1 (m : Fin 2048) (t : Fin 22) :
    bit11 (rot11_1 m) t.val = bit11 m (t.val + 1) := by
  unfold bit11
  dsimp only
  rw [Nat.mod_eq_of_lt t.isLt]
  by_cases h10 : t.val < 10
  · rw [if_pos (by omega), testBit_rot11_1 m t.val (by omega), if_pos h10,
        Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  · by_cases h10eq : t.val = 10
    · rw [h10eq]
      simp [testBit_rot11_1]
    · by_cases h21 : t.val < 21
      · rw [if_neg (by omega), testBit_rot11_1 m (t.val - 11) (by omega), if_pos (by omega),
            Nat.mod_eq_of_lt (by omega), if_neg (by omega),
            show t.val - 11 + 1 = t.val + 1 - 11 by omega]
      · have h21eq : t.val = 21 := by omega
        rw [h21eq]
        simp [testBit_rot11_1]

private lemma bit11_rot11_1_nat (m : Fin 2048) (t : ℕ) :
    bit11 (rot11_1 m) t = bit11 m (t + 1) := by
  rw [← bit11_mod (rot11_1 m) t, bit11_rot11_1 m ⟨t % 22, Nat.mod_lt t (by omega)⟩]
  have hm : (t % 22 + 1) % 22 = (t + 1) % 22 := by omega
  rw [← bit11_mod m (t % 22 + 1), hm, bit11_mod]

private lemma bit11_rot11 (m : Fin 2048) (k t : ℕ) :
    bit11 (rot11 m k) t = bit11 m (t + k) := by
  induction k generalizing m with
  | zero => simp [rot11]
  | succ k ih =>
    unfold rot11 at ih ⊢
    rw [Function.iterate_succ_apply, ih, bit11_rot11_1_nat]
    congr 1

private lemma bit11_refl11 (m : Fin 2048) (t : Fin 22) :
    bit11 (refl11 m) t.val = bit11 m ((22 - t.val) % 22) := by
  unfold bit11 refl11
  dsimp only
  rw [Nat.mod_eq_of_lt t.isLt, Nat.mod_mod]
  by_cases h0 : t.val = 0
  · rw [h0, if_pos (by omega), testBit_encodeBits 11 _ 0 (by omega)]
    simp
  · by_cases h11 : t.val < 11
    · rw [if_pos h11, testBit_encodeBits 11 _ t.val h11, if_neg h0]
      have hm : (22 - t.val) % 22 = 22 - t.val := Nat.mod_eq_of_lt (by omega)
      rw [hm, if_neg (by omega), show 22 - t.val - 11 = 11 - t.val by omega]
    · rw [if_neg h11, testBit_encodeBits 11 _ (t.val - 11) (by omega)]
      by_cases h11eq : t.val = 11
      · rw [h11eq]
        simp
      · rw [if_neg (by omega)]
        have hm : (22 - t.val) % 22 = 22 - t.val := Nat.mod_eq_of_lt (by omega)
        rw [hm, if_pos (by omega), Bool.not_not, show 11 - (t.val - 11) = 22 - t.val by omega]

private lemma bit11_refl11_nat (m : Fin 2048) (t : ℕ) :
    bit11 (refl11 m) t = bit11 m (22 - t % 22) := by
  rw [← bit11_mod (refl11 m) t, bit11_refl11 m ⟨t % 22, Nat.mod_lt t (by omega)⟩, bit11_mod]

private lemma fin2048_eq_of_bit11 {a b : Fin 2048}
    (h : ∀ t : Fin 11, bit11 a t.val = bit11 b t.val) : a = b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 11
  · have h1 := h ⟨i, hi⟩
    simpa [bit11, Nat.mod_eq_of_lt (show i < 22 by omega), hi] using h1
  · rw [testBit_fin2048_ge a i (by omega), testBit_fin2048_ge b i (by omega)]

private lemma rot11_1_inj : Function.Injective rot11_1 := by
  intro a b h
  apply fin2048_eq_of_bit11
  intro t
  have h1 := congrArg (fun x => bit11 x ((t.val + 21) % 22)) h
  rw [bit11_rot11_1_nat, bit11_rot11_1_nat] at h1
  have hm : ((t.val + 21) % 22 + 1) % 22 = t.val := by omega
  rw [← bit11_mod a, hm, ← bit11_mod b, hm] at h1
  exact h1

private lemma rot11_inj (k : ℕ) : Function.Injective (fun m => rot11 m k) := by
  unfold rot11
  exact rot11_1_inj.iterate k

private lemma rot11_add (m : Fin 2048) (k l : ℕ) : rot11 (rot11 m k) l = rot11 m (k + l) := by
  apply fin2048_eq_of_bit11
  intro t
  rw [bit11_rot11, bit11_rot11, bit11_rot11]
  congr 1; omega

private lemma rot11_22 (m : Fin 2048) : rot11 m 22 = m := by
  apply fin2048_eq_of_bit11
  intro t
  rw [bit11_rot11, ← bit11_mod m (t.val + 22), ← bit11_mod m t.val]
  congr 1; omega

private lemma rot11_mod (m : Fin 2048) (k : ℕ) : rot11 m (k % 22) = rot11 m k := by
  apply fin2048_eq_of_bit11
  intro t
  rw [bit11_rot11, bit11_rot11, ← bit11_mod m (t.val + k % 22), ← bit11_mod m (t.val + k)]
  congr 1; omega

private lemma refl11_invol (m : Fin 2048) : refl11 (refl11 m) = m := by
  apply fin2048_eq_of_bit11
  intro t
  rw [bit11_refl11_nat, bit11_refl11_nat, ← bit11_mod m (22 - _), ← bit11_mod m t.val]
  congr 1; omega

private lemma refl11_inj : Function.Injective refl11 :=
  Function.LeftInverse.injective refl11_invol

private lemma valid11_rot11 (m : Fin 2048) (k : ℕ) (hm : valid11 m.val = true) :
    valid11 (rot11 m k).val = true := by
  rw [valid11_iff] at hm ⊢
  intro t ht
  rw [bit11_rot11, bit11_rot11] at ht ⊢
  have h1 := hm ⟨(t.val + k) % 22, Nat.mod_lt _ (by omega)⟩
  have he1 : ((t.val + k) % 22 + 1) % 22 = (t.val + 1 + k) % 22 := by omega
  have he2 : ((t.val + k) % 22 + 2) % 22 = (t.val + 2 + k) % 22 := by omega
  rw [bit11_mod, ← bit11_mod m (_ + 1), he1, bit11_mod, ← bit11_mod m (_ + 2), he2, bit11_mod] at h1
  exact h1 ht

private lemma valid11_refl11 (m : Fin 2048) (hm : valid11 m.val = true) :
    valid11 (refl11 m).val = true := by
  rw [valid11_iff] at hm ⊢
  intro t ht
  simp only [bit11_refl11_nat] at ht ⊢
  let u : Fin 22 := ⟨(22 - (t.val + 2) % 22) % 22, Nat.mod_lt _ (by omega)⟩
  have h1 := hm u
  have hu0 : u.val % 22 = (22 - (t.val + 2) % 22) % 22 := by dsimp [u]; omega
  have hu1 : (u.val + 1) % 22 = (22 - (t.val + 1) % 22) % 22 := by dsimp [u]; omega
  have hu2 : (u.val + 2) % 22 = (22 - t.val % 22) % 22 := by dsimp [u]; omega
  rw [← bit11_mod m u.val, hu0, bit11_mod, ← bit11_mod m (u.val + 1), hu1, bit11_mod,
      ← bit11_mod m (u.val + 2), hu2, bit11_mod] at h1
  by_contra hne
  exact ht (h1 (Ne.symm hne)).symm

private lemma compat11_rot11 (m₁ m₂ : Fin 2048) (k : ℕ) (h : compat11 m₁ m₂ = true) :
    compat11 (rot11 m₁ k) (rot11 m₂ k) = true := by
  rw [compat11_iff_22] at h ⊢
  rcases h with ⟨r, h1, h2, h3⟩
  let r' : Fin 22 := ⟨(r.val + 22 - k % 22) % 22, Nat.mod_lt _ (by omega)⟩
  refine ⟨r', ?_, ?_, ?_⟩
  · rw [bit11_rot11, bit11_rot11]
    have ha : (r'.val + k) % 22 = r.val % 22 := by dsimp [r']; omega
    have hb : (r'.val + 1 + k) % 22 = (r.val + 1) % 22 := by dsimp [r']; omega
    rw [← bit11_mod m₁ (r'.val + k), ha, bit11_mod, ← bit11_mod m₁ (r'.val + 1 + k), hb, bit11_mod]
    exact h1
  · rw [bit11_rot11, bit11_rot11]
    have ha : (r'.val + k) % 22 = r.val % 22 := by dsimp [r']; omega
    have hb : (r'.val + 1 + k) % 22 = (r.val + 1) % 22 := by dsimp [r']; omega
    rw [← bit11_mod m₂ (r'.val + k), ha, bit11_mod, ← bit11_mod m₂ (r'.val + 1 + k), hb, bit11_mod]
    exact h2
  · rw [bit11_rot11, bit11_rot11]
    have ha : (r'.val + k) % 22 = r.val % 22 := by dsimp [r']; omega
    rw [← bit11_mod m₁ (r'.val + k), ha, bit11_mod, ← bit11_mod m₂ (r'.val + k), ha, bit11_mod]
    exact h3

private lemma compat11_refl11 (m₁ m₂ : Fin 2048) (h : compat11 m₁ m₂ = true) :
    compat11 (refl11 m₁) (refl11 m₂) = true := by
  rw [compat11_iff_22] at h ⊢
  rcases h with ⟨r, h1, h2, h3⟩
  let r' : Fin 22 := ⟨(21 - r.val) % 22, Nat.mod_lt _ (by omega)⟩
  refine ⟨r', ?_, ?_, ?_⟩
  · rw [bit11_refl11_nat, bit11_refl11_nat]
    have ha : (22 - r'.val % 22) % 22 = (r.val + 1) % 22 := by dsimp [r']; omega
    have hb : (22 - (r'.val + 1) % 22) % 22 = r.val % 22 := by dsimp [r']; omega
    rw [← bit11_mod m₁ (22 - _), ha, bit11_mod, ← bit11_mod m₁ (22 - _), hb, bit11_mod]
    exact h1.symm
  · rw [bit11_refl11_nat, bit11_refl11_nat]
    have ha : (22 - r'.val % 22) % 22 = (r.val + 1) % 22 := by dsimp [r']; omega
    have hb : (22 - (r'.val + 1) % 22) % 22 = r.val % 22 := by dsimp [r']; omega
    rw [← bit11_mod m₂ (22 - _), ha, bit11_mod, ← bit11_mod m₂ (22 - _), hb, bit11_mod]
    exact h2.symm
  · rw [bit11_refl11_nat, bit11_refl11_nat]
    have ha : (22 - r'.val % 22) % 22 = (r.val + 1) % 22 := by dsimp [r']; omega
    rw [← bit11_mod m₁ (22 - _), ha, bit11_mod, ← bit11_mod m₂ (22 - _), ha, bit11_mod, ← h1, ← h2]
    exact h3

/- ### Seven independent-set families of `G_11` and double counting -/

private def matchPat (w s mask pat : ℕ) : Bool :=
  ((w >>> s) &&& mask) == pat

private lemma matchPat_iff (m : Fin 2048) (s : Fin 22) (mask pat : ℕ)
    (hmask : mask < 2048) (hpat : pat < 2048) (hsub : pat &&& mask = pat) :
    matchPat (word33 m.val) s.val mask pat = true ↔
      ∀ d : Fin 11, mask.testBit d.val = true → bit11 m (s.val + d.val) = pat.testBit d.val := by
  unfold matchPat
  simp only [beq_iff_eq]
  constructor
  · intro h d hd
    have hbit := congrArg (fun n => n.testBit d.val) h
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, hd, Bool.and_true] at hbit
    rwa [word33_testBit m (s.val + d.val) (by omega)] at hbit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hi : i < 11
    · cases hm : mask.testBit i
      · simp only [Bool.and_false]
        have hp := congrArg (fun n => n.testBit i) hsub
        simp [Nat.testBit_and, hm] at hp
        exact hp.symm
      · simp only [Bool.and_true]
        rw [word33_testBit m (s.val + i) (by omega)]
        exact h ⟨i, hi⟩ hm
    · have hpm : mask.testBit i = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hmask (le_trans (by decide : 2048 ≤ 2 ^ 11) (Nat.pow_le_pow_right (by omega) (by omega))))
      have hpp : pat.testBit i = false := Nat.testBit_lt_two_pow
        (lt_of_lt_of_le hpat (le_trans (by decide : 2048 ≤ 2 ^ 11) (Nat.pow_le_pow_right (by omega) (by omega))))
      simp [hpm, hpp]

private lemma matchPat_rot11 (m : Fin 2048) (k : ℕ) (s : Fin 22) (mask pat : ℕ)
    (hmask : mask < 2048) (hpat : pat < 2048) (hsub : pat &&& mask = pat) :
    matchPat (word33 (rot11 m k).val) s.val mask pat =
      matchPat (word33 m.val) ((s.val + k) % 22) mask pat := by
  apply Bool.eq_iff_iff.mpr
  rw [matchPat_iff (rot11 m k) s mask pat hmask hpat hsub,
      matchPat_iff m ⟨(s.val + k) % 22, Nat.mod_lt _ (by omega)⟩ mask pat hmask hpat hsub]
  refine forall_congr' fun d => imp_congr_right fun _ => ?_
  rw [bit11_rot11, ← bit11_mod m (s.val + d.val + k), ← bit11_mod m ((s.val + k) % 22 + d.val)]
  have hm : (s.val + d.val + k) % 22 = ((s.val + k) % 22 + d.val) % 22 := by omega
  rw [hm]

private def is0_w (w s : ℕ) : Bool := matchPat w s 2046 0
private def is1_w (w s : ℕ) : Bool := matchPat w s 2026 8
private def is2_f (w s : ℕ) : Bool := matchPat w s 2006 16
private def is2_t (w s : ℕ) : Bool := matchPat w ((s + 12) % 22) 863 64
private def is3_w (w s : ℕ) : Bool := matchPat w s 1974 48
private def is4_f (w s : ℕ) : Bool := matchPat w s 1966 32
private def is4_t (w s : ℕ) : Bool := matchPat w ((s + 12) % 22) 943 32
private def is5_w (w s : ℕ) : Bool := matchPat w s 1902 96
private def is6_w (w s : ℕ) : Bool := matchPat w s 1706 136

private def is0_11 (m : Fin 2048) (s : Fin 22) : Bool := is0_w (word33 m.val) s.val
private def is1_11 (m : Fin 2048) (s : Fin 22) : Bool := is1_w (word33 m.val) s.val
private def is2_11 (m : Fin 2048) (sf : Fin 22 × Bool) : Bool :=
  if sf.2 = false then is2_f (word33 m.val) sf.1.val else is2_t (word33 m.val) sf.1.val
private def is3_11 (m : Fin 2048) (s : Fin 22) : Bool := is3_w (word33 m.val) s.val
private def is4_11 (m : Fin 2048) (sf : Fin 22 × Bool) : Bool :=
  if sf.2 = false then is4_f (word33 m.val) sf.1.val else is4_t (word33 m.val) sf.1.val
private def is5_11 (m : Fin 2048) (s : Fin 22) : Bool := is5_w (word33 m.val) s.val
private def is6_11 (m : Fin 2048) (s : Fin 22) : Bool := is6_w (word33 m.val) s.val

private lemma is0_11_rot11 (m : Fin 2048) (k : ℕ) (s : Fin 22) :
    is0_11 (rot11 m k) s = is0_11 m ⟨(s.val + k) % 22, Nat.mod_lt _ (by omega)⟩ :=
  matchPat_rot11 m k s 2046 0 (by decide) (by decide) (by decide)

private lemma is1_11_rot11 (m : Fin 2048) (k : ℕ) (s : Fin 22) :
    is1_11 (rot11 m k) s = is1_11 m ⟨(s.val + k) % 22, Nat.mod_lt _ (by omega)⟩ :=
  matchPat_rot11 m k s 2026 8 (by decide) (by decide) (by decide)

private lemma is2_11_rot11 (m : Fin 2048) (k : ℕ) (sf : Fin 22 × Bool) :
    is2_11 (rot11 m k) sf = is2_11 m (⟨(sf.1.val + k) % 22, Nat.mod_lt _ (by omega)⟩, sf.2) := by
  rcases sf with ⟨s, f⟩
  cases f
  · exact matchPat_rot11 m k s 2006 16 (by decide) (by decide) (by decide)
  · simp only [is2_11, is2_t, Bool.true_eq_false, ↓reduceIte]
    have h := matchPat_rot11 m k ⟨(s.val + 12) % 22, Nat.mod_lt _ (by omega)⟩ 863 64
      (by decide) (by decide) (by decide)
    convert h using 2
    dsimp only
    omega

private lemma is3_11_rot11 (m : Fin 2048) (k : ℕ) (s : Fin 22) :
    is3_11 (rot11 m k) s = is3_11 m ⟨(s.val + k) % 22, Nat.mod_lt _ (by omega)⟩ :=
  matchPat_rot11 m k s 1974 48 (by decide) (by decide) (by decide)

private lemma is4_11_rot11 (m : Fin 2048) (k : ℕ) (sf : Fin 22 × Bool) :
    is4_11 (rot11 m k) sf = is4_11 m (⟨(sf.1.val + k) % 22, Nat.mod_lt _ (by omega)⟩, sf.2) := by
  rcases sf with ⟨s, f⟩
  cases f
  · exact matchPat_rot11 m k s 1966 32 (by decide) (by decide) (by decide)
  · simp only [is4_11, is4_t, Bool.true_eq_false, ↓reduceIte]
    have h := matchPat_rot11 m k ⟨(s.val + 12) % 22, Nat.mod_lt _ (by omega)⟩ 943 32
      (by decide) (by decide) (by decide)
    convert h using 2
    dsimp only
    omega

private lemma is5_11_rot11 (m : Fin 2048) (k : ℕ) (s : Fin 22) :
    is5_11 (rot11 m k) s = is5_11 m ⟨(s.val + k) % 22, Nat.mod_lt _ (by omega)⟩ :=
  matchPat_rot11 m k s 1902 96 (by decide) (by decide) (by decide)

private lemma is6_11_rot11 (m : Fin 2048) (k : ℕ) (s : Fin 22) :
    is6_11 (rot11 m k) s = is6_11 m ⟨(s.val + k) % 22, Nat.mod_lt _ (by omega)⟩ :=
  matchPat_rot11 m k s 1706 136 (by decide) (by decide) (by decide)

private lemma is1_11_refl11 (m : Fin 2048) (s : Fin 22) :
    is1_11 (refl11 m) s = is1_11 m ⟨(7 + 22 - s.val) % 22, Nat.mod_lt _ (by omega)⟩ := by
  apply Bool.eq_iff_iff.mpr
  rw [is1_11, is1_w, matchPat_iff (refl11 m) s 2026 8 (by decide) (by decide) (by decide),
      is1_11, is1_w, matchPat_iff m ⟨(7 + 22 - s.val) % 22, Nat.mod_lt _ (by omega)⟩ 2026 8
        (by decide) (by decide) (by decide)]
  constructor
  · intro h d hd
    by_cases hd4 : d.val < 4
    · have h4 : (2026 : ℕ).testBit (4 - d.val) = true := by revert hd hd4; fin_cases d <;> decide
      have hp : (8 : ℕ).testBit (4 - d.val) = !((8 : ℕ).testBit d.val) := by
        revert hd hd4; fin_cases d <;> decide
      have h' := h ⟨4 - d.val, by omega⟩ h4
      dsimp only at h' ⊢
      have hm : (22 - (s.val + (4 - d.val)) % 22) % 22 = ((7 + 22 - s.val) % 22 + d.val + 11) % 22 := by omega
      rw [bit11_refl11_nat, hp, ← bit11_mod m (22 - _), hm, bit11_mod, bit11_antipodal] at h'
      simpa using congrArg (!·) h'
    · have hd5 : 5 ≤ d.val := by revert hd hd4; fin_cases d <;> decide
      have h15 : (2026 : ℕ).testBit (15 - d.val) = true := by revert hd hd4; fin_cases d <;> decide
      have hp : (8 : ℕ).testBit (15 - d.val) = (8 : ℕ).testBit d.val := by
        revert hd hd4; fin_cases d <;> decide
      have h' := h ⟨15 - d.val, by omega⟩ h15
      dsimp only at h' ⊢
      rw [bit11_refl11_nat, ← bit11_mod m (22 - _), hp] at h'
      have hm : (22 - (s.val + (15 - d.val)) % 22) % 22 = ((7 + 22 - s.val) % 22 + d.val) % 22 := by omega
      rwa [hm, bit11_mod] at h'
  · intro h d hd
    by_cases hd4 : d.val < 4
    · have h4 : (2026 : ℕ).testBit (4 - d.val) = true := by revert hd hd4; fin_cases d <;> decide
      have hp : (!((8 : ℕ).testBit (4 - d.val))) = (8 : ℕ).testBit d.val := by
        revert hd hd4; fin_cases d <;> decide
      have h' := h ⟨4 - d.val, by omega⟩ h4
      dsimp only at h' ⊢
      rw [bit11_refl11_nat, ← bit11_mod m (22 - _)]
      have hm : (22 - (s.val + d.val) % 22) % 22 = ((7 + 22 - s.val) % 22 + (4 - d.val) + 11) % 22 := by omega
      rw [hm, bit11_mod, bit11_antipodal, h', hp]
    · have hd5 : 5 ≤ d.val := by revert hd hd4; fin_cases d <;> decide
      have h15 : (2026 : ℕ).testBit (15 - d.val) = true := by revert hd hd4; fin_cases d <;> decide
      have hp : (8 : ℕ).testBit (15 - d.val) = (8 : ℕ).testBit d.val := by
        revert hd hd4; fin_cases d <;> decide
      have h' := h ⟨15 - d.val, by omega⟩ h15
      dsimp only at h' ⊢
      rw [bit11_refl11_nat, ← bit11_mod m (22 - _), ← hp]
      have hm : (22 - (s.val + d.val) % 22) % 22 = ((7 + 22 - s.val) % 22 + (15 - d.val)) % 22 := by omega
      rwa [hm, bit11_mod]

private lemma is2_11_refl11 (m : Fin 2048) (sf : Fin 22 × Bool) :
    is2_11 (refl11 m) sf = is2_11 m (⟨(22 - sf.1.val) % 22, Nat.mod_lt _ (by omega)⟩, !sf.2) := by
  rcases sf with ⟨s, f⟩
  apply Bool.eq_iff_iff.mpr
  cases f
  · simp only [is2_11, is2_f, is2_t, ↓reduceIte, Bool.not_false, Bool.true_eq_false]
    rw [matchPat_iff (refl11 m) s 2006 16 (by decide) (by decide) (by decide),
        matchPat_iff m ⟨((22 - s.val) % 22 + 12) % 22, Nat.mod_lt _ (by omega)⟩ 863 64
          (by decide) (by decide) (by decide)]
    constructor
    · intro h d hd
      have h10 := h ⟨10 - d.val, by omega⟩ (by revert hd; fin_cases d <;> decide)
      have hp : (16 : ℕ).testBit (10 - d.val) = (64 : ℕ).testBit d.val := by fin_cases d <;> decide
      rw [bit11_refl11_nat, ← bit11_mod m (22 - _), hp] at h10
      have hm : (22 - (s.val + (10 - d.val)) % 22) % 22 = (((22 - s.val) % 22 + 12) % 22 + d.val) % 22 := by omega
      rwa [hm, bit11_mod] at h10
    · intro h d hd
      have h10 := h ⟨10 - d.val, by omega⟩ (by revert hd; fin_cases d <;> decide)
      have hp : (64 : ℕ).testBit (10 - d.val) = (16 : ℕ).testBit d.val := by fin_cases d <;> decide
      rw [bit11_refl11_nat, ← bit11_mod m (22 - _), ← hp]
      have hm : (22 - (s.val + d.val) % 22) % 22 = (((22 - s.val) % 22 + 12) % 22 + (10 - d.val)) % 22 := by omega
      rwa [hm, bit11_mod]
  · simp only [is2_11, is2_f, is2_t, Bool.true_eq_false, ↓reduceIte, Bool.not_true]
    rw [matchPat_iff (refl11 m) ⟨(s.val + 12) % 22, Nat.mod_lt _ (by omega)⟩ 863 64
          (by decide) (by decide) (by decide),
        matchPat_iff m ⟨(22 - s.val) % 22, Nat.mod_lt _ (by omega)⟩ 2006 16
          (by decide) (by decide) (by decide)]
    constructor
    · intro h d hd
      have h10 := h ⟨10 - d.val, by omega⟩ (by revert hd; fin_cases d <;> decide)
      have hp : (64 : ℕ).testBit (10 - d.val) = (16 : ℕ).testBit d.val := by fin_cases d <;> decide
      rw [bit11_refl11_nat, ← bit11_mod m (22 - _), hp] at h10
      have hm : (22 - ((s.val + 12) % 22 + (10 - d.val)) % 22) % 22 = ((22 - s.val) % 22 + d.val) % 22 := by omega
      rwa [hm, bit11_mod] at h10
    · intro h d hd
      have h10 := h ⟨10 - d.val, by omega⟩ (by revert hd; fin_cases d <;> decide)
      have hp : (16 : ℕ).testBit (10 - d.val) = (64 : ℕ).testBit d.val := by fin_cases d <;> decide
      rw [bit11_refl11_nat, ← bit11_mod m (22 - _), ← hp]
      have hm : (22 - ((s.val + 12) % 22 + d.val) % 22) % 22 = ((22 - s.val) % 22 + (10 - d.val)) % 22 := by omega
      rwa [hm, bit11_mod]

private lemma is3_11_refl11 (m : Fin 2048) (s : Fin 22) :
    is3_11 (refl11 m) s = is3_11 m ⟨(5 + 22 - s.val) % 22, Nat.mod_lt _ (by omega)⟩ := by
  apply Bool.eq_iff_iff.mpr
  rw [is3_11, is3_w, matchPat_iff (refl11 m) s 1974 48 (by decide) (by decide) (by decide),
      is3_11, is3_w, matchPat_iff m ⟨(5 + 22 - s.val) % 22, Nat.mod_lt _ (by omega)⟩ 1974 48
        (by decide) (by decide) (by decide)]
  constructor
  · intro h d hd
    by_cases hd6 : d.val < 6
    · have h6 : (1974 : ℕ).testBit (6 - d.val) = true := by revert hd hd6; fin_cases d <;> decide
      have hp : (48 : ℕ).testBit (6 - d.val) = !((48 : ℕ).testBit d.val) := by
        revert hd hd6; fin_cases d <;> decide
      have h' := h ⟨6 - d.val, by omega⟩ h6
      dsimp only at h' ⊢
      have hm : (22 - (s.val + (6 - d.val)) % 22) % 22 = ((5 + 22 - s.val) % 22 + d.val + 11) % 22 := by omega
      rw [bit11_refl11_nat, hp, ← bit11_mod m (22 - _), hm, bit11_mod, bit11_antipodal] at h'
      simpa using congrArg (!·) h'
    · have hd7 : 7 ≤ d.val := by revert hd hd6; fin_cases d <;> decide
      have h17 : (1974 : ℕ).testBit (17 - d.val) = true := by revert hd hd6; fin_cases d <;> decide
      have hp : (48 : ℕ).testBit (17 - d.val) = (48 : ℕ).testBit d.val := by
        revert hd hd6; fin_cases d <;> decide
      have h' := h ⟨17 - d.val, by omega⟩ h17
      dsimp only at h' ⊢
      rw [bit11_refl11_nat, ← bit11_mod m (22 - _), hp] at h'
      have hm : (22 - (s.val + (17 - d.val)) % 22) % 22 = ((5 + 22 - s.val) % 22 + d.val) % 22 := by omega
      rwa [hm, bit11_mod] at h'
  · intro h d hd
    by_cases hd6 : d.val < 6
    · have h6 : (1974 : ℕ).testBit (6 - d.val) = true := by revert hd hd6; fin_cases d <;> decide
      have hp : (!((48 : ℕ).testBit (6 - d.val))) = (48 : ℕ).testBit d.val := by
        revert hd hd6; fin_cases d <;> decide
      have h' := h ⟨6 - d.val, by omega⟩ h6
      dsimp only at h' ⊢
      rw [bit11_refl11_nat, ← bit11_mod m (22 - _)]
      have hm : (22 - (s.val + d.val) % 22) % 22 = ((5 + 22 - s.val) % 22 + (6 - d.val) + 11) % 22 := by omega
      rw [hm, bit11_mod, bit11_antipodal, h', hp]
    · have hd7 : 7 ≤ d.val := by revert hd hd6; fin_cases d <;> decide
      have h17 : (1974 : ℕ).testBit (17 - d.val) = true := by revert hd hd6; fin_cases d <;> decide
      have hp : (48 : ℕ).testBit (17 - d.val) = (48 : ℕ).testBit d.val := by
        revert hd hd6; fin_cases d <;> decide
      have h' := h ⟨17 - d.val, by omega⟩ h17
      dsimp only at h' ⊢
      rw [bit11_refl11_nat, ← bit11_mod m (22 - _), ← hp]
      have hm : (22 - (s.val + d.val) % 22) % 22 = ((5 + 22 - s.val) % 22 + (17 - d.val)) % 22 := by omega
      rwa [hm, bit11_mod]

private lemma is4_11_refl11 (m : Fin 2048) (sf : Fin 22 × Bool) :
    is4_11 (refl11 m) sf = is4_11 m (⟨(22 - sf.1.val) % 22, Nat.mod_lt _ (by omega)⟩, !sf.2) := by
  rcases sf with ⟨s, f⟩
  apply Bool.eq_iff_iff.mpr
  cases f
  · simp only [is4_11, is4_f, is4_t, ↓reduceIte, Bool.not_false, Bool.true_eq_false]
    rw [matchPat_iff (refl11 m) s 1966 32 (by decide) (by decide) (by decide),
        matchPat_iff m ⟨((22 - s.val) % 22 + 12) % 22, Nat.mod_lt _ (by omega)⟩ 943 32
          (by decide) (by decide) (by decide)]
    constructor
    · intro h d hd
      have h10 := h ⟨10 - d.val, by omega⟩ (by revert hd; fin_cases d <;> decide)
      have hp : (32 : ℕ).testBit (10 - d.val) = (32 : ℕ).testBit d.val := by fin_cases d <;> decide
      rw [bit11_refl11_nat, ← bit11_mod m (22 - _), hp] at h10
      have hm : (22 - (s.val + (10 - d.val)) % 22) % 22 = (((22 - s.val) % 22 + 12) % 22 + d.val) % 22 := by omega
      rwa [hm, bit11_mod] at h10
    · intro h d hd
      have h10 := h ⟨10 - d.val, by omega⟩ (by revert hd; fin_cases d <;> decide)
      have hp : (32 : ℕ).testBit (10 - d.val) = (32 : ℕ).testBit d.val := by fin_cases d <;> decide
      rw [bit11_refl11_nat, ← bit11_mod m (22 - _), ← hp]
      have hm : (22 - (s.val + d.val) % 22) % 22 = (((22 - s.val) % 22 + 12) % 22 + (10 - d.val)) % 22 := by omega
      rwa [hm, bit11_mod]
  · simp only [is4_11, is4_f, is4_t, Bool.true_eq_false, ↓reduceIte, Bool.not_true]
    rw [matchPat_iff (refl11 m) ⟨(s.val + 12) % 22, Nat.mod_lt _ (by omega)⟩ 943 32
          (by decide) (by decide) (by decide),
        matchPat_iff m ⟨(22 - s.val) % 22, Nat.mod_lt _ (by omega)⟩ 1966 32
          (by decide) (by decide) (by decide)]
    constructor
    · intro h d hd
      have h10 := h ⟨10 - d.val, by omega⟩ (by revert hd; fin_cases d <;> decide)
      have hp : (32 : ℕ).testBit (10 - d.val) = (32 : ℕ).testBit d.val := by fin_cases d <;> decide
      rw [bit11_refl11_nat, ← bit11_mod m (22 - _), hp] at h10
      have hm : (22 - ((s.val + 12) % 22 + (10 - d.val)) % 22) % 22 = ((22 - s.val) % 22 + d.val) % 22 := by omega
      rwa [hm, bit11_mod] at h10
    · intro h d hd
      have h10 := h ⟨10 - d.val, by omega⟩ (by revert hd; fin_cases d <;> decide)
      have hp : (32 : ℕ).testBit (10 - d.val) = (32 : ℕ).testBit d.val := by fin_cases d <;> decide
      rw [bit11_refl11_nat, ← bit11_mod m (22 - _), ← hp]
      have hm : (22 - ((s.val + 12) % 22 + d.val) % 22) % 22 = ((22 - s.val) % 22 + (10 - d.val)) % 22 := by omega
      rwa [hm, bit11_mod]

private lemma is5_11_refl11 (m : Fin 2048) (s : Fin 22) :
    is5_11 (refl11 m) s = is5_11 m ⟨(11 + 22 - s.val) % 22, Nat.mod_lt _ (by omega)⟩ := by
  apply Bool.eq_iff_iff.mpr
  rw [is5_11, is5_w, matchPat_iff (refl11 m) s 1902 96 (by decide) (by decide) (by decide),
      is5_11, is5_w, matchPat_iff m ⟨(11 + 22 - s.val) % 22, Nat.mod_lt _ (by omega)⟩ 1902 96
        (by decide) (by decide) (by decide)]
  constructor
  · intro h d hd
    have hd1 : 1 ≤ d.val := by revert hd; fin_cases d <;> decide
    have h11b : (1902 : ℕ).testBit (11 - d.val) = true := by revert hd; fin_cases d <;> decide
    have h11 := h ⟨11 - d.val, by omega⟩ h11b
    dsimp only at h11 ⊢
    have hp : (96 : ℕ).testBit (11 - d.val) = (96 : ℕ).testBit d.val := by
      revert hd; fin_cases d <;> decide
    rw [bit11_refl11_nat, ← bit11_mod m (22 - _), hp] at h11
    have hm : (22 - (s.val + (11 - d.val)) % 22) % 22 = ((11 + 22 - s.val) % 22 + d.val) % 22 := by omega
    rwa [hm, bit11_mod] at h11
  · intro h d hd
    have hd1 : 1 ≤ d.val := by revert hd; fin_cases d <;> decide
    have h11b : (1902 : ℕ).testBit (11 - d.val) = true := by revert hd; fin_cases d <;> decide
    have h11 := h ⟨11 - d.val, by omega⟩ h11b
    dsimp only at h11 ⊢
    have hp : (96 : ℕ).testBit (11 - d.val) = (96 : ℕ).testBit d.val := by
      revert hd; fin_cases d <;> decide
    rw [bit11_refl11_nat, ← bit11_mod m (22 - _), ← hp]
    have hm : (22 - (s.val + d.val) % 22) % 22 = ((11 + 22 - s.val) % 22 + (11 - d.val)) % 22 := by omega
    rwa [hm, bit11_mod]

private def count22 (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => count22 P k + if P k then 1 else 0

private lemma sum_fin_eq_count22 (f : ℕ → Bool) (n : ℕ) :
    (∑ s : Fin n, if f s.val = true then 1 else 0) = count22 f n := by
  induction n with
  | zero => simp [count22]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, count22, ← ih]
    simp

private lemma card_filter_fin22 (P : Fin 22 → Bool) (f : ℕ → Bool) (hf : ∀ s : Fin 22, P s = f s.val) :
    (Finset.univ.filter (fun s : Fin 22 => P s = true)).card = count22 f 22 := by
  rw [Finset.card_filter]
  simp only [hf]
  exact sum_fin_eq_count22 f 22

private lemma card_filter_fin22_bool (P : Fin 22 × Bool → Bool) (ff ft : ℕ → Bool)
    (hf : ∀ s : Fin 22, P (s, false) = ff s.val) (ht : ∀ s : Fin 22, P (s, true) = ft s.val) :
    (Finset.univ.filter (fun sf : Fin 22 × Bool => P sf = true)).card =
      count22 ff 22 + count22 ft 22 := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hsplit : ∀ s : Fin 22,
      (∑ b : Bool, if P (s, b) = true then 1 else 0) =
        (if ff s.val = true then 1 else 0) + (if ft s.val = true then 1 else 0) := by
    intro s
    rw [Fintype.sum_bool, hf s, ht s, Nat.add_comm]
  simp only [hsplit, Finset.sum_add_distrib, sum_fin_eq_count22]

private def allRange (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, x => P x
  | d + 1, x => allRange P d x && allRange P d (x + 2 ^ d)

private lemma allRange_spec (P : ℕ → Bool) (d lo x : ℕ)
    (h : allRange P d lo = true) (hlo : lo ≤ x) (hhi : x < lo + 2 ^ d) : P x = true := by
  induction d generalizing lo with
  | zero =>
    have hx : x = lo := by simp at hhi; omega
    subst hx
    exact h
  | succ d ih =>
    simp only [allRange, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    by_cases hmid : x < lo + 2 ^ d
    · exact ih lo h.1 hlo hmid
    · exact ih (lo + 2 ^ d) h.2 (by omega) (by omega)

private def checkValid11 (x : ℕ) : Bool :=
  if !valid11 x then true
  else
    let w := word33 x
    let c0 := count22 (is0_w w) 22
    let c1 := count22 (is1_w w) 22
    let c2 := count22 (is2_f w) 22 + count22 (is2_t w) 22
    let c3 := count22 (is3_w w) 22
    let c4 := count22 (is4_f w) 22 + count22 (is4_t w) 22
    let c5 := count22 (is5_w w) 22
    let c6 := count22 (is6_w w) 22
    ((c0 == 2 && c1 == 0 && c2 == 0 && c3 == 0 && c4 == 0 && c5 == 0 && c6 == 0) ||
     (c6 == 6 && c0 == 0 && c1 == 0 && c2 == 0 && c3 == 0 && c4 == 0 && c5 == 0) ||
     (c0 == 0 && c6 == 0 && 2 * c1 + c3 + c4 == 4 && c1 + c2 + c4 + c5 == 4 + c3 &&
       c4 <= 2 * c5 + c3 && (2 * c5 + c3 - c4) % 4 == 0)) &&
    (!is0_w w 0 || ([0, 1] : List ℕ).elem x) &&
    (!is1_w w 0 || ([12, 24, 25, 28] : List ℕ).elem x) &&
    (!is2_f w 0 || ([24, 25, 48, 49, 56, 57] : List ℕ).elem x) &&
    (!is3_w w 0 || ([48, 49, 56, 57, 112, 113, 120, 121] : List ℕ).elem x) &&
    (!is4_f w 0 || ([48, 49, 96, 97, 112, 113] : List ℕ).elem x) &&
    (!is5_w w 0 || ([96, 97, 112, 113, 224, 225, 240, 241] : List ℕ).elem x) &&
    (!is6_w w 0 || ([204, 396, 408, 409, 412, 460] : List ℕ).elem x)

private lemma checkValid11_all : allRange checkValid11 11 0 = true := by
  decide

private lemma checkValid11_of_valid (m : Fin 2048) (_hm : valid11 m.val = true) :
    checkValid11 m.val = true :=
  allRange_spec checkValid11 11 0 m.val checkValid11_all (Nat.zero_le _) (by simp)

private lemma mem_fin2048_of_elem_nat (m : Fin 2048) (L : List (Fin 2048))
    (h : (L.map Fin.val).elem m.val = true) : m ∈ L := by
  rcases List.mem_map.mp (List.mem_of_elem_eq_true h) with ⟨x, hx, hxv⟩
  exact (Fin.ext hxv.symm) ▸ hx

private lemma is0_11_zero_mem (m : Fin 2048) (hv : valid11 m.val = true) (h : is0_11 m 0 = true) :
    m ∈ ([0, 1] : List (Fin 2048)) := by
  have hc := checkValid11_of_valid m hv
  unfold checkValid11 at hc
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hc
  rcases hc.1.1.1.1.1.1.2 with h0 | h1
  · exact absurd h (by simp [is0_11, h0])
  · exact mem_fin2048_of_elem_nat m [0, 1] h1

private lemma is1_11_zero_mem (m : Fin 2048) (hv : valid11 m.val = true) (h : is1_11 m 0 = true) :
    m ∈ ([12, 24, 25, 28] : List (Fin 2048)) := by
  have hc := checkValid11_of_valid m hv
  unfold checkValid11 at hc
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hc
  rcases hc.1.1.1.1.1.2 with h0 | h1
  · exact absurd h (by simp [is1_11, h0])
  · exact mem_fin2048_of_elem_nat m [12, 24, 25, 28] h1

private lemma is2_11_zero_mem (m : Fin 2048) (hv : valid11 m.val = true) (h : is2_11 m (0, false) = true) :
    m ∈ ([24, 25, 48, 49, 56, 57] : List (Fin 2048)) := by
  have hc := checkValid11_of_valid m hv
  unfold checkValid11 at hc
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hc
  rcases hc.1.1.1.1.2 with h0 | h1
  · exact absurd h (by simp [is2_11, h0])
  · exact mem_fin2048_of_elem_nat m [24, 25, 48, 49, 56, 57] h1

private lemma is3_11_zero_mem (m : Fin 2048) (hv : valid11 m.val = true) (h : is3_11 m 0 = true) :
    m ∈ ([48, 49, 56, 57, 112, 113, 120, 121] : List (Fin 2048)) := by
  have hc := checkValid11_of_valid m hv
  unfold checkValid11 at hc
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hc
  rcases hc.1.1.1.2 with h0 | h1
  · exact absurd h (by simp [is3_11, h0])
  · exact mem_fin2048_of_elem_nat m [48, 49, 56, 57, 112, 113, 120, 121] h1

private lemma is4_11_zero_mem (m : Fin 2048) (hv : valid11 m.val = true) (h : is4_11 m (0, false) = true) :
    m ∈ ([48, 49, 96, 97, 112, 113] : List (Fin 2048)) := by
  have hc := checkValid11_of_valid m hv
  unfold checkValid11 at hc
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hc
  rcases hc.1.1.2 with h0 | h1
  · exact absurd h (by simp [is4_11, h0])
  · exact mem_fin2048_of_elem_nat m [48, 49, 96, 97, 112, 113] h1

private lemma is5_11_zero_mem (m : Fin 2048) (hv : valid11 m.val = true) (h : is5_11 m 0 = true) :
    m ∈ ([96, 97, 112, 113, 224, 225, 240, 241] : List (Fin 2048)) := by
  have hc := checkValid11_of_valid m hv
  unfold checkValid11 at hc
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hc
  rcases hc.1.2 with h0 | h1
  · exact absurd h (by simp [is5_11, h0])
  · exact mem_fin2048_of_elem_nat m [96, 97, 112, 113, 224, 225, 240, 241] h1

private lemma is6_11_zero_mem (m : Fin 2048) (hv : valid11 m.val = true) (h : is6_11 m 0 = true) :
    m ∈ ([204, 396, 408, 409, 412, 460] : List (Fin 2048)) := by
  have hc := checkValid11_of_valid m hv
  unfold checkValid11 at hc
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hc
  rcases hc.2 with h0 | h1
  · exact absurd h (by simp [is6_11, h0])
  · exact mem_fin2048_of_elem_nat m [204, 396, 408, 409, 412, 460] h1

private lemma indep_of_all (L : List (Fin 2048))
    (h : L.all (fun m₁ => L.all (fun m₂ => !compat11 m₁ m₂)) = true) :
    ∀ m₁ ∈ L, ∀ m₂ ∈ L, compat11 m₁ m₂ = false := by
  intro m₁ hm₁ m₂ hm₂
  simpa using List.all_eq_true.mp (List.all_eq_true.mp h m₁ hm₁) m₂ hm₂

private lemma fin22_mod_self (s : Fin 22) :
    (⟨s.val % 22, Nat.mod_lt _ (by omega)⟩ : Fin 22) = s :=
  Fin.ext (Nat.mod_eq_of_lt s.isLt)

private lemma is0_11_indep (s : Fin 22) (m₁ m₂ : Fin 2048)
    (hv1 : valid11 m₁.val = true) (hv2 : valid11 m₂.val = true)
    (h1 : is0_11 m₁ s = true) (h2 : is0_11 m₂ s = true) : compat11 m₁ m₂ = false := by
  have h0 : is0_11 (rot11 m₁ s.val) 0 = true := by rw [is0_11_rot11]; simpa [fin22_mod_self] using h1
  have h0' : is0_11 (rot11 m₂ s.val) 0 = true := by rw [is0_11_rot11]; simpa [fin22_mod_self] using h2
  have hm1 := is0_11_zero_mem _ (valid11_rot11 m₁ s.val hv1) h0
  have hm2 := is0_11_zero_mem _ (valid11_rot11 m₂ s.val hv2) h0'
  by_contra hne
  have hcr := compat11_rot11 m₁ m₂ s.val (Bool.eq_true_of_not_eq_false hne)
  have hind := indep_of_all [0, 1] (by decide) _ hm1 _ hm2
  rw [hcr] at hind; simp at hind

private lemma is1_11_indep (s : Fin 22) (m₁ m₂ : Fin 2048)
    (hv1 : valid11 m₁.val = true) (hv2 : valid11 m₂.val = true)
    (h1 : is1_11 m₁ s = true) (h2 : is1_11 m₂ s = true) : compat11 m₁ m₂ = false := by
  have h0 : is1_11 (rot11 m₁ s.val) 0 = true := by rw [is1_11_rot11]; simpa [fin22_mod_self] using h1
  have h0' : is1_11 (rot11 m₂ s.val) 0 = true := by rw [is1_11_rot11]; simpa [fin22_mod_self] using h2
  have hm1 := is1_11_zero_mem _ (valid11_rot11 m₁ s.val hv1) h0
  have hm2 := is1_11_zero_mem _ (valid11_rot11 m₂ s.val hv2) h0'
  by_contra hne
  have hcr := compat11_rot11 m₁ m₂ s.val (Bool.eq_true_of_not_eq_false hne)
  have hind := indep_of_all [12, 24, 25, 28] (by decide) _ hm1 _ hm2
  rw [hcr] at hind; simp at hind

private lemma is2_11_indep (sf : Fin 22 × Bool) (m₁ m₂ : Fin 2048)
    (hv1 : valid11 m₁.val = true) (hv2 : valid11 m₂.val = true)
    (h1 : is2_11 m₁ sf = true) (h2 : is2_11 m₂ sf = true) : compat11 m₁ m₂ = false := by
  rcases sf with ⟨s, f⟩
  by_contra hne
  have hc := Bool.eq_true_of_not_eq_false hne
  cases f
  · have h0 : is2_11 (rot11 m₁ s.val) (0, false) = true := by rw [is2_11_rot11]; simpa [fin22_mod_self] using h1
    have h0' : is2_11 (rot11 m₂ s.val) (0, false) = true := by rw [is2_11_rot11]; simpa [fin22_mod_self] using h2
    have hm1 := is2_11_zero_mem _ (valid11_rot11 m₁ s.val hv1) h0
    have hm2 := is2_11_zero_mem _ (valid11_rot11 m₂ s.val hv2) h0'
    have hcr := compat11_rot11 m₁ m₂ s.val hc
    have hind := indep_of_all [24, 25, 48, 49, 56, 57] (by decide) _ hm1 _ hm2
    rw [hcr] at hind; simp at hind
  · have h0 : is2_11 (refl11 (rot11 m₁ s.val)) (0, false) = true := by
      rw [is2_11_refl11, is2_11_rot11]; simpa [fin22_mod_self] using h1
    have h0' : is2_11 (refl11 (rot11 m₂ s.val)) (0, false) = true := by
      rw [is2_11_refl11, is2_11_rot11]; simpa [fin22_mod_self] using h2
    have hm1 := is2_11_zero_mem _ (valid11_refl11 _ (valid11_rot11 m₁ s.val hv1)) h0
    have hm2 := is2_11_zero_mem _ (valid11_refl11 _ (valid11_rot11 m₂ s.val hv2)) h0'
    have hcr := compat11_refl11 _ _ (compat11_rot11 m₁ m₂ s.val hc)
    have hind := indep_of_all [24, 25, 48, 49, 56, 57] (by decide) _ hm1 _ hm2
    rw [hcr] at hind; simp at hind

private lemma is3_11_indep (s : Fin 22) (m₁ m₂ : Fin 2048)
    (hv1 : valid11 m₁.val = true) (hv2 : valid11 m₂.val = true)
    (h1 : is3_11 m₁ s = true) (h2 : is3_11 m₂ s = true) : compat11 m₁ m₂ = false := by
  have h0 : is3_11 (rot11 m₁ s.val) 0 = true := by rw [is3_11_rot11]; simpa [fin22_mod_self] using h1
  have h0' : is3_11 (rot11 m₂ s.val) 0 = true := by rw [is3_11_rot11]; simpa [fin22_mod_self] using h2
  have hm1 := is3_11_zero_mem _ (valid11_rot11 m₁ s.val hv1) h0
  have hm2 := is3_11_zero_mem _ (valid11_rot11 m₂ s.val hv2) h0'
  by_contra hne
  have hcr := compat11_rot11 m₁ m₂ s.val (Bool.eq_true_of_not_eq_false hne)
  have hind := indep_of_all [48, 49, 56, 57, 112, 113, 120, 121] (by decide) _ hm1 _ hm2
  rw [hcr] at hind; simp at hind

private lemma is4_11_indep (sf : Fin 22 × Bool) (m₁ m₂ : Fin 2048)
    (hv1 : valid11 m₁.val = true) (hv2 : valid11 m₂.val = true)
    (h1 : is4_11 m₁ sf = true) (h2 : is4_11 m₂ sf = true) : compat11 m₁ m₂ = false := by
  rcases sf with ⟨s, f⟩
  by_contra hne
  have hc := Bool.eq_true_of_not_eq_false hne
  cases f
  · have h0 : is4_11 (rot11 m₁ s.val) (0, false) = true := by rw [is4_11_rot11]; simpa [fin22_mod_self] using h1
    have h0' : is4_11 (rot11 m₂ s.val) (0, false) = true := by rw [is4_11_rot11]; simpa [fin22_mod_self] using h2
    have hm1 := is4_11_zero_mem _ (valid11_rot11 m₁ s.val hv1) h0
    have hm2 := is4_11_zero_mem _ (valid11_rot11 m₂ s.val hv2) h0'
    have hcr := compat11_rot11 m₁ m₂ s.val hc
    have hind := indep_of_all [48, 49, 96, 97, 112, 113] (by decide) _ hm1 _ hm2
    rw [hcr] at hind; simp at hind
  · have h0 : is4_11 (refl11 (rot11 m₁ s.val)) (0, false) = true := by
      rw [is4_11_refl11, is4_11_rot11]; simpa [fin22_mod_self] using h1
    have h0' : is4_11 (refl11 (rot11 m₂ s.val)) (0, false) = true := by
      rw [is4_11_refl11, is4_11_rot11]; simpa [fin22_mod_self] using h2
    have hm1 := is4_11_zero_mem _ (valid11_refl11 _ (valid11_rot11 m₁ s.val hv1)) h0
    have hm2 := is4_11_zero_mem _ (valid11_refl11 _ (valid11_rot11 m₂ s.val hv2)) h0'
    have hcr := compat11_refl11 _ _ (compat11_rot11 m₁ m₂ s.val hc)
    have hind := indep_of_all [48, 49, 96, 97, 112, 113] (by decide) _ hm1 _ hm2
    rw [hcr] at hind; simp at hind

private lemma is5_11_indep (s : Fin 22) (m₁ m₂ : Fin 2048)
    (hv1 : valid11 m₁.val = true) (hv2 : valid11 m₂.val = true)
    (h1 : is5_11 m₁ s = true) (h2 : is5_11 m₂ s = true) : compat11 m₁ m₂ = false := by
  have h0 : is5_11 (rot11 m₁ s.val) 0 = true := by rw [is5_11_rot11]; simpa [fin22_mod_self] using h1
  have h0' : is5_11 (rot11 m₂ s.val) 0 = true := by rw [is5_11_rot11]; simpa [fin22_mod_self] using h2
  have hm1 := is5_11_zero_mem _ (valid11_rot11 m₁ s.val hv1) h0
  have hm2 := is5_11_zero_mem _ (valid11_rot11 m₂ s.val hv2) h0'
  by_contra hne
  have hcr := compat11_rot11 m₁ m₂ s.val (Bool.eq_true_of_not_eq_false hne)
  have hind := indep_of_all [96, 97, 112, 113, 224, 225, 240, 241] (by decide) _ hm1 _ hm2
  rw [hcr] at hind; simp at hind

private lemma is6_11_indep (s : Fin 22) (m₁ m₂ : Fin 2048)
    (hv1 : valid11 m₁.val = true) (hv2 : valid11 m₂.val = true)
    (h1 : is6_11 m₁ s = true) (h2 : is6_11 m₂ s = true) : compat11 m₁ m₂ = false := by
  have h0 : is6_11 (rot11 m₁ s.val) 0 = true := by rw [is6_11_rot11]; simpa [fin22_mod_self] using h1
  have h0' : is6_11 (rot11 m₂ s.val) 0 = true := by rw [is6_11_rot11]; simpa [fin22_mod_self] using h2
  have hm1 := is6_11_zero_mem _ (valid11_rot11 m₁ s.val hv1) h0
  have hm2 := is6_11_zero_mem _ (valid11_rot11 m₂ s.val hv2) h0'
  by_contra hne
  have hcr := compat11_rot11 m₁ m₂ s.val (Bool.eq_true_of_not_eq_false hne)
  have hind := indep_of_all [204, 396, 408, 409, 412, 460] (by decide) _ hm1 _ hm2
  rw [hcr] at hind; simp at hind

private lemma valid11_trichotomy (m : Fin 2048) (hv : valid11 m.val = true) :
    let c0 := count22 (is0_w (word33 m.val)) 22
    let c1 := count22 (is1_w (word33 m.val)) 22
    let c2 := count22 (is2_f (word33 m.val)) 22 + count22 (is2_t (word33 m.val)) 22
    let c3 := count22 (is3_w (word33 m.val)) 22
    let c4 := count22 (is4_f (word33 m.val)) 22 + count22 (is4_t (word33 m.val)) 22
    let c5 := count22 (is5_w (word33 m.val)) 22
    let c6 := count22 (is6_w (word33 m.val)) 22
    (c0 = 2 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0 ∧ c6 = 0) ∨
    (c6 = 6 ∧ c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 ∧ c5 = 0) ∨
    (c0 = 0 ∧ c6 = 0 ∧ 2 * c1 + c3 + c4 = 4 ∧ c1 + c2 + c4 + c5 = 4 + c3 ∧
      c4 ≤ 2 * c5 + c3 ∧ (2 * c5 + c3 - c4) % 4 = 0) := by
  have hc := checkValid11_of_valid m hv
  unfold checkValid11 at hc
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
  have htri := hc.1.1.1.1.1.1.1
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htri
  rcases htri with (h0 | h6) | h1
  · left; exact ⟨h0.1.1.1.1.1.1, h0.1.1.1.1.1.2, h0.1.1.1.1.2, h0.1.1.1.2, h0.1.1.2, h0.1.2, h0.2⟩
  · right; left; exact ⟨h6.1.1.1.1.1.1, h6.1.1.1.1.1.2, h6.1.1.1.1.2, h6.1.1.1.2, h6.1.1.2, h6.1.2, h6.2⟩
  · right; right; exact ⟨h1.1.1.1.1.1, h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩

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

private lemma exists_unhit_of_sum_lt {β : Type*} [Fintype β] [DecidableEq β]
    (f : β → ℕ) (hlt : ∑ x : β, f x < Fintype.card β) :
    ∃ x : β, f x = 0 := by
  by_contra hall
  push Not at hall
  have hge : ∑ _x : β, 1 ≤ ∑ x : β, f x :=
    Finset.sum_le_sum fun x _ => by have := hall x; omega
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hge
  omega

private lemma card_unhit_le {β : Type*} [Fintype β] [DecidableEq β]
    (f : β → ℕ) (hle : ∀ x : β, f x ≤ 1) :
    (Finset.univ.filter (fun x : β => f x = 0)).card + ∑ x : β, f x ≤ Fintype.card β := by
  have hsum : ∑ x : β, ((if f x = 0 then 1 else 0) + f x) ≤ ∑ _x : β, 1 := by
    refine Finset.sum_le_sum fun x _ => ?_
    have := hle x
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← Finset.card_filter] at hsum
  simpa using hsum

/- ### Certified unit-propagation and branching engine on `Comp1` -/

private inductive ISId where
  | s1 (s : Fin 22)
  | s2 (s : Fin 22) (f : Bool)
  | s3 (s : Fin 22)
  | s4 (s : Fin 22) (f : Bool)
  | s5 (s : Fin 22)
  deriving DecidableEq

private def idGrp : ISId → Fin 5
  | .s1 _ => 0 | .s2 _ _ => 1 | .s3 _ => 2 | .s4 _ _ => 3 | .s5 _ => 4

private def inIS (m : Fin 2048) : ISId → Bool
  | .s1 s => is1_11 m s
  | .s2 s f => is2_11 m (s, f)
  | .s3 s => is3_11 m s
  | .s4 s f => is4_11 m (s, f)
  | .s5 s => is5_11 m s

private def candIS : ISId → List (Fin 2048)
  | .s1 s => ([12, 24, 25, 28] : List (Fin 2048)).map (fun x => rot11 x ((22 - s.val) % 22))
  | .s2 s false => ([24, 25, 48, 49, 56, 57] : List (Fin 2048)).map (fun x => rot11 x ((22 - s.val) % 22))
  | .s2 s true => ([24, 25, 48, 49, 56, 57] : List (Fin 2048)).map (fun x => rot11 (refl11 x) ((22 - s.val) % 22))
  | .s3 s => ([48, 49, 56, 57, 112, 113, 120, 121] : List (Fin 2048)).map (fun x => rot11 x ((22 - s.val) % 22))
  | .s4 s false => ([48, 49, 96, 97, 112, 113] : List (Fin 2048)).map (fun x => rot11 x ((22 - s.val) % 22))
  | .s4 s true => ([48, 49, 96, 97, 112, 113] : List (Fin 2048)).map (fun x => rot11 (refl11 x) ((22 - s.val) % 22))
  | .s5 s => ([96, 97, 112, 113, 224, 225, 240, 241] : List (Fin 2048)).map (fun x => rot11 x ((22 - s.val) % 22))

private lemma mem_candIS_of_inIS {m : Fin 2048} {id : ISId}
    (hv : valid11 m.val = true) (hin : inIS m id = true) : m ∈ candIS id := by
  cases id with
  | s1 s =>
    have h0 : is1_11 (rot11 m s.val) 0 = true := by rw [is1_11_rot11]; simpa [inIS, fin22_mod_self] using hin
    have hmem := is1_11_zero_mem _ (valid11_rot11 m s.val hv) h0
    have hinv : rot11 (rot11 m s.val) ((22 - s.val) % 22) = m := by
      rw [rot11_mod, rot11_add, show s.val + (22 - s.val) = 22 by omega, rot11_22]
    rw [← hinv]
    exact List.mem_map.mpr ⟨rot11 m s.val, hmem, rfl⟩
  | s2 s f =>
    cases f
    · have h0 : is2_11 (rot11 m s.val) (0, false) = true := by rw [is2_11_rot11]; simpa [inIS, fin22_mod_self] using hin
      have hmem := is2_11_zero_mem _ (valid11_rot11 m s.val hv) h0
      have hinv : rot11 (rot11 m s.val) ((22 - s.val) % 22) = m := by
        rw [rot11_mod, rot11_add, show s.val + (22 - s.val) = 22 by omega, rot11_22]
      rw [← hinv]
      exact List.mem_map.mpr ⟨rot11 m s.val, hmem, rfl⟩
    · have h0 : is2_11 (refl11 (rot11 m s.val)) (0, false) = true := by
        rw [is2_11_refl11, is2_11_rot11]; simpa [inIS, fin22_mod_self] using hin
      have hmem := is2_11_zero_mem _ (valid11_refl11 _ (valid11_rot11 m s.val hv)) h0
      have hinv : rot11 (refl11 (refl11 (rot11 m s.val))) ((22 - s.val) % 22) = m := by
        rw [refl11_invol, rot11_mod, rot11_add, show s.val + (22 - s.val) = 22 by omega, rot11_22]
      rw [← hinv]
      exact List.mem_map.mpr ⟨refl11 (rot11 m s.val), hmem, rfl⟩
  | s3 s =>
    have h0 : is3_11 (rot11 m s.val) 0 = true := by rw [is3_11_rot11]; simpa [inIS, fin22_mod_self] using hin
    have hmem := is3_11_zero_mem _ (valid11_rot11 m s.val hv) h0
    have hinv : rot11 (rot11 m s.val) ((22 - s.val) % 22) = m := by
      rw [rot11_mod, rot11_add, show s.val + (22 - s.val) = 22 by omega, rot11_22]
    rw [← hinv]
    exact List.mem_map.mpr ⟨rot11 m s.val, hmem, rfl⟩
  | s4 s f =>
    cases f
    · have h0 : is4_11 (rot11 m s.val) (0, false) = true := by rw [is4_11_rot11]; simpa [inIS, fin22_mod_self] using hin
      have hmem := is4_11_zero_mem _ (valid11_rot11 m s.val hv) h0
      have hinv : rot11 (rot11 m s.val) ((22 - s.val) % 22) = m := by
        rw [rot11_mod, rot11_add, show s.val + (22 - s.val) = 22 by omega, rot11_22]
      rw [← hinv]
      exact List.mem_map.mpr ⟨rot11 m s.val, hmem, rfl⟩
    · have h0 : is4_11 (refl11 (rot11 m s.val)) (0, false) = true := by
        rw [is4_11_refl11, is4_11_rot11]; simpa [inIS, fin22_mod_self] using hin
      have hmem := is4_11_zero_mem _ (valid11_refl11 _ (valid11_rot11 m s.val hv)) h0
      have hinv : rot11 (refl11 (refl11 (rot11 m s.val))) ((22 - s.val) % 22) = m := by
        rw [refl11_invol, rot11_mod, rot11_add, show s.val + (22 - s.val) = 22 by omega, rot11_22]
      rw [← hinv]
      exact List.mem_map.mpr ⟨refl11 (rot11 m s.val), hmem, rfl⟩
  | s5 s =>
    have h0 : is5_11 (rot11 m s.val) 0 = true := by rw [is5_11_rot11]; simpa [inIS, fin22_mod_self] using hin
    have hmem := is5_11_zero_mem _ (valid11_rot11 m s.val hv) h0
    have hinv : rot11 (rot11 m s.val) ((22 - s.val) % 22) = m := by
      rw [rot11_mod, rot11_add, show s.val + (22 - s.val) = 22 by omega, rot11_22]
    rw [← hinv]
    exact List.mem_map.mpr ⟨rot11 m s.val, hmem, rfl⟩

mutual
private inductive Cert where
  | done
  | splitReq (id : ISId) (branches : CertList)
  | splitOpt (grp : Fin 5) (ids : List ISId) (branches : CertList)

private inductive CertList where
  | nil
  | cons (m : Fin 2048) (c : Cert) (rest : CertList)
end

private def hasBranch : CertList → Fin 2048 → Bool
  | .nil, _ => false
  | .cons m' _ rest, m => (m' == m) || hasBranch rest m

private def allCompat11 (known : List (Fin 2048)) (m : Fin 2048) : Bool :=
  known.all (fun u => decide (u = m) || compat11 u m)

private def listNodup : List ISId → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && listNodup xs

private lemma elem_eq_false_iff {α : Type*} [BEq α] [LawfulBEq α] (x : α) (xs : List α) :
    xs.elem x = false ↔ x ∉ xs := by
  cases xs with
  | nil => simp [List.elem]
  | cons y ys =>
    cases hxy : (x == y)
    · have hne : x ≠ y := by intro heq; subst heq; simp at hxy
      simp [List.elem, hxy, hne]
    · have heq : x = y := beq_iff_eq.mp hxy
      subst heq
      simp [List.elem]

private lemma nodup_of_listNodup : ∀ l : List ISId, listNodup l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listNodup, Bool.and_eq_true, Bool.not_eq_true', elem_eq_false_iff] at h
    exact List.nodup_cons.mpr ⟨h.1, nodup_of_listNodup xs h.2⟩

mutual
private def checkCert (target : Option (List (Fin 2048))) (reqPred : ISId → Bool)
    (grpBudget : Fin 5 → ℕ) (known excluded : List (Fin 2048)) : Cert → Bool
  | .done => match target with
    | none => false
    | some Q => Q.all (fun t => known.elem t)
  | .splitReq id branches =>
    reqPred id &&
    (candIS id).all (fun m => excluded.elem m || !allCompat11 known m || hasBranch branches m) &&
    checkBranches target reqPred grpBudget known excluded branches
  | .splitOpt grp ids branches =>
    ids.length == grpBudget grp + 1 && listNodup ids && ids.all (fun id => idGrp id == grp) &&
    (ids.flatMap candIS).all (fun m => excluded.elem m || !allCompat11 known m || hasBranch branches m) &&
    checkBranches target reqPred grpBudget known excluded branches

private def checkBranches (target : Option (List (Fin 2048))) (reqPred : ISId → Bool)
    (grpBudget : Fin 5 → ℕ) (known excluded : List (Fin 2048)) : CertList → Bool
  | .nil => true
  | .cons m c rest =>
    checkCert target reqPred grpBudget (m :: known) excluded c &&
    checkBranches target reqPred grpBudget known (m :: excluded) rest
end

private def TargetGoal (C : Finset (Fin 2048)) : Option (List (Fin 2048)) → Prop
  | none => False
  | some Q => ∀ t ∈ Q, t ∈ C

private lemma allCompat11_of_mem {C : Finset (Fin 2048)}
    (hcliq : ∀ m₁ ∈ C, ∀ m₂ ∈ C, m₁ ≠ m₂ → compat11 m₁ m₂ = true)
    {known : List (Fin 2048)} (hknown : ∀ u ∈ known, u ∈ C) {m : Fin 2048} (hm : m ∈ C) :
    allCompat11 known m = true := by
  rw [allCompat11, List.all_eq_true]
  intro u hu
  by_cases hum : u = m
  · simp [hum]
  · simp [hcliq u (hknown u hu) m hm hum]

mutual
private lemma checkCert_sound (C : Finset (Fin 2048))
    (hval : ∀ m ∈ C, valid11 m.val = true)
    (hcliq : ∀ m₁ ∈ C, ∀ m₂ ∈ C, m₁ ≠ m₂ → compat11 m₁ m₂ = true)
    (target : Option (List (Fin 2048)))
    (reqPred : ISId → Bool) (grpBudget : Fin 5 → ℕ)
    (hreq : ∀ id : ISId, reqPred id = true → ∃ m ∈ C, inIS m id = true)
    (hopt : ∀ (grp : Fin 5) (ids : List ISId),
      ids.length = grpBudget grp + 1 → ids.Nodup → (∀ id ∈ ids, idGrp id = grp) →
      ∃ id ∈ ids, ∃ m ∈ C, inIS m id = true)
    (known excluded : List (Fin 2048))
    (hknown : ∀ u ∈ known, u ∈ C) (hexcl : ∀ u ∈ excluded, u ∉ C) :
    ∀ cert : Cert, checkCert target reqPred grpBudget known excluded cert = true →
      TargetGoal C target
  | .done, hchk => by
    cases target with
    | none => simp [checkCert] at hchk
    | some Q =>
      intro t ht
      have h1 := List.all_eq_true.mp hchk t ht
      exact hknown t (List.mem_of_elem_eq_true h1)
  | .splitReq id branches, hchk => by
    simp only [checkCert, Bool.and_eq_true] at hchk
    rcases hreq id hchk.1.1 with ⟨m, hmC, hmin⟩
    have hmcand := mem_candIS_of_inIS (hval m hmC) hmin
    have hall := List.all_eq_true.mp hchk.1.2 m hmcand
    have hnotex : excluded.elem m = false :=
      (elem_eq_false_iff m excluded).mpr fun hm => hexcl m hm hmC
    have hcomp := allCompat11_of_mem hcliq hknown hmC
    simp only [hnotex, hcomp, Bool.not_true, Bool.false_or] at hall
    exact checkBranches_sound C hval hcliq target reqPred grpBudget hreq hopt
      known excluded hknown hexcl branches hchk.2 ⟨m, hmC, hall⟩
  | .splitOpt grp ids branches, hchk => by
    simp only [checkCert, Bool.and_eq_true, beq_iff_eq] at hchk
    have hlen : ids.length = grpBudget grp + 1 := hchk.1.1.1.1
    have hnd : ids.Nodup := nodup_of_listNodup ids hchk.1.1.1.2
    have hgrp : ∀ id ∈ ids, idGrp id = grp := fun id hid => by
      simpa using List.all_eq_true.mp hchk.1.1.2 id hid
    rcases hopt grp ids hlen hnd hgrp with ⟨id, hid, m, hmC, hmin⟩
    have hmcand : m ∈ ids.flatMap candIS :=
      List.mem_flatMap.mpr ⟨id, hid, mem_candIS_of_inIS (hval m hmC) hmin⟩
    have hall := List.all_eq_true.mp hchk.1.2 m hmcand
    have hnotex : excluded.elem m = false :=
      (elem_eq_false_iff m excluded).mpr fun hm => hexcl m hm hmC
    have hcomp := allCompat11_of_mem hcliq hknown hmC
    simp only [hnotex, hcomp, Bool.not_true, Bool.false_or] at hall
    exact checkBranches_sound C hval hcliq target reqPred grpBudget hreq hopt
      known excluded hknown hexcl branches hchk.2 ⟨m, hmC, hall⟩

private lemma checkBranches_sound (C : Finset (Fin 2048))
    (hval : ∀ m ∈ C, valid11 m.val = true)
    (hcliq : ∀ m₁ ∈ C, ∀ m₂ ∈ C, m₁ ≠ m₂ → compat11 m₁ m₂ = true)
    (target : Option (List (Fin 2048)))
    (reqPred : ISId → Bool) (grpBudget : Fin 5 → ℕ)
    (hreq : ∀ id : ISId, reqPred id = true → ∃ m ∈ C, inIS m id = true)
    (hopt : ∀ (grp : Fin 5) (ids : List ISId),
      ids.length = grpBudget grp + 1 → ids.Nodup → (∀ id ∈ ids, idGrp id = grp) →
      ∃ id ∈ ids, ∃ m ∈ C, inIS m id = true)
    (known excluded : List (Fin 2048))
    (hknown : ∀ u ∈ known, u ∈ C) (hexcl : ∀ u ∈ excluded, u ∉ C) :
    ∀ branches : CertList, checkBranches target reqPred grpBudget known excluded branches = true →
      (∃ m ∈ C, hasBranch branches m = true) → TargetGoal C target
  | .nil, _, ⟨_, _, hmem⟩ => by simp [hasBranch] at hmem
  | .cons m' c rest, hchk, ⟨m, hmC, hmem⟩ => by
    simp only [checkBranches, Bool.and_eq_true] at hchk
    by_cases hm' : m' ∈ C
    · refine checkCert_sound C hval hcliq target reqPred grpBudget hreq hopt
        (m' :: known) excluded ?_ hexcl c hchk.1
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hm'
      · exact hknown u hu'
    · have hne : m' ≠ m := fun h => hm' (h ▸ hmC)
      simp only [hasBranch, beq_iff_eq, Bool.or_eq_true] at hmem
      have hrest : hasBranch rest m = true := by
        rcases hmem with h | h
        · exact absurd h hne
        · exact h
      refine checkBranches_sound C hval hcliq target reqPred grpBudget hreq hopt
        known (m' :: excluded) hknown ?_ rest hchk.2 ⟨m, hmC, hrest⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hm'
      · exact hexcl u hu'
end

private def cert1 : Cert := Cert.splitReq (ISId.s2 16 true) (CertList.cons 56 (Cert.splitReq (ISId.s1 1) (CertList.cons 51 (Cert.splitReq (ISId.s2 21 false) (CertList.cons 1036 (Cert.splitReq (ISId.s4 0 false) (CertList.cons 96 (Cert.splitReq (ISId.s1 16) (CertList.cons 1632 (Cert.splitReq (ISId.s4 9 true) (CertList.cons 1592 (Cert.splitReq (ISId.s1 14) (CertList.cons 1944 (Cert.splitReq (ISId.s4 8 true) (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.cons 57 (Cert.splitReq (ISId.s1 2) (CertList.cons 99 (Cert.splitReq (ISId.s1 3) (CertList.cons 207 (Cert.splitReq (ISId.s4 0 false) (CertList.cons 96 (Cert.splitReq (ISId.s1 16) (CertList.cons 1632 (Cert.splitReq (ISId.s4 18 true) (CertList.cons 249 (Cert.splitReq (ISId.s1 9) (CertList.cons 1017 (Cert.splitReq (ISId.s4 3 true) (CertList.cons 1272 (Cert.splitReq (ISId.s1 8) (CertList.cons 1278 (Cert.splitReq (ISId.s4 15 false) (CertList.cons 480 (Cert.splitReq (ISId.s1 17) (CertList.cons 384 (Cert.splitReq (ISId.s4 19 true) (CertList.cons 483 (Cert.splitReq (ISId.s2 4 true) (CertList.cons 2019 (Cert.splitReq (ISId.s4 2 false) (CertList.cons 387 (Cert.splitReq (ISId.s4 17 false) (CertList.cons 1923 (Cert.splitReq (ISId.s1 19) (CertList.cons 1539 (Cert.splitReq (ISId.s4 20 true) (CertList.cons 975 (Cert.splitReq (ISId.s2 11 false) (CertList.cons 1998 (Cert.splitReq (ISId.s1 13) (CertList.cons 1944 (Cert.splitReq (ISId.s2 14 false) (CertList.cons 1592 (Cert.splitReq (ISId.s3 21) (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.cons 103 (Cert.splitReq (ISId.s2 1 false) (CertList.cons 97 (Cert.splitReq (ISId.s4 18 true) (CertList.cons 249 (Cert.splitReq (ISId.s1 9) (CertList.cons 1017 (Cert.splitReq (ISId.s2 10 true) (CertList.cons 1120 (Cert.splitReq (ISId.s1 15) (CertList.cons 1840 (Cert.splitReq (ISId.s4 3 true) (CertList.cons 1272 (Cert.splitReq (ISId.s1 8) (CertList.cons 1278 (Cert.splitReq (ISId.s3 14) (CertList.cons 1080 (Cert.splitReq (ISId.s2 21 false) (CertList.cons 1036 (Cert.splitReq (ISId.s4 6 false) (CertList.cons 1086 (Cert.splitReq (ISId.s4 13 false) (CertList.cons 1852 (Cert.splitReq (ISId.s2 0 true) (CertList.cons 1855 (Cert.splitReq (ISId.s1 5) (CertList.cons 415 (Cert.splitReq (ISId.s4 8 true) (CertList.cons 1804 (Cert.splitReq (ISId.s1 13) (CertList.cons 1996 (Cert.splitReq (ISId.s4 15 false) (CertList.cons 480 (Cert.splitReq (ISId.s1 17) (CertList.cons 384 (Cert.splitReq (ISId.s4 15 true) (CertList.cons 1551 (Cert.splitReq (ISId.s1 20) (CertList.cons 1539 (Cert.splitReq (ISId.s3 4) (CertList.cons 1935 (Cert.splitReq (ISId.s2 11 false) (CertList.cons 2023 (Cert.splitReq (ISId.s2 4 true) (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.cons 1216 (Cert.splitReq (ISId.s4 15 false) (CertList.cons 1264 (Cert.splitReq (ISId.s2 2 true) (CertList.cons 1276 (Cert.splitReq (ISId.s1 7) (CertList.cons 1663 (Cert.splitReq (ISId.s4 6 false) (CertList.cons 1084 (Cert.splitReq (ISId.s2 21 false) (CertList.cons 1036 (Cert.splitReq (ISId.s4 1 true) (CertList.cons 1852 (Cert.splitReq (ISId.s1 14) (CertList.cons 1840 (Cert.splitReq (ISId.s2 9 true) (CertList.cons 1072 (Cert.splitReq (ISId.s4 5 false) (CertList.cons 1567 (Cert.splitReq (ISId.s2 14 true) (CertList.cons 1543 (Cert.splitReq (ISId.s1 19) (CertList.cons 769 (Cert.splitReq (ISId.s2 11 true) (CertList.cons 449 (Cert.splitReq (ISId.s3 9) (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.cons 1248 (Cert.splitReq (ISId.s1 17) (CertList.cons 384 (Cert.splitReq (ISId.s3 16) (CertList.cons 481 (Cert.splitReq (ISId.s2 4 true) (CertList.cons 2019 (Cert.splitReq (ISId.s4 3 true) (CertList.cons 1272 (Cert.splitReq (ISId.s1 8) (CertList.cons 1278 (Cert.splitReq (ISId.s4 9 false) (CertList.cons 487 (Cert.splitReq (ISId.s4 10 false) (CertList.cons 1999 (Cert.splitReq (ISId.s1 12) (CertList.cons 1996 (Cert.splitReq (ISId.s4 6 true) (CertList.cons 1923 (Cert.splitReq (ISId.s1 19) (CertList.cons 1539 (Cert.splitReq (ISId.s2 12 true) (CertList.cons 387 (Cert.splitReq (ISId.s2 3 false) (CertList.cons 399 (Cert.splitReq (ISId.s1 5) (CertList.cons 831 (Cert.splitReq (ISId.s3 4) (CertList.cons 1807 (Cert.splitReq (ISId.s2 14 true) (CertList.cons 1038 (Cert.splitReq (ISId.s2 21 false) (CertList.cons 1048 (Cert.splitReq (ISId.s2 9 true) (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil)))) (CertList.cons 60 (Cert.splitReq (ISId.s2 21 false) (CertList.cons 1036 (Cert.splitReq (ISId.s4 5 false) (CertList.cons 1567 (Cert.splitReq (ISId.s1 6) (CertList.cons 1663 (Cert.splitReq (ISId.s2 14 true) (CertList.cons 1543 (Cert.splitReq (ISId.s1 19) (CertList.cons 769 (Cert.splitReq (ISId.s4 19 false) (CertList.cons 1804 (Cert.splitReq (ISId.s1 13) (CertList.cons 1996 (Cert.splitReq (ISId.s4 0 true) (CertList.cons 1951 (Cert.splitReq (ISId.s1 5) (CertList.cons 415 (Cert.splitReq (ISId.s4 12 false) (CertList.cons 1852 (Cert.splitReq (ISId.s3 6) (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.cons 1598 (Cert.splitReq (ISId.s1 6) (CertList.cons 831 (Cert.splitReq (ISId.s1 7) (CertList.cons 1278 (Cert.splitReq (ISId.s4 0 true) (CertList.cons 1950 (Cert.splitReq (ISId.s1 13) (CertList.cons 1944 (Cert.splitReq (ISId.s4 8 true) (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.cons 1599 (Cert.splitReq (ISId.s1 7) (CertList.cons 1278 (Cert.splitReq (ISId.s3 6) (CertList.cons 1596 (Cert.splitReq (ISId.s4 2 true) (CertList.cons 1272 (Cert.splitReq (ISId.s4 7 false) (CertList.cons 249 (Cert.splitReq (ISId.s1 9) (CertList.cons 1017 (Cert.splitReq (ISId.s4 8 true) (CertList.cons 1804 (Cert.splitReq (ISId.s2 13 false) (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))))) (CertList.nil))) (CertList.nil))))
private def cert4 : Cert := Cert.splitReq (ISId.s4 0 false) (CertList.cons 96 (Cert.splitReq (ISId.s1 16) (CertList.cons 1632 (Cert.splitReq (ISId.s4 17 true) (CertList.cons 60 (Cert.splitReq (ISId.s4 21 false) (CertList.nil)) (CertList.cons 124 (Cert.splitReq (ISId.s1 8) (CertList.cons 508 (Cert.splitReq (ISId.s4 3 true) (CertList.cons 496 (Cert.splitReq (ISId.s4 14 false) (CertList.cons 1656 (Cert.splitReq (ISId.s4 1 false) (CertList.cons 99 (Cert.splitReq (ISId.s4 18 true) (CertList.nil)) (CertList.cons 195 (Cert.splitReq (ISId.s1 3) (CertList.cons 207 (Cert.splitReq (ISId.s1 7) (CertList.cons 1662 (Cert.splitReq (ISId.s1 6) (CertList.cons 831 (Cert.splitReq (ISId.s4 5 false) (CertList.cons 1054 (Cert.splitReq (ISId.s1 21) (CertList.cons 1030 (Cert.splitReq (ISId.s4 0 true) (CertList.cons 1822 (Cert.splitReq (ISId.s4 4 false) (CertList.cons 783 (Cert.splitReq (ISId.s4 19 false) (CertList.cons 1798 (Cert.splitReq (ISId.s1 10) (CertList.cons 1011 (Cert.splitReq (ISId.s1 11) (CertList.cons 2022 (Cert.splitReq (ISId.s4 6 true) (CertList.nil)) (CertList.nil))) (CertList.cons 2035 (Cert.splitReq (ISId.s4 9 false) (CertList.cons 499 (Cert.splitReq (ISId.s4 18 true) (CertList.cons 115 (Cert.splitReq (ISId.s1 1) (CertList.cons 25 (Cert.splitReq (ISId.s4 21 false) (CertList.cons 1048 (Cert.splitReq (ISId.s4 8 true) (CertList.cons 1816 (Cert.splitReq (ISId.s1 13) (CertList.cons 1996 (Cert.splitReq (ISId.s4 11 false) (CertList.cons 1999 (Cert.splitReq (ISId.s4 20 true) (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil)))) (CertList.nil))) (CertList.nil))) (CertList.cons 1950 (Cert.splitReq (ISId.s1 13) (CertList.cons 1944 (Cert.splitReq (ISId.s4 4 false) (CertList.cons 783 (Cert.splitReq (ISId.s4 8 true) (CertList.cons 1560 (Cert.splitReq (ISId.s4 19 false) (CertList.cons 1798 (Cert.splitReq (ISId.s4 21 false) (CertList.cons 24 (Cert.splitReq (ISId.s1 1) (CertList.cons 51 (Cert.splitReq (ISId.s4 18 true) (CertList.cons 243 (Cert.splitReq (ISId.s4 21 true) (CertList.cons 975 (Cert.splitOpt 2 [ISId.s3 0, ISId.s3 5, ISId.s3 11] (CertList.cons 1990 (Cert.splitReq (ISId.s1 11) (CertList.cons 2035 (Cert.splitReq (ISId.s4 9 false) (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil)))) (CertList.nil))) (CertList.cons 1566 (Cert.splitReq (ISId.s4 0 true) (CertList.cons 1950 (Cert.splitReq (ISId.s1 13) (CertList.cons 1944 (Cert.splitReq (ISId.s4 4 false) (CertList.cons 783 (Cert.splitReq (ISId.s4 8 true) (CertList.cons 1560 (Cert.splitReq (ISId.s4 16 true) (CertList.cons 28 (Cert.splitReq (ISId.s4 21 false) (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil)))) (CertList.nil))) (CertList.cons 1663 (Cert.splitReq (ISId.s4 1 true) (CertList.nil)) (CertList.nil)))) (CertList.nil))) (CertList.cons 227 (Cert.splitReq (ISId.s4 8 false) (CertList.nil)) (CertList.nil))))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil)))) (CertList.nil))) (CertList.cons 97 (Cert.splitReq (ISId.s1 1) (CertList.cons 25 (Cert.splitReq (ISId.s1 2) (CertList.cons 103 (Cert.splitReq (ISId.s4 17 true) (CertList.cons 124 (Cert.splitReq (ISId.s4 18 true) (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil)))
private def cert2 : Cert := Cert.splitReq (ISId.s2 1 false) (CertList.cons 51 (Cert.splitReq (ISId.s2 0 false) (CertList.cons 24 (Cert.splitReq (ISId.s3 0) (CertList.cons 120 (Cert.splitReq (ISId.s5 0) (CertList.cons 224 (Cert.splitReq (ISId.s1 16) (CertList.cons 1632 (Cert.splitReq (ISId.s1 17) (CertList.cons 384 (Cert.splitOpt 3 [ISId.s4 0 false, ISId.s4 10 true, ISId.s4 3 true] (CertList.cons 504 (Cert.splitReq (ISId.s1 8) (CertList.cons 1278 (Cert.splitOpt 3 [ISId.s4 0 false, ISId.s4 10 true, ISId.s4 2 true] (CertList.cons 1656 (Cert.splitOpt 3 [ISId.s4 0 false, ISId.s4 10 true, ISId.s4 4 true] (CertList.cons 993 (Cert.splitReq (ISId.s1 10) (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.cons 225 (Cert.splitReq (ISId.s2 18 true) (CertList.cons 231 (Cert.splitOpt 3 [ISId.s4 0 false, ISId.s4 18 true, ISId.s4 3 true] (CertList.cons 504 (Cert.splitOpt 3 [ISId.s4 0 false, ISId.s4 8 false, ISId.s4 18 true] (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil)))) (CertList.nil))) (CertList.cons 56 (Cert.splitReq (ISId.s1 0) (CertList.cons 12 (Cert.splitReq (ISId.s1 9) (CertList.cons 504 (Cert.splitReq (ISId.s3 7) (CertList.nil)) (CertList.cons 505 (Cert.splitReq (ISId.s5 7) (CertList.nil)) (CertList.cons 508 (Cert.splitReq (ISId.s3 7) (CertList.nil)) (CertList.cons 1017 (Cert.splitReq (ISId.s1 7) (CertList.cons 1150 (Cert.splitReq (ISId.s1 8) (CertList.nil)) (CertList.cons 1278 (Cert.splitReq (ISId.s2 6 false) (CertList.cons 1086 (Cert.splitReq (ISId.s5 13) (CertList.cons 1592 (Cert.splitReq (ISId.s1 14) (CertList.cons 1944 (Cert.splitReq (ISId.s1 15) (CertList.cons 1632 (Cert.splitOpt 3 [ISId.s4 0 false, ISId.s4 10 true, ISId.s4 1 true] (CertList.cons 1854 (Cert.splitReq (ISId.s1 6) (CertList.cons 831 (Cert.splitOpt 3 [ISId.s4 0 false, ISId.s4 10 true, ISId.s4 2 true] (CertList.cons 1272 (Cert.splitReq (ISId.s2 8 false) (CertList.cons 249 (Cert.splitReq (ISId.s3 15) (CertList.cons 224 (Cert.splitReq (ISId.s1 17) (CertList.cons 384 (Cert.splitReq (ISId.s3 1) (CertList.cons 227 (Cert.splitReq (ISId.s1 3) (CertList.cons 207 (Cert.splitOpt 3 [ISId.s4 0 false, ISId.s4 10 true, ISId.s4 2 false] (CertList.cons 387 (Cert.splitOpt 3 [ISId.s4 0 false, ISId.s4 10 true, ISId.s4 4 true] (CertList.cons 993 (Cert.splitReq (ISId.s5 9) (CertList.cons 999 (Cert.splitReq (ISId.s1 11) (CertList.cons 2022 (Cert.splitReq (ISId.s2 12 false) (CertList.cons 1934 (Cert.splitReq (ISId.s2 20 true) (CertList.cons 911 (Cert.done) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.cons 1656 (Cert.splitReq (ISId.s1 15) (CertList.cons 1632 (Cert.splitReq (ISId.s2 2 true) (CertList.cons 248 (Cert.splitReq (ISId.s3 15) (CertList.cons 224 (Cert.splitReq (ISId.s1 17) (CertList.cons 384 (Cert.splitReq (ISId.s5 20) (CertList.cons 1560 (Cert.splitReq (ISId.s1 14) (CertList.cons 1944 (Cert.splitReq (ISId.s3 20) (CertList.cons 1550 (Cert.splitReq (ISId.s1 20) (CertList.cons 1539 (Cert.splitReq (ISId.s5 12) (CertList.cons 1854 (Cert.splitReq (ISId.s1 6) (CertList.cons 831 (Cert.splitReq (ISId.s3 12) (CertList.cons 1934 (Cert.splitReq (ISId.s1 12) (CertList.cons 2022 (Cert.splitOpt 3 [ISId.s4 0 false, ISId.s4 10 true, ISId.s4 4 false] (CertList.cons 783 (Cert.splitOpt 3 [ISId.s4 0 false, ISId.s4 10 true, ISId.s4 4 true] (CertList.cons 993 (Cert.splitReq (ISId.s2 10 false) (CertList.cons 999 (Cert.splitReq (ISId.s2 20 true) (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil)))) (CertList.cons 1598 (Cert.splitOpt 3 [ISId.s4 0 false, ISId.s4 6 false, ISId.s4 16 true] (CertList.nil)) (CertList.cons 1599 (Cert.splitOpt 3 [ISId.s4 0 false, ISId.s4 6 false, ISId.s4 16 true] (CertList.nil)) (CertList.nil))))) (CertList.cons 1662 (Cert.splitOpt 3 [ISId.s4 0 false, ISId.s4 6 false, ISId.s4 16 true] (CertList.nil)) (CertList.cons 1663 (Cert.splitOpt 3 [ISId.s4 0 false, ISId.s4 6 false, ISId.s4 16 true] (CertList.nil)) (CertList.nil)))))) (CertList.nil)))))) (CertList.nil))) (CertList.nil)))) (CertList.cons 99 (Cert.splitReq (ISId.s1 3) (CertList.cons 207 (Cert.splitReq (ISId.s5 0) (CertList.cons 224 (Cert.splitReq (ISId.s1 16) (CertList.cons 1632 (Cert.splitReq (ISId.s1 17) (CertList.cons 384 (Cert.splitOpt 3 [ISId.s4 0 false, ISId.s4 10 true, ISId.s4 16 false] (CertList.cons 993 (Cert.splitReq (ISId.s3 2) (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.cons 240 (Cert.splitReq (ISId.s2 17 true) (CertList.cons 57 (Cert.splitReq (ISId.s1 0) (CertList.cons 12 (Cert.splitOpt 3 [ISId.s4 0 false, ISId.s4 18 true, ISId.s4 7 false] (CertList.cons 252 (Cert.splitReq (ISId.s1 9) (CertList.cons 1017 (Cert.splitOpt 3 [ISId.s4 0 false, ISId.s4 8 false, ISId.s4 18 true] (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil)))) (CertList.nil))) (CertList.cons 115 (Cert.splitReq (ISId.s1 1) (CertList.cons 25 (Cert.splitReq (ISId.s3 0) (CertList.cons 120 (Cert.splitReq (ISId.s5 0) (CertList.cons 224 (Cert.splitReq (ISId.s1 16) (CertList.cons 1632 (Cert.splitReq (ISId.s1 17) (CertList.cons 384 (Cert.splitOpt 3 [ISId.s4 0 false, ISId.s4 10 true, ISId.s4 1 false] (CertList.cons 195 (Cert.splitReq (ISId.s1 3) (CertList.cons 207 (Cert.splitReq (ISId.s5 8) (CertList.cons 499 (Cert.splitOpt 3 [ISId.s4 0 false, ISId.s4 4 true, ISId.s4 10 true] (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))))
private def cert3 : Cert := Cert.splitReq (ISId.s4 10 true) (CertList.cons 1072 (Cert.splitReq (ISId.s1 15) (CertList.cons 1840 (Cert.splitReq (ISId.s1 16) (CertList.cons 1216 (Cert.splitReq (ISId.s4 14 false) (CertList.cons 1264 (Cert.splitReq (ISId.s4 13 false) (CertList.cons 1596 (Cert.splitReq (ISId.s4 2 true) (CertList.cons 1276 (Cert.splitReq (ISId.s1 7) (CertList.cons 1663 (Cert.splitReq (ISId.s4 5 false) (CertList.cons 1567 (Cert.splitReq (ISId.s4 6 false) (CertList.cons 60 (Cert.splitReq (ISId.s1 0) (CertList.cons 12 (Cert.splitReq (ISId.s1 1) (CertList.cons 51 (Cert.splitReq (ISId.s4 7 false) (CertList.cons 249 (Cert.splitReq (ISId.s1 9) (CertList.cons 1017 (Cert.splitReq (ISId.s4 20 false) (CertList.cons 1548 (Cert.splitOpt 1 [ISId.s2 0 false, ISId.s2 13 false] (CertList.cons 1948 (Cert.splitReq (ISId.s4 0 true) (CertList.cons 1951 (Cert.splitReq (ISId.s1 5) (CertList.cons 415 (Cert.splitReq (ISId.s4 7 true) (CertList.cons 1926 (Cert.splitReq (ISId.s1 12) (CertList.cons 2022 (Cert.splitOpt 1 [ISId.s2 0 false, ISId.s2 14 true] (CertList.cons 1543 (Cert.splitReq (ISId.s1 19) (CertList.cons 769 (Cert.splitOpt 2 [ISId.s3 0, ISId.s3 18] (CertList.cons 903 (Cert.splitReq (ISId.s4 10 false) (CertList.cons 999 (Cert.splitReq (ISId.s4 17 false) (CertList.cons 961 (Cert.splitReq (ISId.s4 4 true) (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.cons 1660 (Cert.splitReq (ISId.s1 7) (CertList.cons 1663 (Cert.splitReq (ISId.s1 0) (CertList.cons 12 (Cert.splitReq (ISId.s4 16 true) (CertList.cons 60 (Cert.splitReq (ISId.s1 1) (CertList.cons 51 (Cert.splitOpt 1 [ISId.s2 0 false, ISId.s2 7 false] (CertList.cons 252 (Cert.splitReq (ISId.s1 9) (CertList.cons 1017 (Cert.splitOpt 2 [ISId.s3 0, ISId.s3 8] (CertList.cons 241 (Cert.splitReq (ISId.s4 4 true) (CertList.cons 993 (Cert.splitReq (ISId.s4 11 true) (CertList.cons 193 (Cert.splitOpt 1 [ISId.s2 0 false, ISId.s2 17 false] (CertList.cons 897 (Cert.splitReq (ISId.s1 19) (CertList.cons 1539 (Cert.splitOpt 1 [ISId.s2 0 false, ISId.s2 18 true] (CertList.cons 231 (Cert.splitReq (ISId.s4 2 false) (CertList.cons 391 (Cert.splitReq (ISId.s1 4) (CertList.cons 415 (Cert.splitReq (ISId.s4 9 false) (CertList.cons 999 (Cert.splitReq (ISId.s1 11) (CertList.cons 2022 (Cert.splitOpt 2 [ISId.s3 0, ISId.s3 18] (CertList.cons 1927 (Cert.splitReq (ISId.s4 14 true) (CertList.cons 1551 (Cert.splitReq (ISId.s4 5 false) (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.cons 25 (Cert.splitReq (ISId.s4 6 false) (CertList.cons 124 (Cert.splitReq (ISId.s1 8) (CertList.cons 508 (Cert.splitOpt 2 [ISId.s3 0, ISId.s3 21] (CertList.cons 1052 (Cert.splitReq (ISId.s1 21) (CertList.cons 1030 (Cert.splitReq (ISId.s4 5 false) (CertList.cons 1567 (Cert.splitOpt 2 [ISId.s3 0, ISId.s3 13] (CertList.cons 1820 (Cert.splitReq (ISId.s1 13) (CertList.cons 1996 (Cert.splitReq (ISId.s4 0 true) (CertList.cons 1951 (Cert.splitReq (ISId.s1 5) (CertList.cons 415 (Cert.splitReq (ISId.s4 7 true) (CertList.cons 1798 (Cert.splitReq (ISId.s4 14 true) (CertList.cons 775 (Cert.splitReq (ISId.s1 19) (CertList.cons 769 (Cert.splitOpt 2 [ISId.s3 0, ISId.s3 11] (CertList.cons 1991 (Cert.splitReq (ISId.s1 11) (CertList.cons 2035 (Cert.splitReq (ISId.s4 5 true) (CertList.cons 961 (Cert.splitReq (ISId.s4 4 true) (CertList.cons 497 (Cert.splitOpt 4 [ISId.s5 0, ISId.s5 7] (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.cons 28 (Cert.splitReq (ISId.s1 1) (CertList.cons 51 (Cert.splitReq (ISId.s1 21) (CertList.cons 1030 (Cert.splitReq (ISId.s4 6 false) (CertList.cons 124 (Cert.splitReq (ISId.s1 8) (CertList.cons 508 (Cert.splitReq (ISId.s4 20 false) (CertList.cons 1564 (Cert.splitReq (ISId.s4 5 false) (CertList.cons 1567 (Cert.splitReq (ISId.s4 19 false) (CertList.cons 1798 (Cert.splitReq (ISId.s4 14 true) (CertList.cons 775 (Cert.splitReq (ISId.s1 19) (CertList.cons 769 (Cert.splitOpt 1 [ISId.s2 0 false, ISId.s2 7 true] (CertList.cons 1948 (Cert.splitReq (ISId.s4 0 true) (CertList.cons 1951 (Cert.splitReq (ISId.s1 5) (CertList.cons 415 (Cert.splitOpt 1 [ISId.s2 0 false, ISId.s2 6 true] (CertList.cons 1990 (Cert.splitReq (ISId.s1 11) (CertList.cons 2035 (Cert.splitReq (ISId.s4 10 false) (CertList.cons 967 (Cert.splitReq (ISId.s4 5 true) (CertList.cons 961 (Cert.splitReq (ISId.s4 4 true) (CertList.cons 497 (Cert.splitReq (ISId.s4 9 false) (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))))) (CertList.nil))) (CertList.cons 1852 (Cert.splitReq (ISId.s1 7) (CertList.cons 1150 (Cert.splitReq (ISId.s4 2 true) (CertList.nil)) (CertList.cons 1278 (Cert.splitReq (ISId.s4 2 true) (CertList.nil)) (CertList.cons 1663 (Cert.splitReq (ISId.s4 5 false) (CertList.cons 1054 (Cert.splitReq (ISId.s4 20 false) (CertList.nil)) (CertList.cons 1567 (Cert.splitReq (ISId.s4 0 true) (CertList.cons 1951 (Cert.splitReq (ISId.s1 5) (CertList.cons 415 (Cert.splitReq (ISId.s1 18) (CertList.cons 385 (Cert.splitReq (ISId.s4 11 true) (CertList.cons 225 (Cert.splitReq (ISId.s4 16 false) (CertList.cons 993 (Cert.splitReq (ISId.s1 10) (CertList.cons 1017 (Cert.splitReq (ISId.s4 8 false) (CertList.cons 249 (Cert.splitReq (ISId.s1 8) (CertList.cons 1276 (Cert.splitReq (ISId.s4 17 false) (CertList.cons 1923 (Cert.splitOpt 4 [ISId.s5 3, ISId.s5 10] (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.cons 769 (Cert.splitReq (ISId.s4 11 true) (CertList.cons 193 (Cert.splitReq (ISId.s1 9) (CertList.cons 505 (Cert.splitOpt 4 [ISId.s5 0, ISId.s5 8] (CertList.nil)) (CertList.cons 508 (Cert.splitReq (ISId.s4 2 true) (CertList.cons 1148 (Cert.splitReq (ISId.s4 7 false) (CertList.cons 121 (Cert.splitReq (ISId.s1 1) (CertList.cons 25 (Cert.splitReq (ISId.s1 2) (CertList.cons 103 (Cert.splitReq (ISId.s4 16 true) (CertList.cons 1052 (Cert.splitReq (ISId.s1 21) (CertList.cons 1030 (Cert.splitReq (ISId.s4 8 true) (CertList.cons 1804 (Cert.splitReq (ISId.s1 13) (CertList.cons 1996 (Cert.splitOpt 1 [ISId.s2 1 false, ISId.s2 17 false] (CertList.cons 961 (Cert.splitOpt 1 [ISId.s2 1 false, ISId.s2 19 false] (CertList.cons 1799 (Cert.done) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.cons 1017 (Cert.splitReq (ISId.s4 4 true) (CertList.cons 993 (Cert.splitReq (ISId.s4 17 false) (CertList.nil)) (CertList.nil))) (CertList.nil))))) (CertList.cons 225 (Cert.splitReq (ISId.s4 12 true) (CertList.nil)) (CertList.nil)))) (CertList.cons 897 (Cert.splitReq (ISId.s1 19) (CertList.cons 1539 (Cert.splitReq (ISId.s4 14 true) (CertList.nil)) (CertList.nil))) (CertList.nil))))) (CertList.nil))) (CertList.nil))) (CertList.nil)))) (CertList.nil))))) (CertList.nil))))) (CertList.cons 1272 (Cert.splitReq (ISId.s4 15 false) (CertList.nil)) (CertList.nil)))) (CertList.cons 1248 (Cert.splitReq (ISId.s1 17) (CertList.cons 384 (Cert.splitReq (ISId.s4 11 true) (CertList.cons 225 (Cert.splitReq (ISId.s4 12 true) (CertList.cons 387 (Cert.splitReq (ISId.s4 14 false) (CertList.cons 1272 (Cert.splitReq (ISId.s1 8) (CertList.cons 1278 (Cert.splitReq (ISId.s4 16 false) (CertList.cons 993 (Cert.splitReq (ISId.s1 10) (CertList.cons 1017 (Cert.splitReq (ISId.s4 8 false) (CertList.cons 249 (Cert.splitReq (ISId.s4 17 false) (CertList.cons 1923 (Cert.splitReq (ISId.s1 19) (CertList.cons 1539 (Cert.splitReq (ISId.s1 2) (CertList.cons 51 (Cert.splitReq (ISId.s4 17 true) (CertList.cons 60 (Cert.splitReq (ISId.s1 0) (CertList.cons 12 (Cert.splitOpt 1 [ISId.s2 0 false, ISId.s2 2 false] (CertList.cons 231 (Cert.splitReq (ISId.s4 9 false) (CertList.cons 999 (Cert.splitReq (ISId.s1 11) (CertList.cons 2022 (Cert.splitOpt 1 [ISId.s2 0 false, ISId.s2 3 false] (CertList.cons 399 (Cert.splitReq (ISId.s1 5) (CertList.cons 831 (Cert.splitReq (ISId.s4 21 true) (CertList.cons 1935 (Cert.splitReq (ISId.s4 0 true) (CertList.cons 1854 (Cert.splitReq (ISId.s4 5 false) (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.cons 103 (Cert.splitReq (ISId.s4 19 true) (CertList.cons 487 (Cert.splitOpt 1 [ISId.s2 1 false, ISId.s2 3 false] (CertList.cons 399 (Cert.splitReq (ISId.s1 5) (CertList.cons 831 (Cert.splitOpt 1 [ISId.s2 1 false, ISId.s2 10 false] (CertList.cons 2023 (Cert.splitReq (ISId.s1 12) (CertList.cons 1996 (Cert.splitReq (ISId.s4 11 false) (CertList.cons 1935 (Cert.splitReq (ISId.s4 0 true) (CertList.cons 1854 (Cert.splitReq (ISId.s4 13 false) (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil)))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil)))) (CertList.nil))) (CertList.cons 1120 (Cert.splitReq (ISId.s1 15) (CertList.cons 1840 (Cert.splitReq (ISId.s1 17) (CertList.cons 384 (Cert.splitReq (ISId.s4 11 true) (CertList.cons 225 (Cert.splitReq (ISId.s4 15 false) (CertList.nil)) (CertList.nil))) (CertList.cons 448 (Cert.splitReq (ISId.s4 11 true) (CertList.nil)) (CertList.nil)))) (CertList.nil))) (CertList.cons 1136 (Cert.splitReq (ISId.s1 15) (CertList.cons 1840 (Cert.splitReq (ISId.s1 16) (CertList.cons 1216 (Cert.splitReq (ISId.s4 9 true) (CertList.cons 1048 (Cert.splitReq (ISId.s1 0) (CertList.cons 25 (Cert.splitReq (ISId.s4 15 false) (CertList.cons 496 (Cert.splitReq (ISId.s1 9) (CertList.cons 508 (Cert.splitReq (ISId.s4 11 true) (CertList.cons 193 (Cert.splitReq (ISId.s4 16 false) (CertList.cons 961 (Cert.splitReq (ISId.s1 18) (CertList.cons 769 (Cert.splitOpt 4 [ISId.s5 0, ISId.s5 7] (CertList.cons 121 (Cert.splitReq (ISId.s1 2) (CertList.cons 103 (Cert.splitReq (ISId.s4 8 false) (CertList.cons 499 (Cert.splitReq (ISId.s1 10) (CertList.cons 2035 (Cert.splitOpt 2 [ISId.s3 1, ISId.s3 2] (CertList.cons 455 (Cert.splitReq (ISId.s1 4) (CertList.cons 415 (Cert.splitReq (ISId.s4 3 false) (CertList.cons 775 (Cert.splitOpt 2 [ISId.s3 1, ISId.s3 7] (CertList.cons 1148 (Cert.splitReq (ISId.s1 7) (CertList.cons 1663 (Cert.splitReq (ISId.s4 1 true) (CertList.cons 1852 (Cert.splitReq (ISId.s4 8 true) (CertList.cons 1804 (Cert.splitReq (ISId.s4 18 false) (CertList.nil)) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))) (CertList.nil))))

private def req1 : ISId → Bool
  | .s1 s => s.val != 0 | .s2 _ _ => true | .s3 _ => true | .s4 _ _ => true | .s5 _ => false
private def bud1 : Fin 5 → ℕ | 4 => 1 | _ => 99

private def req4 : ISId → Bool
  | .s1 _ => true | .s4 _ _ => true | _ => false
private def bud4 : Fin 5 → ℕ | 2 => 2 | _ => 99

private def req2 : ISId → Bool
  | .s1 _ => true | .s2 _ _ => true | .s3 _ => true | .s5 _ => true | .s4 _ _ => false
private def bud2 : Fin 5 → ℕ | 3 => 2 | _ => 99

private def req3 : ISId → Bool
  | .s1 _ => true | .s4 s f => !(s.val == 0 && f == false) | _ => false
private def bud3 : Fin 5 → ℕ | 1 => 1 | 2 => 1 | 4 => 1 | _ => 99

private lemma ok_cert1 :
    checkCert none req1 bud1 [] (candIS (.s1 0)) cert1 = true := by decide
private lemma ok_cert4 :
    checkCert none req4 bud4 [] (candIS (.s3 0)) cert4 = true := by decide
private lemma ok_cert2 :
    checkCert (some [207, 227, 387, 911, 999]) req2 bud2 [] (candIS (.s4 0 false)) cert2 = true := by decide
private lemma ok_cert3 :
    checkCert (some [1030, 1052, 1567, 1799, 1804]) req3 bud3 [] (candIS (.s4 0 false)) cert3 = true := by decide

private lemma cand_s1_0_mem : ∀ u ∈ candIS (.s1 0), is1_11 u 0 = true := by
  have h : ([12, 24, 25, 28] : List (Fin 2048)).all (fun u => is1_11 u 0) = true := by decide
  intro u hu
  exact List.all_eq_true.mp h u (by simpa [candIS, rot11] using hu)

private lemma cand_s3_0_mem : ∀ u ∈ candIS (.s3 0), is3_11 u 0 = true := by
  have h : ([48, 49, 56, 57, 112, 113, 120, 121] : List (Fin 2048)).all (fun u => is3_11 u 0) = true := by decide
  intro u hu
  exact List.all_eq_true.mp h u (by simpa [candIS, rot11] using hu)

private lemma cand_s4_0_mem : ∀ u ∈ candIS (.s4 0 false), is4_11 u (0, false) = true := by
  have h : ([48, 49, 96, 97, 112, 113] : List (Fin 2048)).all (fun u => is4_11 u (0, false)) = true := by decide
  intro u hu
  exact List.all_eq_true.mp h u (by simpa [candIS, rot11] using hu)

/- ### Universal 5-vertex `(TB)`-unsatisfiable core across all 22 rotations -/

private def edge11 (x y : Fin 2048) (r : Fin 11) : Bool :=
  (ones11 x &&& zeros11 y).testBit r.val

private def poss11 (x y : Fin 2048) : List (Fin 11) :=
  (List.finRange 11).filter (fun r => edge11 x y r)

private def between11 (u v w : Fin 11) : Bool :=
  decide ((u ≤ w ∧ w ≤ v) ∨ (v ≤ w ∧ w ≤ u))

private def isCore5TB (c1 c4 c2 c3 c0 : Fin 2048) : Bool :=
  c1 != c4 && c4 != c2 && c2 != c3 && c3 != c0 &&
  (poss11 c4 c1).isEmpty && (poss11 c2 c4).isEmpty &&
  (poss11 c3 c2).isEmpty && (poss11 c0 c3).isEmpty &&
  (poss11 c4 c3).all (fun r =>
    ((poss11 c1 c4).all fun a14 => (poss11 c1 c3).all fun a13 => !between11 a14 r a13) ||
    ((poss11 c3 c0).all fun a30 => (poss11 c4 c0).all fun a40 => !between11 r a30 a40))

private def core5Vec : Fin 5 → Fin 2048
  | ⟨0, _⟩ => 207
  | ⟨1, _⟩ => 227
  | ⟨2, _⟩ => 387
  | ⟨3, _⟩ => 911
  | ⟨4, _⟩ => 999

private def perms6 : List (Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5) :=
  [(4, 3, 0, 1, 2), (4, 1, 2, 3, 0), (2, 3, 4, 1, 0),
   (2, 1, 0, 3, 4), (0, 3, 2, 1, 4), (0, 1, 4, 3, 2)]

private lemma core5_all_rot_tb :
    ∀ k : Fin 22, perms6.any (fun p =>
      isCore5TB (rot11 (core5Vec p.1) k.val) (rot11 (core5Vec p.2.1) k.val)
        (rot11 (core5Vec p.2.2.1) k.val) (rot11 (core5Vec p.2.2.2.1) k.val)
        (rot11 (core5Vec p.2.2.2.2) k.val)) = true := by
  decide

private lemma core5_self_mem :
    ∀ i : Fin 5, core5Vec i ∈ ([207, 227, 387, 911, 999] : List (Fin 2048)) := by decide

private lemma refl11_core5_mem :
    ∀ i : Fin 5, refl11 (core5Vec i) ∈ ([207, 227, 387, 911, 999] : List (Fin 2048)) := by decide

private lemma rot11_5_core5_mem :
    ∀ i : Fin 5, rot11 (core5Vec i) 5 ∈ ([1030, 1052, 1567, 1799, 1804] : List (Fin 2048)) := by decide

private lemma refl11_rot11_17_core5_mem :
    ∀ i : Fin 5, refl11 (rot11 (core5Vec i) 17) ∈ ([1030, 1052, 1567, 1799, 1804] : List (Fin 2048)) := by decide

private lemma edge11_of_lt {N : ℕ} (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (code : Fin N → Fin 2048)
    (hbit : ∀ (j : Fin N) (t : ℕ), bit11 (code j) t = bstar 11 N a j t)
    {x y : Fin N} (hxy : x < y) :
    edge11 (code x) (code y) (a x y) = true := by
  have hL := bstar_left 11 N a hNZ hWAL (by omega) hxy
  have hR := bstar_right 11 N a hNZ hWAR (by omega) hxy
  unfold edge11
  simp only [Nat.testBit_and, ones11_testBit, zeros11_testBit, (a x y).isLt, ↓reduceIte,
    hbit, hL.1, hL.2, hR.1, hR.2]
  rfl

private lemma mem_poss11_of_lt {N : ℕ} (a : Fin N → Fin N → Fin 11)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (code : Fin N → Fin 2048)
    (hbit : ∀ (j : Fin N) (t : ℕ), bit11 (code j) t = bstar 11 N a j t)
    {x y : Fin N} (hxy : x < y) :
    a x y ∈ poss11 (code x) (code y) := by
  rw [poss11, List.mem_filter]
  exact ⟨List.mem_finRange _, edge11_of_lt a hNZ hWAR hWAL code hbit hxy⟩

private lemma core5_tb_unsat11 {N : ℕ} (a : Fin N → Fin N → Fin 11)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (code : Fin N → Fin 2048)
    (hbit : ∀ (j : Fin N) (t : ℕ), bit11 (code j) t = bstar 11 N a j t)
    (c1 c4 c2 c3 c0 : Fin 2048)
    (hcheck : isCore5TB c1 c4 c2 c3 c0 = true)
    {v1 v4 v2 v3 v0 : Fin N}
    (hv1 : code v1 = c1) (hv4 : code v4 = c4) (hv2 : code v2 = c2)
    (hv3 : code v3 = c3) (hv0 : code v0 = c0) : False := by
  unfold isCore5TB at hcheck
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.isEmpty_iff] at hcheck
  have hlt_of : ∀ {x y : Fin N} {cx cy : Fin 2048},
      code x = cx → code y = cy → cx ≠ cy → poss11 cy cx = [] → x < y := by
    intro x y cx cy hx hy hne hemp
    have hne' : x ≠ y := fun h => hne (by rw [← hx, ← hy, h])
    rcases lt_or_gt_of_ne hne' with h | h
    · exact h
    · have hm := mem_poss11_of_lt a hNZ hWAR hWAL code hbit h
      rw [hx, hy, hemp] at hm
      simp at hm
  have h14 : v1 < v4 := hlt_of hv1 hv4 hcheck.1.1.1.1.1.1.1.1 hcheck.1.1.1.1.2
  have h42 : v4 < v2 := hlt_of hv4 hv2 hcheck.1.1.1.1.1.1.1.2 hcheck.1.1.1.2
  have h23 : v2 < v3 := hlt_of hv2 hv3 hcheck.1.1.1.1.1.1.2 hcheck.1.1.2
  have h30 : v3 < v0 := hlt_of hv3 hv0 hcheck.1.1.1.1.1.2 hcheck.1.2
  have h43 : v4 < v3 := lt_trans h42 h23
  have h13 : v1 < v3 := lt_trans h14 h43
  have h40 : v4 < v0 := lt_trans h43 h30
  have hm43 : a v4 v3 ∈ poss11 c4 c3 := by
    rw [← hv4, ← hv3]; exact mem_poss11_of_lt a hNZ hWAR hWAL code hbit h43
  have hm14 : a v1 v4 ∈ poss11 c1 c4 := by
    rw [← hv1, ← hv4]; exact mem_poss11_of_lt a hNZ hWAR hWAL code hbit h14
  have hm13 : a v1 v3 ∈ poss11 c1 c3 := by
    rw [← hv1, ← hv3]; exact mem_poss11_of_lt a hNZ hWAR hWAL code hbit h13
  have hm30 : a v3 v0 ∈ poss11 c3 c0 := by
    rw [← hv3, ← hv0]; exact mem_poss11_of_lt a hNZ hWAR hWAL code hbit h30
  have hm40 : a v4 v0 ∈ poss11 c4 c0 := by
    rw [← hv4, ← hv0]; exact mem_poss11_of_lt a hNZ hWAR hWAL code hbit h40
  have hall := List.all_eq_true.mp hcheck.2 (a v4 v3) hm43
  simp only [Bool.or_eq_true] at hall
  rcases hall with hleft | hright
  · have hb := List.all_eq_true.mp (List.all_eq_true.mp hleft (a v1 v4) hm14) (a v1 v3) hm13
    simp only [Bool.not_eq_true', between11, decide_eq_false_iff_not] at hb
    exact hb (hTB v1 v4 v3 h14 h43)
  · have hb := List.all_eq_true.mp (List.all_eq_true.mp hright (a v3 v0) hm30) (a v4 v0) hm40
    simp only [Bool.not_eq_true', between11, decide_eq_false_iff_not] at hb
    exact hb (hTB v4 v3 v0 h43 h30)

private lemma core5_rot_tb_unsat {N : ℕ} (a : Fin N → Fin N → Fin 11)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10))
    (code : Fin N → Fin 2048)
    (hbit : ∀ (j : Fin N) (t : ℕ), bit11 (code j) t = bstar 11 N a j t)
    (k : Fin 22)
    (hmem : ∀ i : Fin 5, rot11 (core5Vec i) k.val ∈ Finset.univ.image code) : False := by
  have hex := List.any_eq_true.mp (core5_all_rot_tb k)
  rcases hex with ⟨⟨i1, i4, i2, i3, i0⟩, _, hchk⟩
  rcases Finset.mem_image.mp (hmem i1) with ⟨v1, _, hv1⟩
  rcases Finset.mem_image.mp (hmem i4) with ⟨v4, _, hv4⟩
  rcases Finset.mem_image.mp (hmem i2) with ⟨v2, _, hv2⟩
  rcases Finset.mem_image.mp (hmem i3) with ⟨v3, _, hv3⟩
  rcases Finset.mem_image.mp (hmem i0) with ⟨v0, _, hv0⟩
  exact core5_tb_unsat11 a hTB hNZ hWAR hWAL code hbit _ _ _ _ _ hchk hv1 hv4 hv2 hv3 hv0

/- ### Symmetry invariance of `S1..S5` and `Comp1` 27-clique elimination -/

private def sumIS1 (C : Finset (Fin 2048)) : ℕ :=
  ∑ s : Fin 22, (C.filter (fun m => is1_11 m s = true)).card
private def sumIS2 (C : Finset (Fin 2048)) : ℕ :=
  ∑ sf : Fin 22 × Bool, (C.filter (fun m => is2_11 m sf = true)).card
private def sumIS3 (C : Finset (Fin 2048)) : ℕ :=
  ∑ s : Fin 22, (C.filter (fun m => is3_11 m s = true)).card
private def sumIS4 (C : Finset (Fin 2048)) : ℕ :=
  ∑ sf : Fin 22 × Bool, (C.filter (fun m => is4_11 m sf = true)).card
private def sumIS5 (C : Finset (Fin 2048)) : ℕ :=
  ∑ s : Fin 22, (C.filter (fun m => is5_11 m s = true)).card

private lemma card_image_filter_eq {α : Type*} [DecidableEq α]
    (C : Finset α) (f : α → α) (hf : Function.Injective f) (P Q : α → Bool)
    (hPQ : ∀ m : α, P (f m) = Q m) :
    ((C.image f).filter (fun m => P m = true)).card = (C.filter (fun m => Q m = true)).card := by
  have heq : (C.image f).filter (fun m => P m = true) = (C.filter (fun m => Q m = true)).image f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨m, hm, rfl⟩, hP⟩
      exact ⟨m, ⟨hm, by rwa [← hPQ]⟩, rfl⟩
    · rintro ⟨m, ⟨hm, hQ⟩, rfl⟩
      exact ⟨⟨m, hm, rfl⟩, by rwa [hPQ]⟩
  rw [heq, Finset.card_image_of_injective _ hf]

private def permAdd22 (k : ℕ) : Equiv.Perm (Fin 22) where
  toFun s := ⟨(s.val + k) % 22, Nat.mod_lt _ (by omega)⟩
  invFun s := ⟨(s.val + 22 - k % 22) % 22, Nat.mod_lt _ (by omega)⟩
  left_inv s := by apply Fin.ext; dsimp only; omega
  right_inv s := by apply Fin.ext; dsimp only; omega

private def permSub22 (c : ℕ) : Equiv.Perm (Fin 22) where
  toFun s := ⟨(c + 22 - s.val) % 22, Nat.mod_lt _ (by omega)⟩
  invFun s := ⟨(c + 22 - s.val) % 22, Nat.mod_lt _ (by omega)⟩
  left_inv s := by apply Fin.ext; dsimp only; omega
  right_inv s := by apply Fin.ext; dsimp only; omega

private def permAdd22Bool (k : ℕ) : Equiv.Perm (Fin 22 × Bool) where
  toFun sf := (permAdd22 k sf.1, sf.2)
  invFun sf := ((permAdd22 k).symm sf.1, sf.2)
  left_inv sf := by
    rcases sf with ⟨s, f⟩
    ext
    · dsimp [permAdd22]; omega
    · rfl
  right_inv sf := by
    rcases sf with ⟨s, f⟩
    ext
    · dsimp [permAdd22]; omega
    · rfl

private def permRefl22Bool : Equiv.Perm (Fin 22 × Bool) where
  toFun sf := (permSub22 0 sf.1, !sf.2)
  invFun sf := (permSub22 0 sf.1, !sf.2)
  left_inv sf := by
    rcases sf with ⟨s, f⟩
    ext
    · dsimp [permSub22]; omega
    · simp
  right_inv sf := by
    rcases sf with ⟨s, f⟩
    ext
    · dsimp [permSub22]; omega
    · simp

private lemma sumIS_rot11 (C : Finset (Fin 2048)) (k : ℕ) :
    sumIS1 (C.image (fun m => rot11 m k)) = sumIS1 C ∧
    sumIS2 (C.image (fun m => rot11 m k)) = sumIS2 C ∧
    sumIS3 (C.image (fun m => rot11 m k)) = sumIS3 C ∧
    sumIS4 (C.image (fun m => rot11 m k)) = sumIS4 C ∧
    sumIS5 (C.image (fun m => rot11 m k)) = sumIS5 C := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold sumIS1
    refine Fintype.sum_equiv (permAdd22 k) _ _ fun s =>
      card_image_filter_eq C _ (rot11_inj k) _ _ fun m => is1_11_rot11 m k s
  · unfold sumIS2
    refine Fintype.sum_equiv (permAdd22Bool k) _ _ fun sf =>
      card_image_filter_eq C _ (rot11_inj k) _ _ fun m => is2_11_rot11 m k sf
  · unfold sumIS3
    refine Fintype.sum_equiv (permAdd22 k) _ _ fun s =>
      card_image_filter_eq C _ (rot11_inj k) _ _ fun m => is3_11_rot11 m k s
  · unfold sumIS4
    refine Fintype.sum_equiv (permAdd22Bool k) _ _ fun sf =>
      card_image_filter_eq C _ (rot11_inj k) _ _ fun m => is4_11_rot11 m k sf
  · unfold sumIS5
    refine Fintype.sum_equiv (permAdd22 k) _ _ fun s =>
      card_image_filter_eq C _ (rot11_inj k) _ _ fun m => is5_11_rot11 m k s

private lemma sumIS_refl11 (C : Finset (Fin 2048)) :
    sumIS1 (C.image refl11) = sumIS1 C ∧
    sumIS2 (C.image refl11) = sumIS2 C ∧
    sumIS3 (C.image refl11) = sumIS3 C ∧
    sumIS4 (C.image refl11) = sumIS4 C ∧
    sumIS5 (C.image refl11) = sumIS5 C := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold sumIS1
    refine Fintype.sum_equiv (permSub22 7) _ _ fun s =>
      card_image_filter_eq C refl11 refl11_inj _ _ fun m => is1_11_refl11 m s
  · unfold sumIS2
    refine Fintype.sum_equiv permRefl22Bool _ _ fun sf =>
      card_image_filter_eq C refl11 refl11_inj _ _ fun m => is2_11_refl11 m sf
  · unfold sumIS3
    refine Fintype.sum_equiv (permSub22 5) _ _ fun s =>
      card_image_filter_eq C refl11 refl11_inj _ _ fun m => is3_11_refl11 m s
  · unfold sumIS4
    refine Fintype.sum_equiv permRefl22Bool _ _ fun sf =>
      card_image_filter_eq C refl11 refl11_inj _ _ fun m => is4_11_refl11 m sf
  · unfold sumIS5
    refine Fintype.sum_equiv (permSub22 11) _ _ fun s =>
      card_image_filter_eq C refl11 refl11_inj _ _ fun m => is5_11_refl11 m s

private lemma clique_rot11 {C : Finset (Fin 2048)}
    (hval : ∀ m ∈ C, valid11 m.val = true)
    (hcliq : ∀ m₁ ∈ C, ∀ m₂ ∈ C, m₁ ≠ m₂ → compat11 m₁ m₂ = true) (k : ℕ) :
    (∀ m ∈ C.image (fun m => rot11 m k), valid11 m.val = true) ∧
    (∀ m₁ ∈ C.image (fun m => rot11 m k), ∀ m₂ ∈ C.image (fun m => rot11 m k),
      m₁ ≠ m₂ → compat11 m₁ m₂ = true) := by
  refine ⟨?_, ?_⟩
  · intro m hm; rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩; exact valid11_rot11 x k (hval x hx)
  · intro m₁ hm₁ m₂ hm₂ hne
    rcases Finset.mem_image.mp hm₁ with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hm₂ with ⟨y, hy, rfl⟩
    exact compat11_rot11 x y k (hcliq x hx y hy fun hxy => hne (congrArg (fun z => rot11 z k) hxy))

private lemma clique_refl11 {C : Finset (Fin 2048)}
    (hval : ∀ m ∈ C, valid11 m.val = true)
    (hcliq : ∀ m₁ ∈ C, ∀ m₂ ∈ C, m₁ ≠ m₂ → compat11 m₁ m₂ = true) :
    (∀ m ∈ C.image refl11, valid11 m.val = true) ∧
    (∀ m₁ ∈ C.image refl11, ∀ m₂ ∈ C.image refl11, m₁ ≠ m₂ → compat11 m₁ m₂ = true) := by
  refine ⟨?_, ?_⟩
  · intro m hm; rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩; exact valid11_refl11 x (hval x hx)
  · intro m₁ hm₁ m₂ hm₂ hne
    rcases Finset.mem_image.mp hm₁ with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hm₂ with ⟨y, hy, rfl⟩
    exact compat11_refl11 x y (hcliq x hx y hy fun hxy => hne (congrArg refl11 hxy))

private lemma clique_pt_bounds {C : Finset (Fin 2048)}
    (hval : ∀ m ∈ C, valid11 m.val = true)
    (hcliq : ∀ m₁ ∈ C, ∀ m₂ ∈ C, m₁ ≠ m₂ → compat11 m₁ m₂ = true) :
    (∀ s : Fin 22, (C.filter (fun m => is1_11 m s = true)).card ≤ 1) ∧
    (∀ sf : Fin 22 × Bool, (C.filter (fun m => is2_11 m sf = true)).card ≤ 1) ∧
    (∀ s : Fin 22, (C.filter (fun m => is3_11 m s = true)).card ≤ 1) ∧
    (∀ sf : Fin 22 × Bool, (C.filter (fun m => is4_11 m sf = true)).card ≤ 1) ∧
    (∀ s : Fin 22, (C.filter (fun m => is5_11 m s = true)).card ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s; exact card_filter_le_one_of_clique C (fun m => is1_11 m s) fun x hx y hy hx1 hy1 => by
      by_contra hne; have hc := hcliq x hx y hy hne; have hi := is1_11_indep s x y (hval x hx) (hval y hy) hx1 hy1
      rw [hc] at hi; simp at hi
  · intro sf; exact card_filter_le_one_of_clique C (fun m => is2_11 m sf) fun x hx y hy hx2 hy2 => by
      by_contra hne; have hc := hcliq x hx y hy hne; have hi := is2_11_indep sf x y (hval x hx) (hval y hy) hx2 hy2
      rw [hc] at hi; simp at hi
  · intro s; exact card_filter_le_one_of_clique C (fun m => is3_11 m s) fun x hx y hy hx3 hy3 => by
      by_contra hne; have hc := hcliq x hx y hy hne; have hi := is3_11_indep s x y (hval x hx) (hval y hy) hx3 hy3
      rw [hc] at hi; simp at hi
  · intro sf; exact card_filter_le_one_of_clique C (fun m => is4_11 m sf) fun x hx y hy hx4 hy4 => by
      by_contra hne; have hc := hcliq x hx y hy hne; have hi := is4_11_indep sf x y (hval x hx) (hval y hy) hx4 hy4
      rw [hc] at hi; simp at hi
  · intro s; exact card_filter_le_one_of_clique C (fun m => is5_11 m s) fun x hx y hy hx5 hy5 => by
      by_contra hne; have hc := hcliq x hx y hy hne; have hi := is5_11_indep s x y (hval x hx) (hval y hy) hx5 hy5
      rw [hc] at hi; simp at hi

private lemma hit_of_sum_eq {β : Type*} [Fintype β] [DecidableEq β]
    (C : Finset (Fin 2048)) (P : Fin 2048 → β → Bool)
    (hle : ∀ x : β, (C.filter (fun m => P m x = true)).card ≤ 1)
    (heq : ∑ x : β, (C.filter (fun m => P m x = true)).card = Fintype.card β) :
    ∀ x : β, ∃ m ∈ C, P m x = true := by
  intro x
  have h0 := card_unhit_le (fun y : β => (C.filter (fun m => P m y = true)).card) hle
  have hzero : (Finset.univ.filter (fun y : β => (C.filter (fun m => P m y = true)).card = 0)).card = 0 := by omega
  have hne : (C.filter (fun m => P m x = true)).card ≠ 0 := by
    intro hzx
    have hmem : x ∈ Finset.univ.filter (fun y : β => (C.filter (fun m => P m y = true)).card = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzx⟩
    have hpos := Finset.card_pos.mpr ⟨x, hmem⟩
    omega
  rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hne) with ⟨m, hm⟩
  exact ⟨m, (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩

private lemma hit_except_one_of_sum_eq {β : Type*} [Fintype β] [DecidableEq β]
    (C : Finset (Fin 2048)) (P : Fin 2048 → β → Bool) (x0 : β)
    (hle : ∀ x : β, (C.filter (fun m => P m x = true)).card ≤ 1)
    (hmiss : (C.filter (fun m => P m x0 = true)).card = 0)
    (heq : ∑ x : β, (C.filter (fun m => P m x = true)).card = Fintype.card β - 1) :
    ∀ x : β, x ≠ x0 → ∃ m ∈ C, P m x = true := by
  intro x hne0
  have h0 := card_unhit_le (fun y : β => (C.filter (fun m => P m y = true)).card) hle
  have hle1 : (Finset.univ.filter (fun y : β => (C.filter (fun m => P m y = true)).card = 0)).card ≤ 1 := by
    have hpos : 0 < Fintype.card β := Fintype.card_pos_iff.mpr ⟨x0⟩
    omega
  have hne : (C.filter (fun m => P m x = true)).card ≠ 0 := by
    intro hzx
    have hm0 : x0 ∈ Finset.univ.filter (fun y : β => (C.filter (fun m => P m y = true)).card = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmiss⟩
    have hmx : x ∈ Finset.univ.filter (fun y : β => (C.filter (fun m => P m y = true)).card = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzx⟩
    exact hne0 (Finset.card_le_one.mp hle1 x hmx x0 hm0)
  rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hne) with ⟨m, hm⟩
  exact ⟨m, (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩

private lemma opt_of_sum_ge {β : Type*} [Fintype β] [DecidableEq β]
    (C : Finset (Fin 2048)) (P : Fin 2048 → β → Bool) (budget : ℕ)
    (hle : ∀ x : β, (C.filter (fun m => P m x = true)).card ≤ 1)
    (hge : Fintype.card β ≤ ∑ x : β, (C.filter (fun m => P m x = true)).card + budget)
    (xs : List β) (hlen : xs.length = budget + 1) (hnd : xs.Nodup) :
    ∃ x ∈ xs, ∃ m ∈ C, P m x = true := by
  let U := Finset.univ.filter (fun y : β => (C.filter (fun m => P m y = true)).card = 0)
  have hU : U.card ≤ budget := by
    have h0 := card_unhit_le (fun y : β => (C.filter (fun m => P m y = true)).card) hle
    change U.card + ∑ x : β, (C.filter (fun m => P m x = true)).card ≤ Fintype.card β at h0
    omega
  have hxs : xs.toFinset.card = budget + 1 := by rw [List.toFinset_card_of_nodup hnd, hlen]
  have hnsub : ¬ (xs.toFinset ⊆ U) := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  rw [Finset.not_subset] at hnsub
  rcases hnsub with ⟨x, hx, hxU⟩
  have hne : (C.filter (fun m => P m x = true)).card ≠ 0 := by
    simpa [U] using hxU
  rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hne) with ⟨m, hm⟩
  exact ⟨x, List.mem_toFinset.mp hx, m, (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2⟩

private lemma opt_isid_of_grp {β : Type*} [Fintype β] [DecidableEq β]
    (C : Finset (Fin 2048)) (grp : Fin 5) (P : Fin 2048 → β → Bool)
    (ctor : β → ISId) (proj : ISId → β) (budget : ℕ)
    (hcp : ∀ id : ISId, idGrp id = grp → ctor (proj id) = id)
    (hcin : ∀ x : β, ∀ m : Fin 2048, inIS m (ctor x) = P m x)
    (hle : ∀ x : β, (C.filter (fun m => P m x = true)).card ≤ 1)
    (hge : Fintype.card β ≤ ∑ x : β, (C.filter (fun m => P m x = true)).card + budget)
    (ids : List ISId) (hlen : ids.length = budget + 1) (hnd : ids.Nodup)
    (hgrp : ∀ id ∈ ids, idGrp id = grp) :
    ∃ id ∈ ids, ∃ m ∈ C, inIS m id = true := by
  let xs : List β := ids.map proj
  have hxs_len : xs.length = budget + 1 := by simp [xs, hlen]
  have hxs_nd : xs.Nodup := by
    rw [List.nodup_map_iff_inj_on hnd]
    intro a ha b hb hab
    rw [← hcp a (hgrp a ha), ← hcp b (hgrp b hb), hab]
  rcases opt_of_sum_ge C P budget hle hge xs hxs_len hxs_nd with ⟨x, hx, m, hmC, hPm⟩
  rcases List.mem_map.mp hx with ⟨id, hid, rfl⟩
  refine ⟨id, hid, m, hmC, ?_⟩
  rw [← hcp id (hgrp id hid), hcin]
  exact hPm

private lemma hopt_all_groups (C : Finset (Fin 2048))
    (hval : ∀ m ∈ C, valid11 m.val = true)
    (hcliq : ∀ m₁ ∈ C, ∀ m₂ ∈ C, m₁ ≠ m₂ → compat11 m₁ m₂ = true)
    (bud : Fin 5 → ℕ)
    (hb0 : 22 ≤ sumIS1 C + bud 0) (hb1 : 44 ≤ sumIS2 C + bud 1)
    (hb2 : 22 ≤ sumIS3 C + bud 2) (hb3 : 44 ≤ sumIS4 C + bud 3)
    (hb4 : 22 ≤ sumIS5 C + bud 4) :
    ∀ (grp : Fin 5) (ids : List ISId),
      ids.length = bud grp + 1 → ids.Nodup → (∀ id ∈ ids, idGrp id = grp) →
      ∃ id ∈ ids, ∃ m ∈ C, inIS m id = true := by
  have hpt := clique_pt_bounds hval hcliq
  intro grp ids hlen hnd hgrp
  fin_cases grp
  · exact opt_isid_of_grp C 0 is1_11 ISId.s1 (fun | .s1 s => s | _ => 0) (bud 0)
      (fun id hid => by cases id <;> simp [idGrp] at hid ⊢) (fun _ _ => rfl)
      hpt.1 (by simpa [sumIS1] using hb0) ids hlen hnd hgrp
  · exact opt_isid_of_grp C 1 is2_11 (fun sf => ISId.s2 sf.1 sf.2) (fun | .s2 s f => (s, f) | _ => (0, false)) (bud 1)
      (fun id hid => by cases id <;> simp [idGrp] at hid ⊢) (fun _ _ => rfl)
      hpt.2.1 (by simpa [sumIS2] using hb1) ids hlen hnd hgrp
  · exact opt_isid_of_grp C 2 is3_11 ISId.s3 (fun | .s3 s => s | _ => 0) (bud 2)
      (fun id hid => by cases id <;> simp [idGrp] at hid ⊢) (fun _ _ => rfl)
      hpt.2.2.1 (by simpa [sumIS3] using hb2) ids hlen hnd hgrp
  · exact opt_isid_of_grp C 3 is4_11 (fun sf => ISId.s4 sf.1 sf.2) (fun | .s4 s f => (s, f) | _ => (0, false)) (bud 3)
      (fun id hid => by cases id <;> simp [idGrp] at hid ⊢) (fun _ _ => rfl)
      hpt.2.2.2.1 (by simpa [sumIS4] using hb3) ids hlen hnd hgrp
  · exact opt_isid_of_grp C 4 is5_11 ISId.s5 (fun | .s5 s => s | _ => 0) (bud 4)
      (fun id hid => by cases id <;> simp [idGrp] at hid ⊢) (fun _ _ => rfl)
      hpt.2.2.2.2 (by simpa [sumIS5] using hb4) ids hlen hnd hgrp

private lemma pull_rot11 {C : Finset (Fin 2048)} {x : Fin 2048} {k : ℕ}
    (hx : x ∈ C.image (fun m => rot11 m k)) : rot11 x (22 - k % 22) ∈ C := by
  rcases Finset.mem_image.mp hx with ⟨m, hmC, rfl⟩
  have heq : rot11 (rot11 m k) (22 - k % 22) = m := by
    rw [rot11_add, ← rot11_mod m (k + (22 - k % 22)),
        show (k + (22 - k % 22)) % 22 = 0 by omega]
    rfl
  rwa [heq]

private lemma comp1_case1_norm (C' : Finset (Fin 2048))
    (hval : ∀ m ∈ C', valid11 m.val = true)
    (hcliq : ∀ m₁ ∈ C', ∀ m₂ ∈ C', m₁ ≠ m₂ → compat11 m₁ m₂ = true)
    (hmiss0 : (C'.filter (fun m => is1_11 m 0 = true)).card = 0)
    (hs1 : sumIS1 C' = 21) (hs2 : sumIS2 C' = 44) (hs3 : sumIS3 C' = 22)
    (hs4 : sumIS4 C' = 44) (hs5 : sumIS5 C' = 21) : False := by
  have hpt' := clique_pt_bounds hval hcliq
  have hexcl : ∀ u ∈ candIS (.s1 0), u ∉ C' := by
    intro u hu huC
    have hpos : 0 < (C'.filter (fun m => is1_11 m 0 = true)).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huC, cand_s1_0_mem u hu⟩⟩
    omega
  have hreq : ∀ id : ISId, req1 id = true → ∃ m ∈ C', inIS m id = true := by
    intro id hid
    cases id with
    | s1 s =>
      have hne : s ≠ 0 := by intro heq; subst heq; simp [req1] at hid
      exact hit_except_one_of_sum_eq C' is1_11 0 hpt'.1 hmiss0
        (by rw [← sumIS1, hs1, Fintype.card_fin]) s hne
    | s2 s f =>
      exact hit_of_sum_eq C' is2_11 hpt'.2.1
        (by rw [← sumIS2, hs2, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]) (s, f)
    | s3 s =>
      exact hit_of_sum_eq C' is3_11 hpt'.2.2.1
        (by rw [← sumIS3, hs3, Fintype.card_fin]) s
    | s4 s f =>
      exact hit_of_sum_eq C' is4_11 hpt'.2.2.2.1
        (by rw [← sumIS4, hs4, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]) (s, f)
    | s5 _ => simp [req1] at hid
  have hopt := hopt_all_groups C' hval hcliq bud1
    (by rw [hs1]; decide) (by rw [hs2]; decide) (by rw [hs3]; decide)
    (by rw [hs4]; decide) (by rw [hs5]; decide)
  exact checkCert_sound C' hval hcliq none req1 bud1 hreq hopt [] (candIS (.s1 0))
    (by simp) hexcl cert1 ok_cert1

private lemma comp1_case1 {C1 : Finset (Fin 2048)}
    (hval : ∀ m ∈ C1, valid11 m.val = true)
    (hcliq : ∀ m₁ ∈ C1, ∀ m₂ ∈ C1, m₁ ≠ m₂ → compat11 m₁ m₂ = true)
    (hs1 : sumIS1 C1 = 21) (hs2 : sumIS2 C1 = 44) (hs3 : sumIS3 C1 = 22)
    (hs4 : sumIS4 C1 = 44) (hs5 : sumIS5 C1 = 21) : False := by
  rcases exists_unhit_of_sum_lt (fun s : Fin 22 => (C1.filter (fun m => is1_11 m s = true)).card)
      (by rw [← sumIS1, hs1, Fintype.card_fin]; decide) with ⟨s0, hs0⟩
  have hcl' := clique_rot11 hval hcliq s0.val
  have hsum' := sumIS_rot11 C1 s0.val
  have hmiss0 : ((C1.image (fun m => rot11 m s0.val)).filter (fun m => is1_11 m 0 = true)).card = 0 := by
    have h := card_image_filter_eq C1 (fun m => rot11 m s0.val) (rot11_inj s0.val)
      (fun m => is1_11 m 0) (fun m => is1_11 m s0) fun m => by rw [is1_11_rot11]; simp [fin22_mod_self]
    rwa [h]
  exact comp1_case1_norm (C1.image (fun m => rot11 m s0.val)) hcl'.1 hcl'.2 hmiss0
    (hsum'.1.trans hs1) (hsum'.2.1.trans hs2) (hsum'.2.2.1.trans hs3)
    (hsum'.2.2.2.1.trans hs4) (hsum'.2.2.2.2.trans hs5)

private lemma comp1_case2_norm (C' : Finset (Fin 2048))
    (hval : ∀ m ∈ C', valid11 m.val = true)
    (hcliq : ∀ m₁ ∈ C', ∀ m₂ ∈ C', m₁ ≠ m₂ → compat11 m₁ m₂ = true)
    (hmiss0 : (C'.filter (fun m => is4_11 m (0, false) = true)).card = 0)
    (hs1 : sumIS1 C' = 22) (hs2 : sumIS2 C' = 44) (hs3 : sumIS3 C' = 22)
    (hs4 : sumIS4 C' = 42) (hs5 : sumIS5 C' = 22) :
    ∀ t ∈ ([207, 227, 387, 911, 999] : List (Fin 2048)), t ∈ C' := by
  have hpt' := clique_pt_bounds hval hcliq
  have hexcl : ∀ u ∈ candIS (.s4 0 false), u ∉ C' := by
    intro u hu huC
    have hpos : 0 < (C'.filter (fun m => is4_11 m (0, false) = true)).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huC, cand_s4_0_mem u hu⟩⟩
    omega
  have hreq : ∀ id : ISId, req2 id = true → ∃ m ∈ C', inIS m id = true := by
    intro id hid
    cases id with
    | s1 s =>
      exact hit_of_sum_eq C' is1_11 hpt'.1 (by rw [← sumIS1, hs1, Fintype.card_fin]) s
    | s2 s f =>
      exact hit_of_sum_eq C' is2_11 hpt'.2.1
        (by rw [← sumIS2, hs2, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]) (s, f)
    | s3 s =>
      exact hit_of_sum_eq C' is3_11 hpt'.2.2.1 (by rw [← sumIS3, hs3, Fintype.card_fin]) s
    | s4 _ _ => simp [req2] at hid
    | s5 s =>
      exact hit_of_sum_eq C' is5_11 hpt'.2.2.2.2 (by rw [← sumIS5, hs5, Fintype.card_fin]) s
  have hopt := hopt_all_groups C' hval hcliq bud2
    (by rw [hs1]; decide) (by rw [hs2]; decide) (by rw [hs3]; decide)
    (by rw [hs4]; decide) (by rw [hs5]; decide)
  exact checkCert_sound C' hval hcliq (some [207, 227, 387, 911, 999]) req2 bud2 hreq hopt
    [] (candIS (.s4 0 false)) (by simp) hexcl cert2 ok_cert2

private lemma comp1_case2 {C1 : Finset (Fin 2048)}
    (hval : ∀ m ∈ C1, valid11 m.val = true)
    (hcliq : ∀ m₁ ∈ C1, ∀ m₂ ∈ C1, m₁ ≠ m₂ → compat11 m₁ m₂ = true)
    (hs1 : sumIS1 C1 = 22) (hs2 : sumIS2 C1 = 44) (hs3 : sumIS3 C1 = 22)
    (hs4 : sumIS4 C1 = 42) (hs5 : sumIS5 C1 = 22) :
    ∃ k : Fin 22, ∀ i : Fin 5, rot11 (core5Vec i) k.val ∈ C1 := by
  rcases exists_unhit_of_sum_lt (fun sf : Fin 22 × Bool => (C1.filter (fun m => is4_11 m sf = true)).card)
      (by rw [← sumIS4, hs4, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; decide) with ⟨⟨s0, f0⟩, hsf0⟩
  let Crot := C1.image (fun m => rot11 m s0.val)
  have hclR := clique_rot11 hval hcliq s0.val
  have hsumR := sumIS_rot11 C1 s0.val
  refine ⟨⟨(22 - s0.val % 22) % 22, Nat.mod_lt _ (by omega)⟩, fun i => ?_⟩
  rw [rot11_mod]
  apply pull_rot11
  cases f0
  · have hmiss0 : (Crot.filter (fun m => is4_11 m (0, false) = true)).card = 0 := by
      have h := card_image_filter_eq C1 (fun m => rot11 m s0.val) (rot11_inj s0.val)
        (fun m => is4_11 m (0, false)) (fun m => is4_11 m (s0, false)) fun m => by
          rw [is4_11_rot11]; simp [fin22_mod_self]
      rwa [h]
    have hcore := comp1_case2_norm Crot hclR.1 hclR.2 hmiss0
      (hsumR.1.trans hs1) (hsumR.2.1.trans hs2) (hsumR.2.2.1.trans hs3)
      (hsumR.2.2.2.1.trans hs4) (hsumR.2.2.2.2.trans hs5)
    exact hcore (core5Vec i) (core5_self_mem i)
  · have hclF := clique_refl11 hclR.1 hclR.2
    have hsumF := sumIS_refl11 Crot
    have hmiss0 : ((Crot.image refl11).filter (fun m => is4_11 m (0, false) = true)).card = 0 := by
      have h1 := card_image_filter_eq Crot refl11 refl11_inj
        (fun m => is4_11 m (0, false)) (fun m => is4_11 m (0, true)) fun m => by rw [is4_11_refl11]; simp
      have h2 := card_image_filter_eq C1 (fun m => rot11 m s0.val) (rot11_inj s0.val)
        (fun m => is4_11 m (0, true)) (fun m => is4_11 m (s0, true)) fun m => by
          rw [is4_11_rot11]; simp [fin22_mod_self]
      rwa [h1, h2]
    have hcore := comp1_case2_norm (Crot.image refl11) hclF.1 hclF.2 hmiss0
      (hsumF.1.trans (hsumR.1.trans hs1))
      (hsumF.2.1.trans (hsumR.2.1.trans hs2))
      (hsumF.2.2.1.trans (hsumR.2.2.1.trans hs3))
      (hsumF.2.2.2.1.trans (hsumR.2.2.2.1.trans hs4))
      (hsumF.2.2.2.2.trans (hsumR.2.2.2.2.trans hs5))
    have hrf := hcore (refl11 (core5Vec i)) (refl11_core5_mem i)
    rcases Finset.mem_image.mp hrf with ⟨z, hz, hzeq⟩
    rwa [← refl11_inj hzeq]

private lemma comp1_case3_norm (C' : Finset (Fin 2048))
    (hval : ∀ m ∈ C', valid11 m.val = true)
    (hcliq : ∀ m₁ ∈ C', ∀ m₂ ∈ C', m₁ ≠ m₂ → compat11 m₁ m₂ = true)
    (hmiss0 : (C'.filter (fun m => is4_11 m (0, false) = true)).card = 0)
    (hs1 : sumIS1 C' = 22) (hs2 : sumIS2 C' = 43) (hs3 : sumIS3 C' = 21)
    (hs4 : sumIS4 C' = 43) (hs5 : sumIS5 C' = 21) :
    ∀ t ∈ ([1030, 1052, 1567, 1799, 1804] : List (Fin 2048)), t ∈ C' := by
  have hpt' := clique_pt_bounds hval hcliq
  have hexcl : ∀ u ∈ candIS (.s4 0 false), u ∉ C' := by
    intro u hu huC
    have hpos : 0 < (C'.filter (fun m => is4_11 m (0, false) = true)).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huC, cand_s4_0_mem u hu⟩⟩
    omega
  have hreq : ∀ id : ISId, req3 id = true → ∃ m ∈ C', inIS m id = true := by
    intro id hid
    cases id with
    | s1 s =>
      exact hit_of_sum_eq C' is1_11 hpt'.1 (by rw [← sumIS1, hs1, Fintype.card_fin]) s
    | s2 _ _ => simp [req3] at hid
    | s3 _ => simp [req3] at hid
    | s4 s f =>
      have hne : (s, f) ≠ (0, false) := by intro heq; cases heq; simp [req3] at hid
      exact hit_except_one_of_sum_eq C' is4_11 (0, false) hpt'.2.2.2.1 hmiss0
        (by rw [← sumIS4, hs4, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]) (s, f) hne
    | s5 _ => simp [req3] at hid
  have hopt := hopt_all_groups C' hval hcliq bud3
    (by rw [hs1]; decide) (by rw [hs2]; decide) (by rw [hs3]; decide)
    (by rw [hs4]; decide) (by rw [hs5]; decide)
  exact checkCert_sound C' hval hcliq (some [1030, 1052, 1567, 1799, 1804]) req3 bud3 hreq hopt
    [] (candIS (.s4 0 false)) (by simp) hexcl cert3 ok_cert3

private lemma comp1_case3 {C1 : Finset (Fin 2048)}
    (hval : ∀ m ∈ C1, valid11 m.val = true)
    (hcliq : ∀ m₁ ∈ C1, ∀ m₂ ∈ C1, m₁ ≠ m₂ → compat11 m₁ m₂ = true)
    (hs1 : sumIS1 C1 = 22) (hs2 : sumIS2 C1 = 43) (hs3 : sumIS3 C1 = 21)
    (hs4 : sumIS4 C1 = 43) (hs5 : sumIS5 C1 = 21) :
    ∃ k : Fin 22, ∀ i : Fin 5, rot11 (core5Vec i) k.val ∈ C1 := by
  rcases exists_unhit_of_sum_lt (fun sf : Fin 22 × Bool => (C1.filter (fun m => is4_11 m sf = true)).card)
      (by rw [← sumIS4, hs4, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; decide) with ⟨⟨s0, f0⟩, hsf0⟩
  let Crot := C1.image (fun m => rot11 m s0.val)
  have hclR := clique_rot11 hval hcliq s0.val
  have hsumR := sumIS_rot11 C1 s0.val
  cases f0
  · have hmiss0 : (Crot.filter (fun m => is4_11 m (0, false) = true)).card = 0 := by
      have h := card_image_filter_eq C1 (fun m => rot11 m s0.val) (rot11_inj s0.val)
        (fun m => is4_11 m (0, false)) (fun m => is4_11 m (s0, false)) fun m => by
          rw [is4_11_rot11]; simp [fin22_mod_self]
      rwa [h]
    have hcore := comp1_case3_norm Crot hclR.1 hclR.2 hmiss0
      (hsumR.1.trans hs1) (hsumR.2.1.trans hs2) (hsumR.2.2.1.trans hs3)
      (hsumR.2.2.2.1.trans hs4) (hsumR.2.2.2.2.trans hs5)
    refine ⟨⟨(5 + (22 - s0.val % 22)) % 22, Nat.mod_lt _ (by omega)⟩, fun i => ?_⟩
    rw [rot11_mod, ← rot11_add]
    exact pull_rot11 (hcore (rot11 (core5Vec i) 5) (rot11_5_core5_mem i))
  · have hclF := clique_refl11 hclR.1 hclR.2
    have hsumF := sumIS_refl11 Crot
    have hmiss0 : ((Crot.image refl11).filter (fun m => is4_11 m (0, false) = true)).card = 0 := by
      have h1 := card_image_filter_eq Crot refl11 refl11_inj
        (fun m => is4_11 m (0, false)) (fun m => is4_11 m (0, true)) fun m => by rw [is4_11_refl11]; simp
      have h2 := card_image_filter_eq C1 (fun m => rot11 m s0.val) (rot11_inj s0.val)
        (fun m => is4_11 m (0, true)) (fun m => is4_11 m (s0, true)) fun m => by
          rw [is4_11_rot11]; simp [fin22_mod_self]
      rwa [h1, h2]
    have hcore := comp1_case3_norm (Crot.image refl11) hclF.1 hclF.2 hmiss0
      (hsumF.1.trans (hsumR.1.trans hs1))
      (hsumF.2.1.trans (hsumR.2.1.trans hs2))
      (hsumF.2.2.1.trans (hsumR.2.2.1.trans hs3))
      (hsumF.2.2.2.1.trans (hsumR.2.2.2.1.trans hs4))
      (hsumF.2.2.2.2.trans (hsumR.2.2.2.2.trans hs5))
    refine ⟨⟨(17 + (22 - s0.val % 22)) % 22, Nat.mod_lt _ (by omega)⟩, fun i => ?_⟩
    rw [rot11_mod, ← rot11_add]
    apply pull_rot11
    have hrf := hcore (refl11 (rot11 (core5Vec i) 17)) (refl11_rot11_17_core5_mem i)
    rcases Finset.mem_image.mp hrf with ⟨z, hz, hzeq⟩
    rwa [← refl11_inj hzeq]

private lemma comp1_case4_norm (C' : Finset (Fin 2048))
    (hval : ∀ m ∈ C', valid11 m.val = true)
    (hcliq : ∀ m₁ ∈ C', ∀ m₂ ∈ C', m₁ ≠ m₂ → compat11 m₁ m₂ = true)
    (hmiss0 : (C'.filter (fun m => is3_11 m 0 = true)).card = 0)
    (hs1 : sumIS1 C' = 22) (hs3 : sumIS3 C' = 20) (hs4 : sumIS4 C' = 44) : False := by
  have hpt' := clique_pt_bounds hval hcliq
  have hexcl : ∀ u ∈ candIS (.s3 0), u ∉ C' := by
    intro u hu huC
    have hpos : 0 < (C'.filter (fun m => is3_11 m 0 = true)).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huC, cand_s3_0_mem u hu⟩⟩
    omega
  have hreq : ∀ id : ISId, req4 id = true → ∃ m ∈ C', inIS m id = true := by
    intro id hid
    cases id with
    | s1 s =>
      exact hit_of_sum_eq C' is1_11 hpt'.1 (by rw [← sumIS1, hs1, Fintype.card_fin]) s
    | s2 _ _ => simp [req4] at hid
    | s3 _ => simp [req4] at hid
    | s4 s f =>
      exact hit_of_sum_eq C' is4_11 hpt'.2.2.2.1
        (by rw [← sumIS4, hs4, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]) (s, f)
    | s5 _ => simp [req4] at hid
  have hopt := hopt_all_groups C' hval hcliq bud4
    (by rw [hs1]; decide)
    (Nat.le_trans (by decide : 44 ≤ bud4 1) (Nat.le_add_left _ _))
    (by rw [hs3]; decide)
    (by rw [hs4]; decide)
    (Nat.le_trans (by decide : 22 ≤ bud4 4) (Nat.le_add_left _ _))
  exact checkCert_sound C' hval hcliq none req4 bud4 hreq hopt [] (candIS (.s3 0))
    (by simp) hexcl cert4 ok_cert4

private lemma comp1_case4 {C1 : Finset (Fin 2048)}
    (hval : ∀ m ∈ C1, valid11 m.val = true)
    (hcliq : ∀ m₁ ∈ C1, ∀ m₂ ∈ C1, m₁ ≠ m₂ → compat11 m₁ m₂ = true)
    (hs1 : sumIS1 C1 = 22) (hs3 : sumIS3 C1 = 20) (hs4 : sumIS4 C1 = 44) : False := by
  rcases exists_unhit_of_sum_lt (fun s : Fin 22 => (C1.filter (fun m => is3_11 m s = true)).card)
      (by rw [← sumIS3, hs3, Fintype.card_fin]; decide) with ⟨s0, hs0⟩
  have hcl' := clique_rot11 hval hcliq s0.val
  have hsum' := sumIS_rot11 C1 s0.val
  have hmiss0 : ((C1.image (fun m => rot11 m s0.val)).filter (fun m => is3_11 m 0 = true)).card = 0 := by
    have h := card_image_filter_eq C1 (fun m => rot11 m s0.val) (rot11_inj s0.val)
      (fun m => is3_11 m 0) (fun m => is3_11 m s0) fun m => by rw [is3_11_rot11]; simp [fin22_mod_self]
    rwa [h]
  exact comp1_case4_norm (C1.image (fun m => rot11 m s0.val)) hcl'.1 hcl'.2 hmiss0
    (hsum'.1.trans hs1) (hsum'.2.2.1.trans hs3) (hsum'.2.2.2.1.trans hs4)

private lemma comp1_27_has_core5 {C1 : Finset (Fin 2048)}
    (hval : ∀ m ∈ C1, valid11 m.val = true)
    (hcliq : ∀ m₁ ∈ C1, ∀ m₂ ∈ C1, m₁ ≠ m₂ → compat11 m₁ m₂ = true)
    (hcases :
      (sumIS1 C1 = 21 ∧ sumIS2 C1 = 44 ∧ sumIS3 C1 = 22 ∧ sumIS4 C1 = 44 ∧ sumIS5 C1 = 21) ∨
      (sumIS1 C1 = 22 ∧ sumIS2 C1 = 44 ∧ sumIS3 C1 = 22 ∧ sumIS4 C1 = 42 ∧ sumIS5 C1 = 22) ∨
      (sumIS1 C1 = 22 ∧ sumIS2 C1 = 43 ∧ sumIS3 C1 = 21 ∧ sumIS4 C1 = 43 ∧ sumIS5 C1 = 21) ∨
      (sumIS1 C1 = 22 ∧ sumIS3 C1 = 20 ∧ sumIS4 C1 = 44)) :
    ∃ k : Fin 22, ∀ i : Fin 5, rot11 (core5Vec i) k.val ∈ C1 := by
  rcases hcases with ⟨hs1, hs2, hs3, hs4, hs5⟩ | ⟨hs1, hs2, hs3, hs4, hs5⟩ |
      ⟨hs1, hs2, hs3, hs4, hs5⟩ | ⟨hs1, hs3, hs4⟩
  · exact False.elim (comp1_case1 hval hcliq hs1 hs2 hs3 hs4 hs5)
  · exact comp1_case2 hval hcliq hs1 hs2 hs3 hs4 hs5
  · exact comp1_case3 hval hcliq hs1 hs2 hs3 hs4 hs5
  · exact False.elim (comp1_case4 hval hcliq hs1 hs3 hs4)

private lemma slack_cases_arith (N c0 c1 c2 s1 s2 s3 s4 s5 w : ℕ)
    (hgt : 40 < N) (hsplit : N = c0 + c1 + c2)
    (hc0 : c0 ≤ 11) (hc2 : c2 ≤ 3)
    (hs1 : s1 ≤ 22) (hs2 : s2 ≤ 44) (hs3 : s3 ≤ 22) (hs4 : s4 ≤ 44) (hs5 : s5 ≤ 22)
    (hid1 : 2 * s1 + s3 + s4 = 4 * c1)
    (hid2 : s1 + s2 + s4 + s5 = 4 * c1 + s3)
    (hid3 : 2 * s5 + s3 = s4 + 4 * w) :
    (s1 = 21 ∧ s2 = 44 ∧ s3 = 22 ∧ s4 = 44 ∧ s5 = 21) ∨
    (s1 = 22 ∧ s2 = 44 ∧ s3 = 22 ∧ s4 = 42 ∧ s5 = 22) ∨
    (s1 = 22 ∧ s2 = 43 ∧ s3 = 21 ∧ s4 = 43 ∧ s5 = 21) ∨
    (s1 = 22 ∧ s3 = 20 ∧ s4 = 44) := by
  have hc1 : c1 = 27 := by omega
  by_cases h1 : s1 = 21
  · left
    exact ⟨h1, by omega, by omega, by omega, by omega⟩
  · by_cases h3 : s3 = 22
    · right; left
      exact ⟨by omega, by omega, h3, by omega, by omega⟩
    · by_cases h3' : s3 = 21
      · right; right; left
        exact ⟨by omega, by omega, h3', by omega, by omega⟩
      · right; right; right
        exact ⟨by omega, by omega, by omega⟩

private lemma comp0_card_le (C0 : Finset (Fin 2048))
    (hval : ∀ m ∈ C0, valid11 m.val = true)
    (hcliq : ∀ m₁ ∈ C0, ∀ m₂ ∈ C0, m₁ ≠ m₂ → compat11 m₁ m₂ = true)
    (hc0 : ∀ m ∈ C0, count22 (is0_w (word33 m.val)) 22 = 2) :
    C0.card ≤ 11 := by
  have h2 : 2 * C0.card = ∑ s : Fin 22, (C0.filter (fun m => is0_11 m s = true)).card := by
    calc 2 * C0.card = ∑ _m ∈ C0, 2 := by simp [mul_comm]
      _ = ∑ m ∈ C0, (Finset.univ.filter (fun s : Fin 22 => is0_11 m s = true)).card := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [card_filter_fin22 (is0_11 m) (is0_w (word33 m.val)) fun _ => rfl]
          exact (hc0 m hm).symm
      _ = ∑ s : Fin 22, (C0.filter (fun m => is0_11 m s = true)).card := sum_card_filter_comm C0 is0_11
  have hle : ∑ s : Fin 22, (C0.filter (fun m => is0_11 m s = true)).card ≤ 22 := by
    calc ∑ s : Fin 22, (C0.filter (fun m => is0_11 m s = true)).card
        ≤ ∑ _s : Fin 22, 1 := Finset.sum_le_sum fun s _ =>
          card_filter_le_one_of_clique C0 (fun m => is0_11 m s) fun x hx y hy hx0 hy0 => by
            by_contra hne
            have hc := hcliq x hx y hy hne
            have hi := is0_11_indep s x y (hval x hx) (hval y hy) hx0 hy0
            rw [hc] at hi; simp at hi
      _ = 22 := by simp
  omega

private lemma comp2_card_le (C2 : Finset (Fin 2048))
    (hval : ∀ m ∈ C2, valid11 m.val = true)
    (hcliq : ∀ m₁ ∈ C2, ∀ m₂ ∈ C2, m₁ ≠ m₂ → compat11 m₁ m₂ = true)
    (hc6 : ∀ m ∈ C2, count22 (is6_w (word33 m.val)) 22 = 6) :
    C2.card ≤ 3 := by
  have h6 : 6 * C2.card = ∑ s : Fin 22, (C2.filter (fun m => is6_11 m s = true)).card := by
    calc 6 * C2.card = ∑ _m ∈ C2, 6 := by simp [mul_comm]
      _ = ∑ m ∈ C2, (Finset.univ.filter (fun s : Fin 22 => is6_11 m s = true)).card := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [card_filter_fin22 (is6_11 m) (is6_w (word33 m.val)) fun _ => rfl]
          exact (hc6 m hm).symm
      _ = ∑ s : Fin 22, (C2.filter (fun m => is6_11 m s = true)).card := sum_card_filter_comm C2 is6_11
  have hle : ∑ s : Fin 22, (C2.filter (fun m => is6_11 m s = true)).card ≤ 22 := by
    calc ∑ s : Fin 22, (C2.filter (fun m => is6_11 m s = true)).card
        ≤ ∑ _s : Fin 22, 1 := Finset.sum_le_sum fun s _ =>
          card_filter_le_one_of_clique C2 (fun m => is6_11 m s) fun x hx y hy hx6 hy6 => by
            by_contra hne
            have hc := hcliq x hx y hy hne
            have hi := is6_11_indep s x y (hval x hx) (hval y hy) hx6 hy6
            rw [hc] at hi; simp at hi
      _ = 22 := by simp
  omega

private lemma comp1_bounds_and_ids (C1 : Finset (Fin 2048))
    (hval : ∀ m ∈ C1, valid11 m.val = true)
    (hcliq : ∀ m₁ ∈ C1, ∀ m₂ ∈ C1, m₁ ≠ m₂ → compat11 m₁ m₂ = true)
    (hc1 : ∀ m ∈ C1, count22 (is0_w (word33 m.val)) 22 = 0 ∧ count22 (is6_w (word33 m.val)) 22 = 0) :
    sumIS1 C1 ≤ 22 ∧ sumIS2 C1 ≤ 44 ∧ sumIS3 C1 ≤ 22 ∧ sumIS4 C1 ≤ 44 ∧ sumIS5 C1 ≤ 22 ∧
    2 * sumIS1 C1 + sumIS3 C1 + sumIS4 C1 = 4 * C1.card ∧
    sumIS1 C1 + sumIS2 C1 + sumIS4 C1 + sumIS5 C1 = 4 * C1.card + sumIS3 C1 ∧
    ∃ W : ℕ, 2 * sumIS5 C1 + sumIS3 C1 = sumIS4 C1 + 4 * W := by
  have hpt1 := clique_pt_bounds hval hcliq
  have hS1_le : sumIS1 C1 ≤ 22 := by
    calc sumIS1 C1 ≤ ∑ _s : Fin 22, 1 := Finset.sum_le_sum fun s _ => hpt1.1 s
      _ = 22 := by simp
  have hS2_le : sumIS2 C1 ≤ 44 := by
    calc sumIS2 C1 ≤ ∑ _sf : Fin 22 × Bool, 1 := Finset.sum_le_sum fun sf _ => hpt1.2.1 sf
      _ = 44 := by simp
  have hS3_le : sumIS3 C1 ≤ 22 := by
    calc sumIS3 C1 ≤ ∑ _s : Fin 22, 1 := Finset.sum_le_sum fun s _ => hpt1.2.2.1 s
      _ = 22 := by simp
  have hS4_le : sumIS4 C1 ≤ 44 := by
    calc sumIS4 C1 ≤ ∑ _sf : Fin 22 × Bool, 1 := Finset.sum_le_sum fun sf _ => hpt1.2.2.2.1 sf
      _ = 44 := by simp
  have hS5_le : sumIS5 C1 ≤ 22 := by
    calc sumIS5 C1 ≤ ∑ _s : Fin 22, 1 := Finset.sum_le_sum fun s _ => hpt1.2.2.2.2 s
      _ = 22 := by simp
  have hC1_pt : ∀ m ∈ C1,
      let c1 := count22 (is1_w (word33 m.val)) 22
      let c2 := count22 (is2_f (word33 m.val)) 22 + count22 (is2_t (word33 m.val)) 22
      let c3 := count22 (is3_w (word33 m.val)) 22
      let c4 := count22 (is4_f (word33 m.val)) 22 + count22 (is4_t (word33 m.val)) 22
      let c5 := count22 (is5_w (word33 m.val)) 22
      2 * c1 + c3 + c4 = 4 ∧ c1 + c2 + c4 + c5 = 4 + c3 ∧
        c4 ≤ 2 * c5 + c3 ∧ (2 * c5 + c3 - c4) % 4 = 0 := by
    intro m hm
    have hm0 := hc1 m hm
    rcases valid11_trichotomy m (hval m hm) with h0 | h6 | h1
    · omega
    · omega
    · exact h1.2.2
  have hsum1 : sumIS1 C1 = ∑ m ∈ C1, count22 (is1_w (word33 m.val)) 22 := by
    rw [sumIS1, ← sum_card_filter_comm C1 is1_11]
    exact Finset.sum_congr rfl fun m _ => card_filter_fin22 (is1_11 m) (is1_w (word33 m.val)) fun _ => rfl
  have hsum2 : sumIS2 C1 = ∑ m ∈ C1, (count22 (is2_f (word33 m.val)) 22 + count22 (is2_t (word33 m.val)) 22) := by
    rw [sumIS2, ← sum_card_filter_comm C1 is2_11]
    exact Finset.sum_congr rfl fun m _ =>
      card_filter_fin22_bool (is2_11 m) (is2_f (word33 m.val)) (is2_t (word33 m.val))
        (fun _ => rfl) (fun _ => rfl)
  have hsum3 : sumIS3 C1 = ∑ m ∈ C1, count22 (is3_w (word33 m.val)) 22 := by
    rw [sumIS3, ← sum_card_filter_comm C1 is3_11]
    exact Finset.sum_congr rfl fun m _ => card_filter_fin22 (is3_11 m) (is3_w (word33 m.val)) fun _ => rfl
  have hsum4 : sumIS4 C1 = ∑ m ∈ C1, (count22 (is4_f (word33 m.val)) 22 + count22 (is4_t (word33 m.val)) 22) := by
    rw [sumIS4, ← sum_card_filter_comm C1 is4_11]
    exact Finset.sum_congr rfl fun m _ =>
      card_filter_fin22_bool (is4_11 m) (is4_f (word33 m.val)) (is4_t (word33 m.val))
        (fun _ => rfl) (fun _ => rfl)
  have hsum5 : sumIS5 C1 = ∑ m ∈ C1, count22 (is5_w (word33 m.val)) 22 := by
    rw [sumIS5, ← sum_card_filter_comm C1 is5_11]
    exact Finset.sum_congr rfl fun m _ => card_filter_fin22 (is5_11 m) (is5_w (word33 m.val)) fun _ => rfl
  have hid1 : 2 * sumIS1 C1 + sumIS3 C1 + sumIS4 C1 = 4 * C1.card := by
    rw [hsum1, hsum3, hsum4, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc ∑ m ∈ C1, (2 * count22 (is1_w (word33 m.val)) 22 + count22 (is3_w (word33 m.val)) 22 +
            (count22 (is4_f (word33 m.val)) 22 + count22 (is4_t (word33 m.val)) 22))
        = ∑ _m ∈ C1, 4 := Finset.sum_congr rfl fun m hm => (hC1_pt m hm).1
      _ = 4 * C1.card := by simp [mul_comm]
  have hid2 : sumIS1 C1 + sumIS2 C1 + sumIS4 C1 + sumIS5 C1 = 4 * C1.card + sumIS3 C1 := by
    rw [hsum1, hsum2, hsum3, hsum4, hsum5]
    have h4 : 4 * C1.card = ∑ _m ∈ C1, 4 := by simp [mul_comm]
    rw [h4]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m hm => (hC1_pt m hm).2.1
  let W := ∑ m ∈ C1, (2 * count22 (is5_w (word33 m.val)) 22 + count22 (is3_w (word33 m.val)) 22 -
      (count22 (is4_f (word33 m.val)) 22 + count22 (is4_t (word33 m.val)) 22)) / 4
  have hid3 : 2 * sumIS5 C1 + sumIS3 C1 = sumIS4 C1 + 4 * W := by
    rw [hsum3, hsum4, hsum5, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hp := (hC1_pt m hm).2.2
    omega
  exact ⟨hS1_le, hS2_le, hS3_le, hS4_le, hS5_le, hid1, hid2, W, hid3⟩

theorem tb_bound_n6 {N : ℕ} (a : Fin N → Fin N → Fin 11)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 10))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 10)) :
    N ≤ 40 := by
  by_contra hgt
  push Not at hgt
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 11 - 1) := hWAR
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 11 - 1) := hWAL
  let code : Fin N → Fin 2048 := fun j => ⟨encodeBits 11 (bstar 11 N a j), encodeBits_lt 11 _⟩
  have hbit : ∀ (j : Fin N) (t : ℕ), bit11 (code j) t = bstar 11 N a j t := by
    intro j t
    unfold bit11
    dsimp only
    have hmod : bstar 11 N a j (t % 22) = bstar 11 N a j t := bstar_mod 11 N a (by omega) j t
    rw [← hmod]
    have hlt : t % 22 < 22 := Nat.mod_lt t (by omega)
    split_ifs with h11
    · exact testBit_encodeBits 11 (bstar 11 N a j) (t % 22) h11
    · rw [testBit_encodeBits 11 (bstar 11 N a j) (t % 22 - 11) (by omega)]
      have hant := bstar_antipodal 11 N a hNZ hWAR' hWAL' (by omega) j (t % 22 - 11)
      rw [show t % 22 - 11 + 11 = t % 22 by omega] at hant
      exact hant.symm
  have hval : ∀ j : Fin N, valid11 (code j).val = true := by
    intro j
    rw [valid11_iff]
    intro t ht
    simp only [hbit] at ht ⊢
    exact bstar_no_island 11 N a hNZ hWAR' hWAL' (by omega) j t.val ht
  have hcompat : ∀ i j : Fin N, i ≠ j → compat11 (code i) (code j) = true := by
    intro i j hij
    rw [compat11_iff]
    rcases lt_or_gt_of_ne hij with hlt | hgt'
    · refine ⟨a i j, ?_, ?_, ?_⟩
      · have hL := bstar_left 11 N a hNZ hWAL' (by omega) hlt
        rw [hbit, hbit, hL.1, hL.2]
      · have hR := bstar_right 11 N a hNZ hWAR' (by omega) hlt
        rw [hbit, hbit, hR.1, hR.2]
      · have hL := bstar_left 11 N a hNZ hWAL' (by omega) hlt
        have hR := bstar_right 11 N a hNZ hWAR' (by omega) hlt
        rw [hbit, hbit, hL.1, hR.1]; decide
    · refine ⟨a j i, ?_, ?_, ?_⟩
      · have hR := bstar_right 11 N a hNZ hWAR' (by omega) hgt'
        rw [hbit, hbit, hR.1, hR.2]
      · have hL := bstar_left 11 N a hNZ hWAL' (by omega) hgt'
        rw [hbit, hbit, hL.1, hL.2]
      · have hL := bstar_left 11 N a hNZ hWAL' (by omega) hgt'
        have hR := bstar_right 11 N a hNZ hWAR' (by omega) hgt'
        rw [hbit, hbit, hR.1, hL.1]; decide
  have hinj : Function.Injective code := by
    intro i j hxy
    by_contra hne
    have hc := hcompat i j hne
    rw [hxy, compat11_self] at hc
    simp at hc
  let C : Finset (Fin 2048) := Finset.univ.image code
  have hCcard : C.card = N := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hCval : ∀ m ∈ C, valid11 m.val = true := by
    intro m hm; rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩; exact hval j
  have hCcliq : ∀ m₁ ∈ C, ∀ m₂ ∈ C, m₁ ≠ m₂ → compat11 m₁ m₂ = true := by
    intro m₁ hm₁ m₂ hm₂ hne
    rcases Finset.mem_image.mp hm₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hm₂ with ⟨j, _, rfl⟩
    exact hcompat i j fun hij => hne (congrArg code hij)
  let C0 := C.filter (fun m => count22 (is0_w (word33 m.val)) 22 = 2)
  let C2 := C.filter (fun m => count22 (is6_w (word33 m.val)) 22 = 6)
  let C1 := C.filter (fun m =>
    count22 (is0_w (word33 m.val)) 22 = 0 ∧ count22 (is6_w (word33 m.val)) 22 = 0)
  have hC0_sub : C0 ⊆ C := Finset.filter_subset _ C
  have hC1_sub : C1 ⊆ C := Finset.filter_subset _ C
  have hC2_sub : C2 ⊆ C := Finset.filter_subset _ C
  have hC_union : C = C0 ∪ (C1 ∪ C2) := by
    ext m
    simp only [C0, C1, C2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hm
      rcases valid11_trichotomy m (hCval m hm) with h0 | h6 | h1
      · left; exact ⟨hm, h0.1⟩
      · right; right; exact ⟨hm, h6.1⟩
      · right; left; exact ⟨hm, h1.1, h1.2.1⟩
    · rintro (⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
  have hdisj01 : Disjoint C0 C1 := Finset.disjoint_left.mpr fun m hm0 hm1 => by
    simp only [C0, C1, Finset.mem_filter] at hm0 hm1; omega
  have hdisj02 : Disjoint C0 C2 := Finset.disjoint_left.mpr fun m hm0 hm2 => by
    simp only [C0, C2, Finset.mem_filter] at hm0 hm2
    rcases valid11_trichotomy m (hCval m hm0.1) with h0 | h6 | h1 <;> omega
  have hdisj12 : Disjoint C1 C2 := Finset.disjoint_left.mpr fun m hm1 hm2 => by
    simp only [C1, C2, Finset.mem_filter] at hm1 hm2; omega
  have hcard_split : N = C0.card + C1.card + C2.card := by
    rw [← hCcard, hC_union,
        Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hdisj01, hdisj02⟩),
        Finset.card_union_of_disjoint hdisj12, Nat.add_assoc]
  have hC0_le : C0.card ≤ 11 :=
    comp0_card_le C0 (fun m hm => hCval m (hC0_sub hm))
      (fun m₁ hm₁ m₂ hm₂ hne => hCcliq m₁ (hC0_sub hm₁) m₂ (hC0_sub hm₂) hne)
      (fun m hm => (Finset.mem_filter.mp hm).2)
  have hC2_le : C2.card ≤ 3 :=
    comp2_card_le C2 (fun m hm => hCval m (hC2_sub hm))
      (fun m₁ hm₁ m₂ hm₂ hne => hCcliq m₁ (hC2_sub hm₁) m₂ (hC2_sub hm₂) hne)
      (fun m hm => (Finset.mem_filter.mp hm).2)
  have hC1val : ∀ m ∈ C1, valid11 m.val = true := fun m hm => hCval m (hC1_sub hm)
  have hC1cliq : ∀ m₁ ∈ C1, ∀ m₂ ∈ C1, m₁ ≠ m₂ → compat11 m₁ m₂ = true :=
    fun m₁ hm₁ m₂ hm₂ hne => hCcliq m₁ (hC1_sub hm₁) m₂ (hC1_sub hm₂) hne
  rcases comp1_bounds_and_ids C1 hC1val hC1cliq (fun m hm => (Finset.mem_filter.mp hm).2) with
    ⟨hS1_le, hS2_le, hS3_le, hS4_le, hS5_le, hid1, hid2, W, hid3⟩
  have hcases := slack_cases_arith N C0.card C1.card C2.card
    (sumIS1 C1) (sumIS2 C1) (sumIS3 C1) (sumIS4 C1) (sumIS5 C1) W
    hgt hcard_split hC0_le hC2_le hS1_le hS2_le hS3_le hS4_le hS5_le hid1 hid2 hid3
  rcases comp1_27_has_core5 hC1val hC1cliq hcases with ⟨k, hk⟩
  exact core5_rot_tb_unsat a hTB hNZ hWAR' hWAL' code hbit k fun i => hC1_sub (hk i)

end GraphG11

end OMA.SendovN6

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R1.H1 := by
  intro N a hTB hNZ hWAR hWAL
  exact OMA.SendovN6.tb_bound_n6 a hTB hNZ hWAR hWAL
