import OMAStatements.S_mo_257829

/-! Own proof of mo-257829 (lane D171): Cantor unpairing by bounded search; K2 combinators as explicit codes (oracle readers, pairing, composition via first-positive search over determined values); AC_11 realizer by shifted reading; continuity arguments for WC-N/LPO; BI_D classically by dependent choice; FT_D from BI_D. -/

namespace OMA.S_mo_257829

/-! ## Coding -/

theorem tri_ge : ∀ k : Nat, k ≤ tri k
  | 0 => Nat.le_refl 0
  | k + 1 => by have := tri_ge k; simp only [tri]; omega

theorem tri_mono : ∀ (s t : Nat), s < t → tri (s + 1) ≤ tri t
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | s, t + 1, h => by
    by_cases e : s = t
    · subst e; exact Nat.le_refl _
    · have := tri_mono s t (by omega)
      simp only [tri] at this ⊢
      omega

theorem unpairStep_spec (z s0 : Nat) (h1 : tri s0 ≤ z) (h2 : z < tri (s0 + 1)) :
    ∀ n, s0 < n → unpairStep z n = (s0 - (z - tri s0), z - tri s0)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    by_cases e : n = s0
    · subst e
      simp only [unpairStep]
      rw [if_pos ⟨h1, h2⟩]
    · have hlt : s0 < n := by omega
      have := tri_mono s0 n hlt
      simp only [unpairStep]
      rw [if_neg (by omega)]
      exact unpairStep_spec z s0 h1 h2 n hlt

theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := by
  have hg := tri_ge (a + b)
  unfold unpair pair
  rw [unpairStep_spec (tri (a + b) + b) (a + b) (by omega) (by simp only [tri]; omega)
    (tri (a + b) + b + 1) (by omega)]
  have e1 : tri (a + b) + b - tri (a + b) = b := by omega
  rw [e1]
  have e2 : a + b - b = a := by omega
  rw [e2]

theorem pair_ge (a b : Nat) : b ≤ pair a b := by
  unfold pair; omega

theorem decodeAux_code : ∀ (u : List Nat) (fuel : Nat), codeSeq u ≤ fuel →
    decodeSeqAux fuel (codeSeq u) = u
  | [], fuel, _ => by cases fuel <;> rfl
  | x :: xs, fuel, h => by
    simp only [codeSeq] at h
    cases fuel with
    | zero => omega
    | succ f =>
      have hg := pair_ge x (codeSeq xs)
      show (unpair (pair x (codeSeq xs))).1 :: decodeSeqAux f (unpair (pair x (codeSeq xs))).2 = _
      rw [unpair_pair]
      simp only
      rw [decodeAux_code xs f (by omega)]

theorem decode_code (u : List Nat) : decodeSeq (codeSeq u) = u :=
  decodeAux_code u _ (Nat.le_refl _)

/-! ## Prefixes -/

theorem prefix_len (α : Baire) : ∀ n, (prefixList α n).length = n
  | 0 => rfl
  | n + 1 => by simp only [prefixList, List.length_append, prefix_len α n, List.length_cons,
      List.length_nil]

theorem prefix_get (α : Baire) : ∀ n i, i < n → (prefixList α n).getD i 0 = α i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    simp only [prefixList]
    by_cases e : i < n
    · simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [prefix_len]; exact e)]
      have := prefix_get α n i e
      simp only [List.getD_eq_getElem?_getD] at this
      exact this
    · have e' : i = n := by omega
      subst e'
      simp [List.getD_eq_getElem?_getD, prefix_len]

theorem prefix_agree {α β : Baire} {m : Nat} (h : EqOnPrefix α β m) :
    ∀ j, j ≤ m → prefixList α j = prefixList β j
  | 0, _ => rfl
  | j + 1, hj => by
    simp only [prefixList]
    rw [prefix_agree h j (by omega), h j (by omega)]

theorem prefix_take (α : Baire) : ∀ k j, j ≤ k → (prefixList α k).take j = prefixList α j
  | 0, j, h => by
    have : j = 0 := by omega
    subst this; rfl
  | k + 1, j, h => by
    by_cases e : j = k + 1
    · subst e
      rw [List.take_of_length_le (by rw [prefix_len]; exact Nat.le_refl _)]
    · simp only [prefixList]
      rw [List.take_append_of_le_length (by rw [prefix_len]; omega)]
      exact prefix_take α k j (by omega)

/-! ## First-positive search -/

theorem least_ex (P : Nat → Prop) : ∀ k, P k → ∃ k', P k' ∧ ∀ j, j < k' → ¬ P j := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    rcases Classical.em (∃ j, j < k ∧ P j) with h | h
    · obtain ⟨j, hj, hpj⟩ := h
      exact ih j hj hpj
    · exact ⟨k, hk, fun j hj hp => h ⟨j, hj, hp⟩⟩

theorem app_of (f : Nat → Nat) (v : Nat) (h1 : ∀ k, f k = 0 ∨ f k = v + 1)
    (h2 : ∃ k, f k ≠ 0) : ∃ k, f k = v + 1 ∧ ∀ j, j < k → f j = 0 := by
  obtain ⟨k0, hk0⟩ := h2
  obtain ⟨k, hk, hmin⟩ := least_ex (fun k => f k ≠ 0) k0 hk0
  refine ⟨k, (h1 k).resolve_left hk, fun j hj => ?_⟩
  have := hmin j hj
  omega

theorem first_unique (f : Nat → Nat) {k1 k2 v1 v2 : Nat} (h1 : f k1 = v1 + 1)
    (m1 : ∀ j, j < k1 → f j = 0) (h2 : f k2 = v2 + 1) (m2 : ∀ j, j < k2 → f j = 0) :
    v1 = v2 := by
  rcases Nat.lt_trichotomy k1 k2 with h | h | h
  · have := m2 k1 h; omega
  · subst h; omega
  · have := m1 k2 h; omega

theorem app_cont {e α β β' γ : Baire} {n k : Nat}
    (hk : e (codeSeq (n :: prefixList α k)) = β n + 1)
    (hmin : ∀ j, j < k → e (codeSeq (n :: prefixList α j)) = 0)
    (hag : EqOnPrefix α β' k) (h' : KleeneApplies e β' γ) : γ n = β n := by
  obtain ⟨k', hk', hmin'⟩ := h' n
  have hp : ∀ j, j ≤ k → prefixList β' j = prefixList α j :=
    fun j hj => (prefix_agree hag j hj).symm
  refine first_unique (fun j => e (codeSeq (n :: prefixList β' j))) (k2 := k) hk' hmin' ?_ ?_
  · show e (codeSeq (n :: prefixList β' k)) = β n + 1
    rw [hp k (Nat.le_refl _)]; exact hk
  · intro j hj
    show e (codeSeq (n :: prefixList β' j)) = 0
    rw [hp j (by omega)]; exact hmin j hj

/-! ## Part 1 -/

theorem fst_snd (α β : Baire) : fstBaire (pairBaire α β) = α ∧ sndBaire (pairBaire α β) = β := by
  constructor
  · funext n
    show (if 2 * n % 2 = 0 then α (2 * n / 2) else β (2 * n / 2)) = α n
    rw [if_pos (by omega)]
    congr 1; omega
  · funext n
    show (if (2 * n + 1) % 2 = 0 then α ((2 * n + 1) / 2) else β ((2 * n + 1) / 2)) = β n
    rw [if_neg (by omega)]
    congr 1; omega

theorem val_det (e α : Baire) (y₁ y₂ : Nat) (h1 : KleeneVal e α y₁) (h2 : KleeneVal e α y₂) :
    y₁ = y₂ := by
  obtain ⟨k1, a1, b1⟩ := h1
  obtain ⟨k2, a2, b2⟩ := h2
  exact first_unique (fun j => e (codeSeq (prefixList α j))) a1 b1 a2 b2

theorem app_det (e α β₁ β₂ : Baire) (h1 : KleeneApplies e α β₁) (h2 : KleeneApplies e α β₂) :
    β₁ = β₂ := by
  funext n
  obtain ⟨k1, a1, b1⟩ := h1 n
  obtain ⟨k2, a2, b2⟩ := h2 n
  exact first_unique (fun j => e (codeSeq (n :: prefixList α j))) a1 b1 a2 b2

/-- Read the entry at position `i n` of the oracle prefix. -/
def readAt (i : Nat → Nat) : Baire := fun c =>
  match decodeSeq c with
  | [] => 0
  | n :: l => if i n < l.length then l.getD (i n) 0 + 1 else 0

theorem readAt_app (i : Nat → Nat) (α : Baire) :
    KleeneApplies (readAt i) α (fun n => α (i n)) := by
  intro n
  apply app_of (fun k => readAt i (codeSeq (n :: prefixList α k)))
  · intro k
    show readAt i (codeSeq (n :: prefixList α k)) = 0 ∨ _
    unfold readAt
    rw [decode_code]
    simp only [prefix_len]
    by_cases h : i n < k
    · rw [if_pos h, prefix_get α k _ h]; exact Or.inr rfl
    · rw [if_neg h]; exact Or.inl rfl
  · refine ⟨i n + 1, ?_⟩
    show readAt i (codeSeq (n :: prefixList α (i n + 1))) ≠ 0
    unfold readAt
    rw [decode_code]
    simp only [prefix_len]
    rw [if_pos (by omega)]
    omega

/-- Constant combinator. -/
def constCode (β₀ : Baire) : Baire := fun c =>
  match decodeSeq c with
  | [] => 0
  | n :: _ => β₀ n + 1

theorem const_app (β₀ α : Baire) : KleeneApplies (constCode β₀) α β₀ := by
  intro n
  refine ⟨0, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  unfold constCode
  rw [decode_code]

/-- Pairing combinator. -/
def pairCode (e₁ e₂ : Baire) : Baire := fun c =>
  match decodeSeq c with
  | [] => 0
  | n :: l => if n % 2 = 0 then e₁ (codeSeq (n / 2 :: l)) else e₂ (codeSeq (n / 2 :: l))

theorem pair_app (e₁ e₂ α β₁ β₂ : Baire) (h1 : KleeneApplies e₁ α β₁)
    (h2 : KleeneApplies e₂ α β₂) : KleeneApplies (pairCode e₁ e₂) α (pairBaire β₁ β₂) := by
  intro n
  by_cases hn : n % 2 = 0
  · obtain ⟨k, hk, hmin⟩ := h1 (n / 2)
    refine ⟨k, ?_, fun j hj => ?_⟩
    · unfold pairCode; rw [decode_code]; simp only
      rw [if_pos hn, hk]
      show β₁ (n / 2) + 1 = (if n % 2 = 0 then β₁ (n / 2) else β₂ (n / 2)) + 1
      rw [if_pos hn]
    · unfold pairCode; rw [decode_code]; simp only
      rw [if_pos hn]; exact hmin j hj
  · obtain ⟨k, hk, hmin⟩ := h2 (n / 2)
    refine ⟨k, ?_, fun j hj => ?_⟩
    · unfold pairCode; rw [decode_code]; simp only
      rw [if_neg hn, hk]
      show β₂ (n / 2) + 1 = (if n % 2 = 0 then β₁ (n / 2) else β₂ (n / 2)) + 1
      rw [if_neg hn]
    · unfold pairCode; rw [decode_code]; simp only
      rw [if_neg hn]; exact hmin j hj

/-- Value of the first positive entry among `g 0, ..., g N`. -/
def sf (g : Nat → Nat) : Nat → Option Nat
  | 0 => if g 0 = 0 then none else some (g 0 - 1)
  | N + 1 =>
    match sf g N with
    | some v => some v
    | none => if g (N + 1) = 0 then none else some (g (N + 1) - 1)

theorem sf_some (g : Nat → Nat) : ∀ N v, sf g N = some v →
    ∃ k, k ≤ N ∧ g k = v + 1 ∧ ∀ j, j < k → g j = 0
  | 0, v, h => by
    simp only [sf] at h
    by_cases h0 : g 0 = 0
    · rw [if_pos h0] at h; cases h
    · rw [if_neg h0] at h
      cases h
      exact ⟨0, Nat.le_refl _, by omega, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | N + 1, v, h => by
    simp only [sf] at h
    cases hs : sf g N with
    | some w =>
      rw [hs] at h
      cases h
      obtain ⟨k, hk, a, b⟩ := sf_some g N _ hs
      exact ⟨k, by omega, a, b⟩
    | none =>
      rw [hs] at h
      simp only at h
      by_cases h0 : g (N + 1) = 0
      · rw [if_pos h0] at h; cases h
      · rw [if_neg h0] at h
        cases h
        refine ⟨N + 1, Nat.le_refl _, by omega, fun j hj => ?_⟩
        rcases Classical.em (g j = 0) with hj0 | hj0
        · exact hj0
        · exfalso
          have : ∀ M, j ≤ M → ∃ w, sf g M = some w := by
            intro M hM
            induction M with
            | zero =>
              have : j = 0 := by omega
              subst this
              simp only [sf]; rw [if_neg hj0]; exact ⟨_, rfl⟩
            | succ M ih =>
              by_cases hjM : j ≤ M
              · obtain ⟨w, hw⟩ := ih hjM
                simp only [sf]; rw [hw]; exact ⟨_, rfl⟩
              · have : j = M + 1 := by omega
                subst this
                simp only [sf]
                cases sf g M with
                | some w => exact ⟨_, rfl⟩
                | none => simp only; rw [if_neg hj0]; exact ⟨_, rfl⟩
          obtain ⟨w, hw⟩ := this N (by omega)
          rw [hs] at hw
          cases hw

theorem sf_spec (g : Nat → Nat) {k v : Nat} (hk : g k = v + 1) (hmin : ∀ j, j < k → g j = 0) :
    ∀ N, k ≤ N → sf g N = some v := by
  intro N hN
  have hex : ∃ w, sf g N = some w := by
    induction N with
    | zero =>
      have : k = 0 := by omega
      subst this
      simp only [sf]; rw [if_neg (by omega)]; exact ⟨_, rfl⟩
    | succ M ih =>
      by_cases hkM : k ≤ M
      · obtain ⟨w, hw⟩ := ih hkM
        simp only [sf]; rw [hw]; exact ⟨_, rfl⟩
      · have : k = M + 1 := by omega
        subst this
        simp only [sf]
        cases sf g M with
        | some w => exact ⟨_, rfl⟩
        | none => simp only; rw [if_neg (by omega)]; exact ⟨_, rfl⟩
  obtain ⟨w, hw⟩ := hex
  obtain ⟨k', _, a, b⟩ := sf_some g N w hw
  rw [hw, first_unique g a b hk hmin]

/-- Values `β 0, ..., β (m-1)` of `e₂ | α` determined by the oracle prefix `l`. -/
def bvals (e₂ : Baire) (l : List Nat) : Nat → Option (List Nat)
  | 0 => some []
  | m + 1 =>
    match bvals e₂ l m, sf (fun j => e₂ (codeSeq (m :: l.take j))) l.length with
    | some bs, some v => some (bs ++ [v])
    | _, _ => none

/-- Continuous composition combinator. -/
def compCode (e₁ e₂ : Baire) : Baire := fun c =>
  match decodeSeq c with
  | [] => 0
  | n :: l =>
    match sf (fun j => match bvals e₂ l j with
        | some bs => e₁ (codeSeq (n :: bs))
        | none => 0) l.length with
    | some v => v + 1
    | none => 0

theorem bvals_correct (e₂ α β : Baire) (h : KleeneApplies e₂ α β) (k : Nat) :
    ∀ m bs, bvals e₂ (prefixList α k) m = some bs → bs = prefixList β m
  | 0, bs, hb => by simp only [bvals] at hb; cases hb; rfl
  | m + 1, bs, hb => by
    simp only [bvals] at hb
    cases h1 : bvals e₂ (prefixList α k) m with
    | none => rw [h1] at hb; cases hb
    | some bs' =>
      cases h2 : sf (fun j => e₂ (codeSeq (m :: (prefixList α k).take j)))
          (prefixList α k).length with
      | none => rw [h1, h2] at hb; cases hb
      | some v =>
        rw [h1, h2] at hb
        cases hb
        rw [bvals_correct e₂ α β h k m bs' h1]
        obtain ⟨k', hk', a, b⟩ := sf_some _ _ _ h2
        rw [prefix_len] at hk'
        obtain ⟨k2, a2, b2⟩ := h m
        have ht : ∀ j, j ≤ k → (prefixList α k).take j = prefixList α j :=
          fun j hj => prefix_take α k j hj
        have e : v = β m := by
          refine first_unique (fun j => e₂ (codeSeq (m :: prefixList α j))) (k1 := k') ?_ ?_ a2 b2
          · show e₂ (codeSeq (m :: prefixList α k')) = v + 1
            rw [← ht k' hk']; exact a
          · intro j hj
            show e₂ (codeSeq (m :: prefixList α j)) = 0
            rw [← ht j (by omega)]; exact b j hj
        rw [e]; rfl

theorem bvals_down (e₂ : Baire) (l : List Nat) (m : Nat) (bs : List Nat)
    (h : bvals e₂ l (m + 1) = some bs) : ∃ bs', bvals e₂ l m = some bs' := by
  simp only [bvals] at h
  cases h1 : bvals e₂ l m with
  | none => rw [h1] at h; cases h
  | some bs' => exact ⟨_, rfl⟩

theorem bvals_down' (e₂ : Baire) (l : List Nat) : ∀ (m j : Nat) (bs : List Nat), j ≤ m →
    bvals e₂ l m = some bs → ∃ bs', bvals e₂ l j = some bs'
  | 0, j, bs, hj, h => by
    have : j = 0 := by omega
    subst this; exact ⟨_, h⟩
  | m + 1, j, bs, hj, h => by
    by_cases e : j = m + 1
    · subst e; exact ⟨_, h⟩
    · obtain ⟨bs', h'⟩ := bvals_down e₂ l m bs h
      exact bvals_down' e₂ l m j bs' (by omega) h'

theorem bvals_defined (e₂ α β : Baire) (h : KleeneApplies e₂ α β) :
    ∀ m, ∃ K, m ≤ K ∧ ∀ k, K ≤ k → ∃ bs, bvals e₂ (prefixList α k) m = some bs
  | 0 => ⟨0, Nat.le_refl _, fun _ _ => ⟨_, rfl⟩⟩
  | m + 1 => by
    obtain ⟨K, hK, hall⟩ := bvals_defined e₂ α β h m
    obtain ⟨k2, a2, b2⟩ := h m
    refine ⟨K + k2 + 1, by omega, fun k hk => ?_⟩
    obtain ⟨bs, hbs⟩ := hall k (by omega)
    have ht : ∀ j, j ≤ k → (prefixList α k).take j = prefixList α j :=
      fun j hj => prefix_take α k j hj
    have hsf : sf (fun j => e₂ (codeSeq (m :: (prefixList α k).take j)))
        (prefixList α k).length = some (β m) := by
      refine sf_spec _ (k := k2) ?_ ?_ _ (by rw [prefix_len]; omega)
      · show e₂ (codeSeq (m :: (prefixList α k).take k2)) = β m + 1
        rw [ht k2 (by omega)]; exact a2
      · intro j hj
        show e₂ (codeSeq (m :: (prefixList α k).take j)) = 0
        rw [ht j (by omega)]; exact b2 j hj
    refine ⟨bs ++ [β m], ?_⟩
    simp only [bvals]
    rw [hbs, hsf]

theorem comp_app (e₁ e₂ α β γ : Baire) (h2 : KleeneApplies e₂ α β) (h1 : KleeneApplies e₁ β γ) :
    KleeneApplies (compCode e₁ e₂) α γ := by
  intro n
  obtain ⟨kg, ag, bg⟩ := h1 n
  let g : Nat → Nat → Nat := fun k j => match bvals e₂ (prefixList α k) j with
    | some bs => e₁ (codeSeq (n :: bs))
    | none => 0
  have hval : ∀ k, compCode e₁ e₂ (codeSeq (n :: prefixList α k)) =
      match sf (g k) k with
      | some v => v + 1
      | none => 0 := by
    intro k
    unfold compCode
    rw [decode_code]
    simp only [prefix_len]
    rfl
  have hg0 : ∀ k j, j < kg → g k j = 0 := by
    intro k j hj
    show (match bvals e₂ (prefixList α k) j with
      | some bs => e₁ (codeSeq (n :: bs))
      | none => 0) = 0
    cases hb : bvals e₂ (prefixList α k) j with
    | none => rfl
    | some bs =>
      simp only
      rw [bvals_correct e₂ α β h2 k j bs hb]
      exact bg j hj
  have hgpos : ∀ k j, g k j ≠ 0 → g k kg = γ n + 1 := by
    intro k j hj
    have hjk : kg ≤ j := by
      rcases Classical.em (j < kg) with h | h
      · exact absurd (hg0 k j h) hj
      · omega
    have hdef : ∃ bs, bvals e₂ (prefixList α k) j = some bs := by
      cases hb : bvals e₂ (prefixList α k) j with
      | none =>
        exfalso; apply hj
        show (match bvals e₂ (prefixList α k) j with
          | some bs => e₁ (codeSeq (n :: bs))
          | none => 0) = 0
        rw [hb]
      | some bs => exact ⟨bs, rfl⟩
    obtain ⟨bs, hbs⟩ := hdef
    obtain ⟨bs', hbs'⟩ := bvals_down' e₂ _ j kg bs hjk hbs
    show (match bvals e₂ (prefixList α k) kg with
      | some bs => e₁ (codeSeq (n :: bs))
      | none => 0) = γ n + 1
    rw [hbs']
    simp only
    rw [bvals_correct e₂ α β h2 k kg bs' hbs']
    exact ag
  apply app_of (fun k => compCode e₁ e₂ (codeSeq (n :: prefixList α k)))
  · intro k
    show compCode e₁ e₂ (codeSeq (n :: prefixList α k)) = 0 ∨ _
    rw [hval k]
    cases hs : sf (g k) k with
    | none => exact Or.inl rfl
    | some v =>
      right
      simp only
      obtain ⟨j, _, a, _⟩ := sf_some (g k) k v hs
      have := hgpos k j (by omega)
      have : sf (g k) k = some (γ n) := sf_spec (g k) this (hg0 k) k (by
        rcases Classical.em (kg ≤ k) with h | h
        · exact h
        · exfalso
          have hj' : j < kg := by
            have := sf_some (g k) k v hs
            omega
          have := hg0 k j hj'
          omega)
      rw [hs] at this
      cases this
      rfl
  · obtain ⟨K, hK, hall⟩ := bvals_defined e₂ α β h2 kg
    refine ⟨K, ?_⟩
    show compCode e₁ e₂ (codeSeq (n :: prefixList α K)) ≠ 0
    rw [hval K]
    obtain ⟨bs, hbs⟩ := hall K (Nat.le_refl _)
    have hgk : g K kg = γ n + 1 := by
      show (match bvals e₂ (prefixList α K) kg with
        | some bs => e₁ (codeSeq (n :: bs))
        | none => 0) = γ n + 1
      rw [hbs]
      simp only
      rw [bvals_correct e₂ α β h2 K kg bs hbs]
      exact ag
    rw [sf_spec (g K) hgk (hg0 K) K hK]
    simp only
    exact Nat.succ_ne_zero _

/-! ## Part 2 -/

/-- The uniform `AC_11` realizer. -/
def acCode : Baire := fun x =>
  match decodeSeq x with
  | [] => 0
  | m :: l =>
    match decodeSeq (m / 2) with
    | [] => 1
    | n :: l' =>
      if codeSeq ((2 * n + m % 2) :: l') < l.length then
        l.getD (codeSeq ((2 * n + m % 2) :: l')) 0 + 1
      else 0

/-- Shifted reading of a realizer: `c = ⌜n :: l⌝ ↦ e ⌜(2n + b) :: l⌝`. -/
def shiftCode (e : Baire) (b : Nat) : Baire := fun c =>
  match decodeSeq c with
  | [] => 0
  | n :: l => e (codeSeq ((2 * n + b) :: l))

theorem acCode_app (e : Baire) :
    KleeneApplies acCode e (pairBaire (shiftCode e 0) (shiftCode e 1)) := by
  intro m
  have hout : pairBaire (shiftCode e 0) (shiftCode e 1) m =
      match decodeSeq (m / 2) with
      | [] => 0
      | n :: l' => e (codeSeq ((2 * n + m % 2) :: l')) := by
    unfold pairBaire shiftCode
    by_cases hm : m % 2 = 0
    · rw [if_pos hm, hm]
    · rw [if_neg hm, show m % 2 = 1 by omega]
  have hval : ∀ k, acCode (codeSeq (m :: prefixList e k)) =
      match decodeSeq (m / 2) with
      | [] => 1
      | n :: l' =>
        if codeSeq ((2 * n + m % 2) :: l') < k then
          e (codeSeq ((2 * n + m % 2) :: l')) + 1
        else 0 := by
    intro k
    unfold acCode
    rw [decode_code]
    simp only [prefix_len]
    cases decodeSeq (m / 2) with
    | nil => rfl
    | cons n l' =>
      simp only
      by_cases h : codeSeq ((2 * n + m % 2) :: l') < k
      · rw [if_pos h, if_pos h, prefix_get e k _ h]
      · rw [if_neg h, if_neg h]
  apply app_of (fun k => acCode (codeSeq (m :: prefixList e k)))
  · intro k
    show acCode (codeSeq (m :: prefixList e k)) = 0 ∨ _
    rw [hval k, hout]
    cases decodeSeq (m / 2) with
    | nil => exact Or.inr rfl
    | cons n l' =>
      simp only
      by_cases h : codeSeq ((2 * n + m % 2) :: l') < k
      · rw [if_pos h]; exact Or.inr rfl
      · rw [if_neg h]; exact Or.inl rfl
  · cases hd : decodeSeq (m / 2) with
    | nil =>
      refine ⟨0, ?_⟩
      show acCode (codeSeq (m :: prefixList e 0)) ≠ 0
      rw [hval 0, hd]; simp
    | cons n l' =>
      refine ⟨codeSeq ((2 * n + m % 2) :: l') + 1, ?_⟩
      show acCode (codeSeq (m :: prefixList e (codeSeq ((2 * n + m % 2) :: l') + 1))) ≠ 0
      rw [hval, hd]
      simp only
      rw [if_pos (by omega)]
      omega

theorem shift_app (e α β s : Baire) (h : KleeneApplies e α (pairBaire β s)) :
    KleeneApplies (shiftCode e 0) α β ∧ KleeneApplies (shiftCode e 1) α s := by
  constructor
  · intro n
    obtain ⟨k, hk, hmin⟩ := h (2 * n + 0)
    refine ⟨k, ?_, fun j hj => ?_⟩
    · unfold shiftCode; rw [decode_code]; simp only; rw [hk]
      show (if (2 * n + 0) % 2 = 0 then β ((2 * n + 0) / 2) else s ((2 * n + 0) / 2)) + 1 = β n + 1
      rw [if_pos (by omega), show (2 * n + 0) / 2 = n by omega]
    · unfold shiftCode; rw [decode_code]; exact hmin j hj
  · intro n
    obtain ⟨k, hk, hmin⟩ := h (2 * n + 1)
    refine ⟨k, ?_, fun j hj => ?_⟩
    · unfold shiftCode; rw [decode_code]; simp only; rw [hk]
      show (if (2 * n + 1) % 2 = 0 then β ((2 * n + 1) / 2) else s ((2 * n + 1) / 2)) + 1 = s n + 1
      rw [if_neg (by omega), show (2 * n + 1) / 2 = n by omega]
    · unfold shiftCode; rw [decode_code]; exact hmin j hj

theorem part2a : ∃ e_AC11 : Baire,
    ∀ (R : Baire → Baire → Baire → Prop) (e : Baire),
      RealizesForallExistsBaire R e →
      ∃ out, KleeneApplies e_AC11 e out ∧ RealizesAC11Concl R out := by
  refine ⟨acCode, fun R e he => ⟨_, acCode_app e, shiftCode e 0, shiftCode e 1, rfl, fun α => ?_⟩⟩
  obtain ⟨β, s, happ, hR⟩ := he α
  obtain ⟨h1, h2⟩ := shift_app e α β s happ
  exact ⟨β, s, h1, h2, hR⟩

theorem pairConst0 (n : Nat) (s : Baire) : pairBaire (fun _ => n) s 0 = n := rfl

theorem part2b (R : Baire → Baire → Nat → Prop) (e : Baire) (he : RealizesForallExistsNat R e) :
    ∀ α, ∃ n m, ∀ β, EqOnPrefix α β m →
      ∃ s, KleeneApplies e β (pairBaire (fun _ => n) s) ∧ R s β n := by
  intro α
  obtain ⟨n, s, happ, _⟩ := he α
  obtain ⟨k, hk, hmin⟩ := happ 0
  refine ⟨n, k, fun β hβ => ?_⟩
  obtain ⟨n', s', happ', hR'⟩ := he β
  have := app_cont hk hmin hβ happ'
  rw [pairConst0, pairConst0] at this
  subst this
  exact ⟨s', happ', hR'⟩

/-! ## Part 3 -/

theorem ac11_ac10 : AC_11_cont → AC_10_cont := by
  intro hac R htot
  obtain ⟨e, he⟩ := hac (fun α β => R α (β 0)) (fun α => by
    obtain ⟨n, h⟩ := htot α
    exact ⟨fun _ => n, h⟩)
  refine ⟨fun c => e (codeSeq (0 :: decodeSeq c)), fun α => ?_⟩
  obtain ⟨β, happ, hR⟩ := he α
  obtain ⟨k, hk, hmin⟩ := happ 0
  refine ⟨β 0, ⟨k, ?_, fun j hj => ?_⟩, hR⟩
  · show e (codeSeq (0 :: decodeSeq (codeSeq (prefixList α k)))) = β 0 + 1
    rw [decode_code]; exact hk
  · show e (codeSeq (0 :: decodeSeq (codeSeq (prefixList α j)))) = 0
    rw [decode_code]; exact hmin j hj

theorem ac10_wc : AC_10_cont → WC_N := by
  intro hac R htot α
  obtain ⟨e, he⟩ := hac R htot
  obtain ⟨n, ⟨k, hk, hmin⟩, _⟩ := he α
  refine ⟨n, k, fun β hβ => ?_⟩
  obtain ⟨n', ⟨k', hk', hmin'⟩, hR'⟩ := he β
  have hp : ∀ j, j ≤ k → prefixList β j = prefixList α j :=
    fun j hj => (prefix_agree hβ j hj).symm
  have : n' = n := by
    refine first_unique (fun j => e (codeSeq (prefixList β j))) (k2 := k) hk' hmin' ?_ ?_
    · show e (codeSeq (prefixList β k)) = n + 1
      rw [hp k (Nat.le_refl _)]; exact hk
    · intro j hj
      show e (codeSeq (prefixList β j)) = 0
      rw [hp j (by omega)]; exact hmin j hj
  rw [← this]; exact hR'

/-- The sequence that is `0` below `m` and `1` from `m` on. -/
def bump (m : Nat) : Baire := fun i => if i < m then 0 else 1

theorem bump_agree (m : Nat) : EqOnPrefix (fun _ => 0) (bump m) m := by
  intro i hi
  show 0 = if i < m then 0 else 1
  rw [if_pos hi]

theorem bump_ne (m : Nat) : bump m m ≠ 0 := by
  show (if m < m then 0 else 1) ≠ 0
  rw [if_neg (Nat.lt_irrefl m)]; decide

theorem wc_lpo : WC_N → ¬ LPO := by
  intro hwc hlpo
  obtain ⟨n, m, hm⟩ := hwc (fun α n => (n = 0 ∧ ∃ i, α i ≠ 0) ∨ (n = 1 ∧ ∀ i, α i = 0))
    (fun α => by
      rcases hlpo α with h | h
      · exact ⟨0, Or.inl ⟨rfl, h⟩⟩
      · exact ⟨1, Or.inr ⟨rfl, h⟩⟩) (fun _ => 0)
  have h0 := hm (fun _ => 0) (fun _ _ => rfl)
  have hn : n = 1 := by
    rcases h0 with ⟨_, i, hi⟩ | ⟨hn, _⟩
    · exact absurd rfl hi
    · exact hn
  subst hn
  rcases hm (bump m) (bump_agree m) with ⟨h, _⟩ | ⟨_, h⟩
  · cases h
  · exact bump_ne m (h m)

/-! ## Part 4 -/

theorem bi_true : BI_D := by
  intro P Q hbar hbase hher
  refine Classical.byContradiction fun hQ => ?_
  have hstep : ∀ u, ¬ Q u → ∃ x, ¬ Q (u ++ [x]) := by
    intro u hu
    refine Classical.byContradiction fun hn => hu (hher u fun x => ?_)
    exact Classical.byContradiction fun hx => hn ⟨x, hx⟩
  let step : {u // ¬ Q u} → {u // ¬ Q u} := fun p =>
    ⟨p.1 ++ [Classical.choose (hstep p.1 p.2)], Classical.choose_spec (hstep p.1 p.2)⟩
  let path : Nat → {u // ¬ Q u} := fun n => Nat.rec ⟨[], hQ⟩ (fun _ p => step p) n
  have hlen : ∀ n, (path n).1.length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show ((path n).1 ++ [_]).length = n + 1
      rw [List.length_append, ih]; rfl
  let α : Baire := fun n => (path (n + 1)).1.getD n 0
  have hpre : ∀ n, prefixList α n = (path n).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [prefixList]
      rw [ih]
      show (path n).1 ++ [((path n).1 ++ [Classical.choose (hstep (path n).1 (path n).2)]).getD n 0] =
        (path n).1 ++ [Classical.choose (hstep (path n).1 (path n).2)]
      simp [List.getD_eq_getElem?_getD, hlen]
  obtain ⟨n, hn⟩ := hbar α
  have := hbase _ hn
  rw [hpre n] at this
  exact (path n).2 this

/-- All entries are binary. -/
def allBin (u : List Nat) : Bool := u.all (fun x => decide (x ≤ 1))

theorem allBin_prefix (α : Baire) (hα : IsBinSeq α) : ∀ n, allBin (prefixList α n) = true
  | 0 => rfl
  | n + 1 => by
    have ih := allBin_prefix α hα n
    simp only [allBin, prefixList, List.all_append, List.all_cons, List.all_nil] at ih ⊢
    rw [ih]
    rcases hα n with h | h <;> rw [h] <;> rfl

theorem allBin_bad (α : Baire) (i : Nat) (hi : ¬ (α i = 0 ∨ α i = 1)) :
    allBin (prefixList α (i + 1)) = false := by
  simp only [allBin, prefixList, List.all_append, List.all_cons, List.all_nil]
  have : decide (α i ≤ 1) = false := by
    rcases Classical.em (α i ≤ 1) with h | h
    · exfalso; apply hi; omega
    · exact decide_eq_false h
  rw [this]; simp

theorem ft_of_bi (hbi : BI_D) : FT_D := by
  intro P hbar
  let P' : List Nat → Bool := fun u => !(allBin u) || P u
  let Q : List Nat → Prop := fun u => ∃ N, ∀ α : Baire, IsBinSeq α →
    prefixList α u.length = u → ∃ k, k ≤ N ∧ P (prefixList α k) = true
  have hQ : Q [] := by
    refine hbi P' Q ?_ ?_ ?_
    · intro α
      rcases Classical.em (IsBinSeq α) with hα | hα
      · obtain ⟨n, hn⟩ := hbar α hα
        refine ⟨n, ?_⟩
        show (!(allBin (prefixList α n)) || P (prefixList α n)) = true
        rw [hn]; simp
      · have : ∃ i, ¬ (α i = 0 ∨ α i = 1) :=
          Classical.byContradiction fun h => hα fun i =>
            Classical.byContradiction fun hi => h ⟨i, hi⟩
        obtain ⟨i, hi⟩ := this
        refine ⟨i + 1, ?_⟩
        show (!(allBin (prefixList α (i + 1))) || P (prefixList α (i + 1))) = true
        rw [allBin_bad α i hi]; rfl
    · intro u hu
      cases hb : allBin u with
      | false =>
        refine ⟨0, fun α hα hpre => ?_⟩
        have := allBin_prefix α hα u.length
        rw [hpre, hb] at this
        cases this
      | true =>
        have hPu : P u = true := by
          have : (!(allBin u) || P u) = true := hu
          rw [hb] at this
          simpa using this
        exact ⟨u.length, fun α _ hpre => ⟨u.length, Nat.le_refl _, by rw [hpre]; exact hPu⟩⟩
    · intro u hu
      obtain ⟨N0, h0⟩ := hu 0
      obtain ⟨N1, h1⟩ := hu 1
      refine ⟨N0 + N1, fun α hα hpre => ?_⟩
      have hext : prefixList α (u ++ [α u.length]).length = u ++ [α u.length] := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        show prefixList α u.length ++ [α u.length] = _
        rw [hpre]
      rcases hα u.length with h | h
      · rw [h] at hext
        obtain ⟨k, hk, hP⟩ := h0 α hα hext
        exact ⟨k, by omega, hP⟩
      · rw [h] at hext
        obtain ⟨k, hk, hP⟩ := h1 α hα hext
        exact ⟨k, by omega, hP⟩
  obtain ⟨N, hN⟩ := hQ
  exact ⟨N, fun α hα => hN α hα rfl⟩

/-! ## Part 5 -/

theorem no_lpo (e : Baire) : ¬ RealizesLPO e := by
  intro h
  obtain ⟨b, s, happ, hc⟩ := h (fun _ => 0)
  have hb : b ≠ 0 := by
    rcases hc with ⟨_, i, hi⟩ | ⟨hb, _⟩
    · exact absurd rfl hi
    · exact hb
  obtain ⟨k, hk, hmin⟩ := happ 0
  obtain ⟨b', s', happ', hc'⟩ := h (bump k)
  have := app_cont hk hmin (bump_agree k) happ'
  rw [pairConst0, pairConst0] at this
  subst this
  rcases hc' with ⟨hb', _⟩ | ⟨_, hz⟩
  · exact hb hb'
  · exact bump_ne k (hz k)

theorem mainProof : type_of% @main := by
  refine ⟨⟨decode_code, fst_snd, val_det, app_det, ⟨readAt id, readAt_app id⟩,
      fun β₀ => ⟨constCode β₀, const_app β₀⟩,
      ⟨readAt (fun n => 2 * n), readAt (fun n => 2 * n + 1), fun α β => ?_, fun α β => ?_⟩,
      fun e₁ e₂ => ⟨pairCode e₁ e₂, pair_app e₁ e₂⟩,
      fun e₁ e₂ => ⟨compCode e₁ e₂, fun α β γ h2 h1 => comp_app e₁ e₂ α β γ h2 h1⟩⟩,
    ⟨part2a, part2b, fun _ h => h⟩,
    ⟨ac11_ac10, ac10_wc, wc_lpo, fun h => wc_lpo (ac10_wc (ac11_ac10 h))⟩,
    ⟨ft_of_bi, fun P Q hb hbase hher => ?_, fun _ P e_bar Q hbar hbase hher => ?_⟩, no_lpo⟩
  · have := readAt_app (fun n => 2 * n) (pairBaire α β)
    have e : (fun n => pairBaire α β (2 * n)) = α := (fst_snd α β).1
    rw [e] at this; exact this
  · have := readAt_app (fun n => 2 * n + 1) (pairBaire α β)
    have e : (fun n => pairBaire α β (2 * n + 1)) = β := (fst_snd α β).2
    rw [e] at this; exact this
  · obtain ⟨N, hN⟩ := hb
    exact bi_true P Q (fun α => by
      obtain ⟨k, _, hk⟩ := hN α
      exact ⟨k, hk⟩) hbase hher
  · exact bi_true P (fun u => ∃ r, Q r u) (fun α => by
      obtain ⟨n, _, hn⟩ := hbar α
      exact ⟨n, hn⟩) hbase hher

end OMA.S_mo_257829

theorem OMA.solution : type_of% @OMA.S_mo_257829.main := by
  exact OMA.S_mo_257829.mainProof
