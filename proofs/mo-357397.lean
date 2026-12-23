import OMAStatements.S_mo_357397

namespace Mo357397Proof

open OMA.S_mo_357397
open Classical

/-! ## Section 1: Part 1 — Transfinite Determinism & Limit Laws -/

theorem step_det {n : Nat} (M : HigherITTM n) {c c₁ c₂ : Config M}
    (h1 : Step M c c₁) (h2 : Step M c c₂) : c₁ = c₂ := by
  dsimp only [Step] at h1 h2
  cases hprog : M.prog c.state <;> rw [hprog] at h1 h2
  · exact h1.trans h2.symm
  · rcases h1 with ⟨ht1, rfl⟩ | ⟨hf1, rfl⟩ <;> rcases h2 with ⟨ht2, rfl⟩ | ⟨hf2, rfl⟩
    · rfl
    · exact False.elim (hf2 ht1)
    · exact False.elim (hf1 ht2)
    · rfl
  · exact h1.trans h2.symm
  · rcases h1 with ⟨ht1, rfl⟩ | ⟨hf1, rfl⟩ <;> rcases h2 with ⟨ht2, rfl⟩ | ⟨hf2, rfl⟩
    · rfl
    · exact False.elim (hf2 ht1)
    · exact False.elim (hf1 ht2)
    · rfl
  · exact h1.trans h2.symm

theorem limitConfig_det {n : Nat} {α : Type} (W : WellOrder α) (M : HigherITTM n)
    (run : α → Config M) (a : α) {c₁ c₂ : Config M}
    (h1 : IsLimitConfig W M run a c₁) (h2 : IsLimitConfig W M run a c₂) : c₁ = c₂ := by
  have hst : c₁.state = c₂.state := by
    have hle1 : c₁.state.val ≤ c₂.state.val := by
      rcases h1.1 with ⟨lam, hlam, hge⟩
      rcases h2.2.1 lam hlam with ⟨β, hlb, hba, hβ⟩
      have hnot : ¬ W.lt β lam := fun h => W.irrefl lam (W.trans hlb h)
      have := hge β hnot hba
      rw [hβ] at this
      exact this
    have hle2 : c₂.state.val ≤ c₁.state.val := by
      rcases h2.1 with ⟨lam, hlam, hge⟩
      rcases h1.2.1 lam hlam with ⟨β, hlb, hba, hβ⟩
      have hnot : ¬ W.lt β lam := fun h => W.irrefl lam (W.trans hlb h)
      have := hge β hnot hba
      rw [hβ] at this
      exact this
    exact Fin.ext (Nat.le_antisymm hle1 hle2)
  have hhd : c₁.heads = c₂.heads := by
    funext t; rw [h1.2.2.1 t, h2.2.2.1 t]
  have htp : c₁.tapes = c₂.tapes := by
    funext i t x
    exact propext ((h1.2.2.2 i t x).trans (h2.2.2.2 i t x).symm)
  cases c₁; cases c₂
  dsimp only at hst hhd htp
  subst hst; subst hhd; subst htp; rfl

theorem part1_det (n : Nat) (M : HigherITTM n) (α : Type) (W : WellOrder α)
    (c₀ : Config M) (run₁ run₂ : α → Config M)
    (h1 : ValidRunFrom W M c₀ run₁) (h2 : ValidRunFrom W M c₀ run₂) :
    ∀ a, run₁ a = run₂ a := fun a =>
  W.wf.induction (C := fun x => run₁ x = run₂ x) a fun x ih => by
    by_cases hz : IsZero W x
    · rw [h1.1 x hz, h2.1 x hz]
    · by_cases hsucc : ∃ b, IsSuccOf W b x
      · rcases hsucc with ⟨b, hb⟩
        have hstep1 := h1.2.1 b x hb
        have hstep2 := h2.2.1 b x hb
        rw [ih b hb.1] at hstep1
        exact step_det M hstep1 hstep2
      · have hlim : IsLimit W x := by
          refine ⟨Classical.byContradiction fun hno => hz (fun b hb => hno ⟨b, hb⟩), fun b hbx => ?_⟩
          exact Classical.byContradiction fun hno => hsucc ⟨b, hbx, fun c hbc hcx => hno ⟨c, hbc, hcx⟩⟩
        have hlc1 := h1.2.2 x hlim
        have hlc2 := h2.2.2 x hlim
        have hlc1' : IsLimitConfig W M run₂ x (run₁ x) := by
          refine ⟨?_, ?_, hlc1.2.2.1, ?_⟩
          · rcases hlc1.1 with ⟨lam, hlam, hge⟩
            exact ⟨lam, hlam, fun β h1β h2β => by rw [← ih β h2β]; exact hge β h1β h2β⟩
          · intro lam hlam
            rcases hlc1.2.1 lam hlam with ⟨β, h1β, h2β, hβ⟩
            exact ⟨β, h1β, h2β, by rw [← ih β h2β]; exact hβ⟩
          · intro i t v
            rw [hlc1.2.2.2 i t v]
            constructor
            · rintro ⟨lam, hlam, hall⟩
              exact ⟨lam, hlam, fun β h1β h2β => by dsimp only; rw [← ih β h2β]; exact hall β h1β h2β⟩
            · rintro ⟨lam, hlam, hall⟩
              exact ⟨lam, hlam, fun β h1β h2β => by dsimp only; rw [ih β h2β]; exact hall β h1β h2β⟩
        exact limitConfig_det W M run₂ x hlc1' hlc2

theorem part1_limit_laws (α : Type) (W : WellOrder α) (P : α → Prop) (a : α) (hlim : IsLimit W a) :
    (LimInfAt W P a → LimSupAt W P a) ∧
    (∀ Q : Prop, (∃ lam, W.lt lam a ∧ ∀ β, ¬ W.lt β lam → W.lt β a → (P β ↔ Q)) →
      (LimInfAt W P a ↔ Q) ∧ (LimSupAt W P a ↔ Q)) ∧
    ((∀ β₁ β₂, W.lt β₁ β₂ → W.lt β₂ a → P β₁ → P β₂) →
      (LimInfAt W P a ↔ ∃ β, W.lt β a ∧ P β)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨lam1, hlam1, hall⟩ lam2 hlam2
    rcases W.trichotomy lam1 lam2 with h12 | rfl | h21
    · rcases hlim.2 lam2 hlam2 with ⟨β, h2β, hβa⟩
      exact ⟨β, h2β, hβa, hall β (fun h => W.irrefl lam1 (W.trans h12 (W.trans h2β h))) hβa⟩
    · rcases hlim.2 lam1 hlam1 with ⟨β, h1β, hβa⟩
      exact ⟨β, h1β, hβa, hall β (fun h => W.irrefl lam1 (W.trans h1β h)) hβa⟩
    · rcases hlim.2 lam1 hlam1 with ⟨β, h1β, hβa⟩
      exact ⟨β, W.trans h21 h1β, hβa, hall β (fun h => W.irrefl lam1 (W.trans h1β h)) hβa⟩
  · rintro Q ⟨lam, hlam, hiff⟩
    constructor
    · constructor
      · rintro ⟨lam2, hlam2, hall⟩
        rcases W.trichotomy lam lam2 with h12 | rfl | h21
        · rcases hlim.2 lam2 hlam2 with ⟨β, h2β, hβa⟩
          exact (hiff β (fun h => W.irrefl lam (W.trans h12 (W.trans h2β h))) hβa).mp
            (hall β (fun h => W.irrefl lam2 (W.trans h2β h)) hβa)
        · rcases hlim.2 lam hlam with ⟨β, h1β, hβa⟩
          exact (hiff β (fun h => W.irrefl lam (W.trans h1β h)) hβa).mp
            (hall β (fun h => W.irrefl lam (W.trans h1β h)) hβa)
        · rcases hlim.2 lam hlam with ⟨β, h1β, hβa⟩
          exact (hiff β (fun h => W.irrefl lam (W.trans h1β h)) hβa).mp
            (hall β (fun h => W.irrefl lam2 (W.trans h21 (W.trans h1β h))) hβa)
      · intro hQ
        exact ⟨lam, hlam, fun β h1 h2 => (hiff β h1 h2).mpr hQ⟩
    · constructor
      · intro hsup
        rcases hsup lam hlam with ⟨β, hlb, hba, hPβ⟩
        exact (hiff β (fun h => W.irrefl lam (W.trans hlb h)) hba).mp hPβ
      · intro hQ lam2 hlam2
        rcases W.trichotomy lam lam2 with h12 | rfl | h21
        · rcases hlim.2 lam2 hlam2 with ⟨β, h2β, hβa⟩
          exact ⟨β, h2β, hβa, (hiff β (fun h => W.irrefl lam (W.trans h12 (W.trans h2β h))) hβa).mpr hQ⟩
        · rcases hlim.2 lam hlam with ⟨β, h1β, hβa⟩
          exact ⟨β, h1β, hβa, (hiff β (fun h => W.irrefl lam (W.trans h1β h)) hβa).mpr hQ⟩
        · rcases hlim.2 lam hlam with ⟨β, h1β, hβa⟩
          exact ⟨β, W.trans h21 h1β, hβa, (hiff β (fun h => W.irrefl lam (W.trans h1β h)) hβa).mpr hQ⟩
  · intro hmono
    constructor
    · rintro ⟨lam, hlam, hall⟩
      exact ⟨lam, hlam, hall lam (W.irrefl lam) hlam⟩
    · rintro ⟨β, hβa, hPβ⟩
      refine ⟨β, hβa, fun γ h1 h2 => ?_⟩
      rcases W.trichotomy β γ with hlt | rfl | hgt
      · exact hmono β γ hlt h2 hPβ
      · exact hPβ
      · exact False.elim (h1 hgt)

/-! ## Section 2: Part 2 — Type-2 Tape Compression & Tagging Machine -/

theorem part2_tagReal_inj (k : Nat) (j₁ j₂ : Fin k) (r₁ r₂ : TapeObj 1)
    (h : tagReal k j₁ r₁ = tagReal k j₂ r₂) : j₁ = j₂ ∧ r₁ = r₂ := by
  have hj : j₁ = j₂ := by
    have h1 : tagReal k j₁ r₁ j₁.val = tagReal k j₂ r₂ j₁.val := congrFun h j₁.val
    have htrue : tagReal k j₁ r₁ j₁.val := Or.inl rfl
    rw [h1] at htrue
    rcases htrue with heq | ⟨hge, _⟩
    · exact Fin.ext heq
    · have := j₁.isLt; omega
  subst hj
  refine ⟨rfl, ?_⟩
  funext (m : Nat)
  have h1 : tagReal k j₁ r₁ (m + k) = tagReal k j₁ r₂ (m + k) := congrFun h (m + k)
  apply propext
  constructor
  · intro hr1
    have ht : tagReal k j₁ r₁ (m + k) := Or.inr ⟨by omega, by rw [Nat.add_sub_cancel]; exact hr1⟩
    rw [h1] at ht
    rcases ht with heq | ⟨_, hr2⟩
    · have := j₁.isLt; omega
    · rw [Nat.add_sub_cancel] at hr2; exact hr2
  · intro hr2
    have ht : tagReal k j₁ r₂ (m + k) := Or.inr ⟨by omega, by rw [Nat.add_sub_cancel]; exact hr2⟩
    rw [← h1] at ht
    rcases ht with heq | ⟨_, hr1⟩
    · have := j₁.isLt; omega
    · rw [Nat.add_sub_cancel] at hr1; exact hr1

theorem packType2_tagReal_iff (k : Nat) {α : Type} (T : α → Fin k → TapeObj 2)
    (β : α) (j : Fin k) (r : TapeObj 1) :
    packType2 k T β (tagReal k j r) ↔ T β j r := by
  constructor
  · rintro ⟨j', r', heq, hT⟩
    rcases part2_tagReal_inj k j j' r r' heq with ⟨rfl, rfl⟩
    exact hT
  · intro hT
    exact ⟨j, r, rfl, hT⟩

theorem part2_pack_comm (k : Nat) (α : Type) (W : WellOrder α)
    (T : α → Fin k → TapeObj 2) (a : α) (j : Fin k) (r : TapeObj 1) :
    (LimInfAt W (fun β => packType2 k T β (tagReal k j r)) a ↔ LimInfAt W (fun β => T β j r) a) ∧
    (LimSupAt W (fun β => packType2 k T β (tagReal k j r)) a ↔ LimSupAt W (fun β => T β j r) a) := by
  have heq : (fun β => packType2 k T β (tagReal k j r)) = (fun β => T β j r) := by
    funext β; exact propext (packType2_tagReal_iff k T β j r)
  rw [heq]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Explicit type-1 ITTM computing `tagReal k j r` on tape 1 at stage `ω`. -/
def tagMachine (k : Nat) (j : Fin k) : HigherITTM 0 where
  numStates := k + 4
  hStates := by omega
  tapeCount := fun _ => 2
  hTape0 := by omega
  prog := fun s =>
    if hs : s.val < k then
      .writeType1 ⟨1, by omega⟩ (decide (s.val = j.val)) .right ⟨s.val + 1, by omega⟩
    else if s.val = k then
      .branchType1 ⟨0, by omega⟩ ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩
    else if s.val = k + 1 then
      .writeType1 ⟨1, by omega⟩ true .right ⟨k + 3, by omega⟩
    else if s.val = k + 2 then
      .writeType1 ⟨1, by omega⟩ false .right ⟨k + 3, by omega⟩
    else
      .writeType1 ⟨0, by omega⟩ false .right ⟨k, by omega⟩

noncomputable def detStep {n : Nat} (M : HigherITTM n) (c : Config M) : Config M :=
  match M.prog c.state with
  | .halt => c
  | .branchType1 t sTrue sFalse =>
      if c.tapes ⟨0, Nat.zero_lt_succ n⟩ t (c.heads t) then
        { c with state := sTrue }
      else
        { c with state := sFalse }
  | .writeType1 t b mv sNext =>
      { state := sNext
        heads := updateHead c.heads t (applyMove (c.heads t) mv)
        tapes := updateTape c.tapes ⟨0, Nat.zero_lt_succ n⟩ t
          (setBit (i := 0) (c.tapes ⟨0, Nat.zero_lt_succ n⟩ t) (c.heads t) b) }
  | .branchHigher i src dst sTrue sFalse =>
      let S := c.tapes ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩ src
      let T := c.tapes ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ dst
      if T S then
        { c with state := sTrue }
      else
        { c with state := sFalse }
  | .writeHigher i src dst b sNext =>
      let S := c.tapes ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩ src
      let T := c.tapes ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ dst
      { state := sNext
        heads := c.heads
        tapes := updateTape c.tapes ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ dst
          (setBit (i := i.val + 1) T S b) }

theorem detStep_spec {n : Nat} (M : HigherITTM n) (c : Config M) : Step M c (detStep M c) := by
  dsimp only [Step, detStep]
  cases h : M.prog c.state
  · rfl
  · rename_i t sT sF
    by_cases hb : c.tapes ⟨0, Nat.zero_lt_succ n⟩ t (c.heads t)
    · dsimp only; rw [if_pos hb]; exact Or.inl ⟨hb, rfl⟩
    · dsimp only; rw [if_neg hb]; exact Or.inr ⟨hb, rfl⟩
  · rfl
  · rename_i i src dst sT sF
    by_cases hb : c.tapes ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ dst
        (c.tapes ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩ src)
    · dsimp only; rw [if_pos hb]; exact Or.inl ⟨hb, rfl⟩
    · dsimp only; rw [if_neg hb]; exact Or.inr ⟨hb, rfl⟩
  · rfl

noncomputable def natRun {n : Nat} (M : HigherITTM n) (c₀ : Config M) : Nat → Config M
  | 0 => c₀
  | m + 1 => detStep M (natRun M c₀ m)

theorem part2_tagMachine (k : Nat) (j : Fin k) (Wω : WellOrder (Option Nat))
    (hWnat : ∀ m n, Wω.lt (some m) (some n) ↔ m < n)
    (hWtop : ∀ m, Wω.lt (some m) none) :
    ∃ (M : HigherITTM 0) (ht1 : 1 < M.tapeCount ⟨0, Nat.zero_lt_succ 0⟩),
      ∀ (r : TapeObj 1),
        ∃ run : Option Nat → Config M,
          ValidRunFrom Wω M (initConfig M r) run ∧
          (run none).tapes ⟨0, Nat.zero_lt_succ 0⟩ ⟨1, ht1⟩ = tagReal k j r := by
  let M := tagMachine k j
  refine ⟨M, by dsimp [M, tagMachine]; decide, fun r => ?_⟩
  let f : Nat → Config M := natRun M (initConfig M r)
  -- Phase 1: for s ≤ k, f s has state s, head0 = 0, head1 = s, tape0 = r, tape1(x) ↔ x < s ∧ x = j.val
  have hphase1 : ∀ s (hs : s ≤ k),
      (f s).state = ⟨s, by dsimp [M, tagMachine]; omega⟩ ∧
      (f s).heads ⟨0, by dsimp [M, tagMachine]; decide⟩ = 0 ∧
      (f s).heads ⟨1, by dsimp [M, tagMachine]; decide⟩ = s ∧
      (f s).tapes ⟨0, by decide⟩ ⟨0, by dsimp [M, tagMachine]; decide⟩ = r ∧
      ∀ x : Nat, (f s).tapes ⟨0, by decide⟩ ⟨1, by dsimp [M, tagMachine]; decide⟩ x ↔ (x < s ∧ x = j.val) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨rfl, rfl, rfl, rfl, fun x => ⟨False.elim, fun h => by omega⟩⟩
    | succ s' ih =>
      intro hs
      rcases ih (by omega) with ⟨hst, hh0, hh1, ht0, ht1⟩
      have hprog : M.prog (f s').state =
          .writeType1 ⟨1, by dsimp [M, tagMachine]; omega⟩ (decide (s' = j.val)) .right ⟨s' + 1, by dsimp [M, tagMachine]; omega⟩ := by
        dsimp only [M, tagMachine]; rw [hst]; simp [show s' < k by omega]
      have hstep : f (s' + 1) = detStep M (f s') := rfl
      rw [hstep]; dsimp only [detStep]; rw [hprog]
      refine ⟨rfl, by dsimp [updateHead]; exact hh0, by dsimp [updateHead, applyMove]; omega,
        by dsimp [updateTape]; exact ht0, fun x => ?_⟩
      dsimp [updateTape, setBit]
      rw [hh1]
      by_cases hjeq : s' = j.val
      · rw [decide_eq_true hjeq]
        change (x = s' ∨ (f s').tapes 0 ⟨1, by dsimp [M, tagMachine]; decide⟩ x) ↔ _
        have ht1x : (f s').tapes 0 ⟨1, by dsimp [M, tagMachine]; decide⟩ x ↔ x < s' ∧ x = j.val := ht1 x
        rw [ht1x]
        constructor
        · rintro (rfl | ⟨h1, h2⟩) <;> omega
        · rintro ⟨h1, h2⟩
          by_cases hx : x = s'
          · exact Or.inl hx
          · exact Or.inr ⟨by omega, h2⟩
      · rw [decide_eq_false hjeq]
        change (x ≠ s' ∧ (f s').tapes 0 ⟨1, by dsimp [M, tagMachine]; decide⟩ x) ↔ _
        have ht1x : (f s').tapes 0 ⟨1, by dsimp [M, tagMachine]; decide⟩ x ↔ x < s' ∧ x = j.val := ht1 x
        rw [ht1x]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega, h2⟩
  -- Phase 2: for every m : Nat, at step k + 3 * m:
  -- state = k, head0 = m, head1 = k + m,
  -- tape0(x) ↔ (m ≤ x ∧ r x), tape1(x) ↔ (x < k + m ∧ tagReal k j r x)
  have hphase2 : ∀ m : Nat,
      (f (k + 3 * m)).state = ⟨k, by dsimp [M, tagMachine]; omega⟩ ∧
      (f (k + 3 * m)).heads ⟨0, by dsimp [M, tagMachine]; decide⟩ = m ∧
      (f (k + 3 * m)).heads ⟨1, by dsimp [M, tagMachine]; decide⟩ = k + m ∧
      (∀ x : Nat, m ≤ x → ((f (k + 3 * m)).tapes ⟨0, by decide⟩ ⟨0, by dsimp [M, tagMachine]; decide⟩ x ↔ r x)) ∧
      (∀ x : Nat, (f (k + 3 * m)).tapes ⟨0, by decide⟩ ⟨1, by dsimp [M, tagMachine]; decide⟩ x ↔ (x < k + m ∧ tagReal k j r x)) := by
    intro m
    induction m with
    | zero =>
      rcases hphase1 k (Nat.le_refl k) with ⟨hst, hh0, hh1, ht0, ht1⟩
      refine ⟨hst, hh0, hh1, fun x _ => by change (f k).tapes ⟨0, by decide⟩ ⟨0, by dsimp [M, tagMachine]; decide⟩ x ↔ r x; rw [ht0], fun x => ?_⟩
      change (f k).tapes ⟨0, by decide⟩ ⟨1, by dsimp [M, tagMachine]; decide⟩ x ↔ x < k + 0 ∧ tagReal k j r x
      rw [ht1 x]
      dsimp only [tagReal]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, Or.inl h2⟩
      · rintro ⟨h1, h2 | ⟨hge, _⟩⟩
        · exact ⟨by omega, h2⟩
        · omega
    | succ m' ih =>
      rcases ih with ⟨hst, hh0, hh1, ht0, ht1⟩
      have h3 : k + 3 * (m' + 1) = (k + 3 * m') + 3 := by omega
      rw [h3]
      -- Step 1: branchType1 at state k
      have hprog1 : M.prog (f (k + 3 * m')).state =
          .branchType1 ⟨0, by dsimp [M, tagMachine]; omega⟩ ⟨k + 1, by dsimp [M, tagMachine]; omega⟩ ⟨k + 2, by dsimp [M, tagMachine]; omega⟩ := by
        dsimp only [M, tagMachine]; rw [hst]; simp
      have hrm : (f (k + 3 * m')).tapes ⟨0, by decide⟩ ⟨0, by dsimp [M, tagMachine]; decide⟩
          ((f (k + 3 * m')).heads ⟨0, by dsimp [M, tagMachine]; decide⟩) ↔ r m' := by
        rw [hh0]; exact ht0 m' (Nat.le_refl m')
      by_cases hr : r m'
      · -- r m' holds: k -> k+1 -> k+3 -> k
        have hs1 : f (k + 3 * m' + 1) = { f (k + 3 * m') with state := ⟨k + 1, by dsimp [M, tagMachine]; omega⟩ } := by
          change detStep M (f (k + 3 * m')) = _
          dsimp only [detStep]; rw [hprog1]
          have ht : (f (k + 3 * m')).tapes ⟨0, by decide⟩ ⟨0, by dsimp [M, tagMachine]; decide⟩
              ((f (k + 3 * m')).heads ⟨0, by dsimp [M, tagMachine]; decide⟩) := hrm.mpr hr
          dsimp only; rw [if_pos ht]
        have hprog2 : M.prog (f (k + 3 * m' + 1)).state =
            .writeType1 ⟨1, by dsimp [M, tagMachine]; omega⟩ true .right ⟨k + 3, by dsimp [M, tagMachine]; omega⟩ := by
          dsimp only [M, tagMachine]; rw [hs1]; simp
        have hs2 : f (k + 3 * m' + 2) = detStep M (f (k + 3 * m' + 1)) := rfl
        have hprog3 : M.prog (f (k + 3 * m' + 2)).state =
            .writeType1 ⟨0, by dsimp [M, tagMachine]; omega⟩ false .right ⟨k, by dsimp [M, tagMachine]; omega⟩ := by
          rw [hs2]; dsimp only [detStep]; rw [hprog2]; dsimp only [M, tagMachine]; simp
        have hs3 : f (k + 3 * m' + 3) = detStep M (f (k + 3 * m' + 2)) := rfl
        rw [hs3]; dsimp only [detStep]; rw [hprog3, hs2]; dsimp only [detStep]; rw [hprog2, hs1]
        refine ⟨rfl, by dsimp [updateHead, applyMove]; exact congrArg (· + 1) hh0,
          by dsimp [updateHead, applyMove]; omega,
          fun x hx => by
            dsimp [updateTape, updateHead, setBit]; rw [hh0]
            have hne : x ≠ m' := by omega
            exact ⟨fun h => (ht0 x (by omega)).mp h.2, fun h => ⟨hne, (ht0 x (by omega)).mpr h⟩⟩,
          fun x => by
            dsimp [updateTape, setBit]; rw [hh1]
            have ht1x : (f (k + 3 * m')).tapes 0 ⟨1, by dsimp [M, tagMachine]; decide⟩ x ↔ x < k + m' ∧ tagReal k j r x := ht1 x
            rw [ht1x]
            constructor
            · rintro (rfl | ⟨h1, h2⟩)
              · exact ⟨by omega, Or.inr ⟨by omega, by rw [Nat.add_sub_cancel_left]; exact hr⟩⟩
              · exact ⟨by omega, h2⟩
            · rintro ⟨h1, h2⟩
              by_cases hx : x = k + m'
              · exact Or.inl hx
              · exact Or.inr ⟨by omega, h2⟩⟩
      · -- ¬ r m': k -> k+2 -> k+3 -> k
        have hs1 : f (k + 3 * m' + 1) = { f (k + 3 * m') with state := ⟨k + 2, by dsimp [M, tagMachine]; omega⟩ } := by
          change detStep M (f (k + 3 * m')) = _
          dsimp only [detStep]; rw [hprog1]
          have hf : ¬ (f (k + 3 * m')).tapes ⟨0, by decide⟩ ⟨0, by dsimp [M, tagMachine]; decide⟩
              ((f (k + 3 * m')).heads ⟨0, by dsimp [M, tagMachine]; decide⟩) := fun h => hr (hrm.mp h)
          dsimp only; rw [if_neg hf]
        have hprog2 : M.prog (f (k + 3 * m' + 1)).state =
            .writeType1 ⟨1, by dsimp [M, tagMachine]; omega⟩ false .right ⟨k + 3, by dsimp [M, tagMachine]; omega⟩ := by
          dsimp only [M, tagMachine]; rw [hs1]; simp; omega
        have hs2 : f (k + 3 * m' + 2) = detStep M (f (k + 3 * m' + 1)) := rfl
        have hprog3 : M.prog (f (k + 3 * m' + 2)).state =
            .writeType1 ⟨0, by dsimp [M, tagMachine]; omega⟩ false .right ⟨k, by dsimp [M, tagMachine]; omega⟩ := by
          rw [hs2]; dsimp only [detStep]; rw [hprog2]; dsimp only [M, tagMachine]; simp
        have hs3 : f (k + 3 * m' + 3) = detStep M (f (k + 3 * m' + 2)) := rfl
        rw [hs3]; dsimp only [detStep]; rw [hprog3, hs2]; dsimp only [detStep]; rw [hprog2, hs1]
        refine ⟨rfl, by dsimp [updateHead, applyMove]; exact congrArg (· + 1) hh0,
          by dsimp [updateHead, applyMove]; omega,
          fun x hx => by
            dsimp [updateTape, updateHead, setBit]; rw [hh0]
            have hne : x ≠ m' := by omega
            exact ⟨fun h => (ht0 x (by omega)).mp h.2, fun h => ⟨hne, (ht0 x (by omega)).mpr h⟩⟩,
          fun x => by
            dsimp [updateTape, setBit]; rw [hh1]
            have ht1x : (f (k + 3 * m')).tapes 0 ⟨1, by dsimp [M, tagMachine]; decide⟩ x ↔ x < k + m' ∧ tagReal k j r x := ht1 x
            rw [ht1x]
            constructor
            · rintro ⟨_, h1, h2⟩; exact ⟨by omega, h2⟩
            · rintro ⟨h1, h2⟩
              have hne : x ≠ k + m' := by
                intro hxeq; subst hxeq
                rcases h2 with hjeq | ⟨_, hr'⟩
                · have := j.isLt; omega
                · rw [Nat.add_sub_cancel_left] at hr'; exact hr hr'
              exact ⟨hne, by omega, h2⟩⟩
  -- For any n ≥ k, (f n).state ≥ k, and for any m, tape 1 at x is constant for all n ≥ k + 3 * (x + 1)!
  have hst_ge : ∀ n, k ≤ n → k ≤ (f n).state.val := by
    intro n hn
    let m := (n - k) / 3
    let rem := (n - k) % 3
    have hn_eq : n = k + 3 * m + rem := by omega
    have hrem : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
    rcases hphase2 m with ⟨hst, hh0, _, ht0, _⟩
    have hprog1 : M.prog (f (k + 3 * m)).state =
        .branchType1 ⟨0, by dsimp [M, tagMachine]; omega⟩ ⟨k + 1, by dsimp [M, tagMachine]; omega⟩ ⟨k + 2, by dsimp [M, tagMachine]; omega⟩ := by
      dsimp only [M, tagMachine]; rw [hst]; simp
    rcases hrem with h0 | h1 | h2
    · rw [hn_eq, h0, Nat.add_zero, hst]; exact Nat.le_refl k
    · rw [hn_eq, h1]
      change k ≤ (detStep M (f (k + 3 * m))).state.val
      dsimp only [detStep]; rw [hprog1]; dsimp only
      split <;> (dsimp only; omega)
    · rw [hn_eq, h2]
      change k ≤ (detStep M (detStep M (f (k + 3 * m)))).state.val
      have hpt : M.prog ⟨k + 1, by dsimp [M, tagMachine]; omega⟩ =
          .writeType1 ⟨1, by dsimp [M, tagMachine]; decide⟩ true .right ⟨k + 3, by dsimp [M, tagMachine]; omega⟩ := by
        dsimp [M, tagMachine]; simp
      have hpf : M.prog ⟨k + 2, by dsimp [M, tagMachine]; omega⟩ =
          .writeType1 ⟨1, by dsimp [M, tagMachine]; decide⟩ false .right ⟨k + 3, by dsimp [M, tagMachine]; omega⟩ := by
        dsimp [M, tagMachine]; simp; omega
      by_cases hb : (f (k + 3 * m)).tapes ⟨0, by decide⟩ ⟨0, by dsimp [M, tagMachine]; omega⟩ ((f (k + 3 * m)).heads ⟨0, by dsimp [M, tagMachine]; omega⟩)
      · have hs1 : detStep M (f (k + 3 * m)) = { f (k + 3 * m) with state := ⟨k + 1, by dsimp [M, tagMachine]; omega⟩ } := by
          dsimp only [detStep]; rw [hprog1]; dsimp only; rw [if_pos hb]
        rw [hs1]; dsimp only [detStep]; rw [hpt]; dsimp only; omega
      · have hs1 : detStep M (f (k + 3 * m)) = { f (k + 3 * m) with state := ⟨k + 2, by dsimp [M, tagMachine]; omega⟩ } := by
          dsimp only [detStep]; rw [hprog1]; dsimp only; rw [if_neg hb]
        rw [hs1]; dsimp only [detStep]; rw [hpf]; dsimp only; omega
  let t1 : Fin (M.tapeCount ⟨0, by decide⟩) := ⟨1, by dsimp [M, tagMachine]; decide⟩
  have hhead1_ge : ∀ n, k ≤ n → k + (n - k) / 3 ≤ (f n).heads t1 := by
    intro n hn
    let m := (n - k) / 3
    let rem := (n - k) % 3
    have hn_eq : n = k + 3 * m + rem := by omega
    have hrem : rem = 0 ∨ rem = 1 ∨ rem = 2 := by omega
    rcases hphase2 m with ⟨hst, _, hh1, _, _⟩
    have hprog1 : M.prog (f (k + 3 * m)).state =
        .branchType1 ⟨0, by dsimp [M, tagMachine]; omega⟩ ⟨k + 1, by dsimp [M, tagMachine]; omega⟩ ⟨k + 2, by dsimp [M, tagMachine]; omega⟩ := by
      dsimp only [M, tagMachine]; rw [hst]; simp
    rcases hrem with h0 | h1 | h2
    · rw [hn_eq, h0, Nat.add_zero, hh1]; omega
    · rw [hn_eq, h1]
      have hdiv : (k + 3 * m + 1 - k) / 3 = m := by omega
      rw [hdiv]
      change k + m ≤ (detStep M (f (k + 3 * m))).heads t1
      dsimp only [detStep]; rw [hprog1]; dsimp only
      split <;> (dsimp only [t1]; omega)
    · rw [hn_eq, h2]
      have hdiv : (k + 3 * m + 2 - k) / 3 = m := by omega
      rw [hdiv]
      change k + m ≤ (detStep M (detStep M (f (k + 3 * m)))).heads t1
      have hpt : M.prog ⟨k + 1, by dsimp [M, tagMachine]; omega⟩ =
          .writeType1 t1 true .right ⟨k + 3, by dsimp [M, tagMachine]; omega⟩ := by
        dsimp [M, tagMachine, t1]; simp
      have hpf : M.prog ⟨k + 2, by dsimp [M, tagMachine]; omega⟩ =
          .writeType1 t1 false .right ⟨k + 3, by dsimp [M, tagMachine]; omega⟩ := by
        dsimp [M, tagMachine, t1]; simp; omega
      by_cases hb : (f (k + 3 * m)).tapes ⟨0, by decide⟩ ⟨0, by dsimp [M, tagMachine]; omega⟩ ((f (k + 3 * m)).heads ⟨0, by dsimp [M, tagMachine]; omega⟩)
      · have hs1 : detStep M (f (k + 3 * m)) = { f (k + 3 * m) with state := ⟨k + 1, by dsimp [M, tagMachine]; omega⟩ } := by
          dsimp only [detStep]; rw [hprog1]; dsimp only; rw [if_pos hb]
        rw [hs1]; dsimp only [detStep]; rw [hpt]; dsimp only [updateHead, applyMove]; simp only [ite_true]; dsimp only [t1]; omega
      · have hs1 : detStep M (f (k + 3 * m)) = { f (k + 3 * m) with state := ⟨k + 2, by dsimp [M, tagMachine]; omega⟩ } := by
          dsimp only [detStep]; rw [hprog1]; dsimp only; rw [if_neg hb]
        rw [hs1]; dsimp only [detStep]; rw [hpf]; dsimp only [updateHead, applyMove]; simp only [ite_true]; dsimp only [t1]; omega
  have hstab1 : ∀ x n, k + 3 * (x + 1) ≤ n →
      ((f n).tapes ⟨0, by decide⟩ t1 x ↔ tagReal k j r x) := by
    intro x n hn
    have hstep_pres : ∀ m, k + 3 * (x + 1) ≤ m →
        ((f (m + 1)).tapes ⟨0, by decide⟩ t1 x ↔
         (f m).tapes ⟨0, by decide⟩ t1 x) := by
      intro m hm
      have hh : x < (f m).heads t1 := by
        have := hhead1_ge m (by omega); omega
      change (detStep M (f m)).tapes ⟨0, by decide⟩ t1 x ↔ _
      dsimp only [detStep]
      cases hprog : M.prog (f m).state
      · rfl
      · dsimp only; split <;> rfl
      · rename_i t b mv sNext
        dsimp only [updateTape]
        by_cases ht : t = t1
        · subst ht; simp only [ite_true, setBit]
          have hne : x ≠ (f m).heads t1 := by omega
          cases b
          · exact ⟨And.right, fun h => ⟨hne, h⟩⟩
          · exact ⟨fun h => h.resolve_left hne, Or.inr⟩
        · have ht' : t1 ≠ t := Ne.symm ht
          rw [dif_pos rfl, if_neg ht']
      · rename_i i _ _ _ _; exact Fin.elim0 i
      · rename_i i _ _ _ _; exact Fin.elim0 i
    have hbase : (f (k + 3 * (x + 1))).tapes ⟨0, by decide⟩ t1 x ↔ tagReal k j r x := by
      rw [(hphase2 (x + 1)).2.2.2.2 x]
      exact ⟨And.right, fun h => ⟨by omega, h⟩⟩
    obtain ⟨d, rfl⟩ : ∃ d, n = k + 3 * (x + 1) + d := ⟨n - (k + 3 * (x + 1)), by omega⟩
    induction d with
    | zero => exact hbase
    | succ d' ih => exact (hstep_pres (k + 3 * (x + 1) + d') (by omega)).trans (ih (by omega))
  -- Build the limit config at none
  let limCfg : Config M :=
    { state := ⟨k, by dsimp [M, tagMachine]; omega⟩
      heads := fun _ => 0
      tapes := fun i t x => LimInfAt Wω (fun β => match β with | some m => (f m).tapes i t x | none => False) none }
  let run : Option Nat → Config M := fun β =>
    match β with
    | some m => f m
    | none => limCfg
  have hlim_tape1 : limCfg.tapes ⟨0, by decide⟩ ⟨1, by dsimp [M, tagMachine]; decide⟩ = tagReal k j r := by
    funext (x : Nat)
    apply propext
    dsimp only [limCfg]
    constructor
    · rintro ⟨lam, hlam, hall⟩
      cases lam with
      | none => exact False.elim (Wω.irrefl none hlam)
      | some m0 =>
        let N := max m0 (k + 3 * (x + 1))
        have hnot : ¬ Wω.lt (some N) (some m0) := by rw [hWnat]; omega
        exact (hstab1 x N (by omega)).mp (hall (some N) hnot (hWtop N))
    · intro htag
      refine ⟨some (k + 3 * (x + 1)), hWtop _, fun β h1 h2 => ?_⟩
      cases β with
      | none => exact False.elim (Wω.irrefl none h2)
      | some m =>
        have hge : k + 3 * (x + 1) ≤ m := by
          by_cases hlt : m < k + 3 * (x + 1)
          · exact False.elim (h1 ((hWnat m _).mpr hlt))
          · omega
        exact (hstab1 x m hge).mpr htag
  refine ⟨run, ⟨?_, ?_, ?_⟩, hlim_tape1⟩
  · -- IsZero Wω a → run a = initConfig M r
    intro a ha
    cases a with
    | none => exact False.elim (ha (some 0) (hWtop 0))
    | some m =>
      cases m with
      | zero => rfl
      | succ m' => exact False.elim (ha (some 0) ((hWnat 0 (m' + 1)).mpr (Nat.zero_lt_succ m')))
  · -- IsSuccOf Wω b a → Step M (run b) (run a)
    intro b a ⟨hba, hno⟩
    cases b with
    | none =>
      cases a with
      | none => exact False.elim (Wω.irrefl none hba)
      | some m => exact False.elim (Wω.irrefl none (Wω.trans hba (hWtop m)))
    | some m =>
      cases a with
      | none => exact False.elim (hno (some (m + 1)) ((hWnat m (m + 1)).mpr (Nat.lt_succ_self m)) (hWtop (m + 1)))
      | some n =>
        have hmn : m < n := (hWnat m n).mp hba
        have hneq : n = m + 1 := by
          by_cases hgt : m + 1 < n
          · exact False.elim (hno (some (m + 1)) ((hWnat m (m + 1)).mpr (Nat.lt_succ_self m)) ((hWnat (m + 1) n).mpr hgt))
          · omega
        subst hneq
        exact detStep_spec M (f m)
  · -- IsLimit Wω a → IsLimitConfig Wω M run a (run a)
    intro a hlim
    cases a with
    | some m =>
      cases m with
      | zero =>
        rcases hlim.1 with ⟨b, hb⟩
        cases b with
        | none => exact False.elim (Wω.irrefl none (Wω.trans hb (hWtop 0)))
        | some n => have := (hWnat n 0).mp hb; omega
      | succ m' =>
        rcases hlim.2 (some m') ((hWnat m' (m' + 1)).mpr (Nat.lt_succ_self m')) with ⟨c, hc1, hc2⟩
        cases c with
        | none => exact False.elim (Wω.irrefl none (Wω.trans hc2 (hWtop (m' + 1))))
        | some q =>
          have h1 := (hWnat m' q).mp hc1
          have h2 := (hWnat q (m' + 1)).mp hc2
          omega
    | none =>
      refine ⟨?_, ?_, fun _ => rfl, ?_⟩
      · refine ⟨some k, hWtop k, fun β h1 h2 => ?_⟩
        cases β with
        | none => exact False.elim (Wω.irrefl none h2)
        | some m =>
          have hge : k ≤ m := by
            by_cases hlt : m < k
            · exact False.elim (h1 ((hWnat m k).mpr hlt))
            · omega
          exact hst_ge m hge
      · intro lam hlam
        cases lam with
        | none => exact False.elim (Wω.irrefl none hlam)
        | some m0 =>
          refine ⟨some (k + 3 * (m0 + 1)), (hWnat m0 _).mpr (by omega), hWtop _, (hphase2 (m0 + 1)).1⟩
      · intro i t x
        dsimp only [run, limCfg]
        constructor
        · rintro ⟨lam, hlam, hall⟩
          refine ⟨lam, hlam, fun β h1 h2 => ?_⟩
          cases β with
          | none => exact False.elim (Wω.irrefl none h2)
          | some m => exact hall (some m) h1 h2
        · rintro ⟨lam, hlam, hall⟩
          refine ⟨lam, hlam, fun β h1 h2 => ?_⟩
          cases β with
          | none => exact False.elim (Wω.irrefl none h2)
          | some m => exact hall (some m) h1 h2

/-! ## Section 3: Part 3 — `liminf` / `limsup` Duality -/

theorem part3_duality (α : Type) (W : WellOrder α) (P : α → Prop) (a : α) (hlim : IsLimit W a) :
    (LimInfAt W (fun β => ¬ P β) a ↔ ¬ LimSupAt W P a) ∧
    (LimSupAt W P a ↔ ¬ LimInfAt W (fun β => ¬ P β) a) := by
  have h1 : LimInfAt W (fun β => ¬ P β) a ↔ ¬ LimSupAt W P a := by
    constructor
    · rintro ⟨lam, hlam, hall⟩ hsup
      rcases hsup lam hlam with ⟨β, hlb, hba, hPβ⟩
      exact hall β (fun h => W.irrefl lam (W.trans hlb h)) hba hPβ
    · intro hnsup
      have hex : ∃ lam, W.lt lam a ∧ ¬ ∃ β, W.lt lam β ∧ W.lt β a ∧ P β :=
        Classical.byContradiction fun h => hnsup (fun lam hlam => Classical.byContradiction fun h' => h ⟨lam, hlam, h'⟩)
      rcases hex with ⟨lam, hlam, hno⟩
      rcases hlim.2 lam hlam with ⟨lam', hll', hl'a⟩
      refine ⟨lam', hl'a, fun β h1 h2 hPβ => ?_⟩
      have hlb : W.lt lam β := by
        rcases W.trichotomy lam' β with h | rfl | h
        · exact W.trans hll' h
        · exact hll'
        · exact False.elim (h1 h)
      exact hno ⟨β, hlb, h2, hPβ⟩
  exact ⟨h1, ⟨fun hs hi => h1.mp hi hs, fun hni => Classical.byContradiction fun hns => hni (h1.mpr hns)⟩⟩

/-! ## Section 4: Part 4 — Hamkins-Lewis-Welch Transfinite Looping Theorem -/

theorem part4_looping (n : Nat) (M : HigherITTM n) (Q δ : Type)
    (WQ : WellOrder Q) (Wδ : WellOrder δ) (W : WellOrder (Q × δ))
    (hW : ∀ p₁ p₂, W.lt p₁ p₂ ↔ WQ.lt p₁.1 p₂.1 ∨ (p₁.1 = p₂.1 ∧ Wδ.lt p₁.2 p₂.2))
    (hz : ∃ z : δ, IsZero Wδ z)
    (hnomax : ∀ r : δ, ∃ r' : δ, Wδ.lt r r')
    (c₀ : Config M) (seg : δ → Config M)
    (hvalid : ValidRunFrom Wδ M c₀ seg)
    (hle : ∀ r : δ, ConfigLe c₀ (seg r))
    (hglob : IsGlobalLimitConfig Wδ M seg c₀)
    (hnohalt : ∀ r : δ, ¬ IsHalted M (seg r)) :
    ValidRunFrom W M c₀ (fun p => seg p.2) ∧
    (∀ p : Q × δ, ¬ IsHalted M (seg p.2)) := by
  refine ⟨⟨?_, ?_, ?_⟩, fun p => hnohalt p.2⟩
  · -- Zero
    intro ⟨q, r⟩ hzW
    apply hvalid.1 r
    intro r' hr'
    exact hzW (q, r') ((hW (q, r') (q, r)).mpr (Or.inr ⟨rfl, hr'⟩))
  · -- Successor
    intro ⟨q₁, r₁⟩ ⟨q₂, r₂⟩ ⟨hlt, hno⟩
    rcases (hW (q₁, r₁) (q₂, r₂)).mp hlt with hq | ⟨rfl, hr⟩
    · exfalso
      rcases hnomax r₁ with ⟨r₁', hr₁'⟩
      exact hno (q₁, r₁') ((hW _ _).mpr (Or.inr ⟨rfl, hr₁'⟩)) ((hW _ _).mpr (Or.inl hq))
    · apply hvalid.2.1 r₁ r₂
      refine ⟨hr, fun r' hr1 hr2 => hno (q₁, r') ((hW _ _).mpr (Or.inr ⟨rfl, hr1⟩)) ((hW _ _).mpr (Or.inr ⟨rfl, hr2⟩))⟩
  · -- Limit
    intro ⟨q, r⟩ hlim
    by_cases hzr : IsZero Wδ r
    · -- r is zero in Wδ, so seg r = c₀!
      dsimp only
      rw [hvalid.1 r hzr]
      rcases hlim.1 with ⟨⟨q₀, r₀⟩, hlt0⟩
      have hq₀ : WQ.lt q₀ q := by
        rcases (hW (q₀, r₀) (q, r)).mp hlt0 with h | ⟨_, hr'⟩
        · exact h
        · exact False.elim (hzr r₀ hr')
      refine ⟨?_, ?_, hglob.2.2.1, ?_⟩
      · exact ⟨(q₀, r₀), hlt0, fun β _ _ => (hle β.2).1⟩
      · intro ⟨ql, rl⟩ hlam
        have hql : WQ.lt ql q := by
          rcases (hW (ql, rl) (q, r)).mp hlam with h | ⟨_, hr'⟩
          · exact h
          · exact False.elim (hzr rl hr')
        rcases hglob.2.1 rl with ⟨r', hr', hst⟩
        exact ⟨(ql, r'), (hW _ _).mpr (Or.inr ⟨rfl, hr'⟩), (hW _ _).mpr (Or.inl hql), hst⟩
      · intro i t x
        constructor
        · intro hx
          exact ⟨(q₀, r₀), hlt0, fun β _ _ => (hle β.2).2 i t x hx⟩
        · rintro ⟨⟨ql, rl⟩, hlam, hall⟩
          have hql : WQ.lt ql q := by
            rcases (hW (ql, rl) (q, r)).mp hlam with h | ⟨_, hr'⟩
            · exact h
            · exact False.elim (hzr rl hr')
          apply (hglob.2.2.2 i t x).mpr
          refine ⟨rl, fun r' hr' => ?_⟩
          have hnot : ¬ W.lt (ql, r') (ql, rl) := by
            intro h
            rcases (hW _ _).mp h with h1 | ⟨_, h2⟩
            · exact WQ.irrefl ql h1
            · exact hr' h2
          exact hall (ql, r') hnot ((hW _ _).mpr (Or.inl hql))
    · -- r is NOT zero in Wδ, so r is a limit in Wδ!
      have hlimδ : IsLimit Wδ r := by
        refine ⟨Classical.byContradiction fun hno => hzr (fun r' hr' => hno ⟨r', hr'⟩), fun r' hr' => ?_⟩
        rcases hlim.2 (q, r') ((hW _ _).mpr (Or.inr ⟨rfl, hr'⟩)) with ⟨⟨q', r''⟩, h1, h2⟩
        rcases (hW _ _).mp h1 with hq1 | ⟨hqeq1, hr1⟩
        · rcases (hW _ _).mp h2 with hq2 | ⟨hqeq2, _⟩
          · exact False.elim (WQ.irrefl q (WQ.trans hq1 hq2))
          · rw [hqeq2] at hq1; exact False.elim (WQ.irrefl q hq1)
        · rcases (hW _ _).mp h2 with hq2 | ⟨_, hr2⟩
          · rw [← hqeq1] at hq2; exact False.elim (WQ.irrefl q hq2)
          · exact ⟨r'', hr1, hr2⟩
      have hlc := hvalid.2.2 r hlimδ
      refine ⟨?_, ?_, hlc.2.2.1, ?_⟩
      · rcases hlc.1 with ⟨lam, hlam, hge⟩
        refine ⟨(q, lam), (hW _ _).mpr (Or.inr ⟨rfl, hlam⟩), fun ⟨q', r'⟩ h1 h2 => ?_⟩
        have hq' : q' = q := by
          rcases (hW _ _).mp h2 with hlt | ⟨heq, _⟩
          · exact False.elim (h1 ((hW _ _).mpr (Or.inl hlt)))
          · exact heq
        subst q'
        have hr1 : ¬ Wδ.lt r' lam := fun h => h1 ((hW _ _).mpr (Or.inr ⟨rfl, h⟩))
        have hr2 : Wδ.lt r' r := by
          rcases (hW _ _).mp h2 with h | ⟨_, h⟩
          · exact False.elim (WQ.irrefl q h)
          · exact h
        exact hge r' hr1 hr2
      · intro ⟨ql, rl⟩ hlam
        rcases (hW _ _).mp hlam with hq | ⟨hqeq, hr⟩
        · rcases hlimδ.1 with ⟨r0, hr0⟩
          rcases hlc.2.1 r0 hr0 with ⟨r', _, hr'r, hst⟩
          exact ⟨(q, r'), (hW _ _).mpr (Or.inl hq), (hW _ _).mpr (Or.inr ⟨rfl, hr'r⟩), hst⟩
        · dsimp only at hqeq; subst ql
          rcases hlc.2.1 rl hr with ⟨r', h1, h2, hst⟩
          exact ⟨(q, r'), (hW _ _).mpr (Or.inr ⟨rfl, h1⟩), (hW _ _).mpr (Or.inr ⟨rfl, h2⟩), hst⟩
      · intro i t x
        rw [hlc.2.2.2 i t x]
        constructor
        · rintro ⟨lam, hlam, hall⟩
          refine ⟨(q, lam), (hW _ _).mpr (Or.inr ⟨rfl, hlam⟩), fun ⟨q', r'⟩ h1 h2 => ?_⟩
          have hq' : q' = q := by
            rcases (hW _ _).mp h2 with hlt | ⟨heq, _⟩
            · exact False.elim (h1 ((hW _ _).mpr (Or.inl hlt)))
            · exact heq
          subst q'
          have hr1 : ¬ Wδ.lt r' lam := fun h => h1 ((hW _ _).mpr (Or.inr ⟨rfl, h⟩))
          have hr2 : Wδ.lt r' r := by
            rcases (hW _ _).mp h2 with h | ⟨_, h⟩
            · exact False.elim (WQ.irrefl q h)
            · exact h
          exact hall r' hr1 hr2
        · rintro ⟨⟨ql, rl⟩, hlam, hall⟩
          rcases (hW _ _).mp hlam with hq | ⟨hqeq, hr⟩
          · rcases hlimδ.1 with ⟨r0, hr0⟩
            refine ⟨r0, hr0, fun r' _ hr'r => ?_⟩
            have hnot : ¬ W.lt (q, r') (ql, rl) := fun h => by
              rcases (hW _ _).mp h with h1 | ⟨heq, _⟩
              · exact WQ.irrefl ql (WQ.trans hq h1)
              · subst heq; exact WQ.irrefl q hq
            exact hall (q, r') hnot ((hW _ _).mpr (Or.inr ⟨rfl, hr'r⟩))
          · dsimp only at hqeq; subst ql
            refine ⟨rl, hr, fun r' h1 h2 => ?_⟩
            have hnot : ¬ W.lt (q, r') (q, rl) := fun h => by
              rcases (hW _ _).mp h with h' | ⟨_, h'⟩
              · exact WQ.irrefl q h'
              · exact h1 h'
            exact hall (q, r') hnot ((hW _ _).mpr (Or.inr ⟨rfl, h2⟩))

/-! ## Section 5: Part 5 — Type-2 vs. Type-1 Finite-Time Separation -/

def eqOracleMachine : HigherITTM 1 where
  numStates := 4
  hStates := by decide
  tapeCount := fun i => if i.val = 0 then 2 else 1
  hTape0 := by decide
  prog := fun s =>
    match s.val with
    | 0 => .writeHigher ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ true ⟨1, by decide⟩
    | 1 => .branchHigher ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩
    | _ => .halt

theorem part5a :
    ∃ (M : HigherITTM 1) (sAcc sRej : Fin M.numStates),
      sAcc ≠ sRej ∧
      (∀ (W : WellOrder Nat), (∀ a b, W.lt a b ↔ a < b) →
        ∀ (r₁ r₂ : TapeObj 1),
          ∃ run : Nat → Config M,
            ValidRunFrom W M (initConfig2 M r₁ r₂) run ∧
            IsHalted M (run 3) ∧
            ((run 3).state = sAcc ↔ r₁ = r₂) ∧
            ((run 3).state = sRej ↔ r₁ ≠ r₂)) := by
  refine ⟨eqOracleMachine, ⟨2, by decide⟩, ⟨3, by decide⟩, by decide, fun W hW r₁ r₂ => ?_⟩
  let run := natRun eqOracleMachine (initConfig2 eqOracleMachine r₁ r₂)
  have hvalid : ValidRunFrom W eqOracleMachine (initConfig2 eqOracleMachine r₁ r₂) run := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      cases a with
      | zero => rfl
      | succ m => exact False.elim (ha 0 ((hW 0 (m + 1)).mpr (Nat.zero_lt_succ m)))
    · intro b a ⟨hba, hno⟩
      have hlt : b < a := (hW b a).mp hba
      have heq : a = b + 1 := by
        by_cases hgt : b + 1 < a
        · exact False.elim (hno (b + 1) ((hW b (b + 1)).mpr (Nat.lt_succ_self b)) ((hW (b + 1) a).mpr hgt))
        · omega
      subst heq
      exact detStep_spec eqOracleMachine (run b)
    · intro a hlim
      cases a with
      | zero => rcases hlim.1 with ⟨b, hb⟩; have := (hW b 0).mp hb; omega
      | succ m =>
        rcases hlim.2 m ((hW m (m + 1)).mpr (Nat.lt_succ_self m)) with ⟨c, h1, h2⟩
        have := (hW m c).mp h1; have := (hW c (m + 1)).mp h2; omega
  have h1_t : (run 1).tapes ⟨1, by decide⟩ ⟨0, by decide⟩ r₂ ↔ r₂ = r₁ := by
    change (detStep eqOracleMachine (initConfig2 eqOracleMachine r₁ r₂)).tapes ⟨1, by decide⟩ ⟨0, by decide⟩ r₂ ↔ _
    dsimp [detStep, eqOracleMachine, updateTape, setBit, initConfig2, emptyTape]
    exact ⟨fun h => h.resolve_right False.elim, Or.inl⟩
  by_cases heq : r₁ = r₂
  · have h2 : (run 2).state = ⟨2, by decide⟩ := by
      change (detStep eqOracleMachine (run 1)).state = ⟨2, by decide⟩
      dsimp only [detStep]
      have hst1 : (run 1).state = ⟨1, by decide⟩ := rfl
      have hprog1 : eqOracleMachine.prog (run 1).state =
          .branchHigher ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ := by
        rw [hst1]; rfl
      rw [hprog1]
      have hmem : (run 1).tapes ⟨1, by decide⟩ ⟨0, by decide⟩
          ((run 1).tapes ⟨0, by decide⟩ ⟨1, by decide⟩) := by
        have ht01 : (run 1).tapes ⟨0, by decide⟩ ⟨1, by decide⟩ = r₂ := rfl
        rw [ht01]; exact h1_t.mpr heq.symm
      dsimp only; rw [if_pos hmem]
    have h3 : run 3 = run 2 := by
      change detStep eqOracleMachine (run 2) = run 2
      dsimp only [detStep]
      have hprog2 : eqOracleMachine.prog (run 2).state = .halt := by rw [h2]; rfl
      rw [hprog2]
    refine ⟨run, hvalid, by rw [h3, IsHalted, h2]; rfl,
      ⟨fun _ => heq, fun _ => by rw [h3, h2]⟩,
      ⟨fun h => by rw [h3, h2] at h; exact False.elim (by cases h), fun hne => False.elim (hne heq)⟩⟩
  · have h2 : (run 2).state = ⟨3, by decide⟩ := by
      change (detStep eqOracleMachine (run 1)).state = ⟨3, by decide⟩
      dsimp only [detStep]
      have hst1 : (run 1).state = ⟨1, by decide⟩ := rfl
      have hprog1 : eqOracleMachine.prog (run 1).state =
          .branchHigher ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ := by
        rw [hst1]; rfl
      rw [hprog1]
      have hnmem : ¬ (run 1).tapes ⟨1, by decide⟩ ⟨0, by decide⟩
          ((run 1).tapes ⟨0, by decide⟩ ⟨1, by decide⟩) := by
        have ht01 : (run 1).tapes ⟨0, by decide⟩ ⟨1, by decide⟩ = r₂ := rfl
        rw [ht01]; exact fun h => heq (h1_t.mp h).symm
      dsimp only; rw [if_neg hnmem]
    have h3 : run 3 = run 2 := by
      change detStep eqOracleMachine (run 2) = run 2
      dsimp only [detStep]
      have hprog2 : eqOracleMachine.prog (run 2).state = .halt := by rw [h2]; rfl
      rw [hprog2]
    refine ⟨run, hvalid, by rw [h3, IsHalted, h2]; rfl,
      ⟨fun h => by rw [h3, h2] at h; exact False.elim (by cases h), fun h => False.elim (heq h)⟩,
      ⟨fun _ => heq, fun _ => by rw [h3, h2]⟩⟩

theorem part5b (M : HigherITTM 0) (K : Nat) (sAcc : Fin M.numStates) (W : WellOrder Nat)
    (hW : ∀ a b, W.lt a b ↔ a < b) :
    ¬ (∀ (r₁ r₂ : TapeObj 1) (run : Nat → Config M),
        ValidRunFrom W M (initConfig2 M r₁ r₂) run →
        ((run K).state = sAcc ↔ r₁ = r₂)) := by
  intro hdec
  let r₁ : TapeObj 1 := fun _ => False
  let r₂ : TapeObj 1 := fun m => m = K + 1
  have hne : r₁ ≠ r₂ := fun h => by
    have h1 : r₁ (K + 1) = r₂ (K + 1) := congrFun h (K + 1)
    have ht : r₂ (K + 1) := rfl
    rw [← h1] at ht; exact ht
  let run1 := natRun M (initConfig2 M r₁ r₁)
  let run2 := natRun M (initConfig2 M r₁ r₂)
  have hvalid : ∀ (a b : TapeObj 1), ValidRunFrom W M (initConfig2 M a b) (natRun M (initConfig2 M a b)) := by
    intro a b
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      cases x with
      | zero => rfl
      | succ m => exact False.elim (hx 0 ((hW 0 (m + 1)).mpr (Nat.zero_lt_succ m)))
    · intro x y ⟨hxy, hno⟩
      have hlt : x < y := (hW x y).mp hxy
      have heq : y = x + 1 := by
        by_cases hgt : x + 1 < y
        · exact False.elim (hno (x + 1) ((hW x (x + 1)).mpr (Nat.lt_succ_self x)) ((hW (x + 1) y).mpr hgt))
        · omega
      subst heq; exact detStep_spec M _
    · intro x hlim
      cases x with
      | zero => rcases hlim.1 with ⟨b, hb⟩; have := (hW b 0).mp hb; omega
      | succ m =>
        rcases hlim.2 m ((hW m (m + 1)).mpr (Nat.lt_succ_self m)) with ⟨c, h1, h2⟩
        have := (hW m c).mp h1; have := (hW c (m + 1)).mp h2; omega
  have hagree : ∀ t, t ≤ K →
      (run1 t).state = (run2 t).state ∧
      (run1 t).heads = (run2 t).heads ∧
      (∀ s, (run1 t).heads s ≤ t) ∧
      (∀ s (m : Nat), m ≤ K →
        ((run1 t).tapes ⟨0, by decide⟩ s m ↔ (run2 t).tapes ⟨0, by decide⟩ s m)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨rfl, rfl, fun _ => Nat.le_refl 0, fun s m hm => ?_⟩
      dsimp only [run1, run2, natRun, initConfig2]
      by_cases hs0 : s.val = 0
      · simp [hs0]
      · by_cases hs1 : s.val = 1
        · rw [dif_pos rfl, if_neg hs0, if_pos hs1, dif_pos rfl, if_neg hs0, if_pos hs1]
          exact ⟨False.elim, fun h => by have h' : m = K + 1 := h; omega⟩
        · simp [hs0, hs1]
    | succ t' ih =>
      intro ht
      rcases ih (by omega) with ⟨hst, hhd, hbd, htp⟩
      have h1_eq : run1 (t' + 1) = detStep M (run1 t') := rfl
      have h2_eq : run2 (t' + 1) = detStep M (run2 t') := rfl
      rw [h1_eq, h2_eq]
      dsimp only [detStep]
      rw [← hst]
      cases hprog : M.prog (run1 t').state
      · exact ⟨hst, hhd, fun s => Nat.le_trans (hbd s) (Nat.le_succ t'), htp⟩
      · rename_i s sT sF
        have hbit : (run1 t').tapes ⟨0, by decide⟩ s ((run1 t').heads s) ↔
                    (run2 t').tapes ⟨0, by decide⟩ s ((run2 t').heads s) := by
          rw [← hhd]; exact htp s _ (by have := hbd s; omega)
        by_cases hb : (run1 t').tapes ⟨0, by decide⟩ s ((run1 t').heads s)
        · have hb2 := hbit.mp hb
          dsimp only; rw [if_pos hb, if_pos hb2]
          exact ⟨rfl, hhd, fun s' => Nat.le_trans (hbd s') (Nat.le_succ t'), htp⟩
        · have hb2 : ¬ (run2 t').tapes ⟨0, by decide⟩ s ((run2 t').heads s) := fun h => hb (hbit.mpr h)
          dsimp only; rw [if_neg hb, if_neg hb2]
          exact ⟨rfl, hhd, fun s' => Nat.le_trans (hbd s') (Nat.le_succ t'), htp⟩
      · rename_i s b mv sNext
        refine ⟨rfl, by rw [hhd], fun s' => ?_, fun s' m hm => ?_⟩
        · dsimp only [updateHead]
          split
          · cases mv <;> dsimp [applyMove] <;> have := hbd s <;> omega
          · exact Nat.le_trans (hbd s') (Nat.le_succ t')
        · dsimp only [updateTape]
          by_cases hs' : s' = s
          · subst hs'; simp only [ite_true, setBit, ← hhd]
            have h : (run1 t').tapes 0 s' m ↔ (run2 t').tapes 0 s' m := htp s' m hm
            cases b <;> simp [h]
          · simp only [hs', ite_false]; exact htp s' m hm
      · rename_i i _ _ _ _; exact Fin.elim0 i
      · rename_i i _ _ _ _; exact Fin.elim0 i
  have heq_st : (run1 K).state = (run2 K).state := (hagree K (Nat.le_refl K)).1
  have h1 : (run1 K).state = sAcc := (hdec r₁ r₁ run1 (hvalid r₁ r₁)).mpr rfl
  rw [heq_st] at h1
  exact hne ((hdec r₁ r₂ run2 (hvalid r₁ r₂)).mp h1)

end Mo357397Proof

theorem OMA.solution : type_of% @OMA.S_mo_357397.main :=
  ⟨Mo357397Proof.part1_det,
   Mo357397Proof.part1_limit_laws,
   Mo357397Proof.part2_tagReal_inj,
   Mo357397Proof.part2_pack_comm,
   Mo357397Proof.part2_tagMachine,
   Mo357397Proof.part3_duality,
   Mo357397Proof.part4_looping,
   Mo357397Proof.part5a,
   Mo357397Proof.part5b⟩
