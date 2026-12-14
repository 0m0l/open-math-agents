import OMAStatements.S_mo_126941
import Mathlib

namespace OMA.S_mo_126941

theorem bn_var (k : Nat) : IsBetaNormal (.var k) = true := by
  first | rfl | simp [IsBetaNormal]

theorem bn_lam (t : Term) : IsBetaNormal (.lam t) = IsBetaNormal t := by
  first | rfl | simp [IsBetaNormal]

theorem bn_app_lam (u s : Term) : IsBetaNormal (.app (.lam u) s) = false := by
  first | rfl | simp [IsBetaNormal]

theorem bn_app_var (k : Nat) (s : Term) : IsBetaNormal (.app (.var k) s) = IsBetaNormal s := by
  first | rfl | simp [IsBetaNormal]

theorem bn_app_app (a b s : Term) :
    IsBetaNormal (.app (.app a b) s) = (IsBetaNormal (.app a b) && IsBetaNormal s) := by
  first | rfl | simp [IsBetaNormal]

theorem bn_app_both {a b : Term} (h : IsBetaNormal (.app a b) = true) :
    IsBetaNormal a = true ∧ IsBetaNormal b = true := by
  cases a with
  | var k => exact ⟨bn_var k, by rwa [bn_app_var] at h⟩
  | lam u => rw [bn_app_lam] at h; exact absurd h (by simp)
  | app x y => rw [bn_app_app] at h; simpa using h

theorem bn_of_nostep : ∀ t : Term, (¬ ∃ t', BetaStep t t') → IsBetaNormal t = true
  | .var k, _ => bn_var k
  | .lam t, h => by
      have h1 := bn_of_nostep t (fun ⟨t', ht'⟩ => h ⟨_, BetaStep.lam ht'⟩)
      rw [bn_lam]; exact h1
  | .app (.var k) s, h => by
      have h2 := bn_of_nostep s (fun ⟨t', ht'⟩ => h ⟨_, BetaStep.appR ht'⟩)
      rw [bn_app_var]; exact h2
  | .app (.lam u) s, h => absurd ⟨_, BetaStep.beta u s⟩ h
  | .app (.app a b) s, h => by
      have h1 := bn_of_nostep (.app a b) (fun ⟨t', ht'⟩ => h ⟨_, BetaStep.appL ht'⟩)
      have h2 := bn_of_nostep s (fun ⟨t', ht'⟩ => h ⟨_, BetaStep.appR ht'⟩)
      rw [bn_app_app, h1, h2] <;> rfl

theorem nostep_of_bn {t t' : Term} (h : BetaStep t t') : IsBetaNormal t = false := by
  induction h with
  | beta t s => exact bn_app_lam t s
  | @appL t₁ t₁' t₂ h ih =>
      cases t₁ with
      | var k => cases h
      | lam u => exact bn_app_lam u t₂
      | app a b => rw [bn_app_app, ih] <;> rfl
  | @appR t₁ t₂ t₂' h ih =>
      cases t₁ with
      | var k => rw [bn_app_var]; exact ih
      | lam u => exact bn_app_lam u t₂
      | app a b => rw [bn_app_app, ih] <;> simp
  | @lam t t' h ih => rw [bn_lam]; exact ih

theorem part1 (t : Term) : IsBetaNormal t = true ↔ ¬ ∃ t' : Term, BetaStep t t' :=
  ⟨fun h ⟨t', ht'⟩ => by rw [nostep_of_bn ht'] at h; exact absurd h (by simp), bn_of_nostep t⟩

theorem size_shift (d : Nat) : ∀ (c : Nat) (t : Term), termSize (shift d c t) = termSize t
  | c, .var k => by
      simp only [shift]; split <;> rfl
  | c, .app t₁ t₂ => by
      simp only [shift, termSize, size_shift d c t₁, size_shift d c t₂]
  | c, .lam t => by
      simp only [shift, termSize, size_shift d (c + 1) t]

theorem eta_size {t₁ t₂ : Term} (h : EtaStep t₁ t₂) : termSize t₂ < termSize t₁ := by
  induction h with
  | eta t => simp only [termSize, size_shift]; omega
  | appL h ih => simp only [termSize]; omega
  | appR h ih => simp only [termSize]; omega
  | lam h ih => simp only [termSize]; omega

theorem bn_shift (d : Nat) : ∀ (c : Nat) (t : Term), IsBetaNormal (shift d c t) = IsBetaNormal t
  | c, .var k => by simp only [shift]; split <;> rfl
  | c, .lam t => by
      have h1 := bn_shift d (c + 1) t
      simp only [shift, bn_lam, h1]
  | c, .app (.var k) s => by
      have h1 := bn_shift d c s
      simp only [shift]
      split <;> simp only [bn_app_var, h1]
  | c, .app (.lam u) s => by simp only [shift, bn_app_lam]
  | c, .app (.app a b) s => by
      have h1 := bn_shift d c (.app a b)
      have h2 := bn_shift d c s
      simp only [shift] at h1 ⊢
      rw [bn_app_app, bn_app_app, h1, h2]

theorem eta_app_shape {a b t' : Term} (h : EtaStep (.app a b) t') : ∃ a' b', t' = .app a' b' := by
  cases h <;> exact ⟨_, _, rfl⟩

theorem eta_bn {t₁ t₂ : Term} (h : EtaStep t₁ t₂) :
    IsBetaNormal t₁ = true → IsBetaNormal t₂ = true := by
  induction h with
  | eta t =>
      intro hb
      rw [bn_lam] at hb
      have h2 := (bn_app_both hb).1
      rwa [bn_shift] at h2
  | @appL t₁ t₁' t₂ h ih =>
      intro hb
      have h1 := ih (bn_app_both hb).1
      have h2 := (bn_app_both hb).2
      cases t₁ with
      | var k => cases h
      | lam u => rw [bn_app_lam] at hb; exact absurd hb (by simp)
      | app a b =>
          obtain ⟨a', b', rfl⟩ := eta_app_shape h
          rw [bn_app_app, h1, h2] <;> rfl
  | @appR t₁ t₂ t₂' h ih =>
      intro hb
      have h1 := (bn_app_both hb).1
      have h2 := ih (bn_app_both hb).2
      cases t₁ with
      | var k => rw [bn_app_var]; exact h2
      | lam u => rw [bn_app_lam] at hb; exact absurd hb (by simp)
      | app a b => rw [bn_app_app, h1, h2] <;> rfl
  | @lam t t' h ih =>
      intro hb
      rw [bn_lam] at hb ⊢
      exact ih hb

theorem en_var (k : Nat) : IsEtaNormal (.var k) = true := by
  first | rfl | simp [IsEtaNormal]

theorem en_app (a b : Term) : IsEtaNormal (.app a b) = (IsEtaNormal a && IsEtaNormal b) := by
  first | rfl | simp [IsEtaNormal]

theorem en_lam_app0 (u : Term) :
    IsEtaNormal (.lam (.app u (.var 0))) = (freeIn 0 u && IsEtaNormal u) := by
  first | rfl | simp [IsEtaNormal]

theorem en_lam_var (k : Nat) : IsEtaNormal (.lam (.var k)) = true := by
  first | rfl | simp [IsEtaNormal]

theorem en_lam_lam (t : Term) : IsEtaNormal (.lam (.lam t)) = IsEtaNormal (.lam t) := by
  first | rfl | simp [IsEtaNormal]

theorem en_lam_app_succ (u : Term) (k : Nat) :
    IsEtaNormal (.lam (.app u (.var (k + 1)))) = IsEtaNormal (.app u (.var (k + 1))) := by
  first | rfl | simp [IsEtaNormal]

theorem en_lam_app_app (u a b : Term) :
    IsEtaNormal (.lam (.app u (.app a b))) = IsEtaNormal (.app u (.app a b)) := by
  first | rfl | simp [IsEtaNormal]

theorem en_lam_app_lam (u a : Term) :
    IsEtaNormal (.lam (.app u (.lam a))) = IsEtaNormal (.app u (.lam a)) := by
  first | rfl | simp [IsEtaNormal]

theorem en_lam_of : ∀ t : Term, IsEtaNormal (.lam t) = true → IsEtaNormal t = true
  | .var k, _ => en_var k
  | .lam t, h => by rw [en_lam_lam] at h; exact h
  | .app u (.var 0), h => by
      rw [en_lam_app0] at h
      rw [en_app, en_var]
      simp only [Bool.and_eq_true] at h
      simp [h.2]
  | .app u (.var (k + 1)), h => by rw [en_lam_app_succ] at h; exact h
  | .app u (.app a b), h => by rw [en_lam_app_app] at h; exact h
  | .app u (.lam a), h => by rw [en_lam_app_lam] at h; exact h

theorem freeIn_shift : ∀ (c : Nat) (t : Term), freeIn c (shift 1 c t) = false
  | c, .var k => by
      simp only [shift]
      split
      · simp only [freeIn, decide_eq_false_iff_not]; omega
      · simp only [freeIn, decide_eq_false_iff_not]; omega
  | c, .app a b => by simp [shift, freeIn, freeIn_shift c a, freeIn_shift c b]
  | c, .lam t => by simp [shift, freeIn, freeIn_shift (c + 1) t]

theorem en_nostep {t t' : Term} (h : EtaStep t t') : IsEtaNormal t = false := by
  induction h with
  | eta t => rw [en_lam_app0, freeIn_shift] <;> rfl
  | appL h ih => rw [en_app, ih] <;> rfl
  | appR h ih => rw [en_app, ih] <;> simp
  | @lam t t' h ih =>
      cases hh : IsEtaNormal (.lam t)
      · rfl
      · exact absurd (en_lam_of t hh) (by rw [ih]; simp)

theorem unshift : ∀ (c : Nat) (u : Term), freeIn c u = false → ∃ u', u = shift 1 c u'
  | c, .var k, h => by
      simp only [freeIn, decide_eq_false_iff_not] at h
      by_cases hk : k < c
      · exact ⟨.var k, by simp only [shift, if_pos hk]⟩
      · refine ⟨.var (k - 1), ?_⟩
        have h1 : ¬ (k - 1 < c) := by omega
        have h2 : k - 1 + 1 = k := by omega
        simp only [shift, if_neg h1, h2]
  | c, .app a b, h => by
      simp only [freeIn, Bool.or_eq_false_iff] at h
      obtain ⟨a', ha⟩ := unshift c a h.1
      obtain ⟨b', hb⟩ := unshift c b h.2
      exact ⟨.app a' b', by simp only [shift, ← ha, ← hb]⟩
  | c, .lam t, h => by
      simp only [freeIn] at h
      obtain ⟨t', ht⟩ := unshift (c + 1) t h
      exact ⟨.lam t', by simp only [shift, ← ht]⟩

theorem en_step : ∀ t : Term, IsEtaNormal t = false → ∃ t', EtaStep t t'
  | .var k, h => by rw [en_var] at h; exact absurd h (by simp)
  | .app a b, h => by
      rw [en_app, Bool.and_eq_false_iff] at h
      rcases h with h | h
      · obtain ⟨a', ha⟩ := en_step a h
        exact ⟨_, EtaStep.appL ha⟩
      · obtain ⟨b', hb⟩ := en_step b h
        exact ⟨_, EtaStep.appR hb⟩
  | .lam (.var k), h => by rw [en_lam_var] at h; exact absurd h (by simp)
  | .lam (.lam t), h => by
      rw [en_lam_lam] at h
      obtain ⟨t', ht⟩ := en_step (.lam t) h
      exact ⟨_, EtaStep.lam ht⟩
  | .lam (.app u (.var 0)), h => by
      rw [en_lam_app0, Bool.and_eq_false_iff] at h
      rcases h with h | h
      · obtain ⟨u', rfl⟩ := unshift 0 u h
        exact ⟨_, EtaStep.eta u'⟩
      · obtain ⟨u', hu⟩ := en_step u h
        exact ⟨_, EtaStep.lam (EtaStep.appL hu)⟩
  | .lam (.app u (.var (k + 1))), h => by
      rw [en_lam_app_succ] at h
      obtain ⟨t', ht⟩ := en_step (.app u (.var (k + 1))) h
      exact ⟨_, EtaStep.lam ht⟩
  | .lam (.app u (.app a b)), h => by
      rw [en_lam_app_app] at h
      obtain ⟨t', ht⟩ := en_step (.app u (.app a b)) h
      exact ⟨_, EtaStep.lam ht⟩
  | .lam (.app u (.lam a)), h => by
      rw [en_lam_app_lam] at h
      obtain ⟨t', ht⟩ := en_step (.app u (.lam a)) h
      exact ⟨_, EtaStep.lam ht⟩

theorem shift_comm (d : Nat) : ∀ (b c : Nat) (t : Term), b ≤ c →
    shift d (c + 1) (shift 1 b t) = shift 1 b (shift d c t)
  | b, c, .var k, hbc => by
      by_cases h1 : k < b
      · have h2 : k < c + 1 := by omega
        have h3 : k < c := by omega
        simp only [shift, if_pos h1, if_pos h2, if_pos h3]
      · by_cases h3 : k < c
        · have h2 : k + 1 < c + 1 := by omega
          simp only [shift, if_neg h1, if_pos h2, if_pos h3]
        · have h2 : ¬ (k + 1 < c + 1) := by omega
          have h4 : ¬ (k + d < b) := by omega
          have h5 : k + 1 + d = k + d + 1 := by omega
          simp only [shift, if_neg h1, if_neg h2, if_neg h3, if_neg h4, h5]
  | b, c, .app a1 a2, hbc => by
      simp only [shift, shift_comm d b c a1 hbc, shift_comm d b c a2 hbc]
  | b, c, .lam t, hbc => by
      simp only [shift, shift_comm d (b + 1) (c + 1) t (by omega)]

theorem eta_shift {t t' : Term} (h : EtaStep t t') :
    ∀ d c, EtaStep (shift d c t) (shift d c t') := by
  induction h with
  | eta t =>
      intro d c
      have e : shift d c (.lam (.app (shift 1 0 t) (.var 0))) =
          .lam (.app (shift 1 0 (shift d c t)) (.var 0)) := by
        have h0 : (0 : Nat) < c + 1 := by omega
        simp only [shift, shift_comm d 0 c t (Nat.zero_le c), if_pos h0]
      rw [e]
      exact EtaStep.eta _
  | appL h ih => intro d c; simp only [shift]; exact EtaStep.appL (ih d c)
  | appR h ih => intro d c; simp only [shift]; exact EtaStep.appR (ih d c)
  | lam h ih => intro d c; simp only [shift]; exact EtaStep.lam (ih d (c + 1))

theorem shift_eq_var0 {d c : Nat} {w : Term} (h : Term.var 0 = shift d (c + 1) w) :
    w = .var 0 := by
  cases w with
  | var k =>
      by_cases hk : k < c + 1
      · simp only [shift, if_pos hk] at h
        exact h.symm
      · simp only [shift, if_neg hk] at h
        have h' := Term.var.inj h
        exfalso; omega
  | app a b => simp only [shift] at h; cases h
  | lam t => simp only [shift] at h; cases h

theorem shift_inv (d : Nat) : ∀ (v s : Term) (b c : Nat), b ≤ c →
    shift 1 b s = shift d (c + 1) v → ∃ s', v = shift 1 b s' ∧ s = shift d c s'
  | .var k, .var m, b, c, hbc, h => by
      by_cases h1 : m < b
      · by_cases h2 : k < c + 1
        · simp only [shift, if_pos h1, if_pos h2] at h
          have h' := Term.var.inj h
          subst h'
          have h3 : m < c := by omega
          exact ⟨.var m, by simp only [shift, if_pos h1], by simp only [shift, if_pos h3]⟩
        · simp only [shift, if_pos h1, if_neg h2] at h
          have h' := Term.var.inj h
          exfalso; omega
      · by_cases h2 : k < c + 1
        · simp only [shift, if_neg h1, if_pos h2] at h
          have h' := Term.var.inj h
          subst h'
          have h3 : m < c := by omega
          exact ⟨.var m, by simp only [shift, if_neg h1], by simp only [shift, if_pos h3]⟩
        · simp only [shift, if_neg h1, if_neg h2] at h
          have h' := Term.var.inj h
          have h3 : ¬ (k - 1 < b) := by omega
          have h4 : ¬ (k - 1 < c) := by omega
          have h5 : k - 1 + 1 = k := by omega
          have h6 : k - 1 + d = m := by omega
          exact ⟨.var (k - 1), by simp only [shift, if_neg h3, h5],
            by simp only [shift, if_neg h4, h6]⟩
  | .var k, .app s1 s2, b, c, hbc, h => by
      simp only [shift] at h; split at h <;> cases h
  | .var k, .lam s0, b, c, hbc, h => by
      simp only [shift] at h; split at h <;> cases h
  | .app v1 v2, .var m, b, c, hbc, h => by
      simp only [shift] at h; split at h <;> cases h
  | .app v1 v2, .app s1 s2, b, c, hbc, h => by
      simp only [shift] at h
      have h12 := Term.app.inj h
      obtain ⟨s1', e1, e1'⟩ := shift_inv d v1 s1 b c hbc h12.1
      obtain ⟨s2', e2, e2'⟩ := shift_inv d v2 s2 b c hbc h12.2
      exact ⟨.app s1' s2', by simp only [shift, ← e1, ← e2], by simp only [shift, ← e1', ← e2']⟩
  | .app v1 v2, .lam s0, b, c, hbc, h => by
      simp only [shift] at h; cases h
  | .lam v0, .var m, b, c, hbc, h => by
      simp only [shift] at h; split at h <;> cases h
  | .lam v0, .app s1 s2, b, c, hbc, h => by
      simp only [shift] at h; cases h
  | .lam v0, .lam s0, b, c, hbc, h => by
      simp only [shift] at h
      have h1 := Term.lam.inj h
      obtain ⟨s0', e, e'⟩ := shift_inv d v0 s0 (b + 1) (c + 1) (by omega) h1
      exact ⟨.lam s0', by simp only [shift, ← e], by simp only [shift, ← e']⟩

theorem shift_inj : ∀ (c : Nat) (s b : Term), shift 1 c s = shift 1 c b → s = b
  | c, .var k, .var m, h => by
      by_cases h1 : k < c
      · by_cases h2 : m < c
        · simp only [shift, if_pos h1, if_pos h2] at h
          exact h
        · simp only [shift, if_pos h1, if_neg h2] at h
          have h' := Term.var.inj h
          exfalso; omega
      · by_cases h2 : m < c
        · simp only [shift, if_neg h1, if_pos h2] at h
          have h' := Term.var.inj h
          exfalso; omega
        · simp only [shift, if_neg h1, if_neg h2] at h
          have h' := Term.var.inj h
          have h3 : k = m := by omega
          rw [h3]
  | c, .app s1 s2, .app b1 b2, h => by
      simp only [shift] at h
      have h12 := Term.app.inj h
      rw [shift_inj c s1 b1 h12.1, shift_inj c s2 b2 h12.2]
  | c, .lam s0, .lam b0, h => by
      simp only [shift] at h
      rw [shift_inj (c + 1) s0 b0 (Term.lam.inj h)]
  | c, .var k, .app _ _, h => by simp only [shift] at h; split at h <;> cases h
  | c, .var k, .lam _, h => by simp only [shift] at h; split at h <;> cases h
  | c, .app _ _, .var m, h => by simp only [shift] at h; split at h <;> cases h
  | c, .app _ _, .lam _, h => by simp only [shift] at h; cases h
  | c, .lam _, .var m, h => by simp only [shift] at h; split at h <;> cases h
  | c, .lam _, .app _ _, h => by simp only [shift] at h; cases h

theorem eta_inv {x s : Term} (h : EtaStep x s) : ∀ (d c : Nat) (t : Term), x = shift d c t →
    ∃ t', s = shift d c t' ∧ EtaStep t t' := by
  induction h with
  | eta s =>
      intro d c t e
      cases t with
      | var k => simp only [shift] at e; split at e <;> cases e
      | app t1 t2 => simp only [shift] at e; cases e
      | lam u =>
          simp only [shift] at e
          have e0 := Term.lam.inj e
          cases u with
          | var k => simp only [shift] at e0; split at e0 <;> cases e0
          | lam u0 => simp only [shift] at e0; cases e0
          | app v w =>
              simp only [shift] at e0
              have e12 := Term.app.inj e0
              have hw := shift_eq_var0 e12.2
              obtain ⟨s', hv, hs⟩ := shift_inv d v s 0 c (Nat.zero_le c) e12.1
              subst hw
              subst hv
              exact ⟨s', hs, EtaStep.eta s'⟩
  | @appL a a' b h ih =>
      intro d c t e
      cases t with
      | var k => simp only [shift] at e; split at e <;> cases e
      | lam u => simp only [shift] at e; cases e
      | app t1 t2 =>
          simp only [shift] at e
          have e12 := Term.app.inj e
          obtain ⟨t1', h1, h2⟩ := ih d c t1 e12.1
          exact ⟨.app t1' t2, by simp only [shift, h1, e12.2], EtaStep.appL h2⟩
  | @appR a b b' h ih =>
      intro d c t e
      cases t with
      | var k => simp only [shift] at e; split at e <;> cases e
      | lam u => simp only [shift] at e; cases e
      | app t1 t2 =>
          simp only [shift] at e
          have e12 := Term.app.inj e
          obtain ⟨t2', h1, h2⟩ := ih d c t2 e12.2
          exact ⟨.app t1 t2', by simp only [shift, h1, e12.1], EtaStep.appR h2⟩
  | @lam u u' h ih =>
      intro d c t e
      cases t with
      | var k => simp only [shift] at e; split at e <;> cases e
      | app t1 t2 => simp only [shift] at e; cases e
      | lam t0 =>
          simp only [shift] at e
          obtain ⟨t0', h1, h2⟩ := ih d (c + 1) t0 (Term.lam.inj e)
          exact ⟨.lam t0', by simp only [shift, h1], EtaStep.lam h2⟩

theorem eta_lam_inv {x b : Term} (h : EtaStep x b) : ∀ u, x = .lam u →
    (u = .app (shift 1 0 b) (.var 0)) ∨ ∃ u', b = .lam u' ∧ EtaStep u u' := by
  intro u e
  cases h with
  | eta _ => exact Or.inl (Term.lam.inj e).symm
  | appL h' => cases e
  | appR h' => cases e
  | lam h' =>
      have e' := Term.lam.inj e
      subst e'
      exact Or.inr ⟨_, rfl, h'⟩

theorem eta_diamond {t a : Term} (h1 : EtaStep t a) :
    ∀ b, EtaStep t b → a = b ∨ ∃ c, EtaStep a c ∧ EtaStep b c := by
  induction h1 with
  | eta s =>
      intro b h2
      rcases eta_lam_inv h2 _ rfl with e | ⟨u', rfl, hu⟩
      · exact Or.inl (shift_inj 0 s b (Term.app.inj e).1)
      · cases hu with
        | appL h' =>
            obtain ⟨s', rfl, hs⟩ := eta_inv h' 1 0 s rfl
            exact Or.inr ⟨s', hs, EtaStep.eta s'⟩
        | appR h' => cases h'
  | @appL p p' q h ih =>
      intro b h2
      cases h2 with
      | appL h' =>
          rcases ih _ h' with e | ⟨c, hc1, hc2⟩
          · exact Or.inl (by rw [e])
          · exact Or.inr ⟨.app c q, EtaStep.appL hc1, EtaStep.appL hc2⟩
      | appR h' =>
          exact Or.inr ⟨_, EtaStep.appR h', EtaStep.appL h⟩
  | @appR p q q' h ih =>
      intro b h2
      cases h2 with
      | appL h' =>
          exact Or.inr ⟨_, EtaStep.appL h', EtaStep.appR h⟩
      | appR h' =>
          rcases ih _ h' with e | ⟨c, hc1, hc2⟩
          · exact Or.inl (by rw [e])
          · exact Or.inr ⟨.app p c, EtaStep.appR hc1, EtaStep.appR hc2⟩
  | @lam u u' h ih =>
      intro b h2
      rcases eta_lam_inv h2 _ rfl with e | ⟨u'', rfl, hu⟩
      · subst e
        cases h with
        | appL h' =>
            obtain ⟨b', rfl, hb⟩ := eta_inv h' 1 0 b rfl
            exact Or.inr ⟨b', EtaStep.eta b', hb⟩
        | appR h' => cases h'
      · rcases ih _ hu with e | ⟨c, hc1, hc2⟩
        · exact Or.inl (by rw [e])
        · exact Or.inr ⟨.lam c, EtaStep.lam hc1, EtaStep.lam hc2⟩

theorem star_strip {α : Type} {R : α → α → Prop}
    (dia : ∀ t a b, R t a → R t b → a = b ∨ ∃ c, R a c ∧ R b c)
    {t u : α} (h : Star R t u) : (∀ v, ¬ R u v) → ∀ a, R t a → Star R a u := by
  induction h with
  | refl x => intro hn a ha; exact absurd ha (hn a)
  | @step x y z hxy hyz ih =>
      intro hn a ha
      rcases dia x a y ha hxy with e | ⟨c, hac, hyc⟩
      · rw [e]; exact hyz
      · exact Star.step hac (ih hn c hyc)

theorem star_nf_unique {α : Type} {R : α → α → Prop}
    (dia : ∀ t a b, R t a → R t b → a = b ∨ ∃ c, R a c ∧ R b c)
    {t u : α} (h : Star R t u) :
    (∀ w, ¬ R u w) → ∀ v, Star R t v → (∀ w, ¬ R v w) → u = v := by
  induction h with
  | refl x =>
      intro hn v hv hnv
      cases hv with
      | refl => rfl
      | step hxy hrest => exact absurd hxy (hn _)
  | @step x y z hxy hyz ih =>
      intro hn v hv hnv
      exact ih hn v (star_strip dia hv hnv y hxy) hnv

theorem size_pos (t : Term) : 0 < termSize t := by
  cases t <;> simp only [termSize] <;> omega

theorem eta_nf_exists : ∀ (n : Nat) (t : Term), termSize t ≤ n →
    ∃ u, Star EtaStep t u ∧ IsEtaNormal u = true
  | 0, t, h => by
      have := size_pos t
      exfalso; omega
  | n + 1, t, h => by
      cases hn : IsEtaNormal t
      · obtain ⟨t', ht'⟩ := en_step t hn
        have hlt := eta_size ht'
        obtain ⟨u, hu1, hu2⟩ := eta_nf_exists n t' (by omega)
        exact ⟨u, Star.step ht' hu1, hu2⟩
      · exact ⟨t, Star.refl t, hn⟩

theorem part4 : ∃ etaNorm : Term → Term,
    (∀ t : Term, Star EtaStep t (etaNorm t) ∧ IsEtaNormal (etaNorm t) = true) ∧
    (∀ t u : Term, Star EtaStep t u → IsEtaNormal u = true → u = etaNorm t) := by
  have ex : ∀ t : Term, ∃ u, Star EtaStep t u ∧ IsEtaNormal u = true :=
    fun t => eta_nf_exists (termSize t) t (Nat.le_refl _)
  choose f hf using ex
  refine ⟨f, hf, ?_⟩
  intro t u htu hu
  have nu : ∀ w, ¬ EtaStep u w := fun w hw => by
    have h0 := en_nostep hw
    rw [hu] at h0
    exact absurd h0 (by simp)
  have nf : ∀ w, ¬ EtaStep (f t) w := fun w hw => by
    have h0 := en_nostep hw
    rw [(hf t).2] at h0
    exact absurd h0 (by simp)
  exact star_nf_unique (fun _ _ b h1 h2 => eta_diamond h1 b h2) htu nu (f t) (hf t).1 nf

def MS (R : INRule) (m m' : Multiset (Nat × Nat) × Multiset Nat) : Prop :=
  ∃ p, p ∈ m.1 ∧ m'.1 = m.1.erase p + ((R.apply p.1 p.2).1 : Multiset (Nat × Nat)) ∧
    m'.2 = m.2 + ((R.apply p.1 p.2).2 : Multiset Nat)

def netMS (N : INet) : Multiset (Nat × Nat) × Multiset Nat :=
  ((N.active : Multiset (Nat × Nat)), (N.inert : Multiset Nat))

theorem MS_intro (R : INRule) (m1 : Multiset (Nat × Nat)) (m2 : Multiset Nat)
    (a1 : Multiset (Nat × Nat)) (a2 : Multiset Nat) (p : Nat × Nat)
    (hp : p ∈ m1) (h1 : a1 = m1.erase p + ((R.apply p.1 p.2).1 : Multiset (Nat × Nat)))
    (h2 : a2 = m2 + ((R.apply p.1 p.2).2 : Multiset Nat)) : MS R (m1, m2) (a1, a2) :=
  ⟨p, hp, h1, h2⟩

theorem net_core (L : List (Nat × Nat)) (i : Nat) (p : Nat × Nat) (P : List (Nat × Nat))
    (hi : L[i]? = some p) :
    p ∈ L ∧ ((L.take i ++ P ++ L.drop (i + 1) : List (Nat × Nat)) : Multiset (Nat × Nat)) =
      (L : Multiset (Nat × Nat)).erase p + (P : Multiset (Nat × Nat)) := by
  obtain ⟨hlt, hp⟩ := List.getElem?_eq_some_iff.1 hi
  have hmem : p ∈ L := by rw [← hp]; exact List.getElem_mem hlt
  have hsplit : L = L.take i ++ p :: L.drop (i + 1) := by
    rw [← hp, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  refine ⟨hmem, ?_⟩
  generalize L.take i = A at hsplit ⊢
  generalize L.drop (i + 1) = B at hsplit ⊢
  rw [hsplit]
  rw [← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.cons_coe,
    Multiset.add_cons, Multiset.erase_cons_head, add_right_comm]

theorem step_ms {R : INRule} {N N' : INet} (h : NetStep R N N') :
    ∃ p, p ∈ N.active ∧ (N'.active : Multiset (Nat × Nat)) =
        (N.active : Multiset (Nat × Nat)).erase p + ((R.apply p.1 p.2).1 : Multiset (Nat × Nat)) ∧
      N'.inert = N.inert ++ (R.apply p.1 p.2).2 := by
  obtain ⟨i, p, hi, h⟩ := h
  have h' : N'.active = N.active.take i ++ (R.apply p.1 p.2).1 ++ N.active.drop (i + 1) ∧
      N'.inert = N.inert ++ (R.apply p.1 p.2).2 := by
    revert h
    generalize R.apply p.1 p.2 = r
    obtain ⟨na, ni⟩ := r
    exact fun h => h
  refine ⟨p, (net_core N.active i p [] hi).1, ?_, h'.2⟩
  rw [h'.1]
  exact (net_core N.active i p (R.apply p.1 p.2).1 hi).2

theorem ms_step {R : INRule} {N : INet} {p : Nat × Nat} (hp : p ∈ N.active) :
    ∃ N', NetStep R N N' ∧ (N'.active : Multiset (Nat × Nat)) =
        (N.active : Multiset (Nat × Nat)).erase p + ((R.apply p.1 p.2).1 : Multiset (Nat × Nat)) ∧
      N'.inert = N.inert ++ (R.apply p.1 p.2).2 := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
  refine ⟨⟨N.active.take i ++ (R.apply p.1 p.2).1 ++ N.active.drop (i + 1),
    N.inert ++ (R.apply p.1 p.2).2⟩, ⟨i, p, hi, ?_⟩, (net_core _ i p _ hi).2, rfl⟩
  generalize R.apply p.1 p.2 = r
  obtain ⟨na, ni⟩ := r
  exact ⟨rfl, rfl⟩

theorem ms_of_step {R : INRule} {N N' : INet} (h : NetStep R N N') :
    MS R (netMS N) (netMS N') := by
  obtain ⟨p, hp, h1, h2⟩ := step_ms h
  refine MS_intro R _ _ _ _ p (Multiset.mem_coe.2 hp) h1 ?_
  rw [h2, Multiset.coe_add]

theorem ms_diamond (R : INRule) (m a b : Multiset (Nat × Nat) × Multiset Nat)
    (h1 : MS R m a) (h2 : MS R m b) : a = b ∨ ∃ c, MS R a c ∧ MS R b c := by
  obtain ⟨m1, m2⟩ := m
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨p, hp, ha1, ha2⟩ := h1
  obtain ⟨q, hq, hb1, hb2⟩ := h2
  have hp' : p ∈ m1 := hp
  have hq' : q ∈ m1 := hq
  have ha1' : a1 = m1.erase p + ((R.apply p.1 p.2).1 : Multiset (Nat × Nat)) := ha1
  have ha2' : a2 = m2 + ((R.apply p.1 p.2).2 : Multiset Nat) := ha2
  have hb1' : b1 = m1.erase q + ((R.apply q.1 q.2).1 : Multiset (Nat × Nat)) := hb1
  have hb2' : b2 = m2 + ((R.apply q.1 q.2).2 : Multiset Nat) := hb2
  by_cases hpq : p = q
  · subst hpq
    left
    rw [ha1', ha2', hb1', hb2']
  · right
    have hqa : q ∈ m1.erase p := (Multiset.mem_erase_of_ne (Ne.symm hpq)).2 hq'
    have hpb : p ∈ m1.erase q := (Multiset.mem_erase_of_ne hpq).2 hp'
    refine ⟨((m1.erase p).erase q + ((R.apply p.1 p.2).1 : Multiset (Nat × Nat)) +
        ((R.apply q.1 q.2).1 : Multiset (Nat × Nat)),
      m2 + ((R.apply p.1 p.2).2 : Multiset Nat) + ((R.apply q.1 q.2).2 : Multiset Nat)), ?_, ?_⟩
    · refine MS_intro R _ _ _ _ q ?_ ?_ ?_
      · rw [ha1']; exact Multiset.mem_add.2 (Or.inl hqa)
      · rw [ha1', Multiset.erase_add_left_pos _ hqa]
      · rw [ha2']
    · refine MS_intro R _ _ _ _ p ?_ ?_ ?_
      · rw [hb1']; exact Multiset.mem_add.2 (Or.inl hpb)
      · rw [hb1', Multiset.erase_add_left_pos _ hpb, Multiset.erase_comm, add_right_comm]
      · rw [hb2', add_right_comm]

theorem ms_normal {R : INRule} {N : INet} (h : IsNetNormal N) : ∀ v, ¬ MS R (netMS N) v := by
  rintro v ⟨p, hp, -⟩
  have hp' : p ∈ N.active := Multiset.mem_coe.1 hp
  have h' : N.active = [] := h
  rw [h'] at hp'
  cases hp'

theorem ms_star {R : INRule} {N N' : INet} (h : Star (NetStep R) N N') :
    Star (MS R) (netMS N) (netMS N') := by
  induction h with
  | refl x => exact Star.refl _
  | step hxy hyz ih => exact Star.step (ms_of_step hxy) ih

theorem part5 (R : INRule) (N N₁ N₂ : INet) (h1 : NetStep R N N₁) (h2 : NetStep R N N₂) :
    ∃ N₃ N₃' : INet, (NetEq N₁ N₃ ∨ NetStep R N₁ N₃) ∧ (NetEq N₂ N₃' ∨ NetStep R N₂ N₃') ∧
      NetEq N₃ N₃' := by
  obtain ⟨p, hp, ha1, ha2⟩ := step_ms h1
  obtain ⟨q, hq, hb1, hb2⟩ := step_ms h2
  by_cases hpq : p = q
  · subst hpq
    refine ⟨N₁, N₂, Or.inl ⟨List.Perm.refl _, List.Perm.refl _⟩,
      Or.inl ⟨List.Perm.refl _, List.Perm.refl _⟩, ?_, ?_⟩
    · exact Multiset.coe_eq_coe.1 (ha1.trans hb1.symm)
    · exact List.Perm.of_eq (by rw [ha2, hb2])
  · have hq0 : q ∈ (N.active : Multiset (Nat × Nat)).erase p :=
      (Multiset.mem_erase_of_ne (Ne.symm hpq)).2 (Multiset.mem_coe.2 hq)
    have hp0 : p ∈ (N.active : Multiset (Nat × Nat)).erase q :=
      (Multiset.mem_erase_of_ne hpq).2 (Multiset.mem_coe.2 hp)
    have hqa : q ∈ N₁.active := by
      have h0 : q ∈ (N₁.active : Multiset (Nat × Nat)) := by
        rw [ha1]; exact Multiset.mem_add.2 (Or.inl hq0)
      exact Multiset.mem_coe.1 h0
    have hpb : p ∈ N₂.active := by
      have h0 : p ∈ (N₂.active : Multiset (Nat × Nat)) := by
        rw [hb1]; exact Multiset.mem_add.2 (Or.inl hp0)
      exact Multiset.mem_coe.1 h0
    obtain ⟨N₃, hs3, hc1, hc2⟩ := ms_step (R := R) hqa
    obtain ⟨N₃', hs3', hd1, hd2⟩ := ms_step (R := R) hpb
    refine ⟨N₃, N₃', Or.inr hs3, Or.inr hs3', ?_, ?_⟩
    · apply Multiset.coe_eq_coe.1
      rw [hc1, hd1, ha1, hb1, Multiset.erase_add_left_pos _ hq0,
        Multiset.erase_add_left_pos _ hp0, Multiset.erase_comm, add_right_comm]
    · rw [hc2, hd2, ha2, hb2, List.append_assoc, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm

theorem part6 (R : INRule) (N N₁ N₂ : INet) (h1 : Star (NetStep R) N N₁)
    (h2 : Star (NetStep R) N N₂) (n1 : IsNetNormal N₁) (n2 : IsNetNormal N₂) : NetEq N₁ N₂ := by
  have e : netMS N₁ = netMS N₂ :=
    star_nf_unique (ms_diamond R) (ms_star h1) (ms_normal n1) _ (ms_star h2) (ms_normal n2)
  have e1 : (N₁.active : Multiset (Nat × Nat)) = (N₂.active : Multiset (Nat × Nat)) :=
    congrArg Prod.fst e
  have e2 : (N₁.inert : Multiset Nat) = (N₂.inert : Multiset Nat) := congrArg Prod.snd e
  exact ⟨Multiset.coe_eq_coe.1 e1, Multiset.coe_eq_coe.1 e2⟩

theorem part7 :
    IsBetaNormal (.lam (.app (shift 1 0 (.var 0)) (.var 0))) = true ∧
      IsBetaNormal (.var 0) = true ∧
      IsNetNormal (betaNet (.lam (.app (shift 1 0 (.var 0)) (.var 0)))) ∧
      IsNetNormal (betaNet (.var 0)) ∧
      betaNet (.lam (.app (shift 1 0 (.var 0)) (.var 0))) ≠ betaNet (.var 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · first | rfl | decide | simp [IsBetaNormal, shift]
  · first | rfl | decide | simp [IsBetaNormal]
  · first | exact rfl | simp [IsNetNormal, betaNet, shift]
  · first | exact rfl | simp [IsNetNormal, betaNet]
  · first | decide | simp [betaNet, shift]

end OMA.S_mo_126941

theorem OMA.solution : type_of% @OMA.S_mo_126941.main :=
  ⟨OMA.S_mo_126941.part1, fun _ _ h => OMA.S_mo_126941.eta_size h,
    fun _ _ hb h => OMA.S_mo_126941.eta_bn h hb, OMA.S_mo_126941.part4,
    OMA.S_mo_126941.part5, OMA.S_mo_126941.part6, OMA.S_mo_126941.part7⟩
