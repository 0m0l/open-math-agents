import OMAStatements.S_mo_485315
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_485315

theorem finDisj_lem (T : ArithTheory) (ψ : T.Form1) (hDP : DP T) :
    ∀ n : Nat, 1 ≤ n → T.Prov (T.finDisj ψ n) → ∃ k : Nat, k < n ∧ T.Prov (T.subst1 ψ k)
  | 0, h, _ => absurd h (by omega)
  | 1, _, h => ⟨0, by omega, h⟩
  | n + 2, _, h => by
      rcases hDP _ _ h with h1 | h1
      · obtain ⟨k, hk, hk'⟩ := finDisj_lem T ψ hDP (n + 1) (by omega) h1
        exact ⟨k, by omega, hk'⟩
      · exact ⟨n + 1, by omega, h1⟩

theorem unpair_surj_aux : ∀ s b a : Nat, a + b = s → ∃ c, unpairStep c = (a, b) := by
  intro s
  induction s with
  | zero =>
    intro b a h
    refine ⟨0, ?_⟩
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb; rfl
  | succ s ih =>
    intro b
    induction b with
    | zero =>
      intro a h
      obtain ⟨c, hc⟩ := ih s 0 (by omega)
      refine ⟨c + 1, ?_⟩
      simp only [unpairStep, hc]
      have : a = s + 1 := by omega
      subst this; rfl
    | succ b ihb =>
      intro a h
      obtain ⟨c, hc⟩ := ihb (a + 1) (by omega)
      refine ⟨c + 1, ?_⟩
      simp only [unpairStep, hc]

theorem unpair_surj (a b : Nat) : ∃ c, unpairStep c = (a, b) :=
  unpair_surj_aux (a + b) b a rfl

theorem nep_weakcr (T : ArithTheory) (hUI : HasUnivInst T) (hN : NEP T) : WeakCR T := by
  classical
  intro φ hall
  have hex : ∀ m : Nat, ∃ c : Nat,
      T.prf (unpairStep c).2 (T.subst1 (T.instX φ m) (unpairStep c).1) = true := by
    intro m
    obtain ⟨n, p, hp⟩ := hN _ (hUI φ m hall)
    obtain ⟨c, hc⟩ := unpair_surj n p
    exact ⟨c, by rw [hc]; exact hp⟩
  refine ⟨fun m => (unpairStep (Nat.find (hex m))).1, fun m => ?_, fun m => ?_⟩
  · refine ⟨Nat.find (hex m), rfl, Nat.find_spec (hex m), fun j hj => ?_⟩
    have := Nat.find_min (hex m) hj
    simpa using this
  · exact ⟨_, Nat.find_spec (hex m)⟩

theorem fb_dp_nep (T : ArithTheory) (hF : HasFriedmanBound T) (hDP : DP T) : NEP T := by
  intro ψ h
  obtain ⟨n, hn, hp⟩ := hF ψ h
  obtain ⟨k, _, hk⟩ := finDisj_lem T ψ hDP n hn hp
  exact ⟨k, hk⟩

theorem refl_icr (T : ArithTheory) (hUI : HasUnivInst T) (hF : HasFriedmanBound T)
    (hR : HasSearchReflection T) (hDP : DP T) : InternalCR T := by
  intro φ hall
  obtain ⟨f, hf, _⟩ := nep_weakcr T hUI (fb_dp_nep T hF hDP) φ hall
  obtain ⟨c, hc, hp⟩ := hR φ f hf
  exact ⟨c, fun m => by rw [hc]; exact hf m, hp⟩

theorem toy_ui (a d : Bool) : HasUnivInst (mkToyTheory a d) := by
  intro φ m h
  cases φ with
  | addK c => exact ⟨0, rfl⟩
  | false2 =>
    obtain ⟨p, hp⟩ := h
    exact absurd hp (by simp [mkToyTheory, toyCheck])

theorem toy_fb (a d : Bool) : HasFriedmanBound (mkToyTheory a d) := by
  intro ψ h
  cases ψ with
  | eqK k =>
    refine ⟨k + 1, by omega, 0, ?_⟩
    cases k with
    | zero => rfl
    | succ j =>
      simp [mkToyTheory, ArithTheory.finDisj, toyCheck]
  | false1 =>
    obtain ⟨p, hp⟩ := h
    exact absurd hp (by simp [mkToyTheory, toyCheck])

theorem toy_dp (a : Bool) : DP (mkToyTheory a false) := by
  intro α β h
  obtain ⟨p, hp⟩ := h
  have hp' : toyCheck a false (ToyForm.orF α β) = true := hp
  simp only [toyCheck, Bool.false_and, Bool.false_or, Bool.or_eq_true] at hp'
  rcases hp' with h1 | h1
  · exact Or.inl ⟨0, h1⟩
  · exact Or.inr ⟨0, h1⟩

theorem full_refl : HasSearchReflection thFull := by
  intro φ f hf
  cases φ with
  | addK c =>
    refine ⟨c, fun m => ?_, 0, ?_⟩
    · obtain ⟨c', h1, h2, _⟩ := hf m
      have h2' : toyCheck true false
          (if (unpairStep c').1 = m + c then ToyForm.tt else ToyForm.ff) = true := h2
      by_cases he : (unpairStep c').1 = m + c
      · show m + c = f m
        rw [← h1, he]
      · rw [if_neg he] at h2'
        exact absurd h2' (by simp [toyCheck])
    · show (true && decide (c = c)) = true
      simp
  | false2 =>
    obtain ⟨c', _, h2, _⟩ := hf 0
    exact absurd h2 (by simp [thFull, mkToyTheory, toyCheck])

end OMA.S_mo_485315

open OMA.S_mo_485315 in
theorem OMA.solution : type_of% @OMA.S_mo_485315.main := by
  refine ⟨⟨fun T ψ n hDP hn h => finDisj_lem T ψ hDP n hn h, fb_dp_nep⟩,
    ⟨nep_weakcr, fun T hUI hF hDP => nep_weakcr T hUI (fb_dp_nep T hF hDP)⟩,
    ⟨refl_icr, ?_⟩, ?_, ?_, ?_⟩
  · intro T hG hI φ hall
    obtain ⟨c, hc, hp⟩ := hI φ hall
    exact ⟨T.evalFn c, hc, hG c φ hp⟩
  · have hUI := toy_ui true false
    have hF := toy_fb true false
    have hDP := toy_dp true
    refine ⟨⟨0, rfl⟩, ?_, hUI, hF, full_refl, hDP, fb_dp_nep _ hF hDP,
      nep_weakcr _ hUI (fb_dp_nep _ hF hDP), refl_icr _ hUI hF full_refl hDP⟩
    rintro ⟨p, hp⟩
    exact absurd hp (by simp [thFull, mkToyTheory, toyCheck])
  · refine ⟨⟨0, rfl⟩, ?_, ?_⟩
    · rintro ⟨p, hp⟩
      exact absurd hp (by simp [thNoDP, mkToyTheory, toyCheck])
    · intro h
      rcases h ToyForm.atomA ToyForm.atomB ⟨0, rfl⟩ with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
        exact absurd hp (by simp [thNoDP, mkToyTheory, toyCheck])
  · have hUI := toy_ui false false
    have hF := toy_fb false false
    have hDP := toy_dp false
    refine ⟨⟨0, rfl⟩, ?_, hUI, hF, hDP, fb_dp_nep _ hF hDP,
      nep_weakcr _ hUI (fb_dp_nep _ hF hDP), ?_⟩
    · rintro ⟨p, hp⟩
      exact absurd hp (by simp [thDPNotInternalCR, mkToyTheory, toyCheck])
    · intro h
      obtain ⟨c, _, p, hp⟩ := h (ToyForm2.addK 0) ⟨0, rfl⟩
      exact absurd hp (by simp [thDPNotInternalCR, mkToyTheory, toyCheck])
