import OMAStatements.S_mo_154800
import Mathlib

/-!
# Proof of MathOverflow 154800 (Dedekind reals in Heyting-valued models)

We prove the equivalence `TrivialScales H ↔` rational-separation for Dedekind cuts in a
complete Heyting algebra (frame) `H`:
- (`→`) Every scale satisfying locatedness in `H` takes values only in `{⊤, ⊥}` at any
  point satisfying right-roundedness; hence distinct cuts must disagree with one taking
  truth value `⊤` and the other not `⊤` at some rational.
- (`←`) Any scale `a : ℚ → H` with `∀ p < q, a p ⊔ (a q ⇨ ⊥) = ⊤` is antitone; taking its
  right-rounded regularization `b q = ⨆ r > q, a r` truncated to `(p₀, q₀)` yields a cut `u`
  agreeing with `⊤` below `p₀` and `⊥` at/above `q₀`, which compared against the crisp cut
  at `p₀` forces `a q₀ = ⊥` whenever `a p₀ ≠ ⊤`.
-/

namespace OMA.P_mo_154800

open OMA.S_mo_154800

private lemma himp_self_eq_top {H : Type*} [Order.Frame H] (x : H) : x ⇨ x = ⊤ :=
  eq_top_iff.mpr (le_himp_iff.mpr inf_le_right)

private lemma bot_himp_bot_eq_top {H : Type*} [Order.Frame H] : (⊥ : H) ⇨ ⊥ = ⊤ :=
  himp_self_eq_top ⊥

private lemma himp_bot_mono {H : Type*} [Order.Frame H] {x y : H} (h : x ≤ y) :
    (y ⇨ ⊥) ≤ (x ⇨ ⊥) :=
  le_himp_iff.mpr (le_trans (inf_le_inf_left _ h) (le_himp_iff.mp le_rfl))

private lemma cut_crisp_of_trivial {H : Type*} [Order.Frame H]
    (htriv : TrivialScales H) {u : ℚ → H} (hu : IsCut u) (q : ℚ) :
    u q = ⊤ ∨ u q = ⊥ := by
  by_contra hq
  push Not at hq
  have hzero : ∀ r : {r : ℚ // q < r}, u r.1 = ⊥ := fun r => by
    rcases htriv u hu.located q r.1 r.2 with htop | hbot
    · exact absurd htop hq.1
    · exact hbot
  have hbot : u q = ⊥ := by
    rw [hu.rounded q]
    exact le_antisymm (iSup_le fun r => (hzero r).le) bot_le
  exact hq.2 hbot

theorem proof_main : ∀ (H : Type*) [Order.Frame H], TrivialScales H ↔
    (∀ u v : ℚ → H, IsCut u → IsCut v →
      (⨅ q, (u q ⇨ v q) ⊓ (v q ⇨ u q)) ≠ ⊤ →
      ∃ q, (u q = ⊤ ∧ v q ≠ ⊤) ∨ (v q = ⊤ ∧ u q ≠ ⊤)) := by
  intro H _
  constructor
  · intro htriv u v hCu hCv hne
    by_contra hno
    push Not at hno
    have heq : ∀ q : ℚ, u q = v q := fun q => by
      rcases cut_crisp_of_trivial htriv hCu q with hu | hu <;>
        rcases cut_crisp_of_trivial htriv hCv q with hv | hv
      · rw [hu, hv]
      · have hvtop : v q = ⊤ := (hno q).1 hu
        rw [hu, hvtop]
      · have hutop : u q = ⊤ := (hno q).2 hv
        rw [hutop, hv]
      · rw [hu, hv]
    apply hne
    refine iInf_eq_top.mpr fun q => ?_
    rw [heq q, himp_self_eq_top, inf_idem]
  · intro hsep a ha p₀ q₀ hpq
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hp₀, hq₀⟩
    have hbot_ne_top : (⊥ : H) ≠ ⊤ := fun hbt => hp₀ (by
      exact le_antisymm le_top (hbt ▸ bot_le))
    have hanti : ∀ p q : ℚ, p < q → a q ≤ a p := fun p q hlt => by
      have h1 : a q ⊓ (a q ⇨ ⊥) ≤ ⊥ := by
        rw [inf_comm]
        exact le_himp_iff.mp le_rfl
      have h2 : a q = (a q ⊓ a p) ⊔ (a q ⊓ (a q ⇨ ⊥)) := by
        calc a q = a q ⊓ ⊤ := (inf_top_eq _).symm
          _ = a q ⊓ (a p ⊔ (a q ⇨ ⊥)) := by rw [ha p q hlt]
          _ = (a q ⊓ a p) ⊔ (a q ⊓ (a q ⇨ ⊥)) := inf_sup_left _ _ _
      calc a q = (a q ⊓ a p) ⊔ (a q ⊓ (a q ⇨ ⊥)) := h2
        _ ≤ (a q ⊓ a p) ⊔ ⊥ := sup_le_sup_left h1 _
        _ = a q ⊓ a p := sup_bot_eq _
        _ ≤ a p := inf_le_right
    let b : ℚ → H := fun q => ⨆ r : {r : ℚ // q < r}, a r.1
    let u : ℚ → H := fun q => if q < p₀ then ⊤ else if q < q₀ then b q else ⊥
    let v : ℚ → H := fun q => if q < p₀ then ⊤ else ⊥
    have hb_mono : ∀ {p q : ℚ}, p ≤ q → b q ≤ b p := fun {p q} hpq' =>
      iSup_le fun r => le_iSup_of_le ⟨r.1, lt_of_le_of_lt hpq' r.2⟩ le_rfl
    have hCu : IsCut u :=
      { inhabited := by
          refine eq_top_iff.mpr ?_
          have hu1 : u (p₀ - 1) = ⊤ := by simp [u]
          exact hu1 ▸ le_iSup u (p₀ - 1)
        proper := by
          refine eq_top_iff.mpr ?_
          have huq : u q₀ = ⊥ := by simp [u, hpq.not_gt]
          have hbot : (u q₀ ⇨ ⊥) = ⊤ := by rw [huq, bot_himp_bot_eq_top]
          exact hbot ▸ le_iSup (fun q => u q ⇨ ⊥) q₀
        rounded := fun q => by
          by_cases h1 : q < p₀
          · have hq : u q = ⊤ := by simp [u, h1]
            rw [hq]
            refine le_antisymm ?_ (iSup_le fun _ => le_top)
            let r : ℚ := (q + p₀) / 2
            have hqr : q < r := by dsimp [r]; linarith
            have hrp : r < p₀ := by dsimp [r]; linarith
            have hur : u r = ⊤ := by simp [u, hrp]
            exact hur ▸ le_iSup (fun s : {s : ℚ // q < s} => u s.1) ⟨r, hqr⟩
          · by_cases h2 : q < q₀
            · have hq : u q = b q := by simp [u, h1, h2]
              rw [hq]
              refine le_antisymm ?_ (iSup_le fun r => ?_)
              · refine iSup_le fun s => ?_
                let r : ℚ := (q + min s.1 q₀) / 2
                have hqr : q < r := by
                  have := lt_min s.2 h2
                  dsimp [r]; linarith
                have hrq0 : r < q₀ := by
                  have := min_le_right s.1 q₀
                  dsimp [r]; linarith
                have hrs : r < s.1 := by
                  have := s.2
                  have := min_le_left s.1 q₀
                  dsimp [r]; linarith
                have hrnot : ¬ r < p₀ := not_lt.mpr (le_trans (not_lt.mp h1) hqr.le)
                have hur : u r = b r := by simp [u, hrnot, hrq0]
                have has : a s.1 ≤ b r := le_iSup (fun t : {t : ℚ // r < t} => a t.1) ⟨s.1, hrs⟩
                exact le_trans has (hur ▸ le_iSup (fun t : {t : ℚ // q < t} => u t.1) ⟨r, hqr⟩)
              · by_cases hr1 : r.1 < p₀
                · exact absurd (lt_of_le_of_lt (not_lt.mp h1) r.2) (not_lt.mpr hr1.le)
                · by_cases hr2 : r.1 < q₀
                  · have hur : u r.1 = b r.1 := by simp [u, hr1, hr2]
                    rw [hur]
                    exact hb_mono r.2.le
                  · have hur : u r.1 = ⊥ := by simp [u, hr1, hr2]
                    rw [hur]
                    exact bot_le
            · have hq : u q = ⊥ := by simp [u, h1, h2]
              rw [hq]
              refine le_antisymm bot_le (iSup_le fun r => ?_)
              have hr1 : ¬ r.1 < p₀ := not_lt.mpr (le_trans (not_lt.mp h1) r.2.le)
              have hr2 : ¬ r.1 < q₀ := not_lt.mpr (le_trans (not_lt.mp h2) r.2.le)
              have hur : u r.1 = ⊥ := by simp [u, hr1, hr2]
              rw [hur]
        located := fun p q hlt => by
          by_cases hp1 : p < p₀
          · have hp : u p = ⊤ := by simp [u, hp1]
            rw [hp, top_sup_eq]
          · by_cases hq2 : q < q₀
            · have hp2 : p < q₀ := lt_trans hlt hq2
              have hq1 : ¬ q < p₀ := not_lt.mpr (le_trans (not_lt.mp hp1) hlt.le)
              have hp : u p = b p := by simp [u, hp1, hp2]
              have hq : u q = b q := by simp [u, hq1, hq2]
              rw [hp, hq]
              let p' : ℚ := (2 * p + q) / 3
              let q' : ℚ := (p + 2 * q) / 3
              have hpp' : p < p' := by dsimp [p']; linarith
              have hp'q' : p' < q' := by dsimp [p', q']; linarith
              have hq'q : q' < q := by dsimp [q']; linarith
              have hbp : a p' ≤ b p := le_iSup (fun t : {t : ℚ // p < t} => a t.1) ⟨p', hpp'⟩
              have hbq : b q ≤ a q' := iSup_le fun s => hanti q' s.1 (lt_trans hq'q s.2)
              refine eq_top_iff.mpr ?_
              rw [← ha p' q' hp'q']
              exact sup_le_sup hbp (himp_bot_mono hbq)
            · have hq1 : ¬ q < p₀ := not_lt.mpr (le_trans (not_lt.mp hp1) hlt.le)
              have hq : u q = ⊥ := by simp [u, hq1, hq2]
              rw [hq, bot_himp_bot_eq_top, sup_top_eq] }
    have hCv : IsCut v :=
      { inhabited := by
          refine eq_top_iff.mpr ?_
          have hv1 : v (p₀ - 1) = ⊤ := by simp [v]
          exact hv1 ▸ le_iSup v (p₀ - 1)
        proper := by
          refine eq_top_iff.mpr ?_
          have hvp : v p₀ = ⊥ := by simp [v]
          have hbot : (v p₀ ⇨ ⊥) = ⊤ := by rw [hvp, bot_himp_bot_eq_top]
          exact hbot ▸ le_iSup (fun q => v q ⇨ ⊥) p₀
        rounded := fun q => by
          by_cases h1 : q < p₀
          · have hq : v q = ⊤ := by simp [v, h1]
            rw [hq]
            refine le_antisymm ?_ (iSup_le fun _ => le_top)
            let r : ℚ := (q + p₀) / 2
            have hqr : q < r := by dsimp [r]; linarith
            have hrp : r < p₀ := by dsimp [r]; linarith
            have hvr : v r = ⊤ := by simp [v, hrp]
            exact hvr ▸ le_iSup (fun s : {s : ℚ // q < s} => v s.1) ⟨r, hqr⟩
          · have hq : v q = ⊥ := by simp [v, h1]
            rw [hq]
            refine le_antisymm bot_le (iSup_le fun r => ?_)
            have hr1 : ¬ r.1 < p₀ := not_lt.mpr (le_trans (not_lt.mp h1) r.2.le)
            have hvr : v r.1 = ⊥ := by simp [v, hr1]
            rw [hvr]
        located := fun p q hlt => by
          by_cases hp1 : p < p₀
          · have hp : v p = ⊤ := by simp [v, hp1]
            rw [hp, top_sup_eq]
          · have hq1 : ¬ q < p₀ := not_lt.mpr (le_trans (not_lt.mp hp1) hlt.le)
            have hq : v q = ⊥ := by simp [v, hq1]
            rw [hq, bot_himp_bot_eq_top, sup_top_eq] }
    have hno_diff : ¬ ∃ q, (u q = ⊤ ∧ v q ≠ ⊤) ∨ (v q = ⊤ ∧ u q ≠ ⊤) := by
      rintro ⟨q, ⟨huq, hvq⟩ | ⟨hvq, huq⟩⟩
      · by_cases h1 : q < p₀
        · exact hvq (by simp [v, h1])
        · by_cases h2 : q < q₀
          · have hbq : b q = ⊤ := by simpa [u, h1, h2] using huq
            have hle : b q ≤ a p₀ := iSup_le fun s =>
              hanti p₀ s.1 (lt_of_le_of_lt (not_lt.mp h1) s.2)
            exact hp₀ (eq_top_iff.mpr (hbq ▸ hle))
          · have hbot : (⊥ : H) = ⊤ := by simpa [u, h1, h2] using huq
            exact hbot_ne_top hbot
      · by_cases h1 : q < p₀
        · exact huq (by simp [u, h1])
        · have hbot : (⊥ : H) = ⊤ := by simpa [v, h1] using hvq
          exact hbot_ne_top hbot
    have hall : (⨅ q, (u q ⇨ v q) ⊓ (v q ⇨ u q)) = ⊤ := by
      by_contra hne
      exact hno_diff (hsep u v hCu hCv hne)
    have hle_p₀ : ⊤ ≤ (u p₀ ⇨ v p₀) ⊓ (v p₀ ⇨ u p₀) :=
      hall ▸ iInf_le (fun q => (u q ⇨ v q) ⊓ (v q ⇨ u q)) p₀
    have hbp₀_himp : ⊤ ≤ b p₀ ⇨ ⊥ := by
      have h1 : ⊤ ≤ u p₀ ⇨ v p₀ := le_trans hle_p₀ inf_le_left
      simpa [u, v, hpq] using h1
    have hbp₀_bot : b p₀ ≤ ⊥ := by
      calc b p₀ = ⊤ ⊓ b p₀ := (top_inf_eq _).symm
        _ ≤ ⊥ := le_himp_iff.mp hbp₀_himp
    have haq₀_bot : a q₀ = ⊥ :=
      le_bot_iff.mp (le_trans (le_iSup (fun t : {t : ℚ // p₀ < t} => a t.1) ⟨q₀, hpq⟩) hbp₀_bot)
    exact hq₀ haq₀_bot

end OMA.P_mo_154800

theorem OMA.solution : type_of% @OMA.S_mo_154800.main := @OMA.P_mo_154800.proof_main
