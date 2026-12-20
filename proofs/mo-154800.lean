import OMAStatements.S_mo_154800
import Mathlib


namespace OMA.S_mo_154800

theorem anti_of_loc {H : Type*} [Order.Frame H] (a : ℚ → H)
    (hloc : ∀ p q : ℚ, p < q → a p ⊔ (a q ⇨ ⊥) = ⊤) {s t : ℚ} (hst : s < t) : a t ≤ a s := by
  have h := hloc s t hst
  have : a t = a t ⊓ a s := by
    calc a t = a t ⊓ (a s ⊔ (a t ⇨ ⊥)) := by rw [h, inf_top_eq]
      _ = a t ⊓ a s := by rw [inf_sup_left, inf_himp, inf_bot_eq, sup_bot_eq]
  rw [this]; exact inf_le_right

theorem anti_of_rounded {H : Type*} [Order.Frame H] (c : ℚ → H)
    (hr : ∀ r, c r = ⨆ s : {s : ℚ // r < s}, c s) {s t : ℚ} (hst : s < t) : c t ≤ c s := by
  rw [hr s]; exact le_iSup (fun x : {x : ℚ // s < x} => c x) ⟨t, hst⟩

noncomputable def clamp {H : Type*} [Order.Frame H] (p q : ℚ) (c : ℚ → H) (r : ℚ) : H :=
  if r < p then ⊤ else if r < q then c r else ⊥

theorem clamp_cut {H : Type*} [Order.Frame H] (p q : ℚ) (hpq : p < q) (c : ℚ → H)
    (hr : ∀ r, c r = ⨆ s : {s : ℚ // r < s}, c s)
    (hloc : ∀ p q : ℚ, p < q → c p ⊔ (c q ⇨ ⊥) = ⊤) : IsCut (clamp p q c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply top_unique
    refine le_trans ?_ (le_iSup _ (p - 1))
    simp [clamp]
  · apply top_unique
    refine le_trans ?_ (le_iSup _ q)
    simp [clamp, not_lt.2 hpq.le]
  · intro r
    apply le_antisymm
    · by_cases h1 : r < p
      · have hm : r < (r + p) / 2 := by linarith
        refine le_trans ?_ (le_iSup (fun x : {x : ℚ // r < x} => clamp p q c x) ⟨_, hm⟩)
        have : (r + p) / 2 < p := by linarith
        simp [clamp, this]
      · by_cases h2 : r < q
        · have hm : r < (r + q) / 2 := by linarith
          have hm2 : (r + q) / 2 < q := by linarith
          have hm3 : ¬ (r + q) / 2 < p := by linarith
          simp only [clamp, h1, h2, if_false, if_true]
          rw [hr r]
          refine iSup_le fun s => ?_
          by_cases hsq : s.1 < q
          · refine le_trans ?_ (le_iSup (fun x : {x : ℚ // r < x} => clamp p q c x) s)
            have hs1 : ¬ s.1 < p := fun h => h1 (lt_trans s.2 h)
            simp only [clamp, hs1, hsq, if_false, if_true, le_refl]
          · refine le_trans ?_ (le_iSup (fun x : {x : ℚ // r < x} => clamp p q c x) ⟨_, hm⟩)
            simp only [clamp, hm3, hm2, if_false, if_true]
            exact anti_of_rounded c hr (lt_of_lt_of_le hm2 (not_lt.1 hsq))
        · simp only [clamp, h1, h2, if_false]
          exact bot_le
    · refine iSup_le fun s => ?_
      by_cases h1 : r < p
      · simp [clamp, h1]
      · have hs1 : ¬ s.1 < p := fun h => h1 (lt_trans s.2 h)
        by_cases h2 : r < q
        · simp only [clamp, h1, h2, hs1, if_false, if_true]
          split_ifs
          · exact anti_of_rounded c hr s.2
          · exact bot_le
        · have hs2 : ¬ s.1 < q := fun h => h2 (lt_trans s.2 h)
          simp [clamp, hs1, hs2]
  · intro p' q' hpq'
    by_cases h1 : p' < p
    · simp [clamp, h1]
    · by_cases h2 : q' < q
      · have h3 : ¬ q' < p := fun h => h1 (lt_trans hpq' h)
        have h4 : p' < q := lt_trans hpq' h2
        simp only [clamp, h1, h2, h3, h4, if_false, if_true]
        exact hloc p' q' hpq'
      · simp [clamp, h2, show ¬ q' < p from fun h => h1 (lt_trans hpq' h)]

theorem vals {H : Type*} [Order.Frame H] (hT : TrivialScales H) (u : ℚ → H) (hu : IsCut u)
    (q : ℚ) : u q = ⊥ ∨ u q = ⊤ := by
  by_cases h : u q = ⊤
  · exact Or.inr h
  · left
    rw [hu.rounded q]
    refine iSup_eq_bot.2 fun r => ?_
    rcases hT u hu.located q r r.2 with h' | h'
    · exact absurd h' h
    · exact h'

theorem fwd {H : Type*} [Order.Frame H] (hT : TrivialScales H) (u v : ℚ → H)
    (hu : IsCut u) (hv : IsCut v) (hne : (⨅ q, (u q ⇨ v q) ⊓ (v q ⇨ u q)) ≠ ⊤) :
    ∃ q, (u q = ⊤ ∧ v q ≠ ⊤) ∨ (v q = ⊤ ∧ u q ≠ ⊤) := by
  have : ∃ q, (u q ⇨ v q) ⊓ (v q ⇨ u q) ≠ ⊤ := by
    by_contra hc
    push Not at hc
    exact hne (iInf_eq_top.2 hc)
  obtain ⟨q, hq⟩ := this
  have hne' : u q ≠ v q := by
    intro he; rw [he] at hq; simp at hq
  refine ⟨q, ?_⟩
  rcases vals hT u hu q with h1 | h1 <;> rcases vals hT v hv q with h2 | h2
  · exact absurd (h1.trans h2.symm) hne'
  · right; exact ⟨h2, fun h => hne' (h.trans h2.symm)⟩
  · left; exact ⟨h1, fun h => hne' (h1.trans h.symm)⟩
  · exact absurd (h1.trans h2.symm) hne'

noncomputable def rnd {H : Type*} [Order.Frame H] (a : ℚ → H) (r : ℚ) : H :=
  ⨆ s : {s : ℚ // r < s}, a s

theorem rnd_rounded {H : Type*} [Order.Frame H] (a : ℚ → H) (r : ℚ) :
    rnd a r = ⨆ s : {s : ℚ // r < s}, rnd a s := by
  apply le_antisymm
  · refine iSup_le fun s => ?_
    have hm : r < (r + s.1) / 2 := by linarith [s.2]
    have hm2 : (r + s.1) / 2 < s.1 := by linarith [s.2]
    refine le_trans ?_ (le_iSup (fun x : {x : ℚ // r < x} => rnd a x) ⟨_, hm⟩)
    exact le_iSup (fun x : {x : ℚ // (r + s.1) / 2 < x} => a x) ⟨s.1, hm2⟩
  · refine iSup_le fun t => iSup_le fun s => ?_
    exact le_iSup (fun x : {x : ℚ // r < x} => a x) ⟨s.1, lt_trans t.2 s.2⟩

theorem rnd_le {H : Type*} [Order.Frame H] (a : ℚ → H)
    (hloc : ∀ p q : ℚ, p < q → a p ⊔ (a q ⇨ ⊥) = ⊤) {r t : ℚ} (h : r < t) : rnd a t ≤ a r :=
  iSup_le fun s => anti_of_loc a hloc (lt_trans h s.2)

theorem rnd_loc {H : Type*} [Order.Frame H] (a : ℚ → H)
    (hloc : ∀ p q : ℚ, p < q → a p ⊔ (a q ⇨ ⊥) = ⊤) :
    ∀ p q : ℚ, p < q → rnd a p ⊔ (rnd a q ⇨ ⊥) = ⊤ := by
  intro p q hpq
  have h1 : p < p + (q - p) / 3 := by linarith
  have h2 : p + (q - p) / 3 < p + 2 * (q - p) / 3 := by linarith
  have h3 : p + 2 * (q - p) / 3 < q := by linarith
  apply top_unique
  rw [← hloc _ _ h2]
  apply sup_le_sup
  · exact le_iSup (fun x : {x : ℚ // p < x} => a x) ⟨_, h1⟩
  · exact himp_le_himp_right (rnd_le a hloc h3)

theorem bwd {H : Type*} [Order.Frame H]
    (hR : ∀ u v : ℚ → H, IsCut u → IsCut v →
      (⨅ q, (u q ⇨ v q) ⊓ (v q ⇨ u q)) ≠ ⊤ →
      ∃ q, (u q = ⊤ ∧ v q ≠ ⊤) ∨ (v q = ⊤ ∧ u q ≠ ⊤)) : TrivialScales H := by
  intro a hloc p q hpq
  by_contra hc
  push Not at hc
  obtain ⟨ha, hb⟩ := hc
  have hbt : (⊥ : H) ≠ ⊤ := by
    intro h; apply ha; exact top_unique (h ▸ bot_le)
  have hu := clamp_cut p q hpq (rnd a) (rnd_rounded a) (rnd_loc a hloc)
  have hv := clamp_cut p q hpq (fun _ => (⊥ : H)) (fun r => by simp)
    (fun _ _ _ => by simp)
  have hbp : a q ≤ rnd a p := le_iSup (fun x : {x : ℚ // p < x} => a x) ⟨q, hpq⟩
  have hne : (⨅ r, (clamp p q (rnd a) r ⇨ clamp p q (fun _ => (⊥ : H)) r) ⊓
      (clamp p q (fun _ => (⊥ : H)) r ⇨ clamp p q (rnd a) r)) ≠ ⊤ := by
    intro h
    have h' := (iInf_eq_top.1 h) p
    simp only [clamp, lt_irrefl, hpq, if_false, if_true, bot_himp, inf_top_eq] at h'
    apply hb
    apply bot_unique
    refine le_trans hbp (le_of_eq ?_)
    calc rnd a p = rnd a p ⊓ (rnd a p ⇨ ⊥) := by rw [h', inf_top_eq]
      _ = ⊥ := by rw [inf_himp, inf_bot_eq]
  obtain ⟨r, hr⟩ := hR _ _ hu hv hne
  by_cases h1 : r < p
  · simp [clamp, h1] at hr
  · have hu' : clamp p q (rnd a) r ≠ ⊤ := by
      simp only [clamp, h1, if_false]
      split_ifs
      · intro h
        apply ha
        apply top_unique
        rw [← h]
        rcases eq_or_lt_of_le (not_lt.1 h1) with he | he
        · rw [← he]; exact iSup_le fun s => anti_of_loc a hloc s.2
        · exact (iSup_le fun s => anti_of_loc a hloc s.2).trans (anti_of_loc a hloc he)
      · exact hbt
    have hv' : clamp p q (fun _ => (⊥ : H)) r ≠ ⊤ := by
      simp only [clamp, h1, if_false]
      split_ifs <;> exact hbt
    rcases hr with hr | hr
    · exact hu' hr.1
    · exact hv' hr.1


end OMA.S_mo_154800

open OMA.S_mo_154800

theorem OMA.solution : type_of% @OMA.S_mo_154800.main := by
  intro H _
  exact ⟨fun hT u v hu hv hne => fwd hT u v hu hv hne, bwd⟩
