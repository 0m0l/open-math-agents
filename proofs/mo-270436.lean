import OMAStatements.S_mo_270436
open OMA.S_mo_270436
namespace OMAAux_S_mo_270436
open Filter
theorem main_aux : ∀ {G : Type} [Group G] [DecidableEq G] (w : ℕ → G), Function.Surjective w → (¬ LO G ↔ ∃ n, rejects w n = true)  := by
  intro G _ _ w hw
  have key : (∀ n, ∃ r, OMA.S_mo_270436.Good w n r) → OMA.S_mo_270436.LO G := by
    intro h
    choose r hr using h
    choose idx hidx using hw
    set U : Ultrafilter ℕ := Ultrafilter.of atTop with hUdef
    have hU : ∀ N, ∀ᶠ n in (U : Filter ℕ), N < n :=
      fun N => (Ultrafilter.of_le atTop) (eventually_gt_atTop N)
    let le : G → G → Prop := fun a b => ∀ᶠ n in (U : Filter ℕ),
      ∃ (ha : idx a < n) (hb : idx b < n), r n ⟨idx a, ha⟩ ⟨idx b, hb⟩ = true
    have total : ∀ a b, le a b ∨ le b a := by
      intro a b
      refine Ultrafilter.eventually_or.1 ((hU (max (idx a) (idx b))).mono fun n hn => ?_)
      have ha : idx a < n := lt_of_le_of_lt (le_max_left _ _) hn
      have hb : idx b < n := lt_of_le_of_lt (le_max_right _ _) hn
      rcases (hr n).2.1 ⟨idx a, ha⟩ ⟨idx b, hb⟩ with e | e
      · exact Or.inl ⟨ha, hb, e⟩
      · exact Or.inr ⟨hb, ha, e⟩
    have trans : ∀ a b c, le a b → le b c → le a c := by
      intro a b c h1 h2
      filter_upwards [h1, h2] with n e1 e2
      obtain ⟨ha, hb, e1⟩ := e1
      obtain ⟨_, hc, e2⟩ := e2
      exact ⟨ha, hc, (hr n).2.2.1 _ _ _ e1 e2⟩
    have anti : ∀ a b, le a b → le b a → a = b := by
      intro a b h1 h2
      obtain ⟨n, ⟨ha, hb, e1⟩, ⟨_, _, e2⟩⟩ := (h1.and h2).exists
      have := ((hr n).1 ⟨idx a, ha⟩ ⟨idx b, hb⟩).1 ⟨e1, e2⟩
      simpa [hidx] using this
    have inv : ∀ a b c, le b c → le (a * b) (a * c) := by
      intro a b c h1
      filter_upwards [h1, hU (max (idx (a * b)) (idx (a * c)))] with n e1 hn
      obtain ⟨hb, hc, e1⟩ := e1
      have hab : idx (a * b) < n := lt_of_le_of_lt (le_max_left _ _) hn
      have hac : idx (a * c) < n := lt_of_le_of_lt (le_max_right _ _) hn
      refine ⟨hab, hac, ?_⟩
      rw [(hr n).2.2.2 ⟨idx (a * b), hab⟩ ⟨idx (a * c), hac⟩ ⟨idx b, hb⟩ ⟨idx c, hc⟩
        (by simp only [hidx]; group)]
      exact e1
    exact ⟨{ le := le
             le_refl := fun a => (total a a).elim id id
             le_trans := trans
             le_antisymm := anti
             le_total := total
             toDecidableLE := Classical.decRel _ }, inv⟩
  have back : OMA.S_mo_270436.LO G → ∀ n, ∃ r, OMA.S_mo_270436.Good w n r := by
    rintro ⟨o, ho⟩ n
    letI := o
    have ho' : ∀ a b c : G, b ≤ c → a * b ≤ a * c := ho
    refine ⟨fun i j => decide (w i ≤ w j), ?_, ?_, ?_, ?_⟩
    · intro i j
      simp only [decide_eq_true_eq]
      exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
    · intro i j
      simp only [decide_eq_true_eq]
      exact le_total _ _
    · intro i j k
      simp only [decide_eq_true_eq]
      exact le_trans
    · intro i j k l h
      rw [decide_eq_decide]
      have e1 : w k * (w i)⁻¹ * w i = w k := by group
      have e2 : w k * (w i)⁻¹ * w j = w l := by rw [mul_assoc, h, mul_inv_cancel_left]
      have e3 : w i * (w k)⁻¹ * w k = w i := by group
      have e4 : w i * (w k)⁻¹ * w l = w j := by rw [mul_assoc, ← h, mul_inv_cancel_left]
      constructor
      · intro hle
        have := ho' (w k * (w i)⁻¹) _ _ hle
        rwa [e1, e2] at this
      · intro hle
        have := ho' (w i * (w k)⁻¹) _ _ hle
        rwa [e3, e4] at this
  have hr : ∀ n, OMA.S_mo_270436.rejects w n = true ↔ ¬ ∃ r, OMA.S_mo_270436.Good w n r := by
    intro n
    unfold OMA.S_mo_270436.rejects
    exact decide_eq_true_iff
  constructor
  · intro h
    by_contra hcon
    exact h (key fun n => by_contra fun h' => hcon ⟨n, (hr n).2 h'⟩)
  · rintro ⟨n, hn⟩ hlo
    exact (hr n).1 hn (back hlo n)
end OMAAux_S_mo_270436

theorem OMA.solution : type_of% @OMA.S_mo_270436.main := by exact @OMAAux_S_mo_270436.main_aux
