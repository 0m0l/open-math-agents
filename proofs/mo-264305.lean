import OMAStatements.S_mo_264305
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_264305.main := by
  intro I _ _ _ hTP L M _ C stage φ Good hne hcard
  let Node := Σ i : I, {a : {j // j ≤ i} → M // Good i a}
  let level : Node → I := fun t => t.1
  let leT : Node → Node → Prop := fun s t =>
    ∃ h : s.1 ≤ t.1, ∀ j (hj : j ≤ s.1), s.2.1 ⟨j, hj⟩ = t.2.1 ⟨j, hj.trans h⟩
  have hrestr : ∀ (t : Node) (i : I) (hi : i ≤ t.1),
      Good i (fun j => t.2.1 ⟨j.1, j.2.trans hi⟩) := by
    intro t i hi c hc
    exact t.2.2 c (hc.trans hi)
  obtain ⟨b, hbl, hble⟩ := hTP Node level leT
    (fun t => ⟨le_rfl, fun _ _ => rfl⟩)
    (fun {s t r} ⟨h1, e1⟩ ⟨h2, e2⟩ => ⟨h1.trans h2, fun j hj => (e1 j hj).trans (e2 j _)⟩)
    (fun {s t} ⟨h, _⟩ => h)
    (by
      rintro ⟨i, a, ha⟩ ⟨i', a', ha'⟩ ⟨h, e⟩ hl
      simp only [level] at hl
      subst hl
      have : a = a' := funext fun ⟨j, hj⟩ => e j hj
      subst this
      rfl)
    (fun t i hi => ⟨⟨i, fun j => t.2.1 ⟨j.1, j.2.trans hi⟩, hrestr t i hi⟩, rfl,
      ⟨hi, fun _ _ => rfl⟩⟩)
    (by
      rintro ⟨i, a, ha⟩ ⟨i', a', ha'⟩ r ⟨h, e⟩ ⟨h', e'⟩ hl
      simp only [level] at hl
      subst hl
      have : a = a' := funext fun ⟨j, hj⟩ => (e j hj).trans (e' j hj).symm
      subst this
      rfl)
    (fun i => by
      obtain ⟨a, ha⟩ := hne i
      exact ⟨⟨⟨i, a, ha⟩, rfl⟩⟩)
    (fun i => by
      refine lt_of_le_of_lt ?_ (hcard i)
      refine Cardinal.mk_le_of_surjective (f := fun a : {a // Good i a} =>
        (⟨⟨i, a⟩, rfl⟩ : {t : Node // level t = i})) ?_
      rintro ⟨⟨i', a⟩, h⟩
      simp only [level] at h
      subst h
      exact ⟨a, rfl⟩)
  refine ⟨fun j => (b j).2.1 ⟨j, (hbl j).ge⟩, fun c => ?_⟩
  have hG := (b (stage c)).2.2 c (hbl (stage c)).ge
  convert hG using 2
  rename_i j
  obtain ⟨h, e⟩ := hble j.1 (stage c) j.2
  have := e j.1 (hbl j.1).ge
  exact this
