import OMAStatements.S_mo_84793

open OMA.S_mo_84793

theorem OMA.solution : type_of% @OMA.S_mo_84793.main := by
  classical
  intro n hn X Y Φ
  constructor
  · rintro ⟨g, hg⟩
    constructor
    · intro h f
      rw [hg (h ∘ f), hg f]
      rfl
    · intro S F hF y
      have heq : ((fun f => Φ f y) '' S) =
          ((fun f => f (g y)) '' S) := by
        congr 1
        funext f
        rw [hg f]
        rfl
      rw [heq, hg F]
      exact hF (g y)
  · rintro ⟨hu, hs⟩
    let t : Fin (n + 1) := Fin.last n
    have ht : ¬ t ≤ 0 := by
      change ¬ n ≤ 0
      omega
    have hconst (y : Y) : Φ (fun _ => t) y = t := by
      have e := congrFun (hu (fun _ => t) (fun _ => 0)) y
      exact e
    have hmono (u v : X → Fin (n + 1)) (hle : ∀ x, u x ≤ v x) (y : Y) :
        Φ u y ≤ Φ v y := by
      have hv : ∀ x, IsLUB ((fun f => f x) '' ({u, v} : Set (X → Fin (n + 1)))) (v x) := by
        intro x
        constructor
        · rintro b ⟨f, hf, rfl⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
          rcases hf with rfl | rfl
          · exact hle x
          · exact le_rfl
        · intro b hb
          exact hb ⟨v, by simp, rfl⟩
      exact (hs _ _ hv y).1 ⟨u, by simp, rfl⟩
    let ind (x : X) (w : X) : Fin (n + 1) := if w = x then t else 0
    have hi : ∀ w, IsLUB ((fun f => f w) '' Set.range ind) t := by
      intro w
      constructor
      · intro b hb
        exact Fin.le_last b
      · intro b hb
        have e : ind w w ∈ (fun f => f w) '' Set.range ind :=
          ⟨ind w, Set.mem_range_self w, rfl⟩
        simpa [ind] using hb e
    have hex (y : Y) : ∃ x, Φ (ind x) y ≠ 0 := by
      by_contra h
      push_neg at h
      have lub := hs (Set.range ind) (fun _ => t) hi y
      have hub : (0 : Fin (n + 1)) ∈ upperBounds ((fun f => Φ f y) '' Set.range ind) := by
        rintro b ⟨f, ⟨x, rfl⟩, rfl⟩
        exact le_of_eq (h x)
      exact ht (hconst y ▸ lub.2 hub)
    let g : Y → X := fun y => Classical.choose (hex y)
    refine ⟨g, ?_⟩
    intro f
    funext y
    have hx : Φ (ind (g y)) y ≠ 0 := Classical.choose_spec (hex y)
    change Φ f y = f (g y)
    by_contra hne
    let h (a : Fin (n + 1)) : Fin (n + 1) := if a = f (g y) then t else 0
    have hle : ∀ w, ind (g y) w ≤ (h ∘ f) w := by
      intro w
      by_cases e : w = g y
      · subst w
        simp [ind, h, Function.comp_def]
      · simp [ind, e, Fin.zero_le]
    have hm := hmono _ _ hle y
    have he := congrFun (hu h f) y
    change Φ (h ∘ f) y = h (Φ f y) at he
    rw [he] at hm
    simp [h, hne] at hm
    exact hx hm
