import OMAStatements.S_mo_207867

/-! Proof of the star-walk reduction. A walk on the unit star alternates hub and leaves,
so a walk with `L` vertices visits at most `(L + 1) / 2` leaves. The leaves of a walk that
visits every group give a cover of size `c` with `2 * c + 3 ≤ L`. Conversely, a cover of
size `m` gives the walk `false, hub, a1, hub, ..., am, hub, true` with `2 * m + 3` vertices. -/

namespace OMA.P207867

open GroupRoute Finset

variable {A : Type*}

theorem sw_tail {a b : Option (Leaf A)} {rest : List (Option (Leaf A))}
    (h : StarWalk (a :: b :: rest)) : StarWalk rest := by
  simp only [StarWalk] at h
  rcases rest with _ | ⟨c, _ | ⟨d, r⟩⟩
  · simp [StarWalk]
  · simp [StarWalk]
  · have h2 := h.2
    simp only [StarWalk] at h2 ⊢
    exact h2.2

theorem half : ∀ w : List (Option (Leaf A)), StarWalk w →
    2 * (w.filterMap id).length ≤ w.length + 1
  | [], _ => by simp
  | [a], _ => by cases a <;> simp
  | a :: b :: rest, h => by
    have ih := half rest (sw_tail h)
    simp only [StarWalk] at h
    have h1 := h.1
    cases a <;> cases b <;> simp at h1 ih ⊢ <;> omega

theorem extract [Fintype A] [DecidableEq A] {G : Type*} (groups : G → Finset A)
    (w : List (Option (Leaf A))) (hw : StarWalk w) (hv : Visits groups w) :
    ∃ chosen : Finset A, Covers groups chosen ∧ 2 * chosen.card + 3 ≤ w.length := by
  classical
  let c : Finset A := univ.filter (fun a => some (Sum.inr a) ∈ w)
  refine ⟨c, fun g => ?_, ?_⟩
  · obtain ⟨a, ha, hg⟩ := hv.2.2 g
    exact ⟨a, by simpa [c] using ha, hg⟩
  · have hsub : insert (Sum.inl false) (insert (Sum.inl true) (c.image (Sum.inr : A → Leaf A))) ⊆
        (w.filterMap id).toFinset := by
      intro x hx
      simp only [mem_insert, mem_image] at hx
      rw [List.mem_toFinset, List.mem_filterMap]
      rcases hx with rfl | rfl | ⟨a, ha, rfl⟩
      · exact ⟨_, hv.1, rfl⟩
      · exact ⟨_, hv.2.1, rfl⟩
      · exact ⟨_, (mem_filter.1 ha).2, rfl⟩
    have hcard := (card_le_card hsub).trans (List.toFinset_card_le _)
    rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp),
      card_image_of_injective _ (fun _ _ h => Sum.inr.inj h)] at hcard
    have := half w hw
    omega

def mk : List A → List (Option (Leaf A))
  | [] => [none, some (Sum.inl true)]
  | a :: l => none :: some (Sum.inr a) :: mk l

theorem mk_walk : ∀ (l : List A) (x : Leaf A), StarWalk (some x :: mk l)
  | [], x => by simp [mk, StarWalk]
  | a :: l, x => by
    have := mk_walk l (Sum.inr a)
    simp [mk, StarWalk, this]

theorem mk_length (l : List A) : (mk l).length = 2 * l.length + 2 := by
  induction l with
  | nil => simp [mk]
  | cons a l ih => simp [mk, ih]; omega

theorem mk_true (l : List A) : some (Sum.inl true) ∈ mk l := by
  induction l with
  | nil => simp [mk]
  | cons a l ih => simp [mk, ih]

theorem mk_mem {a : A} {l : List A} (h : a ∈ l) : some (Sum.inr a) ∈ mk l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp [mk]
    · simp [mk, ih h]

end OMA.P207867

open GroupRoute in
theorem OMA.solution : type_of% @OMA.S_mo_207867.main := by
  intro A G _ _ groups
  refine ⟨fun k => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨w, hw, hv, hl⟩
    obtain ⟨c, hc, hcard⟩ := OMA.P207867.extract groups w hw hv
    exact ⟨c, hc, by omega⟩
  · rintro ⟨c, hc, hk⟩
    refine ⟨some (Sum.inl false) :: OMA.P207867.mk c.toList, OMA.P207867.mk_walk _ _,
      ⟨by simp, by simp [OMA.P207867.mk_true], fun g => ?_⟩, ?_⟩
    · obtain ⟨a, ha, hg⟩ := hc g
      exact ⟨a, List.mem_cons_of_mem _ (OMA.P207867.mk_mem (by simpa using ha)), hg⟩
    · simp [OMA.P207867.mk_length]; omega
  · intro w hw hv k hk ε hε hl
    obtain ⟨c, hc, hcard⟩ := OMA.P207867.extract groups w hw hv
    refine ⟨c, hc, ?_⟩
    have h1 : ((2 * c.card + 2 : ℕ) : ℝ) ≤ ((w.length - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * c.card + 2 ≤ w.length - 1)
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast at h1
    nlinarith [mul_nonneg hε (sub_nonneg.2 hk')]
