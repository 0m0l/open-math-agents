import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R2

namespace R38

def adjBool (u v : Fin 27) : Bool :=
  ([145984, 42993812, 4522314, 8921764, 4346402, 35686488, 17843237, 17175562, 25304068, 17105945,
    67642304, 4735267, 2654609, 35701769, 8726608, 12922912, 2802180, 34668945, 68207236, 34675720,
    3014722, 85012512, 83920916, 67158282, 39846848, 84549666, 48497664].getD u 0).testBit v

def G27 : SimpleGraph (Fin 27) where
  Adj u v := adjBool u v
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

theorem tri : ∀ u v w : Fin 27, adjBool u v → adjBool u w → adjBool v w → False := by decide +kernel

def noIndep : ℕ → List (Fin 27) → ℕ → Bool
  | _, _, 0 => false
  | 0, l, k + 1 => l.length < k + 1
  | _ + 1, [], _ + 1 => true
  | fuel + 1, v :: vs, k + 1 =>
    vs.length < k || noIndep fuel (vs.filter (!adjBool v ·)) k && noIndep fuel vs (k + 1)

theorem cardle {S : Finset (Fin 27)} {l : List (Fin 27)} (hs : ∀ x ∈ S, x ∈ l) : S.card ≤ l.length :=
  (Finset.card_le_card fun x hx => List.mem_toFinset.2 (hs x hx)).trans (List.toFinset_card_le l)

theorem sound (fuel : ℕ) : ∀ l k, noIndep fuel l k = true → ∀ S : Finset (Fin 27),
    (∀ x ∈ S, x ∈ l) → S.card = k → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → adjBool x y = false) → False := by
  induction fuel with
  | zero =>
    rintro l (_ | k) h S hs hc - <;> simp [noIndep] at h
    have := cardle hs
    omega
  | succ fuel ih =>
    rintro l (_ | k) h S hs hc hi
    · simp [noIndep] at h
    have hl := cardle hs
    rcases l with _ | ⟨v, vs⟩
    · simp only [List.length_nil] at hl
      omega
    simp only [noIndep, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · simp only [List.length_cons] at hl
      omega
    by_cases hv : v ∈ S
    · refine ih _ _ h1 (S.erase v) (fun x hx => List.mem_filter.2 ⟨(List.mem_cons.1 (hs x
        (Finset.mem_of_mem_erase hx))).resolve_left (Finset.ne_of_mem_erase hx), ?_⟩) (by
        rw [Finset.card_erase_of_mem hv, hc]; rfl) fun x hx y hy => hi x (Finset.mem_of_mem_erase hx) y
        (Finset.mem_of_mem_erase hy)
      simp [hi v hv x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm]
    · exact ih _ _ h2 S (fun x hx => (List.mem_cons.1 (hs x hx)).resolve_left (by rintro rfl; exact hv hx)) hc hi

end R38

open R38 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R2.H3 := by
  refine ⟨G27, fun s hs => ?_, fun S hS => sound 27 (List.finRange 27) 8 (by decide +kernel) S
    (fun x _ => List.mem_finRange x) hS.2 fun x hx y hy hxy => Bool.eq_false_iff.2 (hS.1 hx hy hxy).2⟩
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.1 hs.2
  exact tri u v w (hs.1 (by simp) (by simp) huv) (hs.1 (by simp) (by simp) huw) (hs.1 (by simp) (by simp) hvw)
