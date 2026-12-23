import OMAStatements.S_mo_107895

open OMA.S_mo_107895

private def moment {n : ℕ} (xs : List ℕ) (w : ℕ → ZMod n) (k : ℕ) :=
  (xs.map fun x => w x * (x : ZMod n) ^ (k+1)).sum

private lemma extend {n : ℕ} (xs : List ℕ) (w : ℕ → ZMod n)
    (h : ∀ k < xs.length, moment xs w k = 0) (k : ℕ) : moment xs w k = 0 := by
  induction xs generalizing w k with
  | nil => rfl
  | cons a xs ih =>
    let v (x : ℕ) := ((x : ZMod n)-a)*w x
    have shift (l : List ℕ) (m : ℕ) :
        moment l w (m+1) = a*moment l w m + moment l v m := by
      induction l with
      | nil => simp [moment]
      | cons b l h =>
        simp [moment, v, pow_succ] at h ⊢
        linear_combination h
    have step (m : ℕ) : moment (a::xs) w (m+1) = a*moment (a::xs) w m + moment xs v m := by
      simpa [moment,v] using shift (a::xs) m
    induction k with
    | zero => exact h _ (by simp)
    | succ k hk =>
      rw [step, hk, mul_zero, zero_add]
      apply ih
      intro m hm
      simpa [h m (by simp; omega), h (m+1) (by simp; omega)] using (step m).symm

theorem OMA.solution : type_of% @OMA.S_mo_107895.main := by
  intro n xs _ _ _
  refine ⟨fun h k hk => h k (Finset.mem_Icc.mp hk).1, fun h k hk => ?_⟩
  rcases k with _ | m
  · omega
  have he (j : ℕ) : moment xs (fun _ => (1 : ZMod n)) j = (powerSum xs (j+1) : ZMod n) := by
    simp [moment,powerSum,List.map_map,Function.comp_def]
  rw [← ZMod.natCast_eq_zero_iff, ← he]
  apply extend
  intro j hj
  rw [he, ZMod.natCast_eq_zero_iff]
  exact h _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
