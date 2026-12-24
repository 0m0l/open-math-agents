import OMAReductions.R_bb6_tetrational_c0de_R1

namespace OMA.P_bb6_tetrational_c0de_R1_H1

open OMA.S_bb6_tetrational_c0de
open OMA.R_bb6_tetrational_c0de_R1

def f (o : Option Cfg) : Option Cfg := o.bind step

lemma f_add (m n : ℕ) (x : Option Cfg) : f^[m + n] x = f^[n] (f^[m] x) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

lemma rep1_snoc (k : ℕ) (L : List Bool) :
    List.replicate k true ++ (true :: L) = List.replicate (k + 1) true ++ L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append] at ih ⊢
    rw [ih]

lemma sweep_right (k : ℕ) (L R : List Bool) :
    f^[5 * k] (some ⟨.E, L, false, List.replicate (k + 2) true ++ R⟩) =
      some ⟨.E, List.replicate k true ++ L, false, true :: true :: R⟩ := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih =>
    have h5 : f^[5] (some ⟨.E, L, false, true :: true :: true :: (List.replicate k true ++ R)⟩) =
        some ⟨.E, true :: L, false, true :: true :: (List.replicate k true ++ R)⟩ := rfl
    have hrew : 5 * (k + 1) = 5 + 5 * k := by omega
    have hR : List.replicate (k + 1 + 2) true ++ R =
        true :: true :: true :: (List.replicate k true ++ R) := by
      simp [List.replicate_succ]
    have hR2 : List.replicate (k + 2) true ++ R =
        true :: true :: (List.replicate k true ++ R) := by
      simp [List.replicate_succ]
    rw [hrew, f_add, hR, h5, ← hR2, ih (true :: L), rep1_snoc]

lemma sweep_E_left (k i : ℕ) (R : List Bool) :
    f^[k] (some ⟨.E, (List.replicate k true ++ List.replicate i false).tail,
      (List.replicate k true ++ List.replicate i false).headD false, R⟩) =
      some ⟨.E, List.replicate (i - 1) false, false, List.replicate k true ++ R⟩ := by
  induction k generalizing R with
  | zero =>
    cases i <;> rfl
  | succ k ih =>
    have h1 : f^[1] (some ⟨.E, List.replicate k true ++ List.replicate i false, true, R⟩) =
        some ⟨.E, (List.replicate k true ++ List.replicate i false).tail,
          (List.replicate k true ++ List.replicate i false).headD false, true :: R⟩ := rfl
    rw [Function.iterate_succ_apply]
    change f^[k] (f^[1] (some ⟨.E, List.replicate k true ++ List.replicate i false, true, R⟩)) = _
    rw [h1, ih (true :: R), rep1_snoc]

end OMA.P_bb6_tetrational_c0de_R1_H1

open OMA.S_bb6_tetrational_c0de OMA.R_bb6_tetrational_c0de_R1 OMA.P_bb6_tetrational_c0de_R1_H1 in
theorem OMA.solution : OMA.R_bb6_tetrational_c0de_R1.H1 := by
  intro X hX a b c k i j ha
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  refine ⟨6 * a' + 11, i - 1, j, by omega, ?_⟩
  change f^[6 * a' + 11] (some (X (a' + 2) b c k i j)) = some (X (a' + 2 - 2) (b + 3) c k (i - 1) j)
  rw [Nat.add_sub_cancel, hX, hX]
  set tailR := List.replicate b true ++ (List.replicate c [false, true]).flatten ++
    (List.replicate k [true, true, true, false, true]).flatten ++ true :: List.replicate j false

  have hR : List.replicate a' true ++ [false, true, false] ++ List.replicate (b + 3) true ++
      (List.replicate c [false, true]).flatten ++
      (List.replicate k [true, true, true, false, true]).flatten ++ true :: List.replicate j false =
      List.replicate a' true ++ (false :: true :: false :: true :: true :: true :: tailR) := by
    simp [tailR, List.replicate_succ, List.append_assoc]
  have hL' : List.replicate (a' + 2) true ++ [false, true, false] ++ List.replicate b true ++
      (List.replicate c [false, true]).flatten ++
      (List.replicate k [true, true, true, false, true]).flatten ++ true :: List.replicate j false =
      List.replicate (a' + 2) true ++ (false :: true :: false :: tailR) := by
    simp [tailR, List.append_assoc]
  rw [hL', hR]
  have hsplit : 6 * a' + 11 = 5 * a' + 10 + 1 + a' := by omega
  rw [hsplit, f_add, f_add, f_add, sweep_right]
  have hturn : f^[10] (some ⟨.E, List.replicate a' true ++ List.replicate i false, false,
      true :: true :: false :: true :: false :: tailR⟩) =
      some ⟨.F, List.replicate a' true ++ List.replicate i false, true,
      true :: false :: true :: true :: true :: tailR⟩ := rfl
  rw [hturn]
  have hF : f^[1] (some ⟨.F, List.replicate a' true ++ List.replicate i false, true,
      true :: false :: true :: true :: true :: tailR⟩) =
      some ⟨.E, (List.replicate a' true ++ List.replicate i false).tail,
        (List.replicate a' true ++ List.replicate i false).headD false,
        false :: true :: false :: true :: true :: true :: tailR⟩ := rfl
  rw [hF, sweep_E_left]

