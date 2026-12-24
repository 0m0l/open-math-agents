import OMAStatements.S_mo_295924
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_295924.main := by
  intro a d hd
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro h
    refine ⟨by simp [h], fun n hn hnd => ?_, fun n => ?_⟩
    · rw [h, if_neg (fun hdv => absurd (Nat.le_of_dvd hn hdv) (by omega))]
    · simp only [h, Nat.dvd_add_self_right]
  · rintro ⟨h0, h1, h2⟩ n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases lt_or_ge n d with hn | hn
      · rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simp [h0]
        · rw [h1 n h hn, if_neg (fun hdv => absurd (Nat.le_of_dvd h hdv) (by omega))]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [h2, ih k (by omega)]
        simp only [Nat.dvd_add_self_right]
  · intro h
    refine ⟨⟨hd, by simp [h]⟩, fun n hn => ?_⟩
    obtain ⟨hpos, hne⟩ := hn
    by_cases hdv : d ∣ n
    · exact Nat.le_of_dvd hpos hdv
    · exact absurd (by rw [h, if_neg hdv]) hne
