import OMAReductions.R_oeis_a338441_R1

open OMA.S_oeis_a338441

private theorem clash {p x y : ℕ} (hp : p.Prime) (co : x.Coprime y)
    (dx : p ∣ x) (dy : p ∣ y) : False :=
  hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left dx co) dy

theorem OMA.solution : OMA.R_oeis_a338441_R1.H2 := by
  intro extend f hf i m cut co hm unused
  let B := (Finset.range (i+1)).sup f
  have bound : ∀ j, j ≤ i → f j ≤ B := fun j h =>
    Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))
  obtain ⟨g,hg,start,large⟩ := extend m B hm
  let h := fun j : ℕ => if j ≤ i then f j else g (j-(i+1))
  have front : ∀ j, j ≤ i → h j = f j := fun j hj => if_pos hj
  have back : ∀ j, h (i+1+j) = g j := by
    intro j
    simp [h,show ¬i+1+j ≤ i by omega]
  have sep : ∀ j k, j ≤ i → f j ≠ g k := by
    intro j k hj
    cases k with
    | zero => rw [start]; exact unused j hj
    | succ k => exact ((bound j hj).trans_lt (large k)).ne
  have valid : Valid h := by
    refine ⟨?_,?_,?_⟩
    · intro a b eq
      unfold h at eq
      split_ifs at eq with ha hb hb
      · exact hf.1.1 eq
      · exact (sep a _ ha eq).elim
      · exact (sep b _ hb eq.symm).elim
      · have := hg.1 eq
        omega
    · intro j
      unfold h
      split
      · exact hf.1.2.1 _
      · exact hg.2.1 _
    intro p hp s ds hs
    by_cases hi : s ≤ i
    · rw [front _ hi] at ds
      rw [front _ (by omega)] at hs
      obtain ⟨d1,d2,d3⟩ := hf.1.2.2 p hp s ds hs
      have inside : s+2 ≤ i := by
        by_contra bad
        rcases (show i = s ∨ i = s+1 by omega) with rfl|rfl
        · exact clash hp cut ds d1
        · exact clash hp cut d1 d2
      rw [front _ (by omega),front _ inside]
      refine ⟨d1,d2,?_⟩
      by_cases endAt : s+2 = i
      · rw [show s+3 = i+1+0 by omega,back,start]
        exact fun d => clash hp co (by rwa [← endAt]) d
      · rw [front _ (by omega)]
        exact d3
    · obtain ⟨j,rfl⟩ : ∃ j, s = i+1+j := ⟨s-(i+1),by omega⟩
      rw [back] at ds
      have prev : j = 0 ∨ ¬ p ∣ g (j-1) := by
        rcases hs with e|ne
        · omega
        by_cases z : j = 0
        · exact .inl z
        rw [show i+1+j-1 = i+1+(j-1) by omega,back] at ne
        exact .inr ne
      simp only [add_assoc (i+1) j,back]
      exact hg.2.2 p hp j ds prev
  by_contra! less
  apply hf.2 h valid
  refine ⟨i+1,fun j hj => front j (by omega),?_⟩
  have e : h (i+1) = m := (back 0).trans start
  rwa [e]
