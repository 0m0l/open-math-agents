import OMAReductions.R_oeis_a292349_R1

private theorem residue (m : ℤ) (d i r : ℕ) (h : (-2:ℤ)^d ≡ 1 [ZMOD m])
    (hi : i%d = r) : (-2:ℤ)^i ≡ (-2)^r [ZMOD m] := by
  have he : i = d*(i/d) + r := by rw [← hi]; exact (Nat.div_add_mod i d).symm
  have aux := (h.pow (i/d)).mul (Int.ModEq.refl ((-2:ℤ)^r))
  rw [← pow_mul, ← pow_add, one_pow, one_mul, ← he] at aux
  exact aux

private theorem five (x : ℤ) (h : x%5 ≠ 0) :
    ∃ r : ℕ, r < 4 ∧ (-2:ℤ)^r ≡ x [ZMOD 5] := by
  have : x%5 = 1 ∨ x%5 = 2 ∨ x%5 = 3 ∨ x%5 = 4 := by omega
  rcases this with e|e|e|e
  · exact ⟨0,by decide,by unfold Int.ModEq; rw [e]; decide⟩
  · exact ⟨3,by decide,by unfold Int.ModEq; rw [e]; decide⟩
  · exact ⟨1,by decide,by unfold Int.ModEq; rw [e]; decide⟩
  · exact ⟨2,by decide,by unfold Int.ModEq; rw [e]; decide⟩

private theorem seven (x : ℤ) (h : x%7 ≠ 0) :
    ∃ r : ℕ, r < 6 ∧ (-2:ℤ)^r ≡ x [ZMOD 7] := by
  have : x%7 = 1 ∨ x%7 = 2 ∨ x%7 = 3 ∨ x%7 = 4 ∨ x%7 = 5 ∨ x%7 = 6 := by omega
  rcases this with e|e|e|e|e|e
  · exact ⟨0,by decide,by unfold Int.ModEq; rw [e]; decide⟩
  · exact ⟨4,by decide,by unfold Int.ModEq; rw [e]; decide⟩
  · exact ⟨5,by decide,by unfold Int.ModEq; rw [e]; decide⟩
  · exact ⟨2,by decide,by unfold Int.ModEq; rw [e]; decide⟩
  · exact ⟨1,by decide,by unfold Int.ModEq; rw [e]; decide⟩
  · exact ⟨3,by decide,by unfold Int.ModEq; rw [e]; decide⟩

theorem OMA.solution : OMA.R_oeis_a292349_R1.H2 := by
  intro p c hp large hc
  have n5 : ¬ 5 ∣ p := fun h =>
    (by omega : (5:ℕ) ≠ p) ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h)
  have n7 : ¬ 7 ∣ p := fun h =>
    (by omega : (7:ℕ) ≠ p) ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h)
  obtain ⟨r,hr,er⟩ := five (-c*p) (by rcases hc with rfl|rfl <;> simp <;> omega)
  obtain ⟨s,hs,es⟩ := seven (-c*p) (by rcases hc with rfl|rfl <;> simp <;> omega)
  refine ⟨r,s,hr,hs,fun i => ⟨?_,?_⟩⟩
  · intro h
    have e := (residue 5 4 i r (by decide) h).trans er
    unfold Int.ModEq at e
    rcases hc with rfl|rfl <;> simp at e ⊢ <;> omega
  · intro h
    have e := (residue 7 6 i s (by decide) h).trans es
    unfold Int.ModEq at e
    rcases hc with rfl|rfl <;> simp at e ⊢ <;> omega
