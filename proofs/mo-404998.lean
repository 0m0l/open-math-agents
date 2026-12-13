import OMAStatements.S_mo_404998

open OMA.S_mo_404998

private theorem testCode_sound {R : Type*} [CommRing R] [DecidableEq R] [Encodable R]
    {m code : ℕ} {g c : Fin m → R} {f : R}
    (h : testCode g f code = some c) : combination g c = f := by
  unfold testCode at h
  split at h
  · contradiction
  · split at h
    · cases h
      assumption
    · contradiction

private theorem search_sound {R : Type*} [CommRing R] [DecidableEq R] [Encodable R]
    {m : ℕ} {g : Fin m → R} {f : R} (b : ℕ) (c : Fin m → R)
    (h : search g f b = some c) : combination g c = f := by
  induction b generalizing c with
  | zero => exact testCode_sound h
  | succ b ih =>
      rw [search] at h
      cases he : search g f b with
      | none => exact testCode_sound (by simpa [he] using h)
      | some old =>
          have h' : old = c := by simpa [he] using h
          subst c
          exact ih old he

private theorem search_complete {R : Type*} [CommRing R] [DecidableEq R] [Encodable R]
    {m : ℕ} {g : Fin m → R} {f : R} (c : Fin m → R) (h : combination g c = f) :
    ∃ b r, search g f b = some r := by
  let codec : Encodable (Fin m → R) := Encodable.finArrow
  let b := @Encodable.encode _ codec c
  have hd : tupleAt m b = some c := @Encodable.encodek _ codec c
  have ht : testCode g f b = some c := by simp [testCode, hd, h]
  suffices ∀ n, testCode g f n = some c → ∃ r, search g f n = some r from
    ⟨b, this b ht⟩
  intro n hn
  cases n with
  | zero => exact ⟨c, hn⟩
  | succ n =>
      cases hn' : search g f n with
      | none => exact ⟨c, by simpa [search, hn'] using hn⟩
      | some r => exact ⟨r, by simp [search, hn']⟩

private theorem map_elementary {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {m : ℕ} (e : Fin m → R) (i : ℕ) :
    φ (elementary e i) = elementary (φ ∘ e) i := by
  unfold elementary
  by_cases hi : i < m
  · simp [hi]
  · by_cases he : i = m <;> simp [hi, he]

private theorem map_homogeneous {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {m : ℕ} (e : Fin m → R) (d : ℕ) :
    φ (homogeneous e d) = homogeneous (φ ∘ e) d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
      cases d with
      | zero => simp [homogeneous]
      | succ d =>
          simp only [homogeneous, map_sum, map_mul, map_pow, map_neg, map_one]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_elementary, ih _ (by omega)]

/-- A specialization modulo two sends all three generators to zero
and sends the character of (2, 1) to one. -/
private theorem coordinate_example : twoRow (elementaryVariables 3) 2 ∉ verlindeIdeal 3 2 := by
  let e : Fin 3 → ZMod 2 := ![1, 0, 1]
  let φ : CharacterRing 3 →+* ZMod 2 := MvPolynomial.eval₂Hom (Int.castRingHom _) e
  have he : φ ∘ elementaryVariables 3 = e := by
    funext i
    simp [φ, elementaryVariables]
  have hh (d : ℕ) : φ (homogeneous (elementaryVariables 3) d) = homogeneous e d := by
    rw [map_homogeneous, he]
  have hg (i : Fin 3) : φ (generator 3 2 i) = 0 := by
    unfold generator
    rw [hh]
    fin_cases i <;> decide +kernel
  have hc : φ (twoRow (elementaryVariables 3) 2) = 1 := by
    simp only [twoRow, map_sub, map_mul, hh]
    decide +kernel
  intro hm
  obtain ⟨c, h⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
  have hz := congrArg φ h
  simp [map_sum, hg, hc] at hz

theorem OMA.solution : type_of% @OMA.S_mo_404998.main := by
  refine ⟨?_, coordinate_example, ?_⟩
  · intro m k f
    refine ⟨?_, search_sound⟩
    rw [verlindeIdeal, Ideal.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc⟩
      exact search_complete c hc
    · rintro ⟨b, c, hc⟩
      exact ⟨c, search_sound b c hc⟩
  · change homogeneous (elementaryVariables 3) 3 * homogeneous (elementaryVariables 3) 1 -
        homogeneous (elementaryVariables 3) 4 =
      homogeneous (elementaryVariables 3) 1 * homogeneous (elementaryVariables 3) 3 -
        homogeneous (elementaryVariables 3) 4
    rw [mul_comm (homogeneous (elementaryVariables 3) 3)]
