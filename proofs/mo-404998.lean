import OMAStatements.S_mo_404998

open OMA.S_mo_404998

namespace OMA.P_mo_404998

lemma test_sound {R : Type*} [CommRing R] [DecidableEq R] [Encodable R]
    {m : ℕ} (g : Fin m → R) (f : R) (b : ℕ) (c : Fin m → R)
    (h : testCode g f b = some c) : combination g c = f := by
  unfold testCode at h
  split at h
  · contradiction
  · split at h
    · rename_i he
      have hc := Option.some.inj h
      simpa [hc] using he
    · contradiction

lemma search_sound {R : Type*} [CommRing R] [DecidableEq R] [Encodable R]
    {m : ℕ} (g : Fin m → R) (f : R) (b : ℕ) (c : Fin m → R)
    (h : search g f b = some c) : combination g c = f := by
  induction b with
  | zero => exact test_sound g f 0 c h
  | succ b ih =>
    rw [search] at h
    cases hs : search g f b with
    | none => exact test_sound g f (b+1) c (by simpa [hs] using h)
    | some a => exact ih (by simpa [hs] using h)

lemma test_found {R : Type*} [CommRing R] [DecidableEq R] [Encodable R]
    {m : ℕ} (g : Fin m → R) (f : R) (b : ℕ) (c : Fin m → R)
    (h : testCode g f b = some c) : ∃ n d, search g f n = some d := by
  cases b with
  | zero => exact ⟨0, c, h⟩
  | succ b =>
    cases hs : search g f b with
    | none => exact ⟨b+1, c, by simp [search, hs, h]⟩
    | some a => exact ⟨b, a, hs⟩

lemma search_complete {R : Type*} [CommRing R] [DecidableEq R] [Encodable R]
    {m : ℕ} (g : Fin m → R) (f : R) (c : Fin m → R)
    (h : combination g c = f) : ∃ n d, search g f n = some d := by
  apply test_found g f (@Encodable.encode (Fin m → R) Encodable.finArrow c) c
  unfold testCode tupleAt
  rw [@Encodable.encodek (Fin m → R) Encodable.finArrow c]
  simp [h]

def vals (i : Fin 3) : ZMod 2 := if i.val = 1 then 0 else 1

noncomputable def ev : CharacterRing 3 →+* ZMod 2 :=
  MvPolynomial.eval₂Hom (Int.castRingHom (ZMod 2)) vals

lemma map_elem (i : ℕ) :
    ev (elementary (elementaryVariables 3) i) = elementary vals i := by
  unfold elementary
  split
  · simp [ev, elementaryVariables]
  · split <;> simp

lemma map_hom (d : ℕ) :
    ev (homogeneous (elementaryVariables 3) d) = homogeneous vals d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => simp [homogeneous]
    | succ d =>
      rw [homogeneous, homogeneous, map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_mul, map_mul, map_pow, map_neg, map_one, map_elem, ih]
      omega

lemma gen_zero (i : Fin 3) : ev (generator 3 2 i) = 0 := by
  rw [generator, map_hom]
  fin_cases i <;> norm_num [homogeneous, Fin.sum_univ_succ, elementary, vals] <;> decide

lemma notmem : twoRow (elementaryVariables 3) 2 ∉ verlindeIdeal 3 2 := by
  intro h
  have hs : verlindeIdeal 3 2 ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (gen_zero i)
  have hz := RingHom.mem_ker.mp (hs h)
  rw [twoRow, map_sub, map_mul, map_hom, map_hom, map_hom] at hz
  norm_num [homogeneous, Fin.sum_univ_succ, elementary, vals] at hz

end OMA.P_mo_404998

open OMA.P_mo_404998

theorem OMA.solution : type_of% @OMA.S_mo_404998.main := by
  refine ⟨?_, notmem, ?_⟩
  · intro m k f
    constructor
    · rw [verlindeIdeal, Ideal.mem_span_range_iff_exists_fun]
      constructor
      · rintro ⟨c, hc⟩
        exact search_complete _ _ c hc
      · rintro ⟨b,c,h⟩
        exact ⟨c, search_sound _ _ b c h⟩
    · exact search_sound _ _
  · unfold twoRow generator
    simp only [Fin.val_zero, Fin.val_one]
    ring
