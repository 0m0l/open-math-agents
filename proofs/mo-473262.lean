import OMAStatements.S_mo_473262

namespace OMA_Helpers
open Matrix OMA.S_mo_473262

abbrev S := Matrix.SpecialLinearGroup (Fin 2) (ZMod 11)

instance fact11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩

lemma mem_center (g : S) : g ∈ Subgroup.center S ↔ g = 1 ∨ g = -1 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    have hr' : r = 1 ∨ r = -1 := mul_self_eq_one_iff.mp (by simpa [sq] using hr)
    rcases hr' with rfl | rfl
    · left; ext i j; rw [← h]; simp
    · right; ext i j; rw [← h]; fin_cases i <;> fin_cases j <;> simp
  · rintro (rfl | rfl)
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨-1, by simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

lemma cardS : Fintype.card S = 1320 := by
  let e : S ≃ {p : (ZMod 11 × ZMod 11) × (ZMod 11 × ZMod 11) //
      p.1.1 * p.2.2 - p.1.2 * p.2.1 = 1} :=
    { toFun := fun g => ⟨((g.1 0 0, g.1 0 1), (g.1 1 0, g.1 1 1)), by
        have := g.2; rwa [det_fin_two] at this⟩
      invFun := fun p => ⟨!![p.1.1.1, p.1.1.2; p.1.2.1, p.1.2.2], by
        rw [det_fin_two]; exact p.2⟩
      left_inv := fun g => by ext i j; fin_cases i <;> fin_cases j <;> rfl
      right_inv := fun p => rfl }
  rw [Fintype.card_congr e]
  decide +kernel

lemma cardP : Fintype.card PSL2F11 = 660 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center S)
  have h2 : Nat.card (Subgroup.center S) = 2 := by
    change (Subgroup.center S : Set S).ncard = 2
    have he : (Subgroup.center S : Set S) = {1, -1} := by
      ext g; simpa using mem_center g
    rw [he, Set.ncard_pair (by decide)]
  rw [h2, Nat.card_eq_fintype_card, cardS] at h
  rw [← Nat.card_eq_fintype_card]
  change 1320 = Nat.card PSL2F11 * 2 at h
  omega

variable {K : Type*} [Field K] [CharP K 11]

lemma fro_eq (M : Matrix (Fin 2) (Fin 2) K) :
    froConjTranspose M = (M.map (frobenius K 11))ᵀ := rfl

lemma fro_mul (M N : Matrix (Fin 2) (Fin 2) K) :
    froConjTranspose (M * N) = froConjTranspose N * froConjTranspose M := by
  simp only [fro_eq, Matrix.map_mul, transpose_mul]

def c : ZMod 11 →+* K := ZMod.castHom (dvd_refl 11) K

def P (i : K) := !![1, 2 - 5 * i; 1 + 3 * i, -2]
def Q (i : K) := !![6 + 2 * i, -2 * i; -i, -3 - i]
def J (i : K) := !![0, i; -i, 0]

lemma h11 : (11 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 11

lemma PQ (i : K) (hi : i ^ 2 = -1) : P i * Q i = 1 := by
  have h := h11 (K := K)
  ext a b
  fin_cases a <;> fin_cases b <;> simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination 5 * hi
  · linear_combination 5 * hi + (i - 1) * h
  · linear_combination 6 * hi + 2 * i * h
  · linear_combination -6 * hi + h

lemma PP (i : K) (hi : i ^ 2 = -1) : froConjTranspose (P i) * P i = J i := by
  have h := h11 (K := K)
  have hf : frobenius K 11 i = -i := by
    rw [frobenius_def]
    linear_combination (i ^ 9 - i ^ 7 + i ^ 5 - i ^ 3 + i) * hi
  rw [fro_eq]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [P, J, Matrix.mul_apply, Fin.sum_univ_two, hf, map_ofNat]
  · linear_combination -9 * hi + h
  · ring
  · ring
  · linear_combination -25 * hi + 3 * h

lemma GJ (i : K) (g : S) :
    froConjTranspose (g.1.map (c (K := K))) * J i * g.1.map (c (K := K)) = J i := by
  have hd : c (K := K) (g.1 0 0) * c (g.1 1 1) - c (g.1 0 1) * c (g.1 1 0) = 1 := by
    rw [← map_mul, ← map_mul, ← map_sub, ← det_fin_two, g.2, map_one]
  have hf : ∀ x : ZMod 11, (c (K := K) x) ^ 11 = c x := fun x => by
    rw [← map_pow, ZMod.pow_card]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [froConjTranspose, J, Matrix.mul_apply, Fin.sum_univ_two, hf]
  · ring
  · linear_combination i * hd
  · linear_combination -i * hd
  · ring

lemma exPhi (i : K) (hi : i ^ 2 = -1) :
    ∃ Φ : S →* GeneralLinearGroup (Fin 2) K, Function.Injective Φ ∧
      ∀ g, (Φ g).1 = P i * g.1.map (c (K := K)) * Q i := by
  let B : GeneralLinearGroup (Fin 2) K :=
    ⟨P i, Q i, PQ i hi, mul_eq_one_comm.mp (PQ i hi)⟩
  let f : S →* GeneralLinearGroup (Fin 2) K :=
    (GeneralLinearGroup.map c).comp Matrix.SpecialLinearGroup.toGL
  refine ⟨(MulAut.conj B).toMonoidHom.comp f, ?_, fun _ => rfl⟩
  apply (MulAut.conj B).injective.comp (f := f)
  intro g h e
  exact Subtype.ext (Matrix.map_injective (c (K := K)).injective
    (congrArg Units.val e))

lemma pres (M : Matrix (Fin 2) (Fin 2) K) (hM : froConjTranspose M * M = 1)
    (p : K × K × K × K) : onX0 (actTuple M p) ↔ onX0 p := by
  obtain ⟨s, t, x, y⟩ := p
  have h00 := congrFun (congrFun hM 0) 0
  have h01 := congrFun (congrFun hM 0) 1
  have h10 := congrFun (congrFun hM 1) 0
  have h11 := congrFun (congrFun hM 1) 1
  simp [froConjTranspose, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  have e : (M 0 0 * s + M 0 1 * t) ^ 12 + (M 1 0 * s + M 1 1 * t) ^ 12 = s ^ 12 + t ^ 12 := by
    rw [pow_succ _ 11, pow_succ _ 11, add_pow_char _ _ 11, add_pow_char _ _ 11]
    simp only [mul_pow]
    linear_combination s ^ 12 * h00 + s ^ 11 * t * h01 + t ^ 11 * s * h10 + t ^ 12 * h11
  simp only [onX0, actTuple, e]

end OMA_Helpers

open OMA_Helpers OMA.S_mo_473262 in
theorem OMA.solution : type_of% @OMA.S_mo_473262.main := by
  refine ⟨?_, ⟨cardS, cardP⟩, ?_⟩
  · have : Fintype (GaloisField 11 2) := Fintype.ofFinite _
    have hc : Fintype.card (GaloisField 11 2) = 121 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 11 2 (by norm_num)]; norm_num
    refine ⟨GaloisField 11 2, inferInstance, inferInstance, inferInstance, hc, ?_⟩
    have : IsSquare (-1 : GaloisField 11 2) := by
      rw [FiniteField.isSquare_neg_one_iff, hc]; norm_num
    obtain ⟨r, hr⟩ := this
    exact ⟨r, by rw [hr, sq]⟩
  intro K _ _ i hi
  have h11' := h11 (K := K)
  have n2 : (2 : K) ≠ 0 := fun h => one_ne_zero (α := K) (by linear_combination h11' - 5 * h)
  have n3 : (3 : K) ≠ 0 := fun h => one_ne_zero (α := K) (by linear_combination 4 * h - h11')
  have n4 : (4 : K) ≠ 0 := fun h => one_ne_zero (α := K) (by linear_combination 3 * h - h11')
  have n12 : (12 : K) ≠ 0 := fun h => one_ne_zero (α := K) (by linear_combination h - h11')
  refine ⟨?_, ?_, ?_⟩
  · intro t0 t1 x y h0 h1 hx hy
    simp_all
  · intro v hv
    funext j
    simpa [n4] using hv j
  obtain ⟨Φ, hinj, hΦ⟩ := exPhi i hi
  have hU : ∀ g, froConjTranspose (Φ g).1 * (Φ g).1 = 1 := by
    intro g
    rw [hΦ, fro_mul, fro_mul]
    calc _ = froConjTranspose (Q i) * (froConjTranspose (g.1.map (c (K := K))) *
          (froConjTranspose (P i) * P i) * g.1.map (c (K := K))) * Q i := by
            simp only [mul_assoc]
      _ = froConjTranspose (P i * Q i) * (P i * Q i) := by
            rw [PP i hi, GJ, ← PP i hi, fro_mul]; simp only [mul_assoc]
      _ = 1 := by rw [PQ i hi, fro_eq]; simp
  have hdet : ∀ g, (Φ g).1.det = 1 := by
    intro g
    have hg : (g.1.map (c (K := K))).det = 1 :=
      (RingHom.map_det (c (K := K)) g.1).symm.trans (by rw [g.2, map_one])
    rw [hΦ, Matrix.det_mul, Matrix.det_mul, hg,
      mul_one, ← Matrix.det_mul, PQ i hi, Matrix.det_one]
  have hneg : (Φ (-1)).1 = -1 := by
    rw [hΦ]
    have : (-1 : S).1.map (c (K := K)) = -1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp
    rw [this]; simp [PQ i hi]
  have hcen : ∀ g, (Φ g).1 = 1 ∨ (Φ g).1 = -1 ↔ g ∈ Subgroup.center S := by
    intro g
    rw [mem_center, ← hinj.eq_iff, ← hinj.eq_iff,
      Units.ext_iff, Units.ext_iff, hneg, map_one]
    rfl
  refine ⟨Φ, hinj, hU, hdet, hcen, fun g => pres _ (hU g), ?_, ?_, ?_, ?_, ?_⟩
  · rintro g p q ⟨u, h1, h2, h3, h4⟩
    refine ⟨u, ?_, ?_, h3, h4⟩ <;> simp only [actTuple, h1, h2] <;> ring
  · intro p
    refine ⟨-1, ?_, ?_, ?_, ?_⟩ <;> simp [actTuple]
    all_goals rw [Even.neg_one_pow (by decide), one_mul]
  · intro g a b c d
    have := hdet g
    rw [Matrix.det_fin_two] at this
    simp only [actTuple]
    linear_combination (a * d - b * c) * this
  · intro g h
    rw [← hcen]
    obtain ⟨u, -, a2, -, -⟩ := h (1, 0, -1, 0) (by simp only [onX0]; ring)
    obtain ⟨v, b1, -, -, -⟩ := h (0, 1, -1, 0) (by simp only [onX0]; ring)
    obtain ⟨w, c1, c2, -, -⟩ := h (1, 1, 2, 1) (by simp only [onX0]; linear_combination h11')
    have hd := hdet g
    rw [Matrix.det_fin_two] at hd
    simp only [actTuple, mul_one, mul_zero, add_zero, zero_add] at a2 b1 c1 c2
    have d0 : (Φ g).1 0 0 = w := by linear_combination c1 - b1
    have d1 : (Φ g).1 1 1 = w := by linear_combination c2 - a2
    have hw : (w : K) = 1 ∨ (w : K) = -1 := by
      apply mul_self_eq_one_iff.mp
      simpa [d0, d1, b1] using hd
    rcases hw with hw | hw
    · left; ext a b; fin_cases a <;> fin_cases b <;> simp [a2, b1, d0, d1, hw]
    · right; ext a b; fin_cases a <;> fin_cases b <;> simp [a2, b1, d0, d1, hw]
  · let T : S := ⟨!![1, 1; 0, 1], by decide⟩
    have hT : ¬ ((Φ T).1 = 1 ∨ (Φ T).1 = -1) := by
      rw [hcen, mem_center]
      rintro (h | h) <;> have he := congrArg (fun A : S => A.1 0 1) h <;> revert he <;> decide
    refine ⟨Φ T, hU T, hdet T, ?_, fun h => hT (Or.inl h), fun h => hT (Or.inr h),
      pres _ (hU T)⟩
    rw [← map_pow, show T ^ 11 = 1 by decide +kernel, map_one]
