import OMAStatements.S_mo_432662
import Mathlib

-- Problem: mo-432662
-- Upstream: https://mathoverflow.net/questions/432662
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_432662
open OMA.S_mo_432662 Matrix Module
variable {M N : Type} [Fintype M] [Fintype N] {K L : Type} [Field K] [Field L]

omit [Fintype M] in
lemma cols (A : Matrix M N K) (r : ℕ) (h : A.rank = r) :
    ∃ f : Fin r → N, LinearIndependent K (A.col ∘ f) ∧ (A.submatrix id f).rank = r := by
  classical
  obtain ⟨s, hs, he, hi⟩ := exists_linearIndependent K (Set.range A.col)
  let _ := (Set.finite_range A.col |>.subset hs).fintype
  have hc := finrank_span_eq_card hi
  rw [Subtype.range_coe, he, ← rank_eq_finrank_span_cols, h] at hc
  let e := Fintype.equivFinOfCardEq hc.symm
  choose f hf using fun x : s => hs x.property
  refine ⟨f ∘ e.symm, ?_⟩
  have hi' : LinearIndependent K (A.col ∘ (f ∘ e.symm)) := by
    have eq : A.col ∘ (f ∘ e.symm) = Subtype.val ∘ e.symm := funext fun i => hf _
    rw [eq]
    exact hi.comp _ e.symm.injective
  exact ⟨hi', by rw [rank_eq_finrank_span_cols, finrank_span_eq_card
    (show LinearIndependent K (A.submatrix id (f ∘ e.symm)).col from hi'), Fintype.card_fin]⟩

lemma minor (A : Matrix M N K) :
    ∃ (f : Fin A.rank → M) (g : Fin A.rank → N), (A.submatrix f g).det ≠ 0 := by
  obtain ⟨g, _, hg⟩ := cols A _ rfl
  obtain ⟨f, hf, _⟩ := cols (A.submatrix id g)ᵀ A.rank (by rwa [rank_transpose])
  refine ⟨f,g,?_⟩
  rw [← det_transpose, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
    ← linearIndependent_cols_iff_isUnit]
  exact hf

noncomputable def rk (K : Type) [Field K] (A : Matrix M N ℤ) :=
  (A.map (Int.castRingHom K)).rank

lemma witness (K : Type) [Field K] (A : Matrix M N ℤ) :
    ∃ z : ℤ, (z : K) ≠ 0 ∧ ∀ (L : Type) [Field L], (z : L) ≠ 0 → rk K A ≤ rk L A := by
  obtain ⟨f,g,h⟩ := minor (A.map (Int.castRingHom K))
  refine ⟨(A.submatrix f g).det, ?_, ?_⟩
  · exact fun hz => h (((Int.castRingHom K).map_det (A.submatrix f g)).symm.trans hz)
  intro L _ hl
  have hd : ((A.map (Int.castRingHom L)).submatrix f g).det ≠ 0 :=
    fun hz => hl (((Int.castRingHom L).map_det (A.submatrix f g)).trans hz)
  have ht := rank_submatrix_le (A.map (Int.castRingHom L)) f g
  rw [rank_of_det_ne_zero hd, Fintype.card_fin] at ht
  exact ht

lemma sameLe (A : Matrix M N ℤ) (h : ringChar K = ringChar L) : rk K A ≤ rk L A := by
  obtain ⟨z,hz,t⟩ := witness K A
  apply t
  rwa [Ne, CharP.intCast_eq_zero_iff L (ringChar L), ← h,
    ← CharP.intCast_eq_zero_iff K (ringChar K)]

lemma upper (K : Type) [Field K] (A : Matrix M N ℤ) : rk K A ≤ rk ℚ A := by
  obtain ⟨z,hz,t⟩ := witness K A
  exact t ℚ (by exact_mod_cast (show z ≠ 0 from fun e => hz (by rw [e, Int.cast_zero])))

lemma stable (A : Matrix M N ℤ) :
    ∃ n : ℕ, ∀ (K : Type) [Field K], ringChar K = 0 ∨ n < ringChar K → rk K A = rk ℚ A := by
  obtain ⟨z,hz,t⟩ := witness ℚ A
  refine ⟨z.natAbs, fun K _ h => le_antisymm (upper K A) (t K ?_)⟩
  rw [Ne, CharP.intCast_eq_zero_iff K (ringChar K), ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  have hp : 0 < z.natAbs := Int.natAbs_pos.mpr (by exact_mod_cast hz)
  intro hd
  rcases h with h|h
  · rw [h, zero_dvd_iff] at hd
    omega
  exact (Nat.not_le.mpr h) (Nat.le_of_dvd hp hd)

lemma dims (K : Type) [Field K] (C : IntegralCochainComplex) (i : ℕ) :
    finrank K (Cohomology K C i) + finrank K (coboundaries K C i) +
      rk K (C.diff i) = C.rank i := by
  have le : coboundaries K C i ≤ cocycles K C i := by
    cases i with
    | zero => exact bot_le
    | succ i =>
      rw [coboundaries, cocycles, LinearMap.range_le_ker_iff, diffMap, diffMap, ← toLin'_mul]
      rw [← Matrix.map_mul, C.diff_comp, Matrix.map_zero _ (map_zero _), map_zero]
  have h := ((coboundaries K C i).comap (cocycles K C i).subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe le).finrank_eq] at h
  unfold Cohomology
  rw [h, add_comm]
  have t := (diffMap K C i).finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_fin] at t
  exact t

lemma bd (K : Type) [Field K] (C : IntegralCochainComplex) (i : ℕ) :
    finrank K (coboundaries K C (i+1)) = rk K (C.diff i) := by
  rw [coboundaries, diffMap, toLin'_apply']
  rfl

lemma bdZero (K : Type) [Field K] (C : IntegralCochainComplex) :
    finrank K (coboundaries K C 0) = 0 := Submodule.finrank_eq_zero.mpr rfl

lemma compareH (C : IntegralCochainComplex) (h : ∀ i, rk K (C.diff i) ≤ rk L (C.diff i))
    (i : ℕ) : finrank L (Cohomology L C i) ≤ finrank K (Cohomology K C i) := by
  have hb : finrank K (coboundaries K C i) ≤ finrank L (coboundaries L C i) := by
    cases i with
    | zero => simp [bdZero]
    | succ j => rw [bd, bd]; exact h j
  have := h i
  have hk := dims K C i
  have hl := dims L C i
  omega

lemma vanish (K : Type) [Field K] (C : IntegralCochainComplex) (i : ℕ) (h : C.bound ≤ i) :
    rk K (C.diff i) = 0 := by
  have t := dims K C (i+1)
  rw [bd] at t
  have := C.rank_eq_zero (i+1) (by omega)
  omega

lemma euler (K : Type) [Field K] (C : IntegralCochainComplex) (n : ℕ) :
    ∑ i ∈ Finset.range n, (-1 : ℤ)^i * (finrank K (Cohomology K C i) : ℤ) =
    (∑ i ∈ Finset.range n, (-1 : ℤ)^i * (C.rank i : ℤ)) +
      (-1 : ℤ)^n * (finrank K (coboundaries K C n) : ℤ) := by
  induction n with
  | zero => simp [bdZero]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, bd, pow_succ]
    have he := congrArg (Nat.cast : ℕ → ℤ) (dims K C n)
    rw [← he]
    push_cast
    ring

def inc (a m : ℕ) (w : ℕ × ℕ × ℕ) :
    Matrix (weightBasis a m w) (weightBasis (a-1) (m+1) w) ℤ :=
  fun i j => incidenceEntry j.val i.val

lemma flag (K : Type) [Field K] (a m : ℕ) (w : ℕ × ℕ × ℕ) :
    rk K (inc a m w) + finrank K (FlagH1 K a m w) = (weightBasis (a-1) (m+1) w).card ∧
    finrank K (FlagH2 K a m w) + rk K (inc a m w) = (weightBasis a m w).card := by
  have h := (flagIncidenceMap K a m w).finrank_range_add_finrank_ker
  have t := (LinearMap.range (flagIncidenceMap K a m w)).finrank_quotient_add_finrank
  rw [finrank_pi, Fintype.card_coe] at h t
  exact ⟨h,t⟩

lemma jump {n p : ℕ} (hp : p.Prime) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (hd : A.det.natAbs = p)
    (hm : (A.submatrix Fin.castSucc Fin.castSucc).det.natAbs = 1)
    (K : Type) [Field K] :
    (ringChar K = p → rk K A = n) ∧ (ringChar K ≠ p → rk K A = n+1) := by
  let B := A.map (Int.castRingHom K)
  have cast (m : ℕ) (D : Matrix (Fin m) (Fin m) ℤ) :
      (D.map (Int.castRingHom K)).det = 0 ↔ ringChar K ∣ D.det.natAbs := by
    change ((Int.castRingHom K).mapMatrix D).det = 0 ↔ _
    rw [← RingHom.map_det]
    change (D.det : K) = 0 ↔ _
    rw [CharP.intCast_eq_zero_iff K (ringChar K),
      ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  have hn : ringChar K ≠ 1 := fun e => one_ne_zero (show (1 : K) = 0 by
    simpa using (ringChar.spec K 1).mpr (by rw [e]))
  have hz : B.det = 0 ↔ ringChar K = p := by
    unfold B
    rw [cast, hd, hp.dvd_iff_eq hn, eq_comm]
  constructor
  · intro h
    have hu : (B.submatrix Fin.castSucc Fin.castSucc).det ≠ 0 := by
      change ((A.submatrix Fin.castSucc Fin.castSucc).map (Int.castRingHom K)).det ≠ 0
      rw [Ne, cast, hm, Nat.dvd_one]
      exact hn
    have hl := B.rank_submatrix_le Fin.castSucc Fin.castSucc
    rw [rank_of_det_ne_zero hu, Fintype.card_fin] at hl
    have ht := B.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_pi, Fintype.card_fin] at ht
    have hk : finrank K (LinearMap.ker B.mulVecLin) ≠ 0 := by
      rw [Ne, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot, coe_mulVecLin,
        mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      exact not_not.mpr (hz.mpr h)
    change B.rank + _ = _ at ht
    change B.rank = n
    omega
  · intro h
    exact (rank_of_det_ne_zero (mt hz.mp h)).trans (Fintype.card_fin _)

abbrev PairExp := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

noncomputable def enum {n : ℕ} (s : Finset PairExp) (f : Fin n → PairExp)
    (hi : ∀ i j, f i = f j → i = j) (hs : ∀ x, x ∈ s ↔ ∃ i, f i = x) :
    Fin n ≃ s :=
  Equiv.ofBijective (fun i => ⟨f i, (hs _).mpr ⟨i,rfl⟩⟩)
    ⟨fun i j h => hi i j (congrArg Subtype.val h), fun x => by
      obtain ⟨i,h⟩ := (hs _).mp x.property
      exact ⟨i,Subtype.ext h⟩⟩

lemma exampleDims {n p a m : ℕ} {w : ℕ × ℕ × ℕ} (hp : p.Prime)
    (e : Fin (n+1) ≃ (weightBasis a m w))
    (f : Fin (n+1) ≃ (weightBasis (a-1) (m+1) w))
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ)
    (ha : ∀ i j, incidenceEntry (f j).val (e i).val = A i j)
    (hd : A.det.natAbs = p)
    (hm : (A.submatrix Fin.castSucc Fin.castSucc).det.natAbs = 1)
    (K : Type) [Field K] :
    (ringChar K = p → finrank K (FlagH1 K a m w) = 1 ∧ finrank K (FlagH2 K a m w) = 1) ∧
    (ringChar K ≠ p → finrank K (FlagH1 K a m w) = 0 ∧ finrank K (FlagH2 K a m w) = 0) := by
  obtain ⟨h,t⟩ := flag K a m w
  have he := Fintype.card_congr e
  have hf := Fintype.card_congr f
  rw [Fintype.card_fin, Fintype.card_coe] at he hf
  have hr : rk K (inc a m w) = rk K A := by
    have eq : (inc a m w).submatrix e f = A := Matrix.ext ha
    rw [← eq]
    exact (rank_submatrix ((inc a m w).map (Int.castRingHom K)) e f).symm
  obtain ⟨u,v⟩ := jump hp A hd hm K
  constructor
  · intro l
    have := u l
    omega
  · intro l
    have := v l
    omega

noncomputable def src2 : Fin 3 ≃ (weightBasis 1 5 (2, 2, 2)) :=
  enum _ ![((0, 0, 1), (2, 2, 1)), ((0, 1, 0), (2, 1, 2)), ((1, 0, 0), (1, 2, 2))]
    (by decide) (by
      rintro ⟨⟨x,y,z⟩,u,v,t⟩
      simp [weightBasis, posMonoms, negMonoms, addWeight, Fin.exists_fin_succ]
      constructor
      · intro h
        have casesXY : (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by omega
        rcases casesXY with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp <;> omega
      · intro h
        rcases h with ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ <;> decide)

noncomputable def tgt2 : Fin 3 ≃ (weightBasis 2 4 (2, 2, 2)) :=
  enum _ ![((0, 1, 1), (2, 1, 1)), ((1, 0, 1), (1, 2, 1)), ((1, 1, 0), (1, 1, 2))]
    (by decide) (by
      rintro ⟨⟨x,y,z⟩,u,v,t⟩
      simp [weightBasis, posMonoms, negMonoms, addWeight, Fin.exists_fin_succ]
      constructor
      · intro h
        have casesXY : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 1) := by omega
        rcases casesXY with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp <;> omega
      · intro h
        rcases h with ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ <;> decide)

def mat2 : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 0; 1, 0, 1; 0, 1, 1]

lemma det2 : mat2.det.natAbs = 2 := by
  rw [det_fin_three]
  rfl

lemma sub2 : (mat2.submatrix Fin.castSucc Fin.castSucc).det.natAbs = 1 := by
  rw [det_fin_two]
  rfl

lemma entries2 : ∀ i j, incidenceEntry (src2 j).val (tgt2 i).val = mat2 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

noncomputable def src3 : Fin 5 ≃ (weightBasis 2 6 (2, 3, 3)) :=
  enum _ ![((0, 0, 2), (2, 3, 1)), ((0, 1, 1), (2, 2, 2)), ((0, 2, 0), (2, 1, 3)), ((1, 0, 1), (1, 3, 2)), ((1, 1, 0), (1, 2, 3))]
    (by decide) (by
      rintro ⟨⟨x,y,z⟩,u,v,t⟩
      simp [weightBasis, posMonoms, negMonoms, addWeight, Fin.exists_fin_succ]
      constructor
      · intro h
        have casesXY : (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 1) := by omega
        rcases casesXY with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp <;> omega
      · intro h
        rcases h with ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ <;> decide)

noncomputable def tgt3 : Fin 5 ≃ (weightBasis 3 5 (2, 3, 3)) :=
  enum _ ![((0, 1, 2), (2, 2, 1)), ((0, 2, 1), (2, 1, 2)), ((1, 0, 2), (1, 3, 1)), ((1, 2, 0), (1, 1, 3)), ((1, 1, 1), (1, 2, 2))]
    (by decide) (by
      rintro ⟨⟨x,y,z⟩,u,v,t⟩
      simp [weightBasis, posMonoms, negMonoms, addWeight, Fin.exists_fin_succ]
      constructor
      · intro h
        have casesXY : (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 1 ∧ y = 1) := by omega
        rcases casesXY with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp <;> omega
      · intro h
        rcases h with ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ <;> decide)

def mat3 : Matrix (Fin 5) (Fin 5) ℤ := !![1, 1, 0, 0, 0; 0, 1, 1, 0, 0; 1, 0, 0, 1, 0; 0, 0, 1, 0, 1; 0, 1, 0, 1, 1]

lemma det3 : mat3.det.natAbs = 3 := by
  simp only [det_succ_row_zero (n := 4), det_succ_row_zero (n := 3), Fin.sum_univ_succ, Fin.sum_univ_zero, det_fin_three]
  rfl

lemma sub3 : (mat3.submatrix Fin.castSucc Fin.castSucc).det.natAbs = 1 := by
  simp only [det_succ_row_zero (n := 3), Fin.sum_univ_succ, Fin.sum_univ_zero, det_fin_three]
  rfl

lemma entries3 : ∀ i j, incidenceEntry (src3 j).val (tgt3 i).val = mat3 i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

end OMA.Aux_mo_432662

open OMA.Aux_mo_432662 OMA.S_mo_432662 in
theorem OMA.solution : type_of% @OMA.S_mo_432662.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C K L _ _ h i
    exact le_antisymm (compareH C (fun _ => sameLe _ h.symm) i)
      (compareH C (fun _ => sameLe _ h) i)
  · intro C K _
    rw [euler, bd, vanish K C C.bound le_rfl, Nat.cast_zero, mul_zero, add_zero]
  · intro C
    refine ⟨fun K _ i => compareH C (fun j => upper K (C.diff j)) i, ?_⟩
    choose b hb using fun j => stable (C.diff j)
    refine ⟨(Finset.range C.bound).sup b, ?_⟩
    intro K _ h i
    have e (j : ℕ) : rk K (C.diff j) = rk ℚ (C.diff j) := by
      by_cases hj : j < C.bound
      · exact hb j K (h.imp_right (lt_of_le_of_lt (Finset.le_sup (Finset.mem_range.mpr hj))))
      rw [vanish K C j (le_of_not_gt hj), vanish ℚ C j (le_of_not_gt hj)]
    exact le_antisymm (compareH C (fun j => (e j).ge) i) (compareH C (fun j => (e j).le) i)
  · intro a m w K L _ _ h
    obtain ⟨u,v⟩ := flag K a m w
    obtain ⟨s,t⟩ := flag L a m w
    have := le_antisymm (sameLe (inc a m w) h) (sameLe _ h.symm)
    omega
  · exact fun K _ => exampleDims (a := 2) (m := 4) (w := (2,2,2)) Nat.prime_two
      tgt2 src2 mat2 entries2 det2 sub2 K
  · exact fun K _ => exampleDims (a := 3) (m := 5) (w := (2,3,3)) Nat.prime_three
      tgt3 src3 mat3 entries3 det3 sub3 K
