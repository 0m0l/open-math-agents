import OMAStatements.S_mo_43259
import Mathlib

open OMA.S_mo_43259

namespace OMA.P_mo_43259

instance instZ (A : AbGrp) : Zero A.Carrier := ⟨A.zero⟩
instance instA (A : AbGrp) : Add A.Carrier := ⟨A.add⟩
instance instN (A : AbGrp) : Neg A.Carrier := ⟨A.neg⟩

instance instACG (A : AbGrp) : AddCommGroup A.Carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  add_comm := A.add_comm
  neg_add_cancel := A.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem abSum_eq {A : AbGrp} (k : ℕ) (f : Fin k → A.Carrier) : abSum f = ∑ i, f i := by
  induction k with
  | zero => rw [Fin.sum_univ_zero]; rfl
  | succ k ih => rw [Fin.sum_univ_castSucc, ← ih]; rfl

theorem altSign_eq {A : AbGrp} (k : ℕ) (x : A.Carrier) : altSign k x = ((-1 : ℤ) ^ k) • x := by
  unfold altSign
  split_ifs with h
  · rw [Even.neg_one_pow (Nat.even_iff.mpr h), one_smul]
  · exact (by rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), neg_smul, one_smul] :
      ((-1 : ℤ) ^ k) • x = -x).symm

def toHom {A B : AbGrp} (φ : AbHom A B) : A.Carrier →+ B.Carrier where
  toFun := φ.toFun
  map_zero' := φ.map_zero
  map_add' := φ.map_add

theorem hom_sum {A B : AbGrp} (φ : AbHom A B) {k : ℕ} (f : Fin k → A.Carrier) :
    φ.toFun (∑ i, f i) = ∑ i, φ.toFun (f i) := map_sum (toHom φ) f Finset.univ

theorem hom_zsmul {A B : AbGrp} (φ : AbHom A B) (z : ℤ) (x : A.Carrier) :
    φ.toFun (z • x) = z • φ.toFun x := map_zsmul (toHom φ) z x

theorem cd_eq {C : Cat} (T : Comonad C) (E : ContraAbFunctor C) (X : C.Obj) (n : Nat)
    (x : (E.obj (iterObj T.G (n + 1) X)).Carrier) :
    cochainDiff T E X n x =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • (E.map (faceMap T (n + 1) i X)).toFun x := by
  unfold cochainDiff
  rw [abSum_eq]
  simp only [altSign_eq]

theorem Gcomp {C : Cat} (F : Functor C C) {A B B' D : C.Obj} {g : C.Hom B D} {f : C.Hom A B}
    {g' : C.Hom B' D} {f' : C.Hom A B'} (h : C.comp g f = C.comp g' f') :
    C.comp (F.map g) (F.map f) = C.comp (F.map g') (F.map f') := by
  rw [← F.map_comp, ← F.map_comp, h]

theorem Gid {C : Cat} (F : Functor C C) {A B : C.Obj} {g : C.Hom B A} {f : C.Hom A B}
    (h : C.comp g f = C.id A) : C.comp (F.map g) (F.map f) = C.id (F.obj A) := by
  rw [← F.map_comp, h, F.map_id]

section
variable {C : Cat} (T : Comonad C) (X : C.Obj)

theorem ff (m : ℕ) : ∀ (i j : ℕ) (hi : i < m + 1) (hj : j < m + 1), i ≤ j →
    C.comp (faceMap T m ⟨i, hi⟩ X) (faceMap T (m + 1) ⟨j + 1, by omega⟩ X) =
      C.comp (faceMap T m ⟨j, hj⟩ X) (faceMap T (m + 1) ⟨i, by omega⟩ X) := by
  induction m with
  | zero =>
    intro i j hi hj hij
    cases i with
    | zero => exact (T.eps_nat (faceMap T 0 ⟨j, hj⟩ X)).symm
    | succ i => omega
  | succ m ih =>
    intro i j hi hj hij
    cases i with
    | zero => exact (T.eps_nat (faceMap T (m + 1) ⟨j, hj⟩ X)).symm
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact Gcomp T.G (ih i j (by omega) (by omega) (by omega))

theorem ssid (m : ℕ) : ∀ (i j : ℕ) (hi : i < m + 1) (hj : j < m + 1), i ≤ j →
    C.comp (degenMap T (m + 1) ⟨j + 1, by omega⟩ X) (degenMap T m ⟨i, hi⟩ X) =
      C.comp (degenMap T (m + 1) ⟨i, by omega⟩ X) (degenMap T m ⟨j, hj⟩ X) := by
  induction m with
  | zero =>
    intro i j hi hj hij
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    exact (T.coassoc _).symm
  | succ m ih =>
    intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => exact (T.coassoc _).symm
      | succ j => exact T.delta_nat (degenMap T m ⟨j, by omega⟩ X)
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact Gcomp T.G (ih i j (by omega) (by omega) (by omega))

theorem fs1 (m : ℕ) : ∀ (j : ℕ) (hj : j < m + 1),
    C.comp (faceMap T (m + 1) ⟨j, by omega⟩ X) (degenMap T m ⟨j, hj⟩ X) =
      C.id (iterObj T.G (m + 1) X) := by
  induction m with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    exact T.left_counit _
  | succ m ih =>
    intro j hj
    cases j with
    | zero => exact T.left_counit _
    | succ j => exact Gid T.G (ih j (by omega))

theorem fs2 (m : ℕ) : ∀ (j : ℕ) (hj : j < m + 1),
    C.comp (faceMap T (m + 1) ⟨j + 1, by omega⟩ X) (degenMap T m ⟨j, hj⟩ X) =
      C.id (iterObj T.G (m + 1) X) := by
  induction m with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    exact T.right_counit _
  | succ m ih =>
    intro j hj
    cases j with
    | zero => exact T.right_counit _
    | succ j => exact Gid T.G (ih j (by omega))

theorem fs3 (m : ℕ) : ∀ (i j : ℕ) (hi : i < m + 1) (hj : j < m + 1), i ≤ j →
    C.comp (faceMap T (m + 2) ⟨i, by omega⟩ X) (degenMap T (m + 1) ⟨j + 1, by omega⟩ X) =
      C.comp (degenMap T m ⟨j, hj⟩ X) (faceMap T (m + 1) ⟨i, by omega⟩ X) := by
  induction m with
  | zero =>
    intro i j hi hj hij
    cases i with
    | zero => exact (T.eps_nat (degenMap T 0 ⟨j, hj⟩ X)).symm
    | succ i => omega
  | succ m ih =>
    intro i j hi hj hij
    cases i with
    | zero => exact (T.eps_nat (degenMap T (m + 1) ⟨j, hj⟩ X)).symm
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact Gcomp T.G (ih i j (by omega) (by omega) (by omega))

theorem fs4 (m : ℕ) : ∀ (i j : ℕ) (hi : i < m + 1) (hj : j < m + 1), j ≤ i →
    C.comp (faceMap T (m + 2) ⟨i + 2, by omega⟩ X) (degenMap T (m + 1) ⟨j, by omega⟩ X) =
      C.comp (degenMap T m ⟨j, hj⟩ X) (faceMap T (m + 1) ⟨i + 1, by omega⟩ X) := by
  induction m with
  | zero =>
    intro i j hi hj hij
    cases j with
    | zero => exact T.delta_nat (faceMap T 0 ⟨i, hi⟩ X)
    | succ j => omega
  | succ m ih =>
    intro i j hi hj hij
    cases j with
    | zero => exact T.delta_nat (faceMap T (m + 1) ⟨i, hi⟩ X)
    | succ j =>
      cases i with
      | zero => omega
      | succ i => exact Gcomp T.G (ih i j (by omega) (by omega) (by omega))

theorem ed1 (m : ℕ) : ∀ (i : ℕ) (hi : i < m + 1),
    C.comp (faceMap T (m + 1) ⟨i, by omega⟩ (T.G.obj X)) (extraDegen T (m + 1) X) =
      C.comp (extraDegen T m X) (faceMap T m ⟨i, hi⟩ (T.G.obj X)) := by
  induction m with
  | zero =>
    intro i hi
    cases i with
    | zero => exact (T.eps_nat (extraDegen T 0 X)).symm
    | succ i => omega
  | succ m ih =>
    intro i hi
    cases i with
    | zero => exact (T.eps_nat (extraDegen T (m + 1) X)).symm
    | succ i => exact Gcomp T.G (ih i (by omega))

theorem ed2 (m : ℕ) :
    C.comp (faceMap T m ⟨m, by omega⟩ (T.G.obj X)) (extraDegen T m X) =
      C.id (iterObj T.G m (T.G.obj X)) := by
  induction m with
  | zero => exact T.left_counit X
  | succ m ih => exact Gid T.G ih

end

theorem fnat {C : Cat} (T : Comonad C) {X Y : C.Obj} (f : C.Hom X Y) (m : ℕ) :
    ∀ (i : ℕ) (hi : i < m + 1),
    C.comp (faceMap T m ⟨i, hi⟩ Y) (iterMap T.G (m + 1) f) =
      C.comp (iterMap T.G m f) (faceMap T m ⟨i, hi⟩ X) := by
  induction m with
  | zero =>
    intro i hi
    cases i with
    | zero => exact (T.eps_nat (iterMap T.G 0 f)).symm
    | succ i => omega
  | succ m ih =>
    intro i hi
    cases i with
    | zero => exact (T.eps_nat (iterMap T.G (m + 1) f)).symm
    | succ i => exact Gcomp T.G (ih i (by omega))

theorem dd {M : Type} [AddCommGroup M] (n : ℕ) (a : Fin (n + 2) → Fin (n + 3) → M)
    (h : ∀ i j : Fin (n + 2), (i : ℕ) ≤ j → a i j.succ = a j i.castSucc) :
    ∑ j : Fin (n + 3), (-1 : ℤ) ^ (j : ℕ) • ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • a i j = 0 := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_product']
  let P := Fin (n + 2) × Fin (n + 3)
  let S : Finset P := {ij : P | (ij.2 : ℕ) ≤ (ij.1 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right (Fin.is_lt ij.1)), ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp_rw [S, φ, Finset.compl_filter, Finset.mem_filter_univ, Fin.val_succ,
      Fin.val_castLT] at hij ⊢
    lia
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using! congr_arg Prod.snd h,
      by simpa [φ, Fin.castSucc_castLT] using! congr_arg Fin.castSucc (congr_arg Prod.fst h)⟩
  · rintro ⟨i', j'⟩ hij'
    simp_rw [S, Finset.compl_filter, Finset.mem_filter_univ, not_le] at hij'
    refine ⟨(j'.pred <| ?_, Fin.castSucc i'), ?_, ?_⟩
    · rintro rfl
      simp only [Fin.val_zero, not_lt_zero] at hij'
    · simpa [S] using! Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨i, j⟩ hij
    have hle : (j : ℕ) ≤ i := (Finset.mem_filter.mp hij).2
    simp only [φ]
    rw [h (Fin.castLT j (lt_of_le_of_lt hle i.isLt)) i hle, Fin.castSucc_castLT, ← neg_smul]
    congr 1
    simp only [Fin.val_succ, Fin.val_castLT]
    ring

theorem alg {M : Type} [AddCommGroup M] (n : ℕ) (B : Fin (n + 2) → M) (D : Fin (n + 3) → M)
    (x : M) (h1 : ∀ i : Fin (n + 2), D i.castSucc = B i) (h2 : D (Fin.last (n + 2)) = x) :
    (-1 : ℤ) ^ (n + 1 + 1) • (∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • D i) +
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • ((-1 : ℤ) ^ (n + 1) • B i) = x := by
  rw [Fin.sum_univ_castSucc (f := fun i : Fin (n + 3) => (-1 : ℤ) ^ (i : ℕ) • D i)]
  simp only [h1, h2, Fin.coe_castSucc, Fin.val_last]
  rw [smul_add, smul_smul, ← pow_add, Even.neg_one_pow (n := n + 1 + 1 + (n + 2)) ⟨n + 2, by ring⟩, one_smul,
    Finset.smul_sum, add_right_comm, ← Finset.sum_add_distrib, Finset.sum_eq_zero, zero_add]
  intro i _
  rw [smul_smul, smul_smul, ← add_smul]
  have : ((-1 : ℤ) ^ (n + 1 + 1) * (-1) ^ (i : ℕ) + (-1) ^ (i : ℕ) * (-1) ^ (n + 1)) = 0 := by
    ring
  rw [this, zero_smul]

end OMA.P_mo_43259

open OMA.P_mo_43259 in
theorem OMA.solution : type_of% @OMA.S_mo_43259.main := by
  refine ⟨fun C T X => ⟨?_, ?_, ?_, ?_, ?_⟩, fun C T E => ⟨?_, ?_⟩, fun C T E X => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro m ⟨i, hi⟩ ⟨j, hj⟩ h
    exact ff T X m i j hi hj h
  · rintro m ⟨i, hi⟩ ⟨j, hj⟩ h
    exact ssid T X m i j hi hj h
  · rintro m ⟨j, hj⟩
    exact ⟨fs1 T X m j hj, fs2 T X m j hj⟩
  · rintro m ⟨i, hi⟩ ⟨j, hj⟩ h
    exact fs3 T X m i j hi hj h
  · rintro m ⟨i, hi⟩ ⟨j, hj⟩ h
    exact fs4 T X m i j hi hj h
  · intro X n x
    simp only [cd_eq, hom_sum, hom_zsmul]
    refine dd n (fun i j => (E.map (faceMap T (n + 2) j X)).toFun
      ((E.map (faceMap T (n + 1) i X)).toFun x)) ?_
    intro i j hij
    rw [← E.map_comp, ← E.map_comp]
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    exact congrArg (fun g => (E.map g).toFun x) (ff T X (n + 1) i j hi hj hij)
  · intro X Y f n y
    simp only [cd_eq, hom_sum, hom_zsmul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 1
    rw [← E.map_comp, ← E.map_comp]
    exact congrArg (fun g => (E.map g).toFun y) (fnat T f (n + 1) i.val i.isLt)
  · intro n x
    have hE1 : ∀ i : Fin (n + 2),
        (E.map (extraDegen T (n + 2) X)).toFun
          ((E.map (faceMap T (n + 2) i.castSucc (T.G.obj X))).toFun x) =
        (E.map (faceMap T (n + 1) i (T.G.obj X))).toFun
          ((E.map (extraDegen T (n + 1) X)).toFun x) := by
      intro i
      rw [← E.map_comp, ← E.map_comp]
      exact congrArg (fun g => (E.map g).toFun x) (ed1 T X (n + 1) i.val i.isLt)
    have hE2 : (E.map (extraDegen T (n + 2) X)).toFun
          ((E.map (faceMap T (n + 2) (Fin.last (n + 2)) (T.G.obj X))).toFun x) = x := by
      rw [← E.map_comp]
      exact (congrArg (fun g => (E.map g).toFun x) (ed2 T X (n + 2))).trans (E.map_id _ x)
    show contractingHomotopy T E X (n + 1) (cochainDiff T E (T.G.obj X) (n + 1) x) +
      cochainDiff T E (T.G.obj X) n (contractingHomotopy T E X n x) = x
    simp only [contractingHomotopy, cd_eq, altSign_eq, hom_sum, hom_zsmul]
    exact alg n (fun i => (E.map (faceMap T (n + 1) i (T.G.obj X))).toFun
        ((E.map (extraDegen T (n + 1) X)).toFun x))
      (fun i => (E.map (extraDegen T (n + 2) X)).toFun
        ((E.map (faceMap T (n + 2) i (T.G.obj X))).toFun x)) x hE1 hE2
  · intro x hx
    have h : (E.map (faceMap T 1 0 (T.G.obj X))).toFun x =
        (E.map (faceMap T 1 1 (T.G.obj X))).toFun x := by
      have hx' : (0 + (E.map (faceMap T 1 0 (T.G.obj X))).toFun x) +
          -(E.map (faceMap T 1 1 (T.G.obj X))).toFun x = 0 := hx
      rw [zero_add, add_neg_eq_zero] at hx'
      exact hx'
    have e1 := ed1 T X 0 0 (by omega)
    have e2 := ed2 T X 1
    have k1 : (E.map (T.eps (T.G.obj X))).toFun ((E.map (T.delta X)).toFun x) =
        (E.map (extraDegen T 1 X)).toFun ((E.map (faceMap T 1 0 (T.G.obj X))).toFun x) := by
      exact (E.map_comp (T.delta X) (T.eps (T.G.obj X)) x).symm.trans
        ((congrArg (fun g => (E.map g).toFun x) e1.symm).trans (E.map_comp _ _ x))
    rw [k1, h]
    exact ((E.map_comp _ _ x).symm.trans
      ((congrArg (fun g => (E.map g).toFun x) e2).trans (E.map_id _ x))).symm
  · intro C A M
    refine ⟨{ obj := M.homGrp
              map := fun {X Y} f =>
                { toFun := fun u => cast (M.homCarrier_eq X).symm
                    ((SliceCat C A).comp (cast (M.homCarrier_eq Y) u) f)
                  map_zero := M.precomp_zero f
                  map_add := fun u v => M.precomp_add f u v
                  map_neg := fun u => M.precomp_neg f u }
              map_id := ?_
              map_comp := ?_ }, fun X => rfl⟩
    · intro X x
      exact (congrArg (fun t => cast (M.homCarrier_eq X).symm t)
        ((SliceCat C A).comp_id (cast (M.homCarrier_eq X) x))).trans
        ((cast_cast _ _ x).trans (cast_eq _ x))
    · intro X Y Z g f z
      exact ((congrArg (fun t => cast (M.homCarrier_eq X).symm t)
        ((SliceCat C A).assoc (cast (M.homCarrier_eq Z) z) g f)).symm.trans
        (congrArg (fun (t : SliceHom Y M.obj) => cast (M.homCarrier_eq X).symm ((SliceCat C A).comp t f))
          ((cast_cast (M.homCarrier_eq Y).symm (M.homCarrier_eq Y) _).trans (cast_eq _ _))).symm)
  · refine ⟨?_, ?_, by decide, ?_⟩
    · intro A
      obtain ⟨u1, -⟩ := A.term_uniq (1 : Fin 3)
      obtain ⟨u2, -⟩ := A.term_uniq (2 : Fin 3)
      have h1 : (1 : Fin 3) = A.term ∨ (1 : Fin 3) = 0 := PLift.down u1
      have h2 : (2 : Fin 3) = A.term ∨ (2 : Fin 3) = 0 := PLift.down u2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      all_goals first
        | exact absurd (h1.trans h2.symm) (by decide)
        | exact absurd h2 (by decide)
        | exact absurd h1 (by decide)
    · show (0 : Fin 3) ≠ 1
      decide
    · first | rfl | decide
