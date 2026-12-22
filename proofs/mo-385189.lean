import OMAStatements.S_mo_385189
import Mathlib

-- Problem: mo-385189
-- Upstream: https://mathoverflow.net/questions/385189
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_385189
open OMA.S_mo_385189

instance ag (A : AbGroup) : AddCommGroup A.G where
  zero := A.zero
  add := A.add
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero x := (A.add_comm _ _).trans (A.zero_add x)
  neg_add_cancel := A.add_left_neg
  nsmul := @nsmulRec A.G ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec A.G ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec A.G ⟨A.zero⟩ ⟨A.add⟩)

lemma si (m : ℕ) (f : Fin m → ℤ) : sumInt m f = ∑ i, f i := by
  induction m with
  | zero => simp [sumInt]
  | succ m ih => rw [sumInt, ih, Fin.sum_univ_castSucc]; rfl

lemma sf (A : AbGroup) (m : ℕ) (f : Fin m → A.G) : A.sumFin m f = ∑ i, f i := by
  induction m with
  | zero => simp [AbGroup.sumFin]; rfl
  | succ m ih => rw [AbGroup.sumFin, ih, Fin.sum_univ_castSucc]; rfl

lemma zs (A : AbGroup) (k : ℤ) (x : A.G) : A.zsmul k x = k • x := by
  have hn (n : ℕ) : A.nsmul n x = n • x := by
    induction n with
    | zero => rw [AbGroup.nsmul, zero_smul]; rfl
    | succ n ih => rw [AbGroup.nsmul, ih, succ_nsmul]; rfl
  cases k with
  | ofNat n => rw [AbGroup.zsmul, hn]; simp
  | negSucc n => rw [AbGroup.zsmul, hn, Int.negSucc_eq, neg_smul, ← Nat.cast_one (R := ℤ), ← Nat.cast_add, Nat.cast_smul_eq_nsmul]; rfl

lemma ss (C : RawComplex) (h : IsFreeComplex C) : IsFreeComplex (tensorS1 C) := by
  simp only [IsFreeComplex, si] at *
  intro n i k
  cases n with
  | zero =>
    refine Fin.addCases ?_ ?_ i <;> intro a <;>
      erw [Fin.sum_univ_add] <;> simp [tensorS1]
    apply h 0
  | succ n =>
    refine Fin.addCases ?_ ?_ i <;> intro a <;>
      refine Fin.addCases ?_ ?_ k <;> intro b <;>
      erw [Fin.sum_univ_add] <;> simp [tensorS1, h]

lemma flipSign (n : ℕ) : altSign (n+1) = -altSign n := by
  unfold altSign
  split_ifs <;> omega

lemma big (m x : ℕ) : ¬ m + m + x < m := by omega
lemma small {m : ℕ} (x : Fin m) : x.val < m + m := by omega

lemma ii (C : RawComplex) (h : IsFreeComplex C) : IsFreeComplex (tensorInterval1 C) := by
  simp only [IsFreeComplex, si] at *
  intro n i k
  cases n with
  | zero =>
    refine Fin.addCases (Fin.addCases ?_ ?_) ?_ i <;> intro a <;>
      refine Fin.addCases ?_ ?_ k <;> intro b <;>
      erw [Fin.sum_univ_add, Fin.sum_univ_add] <;>
      simp [tensorInterval1, big, h, Fin.val_inj, ite_mul, mul_ite, flipSign] <;> try ring
  | succ n =>
    refine Fin.addCases (Fin.addCases ?_ ?_) ?_ i <;> intro a <;>
      refine Fin.addCases (Fin.addCases ?_ ?_) ?_ k <;> intro b <;>
      erw [Fin.sum_univ_add, Fin.sum_univ_add] <;>
      simp [tensorInterval1, big, h, Fin.val_inj, ite_mul, mul_ite, flipSign] <;> try ring

variable {C D E : RawComplex}

lemma assoc {m n : ℕ} (a : Fin m → ℤ) (b : Fin m → Fin n → ℤ) (x : Fin n → ℤ) :
    ∑ j, a j * (∑ k, b j k * x k) = ∑ k, (∑ j, a j * b j k) * x k := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

lemma compMap {p : RawMap C D} {q : RawMap D E} (hp : IsCochainMap p)
    (hq : IsCochainMap q) : IsCochainMap (compRawMap q p) := by
  simp only [IsCochainMap, compRawMap, si] at *
  intro n i k
  rw [← assoc]
  simp_rw [hp]
  rw [assoc, assoc (E.d n i)]
  simp_rw [hq]

lemma pairtensorS1 (C : RawComplex) : IsRetractionPair (s1ProjMat C) (s1SectMat C) := by
  simp only [IsRetractionPair, IsCochainMap, si]
  refine ⟨?_, ?_, ?_⟩
  · intro n i k
    cases n with
    | zero =>
      try change Fin (C.rank 0) at k
      refine Fin.addCases ?_ ?_ i <;> intro a <;>
      simp [tensorS1, s1ProjMat, Fin.val_inj, ite_mul, mul_ite]
      all_goals exact fun hn => False.elim (hn (Finset.mem_univ _))
    | succ n =>
      refine Fin.addCases ?_ ?_ i <;> intro a <;>
      erw [Fin.sum_univ_add] <;>
      simp [tensorS1, s1ProjMat, Fin.val_inj, ite_mul, mul_ite]
  · intro n i k
    cases n with
    | zero =>
      try change Fin (C.rank 0) at k
      erw [Fin.sum_univ_add]
      simp [tensorS1, s1SectMat, Fin.val_inj, ite_mul, mul_ite]
    | succ n =>
      refine Fin.addCases ?_ ?_ k <;> intro a <;>
      erw [Fin.sum_univ_add] <;>
      simp [tensorS1, s1SectMat, Fin.val_inj, ite_mul, mul_ite]
  · intro n i k
    cases n with
    | zero =>
      try change Fin (C.rank 0) at k
      simp [tensorS1, s1ProjMat, s1SectMat, Fin.val_inj, mul_ite]
      all_goals exact fun hn => False.elim (hn (Finset.mem_univ _))
    | succ n =>
      erw [Fin.sum_univ_add]
      simp [tensorS1, s1ProjMat, s1SectMat, Fin.val_inj, mul_ite]

lemma pairtensorInterval1 (C : RawComplex) : IsRetractionPair (int1ProjMat C) (int1SectMat C) := by
  simp only [IsRetractionPair, IsCochainMap, si]
  refine ⟨?_, ?_, ?_⟩
  · intro n i k
    cases n with
    | zero =>
      refine Fin.addCases (Fin.addCases ?_ ?_) ?_ i <;> intro a <;>
      erw [Fin.sum_univ_add] <;>
      simp [tensorInterval1, int1ProjMat, Fin.val_inj, ite_mul, mul_ite, big]
      split <;> simp
    | succ n =>
      refine Fin.addCases (Fin.addCases ?_ ?_) ?_ i <;> intro a <;>
      erw [Fin.sum_univ_add, Fin.sum_univ_add] <;>
      simp [tensorInterval1, int1ProjMat, Fin.val_inj, ite_mul, mul_ite, big]
      split <;> simp
  · intro n i k
    cases n with
    | zero =>
      refine Fin.addCases ?_ ?_ k <;> intro a <;>
      erw [Fin.sum_univ_add, Fin.sum_univ_add] <;>
      simp [tensorInterval1, int1SectMat, Fin.val_inj, ite_mul, mul_ite, big]
    | succ n =>
      refine Fin.addCases (Fin.addCases ?_ ?_) ?_ k <;> intro a <;>
      erw [Fin.sum_univ_add, Fin.sum_univ_add] <;>
      simp [tensorInterval1, int1SectMat, Fin.val_inj, ite_mul, mul_ite, big]
  · intro n i k
    cases n with
    | zero =>
      erw [Fin.sum_univ_add]
      simp [tensorInterval1, int1ProjMat, int1SectMat, Fin.val_inj, mul_ite]
    | succ n =>
      erw [Fin.sum_univ_add, Fin.sum_univ_add]
      simp [tensorInterval1, int1ProjMat, int1SectMat, Fin.val_inj, mul_ite, big]

lemma compPair {p : RawMap C D} {s : RawMap D C} {q : RawMap D E} {t : RawMap E D}
    (a : IsRetractionPair p s) (b : IsRetractionPair q t) :
    IsRetractionPair (compRawMap q p) (compRawMap s t) := by
  refine ⟨compMap a.1 b.1, compMap b.2.1 a.2.1, ?_⟩
  have hb := b.2.2
  simp only [compRawMap, si] at hb ⊢
  intro n i k
  rw [← assoc]
  simp_rw [assoc _ (q n) (fun j => p n j k), hb]
  simpa [ite_mul, si] using a.2.2 n i k

lemma idPair (C : RawComplex) : IsRetractionPair (idRawMap C) (idRawMap C) := by
  simp [IsRetractionPair, IsCochainMap, idRawMap, si, ite_mul, mul_ite]

lemma tor (C : RawComplex) (k : ℕ) (h : IsFreeComplex C) :
    IsFreeComplex (tensorTorus C k) ∧ IsRetractionPair (torusProjMat C k) (torusSectMat C k) := by
  induction k with
  | zero => exact ⟨h, idPair C⟩
  | succ k ih => exact ⟨ss _ ih.1, compPair ih.2 (pairtensorS1 _)⟩

lemma cube (C : RawComplex) (k : ℕ) (h : IsFreeComplex C) :
    IsFreeComplex (tensorInterval C k) ∧ IsRetractionPair (intervalProjMat C k) (intervalSectMat C k) := by
  induction k with
  | zero => exact ⟨h, idPair C⟩
  | succ k ih => exact ⟨ii _ ih.1, compPair ih.2 (pairtensorInterval1 _)⟩

lemma act (A : AbGroup) {m n : ℕ} (a : Fin m → ℤ) (b : Fin m → Fin n → ℤ) (x : Fin n → A.G) :
    ∑ j, a j • (∑ k, b j k • x k) = ∑ k, (∑ j, a j * b j k) • x k := by
  simp only [Finset.smul_sum, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]

lemma dd (A : AbGroup) (h : IsFreeComplex C) (x : Fin (C.rank 3) → A.G) :
    evalD C A 4 (evalD C A 3 x) = 0 := by
  funext i
  simp only [IsFreeComplex, si] at h
  simp only [evalD, sf, zs]
  rw [act A]
  simp [h 3]

lemma commD (A : AbGroup) {p : RawMap C D} (h : IsCochainMap p)
    (n : ℕ) (x : Fin (C.rank n) → A.G) :
    pullback p A (n+1) (evalD C A n x) = evalD D A n (pullback p A n x) := by
  funext i
  simp only [IsCochainMap, si] at h
  simp only [pullback, evalD, sf, zs]
  rw [act A, act A]
  simp_rw [h]

lemma retract (A : AbGroup) {p : RawMap C D} {s : RawMap D C}
    (h : IsRetractionPair p s) (n : ℕ) (x : Fin (C.rank n) → A.G) :
    pullback s A n (pullback p A n x) = x := by
  funext i
  have t := h.2.2
  simp only [si] at t
  simp only [pullback, sf, zs]
  rw [act A]
  simp [t, ite_smul]

def mu (S : ShortExactZ2) : S.Theta.G →+ z2Group.G where
  toFun := S.mu
  map_zero' := S.mu_zero
  map_add' := S.mu_add

def incl (S : ShortExactZ2) : S.Kernel.G →+ S.Theta.G where
  toFun x := x.1
  map_zero' := rfl
  map_add' _ _ := rfl

lemma natural {A B : AbGroup} (f : A.G →+ B.G) (n : ℕ) (x : Fin (C.rank n) → A.G) :
    (fun i => f (evalD C A n x i)) = evalD C B n (fun i => f (x i)) := by
  funext i
  simp [evalD, sf, zs, map_sum]

def diff (C : RawComplex) (A : AbGroup) (n : ℕ) :
    (Fin (C.rank n) → A.G) →+ (Fin (C.rank (n+1)) → A.G) :=
  AddMonoidHom.mk' (evalD C A n) (by
    intro x y
    funext i
    simp [evalD, sf, zs, smul_add, Finset.sum_add_distrib])

def ExactLift (S : ShortExactZ2) (C : RawComplex) (x : Fin (C.rank 4) → z2Group.G) :=
  ∃ y : Fin (C.rank 4) → S.Theta.G, evalD C S.Theta 4 y = 0 ∧ ∀ i, mu S (y i) = x i

lemma strict (S : ShortExactZ2) (h : IsFreeComplex C) (x : Fin (C.rank 4) → z2Group.G) :
    CohomologyLiftsToTheta S C x ↔ ExactLift S C x := by
  constructor
  · rintro ⟨y, hy, b, hb⟩
    have sur : Function.Surjective (mu S) := by
      intro a
      change Bool at a
      cases a
      · exact ⟨_, S.mu_zero⟩
      · exact S.mu_surj
    choose c hc using fun i => sur (b i)
    refine ⟨y - evalD C S.Theta 3 c, ?_, ?_⟩
    · change diff C S.Theta 4 _ = 0
      rw [map_sub]
      change evalD C S.Theta 4 y - evalD C S.Theta 4 (evalD C S.Theta 3 c) = 0
      change evalD C S.Theta 4 y = 0 at hy
      rw [hy, dd _ h, sub_zero]
    · have eq := natural (C := C) (mu S) 3 c
      rw [funext hc, hb] at eq
      intro i
      have e : mu S (evalD C S.Theta 3 c i) = mu S (y i) - x i := congrFun eq i
      rw [Pi.sub_apply, map_sub, e, sub_sub_cancel]
  · rintro ⟨y, hy, he⟩
    refine ⟨y, hy, (0 : Fin (C.rank 3) → z2Group.G), ?_⟩
    refine (map_zero (diff C z2Group 3)).trans ?_
    funext i
    change (0 : z2Group.G) = mu S (y i) - x i
    rw [he, sub_self]

lemma bock (S : ShortExactZ2) (x : Fin (C.rank 4) → z2Group.G) :
    ExactLift S C x ↔ BocksteinVanishes S C x := by
  constructor
  · rintro ⟨y, hy, he⟩
    refine ⟨y, he, (0 : Fin (C.rank 4) → S.Kernel.G), ?_⟩
    have hz : evalD C S.Kernel 4 0 = 0 := map_zero (diff C S.Kernel 4)
    rw [hy, hz]
    rfl
  · rintro ⟨y, he, b, hb⟩
    refine ⟨y - (fun i => incl S (b i)), ?_, ?_⟩
    · change diff C S.Theta 4 _ = 0
      rw [map_sub, sub_eq_zero]
      exact hb.trans (natural (C := C) (incl S) 4 b)
    · intro i
      have e : mu S (incl S (b i)) = 0 := (b i).2
      rw [Pi.sub_apply, map_sub, e, sub_zero]
      exact he i

lemma carry (S : ShortExactZ2) {p : RawMap C D} (h : IsCochainMap p)
    {x : Fin (C.rank 4) → z2Group.G} (a : ExactLift S C x) :
    ExactLift S D (pullback p z2Group 4 x) := by
  obtain ⟨y, hy, he⟩ := a
  refine ⟨pullback p S.Theta 4 y, ?_, ?_⟩
  · rw [← commD _ h, hy]
    funext i
    simp [pullback, sf, zs]
  · intro i
    simp [pullback, sf, zs, map_sum, he]

lemma carryZero {p : RawMap C D} (h : IsCochainMap p)
    {x : Fin (C.rank 4) → z2Group.G}
    (a : Cohomologous C z2Group 4 x (fun _ => false)) :
    Cohomologous D z2Group 4 (pullback p z2Group 4 x) (fun _ => false) := by
  obtain ⟨b, hb⟩ := a
  have e : evalD C z2Group 3 b = x := by
    refine hb.trans ?_
    funext i
    exact add_zero (x i)
  refine ⟨pullback p z2Group 3 b, ?_⟩
  rw [← commD _ h, e]
  funext i
  exact (add_zero _).symm

lemma reflect (S : ShortExactZ2) {p : RawMap C D} {s : RawMap D C}
    (x : Fin (C.rank 4) → z2Group.G) (hc : IsFreeComplex C) (hd : IsFreeComplex D)
    (h : IsRetractionPair p s) :
    (Cohomologous D z2Group 4 (pullback p z2Group 4 x) (fun _ => false) ↔
      Cohomologous C z2Group 4 x (fun _ => false)) ∧
    (CohomologyLiftsToTheta S D (pullback p z2Group 4 x) ↔ CohomologyLiftsToTheta S C x) := by
  rw [strict S hc, strict S hd]
  refine ⟨⟨?_, carryZero h.1⟩, ⟨?_, carry S h.1⟩⟩
  · intro a
    have e := carryZero h.2.1 a
    rwa [retract _ h] at e
  · intro a
    have e := carry S h.2.1 a
    rwa [retract _ h] at e

lemma mf : IsFreeComplex manolescuComplex := by
  intro n i k
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

lemma ef : IsFreeComplex e8Complex := by
  intro n i k
  simp [si, e8Complex]

lemma mn : ¬ Cohomologous manolescuComplex z2Group 4 delta5 (fun _ => false) := by
  rintro ⟨b, hb⟩
  have e : false = true := congrFun hb ⟨0, by decide⟩
  contradiction

lemma en : ¬ Cohomologous e8Complex z2Group 4 delta4 (fun _ => false) := by
  rintro ⟨b, hb⟩
  have e : false = true := congrFun hb ⟨0, by decide⟩
  contradiction

lemma twice (A : AbGroup) (y : Fin (manolescuComplex.rank 4) → A.G)
    (i : Fin (manolescuComplex.rank 5)) :
    evalD manolescuComplex A 4 y i =
      A.add (y ⟨0, by decide⟩) (y ⟨0, by decide⟩) := by
  let x := y ⟨0, by decide⟩
  change A.add A.zero (A.add (A.add A.zero x) x) = A.add x x
  rw [A.zero_add, A.zero_add]

lemma ml (S : ShortExactZ2) :
    CohomologyLiftsToTheta S manolescuComplex delta5 ↔ HasOrderTwoLift S := by
  refine (strict S mf delta5).trans ?_
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨_, he ⟨0, by decide⟩, (twice _ y ⟨0, by decide⟩).symm.trans
      (congrFun hy _)⟩
  · rintro ⟨x, hx, ht⟩
    exact ⟨fun _ => x, funext fun i => (twice _ _ i).trans ht, fun _ => hx⟩

lemma el (S : ShortExactZ2) : CohomologyLiftsToTheta S e8Complex delta4 := by
  apply (strict S ef delta4).mpr
  obtain ⟨x, hx⟩ := S.mu_surj
  exact ⟨fun _ => x, funext fun i => Fin.elim0 i, fun _ => hx⟩

lemma splitIff (S : ShortExactZ2) : HasOrderTwoLift S ↔ Splits S := by
  constructor
  · rintro ⟨x, hx, ht⟩
    refine ⟨fun b => if b then x else S.Theta.zero, rfl, ?_, ?_⟩
    · intro a b
      cases a <;> cases b <;> simp [ht, S.Theta.zero_add, S.Theta.add_comm x]
    · intro a
      cases a <;> simp [hx, S.mu_zero]
  · rintro ⟨f, hf, ha, he⟩
    exact ⟨_, he true, (ha true true).symm.trans hf⟩

lemma noInt : ¬ HasOrderTwoLift intMod2SES := by
  rintro ⟨x, hx, ht⟩
  change ℤ at x
  change x + x = 0 at ht
  have e : x = 0 := by omega
  subst x
  cases hx

end OMA.Aux_mo_385189

open OMA.S_mo_385189 OMA.Aux_mo_385189

theorem OMA.solution : type_of% @OMA.S_mo_385189.main := by
  refine ⟨⟨splitIff, noInt, ⟨(0, true), rfl, rfl⟩⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro S C x h _
    exact (strict S h x).trans (bock S x)
  · intro S C D p s x hc hd h _
    exact reflect S x hc hd h
  · intro C k h
    exact ⟨(tor C k h).1, (tor C k h).2, (cube C k h).1, (cube C k h).2, h, idPair C⟩
  · refine ⟨mf, rfl, mn, ml, ?_⟩
    intro S k h
    obtain ⟨ht, pt⟩ := tor _ k mf
    obtain ⟨hi, pi⟩ := cube _ k mf
    have a := (ml S).not.mpr h
    exact ⟨(reflect S delta5 mf ht pt).2.not.mpr a,
      (reflect S delta5 mf hi pi).2.not.mpr a,
      (reflect S delta5 mf mf (idPair _)).2.not.mpr a⟩
  · refine ⟨ef, funext fun i => Fin.elim0 i, en, ?_⟩
    intro S k hk
    obtain ⟨ht, pt⟩ := tor _ k ef
    obtain ⟨hi, pi⟩ := cube _ k ef
    have t := reflect S delta4 ef ht pt
    have u := reflect S delta4 ef hi pi
    have v := reflect S delta4 ef ef (idPair _)
    exact ⟨by omega, t.1.not.mpr en, t.2.mpr (el S), u.1.not.mpr en,
      u.2.mpr (el S), v.1.not.mpr en, v.2.mpr (el S)⟩
