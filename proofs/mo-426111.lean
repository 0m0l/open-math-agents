import OMAStatements.S_mo_426111
import Mathlib

-- Problem: mo-426111
-- Upstream: https://mathoverflow.net/questions/426111
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_426111
open OMA.S_mo_426111
open Polynomial

noncomputable instance (k : FieldK) : Field k.Carrier := by
  letI : Add k.Carrier := ⟨k.add⟩
  letI : Mul k.Carrier := ⟨k.mul⟩
  letI : Neg k.Carrier := ⟨k.neg⟩
  letI : Zero k.Carrier := ⟨k.zero⟩
  letI : One k.Carrier := ⟨k.one⟩
  letI : Inv k.Carrier := ⟨fun a => if a = k.zero then k.zero else k.inv a⟩
  exact Field.ofMinimalAxioms _ k.add_assoc k.zero_add
    (fun a => (k.add_comm _ _).trans (k.add_neg_cancel a))
    k.mul_assoc k.mul_comm k.one_mul
    (fun a ha => by change k.mul a (if a = k.zero then k.zero else k.inv a) = k.one; have ha' : a ≠ k.zero := ha; rw [if_neg ha']; exact k.mul_inv_cancel a ha')
    (by change (if k.zero = k.zero then k.zero else k.inv k.zero) = k.zero; simp)
    k.left_distrib ⟨k.one, k.zero, k.one_ne_zero⟩

variable {k : FieldK}

noncomputable def P : Poly k → Polynomial k.Carrier
  | [] => 0
  | a :: as => C a + X * P as

lemma coeffP (f : Poly k) (i : Nat) : (P f).coeff i = polyCoeff f i := by
  induction f generalizing i with
  | nil => rfl
  | cons a as ih =>
    cases i with
    | zero => simp [P, polyCoeff]
    | succ i => simp [P, polyCoeff, ih, coeff_X_mul]

lemma eqP (f g : Poly k) : PolyEq f g ↔ P f = P g := by
  constructor
  · intro h; ext i; rw [coeffP, coeffP]; exact h i
  · intro h i; rw [← coeffP, ← coeffP, h]

lemma pTrim (f : Poly k) : P (polyTrim f) = P f := by
  induction f with
  | nil => rfl
  | cons a as ih =>
    simp only [polyTrim]
    cases h : polyTrim as with
    | nil =>
      rw [h] at ih
      change 0 = P as at ih
      change P (if (k.decEq a k.zero).decide then [] else [a]) = P (a :: as)
      by_cases ha : a = k.zero
      · subst a
        simp only [decide_true, if_true, P, ← ih, mul_zero, add_zero]
        change 0 = C (0 : k.Carrier)
        simp
      · simp [ha, P, ← ih]
    | cons b bs =>
      change P (a :: b :: bs) = P (a :: as)
      change C a + X * P (b :: bs) = C a + X * P as
      rw [← h, ih]

lemma pAdd (f g : Poly k) : P (polyAdd f g) = P f + P g := by
  induction f generalizing g with
  | nil => simp [polyAdd, P]
  | cons a as ih =>
    cases g with
    | nil => simp [polyAdd, P]
    | cons b bs =>
      change C (a + b) + X * P (polyAdd as bs) = _
      rw [ih, map_add, P, P, mul_add]
      abel

lemma pScale (c : k.Carrier) (f : Poly k) : P (polyScale c f) = C c * P f := by
  induction f with
  | nil => simp [P, polyScale]
  | cons a as ih =>
    change C (c * a) + X * P (polyScale c as) = _
    rw [ih, map_mul, P]
    ring

lemma pMul (f g : Poly k) : P (polyMul f g) = P f * P g := by
  induction f with
  | nil => simp [P, polyMul]
  | cons a as ih =>
    rw [polyMul, pAdd, pScale, P, ih, P]
    change C a * P g + (C 0 + X * (P as * P g)) = _
    rw [map_zero]
    ring

lemma pOne : P (polyOne k) = 1 := by
  change C 1 + X * 0 = 1
  simp

lemma pX : P (polyX k) = X := by
  change C 0 + X * (C 1 + X * 0) = X
  simp

lemma pPow (f : Poly k) (n : Nat) : P (polyPow f n) = P f ^ n := by
  induction n with
  | zero => exact pOne
  | succ n ih => rw [polyPow, pMul, ih, pow_succ']


lemma trimFixed (f : Poly k) : polyTrim (polyTrim f) = polyTrim f := by
  induction f with
  | nil => rfl
  | cons a as ih =>
    simp only [polyTrim]
    cases h : polyTrim as with
    | nil =>
      by_cases ha : a = k.zero
      · simp [ha, polyTrim]
      · simp [ha, polyTrim]
    | cons b bs =>
      change polyTrim (a :: b :: bs) = a :: b :: bs
      rw [h] at ih
      change (match polyTrim (b :: bs) with | [] => if (k.decEq a k.zero).decide then [] else [a] | rest => a :: rest) = a :: b :: bs
      rw [ih]

lemma fixedTail {a : k.Carrier} {as : Poly k}
    (h : polyTrim (a :: as) = a :: as) : polyTrim as = as := by
  simp only [polyTrim] at h
  cases ht : polyTrim as with
  | nil =>
    rw [ht] at h
    change (if (k.decEq a k.zero).decide then [] else [a]) = a :: as at h
    by_cases ha : a = k.zero <;> simp_all
  | cons b bs =>
    rw [ht] at h
    simpa using h

lemma fixedNonzero (f : Poly k) (h : polyTrim f = f) (hn : f ≠ []) : P f ≠ 0 := by
  induction f with
  | nil => contradiction
  | cons a as ih =>
    have ht := fixedTail h
    cases as with
    | nil =>
      have ha : a ≠ k.zero := by
        intro he
        simp [polyTrim, he] at h
      simp only [P, mul_zero, add_zero, ne_eq, C_eq_zero]
      exact ha
    | cons b bs =>
      intro hz
      have hp : P (b :: bs) = 0 := by
        ext i
        have hh := congrArg (fun p : Polynomial k.Carrier => p.coeff (i+1)) hz
        simpa [P, coeff_X_mul] using hh
      exact ih ht (by simp) hp

lemma degFixed (f : Poly k) (h : polyTrim f = f) :
    (P f).natDegree = f.length - 1 := by
  induction f with
  | nil => simp [P]
  | cons a as ih =>
    have ht := fixedTail h
    cases as with
    | nil => simp [P]
    | cons b bs =>
      have hn := fixedNonzero (b :: bs) ht (by simp)
      rw [P, natDegree_C_add, natDegree_X_mul hn, ih ht]
      simp

lemma pDeg (f : Poly k) : (P f).natDegree = polyDeg f := by
  rw [polyDeg, ← pTrim f, degFixed _ (trimFixed f)]

lemma fixedInj (f g : Poly k) (hf : polyTrim f = f) (hg : polyTrim g = g)
    (h : P f = P g) : f = g := by
  induction f generalizing g with
  | nil =>
    by_contra hn
    exact fixedNonzero g hg (Ne.symm hn) h.symm
  | cons a as ih =>
    cases g with
    | nil => exact False.elim (fixedNonzero _ hf (by simp) h)
    | cons b bs =>
      have hab := congrArg (fun p : Polynomial k.Carrier => p.coeff 0) h
      have hab' : a = b := by simpa [P] using hab
      subst b
      congr 1
      apply ih bs (fixedTail hf) (fixedTail hg)
      ext i
      have hh := congrArg (fun p : Polynomial k.Carrier => p.coeff (i+1)) h
      simpa [P, coeff_X_mul] using hh

lemma coeffBound (f : Poly k) (i : Nat) (h : f.length ≤ i) :
    polyCoeff f i = k.zero := by
  induction f generalizing i with
  | nil => rfl
  | cons a as ih =>
    cases i with
    | zero => simp at h
    | succ i => exact ih i (by simpa using h)

lemma surjP : Function.Surjective (P (k := k)) := by
  intro p
  let f : Poly k := List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i)
  have hh (l : Poly k) (i : Nat) (hi : i < l.length) :
      polyCoeff l i = l[i] := by
    induction l generalizing i with
    | nil => simp at hi
    | cons a as ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i (by simpa using hi)
  refine ⟨f, ?_⟩
  ext i
  rw [coeffP]
  by_cases hi : i < p.natDegree + 1
  · have hf : i < f.length := by simpa [f] using hi
    rw [hh f i hf]
    change (List.ofFn (fun j : Fin (p.natDegree + 1) => p.coeff j))[i] = p.coeff i
    rw [List.getElem_ofFn]
  · rw [coeffBound f i (by simpa [f] using Nat.le_of_not_gt hi)]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

lemma monicP (f : Poly k) : IsMonic f ↔ (P f).Monic := by
  rw [IsMonic, ← pDeg, ← coeffP, coeff_natDegree]
  change _ ↔ (P f).leadingCoeff = 1
  exact ⟨And.left, fun h => ⟨h, fun i hi => by rw [← coeffP]; exact coeff_eq_zero_of_natDegree_lt hi⟩⟩

lemma irredP (f : Poly k) (hm : (P f).Monic) : IsIrred f ↔ Irreducible (P f) := by
  rw [IsIrred, ← pDeg, irreducible_iff]
  constructor
  · rintro ⟨hd, hf⟩
    refine ⟨fun hu => ?_, ?_⟩
    · have := natDegree_eq_zero_of_isUnit hu
      omega
    · intro a b hab
      obtain ⟨l, rfl⟩ := surjP a
      obtain ⟨m, rfl⟩ := surjP b
      have ht := hf l m ((eqP _ _).mpr (by rw [pMul, ← hab]))
      have hne : P l * P m ≠ 0 := hab ▸ hm.ne_zero
      rcases ht with h|h
      · left
        rw [← pDeg] at h
        rw [eq_C_of_natDegree_eq_zero h]
        apply isUnit_C.mpr
        apply isUnit_iff_ne_zero.mpr
        intro he
        apply hne
        rw [eq_C_of_natDegree_eq_zero h, he, map_zero, zero_mul]
      · right
        rw [← pDeg] at h
        rw [eq_C_of_natDegree_eq_zero h]
        apply isUnit_C.mpr
        apply isUnit_iff_ne_zero.mpr
        intro he
        apply hne
        rw [eq_C_of_natDegree_eq_zero h, he, map_zero, mul_zero]
  · rintro ⟨hu, hf⟩
    refine ⟨?_, ?_⟩
    · by_contra h
      have hh : (P f).natDegree = 0 := by omega
      exact hu (by rw [hm.natDegree_eq_zero.mp hh]; exact isUnit_one)
    · intro a b h
      have hh := hf (a := P a) (b := P b) (by rw [← pMul]; exact ((eqP _ _).mp h).symm)
      simpa only [← pDeg] using hh.imp natDegree_eq_zero_of_isUnit natDegree_eq_zero_of_isUnit


lemma mirP (p : MonicIrred k) : (P p.val).Monic ∧ Irreducible (P p.val) :=
  ⟨(monicP _).mp p.property.2.1, (irredP _ ((monicP _).mp p.property.2.1)).mp p.property.2.2⟩

lemma liftMir (p : Polynomial k.Carrier) (hm : p.Monic) (hi : Irreducible p) :
    ∃ q : MonicIrred k, P q.val = p := by
  obtain ⟨f, rfl⟩ := surjP p
  have ht : P (polyTrim f) = P f := pTrim f
  have hm' : (P (polyTrim f)).Monic := ht ▸ hm
  have hi' : Irreducible (P (polyTrim f)) := ht ▸ hi
  exact ⟨⟨polyTrim f, trimFixed f, (monicP _).mpr hm', (irredP _ hm').mpr hi'⟩, ht⟩

lemma fixedX : polyTrim (polyX k) = polyX k := by
  simp [polyX, polyTrim, k.one_ne_zero]

noncomputable def origin (k : FieldK) : MonicIrred k :=
  ⟨polyX k, fixedX, (monicP _).mpr (pX (k := k) ▸ monic_X),
   (irredP _ (pX (k := k) ▸ monic_X)).mpr (pX (k := k) ▸ irreducible_X)⟩

lemma originVal (p : MonicIrred k) : p.val = polyX k ↔ p = origin k :=
  ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

lemma other (L : List (MonicIrred k)) : ∃ p : MonicIrred k, p ∉ L ∧ p.val ≠ polyX k := by
  classical
  let F : Polynomial k.Carrier := X * (L.map (fun p => P p.val)).prod
  have hp : (L.map (fun p => P p.val)).prod ≠ 0 := by
    induction L with
    | nil => simp
    | cons a as ih => simpa only [List.map_cons, List.prod_cons] using mul_ne_zero (mirP a).1.ne_zero ih
  have hF : (F + 1).natDegree ≠ 0 := by
    rw [show (1 : Polynomial k.Carrier) = C 1 by simp, natDegree_add_C]
    dsimp [F]
    rw [natDegree_X_mul hp]
    omega
  obtain ⟨p, hm, hi, hd⟩ := exists_monic_irreducible_factor (F + 1) (fun hu => hF (natDegree_eq_zero_of_isUnit hu))
  obtain ⟨q, hq⟩ := liftMir p hm hi
  have hnd : ¬ p ∣ F := by
    intro hh
    have he := dvd_sub hd hh
    have hh' : p ∣ 1 := by simpa using he
    exact hi.not_isUnit (isUnit_of_dvd_one hh')
  refine ⟨q, ?_, ?_⟩
  · intro h
    apply hnd
    rw [← hq]
    dsimp [F]
    exact dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map_of_mem h)) _
  · intro h
    apply hnd
    rw [← hq, h, pX]
    dsimp [F]
    exact dvd_mul_right _ _

lemma emb1 (p : MonicIrred k) : ptPoly (embedU1 p) = p.val := by
  unfold embedU1
  split <;> simp_all [ptPoly]

lemma emb2 (p : MonicIrred k) : ptPoly (embedU2 p) = p.val := by
  unfold embedU2
  split <;> simp_all [ptPoly]

lemma emb1_ne (p : MonicIrred k) : embedU1 p ≠ DoubleOriginPt.q2 := by
  unfold embedU1
  split <;> simp

lemma emb2_ne (p : MonicIrred k) : embedU2 p ≠ DoubleOriginPt.q1 := by
  unfold embedU2
  split <;> simp

lemma embOrigin1 : embedU1 (origin k) = DoubleOriginPt.q1 := by
  simp [embedU1, origin]

lemma embOrigin2 : embedU2 (origin k) = DoubleOriginPt.q2 := by
  simp [embedU2, origin]

lemma embAway (p : MonicIrred k) (h : p.val ≠ polyX k) :
    embedU1 p = DoubleOriginPt.away p h ∧ embedU2 p = DoubleOriginPt.away p h := by
  simp [embedU1, embedU2, h]

lemma cover (q : DoubleOriginPt k) : (∃ p, embedU1 p = q) ∨ (∃ p, embedU2 p = q) := by
  cases q with
  | q1 => exact Or.inl ⟨origin k, embOrigin1⟩
  | q2 => exact Or.inr ⟨origin k, embOrigin2⟩
  | away p h => exact Or.inl ⟨p, (embAway p h).1⟩

lemma canonDiag (g : GlobalSection k) : g.val.1 = g.val.2 := by
  obtain ⟨n, hn⟩ := g.property.2.2
  have he := (eqP _ _).mp hn
  rw [pMul, pMul, pPow, pX] at he
  exact fixedInj _ _ g.property.1 g.property.2.1
    (mul_left_cancel₀ (pow_ne_zero n X_ne_zero) he)

noncomputable def globEquiv (k : FieldK) : GlobalSection k ≃ CanonicalPoly k where
  toFun g := ⟨g.val.1, g.property.1⟩
  invFun f := ⟨(f.val, f.val), f.property, f.property, 0, fun _ => rfl⟩
  left_inv g := Subtype.ext (Prod.ext rfl (canonDiag g))
  right_inv _ := rfl

lemma finiteOrAll (Z : DoubleOriginPt k → Prop) (h : IsZariskiClosed Z) :
    (∀ q, Z q) ∨ ∃ L : List (DoubleOriginPt k), ∀ q, Z q → q ∈ L := by
  classical
  rcases h with ⟨h1,h2⟩
  rcases h1 with h1|⟨L1,h1⟩ <;> rcases h2 with h2|⟨L2,h2⟩
  · left
    intro q
    rcases cover q with ⟨p,rfl⟩|⟨p,rfl⟩
    · exact h1 p
    · exact h2 p
  · obtain ⟨p, hp, hn⟩ := other L2
    exact False.elim (hp (h2 p (by change Z (embedU2 p); rw [(embAway p hn).2, ← (embAway p hn).1]; exact h1 p)))
  · obtain ⟨p, hp, hn⟩ := other L1
    exact False.elim (hp (h1 p (by change Z (embedU1 p); rw [(embAway p hn).1, ← (embAway p hn).2]; exact h2 p)))
  · right
    refine ⟨L1.map embedU1 ++ L2.map embedU2, ?_⟩
    intro q hq
    rcases cover q with ⟨p,rfl⟩|⟨p,rfl⟩
    · exact List.mem_append_left _ (List.mem_map_of_mem (h1 _ hq))
    · exact List.mem_append_right _ (List.mem_map_of_mem (h2 _ hq))

noncomputable def pointMir : DoubleOriginPt k → MonicIrred k
  | .q1 => origin k
  | .q2 => origin k
  | .away p _ => p

lemma ptMirVal (q : DoubleOriginPt k) : (pointMir q).val = ptPoly q := by
  cases q <;> rfl

lemma outside (L : List (DoubleOriginPt k)) : ∃ q, q ∉ L := by
  obtain ⟨p,hp,hn⟩ := other (L.map pointMir)
  exact ⟨.away p hn, fun h => hp (List.mem_map_of_mem h)⟩

lemma meet (U V : DoubleOriginPt k → Prop)
    (hu : IsZariskiOpen U) (hv : IsZariskiOpen V)
    (hU : ∃ q, U q) (hV : ∃ q, V q) : ∃ q, U q ∧ V q := by
  classical
  rcases finiteOrAll _ hu with hu|⟨L,hu⟩
  · obtain ⟨q,hq⟩ := hU
    exact False.elim (hu q hq)
  rcases finiteOrAll _ hv with hv|⟨M,hv⟩
  · obtain ⟨q,hq⟩ := hV
    exact False.elim (hv q hq)
  obtain ⟨q,hq⟩ := outside (L ++ M)
  exact ⟨q, not_not.mp (fun h => hq (List.mem_append_left _ (hu _ h))),
    not_not.mp (fun h => hq (List.mem_append_right _ (hv _ h)))⟩

lemma chart1 : IsZariskiOpen (fun q : DoubleOriginPt k => ∃ p, embedU1 p = q) ∧
    ¬ IsZariskiClosed (fun q : DoubleOriginPt k => ∃ p, embedU1 p = q) := by
  constructor
  · constructor
    · exact Or.inr ⟨[], fun p h => False.elim (h ⟨p,rfl⟩)⟩
    · refine Or.inr ⟨[origin k], fun p h => ?_⟩
      by_cases hn : p.val = polyX k
      · simpa using (originVal p).mp hn
      · exact False.elim (h ⟨p, (embAway p hn).1.trans (embAway p hn).2.symm⟩)
  · intro h
    rcases h.1 with h1 | ⟨L,h1⟩
    · rcases h.2 with h2 | ⟨L,h2⟩
      · obtain ⟨p,hp⟩ := h2 (origin k)
        exact emb1_ne p (hp.trans embOrigin2)
      · obtain ⟨p,hp,hn⟩ := other L
        exact hp (h2 p ⟨p, (embAway p hn).1.trans (embAway p hn).2.symm⟩)
    · obtain ⟨p,hp,_⟩ := other L
      exact hp (h1 p ⟨p,rfl⟩)

lemma chart2 : IsZariskiOpen (fun q : DoubleOriginPt k => ∃ p, embedU2 p = q) ∧
    ¬ IsZariskiClosed (fun q : DoubleOriginPt k => ∃ p, embedU2 p = q) := by
  constructor
  · constructor
    · refine Or.inr ⟨[origin k], fun p h => ?_⟩
      by_cases hn : p.val = polyX k
      · simpa using (originVal p).mp hn
      · exact False.elim (h ⟨p, (embAway p hn).2.trans (embAway p hn).1.symm⟩)
    · exact Or.inr ⟨[], fun p h => False.elim (h ⟨p,rfl⟩)⟩
  · intro h
    rcases h.2 with h2 | ⟨L,h2⟩
    · rcases h.1 with h1 | ⟨L,h1⟩
      · obtain ⟨p,hp⟩ := h1 (origin k)
        exact emb2_ne p (hp.trans embOrigin1)
      · obtain ⟨p,hp,hn⟩ := other L
        exact hp (h1 p ⟨p, (embAway p hn).2.trans (embAway p hn).1.symm⟩)
    · obtain ⟨p,hp,_⟩ := other L
      exact hp (h2 p ⟨p,rfl⟩)


lemma listEq (f g : Poly k) : polyListEqb f g = true ↔ f = g := by
  induction f generalizing g with
  | nil => cases g <;> simp [polyListEqb]
  | cons a as ih =>
    cases g with
    | nil => simp [polyListEqb]
    | cons b bs => simp [polyListEqb, ih]

lemma pointEq (q r : DoubleOriginPt k) : ptEqb q r = true ↔ q = r := by
  cases q <;> cases r <;> simp [ptEqb, listEq, Subtype.ext_iff]

lemma zAdd (z w : ZeroCycle k) (q : DoubleOriginPt k) :
    zcCoeff (zcAdd z w) q = zcCoeff z q + zcCoeff w q := by
  induction z with
  | nil => simp [zcAdd, zcCoeff]
  | cons a as ih =>
    rcases a with ⟨p,c⟩
    change (if ptEqb p q then c else 0) + zcCoeff (zcAdd as w) q = _
    rw [ih, zcCoeff]
    abel

lemma zNeg (z : ZeroCycle k) (q : DoubleOriginPt k) :
    zcCoeff (zcNeg z) q = -zcCoeff z q := by
  induction z with
  | nil => simp [zcNeg, zcCoeff]
  | cons a as ih =>
    rcases a with ⟨p,c⟩
    change (if ptEqb p q then -c else 0) + zcCoeff (zcNeg as) q = _
    rw [ih, zcCoeff]
    split
    · simp_all
      omega
    · simp_all

lemma zSmul (n : Int) (z : ZeroCycle k) (q : DoubleOriginPt k) :
    zcCoeff (zcSmul n z) q = n * zcCoeff z q := by
  induction z with
  | nil => simp [zcSmul, zcCoeff]
  | cons a as ih =>
    rcases a with ⟨p,c⟩
    change (if ptEqb p q then n * c else 0) + zcCoeff (zcSmul n as) q = _
    rw [ih, zcCoeff]
    split <;> simp [mul_add]

def diff (z : ZeroCycle k) : Int := zcCoeff z .q1 - zcCoeff z .q2

lemma diffAdd (z w : ZeroCycle k) : diff (zcAdd z w) = diff z + diff w := by
  simp only [diff, zAdd]
  ring

lemma diffNeg (z : ZeroCycle k) : diff (zcNeg z) = -diff z := by
  simp only [diff, zNeg]
  ring

lemma diffSmul (n : Int) (z : ZeroCycle k) : diff (zcSmul n z) = n * diff z := by
  simp only [diff, zSmul]
  ring

lemma divP (a b : Poly k) : PolyDivides a b ↔ P a ∣ P b := by
  constructor
  · rintro ⟨l,hl⟩
    exact ⟨P l, ((eqP _ _).mp hl).symm.trans (pMul _ _)⟩
  · rintro ⟨p,hp⟩
    obtain ⟨l,rfl⟩ := surjP p
    exact ⟨l, (eqP _ _).mpr ((pMul _ _).trans hp.symm)⟩

lemma ordP (p f : Poly k) (n : Nat) : HasOrdAt p f n ↔ emultiplicity (P p) (P f) = n := by
  simp only [HasOrdAt, divP, pPow]
  exact emultiplicity_eq_coe.symm

lemma ptPrime (q : DoubleOriginPt k) : Prime (P (ptPoly q)) := by
  rw [← ptMirVal]
  exact (mirP (pointMir q)).2.prime

lemma ratDiff {z w : ZeroCycle k} (h : RatEquiv z w) : diff z = diff w := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨a,b,ha,hb,hc⟩ := hr .q1
  obtain ⟨c,d,hc',hd',he⟩ := hr .q2
  rw [ordP] at ha hb hc' hd'
  change emultiplicity (P (polyX k)) (P r.num) = (a : ENat) at ha
  change emultiplicity (P (polyX k)) (P r.num) = (c : ENat) at hc'
  change emultiplicity (P (polyX k)) (P r.den) = (b : ENat) at hb
  change emultiplicity (P (polyX k)) (P r.den) = (d : ENat) at hd'
  have h1 : a = c := by exact_mod_cast ha.symm.trans hc'
  have h2 : b = d := by exact_mod_cast hb.symm.trans hd'
  rw [h1,h2] at hc
  have hz : diff (zcAdd z (zcNeg w)) = 0 := by
    unfold diff
    rw [hc,he,sub_self]
  rw [diffAdd, diffNeg] at hz
  omega

def repPt : DoubleOriginPt k → DoubleOriginPt k
  | .q1 => .q2
  | q => q

lemma rep_ne (q : DoubleOriginPt k) : repPt q ≠ .q1 := by
  cases q <;> simp [repPt]

lemma rep_poly (q : DoubleOriginPt k) : ptPoly (repPt q) = ptPoly q := by
  cases q <;> rfl

lemma poly_inj {q r : DoubleOriginPt k} (hq : q ≠ .q1) (hr : r ≠ .q1)
    (h : P (ptPoly q) = P (ptPoly r)) : q = r := by
  have he : ptPoly q = ptPoly r := by
    rw [← ptMirVal q, ← ptMirVal r]
    apply fixedInj _ _ (pointMir q).property.1 (pointMir r).property.1
    simpa only [ptMirVal] using h
  cases q with
  | q1 => contradiction
  | q2 =>
    cases r with
    | q1 => contradiction
    | q2 => rfl
    | away p hp => exact False.elim (hp he.symm)
  | away p hp =>
    cases r with
    | q1 => contradiction
    | q2 => exact False.elim (hp he)
    | away p' hp' =>
      have hpp : p = p' := Subtype.ext he
      subst p'
      rfl

lemma polyMult (q r : DoubleOriginPt k) (hq : q ≠ .q1) (hr : r ≠ .q1) :
    emultiplicity (P (ptPoly q)) (P (ptPoly r)) =
      if ptEqb r q then 1 else 0 := by
  by_cases h : r = q
  · subst r
    rw [if_pos ((pointEq _ _).mpr rfl)]
    simpa using emultiplicity_pow_self_of_prime (ptPrime q) 1
  · have he : ptEqb r q ≠ true := fun hh => h ((pointEq _ _).mp hh)
    rw [if_neg he]
    apply emultiplicity_eq_zero.mpr
    intro hd
    have ha := (ptPrime q).irreducible.associated_of_dvd (ptPrime r).irreducible hd
    have hm (s : DoubleOriginPt k) : (P (ptPoly s)).Monic := by
      rw [← ptMirVal]; exact (mirP (pointMir s)).1
    exact h ((poly_inj hq hr (eq_of_monic_of_associated (hm q) (hm r) ha)).symm)

def cycleProduct (f : Int → Nat) : ZeroCycle k → Poly k
  | [] => polyOne k
  | (p,c)::zs =>
    if ptEqb p .q1 then cycleProduct f zs
    else polyMul (polyPow (ptPoly p) (f c)) (cycleProduct f zs)

def cycleCount (f : Int → Nat) (q : DoubleOriginPt k) : ZeroCycle k → Nat
  | [] => 0
  | (p,c)::zs => (if ptEqb p q then f c else 0) + cycleCount f q zs

lemma cycleProd_ne (f : Int → Nat) (z : ZeroCycle k) : P (cycleProduct f z) ≠ 0 := by
  induction z with
  | nil => simp [cycleProduct, pOne]
  | cons a as ih =>
    rcases a with ⟨p,c⟩
    rw [cycleProduct]
    split
    · exact ih
    · rw [pMul, pPow]
      exact mul_ne_zero (pow_ne_zero _ (ptPrime p).ne_zero) ih

lemma cycleProd_mult (f : Int → Nat) (z : ZeroCycle k) (q : DoubleOriginPt k) (hq : q ≠ .q1) :
    emultiplicity (P (ptPoly q)) (P (cycleProduct f z)) = (cycleCount f q z : ENat) := by
  induction z with
  | nil =>
    simp only [cycleProduct,pOne,cycleCount,Nat.cast_zero]
    exact emultiplicity_eq_zero.mpr (fun h => (ptPrime q).not_isUnit (isUnit_of_dvd_one h))
  | cons a as ih =>
    rcases a with ⟨p,c⟩
    rw [cycleProduct, cycleCount]
    by_cases hp : p = .q1
    · subst p
      have hh : ptEqb (DoubleOriginPt.q1 (k := k)) q ≠ true :=
        fun h => hq ((pointEq _ _).mp h).symm
      rw [if_pos ((pointEq _ _).mpr rfl), if_neg hh, zero_add, ih]
    · have hp' : ptEqb p .q1 ≠ true := fun h => hp ((pointEq _ _).mp h)
      rw [if_neg hp', pMul,pPow,emultiplicity_mul (ptPrime q), emultiplicity_pow (ptPrime q), polyMult q p hq hp, ih, Nat.cast_add]
      split <;> simp

lemma countDiff (z : ZeroCycle k) (q : DoubleOriginPt k) :
    (cycleCount Int.toNat q z : Int) - (cycleCount (fun c => (-c).toNat) q z : Int) = zcCoeff z q := by
  induction z with
  | nil => rfl
  | cons a as ih =>
    rcases a with ⟨p,c⟩
    simp only [cycleCount, zcCoeff, Int.natCast_add]
    split <;> simp at * <;> omega

lemma principalOf {z : ZeroCycle k} (h : diff z = 0) :
    ∃ r : RatFun k, IsPrincipalDivisor r z := by
  let f := cycleProduct Int.toNat z
  let g := cycleProduct (fun c => (-c).toNat) z
  have neF (a : Int → Nat) : IsNonzero (cycleProduct a z) := by
    intro he
    exact cycleProd_ne a z ((eqP _ _).mp he)
  refine ⟨⟨f,g,neF _,neF _⟩, fun q => ?_⟩
  let p := repPt q
  refine ⟨cycleCount Int.toNat p z, cycleCount (fun c => (-c).toNat) p z, ?_, ?_, ?_⟩
  · rw [ordP, ← rep_poly q]
    exact cycleProd_mult _ _ p (rep_ne q)
  · rw [ordP, ← rep_poly q]
    exact cycleProd_mult _ _ p (rep_ne q)
  · rw [countDiff]
    cases q with
    | q1 => change zcCoeff z .q1 = zcCoeff z .q2; exact sub_eq_zero.mp h
    | q2 => rfl
    | away p hp => rfl

lemma equivDiff {z w : ZeroCycle k} (h : diff z = diff w) : RatEquiv z w := by
  apply principalOf
  rw [diffAdd,diffNeg,h]
  omega

noncomputable def aEquiv (k : FieldK) : A0 k ≃ Int where
  toFun := Quot.lift diff (fun _ _ => ratDiff)
  invFun n := classOf [(.q1,n)]
  left_inv a := Quot.inductionOn a (fun z => Quot.sound (equivDiff (by simp [diff, zcCoeff, ptEqb])))
  right_inv n := by simp [classOf, diff, zcCoeff, ptEqb]

lemma aVal (z : ZeroCycle k) : aEquiv k (classOf z) = diff z := rfl

noncomputable def picEquiv (k : FieldK) : PicX k ≃ Int where
  toFun := Quot.lift Prod.snd (fun _ _ h => by obtain ⟨_,_,_,he⟩ := h; exact he)
  invFun n := Quot.mk _ (⟨k.one,k.one_ne_zero⟩,n)
  left_inv u := Quot.inductionOn u (fun v => Quot.sound ⟨v.1, ⟨k.one,k.one_ne_zero⟩, k.mul_comm _ _, rfl⟩)
  right_inv _ := rfl


noncomputable def caAdd (a b : A0 k) : A0 k :=
  (aEquiv k).symm (aEquiv k a + aEquiv k b)

noncomputable def caNeg (a : A0 k) : A0 k :=
  (aEquiv k).symm (-aEquiv k a)

noncomputable def caSmul (n : Int) (a : A0 k) : A0 k :=
  (aEquiv k).symm (n * aEquiv k a)

lemma caAddVal (a b : A0 k) : aEquiv k (caAdd a b) = aEquiv k a + aEquiv k b :=
  (aEquiv k).apply_symm_apply _

lemma caNegVal (a : A0 k) : aEquiv k (caNeg a) = -aEquiv k a :=
  (aEquiv k).apply_symm_apply _

lemma caSmulVal (n : Int) (a : A0 k) : aEquiv k (caSmul n a) = n * aEquiv k a :=
  (aEquiv k).apply_symm_apply _

lemma zeroVal : aEquiv k (classOf zcZero) = 0 := rfl

lemma q1Val : aEquiv k (ptClass .q1) = 1 := rfl

lemma q2Val : aEquiv k (ptClass .q2) = -1 := rfl

lemma awayVal (p : MonicIrred k) (h : p.val ≠ polyX k) :
    aEquiv k (ptClass (.away p h)) = 0 := rfl

noncomputable def chEquiv (k : FieldK) : ChowRing k ≃ DualNumbersZ :=
  Equiv.prodCongr (Equiv.refl Int) (aEquiv k)

lemma chVal (x : ChowRing k) : chEquiv k x = (x.1, aEquiv k x.2) := rfl

noncomputable def cEquiv (k : FieldK) : PicX k ≃ A0 k :=
  (picEquiv k).trans (aEquiv k).symm

lemma cVal (u : LaurentUnit k) : aEquiv k (cEquiv k (Quot.mk (@PicRel k) u)) = u.2 := by
  change aEquiv k ((aEquiv k).symm u.2) = u.2
  exact (aEquiv k).apply_symm_apply _

def mkFieldK (K : Type) [Field K] [DecidableEq K] : FieldK where
  Carrier := K
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := Inv.inv
  decEq := inferInstance
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add
  one_ne_zero := one_ne_zero
  mul_inv_cancel := fun _ => mul_inv_cancel₀

lemma natCastK (K : Type) [Field K] [DecidableEq K] (n : Nat) :
    fieldNatCast (mkFieldK K) n = (n : K) := by
  induction n with
  | zero => change (0 : K) = (0 : Nat); simp
  | succ n ih =>
    change @HAdd.hAdd K K K _ (fieldNatCast (mkFieldK K) n) 1 = _
    rw [ih, Nat.cast_succ]

end OMA.Aux_mo_426111

open OMA.S_mo_426111 OMA.Aux_mo_426111 in
theorem OMA.solution : type_of% @OMA.S_mo_426111.main := by
  classical
  refine ⟨fun k => ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, cover, (by intro h; cases h), ⟨globEquiv k, fun _ => rfl⟩⟩
      · intro p q h
        apply Subtype.ext
        rw [← emb1 p, ← emb1 q, h]
      · intro p q h
        apply Subtype.ext
        rw [← emb2 p, ← emb2 q, h]
      · intro p h
        exact (embAway p h).1.trans (embAway p h).2.symm
    · refine ⟨meet, ?_, chart1, chart2, ?_⟩
      · intro U V hU hV hu hv
        exact meet U V hU hV ⟨_,hu⟩ ⟨_,hv⟩
      · intro Z hZ hn
        exact (finiteOrAll Z hZ).resolve_right hn
    · refine ⟨caAdd,caNeg,caSmul,chEquiv k,cEquiv k, ?_⟩
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro z w
        apply (aEquiv k).injective
        rw [caAddVal, aVal, aVal, aVal, diffAdd]
      · intro z
        apply (aEquiv k).injective
        rw [caNegVal, aVal, aVal, diffNeg]
      · intro n z
        apply (aEquiv k).injective
        rw [caSmulVal, aVal, aVal, diffSmul]
      · rfl
      · rfl
      · rfl
      · intro p h
        rfl
      · intro x y
        simp only [chVal, dualAdd, caAddVal]
      · intro x y
        simp only [chVal, dualMul, caAddVal, caSmulVal]
        rw [mul_comm y.1 (aEquiv k x.2)]
      · apply (aEquiv k).injective
        rw [caAddVal, q1Val,q2Val,zeroVal]
        decide
      · intro p h
        apply (aEquiv k).injective
        rw [awayVal,zeroVal]
      · intro n hn he
        have hh := congrArg (aEquiv k) he
        rw [caSmulVal,q1Val,zeroVal,mul_one] at hh
        exact hn hh
      · apply Prod.ext
        · simp
        · apply (aEquiv k).injective
          simp only [caAddVal,caSmulVal,q1Val,zeroVal,zero_mul,add_zero]
      · intro u
        apply (aEquiv k).injective
        rw [cVal,caSmulVal,q1Val,mul_one]
    · obtain ⟨p,_,hp⟩ := other (k := k) []
      exact ⟨p,hp⟩
  · refine ⟨mkFieldK (ZMod 2), ?_⟩
    decide
  · refine ⟨mkFieldK ℚ, fun n => ?_⟩
    rw [natCastK]
    change ((n+1 : Nat) : ℚ) ≠ 0
    exact_mod_cast Nat.succ_ne_zero n
