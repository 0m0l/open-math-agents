import OMAStatements.S_mo_259930
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_259930

namespace OMA.X259

instance instZeroAb (A : AbGrp) : Zero A.Carrier := ⟨A.zero⟩
instance instAddAb (A : AbGrp) : Add A.Carrier := ⟨A.add⟩
instance instNegAb (A : AbGrp) : Neg A.Carrier := ⟨A.neg⟩

instance instACGAb (A : AbGrp) : AddCommGroup A.Carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := fun a => by
    show A.add a A.zero = a
    rw [A.add_comm]; exact A.zero_add a
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem ab_add (A : AbGrp) (x y : A.Carrier) : A.add x y = x + y := rfl
theorem ab_zero (A : AbGrp) : A.zero = (0 : A.Carrier) := rfl
theorem ab_neg (A : AbGrp) (x : A.Carrier) : A.neg x = -x := rfl

def toAH {A B : AbGrp} (f : AbHom A B) : A.Carrier →+ B.Carrier where
  toFun := f.toFun
  map_zero' := by
    have h := f.map_add A.zero A.zero
    rw [A.zero_add] at h
    have h2 : f.toFun A.zero + f.toFun A.zero = f.toFun A.zero + 0 := by
      rw [add_zero]; exact h.symm
    exact add_left_cancel h2
  map_add' := f.map_add

theorem hom_zero {A B : AbGrp} (f : AbHom A B) : f.toFun 0 = 0 := (toAH f).map_zero
theorem hom_zero' {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := (toAH f).map_zero
theorem hom_add {A B : AbGrp} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add x y
theorem hom_neg {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (-x) = -f.toFun x := (toAH f).map_neg x
theorem hom_sub {A B : AbGrp} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (x - y) = f.toFun x - f.toFun y := (toAH f).map_sub x y
theorem hom_sum {A B : AbGrp} (f : AbHom A B) {m : Nat} (g : Fin m → A.Carrier) :
    f.toFun (∑ i, g i) = ∑ i, f.toFun (g i) := map_sum (toAH f) g Finset.univ
theorem hom_zsmul {A B : AbGrp} (f : AbHom A B) (z : ℤ) (x : A.Carrier) :
    f.toFun (z • x) = z • f.toFun x := map_zsmul (toAH f) z x

theorem finSum_eq (A : AbGrp) : ∀ (m : Nat) (f : Fin m → A.Carrier), finSum A m f = ∑ i, f i
  | 0, f => by simp [finSum]; rfl
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc, finSum, finSum_eq A m]
    rfl

theorem signAct_eq (A : AbGrp) (k : Nat) (x : A.Carrier) : signAct A k x = ((-1 : ℤ) ^ k) • x := by
  unfold signAct
  rcases Nat.even_or_odd k with h | h
  · have : k % 2 = 0 := Nat.even_iff.mp h
    rw [if_pos this, h.neg_one_pow, one_smul]
  · have : k % 2 = 1 := Nat.odd_iff.mp h
    rw [if_neg (by omega), h.neg_one_pow, neg_one_smul]; rfl

theorem hom_signAct {A B : AbGrp} (f : AbHom A B) (k : Nat) (x : A.Carrier) :
    f.toFun (signAct A k x) = signAct B k (f.toFun x) := by
  rw [signAct_eq, signAct_eq, hom_zsmul]

theorem signAct_zero (A : AbGrp) (k : Nat) : signAct A k 0 = 0 := by
  rw [signAct_eq, smul_zero]

theorem signAct_zero' (A : AbGrp) (k : Nat) : signAct A k A.zero = A.zero := signAct_zero A k

theorem signAct_signAct (A : AbGrp) (k : Nat) (x : A.Carrier) : signAct A k (signAct A k x) = x := by
  rw [signAct_eq, signAct_eq, smul_smul, ← mul_pow]; norm_num

theorem signAct_eq_zero (A : AbGrp) (k : Nat) (x : A.Carrier) : signAct A k x = 0 ↔ x = 0 := by
  constructor
  · intro h; rw [← signAct_signAct A k x, h, signAct_zero]
  · intro h; rw [h, signAct_zero]

/-! Part 1 -/

theorem pair_split {M : Type} [AddCommGroup M] {q : Nat} (G : Fin (q + 1) → Fin q → M) (i : Fin q) :
    ∑ j, G j i = (∑ b, if i ≤ b then G b.succ i else 0) + ∑ a, if a ≤ i then G a.castSucc i else 0 := by
  have hsplit : ∀ j, G j i = (if i.castSucc < j then G j i else 0) + (if j ≤ i.castSucc then G j i else 0) := by
    intro j
    by_cases h : i.castSucc < j
    · have : ¬ j ≤ i.castSucc := not_le.mpr h
      simp [h, this]
    · have : j ≤ i.castSucc := not_lt.mp h
      simp [h, this]
  rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib]
  congr 1
  · rw [Fin.sum_univ_succ]
    have h0 : ¬ (i.castSucc < (0 : Fin (q + 1))) := by
      simp
    rw [if_neg h0, zero_add]
    apply Finset.sum_congr rfl
    intro b _
    have : (i.castSucc < b.succ) ↔ i ≤ b := Fin.castSucc_lt_succ_iff
    by_cases hb : i ≤ b
    · rw [if_pos (this.mpr hb), if_pos hb]
    · rw [if_neg (fun h => hb (this.mp h)), if_neg hb]
  · rw [Fin.sum_univ_castSucc]
    have hl : ¬ (Fin.last q ≤ i.castSucc) := by
      simp [Fin.le_def]
    rw [if_neg hl, add_zero]
    apply Finset.sum_congr rfl
    intro a _
    have : (a.castSucc ≤ i.castSucc) ↔ a ≤ i := Fin.castSucc_le_castSucc_iff
    by_cases ha : a ≤ i
    · rw [if_pos (this.mpr ha), if_pos ha]
    · rw [if_neg (fun h => ha (this.mp h)), if_neg ha]

theorem pair_cancel {M : Type} [AddCommGroup M] {q : Nat} (G : Fin (q + 1) → Fin q → M)
    (hG : ∀ a b : Fin q, a ≤ b → G b.succ a = - G a.castSucc b) : ∑ j, ∑ i, G j i = 0 := by
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun i _ => pair_split G i), Finset.sum_add_distrib]
  have h1 : (∑ i : Fin q, ∑ b : Fin q, if i ≤ b then G b.succ i else 0) =
      ∑ i : Fin q, ∑ b : Fin q, -(if i ≤ b then G i.castSucc b else 0) := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro b _
    by_cases h : i ≤ b
    · rw [if_pos h, if_pos h, hG i b h]
    · rw [if_neg h, if_neg h, neg_zero]
  rw [h1, Finset.sum_comm (f := fun i a => if a ≤ i then G a.castSucc i else 0)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero; intro b _
  exact neg_add_cancel _

theorem rec_c {N : CoverNerve} {F : CechPresheaf N} {p : Nat} (c : (s : N.Simplex p) → (F.sec s).Carrier)
    {x y : N.Simplex p} (h : x = y) :
    @Eq.rec (N.Simplex p) x (fun t _ => (F.sec t).Carrier) (c x) y h = c y := by
  subst h; rfl

theorem T_swap (N : CoverNerve) (F : CechPresheaf N) (p : Nat)
    (c : (s : N.Simplex p) → (F.sec s).Carrier) (s : N.Simplex (p + 2)) (a b : Fin (p + 2)) (hab : a ≤ b) :
    (F.res b.succ s).toFun ((F.res a (N.face b.succ s)).toFun (c (N.face a (N.face b.succ s)))) =
    (F.res a.castSucc s).toFun ((F.res b (N.face a.castSucc s)).toFun (c (N.face b (N.face a.castSucc s)))) := by
  have key := F.res_comp a b hab s (c _)
  rw [rec_c] at key
  exact key

theorem part1 : ∀ (N : CoverNerve) (F : CechPresheaf N) (p : Nat) (c : (CechCochainGrp N F p).Carrier),
      (cechDelta N F (p + 1)).toFun ((cechDelta N F p).toFun c) =
      (CechCochainGrp N F (p + 2)).zero := by
  intro N F p c
  funext s
  show finSum (F.sec s) (p + 3) (fun j => signAct (F.sec s) j.val ((F.res j s).toFun
    (finSum (F.sec (N.face j s)) (p + 2) (fun i => signAct _ i.val ((F.res i (N.face j s)).toFun
      (c (N.face i (N.face j s)))))))) = (F.sec s).zero
  simp only [finSum_eq, hom_sum, hom_signAct]
  simp only [signAct_eq, smul_smul, Finset.smul_sum]
  rw [ab_zero]
  apply pair_cancel (fun (j : Fin (p + 3)) (i : Fin (p + 2)) => ((-1 : ℤ) ^ j.val * (-1 : ℤ) ^ i.val) •
      (F.res j s).toFun ((F.res i (N.face j s)).toFun (c (N.face i (N.face j s)))))
  intro a b hab
  rw [T_swap N F p c s a b hab]
  rw [← neg_smul]
  congr 1
  simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
  ring

end OMA.X259

namespace OMA.X259

theorem mk_eq_iff (A : AbGrp) (S : SubgroupPred A) (x y : A.Carrier) :
    (Quot.mk (QuotientRel A S) x = Quot.mk (QuotientRel A S) y) ↔ S.mem (x - y) := by
  constructor
  · intro h
    have hresp : ∀ z₁ z₂ : A.Carrier, QuotientRel A S z₁ z₂ → S.mem (x - z₁) = S.mem (x - z₂) := by
      intro z₁ z₂ hz
      apply propext
      have hz' : S.mem (z₁ - z₂) := hz
      constructor
      · intro h1
        have := S.mem_add h1 hz'
        have e : A.add (x - z₁) (z₁ - z₂) = x - z₂ := by rw [ab_add]; abel
        rw [e] at this; exact this
      · intro h2
        have := S.mem_add h2 (S.mem_neg hz')
        have e : A.add (x - z₂) (A.neg (z₁ - z₂)) = x - z₁ := by rw [ab_add, ab_neg]; abel
        rw [e] at this; exact this
    have h2 := congrArg (Quot.lift (fun z => S.mem (x - z)) hresp) h
    simp only at h2
    rw [← h2, sub_self]
    exact S.mem_zero
  · intro h
    exact Quot.sound h

theorem mem_zero' (A : AbGrp) (S : SubgroupPred A) : S.mem 0 := S.mem_zero

noncomputable def quotIsoG {G H : AbGrp} (P : SubgroupPred G) (f : AbHom G H)
    (hs : ∀ y, ∃ x, f.toFun x = y) (hk : ∀ x, P.mem x ↔ f.toFun x = 0) :
    AbIso (QuotientAbGrp G P) H where
  toHom := {
    toFun := Quot.lift (fun x => f.toFun x) (fun x y (h : P.mem (x - y)) => by
      have := (hk _).1 h
      rw [hom_sub] at this
      exact sub_eq_zero.mp this)
    map_add := fun a b => by
      induction a using Quot.ind with | _ x =>
      induction b using Quot.ind with | _ y =>
      exact f.map_add x y }
  invHom := {
    toFun := fun y => Quot.mk _ (Classical.choose (hs y))
    map_add := fun a b => by
      show Quot.mk _ _ = Quot.mk _ (G.add _ _)
      apply Quot.sound
      show P.mem (_ - _)
      rw [hk, hom_sub, f.map_add, Classical.choose_spec (hs _), Classical.choose_spec (hs _),
        Classical.choose_spec (hs _)]
      exact sub_self _ }
  left_inv := fun a => by
    induction a using Quot.ind with | _ x =>
    show Quot.mk _ _ = Quot.mk _ x
    apply Quot.sound
    show P.mem (_ - _)
    rw [hk, hom_sub, Classical.choose_spec (hs _)]
    exact sub_self _
  right_inv := fun y => Classical.choose_spec (hs y)

noncomputable def quotIso {G H : AbGrp} (P : SubgroupPred G) (Q : SubgroupPred H) (f : AbHom G H)
    (hs : ∀ y, ∃ x, f.toFun x = y) (hk : ∀ x, P.mem x ↔ Q.mem (f.toFun x)) :
    AbIso (QuotientAbGrp G P) (QuotientAbGrp H Q) :=
  quotIsoG P { toFun := fun x => Quot.mk _ (f.toFun x),
               map_add := fun x y => by
                 show Quot.mk _ _ = Quot.mk _ _
                 rw [f.map_add] }
    (fun y => by
      induction y using Quot.ind with | _ y =>
      obtain ⟨x, hx⟩ := hs y
      exact ⟨x, by show Quot.mk _ _ = _; rw [hx]⟩)
    (fun x => by
      rw [hk]
      show _ ↔ Quot.mk _ _ = Quot.mk _ H.zero
      rw [mk_eq_iff, ab_zero, sub_zero])

def zeroIsoQ {A : AbGrp} (S : SubgroupPred A) (T : SubgroupPred (SubgroupAbGrp A S))
    (hall : ∀ x : A.Carrier, x = A.zero) :
    AbIso (QuotientAbGrp (SubgroupAbGrp A S) T) ZeroAbGrp where
  toHom := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  invHom := ⟨fun _ => Quot.mk _ (SubgroupAbGrp A S).zero, fun _ _ => by
    show Quot.mk _ _ = Quot.mk _ _
    congr 1
    exact Subtype.ext ((hall _).trans (hall _).symm)⟩
  left_inv := fun a => by
    induction a using Quot.ind with | _ x =>
    show Quot.mk _ _ = Quot.mk _ _
    congr 1
    exact Subtype.ext ((hall _).trans (hall _).symm)
  right_inv := fun _ => rfl

def AbIso.symmI {A B : AbGrp} (e : AbIso A B) : AbIso B A :=
  ⟨e.invHom, e.toHom, e.right_inv, e.left_inv⟩

def AbIso.transI {A B C : AbGrp} (e : AbIso A B) (e' : AbIso B C) : AbIso A C where
  toHom := ⟨fun x => e'.toHom.toFun (e.toHom.toFun x), fun x y => by
    rw [e.toHom.map_add, e'.toHom.map_add]⟩
  invHom := ⟨fun x => e.invHom.toFun (e'.invHom.toFun x), fun x y => by
    rw [e'.invHom.map_add, e.invHom.map_add]⟩
  left_inv := fun x => by simp only [e'.left_inv, e.left_inv]
  right_inv := fun x => by simp only [e.right_inv, e'.right_inv]

end OMA.X259

namespace OMA.X259

abbrev CF := constPresheaf circleNerve IntAbGrp

def cv {p : Nat} (c : (CechCochainGrp circleNerve CF p).Carrier) (s : circleNerve.Simplex p) : ℤ := c s

theorem aux2 (x y : ℤ) : Int.add (Int.add 0 x) (Int.neg y) = x - y := by
  show 0 + x + -y = x - y; ring

theorem circ_d0 (b : (CechCochainGrp circleNerve CF 0).Carrier) :
    cv ((cechDelta circleNerve CF 0).toFun b) ⟨0, by decide⟩ = cv b ⟨1, by decide⟩ - cv b ⟨0, by decide⟩ ∧
    cv ((cechDelta circleNerve CF 0).toFun b) ⟨1, by decide⟩ = cv b ⟨2, by decide⟩ - cv b ⟨0, by decide⟩ ∧
    cv ((cechDelta circleNerve CF 0).toFun b) ⟨2, by decide⟩ = cv b ⟨2, by decide⟩ - cv b ⟨1, by decide⟩ :=
  ⟨aux2 _ _, aux2 _ _, aux2 _ _⟩

end OMA.X259

namespace OMA.X259

def intHom {G : AbGrp} (g : G.Carrier → ℤ) (h : ∀ x y, g (G.add x y) = g x + g y) : AbHom G IntAbGrp :=
  ⟨g, h⟩

theorem cv_add {p : Nat} (c d : (CechCochainGrp circleNerve CF p).Carrier) (s) :
    cv ((CechCochainGrp circleNerve CF p).add c d) s = cv c s + cv d s := rfl

theorem cvS_add {p : Nat} {S : SubgroupPred (CechCochainGrp circleNerve CF p)}
    (x y : (SubgroupAbGrp (CechCochainGrp circleNerve CF p) S).Carrier) (s) :
    cv ((SubgroupAbGrp (CechCochainGrp circleNerve CF p) S).add x y).val s = cv x.val s + cv y.val s := rfl

theorem cv_zero {p : Nat} (s) : cv ((CechCochainGrp circleNerve CF p).zero) s = 0 := rfl

theorem circ_ext1 (c d : (CechCochainGrp circleNerve CF 1).Carrier)
    (h0 : cv c ⟨0, by decide⟩ = cv d ⟨0, by decide⟩) (h1 : cv c ⟨1, by decide⟩ = cv d ⟨1, by decide⟩)
    (h2 : cv c ⟨2, by decide⟩ = cv d ⟨2, by decide⟩) : c = d := by
  funext s
  match s with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

theorem circ_ext0 (c d : (CechCochainGrp circleNerve CF 0).Carrier)
    (h0 : cv c ⟨0, by decide⟩ = cv d ⟨0, by decide⟩) (h1 : cv c ⟨1, by decide⟩ = cv d ⟨1, by decide⟩)
    (h2 : cv c ⟨2, by decide⟩ = cv d ⟨2, by decide⟩) : c = d := by
  funext s
  match s with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

def circVert (a0 a1 a2 : ℤ) : (CechCochainGrp circleNerve CF 0).Carrier :=
  fun s => match s with
    | ⟨0, _⟩ => a0
    | ⟨1, _⟩ => a1
    | _ => a2

def circEdge (a0 a1 a2 : ℤ) : (CechCochainGrp circleNerve CF 1).Carrier :=
  fun s => match s with
    | ⟨0, _⟩ => a0
    | ⟨1, _⟩ => a1
    | _ => a2

theorem cV0 (a b c : ℤ) : cv (circVert a b c) ⟨0, by decide⟩ = a := rfl
theorem cV1 (a b c : ℤ) : cv (circVert a b c) ⟨1, by decide⟩ = b := rfl
theorem cV2 (a b c : ℤ) : cv (circVert a b c) ⟨2, by decide⟩ = c := rfl

theorem aux6 (a b c d e f : ℤ) : (a + d) - (b + e) + (c + f) = Int.add (a - b + c) (d - e + f) := by
  show _ = (a - b + c) + (d - e + f); ring

theorem circ_H1 : Nonempty (AbIso (CechCohomGrp circleNerve CF 1) IntAbGrp) := by
  refine ⟨quotIsoG (cechCoboundarySubgroup circleNerve CF 1)
    (intHom (fun z => cv z.val ⟨0, by decide⟩ - cv z.val ⟨1, by decide⟩ + cv z.val ⟨2, by decide⟩)
      (fun x y => aux6 _ _ _ _ _ _)) ?_ ?_⟩
  · intro (n : ℤ)
    refine ⟨⟨circEdge n 0 0, funext fun s => Empty.elim s⟩, ?_⟩
    show n - 0 + 0 = n
    ring
  · intro z
    constructor
    · rintro ⟨b, hb⟩
      show cv z.val _ - cv z.val _ + cv z.val _ = 0
      rw [← hb]
      obtain ⟨h0, h1, h2⟩ := circ_d0 b
      rw [h0, h1, h2]; ring
    · intro hz
      have hz' : cv z.val ⟨0, by decide⟩ - cv z.val ⟨1, by decide⟩ + cv z.val ⟨2, by decide⟩ = 0 := hz
      refine ⟨circVert 0 (cv z.val ⟨0, by decide⟩) (cv z.val ⟨1, by decide⟩), ?_⟩
      obtain ⟨h0, h1, h2⟩ := circ_d0 (circVert 0 (cv z.val ⟨0, by decide⟩) (cv z.val ⟨1, by decide⟩))
      apply circ_ext1
      · rw [h0, cV0, cV1]; ring
      · rw [h1, cV0, cV2]; ring
      · rw [h2, cV1, cV2]; show _ = cv z.val _; linarith

theorem circ_H0 : Nonempty (AbIso (CechCohomGrp circleNerve CF 0) IntAbGrp) := by
  refine ⟨quotIsoG (cechCoboundarySubgroup circleNerve CF 0)
    (intHom (fun z => cv z.val ⟨0, by decide⟩) (fun x y => rfl)) ?_ ?_⟩
  · intro (n : ℤ)
    refine ⟨⟨circVert n n n, ?_⟩, rfl⟩
    obtain ⟨h0, h1, h2⟩ := circ_d0 (circVert n n n)
    apply circ_ext1
    · rw [h0, cV0, cV1]; exact sub_self n
    · rw [h1, cV0, cV2]; exact sub_self n
    · rw [h2, cV1, cV2]; exact sub_self n
  · intro z
    have hc := z.property
    have hc' : (cechDelta circleNerve CF 0).toFun z.val = (CechCochainGrp circleNerve CF 1).zero := hc
    obtain ⟨h0, h1, h2⟩ := circ_d0 z.val
    have e0 : cv ((cechDelta circleNerve CF 0).toFun z.val) ⟨0, by decide⟩ = 0 := by rw [hc']; rfl
    have e1 : cv ((cechDelta circleNerve CF 0).toFun z.val) ⟨1, by decide⟩ = 0 := by rw [hc']; rfl
    rw [h0] at e0; rw [h1] at e1
    constructor
    · intro h
      have h' : z.val = (CechCochainGrp circleNerve CF 0).zero := h
      show cv z.val _ = 0
      rw [h']; rfl
    · intro h
      have h' : cv z.val ⟨0, by decide⟩ = 0 := h
      show z.val = (CechCochainGrp circleNerve CF 0).zero
      apply circ_ext0
      · rw [h']; rfl
      · show _ = (0 : ℤ); linarith
      · show _ = (0 : ℤ); linarith

theorem circ_H2 : Nonempty (AbIso (CechCohomGrp circleNerve CF 2) ZeroAbGrp) :=
  ⟨zeroIsoQ _ _ (fun x => funext fun s => Empty.elim s)⟩

end OMA.X259

namespace OMA.X259

abbrev SF := constPresheaf sphereNerve IntAbGrp

def sv {p : Nat} (c : (CechCochainGrp sphereNerve SF p).Carrier) (s : sphereNerve.Simplex p) : ℤ := c s

theorem aux3 (x y z : ℤ) : Int.add (Int.add (Int.add 0 x) (Int.neg y)) z = x - y + z := by
  show 0 + x + -y + z = x - y + z; ring

theorem sph_d0 (b : (CechCochainGrp sphereNerve SF 0).Carrier) :
    sv ((cechDelta sphereNerve SF 0).toFun b) ⟨0, by decide⟩ = sv b ⟨1, by decide⟩ - sv b ⟨0, by decide⟩ ∧
    sv ((cechDelta sphereNerve SF 0).toFun b) ⟨1, by decide⟩ = sv b ⟨2, by decide⟩ - sv b ⟨0, by decide⟩ ∧
    sv ((cechDelta sphereNerve SF 0).toFun b) ⟨2, by decide⟩ = sv b ⟨3, by decide⟩ - sv b ⟨0, by decide⟩ ∧
    sv ((cechDelta sphereNerve SF 0).toFun b) ⟨3, by decide⟩ = sv b ⟨2, by decide⟩ - sv b ⟨1, by decide⟩ ∧
    sv ((cechDelta sphereNerve SF 0).toFun b) ⟨4, by decide⟩ = sv b ⟨3, by decide⟩ - sv b ⟨1, by decide⟩ ∧
    sv ((cechDelta sphereNerve SF 0).toFun b) ⟨5, by decide⟩ = sv b ⟨3, by decide⟩ - sv b ⟨2, by decide⟩ :=
  ⟨aux2 _ _, aux2 _ _, aux2 _ _, aux2 _ _, aux2 _ _, aux2 _ _⟩

theorem sph_d1 (a : (CechCochainGrp sphereNerve SF 1).Carrier) :
    sv ((cechDelta sphereNerve SF 1).toFun a) ⟨0, by decide⟩ =
      sv a ⟨3, by decide⟩ - sv a ⟨1, by decide⟩ + sv a ⟨0, by decide⟩ ∧
    sv ((cechDelta sphereNerve SF 1).toFun a) ⟨1, by decide⟩ =
      sv a ⟨4, by decide⟩ - sv a ⟨2, by decide⟩ + sv a ⟨0, by decide⟩ ∧
    sv ((cechDelta sphereNerve SF 1).toFun a) ⟨2, by decide⟩ =
      sv a ⟨5, by decide⟩ - sv a ⟨2, by decide⟩ + sv a ⟨1, by decide⟩ ∧
    sv ((cechDelta sphereNerve SF 1).toFun a) ⟨3, by decide⟩ =
      sv a ⟨5, by decide⟩ - sv a ⟨4, by decide⟩ + sv a ⟨3, by decide⟩ :=
  ⟨aux3 _ _ _, aux3 _ _ _, aux3 _ _ _, aux3 _ _ _⟩

def sphVert (a0 a1 a2 a3 : ℤ) : (CechCochainGrp sphereNerve SF 0).Carrier :=
  fun s => match s with
    | ⟨0, _⟩ => a0
    | ⟨1, _⟩ => a1
    | ⟨2, _⟩ => a2
    | _ => a3

def sphEdge (a0 a1 a2 a3 a4 a5 : ℤ) : (CechCochainGrp sphereNerve SF 1).Carrier :=
  fun s => match s with
    | ⟨0, _⟩ => a0
    | ⟨1, _⟩ => a1
    | ⟨2, _⟩ => a2
    | ⟨3, _⟩ => a3
    | ⟨4, _⟩ => a4
    | _ => a5

def sphTri (a0 a1 a2 a3 : ℤ) : (CechCochainGrp sphereNerve SF 2).Carrier :=
  fun s => match s with
    | ⟨0, _⟩ => a0
    | ⟨1, _⟩ => a1
    | ⟨2, _⟩ => a2
    | _ => a3

theorem sph_ext0 (c d : (CechCochainGrp sphereNerve SF 0).Carrier)
    (h0 : sv c ⟨0, by decide⟩ = sv d ⟨0, by decide⟩) (h1 : sv c ⟨1, by decide⟩ = sv d ⟨1, by decide⟩)
    (h2 : sv c ⟨2, by decide⟩ = sv d ⟨2, by decide⟩) (h3 : sv c ⟨3, by decide⟩ = sv d ⟨3, by decide⟩) :
    c = d := by
  funext s
  match s with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

theorem sph_ext1 (c d : (CechCochainGrp sphereNerve SF 1).Carrier)
    (h0 : sv c ⟨0, by decide⟩ = sv d ⟨0, by decide⟩) (h1 : sv c ⟨1, by decide⟩ = sv d ⟨1, by decide⟩)
    (h2 : sv c ⟨2, by decide⟩ = sv d ⟨2, by decide⟩) (h3 : sv c ⟨3, by decide⟩ = sv d ⟨3, by decide⟩)
    (h4 : sv c ⟨4, by decide⟩ = sv d ⟨4, by decide⟩) (h5 : sv c ⟨5, by decide⟩ = sv d ⟨5, by decide⟩) :
    c = d := by
  funext s
  match s with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4
  | ⟨5, _⟩ => exact h5

theorem sph_ext2 (c d : (CechCochainGrp sphereNerve SF 2).Carrier)
    (h0 : sv c ⟨0, by decide⟩ = sv d ⟨0, by decide⟩) (h1 : sv c ⟨1, by decide⟩ = sv d ⟨1, by decide⟩)
    (h2 : sv c ⟨2, by decide⟩ = sv d ⟨2, by decide⟩) (h3 : sv c ⟨3, by decide⟩ = sv d ⟨3, by decide⟩) :
    c = d := by
  funext s
  match s with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

theorem aux8 (a b c d e f g h : ℤ) :
    (a + e) - (b + f) + (c + g) - (d + h) = Int.add (a - b + c - d) (e - f + g - h) := by
  show _ = (a - b + c - d) + (e - f + g - h); ring

theorem sph_H2 : Nonempty (AbIso (CechCohomGrp sphereNerve SF 2) IntAbGrp) := by
  refine ⟨quotIsoG (cechCoboundarySubgroup sphereNerve SF 2)
    (intHom (fun z => sv z.val ⟨0, by decide⟩ - sv z.val ⟨1, by decide⟩ + sv z.val ⟨2, by decide⟩
        - sv z.val ⟨3, by decide⟩)
      (fun x y => aux8 _ _ _ _ _ _ _ _)) ?_ ?_⟩
  · intro (n : ℤ)
    refine ⟨⟨sphTri n 0 0 0, funext fun s => Empty.elim s⟩, ?_⟩
    show n - 0 + 0 - 0 = n
    ring
  · intro z
    constructor
    · rintro ⟨b, hb⟩
      show sv z.val _ - sv z.val _ + sv z.val _ - sv z.val _ = 0
      rw [← hb]
      obtain ⟨h0, h1, h2, h3⟩ := sph_d1 b
      rw [h0, h1, h2, h3]; ring
    · intro hz
      have hz' : sv z.val ⟨0, by decide⟩ - sv z.val ⟨1, by decide⟩ + sv z.val ⟨2, by decide⟩
          - sv z.val ⟨3, by decide⟩ = 0 := hz
      refine ⟨sphEdge 0 0 0 (sv z.val ⟨0, by decide⟩) (sv z.val ⟨1, by decide⟩) (sv z.val ⟨2, by decide⟩), ?_⟩
      obtain ⟨h0, h1, h2, h3⟩ := sph_d1
        (sphEdge 0 0 0 (sv z.val ⟨0, by decide⟩) (sv z.val ⟨1, by decide⟩) (sv z.val ⟨2, by decide⟩))
      apply sph_ext2
      · rw [h0]; show sv z.val ⟨0, by decide⟩ - (0 : ℤ) + 0 = sv z.val ⟨0, by decide⟩; ring
      · rw [h1]; show sv z.val ⟨1, by decide⟩ - (0 : ℤ) + 0 = sv z.val ⟨1, by decide⟩; ring
      · rw [h2]; show sv z.val ⟨2, by decide⟩ - (0 : ℤ) + 0 = sv z.val ⟨2, by decide⟩; ring
      · rw [h3]; show sv z.val ⟨2, by decide⟩ - sv z.val ⟨1, by decide⟩ + sv z.val ⟨0, by decide⟩ = sv z.val ⟨3, by decide⟩; linarith

theorem sph_H1 : Nonempty (AbIso (CechCohomGrp sphereNerve SF 1) ZeroAbGrp) := by
  refine ⟨quotIsoG (cechCoboundarySubgroup sphereNerve SF 1) ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
    (fun _ => ⟨(SubgroupAbGrp _ _).zero, rfl⟩) ?_⟩
  intro z
  constructor
  · intro _; rfl
  · intro _
    have hc' : (cechDelta sphereNerve SF 1).toFun z.val = (CechCochainGrp sphereNerve SF 2).zero := z.property
    obtain ⟨t0, t1, t2, t3⟩ := sph_d1 z.val
    have e0 : sv ((cechDelta sphereNerve SF 1).toFun z.val) ⟨0, by decide⟩ = 0 := by rw [hc']; rfl
    have e1 : sv ((cechDelta sphereNerve SF 1).toFun z.val) ⟨1, by decide⟩ = 0 := by rw [hc']; rfl
    have e2 : sv ((cechDelta sphereNerve SF 1).toFun z.val) ⟨2, by decide⟩ = 0 := by rw [hc']; rfl
    rw [t0] at e0; rw [t1] at e1; rw [t2] at e2
    refine ⟨sphVert 0 (sv z.val ⟨0, by decide⟩) (sv z.val ⟨1, by decide⟩) (sv z.val ⟨2, by decide⟩), ?_⟩
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := sph_d0
      (sphVert 0 (sv z.val ⟨0, by decide⟩) (sv z.val ⟨1, by decide⟩) (sv z.val ⟨2, by decide⟩))
    apply sph_ext1
    · rw [h0]; show sv z.val ⟨0, by decide⟩ - (0 : ℤ) = sv z.val ⟨0, by decide⟩; ring
    · rw [h1]; show sv z.val ⟨1, by decide⟩ - (0 : ℤ) = sv z.val ⟨1, by decide⟩; ring
    · rw [h2]; show sv z.val ⟨2, by decide⟩ - (0 : ℤ) = sv z.val ⟨2, by decide⟩; ring
    · rw [h3]; show sv z.val ⟨1, by decide⟩ - sv z.val ⟨0, by decide⟩ = sv z.val ⟨3, by decide⟩; linarith
    · rw [h4]; show sv z.val ⟨2, by decide⟩ - sv z.val ⟨0, by decide⟩ = sv z.val ⟨4, by decide⟩; linarith
    · rw [h5]; show sv z.val ⟨2, by decide⟩ - sv z.val ⟨1, by decide⟩ = sv z.val ⟨5, by decide⟩; linarith

theorem sph_H0 : Nonempty (AbIso (CechCohomGrp sphereNerve SF 0) IntAbGrp) := by
  refine ⟨quotIsoG (cechCoboundarySubgroup sphereNerve SF 0)
    (intHom (fun z => sv z.val ⟨0, by decide⟩) (fun x y => rfl)) ?_ ?_⟩
  · intro (n : ℤ)
    refine ⟨⟨sphVert n n n n, ?_⟩, rfl⟩
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := sph_d0 (sphVert n n n n)
    apply sph_ext1
    · rw [h0]; exact sub_self n
    · rw [h1]; exact sub_self n
    · rw [h2]; exact sub_self n
    · rw [h3]; exact sub_self n
    · rw [h4]; exact sub_self n
    · rw [h5]; exact sub_self n
  · intro z
    have hc' : (cechDelta sphereNerve SF 0).toFun z.val = (CechCochainGrp sphereNerve SF 1).zero := z.property
    obtain ⟨h0, h1, h2, -, -, -⟩ := sph_d0 z.val
    have e0 : sv ((cechDelta sphereNerve SF 0).toFun z.val) ⟨0, by decide⟩ = 0 := by rw [hc']; rfl
    have e1 : sv ((cechDelta sphereNerve SF 0).toFun z.val) ⟨1, by decide⟩ = 0 := by rw [hc']; rfl
    have e2 : sv ((cechDelta sphereNerve SF 0).toFun z.val) ⟨2, by decide⟩ = 0 := by rw [hc']; rfl
    rw [h0] at e0; rw [h1] at e1; rw [h2] at e2
    constructor
    · intro h
      have h' : z.val = (CechCochainGrp sphereNerve SF 0).zero := h
      show sv z.val _ = 0
      rw [h']; rfl
    · intro h
      have h' : sv z.val ⟨0, by decide⟩ = 0 := h
      show z.val = (CechCochainGrp sphereNerve SF 0).zero
      apply sph_ext0
      · rw [h']; rfl
      · show _ = (0 : ℤ); linarith
      · show _ = (0 : ℤ); linarith
      · show _ = (0 : ℤ); linarith

end OMA.X259

namespace OMA.X259

def castC {A B : AbGrp} (e : A = B) (x : A.Carrier) : B.Carrier := cast (congrArg AbGrp.Carrier e) x

theorem castC_add {A B : AbGrp} (e : A = B) (x y : A.Carrier) :
    castC e (x + y) = castC e x + castC e y := by subst e; rfl
theorem castC_zero {A B : AbGrp} (e : A = B) : castC e 0 = 0 := by subst e; rfl
theorem castC_castC {A B C : AbGrp} (e : A = B) (e' : B = C) (x : A.Carrier) :
    castC e' (castC e x) = castC (e.trans e') x := by subst e; subst e'; rfl
theorem castC_rfl {A : AbGrp} (e : A = A) (x : A.Carrier) : castC e x = x := rfl
theorem castC_inj {A B : AbGrp} (e : A = B) (x y : A.Carrier) (h : castC e x = castC e y) : x = y := by
  subst e; exact h
theorem castC_signAct {A B : AbGrp} (e : A = B) (k : Nat) (x : A.Carrier) :
    castC e (signAct A k x) = signAct B k (castC e x) := by subst e; rfl
theorem zero_sub {A : AbGrp} (e : A = ZeroAbGrp) (x y : A.Carrier) : x = y := by
  subst e; rfl

theorem signAct_add (A : AbGrp) (k : Nat) (x y : A.Carrier) :
    signAct A k (x + y) = signAct A k x + signAct A k y := by
  rw [signAct_eq, signAct_eq, signAct_eq, smul_add]

def Xt (N : CoverNerve) (F : CechPresheaf N) (n p q : Nat) : AbGrp :=
  if q = n then CechCochainGrp N F p else ZeroAbGrp

def zeroH (A B : AbGrp) : AbHom A B := ⟨fun _ => B.zero, fun _ _ => (B.zero_add B.zero).symm⟩

section
variable (N : CoverNerve) (F : CechPresheaf N)

theorem Xt_pos {n p q : Nat} (h : q = n) : Xt N F n p q = CechCochainGrp N F p := if_pos h
theorem Xt_neg {n p q : Nat} (h : ¬ q = n) : Xt N F n p q = ZeroAbGrp := if_neg h

def dCH (n p q : Nat) : AbHom (Xt N F n p q) (Xt N F n (p + 1) q) :=
  if h : q = n then
    { toFun := fun x => castC (Xt_pos N F h).symm ((cechDelta N F p).toFun (castC (Xt_pos N F h) x)),
      map_add := fun x y => by
        simp only [ab_add, castC_add, hom_add] }
  else zeroH _ _

theorem dCH_pos {n p q : Nat} (h : q = n) (x : (Xt N F n p q).Carrier) :
    (dCH N F n p q).toFun x = castC (Xt_pos N F h).symm ((cechDelta N F p).toFun (castC (Xt_pos N F h) x)) := by
  unfold dCH; rw [dif_pos h]

theorem dCH_neg {n p q : Nat} (h : ¬ q = n) (x : (Xt N F n p q).Carrier) :
    (dCH N F n p q).toFun x = 0 := by
  unfold dCH; rw [dif_neg h]; rfl

theorem dCH_sq (n p q : Nat) (x : (Xt N F n p q).Carrier) :
    (dCH N F n (p + 1) q).toFun ((dCH N F n p q).toFun x) = (Xt N F n (p + 2) q).zero := by
  by_cases h : q = n
  · rw [dCH_pos N F h, dCH_pos N F h, castC_castC, castC_rfl, part1]; exact castC_zero _
  · rw [dCH_neg N F h]; rfl

abbrev Xc (n : Nat) : CosimpChainComplex where
  term := Xt N F n
  dInt _ _ := zeroH _ _
  dCosimp := dCH N F n
  dInt_sq _ _ _ := rfl
  dCosimp_sq p q x := dCH_sq N F n p q x
  d_comm p q x := hom_zero' _

theorem recT {n p a b : Nat} (h : a = b) (y : ((Xc N F n).term p a).Carrier) :
    @Eq.rec Nat a (fun x _ => ((Xc N F n).term p x).Carrier) y b h = castC (congrArg (Xt N F n p) h) y := by
  subst h; rfl

theorem recG {P : Nat → AbGrp} {a b : Nat} (h : a = b) (y : (P a).Carrier) :
    @Eq.rec Nat a (fun x _ => (P x).Carrier) y b h = castC (congrArg P h) y := by
  subst h; rfl

theorem recA {A B : AbGrp} (h : A = B) (y : A.Carrier) :
    @Eq.rec AbGrp A (fun G _ => G.Carrier) y B h = castC h y := by
  subst h; rfl

theorem tdf_succ (n k m : Nat) (x : (totalDegGrp (Xc N F n) (k + 1)).Carrier) :
    totalDiffFun (Xc N F n) k x (m + 1) =
      signAct (Xt N F n (m + 1) (k + (m + 1))) (k + 1 + m)
        ((dCH N F n m (k + (m + 1))).toFun (castC (congrArg (Xt N F n m) (Nat.add_right_comm k 1 m)) (x m))) := by
  dsimp only [totalDiffFun]
  rw [recT, recT]
  exact AbGrp.zero_add _ _

theorem tdf_zero (n k : Nat) (x : (totalDegGrp (Xc N F n) (k + 1)).Carrier) :
    totalDiffFun (Xc N F n) k x 0 = 0 := rfl

def proj {n i j : Nat} (h : i + j = n) (x : (totalDegGrp (Xc N F n) i).Carrier) :
    (CechCochainGrp N F j).Carrier :=
  castC (Xt_pos N F (n := n) (p := j) h) (x j)

theorem proj_add {n i j : Nat} (h : i + j = n) (x y : (totalDegGrp (Xc N F n) i).Carrier) :
    proj N F h (x + y) = proj N F h x + proj N F h y := castC_add _ _ _

theorem proj_zero {n i j : Nat} (h : i + j = n) : proj N F h (0 : (totalDegGrp (Xc N F n) i).Carrier) = 0 :=
  castC_zero _

theorem proj_surj {n i j : Nat} (h : i + j = n) (c : (CechCochainGrp N F j).Carrier) :
    ∃ x : (totalDegGrp (Xc N F n) i).Carrier, proj N F h x = c := by
  refine ⟨fun p => if hp : p = j then castC (B := Xt N F n p (i + p)) (by subst hp; exact (Xt_pos N F h).symm) c
    else (Xt N F n p (i + p)).zero, ?_⟩
  unfold proj
  beta_reduce
  rw [dif_pos rfl, castC_castC, castC_rfl]

theorem proj_ext {n i j : Nat} (h : i + j = n) (x y : (totalDegGrp (Xc N F n) i).Carrier)
    (hxy : proj N F h x = proj N F h y) : x = y := by
  funext p
  by_cases hp : p = j
  · subst hp
    exact castC_inj _ _ _ hxy
  · have : ¬ (i + p = n) := by omega
    exact zero_sub (Xt_neg N F this) _ _

theorem vanish {n i : Nat} (hv : ∀ p, ¬ (i + p = n)) (x y : (totalDegGrp (Xc N F n) i).Carrier) : x = y := by
  funext p
  exact zero_sub (Xt_neg N F (hv p)) _ _

theorem KR {n k j : Nat} (h : k + (j + 1) = n) (h' : k + 1 + j = n) (x : (totalDegGrp (Xc N F n) (k + 1)).Carrier) :
    proj N F h (totalDiffFun (Xc N F n) k x) =
      signAct (CechCochainGrp N F (j + 1)) (k + 1 + j) ((cechDelta N F j).toFun (proj N F h' x)) := by
  unfold proj
  rw [tdf_succ, castC_signAct, dCH_pos N F h, castC_castC, castC_rfl, castC_castC]

theorem KR0 {n k : Nat} (h : k + 0 = n) (x : (totalDegGrp (Xc N F n) (k + 1)).Carrier) :
    proj N F h (totalDiffFun (Xc N F n) k x) = 0 := by
  unfold proj
  rw [tdf_zero, castC_zero]

end

end OMA.X259

namespace OMA.X259

section
variable (N : CoverNerve) (F : CechPresheaf N)

theorem cyc_iff {n k j : Nat} (h' : k + 1 + j = n) (x : (totalDegGrp (Xc N F n) (k + 1)).Carrier) :
    totalDiffFun (Xc N F n) k x = (totalDegGrp (Xc N F n) k).zero ↔
      (cechDelta N F j).toFun (proj N F h' x) = (CechCochainGrp N F (j + 1)).zero := by
  have h : k + (j + 1) = n := by omega
  constructor
  · intro hx
    have := KR N F h h' x
    rw [hx] at this
    have h0 : proj N F h (totalDegGrp (Xc N F n) k).zero = 0 := proj_zero N F h
    rw [h0] at this
    exact ((signAct_eq_zero _ _ _).1 this.symm)
  · intro hx
    apply proj_ext N F h
    rw [KR N F h h' x]
    have h0 : proj N F h (totalDegGrp (Xc N F n) k).zero = 0 := proj_zero N F h
    rw [h0, hx]
    exact signAct_zero _ _

theorem bdry_iff {n i j : Nat} (h : i + j = n) (y : (totalDegGrp (Xc N F n) i).Carrier)
    (hy : (cechCocycleSubgroup N F j).mem (proj N F h y)) :
    (∃ w : (totalDegGrp (Xc N F n) (i + 1)).Carrier, totalDiffFun (Xc N F n) i w = y) ↔
      (cechCoboundarySubgroup N F j).mem ⟨proj N F h y, hy⟩ := by
  cases j with
  | zero =>
    show _ ↔ proj N F h y = (CechCochainGrp N F 0).zero
    constructor
    · rintro ⟨w, hw⟩
      rw [← hw]
      exact KR0 N F h w
    · intro hz
      refine ⟨0, ?_⟩
      apply proj_ext N F h
      rw [KR0 N F h, hz]; rfl
  | succ m =>
    show _ ↔ ∃ b, (cechDelta N F m).toFun b = proj N F h y
    have h'' : i + 1 + m = n := by omega
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨signAct _ (i + 1 + m) (proj N F h'' w), ?_⟩
      rw [← hw, KR N F h h'' w, hom_signAct]
    · rintro ⟨b, hb⟩
      obtain ⟨w, hw⟩ := proj_surj N F h'' (signAct _ (i + 1 + m) b)
      refine ⟨w, ?_⟩
      apply proj_ext N F h
      rw [KR N F h h'' w, hw, hom_signAct, signAct_signAct, hb]

theorem tz_iff {n : Nat} (x : (totalDegGrp (Xc N F n) 0).Carrier) :
    (totalZeroSubgroup (Xc N F n)).mem x ↔
      (cechDelta N F n).toFun (proj N F (Nat.zero_add n) x) = (CechCochainGrp N F (n + 1)).zero := by
  constructor
  · intro hx
    have h1 := hx n
    simp only [recA] at h1
    have h2 := congrArg (castC (Xt_pos N F (n := n) (p := n + 1) (q := n) rfl)) h1
    have h3 : (Xt N F n (n + 1) n).add ((zeroH _ _).toFun (castC (congrArg (Xt N F n (n + 1)) (Nat.zero_add (n + 1))) (x (n + 1))))
        (signAct (Xt N F n (n + 1) n) n ((dCH N F n n n).toFun (castC (congrArg (Xt N F n n) (Nat.zero_add n)) (x n)))) =
        signAct (Xt N F n (n + 1) n) n ((dCH N F n n n).toFun (castC (congrArg (Xt N F n n) (Nat.zero_add n)) (x n))) :=
      AbGrp.zero_add _ _
    rw [h3, castC_signAct, dCH_pos N F rfl, castC_castC, castC_rfl, castC_castC] at h2
    have h4 := (signAct_eq_zero _ _ _).1 (h2.trans (castC_zero _))
    exact h4
  · intro hx m
    simp only [recA]
    show (Xt N F n (m + 1) m).add (Xt N F n (m + 1) m).zero _ = _
    rw [AbGrp.zero_add]
    by_cases hm : m = n
    · subst hm
      rw [dCH_pos N F rfl, castC_castC]
      have : (cechDelta N F m).toFun (castC ((congrArg (Xt N F m m) (Nat.zero_add m)).trans (Xt_pos N F rfl)) (x m)) =
          (CechCochainGrp N F (m + 1)).zero := hx
      rw [this]
      exact (congrArg _ (castC_zero _)).trans (signAct_zero _ _)
    · rw [dCH_neg N F hm]
      exact signAct_zero _ _

theorem tdf_add (n k : Nat) (x y : (totalDegGrp (Xc N F n) (k + 1)).Carrier) :
    totalDiffFun (Xc N F n) k (x + y) = totalDiffFun (Xc N F n) k x + totalDiffFun (Xc N F n) k y := by
  funext p
  cases p with
  | zero => exact ((Xt N F n 0 k).zero_add _).symm
  | succ m =>
    show _ = totalDiffFun (Xc N F n) k x (m + 1) + totalDiffFun (Xc N F n) k y (m + 1)
    rw [tdf_succ, tdf_succ, tdf_succ]
    have : (x + y) m = x m + y m := rfl
    rw [this, castC_add, hom_add, signAct_add]

theorem tdf_mem (n : Nat) (x : (totalDegGrp (Xc N F n) 1).Carrier) :
    (totalZeroSubgroup (Xc N F n)).mem (totalDiffFun (Xc N F n) 0 x) := by
  apply (tz_iff N F _).2
  cases n with
  | zero =>
    rw [KR0 N F (Nat.zero_add 0) x]
    exact hom_zero _
  | succ m =>
    rw [KR N F (Nat.zero_add (m + 1)) (by omega) x, hom_signAct, part1]
    exact signAct_zero _ _

theorem DD (n k : Nat) (x : (totalDegGrp (Xc N F n) (k + 2)).Carrier) :
    totalDiffFun (Xc N F n) k (totalDiffFun (Xc N F n) (k + 1) x) = (totalDegGrp (Xc N F n) k).zero := by
  by_cases hk : k ≤ n
  · obtain ⟨j, hj⟩ : ∃ j, k + j = n := ⟨n - k, by omega⟩
    apply proj_ext N F hj
    have h0 : proj N F hj (totalDegGrp (Xc N F n) k).zero = 0 := proj_zero N F hj
    rw [h0]
    cases j with
    | zero => exact KR0 N F hj _
    | succ m =>
      rw [KR N F hj (by omega) (totalDiffFun (Xc N F n) (k + 1) x)]
      cases m with
      | zero =>
        rw [KR0 N F (by omega) x, hom_zero]
        exact signAct_zero _ _
      | succ m' =>
        rw [KR N F (by omega) (by omega) x, hom_signAct, part1, signAct_zero', signAct_zero']
        rfl
  · exact vanish N F (fun p => by omega) _ _

def TotC (n : Nat) : ChainComplex where
  deg k := totalConnDegGrp (Xc N F n) k
  d k := match k with
    | 0 => { toFun := fun x => ⟨totalDiffFun (Xc N F n) 0 x, tdf_mem N F n x⟩,
             map_add := fun x y => Subtype.ext (tdf_add N F n 0 x y) }
    | k + 1 => { toFun := fun x => totalDiffFun (Xc N F n) (k + 1) x,
                 map_add := fun x y => tdf_add N F n (k + 1) x y }
  d_sq k x := by
    cases k with
    | zero => exact Subtype.ext (DD N F n 0 x)
    | succ k => exact DD N F n (k + 1) x

end

end OMA.X259

namespace OMA.X259

section
variable (N : CoverNerve) (F : CechPresheaf N)

noncomputable def homIso {A : AbGrp} (S : SubgroupPred A) (T : SubgroupPred (SubgroupAbGrp A S)) {j : Nat}
    (φ : AbHom A (CechCochainGrp N F j))
    (hcyc : ∀ x, S.mem x → (cechCocycleSubgroup N F j).mem (φ.toFun x))
    (hsurj : ∀ c, (cechCocycleSubgroup N F j).mem c → ∃ x, S.mem x ∧ φ.toFun x = c)
    (hbd : ∀ z : (SubgroupAbGrp A S).Carrier,
      T.mem z ↔ (cechCoboundarySubgroup N F j).mem ⟨φ.toFun z.val, hcyc z.val z.property⟩) :
    AbIso (QuotientAbGrp (SubgroupAbGrp A S) T) (CechCohomGrp N F j) :=
  quotIso T (cechCoboundarySubgroup N F j)
    ⟨fun z => ⟨φ.toFun z.val, hcyc z.val z.property⟩, fun x y => Subtype.ext (φ.map_add x.val y.val)⟩
    (fun y => by
      obtain ⟨x, hx, hxy⟩ := hsurj y.val y.property
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩)
    hbd

theorem dk_iff (n k : Nat) (x : ((TotC N F n).deg (k + 1)).Carrier) :
    (cycleSubgroup (TotC N F n) (k + 1)).mem x ↔
      totalDiffFun (Xc N F n) k x = (totalDegGrp (Xc N F n) k).zero := by
  cases k with
  | zero =>
    constructor
    · intro h; exact congrArg Subtype.val h
    · intro h; exact Subtype.ext h
  | succ k => exact Iff.rfl

theorem ldk_iff (n k : Nat) (x : ((loopComplex (TotC N F n)).deg (k + 1)).Carrier) :
    (cycleSubgroup (loopComplex (TotC N F n)) (k + 1)).mem x ↔
      totalDiffFun (Xc N F n) (k + 1) x = (totalDegGrp (Xc N F n) (k + 1)).zero := by
  cases k with
  | zero =>
    constructor
    · intro h; exact congrArg Subtype.val h
    · intro h; exact Subtype.ext h
  | succ k => exact Iff.rfl

noncomputable def isoA (n : Nat) : AbIso (HomologyGrp (TotC N F n) 0) (CechCohomGrp N F n) :=
  homIso N F (A := (TotC N F n).deg 0) (cycleSubgroup (TotC N F n) 0) (boundarySubgroup (TotC N F n) 0)
    ⟨fun z => proj N F (Nat.zero_add n) (Subtype.val z), fun x y => proj_add N F _ (Subtype.val x) (Subtype.val y)⟩
    (fun z _ => (tz_iff N F (Subtype.val z)).1 z.property)
    (fun c hc => by
      obtain ⟨x, hx⟩ := proj_surj N F (Nat.zero_add n) c
      refine ⟨⟨x, (tz_iff N F x).2 (by rw [hx]; exact hc)⟩, trivial, hx⟩)
    (fun z => by
      have := bdry_iff N F (Nat.zero_add n) (Subtype.val (Subtype.val z))
        ((tz_iff N F (Subtype.val (Subtype.val z))).1 (Subtype.val z).property)
      rw [← this]
      constructor
      · rintro ⟨w, hw⟩; exact ⟨w, congrArg Subtype.val hw⟩
      · rintro ⟨w, hw⟩; exact ⟨w, Subtype.ext hw⟩)

noncomputable def isoB {n k j : Nat} (h : k + 1 + j = n) :
    AbIso (HomologyGrp (TotC N F n) (k + 1)) (CechCohomGrp N F j) :=
  homIso N F (A := (TotC N F n).deg (k + 1)) (cycleSubgroup _ (k + 1)) (boundarySubgroup _ (k + 1))
    ⟨proj N F h, proj_add N F h⟩
    (fun x hx => (cyc_iff N F h x).1 ((dk_iff N F n k x).1 hx))
    (fun c hc => by
      obtain ⟨x, hx⟩ := proj_surj N F h c
      exact ⟨x, (dk_iff N F n k x).2 ((cyc_iff N F h x).2 (by rw [hx]; exact hc)), hx⟩)
    (fun z => bdry_iff N F h (Subtype.val z) _)

noncomputable def isoC (n : Nat) :
    AbIso (HomologyGrp (loopComplex (TotC N F (n + 1))) 0) (CechCohomGrp N F n) :=
  homIso N F (A := (loopComplex (TotC N F (n + 1))).deg 0) (cycleSubgroup _ 0) (boundarySubgroup _ 0)
    ⟨fun z => proj N F (i := 1) (Nat.add_comm 1 n) (Subtype.val z),
      fun x y => proj_add N F _ (Subtype.val x) (Subtype.val y)⟩
    (fun z _ => (cyc_iff N F (k := 0) (j := n) (by omega) (Subtype.val z)).1
      ((dk_iff N F (n + 1) 0 (Subtype.val z)).1 z.property))
    (fun c hc => by
      obtain ⟨x, hx⟩ := proj_surj N F (i := 1) (Nat.add_comm 1 n) c
      exact ⟨⟨x, (dk_iff N F (n + 1) 0 x).2 ((cyc_iff N F (k := 0) (j := n) (by omega) x).2 (by rw [hx]; exact hc))⟩,
        trivial, hx⟩)
    (fun z => by
      have := bdry_iff N F (i := 1) (Nat.add_comm 1 n) (Subtype.val (Subtype.val z))
        ((cyc_iff N F (k := 0) (j := n) (by omega) (Subtype.val (Subtype.val z))).1
          ((dk_iff N F (n + 1) 0 (Subtype.val (Subtype.val z))).1 (Subtype.val z).property))
      rw [← this]
      constructor
      · rintro ⟨w, hw⟩; exact ⟨w, congrArg Subtype.val hw⟩
      · rintro ⟨w, hw⟩; exact ⟨w, Subtype.ext hw⟩)

noncomputable def isoD {n k j : Nat} (h : k + 2 + j = n + 1) :
    AbIso (HomologyGrp (loopComplex (TotC N F (n + 1))) (k + 1)) (CechCohomGrp N F j) :=
  homIso N F (A := (loopComplex (TotC N F (n + 1))).deg (k + 1)) (cycleSubgroup _ (k + 1))
    (boundarySubgroup _ (k + 1))
    ⟨proj N F (i := k + 2) h, proj_add N F (i := k + 2) h⟩
    (fun x hx => (cyc_iff N F (k := k + 1) h x).1 ((ldk_iff N F (n + 1) k x).1 hx))
    (fun c hc => by
      obtain ⟨x, hx⟩ := proj_surj N F (i := k + 2) h c
      exact ⟨x, (ldk_iff N F (n + 1) k x).2 ((cyc_iff N F (k := k + 1) h x).2 (by rw [hx]; exact hc)), hx⟩)
    (fun z => bdry_iff N F (i := k + 2) h (Subtype.val z) _)

def isoV (n k : Nat) (hk : n < k + 1) : AbIso (HomologyGrp (TotC N F n) (k + 1)) ZeroAbGrp :=
  zeroIsoQ _ _ (fun x => vanish N F (i := k + 1) (fun p => by omega) x _)

def isoLV (n k : Nat) (hk : n < k + 1) :
    AbIso (HomologyGrp (loopComplex (TotC N F (n + 1))) (k + 1)) ZeroAbGrp :=
  zeroIsoQ _ _ (fun x => vanish N F (n := n + 1) (i := k + 2) (fun p => by omega) x _)

end

end OMA.X259

namespace OMA.X259

theorem part2 : ∀ (N : CoverNerve) (F : CechPresheaf N),
      ∃ (X : Nat → CosimpChainComplex) (Tot : Nat → ChainComplex)
        (hterm : ∀ n p q, (X n).term p q = if q = n then CechCochainGrp N F p else ZeroAbGrp)
        (hdeg : ∀ n k, (Tot n).deg k = totalConnDegGrp (X n) k),
        (∀ n p (c : (CechCochainGrp N F p).Carrier),
          ((X n).dCosimp p n).toFun
            (((hterm n p n).trans (if_pos rfl)).symm ▸ c) =
          (((hterm n (p + 1) n).trans (if_pos rfl)).symm ▸ (cechDelta N F p).toFun c)) ∧
        (∀ n (x : (totalConnDegGrp (X n) 1).Carrier) (p : Nat),
          (((hdeg n 0) ▸ ((Tot n).d 0).toFun ((hdeg n 1).symm ▸ x)).val p) =
          totalDiffFun (X n) 0 x p) ∧
        (∀ n k (x : (totalConnDegGrp (X n) (k + 2)).Carrier) (p : Nat),
          (((hdeg n (k + 1)) ▸ ((Tot n).d (k + 1)).toFun ((hdeg n (k + 2)).symm ▸ x)) p) =
          totalDiffFun (X n) (k + 1) x p) ∧
        (∀ n i, i ≤ n → Nonempty (AbIso (HomologyGrp (Tot n) i) (CechCohomGrp N F (n - i)))) ∧
        (∀ n i, n < i → Nonempty (AbIso (HomologyGrp (Tot n) i) ZeroAbGrp)) ∧
        (∀ n i, Nonempty (AbIso (HomologyGrp (loopComplex (Tot (n + 1))) i) (HomologyGrp (Tot n) i))) := by
  intro N F
  refine ⟨fun n => Xc N F n, fun n => TotC N F n, fun _ _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n p c
    simp only [recA]
    show (dCH N F n p n).toFun _ = _
    rw [dCH_pos N F rfl, castC_castC, castC_rfl]
  · intro n x p; rfl
  · intro n k x p; rfl
  · intro n i hi
    cases i with
    | zero => rw [Nat.sub_zero]; exact ⟨isoA N F n⟩
    | succ k =>
      obtain ⟨j, rfl⟩ : ∃ j, n = k + 1 + j := ⟨n - (k + 1), by omega⟩
      rw [Nat.add_sub_cancel_left]
      exact ⟨isoB N F rfl⟩
  · intro n i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact ⟨isoV N F n k hi⟩
  · intro n i
    by_cases hi : i ≤ n
    · cases i with
      | zero => exact ⟨AbIso.transI (isoC N F n) (AbIso.symmI (isoA N F n))⟩
      | succ k =>
        obtain ⟨j, hj⟩ : ∃ j, k + 1 + j = n := ⟨n - (k + 1), by omega⟩
        exact ⟨AbIso.transI (isoD N F (n := n) (k := k) (j := j) (by omega)) (AbIso.symmI (isoB N F hj))⟩
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      exact ⟨AbIso.transI (isoLV N F n k (by omega)) (AbIso.symmI (isoV N F n k (by omega)))⟩

theorem final :
    (∀ (N : CoverNerve) (F : CechPresheaf N) (p : Nat) (c : (CechCochainGrp N F p).Carrier),
      (cechDelta N F (p + 1)).toFun ((cechDelta N F p).toFun c) =
      (CechCochainGrp N F (p + 2)).zero)
    ∧
    (∀ (N : CoverNerve) (F : CechPresheaf N),
      ∃ (X : Nat → CosimpChainComplex) (Tot : Nat → ChainComplex)
        (hterm : ∀ n p q, (X n).term p q = if q = n then CechCochainGrp N F p else ZeroAbGrp)
        (hdeg : ∀ n k, (Tot n).deg k = totalConnDegGrp (X n) k),
        (∀ n p (c : (CechCochainGrp N F p).Carrier),
          ((X n).dCosimp p n).toFun
            (((hterm n p n).trans (if_pos rfl)).symm ▸ c) =
          (((hterm n (p + 1) n).trans (if_pos rfl)).symm ▸ (cechDelta N F p).toFun c)) ∧
        (∀ n (x : (totalConnDegGrp (X n) 1).Carrier) (p : Nat),
          (((hdeg n 0) ▸ ((Tot n).d 0).toFun ((hdeg n 1).symm ▸ x)).val p) =
          totalDiffFun (X n) 0 x p) ∧
        (∀ n k (x : (totalConnDegGrp (X n) (k + 2)).Carrier) (p : Nat),
          (((hdeg n (k + 1)) ▸ ((Tot n).d (k + 1)).toFun ((hdeg n (k + 2)).symm ▸ x)) p) =
          totalDiffFun (X n) (k + 1) x p) ∧
        (∀ n i, i ≤ n → Nonempty (AbIso (HomologyGrp (Tot n) i) (CechCohomGrp N F (n - i)))) ∧
        (∀ n i, n < i → Nonempty (AbIso (HomologyGrp (Tot n) i) ZeroAbGrp)) ∧
        (∀ n i, Nonempty (AbIso (HomologyGrp (loopComplex (Tot (n + 1))) i) (HomologyGrp (Tot n) i))))
    ∧
    (Nonempty (AbIso (CechCohomGrp circleNerve (constPresheaf circleNerve IntAbGrp) 1) IntAbGrp) ∧
     Nonempty (AbIso (CechCohomGrp circleNerve (constPresheaf circleNerve IntAbGrp) 0) IntAbGrp) ∧
     Nonempty (AbIso (CechCohomGrp circleNerve (constPresheaf circleNerve IntAbGrp) 2) ZeroAbGrp) ∧
     Nonempty (AbIso (CechCohomGrp sphereNerve (constPresheaf sphereNerve IntAbGrp) 2) IntAbGrp) ∧
     Nonempty (AbIso (CechCohomGrp sphereNerve (constPresheaf sphereNerve IntAbGrp) 1) ZeroAbGrp) ∧
     Nonempty (AbIso (CechCohomGrp sphereNerve (constPresheaf sphereNerve IntAbGrp) 0) IntAbGrp)) :=
  ⟨part1, part2, circ_H1, circ_H0, circ_H2, sph_H2, sph_H1, sph_H0⟩

end OMA.X259

theorem OMA.solution : type_of% @OMA.S_mo_259930.main := OMA.X259.final
