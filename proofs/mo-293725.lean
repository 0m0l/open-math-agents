import OMAStatements.S_mo_293725
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_293725

instance zeroI (A : AbGroup) : Zero A.Carrier := ⟨A.zero⟩
instance addI (A : AbGroup) : Add A.Carrier := ⟨A.add⟩
instance negI (A : AbGroup) : Neg A.Carrier := ⟨A.neg⟩

instance acg (A : AbGroup) : AddCommGroup A.Carrier where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm

section gen

variable {C : ChainComplex}

lemma d_add (x y : C.obj.Carrier) : C.d.toFun (x + y) = C.d.toFun x + C.d.toFun y :=
  C.d.map_add x y
lemma d_neg (x : C.obj.Carrier) : C.d.toFun (-x) = -C.d.toFun x := C.d.map_neg x
lemma d_zero : C.d.toFun (0 : C.obj.Carrier) = 0 := C.d.map_zero
lemma d_d (x : C.obj.Carrier) : C.d.toFun (C.d.toFun x) = 0 := C.d_sq x

lemma sg_zero (S : Subgroup C.obj) : S.mem (0 : C.obj.Carrier) := S.zero_mem
lemma sg_add (S : Subgroup C.obj) {x y : C.obj.Carrier} (hx : S.mem x) (hy : S.mem y) :
    S.mem (x + y) := S.add_mem hx hy
lemma sg_neg (S : Subgroup C.obj) {x : C.obj.Carrier} (hx : S.mem x) : S.mem (-x) := S.neg_mem hx

lemma lev_eq (F : Filtration C) {k m : Int} (h : k = m) {x : C.obj.Carrier}
    (hx : (F.level k).mem x) : (F.level m).mem x := h ▸ hx

lemma lev_le (F : Filtration C) {k m : Int} (h : k ≤ m) {x : C.obj.Carrier}
    (hx : (F.level k).mem x) : (F.level m).mem x := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, m = k + n := ⟨(m - k).toNat, by omega⟩
  subst hn
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    have := F.mono _ _ (ih (by omega))
    exact lev_eq F (by push_cast; ring) this

lemma lev_d (F : Filtration C) {k : Int} {x : C.obj.Carrier} (hx : (F.level k).mem x) :
    (F.level k).mem (C.d.toFun x) := F.d_inv k x hx

lemma dd_zero (F : Filtration C) (r : Nat) (p : Int) : DDenom F r p (0 : C.obj.Carrier) :=
  ⟨0, 0, ⟨sg_zero _, by rw [d_zero]; exact sg_zero _⟩,
    ⟨sg_zero _, 0, sg_zero _, d_zero⟩, (add_zero (0 : C.obj.Carrier)).symm⟩

lemma dd_add (F : Filtration C) (r : Nat) (p : Int) {x y : C.obj.Carrier}
    (hx : DDenom F r p x) (hy : DDenom F r p y) : DDenom F r p (x + y) := by
  obtain ⟨u1, v1, hu1, ⟨hv1, a1, ha1, hda1⟩, rfl⟩ := hx
  obtain ⟨u2, v2, hu2, ⟨hv2, a2, ha2, hda2⟩, rfl⟩ := hy
  refine ⟨u1 + u2, v1 + v2, ⟨sg_add _ hu1.1 hu2.1, ?_⟩, ⟨sg_add _ hv1 hv2, a1 + a2,
    sg_add _ ha1 ha2, ?_⟩, ?_⟩
  · rw [d_add]; exact sg_add _ hu1.2 hu2.2
  · rw [d_add, hda1, hda2]
  · show (u1 + v1) + (u2 + v2) = (u1 + u2) + (v1 + v2)
    abel

lemma dd_neg (F : Filtration C) (r : Nat) (p : Int) {x : C.obj.Carrier}
    (hx : DDenom F r p x) : DDenom F r p (-x) := by
  obtain ⟨u1, v1, hu1, ⟨hv1, a1, ha1, hda1⟩, rfl⟩ := hx
  refine ⟨-u1, -v1, ⟨sg_neg _ hu1.1, ?_⟩, ⟨sg_neg _ hv1, -a1, sg_neg _ ha1, ?_⟩, ?_⟩
  · rw [d_neg]; exact sg_neg _ hu1.2
  · rw [d_neg, hda1]
  · show -(u1 + v1) = -u1 + -v1
    abel

lemma dd_ofZ (F : Filtration C) (r : Nat) (p : Int) {u : C.obj.Carrier}
    (hu : ZCycle F (r - 1) (p - 1) u) : DDenom F r p u :=
  ⟨u, 0, hu, ⟨sg_zero _, 0, sg_zero _, d_zero⟩, (add_zero u).symm⟩

lemma dd_ofB (F : Filtration C) (r : Nat) (p : Int) {v : C.obj.Carrier}
    (hv : BBdry F r p v) : DDenom F r p v :=
  ⟨0, v, ⟨sg_zero _, by rw [d_zero]; exact sg_zero _⟩, hv, (zero_add v).symm⟩

lemma page_exact (F : Filtration C) (r : Nat) (p : Int) (x y : { x // ZCycle F r p x })
    (h : (Quot.mk _ x : PageElem F r p) = Quot.mk _ y) : DDenom F r p (x.1 + -y.1) := by
  have hq := Quot.eqvGen_exact h
  clear h
  induction hq with
  | rel a b hab => exact hab
  | refl a => rw [add_neg_cancel]; exact dd_zero F r p
  | symm a b _ ih =>
    have := dd_neg F r p ih
    rwa [neg_add, neg_neg, add_comm] at this
  | trans a b c _ _ ih1 ih2 =>
    have := dd_add F r p ih1 ih2
    rwa [show a.1 + -b.1 + (b.1 + -c.1) = a.1 + -c.1 by abel] at this

lemma page_sound (F : Filtration C) (r : Nat) (p : Int) (x y : { x // ZCycle F r p x })
    (h : DDenom F r p (x.1 + -y.1)) : (Quot.mk _ x : PageElem F r p) = Quot.mk _ y :=
  Quot.sound h

/-- The key lemma: an `(r+1)`-cycle that vanishes in `H(E^r)` vanishes in `E^{r+1}`. -/
lemma key (F : Filtration C) (r : Nat) (hr : 1 ≤ r) (p : Int) (y a : C.obj.Carrier)
    (hy : (F.level p).mem y) (hdy : (F.level (p - ((r + 1 : Nat) : Int))).mem (C.d.toFun y))
    (ha : (F.level (p + r)).mem a) (hda : (F.level p).mem (C.d.toFun a))
    (h : DDenom F r p (y + -C.d.toFun a)) : DDenom F (r + 1) p y := by
  obtain ⟨u, w, hu, ⟨hw, b, hb, rfl⟩, he⟩ := h
  replace he : y + -C.d.toFun a = u + C.d.toFun b := he
  have hy' : y = u + C.d.toFun (a + b) := by
    rw [d_add]
    have : y = (y + -C.d.toFun a) + C.d.toFun a := by abel
    rw [this, he]; abel
  refine ⟨u, C.d.toFun (a + b), ⟨hu.1, ?_⟩, ⟨?_, a + b, ?_, rfl⟩, hy'⟩
  · have : u = y + -C.d.toFun (a + b) := by rw [hy']; abel
    rw [this, d_add, d_neg, d_d, neg_zero, add_zero]
    exact lev_eq F (by omega) hdy
  · rw [d_add]; exact sg_add _ hda hw
  · exact sg_add _ (lev_eq F (by push_cast; ring) ha)
      (lev_le F (by push_cast; omega) hb)

lemma cyc_dd (F : Filtration C) (r : Nat) (hr : 1 ≤ r) (p : Int) (y : C.obj.Carrier)
    (hdy : (F.level (p - ((r + 1 : Nat) : Int))).mem (C.d.toFun y)) :
    DDenom F r (p - (r : Int)) (C.d.toFun y) :=
  dd_ofZ F r _ ⟨lev_eq F (by push_cast; omega) hdy, by rw [d_d]; exact sg_zero _⟩

lemma cyc_of (F : Filtration C) (r : Nat) (hr : 1 ≤ r) (p : Int)
    (y : { y // ZCycle F (r + 1) p y }) :
    IsPageCycle F r p (Quot.mk _ (zCycleSuccToCurr F r p y)) :=
  ⟨_, rfl, cyc_dd F r hr p y.1 y.2.2⟩

lemma surj0 (F : Filtration C) (r : Nat) (hr : 1 ≤ r) (p : Int) (c : PageElem F r p)
    (hc : IsPageCycle F r p c) :
    ∃ y : { y // ZCycle F (r + 1) p y }, Quot.mk _ (zCycleSuccToCurr F r p y) = c := by
  obtain ⟨x, rfl, u, v, hu, ⟨hv, w, hw, rfl⟩, he⟩ := hc
  replace he : C.d.toFun x.1 = u + C.d.toFun w := he
  have hw1 : (F.level (p - 1)).mem w := lev_eq F (by omega) hw
  refine ⟨⟨x.1 + -w, sg_add _ x.2.1 (sg_neg _ (lev_le F (by omega) hw1)), ?_⟩, ?_⟩
  · have : C.d.toFun (x.1 + -w) = u := by
      rw [d_add, d_neg, he]; abel
    rw [this]; exact lev_eq F (by push_cast; omega) hu.1
  · apply page_sound
    show DDenom F r p (x.1 + -w + -x.1)
    rw [show x.1 + -w + -x.1 = -w by abel]
    refine dd_ofZ F r p ⟨sg_neg _ hw1, ?_⟩
    rw [d_neg]; exact sg_neg _ (lev_eq F (by omega) hv)

lemma key0 (F : Filtration C) (r : Nat) (hr : 1 ≤ r) (p : Int) (y : C.obj.Carrier)
    (hy : (F.level p).mem y) (hdy : (F.level (p - ((r + 1 : Nat) : Int))).mem (C.d.toFun y))
    (h : DDenom F r p y) : DDenom F (r + 1) p y :=
  key F r hr p y 0 hy hdy (sg_zero _) (by rw [d_zero]; exact sg_zero _)
    (by rwa [d_zero, neg_zero, add_zero])

lemma dr_wd (F : Filtration C) (r : Nat) (hr : 1 ≤ r) (p : Int) (x y : { x // ZCycle F r p x })
    (h : PageRel F r p x y) :
    (Quot.mk _ (pageDiffRep F r p x) : PageElem F r (p - (r : Int))) =
      Quot.mk _ (pageDiffRep F r p y) := by
  apply page_sound
  show DDenom F r (p - (r : Int)) (C.d.toFun x.1 + -C.d.toFun y.1)
  obtain ⟨u, v, hu, ⟨hv, a, ha, rfl⟩, he⟩ := h
  replace he : x.1 + -y.1 = u + C.d.toFun a := he
  have : C.d.toFun x.1 + -C.d.toFun y.1 = C.d.toFun u := by
    rw [← d_neg, ← d_add, he, d_add, d_d, add_zero]
  rw [this]
  apply dd_ofB
  exact ⟨lev_eq F (by omega) hu.2, u, lev_eq F (by omega) hu.1, rfl⟩

def dr (F : Filtration C) (r : Nat) (hr : 1 ≤ r) (p : Int) :
    PageElem F r p → PageElem F r (p - (r : Int)) :=
  Quot.lift (fun x => Quot.mk _ (pageDiffRep F r p x)) (dr_wd F r hr p)

lemma iota_wd (F : Filtration C) (r : Nat) (hr : 1 ≤ r) (p : Int)
    (y y' : { y // ZCycle F (r + 1) p y }) (h : PageRel F (r + 1) p y y') :
    (Quot.mk _ ⟨Quot.mk _ (zCycleSuccToCurr F r p y), cyc_of F r hr p y⟩ : PageHomology F r p) =
      Quot.mk _ ⟨Quot.mk _ (zCycleSuccToCurr F r p y'), cyc_of F r hr p y'⟩ := by
  apply Quot.sound
  obtain ⟨u, v, hu, ⟨hv, a, ha, rfl⟩, he⟩ := h
  replace he : y.1 + -y'.1 = u + C.d.toFun a := he
  refine ⟨zCycleSuccToCurr F r p y, zCycleSuccToCurr F r p y',
    ⟨a, lev_eq F (by push_cast; ring) ha, lev_eq F (by ring) hv⟩, rfl, rfl, ?_⟩
  show DDenom F r p (y.1 + -y'.1 + -C.d.toFun a)
  rw [he, add_neg_cancel_right]
  apply dd_ofZ
  exact ⟨lev_eq F (by omega) hu.1, lev_le F (by omega) hu.2⟩

def iota (F : Filtration C) (r : Nat) (hr : 1 ≤ r) (p : Int) :
    PageElem F (r + 1) p → PageHomology F r p :=
  Quot.lift (fun y => Quot.mk _ ⟨Quot.mk _ (zCycleSuccToCurr F r p y), cyc_of F r hr p y⟩)
    (iota_wd F r hr p)

lemma zsub_mem (F : Filtration C) (r : Nat) (p : Int) (y1 y2 : { y // ZCycle F r p y }) :
    ZCycle F r p (y1.1 + -y2.1) :=
  ⟨sg_add _ y1.2.1 (sg_neg _ y2.2.1), by rw [d_add, d_neg]; exact sg_add _ y1.2.2 (sg_neg _ y2.2.2)⟩

lemma inj_core (F : Filtration C) (r : Nat) (hr : 1 ≤ r) (p : Int)
    (c1 c2 : { c : PageElem F r p // IsPageCycle F r p c })
    (h : Relation.EqvGen (PageHomolRel F r p) c1 c2) :
    ∀ y1 y2 : { y // ZCycle F (r + 1) p y },
      Quot.mk _ (zCycleSuccToCurr F r p y1) = c1.1 →
      Quot.mk _ (zCycleSuccToCurr F r p y2) = c2.1 → DDenom F (r + 1) p (y1.1 + -y2.1) := by
  induction h with
  | rel c1 c2 hc =>
    intro y1 y2 e1 e2
    obtain ⟨x1, x2, a, h1, h2, hd⟩ := hc
    replace hd : DDenom F r p (x1.1 + -x2.1 + -C.d.toFun a.1) := hd
    have d1 := page_exact F r p _ _ (e1.trans h1.symm)
    have d2 := page_exact F r p _ _ (e2.trans h2.symm)
    have := dd_add F r p (dd_add F r p d1 hd) (dd_neg F r p d2)
    have hz := zsub_mem F (r + 1) p y1 y2
    refine key F r hr p _ a.1 hz.1 hz.2 a.2.1 (lev_eq F (by ring) a.2.2) ?_
    convert this using 1
    show y1.1 + -y2.1 + -C.d.toFun a.1 =
      y1.1 + -x1.1 + (x1.1 + -x2.1 + -C.d.toFun a.1) + -(y2.1 + -x2.1)
    abel
  | refl c =>
    intro y1 y2 e1 e2
    have hz := zsub_mem F (r + 1) p y1 y2
    exact key0 F r hr p _ hz.1 hz.2 (page_exact F r p _ _ (e1.trans e2.symm))
  | symm c1 c2 _ ih =>
    intro y1 y2 e1 e2
    have := dd_neg F (r + 1) p (ih y2 y1 e2 e1)
    rwa [show -(y2.1 + -y1.1) = y1.1 + -y2.1 by abel] at this
  | trans c1 c2 c3 _ _ ih1 ih2 =>
    intro y1 y2 e1 e2
    obtain ⟨y, hy⟩ := surj0 F r hr p c2.1 c2.2
    have := dd_add F (r + 1) p (ih1 y1 y e1 hy) (ih2 y y2 hy e2)
    rwa [show y1.1 + -y.1 + (y.1 + -y2.1) = y1.1 + -y2.1 by abel] at this

theorem part1 (C : ChainComplex) (F : Filtration C) (r : Nat) (hr : 1 ≤ r) :
    (∃ (d_r : ∀ p, PageElem F r p → PageElem F r (p - (r : Int))),
        (∀ p (x : { x // ZCycle F r p x }),
          d_r p (Quot.mk _ x) = Quot.mk _ (pageDiffRep F r p x)) ∧
        (∀ p c, d_r (p - (r : Int)) (d_r p c) = pageZero F r (p - (r : Int) - (r : Int)))) ∧
      (∀ p, ∃ (ι : PageElem F (r + 1) p → PageHomology F r p),
        (∀ (y : { y // ZCycle F (r + 1) p y })
          (hy : IsPageCycle F r p (Quot.mk _ (zCycleSuccToCurr F r p y))),
          ι (Quot.mk _ y) = Quot.mk _ ⟨Quot.mk _ (zCycleSuccToCurr F r p y), hy⟩) ∧
        Function.Bijective ι) := by
  refine ⟨⟨dr F r hr, fun p x => rfl, ?_⟩, fun p => ⟨iota F r hr p, fun y hy => rfl, ?_, ?_⟩⟩
  · intro p c
    induction c using Quot.ind with
    | mk x =>
      show Quot.mk _ (pageDiffRep F r (p - (r : Int)) (pageDiffRep F r p x)) = _
      unfold pageZero
      congr 1
      exact Subtype.ext (d_d _)
  · intro a b
    induction a using Quot.ind with
    | mk y =>
    induction b using Quot.ind with
    | mk y' =>
    intro h
    have hq := Quot.eqvGen_exact h
    apply page_sound
    exact inj_core F r hr p _ _ hq y y' rfl rfl
  · intro h
    induction h using Quot.ind with
    | mk c =>
    obtain ⟨y, hy⟩ := surj0 F r hr p c.1 c.2
    refine ⟨Quot.mk _ y, ?_⟩
    show Quot.mk _ ⟨_, _⟩ = Quot.mk _ c
    congr 1
    exact Subtype.ext hy

theorem part2 (C : ChainComplex) (F G : Filtration C) (r : Nat) (hr : 1 ≤ r) :
    (∀ p q (x : { x // ZCycle F r p x }),
        (G.level q).mem x.1 → DirectFilt F G r (p - (r : Int)) q (Quot.mk _ (pageDiffRep F r p x))) ∧
      (∀ p q (c : PageElem F (r + 1) p),
        DirectFilt F G (r + 1) p q c → RecurrentFilt F G r p q c) := by
  refine ⟨fun p q x hx => ⟨_, G.d_inv _ _ hx, rfl⟩, ?_⟩
  rintro p q c ⟨y, hyG, rfl⟩
  refine ⟨zCycleSuccToCurr F r p y, y, hyG, cyc_dd F r hr p y.1 y.2.2, rfl, ?_⟩
  show DDenom F r p (y.1 + -y.1)
  rw [add_neg_cancel]; exact dd_zero F r p

theorem part3 (C : ChainComplex) (F G : Filtration C) (hS : IsStrictPair F G)
    (r : Nat) (hr : 1 ≤ r) (p q : Int) (c : PageElem F (r + 1) p) :
    DirectFilt F G (r + 1) p q c ↔ RecurrentFilt F G r p q c := by
  refine ⟨(part2 C F G r hr).2 p q c, ?_⟩
  rintro ⟨x, y, hxG, hdx, rfl, hxy⟩
  replace hxy : DDenom F r p (x.1 + -y.1) := hxy
  obtain ⟨u, v, hu, ⟨hv, w, hw, rfl⟩, he⟩ := hdx
  obtain ⟨u', v', hu'G, hu'F, hv'G, hv'F, he'⟩ :=
    hS p q r hr (C.d.toFun x.1) (G.d_inv _ _ hxG)
      ⟨u, w, lev_eq F (by omega) hu.1, lev_eq F (by omega) hw, he⟩
  replace he' : C.d.toFun x.1 = u' + C.d.toFun v' := he'
  have hdx' : C.d.toFun (x.1 + -v') = u' := by rw [d_add, d_neg, he']; abel
  let x' : { y // ZCycle F (r + 1) p y } :=
    ⟨x.1 + -v', sg_add _ x.2.1 (sg_neg _ (lev_le F (by omega) hv'F)),
      by rw [hdx']; exact lev_eq F (by push_cast; ring) hu'F⟩
  refine ⟨x', sg_add _ hxG (sg_neg _ hv'G), ?_⟩
  apply page_sound
  show DDenom F (r + 1) p (x.1 + -v' + -y.1)
  have hz := zsub_mem F (r + 1) p x' y
  apply key0 F r hr p _ hz.1 hz.2
  have hdv : C.d.toFun v' = C.d.toFun x.1 + -u' := by rw [he']; abel
  have h2 : DDenom F r p (-v') := by
    refine dd_ofZ F r p ⟨sg_neg _ (lev_eq F (by omega) hv'F), ?_⟩
    rw [d_neg, hdv]
    refine sg_neg _ (sg_add _ (lev_eq F (by omega) x.2.2) (sg_neg _ (lev_le F (by omega) hu'F)))
  have := dd_add F r p hxy h2
  rwa [show x.1 + -y.1 + -v' = x.1 + -v' + -y.1 by abel] at this

end gen

section conc

lemma two_one (C : ChainComplex) (S : Subgroup C.obj) (h : ∀ x, S.mem x → S.mem (C.d.toFun x))
    (x : C.obj.Carrier) : ((twoStepFiltration C S h).level 1).mem x ↔ S.mem x := by
  show (if (1 : Int) ≤ 0 then zeroSub C.obj else if (1 : Int) = 1 then S else topSub C.obj).mem x ↔ _
  rw [if_neg (by norm_num), if_pos rfl]

lemma two_ge2 (C : ChainComplex) (S : Subgroup C.obj) (h : ∀ x, S.mem x → S.mem (C.d.toFun x))
    {k : Int} (hk : 2 ≤ k) (x : C.obj.Carrier) : ((twoStepFiltration C S h).level k).mem x := by
  show (if k ≤ 0 then zeroSub C.obj else if k = 1 then S else topSub C.obj).mem x
  rw [if_neg (by omega), if_neg (by omega)]
  trivial

lemma two_le1 (C : ChainComplex) (S : Subgroup C.obj) (h : ∀ x, S.mem x → S.mem (C.d.toFun x))
    {k : Int} (hk : k ≤ 1) {x : C.obj.Carrier} (hx : ((twoStepFiltration C S h).level k).mem x) :
    S.mem x := by
  by_cases h0 : k ≤ 0
  · have := ((twoStepFiltration C S h).zero_le k h0 x).1 hx
    rw [this]; exact S.zero_mem
  · have hk1 : k = 1 := by omega
    subst hk1
    exact (two_one C S h x).1 hx

theorem part4 : (∃ x : posComplex.obj.Carrier, posComplex.d.toFun x ≠ posComplex.obj.zero) ∧
      IsStrictPair posF posG ∧
      ∃ c : PageElem posF 2 2, c ≠ pageZero posF 2 2 ∧ DirectFilt posF posG 2 2 1 c := by
  refine ⟨⟨((1, 0, 0) : Int × Int × Int), fun h => ?_⟩, ?_, ?_⟩
  · have h2 : (1 : Int) = 0 := congrArg (fun w : Int × Int × Int => w.2.2) h
    exact one_ne_zero h2
  · rintro p q r _ z hzG ⟨u, v, hu, hv, hz⟩
    by_cases hq : 2 ≤ q
    · exact ⟨u, v, two_ge2 _ _ _ hq u, hu, two_ge2 _ _ _ hq v, hv, hz⟩
    · have hzB : posSubB.mem z := two_le1 _ _ _ (by omega) hzG
      by_cases hp : 2 ≤ p - (r : Int) - 1
      · refine ⟨z, 0, hzG, two_ge2 _ _ _ hp z, sg_zero _, sg_zero _, ?_⟩
        show z = z + posComplex.d.toFun 0
        rw [d_zero, add_zero]
      · have huC : posSubC.mem u := two_le1 _ _ _ (by omega) hu
        have h2 : z.2.1 = u.2.1 + 0 := congrArg (fun w : Int × Int × Int => w.2.1) hz
        have e1 : z.1 = 0 := hzB.1
        have e2 : z.2.1 = 0 := by have := huC.2; omega
        have e3 : z.2.2 = 0 := hzB.2
        have hz0 : z = posComplex.obj.zero := by
          show (z : Int × Int × Int) = ((0, 0, 0) : Int × Int × Int)
          exact Prod.ext e1 (Prod.ext e2 e3)
        refine ⟨0, 0, sg_zero _, sg_zero _, sg_zero _, sg_zero _, ?_⟩
        rw [hz0]
        show (0 : posComplex.obj.Carrier) = 0 + posComplex.d.toFun 0
        rw [d_zero, add_zero]
  · let x0 : { x // ZCycle posF 2 2 x } :=
      ⟨((0, 1, 0) : Int × Int × Int), two_ge2 _ _ _ (by norm_num) _,
        (posF.zero_le _ (by norm_num) _).2 rfl⟩
    refine ⟨Quot.mk _ x0, fun h => ?_, ⟨x0, (two_one _ _ _ _).2 ⟨rfl, rfl⟩, rfl⟩⟩
    unfold pageZero at h
    obtain ⟨u, v, hu, ⟨hv, a, ha, rfl⟩, he⟩ := page_exact posF 2 2 _ _ h
    have huC : posSubC.mem u := two_le1 _ _ _ (by norm_num) hu.1
    have h2 : (1 : Int) + -0 = u.2.1 + 0 := congrArg (fun w : Int × Int × Int => w.2.1) he
    have := huC.2
    omega

theorem part5 : ∃ c : PageElem negF 2 2,
      c ≠ pageZero negF 2 2 ∧
      RecurrentFilt negF negG 1 2 1 c ∧
      ¬ DirectFilt negF negG 2 2 1 c := by
  let x5 : { x // ZCycle negF 2 2 x } :=
    ⟨((1, -1, 0) : Int × Int × Int), two_ge2 _ _ _ (by norm_num) _,
      (negF.zero_le _ (by norm_num) _).2 rfl⟩
  let xr : { x // ZCycle negF 1 2 x } :=
    ⟨((1, 0, 0) : Int × Int × Int), two_ge2 _ _ _ (by norm_num) _,
      lev_eq negF (by norm_num) ((two_one _ _ _ _).2 rfl)⟩
  refine ⟨Quot.mk _ x5, fun h => ?_, ⟨xr, x5, (two_one _ _ _ _).2 rfl, ?_, rfl, ?_⟩, ?_⟩
  · unfold pageZero at h
    obtain ⟨u, v, hu, ⟨hv, a, ha, rfl⟩, he⟩ := page_exact negF 2 2 _ _ h
    have huC : negSubBC.mem u := two_le1 _ _ _ (by norm_num) hu.1
    have h2 : (1 : Int) + -0 = u.1 + 0 := congrArg (fun w : Int × Int × Int => w.1) he
    have := huC
    simp only [negSubBC] at this h2
    omega
  · refine ⟨0, ((0, 0, 1) : Int × Int × Int), ⟨sg_zero _, by rw [d_zero]; exact sg_zero _⟩,
      ⟨lev_eq negF (by norm_num) ((two_one _ _ _ _).2 rfl), ((0, 1, 0) : Int × Int × Int),
        lev_eq negF (by norm_num) ((two_one _ _ _ _).2 rfl), rfl⟩, rfl⟩
  · refine ⟨((0, 1, 0) : Int × Int × Int), 0,
      ⟨lev_eq negF (by norm_num) ((two_one _ _ _ _).2 rfl),
        lev_eq negF (by norm_num) ((two_one _ _ _ _).2 rfl)⟩,
      ⟨sg_zero _, 0, sg_zero _, d_zero⟩, rfl⟩
  · rintro ⟨x', hG, hmk⟩
    have hGB : negSubAC.mem x'.1 := (two_one _ _ _ _).1 hG
    have hd0 := (negF.zero_le _ (by norm_num) _).1 x'.2.2
    have h1 : x'.1.1 + x'.1.2.1 = 0 := congrArg (fun w : Int × Int × Int => w.2.2) hd0
    obtain ⟨u, v, hu, ⟨hv, a, ha, rfl⟩, he⟩ := page_exact negF 2 2 _ _ hmk
    have huC : negSubBC.mem u := two_le1 _ _ _ (by norm_num) hu.1
    have h2 : x'.1.1 + -1 = u.1 + 0 := congrArg (fun w : Int × Int × Int => w.1) he
    have := huC
    simp only [negSubBC, negSubAC] at this h2 hGB
    omega

end conc

end OMA.S_mo_293725

open OMA.S_mo_293725 in
theorem OMA.solution : type_of% @OMA.S_mo_293725.main :=
  ⟨fun C F r hr => part1 C F r hr, fun C F G r hr => part2 C F G r hr,
    fun C F G hS r hr p q c => part3 C F G hS r hr p q c, part4, part5⟩
