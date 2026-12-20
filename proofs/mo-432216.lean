import OMAStatements.S_mo_432216

namespace OMA.P_mo_432216

open OMA.S_mo_432216

universe u

def hclass (C : OMA.S_mo_432216.Complex.{u}) (q : ℕ) : Cycles C q →+ H C q :=
  QuotientAddGroup.mk' (Boundaries C q)

lemma class_surjective (C : OMA.S_mo_432216.Complex.{u}) (q : ℕ) :
    Function.Surjective (hclass C q) :=
  QuotientAddGroup.mk'_surjective _

lemma class_eq_iff (C : OMA.S_mo_432216.Complex.{u}) (q : ℕ) (x y : Cycles C q) :
    hclass C q x = hclass C q y ↔ ∃ t : Previous C q, prevDiff C q t = x.1 - y.1 := by
  rw [← sub_eq_zero, ← map_sub]
  change QuotientAddGroup.mk (x - y) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  cases q with
  | zero =>
    change x - y ∈ (⊥ : AddSubgroup (Cycles C 0)) ↔ ∃ t : PUnit, 0 = x.1 - y.1
    constructor
    · intro h
      exact ⟨PUnit.unit, (congrArg Subtype.val (AddSubgroup.mem_bot.mp h)).symm⟩
    · rintro ⟨_, h⟩
      exact AddSubgroup.mem_bot.mpr (Subtype.ext h.symm)
  | succ q => rfl

variable (S : Sections.{u})

lemma delta_d (q : ℕ) (x : S.product.obj q) :
    S.delta (q + 1) (S.product.d q x) = S.product.d q (S.delta q x) := by
  funext n
  change (S.stage n).d q (x n) -
    (S.transition n).f (q + 1) ((S.stage (n + 1)).d q (x (n + 1))) =
      (S.stage n).d q (x n - (S.transition n).f q (x (n + 1)))
  rw [map_sub, (S.transition n).comm]

lemma delta_surjective (q : ℕ) : Function.Surjective (S.delta q) := by
  intro b
  let s : ℕ → S.X.obj q := Nat.rec 0 (fun n a => a + (b n).1)
  let r := fun n => (S.restriction n).f q
  have hs (n : ℕ) : s (n + 1) = s n + (b n).1 := rfl
  have hz (n : ℕ) : r n (b n).1 = 0 := (b n).2
  have compat (n : ℕ) : (S.step n).f q (r (n + 1) (s (n + 1))) = r n (s n) := by
    change (S.step n).f q ((S.restrictStage (n + 1)).f q (S.restrictU.f q (s (n + 1)))) =
      r n (s n)
    rw [S.step_res]
    change r n (s (n + 1)) = r n (s n)
    rw [hs, map_add, hz, add_zero]
  obtain ⟨a, ha, _⟩ := S.glue q (fun n => r n (s n)) compat
  obtain ⟨w, hw⟩ := S.liftSection q a
  let x : S.product.obj q := fun n => ⟨w - s n, by
    change r n (w - s n) = 0
    rw [map_sub]
    have hw' : r n w = r n (s n) := by
      change (S.restrictStage n).f q (S.restrictU.f q w) = r n (s n)
      rw [hw, ha n]
    rw [hw', sub_self]⟩
  refine ⟨x, funext fun n => Subtype.ext ?_⟩
  change (w - s n) - (w - s (n + 1)) = (b n).1
  rw [hs]
  abel

def augAt (q : ℕ) (z : S.support.obj q) : S.product.obj q :=
  fun n => (S.toStage n).f q z

lemma augAt_injective (q : ℕ) : Function.Injective (augAt S q) := by
  intro x y h
  exact Subtype.ext (congrArg (fun v : (S.stage 0).obj q => v.1) (congrFun h 0))

lemma lift_augAt (q : ℕ) (x : S.product.obj q) (hx : S.delta q x = 0) :
    ∃ z : S.support.obj q, augAt S q z = x := by
  have step (n : ℕ) : (x n).1 = (x (n + 1)).1 := by
    have h : x n - (S.transition n).f q (x (n + 1)) = 0 := congrFun hx n
    exact congrArg Subtype.val (sub_eq_zero.mp h)
  have equal (n : ℕ) : (x n).1 = (x 0).1 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (step n).symm.trans ih
  have zero (n : ℕ) : (S.restrictStage n).f q (S.restrictU.f q (x 0).1) = 0 := by
    rw [← equal n]
    exact (x n).2
  obtain ⟨a, _, unique⟩ := S.glue q (fun _ => 0) (fun n => map_zero ((S.step n).f q))
  have hz : S.restrictU.f q (x 0).1 = 0 :=
    (unique _ zero).trans (unique 0 (fun n => map_zero ((S.restrictStage n).f q))).symm
  exact ⟨⟨(x 0).1, hz⟩, funext fun n => Subtype.ext (equal n).symm⟩

lemma lift_cycle (q : ℕ) (x : S.product.obj q) (hx : S.delta q x = 0)
    (closed : S.product.d q x = 0) :
    ∃ z : Cycles S.support q,
      cyclesMap S.augmentation q z = ⟨(x, 0), by
        change (S.product.d q x, S.delta q x - prevDiff S.product q 0) = (0, 0)
        rw [closed, hx, map_zero, sub_zero]⟩ := by
  obtain ⟨z, hz⟩ := lift_augAt S q x hx
  have hz' : S.support.d q z = 0 := by
    apply augAt_injective S (q + 1)
    change S.product.d q (augAt S q z) = 0
    rw [hz, closed]
  refine ⟨⟨z, hz'⟩, Subtype.ext (Prod.ext hz rfl)⟩

lemma augmentation_surjective (q : ℕ) : Function.Surjective (Hmap S.augmentation q) := by
  intro a
  obtain ⟨z, rfl⟩ := class_surjective S.total q a
  have closed : S.product.d q z.1.1 = 0 := congrArg Prod.fst z.2
  have hshift : S.delta q z.1.1 = prevDiff S.product q z.1.2 :=
    sub_eq_zero.mp (congrArg Prod.snd z.2)
  cases q with
  | zero =>
    have hz : z.1.2 = 0 := Subsingleton.elim (α := PUnit) _ _
    have hdelta : S.delta 0 z.1.1 = 0 := hshift
    obtain ⟨w, hw⟩ := lift_cycle S 0 z.1.1 hdelta closed
    refine ⟨hclass S.support 0 w, ?_⟩
    change hclass S.total 0 (cyclesMap S.augmentation 0 w) = hclass S.total 0 z
    rw [hw]
    exact congrArg (hclass S.total 0) (Subtype.ext (Prod.ext rfl hz.symm))
  | succ q =>
    obtain ⟨t, ht⟩ := delta_surjective S q z.1.2
    let x := z.1.1 - S.product.d q t
    have hx : S.delta (q + 1) x = 0 := by
      change S.delta (q + 1) (z.1.1 - S.product.d q t) = 0
      rw [map_sub, delta_d, ht, hshift]
      exact sub_self _
    have hclosed : S.product.d (q + 1) x = 0 := by
      change S.product.d (q + 1) (z.1.1 - S.product.d q t) = 0
      rw [map_sub, closed, S.product.square, sub_zero]
    obtain ⟨w, hw⟩ := lift_cycle S (q + 1) x hx hclosed
    refine ⟨hclass S.support (q + 1) w, ?_⟩
    change hclass S.total (q + 1) (cyclesMap S.augmentation (q + 1) w) = hclass S.total (q + 1) z
    rw [hw]
    apply (class_eq_iff _ _ _ _).mpr
    refine ⟨(-t, 0), Prod.ext ?_ ?_⟩
    · change S.product.d q (-t) = (z.1.1 - S.product.d q t) - z.1.1
      rw [map_neg]
      abel
    · change S.delta q (-t) - prevDiff S.product q 0 =
        0 - (show S.product.obj q from z.1.2)
      rw [map_zero, sub_zero, map_neg, ht, zero_sub]

lemma move_to_kernel (q : ℕ) (x : S.product.obj q) (y : Previous S.product q)
    (h : S.delta q x = prevDiff S.product q y) :
    ∃ w : S.product.obj q, S.delta q w = 0 ∧ S.product.d q w = S.product.d q x := by
  cases q with
  | zero => exact ⟨x, h, rfl⟩
  | succ q =>
    obtain ⟨v, hv⟩ := delta_surjective S q y
    refine ⟨x - S.product.d q v, ?_, ?_⟩
    · rw [map_sub, delta_d, hv, h]
      exact sub_self _
    · rw [map_sub, S.product.square, sub_zero]

lemma augmentation_injective (q : ℕ) : Function.Injective (Hmap S.augmentation q) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  intro a ha
  change Hmap S.augmentation q a = 0 at ha
  obtain ⟨z, rfl⟩ := class_surjective S.support q a
  change hclass S.total q (cyclesMap S.augmentation q z) = hclass S.total q 0 at ha
  obtain ⟨t, ht⟩ := (class_eq_iff S.total q _ _).mp ha
  apply AddSubgroup.mem_bot.mpr
  change hclass S.support q z = hclass S.support q 0
  apply (class_eq_iff _ _ _ _).mpr
  cases q with
  | zero =>
    have h : augAt S 0 z.1 = 0 := by
      have h' : (0 : S.product.obj 0) = augAt S 0 z.1 - 0 := congrArg Prod.fst ht
      simpa only [sub_zero] using h'.symm
    have hz : z.1 = 0 := augAt_injective S 0 h
    refine ⟨PUnit.unit, ?_⟩
    change (0 : S.support.obj 0) = z.1 - 0
    rw [hz, sub_zero]
  | succ q =>
    have ht' : S.total.d q t = (augAt S (q + 1) z.1, 0) := by
      exact ht.trans (sub_zero ((cyclesMap S.augmentation (q + 1) z).1 :
        S.total.obj (q + 1)))
    have htop : S.product.d q t.1 = augAt S (q + 1) z.1 := congrArg Prod.fst ht'
    have hsecond : S.delta q t.1 = prevDiff S.product q t.2 :=
      sub_eq_zero.mp (congrArg Prod.snd ht')
    obtain ⟨w, hw, hd⟩ := move_to_kernel S q t.1 t.2 hsecond
    obtain ⟨v, hv⟩ := lift_augAt S q w hw
    refine ⟨v, ?_⟩
    change S.support.d q v = z.1 - 0
    rw [sub_zero]
    apply augAt_injective S (q + 1)
    change S.product.d q (augAt S q v) = augAt S (q + 1) z.1
    rw [hv, hd, htop]

def previousAt : ∀ q, Previous S.product q → ∀ n, Previous (S.stage n) q
  | 0, _, _ => 0
  | _ + 1, x, n => x n

def assemblePrevious : ∀ q, (∀ n, Previous (S.stage n) q) → Previous S.product q
  | 0, _ => 0
  | _ + 1, x => x

lemma prevDiff_previousAt (q : ℕ) (x : Previous S.product q) (n : ℕ) :
    prevDiff (S.stage n) q (previousAt S q x n) = (prevDiff S.product q x) n := by
  cases q <;> rfl

lemma prevDiff_assemble (q : ℕ) (x : ∀ n, Previous (S.stage n) q) (n : ℕ) :
    (prevDiff S.product q (assemblePrevious S q x)) n = prevDiff (S.stage n) q (x n) := by
  cases q <;> rfl

lemma edge_is_compatible (q : ℕ) (a : H S.total q) :
    S.cohomologyDelta q (S.edge q a) = 0 := by
  obtain ⟨z, rfl⟩ := class_surjective S.total q a
  let c := cyclesMap S.zeroColumn q z
  have hc : S.delta q z.1.1 = prevDiff S.product q z.1.2 :=
    sub_eq_zero.mp (congrArg Prod.snd z.2)
  funext n
  change hclass (S.stage n) q (cyclesMap (S.evaluation n) q c) -
    hclass (S.stage n) q (cyclesMap (S.transition n) q (cyclesMap (S.evaluation (n + 1)) q c)) = 0
  apply sub_eq_zero.mpr
  apply (class_eq_iff _ _ _ _).mpr
  refine ⟨previousAt S q z.1.2 n, ?_⟩
  rw [prevDiff_previousAt, ← hc]
  rfl

def limitEdge (q : ℕ) : H S.total q →+ S.LimitH q :=
  (S.edge q).codRestrict _ (edge_is_compatible S q)

lemma limitEdge_surjective (q : ℕ) : Function.Surjective (limitEdge S q) := by
  classical
  intro a
  have hrep : ∀ n, ∃ z : Cycles (S.stage n) q, hclass (S.stage n) q z = a.1 n :=
    fun n => class_surjective (S.stage n) q (a.1 n)
  choose z hz using hrep
  have ht : ∀ n, ∃ y : Previous (S.stage n) q,
      prevDiff (S.stage n) q y = (z n).1 - (S.transition n).f q (z (n + 1)).1 := by
    intro n
    apply (class_eq_iff (S.stage n) q (z n) (cyclesMap (S.transition n) q (z (n + 1)))).mp
    change hclass (S.stage n) q (z n) =
      Hmap (S.transition n) q (hclass (S.stage (n + 1)) q (z (n + 1)))
    rw [hz, hz]
    exact sub_eq_zero.mp (congrFun a.2 n)
  choose y hy using ht
  let x : S.product.obj q := fun n => (z n).1
  let w : Previous S.product q := assemblePrevious S q y
  have hd : S.product.d q x = 0 := funext fun n => (z n).2
  have hw : S.delta q x = prevDiff S.product q w := by
    funext n
    rw [prevDiff_assemble]
    exact (hy n).symm
  let c : Cycles S.total q := ⟨(x, w), by
    change (S.product.d q x, S.delta q x - prevDiff S.product q w) = (0, 0)
    rw [hd, hw, sub_self]⟩
  refine ⟨hclass S.total q c, Subtype.ext (funext fun n => ?_)⟩
  change hclass (S.stage n) q (cyclesMap (S.evaluation n) q (cyclesMap S.zeroColumn q c)) = a.1 n
  exact (congrArg (hclass (S.stage n) q) (Subtype.ext rfl)).trans (hz n)

lemma edge_component (q n : ℕ) (a : H S.support q) :
    S.edge q (Hmap S.augmentation q a) n = Hmap (S.toStage n) q a := by
  obtain ⟨z, rfl⟩ := class_surjective S.support q a
  rfl

end OMA.P_mo_432216

theorem OMA.solution : type_of% @OMA.S_mo_432216.main := by
  intro S q
  open OMA.P_mo_432216 in
  exact ⟨⟨augmentation_injective S q, augmentation_surjective S q⟩,
    (limitEdge S q).comp (OMA.S_mo_432216.Hmap S.augmentation q),
    rfl, (limitEdge_surjective S q).comp (augmentation_surjective S q),
    fun n => AddMonoidHom.ext (edge_component S q n)⟩
