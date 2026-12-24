import OMAStatements.S_mo_432216

open OMA.S_mo_432216
namespace Roos
universe u
variable (S : Sections.{u}) (q : ℕ)

def diag : S.support.obj q →+ S.product.obj q :=
  AddMonoidHom.pi fun n => (S.toStage n).f q

lemma inj : Function.Injective (diag S q) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : (S.stage 0).obj q => z.val) (congrFun h 0))

lemma exactDiag (x : S.product.obj q) (h : S.delta q x = 0) :
    ∃ a, diag S q a = x := by
  have he (n : ℕ) : (x n).val = (x 0).val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hn : x n - (S.transition n).f q (x (n+1)) = 0 := congrFun h n
      exact (congrArg (fun z : (S.stage n).obj q => z.val) (sub_eq_zero.mp hn)).symm.trans ih
  have hz : S.restrictU.f q (x 0).val = 0 := by
    apply (S.glue q (fun _ => 0) (fun n => map_zero _)).unique
    · intro n
      rw [← he n]
      exact (x n).property
    · intro n
      exact map_zero _
  refine ⟨⟨(x 0).val, hz⟩, ?_⟩
  funext n
  exact Subtype.ext (he n).symm

lemma onto : Function.Surjective (S.delta q) := by
  intro y
  let t : ℕ → S.X.obj q := Nat.rec 0 (fun n a => a + (y n).val)
  have ht (n : ℕ) : t (n+1) = t n + (y n).val := rfl
  obtain ⟨a, ha, _⟩ := S.glue q (fun n => (S.restriction n).f q (t n)) (by
    intro n
    change (S.step n).f q ((S.restrictStage (n+1)).f q (S.restrictU.f q (t (n+1)))) = _
    rw [S.step_res]
    change (S.restriction n).f q (t (n+1)) = _
    rw [ht, map_add, show (S.restriction n).f q (y n).val = 0 from (y n).property, add_zero])
  obtain ⟨b, hb⟩ := S.liftSection q a
  refine ⟨fun n => ⟨b - t n, ?_⟩, ?_⟩
  · change (S.restriction n).f q (b - t n) = 0
    rw [map_sub, sub_eq_zero]
    change (S.restrictStage n).f q (S.restrictU.f q b) = _
    rw [hb]
    exact ha n
  · funext n
    apply Subtype.ext
    change b - t n - (b - t (n+1)) = (y n).val
    rw [ht]
    abel

variable {C : OMA.S_mo_432216.Complex.{u}} {i : ℕ}

abbrev cls (z : Cycles C i) : H C i := QuotientAddGroup.mk' (Boundaries C i) z

lemma trivialClass (z : Cycles C i) :
    cls z = 0 ↔ ∃ b, prevDiff C i b = z.val := by
  change (QuotientAddGroup.mk z : H C i) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  cases i with
  | zero =>
    constructor
    · intro h
      have e : z = 0 := h
      exact ⟨0, by rw [e, map_zero]; rfl⟩
    · rintro ⟨b, hb⟩
      exact show z = 0 from Subtype.ext hb.symm
  | succ i => rfl

lemma rep (x : H C i) : ∃ z : Cycles C i, cls z = x :=
  QuotientAddGroup.mk'_surjective _ x

lemma dprev (b : Previous C i) : C.d i (prevDiff C i b) = 0 := by
  cases i with
  | zero => exact map_zero _
  | succ i => exact C.square i b

lemma commDelta (x : S.product.obj q) :
    S.delta (q+1) (S.product.d q x) = S.product.d q (S.delta q x) := by
  funext n
  change (S.stage n).d q (x n) -
    (S.transition n).f (q+1) ((S.stage (n+1)).d q (x (n+1))) =
    (S.stage n).d q (x n - (S.transition n).f q (x (n+1)))
  rw [map_sub, (S.transition n).comm]

lemma reduceTotal (x : S.product.obj q) (y : Previous S.product q)
    (h : S.delta q x = prevDiff S.product q y) :
    ∃ (a : S.support.obj q) (b : Previous S.total q),
      prevDiff S.total q b = (show S.total.obj q from (x,y)) - S.augmentation.f q a := by
  cases q with
  | zero =>
    obtain ⟨a, ha⟩ := exactDiag S 0 x h
    refine ⟨a, 0, ?_⟩
    rw [map_zero, eq_comm, sub_eq_zero]
    exact Prod.ext ha.symm (Subsingleton.elim (α := PUnit) _ _)
  | succ q =>
    change S.product.obj q at y
    obtain ⟨c, hc⟩ := onto S q y
    change S.delta (q+1) x = S.product.d q y at h
    obtain ⟨a, ha⟩ := exactDiag S (q+1) (x - S.product.d q c) (by
      rw [map_sub, commDelta, hc, h, sub_self])
    refine ⟨a, (c, 0), Prod.ext ?_ ?_⟩
    · change S.product.d q c = x - diag S (q+1) a
      rw [ha, sub_sub_cancel]
    · change S.delta q c - prevDiff S.product q 0 = (y : S.product.obj q) - 0
      rw [hc, map_zero]

lemma comparison : Function.Bijective (Hmap S.augmentation q) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z, rfl⟩ := rep x
    change cls (cyclesMap S.augmentation q z) = 0 at hx
    obtain ⟨b, hb⟩ := (trivialClass _).mp hx
    apply (trivialClass _).mpr
    cases q with
    | zero =>
      refine ⟨0, ?_⟩
      rw [map_zero]
      apply inj S 0
      rw [map_zero]
      exact congrArg Prod.fst hb
    | succ q =>
      change S.total.obj q at b
      change S.total.d q b = S.augmentation.f (q+1) z.val at hb
      have h : S.delta q b.1 - prevDiff S.product q b.2 = 0 := congrArg Prod.snd hb
      obtain ⟨a,c,hc⟩ := reduceTotal S q b.1 b.2 (sub_eq_zero.mp h)
      have hd := dprev c
      change prevDiff S.total q c = b - S.augmentation.f q a at hc
      rw [hc, map_sub, hb, ← S.augmentation.comm, sub_eq_zero] at hd
      exact ⟨a, inj S (q+1) (congrArg Prod.fst hd.symm)⟩
  · intro x
    obtain ⟨z, rfl⟩ := rep x
    obtain ⟨a,b,hb⟩ := reduceTotal S q z.val.1 z.val.2
      (sub_eq_zero.mp (congrArg Prod.snd (show S.total.d q z.val = 0 from z.property)))
    change prevDiff S.total q b = z.val - S.augmentation.f q a at hb
    have ha : S.support.d q a = 0 := by
      apply inj S (q+1)
      rw [map_zero]
      have h := dprev b
      rw [hb, map_sub, show S.total.d q z.val = 0 from z.property,
        ← S.augmentation.comm, zero_sub, neg_eq_zero] at h
      exact congrArg Prod.fst h
    let w : Cycles S.support q := ⟨a, ha⟩
    refine ⟨cls w, ?_⟩
    change cls (cyclesMap S.augmentation q w) = cls z
    symm
    apply sub_eq_zero.mp
    unfold cls
    rw [← map_sub]
    exact (trivialClass _).mpr ⟨b,hb⟩

lemma edgeLift (v : S.LimitH q) : ∃ t, S.edge q t = v.val := by
  choose z hz using fun n => rep (v.val n)
  have h (n : ℕ) : ∃ b, prevDiff (S.stage n) q b =
      (z n).val - (S.transition n).f q (z (n+1)).val := by
    have e : v.val n - Hmap (S.transition n) q (v.val (n+1)) = 0 :=
      congrFun (show S.cohomologyDelta q v.val = 0 from v.property) n
    rw [← hz n, ← hz (n+1)] at e
    change cls (z n) - cls (cyclesMap (S.transition n) q (z (n+1))) = 0 at e
    unfold cls at e
    rw [← map_sub] at e
    exact (trivialClass _).mp e
  choose b hb using h
  let x : S.product.obj q := fun n => (z n).val
  have hex : ∃ y, prevDiff S.product q y = S.delta q x := by
    unfold x
    cases q with
    | zero => exact ⟨0, funext hb⟩
    | succ q => exact ⟨fun n => b n, funext hb⟩
  obtain ⟨y, hy⟩ := hex
  have ht : S.total.d q (x,y) = 0 := by
    apply Prod.ext
    · exact funext fun n => (z n).property
    · exact sub_eq_zero.mpr hy.symm
  exact ⟨cls (C := S.total) (i := q) ⟨(x,y), ht⟩, funext hz⟩

lemma components (n : ℕ) (x : H S.support q) :
    S.edge q (Hmap S.augmentation q x) n = Hmap (S.toStage n) q x := by
  obtain ⟨z, rfl⟩ := rep x
  rfl

lemma compatible (x : H S.support q) :
    S.edge q (Hmap S.augmentation q x) ∈ S.LimitH q := by
  obtain ⟨z, rfl⟩ := rep x
  change S.cohomologyDelta q _ = 0
  funext n
  exact sub_self (Hmap (S.toStage n) q (cls z))

end Roos

theorem OMA.solution : type_of% @OMA.S_mo_432216.main := by
  intro S q
  have bij := Roos.comparison S q
  let g : H S.support q →+ S.LimitH q :=
    ((S.edge q).comp (Hmap S.augmentation q)).codRestrict _ (Roos.compatible S q)
  refine ⟨bij, g, rfl, ?_, ?_⟩
  · intro v
    obtain ⟨t, ht⟩ := Roos.edgeLift S q v
    obtain ⟨x, rfl⟩ := bij.2 t
    exact ⟨x, Subtype.ext ht⟩
  · intro n
    exact AddMonoidHom.ext (Roos.components S q n)
