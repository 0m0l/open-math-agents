import OMAStatements.S_mo_351894

/-
Crux. For every universe u, all ordinals length and δ in Ordinal.{u},
all I J : Iteration length satisfying isIteration and starting at premice,
and all a b : Set.Iic length with a.val + δ = b.val + δ = length, assume
(I.stage a).carrier ⊆ (J.stage b).carrier and assume that for every
x ∈ (I.stage a).carrier, x ∈ (I.stage a).measure ↔ x ∈ (J.stage b).measure.
Writing t for the last index, there exists a map
f : Carrier (I.stage t) → Carrier (J.stage t) such that
  • for all x y : Carrier (I.stage t), x.val ∈ y.val → (f x).val ∈ (f y).val;
  • for all c : Carrier (J.stage b), if c.val is transitive and
    (I.stage a).carrier ⊆ c.val, then for all x : Carrier (I.stage t),
    (f x).val ∈ (J.embed b t c).val.
-/

namespace OMA.Mo351894

open FirstOrder S_mo_351894

universe u v w

private theorem level_zero (F : ZFSet.{u}) : constructibleLevel F 0 = ∅ := by
  unfold constructibleLevel
  rw [Ordinal.limitRecOn_zero]

private theorem level_succ (F : ZFSet.{u}) (a : Ordinal.{u}) :
    constructibleLevel F (a + 1) = definableSubsets F (constructibleLevel F a) := by
  exact Ordinal.limitRecOn_succ (motive := fun _ : Ordinal.{u} => ZFSet.{u}) a ∅
    (fun _ L => definableSubsets F L)
    (fun δ _ earlier => ZFSet.sUnion (ZFSet.range fun i : δ.ToType =>
      earlier i.toOrd.1 i.toOrd.2))

private theorem mem_level_limit {F x : ZFSet.{u}} {a : Ordinal.{u}}
    (ha : Order.IsSuccLimit a) :
    x ∈ constructibleLevel F a ↔ ∃ b < a, x ∈ constructibleLevel F b := by
  unfold constructibleLevel
  rw [Ordinal.limitRecOn_limit _ _ _ _ ha, ZFSet.mem_sUnion]
  constructor
  · rintro ⟨L, hL, hx⟩
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hL
    exact ⟨i.toOrd.1, i.toOrd.2, hx⟩
  · rintro ⟨b, hb, hx⟩
    let e : a.ToType ≃o Set.Iio a := Ordinal.ToType.mk.symm
    obtain ⟨i, hi⟩ := e.surjective ⟨b, hb⟩
    refine ⟨_, ZFSet.mem_range.mpr ⟨i, rfl⟩, ?_⟩
    change i.toOrd = (⟨b, hb⟩ : Set.Iio a) at hi
    simpa only [hi] using hx

private theorem subset_of_definable {F L X : ZFSet.{u}}
    (h : X ∈ definableSubsets F L) : X ⊆ L :=
  ZFSet.mem_powerset.mp (ZFSet.mem_sep.mp h).1

private theorem definable_self (F L : ZFSet.{u}) : L ∈ definableSubsets F L := by
  apply ZFSet.mem_sep.mpr
  refine ⟨ZFSet.mem_powerset.mpr (fun _ h => h), 0, ⊤, Fin.elim0, ?_⟩
  intro x
  simp [x.2]

private theorem definable_of_mem {F L X : ZFSet.{u}} (ht : L.IsTransitive)
    (h : X ∈ L) : X ∈ definableSubsets F L := by
  let φ : (setLanguage Unit).Formula (Fin 2) :=
    (FirstOrder.Language.Relations.boundedFormula (L := setLanguage Unit)
      SetRelation.mem ![FirstOrder.Language.Term.var (.inl 0),
        FirstOrder.Language.Term.var (.inl 1)])
  apply ZFSet.mem_sep.mpr
  refine ⟨ZFSet.mem_powerset.mpr (ht X h), 1, φ, (fun _ => ⟨X, h⟩), ?_⟩
  intro x
  rfl

private theorem level_transitive (F : ZFSet.{u}) (a : Ordinal.{u}) :
    (constructibleLevel F a).IsTransitive := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [level_zero]; simp
  | add_one a ih =>
    rw [level_succ]
    intro X hX x hx
    exact definable_of_mem ih (subset_of_definable hX hx)
  | limit a ha ih =>
    intro X hX x hx
    obtain ⟨b, hb, hX⟩ := (mem_level_limit ha).mp hX
    exact (mem_level_limit ha).mpr ⟨b, hb, ih b hb X hX hx⟩

private theorem level_mono (F : ZFSet.{u}) :
    Monotone (constructibleLevel F) := by
  intro a b hab
  induction b using Ordinal.limitRecOn with
  | zero =>
    have h : a = 0 := le_antisymm hab zero_le
    subst a
    exact fun _ h => h
  | add_one b ih =>
    rw [level_succ]
    rcases lt_or_eq_of_le hab with h | h
    · intro x hx
      apply definable_of_mem (level_transitive F b)
      exact (ih (Order.lt_succ_iff.mp h)) hx
    · subst a
      rw [level_succ]
  | limit b hb _ =>
    rcases lt_or_eq_of_le hab with h | h
    · exact fun x hx => (mem_level_limit hb).mpr ⟨a, h, hx⟩
    · subst a
      exact fun _ h => h

private theorem level_mem {F : ZFSet.{u}} {a b : Ordinal.{u}} (h : a < b) :
    constructibleLevel F a ∈ constructibleLevel F b := by
  have hh : a + 1 ≤ b := Order.succ_le_of_lt h
  apply level_mono F hh
  rw [level_succ]
  exact definable_self F _

private theorem premouse_amenable {M : Mouse.{u}} (hM : isPremouse M) :
    ∀ a ∈ M.carrier, a ∩ M.measure ∈ M.carrier := by
  obtain ⟨ζ, hζ⟩ := hM.2.2
  have hlim : Order.IsSuccLimit ζ := by
    have hω := hM.1.2.1
    have hins := hM.1.2.2.1
    rw [hζ] at hω hins
    induction ζ using Ordinal.limitRecOn with
    | zero => simpa [level_zero] using hω
    | add_one b ih =>
      rw [level_succ] at hins
      let L := constructibleLevel M.measure b
      have hL : L ∈ definableSubsets M.measure L := definable_self _ _
      have hsingle := hins L hL L hL
      have hself : L ∈ L := subset_of_definable hsingle (by simp)
      exact ((ZFSet.rank_lt_of_mem hself).false).elim
    | limit b hb ih => exact hb
  intro a ha
  rw [hζ] at ha ⊢
  obtain ⟨b, hb, ha⟩ := (mem_level_limit hlim).mp ha
  apply level_mono M.measure (Order.succ_le_of_lt hb)
  change a ∩ M.measure ∈ constructibleLevel M.measure (b + 1)
  rw [level_succ]
  let L := constructibleLevel M.measure b
  let φ : (setLanguage Unit).Formula (Fin 2) :=
    (Language.Relations.boundedFormula (L := setLanguage Unit) SetRelation.mem
      ![Language.Term.var (.inl 0), Language.Term.var (.inl 1)]) ⊓
    (Language.Relations.boundedFormula (L := setLanguage Unit) (SetRelation.predicate ())
      ![Language.Term.var (.inl 0)])
  apply ZFSet.mem_sep.mpr
  refine ⟨ZFSet.mem_powerset.mpr (fun _ hx => level_transitive _ _ a ha
    (ZFSet.mem_inter.mp hx).1), 1, φ, (fun _ => ⟨a, ha⟩), ?_⟩
  intro x
  letI : (setLanguage Unit).Structure {v : ZFSet.{u} // v ∈ L} :=
    setStructure L (fun _ : Unit => M.measure.toSet)
  change x.1 ∈ a ∩ M.measure ↔ φ.Realize (Fin.cons x (fun _ => ⟨a, ha⟩))
  dsimp only [φ]
  rw [ZFSet.mem_inter, Language.Formula.realize_inf] <;> rfl

private def castCarrier {M N : Mouse.{u}} (h : M = N) (x : Carrier M) : Carrier N :=
  ⟨x.1, h ▸ x.2⟩

private theorem castCarrier_val {M N : Mouse.{u}} (h : M = N) (x : Carrier M) :
    (castCarrier h x).1 = x.1 := rfl

private theorem castCarrier_surjective {M N : Mouse.{u}} (h : M = N) :
    Function.Surjective (castCarrier h) := by
  subst N
  intro x
  exact ⟨x, rfl⟩

private theorem mouse_eq {M N : Mouse.{u}} (hc : M.carrier = N.carrier)
    (hm : M.measure = N.measure) (hk : M.critical = N.critical) : M = N := by
  cases M
  cases N
  congr

private theorem presentation_eq {M N : Mouse.{u}} {X : Type (u + 1)}
    (p : X → Carrier M) (q : X → Carrier N)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hmem : ∀ x y, (p x).1 ∈ (p y).1 ↔ (q x).1 ∈ (q y).1)
    (hmeasure : ∀ x, (p x).1 ∈ M.measure ↔ (q x).1 ∈ N.measure)
    (hcritical : ∃ x, (p x).1 = M.critical ∧ (q x).1 = N.critical) :
    M = N ∧ ∀ x, (p x).1 = (q x).1 := by
  have hvalAux : ∀ a : ZFSet.{u}, ∀ i, (p i).1 = a → (p i).1 = (q i).1 := by
    intro a
    induction a using ZFSet.mem_wf.induction with
    | h a ih =>
      intro i hi
      apply ZFSet.ext
      intro x
      constructor
      · intro hx
        obtain ⟨j, hj⟩ := hp ⟨x, M.transitive (p i).1 (p i).2 hx⟩
        have hj' : (p j).1 = x := congrArg Subtype.val hj
        have h := ih x (hi ▸ hx) j hj'
        rw [← hj', h]
        apply (hmem j i).mp
        rwa [hj']
      · intro hx
        obtain ⟨j, hj⟩ := hq ⟨x, N.transitive (q i).1 (q i).2 hx⟩
        have hj' : (q j).1 = x := congrArg Subtype.val hj
        have hpj : (p j).1 ∈ (p i).1 := (hmem j i).mpr (hj' ▸ hx)
        have h := ih (p j).1 (hi ▸ hpj) j rfl
        rwa [h, hj'] at hpj
  have hval (i : X) := hvalAux (p i).1 i rfl
  refine ⟨mouse_eq ?_ ?_ ?_, hval⟩
  · apply ZFSet.ext
    intro a
    constructor
    · intro ha
      obtain ⟨i, hi⟩ := hp ⟨a, ha⟩
      rw [← show (p i).1 = a from congrArg Subtype.val hi, hval]
      exact (q i).2
    · intro ha
      obtain ⟨i, hi⟩ := hq ⟨a, ha⟩
      rw [← show (q i).1 = a from congrArg Subtype.val hi, ← hval]
      exact (p i).2
  · apply ZFSet.ext
    intro a
    constructor
    · intro ha
      obtain ⟨i, hi⟩ := hp ⟨a, M.measure_subset ha⟩
      have he : (p i).1 = a := congrArg Subtype.val hi
      have hq' := (hmeasure i).mp (he ▸ ha)
      rwa [← hval, he] at hq'
    · intro ha
      obtain ⟨i, hi⟩ := hq ⟨a, N.measure_subset ha⟩
      have he : (q i).1 = a := congrArg Subtype.val hi
      have hp' := (hmeasure i).mpr (he ▸ ha)
      rwa [hval, he] at hp'
  · obtain ⟨i, hpi, hqi⟩ := hcritical
    exact hpi.symm.trans ((hval i).trans hqi)

private theorem ultrapower_unique {M N P : Mouse.{u}}
    {j : Carrier M → Carrier N} {k : Carrier M → Carrier P}
    (hj : isUltrapower M N j) (hk : isUltrapower M P k)
    (hjcrit : (j ⟨M.critical, M.critical_mem⟩).1 = N.critical)
    (hkcrit : (k ⟨M.critical, M.critical_mem⟩).1 = P.critical) :
    N = P ∧ ∀ x, (j x).1 = (k x).1 := by
  obtain ⟨p, hp, _, hpm, hpu, hpc, hpf⟩ := hj
  obtain ⟨q, hq, _, hqm, hqu, hqc, _⟩ := hk
  obtain ⟨he, hval⟩ := presentation_eq p q hp hq
    (fun f g => (hpm f g).trans (hqm f g).symm)
    (fun f => (hpu f).trans (hqu f).symm) (by
      let c : Carrier M := ⟨M.critical, M.critical_mem⟩
      obtain ⟨f, hf⟩ := hpf c
      exact ⟨f, (congrArg Subtype.val (hpc c f hf)).symm.trans hjcrit,
        (congrArg Subtype.val (hqc c f hf)).symm.trans hkcrit⟩)
  refine ⟨he, fun x => ?_⟩
  obtain ⟨f, hf⟩ := hpf x
  rw [hpc x f hf, hqc x f hf, hval]

private theorem ultrapower_unique_cast {M M' N P : Mouse.{u}}
    {j : Carrier M → Carrier N} {k : Carrier M' → Carrier P}
    (h : M = M') (hj : isUltrapower M N j) (hk : isUltrapower M' P k)
    (hjcrit : (j ⟨M.critical, M.critical_mem⟩).1 = N.critical)
    (hkcrit : (k ⟨M'.critical, M'.critical_mem⟩).1 = P.critical) :
    N = P ∧ ∀ x, (j x).1 = (k (castCarrier h x)).1 := by
  subst M'
  exact ultrapower_unique hj hk hjcrit hkcrit

private theorem iteration_unique {length : Ordinal.{u}} {I J : Iteration length}
    (hi : isIteration I) (hj : isIteration J)
    (hz : I.stage ⟨0, Set.mem_Iic.mpr zero_le⟩ = J.stage ⟨0, Set.mem_Iic.mpr zero_le⟩) :
    ∀ b : Set.Iic length, ∃ h : I.stage b = J.stage b,
      ∀ a (hab : a ≤ b) (x : Carrier (I.stage a))
        (ha : I.stage a = J.stage a),
        (I.embed a b x).1 = (J.embed a b (castCarrier ha x)).1 := by
  have hUnique (b : Ordinal.{u}) : ∀ hb : b ∈ Set.Iic length,
      ∃ h : I.stage ⟨b, hb⟩ = J.stage ⟨b, hb⟩,
        ∀ a (hab : a ≤ (⟨b, hb⟩ : Set.Iic length)) (x : Carrier (I.stage a))
          (ha : I.stage a = J.stage a),
          (I.embed a ⟨b, hb⟩ x).1 = (J.embed a ⟨b, hb⟩ (castCarrier ha x)).1 := by
    induction b using Ordinal.limitRecOn with
    | zero =>
      intro hb
      refine ⟨hz, fun a ha x h => ?_⟩
      have he : a = ⟨0, hb⟩ := Subtype.ext (le_antisymm ha zero_le)
      subst a
      rw [hi.1, hj.1]
      rfl
    | add_one c ih =>
      intro hb
      let a : Set.Iic length := ⟨c, Set.mem_Iic.mpr
        ((Order.le_succ c).trans (Set.mem_Iic.mp hb))⟩
      let b : Set.Iic length := ⟨c + 1, hb⟩
      have hab : a ≤ b := Order.le_succ c
      obtain ⟨ha, haMap⟩ := ih a.2
      have hI := hi.2.2.2.1 a b rfl
      have hJ := hj.2.2.2.1 a b rfl
      have hStep : I.stage b = J.stage b ∧
          ∀ x, (I.embed a b x).1 = (J.embed a b (castCarrier ha x)).1 := by
        exact ultrapower_unique_cast ha hI hJ
          (hi.2.2.1 a b hab).2.2.2 (hj.2.2.1 a b hab).2.2.2
      refine ⟨hStep.1, fun d hdb x hd => ?_⟩
      rcases lt_or_eq_of_le hdb with hdb | rfl
      · have hdb' : d.1 < Order.succ c := hdb
        have hda' : d.1 ≤ c := Order.lt_succ_iff.mp hdb'
        have hda : d ≤ a := hda'
        rw [← hi.2.1 d a b hda hab, ← hj.2.1 d a b hda hab, hStep.2]
        exact congrArg (fun y => (J.embed a b y).1) (Subtype.ext (haMap d hda x hd))
      · rw [hi.1, hj.1]
        rfl
    | limit c hc ih =>
      intro hb
      let b : Set.Iic length := ⟨c, hb⟩
      have prev (a : Set.Iic length) (ha : a < b) := ih a.1 ha a.2
      let X := Σ a : {a : Set.Iic length // a < b}, Carrier (I.stage a.1)
      let p (x : X) : Carrier (I.stage b) := I.embed x.1.1 b x.2
      let q (x : X) : Carrier (J.stage b) :=
        J.embed x.1.1 b (castCarrier (prev x.1.1 x.1.2).choose x.2)
      have hp : Function.Surjective p := by
        intro y
        obtain ⟨a, ha, x, rfl⟩ := hi.2.2.2.2 b hc y
        exact ⟨⟨⟨a, ha⟩, x⟩, rfl⟩
      have hq : Function.Surjective q := by
        intro y
        obtain ⟨a, ha, x, rfl⟩ := hj.2.2.2.2 b hc y
        obtain ⟨z, hz⟩ := castCarrier_surjective (prev a ha).choose x
        exact ⟨⟨⟨a, ha⟩, z⟩, congrArg (J.embed a b) hz⟩
      have hmem (x y : X) : (p x).1 ∈ (p y).1 ↔ (q x).1 ∈ (q y).1 := by
        let a := x.1.1
        let d := y.1.1
        let m := max a d
        have ham : a ≤ m := le_max_left ..
        have hdm : d ≤ m := le_max_right ..
        have hmb : m < b := max_lt x.1.2 y.1.2
        have haEq := (prev m hmb).choose_spec a ham x.2 (prev a x.1.2).choose
        have hdEq := (prev m hmb).choose_spec d hdm y.2 (prev d y.1.2).choose
        dsimp [p, q]
        rw [← hi.2.1 a m b ham hmb.le, ← hi.2.1 d m b hdm hmb.le,
          ← hj.2.1 a m b ham hmb.le, ← hj.2.1 d m b hdm hmb.le,
          (hi.2.2.1 m b hmb.le).2.1, (hj.2.2.1 m b hmb.le).2.1, haEq, hdEq]
      have hmeasure (x : X) : (p x).1 ∈ (I.stage b).measure ↔
          (q x).1 ∈ (J.stage b).measure := by
        dsimp [p, q]
        rw [(hi.2.2.1 x.1.1 b x.1.2.le).2.2.1,
          (hj.2.2.1 x.1.1 b x.1.2.le).2.2.1, castCarrier_val,
          congrArg Mouse.measure (prev x.1.1 x.1.2).choose]
      have hcritical : ∃ x, (p x).1 = (I.stage b).critical ∧
          (q x).1 = (J.stage b).critical := by
        let a : Set.Iic length := ⟨0, Set.mem_Iic.mpr zero_le⟩
        have ha : a < b := hc.bot_lt
        let x : Carrier (I.stage a) := ⟨(I.stage a).critical, (I.stage a).critical_mem⟩
        have he : castCarrier (prev a ha).choose x =
            ⟨(J.stage a).critical, (J.stage a).critical_mem⟩ := by
          apply Subtype.ext
          change (I.stage a).critical = (J.stage a).critical
          rw [(prev a ha).choose]
        refine ⟨⟨⟨a, ha⟩, x⟩, (hi.2.2.1 a b ha.le).2.2.2, ?_⟩
        change (J.embed a b (castCarrier (prev a ha).choose x)).1 = _
        rw [he]
        exact (hj.2.2.1 a b ha.le).2.2.2
      obtain ⟨he, hval⟩ := presentation_eq p q hp hq hmem hmeasure hcritical
      refine ⟨he, fun a ha x hA => ?_⟩
      rcases lt_or_eq_of_le ha with h | rfl
      · exact hval ⟨⟨a, h⟩, x⟩
      · rw [hi.1, hj.1]
        rfl
  exact fun b => hUnique b.1 b.2

private def initialIndex {a b : Ordinal.{u}} (h : a ≤ b) (x : Set.Iic a) : Set.Iic b :=
  ⟨x.1, Set.mem_Iic.mpr ((Set.mem_Iic.mp x.2).trans h)⟩

private def initialIteration {a b : Ordinal.{u}} (I : Iteration b) (h : a ≤ b) :
    Iteration a where
  stage x := I.stage (initialIndex h x)
  embed x y := I.embed (initialIndex h x) (initialIndex h y)

private theorem initialIteration_valid {a b : Ordinal.{u}} {I : Iteration b}
    (hI : isIteration I) (h : a ≤ b) : isIteration (initialIteration I h) := by
  refine ⟨fun x => hI.1 (initialIndex h x), ?_, ?_, ?_, ?_⟩
  · exact fun x y z hxy hyz => hI.2.1 (initialIndex h x) (initialIndex h y)
      (initialIndex h z) hxy hyz
  · exact fun x y hxy => hI.2.2.1 (initialIndex h x) (initialIndex h y) hxy
  · exact fun x y hxy => hI.2.2.2.1 (initialIndex h x) (initialIndex h y) hxy
  · intro y hy x
    obtain ⟨z, hz, w, hw⟩ := hI.2.2.2.2 (initialIndex h y) hy x
    have hz' : z.1 < y.1 := hz
    let z' : Set.Iic a := ⟨z.1, Set.mem_Iic.mpr (hz'.le.trans (Set.mem_Iic.mp y.2))⟩
    exact ⟨z', hz, w, hw⟩

private theorem stage_eq_of_iteratesAt {a b : Ordinal.{u}} {I : Iteration b}
    {M A : Mouse.{u}} (hI : isIteration I)
    (h0 : I.stage ⟨0, Set.mem_Iic.mpr zero_le⟩ = M)
    (ha : a ≤ b) (hA : iteratesAt M A a) :
    I.stage ⟨a, Set.mem_Iic.mpr ha⟩ = A := by
  obtain ⟨J, hJ, hJ0, hJa⟩ := hA
  have hh : (initialIteration I ha).stage ⟨0, Set.mem_Iic.mpr zero_le⟩ =
      J.stage ⟨0, Set.mem_Iic.mpr zero_le⟩ := h0.trans hJ0.symm
  exact (iteration_unique (initialIteration_valid hI ha) hJ hh
    ⟨a, Set.mem_Iic.mpr le_rfl⟩).choose.trans hJa

private theorem rank_le_of_mem_map {A B : Mouse.{u}} (f : Carrier A → Carrier B)
    (hmem : ∀ x y, x.1 ∈ y.1 → (f x).1 ∈ (f y).1) :
    ∀ x : Carrier A, x.1.rank ≤ (f x).1.rank := by
  have aux (x : ZFSet.{u}) : ∀ hx : x ∈ A.carrier, x.rank ≤ (f ⟨x, hx⟩).1.rank := by
    induction x using ZFSet.inductionOn with
    | h x ih =>
      intro hx
      apply ZFSet.rank_le_iff.mpr
      intro y hy
      have hyA := A.transitive x hx hy
      exact (ih y hy hyA).trans_lt (ZFSet.rank_lt_of_mem (hmem ⟨y, hyA⟩ ⟨x, hx⟩ hy))
  intro x
  exact aux x.1 x.2

private theorem carrier_rank_le_of_mem_map {A B : Mouse.{u}} (f : Carrier A → Carrier B)
    (hmem : ∀ x y, x.1 ∈ y.1 → (f x).1 ∈ (f y).1) :
    A.carrier.rank ≤ B.carrier.rank := by
  apply ZFSet.rank_le_iff.mpr
  intro x hx
  exact (rank_le_of_mem_map f hmem ⟨x, hx⟩).trans_lt (ZFSet.rank_lt_of_mem (f ⟨x, hx⟩).2)

private theorem carrier_rank_lt_of_bounded_map {A B : Mouse.{u}} (f : Carrier A → Carrier B)
    (hmem : ∀ x y, x.1 ∈ y.1 → (f x).1 ∈ (f y).1)
    (bound : Carrier B) (hbound : ∀ x, (f x).1 ∈ bound.1) :
    A.carrier.rank < B.carrier.rank := by
  apply LE.le.trans_lt _ (ZFSet.rank_lt_of_mem bound.2)
  apply ZFSet.rank_le_iff.mpr
  intro x hx
  exact (rank_le_of_mem_map f hmem ⟨x, hx⟩).trans_lt (ZFSet.rank_lt_of_mem (hbound ⟨x, hx⟩))

-- Bounded formulas and closure under definable set operations.
private abbrev Pure := setLanguage Empty

private inductive BForm : Type v → Type (v + 1)
  | bot : BForm α
  | eq : α → α → BForm α
  | mem : α → α → BForm α
  | imp : BForm α → BForm α → BForm α
  | all : α → BForm (Option α) → BForm α

private def BForm.holds : BForm α → (α → ZFSet.{u}) → Prop
  | .bot, _ => False
  | .eq a b, e => e a = e b
  | .mem a b, e => e a ∈ e b
  | .imp p q, e => p.holds e → q.holds e
  | .all a p, e => ∀ x ∈ e a, p.holds (fun i => i.elim x e)

private def BForm.neg (p : BForm α) : BForm α := p.imp .bot

private def BForm.conj (p q : BForm α) : BForm α := (p.imp q.neg).neg

private def BForm.disj (p q : BForm α) : BForm α := p.neg.imp q

private def BForm.ex (a : α) (p : BForm (Option α)) : BForm α := (BForm.all a p.neg).neg

@[simp] private theorem BForm.holds_conj (p q : BForm α) (e : α → ZFSet.{u}) :
    (p.conj q).holds e ↔ p.holds e ∧ q.holds e := by
  classical
  simp [conj, neg, holds]

@[simp] private theorem BForm.holds_disj (p q : BForm α) (e : α → ZFSet.{u}) :
    (p.disj q).holds e ↔ p.holds e ∨ q.holds e := by
  classical
  change (¬ p.holds e → q.holds e) ↔ _
  tauto

@[simp] private theorem BForm.holds_ex (a : α) (p : BForm (Option α)) (e : α → ZFSet.{u}) :
    (p.ex a).holds e ↔ ∃ x ∈ e a, p.holds (fun i => i.elim x e) := by
  classical
  simp [ex, neg, holds]

private def optionToSum : Option α → α ⊕ Unit
  | none => .inr ()
  | some a => .inl a

private def pureMem (a b : α) : Pure.Formula α :=
  Language.Relations.boundedFormula (L := Pure) SetRelation.mem
    ![Language.Term.var (.inl a), Language.Term.var (.inl b)]

private def pureEq (a b : α) : Pure.Formula α :=
  (Language.Term.var a : Pure.Term α).equal (Language.Term.var b)

private noncomputable def pureAll (p : Pure.Formula (Option α)) : Pure.Formula α :=
  (p.relabel optionToSum).iAlls Unit

private noncomputable def pureEx (p : Pure.Formula (Option α)) : Pure.Formula α :=
  (p.relabel optionToSum).iExs Unit

section Realize

variable {A : ZFSet.{u}}

local instance : Pure.Structure {x : ZFSet.{u} // x ∈ A} :=
  setStructure A (fun p : Empty => nomatch p)

@[simp] private theorem realize_pureMem (a b : α) (e : α → {x // x ∈ A}) :
    (pureMem a b).Realize e ↔ (e a).1 ∈ (e b).1 := Iff.rfl

@[simp] private theorem realize_pureEq (a b : α) (e : α → {x // x ∈ A}) :
    (pureEq a b).Realize e ↔ (e a).1 = (e b).1 := by
  change e a = e b ↔ (e a).1 = (e b).1
  exact Subtype.ext_iff

@[simp] private theorem realize_pureAll (p : Pure.Formula (Option α)) (e : α → {x // x ∈ A}) :
    (pureAll p).Realize e ↔ ∀ x : {x // x ∈ A}, p.Realize (fun i => i.elim x e) := by
  rw [pureAll, Language.Formula.realize_iAlls]
  have h (v : Unit → {x // x ∈ A}) : Sum.elim e v ∘ optionToSum = fun i => i.elim (v ()) e := by
    funext i
    cases i <;> rfl
  simp only [Language.Formula.realize_relabel, h]
  exact ⟨fun hp x => hp (fun _ => x), fun hp v => hp (v ())⟩

@[simp] private theorem realize_pureEx (p : Pure.Formula (Option α)) (e : α → {x // x ∈ A}) :
    (pureEx p).Realize e ↔ ∃ x : {x // x ∈ A}, p.Realize (fun i => i.elim x e) := by
  rw [pureEx, Language.Formula.realize_iExs]
  have h (v : Unit → {x // x ∈ A}) : Sum.elim e v ∘ optionToSum = fun i => i.elim (v ()) e := by
    funext i
    cases i <;> rfl
  simp only [Language.Formula.realize_relabel, h]
  exact ⟨fun ⟨v, hv⟩ => ⟨v (), hv⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩

private noncomputable def BForm.formula : BForm α → Pure.Formula α
  | .bot => ⊥
  | .eq a b => pureEq a b
  | .mem a b => pureMem a b
  | .imp p q => p.formula.imp q.formula
  | .all a p => pureAll ((pureMem none (some a)).imp p.formula)

private theorem BForm.realize_formula (hA : A.IsTransitive) (p : BForm α) :
    ∀ e : α → {x // x ∈ A}, p.formula.Realize e ↔ p.holds (fun i => (e i).1) := by
  induction p with
  | bot => intro e; rfl
  | eq a b => exact realize_pureEq a b
  | mem a b => exact realize_pureMem a b
  | imp p q hp hq =>
    intro e
    simp [formula, holds, Language.Formula.realize_imp, hp, hq]
  | all a p hp =>
    intro e
    have hf (x : {x // x ∈ A}) : (fun i : Option _ => (i.elim x e).1) =
        fun i : Option _ => i.elim x.1 (fun j => (e j).1) := by
      funext i
      cases i <;> rfl
    simp only [formula, realize_pureAll, Language.Formula.realize_imp, realize_pureMem,
      Option.elim_none, Option.elim_some, hp, hf, holds]
    exact ⟨fun h x hx => h ⟨x, hA _ (e a).2 hx⟩ hx, fun h x hx => h x.1 hx⟩

end Realize

private def BDef {α : Type} (P : (α → ZFSet.{u}) → Prop) : Prop :=
  ∃ p : BForm α, ∀ e, p.holds e ↔ P e

private theorem BDef.iff {P Q : (α → ZFSet.{u}) → Prop} (h : BDef P)
    (he : ∀ e, P e ↔ Q e) : BDef Q := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun e => (hp e).trans (he e)⟩

private theorem BDef.eq (a b : α) : BDef (fun e : α → ZFSet.{u} => e a = e b) :=
  ⟨.eq a b, fun _ => Iff.rfl⟩

private theorem BDef.mem (a b : α) : BDef (fun e : α → ZFSet.{u} => e a ∈ e b) :=
  ⟨.mem a b, fun _ => Iff.rfl⟩

private theorem BDef.neg {P : (α → ZFSet.{u}) → Prop} (h : BDef P) : BDef (fun e => ¬ P e) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.neg, fun e => not_congr (hp e)⟩

private theorem BDef.conj {P Q : (α → ZFSet.{u}) → Prop} (hP : BDef P) (hQ : BDef Q) :
    BDef (fun e => P e ∧ Q e) := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  exact ⟨p.conj q, fun e => (p.holds_conj q e).trans (and_congr (hp e) (hq e))⟩

private theorem BDef.disj {P Q : (α → ZFSet.{u}) → Prop} (hP : BDef P) (hQ : BDef Q) :
    BDef (fun e => P e ∨ Q e) := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  exact ⟨p.disj q, fun e => (p.holds_disj q e).trans (or_congr (hp e) (hq e))⟩

private theorem BDef.imp {P Q : (α → ZFSet.{u}) → Prop} (hP : BDef P) (hQ : BDef Q) :
    BDef (fun e => P e → Q e) := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  exact ⟨p.imp q, fun e => imp_congr (hp e) (hq e)⟩

private theorem BDef.all (a : α) {P : ZFSet.{u} → (α → ZFSet.{u}) → Prop}
    (h : BDef (fun e => P (e none) (e ∘ some))) : BDef (fun e => ∀ x ∈ e a, P x e) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.all a p, fun e => forall_congr' fun x => imp_congr_right fun _ => hp _⟩

private theorem BDef.ex (a : α) {P : ZFSet.{u} → (α → ZFSet.{u}) → Prop}
    (h : BDef (fun e => P (e none) (e ∘ some))) : BDef (fun e => ∃ x ∈ e a, P x e) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.ex a, fun e => (p.holds_ex a e).trans
    (exists_congr fun x => and_congr_right fun _ => hp _)⟩

private theorem BDef.subset (a b : α) : BDef (fun e : α → ZFSet.{u} => e a ⊆ e b) :=
  BDef.all a (P := fun x e => x ∈ e b) (BDef.mem none (some b))

private theorem BDef.unorderedPair (q a b : α) :
    BDef (fun e : α → ZFSet.{u} => e q = insert (e a) {e b}) := by
  apply ((BDef.mem a q).conj ((BDef.mem b q).conj
    (BDef.all q (P := fun x e => x = e a ∨ x = e b)
      ((BDef.eq none (some a)).disj (BDef.eq none (some b)))))).iff
  intro e
  constructor
  · rintro ⟨ha, hb, hall⟩
    apply ZFSet.ext
    intro x
    rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    exact ⟨hall x, fun h => h.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)⟩
  · rintro h
    rw [h]
    simp [ZFSet.mem_insert_iff]

private theorem BDef.pair (q a b : α) :
    BDef (fun e : α → ZFSet.{u} => e q = ZFSet.pair (e a) (e b)) := by
  have hs (p : Option α) : BDef (fun e =>
      (e p : ZFSet.{u}) = {e (some a)} ∨ e p = insert (e (some a)) {e (some b)}) := by
    apply ((BDef.unorderedPair p (some a) (some a)).disj
      (BDef.unorderedPair p (some a) (some b))).iff
    intro e
    rw [show insert (e (some a)) {e (some a)} = ({e (some a)} : ZFSet.{u}) by
      ext x; simp [ZFSet.mem_insert_iff] ]
  apply ((BDef.ex q (P := fun x e => x = ({e a} : ZFSet.{u}))
      ((BDef.unorderedPair none (some a) (some a)).iff (by
        intro e
        have he : insert (e (some a)) {e (some a)} = ({e (some a)} : ZFSet.{u}) := by
          ext x; simp [ZFSet.mem_insert_iff]
        rw [he]
        rfl))).conj
    ((BDef.ex q (P := fun x e => x = (insert (e a) {e b} : ZFSet.{u}))
      (BDef.unorderedPair none (some a) (some b))).conj
    (BDef.all q (P := fun x e => x = ({e a} : ZFSet.{u}) ∨ x = insert (e a) {e b})
      (hs none)))).iff
  intro e
  simp only [exists_eq_right]
  change _ ↔ e q = insert ({e a} : ZFSet.{u}) {insert (e a) {e b}}
  constructor
  · rintro ⟨ha, hb, hall⟩
    apply ZFSet.ext
    intro x
    rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    exact ⟨hall x, fun h => h.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)⟩
  · rintro h
    rw [h]
    simp [ZFSet.mem_insert_iff]

private theorem BDef.eval (g a b : α) :
    BDef (fun e : α → ZFSet.{u} => ZFSet.pair (e a) (e b) ∈ e g) := by
  exact (BDef.ex g (P := fun x e => x = ZFSet.pair (e a) (e b))
    (BDef.pair none (some a) (some b))).iff (fun _ => by simp)

private def BForm.rename (f : α → β) : BForm α → BForm β
  | .bot => .bot
  | .eq a b => .eq (f a) (f b)
  | .mem a b => .mem (f a) (f b)
  | .imp p q => .imp (p.rename f) (q.rename f)
  | .all a p => .all (f a) (p.rename (Option.map f))

private theorem BForm.holds_rename (p : BForm α) : ∀ {β : Type} (f : α → β)
    (e : β → ZFSet.{u}), (p.rename f).holds e ↔ p.holds (e ∘ f) := by
  induction p with
  | bot => intros; rfl
  | eq a b => intros; rfl
  | mem a b => intros; rfl
  | imp p q hp hq =>
    intro β f e
    exact imp_congr (hp f e) (hq f e)
  | all a p hp =>
    intro β f e
    apply forall_congr'
    intro x
    apply imp_congr_right
    intro _
    convert hp (Option.map f) (fun i => i.elim x e) using 2
    funext i
    cases i <;> rfl

private theorem BDef.rename {P : (α → ZFSet.{u}) → Prop} (h : BDef P) (f : α → β) :
    BDef (fun e => P (e ∘ f)) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.rename f, fun e => (p.holds_rename f e).trans (hp _)⟩

private theorem BDef.lookup (g a : α) {P : ZFSet.{u} → (α → ZFSet.{u}) → Prop}
    (h : BDef (fun e => P (e none) (e ∘ some))) :
    BDef (fun e => ∃ y, ZFSet.pair (e a) y ∈ e g ∧ P y e) := by
  have h' := BDef.ex g (P := fun q e =>
    ∃ s ∈ q, ∃ y ∈ s, q = ZFSet.pair (e a) y ∧ P y e)
    (BDef.ex none (P := fun s e =>
      ∃ y ∈ s, e none = ZFSet.pair (e (some a)) y ∧ P y (e ∘ some))
      (BDef.ex none (P := fun y e =>
        e (some none) = ZFSet.pair (e (some (some a))) y ∧ P y (e ∘ some ∘ some))
        ((BDef.pair (some (some none)) (some (some (some a))) none).conj
          (h.rename (fun i => i.elim none (fun j => some (some (some j))))))))
  apply h'.iff
  intro e
  constructor
  · rintro ⟨q, hq, s, hs, y, hy, rfl, hp⟩
    exact ⟨y, hq, hp⟩
  · rintro ⟨y, hy, hp⟩
    refine ⟨_, hy, insert (e a) {y}, ?_, y, ?_, rfl, hp⟩
    · change insert (e a) {y} ∈ insert ({e a} : ZFSet.{u}) {insert (e a) {y}}
      simp [ZFSet.mem_insert_iff]
    · simp [ZFSet.mem_insert_iff]

private def GraphSpec {α : Type} (P : ZFSet.{u} → ZFSet.{u} → (α → ZFSet.{u}) → Prop)
    (g d : ZFSet.{u}) (e : α → ZFSet.{u}) : Prop :=
  (∀ x ∈ d, ∃ y, ZFSet.pair x y ∈ g ∧ P x y e) ∧
  (∀ q ∈ g, ∃ x ∈ d, ∃ y, q = ZFSet.pair x y ∧ P x y e)

private theorem graphSpec_bounded (g d : β) (f : α → β)
    {P : ZFSet.{u} → ZFSet.{u} → (α → ZFSet.{u}) → Prop}
    (h : BDef (fun e => P (e (some none)) (e none) (e ∘ some ∘ some))) :
    BDef (fun e => GraphSpec P (e g) (e d) (e ∘ f)) := by
  refine (BDef.all d (P := fun x e => ∃ y, ZFSet.pair x y ∈ e g ∧ P x y (e ∘ f))
    (BDef.lookup (some g) none (h.rename (Option.map (Option.map f))))).conj ?_
  have h' := BDef.all g (P := fun q e => ∃ x ∈ e d, ∃ s ∈ q, ∃ y ∈ s,
    q = ZFSet.pair x y ∧ P x y (e ∘ f))
    (BDef.ex (some d) (P := fun x e => ∃ s ∈ e none, ∃ y ∈ s,
      e none = ZFSet.pair x y ∧ P x y (e ∘ some ∘ f))
      (BDef.ex (some none) (P := fun s e => ∃ y ∈ s,
        e (some none) = ZFSet.pair (e none) y ∧ P (e none) y (e ∘ some ∘ some ∘ f))
        (BDef.ex none (P := fun y e => e (some (some none)) = ZFSet.pair (e (some none)) y ∧
          P (e (some none)) y (e ∘ some ∘ some ∘ some ∘ f))
          ((BDef.pair (some (some (some none))) (some (some none)) none).conj
            (h.rename (fun i => i.elim none (fun j => j.elim (some (some none))
              (fun k => some (some (some (some (f k))))))))))))
  apply h'.iff
  intro e
  constructor
  · intro he q hq
    obtain ⟨x, hx, s, hs, y, hy, hq', hp⟩ := he q hq
    exact ⟨x, hx, y, hq', hp⟩
  · intro he q hq
    obtain ⟨x, hx, y, rfl, hp⟩ := he q hq
    refine ⟨x, hx, insert x {y}, ?_, y, ?_, rfl, hp⟩
    · change insert x {y} ∈ insert ({x} : ZFSet.{u}) {insert x {y}}
      simp [ZFSet.mem_insert_iff]
    · simp [ZFSet.mem_insert_iff]

private theorem graphSpec_unique {P : ZFSet.{u} → ZFSet.{u} → (α → ZFSet.{u}) → Prop}
    {g h d : ZFSet.{u}} {e : α → ZFSet.{u}}
    (hu : ∀ x y z, P x y e → P x z e → y = z)
    (hg : GraphSpec P g d e) (hh : GraphSpec P h d e) : g = h := by
  have sub {g h} (hg : GraphSpec P g d e) (hh : GraphSpec P h d e) : g ⊆ h := by
    intro q hq
    obtain ⟨x, hx, y, rfl, hy⟩ := hg.2 q hq
    obtain ⟨z, hz, hp⟩ := hh.1 x hx
    rwa [hu x y z hy hp]
  exact le_antisymm (sub hg hh) (sub hh hg)

private theorem graphSpec_graph {P : ZFSet.{u} → ZFSet.{u} → (α → ZFSet.{u}) → Prop}
    {d : ZFSet.{u}} {e : α → ZFSet.{u}} {f : {x // x ∈ d} → ZFSet.{u}}
    (hf : ∀ x : {x // x ∈ d}, P x.1 (f x) e) : GraphSpec P (graph f) d e := by
  constructor
  · intro x hx
    exact ⟨f ⟨x, hx⟩, ZFSet.mem_range.mpr ⟨⟨x, hx⟩, rfl⟩, hf ⟨x, hx⟩⟩
  · intro q hq
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hq
    exact ⟨x.1, x.2, f x, rfl, hf _⟩

section Realize

variable {A : ZFSet.{u}}

local instance : Pure.Structure {x : ZFSet.{u} // x ∈ A} :=
  setStructure A (fun p : Empty => nomatch p)

private theorem replacement_named [Finite α] (hA : satisfiesZFCMinus A)
    (a : {x // x ∈ A}) (e : α → {x // x ∈ A}) (φ : Pure.Formula (Option (Option α)))
    (h : ∀ x : {x // x ∈ A}, x.1 ∈ a.1 → ∃! y : {x // x ∈ A},
      φ.Realize (fun i => i.elim x (fun j => j.elim y e))) :
    ∃ b : {x // x ∈ A}, ∀ y : {x // x ∈ A}, y.1 ∈ b.1 ↔
      ∃ x : {x // x ∈ A}, x.1 ∈ a.1 ∧ φ.Realize (fun i => i.elim x (fun j => j.elim y e)) := by
  classical
  letI := Fintype.ofFinite α
  let n := Fintype.card α
  let enum : α ≃ Fin n := Fintype.equivFin α
  let key : Option (Option α) → Fin (n + 2) := fun i =>
    i.elim 0 (fun j => (j.elim 0 (fun a => (enum a).succ)).succ)
  let p : Fin n → {x // x ∈ A} := fun j => e (enum.symm j)
  have hr (x y : {x // x ∈ A}) :
      pureRealize A (φ.relabel key) (Fin.cons x (Fin.cons y p)) ↔
      φ.Realize (fun i => i.elim x (fun j => j.elim y e)) := by
    change (φ.relabel key).Realize _ ↔ _
    rw [Language.Formula.realize_relabel]
    have he : Fin.cons x (Fin.cons y p) ∘ key = (fun i => i.elim x (fun j => j.elim y e)) := by
      funext i
      rcases i with _ | (_ | i) <;> simp [key, p, Function.comp_def]
    rw [he]
  obtain ⟨b, hb⟩ := hA.2.2.2.2.2.2 a n (φ.relabel key) p (by
    intro x hx
    simpa only [hr] using h x hx)
  exact ⟨b, fun y => (hb y).trans (by simp only [hr])⟩

private theorem graph_mem_of_model [Finite α] (hA : satisfiesZFCMinus A)
    (d : {x // x ∈ A}) (e : α → {x // x ∈ A})
    {P : ZFSet.{u} → ZFSet.{u} → (α → ZFSet.{u}) → Prop}
    (hP : BDef (fun v => P (v (some none)) (v none) (v ∘ some ∘ some)))
    (f : {x // x ∈ d.1} → {x // x ∈ A})
    (hf : ∀ x, P x.1 (f x).1 (fun i => (e i).1))
    (hu : ∀ x y z, P x y (fun i => (e i).1) → P x z (fun i => (e i).1) → y = z) :
    graph (fun x => (f x).1) ∈ A := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq⟩ := BDef.pair (some (some none) : Option (Option (Option α))) (some none) none
  let skip : Option (Option α) → Option (Option (Option α)) :=
    fun i => i.elim none (fun j => j.elim (some none) (fun v => some (some (some v))))
  let φ := pureEx (q.formula ⊓ p.formula.relabel skip)
  have hval (x z : {x // x ∈ A}) :
      φ.Realize (fun i => i.elim x (fun j => j.elim z e)) ↔
      ∃ y : {x // x ∈ A}, z.1 = ZFSet.pair x.1 y.1 ∧ P x.1 y.1 (fun i => (e i).1) := by
    rw [show φ = _ from rfl, realize_pureEx]
    apply exists_congr
    intro y
    rw [Language.Formula.realize_inf, Language.Formula.realize_relabel,
      q.realize_formula hA.1, p.realize_formula hA.1, hq, hp]
    rfl
  have hpair (x y : {x // x ∈ A}) : ZFSet.pair x.1 y.1 ∈ A := by
    let hc := hA.2.2.1
    have hs (z : {x // x ∈ A}) : ({z.1} : ZFSet.{u}) ∈ A := by simpa using hc z.1 z.2 z.1 z.2
    exact hc _ (hs x) _ (hc x.1 x.2 y.1 y.2)
  obtain ⟨b, hb⟩ := replacement_named hA d e φ (by
    intro x hx
    let y := f ⟨x.1, hx⟩
    refine ⟨⟨ZFSet.pair x.1 y.1, hpair x y⟩, (hval _ _).mpr ⟨y, rfl, hf ⟨x.1, hx⟩⟩, ?_⟩
    intro z hz
    obtain ⟨w, hw, hp⟩ := (hval _ _).mp hz
    exact Subtype.ext (hw.trans (congrArg (ZFSet.pair x.1) (hu _ _ _ hp (hf ⟨x.1, hx⟩)))))
  suffices graph (fun x => (f x).1) = b.1 by rw [this]; exact b.2
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hz
    let x' : {x // x ∈ A} := ⟨x.1, hA.1 d.1 d.2 x.2⟩
    exact (hb ⟨_, hpair x' (f x)⟩).mpr ⟨x', x.2, (hval _ _).mpr ⟨f x, rfl, hf x⟩⟩
  · intro hz
    obtain ⟨x, hx, hxz⟩ := (hb ⟨z, hA.1 b.1 b.2 hz⟩).mp hz
    obtain ⟨y, hy, hp⟩ := (hval _ _).mp hxz
    exact ZFSet.mem_range.mpr ⟨⟨x.1, hx⟩,
      (congrArg (ZFSet.pair x.1) (hu _ _ _ (hf ⟨x.1, hx⟩) hp)).trans hy.symm⟩

end Realize

private def BOperation (P : ZFSet.{u} → (α → ZFSet.{u}) → Prop) : Prop :=
  BDef (fun v => P (v none) (v ∘ some)) ∧
    (∀ e x y, P x e → P y e → x = y) ∧
    (∀ A, satisfiesZFCMinus A → ∀ e : α → {x // x ∈ A},
      ∃ x : {x // x ∈ A}, P x.1 (fun i => (e i).1))

private def BClosed (A : ZFSet.{u}) : Prop :=
  ∀ (α : Type) [Finite α] (P : ZFSet.{u} → (α → ZFSet.{u}) → Prop),
    BOperation P → ∀ e : α → {x // x ∈ A}, ∃ x : {x // x ∈ A}, P x.1 (fun i => (e i).1)

private theorem model_BClosed (hA : satisfiesZFCMinus A) : BClosed A :=
  fun _ _ _ hP => hP.2.2 A hA

private theorem BOperation.graph [Finite α]
    {P : ZFSet.{u} → ZFSet.{u} → (α → ZFSet.{u}) → Prop}
    (hP : BOperation (fun y (e : Option α → ZFSet.{u}) => P (e none) y (e ∘ some))) :
    BOperation (fun g (e : Option α → ZFSet.{u}) => GraphSpec P g (e none) (e ∘ some)) := by
  classical
  refine ⟨graphSpec_bounded none (some none) (some ∘ some) hP.1, ?_, ?_⟩
  · intro e g h hg hh
    exact graphSpec_unique (fun x y z => hP.2.1 (fun j => j.elim x (e ∘ some)) y z) hg hh
  · intro A hA e
    let d := e none
    have hex (x : {x // x ∈ d.1}) : ∃ y : {x // x ∈ A}, P x.1 y.1 (fun i => (e (some i)).1) :=
      hP.2.2 A hA (fun i => i.elim ⟨x.1, hA.1 d.1 d.2 x.2⟩ (e ∘ some))
    let f (x : {x // x ∈ d.1}) := (hex x).choose
    have hf (x : {x // x ∈ d.1}) := (hex x).choose_spec
    have hm := graph_mem_of_model hA d (e ∘ some) hP.1 f hf
      (fun x y z => hP.2.1 (fun j => j.elim x (fun i => (e (some i)).1)) y z)
    exact ⟨⟨_, hm⟩, graphSpec_graph hf⟩

private theorem BClosed.graph [Finite α] (hA : BClosed A)
    {P : ZFSet.{u} → ZFSet.{u} → (α → ZFSet.{u}) → Prop}
    (hP : BOperation (fun y (e : Option α → ZFSet.{u}) => P (e none) y (e ∘ some)))
    (d : {x // x ∈ A}) (e : α → {x // x ∈ A}) (f : {x // x ∈ d.1} → ZFSet.{u})
    (hf : ∀ x, P x.1 (f x) (fun i => (e i).1)) : graph f ∈ A := by
  obtain ⟨g, hg⟩ := hA (Option α) _ hP.graph (fun i => i.elim d e)
  have he := graphSpec_unique
    (fun x y z => hP.2.1 (fun j => j.elim x (fun i => (e i).1)) y z) hg (graphSpec_graph hf)
  exact he ▸ g.2

section Realize

variable {A : ZFSet.{u}}

local instance : Pure.Structure {x : ZFSet.{u} // x ∈ A} :=
  setStructure A (fun p : Empty => nomatch p)

private theorem separation_named [Finite α] (hA : satisfiesZFCMinus A)
    (d : {x // x ∈ A}) (e : α → {x // x ∈ A}) (φ : Pure.Formula (Option α)) :
    ZFSet.sep (fun x => ∃ h : x ∈ A, φ.Realize (fun j => j.elim ⟨x, h⟩ e)) d.1 ∈ A := by
  classical
  letI := Fintype.ofFinite α
  let n := Fintype.card α
  let enum : α ≃ Fin n := Fintype.equivFin α
  let key : Option α → Fin (n + 1) := fun i => i.elim 0 (fun j => (enum j).succ)
  let p : Fin n → {x // x ∈ A} := fun j => e (enum.symm j)
  have hr (x : {x // x ∈ A}) : pureRealize A (φ.relabel key) (Fin.cons x p) ↔
      φ.Realize (fun j => j.elim x e) := by
    change (φ.relabel key).Realize _ ↔ _
    rw [Language.Formula.realize_relabel]
    have he : Fin.cons x p ∘ key = (fun i => i.elim x e) := by
      funext i
      cases i <;> simp [key, p, Function.comp_def]
    rw [he]
  convert hA.2.2.2.2.2.1 d n (φ.relabel key) p using 2
  funext x
  apply propext
  exact ⟨fun ⟨h, hx⟩ => ⟨⟨x, h⟩, rfl, (hr _).mpr hx⟩,
    fun ⟨y, hy, hp⟩ => hy ▸ ⟨y.2, (hr _).mp hp⟩⟩

private theorem separation_of_BDef [Finite α] (hA : satisfiesZFCMinus A)
    (d : {x // x ∈ A}) (e : α → {x // x ∈ A})
    {P : ZFSet.{u} → (α → ZFSet.{u}) → Prop}
    (hP : BDef (fun v => P (v none) (v ∘ some))) :
    ZFSet.sep (fun x => P x (fun i => (e i).1)) d.1 ∈ A := by
  obtain ⟨φ, hφ⟩ := hP
  have hm := separation_named hA d e φ.formula
  convert hm using 1
  apply ZFSet.ext
  intro x
  rw [ZFSet.mem_sep, ZFSet.mem_sep]
  apply and_congr_right
  intro hx
  have hxA := hA.1 d.1 d.2 hx
  have hr (h : x ∈ A) := (φ.realize_formula hA.1 (fun j => j.elim ⟨x, h⟩ e)).trans (hφ _)
  exact ⟨fun hp => ⟨hxA, (hr hxA).mpr hp⟩, fun ⟨h, hp⟩ => (hr h).mp hp⟩

end Realize

private theorem BOperation.sep [Finite α] {P : ZFSet.{u} → (α → ZFSet.{u}) → Prop}
    (hP : BDef (fun v => P (v none) (v ∘ some))) :
    BOperation (fun y (e : Option α → ZFSet.{u}) => y = ZFSet.sep (fun x => P x (e ∘ some)) (e none)) := by
  refine ⟨?_, fun _ _ _ h₁ h₂ => h₁.trans h₂.symm, ?_⟩
  · let d : Option (Option α) := some none
    let y : Option (Option α) := none
    have h : BDef (fun v : Option (Option (Option α)) → ZFSet.{u} =>
        P (v none) (v ∘ some ∘ some ∘ some)) :=
      hP.rename (fun i => i.elim none (fun j => some (some (some j))))
    apply (((BDef.subset y d).conj
      (BDef.all y (P := fun x v => P x (v ∘ some ∘ some)) h)).conj
      (BDef.all d (P := fun x v => P x (v ∘ some ∘ some) → x ∈ v y)
        (h.imp (BDef.mem none (some y))))).iff
    intro v
    constructor
    · rintro ⟨⟨hsub, hval⟩, hin⟩
      apply ZFSet.ext
      intro x
      rw [ZFSet.mem_sep]
      exact ⟨fun hx => ⟨hsub hx, hval x hx⟩, fun hx => hin x hx.1 hx.2⟩
    · intro hv
      change v y = _ at hv
      refine ⟨⟨fun x hx => (ZFSet.mem_sep.mp (hv ▸ hx)).1, ?_⟩, ?_⟩
      · exact fun x hx => (ZFSet.mem_sep.mp (hv ▸ hx)).2
      · exact fun x hx hp => hv.symm ▸ ZFSet.mem_sep.mpr ⟨hx, hp⟩
  · intro A hA e
    exact ⟨⟨_, separation_of_BDef hA (e none) (e ∘ some) hP⟩, rfl⟩

private theorem BClosed.sep [Finite α] (hA : BClosed A)
    (d : {x // x ∈ A}) (e : α → {x // x ∈ A})
    {P : ZFSet.{u} → (α → ZFSet.{u}) → Prop}
    (hP : BDef (fun v => P (v none) (v ∘ some))) :
    ZFSet.sep (fun x => P x (fun i => (e i).1)) d.1 ∈ A := by
  obtain ⟨y, hy⟩ := hA (Option α) _ (BOperation.sep hP) (fun i => i.elim d e)
  exact hy ▸ y.2

private theorem BDef.sUnion (b a : α) :
    BDef (fun e : α → ZFSet.{u} => e b = (e a).sUnion) := by
  have left := BDef.all b (P := fun x e => ∃ y ∈ e a, x ∈ y)
    (BDef.ex (some a) (P := fun y e => e none ∈ y) (BDef.mem (some none) none))
  have right := BDef.all a (P := fun x e => x ⊆ e b) (BDef.subset none (some b))
  apply (left.conj right).iff
  intro e
  constructor
  · rintro ⟨hl, hr⟩
    apply ZFSet.ext
    intro x
    rw [ZFSet.mem_sUnion]
    exact ⟨hl x, fun ⟨y, hy, hxy⟩ => hr y hy hxy⟩
  · intro h
    have hm (x : ZFSet.{u}) := ZFSet.mem_sUnion (x := e a) (y := x)
    refine ⟨fun x hx => (hm x).mp (h ▸ hx), fun y hy x hx => ?_⟩
    exact h.symm ▸ (hm x).mpr ⟨y, hy, hx⟩

private theorem BClosed.sUnion {A : ZFSet.{u}} (hA : BClosed A) (a : {x // x ∈ A}) : a.1.sUnion ∈ A := by
  have ho : BOperation (fun y (e : Unit → ZFSet.{u}) => y = (e ()).sUnion) :=
    ⟨BDef.sUnion none (some ()), fun _ _ _ h₁ h₂ => h₁.trans h₂.symm,
      fun B hB e => ⟨⟨_, hB.2.2.2.1 _ (e ()).2⟩, rfl⟩⟩
  obtain ⟨b, hb⟩ := hA Unit _ ho (fun _ => a)
  exact hb ▸ b.2

private theorem BClosed.unorderedPair {A : ZFSet.{u}} (hA : BClosed A) (a b : {x // x ∈ A}) :
    insert a.1 {b.1} ∈ A := by
  have ho : BOperation (fun y (e : Bool → ZFSet.{u}) => y = insert (e false) {e true}) :=
    ⟨BDef.unorderedPair none (some false) (some true), fun _ _ _ h₁ h₂ => h₁.trans h₂.symm,
      fun B hB e => ⟨⟨_, hB.2.2.1 _ (e false).2 _ (e true).2⟩, rfl⟩⟩
  obtain ⟨c, hc⟩ := hA Bool _ ho (fun i => if i then b else a)
  exact (by simpa using hc : c.1 = insert a.1 {b.1}) ▸ c.2

private theorem BClosed.range_bound {M : Mouse.{u}} (hM : BClosed M.carrier)
    (f : InternalFunction M) : ∃ a : Carrier M, ∀ i : Index M, (f.1 i).1 ∈ a.1 := by
  let g : Carrier M := ⟨S_mo_351894.graph (a := M.critical) (fun i => (f.1 i).1), f.2⟩
  let a : Carrier M := ⟨g.1.sUnion, BClosed.sUnion hM g⟩
  refine ⟨⟨a.1.sUnion, BClosed.sUnion hM a⟩, fun i => ?_⟩
  change (f.1 i).1 ∈ a.1.sUnion
  apply ZFSet.mem_sUnion.mpr
  refine ⟨insert i.1 {(f.1 i).1}, ?_, ?_⟩
  · change insert i.1 {(f.1 i).1} ∈ g.1.sUnion
    apply ZFSet.mem_sUnion.mpr
    refine ⟨ZFSet.pair i.1 (f.1 i).1, ?_, ?_⟩
    · change ZFSet.pair i.1 (f.1 i).1 ∈ S_mo_351894.graph (a := M.critical) (fun i => (f.1 i).1)
      exact ZFSet.mem_range.mpr ⟨i, rfl⟩
    · change insert i.1 {(f.1 i).1} ∈ insert ({i.1} : ZFSet.{u}) {insert i.1 {(f.1 i).1}}
      simp [ZFSet.mem_insert_iff]
  · simp [ZFSet.mem_insert_iff]

private theorem BDef.lookup_fin (n : ℕ) {β : Type}
    {P : (Fin n → ZFSet.{u}) → (β → ZFSet.{u}) → Prop}
    (hP : BDef (fun v => P (v ∘ Sum.inl) (v ∘ Sum.inr))) (g : Fin n → β) (x : β) :
    BDef (fun e => ∃ w : Fin n → ZFSet.{u}, (∀ j, ZFSet.pair (e x) (w j) ∈ e (g j)) ∧ P w e) := by
  induction n generalizing β with
  | zero =>
    apply (hP.rename (Sum.elim Fin.elim0 id)).iff
    intro e
    simp only [Function.comp_def, id_eq, Fin.forall_fin_zero, true_and]
    exact ⟨fun h => ⟨_, h⟩, fun ⟨w, hw⟩ =>
      (Subsingleton.elim w (fun i => e (Sum.elim Fin.elim0 id (Sum.inl i)))) ▸ hw⟩
  | succ n ih =>
    let shift : Fin (n + 1) ⊕ β → Fin n ⊕ Option β :=
      Sum.elim (Fin.cases (.inr none) (fun j => .inl j)) (fun b => .inr (some b))
    have hh := hP.rename shift
    let P' (w : Fin n → ZFSet.{u}) (e : Option β → ZFSet.{u}) :=
      P (Fin.cons (e none) w) (e ∘ some)
    have hP' : BDef (fun v : Fin n ⊕ Option β → ZFSet.{u} => P' (v ∘ Sum.inl) (v ∘ Sum.inr)) := by
      apply hh.iff
      intro v
      have he : (v ∘ shift) ∘ Sum.inl = Fin.cons (v (.inr none)) (v ∘ Sum.inl) := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j <;> simp [shift]
      rw [he]
      rfl
    have hq := ih (P := P') hP' (some ∘ g ∘ Fin.succ) (some x)
    apply (BDef.lookup (g 0) x (P := fun y e =>
      ∃ w : Fin n → ZFSet.{u}, (∀ j : Fin n, ZFSet.pair (e x) (w j) ∈ e (g j.succ)) ∧
        P (Fin.cons y w) e) hq).iff
    intro e
    constructor
    · rintro ⟨y, hy, w, hw, hp⟩
      exact ⟨Fin.cons y w, Fin.cases (by simpa using hy) (fun j => by simpa using hw j), hp⟩
    · rintro ⟨w, hw, hp⟩
      have he : Fin.cons (w 0) (w ∘ Fin.succ) = w := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j <;> simp
      exact ⟨w 0, hw 0, w ∘ Fin.succ, fun j => hw j.succ, he.symm ▸ hp⟩

private theorem BDef.lookup_many [Finite α]
    {P : (α → ZFSet.{u}) → (β → ZFSet.{u}) → Prop}
    (hP : BDef (fun v => P (v ∘ Sum.inl) (v ∘ Sum.inr))) (g : α → β) (x : β) :
    BDef (fun e => ∃ w : α → ZFSet.{u}, (∀ j, ZFSet.pair (e x) (w j) ∈ e (g j)) ∧ P w e) := by
  classical
  letI := Fintype.ofFinite α
  let k := Fintype.equivFin α
  let P' (w : Fin (Fintype.card α) → ZFSet.{u}) (e : β → ZFSet.{u}) := P (w ∘ k) e
  have hP' : BDef (fun v => P' (v ∘ Sum.inl) (v ∘ Sum.inr)) := hP.rename (Sum.map k id)
  have h := BDef.lookup_fin _ (P := P') hP' (g ∘ k.symm) x
  apply h.iff
  intro e
  constructor
  · rintro ⟨w, hw, hp⟩
    exact ⟨w ∘ k, fun j => by simpa using hw (k j), hp⟩
  · rintro ⟨w, hw, hp⟩
    exact ⟨w ∘ k.symm, fun j => hw (k.symm j), by simpa [P', Function.comp_def] using hp⟩

private theorem mem_graph {d : ZFSet.{u}} {f : {i // i ∈ d} → ZFSet.{u}}
    (i : {i // i ∈ d}) (y : ZFSet.{u}) :
    ZFSet.pair i.1 y ∈ graph f ↔ y = f i := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := ZFSet.mem_range.mp h
    obtain ⟨hij, hy⟩ := ZFSet.pair_injective hj
    have he : j = i := Subtype.ext hij
    subst j
    exact hy.symm
  · rintro rfl
    exact ZFSet.mem_range.mpr ⟨i, rfl⟩

private def BElementary {A B : Mouse.{u}} (f : Carrier A → Carrier B) : Prop :=
  ∀ (α : Type) [Finite α] (P : (α → ZFSet.{u}) → Prop), BDef P → ∀ e : α → Carrier A,
    P (fun i => (e i).1) ↔ P (fun i => (f (e i)).1)

private theorem uniqueAt_bounded (g x : α) : BDef (fun e : α → ZFSet.{u} =>
    ∀ y z, ZFSet.pair (e x) y ∈ e g → ZFSet.pair (e x) z ∈ e g → y = z) := by
  have hn := (BDef.lookup g x (P := fun y e =>
    ∃ z, ZFSet.pair (e x) z ∈ e g ∧ z ≠ y)
    (BDef.lookup (some g) (some x) (P := fun z e => z ≠ e none)
      ((BDef.eq none (some none)).neg))).neg
  apply hn.iff
  intro e
  constructor
  · intro h y z hy hz
    by_contra hne
    exact h ⟨y, hy, z, hz, Ne.symm hne⟩
  · rintro h ⟨y, hy, z, hz, hne⟩
    exact hne (h z y hz hy)

private def GraphOn (g d : ZFSet.{u}) : Prop :=
  GraphSpec (fun _ _ (_ : Empty → ZFSet.{u}) => True) g d Empty.elim ∧
    ∀ i ∈ d, ∀ y z, ZFSet.pair i y ∈ g → ZFSet.pair i z ∈ g → y = z

private theorem graphOn_bounded (g d : α) :
    BDef (fun e : α → ZFSet.{u} => GraphOn (e g) (e d)) := by
  have htrue : BDef (fun _ : Option (Option Empty) → ZFSet.{u} => True) :=
    ⟨BForm.bot.imp BForm.bot, fun _ => by simp [BForm.holds]⟩
  refine ((graphSpec_bounded g d (Empty.elim : Empty → α)
    (P := fun _ _ _ => True) htrue).conj
    (BDef.all d (P := fun i e => ∀ y z, ZFSet.pair i y ∈ e g → ZFSet.pair i z ∈ e g → y = z)
      (uniqueAt_bounded (some g) none))).iff (fun e => ?_)
  rw [GraphOn, Subsingleton.elim (e ∘ (Empty.elim : Empty → α))
    (Empty.elim : Empty → ZFSet.{u})]

private theorem graphOn_graph {d : ZFSet.{u}} (f : {x // x ∈ d} → ZFSet.{u}) : GraphOn (graph f) d :=
  ⟨graphSpec_graph (fun _ => trivial), fun x hx y z hy hz =>
    ((mem_graph ⟨x, hx⟩ y).mp hy).trans ((mem_graph ⟨x, hx⟩ z).mp hz).symm⟩

private theorem decodeGraph {M : Mouse.{u}} (g : Carrier M) (hg : GraphOn g.1 M.critical) :
    ∃ f : InternalFunction M, graph (fun i => (f.1 i).1) = g.1 := by
  classical
  have hv (i : Index M) : ∃ y : Carrier M, ZFSet.pair i.1 y.1 ∈ g.1 := by
    obtain ⟨y, hy, _⟩ := hg.1.1 i.1 i.2
    let z : ZFSet.{u} := insert i.1 {y}
    have hz : z ∈ ZFSet.pair i.1 y := by
      change z ∈ insert ({i.1} : ZFSet.{u}) {z}
      simp [ZFSet.mem_insert_iff]
    have hzy : y ∈ z := by simp [z, ZFSet.mem_insert_iff]
    exact ⟨⟨y, M.transitive z (M.transitive _ (M.transitive _ g.2 hy) hz) hzy⟩, hy⟩
  let f (i : Index M) := (hv i).choose
  have hfg : graph (fun i => (f i).1) = g.1 := by
    apply ZFSet.ext
    intro q
    constructor
    · intro hq
      obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hq
      exact (hv i).choose_spec
    · intro hq
      obtain ⟨i, hi, y, rfl, _⟩ := hg.1.2 q hq
      let j : Index M := ⟨i, hi⟩
      have he := hg.2 i hi _ y (hv j).choose_spec hq
      exact ZFSet.mem_range.mpr ⟨j, congrArg (ZFSet.pair i) he⟩
  exact ⟨⟨f, hfg.symm ▸ g.2⟩, hfg⟩

private noncomputable def internalGraph {M : Mouse.{u}} (f : InternalFunction M) : Carrier M :=
  ⟨graph (fun i => (f.1 i).1), f.2⟩

-- Graphs let a copying map send an internal function to an internal function.
private theorem push_graph {A B : Mouse.{u}} {e : Carrier A → Carrier B} (he : BElementary e)
    (hc : (e ⟨A.critical, A.critical_mem⟩).1 = B.critical) :
    ∃ push : InternalFunction A → InternalFunction B,
      ∀ f, internalGraph (push f) = e (internalGraph f) := by
  classical
  have h (f : InternalFunction A) : ∃ g : InternalFunction B, internalGraph g = e (internalGraph f) := by
    let v : Bool → Carrier A := fun b => if b then ⟨A.critical, A.critical_mem⟩ else internalGraph f
    have h₁ : GraphOn (v false).1 (v true).1 := graphOn_graph _
    have h₂ := (he Bool _ (graphOn_bounded false true) v).mp h₁
    have h₃ : GraphOn (e (internalGraph f)).1 B.critical := by simpa [v, hc] using h₂
    obtain ⟨g, hg⟩ := decodeGraph _ h₃
    exact ⟨g, Subtype.ext hg⟩
  exact ⟨fun f => (h f).choose, fun f => (h f).choose_spec⟩

private def EventSpec (P : (α → ZFSet.{u}) → Prop)
    (d : ZFSet.{u}) (g : α → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun i => ∃ w, (∀ j, ZFSet.pair i (w j) ∈ g j) ∧ P w) d

set_option maxHeartbeats 1500000 in
private theorem eventOp [Finite α] {P : (α → ZFSet.{u}) → Prop} (hP : BDef P) :
    BOperation (fun y (e : Option α → ZFSet.{u}) => y = EventSpec P (e none) (e ∘ some)) := by
  exact BOperation.sep (P := fun x e => ∃ w, (∀ j, ZFSet.pair x (w j) ∈ e j) ∧ P w)
    (BDef.lookup_many (P := fun w (_ : Option α → ZFSet.{u}) => P w) (hP.rename Sum.inl) some none)

private theorem eventSpec_truthSet {M : Mouse.{u}} (P : (α → ZFSet.{u}) → Prop)
    (f : α → InternalFunction M) :
    EventSpec P M.critical (fun j => (internalGraph (f j)).1) =
      truthSet M.critical (fun i => P (fun j => ((f j).1 i).1)) := by
  apply ZFSet.ext
  intro i
  rw [EventSpec, truthSet, ZFSet.mem_sep, ZFSet.mem_sep]
  apply and_congr_right
  intro hi
  constructor
  · rintro ⟨w, hw, hp⟩
    have he : w = fun j => ((f j).1 ⟨i, hi⟩).1 :=
      funext fun j => (mem_graph ⟨i, hi⟩ (w j)).mp (hw j)
    exact ⟨hi, he ▸ hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨_, fun j => (mem_graph ⟨i, h⟩ _).mpr rfl, hp⟩

private theorem event_mem [Finite α] {M : Mouse.{u}} (hM : BClosed M.carrier)
    {P : (α → ZFSet.{u}) → Prop} (hP : BDef P) (f : α → InternalFunction M) :
    truthSet M.critical (fun i => P (fun j => ((f j).1 i).1)) ∈ M.carrier := by
  let v : Option α → Carrier M := fun i => i.elim ⟨M.critical, M.critical_mem⟩ (internalGraph ∘ f)
  obtain ⟨x, hx⟩ := hM (Option α) _ (eventOp hP) v
  change x.1 = EventSpec P M.critical (fun j => (internalGraph (f j)).1) at hx
  rw [eventSpec_truthSet P f] at hx
  exact hx ▸ x.2

private theorem event_transport [Finite α] {A B : Mouse.{u}} {e : Carrier A → Carrier B}
    (he : BElementary e) (hc : (e ⟨A.critical, A.critical_mem⟩).1 = B.critical)
    (push : InternalFunction A → InternalFunction B)
    (hg : ∀ f, internalGraph (push f) = e (internalGraph f))
    {P : (α → ZFSet.{u}) → Prop} (hP : BDef P) (f : α → InternalFunction A)
    (x : Carrier A) (hx : x.1 = truthSet A.critical (fun i => P (fun j => ((f j).1 i).1))) :
    (e x).1 = truthSet B.critical (fun i => P (fun j => ((push (f j)).1 i).1)) := by
  let v : Option (Option α) → Carrier A := fun i => i.elim x
    (fun j => j.elim ⟨A.critical, A.critical_mem⟩ (internalGraph ∘ f))
  have h₁ : x.1 = EventSpec P A.critical (fun j => (internalGraph (f j)).1) :=
    (eventSpec_truthSet P f).symm ▸ hx
  have h₂ := (he (Option (Option α)) _ (eventOp hP).1 v).mp h₁
  change (e x).1 = EventSpec P (e ⟨A.critical, A.critical_mem⟩).1
    (fun j => (e (internalGraph (f j))).1) at h₂
  simpa only [hc, ← hg, eventSpec_truthSet] using h₂

private theorem push_pointwise {A B : Mouse.{u}} {e : Carrier A → Carrier B}
    (he : BElementary e) (hc : (e ⟨A.critical, A.critical_mem⟩).1 = B.critical)
    {f : InternalFunction A} {g : InternalFunction B} (hg : internalGraph g = e (internalGraph f))
    (a : Carrier A) {P : ZFSet.{u} → ZFSet.{u} → Prop}
    (hP : BDef (fun env : Bool → ZFSet.{u} => P (env false) (env true)))
    (h : ∀ i : Index A, P (f.1 i).1 a.1) : ∀ i : Index B, P (g.1 i).1 (e a).1 := by
  let v : Option Bool → Carrier A := fun j =>
    j.elim a (fun b => if b then ⟨A.critical, A.critical_mem⟩ else internalGraph f)
  let R (x y : ZFSet.{u}) (w : Unit → ZFSet.{u}) := P y (w ())
  have hR : BDef (fun w : Option (Option Unit) → ZFSet.{u} =>
      R (w (some none)) (w none) (w ∘ some ∘ some)) :=
    hP.rename (fun b => if b then some (some ()) else none)
  have h₁ : GraphSpec R (v (some false)).1 (v (some true)).1 (fun _ => (v none).1) :=
    graphSpec_graph h
  have h₂ := (he (Option Bool) _ (graphSpec_bounded (some false) (some true)
    (fun _ => none) hR) v).mp h₁
  have h₃ : GraphSpec R (internalGraph g).1 B.critical (fun _ => (e a).1) := by
    change GraphSpec R (e (internalGraph f)).1 (e ⟨A.critical, A.critical_mem⟩).1
      (fun _ => (e a).1) at h₂
    rwa [hc, ← hg] at h₂
  intro i
  obtain ⟨y, hy, hya⟩ := h₃.1 i.1 i.2
  exact (mem_graph i y).mp hy ▸ hya

private theorem BElementary.mem {A B : Mouse.{u}} {e : Carrier A → Carrier B} (he : BElementary e)
    (x y : Carrier A) : x.1 ∈ y.1 ↔ (e x).1 ∈ (e y).1 :=
  he Bool _ (BDef.mem false true) (fun i => if i then y else x)

private theorem event_agreement [Finite α] {A B : Mouse.{u}} {e : Carrier A → Carrier B}
    (he : BElementary e) (hc : (e ⟨A.critical, A.critical_mem⟩).1 = B.critical)
    (hA : BClosed A.carrier) (hm : ∀ x : Carrier A, x.1 ∈ A.measure ↔ (e x).1 ∈ B.measure)
    (push : InternalFunction A → InternalFunction B)
    (hg : ∀ f, internalGraph (push f) = e (internalGraph f))
    {P : (α → ZFSet.{u}) → Prop} (hP : BDef P) (f : α → InternalFunction A) :
    truthSet A.critical (fun i => P (fun j => ((f j).1 i).1)) ∈ A.measure ↔
      truthSet B.critical (fun i => P (fun j => ((push (f j)).1 i).1)) ∈ B.measure := by
  let s : Carrier A := ⟨_, event_mem hA hP f⟩
  exact (hm s).trans (event_transport he hc push hg hP f s rfl ▸ Iff.rfl)

private def Amenable (A : Mouse.{u}) : Prop := ∀ a : Carrier A, a.1 ∩ A.measure ∈ A.carrier

private def TraceMap {A B : Mouse.{u}} (e : Carrier A → Carrier B) : Prop :=
  ∀ a t : Carrier A, t.1 = a.1 ∩ A.measure → (e t).1 = (e a).1 ∩ B.measure

private theorem sep_mem_eq_inter (a b : ZFSet.{u}) : ZFSet.sep (fun x => x ∈ b) a = a ∩ b := by
  ext x
  rw [ZFSet.mem_sep, ZFSet.mem_inter]

private theorem BClosed.inter_mem {A : ZFSet.{u}} (hA : BClosed A)
    (a b : {x // x ∈ A}) : a.1 ∩ b.1 ∈ A := by
  have hm := BClosed.sep hA a (fun _ : Unit => b)
    (P := fun x e => x ∈ e ()) (BDef.mem none (some ()))
  exact sep_mem_eq_inter a.1 b.1 ▸ hm

private theorem BElementary.inter {A B : Mouse.{u}} {e : Carrier A → Carrier B}
    (he : BElementary e) (a b c : Carrier A) (hc : c.1 = a.1 ∩ b.1) :
    (e c).1 = (e a).1 ∩ (e b).1 := by
  let v : Option (Option Unit) → Carrier A := fun i => i.elim c (fun j => j.elim a (fun _ => b))
  have hop := BOperation.sep (P := fun x (v : Unit → ZFSet.{u}) => x ∈ v ())
    (BDef.mem none (some ()))
  have h : c.1 = ZFSet.sep (fun x => x ∈ b.1) a.1 := hc.trans (sep_mem_eq_inter _ _).symm
  have hh := (he _ _ hop.1 v).mp h
  exact hh.trans (sep_mem_eq_inter _ _)

private def FilterMeetUp (M : Mouse.{u}) : Prop :=
  (∀ X ∈ M.measure, ∀ Y ∈ M.measure, X ∩ Y ∈ M.measure) ∧
  (∀ X ∈ M.measure, ∀ Y ∈ M.carrier, X ⊆ Y → Y ⊆ M.critical → Y ∈ M.measure)

private theorem event_on_large {M : Mouse.{u}} (hM : FilterMeetUp M)
    {E : ZFSet.{u}} (hE : E ∈ M.measure) {P Q : Index M → Prop}
    (hP : truthSet M.critical P ∈ M.carrier) (hQ : truthSet M.critical Q ∈ M.carrier)
    (h : ∀ i : Index M, i.1 ∈ E → (P i ↔ Q i)) :
    truthSet M.critical P ∈ M.measure ↔ truthSet M.critical Q ∈ M.measure := by
  have he : E ∩ truthSet M.critical P = E ∩ truthSet M.critical Q := by
    apply ZFSet.ext
    intro x
    rw [ZFSet.mem_inter, ZFSet.mem_inter, truthSet, truthSet, ZFSet.mem_sep, ZFSet.mem_sep]
    apply and_congr_right
    intro hx
    apply and_congr_right
    intro hk
    exact exists_congr fun t => h ⟨x, t⟩ hx
  have hsu (R : Index M → Prop) : truthSet M.critical R ⊆ M.critical :=
    fun _ hx => (ZFSet.mem_sep.mp hx).1
  constructor
  · intro hp
    exact hM.2 _ (he ▸ hM.1 _ hE _ hp) _ hQ (fun _ hx => (ZFSet.mem_inter.mp hx).2) (hsu Q)
  · intro hq
    exact hM.2 _ (he.symm ▸ hM.1 _ hE _ hq) _ hP (fun _ hx => (ZFSet.mem_inter.mp hx).2) (hsu P)

private theorem pure_mem_event {A : Mouse.{u}} (hA : BClosed A.carrier)
    (f g : InternalFunction A) : truthSet A.critical (fun i => (f.1 i).1 ∈ (g.1 i).1) ∈ A.carrier :=
  event_mem hA (BDef.mem false true) (fun b => if b then g else f)

private theorem measure_event_mem {A : Mouse.{u}} (hA : BClosed A.carrier) (ha : Amenable A)
    (hconst : ∀ x, ∃ g : InternalFunction A, ∀ i, g.1 i = x) (f : InternalFunction A) :
    truthSet A.critical (fun i => (f.1 i).1 ∈ A.measure) ∈ A.carrier := by
  obtain ⟨a, hfa⟩ := BClosed.range_bound hA f
  let t : Carrier A := ⟨a.1 ∩ A.measure, ha a⟩
  obtain ⟨g, hg⟩ := hconst t
  have hp (i : Index A) : (f.1 i).1 ∈ (g.1 i).1 ↔ (f.1 i).1 ∈ A.measure := by
    rw [hg i]
    change _ ∈ a.1 ∩ A.measure ↔ _
    simp [ZFSet.mem_inter, hfa i]
  simpa only [hp] using pure_mem_event hA f g

private theorem trace_of_rep {A B : Mouse.{u}} {j : Carrier A → Carrier B}
    (hA : BClosed A.carrier) (ha : Amenable A) (hμ : FilterMeetUp A)
    (p : InternalFunction A → Carrier B) (hp : Function.Surjective p)
    (hpm : ∀ f g, (p f).1 ∈ (p g).1 ↔
      truthSet A.critical (fun t => (f.1 t).1 ∈ (g.1 t).1) ∈ A.measure)
    (hpu : ∀ f, (p f).1 ∈ B.measure ↔ truthSet A.critical (fun i => (f.1 i).1 ∈ A.measure) ∈ A.measure)
    (hpc : ∀ x f, (∀ i, f.1 i = x) → j x = p f)
    (hpf : ∀ x, ∃ f : InternalFunction A, ∀ i, f.1 i = x)
    (f : InternalFunction A) (a t : Carrier A) (hfa : ∀ i : Index A, (f.1 i).1 ⊆ a.1)
    (ht : t.1 = a.1 ∩ A.measure) : (p f).1 ∩ B.measure = (p f).1 ∩ (j t).1 := by
  obtain ⟨g, hg⟩ := hpf t
  apply ZFSet.ext
  intro x
  rw [ZFSet.mem_inter, ZFSet.mem_inter]
  apply and_congr_right
  intro hx
  let x' : Carrier B := ⟨x, B.transitive (p f).1 (p f).2 hx⟩
  obtain ⟨s, hs⟩ := hp x'
  change x'.1 ∈ B.measure ↔ x'.1 ∈ (j t).1
  have hx' : x'.1 ∈ (p f).1 := hx
  rw [← hs] at hx' ⊢
  rw [hpc t g hg, hpu, hpm]
  apply event_on_large hμ ((hpm s f).mp hx') (measure_event_mem hA ha hpf s)
    (pure_mem_event hA s g)
  intro z hz
  have hz' : ∃ hh : z.1 ∈ A.critical, (s.1 ⟨z.1, hh⟩).1 ∈ (f.1 ⟨z.1, hh⟩).1 := (ZFSet.mem_sep.mp hz).2
  obtain ⟨_, hzf⟩ := hz'
  rw [hg z, ht, ZFSet.mem_inter]
  exact ⟨fun h => ⟨hfa z hzf, h⟩, And.right⟩

private theorem amenable_ultrapower {A B : Mouse.{u}} {j : Carrier A → Carrier B}
    (hA : BClosed A.carrier) (hB : BClosed B.carrier) (ha : Amenable A) (hμ : FilterMeetUp A)
    (hj : isUltrapower A B j) : Amenable B := by
  obtain ⟨p, hp, _, hpm, hpu, hpc, hpf⟩ := hj
  intro x
  obtain ⟨f, rfl⟩ := hp x
  obtain ⟨r, hr⟩ := BClosed.range_bound hA f
  let a : Carrier A := ⟨r.1.sUnion, BClosed.sUnion hA r⟩
  let t : Carrier A := ⟨a.1 ∩ A.measure, ha a⟩
  have hfa (z : Index A) : (f.1 z).1 ⊆ a.1 :=
    fun _ hx => ZFSet.mem_sUnion.mpr ⟨_, hr z, hx⟩
  rw [trace_of_rep hA ha hμ p hp hpm hpu hpc hpf f a t hfa rfl]
  exact BClosed.inter_mem hB (p f) (j t)

private theorem amenable_iteration_map {A B : Mouse.{u}} {j : Carrier A → Carrier B}
    (hA : BClosed A.carrier) (ha : Amenable A) (hμ : FilterMeetUp A)
    (hj : isUltrapower A B j) (he : BElementary j) : TraceMap j := by
  obtain ⟨p, hp, _, hpm, hpu, hpc, hpf⟩ := hj
  intro a t ht
  obtain ⟨f, hf⟩ := hpf a
  have hfa (z : Index A) : (f.1 z).1 ⊆ a.1 := by rw [hf z]
  have h := trace_of_rep hA ha hμ p hp hpm hpu hpc hpf f a t hfa ht
  rw [← hpc a f hf] at h
  have hsub := (he Bool _ (BDef.subset false true) (fun b => if b then a else t)).mp
    (show t.1 ⊆ a.1 from fun _ hx => (ZFSet.mem_inter.mp (ht ▸ hx)).1)
  have hta : (j a).1 ∩ (j t).1 = (j t).1 := by
    ext x
    rw [ZFSet.mem_inter]
    exact ⟨And.right, fun hx => ⟨hsub hx, hx⟩⟩
  exact hta.symm.trans h.symm

private theorem ultrapower_event_measure {A B C : Mouse.{u}} {j : Carrier A → Carrier C}
    (hj : isUltrapower A C j) {e : Carrier A → Carrier B}
    (he : BElementary e) (hc : (e ⟨A.critical, A.critical_mem⟩).1 = B.critical)
    (hA : BClosed A.carrier) (ha : Amenable A) (ht : TraceMap e)
    (hm : ∀ x : Carrier A, x.1 ∈ A.measure ↔ (e x).1 ∈ B.measure)
    (push : InternalFunction A → InternalFunction B)
    (hg : ∀ f, internalGraph (push f) = e (internalGraph f)) (f : InternalFunction A) :
    truthSet A.critical (fun i => (f.1 i).1 ∈ A.measure) ∈ A.measure ↔
      truthSet B.critical (fun i => ((push f).1 i).1 ∈ B.measure) ∈ B.measure := by
  obtain ⟨a, hfa⟩ := BClosed.range_bound hA f
  let t : Carrier A := ⟨_, ha a⟩
  obtain ⟨p, hp, hpe, hpm, hpu, hpc, hpf⟩ := hj
  obtain ⟨g, hg'⟩ := hpf t
  have hga := push_pointwise he hc (hg f) a (P := fun x y => x ∈ y) (BDef.mem false true) hfa
  have hgt := push_pointwise he hc (hg g) t (P := fun x y => x = y) (BDef.eq false true)
    (fun i => congrArg Subtype.val (hg' i))
  let v : Bool → InternalFunction A := fun b => if b then g else f
  have h := event_agreement he hc hA hm push hg (BDef.mem false true) v
  have haeq (i : Index A) : (f.1 i).1 ∈ (g.1 i).1 ↔ (f.1 i).1 ∈ A.measure := by
    rw [hg' i]
    change _ ∈ a.1 ∩ A.measure ↔ _
    simp [ZFSet.mem_inter, hfa i]
  have hbeq (i : Index B) : ((push f).1 i).1 ∈ ((push g).1 i).1 ↔
      ((push f).1 i).1 ∈ B.measure := by
    rw [hgt i, ht a t rfl]
    simp [ZFSet.mem_inter, hga i]
  simpa only [v, Bool.false_eq_true, if_false, if_true, haeq, hbeq] using h

private def BoundedLos {A B : Mouse.{u}} (collapse : InternalFunction A → Carrier B) : Prop :=
  ∀ (α : Type) [Finite α] (P : (α → ZFSet.{u}) → Prop), BDef P →
    ∀ f : α → InternalFunction A, P (fun j => (collapse (f j)).1) ↔
      truthSet A.critical (fun i => P (fun j => ((f j).1 i).1)) ∈ A.measure

private theorem BDef.finForall {γ : Type} [Finite γ] [Finite α] {P : γ → (α → ZFSet.{u}) → Prop}
    (h : ∀ j, BDef (P j)) : BDef (fun e => ∀ j, P j e) := by
  classical
  letI := Fintype.ofFinite γ
  have hs (s : Finset γ) : BDef (fun e => ∀ j ∈ s, P j e) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨BForm.bot.imp BForm.bot, fun _ => by simp [BForm.holds]⟩
    | insert j s hj ih => exact ((h j).conj ih).iff (fun _ => by simp)
  exact (hs Finset.univ).iff (fun _ => by simp)

private theorem hasEval_bounded (g x : α) : BDef (fun e : α → ZFSet.{u} =>
    ∃! y, ZFSet.pair (e x) y ∈ e g) := by
  have htrue : BDef (fun _ : Option α → ZFSet.{u} => True) :=
    ⟨BForm.bot.imp BForm.bot, fun _ => by simp [BForm.holds]⟩
  apply ((BDef.lookup g x (P := fun _ _ => True) htrue).conj (uniqueAt_bounded g x)).iff
  intro e
  constructor
  · rintro ⟨⟨y, hy, _⟩, hu⟩
    exact ⟨y, hy, fun z hz => hu z y hz hy⟩
  · rintro ⟨y, hy, hu⟩
    exact ⟨⟨y, hy, trivial⟩, fun a b ha hb => (hu a ha).trans (hu b hb).symm⟩

private def EvalOp {α : Type} (P : ZFSet.{u} → (α → ZFSet.{u}) → Prop)
    (x y : ZFSet.{u}) (e : Option α → ZFSet.{u}) : Prop :=
  let good := ∀ j, ∃! w, ZFSet.pair x w ∈ e (some j)
  (good ∧ ∃ w, (∀ j, ZFSet.pair x (w j) ∈ e (some j)) ∧ P y w) ∨
    (¬ good ∧ y = e none)

private theorem pair_component_mem {A g x y : ZFSet.{u}} (hA : A.IsTransitive)
    (hg : g ∈ A) (hxy : ZFSet.pair x y ∈ g) : y ∈ A := by
  let z : ZFSet.{u} := insert x {y}
  have hz : z ∈ ZFSet.pair x y := by
    change z ∈ insert ({x} : ZFSet.{u}) {z}
    simp [ZFSet.mem_insert_iff]
  have hy : y ∈ z := by simp [z, ZFSet.mem_insert_iff]
  exact hA _ (hA _ (hA _ hg hxy) hz) hy

private theorem BOperation.eval [Finite α] {P : ZFSet.{u} → (α → ZFSet.{u}) → Prop}
    (hP : BOperation P) : BOperation (fun y (e : Option (Option α) → ZFSet.{u}) =>
      EvalOp P (e none) y (e ∘ some)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · let β := Option (Option (Option α))
    let y : β := none
    let x : β := some none
    let g (j : α) : β := some (some (some j))
    have hgood := BDef.finForall (fun j => hasEval_bounded (g j) x)
    have hlook : BDef (fun e : β → ZFSet.{u} => ∃ w : α → ZFSet.{u},
        (∀ j, ZFSet.pair (e x) (w j) ∈ e (g j)) ∧ P (e y) w) :=
      BDef.lookup_many (P := fun w (e : β → ZFSet.{u}) => P (e y) w)
        (hP.1.rename (fun i => i.elim (.inr y) Sum.inl)) g x
    exact (hgood.conj hlook).disj (hgood.neg.conj (BDef.eq y (some (some none))))
  · intro e y z hy hz
    rcases hy with ⟨hy, v, hv, hp⟩ | ⟨hy, rfl⟩ <;>
      rcases hz with ⟨hz, w, hw, hq⟩ | ⟨hz, rfl⟩
    · have he : v = w := by
        funext j
        obtain ⟨r, hr, hu⟩ := hy j
        exact (hu _ (hv j)).trans (hu _ (hw j)).symm
      exact hP.2.1 _ _ _ hp (he.symm ▸ hq)
    · exact False.elim (hz hy)
    · exact False.elim (hy hz)
    · rfl
  · intro A hA e
    by_cases h : ∀ j, ∃! w, ZFSet.pair (e none).1 w ∈ (e (some (some j))).1
    · let w (j : α) := (h j).exists.choose
      have hw (j : α) := (h j).exists.choose_spec
      let v (j : α) : {x // x ∈ A} := ⟨w j, pair_component_mem hA.1 (e (some (some j))).2 (hw j)⟩
      obtain ⟨y, hy⟩ := hP.2.2 A hA v
      exact ⟨y, Or.inl ⟨h, w, hw, hy⟩⟩
    · exact ⟨e (some none), Or.inr ⟨h, rfl⟩⟩

private theorem BClosed.of_boundedLos {A B : Mouse.{u}} (hA : BClosed A.carrier)
    (hμ : A.critical ∈ A.measure) (p : InternalFunction A → Carrier B)
    (hp : Function.Surjective p) (hl : BoundedLos p) : BClosed B.carrier := by
  classical
  intro α _ P hP v
  let f (j : α) := (hp (v j)).choose
  have hf (j : α) : p (f j) = v j := (hp (v j)).choose_spec
  have hx (i : Index A) : ∃ y : Carrier A, P y.1 (fun j => ((f j).1 i).1) :=
    hA α P hP (fun j => (f j).1 i)
  let g (i : Index A) := (hx i).choose
  let d : Carrier A := ⟨A.critical, A.critical_mem⟩
  let e : Option α → Carrier A := fun j => j.elim d (internalGraph ∘ f)
  have hm : S_mo_351894.graph (fun i => (g i).1) ∈ A.carrier := by
    refine BClosed.graph hA hP.eval d e (fun i => (g i).1) ?_
    intro i
    refine Or.inl ⟨?_, _, ?_, (hx i).choose_spec⟩
    · intro j
      exact ⟨_, (mem_graph i _).mpr rfl, fun y hy => (mem_graph i y).mp hy⟩
    · exact fun j => (mem_graph i _).mpr rfl
  let g' : InternalFunction A := ⟨g, hm⟩
  let w : Option α → InternalFunction A := fun j => j.elim g' f
  have htop : truthSet A.critical (fun i => P ((w none).1 i).1
      (fun j => ((w (some j)).1 i).1)) = A.critical := by
    ext x
    rw [truthSet, ZFSet.mem_sep]
    exact ⟨And.left, fun hix => ⟨hix, hix, (hx ⟨x, hix⟩).choose_spec⟩⟩
  have hh := (hl (Option α) _ hP.1 w).mpr (htop.symm ▸ hμ)
  exact ⟨p g', by simpa only [w, Option.elim_none, Option.elim_some, Function.comp_def, hf] using hh⟩

private theorem copying_step {A B A' B' : Mouse.{u}}
    {i : Carrier A → Carrier A'} {j : Carrier B → Carrier B'}
    {e : Carrier A → Carrier B} (he : BElementary e)
    (hic : (i ⟨A.critical, A.critical_mem⟩).1 = A'.critical)
    (hjc : (j ⟨B.critical, B.critical_mem⟩).1 = B'.critical)
    (hc : (e ⟨A.critical, A.critical_mem⟩).1 = B.critical)
    (hA : BClosed A.carrier) (hB : BClosed B.carrier) (ha : Amenable A) (hb : Amenable B)
    (hAμ : FilterMeetUp A) (hBμ : FilterMeetUp B) (ht : TraceMap e)
    (hm : ∀ x : Carrier A, x.1 ∈ A.measure ↔ (e x).1 ∈ B.measure)
    (hBtop : B.critical ∈ B.measure)
    (hi : isUltrapower A A' i) (hj : isUltrapower B B' j)
    (hLosI : ∀ p : InternalFunction A → Carrier A', Function.Surjective p →
      (∀ f g, p f = p g ↔ truthSet A.critical (fun i => f.1 i = g.1 i) ∈ A.measure) →
      (∀ f g, (p f).1 ∈ (p g).1 ↔
        truthSet A.critical (fun t => (f.1 t).1 ∈ (g.1 t).1) ∈ A.measure) →
      (∀ x, ∃ g : InternalFunction A, ∀ i, g.1 i = x) → BoundedLos p)
    (hLosJ : ∀ q : InternalFunction B → Carrier B', Function.Surjective q →
      (∀ f g, q f = q g ↔ truthSet B.critical (fun i => f.1 i = g.1 i) ∈ B.measure) →
      (∀ f g, (q f).1 ∈ (q g).1 ↔
        truthSet B.critical (fun t => (f.1 t).1 ∈ (g.1 t).1) ∈ B.measure) →
      (∀ x, ∃ g : InternalFunction B, ∀ i, g.1 i = x) → BoundedLos q) :
    ∃ k : Carrier A' → Carrier B', BElementary k ∧ TraceMap k ∧
      (∀ x, k (i x) = j (e x)) ∧
      (∀ x : Carrier A', x.1 ∈ A'.measure ↔ (k x).1 ∈ B'.measure) ∧
      (k ⟨A'.critical, A'.critical_mem⟩).1 = B'.critical ∧
      (∀ c : Carrier B, c.1.IsTransitive → (∀ x : Carrier A, (e x).1 ∈ c.1) →
        ∀ x : Carrier A', (k x).1 ∈ (j c).1) := by
  classical
  obtain ⟨push, hg⟩ := push_graph he hc
  have hμ := ultrapower_event_measure hi he hc hA ha ht hm push hg
  obtain ⟨p, hp, hpe, hpm, hpu, hpc, hpf⟩ := hi
  obtain ⟨q, hq, hqe, hqm, hqu, hqc, hqf⟩ := hj
  have hlI := hLosI p hp hpe hpm hpf
  have hlJ := hLosJ q hq hqe hqm hqf
  let k (x : Carrier A') := q (push (hp x).choose)
  have hrep (f : InternalFunction A) : k (p f) = q (push f) := by
    let g := (hp (p f)).choose
    have hfg := (hp (p f)).choose_spec
    let v : Bool → InternalFunction A := fun b => if b then f else g
    have hx := (hpe g f).mp hfg
    have he := event_agreement he hc hA hm push hg (BDef.eq false true) v
    change (truthSet A.critical (fun t => (g.1 t).1 = (f.1 t).1) ∈ A.measure ↔
      truthSet B.critical (fun t => ((push g).1 t).1 = ((push f).1 t).1) ∈ B.measure) at he
    have hx' : truthSet A.critical (fun t => (g.1 t).1 = (f.1 t).1) ∈ A.measure := by
      simpa only [Subtype.ext_iff] using hx
    change q (push g) = q (push f)
    apply (hqe _ _).mpr
    simpa only [v, Bool.false_eq_true, if_false, if_true, Subtype.ext_iff]
      using he.mp hx'
  have hcomm (x : Carrier A) : k (i x) = j (e x) := by
    obtain ⟨f, hf⟩ := hpf x
    have hh := push_pointwise he hc (hg f) x (P := fun x y => x = y) (BDef.eq false true)
      (fun t => congrArg Subtype.val (hf t))
    rw [hpc x f hf, hrep]
    exact (hqc (e x) (push f) (fun t => Subtype.ext (hh t))).symm
  have hk : BElementary k := by
    intro α _ P hP v
    let f : α → InternalFunction A := fun a => (hp (v a)).choose
    have hf (a : α) : p (f a) = v a := (hp (v a)).choose_spec
    have hq (a : α) : k (v a) = q (push (f a)) := by rw [← hf a, hrep]
    have h := (hlI α P hP f).trans ((event_agreement he hc hA hm push hg hP f).trans
      (hlJ α P hP (push ∘ f)).symm)
    simpa only [hf, hq, Function.comp_apply] using h
  refine ⟨k, hk, ?_, hcomm, ?_, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨f, rfl⟩ := hp x
    obtain ⟨r, hr⟩ := BClosed.range_bound hA f
    let a : Carrier A := ⟨r.1.sUnion, BClosed.sUnion hA r⟩
    let t : Carrier A := ⟨a.1 ∩ A.measure, ha a⟩
    have hfa (z : Index A) : (f.1 z).1 ⊆ a.1 :=
      fun _ hx => ZFSet.mem_sUnion.mpr ⟨_, hr z, hx⟩
    have hga := push_pointwise he hc (hg f) a (P := fun x y => x ⊆ y) (BDef.subset false true) hfa
    have hsrc := trace_of_rep hA ha hAμ p hp hpm hpu hpc hpf f a t hfa rfl
    have htgt := trace_of_rep hB hb hBμ q hq hqm hqu hqc hqf (push f) (e a) (e t) hga (ht a t rfl)
    have hy := hk.inter (p f) (i t) y (hxy.trans hsrc)
    rw [hrep, hcomm] at hy
    rw [hrep]
    exact hy.trans htgt.symm
  · intro x
    obtain ⟨f, rfl⟩ := hp x
    rw [hrep, hpu, hqu]
    exact hμ f
  · let c : Carrier A := ⟨A.critical, A.critical_mem⟩
    have hi' : i c = ⟨A'.critical, A'.critical_mem⟩ := Subtype.ext hic
    have he' : e c = ⟨B.critical, B.critical_mem⟩ := Subtype.ext hc
    rw [← hi', hcomm, he']
    exact hjc
  · intro c hct hb x
    obtain ⟨f, rfl⟩ := hp x
    obtain ⟨r, hfa⟩ := BClosed.range_bound hA f
    have hga := push_pointwise he hc (hg f) r (P := fun x y => x ∈ y) (BDef.mem false true) hfa
    obtain ⟨g, hgc⟩ := hqf c
    rw [hrep, hqc c g hgc]
    apply (hqm _ _).mpr
    have htop : truthSet B.critical (fun t => ((push f).1 t).1 ∈ (g.1 t).1) = B.critical := by
      apply ZFSet.ext
      intro a
      rw [truthSet, ZFSet.mem_sep]
      constructor
      · exact And.left
      · intro h
        refine ⟨h, h, ?_⟩
        rw [hgc]
        exact hct _ (hb r) (hga ⟨a, h⟩)
    rw [htop]
    exact hBtop

private theorem BOperation.pickUnique {P : ZFSet.{u} → (α → ZFSet.{u}) → Prop}
    (hP : BDef (fun v => P (v none) (v ∘ some))) (a : α) :
    BOperation (fun y e =>
      (y ∈ e a ∧ P y e ∧ ∀ z ∈ e a, P z e → z = y) ∨
      ((¬ ∃ z ∈ e a, P z e ∧ ∀ w ∈ e a, P w e → w = z) ∧ y = e a)) := by
  classical
  have hOne : BDef (fun v : Option α → ZFSet.{u} =>
      v none ∈ v (some a) ∧ P (v none) (v ∘ some) ∧
        ∀ z ∈ v (some a), P z (v ∘ some) → z = v none) := by
    have hUniq := (hP.rename (fun i => i.elim none (some ∘ some))).imp
      (BDef.eq none (some none))
    exact (BDef.mem none (some a)).conj (hP.conj
      (BDef.all (some a) (P := fun z v => P z (v ∘ some) → z = v none) hUniq))
  have hHas : BDef (fun e : α → ZFSet.{u} =>
      ∃ z ∈ e a, P z e ∧ ∀ w ∈ e a, P w e → w = z) := by
    apply (BDef.ex a (P := fun z e => z ∈ e a ∧ P z e ∧
      ∀ w ∈ e a, P w e → w = z) hOne).iff
    intro e
    exact ⟨fun ⟨z, hz, _, hp, hu⟩ => ⟨z, hz, hp, hu⟩,
      fun ⟨z, hz, hp, hu⟩ => ⟨z, hz, hz, hp, hu⟩⟩
  refine ⟨hOne.disj ((hHas.rename some).neg.conj (BDef.eq none (some a))), ?_, ?_⟩
  · intro e y z hy hz
    rcases hy with ⟨hy, hp, hu⟩ | ⟨hn, rfl⟩ <;>
      rcases hz with ⟨hz, hq, hv⟩ | ⟨hn', rfl⟩
    · exact hv y hy hp
    · exact False.elim (hn' ⟨y, hy, hp, hu⟩)
    · exact False.elim (hn ⟨z, hz, hq, hv⟩)
    · rfl
  · intro A hA e
    by_cases h : ∃ z ∈ (e a).1, P z (fun i => (e i).1) ∧
        ∀ w ∈ (e a).1, P w (fun i => (e i).1) → w = z
    · obtain ⟨z, hz, hp, hu⟩ := h
      exact ⟨⟨z, hA.1 _ (e a).2 hz⟩, Or.inl ⟨hz, hp, hu⟩⟩
    · exact ⟨e a, Or.inr ⟨h, rfl⟩⟩

private theorem bounded_predicate_minimum [Finite α] {A : ZFSet.{u}}
    (hA : BClosed A) (d r : {x // x ∈ A}) (hr : wellOrdersIn A d.1 r.1)
    (b : {x // x ∈ A}) (e : α → {x // x ∈ A}) (hbd : b.1 ⊆ d.1)
    {P : ZFSet.{u} → (α → ZFSet.{u}) → Prop}
    (hP : BDef (fun v => P (v none) (v ∘ some)))
    (hex : ∃ x ∈ b.1, P x (fun i => (e i).1)) :
    ∃! x, x ∈ b.1 ∧ P x (fun i => (e i).1) ∧
      ∀ y ∈ b.1, P y (fun i => (e i).1) → ZFSet.pair y x ∉ r.1 := by
  let s := ZFSet.sep (fun x => P x (fun i => (e i).1)) b.1
  have hs : s ∈ A := hA.sep b e hP
  have hsub : s ⊆ d.1 := fun _ hx => hbd (ZFSet.mem_sep.mp hx).1
  have hn : s ≠ ∅ := by
    obtain ⟨x, hx, hp⟩ := hex
    have hx' : x ∈ s := ZFSet.mem_sep.mpr ⟨hx, hp⟩
    intro h
    simpa [h] using hx'
  obtain ⟨x, hx, hleast⟩ := hr.2.2.2.2 s hs hsub hn
  obtain ⟨hxb, hxp⟩ := ZFSet.mem_sep.mp hx
  have hmin y (hy : y ∈ b.1) (hp : P y (fun i => (e i).1)) :
      ZFSet.pair y x ∉ r.1 :=
    hleast y (ZFSet.mem_sep.mpr ⟨hy, hp⟩)
  refine ⟨x, ⟨hxb, hxp, hmin⟩, ?_⟩
  rintro y ⟨hyb, hyp, hym⟩
  rcases hr.2.2.2.1 y (hbd hyb) x (hbd hxb) with h | h | h
  · exact h
  · exact False.elim (hmin y hyb hyp h)
  · exact False.elim (hym x hxb hxp h)

private theorem mem_truthSet_of_mem {K : ZFSet.{u}}
    (P : {x : ZFSet.{u} // x ∈ K} → Prop) {x : ZFSet.{u}} (hx : x ∈ K) :
    x ∈ truthSet K P ↔ P ⟨x, hx⟩ := by
  rw [truthSet, ZFSet.mem_sep]
  exact ⟨fun ⟨_, _, hp⟩ => hp, fun hp => ⟨hx, hx, hp⟩⟩

private theorem truthSet_subset {K : ZFSet.{u}}
    (P : {x : ZFSet.{u} // x ∈ K} → Prop) : truthSet K P ⊆ K :=
  fun _ hx => (ZFSet.mem_sep.mp hx).1

private theorem truthSet_mono {K : ZFSet.{u}}
    {P Q : {x : ZFSet.{u} // x ∈ K} → Prop} (h : ∀ i, P i → Q i) :
    truthSet K P ⊆ truthSet K Q := by
  intro x hx
  have hk := truthSet_subset P hx
  exact (mem_truthSet_of_mem Q hk).mpr (h _ ((mem_truthSet_of_mem P hk).mp hx))

private theorem truthSet_and {K : ZFSet.{u}}
    (P Q : {x : ZFSet.{u} // x ∈ K} → Prop) :
    truthSet K (fun i => P i ∧ Q i) = truthSet K P ∩ truthSet K Q := by
  apply ZFSet.ext
  intro x
  by_cases hx : x ∈ K
  · rw [ZFSet.mem_inter, mem_truthSet_of_mem _ hx, mem_truthSet_of_mem _ hx,
      mem_truthSet_of_mem _ hx]
  · constructor
    · exact fun h => False.elim (hx (truthSet_subset _ h))
    · exact fun h => False.elim (hx (truthSet_subset _ (ZFSet.mem_inter.mp h).1))

private theorem truthSet_not {K : ZFSet.{u}}
    (P : {x : ZFSet.{u} // x ∈ K} → Prop) :
    truthSet K (fun i => ¬ P i) = K \ truthSet K P := by
  apply ZFSet.ext
  intro x
  rw [ZFSet.mem_sdiff]
  by_cases hx : x ∈ K
  · rw [mem_truthSet_of_mem (fun i => ¬ P i) hx, mem_truthSet_of_mem P hx]
    exact ⟨fun h => ⟨hx, h⟩, And.right⟩
  · exact ⟨fun h => False.elim (hx (truthSet_subset _ h)), fun h => False.elim (hx h.1)⟩

private structure GoodFilter (M : Mouse.{u}) : Prop where
  top : M.critical ∈ M.measure
  proper : (∅ : ZFSet.{u}) ∉ M.measure
  sub : ∀ X ∈ M.measure, X ⊆ M.critical
  meetUp : FilterMeetUp M
  decide : ∀ X ∈ M.carrier, X ⊆ M.critical → X ∈ M.measure ∨ M.critical \ X ∈ M.measure

private def HasWellOrders (A : Mouse.{u}) : Prop :=
  ∀ b : Carrier A, ∃ d r : Carrier A, b.1 ⊆ d.1 ∧ wellOrdersIn A.carrier d.1 r.1

private theorem truthSet_full {M : Mouse.{u}} {P : Index M → Prop} (h : ∀ i, P i) :
    truthSet M.critical P = M.critical := by
  ext x
  exact ⟨fun hx => truthSet_subset P hx, fun hx => (mem_truthSet_of_mem P hx).mpr (h _)⟩

private theorem truthSet_false {M : Mouse.{u}} : truthSet M.critical (fun _ => False) = ∅ := by
  ext x
  simp [truthSet]

private theorem option_eval {α β γ : Type*} (f : β → γ) (x : β) (v : α → β) (i : Option α) :
    f (i.elim x v) = i.elim (f x) (f ∘ v) := by cases i <;> rfl

private theorem option_eta {α β : Type*} (v : Option α → β) :
    (fun i => i.elim (v none) (v ∘ some)) = v := by
  funext i
  cases i <;> rfl

private theorem option_internal_val {A : Mouse.{u}} (g : InternalFunction A)
    (f : α → InternalFunction A) (t : Index A) (i : Option α) :
    ((i.elim g f).1 t).1 = i.elim (g.1 t).1 (fun j => ((f j).1 t).1) := by cases i <;> rfl

private theorem option_carrier_val {A : Mouse.{u}} (x : Carrier A)
    (v : α → Carrier A) (i : Option α) :
    (i.elim x v).1 = i.elim x.1 (fun j => (v j).1) := by cases i <;> rfl

private theorem GoodFilter.mono {M : Mouse.{u}} (μ : GoodFilter M)
    {P Q : Index M → Prop} (hQ : truthSet M.critical Q ∈ M.carrier)
    (h : ∀ i, P i → Q i) (hP : truthSet M.critical P ∈ M.measure) :
    truthSet M.critical Q ∈ M.measure :=
  μ.meetUp.2 _ hP _ hQ (truthSet_mono h) (truthSet_subset Q)

private theorem GoodFilter.and_event {M : Mouse.{u}} (μ : GoodFilter M)
    {P Q : Index M → Prop} (hP : truthSet M.critical P ∈ M.carrier)
    (hQ : truthSet M.critical Q ∈ M.carrier) :
    (truthSet M.critical P ∈ M.measure ∧ truthSet M.critical Q ∈ M.measure) ↔
      truthSet M.critical (fun i => P i ∧ Q i) ∈ M.measure := by
  constructor
  · rintro ⟨hp, hq⟩
    rw [truthSet_and]
    exact μ.meetUp.1 _ hp _ hq
  · exact fun h => ⟨μ.mono hP (fun _ h => h.1) h, μ.mono hQ (fun _ h => h.2) h⟩

private theorem GoodFilter.not_event {M : Mouse.{u}} (μ : GoodFilter M)
    (P : Index M → Prop) (hP : truthSet M.critical P ∈ M.carrier) :
    (¬ truthSet M.critical P ∈ M.measure) ↔
      truthSet M.critical (fun i => ¬ P i) ∈ M.measure := by
  constructor
  · rw [truthSet_not]
    exact fun hn => (μ.decide _ hP (truthSet_subset P)).resolve_left hn
  · intro hc hp
    have he := μ.meetUp.1 _ hp _ hc
    rw [← truthSet_and] at he
    have he' : truthSet M.critical (fun i => P i ∧ ¬ P i) = ∅ := by
      ext x
      simp [truthSet]
    exact μ.proper (he' ▸ he)

private theorem BOperation.internal [Finite α] {A : Mouse.{u}} (hA : BClosed A.carrier)
    {P : ZFSet.{u} → (α → ZFSet.{u}) → Prop} (hP : BOperation P)
    (f : α → InternalFunction A) :
    ∃ g : InternalFunction A, ∀ i, P (g.1 i).1 (fun j => ((f j).1 i).1) := by
  classical
  have hx (i : Index A) : ∃ y : Carrier A, P y.1 (fun j => ((f j).1 i).1) :=
    hA α P hP (fun j => (f j).1 i)
  let g (i : Index A) := (hx i).choose
  let d : Carrier A := ⟨A.critical, A.critical_mem⟩
  let e : Option α → Carrier A := fun j => j.elim d (internalGraph ∘ f)
  have hm : S_mo_351894.graph (fun i => (g i).1) ∈ A.carrier := by
    refine BClosed.graph hA hP.eval d e (fun i => (g i).1) ?_
    intro i
    refine Or.inl ⟨?_, _, ?_, (hx i).choose_spec⟩
    · intro j
      exact ⟨_, (mem_graph i _).mpr rfl, fun y hy => (mem_graph i y).mp hy⟩
    · exact fun j => (mem_graph i _).mpr rfl
  exact ⟨⟨g, hm⟩, fun i => (hx i).choose_spec⟩

private theorem least_bounded {P : ZFSet.{u} → (α → ZFSet.{u}) → Prop}
    (hP : BDef (fun v => P (v none) (v ∘ some))) :
    BDef (fun v : Option (Option (Option α)) → ZFSet.{u} =>
      P (v none) (fun j => v (some (some (some j)))) ∧
      ∀ y ∈ v (some none), P y (fun j => v (some (some (some j)))) →
        ZFSet.pair y (v none) ∉ v (some (some none))) := by
  refine (hP.rename (fun i => i.elim none (some ∘ some ∘ some))).conj ?_
  apply BDef.all (some none)
    (P := fun y v => P y (fun j => v (some (some (some j)))) →
      ZFSet.pair y (v none) ∉ v (some (some none)))
  exact (hP.rename (fun i => i.elim none (some ∘ some ∘ some ∘ some))).imp
    (BDef.eval (some (some (some none))) none (some none)).neg

private theorem select_bounded [Finite α] {A : Mouse.{u}} (hA : BClosed A.carrier)
    (hw : HasWellOrders A) (hconst : ∀ x, ∃ g : InternalFunction A, ∀ i, g.1 i = x)
    (b : InternalFunction A) (f : α → InternalFunction A)
    {P : ZFSet.{u} → (α → ZFSet.{u}) → Prop}
    (hP : BDef (fun v => P (v none) (v ∘ some))) :
    ∃ g : InternalFunction A, ∀ i,
      (∃ x ∈ (b.1 i).1, P x (fun j => ((f j).1 i).1)) →
      (g.1 i).1 ∈ (b.1 i).1 ∧ P (g.1 i).1 (fun j => ((f j).1 i).1) := by
  obtain ⟨a, ha⟩ := hA.range_bound b
  let b₀ : Carrier A := ⟨a.1.sUnion, hA.sUnion a⟩
  obtain ⟨d, r, hd, hr⟩ := hw b₀
  obtain ⟨r', hr'⟩ := hconst r
  let e : Option (Option α) → InternalFunction A := fun i => i.elim b (fun j => j.elim r' f)
  obtain ⟨g, hg⟩ := (BOperation.pickUnique
    (P := fun x v => P x (fun j => v (some (some j))) ∧
      ∀ y ∈ v none, P y (fun j => v (some (some j))) →
        ZFSet.pair y x ∉ v (some none)) (least_bounded hP) none).internal hA e
  refine ⟨g, fun i hi => ?_⟩
  specialize hg i
  have hsub : (b.1 i).1 ⊆ d.1 :=
    fun _ hx => hd (ZFSet.mem_sUnion.mpr ⟨_, ha i, hx⟩)
  obtain ⟨x, hx, hu⟩ := bounded_predicate_minimum hA d r hr (b.1 i)
    (fun j => (f j).1 i) hsub hP hi
  dsimp [e] at hg
  rw [hr' i] at hg
  rcases hg with ⟨hm, hp, _⟩ | ⟨hn, _⟩
  · exact ⟨hm, hp.1⟩
  · exact False.elim (hn ⟨x, hx.1, ⟨hx.2.1, hx.2.2⟩,
      fun y hy hp => hu y ⟨hy, hp.1, hp.2⟩⟩)

-- A well-order of a common bound supplies an internal choice of witnesses.
private theorem bounded_los {A B : Mouse.{u}} (hA : BClosed A.carrier)
    (hw : HasWellOrders A) (μ : GoodFilter A)
    (p : InternalFunction A → Carrier B) (hp : Function.Surjective p)
    (hpe : ∀ f g, p f = p g ↔ truthSet A.critical (fun i => f.1 i = g.1 i) ∈ A.measure)
    (hpm : ∀ f g, (p f).1 ∈ (p g).1 ↔ truthSet A.critical
      (fun i => (f.1 i).1 ∈ (g.1 i).1) ∈ A.measure)
    (hconst : ∀ x, ∃ g : InternalFunction A, ∀ i, g.1 i = x) : BoundedLos p := by
  classical
  have go : ∀ (α : Type) [Finite α] (φ : BForm α) (f : α → InternalFunction A),
      φ.holds (fun j => (p (f j)).1) ↔
        truthSet A.critical (fun i => φ.holds (fun j => ((f j).1 i).1)) ∈ A.measure := by
    intro α hfinite φ
    revert hfinite
    induction φ with
    | bot =>
      intro _ f
      simpa [BForm.holds, truthSet_false] using μ.proper
    | eq a b =>
      intro _ f
      simpa only [BForm.holds, Subtype.ext_iff] using hpe (f a) (f b)
    | mem a b =>
      intro _ f
      exact hpm (f a) (f b)
    | imp φ ψ ihφ ihψ =>
      intro _ f
      change (_ → _) ↔ _
      rw [ihφ f, ihψ f]
      let P (i : Index A) := φ.holds (fun j => ((f j).1 i).1)
      let Q (i : Index A) := ψ.holds (fun j => ((f j).1 i).1)
      let pφ : BDef (φ.holds : (_ → ZFSet.{u}) → Prop) := ⟨φ, fun _ => Iff.rfl⟩
      let pψ : BDef (ψ.holds : (_ → ZFSet.{u}) → Prop) := ⟨ψ, fun _ => Iff.rfl⟩
      have hnot := μ.not_event Q (event_mem hA pψ f)
      have hand := μ.and_event (P := P) (Q := fun i => ¬ Q i)
        (event_mem hA pφ f) (event_mem hA pψ.neg f)
      have himp := μ.not_event (fun i => P i ∧ ¬ Q i) (event_mem hA (pφ.conj pψ.neg) f)
      have h : (truthSet A.critical P ∈ A.measure → truthSet A.critical Q ∈ A.measure) ↔
          ¬ (truthSet A.critical P ∈ A.measure ∧ ¬ truthSet A.critical Q ∈ A.measure) := by tauto
      exact h.trans ((not_congr ((and_congr Iff.rfl hnot).trans hand)).trans (himp.trans (by
        have he : (fun i => ¬ (P i ∧ ¬ Q i)) = fun i => P i → Q i := by
          funext i
          exact propext (by tauto)
        rw [he]
        rfl)))
    | @all α a φ ih =>
      intro _ f
      let P (i : Index A) (x : ZFSet.{u}) := ¬ φ.holds (fun j => j.elim x (fun k => ((f k).1 i).1))
      let Q (x : ZFSet.{u}) := ¬ φ.holds (fun j => j.elim x (fun k => (p (f k)).1))
      let E (i : Index A) := ∃ x ∈ ((f a).1 i).1, P i x
      have hE : truthSet A.critical E ∈ A.carrier :=
        event_mem hA (P := fun v => ∃ x ∈ v a, ¬ φ.holds (fun j => j.elim x v))
          ⟨BForm.ex a φ.neg, fun v => BForm.holds_ex _ _ v⟩ f
      have hex : (∃ x ∈ (p (f a)).1, Q x) ↔ truthSet A.critical E ∈ A.measure := by
        have hq (g : InternalFunction A) :
            Q (p g).1 ↔ truthSet A.critical (fun i => P i (g.1 i).1) ∈ A.measure :=
          by simpa only [Q, P, option_eval, option_internal_val, Function.comp_def] using
            (not_congr (ih (fun j => j.elim g f))).trans
              (μ.not_event _ (event_mem hA (P := φ.holds) ⟨φ, fun _ => Iff.rfl⟩ (fun j => j.elim g f)))
        have hc (g : InternalFunction A) :
            truthSet A.critical (fun i => P i (g.1 i).1) ∈ A.carrier :=
          by simpa only [P, BForm.neg, BForm.holds, option_internal_val] using
            event_mem hA (P := φ.neg.holds) ⟨φ.neg, fun _ => Iff.rfl⟩ (fun j => j.elim g f)
        constructor
        · rintro ⟨x, hx, hq'⟩
          obtain ⟨g, hg⟩ := hp ⟨x, B.transitive _ (p (f a)).2 hx⟩
          have hv := congrArg Subtype.val hg
          change (p g).1 = x at hv
          have h := (μ.and_event (pure_mem_event hA g (f a)) (hc g)).mp
            ⟨(hpm _ _).mp (hv.symm ▸ hx), (hq g).mp (hv.symm ▸ hq')⟩
          exact μ.mono hE (fun i hi => ⟨(g.1 i).1, hi⟩) h
        · intro hh
          obtain ⟨g, hg⟩ := select_bounded hA hw hconst (f a) f
            (P := fun x v => ¬ φ.holds (fun j => j.elim x v))
            ⟨φ.neg, fun v => by
              change (¬ φ.holds v) ↔ ¬ φ.holds (fun i => i.elim (v none) (v ∘ some))
              rw [option_eta]⟩
          exact ⟨(p g).1, (hpm _ _).mpr (μ.mono (pure_mem_event hA g (f a))
            (fun i hi => (hg i hi).1) hh), (hq g).mpr (μ.mono (hc g) (fun i hi => (hg i hi).2) hh)⟩
      have hn : (¬ truthSet A.critical E ∈ A.measure) ↔
          truthSet A.critical (fun i => ¬ E i) ∈ A.measure :=
        μ.not_event _ hE
      apply Iff.trans _ ((not_congr hex).trans (hn.trans _))
      · simp only [BForm.holds, Q]; push_neg; rfl
      · apply Iff.of_eq
        congr 2
        funext i
        apply propext
        simp only [E, P, BForm.holds]
        push_neg
        rfl
  intro α _ P hP f
  obtain ⟨φ, hφ⟩ := hP
  simpa only [hφ] using go α φ f

-- Measure atoms can be tested using the trace on the range of a representative.
private inductive Test (α : Type)
  | pure (P : (α → ZFSet.{u}) → Prop) (hP : BDef P)
  | measure (a : α)
  | imp (p q : Test α)

private def Test.holds (e : α → ZFSet.{u}) (m : α → Prop) : Test.{u} α → Prop
  | .pure P _ => P e
  | .measure a => m a
  | .imp p q => p.holds e m → q.holds e m

private def Test.realize {A : Mouse.{u}} (φ : Test.{u} α) (e : α → Carrier A) : Prop :=
  φ.holds (fun a => (e a).1) (fun a => (e a).1 ∈ A.measure)

private theorem Test.definable (φ : Test.{u} α) :
    BDef (fun v : α ⊕ α → ZFSet.{u} =>
      φ.holds (v ∘ Sum.inl) (fun a => v (.inl a) ∈ v (.inr a))) := by
  induction φ with
  | pure P hP => exact hP.rename Sum.inl
  | measure a => exact BDef.mem (Sum.inl a) (Sum.inr a)
  | imp p q hp hq => exact hp.imp hq

private theorem Test.map [Finite α] {A B : Mouse.{u}} {f : Carrier A → Carrier B}
    (he : BElementary f) (hm : ∀ x : Carrier A, x.1 ∈ A.measure ↔ (f x).1 ∈ B.measure)
    (φ : Test.{u} α) (e : α → Carrier A) : φ.realize e ↔ φ.realize (f ∘ e) := by
  induction φ with
  | pure P hP => exact he α P hP e
  | measure a => exact hm (e a)
  | imp p q hp hq => exact imp_congr hp hq

private theorem Test.los [Finite α] {A B : Mouse.{u}} (hA : BClosed A.carrier)
    (ha : Amenable A) (φ : Test.{u} α)
    (p : InternalFunction A → Carrier B) (hl : BoundedLos p)
    (hpm : ∀ f g, (p f).1 ∈ (p g).1 ↔ truthSet A.critical
      (fun i => (f.1 i).1 ∈ (g.1 i).1) ∈ A.measure)
    (hpu : ∀ f, (p f).1 ∈ B.measure ↔
      truthSet A.critical (fun i => (f.1 i).1 ∈ A.measure) ∈ A.measure)
    (hconst : ∀ x, ∃ g : InternalFunction A, ∀ i, g.1 i = x) (f : α → InternalFunction A) :
    φ.realize (p ∘ f) ↔ truthSet A.critical (fun i => φ.realize (fun a => (f a).1 i)) ∈ A.measure := by
  classical
  have hc (a : α) : ∃ g : InternalFunction A, ∀ i,
      ((f a).1 i).1 ∈ (g.1 i).1 ↔ ((f a).1 i).1 ∈ A.measure := by
    obtain ⟨d, hd⟩ := hA.range_bound (f a)
    obtain ⟨g, hg⟩ := hconst ⟨d.1 ∩ A.measure, ha d⟩
    exact ⟨g, fun i => by simp [hg, ZFSet.mem_inter, hd i]⟩
  let g (a : α) := (hc a).choose
  have hg (a : α) (i : Index A) := (hc a).choose_spec i
  have hz : (fun a => (p (f a)).1 ∈ (p (g a)).1) = fun a => (p (f a)).1 ∈ B.measure := by
    funext a
    apply propext
    refine (hpm _ _).trans (Iff.trans ?_ (hpu _).symm)
    have he : (fun i => ((f a).1 i).1 ∈ ((g a).1 i).1) =
        fun i => ((f a).1 i).1 ∈ A.measure := funext fun i => propext (hg a i)
    rw [he]
  have h := hl (α ⊕ α) _ φ.definable (Sum.elim f g)
  have he (i : Index A) : (fun a => ((f a).1 i).1 ∈ ((g a).1 i).1) =
      fun a => ((f a).1 i).1 ∈ A.measure := funext fun a => propext (hg a i)
  change φ.holds (fun a => (p (f a)).1) (fun a => (p (f a)).1 ∈ (p (g a)).1) ↔
    truthSet A.critical (fun i => φ.holds (fun a => ((f a).1 i).1)
      (fun a => ((f a).1 i).1 ∈ ((g a).1 i).1)) ∈ A.measure at h
  rw [hz] at h
  have hh : (fun i => φ.holds (fun a => ((f a).1 i).1)
      (fun a => ((f a).1 i).1 ∈ ((g a).1 i).1)) =
      (fun i => φ.realize (fun a => (f a).1 i)) := by
    funext i
    rw [he i]
    rfl
  rw [hh] at h
  exact h

private def PreservesUniversal {A B : Mouse.{u}} (j : Carrier A → Carrier B) : Prop :=
  ∀ (α β : Type) [Finite α] [Finite β] (φ : Test.{u} (α ⊕ β)) (a : α → Carrier A),
    (∀ b : β → Carrier A, φ.realize (Sum.elim a b)) →
    ∀ b : β → Carrier B, φ.realize (Sum.elim (j ∘ a) b)

private theorem ultrapower_universal {A B : Mouse.{u}} {j : Carrier A → Carrier B}
    (hA : BClosed A.carrier) (ha : Amenable A) (μ : GoodFilter A)
    (hj : isUltrapower A B j)
    (hl : ∀ p : InternalFunction A → Carrier B, Function.Surjective p →
      (∀ f g, p f = p g ↔ truthSet A.critical (fun i => f.1 i = g.1 i) ∈ A.measure) →
      (∀ f g, (p f).1 ∈ (p g).1 ↔ truthSet A.critical
        (fun i => (f.1 i).1 ∈ (g.1 i).1) ∈ A.measure) →
      (∀ x, ∃ g : InternalFunction A, ∀ i, g.1 i = x) → BoundedLos p) :
    PreservesUniversal j := by
  classical
  obtain ⟨p, hp, hpe, hpm, hpu, hpc, hpf⟩ := hj
  intro α β _ _ φ a h b
  let f (x : α) := (hpf (a x)).choose
  let g (x : β) := (hp (b x)).choose
  have hf (x : α) (i : Index A) := (hpf (a x)).choose_spec i
  have hf' (x : α) : p (f x) = j (a x) := (hpc _ _ (hf x)).symm
  have hg (x : β) : p (g x) = b x := (hp (b x)).choose_spec
  have hs (i : Index A) : φ.realize (fun k => (Sum.elim f g k).1 i) := by
    have he : (fun k => (Sum.elim f g k).1 i) = Sum.elim a (fun x => (g x).1 i) := by
      funext k
      cases k with
      | inl x => exact hf x i
      | inr x => rfl
    exact he.symm ▸ h _
  have ht := (φ.los hA ha p (hl p hp hpe hpm hpf) hpm hpu hpf (Sum.elim f g)).mpr
    ((truthSet_full hs).symm ▸ μ.top)
  have he : p ∘ Sum.elim f g = Sum.elim (j ∘ a) b := by
    funext k
    cases k with
    | inl x => exact hf' x
    | inr x => exact hg x
  exact he ▸ ht

private theorem BDef.empty (a : α) : BDef (fun e : α → ZFSet.{u} => e a = ∅) := by
  apply (BDef.all a (P := fun _ _ => False) ⟨.bot, fun _ => Iff.rfl⟩).iff
  intro e
  constructor
  · intro h
    ext x
    exact ⟨fun hx => (h x hx).elim, fun hx => (ZFSet.notMem_empty x hx).elim⟩
  · intro h x hx
    simpa [h] using hx

private theorem BDef.transitive (a : α) : BDef (fun e : α → ZFSet.{u} => (e a).IsTransitive) :=
  BDef.all a (P := fun x e => x ⊆ e a) (BDef.subset none (some a))

private theorem BDef.diff (a b c : α) :
    BDef (fun e : α → ZFSet.{u} => e a = e b \ e c) := by
  apply ((BDef.all a (P := fun x e => x ∈ e b ∧ x ∉ e c)
    ((BDef.mem none (some b)).conj (BDef.mem none (some c)).neg)).conj
    (BDef.all b (P := fun x e => x ∉ e c → x ∈ e a)
      ((BDef.mem none (some c)).neg.imp (BDef.mem none (some a))))).iff
  intro e
  simp only [ZFSet.ext_iff, ZFSet.mem_sdiff]
  exact ⟨fun ⟨hl, hr⟩ x => ⟨hl x, fun hx => hr x hx.1 hx.2⟩,
    fun h => ⟨fun x => (h x).mp, fun x hx hy => (h x).mpr ⟨hx, hy⟩⟩⟩

private theorem BDef.interEq (a b c : α) :
    BDef (fun e : α → ZFSet.{u} => e a = e b ∩ e c) := by
  apply ((BDef.all a (P := fun x e => x ∈ e b ∧ x ∈ e c)
    ((BDef.mem none (some b)).conj (BDef.mem none (some c)))).conj
    (BDef.all b (P := fun x e => x ∈ e c → x ∈ e a)
      ((BDef.mem none (some c)).imp (BDef.mem none (some a))))).iff
  intro e
  simp only [ZFSet.ext_iff, ZFSet.mem_inter]
  exact ⟨fun ⟨hl, hr⟩ x => ⟨hl x, fun hx => hr x hx.1 hx.2⟩,
    fun h => ⟨fun x => (h x).mp, fun x hx hy => (h x).mpr ⟨hx, hy⟩⟩⟩

private theorem BDef.cofinal (a b : α) :
    BDef (fun e : α → ZFSet.{u} => ∀ x ∈ e b, ∃ y ∈ e a, x ∈ y) :=
  BDef.all b (P := fun x e => ∃ y ∈ e a, x ∈ y)
    (BDef.ex (some a) (P := fun y e => e none ∈ y) (BDef.mem (some none) none))

private structure MeasureLaws (A : Mouse.{u}) : Prop extends GoodFilter A where
  trans : A.critical.IsTransitive
  cofinal : ∀ X ∈ A.measure, ∀ x ∈ A.critical, ∃ y ∈ X, x ∈ y

private def Test.atom {P : (α → ZFSet.{u}) → Prop} (hP : BDef P) : Test.{u} α := .pure P hP

private def Test.neg (p : Test.{u} α) : Test.{u} α := p.imp (.pure (fun _ => False) ⟨.bot, fun _ => Iff.rfl⟩)

private def Test.or (p q : Test.{u} α) : Test.{u} α := p.neg.imp q

private theorem MeasureLaws.of_map {A B : Mouse.{u}} {j : Carrier A → Carrier B}
    (hA : MeasureLaws A) (hB : BClosed B.carrier) (h : PreservesUniversal j)
    (hc : (j ⟨A.critical, A.critical_mem⟩).1 = B.critical) : MeasureLaws B := by
  let crit : Unit → Carrier A := fun _ => ⟨A.critical, A.critical_mem⟩
  have transfer (β : Type) [Finite β] (φ : Test.{u} (Unit ⊕ β))
      (hs : ∀ v : β → Carrier A, φ.realize (Sum.elim crit v)) (v : β → Carrier B) :=
    h Unit β φ crit hs v
  have critB (x : Unit) : (j (crit x)).1 = B.critical := hc
  let k₀ : Unit ⊕ Unit := .inl ()
  let x₀ : Unit ⊕ Unit := .inr ()
  have top : (j (crit ())).1 ∈ B.measure :=
    transfer Unit (.measure k₀) (fun _ => hA.top) (fun _ => ⟨B.critical, B.critical_mem⟩)
  have ht : B.critical ∈ B.measure := critB () ▸ top
  have tr : (j (crit ())).1.IsTransitive := transfer Unit (Test.atom (BDef.transitive k₀))
    (fun _ => hA.trans) (fun _ => ⟨B.critical, B.critical_mem⟩)
  have htr : B.critical.IsTransitive := critB () ▸ tr
  have hprop (x : Carrier B) : x.1 = ∅ → x.1 ∉ B.measure := by
    refine transfer Unit ((Test.atom (BDef.empty x₀)).imp ((.measure x₀ : Test.{u} _).neg)) ?_ (fun _ => x)
    intro v hv
    change (v ()).1 = ∅ at hv
    change (v ()).1 ∉ A.measure
    rw [hv]
    exact hA.proper
  have hzero := hB.sep ⟨B.critical, B.critical_mem⟩ (fun _ : Unit => ⟨B.critical, B.critical_mem⟩)
    (P := fun _ _ => False) ⟨.bot, fun _ => Iff.rfl⟩
  have hz : (∅ : ZFSet.{u}) ∈ B.carrier := by
    have he : ZFSet.sep (fun _ => False) B.critical = ∅ := by
      ext x
      simp
    exact he ▸ hzero
  have hs (x : Carrier B) : x.1 ∈ B.measure → x.1 ⊆ B.critical := by
    have hh : x.1 ∈ B.measure → x.1 ⊆ (j (crit ())).1 :=
      transfer Unit ((.measure x₀ : Test.{u} _).imp
        (Test.atom (BDef.subset x₀ k₀))) (fun v hv => hA.sub (v ()).1 hv) (fun _ => x)
    simpa only [critB ()] using hh
  have hco (x : Carrier B) : x.1 ∈ B.measure → ∀ z ∈ B.critical, ∃ y ∈ x.1, z ∈ y := by
    have hh : x.1 ∈ B.measure → ∀ z ∈ (j (crit ())).1, ∃ y ∈ x.1, z ∈ y :=
      transfer Unit ((.measure x₀ : Test.{u} _).imp
        (Test.atom (BDef.cofinal x₀ k₀))) (fun v hv => hA.cofinal (v ()).1 hv) (fun _ => x)
    simpa only [critB ()] using hh
  let x : Unit ⊕ Bool := .inr false
  let y : Unit ⊕ Bool := .inr true
  let k : Unit ⊕ Bool := .inl ()
  have hup (X Y : Carrier B) : X.1 ∈ B.measure → X.1 ⊆ Y.1 → Y.1 ⊆ B.critical → Y.1 ∈ B.measure := by
    have hh := transfer Bool ((.measure x : Test.{u} _).imp
      ((Test.atom (BDef.subset x y)).imp ((Test.atom (BDef.subset y k)).imp (.measure y))))
      (fun v hm hxy hyk => hA.meetUp.2 _ hm _ (v true).2 hxy hyk)
      (fun b => if b then Y else X)
    simpa [Test.realize, Test.holds, Test.atom, x, y, k, Function.comp_apply, critB] using hh
  have hinter (X Y Z : Carrier B) : X.1 ∈ B.measure → Y.1 ∈ B.measure →
      Z.1 = X.1 ∩ Y.1 → Z.1 ∈ B.measure := by
    let a : Unit ⊕ Option Bool := .inr (some false)
    let b : Unit ⊕ Option Bool := .inr (some true)
    let c : Unit ⊕ Option Bool := .inr none
    have hh := transfer (Option Bool) ((.measure a : Test.{u} _).imp
      ((.measure b : Test.{u} _).imp ((Test.atom (BDef.interEq c a b)).imp (.measure c))))
      (fun v hx hy he => by
        change (v none).1 = (v (some false)).1 ∩ (v (some true)).1 at he
        change (v none).1 ∈ A.measure
        rw [he]
        exact hA.meetUp.1 _ hx _ hy)
      (fun i => i.elim Z (fun t => if t then Y else X))
    simpa [Test.realize, Test.holds, Test.atom, a, b, c] using hh
  have hdec (X Y : Carrier B) : X.1 ⊆ B.critical → Y.1 = B.critical \ X.1 →
      ¬ X.1 ∈ B.measure → Y.1 ∈ B.measure := by
    have hh := transfer Bool ((Test.atom (BDef.subset x k)).imp
        ((Test.atom (BDef.diff y k x)).imp ((.measure x : Test.{u} _).or (.measure y))))
      (fun v hs he hn => by
        change (v true).1 = A.critical \ (v false).1 at he
        change (v true).1 ∈ A.measure
        rw [he]
        exact (hA.decide _ (v false).2 hs).resolve_left hn)
      (fun b => if b then Y else X)
    simpa [Test.realize, Test.holds, Test.atom, Test.or, Test.neg, x, y, k, Function.comp_apply, critB] using hh
  refine ⟨⟨ht, hprop ⟨∅, hz⟩ rfl, fun X hX => hs ⟨X, B.measure_subset hX⟩ hX,
    ⟨?_, fun X hX Y hY => hup ⟨X, B.measure_subset hX⟩ ⟨Y, hY⟩ hX⟩, ?_⟩,
    htr, fun X hX => hco ⟨X, B.measure_subset hX⟩ hX⟩
  · intro X hX Y hY
    let U : Carrier B := ⟨X, B.measure_subset hX⟩
    let V : Carrier B := ⟨Y, B.measure_subset hY⟩
    exact hinter U V ⟨X ∩ Y, hB.inter_mem U V⟩ hX hY rfl
  · intro X hX hXk
    classical
    by_cases hXμ : X ∈ B.measure
    · exact Or.inl hXμ
    · have hY := hB.sep ⟨B.critical, B.critical_mem⟩ (fun _ : Unit => ⟨X, hX⟩)
        (P := fun x e => x ∉ e ()) (BDef.mem none (some ())).neg
      have he : ZFSet.sep (fun x => x ∉ X) B.critical = B.critical \ X := by
        ext x
        rw [ZFSet.mem_sep, ZFSet.mem_sdiff]
      exact Or.inr (hdec ⟨X, hX⟩ ⟨_, he ▸ hY⟩ hXk rfl hXμ)

private theorem BDef.wellOrderTest (d r b : α) :
    BDef (fun e : α → ZFSet.{u} =>
      (e r ⊆ (e d).prod (e d)) ∧
      (∀ x ∈ e d, ZFSet.pair x x ∉ e r) ∧
      (∀ x ∈ e d, ∀ y ∈ e d, ∀ z ∈ e d,
        ZFSet.pair x y ∈ e r → ZFSet.pair y z ∈ e r → ZFSet.pair x z ∈ e r) ∧
      (∀ x ∈ e d, ∀ y ∈ e d, x = y ∨ ZFSet.pair x y ∈ e r ∨ ZFSet.pair y x ∈ e r) ∧
      (e b ⊆ e d → e b ≠ ∅ → ∃ x ∈ e b, ∀ y ∈ e b, ZFSet.pair y x ∉ e r)) := by
  refine BDef.conj ?_ (BDef.conj ?_ (BDef.conj ?_ (BDef.conj ?_ ?_)))
  · have hp : BDef (fun e : Option α → ZFSet.{u} => e none ∈ (e (some d)).prod (e (some d))) := by
      apply (BDef.ex (some d) (P := fun x e => ∃ y ∈ e (some d), e none = ZFSet.pair x y)
        (BDef.ex (some (some d)) (P := fun y v => v (some none) = ZFSet.pair (v none) y)
          (BDef.pair (some (some none)) (some none) none))).iff
      intro e
      exact ZFSet.mem_prod.symm
    exact BDef.all r (P := fun x e => x ∈ (e d).prod (e d)) hp
  · exact BDef.all d (P := fun x e => ZFSet.pair x x ∉ e r) (BDef.eval (some r) none none).neg
  · apply BDef.all d (P := fun x e => ∀ y ∈ e d, ∀ z ∈ e d,
      ZFSet.pair x y ∈ e r → ZFSet.pair y z ∈ e r → ZFSet.pair x z ∈ e r)
    apply BDef.all (some d) (P := fun y e => ∀ z ∈ e (some d),
      ZFSet.pair (e none) y ∈ e (some r) → ZFSet.pair y z ∈ e (some r) →
      ZFSet.pair (e none) z ∈ e (some r))
    apply BDef.all (some (some d)) (P := fun z e =>
      ZFSet.pair (e (some none)) (e none) ∈ e (some (some r)) →
      ZFSet.pair (e none) z ∈ e (some (some r)) →
      ZFSet.pair (e (some none)) z ∈ e (some (some r)))
    exact (BDef.eval (some (some (some r))) (some (some none)) (some none)).imp
      ((BDef.eval (some (some (some r))) (some none) none).imp
        (BDef.eval (some (some (some r))) (some (some none)) none))
  · apply BDef.all d (P := fun x e => ∀ y ∈ e d,
      x = y ∨ ZFSet.pair x y ∈ e r ∨ ZFSet.pair y x ∈ e r)
    apply BDef.all (some d) (P := fun y e =>
      e none = y ∨ ZFSet.pair (e none) y ∈ e (some r) ∨ ZFSet.pair y (e none) ∈ e (some r))
    exact (BDef.eq (some none) none).disj ((BDef.eval (some (some r)) (some none) none).disj
      (BDef.eval (some (some r)) none (some none)))
  · refine (BDef.subset b d).imp ((BDef.empty b).neg.imp ?_)
    exact BDef.ex b (P := fun x e => ∀ y ∈ e b, ZFSet.pair y x ∉ e r)
      (BDef.all (some b) (P := fun y e => ZFSet.pair y (e none) ∉ e (some r))
        (BDef.eval (some (some r)) none (some none)).neg)

private theorem wellOrdersIn.map {A B : Mouse.{u}} {j : Carrier A → Carrier B}
    {d r : Carrier A} (h : PreservesUniversal j)
    (hr : wellOrdersIn A.carrier d.1 r.1) :
    wellOrdersIn B.carrier (j d).1 (j r).1 := by
  let a : Bool → Carrier A := fun t => if t then r else d
  let φ : Test.{u} (Bool ⊕ Unit) := Test.atom
    (BDef.wellOrderTest (.inl false) (.inl true) (.inr ()))
  have ht (v : Unit → Carrier A) : φ.realize (Sum.elim a v) :=
    ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2 _ (v ()).2⟩
  have hb (b : Carrier B) := h Bool Unit φ a ht (fun _ => b)
  let h₀ := hb (j d)
  exact ⟨h₀.1, h₀.2.1, h₀.2.2.1, h₀.2.2.2.1, fun b hB => (hb ⟨b, hB⟩).2.2.2.2⟩

private theorem ultrapower_wellOrders {A B : Mouse.{u}} {j : Carrier A → Carrier B}
    (hA : BClosed A.carrier) (hw : HasWellOrders A)
    (hj : isUltrapower A B j) (hu : PreservesUniversal j) (μ : GoodFilter A)
    (hl : ∀ p : InternalFunction A → Carrier B, Function.Surjective p →
      (∀ f g, p f = p g ↔ truthSet A.critical (fun i => f.1 i = g.1 i) ∈ A.measure) →
      (∀ f g, (p f).1 ∈ (p g).1 ↔ truthSet A.critical
        (fun i => (f.1 i).1 ∈ (g.1 i).1) ∈ A.measure) →
      (∀ x, ∃ g : InternalFunction A, ∀ i, g.1 i = x) → BoundedLos p) : HasWellOrders B := by
  obtain ⟨p, hp, hpe, hpm, _, hpc, hpf⟩ := hj
  intro b
  obtain ⟨f, rfl⟩ := hp b
  obtain ⟨a, ha⟩ := hA.range_bound f
  let b₀ : Carrier A := ⟨a.1.sUnion, hA.sUnion a⟩
  obtain ⟨d, r, hd, hr⟩ := hw b₀
  obtain ⟨g, hg⟩ := hpf d
  have hf (i : Index A) : (f.1 i).1 ⊆ (g.1 i).1 := by
    rw [hg i]
    exact fun _ hx => hd (ZFSet.mem_sUnion.mpr ⟨_, ha i, hx⟩)
  have hsub := (hl p hp hpe hpm hpf Bool _ (BDef.subset false true)
    (fun t => if t then g else f)).mpr (by
      simpa only [Bool.false_eq_true, if_false, if_true, truthSet_full hf] using μ.top)
  exact ⟨j d, j r, by simpa only [Bool.false_eq_true, if_false, if_true, ← hpc d g hg] using hsub,
    wellOrdersIn.map hu hr⟩

private theorem PreservesUniversal.elementary {A B : Mouse.{u}} {j : Carrier A → Carrier B}
    (h : PreservesUniversal j) : BElementary j := by
  intro α _ P hP a
  let φ := Test.atom (hP.rename (Sum.inl : α → α ⊕ Empty))
  have hc (p : Test.{u} (α ⊕ Empty)) (ha : ∀ b : Empty → Carrier A, p.realize (Sum.elim a b)) :
      p.realize (Sum.elim (j ∘ a) (fun x : Empty => nomatch x)) :=
    h α Empty p a ha (fun x => nomatch x)
  constructor
  · intro hh
    exact hc φ (fun _ => hh)
  · intro hh
    by_contra hn
    exact hc φ.neg (fun _ => hn) hh

-- Closure and preservation properties of the given iteration.
private structure StageGood (A : Mouse.{u}) : Prop where
  closed : BClosed A.carrier
  amenable : Amenable A
  orders : HasWellOrders A
  laws : MeasureLaws A

private structure MapGood {A B : Mouse.{u}} (j : Carrier A → Carrier B) : Prop where
  elementary : BElementary j
  trace : TraceMap j
  universal : PreservesUniversal j

private theorem StageGood.successor {A B : Mouse.{u}} (hA : StageGood A)
    {j : Carrier A → Carrier B} (hj : isUltrapower A B j)
    (hc : (j ⟨A.critical, A.critical_mem⟩).1 = B.critical) : StageGood B ∧ MapGood j := by
  have hl := bounded_los (B := B) hA.closed hA.orders hA.laws.toGoodFilter
  have hu := ultrapower_universal hA.closed hA.amenable hA.laws.toGoodFilter hj hl
  have he := hu.elementary
  have hB : BClosed B.carrier := by
    obtain ⟨p, hp, hpe, hpm, _, _, hpf⟩ := hj
    exact BClosed.of_boundedLos hA.closed hA.laws.top p hp (hl p hp hpe hpm hpf)
  exact ⟨⟨hB, amenable_ultrapower hA.closed hB hA.amenable hA.laws.meetUp hj,
    ultrapower_wellOrders hA.closed hA.orders hj hu hA.laws.toGoodFilter hl,
    hA.laws.of_map hB hu hc⟩,
    ⟨he, amenable_iteration_map hA.closed hA.amenable hA.laws.meetUp hj he, hu⟩⟩

private theorem MapGood.id {A : Mouse.{u}} : MapGood (id : Carrier A → Carrier A) :=
  ⟨fun _ _ _ _ _ => Iff.rfl, fun _ _ h => h, fun _ _ _ _ _ _ h => h⟩

private theorem MapGood.comp {A B C : Mouse.{u}} {f : Carrier A → Carrier B}
    {g : Carrier B → Carrier C} (hf : MapGood f) (hg : MapGood g) : MapGood (g ∘ f) :=
  ⟨fun α _ P hP v => (hf.elementary α P hP v).trans (hg.elementary α P hP (f ∘ v)),
    fun a t h => hg.trace (f a) (f t) (hf.trace a t h),
    fun α β _ _ φ a ha => hg.universal α β φ (f ∘ a) (hf.universal α β φ a ha)⟩

private theorem finite_limit_rep {length : Ordinal.{u}} {I : Iteration length}
    (hI : isIteration I) {b : Set.Iic length} (hb : Order.IsSuccLimit b.1)
    {α : Type} [Finite α] (v : α → Carrier (I.stage b)) :
    ∃ a < b, ∃ w : α → Carrier (I.stage a), ∀ j, I.embed a b (w j) = v j := by
  classical
  letI := Fintype.ofFinite α
  have aux (s : Finset α) :
      ∃ a < b, ∃ w : α → Carrier (I.stage a), ∀ j ∈ s, I.embed a b (w j) = v j := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨⟨0, Set.mem_Iic.mpr zero_le⟩, hb.bot_lt,
        fun _ => ⟨_, (I.stage _).critical_mem⟩, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert j s hj ih =>
      obtain ⟨a, ha, w, hw⟩ := ih
      obtain ⟨c, hc, x, hx⟩ := hI.2.2.2.2 b hb (v j)
      let m := max a c
      have hm : m < b := max_lt ha hc
      have ham : a ≤ m := le_max_left ..
      have hcm : c ≤ m := le_max_right ..
      refine ⟨m, hm, fun k => if k = j then I.embed c m x else I.embed a m (w k), ?_⟩
      intro k hk
      by_cases he : k = j
      · subst k
        simpa only [if_true, hI.2.1 c m b hcm hm.le] using hx
      · simpa only [if_neg he, hI.2.1 a m b ham hm.le] using hw k ((Finset.mem_insert.mp hk).resolve_left he)
  obtain ⟨a, ha, w, hw⟩ := aux Finset.univ
  exact ⟨a, ha, w, fun j => hw j (Finset.mem_univ _)⟩

private theorem limit_elementary {length : Ordinal.{u}} {I : Iteration length}
    (hI : isIteration I) {b : Set.Iic length} (hb : Order.IsSuccLimit b.1)
    (past : ∀ a c, a ≤ c → c < b → BElementary (I.embed a c)) :
    ∀ a, a < b → BElementary (I.embed a b) := by
  have go : ∀ (α : Type) (p : BForm α) [Finite α], ∀ a, a < b →
      ∀ v : α → Carrier (I.stage a),
        p.holds (fun j => (v j).1) ↔ p.holds (fun j => (I.embed a b (v j)).1) := by
    intro α p
    induction p with
    | bot => intros; rfl
    | eq x y =>
      intro _ a ha v
      exact ⟨fun h => congrArg Subtype.val (congrArg (I.embed a b) (Subtype.ext h)),
        fun h => congrArg Subtype.val ((hI.2.2.1 a b ha.le).1 (Subtype.ext h))⟩
    | mem x y =>
      intro _ a ha v
      exact ((hI.2.2.1 a b ha.le).2.1 (v x) (v y)).symm
    | imp p q ihp ihq =>
      intro _ a ha v
      exact imp_congr (ihp a ha v) (ihq a ha v)
    | @all α k p ih =>
      intro _ a ha v
      constructor
      · intro hv x hx
        obtain ⟨c, hc, y, hy⟩ := hI.2.2.2.2 b hb
          ⟨x, (I.stage b).transitive _ (I.embed a b (v k)).2 hx⟩
        let d := max a c
        have hd : d < b := max_lt ha hc
        have had : a ≤ d := le_max_left ..
        have hcd : c ≤ d := le_max_right ..
        let w := I.embed a d ∘ v
        let z := I.embed c d y
        have hw : ∀ j, I.embed d b (w j) = I.embed a b (v j) :=
          fun j => hI.2.1 a d b had hd.le (v j)
        have hz : (I.embed d b z).1 = x :=
          congrArg Subtype.val ((hI.2.1 c d b hcd hd.le y).trans hy)
        have hzw : z.1 ∈ (w k).1 := ((hI.2.2.1 d b hd.le).2.1 z (w k)).mp (by
          rw [hz, hw]
          exact hx)
        have hwd := (past a d had hd α _ ⟨BForm.all k p, fun _ => Iff.rfl⟩ v).mp hv
        have hzw' := (ih d hd (fun j => j.elim z w)).mp
          (by simpa only [option_carrier_val, w, Function.comp_apply] using hwd _ hzw)
        simpa only [option_eval, Function.comp_def, hz, hw] using hzw'
      · intro hv x hx
        let z : Carrier (I.stage a) := ⟨x, (I.stage a).transitive _ (v k).2 hx⟩
        have hmem := ((hI.2.2.1 a b ha.le).2.1 z (v k)).mpr hx
        have hh := (ih a ha (fun j => j.elim z v)).mpr
          (by simpa only [option_eval, Function.comp_def] using hv _ hmem)
        simpa only [option_carrier_val] using hh
  intro a ha α _ P hP v
  obtain ⟨p, hp⟩ := hP
  simpa only [hp] using go α p a ha v

private theorem limit_trace {length : Ordinal.{u}} {I : Iteration length}
    (hI : isIteration I) {b : Set.Iic length} (hb : Order.IsSuccLimit b.1)
    (past : ∀ a c, a ≤ c → c < b → TraceMap (I.embed a c))
    {a : Set.Iic length} (ha : a < b) : TraceMap (I.embed a b) := by
  intro x t ht
  ext w
  by_cases hw : w ∈ (I.stage b).carrier
  · obtain ⟨c, hc, y, hy⟩ := hI.2.2.2.2 b hb ⟨w, hw⟩
    let d := max a c
    have hd : d < b := max_lt ha hc
    have had : a ≤ d := le_max_left ..
    have hcd : c ≤ d := le_max_right ..
    let z := I.embed c d y
    have hz : (I.embed d b z).1 = w :=
      congrArg Subtype.val ((hI.2.1 c d b hcd hd.le y).trans hy)
    rw [← hz, ← hI.2.1 a d b had hd.le t, ← hI.2.1 a d b had hd.le x,
      ZFSet.mem_inter, (hI.2.2.1 d b hd.le).2.1, (hI.2.2.1 d b hd.le).2.1,
      (hI.2.2.1 d b hd.le).2.2.1, past a d had hd x t ht, ZFSet.mem_inter]
  · have ht' : w ∉ (I.embed a b t).1 :=
      fun h => hw ((I.stage b).transitive _ (I.embed a b t).2 h)
    have hx' : w ∉ (I.embed a b x).1 :=
      fun h => hw ((I.stage b).transitive _ (I.embed a b x).2 h)
    simp [ZFSet.mem_inter, ht', hx']

private theorem limit_universal {length : Ordinal.{u}} {I : Iteration length}
    (hI : isIteration I) {b : Set.Iic length} (hb : Order.IsSuccLimit b.1)
    (he : ∀ a, a < b → BElementary (I.embed a b))
    (past : ∀ a c, a ≤ c → c < b → PreservesUniversal (I.embed a c))
    {a : Set.Iic length} (ha : a < b) : PreservesUniversal (I.embed a b) := by
  intro α β _ _ φ v hv w
  obtain ⟨c, hc, z, hz⟩ := finite_limit_rep hI hb w
  let d := max a c
  have hd : d < b := max_lt ha hc
  have had : a ≤ d := le_max_left ..
  have hcd : c ≤ d := le_max_right ..
  have hp := past a d had hd α β φ v hv (I.embed c d ∘ z)
  have ht := (φ.map (he d hd) (fun x => ((hI.2.2.1 d b hd.le).2.2.1 x).symm) _).mp hp
  have hh : I.embed d b ∘ Sum.elim (I.embed a d ∘ v) (I.embed c d ∘ z) =
      Sum.elim (I.embed a b ∘ v) w := by
    funext j
    cases j with
    | inl j => exact hI.2.1 a d b had hd.le (v j)
    | inr j => exact (hI.2.1 c d b hcd hd.le (z j)).trans (hz j)
  exact hh ▸ ht

private theorem StageGood.limit {length : Ordinal.{u}} {I : Iteration length}
    (hI : isIteration I) {b : Set.Iic length} (hb : Order.IsSuccLimit b.1)
    (hs : ∀ a, a < b → StageGood (I.stage a))
    (past : ∀ a c, a ≤ c → c < b → MapGood (I.embed a c)) :
    StageGood (I.stage b) ∧ ∀ a, a < b → MapGood (I.embed a b) := by
  have he := limit_elementary hI hb (fun a c hac hc => (past a c hac hc).elementary)
  have ht (a : Set.Iic length) (ha : a < b) :=
    limit_trace hI hb (fun a c hac hc => (past a c hac hc).trace) ha
  have hu (a : Set.Iic length) (ha : a < b) :=
    limit_universal hI hb he (fun a c hac hc => (past a c hac hc).universal) ha
  have hclosed : BClosed (I.stage b).carrier := by
    intro α _ P hP v
    obtain ⟨a, ha, w, hw⟩ := finite_limit_rep hI hb v
    obtain ⟨x, hx⟩ := (hs a ha).closed α P hP w
    have hh := (he a ha (Option α) _ hP.1 (fun j => j.elim x w)).mp hx
    refine ⟨I.embed a b x, ?_⟩
    simpa only [option_eval, Function.comp_def, Option.elim_none, Option.elim_some, hw] using hh
  refine ⟨⟨hclosed, ?_, ?_, ?_⟩, fun a ha => ⟨he a ha, ht a ha, hu a ha⟩⟩
  · intro x
    obtain ⟨a, ha, y, rfl⟩ := hI.2.2.2.2 b hb x
    let t : Carrier (I.stage a) := ⟨y.1 ∩ (I.stage a).measure, (hs a ha).amenable y⟩
    exact ht a ha y t rfl ▸ (I.embed a b t).2
  · intro x
    obtain ⟨a, ha, y, rfl⟩ := hI.2.2.2.2 b hb x
    obtain ⟨d, r, hd, hr⟩ := (hs a ha).orders y
    refine ⟨I.embed a b d, I.embed a b r, ?_, wellOrdersIn.map (hu a ha) hr⟩
    exact (he a ha Bool _ (BDef.subset false true) (fun t => if t then d else y)).mp hd
  · let a : Set.Iic length := ⟨0, Set.mem_Iic.mpr zero_le⟩
    have ha : a < b := hb.bot_lt
    exact (hs a ha).laws.of_map hclosed (hu a ha) (hI.2.2.1 a b ha.le).2.2.2

private theorem iteration_good {length : Ordinal.{u}} {I : Iteration length}
    (hI : isIteration I) (h0 : StageGood (I.stage ⟨0, Set.mem_Iic.mpr zero_le⟩)) :
    ∀ b : Set.Iic length, StageGood (I.stage b) ∧ ∀ a, a ≤ b → MapGood (I.embed a b) := by
  have same (b : Set.Iic length) : MapGood (I.embed b b) := by
    have he : I.embed b b = id := funext (hI.1 b)
    rw [he]
    exact MapGood.id
  have h : ∀ (δ : Ordinal.{u}) (hδ : δ ≤ length),
      let b : Set.Iic length := ⟨δ, Set.mem_Iic.mpr hδ⟩
      StageGood (I.stage b) ∧ ∀ a, a ≤ b → MapGood (I.embed a b) := by
    intro δ
    induction δ using Ordinal.limitRecOn with
    | zero =>
      intro hδ
      refine ⟨h0, ?_⟩
      intro a ha
      have he : a = ⟨0, Set.mem_Iic.mpr hδ⟩ := Subtype.ext (le_antisymm ha zero_le)
      subst a
      exact same _
    | add_one δ ih =>
      intro hδ
      let c : Set.Iic length := ⟨δ, Set.mem_Iic.mpr ((Order.le_succ δ).trans hδ)⟩
      let b : Set.Iic length := ⟨δ + 1, Set.mem_Iic.mpr hδ⟩
      have hcb : c ≤ b := Order.le_succ δ
      have hf := ih (Set.mem_Iic.mp c.2)
      obtain ⟨hg, hs⟩ := hf.1.successor (hI.2.2.2.1 c b rfl) (hI.2.2.1 c b hcb).2.2.2
      change StageGood (I.stage b) ∧ _
      refine ⟨hg, fun a ha => ?_⟩
      rcases lt_or_eq_of_le ha with hlt | rfl
      · have hac : a ≤ c := by
          change a.1 ≤ δ
          exact Order.lt_succ_iff.mp (show a.1 < Order.succ δ from hlt)
        have he : I.embed c b ∘ I.embed a c = I.embed a b := funext (hI.2.1 a c b hac hcb)
        exact he ▸ (hf.2 a hac).comp hs
      · exact same b
    | limit δ hlim ih =>
      intro hδ
      let b : Set.Iic length := ⟨δ, Set.mem_Iic.mpr hδ⟩
      have prev (a : Set.Iic length) (ha : a < b) :=
        ih a.1 ha (Set.mem_Iic.mp a.2)
      obtain ⟨hg, hm⟩ := StageGood.limit hI (b := b) hlim
        (fun a ha => (prev a ha).1) (fun a c hac hc => (prev c hc).2 a hac)
      change StageGood (I.stage b) ∧ _
      refine ⟨hg, fun a ha => ?_⟩
      rcases lt_or_eq_of_le ha with hlt | rfl
      · exact hm a hlt
      · exact same b
  exact fun b => h b.1 (Set.mem_Iic.mp b.2)

-- Reindex a tail by ordinal addition.
private def tailIndex {length a d : Ordinal.{u}} (h : a + d ≤ length)
    (i : Set.Iic d) : Set.Iic length :=
  ⟨a + i.1, Set.mem_Iic.mpr
    (((Ordinal.isNormal_add_right a).strictMono.monotone (Set.mem_Iic.mp i.2)).trans h)⟩

private def tailIteration {length a d : Ordinal.{u}} (I : Iteration length)
    (h : a + d ≤ length) : Iteration d where
  stage i := I.stage (tailIndex h i)
  embed i j := I.embed (tailIndex h i) (tailIndex h j)

private theorem tailIteration_valid {length a d : Ordinal.{u}} {I : Iteration length}
    (hI : isIteration I) (h : a + d ≤ length) : isIteration (tailIteration I h) := by
  have mono := (Ordinal.isNormal_add_right a).strictMono
  refine ⟨fun i => hI.1 (tailIndex h i), ?_, ?_, ?_, ?_⟩
  · exact fun i j k hij hjk => hI.2.1 (tailIndex h i) (tailIndex h j)
      (tailIndex h k) (mono.monotone hij) (mono.monotone hjk)
  · exact fun i j hij => hI.2.2.1 (tailIndex h i) (tailIndex h j) (mono.monotone hij)
  · intro i j hij
    apply hI.2.2.2.1 (tailIndex h i) (tailIndex h j)
    change (a + i.1) + 1 = a + j.1
    rw [add_assoc, hij]
  · intro j hj x
    let j' := tailIndex h j
    obtain ⟨k, hk, y, hy⟩ := hI.2.2.2.2 j' (Ordinal.isSuccLimit_add a hj) x
    have hapos : a < j'.1 := by
      have ht : (0 : Ordinal.{u}) < j.1 := hj.bot_lt
      simpa [j', tailIndex, add_zero] using mono ht
    have hmax : max a k.1 < j'.1 := max_lt hapos hk
    let s : Ordinal.{u} := max a k.1 - a
    have eqs : a + s = max a k.1 := Ordinal.add_sub_cancel_of_le (le_max_left a k.1)
    have hs : s < j.1 := mono.lt_iff_lt.mp (eqs.symm ▸ hmax)
    let n : Set.Iic d := ⟨s, Set.mem_Iic.mpr (hs.le.trans (Set.mem_Iic.mp j.2))⟩
    have hkn : k ≤ tailIndex h n := by
      change k.1 ≤ a + s
      rw [eqs]
      exact le_max_right a k.1
    have hnj : tailIndex h n ≤ j' := mono.monotone hs.le
    refine ⟨n, hs, I.embed k (tailIndex h n) y, ?_⟩
    change I.embed (tailIndex h n) j' (I.embed k (tailIndex h n) y) = x
    rw [hI.2.1 k (tailIndex h n) j' hkn hnj, hy]

private theorem carry_limit {length : Ordinal.{u}} {I J : Iteration length}
    (hI : isIteration I) (hJ : isIteration J)
    (b : Set.Iic length) (hb : Order.IsSuccLimit b.1)
    (k : ∀ a : {a : Set.Iic length // a < b}, Carrier (I.stage a.1) → Carrier (J.stage a.1))
    (kmem : ∀ a x y, x.1 ∈ y.1 → (k a x).1 ∈ (k a y).1)
    (kmeasure : ∀ a x, x.1 ∈ (I.stage a.1).measure ↔ (k a x).1 ∈ (J.stage a.1).measure)
    (kcomm : ∀ (a c : {a : Set.Iic length // a < b}) (hac : a.1 ≤ c.1) x,
      k c (I.embed a.1 c.1 x) = J.embed a.1 c.1 (k a x)) :
    ∃ f : Carrier (I.stage b) → Carrier (J.stage b),
      (∀ (a : {a : Set.Iic length // a < b}) x,
        f (I.embed a.1 b x) = J.embed a.1 b (k a x)) ∧
      (∀ x y, x.1 ∈ y.1 → (f x).1 ∈ (f y).1) ∧
      (∀ x, x.1 ∈ (I.stage b).measure ↔ (f x).1 ∈ (J.stage b).measure) := by
  classical
  let P := Σ a : {a : Set.Iic length // a < b}, Carrier (I.stage a.1)
  let p (w : P) := I.embed w.1.1 b w.2
  let q (w : P) := J.embed w.1.1 b (k w.1 w.2)
  have hp : Function.Surjective p := by
    intro x
    obtain ⟨a, ha, y, hy⟩ := hI.2.2.2.2 b hb x
    exact ⟨⟨⟨a, ha⟩, y⟩, hy⟩
  have common (x y : P) :
      ∃ (c : {a : Set.Iic length // a < b})
        (u v : Carrier (I.stage c.1)),
        p x = I.embed c.1 b u ∧ p y = I.embed c.1 b v ∧
        q x = J.embed c.1 b (k c u) ∧ q y = J.embed c.1 b (k c v) := by
    let c : {a : Set.Iic length // a < b} :=
      ⟨max x.1.1 y.1.1, max_lt x.1.2 y.1.2⟩
    have hx : x.1.1 ≤ c.1 := le_max_left ..
    have hy : y.1.1 ≤ c.1 := le_max_right ..
    refine ⟨c, I.embed x.1.1 c.1 x.2, I.embed y.1.1 c.1 y.2, ?_, ?_, ?_, ?_⟩
    · exact (hI.2.1 x.1.1 c.1 b hx c.2.le x.2).symm
    · exact (hI.2.1 y.1.1 c.1 b hy c.2.le y.2).symm
    · rw [kcomm x.1 c hx, hJ.2.1 x.1.1 c.1 b hx c.2.le]
    · rw [kcomm y.1 c hy, hJ.2.1 y.1.1 c.1 b hy c.2.le]
  let f (x : Carrier (I.stage b)) := q (hp x).choose
  have hrep (x : P) : f (p x) = q x := by
    let y := (hp (p x)).choose
    have hy : p y = p x := (hp (p x)).choose_spec
    obtain ⟨c, u, v, hpu, hpv, hqu, hqv⟩ := common y x
    have huv := (hI.2.2.1 c.1 b c.2.le).1 (hpu.symm.trans (hy.trans hpv))
    change q y = q x
    rw [hqu, hqv, huv]
  refine ⟨f, fun a x => hrep ⟨a, x⟩, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨p₁, rfl⟩ := hp x
    obtain ⟨p₂, rfl⟩ := hp y
    obtain ⟨c, u, v, hpu, hpv, hqu, hqv⟩ := common p₁ p₂
    have hxy' := (hI.2.2.1 c.1 b c.2.le).2.1 u v
    have huv : u.1 ∈ v.1 := hxy'.mp (by simpa only [hpu, hpv] using hxy)
    rw [hrep, hrep, hqu, hqv]
    exact ((hJ.2.2.1 c.1 b c.2.le).2.1 (k c u) (k c v)).mpr (kmem c u v huv)
  · intro x
    obtain ⟨p₁, rfl⟩ := hp x
    rw [hrep]
    dsimp [p, q]
    rw [(hI.2.2.1 p₁.1.1 b p₁.1.2.le).2.2.1,
      (hJ.2.2.1 p₁.1.1 b p₁.1.2.le).2.2.1, kmeasure]

private theorem carry_bound_to_limit {length : Ordinal.{u}} {I J : Iteration length}
    (hI : isIteration I) (hJ : isIteration J)
    (b : Set.Iic length) (hb : Order.IsSuccLimit b.1)
    (k : ∀ a : {a : Set.Iic length // a < b}, Carrier (I.stage a.1) → Carrier (J.stage a.1))
    (f : Carrier (I.stage b) → Carrier (J.stage b))
    (comm : ∀ (d : {a : Set.Iic length // a < b}) y,
      f (I.embed d.1 b y) = J.embed d.1 b (k d y))
    (a : {a : Set.Iic length // a < b}) (c : Carrier (J.stage a.1))
    (hbound : ∀ (d : {a : Set.Iic length // a < b}), a.1 ≤ d.1 →
      ∀ y, (k d y).1 ∈ (J.embed a.1 d.1 c).1) :
    ∀ x, (f x).1 ∈ (J.embed a.1 b c).1 := by
  intro x
  obtain ⟨d, hd, y, hy⟩ := hI.2.2.2.2 b hb x
  let m : {a : Set.Iic length // a < b} := ⟨max a.1 d, max_lt a.2 hd⟩
  have ham : a.1 ≤ m.1 := le_max_left ..
  have hdm : d ≤ m.1 := le_max_right ..
  have hx : I.embed m.1 b (I.embed d m.1 y) = x :=
    (hI.2.1 d m.1 b hdm m.2.le y).trans hy
  rw [← hx, comm, ← hJ.2.1 a.1 m.1 b ham m.2.le]
  exact ((hJ.2.2.1 m.1 b m.2.le).2.1 _ _).mpr (hbound m ham _)


private def carrierInclusion {A B : Mouse.{u}} (h : A.carrier ⊆ B.carrier)
    (x : Carrier A) : Carrier B := ⟨x.1, h x.2⟩


private abbrev StageMap {length : Ordinal.{u}} (I J : Iteration length)
    (a : Set.Iic length) := Carrier (I.stage a) → Carrier (J.stage a)

private def commutes {length : Ordinal.{u}} {I J : Iteration length}
    {a b : Set.Iic length} (f : StageMap I J a) (g : StageMap I J b) : Prop :=
  ∀ x, g (I.embed a b x) = J.embed a b (f x)

private theorem coherent_family {length : Ordinal.{u}} {I J : Iteration length}
    (Good : ∀ a, StageMap I J a → Prop)
    (extend : ∀ b (past : ∀ a, a < b → StageMap I J a),
      (∀ a ha, Good a (past a ha)) →
      (∀ a c (ha : a < b) (hc : c < b), a < c →
        commutes (past a ha) (past c hc)) →
      ∃ g, Good b g ∧ ∀ a ha, commutes (past a ha) g) :
    ∃ maps : ∀ a, StageMap I J a,
      (∀ a, Good a (maps a)) ∧ (∀ a b, a < b → commutes (maps a) (maps b)) := by
  classical
  let S := Set.Iic length
  have wf : WellFounded ((· < ·) : S → S → Prop) :=
    InvImage.wf Subtype.val
      (wellFounded_lt : WellFounded ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop))
  let H (b : S) (prev : ∀ a, a < b → StageMap I J a) :=
    (∀ a ha, Good a (prev a ha)) ∧
      (∀ a c (ha : a < b) (hc : c < b), a < c → commutes (prev a ha) (prev c hc))
  let step (b : S) (prev : ∀ a, a < b → StageMap I J a) : StageMap I J b :=
    if h : H b prev then (extend b prev h.1 h.2).choose
    else fun _ => ⟨(J.stage b).critical, (J.stage b).critical_mem⟩
  let f : ∀ b, StageMap I J b := wf.fix step
  have good (b : S) : Good b (f b) ∧ ∀ a, a < b → commutes (f a) (f b) := by
    induction b using wf.induction with
    | h b ih =>
      let prev : ∀ a, a < b → StageMap I J a := fun a _ => f a
      have hp : H b prev :=
        ⟨fun a ha => (ih a ha).1, fun a c _ hc hac => (ih c hc).2 a hac⟩
      have hf : f b = (extend b prev hp.1 hp.2).choose := by
        change wf.fix step b = _
        rw [WellFounded.fix_eq]
        exact dif_pos hp
      rw [hf]
      exact (extend b prev hp.1 hp.2).choose_spec
  exact ⟨f, fun a => (good a).1, fun a b hab => (good b).2 a hab⟩


private theorem MeasureLaws.of_ultrafilter {A : Mouse.{u}} (h : isModelUltrafilter A) :
    MeasureLaws A := by
  rcases h with ⟨ho, _, _, ht, he, hs, hup, hi, hd, htail, _⟩
  refine ⟨⟨ht, he, hs, ⟨hi, hup⟩, hd⟩, ho.isTransitive, ?_⟩
  intro X hX x hx
  let T := ZFSet.sep (fun y => x ∈ y) A.critical
  have hT : T ∈ A.measure := htail _ hx
  have hn : X ∩ T ≠ ∅ := fun h => he (h ▸ hi X hX T hT)
  have hex : ∃ y, y ∈ X ∩ T := by
    by_contra! hnone
    apply hn
    ext y
    simp [hnone y]
  obtain ⟨y, hy⟩ := hex
  exact ⟨y, (ZFSet.mem_inter.mp hy).1, (ZFSet.mem_sep.mp (ZFSet.mem_inter.mp hy).2).2⟩

private theorem critical_eq_of_agreement {A B : Mouse.{u}}
    (hA : MeasureLaws A) (hB : MeasureLaws B)
    (hm : ∀ x ∈ A.carrier, x ∈ A.measure ↔ x ∈ B.measure) : A.critical = B.critical := by
  have h := (hm _ A.critical_mem).mp hA.top
  apply le_antisymm (hB.sub _ h)
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hB.cofinal _ h x hx
  exact hA.trans _ hy hxy

-- Copying preserves the measure traces and transports each initial bound.
private def CopyGood {length : Ordinal.{u}} (I J : Iteration length)
    (a : Set.Iic length) (f : StageMap I J a) : Prop :=
  let o : Set.Iic length := ⟨0, Set.mem_Iic.mpr zero_le⟩
  BElementary f ∧ TraceMap f ∧
    (∀ x : Carrier (I.stage a), x.1 ∈ (I.stage a).measure ↔ (f x).1 ∈ (J.stage a).measure) ∧
    (f ⟨(I.stage a).critical, (I.stage a).critical_mem⟩).1 = (J.stage a).critical ∧
    (∀ c : Carrier (J.stage o), c.1.IsTransitive → (I.stage o).carrier ⊆ c.1 →
      ∀ x, (f x).1 ∈ (J.embed o a c).1)

private theorem copy_limit {length : Ordinal.{u}} {I J : Iteration length}
    (hI : isIteration I) (hJ : isIteration J) {b : Set.Iic length} (hb : Order.IsSuccLimit b.1)
    (hIA : ∀ a, StageGood (I.stage a) ∧ ∀ c, c ≤ a → MapGood (I.embed c a))
    (hJA : ∀ a, StageGood (J.stage a) ∧ ∀ c, c ≤ a → MapGood (J.embed c a))
    (k : ∀ a, a < b → StageMap I J a)
    (hg : ∀ a ha, CopyGood I J a (k a ha))
    (hcomm : ∀ a c (ha : a < b) (hc : c < b), a < c → commutes (k a ha) (k c hc)) :
    ∃ f : StageMap I J b, CopyGood I J b f ∧ ∀ a ha, commutes (k a ha) f := by
  let l (a : {a : Set.Iic length // a < b}) := k a.1 a.2
  have hl (a c : {a : Set.Iic length // a < b}) (hac : a.1 ≤ c.1) x :
      l c (I.embed a.1 c.1 x) = J.embed a.1 c.1 (l a x) := by
    rcases lt_or_eq_of_le hac with h | h
    · exact hcomm _ _ a.2 c.2 h x
    · have he : a = c := Subtype.ext h
      subst c
      rw [hI.1, hJ.1]
  obtain ⟨f, hf, _, hfm⟩ := carry_limit hI hJ b hb l
    (fun a x y h => ((hg a.1 a.2).1.mem x y).mp h)
    (fun a => (hg a.1 a.2).2.2.1) hl
  have he (a : Set.Iic length) (ha : a < b) (x : Carrier (I.stage a)) :
      f (I.embed a b x) = J.embed a b (k a ha x) := hf ⟨a, ha⟩ x
  refine ⟨f, ⟨?_, ?_, hfm, ?_, ?_⟩, he⟩
  · intro α _ P hP v
    obtain ⟨a, ha, w, hw⟩ := finite_limit_rep hI hb v
    have hh (j : α) : f (v j) = J.embed a b (k a ha (w j)) := by rw [← hw j, he a ha]
    have hi := ((hIA b).2 a ha.le).elementary α P hP w
    have hj := ((hJA b).2 a ha.le).elementary α P hP (k a ha ∘ w)
    have hk := (hg a ha).1 α P hP w
    simpa only [hw, Function.comp_apply, hh] using hi.symm.trans (hk.trans hj)
  · intro x t ht
    obtain ⟨a, ha, w, rfl⟩ := hI.2.2.2.2 b hb x
    let z : Carrier (I.stage a) := ⟨w.1 ∩ (I.stage a).measure, (hIA a).1.amenable w⟩
    have hz : I.embed a b z = t :=
      Subtype.ext ((((hIA b).2 a ha.le).trace w z rfl).trans ht.symm)
    rw [← hz, he a ha, he a ha]
    exact ((hJA b).2 a ha.le).trace _ _ ((hg a ha).2.1 w z rfl)
  · let a : Set.Iic length := ⟨0, Set.mem_Iic.mpr zero_le⟩
    have ha : a < b := hb.bot_lt
    let x : Carrier (I.stage a) := ⟨(I.stage a).critical, (I.stage a).critical_mem⟩
    have hx : I.embed a b x = ⟨(I.stage b).critical, (I.stage b).critical_mem⟩ :=
      Subtype.ext (hI.2.2.1 a b ha.le).2.2.2
    have hk : k a ha x = ⟨(J.stage a).critical, (J.stage a).critical_mem⟩ :=
      Subtype.ext (hg a ha).2.2.2.1
    rw [← hx, he a ha, hk]
    exact (hJ.2.2.1 a b ha.le).2.2.2
  · intro c hc hsub
    let a : {a : Set.Iic length // a < b} := ⟨⟨0, Set.mem_Iic.mpr zero_le⟩, hb.bot_lt⟩
    exact carry_bound_to_limit hI hJ b hb l f hf a c
      (fun d _ => (hg d.1 d.2).2.2.2.2 c hc hsub)

private theorem copy_iteration {length : Ordinal.{u}} {I J : Iteration length}
    (hI : isIteration I) (hJ : isIteration J)
    (hIA : ∀ a, StageGood (I.stage a) ∧ ∀ c, c ≤ a → MapGood (I.embed c a))
    (hJA : ∀ a, StageGood (J.stage a) ∧ ∀ c, c ≤ a → MapGood (J.embed c a))
    (hsub : (I.stage ⟨0, Set.mem_Iic.mpr zero_le⟩).carrier ⊆
      (J.stage ⟨0, Set.mem_Iic.mpr zero_le⟩).carrier)
    (hm : ∀ x ∈ (I.stage ⟨0, Set.mem_Iic.mpr zero_le⟩).carrier,
      x ∈ (I.stage ⟨0, Set.mem_Iic.mpr zero_le⟩).measure ↔
      x ∈ (J.stage ⟨0, Set.mem_Iic.mpr zero_le⟩).measure) :
    ∃ f : ∀ a, StageMap I J a, ∀ a, CopyGood I J a (f a) := by
  refine (coherent_family (CopyGood I J) ?_).imp (fun f hf => hf.1)
  let Extend (b : Set.Iic length) : Prop :=
      ∀ (k : ∀ a, a < b → StageMap I J a),
        (∀ a ha, CopyGood I J a (k a ha)) →
        (∀ a c (ha : a < b) (hc : c < b), a < c → commutes (k a ha) (k c hc)) →
        ∃ f : StageMap I J b, CopyGood I J b f ∧ ∀ a ha, commutes (k a ha) f
  have extender : ∀ (δ : Ordinal.{u}) (hδ : δ ≤ length), Extend ⟨δ, Set.mem_Iic.mpr hδ⟩ := by
    intro δ
    induction δ using Ordinal.limitRecOn with
    | zero =>
      intro hδ k hg hcomm
      refine ⟨carrierInclusion hsub, ⟨fun _ _ _ _ _ => Iff.rfl, ?_, fun x => hm x.1 x.2,
        critical_eq_of_agreement (hIA _).1.laws (hJA _).1.laws hm, ?_⟩, ?_⟩
      · intro x t ht
        apply ht.trans
        ext y
        rw [ZFSet.mem_inter, ZFSet.mem_inter]
        exact and_congr_right (fun hy => hm _ ((I.stage _).transitive _ x.2 hy))
      · intro c _ hc x
        rw [hJ.1]
        exact hc x.2
      · exact fun a ha => ((not_lt_of_ge (zero_le : (0 : Ordinal.{u}) ≤ a.1))
          (show a.1 < 0 from ha)).elim
    | add_one δ ih =>
      intro hδ k hg hcomm
      let a : Set.Iic length := ⟨δ, Set.mem_Iic.mpr ((Order.le_succ δ).trans hδ)⟩
      let b : Set.Iic length := ⟨δ + 1, Set.mem_Iic.mpr hδ⟩
      have hab : a < b := Order.lt_succ_iff.mpr (le_rfl : δ ≤ δ)
      have ha := hg a hab
      have hA := (hIA a).1
      have hB := (hJA a).1
      obtain ⟨f, hfe, hft, hfc, hfm, hfκ, hfb⟩ := copying_step ha.1
        (hI.2.2.1 a b hab.le).2.2.2 (hJ.2.2.1 a b hab.le).2.2.2 ha.2.2.2.1
        hA.closed hB.closed hA.amenable hB.amenable hA.laws.meetUp hB.laws.meetUp
        ha.2.1 ha.2.2.1 hB.laws.top (hI.2.2.2.1 a b rfl) (hJ.2.2.2.1 a b rfl)
        (bounded_los hA.closed hA.orders hA.laws.toGoodFilter)
        (bounded_los hB.closed hB.orders hB.laws.toGoodFilter)
      refine ⟨f, ⟨hfe, hft, hfm, hfκ, ?_⟩, ?_⟩
      · intro c hc hsub'
        let o : Set.Iic length := ⟨0, Set.mem_Iic.mpr zero_le⟩
        have hoa : o ≤ a := show (0 : Ordinal.{u}) ≤ a.1 from zero_le
        have htr := (((hJA a).2 o hoa).elementary Unit _
          (BDef.transitive ()) (fun _ => c)).mp hc
        have hh := hfb (J.embed o a c) htr (ha.2.2.2.2 c hc hsub')
        simpa only [hJ.2.1 o a b hoa hab.le] using hh
      · intro c hc x
        change f (I.embed c b x) = J.embed c b (k c hc x)
        have hca : c ≤ a := by
          change c.1 ≤ δ
          exact Order.lt_succ_iff.mp (show c.1 < Order.succ δ from hc)
        rcases lt_or_eq_of_le hca with hlt | rfl
        · rw [← hI.2.1 c a b hlt.le hab.le, hfc, hcomm c a hc hab hlt x,
            hJ.2.1 c a b hlt.le hab.le]
        · exact hfc x
    | limit δ hδ ih =>
      intro hδ' k hg hcomm
      exact copy_limit hI hJ hδ hIA hJA k hg hcomm
  exact fun b => extender b.1 (Set.mem_Iic.mp b.2)

private theorem tail_good {length a δ : Ordinal.{u}} {I : Iteration length}
    (h : a + δ ≤ length)
    (hg : ∀ t, StageGood (I.stage t) ∧ ∀ c, c ≤ t → MapGood (I.embed c t)) :
    ∀ t, StageGood ((tailIteration I h).stage t) ∧
      ∀ c, c ≤ t → MapGood ((tailIteration I h).embed c t) := by
  intro t
  refine ⟨(hg (tailIndex h t)).1, fun c hc => (hg (tailIndex h t)).2 (tailIndex h c) ?_⟩
  exact (Ordinal.isNormal_add_right a).strictMono.monotone hc

private theorem StageGood.of_premouse {A : Mouse.{u}} (hA : isPremouse A) : StageGood A := by
  refine ⟨model_BClosed hA.1, fun a => premouse_amenable hA a.1 a.2, ?_,
    MeasureLaws.of_ultrafilter hA.2.1⟩
  intro b
  obtain ⟨r, hr, hw⟩ := hA.1.2.2.2.2.1 _ b.2
  exact ⟨b, ⟨r, hr⟩, le_rfl, hw⟩

-- Transport the inclusion of two comparable stages along equally long tails.
private theorem alignedTailEmbedding {length δ : Ordinal.{u}} {I J : Iteration length}
    (hI : isIteration I) (hJ : isIteration J)
    (hI0 : isPremouse (I.stage ⟨0, Set.mem_Iic.mpr zero_le⟩))
    (hJ0 : isPremouse (J.stage ⟨0, Set.mem_Iic.mpr zero_le⟩))
    (a b : Set.Iic length) (ha : a.1 + δ = length) (hb : b.1 + δ = length)
    (hsub : (I.stage a).carrier ⊆ (J.stage b).carrier)
    (hmeasure : ∀ x ∈ (I.stage a).carrier, x ∈ (I.stage a).measure ↔ x ∈ (J.stage b).measure) :
    let t : Set.Iic length := ⟨length, Set.mem_Iic.mpr le_rfl⟩
    ∃ f : Carrier (I.stage t) → Carrier (J.stage t),
      (∀ x y, x.1 ∈ y.1 → (f x).1 ∈ (f y).1) ∧
      (∀ c : Carrier (J.stage b), c.1.IsTransitive → (I.stage a).carrier ⊆ c.1 →
        ∀ x, (f x).1 ∈ (J.embed b t c).1) := by
  let o : Set.Iic δ := ⟨0, Set.mem_Iic.mpr zero_le⟩
  let s : Set.Iic δ := ⟨δ, Set.mem_Iic.mpr le_rfl⟩
  let t : Set.Iic length := ⟨length, Set.mem_Iic.mpr le_rfl⟩
  let II := tailIteration I ha.le
  let JJ := tailIteration J hb.le
  have hi0 : tailIndex ha.le o = a := Subtype.ext (add_zero _)
  have hj0 : tailIndex hb.le o = b := Subtype.ext (add_zero _)
  have hit : tailIndex ha.le s = t := Subtype.ext ha
  have hjt : tailIndex hb.le s = t := Subtype.ext hb
  have hs : (II.stage o).carrier ⊆ (JJ.stage o).carrier := by
    simpa only [II, JJ, tailIteration, hi0, hj0] using hsub
  have hm : ∀ x ∈ (II.stage o).carrier, x ∈ (II.stage o).measure ↔ x ∈ (JJ.stage o).measure := by
    simpa only [II, JJ, tailIteration, hi0, hj0] using hmeasure
  obtain ⟨f, hf⟩ := copy_iteration (I := II) (J := JJ)
    (tailIteration_valid hI ha.le) (tailIteration_valid hJ hb.le)
    (tail_good ha.le (iteration_good hI (StageGood.of_premouse hI0))) (tail_good hb.le (iteration_good hJ (StageGood.of_premouse hJ0))) hs hm
  have hh : ∃ g : Carrier (II.stage s) → Carrier (JJ.stage s),
      (∀ x y, x.1 ∈ y.1 → (g x).1 ∈ (g y).1) ∧
      (∀ c : Carrier (JJ.stage o), c.1.IsTransitive → (II.stage o).carrier ⊆ c.1 →
        ∀ x, (g x).1 ∈ (JJ.embed o s c).1) :=
    ⟨f s, fun x y => ((hf s).1.mem x y).mp, (hf s).2.2.2.2⟩
  let conclusion (i j p q : Set.Iic length) : Prop :=
    ∃ g : Carrier (I.stage p) → Carrier (J.stage q),
      (∀ x y, x.1 ∈ y.1 → (g x).1 ∈ (g y).1) ∧
      (∀ c : Carrier (J.stage j), c.1.IsTransitive → (I.stage i).carrier ⊆ c.1 →
        ∀ x, (g x).1 ∈ (J.embed j q c).1)
  have heq : conclusion (tailIndex ha.le o) (tailIndex hb.le o)
      (tailIndex ha.le s) (tailIndex hb.le s) = conclusion a b t t := by
    rw [hi0, hj0, hit, hjt]
  exact Eq.mp heq hh

private theorem normalized_ranks {a b length : Ordinal.{u}}
    {I J : Iteration length} {M N A B : Mouse.{u}} {F : ZFSet.{u}}
    {ζ η : Ordinal.{u}} (hI : isIteration I) (hJ : isIteration J)
    (hI0 : I.stage ⟨0, Set.mem_Iic.mpr zero_le⟩ = M)
    (hJ0 : J.stage ⟨0, Set.mem_Iic.mpr zero_le⟩ = N)
    (hM : isPremouse M) (hN : isPremouse N)
    (ha : a ≤ length) (hb : b ≤ length)
    (ha' : a + length = length) (hb' : b + length = length)
    (hA : iteratesAt M A a) (hB : iteratesAt N B b)
    (hAc : A.carrier = constructibleLevel F ζ) (hAm : A.measure = F ∩ A.carrier)
    (hBc : B.carrier = constructibleLevel F η) (hBm : B.measure = F ∩ B.carrier)
    (hζη : ζ ≤ η) :
    let t : Set.Iic length := ⟨length, Set.mem_Iic.mpr le_rfl⟩
    (I.stage t).carrier.rank ≤ (J.stage t).carrier.rank ∧
      (ζ < η → (I.stage t).carrier.rank < (J.stage t).carrier.rank) := by
  let i : Set.Iic length := ⟨a, Set.mem_Iic.mpr ha⟩
  let j : Set.Iic length := ⟨b, Set.mem_Iic.mpr hb⟩
  have hi : I.stage i = A := stage_eq_of_iteratesAt hI hI0 ha hA
  have hj : J.stage j = B := stage_eq_of_iteratesAt hJ hJ0 hb hB
  have hs : (I.stage i).carrier ⊆ (J.stage j).carrier := by
    rw [hi, hj, hAc, hBc]
    exact level_mono F hζη
  have hm x (hx : x ∈ (I.stage i).carrier) :
      x ∈ (I.stage i).measure ↔ x ∈ (J.stage j).measure := by
    have hxA : x ∈ A.carrier := hi ▸ hx
    have hxB : x ∈ B.carrier := hj ▸ hs hx
    rw [hi, hj, hAm, hBm]
    simp only [ZFSet.mem_inter, hxA, hxB, and_true]
  obtain ⟨f, hmem, hbound⟩ :=
    alignedTailEmbedding hI hJ (hI0.symm ▸ hM) (hJ0.symm ▸ hN) i j ha' hb' hs hm
  refine ⟨carrier_rank_le_of_mem_map f hmem, fun hlt => ?_⟩
  have hc : (I.stage i).carrier ∈ (J.stage j).carrier := by
    rw [hi, hj, hAc, hBc]
    exact level_mem hlt
  let c : Carrier (J.stage j) := ⟨(I.stage i).carrier, hc⟩
  exact carrier_rank_lt_of_bounded_map f hmem _
    (hbound c (I.stage i).transitive (fun _ hx => hx))

end OMA.Mo351894

open OMA.S_mo_351894 OMA.Mo351894

theorem OMA.solution : type_of% @OMA.S_mo_351894.main := by
  intro M N hM hN hlt ζ η hcmp
  rcases hlt with ⟨ζ₁, η₁, ⟨F, A, B, ⟨a, hA⟩, ⟨b, hB⟩, hAc, hAm, hBc, hBm⟩, hlt⟩
  rcases hcmp with ⟨G, C, D, ⟨c, hC⟩, ⟨d, hD⟩, hCc, hCm, hDc, hDm⟩
  by_contra h
  have he : η ≤ ζ := le_of_not_gt h
  let m := max (max a b) (max c d)
  let power := Ordinal.log Ordinal.omega0 m + 1
  let length := Ordinal.omega0 ^ power
  have hp := Ordinal.principal_add_omega0_opow power
  have hm : m < length := by
    exact Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 m
  have ha : a < length := (le_max_left a b).trans_lt ((le_max_left (max a b) _).trans_lt hm)
  have hb : b < length := (le_max_right a b).trans_lt ((le_max_left (max a b) _).trans_lt hm)
  have hc : c < length := (le_max_left c d).trans_lt ((le_max_right _ (max c d)).trans_lt hm)
  have hd : d < length := (le_max_right c d).trans_lt ((le_max_right _ (max c d)).trans_lt hm)
  obtain ⟨_, I, hI, hI0, _⟩ := hM.2 length
  obtain ⟨_, J, hJ, hJ0, _⟩ := hN.2 length
  have h1 := normalized_ranks hI hJ hI0 hJ0 hM.1 hN.1 ha.le hb.le
    (hp.add_eq_right ha) (hp.add_eq_right hb) hA hB hAc hAm hBc hBm hlt.le
  have h2 := normalized_ranks hJ hI hJ0 hI0 hN.1 hM.1 hd.le hc.le
    (hp.add_eq_right hd) (hp.add_eq_right hc) hD hC hDc hDm hCc hCm he
  exact h2.1.not_gt (h1.2 hlt)
