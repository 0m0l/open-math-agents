import OMAReductions.R_mo_195276_R1
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset

-- Step mo-195276.R1.H3: hypothesis H3 of reduction mo-195276.R1
-- Credit: @vavo

open OMA.S_mo_195276
namespace Spine

variable {Y E Z : SSet} {S M T : SubSSet Y}

private theorem homEq {X Y : SSet} {u v : SSetHom X Y}
    (h : ∀ m (x : X.obj m), u.toFun x = v.toFun x) : u = v := by
  cases u
  cases v
  exact (SSetHom.mk.injEq ..).mpr (funext fun m => funext (h m))

private theorem atEq {X Y : SSet} {u v : SSetHom X Y} (h : u = v) {m : Nat} (x : X.obj m) :
    u.toFun x = v.toFun x := by rw [h]

private def simplex {n : Nat} (σ : Y.obj n) : SSetHom (stdSimplex n) Y where
  toFun α := Y.map α σ
  naturality α β := Y.map_comp α β σ

private def Extends (p : SSetHom E Z) (g : SSetHom Y Z) (f : SSetHom S.toSSet E)
    (T : SubSSet Y) : Prop :=
  ∃ F : SSetHom T.toSSet E,
    (∀ {m} (x : Y.obj m) (h : S.mem x), ∃ ht : T.mem x, F.toFun ⟨x,ht⟩ = f.toFun ⟨x,h⟩) ∧
    ∀ {m} (x : T.toSSet.obj m), p.toFun (F.toFun x) = g.toFun x.val

private theorem extendStep (p : SSetHom E Z) (hp : IsInnerFibration p)
    (g : SSetHom Y Z) (f : SSetHom S.toSSet E) (old : Extends p g f M)
    (step : IsSingleInnerHornStep M T) : Extends p g f T := by
  classical
  obtain ⟨F,prev,over⟩ := old
  obtain ⟨n,k,hk,kn,σ,inter,inj,cover⟩ := step
  let j : SSetHom (horn n k).toSSet M.toSSet :=
    { toFun := fun α => ⟨Y.map α.val σ,(inter _).mpr α.property⟩
      naturality := fun α β => Subtype.ext (Y.map_comp α β.val σ) }
  have square : p.comp (F.comp j) = (g.comp (simplex σ)).comp (horn n k).incl :=
    homEq fun _ x => over (j.toFun x)
  obtain ⟨L,hL,base⟩ := hp n k hk kn (F.comp j) (g.comp (simplex σ)) square
  let put {m} (x : T.toSSet.obj m) : E.obj m :=
    if h : M.mem x.val then F.toFun ⟨x.val,h⟩ else
      L.toFun (Classical.choose (((cover x.val).mp x.property).resolve_left h))
  have onOld {m} (x : T.toSSet.obj m) (h : M.mem x.val) :
      put x = F.toFun ⟨x.val,h⟩ := dif_pos h
  have onCell {m} (x : T.toSSet.obj m) (α : MonoMap m n) (e : x.val = Y.map α σ) :
      put x = L.toFun α := by
    rcases x with ⟨x,hx⟩
    change x = _ at e
    subst x
    by_cases h : M.mem (Y.map α σ)
    · exact (onOld _ h).trans (atEq hL (⟨α,(inter _).mp h⟩ : (horn n k).toSSet.obj m)).symm
    · let t := ((cover _).mp hx).resolve_left h
      have u := Classical.choose_spec t
      have v : ¬ (horn n k).mem (Classical.choose t) := by
        intro z
        exact h (u.symm ▸ (inter _).mpr z)
      exact (dif_neg h).trans (congrArg (fun a => L.toFun a)
        (inj _ _ v (fun z => h ((inter _).mpr z)) u.symm))
  have natPut {m l} (α : MonoMap m l) (x : T.toSSet.obj l) :
      put (T.toSSet.map α x) = E.map α (put x) := by
    rcases (cover x.val).mp x.property with h|⟨β,e⟩
    · rw [onOld x h, onOld _ (M.closed α h)]
      exact F.naturality α ⟨x.val,h⟩
    · have a : (T.toSSet.map α x).val = Y.map (β.comp α) σ :=
        (congrArg (Y.map α) e).trans (Y.map_comp α β σ).symm
      rw [onCell x β e, onCell _ _ a]
      exact L.naturality α β
  refine ⟨⟨put,natPut⟩, ?_, ?_⟩
  · intro m x h
    obtain ⟨hm,e⟩ := prev x h
    exact ⟨(cover x).mpr (.inl hm), (onOld _ hm).trans e⟩
  · intro m x
    change p.toFun (put x) = _
    rcases (cover x.val).mp x.property with h|⟨β,e⟩
    · rw [onOld x h]
      exact over ⟨x.val,h⟩
    · rw [onCell x β e, e]
      exact atEq base β

private theorem anodyne (d : InnerHornFiltration S (SubSSet.top Y)) :
    IsInnerAnodyne S.incl := by
  intro E Z p hp f g square
  have aux {T} (r : InnerHornFiltration S T) : Extends p g f T := by
    induction r with
    | refl => exact ⟨f,fun _ h => ⟨h,rfl⟩,fun x => atEq square x⟩
    | step _ step ih => exact extendStep p hp g f ih step
  obtain ⟨F,hF,base⟩ := aux d
  let lift : SSetHom Y E :=
    { toFun := fun x => F.toFun ⟨x,trivial⟩
      naturality := fun α x => F.naturality α ⟨x,trivial⟩ }
  exact ⟨lift,homEq (fun _ x => (hF x.val x.property).choose_spec),homEq fun _ x => base ⟨x,trivial⟩⟩


variable {n m : Nat}
private abbrev V (n : Nat) := Fin (n+1)
private abbrev Family (n : Nat) := Finset (Finset (V n))
private abbrev N (n : Nat) := nerve (posetCat n)
private def supp (x : (N n).obj m) : Finset (V n) :=
  Finset.univ.image (fun i => (x.obj i : V n))

private theorem memSupp {x : (N n).obj m} {v : V n} :
    v ∈ supp x ↔ ∃ i, x.obj i = v := by
  constructor
  · intro h
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
    exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩

private def short (A : Finset (V n)) := ∀ a ∈ A, ∀ b ∈ A, b.val ≤ a.val+1
private def least (A : Finset (V n)) (a : V n) := a ∈ A ∧ ∀ b ∈ A, a.val ≤ b.val

private structure Good (P : Family n) : Prop where
  down : ∀ {A B}, A ∈ P → B ⊆ A → B ∈ P
  small : ∀ {A}, short A → A ∈ P
  pair : ∀ {A a p}, A ∈ P → least A a → p.val = a.val+1 →
    (∃ b ∈ A, p.val < b.val) → insert p A ∈ P

private def sub {P : Family n} (h : Good P) : SubSSet (N n) where
  mem x := supp x ∈ P
  closed α _ hx := h.down hx (by
    intro v hv
    obtain ⟨j,rfl⟩ := memSupp.mp hv
    exact memSupp.mpr ⟨α.toFun j,rfl⟩)

private theorem subEq {X : SSet} {S T : SubSSet X}
    (h : ∀ m (x : X.obj m), S.mem x ↔ T.mem x) : S = T := by
  cases S
  cases T
  exact (SubSSet.mk.injEq ..).mpr (funext fun m => funext fun x => propext (h m x))

private theorem initial (n : Nat) : ∃ (P : Family n) (h : Good P), segalSpine n = sub h := by
  classical
  let P : Family n := Finset.univ.filter short
  have spec (A) : A ∈ P ↔ short A := by simp [P]
  have good : Good P := by
    constructor
    · intro A B ha h
      apply (spec B).mpr
      intro a ea b eb
      exact (spec A).mp ha a (h ea) b (h eb)
    · exact fun h => (spec _).mpr h
    · rintro A a p ha hl he ⟨b,hb,lt⟩
      have := (spec A).mp ha a hl.1 b hb
      omega
  refine ⟨P,good,subEq ?_⟩
  intro m x
  change (x.obj (Fin.last m)).val ≤ (x.obj 0).val + 1 ↔ supp x ∈ P
  rw [spec]
  constructor
  · intro h a ha b hb
    obtain ⟨i,rfl⟩ := memSupp.mp ha
    obtain ⟨j,rfl⟩ := memSupp.mp hb
    exact Nat.le_trans (x.hom (Fin.le_last j)).down
      (Nat.le_trans h (Nat.add_le_add_right (x.hom (Fin.zero_le i)).down 1))
  · exact fun h => h _ (memSupp.mpr ⟨0,rfl⟩) _ (memSupp.mpr ⟨Fin.last m,rfl⟩)


private theorem minGap {P : Family n} (h : Good P) {A} (ha : A ∉ P) :
    ∃ a b, least A a ∧ b ∈ A ∧ a.val + 1 < b.val := by
  have ne : A.Nonempty := by
    by_contra z
    exact ha (h.small fun a e => False.elim (z ⟨a,e⟩))
  let a := A.min' ne
  have lo : least A a := ⟨A.min'_mem ne,fun b hb => A.min'_le b hb⟩
  by_contra bad
  apply ha
  apply h.small
  intro c hc b hb
  have := lo.2 c hc
  by_contra e
  exact bad ⟨a,b,lo,hb,by omega⟩

-- Use cardinality plus the distance of the least vertex from the final vertex.
private theorem nextPair {P : Family n} (h : Good P) (miss : ∃ A, A ∉ P) :
    ∃ (A : Finset (V n)) (a p b : V n), A ∉ P ∧ least A a ∧ b ∈ A ∧
    p.val = a.val+1 ∧ p.val < b.val ∧ p ∉ A ∧
    ∀ B ⊆ insert p A, B ∈ P ↔ ¬ A ⊆ B := by
  classical
  let R (r : Nat) := ∃ (U : Finset (V n)) (v : V n), U ∉ P ∧ least U v ∧ r = U.card + n - v.val
  have ex : ∃ r, R r := by
    obtain ⟨U,hu⟩ := miss
    obtain ⟨a,_,e,_⟩ := minGap h hu
    exact ⟨_,U,a,hu,e,rfl⟩
  obtain ⟨A,a,ha,la,eq⟩ := Nat.find_spec ex
  have minB {B} {c} (hb : B ∉ P) (lc : least B c) (ac : a.val ≤ c.val) :
      A.card ≤ B.card ∧ (B.card ≤ A.card → a = c) := by
    have r := Nat.find_min' ex (show R (B.card + n - c.val) from ⟨B,c,hb,lc,rfl⟩)
    constructor
    · omega
    · intro _
      apply Fin.ext
      omega
  obtain ⟨u,b,lu,hb,gap⟩ := minGap h ha
  have au := la.2 u lu.1
  let p : V n := ⟨a.val+1, by omega⟩
  have ep : p.val = a.val+1 := rfl
  have ap : a.val < p.val := Nat.lt_succ_self _
  have pb : p.val < b.val := by omega
  have erase {B : Finset (V n)} (bad : B ∉ P) (lb : least B a) (m : p ∈ B) :
      A.card < B.card := by
    have e : least (B.erase p) a :=
      ⟨Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (Nat.ne_of_lt ap),lb.1⟩,fun i hi => lb.2 i (Finset.mem_erase.mp hi).2⟩
    have no : B.erase p ∉ P := by
      intro yes
      have haveB := h.pair yes e (show p.val = a.val+1 from rfl)
        (by
          obtain ⟨d,t,ld,ht,lt⟩ := minGap h bad
          have ad : a.val ≤ d.val := lb.2 d ld.1
          exact ⟨t, Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by omega),ht⟩,by omega⟩)
      exact bad (by simpa [Finset.insert_erase m] using haveB)
    exact Nat.lt_of_le_of_lt (minB no e le_rfl).1 (Finset.card_erase_lt_of_mem m)
  have out : p ∉ A := fun e => Nat.lt_irrefl _ (erase ha la e)
  refine ⟨A,a,p,b,ha,la,hb,ep,pb,out,?_⟩
  intro B subB
  refine ⟨fun yes ab => ha (h.down yes ab), ?_⟩
  intro ab
  by_contra bad
  obtain ⟨c,_,lc,_⟩ := minGap h bad
  have ac : a.val ≤ c.val := by
    rcases Finset.mem_insert.mp (subB lc.1) with rfl|m
    · omega
    exact la.2 c m
  have lt := Finset.card_lt_card (show B ⊂ insert p A from
    ⟨subB,fun s => ab (fun i hi => s (Finset.mem_insert_of_mem hi))⟩)
  rw [Finset.card_insert_of_notMem out] at lt
  obtain ⟨ge,rfl⟩ := And.intro (minB bad lc ac).1 ((minB bad lc ac).2 (by omega))
  by_cases m : p ∈ B
  · have := erase bad lc m
    omega
  have ba : B ⊆ A := by
    intro x hx
    exact (Finset.mem_insert.mp (subB hx)).resolve_left (fun e => m (e ▸ hx))
  exact ab (Finset.eq_of_subset_of_card_le ba ge ▸ Finset.Subset.refl _)


private theorem simplexEq {x y : (N n).obj m} (h : ∀ i, x.obj i = y.obj i) : x = y := by
  cases x with
  | mk a f _ _ =>
    cases y with
    | mk b g _ _ =>
      have e : a = b := funext h
      subst b
      have t : @f = @g := by
        funext i j u
        cases f u
        cases g u
        rfl
      cases t
      rfl

private def cell (φ : V m ↪o V n) : (N n).obj m where
  obj := φ
  hom h := ⟨φ.monotone h⟩
  hom_id _ := rfl
  hom_comp _ _ := rfl

private theorem factor {B : Finset (V n)} {φ : V m ↪o V n}
    (rangeEq : ∀ v, v ∈ B ↔ ∃ i, φ i = v) {l} (x : (N n).obj l) :
    supp x ⊆ B ↔ ∃ α : MonoMap l m, x = (N n).map α (cell φ) := by
  constructor
  · intro sub
    have ex (i) := (rangeEq (x.obj i)).mp (sub (memSupp.mpr ⟨i,rfl⟩))
    let f i := (ex i).choose
    have e (i) : φ (f i) = x.obj i := (ex i).choose_spec
    have mono {i j} (h : i ≤ j) : f i ≤ f j := by
      apply φ.le_iff_le.mp
      exact (e i).symm ▸ (e j).symm ▸ (x.hom h).down
    exact ⟨⟨f,mono⟩, simplexEq fun i => (e i).symm⟩
  · rintro ⟨α,rfl⟩ v hv
    obtain ⟨i,rfl⟩ := memSupp.mp hv
    exact (rangeEq _).mpr ⟨α.toFun i,rfl⟩

private theorem attach {P : Family n} (h : Good P) (miss : ∃ A, A ∉ P) :
    ∃ (R : Family n) (g : Good R), P ⊂ R ∧ IsSingleInnerHornStep (sub h) (sub g) := by
  classical
  obtain ⟨A,a,p,b,ha,la,hb,ep,pb,out,crit⟩ := nextPair h miss
  let B := insert p A
  let R := P ∪ B.powerset
  have spec (U) : U ∈ R ↔ U ∈ P ∨ U ⊆ B := by simp [R]
  have inc : A ⊆ B := fun _ hx => Finset.mem_insert_of_mem hx
  have g : Good R := by
    constructor
    · intro U W hu sub
      exact (spec W).mpr (((spec U).mp hu).imp (fun e => h.down e sub) (fun e => sub.trans e))
    · exact fun z => (spec _).mpr (.inl (h.small z))
    · intro U c q hu lc eq gap
      apply (spec _).mpr
      by_cases yes : U ∈ P
      · exact .inl (h.pair yes lc eq gap)
      have ub := ((spec U).mp hu).resolve_left yes
      have au : A ⊆ U := by
        by_contra bad
        exact yes ((crit U ub).mpr bad)
      have ca := lc.2 a (au la.1)
      have ac : a.val ≤ c.val := by
        rcases Finset.mem_insert.mp (ub lc.1) with rfl|z
        · omega
        exact la.2 c z
      have qp : q = p := Fin.ext (by omega)
      exact .inr (Finset.insert_subset (qp ▸ Finset.mem_insert_self p A) ub)
  have proper : P ⊂ R :=
    ⟨fun _ e => (spec _).mpr (.inl e), fun sub => ha (sub ((spec A).mpr (.inr inc)))⟩
  refine ⟨R,g,proper,?_⟩
  have pos := Finset.card_pos.mpr (show B.Nonempty from ⟨a,inc la.1⟩)
  let m := B.card-1
  have sz : B.card = m+1 := by unfold m; omega
  let φ : V m ↪o V n := B.orderEmbOfFin sz
  have rng (v) : v ∈ B ↔ ∃ i, φ i = v := by
    change v ∈ B ↔ v ∈ Set.range (B.orderEmbOfFin sz)
    rw [Finset.range_orderEmbOfFin]
    rfl
  obtain ⟨k,hk⟩ := (rng p).mp (Finset.mem_insert_self p A)
  obtain ⟨i,hi⟩ := (rng a).mp (inc la.1)
  obtain ⟨j,hj⟩ := (rng b).mp (inc hb)
  have ik : i < k := φ.lt_iff_lt.mp (by rw [hi,hk]; exact Fin.lt_def.mpr (by omega))
  have kj : k < j := φ.lt_iff_lt.mp (by rw [hk,hj]; exact pb)
  change i.val < k.val at ik
  change k.val < j.val at kj
  have jm : j.val < m+1 := j.isLt
  refine ⟨m,k,by omega,by omega,cell φ,?_,?_,?_⟩
  · intro l α
    let x := (N n).map α (cell φ)
    have subB := (factor rng x).mpr ⟨α,rfl⟩
    change supp x ∈ P ↔ _
    rw [crit _ subB]
    constructor
    · intro z
      by_contra none
      apply z
      intro v hv
      obtain ⟨u,eu⟩ := (rng v).mp (inc hv)
      have ne : u ≠ k := fun e => out ((eu.symm.trans ((congrArg φ e).trans hk)) ▸ hv)
      by_contra nz
      exact none ⟨u,ne,fun w ew => nz (memSupp.mpr ⟨w,(congrArg φ ew).trans eu⟩)⟩
    · rintro ⟨u,ne,no⟩ subA
      have mem : φ u ∈ B := (rng _).mpr ⟨u,rfl⟩
      have vu : φ u ∈ A := (Finset.mem_insert.mp mem).resolve_left
        (fun e => ne (φ.injective (e.trans hk.symm)))
      obtain ⟨w,ew⟩ := memSupp.mp (subA vu)
      exact no w (φ.injective ew)
  · intro l α β _ _ e
    have t : α.toFun = β.toFun := funext fun i =>
      φ.injective (congrArg (fun y : (N n).obj l => y.obj i) e)
    cases α
    cases β
    exact (MonoMap.mk.injEq ..).mpr t
  · intro l x
    exact (spec _).trans (or_congr_right (factor rng x))


private theorem filtration (n : Nat) :
    InnerHornFiltration (segalSpine n) (SubSSet.top (N n)) := by
  classical
  let reachable (P : Family n) := ∃ h : Good P, InnerHornFiltration (segalSpine n) (sub h)
  let L := Finset.univ.filter reachable
  have spec (P) : P ∈ L ↔ reachable P := by simp [L]
  have ne : L.Nonempty := by
    obtain ⟨P,h,e⟩ := initial n
    refine ⟨P,(spec P).mpr ⟨h,?_⟩⟩
    rw [e]
    exact .refl _
  obtain ⟨P,hP,maximal⟩ := L.exists_max_image Finset.card ne
  obtain ⟨h,steps⟩ := (spec P).mp hP
  have all (A) : A ∈ P := by
    by_contra bad
    obtain ⟨R,g,lt,step⟩ := attach h ⟨A,bad⟩
    have le := maximal R ((spec R).mpr ⟨g,.step steps step⟩)
    exact Nat.not_le_of_lt (Finset.card_lt_card lt) le
  have top : sub h = SubSSet.top (N n) :=
    subEq (fun _ x => ⟨fun _ => trivial,fun _ => all (supp x)⟩)
  exact top ▸ steps

end Spine

theorem OMA.solution : OMA.R_mo_195276_R1.H3 :=
  ⟨fun _ _ h => Spine.anodyne h,fun n _ => Spine.filtration n⟩
