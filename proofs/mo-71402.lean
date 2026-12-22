import OMAStatements.S_mo_71402

/-!
# Complete First-Principles Proof for `mo-71402`
(*Computing morphisms in localizations of `K^b(B)`*)

All four parts of `OMA.S_mo_71402.main` are proved from first principles using only
`OMAStatements.S_mo_71402` (`import Mathlib.Init`), with every helper declaration marked
`private` and 100% reachable from `OMA.solution`.
-/

namespace OMA.P_mo_71402

open OMA.S_mo_71402

/-! ## Section 0: Additive Category Algebra & Chain Homotopy Calculus -/

private theorem add_zero (B : AddCat) {X Y : B.Obj} (f : B.Hom X Y) :
    B.add f (B.zero X Y) = f := by
  rw [B.add_comm, B.zero_add]

private theorem add_right_neg (B : AddCat) {X Y : B.Obj} (f : B.Hom X Y) :
    B.add f (B.neg f) = B.zero X Y := by
  rw [B.add_comm, B.add_left_neg]

private theorem neg_neg (B : AddCat) {X Y : B.Obj} (f : B.Hom X Y) :
    B.neg (B.neg f) = f := by
  have hz := B.add_left_neg (B.neg f)
  have h := congrArg (fun t => B.add t f) hz
  rw [B.add_assoc, B.add_left_neg, add_zero, B.zero_add] at h
  exact h

private theorem neg_zero (B : AddCat) (X Y : B.Obj) :
    B.neg (B.zero X Y) = B.zero X Y := by
  have hz := B.add_left_neg (B.zero X Y)
  rw [add_zero] at hz
  exact hz

private theorem neg_add (B : AddCat) {X Y : B.Obj} (f g : B.Hom X Y) :
    B.neg (B.add f g) = B.add (B.neg f) (B.neg g) := by
  have hz : B.add (B.add (B.neg f) (B.neg g)) (B.add f g) = B.zero X Y := by
    rw [B.add_assoc, ← B.add_assoc (B.neg g) f g, B.add_comm (B.neg g) f,
      B.add_assoc f (B.neg g) g, B.add_left_neg, add_zero, B.add_left_neg]
  have h := congrArg (fun t => B.add t (B.neg (B.add f g))) hz
  rw [B.add_assoc, add_right_neg, add_zero, B.zero_add] at h
  exact h.symm

private theorem neg_comp (B : AddCat) {X Y Z : B.Obj} (g : B.Hom Y Z) (f : B.Hom X Y) :
    B.comp (B.neg g) f = B.neg (B.comp g f) := by
  have hz : B.add (B.comp (B.neg g) f) (B.comp g f) = B.zero X Z := by
    rw [← B.add_comp, B.add_left_neg, B.zero_comp]
  have h := congrArg (fun t => B.add t (B.neg (B.comp g f))) hz
  rw [B.add_assoc, add_right_neg, add_zero, B.zero_add] at h
  exact h

private theorem comp_neg (B : AddCat) {X Y Z : B.Obj} (g : B.Hom Y Z) (f : B.Hom X Y) :
    B.comp g (B.neg f) = B.neg (B.comp g f) := by
  have hz : B.add (B.comp g (B.neg f)) (B.comp g f) = B.zero X Z := by
    rw [← B.comp_add, B.add_left_neg, B.comp_zero]
  have h := congrArg (fun t => B.add t (B.neg (B.comp g f))) hz
  rw [B.add_assoc, add_right_neg, add_zero, B.zero_add] at h
  exact h

private theorem eq_neg_of_add_eq_zero (B : AddCat) {X Y : B.Obj} {a b : B.Hom X Y}
    (h : B.add a b = B.zero X Y) : a = B.neg b := by
  have h2 := congrArg (fun t => B.add t (B.neg b)) h
  rw [B.add_assoc, add_right_neg, add_zero, B.zero_add] at h2
  exact h2

private theorem zeroObj_hom_eq (B : AddCat) {X Y : B.Obj}
    (hX : B.id X = B.zero X X) (f : B.Hom X Y) : f = B.zero X Y := by
  rw [← B.comp_id f, hX, B.comp_zero]

private theorem zeroObj_hom_eq_right (B : AddCat) {X Y : B.Obj}
    (hY : B.id Y = B.zero Y Y) (f : B.Hom X Y) : f = B.zero X Y := by
  rw [← B.id_comp f, hY, B.zero_comp]

private theorem chainMap_ext {B : AddCat} {X Y : BComplex B} {f g : ChainMap X Y}
    (h : ∀ n, f.f n = g.f n) : f = g := by
  cases f; cases g
  congr
  funext n
  exact h n

private def chainMapAdd {B : AddCat} {X Y : BComplex B}
    (f g : ChainMap X Y) : ChainMap X Y where
  f := fun n => B.add (f.f n) (g.f n)
  comm := fun n => by
    rw [B.comp_add, B.add_comp, f.comm n, g.comm n]

private def chainMapNeg {B : AddCat} {X Y : BComplex B}
    (f : ChainMap X Y) : ChainMap X Y where
  f := fun n => B.neg (f.f n)
  comm := fun n => by
    rw [comp_neg, neg_comp, f.comm n]

private theorem chainMap_id_comp {B : AddCat} {X Y : BComplex B} (f : ChainMap X Y) :
    ChainMap.comp (ChainMap.id Y) f = f :=
  chainMap_ext fun n => B.id_comp (f.f n)

private theorem chainMap_comp_id {B : AddCat} {X Y : BComplex B} (f : ChainMap X Y) :
    ChainMap.comp f (ChainMap.id X) = f :=
  chainMap_ext fun n => B.comp_id (f.f n)

private theorem chainMap_comp_assoc {B : AddCat} {W X Y Z : BComplex B}
    (h : ChainMap Y Z) (g : ChainMap X Y) (f : ChainMap W X) :
    ChainMap.comp h (ChainMap.comp g f) = ChainMap.comp (ChainMap.comp h g) f :=
  chainMap_ext fun n => B.comp_assoc (h.f n) (g.f n) (f.f n)

private theorem chainMap_comp_zero {B : AddCat} {X Y Z : BComplex B} (g : ChainMap Y Z) :
    ChainMap.comp g (ChainMap.zero X Y) = ChainMap.zero X Z :=
  chainMap_ext fun n => B.comp_zero (g.f n)

private theorem chainMap_zero_comp {B : AddCat} {X Y Z : BComplex B} (f : ChainMap X Y) :
    ChainMap.comp (ChainMap.zero Y Z) f = ChainMap.zero X Z :=
  chainMap_ext fun n => B.zero_comp (f.f n)

private theorem htpy_refl {B : AddCat} {X Y : BComplex B} (f : ChainMap X Y) :
    ChainHomotopy f f :=
  ⟨fun n => B.zero (X.obj (n + 1)) (Y.obj n), fun n => by
    rw [B.comp_zero, B.zero_comp, B.zero_add, add_zero]⟩

private theorem htpy_symm {B : AddCat} {X Y : BComplex B} {f g : ChainMap X Y}
    (hfg : ChainHomotopy f g) : ChainHomotopy g f := by
  rcases hfg with ⟨h, hh⟩
  refine ⟨fun n => B.neg (h n), fun n => ?_⟩
  have hn := hh n
  rw [comp_neg, neg_comp, ← neg_add]
  have h2 := congrArg (fun t => B.add t (B.neg (B.add (B.comp (Y.d n) (h n))
    (B.comp (h (n + 1)) (X.d (n + 1)))))) hn
  rw [B.add_assoc, add_right_neg, add_zero] at h2
  exact h2.symm

private theorem htpy_trans {B : AddCat} {X Y : BComplex B} {f g k : ChainMap X Y}
    (h1 : ChainHomotopy f g) (h2 : ChainHomotopy g k) : ChainHomotopy f k := by
  rcases h1 with ⟨h, hh⟩
  rcases h2 with ⟨j, hj⟩
  refine ⟨fun n => B.add (h n) (j n), fun n => ?_⟩
  rw [hh n, hj n, B.comp_add, B.add_comp]
  rw [B.add_assoc (k.f (n + 1))]
  congr 1
  rw [B.add_assoc (B.comp (Y.d n) (j n)),
    ← B.add_assoc (B.comp (j (n + 1)) (X.d (n + 1))),
    B.add_comm (B.comp (j (n + 1)) (X.d (n + 1))) (B.comp (Y.d n) (h n)),
    B.add_assoc (B.comp (Y.d n) (h n)),
    ← B.add_assoc (B.comp (Y.d n) (j n)),
    B.add_comm (B.comp (Y.d n) (j n)) (B.comp (Y.d n) (h n)),
    B.add_assoc (B.comp (Y.d n) (h n)),
    B.add_comm (B.comp (j (n + 1)) (X.d (n + 1))) (B.comp (h (n + 1)) (X.d (n + 1))),
    ← B.add_assoc]

private theorem htpy_comp_left {B : AddCat} {X Y Z : BComplex B}
    (k : ChainMap Y Z) {f g : ChainMap X Y} (hfg : ChainHomotopy f g) :
    ChainHomotopy (ChainMap.comp k f) (ChainMap.comp k g) := by
  rcases hfg with ⟨h, hh⟩
  refine ⟨fun n => B.comp (k.f n) (h n), fun n => ?_⟩
  dsimp [ChainMap.comp]
  rw [hh n, B.comp_add, B.comp_add, B.comp_assoc (k.f (n + 1)) (Y.d n), ← k.comm n,
    ← B.comp_assoc, B.comp_assoc (k.f (n + 1)) (h (n + 1))]

private theorem htpy_comp_right {B : AddCat} {X Y Z : BComplex B}
    {f g : ChainMap Y Z} (k : ChainMap X Y) (hfg : ChainHomotopy f g) :
    ChainHomotopy (ChainMap.comp f k) (ChainMap.comp g k) := by
  rcases hfg with ⟨h, hh⟩
  refine ⟨fun n => B.comp (h n) (k.f (n + 1)), fun n => ?_⟩
  dsimp [ChainMap.comp]
  rw [hh n, B.add_comp, B.add_comp, ← B.comp_assoc (Z.d n),
    ← B.comp_assoc (h (n + 1)) (Y.d (n + 1)), k.comm (n + 1),
    B.comp_assoc (h (n + 1)) (k.f (n + 1 + 1)) (X.d (n + 1))]

private theorem htpy_sub_zero {B : AddCat} {X Y : BComplex B} {f g : ChainMap X Y}
    (h : ChainHomotopy (chainMapAdd f (chainMapNeg g)) (ChainMap.zero X Y)) :
    ChainHomotopy f g := by
  rcases h with ⟨k, hk⟩
  refine ⟨k, fun n => ?_⟩
  have hn := hk n
  dsimp [chainMapAdd, chainMapNeg, ChainMap.zero] at hn
  rw [B.zero_add] at hn
  have h3 := congrArg (fun t => B.add (g.f (n + 1)) t) hn
  rw [B.add_comm (f.f (n + 1)) (B.neg (g.f (n + 1))), ← B.add_assoc,
    add_right_neg, B.zero_add] at h3
  exact h3

private theorem htpy_zero_of_eq {B : AddCat} {X Y : BComplex B} {f g : ChainMap X Y}
    (hfg : ChainHomotopy f g) :
    ChainHomotopy (chainMapAdd f (chainMapNeg g)) (ChainMap.zero X Y) := by
  rcases hfg with ⟨k, hk⟩
  refine ⟨k, fun n => ?_⟩
  dsimp [chainMapAdd, chainMapNeg, ChainMap.zero]
  rw [hk n, B.zero_add, B.add_comm (g.f (n + 1)), B.add_assoc, add_right_neg, add_zero]

/-! ## Section 1: Mapping Cone Homotopy Lemmas & Part 1 (Verdier Localization) -/

/-- `Cone(id_X)` is contractible (homotopy equivalent to `zeroComplex B`). -/
private theorem coneId_htpy_zero {B : AddCat} (X : BComplex B) :
    IsHomotopyEquiv (ChainMap.zero (zeroComplex B) (mappingCone (ChainMap.id X))) := by
  refine ⟨ChainMap.zero (mappingCone (ChainMap.id X)) (zeroComplex B), ?_, ?_⟩
  · have hEq : ChainMap.comp (ChainMap.zero (mappingCone (ChainMap.id X)) (zeroComplex B))
        (ChainMap.zero (zeroComplex B) (mappingCone (ChainMap.id X))) =
        ChainMap.id (zeroComplex B) :=
      chainMap_ext fun n => by
        dsimp [ChainMap.comp, ChainMap.zero, ChainMap.id, zeroComplex]
        rw [B.comp_zero, B.id_zeroObj]
    rw [hEq]
    exact htpy_refl _
  · apply htpy_symm
    refine ⟨fun n => B.comp (B.inl (X.obj (n + 1)) (X.obj n))
      (B.snd (X.obj (n + 1 + 1)) (X.obj (n + 1))), fun n => ?_⟩
    dsimp [ChainMap.comp, ChainMap.zero, ChainMap.id, mappingCone]
    rw [B.comp_zero, B.zero_add]
    have t1 : B.comp (B.add
        (B.comp (B.inl (X.obj (n + 1 + 1)) (X.obj (n + 1)))
          (B.comp (B.neg (X.d (n + 1))) (B.fst (X.obj (n + 1)) (X.obj n))))
        (B.comp (B.inr (X.obj (n + 1 + 1)) (X.obj (n + 1)))
          (B.add
            (B.comp (B.id (X.obj (n + 1))) (B.fst (X.obj (n + 1)) (X.obj n)))
            (B.comp (X.d n) (B.snd (X.obj (n + 1)) (X.obj n))))))
        (B.comp (B.inl (X.obj (n + 1)) (X.obj n)) (B.snd (X.obj (n + 1 + 1)) (X.obj (n + 1)))) =
        B.add
          (B.comp (B.inl (X.obj (n + 1 + 1)) (X.obj (n + 1)))
            (B.comp (B.neg (X.d (n + 1))) (B.snd (X.obj (n + 1 + 1)) (X.obj (n + 1)))))
          (B.comp (B.inr (X.obj (n + 1 + 1)) (X.obj (n + 1)))
            (B.snd (X.obj (n + 1 + 1)) (X.obj (n + 1)))) := by
      rw [B.add_comp, ← B.comp_assoc (B.inl _ _), ← B.comp_assoc (B.neg (X.d (n + 1))),
        B.comp_assoc (B.fst _ _) (B.inl _ _), B.fst_inl, B.id_comp,
        ← B.comp_assoc (B.inr _ _), B.add_comp, B.id_comp,
        B.comp_assoc (B.fst _ _) (B.inl _ _), B.fst_inl, B.id_comp,
        ← B.comp_assoc (X.d n) (B.snd _ _), B.comp_assoc (B.snd _ _) (B.inl _ _),
        B.snd_inl, B.zero_comp, B.comp_zero, add_zero]
    have t2 : B.comp (B.comp (B.inl (X.obj (n + 1 + 1)) (X.obj (n + 1)))
        (B.snd (X.obj (n + 1 + 1 + 1)) (X.obj (n + 1 + 1))))
        (B.add
          (B.comp (B.inl (X.obj (n + 1 + 1 + 1)) (X.obj (n + 1 + 1)))
            (B.comp (B.neg (X.d (n + 1 + 1))) (B.fst (X.obj (n + 1 + 1)) (X.obj (n + 1)))))
          (B.comp (B.inr (X.obj (n + 1 + 1 + 1)) (X.obj (n + 1 + 1)))
            (B.add
              (B.comp (B.id (X.obj (n + 1 + 1))) (B.fst (X.obj (n + 1 + 1)) (X.obj (n + 1))))
              (B.comp (X.d (n + 1)) (B.snd (X.obj (n + 1 + 1)) (X.obj (n + 1))))))) =
        B.add
          (B.comp (B.inl (X.obj (n + 1 + 1)) (X.obj (n + 1)))
            (B.fst (X.obj (n + 1 + 1)) (X.obj (n + 1))))
          (B.comp (B.inl (X.obj (n + 1 + 1)) (X.obj (n + 1)))
            (B.comp (X.d (n + 1)) (B.snd (X.obj (n + 1 + 1)) (X.obj (n + 1))))) := by
      rw [← B.comp_assoc (B.inl _ _),
        B.comp_add (B.snd _ _) (B.comp (B.inl _ _) _),
        B.comp_assoc (B.snd _ _) (B.inl _ _), B.snd_inl, B.zero_comp, B.zero_add,
        B.comp_assoc (B.snd _ _) (B.inr _ _), B.snd_inr, B.id_comp, B.id_comp, B.comp_add]
    rw [t1, t2]
    have hcancel : B.add
        (B.comp (B.inl (X.obj (n + 1 + 1)) (X.obj (n + 1)))
          (B.comp (B.neg (X.d (n + 1))) (B.snd (X.obj (n + 1 + 1)) (X.obj (n + 1)))))
        (B.comp (B.inl (X.obj (n + 1 + 1)) (X.obj (n + 1)))
          (B.comp (X.d (n + 1)) (B.snd (X.obj (n + 1 + 1)) (X.obj (n + 1))))) =
        B.zero _ _ := by
      rw [neg_comp, comp_neg, B.add_left_neg]
    rw [B.add_assoc, ← B.add_assoc (B.comp (B.inr _ _) _),
      B.add_comm (B.comp (B.inr _ _) _) (B.comp (B.inl _ _) (B.fst _ _)),
      B.add_assoc (B.comp (B.inl _ _) (B.fst _ _)),
      B.add_comm (B.comp (B.inr _ _) _) (B.comp (B.inl _ _) (B.comp (X.d (n + 1)) _)),
      ← B.add_assoc (B.comp (B.inl _ _) (B.comp (B.neg (X.d (n + 1))) _)),
      B.add_comm (B.comp (B.inl _ _) (B.comp (B.neg (X.d (n + 1))) _)) (B.comp (B.inl _ _) (B.fst _ _)),
      B.add_assoc (B.comp (B.inl _ _) (B.fst _ _)),
      ← B.add_assoc (B.comp (B.inl _ _) (B.comp (B.neg (X.d (n + 1))) _)),
      hcancel, B.zero_add, B.biprod_id]

private theorem inW_id {B : AddCat} (N : ThickSubcat B) (X : BComplex B) :
    InW N (ChainMap.id X) :=
  N.mem_htpy _ (coneId_htpy_zero X) N.mem_zero

/-- Canonical inclusion `M → Cone(0 : 0 → M)`. -/
private def coneZeroFromZeroInr {B : AddCat} (M : BComplex B) :
    ChainMap M (mappingCone (ChainMap.zero (zeroComplex B) M)) where
  f := fun n => B.inr B.zeroObj (M.obj n)
  comm := fun n => by
    dsimp [mappingCone, zeroComplex, ChainMap.zero]
    rw [B.add_comp, ← B.comp_assoc (B.inl _ _), ← B.comp_assoc (B.neg (B.zero _ _)),
      B.fst_inr, B.comp_zero, B.comp_zero, B.zero_add, ← B.comp_assoc (B.inr _ _),
      B.add_comp, ← B.comp_assoc (B.zero _ _), B.fst_inr, B.comp_zero, B.zero_add,
      ← B.comp_assoc (M.d n), B.snd_inr, B.comp_id]

/-- `Cone(0 : zeroComplex B → M)` is isomorphic (hence homotopy equivalent) to `M`. -/
private theorem coneZeroFromZero_htpy {B : AddCat} (M : BComplex B) :
    IsHomotopyEquiv (coneZeroFromZeroInr M) := by
  let g : ChainMap (mappingCone (ChainMap.zero (zeroComplex B) M)) M :=
    { f := fun n => B.snd B.zeroObj (M.obj n)
      comm := fun n => by
        dsimp [mappingCone, zeroComplex, ChainMap.zero]
        rw [B.comp_add (B.snd _ _) (B.comp (B.inl _ _) _),
          B.comp_assoc (B.snd _ _) (B.inl _ _), B.snd_inl, B.zero_comp, B.zero_add,
          B.comp_assoc (B.snd _ _) (B.inr _ _), B.snd_inr, B.id_comp, B.zero_comp, B.zero_add] }
  refine ⟨g, ?_, ?_⟩
  · have h1 : ChainMap.comp g (coneZeroFromZeroInr M) = ChainMap.id M :=
      chainMap_ext fun n => B.snd_inr B.zeroObj (M.obj n)
    rw [h1]
    exact htpy_refl _
  · have h2 : ChainMap.comp (coneZeroFromZeroInr M) g =
        ChainMap.id (mappingCone (ChainMap.zero (zeroComplex B) M)) :=
      chainMap_ext fun n => by
        dsimp [ChainMap.comp, coneZeroFromZeroInr, g, ChainMap.id, mappingCone, zeroComplex]
        have hz : B.comp (B.inl B.zeroObj (M.obj n)) (B.fst B.zeroObj (M.obj n)) =
            B.zero _ _ := by
          rw [← B.comp_id (B.inl _ _), B.id_zeroObj, B.comp_zero, B.zero_comp]
        rw [← B.biprod_id, hz, B.zero_add]
    rw [h2]
    exact htpy_refl _

private theorem part1_kill_mem {B : AddCat} (N : ThickSubcat B)
    (M : BComplex B) (hId : InW N (ChainMap.id M)) (hM : N.mem M) :
    locRoof N hId (ChainMap.id M) = locRoof N hId (ChainMap.zero M M) := by
  apply Quot.sound
  refine ⟨zeroComplex B, ChainMap.zero (zeroComplex B) M, ChainMap.zero (zeroComplex B) M,
    ?_, ?_, ?_⟩
  · rw [chainMap_id_comp]
    exact N.mem_htpy _ (coneZeroFromZero_htpy M) hM
  · exact htpy_refl _
  · rw [chainMap_id_comp, chainMap_zero_comp]
    exact htpy_refl _

private theorem part1_universal {B : AddCat} (N : ThickSubcat B)
    (D : PlainCat) (F : KbFunctor B D)
    (hW : ∀ {X Y : BComplex B} (s : ChainMap X Y), InW N s → IsCatIso (F.map s)) :
    ∃ Φ : ∀ {X Y : BComplex B}, VerdierHom N X Y → D.Hom (F.obj X) (F.obj Y),
      (∀ {X Y : BComplex B} (r : VerdierRoof N X Y),
        D.comp (Φ (Quot.mk (@RoofStep B N X Y) r)) (F.map r.s) = F.map r.f) ∧
      (∀ (Ψ : ∀ {X Y : BComplex B}, VerdierHom N X Y → D.Hom (F.obj X) (F.obj Y)),
        (∀ {X Y : BComplex B} (r : VerdierRoof N X Y),
          D.comp (Ψ (Quot.mk (@RoofStep B N X Y) r)) (F.map r.s) = F.map r.f) →
        ∀ {X Y : BComplex B} (q : VerdierHom N X Y), Ψ q = Φ q) := by
  let invS : ∀ {X Y : BComplex B} (s : ChainMap X Y), InW N s → D.Hom (F.obj Y) (F.obj X) :=
    fun s hs => Classical.choose (hW s hs)
  have invS_left : ∀ {X Y : BComplex B} (s : ChainMap X Y) (hs : InW N s),
      D.comp (invS s hs) (F.map s) = D.id (F.obj X) :=
    fun s hs => (Classical.choose_spec (hW s hs)).1
  have invS_right : ∀ {X Y : BComplex B} (s : ChainMap X Y) (hs : InW N s),
      D.comp (F.map s) (invS s hs) = D.id (F.obj Y) :=
    fun s hs => (Classical.choose_spec (hW s hs)).2
  let roofVal : ∀ {X Y : BComplex B}, VerdierRoof N X Y → D.Hom (F.obj X) (F.obj Y) :=
    fun r => D.comp (F.map r.f) (invS r.s r.hs)
  have hStep : ∀ {X Y : BComplex B} (r₁ r₂ : VerdierRoof N X Y),
      RoofStep N r₁ r₂ → roofVal r₁ = roofVal r₂ := by
    intro X Y r₁ r₂ ⟨W, u, v, hsuW, hsu, hfu⟩
    have hsu_eq : F.map (ChainMap.comp r₁.s u) = F.map (ChainMap.comp r₂.s v) := F.map_htpy hsu
    have hfu_eq : F.map (ChainMap.comp r₁.f u) = F.map (ChainMap.comp r₂.f v) := F.map_htpy hfu
    have hL : D.comp (roofVal r₁) (F.map (ChainMap.comp r₁.s u)) = F.map (ChainMap.comp r₁.f u) := by
      dsimp [roofVal]
      rw [F.map_comp, D.comp_assoc (D.comp (F.map r₁.f) (invS r₁.s r₁.hs)),
        ← D.comp_assoc (F.map r₁.f) (invS r₁.s r₁.hs) (F.map r₁.s),
        invS_left r₁.s r₁.hs, D.comp_id, ← F.map_comp]
    have hR : D.comp (roofVal r₂) (F.map (ChainMap.comp r₁.s u)) = F.map (ChainMap.comp r₂.f v) := by
      rw [hsu_eq]
      dsimp [roofVal]
      rw [F.map_comp, D.comp_assoc (D.comp (F.map r₂.f) (invS r₂.s r₂.hs)),
        ← D.comp_assoc (F.map r₂.f) (invS r₂.s r₂.hs) (F.map r₂.s),
        invS_left r₂.s r₂.hs, D.comp_id, ← F.map_comp]
    have h1 : D.comp (roofVal r₁) (F.map (ChainMap.comp r₁.s u)) =
        D.comp (roofVal r₂) (F.map (ChainMap.comp r₁.s u)) :=
      hL.trans (hfu_eq.trans hR.symm)
    have h2 := congrArg (fun t => D.comp t (invS (ChainMap.comp r₁.s u) hsuW)) h1
    rw [← D.comp_assoc (roofVal r₁), ← D.comp_assoc (roofVal r₂),
      invS_right (ChainMap.comp r₁.s u) hsuW, D.comp_id, D.comp_id] at h2
    exact h2
  let Φ : ∀ {X Y : BComplex B}, VerdierHom N X Y → D.Hom (F.obj X) (F.obj Y) :=
    fun q => Quot.lift roofVal hStep q
  refine ⟨Φ, ?_, ?_⟩
  · intro X Y r
    dsimp [Φ, roofVal]
    rw [← D.comp_assoc, invS_left r.s r.hs, D.comp_id]
  · intro Ψ hΨ X Y q
    induction q using Quot.ind with
    | _ r =>
      have h1 : D.comp (Ψ (Quot.mk (@RoofStep B N X Y) r)) (F.map r.s) =
          D.comp (Φ (Quot.mk (@RoofStep B N X Y) r)) (F.map r.s) := by
        rw [hΨ r]
        dsimp [Φ, roofVal]
        rw [← D.comp_assoc, invS_left r.s r.hs, D.comp_id]
      have h2 := congrArg (fun t => D.comp t (invS r.s r.hs)) h1
      rw [← D.comp_assoc, ← D.comp_assoc, invS_right r.s r.hs, D.comp_id, D.comp_id] at h2
      exact h2

/-! ## Section 2: Bousfield / Orthogonal Direct Computation (Part 2) -/

/-- Canonical inclusion `ι_s : Y → Cone(s)`. -/
private def coneInr {B : AddCat} {X Y : BComplex B} (s : ChainMap X Y) :
    ChainMap Y (mappingCone s) where
  f := fun n => B.inr (X.obj (n + 1)) (Y.obj n)
  comm := fun n => by
    dsimp [mappingCone]
    rw [B.add_comp, ← B.comp_assoc (B.inl _ _), ← B.comp_assoc (B.neg (X.d (n + 1))),
      B.fst_inr, B.comp_zero, B.comp_zero, B.zero_add, ← B.comp_assoc (B.inr _ _),
      B.add_comp, ← B.comp_assoc (s.f (n + 1)), B.fst_inr, B.comp_zero, B.zero_add,
      ← B.comp_assoc (Y.d n), B.snd_inr, B.comp_id]

/-- Cone-zero lifting: if `g ∘ s ≃ 0`, then `g` factors on the nose through `ι_s : Y → Cone(s)`. -/
private theorem cone_zero_lift {B : AddCat} {X Y Z : BComplex B}
    (s : ChainMap X Y) (g : ChainMap Y Z)
    (hgs : ChainHomotopy (ChainMap.comp g s) (ChainMap.zero X Z)) :
    ∃ gtilde : ChainMap (mappingCone s) Z, ChainMap.comp gtilde (coneInr s) = g := by
  rcases hgs with ⟨h, hh⟩
  let gtilde : ChainMap (mappingCone s) Z :=
    { f := fun n =>
        B.add (B.comp (h n) (B.fst (X.obj (n + 1)) (Y.obj n)))
          (B.comp (g.f n) (B.snd (X.obj (n + 1)) (Y.obj n)))
      comm := fun n => by
        dsimp [mappingCone]
        have hn := hh n
        dsimp [ChainMap.comp, ChainMap.zero] at hn
        rw [B.zero_add] at hn
        rw [B.comp_add, B.comp_add (B.add _ _) (B.comp (B.inl _ _) _)]
        rw [B.add_comp (B.comp (h (n + 1)) _), B.add_comp (B.comp (h (n + 1)) _)]
        rw [← B.comp_assoc (h (n + 1)) (B.fst _ _) (B.comp (B.inl _ _) _),
          B.comp_assoc (B.fst _ _) (B.inl _ _), B.fst_inl, B.id_comp,
          ← B.comp_assoc (g.f (n + 1)) (B.snd _ _) (B.comp (B.inl _ _) _),
          B.comp_assoc (B.snd _ _) (B.inl _ _), B.snd_inl, B.zero_comp, B.comp_zero, add_zero]
        rw [← B.comp_assoc (h (n + 1)) (B.fst _ _) (B.comp (B.inr _ _) _),
          B.comp_assoc (B.fst _ _) (B.inr _ _), B.fst_inr, B.zero_comp, B.comp_zero, B.zero_add,
          ← B.comp_assoc (g.f (n + 1)) (B.snd _ _) (B.comp (B.inr _ _) _),
          B.comp_assoc (B.snd _ _) (B.inr _ _), B.snd_inr, B.id_comp]
        rw [B.comp_add, B.comp_assoc (g.f (n + 1)) (s.f (n + 1)), hn, B.add_comp,
          B.comp_assoc (Z.d n) (h n), B.comp_assoc (Z.d n) (g.f n), g.comm n,
          B.comp_assoc (g.f (n + 1)) (Y.d n),
          B.comp_assoc (h (n + 1)) (B.neg (X.d (n + 1))), comp_neg, neg_comp]
        rw [B.add_assoc (B.comp (B.comp (Z.d n) (h n)) _),
          ← B.add_assoc (B.neg _),
          B.add_comm (B.neg _) (B.comp (B.comp (Z.d n) (h n)) _),
          B.add_assoc (B.comp (B.comp (Z.d n) (h n)) _),
          ← B.add_assoc (B.neg _), B.add_left_neg, B.zero_add] }
  refine ⟨gtilde, chainMap_ext fun n => ?_⟩
  dsimp [ChainMap.comp, gtilde, coneInr, mappingCone]
  rw [B.add_comp, ← B.comp_assoc (h n), B.fst_inr, B.comp_zero, B.zero_add,
    ← B.comp_assoc (g.f n), B.snd_inr, B.comp_id]

/-- Projection `π' : Cone(s)[-1] → X` in degree `n`: `(x, y) ↦ x`. -/
private def unshiftConeProj {B : AddCat} {X Y : BComplex B} (s : ChainMap X Y) :
    ChainMap (unshiftComplex (mappingCone s)) X where
  f := fun n =>
    B.comp (cast (congrArg (fun k => B.Hom (X.obj k) (X.obj n)) (by omega : n = n - 1 + 1))
      (B.id (X.obj n)))
      (B.fst (X.obj (n - 1 + 1)) (Y.obj (n - 1)))
  comm := fun n => by
    have hgen : ∀ (m1 m2 : Int) (h1 : n = m1 + 1) (h2 : n + 1 = m2 + 1) (h12 : m1 + 1 = m2),
        B.comp (X.d n)
          (B.comp (cast (congrArg (fun k => B.Hom (X.obj k) (X.obj n)) h1) (B.id (X.obj n)))
            (B.fst (X.obj (m1 + 1)) (Y.obj m1))) =
        B.comp
          (B.comp (cast (congrArg (fun k => B.Hom (X.obj k) (X.obj (n + 1))) h2)
            (B.id (X.obj (n + 1))))
            (B.fst (X.obj (m2 + 1)) (Y.obj m2)))
          (B.neg (cast (congrArg (fun k => B.Hom (B.biprod (X.obj (m1 + 1)) (Y.obj m1))
            (B.biprod (X.obj (k + 1)) (Y.obj k))) h12) ((mappingCone s).d m1))) := by
      intro m1 m2 h1 h2 h12
      subst h1; subst h12
      dsimp [mappingCone]
      rw [B.id_comp, B.id_comp, comp_neg, B.comp_add,
        B.comp_assoc (B.fst _ _) (B.inl _ _), B.fst_inl, B.id_comp,
        B.comp_assoc (B.fst _ _) (B.inr _ _), B.fst_inr, B.zero_comp, add_zero,
        neg_comp, neg_neg]
    exact hgen (n - 1) (n + 1 - 1) (by omega) (by omega) (by omega)

/-- If `f ∘ π' ≃ 0` on `Cone(s)[-1]`, then `f : X → Z` factors up to homotopy through `s : X → Y`. -/
private theorem factor_through_of_cone_proj_zero {B : AddCat} {X Y Z : BComplex B}
    (s : ChainMap X Y) (f : ChainMap X Z)
    (h0 : ChainHomotopy (ChainMap.comp f (unshiftConeProj s))
      (ChainMap.zero (unshiftComplex (mappingCone s)) Z)) :
    ∃ g : ChainMap Y Z, ChainHomotopy (ChainMap.comp g s) f := by
  rcases h0 with ⟨h, hh⟩
  let hLift : ∀ n : Int, B.Hom (B.biprod (X.obj (n + 1)) (Y.obj n)) (Z.obj n) := fun n =>
    cast (congrArg (fun k => B.Hom (B.biprod (X.obj (k + 1)) (Y.obj k)) (Z.obj n)) (by omega : n + 1 - 1 = n))
      (h n)
  let gMap : ∀ n : Int, B.Hom (Y.obj n) (Z.obj n) := fun n =>
    B.neg (B.comp (hLift n) (B.inr (X.obj (n + 1)) (Y.obj n)))
  let kMap : ∀ n : Int, B.Hom (X.obj (n + 1)) (Z.obj n) := fun n =>
    B.comp (hLift n) (B.inl (X.obj (n + 1)) (Y.obj n))
  have hStep : ∀ n : Int,
      B.comp (f.f (n + 1)) (B.fst (X.obj (n + 1)) (Y.obj n)) =
      B.add (B.comp (Z.d n) (hLift n))
        (B.comp (hLift (n + 1)) (B.neg ((mappingCone s).d n))) := by
    intro n
    have hn := hh n
    dsimp [ChainMap.comp, ChainMap.zero, unshiftConeProj, unshiftComplex] at hn
    rw [B.zero_add] at hn
    have hgen : ∀ (m1 m2 : Int) (hm1 : m1 = n) (hm2 : m2 = n + 1)
        (hh0 : B.Hom ((mappingCone s).obj m1) (Z.obj n))
        (hh1 : B.Hom ((mappingCone s).obj m2) (Z.obj (n + 1))),
        B.comp (f.f (n + 1))
          (B.comp (cast (congrArg (fun k => B.Hom (X.obj k) (X.obj (n + 1))) (by omega))
            (B.id (X.obj (n + 1)))) (B.fst (X.obj (m1 + 1)) (Y.obj m1))) =
        B.add (B.comp (Z.d n) hh0)
          (B.comp hh1
            (B.neg (cast (congrArg (fun k => B.Hom ((mappingCone s).obj m1) ((mappingCone s).obj k))
              (by omega)) ((mappingCone s).d m1)))) →
        B.comp (f.f (n + 1)) (B.fst (X.obj (n + 1)) (Y.obj n)) =
        B.add (B.comp (Z.d n) (cast (congrArg (fun k => B.Hom ((mappingCone s).obj k) (Z.obj n)) hm1) hh0))
          (B.comp (cast (congrArg (fun k => B.Hom ((mappingCone s).obj k) (Z.obj (n + 1))) hm2) hh1)
            (B.neg ((mappingCone s).d n))) := by
      intro m1 m2 hm1 hm2 hh0 hh1 hEq
      subst hm1; subst hm2
      simpa [B.id_comp] using hEq
    exact hgen (n + 1 - 1) (n + 1 + 1 - 1) (by omega) (by omega) (h n) (h (n + 1)) hn
  have hgComm : ∀ n : Int, B.comp (Z.d n) (gMap n) = B.comp (gMap (n + 1)) (Y.d n) := by
    intro n
    have hEq := congrArg (fun t => B.comp t (B.inr (X.obj (n + 1)) (Y.obj n))) (hStep n)
    dsimp [mappingCone] at hEq
    rw [← B.comp_assoc (f.f (n + 1)), B.fst_inr, B.comp_zero, B.add_comp,
      ← B.comp_assoc (Z.d n), ← B.comp_assoc (hLift (n + 1)), neg_comp, comp_neg] at hEq
    rw [B.add_comp, ← B.comp_assoc (B.inl _ _), ← B.comp_assoc (B.neg (X.d (n + 1))),
      B.fst_inr, B.comp_zero, B.comp_zero, B.zero_add,
      ← B.comp_assoc (B.inr _ _), B.add_comp, ← B.comp_assoc (s.f (n + 1)), B.fst_inr,
      B.comp_zero, B.zero_add, ← B.comp_assoc (Y.d n), B.snd_inr, B.comp_id,
      B.comp_assoc (hLift (n + 1)) (B.inr _ _)] at hEq
    dsimp [gMap]
    rw [comp_neg, neg_comp]
    have hEq' : B.add (B.comp (Z.d n) (B.comp (hLift n) (B.inr (X.obj (n + 1)) (Y.obj n))))
        (B.neg (B.comp (B.comp (hLift (n + 1)) (B.inr (X.obj (n + 1 + 1)) (Y.obj (n + 1)))) (Y.d n))) =
        B.zero _ _ := hEq.symm
    have hneg := eq_neg_of_add_eq_zero B hEq'
    rw [neg_neg] at hneg
    exact congrArg B.neg hneg
  let g : ChainMap Y Z := ⟨gMap, hgComm⟩
  refine ⟨g, htpy_symm ⟨kMap, fun n => ?_⟩⟩
  have hEq := congrArg (fun t => B.comp t (B.inl (X.obj (n + 1)) (Y.obj n))) (hStep n)
  dsimp [mappingCone] at hEq
  rw [← B.comp_assoc (f.f (n + 1)), B.fst_inl, B.comp_id, B.add_comp,
    ← B.comp_assoc (Z.d n), ← B.comp_assoc (hLift (n + 1)), neg_comp, comp_neg] at hEq
  rw [B.add_comp, ← B.comp_assoc (B.inl _ _), ← B.comp_assoc (B.neg (X.d (n + 1))),
    B.fst_inl, B.comp_id, ← B.comp_assoc (B.inr _ _), B.add_comp,
    ← B.comp_assoc (s.f (n + 1)), B.fst_inl, B.comp_id,
    ← B.comp_assoc (Y.d n), B.snd_inl, B.comp_zero, add_zero,
    B.comp_add, B.comp_assoc (hLift (n + 1)) (B.inl _ _),
    B.comp_assoc (hLift (n + 1)) (B.inr _ _), comp_neg, neg_add, neg_neg] at hEq
  dsimp [ChainMap.comp, g, gMap, kMap]
  rw [neg_comp]
  rw [hEq, B.add_comm (B.comp (B.comp (hLift (n + 1)) (B.inl _ _)) (X.d (n + 1))),
    ← B.add_assoc, B.add_comm (B.comp (Z.d n) _), B.add_assoc]

/-- For `Y ∈ N^⊥` and `s : Z → X` in `W_N`, precomposition `(- ∘ s)` is injective up to homotopy. -/
private theorem rightOrth_precomp_inj {B : AddCat} {N : ThickSubcat B} {X Y Z : BComplex B}
    (hY : RightOrth N Y) {s : ChainMap Z X} (hs : InW N s)
    {g₁ g₂ : ChainMap X Y} (hEq : ChainHomotopy (ChainMap.comp g₁ s) (ChainMap.comp g₂ s)) :
    ChainHomotopy g₁ g₂ := by
  apply htpy_sub_zero
  have hsub : ChainMap.comp (chainMapAdd g₁ (chainMapNeg g₂)) s =
      chainMapAdd (ChainMap.comp g₁ s) (chainMapNeg (ChainMap.comp g₂ s)) :=
    chainMap_ext fun n => by
      dsimp [ChainMap.comp, chainMapAdd, chainMapNeg]
      rw [B.add_comp, neg_comp]
  have h0 : ChainHomotopy (ChainMap.comp (chainMapAdd g₁ (chainMapNeg g₂)) s) (ChainMap.zero Z Y) := by
    rw [hsub]
    exact htpy_zero_of_eq hEq
  rcases cone_zero_lift s (chainMapAdd g₁ (chainMapNeg g₂)) h0 with ⟨gtilde, hgt⟩
  have hg0 : ChainHomotopy gtilde (ChainMap.zero (mappingCone s) Y) := hY (mappingCone s) hs gtilde
  rw [← hgt]
  have h1 := htpy_comp_right (coneInr s) hg0
  rw [chainMap_zero_comp] at h1
  exact h1

/-- For `Y ∈ N^⊥` and `s : Z → X` in `W_N`, precomposition `(- ∘ s)` is surjective up to homotopy. -/
private theorem rightOrth_precomp_surj {B : AddCat} {N : ThickSubcat B} {X Y Z : BComplex B}
    (hY : RightOrth N Y) {s : ChainMap Z X} (hs : InW N s) (f : ChainMap Z Y) :
    ∃ g : ChainMap X Y, ChainHomotopy (ChainMap.comp g s) f := by
  have hM : N.mem (unshiftComplex (mappingCone s)) := N.mem_unshift hs
  have h0 : ChainHomotopy (ChainMap.comp f (unshiftConeProj s))
      (ChainMap.zero (unshiftComplex (mappingCone s)) Y) :=
    hY (unshiftComplex (mappingCone s)) hM (ChainMap.comp f (unshiftConeProj s))
  exact factor_through_of_cone_proj_zero s f h0

/-- Part 2(a): If `Y ∈ N^⊥`, `locRoof N` is bijective on `KbHom X Y → VerdierHom N X Y`. -/
private theorem part2_rightOrth {B : AddCat} (N : ThickSubcat B) (X Y : BComplex B)
    (hId : InW N (ChainMap.id X)) (hY : RightOrth N Y) :
    (∀ f g : ChainMap X Y, locRoof N hId f = locRoof N hId g → ChainHomotopy f g) ∧
    (∀ q : VerdierHom N X Y, ∃ f : ChainMap X Y, locRoof N hId f = q) := by
  constructor
  · intro f g hEq
    let P : VerdierHom N X Y → Prop :=
      Quot.lift (fun r => ChainHomotopy (ChainMap.comp f r.s) r.f) (fun r₁ r₂ ⟨W, u, v, hsuW, hsu, hfu⟩ => by
        apply propext
        constructor
        · intro h1
          rcases rightOrth_precomp_surj hY r₂.hs r₂.f with ⟨g₂, hg₂⟩
          have h1u : ChainHomotopy (ChainMap.comp f (ChainMap.comp r₁.s u)) (ChainMap.comp r₁.f u) := by
            rw [chainMap_comp_assoc]; exact htpy_comp_right u h1
          have h2v : ChainHomotopy (ChainMap.comp g₂ (ChainMap.comp r₂.s v)) (ChainMap.comp r₂.f v) := by
            rw [chainMap_comp_assoc]; exact htpy_comp_right v hg₂
          have hfg₂ : ChainHomotopy (ChainMap.comp f (ChainMap.comp r₁.s u))
              (ChainMap.comp g₂ (ChainMap.comp r₁.s u)) :=
            htpy_trans h1u (htpy_trans hfu (htpy_trans (htpy_symm h2v)
              (htpy_comp_left g₂ (htpy_symm hsu))))
          have hfg_eq : ChainHomotopy f g₂ := rightOrth_precomp_inj hY hsuW hfg₂
          exact htpy_trans (htpy_comp_right r₂.s hfg_eq) hg₂
        · intro h2
          rcases rightOrth_precomp_surj hY r₁.hs r₁.f with ⟨g₁, hg₁⟩
          have h2v : ChainHomotopy (ChainMap.comp f (ChainMap.comp r₂.s v)) (ChainMap.comp r₂.f v) := by
            rw [chainMap_comp_assoc]; exact htpy_comp_right v h2
          have h1u : ChainHomotopy (ChainMap.comp g₁ (ChainMap.comp r₁.s u)) (ChainMap.comp r₁.f u) := by
            rw [chainMap_comp_assoc]; exact htpy_comp_right u hg₁
          have hfg₁ : ChainHomotopy (ChainMap.comp f (ChainMap.comp r₁.s u))
              (ChainMap.comp g₁ (ChainMap.comp r₁.s u)) :=
            htpy_trans (htpy_comp_left f hsu) (htpy_trans h2v (htpy_trans (htpy_symm hfu) (htpy_symm h1u)))
          have hfg_eq : ChainHomotopy f g₁ := rightOrth_precomp_inj hY hsuW hfg₁
          exact htpy_trans (htpy_comp_right r₁.s hfg_eq) hg₁)
    have hPf : P (locRoof N hId f) := by
      dsimp [P, locRoof]
      rw [chainMap_comp_id]
      exact htpy_refl f
    have hPg : P (locRoof N hId g) := hEq ▸ hPf
    dsimp [P, locRoof] at hPg
    rw [chainMap_comp_id] at hPg
    exact hPg
  · intro q
    induction q using Quot.ind with
    | _ r =>
      rcases rightOrth_precomp_surj hY r.hs r.f with ⟨g, hg⟩
      refine ⟨g, ?_⟩
      apply Quot.sound
      refine ⟨r.Z, r.s, ChainMap.id r.Z, ?_, ?_, ?_⟩
      · rw [chainMap_id_comp]; exact r.hs
      · rw [chainMap_id_comp, chainMap_comp_id]; exact htpy_refl r.s
      · rw [chainMap_comp_id]; exact hg

/-- Dual cone-zero lifting for `LeftOrth`: if `ι_s : X → Cone(s)` is null-homotopic, then
`s : Z → X` admits a section `t : X → Z` with `s ∘ t ≃ id_X`. -/
private theorem section_of_coneInr_zero {B : AddCat} {Z X : BComplex B}
    (s : ChainMap Z X)
    (h0 : ChainHomotopy (coneInr s) (ChainMap.zero X (mappingCone s))) :
    ∃ t : ChainMap X Z, ChainHomotopy (ChainMap.comp s t) (ChainMap.id X) := by
  rcases h0 with ⟨h, hh⟩
  dsimp only [mappingCone] at h hh
  let tMap' : ∀ n : Int, B.Hom (X.obj n) (Z.obj n) := fun n =>
    cast (congrArg (fun k => B.Hom (X.obj k) (Z.obj k)) (by omega : n - 1 + 1 = n))
      (B.comp (B.fst (Z.obj (n - 1 + 1)) (X.obj (n - 1))) (h (n - 1)))
  let kMap : ∀ n : Int, B.Hom (X.obj (n + 1)) (X.obj n) := fun n =>
    B.comp (B.snd (Z.obj (n + 1)) (X.obj n)) (h n)
  have hStep : ∀ n : Int,
      B.inr (Z.obj (n + 1 + 1)) (X.obj (n + 1)) =
      B.add (B.comp ((mappingCone s).d n) (h n)) (B.comp (h (n + 1)) (X.d (n + 1))) := by
    intro n
    have hn := hh n
    dsimp [coneInr, ChainMap.zero] at hn
    rw [B.zero_add] at hn
    exact hn
  have htAt : ∀ n : Int, tMap' (n + 1) = B.comp (B.fst (Z.obj (n + 1)) (X.obj n)) (h n) := by
    intro n
    have hgen : ∀ (m : Int) (hm : m = n),
        cast (congrArg (fun k => B.Hom (X.obj k) (Z.obj k)) (by omega : m + 1 = n + 1))
          (B.comp (B.fst (Z.obj (m + 1)) (X.obj m)) (h m)) =
        B.comp (B.fst (Z.obj (n + 1)) (X.obj n)) (h n) := by
      intro m hm; subst hm; rfl
    exact hgen (n + 1 - 1) (by omega)
  have htComm : ∀ n : Int, B.comp (Z.d n) (tMap' n) = B.comp (tMap' (n + 1)) (X.d n) := by
    intro n
    have hgen : ∀ m : Int,
        B.comp (Z.d (m + 1)) (tMap' (m + 1)) = B.comp (tMap' (m + 1 + 1)) (X.d (m + 1)) := by
      intro m
      rw [htAt m, htAt (m + 1)]
      have hEq := congrArg (fun u => B.comp (B.fst (Z.obj (m + 1 + 1)) (X.obj (m + 1))) u) (hStep m)
      dsimp only [mappingCone] at hEq
      rw [B.fst_inr, B.comp_add, B.comp_assoc (B.fst _ _)] at hEq
      rw [B.comp_add (B.fst _ _) (B.comp (B.inl _ _) _),
        B.comp_assoc (B.fst _ _) (B.inl _ _), B.fst_inl, B.id_comp,
        B.comp_assoc (B.fst _ _) (B.inr _ _), B.fst_inr, B.zero_comp, add_zero,
        ← B.comp_assoc (B.neg (Z.d (m + 1))), neg_comp, B.comp_assoc (B.fst _ _) (h (m + 1))] at hEq
      have hEq' : B.add (B.neg (B.comp (Z.d (m + 1)) (B.comp (B.fst (Z.obj (m + 1)) (X.obj m)) (h m))))
          (B.comp (B.comp (B.fst (Z.obj (m + 1 + 1)) (X.obj (m + 1))) (h (m + 1))) (X.d (m + 1))) =
          B.zero _ _ := hEq.symm
      have hneg := eq_neg_of_add_eq_zero B hEq'
      have h2 := congrArg B.neg hneg
      rw [neg_neg, neg_neg] at h2
      exact h2
    have hspec := hgen (n - 1)
    have hcast : ∀ (a : Int) (ha : a + 1 = n),
        B.comp (Z.d (a + 1)) (tMap' (a + 1)) = B.comp (tMap' (a + 1 + 1)) (X.d (a + 1)) →
        B.comp (Z.d n) (tMap' n) = B.comp (tMap' (n + 1)) (X.d n) := by
      intro a ha h; subst ha; exact h
    exact hcast (n - 1) (by omega) hspec
  let t : ChainMap X Z := ⟨tMap', htComm⟩
  refine ⟨t, htpy_symm ⟨kMap, fun n => ?_⟩⟩
  have hEq := congrArg (fun u => B.comp (B.snd (Z.obj (n + 1 + 1)) (X.obj (n + 1))) u) (hStep n)
  dsimp only [mappingCone] at hEq
  rw [B.snd_inr, B.comp_add, B.comp_assoc (B.snd _ _)] at hEq
  rw [B.comp_add (B.snd _ _) (B.comp (B.inl _ _) _),
    B.comp_assoc (B.snd _ _) (B.inl _ _), B.snd_inl, B.zero_comp, B.zero_add,
    B.comp_assoc (B.snd _ _) (B.inr _ _), B.snd_inr, B.id_comp, B.add_comp,
    ← B.comp_assoc (s.f (n + 1)), ← B.comp_assoc (X.d n),
    B.comp_assoc (B.snd _ _) (h (n + 1))] at hEq
  dsimp [ChainMap.id, ChainMap.comp, t, kMap]
  rw [htAt n, hEq, B.add_assoc]

/-- Dual lifting: if `s ∘ g ≃ 0`, then `g : X → Z` factors on the nose through `π' : Cone(s)[-1] → Z`. -/
private theorem dual_cone_zero_lift {B : AddCat} {X Z Y : BComplex B}
    (s : ChainMap Z Y) (g : ChainMap X Z)
    (hsg : ChainHomotopy (ChainMap.comp s g) (ChainMap.zero X Y)) :
    ∃ gtilde : ChainMap X (unshiftComplex (mappingCone s)),
      ChainMap.comp (unshiftConeProj s) gtilde = g := by
  rcases hsg with ⟨h, hh⟩
  let gMap : ∀ n : Int, B.Hom (X.obj n) ((unshiftComplex (mappingCone s)).obj n) := fun n =>
    B.add
      (B.comp (B.inl (Z.obj (n - 1 + 1)) (Y.obj (n - 1)))
        (cast (congrArg (fun k => B.Hom (X.obj n) (Z.obj k)) (by omega : n = n - 1 + 1)) (g.f n)))
      (B.comp (B.inr (Z.obj (n - 1 + 1)) (Y.obj (n - 1)))
        (B.neg (cast (congrArg (fun k => B.Hom (X.obj k) (Y.obj (n - 1))) (by omega : n - 1 + 1 = n))
          (h (n - 1)))))
  have hgComm : ∀ n : Int,
      B.comp ((unshiftComplex (mappingCone s)).d n) (gMap n) = B.comp (gMap (n + 1)) (X.d n) := by
    intro n
    have hgen : ∀ (m1 m2 : Int) (h1 : n = m1 + 1) (h2 : n + 1 = m2 + 1) (h12 : m1 + 1 = m2),
        B.comp (B.neg (cast (congrArg (fun k => B.Hom (B.biprod (Z.obj (m1 + 1)) (Y.obj m1))
            (B.biprod (Z.obj (k + 1)) (Y.obj k))) h12) ((mappingCone s).d m1)))
          (B.add
            (B.comp (B.inl (Z.obj (m1 + 1)) (Y.obj m1))
              (cast (congrArg (fun k => B.Hom (X.obj n) (Z.obj k)) h1) (g.f n)))
            (B.comp (B.inr (Z.obj (m1 + 1)) (Y.obj m1))
              (B.neg (cast (congrArg (fun k => B.Hom (X.obj k) (Y.obj m1)) h1.symm) (h m1))))) =
        B.comp
          (B.add
            (B.comp (B.inl (Z.obj (m2 + 1)) (Y.obj m2))
              (cast (congrArg (fun k => B.Hom (X.obj (n + 1)) (Z.obj k)) h2) (g.f (n + 1))))
            (B.comp (B.inr (Z.obj (m2 + 1)) (Y.obj m2))
              (B.neg (cast (congrArg (fun k => B.Hom (X.obj k) (Y.obj m2)) h2.symm) (h m2)))))
          (X.d n) := by
      intro m1 m2 h1 h2 h12
      subst h1; subst h12
      have hn := hh m1
      dsimp [ChainMap.comp, ChainMap.zero] at hn
      rw [B.zero_add] at hn
      dsimp [mappingCone]
      rw [neg_comp, B.add_comp, B.comp_add (B.comp (B.inl _ _) _),
        B.comp_add (B.comp (B.inr _ _) _), B.add_comp]
      rw [← B.comp_assoc (B.inl _ _), ← B.comp_assoc (B.neg (Z.d (m1 + 1))),
        B.comp_assoc (B.fst _ _) (B.inl _ _), B.fst_inl, B.id_comp,
        ← B.comp_assoc (B.inl _ _), ← B.comp_assoc (B.neg (Z.d (m1 + 1))),
        B.comp_assoc (B.fst _ _) (B.inr _ _), B.fst_inr, B.zero_comp, B.comp_zero, B.comp_zero,
        add_zero]
      rw [← B.comp_assoc (B.inr _ _), B.add_comp,
        ← B.comp_assoc (s.f (m1 + 1)), B.comp_assoc (B.fst _ _) (B.inl _ _), B.fst_inl, B.id_comp,
        ← B.comp_assoc (Y.d m1), B.comp_assoc (B.snd _ _) (B.inl _ _), B.snd_inl, B.zero_comp,
        B.comp_zero, add_zero]
      rw [← B.comp_assoc (B.inr _ _), B.add_comp,
        ← B.comp_assoc (s.f (m1 + 1)), B.comp_assoc (B.fst _ _) (B.inr _ _), B.fst_inr,
        B.zero_comp, B.comp_zero, B.zero_add,
        ← B.comp_assoc (Y.d m1), B.comp_assoc (B.snd _ _) (B.inr _ _), B.snd_inr, B.id_comp]
      rw [← B.comp_add (B.inr _ _), neg_add, neg_comp, comp_neg, neg_neg,
        ← B.comp_assoc (B.inl _ _), ← B.comp_assoc (B.inr _ _), g.comm (m1 + 1),
        comp_neg (B := B) (Y.d m1) (h m1), hn, B.add_assoc,
        B.add_comm (B.comp (h (m1 + 1)) (X.d (m1 + 1))) (B.neg (B.comp (Y.d m1) (h m1))),
        ← B.add_assoc (B.comp (Y.d m1) (h m1)), add_right_neg, B.zero_add,
        neg_comp (B := B) (h (m1 + 1)), comp_neg]
    exact hgen (n - 1) (n + 1 - 1) (by omega) (by omega) (by omega)
  refine ⟨⟨gMap, hgComm⟩, chainMap_ext fun n => ?_⟩
  have hgen : ∀ (m : Int) (hm : m + 1 = n),
      B.comp (B.comp (cast (congrArg (fun k => B.Hom (Z.obj k) (Z.obj n)) hm.symm) (B.id (Z.obj n)))
        (B.fst (Z.obj (m + 1)) (Y.obj m)))
        (B.add
          (B.comp (B.inl (Z.obj (m + 1)) (Y.obj m))
            (cast (congrArg (fun k => B.Hom (X.obj n) (Z.obj k)) hm.symm) (g.f n)))
          (B.comp (B.inr (Z.obj (m + 1)) (Y.obj m))
            (B.neg (cast (congrArg (fun k => B.Hom (X.obj k) (Y.obj m)) hm) (h m))))) =
      g.f n := by
    intro m hm
    subst hm
    dsimp only [cast]
    rw [B.id_comp, B.comp_add, B.comp_assoc (B.fst _ _) (B.inl _ _), B.fst_inl, B.id_comp,
      B.comp_assoc (B.fst _ _) (B.inr _ _), B.fst_inr, B.zero_comp, add_zero]
  exact hgen (n - 1) (by omega)

/-- For `X ∈ ^⊥ N` and `s : Z → X` in `W_N`, `s` has a unique section `t : X → Z` up to homotopy. -/
private theorem leftOrth_section_unique {B : AddCat} {N : ThickSubcat B} {X Z : BComplex B}
    (hX : LeftOrth N X) {s : ChainMap Z X} (hs : InW N s) :
    (∃ t : ChainMap X Z, ChainHomotopy (ChainMap.comp s t) (ChainMap.id X)) ∧
    (∀ t₁ t₂ : ChainMap X Z,
      ChainHomotopy (ChainMap.comp s t₁) (ChainMap.id X) →
      ChainHomotopy (ChainMap.comp s t₂) (ChainMap.id X) →
      ChainHomotopy t₁ t₂) := by
  constructor
  · exact section_of_coneInr_zero s (hX (mappingCone s) hs (coneInr s))
  · intro t₁ t₂ ht₁ ht₂
    apply htpy_sub_zero
    have hsub : ChainMap.comp s (chainMapAdd t₁ (chainMapNeg t₂)) =
        chainMapAdd (ChainMap.comp s t₁) (chainMapNeg (ChainMap.comp s t₂)) :=
      chainMap_ext fun n => by
        dsimp [ChainMap.comp, chainMapAdd, chainMapNeg]
        rw [B.comp_add, comp_neg]
    have h0 : ChainHomotopy (ChainMap.comp s (chainMapAdd t₁ (chainMapNeg t₂))) (ChainMap.zero X X) := by
      rw [hsub]
      exact htpy_zero_of_eq (htpy_trans ht₁ (htpy_symm ht₂))
    rcases dual_cone_zero_lift s (chainMapAdd t₁ (chainMapNeg t₂)) h0 with ⟨gtilde, hgt⟩
    have hg0 : ChainHomotopy gtilde (ChainMap.zero X (unshiftComplex (mappingCone s))) :=
      hX (unshiftComplex (mappingCone s)) (N.mem_unshift hs) gtilde
    rw [← hgt]
    have h1 := htpy_comp_left (unshiftConeProj s) hg0
    rw [chainMap_comp_zero] at h1
    exact h1

/-- Part 2(b): If `X ∈ ^⊥ N`, `locRoof N` is bijective on `KbHom X Y → VerdierHom N X Y`. -/
private theorem part2_leftOrth {B : AddCat} (N : ThickSubcat B) (X Y : BComplex B)
    (hId : InW N (ChainMap.id X)) (hX : LeftOrth N X) :
    (∀ f g : ChainMap X Y, locRoof N hId f = locRoof N hId g → ChainHomotopy f g) ∧
    (∀ q : VerdierHom N X Y, ∃ f : ChainMap X Y, locRoof N hId f = q) := by
  constructor
  · intro f g hEq
    let P : VerdierHom N X Y → Prop :=
      Quot.lift
        (fun r => ∃ t : ChainMap X r.Z,
          ChainHomotopy (ChainMap.comp r.s t) (ChainMap.id X) ∧
          ChainHomotopy (ChainMap.comp r.f t) f)
        (fun r₁ r₂ ⟨W, u, v, hsuW, hsu, hfu⟩ => by
          apply propext
          rcases (leftOrth_section_unique hX hsuW).1 with ⟨w, hw⟩
          have ht1 : ChainHomotopy (ChainMap.comp r₁.s (ChainMap.comp u w)) (ChainMap.id X) := by
            rw [chainMap_comp_assoc]; exact hw
          have ht2 : ChainHomotopy (ChainMap.comp r₂.s (ChainMap.comp v w)) (ChainMap.id X) := by
            rw [chainMap_comp_assoc]
            exact htpy_trans (htpy_comp_right w (htpy_symm hsu)) hw
          constructor
          · rintro ⟨t₁, hst₁, hft₁⟩
            have htu : ChainHomotopy t₁ (ChainMap.comp u w) :=
              (leftOrth_section_unique hX r₁.hs).2 t₁ (ChainMap.comp u w) hst₁ ht1
            refine ⟨ChainMap.comp v w, ht2, ?_⟩
            rw [chainMap_comp_assoc]
            exact htpy_trans (htpy_comp_right w (htpy_symm hfu))
              (htpy_trans (by rw [← chainMap_comp_assoc]; exact htpy_comp_left r₁.f (htpy_symm htu)) hft₁)
          · rintro ⟨t₂, hst₂, hft₂⟩
            have htv : ChainHomotopy t₂ (ChainMap.comp v w) :=
              (leftOrth_section_unique hX r₂.hs).2 t₂ (ChainMap.comp v w) hst₂ ht2
            refine ⟨ChainMap.comp u w, ht1, ?_⟩
            rw [chainMap_comp_assoc]
            exact htpy_trans (htpy_comp_right w hfu)
              (htpy_trans (by rw [← chainMap_comp_assoc]; exact htpy_comp_left r₂.f (htpy_symm htv)) hft₂))
    have hPf : P (locRoof N hId f) :=
      ⟨ChainMap.id X, by rw [chainMap_id_comp]; exact htpy_refl _,
        by rw [chainMap_comp_id]; exact htpy_refl _⟩
    have hPg : P (locRoof N hId g) := hEq ▸ hPf
    rcases hPg with ⟨t, hst, hgt⟩
    rw [chainMap_id_comp] at hst
    exact htpy_trans (htpy_symm hgt) (htpy_trans (htpy_comp_left g hst) (by rw [chainMap_comp_id]; exact htpy_refl g))
  · intro q
    induction q using Quot.ind with
    | _ r =>
      rcases (leftOrth_section_unique hX r.hs).1 with ⟨t, hst⟩
      refine ⟨ChainMap.comp r.f t, ?_⟩
      apply Quot.sound
      refine ⟨X, ChainMap.id X, t, ?_, ?_, ?_⟩
      · rw [chainMap_id_comp]; exact hId
      · rw [chainMap_id_comp]; exact htpy_symm hst
      · rw [chainMap_comp_id]; exact htpy_refl _



/-! ## Section 2c: Octahedral Closure of `W_N`, Homotopy Pullbacks, and Bousfield Resolution -/

/-- `kbMk f = kbMk g ↔ ChainHomotopy f g`. -/
private theorem kbMk_eq_iff {B : AddCat} {X Y : BComplex B} {f g : ChainMap X Y} :
    kbMk f = kbMk g ↔ ChainHomotopy f g := by
  constructor
  · intro hEq
    let P : KbHom X Y → Prop :=
      Quot.lift (fun k => ChainHomotopy f k) (fun k₁ k₂ h12 =>
        propext ⟨fun h => htpy_trans h h12, fun h => htpy_trans h (htpy_symm h12)⟩)
    have hPf : P (kbMk f) := htpy_refl f
    have hPg : P (kbMk g) := hEq ▸ hPf
    exact hPg
  · intro h
    exact Quot.sound h

/-- If `f ≃ g`, then `f - g ≃ 0`. -/
private theorem htpy_sub_of_htpy {B : AddCat} {X Y : BComplex B} {f g : ChainMap X Y}
    (h : ChainHomotopy f g) :
    ChainHomotopy (chainMapAdd f (chainMapNeg g)) (ChainMap.zero X Y) := by
  rcases h with ⟨k, hk⟩
  refine ⟨k, fun n => ?_⟩
  dsimp only [chainMapAdd, chainMapNeg, ChainMap.zero]
  rw [hk n, B.zero_add, B.add_comm (g.f (n + 1)), B.add_assoc, add_right_neg, add_zero]

/-- Biproduct universal property (extensionality on morphisms out of `X ⊕ Y`). -/
private theorem biprod_ext_out {B : AddCat} {X Y Z : B.Obj} {f g : B.Hom (B.biprod X Y) Z}
    (h1 : B.comp f (B.inl X Y) = B.comp g (B.inl X Y))
    (h2 : B.comp f (B.inr X Y) = B.comp g (B.inr X Y)) : f = g := by
  rw [← B.comp_id f, ← B.comp_id g, ← B.biprod_id X Y, B.comp_add, B.comp_add,
    B.comp_assoc f (B.inl X Y), B.comp_assoc g (B.inl X Y), h1,
    B.comp_assoc f (B.inr X Y), B.comp_assoc g (B.inr X Y), h2]

/-- Biproduct universal property (extensionality on morphisms into `X ⊕ Y`). -/
private theorem biprod_ext_in {B : AddCat} {X Y Z : B.Obj} {f g : B.Hom Z (B.biprod X Y)}
    (h1 : B.comp (B.fst X Y) f = B.comp (B.fst X Y) g)
    (h2 : B.comp (B.snd X Y) f = B.comp (B.snd X Y) g) : f = g := by
  rw [← B.id_comp f, ← B.id_comp g, ← B.biprod_id X Y, B.add_comp, B.add_comp,
    ← B.comp_assoc (B.inl X Y), ← B.comp_assoc (B.inl X Y), h1,
    ← B.comp_assoc (B.inr X Y), ← B.comp_assoc (B.inr X Y), h2]

private theorem addcat_comp_assoc_symm (B : AddCat) {W X Y Z : B.Obj}
    (h : B.Hom Y Z) (g : B.Hom X Y) (f : B.Hom W X) :
    B.comp (B.comp h g) f = B.comp h (B.comp g f) := (B.comp_assoc h g f).symm

private theorem fst_inl_comp (B : AddCat) {W X Y : B.Obj} (f : B.Hom W X) :
    B.comp (B.fst X Y) (B.comp (B.inl X Y) f) = f := by
  rw [B.comp_assoc, B.fst_inl, B.id_comp]

private theorem fst_inr_comp (B : AddCat) {W X Y : B.Obj} (f : B.Hom W Y) :
    B.comp (B.fst X Y) (B.comp (B.inr X Y) f) = B.zero W X := by
  rw [B.comp_assoc, B.fst_inr, B.zero_comp]

private theorem snd_inl_comp (B : AddCat) {W X Y : B.Obj} (f : B.Hom W X) :
    B.comp (B.snd X Y) (B.comp (B.inl X Y) f) = B.zero W Y := by
  rw [B.comp_assoc, B.snd_inl, B.zero_comp]

private theorem snd_inr_comp (B : AddCat) {W X Y : B.Obj} (f : B.Hom W Y) :
    B.comp (B.snd X Y) (B.comp (B.inr X Y) f) = f := by
  rw [B.comp_assoc, B.snd_inr, B.id_comp]

/-- `unshiftComplex (shiftComplex C)` is isomorphic (hence homotopy equivalent) to `C`. -/
private theorem unshift_shift_htpy {B : AddCat} (C : BComplex B) :
    ∃ e : ChainMap (unshiftComplex (shiftComplex C)) C, IsHomotopyEquiv e := by
  let fwd : ChainMap (unshiftComplex (shiftComplex C)) C :=
    { f := fun n => cast (congrArg (fun k => B.Hom (C.obj k) (C.obj n)) (by omega : n = n - 1 + 1)) (B.id (C.obj n))
      comm := fun n => by
        have hgen : ∀ (m1 m2 : Int) (h1 : n = m1 + 1) (h2 : n + 1 = m2 + 1) (h12 : m1 + 1 = m2),
            B.comp (C.d n) (cast (congrArg (fun k => B.Hom (C.obj k) (C.obj n)) h1) (B.id (C.obj n))) =
            B.comp (cast (congrArg (fun k => B.Hom (C.obj k) (C.obj (n + 1))) h2) (B.id (C.obj (n + 1))))
              (B.neg (cast (congrArg (fun k => B.Hom (C.obj (m1 + 1)) (C.obj (k + 1))) h12)
                (B.neg (C.d (m1 + 1))))) := by
          intro m1 m2 h1 h2 h12
          subst h1; subst h12
          dsimp only [cast]
          rw [B.comp_id, B.id_comp, neg_neg]
        exact hgen (n - 1) (n + 1 - 1) (by omega) (by omega) (by omega) }
  let bwd : ChainMap C (unshiftComplex (shiftComplex C)) :=
    { f := fun n => cast (congrArg (fun k => B.Hom (C.obj n) (C.obj k)) (by omega : n = n - 1 + 1)) (B.id (C.obj n))
      comm := fun n => by
        have hgen : ∀ (m1 m2 : Int) (h1 : n = m1 + 1) (h2 : n + 1 = m2 + 1) (h12 : m1 + 1 = m2),
            B.comp (B.neg (cast (congrArg (fun k => B.Hom (C.obj (m1 + 1)) (C.obj (k + 1))) h12)
                (B.neg (C.d (m1 + 1)))))
              (cast (congrArg (fun k => B.Hom (C.obj n) (C.obj k)) h1) (B.id (C.obj n))) =
            B.comp (cast (congrArg (fun k => B.Hom (C.obj (n + 1)) (C.obj k)) h2) (B.id (C.obj (n + 1))))
              (C.d n) := by
          intro m1 m2 h1 h2 h12
          subst h1; subst h12
          dsimp only [cast]
          rw [neg_neg, B.comp_id, B.id_comp]
        exact hgen (n - 1) (n + 1 - 1) (by omega) (by omega) (by omega) }
  refine ⟨fwd, bwd, ?_, ?_⟩
  · have h1 : ChainMap.comp bwd fwd = ChainMap.id (unshiftComplex (shiftComplex C)) :=
      chainMap_ext fun n => by
        have hgen : ∀ (m : Int) (hm : n = m + 1),
            B.comp (cast (congrArg (fun k => B.Hom (C.obj n) (C.obj k)) hm) (B.id (C.obj n)))
              (cast (congrArg (fun k => B.Hom (C.obj k) (C.obj n)) hm) (B.id (C.obj n))) =
            B.id (C.obj (m + 1)) := by
          intro m hm; subst hm; dsimp only [cast]; exact B.id_comp _
        exact hgen (n - 1) (by omega)
    rw [h1]; exact htpy_refl _
  · have h2 : ChainMap.comp fwd bwd = ChainMap.id C :=
      chainMap_ext fun n => by
        have hgen : ∀ (m : Int) (hm : n = m + 1),
            B.comp (cast (congrArg (fun k => B.Hom (C.obj k) (C.obj n)) hm) (B.id (C.obj n)))
              (cast (congrArg (fun k => B.Hom (C.obj n) (C.obj k)) hm) (B.id (C.obj n))) =
            B.id (C.obj n) := by
          intro m hm; subst hm; dsimp only [cast]; exact B.id_comp _
        exact hgen (n - 1) (by omega)
    rw [h2]; exact htpy_refl _

/-- Octahedral connecting map `Cone(g) → Cone(f)[1]`. -/
private def inW_comp_mu {B : AddCat} {X Y Z : BComplex B}
    (g : ChainMap Y Z) (f : ChainMap X Y) :
    ChainMap (mappingCone g) (shiftComplex (mappingCone f)) where
  f := fun n => B.comp (B.inr (X.obj (n + 1 + 1)) (Y.obj (n + 1)))
    (B.fst (Y.obj (n + 1)) (Z.obj n))
  comm := fun n => by
    dsimp only [shiftComplex, mappingCone]
    apply biprod_ext_in <;> apply biprod_ext_out <;>
      simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, B.fst_inr,
        fst_inl_comp, fst_inr_comp, snd_inr_comp, B.comp_id, B.zero_comp, B.comp_zero,
        B.zero_add, add_zero, neg_comp, comp_neg, neg_zero]

/-- Forward homotopy equivalence `Cone(g ∘ f)[1] → Cone(μ)`. -/
private def inW_comp_Phi {B : AddCat} {X Y Z : BComplex B}
    (g : ChainMap Y Z) (f : ChainMap X Y) :
    ChainMap (shiftComplex (mappingCone (ChainMap.comp g f))) (mappingCone (inW_comp_mu g f)) where
  f := fun n =>
    B.add
      (B.comp (B.inl (B.biprod (Y.obj (n + 1 + 1)) (Z.obj (n + 1)))
        (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1))))
        (B.add
          (B.comp (B.inl (Y.obj (n + 1 + 1)) (Z.obj (n + 1)))
            (B.comp (f.f (n + 1 + 1)) (B.fst (X.obj (n + 1 + 1)) (Z.obj (n + 1)))))
          (B.comp (B.inr (Y.obj (n + 1 + 1)) (Z.obj (n + 1)))
            (B.snd (X.obj (n + 1 + 1)) (Z.obj (n + 1))))))
      (B.comp (B.inr (B.biprod (Y.obj (n + 1 + 1)) (Z.obj (n + 1)))
        (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1))))
        (B.comp (B.inl (X.obj (n + 1 + 1)) (Y.obj (n + 1)))
          (B.fst (X.obj (n + 1 + 1)) (Z.obj (n + 1)))))
  comm := fun n => by
    dsimp only [mappingCone, shiftComplex, inW_comp_mu, ChainMap.comp]
    apply biprod_ext_in <;> apply biprod_ext_in <;> apply biprod_ext_out <;>
      simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, B.fst_inr,
        fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp, B.snd_inl, B.snd_inr,
        B.comp_id, B.zero_comp, B.comp_zero, B.zero_add, add_zero, neg_comp, comp_neg,
        neg_neg, neg_zero, add_right_neg]
    · exact f.comm (n + 1 + 1)

/-- Backward homotopy equivalence `Cone(μ) → Cone(g ∘ f)[1]`. -/
private def inW_comp_Psi {B : AddCat} {X Y Z : BComplex B}
    (g : ChainMap Y Z) (f : ChainMap X Y) :
    ChainMap (mappingCone (inW_comp_mu g f)) (shiftComplex (mappingCone (ChainMap.comp g f))) where
  f := fun n =>
    B.add
      (B.comp (B.inl (X.obj (n + 1 + 1)) (Z.obj (n + 1)))
        (B.comp (B.fst (X.obj (n + 1 + 1)) (Y.obj (n + 1)))
          (B.snd (B.biprod (Y.obj (n + 1 + 1)) (Z.obj (n + 1)))
            (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1))))))
      (B.comp (B.inr (X.obj (n + 1 + 1)) (Z.obj (n + 1)))
        (B.add
          (B.comp (B.snd (Y.obj (n + 1 + 1)) (Z.obj (n + 1)))
            (B.fst (B.biprod (Y.obj (n + 1 + 1)) (Z.obj (n + 1)))
              (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1)))))
          (B.comp (g.f (n + 1))
            (B.comp (B.snd (X.obj (n + 1 + 1)) (Y.obj (n + 1)))
              (B.snd (B.biprod (Y.obj (n + 1 + 1)) (Z.obj (n + 1)))
                (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1))))))))
  comm := fun n => by
    dsimp only [mappingCone, shiftComplex, inW_comp_mu, ChainMap.comp]
    apply biprod_ext_in <;> apply biprod_ext_out <;> apply biprod_ext_out <;>
      simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, B.fst_inr,
        fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp, B.snd_inl, B.snd_inr,
        B.comp_id, B.zero_comp, B.comp_zero, B.zero_add, add_zero, neg_comp, comp_neg,
        neg_neg, neg_zero, B.add_left_neg, neg_add]
    · rw [g.comm (n + 1)]

/-- Composition closure of `W_N`: if `InW N g` and `InW N f`, then `InW N (g ∘ f)`. -/
private theorem inW_comp {B : AddCat} {N : ThickSubcat B} {X Y Z : BComplex B}
    {g : ChainMap Y Z} {f : ChainMap X Y} (hg : InW N g) (hf : InW N f) :
    InW N (ChainMap.comp g f) := by
  let μ := inW_comp_mu g f
  let Φ := inW_comp_Phi g f
  let Ψ := inW_comp_Psi g f
  have hΨΦ : ChainMap.comp Ψ Φ = ChainMap.id (shiftComplex (mappingCone (ChainMap.comp g f))) :=
    chainMap_ext fun n => by
      dsimp only [ChainMap.comp, ChainMap.id, Ψ, Φ, inW_comp_Psi, inW_comp_Phi, shiftComplex, mappingCone]
      apply biprod_ext_in <;> apply biprod_ext_out <;>
        simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, B.fst_inr,
          fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp, B.snd_inl, B.snd_inr,
          B.comp_id, B.comp_zero, B.zero_add, add_zero]
  let h : ∀ n : Int, B.Hom ((mappingCone μ).obj (n + 1)) ((mappingCone μ).obj n) := fun n =>
    B.comp (B.inl (B.biprod (Y.obj (n + 1 + 1)) (Z.obj (n + 1)))
      (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1))))
      (B.comp (B.inl (Y.obj (n + 1 + 1)) (Z.obj (n + 1)))
        (B.comp (B.snd (X.obj (n + 1 + 1 + 1)) (Y.obj (n + 1 + 1)))
          (B.snd (B.biprod (Y.obj (n + 1 + 1 + 1)) (Z.obj (n + 1 + 1)))
            (B.biprod (X.obj (n + 1 + 1 + 1)) (Y.obj (n + 1 + 1))))))
  have hΦΨ : ChainHomotopy (ChainMap.id (mappingCone μ)) (ChainMap.comp Φ Ψ) := by
    refine ⟨h, fun n => ?_⟩
    dsimp only [ChainMap.id, ChainMap.comp, Φ, Ψ, h, inW_comp_Phi, inW_comp_Psi, mappingCone,
      shiftComplex, μ, inW_comp_mu]
    apply biprod_ext_in <;> apply biprod_ext_in <;> apply biprod_ext_out <;> apply biprod_ext_out <;>
      simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, B.fst_inr,
        fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp, B.snd_inl,
        B.comp_id, B.zero_comp, B.comp_zero, B.zero_add, add_zero, neg_comp, comp_neg, neg_neg, neg_zero, neg_add, add_right_neg]
  have hConeMu : N.mem (mappingCone μ) := N.mem_cone μ hg (N.mem_shift hf)
  have hShift : N.mem (shiftComplex (mappingCone (ChainMap.comp g f))) :=
    N.mem_htpy Ψ ⟨Φ, htpy_symm hΦΨ, by rw [hΨΦ]; exact htpy_refl _⟩ hConeMu
  rcases unshift_shift_htpy (mappingCone (ChainMap.comp g f)) with ⟨e, he⟩
  exact N.mem_htpy e he (N.mem_unshift hShift)

/-- Biproduct of two bounded complexes `X ⊕ Y`. -/
private def biprodComplex {B : AddCat} (X Y : BComplex B) : BComplex B where
  obj := fun n => B.biprod (X.obj n) (Y.obj n)
  d := fun n =>
    B.add
      (B.comp (B.inl (X.obj (n + 1)) (Y.obj (n + 1))) (B.comp (X.d n) (B.fst (X.obj n) (Y.obj n))))
      (B.comp (B.inr (X.obj (n + 1)) (Y.obj (n + 1))) (B.comp (Y.d n) (B.snd (X.obj n) (Y.obj n))))
  d_sq := fun n => by
    apply biprod_ext_in <;> apply biprod_ext_out <;>
      simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, B.fst_inr, B.snd_inl, fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
        B.snd_inr, B.comp_id, B.zero_comp, B.comp_zero, B.zero_add, add_zero]
    · exact X.d_sq n
    · exact Y.d_sq n
  lo := min X.lo Y.lo
  hi := max X.hi Y.hi
  vanish_lo := fun n hn => by
    apply biprod_ext_in <;> apply biprod_ext_out <;>
      simp only [B.fst_inl, B.fst_inr, B.snd_inl, B.snd_inr, B.comp_id, B.zero_comp, B.comp_zero]
    · exact X.vanish_lo n (by omega)
    · exact Y.vanish_lo n (by omega)
  vanish_hi := fun n hn => by
    apply biprod_ext_in <;> apply biprod_ext_out <;>
      simp only [B.fst_inl, B.fst_inr, B.snd_inl, B.snd_inr, B.comp_id, B.zero_comp, B.comp_zero]
    · exact X.vanish_hi n (by omega)
    · exact Y.vanish_hi n (by omega)

/-- First projection `X ⊕ Y → X` of biproduct complexes. -/
private def biprodFst {B : AddCat} (X Y : BComplex B) : ChainMap (biprodComplex X Y) X where
  f := fun n => B.fst (X.obj n) (Y.obj n)
  comm := fun n => by
    dsimp only [biprodComplex]
    apply biprod_ext_out <;>
      simp only [addcat_comp_assoc_symm, B.comp_add, B.fst_inl, B.fst_inr, fst_inl_comp, fst_inr_comp, B.comp_id,
        B.comp_zero, add_zero]

/-- Second projection `X ⊕ Y → Y` of biproduct complexes. -/
private def biprodSnd {B : AddCat} (X Y : BComplex B) : ChainMap (biprodComplex X Y) Y where
  f := fun n => B.snd (X.obj n) (Y.obj n)
  comm := fun n => by
    dsimp only [biprodComplex]
    apply biprod_ext_out <;>
      simp only [addcat_comp_assoc_symm, B.comp_add, B.snd_inl, B.snd_inr, snd_inl_comp, snd_inr_comp, B.comp_id,
        B.comp_zero, B.zero_add]

/-- For any `u : U → V`, `u ∘ unshiftConeProj u ≃ 0`. -/
private theorem comp_unshiftConeProj_htpy_zero {B : AddCat} {U V : BComplex B} (u : ChainMap U V) :
    ChainHomotopy (ChainMap.comp u (unshiftConeProj u))
      (ChainMap.zero (unshiftComplex (mappingCone u)) V) := by
  refine ⟨fun n => cast (congrArg (fun k => B.Hom (B.biprod (U.obj (k + 1)) (V.obj k)) (V.obj n))
      (by omega : n = n + 1 - 1)) (B.neg (B.snd (U.obj (n + 1)) (V.obj n))), fun n => ?_⟩
  have hgen : ∀ (m1 m2 : Int) (h1 : n + 1 = m1 + 1) (h2 : n + 1 + 1 = m2 + 1) (h12 : m1 + 1 = m2),
      B.comp (u.f (n + 1))
        (B.comp (cast (congrArg (fun k => B.Hom (U.obj k) (U.obj (n + 1))) h1) (B.id (U.obj (n + 1))))
          (B.fst (U.obj (m1 + 1)) (V.obj m1))) =
      B.add (B.zero _ _)
        (B.add
          (B.comp (V.d n)
            (cast (congrArg (fun k => B.Hom (B.biprod (U.obj (k + 1)) (V.obj k)) (V.obj n))
              (by omega : n = m1)) (B.neg (B.snd (U.obj (n + 1)) (V.obj n)))))
          (B.comp
            (cast (congrArg (fun k => B.Hom (B.biprod (U.obj (k + 1)) (V.obj k)) (V.obj (n + 1)))
              (by omega : n + 1 = m2)) (B.neg (B.snd (U.obj (n + 1 + 1)) (V.obj (n + 1)))))
            (B.neg (cast (congrArg (fun k => B.Hom (B.biprod (U.obj (m1 + 1)) (V.obj m1))
              (B.biprod (U.obj (k + 1)) (V.obj k))) h12) ((mappingCone u).d m1))))) := by
    intro m1 m2 h1 h2 h12
    have hm1 : m1 = n := by omega
    subst hm1; subst h12
    dsimp only [cast, mappingCone]
    apply biprod_ext_out <;>
      simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, B.fst_inr, B.snd_inl,
        snd_inl_comp, snd_inr_comp,
        B.snd_inr, B.id_comp, B.comp_id, B.comp_zero, B.zero_add, add_zero,
        neg_comp, comp_neg, neg_neg, neg_zero, B.add_left_neg, neg_add]
  dsimp only [ChainMap.comp, ChainMap.zero, unshiftConeProj, unshiftComplex]
  exact hgen (n + 1 - 1) (n + 1 + 1 - 1) (by omega) (by omega) (by omega)

/-- Difference map `(k, -s) : X ⊕ Y → Y'` for homotopy pullback. -/
private def pb_u {B : AddCat} {X Y Y' : BComplex B} (k : ChainMap X Y') (s : ChainMap Y Y') :
    ChainMap (biprodComplex X Y) Y' where
  f := fun n => B.add (B.comp (k.f n) (B.fst (X.obj n) (Y.obj n)))
    (B.neg (B.comp (s.f n) (B.snd (X.obj n) (Y.obj n))))
  comm := fun n => by
    dsimp only [biprodComplex]
    apply biprod_ext_out <;>
      simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, B.fst_inr, B.snd_inl,
        fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
        B.snd_inr, B.comp_id, B.comp_zero, B.zero_add,
        add_zero, neg_comp, comp_neg, neg_zero]
    · exact k.comm n
    · rw [s.comm n]

private def pb_cZ {B : AddCat} {X Y Y' : BComplex B} (k : ChainMap X Y') (s : ChainMap Y Y') (n : Int) :
    B.Hom (B.biprod (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n))
      ((unshiftComplex (mappingCone (pb_u k s))).obj (n + 1)) :=
  cast (congrArg (fun m => B.Hom (B.biprod (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n))
    ((mappingCone (pb_u k s)).obj m)) (by omega : n = n + 1 - 1))
    (B.id (B.biprod (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n)))

private def pb_cZinv {B : AddCat} {X Y Y' : BComplex B} (k : ChainMap X Y') (s : ChainMap Y Y') (n : Int) :
    B.Hom ((unshiftComplex (mappingCone (pb_u k s))).obj (n + 1))
      (B.biprod (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n)) :=
  cast (congrArg (fun m => B.Hom ((mappingCone (pb_u k s)).obj m)
    (B.biprod (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n))) (by omega : n = n + 1 - 1))
    (B.id (B.biprod (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n)))

private def pb_phi {B : AddCat} {X Y Y' : BComplex B} (k : ChainMap X Y') (s : ChainMap Y Y') :
    ChainMap (mappingCone s)
      (mappingCone (ChainMap.comp (biprodFst X Y) (unshiftConeProj (pb_u k s)))) where
  f := fun n =>
    B.comp (B.inl ((unshiftComplex (mappingCone (pb_u k s))).obj (n + 1)) (X.obj n))
      (B.comp (pb_cZ k s n)
        (B.add
          (B.comp (B.inl (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n))
            (B.comp (B.inr (X.obj (n + 1)) (Y.obj (n + 1))) (B.fst (Y.obj (n + 1)) (Y'.obj n))))
          (B.comp (B.inr (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n))
            (B.neg (B.snd (Y.obj (n + 1)) (Y'.obj n))))))
  comm := fun n => by
    let u := pb_u k s
    have hgen : ∀ (m1 m2 : Int) (h1 : n = m1) (h2 : n + 1 = m2) (h12 : m1 + 1 = m2),
        B.comp
          (B.add
            (B.comp (B.inl ((mappingCone u).obj m2) (X.obj (n + 1)))
              (B.comp (B.neg (B.neg (cast (congrArg (fun m => B.Hom ((mappingCone u).obj m1) ((mappingCone u).obj m)) h12) ((mappingCone u).d m1))))
                (B.fst ((mappingCone u).obj m1) (X.obj n))))
            (B.comp (B.inr ((mappingCone u).obj m2) (X.obj (n + 1)))
              (B.add
                (B.comp (B.comp (B.fst (X.obj (n + 1)) (Y.obj (n + 1)))
                  (B.comp (cast (congrArg (fun m => B.Hom (B.biprod (X.obj m) (Y.obj m)) (B.biprod (X.obj (n + 1)) (Y.obj (n + 1)))) (by omega : n + 1 = m1 + 1)) (B.id _))
                    (B.fst (B.biprod (X.obj (m1 + 1)) (Y.obj (m1 + 1))) (Y'.obj m1))))
                  (B.fst ((mappingCone u).obj m1) (X.obj n)))
                (B.comp (X.d n) (B.snd ((mappingCone u).obj m1) (X.obj n))))))
          (B.comp (B.inl ((mappingCone u).obj m1) (X.obj n))
            (B.comp (cast (congrArg (fun m => B.Hom (B.biprod (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n)) ((mappingCone u).obj m)) h1) (B.id _))
              (B.add
                (B.comp (B.inl (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n))
                  (B.comp (B.inr (X.obj (n + 1)) (Y.obj (n + 1))) (B.fst (Y.obj (n + 1)) (Y'.obj n))))
                (B.comp (B.inr (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n))
                  (B.neg (B.snd (Y.obj (n + 1)) (Y'.obj n))))))) =
        B.comp
          (B.comp (B.inl ((mappingCone u).obj m2) (X.obj (n + 1)))
            (B.comp (cast (congrArg (fun m => B.Hom (B.biprod (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1))) (Y'.obj (n + 1))) ((mappingCone u).obj m)) h2) (B.id _))
              (B.add
                (B.comp (B.inl (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1))) (Y'.obj (n + 1)))
                  (B.comp (B.inr (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1))) (B.fst (Y.obj (n + 1 + 1)) (Y'.obj (n + 1)))))
                (B.comp (B.inr (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1))) (Y'.obj (n + 1)))
                  (B.neg (B.snd (Y.obj (n + 1 + 1)) (Y'.obj (n + 1))))))))
          ((mappingCone s).d n) := by
      intro m1 m2 h1 h2 h12
      subst h1; subst h2
      dsimp only [cast, mappingCone, biprodComplex, u, pb_u]
      apply biprod_ext_in
      · apply biprod_ext_in
        · apply biprod_ext_in <;> apply biprod_ext_out <;>
            simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, B.fst_inr,
              fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
              B.id_comp, B.comp_id, B.zero_comp, B.comp_zero, B.zero_add,
              add_zero, neg_comp, comp_neg, neg_neg, neg_zero]
        · apply biprod_ext_out <;>
            simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, B.fst_inr,
              fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
              B.snd_inl, B.snd_inr, B.id_comp, B.comp_id, B.comp_zero, B.zero_add,
              add_zero, neg_comp, comp_neg, neg_neg, neg_zero]
      · apply biprod_ext_out <;>
          simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, 
            fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
            B.id_comp, B.zero_comp, B.comp_zero, B.zero_add,
            add_zero, neg_comp, comp_neg, neg_neg, neg_zero]
    dsimp only [mappingCone, unshiftComplex, ChainMap.comp, biprodFst, unshiftConeProj, pb_cZ]
    exact hgen (n + 1 - 1) (n + 1 + 1 - 1) (by omega) (by omega) (by omega)

private def pb_psi {B : AddCat} {X Y Y' : BComplex B} (k : ChainMap X Y') (s : ChainMap Y Y') :
    ChainMap (mappingCone (ChainMap.comp (biprodFst X Y) (unshiftConeProj (pb_u k s))))
      (mappingCone s) where
  f := fun n =>
    B.add
      (B.comp (B.inl (Y.obj (n + 1)) (Y'.obj n))
        (B.comp (B.snd (X.obj (n + 1)) (Y.obj (n + 1)))
          (B.comp (B.fst (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n))
            (B.comp (pb_cZinv k s n) (B.fst ((unshiftComplex (mappingCone (pb_u k s))).obj (n + 1)) (X.obj n))))))
      (B.comp (B.inr (Y.obj (n + 1)) (Y'.obj n))
        (B.add
          (B.neg (B.comp (B.snd (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n))
            (B.comp (pb_cZinv k s n) (B.fst ((unshiftComplex (mappingCone (pb_u k s))).obj (n + 1)) (X.obj n)))))
          (B.comp (k.f n) (B.snd ((unshiftComplex (mappingCone (pb_u k s))).obj (n + 1)) (X.obj n)))))
  comm := fun n => by
    let u := pb_u k s
    have hgen : ∀ (m1 m2 : Int) (h1 : n = m1) (h2 : n + 1 = m2) (h12 : m1 + 1 = m2),
        B.comp ((mappingCone s).d n)
          (B.add
            (B.comp (B.inl (Y.obj (n + 1)) (Y'.obj n))
              (B.comp (B.snd (X.obj (n + 1)) (Y.obj (n + 1)))
                (B.comp (B.fst (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n))
                  (B.comp (cast (congrArg (fun m => B.Hom ((mappingCone u).obj m) (B.biprod (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n))) h1) (B.id _))
                    (B.fst ((mappingCone u).obj m1) (X.obj n))))))
            (B.comp (B.inr (Y.obj (n + 1)) (Y'.obj n))
              (B.add
                (B.neg (B.comp (B.snd (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n))
                  (B.comp (cast (congrArg (fun m => B.Hom ((mappingCone u).obj m) (B.biprod (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n))) h1) (B.id _))
                    (B.fst ((mappingCone u).obj m1) (X.obj n)))))
                (B.comp (k.f n) (B.snd ((mappingCone u).obj m1) (X.obj n)))))) =
        B.comp
          (B.add
            (B.comp (B.inl (Y.obj (n + 1 + 1)) (Y'.obj (n + 1)))
              (B.comp (B.snd (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1)))
                (B.comp (B.fst (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1))) (Y'.obj (n + 1)))
                  (B.comp (cast (congrArg (fun m => B.Hom ((mappingCone u).obj m) (B.biprod (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1))) (Y'.obj (n + 1)))) h2) (B.id _))
                    (B.fst ((mappingCone u).obj m2) (X.obj (n + 1)))))))
            (B.comp (B.inr (Y.obj (n + 1 + 1)) (Y'.obj (n + 1)))
              (B.add
                (B.neg (B.comp (B.snd (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1))) (Y'.obj (n + 1)))
                  (B.comp (cast (congrArg (fun m => B.Hom ((mappingCone u).obj m) (B.biprod (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1))) (Y'.obj (n + 1)))) h2) (B.id _))
                    (B.fst ((mappingCone u).obj m2) (X.obj (n + 1))))))
                (B.comp (k.f (n + 1)) (B.snd ((mappingCone u).obj m2) (X.obj (n + 1)))))))
          (B.add
            (B.comp (B.inl ((mappingCone u).obj m2) (X.obj (n + 1)))
              (B.comp (B.neg (B.neg (cast (congrArg (fun m => B.Hom ((mappingCone u).obj m1) ((mappingCone u).obj m)) h12) ((mappingCone u).d m1))))
                (B.fst ((mappingCone u).obj m1) (X.obj n))))
            (B.comp (B.inr ((mappingCone u).obj m2) (X.obj (n + 1)))
              (B.add
                (B.comp (B.comp (B.fst (X.obj (n + 1)) (Y.obj (n + 1)))
                  (B.comp (cast (congrArg (fun m => B.Hom (B.biprod (X.obj m) (Y.obj m)) (B.biprod (X.obj (n + 1)) (Y.obj (n + 1)))) (by omega : n + 1 = m1 + 1)) (B.id _))
                    (B.fst (B.biprod (X.obj (m1 + 1)) (Y.obj (m1 + 1))) (Y'.obj m1))))
                  (B.fst ((mappingCone u).obj m1) (X.obj n)))
                (B.comp (X.d n) (B.snd ((mappingCone u).obj m1) (X.obj n)))))) := by
      intro m1 m2 h1 h2 h12
      subst h1; subst h2
      dsimp only [cast, mappingCone, biprodComplex, u, pb_u]
      apply biprod_ext_in
      · apply biprod_ext_out
        · apply biprod_ext_out
          · apply biprod_ext_out <;>
              simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, 
                fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
                B.snd_inl, B.snd_inr, B.id_comp, B.comp_id, B.comp_zero, B.zero_add,
                add_zero, neg_comp, comp_neg, neg_neg, neg_zero]
          · simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, B.fst_inr,
              fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
              B.id_comp, B.comp_id, B.comp_zero, B.zero_add,
              add_zero, neg_comp, comp_neg, neg_neg, neg_zero]
        · simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inr,
            fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
            B.id_comp, B.comp_zero, B.zero_add,
            add_zero, neg_comp, comp_neg, neg_neg, neg_zero]
      · apply biprod_ext_out
        · apply biprod_ext_out
          · apply biprod_ext_out <;>
              simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, B.fst_inr,
                fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
                B.snd_inl, B.snd_inr, B.id_comp, B.comp_id, B.comp_zero, B.zero_add,
                add_zero, neg_comp, comp_neg, neg_neg, neg_zero, B.add_left_neg]
          · simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, B.fst_inr,
              fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
              B.snd_inl, B.snd_inr, B.id_comp, B.comp_id, B.comp_zero, B.zero_add,
              add_zero, neg_comp, comp_neg, neg_neg, neg_zero]
        · simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inr,
            fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
            B.snd_inr, B.id_comp, B.comp_id, B.comp_zero, B.zero_add,
            add_zero, neg_comp, comp_neg, neg_neg, neg_zero]
          exact k.comm n
    dsimp only [mappingCone, unshiftComplex, ChainMap.comp, biprodFst, unshiftConeProj, pb_cZinv]
    exact hgen (n + 1 - 1) (n + 1 + 1 - 1) (by omega) (by omega) (by omega)

/-- `t = fst ∘ unshiftConeProj (pb_u k s)` lies in `W_N` whenever `s ∈ W_N`. -/
private theorem pb_t_inW {B : AddCat} {N : ThickSubcat B} {X Y Y' : BComplex B}
    (k : ChainMap X Y') (s : ChainMap Y Y') (hs : InW N s) :
    InW N (ChainMap.comp (biprodFst X Y) (unshiftConeProj (pb_u k s))) := by
  let u := pb_u k s
  let Z : BComplex B := unshiftComplex (mappingCone u)
  let t : ChainMap Z X := ChainMap.comp (biprodFst X Y) (unshiftConeProj u)
  let φ := pb_phi k s
  let ψ := pb_psi k s
  have hψφ : ChainMap.comp ψ φ = ChainMap.id (mappingCone s) :=
    chainMap_ext fun n => by
      have hgen : ∀ (m : Int) (hm : n = m),
          B.comp
            (B.add
              (B.comp (B.inl (Y.obj (n + 1)) (Y'.obj n))
                (B.comp (B.snd (X.obj (n + 1)) (Y.obj (n + 1)))
                  (B.comp (B.fst (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n))
                    (B.comp (cast (congrArg (fun k => B.Hom ((mappingCone u).obj k) (B.biprod (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n))) hm) (B.id _))
                      (B.fst ((mappingCone u).obj m) (X.obj n))))))
              (B.comp (B.inr (Y.obj (n + 1)) (Y'.obj n))
                (B.add
                  (B.neg (B.comp (B.snd (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n))
                    (B.comp (cast (congrArg (fun k => B.Hom ((mappingCone u).obj k) (B.biprod (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n))) hm) (B.id _))
                      (B.fst ((mappingCone u).obj m) (X.obj n)))))
                  (B.comp (k.f n) (B.snd ((mappingCone u).obj m) (X.obj n))))))
            (B.comp (B.inl ((mappingCone u).obj m) (X.obj n))
              (B.comp (cast (congrArg (fun k => B.Hom (B.biprod (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n)) ((mappingCone u).obj k)) hm) (B.id _))
                (B.add
                  (B.comp (B.inl (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n))
                    (B.comp (B.inr (X.obj (n + 1)) (Y.obj (n + 1))) (B.fst (Y.obj (n + 1)) (Y'.obj n))))
                  (B.comp (B.inr (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n))
                    (B.neg (B.snd (Y.obj (n + 1)) (Y'.obj n))))))) =
          B.id (B.biprod (Y.obj (n + 1)) (Y'.obj n)) := by
        intro m hm; subst hm
        dsimp only [cast, mappingCone, biprodComplex]
        apply biprod_ext_in <;> apply biprod_ext_out <;>
          simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, B.fst_inr, fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
            B.snd_inl, B.snd_inr, B.id_comp, B.comp_id, B.comp_zero, B.zero_add,
            add_zero, neg_comp, comp_neg, neg_neg, neg_zero]
      dsimp only [ChainMap.comp, ChainMap.id, ψ, φ, pb_psi, pb_phi, mappingCone, Z, unshiftComplex, pb_cZ, pb_cZinv]
      exact hgen (n + 1 - 1) (by omega)
  let h : ∀ n : Int, B.Hom ((mappingCone t).obj (n + 1)) ((mappingCone t).obj n) := fun n =>
    B.comp (B.inl (Z.obj (n + 1)) (X.obj n))
      (B.comp (pb_cZ k s n)
        (B.comp (B.inl (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n))
          (B.comp (B.inl (X.obj (n + 1)) (Y.obj (n + 1)))
            (B.snd (Z.obj (n + 1 + 1)) (X.obj (n + 1))))))
  have hφψ : ChainHomotopy (ChainMap.id (mappingCone t)) (ChainMap.comp φ ψ) := by
    refine ⟨h, fun n => ?_⟩
    have hgen : ∀ (m0 m1 m2 : Int) (h0 : n = m0) (h1 : n + 1 = m1) (h2 : n + 1 + 1 = m2)
        (h01 : m0 + 1 = m1) (h12 : m1 + 1 = m2),
        B.id (B.biprod ((mappingCone u).obj m1) (X.obj (n + 1))) =
        B.add
          (B.comp
            (B.comp (B.inl ((mappingCone u).obj m1) (X.obj (n + 1)))
              (B.comp (cast (congrArg (fun k => B.Hom (B.biprod (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1))) (Y'.obj (n + 1))) ((mappingCone u).obj k)) h1) (B.id _))
                (B.add
                  (B.comp (B.inl (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1))) (Y'.obj (n + 1)))
                    (B.comp (B.inr (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1))) (B.fst (Y.obj (n + 1 + 1)) (Y'.obj (n + 1)))))
                  (B.comp (B.inr (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1))) (Y'.obj (n + 1)))
                    (B.neg (B.snd (Y.obj (n + 1 + 1)) (Y'.obj (n + 1))))))))
            (B.add
              (B.comp (B.inl (Y.obj (n + 1 + 1)) (Y'.obj (n + 1)))
                (B.comp (B.snd (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1)))
                  (B.comp (B.fst (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1))) (Y'.obj (n + 1)))
                    (B.comp (cast (congrArg (fun k => B.Hom ((mappingCone u).obj k) (B.biprod (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1))) (Y'.obj (n + 1)))) h1) (B.id _))
                      (B.fst ((mappingCone u).obj m1) (X.obj (n + 1)))))))
              (B.comp (B.inr (Y.obj (n + 1 + 1)) (Y'.obj (n + 1)))
                (B.add
                  (B.neg (B.comp (B.snd (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1))) (Y'.obj (n + 1)))
                    (B.comp (cast (congrArg (fun k => B.Hom ((mappingCone u).obj k) (B.biprod (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1))) (Y'.obj (n + 1)))) h1) (B.id _))
                      (B.fst ((mappingCone u).obj m1) (X.obj (n + 1))))))
                  (B.comp (k.f (n + 1)) (B.snd ((mappingCone u).obj m1) (X.obj (n + 1))))))))
          (B.add
            (B.comp
              (B.add
                (B.comp (B.inl ((mappingCone u).obj m1) (X.obj (n + 1)))
                  (B.comp (B.neg (B.neg (cast (congrArg (fun m => B.Hom ((mappingCone u).obj m0) ((mappingCone u).obj m)) h01) ((mappingCone u).d m0))))
                    (B.fst ((mappingCone u).obj m0) (X.obj n))))
                (B.comp (B.inr ((mappingCone u).obj m1) (X.obj (n + 1)))
                  (B.add
                    (B.comp (B.comp (B.fst (X.obj (n + 1)) (Y.obj (n + 1)))
                      (B.comp (cast (congrArg (fun m => B.Hom (B.biprod (X.obj m) (Y.obj m)) (B.biprod (X.obj (n + 1)) (Y.obj (n + 1)))) (by omega : n + 1 = m0 + 1)) (B.id _))
                        (B.fst (B.biprod (X.obj (m0 + 1)) (Y.obj (m0 + 1))) (Y'.obj m0))))
                      (B.fst ((mappingCone u).obj m0) (X.obj n)))
                    (B.comp (X.d n) (B.snd ((mappingCone u).obj m0) (X.obj n))))))
              (B.comp (B.inl ((mappingCone u).obj m0) (X.obj n))
                (B.comp (cast (congrArg (fun k => B.Hom (B.biprod (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n)) ((mappingCone u).obj k)) h0) (B.id _))
                  (B.comp (B.inl (B.biprod (X.obj (n + 1)) (Y.obj (n + 1))) (Y'.obj n))
                    (B.comp (B.inl (X.obj (n + 1)) (Y.obj (n + 1)))
                      (B.snd ((mappingCone u).obj m1) (X.obj (n + 1))))))))
            (B.comp
              (B.comp (B.inl ((mappingCone u).obj m1) (X.obj (n + 1)))
                (B.comp (cast (congrArg (fun k => B.Hom (B.biprod (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1))) (Y'.obj (n + 1))) ((mappingCone u).obj k)) h1) (B.id _))
                  (B.comp (B.inl (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1))) (Y'.obj (n + 1)))
                    (B.comp (B.inl (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1)))
                      (B.snd ((mappingCone u).obj m2) (X.obj (n + 1 + 1)))))))
              (B.add
                (B.comp (B.inl ((mappingCone u).obj m2) (X.obj (n + 1 + 1)))
                  (B.comp (B.neg (B.neg (cast (congrArg (fun m => B.Hom ((mappingCone u).obj m1) ((mappingCone u).obj m)) h12) ((mappingCone u).d m1))))
                    (B.fst ((mappingCone u).obj m1) (X.obj (n + 1)))))
                (B.comp (B.inr ((mappingCone u).obj m2) (X.obj (n + 1 + 1)))
                  (B.add
                    (B.comp (B.comp (B.fst (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1)))
                      (B.comp (cast (congrArg (fun m => B.Hom (B.biprod (X.obj m) (Y.obj m)) (B.biprod (X.obj (n + 1 + 1)) (Y.obj (n + 1 + 1)))) (by omega : n + 1 + 1 = m1 + 1)) (B.id _))
                        (B.fst (B.biprod (X.obj (m1 + 1)) (Y.obj (m1 + 1))) (Y'.obj m1))))
                      (B.fst ((mappingCone u).obj m1) (X.obj (n + 1))))
                    (B.comp (X.d (n + 1)) (B.snd ((mappingCone u).obj m1) (X.obj (n + 1))))))))) := by
      intro m0 m1 m2 h0 h1 h2 h01 h12
      subst h0; subst h1; subst h2
      dsimp only [cast, mappingCone, biprodComplex, u, pb_u]
      apply biprod_ext_in
      · apply biprod_ext_in
        · apply biprod_ext_in
          · apply biprod_ext_out
            · apply biprod_ext_out
              · apply biprod_ext_out <;>
                  simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, B.fst_inr, fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
                    B.snd_inl, B.id_comp, B.comp_id, B.comp_zero, B.zero_add,
                    add_zero, neg_comp, comp_neg, neg_neg, neg_zero]
              · simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, B.fst_inr, fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
                  B.snd_inl, B.id_comp, B.comp_id, B.comp_zero, B.zero_add,
                  add_zero, neg_comp, comp_neg, neg_neg, neg_zero]
            · simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inr, fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
                B.snd_inr, B.id_comp, B.comp_id, B.comp_zero, B.zero_add,
                add_zero, neg_comp, comp_neg, neg_neg, neg_zero, B.add_left_neg]
          · apply biprod_ext_out
            · apply biprod_ext_out
              · apply biprod_ext_out <;>
                  simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
                    B.snd_inl, B.snd_inr, B.id_comp, B.comp_id, B.comp_zero, B.zero_add,
                    add_zero, neg_comp, comp_neg, neg_neg, neg_zero]
              · simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, B.fst_inr, fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
                  B.id_comp, B.comp_id, B.comp_zero, B.zero_add,
                  add_zero, neg_comp, comp_neg, neg_neg, neg_zero]
            · simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inr, fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
                B.id_comp, B.comp_id, B.comp_zero, B.zero_add,
                add_zero, neg_comp, comp_neg, neg_neg, neg_zero]
        · apply biprod_ext_out
          · apply biprod_ext_out
            · apply biprod_ext_out <;>
                simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
                  B.snd_inl, B.id_comp, B.comp_id, B.zero_comp, B.comp_zero, B.zero_add,
                  add_zero, neg_comp, comp_neg, neg_neg, neg_zero]
            · simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
                B.snd_inl, B.snd_inr, B.id_comp, B.comp_id, B.comp_zero, B.zero_add,
                add_zero, neg_comp, comp_neg, neg_neg, neg_zero]
          · simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inr, fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
              B.snd_inr, B.id_comp, B.comp_id, B.comp_zero, B.zero_add,
              add_zero, neg_comp, comp_neg, neg_neg, neg_zero, B.add_left_neg]
      · apply biprod_ext_out
        · apply biprod_ext_out
          · apply biprod_ext_out <;>
              simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
                B.snd_inl, B.id_comp, B.comp_id, B.zero_comp, B.comp_zero, B.zero_add,
                add_zero, neg_comp, comp_neg, neg_neg, neg_zero]
          · simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
              B.snd_inl, B.id_comp, B.comp_id, B.zero_comp, B.comp_zero, B.zero_add,
              add_zero, neg_comp, comp_neg, neg_neg, neg_zero]
        · simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
            B.snd_inr, B.id_comp, B.comp_id, B.comp_zero, B.zero_add,
            add_zero, neg_comp, comp_neg, neg_neg, neg_zero]
    dsimp only [ChainMap.id, ChainMap.comp, φ, ψ, pb_phi, pb_psi, h, mappingCone, t, Z, unshiftComplex,
      biprodFst, unshiftConeProj, pb_cZ, pb_cZinv]
    exact hgen (n + 1 - 1) (n + 1 + 1 - 1) (n + 1 + 1 + 1 - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  exact N.mem_htpy φ ⟨ψ, by rw [hψφ]; exact htpy_refl _, htpy_symm hφψ⟩ hs

/-- Explicit homotopy pullback in `K^b(B)`: given `k : X → Y'` and `s : Y → Y'` with `InW N s`,
there exists `(Z, t : Z → X, g : Z → Y)` with `InW N t` and `s ∘ g ≃ k ∘ t`. -/
private theorem homotopyPullback {B : AddCat} {N : ThickSubcat B} {X Y Y' : BComplex B}
    (k : ChainMap X Y') (s : ChainMap Y Y') (hs : InW N s) :
    ∃ (Z : BComplex B) (t : ChainMap Z X) (g : ChainMap Z Y),
      InW N t ∧ ChainHomotopy (ChainMap.comp s g) (ChainMap.comp k t) := by
  let u := pb_u k s
  let Z : BComplex B := unshiftComplex (mappingCone u)
  let t : ChainMap Z X := ChainMap.comp (biprodFst X Y) (unshiftConeProj u)
  let g : ChainMap Z Y := ChainMap.comp (biprodSnd X Y) (unshiftConeProj u)
  have hsg : ChainHomotopy (ChainMap.comp s g) (ChainMap.comp k t) := by
    apply htpy_symm
    apply htpy_sub_zero
    have heq : chainMapAdd (ChainMap.comp k t) (chainMapNeg (ChainMap.comp s g)) =
        ChainMap.comp u (unshiftConeProj u) :=
      chainMap_ext fun n => by
        dsimp only [chainMapAdd, chainMapNeg, ChainMap.comp, t, g, u, pb_u, biprodFst, biprodSnd, biprodComplex]
        rw [B.add_comp, neg_comp, B.comp_assoc, B.comp_assoc]; rfl
    rw [heq]
    exact comp_unshiftConeProj_htpy_zero u
  exact ⟨Z, t, g, pb_t_inW k s hs, hsg⟩

/-- Part 2(c): Bousfield Resolution Formula — if `s : Y → Y'` has `InW N s` and `RightOrth N Y'`,
then there is an explicit bijection `VerdierHom N X Y ≃ KbHom X Y'`. -/
private theorem part2_bousfield {B : AddCat} (N : ThickSubcat B) (X Y Y' : BComplex B)
    (s : ChainMap Y Y') (hs : InW N s) (hY' : RightOrth N Y') :
    ∃ (toHom : VerdierHom N X Y → KbHom X Y') (ofHom : KbHom X Y' → VerdierHom N X Y),
      (∀ q, ofHom (toHom q) = q) ∧ (∀ k, toHom (ofHom k) = k) := by
  let toHomRaw : VerdierRoof N X Y → KbHom X Y' := fun r =>
    kbMk (Classical.choose (rightOrth_precomp_surj hY' r.hs (ChainMap.comp s r.f)))
  have toHomWell : ∀ (r₁ r₂ : VerdierRoof N X Y), RoofStep N r₁ r₂ → toHomRaw r₁ = toHomRaw r₂ := by
    intro r₁ r₂ ⟨W, u, v, hsuW, hsu, hfu⟩
    apply Quot.sound
    let g1 := Classical.choose (rightOrth_precomp_surj hY' r₁.hs (ChainMap.comp s r₁.f))
    let g2 := Classical.choose (rightOrth_precomp_surj hY' r₂.hs (ChainMap.comp s r₂.f))
    have hg1 : ChainHomotopy (ChainMap.comp g1 r₁.s) (ChainMap.comp s r₁.f) :=
      Classical.choose_spec (rightOrth_precomp_surj hY' r₁.hs (ChainMap.comp s r₁.f))
    have hg2 : ChainHomotopy (ChainMap.comp g2 r₂.s) (ChainMap.comp s r₂.f) :=
      Classical.choose_spec (rightOrth_precomp_surj hY' r₂.hs (ChainMap.comp s r₂.f))
    apply rightOrth_precomp_inj hY' hsuW
    have h1 : ChainHomotopy (ChainMap.comp g1 (ChainMap.comp r₁.s u)) (ChainMap.comp s (ChainMap.comp r₁.f u)) := by
      rw [chainMap_comp_assoc, chainMap_comp_assoc]; exact htpy_comp_right u hg1
    have h2 : ChainHomotopy (ChainMap.comp g2 (ChainMap.comp r₂.s v)) (ChainMap.comp s (ChainMap.comp r₂.f v)) := by
      rw [chainMap_comp_assoc, chainMap_comp_assoc]; exact htpy_comp_right v hg2
    exact htpy_trans h1 (htpy_trans (htpy_comp_left s hfu)
      (htpy_trans (htpy_symm h2) (htpy_comp_left g2 (htpy_symm hsu))))
  let toHom : VerdierHom N X Y → KbHom X Y' := Quot.lift toHomRaw toHomWell
  have toHom_inj : ∀ q₁ q₂ : VerdierHom N X Y, toHom q₁ = toHom q₂ → q₁ = q₂ := by
    intro q₁ q₂ hEq
    induction q₁ using Quot.ind with
    | _ r₁ =>
      induction q₂ using Quot.ind with
      | _ r₂ =>
        let g1 := Classical.choose (rightOrth_precomp_surj hY' r₁.hs (ChainMap.comp s r₁.f))
        let g2 := Classical.choose (rightOrth_precomp_surj hY' r₂.hs (ChainMap.comp s r₂.f))
        have hgEq : ChainHomotopy g1 g2 := kbMk_eq_iff.mp hEq
        have hg1 : ChainHomotopy (ChainMap.comp g1 r₁.s) (ChainMap.comp s r₁.f) :=
          Classical.choose_spec (rightOrth_precomp_surj hY' r₁.hs (ChainMap.comp s r₁.f))
        have hg2 : ChainHomotopy (ChainMap.comp g2 r₂.s) (ChainMap.comp s r₂.f) :=
          Classical.choose_spec (rightOrth_precomp_surj hY' r₂.hs (ChainMap.comp s r₂.f))
        rcases homotopyPullback r₁.s r₂.s r₂.hs with ⟨W, u, v, huW, huv⟩
        have hsuW : InW N (ChainMap.comp r₁.s u) := inW_comp r₁.hs huW
        have hsDiff : ChainHomotopy
            (ChainMap.comp s (chainMapAdd (ChainMap.comp r₁.f u) (chainMapNeg (ChainMap.comp r₂.f v))))
            (ChainMap.zero W Y') := by
          have h1 : ChainHomotopy (ChainMap.comp s (ChainMap.comp r₁.f u))
              (ChainMap.comp s (ChainMap.comp r₂.f v)) := by
            have ha : ChainHomotopy (ChainMap.comp s (ChainMap.comp r₁.f u))
                (ChainMap.comp g1 (ChainMap.comp r₁.s u)) := by
              rw [chainMap_comp_assoc, chainMap_comp_assoc]; exact htpy_symm (htpy_comp_right u hg1)
            have hb : ChainHomotopy (ChainMap.comp g2 (ChainMap.comp r₂.s v))
                (ChainMap.comp s (ChainMap.comp r₂.f v)) := by
              rw [chainMap_comp_assoc, chainMap_comp_assoc]; exact htpy_comp_right v hg2
            exact htpy_trans ha (htpy_trans (htpy_comp_right (ChainMap.comp r₁.s u) hgEq)
              (htpy_trans (htpy_comp_left g2 (htpy_symm huv)) hb))
          have hdist : ChainMap.comp s (chainMapAdd (ChainMap.comp r₁.f u) (chainMapNeg (ChainMap.comp r₂.f v))) =
              chainMapAdd (ChainMap.comp s (ChainMap.comp r₁.f u))
                (chainMapNeg (ChainMap.comp s (ChainMap.comp r₂.f v))) :=
            chainMap_ext fun n => by
              dsimp only [ChainMap.comp, chainMapAdd, chainMapNeg]
              rw [B.comp_add, comp_neg]
          rw [hdist]
          exact htpy_sub_of_htpy h1
        rcases dual_cone_zero_lift s _ hsDiff with ⟨α, hα⟩
        let M : BComplex B := unshiftComplex (mappingCone s)
        have hM : N.mem M := N.mem_unshift hs
        have hZeroM : InW N (ChainMap.zero (zeroComplex B) M) :=
          N.mem_htpy (coneZeroFromZeroInr M) (coneZeroFromZero_htpy M) hM
        rcases homotopyPullback α (ChainMap.zero (zeroComplex B) M) hZeroM with ⟨W', w, g0, hwW, hαw⟩
        have hαw0 : ChainHomotopy (ChainMap.comp α w) (ChainMap.zero W' M) := by
          have hz : ChainMap.comp (ChainMap.zero (zeroComplex B) M) g0 = ChainMap.zero W' M :=
            chainMap_ext fun n => B.zero_comp _
          exact htpy_trans (htpy_symm hαw) (by rw [hz]; exact htpy_refl _)
        have hfw : ChainHomotopy (ChainMap.comp r₁.f (ChainMap.comp u w))
            (ChainMap.comp r₂.f (ChainMap.comp v w)) := by
          apply htpy_sub_zero
          have h1 : chainMapAdd (ChainMap.comp r₁.f (ChainMap.comp u w))
              (chainMapNeg (ChainMap.comp r₂.f (ChainMap.comp v w))) =
              ChainMap.comp (ChainMap.comp (unshiftConeProj s) α) w := by
            rw [hα]
            exact chainMap_ext fun n => by
              dsimp only [chainMapAdd, chainMapNeg, ChainMap.comp]
              rw [B.add_comp, neg_comp, B.comp_assoc, B.comp_assoc]
          rw [h1, ← chainMap_comp_assoc]
          have hz : ChainMap.comp (unshiftConeProj s) (ChainMap.zero W' M) = ChainMap.zero W' Y :=
            chainMap_ext fun n => B.comp_zero _
          exact htpy_trans (htpy_comp_left (unshiftConeProj s) hαw0) (by rw [hz]; exact htpy_refl _)
        apply Quot.sound
        refine ⟨W', ChainMap.comp u w, ChainMap.comp v w, ?_, ?_, hfw⟩
        · rw [chainMap_comp_assoc]; exact inW_comp hsuW hwW
        · rw [chainMap_comp_assoc, chainMap_comp_assoc]
          exact htpy_comp_right w (htpy_symm huv)
  let ofHomRaw : ChainMap X Y' → VerdierHom N X Y := fun k =>
    let pb := homotopyPullback (N := N) k s hs
    let Z := Classical.choose pb
    let pb1 := Classical.choose_spec pb
    let t := Classical.choose pb1
    let pb2 := Classical.choose_spec pb1
    let g := Classical.choose pb2
    let hpb := Classical.choose_spec pb2
    Quot.mk (@RoofStep B N X Y) ⟨Z, t, hpb.1, g⟩
  have hToOfRaw : ∀ k : ChainMap X Y', toHom (ofHomRaw k) = kbMk k := by
    intro k
    dsimp only [toHom, ofHomRaw, toHomRaw]
    apply Quot.sound
    let pb := homotopyPullback (N := N) k s hs
    let g := Classical.choose (Classical.choose_spec (Classical.choose_spec pb))
    let hpb := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec pb))
    have hg := Classical.choose_spec (rightOrth_precomp_surj hY' hpb.1 (ChainMap.comp s g))
    exact rightOrth_precomp_inj hY' hpb.1 (htpy_trans hg hpb.2)
  let ofHom : KbHom X Y' → VerdierHom N X Y :=
    Quot.lift ofHomRaw (fun k₁ k₂ h12 =>
      toHom_inj _ _ (by rw [hToOfRaw k₁, hToOfRaw k₂]; exact Quot.sound h12))
  refine ⟨toHom, ofHom, ?_, ?_⟩
  · intro q
    apply toHom_inj
    induction q using Quot.ind with
    | _ r =>
      dsimp only [toHom, toHomRaw, ofHom]
      exact hToOfRaw _
  · intro k
    induction k using Quot.ind with
    | _ f => exact hToOfRaw f


/-! ## Section 3: The Case `S ⊂ B` — Two-Sided Ideal `[S]`, Additive Quotient `B/[S]`, and `Φ_S` -/

/-- `deg0Map` of `0` is `ChainMap.zero`. -/
private theorem deg0Map_zero {B : AddCat} (X Y : B.Obj) :
    deg0Map (B.zero X Y) = ChainMap.zero (deg0Complex B X) (deg0Complex B Y) :=
  chainMap_ext fun n => by
    dsimp only [deg0Map, ChainMap.zero, deg0Complex]
    split
    · subst_vars; rfl
    · rfl

/-- `deg0Map` preserves composition. -/
private theorem deg0Map_comp {B : AddCat} {X Y Z : B.Obj} (g : B.Hom Y Z) (f : B.Hom X Y) :
    deg0Map (B.comp g f) = ChainMap.comp (deg0Map g) (deg0Map f) :=
  chainMap_ext fun n => by
    dsimp only [deg0Map, ChainMap.comp, deg0Complex]
    split
    · subst_vars; rfl
    · exact (B.zero_comp _).symm

/-- `deg0Map` preserves addition. -/
private theorem deg0Map_add {B : AddCat} {X Y : B.Obj} (f₁ f₂ : B.Hom X Y) :
    deg0Map (B.add f₁ f₂) = chainMapAdd (deg0Map f₁) (deg0Map f₂) :=
  chainMap_ext fun n => by
    dsimp only [deg0Map, chainMapAdd, deg0Complex]
    split
    · subst_vars; rfl
    · exact (B.zero_add _).symm

/-- `deg0Map` preserves negation. -/
private theorem deg0Map_neg {B : AddCat} {X Y : B.Obj} (f : B.Hom X Y) :
    deg0Map (B.neg f) = chainMapNeg (deg0Map f) :=
  chainMap_ext fun n => by
    dsimp only [deg0Map, chainMapNeg, deg0Complex]
    split
    · subst_vars; rfl
    · exact (neg_zero B _ _).symm

/-- Helper: every `f ∈ IdealS B S X Y` is annihilated by precomposition with some `w ∈ W_{N_S}`. -/
private theorem idealS_annihilator {B : AddCat} (S : B.Obj → Prop) {X Y : B.Obj} {f : B.Hom X Y}
    (hf : IdealS B S X Y f) :
    let N_S := thickGenSubcat B (fun C => ∃ s, S s ∧ C = deg0Complex B s)
    ∃ (W : BComplex B) (w : ChainMap W (deg0Complex B X)),
      InW N_S w ∧ ChainHomotopy (ChainMap.comp (deg0Map f) w) (ChainMap.zero W (deg0Complex B Y)) := by
  intro N_S
  induction hf with
  | zero =>
    refine ⟨deg0Complex B X, ChainMap.id (deg0Complex B X), inW_id N_S _, ?_⟩
    rw [deg0Map_zero, chainMap_comp_id]
    exact htpy_refl _
  | @factor s hs g f' =>
    have hMemS : N_S.mem (deg0Complex B s) := ThickGen.of_mem ⟨s, hs, rfl⟩
    have hZeroS : InW N_S (ChainMap.zero (zeroComplex B) (deg0Complex B s)) :=
      N_S.mem_htpy (coneZeroFromZeroInr (deg0Complex B s))
        (coneZeroFromZero_htpy (deg0Complex B s)) hMemS
    rcases homotopyPullback (deg0Map f') (ChainMap.zero (zeroComplex B) (deg0Complex B s)) hZeroS with
      ⟨W, w, g0, hwW, hfw⟩
    refine ⟨W, w, hwW, ?_⟩
    rw [deg0Map_comp, ← chainMap_comp_assoc]
    have hz0 : ChainMap.comp (ChainMap.zero (zeroComplex B) (deg0Complex B s)) g0 =
        ChainMap.zero W (deg0Complex B s) := chainMap_ext fun _ => B.zero_comp _
    have hfw0 : ChainHomotopy (ChainMap.comp (deg0Map f') w) (ChainMap.zero W (deg0Complex B s)) :=
      htpy_trans (htpy_symm hfw) (by rw [hz0]; exact htpy_refl _)
    have hz1 : ChainMap.comp (deg0Map g) (ChainMap.zero W (deg0Complex B s)) =
        ChainMap.zero W (deg0Complex B Y) := chainMap_ext fun _ => B.comp_zero _
    exact htpy_trans (htpy_comp_left (deg0Map g) hfw0) (by rw [hz1]; exact htpy_refl _)
  | @add f₁ f₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨W₁, w₁, hw₁, hfw₁⟩
    rcases ih₂ with ⟨W₂, w₂, hw₂, hfw₂⟩
    rcases homotopyPullback w₁ w₂ hw₂ with ⟨W, u, v, huW, huv⟩
    refine ⟨W, ChainMap.comp w₁ u, inW_comp hw₁ huW, ?_⟩
    rw [deg0Map_add]
    have hdist : ChainMap.comp (chainMapAdd (deg0Map f₁) (deg0Map f₂)) (ChainMap.comp w₁ u) =
        chainMapAdd (ChainMap.comp (deg0Map f₁) (ChainMap.comp w₁ u))
          (ChainMap.comp (deg0Map f₂) (ChainMap.comp w₁ u)) :=
      chainMap_ext fun n => by
        dsimp only [ChainMap.comp, chainMapAdd]
        exact B.add_comp _ _ _
    rw [hdist]
    have h1 : ChainHomotopy (ChainMap.comp (deg0Map f₁) (ChainMap.comp w₁ u))
        (ChainMap.zero W (deg0Complex B Y)) := by
      rw [chainMap_comp_assoc]
      have hz : ChainMap.comp (ChainMap.zero W₁ (deg0Complex B Y)) u =
          ChainMap.zero W (deg0Complex B Y) := chainMap_ext fun _ => B.zero_comp _
      exact htpy_trans (htpy_comp_right u hfw₁) (by rw [hz]; exact htpy_refl _)
    have h2 : ChainHomotopy (ChainMap.comp (deg0Map f₂) (ChainMap.comp w₁ u))
        (ChainMap.zero W (deg0Complex B Y)) := by
      have ha : ChainHomotopy (ChainMap.comp (deg0Map f₂) (ChainMap.comp w₁ u))
          (ChainMap.comp (deg0Map f₂) (ChainMap.comp w₂ v)) :=
        htpy_comp_left (deg0Map f₂) (htpy_symm huv)
      have hb : ChainHomotopy (ChainMap.comp (deg0Map f₂) (ChainMap.comp w₂ v))
          (ChainMap.zero W (deg0Complex B Y)) := by
        rw [chainMap_comp_assoc]
        have hz : ChainMap.comp (ChainMap.zero W₂ (deg0Complex B Y)) v =
            ChainMap.zero W (deg0Complex B Y) := chainMap_ext fun _ => B.zero_comp _
        exact htpy_trans (htpy_comp_right v hfw₂) (by rw [hz]; exact htpy_refl _)
      exact htpy_trans ha hb
    rcases h1 with ⟨k₁, hk₁⟩
    rcases h2 with ⟨k₂, hk₂⟩
    refine ⟨fun n => B.add (k₁ n) (k₂ n), fun n => ?_⟩
    have h1n := hk₁ n
    have h2n := hk₂ n
    dsimp only [ChainMap.zero] at h1n h2n
    dsimp only [chainMapAdd, ChainMap.zero]
    rw [h1n, h2n, B.zero_add, B.zero_add, B.zero_add, B.comp_add, B.add_comp]
    rw [B.add_assoc, ← B.add_assoc (B.comp (k₁ (n + 1)) (W.d (n + 1))),
      B.add_comm (B.comp (k₁ (n + 1)) (W.d (n + 1))) (B.comp ((deg0Complex B Y).d n) (k₂ n)),
      B.add_assoc, ← B.add_assoc]
  | @neg f₁ _ ih =>
    rcases ih with ⟨W, w, hwW, hfw⟩
    refine ⟨W, w, hwW, ?_⟩
    rw [deg0Map_neg]
    rcases hfw with ⟨k, hk⟩
    refine ⟨fun n => B.neg (k n), fun n => ?_⟩
    have hn := hk n
    dsimp only [ChainMap.comp, ChainMap.zero] at hn
    dsimp only [ChainMap.comp, chainMapNeg, ChainMap.zero]
    rw [neg_comp, hn, B.zero_add, B.zero_add, neg_add, comp_neg, neg_comp]

/-- Part 3(a): Every `f ∈ IdealS B S X Y` vanishes in `VerdierHom N_S`. -/
private theorem part3_ideal_vanishes (B : AddCat) (S : B.Obj → Prop) (X Y : B.Obj)
    (f : B.Hom X Y) (hId : InW (thickGenSubcat B (fun C => ∃ s, S s ∧ C = deg0Complex B s))
      (ChainMap.id (deg0Complex B X)))
    (hf : IdealS B S X Y f) :
    locRoof (thickGenSubcat B (fun C => ∃ s, S s ∧ C = deg0Complex B s)) hId (deg0Map f) =
    locRoof (thickGenSubcat B (fun C => ∃ s, S s ∧ C = deg0Complex B s)) hId
      (ChainMap.zero (deg0Complex B X) (deg0Complex B Y)) := by
  rcases idealS_annihilator S hf with ⟨W, w, hwW, hfw⟩
  apply Quot.sound
  refine ⟨W, w, w, ?_, htpy_refl _, ?_⟩
  · rw [chainMap_id_comp]; exact hwW
  · have hz : ChainMap.comp (ChainMap.zero (deg0Complex B X) (deg0Complex B Y)) w =
        ChainMap.zero W (deg0Complex B Y) := chainMap_ext fun _ => B.zero_comp _
    rw [hz]; exact hfw

/-- Left closure of `IdealS` under composition. -/
private theorem idealS_comp_left {B : AddCat} {S : B.Obj → Prop} {X Y Z : B.Obj}
    (h : B.Hom Y Z) {f : B.Hom X Y} (hf : IdealS B S X Y f) :
    IdealS B S X Z (B.comp h f) := by
  induction hf with
  | zero => rw [B.comp_zero]; exact IdealS.zero
  | factor hs g f' => rw [B.comp_assoc]; exact IdealS.factor hs (B.comp h g) f'
  | add _ _ ih₁ ih₂ => rw [B.comp_add]; exact IdealS.add ih₁ ih₂
  | neg _ ih => rw [comp_neg]; exact IdealS.neg ih

/-- Right closure of `IdealS` under composition. -/
private theorem idealS_comp_right {B : AddCat} {S : B.Obj → Prop} {X Y Z : B.Obj}
    {g : B.Hom Y Z} (hg : IdealS B S Y Z g) (f : B.Hom X Y) :
    IdealS B S X Z (B.comp g f) := by
  induction hg with
  | zero => rw [B.zero_comp]; exact IdealS.zero
  | factor hs g' f' => rw [← B.comp_assoc]; exact IdealS.factor hs g' (B.comp f' f)
  | add _ _ ih₁ ih₂ => rw [B.add_comp]; exact IdealS.add ih₁ ih₂
  | neg _ ih => rw [neg_comp]; exact IdealS.neg ih

/-- Congruence relation `f - g ∈ IdealS B S X Y`. -/
private def IdealRel (B : AddCat) (S : B.Obj → Prop) (X Y : B.Obj) (f g : B.Hom X Y) : Prop :=
  IdealS B S X Y (B.add f (B.neg g))

private theorem idealRel_refl (B : AddCat) (S : B.Obj → Prop) {X Y : B.Obj} (f : B.Hom X Y) :
    IdealRel B S X Y f f := by
  dsimp only [IdealRel]
  rw [add_right_neg]
  exact IdealS.zero

private theorem idealRel_symm {B : AddCat} {S : B.Obj → Prop} {X Y : B.Obj} {f g : B.Hom X Y}
    (h : IdealRel B S X Y f g) : IdealRel B S X Y g f := by
  dsimp only [IdealRel] at h ⊢
  have h1 := IdealS.neg h
  rw [neg_add, neg_neg, B.add_comm] at h1
  exact h1

private theorem idealRel_trans {B : AddCat} {S : B.Obj → Prop} {X Y : B.Obj} {f g k : B.Hom X Y}
    (h1 : IdealRel B S X Y f g) (h2 : IdealRel B S X Y g k) : IdealRel B S X Y f k := by
  dsimp only [IdealRel] at h1 h2 ⊢
  have h3 := IdealS.add h1 h2
  have heq : B.add (B.add f (B.neg g)) (B.add g (B.neg k)) = B.add f (B.neg k) := by
    rw [B.add_assoc, ← B.add_assoc (B.neg g) g (B.neg k), B.add_left_neg, B.zero_add]
  rw [heq] at h3
  exact h3

/-- Binary quotient lift helper. -/
private abbrev quotLift2 {α β γ : Type _} {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    (f : α → β → γ)
    (h₂ : ∀ a b₁ b₂, r₂ b₁ b₂ → f a b₁ = f a b₂)
    (h₁ : ∀ a₁ a₂ b, r₁ a₁ a₂ → f a₁ b = f a₂ b) :
    Quot r₁ → Quot r₂ → γ :=
  Quot.lift (fun a => Quot.lift (fun b => f a b) (h₂ a))
    (fun a₁ a₂ ha => funext fun q =>
      Quot.ind (β := fun q => Quot.lift (fun b => f a₁ b) (h₂ a₁) q =
        Quot.lift (fun b => f a₂ b) (h₂ a₂) q) (fun b => h₁ a₁ a₂ b ha) q)

/-- Additive quotient category `B/[S]`. -/
private def quotAddCat (B : AddCat) (S : B.Obj → Prop) : AddCat where
  Obj := B.Obj
  Hom X Y := Quot (IdealRel B S X Y)
  id X := Quot.mk (IdealRel B S X X) (B.id X)
  comp := fun {X Y Z} =>
    quotLift2 (fun g f => Quot.mk (IdealRel B S X Z) (B.comp g f))
      (fun g f₁ f₂ h12 => Quot.sound (by
        dsimp only [IdealRel] at h12 ⊢
        rw [← comp_neg, ← B.comp_add]
        exact idealS_comp_left g h12))
      (fun g₁ g₂ f h12 => Quot.sound (by
        dsimp only [IdealRel] at h12 ⊢
        rw [← neg_comp, ← B.add_comp]
        exact idealS_comp_right h12 f))
  id_comp := fun f => by
    induction f using Quot.ind with | _ f => exact congrArg (Quot.mk _) (B.id_comp f)
  comp_id := fun f => by
    induction f using Quot.ind with | _ f => exact congrArg (Quot.mk _) (B.comp_id f)
  comp_assoc := fun h g f => by
    induction h using Quot.ind with
    | _ h =>
      induction g using Quot.ind with
      | _ g =>
        induction f using Quot.ind with
        | _ f => exact congrArg (Quot.mk _) (B.comp_assoc h g f)
  zero X Y := Quot.mk (IdealRel B S X Y) (B.zero X Y)
  add := fun {X Y} =>
    quotLift2 (fun f g => Quot.mk (IdealRel B S X Y) (B.add f g))
      (fun f g₁ g₂ h12 => Quot.sound (by
        dsimp only [IdealRel] at h12 ⊢
        have heq : B.add (B.add f g₁) (B.neg (B.add f g₂)) = B.add g₁ (B.neg g₂) := by
          rw [neg_add, B.add_comm f g₁, B.add_assoc, ← B.add_assoc f (B.neg f), add_right_neg, B.zero_add]
        rw [heq]; exact h12))
      (fun f₁ f₂ g h12 => Quot.sound (by
        dsimp only [IdealRel] at h12 ⊢
        have heq : B.add (B.add f₁ g) (B.neg (B.add f₂ g)) = B.add f₁ (B.neg f₂) := by
          rw [neg_add, B.add_comm (B.neg f₂) (B.neg g), B.add_assoc, ← B.add_assoc g (B.neg g),
            add_right_neg, B.zero_add]
        rw [heq]; exact h12))
  neg := fun {X Y} =>
    Quot.lift (fun f => Quot.mk (IdealRel B S X Y) (B.neg f))
      (fun f₁ f₂ h12 => Quot.sound (by
        dsimp only [IdealRel] at h12 ⊢
        have h := IdealS.neg h12
        rw [neg_add] at h
        exact h))
  add_assoc := fun f g h => by
    induction f using Quot.ind with
    | _ f =>
      induction g using Quot.ind with
      | _ g =>
        induction h using Quot.ind with
        | _ h => exact congrArg (Quot.mk _) (B.add_assoc f g h)
  zero_add := fun f => by
    induction f using Quot.ind with | _ f => exact congrArg (Quot.mk _) (B.zero_add f)
  add_left_neg := fun f => by
    induction f using Quot.ind with | _ f => exact congrArg (Quot.mk _) (B.add_left_neg f)
  add_comm := fun f g => by
    induction f using Quot.ind with
    | _ f =>
      induction g using Quot.ind with
      | _ g => exact congrArg (Quot.mk _) (B.add_comm f g)
  comp_add := fun h f g => by
    induction h using Quot.ind with
    | _ h =>
      induction f using Quot.ind with
      | _ f =>
        induction g using Quot.ind with
        | _ g => exact congrArg (Quot.mk _) (B.comp_add h f g)
  add_comp := fun f g h => by
    induction f using Quot.ind with
    | _ f =>
      induction g using Quot.ind with
      | _ g =>
        induction h using Quot.ind with
        | _ h => exact congrArg (Quot.mk _) (B.add_comp f g h)
  comp_zero := fun f => by
    induction f using Quot.ind with | _ f => exact congrArg (Quot.mk _) (B.comp_zero f)
  zero_comp := fun f => by
    induction f using Quot.ind with | _ f => exact congrArg (Quot.mk _) (B.zero_comp f)
  zeroObj := B.zeroObj
  id_zeroObj := congrArg (Quot.mk _) B.id_zeroObj
  biprod := B.biprod
  inl X Y := Quot.mk _ (B.inl X Y)
  inr X Y := Quot.mk _ (B.inr X Y)
  fst X Y := Quot.mk _ (B.fst X Y)
  snd X Y := Quot.mk _ (B.snd X Y)
  fst_inl X Y := congrArg (Quot.mk _) (B.fst_inl X Y)
  snd_inr X Y := congrArg (Quot.mk _) (B.snd_inr X Y)
  fst_inr X Y := congrArg (Quot.mk _) (B.fst_inr X Y)
  snd_inl X Y := congrArg (Quot.mk _) (B.snd_inl X Y)
  biprod_id X Y := congrArg (Quot.mk _) (B.biprod_id X Y)

/-- Canonical additive quotient functor `π : B → B/[S]`. -/
private def quotAddFunctor (B : AddCat) (S : B.Obj → Prop) : AddFunctor B (quotAddCat B S) where
  obj := fun X => X
  map := fun f => Quot.mk (IdealRel B S _ _) f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl
  map_add := fun _ _ => rfl
  map_zero := fun _ _ => rfl

/-- Exact kernel characterization of `quotAddFunctor`: `π(f) = 0 ↔ f ∈ IdealS B S X Y`. -/
private theorem quotAddFunctor_ker (B : AddCat) (S : B.Obj → Prop) (X Y : B.Obj) (f : B.Hom X Y) :
    (quotAddFunctor B S).map f = (quotAddCat B S).zero X Y ↔ IdealS B S X Y f := by
  constructor
  · intro hEq
    let P : Quot (IdealRel B S X Y) → Prop :=
      Quot.lift (fun g => IdealRel B S X Y f g) (fun g₁ g₂ h12 =>
        propext ⟨fun h => idealRel_trans h h12, fun h => idealRel_trans h (idealRel_symm h12)⟩)
    have hPf : P (Quot.mk (IdealRel B S X Y) f) := idealRel_refl B S f
    dsimp only [quotAddFunctor, quotAddCat] at hEq
    have hPz : P (Quot.mk (IdealRel B S X Y) (B.zero X Y)) := hEq ▸ hPf
    dsimp only [P, IdealRel] at hPz
    rw [neg_zero, add_zero] at hPz
    exact hPz
  · intro hf
    apply Quot.sound
    dsimp only [IdealRel]
    rw [neg_zero, add_zero]
    exact hf

/-- Homotopy category `K^b(C)` as a `PlainCat`. -/
private def kbPlainCat (C : AddCat) : PlainCat where
  Obj := BComplex C
  Hom X Y := KbHom X Y
  id X := kbMk (ChainMap.id X)
  comp := fun {X Y Z} =>
    quotLift2 (fun g f => kbMk (ChainMap.comp g f))
      (fun g f₁ f₂ h12 => Quot.sound (htpy_comp_left g h12))
      (fun g₁ g₂ f h12 => Quot.sound (htpy_comp_right f h12))
  id_comp := fun f => by
    induction f using Quot.ind with | _ f => exact congrArg kbMk (chainMap_id_comp f)
  comp_id := fun f => by
    induction f using Quot.ind with | _ f => exact congrArg kbMk (chainMap_comp_id f)
  comp_assoc := fun h g f => by
    induction h using Quot.ind with
    | _ h =>
      induction g using Quot.ind with
      | _ g =>
        induction f using Quot.ind with
        | _ f => exact congrArg kbMk (chainMap_comp_assoc h g f)

/-- Additive functor `F : B → C` induces a `KbFunctor B (kbPlainCat C)`. -/
private def kbMapFunctor {B C : AddCat} (F : AddFunctor B C) : KbFunctor B (kbPlainCat C) where
  obj := mapComplex F
  map := fun f => kbMk (mapChainMap F f)
  map_id := fun X => congrArg kbMk (chainMap_ext fun n => F.map_id (X.obj n))
  map_comp := fun g f => congrArg kbMk (chainMap_ext fun n => F.map_comp (g.f n) (f.f n))
  map_htpy := fun {X Y} {f g} ⟨h, hh⟩ => Quot.sound ⟨fun n => F.map (h n), fun n => by
    dsimp only [mapChainMap, mapComplex]
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, ← F.map_add, hh n]⟩

/-- A complex `C` is contractible if `id_C ≃ 0`. -/
private def Contractible {B : AddCat} (C : BComplex B) : Prop :=
  ChainHomotopy (ChainMap.id C) (ChainMap.zero C C)

/-- If `C` is contractible, so is `unshiftComplex C`. -/
private theorem contractible_unshift {B : AddCat} {C : BComplex B} (hC : Contractible C) :
    Contractible (unshiftComplex C) := by
  rcases hC with ⟨h, hh⟩
  refine ⟨fun n => B.neg (cast (congrArg (fun k => B.Hom (C.obj k) (C.obj (n - 1)))
      (by omega : n - 1 + 1 = n + 1 - 1)) (h (n - 1))), fun n => ?_⟩
  have hgen : ∀ (m0 m1 m2 : Int) (h01 : m0 + 1 = m1) (h12 : m1 + 1 = m2),
      B.id (C.obj m1) =
      B.add (B.zero (C.obj m1) (C.obj m1))
        (B.add
          (B.comp (B.neg (cast (congrArg (fun k => B.Hom (C.obj m0) (C.obj k)) h01) (C.d m0)))
            (B.neg (cast (congrArg (fun k => B.Hom (C.obj k) (C.obj m0)) h01) (h m0))))
          (B.comp (B.neg (cast (congrArg (fun k => B.Hom (C.obj k) (C.obj m1)) h12) (h m1)))
            (B.neg (cast (congrArg (fun k => B.Hom (C.obj m1) (C.obj k)) h12) (C.d m1))))) := by
    intro m0 m1 m2 h01 h12
    subst h01; subst h12
    dsimp only [cast]
    rw [neg_comp, comp_neg, neg_neg, neg_comp, comp_neg, neg_neg]
    exact hh m0
  dsimp only [ChainMap.id, ChainMap.zero, unshiftComplex]
  exact hgen (n - 1) (n + 1 - 1) (n + 1 + 1 - 1) (by omega) (by omega)

/-- If `C` is contractible, so is `shiftComplex C`. -/
private theorem contractible_shift {B : AddCat} {C : BComplex B} (hC : Contractible C) :
    Contractible (shiftComplex C) := by
  rcases hC with ⟨h, hh⟩
  refine ⟨fun n => B.neg (h (n + 1)), fun n => ?_⟩
  dsimp only [ChainMap.id, ChainMap.zero, shiftComplex]
  rw [neg_comp, comp_neg, neg_neg, neg_comp, comp_neg, neg_neg]
  exact hh (n + 1)

/-- If `mappingCone s` is contractible, then `s` is a homotopy equivalence. -/
private theorem isHomotopyEquiv_of_cone_contractible {B : AddCat} {X Y : BComplex B}
    (s : ChainMap X Y) (hC : Contractible (mappingCone s)) : IsHomotopyEquiv s := by
  have hinr0 : ChainHomotopy (coneInr s) (ChainMap.zero Y (mappingCone s)) := by
    have h1 : ChainHomotopy (ChainMap.comp (ChainMap.id (mappingCone s)) (coneInr s))
        (ChainMap.comp (ChainMap.zero (mappingCone s) (mappingCone s)) (coneInr s)) :=
      htpy_comp_right (coneInr s) hC
    rw [chainMap_id_comp] at h1
    have hz : ChainMap.comp (ChainMap.zero (mappingCone s) (mappingCone s)) (coneInr s) =
        ChainMap.zero Y (mappingCone s) := chainMap_ext fun _ => B.zero_comp _
    rw [hz] at h1; exact h1
  rcases section_of_coneInr_zero s hinr0 with ⟨r, hsr⟩
  refine ⟨r, ?_, hsr⟩
  let e : ChainMap X X := chainMapAdd (ChainMap.id X) (chainMapNeg (ChainMap.comp r s))
  have hse : ChainHomotopy (ChainMap.comp s e) (ChainMap.zero X Y) := by
    have hdist : ChainMap.comp s e = chainMapAdd s (chainMapNeg (ChainMap.comp (ChainMap.comp s r) s)) :=
      chainMap_ext fun n => by
        dsimp only [e, ChainMap.comp, ChainMap.id, chainMapAdd, chainMapNeg]
        rw [B.comp_add, B.comp_id, comp_neg, B.comp_assoc]
    rw [hdist]
    have h1 : ChainHomotopy s (ChainMap.comp (ChainMap.comp s r) s) := by
      have h2 := htpy_comp_right s (htpy_symm hsr)
      rw [chainMap_id_comp] at h2
      exact h2
    exact htpy_sub_of_htpy h1
  rcases dual_cone_zero_lift s e hse with ⟨α, hα⟩
  have hU : Contractible (unshiftComplex (mappingCone s)) := contractible_unshift hC
  have hα0 : ChainHomotopy α (ChainMap.zero X (unshiftComplex (mappingCone s))) := by
    have h1 := htpy_comp_right α hU
    rw [chainMap_id_comp] at h1
    have hz : ChainMap.comp (ChainMap.zero (unshiftComplex (mappingCone s))
        (unshiftComplex (mappingCone s))) α =
        ChainMap.zero X (unshiftComplex (mappingCone s)) := chainMap_ext fun _ => B.zero_comp _
    rw [hz] at h1; exact h1
  have he0 : ChainHomotopy e (ChainMap.zero X X) := by
    rw [← hα]
    have hz : ChainMap.comp (unshiftConeProj s) (ChainMap.zero X (unshiftComplex (mappingCone s))) =
        ChainMap.zero X X := chainMap_ext fun _ => B.comp_zero _
    exact htpy_trans (htpy_comp_left (unshiftConeProj s) hα0) (by rw [hz]; exact htpy_refl _)
  exact htpy_symm (htpy_sub_zero he0)

/-- If `X` and `Y` are contractible, then `mappingCone f` is contractible for any `f : X → Y`. -/
private theorem contractible_cone {B : AddCat} {X Y : BComplex B} (f : ChainMap X Y)
    (hX : Contractible X) (hY : Contractible Y) : Contractible (mappingCone f) := by
  rcases hX with ⟨hX, hhX⟩
  rcases hY with ⟨hY, hhY⟩
  refine ⟨fun n =>
    B.add
      (B.comp (B.inl (X.obj (n + 1)) (Y.obj n))
        (B.comp (B.neg (hX (n + 1))) (B.fst (X.obj (n + 1 + 1)) (Y.obj (n + 1)))))
      (B.comp (B.inr (X.obj (n + 1)) (Y.obj n))
        (B.add
          (B.comp (hY n) (B.comp (f.f (n + 1)) (B.comp (hX (n + 1)) (B.fst (X.obj (n + 1 + 1)) (Y.obj (n + 1))))))
          (B.comp (hY n) (B.snd (X.obj (n + 1 + 1)) (Y.obj (n + 1)))))),
    fun n => ?_⟩
  dsimp only [ChainMap.id, ChainMap.zero, mappingCone]
  have hx : B.add (B.comp (X.d (n + 1)) (hX (n + 1))) (B.comp (hX (n + 1 + 1)) (X.d (n + 1 + 1))) =
      B.id (X.obj (n + 1 + 1)) := by
    have h := hhX (n + 1)
    dsimp only [ChainMap.id, ChainMap.zero] at h
    rw [B.zero_add] at h
    exact h.symm
  have hy : B.add (B.comp (Y.d n) (hY n)) (B.comp (hY (n + 1)) (Y.d (n + 1))) =
      B.id (Y.obj (n + 1)) := by
    have h := hhY n
    dsimp only [ChainMap.id, ChainMap.zero] at h
    rw [B.zero_add] at h
    exact h.symm
  apply biprod_ext_in <;> apply biprod_ext_out <;>
    simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, B.fst_inl, B.fst_inr,
      fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp, B.snd_inl, B.snd_inr,
      B.comp_id, B.comp_zero, B.zero_add, add_zero,
      neg_comp, comp_neg, neg_neg, neg_zero]
  · exact hx.symm
  · have hdy : B.comp (Y.d n) (B.comp (hY n) (B.comp (f.f (n + 1)) (hX (n + 1)))) =
        B.add (B.comp (f.f (n + 1)) (hX (n + 1)))
          (B.neg (B.comp (hY (n + 1)) (B.comp (Y.d (n + 1)) (B.comp (f.f (n + 1)) (hX (n + 1)))))) := by
      have hy1 : B.comp (Y.d n) (hY n) =
          B.add (B.id (Y.obj (n + 1))) (B.neg (B.comp (hY (n + 1)) (Y.d (n + 1)))) := by
        rw [← hy, B.add_assoc, add_right_neg, add_zero]
      rw [B.comp_assoc, hy1, B.add_comp, B.id_comp, neg_comp, addcat_comp_assoc_symm]
    have hdx : B.comp (hY (n + 1)) (B.comp (f.f (n + 1 + 1)) (B.comp (hX (n + 1 + 1)) (X.d (n + 1 + 1)))) =
        B.add (B.comp (hY (n + 1)) (f.f (n + 1 + 1)))
          (B.neg (B.comp (hY (n + 1)) (B.comp (f.f (n + 1 + 1)) (B.comp (X.d (n + 1)) (hX (n + 1)))))) := by
      have hx1 : B.comp (hX (n + 1 + 1)) (X.d (n + 1 + 1)) =
          B.add (B.id (X.obj (n + 1 + 1))) (B.neg (B.comp (X.d (n + 1)) (hX (n + 1)))) := by
        rw [← hx, B.add_comm (B.comp (X.d (n + 1)) (hX (n + 1))), B.add_assoc, add_right_neg, add_zero]
      rw [hx1, B.comp_add, B.comp_id, comp_neg, B.comp_add, comp_neg]
    have hcomm : B.comp (Y.d (n + 1)) (B.comp (f.f (n + 1)) (hX (n + 1))) =
        B.comp (f.f (n + 1 + 1)) (B.comp (X.d (n + 1)) (hX (n + 1))) := by
      rw [B.comp_assoc, f.comm (n + 1), ← B.comp_assoc]
    rw [hdy, hdx, hcomm, neg_add, neg_neg]
    have hL : B.add (B.neg (B.comp (f.f (n + 1)) (hX (n + 1))))
        (B.add (B.comp (f.f (n + 1)) (hX (n + 1)))
          (B.neg (B.comp (hY (n + 1)) (B.comp (f.f (n + 1 + 1)) (B.comp (X.d (n + 1)) (hX (n + 1))))))) =
        B.neg (B.comp (hY (n + 1)) (B.comp (f.f (n + 1 + 1)) (B.comp (X.d (n + 1)) (hX (n + 1))))) := by
      rw [← B.add_assoc, B.add_left_neg, B.zero_add]
    have hR : B.add
        (B.add (B.neg (B.comp (hY (n + 1)) (f.f (n + 1 + 1))))
          (B.comp (hY (n + 1)) (B.comp (f.f (n + 1 + 1)) (B.comp (X.d (n + 1)) (hX (n + 1))))))
        (B.comp (hY (n + 1)) (f.f (n + 1 + 1))) =
        B.comp (hY (n + 1)) (B.comp (f.f (n + 1 + 1)) (B.comp (X.d (n + 1)) (hX (n + 1)))) := by
      rw [B.add_comm (B.neg _), B.add_assoc, B.add_left_neg, add_zero]
    rw [hL, hR, B.add_left_neg]
  · exact hy.symm

/-- Every `M ∈ N_S` becomes contractible under `K^b(π) : K^b(B) → K^b(B/[S])`. -/
private theorem contractible_mapComplex_NS (B : AddCat) (S : B.Obj → Prop) {M : BComplex B}
    (hM : (thickGenSubcat B (fun C => ∃ s, S s ∧ C = deg0Complex B s)).mem M) :
    Contractible (mapComplex (quotAddFunctor B S) M) := by
  let π := quotAddFunctor B S
  induction hM with
  | zero =>
    refine ⟨fun _ => (quotAddCat B S).zero _ _, fun n => ?_⟩
    dsimp only [ChainMap.id, ChainMap.zero, mapComplex, zeroComplex]
    rw [(quotAddCat B S).comp_zero, (quotAddCat B S).zero_comp, (quotAddCat B S).zero_add,
      (quotAddCat B S).zero_add]
    exact (quotAddCat B S).id_zeroObj
  | of_mem h =>
    rcases h with ⟨s, hs, rfl⟩
    refine ⟨fun _ => (quotAddCat B S).zero _ _, fun n => ?_⟩
    dsimp only [ChainMap.id, ChainMap.zero]
    rw [(quotAddCat B S).comp_zero, (quotAddCat B S).zero_comp, (quotAddCat B S).zero_add,
      (quotAddCat B S).zero_add]
    have hobj : ∀ (X : B.Obj), (X = s ∨ X = B.zeroObj) →
        (quotAddCat B S).id X = (quotAddCat B S).zero X X := by
      intro X hX
      rcases hX with rfl | rfl
      · apply (quotAddFunctor_ker B S X X (B.id X)).mpr
        have hid : B.id X = B.comp (B.id X) (B.id X) := (B.id_comp (B.id X)).symm
        rw [hid]
        exact IdealS.factor hs (B.id X) (B.id X)
      · exact (quotAddCat B S).id_zeroObj
    apply hobj
    dsimp only [mapComplex, deg0Complex, π, quotAddFunctor]
    split
    · left; rfl
    · right; rfl
  | htpy f hf _ ih =>
    rcases hf with ⟨g, _, hfg⟩
    have hfg' : ChainHomotopy (ChainMap.comp (mapChainMap π f) (mapChainMap π g))
        (ChainMap.id (mapComplex π _)) := by
      have h1 := (kbMapFunctor π).map_htpy hfg
      rw [(kbMapFunctor π).map_comp, (kbMapFunctor π).map_id] at h1
      exact kbMk_eq_iff.mp h1
    have h0 : ChainHomotopy (ChainMap.comp (mapChainMap π f) (mapChainMap π g))
        (ChainMap.zero _ _) := by
      have ha : ChainMap.comp (mapChainMap π f) (mapChainMap π g) =
          ChainMap.comp (mapChainMap π f) (ChainMap.comp (ChainMap.id _) (mapChainMap π g)) := by
        rw [chainMap_id_comp]
      rw [ha]
      have hb := htpy_comp_left (mapChainMap π f) (htpy_comp_right (mapChainMap π g) ih)
      have hz : ChainMap.comp (mapChainMap π f) (ChainMap.comp (ChainMap.zero _ _) (mapChainMap π g)) =
          ChainMap.zero _ _ := chainMap_ext fun _ => by
        dsimp only [ChainMap.comp, ChainMap.zero]
        rw [(quotAddCat B S).zero_comp, (quotAddCat B S).comp_zero]
      exact htpy_trans hb (by rw [hz]; exact htpy_refl _)
    exact htpy_trans (htpy_symm hfg') h0
  | shift _ ih => exact contractible_shift ih
  | @unshift X _ ih =>
    have heq : mapComplex π (unshiftComplex X) = unshiftComplex (mapComplex π X) := by
      rcases X with ⟨obj, d, d_sq, lo, hi, vlo, vhi⟩
      dsimp only [mapComplex, unshiftComplex, π, quotAddFunctor]
      congr 1
      funext n
      have hgen : ∀ (m : Int) (hm : n - 1 + 1 = m),
          Quot.mk (IdealRel B S (obj (n - 1)) (obj m))
            (B.neg (cast (congrArg (fun k => B.Hom (obj (n - 1)) (obj k)) hm) (d (n - 1)))) =
          (quotAddCat B S).neg
            (cast (congrArg (fun k => (quotAddCat B S).Hom (obj (n - 1)) (obj k)) hm)
              (Quot.mk (IdealRel B S (obj (n - 1)) (obj (n - 1 + 1))) (d (n - 1)))) := by
        intro m hm; subst hm; rfl
      exact hgen (n + 1 - 1) (by omega)
    rw [heq]
    exact contractible_unshift ih
  | cone f _ _ ihX ihY => exact contractible_cone (mapChainMap π f) ihX ihY

/-- Part 3(b): Additive quotient `Q = B/[S]`, exact kernel functor `π`, and comparison map `Φ_S`. -/
private theorem part3_quotient_functor (B : AddCat) (S : B.Obj → Prop) :
    let N_S := thickGenSubcat B (fun C => ∃ s, S s ∧ C = deg0Complex B s)
    ∃ (Q : AddCat) (π : AddFunctor B Q),
      (∀ (X Y : B.Obj) (f : B.Hom X Y), π.map f = Q.zero (π.obj X) (π.obj Y) ↔ IdealS B S X Y f) ∧
      ∃ Φ : ∀ {X Y : BComplex B}, VerdierHom N_S X Y → KbHom (mapComplex π X) (mapComplex π Y),
        ∀ {X Y : BComplex B} (hId : InW N_S (ChainMap.id X)) (f : ChainMap X Y),
          Φ (locRoof N_S hId f) = kbMk (mapChainMap π f) := by
  intro N_S
  refine ⟨quotAddCat B S, quotAddFunctor B S, quotAddFunctor_ker B S, ?_⟩
  let F : KbFunctor B (kbPlainCat (quotAddCat B S)) := kbMapFunctor (quotAddFunctor B S)
  have hInv : ∀ {X Y : BComplex B} (s : ChainMap X Y), InW N_S s → IsCatIso (F.map s) := by
    intro X Y s hs
    have hC : Contractible (mappingCone (mapChainMap (quotAddFunctor B S) s)) :=
      contractible_mapComplex_NS B S hs
    rcases isHomotopyEquiv_of_cone_contractible (mapChainMap (quotAddFunctor B S) s) hC with
      ⟨g, hgs, hsg⟩
    exact ⟨kbMk g, Quot.sound hgs, Quot.sound hsg⟩
  rcases part1_universal N_S (kbPlainCat (quotAddCat B S)) F hInv with ⟨Φ, hΦ, _⟩
  refine ⟨@Φ, ?_⟩
  intro X Y hId f
  have h := hΦ ⟨X, ChainMap.id X, hId, f⟩
  rw [F.map_id, (kbPlainCat (quotAddCat B S)).comp_id] at h
  exact h


/-! ## Section 4: Concrete Non-Degenerate Separation on `Rep_ℤ(A_2)` with `S = {P₁}` -/

/-- Finite sum over `Fin n` in `Int`. -/
private def finSum : ∀ n : Nat, (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

private theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [finSum]; rw [ih]; omega

private theorem finSum_add (n : Nat) (f g : Fin n → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [finSum]; rw [ih]; omega

private theorem finSum_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => dsimp only [finSum]; exact (Int.mul_zero c).symm
  | succ n ih => dsimp only [finSum]; rw [ih, Int.mul_add]

private theorem finSum_mul_right (n : Nat) (f : Fin n → Int) (c : Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => dsimp only [finSum]; exact (Int.zero_mul c).symm
  | succ n ih => dsimp only [finSum]; rw [ih, Int.add_mul]

private theorem finSum_comm (m n : Nat) (f : Fin m → Fin n → Int) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => dsimp only [finSum]; exact (finSum_zero n).symm
  | succ m ih =>
    dsimp only [finSum]
    rw [ih, ← finSum_add]

private theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  have heq : f = g := funext h
  rw [heq]

private theorem finSum_ite_eq {n : Nat} (k : Fin n) (f : Fin n → Int) :
    finSum n (fun i => if i = k then f i else 0) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    dsimp only [finSum]
    by_cases hk : k.1 < n
    · have hne : Fin.last n ≠ k := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      rw [if_neg hne, Int.add_zero]
      have hcongr : finSum n (fun i : Fin n => if i.castSucc = k then f i.castSucc else 0) =
          finSum n (fun i : Fin n => if i = ⟨k.1, hk⟩ then f i.castSucc else 0) :=
        finSum_congr fun i => by
          by_cases hi : i.1 = k.1
          · have h1 : i.castSucc = k := Fin.ext hi
            have h2 : i = ⟨k.1, hk⟩ := Fin.ext hi
            rw [if_pos h1, if_pos h2]
          · have h1 : i.castSucc ≠ k := fun h => hi (congrArg Fin.val h)
            have h2 : i ≠ ⟨k.1, hk⟩ := fun h => hi (congrArg Fin.val h)
            rw [if_neg h1, if_neg h2]
      rw [hcongr, ih ⟨k.1, hk⟩ (fun i => f i.castSucc)]
      have heq : (⟨k.1, hk⟩ : Fin n).castSucc = k := Fin.ext rfl
      rw [heq]
    · have hkeq : k = Fin.last n := Fin.ext (by dsimp [Fin.last]; omega)
      subst hkeq
      rw [if_pos rfl]
      have hz : finSum n (fun i : Fin n => if i.castSucc = Fin.last n then f i.castSucc else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0) (fun i => by
          have hne : i.castSucc ≠ Fin.last n := fun h => by
            have := congrArg Fin.val h; dsimp [Fin.castSucc, Fin.last] at this; omega
          rw [if_neg hne])]
        exact finSum_zero n
      rw [hz, Int.zero_add]

private theorem finSum_ite_val {n : Nat} (k : Fin n) (f : Fin n → Int) :
    finSum n (fun i => if i.1 = k.1 then f i else 0) = f k := by
  rw [finSum_congr (g := fun i => if i = k then f i else 0) (fun i => by
    by_cases h : i = k
    · subst h; rw [if_pos rfl, if_pos rfl]
    · have hv : i.1 ≠ k.1 := fun hv => h (Fin.ext hv)
      rw [if_neg hv, if_neg h])]
  exact finSum_ite_eq k f

private theorem finSum_split (m n : Nat) (f : Fin (m + n) → Int) :
    finSum (m + n) f =
    finSum m (fun i => f ⟨i.1, by omega⟩) + finSum n (fun j => f ⟨m + j.1, by omega⟩) := by
  induction n with
  | zero =>
    dsimp only [finSum]
    rw [Int.add_zero]
    exact finSum_congr fun _ => rfl
  | succ n ih =>
    have hstep : finSum (m + (n + 1)) f =
        finSum (m + n) (fun i => f i.castSucc) + f (Fin.last (m + n)) := rfl
    rw [hstep, ih (fun k => f k.castSucc)]
    dsimp only [finSum]
    rw [Int.add_assoc]
    rfl

/-- Additive category `FreeAb` of finitely generated free abelian groups `ℤ^n`. -/
private def FreeAb : AddCat where
  Obj := Nat
  Hom m n := Fin n → Fin m → Int
  id n := fun i j => if i = j then 1 else 0
  comp A B := fun i k => finSum _ (fun j => A i j * B j k)
  id_comp f := funext fun i => funext fun k => by
    dsimp only
    rw [finSum_congr (g := fun j => if j = i then f j k else 0) (fun j => by
      by_cases h : j = i
      · subst h; rw [if_pos rfl, if_pos rfl, Int.one_mul]
      · have h' : i ≠ j := fun h' => h h'.symm
        rw [if_neg h', if_neg h, Int.zero_mul])]
    exact finSum_ite_eq i (fun j => f j k)
  comp_id f := funext fun i => funext fun k => by
    dsimp only
    rw [finSum_congr (g := fun j => if j = k then f i j else 0) (fun j => by
      by_cases h : j = k
      · subst h; rw [if_pos rfl, if_pos rfl, Int.mul_one]
      · rw [if_neg h, if_neg h, Int.mul_zero])]
    exact finSum_ite_eq k (fun j => f i j)
  comp_assoc A B C := funext fun i => funext fun l => by
    dsimp only
    calc
      finSum _ (fun j => A i j * finSum _ (fun k => B j k * C k l))
          = finSum _ (fun j => finSum _ (fun k => A i j * (B j k * C k l))) :=
            finSum_congr fun j => (finSum_mul_left _ _ _).symm
      _ = finSum _ (fun k => finSum _ (fun j => A i j * (B j k * C k l))) := finSum_comm _ _ _
      _ = finSum _ (fun k => finSum _ (fun j => (A i j * B j k) * C k l)) :=
            finSum_congr fun k => finSum_congr fun j => (Int.mul_assoc _ _ _).symm
      _ = finSum _ (fun k => finSum _ (fun j => A i j * B j k) * C k l) :=
            finSum_congr fun k => finSum_mul_right _ _ _
  zero _ _ := fun _ _ => 0
  add f g := fun i j => f i j + g i j
  neg f := fun i j => -f i j
  add_assoc f g h := funext fun i => funext fun j => Int.add_assoc _ _ _
  zero_add f := funext fun i => funext fun j => Int.zero_add _
  add_left_neg f := funext fun i => funext fun j => Int.add_left_neg _
  add_comm f g := funext fun i => funext fun j => Int.add_comm _ _
  comp_add A B C := funext fun i => funext fun k => by
    dsimp only
    rw [finSum_congr (g := fun j => A i j * B j k + A i j * C j k) (fun j => Int.mul_add _ _ _)]
    exact finSum_add _ _ _
  add_comp A B C := funext fun i => funext fun k => by
    dsimp only
    rw [finSum_congr (g := fun j => A i j * C j k + B i j * C j k) (fun j => Int.add_mul _ _ _)]
    exact finSum_add _ _ _
  comp_zero A := funext fun i => funext fun k => by
    dsimp only
    rw [finSum_congr (g := fun _ => 0) (fun j => Int.mul_zero _)]
    exact finSum_zero _
  zero_comp A := funext fun i => funext fun k => by
    dsimp only
    rw [finSum_congr (g := fun _ => 0) (fun j => Int.zero_mul _)]
    exact finSum_zero _
  zeroObj := 0
  id_zeroObj := funext fun i => Fin.elim0 i
  biprod m n := m + n
  inl m n := fun i j => if i.1 = j.1 then 1 else 0
  inr m n := fun i j => if i.1 = m + j.1 then 1 else 0
  fst m n := fun i j => if i.1 = j.1 then 1 else 0
  snd m n := fun i j => if m + i.1 = j.1 then 1 else 0
  fst_inl m n := funext fun i => funext fun k => by
    dsimp only
    rw [finSum_split]
    have h2 : finSum n (fun j : Fin n =>
        (if i.1 = m + j.1 then (1 : Int) else 0) * (if m + j.1 = k.1 then 1 else 0)) = 0 := by
      rw [finSum_congr (g := fun _ => 0) (fun j => by
        have hne : i.1 ≠ m + j.1 := by omega
        rw [if_neg hne, Int.zero_mul])]
      exact finSum_zero n
    rw [h2, Int.add_zero]
    rw [finSum_congr (g := fun j : Fin m => if j.1 = i.1 then (if j.1 = k.1 then (1 : Int) else 0) else 0)
      (fun j => by
        by_cases h : j.1 = i.1
        · rw [if_pos h.symm, if_pos h, Int.one_mul]
        · rw [if_neg (Ne.symm h), if_neg h, Int.zero_mul])]
    rw [finSum_ite_val i]
    by_cases h : i = k
    · subst h; rw [if_pos rfl, if_pos rfl]
    · have hv : i.1 ≠ k.1 := fun hv => h (Fin.ext hv)
      rw [if_neg hv, if_neg h]
  snd_inr m n := funext fun i => funext fun k => by
    dsimp only
    rw [finSum_split]
    have h1 : finSum m (fun j : Fin m =>
        (if m + i.1 = j.1 then (1 : Int) else 0) * (if j.1 = m + k.1 then 1 else 0)) = 0 := by
      rw [finSum_congr (g := fun _ => 0) (fun j => by
        have hne : m + i.1 ≠ j.1 := by omega
        rw [if_neg hne, Int.zero_mul])]
      exact finSum_zero m
    rw [h1, Int.zero_add]
    rw [finSum_congr (g := fun j : Fin n => if j.1 = i.1 then (if j.1 = k.1 then (1 : Int) else 0) else 0)
      (fun j => by
        by_cases h : j.1 = i.1
        · have h1' : m + i.1 = m + j.1 := by omega
          rw [if_pos h1', if_pos h, Int.one_mul]
          by_cases hk : j.1 = k.1
          · rw [if_pos (by omega : m + j.1 = m + k.1), if_pos hk]
          · rw [if_neg (by omega : m + j.1 ≠ m + k.1), if_neg hk]
        · rw [if_neg (by omega : m + i.1 ≠ m + j.1), if_neg h, Int.zero_mul])]
    rw [finSum_ite_val i]
    by_cases h : i = k
    · subst h; rw [if_pos rfl, if_pos rfl]
    · have hv : i.1 ≠ k.1 := fun hv => h (Fin.ext hv)
      rw [if_neg hv, if_neg h]
  fst_inr m n := funext fun i => funext fun k => by
    dsimp only
    rw [finSum_congr (g := fun _ => 0) (fun j => by
      by_cases h : i.1 = j.1
      · rw [if_pos h, if_neg (by omega : j.1 ≠ m + k.1), Int.mul_zero]
      · rw [if_neg h, Int.zero_mul])]
    exact finSum_zero (m + n)
  snd_inl m n := funext fun i => funext fun k => by
    dsimp only
    rw [finSum_congr (g := fun _ => 0) (fun j => by
      by_cases h : m + i.1 = j.1
      · rw [if_pos h, if_neg (by omega : j.1 ≠ k.1), Int.mul_zero]
      · rw [if_neg h, Int.zero_mul])]
    exact finSum_zero (m + n)
  biprod_id m n := funext fun i => funext fun k => by
    dsimp only
    by_cases hi : i.1 < m
    · have h2 : finSum n (fun j : Fin n =>
          (if i.1 = m + j.1 then (1 : Int) else 0) * (if m + j.1 = k.1 then 1 else 0)) = 0 := by
        rw [finSum_congr (g := fun _ => 0) (fun j => by
          rw [if_neg (by omega : i.1 ≠ m + j.1), Int.zero_mul])]
        exact finSum_zero n
      rw [h2, Int.add_zero]
      rw [finSum_congr (g := fun j : Fin m => if j.1 = i.1 then (if j.1 = k.1 then (1 : Int) else 0) else 0)
        (fun j => by
          by_cases h : j.1 = i.1
          · rw [if_pos h.symm, if_pos h, Int.one_mul]
          · rw [if_neg (Ne.symm h), if_neg h, Int.zero_mul])]
      rw [finSum_ite_val ⟨i.1, hi⟩]
      by_cases h : i = k
      · subst h; rw [if_pos rfl, if_pos rfl]
      · have hv : i.1 ≠ k.1 := fun hv => h (Fin.ext hv)
        rw [if_neg hv, if_neg h]
    · have h1 : finSum m (fun j : Fin m =>
          (if i.1 = j.1 then (1 : Int) else 0) * (if j.1 = k.1 then 1 else 0)) = 0 := by
        rw [finSum_congr (g := fun _ => 0) (fun j => by
          rw [if_neg (by omega : i.1 ≠ j.1), Int.zero_mul])]
        exact finSum_zero m
      rw [h1, Int.zero_add]
      have hi' : i.1 - m < n := by omega
      rw [finSum_congr (g := fun j : Fin n => if j.1 = i.1 - m then (if m + j.1 = k.1 then (1 : Int) else 0) else 0)
        (fun j => by
          by_cases h : j.1 = i.1 - m
          · rw [if_pos (by omega : i.1 = m + j.1), if_pos h, Int.one_mul]
          · rw [if_neg (by omega : i.1 ≠ m + j.1), if_neg h, Int.zero_mul])]
      rw [finSum_ite_val ⟨i.1 - m, hi'⟩]
      by_cases h : i = k
      · subst h
        rw [if_pos (by omega : m + (i.1 - m) = i.1), if_pos rfl]
      · have hmk : m + (i.1 - m) ≠ k.1 := fun hmk => h (Fin.ext (by omega))
        rw [if_neg hmk, if_neg h]

/-- Arrow category objects over an additive category `A`: pairs `(n1, n2)` with `φ : n1 → n2`. -/
private structure ArrowObj (A : AddCat) where
  n1 : A.Obj
  n2 : A.Obj
  φ : A.Hom n1 n2

/-- Arrow category morphisms over `A`: commuting squares `(f1, f2)`. -/
private structure ArrowHom {A : AddCat} (X Y : ArrowObj A) where
  f1 : A.Hom X.n1 Y.n1
  f2 : A.Hom X.n2 Y.n2
  comm : A.comp Y.φ f1 = A.comp f2 X.φ

private theorem arrowHom_ext {A : AddCat} {X Y : ArrowObj A} {f g : ArrowHom X Y}
    (h1 : f.f1 = g.f1) (h2 : f.f2 = g.f2) : f = g := by
  cases f; cases g; dsimp at h1 h2; subst h1; subst h2; rfl

/-- The additive arrow category `Rep_A(A_2)` over an arbitrary additive category `A`. -/
private def ArrowCat (A : AddCat) : AddCat where
  Obj := ArrowObj A
  Hom := ArrowHom
  id X := ⟨A.id X.n1, A.id X.n2, by rw [A.comp_id, A.id_comp]⟩
  comp g f := ⟨A.comp g.f1 f.f1, A.comp g.f2 f.f2, by
    rw [A.comp_assoc, g.comm, ← A.comp_assoc, f.comm, A.comp_assoc]⟩
  id_comp f := arrowHom_ext (A.id_comp f.f1) (A.id_comp f.f2)
  comp_id f := arrowHom_ext (A.comp_id f.f1) (A.comp_id f.f2)
  comp_assoc h g f := arrowHom_ext (A.comp_assoc h.f1 g.f1 f.f1) (A.comp_assoc h.f2 g.f2 f.f2)
  zero X Y := ⟨A.zero X.n1 Y.n1, A.zero X.n2 Y.n2, by rw [A.comp_zero, A.zero_comp]⟩
  add f g := ⟨A.add f.f1 g.f1, A.add f.f2 g.f2, by
    rw [A.comp_add, A.add_comp, f.comm, g.comm]⟩
  neg f := ⟨A.neg f.f1, A.neg f.f2, by
    rw [comp_neg A, neg_comp A, f.comm]⟩
  add_assoc f g h := arrowHom_ext (A.add_assoc f.f1 g.f1 h.f1) (A.add_assoc f.f2 g.f2 h.f2)
  zero_add f := arrowHom_ext (A.zero_add f.f1) (A.zero_add f.f2)
  add_left_neg f := arrowHom_ext (A.add_left_neg f.f1) (A.add_left_neg f.f2)
  add_comm f g := arrowHom_ext (A.add_comm f.f1 g.f1) (A.add_comm f.f2 g.f2)
  comp_add h f g := arrowHom_ext (A.comp_add h.f1 f.f1 g.f1) (A.comp_add h.f2 f.f2 g.f2)
  add_comp f g h := arrowHom_ext (A.add_comp f.f1 g.f1 h.f1) (A.add_comp f.f2 g.f2 h.f2)
  comp_zero f := arrowHom_ext (A.comp_zero f.f1) (A.comp_zero f.f2)
  zero_comp f := arrowHom_ext (A.zero_comp f.f1) (A.zero_comp f.f2)
  zeroObj := ⟨A.zeroObj, A.zeroObj, A.zero A.zeroObj A.zeroObj⟩
  id_zeroObj := arrowHom_ext A.id_zeroObj A.id_zeroObj
  biprod X Y := ⟨A.biprod X.n1 Y.n1, A.biprod X.n2 Y.n2,
    A.add
      (A.comp (A.inl X.n2 Y.n2) (A.comp X.φ (A.fst X.n1 Y.n1)))
      (A.comp (A.inr X.n2 Y.n2) (A.comp Y.φ (A.snd X.n1 Y.n1)))⟩
  inl X Y := ⟨A.inl X.n1 Y.n1, A.inl X.n2 Y.n2, by
    rw [A.add_comp, ← A.comp_assoc, ← A.comp_assoc, A.fst_inl, A.comp_id,
      ← A.comp_assoc, ← A.comp_assoc, A.snd_inl, A.comp_zero, A.comp_zero, add_zero A]⟩
  inr X Y := ⟨A.inr X.n1 Y.n1, A.inr X.n2 Y.n2, by
    rw [A.add_comp, ← A.comp_assoc, ← A.comp_assoc, A.fst_inr, A.comp_zero,
      A.comp_zero, A.zero_add, ← A.comp_assoc, ← A.comp_assoc, A.snd_inr, A.comp_id]⟩
  fst X Y := ⟨A.fst X.n1 Y.n1, A.fst X.n2 Y.n2, by
    rw [A.comp_add, fst_inl_comp, fst_inr_comp, add_zero A]⟩
  snd X Y := ⟨A.snd X.n1 Y.n1, A.snd X.n2 Y.n2, by
    rw [A.comp_add, snd_inl_comp, snd_inr_comp, A.zero_add]⟩
  fst_inl X Y := arrowHom_ext (A.fst_inl X.n1 Y.n1) (A.fst_inl X.n2 Y.n2)
  snd_inr X Y := arrowHom_ext (A.snd_inr X.n1 Y.n1) (A.snd_inr X.n2 Y.n2)
  fst_inr X Y := arrowHom_ext (A.fst_inr X.n1 Y.n1) (A.fst_inr X.n2 Y.n2)
  snd_inl X Y := arrowHom_ext (A.snd_inl X.n1 Y.n1) (A.snd_inl X.n2 Y.n2)
  biprod_id X Y := arrowHom_ext (A.biprod_id X.n1 Y.n1) (A.biprod_id X.n2 Y.n2)

private abbrev fa0 : FreeAb.Obj := (0 : Nat)
private abbrev fa1 : FreeAb.Obj := (1 : Nat)
private abbrev RepA2 : AddCat := ArrowCat FreeAb

private def repP1 : RepA2.Obj := ⟨fa1, fa1, FreeAb.id fa1⟩
private def repS1 : RepA2.Obj := ⟨fa1, fa0, FreeAb.zero fa1 fa0⟩
private def repS2 : RepA2.Obj := ⟨fa0, fa1, FreeAb.zero fa0 fa1⟩

private theorem repP1_nonzero : RepA2.id repP1 ≠ RepA2.zero repP1 repP1 := by
  intro h
  have h1 : (RepA2.id repP1).f1 = (RepA2.zero repP1 repP1).f1 := congrArg ArrowHom.f1 h
  dsimp [RepA2, ArrowCat, FreeAb, repP1, fa1] at h1
  have h2 := congrArg (fun m => m ⟨0, by omega⟩ ⟨0, by omega⟩) h1
  dsimp at h2
  omega

private theorem repS1_nonzero : RepA2.id repS1 ≠ RepA2.zero repS1 repS1 := by
  intro h
  have h1 : (RepA2.id repS1).f1 = (RepA2.zero repS1 repS1).f1 := congrArg ArrowHom.f1 h
  dsimp [RepA2, ArrowCat, FreeAb, repS1, fa1] at h1
  have h2 := congrArg (fun m => m ⟨0, by omega⟩ ⟨0, by omega⟩) h1
  dsimp at h2
  omega

private theorem repS2_nonzero : RepA2.id repS2 ≠ RepA2.zero repS2 repS2 := by
  intro h
  have h1 : (RepA2.id repS2).f2 = (RepA2.zero repS2 repS2).f2 := congrArg ArrowHom.f2 h
  dsimp [RepA2, ArrowCat, FreeAb, repS2, fa1] at h1
  have h2 := congrArg (fun m => m ⟨0, by omega⟩ ⟨0, by omega⟩) h1
  dsimp at h2
  omega

/-- Every morphism `repP1 → Y` with `Y.n1 = fa0` is zero. -/
private theorem repA2_hom_from_P1_zero {Y : RepA2.Obj} (hY : Y.n1 = fa0) (f : RepA2.Hom repP1 Y) :
    f = RepA2.zero repP1 Y := by
  have hf1 : f.f1 = FreeAb.zero fa1 Y.n1 := by
    have hZ : FreeAb.id Y.n1 = FreeAb.zero Y.n1 Y.n1 := by rw [hY]; exact FreeAb.id_zeroObj
    exact zeroObj_hom_eq_right FreeAb hZ f.f1
  apply arrowHom_ext hf1
  have hc := f.comm
  dsimp only [repP1] at hc
  rw [FreeAb.comp_id, hf1, FreeAb.comp_zero] at hc
  exact hc.symm

/-- Every morphism `X → repP1` with `X.n2 = fa0` is zero. -/
private theorem repA2_hom_to_P1_zero {X : RepA2.Obj} (hX : X.n2 = fa0) (f : RepA2.Hom X repP1) :
    f = RepA2.zero X repP1 := by
  have hf2 : f.f2 = FreeAb.zero X.n2 fa1 := by
    have hZ : FreeAb.id X.n2 = FreeAb.zero X.n2 X.n2 := by rw [hX]; exact FreeAb.id_zeroObj
    exact zeroObj_hom_eq FreeAb hZ f.f2
  apply arrowHom_ext _ hf2
  have hc := f.comm
  dsimp only [repP1] at hc
  rw [FreeAb.id_comp, hf2, FreeAb.zero_comp] at hc
  exact hc

/-- `shiftComplex` functor on chain maps. -/
private def shiftMap {B : AddCat} {X Y : BComplex B} (f : ChainMap X Y) :
    ChainMap (shiftComplex X) (shiftComplex Y) where
  f n := f.f (n + 1)
  comm n := by
    dsimp only [shiftComplex]
    rw [neg_comp, comp_neg, f.comm (n + 1)]

private theorem shiftMap_comp {B : AddCat} {X Y Z : BComplex B} (g : ChainMap Y Z) (f : ChainMap X Y) :
    shiftMap (ChainMap.comp g f) = ChainMap.comp (shiftMap g) (shiftMap f) :=
  chainMap_ext fun _ => rfl

private theorem shiftMap_htpy_zero {B : AddCat} {X Y : BComplex B} {f : ChainMap X Y}
    (h : ChainHomotopy f (ChainMap.zero X Y)) :
    ChainHomotopy (shiftMap f) (ChainMap.zero (shiftComplex X) (shiftComplex Y)) := by
  rcases h with ⟨k, hk⟩
  refine ⟨fun n => B.neg (k (n + 1)), fun n => ?_⟩
  dsimp only [shiftMap, ChainMap.zero, shiftComplex]
  rw [neg_comp, comp_neg, neg_neg, neg_comp, comp_neg, neg_neg]
  exact hk (n + 1)

/-- `unshiftComplex` functor on chain maps. -/
private def unshiftMap {B : AddCat} {X Y : BComplex B} (f : ChainMap X Y) :
    ChainMap (unshiftComplex X) (unshiftComplex Y) where
  f n := f.f (n - 1)
  comm n := by
    have hgen : ∀ (m : Int) (hm : n - 1 + 1 = m),
        B.comp (B.neg (cast (congrArg (fun k => B.Hom (Y.obj (n - 1)) (Y.obj k)) hm) (Y.d (n - 1)))) (f.f (n - 1)) =
        B.comp (f.f m) (B.neg (cast (congrArg (fun k => B.Hom (X.obj (n - 1)) (X.obj k)) hm) (X.d (n - 1)))) := by
      intro m hm; subst hm; dsimp only [cast]; rw [neg_comp, comp_neg, f.comm (n - 1)]
    dsimp only [unshiftComplex]
    exact hgen (n + 1 - 1) (by omega)

private theorem unshiftMap_comp {B : AddCat} {X Y Z : BComplex B} (g : ChainMap Y Z) (f : ChainMap X Y) :
    unshiftMap (ChainMap.comp g f) = ChainMap.comp (unshiftMap g) (unshiftMap f) :=
  chainMap_ext fun _ => rfl

private theorem unshiftMap_htpy_zero {B : AddCat} {X Y : BComplex B} {f : ChainMap X Y}
    (h : ChainHomotopy f (ChainMap.zero X Y)) :
    ChainHomotopy (unshiftMap f) (ChainMap.zero (unshiftComplex X) (unshiftComplex Y)) := by
  rcases h with ⟨k, hk⟩
  refine ⟨fun n => B.neg (cast (congrArg (fun m => B.Hom (X.obj m) (Y.obj (n - 1))) (by omega : n - 1 + 1 = n + 1 - 1))
    (k (n - 1))), fun n => ?_⟩
  dsimp only [unshiftMap, ChainMap.zero, unshiftComplex]
  have hstep : ∀ (m1 m2 : Int) (h1 : n - 1 + 1 = m1) (h2 : m1 + 1 = m2),
      f.f m1 = B.add (B.zero (X.obj m1) (Y.obj m1))
        (B.add
          (B.comp (B.neg (cast (congrArg (fun a => B.Hom (Y.obj (n - 1)) (Y.obj a)) h1) (Y.d (n - 1))))
            (B.neg (cast (congrArg (fun a => B.Hom (X.obj a) (Y.obj (n - 1))) h1) (k (n - 1)))))
          (B.comp (B.neg (cast (congrArg (fun a => B.Hom (X.obj a) (Y.obj m1)) h2) (k m1)))
            (B.neg (cast (congrArg (fun a => B.Hom (X.obj m1) (X.obj a)) h2) (X.d m1))))) := by
    intro m1 m2 h1 h2; subst h1; subst h2; dsimp only [cast]
    have hhk := hk (n - 1)
    dsimp only [ChainMap.zero] at hhk
    rw [neg_comp, comp_neg, neg_neg, neg_comp, comp_neg, neg_neg]
    exact hhk
  exact hstep (n + 1 - 1) (n + 1 + 1 - 1) (by omega) (by omega)

/-- Canonical isomorphism `shiftComplex (unshiftComplex C) ≅ C`. -/
private def shiftUnshiftFwd {B : AddCat} (C : BComplex B) :
    ChainMap (shiftComplex (unshiftComplex C)) C where
  f n := cast (congrArg (fun m => B.Hom (C.obj m) (C.obj n)) (by omega : n = n + 1 - 1)) (B.id (C.obj n))
  comm n := by
    have hgen : ∀ (m1 m2 : Int) (h1 : n = m1) (h2 : n + 1 = m2) (h12 : m1 + 1 = m2),
        B.comp (C.d n) (cast (congrArg (fun a => B.Hom (C.obj a) (C.obj n)) h1) (B.id (C.obj n))) =
        B.comp (cast (congrArg (fun a => B.Hom (C.obj a) (C.obj (n + 1))) h2) (B.id (C.obj (n + 1))))
          (B.neg (B.neg (cast (congrArg (fun a => B.Hom (C.obj m1) (C.obj a)) h12) (C.d m1)))) := by
      intro m1 m2 h1 h2 h12; subst h1; subst h2; dsimp only [cast]
      rw [neg_neg, B.comp_id, B.id_comp]
    dsimp only [shiftComplex, unshiftComplex]
    exact hgen (n + 1 - 1) (n + 1 + 1 - 1) (by omega) (by omega) (by omega)

private def shiftUnshiftBwd {B : AddCat} (C : BComplex B) :
    ChainMap C (shiftComplex (unshiftComplex C)) where
  f n := cast (congrArg (fun m => B.Hom (C.obj n) (C.obj m)) (by omega : n = n + 1 - 1)) (B.id (C.obj n))
  comm n := by
    have hgen : ∀ (m1 m2 : Int) (h1 : n = m1) (h2 : n + 1 = m2) (h12 : m1 + 1 = m2),
        B.comp (B.neg (B.neg (cast (congrArg (fun a => B.Hom (C.obj m1) (C.obj a)) h12) (C.d m1))))
          (cast (congrArg (fun a => B.Hom (C.obj n) (C.obj a)) h1) (B.id (C.obj n))) =
        B.comp (cast (congrArg (fun a => B.Hom (C.obj (n + 1)) (C.obj a)) h2) (B.id (C.obj (n + 1)))) (C.d n) := by
      intro m1 m2 h1 h2 h12; subst h1; subst h2; dsimp only [cast]
      rw [neg_neg, B.comp_id, B.id_comp]
    dsimp only [shiftComplex, unshiftComplex]
    exact hgen (n + 1 - 1) (n + 1 + 1 - 1) (by omega) (by omega) (by omega)

/-- Canonical isomorphism `unshiftComplex (shiftComplex C) ≅ C`. -/
private def unshiftShiftFwd {B : AddCat} (C : BComplex B) :
    ChainMap (unshiftComplex (shiftComplex C)) C where
  f n := cast (congrArg (fun m => B.Hom (C.obj m) (C.obj n)) (by omega : n = n - 1 + 1)) (B.id (C.obj n))
  comm n := by
    dsimp only [unshiftComplex, shiftComplex]
    have hstep : ∀ (m0 m1 : Int) (hm : m0 + 1 = m1) (h0 : n = m0 + 1) (h2 : n + 1 = m1 + 1),
        B.comp (C.d n) (cast (congrArg (fun a => B.Hom (C.obj a) (C.obj n)) h0) (B.id (C.obj n))) =
        B.comp (cast (congrArg (fun a => B.Hom (C.obj a) (C.obj (n + 1))) h2) (B.id (C.obj (n + 1))))
          (B.neg (cast (congrArg (fun a => B.Hom (C.obj (m0 + 1)) (C.obj (a + 1))) hm) (B.neg (C.d (m0 + 1))))) := by
      intro m0 m1 hm h0 h2; subst hm; subst h0; dsimp only [cast]; rw [neg_neg, B.comp_id, B.id_comp]
    exact hstep (n - 1) (n + 1 - 1) (by omega) (by omega) (by omega)

private def unshiftShiftBwd {B : AddCat} (C : BComplex B) :
    ChainMap C (unshiftComplex (shiftComplex C)) where
  f n := cast (congrArg (fun m => B.Hom (C.obj n) (C.obj m)) (by omega : n = n - 1 + 1)) (B.id (C.obj n))
  comm n := by
    dsimp only [unshiftComplex, shiftComplex]
    have hstep : ∀ (m0 m1 : Int) (hm : m0 + 1 = m1) (h0 : n = m0 + 1) (h2 : n + 1 = m1 + 1),
        B.comp (B.neg (cast (congrArg (fun a => B.Hom (C.obj (m0 + 1)) (C.obj (a + 1))) hm) (B.neg (C.d (m0 + 1)))))
          (cast (congrArg (fun a => B.Hom (C.obj n) (C.obj a)) h0) (B.id (C.obj n))) =
        B.comp (cast (congrArg (fun a => B.Hom (C.obj (n + 1)) (C.obj a)) h2) (B.id (C.obj (n + 1))))
          (C.d n) := by
      intro m0 m1 hm h0 h2; subst hm; subst h0; dsimp only [cast]; rw [neg_neg, B.comp_id, B.id_comp]
    exact hstep (n - 1) (n + 1 - 1) (by omega) (by omega) (by omega)

private theorem shift_unshift_natural {B : AddCat} {X Y : BComplex B} (f : ChainMap X Y) :
    ChainMap.comp (shiftUnshiftFwd Y) (ChainMap.comp (shiftMap (unshiftMap f)) (shiftUnshiftBwd X)) = f :=
  chainMap_ext fun n => by
    have hgen : ∀ (m : Int) (hm : n = m),
        B.comp (cast (congrArg (fun k => B.Hom (Y.obj k) (Y.obj n)) hm) (B.id (Y.obj n)))
          (B.comp (f.f m) (cast (congrArg (fun k => B.Hom (X.obj n) (X.obj k)) hm) (B.id (X.obj n)))) =
        f.f n := by
      intro m hm; subst hm; dsimp only [cast]; rw [B.comp_id, B.id_comp]
    dsimp only [ChainMap.comp, shiftUnshiftFwd, shiftUnshiftBwd, shiftMap, unshiftMap, shiftComplex, unshiftComplex]
    exact hgen (n + 1 - 1) (by omega)

private theorem unshift_shift_natural {B : AddCat} {X Y : BComplex B} (f : ChainMap X Y) :
    ChainMap.comp (unshiftShiftFwd Y) (ChainMap.comp (unshiftMap (shiftMap f)) (unshiftShiftBwd X)) = f :=
  chainMap_ext fun n => by
    have hgen : ∀ (m : Int) (hm : n = m),
        B.comp (cast (congrArg (fun k => B.Hom (Y.obj k) (Y.obj n)) hm) (B.id (Y.obj n)))
          (B.comp (f.f m) (cast (congrArg (fun k => B.Hom (X.obj n) (X.obj k)) hm) (B.id (X.obj n)))) =
        f.f n := by
      intro m hm; subst hm; dsimp only [cast]; rw [B.comp_id, B.id_comp]
    dsimp only [ChainMap.comp, unshiftShiftFwd, unshiftShiftBwd, shiftMap, unshiftMap, shiftComplex, unshiftComplex]
    exact hgen (n - 1 + 1) (by omega)

private theorem unshiftShiftBwd_fwd {B : AddCat} (C : BComplex B) :
    ChainMap.comp (unshiftShiftBwd C) (unshiftShiftFwd C) = ChainMap.id (unshiftComplex (shiftComplex C)) :=
  chainMap_ext fun n => by
    have hgen : ∀ (m : Int) (hm : n = m),
        B.comp (cast (congrArg (fun k => B.Hom (C.obj n) (C.obj k)) hm) (B.id (C.obj n)))
          (cast (congrArg (fun k => B.Hom (C.obj k) (C.obj n)) hm) (B.id (C.obj n))) = B.id (C.obj m) := by
      intro m hm; subst hm; dsimp only [cast]; exact B.id_comp _
    dsimp only [ChainMap.comp, ChainMap.id, unshiftShiftBwd, unshiftShiftFwd, shiftComplex, unshiftComplex]
    exact hgen (n - 1 + 1) (by omega)

private theorem shiftUnshiftBwd_fwd {B : AddCat} (C : BComplex B) :
    ChainMap.comp (shiftUnshiftBwd C) (shiftUnshiftFwd C) = ChainMap.id (shiftComplex (unshiftComplex C)) :=
  chainMap_ext fun n => by
    have hgen : ∀ (m : Int) (hm : n = m),
        B.comp (cast (congrArg (fun k => B.Hom (C.obj n) (C.obj k)) hm) (B.id (C.obj n)))
          (cast (congrArg (fun k => B.Hom (C.obj k) (C.obj n)) hm) (B.id (C.obj n))) = B.id (C.obj m) := by
      intro m hm; subst hm; dsimp only [cast]; exact B.id_comp _
    dsimp only [ChainMap.comp, ChainMap.id, shiftUnshiftBwd, shiftUnshiftFwd, shiftComplex, unshiftComplex]
    exact hgen (n + 1 - 1) (by omega)

/-- Shift-adjunction on source: `f : shiftComplex M → Y` is null-homotopic if every `M → unshiftComplex Y` is. -/
private theorem htpy_zero_from_shift {B : AddCat} {M Y : BComplex B} (f : ChainMap (shiftComplex M) Y)
    (h : ∀ g : ChainMap M (unshiftComplex Y), ChainHomotopy g (ChainMap.zero M (unshiftComplex Y))) :
    ChainHomotopy f (ChainMap.zero (shiftComplex M) Y) := by
  have hf : f = ChainMap.comp (shiftUnshiftFwd Y)
      (ChainMap.comp (shiftMap (ChainMap.comp (unshiftMap f) (unshiftShiftBwd M)))
        (ChainMap.comp (shiftMap (unshiftShiftFwd M)) (shiftUnshiftBwd (shiftComplex M)))) := by
    rw [chainMap_comp_assoc (shiftMap (ChainMap.comp (unshiftMap f) (unshiftShiftBwd M))),
      ← shiftMap_comp, ← chainMap_comp_assoc (unshiftMap f), unshiftShiftBwd_fwd,
      chainMap_comp_id, shift_unshift_natural]
  rw [hf]
  have h1 := shiftMap_htpy_zero (h (ChainMap.comp (unshiftMap f) (unshiftShiftBwd M)))
  have hz : ChainMap.comp (shiftUnshiftFwd Y)
      (ChainMap.comp (ChainMap.zero _ _)
        (ChainMap.comp (shiftMap (unshiftShiftFwd M)) (shiftUnshiftBwd (shiftComplex M)))) =
      ChainMap.zero (shiftComplex M) Y :=
    chainMap_ext fun _ => by dsimp only [ChainMap.comp, ChainMap.zero]; rw [B.zero_comp, B.comp_zero]
  exact htpy_trans (htpy_comp_left _ (htpy_comp_right _ h1)) (by rw [hz]; exact htpy_refl _)

/-- Unshift-adjunction on source: `f : unshiftComplex M → Y` is null-homotopic if every `M → shiftComplex Y` is. -/
private theorem htpy_zero_from_unshift {B : AddCat} {M Y : BComplex B} (f : ChainMap (unshiftComplex M) Y)
    (h : ∀ g : ChainMap M (shiftComplex Y), ChainHomotopy g (ChainMap.zero M (shiftComplex Y))) :
    ChainHomotopy f (ChainMap.zero (unshiftComplex M) Y) := by
  have hf : f = ChainMap.comp (unshiftShiftFwd Y)
      (ChainMap.comp (unshiftMap (ChainMap.comp (shiftMap f) (shiftUnshiftBwd M)))
        (ChainMap.comp (unshiftMap (shiftUnshiftFwd M)) (unshiftShiftBwd (unshiftComplex M)))) := by
    rw [chainMap_comp_assoc (unshiftMap (ChainMap.comp (shiftMap f) (shiftUnshiftBwd M))),
      ← unshiftMap_comp, ← chainMap_comp_assoc (shiftMap f), shiftUnshiftBwd_fwd,
      chainMap_comp_id, unshift_shift_natural]
  rw [hf]
  have h1 := unshiftMap_htpy_zero (h (ChainMap.comp (shiftMap f) (shiftUnshiftBwd M)))
  have hz : ChainMap.comp (unshiftShiftFwd Y)
      (ChainMap.comp (ChainMap.zero _ _)
        (ChainMap.comp (unshiftMap (shiftUnshiftFwd M)) (unshiftShiftBwd (unshiftComplex M)))) =
      ChainMap.zero (unshiftComplex M) Y :=
    chainMap_ext fun _ => by dsimp only [ChainMap.comp, ChainMap.zero]; rw [B.zero_comp, B.comp_zero]
  exact htpy_trans (htpy_comp_left _ (htpy_comp_right _ h1)) (by rw [hz]; exact htpy_refl _)

/-- Shift-adjunction on target: `f : X → shiftComplex M` is null-homotopic if every `unshiftComplex X → M` is. -/
private theorem htpy_zero_to_shift {B : AddCat} {X M : BComplex B} (f : ChainMap X (shiftComplex M))
    (h : ∀ g : ChainMap (unshiftComplex X) M, ChainHomotopy g (ChainMap.zero (unshiftComplex X) M)) :
    ChainHomotopy f (ChainMap.zero X (shiftComplex M)) := by
  have hf : f = ChainMap.comp (ChainMap.comp (shiftUnshiftFwd (shiftComplex M)) (shiftMap (unshiftShiftBwd M)))
      (ChainMap.comp (shiftMap (ChainMap.comp (unshiftShiftFwd M) (unshiftMap f))) (shiftUnshiftBwd X)) := by
    rw [← chainMap_comp_assoc (shiftUnshiftFwd (shiftComplex M)),
      chainMap_comp_assoc (shiftMap (unshiftShiftBwd M)),
      ← shiftMap_comp, chainMap_comp_assoc (unshiftShiftBwd M), unshiftShiftBwd_fwd,
      chainMap_id_comp, shift_unshift_natural]
  rw [hf]
  have h1 := shiftMap_htpy_zero (h (ChainMap.comp (unshiftShiftFwd M) (unshiftMap f)))
  have hz : ChainMap.comp (ChainMap.comp (shiftUnshiftFwd (shiftComplex M)) (shiftMap (unshiftShiftBwd M)))
      (ChainMap.comp (ChainMap.zero _ _) (shiftUnshiftBwd X)) = ChainMap.zero X (shiftComplex M) :=
    chainMap_ext fun _ => by dsimp only [ChainMap.comp, ChainMap.zero]; rw [B.zero_comp, B.comp_zero]
  exact htpy_trans (htpy_comp_left _ (htpy_comp_right _ h1)) (by rw [hz]; exact htpy_refl _)

/-- Unshift-adjunction on target: `f : X → unshiftComplex M` is null-homotopic if every `shiftComplex X → M` is. -/
private theorem htpy_zero_to_unshift {B : AddCat} {X M : BComplex B} (f : ChainMap X (unshiftComplex M))
    (h : ∀ g : ChainMap (shiftComplex X) M, ChainHomotopy g (ChainMap.zero (shiftComplex X) M)) :
    ChainHomotopy f (ChainMap.zero X (unshiftComplex M)) := by
  have hf : f = ChainMap.comp (ChainMap.comp (unshiftShiftFwd (unshiftComplex M)) (unshiftMap (shiftUnshiftBwd M)))
      (ChainMap.comp (unshiftMap (ChainMap.comp (shiftUnshiftFwd M) (shiftMap f))) (unshiftShiftBwd X)) := by
    rw [← chainMap_comp_assoc (unshiftShiftFwd (unshiftComplex M)),
      chainMap_comp_assoc (unshiftMap (shiftUnshiftBwd M)),
      ← unshiftMap_comp, chainMap_comp_assoc (shiftUnshiftBwd M), shiftUnshiftBwd_fwd,
      chainMap_id_comp, unshift_shift_natural]
  rw [hf]
  have h1 := unshiftMap_htpy_zero (h (ChainMap.comp (shiftUnshiftFwd M) (shiftMap f)))
  have hz : ChainMap.comp (ChainMap.comp (unshiftShiftFwd (unshiftComplex M)) (unshiftMap (shiftUnshiftBwd M)))
      (ChainMap.comp (ChainMap.zero _ _) (unshiftShiftBwd X)) = ChainMap.zero X (unshiftComplex M) :=
    chainMap_ext fun _ => by dsimp only [ChainMap.comp, ChainMap.zero]; rw [B.zero_comp, B.comp_zero]
  exact htpy_trans (htpy_comp_left _ (htpy_comp_right _ h1)) (by rw [hz]; exact htpy_refl _)

/-- Projection `Cone(u) → U[1]`. -/
private def coneProj {B : AddCat} {U V : BComplex B} (u : ChainMap U V) :
    ChainMap (mappingCone u) (shiftComplex U) where
  f n := B.fst (U.obj (n + 1)) (V.obj n)
  comm n := by
    dsimp only [mappingCone, shiftComplex]
    apply biprod_ext_out <;>
      simp only [addcat_comp_assoc_symm, B.comp_add, fst_inl_comp, fst_inr_comp, B.zero_add, add_zero]

/-- Factoring a map `f : Cone(u) → Y` with `f ∘ coneInr u ≃ 0` through `coneProj u : Cone(u) → U[1]`. -/
private theorem cone_inr_zero_factor_proj {B : AddCat} {U V Y : BComplex B}
    (u : ChainMap U V) (f : ChainMap (mappingCone u) Y)
    (hInr : ChainHomotopy (ChainMap.comp f (coneInr u)) (ChainMap.zero V Y)) :
    ∃ g : ChainMap (shiftComplex U) Y, ChainHomotopy f (ChainMap.comp g (coneProj u)) := by
  rcases hInr with ⟨k, hk⟩
  let g : ChainMap (shiftComplex U) Y :=
    { f := fun n => B.add (B.comp (f.f n) (B.inl (U.obj (n + 1)) (V.obj n)))
        (B.neg (B.comp (k n) (u.f (n + 1))))
      comm := fun n => by
        have hfc : B.comp (Y.d n) (B.comp (f.f n) (B.inl (U.obj (n + 1)) (V.obj n))) =
            B.add (B.comp (f.f (n + 1)) (B.comp (B.inl (U.obj (n + 1 + 1)) (V.obj (n + 1))) (B.neg (U.d (n + 1)))))
              (B.comp (f.f (n + 1)) (B.comp (B.inr (U.obj (n + 1 + 1)) (V.obj (n + 1))) (u.f (n + 1)))) := by
          have h := congrArg (fun m => B.comp m (B.inl (U.obj (n + 1)) (V.obj n))) (f.comm n)
          dsimp only [mappingCone] at h
          simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, 
            B.fst_inl, B.snd_inl, B.comp_id, B.comp_zero, add_zero] at h
          exact h
        have hkn : B.comp (f.f (n + 1)) (B.inr (U.obj (n + 1 + 1)) (V.obj (n + 1))) =
            B.add (B.comp (Y.d n) (k n)) (B.comp (k (n + 1)) (V.d (n + 1))) := by
          have h := hk n
          dsimp only [ChainMap.comp, coneInr, ChainMap.zero] at h
          rw [B.zero_add] at h
          exact h
        dsimp only [shiftComplex]
        have h1 : B.comp (f.f (n + 1)) (B.comp (B.inr (U.obj (n + 1 + 1)) (V.obj (n + 1))) (u.f (n + 1))) =
            B.add (B.comp (Y.d n) (B.comp (k n) (u.f (n + 1))))
              (B.comp (B.comp (k (n + 1)) (u.f (n + 1 + 1))) (U.d (n + 1))) := by
          have h1a : B.comp (f.f (n + 1)) (B.comp (B.inr (U.obj (n + 1 + 1)) (V.obj (n + 1))) (u.f (n + 1))) =
              B.comp (B.comp (f.f (n + 1)) (B.inr (U.obj (n + 1 + 1)) (V.obj (n + 1)))) (u.f (n + 1)) :=
            B.comp_assoc _ _ _
          rw [h1a, hkn, B.add_comp, ← B.comp_assoc (Y.d n), ← B.comp_assoc (k (n + 1)),
            u.comm (n + 1), B.comp_assoc (k (n + 1))]
        rw [B.comp_add, B.add_comp, comp_neg, comp_neg, comp_neg, neg_comp, neg_neg,
          hfc, h1,
          B.add_assoc, B.add_comm (B.comp (Y.d n) (B.comp (k n) (u.f (n + 1)))),
          B.add_assoc, add_right_neg, add_zero]
        exact congrArg (fun x => B.add x _)
          ((B.comp_assoc (f.f (n + 1)) (B.inl (U.obj (n + 1 + 1)) (V.obj (n + 1)))
            (B.neg (U.d (n + 1)))).trans (comp_neg B _ _)) }
  refine ⟨g, fun n => B.comp (k n) (B.snd (U.obj (n + 1 + 1)) (V.obj (n + 1))), fun n => ?_⟩
  dsimp only [ChainMap.comp, coneProj, g, mappingCone, shiftComplex]
  have hkn : B.comp (f.f (n + 1)) (B.inr (U.obj (n + 1 + 1)) (V.obj (n + 1))) =
      B.add (B.comp (Y.d n) (k n)) (B.comp (k (n + 1)) (V.d (n + 1))) := by
    have h := hk n
    dsimp only [ChainMap.comp, coneInr, ChainMap.zero] at h
    rw [B.zero_add] at h
    exact h
  apply biprod_ext_out
  · simp only [B.add_comp, addcat_comp_assoc_symm, B.comp_add, snd_inl_comp, snd_inr_comp,
      B.fst_inl, B.snd_inl, B.comp_id, B.comp_zero, B.zero_add, add_zero, neg_comp, comp_neg, neg_zero]
    rw [B.add_assoc, B.add_left_neg, add_zero]
  · simp only [B.add_comp, addcat_comp_assoc_symm, B.comp_add, snd_inr_comp,
      B.fst_inr, B.snd_inr, B.comp_id, B.comp_zero, B.zero_add, neg_comp, comp_neg, neg_zero]
    exact hkn

/-- Lifting a map `f : X → Cone(u)` whose projection `coneProj u ∘ f ≃ 0` into `V`. -/
private theorem cone_proj_zero_lift_to_Y {B : AddCat} {U V X : BComplex B}
    (u : ChainMap U V) (f : ChainMap X (mappingCone u))
    (hProj : ChainHomotopy (ChainMap.comp (coneProj u) f) (ChainMap.zero X (shiftComplex U))) :
    ∃ g : ChainMap X V, ChainHomotopy f (ChainMap.comp (coneInr u) g) := by
  rcases hProj with ⟨k, hk⟩
  let kShift : ∀ n : Int, B.Hom (X.obj n) (U.obj n) := fun n =>
    cast (congrArg (fun m => B.Hom (X.obj m) (U.obj m)) (by omega : n - 1 + 1 = n)) (k (n - 1))
  have hkShift_succ : ∀ n : Int, kShift (n + 1) = k n := fun n => by
    dsimp only [kShift]
    have hgen : ∀ (m : Int) (hm : m = n) (hm1 : m + 1 = n + 1),
        cast (congrArg (fun a => B.Hom (X.obj a) (U.obj a)) hm1) (k m) = k n := by
      intro m hm hm1; subst hm; rfl
    exact hgen (n + 1 - 1) (by omega) (by omega)
  let g : ChainMap X V :=
    { f := fun n => B.add (B.comp (B.snd (U.obj (n + 1)) (V.obj n)) (f.f n))
        (B.neg (B.comp (u.f n) (kShift n)))
      comm := fun n => by
        have hkn : B.comp (B.fst (U.obj (n + 1)) (V.obj n)) (f.f n) =
            B.add (B.comp (B.neg (U.d n)) (kShift n))
              (B.comp (k n) (X.d n)) := by
          have h := hk (n - 1)
          dsimp only [ChainMap.comp, coneProj, ChainMap.zero, shiftComplex] at h
          rw [B.zero_add] at h
          have hgen : ∀ (m : Int) (hm : m + 1 = n),
              B.comp (B.fst (U.obj (m + 1 + 1)) (V.obj (m + 1))) (f.f (m + 1)) =
              B.add (B.comp (B.neg (U.d (m + 1))) (k m)) (B.comp (k (m + 1)) (X.d (m + 1))) →
              B.comp (B.fst (U.obj (n + 1)) (V.obj n)) (f.f n) =
              B.add (B.comp (B.neg (U.d n))
                (cast (congrArg (fun a => B.Hom (X.obj a) (U.obj a)) hm) (k m)))
                (B.comp (k n) (X.d n)) := by
            intro m hm heq; subst hm; exact heq
          exact hgen (n - 1) (by omega) h
        have hfc := congrArg (B.comp (B.snd (U.obj (n + 1 + 1)) (V.obj (n + 1)))) (f.comm n)
        dsimp only [mappingCone] at hfc
        simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, 
          snd_inl_comp, snd_inr_comp, B.zero_add] at hfc
        have hkn1 : B.comp (u.f (n + 1)) (B.comp (B.fst (U.obj (n + 1)) (V.obj n)) (f.f n)) =
            B.add (B.neg (B.comp (V.d n) (B.comp (u.f n) (kShift n))))
              (B.comp (u.f (n + 1)) (B.comp (k n) (X.d n))) := by
          rw [hkn, B.comp_add, B.comp_assoc, comp_neg, ← u.comm n, neg_comp, ← B.comp_assoc]
        have hcancel : ∀ (x y z : B.Hom (X.obj n) (V.obj (n + 1))),
            B.add x (B.neg y) = B.add (B.add (B.add (B.neg y) z) x) (B.neg z) := fun x y z => by
          rw [B.add_comm (B.add (B.neg y) z) x, B.add_assoc, B.add_assoc, add_right_neg, add_zero]
        rw [hkShift_succ n, B.comp_add, B.add_comp, comp_neg, neg_comp,
          ← B.comp_assoc (B.snd _ _) (f.f (n + 1)), ← hfc, hkn1, B.comp_assoc (u.f (n + 1)) (k n)]
        exact hcancel _ _ _ }
  refine ⟨g, fun n => B.comp (B.inl (U.obj (n + 1)) (V.obj n)) (k n), fun n => ?_⟩
  dsimp only [ChainMap.comp, coneInr, g, mappingCone]
  have hkn : B.comp (B.fst (U.obj (n + 1 + 1)) (V.obj (n + 1))) (f.f (n + 1)) =
      B.add (B.comp (B.neg (U.d (n + 1))) (k n)) (B.comp (k (n + 1)) (X.d (n + 1))) := by
    have h := hk n
    dsimp only [ChainMap.comp, coneProj, ChainMap.zero, shiftComplex] at h
    rw [B.zero_add] at h
    exact h
  have hk_fst1 : B.comp (B.fst (U.obj (n + 1)) (V.obj n))
      (B.comp (B.inl (U.obj (n + 1)) (V.obj n)) (k n)) = k n := fst_inl_comp B (k n)
  have hk_fst2 : B.comp (B.fst (U.obj (n + 1 + 1)) (V.obj (n + 1)))
      (B.comp (B.comp (B.inl (U.obj (n + 1 + 1)) (V.obj (n + 1))) (k (n + 1))) (X.d (n + 1))) =
      B.comp (k (n + 1)) (X.d (n + 1)) := by
    rw [← B.comp_assoc (B.inl (U.obj (n + 1 + 1)) (V.obj (n + 1))) (k (n + 1)) (X.d (n + 1))]
    exact fst_inl_comp B (B.comp (k (n + 1)) (X.d (n + 1)))
  have hk_snd1 : B.comp (B.snd (U.obj (n + 1)) (V.obj n))
      (B.comp (B.inl (U.obj (n + 1)) (V.obj n)) (k n)) = B.zero (X.obj (n + 1)) (V.obj n) :=
    snd_inl_comp B (k n)
  have hk_snd2 : B.comp (B.snd (U.obj (n + 1 + 1)) (V.obj (n + 1)))
      (B.comp (B.comp (B.inl (U.obj (n + 1 + 1)) (V.obj (n + 1))) (k (n + 1))) (X.d (n + 1))) =
      B.zero (X.obj (n + 1)) (V.obj (n + 1)) := by
    rw [← B.comp_assoc (B.inl (U.obj (n + 1 + 1)) (V.obj (n + 1))) (k (n + 1)) (X.d (n + 1))]
    exact snd_inl_comp B (B.comp (k (n + 1)) (X.d (n + 1)))
  apply biprod_ext_in
  · simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, fst_inl_comp, fst_inr_comp,
      
      B.zero_add, add_zero, neg_comp, comp_neg, neg_zero]
    simp only [hkn, hk_fst1, hk_fst2]
    exact congrArg (fun x => B.add x _) (neg_comp B (U.d (n + 1)) (k n))
  · simp only [addcat_comp_assoc_symm, B.comp_add, B.add_comp, snd_inl_comp, snd_inr_comp,
      
      B.zero_add]
    rw [hkShift_succ n, hk_fst1, hk_snd1, hk_snd2, B.comp_zero, add_zero, add_zero,
      B.add_assoc, B.add_left_neg, add_zero]

/-- `RightOrth N (deg0Complex RepA2 repS2)` for `N = ⟨deg0Complex RepA2 repP1⟩`. -/
private theorem repA2_rightOrth_S2 :
    RightOrth (thickGenSubcat RepA2 (fun C => C = deg0Complex RepA2 repP1))
      (deg0Complex RepA2 repS2) := by
  have hgen : ∀ (M : BComplex RepA2),
      (thickGenSubcat RepA2 (fun C => C = deg0Complex RepA2 repP1)).mem M →
      ∀ (Y : BComplex RepA2), (∀ n, (Y.obj n).n1 = fa0) →
      ∀ f : ChainMap M Y, ChainHomotopy f (ChainMap.zero M Y) := by
    intro M hM
    induction hM with
    | of_mem h =>
      subst h
      intro Y hY f
      have hf0 : f = ChainMap.zero (deg0Complex RepA2 repP1) Y :=
        chainMap_ext fun n => by
          by_cases hn : n = 0
          · subst hn
            exact repA2_hom_from_P1_zero (hY 0) (f.f 0)
          · have hZ : RepA2.id ((deg0Complex RepA2 repP1).obj n) =
                RepA2.zero ((deg0Complex RepA2 repP1).obj n) ((deg0Complex RepA2 repP1).obj n) := by
              dsimp only [deg0Complex]; rw [if_neg hn]; exact RepA2.id_zeroObj
            exact zeroObj_hom_eq RepA2 hZ (f.f n)
      rw [hf0]; exact htpy_refl _
    | zero =>
      intro Y _ f
      have hf0 : f = ChainMap.zero (zeroComplex RepA2) Y :=
        chainMap_ext fun n => zeroObj_hom_eq RepA2 RepA2.id_zeroObj (f.f n)
      rw [hf0]; exact htpy_refl _
    | shift _ ih =>
      intro Y hY f
      exact htpy_zero_from_shift f (fun g => ih (unshiftComplex Y) (fun n => hY (n - 1)) g)
    | unshift _ ih =>
      intro Y hY f
      exact htpy_zero_from_unshift f (fun g => ih (shiftComplex Y) (fun n => hY (n + 1)) g)
    | cone u _ _ ihX ihY =>
      intro Y hY f
      have hfInr : ChainHomotopy (ChainMap.comp f (coneInr u)) (ChainMap.zero _ Y) :=
        ihY Y hY (ChainMap.comp f (coneInr u))
      rcases cone_inr_zero_factor_proj u f hfInr with ⟨k, hk⟩
      have hk0 : ChainHomotopy k (ChainMap.zero _ Y) :=
        htpy_zero_from_shift k (fun g => ihX (unshiftComplex Y) (fun n => hY (n - 1)) g)
      have hz : ChainMap.comp (ChainMap.zero _ Y) (coneProj u) = ChainMap.zero _ Y :=
        chainMap_ext fun _ => RepA2.zero_comp _
      exact htpy_trans hk (htpy_trans (htpy_comp_right (coneProj u) hk0) (by rw [hz]; exact htpy_refl _))
    | htpy e he _ ih =>
      intro Y hY f
      rcases he with ⟨einv, _, heinv⟩
      have hfe : ChainHomotopy (ChainMap.comp f e) (ChainMap.zero _ Y) :=
        ih Y hY (ChainMap.comp f e)
      have h1 : ChainHomotopy f (ChainMap.comp (ChainMap.comp f e) einv) := by
        rw [← chainMap_comp_assoc]
        have h2 := htpy_comp_left f (htpy_symm heinv)
        rw [chainMap_comp_id] at h2
        exact h2
      have hz : ChainMap.comp (ChainMap.zero _ Y) einv = ChainMap.zero _ Y :=
        chainMap_ext fun _ => RepA2.zero_comp _
      exact htpy_trans h1 (htpy_trans (htpy_comp_right einv hfe) (by rw [hz]; exact htpy_refl _))
  intro M hM f
  exact hgen M hM (deg0Complex RepA2 repS2) (fun n => by
    dsimp only [deg0Complex]; split <;> rfl) f

/-- `LeftOrth N (deg0Complex RepA2 repS1)` for `N = ⟨deg0Complex RepA2 repP1⟩`. -/
private theorem repA2_leftOrth_S1 :
    LeftOrth (thickGenSubcat RepA2 (fun C => C = deg0Complex RepA2 repP1))
      (deg0Complex RepA2 repS1) := by
  have hgen : ∀ (M : BComplex RepA2),
      (thickGenSubcat RepA2 (fun C => C = deg0Complex RepA2 repP1)).mem M →
      ∀ (X : BComplex RepA2), (∀ n, (X.obj n).n2 = fa0) →
      ∀ f : ChainMap X M, ChainHomotopy f (ChainMap.zero X M) := by
    intro M hM
    induction hM with
    | of_mem h =>
      subst h
      intro X hX f
      have hf0 : f = ChainMap.zero X (deg0Complex RepA2 repP1) :=
        chainMap_ext fun n => by
          by_cases hn : n = 0
          · subst hn
            exact repA2_hom_to_P1_zero (hX 0) (f.f 0)
          · have hZ : RepA2.id ((deg0Complex RepA2 repP1).obj n) =
                RepA2.zero ((deg0Complex RepA2 repP1).obj n) ((deg0Complex RepA2 repP1).obj n) := by
              dsimp only [deg0Complex]; rw [if_neg hn]; exact RepA2.id_zeroObj
            exact zeroObj_hom_eq_right RepA2 hZ (f.f n)
      rw [hf0]; exact htpy_refl _
    | zero =>
      intro X _ f
      have hf0 : f = ChainMap.zero X (zeroComplex RepA2) :=
        chainMap_ext fun n => zeroObj_hom_eq_right RepA2 RepA2.id_zeroObj (f.f n)
      rw [hf0]; exact htpy_refl _
    | shift _ ih =>
      intro X hX f
      exact htpy_zero_to_shift f (fun g => ih (unshiftComplex X) (fun n => hX (n - 1)) g)
    | unshift _ ih =>
      intro X hX f
      exact htpy_zero_to_unshift f (fun g => ih (shiftComplex X) (fun n => hX (n + 1)) g)
    | cone u _ _ ihX ihY =>
      intro X hX f
      have hProj : ChainHomotopy (ChainMap.comp (coneProj u) f) (ChainMap.zero X _) :=
        htpy_zero_to_shift (ChainMap.comp (coneProj u) f)
          (fun g => ihX (unshiftComplex X) (fun n => hX (n - 1)) g)
      rcases cone_proj_zero_lift_to_Y u f hProj with ⟨g, hg⟩
      have hg0 : ChainHomotopy g (ChainMap.zero X _) := ihY X hX g
      have hz : ChainMap.comp (coneInr u) (ChainMap.zero X _) = ChainMap.zero X _ :=
        chainMap_ext fun _ => RepA2.comp_zero _
      exact htpy_trans hg (htpy_trans (htpy_comp_left (coneInr u) hg0) (by rw [hz]; exact htpy_refl _))
    | htpy e he _ ih =>
      intro X hX f
      rcases he with ⟨einv, _, heinv⟩
      have hef : ChainHomotopy (ChainMap.comp einv f) (ChainMap.zero X _) :=
        ih X hX (ChainMap.comp einv f)
      have h1 : ChainHomotopy f (ChainMap.comp e (ChainMap.comp einv f)) := by
        rw [chainMap_comp_assoc]
        have h2 := htpy_comp_right f (htpy_symm heinv)
        rw [chainMap_id_comp] at h2
        exact h2
      have hz : ChainMap.comp e (ChainMap.zero X _) = ChainMap.zero X _ :=
        chainMap_ext fun _ => RepA2.comp_zero _
      exact htpy_trans h1 (htpy_trans (htpy_comp_left e hef) (by rw [hz]; exact htpy_refl _))
  intro M hM f
  exact hgen M hM (deg0Complex RepA2 repS1) (fun n => by
    dsimp only [deg0Complex]; split <;> rfl) f

/-- Canonical inclusion `ι : S₂ → P₁` and projection `π : P₁ → S₁` in `Rep_ℤ(A_2)`. -/
private def repIota : RepA2.Hom repS2 repP1 :=
  ⟨FreeAb.zero fa0 fa1, FreeAb.id fa1, rfl⟩

private def repPi : RepA2.Hom repP1 repS1 :=
  ⟨FreeAb.id fa1, FreeAb.zero fa1 fa0, rfl⟩

/-- First vertex complex `X₁ : BComplex A` of a complex `X : BComplex (ArrowCat A)`. -/
private def arrowComp1 {A : AddCat} (X : BComplex (ArrowCat A)) : BComplex A where
  obj n := (X.obj n).n1
  d n := (X.d n).f1
  d_sq n := congrArg ArrowHom.f1 (X.d_sq n)
  lo := X.lo
  hi := X.hi
  vanish_lo n hn := congrArg ArrowHom.f1 (X.vanish_lo n hn)
  vanish_hi n hn := congrArg ArrowHom.f1 (X.vanish_hi n hn)

/-- Second vertex complex `X₂ : BComplex A` of a complex `X : BComplex (ArrowCat A)`. -/
private def arrowComp2 {A : AddCat} (X : BComplex (ArrowCat A)) : BComplex A where
  obj n := (X.obj n).n2
  d n := (X.d n).f2
  d_sq n := congrArg ArrowHom.f2 (X.d_sq n)
  lo := X.lo
  hi := X.hi
  vanish_lo n hn := congrArg ArrowHom.f2 (X.vanish_lo n hn)
  vanish_hi n hn := congrArg ArrowHom.f2 (X.vanish_hi n hn)

/-- Structure chain map `φ_X : X₁ → X₂` in `BComplex A`. -/
private def arrowPhi {A : AddCat} (X : BComplex (ArrowCat A)) : ChainMap (arrowComp1 X) (arrowComp2 X) where
  f n := (X.obj n).φ
  comm n := (X.d n).comm.symm

/-- Total-cone functor `K^b(ArrowCat A) → K^b(A)` sending `X ↦ Cone(φ_X)`. -/
private def totalConeObj {A : AddCat} (X : BComplex (ArrowCat A)) : BComplex A :=
  mappingCone (arrowPhi X)

private def totalConeMap {A : AddCat} {X Y : BComplex (ArrowCat A)} (f : ChainMap X Y) :
    ChainMap (totalConeObj X) (totalConeObj Y) where
  f n := A.add
    (A.comp (A.inl (Y.obj (n + 1)).n1 (Y.obj n).n2)
      (A.comp (f.f (n + 1)).f1 (A.fst (X.obj (n + 1)).n1 (X.obj n).n2)))
    (A.comp (A.inr (Y.obj (n + 1)).n1 (Y.obj n).n2)
      (A.comp (f.f n).f2 (A.snd (X.obj (n + 1)).n1 (X.obj n).n2)))
  comm n := by
    dsimp only [totalConeObj, mappingCone, arrowPhi, arrowComp1, arrowComp2]
    have h1 : A.comp (Y.d (n + 1)).f1 (f.f (n + 1)).f1 =
        A.comp (f.f (n + 1 + 1)).f1 (X.d (n + 1)).f1 := congrArg ArrowHom.f1 (f.comm (n + 1))
    have h2 : A.comp (Y.d n).f2 (f.f n).f2 =
        A.comp (f.f (n + 1)).f2 (X.d n).f2 := congrArg ArrowHom.f2 (f.comm n)
    apply biprod_ext_in <;> apply biprod_ext_out <;>
      (simp only [A.comp_add, 
        neg_comp, comp_neg];
       simp only [A.add_comp, addcat_comp_assoc_symm, A.comp_add, fst_inl_comp, fst_inr_comp,
        snd_inl_comp, snd_inr_comp, A.fst_inl, A.fst_inr, A.snd_inl, A.snd_inr,
        A.comp_id, A.comp_zero, A.zero_add, add_zero, neg_comp, comp_neg, neg_zero])
    · rw [h1]
    · exact (f.f (n + 1)).comm
    · exact h2

private def totalConeFunctor (A : AddCat) : KbFunctor (ArrowCat A) (kbPlainCat A) where
  obj := totalConeObj
  map f := kbMk (totalConeMap f)
  map_id X := congrArg kbMk (chainMap_ext fun n => by
    dsimp only [totalConeMap, ChainMap.id, totalConeObj, mappingCone, arrowComp1, arrowComp2, ArrowCat]
    rw [A.id_comp, A.id_comp, A.biprod_id])
  map_comp g f := by
    change kbMk (totalConeMap (ChainMap.comp g f)) = kbMk (ChainMap.comp (totalConeMap g) (totalConeMap f))
    apply congrArg kbMk
    apply chainMap_ext
    intro n
    dsimp only [totalConeMap, ChainMap.comp, totalConeObj, mappingCone, arrowComp1, arrowComp2, ArrowCat]
    apply biprod_ext_in <;> apply biprod_ext_out <;>
      (simp only [addcat_comp_assoc_symm, A.comp_add, fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
        A.zero_add, add_zero];
       simp only [A.add_comp, addcat_comp_assoc_symm, fst_inl_comp, fst_inr_comp,
        snd_inl_comp, snd_inr_comp, A.fst_inl, A.fst_inr, A.snd_inl, A.snd_inr,
        A.comp_id, A.comp_zero, A.zero_add, add_zero])
  map_htpy := fun {X Y} {f g} ⟨h, hh⟩ => Quot.sound ⟨fun n =>
    A.add
      (A.comp (A.inl (Y.obj (n + 1)).n1 (Y.obj n).n2)
        (A.comp (A.neg (h (n + 1)).f1) (A.fst (X.obj (n + 1 + 1)).n1 (X.obj (n + 1)).n2)))
      (A.comp (A.inr (Y.obj (n + 1)).n1 (Y.obj n).n2)
        (A.comp (h n).f2 (A.snd (X.obj (n + 1 + 1)).n1 (X.obj (n + 1)).n2))),
    fun n => by
      dsimp only [totalConeMap, totalConeObj, mappingCone, arrowPhi, arrowComp1, arrowComp2]
      have h1 := congrArg ArrowHom.f1 (hh (n + 1))
      have h2 := congrArg ArrowHom.f2 (hh n)
      dsimp only [ArrowCat] at h1 h2
      apply biprod_ext_in <;> apply biprod_ext_out <;>
        (simp only [addcat_comp_assoc_symm, A.comp_add, fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
          A.zero_add, add_zero, neg_comp, comp_neg];
         simp only [A.add_comp, addcat_comp_assoc_symm, A.comp_add, fst_inl_comp, fst_inr_comp,
          snd_inl_comp, snd_inr_comp, A.fst_inl, A.fst_inr, A.snd_inl, A.snd_inr,
          A.comp_id, A.comp_zero, A.zero_add, add_zero, neg_comp, comp_neg, neg_neg, neg_zero])
      · exact h1
      · rw [(h (n + 1)).comm, A.add_left_neg]
      · exact h2⟩

/-- Contractibility transfers across a strict isomorphism. -/
private theorem contractible_of_iso {B : AddCat} {X Y : BComplex B}
    (e : ChainMap X Y) (einv : ChainMap Y X) (h : ChainMap.comp e einv = ChainMap.id Y)
    (hX : Contractible X) : Contractible Y := by
  have h1 := htpy_comp_left e (htpy_comp_right einv hX)
  rw [chainMap_id_comp, h] at h1
  have hz : ChainMap.comp e (ChainMap.comp (ChainMap.zero X X) einv) = ChainMap.zero Y Y :=
    chainMap_ext fun _ => by
      dsimp only [ChainMap.comp, ChainMap.zero]
      rw [B.zero_comp, B.comp_zero]
  rw [hz] at h1
  exact h1

/-- `totalConeObj (deg0Complex RepA2 repP1)` is contractible. -/
private theorem totalCone_P1_contractible :
    Contractible (totalConeObj (deg0Complex RepA2 repP1)) := by
  refine ⟨fun n =>
    if hn : n = -1 then
      fun i j => if i.1 = 0 ∧ j.1 = 0 then 1 else 0
    else FreeAb.zero _ _, fun n => ?_⟩
  dsimp only [ChainMap.id, ChainMap.zero, totalConeObj, mappingCone, arrowPhi, arrowComp1,
    arrowComp2, deg0Complex, repP1, RepA2, ArrowCat]
  by_cases h0 : n + 1 = 0
  · have hn1 : n = -1 := by omega
    subst hn1
    funext i j
    have hi : i.1 = 0 := by have := i.2; dsimp [FreeAb, fa1, fa0] at this; omega
    have hj : j.1 = 0 := by have := j.2; dsimp [FreeAb, fa1, fa0] at this; omega
    have hij : i = j := Fin.ext (by omega)
    subst hij
    dsimp [FreeAb, fa1, fa0, finSum]
    simp only [hi, and_self, ↓reduceIte]
    split
    · decide
    · exact absurd rfl ‹_›
  · by_cases h1 : n + 1 = -1
    · have hn2 : n = -2 := by omega
      subst hn2
      funext i j
      have hi : i.1 = 0 := by have := i.2; dsimp [FreeAb, fa1, fa0] at this; omega
      have hj : j.1 = 0 := by have := j.2; dsimp [FreeAb, fa1, fa0] at this; omega
      have hij : i = j := Fin.ext (by omega)
      subst hij
      dsimp [FreeAb, fa1, fa0, finSum]
      simp only [hi, and_self, ↓reduceIte]
      split
      · decide
      · exact absurd rfl ‹_›
    · funext i
      have hi := i.2
      dsimp [FreeAb, fa1, fa0] at hi
      have hne1 : n + 1 + 1 ≠ 0 := by omega
      have hne2 : n + 1 ≠ 0 := by omega
      simp only [hne1, hne2, ↓reduceIte] at hi
      omega

/-- Diagonal sign-flip isomorphism `shiftComplex (totalConeObj X) ≅ totalConeObj (shiftComplex X)`. -/
private def totalConeShiftFwd {A : AddCat} (X : BComplex (ArrowCat A)) :
    ChainMap (shiftComplex (totalConeObj X)) (totalConeObj (shiftComplex X)) where
  f n :=
    A.add
      (A.comp (A.inl (X.obj (n + 1 + 1)).n1 (X.obj (n + 1)).n2)
        (A.fst (X.obj (n + 1 + 1)).n1 (X.obj (n + 1)).n2))
      (A.comp (A.inr (X.obj (n + 1 + 1)).n1 (X.obj (n + 1)).n2)
        (A.neg (A.snd (X.obj (n + 1 + 1)).n1 (X.obj (n + 1)).n2)))
  comm n := by
    dsimp only [totalConeObj, shiftComplex, mappingCone, arrowPhi, arrowComp1, arrowComp2, ArrowCat]
    apply biprod_ext_in <;> apply biprod_ext_out <;>
      (simp only [A.comp_add, 
        neg_comp, comp_neg, neg_neg];
       simp only [A.add_comp, addcat_comp_assoc_symm, A.comp_add, fst_inl_comp, fst_inr_comp,
        snd_inl_comp, snd_inr_comp, A.fst_inl, A.fst_inr, A.snd_inl, A.snd_inr,
        A.comp_id, A.comp_zero, A.zero_add, add_zero, neg_comp, comp_neg, neg_neg, neg_zero])

private def totalConeShiftBwd {A : AddCat} (X : BComplex (ArrowCat A)) :
    ChainMap (totalConeObj (shiftComplex X)) (shiftComplex (totalConeObj X)) where
  f n := (totalConeShiftFwd X).f n
  comm n := by
    dsimp only [totalConeShiftFwd, totalConeObj, shiftComplex, mappingCone, arrowPhi, arrowComp1, arrowComp2, ArrowCat]
    apply biprod_ext_in <;> apply biprod_ext_out <;>
      (simp only [A.comp_add, 
        neg_comp, comp_neg, neg_neg];
       simp only [A.add_comp, addcat_comp_assoc_symm, A.comp_add, fst_inl_comp, fst_inr_comp,
        snd_inl_comp, snd_inr_comp, A.fst_inl, A.fst_inr, A.snd_inl, A.snd_inr,
        A.comp_id, A.comp_zero, A.zero_add, add_zero, neg_comp, comp_neg, neg_neg, neg_zero])

private theorem totalConeShift_fwd_bwd {A : AddCat} (X : BComplex (ArrowCat A)) :
    ChainMap.comp (totalConeShiftFwd X) (totalConeShiftBwd X) = ChainMap.id (totalConeObj (shiftComplex X)) :=
  chainMap_ext fun n => by
    dsimp only [ChainMap.comp, ChainMap.id, totalConeShiftFwd, totalConeShiftBwd,
      totalConeObj, shiftComplex, mappingCone, arrowComp1, arrowComp2]
    apply biprod_ext_in <;> apply biprod_ext_out <;>
      (simp only [addcat_comp_assoc_symm, A.comp_add, 
        comp_neg];
       simp only [A.add_comp, addcat_comp_assoc_symm, fst_inl_comp, fst_inr_comp,
        snd_inl_comp, snd_inr_comp, A.fst_inl, A.fst_inr, A.snd_inl, A.snd_inr,
        A.id_comp, A.comp_zero, A.zero_add, add_zero, neg_comp, comp_neg, neg_neg, neg_zero])

private theorem totalConeShift_bwd_fwd {A : AddCat} (X : BComplex (ArrowCat A)) :
    ChainMap.comp (totalConeShiftBwd X) (totalConeShiftFwd X) = ChainMap.id (shiftComplex (totalConeObj X)) :=
  chainMap_ext fun n => by
    dsimp only [ChainMap.comp, ChainMap.id, totalConeShiftFwd, totalConeShiftBwd,
      totalConeObj, shiftComplex, mappingCone, arrowComp1, arrowComp2]
    apply biprod_ext_in <;> apply biprod_ext_out <;>
      (simp only [addcat_comp_assoc_symm, A.comp_add, 
        comp_neg];
       simp only [A.add_comp, addcat_comp_assoc_symm, fst_inl_comp, fst_inr_comp,
        snd_inl_comp, snd_inr_comp, A.fst_inl, A.fst_inr, A.snd_inl, A.snd_inr,
        A.id_comp, A.comp_zero, A.zero_add, add_zero, neg_comp, comp_neg, neg_neg, neg_zero])

private theorem totalCone_shift_contractible {A : AddCat} {X : BComplex (ArrowCat A)}
    (hX : Contractible (totalConeObj X)) :
    Contractible (totalConeObj (shiftComplex X)) :=
  contractible_of_iso (totalConeShiftFwd X) (totalConeShiftBwd X) (totalConeShift_fwd_bwd X)
    (contractible_shift hX)

/-- `totalConeObj (unshiftComplex X)` is contractible whenever `totalConeObj X` is. -/
private theorem totalCone_unshift_contractible {A : AddCat} {X : BComplex (ArrowCat A)}
    (hX : Contractible (totalConeObj X)) :
    Contractible (totalConeObj (unshiftComplex X)) := by
  have h1 : Contractible (totalConeObj (shiftComplex (unshiftComplex X))) :=
    contractible_of_iso (totalConeMap (shiftUnshiftBwd X)) (totalConeMap (shiftUnshiftFwd X))
      (by
        have hcomp : ChainMap.comp (totalConeMap (shiftUnshiftBwd X)) (totalConeMap (shiftUnshiftFwd X)) =
            totalConeMap (ChainMap.comp (shiftUnshiftBwd X) (shiftUnshiftFwd X)) := by
          apply chainMap_ext; intro n
          dsimp only [totalConeMap, ChainMap.comp, totalConeObj, mappingCone, arrowComp1, arrowComp2, ArrowCat]
          apply biprod_ext_in <;> apply biprod_ext_out <;>
            (simp only [addcat_comp_assoc_symm, A.comp_add, fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp,
              A.zero_add, add_zero];
             simp only [A.add_comp, addcat_comp_assoc_symm, fst_inl_comp, fst_inr_comp,
              snd_inl_comp, snd_inr_comp, A.fst_inl, A.fst_inr, A.snd_inl, A.snd_inr,
              A.comp_id, A.comp_zero, A.zero_add, add_zero])
        rw [hcomp, shiftUnshiftBwd_fwd]
        apply chainMap_ext; intro n
        dsimp only [totalConeMap, ChainMap.id, totalConeObj, mappingCone, arrowComp1, arrowComp2, ArrowCat]
        rw [A.id_comp, A.id_comp, A.biprod_id])
      hX
  have h2 : Contractible (shiftComplex (totalConeObj (unshiftComplex X))) :=
    contractible_of_iso (totalConeShiftBwd (unshiftComplex X)) (totalConeShiftFwd (unshiftComplex X))
      (totalConeShift_bwd_fwd (unshiftComplex X)) h1
  have h3 : Contractible (unshiftComplex (shiftComplex (totalConeObj (unshiftComplex X)))) :=
    contractible_unshift h2
  exact contractible_of_iso (unshiftShiftFwd (totalConeObj (unshiftComplex X)))
    (unshiftShiftBwd (totalConeObj (unshiftComplex X)))
    (chainMap_ext fun n => by
      have hgen : ∀ (m : Int) (hm : n = m),
          A.comp (cast (congrArg (fun k => A.Hom ((totalConeObj (unshiftComplex X)).obj k)
            ((totalConeObj (unshiftComplex X)).obj n)) hm) (A.id _))
            (cast (congrArg (fun k => A.Hom ((totalConeObj (unshiftComplex X)).obj n)
              ((totalConeObj (unshiftComplex X)).obj k)) hm) (A.id _)) = A.id _ := by
        intro m hm; subst hm; dsimp only [cast]; exact A.id_comp _
      dsimp only [ChainMap.comp, ChainMap.id, unshiftShiftFwd, unshiftShiftBwd, shiftComplex, unshiftComplex]
      exact hgen (n - 1 + 1) (by omega))
    h3

/-- Component-level swap map `(A ⊕ B) ⊕ (C ⊕ D) → (A ⊕ C) ⊕ (B ⊕ D)` with signs `(1, -1, -1, -1)`. -/
private def swap4 {A : AddCat} (X1 X2 Y1 Y2 : A.Obj) :
    A.Hom (A.biprod (A.biprod X1 X2) (A.biprod Y1 Y2))
          (A.biprod (A.biprod X1 Y1) (A.biprod X2 Y2)) :=
  A.add
    (A.comp (A.inl (A.biprod X1 Y1) (A.biprod X2 Y2))
      (A.add
        (A.comp (A.inl X1 Y1) (A.comp (A.fst X1 X2) (A.fst (A.biprod X1 X2) (A.biprod Y1 Y2))))
        (A.comp (A.inr X1 Y1) (A.neg (A.comp (A.fst Y1 Y2) (A.snd (A.biprod X1 X2) (A.biprod Y1 Y2)))))))
    (A.comp (A.inr (A.biprod X1 Y1) (A.biprod X2 Y2))
      (A.add
        (A.comp (A.inl X2 Y2) (A.neg (A.comp (A.snd X1 X2) (A.fst (A.biprod X1 X2) (A.biprod Y1 Y2)))))
        (A.comp (A.inr X2 Y2) (A.neg (A.comp (A.snd Y1 Y2) (A.snd (A.biprod X1 X2) (A.biprod Y1 Y2)))))))

private theorem fst_fst_swap4 {A : AddCat} (X1 X2 Y1 Y2 : A.Obj) :
    A.comp (A.fst X1 Y1) (A.comp (A.fst (A.biprod X1 Y1) (A.biprod X2 Y2)) (swap4 X1 X2 Y1 Y2)) =
    A.comp (A.fst X1 X2) (A.fst (A.biprod X1 X2) (A.biprod Y1 Y2)) := by
  dsimp only [swap4]
  simp only [A.comp_add, fst_inl_comp, fst_inr_comp, add_zero]

private theorem snd_fst_swap4 {A : AddCat} (X1 X2 Y1 Y2 : A.Obj) :
    A.comp (A.snd X1 Y1) (A.comp (A.fst (A.biprod X1 Y1) (A.biprod X2 Y2)) (swap4 X1 X2 Y1 Y2)) =
    A.neg (A.comp (A.fst Y1 Y2) (A.snd (A.biprod X1 X2) (A.biprod Y1 Y2))) := by
  dsimp only [swap4]
  simp only [A.comp_add, fst_inl_comp, fst_inr_comp, snd_inl_comp, snd_inr_comp, A.zero_add, add_zero]

private theorem fst_snd_swap4 {A : AddCat} (X1 X2 Y1 Y2 : A.Obj) :
    A.comp (A.fst X2 Y2) (A.comp (A.snd (A.biprod X1 Y1) (A.biprod X2 Y2)) (swap4 X1 X2 Y1 Y2)) =
    A.neg (A.comp (A.snd X1 X2) (A.fst (A.biprod X1 X2) (A.biprod Y1 Y2))) := by
  dsimp only [swap4]
  simp only [A.comp_add, snd_inl_comp, snd_inr_comp, fst_inl_comp, fst_inr_comp, A.zero_add, add_zero]

private theorem snd_snd_swap4 {A : AddCat} (X1 X2 Y1 Y2 : A.Obj) :
    A.comp (A.snd X2 Y2) (A.comp (A.snd (A.biprod X1 Y1) (A.biprod X2 Y2)) (swap4 X1 X2 Y1 Y2)) =
    A.neg (A.comp (A.snd Y1 Y2) (A.snd (A.biprod X1 X2) (A.biprod Y1 Y2))) := by
  dsimp only [swap4]
  simp only [A.comp_add, snd_inl_comp, snd_inr_comp, A.zero_add]

private theorem swap4_inv {A : AddCat} (X1 X2 Y1 Y2 : A.Obj) :
    A.comp (swap4 X1 Y1 X2 Y2) (swap4 X1 X2 Y1 Y2) = A.id (A.biprod (A.biprod X1 X2) (A.biprod Y1 Y2)) := by
  apply biprod_ext_in <;> apply biprod_ext_in
  · rw [A.comp_assoc (A.fst (A.biprod X1 X2) (A.biprod Y1 Y2)), A.comp_assoc (A.fst X1 X2),
      fst_fst_swap4, addcat_comp_assoc_symm, fst_fst_swap4, A.comp_id]
  · rw [A.comp_assoc (A.fst (A.biprod X1 X2) (A.biprod Y1 Y2)), A.comp_assoc (A.snd X1 X2),
      snd_fst_swap4, neg_comp, addcat_comp_assoc_symm, fst_snd_swap4, neg_neg, A.comp_id]
  · rw [A.comp_assoc (A.snd (A.biprod X1 X2) (A.biprod Y1 Y2)), A.comp_assoc (A.fst Y1 Y2),
      fst_snd_swap4, neg_comp, addcat_comp_assoc_symm, snd_fst_swap4, neg_neg, A.comp_id]
  · rw [A.comp_assoc (A.snd (A.biprod X1 X2) (A.biprod Y1 Y2)), A.comp_assoc (A.snd Y1 Y2),
      snd_snd_swap4, neg_comp, addcat_comp_assoc_symm, snd_snd_swap4, neg_neg, A.comp_id]

private theorem swap4_inl_inl {A : AddCat} (X1 X2 Y1 Y2 : A.Obj) :
    A.comp (swap4 X1 X2 Y1 Y2) (A.comp (A.inl (A.biprod X1 X2) (A.biprod Y1 Y2)) (A.inl X1 X2)) =
    A.comp (A.inl (A.biprod X1 Y1) (A.biprod X2 Y2)) (A.inl X1 Y1) := by
  apply biprod_ext_in <;> apply biprod_ext_in
  · rw [A.comp_assoc (A.fst (A.biprod X1 Y1) (A.biprod X2 Y2)), A.comp_assoc (A.fst X1 Y1),
      fst_fst_swap4, addcat_comp_assoc_symm, fst_inl_comp, A.fst_inl, fst_inl_comp, A.fst_inl]
  · rw [A.comp_assoc (A.fst (A.biprod X1 Y1) (A.biprod X2 Y2)), A.comp_assoc (A.snd X1 Y1),
      snd_fst_swap4, neg_comp, addcat_comp_assoc_symm, snd_inl_comp, A.comp_zero, neg_zero, fst_inl_comp, A.snd_inl]
  · rw [A.comp_assoc (A.snd (A.biprod X1 Y1) (A.biprod X2 Y2)), A.comp_assoc (A.fst X2 Y2),
      fst_snd_swap4, neg_comp, addcat_comp_assoc_symm, fst_inl_comp, A.snd_inl, neg_zero, snd_inl_comp, A.comp_zero]
  · rw [A.comp_assoc (A.snd (A.biprod X1 Y1) (A.biprod X2 Y2)), A.comp_assoc (A.snd X2 Y2),
      snd_snd_swap4, neg_comp, addcat_comp_assoc_symm, snd_inl_comp, A.comp_zero, neg_zero, snd_inl_comp, A.comp_zero]

private theorem swap4_inl_inr {A : AddCat} (X1 X2 Y1 Y2 : A.Obj) :
    A.comp (swap4 X1 X2 Y1 Y2) (A.comp (A.inl (A.biprod X1 X2) (A.biprod Y1 Y2)) (A.inr X1 X2)) =
    A.neg (A.comp (A.inr (A.biprod X1 Y1) (A.biprod X2 Y2)) (A.inl X2 Y2)) := by
  apply biprod_ext_in <;> apply biprod_ext_in
  · rw [A.comp_assoc (A.fst (A.biprod X1 Y1) (A.biprod X2 Y2)), A.comp_assoc (A.fst X1 Y1),
      fst_fst_swap4, addcat_comp_assoc_symm, fst_inl_comp, A.fst_inr, comp_neg, comp_neg, fst_inr_comp, A.comp_zero, neg_zero]
  · rw [A.comp_assoc (A.fst (A.biprod X1 Y1) (A.biprod X2 Y2)), A.comp_assoc (A.snd X1 Y1),
      snd_fst_swap4, neg_comp, addcat_comp_assoc_symm, snd_inl_comp, A.comp_zero, neg_zero, comp_neg, comp_neg, fst_inr_comp, A.comp_zero, neg_zero]
  · rw [A.comp_assoc (A.snd (A.biprod X1 Y1) (A.biprod X2 Y2)), A.comp_assoc (A.fst X2 Y2),
      fst_snd_swap4, neg_comp, addcat_comp_assoc_symm, fst_inl_comp, A.snd_inr, comp_neg, comp_neg, snd_inr_comp, A.fst_inl]
  · rw [A.comp_assoc (A.snd (A.biprod X1 Y1) (A.biprod X2 Y2)), A.comp_assoc (A.snd X2 Y2),
      snd_snd_swap4, neg_comp, addcat_comp_assoc_symm, snd_inl_comp, A.comp_zero, neg_zero, comp_neg, comp_neg, snd_inr_comp, A.snd_inl, neg_zero]

private theorem swap4_inr_inl {A : AddCat} (X1 X2 Y1 Y2 : A.Obj) :
    A.comp (swap4 X1 X2 Y1 Y2) (A.comp (A.inr (A.biprod X1 X2) (A.biprod Y1 Y2)) (A.inl Y1 Y2)) =
    A.neg (A.comp (A.inl (A.biprod X1 Y1) (A.biprod X2 Y2)) (A.inr X1 Y1)) := by
  apply biprod_ext_in <;> apply biprod_ext_in
  · rw [A.comp_assoc (A.fst (A.biprod X1 Y1) (A.biprod X2 Y2)), A.comp_assoc (A.fst X1 Y1),
      fst_fst_swap4, addcat_comp_assoc_symm, fst_inr_comp, A.comp_zero, comp_neg, comp_neg, fst_inl_comp, A.fst_inr, neg_zero]
  · rw [A.comp_assoc (A.fst (A.biprod X1 Y1) (A.biprod X2 Y2)), A.comp_assoc (A.snd X1 Y1),
      snd_fst_swap4, neg_comp, addcat_comp_assoc_symm, snd_inr_comp, A.fst_inl, comp_neg, comp_neg, fst_inl_comp, A.snd_inr]
  · rw [A.comp_assoc (A.snd (A.biprod X1 Y1) (A.biprod X2 Y2)), A.comp_assoc (A.fst X2 Y2),
      fst_snd_swap4, neg_comp, addcat_comp_assoc_symm, fst_inr_comp, A.comp_zero, neg_zero, comp_neg, comp_neg, snd_inl_comp, A.comp_zero, neg_zero]
  · rw [A.comp_assoc (A.snd (A.biprod X1 Y1) (A.biprod X2 Y2)), A.comp_assoc (A.snd X2 Y2),
      snd_snd_swap4, neg_comp, addcat_comp_assoc_symm, snd_inr_comp, A.snd_inl, neg_zero, comp_neg, comp_neg, snd_inl_comp, A.comp_zero, neg_zero]

private theorem swap4_inr_inr {A : AddCat} (X1 X2 Y1 Y2 : A.Obj) :
    A.comp (swap4 X1 X2 Y1 Y2) (A.comp (A.inr (A.biprod X1 X2) (A.biprod Y1 Y2)) (A.inr Y1 Y2)) =
    A.neg (A.comp (A.inr (A.biprod X1 Y1) (A.biprod X2 Y2)) (A.inr X2 Y2)) := by
  apply biprod_ext_in <;> apply biprod_ext_in
  · rw [A.comp_assoc (A.fst (A.biprod X1 Y1) (A.biprod X2 Y2)), A.comp_assoc (A.fst X1 Y1),
      fst_fst_swap4, addcat_comp_assoc_symm, fst_inr_comp, A.comp_zero, comp_neg, comp_neg, fst_inr_comp, A.comp_zero, neg_zero]
  · rw [A.comp_assoc (A.fst (A.biprod X1 Y1) (A.biprod X2 Y2)), A.comp_assoc (A.snd X1 Y1),
      snd_fst_swap4, neg_comp, addcat_comp_assoc_symm, snd_inr_comp, A.fst_inr, neg_zero, comp_neg, comp_neg, fst_inr_comp, A.comp_zero, neg_zero]
  · rw [A.comp_assoc (A.snd (A.biprod X1 Y1) (A.biprod X2 Y2)), A.comp_assoc (A.fst X2 Y2),
      fst_snd_swap4, neg_comp, addcat_comp_assoc_symm, fst_inr_comp, A.comp_zero, neg_zero, comp_neg, comp_neg, snd_inr_comp, A.fst_inr, neg_zero]
  · rw [A.comp_assoc (A.snd (A.biprod X1 Y1) (A.biprod X2 Y2)), A.comp_assoc (A.snd X2 Y2),
      snd_snd_swap4, neg_comp, addcat_comp_assoc_symm, snd_inr_comp, A.snd_inr, comp_neg, comp_neg, snd_inr_comp, A.snd_inr]

private theorem fst_fst_swap4_comp {A : AddCat} {W : A.Obj} (X1 X2 Y1 Y2 : A.Obj)
    (g : A.Hom W (A.biprod (A.biprod X1 X2) (A.biprod Y1 Y2))) :
    A.comp (A.fst X1 Y1) (A.comp (A.fst (A.biprod X1 Y1) (A.biprod X2 Y2)) (A.comp (swap4 X1 X2 Y1 Y2) g)) =
    A.comp (A.fst X1 X2) (A.comp (A.fst (A.biprod X1 X2) (A.biprod Y1 Y2)) g) := by
  rw [A.comp_assoc (A.fst (A.biprod X1 Y1) (A.biprod X2 Y2)), A.comp_assoc (A.fst X1 Y1),
    fst_fst_swap4, addcat_comp_assoc_symm]

private theorem snd_fst_swap4_comp {A : AddCat} {W : A.Obj} (X1 X2 Y1 Y2 : A.Obj)
    (g : A.Hom W (A.biprod (A.biprod X1 X2) (A.biprod Y1 Y2))) :
    A.comp (A.snd X1 Y1) (A.comp (A.fst (A.biprod X1 Y1) (A.biprod X2 Y2)) (A.comp (swap4 X1 X2 Y1 Y2) g)) =
    A.neg (A.comp (A.fst Y1 Y2) (A.comp (A.snd (A.biprod X1 X2) (A.biprod Y1 Y2)) g)) := by
  rw [A.comp_assoc (A.fst (A.biprod X1 Y1) (A.biprod X2 Y2)), A.comp_assoc (A.snd X1 Y1),
    snd_fst_swap4, neg_comp, addcat_comp_assoc_symm]

private theorem fst_snd_swap4_comp {A : AddCat} {W : A.Obj} (X1 X2 Y1 Y2 : A.Obj)
    (g : A.Hom W (A.biprod (A.biprod X1 X2) (A.biprod Y1 Y2))) :
    A.comp (A.fst X2 Y2) (A.comp (A.snd (A.biprod X1 Y1) (A.biprod X2 Y2)) (A.comp (swap4 X1 X2 Y1 Y2) g)) =
    A.neg (A.comp (A.snd X1 X2) (A.comp (A.fst (A.biprod X1 X2) (A.biprod Y1 Y2)) g)) := by
  rw [A.comp_assoc (A.snd (A.biprod X1 Y1) (A.biprod X2 Y2)), A.comp_assoc (A.fst X2 Y2),
    fst_snd_swap4, neg_comp, addcat_comp_assoc_symm]

private theorem snd_snd_swap4_comp {A : AddCat} {W : A.Obj} (X1 X2 Y1 Y2 : A.Obj)
    (g : A.Hom W (A.biprod (A.biprod X1 X2) (A.biprod Y1 Y2))) :
    A.comp (A.snd X2 Y2) (A.comp (A.snd (A.biprod X1 Y1) (A.biprod X2 Y2)) (A.comp (swap4 X1 X2 Y1 Y2) g)) =
    A.neg (A.comp (A.snd Y1 Y2) (A.comp (A.snd (A.biprod X1 X2) (A.biprod Y1 Y2)) g)) := by
  rw [A.comp_assoc (A.snd (A.biprod X1 Y1) (A.biprod X2 Y2)), A.comp_assoc (A.snd X2 Y2),
    snd_snd_swap4, neg_comp, addcat_comp_assoc_symm]

/-- Strict isomorphism `mappingCone (totalConeMap f) ≅ totalConeObj (mappingCone f)`. -/
private theorem totalConeConeFwd_comm_11 {A : AddCat} {X Y : BComplex (ArrowCat A)} (f : ChainMap X Y) (n : Int) :
    A.comp (A.fst (X.obj (n + 1 + 1 + 1)).n1 (Y.obj (n + 1 + 1)).n1)
      (A.comp (A.fst (A.biprod (X.obj (n + 1 + 1 + 1)).n1 (Y.obj (n + 1 + 1)).n1)
                     (A.biprod (X.obj (n + 1 + 1)).n2 (Y.obj (n + 1)).n2))
        (A.comp ((totalConeObj (mappingCone f)).d n)
          (swap4 (X.obj (n + 1 + 1)).n1 (X.obj (n + 1)).n2 (Y.obj (n + 1)).n1 (Y.obj n).n2))) =
    A.comp (A.fst (X.obj (n + 1 + 1 + 1)).n1 (Y.obj (n + 1 + 1)).n1)
      (A.comp (A.fst (A.biprod (X.obj (n + 1 + 1 + 1)).n1 (Y.obj (n + 1 + 1)).n1)
                     (A.biprod (X.obj (n + 1 + 1)).n2 (Y.obj (n + 1)).n2))
        (A.comp (swap4 (X.obj (n + 1 + 1 + 1)).n1 (X.obj (n + 1 + 1)).n2 (Y.obj (n + 1 + 1)).n1 (Y.obj (n + 1)).n2)
          ((mappingCone (totalConeMap f)).d n))) := by
  dsimp only [totalConeObj, mappingCone, totalConeMap, arrowPhi, arrowComp1, arrowComp2, ArrowCat]
  apply biprod_ext_out <;> apply biprod_ext_out <;>
    (simp only [addcat_comp_assoc_symm, fst_fst_swap4_comp, swap4_inl_inl, swap4_inl_inr, swap4_inr_inl, swap4_inr_inr,
      A.comp_add, fst_inl_comp, fst_inr_comp, 
      A.comp_zero, A.zero_add, add_zero, neg_comp, comp_neg, neg_zero];
     simp only [A.add_comp, addcat_comp_assoc_symm, A.comp_add, fst_inl_comp, fst_inr_comp,
      snd_inl_comp, snd_inr_comp, A.fst_inl, A.fst_inr, A.snd_inl, A.snd_inr,
      A.comp_id, A.comp_zero, A.zero_add, add_zero, neg_comp, comp_neg, neg_neg, neg_zero])

private theorem totalConeConeFwd_comm_12 {A : AddCat} {X Y : BComplex (ArrowCat A)} (f : ChainMap X Y) (n : Int) :
    A.comp (A.snd (X.obj (n + 1 + 1 + 1)).n1 (Y.obj (n + 1 + 1)).n1)
      (A.comp (A.fst (A.biprod (X.obj (n + 1 + 1 + 1)).n1 (Y.obj (n + 1 + 1)).n1)
                     (A.biprod (X.obj (n + 1 + 1)).n2 (Y.obj (n + 1)).n2))
        (A.comp ((totalConeObj (mappingCone f)).d n)
          (swap4 (X.obj (n + 1 + 1)).n1 (X.obj (n + 1)).n2 (Y.obj (n + 1)).n1 (Y.obj n).n2))) =
    A.comp (A.snd (X.obj (n + 1 + 1 + 1)).n1 (Y.obj (n + 1 + 1)).n1)
      (A.comp (A.fst (A.biprod (X.obj (n + 1 + 1 + 1)).n1 (Y.obj (n + 1 + 1)).n1)
                     (A.biprod (X.obj (n + 1 + 1)).n2 (Y.obj (n + 1)).n2))
        (A.comp (swap4 (X.obj (n + 1 + 1 + 1)).n1 (X.obj (n + 1 + 1)).n2 (Y.obj (n + 1 + 1)).n1 (Y.obj (n + 1)).n2)
          ((mappingCone (totalConeMap f)).d n))) := by
  dsimp only [totalConeObj, mappingCone, totalConeMap, arrowPhi, arrowComp1, arrowComp2, ArrowCat]
  apply biprod_ext_out <;> apply biprod_ext_out <;>
    (simp only [addcat_comp_assoc_symm, snd_fst_swap4_comp, swap4_inl_inl, swap4_inl_inr, swap4_inr_inl, swap4_inr_inr,
      A.comp_add, snd_inl_comp, snd_inr_comp,
      A.comp_zero, A.zero_add, neg_comp, comp_neg, neg_zero];
     simp only [A.add_comp, addcat_comp_assoc_symm, A.comp_add, fst_inl_comp, fst_inr_comp,
      snd_inl_comp, snd_inr_comp, A.fst_inl, A.fst_inr, A.snd_inl, A.snd_inr,
      A.comp_id, A.comp_zero, A.zero_add, add_zero, neg_comp, comp_neg, neg_neg, neg_zero])

private theorem totalConeConeFwd_comm_21 {A : AddCat} {X Y : BComplex (ArrowCat A)} (f : ChainMap X Y) (n : Int) :
    A.comp (A.fst (X.obj (n + 1 + 1)).n2 (Y.obj (n + 1)).n2)
      (A.comp (A.snd (A.biprod (X.obj (n + 1 + 1 + 1)).n1 (Y.obj (n + 1 + 1)).n1)
                     (A.biprod (X.obj (n + 1 + 1)).n2 (Y.obj (n + 1)).n2))
        (A.comp ((totalConeObj (mappingCone f)).d n)
          (swap4 (X.obj (n + 1 + 1)).n1 (X.obj (n + 1)).n2 (Y.obj (n + 1)).n1 (Y.obj n).n2))) =
    A.comp (A.fst (X.obj (n + 1 + 1)).n2 (Y.obj (n + 1)).n2)
      (A.comp (A.snd (A.biprod (X.obj (n + 1 + 1 + 1)).n1 (Y.obj (n + 1 + 1)).n1)
                     (A.biprod (X.obj (n + 1 + 1)).n2 (Y.obj (n + 1)).n2))
        (A.comp (swap4 (X.obj (n + 1 + 1 + 1)).n1 (X.obj (n + 1 + 1)).n2 (Y.obj (n + 1 + 1)).n1 (Y.obj (n + 1)).n2)
          ((mappingCone (totalConeMap f)).d n))) := by
  dsimp only [totalConeObj, mappingCone, totalConeMap, arrowPhi, arrowComp1, arrowComp2, ArrowCat]
  apply biprod_ext_out <;> apply biprod_ext_out <;>
    (simp only [addcat_comp_assoc_symm, fst_snd_swap4_comp, swap4_inl_inl, swap4_inl_inr, swap4_inr_inl, swap4_inr_inr,
      A.comp_add, fst_inl_comp, fst_inr_comp, 
      A.comp_zero, A.zero_add, add_zero, neg_comp, comp_neg, neg_neg, neg_zero];
     simp only [A.add_comp, addcat_comp_assoc_symm, A.comp_add, fst_inl_comp, fst_inr_comp,
      snd_inl_comp, snd_inr_comp, A.fst_inl, A.fst_inr, A.snd_inl, A.snd_inr,
      A.comp_id, A.comp_zero, A.zero_add, add_zero, neg_comp, comp_neg, neg_neg, neg_zero])

private theorem totalConeConeFwd_comm_22 {A : AddCat} {X Y : BComplex (ArrowCat A)} (f : ChainMap X Y) (n : Int) :
    A.comp (A.snd (X.obj (n + 1 + 1)).n2 (Y.obj (n + 1)).n2)
      (A.comp (A.snd (A.biprod (X.obj (n + 1 + 1 + 1)).n1 (Y.obj (n + 1 + 1)).n1)
                     (A.biprod (X.obj (n + 1 + 1)).n2 (Y.obj (n + 1)).n2))
        (A.comp ((totalConeObj (mappingCone f)).d n)
          (swap4 (X.obj (n + 1 + 1)).n1 (X.obj (n + 1)).n2 (Y.obj (n + 1)).n1 (Y.obj n).n2))) =
    A.comp (A.snd (X.obj (n + 1 + 1)).n2 (Y.obj (n + 1)).n2)
      (A.comp (A.snd (A.biprod (X.obj (n + 1 + 1 + 1)).n1 (Y.obj (n + 1 + 1)).n1)
                     (A.biprod (X.obj (n + 1 + 1)).n2 (Y.obj (n + 1)).n2))
        (A.comp (swap4 (X.obj (n + 1 + 1 + 1)).n1 (X.obj (n + 1 + 1)).n2 (Y.obj (n + 1 + 1)).n1 (Y.obj (n + 1)).n2)
          ((mappingCone (totalConeMap f)).d n))) := by
  dsimp only [totalConeObj, mappingCone, totalConeMap, arrowPhi, arrowComp1, arrowComp2, ArrowCat]
  apply biprod_ext_out <;> apply biprod_ext_out <;>
    (simp only [addcat_comp_assoc_symm, snd_snd_swap4_comp, swap4_inl_inl, swap4_inl_inr, swap4_inr_inl, swap4_inr_inr,
      A.comp_add, snd_inl_comp, snd_inr_comp,
      A.comp_zero, A.zero_add, neg_comp, comp_neg, neg_zero];
     simp only [A.add_comp, addcat_comp_assoc_symm, A.comp_add, fst_inl_comp, fst_inr_comp,
      snd_inl_comp, snd_inr_comp, A.fst_inl, A.fst_inr, A.snd_inl, A.snd_inr,
      A.comp_id, A.comp_zero, A.zero_add, add_zero, neg_comp, comp_neg, neg_zero])

private def totalConeConeFwd {A : AddCat} {X Y : BComplex (ArrowCat A)} (f : ChainMap X Y) :
    ChainMap (mappingCone (totalConeMap f)) (totalConeObj (mappingCone f)) where
  f n := swap4 (X.obj (n + 1 + 1)).n1 (X.obj (n + 1)).n2 (Y.obj (n + 1)).n1 (Y.obj n).n2
  comm n := by
    apply biprod_ext_in
    · apply biprod_ext_in
      · exact totalConeConeFwd_comm_11 f n
      · exact totalConeConeFwd_comm_12 f n
    · apply biprod_ext_in
      · exact totalConeConeFwd_comm_21 f n
      · exact totalConeConeFwd_comm_22 f n

private def totalConeConeBwd {A : AddCat} {X Y : BComplex (ArrowCat A)} (f : ChainMap X Y) :
    ChainMap (totalConeObj (mappingCone f)) (mappingCone (totalConeMap f)) where
  f n := swap4 (X.obj (n + 1 + 1)).n1 (Y.obj (n + 1)).n1 (X.obj (n + 1)).n2 (Y.obj n).n2
  comm n := by
    have hfwd := (totalConeConeFwd f).comm n
    have h1 := congrArg (fun m => A.comp (swap4 (X.obj (n + 1 + 1 + 1)).n1 (Y.obj (n + 1 + 1)).n1
      (X.obj (n + 1 + 1)).n2 (Y.obj (n + 1)).n2) (A.comp m (swap4 (X.obj (n + 1 + 1)).n1
      (Y.obj (n + 1)).n1 (X.obj (n + 1)).n2 (Y.obj n).n2))) hfwd
    dsimp only [totalConeConeFwd] at h1
    have hL : A.comp (A.comp ((totalConeObj (mappingCone f)).d n)
        (swap4 (X.obj (n + 1 + 1)).n1 (X.obj (n + 1)).n2 (Y.obj (n + 1)).n1 (Y.obj n).n2))
        (swap4 (X.obj (n + 1 + 1)).n1 (Y.obj (n + 1)).n1 (X.obj (n + 1)).n2 (Y.obj n).n2) =
        (totalConeObj (mappingCone f)).d n :=
      ((A.comp_assoc _ _ _).symm.trans
        (congrArg (A.comp ((totalConeObj (mappingCone f)).d n))
          (swap4_inv (X.obj (n + 1 + 1)).n1 (Y.obj (n + 1)).n1 (X.obj (n + 1)).n2 (Y.obj n).n2))).trans
        (A.comp_id _)
    have hR : A.comp (swap4 (X.obj (n + 1 + 1 + 1)).n1 (Y.obj (n + 1 + 1)).n1 (X.obj (n + 1 + 1)).n2 (Y.obj (n + 1)).n2)
        (A.comp (A.comp (swap4 (X.obj (n + 1 + 1 + 1)).n1 (X.obj (n + 1 + 1)).n2 (Y.obj (n + 1 + 1)).n1 (Y.obj (n + 1)).n2)
          ((mappingCone (totalConeMap f)).d n))
          (swap4 (X.obj (n + 1 + 1)).n1 (Y.obj (n + 1)).n1 (X.obj (n + 1)).n2 (Y.obj n).n2)) =
        A.comp ((mappingCone (totalConeMap f)).d n)
          (swap4 (X.obj (n + 1 + 1)).n1 (Y.obj (n + 1)).n1 (X.obj (n + 1)).n2 (Y.obj n).n2) :=
      ((congrArg (A.comp _) (A.comp_assoc _ _ _).symm).trans
        (A.comp_assoc _ _ _)).trans
        ((congrArg (fun m => A.comp m _)
          (swap4_inv (X.obj (n + 1 + 1 + 1)).n1 (X.obj (n + 1 + 1)).n2 (Y.obj (n + 1 + 1)).n1 (Y.obj (n + 1)).n2)).trans
          (A.id_comp _))
    exact hR.symm.trans (h1.symm.trans (congrArg (A.comp _) hL))

private theorem totalConeCone_fwd_bwd {A : AddCat} {X Y : BComplex (ArrowCat A)} (f : ChainMap X Y) :
    ChainMap.comp (totalConeConeFwd f) (totalConeConeBwd f) = ChainMap.id (totalConeObj (mappingCone f)) :=
  chainMap_ext fun _ => swap4_inv _ _ _ _

private theorem totalConeCone_bwd_fwd {A : AddCat} {X Y : BComplex (ArrowCat A)} (f : ChainMap X Y) :
    ChainMap.comp (totalConeConeBwd f) (totalConeConeFwd f) = ChainMap.id (mappingCone (totalConeMap f)) :=
  chainMap_ext fun _ => swap4_inv _ _ _ _

private theorem totalCone_cone_contractible {A : AddCat} {X Y : BComplex (ArrowCat A)} (f : ChainMap X Y)
    (hX : Contractible (totalConeObj X)) (hY : Contractible (totalConeObj Y)) :
    Contractible (totalConeObj (mappingCone f)) :=
  contractible_of_iso (totalConeConeFwd f) (totalConeConeBwd f) (totalConeCone_fwd_bwd f)
    (contractible_cone (totalConeMap f) hX hY)

/-- `totalConeObj` sends every `M ∈ ⟨deg0Complex RepA2 repP1⟩` to a contractible complex in `K^b(FreeAb)`. -/
private theorem totalCone_contractible_N {M : BComplex RepA2}
    (hM : (thickGenSubcat RepA2 (fun C => C = deg0Complex RepA2 repP1)).mem M) :
    Contractible (totalConeObj M) := by
  induction hM with
  | of_mem h => subst h; exact totalCone_P1_contractible
  | zero =>
    refine ⟨fun _ => FreeAb.zero _ _, fun n => ?_⟩
    dsimp only [ChainMap.id, ChainMap.zero, totalConeObj, mappingCone, arrowComp1, arrowComp2,
      zeroComplex, RepA2, ArrowCat]
    rw [FreeAb.comp_zero, FreeAb.zero_comp, FreeAb.zero_add, FreeAb.zero_add]
    apply biprod_ext_in
    · rw [FreeAb.comp_id, FreeAb.comp_zero, ← FreeAb.id_comp (FreeAb.fst _ _), FreeAb.id_zeroObj, FreeAb.zero_comp]
    · rw [FreeAb.comp_id, FreeAb.comp_zero, ← FreeAb.id_comp (FreeAb.snd _ _), FreeAb.id_zeroObj, FreeAb.zero_comp]
  | htpy f hf _ ih =>
    rcases hf with ⟨g, _, hfg⟩
    have hfg' : ChainHomotopy (ChainMap.comp (totalConeMap f) (totalConeMap g))
        (ChainMap.id (totalConeObj _)) := by
      have h1 := (totalConeFunctor FreeAb).map_htpy hfg
      rw [(totalConeFunctor FreeAb).map_comp, (totalConeFunctor FreeAb).map_id] at h1
      exact kbMk_eq_iff.mp h1
    have h0 : ChainHomotopy (ChainMap.comp (totalConeMap f) (totalConeMap g))
        (ChainMap.zero _ _) := by
      have ha : ChainMap.comp (totalConeMap f) (totalConeMap g) =
          ChainMap.comp (totalConeMap f) (ChainMap.comp (ChainMap.id _) (totalConeMap g)) := by
        rw [chainMap_id_comp]
      rw [ha]
      have hb := htpy_comp_left (totalConeMap f) (htpy_comp_right (totalConeMap g) ih)
      have hz : ChainMap.comp (totalConeMap f) (ChainMap.comp (ChainMap.zero _ _) (totalConeMap g)) =
          ChainMap.zero _ _ := chainMap_ext fun _ => by
        dsimp only [ChainMap.comp, ChainMap.zero]
        rw [FreeAb.zero_comp, FreeAb.comp_zero]
      exact htpy_trans hb (by rw [hz]; exact htpy_refl _)
    exact htpy_trans (htpy_symm hfg') h0
  | shift _ ih => exact totalCone_shift_contractible ih
  | unshift _ ih => exact totalCone_unshift_contractible ih
  | cone f _ _ ihX ihY => exact totalCone_cone_contractible f ihX ihY

/-- Part 4: Concrete non-degenerate separation on `Rep_ℤ(A_2)` with `S = {P₁}`. -/
private theorem part4_repA2_separation :
    ∃ (B : AddCat) (P₁ S₁ S₂ : B.Obj),
      B.id P₁ ≠ B.zero P₁ P₁ ∧
      B.id S₁ ≠ B.zero S₁ S₁ ∧
      B.id S₂ ≠ B.zero S₂ S₂ ∧
      let N := thickGenSubcat B (fun C => C = deg0Complex B P₁)
      RightOrth N (deg0Complex B S₂) ∧
      LeftOrth N (deg0Complex B S₁) ∧
      (∃ q₁ q₂ : VerdierHom N (deg0Complex B S₁) (deg0Complex B S₁), q₁ ≠ q₂) ∧
      (∃ r₁ r₂ : VerdierHom N (deg0Complex B S₂) (unshiftComplex (deg0Complex B S₁)), r₁ ≠ r₂) ∧
      (∀ (Q : AddCat) (π : AddFunctor B Q)
        (k₁ k₂ : KbHom (mapComplex π (deg0Complex B S₂))
                       (mapComplex π (unshiftComplex (deg0Complex B S₁)))),
        k₁ = k₂) := by
  let N := thickGenSubcat RepA2 (fun C => C = deg0Complex RepA2 repP1)
  refine ⟨RepA2, repP1, repS1, repS2, repP1_nonzero, repS1_nonzero, repS2_nonzero,
    repA2_rightOrth_S2, repA2_leftOrth_S1, ?_, ?_, ?_⟩
  · -- Nonzero endomorphism of `deg0Complex RepA2 repS1` in `VerdierHom N`
    have hId : InW N (ChainMap.id (deg0Complex RepA2 repS1)) := inW_id N _
    refine ⟨locRoof N hId (ChainMap.id (deg0Complex RepA2 repS1)),
      locRoof N hId (ChainMap.zero (deg0Complex RepA2 repS1) (deg0Complex RepA2 repS1)), ?_⟩
    intro hEq
    have hHtpy := (part2_leftOrth N (deg0Complex RepA2 repS1) (deg0Complex RepA2 repS1) hId
      repA2_leftOrth_S1).1 _ _ hEq
    rcases hHtpy with ⟨h, hh⟩
    have h0 := hh (-1)
    dsimp only [ChainMap.id, ChainMap.zero, deg0Complex] at h0
    have h01 : (-1 : Int) + 1 = 0 := by omega
    simp only [RepA2.zero_add] at h0
    exact repS1_nonzero h0
  · -- Explicit nonzero Verdier roof `deg0Complex RepA2 repS2 → unshiftComplex (deg0Complex RepA2 repS1)`
    let u_sep := pb_u (deg0Map repIota) (ChainMap.zero (zeroComplex RepA2) (deg0Complex RepA2 repP1))
    let Z_sep : BComplex RepA2 := unshiftComplex (mappingCone u_sep)
    let t_sep : ChainMap Z_sep (deg0Complex RepA2 repS2) :=
      ChainMap.comp (biprodFst (deg0Complex RepA2 repS2) (zeroComplex RepA2)) (unshiftConeProj u_sep)
    have hZeroP1 : InW N (ChainMap.zero (zeroComplex RepA2) (deg0Complex RepA2 repP1)) :=
      N.mem_htpy (coneZeroFromZeroInr (deg0Complex RepA2 repP1))
        (coneZeroFromZero_htpy (deg0Complex RepA2 repP1)) (ThickGen.of_mem rfl)
    have ht_sep : InW N t_sep := pb_t_inW (deg0Map repIota)
      (ChainMap.zero (zeroComplex RepA2) (deg0Complex RepA2 repP1)) hZeroP1
    let f_sep : ChainMap Z_sep (unshiftComplex (deg0Complex RepA2 repS1)) :=
      { f := fun n =>
          if hn : n = 1 then
            cast (congrArg (fun m => RepA2.Hom (Z_sep.obj m) ((unshiftComplex (deg0Complex RepA2 repS1)).obj m)) hn.symm)
              (RepA2.comp repPi (RepA2.snd _ _))
          else RepA2.zero _ _
        comm := fun n => by
          have hd0 : (unshiftComplex (deg0Complex RepA2 repS1)).d n = RepA2.zero _ _ := by
            dsimp only [unshiftComplex, deg0Complex]
            have hgen : ∀ (m : Int) (hm : n - 1 + 1 = m),
                RepA2.neg (cast (congrArg (fun k => RepA2.Hom ((deg0Complex RepA2 repS1).obj (n - 1))
                  ((deg0Complex RepA2 repS1).obj k)) hm) (RepA2.zero _ _)) = RepA2.zero _ _ := by
              intro m hm; subst hm; exact neg_zero RepA2 _ _
            exact hgen (n + 1 - 1) (by omega)
          rw [hd0, RepA2.zero_comp]
          by_cases hn : n + 1 = 1
          · have hn0 : n = 0 := by omega
            subst hn0
            dsimp only [↓reduceDIte, cast, Z_sep, unshiftComplex, mappingCone, u_sep, pb_u,
              biprodComplex, deg0Complex, zeroComplex, deg0Map, ChainMap.zero]
            symm
            apply arrowHom_ext
            · funext i j; dsimp [RepA2, ArrowCat, FreeAb, repPi, repIota, repS2, repP1, repS1, fa0, fa1, finSum]; omega
            · funext i; exact Fin.elim0 i
          · simp only [hn, ↓reduceDIte, RepA2.zero_comp] }
    let r₁ : VerdierHom N (deg0Complex RepA2 repS2) (unshiftComplex (deg0Complex RepA2 repS1)) :=
      Quot.mk (@RoofStep RepA2 N _ _) ⟨Z_sep, t_sep, ht_sep, f_sep⟩
    let r₀ : VerdierHom N (deg0Complex RepA2 repS2) (unshiftComplex (deg0Complex RepA2 repS1)) :=
      locRoof N (inW_id N _) (ChainMap.zero _ _)
    refine ⟨r₁, r₀, ?_⟩
    intro hEq
    have hInv : ∀ {X Y : BComplex RepA2} (s : ChainMap X Y), InW N s →
        IsCatIso ((totalConeFunctor FreeAb).map s) := by
      intro X Y s hs
      have hC : Contractible (mappingCone (totalConeMap s)) :=
        contractible_of_iso (totalConeConeBwd s) (totalConeConeFwd s) (totalConeCone_bwd_fwd s)
          (totalCone_contractible_N hs)
      rcases isHomotopyEquiv_of_cone_contractible (totalConeMap s) hC with ⟨g, hgs, hsg⟩
      exact ⟨kbMk g, Quot.sound hgs, Quot.sound hsg⟩
    rcases part1_universal N (kbPlainCat FreeAb) (totalConeFunctor FreeAb) hInv with ⟨Φ, hΦ, _⟩
    have hΦr1 := hΦ ⟨Z_sep, t_sep, ht_sep, f_sep⟩
    have hΦr0 := hΦ ⟨deg0Complex RepA2 repS2, ChainMap.id _, inW_id N _, ChainMap.zero (deg0Complex RepA2 repS2) (unshiftComplex (deg0Complex RepA2 repS1))⟩
    rw [(totalConeFunctor FreeAb).map_id, (kbPlainCat FreeAb).comp_id] at hΦr0
    have hzeroMap : totalConeMap (ChainMap.zero (deg0Complex RepA2 repS2)
        (unshiftComplex (deg0Complex RepA2 repS1))) = ChainMap.zero _ _ :=
      chainMap_ext fun n => by
        dsimp only [totalConeMap, ChainMap.zero]
        change FreeAb.add
          (FreeAb.comp (FreeAb.inl _ _) (FreeAb.comp (FreeAb.zero _ _) (FreeAb.fst _ _)))
          (FreeAb.comp (FreeAb.inr _ _) (FreeAb.comp (FreeAb.zero _ _) (FreeAb.snd _ _))) =
          FreeAb.zero _ _
        rw [FreeAb.zero_comp, FreeAb.comp_zero, FreeAb.zero_comp, FreeAb.comp_zero, FreeAb.zero_add]
    change (kbPlainCat FreeAb).comp (Φ r₁) (kbMk (totalConeMap t_sep)) = kbMk (totalConeMap f_sep) at hΦr1
    change Φ r₀ = kbMk (totalConeMap (ChainMap.zero (deg0Complex RepA2 repS2)
        (unshiftComplex (deg0Complex RepA2 repS1)))) at hΦr0
    rw [hEq, hΦr0, hzeroMap] at hΦr1
    have hcomp0 : (kbPlainCat FreeAb).comp
        (kbMk (ChainMap.zero (totalConeObj (deg0Complex RepA2 repS2))
          (totalConeObj (unshiftComplex (deg0Complex RepA2 repS1)))))
        (kbMk (totalConeMap t_sep)) =
        kbMk (ChainMap.zero (totalConeObj Z_sep)
          (totalConeObj (unshiftComplex (deg0Complex RepA2 repS1)))) :=
      congrArg kbMk (chainMap_ext fun _ => FreeAb.zero_comp _)
    have hΦr1' : kbMk (ChainMap.zero (totalConeObj Z_sep)
        (totalConeObj (unshiftComplex (deg0Complex RepA2 repS1)))) = kbMk (totalConeMap f_sep) :=
      hcomp0.symm.trans hΦr1
    have hHtpy : ChainHomotopy (totalConeMap f_sep) (ChainMap.zero _ _) :=
      kbMk_eq_iff.mp hΦr1'.symm
    rcases hHtpy with ⟨h, hh⟩
    have htarget_d : (totalConeObj (unshiftComplex (deg0Complex RepA2 repS1))).d (-1) =
        FreeAb.zero _ _ := by
      funext i j
      have hj := j.2
      dsimp [totalConeObj, mappingCone, arrowComp1, arrowComp2, unshiftComplex, deg0Complex,
        repS1, RepA2, ArrowCat, FreeAb, fa0, fa1] at hj
      omega
    have h0_raw := hh (-1)
    dsimp only [ChainMap.zero] at h0_raw
    rw [FreeAb.zero_add, htarget_d, FreeAb.zero_comp, FreeAb.zero_add] at h0_raw
    have h0 : (totalConeMap f_sep).f 0 = FreeAb.comp (h 0) ((totalConeObj Z_sep).d 0) := by
      have hgen : ∀ (m : Int) (hm : (-1 : Int) + 1 = m),
          (totalConeMap f_sep).f m = FreeAb.comp (h m) ((totalConeObj Z_sep).d m) := by
        intro m hm; subst hm; exact h0_raw
      exact hgen 0 (by omega)
    let v : FreeAb.Hom fa1 ((totalConeObj Z_sep).obj 0) := fun _ _ => 1
    have hZ_d0 : Z_sep.d 0 = RepA2.neg ((mappingCone u_sep).d (-1)) := by
      dsimp only [Z_sep, unshiftComplex]
      exact congrArg RepA2.neg (cast_eq _ _)
    have hdeg0_iota : (deg0Map repIota).f 0 = repIota := by
      dsimp only [deg0Map]
      rw [dif_pos rfl]
      exact cast_eq _ _
    have hdv : FreeAb.comp ((totalConeObj Z_sep).d 0) v = FreeAb.zero fa1 ((totalConeObj Z_sep).obj (0 + 1)) := by
      funext i j
      have hi := i.2
      have hj := j.2
      dsimp [totalConeObj, mappingCone, arrowComp1, arrowComp2, Z_sep, unshiftComplex, u_sep, pb_u,
        biprodComplex, deg0Complex, zeroComplex, repS2, repP1, RepA2, ArrowCat, FreeAb, fa0, fa1] at hi hj
      dsimp only [totalConeObj, mappingCone, arrowPhi, arrowComp1, arrowComp2]
      rw [hZ_d0]
      dsimp only [mappingCone, u_sep, pb_u]
      have hu0 : (deg0Map repIota).f (-1 + 1) = repIota := hdeg0_iota
      rw [hu0]
      dsimp [Z_sep, unshiftComplex, mappingCone, u_sep, pb_u, biprodComplex, deg0Complex,
        zeroComplex, ChainMap.zero, repIota, repS2, repP1, RepA2, ArrowCat, FreeAb, fa0, fa1,
        v, finSum]
      have hi0 : i.1 = 0 := by omega
      have hj0 : j.1 = 0 := by omega
      simp [hi0]
    have hcomp := congrArg (fun m => FreeAb.comp m v) h0
    rw [← FreeAb.comp_assoc, hdv, FreeAb.comp_zero] at hcomp
    have hf_sep1 : f_sep.f (0 + 1) = RepA2.comp repPi
        (RepA2.snd ((biprodComplex (deg0Complex RepA2 repS2) (zeroComplex RepA2)).obj (1 - 1 + 1))
          ((deg0Complex RepA2 repP1).obj (1 - 1))) := by
      dsimp only [f_sep]
      rw [dif_pos (by omega)]
      exact cast_eq _ _
    have hf_sep0 : f_sep.f 0 = RepA2.zero (Z_sep.obj 0)
        ((unshiftComplex (deg0Complex RepA2 repS1)).obj 0) := by
      dsimp only [f_sep]
      rw [dif_neg (by omega)]
    have heval := congrArg (fun m => m ⟨0, by
      dsimp [totalConeObj, mappingCone, arrowComp1, arrowComp2, unshiftComplex, deg0Complex,
        repS1, RepA2, ArrowCat, FreeAb, fa0, fa1]; omega⟩ ⟨0, Nat.zero_lt_one⟩) hcomp
    dsimp only [totalConeMap, arrowComp1, arrowComp2] at heval
    rw [hf_sep1, hf_sep0] at heval
    dsimp [totalConeObj, arrowComp1, arrowComp2, Z_sep, unshiftComplex, mappingCone, u_sep, pb_u,
      biprodComplex, deg0Complex, zeroComplex, repPi, repS1, repS2, repP1, RepA2, ArrowCat, FreeAb,
      fa0, fa1, v, finSum] at heval
    simp at heval
  · -- Subsingleton in `K^b(Q)` for any additive functor `π : AddFunctor RepA2 Q`
    intro Q π k₁ k₂
    induction k₁ using Quot.ind with
    | _ f =>
      induction k₂ using Quot.ind with
      | _ g =>
        apply congrArg kbMk
        apply chainMap_ext
        intro n
        have hQzero : Q.id (π.obj RepA2.zeroObj) = Q.zero (π.obj RepA2.zeroObj) (π.obj RepA2.zeroObj) := by
          rw [← π.map_id, RepA2.id_zeroObj, π.map_zero]
        by_cases hn : n = 0
        · subst hn
          dsimp only [mapComplex, unshiftComplex, deg0Complex]
          have hf0 := zeroObj_hom_eq_right Q hQzero (f.f 0)
          have hg0 := zeroObj_hom_eq_right Q hQzero (g.f 0)
          exact hf0.trans hg0.symm
        · have hZ : Q.id ((mapComplex π (deg0Complex RepA2 repS2)).obj n) =
              Q.zero ((mapComplex π (deg0Complex RepA2 repS2)).obj n)
                     ((mapComplex π (deg0Complex RepA2 repS2)).obj n) := by
            dsimp only [mapComplex, deg0Complex]; rw [if_neg hn]; exact hQzero
          have hf0 := zeroObj_hom_eq Q hZ (f.f n)
          have hg0 := zeroObj_hom_eq Q hZ (g.f n)
          exact hf0.trans hg0.symm

end OMA.P_mo_71402

/-- Complete proof of `OMA.S_mo_71402.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_71402.main := by
  refine ⟨?_, ?_, ?_, OMA.P_mo_71402.part4_repA2_separation⟩
  · intro B N
    exact ⟨OMA.P_mo_71402.inW_id N, OMA.P_mo_71402.part1_kill_mem N, OMA.P_mo_71402.part1_universal N⟩
  · intro B N X Y hId
    exact ⟨OMA.P_mo_71402.part2_rightOrth N X Y hId,
           OMA.P_mo_71402.part2_leftOrth N X Y hId,
           OMA.P_mo_71402.part2_bousfield N X Y⟩
  · intro B S
    exact ⟨OMA.P_mo_71402.part3_ideal_vanishes B S, OMA.P_mo_71402.part3_quotient_functor B S⟩
