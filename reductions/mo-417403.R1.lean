import OMAStatements.S_mo_417403

-- Credit: @bigdegenenergy.
namespace OMA.R_mo_417403_R1

open S_mo_417403

/-- Colimits in simplicial sets are universal: change of base preserves them. -/
def H1 : Prop :=
  (∀ {T S T' S' X : SSet} {f : SSetHom T S} {g : SSetHom T T'}
    {h : SSetHom S S'} {F : SSetHom T' S'} (p : SSetHom X S'),
    IsPushoutSquare f g h F →
    ∃ gX : SSetHom (sPullback p (sComp h f)) (sPullback p F),
      IsPushoutSquare (sPullbackLift p h f) gX (sPullbackFst p h) (sPullbackFst p F)) ∧
  (∀ {J : Type} (D : Diag J) {S X : SSet} (c : Cocone D S) (p : SSetHom X S),
    IsColimit D c → IsColimit (pullbackDiag D c p) (pullbackCocone D c p)) ∧
  (∀ {J : Type} (D : Diag J) {A S X : SSet} (c : Cocone D A) (d : Cocone D S)
    (h : SSetHom A S) (p : SSetHom X S) (e : ∀ j, sComp h (c.leg j) = d.leg j),
    IsColimit D c → IsColimit (pullbackDiag D d p)
      ({
        leg := fun j =>
          { app := fun n z => ⟨(z.val.1, (c.leg j).app n z.val.2), z.property.trans
              ((congrFun (congrArg (fun k => k.app n) (e j)) z.val.2).symm)⟩
            naturality := fun φ z => Subtype.ext (Prod.ext rfl ((c.leg j).naturality φ z.val.2)) }
        comm := fun {j k} u => by
          unfold sComp
          congr 1
          funext n z
          exact Subtype.ext (Prod.ext rfl (congrFun
            (congrArg (fun m => m.app n) (c.comm u)) z.val.2)) }
        : Cocone (pullbackDiag D d p) (sPullback p h)))

/-- Cartesian fibrations are stable under change of base. -/
def H2 : Prop :=
  ∀ {X S T : SSet} (p : SSetHom X S) (g : SSetHom T S),
    IsCartesianFibration p → IsCartesianFibration (sPullbackSnd p g)

/-- The left class of any lifting relation is weakly saturated. -/
def H3 : Prop :=
  ∀ (Fib : ∀ {X S : SSet}, SSetHom X S → Prop), IsWeaklySaturated (LLP Fib)

/-- Levelwise injectivity can be tested by a class of right lifting maps. -/
def H4 : Prop :=
  ∃ (Fib : ∀ {X S : SSet}, SSetHom X S → Prop),
    ∀ {A B : SSet} (f : SSetHom A B), IsMono f ↔ LLP Fib f

section

private theorem hom_ext {A B : SSet} {f g : SSetHom A B}
    (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  have hh : f.app = g.app := funext fun n => funext (h n)
  cases f
  cases g
  cases hh
  rfl

private theorem at_app {A B : SSet} {f g : SSetHom A B} (h : f = g)
    (n : Nat) (x : A.obj n) : f.app n x = g.app n x :=
  congrFun (congrArg (fun k => k.app n) h) x

private theorem assoc {A B C D : SSet} (h : SSetHom C D) (g : SSetHom B C)
    (f : SSetHom A B) : sComp h (sComp g f) = sComp (sComp h g) f := rfl

private theorem id_comp {A B : SSet} (f : SSetHom A B) : sComp (sId B) f = f := by
  apply hom_ext
  intros
  rfl

private theorem comp_id {A B : SSet} (f : SSetHom A B) : sComp f (sId A) = f := by
  apply hom_ext
  intros
  rfl

private theorem pb_pair {D X T S : SSet} {p : SSetHom X S} {f : SSetHom T S}
    (a : SSetHom D X) (b : SSetHom D T) (h : sComp p a = sComp f b) :
    ∃ k : SSetHom D (sPullback p f),
      sComp (sPullbackFst p f) k = a ∧ sComp (sPullbackSnd p f) k = b := by
  refine ⟨{ app := fun n x => ⟨⟨a.app n x, b.app n x⟩, at_app h n x⟩
            naturality := fun φ x => Subtype.ext (Prod.ext (a.naturality φ x)
              (b.naturality φ x)) }, ?_, ?_⟩ <;> apply hom_ext <;> intros <;> rfl

private theorem pb_ext {D X T S : SSet} {p : SSetHom X S} {f : SSetHom T S}
    {a b : SSetHom D (sPullback p f)}
    (h₁ : sComp (sPullbackFst p f) a = sComp (sPullbackFst p f) b)
    (h₂ : sComp (sPullbackSnd p f) a = sComp (sPullbackSnd p f) b) : a = b := by
  apply hom_ext
  intro n x
  exact Subtype.ext (Prod.ext (at_app h₁ n x) (at_app h₂ n x))

private theorem pb_comm {X T S : SSet} (p : SSetHom X S) (f : SSetHom T S) :
    sComp p (sPullbackFst p f) = sComp f (sPullbackSnd p f) :=
  hom_ext fun _ z => z.property

private theorem pull_lifting {A B X S T : SSet} (j : SSetHom A B)
    (p : SSetHom X S) (g : SSetHom T S)
    (u : SSetHom A (sPullback p g)) (v : SSetHom B T)
    (c : sComp (sPullbackSnd p g) u = sComp v j)
    (fill : sComp p (sComp (sPullbackFst p g) u) = sComp (sComp g v) j →
      ∃ l : SSetHom B X, sComp l j = sComp (sPullbackFst p g) u ∧
        sComp p l = sComp g v) :
    ∃ l : SSetHom B (sPullback p g), sComp l j = u ∧
      sComp (sPullbackSnd p g) l = v := by
  obtain ⟨l, hl₁, hl₂⟩ := fill (by rw [assoc, pb_comm, ← assoc, c, assoc])
  obtain ⟨k, hk₁, hk₂⟩ := pb_pair l v hl₂
  refine ⟨k, pb_ext ?_ ?_, hk₂⟩
  · rw [assoc, hk₁, hl₁]
  · rw [assoc, hk₂, c]

private theorem cart_edge_pull {X S T : SSet} (p : SSetHom X S) (g : SSetHom T S)
    (e : (sPullback p g).obj 1) (he : IsCartesianEdge p e.val.1) :
    IsCartesianEdge (sPullbackSnd p g) e := by
  intro n hn u v c h
  apply pull_lifting _ p g u v c
  intro hc
  apply he n hn (sComp (sPullbackFst p g) u) (sComp g v) hc
  exact congrArg (fun z : (sPullback p g).obj 1 => z.val.1) h

private theorem cart_stability : H2 := by
  intro X S T p g hp
  refine ⟨?_, ?_⟩
  · intro n i hi hn u v c
    exact pull_lifting _ p g u v c (hp.1 n i hi hn _ _)
  · intro e x h
    change x.val.2 = T.map targetVertexMap e at h
    have hc : p.app 0 x.val.1 = S.map targetVertexMap (g.app 1 e) := by
      rw [← g.naturality, ← h]
      exact x.property
    obtain ⟨e', he', ht, hg⟩ := hp.2 (g.app 1 e) x.val.1 hc
    let z : (sPullback p g).obj 1 := ⟨⟨e', e⟩, hg⟩
    exact ⟨z, cart_edge_pull p g z he', Subtype.ext (Prod.ext ht h.symm), rfl⟩

private theorem pasting {X S S' T : SSet} (p : SSetHom X S') (h : SSetHom S S')
    (f : SSetHom T S) :
    Nonempty (ArrowIso (sPullbackFst (sPullbackSnd p h) f) (sPullbackLift p h f)) := by
  let a : SSetHom (sPullback (sPullbackSnd p h) f) (sPullback p (sComp h f)) :=
    { app := fun n z => ⟨⟨z.val.1.val.1, z.val.2⟩,
          z.val.1.property.trans (congrArg (h.app n) z.property)⟩
      naturality := fun _ _ => rfl }
  let b : SSetHom (sPullback p (sComp h f)) (sPullback (sPullbackSnd p h) f) :=
    { app := fun n z => ⟨⟨⟨⟨z.val.1, f.app n z.val.2⟩, z.property⟩, z.val.2⟩, rfl⟩
      naturality := fun φ z => Subtype.ext (Prod.ext
        (Subtype.ext (Prod.ext rfl (f.naturality φ z.val.2))) rfl) }
  refine ⟨⟨⟨a,b,?_ ,?_⟩, ⟨sId _, sId _, rfl,rfl⟩, ?_⟩⟩
  · apply hom_ext
    intro n z
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl z.property.symm)) rfl)
  · apply hom_ext
    intros
    rfl
  · apply hom_ext
    intro n z
    exact Subtype.ext (Prod.ext rfl z.property)

private theorem retract_of_iso {A B A' B' : SSet} {f : SSetHom A B} {g : SSetHom A' B'}
    (e : ArrowIso f g) : IsRetract g f := by
  obtain ⟨⟨a, ai, ha, hai⟩, ⟨b, bi, hb, hbi⟩, c⟩ := e
  refine ⟨ai, a, bi, b, hai, hbi, ?_, c.symm⟩
  apply hom_ext
  intro n x
  have h₁ := at_app c n (ai.app n x)
  have h₂ := at_app hai n x
  have h₃ := at_app hb n (f.app n (ai.app n x))
  change b.app n (f.app n (ai.app n x)) = g.app n (a.app n (ai.app n x)) at h₁
  change a.app n (ai.app n x) = x at h₂
  change bi.app n (b.app n (f.app n (ai.app n x))) = _ at h₃
  rw [h₂] at h₁
  exact h₃.symm.trans (congrArg (bi.app n) h₁)

private theorem pull_step (stable : H2) {W : ∀ {A B : SSet}, SSetHom A B → Prop}
    (w : IsWeaklySaturated W) {X S T B : SSet}
    (p : SSetHom X B) (hp : IsCartesianFibration p) (h : SSetHom S B)
    (f : SSetHom T S) (g : SSetHom T B) (e : sComp h f = g)
    (l : SSetHom (sPullback p g) (sPullback p h))
    (hl : ∀ n z, (l.app n z).val = (z.val.1, f.app n z.val.2))
    (hf : CartBaseChange W f) : W l := by
  subst g
  have el : l = sPullbackLift p h f := hom_ext fun n z => Subtype.ext (hl n z)
  rw [el]
  obtain ⟨a⟩ := pasting p h f
  exact w.1 a (hf _ (stable p h hp))

private theorem pull_transfinite (stable : H2) (universal : H1)
    {W : ∀ {A B : SSet}, SSetHom A B → Prop} (w : IsWeaklySaturated W)
    {A B : SSet} {f : SSetHom A B} (hf : IsTransfiniteCompOf (CartBaseChange W) f) :
    CartBaseChange W f := by
  obtain ⟨D, c, eA, hc, ef, steps⟩ := hf
  intro X p hp
  let E : TransfiniteDiag :=
    { I := D.I
      le := D.le
      wo := D.wo
      bot := D.bot
      bot_le := D.bot_le
      obj := (pullbackDiag D.toDiag c p).obj
      map := fun h => (pullbackDiag D.toDiag c p).map ⟨h⟩
      map_id := by
        intro a
        apply hom_ext
        intro n z
        exact Subtype.ext (Prod.ext rfl (at_app (D.map_id a) n z.val.2))
      map_comp := by
        intro a b d hab hbd
        apply hom_ext
        intro n z
        exact Subtype.ext (Prod.ext rfl (at_app (D.map_comp hab hbd) n z.val.2))
      limit_colim := by
        intro β hβ hn
        let K : Diag {α : D.I // D.le α β ∧ α ≠ β} :=
          { Hom := fun a b => PLift (D.le a.val b.val)
            obj := fun a => D.obj a.val
            map := fun h => D.map h.down }
        let k : Cocone K (D.obj β) :=
          { leg := fun a => D.map a.property.1
            comm := fun h => (D.map_comp h.down _).symm }
        let d : Cocone K B :=
          { leg := fun a => c.leg a.val
            comm := fun u => c.comm u }
        exact universal.2.2 K k d (c.leg β) p (fun a => c.comm ⟨a.property.1⟩)
          (D.limit_colim β hβ hn) }
  let a : SSetHom (sPullback p f) (E.obj E.bot) :=
    { app := fun n z => ⟨⟨z.val.1, eA.toHom.app n z.val.2⟩,
        z.property.trans (at_app ef n z.val.2).symm⟩
      naturality := fun φ z => Subtype.ext (Prod.ext rfl (eA.toHom.naturality φ z.val.2)) }
  let b : SSetHom (E.obj E.bot) (sPullback p f) :=
    { app := fun n z => ⟨⟨z.val.1, eA.invHom.app n z.val.2⟩, by
        refine z.property.trans ?_
        exact (congrArg ((c.leg D.bot).app n) (at_app eA.right_inv n z.val.2)).symm.trans
          (at_app ef n (eA.invHom.app n z.val.2))⟩
      naturality := fun φ z => Subtype.ext (Prod.ext rfl (eA.invHom.naturality φ z.val.2)) }
  let ea : SSetIso (sPullback p f) (E.obj E.bot) :=
    ⟨a, b, hom_ext fun n z => Subtype.ext (Prod.ext rfl (at_app eA.left_inv n z.val.2)),
      hom_ext fun n z => Subtype.ext (Prod.ext rfl (at_app eA.right_inv n z.val.2))⟩
  apply w.2.2.1
  refine ⟨E, pullbackCocone D.toDiag c p, ea, universal.2.1 _ c p hc, ?_, ?_⟩
  · apply hom_ext
    intros
    rfl
  · intro α β h
    exact pull_step stable w p hp (c.leg β) (D.map h.1.1) (c.leg α)
      (c.comm ⟨h.1.1⟩) _ (fun _ _ => rfl) (steps α β h)

private theorem pull_retract (stable : H2) {W : ∀ {A B : SSet}, SSetHom A B → Prop}
    (w : IsWeaklySaturated W) {T S T' S' : SSet} {f : SSetHom T S} {F : SSetHom T' S'}
    (r : IsRetract F f) (hf : CartBaseChange W f) : CartBaseChange W F := by
  obtain ⟨iT,rT,iS,rS,ht,hs,ci,cr⟩ := r
  intro X p hp
  obtain ⟨a⟩ := pasting p rS f
  apply w.2.2.2 (f := sPullbackLift p rS f) ?_
    (w.1 a (hf _ (stable p rS hp)))
  let i : SSetHom (sPullback p F) (sPullback p (sComp rS f)) :=
    { app := fun n z => ⟨⟨z.val.1, iT.app n z.val.2⟩, by
        refine z.property.trans ?_
        have hi := congrArg (rS.app n) (at_app ci n z.val.2)
        have hr := at_app hs n (F.app n z.val.2)
        exact hr.symm.trans hi.symm⟩
      naturality := fun φ z => Subtype.ext (Prod.ext rfl (iT.naturality φ z.val.2)) }
  let j : SSetHom (sPullback p (sComp rS f)) (sPullback p F) :=
    { app := fun n z => ⟨⟨z.val.1, rT.app n z.val.2⟩,
        z.property.trans (at_app cr n z.val.2).symm⟩
      naturality := fun φ z => Subtype.ext (Prod.ext rfl (rT.naturality φ z.val.2)) }
  let k : SSetHom X (sPullback p rS) :=
    { app := fun n x => ⟨⟨x, iS.app n (p.app n x)⟩, (at_app hs n (p.app n x)).symm⟩
      naturality := fun φ x => Subtype.ext (Prod.ext rfl
        ((congrArg (iS.app _) (p.naturality φ x)).trans (iS.naturality φ _))) }
  refine ⟨i,j,k,sPullbackFst p rS,?_,?_,?_,?_⟩
  · exact hom_ext fun n z => Subtype.ext (Prod.ext rfl (at_app ht n z.val.2))
  · exact hom_ext fun _ _ => rfl
  · exact hom_ext fun n z => Subtype.ext (Prod.ext rfl
      ((at_app ci n z.val.2).trans (congrArg (iS.app n) z.property.symm)))
  · exact hom_ext fun _ _ => rfl

private theorem generated {W : ∀ {A B : SSet}, SSetHom A B → Prop}
    (w : IsWeaklySaturated W)
    (horns : ∀ n i hi hn, W (innerHornIncl n i hi hn))
    {A B : SSet} {f : SSetHom A B} (hf : InnerAnodyne f) : W f := by
  induction hf with
  | horn n i hi hn => exact horns n i hi hn
  | iso e _ ih => exact w.1 e ih
  | pushout sq _ ih => exact w.2.1 sq ih
  | transfinite D c eA f hc eq _ ih => exact w.2.2.1 ⟨D,c,eA,hc,eq,ih⟩
  | retract r _ ih => exact w.2.2.2 r ih

private theorem pull_pushout (universal : H1) (stable : H2)
    {W : ∀ {A B : SSet}, SSetHom A B → Prop} (w : IsWeaklySaturated W)
    {T S T' S' : SSet} {f : SSetHom T S} {g : SSetHom T T'}
    {h : SSetHom S S'} {F : SSetHom T' S'}
    (sq : IsPushoutSquare f g h F) (hf : CartBaseChange W f) : CartBaseChange W F := by
  intro X p hp
  obtain ⟨gX, sqX⟩ := universal.1 p sq
  obtain ⟨a⟩ := pasting p h f
  exact w.2.1 sqX (w.1 a (hf _ (stable p h hp)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_417403.main := by
  intro universal stable lifting mono
  have sat : IsWeaklySaturated (fun {_ _} f => IsMono f) := by
    obtain ⟨Fib, test⟩ := mono
    have w := lifting Fib
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro A B A' B' f g e hf
      exact (test g).2 (w.1 e ((test f).1 hf))
    · intro T S T' S' f g h F sq hf
      exact (test F).2 (w.2.1 sq ((test f).1 hf))
    · intro A B f hf
      obtain ⟨D,c,e,hc,eq,steps⟩ := hf
      exact (test f).2 (w.2.2.1 ⟨D,c,e,hc,eq,fun a b h => (test _).1 (steps a b h)⟩)
    · intro T' S' T S F f r hf
      exact (test F).2 (w.2.2.2 r ((test f).1 hf))
  refine ⟨⟨stable, pasting, universal.1, universal.2.1⟩, ⟨lifting, ?_⟩, ?_, ?_⟩
  · intro A B f hf
    refine ⟨generated (lifting IsInnerFibration) ?_ hf,
      generated sat (fun _ _ _ _ _ _ _ e => Subtype.ext e) hf⟩
    intro n i hi hn X S p hp
    exact hp n i hi hn
  · intro W w
    exact ⟨fun hf => pull_transfinite stable universal w hf,
      fun sq hf => pull_pushout universal stable w sq hf,
      fun r hf => pull_retract stable w r hf⟩
  · intro W w horns A B f hf
    have cw : IsWeaklySaturated (CartBaseChange W) :=
      ⟨fun e h => pull_retract stable w (retract_of_iso e) h,
        fun sq h => pull_pushout universal stable w sq h,
        fun h => pull_transfinite stable universal w h,
        fun r h => pull_retract stable w r h⟩
    intro X p hp
    exact @generated (CartBaseChange W) cw horns A B f hf X p hp

end

end OMA.R_mo_417403_R1
