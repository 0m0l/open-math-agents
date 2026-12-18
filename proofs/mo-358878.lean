import OMAStatements.S_mo_358878

open OMA.S_mo_358878

namespace OMA.P_mo_358878

variable {Obj : Type} {Hom : Obj → Obj → Type}
variable {X Y Z : Obj → Type}
variable {mx : ∀ A B : Obj, Hom A B → X B → X A}
variable {my : ∀ A B : Obj, Hom A B → Y B → Y A}
variable {mz : ∀ A B : Obj, Hom A B → Z B → Z A}

lemma isoOfInverse {e : ∀ T, X T → Y T}
    (he : IsNatTrans mx my e) (d : ∀ T, Y T → X T)
    (ld : ∀ T x, d T (e T x) = x) (rd : ∀ T y, e T (d T y) = y) :
    IsNatIso mx my e := by
  refine ⟨he, d, ?_, ld, rd⟩
  intro A B f y
  apply (fun (a b : X A) (h : e A a = e A b) =>
    (ld A a).symm.trans ((congrArg (d A) h).trans (ld A b)))
  rw [rd, he, rd]

lemma repTransfer {comp : ∀ A B C : Obj, Hom B C → Hom A B → Hom A C}
    {e : ∀ T, X T → Y T} (he : IsNatIso mx my e)
    (hr : IsRepresentable Hom comp Y my) : IsRepresentable Hom comp X mx := by
  obtain ⟨R, a, ha, b, _, ba, ab⟩ := hr
  obtain ⟨he, d, _, de, ed⟩ := he
  refine ⟨R, fun T x => a T (e T x), isoOfInverse ?_ (fun T r => d T (b T r)) ?_ ?_⟩
  · intro A B f x
    change a A (e A (mx A B f x)) = comp A B R (a B (e B x)) f
    rw [he, ha]
  · intro T x
    change d T (b T (a T (e T x))) = x
    rw [ba, de]
  · intro T r
    change a T (e T (d T (b T r))) = r
    rw [ed, ab]

lemma sectionNat {cid : ∀ T : Obj, Hom T T}
    {comp : ∀ A B C : Obj, Hom B C → Hom A B → Hom A C}
    (h : IsPresheaf cid comp Y my) (S : Obj) (y : Y S) :
    IsNatTrans (fun A B f g => comp A B S g f) my (fun T f => my T S f y) :=
  fun A B f g => h.2 A B S g f y

end OMA.P_mo_358878

open OMA.P_mo_358878

theorem OMA.solution : type_of% @OMA.S_mo_358878.main := by
  intro Obj Hom cid comp X Y Z mx my mz hc hx hy hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F hF S G hG
    have hEq (T) (f : Hom T S) : G T f = my T S f (G S (cid S)) := by
      have h := hG T S f (cid S)
      change G T (comp T S S (cid S) f) = _ at h
      rwa [hc.1] at h
    refine ⟨hEq, sectionNat hy S (G S (cid S)), ?_⟩
    refine ⟨fun T p => ⟨p.val, p.property.trans (hEq T p.val.2)⟩, ?_⟩
    refine isoOfInverse ?_ (fun T p => ⟨p.val, p.property.trans (hEq T p.val.2).symm⟩) ?_ ?_
    · intro A B f p
      exact Subtype.ext rfl
    · intro T p
      exact Subtype.ext rfl
    · intro T p
      exact Subtype.ext rfl
  · intro hid S y hS
    refine ⟨S, fun T p => p.val.2, ?_⟩
    refine isoOfInverse ?_ (fun T f => ⟨(mx T S f y, f), rfl⟩) ?_ ?_
    · intro A B f p
      rfl
    · intro T p
      exact Subtype.ext (Prod.ext p.property.symm rfl)
    · intro T f
      rfl
  · intro F hF H hH hπ hrep S z hzS
    apply repTransfer (e := fun T p => ⟨(p.val.1.val.1, p.val.2), by
      have hp := congrArg (H T) p.property
      exact p.val.1.property.trans (hp.trans (hH T S p.val.2 z))⟩)
      ?_ (hrep S (H S z) (sectionNat hy S (H S z)))
    refine isoOfInverse ?_ (fun T p => ⟨(⟨(p.val.1, mz T S p.val.2 z),
      p.property.trans (hH T S p.val.2 z).symm⟩, p.val.2), rfl⟩) ?_ ?_
    · intro A B f p
      exact Subtype.ext rfl
    · intro T p
      exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl p.property.symm)) rfl)
    · intro T p
      exact Subtype.ext rfl
  · intro F hF G hG hGF hrepF hrepG S z hzS
    obtain ⟨R, a, ha, b, hb, ba, ab⟩ := hrepG S z hzS
    let y : Y R := (b R (cid R)).val.1
    have hyR (T : Obj) (f : Hom T R) : my T R f y = (b T f).val.1 := by
      have h := hb T R f (cid R)
      change (b T (comp T R R (cid R) f)) =
        fibProdMap my mz (fun A B f g => comp A B S g f) G
          (fun U g => mz U S g z) hG hzS T R f (b R (cid R)) at h
      rw [hc.1] at h
      exact (congrArg (fun p => p.val.1) h).symm
    let q (T : Obj) (p : FibProd X Z (fun U => Hom U S)
        (fun U x => G U (F U x)) (fun U f => mz U S f z) T) :
        FibProd Y Z (fun U => Hom U S) G (fun U f => mz U S f z) T :=
      ⟨(F T p.val.1, p.val.2), p.property⟩
    apply repTransfer (e := fun T p => ⟨(p.val.1, a T (q T p)), by
      exact ((hyR T _).trans (congrArg (fun u => u.val.1) (ba T (q T p)))).symm⟩)
      ?_ (hrepF R y (sectionNat hy R y))
    refine isoOfInverse ?_ (fun T p => ⟨(p.val.1, (b T p.val.2).val.2), by
      have h := p.property.trans (hyR T p.val.2)
      exact (congrArg (G T) h).trans (b T p.val.2).property⟩) ?_ ?_
    · intro A B f p
      apply Subtype.ext
      refine Prod.ext rfl ?_
      have hn : q A (fibProdMap mx mz (fun U V g k => comp U V S k g)
          (fun U x => G U (F U x)) (fun U g => mz U S g z) hGF hzS A B f p) =
          fibProdMap my mz (fun U V g k => comp U V S k g)
            G (fun U g => mz U S g z) hG hzS A B f (q B p) :=
        Subtype.ext (Prod.ext (hF A B f p.val.1) rfl)
      change a A _ = comp A B R (a B (q B p)) f
      rw [hn]
      exact ha A B f (q B p)
    · intro T p
      exact Subtype.ext (Prod.ext rfl (congrArg (fun u => u.val.2) (ba T (q T p))))
    · intro T p
      apply Subtype.ext
      refine Prod.ext rfl ?_
      refine (congrArg (a T) ?_).trans
        (ab T p.val.2)
      exact Subtype.ext (Prod.ext (p.property.trans (hyR T p.val.2)) rfl)
  · intro F S y Iso idIso eqOfIso uniq T
    refine ⟨fun p => ⟨p.1, eqOfIso T _ _ p.2⟩,
      fun p => ⟨p.val, Eq.rec (motive := fun v _ => Iso T (F T p.val.1) v) (idIso T (F T p.val.1)) p.property⟩, ?_, ?_⟩
    · intro p
      have aux (u v : Y T) (α : Iso T u v) (h : u = v) :
          (Eq.rec (motive := fun w _ => Iso T u w) (idIso T u) h) = α := by
        subst v
        exact (uniq T u α).symm
      cases p with
      | mk p α =>
        exact congrArg (Sigma.mk p) (aux _ _ α (eqOfIso T _ _ α))
    · intro p
      exact Subtype.ext rfl
