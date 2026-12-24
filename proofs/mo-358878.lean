import OMAStatements.S_mo_358878

open OMA.S_mo_358878

namespace Pullback

variable {C : Type} {H : C → C → Type}
  {c : ∀ A B D, H B D → H A B → H A D}
  {U V : C → Type}
  {u : ∀ A B, H A B → U B → U A}
  {v : ∀ A B, H A B → V B → V A}

lemma transfer (rep : IsRepresentable H c V v)
    (a : ∀ T, U T → V T) (b : ∀ T, V T → U T)
    (ha : IsNatTrans u v a)
    (l : ∀ T x, b T (a T x) = x)
    (r : ∀ T y, a T (b T y) = y) :
    IsRepresentable H c U u := by
  obtain ⟨S, e, he, d, hd, l', r'⟩ := rep
  refine ⟨S, fun T x => e T (a T x), ?_, fun T y => b T (d T y), ?_, ?_, ?_⟩
  · intro A B f x
    exact (congrArg (e A) (ha A B f x)).trans (he A B f _)
  · intro A B f y
    refine (congrArg (b A) (hd A B f y)).trans ?_
    exact (congrArg (b A) ((ha A B f (b B (d B y))).trans
      (congrArg (v A B f) (r B (d B y))))).symm.trans (l A _)
  · intro T x
    exact (congrArg (b T) (l' T (a T x))).trans (l T x)
  · intro T y
    exact (congrArg (e T) (r T (d T y))).trans (r' T y)

lemma yoneda {i : ∀ A, H A A} (hc : IsCategory H i c)
    {S : C} {g : ∀ T, H T S → V T}
    (hg : IsNatTrans (fun A B f k => c A B S k f) v g)
    (T : C) (f : H T S) : g T f = v T S f (g S (i S)) := by
  exact (congrArg (g T) (hc.1 T S f)).symm.trans (hg T S f (i S))

end Pullback

theorem OMA.solution : type_of% @OMA.S_mo_358878.main := by
  intro C H i c X Y Z u v w hc _ hY _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F hF S G hG
    have e := Pullback.yoneda hc hG
    refine ⟨e, fun A B f g => hY.2 A B S g f _,
      fun T p => ⟨p.val, p.property.trans (e T _)⟩, ?_,
      fun T p => ⟨p.val, p.property.trans (e T _).symm⟩, ?_, ?_, ?_⟩
    · exact fun _ _ _ _ => rfl
    · exact fun _ _ _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
  · intro hid S x hx
    refine ⟨S, fun _ p => p.val.2, ?_, fun T f => ⟨(u T S f x, f), rfl⟩, ?_, ?_, ?_⟩
    · exact fun _ _ _ _ => rfl
    · intro A B f g
      exact Subtype.ext (Prod.ext (hx A B f g) rfl)
    · intro T p
      exact Subtype.ext (Prod.ext p.property.symm rfl)
    · intros
      rfl
  · intro F hF K hK hp rep S z hz
    have ry := rep S (K S z) (fun A B f g => hY.2 A B S g f _)
    refine Pullback.transfer ry
      (fun T p => ⟨(p.val.1.val.1, p.val.2),
        p.val.1.property.trans ((congrArg (K T) p.property).trans (hK T S _ z))⟩)
      (fun T q => ⟨(⟨(q.val.1, w T S q.val.2 z),
        q.property.trans (hK T S _ z).symm⟩, q.val.2), rfl⟩) ?_ ?_ ?_
    · exact fun _ _ _ _ => rfl
    · intro T p
      exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl p.property.symm)) rfl)
    · intros
      rfl
  · intro F hF G hG hGF rf rg S z hz
    let P := FibProd Y Z (fun T => H T S) G (fun T f => w T S f z)
    obtain ⟨R, e, he, d, hd, l, r⟩ := rg S z hz
    let k : ∀ T, H T R → Y T := fun T f => (d T f).val.1
    have hk : IsNatTrans (fun A B f g => c A B R g f) v k := by
      intro A B f g
      exact congrArg (fun p : P A => p.val.1) (hd A B f g)
    have ek := Pullback.yoneda hc hk
    have ry := rf R (k R (i R)) (fun A B f g => hY.2 A B R g f _)
    have key (T : C) (p : P T) : p.val.1 = v T R (e T p) (k R (i R)) :=
      (congrArg (fun q : P T => q.val.1) (l T p)).symm.trans (ek T _)
    refine Pullback.transfer ry
      (fun T p => ⟨(p.val.1, e T ⟨(F T p.val.1, p.val.2), p.property⟩),
        key T ⟨(F T p.val.1, p.val.2), p.property⟩⟩)
      (fun T q => ⟨(q.val.1, (d T q.val.2).val.2),
        (congrArg (G T) (q.property.trans (ek T _).symm)).trans (d T q.val.2).property⟩)
      ?_ ?_ ?_
    · intro A B f p
      let t : P B := ⟨(F B p.val.1, p.val.2), p.property⟩
      refine Subtype.ext (Prod.ext rfl (Eq.trans ?_ (he A B f t)))
      exact congrArg (e A) (Subtype.ext (Prod.ext (hF A B f p.val.1) rfl))
    · intro T p
      let t : P T := ⟨(F T p.val.1, p.val.2), p.property⟩
      exact Subtype.ext (Prod.ext rfl (congrArg (fun q : P T => q.val.2) (l T t)))
    · intro T q
      refine Subtype.ext (Prod.ext rfl (Eq.trans ?_ (r T q.val.2)))
      exact congrArg (e T) (Subtype.ext (Prod.ext (q.property.trans (ek T _).symm) rfl))
  · intro F S y I j eq uniq T
    let lift : ∀ a b : Y T, a = b → I T a b := fun a _ h => h ▸ j T a
    have hl (a b : Y T) (t : I T a b) : lift a b (eq T a b t) = t := by
      have h := eq T a b t
      subst b
      exact (uniq T a t).symm
    refine ⟨fun p => ⟨p.1, eq T _ _ p.2⟩, fun q => ⟨q.val, lift _ _ q.property⟩, ?_, ?_⟩
    · rintro ⟨p, t⟩
      exact congrArg (fun s => Sigma.mk p s) (hl _ _ t)
    · intros
      rfl
