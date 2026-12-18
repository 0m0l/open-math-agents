import OMAStatements.S_mo_380605
import Mathlib

-- Problem: mo-380605
-- Upstream: https://mathoverflow.net/questions/380605
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_380605
namespace OMA.Aux_mo_380605
variable {X : Type} {T : ClosedSpace X} {A B U : X → Prop}

lemma cut (h : T.IsClosed A) (V : X → Prop) : IsClosedIn T (OMA.S_mo_380605.Inter A V) V :=
  ⟨fun _ a => a.2, A, h, fun _ => Iff.rfl⟩

lemma join (a : IsClosedIn T A U) (b : IsClosedIn T B U) :
    IsClosedIn T (OMA.S_mo_380605.Union A B) U := by
  obtain ⟨_, K, hk, ek⟩ := a
  obtain ⟨_, J, hj, ej⟩ := b
  refine ⟨fun x h => ?_, OMA.S_mo_380605.Union K J, T.closed_union hk hj, fun x => ?_⟩
  · rcases h with h | h
    · exact ((ek x).mp h).2
    · exact ((ej x).mp h).2
  · unfold OMA.S_mo_380605.Union
    rw [ek, ej]
    exact or_and_right.symm

lemma opened (a : OMA.S_mo_380605.IsOpen T U) (b : IsClosedIn T B U) : OMA.S_mo_380605.IsOpen T (Diff U B) := by
  obtain ⟨_, K, hk, ek⟩ := b
  have e : (fun x => ¬ Diff U B x) = OMA.S_mo_380605.Union (fun x => ¬ U x) K := by
    funext x
    apply propext
    unfold Diff OMA.S_mo_380605.Union
    rw [ek]
    tauto
  unfold OMA.S_mo_380605.IsOpen
  rw [e]
  exact T.closed_union a hk

lemma project (L : LocalCohomology X T) (i : Nat) {Y : X → Prop}
    (a : IsClosedIn T A U) (b : IsClosedIn T B U) (d : Disj A B)
    (y : IsClosedIn T Y U) (s : OMA.S_mo_380605.Sub X A Y) (e : OMA.S_mo_380605.Union A B = Y)
    (x : (L.H i A U).Carrier) :
    (L.prRight i a b d).toFun (e.symm ▸ (L.push i a y s).toFun x) =
      (L.H i B U).zero := by
  subst Y
  exact L.prRight_pushLeft i a b d y x

lemma back (L : LocalCohomology X T) (i : Nat) (e : A = B) (x : (L.H i B U).Carrier) :
    (e ▸ (show (L.H i A U).Carrier from e.symm ▸ x) : (L.H i B U).Carrier) = x := by
  subst B
  rfl

lemma factor (L : LocalCohomology X T) (i : Nat) {Y Z W C P V : X → Prop}
    (a : IsClosedIn T A U) (b : IsClosedIn T B U) (d : Disj A B)
    (y : IsClosedIn T Y U) (z : IsClosedIn T Z U) (s : OMA.S_mo_380605.Sub X Y Z)
    (e : OMA.S_mo_380605.Union A B = Y) (c : IsClosedIn T C V) (p : IsClosedIn T P V)
    (t : OMA.S_mo_380605.Sub X C P) (ev : Diff U Y = V) (ep : Diff Z Y = P)
    (o : OMA.S_mo_380605.IsOpen T U) (w : IsClosedIn T W U) (aw : OMA.S_mo_380605.Sub X A W)
    (wz : OMA.S_mo_380605.Sub X W Z) (ec : Diff W A = C)
    (x : (L.H i C V).Carrier) :
    (L.prRight (i+1) a b d).toFun (e.symm ▸ (L.delta i y z s).toFun
      (ep.symm ▸ ev.symm ▸ (L.push i c p t).toFun x)) = (L.H (i+1) B U).zero := by
  subst V P C
  have ay : OMA.S_mo_380605.Sub X A Y := by rw [← e]; exact fun _ h => .inl h
  have inc : OMA.S_mo_380605.Sub X (Diff U Y) (Diff U A) := fun r h => ⟨h.1, fun q => h.2 (ay r q)⟩
  have small : IsClosedIn T (Diff W A) (Diff U A) := by
    obtain ⟨hw,K,hk,ek⟩ := w
    refine ⟨fun r h => ⟨hw r h.1,h.2⟩,K,hk,fun r => ?_⟩
    unfold Diff
    rw [ek, and_assoc]
  have eq : OMA.S_mo_380605.Inter (Diff W A) (Diff U Y) = Diff W A :=
    funext fun r => propext ⟨And.left,fun h => ⟨h,c.1 r h⟩⟩
  have oa := opened o a
  have oy := opened o y
  let u : (L.H i (OMA.S_mo_380605.Inter (Diff W A) (Diff U Y)) (Diff U Y)).Carrier := eq.symm ▸ x
  let q := (L.excInv i oa oy inc small c.1).toFun u
  have hn := L.delta_nat i a w aw y z s ay wz small c p t oa oy inc eq q
  have hr : (L.res i oa oy inc small).toFun q = u := L.res_excInv i oa oy inc small c.1 u
  rw [hr] at hn
  have hb : (eq ▸ u : (L.H i (Diff W A) (Diff U Y)).Carrier) = x := back L i eq x
  rw [hb] at hn
  exact (congrArg (fun r => (L.prRight (i+1) a b d).toFun (e.symm ▸ r)) hn.symm).trans
    (project L (i+1) a b d y ay e _)

variable (S : CellStratification X T)

lemma cellEq (v : S.Idx) {n : Nat} (h : S.codim v = n) :
    OMA.S_mo_380605.Inter (S.cl v) (openCompl S (n+1)) = S.cell v := by
  subst n
  funext x
  apply propext
  constructor
  · intro a
    by_contra b
    exact a.2 (S.boundary_codim v x a.1 b)
  · rintro a
    refine ⟨S.cell_sub_cl v x a, ?_⟩
    rintro ⟨u,hu,hx⟩
    exact S.cell_disj_higher v u hu x ⟨a,hx⟩

lemma op (n : Nat) : OMA.S_mo_380605.IsOpen T (openCompl S n) := by
  unfold OMA.S_mo_380605.IsOpen openCompl
  simp only [not_not]
  exact S.stratum_closed n

def space : ClosedSpace Empty where
  IsClosed _ := True
  closed_empty := trivial
  closed_union := by intros; trivial
  closed_inter := by intros; trivial

def cells : CellStratification Empty space where
  Idx := Bool
  codim _ := 0
  cell _ _ := False
  cl _ _ := False
  cl_closed _ := trivial
  cell_sub_cl _ x := nomatch x
  boundary_codim _ x := nomatch x
  cell_disj_higher _ _ _ x := nomatch x
  cell_disj := by intro _ _ _ _ x; cases x
  cl_cell_dichotomy _ _ _ x := nomatch x
  stratum_closed _ := trivial
  stratum_without_closed _ _ := trivial

def model : LocalCohomology Empty space where
  H i _ _ := ⟨Fin (i+1), 0⟩
  push := by intros; exact ⟨id,rfl⟩
  push_comp := by intros; rfl
  res := by intros; exact ⟨id,rfl⟩
  excInv := by intros; exact ⟨id,rfl⟩
  res_excInv := by intros; rfl
  prRight := by intros; exact ⟨fun _ => 0,rfl⟩
  prRight_pushLeft := by intros; rfl
  delta := by intros; exact ⟨fun _ => 0,rfl⟩
  delta_nat := by intros; rfl

end OMA.Aux_mo_380605
open OMA.Aux_mo_380605

theorem OMA.solution : type_of% @OMA.S_mo_380605.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X T S L v w hv hn
    have d : Disj (S.cell v) (S.cl w) :=
      fun x h => hn (S.cl_cell_dichotomy v w ⟨x,h⟩)
    let n := S.codim w
    let U := openCompl S (n+2)
    let Y := Diff (stratum S (n+1)) (stratum S (n+2))
    let A := Diff Y (S.cell v)
    have a : IsClosedIn T A U := by
      refine ⟨fun _ h => h.1.2, _, S.stratum_without_closed (n+1) v, fun x => ?_⟩
      constructor
      · rintro ⟨⟨⟨u,hu,hx⟩,ho⟩,hc⟩
        refine ⟨⟨u,hu,?_,hx⟩,ho⟩
        rintro rfl
        exact hc (by rw [← cellEq S u hv]; exact ⟨hx,ho⟩)
      · rintro ⟨⟨u,hu,ne,hx⟩,ho⟩
        refine ⟨⟨⟨u,hu,hx⟩,ho⟩,fun cv => ?_⟩
        have eu : S.codim u = n+1 := by
          by_contra h
          exact ho ⟨u,by omega,hx⟩
        exact S.cell_disj (eu.trans hv.symm) ne x
          ⟨by rw [← cellEq S u eu]; exact ⟨hx,ho⟩,cv⟩
    have b : IsClosedIn T (S.cell v) U := by
      rw [← cellEq S v hv]
      exact cut (S.cl_closed v) U
    have e : OMA.S_mo_380605.Union A (S.cell v) = Y := by
      funext x
      apply propext
      constructor
      · rintro (h|h)
        · exact h.1
        · exact ⟨⟨v,le_of_eq hv.symm,S.cell_sub_cl v x h⟩,b.1 x h⟩
      · intro h
        by_cases k : S.cell v x
        · exact .inr k
        · exact .inl ⟨h,k⟩
    have c : IsClosedIn T (S.cell w) (openCompl S (n+1)) := by
      rw [← cellEq S w rfl]
      exact cut (S.cl_closed w) _
    have down : ∀ x, stratum S (n+2) x → stratum S (n+1) x := by
      rintro x ⟨u,h,k⟩
      exact ⟨u,by omega,k⟩
    have ev : Diff U Y = openCompl S (n+1) := by
      funext x
      apply propext
      exact ⟨fun h k => h.2 ⟨k,h.1⟩,fun h => ⟨fun k => h (down x k),fun k => h k.1⟩⟩
    have ep : Diff (Diff (stratum S n) (stratum S (n+2))) Y =
        Diff (stratum S n) (stratum S (n+1)) := by
      funext x
      apply propext
      exact ⟨fun h => ⟨h.1.1,fun k => h.2 ⟨k,h.1.2⟩⟩,
        fun h => ⟨⟨h.1,fun k => h.2 (down x k)⟩,fun k => h.2 k.1⟩⟩
    have s : OMA.S_mo_380605.Sub X Y (Diff (stratum S n) (stratum S (n+2))) := by
      rintro x ⟨⟨u,h,k⟩,o⟩
      exact ⟨⟨u,by omega,k⟩,o⟩
    refine ⟨d,c,cut (S.stratum_closed n) _,cut (S.stratum_closed (n+1)) U,
      cut (S.stratum_closed n) U,a,b,fun _ h => h.1.2 h.2,e,
      fun x h => ⟨⟨w,le_rfl,S.cell_sub_cl w x h⟩,c.1 x h⟩,s,ev,ep,fun x => ?_⟩
    refine factor L n a b _ _ _ s e c _ _ ev ep (op S (n+2))
      (join a (cut (S.cl_closed w) U)) (fun _ h => .inl h) ?_ ?_ x
    · rintro r (h|h)
      · exact s r h.1
      · exact ⟨⟨w,le_rfl,h.1⟩,h.2⟩
    · funext r
      apply propext
      constructor
      · rintro ⟨h,na⟩
        obtain ⟨hw,ho⟩ := h.resolve_left na
        by_contra h
        exact na ⟨⟨S.boundary_codim w r hw h,ho⟩,fun cv => d r ⟨cv,hw⟩⟩
      · intro h
        exact ⟨.inr ⟨S.cell_sub_cl w r h,fun k => c.1 r h (down r k)⟩,
          fun k => c.1 r h k.1.1⟩
  · intro X T S L v w hv ne
    have d := S.cell_disj hv.symm ne.symm
    have sub : OMA.S_mo_380605.Sub X (OMA.S_mo_380605.Inter (S.cl w) (S.cl v)) (stratum S (S.codim w+1)) := by
      intro x h
      by_contra k
      exact d x ⟨by rw [← cellEq S w rfl]; exact ⟨h.1,k⟩,
        by rw [← cellEq S v hv]; exact ⟨h.2,k⟩⟩
    have a : IsClosedIn T (S.cell w) (openCompl S (S.codim w+1)) := by
      rw [← cellEq S w rfl]
      exact cut (S.cl_closed w) _
    have b : IsClosedIn T (S.cell v) (openCompl S (S.codim w+1)) := by
      rw [← cellEq S v hv]
      exact cut (S.cl_closed v) _
    refine ⟨sub,?_,a,b,d,join a b,?_,op S _,?_,cellEq S w rfl,fun _ =>
      L.prRight_pushLeft _ a b d (join a b) _⟩
    · intro van f g x
      rw [van _ (T.closed_inter (S.cl_closed w) (S.cl_closed v)) sub (f.toFun x)]
      exact g.map_zero
    · simpa only [OMA.S_mo_380605.IsOpen,not_true_eq_false] using T.closed_empty
    · exact ⟨fun _ _ => trivial,_,S.cl_closed w,fun _ => ⟨fun h => ⟨h,trivial⟩,And.left⟩⟩
  · have cl : ∀ Z, IsClosedIn space Z (fun _ => True) :=
      fun Z => ⟨fun _ _ => trivial,Z,trivial,fun _ => ⟨fun h => ⟨h,trivial⟩,And.left⟩⟩
    exact ⟨Empty,space,cells,model,true,false,rfl,rfl,(show (true : Bool) ≠ false from fun h => Bool.noConfusion h),
      fun _ _ _ y => Subsingleton.elim (α := Fin 1) y 0,
      ⟨id,rfl⟩,cl _,cl _,cl _,fun _ => rfl,(1 : Fin 2),by exact one_ne_zero (α := Fin 2)⟩
