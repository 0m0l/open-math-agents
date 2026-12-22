import OMAStatements.S_mo_369246
import Mathlib
namespace OMA.S_mo_369246
private theorem update_agree {W} {S : W → Prop} {e : Env W} {d : Env (Subtype S)} {s : W → Prop} {t : Subtype S → Prop} (h : ∀ i (v : Subtype S), e i v.val ↔ d i v) (k : ∀ v : Subtype S, s v.val ↔ t v) (i j : Nat) (v : Subtype S) : upd e i s j v.val ↔ upd d i t j v := by
  by_cases hj : j = i <;> simp [upd,hj,h,k]
private theorem restrictSat {W} (R : W → W → Prop) (a : Env W) (S : W → Prop) (hc : ∀ x y, S x → R x y → S y) (p : F) : ∀ (e : Env W) (d : Env (Subtype S)), (∀ i (v : Subtype S), e i v.val ↔ d i v) → ∀ v : Subtype S, sat R a p e v.val ↔ sat (fun x y : Subtype S => R x.val y.val) (fun i x => a i x.val) p d v := by
  induction p with
  | atom i => intros; rfl
  | negAtom i => intros; rfl
  | var i => intro e d h v; exact h i v
  | meet p q ih jh => intro e d h v; exact and_congr (ih e d h v) (jh e d h v)
  | join p q ih jh => intro e d h v; exact or_congr (ih e d h v) (jh e d h v)
  | box p ih =>
    intro e d h v
    constructor
    · intro f u r; exact (ih e d h u).mp (f u.val r)
    · intro f u r; let z : Subtype S := ⟨u,hc _ _ v.property r⟩; exact (ih e d h z).mpr (f z r)
  | dia p ih =>
    intro e d h v
    constructor
    · rintro ⟨u,r,t⟩; let z : Subtype S := ⟨u,hc _ _ v.property r⟩; exact ⟨z,r,(ih e d h z).mp t⟩
    · rintro ⟨u,r,t⟩; exact ⟨u.val,r,(ih e d h u).mpr t⟩
  | mu i p ih =>
    intro e d h v
    constructor
    · intro f t ht
      let s : W → Prop := fun x => ∀ k : S x, t ⟨x,k⟩
      have k : ∀ z : Subtype S, s z.val ↔ t z := fun z => ⟨(· z.property), fun b _ => b⟩
      apply (k v).mp
      apply f s
      intro x hx hxS
      exact ht ⟨x,hxS⟩ ((ih _ _ (update_agree h k i) ⟨x,hxS⟩).mp hx)
    · intro f s hs
      let t : Subtype S → Prop := fun z => s z.val
      have k : ∀ z : Subtype S, s z.val ↔ t z := fun _ => .rfl
      apply f t
      intro z hz
      exact hs _ ((ih _ _ (update_agree h k i) z).mpr hz)
  | nu i p ih =>
    intro e d h v
    constructor
    · rintro ⟨s,sv,hs⟩
      let t : Subtype S → Prop := fun z => s z.val
      have k : ∀ z : Subtype S, s z.val ↔ t z := fun _ => .rfl
      exact ⟨t,sv,fun z hz => (ih _ _ (update_agree h k i) z).mp (hs _ hz)⟩
    · rintro ⟨t,tv,ht⟩
      let s : W → Prop := fun x => ∃ k : S x, t ⟨x,k⟩
      have k : ∀ z : Subtype S, s z.val ↔ t z := fun z => ⟨fun ⟨_,b⟩ => b, fun b => ⟨z.property,b⟩⟩
      refine ⟨s,(k v).mpr tv,?_⟩
      rintro x ⟨hx,b⟩
      exact (ih _ _ (update_agree h k i) ⟨x,hx⟩).mpr (ht ⟨x,hx⟩ b)
end OMA.S_mo_369246
open OMA.S_mo_369246 in
theorem OMA.solution : type_of% @OMA.S_mo_369246.main := by
  constructor
  · intro p q
    constructor
    · rintro H W R a e w ⟨S,sw,hs⟩
      let T (f : F) := restrictSat R a S (fun x y hx r => (hs x hx).2 y r) f e _ (fun _ _ => .rfl)
      apply (T q ⟨w,sw⟩).mpr
      apply H
      intro v
      exact (T p v).mp (hs v.val v.property).1
    · intro H W R a e hp w
      exact H W R a e w ⟨fun _ => True, trivial, fun v _ => ⟨hp v,fun _ _ => trivial⟩⟩
  · intro h
    have l := (h (.atom 0) (.box (.atom 0))).mp (fun _ _ _ _ ha _ v _ => ha v) Bool (fun _ _ => True) (fun _ b => b = true) (fun _ _ => True) true rfl
    cases l false trivial
