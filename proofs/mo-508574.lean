import OMAStatements.S_mo_508574
import Mathlib

namespace OMA_H_C
open OMA.S_mo_508574

noncomputable def unpack (o : Ordinal.{0}) :
    Level o ≃ ↥(ZFSet.vonNeumann o) :=
  (equivShrink _).symm

theorem collapse {a b : Ordinal.{0}} (e : Level a ≃ Level b)
    (h : ∀ x y, member a x y ↔ member b (e x) (e y)) :
    ∀ x, (unpack a x).val = (unpack b (e x)).val := by
  suffices hh : ∀ z : ZFSet, ∀ x : Level a, (unpack a x).val = z →
      z = (unpack b (e x)).val by
    intro x
    exact hh _ x rfl
  intro z
  induction z using ZFSet.mem_wf.induction with
  | _ z ih =>
    intro x hx
    subst z
    ext w
    constructor
    · intro hw
      let t := (unpack a).symm ⟨w, ZFSet.isTransitive_vonNeumann a _ (unpack a x).property hw⟩
      have ht : (unpack a t).val = w := by simp [t]
      have hm : member a t x := by
        change (unpack a t).val ∈ (unpack a x).val
        rwa [ht]
      have hh := ih w hw t ht
      rw [hh]
      exact (h t x).mp hm
    · intro hw
      let t := e.symm ((unpack b).symm ⟨w, ZFSet.isTransitive_vonNeumann b _
        (unpack b (e x)).property hw⟩)
      have ht : (unpack b (e t)).val = w := by simp [t]
      have hm : member b (e t) (e x) := by
        change (unpack b (e t)).val ∈ (unpack b (e x)).val
        rwa [ht]
      have hm' := (h t x).mpr hm
      change (unpack a t).val ∈ (unpack a x).val at hm'
      have hh := ih _ hm' t rfl
      rwa [← ht, ← hh]

theorem sameLevel {a b : Ordinal.{0}} (e : Level a ≃ Level b)
    (h : ∀ x y, member a x y ↔ member b (e x) (e y)) : a = b := by
  apply ZFSet.vonNeumann_injective
  ext w
  constructor
  · intro hw
    let x := (unpack a).symm ⟨w, hw⟩
    have hx : (unpack a x).val = w := by simp [x]
    rw [← hx, collapse e h x]
    exact (unpack b (e x)).property
  · intro hw
    let y := e.symm ((unpack b).symm ⟨w, hw⟩)
    have hy : (unpack b (e y)).val = w := by simp [y]
    rw [← hy, ← collapse e h y]
    exact (unpack a y).property

def base := (memSig 0).addC

def sat (U : ∀ o, Level o → Prop) (S : Sig) (j : Ren base S)
    (D : Type) (M : Str S D) : Prop :=
  ∃ (o : Ordinal.{0}) (e : D ≃ Level o),
    U o (e (M.c (j.c none))) ∧
    ∀ x y, M.r 0 (j.r 0 ⟨rfl⟩) ![x,y] ↔ member o (e x) (e y)

def basis (U : ∀ o, Level o → Prop) : Basis where
  code S := Ren base S
  sat := sat U
  rename S T j a := ⟨⟨a.c.trans j.c, a.u.trans j.u, a.p.trans j.p,
    fun n => (a.f n).trans (j.f n), fun n => (a.r n).trans (j.r n)⟩,
    fun _ _ => Iff.rfl⟩
  iso S a D E M N e h := by
    have hr (x y : D) :
        M.r 0 (a.r 0 ⟨rfl⟩) ![x,y] ↔ N.r 0 (a.r 0 ⟨rfl⟩) ![e x,e y] := by
      have hv : (e ∘ (![x,y] : Fin 2 → D)) = ![e x,e y] := by
        funext i
        fin_cases i <;> rfl
      simpa only [hv] using h.2.2.2.2 0 (a.r 0 ⟨rfl⟩) ![x,y]
    have hc := h.1 (a.c none)
    constructor
    · rintro ⟨o, f, hf, hm⟩
      refine ⟨o, e.symm.trans f, ?_, fun x y => ?_⟩
      · simpa only [Equiv.trans_apply, ← hc, Equiv.symm_apply_apply] using hf
      · simpa only [Equiv.trans_apply, Equiv.apply_symm_apply] using
          (hr (e.symm x) (e.symm y)).symm.trans (hm (e.symm x) (e.symm y))
    · rintro ⟨o, f, hf, hm⟩
      exact ⟨o, e.trans f, by simpa only [Equiv.trans_apply, hc] using hf,
        fun x y => (hr x y).trans (hm (e x) (e y))⟩

def rid (S : Sig) : Ren S S :=
  ⟨Function.Embedding.refl _, Function.Embedding.refl _, Function.Embedding.refl _,
    fun _ => Function.Embedding.refl _, fun _ => Function.Embedding.refl _⟩

theorem test (U : ∀ o, Level o → Prop) (b : Ordinal.{0}) (x : Level b) :
    eval (basis U) 0 base (rid base) _ ((memStr (member b) Fin.elim0).name x) ↔ U b x := by
  change (∃ (o : Ordinal.{0}) (e : Level b ≃ Level o),
    U o (e x) ∧ ∀ s t, member b s t ↔ member o (e s) (e t)) ↔ _
  constructor
  · rintro ⟨o, e, he, hm⟩
    obtain rfl := sameLevel e hm
    have hx : e x = x := (unpack b).injective (Subtype.ext (collapse e hm x).symm)
    rwa [hx] at he
  · intro hx
    exact ⟨b, Equiv.refl _, hx, fun _ _ => Iff.rfl⟩

end OMA_H_C

open OMA.S_mo_508574 OMA_H_C in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508574.main) := by
  classical
  rintro ⟨φ, _, hunb, hstat⟩
  let U (o : Ordinal.{0}) : Level o → Prop :=
    if h : ∃ P : Level o → Prop, ¬ Holds φ _ (member o) P then h.choose else fun _ => False
  obtain ⟨b, hb, _⟩ := hunb (basis U) 0
  have hh := hb.2 0 0 (rid base) Fin.elim0
  have he : (fun x => eval (basis U) 0 base (rid base) _
      ((memStr (member b) Fin.elim0).name x)) = U b :=
    funext (fun x => propext (test U b x))
  change Holds φ _ (member b) (fun x => eval (basis U) 0 base (rid base) _
      ((memStr (member b) Fin.elim0).name x)) at hh
  rw [he] at hh
  have hall (P : Level b → Prop) : Holds φ _ (member b) P := by
    by_contra hn
    have hx : ∃ Q : Level b → Prop, ¬ Holds φ _ (member b) Q := ⟨P, hn⟩
    exact hx.choose_spec (by simpa only [U, dif_pos hx] using hh)
  have hs : Stationary (Set.Ioi b) := by
    intro t ht
    obtain ⟨y, hy, hle⟩ := ht.isCofinal (b + 1)
    exact ⟨y, (lt_add_one b).trans_le hle, hy⟩
  obtain ⟨L, hL⟩ := hstat _ hs
  exact (lt_irrefl b) (hL ⟨hb.1, fun _ _ _ _ => hall _⟩)
