import OMAStatements.S_mo_224687
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_224687
namespace OMA.S_mo_224687.Pf

instance homAdd (C : AbCat) (X Y : C.Obj) : Add (C.Hom X Y) := ⟨C.add⟩
instance homZero (C : AbCat) (X Y : C.Obj) : Zero (C.Hom X Y) := ⟨C.zero X Y⟩
instance homNeg (C : AbCat) (X Y : C.Obj) : Neg (C.Hom X Y) := ⟨C.neg⟩

instance homACG (C : AbCat) (X Y : C.Obj) : AddCommGroup (C.Hom X Y) where
  add_assoc := C.add_assoc
  zero_add := C.zero_add
  add_zero := fun f => by
    show C.add f (C.zero X Y) = f
    rw [C.add_comm, C.zero_add]
  add_comm := C.add_comm
  neg_add_cancel := fun f => by
    show C.add (C.neg f) f = C.zero X Y
    rw [C.add_comm, C.add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

section
variable {C : AbCat}

@[simp] theorem add_eq {X Y : C.Obj} (f g : C.Hom X Y) : C.add f g = f + g := rfl
@[simp] theorem zero_eq (X Y : C.Obj) : C.zero X Y = 0 := rfl
@[simp] theorem neg_eq {X Y : C.Obj} (f : C.Hom X Y) : C.neg f = -f := rfl

theorem cadd {X Y Z : C.Obj} (h : C.Hom Y Z) (f g : C.Hom X Y) :
    C.comp h (f + g) = C.comp h f + C.comp h g := C.comp_add h f g
theorem addc {X Y Z : C.Obj} (g h : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (g + h) f = C.comp g f + C.comp h f := C.add_comp g h f
theorem czero {X Y Z : C.Obj} (f : C.Hom Y Z) : C.comp f (0 : C.Hom X Y) = 0 := C.comp_zero f
theorem zeroc {X Y Z : C.Obj} (f : C.Hom X Y) : C.comp (0 : C.Hom Y Z) f = 0 := C.zero_comp f
theorem cneg {X Y Z : C.Obj} (h : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp h (-f) = -C.comp h f := by
  apply eq_neg_of_add_eq_zero_left
  rw [← cadd, neg_add_cancel, czero]
theorem negc {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (-g) f = -C.comp g f := by
  apply eq_neg_of_add_eq_zero_left
  rw [← addc, neg_add_cancel, zeroc]
theorem csub {X Y Z : C.Obj} (h : C.Hom Y Z) (f g : C.Hom X Y) :
    C.comp h (f - g) = C.comp h f - C.comp h g := by
  rw [sub_eq_add_neg, cadd, cneg, ← sub_eq_add_neg]
theorem subc {X Y Z : C.Obj} (g h : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (g - h) f = C.comp g f - C.comp h f := by
  rw [sub_eq_add_neg, addc, negc, ← sub_eq_add_neg]
theorem fst_inl' {X Y W : C.Obj} (h : C.Hom W X) :
    C.comp (C.fst X Y) (C.comp (C.inl X Y) h) = h := by
  rw [← C.comp_assoc, C.fst_inl, C.id_comp]
theorem snd_inr' {X Y W : C.Obj} (h : C.Hom W Y) :
    C.comp (C.snd X Y) (C.comp (C.inr X Y) h) = h := by
  rw [← C.comp_assoc, C.snd_inr, C.id_comp]
theorem fst_inr' {X Y W : C.Obj} (h : C.Hom W Y) :
    C.comp (C.fst X Y) (C.comp (C.inr X Y) h) = 0 := by
  rw [← C.comp_assoc, C.fst_inr, C.zero_comp]; rfl
theorem snd_inl' {X Y W : C.Obj} (h : C.Hom W X) :
    C.comp (C.snd X Y) (C.comp (C.inl X Y) h) = 0 := by
  rw [← C.comp_assoc, C.snd_inl, C.zero_comp]; rfl
theorem bid (X Y : C.Obj) :
    C.comp (C.inl X Y) (C.fst X Y) + C.comp (C.inr X Y) (C.snd X Y) = C.id _ :=
  C.biproduct_id X Y
theorem split_map {X Y Z : C.Obj} (g : C.Hom (C.biproduct X Y) Z) :
    g = C.comp (C.comp g (C.inl X Y)) (C.fst X Y) + C.comp (C.comp g (C.inr X Y)) (C.snd X Y) := by
  rw [C.comp_assoc, C.comp_assoc, ← cadd, bid, C.comp_id]

end

def liftMor (C : AbCat) (M : C.Obj) : ∀ {d : Nat}, (Fin d → C.Hom M M) → C.Hom M (finPow C M d)
  | 0, _ => 0
  | _ + 1, c => C.comp (C.inl M _) (c ⟨0, by omega⟩) +
      C.comp (C.inr M _) (liftMor C M (fun i => c i.succ))

theorem ev_lift (C : AbCat) (M N : C.Obj) : ∀ (d : Nat) (φ : Fin d → C.Hom M N)
    (c : Fin d → C.Hom M M),
    C.comp (evalMor C φ) (liftMor C M c) = homSum C (fun i => C.comp (φ i) (c i)) := by
  intro d
  induction d with
  | zero => intro φ c; exact C.comp_zero _
  | succ d ih =>
    intro φ c
    show C.comp (C.comp (φ ⟨0, by omega⟩) (C.fst M _) +
      C.comp (evalMor C (fun i => φ i.succ)) (C.snd M _))
      (C.comp (C.inl M _) (c ⟨0, by omega⟩) +
      C.comp (C.inr M _) (liftMor C M (fun i => c i.succ))) =
      C.comp (φ ⟨0, by omega⟩) (c ⟨0, by omega⟩) +
        homSum C (fun i : Fin d => C.comp (φ i.succ) (c i.succ))
    rw [← ih]
    simp only [addc, cadd, C.comp_assoc, fst_inl', fst_inr', snd_inl', snd_inr', czero,
      add_zero, zero_add]

theorem lift_biprod (C : AbCat) (X Y M₁ N : C.Obj) (f : C.Hom M₁ N)
    (hX : ∀ g : C.Hom X N, ∃ h : C.Hom X M₁, C.comp f h = g)
    (hY : ∀ g : C.Hom Y N, ∃ h : C.Hom Y M₁, C.comp f h = g)
    (g : C.Hom (C.biproduct X Y) N) : ∃ h, C.comp f h = g := by
  obtain ⟨h1, e1⟩ := hX (C.comp g (C.inl X Y))
  obtain ⟨h2, e2⟩ := hY (C.comp g (C.inr X Y))
  refine ⟨C.comp h1 (C.fst X Y) + C.comp h2 (C.snd X Y), ?_⟩
  rw [cadd, ← C.comp_assoc, ← C.comp_assoc, e1, e2]
  exact (split_map g).symm

theorem approx_of_lift (C : AbCat) (M M₁ N : C.Obj) (f : C.Hom M₁ N) (hM : InAdd C M M₁)
    (hl : ∀ g : C.Hom M N, ∃ h : C.Hom M M₁, C.comp f h = g) :
    IsRightApprox C (InAdd C M) f := by
  have step : ∀ (e : Nat) (g : C.Hom (finPow C M e) N), ∃ h, C.comp f h = g := by
    intro e
    induction e with
    | zero =>
      intro g
      refine ⟨0, ?_⟩
      rw [czero]
      exact (C.from_zeroObj_unique (X := N) g).symm
    | succ e ih =>
      intro g
      exact lift_biprod C M (finPow C M e) M₁ N f hl ih g
  refine ⟨hM, fun {W} g hW => ?_⟩
  obtain ⟨d, s, r, hrs⟩ := hW
  obtain ⟨h, eh⟩ := step d (C.comp g r)
  refine ⟨C.comp h s, ?_⟩
  rw [← C.comp_assoc, eh, C.comp_assoc, hrs, C.comp_id]

theorem inAdd_self (C : AbCat) (M : C.Obj) : InAdd C M M :=
  ⟨1, C.inl M C.zeroObj, C.fst M C.zeroObj, C.fst_inl M C.zeroObj⟩

theorem part1a : ∀ (C : AbCat) (M N : C.Obj) {d : Nat} (φ : Fin d → C.Hom M N),
      EndGenerates C φ → IsRightApprox C (InAdd C M) (evalMor C φ) := by
  intro C M N d φ hφ
  apply approx_of_lift C M _ N _ ⟨d, C.id _, C.id _, C.comp_id _⟩
  intro g
  obtain ⟨c, hc⟩ := hφ g
  exact ⟨liftMor C M c, by rw [ev_lift, hc]⟩

theorem part1b : ∀ (C : AbCat) (M M₁ N : C.Obj) (f : C.Hom M₁ N),
      IsGenerator C M → IsRightApprox C (InAdd C M) f → IsEpi f := by
  intro C M M₁ N f hG hA W a b hab
  obtain ⟨M', e, hM', he⟩ := hG N
  obtain ⟨h, eh⟩ := hA.2 e hM'
  apply he
  rw [← eh, ← C.comp_assoc, hab, C.comp_assoc]

theorem ext_zero (C : AbCat) (M : C.Obj) : Ext1Vanishes C M C.zeroObj := by
  intro E u v _
  exact ⟨0, by rw [zeroc]; exact (C.to_zeroObj_unique (C.id _)).symm⟩

theorem ext_biprod (C : AbCat) (M X Y : C.Obj) (hX : Ext1Vanishes C M X)
    (hY : Ext1Vanishes C M Y) : Ext1Vanishes C M (C.biproduct X Y) := by
  intro E u v hs
  obtain ⟨P1, j1, q1, α1, hs1, hα1, -, -⟩ := C.pushout_ses (C.fst X Y) hs
  obtain ⟨P2, j2, q2, α2, hs2, hα2, -, -⟩ := C.pushout_ses (C.snd X Y) hs
  obtain ⟨r1, hr1⟩ := hX hs1
  obtain ⟨r2, hr2⟩ := hY hs2
  refine ⟨C.comp (C.inl _ _) (C.comp r1 α1) + C.comp (C.inr _ _) (C.comp r2 α2), ?_⟩
  rw [addc, C.comp_assoc, C.comp_assoc, hα1, C.comp_assoc, C.comp_assoc, hα2,
    ← C.comp_assoc r1, hr1, ← C.comp_assoc r2, hr2, C.id_comp, C.id_comp]
  exact bid _ _

theorem ext_pow (C : AbCat) (M : C.Obj) (hMM : Ext1Vanishes C M M) :
    ∀ d : Nat, Ext1Vanishes C M (finPow C M d) := by
  intro d
  induction d with
  | zero => exact ext_zero C M
  | succ d ih => exact ext_biprod C M M (finPow C M d) hMM ih

theorem part2a : ∀ (C : AbCat) (M M₁ : C.Obj),
      Ext1Vanishes C M M → InAdd C M M₁ → Ext1Vanishes C M M₁ := by
  intro C M M₁ hMM hA E u v hs
  obtain ⟨d, s, r, hrs⟩ := hA
  obtain ⟨P, j, q, α, hs1, hα, -, -⟩ := C.pushout_ses s hs
  obtain ⟨ρ, hρ⟩ := ext_pow C M hMM d hs1
  refine ⟨C.comp r (C.comp ρ α), ?_⟩
  rw [C.comp_assoc, C.comp_assoc, hα, ← C.comp_assoc ρ, hρ, C.id_comp, hrs]

theorem part2b : ∀ (C : AbCat) (M K M₁ N : C.Obj) (ι : C.Hom K M₁) (f : C.Hom M₁ N),
      Ext1Vanishes C M M → C.IsSES ι f → IsRightApprox C (InAdd C M) f →
      Ext1Vanishes C M K := by
  intro C M K M₁ N ι f hMM hsf hA E u v hs
  have hM1 : Ext1Vanishes C M M₁ := part2a C M M₁ hMM hA.1
  have hfι : C.comp f ι = 0 := C.ses_comp_zero hsf
  have hvu : C.comp v u = 0 := C.ses_comp_zero hs
  obtain ⟨P, j, q, α, hs1, hα, hqα, huniv⟩ := C.pushout_ses ι hs
  obtain ⟨ρ, hρ⟩ := hM1 hs1
  obtain ⟨s, hqs, hsplit⟩ := C.ses_retract_to_split hs1 ρ hρ
  simp only [add_eq] at hsplit
  obtain ⟨π, hπj, hπα⟩ := huniv f hfι
  simp only [zero_eq] at hπα
  set g := C.comp (C.comp f ρ - π) s with hg
  obtain ⟨h, hh⟩ := hA.2 g (inAdd_self C M)
  set T := C.comp ρ α - C.comp h v with hT
  have k1 : C.comp (C.comp f ρ - π) j = 0 := by
    rw [subc, C.comp_assoc, hρ, C.comp_id, hπj, sub_self]
  have k2 : C.comp (C.comp f ρ - π) (C.comp s q) = C.comp f ρ - π := by
    have : C.comp (C.comp f ρ - π) (C.comp j ρ + C.comp s q) = C.comp f ρ - π := by
      rw [hsplit, C.comp_id]
    rw [cadd, ← C.comp_assoc _ j ρ, k1, zeroc, zero_add] at this
    exact this
  have k3 : C.comp f (C.comp h v) = C.comp f (C.comp ρ α) := by
    rw [← C.comp_assoc, hh, hg, C.comp_assoc, ← hqα, ← C.comp_assoc s, ← C.comp_assoc, k2,
      subc, hπα, sub_zero, C.comp_assoc]
  have hfT : C.comp f T = 0 := by
    rw [hT, csub, k3, sub_self]
  obtain ⟨t, ht⟩ := C.ses_ker_univ hsf T hfT
  refine ⟨t, C.ses_mono hsf _ _ ?_⟩
  rw [← C.comp_assoc, ht, C.comp_id, hT, subc, C.comp_assoc, hα, ← C.comp_assoc, hρ,
    C.id_comp, C.comp_assoc, hvu, czero, sub_zero]

theorem part3 : ∀ (C : AbCat) (X : C.Obj → Prop) (K M₁ N : C.Obj) (ι : C.Hom K M₁)
      (f : C.Hom M₁ N),
      ExtClosed C X → C.IsSES ι f → IsRightApprox C X f → IsRightMinimal f →
      ∀ W : C.Obj, X W → Ext1Vanishes C W K := by
  intro C X K M₁ N ι f hX hsf hA hmin W hW E u v hs
  have hfι : C.comp f ι = 0 := C.ses_comp_zero hsf
  obtain ⟨P, j, q, α, hs1, hα, hqα, huniv⟩ := C.pushout_ses ι hs
  have hP : X P := hX hs1 hA.1 hW
  obtain ⟨π, hπj, hπα⟩ := huniv f hfι
  obtain ⟨g, hg⟩ := hA.2 π hP
  have hgj : C.comp f (C.comp g j) = f := by rw [← C.comp_assoc, hg, hπj]
  obtain ⟨k, hk1, hk2⟩ := hmin _ hgj
  have hfk : C.comp f k = f := by
    calc C.comp f k = C.comp (C.comp f (C.comp g j)) k := by rw [hgj]
      _ = f := by rw [C.comp_assoc, hk2, C.comp_id]
  have hfT : C.comp f (C.comp k (C.comp g α)) = 0 := by
    rw [← C.comp_assoc, hfk, ← C.comp_assoc, hg, hπα]; rfl
  obtain ⟨t, ht⟩ := C.ses_ker_univ hsf _ hfT
  refine ⟨t, C.ses_mono hsf _ _ ?_⟩
  rw [← C.comp_assoc, ht, C.comp_id, C.comp_assoc, C.comp_assoc, hα, ← C.comp_assoc g,
    ← C.comp_assoc k, hk1, C.id_comp]

theorem part4 : ∀ (C : AbCat) (M M₀ M' N : C.Obj) (f : C.Hom (C.biproduct M₀ M') N),
      IsRightApprox C (InAdd C M) f →
      C.comp f (C.inr M₀ M') = C.zero M' N →
      IsRightApprox C (InAdd C M) (C.comp f (C.inl M₀ M')) ∧
      (IsRightMinimal f → IsIso (C.zero M' C.zeroObj)) := by
  intro C M M₀ M' N f hA hinr
  simp only [zero_eq] at hinr
  have hf : C.comp f (C.comp (C.inl M₀ M') (C.fst M₀ M')) = f := by
    conv_rhs => rw [split_map f]
    rw [hinr, zeroc, add_zero, C.comp_assoc]
  refine ⟨⟨?_, fun {W} g hW => ?_⟩, fun hmin => ?_⟩
  · obtain ⟨d, s, r, hrs⟩ := hA.1
    refine ⟨d, C.comp s (C.inl M₀ M'), C.comp (C.fst M₀ M') r, ?_⟩
    rw [C.comp_assoc, ← C.comp_assoc r, hrs, C.id_comp, C.fst_inl]
  · obtain ⟨h, hh⟩ := hA.2 g hW
    refine ⟨C.comp (C.fst M₀ M') h, ?_⟩
    rw [C.comp_assoc, ← C.comp_assoc (C.inl M₀ M'), ← C.comp_assoc f, hf, hh]
  · obtain ⟨k, hk1, hk2⟩ := hmin _ hf
    have hinr0 : C.inr M₀ M' = 0 := by
      have : C.inr M₀ M' =
          C.comp k (C.comp (C.inl M₀ M') (C.comp (C.fst M₀ M') (C.inr M₀ M'))) := by
        rw [← C.comp_assoc (C.inl _ _), ← C.comp_assoc k, hk1, C.id_comp]
      rw [this, C.fst_inr]
      simp only [zero_eq, czero]
    have hid : C.id M' = 0 := by rw [← C.snd_inr, hinr0]; exact C.comp_zero _
    refine ⟨0, ?_, ?_⟩
    · rw [hid]; exact C.comp_zero _
    · exact (C.to_zeroObj_unique _).trans (C.to_zeroObj_unique _).symm

end OMA.S_mo_224687.Pf

namespace OMA.S_mo_224687.Pf

structure ZObj : Type 1 where
  carrier : Type
  [str : AddCommGroup carrier]

instance zobjACG (X : ZObj) : AddCommGroup X.carrier := X.str

def SESz {K E N : ZObj} (u : K.carrier →+ E.carrier) (v : E.carrier →+ N.carrier) : Prop :=
  Function.Injective u ∧ u.range = v.ker ∧ Function.Surjective v

theorem sesz_vu {K E N : ZObj} {u : K.carrier →+ E.carrier} {v : E.carrier →+ N.carrier}
    (hs : SESz u v) (k : K.carrier) : v (u k) = 0 := by
  have : u k ∈ v.ker := by rw [← hs.2.1]; exact ⟨k, rfl⟩
  exact this

theorem mk_eq_mk {G : Type} [AddCommGroup G] (N : AddSubgroup G) (a b : G) (h : a - b ∈ N) :
    (QuotientAddGroup.mk a : G ⧸ N) = QuotientAddGroup.mk b := by
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
  exact h

theorem pushoutz {K E X L : ZObj} {u : K.carrier →+ E.carrier} {v : E.carrier →+ X.carrier}
    (g : K.carrier →+ L.carrier) (hs : SESz u v) :
    ∃ (P : ZObj) (j : L.carrier →+ P.carrier) (q : P.carrier →+ X.carrier)
      (α : E.carrier →+ P.carrier),
      SESz j q ∧ α.comp u = j.comp g ∧ q.comp α = v ∧
      ∀ {N : ZObj} (f : L.carrier →+ N.carrier), f.comp g = 0 →
        ∃ π : P.carrier →+ N.carrier, π.comp j = f ∧ π.comp α = 0 := by
  let Ns : AddSubgroup (L.carrier × E.carrier) := (AddMonoidHom.prod g (-u)).range
  have hle : Ns ≤ (v.comp (AddMonoidHom.snd L.carrier E.carrier)).ker := by
    rintro _ ⟨k, rfl⟩
    simp [sesz_vu hs]
  let Q := (L.carrier × E.carrier) ⧸ Ns
  let j : L.carrier →+ Q := (QuotientAddGroup.mk' Ns).comp (AddMonoidHom.inl L.carrier E.carrier)
  let α : E.carrier →+ Q := (QuotientAddGroup.mk' Ns).comp (AddMonoidHom.inr L.carrier E.carrier)
  let q : Q →+ X.carrier := QuotientAddGroup.lift Ns (v.comp (AddMonoidHom.snd _ _)) hle
  refine ⟨ZObj.mk Q, j, q, α, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro l hl
    have hl' : ((l, 0) : L.carrier × E.carrier) ∈ Ns := (QuotientAddGroup.eq_zero_iff _).1 hl
    obtain ⟨k, hk⟩ := hl'
    simp only [AddMonoidHom.prod_apply, AddMonoidHom.neg_apply, Prod.mk.injEq,
      neg_eq_zero] at hk
    have hk0 : k = 0 := hs.1 (by rw [hk.2, map_zero])
    rw [← hk.1, hk0, map_zero]
  · ext p
    obtain ⟨⟨l, e⟩, rfl⟩ := QuotientAddGroup.mk_surjective p
    constructor
    · rintro ⟨l', hl'⟩
      rw [AddMonoidHom.mem_ker, ← hl']
      exact map_zero v
    · intro hp
      have hve : v e = 0 := hp
      have : e ∈ u.range := by rw [hs.2.1]; exact hve
      obtain ⟨k, hk⟩ := this
      refine ⟨l + g k, ?_⟩
      show (QuotientAddGroup.mk (l + g k, 0) : Q) = QuotientAddGroup.mk (l, e)
      apply mk_eq_mk
      exact ⟨k, by simp [hk]⟩
  · intro x
    obtain ⟨e, he⟩ := hs.2.2 x
    exact ⟨α e, he⟩
  · ext k
    show (QuotientAddGroup.mk (0, u k) : Q) = QuotientAddGroup.mk (g k, 0)
    apply mk_eq_mk
    exact ⟨-k, by simp⟩
  · ext e
    rfl
  · intro N f hf
    have hle' : Ns ≤ (f.comp (AddMonoidHom.fst L.carrier E.carrier)).ker := by
      rintro _ ⟨k, rfl⟩
      have := DFunLike.congr_fun hf k
      simpa using this
    refine ⟨QuotientAddGroup.lift Ns (f.comp (AddMonoidHom.fst _ _)) hle', ?_, ?_⟩
    · ext l; rfl
    · ext e; exact map_zero f

theorem splitz {A P B : ZObj} {j : A.carrier →+ P.carrier} {q : P.carrier →+ B.carrier}
    (hs : SESz j q) (r : P.carrier →+ A.carrier) (hr : r.comp j = AddMonoidHom.id _) :
    ∃ s : B.carrier →+ P.carrier, q.comp s = AddMonoidHom.id _ ∧
      j.comp r + s.comp q = AddMonoidHom.id _ := by
  let φ : P.carrier →+ P.carrier := AddMonoidHom.id _ - j.comp r
  have hφ : q.ker ≤ φ.ker := by
    intro x hx
    rw [← hs.2.1] at hx
    obtain ⟨a, rfl⟩ := hx
    have : r (j a) = a := DFunLike.congr_fun hr a
    simp [φ, this]
  let e := QuotientAddGroup.quotientKerEquivOfSurjective q hs.2.2
  let s : B.carrier →+ P.carrier :=
    (QuotientAddGroup.lift q.ker φ hφ).comp e.symm.toAddMonoidHom
  have key : ∀ p, s (q p) = φ p := by
    intro p
    have : e.symm (q p) = QuotientAddGroup.mk p := by
      rw [AddEquiv.symm_apply_eq]
      rfl
    show QuotientAddGroup.lift q.ker φ hφ (e.symm (q p)) = φ p
    rw [this]
    rfl
  refine ⟨s, ?_, ?_⟩
  · ext b
    obtain ⟨p, rfl⟩ := hs.2.2 b
    show q (s (q p)) = q p
    rw [key]
    simp [φ, sesz_vu hs]
  · ext p
    show j (r p) + s (q p) = p
    rw [key]
    simp [φ]

abbrev Cz : AbCat where
  Obj := ZObj
  Hom X Y := X.carrier →+ Y.carrier
  id _ := AddMonoidHom.id _
  comp g f := g.comp f
  zero _ _ := 0
  add f g := f + g
  neg f := -f
  id_comp _ := AddMonoidHom.ext fun _ => rfl
  comp_id _ := AddMonoidHom.ext fun _ => rfl
  comp_assoc _ _ _ := AddMonoidHom.ext fun _ => rfl
  add_assoc f g h := add_assoc f g h
  add_comm f g := add_comm f g
  zero_add f := zero_add f
  add_neg f := add_neg_cancel f
  comp_zero f := AddMonoidHom.ext fun _ => map_zero f
  zero_comp _ := AddMonoidHom.ext fun _ => rfl
  comp_add h f g := AddMonoidHom.ext fun x => map_add h (f x) (g x)
  add_comp _ _ _ := AddMonoidHom.ext fun _ => rfl
  zeroObj := ZObj.mk PUnit
  to_zeroObj_unique _ := AddMonoidHom.ext fun _ => Subsingleton.elim _ _
  from_zeroObj_unique f := AddMonoidHom.ext fun x => by
    have : x = 0 := Subsingleton.elim _ _
    rw [this, map_zero]
    rfl
  biproduct X Y := ZObj.mk (X.carrier × Y.carrier)
  inl X Y := AddMonoidHom.inl X.carrier Y.carrier
  inr X Y := AddMonoidHom.inr X.carrier Y.carrier
  fst X Y := AddMonoidHom.fst X.carrier Y.carrier
  snd X Y := AddMonoidHom.snd X.carrier Y.carrier
  fst_inl _ _ := AddMonoidHom.ext fun _ => rfl
  snd_inr _ _ := AddMonoidHom.ext fun _ => rfl
  fst_inr _ _ := AddMonoidHom.ext fun _ => rfl
  snd_inl _ _ := AddMonoidHom.ext fun _ => rfl
  biproduct_id X Y := AddMonoidHom.ext fun x => by
    obtain ⟨a, b⟩ := x
    show ((a, 0) + (0, b) : X.carrier × Y.carrier) = (a, b)
    simp
  IsSES u v := SESz u v
  ses_mono hs _ a b h := AddMonoidHom.ext fun x => hs.1 (DFunLike.congr_fun h x)
  ses_epi hs _ a b h := AddMonoidHom.ext fun x => by
    obtain ⟨y, rfl⟩ := hs.2.2 x
    exact DFunLike.congr_fun h y
  ses_comp_zero hs := AddMonoidHom.ext fun k => sesz_vu hs k
  ses_ker_univ := by
    intro K E N u v hs W h hh
    have hmem : ∀ w, h w ∈ u.range := by
      intro w
      rw [hs.2.1]
      exact DFunLike.congr_fun hh w
    refine ⟨(AddMonoidHom.ofInjective hs.1).symm.toAddMonoidHom.comp (h.codRestrict _ hmem), ?_⟩
    ext w
    show u ((AddMonoidHom.ofInjective hs.1).symm ⟨h w, hmem w⟩) = h w
    have := (AddMonoidHom.ofInjective hs.1).apply_symm_apply ⟨h w, hmem w⟩
    have := congrArg Subtype.val this
    rw [AddMonoidHom.ofInjective_apply] at this
    exact this
  pushout_ses g hs := pushoutz g hs
  ses_retract_to_split hs r hr := splitz hs r hr

end OMA.S_mo_224687.Pf

namespace OMA.S_mo_224687.Pf

theorem retract_of_section (C : AbCat) {K E N : C.Obj} {u : C.Hom K E} {v : C.Hom E N}
    (hs : C.IsSES u v) (σ : C.Hom N E) (hσ : C.comp v σ = C.id N) :
    ∃ r : C.Hom E K, C.comp r u = C.id K := by
  have hT : C.comp v (C.id E - C.comp σ v) = 0 := by
    rw [csub, C.comp_id, ← C.comp_assoc, hσ, C.id_comp, sub_self]
  obtain ⟨t, ht⟩ := C.ses_ker_univ hs _ hT
  refine ⟨t, C.ses_mono hs _ _ ?_⟩
  have hvu : C.comp v u = 0 := C.ses_comp_zero hs
  rw [← C.comp_assoc, ht, subc, C.id_comp, C.comp_assoc, hvu, czero, sub_zero, C.comp_id]

theorem inAdd_biprod_self (C : AbCat) (A : C.Obj) : InAdd C A (C.biproduct A A) := by
  refine ⟨2, (C.comp (C.inl A (C.biproduct A C.zeroObj)) (C.fst A A) +
      C.comp (C.inr A _) (C.comp (C.inl A C.zeroObj) (C.snd A A)) :
        C.Hom (C.biproduct A A) (C.biproduct A (C.biproduct A C.zeroObj))),
    (C.comp (C.inl A A) (C.fst A (C.biproduct A C.zeroObj)) +
      C.comp (C.inr A A) (C.comp (C.fst A C.zeroObj) (C.snd A (C.biproduct A C.zeroObj))) :
        C.Hom (C.biproduct A (C.biproduct A C.zeroObj)) (C.biproduct A A)), ?_⟩
  show C.comp (C.comp (C.inl A A) (C.fst A (C.biproduct A C.zeroObj)) +
      C.comp (C.inr A A) (C.comp (C.fst A C.zeroObj) (C.snd A (C.biproduct A C.zeroObj))))
      (C.comp (C.inl A (C.biproduct A C.zeroObj)) (C.fst A A) +
      C.comp (C.inr A _) (C.comp (C.inl A C.zeroObj) (C.snd A A))) = C.id _
  simp only [addc, cadd, C.comp_assoc, fst_inl', fst_inr', snd_inl', snd_inr', czero,
    add_zero, zero_add]
  exact bid A A

abbrev zA : ZObj := ZObj.mk ℤ
abbrev zS : ZObj := ZObj.mk (ZMod 2)
abbrev zE : ZObj := ZObj.mk (ZMod 4)

def f1z : ℤ × ℤ →+ ZMod 2 := (Int.castAddHom (ZMod 2)).comp (AddMonoidHom.fst ℤ ℤ)
abbrev zK1 : ZObj := ZObj.mk f1z.ker
abbrev f1c : Cz.Hom (Cz.biproduct zA zA) zS := f1z

def uS : ZMod 2 →+ ZMod 4 :=
  AddMonoidHom.mk' (fun y : ZMod 2 => if y = 0 then (0 : ZMod 4) else 2) (by decide)
def vS : ZMod 4 →+ ZMod 2 :=
  AddMonoidHom.mk' (fun x : ZMod 4 => if x = 0 ∨ x = 2 then (0 : ZMod 2) else 1) (by decide)

theorem ses_S : SESz (K := zS) (E := zE) (N := zS) uS vS := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    revert a b
    decide
  · ext x
    simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    revert x
    decide
  · intro y
    revert y
    decide

theorem not_ext_S : ¬ Ext1Vanishes Cz zS zS := by
  intro H
  obtain ⟨r, hr⟩ := H (E := zE) (u := uS) (v := vS) ses_S
  have h1 : r (uS 1) = 1 := DFunLike.congr_fun hr (1 : ZMod 2)
  have hu : uS 1 = (1 : ZMod 4) + 1 := by decide
  rw [hu, map_add] at h1
  have key : ∀ z : ZMod 2, z + z = 1 → False := by decide
  exact key _ h1

theorem ext_A (X : ZObj) : Ext1Vanishes Cz zA X := by
  intro E u v hs
  obtain ⟨e0, he0⟩ := hs.2.2 (1 : ℤ)
  apply retract_of_section Cz hs (zmultiplesHom E.carrier e0)
  apply AddMonoidHom.ext_int
  show v ((1 : ℤ) • e0) = (1 : ℤ)
  rw [one_smul]
  exact he0

theorem part5 : ∃ (C : AbCat) (A S K₁ : C.Obj) (ι₁ : C.Hom K₁ (C.biproduct A A))
       (f₁ : C.Hom (C.biproduct A A) S)
       (K₂ : C.Obj) (ι₂ : C.Hom K₂ S) (f₂ : C.Hom S C.zeroObj),
       Ext1Vanishes C A A ∧
       C.IsSES ι₁ f₁ ∧ IsRightApprox C (InAdd C A) f₁ ∧ ¬IsRightMinimal f₁ ∧
       IsEpi f₁ ∧ Ext1Vanishes C A K₁ ∧
       ¬Ext1Vanishes C S S ∧
       C.IsSES ι₂ f₂ ∧ IsRightApprox C (InAdd C S) f₂ ∧ ¬Ext1Vanishes C S K₂ := by
  have hsurj : Function.Surjective f1z := by
    intro x
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective x
    exact ⟨(n, 0), hn⟩
  refine ⟨Cz, zA, zS, zK1, (f1z.ker.subtype : f1z.ker →+ ℤ × ℤ), f1c,
    zS, Cz.id zS, (0 : ZMod 2 →+ PUnit), ext_A zA, ⟨?_, ?_, hsurj⟩, ?_, ?_, ?_, ext_A zK1,
    not_ext_S, ⟨?_, ?_, ?_⟩, ?_, not_ext_S⟩
  · exact Subtype.val_injective
  · exact AddSubgroup.range_subtype _
  · apply approx_of_lift Cz zA _ zS _ (inAdd_biprod_self Cz zA)
    intro g
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (n := 2) (g (1 : ℤ))
    refine ⟨(zmultiplesHom (ℤ × ℤ) ((n, 0) : ℤ × ℤ) : ℤ →+ ℤ × ℤ), ?_⟩
    apply AddMonoidHom.ext_int
    show f1z ((1 : ℤ) • ((n, 0) : ℤ × ℤ)) = g (1 : ℤ)
    rw [one_smul]
    exact hn
  · intro hmin
    have hf : Cz.comp f1c (Cz.comp (Cz.inl zA zA) (Cz.fst zA zA)) = f1c := by
      apply AddMonoidHom.ext
      intro x
      rfl
    obtain ⟨k, hk1, -⟩ := hmin _ hf
    have h := DFunLike.congr_fun hk1 (((0 : ℤ), (1 : ℤ)) : ℤ × ℤ)
    change k ((0 : ℤ), (0 : ℤ)) = ((0 : ℤ), (1 : ℤ)) at h
    rw [Prod.mk_zero_zero, map_zero] at h
    exact absurd (congrArg Prod.snd h) (by decide)
  · intro W a b hab
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y, rfl⟩ := hsurj x
    exact DFunLike.congr_fun hab y
  · intro a b h
    exact h
  · ext x
    simp
  · intro y
    exact ⟨0, Subsingleton.elim _ _⟩
  · apply approx_of_lift Cz zS _ _ _ (inAdd_self Cz zS)
    intro g
    exact ⟨0, (Cz.to_zeroObj_unique _).trans (Cz.to_zeroObj_unique _).symm⟩

end OMA.S_mo_224687.Pf

theorem OMA.solution : type_of% @OMA.S_mo_224687.main :=
  ⟨OMA.S_mo_224687.Pf.part1a, OMA.S_mo_224687.Pf.part1b, OMA.S_mo_224687.Pf.part2a,
    OMA.S_mo_224687.Pf.part2b, OMA.S_mo_224687.Pf.part3, OMA.S_mo_224687.Pf.part4,
    OMA.S_mo_224687.Pf.part5⟩
