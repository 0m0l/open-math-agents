import OMAStatements.S_mo_297713
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_297713

namespace OMA.P_mo_297713

variable {G X T : Type} [Group G] {α : GAction G X}

noncomputable def reverseIso {A B : QuotStackObj α T} (e : QuotStackIso A B) :
    QuotStackIso B A := by
  classical
  let inv := fun q => Classical.choose (e.surj q)
  have hi : ∀ q, e.toFun (inv q) = q := fun q => Classical.choose_spec (e.surj q)
  refine ⟨inv, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    rw [← e.proj_comp, hi]
  · intro g q
    apply e.inj
    rw [hi, e.act_comp, hi]
  · intro q
    rw [← e.phi_comp, hi]
  · intro p q h
    rw [← hi p, ← hi q, h]
  · intro p
    exact ⟨e.toFun p, e.inj _ _ (hi _)⟩

def sectionIso (A : QuotStackObj α T) (s : T → A.torsor.P)
    (hs : ∀ t, A.torsor.proj (s t) = t) : QuotStackIso (atlasObj α (A.phi ∘ s)) A := by
  refine ⟨fun p => A.torsor.act p.1 (s p.2), ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    exact (A.torsor.proj_act _ _).trans (hs _)
  · intro g p
    exact A.torsor.act_mul _ _ _
  · intro p
    exact A.equivariant _ _
  · rintro ⟨g, t⟩ ⟨h, u⟩ e
    have ht : t = u := by
      simpa only [A.torsor.proj_act, hs] using congrArg A.torsor.proj e
    subst u
    have hg : g = h := by
      rw [← A.torsor.div_act g (s t), ← A.torsor.div_act h (s t)]
      congr 1
    subst h
    rfl
  · intro p
    exact ⟨(A.torsor.div (s (A.torsor.proj p)) p (hs _), A.torsor.proj p),
      A.torsor.act_div _ _ _⟩

def unitIso (A : QuotStackObj α T) (p : A.torsor.P) :
    QuotStackIso (atlasObj α (fun (_ : Unit) => A.phi p))
      (pullbackObj (fun (_ : Unit) => A.torsor.proj p) A) :=
  sectionIso (pullbackObj (fun (_ : Unit) => A.torsor.proj p) A) (fun u => ⟨(u, p), rfl⟩) (fun _ => rfl)

theorem mem_iff (F : Substack α) (A : QuotStackObj α T) :
    F.mem A ↔ ∀ p : A.torsor.P, pullbackSubscheme F (A.phi p) := by
  constructor
  · intro h p
    exact F.iso_closed ⟨reverseIso (unitIso A p)⟩ (F.pullback_stable _ A h)
  · intro h
    apply F.torsor_descent A
    exact F.iso_closed ⟨sectionIso (pullbackObj A.torsor.proj A) (fun p => ⟨(p, p), rfl⟩) (fun _ => rfl)⟩
      (F.pointwise_triv A.phi h)

theorem invariant (F : Substack α) (g : G) (x : X)
    (hx : pullbackSubscheme F x) : pullbackSubscheme F (α.act g x) := by
  apply F.iso_closed ?_ hx
  refine ⟨⟨fun p => (p.1 * g⁻¹, p.2), fun _ => rfl, ?_, ?_, ?_, ?_⟩⟩
  · intro h p
    exact Prod.ext (mul_assoc _ _ _) rfl
  · intro p
    change α.act (p.1 * g⁻¹) (α.act g x) = α.act p.1 x
    rw [← α.act_mul, mul_assoc, inv_mul_cancel, mul_one]
  · intro p q h
    have hs := congrArg Prod.snd h
    exact Prod.ext (mul_right_cancel (congrArg Prod.fst h)) hs
  · intro q
    exact ⟨(q.1 * g, q.2), Prod.ext (by rw [mul_assoc, mul_inv_cancel, mul_one]) rfl⟩

theorem contractible (A : QuotStackObj (leftMulAction G) T) :
    Nonempty (QuotStackIso A (atlasObj (leftMulAction G) (fun _ => (1 : G)))) ∧
      ∀ (e₁ e₂ : QuotStackIso A (atlasObj (leftMulAction G) (fun _ => (1 : G))))
        p, e₁.toFun p = e₂.toFun p := by
  constructor
  · refine ⟨⟨fun p => (A.phi p, A.torsor.proj p), fun _ => rfl, ?_, ?_, ?_, ?_⟩⟩
    · intro g p
      exact Prod.ext (A.equivariant g p) (A.torsor.proj_act g p)
    · intro p
      exact mul_one _
    · intro p q h
      have hp : A.torsor.proj p = A.torsor.proj q := congrArg Prod.snd h
      have he := A.equivariant (A.torsor.div p q hp) p
      rw [A.torsor.act_div] at he
      change A.phi q = A.torsor.div p q hp * A.phi p at he
      have hd : A.torsor.div p q hp = 1 :=
        mul_right_cancel (he.symm.trans ((congrArg Prod.fst h).symm.trans (one_mul _).symm))
      simpa only [hd, A.torsor.act_one] using A.torsor.act_div p q hp
    · rintro ⟨g, t⟩
      obtain ⟨p, hp⟩ := A.torsor.surj t
      refine ⟨A.torsor.act (g * (A.phi p)⁻¹) p, Prod.ext ?_ ((A.torsor.proj_act _ _).trans hp)⟩
      rw [A.equivariant]
      change (g * (A.phi p)⁻¹) * A.phi p = g
      rw [mul_assoc, inv_mul_cancel, mul_one]
  · intro e₁ e₂ p
    have hp (e : QuotStackIso A (atlasObj (leftMulAction G) (fun _ => (1 : G)))) :
        (e.toFun p).1 = A.phi p := by
      have h := e.phi_comp p
      change (e.toFun p).1 * 1 = A.phi p at h
      simpa only [mul_one] using h
    exact Prod.ext ((hp e₁).trans (hp e₂).symm) ((e₁.proj_comp p).trans (e₂.proj_comp p).symm)

end OMA.P_mo_297713

open OMA.P_mo_297713

theorem OMA.solution : type_of% @OMA.S_mo_297713.main := by
  refine ⟨⟨fun _ _ _ A => contractible A, ?_, ?_⟩, ?_, ?_⟩
  · refine ⟨fun _ A => (contractible A).1, fun _ A => (contractible A).1, ?_⟩
    rintro ⟨f, g, h⟩
    have ht : g Z2.zero = g Z2.one := by cases g Z2.zero; cases g Z2.one; rfl
    exact Z2.noConfusion ((h Z2.zero).symm.trans ((congrArg f ht).trans (h Z2.one)))
  · intro G X inst α T A
    exact ⟨reverseIso (sectionIso (pullbackObj A.torsor.proj A) (fun p => ⟨(p, p), rfl⟩) (fun _ => rfl))⟩
  · intro G X inst α F
    refine ⟨?_, fun _ A => mem_iff F A, ?_⟩
    · intro g x
      refine ⟨invariant F g x, ?_⟩
      intro h
      have hm := invariant F g⁻¹ (α.act g x) h
      rwa [← α.act_mul, inv_mul_cancel, α.act_one] at hm
    · intro hZ T
      let toF (B : QuotStackObj (restrictAction α (pullbackSubscheme F) hZ) T) :
          {A : QuotStackObj α T // F.mem A} :=
        ⟨⟨B.torsor, fun p => (B.phi p).1, fun g p => congrArg Subtype.val (B.equivariant g p)⟩,
          (mem_iff F _).2 (fun p => (B.phi p).2)⟩
      let ofF (A : {A : QuotStackObj α T // F.mem A}) :
          QuotStackObj (restrictAction α (pullbackSubscheme F) hZ) T :=
        ⟨A.val.torsor, fun p => ⟨A.val.phi p, (mem_iff F _).1 A.property p⟩,
          fun g p => Subtype.ext (A.val.equivariant g p)⟩
      exact ⟨toF, ofF, fun B => by cases B; rfl, fun A => by cases A; rfl⟩
  · intro G X inst α F U A T f
    have iffFiber : F.mem (pullbackObj f A) ↔ ∀ t : T, fiberLocus F A (f t) := by
      constructor
      · intro h t
        apply (mem_iff F _).2
        intro q
        exact (mem_iff F _).1 h ⟨(t, q.val.2), q.property⟩
      · intro h
        apply (mem_iff F _).2
        intro q
        exact (mem_iff F _).1 (h q.val.1) ⟨((), q.val.2), q.property⟩
    exact ⟨iffFiber, fun h => ⟨fun t => ⟨f t, iffFiber.mp h t⟩, fun _ => rfl,
      fun _ he t => Subtype.ext (he t)⟩⟩
