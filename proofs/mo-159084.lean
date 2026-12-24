import OMAStatements.S_mo_159084
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Sigma.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_159084

namespace OMA.P_mo_159084

variable {G : Grp} {X : GAction G} {F : X.Carrier → Type}

def gg (G : Grp) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul

theorem i_one (G : Grp) : G.inv G.one = G.one := by
  letI := gg G
  change (1 : G.Carrier)⁻¹ = 1
  simp

theorem ii (G : Grp) (g : G.Carrier) : G.inv (G.inv g) = g := by
  letI := gg G
  change g⁻¹⁻¹ = g
  simp

theorem im (G : Grp) (g h : G.Carrier) : G.inv (G.mul g h) = G.mul (G.inv h) (G.inv g) := by
  letI := gg G
  change (g * h)⁻¹ = h⁻¹ * g⁻¹
  exact mul_inv_rev g h

theorem sig_cast {T : Type} {E : T → Type} {x y : T} (h : x = y) (v : E x) :
    (⟨y, h ▸ v⟩ : Sigma E) = ⟨x,v⟩ := by cases h; rfl

theorem cast_from_sigma {T : Type} {E : T → Type} {x y : T} (h : x = y) {v : E x} {w : E y}
    (e : (⟨x,v⟩ : Sigma E) = ⟨y,w⟩) : h ▸ v = w := by
  cases h
  exact eq_of_heq (Sigma.mk.inj_iff.mp e).2

def tm (θ : EquivCocycle X F) (g : G.Carrier) (p : Sigma F) : Sigma F :=
  ⟨_, θ.theta g p.1 p.2⟩

def lm (α : EquivBundleAction X F) (g : G.Carrier) (p : Sigma F) : Sigma F :=
  ⟨_, α.lift g p.1 p.2⟩

theorem tm1 (θ : EquivCocycle X F) (p : Sigma F) : tm θ G.one p = p := by
  rcases p with ⟨x,v⟩
  exact Sigma.eq (by simp [tm,i_one,X.act_one]) (θ.norm x v _)

theorem tmm (θ : EquivCocycle X F) (g h : G.Carrier) (p : Sigma F) :
    tm θ (G.mul g h) p = tm θ h (tm θ g p) := by
  rcases p with ⟨x,v⟩
  exact Sigma.eq (by simp [tm,im,X.act_mul]) (θ.cocycle g h x v _).symm

theorem lm1 (α : EquivBundleAction X F) (p : Sigma F) : lm α G.one p = p := by
  rcases p with ⟨x,v⟩
  exact Sigma.eq (X.act_one x) (α.lift_one x v)

theorem lmm (α : EquivBundleAction X F) (g h : G.Carrier) (p : Sigma F) :
    lm α (G.mul g h) p = lm α g (lm α h p) := by
  rcases p with ⟨x,v⟩
  exact (Sigma.eq (X.act_mul g h x).symm (α.lift_mul g h x v).symm).symm

def ta (θ : EquivCocycle X F) : EquivBundleAction X F := by
  let L (g : G.Carrier) (x : X.Carrier) (v : F x) : F (X.act g x) :=
    (congrArg (fun a => X.act a x) (ii G g)) ▸ θ.theta (G.inv g) x v
  have hl (g : G.Carrier) (x : X.Carrier) (v : F x) :
      (⟨X.act g x, L g x v⟩ : Sigma F) = tm θ (G.inv g) ⟨x,v⟩ := sig_cast _ _
  refine ⟨L, ?_, ?_⟩
  · intro x v
    apply cast_from_sigma
    rw [hl, i_one, tm1]
  · intro g h x v
    symm
    apply cast_from_sigma
    rw [hl, hl, hl, im, tmm]

theorem ta_map (θ : EquivCocycle X F) (g : G.Carrier) (p : Sigma F) :
    lm (ta θ) g p = tm θ (G.inv g) p := by
  rcases p with ⟨x,v⟩
  exact sig_cast _ _

def oa (α : EquivBundleAction X F) : EquivCocycle X F where
  theta g x v := α.lift (G.inv g) x v
  cocycle g h x v e := by
    symm
    apply cast_from_sigma
    change lm α (G.inv (G.mul g h)) ⟨x,v⟩ = lm α (G.inv h) (lm α (G.inv g) ⟨x,v⟩)
    rw [im, lmm]
  norm x v e := by
    apply cast_from_sigma
    change lm α (G.inv G.one) ⟨x,v⟩ = ⟨x,v⟩
    rw [i_one, lm1]

theorem oa_map (α : EquivBundleAction X F) (g : G.Carrier) (p : Sigma F) :
    tm (oa α) g p = lm α (G.inv g) p := by rfl

theorem tex (θ ψ : EquivCocycle X F) (h : ∀ g p, tm θ g p = tm ψ g p) : θ = ψ := by
  have e : θ.theta = ψ.theta := by
    funext g x v
    exact eq_of_heq (Sigma.mk.inj_iff.mp (h g ⟨x,v⟩)).2
  cases θ
  cases ψ
  congr

theorem lex (α β : EquivBundleAction X F) (h : ∀ g p, lm α g p = lm β g p) : α = β := by
  have e : α.lift = β.lift := by
    funext g x v
    exact eq_of_heq (Sigma.mk.inj_iff.mp (h g ⟨x,v⟩)).2
  cases α
  cases β
  congr

theorem act_inv {A : GGroup G} (g : G.Carrier) (a : A.grp.Carrier) :
    A.act g (A.grp.inv a) = A.grp.inv (A.act g a) := by
  letI := gg A.grp
  symm
  apply inv_eq_of_mul_eq_one_right
  change A.grp.mul (A.act g a) (A.act g (A.grp.inv a)) = A.grp.one
  rw [← A.act_hom_mul, A.grp.mul_inv, A.act_hom_one]

def ag (A : AbGMod G) : AddCommGroup A.Carrier := by
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  exact {
    add := A.add
    zero := A.zero
    neg := A.neg
    add_assoc := A.add_assoc
    add_comm := A.add_comm
    zero_add := A.zero_add
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_zero a := by
      change A.add a A.zero = a
      rw [A.add_comm, A.zero_add]
    neg_add_cancel a := by
      change A.add (A.neg a) a = A.zero
      rw [A.add_comm, A.add_neg] }

end OMA.P_mo_159084

open OMA.P_mo_159084

theorem OMA.solution : type_of% @OMA.S_mo_159084.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G X
    refine ⟨?_, ?_, ?_⟩
    · intro x
      simp [d10,d11,s0,i_one,X.act_one]
    · rintro ⟨g,h,x⟩
      simp [d10,d11,d20,d21,d22,im,X.act_mul]
    · rintro ⟨g,h,k,x⟩
      simp [d20,d21,d22,d30,d31,d32,d33,im,X.act_mul,G.mul_assoc]
  · intro G X F
    constructor
    · intro θ g x v h₁ h₂
      constructor
      · apply cast_from_sigma
        change tm θ (G.inv g) (tm θ g ⟨x,v⟩) = ⟨x,v⟩
        rw [← tmm,G.mul_inv,tm1]
      · apply cast_from_sigma
        change tm θ g (tm θ (G.inv g) ⟨x,v⟩) = ⟨x,v⟩
        rw [← tmm,G.inv_mul,tm1]
    · refine ⟨ta, oa, ?_, ?_⟩
      · intro θ
        apply tex
        intro g p
        rw [oa_map,ta_map,ii]
      · intro α
        apply lex
        intro g p
        rw [ta_map,oa_map,ii]
  · intro G A
    let B := A.grp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro α
      have h := α.cocycle G.one G.one
      rw [G.one_mul,A.act_one] at h
      have e := congrArg (B.mul (B.inv (α.val G.one))) h
      simpa [B, ← A.grp.mul_assoc,A.grp.inv_mul,A.grp.one_mul] using e.symm
    · intro α
      exact ⟨A.grp.one, fun g => by simp [i_one,A.act_hom_one,A.grp.one_mul,A.grp.mul_one]⟩
    · rintro α β ⟨a, ha⟩
      refine ⟨A.grp.inv a, fun g => ?_⟩
      rw [ha,ii,act_inv]
      simp only [A.grp.mul_assoc, ← A.grp.mul_assoc (α.val g), A.grp.mul_inv, A.grp.mul_one]
      rw [← A.grp.mul_assoc,A.grp.mul_inv,A.grp.one_mul]
    · rintro α β γ ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨A.grp.mul a b, fun g => by rw [hb,ha,im,A.act_hom_mul]; simp only [A.grp.mul_assoc]⟩
  · intro G A
    letI := ag A
    refine ⟨?_, ?_, ?_⟩
    · intro a g h
      simp only [delta0,delta1,A.act_add,A.act_neg,A.act_mul]
      change (A.act g (A.act h a) + -A.act g a) + -(A.act g (A.act h a) + -a) + (A.act g a + -a) = 0
      abel
    · intro f g h k
      simp only [delta1,delta2,A.act_add,A.act_neg,A.act_mul,G.mul_assoc]
      change (A.act g (A.act h (f k)) + -A.act g (f (G.mul h k)) + A.act g (f h)) +
        -(A.act g (A.act h (f k)) + -f (G.mul g (G.mul h k)) + f (G.mul g h)) +
        (A.act g (f (G.mul h k)) + -f (G.mul g (G.mul h k)) + f g) +
        -(A.act g (f h) + -f (G.mul g h) + f g) = 0
      abel
    · intro f
      constructor
      · intro H g h
        have e := H g h
        change A.act g (f h) + -f (G.mul g h) + f g = 0 at e
        change f (G.mul g h) = f g + A.act g (f h)
        apply sub_eq_zero.mp
        calc
          f (G.mul g h) - (f g + A.act g (f h)) = -(A.act g (f h) + -f (G.mul g h) + f g) := by abel
          _ = 0 := by rw [e, neg_zero]
      · intro H g h
        unfold delta1
        rw [H]
        change A.act g (f h) + -(f g + A.act g (f h)) + f g = 0
        abel
