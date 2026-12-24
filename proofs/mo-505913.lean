import OMAStatements.S_mo_505913
import Mathlib

-- Problem: mo-505913
-- Upstream: https://mathoverflow.net/questions/505913
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_505913

namespace OMA.Aux_mo_505913

lemma criterion (d : ℕ) (v : Z4) :
    sumAdBd d v ↔ (d : ℤ) ∣ v.2.1 ∧ (d : ℤ) ∣ v.2.2.2 := by
  constructor
  · rintro ⟨a,b,⟨ha,hz⟩,hb,rfl⟩
    have h := hb (1,0,0,0) (by simp [sublatticeAd])
    have k := hb (0,d,1,0) (by simp [sublatticeAd])
    simp [stdSymplectic] at h k
    exact ⟨⟨a.2.2.1, by simp [z4Add, ha, h]⟩, ⟨b.1, by simp [z4Add, hz] ; omega⟩⟩
  · rcases v with ⟨x,y,z,w⟩
    rintro ⟨⟨m,hm⟩,⟨n,hn⟩⟩
    change y = _ at hm
    change w = _ at hn
    subst y w
    refine ⟨(x-n,d*m,m,0),(n,0,z-m,d*n),⟨rfl,rfl⟩,?_,by simp [z4Add]⟩
    rintro a ⟨h,k⟩
    simp only [stdSymplectic, h, k]
    ring

lemma residue (d : ℕ) (hd : 0 < d) (x : ℤ) :
    ∃ i : Fin d, (d : ℤ) ∣ x + -(i.val : ℤ) := by
  have h := Int.emod_nonneg x (show (d : ℤ) ≠ 0 by omega)
  have k := Int.emod_lt_of_pos x (show (0 : ℤ) < d by omega)
  refine ⟨⟨(x % d).toNat, by omega⟩, ?_⟩
  rw [← sub_eq_add_neg, ← Int.modEq_iff_dvd]
  change ((x % (d : ℤ)).toNat : ℤ) % d = x % d
  rw [Int.toNat_of_nonneg h, Int.emod_emod]

lemma unique (d : ℕ) (i j : Fin d)
    (h : (d : ℤ) ∣ (i.val : ℤ) + -(j.val : ℤ)) : i = j := by
  rw [← sub_eq_add_neg, ← Int.modEq_iff_dvd] at h
  change (j.val : ℤ) % d = (i.val : ℤ) % d at h
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

end OMA.Aux_mo_505913

open OMA.Aux_mo_505913

theorem OMA.solution : type_of% @OMA.S_mo_505913.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X inst A B
    refine ⟨⟨fun p => ⟨p.val.1.val,p.val.1.property,?_⟩,
      fun x => ⟨(⟨x.val,x.property.1⟩,⟨-x.val,B.neg_mem x.property.2⟩),add_neg_cancel _⟩,
      ?_,fun _ => rfl⟩⟩
    · rw [eq_neg_of_add_eq_zero_left p.property]
      exact B.neg_mem p.val.2.property
    · intro p
      exact Subtype.ext (Prod.ext rfl (Subtype.ext (neg_eq_of_add_eq_zero_right p.property)))
  · intro L inst E A nd
    have sub (a x y : L) : E.eval a (x-y) = E.eval a x - E.eval a y := by
      have h := E.add_right a (x-y) y
      rw [sub_add_cancel] at h
      omega
    have crit (x : L) : sumSublattice A (orthSublattice E A) x ↔
        InPolarizationImage E A (restrictForm E A x) := by
      constructor
      · rintro ⟨a,b,ha,hb,rfl⟩
        refine ⟨a,ha,?_⟩
        funext t
        simp [restrictForm,E.add_right,hb t.val t.property]
      · rintro ⟨a,ha,h⟩
        refine ⟨a,x-a,ha,?_,add_sub_cancel _ _⟩
        intro t ht
        rw [sub, sub_eq_zero]
        exact congrFun h.symm ⟨t,ht⟩
    refine ⟨?_,?_,crit,?_⟩
    · intro x hx ho
      apply nd x hx
      intro y hy
      have h := E.alt (x+y)
      rw [E.add_left,E.add_right,E.add_right,E.alt,E.alt,ho y hy] at h
      omega
    · intro x
      exact ⟨fun h a ha => congrFun h ⟨a,ha⟩,fun h => funext fun a => h a.val a.property⟩
    · intro surj
      constructor
      · intro f hf
        obtain ⟨x,rfl⟩ := surj f hf
        exact ⟨x,rfl,(crit x).symm⟩
      · intro x y
        rw [crit]
        exact iff_of_eq (congrArg (InPolarizationImage E A) (funext fun a => (sub a.val x y).symm))
  · intro d hd
    refine ⟨criterion d,?_,?_⟩
    · intro v
      obtain ⟨i,hi⟩ := residue d hd v.2.1
      obtain ⟨j,hj⟩ := residue d hd v.2.2.2
      exact ⟨(i,j),(criterion d _).mpr ⟨hi,hj⟩⟩
    · intro p q h
      obtain ⟨hi,hj⟩ := (criterion d _).mp h
      exact Prod.ext (OMA.Aux_mo_505913.unique d p.1 q.1 hi)
        (OMA.Aux_mo_505913.unique d p.2 q.2 hj)
  · intro d hd
    constructor
    · rintro ⟨x,y,z,w⟩
      refine ⟨(x,y,0,0),(0,0,z,w),⟨rfl,rfl⟩,?_,by simp [z4Add]⟩
      rintro a ⟨h,k⟩
      simp [scaledSymplectic,stdSymplectic,h,k]
    · rintro ⟨a,_,h⟩
      have k := h (0,1,0,0) ⟨rfl,rfl⟩
      have e := Int.eq_one_of_dvd_one (show (0 : ℤ) ≤ d by omega)
        ⟨stdSymplectic (0,1,0,0) a,k.symm⟩
      omega
