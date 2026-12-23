import OMAStatements.S_mo_249865
import Mathlib

namespace OMA.Aux249865
open OMA.S_mo_249865
open scoped TensorProduct
section
variable {A B N : Type} [Ring A] [Ring B] [AddCommGroup N] [Module A N]
noncomputable def g (φ : A →+* B) (b : B) (n : N) : BalancedTensor φ N :=
  QuotientAddGroup.mk' _ (FreeAbelianGroup.of (b,n))
theorem gl (φ : A →+* B) (b c : B) (n : N) : g φ (b+c) n = g φ b n + g φ c n := by
  have h : FreeAbelianGroup.of (b+c,n) - FreeAbelianGroup.of (b,n) - FreeAbelianGroup.of (c,n) ∈ tensorRel φ N :=
    AddSubgroup.subset_closure (Or.inl (Or.inl ⟨b,c,n,rfl⟩))
  have hh := (QuotientAddGroup.eq_zero_iff _).2 h
  change QuotientAddGroup.mk' _ _ = 0 at hh
  simp only [map_sub] at hh
  change g φ (b+c) n - g φ b n - g φ c n = 0 at hh
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp hh)).trans (add_comm _ _)
theorem gr (φ : A →+* B) (b : B) (n m : N) : g φ b (n+m) = g φ b n + g φ b m := by
  have h : FreeAbelianGroup.of (b,n+m) - FreeAbelianGroup.of (b,n) - FreeAbelianGroup.of (b,m) ∈ tensorRel φ N :=
    AddSubgroup.subset_closure (Or.inl (Or.inr ⟨b,n,m,rfl⟩))
  have hh := (QuotientAddGroup.eq_zero_iff _).2 h
  change QuotientAddGroup.mk' _ _ = 0 at hh
  simp only [map_sub] at hh
  change g φ b (n+m) - g φ b n - g φ b m = 0 at hh
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp hh)).trans (add_comm _ _)
theorem gb (φ : A →+* B) (b : B) (a : A) (n : N) : g φ (b*φ a) n = g φ b (a • n) := by
  have h : FreeAbelianGroup.of (b*φ a,n) - FreeAbelianGroup.of (b,a • n) ∈ tensorRel φ N :=
    AddSubgroup.subset_closure (Or.inr ⟨b,a,n,rfl⟩)
  have hh := (QuotientAddGroup.eq_zero_iff _).2 h
  change QuotientAddGroup.mk' _ _ = 0 at hh
  simpa only [g, map_sub, sub_eq_zero] using hh
noncomputable def bi (φ : A →+* B) : B →+ N →+ BalancedTensor φ N :=
  AddMonoidHom.mk' (fun b => AddMonoidHom.mk' (g φ b) (gr φ b)) (fun b c => by ext n; exact gl φ b c n)
noncomputable def ev {D : Type} [AddCommGroup D] (φ : A →+* B) (k : B → N → D)
    (hl : ∀ b c n, k (b+c) n = k b n + k c n)
    (hr : ∀ b n m, k b (n+m) = k b n + k b m)
    (hb : ∀ b a n, k (b*φ a) n = k b (a • n)) : BalancedTensor φ N →+ D :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift (fun z : B × N => k z.1 z.2)) (by
    intro z hz
    have h : tensorRel φ N ≤ (FreeAbelianGroup.lift (fun z : B × N => k z.1 z.2)).ker := by
      rw [tensorRel, AddSubgroup.closure_le]
      rintro _ ((⟨b,c,n,rfl⟩ | ⟨b,n,m,rfl⟩) | ⟨b,a,n,rfl⟩) <;>
        simp [AddMonoidHom.mem_ker, hl, hr, hb]
    exact h hz)
theorem evg {D : Type} [AddCommGroup D] (φ : A →+* B) (k : B → N → D) (hl hr hb) (b : B) (n : N) :
    ev φ k hl hr hb (g φ b n) = k b n := by simp [ev,g]
theorem mg {N' : Type} [AddCommGroup N'] [Module A N'] (φ : A →+* B) (f : N →ₗ[A] N') (b : B) (n : N) :
    mapBalancedTensor φ f (g φ b n) = g φ b (f n) := by simp [mapBalancedTensor,g]
theorem extg {D : Type} [AddCommGroup D] (φ : A →+* B) {F G : BalancedTensor φ N →+ D}
    (h : ∀ b n, F (g φ b n) = G (g φ b n)) : F = G := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk'_surjective (tensorRel φ N) x
  have he : F.comp (QuotientAddGroup.mk' _) = G.comp (QuotientAddGroup.mk' _) := by
    apply FreeAbelianGroup.lift_ext
    rintro ⟨b,n⟩
    exact h b n
  exact DFunLike.congr_fun he w
section
variable {C D : Type} [CommRing C] [CommRing D] [Algebra C D]
variable {V : Type} [AddCommGroup V] [Module C V]
noncomputable def cv : BalancedTensor (algebraMap C D) V →+ D ⊗[C] V :=
  ev _ (TensorProduct.tmul C) TensorProduct.add_tmul TensorProduct.tmul_add
    (fun b a n => by simpa [Algebra.smul_def,mul_comm] using (TensorProduct.smul_tmul (R:=C) a b n))
noncomputable def vc : D ⊗[C] V →+ BalancedTensor (algebraMap C D) V :=
  TensorProduct.liftAddHom (bi _) (fun a b n => by
    change g _ (a • b) n = g _ b (a • n)
    rw [Algebra.smul_def,mul_comm,gb])
theorem flatComm [Module.Flat C D] : IsRightFlat (algebraMap C D) := by
  intro X Y _ _ _ _ f hf x y h
  have inv : (vc (C:=C) (D:=D) (V:=X)).comp cv = AddMonoidHom.id _ := by
    apply extg
    intro b n
    simp [vc, cv, evg, bi]
  have nat : (cv (C:=C) (D:=D) (V:=Y)).comp (mapBalancedTensor _ f) =
      (f.lTensor D).toAddMonoidHom.comp cv := by
    apply extg
    intro b n
    simp [mg,cv,evg]
  have t := congrArg (cv (C:=C) (D:=D)) h
  have t' : f.lTensor D (cv x) = f.lTensor D (cv y) := by
    exact (DFunLike.congr_fun nat x).symm.trans (t.trans (DFunLike.congr_fun nat y))
  have v := congrArg (vc (C:=C) (D:=D)) (Module.Flat.lTensor_preserves_injective_linearMap f hf t')
  simpa only [← AddMonoidHom.comp_apply, inv, AddMonoidHom.id_apply] using v
end
end
section
variable {A B : Type} [Ring A] [Ring B] (φ : A →+* B)
variable {ι : Type} [Fintype ι] (c : ι → B) (L : ι → B →+ A)
variable (hb : ∀ i b a, L i (b*φ a) = L i b*a)
noncomputable def coord {X : Type} [AddCommGroup X] [Module A X] (i : ι) : BalancedTensor φ X →+ X :=
  ev φ (fun b n => L i b • n) (fun _ _ _ => by rw [map_add,add_smul])
    (fun _ _ _ => smul_add _ _ _) (fun _ _ _ => by rw [hb,mul_smul])
theorem dualFlat (hb : ∀ i b a, L i (b*φ a) = L i b*a) (hc : ∀ b, ∑ i, c i * φ (L i b) = b) : IsRightFlat φ := by
  classical
  intro X Y _ _ _ _ f hf x y h
  let d := coord (X:=X) φ L hb
  have inv : (∑ i, (bi φ (c i)).comp (d i)) = AddMonoidHom.id (BalancedTensor φ X) := by
    apply extg
    intro b n
    simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
    change ∑ i, g φ (c i) (coord φ L hb i (g φ b n)) = g φ b n
    simp only [coord, evg, ← gb]
    have hsum := DFunLike.congr_fun (map_sum (bi (N:=X) φ) (fun i => c i * φ (L i b)) Finset.univ) n
    simpa only [hc, AddMonoidHom.finsetSum_apply, bi, AddMonoidHom.mk'_apply] using hsum.symm
  have hv (i : ι) : d i x = d i y := by
    have nat : (coord (X:=Y) φ L hb i).comp (mapBalancedTensor _ f) = f.toAddMonoidHom.comp (d i) := by
      apply extg
      intro b n
      simp [mg, d, coord, evg]
    apply hf
    exact (DFunLike.congr_fun nat x).symm.trans
      ((congrArg (coord φ L hb i) h).trans (DFunLike.congr_fun nat y))
  have ht : (∑ i, (bi φ (c i)).comp (d i)) x = (∑ i, (bi φ (c i)).comp (d i)) y := by
    simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, hv]
  simpa [inv] using ht
end

abbrev U := ℤ × ℤ
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ
def tri : Subring Mat where
  carrier := {m | m 1 0 = 0}
  one_mem' := by decide
  zero_mem' := rfl
  add_mem' := by intro a b ha hb; change a 1 0 + b 1 0 = 0; rw [show a 1 0 = 0 from ha, show b 1 0 = 0 from hb, add_zero]
  neg_mem' := by intro a ha; change -(a 1 0) = 0; rw [show a 1 0 = 0 from ha,neg_zero]
  mul_mem' := by
    intro a b ha hb
    change (a*b) 1 0 = 0
    simp [Matrix.mul_apply,Fin.sum_univ_two,show a 1 0 = 0 from ha,show b 1 0 = 0 from hb]
abbrev R := ↥tri
def M (a b c : ℤ) : R := ⟨!![a,b;0,c],rfl⟩
theorem rep (m : R) : M (m.val 0 0) (m.val 0 1) (m.val 1 1) = m := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact m.property.symm
theorem Mplus (a b c d e f : ℤ) : M a b c + M d e f = M (a+d) (b+e) (c+f) := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [M]
theorem Mmul (a b c d e f : ℤ) : M a b c * M d e f = M (a*d) (a*e+b*f) (c*f) := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [M,Matrix.mul_apply,Fin.sum_univ_two]
def iR : U →+* R where
  toFun u := M u.1 0 u.2
  map_one' := by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_zero' := by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_add' := by intro x y; rw [Mplus]; simp
  map_mul' := by intro x y; rw [Mmul]; simp
def first : R →+* ℤ where
  toFun m := m.val 0 0
  map_zero' := rfl
  map_one' := rfl
  map_add' := by intros; rfl
  map_mul' := by
    intro x y
    change (x.val*y.val) 0 0 = _
    simp [Matrix.mul_apply,Fin.sum_univ_two,show y.val 1 0 = 0 from y.property]
def coeff : Fin 3 → R →+ U :=
  ![AddMonoidHom.mk' (fun m : R => (m.val 0 0,0)) (by intros; ext <;> simp),
    AddMonoidHom.mk' (fun m : R => (0,m.val 0 1)) (by intros; ext <;> simp),
    AddMonoidHom.mk' (fun m : R => (0,m.val 1 1)) (by intros; ext <;> simp)]
theorem flatR : IsRightFlat iR := by
  apply dualFlat iR ![M 1 0 0,M 0 1 0,M 0 0 1] coeff
  · intro i x u
    obtain ⟨a,b,c,h⟩ : ∃ a b c, M a b c = x := ⟨_,_,_,rep x⟩
    subst x
    change coeff i (M a b c * M u.1 0 u.2) = _
    rw [Mmul]
    fin_cases i <;> ext <;> simp [coeff,M]
  · intro x
    rw [← rep x]
    simp [Fin.sum_univ_three,coeff,iR,Mmul,Mplus]
    rfl
def u : U := (1,2)
abbrev T := Localization.Away u
abbrev iT : U →+* T := algebraMap U T
theorem injT : Function.Injective iT := by
  apply IsLocalization.injective (M:=Submonoid.powers u) T
  intro z hz
  obtain ⟨k,rfl⟩ := hz
  apply pow_mem
  rw [mem_nonZeroDivisors_iff_right]
  rintro ⟨a,b⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change a*1=0 at h₁
  change b*2=0 at h₂
  ext <;> simp_all
def I : Submodule R R where
  carrier := {m | Even (m.val 1 1)}
  zero_mem' := ⟨0,by decide⟩
  add_mem' := by intro a b ha hb; exact Even.add ha hb
  smul_mem' := by
    intro a b hb
    change Even ((a.val*b.val) 1 1)
    simpa [Matrix.mul_apply,Fin.sum_univ_two,show a.val 1 0 = 0 from a.property] using (Even.mul_left (show Even (b.val 1 1) from hb) (a.val 1 1))
def E : I := ⟨M 0 1 0,0,rfl⟩
def D : I := ⟨M 0 0 2,1,rfl⟩
noncomputable def fstT : T →+* ℤ := IsLocalization.Away.lift u (g:=RingHom.fst ℤ ℤ) (show IsUnit (1:ℤ) from isUnit_one)
open CategoryTheory in
theorem bad {P : Type} [Ring P] (j : R →+* P) (k : T →+* P)
    (sq : CategoryTheory.IsPushout (RingCat.ofHom iR) (RingCat.ofHom iT) (RingCat.ofHom j) (RingCat.ofHom k)) :
    ¬ IsRightFlat j := by
  intro flat
  have comm (a : U) : j (iR a) = k (iT a) := congrArg (fun f => RingCat.Hom.hom f a) sq.w
  have hc : RingCat.ofHom iR ≫ RingCat.ofHom first = RingCat.ofHom iT ≫ RingCat.ofHom fstT := by
    ext a
    change a.1 = fstT (algebraMap U T a)
    exact (IsLocalization.Away.lift_eq u (g:=RingHom.fst ℤ ℤ) (show IsUnit (1:ℤ) from isUnit_one) a (S:=T)).symm
  let π := (sq.desc (RingCat.ofHom first) (RingCat.ofHom fstT) hc).hom
  have pj (r : R) : π (j r) = first r := congrArg (fun f => RingCat.Hom.hom f r) (sq.inl_desc _ _ hc)
  let β := j E.val * k (IsLocalization.Away.invSelf u)
  have de : D.val = iR u * iR (0,1) := by change M 0 0 2 = M 1 0 2 * M 0 0 1; rw [Mmul]; norm_num
  have fe : E.val * iR (0,1) = E.val := by change M 0 1 0 * M 0 0 1 = _; rw [Mmul]; norm_num [E]
  have prod : β * j D.val = j E.val := by
    have hi : (IsLocalization.Away.invSelf u : T) * iT u = 1 := by rw [mul_comm]; exact IsLocalization.Away.mul_invSelf u
    dsimp only [β]
    rw [de,map_mul,comm u,← mul_assoc (j E.val * _),mul_assoc (j E.val),←map_mul,hi,map_one,mul_one,←map_mul,fe]
  have hh : mapBalancedTensor j I.subtype (g j 1 E) = mapBalancedTensor j I.subtype (g j β D) := by
    rw [mg,mg]
    change g j 1 E.val = g j β D.val
    calc
      _ = g j (1*j E.val) (1:R) := by rw [gb]; simp
      _ = g j (β*j D.val) (1:R) := by rw [one_mul,prod]
      _ = _ := by rw [gb]; simp
  have eqn := flat I R I.subtype Subtype.val_injective hh
  let t (a : P) (n : I) : ZMod 2 := (π a : ℤ) * (n.val.val 0 1 : ZMod 2)
  let det : BalancedTensor j I →+ ZMod 2 := ev j t (by
    intro a b n; simp [t,add_mul]) (by
    intro a n m
    change _ * (((n.val.val 0 1 + m.val.val 0 1 : ℤ) : ZMod 2)) = _
    simp [t,mul_add]) (by
    intro a r n
    obtain ⟨s,hs⟩ := n.property
    have h0 : ((n.val.val 1 1 : ℤ) : ZMod 2) = 0 := by
      change n.val.val 1 1 = s+s at hs
      rw [hs,Int.cast_add,←two_mul]
      rw [show (2:ZMod 2) = 0 by decide,zero_mul]
    change ((π (a*j r) : ℤ) : ZMod 2) * _ = ((π a : ℤ) : ZMod 2) * ((((r.val*n.val.val) 0 1 : ℤ) : ZMod 2))
    simp [Matrix.mul_apply,Fin.sum_univ_two,h0, map_mul,pj,show first r = r.val 0 0 from rfl,mul_assoc])
  have hn := congrArg det eqn
  change ev j t _ _ _ (g j 1 E) = ev j t _ _ _ (g j β D) at hn
  simp [evg,t,E,D,M] at hn
end OMA.Aux249865

open OMA.Aux249865 CategoryTheory CategoryTheory.Limits in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249865.main) := by
  intro h
  let f := RingCat.ofHom iR
  let k := RingCat.ofHom iT
  let P := pushout f k
  let jR := (pushout.inl f k).hom
  let jT := (pushout.inr f k).hom
  have sq : IsPushout (RingCat.ofHom iR) (RingCat.ofHom iT) (RingCat.ofHom jR) (RingCat.ofHom jT) :=
    IsPushout.of_hasPushout f k
  apply bad jR jT sq
  apply h U R T P iR iT jR jT _ injT flatR flatComm sq
  intro a b hab
  exact Prod.ext (congrArg (fun m : R => m.val 0 0) hab) (congrArg (fun m : R => m.val 1 1) hab)
