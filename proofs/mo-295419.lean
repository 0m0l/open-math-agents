import OMAStatements.S_mo_295419
import Mathlib

-- Problem: mo-295419
-- Upstream: https://mathoverflow.net/questions/295419
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_295419
open scoped TensorProduct

namespace OMA.Aux_mo_295419

universe u

theorem retract :
    ∀ (R I X X' : Type u) [Ring R] [AddCommGroup I] [Module R I]
        [AddCommGroup X] [Module R X] [AddCommGroup X'] [Module R X'],
        isDirectSummand R X X' → isExtZero R I X' → isExtZero R I X := by
  intro R I X W _ _ _ _ _ _ _ h hw Y Z _ _ _ _ f g hf hg he α
  obtain ⟨s,r,hr⟩ := h
  have rs (x : X) : r (s x) = x := LinearMap.congr_fun hr x
  let j : Y →ₗ[R] Z × LinearMap.ker r := f.prod 0
  let q := (s.comp g).coprod (LinearMap.ker r).subtype
  have eq (z : Z) (w : LinearMap.ker r) : q (z,w) = s (g z) + w.val := rfl
  have sur : Function.Surjective q := by
    intro w
    obtain ⟨z,hz⟩ := hg (r w)
    exact ⟨(z,⟨w - s (r w), by simp [LinearMap.mem_ker, rs]⟩), by rw [eq,hz]; simp⟩
  have ex : LinearMap.range j = LinearMap.ker q := by
    ext ⟨z,w⟩
    rw [LinearMap.mem_ker, eq]
    constructor
    · rintro ⟨y,h⟩
      rw [← eq, ← h]
      have hy : g (f y) = 0 := LinearMap.mem_ker.mp (he ▸ LinearMap.mem_range_self f y)
      change s (g (f y)) + 0 = 0
      simp [hy]
    · intro hx
      have hz := congrArg r hx
      rw [map_add, rs, show r w.val = 0 from w.property, add_zero, map_zero] at hz
      rw [hz,map_zero,zero_add] at hx
      obtain ⟨y,rfl⟩ := LinearMap.mem_range.mp (he.symm ▸ LinearMap.mem_ker.mpr hz)
      exact ⟨y,Prod.ext rfl (Subtype.ext hx.symm)⟩
  obtain ⟨b,hb⟩ := hw _ _ j q (fun _ _ h' => hf (congrArg Prod.fst h')) sur ex α
  exact ⟨b.comp (LinearMap.inl R Z _),hb⟩

theorem extensions :
    ∀ (R I X₁ X₂ X₃ : Type u) [Ring R] [AddCommGroup I] [Module R I]
        [AddCommGroup X₁] [Module R X₁] [AddCommGroup X₂] [Module R X₂]
        [AddCommGroup X₃] [Module R X₃]
        (i : X₁ →ₗ[R] X₂) (p : X₂ →ₗ[R] X₃),
        Function.Injective i → Function.Surjective p → LinearMap.range i = LinearMap.ker p →
        isExtZero R I X₁ → isExtZero R I X₃ → isExtZero R I X₂ := by
  intro R I U V W _ _ _ _ _ _ _ _ _ i p hi hp e hu hw Y Z _ _ _ _ f g hf hg he α
  let K := LinearMap.ker (p.comp g)
  let j := f.codRestrict K (by
    intro y
    have hy : g (f y) = 0 := LinearMap.mem_ker.mp (he ▸ LinearMap.mem_range_self f y)
    change p (g (f y)) = 0
    rw [hy,map_zero])
  let l := LinearEquiv.ofInjective i hi
  let q := (g.comp K.subtype).codRestrict (LinearMap.range i) (fun z => by
    rw [e]; exact z.property)
  have sur : Function.Surjective q := by
    intro v
    obtain ⟨z,hz⟩ := hg v.val
    refine ⟨⟨z,?_⟩,Subtype.ext hz⟩
    change p (g z) = 0
    rw [hz]
    exact LinearMap.mem_ker.mp (e ▸ v.property)
  have ex : LinearMap.range j = LinearMap.ker (l.symm.toLinearMap.comp q) := by
    ext z
    rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearEquiv.coe_coe,
      EmbeddingLike.map_eq_zero_iff, ← Subtype.val_inj]
    change z ∈ LinearMap.range j ↔ g z.val = 0
    rw [← LinearMap.mem_ker, ← he]
    exact ⟨fun ⟨y,h⟩ => ⟨y,congrArg Subtype.val h⟩,fun ⟨y,h⟩ => ⟨y,Subtype.ext h⟩⟩
  obtain ⟨b,hb⟩ := hu _ _ j _ (fun _ _ h => hf (congrArg Subtype.val h))
    (l.symm.surjective.comp sur) ex α
  obtain ⟨c,hc⟩ := hw _ _ K.subtype (p.comp g) K.subtype_injective (hp.comp hg)
    K.range_subtype b
  exact ⟨c, by rw [← hb, ← hc]; rfl⟩

theorem filtration :
    ∀ (R I X : Type u) [Ring R] [AddCommGroup I] [Module R I]
        [AddCommGroup X] [Module R X] (m : ℕ) (F : Fin (m + 1) → Submodule R X),
        F 0 = ⊥ → F ⟨m, Nat.lt_succ_self m⟩ = ⊤ → Monotone F →
        (∀ r : Fin m,
          isExtZero R I
            (F r.succ ⧸ (F r.castSucc).comap (F r.succ).subtype)) →
        isExtZero R I X := by
  intro R I X _ _ _ _ _ m F h0 ht mono fac
  have all (r : Fin (m+1)) : isExtZero R I (F r) := by
    induction r using Fin.induction with
    | zero =>
      rw [h0]
      intro Y Z _ _ _ _ f g hf _ he α
      have sur : Function.Surjective f := fun z => LinearMap.mem_range.mp
        (he.symm ▸ LinearMap.mem_ker.mpr (Subsingleton.elim (g z) 0))
      let l := LinearEquiv.ofBijective f ⟨hf,sur⟩
      exact ⟨α.comp l.symm.toLinearMap, LinearMap.ext fun y => congrArg α (l.symm_apply_apply y)⟩
    | succ r ih =>
      let i := Submodule.inclusion (mono (Fin.castSucc_le_succ r))
      let P := (F r.castSucc).comap (F r.succ).subtype
      apply extensions R I _ _ _ i P.mkQ (Submodule.inclusion_injective _) P.mkQ_surjective _ ih (fac r)
      rw [Submodule.ker_mkQ]
      ext z
      exact ⟨fun ⟨x,h⟩ => h ▸ x.property, fun h => ⟨⟨z.val,h⟩,Subtype.ext rfl⟩⟩
  have h := all ⟨m,Nat.lt_succ_self m⟩
  rw [ht] at h
  let l : (⊤ : Submodule R X) ≃ₗ[R] X := Submodule.topEquiv
  exact retract R I X _ ⟨l.symm.toLinearMap,l.toLinearMap,LinearMap.ext l.apply_symm_apply⟩ h

theorem correct {A M H : Type u} [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup H] [Module A H] (inj : isInjectiveMod A H)
    (D : A → M → H)
    (dadd : ∀ a b m, D (a+b) m = D a m + D b m)
    (madd : ∀ a m n, D a (m+n) = D a m + D a n)
    (done' : ∀ m, D 1 m = 0)
    (dmul : ∀ a b m, D (a*b) m = D a (b • m) + a • D b m) :
    ∃ c : M →+ H, ∀ a m, c (a • m) + D a m = a • c m := by
  have dz (m) : D 0 m = 0 := by simpa using dadd 0 0 m
  have mz (a) : D a 0 = 0 := by simpa using madd a 0 0
  let act (a : A) (x : M × H) := (a • x.1, D a x.1 + a • x.2)
  let mod : Module A (M × H) := {
    smul := act
    one_smul := by intro x; change act 1 x = x; simp [act,done']
    mul_smul := by
      intro a b x
      change act (a*b) x = act a (act b x)
      simp [act,dmul,mul_smul,smul_add,add_assoc]
    smul_add := by
      intro a x y
      change act a (x+y) = act a x + act a y
      apply Prod.ext <;> simp [act,madd,smul_add]
      abel
    smul_zero := by intro a; change act a 0 = 0; simp [act,mz]
    add_smul := by
      intro a b x
      change act (a+b) x = act a x + act b x
      apply Prod.ext <;> simp [act,dadd,add_smul]
      abel
    zero_smul := by intro x; change act 0 x = 0; simp [act,dz] }
  let j : H →ₗ[A] M × H := {
    toFun := fun h => (0,h)
    map_add' := by simp
    map_smul' := by
      intro a h
      change (0,a • h) = (a • (0 : M), D a 0 + a • h)
      simp [mz] }
  obtain ⟨b,hb⟩ := inj _ _ j (fun _ _ h => congrArg Prod.snd h) LinearMap.id
  refine ⟨AddMonoidHom.mk' (fun m => b (m,0)) (by
    intro x y
    rw [← map_add]; simp), ?_⟩
  intro a m
  change b (a • m,0) + D a m = a • b (m,0)
  have he : b (0,D a m) = D a m := LinearMap.congr_fun hb _
  rw [← b.map_smul, ← he, ← map_add]
  change _ = b (a • m,D a m + a • (0 : H))
  simp

theorem correction {k A B M N Z I : Type u} [Field k] [Ring A] [Ring B]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module B N]
    [AddCommGroup Z] [Module A Z] [Module B Z] [SMulCommClass A B Z]
    [AddCommGroup I] [Module A I] [Module B I] [SMulCommClass B A I]
    (inj : isInjectiveMod A (N →ₗ[B] I))
    (g : Z →+ M ⊗[k] N) (hg : Function.Surjective g)
    (ga : ∀ a : A, ∀ z m n, g z = m ⊗ₜ[k] n → g (a • z) = (a • m) ⊗ₜ[k] n)
    (gb : ∀ b : B, ∀ z m n, g z = m ⊗ₜ[k] n → g (b • z) = m ⊗ₜ[k] (b • n))
    (t : Z →ₗ[B] I) (ht : ∀ a : A, ∀ z, g z = 0 → t (a • z) = a • t z) :
    ∃ c : M →+ (N →ₗ[B] I), ∀ (a : A) z m n, g z = m ⊗ₜ[k] n →
      t (a • z) + c (a • m) n = a • (t z + c m n) := by
  choose s hs using (show ∀ x, ∃ z, g z = x from hg)
  let d (a : A) (x : M ⊗[k] N) := t (a • s x) - a • t (s x)
  have liftD (a : A) (z : Z) : d a (g z) = t (a • z) - a • t z := by
    have h := ht a (s (g z) - z) (by rw [map_sub,hs,sub_self])
    rw [smul_sub,map_sub,map_sub,smul_sub] at h
    unfold d
    linear_combination (norm := abel) h
  have addD (a : A) (x y) : d a (x+y) = d a x + d a y := by
    obtain ⟨z,rfl⟩ := hg x
    obtain ⟨w,rfl⟩ := hg y
    rw [← map_add,liftD,liftD,liftD,smul_add,map_add,map_add,smul_add]
    abel
  let D (a : A) (m : M) : N →ₗ[B] I := {
    toFun := fun n => d a (m ⊗ₜ[k] n)
    map_add' := by intro n n'; rw [TensorProduct.tmul_add,addD]
    map_smul' := by
      intro b n
      obtain ⟨z,hz⟩ := hg (m ⊗ₜ[k] n)
      change d a (m ⊗ₜ[k] (b • n)) = b • d a (m ⊗ₜ[k] n)
      rw [← gb b z m n hz,← hz,liftD,liftD,smul_comm a b,t.map_smul b,t.map_smul b,
        ← smul_comm b a,smul_sub] }
  have evalD (a : A) z m n (h : g z = m ⊗ₜ[k] n) :
      D a m n = t (a • z) - a • t z := by
    change d a (m ⊗ₜ[k] n) = _
    rw [← h,liftD]
  have da (a b : A) m : D (a+b) m = D a m + D b m := by
    ext n
    obtain ⟨z,hz⟩ := hg (m ⊗ₜ[k] n)
    rw [LinearMap.add_apply,evalD _ _ _ _ hz,evalD a _ _ _ hz,evalD b _ _ _ hz,
      add_smul,map_add,add_smul]
    abel
  have ma (a : A) m m' : D a (m+m') = D a m + D a m' := by
    ext n
    change d a ((m+m') ⊗ₜ[k] n) = d a (m ⊗ₜ[k] n) + d a (m' ⊗ₜ[k] n)
    rw [TensorProduct.add_tmul,addD]
  have one (m) : D 1 m = 0 := by
    ext n
    simp [D,d]
  have mul (a b : A) m : D (a*b) m = D a (b • m) + a • D b m := by
    ext n
    obtain ⟨z,hz⟩ := hg (m ⊗ₜ[k] n)
    rw [LinearMap.add_apply,LinearMap.smul_apply,evalD _ _ _ _ hz,
      evalD a _ _ _ (ga b z m n hz),evalD b _ _ _ hz,mul_smul,mul_smul,smul_sub]
    abel
  obtain ⟨c,hc⟩ := correct inj D da ma one mul
  refine ⟨c,fun a z m n hz => ?_⟩
  have h := LinearMap.congr_fun (hc a m) n
  rw [LinearMap.add_apply,LinearMap.smul_apply,evalD a _ _ _ hz] at h
  rw [smul_add,← h]
  abel

theorem onPure {k M N Z I : Type u} [Field k]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [AddCommGroup Z] [AddCommGroup I]
    (g : Z →+ M ⊗[k] N) (hg : Function.Surjective g)
    (f h : Z →+ I) (e : ∀ z m n, g z = m ⊗ₜ[k] n → f z = h z) :
    ∀ z, f z = h z := by
  suffices ∀ x, ∀ z, g z = x → f z = h z from fun z => this _ z rfl
  intro x
  induction x using TensorProduct.induction_on with
  | zero => exact fun z hz => e z 0 0 (by simpa using hz)
  | tmul m n => exact fun z hz => e z m n hz
  | add x y ih jh =>
    intro z hz
    obtain ⟨w,hw⟩ := hg y
    have H := ih (z-w) (by rw [map_sub,hz,hw,add_sub_cancel_right])
    rwa [map_sub,map_sub,jh w hw,sub_left_inj] at H

theorem adjust {k A B M N Z I : Type u} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module A M] [Module B N] [IsScalarTower k A M] [IsScalarTower k B N]
    [AddCommGroup Z] [Module A Z] [Module B Z] [SMulCommClass A B Z]
    [AddCommGroup I] [Module A I] [Module B I] [SMulCommClass B A I]
    (inj : isInjectiveMod A (N →ₗ[B] I))
    (g : Z →+ M ⊗[k] N) (hg : Function.Surjective g)
    (ga : ∀ a : A, ∀ z m n, g z = m ⊗ₜ[k] n → g (a • z) = (a • m) ⊗ₜ[k] n)
    (gb : ∀ b : B, ∀ z m n, g z = m ⊗ₜ[k] n → g (b • z) = m ⊗ₜ[k] (b • n))
    (t : Z →ₗ[B] I) (ht : ∀ a : A, ∀ z, g z = 0 → t (a • z) = a • t z)
    (ez : ∀ r : k, ∀ z : Z, algebraMap k A r • z = algebraMap k B r • z)
    (ei : ∀ r : k, ∀ i : I, algebraMap k A r • i = algebraMap k B r • i) :
    ∃ v : Z →+ I, (∀ a : A, ∀ z, v (a • z) = a • v z) ∧
      (∀ b : B, ∀ z, v (b • z) = b • v z) ∧ ∀ z, g z = 0 → v z = t z := by
  obtain ⟨c,hc⟩ := correction inj g hg ga gb t ht
  let mod : Module k I := Module.compHom I (algebraMap k B)
  let C : M →ₗ[k] N →ₗ[k] I := {
    toFun := fun m => {
      toFun := c m
      map_add' := map_add _
      map_smul' := by
        intro r n
        rw [← IsScalarTower.algebraMap_smul B r n,(c m).map_smul]
        rfl }
    map_add' := by intro m m'; ext n; simp
    map_smul' := by
      intro r m
      ext n
      change c (r • m) n = algebraMap k B r • c m n
      obtain ⟨z,hz⟩ := hg (m ⊗ₜ[k] n)
      have h := hc (algebraMap k A r) z m n hz
      rwa [ez,t.map_smul,IsScalarTower.algebraMap_smul A r m,ei,smul_add,add_right_inj] at h }
  let L := TensorProduct.lift C
  have pureL (m : M) (n : N) : L (m ⊗ₜ[k] n) = c m n := TensorProduct.lift.tmul m n
  let v := t.toAddMonoidHom + L.toAddMonoidHom.comp g
  have ev (z : Z) : v z = t z + L (g z) := rfl
  refine ⟨v,?_,?_,fun z hz => by rw [ev,hz,map_zero,add_zero]⟩
  · intro a
    apply onPure g hg (v.comp (DistribSMul.toAddMonoidHom Z a))
      ((DistribSMul.toAddMonoidHom I a).comp v)
    intro z m n hz
    change v (a • z) = a • v z
    rw [ev,ev,ga a z m n hz,hz,pureL,pureL]
    exact hc a z m n hz
  · intro b
    apply onPure g hg (v.comp (DistribSMul.toAddMonoidHom Z b))
      ((DistribSMul.toAddMonoidHom I b).comp v)
    intro z m n hz
    change v (b • z) = b • v z
    rw [ev,ev,gb b z m n hz,hz,pureL,pureL,t.map_smul,(c m).map_smul,smul_add]

theorem tensor :
    ∀ (k A B : Type u) [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
        (I : Type u) [AddCommGroup I] [Module (A ⊗[k] B) I]
        (M N : Type u) [AddCommGroup M] [AddCommGroup N]
        [Module A M] [Module k M] [IsScalarTower k A M]
        [Module B N] [Module k N] [IsScalarTower k B N]
        [Module (A ⊗[k] B) (M ⊗[k] N)],
      (∀ (a : A) (b : B) (m : M) (n : N), (a ⊗ₜ[k] b) • (m ⊗ₜ[k] n) = (a • m) ⊗ₜ[k] (b • n)) →
      letI : Module B I :=
        Module.compHom I (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom
      isInjectiveMod B I →
      isHomAInjective k A B I N →
      isExtZero (A ⊗[k] B) I (M ⊗[k] N) := by
  intro k A B _ _ _ _ _ I _ _ M N _ _ _ _ _ _ _ _ _ act hi hh Y Z _ _ _ _ f g hf hg he α
  let l := Algebra.TensorProduct.includeLeft (S := k) (R := k) (A := A) (B := B)
  let r := Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)
  have lr (a : A) (b : B) : l a * r b = a ⊗ₜ[k] b := by
    change (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  have comm (a : A) (b : B) : l a * r b = r b * l a := by
    rw [lr]
    change _ = ((1 : A) ⊗ₜ[k] b) * (a ⊗ₜ[k] (1 : B))
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  have scal (x : k) : l (algebraMap k A x) = r (algebraMap k B x) :=
    (l.commutes x).trans (r.commutes x).symm
  let az := Module.compHom Z l.toRingHom
  let bz := Module.compHom Z r.toRingHom
  let ai := Module.compHom I l.toRingHom
  let bi := Module.compHom I r.toRingHom
  let by' := Module.compHom Y r.toRingHom
  let cz : SMulCommClass A B Z := ⟨fun a b z => by
    change l a • r b • z = r b • l a • z
    rw [← mul_smul,comm,mul_smul]⟩
  let ci : SMulCommClass B A I := ⟨fun b a i => by
    change r b • l a • i = l a • r b • i
    rw [← mul_smul,← comm,mul_smul]⟩
  let F : Y →ₗ[B] Z := { f.toAddMonoidHom with map_smul' := fun b y => f.map_smul (r b) y }
  let P : Y →ₗ[B] I := { α.toAddMonoidHom with map_smul' := fun b y => α.map_smul (r b) y }
  obtain ⟨t,ht⟩ := hi _ _ F hf P
  have tf (y : Y) : t (f y) = α y := LinearMap.congr_fun ht y
  have inj : isInjectiveMod A (N →ₗ[B] I) := by
    intro U V _ _ _ _ j hj w
    obtain ⟨b,hb,hbj⟩ := hh _ _ j hj w.toAddMonoidHom
      (fun a m n => LinearMap.congr_fun (w.map_smul a m) n)
    exact ⟨{ b with map_smul' := fun a m => LinearMap.ext (hb a m) },LinearMap.ext hbj⟩
  have ga (a : A) z m n (h : g z = m ⊗ₜ[k] n) : g (a • z) = (a • m) ⊗ₜ[k] n := by
    change g ((a ⊗ₜ[k] (1 : B)) • z) = _
    rw [g.map_smul,h,act,one_smul]
  have gb (b : B) z m n (h : g z = m ⊗ₜ[k] n) : g (b • z) = m ⊗ₜ[k] (b • n) := by
    change g (((1 : A) ⊗ₜ[k] b) • z) = _
    rw [g.map_smul,h,act,one_smul]
  have kt (a : A) z (h : g z = 0) : t (a • z) = a • t z := by
    obtain ⟨y,rfl⟩ := LinearMap.mem_range.mp (he.symm ▸ LinearMap.mem_ker.mpr h)
    change t (l a • f y) = l a • t (f y)
    rw [← f.map_smul,tf,tf,α.map_smul]
  obtain ⟨v,va,vb,vk⟩ := adjust inj g.toAddMonoidHom hg ga gb t kt
    (fun x z => congrArg (fun c : A ⊗[k] B => c • z) (scal x))
    (fun x i => congrArg (fun c : A ⊗[k] B => c • i) (scal x))
  have lin (c : A ⊗[k] B) (z : Z) : v (c • z) = c • v z := by
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [add_smul,map_add,hx,hy,add_smul]
    | tmul a b =>
      rw [← lr,mul_smul,mul_smul]
      change v (a • b • z) = a • b • v z
      rw [va,vb]
  refine ⟨{ v with map_smul' := lin },LinearMap.ext fun y => ?_⟩
  exact (vk (f y) (LinearMap.mem_ker.mp (he ▸ LinearMap.mem_range_self f y))).trans (tf y)

end OMA.Aux_mo_295419

open OMA.Aux_mo_295419

theorem OMA.solution : type_of% @OMA.S_mo_295419.main := by
  refine ⟨tensor,⟨retract,extensions,filtration⟩,?_⟩
  intro k A B _ _ _ _ _ I X _ _ _ _ m F hi hh h0 ht mono fac
  apply filtration _ _ _ m F h0 ht mono
  intro r
  obtain ⟨M,N,_,_,_,_,_,_,_,_,_,act,hs⟩ := fac r
  exact retract _ _ _ _ hs (tensor k A B I M N act hi (hh N))
