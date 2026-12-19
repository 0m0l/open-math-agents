import OMAStatements.S_mo_130337
import Mathlib

-- Problem: mo-130337
-- Upstream: https://mathoverflow.net/questions/130337
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped TensorProduct


namespace OMA.Aux_mo_130337
open OMA.S_mo_130337 TensorProduct
noncomputable section
variable {R M V N W : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N]
  [AddCommGroup W] [Module R W]
lemma indE {P : ExteriorAlgebra R M → Prop} (one : P 1)
    (add : ∀ a b, P a → P b → P (a+b)) (smul : ∀ (r : R) a, P a → P (r • a))
    (step : ∀ m a, P a → P (ExteriorAlgebra.ι R m * a)) (x) : P x := by
  suffices ∀ y, P y → P (x*y) by simpa using this 1 one
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => intro y hy; rw [← Algebra.smul_def]; exact smul r y hy
  | ι m => exact step m
  | add a b ha hb => intro y hy; rw [add_mul]; exact add _ _ (ha y hy) (hb y hy)
  | mul a b ha hb => intro y hy; rw [mul_assoc]; exact ha _ (hb y hy)

lemma indS {P : SymmetricAlgebra R M → Prop} (one : P 1)
    (add : ∀ a b, P a → P b → P (a+b)) (smul : ∀ (r : R) a, P a → P (r • a))
    (step : ∀ m a, P a → P (SymmetricAlgebra.ι R M m * a)) (x) : P x := by
  suffices ∀ y, P y → P (x*y) by simpa using this 1 one
  induction x using SymmetricAlgebra.induction with
  | algebraMap r => intro y hy; rw [← Algebra.smul_def]; exact smul r y hy
  | ι m => exact step m
  | add a b ha hb => intro y hy; rw [add_mul]; exact add _ _ (ha y hy) (hb y hy)
  | mul a b ha hb => intro y hy; rw [mul_assoc]; exact ha _ (hb y hy)

variable (φ : M →ₗ[R] R) (δ : V →ₗ[R] M)
lemma second (x : ExteriorAlgebra R M) : (koszulAction φ x (0,1)).2 = x := by
  induction x using indE with
  | one => simp
  | add a b ha hb => simp [ha,hb]
  | smul r a ha => simp [ha]
  | step m a ha =>
    rw [map_mul, Module.End.mul_apply]
    unfold koszulAction at *
    rw [ExteriorAlgebra.lift_ι_apply]
    change ExteriorAlgebra.ι R m * _ = _
    rw [ha]

lemma de (m : M) (x : ExteriorAlgebra R M) :
    koszulDiff φ (ExteriorAlgebra.ι R m * x) =
      -(ExteriorAlgebra.ι R m * koszulDiff φ x) + φ m • x := by
  have h := second φ x
  simp only [koszulDiff, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Module.End.mul_apply]
  unfold koszulAction at *
  rw [ExteriorAlgebra.lift_ι_apply]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, h]

lemma d1 : koszulDiff φ 1 = 0 := by simp [koszulDiff]

lemma pe (m : M) : parityAut R M (ExteriorAlgebra.ι R m) = -ExteriorAlgebra.ι R m := by
  simp [parityAut]

lemma dle (a b : ExteriorAlgebra R M) : koszulDiff φ (a*b) =
    koszulDiff φ a * b + parityAut R M a * koszulDiff φ b := by
  induction a using indE with
  | one => simp [d1]
  | add a c ha hc => simp only [add_mul,map_add,ha,hc]; abel
  | smul r a ha => simp only [smul_mul_assoc,map_smul,ha,smul_add]
  | step m a ha =>
    rw [mul_assoc,de,ha,de,map_mul,pe,add_mul,neg_mul,smul_mul_assoc,
      neg_mul,neg_mul,mul_assoc,mul_assoc,mul_add]
    abel


abbrev X (V : Type) [AddCommGroup V] [Module R V] (m : M) : KTAlg R M V :=
  (1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R m
abbrev Y (M : Type) [AddCommGroup M] [Module R M] (v : V) : KTAlg R M V :=
  SymmetricAlgebra.ι R V v ⊗ₜ[R] (1 : ExteriorAlgebra R M)

def T : SymmetricAlgebra R V →ₐ[R] TrivSqZeroExt (SymmetricAlgebra R V) (KTAlg R M V) :=
  let toTSZ : V →ₗ[R] TrivSqZeroExt (SymmetricAlgebra R V) (KTAlg R M V) :=
    { toFun := fun v =>
        TrivSqZeroExt.inl (SymmetricAlgebra.ι R V v) +
        TrivSqZeroExt.inr ((1 : SymmetricAlgebra R V) ⊗ₜ[R] ExteriorAlgebra.ι R (δ v))
      map_add' := fun v₁ v₂ => by
        rw [map_add, map_add, map_add, TensorProduct.tmul_add,
          TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add, add_add_add_comm]
      map_smul' := fun r v => by
        simp [map_smul, TensorProduct.tmul_smul, smul_add] }
  SymmetricAlgebra.lift toTSZ

lemma tf (s : SymmetricAlgebra R V) : (T δ s).fst = s := by
  induction s using indS with
  | one => simp
  | add a b ha hb => simp [ha,hb]
  | smul r a ha => simp [ha]
  | step v a ha => rw [map_mul, TrivSqZeroExt.fst_mul,ha]; simp [T]

lemma ts (v : V) (s : SymmetricAlgebra R V) :
    tateDer δ (SymmetricAlgebra.ι R V v * s) =
      SymmetricAlgebra.ι R V v • tateDer δ s + s • X V (R:=R) (δ v) := by
  change (T δ (_ * s)).snd = _ • (T δ s).snd + _
  rw [map_mul, TrivSqZeroExt.snd_mul,tf δ s,op_smul_eq_smul]
  simp [T,X]

lemma t1 : tateDer δ 1 = 0 := by
  change (T δ 1).snd = 0
  simp

lemma anti (m : M) (s : SymmetricAlgebra R V) :
    tateDer δ s * X V (R:=R) m + X V (R:=R) m * tateDer δ s = 0 := by
  induction s using indS with
  | one => simp [t1]
  | add a b ha hb => rw [map_add,add_mul,mul_add,add_add_add_comm,ha,hb,add_zero]
  | smul r a ha => rw [map_smul,smul_mul_assoc,mul_smul_comm,← smul_add,ha,smul_zero]
  | step v a ha =>
    rw [ts,add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
      add_add_add_comm,← smul_add,ha,smul_zero,zero_add,← smul_add]
    simp [X,Algebra.TensorProduct.tmul_mul_tmul,← tmul_add]

lemma dt (s : SymmetricAlgebra R V) (x : ExteriorAlgebra R M) :
    ktDiff φ δ (s ⊗ₜ[R] x) = s ⊗ₜ[R] koszulDiff φ x +
      tateDer δ s * ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x) := by
  unfold ktDiff
  rw [lift.tmul]
  rfl

lemma nm (a b : KTAlg R M V) : (-a)*b = -(a*b) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← add_mul,neg_add_cancel,zero_mul]

lemma dx (m : M) (a : KTAlg R M V) :
    ktDiff φ δ (X V (R:=R) m * a) = -(X V (R:=R) m * ktDiff φ δ a) + φ m • a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add,neg_add,smul_add,add_add_add_comm]
  | tmul s x =>
    have h := eq_neg_of_add_eq_zero_left (anti δ m s)
    unfold X at *
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,dt,dt,de,tmul_add,tmul_neg,tmul_smul,
      mul_add, Algebra.TensorProduct.tmul_mul_tmul,one_mul,← mul_assoc _ (tateDer δ s),
      neg_add,add_right_comm]
    congr 1
    rw [add_right_inj]
    have hh := congrArg (fun z : KTAlg R M V => z * ((1 : SymmetricAlgebra R V) ⊗ₜ[R] x)) h
    simpa only [nm,mul_assoc,Algebra.TensorProduct.tmul_mul_tmul,one_mul] using hh


lemma leftS (s : SymmetricAlgebra R V) (a : KTAlg R M V) :
    (s ⊗ₜ[R] (1 : ExteriorAlgebra R M)) * a = s • a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [mul_add,ha,hb,smul_add]
  | tmul t x => rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,smul_tmul']; rfl

lemma dy (v : V) (a : KTAlg R M V) :
    ktDiff φ δ (Y M (R:=R) v * a) = X V (R:=R) (δ v) * a + Y M (R:=R) v * ktDiff φ δ a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add,mul_add,add_add_add_comm]
  | tmul s x =>
    unfold Y
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,dt,dt,ts,add_mul,smul_mul_assoc,
      smul_mul_assoc,leftS,smul_add,smul_tmul',← leftS s]
    simp only [X,Algebra.TensorProduct.tmul_mul_tmul,one_mul,mul_one,smul_eq_mul]
    abel

lemma indK {P : KTAlg R M V → Prop} (one : P 1)
    (add : ∀ a b, P a → P b → P (a+b)) (smul : ∀ (r : R) a, P a → P (r • a))
    (xstep : ∀ m a, P a → P (X V (R:=R) m * a))
    (ystep : ∀ v a, P a → P (Y M (R:=R) v * a)) (z) : P z := by
  induction z using TensorProduct.induction_on with
  | zero => simpa using smul 0 1 one
  | add a b ha hb => exact add _ _ ha hb
  | tmul s x =>
    induction s using indS with
    | add a b ha hb => rw [add_tmul]; exact add _ _ ha hb
    | smul r a ha => rw [← smul_tmul']; exact smul _ _ ha
    | step v a ha => simpa only [Y,Algebra.TensorProduct.tmul_mul_tmul,one_mul] using ystep v _ ha
    | one =>
      induction x using indE with
      | one => exact one
      | add a b ha hb => rw [tmul_add]; exact add _ _ ha hb
      | smul r a ha => rw [tmul_smul]; exact smul _ _ ha
      | step m a ha => simpa only [X,Algebra.TensorProduct.tmul_mul_tmul,one_mul] using xstep m _ ha

lemma k1 : ktDiff φ δ 1 = 0 := by
  rw [Algebra.TensorProduct.one_def,dt,d1,t1,tmul_zero,zero_mul,add_zero]

lemma px (m : M) (a : KTAlg R M V) :
    ktParity R M V (X V (R:=R) m * a) = -(X V (R:=R) m * ktParity R M V a) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add,neg_add]
  | tmul s x => simp [ktParity,X,Algebra.TensorProduct.tmul_mul_tmul,pe,tmul_neg]

lemma py (v : V) (a : KTAlg R M V) :
    ktParity R M V (Y M (R:=R) v * a) = Y M (R:=R) v * ktParity R M V a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add]
  | tmul s x => simp [ktParity,Y,Algebra.TensorProduct.tmul_mul_tmul]


lemma dlk (a b : KTAlg R M V) : ktDiff φ δ (a*b) =
    ktDiff φ δ a * b + ktParity R M V a * ktDiff φ δ b := by
  induction a using indK with
  | one =>
    have h : ktParity R M V 1 = 1 := by simp [ktParity,Algebra.TensorProduct.one_def]
    simp [h,k1]
  | add a c ha hc => simp only [add_mul,map_add,ha,hc]; abel
  | smul r a ha => simp only [smul_mul_assoc,map_smul,ha,smul_add]
  | xstep m a ha =>
    rw [mul_assoc,dx,ha,dx,px,add_mul,nm,smul_mul_assoc,nm,mul_assoc,mul_assoc,mul_add]
    abel
  | ystep v a ha => rw [mul_assoc,dy,ha,dy,py,add_mul,mul_assoc,mul_assoc,mul_assoc,mul_add,add_assoc]

lemma sqk (h : φ.comp δ = 0) (a : KTAlg R M V) : ktDiff φ δ (ktDiff φ δ a) = 0 := by
  induction a using indK with
  | one => simp [k1]
  | add a b ha hb => simp [ha,hb]
  | smul r a ha => simp [ha]
  | xstep m a ha => rw [dx,map_add,map_neg,dx,ha,mul_zero,neg_zero,zero_add,map_smul,neg_add_cancel]
  | ystep v a ha =>
    have hv : φ (δ v) = 0 := DFunLike.congr_fun h v
    rw [dy,map_add,dx,dy,hv,zero_smul,add_zero,ha,mul_zero,add_zero,neg_add_cancel]


variable (f : M →ₗ[R] N) (g : V →ₗ[R] W)
abbrev F := TensorProduct.map (symMap g).toLinearMap (extMap f).toLinearMap

lemma fx (m : M) (a : KTAlg R M V) :
    F f g (X V (R:=R) m * a) = X W (R:=R) (f m) * F f g a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add]
  | tmul s x => simp [F,X,Algebra.TensorProduct.tmul_mul_tmul,extMap]

lemma fy (v : V) (a : KTAlg R M V) :
    F f g (Y M (R:=R) v * a) = Y N (R:=R) (g v) * F f g a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add]
  | tmul s x => simp [F,Y,Algebra.TensorProduct.tmul_mul_tmul,symMap]

lemma natural (ψ : N →ₗ[R] R) (ε : W →ₗ[R] N)
    (h : ψ.comp f = φ) (k : f.comp δ = ε.comp g) (a : KTAlg R M V) :
    ktDiff ψ ε (F f g a) = F f g (ktDiff φ δ a) := by
  induction a using indK with
  | one =>
    have u : F f g 1 = 1 := by simp [F,Algebra.TensorProduct.one_def]
    rw [u,k1,k1,map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | smul r a ha => simp only [map_smul,ha]
  | xstep m a ha =>
    have hm : ψ (f m) = φ m := DFunLike.congr_fun h m
    rw [fx,dx,dx,hm,ha,map_add,map_neg,map_smul,fx]
  | ystep v a ha =>
    have hv : f (δ v) = ε (g v) := DFunLike.congr_fun k v
    rw [fy,dy,dy,ha,map_add,fx,fy,hv]


lemma fste [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
    (l : M →ₗ[R] TrivSqZeroExt R M) (h : ∀ m, l m * l m = 0)
    (hl : ∀ m, (l m).fst = 0) (x : ExteriorAlgebra R M) :
    (ExteriorAlgebra.lift R ⟨l,h⟩ x).fst =
      ExteriorAlgebra.lift R (A:=R) ⟨0,fun _ => by simp⟩ x := by
  induction x using indE with
  | one => simp
  | add a b ha hb => simp [ha,hb]
  | smul r a ha => simp [ha]
  | step m a _ => simp [hl]

lemma fsts [Module Rᵐᵒᵖ V] [IsCentralScalar R V]
    (l : V →ₗ[R] TrivSqZeroExt R V)
    (hl : ∀ v, (l v).fst = 0) (s : SymmetricAlgebra R V) :
    (SymmetricAlgebra.lift l s).fst = SymmetricAlgebra.lift (0 : V →ₗ[R] R) s := by
  induction s using indS with
  | one => simp
  | add a b ha hb => simp [ha,hb]
  | smul r a ha => simp [ha]
  | step v a _ => simp [hl]

lemma ax (m : M) (a : KTAlg R M V) :
    ktAug R M V (X V (R:=R) m * a) = 0 ∧
    ktIndecM R M V (X V (R:=R) m * a) = ktAug R M V a • m ∧
    ktIndecV R M V (X V (R:=R) m * a) = 0 := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [mul_add,map_add,ha.1,hb.1,ha.2.1,hb.2.1,ha.2.2,hb.2.2,add_smul,add_zero,and_self]
  | tmul s x =>
    let : Module Rᵐᵒᵖ M :=
      { smul := fun r m => r.unop • m
        one_smul := fun m => one_smul R m
        mul_smul := fun r s m => by
          change (s.unop * r.unop) • m = r.unop • (s.unop • m)
          rw [mul_comm, mul_smul]
        smul_zero := fun r => smul_zero r.unop
        smul_add := fun r x y => smul_add r.unop x y
        add_smul := fun r s m => add_smul r.unop s.unop m
        zero_smul := fun m => zero_smul R m }
    have : IsCentralScalar R M := ⟨fun _ _ => rfl⟩
    simp [X,Algebra.TensorProduct.tmul_mul_tmul,ktAug,ktIndecM,ktIndecV]
    rw [fste _ _ (fun _ => rfl),mul_smul]

lemma ay (v : V) (a : KTAlg R M V) :
    ktAug R M V (Y M (R:=R) v * a) = 0 ∧
    ktIndecM R M V (Y M (R:=R) v * a) = 0 ∧
    ktIndecV R M V (Y M (R:=R) v * a) = ktAug R M V a • v := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [mul_add,map_add,ha.1,hb.1,ha.2.1,hb.2.1,ha.2.2,hb.2.2,add_smul,add_zero,and_self]
  | tmul s x =>
    let : Module Rᵐᵒᵖ V :=
      { smul := fun r v => r.unop • v
        one_smul := fun v => one_smul R v
        mul_smul := fun r s v => by
          change (s.unop * r.unop) • v = r.unop • (s.unop • v)
          rw [mul_comm, mul_smul]
        smul_zero := fun r => smul_zero r.unop
        smul_add := fun r x y => smul_add r.unop x y
        add_smul := fun r s v => add_smul r.unop s.unop v
        zero_smul := fun v => zero_smul R v }
    have : IsCentralScalar R V := ⟨fun _ _ => rfl⟩
    simp [Y,Algebra.TensorProduct.tmul_mul_tmul,ktAug,ktIndecM,ktIndecV]
    rw [fsts _ (fun _ => rfl),mul_comm,mul_smul]


lemma aone : ktAug R M V 1 = 1 := by simp [ktAug,Algebra.TensorProduct.one_def]

lemma prod (a b : KTAlg R M V) (hb : ktAug R M V b = 0) :
    ktAug R M V (a*b) = 0 ∧
    ktIndecM R M V (a*b) = ktAug R M V a • ktIndecM R M V b ∧
    ktIndecV R M V (a*b) = ktAug R M V a • ktIndecV R M V b := by
  induction a using indK with
  | one => simp [aone,hb]
  | add a c ha hc =>
    simp only [add_mul,map_add,ha.1,hc.1,ha.2.1,hc.2.1,ha.2.2,hc.2.2,add_smul,add_zero,and_self]
  | smul r a ha =>
    simp only [smul_mul_assoc,map_smul,ha.1,ha.2.1,ha.2.2,smul_assoc,smul_zero,and_self]
  | xstep m a ha =>
    rw [mul_assoc,(ax m a).1,zero_smul,zero_smul]
    simpa only [ha.1,zero_smul] using ax m (a*b)
  | ystep v a ha =>
    rw [mul_assoc,(ay v a).1,zero_smul,zero_smul]
    simpa only [ha.1,zero_smul] using ay v (a*b)


lemma genY (v : V) : ktDiff φ δ (Y M (R:=R) v) = X V (R:=R) (δ v) := by
  simpa only [k1,mul_zero,add_zero,mul_one] using dy φ δ v 1

end
end OMA.Aux_mo_130337

open OMA.Aux_mo_130337 OMA.S_mo_130337

theorem OMA.solution : type_of% @OMA.S_mo_130337.main := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · intro R M _ _ _ φ a b m
    refine ⟨?_,dle φ a b,?_⟩
    · simpa only [d1,mul_zero,neg_zero,zero_add,mul_one,Algebra.smul_def] using de φ m 1
    · induction a using indE with
      | one => simp [d1]
      | add a c ha hc => simp [ha,hc]
      | smul r a ha => simp [ha]
      | step n a ha => rw [de,map_add,map_neg,de,ha,mul_zero,neg_zero,zero_add,map_smul,neg_add_cancel]
  · intro R M N _ _ _ _ _ φ ψ f h a
    induction a using indE with
    | one => simp [d1]
    | add a b ha hb => simp only [map_add,ha,hb]
    | smul r a ha => simp only [map_smul,ha]
    | step m a ha =>
      have hm : ψ (f m) = φ m := DFunLike.congr_fun h m
      have e : extMap f (ExteriorAlgebra.ι R m) = ExteriorAlgebra.ι R (f m) := by simp [extMap]
      rw [map_mul,e,de,ha,hm,de,map_add,map_neg,map_mul,e,map_smul]
  · intro R M V _ _ _ _ _ φ δ h
    refine ⟨?_,genY φ δ,dlk φ δ,sqk φ δ h⟩
    intro m
    simpa only [k1,mul_zero,neg_zero,zero_add,mul_one,Algebra.algebraMap_eq_smul_one] using dx φ δ m 1
  · intro R M N V W _ _ _ _ _ _ _ _ _ φ ψ δ ε f g h k
    exact natural φ δ f g ψ ε h k
  · intro R M _ _ _ φ m hm
    let v : LinearMap.ker φ := ⟨m,hm⟩
    exact ⟨_,genY φ (LinearMap.ker φ).subtype v⟩
  · intro R M V _ _ _ _ _ m v a b
    have hx := ax m (1 : KTAlg R M V)
    have hy := ay v (1 : KTAlg R M V)
    rw [mul_one,aone,one_smul] at hx hy
    refine ⟨aone,hx.1,hy.1,hx.2.1,hy.2.1,hx.2.2,hy.2.2,?_⟩
    intro ha hb
    simpa only [ha,zero_smul] using (prod a b hb).2

