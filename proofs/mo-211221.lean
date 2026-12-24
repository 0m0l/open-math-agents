import OMAStatements.S_mo_211221
import Mathlib

-- Problem: mo-211221
-- Upstream: https://mathoverflow.net/questions/211221
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_211221
open OMA.S_mo_211221 Module
noncomputable section
variable {F : FieldData} {n k r d : ℕ}

local instance fld (F : FieldData) : Field F.Carrier :=
  letI : Add F.Carrier := ⟨F.add⟩
  letI : Mul F.Carrier := ⟨F.mul⟩
  letI : Neg F.Carrier := ⟨F.neg⟩
  letI : Zero F.Carrier := ⟨F.zero⟩
  letI : One F.Carrier := ⟨F.one⟩
  letI := F.decEq
  letI : Inv F.Carrier := ⟨fun x => if h : x ≠ F.zero then F.inv x h else F.zero⟩
  Field.ofMinimalAxioms _ F.add_assoc F.zero_add
    (fun x => (F.add_comm _ _).trans (F.add_neg x)) F.mul_assoc F.mul_comm F.one_mul
    (fun x h => by
      change F.mul x (if h : x ≠ F.zero then F.inv x h else F.zero) = F.one
      rw [dif_pos (show x ≠ F.zero from h), F.mul_inv])
    (by change (if h : F.zero ≠ F.zero then F.inv F.zero h else F.zero) = F.zero
        rw [dif_neg (not_not.mpr rfl)]) F.mul_add ⟨_, _, F.one_ne_zero⟩

def sub (W : OMA.S_mo_211221.Subspace F n) : Submodule F.Carrier (Vec F n) where
  carrier := {x | W.mem x}
  zero_mem' := W.zero_mem
  add_mem' := W.add_mem _ _
  smul_mem' c x := W.smul_mem c x

lemma fs (x : Vec F n) : finSum F x = ∑ i, x i := by
  induction n with
  | zero => rw [finSum, Finset.univ_eq_empty, Finset.sum_empty]; rfl
  | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl

lemma lc (B : Fin k → Vec F n) (c : Vec F k) :
    linComb F B c = ∑ i, c i • B i := by
  funext j
  rw [linComb, fs, Finset.sum_apply]
  rfl

lemma dim (W : OMA.S_mo_211221.Subspace F n) :
    HasDim F W k ↔ finrank F.Carrier (sub W) = k := by
  constructor
  · rintro ⟨B,hB,hi,hs⟩
    let f : Vec F k →ₗ[F.Carrier] sub W :=
      { toFun := fun c => ⟨∑ i, c i • B i, (sub W).sum_mem fun i _ =>
          (sub W).smul_mem _ (hB i)⟩
        map_add' := by intros; apply Subtype.ext; simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := by intros; apply Subtype.ext; simp [Finset.smul_sum, mul_smul] }
    have fe (c) : (f c).val = linComb F B c := (lc B c).symm
    have bij : Function.Bijective f := by
      constructor
      · apply (injective_iff_map_eq_zero f).2
        intro c hc
        exact hi c ((fe c).symm.trans (congrArg Subtype.val hc))
      · intro w
        obtain ⟨c,hc⟩ := hs w w.property
        exact ⟨c, Subtype.ext ((fe c).trans hc)⟩
    rw [← (LinearEquiv.ofBijective f bij).finrank_eq]
    simp [Vec]
  · intro h
    let e : Vec F k ≃ₗ[F.Carrier] sub W := LinearEquiv.ofFinrankEq _ _ (by simp [Vec,h])
    let b := Pi.basisFun F.Carrier (Fin k)
    let B := fun i => (e (b i)).val
    have he (c : Vec F k) : linComb F B c = (e c).val := by
      have hh := b.sum_repr c
      change ∑ i, c i • b i = c at hh
      have ht := congrArg e hh
      rw [map_sum] at ht
      simp only [map_smul] at ht
      rw [lc, ← ht, Submodule.coe_sum]
      rfl
    refine ⟨B, fun i => (e (b i)).property, ?_, ?_⟩
    · intro c hc
      apply e.injective
      change e c = e 0
      rw [map_zero]
      exact Subtype.ext ((he c).symm.trans hc)
    · intro w hw
      obtain ⟨c,hc⟩ := e.surjective ⟨w,hw⟩
      exact ⟨c, (he c).trans (congrArg Subtype.val hc)⟩

variable (S : SymplecticSpace F n) (W : OMA.S_mo_211221.Subspace F n)

def form : LinearMap.BilinForm F.Carrier (Vec F n) where
  toFun x :=
    { toFun := S.omega x
      map_add' := by
        intro y z
        change S.omega x (vecAdd F y z) = S.omega x y + S.omega x z
        rw [S.skew, S.add_left, S.skew y x, S.skew z x]
        change -(-S.omega x y + -S.omega x z) = _
        simp [add_comm]
      map_smul' := by
        intro c y
        change S.omega x (vecSmul F c y) = c * S.omega x y
        rw [S.skew, S.smul_left, S.skew y x]
        change -(c * -S.omega x y) = _
        simp }
  map_add' x y := LinearMap.ext (S.add_left x y)
  map_smul' c x := LinearMap.ext (S.smul_left c x)

lemma flipZero (x y : Vec F n) (h : S.omega x y = F.zero) : S.omega y x = F.zero := by
  rw [S.skew, h]
  exact neg_zero

lemma nd : (form S).Nondegenerate :=
  ⟨S.nondeg, fun x h => S.nondeg x fun y => flipZero S y x (h y)⟩

lemma ort : sub (sympOrth F S W) = (form S).orthogonal (sub W) := by
  ext x
  rw [LinearMap.BilinForm.mem_orthogonal_iff]; rfl

lemma dbl (x) : (sympOrth F S (sympOrth F S W)).mem x ↔ W.mem x := by
  change x ∈ sub (sympOrth F S (sympOrth F S W)) ↔ x ∈ sub W
  rw [ort, ort, LinearMap.BilinForm.orthogonal_orthogonal (nd S) (flipZero S)]

lemma ranks : finrank F.Carrier (sub W) + finrank F.Carrier (sub (sympOrth F S W)) = n := by
  rw [ort, LinearMap.BilinForm.finrank_orthogonal (nd S)]
  have h := (sub W).finrank_le
  simp [Vec] at h ⊢
  omega

lemma lag : IsLagrangian S W ↔ IsIsotropic S W ∧ 2 * finrank F.Carrier (sub W) = n := by
  have h := ranks S W
  change (sub W ≤ sub (sympOrth F S W) ∧ sub (sympOrth F S W) ≤ sub W) ↔
    sub W ≤ sub (sympOrth F S W) ∧ _
  constructor
  · rintro ⟨a,b⟩
    rw [le_antisymm b a] at h
    exact ⟨a, by omega⟩
  · rintro ⟨a,b⟩
    exact ⟨a, (Submodule.eq_of_le_of_finrank_le a (by omega)).symm.le⟩

variable {S W} {U : SymplecticSpace F r}

lemma reduction (p : PresympReduction F S W U) :
    r + finrank F.Carrier (sub (sympOrth F S W)) = finrank F.Carrier (sub W) := by
  let f : sub W →ₗ[F.Carrier] Vec F r :=
    { toFun := fun x => p.pi.fn x.val
      map_add' := fun x y => p.pi.map_add x.val y.val
      map_smul' := fun c x => p.pi.map_smul c x.val }
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,e⟩ := p.surj y
    exact ⟨⟨x,hx⟩,e⟩
  have ke : f.ker.map (sub W).subtype = sub (sympOrth F S W) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (p.ker_eq_orth y.val y.property).mp hy
    · intro hx
      have hw := p.coiso x hx
      exact ⟨⟨x,hw⟩,(p.ker_eq_orth x hw).mpr hx,rfl⟩
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur, finrank_top,
    (Submodule.equivMapOfInjective _ (sub W).subtype_injective f.ker).finrank_eq, ke] at h
  simpa [Vec] using h

lemma pull (p : PresympReduction F S W U) (L : OMA.S_mo_211221.Subspace F r)
    (h : IsLagrangian U L) : IsLagrangian S (pullbackSubspace F W p.pi L) := by
  constructor
  · intro x hx y hy
    rw [← p.preserves_omega y x hy.1 hx.1]
    exact h.1 _ hx.2 _ hy.2
  · intro x hx
    have hw : W.mem x := by
      apply (dbl S W x).mp
      intro y hy
      have wy := p.coiso y hy
      exact hx y ⟨wy, by rw [(p.ker_eq_orth y wy).mpr hy]; exact L.zero_mem⟩
    refine ⟨hw,h.2 _ ?_⟩
    intro u hu
    obtain ⟨y,wy,rfl⟩ := p.surj u
    rw [p.preserves_omega y x wy hw]
    exact hx y ⟨wy,hu⟩

lemma step {m : ℕ} (p : PresympReduction F S W U) (L : OMA.S_mo_211221.Subspace F r)
    (hw : HasDim F W k) (h : IsLagrangian U L) (hl : HasDim F L m) :
    r + 2 * (n - k) = n ∧
    IsLagrangian S (pullbackSubspace F W p.pi L) ∧
    HasDim F (pullbackSubspace F W p.pi L) ((n - k) + m) ∧
    2 * ((n - k) + m) = n := by
  have a := reduction p
  have b := ranks S W
  have c := ((lag U L).mp h).2
  have e := pull p L h
  have f := ((lag S _).mp e).2
  rw [dim] at hw hl
  refine ⟨by omega,e,(dim _).mpr (by omega),by omega⟩

lemma chain (ch : MFReductionChain F n S) :
    IsLagrangian S (chainPullbackLagrangian F ch) ∧
    HasDim F (chainPullbackLagrangian F ch) (chainIntegralCount ch) ∧
    2 * chainIntegralCount ch = n := by
  induction ch with
  | base T =>
    have h : IsLagrangian T (chainPullbackLagrangian F (.base T)) := by
      refine ⟨?_,fun _ _ => trivial⟩
      intro x _
      have e : x = vecZero F 0 := Subsingleton.elim _ _
      rw [e]
      exact (sympOrth F T _).zero_mem
    exact ⟨h,(dim _).mpr (by have := ((lag T _).mp h).2; rw [chainIntegralCount]; omega),rfl⟩
  | step _ _ hk p _ ih => exact (step p _ hk ih.1 ih.2.1).2

lemma dot (x y : Vec F d) : vecDot F x y = x ⬝ᵥ y := fs _

variable {g : LieAlg F d} {mu : Vec F d}

lemma dual (H : InfHamiltonianAction F g S mu) (v) :
    (kerSubspace F H.dPhi).mem v ↔ (sympOrth F S (imSubspace F H.act)).mem v := by
  constructor
  · intro h w hw
    obtain ⟨x,rfl⟩ := hw
    rw [← H.moment_eq, show H.dPhi.fn v = vecZero F d from h, dot]
    exact zero_dotProduct _
  · intro h
    funext i
    change H.dPhi.fn v i = F.zero
    rw [← dotProduct_single_one (H.dPhi.fn v) i, ← dot, H.moment_eq]
    exact h _ ⟨_,rfl⟩

lemma criterion (H : InfHamiltonianAction F g S mu) :
    IsIsotropic S (kerSubspace F H.dPhi) ↔ IsCoisotropic S (imSubspace F H.act) := by
  constructor
  · intro h x hx
    apply (dbl S _ x).mp
    intro y hy
    exact h x ((dual H x).mpr hx) y ((dual H y).mpr hy)
  · intro h x hx y hy
    exact (dual H x).mp hx y (h y ((dual H y).mp hy))

lemma pairing (H : InfHamiltonianAction F g S mu) (x y) :
    S.omega (H.act.fn x) (H.act.fn y) = vecDot F mu (g.bracket x y) := by
  rw [← H.moment_eq, H.equivariant, dot, dot]
  let a : Vec F d →ₗ[F.Carrier] F.Carrier :=
    { toFun := fun z => coadjVec F g y mu ⬝ᵥ z
      map_add' := dotProduct_add _
      map_smul' := fun c z => dotProduct_smul c _ z }
  let b : Vec F d →ₗ[F.Carrier] F.Carrier :=
    { toFun := fun z => mu ⬝ᵥ g.bracket z y
      map_add' := fun u v => by
        change mu ⬝ᵥ g.bracket (vecAdd F u v) y = _
        rw [g.add_left]
        exact dotProduct_add _ _ _
      map_smul' := fun c z => by
        change mu ⬝ᵥ g.bracket (vecSmul F c z) y = _
        rw [g.smul_left]
        exact dotProduct_smul c _ _ }
  have eq : a = b := by
    apply (Pi.basisFun F.Carrier (Fin d)).ext
    intro i
    rw [Pi.basisFun_apply]
    change coadjVec F g y mu ⬝ᵥ Pi.single i 1 = mu ⬝ᵥ g.bracket (Pi.single i 1) y
    rw [dotProduct_single_one, coadjVec, dot]
    have e : (fun j => if j = i then F.one else F.zero) = Pi.single i (1 : F.Carrier) := by
      funext j
      rw [Pi.single_apply]
      rfl
    rw [e]
  exact DFunLike.congr_fun eq x

lemma tower {l : ℕ} (T : ThimmPoissonTower F l) :
    IsPoissonComm (T.P ⟨0, Nat.zero_lt_succ l⟩) (ThimmCollectiveFamily T) := by
  rintro _ _ ⟨i,x,hx,rfl⟩ ⟨j,y,hy,rfl⟩
  let z : Fin (l+1) := ⟨0,Nat.zero_lt_succ l⟩
  have aux (a b : Fin (l+1)) (h : a.val ≤ b.val) (u : (T.P a).Carrier)
      (v : (T.P b).Carrier) (hu : T.inv a u) :
      (T.P z).br ((T.proj z a (Nat.zero_le _)).fn u)
        ((T.proj z b (Nat.zero_le _)).fn v) = (T.P z).zero := by
    rw [T.proj_comp z a b (Nat.zero_le _) h, ← PoissonHom.map_br,
      T.inv_casimir a u hu, PoissonHom.map_zero]
  rcases le_total i.val j.val with h|h
  · exact aux i j h x y hx
  · rw [(T.P z).br_skew, aux j i h y x hy]
    have e := (T.P z).add_neg (T.P z).zero
    rwa [(T.P z).zero_add] at e

def K : FieldData where
  Carrier := ZMod 2
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv x _ := x⁻¹
  decEq := inferInstance
  one_ne_zero := one_ne_zero
  add_comm := add_comm
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_comm := mul_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_add := mul_add
  mul_inv _ h := mul_inv_cancel₀ h

lemma negK (x : K.Carrier) : K.neg x = x := by
  change -(x : ZMod 2) = x
  exact (show ∀ z : ZMod 2, -z = z by decide) x

def space (m : ℕ) : SymplecticSpace K m where
  omega x y := x ⬝ᵥ y
  add_left x y z := add_dotProduct x y z
  smul_left c x z := smul_dotProduct c x z
  skew x y := by rw [negK, dotProduct_comm]
  nondeg x h := by
    funext i
    exact (dotProduct_single_one x i).symm.trans (h _)

def diag : OMA.S_mo_211221.Subspace K 4 where
  mem x := x 0 = x 1 ∧ x 2 = x 3
  zero_mem := ⟨rfl,rfl⟩
  add_mem x y hx hy := by simp only [vecAdd, hx.1, hx.2, hy.1, hy.2, and_self]
  smul_mem c x hx := by simp only [vecSmul, hx.1, hx.2, and_self]

lemma lagDiag : IsLagrangian (space 4) diag := by
  have twice (x : K.Carrier) : x + x = 0 := by
    have e := K.add_neg x
    rw [negK] at e
    exact e
  constructor
  · intro x hx y hy
    change y ⬝ᵥ x = 0
    change x 0 = x 1 ∧ x 2 = x 3 at hx
    change y 0 = y 1 ∧ y 2 = y 3 at hy
    simp [dotProduct, Fin.sum_univ_succ, hx.1, hx.2, hy.1, hy.2, twice]
  · intro x hx
    have a : (![1,1,0,0] : Vec K 4) ⬝ᵥ x = 0 := hx _ ⟨rfl,rfl⟩
    have b : (![0,0,1,1] : Vec K 4) ⬝ᵥ x = 0 := hx _ ⟨rfl,rfl⟩
    simp [dotProduct, Fin.sum_univ_succ] at a b
    exact ⟨(eq_neg_of_add_eq_zero_left a).trans (negK _),
      (eq_neg_of_add_eq_zero_left b).trans (negK _)⟩

def nilMap (F : FieldData) (a b : ℕ) : LinMap F a b where
  fn _ := vecZero F b
  map_add _ _ := funext fun _ => (F.zero_add _).symm
  map_smul c _ := funext fun _ => (mul_zero c).symm

def redDiag : PresympReduction K (space 4) diag (space 0) where
  pi := nilMap K 4 0
  coiso := lagDiag.2
  surj _ := ⟨_,diag.zero_mem,Subsingleton.elim _ _⟩
  ker_eq_orth x hx := iff_of_true rfl (lagDiag.1 x hx)
  preserves_omega x y hx hy := by
    rw [lagDiag.1 y hy x hx]
    change (0 : Vec K 0) ⬝ᵥ (0 : Vec K 0) = 0
    exact zero_dotProduct _

def abelian : LieAlg K 3 where
  bracket _ _ := vecZero K 3
  add_left _ _ _ := (nilMap K 3 3).map_add 0 0
  smul_left c _ _ := (nilMap K 3 3).map_smul c 0
  skew _ _ := (nilMap K 3 3).map_smul _ 0
  jacobi _ _ _ := funext fun _ => by
    change (0 : K.Carrier) + 0 + 0 = 0
    simp

def action : InfHamiltonianAction K abelian (space 6) (vecZero K 3) where
  act := nilMap K 3 6
  dPhi := nilMap K 6 3
  moment_eq x y := by
    rw [dot]
    exact (zero_dotProduct x).trans (zero_dotProduct y).symm
  equivariant x := by
    funext i
    rw [coadjVec, dot]
    exact (zero_dotProduct _).symm

lemma fails : ¬ IsCoisotropic (space 6) (imSubspace K action.act) := by
  intro h
  let v : Vec K 6 := fun _ => K.one
  have hv : (sympOrth K (space 6) (imSubspace K action.act)).mem v := by
    intro w hw
    obtain ⟨x,rfl⟩ := hw
    exact zero_dotProduct v
  obtain ⟨x,hx⟩ := h v hv
  exact K.one_ne_zero (congrFun hx 0).symm

def ch4 : MFReductionChain K 4 (space 4) :=
  .step diag 2 ((dim _).mpr (by have := ((lag _ _).mp lagDiag).2; omega))
    redDiag (.base (space 0))

end
end OMA.Aux_mo_211221

open OMA.Aux_mo_211221 in
theorem OMA.solution : type_of% @OMA.S_mo_211221.main := by
  refine ⟨?_,?_,?_,fun _ _ _ ch => chain ch,fun _ _ T => tower T,?_,?_⟩
  · intro F n k S W h
    rw [dim] at h
    have e := ranks S W
    exact ⟨(dim _).mpr (by omega),dbl S W,by rw [lag,h]⟩
  · intro F d n g S mu H
    exact ⟨dual H,criterion H,pairing H⟩
  · intro F n r k m S U W p L
    exact step p L
  · exact ⟨K,space 4,ch4,rfl,(chain ch4).1,(chain ch4).2.1⟩
  · exact ⟨K,abelian,space 6,_,action,fails,fun h => fails ((criterion action).mp h)⟩
