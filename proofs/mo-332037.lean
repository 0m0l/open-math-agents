import OMAStatements.S_mo_332037

open OMA.S_mo_332037
open scoped commutatorElement

namespace OMA.P_mo_332037

structure N where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def nm (x y : N) : N :=
  ⟨x.a+y.a, x.b+y.b, x.c+y.c+x.a*y.b, x.d+y.d+2*x.a*y.c+x.a*x.a*y.b⟩

def ni (x : N) : N :=
  ⟨-x.a,-x.b,-x.c+x.a*x.b,-x.d+2*x.a*x.c-x.a*x.a*x.b⟩

instance : Mul N := ⟨nm⟩
instance : Inv N := ⟨ni⟩
instance : One N := ⟨⟨0,0,0,0⟩⟩
@[simp] lemma nm_eq (x y : N) : x*y = nm x y := rfl
@[simp] lemma ni_eq (x : N) : x⁻¹ = ni x := rfl
@[simp] lemma no_eq : (1 : N) = ⟨0,0,0,0⟩ := rfl

instance : Group N := Group.ofLeftAxioms
  (by intro x y z; change nm (nm x y) z = nm x (nm y z); simp [nm]; ring_nf <;> simp)
  (by intro x; cases x; simp [nm])
  (by intro x; simp [nm, ni]; ring_nf)

def H : Subgroup N where
  carrier := {x | x.a = 0 ∧ x.b = 0}
  one_mem' := by decide
  mul_mem' := by intro x y hx hy; change x.a = 0 ∧ x.b = 0 at hx; change y.a = 0 ∧ y.b = 0 at hy; change (nm x y).a = 0 ∧ (nm x y).b = 0; simp [nm, hx.1, hx.2, hy.1, hy.2]
  inv_mem' := by intro x hx; change x.a = 0 ∧ x.b = 0 at hx; change (ni x).a = 0 ∧ (ni x).b = 0; simp [ni, hx.1,hx.2]

lemma nclass : (⊤ : Subgroup N).lowerCentralSeries 3 = ⊥ := by
  have h1 : (⊤ : Subgroup N).lowerCentralSeries 1 ≤ H := by
    rw [Subgroup.lowerCentralSeries_succ]
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    change (⁅x,y⁆ : N).a = 0 ∧ (⁅x,y⁆ : N).b = 0
    simp [commutatorElement_def, nm, ni] <;> constructor <;> ring
  apply Subgroup.lowerCentralSeries_succ_eq_bot
  rw [Subgroup.lowerCentralSeries_succ]
  apply Subgroup.commutator_le.mpr
  intro x hx y _
  have hh := h1 hx
  change x.a = 0 ∧ x.b = 0 at hh
  rw [Subgroup.mem_center_iff]
  intro z
  simp [commutatorElement_def, nm, ni, hh.1, hh.2] <;> ring_nf

def A : N := ⟨1,0,0,0⟩
def B : N := ⟨0,1,0,0⟩
def C : N := ⟨0,0,1,1⟩

lemma cab : ⁅A,B⁆ = C := by rfl
lemma cpow (k : ℕ) : C ^ k = ⟨0,0,k,k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih]; simp [nm, C, Nat.cast_succ]

def fgen (l r : ℕ) : Generator (l+1) (r+1) → N
  | .inl (i,b) => if i = 0 then if b then B else A else 1
  | .inr (i,b) => if i = 0 then if b then A else B else 1

lemma bw {n : ℕ} (u v : N) :
    boundaryWord (fun (i : Fin (n+1)) b => if i = 0 then if b then v else u else 1) = ⁅u,v⁆ := by
  unfold boundaryWord
  rw [List.ofFn_succ]
  simp only [Fin.zero_eta, if_pos rfl, Bool.false_eq_true, if_false, if_true, List.prod_cons]
  have hh : (List.ofFn fun i : Fin n => ⁅(if i.succ = 0 then u else 1), (if i.succ = 0 then v else 1)⁆).prod = 1 := by
    apply List.prod_eq_one
    simp
  rw [hh, mul_one]

lemma lift_left (l r : ℕ) :
    FreeGroup.lift (fgen l r) (leftWord (l+1) (r+1)) = C := by
  simp only [leftWord, boundaryWord, map_list_prod, List.map_ofFn, Function.comp_def,
    map_commutatorElement, FreeGroup.lift_apply_of]
  exact (bw A B).trans cab

lemma lift_right (l r : ℕ) :
    FreeGroup.lift (fgen l r) (rightWord (l+1) (r+1)) = C⁻¹ := by
  simp only [rightWord, boundaryWord, map_list_prod, List.map_ofFn, Function.comp_def,
    map_commutatorElement, FreeGroup.lift_apply_of]
  exact (bw B A).trans (by rw [← commutatorElement_inv, cab])

def rep (l r : ℕ) : SurfaceGroup (l+1) (r+1) →* N :=
  PresentedGroup.toGroup (f := fgen l r) (by
    intro w hw
    rw [surfaceRelators, Set.mem_singleton_iff] at hw
    subst w
    simp only [map_mul, lift_left, lift_right, mul_inv_cancel])

lemma rep_gen (l r : ℕ) (i : Generator (l+1) (r+1)) :
    rep l r (generator i) = fgen l r i := PresentedGroup.toGroup.of _

lemma rep_seam (l r : ℕ) : rep l r (seam (l+1) (r+1)) = C := by
  simp only [seam, boundaryWord, map_list_prod, List.map_ofFn, Function.comp_def,
    map_commutatorElement, rep_gen]
  exact (bw A B).trans cab

def repQ (l r : ℕ) : Stage (l+1) (r+1) 3 →* N :=
  QuotientGroup.lift _ (rep l r) (by
    change lower (l+1) (r+1) 3 ≤ (⊥ : Subgroup N).comap (rep l r)
    rw [← Subgroup.map_le_iff_le_comap]
    rw [Subgroup.map_lowerCentralSeries]
    exact (Subgroup.lowerCentralSeries_mono 3 le_top).trans (le_of_eq nclass))

lemma twist_left {l r : ℕ} (i : Fin l × Bool) :
    separatingTwist l r (generator (.inl i)) = seam l r * generator (.inl i) * (seam l r)⁻¹ := by
  change twistHom (seam l r) (by simp) (generator (.inl i)) = _
  simp only [twistHom, generator, PresentedGroup.toGroup.of, twistGenerator, MulAut.conj_apply]

lemma twist_right {l r : ℕ} (i : Fin r × Bool) :
    separatingTwist l r (generator (.inr i)) = generator (.inr i) := by
  change twistHom (seam l r) (by simp) (generator (.inr i)) = _
  simp only [twistHom, generator, PresentedGroup.toGroup.of, twistGenerator]

lemma twist_seam (l r : ℕ) : separatingTwist l r (seam l r) = seam l r := by
  simp only [seam, boundaryWord, map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement, twist_left]
  have h := map_list_prod (MulAut.conj (seam l r)) (List.ofFn fun i : Fin l => ⁅generator (r:=r) (.inl (i,false)), generator (.inl (i,true))⁆)
  simp only [List.map_ofFn, Function.comp_def, map_commutatorElement, MulAut.conj_apply] at h
  change (List.ofFn fun i : Fin l => ⁅seam l r * generator (.inl (i,false)) * (seam l r)⁻¹, seam l r * generator (.inl (i,true)) * (seam l r)⁻¹⁆).prod = seam l r
  rw [← h]
  change seam l r * seam l r * (seam l r)⁻¹ = seam l r
  group

lemma pow_left {l r : ℕ} (i : Fin l × Bool) (k : ℕ) :
    (separatingTwist l r ^ k) (generator (.inl i)) = seam l r ^ k * generator (.inl i) * (seam l r ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_mul, map_inv, map_pow, twist_seam, twist_left, pow_succ']
    group

lemma pow_right {l r : ℕ} (i : Fin r × Bool) (k : ℕ) :
    (separatingTwist l r ^ k) (generator (.inr i)) = generator (.inr i) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', MulAut.mul_apply, ih, twist_right]

lemma pow_quot (l r k : ℕ) (x : SurfaceGroup l r) :
    (stageTwist l r 3 ^ k) (QuotientGroup.mk x) =
      QuotientGroup.mk ((separatingTwist l r ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ih]; rfl

end OMA.P_mo_332037

open OMA.P_mo_332037

theorem OMA.solution : type_of% @OMA.S_mo_332037.main := by
  intro l r
  dsimp only
  letI := innerNormal (Stage (l+1) (r+1) 3)
  rw [orderOf_eq_zero_iff']
  intro k hk he
  rw [← map_pow] at he
  have hmem := (QuotientGroup.eq_one_iff (stageTwist (l+1) (r+1) 3 ^ k)).mp he
  rcases hmem with ⟨z,hz⟩
  let q := QuotientGroup.mk' (lower (l+1) (r+1) 3)
  let L := generator (r:=r+1) (.inl ((0 : Fin (l+1)),false))
  let R := generator (l:=l+1) (.inr ((0 : Fin (r+1)),true))
  have hl := DFunLike.congr_fun hz (q L)
  have hr := DFunLike.congr_fun hz (q R)
  change z * q L * z⁻¹ = (stageTwist (l+1) (r+1) 3 ^ k) (QuotientGroup.mk L) at hl
  change z * q R * z⁻¹ = (stageTwist (l+1) (r+1) 3 ^ k) (QuotientGroup.mk R) at hr
  rw [pow_quot, pow_left] at hl
  rw [pow_quot, pow_right] at hr
  have hL := congrArg (repQ l r) hl
  have hR := congrArg (repQ l r) hr
  change repQ l r (z * q L * z⁻¹) = rep l r (seam (l+1) (r+1) ^ k * L * (seam (l+1) (r+1) ^ k)⁻¹) at hL
  change repQ l r (z * q R * z⁻¹) = rep l r R at hR
  simp only [map_mul, map_inv, map_pow, rep_seam] at hL hR
  have hqL : repQ l r (q L) = A := by change rep l r L = A; simp [L, rep_gen, fgen]
  have hqR : repQ l r (q R) = A := by change rep l r R = A; simp [R, rep_gen, fgen]
  rw [hqL, show rep l r L = A from hqL] at hL
  rw [hqR, show rep l r R = A from hqR] at hR
  have hd := congrArg N.d (hL.symm.trans hR)
  simp [cpow, A, nm, ni] at hd
  omega
