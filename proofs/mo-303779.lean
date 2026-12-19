import OMAStatements.S_mo_303779
import Mathlib

open OMA.S_mo_303779

namespace OMA.P_mo_303779

instance (V : QVec) : AddCommGroup V.Carrier where
  add := V.add
  zero := V.zero
  neg := V.neg
  add_assoc := V.add_assoc
  add_comm := V.add_comm
  zero_add := V.zero_add
  add_zero := V.add_zero
  neg_add_cancel := V.add_left_neg
  nsmul := @nsmulRec V.Carrier ⟨V.zero⟩ ⟨V.add⟩
  zsmul := @zsmulRec V.Carrier ⟨V.zero⟩ ⟨V.add⟩ ⟨V.neg⟩ (@nsmulRec V.Carrier ⟨V.zero⟩ ⟨V.add⟩)

instance (V : QVec) : SMul Rat V.Carrier := ⟨V.smul⟩
instance (V : QVec) : Module Rat V.Carrier :=
  Module.ofMinimalAxioms V.smul_add V.add_smul V.mul_smul V.one_smul

@[simp] lemma va (V : QVec) (x y : V.Carrier) : V.add x y = x+y := rfl
@[simp] lemma vn (V : QVec) (x : V.Carrier) : V.neg x = -x := rfl
@[simp] lemma vz (V : QVec) : V.zero = (0 : V.Carrier) := rfl
@[simp] lemma vs (V : QVec) (r : Rat) (x : V.Carrier) : V.smul r x = r • x := rfl
@[simp] lemma vsub (V : QVec) (x y : V.Carrier) : qSub V x y = x-y := rfl

def lin {V W : QVec} (f : QHom V W) : V.Carrier →ₗ[Rat] W.Carrier :=
  ⟨⟨f.toFun, f.map_add⟩, f.map_smul⟩
@[simp] lemma ha {V W : QVec} (f : QHom V W) (x y : V.Carrier) :
    f.toFun (x+y) = f.toFun x + f.toFun y := f.map_add x y
@[simp] lemma hn {V W : QVec} (f : QHom V W) (x : V.Carrier) :
    f.toFun (-x) = - f.toFun x := (lin f).map_neg x
@[simp] lemma hz {V W : QVec} (f : QHom V W) :
    f.toFun 0 = 0 := (lin f).map_zero
@[simp] lemma hs {V W : QVec} (f : QHom V W) (x y : V.Carrier) :
    f.toFun (x-y) = f.toFun x - f.toFun y := (lin f).map_sub x y
@[simp] lemma hm {V W : QVec} (f : QHom V W) (r : Rat) (x : V.Carrier) :
    f.toFun (r • x) = r • f.toFun x := f.map_smul r x

variable (D : GenCyclicData)
@[simp] lemma ta (n : Nat) (x y : (D.C n).Carrier) :
    oneSubT D n (x+y) = oneSubT D n x + oneSubT D n y := by
  simp [oneSubT]; abel
@[simp] lemma tn (n : Nat) (x : (D.C n).Carrier) :
    oneSubT D n (-x) = -oneSubT D n x := by simp [oneSubT]; abel
@[simp] lemma ts (n : Nat) (x y : (D.C n).Carrier) :
    oneSubT D n (x-y) = oneSubT D n x - oneSubT D n y := by simp [sub_eq_add_neg]
@[simp] lemma tm (n : Nat) (r : Rat) (x : (D.C n).Carrier) :
    oneSubT D n (r • x) = r • oneSubT D n x := by simp [oneSubT, smul_sub]

lemma tb (n : Nat) (x : (D.C (n+1)).Carrier) :
    oneSubT D n ((D.b' n).toFun x) = (D.b n).toFun (oneSubT D (n+1) x) :=
  D.one_sub_t_b' n x
@[simp] lemma nt (n : Nat) (x : (D.C n).Carrier) :
    (D.norm n).toFun (oneSubT D n x) = 0 := D.norm_one_sub_t n x
@[simp] lemma tN (n : Nat) (x : (D.C n).Carrier) :
    oneSubT D n ((D.norm n).toFun x) = 0 := D.one_sub_t_norm n x

def P (n : Nat) (x : (D.C n).Carrier) := (D.lamInv n).toFun ((D.norm n).toFun x)
lemma st (n : Nat) (x : (D.C n).Carrier) :
    sigmaTilde D n (oneSubT D n x) = x - P D n x := D.sigmaTilde_one_sub_t n x
lemma tt (n : Nat) (x : (D.C n).Carrier) :
    oneSubT D n (sigmaTilde D n x) = x - P D n x := D.one_sub_t_sigmaTilde n x
lemma tzero (n : Nat) (x : (D.C n).Carrier) (h : oneSubT D n x = 0) :
    P D n x = x := by
  have e := st D n x
  simp [h, sigmaTilde] at e
  exact (sub_eq_zero.mp e.symm).symm

lemma cycle_iff (n : Nat) (x : (D.C (n+1)).Carrier) :
    IsCyclicCycle D (n+1) x ↔ (D.norm n).toFun ((D.b n).toFun x) = 0 := by
  constructor
  · rintro ⟨w, hw⟩
    rw [hw, nt]
  · intro h
    refine ⟨sigmaTilde D n ((D.b n).toFun x), ?_⟩
    rw [tt, P, h, hz, sub_zero]
lemma boundary_iff (n : Nat) (x : (D.C n).Carrier) :
    IsCyclicBoundary D n x ↔ ∃ u, (D.norm n).toFun (x - (D.b n).toFun u) = 0 := by
  constructor
  · rintro ⟨u,v,rfl⟩
    exact ⟨u, by simp⟩
  · rintro ⟨u, h⟩
    refine ⟨u, sigmaTilde D n (x - (D.b n).toFun u), ?_⟩
    rw [tt, P, h, hz, sub_zero, va]
    abel

lemma calcS (n : Nat) (x : (D.C (n+2)).Carrier) (y : (D.C (n+1)).Carrier)
    (h : (D.b (n+1)).toFun x = oneSubT D (n+1) y) :
    explicitS D n x = - (D.lamInv n).toFun ((D.b' n).toFun y) +
      P D n ((D.b n).toFun ((D.lamInv (n+1)).toFun y)) := by
  simp [explicitS, h, st, P, ← D.norm_lamInv_comm, D.b'_norm]
  abel

lemma pn (n : Nat) (x : (D.C n).Carrier) :
    (D.norm n).toFun (P D n x) = (D.norm n).toFun x := by
  unfold P
  rw [D.norm_lamInv_comm, ← P, tzero D n _ (tN D n x)]

lemma cycleS (n : Nat) (x : (D.C (n+2)).Carrier) (h : IsCyclicCycle D (n+2) x) :
    IsCyclicCycle D n (explicitS D n x) := by
  cases n with
  | zero => trivial
  | succ n =>
    rw [cycle_iff] at h ⊢
    have e : oneSubT D (n+1) ((D.b' (n+1)).toFun (sigmaTilde D (n+2) ((D.b (n+2)).toFun x))) = 0 := by
      rw [tb, tt, P, h, hz, sub_zero, D.b_sq, vz]
    have f := tzero D (n+1) _ e
    simp only [explicitS, vn, hn, ← D.b'_norm, D.norm_lamInv_comm]
    change -(D.b' n).toFun (P D (n+1) _) = 0
    rw [f, D.b'_sq, vz, neg_zero]

lemma boundaryS (n : Nat) (x : (D.C (n+2)).Carrier) (h : IsCyclicBoundary D (n+2) x) :
    IsCyclicBoundary D n (explicitS D n x) := by
  obtain ⟨u,v,rfl⟩ := h
  rw [calcS D n _ ((D.b' (n+1)).toFun v), boundary_iff]
  · refine ⟨(D.lamInv (n+1)).toFun ((D.b' (n+1)).toFun v), ?_⟩
    simp [D.b'_sq, pn]
  · simp [D.b_sq, ← tb]

lemma delta_add (n : Nat) (x y : TotCC D (n+1)) :
    deltaCC D n (totCCAdd D (n+1) x y) =
      totCCAdd D n (deltaCC D n x) (deltaCC D n y) := by
  funext p q h
  simp only [deltaCC, totCCAdd]
  split <;> simp <;> abel

lemma delta_smul (n : Nat) (r : Rat) (x : TotCC D (n+1)) :
    deltaCC D n (totCCSmul D (n+1) r x) =
      totCCSmul D n r (deltaCC D n x) := by
  funext p q h
  simp only [deltaCC, totCCSmul]
  split <;> simp [smul_add]

lemma delta_sq (n : Nat) (x : TotCC D (n+2)) :
    deltaCC D n (deltaCC D (n+1) x) = totCCZero D n := by
  funext p q h
  by_cases he : p%2 = 0
  · have hp : (p+1)%2 = 1 := by omega
    simp [deltaCC, totCCZero, he, hp, D.b_sq, tb, tN]
  · have hp : (p+1)%2 = 0 := by omega
    have he' : p%2 = 1 := by omega
    simp [deltaCC, totCCZero, he', hp, D.b'_sq, D.b'_norm, nt]

lemma shift_delta (n : Nat) (x : TotCC D (n+3)) :
    shiftCC D n (deltaCC D (n+2) x) = deltaCC D n (shiftCC D (n+1) x) := by
  funext p q h
  unfold shiftCC deltaCC
  have e : (p+2)%2 = p%2 := by omega
  rw [e]

lemma agreement (n : Nat) (xi : TotCC D (n+2))
    (h : deltaCC D (n+1) xi = totCCZero D (n+1)) :
    IsCyclicCycle D (n+2) (xi 0 (n+2) (Nat.zero_add _)) ∧
    IsCyclicCycle D n (shiftCC D n xi 0 n (Nat.zero_add n)) ∧
    CyclicHomologous D n (explicitS D n (xi 0 (n+2) (Nat.zero_add _)))
      (shiftCC D n xi 0 n (Nat.zero_add n)) := by
  have a := congrFun (congrFun (congrFun h 0) (n+1)) (by omega)
  have b := congrFun (congrFun (congrFun h 1) n) (by omega)
  simp [deltaCC, totCCZero] at a b
  have aa := eq_neg_of_add_eq_zero_left a
  have bb : (D.norm n).toFun (xi 2 n (by omega)) = (D.b' n).toFun (xi 1 (n+1) (by omega)) := by
    apply sub_eq_zero.mp
    simpa [sub_eq_add_neg, add_comm] using b
  refine ⟨⟨-xi 1 (n+1) (by omega), by simpa using aa⟩, ?_, ?_⟩
  · cases n with
    | zero => trivial
    | succ n =>
      have c := congrFun (congrFun (congrFun h 2) n) (by omega)
      simp [deltaCC, totCCZero] at c
      exact ⟨-xi 3 n (by omega), by simpa [shiftCC] using eq_neg_of_add_eq_zero_left c⟩
  · unfold CyclicHomologous
    rw [vsub, calcS D n _ (-xi 1 (n+1) (by omega)) (by simpa using aa), boundary_iff]
    refine ⟨(D.lamInv (n+1)).toFun (-xi 1 (n+1) (by omega)), ?_⟩
    simp only [shiftCC, hn, neg_neg, hs, ha, pn]
    rw [← bb]
    change (D.norm n).toFun (P D n _) + _ - _ - _ = 0
    rw [pn]
    abel

lemma specializeS (n : Nat) (h : ∀ m z, (D.lam m).toFun z = (D.C m).smul (Int.ofNat (m+1) : Rat) z)
    (x : (D.C (n+2)).Carrier) :
    explicitS D n x = (D.C n).smul (-(((Int.ofNat (n+2) : Rat) * (Int.ofNat (n+1) : Rat))⁻¹))
      ((D.b' n).toFun ((D.sigma (n+1)).toFun ((D.b (n+1)).toFun x))) := by
  have e (m : Nat) (z : (D.C m).Carrier) :
      (D.lamInv m).toFun z = ((Int.ofNat (m+1) : Rat)⁻¹) • z := by
    have hn : (Int.ofNat (m+1) : Rat) ≠ 0 := by exact Int.cast_ne_zero.mpr (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero m))
    have hh := D.lam_lamInv m z
    rw [h, vs] at hh
    calc
      (D.lamInv m).toFun z = (1 : Rat) • (D.lamInv m).toFun z := by simp
      _ = ((Int.ofNat (m+1) : Rat)⁻¹ * (Int.ofNat (m+1) : Rat)) • (D.lamInv m).toFun z := by rw [inv_mul_cancel₀ hn]
      _ = _ := by rw [mul_smul, hh]
  simp [explicitS, sigmaTilde, e, ← mul_smul, mul_inv_rev, neg_smul, add_assoc]

def rv : QVec where
  Carrier := Rat × Rat
  zero := (0,0)
  add := fun x y => (x.1+y.1,x.2+y.2)
  neg := fun x => (-x.1,-x.2)
  smul := fun r x => (r*x.1,r*x.2)
  add_assoc := by intros; ext <;> simp [add_assoc]
  add_comm := by intros; ext <;> simp [add_comm]
  zero_add := by intros; ext <;> simp
  add_zero := by intros; ext <;> simp
  add_left_neg := by intros; ext <;> simp
  one_smul := by intros; ext <;> simp
  mul_smul := by intros; ext <;> simp [mul_assoc]
  smul_add := by intros; ext <;> simp [mul_add]
  add_smul := by intros; ext <;> simp [add_mul]

def rm (r s : Rat) : QHom rv rv where
  toFun := fun x => (r*x.1,s*x.2)
  map_add := by intros; simp [rv, mul_add]
  map_smul := by intros; simp [rv, Prod.ext_iff]; constructor <;> ring

def exampleD : GenCyclicData where
  C := fun _ => rv
  b := fun n => rm (if n=1 then 1 else 0) 0
  b' := fun n => rm (if n=0 then 1 else 0) 0
  t := fun n => rm (if n=1 then -1 else 1) 1
  norm := fun n => rm (if n=1 then 0 else 2) 2
  lam := fun _ => rm 2 2
  lamInv := fun _ => rm (1/2) (1/2)
  sigma := fun n => rm (if n=1 then 1 else 0) 0
  b_sq := by intro n x; by_cases h : n=0 <;> by_cases h' : n=1 <;> simp [rm, rv, Prod.ext_iff, h, h'] <;> omega
  b'_sq := by intros; simp [rm, rv, Prod.ext_iff]; repeat' split <;> try omega <;> ring
  one_sub_t_b' := by intro n x; by_cases h : n=0 <;> by_cases h' : n=1 <;> simp [rm, rv, qSub, Prod.ext_iff, h, h'] <;> omega
  b'_norm := by intro n x; by_cases h : n=0 <;> by_cases h' : n=1 <;> simp [rm, rv, Prod.ext_iff, h, h'] <;> omega
  one_sub_t_norm := by intro n x; by_cases h : n=1 <;> simp [rm, rv, qSub, Prod.ext_iff, h] <;> ring
  norm_one_sub_t := by intro n x; by_cases h : n=1 <;> simp [rm, rv, qSub, Prod.ext_iff, h] <;> ring
  lam_lamInv := by intros; simp [rm, rv, Prod.ext_iff] <;> constructor <;> ring
  lamInv_lam := by intros; simp [rm, rv, Prod.ext_iff] <;> constructor <;> ring
  norm_lamInv_comm := by intros; simp [rm, rv, Prod.ext_iff] <;> constructor <;> ring
  one_sub_t_sigmaTilde := by intro n x; by_cases h : n=1 <;> simp [rm, rv, qSub, Prod.ext_iff, h] <;> ring
  sigmaTilde_one_sub_t := by intro n x; by_cases h : n=1 <;> simp [rm, rv, qSub, Prod.ext_iff, h] <;> ring

def exampleSp : DifferentialSplitting exampleD where
  bAlg := fun _ => rm 0 1
  bHi := fun n => rm (if n=1 then 1 else 0) (-1)
  b'Alg := exampleD.b'
  b'Hi := fun _ => rm 0 0
  b_eq := by intros; simp [exampleD, rm, rv]
  b'_eq := by intros; simp [exampleD, rm, rv]

end OMA.P_mo_303779

open OMA.P_mo_303779

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_303779.main := by
  refine ⟨?_, ?_, agreement, specializeS, ?_, ?_⟩
  · intro D n
    exact ⟨delta_add D n, delta_smul D n, delta_sq D n, fun _ _ => rfl, fun _ _ => rfl, shift_delta D n⟩
  · intro D n
    exact ⟨by intros; simp [explicitS, sigmaTilde]; abel, by intros; simp [explicitS, sigmaTilde],
      cycleS D n, boundaryS D n⟩
  · intro D sp n x
    unfold explicitS sigmaTilde
    rw [sp.b_eq, sp.b'_eq]
    simp only [va, ha]
  · let xi : TotCC exampleD 2 := fun p _ _ => (if p=0 then (1,1) else if p=1 then (-1/2,0) else (-1/4,0) : Rat × Rat)
    refine ⟨exampleD, exampleSp, xi, ⟨(1,0), ?_⟩, ?_, ?_, ?_, ?_, ?_⟩

    · change ((1*(1:Rat), -1*(0:Rat)) : Rat × Rat) ≠ (0,0)
      norm_num
    · funext p q h
      have e : (p=0 ∧ q=1) ∨ (p=1 ∧ q=0) := by omega
      rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        simp only [xi, deltaCC, totCCZero, oneSubT, qSub, exampleD, rm, rv] <;> norm_num
    · rintro ⟨u,v,h⟩
      simp only [xi, shiftCC, oneSubT, qSub, exampleD, rm, rv] at h
      norm_num at h
    · simp only [xi, exampleD, explicitS, sigmaTilde, shiftCC, rm, rv]
      norm_num
    · intro w h
      simp only [xi, exampleSp, exampleD, oneSubT, qSub, rm, rv] at h
      have k := congrArg Prod.snd h
      norm_num at k
    · rintro ⟨u,v,h⟩
      simp only [xi, exampleD, shiftCC, rawS, qSub, oneSubT, rm, rv] at h
      norm_num at h
