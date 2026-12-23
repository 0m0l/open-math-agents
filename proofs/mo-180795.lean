import OMAStatements.S_mo_180795
import Mathlib
-- Credit: @pankajarm

namespace OMA.X240w2E

open OMA.S_mo_180795

section CRlemmas
variable {R : Type} (CR : CommRingData R)

theorem cr_add_zero (a : R) : CR.add a CR.zero = a := by
  rw [CR.add_comm]; exact CR.zero_add a

theorem cr_cancel (x : R) (h : CR.add x x = x) : x = CR.zero := by
  have e : CR.add (CR.neg x) (CR.add x x) = CR.add (CR.neg x) x := by rw [h]
  rw [← CR.add_assoc, CR.add_left_neg, CR.zero_add] at e
  exact e

theorem cr_mul_zero (a : R) : CR.mul a CR.zero = CR.zero := by
  apply cr_cancel
  rw [← CR.left_distrib, CR.zero_add]

theorem cr_zero_mul (a : R) : CR.mul CR.zero a = CR.zero := by
  rw [CR.mul_comm]; exact cr_mul_zero CR a

theorem cr_mul_one (a : R) : CR.mul a CR.one = a := by
  rw [CR.mul_comm]; exact CR.one_mul a

theorem cr_right_distrib (a b c : R) : CR.mul (CR.add a b) c = CR.add (CR.mul a c) (CR.mul b c) := by
  rw [CR.mul_comm, CR.left_distrib, CR.mul_comm c a, CR.mul_comm c b]

abbrev ringOf : CommRing R where
  add := CR.add
  zero := CR.zero
  neg := CR.neg
  mul := CR.mul
  one := CR.one
  add_assoc := CR.add_assoc
  zero_add := CR.zero_add
  add_zero := cr_add_zero CR
  add_comm := CR.add_comm
  neg_add_cancel := CR.add_left_neg
  mul_assoc := CR.mul_assoc
  one_mul := CR.one_mul
  mul_one := cr_mul_one CR
  zero_mul := cr_zero_mul CR
  mul_zero := cr_mul_zero CR
  left_distrib := CR.left_distrib
  right_distrib := cr_right_distrib CR
  mul_comm := CR.mul_comm
  nsmul := @nsmulRec R ⟨CR.zero⟩ ⟨CR.add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec R ⟨CR.zero⟩ ⟨CR.add⟩ ⟨CR.neg⟩ (@nsmulRec R ⟨CR.zero⟩ ⟨CR.add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

def Compat [CommRing R] : Prop :=
  CR.zero = 0 ∧ CR.one = 1 ∧ (∀ a b, CR.add a b = a + b) ∧ (∀ a b, CR.mul a b = a * b)

theorem compat_ringOf : @Compat R CR (ringOf CR) :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

end CRlemmas

section Sums
variable {R : Type} (CR : CommRingData R) [CommRing R] (hc : Compat CR)
include hc

theorem evalR_eq {I : Type} (f : I → R) (L : List (I × R)) :
    evalR CR f L = (L.map (fun p => p.2 * f p.1)).sum := by
  induction L with
  | nil => simp [evalR, hc.1]
  | cons p tl ih =>
    obtain ⟨i, c⟩ := p
    simp [evalR, ih, hc.2.2.1, hc.2.2.2]

theorem evalR2_eq {I : Type} (g : I × I → R) (L : List (I × I × R)) :
    evalR2 CR g L = (L.map (fun p => p.2.2 * g (p.1, p.2.1))).sum := by
  induction L with
  | nil => simp [evalR2, hc.1]
  | cons p tl ih =>
    obtain ⟨j, k, c⟩ := p
    simp [evalR2, ih, hc.2.2.1, hc.2.2.2]

theorem natCast_eq (n : Nat) : natCastRing CR n = (n : R) := by
  induction n with
  | zero => simp [natCastRing, hc.1]
  | succ n ih => simp [natCastRing, ih, hc.2.2.1, hc.2.1]

end Sums

section Grp
variable {n : Nat} (G : FinGroupData n)

theorem g_cancel (p q : Fin n) : G.mul (G.inv p) (G.mul p q) = q := by
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]

theorem g_cancel' (p q : Fin n) : G.mul p (G.mul (G.inv p) q) = q := by
  rw [← G.mul_assoc, G.mul_right_inv, G.one_mul]

theorem g_inv_one : G.inv G.one = G.one := by
  have h := G.mul_left_inv G.one
  rwa [G.mul_one] at h

theorem g_inv_mul (p q : Fin n) : G.inv (G.mul p q) = G.mul (G.inv q) (G.inv p) := by
  have h1 : G.mul (G.mul p q) (G.mul (G.inv q) (G.inv p)) = G.one := by
    rw [G.mul_assoc, g_cancel', G.mul_right_inv]
  have h2 := congrArg (G.mul (G.inv (G.mul p q))) h1
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one] at h2
  exact h2.symm

theorem g_eq_one_iff (k i : Fin n) : G.mul (G.inv k) i = G.one ↔ k = i := by
  constructor
  · intro h
    have h2 := congrArg (G.mul k) h
    rw [g_cancel', G.mul_one] at h2
    exact h2.symm
  · rintro rfl
    exact G.mul_left_inv k

def lmul (h : Fin n) : Fin n ≃ Fin n where
  toFun := G.mul h
  invFun := G.mul (G.inv h)
  left_inv x := g_cancel G h x
  right_inv x := g_cancel' G h x

end Grp

section GrpCoalg
variable {R : Type} (CR : CommRingData R) [CommRing R] (hc : Compat CR)
  {n : Nat} (G : FinGroupData n)
include hc

theorem unitE (f : Fin n → R) : evalR CR f (finGroupCoalgUnit CR n) = ∑ g, f g := by
  rw [evalR_eq CR hc, finGroupCoalgUnit, List.map_map, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro g _
  simp [hc.2.1]

theorem comulE (h : Fin n × Fin n → R) (g : Fin n) :
    evalR2 CR h (finGroupCoalgComul CR G g) = ∑ k, h (k, G.mul (G.inv k) g) := by
  rw [evalR2_eq CR hc, finGroupCoalgComul, List.map_map, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro g _
  simp [hc.2.1]

theorem epsE (g : Fin n) : finGroupCoalgEps CR G g = if g = G.one then 1 else 0 := by
  simp [finGroupCoalgEps, hc.1, hc.2.1]

end GrpCoalg

def grpCoalg {R : Type} (CR : CommRingData R) {n : Nat} (G : FinGroupData n) :
    FreeCoalg R CR (Fin n) :=
  letI := ringOf CR
  have hc := compat_ringOf CR
  { eps := finGroupCoalgEps CR G
    comul := finGroupCoalgComul CR G
    unit := finGroupCoalgUnit CR n
    eps_unit := by
      rw [unitE CR hc]
      simp only [epsE CR hc G, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact hc.2.1.symm
    comul_unit := by
      intro f g
      simp only [unitE CR hc, comulE CR hc G, hc.2.2.2]
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← Finset.mul_sum]
      congr 1
      exact Equiv.sum_comp (lmul G (G.inv k)) g
    counit_left := by
      intro i f
      simp only [comulE CR hc G, hc.2.2.2, epsE CR hc G, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, g_inv_one, G.one_mul]
    counit_right := by
      intro i f
      simp only [comulE CR hc G, hc.2.2.2, epsE CR hc G, g_eq_one_iff, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    coassoc := by
      intro i f g h
      simp only [comulE CR hc G, hc.2.2.2, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [← Equiv.sum_comp (lmul G p)]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      simp only [lmul, Equiv.coe_fn_mk, g_cancel, g_inv_mul, G.mul_assoc]
      ring }

theorem grp_integral {R : Type} (CR : CommRingData R) {n : Nat} (G : FinGroupData n)
    (hu : IsUnitRing CR (natCastRing CR n)) : Nonempty (NormalizedIntegral CR (grpCoalg CR G)) := by
  letI := ringOf CR
  have hc := compat_ringOf CR
  obtain ⟨u, hu⟩ := hu
  refine ⟨⟨fun _ => u, ?_, ?_⟩⟩
  · show evalR CR _ (finGroupCoalgUnit CR n) = _
    rw [unitE CR hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← natCast_eq CR hc, ← hc.2.2.2]
    exact hu
  · intro i f
    show evalR2 CR _ (finGroupCoalgComul CR G i) = CR.mul (evalR CR f (finGroupCoalgUnit CR n)) u
    rw [comulE CR hc G, unitE CR hc, hc.2.2.2, Finset.sum_mul]
    simp only [hc.2.2.2]

def gmInt {R : Type} (CR : CommRingData R) : NormalizedIntegral CR (gmCoalg CR) :=
  letI := ringOf CR
  have hc := compat_ringOf CR
  { intVal := fun k => if k = 0 then CR.one else CR.zero
    int_unit := by
      show evalR CR _ [(0, CR.one)] = _
      simp [evalR_eq CR hc, hc.1, hc.2.1]
    int_left_inv := by
      intro k f
      show evalR2 CR _ [(k, k, CR.one)] = CR.mul (evalR CR f [(0, CR.one)]) _
      simp only [evalR2_eq CR hc, evalR_eq CR hc, hc.1, hc.2.1, hc.2.2.2]
      by_cases hk : k = 0
      · subst hk; simp
      · simp [hk] }

end OMA.X240w2E

namespace OMA.X240w2E

open OMA.S_mo_180795

section Comod
variable {R I M : Type} {CR : CommRingData R} (RM : RModData R CR M)

theorem rm_cancel (x : M) (h : RM.add x x = x) : x = RM.zero := by
  have e : RM.add (RM.neg x) (RM.add x x) = RM.add (RM.neg x) x := by rw [h]
  rw [← RM.add_assoc, RM.add_left_neg, RM.zero_add] at e
  exact e

theorem rm_smul_zero (r : R) : RM.smul r RM.zero = RM.zero := by
  apply rm_cancel
  rw [← RM.smul_add, RM.zero_add]

theorem evalMod_mulfun (c : R) (h : I → R) (L : List (M × I)) :
    evalMod CR RM (fun i => CR.mul c (h i)) L = RM.smul c (evalMod CR RM h L) := by
  induction L with
  | nil => exact (rm_smul_zero RM c).symm
  | cons p tl ih =>
    obtain ⟨m, i⟩ := p
    simp only [evalMod]
    rw [ih, RM.smul_add, RM.mul_smul]

variable {C : FreeCoalg R CR I}

theorem coact_zero (CM : RightComod CR C M RM) (f : I → R) :
    evalMod CR RM f (CM.coact RM.zero) = RM.zero := by
  apply rm_cancel
  rw [← CM.coact_add, RM.zero_add]

theorem eval_coact_eval (CM : RightComod CR C M RM) (f g : I → R) (L : List (M × I)) :
    evalMod CR RM f (CM.coact (evalMod CR RM g L)) = coactApply CR RM CM.coact f g L := by
  induction L with
  | nil => exact coact_zero RM CM f
  | cons p tl ih =>
    obtain ⟨m, i⟩ := p
    simp only [evalMod, coactApply]
    rw [CM.coact_add, CM.coact_smul, ih]

theorem rey_inv (Λ : NormalizedIntegral CR C) (CM : RightComod CR C M RM) (m : M) :
    IsInvariant CM (reynoldsOp CM Λ m) := by
  intro f
  unfold reynoldsOp
  rw [eval_coact_eval, ← CM.coact_coassoc]
  have e : (fun i => evalR2 CR (fun jk => CR.mul (f jk.1) (Λ.intVal jk.2)) (C.comul i)) =
      fun i => CR.mul (evalR CR f C.unit) (Λ.intVal i) := funext fun i => Λ.int_left_inv i f
  rw [e, evalMod_mulfun]

theorem rey_fix (Λ : NormalizedIntegral CR C) (CM : RightComod CR C M RM) (m : M)
    (hm : IsInvariant CM m) : reynoldsOp CM Λ m = m := by
  unfold reynoldsOp
  rw [hm Λ.intVal, Λ.int_unit, RM.one_smul]

end Comod

theorem partA (R I : Type) (CR : CommRingData R) (C : FreeCoalg R CR I) :
    (Nonempty (NormalizedIntegral CR C) ↔ ∃ Λ : I → R, IsLeftComodRetraction CR C Λ) ∧
      (∀ (Λ : NormalizedIntegral CR C),
        (∀ (M : Type) (RM : RModData R CR M) (CM : RightComod CR C M RM),
          (∀ x y, reynoldsOp CM Λ (RM.add x y) = RM.add (reynoldsOp CM Λ x) (reynoldsOp CM Λ y)) ∧
          (∀ r x, reynoldsOp CM Λ (RM.smul r x) = RM.smul r (reynoldsOp CM Λ x)) ∧
          (∀ m, IsInvariant CM (reynoldsOp CM Λ m)) ∧
          (∀ m, IsInvariant CM m → reynoldsOp CM Λ m = m)) ∧
        (∀ (M N : Type) (RM : RModData R CR M) (RN : RModData R CR N)
           (CM : RightComod CR C M RM) (CN : RightComod CR C N RN)
           (p : ComodHom CM CN),
          (∀ m, p.toFun (reynoldsOp CM Λ m) = reynoldsOp CN Λ (p.toFun m)) ∧
          ((∃ s : RModHom CR RN RM, ∀ y, p.toFun (s.toFun y) = y) →
            ∀ y : N, IsInvariant CN y → ∃ x : M, IsInvariant CM x ∧ p.toFun x = y))) := by
  refine ⟨⟨fun ⟨Λ⟩ => ⟨Λ.intVal, Λ.int_unit, Λ.int_left_inv⟩,
    fun ⟨Λ, h1, h2⟩ => ⟨⟨Λ, h1, h2⟩⟩⟩, fun Λ => ⟨?_, ?_⟩⟩
  · intro M RM CM
    exact ⟨fun x y => CM.coact_add Λ.intVal x y, fun r x => CM.coact_smul Λ.intVal r x,
      rey_inv RM Λ CM, rey_fix RM Λ CM⟩
  · intro M N RM RN CM CN p
    have hp : ∀ m, p.toFun (reynoldsOp CM Λ m) = reynoldsOp CN Λ (p.toFun m) :=
      fun m => (p.map_coact Λ.intVal m).symm
    refine ⟨hp, ?_⟩
    rintro ⟨s, hs⟩ y hy
    refine ⟨reynoldsOp CM Λ (s.toFun y), rey_inv RM Λ CM _, ?_⟩
    rw [hp, hs, rey_fix RN Λ CN y hy]

theorem hcI : @Compat Int intCommRing _ := ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def trivInt : NormalizedIntegral intCommRing (trivialCoalg intCommRing) where
  intVal := fun _ => 1
  int_unit := by
    show evalR intCommRing _ [((), intCommRing.one)] = _
    simp [evalR_eq _ hcI, hcI.2.1]
  int_left_inv := by
    intro i f
    show evalR2 intCommRing _ [((), (), intCommRing.one)] =
      intCommRing.mul (evalR intCommRing f [((), intCommRing.one)]) _
    simp [evalR_eq _ hcI, evalR2_eq _ hcI, hcI.2.1, hcI.2.2.2]

theorem no_half : ¬ ∃ r : RModHom intCommRing intSelfMod intSelfMod, ∀ x : Int, r.toFun (2 * x) = x := by
  rintro ⟨r, h⟩
  have h1 := r.map_add 1 1
  have h2 := h 1
  change r.toFun (1 + 1) = r.toFun 1 + r.toFun 1 at h1
  norm_num at h2 h1
  omega

def f4Data : CommRingData (Fin 4) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := f4Add
  neg := id
  mul := f4Mul
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide

def F4 : Type := Fin 4

instance f4Ring : CommRing F4 := ringOf f4Data

theorem f4two : (2 : F4) = 0 := by
  rw [← one_add_one_eq_two]
  rfl

theorem habF (a b c d α β γ : F4) (h : a * d + b * c = 1) :
    (b * d * α + β + a * c * γ) * (b * d * α + β + a * c * γ) +
      (d * d * α + c * c * γ) * (b * b * α + a * a * γ) = β * β + α * γ := by
  linear_combination ((a * d + b * c) + 1) * α * γ * h +
    (b * b * d * d * α * α + a * a * c * c * γ * γ + b * d * α * β + a * c * β * γ) * f4two

theorem linF (a b x y z x' y' z' : F4) :
    a * a * (x + x') + a * b * (y + y') + b * b * (z + z') =
      (a * a * x + a * b * y + b * b * z) + (a * a * x' + a * b * y' + b * b * z') := by ring

theorem smulF (c α β γ : F4) : (c * β) * (c * β) + (c * α) * (c * γ) = c * c * (β * β + α * γ) := by
  ring

theorem dz (p q : F4) : p * p * 0 + q * q * 0 = 0 := by ring

theorem dz1 (p q r s : F4) : p * q * 0 + 1 + r * s * 0 = 1 := by ring

def g1 : SL2F4 := ⟨1, 1, 0, 1, by decide⟩
def g2 : SL2F4 := ⟨1, 0, 1, 1, by decide⟩
def g3 : SL2F4 := ⟨2, 0, 0, 3, by decide⟩

theorem inv_vec : ∀ x y z : Fin 4, sym2Act g1 (x, y, z) = (x, y, z) →
    sym2Act g2 (x, y, z) = (x, y, z) → sym2Act g3 (x, y, z) = (x, y, z) →
    (x, y, z) = ((⟨0, by decide⟩ : Fin 4), (⟨0, by decide⟩ : Fin 4), (⟨0, by decide⟩ : Fin 4)) := by
  decide

theorem no_sec : ∀ x z : Fin 4, sym2Act g1 (x, 1, z) = (x, 1, z) →
    sym2Act g2 (x, 1, z) = (x, 1, z) → sym2Act g3 (x, 1, z) = (x, 1, z) → False := by
  decide

end OMA.X240w2E

open OMA.S_mo_180795 OMA.X240w2E in
theorem OMA.solution : type_of% @OMA.S_mo_180795.main := by
  refine ⟨partA, ⟨⟨trivInt⟩, ⟨gmInt intCommRing⟩, no_half⟩,
    fun R CR => ⟨⟨gmInt CR⟩, fun n G hu => ⟨grpCoalg CR G, rfl, rfl, rfl, grp_integral CR G hu⟩⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g x z; rfl
  · rintro g ⟨x, y, z⟩; rfl
  · rintro ⟨s, hs1, hs2⟩
    have e := hs1 1
    have h1 := hs2 g1 1
    have h2 := hs2 g2 1
    have h3 := hs2 g3 1
    revert e h1 h2 h3
    generalize s 1 = v
    obtain ⟨x, y, z⟩ := v
    intro e h1 h2 h3
    simp only at e
    subst e
    exact no_sec x z h1 h2 h3
  · rintro ⟨x, y, z⟩ h
    exact inv_vec x y z (h g1) (h g2) (h g3)
  · rintro ⟨a, b, c, d, h⟩
    exact Prod.ext (dz d c) (Prod.ext (dz1 b d a c) (dz b a))
  · rintro ⟨a, b, c, d, h⟩ ⟨α, β, γ⟩
    exact habF a b c d α β γ h
  · rintro c ⟨α, β, γ⟩
    exact smulF c α β γ
  · rintro ⟨a, b, c, d, h⟩ ⟨x, y, z⟩ ⟨x', y', z'⟩
    exact Prod.ext (linF a b x y z x' y' z') (Prod.ext rfl (linF c d x y z x' y' z'))
  · decide
