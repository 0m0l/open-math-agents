import OMAStatements.S_mo_351079
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

namespace OMA.Mo351079Proof

open OMA.S_mo_351079
open scoped BigOperators
private local instance ringInstance (K : CRing) : CommRing K.carrier :=
  @CommRing.ofMinimalAxioms _ ⟨K.add⟩ ⟨K.mul⟩ ⟨K.neg⟩ ⟨K.zero⟩ ⟨K.one⟩
    K.add_assoc K.zero_add K.add_left_neg K.mul_assoc K.mul_comm K.one_mul K.left_distrib

private local instance groupInstance {K : CRing} (M : KMod K) : AddCommGroup M.carrier :=
  { @AddGroup.ofLeftAxioms _ ⟨M.add⟩ ⟨M.neg⟩ ⟨M.zero⟩
      M.add_assoc M.zero_add M.add_left_neg with
    add_comm := M.add_comm }

private lemma zero_of_add_self {A : Type*} [AddCommGroup A] {x : A}
    (h : x + x = x) : x = 0 := by
  apply add_left_cancel (a := x)
  simpa only [add_zero] using h

private local instance moduleInstance {K : CRing} (M : KMod K) : Module K.carrier M.carrier where
  smul := M.smul
  one_smul := M.one_smul
  mul_smul := M.mul_smul
  smul_add := M.smul_add
  add_smul := M.add_smul
  zero_smul x := zero_of_add_self (by
    change M.add (M.smul K.zero x) (M.smul K.zero x) = M.smul K.zero x
    rw [← M.add_smul, K.zero_add])
  smul_zero a := zero_of_add_self (by
    change M.add (M.smul a M.zero) (M.smul a M.zero) = M.smul a M.zero
    rw [← M.smul_add, M.zero_add])

private lemma natCast_eq (K : CRing) (k : ℕ) : natCast K k = (k : K.carrier) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [natCast, Nat.cast_succ, ← ih]
    rfl

private lemma ringSum_eq (K : CRing) (k : ℕ) (f : Fin k → K.carrier) :
    ringSumFin K k f = ∑ j, f j := by
  induction k with
  | zero => simp [ringSumFin]; rfl
  | succ k ih =>
    rw [ringSumFin, Fin.sum_univ_castSucc, ← ih]
    rfl

private lemma modSum_eq {K : CRing} (M : KMod K) (k : ℕ) (f : Fin k → M.carrier) :
    modSumFin M k f = ∑ j, f j := by
  induction k with
  | zero => simp [modSumFin]; rfl
  | succ k ih =>
    rw [modSumFin, Fin.sum_univ_castSucc, ← ih]
    rfl

private def leftPerm {m : ℕ} (G : FinGrp m) (a : Fin m) : Equiv.Perm (Fin m) where
  toFun := G.mul a
  invFun := G.mul (G.inv a)
  left_inv b := by rw [← G.mul_assoc, G.inv_mul, G.one_mul]
  right_inv b := by rw [← G.mul_assoc, G.mul_inv, G.one_mul]

private lemma inv_inv {m : ℕ} (G : FinGrp m) (a : Fin m) : G.inv (G.inv a) = a := by
  have h := G.mul_assoc (G.inv (G.inv a)) (G.inv a) a
  rwa [G.inv_mul, G.one_mul, G.inv_mul, G.mul_one, eq_comm] at h

private def matOp {K : CRing} {A : Type*} [AddCommGroup A] [Module K.carrier A]
    {n : ℕ} (u : Fin n → Fin n → K.carrier) : (Fin n → A) →ₗ[K.carrier] (Fin n → A) where
  toFun x i := ∑ j, u i j • x j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum, smul_comm (u i _) c]

private lemma matOp_mul {K : CRing} {A : Type*} [AddCommGroup A] [Module K.carrier A]
    {n : ℕ} (u v : Fin n → Fin n → K.carrier) (x : Fin n → A) (i : Fin n) :
    matOp u (matOp v x) i = ∑ j, (∑ k, u i k * v k j) • x j := by
  change (∑ k, u i k • (∑ j, v k j • x j)) = _
  simp only [Finset.smul_sum, mul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]

section Actions

variable {m n : ℕ} {G : FinGrp m} {K : CRing}
  (C : GCochain G K) (ρ : GRep G K n)

private abbrev Forms (r : ℕ) := Fin n → (C.obj r).carrier

private def differential (r : ℕ) : Forms (n := n) C r →ₗ[K.carrier] Forms (n := n) C (r + 1) where
  toFun := diffForm C r
  map_add' x y := funext fun i => C.d_add r (x i) (y i)
  map_smul' c x := funext fun i => C.d_smul r c (x i)

private def pull (r : ℕ) (a : Fin m) : Forms (n := n) C r →ₗ[K.carrier] Forms (n := n) C r where
  toFun := pullForm C r a
  map_add' x y := funext fun i => (C.gAct r).act_add a (x i) (y i)
  map_smul' c x := funext fun i => (C.gAct r).act_smul a c (x i)

private def rep (r : ℕ) (a : Fin m) : Forms (n := n) C r →ₗ[K.carrier] Forms (n := n) C r :=
  matOp (ρ.mat a)

private lemma rep_eq (r : ℕ) (a : Fin m) (x : Forms C r) :
    rep C ρ r a x = repActForm C ρ r a x := by
  funext i
  exact (modSum_eq (C.obj r) n _).symm

private lemma rep_one (r : ℕ) (x : Forms C r) : rep C ρ r G.one x = x := by
  funext i
  change (∑ j, ρ.mat G.one i j • x j) = x i
  simp [ρ.mat_one, ← Fin.ext_iff, show K.one = (1 : K.carrier) from rfl,
    show K.zero = (0 : K.carrier) from rfl, ite_smul]

private lemma rep_mul (r : ℕ) (a b : Fin m) (x : Forms C r) :
    rep C ρ r a (rep C ρ r b x) = rep C ρ r (G.mul a b) x := by
  funext i
  change matOp (ρ.mat a) (matOp (ρ.mat b) x) i = ∑ j, ρ.mat (G.mul a b) i j • x j
  simp_rw [matOp_mul, ρ.mat_mul, ringSum_eq]
  rfl

private lemma pull_rep (r : ℕ) (a b : Fin m) (x : Forms C r) :
    pull C r a (rep C ρ r b x) = rep C ρ r b (pull C r a x) := by
  let L : (C.obj r).carrier →ₗ[K.carrier] (C.obj r).carrier :=
    { toFun := (C.gAct r).act a
      map_add' := (C.gAct r).act_add a
      map_smul' := (C.gAct r).act_smul a }
  funext i
  change L (∑ j, ρ.mat b i j • x j) = ∑ j, ρ.mat b i j • L (x j)
  simp only [map_sum, map_smul]

private lemma d_rep (r : ℕ) (a : Fin m) (x : Forms C r) :
    differential C r (rep C ρ r a x) = rep C ρ (r + 1) a (differential C r x) := by
  let L : (C.obj r).carrier →ₗ[K.carrier] (C.obj (r + 1)).carrier :=
    { toFun := C.d r, map_add' := C.d_add r, map_smul' := C.d_smul r }
  funext i
  change L (∑ j, ρ.mat a i j • x j) = ∑ j, ρ.mat a i j • L (x j)
  simp only [map_sum, map_smul]

private lemma d_pull (r : ℕ) (a : Fin m) (x : Forms (n := n) C r) :
    differential C r (pull C r a x) = pull C (r + 1) a (differential C r x) :=
  funext fun i => C.d_equiv r a (x i)

private def twist (r : ℕ) (a : Fin m) : Forms (n := n) C r →ₗ[K.carrier] Forms (n := n) C r :=
  (rep C ρ r a).comp (pull C r a)

private lemma twist_mul (r : ℕ) (a b : Fin m) (x : Forms C r) :
    twist C ρ r a (twist C ρ r b x) = twist C ρ r (G.mul a b) x := by
  change rep C ρ r a (pull C r a (rep C ρ r b (pull C r b x))) =
    rep C ρ r (G.mul a b) (pull C r (G.mul a b) x)
  rw [pull_rep, rep_mul]
  congr 1
  exact funext fun i => ((C.gAct r).mul_act a b (x i)).symm

private lemma d_twist (r : ℕ) (a : Fin m) (x : Forms C r) :
    differential C r (twist C ρ r a x) = twist C ρ (r + 1) a (differential C r x) := by
  change differential C r (rep C ρ r a (pull C r a x)) = _
  rw [d_rep, d_pull]
  rfl

private lemma pseudo_iff_fixed (r : ℕ) (x : Forms C r) :
    IsPseudoTensorial C ρ r x ↔ ∀ a, twist C ρ r a x = x := by
  constructor
  · intro h a
    change rep C ρ r a (pullForm C r a x) = x
    rw [h a, ← rep_eq, rep_mul, G.mul_inv, rep_one]
  · intro h a
    change pull C r a x = repActForm C ρ r (G.inv a) x
    rw [← rep_eq]
    calc
      pull C r a x = rep C ρ r (G.inv a) (twist C ρ r a x) := by
        change pull C r a x = rep C ρ r (G.inv a) (rep C ρ r a (pull C r a x))
        rw [rep_mul, G.inv_mul, rep_one]
      _ = _ := congrArg (rep C ρ r (G.inv a)) (h a)

private theorem derivative_pseudo (r : ℕ) (x : Forms C r)
    (hx : IsPseudoTensorial C ρ r x) : IsPseudoTensorial C ρ (r + 1) (diffForm C r x) := by
  apply (pseudo_iff_fixed C ρ _ _).2
  intro a
  change twist C ρ (r + 1) a (differential C r x) = differential C r x
  rw [← d_twist, (pseudo_iff_fixed C ρ r x).1 hx a]

private def average (c : K.carrier) (r : ℕ) : Forms (n := n) C r →ₗ[K.carrier] Forms (n := n) C r where
  toFun x := c • ∑ a, twist C ρ r a x
  map_add' x y := by simp only [map_add, Finset.sum_add_distrib, smul_add]
  map_smul' b x := by
    simp only [RingHom.id_apply, map_smul, ← Finset.smul_sum, smul_comm c b]

private lemma average_pseudo (c : K.carrier) (r : ℕ) (x : Forms C r) :
    IsPseudoTensorial C ρ r (average C ρ c r x) := by
  apply (pseudo_iff_fixed C ρ _ _).2
  intro a
  change twist C ρ r a (c • ∑ b, twist C ρ r b x) = c • ∑ b, twist C ρ r b x
  simp only [map_smul, map_sum, twist_mul]
  exact congrArg (c • ·) (Equiv.sum_comp (leftPerm G a) (fun b => twist C ρ r b x))

private lemma normalized_const {A : Type*} [AddCommGroup A] [Module K.carrier A]
    (c : K.carrier) (hc : K.mul c (natCast K m) = K.one) (x : A) :
    c • (∑ _ : Fin m, x) = x := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul K.carrier,
    smul_smul, ← natCast_eq]
  change K.mul c (natCast K m) • x = x
  rw [hc]
  exact one_smul K.carrier x

private lemma average_fixed (c : K.carrier) (hc : K.mul c (natCast K m) = K.one)
    (r : ℕ) (x : Forms C r) (hx : IsPseudoTensorial C ρ r x) : average C ρ c r x = x := by
  change c • (∑ a, twist C ρ r a x) = x
  simp only [(pseudo_iff_fixed C ρ r x).1 hx]
  exact normalized_const c hc x

private lemma d_average (c : K.carrier) (r : ℕ) (x : Forms C r) :
    differential C r (average C ρ c r x) = average C ρ c (r + 1) (differential C r x) := by
  change differential C r (c • ∑ a, twist C ρ r a x) = c • ∑ a, twist C ρ (r + 1) a _
  simp only [map_smul, map_sum, d_twist]

end Actions

section Cohomology

variable {m n : ℕ} {G : FinGrp m} {K : CRing}
  (C : GCochain G K) (ρ : GRep G K n)

private def boundaries : (r : ℕ) → Submodule K.carrier (Forms (n := n) C r)
  | 0 => ⊥
  | r + 1 => LinearMap.range (differential C r)

private lemma mem_boundaries (r : ℕ) (x : Forms (n := n) C r) :
    x ∈ boundaries C r ↔ IsFormCoboundary C r x := by
  cases r with
  | zero =>
    change x ∈ (⊥ : Submodule K.carrier (Forms C 0)) ↔ ∀ i, x i = _
    rw [Submodule.mem_bot]
    exact ⟨fun h i => congrFun h i, funext⟩
  | succ r => exact LinearMap.mem_range

private lemma twist_boundary (r : ℕ) (a : Fin m) (x : Forms C r)
    (hx : x ∈ boundaries C r) : twist C ρ r a x ∈ boundaries C r := by
  cases r with
  | zero =>
    change x ∈ (⊥ : Submodule K.carrier (Forms C 0)) at hx
    change twist C ρ 0 a x ∈ (⊥ : Submodule K.carrier (Forms C 0))
    rw [(Submodule.mem_bot _).mp hx, map_zero]
    exact Submodule.zero_mem _
  | succ r =>
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx
    exact LinearMap.mem_range.mpr ⟨twist C ρ r a y, by rw [d_twist, hy]⟩

private lemma average_boundary (c : K.carrier) (r : ℕ) (x : Forms C r)
    (hx : x ∈ boundaries C r) : IsPseudoCoboundary C ρ r (average C ρ c r x) := by
  cases r with
  | zero =>
    change x ∈ (⊥ : Submodule K.carrier (Forms C 0)) at hx
    rw [(Submodule.mem_bot _).mp hx, map_zero]
    intro i
    rfl
  | succ r =>
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx
    refine ⟨average C ρ c r y, average_pseudo C ρ c r y, ?_⟩
    change differential C r (average C ρ c r y) = average C ρ c (r + 1) x
    rw [d_average, hy]

private lemma forget_boundary (r : ℕ) (x : Forms C r) (hx : IsPseudoCoboundary C ρ r x) :
    IsFormCoboundary C r x := by
  cases r with
  | zero => exact hx
  | succ r =>
    obtain ⟨y, _, hy⟩ := hx
    exact ⟨y, hy⟩

private abbrev Cycles (r : ℕ) := {x : Forms (n := n) C r // IsFormCocycle C r x}

private abbrev PCycles (r : ℕ) :=
  {x : Forms C r // IsPseudoTensorial C ρ r x ∧ IsFormCocycle C r x}

private lemma rel_iff (r : ℕ) (x y : Cycles (n := n) C r) :
    FormCohomRel C r x y ↔ x.val - y.val ∈ boundaries C r :=
  (mem_boundaries C r _).symm

private lemma class_eq_boundary (r : ℕ) (x y : Cycles (n := n) C r)
    (h : Quot.mk (FormCohomRel C r) x = Quot.mk (FormCohomRel C r) y) :
    x.val - y.val ∈ boundaries C r := by
  have he := Quot.eqvGen_exact h
  clear h
  induction he with
  | rel x y h => exact (rel_iff C r x y).mp h
  | refl x => simpa only [sub_self] using (boundaries (n := n) C r).zero_mem
  | symm x y _ ih =>
    rw [← neg_sub]
    exact (boundaries C r).neg_mem ih
  | trans x y z _ _ hxy hyz =>
    rw [← sub_add_sub_cancel x.val y.val z.val]
    exact (boundaries C r).add_mem hxy hyz

private lemma inv_iff (r : ℕ) (x : Cycles C r) :
    IsCohomGInv C ρ r (Quot.mk (FormCohomRel C r) x) ↔
      ∀ a, twist C ρ r a x.val - x.val ∈ boundaries C r := by
  have htw (a : Fin m) (z : Forms C r) :
      twist C ρ r a z = repActForm C ρ r a (pullForm C r a z) := rep_eq C ρ r a _
  constructor
  · intro h a
    apply (mem_boundaries C r _).mpr
    rw [htw]
    exact h x rfl a
  · intro h y hy a
    have hdiff := class_eq_boundary C r y x hy
    have ht := twist_boundary C ρ r a _ hdiff
    rw [map_sub] at ht
    have hb := (boundaries C r).add_mem ((boundaries C r).sub_mem ht hdiff) (h a)
    have he : twist C ρ r a y.val - y.val =
        (twist C ρ r a y.val - twist C ρ r a x.val - (y.val - x.val)) +
          (twist C ρ r a x.val - x.val) := by abel
    rw [← he] at hb
    have hh := (mem_boundaries C r _).mp hb
    rw [htw] at hh
    exact hh

private lemma average_sub_mem (c : K.carrier) (hc : K.mul c (natCast K m) = K.one)
    (r : ℕ) (x : Forms C r) (hx : ∀ a, twist C ρ r a x - x ∈ boundaries C r) :
    average C ρ c r x - x ∈ boundaries C r := by
  have h : average C ρ c r x - x = c • ∑ a, (twist C ρ r a x - x) := by
    change c • (∑ a, twist C ρ r a x) - x = _
    rw [Finset.sum_sub_distrib, smul_sub, normalized_const c hc]
  rw [h]
  exact (boundaries C r).smul_mem _ ((boundaries C r).sum_mem fun a _ => hx a)

private lemma average_cycle (c : K.carrier) (r : ℕ) (x : Cycles C r) :
    IsFormCocycle C r (average C ρ c r x.val) := by
  have hx : differential C r x.val = 0 := funext x.property
  have h : differential C r (average C ρ c r x.val) = 0 := by
    rw [d_average, hx, map_zero]
  exact fun i => congrFun h i

private theorem cohom_equiv (c : K.carrier) (hc : K.mul c (natCast K m) = K.one) (r : ℕ) :
    ∃ (toInv : PseudoCohom C ρ r → {cls : FormCohom C (n := n) r // IsCohomGInv C ρ r cls})
      (ofInv : {cls : FormCohom C (n := n) r // IsCohomGInv C ρ r cls} → PseudoCohom C ρ r),
      (∀ x, ofInv (toInv x) = x) ∧ (∀ y, toInv (ofInv y) = y) ∧
      (∀ x : PCycles C ρ r, (toInv (Quot.mk (PseudoCohomRel C ρ r) x)).val =
        Quot.mk (FormCohomRel C r) ⟨x.val, x.property.2⟩) := by
  let forget : PCycles C ρ r → Cycles C r := fun x => ⟨x.val, x.property.2⟩
  let liftAvg : Cycles C r → PCycles C ρ r := fun x =>
    ⟨average C ρ c r x.val, average_pseudo C ρ c r x.val, average_cycle C ρ c r x⟩
  let toInv : PseudoCohom C ρ r → {cls : FormCohom C (n := n) r // IsCohomGInv C ρ r cls} :=
    Quot.lift (fun x : PCycles C ρ r => ⟨Quot.mk (FormCohomRel C r) (forget x), by
      apply (inv_iff C ρ r (forget x)).mpr
      intro a
      change twist C ρ r a x.val - x.val ∈ boundaries C r
      rw [(pseudo_iff_fixed C ρ r x.val).mp x.property.1 a, sub_self]
      exact (boundaries C r).zero_mem⟩)
      (fun x y h => Subtype.ext (Quot.sound (forget_boundary C ρ r (x.val - y.val) h)))
  let back : FormCohom C (n := n) r → PseudoCohom C ρ r :=
    Quot.lift (fun x => Quot.mk (PseudoCohomRel C ρ r) (liftAvg x)) (fun x y h => by
      apply Quot.sound
      change IsPseudoCoboundary C ρ r (average C ρ c r x.val - average C ρ c r y.val)
      rw [← map_sub]
      exact average_boundary C ρ c r _ ((rel_iff C r x y).mp h))
  refine ⟨toInv, fun y => back y.val, ?_, ?_, fun _ => rfl⟩
  · refine Quot.ind (fun x => ?_)
    change Quot.mk (PseudoCohomRel C ρ r) (liftAvg (forget x)) = Quot.mk (PseudoCohomRel C ρ r) x
    exact congrArg (Quot.mk (PseudoCohomRel C ρ r))
      (Subtype.ext (average_fixed C ρ c hc r x.val x.property.1))
  · rintro ⟨y, hy⟩
    revert hy
    refine Quot.ind (β := fun z => ∀ hz : IsCohomGInv C ρ r z, toInv (back z) = ⟨z, hz⟩) ?_ y
    intro x hx
    apply Subtype.ext
    change Quot.mk (FormCohomRel C r) (forget (liftAvg x)) = Quot.mk (FormCohomRel C r) x
    exact Quot.sound ((rel_iff C r _ _).mpr
      (average_sub_mem C ρ c hc r x.val ((inv_iff C ρ r x).mp hx)))

end Cohomology

private lemma column_sum_zero {m n : ℕ} {G : FinGrp m} {K : CRing}
    (ρ : GRep G K n) (h : HasNoFixedVectors ρ) (i j : Fin n) :
    (∑ a, ρ.mat a i j) = 0 := by
  let v : Fin n → K.carrier := fun k => ∑ b, ρ.mat b k j
  refine h v (fun a k => ?_) i
  rw [ringSum_eq]
  change (∑ l, ρ.mat a k l * (∑ b, ρ.mat b l j)) = _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    (∑ b, ∑ l, ρ.mat a k l * ρ.mat b l j) = ∑ b, ρ.mat (G.mul a b) k j := by
      apply Finset.sum_congr rfl
      intro b _
      rw [ρ.mat_mul, ringSum_eq]
      rfl
    _ = v k := Equiv.sum_comp (leftPerm G a) (fun b => ρ.mat b k j)

private lemma rep_sum_zero {m n : ℕ} {G : FinGrp m} {K : CRing}
    (C : GCochain G K) (ρ : GRep G K n) (h : HasNoFixedVectors ρ)
    (r : ℕ) (x : Forms C r) : (∑ a, rep C ρ r a x) = 0 := by
  funext i
  rw [Finset.sum_apply]
  change (∑ a, ∑ j, ρ.mat a i j • x j) = 0
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, column_sum_zero ρ h, zero_smul]
  exact Finset.sum_const_zero

private lemma trivial_difference {m n : ℕ} {G : FinGrp m} {K : CRing}
    (C : GCochain G K) (r : ℕ) (x : Forms (n := n) C r)
    (hx : IsFormCocycle C r x) (h : ActsTriviallyOnCohom C r) (a : Fin m) :
    pull C r a x - x ∈ boundaries C r := by
  apply (mem_boundaries C r _).mpr
  cases r with
  | zero =>
    intro i
    change (C.gAct 0).act a (x i) - x i = 0
    exact sub_eq_zero.mpr (h (x i) (hx i) a)
  | succ r =>
    let hy i := h (x i) (hx i) a
    exact ⟨fun i => Classical.choose (hy i), funext fun i => Classical.choose_spec (hy i)⟩

private theorem vanishing {m n : ℕ} {G : FinGrp m} {K : CRing}
    (C : GCochain G K) (ρ : GRep G K n) (c : K.carrier) (hc : K.mul c (natCast K m) = K.one)
    (r : ℕ) (ht : ActsTriviallyOnCohom C r) (hf : HasNoFixedVectors ρ)
    (x : Forms C r) (hp : IsPseudoTensorial C ρ r x) (hx : IsFormCocycle C r x) :
    IsPseudoCoboundary C ρ r x := by
  have he (a : Fin m) : pull C r (G.inv a) x = rep C ρ r a x := by
    change pullForm C r (G.inv a) x = rep C ρ r a x
    rw [hp, inv_inv, rep_eq]
  have hb (a : Fin m) : rep C ρ r a x - x ∈ boundaries C r := by
    rw [← he]
    exact trivial_difference C r x hx ht (G.inv a)
  have hs : c • (∑ a, (rep C ρ r a x - x)) ∈ boundaries C r :=
    (boundaries C r).smul_mem _ ((boundaries C r).sum_mem fun a _ => hb a)
  rw [Finset.sum_sub_distrib, smul_sub, rep_sum_zero C ρ hf, smul_zero, normalized_const c hc,
    zero_sub] at hs
  rw [← average_fixed C ρ c hc r x hp]
  exact average_boundary C ρ c r x (neg_neg x ▸ (boundaries C r).neg_mem hs)

private local instance : DecidableEq f3Ring.carrier := inferInstanceAs (DecidableEq (Fin 3))
private local instance : Fintype f3Ring.carrier := inferInstanceAs (Fintype (Fin 3))

private abbrev pairModule : KMod f3Ring where
  carrier := Fin 3 × Fin 3
  zero := (0, 0)
  add := fun p q => (f3Ring.add p.1 q.1, f3Ring.add p.2 q.2)
  neg := fun p => (f3Ring.neg p.1, f3Ring.neg p.2)
  smul := fun c p => (f3Ring.mul c p.1, f3Ring.mul c p.2)
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  one_smul := by decide
  mul_smul := by decide
  smul_add := by decide
  add_smul := by decide

private abbrev unitModule : KMod f3Ring where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  smul _ _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_left_neg _ := rfl
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl

private def pairAction (signed : Bool) : GMod c2Grp f3Ring pairModule where
  act a p :=
    if a.val = 0 then p
    else if signed then (f3Ring.neg p.2, f3Ring.neg p.1) else (p.2, p.1)
  one_act := by cases signed <;> decide
  mul_act := by cases signed <;> decide
  act_add := by cases signed <;> decide
  act_smul := by cases signed <;> decide

private def unitAction : GMod c2Grp f3Ring unitModule where
  act _ _ := ()
  one_act x := by cases x; rfl
  mul_act _ _ _ := rfl
  act_add _ _ _ := rfl
  act_smul _ _ _ := rfl

private abbrev sphereObj : ℕ → KMod f3Ring
  | 0 | 1 | 2 => pairModule
  | _ + 3 => unitModule

private abbrev sphereDiff : ∀ r, (sphereObj r).carrier → (sphereObj (r + 1)).carrier
  | 0, p => (f3Ring.add p.2 (f3Ring.neg p.1), f3Ring.add p.1 (f3Ring.neg p.2))
  | 1, p =>
    let t := f3Ring.add p.1 p.2
    (t, f3Ring.neg t)
  | _ + 2, _ => ()

private def sphereAct : ∀ r, GMod c2Grp f3Ring (sphereObj r)
  | 0 | 1 => pairAction false
  | 2 => pairAction true
  | _ + 3 => unitAction

private abbrev sphereComplex : GCochain c2Grp f3Ring where
  obj := sphereObj
  d := sphereDiff
  gAct := sphereAct
  d_add r := match r with
    | 0 => by decide
    | 1 => by decide
    | _ + 2 => fun _ _ => rfl
  d_smul r := match r with
    | 0 => by decide
    | 1 => by decide
    | _ + 2 => fun _ _ => rfl
  d_comp r := match r with
    | 0 => by decide
    | _ + 1 => fun _ => rfl
  d_equiv r := match r with
    | 0 => by decide
    | 1 => by decide
    | _ + 2 => fun _ _ => rfl

private lemma only_fin_one (i : Fin 1) : i = 0 :=
  Fin.ext (Nat.lt_one_iff.mp i.isLt)

private lemma rep_one_dim {m : ℕ} {G : FinGrp m} {K : CRing} (C : GCochain G K)
    (ρ : GRep G K 1) (r : ℕ) (a : Fin m) (x : Forms (n := 1) C r) (i : Fin 1) :
    repActForm C ρ r a x i = (C.obj r).smul (ρ.mat a i 0) (x 0) :=
  (C.obj r).zero_add _

private theorem sphere_example :
    ∃ C : GCochain c2Grp f3Ring,
      HasNoFixedVectors (c2SgnRep f3Ring) ∧
      (∀ x : Forms (n := 1) C 2, IsPseudoTensorial C (c2TrivRep f3Ring) 2 x →
        IsFormCocycle C 2 x → IsPseudoCoboundary C (c2TrivRep f3Ring) 2 x) ∧
      (∃ x : Forms (n := 1) C 2, IsPseudoTensorial C (c2SgnRep f3Ring) 2 x ∧
        IsFormCocycle C 2 x ∧ ¬ IsPseudoCoboundary C (c2SgnRep f3Ring) 2 x) := by
  refine ⟨sphereComplex, ?_, ?_, ?_⟩
  · intro v hv i
    rw [only_fin_one i]
    have h : ∀ t : f3Ring.carrier,
        f3Ring.add f3Ring.zero (f3Ring.mul (f3Ring.neg f3Ring.one) t) = t →
          t = f3Ring.zero := by decide
    exact h (v 0) (hv 1 0)
  · intro x hx _
    have h₀ := congrFun (hx 1) 0
    rw [rep_one_dim] at h₀
    change (pairAction true).act 1 (x 0) = pairModule.smul f3Ring.one (x 0) at h₀
    rw [pairModule.one_smul] at h₀
    let u : Fin 3 := f3Ring.mul 2 (x 0).1
    let y : Forms (n := 1) sphereComplex 1 := fun _ => (u, u)
    refine ⟨y, ?_, ?_⟩
    · intro a
      funext i
      rw [rep_one_dim]
      change (pairAction false).act a (u, u) = pairModule.smul f3Ring.one (u, u)
      rw [pairModule.one_smul]
      exact (by decide : ∀ (a : Fin 2) (u : Fin 3), (pairAction false).act a (u, u) = (u, u)) a u
    · funext i
      rw [only_fin_one i]
      change sphereDiff 1 (u, u) = x 0
      have h : ∀ p : Fin 3 × Fin 3, (pairAction true).act 1 p = p →
          sphereDiff 1 (f3Ring.mul 2 p.1, f3Ring.mul 2 p.1) = p := by decide
      exact h (x 0) h₀
  · let x : Forms (n := 1) sphereComplex 2 := fun _ => (1, 1)
    refine ⟨x, ?_, fun _ => rfl, ?_⟩
    · intro a
      fin_cases a <;> rfl
    · rintro ⟨y, _, hy⟩
      have h : ∀ p : Fin 3 × Fin 3, sphereDiff 1 p ≠ ((1, 1) : Fin 3 × Fin 3) := by decide
      exact h (y 0) (congrFun hy 0)

end OMA.Mo351079Proof

theorem OMA.solution : type_of% @OMA.S_mo_351079.main := by
  refine ⟨?_, ?_, ?_, OMA.Mo351079Proof.sphere_example⟩
  · intro m n G K C ρ r φ h
    exact OMA.Mo351079Proof.derivative_pseudo C ρ r φ h
  · intro m n G K c hc C ρ r
    exact OMA.Mo351079Proof.cohom_equiv C ρ c hc r
  · intro m n G K c hc C ρ r ht hf φ hp hφ
    exact OMA.Mo351079Proof.vanishing C ρ c hc r ht hf φ hp hφ
