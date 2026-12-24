import OMAStatements.S_mo_46756
import Mathlib
-- Credit: @pankajarm

namespace X150W2f
open OMA.S_mo_46756

section gen
variable {G R : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {M : Type} [AddCommGroup M] [Module R M] [dM : DistribMulAction G M]
  [sM : SMulCommClass G R M] [tM : TopologicalSpace M] [gM : IsTopologicalAddGroup M]
  [cM : ContinuousConstSMul R M] [csM : ContinuousSMul G M]
variable {N : Type} [AddCommGroup N] [Module R N] [dN : DistribMulAction G N]
  [sN : SMulCommClass G R N] [tN : TopologicalSpace N] [gN : IsTopologicalAddGroup N]
  [cN : ContinuousConstSMul R N] [csN : ContinuousSMul G N]

structure Mor (G R M N : Type) [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    [DistribMulAction G M] [TopologicalSpace M] [AddCommGroup N] [Module R N]
    [DistribMulAction G N] [TopologicalSpace N] where
  f : M →ₗ[R] N
  cont : Continuous f
  equiv : ∀ (g : G) (m : M), f (g • m) = g • f m

def cochMap (h : Mor G R M N) (n : ℕ) : contCochains G R M n →ₗ[R] contCochains G R N n where
  toFun c := ⟨fun x => h.f (c.1 x), h.cont.comp c.2⟩
  map_add' a b := by ext x; simp
  map_smul' r a := by ext x; simp

theorem cochMap_apply (h : Mor G R M N) (n : ℕ) (c : contCochains G R M n) (x : Fin n → G) :
    (cochMap h n c).1 x = h.f (c.1 x) := rfl

theorem coch_comm (h : Mor G R M N) (n : ℕ) (c : contCochains G R M n) :
    contCoboundary G R N n (cochMap h n c) = cochMap h (n + 1) (contCoboundary G R M n c) := by
  apply Subtype.ext
  funext x
  simp [contCoboundary, cochMap, map_add, map_sum, map_zsmul, h.equiv]

def kerMap (h : Mor G R M N) (n : ℕ) :
    LinearMap.ker (contCoboundary G R M n) →ₗ[R] LinearMap.ker (contCoboundary G R N n) :=
  (cochMap h n).restrict (fun c hc => by
    rw [LinearMap.mem_ker] at hc ⊢
    rw [coch_comm, hc, map_zero])

theorem kerMap_apply (h : Mor G R M N) (n : ℕ) (c : LinearMap.ker (contCoboundary G R M n)) :
    (kerMap h n c).1 = cochMap h n c.1 := rfl

def qMap (h : Mor G R M N) (n : ℕ) : cohomQuotient G R M n →ₗ[R] cohomQuotient G R N n :=
  Submodule.mapQ _ _ (kerMap h (n + 1)) (by
    intro c hc
    rw [Submodule.mem_comap] at hc ⊢
    obtain ⟨y, hy⟩ := hc
    refine ⟨cochMap h n y, ?_⟩
    rw [coch_comm, hy]
    rfl)

def Hmap (h : Mor G R M N) : (n : ℕ) → contCohomology G R M n →ₗ[R] contCohomology G R N n
  | 0 => kerMap h 0
  | n + 1 => qMap h n


variable {P : Type} [AddCommGroup P] [Module R P] [dP : DistribMulAction G P]
  [sP : SMulCommClass G R P] [tP : TopologicalSpace P] [gP : IsTopologicalAddGroup P]
  [cP : ContinuousConstSMul R P] [csP : ContinuousSMul G P]

def Mor.comp (h2 : Mor G R N P) (h1 : Mor G R M N) : Mor G R M P where
  f := h2.f ∘ₗ h1.f
  cont := h2.cont.comp h1.cont
  equiv g m := by simp [h1.equiv, h2.equiv]

theorem kerMap_sum {ι : Type} (s : Finset ι) (F : ι → Mor G R M N) (h : Mor G R M N)
    (hs : ∀ m, h.f m = ∑ i ∈ s, (F i).f m) (n : ℕ) :
    kerMap h n = ∑ i ∈ s, kerMap (F i) n := by
  ext c x
  rw [LinearMap.sum_apply, Submodule.coe_sum, Submodule.coe_sum, Finset.sum_apply]
  simp only [kerMap_apply, cochMap_apply, hs]

theorem qMap_mk (h : Mor G R M N) (n : ℕ) (c : LinearMap.ker (contCoboundary G R M (n + 1))) :
    qMap h n (Submodule.Quotient.mk c) = Submodule.Quotient.mk (kerMap h (n + 1) c) := rfl

theorem Hmap_sum {ι : Type} (s : Finset ι) (F : ι → Mor G R M N) (h : Mor G R M N)
    (hs : ∀ m, h.f m = ∑ i ∈ s, (F i).f m) (n : ℕ) :
    Hmap h n = ∑ i ∈ s, Hmap (F i) n := by
  cases n with
  | zero => exact kerMap_sum s F h hs 0
  | succ n =>
    show qMap h n = ∑ i ∈ s, qMap (F i) n
    apply Submodule.linearMap_qext
    ext c
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sum_apply, Submodule.mkQ_apply,
      qMap_mk, kerMap_sum s F h hs, LinearMap.sum_apply]
    simp only [qMap_mk]
    rw [← Submodule.mkQ_apply, map_sum]
    rfl

theorem Hmap_comp (h2 : Mor G R N P) (h1 : Mor G R M N) (n : ℕ) :
    Hmap (h2.comp h1) n = Hmap h2 n ∘ₗ Hmap h1 n := by
  cases n with
  | zero => rfl
  | succ n =>
    show qMap (h2.comp h1) n = qMap h2 n ∘ₗ qMap h1 n
    apply Submodule.linearMap_qext
    rfl

theorem Hmap_id (h : Mor G R M M) (hh : ∀ m, h.f m = m) (n : ℕ) : Hmap h n = LinearMap.id := by
  cases n with
  | zero =>
    apply LinearMap.ext; intro c; apply Subtype.ext; apply Subtype.ext; funext x
    show h.f (c.1.1 x) = c.1.1 x
    rw [hh]
  | succ n =>
    show qMap h n = LinearMap.id
    apply Submodule.linearMap_qext
    apply LinearMap.ext; intro c
    show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    apply Subtype.ext; apply Subtype.ext; funext x
    show h.f (c.1.1 x) = c.1.1 x
    rw [hh]


def Mor.idM : Mor G R M M where
  f := LinearMap.id
  cont := continuous_id
  equiv _ _ := rfl

end gen

noncomputable section tens
variable {G R : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {A : Type} [AddCommGroup A] [Module R A] [DistribMulAction G A]
  [SMulCommClass G R A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [ContinuousConstSMul R A] [ContinuousSMul G A]
variable {B : Type} [AddCommGroup B] [Module R B]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (bs : Module.Basis ι R B)

theorem tsmul_tmul (g : G) (a : A) (b : B) : g • (a ⊗ₜ[R] b) = (g • a) ⊗ₜ[R] b := rfl

def phiM (i : ι) : Mor G R (TensorProduct R A B) A where
  f := (TensorProduct.rid R A) ∘ₗ (LinearMap.lTensor A (bs.coord i))
  cont := continuous_iInf_dom (i := bs.coord i) continuous_induced_dom
  equiv g x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [tsmul_tmul]
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
      exact (smul_comm g _ a).symm
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

def psiM (i : ι) : Mor G R A (TensorProduct R A B) where
  f := (TensorProduct.mk R A B).flip (bs i)
  cont := by
    rw [continuous_iInf_rng]
    intro φ
    rw [continuous_induced_rng]
    have : (fun a : A => (TensorProduct.rid R A) (LinearMap.lTensor A φ
        (((TensorProduct.mk R A B).flip (bs i)) a))) = fun a => φ (bs i) • a := by
      funext a; simp
    exact (continuous_const_smul (φ (bs i))).congr (fun a => (congrFun this a).symm)
  equiv _ _ := rfl

theorem phi_psi (i j : ι) (a : A) :
    ((phiM (G := G) bs j).comp (psiM bs i)).f a = if i = j then a else 0 := by
  simp only [Mor.comp, phiM, psiM, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

theorem sum_psi_phi (x : TensorProduct R A B) :
    (Mor.idM (G := G) (R := R) (M := TensorProduct R A B)).f x = ∑ i, ((psiM (G := G) bs i).comp (phiM bs i)).f x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [Mor.idM, Mor.comp, phiM, psiM, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, Module.Basis.coord_apply, LinearMap.id_apply]
    simp_rw [TensorProduct.smul_tmul]
    rw [← TensorProduct.tmul_sum, bs.sum_repr]
  | add x y hx hy => rw [map_add, hx, hy, ← Finset.sum_add_distrib]; simp [map_add]

theorem Hphi_psi (n : ℕ) (i j : ι) (c : contCohomology G R A n) :
    Hmap (phiM bs j) n (Hmap (psiM bs i) n c) = if i = j then c else 0 := by
  rw [← LinearMap.comp_apply, ← Hmap_comp]
  split_ifs with h
  · subst h
    rw [Hmap_id _ (fun a => by rw [phi_psi]; simp)]; rfl
  · rw [Hmap_sum ∅ (fun _ : ι => Mor.idM) _ (fun a => by rw [phi_psi, if_neg h]; simp)]
    simp

def toPi (n : ℕ) : contCohomology G R (TensorProduct R A B) n →ₗ[R] (ι → contCohomology G R A n) :=
  LinearMap.pi fun i => Hmap (phiM bs i) n

def fromPi (n : ℕ) : (ι → contCohomology G R A n) →ₗ[R] contCohomology G R (TensorProduct R A B) n :=
  ∑ i, Hmap (psiM bs i) n ∘ₗ LinearMap.proj i

def eqPi (n : ℕ) : contCohomology G R (TensorProduct R A B) n ≃ₗ[R] (ι → contCohomology G R A n) :=
  LinearEquiv.ofLinearMap (toPi bs n) (fromPi bs n)
    (by
      apply LinearMap.ext; intro v; funext j
      simp only [toPi, fromPi, LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply,
        LinearMap.proj_apply, map_sum, Hphi_psi, LinearMap.id_apply]
      simp)
    (by
      apply LinearMap.ext; intro x
      simp only [toPi, fromPi, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply,
        LinearMap.pi_apply, LinearMap.id_apply]
      have h1 := Hmap_sum Finset.univ (fun i => (psiM (G := G) bs i).comp (phiM bs i))
        (Mor.idM (G := G) (R := R) (M := TensorProduct R A B))
        (sum_psi_phi bs) n
      rw [Hmap_id _ (fun _ => rfl)] at h1
      have h2 := congrArg (fun F => F x) h1
      simp only [LinearMap.id_apply, LinearMap.sum_apply, Hmap_comp, LinearMap.comp_apply] at h2
      exact h2.symm)

end tens


theorem part2 : (∀ (p : ℕ) [Fact (Nat.Prime p)] (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G]
      [TotallyDisconnectedSpace G] [Group G] [IsTopologicalGroup G]
      (A : Type) [AddCommGroup A] [Module (PadicInt p) A] [Module.Free (PadicInt p) A]
      [Module.Finite (PadicInt p) A] [DistribMulAction G A] [SMulCommClass G (PadicInt p) A]
      [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul (PadicInt p) A]
      [ContinuousSMul G A]
      (B : Type) [AddCommGroup B] [Module (PadicInt p) B] [Module.Free (PadicInt p) B]
      [Module.Finite (PadicInt p) B] (i : ℕ),
      Nonempty (contCohomologyTensor G p A B i ≃ₗ[PadicInt p]
        TensorProduct (PadicInt p) (contCohomology G (PadicInt p) A i) B)) := by
  intro p _ G _ _ _ _ _ _ A _ _ _ _ _ _ _ _ _ _ B _ _ _ _ i
  classical
  let bs := Module.Free.chooseBasis (PadicInt p) B
  exact ⟨(eqPi (G := G) (A := A) bs i).trans
    (((TensorProduct.piScalarRight (PadicInt p) (PadicInt p)
      (contCohomology G (PadicInt p) A i) _).symm).trans
      (TensorProduct.congr (LinearEquiv.refl _ _) bs.equivFun.symm))⟩


section counter

abbrev G2 := Multiplicative (ZMod 2)

def sig : G2 := Multiplicative.ofAdd 1

theorem G2_cases (g : G2) : g = 1 ∨ g = sig := by
  revert g; decide

theorem sig_sq : sig * sig = 1 := by decide

instance trivAct : DistribMulAction G2 ℤ_[2] where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

instance trivComm : SMulCommClass G2 ℤ_[2] ℤ_[2] := ⟨fun _ _ _ => rfl⟩

instance trivCont : ContinuousSMul G2 ℤ_[2] := ⟨continuous_snd⟩

noncomputable instance modZ2 : Module ℤ_[2] (ZMod 2) := Module.compHom (ZMod 2) PadicInt.toZMod

theorem smul_Z2 (r : ℤ_[2]) (z : ZMod 2) : r • z = PadicInt.toZMod r * z := rfl

abbrev M2 := TensorProduct ℤ_[2] ℤ_[2] (ZMod 2)

theorem act_M2 (g : G2) (x : M2) : g • x = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact smul_zero g
  | tmul a b => rfl
  | add x y hx hy => rw [smul_add, hx, hy]

noncomputable def lam2 : M2 →ₗ[ℤ_[2]] ZMod 2 :=
  TensorProduct.lift (LinearMap.mk₂ ℤ_[2] (fun a b => PadicInt.toZMod a * b)
    (fun a a' b => by rw [map_add, add_mul])
    (fun r a b => by rw [smul_Z2, smul_eq_mul, map_mul, mul_assoc])
    (fun a b b' => by rw [mul_add])
    (fun r a b => by rw [smul_Z2, smul_Z2]; ring))

noncomputable def t2 : M2 := (1 : ℤ_[2]) ⊗ₜ (1 : ZMod 2)

theorem t2_ne : t2 ≠ 0 := by
  intro h
  have := congrArg lam2 h
  simp only [lam2, t2, TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_one, one_mul,
    map_zero] at this
  exact absurd this (by decide)

theorem t2_two : t2 + t2 = 0 := by
  rw [t2, ← TensorProduct.tmul_add]
  rw [show (1 : ZMod 2) + 1 = 0 from rfl, TensorProduct.tmul_zero]

section cocyc
variable {M : Type} [AddCommGroup M] [Module ℤ_[2] M] [DistribMulAction G2 M]
  [SMulCommClass G2 ℤ_[2] M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousConstSMul ℤ_[2] M] [ContinuousSMul G2 M]

theorem d1_formula (htriv : ∀ (g : G2) (m : M), g • m = m) (f : contCochains G2 ℤ_[2] M 1)
    (a b : G2) :
    (contCoboundary G2 ℤ_[2] M 1 f).1 ![a, b] =
      f.1 (fun _ => b) - f.1 (fun _ => a * b) + f.1 (fun _ => a) := by
  have e1 : (fun j : Fin 1 => (![a, b] : Fin 2 → G2) j.succ) = fun _ => b := by
    funext j; fin_cases j; rfl
  have e2 : (fun j : Fin 1 => (![a, b] : Fin 2 → G2) j.castSucc) = fun _ => a := by
    funext j; fin_cases j; rfl
  have e3 : faceMap (0 : Fin 1) (![a, b] : Fin 2 → G2) = fun _ => a * b := by
    funext j; fin_cases j; simp [faceMap]
  simp only [contCoboundary, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_one, htriv]
  rw [e1, e2, e3]
  simp only [Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, Int.reduceNeg, even_two,
    Even.neg_pow, one_pow]
  abel

theorem d0_zero (c : contCochains G2 ℤ_[2] M 0) (htriv : ∀ (g : G2) (m : M), g • m = m) :
    contCoboundary G2 ℤ_[2] M 0 c = 0 := by
  apply Subtype.ext
  funext x
  simp only [contCoboundary, LinearMap.coe_mk, AddHom.coe_mk, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, htriv, zero_add, pow_one, neg_smul, one_smul]
  have : (fun j : Fin 0 => x j.succ) = (fun j : Fin 0 => x j.castSucc) := funext fun j => j.elim0
  rw [this]
  simp

theorem fin1_fun (x : Fin 1 → G2) : x = fun _ => x 0 := by
  funext j; fin_cases j; rfl

noncomputable def f0g (t : M) : contCochains G2 ℤ_[2] M 1 :=
  ⟨fun x => if x 0 = 1 then 0 else t, continuous_of_discreteTopology⟩

theorem f0g_cyc (htriv : ∀ (g : G2) (m : M), g • m = m) (t : M) (ht : t + t = 0) :
    f0g t ∈ LinearMap.ker (contCoboundary G2 ℤ_[2] M 1) := by
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  funext x
  have hx : x = ![x 0, x 1] := by
    funext j; fin_cases j <;> rfl
  rw [hx, d1_formula htriv]
  show (if x 1 = 1 then 0 else t) - (if x 0 * x 1 = 1 then 0 else t) +
    (if x 0 = 1 then 0 else t) = 0
  rcases G2_cases (x 0) with h0 | h0 <;> rcases G2_cases (x 1) with h1 | h1 <;>
    simp [h0, h1, sig_sq, show sig ≠ 1 by decide] <;> exact ht

theorem nontriv_g (htriv : ∀ (g : G2) (m : M), g • m = m) (t : M) (ht : t + t = 0)
    (hne : t ≠ 0) :
    (Submodule.Quotient.mk ⟨f0g t, f0g_cyc htriv t ht⟩ : cohomQuotient G2 ℤ_[2] M 0) ≠ 0 := by
  intro h
  rw [Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨c, hc⟩ := h
  rw [d0_zero c htriv] at hc
  have := congrArg (fun F : contCochains G2 ℤ_[2] M 1 => F.1 (fun _ => sig)) hc
  have h2 : (f0g t).1 (fun _ => sig) = t := by
    show (if sig = 1 then 0 else t) = t
    rw [if_neg (by decide)]
  change (0 : contCochains G2 ℤ_[2] M 1).1 (fun _ => sig) = (f0g t).1 (fun _ => sig) at this
  rw [h2] at this
  exact hne this.symm

end cocyc

theorem ker_A_zero (f : LinearMap.ker (contCoboundary G2 ℤ_[2] ℤ_[2] 1)) : f = 0 := by
  obtain ⟨f, hf⟩ := f
  rw [LinearMap.mem_ker] at hf
  have hd : ∀ a b : G2, f.1 (fun _ => b) - f.1 (fun _ => a * b) + f.1 (fun _ => a) = 0 := by
    intro a b
    rw [← d1_formula (fun _ _ => rfl), hf]; rfl
  have h1 : f.1 (fun _ => 1) = 0 := by
    have := hd 1 1; simp only [mul_one] at this; linear_combination this
  have hs : f.1 (fun _ => sig) = 0 := by
    have := hd sig sig
    rw [sig_sq, h1] at this
    have h2 : (2 : ℤ_[2]) * f.1 (fun _ => sig) = 0 := by linear_combination this
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h two_ne_zero
    · exact h
  apply Subtype.ext
  apply Subtype.ext
  funext x
  rw [fin1_fun x]
  rcases G2_cases (x 0) with h | h <;> rw [h]
  · exact h1
  · exact hs

theorem HA_sub : Subsingleton (contCohomology G2 ℤ_[2] ℤ_[2] 1) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [ker_A_zero a, ker_A_zero b]

theorem tens_sub {R X Y : Type} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y]
    [Module R Y] (h : Subsingleton X) : Subsingleton (TensorProduct R X Y) := by
  have : ∀ z : TensorProduct R X Y, z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul m n => rw [Subsingleton.elim m 0, TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact ⟨fun x y => by rw [this x, this y]⟩

theorem part1 :
    (∃ (p : ℕ) (_ : Fact (Nat.Prime p)) (G : Type) (_ : TopologicalSpace G) (_ : CompactSpace G)
      (_ : T2Space G) (_ : TotallyDisconnectedSpace G) (_ : Group G) (_ : IsTopologicalGroup G)
      (A : Type) (_ : AddCommGroup A) (_ : Module (PadicInt p) A) (_ : Module.Free (PadicInt p) A)
      (_ : Module.Finite (PadicInt p) A) (_ : DistribMulAction G A) (_ : SMulCommClass G (PadicInt p) A)
      (_ : TopologicalSpace A) (_ : IsTopologicalAddGroup A) (_ : ContinuousConstSMul (PadicInt p) A)
      (_ : ContinuousSMul G A) (B : Type) (_ : AddCommGroup B) (_ : Module (PadicInt p) B) (i : ℕ),
      IsEmpty (contCohomologyTensor G p A B i ≃ₗ[PadicInt p]
        TensorProduct (PadicInt p) (contCohomology G (PadicInt p) A i) B)) := by
  refine ⟨2, inferInstance, G2, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ℤ_[2], inferInstance, inferInstance, inferInstance, inferInstance,
    trivAct, trivComm, inferInstance, inferInstance, inferInstance, trivCont, ZMod 2,
    inferInstance, modZ2, 1, ⟨fun e => ?_⟩⟩
  have hsub : Subsingleton (TensorProduct ℤ_[2] (contCohomology G2 ℤ_[2] ℤ_[2] 1) (ZMod 2)) :=
    tens_sub HA_sub
  apply nontriv_g act_M2 t2 t2_two t2_ne
  exact e.injective (hsub.elim _ _)

end counter

end X150W2f

theorem OMA.solution : type_of% @OMA.S_mo_46756.main :=
  ⟨X150W2f.part1, X150W2f.part2⟩
