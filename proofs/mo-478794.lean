import OMAStatements.S_mo_478794
import Mathlib
-- Credit: @pankajarm
-- Proof: eigenspace functor Phi, coinduced-module functor Psi, explicit unit/counit
-- via sign-character idempotents (2 invertible) and a Mackey-style vanishing argument.

open OMA.S_mo_478794

namespace X157W5A

instance rAdd (R : RingData) : Add R.Carrier := ⟨R.add⟩
instance rZero (R : RingData) : Zero R.Carrier := ⟨R.zero⟩
instance rOne (R : RingData) : One R.Carrier := ⟨R.one⟩
instance rNeg (R : RingData) : Neg R.Carrier := ⟨R.neg⟩
instance rMul (R : RingData) : Mul R.Carrier := ⟨R.mul⟩

theorem r_mul_zero (R : RingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h := R.left_distrib a R.zero R.zero
  rw [R.zero_add] at h
  have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2.symm

instance ringInst (R : RingData) : CommRing R.Carrier where
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero a := by show R.add a R.zero = a; rw [R.add_comm]; exact R.zero_add a
  add_comm := R.add_comm
  neg_add_cancel := R.add_left_neg
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one a := by show R.mul a R.one = a; rw [R.mul_comm]; exact R.one_mul a
  mul_comm := R.mul_comm
  left_distrib := R.left_distrib
  right_distrib a b c := by
    show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
  zero_mul a := by show R.mul R.zero a = R.zero; rw [R.mul_comm]; exact r_mul_zero R a
  mul_zero a := r_mul_zero R a
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

instance wAdd {R : RingData} {n : Nat} (U : WMod R n) : Add U.Carrier := ⟨U.add⟩
instance wZero {R : RingData} {n : Nat} (U : WMod R n) : Zero U.Carrier := ⟨U.zero⟩
instance wNeg {R : RingData} {n : Nat} (U : WMod R n) : Neg U.Carrier := ⟨U.neg⟩
instance wSMul {R : RingData} {n : Nat} (U : WMod R n) : SMul R.Carrier U.Carrier := ⟨U.smul⟩

instance wAddInst {R : RingData} {n : Nat} (U : WMod R n) : AddCommGroup U.Carrier where
  add := U.add
  zero := U.zero
  neg := U.neg
  add_assoc := U.add_assoc
  zero_add := U.zero_add
  add_zero a := by show U.add a U.zero = a; rw [U.add_comm]; exact U.zero_add a
  add_comm := U.add_comm
  neg_add_cancel := U.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

theorem eq_zero_of_self_add {M : Type} [AddCommGroup M] (x : M) (h : x = x + x) : x = 0 := by
  have : x - x = x + x - x := by rw [← h]
  simpa using this.symm

instance wModInst {R : RingData} {n : Nat} (U : WMod R n) : Module R.Carrier U.Carrier where
  smul := U.smul
  one_smul := U.one_smul
  mul_smul := U.mul_smul
  smul_add := U.smul_add
  add_smul := U.add_smul
  smul_zero r := by
    apply eq_zero_of_self_add
    have h := U.smul_add r U.zero U.zero
    rw [U.zero_add] at h
    exact h
  zero_smul u := by
    apply eq_zero_of_self_add
    have h := U.add_smul (0 : R.Carrier) 0 u
    have h0 : R.add (0 : R.Carrier) 0 = 0 := add_zero (0 : R.Carrier)
    rw [h0] at h
    exact h

instance yAdd {R : RingData} {n : Nat} {i : Fin (n + 1)} (U : YoungMod R n i) : Add U.Carrier := ⟨U.add⟩
instance yZero {R : RingData} {n : Nat} {i : Fin (n + 1)} (U : YoungMod R n i) : Zero U.Carrier := ⟨U.zero⟩
instance yNeg {R : RingData} {n : Nat} {i : Fin (n + 1)} (U : YoungMod R n i) : Neg U.Carrier := ⟨U.neg⟩
instance ySMul {R : RingData} {n : Nat} {i : Fin (n + 1)} (U : YoungMod R n i) : SMul R.Carrier U.Carrier := ⟨U.smul⟩

instance yAddInst {R : RingData} {n : Nat} {i : Fin (n + 1)} (U : YoungMod R n i) :
    AddCommGroup U.Carrier where
  add := U.add
  zero := U.zero
  neg := U.neg
  add_assoc := U.add_assoc
  zero_add := U.zero_add
  add_zero a := by show U.add a U.zero = a; rw [U.add_comm]; exact U.zero_add a
  add_comm := U.add_comm
  neg_add_cancel := U.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

instance yModInst {R : RingData} {n : Nat} {i : Fin (n + 1)} (U : YoungMod R n i) :
    Module R.Carrier U.Carrier where
  smul := U.smul
  one_smul := U.one_smul
  mul_smul := U.mul_smul
  smul_add := U.smul_add
  add_smul := U.add_smul
  smul_zero r := by
    apply eq_zero_of_self_add
    have h := U.smul_add r U.zero U.zero
    rw [U.zero_add] at h
    exact h
  zero_smul u := by
    apply eq_zero_of_self_add
    have h := U.add_smul (0 : R.Carrier) 0 u
    have h0 : R.add (0 : R.Carrier) 0 = 0 := add_zero (0 : R.Carrier)
    rw [h0] at h
    exact h

theorem hyper_ext {n : Nat} {x y : HyperOct n} (h1 : x.sgn = y.sgn) (h2 : x.perm = y.perm) :
    x = y := by
  cases x; cases y; simp_all

instance hMulI (n : Nat) : Mul (HyperOct n) := ⟨hyperMul⟩
instance hOneI (n : Nat) : One (HyperOct n) := ⟨hyperOne n⟩
instance hInvI (n : Nat) : Inv (HyperOct n) := ⟨hyperInv⟩

instance hyperGroup (n : Nat) : Group (HyperOct n) where
  mul_assoc x y z := by
    apply hyper_ext
    · funext k; show xor (xor _ _) _ = xor _ (xor _ _); simp; rfl
    · rfl
  one_mul x := by
    apply hyper_ext
    · funext k; show xor false _ = _; simp; rfl
    · rfl
  mul_one x := by
    apply hyper_ext
    · funext k; show xor _ false = _; simp
    · rfl
  inv_mul_cancel x := by
    apply hyper_ext
    · funext k; show xor (x.sgn (x.perm k)) (x.sgn (x.perm.symm.symm k)) = false; simp
    · show x.perm.trans x.perm.symm = Equiv.refl _; simp
  npow := npowRec
  zpow := zpowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  zpow_zero' _ := rfl
  zpow_succ' _ _ := rfl
  zpow_neg' _ _ := rfl

theorem hmul_def {n : Nat} (x y : HyperOct n) : x * y = hyperMul x y := rfl
theorem hone_def (n : Nat) : (1 : HyperOct n) = hyperOne n := rfl

/-- the representation of a W-module -/
def rhoW {R : RingData} {n : Nat} (U : WMod R n) : Representation R.Carrier (HyperOct n) U.Carrier where
  toFun g :=
    { toFun := U.act g
      map_add' := U.act_add g
      map_smul' := U.act_smul g }
  map_one' := by ext u; exact U.act_one u
  map_mul' g h := by ext u; exact U.act_mul g h u

theorem rhoW_apply {R : RingData} {n : Nat} (U : WMod R n) (g : HyperOct n) (u : U.Carrier) :
    rhoW U g u = U.act g u := rfl

theorem rho_mul {R : RingData} {n : Nat} (U : WMod R n) (g h : HyperOct n) (u : U.Carrier) :
    rhoW U (g * h) u = rhoW U g (rhoW U h u) := U.act_mul g h u

theorem rho_one {R : RingData} {n : Nat} (U : WMod R n) (u : U.Carrier) :
    rhoW U 1 u = u := U.act_one u

/-- sign element -/
def dd {n : Nat} (t : Fin n → Bool) : HyperOct n := ⟨t, Equiv.refl _⟩

def bx {n : Nat} (t t' : Fin n → Bool) : Fin n → Bool := fun k => xor (t k) (t' k)

theorem dd_mul {n : Nat} (t t' : Fin n → Bool) : dd t * dd t' = dd (bx t t') := rfl

theorem dd_zero (n : Nat) : dd (fun _ : Fin n => false) = 1 := rfl

theorem signGen_eq {n : Nat} (j : Fin n) : signGen j = dd (fun k => decide (k = j)) := rfl

theorem decomp {n : Nat} (g : HyperOct n) : g = dd g.sgn * permEmbed g.perm := by
  apply hyper_ext
  · funext k; show g.sgn k = xor (g.sgn k) false; simp
  · rfl

theorem pe_dd {n : Nat} (π : Equiv.Perm (Fin n)) (t : Fin n → Bool) :
    permEmbed π * dd t = dd (fun k => t (π.symm k)) * permEmbed π := by
  apply hyper_ext
  · funext k; show xor false (t (π.symm k)) = xor (t (π.symm k)) false; simp
  · rfl

theorem pe_mul {n : Nat} (π π' : Equiv.Perm (Fin n)) :
    permEmbed π * permEmbed π' = permEmbed (π * π') := by
  apply hyper_ext
  · funext k; show xor false false = false; rfl
  · rfl

theorem pe_one (n : Nat) : permEmbed (1 : Equiv.Perm (Fin n)) = 1 := rfl

theorem pe_inv {n : Nat} (π : Equiv.Perm (Fin n)) : permEmbed π⁻¹ * permEmbed π = 1 := by
  rw [pe_mul]; simp; rfl

theorem pe_inv' {n : Nat} (π : Equiv.Perm (Fin n)) : permEmbed π * permEmbed π⁻¹ = 1 := by
  rw [pe_mul]; simp; rfl

theorem bx_comm {n : Nat} (t t' : Fin n → Bool) : bx t t' = bx t' t := by
  funext k; simp [bx, Bool.xor_comm]

theorem bx_cancel {n : Nat} (t t' : Fin n → Bool) : bx t (bx t t') = t' := by
  funext k; simp [bx]

def bxEquiv {n : Nat} (t : Fin n → Bool) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun s := bx t s
  invFun s := bx t s
  left_inv s := bx_cancel t s
  right_inv s := bx_cancel t s

def prEquiv {n : Nat} (π : Equiv.Perm (Fin n)) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun t := fun k => t (π.symm k)
  invFun s := fun k => s (π k)
  left_inv t := by funext k; simp
  right_inv s := by funext k; simp

/-- character -/
def chi (R : RingData) {n : Nat} (σ t : Fin n → Bool) : R.Carrier :=
  ∏ j, if (t j && !σ j) then -1 else 1

theorem chi_mul (R : RingData) {n : Nat} (σ t t' : Fin n → Bool) :
    chi R σ (bx t t') = chi R σ t * chi R σ t' := by
  unfold chi; rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro j _
  have key : ∀ a b c : Bool, (if ((xor a b) && !c) = true then (-1 : R.Carrier) else 1) =
      (if (a && !c) = true then -1 else 1) * (if (b && !c) = true then -1 else 1) := by
    intro a b c; cases a <;> cases b <;> cases c <;> simp
  exact key _ _ _

theorem chi_sq (R : RingData) {n : Nat} (σ t : Fin n → Bool) :
    chi R σ t * chi R σ t = 1 := by
  unfold chi; rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one; intro j _
  cases t j <;> cases σ j <;> simp

theorem chi_zero (R : RingData) {n : Nat} (σ : Fin n → Bool) :
    chi R σ (fun _ => false) = 1 := by
  unfold chi; simp

theorem chi_perm (R : RingData) {n : Nat} (σ t : Fin n → Bool) (π : Equiv.Perm (Fin n)) :
    chi R (fun k => σ (π.symm k)) (fun k => t (π.symm k)) = chi R σ t := by
  unfold chi
  exact Fintype.prod_equiv π.symm _ _ (fun k => rfl)

theorem chi_single (R : RingData) {n : Nat} (σ : Fin n → Bool) (j : Fin n) :
    chi R σ (fun k => decide (k = j)) = if σ j then 1 else -1 := by
  unfold chi
  rw [Finset.prod_eq_single j]
  · cases σ j <;> simp
  · intro b _ hb; simp [hb]
  · simp

theorem orth1 (R : RingData) {n : Nat} (τ σ : Fin n → Bool) :
    ∑ t, chi R τ t * chi R σ t = if τ = σ then 2 ^ n else 0 := by
  unfold chi
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j b => (if (b && !τ j) then (-1 : R.Carrier) else 1) *
    (if (b && !σ j) then -1 else 1))]
  have h : ∀ j, (∑ b : Bool, (if (b && !τ j) then (-1 : R.Carrier) else 1) *
      (if (b && !σ j) then -1 else 1)) = if τ j = σ j then 2 else 0 := by
    intro j
    rw [Fintype.sum_bool]
    cases τ j <;> cases σ j <;> simp <;> norm_num
  simp_rw [h]
  split_ifs with hts
  · subst hts; simp
  · apply Finset.prod_eq_zero (i := Classical.choose (Function.ne_iff.mp hts)) (Finset.mem_univ _)
    simp [Classical.choose_spec (Function.ne_iff.mp hts)]

theorem orth2 (R : RingData) {n : Nat} (t : Fin n → Bool) :
    ∑ σ, chi R σ t = if t = (fun _ => false) then 2 ^ n else 0 := by
  unfold chi
  rw [← Fintype.prod_sum (fun j b => (if (t j && !b) then (-1 : R.Carrier) else 1))]
  have h : ∀ j, (∑ b : Bool, (if (t j && !b) then (-1 : R.Carrier) else 1)) =
      if t j = false then 2 else 0 := by
    intro j
    rw [Fintype.sum_bool]
    cases t j <;> simp <;> norm_num
  simp_rw [h]
  split_ifs with hts
  · subst hts; simp
  · have : ∃ j, t j ≠ false := by
      by_contra hc; push Not at hc; exact hts (funext hc)
    have hc := Classical.choose_spec this
    apply Finset.prod_eq_zero (i := Classical.choose this) (Finset.mem_univ _)
    simp only [ne_eq] at hc
    simp only [Finset.prod_ite_eq', ite_eq_right_iff]
    exact fun h' => absurd h' hc

section Proj
variable {R : RingData} {n : Nat} (U : WMod R n)

def Eig (σ : Fin n → Bool) (u : U.Carrier) : Prop :=
  ∀ j, rhoW U (signGen j) u = if σ j then u else -u

def Pl (hh : R.Carrier) (σ : Fin n → Bool) : U.Carrier →ₗ[R.Carrier] U.Carrier :=
  hh ^ n • ∑ t, chi R σ t • rhoW U (dd t)

theorem Pl_apply (hh : R.Carrier) (σ : Fin n → Bool) (u : U.Carrier) :
    Pl U hh σ u = hh ^ n • ∑ t, chi R σ t • rhoW U (dd t) u := by
  simp [Pl, LinearMap.sum_apply]

theorem half_pow (hh : R.Carrier) (hhh : hh + hh = 1) : hh ^ n * 2 ^ n = 1 := by
  rw [← mul_pow]
  have : hh * 2 = 1 := by rw [← hhh]; ring
  rw [this, one_pow]

theorem P1 (hh : R.Carrier) (σ t' : Fin n → Bool) (u : U.Carrier) :
    rhoW U (dd t') (Pl U hh σ u) = chi R σ t' • Pl U hh σ u := by
  rw [Pl_apply, map_smul, map_sum, smul_comm (chi R σ t') (hh ^ n)]
  congr 1
  rw [Finset.smul_sum]
  simp_rw [map_smul, ← rho_mul, dd_mul]
  have h : ∀ t, chi R σ t • rhoW U (dd (bx t' t)) u =
      chi R σ t' • (chi R σ (bx t' t) • rhoW U (dd (bx t' t)) u) := by
    intro t
    rw [smul_smul, chi_mul, ← mul_assoc, chi_sq, one_mul]
  simp_rw [h]
  exact Equiv.sum_comp (bxEquiv t') (fun s => chi R σ t' • (chi R σ s • rhoW U (dd s) u))

def ind {n : Nat} (T : Finset (Fin n)) : Fin n → Bool := fun k => decide (k ∈ T)

theorem P2 (σ : Fin n → Bool) (u : U.Carrier) (hu : Eig U σ u) (t : Fin n → Bool) :
    rhoW U (dd t) u = chi R σ t • u := by
  have key : ∀ T : Finset (Fin n), rhoW U (dd (ind T)) u = chi R σ (ind T) • u := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : ind (∅ : Finset (Fin n)) = fun _ => false := by funext k; simp [ind]
      rw [h0, chi_zero, dd_zero, rho_one, one_smul]
    | insert j T hj ih =>
      have h1 : ind (insert j T) = bx (fun k => decide (k = j)) (ind T) := by
        funext k; simp only [ind, bx, Finset.mem_insert]
        by_cases hk : k = j
        · subst hk; simp [hj]
        · simp [hk]
      rw [h1, ← dd_mul, rho_mul, ih, map_smul, ← signGen_eq, hu j, chi_mul, chi_single]
      cases σ j <;> simp [mul_smul]
  have ht : t = ind (Finset.univ.filter (fun k => t k = true)) := by
    funext k; simp [ind]
  rw [ht]; exact key _

theorem P3 (hh : R.Carrier) (hhh : hh + hh = 1) (σ τ : Fin n → Bool) (u : U.Carrier)
    (hu : Eig U σ u) : Pl U hh τ u = if τ = σ then u else 0 := by
  rw [Pl_apply]
  simp_rw [P2 U σ u hu, smul_smul, ← Finset.sum_smul, orth1]
  split_ifs
  · rw [smul_smul, half_pow hh hhh, one_smul]
  · simp

theorem P4 (hh : R.Carrier) (hhh : hh + hh = 1) (u : U.Carrier) :
    ∑ σ, Pl U hh σ u = u := by
  simp_rw [Pl_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_smul, orth2]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [dd_zero, rho_one, smul_smul, half_pow hh hhh, one_smul]

theorem P5 (hh : R.Carrier) (σ : Fin n → Bool) (π : Equiv.Perm (Fin n)) (u : U.Carrier) :
    rhoW U (permEmbed π) (Pl U hh σ u) = Pl U hh (fun k => σ (π.symm k)) (rhoW U (permEmbed π) u) := by
  rw [Pl_apply, Pl_apply, map_smul, map_sum]
  congr 1
  simp_rw [map_smul, ← rho_mul, pe_dd]
  have h : ∀ t, chi R σ t • rhoW U (dd (fun k => t (π.symm k)) * permEmbed π) u =
      chi R (fun k => σ (π.symm k)) ((prEquiv π) t) • rhoW U (dd ((prEquiv π) t) * permEmbed π) u := by
    intro t; rw [← chi_perm R σ t π]; rfl
  simp_rw [h]
  exact Equiv.sum_comp (prEquiv π) (fun s => chi R (fun k => σ (π.symm k)) s • rhoW U (dd s * permEmbed π) u)

theorem P6 (hh : R.Carrier) (σ : Fin n → Bool) (u : U.Carrier) : Eig U σ (Pl U hh σ u) := by
  intro j
  rw [signGen_eq, P1, chi_single]
  cases σ j <;> simp

theorem P7 (σ : Fin n → Bool) (π : Equiv.Perm (Fin n)) (u : U.Carrier) (hu : Eig U σ u) :
    Eig U (fun k => σ (π.symm k)) (rhoW U (permEmbed π) u) := by
  intro j
  have h1 : signGen j * permEmbed π = permEmbed π * dd (fun k => decide (k = π.symm j)) := by
    rw [pe_dd, signGen_eq]; congr 2; funext k; simp [Equiv.symm_apply_eq]
  rw [← rho_mul, h1, rho_mul, P2 U σ u hu, chi_single, map_smul]
  beta_reduce
  cases h : σ (π.symm j) <;> simp

end Proj

section Young
variable {n : Nat} {i : Fin (n + 1)}

def pat {n : Nat} (i : Fin (n + 1)) : Fin n → Bool := fun j => decide (j.val < i.val)

theorem isEig_iff {R : RingData} (U : WMod R n) (u : U.Carrier) :
    IsEigenspaceElem U i u ↔ Eig U (pat i) u := by
  unfold IsEigenspaceElem Eig pat
  constructor
  · intro h j; rw [rhoW_apply, h j]; by_cases hj : j.val < i.val <;> simp [hj] <;> rfl
  · intro h j; rw [← rhoW_apply, h j]; by_cases hj : j.val < i.val <;> simp [hj] <;> rfl

theorem yp_lt (y : YoungGroup n i) (k : Fin n) (h : k.val < i.val) :
    (youngPerm y k).val = (y.left ⟨k.val, h⟩).val := by
  show (youngPermFwd y k).val = _
  unfold youngPermFwd; rw [dif_pos h]

theorem yp_ge (y : YoungGroup n i) (k : Fin n) (h : ¬ k.val < i.val) :
    (youngPerm y k).val = i.val + (y.right ⟨k.val - i.val, by omega⟩).val := by
  show (youngPermFwd y k).val = _
  unfold youngPermFwd; rw [dif_neg h]

theorem young_pres (y : YoungGroup n i) (k : Fin n) :
    (youngPerm y k).val < i.val ↔ k.val < i.val := by
  by_cases h : k.val < i.val
  · rw [yp_lt y k h]; simp [h]
  · rw [yp_ge y k h]; simp only [h, iff_false]; omega

theorem youngPerm_mul (a b : YoungGroup n i) :
    youngPerm (youngMul a b) = youngPerm a * youngPerm b := by
  ext k
  rw [Equiv.Perm.mul_apply]
  by_cases h : k.val < i.val
  · have h2 : (youngPerm b k).val < i.val := (young_pres b k).mpr h
    rw [yp_lt _ k h, yp_lt _ _ h2]
    show (a.left (b.left ⟨k.val, h⟩)).val = _
    congr 2; apply Fin.ext; rw [yp_lt b k h]
  · have h2 : ¬ (youngPerm b k).val < i.val := fun hh => h ((young_pres b k).mp hh)
    rw [yp_ge _ k h, yp_ge _ _ h2]
    show i.val + (a.right (b.right ⟨k.val - i.val, _⟩)).val = _
    congr 3; apply Fin.ext; simp only [yp_ge b k h]; omega

theorem youngPerm_one : youngPerm (youngOne n i) = 1 := by
  ext k
  by_cases h : k.val < i.val
  · rw [yp_lt _ k h]; rfl
  · rw [yp_ge _ k h]; show i.val + (k.val - i.val) = k.val; omega

theorem youngEmbed_mul (a b : YoungGroup n i) :
    youngEmbed (youngMul a b) = youngEmbed a * youngEmbed b := by
  unfold youngEmbed; rw [pe_mul, youngPerm_mul]

theorem youngEmbed_one : youngEmbed (youngOne n i) = 1 := by
  unfold youngEmbed; rw [youngPerm_one]; rfl

theorem youngPerm_inj (a b : YoungGroup n i) (h : youngPerm a = youngPerm b) : a = b := by
  have hl : a.left = b.left := by
    ext x
    have := congrArg (fun p => (p ⟨x.val, by omega⟩ : Fin n).val) h
    rw [yp_lt a _ x.isLt, yp_lt b _ x.isLt] at this
    exact this
  have hr : a.right = b.right := by
    ext x
    have := congrArg (fun p => (p ⟨i.val + x.val, by omega⟩ : Fin n).val) h
    rw [yp_ge a _ (by simp), yp_ge b _ (by simp)] at this
    simp only [add_tsub_cancel_left, Fin.eta] at this
    omega
  cases a; cases b; simp_all

theorem young_exists (π : Equiv.Perm (Fin n)) (hπ : ∀ k, (π k).val < i.val ↔ k.val < i.val) :
    ∃ y : YoungGroup n i, youngPerm y = π := by
  have hπ' : ∀ k, (π.symm k).val < i.val ↔ k.val < i.val := by
    intro k; have := hπ (π.symm k); simp only [Equiv.apply_symm_apply] at this; exact this.symm
  have hi := i.isLt
  let L : Equiv.Perm (Fin i.val) :=
    { toFun := fun a => ⟨(π ⟨a.val, by omega⟩).val, (hπ _).mpr a.isLt⟩
      invFun := fun a => ⟨(π.symm ⟨a.val, by omega⟩).val, (hπ' _).mpr a.isLt⟩
      left_inv := fun a => by apply Fin.ext; simp
      right_inv := fun a => by apply Fin.ext; simp }
  have hge : ∀ b : Fin (n - i.val), ¬ (π ⟨i.val + b.val, by omega⟩).val < i.val := by
    intro b hb; rw [hπ] at hb; simp at hb
  have hge' : ∀ b : Fin (n - i.val), ¬ (π.symm ⟨i.val + b.val, by omega⟩).val < i.val := by
    intro b hb; rw [hπ'] at hb; simp at hb
  let Rr : Equiv.Perm (Fin (n - i.val)) :=
    { toFun := fun b => ⟨(π ⟨i.val + b.val, by omega⟩).val - i.val, by
        have := (π ⟨i.val + b.val, by omega⟩).isLt; have := b.isLt; omega⟩
      invFun := fun b => ⟨(π.symm ⟨i.val + b.val, by omega⟩).val - i.val, by
        have := (π.symm ⟨i.val + b.val, by omega⟩).isLt; have := b.isLt; omega⟩
      left_inv := fun b => by
        apply Fin.ext
        have h1 := hge b
        have e : (⟨i.val + ((π ⟨i.val + b.val, by omega⟩).val - i.val), by
            have := (π ⟨i.val + b.val, by omega⟩).isLt; have := b.isLt; omega⟩ : Fin n) =
            π ⟨i.val + b.val, by omega⟩ := Fin.ext (by simp only; omega)
        simp only [e, Equiv.symm_apply_apply]; omega
      right_inv := fun b => by
        apply Fin.ext
        have h1 := hge' b
        have e : (⟨i.val + ((π.symm ⟨i.val + b.val, by omega⟩).val - i.val), by
            have := (π.symm ⟨i.val + b.val, by omega⟩).isLt; omega⟩ : Fin n) =
            π.symm ⟨i.val + b.val, by omega⟩ := Fin.ext (by simp only; omega)
        simp only [e, Equiv.apply_symm_apply]; omega }
  refine ⟨⟨L, Rr⟩, ?_⟩
  ext k
  by_cases h : k.val < i.val
  · rw [yp_lt _ k h]; rfl
  · rw [yp_ge _ k h]
    have h2 : ¬ (π k).val < i.val := fun hh => h ((hπ k).mp hh)
    show i.val + ((π ⟨i.val + (k.val - i.val), _⟩).val - i.val) = _
    have e : (⟨i.val + (k.val - i.val), by omega⟩ : Fin n) = k := Fin.ext (by simp only; omega)
    rw [e]; omega

theorem pat_young (y : YoungGroup n i) : (fun k => pat i ((youngPerm y).symm k)) = pat i := by
  funext k
  unfold pat
  have := young_pres y ((youngPerm y).symm k)
  simp only [Equiv.apply_symm_apply] at this
  simp [this]

def cnt (σ : Fin n → Bool) : Fin (n + 1) :=
  ⟨(Finset.univ.filter (fun j => σ j = true)).card, by
    have := Finset.card_filter_le Finset.univ (fun j => σ j = true)
    simp only [Finset.card_univ, Fintype.card_fin] at this; omega⟩

theorem cnt_pat (i : Fin (n + 1)) : cnt (pat i) = i := by
  apply Fin.ext
  unfold cnt pat
  simp only [decide_eq_true_eq]
  rw [Fin.card_filter_val_lt]; have := i.isLt; omega

theorem cnt_perm (σ : Fin n → Bool) (π : Equiv.Perm (Fin n)) : cnt (fun k => σ (π k)) = cnt σ := by
  apply Fin.ext
  unfold cnt
  simp only
  rw [← Finset.card_map π.toEmbedding]
  congr 1
  ext m
  simp only [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
  simp

theorem sorter_exists (σ : Fin n → Bool) :
    ∃ π : Equiv.Perm (Fin n), ∀ j, (π j).val < (cnt σ).val ↔ σ j = true := by
  have hc1 : Fintype.card {j // σ j = true} = (cnt σ).val := by
    rw [Fintype.card_subtype]; rfl
  have hc2 : Fintype.card {j // ¬ σ j = true} = n - (cnt σ).val := by
    rw [Fintype.card_subtype_compl, hc1, Fintype.card_fin]
  have hle : (cnt σ).val ≤ n := Nat.le_of_lt_succ (cnt σ).isLt
  let e1 := Fintype.equivFinOfCardEq hc1
  let e2 := Fintype.equivFinOfCardEq hc2
  let π : Equiv.Perm (Fin n) :=
    ((Equiv.sumCompl (fun j => σ j = true)).symm.trans (Equiv.sumCongr e1 e2)).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  refine ⟨π, fun j => ?_⟩
  by_cases h : σ j = true
  · have hs : (Equiv.sumCompl (fun j => σ j = true)).symm j = Sum.inl ⟨j, h⟩ :=
      Equiv.sumCompl_symm_apply_of_pos (p := fun j => σ j = true) h
    simp only [π, Equiv.trans_apply, hs, Equiv.sumCongr_apply,
      Sum.map_inl, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd, h,
      iff_true]
    exact (e1 ⟨j, h⟩).isLt
  · have hs : (Equiv.sumCompl (fun j => σ j = true)).symm j = Sum.inr ⟨j, h⟩ :=
      Equiv.sumCompl_symm_apply_of_neg (p := fun j => σ j = true) h
    simp only [π, Equiv.trans_apply, hs, Equiv.sumCongr_apply,
      Sum.map_inr, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd, h,
      iff_false]
    simp

theorem pat_inj (a b : Fin (n + 1)) (h : pat a = pat b) : a = b := by
  rw [← cnt_pat a, ← cnt_pat b, h]

end Young

section Cons
variable {R : RingData} {n : Nat}

theorem wHom_ext {U V : WMod R n} (f g : WModHom U V) (h : ∀ u, f.toFun u = g.toFun u) : f = g := by
  cases f; cases g; simp only [WModHom.mk.injEq]; funext u; exact h u

theorem yHom_ext {i : Fin (n + 1)} {U V : YoungMod R n i} (f g : YoungModHom U V)
    (h : ∀ u, f.toFun u = g.toFun u) : f = g := by
  cases f; cases g; simp only [YoungModHom.mk.injEq]; funext u; exact h u

def wAddH {U V : WMod R n} (f : WModHom U V) : U.Carrier →+ V.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

def yAddH {i : Fin (n + 1)} {U V : YoungMod R n i} (f : YoungModHom U V) : U.Carrier →+ V.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

def rhoY {i : Fin (n + 1)} (V : YoungMod R n i) (y : YoungGroup n i) : V.Carrier →ₗ[R.Carrier] V.Carrier where
  toFun := V.act y
  map_add' := V.act_add y
  map_smul' := V.act_smul y

theorem rhoY_apply {i : Fin (n + 1)} (V : YoungMod R n i) (y : YoungGroup n i) (v : V.Carrier) :
    rhoY V y v = V.act y v := rfl

def eigSub (U : WMod R n) (σ : Fin n → Bool) : Submodule R.Carrier U.Carrier where
  carrier := {u | Eig U σ u}
  zero_mem' := by intro j; simp
  add_mem' := by
    intro a b ha hb j
    rw [map_add, ha j, hb j]
    split_ifs <;> abel
  smul_mem' := by
    intro c a ha j
    rw [map_smul, ha j]
    split_ifs <;> simp

theorem eig_young (U : WMod R n) {i : Fin (n + 1)} (y : YoungGroup n i) (u : U.Carrier)
    (hu : Eig U (pat i) u) : Eig U (pat i) (rhoW U (youngEmbed y) u) := by
  have := P7 U (pat i) (youngPerm y) u hu
  rw [pat_young] at this
  exact this

def PhiObj (U : WMod R n) (i : Fin (n + 1)) : YoungMod R n i where
  Carrier := ↥(eigSub U (pat i))
  zero := 0
  add a b := a + b
  neg a := -a
  smul r a := r • a
  act y u := ⟨rhoW U (youngEmbed y) u.1, eig_young U y u.1 u.2⟩
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul u := one_smul R.Carrier u
  act_one u := Subtype.ext (by simp only; rw [youngEmbed_one, rho_one])
  act_mul g h u := Subtype.ext (by simp only; rw [youngEmbed_mul, rho_mul])
  act_add g u v := Subtype.ext (by simp only [Submodule.coe_add, map_add])
  act_smul g r u := Subtype.ext (by simp only [Submodule.coe_smul, map_smul])

theorem hom_eig {U V : WMod R n} (f : WModHom U V) (σ : Fin n → Bool) (u : U.Carrier)
    (hu : Eig U σ u) : Eig V σ (f.toFun u) := by
  intro j
  rw [rhoW_apply, ← f.map_act, ← rhoW_apply, hu j]
  split_ifs
  · rfl
  · exact map_neg (wAddH f) u

def PhiMap {U V : WMod R n} (f : WModHom U V) : YoungModFamilyHom (fun i => PhiObj U i) (fun i => PhiObj V i) :=
  fun i =>
  { toFun := fun u => ⟨f.toFun u.1, hom_eig f (pat i) u.1 u.2⟩
    map_add := fun u v => Subtype.ext (f.map_add u.1 v.1)
    map_smul := fun r u => Subtype.ext (f.map_smul r u.1)
    map_act := fun g u => Subtype.ext (f.map_act _ u.1) }

def coindSub {i : Fin (n + 1)} (V : YoungMod R n i) : Submodule R.Carrier (HyperOct n → V.Carrier) where
  carrier := {f | (∀ j g, f (signGen j * g) = if pat i j then f g else -f g) ∧
    ∀ y g, f (youngEmbed y * g) = rhoY V y (f g)}
  zero_mem' := ⟨fun j g => by simp, fun y g => by simp⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨fun j g => ?_, fun y g => ?_⟩
    · simp only [Pi.add_apply, ha.1 j g, hb.1 j g]; split_ifs <;> abel
    · simp only [Pi.add_apply, ha.2 y g, hb.2 y g, map_add]
  smul_mem' := by
    intro c a ha
    refine ⟨fun j g => ?_, fun y g => ?_⟩
    · simp only [Pi.smul_apply, ha.1 j g]; split_ifs <;> simp
    · simp only [Pi.smul_apply, ha.2 y g, map_smul]

def coindAct {i : Fin (n + 1)} (V : YoungMod R n i) (w : HyperOct n) (f : ↥(coindSub V)) :
    ↥(coindSub V) :=
  ⟨fun g => f.1 (g * w), fun j g => by simp only; rw [mul_assoc, f.2.1 j (g * w)],
    fun y g => by simp only; rw [mul_assoc, f.2.2 y (g * w)]⟩

def PsiObj (V : YoungModFamily R n) : WMod R n where
  Carrier := (i : Fin (n + 1)) → ↥(coindSub (V i))
  zero := 0
  add a b := a + b
  neg a := fun i => -(a i)
  smul r a := r • a
  act w F := fun i => coindAct (V i) w (F i)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg a := by funext i; exact neg_add_cancel (a i)
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul u := one_smul R.Carrier u
  act_one u := by
    funext i; apply Subtype.ext; funext g
    show (u i).1 (g * 1) = (u i).1 g
    rw [mul_one]
  act_mul g h u := by
    funext i; apply Subtype.ext; funext x
    show (u i).1 (x * (g * h)) = (u i).1 (x * g * h)
    rw [mul_assoc]
  act_add g u v := rfl
  act_smul g r u := rfl

theorem hom_neg {i : Fin (n + 1)} {V W : YoungMod R n i} (f : YoungModHom V W) (v : V.Carrier) :
    f.toFun (-v) = -f.toFun v := map_neg (yAddH f) v

def PsiMap {V W : YoungModFamily R n} (φ : YoungModFamilyHom V W) : WModHom (PsiObj V) (PsiObj W) where
  toFun F := fun i => ⟨fun g => (φ i).toFun ((F i).1 g), fun j g => by
      simp only; rw [(F i).2.1 j g]; split_ifs
      · rfl
      · exact hom_neg (φ i) _, fun y g => by
      simp only; rw [(F i).2.2 y g, rhoY_apply, rhoY_apply, (φ i).map_act]⟩
  map_add F G := by
    funext i; apply Subtype.ext; funext g
    exact (φ i).map_add _ _
  map_smul r F := by
    funext i; apply Subtype.ext; funext g
    exact (φ i).map_smul _ _
  map_act w F := rfl

end Cons

section Eta
variable {R : RingData} {n : Nat}

def wInv {U V : WMod R n} (f : WModHom U V) (g : V.Carrier → U.Carrier)
    (h1 : ∀ u, g (f.toFun u) = u) (h2 : ∀ v, f.toFun (g v) = v) : WModHom V U where
  toFun := g
  map_add a b := by
    calc g (V.add a b) = g (V.add (f.toFun (g a)) (f.toFun (g b))) := by rw [h2, h2]
      _ = g (f.toFun (U.add (g a) (g b))) := by rw [f.map_add]
      _ = U.add (g a) (g b) := h1 _
  map_smul r a := by
    calc g (V.smul r a) = g (V.smul r (f.toFun (g a))) := by rw [h2]
      _ = g (f.toFun (U.smul r (g a))) := by rw [f.map_smul]
      _ = U.smul r (g a) := h1 _
  map_act w a := by
    calc g (V.act w a) = g (V.act w (f.toFun (g a))) := by rw [h2]
      _ = g (f.toFun (U.act w (g a))) := by rw [f.map_act]
      _ = U.act w (g a) := h1 _

def yInv {i : Fin (n + 1)} {U V : YoungMod R n i} (f : YoungModHom U V) (g : V.Carrier → U.Carrier)
    (h1 : ∀ u, g (f.toFun u) = u) (h2 : ∀ v, f.toFun (g v) = v) : YoungModHom V U where
  toFun := g
  map_add a b := by
    calc g (V.add a b) = g (V.add (f.toFun (g a)) (f.toFun (g b))) := by rw [h2, h2]
      _ = g (f.toFun (U.add (g a) (g b))) := by rw [f.map_add]
      _ = U.add (g a) (g b) := h1 _
  map_smul r a := by
    calc g (V.smul r a) = g (V.smul r (f.toFun (g a))) := by rw [h2]
      _ = g (f.toFun (U.smul r (g a))) := by rw [f.map_smul]
      _ = U.smul r (g a) := h1 _
  map_act w a := by
    calc g (V.act w a) = g (V.act w (f.toFun (g a))) := by rw [h2]
      _ = g (f.toFun (U.act w (g a))) := by rw [f.map_act]
      _ = U.act w (g a) := h1 _

theorem C1iter {M : Type} [AddCommGroup M] [Module R.Carrier M] (σ : Fin n → Bool)
    (f : HyperOct n → M) (hf : ∀ j g, f (signGen j * g) = if σ j then f g else -f g)
    (t : Fin n → Bool) (g : HyperOct n) : f (dd t * g) = chi R σ t • f g := by
  have key : ∀ T : Finset (Fin n), f (dd (ind T) * g) = chi R σ (ind T) • f g := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have h0 : ind (∅ : Finset (Fin n)) = fun _ => false := by funext k; simp [ind]
      rw [h0, chi_zero, dd_zero, one_mul, one_smul]
    | insert j T hj ih =>
      have h1 : ind (insert j T) = bx (fun k => decide (k = j)) (ind T) := by
        funext k; simp only [ind, bx, Finset.mem_insert]
        by_cases hk : k = j
        · subst hk; simp [hj]
        · simp [hk]
      rw [h1, ← dd_mul, mul_assoc, ← signGen_eq, hf j, ih, chi_mul, chi_single]
      cases σ j <;> simp [mul_smul]
  have ht : t = ind (Finset.univ.filter (fun k => t k = true)) := by
    funext k; simp [ind]
  rw [ht]; exact key _

theorem Pl_dd (U : WMod R n) (hh : R.Carrier) (σ t : Fin n → Bool) (x : U.Carrier) :
    Pl U hh σ (rhoW U (dd t) x) = rhoW U (dd t) (Pl U hh σ x) := by
  rw [Pl_apply, Pl_apply, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul, ← rho_mul, ← rho_mul, dd_mul, dd_mul, bx_comm]

noncomputable def srt (σ : Fin n → Bool) : Equiv.Perm (Fin n) := Classical.choose (sorter_exists σ)

theorem srt_spec (σ : Fin n → Bool) (j : Fin n) : (srt σ j).val < (cnt σ).val ↔ σ j = true :=
  Classical.choose_spec (sorter_exists σ) j

theorem pat_srt (σ : Fin n → Bool) : (fun j => pat (cnt σ) (srt σ j)) = σ := by
  funext j
  have := srt_spec σ j
  unfold pat
  cases h : σ j
  · simp only [h] at this; simp only [decide_eq_false_iff_not]; simpa using this
  · simp only [h] at this; simpa using this

def PhiF (U : WMod R n) : YoungModFamily R n := fun i => PhiObj U i

def etaComp (U : WMod R n) (hh : R.Carrier) (u : U.Carrier) (i : Fin (n + 1)) :
    HyperOct n → (PhiObj U i).Carrier :=
  fun g => ⟨Pl U hh (pat i) (rhoW U g u), P6 U hh (pat i) _⟩

theorem etaComp_mem (U : WMod R n) (hh : R.Carrier) (u : U.Carrier) (i : Fin (n + 1)) :
    etaComp U hh u i ∈ coindSub (PhiObj U i) := by
  refine ⟨fun j g => ?_, fun y g => ?_⟩
  · have e1 : Pl U hh (pat i) (rhoW U (signGen j * g) u) =
        if pat i j then Pl U hh (pat i) (rhoW U g u) else -Pl U hh (pat i) (rhoW U g u) := by
      rw [rho_mul, signGen_eq, Pl_dd, P1, chi_single]
      cases pat i j <;> simp
    by_cases hc : pat i j = true
    · rw [if_pos hc]; apply Subtype.ext
      show Pl U hh (pat i) (rhoW U (signGen j * g) u) = Pl U hh (pat i) (rhoW U g u)
      rw [e1, if_pos hc]
    · rw [if_neg hc]; apply Subtype.ext
      show Pl U hh (pat i) (rhoW U (signGen j * g) u) = -Pl U hh (pat i) (rhoW U g u)
      rw [e1, if_neg hc]
  · apply Subtype.ext
    show Pl U hh (pat i) (rhoW U (youngEmbed y * g) u) =
      rhoW U (youngEmbed y) (Pl U hh (pat i) (rhoW U g u))
    rw [rho_mul]
    unfold youngEmbed
    rw [P5, pat_young]

def etaInvF (U : WMod R n) (hh : R.Carrier) (u : U.Carrier) : (PsiObj (PhiF U)).Carrier :=
  fun i => ⟨etaComp U hh u i, etaComp_mem U hh u i⟩

noncomputable def etaToF (U : WMod R n) (F : (PsiObj (PhiF U)).Carrier) : U.Carrier :=
  ∑ σ, rhoW U (permEmbed (srt σ)⁻¹) ((F (cnt σ)).1 (permEmbed (srt σ))).1

theorem etaA (U : WMod R n) (hh : R.Carrier) (hhh : hh + hh = 1) (u : U.Carrier) :
    etaToF U (etaInvF U hh u) = u := by
  unfold etaToF etaInvF etaComp
  simp only
  have h : ∀ σ, rhoW U (permEmbed (srt σ)⁻¹)
      (Pl U hh (pat (cnt σ)) (rhoW U (permEmbed (srt σ)) u)) = Pl U hh σ u := by
    intro σ
    rw [P5, ← rho_mul, pe_inv, rho_one]
    have e : (fun k => pat (cnt σ) (((srt σ)⁻¹).symm k)) = σ := by
      funext k
      have := congrFun (pat_srt σ) k
      simpa [Equiv.Perm.inv_def] using this
    rw [e]
  simp_rw [h]
  exact P4 U hh hhh u

theorem pat_true {n : Nat} (i : Fin (n + 1)) (k : Fin n) : pat i k = true ↔ k.val < i.val := by
  simp [pat]

theorem term_eig (U : WMod R n) (G : (PsiObj (PhiF U)).Carrier) (σ : Fin n → Bool) :
    Eig U σ (rhoW U (permEmbed (srt σ)⁻¹) ((G (cnt σ)).1 (permEmbed (srt σ))).1) := by
  have h0 : Eig U (pat (cnt σ)) ((G (cnt σ)).1 (permEmbed (srt σ))).1 :=
    ((G (cnt σ)).1 (permEmbed (srt σ))).2
  have := P7 U _ (srt σ)⁻¹ _ h0
  have e : (fun k => pat (cnt σ) (((srt σ)⁻¹).symm k)) = σ := by
    funext k
    have := congrFun (pat_srt σ) k
    simpa [Equiv.Perm.inv_def] using this
  rw [e] at this
  exact this

theorem Pl_etaTo (U : WMod R n) (hh : R.Carrier) (hhh : hh + hh = 1)
    (G : (PsiObj (PhiF U)).Carrier) (τ : Fin n → Bool) :
    Pl U hh τ (etaToF U G) = rhoW U (permEmbed (srt τ)⁻¹) ((G (cnt τ)).1 (permEmbed (srt τ))).1 := by
  unfold etaToF
  rw [map_sum]
  simp_rw [P3 U hh hhh _ _ _ (term_eig U G _)]
  simp

theorem etaInj (U : WMod R n) (hh : R.Carrier) (hhh : hh + hh = 1)
    (F F' : (PsiObj (PhiF U)).Carrier) (h : etaToF U F = etaToF U F') : F = F' := by
  have step1 : ∀ τ, ((F (cnt τ)).1 (permEmbed (srt τ))).1 = ((F' (cnt τ)).1 (permEmbed (srt τ))).1 := by
    intro τ
    have h1 := congrArg (Pl U hh τ) h
    rw [Pl_etaTo U hh hhh, Pl_etaTo U hh hhh] at h1
    have h2 := congrArg (rhoW U (permEmbed (srt τ))) h1
    rwa [← rho_mul, ← rho_mul, pe_inv', rho_one, rho_one] at h2
  have step1' : ∀ τ j, cnt τ = j → (F j).1 (permEmbed (srt τ)) = (F' j).1 (permEmbed (srt τ)) := by
    intro τ j hj; subst hj; exact Subtype.ext (step1 τ)
  have step2 : ∀ i π, (F i).1 (permEmbed π) = (F' i).1 (permEmbed π) := by
    intro i π
    have hc : cnt (fun k => pat i (π k)) = i := by rw [cnt_perm, cnt_pat]
    have hs := srt_spec (fun k => pat i (π k))
    rw [hc] at hs
    obtain ⟨y, hy⟩ := young_exists (i := i) (π * (srt (fun k => pat i (π k)))⁻¹) (by
      intro k
      have := hs ((srt (fun k => pat i (π k)))⁻¹ k)
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
      rw [pat_true] at this
      rw [Equiv.Perm.mul_apply]
      simp only [Equiv.Perm.inv_def]
      exact this.symm)
    have hg : permEmbed π = youngEmbed y * permEmbed (srt (fun k => pat i (π k))) := by
      unfold youngEmbed; rw [hy, pe_mul]; simp
    rw [hg, (F i).2.2 y, (F' i).2.2 y, step1' _ i hc]
  funext i; apply Subtype.ext; funext g
  rw [decomp g, C1iter (R := R) _ (F i).1 (F i).2.1, C1iter (R := R) _ (F' i).1 (F' i).2.1, step2]

theorem etaB (U : WMod R n) (hh : R.Carrier) (hhh : hh + hh = 1) (F : (PsiObj (PhiF U)).Carrier) :
    etaInvF U hh (etaToF U F) = F :=
  etaInj U hh hhh _ _ (etaA U hh hhh _)

def etaInv (U : WMod R n) (hh : R.Carrier) : WModHom U (PsiObj (PhiF U)) where
  toFun := etaInvF U hh
  map_add a b := by
    funext i; apply Subtype.ext; funext g; apply Subtype.ext
    show Pl U hh (pat i) (rhoW U g (a + b)) = Pl U hh (pat i) (rhoW U g a) + Pl U hh (pat i) (rhoW U g b)
    rw [map_add, map_add]
  map_smul r a := by
    funext i; apply Subtype.ext; funext g; apply Subtype.ext
    show Pl U hh (pat i) (rhoW U g (r • a)) = r • Pl U hh (pat i) (rhoW U g a)
    rw [map_smul, map_smul]
  map_act w a := by
    funext i; apply Subtype.ext; funext g; apply Subtype.ext
    show Pl U hh (pat i) (rhoW U g (rhoW U w a)) = Pl U hh (pat i) (rhoW U (g * w) a)
    rw [rho_mul]

noncomputable def etaTo (U : WMod R n) (hh : R.Carrier) (hhh : hh + hh = 1) :
    WModHom (PsiObj (PhiF U)) U :=
  wInv (etaInv U hh) (etaToF U) (etaA U hh hhh) (etaB U hh hhh)

theorem hom_Pl {U V : WMod R n} (f : WModHom U V) (hh : R.Carrier) (σ : Fin n → Bool) (u : U.Carrier) :
    f.toFun (Pl U hh σ u) = Pl V hh σ (f.toFun u) := by
  rw [Pl_apply, Pl_apply]
  rw [show f.toFun (hh ^ n • ∑ t, chi R σ t • rhoW U (dd t) u) =
    hh ^ n • f.toFun (∑ t, chi R σ t • rhoW U (dd t) u) from f.map_smul _ _]
  congr 1
  rw [show f.toFun = wAddH f from rfl, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  show f.toFun (chi R σ t • rhoW U (dd t) u) = _
  rw [show f.toFun (chi R σ t • rhoW U (dd t) u) = chi R σ t • f.toFun (rhoW U (dd t) u) from
    f.map_smul _ _, rhoW_apply, f.map_act]; rfl

theorem etaInv_nat {U V : WMod R n} (f : WModHom U V) (hh : R.Carrier) (u : U.Carrier) :
    (PsiMap (PhiMap f)).toFun (etaInvF U hh u) = etaInvF V hh (f.toFun u) := by
  funext i; apply Subtype.ext; funext g; apply Subtype.ext
  show f.toFun (Pl U hh (pat i) (rhoW U g u)) = Pl V hh (pat i) (rhoW V g (f.toFun u))
  rw [hom_Pl, rhoW_apply, f.map_act]; rfl

end Eta

section Eps
variable {R : RingData} {n : Nat}

def Blk {n : Nat} (i : Fin (n + 1)) (g : HyperOct n) : Prop := ∀ k, (g.perm k).val < i.val ↔ k.val < i.val

noncomputable def ych {i : Fin (n + 1)} (g : HyperOct n) (hB : Blk i g) : YoungGroup n i :=
  Classical.choose (young_exists g.perm hB)

theorem ych_spec {i : Fin (n + 1)} (g : HyperOct n) (hB : Blk i g) :
    youngPerm (ych g hB) = g.perm :=
  Classical.choose_spec (young_exists g.perm hB)

theorem ych_eq {i : Fin (n + 1)} (g : HyperOct n) (hB : Blk i g) (y : YoungGroup n i)
    (hy : youngPerm y = g.perm) : ych g hB = y :=
  youngPerm_inj _ _ (by rw [ych_spec, hy])

open Classical in
noncomputable def Fv {i : Fin (n + 1)} (W : YoungMod R n i) (v : W.Carrier) : HyperOct n → W.Carrier :=
  fun g => if hB : Blk i g then chi R (pat i) g.sgn • W.act (ych g hB) v else 0

theorem mul_signGen (g : HyperOct n) (k : Fin n) : g * signGen k = signGen (g.perm k) * g := by
  apply hyper_ext
  · funext m
    show xor (g.sgn m) (decide (g.perm.symm m = k)) = xor (decide (m = g.perm k)) (g.sgn m)
    have : decide (g.perm.symm m = k) = decide (m = g.perm k) := by
      simp [Equiv.symm_apply_eq]
    rw [this, Bool.xor_comm]
  · rfl

theorem Fv_mem {i : Fin (n + 1)} (W : YoungMod R n i) (v : W.Carrier) : Fv W v ∈ coindSub W := by
  refine ⟨fun j g => ?_, fun y g => ?_⟩
  · have hp : (signGen j * g).perm = g.perm := rfl
    have hs : (signGen j * g).sgn = bx (fun k => decide (k = j)) g.sgn := rfl
    have hb : Blk i (signGen j * g) ↔ Blk i g := by unfold Blk; rw [hp]
    unfold Fv
    by_cases hB : Blk i g
    · rw [dif_pos hB, dif_pos (hb.mpr hB)]
      have hc : ych (signGen j * g) (hb.mpr hB) = ych g hB :=
        ych_eq _ _ _ (by rw [ych_spec]; rfl)
      rw [hc, hs, chi_mul, chi_single]
      cases pat i j <;> simp [mul_smul]
    · rw [dif_neg hB, dif_neg (fun h => hB (hb.mp h))]
      simp
  · have hp : (youngEmbed y * g).perm = youngPerm y * g.perm := rfl
    have hs : (youngEmbed y * g).sgn = fun k => g.sgn ((youngPerm y).symm k) := by
      funext k
      show xor false (g.sgn ((youngPerm y).symm k)) = g.sgn ((youngPerm y).symm k)
      simp
    have hb : Blk i (youngEmbed y * g) ↔ Blk i g := by
      unfold Blk; rw [hp]
      constructor
      · intro h k; rw [← h k, Equiv.Perm.mul_apply, young_pres]
      · intro h k; rw [Equiv.Perm.mul_apply, young_pres, h k]
    unfold Fv
    by_cases hB : Blk i g
    · rw [dif_pos hB, dif_pos (hb.mpr hB)]
      have hc : ych (youngEmbed y * g) (hb.mpr hB) = youngMul y (ych g hB) :=
        ych_eq _ _ _ (by rw [youngPerm_mul, ych_spec]; rfl)
      have hx : chi R (pat i) (youngEmbed y * g).sgn = chi R (pat i) g.sgn := by
        rw [hs]
        have := chi_perm R (pat i) g.sgn (youngPerm y)
        rw [pat_young] at this
        exact this
      rw [hc, hx, rhoY_apply, W.act_mul]
      exact (W.act_smul _ _ _).symm
    · rw [dif_neg hB, dif_neg (fun h => hB (hb.mp h))]
      simp

theorem coind_sign {i : Fin (n + 1)} (W : YoungMod R n i) (f : ↥(coindSub W)) (k : Fin n)
    (g : HyperOct n) : (coindAct W (signGen k) f).1 g =
      if pat i (g.perm k) then f.1 g else -f.1 g := by
  show f.1 (g * signGen k) = _
  rw [mul_signGen, f.2.1]

theorem eq_zero_of_neg {M : Type} [AddCommGroup M] [Module R.Carrier M] (hh : R.Carrier)
    (hhh : hh + hh = 1) (x : M) (h : x = -x) : x = 0 := by
  have h2 : x + x = 0 := by
    calc x + x = x + -x := by rw [← h]
      _ = 0 := add_neg_cancel x
  calc x = (1 : R.Carrier) • x := (one_smul _ x).symm
    _ = (hh + hh) • x := by rw [hhh]
    _ = hh • (x + x) := by rw [add_smul, smul_add]
    _ = 0 := by rw [h2, smul_zero]

noncomputable def epsEl {i : Fin (n + 1)} (V : YoungModFamily R n) (v : (V i).Carrier) : (PsiObj V).Carrier :=
  Pi.single i ⟨Fv (V i) v, Fv_mem (V i) v⟩

theorem epsEl_eig {i : Fin (n + 1)} (V : YoungModFamily R n) (v : (V i).Carrier) :
    Eig (PsiObj V) (pat i) (epsEl V v) := by
  intro k
  by_cases hc : pat i k = true
  · rw [if_pos hc]
    funext j
    by_cases hj : j = i
    · subst hj
      apply Subtype.ext; funext g
      show (coindAct (V j) (signGen k) (epsEl V v j)).1 g = (epsEl V v j).1 g
      rw [coind_sign]
      unfold epsEl; rw [Pi.single_eq_same]
      show (if pat j (g.perm k) then Fv (V j) v g else -Fv (V j) v g) = Fv (V j) v g
      by_cases hB : Blk j g
      · have : pat j (g.perm k) = pat j k := by
          unfold pat; simp [hB k]
        rw [this, if_pos hc]
      · have h0 : Fv (V j) v g = 0 := by unfold Fv; rw [dif_neg hB]
        rw [h0]; simp
    · apply Subtype.ext; funext g
      show (coindAct (V j) (signGen k) (epsEl V v j)).1 g = (epsEl V v j).1 g
      unfold epsEl; rw [Pi.single_eq_of_ne hj]; rfl
  · rw [if_neg hc]
    funext j
    by_cases hj : j = i
    · subst hj
      apply Subtype.ext; funext g
      show (coindAct (V j) (signGen k) (epsEl V v j)).1 g = -(epsEl V v j).1 g
      rw [coind_sign]
      unfold epsEl; rw [Pi.single_eq_same]
      show (if pat j (g.perm k) then Fv (V j) v g else -Fv (V j) v g) = -Fv (V j) v g
      by_cases hB : Blk j g
      · have : pat j (g.perm k) = pat j k := by
          unfold pat; simp [hB k]
        rw [this, if_neg hc]
      · have h0 : Fv (V j) v g = 0 := by unfold Fv; rw [dif_neg hB]
        rw [h0]; simp
    · apply Subtype.ext; funext g
      show (coindAct (V j) (signGen k) (epsEl V v j)).1 g = -(epsEl V v j).1 g
      unfold epsEl; rw [Pi.single_eq_of_ne hj]
      show (0 : (V j).Carrier) = -0
      simp

theorem mack1 {j : Fin (n + 1)} (W : YoungMod R n j) (hh : R.Carrier) (hhh : hh + hh = 1)
    (f : ↥(coindSub W)) (σ : Fin n → Bool)
    (hf : ∀ k g, (coindAct W (signGen k) f).1 g = if σ k then f.1 g else -f.1 g)
    (g : HyperOct n) (hg : f.1 g ≠ 0) : ∀ k, pat j (g.perm k) = σ k := by
  intro k
  have h := hf k g
  rw [coind_sign] at h
  by_contra hne
  apply hg
  apply eq_zero_of_neg hh hhh
  cases h1 : pat j (g.perm k) <;> cases h2 : σ k <;> rw [h1, h2] at h
  · exact absurd (h1.trans h2.symm) hne
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h.symm
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h
  · exact absurd (h1.trans h2.symm) hne

theorem mack2 (V : YoungModFamily R n) (hh : R.Carrier) (hhh : hh + hh = 1) (i : Fin (n + 1))
    (F : (PsiObj V).Carrier) (hF : Eig (PsiObj V) (pat i) F) (j : Fin (n + 1)) (g : HyperOct n)
    (hg : (F j).1 g ≠ 0) : j = i ∧ Blk i g := by
  have hf : ∀ k g, (coindAct (V j) (signGen k) (F j)).1 g =
      if pat i k then (F j).1 g else -(F j).1 g := by
    intro k g'
    have h := congrFun (hF k) j
    by_cases hc : pat i k = true
    · rw [if_pos hc] at h ⊢
      exact congrFun (congrArg Subtype.val h) g'
    · rw [if_neg hc] at h ⊢
      exact congrFun (congrArg Subtype.val h) g'
  have hm := mack1 (V j) hh hhh (F j) (pat i) hf g hg
  have hji : j = i := by
    have e1 : cnt (fun k => pat j (g.perm k)) = j := by rw [cnt_perm, cnt_pat]
    have e2 : (fun k => pat j (g.perm k)) = pat i := funext hm
    rw [e2, cnt_pat] at e1
    exact e1.symm
  subst hji
  refine ⟨rfl, fun k => ?_⟩
  rw [← pat_true, ← pat_true, hm k]

theorem mack3 (V : YoungModFamily R n) (hh : R.Carrier) (hhh : hh + hh = 1) (i : Fin (n + 1))
    (F : (PsiObj V).Carrier) (hF : Eig (PsiObj V) (pat i) F) : epsEl V ((F i).1 1) = F := by
  funext j
  by_cases hj : j = i
  · subst hj
    unfold epsEl
    rw [Pi.single_eq_same]
    apply Subtype.ext
    funext g
    show Fv (V j) ((F j).1 1) g = (F j).1 g
    unfold Fv
    by_cases hB : Blk j g
    · rw [dif_pos hB]
      have hg : g = dd g.sgn * (youngEmbed (ych g hB) * 1) := by
        rw [mul_one]
        unfold youngEmbed
        rw [ych_spec]
        exact decomp g
      conv_rhs => rw [hg]
      rw [C1iter (R := R) _ (F j).1 (F j).2.1, (F j).2.2]
      rfl
    · rw [dif_neg hB]
      by_contra hne
      exact hB (mack2 V hh hhh j F hF j g (Ne.symm hne)).2
  · unfold epsEl
    rw [Pi.single_eq_of_ne hj]
    apply Subtype.ext
    funext g
    show (0 : (V j).Carrier) = (F j).1 g
    by_contra hne
    exact hj (mack2 V hh hhh i F hF j g (Ne.symm hne)).1

theorem Fv_one {i : Fin (n + 1)} (W : YoungMod R n i) (v : W.Carrier) : Fv W v 1 = v := by
  have hB : Blk i (1 : HyperOct n) := fun k => Iff.rfl
  unfold Fv
  rw [dif_pos hB]
  have hc : ych (1 : HyperOct n) hB = youngOne n i := ych_eq _ _ _ (by rw [youngPerm_one]; rfl)
  rw [hc]
  show chi R (pat i) (fun _ => false) • W.act (youngOne n i) v = v
  rw [chi_zero, W.act_one, one_smul]

def PsiF (V : YoungModFamily R n) : WMod R n := PsiObj V

def epsInvF (V : YoungModFamily R n) (i : Fin (n + 1)) (x : (PhiF (PsiF V) i).Carrier) :
    (V i).Carrier := ((x.1 i).1 1)

noncomputable def epsToF (V : YoungModFamily R n) (i : Fin (n + 1)) (v : (V i).Carrier) :
    (PhiF (PsiF V) i).Carrier := ⟨epsEl V v, epsEl_eig V v⟩

def epsInv (V : YoungModFamily R n) : YoungModFamilyHom (PhiF (PsiF V)) V := fun i =>
  { toFun := epsInvF V i
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
    map_act := fun y x => by
      show (x.1 i).1 (1 * youngEmbed y) = (V i).act y ((x.1 i).1 1)
      rw [one_mul, ← mul_one (youngEmbed y), (x.1 i).2.2 y 1]
      rfl }

theorem epsA (V : YoungModFamily R n) (i : Fin (n + 1)) (v : (V i).Carrier) :
    epsInvF V i (epsToF V i v) = v := by
  show (epsEl V v i).1 1 = v
  unfold epsEl
  rw [Pi.single_eq_same]
  exact Fv_one (V i) v

theorem epsB (V : YoungModFamily R n) (hh : R.Carrier) (hhh : hh + hh = 1) (i : Fin (n + 1))
    (x : (PhiF (PsiF V) i).Carrier) : epsToF V i (epsInvF V i x) = x :=
  Subtype.ext (mack3 V hh hhh i x.1 x.2)

noncomputable def epsTo (V : YoungModFamily R n) (hh : R.Carrier) (hhh : hh + hh = 1) :
    YoungModFamilyHom V (PhiF (PsiF V)) := fun i =>
  yInv (epsInv V i) (epsToF V i) (epsB V hh hhh i) (epsA V i)

end Eps

section Fin1
variable {R : RingData} {n : Nat}

def PhiMapF {U V : WMod R n} (f : WModHom U V) : YoungModFamilyHom (PhiF U) (PhiF V) := PhiMap f

def PsiMapF {V W : YoungModFamily R n} (φ : YoungModFamilyHom V W) : WModHom (PsiF V) (PsiF W) :=
  PsiMap φ

theorem famHom_ext {U V : YoungModFamily R n} (f g : YoungModFamilyHom U V)
    (h : ∀ i u, (f i).toFun u = (g i).toFun u) : f = g := by
  funext i; exact yHom_ext _ _ (h i)

theorem part1 (R : RingData) (hR : HasHalf R) (n : Nat) :
      ∃ (ΦObj : WMod R n → YoungModFamily R n)
        (ΦMap : ∀ {U V : WMod R n}, WModHom U V → YoungModFamilyHom (ΦObj U) (ΦObj V))
        (ΨObj : YoungModFamily R n → WMod R n)
        (ΨMap : ∀ {V W : YoungModFamily R n}, YoungModFamilyHom V W → WModHom (ΨObj V) (ΨObj W))
        (ηTo : ∀ U, WModHom (ΨObj (ΦObj U)) U)
        (ηInv : ∀ U, WModHom U (ΨObj (ΦObj U)))
        (εTo : ∀ V, YoungModFamilyHom V (ΦObj (ΨObj V)))
        (εInv : ∀ V, YoungModFamilyHom (ΦObj (ΨObj V)) V),
        IsEigenspaceFunctor ΦObj ΦMap ∧
        (∀ U, ΦMap (wModHomId U) = youngFamHomId (ΦObj U)) ∧
        (∀ U V W (f : WModHom V W) (g : WModHom U V),
          ΦMap (wModHomComp f g) = youngFamHomComp (ΦMap f) (ΦMap g)) ∧
        (∀ V, ΨMap (youngFamHomId V) = wModHomId (ΨObj V)) ∧
        (∀ U V W (f : YoungModFamilyHom V W) (g : YoungModFamilyHom U V),
          ΨMap (youngFamHomComp f g) = wModHomComp (ΨMap f) (ΨMap g)) ∧
        (∀ U, wModHomComp (ηInv U) (ηTo U) = wModHomId (ΨObj (ΦObj U))) ∧
        (∀ U, wModHomComp (ηTo U) (ηInv U) = wModHomId U) ∧
        (∀ U V (f : WModHom U V),
          wModHomComp f (ηTo U) = wModHomComp (ηTo V) (ΨMap (ΦMap f))) ∧
        (∀ V, youngFamHomComp (εInv V) (εTo V) = youngFamHomId V) ∧
        (∀ V, youngFamHomComp (εTo V) (εInv V) = youngFamHomId (ΦObj (ΨObj V))) ∧
        (∀ V W (g : YoungModFamilyHom V W),
          youngFamHomComp (ΦMap (ΨMap g)) (εTo V) = youngFamHomComp (εTo W) g) := by
  obtain ⟨hh, hhh⟩ := hR
  have hhh' : hh + hh = 1 := hhh
  refine ⟨PhiF, PhiMapF, PsiF, PsiMapF, fun U => etaTo U hh hhh', fun U => etaInv U hh,
    fun V => epsTo V hh hhh', fun V => epsInv V, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun U i u => u.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro U i u; exact (isEig_iff U u.1).mpr u.2
    · intro U i u v h; exact Subtype.ext h
    · intro U i x hx; exact ⟨⟨x, (isEig_iff U x).mp hx⟩, rfl⟩
    · intro U i u v; rfl
    · intro U i r u; rfl
    · intro U i g u; rfl
    · intro U V f i u; rfl
  · intro U; exact famHom_ext _ _ (fun i u => rfl)
  · intro U V W f g; exact famHom_ext _ _ (fun i u => rfl)
  · intro V; exact wHom_ext _ _ (fun F => rfl)
  · intro U V W f g; exact wHom_ext _ _ (fun F => rfl)
  · intro U; exact wHom_ext _ _ (fun F => etaB U hh hhh' F)
  · intro U; exact wHom_ext _ _ (fun u => etaA U hh hhh' u)
  · intro U V f
    apply wHom_ext
    intro F
    show f.toFun (etaToF U F) = etaToF V ((PsiMap (PhiMap f)).toFun F)
    conv_rhs => rw [← etaB U hh hhh' F]
    rw [etaInv_nat, etaA V hh hhh']
  · intro V; exact famHom_ext _ _ (fun i v => epsA V i v)
  · intro V; exact famHom_ext _ _ (fun i x => epsB V hh hhh' i x)
  · intro V W g
    apply famHom_ext
    intro i v
    show (PhiMap (PsiMap g) i).toFun (epsToF V i v) = epsToF W i ((g i).toFun v)
    rw [← epsB W hh hhh' i ((PhiMap (PsiMap g) i).toFun (epsToF V i v))]
    congr 1
    show (g i).toFun (epsInvF V i (epsToF V i v)) = (g i).toFun v
    rw [epsA]

end Fin1

end X157W5A


namespace X157W5B

theorem part2 : HasHalf F3Ring ∧
      (∀ u : NatRepW2.Carrier, IsEigenspaceElem NatRepW2 ⟨0, by decide⟩ u → u = NatRepW2.zero) ∧
      (∃ u : NatRepW2.Carrier, IsEigenspaceElem NatRepW2 ⟨1, by decide⟩ u ∧ u ≠ NatRepW2.zero) ∧
      (∀ u : NatRepW2.Carrier, IsEigenspaceElem NatRepW2 ⟨2, by decide⟩ u → u = NatRepW2.zero) := by
  have hz : ∀ x : Fin 3, x = f3Neg x → x = ⟨0, by decide⟩ := by decide
  refine ⟨⟨⟨2, by decide⟩, ?_⟩, ?_, ?_, ?_⟩
  · show f3Add ⟨2, by decide⟩ ⟨2, by decide⟩ = ⟨1, by decide⟩
    decide
  · intro u hu
    have h0 : u ⟨0, by decide⟩ = f3Neg (u ⟨0, by decide⟩) :=
      congrFun (hu ⟨1, by decide⟩) ⟨0, by decide⟩
    have h1 : u ⟨1, by decide⟩ = f3Neg (u ⟨1, by decide⟩) :=
      congrFun (hu ⟨0, by decide⟩) ⟨1, by decide⟩
    funext k
    fin_cases k
    · exact hz _ h0
    · exact hz _ h1
  · refine ⟨fun k => if k.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩, ?_, ?_⟩
    · intro j
      funext k
      fin_cases j <;> fin_cases k <;> rfl
    · intro h
      have h1 : (⟨1, by decide⟩ : Fin 3) = ⟨0, by decide⟩ := congrFun h ⟨1, by decide⟩
      exact absurd h1 (by decide)
  · intro u hu
    have h0 : f3Neg (u ⟨0, by decide⟩) = u ⟨0, by decide⟩ :=
      congrFun (hu ⟨0, by decide⟩) ⟨0, by decide⟩
    have h1 : f3Neg (u ⟨1, by decide⟩) = u ⟨1, by decide⟩ :=
      congrFun (hu ⟨1, by decide⟩) ⟨1, by decide⟩
    funext k
    fin_cases k
    · exact hz _ h0.symm
    · exact hz _ h1.symm

theorem part3 : ¬ HasHalf F2Ring ∧
      ∃ x : RegRepW1.Carrier,
        ¬ ∃ u0 u1 : RegRepW1.Carrier,
          IsEigenspaceElem RegRepW1 ⟨1, by decide⟩ u0 ∧
          IsEigenspaceElem RegRepW1 ⟨0, by decide⟩ u1 ∧
          RegRepW1.add u0 u1 = x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hh⟩
    have key : ∀ x : Fin 2, f2Add x x ≠ ⟨1, by decide⟩ := by decide
    exact key h hh
  · refine ⟨fun k => if k.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩, ?_⟩
    rintro ⟨u0, u1, h0, h1, hs⟩
    change Fin 2 → Fin 2 at u0 u1
    have a0 : u0 ⟨1, by decide⟩ = u0 ⟨0, by decide⟩ :=
      congrFun (h0 ⟨0, by decide⟩) ⟨0, by decide⟩
    have a1 : u1 ⟨1, by decide⟩ = u1 ⟨0, by decide⟩ :=
      congrFun (h1 ⟨0, by decide⟩) ⟨0, by decide⟩
    have s0 : f2Add (u0 ⟨0, by decide⟩) (u1 ⟨0, by decide⟩) = ⟨1, by decide⟩ :=
      congrFun hs ⟨0, by decide⟩
    have s1 : f2Add (u0 ⟨1, by decide⟩) (u1 ⟨1, by decide⟩) = ⟨0, by decide⟩ :=
      congrFun hs ⟨1, by decide⟩
    rw [a0, a1, s0] at s1
    exact absurd s1 (by decide)

end X157W5B

theorem OMA.solution : type_of% @OMA.S_mo_478794.main :=
  ⟨fun R hR n => X157W5A.part1 R hR n, X157W5B.part2, X157W5B.part3⟩
