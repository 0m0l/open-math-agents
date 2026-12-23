import OMAStatements.S_mo_257270
import Mathlib

-- Credit: @pankajarm
-- Proof: concrete model of D_n on finitely supported coefficient functions, transport of
-- every abstract D_n onto it via coefficients, simplicity via commutators with coordinates,
-- Euclidean division for n = 1, and lexicographic leading terms for n >= 2.

open OMA.S_mo_257270 (Field0 DiffField DiffOpAlgebra finSum finProd diffMonomial RingDeriv
  TwoSidedIdeal LeftIdeal KVecSpace IntegrableConn IsCompatibleDMod inTwoGenDerivIdeal)

namespace OMA.P257270

section ringinst
variable (R : OMA.S_mo_257270.Ring)

theorem r_add_zero (a : R.Carrier) : R.add a R.zero = a := by rw [R.add_comm, R.zero_add]

theorem r_add_left_cancel {a b c : R.Carrier} (h : R.add a b = R.add a c) : b = c := by
  have := congrArg (R.add (R.neg a)) h
  rwa [← R.add_assoc, ← R.add_assoc, R.add_comm (R.neg a) a, R.add_neg, R.zero_add,
    R.zero_add] at this

theorem r_mul_zero (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h : R.add (R.mul a R.zero) (R.mul a R.zero) = R.add (R.mul a R.zero) R.zero := by
    rw [← R.left_distrib, R.zero_add, r_add_zero]
  exact r_add_left_cancel R h

theorem r_zero_mul (a : R.Carrier) : R.mul R.zero a = R.zero := by
  have h : R.add (R.mul R.zero a) (R.mul R.zero a) = R.add (R.mul R.zero a) R.zero := by
    rw [← R.right_distrib, R.zero_add, r_add_zero]
  exact r_add_left_cancel R h

/-- The custom ring as a Mathlib ring. -/
instance instRing : _root_.Ring R.Carrier where
  zero := R.zero
  one := R.one
  add := R.add
  neg := R.neg
  mul := R.mul
  sub a b := R.add a (R.neg b)
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := r_add_zero R
  add_comm := R.add_comm
  neg_add_cancel a := by
    show R.add (R.neg a) a = R.zero
    rw [R.add_comm, R.add_neg]
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  left_distrib := R.left_distrib
  right_distrib := R.right_distrib
  zero_mul := r_zero_mul R
  mul_zero := r_mul_zero R
  nsmul := @nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec _ ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  sub_eq_add_neg _ _ := rfl

theorem r_add (a b : R.Carrier) : R.add a b = a + b := rfl
theorem r_mul (a b : R.Carrier) : R.mul a b = a * b := rfl
theorem r_neg (a : R.Carrier) : R.neg a = -a := rfl
theorem r_zero : R.zero = (0 : R.Carrier) := rfl
theorem r_one : R.one = (1 : R.Carrier) := rfl
theorem r_sub (a b : R.Carrier) : R.sub a b = a - b := rfl

theorem r_pow (a : R.Carrier) : ∀ k, R.pow a k = a ^ k
  | 0 => by rw [pow_zero]; rfl
  | k + 1 => by
    rw [pow_succ']
    show R.mul a (R.pow a k) = _
    rw [r_pow a k]; rfl

theorem r_ofNat : ∀ k, R.ofNat k = (k : R.Carrier)
  | 0 => by rw [Nat.cast_zero]; rfl
  | k + 1 => by
    rw [Nat.cast_succ]
    show R.add (R.ofNat k) R.one = _
    rw [r_ofNat k]; rfl

theorem r_finProd : ∀ {k : Nat} (f : Fin k → R.Carrier), finProd R f = (List.ofFn f).prod
  | 0, _ => rfl
  | k + 1, f => by
    rw [List.ofFn_succ', List.prod_concat]
    show R.mul (finProd R (fun i => f i.castSucc)) (f (Fin.last _)) = _
    rw [r_finProd]; rfl

theorem r_finSum : ∀ {k : Nat} (f : Fin k → R.Carrier), finSum R f = ∑ i, f i
  | 0, _ => by simp; rfl
  | k + 1, f => by
    rw [Fin.sum_univ_castSucc]
    show R.add (finSum R (fun i => f i.castSucc)) (f (Fin.last _)) = _
    rw [r_finSum]; rfl

end ringinst

section fieldinst
variable (F : Field0)

open Classical in
noncomputable instance instField : _root_.Field F.toRing.Carrier :=
  { instRing F.toRing with
    mul_comm := F.mul_comm
    inv := fun a => if a = F.toRing.zero then F.toRing.zero else F.inv a
    exists_pair_ne := ⟨F.toRing.zero, F.toRing.one, F.zero_ne_one⟩
    mul_inv_cancel := fun a ha => by
      show F.toRing.mul a (if a = F.toRing.zero then F.toRing.zero else F.inv a) = F.toRing.one
      rw [if_neg (show ¬ a = F.toRing.zero from ha)]; exact F.mul_inv_cancel a ha
    inv_zero := by
      show (if F.toRing.zero = F.toRing.zero then F.toRing.zero else F.inv F.toRing.zero) = _
      rw [if_pos rfl]; rfl
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

instance instCharZero : CharZero F.toRing.Carrier := by
  apply charZero_of_inj_zero
  intro m hm
  by_contra h
  exact F.char_zero m h (by rw [r_ofNat]; exact hm)

end fieldinst

/-- exponent unit vector -/
abbrev ev {n : Nat} (i : Fin n) : Fin n → ℕ := Pi.single i 1

theorem fin_induct {n : Nat} {P : (Fin n → ℕ) → Prop} (h0 : P 0)
    (hs : ∀ β i, P β → P (β + ev i)) : ∀ β, P β := by
  intro β
  induction h : ∑ i, β i generalizing β with
  | zero =>
    have : β = 0 := by
      funext i
      exact (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ _)
    subst this; exact h0
  | succ s ih =>
    obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
      by_contra hc
      push Not at hc
      simp [hc] at h
    have hb : β = (β - ev i) + ev i := by
      funext k
      by_cases hk : k = i
      · subst hk; simp; omega
      · simp [hk]
    obtain ⟨γ, hγ⟩ : ∃ γ, γ = β - ev i := ⟨_, rfl⟩
    rw [← hγ] at hb
    rw [hb]
    apply hs
    apply ih
    have h2 := congrArg (fun γ => ∑ k, γ k) hb
    simp only [Pi.add_apply, Finset.sum_add_distrib] at h2
    rw [Finset.sum_pi_single'] at h2
    simp only [Finset.mem_univ, if_true] at h2
    omega

section mono
variable {M : Type*} [Monoid M]

/-- generic monomial in commuting elements -/
def mono {n : Nat} (g : Fin n → M) (α : Fin n → ℕ) : M := (List.ofFn fun i => g i ^ α i).prod

theorem mono_zero {n : Nat} (g : Fin n → M) : mono g 0 = 1 := by
  simp [mono]

theorem mono_add_ev : ∀ {n : Nat} (g : Fin n → M) (hc : ∀ i j, Commute (g i) (g j))
    (α : Fin n → ℕ) (j : Fin n), mono g (α + ev j) = g j * mono g α
  | 0, _, _, _, j => j.elim0
  | n + 1, g, hc, α, j => by
    unfold mono
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    induction j using Fin.cases with
    | zero =>
      have h1 : (fun i : Fin n => g i.succ ^ (α + ev (0 : Fin (n + 1))) i.succ) =
          (fun i : Fin n => g i.succ ^ α i.succ) := by
        funext i; simp [Pi.single_apply, Fin.succ_ne_zero]
      rw [h1]
      simp [pow_succ', mul_assoc]
    | succ j =>
      have h1 : (fun i : Fin n => g i.succ ^ (α + ev j.succ) i.succ) =
          (fun i : Fin n => (fun k : Fin n => g k.succ) i ^ ((fun k : Fin n => α k.succ) + ev j) i) := by
        funext i; simp [Pi.single_apply]
      have h2 := mono_add_ev (fun k : Fin n => g k.succ) (fun a b => hc _ _) (fun k : Fin n => α k.succ) j
      unfold mono at h2
      rw [h1, h2]
      have h3 : (α + ev j.succ) 0 = α 0 := by simp [Pi.single_apply, (Fin.succ_ne_zero j).symm]
      rw [h3, ← mul_assoc, ← mul_assoc, ((hc 0 j.succ).pow_left (α 0)).eq]

theorem mono_commute {n : Nat} (g : Fin n → M) (hc : ∀ i j, Commute (g i) (g j))
    (α : Fin n → ℕ) (j : Fin n) : Commute (g j) (mono g α) := by
  unfold mono
  apply Commute.list_prod_right
  intro b hb
  rw [List.mem_ofFn] at hb
  obtain ⟨i, rfl⟩ := hb
  exact (hc j i).pow_right _

end mono

end OMA.P257270

namespace OMA.P257270

abbrev KC {n : Nat} (K : DiffField n) := K.field.toRing.Carrier

section deriv
variable {n : Nat} (K : DiffField n)

def dd (i : Fin n) (a : KC K) : KC K := (K.deriv i).toFun a

theorem dd_add (i : Fin n) (a b : KC K) : dd K i (a + b) = dd K i a + dd K i b :=
  (K.deriv i).map_add a b

theorem dd_mul (i : Fin n) (a b : KC K) : dd K i (a * b) = dd K i a * b + a * dd K i b :=
  (K.deriv i).map_mul a b

theorem dd_zero (i : Fin n) : dd K i 0 = 0 := by
  have h := dd_add K i 0 0
  rw [add_zero] at h
  exact (left_eq_add.mp h)

theorem dd_one (i : Fin n) : dd K i 1 = 0 := by
  have h := dd_mul K i 1 1
  rw [mul_one, one_mul, mul_one] at h
  exact (left_eq_add.mp h)

theorem dd_natCast (i : Fin n) : ∀ m : ℕ, dd K i (m : KC K) = 0
  | 0 => by rw [Nat.cast_zero]; exact dd_zero K i
  | m + 1 => by rw [Nat.cast_succ, dd_add, dd_natCast i m, dd_one, add_zero]

theorem dd_coord (i j : Fin n) : dd K i (K.coord j) = if i = j then 1 else 0 :=
  K.deriv_coord i j

noncomputable def ddA (i : Fin n) : KC K →+ KC K where
  toFun := dd K i
  map_zero' := dd_zero K i
  map_add' := dd_add K i

theorem ddA_apply (i : Fin n) (a : KC K) : ddA K i a = dd K i a := rfl

end deriv

theorem end_add_apply {V : Type} [AddCommGroup V] (f g : AddMonoid.End V) (x : V) :
    (f + g) x = f x + g x := rfl

theorem end_mul_apply {V : Type} [AddCommGroup V] (f g : AddMonoid.End V) (x : V) :
    (f * g) x = f (g x) := rfl

section phi
variable {n : Nat} (K : DiffField n) {V : Type} [AddCommGroup V] [Module (KC K) V]

noncomputable def sg (f : KC K) : AddMonoid.End V := Module.toAddMonoidEnd (KC K) V f

theorem sg_apply (f : KC K) (x : V) : sg K f x = f • x := rfl

theorem sg_mul (f g : KC K) : (sg K (f * g) : AddMonoid.End V) = sg K f * sg K g :=
  map_mul (Module.toAddMonoidEnd (KC K) V) f g

theorem sg_add (f g : KC K) : (sg K (f + g) : AddMonoid.End V) = sg K f + sg K g :=
  map_add (Module.toAddMonoidEnd (KC K) V) f g

theorem sg_one : (sg K 1 : AddMonoid.End V) = 1 := map_one (Module.toAddMonoidEnd (KC K) V)

theorem sg_zero : (sg K 0 : AddMonoid.End V) = 0 := map_zero (Module.toAddMonoidEnd (KC K) V)

structure ConnE (K : DiffField n) (V : Type) [AddCommGroup V] [Module (KC K) V] where
  N : Fin n → AddMonoid.End V
  comm : ∀ i j, Commute (N i) (N j)
  leib : ∀ i f, N i * sg K f = sg K (dd K i f) + sg K f * N i

abbrev Ex (n : Nat) := Fin n → ℕ

noncomputable def Phi (C : ConnE K V) : (Ex n →₀ KC K) →+ AddMonoid.End V :=
  Finsupp.liftAddHom fun β =>
    (AddMonoidHom.mulRight (mono C.N β)).comp (Module.toAddMonoidEnd (KC K) V).toAddMonoidHom

noncomputable def dOp (i : Fin n) : AddMonoid.End (Ex n →₀ KC K) :=
  (Finsupp.mapRange.addMonoidHom (ddA K i) + Finsupp.mapDomain.addMonoidHom (· + ev i) :
    (Ex n →₀ KC K) →+ (Ex n →₀ KC K))

theorem Phi_single (C : ConnE K V) (β : Ex n) (c : KC K) :
    Phi K C (Finsupp.single β c) = sg K c * mono C.N β := by
  simp only [Phi, Finsupp.liftAddHom_apply_single]
  rfl

theorem dOp_single (i : Fin n) (β : Ex n) (c : KC K) :
    dOp K i (Finsupp.single β c) = Finsupp.single β (dd K i c) + Finsupp.single (β + ev i) c := by
  show ((Finsupp.mapRange.addMonoidHom (ddA K i) + Finsupp.mapDomain.addMonoidHom (· + ev i) :
    (Ex n →₀ KC K) →+ (Ex n →₀ KC K))) (Finsupp.single β c) = _
  rw [AddMonoidHom.add_apply, Finsupp.mapRange.addMonoidHom_apply,
    Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapRange_single, Finsupp.mapDomain_single]
  rfl

theorem Phi_dOp (C : ConnE K V) (i : Fin n) (c : Ex n →₀ KC K) :
    Phi K C (dOp K i c) = C.N i * Phi K C c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, mul_add]
  | single β c =>
    rw [dOp_single, map_add, Phi_single, Phi_single, Phi_single, mono_add_ev _ C.comm,
      ← mul_assoc, ← mul_assoc, C.leib, add_mul, mul_assoc]

theorem Phi_smul (C : ConnE K V) (f : KC K) (c : Ex n →₀ KC K) :
    Phi K C (f • c) = sg K f * Phi K C c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [smul_add, map_add, map_add, ha, hb, mul_add]
  | single β c =>
    rw [Finsupp.smul_single, smul_eq_mul, Phi_single, Phi_single, sg_mul, mul_assoc]

end phi

section concrete
variable {n : Nat} (K : DiffField n)

theorem dOp_comm (i j : Fin n) (c : Ex n →₀ KC K) :
    dOp K i (dOp K j c) = dOp K j (dOp K i c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single β c =>
    simp only [dOp_single, map_add]
    rw [show dd K i (dd K j c) = dd K j (dd K i c) from K.deriv_comm i j c,
      add_right_comm β (ev i) (ev j)]
    abel

theorem dOp_smul (i : Fin n) (f : KC K) (c : Ex n →₀ KC K) :
    dOp K i (f • c) = dd K i f • c + f • dOp K i c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add, smul_add, smul_add]; abel
  | single β c =>
    simp only [Finsupp.smul_single, smul_eq_mul, dOp_single, smul_add, dd_mul]
    rw [Finsupp.single_add]
    abel

noncomputable def NC : ConnE K (Ex n →₀ KC K) where
  N i := dOp K i
  comm i j := by
    show dOp K i * dOp K j = dOp K j * dOp K i
    ext1 c
    exact dOp_comm K i j c
  leib i f := by
    ext1 c
    exact dOp_smul K i f c

theorem NC_N (i : Fin n) : (NC K).N i = dOp K i := rfl

theorem mono_NC_single (β γ : Ex n) :
    mono (NC K).N β (Finsupp.single γ 1) = Finsupp.single (γ + β) 1 := by
  induction β using fin_induct with
  | h0 => rw [mono_zero, add_zero]; rfl
  | hs β i ih =>
    rw [mono_add_ev _ (NC K).comm]
    show dOp K i (mono (NC K).N β (Finsupp.single γ 1)) = _
    rw [ih, dOp_single, dd_one, Finsupp.single_zero, zero_add, add_assoc]

theorem mono_NC_ev (i : Fin n) : mono (NC K).N (ev i) = dOp K i := by
  have h := mono_add_ev (NC K).N (NC K).comm 0 i
  rw [zero_add, mono_zero, mul_one] at h
  exact h

noncomputable abbrev PhiC : (Ex n →₀ KC K) →+ AddMonoid.End (Ex n →₀ KC K) := Phi K (NC K)

theorem PhiC_mono (β : Ex n) (Q : Ex n →₀ KC K) :
    PhiC K (mono (NC K).N β Q) = mono (NC K).N β * PhiC K Q := by
  induction β using fin_induct generalizing Q with
  | h0 => rw [mono_zero, one_mul]; rfl
  | hs β i ih =>
    rw [mono_add_ev _ (NC K).comm]
    show PhiC K (dOp K i (mono (NC K).N β Q)) = _
    rw [Phi_dOp, ih, mul_assoc]

theorem PhiC_comp (P Q : Ex n →₀ KC K) : PhiC K (PhiC K P Q) = PhiC K P * PhiC K Q := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, end_add_apply, map_add, ha, hb, add_mul]
  | single β c =>
    rw [Phi_single]
    show PhiC K (c • mono (NC K).N β Q) = _
    rw [Phi_smul, PhiC_mono, mul_assoc]

theorem PhiC_one_right (P : Ex n →₀ KC K) : PhiC K P (Finsupp.single 0 1) = P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, end_add_apply, ha, hb]
  | single β c =>
    rw [Phi_single]
    show c • mono (NC K).N β (Finsupp.single 0 1) = _
    rw [mono_NC_single, zero_add, Finsupp.smul_single, smul_eq_mul, mul_one]

noncomputable def algC : OMA.S_mo_257270.Ring where
  Carrier := Ex n →₀ KC K
  zero := 0
  one := Finsupp.single 0 1
  add := (· + ·)
  neg := Neg.neg
  mul := fun P Q => PhiC K P Q
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg := add_neg_cancel
  add_comm := add_comm
  mul_assoc := fun a b c => by
    show PhiC K (PhiC K a b) c = PhiC K a (PhiC K b c)
    rw [PhiC_comp]; rfl
  one_mul := fun a => by
    show PhiC K (Finsupp.single 0 1) a = a
    rw [Phi_single, sg_one, mono_zero, one_mul]; rfl
  mul_one := fun a => PhiC_one_right K a
  left_distrib := fun a b c => map_add _ _ _
  right_distrib := fun a b c => by
    show PhiC K (a + b) c = PhiC K a c + PhiC K b c
    rw [map_add]; rfl

theorem PhiC_gen (i : Fin n) : PhiC K (Finsupp.single (ev i) 1) = dOp K i := by
  rw [Phi_single, sg_one, one_mul, mono_NC_ev]

noncomputable def genC (i : Fin n) : (algC K).Carrier := Finsupp.single (ev i) 1

noncomputable def monoC (α : Ex n) : (algC K).Carrier := Finsupp.single α 1

theorem genC_comm (i j : Fin n) : Commute (genC K i) (genC K j) := by
  show PhiC K (Finsupp.single (ev i) 1) (Finsupp.single (ev j) 1) =
    PhiC K (Finsupp.single (ev j) 1) (Finsupp.single (ev i) 1)
  rw [PhiC_gen, PhiC_gen, dOp_single, dOp_single, dd_one, dd_one, add_comm (ev j),
    Finsupp.single_zero, Finsupp.single_zero]

theorem algC_mono (α : Ex n) : mono (genC K) α = monoC K α := by
  induction α using fin_induct with
  | h0 => rw [mono_zero]; rfl
  | hs β i ih =>
    rw [mono_add_ev _ (genC_comm K), ih]
    show PhiC K (Finsupp.single (ev i) 1) (Finsupp.single β 1) = Finsupp.single (β + ev i) 1
    rw [PhiC_gen, dOp_single, dd_one, Finsupp.single_zero, zero_add]

theorem diffMonomial_eq_mono (R : OMA.S_mo_257270.Ring) {n : Nat} (g : Fin n → R.Carrier)
    (α : Fin n → ℕ) : diffMonomial R g α = mono g α := by
  unfold diffMonomial mono
  rw [r_finProd]
  congr 1
  congr 1
  funext i
  exact r_pow R _ _

noncomputable def DC : DiffOpAlgebra K where
  alg := algC K
  embed f := Finsupp.single 0 f
  embed_zero := Finsupp.single_zero _
  embed_one := rfl
  embed_add a b := Finsupp.single_add _ _ _
  embed_mul a b := by
    show Finsupp.single 0 (a * b) = PhiC K (Finsupp.single 0 a) (Finsupp.single 0 b)
    rw [Phi_single, mono_zero, mul_one]
    show _ = a • Finsupp.single 0 b
    rw [Finsupp.smul_single, smul_eq_mul]
  gen i := genC K i
  comm_deriv_field i f := by
    show PhiC K (Finsupp.single (ev i) 1) (Finsupp.single 0 f) +
      -(PhiC K (Finsupp.single 0 f) (Finsupp.single (ev i) 1)) = Finsupp.single 0 (dd K i f)
    rw [PhiC_gen, dOp_single, Phi_single, mono_zero, mul_one, zero_add]
    show _ + -(f • Finsupp.single (ev i) (1 : KC K)) = _
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, add_neg_cancel_right]
  comm_deriv_deriv i j := genC_comm K i j
  coeff P α := (show Ex n →₀ KC K from P) α
  coeff_add P Q α := rfl
  coeff_smul f P α := by
    show (PhiC K (Finsupp.single 0 f) P) α = f * (show Ex n →₀ KC K from P) α
    rw [Phi_single, mono_zero, mul_one]
    rfl
  coeff_monomial_self α := by
    show (show Ex n →₀ KC K from diffMonomial (algC K) (genC K) α) α = 1
    rw [diffMonomial_eq_mono, algC_mono]
    exact Finsupp.single_eq_same
  coeff_monomial_ne α β h := by
    show (show Ex n →₀ KC K from diffMonomial (algC K) (genC K) α) β = 0
    rw [diffMonomial_eq_mono, algC_mono]
    exact Finsupp.single_eq_of_ne h.symm
  coeff_fin_supp P := by
    refine ⟨P.support.sup (fun α => Finset.univ.sup α) + 1, fun α ⟨i, hi⟩ => ?_⟩
    by_contra h
    have hm : α ∈ P.support := Finsupp.mem_support_iff.mpr h
    have h1 : α i ≤ Finset.univ.sup α := Finset.le_sup (f := α) (Finset.mem_univ i)
    have h2 : Finset.univ.sup α ≤ P.support.sup (fun α => Finset.univ.sup α) :=
      Finset.le_sup (f := fun α => Finset.univ.sup α) hm
    omega
  coeff_eq_zero P h := Finsupp.ext h

end concrete

end OMA.P257270

namespace OMA.P257270

section abstr
variable {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K)

theorem coeff_add' (P Q : D.alg.Carrier) (α : Ex n) :
    D.coeff (P + Q) α = D.coeff P α + D.coeff Q α := D.coeff_add P Q α

theorem coeff_zero' (α : Ex n) : D.coeff 0 α = 0 := by
  have h := coeff_add' D 0 0 α
  rw [add_zero] at h
  exact (left_eq_add.mp h)

theorem coeff_neg' (P : D.alg.Carrier) (α : Ex n) : D.coeff (-P) α = -D.coeff P α := by
  have h := coeff_add' D P (-P) α
  rw [add_neg_cancel, coeff_zero'] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem coeff_sub' (P Q : D.alg.Carrier) (α : Ex n) :
    D.coeff (P - Q) α = D.coeff P α - D.coeff Q α := by
  rw [sub_eq_add_neg, coeff_add', coeff_neg', sub_eq_add_neg]

theorem coeff_embed_mul (f : KC K) (P : D.alg.Carrier) (α : Ex n) :
    D.coeff (D.embed f * P) α = f * D.coeff P α := D.coeff_smul f P α

theorem embed_mul' (a b : KC K) : D.embed (a * b) = D.embed a * D.embed b := D.embed_mul a b
theorem embed_add' (a b : KC K) : D.embed (a + b) = D.embed a + D.embed b := D.embed_add a b
theorem embed_one' : D.embed 1 = 1 := D.embed_one
theorem embed_zero' : D.embed 0 = 0 := D.embed_zero

theorem gen_comm (i j : Fin n) : Commute (D.gen i) (D.gen j) := D.comm_deriv_deriv i j

theorem gen_embed (i : Fin n) (f : KC K) :
    D.gen i * D.embed f = D.embed f * D.gen i + D.embed (dd K i f) := by
  have h := D.comm_deriv_field i f
  rw [r_sub, r_mul, r_mul] at h
  rw [show dd K i f = (K.deriv i).toFun f from rfl, ← h]; abel

noncomputable def dm (α : Ex n) : D.alg.Carrier := mono D.gen α

theorem dm_zero : dm D 0 = 1 := mono_zero _

theorem dm_add_ev (α : Ex n) (i : Fin n) : dm D (α + ev i) = D.gen i * dm D α :=
  mono_add_ev _ (gen_comm D) α i

theorem diffMonomial_eq_dm (α : Ex n) : diffMonomial D.alg D.gen α = dm D α :=
  diffMonomial_eq_mono _ _ _

theorem coeff_dm_self (α : Ex n) : D.coeff (dm D α) α = 1 := by
  rw [← diffMonomial_eq_dm]; exact D.coeff_monomial_self α

theorem coeff_dm_ne (α β : Ex n) (h : α ≠ β) : D.coeff (dm D α) β = 0 := by
  rw [← diffMonomial_eq_dm]; exact D.coeff_monomial_ne α β h

theorem coeff_single (c : KC K) (β α : Ex n) :
    D.coeff (D.embed c * dm D β) α = if α = β then c else 0 := by
  rw [coeff_embed_mul]
  split_ifs with h
  · subst h; rw [coeff_dm_self, mul_one]
  · rw [coeff_dm_ne D β α (Ne.symm h), mul_zero]

theorem coeff_finite (P : D.alg.Carrier) : (Function.support (D.coeff P)).Finite := by
  obtain ⟨N, hN⟩ := D.coeff_fin_supp P
  apply ((Fintype.piFinset fun _ : Fin n => Finset.range N) : Set (Ex n)).toFinite.subset
  intro α hα
  simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ,
    Finset.coe_range, Set.mem_Iio, forall_const]
  intro i
  by_contra h
  exact hα (hN α ⟨i, by omega⟩)

noncomputable def cF (P : D.alg.Carrier) : Ex n →₀ KC K :=
  Finsupp.ofSupportFinite (D.coeff P) (coeff_finite D P)

theorem cF_apply (P : D.alg.Carrier) (α : Ex n) : cF D P α = D.coeff P α := by
  unfold cF; rw [Finsupp.ofSupportFinite_coe]

theorem cF_add (P Q : D.alg.Carrier) : cF D (P + Q) = cF D P + cF D Q := by
  ext α; rw [Finsupp.add_apply, cF_apply, cF_apply, cF_apply, coeff_add']

theorem cF_zero : cF D 0 = 0 := by
  ext α; rw [cF_apply, coeff_zero']; rfl

theorem cF_sub (P Q : D.alg.Carrier) : cF D (P - Q) = cF D P - cF D Q := by
  ext α; rw [Finsupp.sub_apply, cF_apply, cF_apply, cF_apply, coeff_sub']

theorem cF_embed_mul (f : KC K) (P : D.alg.Carrier) : cF D (D.embed f * P) = f • cF D P := by
  ext α; rw [Finsupp.smul_apply, cF_apply, cF_apply, coeff_embed_mul, smul_eq_mul]

theorem cF_single (c : KC K) (β : Ex n) : cF D (D.embed c * dm D β) = Finsupp.single β c := by
  ext α; rw [cF_apply, coeff_single, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

theorem cF_inj {P Q : D.alg.Carrier} (h : cF D P = cF D Q) : P = Q := by
  have : P - Q = 0 := by
    apply D.coeff_eq_zero
    intro α
    rw [coeff_sub', ← cF_apply, ← cF_apply, h, sub_self]; rfl
  exact sub_eq_zero.mp this

noncomputable def cFA : D.alg.Carrier →+ (Ex n →₀ KC K) where
  toFun := cF D
  map_zero' := cF_zero D
  map_add' := cF_add D

theorem expand (P : D.alg.Carrier) :
    P = ∑ α ∈ (cF D P).support, D.embed (D.coeff P α) * dm D α := by
  apply cF_inj D
  have h : cF D (∑ α ∈ (cF D P).support, D.embed (D.coeff P α) * dm D α) =
      ∑ α ∈ (cF D P).support, cF D (D.embed (D.coeff P α) * dm D α) :=
    map_sum (cFA D) _ _
  rw [h]
  simp_rw [cF_single, ← cF_apply]
  exact (Finsupp.sum_single (cF D P)).symm

theorem ind_principle (p : D.alg.Carrier → Prop) (h0 : p 0)
    (hadd : ∀ P Q, p P → p Q → p (P + Q)) (hs : ∀ c β, p (D.embed c * dm D β)) :
    ∀ P, p P := by
  intro P
  rw [expand D P]
  exact Finset.sum_induction _ p hadd h0 (fun α _ => hs _ _)

theorem cF_gen_mul (i : Fin n) (P : D.alg.Carrier) : cF D (D.gen i * P) = dOp K i (cF D P) := by
  induction P using ind_principle D with
  | h0 => rw [mul_zero, cF_zero, map_zero]
  | hadd P Q hP hQ => rw [mul_add, cF_add, cF_add, hP, hQ, map_add]
  | hs c β =>
    rw [← mul_assoc, gen_embed, add_mul, mul_assoc, ← dm_add_ev, cF_add, cF_single, cF_single,
      cF_single, dOp_single, add_comm]

theorem cF_dm_mul (β : Ex n) (Q : D.alg.Carrier) :
    cF D (dm D β * Q) = mono (NC K).N β (cF D Q) := by
  induction β using fin_induct with
  | h0 => rw [dm_zero, one_mul, mono_zero]; rfl
  | hs β i ih =>
    rw [dm_add_ev, mul_assoc, cF_gen_mul, ih, mono_add_ev _ (NC K).comm]
    rfl

theorem cF_mul (P Q : D.alg.Carrier) : cF D (P * Q) = PhiC K (cF D P) (cF D Q) := by
  induction P using ind_principle D with
  | h0 => rw [zero_mul, cF_zero, map_zero]; rfl
  | hadd P R hP hR => rw [add_mul, cF_add, cF_add, hP, hR, map_add, end_add_apply]
  | hs c β =>
    rw [mul_assoc, cF_embed_mul, cF_dm_mul, cF_single, Phi_single]
    rfl

theorem cF_one : cF D 1 = Finsupp.single 0 1 := by
  rw [← dm_zero, ← one_mul (dm D 0), ← embed_one', cF_single]

theorem cF_embed (f : KC K) : cF D (D.embed f) = Finsupp.single 0 f := by
  rw [← mul_one (D.embed f), ← dm_zero, cF_single]

theorem cF_gen (i : Fin n) : cF D (D.gen i) = Finsupp.single (ev i) 1 := by
  rw [← mul_one (D.gen i), cF_gen_mul, cF_one, dOp_single, dd_one, Finsupp.single_zero,
    zero_add, zero_add]

theorem cF_dm (β : Ex n) : cF D (dm D β) = Finsupp.single β 1 := by
  rw [← one_mul (dm D β), ← embed_one', cF_single]

/-- every finsupp is hit -/
theorem cF_surj (c : Ex n →₀ KC K) : ∃ P, cF D P = c := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, cF_zero D⟩
  | add a b ha hb =>
    obtain ⟨P, hP⟩ := ha; obtain ⟨Q, hQ⟩ := hb
    exact ⟨P + Q, by rw [cF_add, hP, hQ]⟩
  | single β c => exact ⟨D.embed c * dm D β, cF_single D c β⟩

end abstr

end OMA.P257270

namespace OMA.P257270

section vs
variable {F : Field0} (W : KVecSpace F)

theorem w_add_zero (a : W.Carrier) : W.add a W.zero = a := by rw [W.add_comm, W.zero_add]

instance instACG : AddCommGroup W.Carrier where
  zero := W.zero
  add := W.add
  neg := W.neg
  sub a b := W.add a (W.neg b)
  add_assoc := W.add_assoc
  zero_add := W.zero_add
  add_zero := w_add_zero W
  add_comm := W.add_comm
  neg_add_cancel a := by
    show W.add (W.neg a) a = W.zero
    rw [W.add_comm, W.add_neg]
  nsmul := @nsmulRec _ ⟨W.zero⟩ ⟨W.add⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec _ ⟨W.zero⟩ ⟨W.add⟩ ⟨W.neg⟩ (@nsmulRec _ ⟨W.zero⟩ ⟨W.add⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  sub_eq_add_neg _ _ := rfl

theorem w_add (a b : W.Carrier) : W.add a b = a + b := rfl

instance instMod : Module F.toRing.Carrier W.Carrier where
  smul := W.smul
  one_smul := W.one_smul
  mul_smul := W.mul_smul
  smul_add := W.smul_add
  add_smul := W.add_smul
  smul_zero a := by
    have h := W.smul_add a W.zero W.zero
    rw [W.zero_add] at h
    change W.smul a 0 = W.smul a 0 + W.smul a 0 at h
    exact (left_eq_add.mp h)
  zero_smul x := by
    have h := W.add_smul F.toRing.zero F.toRing.zero x
    rw [F.toRing.zero_add] at h
    change W.smul 0 x = W.smul 0 x + W.smul 0 x at h
    exact (left_eq_add.mp h)

theorem w_smul (a : F.toRing.Carrier) (x : W.Carrier) : W.smul a x = a • x := rfl

end vs

section conn
variable {n : Nat} {K : DiffField n} (C : IntegrableConn K)

theorem nabla_zero (i : Fin n) : C.nabla i 0 = 0 := by
  have h := C.nabla_add i 0 0
  rw [w_add, add_zero] at h
  exact (left_eq_add.mp h)

def nabA (i : Fin n) : AddMonoid.End C.vs.Carrier where
  toFun := C.nabla i
  map_zero' := nabla_zero C i
  map_add' := C.nabla_add i

theorem nabA_apply (i : Fin n) (x : C.vs.Carrier) : nabA C i x = C.nabla i x := rfl

noncomputable def connOf : ConnE K C.vs.Carrier where
  N i := nabA C i
  comm i j := by
    ext x
    exact C.nabla_comm i j x
  leib i f := by
    ext x
    exact C.nabla_smul i f x

end conn

section phicomp
variable {n : Nat} (K : DiffField n) {V : Type} [AddCommGroup V] [Module (KC K) V]

theorem Phi_mono (C : ConnE K V) (β : Ex n) (Q : Ex n →₀ KC K) :
    Phi K C (mono (NC K).N β Q) = mono C.N β * Phi K C Q := by
  induction β using fin_induct generalizing Q with
  | h0 => rw [mono_zero, mono_zero, one_mul]; rfl
  | hs β i ih =>
    rw [mono_add_ev _ (NC K).comm, mono_add_ev _ C.comm]
    show Phi K C (dOp K i (mono (NC K).N β Q)) = _
    rw [Phi_dOp, ih, mul_assoc]

theorem Phi_comp (C : ConnE K V) (P Q : Ex n →₀ KC K) :
    Phi K C (PhiC K P Q) = Phi K C P * Phi K C Q := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, end_add_apply, map_add, ha, hb, map_add, add_mul]
  | single β c =>
    rw [Phi_single, Phi_single]
    show Phi K C (c • mono (NC K).N β Q) = _
    rw [Phi_smul, Phi_mono, mul_assoc]

theorem Phi_ev (C : ConnE K V) (i : Fin n) : Phi K C (Finsupp.single (ev i) 1) = C.N i := by
  have h := mono_add_ev C.N C.comm 0 i
  rw [zero_add, mono_zero, mul_one] at h
  rw [Phi_single, sg_one, one_mul, h]

end phicomp

theorem part2 {n : Nat} (K : DiffField n) (D : DiffOpAlgebra K) (C : IntegrableConn K) :
    ∃ act, IsCompatibleDMod D C act ∧
      ∀ act', IsCompatibleDMod D C act' → ∀ P x, act' P x = act P x := by
  let CC := connOf C
  refine ⟨fun P x => Phi K CC (cF D P) x, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    show Phi K CC (cF D 1) x = x
    rw [cF_one, Phi_single, sg_one, mono_zero, one_mul]; rfl
  · intro P Q x
    show Phi K CC (cF D (P * Q)) x = Phi K CC (cF D P) (Phi K CC (cF D Q) x)
    rw [cF_mul, Phi_comp]; rfl
  · intro P x y
    exact map_add _ x y
  · intro P Q x
    show Phi K CC (cF D (P + Q)) x = Phi K CC (cF D P) x + Phi K CC (cF D Q) x
    rw [cF_add, map_add]; rfl
  · intro f x
    show Phi K CC (cF D (D.embed f)) x = f • x
    rw [cF_embed, Phi_single, mono_zero, mul_one]; rfl
  · intro i x
    show Phi K CC (cF D (D.gen i)) x = _
    rw [cF_gen, Phi_ev]; rfl
  · intro act' ⟨h1, h2, h3, h4, h5, h6⟩
    have hdm : ∀ β x, act' (dm D β) x = mono CC.N β x := by
      intro β
      induction β using fin_induct with
      | h0 => intro x; rw [dm_zero, mono_zero]; exact h1 x
      | hs β i ih =>
        intro x
        rw [dm_add_ev, mono_add_ev _ CC.comm]
        show act' (D.alg.mul (D.gen i) (dm D β)) x = _
        rw [h2, h6, ih]; rfl
    intro P
    induction P using ind_principle D with
    | h0 =>
      intro x
      have h := h4 0 0 x
      rw [show D.alg.add 0 0 = 0 from add_zero (0 : D.alg.Carrier), w_add] at h
      rw [left_eq_add.mp h]
      show (0 : C.vs.Carrier) = Phi K CC (cF D 0) x
      rw [cF_zero, map_zero]; rfl
    | hadd P Q hP hQ =>
      intro x
      have h := h4 P Q x
      rw [w_add] at h
      show act' (D.alg.add P Q) x = Phi K CC (cF D (P + Q)) x
      rw [h, hP, hQ, cF_add, map_add]; rfl
    | hs c β =>
      intro x
      show act' (D.alg.mul (D.embed c) (dm D β)) x = Phi K CC (cF D (D.embed c * dm D β)) x
      rw [h2, h5, hdm, cF_single, Phi_single]; rfl

end OMA.P257270

namespace OMA.P257270

theorem ev_apply_self {n : Nat} (i : Fin n) : ev i i = 1 := by simp

theorem ev_apply_ne {n : Nat} {i k : Fin n} (h : k ≠ i) : ev i k = 0 := by simp [h]

theorem sub_ev_add_ev {n : Nat} (β : Ex n) (j : Fin n) (h : 0 < β j) : β - ev j + ev j = β := by
  funext k
  by_cases hk : k = j
  · subst hk; simp; omega
  · simp [hk]

theorem add_ev_sub_ev {n : Nat} (β : Ex n) (j : Fin n) : β + ev j - ev j = β := by
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [hk]

theorem sub_add_comm_ev {n : Nat} (β : Ex n) {i j : Fin n} (h : i ≠ j) :
    β - ev j + ev i = β + ev i - ev j := by
  funext k
  by_cases hk : k = j
  · subst hk; simp [Ne.symm h]
  · by_cases hk' : k = i
    · subst hk'; simp [hk]
    · simp [hk, hk']

theorem sum_sub_ev {n : Nat} (β : Ex n) (j : Fin n) (h : 0 < β j) :
    ∑ k, (β - ev j) k + 1 = ∑ k, β k := by
  have := congrArg (fun γ => ∑ k, γ k) (sub_ev_add_ev β j h)
  simp only [Pi.add_apply, Finset.sum_add_distrib] at this
  rw [Finset.sum_pi_single'] at this
  simpa using this

section simpl
variable {n : Nat} (K : DiffField n)

theorem dd_coord_self (j : Fin n) : dd K j (K.coord j) = 1 := by
  rw [dd_coord, if_pos rfl]

theorem dd_coord_ne {i j : Fin n} (h : i ≠ j) : dd K i (K.coord j) = 0 := by
  rw [dd_coord, if_neg h]

theorem mono_coord (j : Fin n) (β : Ex n) :
    mono (NC K).N β (Finsupp.single 0 (K.coord j)) =
      Finsupp.single β (K.coord j) + Finsupp.single (β - ev j) ((β j : ℕ) : KC K) := by
  induction β using fin_induct with
  | h0 => rw [mono_zero]; simp
  | hs β i ih =>
    rw [mono_add_ev _ (NC K).comm]
    show dOp K i (mono (NC K).N β (Finsupp.single 0 (K.coord j))) = _
    rw [ih, map_add, dOp_single, dOp_single, dd_natCast, Finsupp.single_zero, zero_add]
    by_cases hij : i = j
    · subst hij
      rw [dd_coord_self, Pi.add_apply, ev_apply_self, add_ev_sub_ev]
      by_cases hb : 0 < β i
      · rw [sub_ev_add_ev β i hb]
        rw [add_comm (Finsupp.single β (1 : KC K)), add_assoc, ← Finsupp.single_add]
        push_cast; ring_nf
      · have : β i = 0 := by omega
        rw [this]
        simp only [Nat.cast_zero, Finsupp.single_zero, add_zero, zero_add, Nat.cast_one]
        rw [add_comm]
    · rw [dd_coord_ne K hij, Finsupp.single_zero, zero_add, sub_add_comm_ev β hij,
        Pi.add_apply, ev_apply_ne (Ne.symm hij), add_zero]

noncomputable def kap (j : Fin n) (p : Ex n →₀ KC K) : Ex n →₀ KC K :=
  p.sum (fun β c => Finsupp.single (β - ev j) (c * ((β j : ℕ) : KC K)))

theorem kap_eq (j : Fin n) (p : Ex n →₀ KC K) :
    PhiC K p (Finsupp.single 0 (K.coord j)) - K.coord j • p = kap K j p := by
  induction p using Finsupp.induction_linear with
  | zero => simp [kap]
  | add a b ha hb =>
    rw [kap, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [add_mul,
      Finsupp.single_add]), ← kap, ← kap, ← ha, ← hb, map_add, end_add_apply, smul_add]
    abel
  | single β c =>
    rw [kap, Finsupp.sum_single_index (by simp), Phi_single]
    show c • mono (NC K).N β (Finsupp.single 0 (K.coord j)) - _ = _
    rw [mono_coord, smul_add, Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_comm c (K.coord j)]
    abel

theorem kap_apply (j : Fin n) (p : Ex n →₀ KC K) (β : Ex n) (hb : 0 < β j) :
    kap K j p (β - ev j) = p β * ((β j : ℕ) : KC K) := by
  rw [kap, Finsupp.sum_apply]
  rw [Finsupp.sum, Finset.sum_eq_single β]
  · rw [Finsupp.single_eq_same]
  · intro b _ hne
    by_cases hbj : b j = 0
    · rw [hbj]; simp
    · rw [Finsupp.single_eq_of_ne]
      intro h
      apply hne
      rw [← sub_ev_add_ev b j (by omega), ← sub_ev_add_ev β j hb, h]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h]; simp

theorem kap_support (j : Fin n) (p : Ex n →₀ KC K) (γ : Ex n) (hγ : γ ∈ (kap K j p).support) :
    ∃ β ∈ p.support, 0 < β j ∧ γ = β - ev j := by
  have h := Finsupp.support_sum hγ
  rw [Finset.mem_biUnion] at h
  obtain ⟨β, hβ, hγβ⟩ := h
  refine ⟨β, hβ, ?_, ?_⟩
  · by_contra h0
    have : β j = 0 := by omega
    rw [this] at hγβ
    simp at hγβ
  · have := Finsupp.support_single_subset hγβ
    simpa using this

end simpl

section simpl2
variable {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K)

theorem cF_comm (j : Fin n) (P : D.alg.Carrier) :
    cF D (P * D.embed (K.coord j) - D.embed (K.coord j) * P) = kap K j (cF D P) := by
  rw [cF_sub, cF_mul, cF_embed, cF_embed_mul, kap_eq]

theorem simple_aux (I : TwoSidedIdeal D.alg) :
    ∀ k : ℕ, ∀ P, I.mem P → P ≠ 0 → (∀ β ∈ (cF D P).support, ∑ i, β i ≤ k) → I.mem 1 := by
  have hsub : ∀ {a b}, I.mem a → I.mem b → I.mem (a - b) := fun ha hb =>
    I.add_mem ha (I.neg_mem hb)
  intro k
  induction k with
  | zero =>
    intro P hP hne hk
    have hc : cF D P = Finsupp.single 0 (D.coeff P 0) := by
      ext α
      rw [Finsupp.single_apply, cF_apply]
      split_ifs with h
      · rw [h]
      · by_contra hne'
        have hm : α ∈ (cF D P).support := by
          rw [Finsupp.mem_support_iff, cF_apply]; exact hne'
        have := hk α hm
        apply h
        funext i
        have : α i = 0 := by
          have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        simp [this]
    have hP' : P = D.embed (D.coeff P 0) := cF_inj D (by rw [hc, cF_embed])
    have hc0 : D.coeff P 0 ≠ 0 := by
      intro h0; apply hne; rw [hP', h0, embed_zero']
    generalize D.coeff P 0 = c at hP' hc0
    have := I.mul_left_mem (D.embed c⁻¹) hP
    rw [r_mul, hP', ← embed_mul', inv_mul_cancel₀ hc0, embed_one'] at this
    exact this
  | succ k ih =>
    intro P hP hne hk
    by_cases hall : ∀ β ∈ (cF D P).support, ∑ i, β i ≤ k
    · exact ih P hP hne hall
    push Not at hall
    obtain ⟨β, hβ, hβk⟩ := hall
    obtain ⟨j, hj⟩ : ∃ j, 0 < β j := by
      by_contra hc
      push Not at hc
      have : ∑ i, β i = 0 := Finset.sum_eq_zero (fun i _ => by have := hc i; omega)
      omega
    let P' := P * D.embed (K.coord j) - D.embed (K.coord j) * P
    have hP' : I.mem P' := hsub (I.mul_right_mem _ hP) (I.mul_left_mem _ hP)
    apply ih P' hP'
    · intro h0
      have h1 := congrArg (fun Q => cF D Q (β - ev j)) h0
      rw [cF_comm, kap_apply K j _ β hj, cF_zero] at h1
      have h2 : cF D P β ≠ 0 := Finsupp.mem_support_iff.mp hβ
      have h3 : ((β j : ℕ) : KC K) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hj)
      exact mul_ne_zero h2 h3 h1
    · intro γ hγ
      rw [cF_comm] at hγ
      obtain ⟨β', hβ', hj', rfl⟩ := kap_support K j _ γ hγ
      have := hk β' hβ'
      have := sum_sub_ev β' j hj'
      omega

theorem simple (I : TwoSidedIdeal D.alg) (h : ∃ P, I.mem P ∧ P ≠ D.alg.zero) :
    I.mem D.alg.one := by
  obtain ⟨P, hP, hne⟩ := h
  exact simple_aux D I _ P hP hne (fun β hβ => Finset.le_sup (f := fun β => ∑ i, β i) hβ)

end simpl2

end OMA.P257270

namespace OMA.P257270

theorem lx_add {n : Nat} (a b : Ex n) : toLex (a + b) = toLex a + toLex b := rfl

theorem lx_ev_pos {n : Nat} (i : Fin n) : (0 : Lex (Ex n)) < toLex (ev i) := by
  have : (0 : Ex n) < ev i := by
    rw [Pi.lt_def]
    refine ⟨fun k => Nat.zero_le _, i, by simp⟩
  exact Pi.toLex_strictMono this

section lead
variable {n : Nat} (K : DiffField n)

theorem dOp_apply_shift (i : Fin n) (m : Ex n →₀ KC K) (γ : Ex n) :
    dOp K i m (γ + ev i) = dd K i (m (γ + ev i)) + m γ := by
  show ((Finsupp.mapRange.addMonoidHom (ddA K i) + Finsupp.mapDomain.addMonoidHom (· + ev i) :
    (Ex n →₀ KC K) →+ (Ex n →₀ KC K))) m (γ + ev i) = _
  rw [AddMonoidHom.add_apply, Finsupp.add_apply, Finsupp.mapRange.addMonoidHom_apply,
    Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapRange_apply,
    Finsupp.mapDomain_apply (add_left_injective (ev i))]
  rfl

theorem dOp_support (i : Fin n) (m : Ex n →₀ KC K) (γ : Ex n) (hγ : γ ∈ (dOp K i m).support) :
    γ ∈ m.support ∨ ∃ γ' ∈ m.support, γ = γ' + ev i := by
  have h : (dOp K i m) = Finsupp.mapRange (ddA K i) (map_zero _) m +
      Finsupp.mapDomain (· + ev i) m := rfl
  rw [h] at hγ
  rcases Finset.mem_union.mp (Finsupp.support_add hγ) with h1 | h1
  · left
    exact Finsupp.support_mapRange h1
  · right
    have := Finsupp.mapDomain_support h1
    rw [Finset.mem_image] at this
    obtain ⟨γ', h2, h3⟩ := this
    exact ⟨γ', h2, h3.symm⟩

theorem lead_mono (m : Ex n →₀ KC K) (g : Ex n) (hm : ∀ γ ∈ m.support, toLex γ ≤ toLex g) :
    ∀ β, (∀ γ ∈ (mono (NC K).N β m).support, toLex γ ≤ toLex (g + β)) ∧
      mono (NC K).N β m (g + β) = m g := by
  intro β
  induction β using fin_induct with
  | h0 => rw [mono_zero, add_zero]; exact ⟨hm, rfl⟩
  | hs β i ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [mono_add_ev _ (NC K).comm]
    show (∀ γ ∈ (dOp K i (mono (NC K).N β m)).support, _) ∧ dOp K i (mono (NC K).N β m) _ = _
    have hpos := lx_ev_pos i
    constructor
    · intro γ hγ
      rcases dOp_support K i _ γ hγ with h | ⟨γ', h1, rfl⟩
      · have := ih1 γ h
        rw [← add_assoc, lx_add (g + β)]
        exact le_add_of_le_of_nonneg this hpos.le
      · have := ih1 γ' h1
        rw [← add_assoc, lx_add, lx_add (g + β)]
        exact add_le_add_left this _
    · rw [← add_assoc, dOp_apply_shift, ih2]
      have : mono (NC K).N β m (g + β + ev i) = 0 := by
        rw [← Finsupp.notMem_support_iff]
        intro h
        have h1 := ih1 _ h
        rw [lx_add] at h1
        have : toLex (g + β) < toLex (g + β) + toLex (ev i) := lt_add_of_pos_right _ hpos
        exact absurd h1 (not_le.mpr this)
      rw [this, dd_zero, zero_add]

theorem PhiC_apply_sum (a l : Ex n →₀ KC K) :
    PhiC K a l = a.sum (fun β c => c • mono (NC K).N β l) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, end_add_apply, ha, hb, Finsupp.sum_add_index' (fun _ => by simp)
      (fun _ _ _ => add_smul _ _ _)]
  | single β c =>
    rw [Finsupp.sum_single_index (by simp), Phi_single]
    rfl

theorem lead_prod (a l : Ex n →₀ KC K) (β : Ex n) (hβ : β ∈ a.support)
    (ha : ∀ γ ∈ a.support, toLex γ ≤ toLex β) (g : Ex n)
    (hl : ∀ γ ∈ l.support, toLex γ ≤ toLex g) :
    PhiC K a l (g + β) = a β * l g := by
  rw [PhiC_apply_sum, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single β]
  · rw [Finsupp.smul_apply, (lead_mono K l g hl β).2, smul_eq_mul]
  · intro b hb hne
    have hlt : toLex b < toLex β := lt_of_le_of_ne (ha b hb) (fun h => hne (toLex.injective h))
    rw [Finsupp.smul_apply]
    have : mono (NC K).N b l (g + β) = 0 := by
      rw [← Finsupp.notMem_support_iff]
      intro h
      have h1 := (lead_mono K l g hl b).1 _ h
      rw [lx_add, lx_add] at h1
      exact absurd h1 (not_le.mpr (add_lt_add_right hlt _))
    rw [this, smul_zero]
  · intro h; exact absurd hβ h

theorem exists_lex_max (a : Ex n →₀ KC K) (ha : a ≠ 0) :
    ∃ β ∈ a.support, ∀ γ ∈ a.support, toLex γ ≤ toLex β := by
  have hne : a.support.Nonempty := Finsupp.support_nonempty_iff.mpr ha
  exact Finset.exists_max_image a.support (fun γ => toLex γ) hne

theorem PhiC_shift (p : Ex n →₀ KC K) (j : Fin n) :
    PhiC K p (Finsupp.single (ev j) 1) = Finsupp.mapDomain (· + ev j) p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, end_add_apply, ha, hb, Finsupp.mapDomain_add]
  | single β c =>
    rw [Phi_single]
    show c • mono (NC K).N β (Finsupp.single (ev j) 1) = _
    rw [mono_NC_single, Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul, mul_one,
      add_comm]

end lead

section part4
variable {n : Nat} {K : DiffField n} (D : DiffOpAlgebra K)

theorem cF_mul_gen_zero (P : D.alg.Carrier) (j : Fin n) (α : Ex n) (hα : α j = 0) :
    cF D (P * D.gen j) α = 0 := by
  rw [cF_mul, cF_gen, PhiC_shift]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨γ, rfl⟩
  simp at hα

theorem gen_pow (i : Fin n) (m : ℕ) : D.gen i ^ m = dm D (m • ev i) := by
  induction m with
  | zero => rw [pow_zero, zero_smul, dm_zero]
  | succ m ih => rw [pow_succ', ih, succ_nsmul, dm_add_ev]

theorem part4 (hn : 2 ≤ n) :
    let d0 := D.gen ⟨0, by omega⟩
    let d1 := D.gen ⟨1, by omega⟩
    (¬ inTwoGenDerivIdeal hn D D.alg.one) ∧
    (¬ ∃ L : D.alg.Carrier, ∀ P, inTwoGenDerivIdeal hn D P ↔ ∃ A, P = D.alg.mul A L) ∧
    (¬ ∃ Q : D.alg.Carrier, D.alg.one = D.alg.mul Q d0) ∧
    (∀ (N : Nat) (c : Fin N → K.field.toRing.Carrier),
      (∃ Q : D.alg.Carrier,
        finSum D.alg (fun m =>
          D.alg.mul (D.embed (c m)) (D.alg.pow d1 m.val)) =
          D.alg.mul Q d0) →
      ∀ m : Fin N, c m = K.field.toRing.zero) := by
  intro d0 d1
  set i0 : Fin n := ⟨0, by omega⟩ with hi0
  set i1 : Fin n := ⟨1, by omega⟩ with hi1
  have h01 : i0 ≠ i1 := by
    intro h; rw [hi0, hi1, Fin.mk.injEq] at h; omega
  have hcf1 : cF D 1 0 = 1 := by rw [cF_one, Finsupp.single_eq_same]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨A, B, h⟩
    have h1 := congrArg (fun Q => cF D Q 0) h
    rw [r_add, r_mul, r_mul, cF_add, Finsupp.add_apply, cF_mul_gen_zero D A i0 0 rfl,
      cF_mul_gen_zero D B i1 0 rfl, add_zero] at h1
    exact one_ne_zero (hcf1.symm.trans h1)
  · rintro ⟨L, hL⟩
    have hLmem : inTwoGenDerivIdeal hn D L := (hL L).mpr ⟨1, (one_mul L).symm⟩
    obtain ⟨X, Y, hXY⟩ := hLmem
    have hl0 : cF D L 0 = 0 := by
      rw [hXY, r_add, r_mul, r_mul, cF_add, Finsupp.add_apply, cF_mul_gen_zero D X i0 0 rfl,
        cF_mul_gen_zero D Y i1 0 rfl, add_zero]
    have hg : ∀ j : Fin n, (j = i0 ∨ j = i1) → ∃ A, D.gen j = A * L := by
      intro j hj
      apply (hL _).mp
      rcases hj with rfl | rfl
      · exact ⟨1, 0, by rw [r_add, r_mul, r_mul, one_mul, zero_mul, add_zero]⟩
      · exact ⟨0, 1, by rw [r_add, r_mul, r_mul, one_mul, zero_mul, zero_add]⟩
    have key : ∀ j : Fin n, (j = i0 ∨ j = i1) → ∀ δ ∈ (cF D L).support,
        (∀ γ ∈ (cF D L).support, toLex γ ≤ toLex δ) → ∃ β, δ + β = ev j := by
      intro j hj δ hδ hmax
      obtain ⟨A, hA⟩ := hg j hj
      have hc := congrArg (cF D) hA
      rw [cF_gen, cF_mul] at hc
      have ha0 : cF D A ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hc
        have := congrArg (fun f => f (ev j)) hc
        simp at this
      obtain ⟨β, hβ, hmaxβ⟩ := exists_lex_max K (cF D A) ha0
      have hv := lead_prod K (cF D A) (cF D L) β hβ hmaxβ δ hmax
      rw [← hc] at hv
      refine ⟨β, ?_⟩
      by_contra hne
      rw [Finsupp.single_eq_of_ne hne] at hv
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hβ) (Finsupp.mem_support_iff.mp hδ) hv.symm
    have hLne : cF D L ≠ 0 := by
      intro h0
      obtain ⟨A, hA⟩ := hg i0 (Or.inl rfl)
      have hc := congrArg (cF D) hA
      rw [cF_gen, cF_mul, h0, map_zero] at hc
      have := congrArg (fun f => f (ev i0)) hc
      simp at this
    obtain ⟨δ, hδ, hmax⟩ := exists_lex_max K (cF D L) hLne
    obtain ⟨β0, h0⟩ := key i0 (Or.inl rfl) δ hδ hmax
    obtain ⟨β1, h1⟩ := key i1 (Or.inr rfl) δ hδ hmax
    have hδ0 : δ = 0 := by
      funext k
      have e0 := congrFun h0 k
      have e1 := congrFun h1 k
      simp only [Pi.add_apply] at e0 e1
      show δ k = 0
      by_cases hk0 : k = i0
      · subst hk0
        rw [ev_apply_ne h01] at e1
        omega
      · rw [ev_apply_ne hk0] at e0
        omega
    rw [hδ0] at hδ
    exact Finsupp.mem_support_iff.mp hδ hl0
  · rintro ⟨Q, hQ⟩
    have h1 := congrArg (fun P => cF D P 0) hQ
    rw [r_one, hcf1, r_mul, cF_mul_gen_zero D Q i0 0 rfl] at h1
    exact one_ne_zero h1
  · rintro N c ⟨Q, hQ⟩ m
    have h1 := congrArg (fun P => cF D P (m.val • ev i1)) hQ
    rw [r_mul, cF_mul_gen_zero D Q i0 _ (by simp only [Pi.smul_apply, smul_eq_mul, ev_apply_ne h01, mul_zero])] at h1
    rw [r_finSum] at h1
    have hs : cF D (∑ i : Fin N, D.alg.mul (D.embed (c i)) (D.alg.pow d1 i.val)) =
        ∑ i : Fin N, cF D (D.alg.mul (D.embed (c i)) (D.alg.pow d1 i.val)) :=
      map_sum (cFA D) _ _
    rw [hs, Finsupp.finsetSum_apply, Finset.sum_eq_single m] at h1
    · rw [r_mul, r_pow, gen_pow, cF_single, Finsupp.single_eq_same] at h1
      exact h1
    · intro b _ hb
      rw [r_mul, r_pow, gen_pow, cF_single, Finsupp.single_eq_of_ne]
      intro h
      apply hb
      have := congrFun h i1
      change (m : ℕ) • ev i1 i1 = (b : ℕ) • ev i1 i1 at this
      simp only [smul_eq_mul, ev_apply_self, mul_one] at this
      exact Fin.ext this.symm
    · intro h; exact absurd (Finset.mem_univ m) h

end part4

end OMA.P257270

namespace OMA.P257270

abbrev u1 (m : ℕ) : Ex 1 := fun _ => m

theorem eq_u1 (α : Ex 1) : α = u1 (α 0) := funext fun i => by rw [Subsingleton.elim i 0]

theorem u1_add (a b : ℕ) : u1 (a + b) = u1 a + u1 b := rfl

theorem u1_lt {a b : ℕ} (h : a < b) : toLex (u1 a) < toLex (u1 b) :=
  Pi.toLex_strictMono (Pi.lt_def.mpr ⟨fun _ => h.le, 0, h⟩)

theorem u1_le {a b : ℕ} (h : a ≤ b) : toLex (u1 a) ≤ toLex (u1 b) :=
  Pi.toLex_monotone (fun _ => h)

theorem nsmul_ev1 (m : ℕ) (i : Fin 1) : m • ev i = u1 m :=
  funext fun k => by rw [Subsingleton.elim k i]; simp

section part3
variable {K : DiffField 1} (D : DiffOpAlgebra K)

theorem lead1 (R : D.alg.Carrier) (hR : R ≠ 0) :
    ∃ d, D.coeff R (u1 d) ≠ 0 ∧ ∀ m, d < m → D.coeff R (u1 m) = 0 := by
  have hc : cF D R ≠ 0 := by
    intro h; apply hR; apply cF_inj D; rw [h, cF_zero]
  have hne : (cF D R).support.Nonempty := Finsupp.support_nonempty_iff.mpr hc
  obtain ⟨α, hα, hmax⟩ := Finset.exists_max_image (cF D R).support (fun γ => γ 0) hne
  refine ⟨α 0, ?_, ?_⟩
  · rw [← eq_u1, ← cF_apply]; exact Finsupp.mem_support_iff.mp hα
  · intro m hm
    by_contra h
    have : u1 m ∈ (cF D R).support := by rw [Finsupp.mem_support_iff, cF_apply]; exact h
    have h2 : m ≤ α 0 := hmax _ this
    omega

theorem div1 (Q : D.alg.Carrier) (d : ℕ) (hQd : D.coeff Q (u1 d) ≠ 0)
    (hQ : ∀ m, d < m → D.coeff Q (u1 m) = 0) :
    ∀ P : D.alg.Carrier, ∃ A R, P = A * Q + R ∧ ∀ m, d ≤ m → D.coeff R (u1 m) = 0 := by
  have hbound : ∀ γ ∈ (cF D Q).support, toLex γ ≤ toLex (u1 d) := by
    intro γ hγ
    rw [eq_u1 γ]
    apply u1_le
    by_contra h
    rw [Finsupp.mem_support_iff, cF_apply, eq_u1 γ] at hγ
    exact hγ (hQ _ (by omega))
  suffices H : ∀ B P, (∀ m, B ≤ m → D.coeff P (u1 m) = 0) →
      ∃ A R, P = A * Q + R ∧ ∀ m, d ≤ m → D.coeff R (u1 m) = 0 by
    intro P
    obtain ⟨N, hN⟩ := D.coeff_fin_supp P
    exact H N P (fun m hm => hN _ ⟨0, hm⟩)
  intro B
  induction B with
  | zero =>
    intro P hP
    exact ⟨0, P, by rw [zero_mul, zero_add], fun m _ => hP m (Nat.zero_le m)⟩
  | succ B ih =>
    intro P hP
    by_cases hBd : B + 1 ≤ d
    · exact ⟨0, P, by rw [zero_mul, zero_add], fun m hm => hP m (by omega)⟩
    push Not at hBd
    obtain ⟨k, hk⟩ : ∃ k, B = d + k := ⟨B - d, by omega⟩
    set c := D.coeff P (u1 B) * (D.coeff Q (u1 d))⁻¹ with hc
    set X := D.embed c * dm D (u1 k) with hX
    have hlm := lead_mono K (cF D Q) (u1 d) hbound (u1 k)
    have hcoeff : ∀ m, D.coeff (X * Q) (u1 m) = c * mono (NC K).N (u1 k) (cF D Q) (u1 m) := by
      intro m
      rw [hX, mul_assoc, coeff_embed_mul, ← cF_apply, cF_dm_mul]
    obtain ⟨A', R, hA', hR⟩ := ih (P - X * Q) (by
      intro m hm
      rw [coeff_sub', hcoeff]
      rcases Nat.eq_or_lt_of_le hm with h | h
      · subst h
        have hB : u1 B = u1 d + u1 k := by rw [hk, u1_add]
        rw [hB, hlm.2, cF_apply, ← hB, hc, mul_assoc, inv_mul_cancel₀ hQd, mul_one, sub_self]
      · rw [hP m (by omega)]
        have : mono (NC K).N (u1 k) (cF D Q) (u1 m) = 0 := by
          rw [← Finsupp.notMem_support_iff]
          intro hmem
          have h1 := hlm.1 _ hmem
          rw [← u1_add, ← hk] at h1
          exact absurd h1 (not_le.mpr (u1_lt h))
        rw [this, mul_zero, sub_zero])
    refine ⟨A' + X, R, ?_, hR⟩
    rw [add_mul, add_right_comm, ← hA', sub_add_cancel]

theorem part3 :
    (∀ P Q : D.alg.Carrier, Q ≠ D.alg.zero →
        ∃ A R : D.alg.Carrier,
          P = D.alg.add (D.alg.mul A Q) R ∧
          (R = D.alg.zero ∨
            ∃ d : Nat, D.coeff Q (fun _ => d) ≠ K.field.toRing.zero ∧
              ∀ m : Nat, d ≤ m → D.coeff R (fun _ => m) = K.field.toRing.zero)) ∧
      (∀ I : LeftIdeal D.alg, I.IsFG → I.IsPrincipal) ∧
      (∀ (L : D.alg.Carrier) (d : Nat),
        D.coeff L (fun _ => d) ≠ K.field.toRing.zero →
        (∀ m : Nat, d < m → D.coeff L (fun _ => m) = K.field.toRing.zero) →
        ∀ P : D.alg.Carrier,
          ∃ (A : D.alg.Carrier) (c : Fin d → K.field.toRing.Carrier),
            P = D.alg.add (D.alg.mul A L)
              (finSum D.alg (fun j =>
                D.alg.mul (D.embed (c j))
                  (D.alg.pow (D.gen ⟨0, by omega⟩) j.val)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P Q hQ
    obtain ⟨d, hd1, hd2⟩ := lead1 D Q hQ
    obtain ⟨A, R, h1, h2⟩ := div1 D Q d hd1 hd2 P
    exact ⟨A, R, h1, Or.inr ⟨d, hd1, h2⟩⟩
  · intro I _
    show ∃ L : D.alg.Carrier, ∀ P, I.mem P ↔ ∃ A, P = D.alg.mul A L
    by_cases hz : ∃ P, I.mem P ∧ P ≠ 0
    · have hex : ∃ d, ∃ L, I.mem L ∧ D.coeff L (u1 d) ≠ 0 ∧
          ∀ m, d < m → D.coeff L (u1 m) = 0 := by
        obtain ⟨P, hP, hne⟩ := hz
        obtain ⟨d, h1, h2⟩ := lead1 D P hne
        exact ⟨d, P, hP, h1, h2⟩
      classical
      obtain ⟨L, hL, hL1, hL2⟩ := Nat.find_spec hex
      refine ⟨L, fun P => ⟨fun hP => ?_, fun ⟨A, hA⟩ => ?_⟩⟩
      · obtain ⟨A, R, hPAR, hR⟩ := div1 D L _ hL1 hL2 P
        refine ⟨A, ?_⟩
        have hRI : I.mem R := by
          have : R = P + -(A * L) := by rw [hPAR]; abel
          rw [this]; exact I.add_mem hP (I.neg_mem (I.mul_left_mem A hL))
        by_cases hR0 : R = 0
        · rw [hPAR, hR0, add_zero]; rfl
        · exfalso
          obtain ⟨d', h1, h2⟩ := lead1 D R hR0
          have hlt : d' < Nat.find hex := by
            by_contra hge
            push Not at hge
            exact h1 (hR d' hge)
          exact Nat.find_min hex hlt ⟨R, hRI, h1, h2⟩
      · rw [hA]; exact I.mul_left_mem A hL
    · push Not at hz
      refine ⟨0, fun P => ⟨fun hP => ⟨0, ?_⟩, fun ⟨A, hA⟩ => ?_⟩⟩
      · rw [hz P hP]; exact (mul_zero (0 : D.alg.Carrier)).symm
      · rw [hA, r_mul, mul_zero]; exact I.zero_mem
  · intro L d hd hL P
    obtain ⟨A, R, hPAR, hR⟩ := div1 D L d hd hL P
    refine ⟨A, fun j => D.coeff R (u1 j.val), ?_⟩
    rw [r_finSum]
    have hs : R = ∑ j : Fin d, D.alg.mul (D.embed (D.coeff R (u1 j.val)))
        (D.alg.pow (D.gen ⟨0, by omega⟩) j.val) := by
      apply cF_inj D
      have hs : cF D (∑ j : Fin d, D.alg.mul (D.embed (D.coeff R (u1 j.val)))
          (D.alg.pow (D.gen ⟨0, by omega⟩) j.val)) =
          ∑ j : Fin d, cF D (D.alg.mul (D.embed (D.coeff R (u1 j.val)))
            (D.alg.pow (D.gen ⟨0, by omega⟩) j.val)) := map_sum (cFA D) _ _
      rw [hs]
      simp_rw [r_mul, r_pow, gen_pow, nsmul_ev1, cF_single]
      ext α
      rw [Finsupp.finsetSum_apply, cF_apply, eq_u1 α]
      by_cases hα : α 0 < d
      · rw [Finset.sum_eq_single ⟨α 0, hα⟩]
        · rw [Finsupp.single_eq_same]
        · intro b _ hb
          rw [Finsupp.single_eq_of_ne]
          intro h
          apply hb
          exact Fin.ext (congrFun h 0).symm
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [hR _ (by omega)]
        symm
        apply Finset.sum_eq_zero
        intro b _
        rw [Finsupp.single_eq_of_ne]
        intro h
        have h' : α 0 = (b : ℕ) := congrFun h 0
        have := b.isLt
        omega
    rw [hPAR, ← hs]; rfl

end part3

end OMA.P257270

theorem OMA.solution : type_of% @OMA.S_mo_257270.main :=
  ⟨fun _ K => ⟨⟨OMA.P257270.DC K⟩, fun D I h => OMA.P257270.simple D I h⟩,
    fun _ K D C => OMA.P257270.part2 K D C,
    fun _ D => OMA.P257270.part3 D,
    fun _ hn _ D => OMA.P257270.part4 D hn⟩

