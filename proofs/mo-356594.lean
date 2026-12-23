import OMAStatements.S_mo_356594
import Mathlib
-- Credit: @pankajarm
namespace OMA.S_mo_356594.Pf
open OMA.S_mo_356594

theorem crd_add_zero (R : CommRingData) (x : R.Carrier) : R.add x R.zero = x := by
  rw [R.add_comm]; exact R.zero_add x

theorem crd_mul_zero (R : CommRingData) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  have h1 : R.mul a R.zero = R.add (R.mul a R.zero) (R.mul a R.zero) := by
    rw [← R.mul_add, R.zero_add]
  have h2 := congrArg (fun z => R.add z (R.neg (R.mul a R.zero))) h1
  simp only [R.add_neg, R.add_assoc] at h2
  rw [crd_add_zero] at h2
  exact h2.symm

instance crdCommRing (R : CommRingData) : CommRing R.Carrier where
  zero := R.zero
  one := R.one
  add := R.add
  neg := R.neg
  mul := R.mul
  sub a b := R.add a (R.neg b)
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := crd_add_zero R
  add_comm := R.add_comm
  nsmul n x := @nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩ n x
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul z x := @zsmulRec _ ⟨R.zero⟩ ⟨R.add⟩ ⟨R.neg⟩ (@nsmulRec _ ⟨R.zero⟩ ⟨R.add⟩) z x
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by
    show R.add (R.neg a) a = R.zero
    rw [R.add_comm]; exact R.add_neg a
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one a := by
    show R.mul a R.one = a
    rw [R.mul_comm]; exact R.one_mul a
  zero_mul a := by
    show R.mul R.zero a = R.zero
    rw [R.mul_comm]; exact crd_mul_zero R a
  mul_zero := crd_mul_zero R
  left_distrib := R.mul_add
  right_distrib a b c := by
    show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
    rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]
  mul_comm := R.mul_comm
  sub_eq_add_neg _ _ := rfl

variable {R : CommRingData} {d : Nat}

theorem rFinSum_eq : ∀ {m : Nat} (f : Fin m → R.Carrier), rFinSum R f = ∑ i, f i
  | 0, _ => rfl
  | m + 1, f => by
    rw [Fin.sum_univ_succ, ← rFinSum_eq (fun i => f i.succ)]
    rfl

theorem vecPair_eq (φ u : Fin d → R.Carrier) : vecPair R φ u = φ ⬝ᵥ u := by
  unfold vecPair; rw [rFinSum_eq]; rfl

theorem matPair_eq (Λ : Fin d → Fin d → R.Carrier) (u v : Fin d → R.Carrier) :
    matPair R Λ u v = ∑ i, ∑ j, Λ i j * (u i * v j) := by
  unfold matPair; rw [rFinSum_eq]; congr 1; funext i; rw [rFinSum_eq]; rfl

theorem stdBasis_eq (i : Fin d) : stdBasis R d i = fun j => if i = j then 1 else 0 := rfl

theorem dot_std (φ : Fin d → R.Carrier) (k : Fin d) : φ ⬝ᵥ stdBasis R d k = φ k := by
  simp [dotProduct, stdBasis_eq]

theorem vec_expand (u : Fin d → R.Carrier) : u = ∑ k, u k • stdBasis R d k :=
  pi_eq_sum_univ u

def mulL (A : FinFreeAlg R d) :
    (Fin d → R.Carrier) →ₗ[R.Carrier] (Fin d → R.Carrier) →ₗ[R.Carrier] (Fin d → R.Carrier) :=
  LinearMap.mk₂ R.Carrier A.mul (fun a b c => A.add_mul a b c) (fun r a b => A.smul_mul r a b)
    (fun a b c => A.mul_add a b c) (fun r a b => A.mul_smul r a b)

theorem mulL_apply (A : FinFreeAlg R d) (a b : Fin d → R.Carrier) : mulL A a b = A.mul a b := rfl

theorem mul_expand_l (A : FinFreeAlg R d) (u a : Fin d → R.Carrier) :
    A.mul u a = ∑ k, u k • A.mul (stdBasis R d k) a := by
  conv_lhs => rw [vec_expand u]
  rw [← mulL_apply, map_sum]; simp [mulL_apply]

theorem mul_expand_r (A : FinFreeAlg R d) (a u : Fin d → R.Carrier) :
    A.mul a u = ∑ k, u k • A.mul a (stdBasis R d k) := by
  conv_lhs => rw [vec_expand u]
  rw [← mulL_apply, map_sum]; simp [mulL_apply]

theorem mul_add' (A : FinFreeAlg R d) (a b c : Fin d → R.Carrier) :
    A.mul a (b + c) = A.mul a b + A.mul a c := A.mul_add a b c
theorem add_mul' (A : FinFreeAlg R d) (a b c : Fin d → R.Carrier) :
    A.mul (a + b) c = A.mul a c + A.mul b c := A.add_mul a b c
theorem mul_smul' (A : FinFreeAlg R d) (r : R.Carrier) (a b : Fin d → R.Carrier) :
    A.mul a (r • b) = r • A.mul a b := A.mul_smul r a b
theorem smul_mul' (A : FinFreeAlg R d) (r : R.Carrier) (a b : Fin d → R.Carrier) :
    A.mul (r • a) b = r • A.mul a b := A.smul_mul r a b
theorem mul_zero' (A : FinFreeAlg R d) (a : Fin d → R.Carrier) : A.mul a 0 = 0 := by
  rw [← mulL_apply]; simp
theorem zero_mul' (A : FinFreeAlg R d) (a : Fin d → R.Carrier) : A.mul 0 a = 0 := by
  rw [← mulL_apply]; simp

theorem linear_ext (f g : (Fin d → R.Carrier) →ₗ[R.Carrier] R.Carrier)
    (h : ∀ k, f (stdBasis R d k) = g (stdBasis R d k)) (u : Fin d → R.Carrier) : f u = g u := by
  rw [vec_expand u]; simp [map_sum, h]

theorem dl_apply (A : FinFreeAlg R d) (a φ : Fin d → R.Carrier) (k : Fin d) :
    daLeftAct A a φ k = φ ⬝ᵥ A.mul (stdBasis R d k) a := vecPair_eq _ _
theorem dr_apply (A : FinFreeAlg R d) (φ b : Fin d → R.Carrier) (k : Fin d) :
    daRightAct A φ b k = φ ⬝ᵥ A.mul b (stdBasis R d k) := vecPair_eq _ _

theorem dl_pair (A : FinFreeAlg R d) (a φ u : Fin d → R.Carrier) :
    daLeftAct A a φ ⬝ᵥ u = φ ⬝ᵥ A.mul u a := by
  rw [mul_expand_l, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul, ← dl_apply]
  simp only [dotProduct, mul_comm]

theorem dr_pair (A : FinFreeAlg R d) (φ b u : Fin d → R.Carrier) :
    daRightAct A φ b ⬝ᵥ u = φ ⬝ᵥ A.mul b u := by
  rw [mul_expand_r, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul, ← dr_apply]
  simp only [dotProduct, mul_comm]

end OMA.S_mo_356594.Pf
namespace OMA.S_mo_356594.Pf
open OMA.S_mo_356594

variable {R : CommRingData} {d : Nat}

theorem std_dot (k : Fin d) (φ : Fin d → R.Carrier) : stdBasis R d k ⬝ᵥ φ = φ k := by
  rw [dotProduct_comm, dot_std]

theorem std_symm (i j : Fin d) : stdBasis R d i j = stdBasis R d j i := by
  simp only [stdBasis_eq]; by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

section DA
variable (A : FinFreeAlg R d)

theorem dl_add_r (a φ ψ : Fin d → R.Carrier) :
    daLeftAct A a (φ + ψ) = daLeftAct A a φ + daLeftAct A a ψ := by
  funext k; simp only [Pi.add_apply, dl_apply, add_dotProduct]
theorem dl_zero_r (a : Fin d → R.Carrier) : daLeftAct A a 0 = 0 := by
  funext k; simp only [Pi.zero_apply, dl_apply, zero_dotProduct]
theorem dl_add_l (a b φ : Fin d → R.Carrier) :
    daLeftAct A (a + b) φ = daLeftAct A a φ + daLeftAct A b φ := by
  funext k; simp only [Pi.add_apply, dl_apply, mul_add', dotProduct_add]
theorem dl_zero_l (φ : Fin d → R.Carrier) : daLeftAct A 0 φ = 0 := by
  funext k; simp only [Pi.zero_apply, dl_apply, mul_zero', dotProduct_zero]
theorem dl_mul (a b φ : Fin d → R.Carrier) :
    daLeftAct A (A.mul a b) φ = daLeftAct A a (daLeftAct A b φ) := by
  funext k; rw [dl_apply, dl_apply, dl_pair, A.mul_assoc]
theorem dl_one (φ : Fin d → R.Carrier) : daLeftAct A A.one φ = φ := by
  funext k; rw [dl_apply, A.mul_one, dot_std]
theorem dl_dr (a φ b : Fin d → R.Carrier) :
    daLeftAct A a (daRightAct A φ b) = daRightAct A (daLeftAct A a φ) b := by
  funext k; rw [dl_apply, dr_apply, dr_pair, dl_pair, A.mul_assoc]
theorem dr_add_l (φ ψ b : Fin d → R.Carrier) :
    daRightAct A (φ + ψ) b = daRightAct A φ b + daRightAct A ψ b := by
  funext k; simp only [Pi.add_apply, dr_apply, add_dotProduct]
theorem dr_zero_l (b : Fin d → R.Carrier) : daRightAct A 0 b = 0 := by
  funext k; simp only [Pi.zero_apply, dr_apply, zero_dotProduct]
theorem dr_smul_one (r : R.Carrier) (φ : Fin d → R.Carrier) :
    daRightAct A φ (r • A.one) = r • φ := by
  funext k; rw [dr_apply, smul_mul', A.one_mul, dotProduct_smul, dot_std]; rfl
theorem dl_smul_one (r : R.Carrier) (φ : Fin d → R.Carrier) :
    daLeftAct A (r • A.one) φ = r • φ := by
  funext k; rw [dl_apply, mul_smul', A.mul_one, dotProduct_smul, dot_std]; rfl
theorem dl_smul_r (a : Fin d → R.Carrier) (r : R.Carrier) (φ : Fin d → R.Carrier) :
    daLeftAct A a (r • φ) = r • daLeftAct A a φ := by
  funext k; simp only [Pi.smul_apply, dl_apply, smul_dotProduct]
theorem dr_std (i : Fin d) (a : Fin d → R.Carrier) (k : Fin d) :
    daRightAct A (stdBasis R d i) a k = A.mul a (stdBasis R d k) i := by
  rw [dr_apply, std_dot]
theorem dl_std (j : Fin d) (b : Fin d → R.Carrier) (l : Fin d) :
    daLeftAct A b (stdBasis R d j) l = A.mul (stdBasis R d l) b j := by
  rw [dl_apply, std_dot]

end DA

def matB (Λ : Fin d → Fin d → R.Carrier) :
    (Fin d → R.Carrier) →ₗ[R.Carrier] (Fin d → R.Carrier) →ₗ[R.Carrier] R.Carrier :=
  LinearMap.mk₂ R.Carrier (matPair R Λ)
    (fun u u' v => by
      simp only [matPair_eq, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib])
    (fun r u v => by
      simp only [matPair_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    (fun u v v' => by
      simp only [matPair_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun r u v => by
      simp only [matPair_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

theorem matB_apply (Λ : Fin d → Fin d → R.Carrier) (u v : Fin d → R.Carrier) :
    matB Λ u v = matPair R Λ u v := rfl

theorem mp_add_l (Λ Λ' : Fin d → Fin d → R.Carrier) (u v : Fin d → R.Carrier) :
    matPair R (Λ + Λ') u v = matPair R Λ u v + matPair R Λ' u v := by
  simp only [matPair_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem mp_zero_l (u v : Fin d → R.Carrier) : matPair R (0 : Fin d → Fin d → R.Carrier) u v = 0 := by
  simp only [matPair_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero]

theorem mp_std (Λ : Fin d → Fin d → R.Carrier) (i j : Fin d) :
    matPair R Λ (stdBasis R d i) (stdBasis R d j) = Λ i j := by
  simp [matPair_eq, stdBasis_eq]

def op (φ ψ : Fin d → R.Carrier) : Fin d → Fin d → R.Carrier := fun i j => φ i * ψ j

theorem mp_op (φ ψ u v : Fin d → R.Carrier) :
    matPair R (op φ ψ) u v = (φ ⬝ᵥ u) * (ψ ⬝ᵥ v) := by
  simp only [matPair_eq, op, dotProduct]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

section DAE
variable (A : FinFreeAlg R d)

theorem dae_pair (a b : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier)
    (u v : Fin d → R.Carrier) :
    matPair R (daeLeftAct A a b Λ) u v = matPair R Λ (A.mul u a) (A.mul b v) := by
  rw [matPair_eq, mul_expand_l A u a, mul_expand_r A b v, ← matB_apply Λ]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, matB_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp only [daeLeftAct]; ring

theorem daeR_pair (a b : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier)
    (u v : Fin d → R.Carrier) :
    matPair R (daeRightAct A Λ a b) u v = matPair R Λ (A.mul a u) (A.mul v b) := by
  rw [matPair_eq, mul_expand_r A a u, mul_expand_l A v b, ← matB_apply Λ]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, matB_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp only [daeRightAct]; ring

theorem dae_comp (a b a' b' : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A a b (daeLeftAct A a' b' Λ) = daeLeftAct A (A.mul a a') (A.mul b' b) Λ := by
  funext i j
  show matPair R _ _ _ = matPair R _ _ _
  rw [dae_pair, A.mul_assoc, A.mul_assoc]

theorem dae_LR (a b a' b' : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A a b (daeRightAct A Λ a' b') = daeRightAct A (daeLeftAct A a b Λ) a' b' := by
  funext i j
  show matPair R _ _ _ = matPair R _ _ _
  rw [dae_pair, daeR_pair, A.mul_assoc, A.mul_assoc]

theorem dae_add (a b : Fin d → R.Carrier) (Λ Λ' : Fin d → Fin d → R.Carrier) :
    daeLeftAct A a b (Λ + Λ') = daeLeftAct A a b Λ + daeLeftAct A a b Λ' := by
  funext i j; exact mp_add_l _ _ _ _
theorem dae_zero (a b : Fin d → R.Carrier) :
    daeLeftAct A a b (0 : Fin d → Fin d → R.Carrier) = 0 := by
  funext i j; exact mp_zero_l _ _
theorem dae_add_a (a a' b : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A (a + a') b Λ = daeLeftAct A a b Λ + daeLeftAct A a' b Λ := by
  funext i j
  show matPair R _ _ _ = matPair R _ _ _ + matPair R _ _ _
  rw [mul_add', ← matB_apply, map_add]; rfl
theorem dae_add_b (a b b' : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A a (b + b') Λ = daeLeftAct A a b Λ + daeLeftAct A a b' Λ := by
  funext i j
  show matPair R _ _ _ = matPair R _ _ _ + matPair R _ _ _
  rw [add_mul', ← matB_apply, map_add]; rfl
theorem dae_zero_a (b : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A 0 b Λ = 0 := by
  funext i j
  show matPair R _ _ _ = 0
  rw [mul_zero', ← matB_apply, map_zero]; rfl
theorem dae_zero_b (a : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) :
    daeLeftAct A a 0 Λ = 0 := by
  funext i j
  show matPair R _ _ _ = 0
  rw [zero_mul', ← matB_apply, map_zero]
theorem dae_one (Λ : Fin d → Fin d → R.Carrier) : daeLeftAct A A.one A.one Λ = Λ := by
  funext i j
  show matPair R _ _ _ = _
  rw [A.mul_one, A.one_mul, mp_std]

theorem op_dr (φ ψ b : Fin d → R.Carrier) :
    op φ (daRightAct A ψ b) = daeLeftAct A A.one b (op φ ψ) := by
  funext i j
  show _ = matPair R _ _ _
  rw [mp_op, A.mul_one, dot_std, ← dr_apply]; rfl
theorem op_dl (φ ψ b : Fin d → R.Carrier) :
    op φ (daLeftAct A b ψ) = daeRightAct A (op φ ψ) A.one b := by
  funext i j
  show _ = matPair R _ _ _
  rw [mp_op, A.one_mul, dot_std, ← dl_apply]; rfl
theorem op_drl (φ ψ a : Fin d → R.Carrier) :
    op (daRightAct A φ a) ψ = daeRightAct A (op φ ψ) a A.one := by
  funext i j
  show _ = matPair R _ _ _
  rw [mp_op, A.mul_one, dot_std, ← dr_apply]; rfl

theorem sum_op (Λ : Fin d → Fin d → R.Carrier) :
    ∑ i, ∑ j, op (stdBasis R d i) (Λ i j • stdBasis R d j) = Λ := by
  funext p q
  simp [Finset.sum_apply, op, stdBasis_eq]

theorem fwd_bal (Λ : Fin d → Fin d → R.Carrier) (a b : Fin d → R.Carrier) :
    daeRightAct A Λ a b =
      ∑ i, ∑ j, op (daRightAct A (stdBasis R d i) a) (Λ i j • daLeftAct A b (stdBasis R d j)) := by
  funext p q
  simp only [Finset.sum_apply, op, Pi.smul_apply, smul_eq_mul, dr_std, dl_std]
  show matPair R _ _ _ = _
  rw [matPair_eq]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem fwd_lsmul (Λ : Fin d → Fin d → R.Carrier) (a : Fin d → R.Carrier) :
    daeLeftAct A a A.one Λ =
      ∑ i, ∑ j, op (daLeftAct A a (stdBasis R d i)) (Λ i j • stdBasis R d j) := by
  funext p q
  simp only [Finset.sum_apply, op, Pi.smul_apply, smul_eq_mul, dl_std]
  show matPair R _ _ _ = _
  rw [matPair_eq, A.one_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [std_symm q j]; ring

end DAE

end OMA.S_mo_356594.Pf
namespace OMA.S_mo_356594.Pf
open OMA.S_mo_356594

variable {R : CommRingData} {d : Nat}

section T
variable {α β : Type} {N : RightAct R d α} {M : LeftAct R d β}

def tadd : TensA N M → TensA N M → TensA N M :=
  Quot.map₂ (· ++ ·) (fun a _ _ h => TensARel.append_cong (TensARel.refl a) h)
    (fun _ _ b h => TensARel.append_cong h (TensARel.refl b))

def tmk (l : List (α × β)) : TensA N M := Quot.mk _ l

instance tensAAdd : Add (TensA N M) := ⟨tadd⟩
instance tensAZero : Zero (TensA N M) := ⟨Quot.mk _ []⟩

theorem tq_ind {P : TensA N M → Prop} (h : ∀ l, P (tmk l)) : ∀ x, P x := Quot.ind h

theorem tq_add (l₁ l₂ : List (α × β)) :
    (tmk l₁ : TensA N M) + tmk l₂ = tmk (l₁ ++ l₂) := rfl

instance tensACM : AddCommMonoid (TensA N M) where
  add_assoc := by
    intro x y z
    induction x using tq_ind; induction y using tq_ind; induction z using tq_ind
    simp only [tq_add, List.append_assoc]
  zero_add := by
    intro x; induction x using tq_ind; rfl
  add_zero := by
    intro x; induction x using tq_ind
    show tmk (_ ++ []) = _; rw [List.append_nil]
  add_comm := by
    intro x y; induction x using tq_ind; induction y using tq_ind
    exact Quot.sound (TensARel.append_comm _ _)
  nsmul := nsmulRec

theorem tq_nil : (tmk [] : TensA N M) = 0 := rfl

theorem tq_cons (p : α × β) (l : List (α × β)) :
    (tmk (p :: l) : TensA N M) = tensAPure p.1 p.2 + tmk l := rfl

theorem tind {P : TensA N M → Prop} (h0 : P 0) (hp : ∀ n m, P (tensAPure n m))
    (ha : ∀ x y, P x → P y → P (x + y)) : ∀ x, P x := by
  intro x; induction x using tq_ind with | h l => ?_
  induction l with
  | nil => exact h0
  | cons p l ih => rw [tq_cons]; exact ha _ _ (hp _ _) ih

theorem pure_addL (n₁ n₂ : α) (m : β) :
    (tensAPure (N.add n₁ n₂) m : TensA N M) = tensAPure n₁ m + tensAPure n₂ m :=
  Quot.sound (TensARel.add_left _ _ _)
theorem pure_addR (n : α) (m₁ m₂ : β) :
    (tensAPure n (M.add m₁ m₂) : TensA N M) = tensAPure n m₁ + tensAPure n m₂ :=
  Quot.sound (TensARel.add_right _ _ _)
theorem pure_zeroL (m : β) : (tensAPure N.zero m : TensA N M) = 0 :=
  Quot.sound (TensARel.zero_left _)
theorem pure_zeroR (n : α) : (tensAPure n M.zero : TensA N M) = 0 :=
  Quot.sound (TensARel.zero_right _)
theorem pure_bal (n : α) (a : Fin d → R.Carrier) (m : β) :
    (tensAPure (N.rsmul n a) m : TensA N M) = tensAPure n (M.lsmul a m) :=
  Quot.sound (TensARel.act_bal _ _ _)

structure TBil (N : RightAct R d α) (M : LeftAct R d β) {Z : Type} [AddCommMonoid Z]
    (f : α → β → Z) : Prop where
  addL : ∀ n₁ n₂ m, f (N.add n₁ n₂) m = f n₁ m + f n₂ m
  addR : ∀ n m₁ m₂, f n (M.add m₁ m₂) = f n m₁ + f n m₂
  zeroL : ∀ m, f N.zero m = 0
  zeroR : ∀ n, f n M.zero = 0
  bal : ∀ n a m, f (N.rsmul n a) m = f n (M.lsmul a m)

def lsumT {Z : Type} [AddCommMonoid Z] (f : α → β → Z) (l : List (α × β)) : Z :=
  (l.map fun p => f p.1 p.2).sum

theorem lsumT_append {Z : Type} [AddCommMonoid Z] (f : α → β → Z) (l₁ l₂ : List (α × β)) :
    lsumT f (l₁ ++ l₂) = lsumT f l₁ + lsumT f l₂ := by
  simp [lsumT, List.map_append, List.sum_append]

theorem lsumT_resp {Z : Type} [AddCommMonoid Z] (f : α → β → Z) (hf : TBil N M f)
    (l₁ l₂ : List (α × β)) (h : TensARel N M l₁ l₂) : lsumT f l₁ = lsumT f l₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append_cong _ _ ih1 ih2 => rw [lsumT_append, lsumT_append, ih1, ih2]
  | append_comm l₁ l₂ => rw [lsumT_append, lsumT_append, add_comm]
  | add_left n₁ n₂ m => simp [lsumT, hf.addL]
  | add_right n m₁ m₂ => simp [lsumT, hf.addR]
  | zero_left m => simp [lsumT, hf.zeroL]
  | zero_right n => simp [lsumT, hf.zeroR]
  | act_bal n a m => simp [lsumT, hf.bal]

def tlift {Z : Type} [AddCommMonoid Z] (f : α → β → Z) (hf : TBil N M f) : TensA N M →+ Z where
  toFun := Quot.lift (lsumT f) (lsumT_resp f hf)
  map_zero' := rfl
  map_add' := by
    intro x y; induction x using tq_ind; induction y using tq_ind
    exact lsumT_append f _ _

theorem tlift_pure {Z : Type} [AddCommMonoid Z] (f : α → β → Z) (hf : TBil N M f) (n : α) (m : β) :
    tlift f hf (tensAPure n m) = f n m := by
  show lsumT f [(n, m)] = f n m
  simp [lsumT]

theorem text {Z : Type} [AddCommMonoid Z] (F G : TensA N M →+ Z)
    (h : ∀ n m, F (tensAPure n m) = G (tensAPure n m)) : F = G := by
  ext x
  induction x using tind with
  | h0 => simp
  | hp n m => exact h n m
  | ha x y hx hy => simp [map_add, hx, hy]

end T

section NAe
variable {A : FinFreeAlg R d} {X : Bimod A}

def nadd : NuAe A X → NuAe A X → NuAe A X :=
  Quot.map₂ (· ++ ·) (fun a _ _ h => NuAeRel.append_cong (NuAeRel.refl a) h)
    (fun _ _ b h => NuAeRel.append_cong h (NuAeRel.refl b))

def nmk (l : List ((Fin d → Fin d → R.Carrier) × X.Carrier)) : NuAe A X := Quot.mk _ l

instance nuAeAdd : Add (NuAe A X) := ⟨nadd⟩
instance nuAeZero : Zero (NuAe A X) := ⟨Quot.mk _ []⟩

theorem nq_ind {P : NuAe A X → Prop} (h : ∀ l, P (nmk l)) : ∀ x, P x := Quot.ind h

theorem nq_add (l₁ l₂ : List ((Fin d → Fin d → R.Carrier) × X.Carrier)) :
    (nmk l₁ : NuAe A X) + nmk l₂ = nmk (l₁ ++ l₂) := rfl

instance nuAeCM : AddCommMonoid (NuAe A X) where
  add_assoc := by
    intro x y z
    induction x using nq_ind; induction y using nq_ind; induction z using nq_ind
    simp only [nq_add, List.append_assoc]
  zero_add := by
    intro x; induction x using nq_ind; rfl
  add_zero := by
    intro x; induction x using nq_ind
    show nmk (_ ++ []) = _; rw [List.append_nil]
  add_comm := by
    intro x y; induction x using nq_ind; induction y using nq_ind
    exact Quot.sound (NuAeRel.append_comm _ _)
  nsmul := nsmulRec

theorem nq_cons (p : (Fin d → Fin d → R.Carrier) × X.Carrier) l :
    (nmk (p :: l) : NuAe A X) = nuAePure p.1 p.2 + nmk l := rfl

theorem nind {P : NuAe A X → Prop} (h0 : P 0) (hp : ∀ Λ x, P (nuAePure Λ x))
    (ha : ∀ x y, P x → P y → P (x + y)) : ∀ x, P x := by
  intro x; induction x using nq_ind with | h l => ?_
  induction l with
  | nil => exact h0
  | cons p l ih => rw [nq_cons]; exact ha _ _ (hp _ _) ih

theorem npure_addL (Λ₁ Λ₂ : Fin d → Fin d → R.Carrier) (x : X.Carrier) :
    (nuAePure (Λ₁ + Λ₂) x : NuAe A X) = nuAePure Λ₁ x + nuAePure Λ₂ x :=
  Quot.sound (NuAeRel.add_left _ _ _)
theorem npure_addR (Λ : Fin d → Fin d → R.Carrier) (x₁ x₂ : X.Carrier) :
    (nuAePure Λ (X.add x₁ x₂) : NuAe A X) = nuAePure Λ x₁ + nuAePure Λ x₂ :=
  Quot.sound (NuAeRel.add_right _ _ _)
theorem npure_zeroL (x : X.Carrier) : (nuAePure 0 x : NuAe A X) = 0 :=
  Quot.sound (NuAeRel.zero_left _)
theorem npure_zeroR (Λ : Fin d → Fin d → R.Carrier) : (nuAePure Λ X.zero : NuAe A X) = 0 :=
  Quot.sound (NuAeRel.zero_right _)
theorem npure_bal (Λ : Fin d → Fin d → R.Carrier) (a b : Fin d → R.Carrier) (x : X.Carrier) :
    (nuAePure (daeRightAct A Λ a b) x : NuAe A X) = nuAePure Λ (X.lsmul a (X.rsmul x b)) :=
  Quot.sound (NuAeRel.act_bal _ _ _ _)

structure NBil (A : FinFreeAlg R d) (X : Bimod A) {Z : Type} [AddCommMonoid Z]
    (f : (Fin d → Fin d → R.Carrier) → X.Carrier → Z) : Prop where
  addL : ∀ Λ₁ Λ₂ x, f (Λ₁ + Λ₂) x = f Λ₁ x + f Λ₂ x
  addR : ∀ Λ x₁ x₂, f Λ (X.add x₁ x₂) = f Λ x₁ + f Λ x₂
  zeroL : ∀ x, f 0 x = 0
  zeroR : ∀ Λ, f Λ X.zero = 0
  bal : ∀ Λ a b x, f (daeRightAct A Λ a b) x = f Λ (X.lsmul a (X.rsmul x b))

def lsumN {Z : Type} [AddCommMonoid Z] (f : (Fin d → Fin d → R.Carrier) → X.Carrier → Z)
    (l : List ((Fin d → Fin d → R.Carrier) × X.Carrier)) : Z :=
  (l.map fun p => f p.1 p.2).sum

theorem lsumN_append {Z : Type} [AddCommMonoid Z] (f : (Fin d → Fin d → R.Carrier) → X.Carrier → Z)
    l₁ l₂ : lsumN f (l₁ ++ l₂) = lsumN f l₁ + lsumN f l₂ := by
  simp [lsumN, List.map_append, List.sum_append]

theorem lsumN_resp {Z : Type} [AddCommMonoid Z] (f : (Fin d → Fin d → R.Carrier) → X.Carrier → Z)
    (hf : NBil A X f) l₁ l₂ (h : NuAeRel A X l₁ l₂) : lsumN f l₁ = lsumN f l₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | append_cong _ _ ih1 ih2 => rw [lsumN_append, lsumN_append, ih1, ih2]
  | append_comm l₁ l₂ => rw [lsumN_append, lsumN_append, add_comm]
  | add_left Λ₁ Λ₂ x =>
    simp only [lsumN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact hf.addL Λ₁ Λ₂ x
  | add_right Λ x₁ x₂ => simp [lsumN, hf.addR]
  | zero_left x =>
    simp only [lsumN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact hf.zeroL x
  | zero_right Λ => simp [lsumN, hf.zeroR]
  | act_bal Λ a b x => simp [lsumN, hf.bal]

def nlift {Z : Type} [AddCommMonoid Z] (f : (Fin d → Fin d → R.Carrier) → X.Carrier → Z)
    (hf : NBil A X f) : NuAe A X →+ Z where
  toFun := Quot.lift (lsumN f) (lsumN_resp f hf)
  map_zero' := rfl
  map_add' := by
    intro x y; induction x using nq_ind; induction y using nq_ind
    exact lsumN_append f _ _

theorem nlift_pure {Z : Type} [AddCommMonoid Z] (f : (Fin d → Fin d → R.Carrier) → X.Carrier → Z)
    (hf : NBil A X f) Λ x : nlift f hf (nuAePure Λ x) = f Λ x := by
  show lsumN f [(Λ, x)] = f Λ x
  simp [lsumN]

theorem next {Z : Type} [AddCommMonoid Z] (F G : NuAe A X →+ Z)
    (h : ∀ Λ x, F (nuAePure Λ x) = G (nuAePure Λ x)) : F = G := by
  ext x
  induction x using nind with
  | h0 => simp
  | hp Λ x => exact h Λ x
  | ha x y hx hy => simp [map_add, hx, hy]

end NAe

end OMA.S_mo_356594.Pf
namespace OMA.S_mo_356594.Pf
open OMA.S_mo_356594

variable {R : CommRingData} {d : Nat}

structure LCompat (A : FinFreeAlg R d) {α : Type} (N : RightAct R d α)
    (L : (Fin d → R.Carrier) → α → α) : Prop where
  add : ∀ a n₁ n₂, L a (N.add n₁ n₂) = N.add (L a n₁) (L a n₂)
  zero : ∀ a, L a N.zero = N.zero
  bal : ∀ a n b, L a (N.rsmul n b) = N.rsmul (L a n) b
  addA : ∀ a b n, L (a + b) n = N.add (L a n) (L b n)
  zeroA : ∀ n, L 0 n = N.zero
  mul : ∀ a b n, L (A.mul a b) n = L a (L b n)
  one : ∀ n, L A.one n = n

section LT
variable {A : FinFreeAlg R d} {α β : Type} {N : RightAct R d α} (M : LeftAct R d β)
  {L : (Fin d → R.Carrier) → α → α} (hL : LCompat A N L)
include hL

theorem actT_bil (a : Fin d → R.Carrier) :
    TBil N M (fun n m => (tensAPure (L a n) m : TensA N M)) where
  addL n₁ n₂ m := by simp only [hL.add, pure_addL]
  addR n m₁ m₂ := pure_addR _ _ _
  zeroL m := by simp only [hL.zero, pure_zeroL]
  zeroR n := pure_zeroR _
  bal n b m := by simp only [hL.bal, pure_bal]

def actT (a : Fin d → R.Carrier) : TensA N M →+ TensA N M := tlift _ (actT_bil M hL a)

theorem actT_pure (a : Fin d → R.Carrier) (n : α) (m : β) :
    actT M hL a (tensAPure n m) = tensAPure (L a n) m := tlift_pure _ _ _ _

def leftModT : LeftModOn A (TensA N M) where
  zero := 0
  add := (· + ·)
  lsmul a := actT M hL a
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  lsmul_add a x y := map_add _ x y
  add_lsmul a b x := by
    have h : actT M hL (a + b) = actT M hL a + actT M hL b := text _ _ fun n m => by
      simp only [AddMonoidHom.add_apply, actT_pure, hL.addA, pure_addL]
    exact congrArg (fun F => F x) h
  lsmul_zero a := map_zero _
  zero_lsmul x := by
    have h : actT M hL 0 = 0 := text _ _ fun n m => by
      simp only [AddMonoidHom.zero_apply, actT_pure, hL.zeroA, pure_zeroL]
    exact congrArg (fun F => F x) h
  lsmul_mul a b x := by
    have h : actT M hL (A.mul a b) = (actT M hL a).comp (actT M hL b) := text _ _ fun n m => by
      simp only [AddMonoidHom.comp_apply, actT_pure, hL.mul]
    exact congrArg (fun F => F x) h
  one_lsmul x := by
    have h : actT M hL A.one = AddMonoidHom.id _ := text _ _ fun n m => by
      simp only [AddMonoidHom.id_apply, actT_pure, hL.one]
    exact congrArg (fun F => F x) h

theorem leftModT_lsmul (a : Fin d → R.Carrier) (n : α) (m : β) :
    (leftModT M hL).lsmul a (tensAPure n m) = tensAPure (L a n) m := actT_pure _ _ _ _ _

end LT

theorem nuA_compat (A : FinFreeAlg R d) : LCompat A (daRightActData A) (daLeftAct A) where
  add a n₁ n₂ := dl_add_r A a n₁ n₂
  zero a := dl_zero_r A a
  bal a n b := dl_dr A a n b
  addA a b n := dl_add_l A a b n
  zeroA n := dl_zero_l A n
  mul a b n := dl_mul A a b n
  one n := dl_one A n

def nuAMod {A : FinFreeAlg R d} (M : LeftMod A) :
    LeftModOn A (TensA (daRightActData A) M.inst.toLeftAct) :=
  leftModT M.inst.toLeftAct (nuA_compat A)

theorem X_compat {A : FinFreeAlg R d} (X : Bimod A) : LCompat A X.toRightAct X.lsmul :=
  ⟨X.lsmul_add, X.lsmul_zero, X.lr_assoc, X.add_lsmul, X.zero_lsmul, X.lsmul_mul, X.one_lsmul⟩

def bimodT {A : FinFreeAlg R d} (X : Bimod A) (M : LeftMod A) :
    LeftModOn A (TensA X.toRightAct M.inst.toLeftAct) :=
  leftModT M.inst.toLeftAct (X_compat X)

section NA
variable (A : FinFreeAlg R d) (X : Bimod A)

theorem nact_bil (a b : Fin d → R.Carrier) :
    NBil A X (fun Λ x => (nuAePure (daeLeftAct A a b Λ) x : NuAe A X)) where
  addL Λ₁ Λ₂ x := by simp only [dae_add, npure_addL]
  addR Λ x₁ x₂ := npure_addR _ _ _
  zeroL x := by simp only [dae_zero, npure_zeroL]
  zeroR Λ := npure_zeroR _
  bal Λ a' b' x := by simp only [dae_LR, npure_bal]

def nact (a b : Fin d → R.Carrier) : NuAe A X →+ NuAe A X := nlift _ (nact_bil A X a b)

theorem nact_pure (a b : Fin d → R.Carrier) (Λ : Fin d → Fin d → R.Carrier) (x : X.Carrier) :
    nact A X a b (nuAePure Λ x) = nuAePure (daeLeftAct A a b Λ) x := nlift_pure _ _ _ _

theorem nact_comp (a b a' b' : Fin d → R.Carrier) :
    (nact A X a b).comp (nact A X a' b') = nact A X (A.mul a a') (A.mul b' b) :=
  next _ _ fun Λ x => by simp only [AddMonoidHom.comp_apply, nact_pure, dae_comp]

theorem nact_comp' (a b a' b' : Fin d → R.Carrier) (t : NuAe A X) :
    nact A X a b (nact A X a' b' t) = nact A X (A.mul a a') (A.mul b' b) t :=
  congrArg (fun F => F t) (nact_comp A X a b a' b')

theorem nact_add_a (a a' b : Fin d → R.Carrier) :
    nact A X (a + a') b = nact A X a b + nact A X a' b :=
  next _ _ fun Λ x => by simp only [AddMonoidHom.add_apply, nact_pure, dae_add_a, npure_addL]
theorem nact_add_b (a b b' : Fin d → R.Carrier) :
    nact A X a (b + b') = nact A X a b + nact A X a b' :=
  next _ _ fun Λ x => by simp only [AddMonoidHom.add_apply, nact_pure, dae_add_b, npure_addL]
theorem nact_zero_a (b : Fin d → R.Carrier) : nact A X 0 b = 0 :=
  next _ _ fun Λ x => by simp only [AddMonoidHom.zero_apply, nact_pure, dae_zero_a, npure_zeroL]
theorem nact_zero_b (a : Fin d → R.Carrier) : nact A X a 0 = 0 :=
  next _ _ fun Λ x => by simp only [AddMonoidHom.zero_apply, nact_pure, dae_zero_b, npure_zeroL]
theorem nact_one : nact A X A.one A.one = AddMonoidHom.id _ :=
  next _ _ fun Λ x => by simp only [AddMonoidHom.id_apply, nact_pure, dae_one]

def nuAeR : RightModOn A (NuAe A X) where
  zero := 0
  add := (· + ·)
  rsmul x b := nact A X A.one b x
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  rsmul_add x y a := map_add _ x y
  add_rsmul x a b := congrArg (fun F => F x) (nact_add_b A X A.one a b)
  rsmul_zero a := map_zero _
  zero_rsmul x := congrArg (fun F => F x) (nact_zero_b A X A.one)
  rsmul_mul x a b := by
    show nact A X A.one (A.mul a b) x = nact A X A.one b (nact A X A.one a x)
    rw [nact_comp', A.mul_one]
  rsmul_one x := congrArg (fun F => F x) (nact_one A X)

theorem nuAeR_rsmul (Λ : Fin d → Fin d → R.Carrier) (x : X.Carrier) (b : Fin d → R.Carrier) :
    (nuAeR A X).rsmul (nuAePure Λ x) b = nuAePure (daeLeftAct A A.one b Λ) x := nact_pure _ _ _ _ _ _

theorem nuAeL_compat : LCompat A (nuAeR A X).toRightAct (fun a t => nact A X a A.one t) where
  add a n₁ n₂ := map_add _ n₁ n₂
  zero a := map_zero _
  bal a n b := by
    show nact A X a A.one (nact A X A.one b n) = nact A X A.one b (nact A X a A.one n)
    rw [nact_comp', nact_comp', A.mul_one, A.one_mul, A.mul_one, A.one_mul]
  addA a b n := congrArg (fun F => F n) (nact_add_a A X a b A.one)
  zeroA n := congrArg (fun F => F n) (nact_zero_a A X A.one)
  mul a b n := by
    show nact A X (A.mul a b) A.one n = nact A X a A.one (nact A X b A.one n)
    rw [nact_comp', A.mul_one]
  one n := congrArg (fun F => F n) (nact_one A X)

def nuAeTensMod (M : LeftMod A) : LeftModOn A (TensA (nuAeR A X).toRightAct M.inst.toLeftAct) :=
  leftModT M.inst.toLeftAct (nuAeL_compat A X)

end NA

end OMA.S_mo_356594.Pf
namespace OMA.S_mo_356594.Pf
open OMA.S_mo_356594

variable {R : CommRingData} {d : Nat}

section ISO
variable (A : FinFreeAlg R d) (X : Bimod A) (M : LeftMod A)

abbrev MZ : LeftMod A := ⟨_, nuAMod M⟩
abbrev MT : LeftMod A := ⟨_, bimodT X (MZ A M)⟩

abbrev T2 := TensA (daRightActData A) (MT A X M).inst.toLeftAct
abbrev T1 := TensA (nuAeR A X).toRightAct M.inst.toLeftAct
abbrev TZ := TensA X.toRightAct (MZ A M).inst.toLeftAct
abbrev TM := TensA (daRightActData A) M.inst.toLeftAct

def P3 (φ : Fin d → R.Carrier) (x : X.Carrier) (ψ : Fin d → R.Carrier) (m : M.Carrier) :
    T2 A X M :=
  tensAPure φ (tensAPure x (tensAPure ψ m : TM A M) : TZ A X M)

theorem pD_add {β : Type} {Q : LeftAct R d β} (φ φ' : Fin d → R.Carrier) (s : β) :
    (tensAPure (φ + φ') s : TensA (daRightActData A) Q) = tensAPure φ s + tensAPure φ' s :=
  pure_addL φ φ' s
theorem pD_zero {β : Type} {Q : LeftAct R d β} (s : β) :
    (tensAPure 0 s : TensA (daRightActData A) Q) = 0 := pure_zeroL s

theorem pZ_addR (x : X.Carrier) (s s' : TM A M) :
    (tensAPure x (s + s') : TZ A X M) = tensAPure x s + tensAPure x s' := pure_addR x s s'
theorem pZ_zeroR (x : X.Carrier) : (tensAPure x (0 : TM A M) : TZ A X M) = 0 := pure_zeroR x
theorem p2_addR (φ : Fin d → R.Carrier) (z z' : TZ A X M) :
    (tensAPure φ (z + z') : T2 A X M) = tensAPure φ z + tensAPure φ z' := pure_addR φ z z'
theorem p2_zeroR (φ : Fin d → R.Carrier) : (tensAPure φ (0 : TZ A X M) : T2 A X M) = 0 :=
  pure_zeroR φ

theorem P3_addφ φ φ' x ψ m : P3 A X M (φ + φ') x ψ m = P3 A X M φ x ψ m + P3 A X M φ' x ψ m :=
  pD_add A _ _ _
theorem P3_zeroφ x ψ m : P3 A X M 0 x ψ m = 0 := pD_zero A _
theorem P3_addψ φ x ψ ψ' m : P3 A X M φ x (ψ + ψ') m = P3 A X M φ x ψ m + P3 A X M φ x ψ' m := by
  unfold P3
  rw [pD_add A ψ ψ' m]
  rw [pZ_addR, p2_addR]
theorem P3_zeroψ φ x m : P3 A X M φ x 0 m = 0 := by
  unfold P3
  rw [pD_zero A m, pZ_zeroR, p2_zeroR]
theorem P3_addx φ x x' ψ m :
    P3 A X M φ (X.add x x') ψ m = P3 A X M φ x ψ m + P3 A X M φ x' ψ m := by
  unfold P3
  rw [show (tensAPure (X.add x x') (tensAPure ψ m : TM A M) : TZ A X M) =
    tensAPure x (tensAPure ψ m : TM A M) + tensAPure x' (tensAPure ψ m : TM A M) from pure_addL _ _ _]
  rw [p2_addR]
theorem P3_zerox φ ψ m : P3 A X M φ X.zero ψ m = 0 := by
  unfold P3
  rw [show (tensAPure X.zero (tensAPure ψ m : TM A M) : TZ A X M) = 0 from pure_zeroL _]
  rw [p2_zeroR]
theorem P3_addm φ x ψ m m' :
    P3 A X M φ x ψ (M.inst.add m m') = P3 A X M φ x ψ m + P3 A X M φ x ψ m' := by
  unfold P3
  rw [show (tensAPure ψ (M.inst.add m m') : TM A M) = tensAPure ψ m + tensAPure ψ m' from
    pure_addR _ _ _]
  rw [pZ_addR, p2_addR]
theorem P3_zerom φ x ψ : P3 A X M φ x ψ M.inst.zero = 0 := by
  unfold P3
  rw [show (tensAPure ψ M.inst.zero : TM A M) = 0 from pure_zeroR _]
  rw [pZ_zeroR, p2_zeroR]

theorem P3_move φ a x b ψ m :
    P3 A X M φ (X.lsmul a (X.rsmul x b)) ψ m = P3 A X M (daRightAct A φ a) x (daLeftAct A b ψ) m := by
  unfold P3
  have h1 : (tensAPure (X.lsmul a (X.rsmul x b)) (tensAPure ψ m : TM A M) : TZ A X M) =
      (MT A X M).inst.lsmul a (tensAPure (X.rsmul x b) (tensAPure ψ m : TM A M)) :=
    (leftModT_lsmul _ (X_compat X) _ _ _).symm
  have h2 : (tensAPure (X.rsmul x b) (tensAPure ψ m : TM A M) : TZ A X M) =
      tensAPure x ((MZ A M).inst.lsmul b (tensAPure ψ m : TM A M)) := pure_bal _ _ _
  have h3 : (MZ A M).inst.lsmul b (tensAPure ψ m : TM A M) = tensAPure (daLeftAct A b ψ) m :=
    leftModT_lsmul _ (nuA_compat A) _ _ _
  rw [h1, ← pure_bal, h2, h3]
  rfl

theorem P3_scal (r : R.Carrier) φ x ψ m : P3 A X M (r • φ) x ψ m = P3 A X M φ x (r • ψ) m := by
  unfold P3
  rw [← dr_smul_one A r φ, ← dl_smul_one A r ψ]
  have h1 : (tensAPure (daRightAct A φ (r • A.one)) (tensAPure x (tensAPure ψ m : TM A M) : TZ A X M)
      : T2 A X M) = tensAPure φ ((MT A X M).inst.lsmul (r • A.one)
        (tensAPure x (tensAPure ψ m : TM A M) : TZ A X M)) := pure_bal _ _ _
  have h2 : (MT A X M).inst.lsmul (r • A.one) (tensAPure x (tensAPure ψ m : TM A M) : TZ A X M) =
      tensAPure (X.lsmul (r • A.one) x) (tensAPure ψ m : TM A M) :=
    leftModT_lsmul _ (X_compat X) _ _ _
  have h3 : X.lsmul (r • A.one) x = X.rsmul x (r • A.one) := X.r_central r x
  have h4 : (tensAPure (X.rsmul x (r • A.one)) (tensAPure ψ m : TM A M) : TZ A X M) =
      tensAPure x ((MZ A M).inst.lsmul (r • A.one) (tensAPure ψ m : TM A M)) := pure_bal _ _ _
  have h5 : (MZ A M).inst.lsmul (r • A.one) (tensAPure ψ m : TM A M) =
      tensAPure (daLeftAct A (r • A.one) ψ) m := leftModT_lsmul _ (nuA_compat A) _ _ _
  rw [h1, h2, h3, h4, h5]

def P3φ (x : X.Carrier) (ψ : Fin d → R.Carrier) (m : M.Carrier) : (Fin d → R.Carrier) →+ T2 A X M :=
  { toFun := fun φ => P3 A X M φ x ψ m, map_zero' := P3_zeroφ A X M x ψ m,
    map_add' := fun φ φ' => P3_addφ A X M φ φ' x ψ m }
def P3ψ (φ : Fin d → R.Carrier) (x : X.Carrier) (m : M.Carrier) : (Fin d → R.Carrier) →+ T2 A X M :=
  { toFun := fun ψ => P3 A X M φ x ψ m, map_zero' := P3_zeroψ A X M φ x m,
    map_add' := fun ψ ψ' => P3_addψ A X M φ x ψ ψ' m }

def Nf (x : X.Carrier) (m : M.Carrier) (Λ : Fin d → Fin d → R.Carrier) : T2 A X M :=
  ∑ i, ∑ j, P3 A X M (stdBasis R d i) x (Λ i j • stdBasis R d j) m

def NfH (x : X.Carrier) (m : M.Carrier) : (Fin d → Fin d → R.Carrier) →+ T2 A X M :=
  { toFun := Nf A X M x m
    map_zero' := by simp only [Nf, Pi.zero_apply, zero_smul, P3_zeroψ, Finset.sum_const_zero]
    map_add' := fun Λ Λ' => by
      simp only [Nf, Pi.add_apply, add_smul, P3_addψ, Finset.sum_add_distrib] }

theorem NfH_apply x m Λ : NfH A X M x m Λ = Nf A X M x m Λ := rfl

theorem P3_expand φ x ψ m : P3 A X M φ x ψ m = Nf A X M x m (op φ ψ) := by
  have e1 : P3 A X M φ x ψ m = P3φ A X M x ψ m φ := rfl
  rw [e1]
  conv_lhs => rw [vec_expand φ]
  rw [map_sum]
  unfold Nf
  refine Finset.sum_congr rfl fun i _ => ?_
  show P3 A X M (φ i • stdBasis R d i) x ψ m = _
  rw [P3_scal]
  have e2 : P3 A X M (stdBasis R d i) x (φ i • ψ) m = P3ψ A X M (stdBasis R d i) x m (φ i • ψ) := rfl
  rw [e2]
  conv_lhs => rw [vec_expand (φ i • ψ)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rfl

end ISO

end OMA.S_mo_356594.Pf
namespace OMA.S_mo_356594.Pf
open OMA.S_mo_356594

variable {R : CommRingData} {d : Nat}

section ISO2
variable (A : FinFreeAlg R d) (X : Bimod A) (M : LeftMod A)

def daeH (a b : Fin d → R.Carrier) : (Fin d → Fin d → R.Carrier) →+ (Fin d → Fin d → R.Carrier) :=
  { toFun := daeLeftAct A a b, map_zero' := dae_zero A a b, map_add' := dae_add A a b }
theorem daeH_apply a b Λ : daeH A a b Λ = daeLeftAct A a b Λ := rfl

theorem P3_balm φ x ψ b m :
    P3 A X M φ x ψ (M.inst.lsmul b m) = P3 A X M φ x (daRightAct A ψ b) m := by
  unfold P3
  rw [show (tensAPure (daRightAct A ψ b) m : TM A M) = tensAPure ψ (M.inst.lsmul b m) from
    pure_bal _ _ _]

theorem Nf_bil (m : M.Carrier) : NBil A X (fun Λ x => Nf A X M x m Λ) where
  addL Λ₁ Λ₂ x := map_add (NfH A X M x m) Λ₁ Λ₂
  addR Λ x₁ x₂ := by simp only [Nf, P3_addx, Finset.sum_add_distrib]
  zeroL x := map_zero (NfH A X M x m)
  zeroR Λ := by simp only [Nf, P3_zerox, Finset.sum_const_zero]
  bal Λ a b x := by
    show Nf A X M x m (daeRightAct A Λ a b) =
      ∑ i, ∑ j, P3 A X M (stdBasis R d i) (X.lsmul a (X.rsmul x b)) (Λ i j • stdBasis R d j) m
    simp only [P3_move]
    simp only [dl_smul_r]
    simp only [P3_expand]
    rw [fwd_bal A Λ a b]
    simp only [← NfH_apply, map_sum]

def Fm (m : M.Carrier) : NuAe A X →+ T2 A X M := nlift _ (Nf_bil A X M m)
theorem Fm_pure m Λ x : Fm A X M m (nuAePure Λ x) = Nf A X M x m Λ := nlift_pure _ _ _ _

theorem F_bil : TBil (nuAeR A X).toRightAct M.inst.toLeftAct (fun t m => Fm A X M m t) where
  addL t₁ t₂ m := map_add _ _ _
  addR t m₁ m₂ := by
    have : Fm A X M (M.inst.add m₁ m₂) = Fm A X M m₁ + Fm A X M m₂ := next _ _ fun Λ x => by
      simp only [AddMonoidHom.add_apply, Fm_pure, Nf, P3_addm, Finset.sum_add_distrib]
    exact congrArg (fun F => F t) this
  zeroL m := map_zero _
  zeroR t := by
    have : Fm A X M M.inst.zero = 0 := next _ _ fun Λ x => by
      simp only [AddMonoidHom.zero_apply, Fm_pure, Nf, P3_zerom, Finset.sum_const_zero]
    exact congrArg (fun F => F t) this
  bal t b m := by
    have : (Fm A X M m).comp (nact A X A.one b) = Fm A X M (M.inst.lsmul b m) :=
      next _ _ fun Λ x => by
        simp only [AddMonoidHom.comp_apply, nact_pure, Fm_pure]
        conv_rhs => unfold Nf
        simp only [P3_balm]
        simp only [P3_expand]
        simp only [op_dr]
        conv_lhs => rw [← sum_op Λ]
        simp only [← daeH_apply, ← NfH_apply, map_sum]
    exact congrArg (fun F => F t) this

def Fwd : T1 A X M →+ T2 A X M := tlift _ (F_bil A X M)
theorem Fwd_pure t m : Fwd A X M (tensAPure t m) = Fm A X M m t := tlift_pure _ _ _ _

def Q1 (Λ : Fin d → Fin d → R.Carrier) (x : X.Carrier) (m : M.Carrier) : T1 A X M :=
  tensAPure (nuAePure Λ x : NuAe A X) m

theorem q_addΛ Λ Λ' x m : Q1 A X M (Λ + Λ') x m = Q1 A X M Λ x m + Q1 A X M Λ' x m := by
  unfold Q1; rw [npure_addL]; exact pure_addL _ _ _
theorem q_zeroΛ x m : Q1 A X M 0 x m = 0 := by
  unfold Q1; rw [npure_zeroL]; exact pure_zeroL _
theorem q_addx Λ x x' m : Q1 A X M Λ (X.add x x') m = Q1 A X M Λ x m + Q1 A X M Λ x' m := by
  unfold Q1; rw [npure_addR]; exact pure_addL _ _ _
theorem q_zerox Λ m : Q1 A X M Λ X.zero m = 0 := by
  unfold Q1; rw [npure_zeroR]; exact pure_zeroL _
theorem q_addm Λ x m m' : Q1 A X M Λ x (M.inst.add m m') = Q1 A X M Λ x m + Q1 A X M Λ x m' :=
  pure_addR _ _ _
theorem q_zerom Λ x : Q1 A X M Λ x M.inst.zero = 0 := pure_zeroR _
theorem q_balR Λ x b m : Q1 A X M Λ x (M.inst.lsmul b m) = Q1 A X M (daeLeftAct A A.one b Λ) x m := by
  unfold Q1; rw [← nuAeR_rsmul]; exact (pure_bal _ _ _).symm
theorem q_bal Λ a b x m :
    Q1 A X M (daeRightAct A Λ a b) x m = Q1 A X M Λ (X.lsmul a (X.rsmul x b)) m := by
  unfold Q1; rw [npure_bal]

def QH (x : X.Carrier) (m : M.Carrier) : (Fin d → Fin d → R.Carrier) →+ T1 A X M :=
  { toFun := fun Λ => Q1 A X M Λ x m, map_zero' := q_zeroΛ A X M x m,
    map_add' := fun Λ Λ' => q_addΛ A X M Λ Λ' x m }
theorem QH_apply x m Λ : QH A X M x m Λ = Q1 A X M Λ x m := rfl

theorem op_add_l (φ φ' ψ : Fin d → R.Carrier) : op (φ + φ') ψ = op φ ψ + op φ' ψ := by
  funext i j; simp [op, add_mul]
theorem op_add_r (φ ψ ψ' : Fin d → R.Carrier) : op φ (ψ + ψ') = op φ ψ + op φ ψ' := by
  funext i j; simp [op, mul_add]
theorem op_zero_l (ψ : Fin d → R.Carrier) : op 0 ψ = 0 := by
  funext i j; simp [op]
theorem op_zero_r (φ : Fin d → R.Carrier) : op φ 0 = 0 := by
  funext i j; simp [op]

theorem h_bil (φ : Fin d → R.Carrier) (x : X.Carrier) :
    TBil (daRightActData A) M.inst.toLeftAct (fun ψ m => Q1 A X M (op φ ψ) x m) where
  addL ψ ψ' m := by
    show Q1 A X M (op φ (ψ + ψ')) x m = _
    rw [op_add_r, q_addΛ]
  addR ψ m m' := q_addm A X M _ _ _ _
  zeroL m := by
    show Q1 A X M (op φ 0) x m = 0
    rw [op_zero_r, q_zeroΛ]
  zeroR ψ := q_zerom A X M _ _
  bal ψ b m := by
    show Q1 A X M (op φ (daRightAct A ψ b)) x m = _
    rw [op_dr, q_balR]

def Hh (φ : Fin d → R.Carrier) (x : X.Carrier) : TM A M →+ T1 A X M := tlift _ (h_bil A X M φ x)
theorem Hh_pure φ x ψ m : Hh A X M φ x (tensAPure ψ m) = Q1 A X M (op φ ψ) x m :=
  tlift_pure _ _ _ _

theorem g_bil (φ : Fin d → R.Carrier) :
    TBil X.toRightAct (MZ A M).inst.toLeftAct (fun x n => Hh A X M φ x n) where
  addL x x' n := by
    have : Hh A X M φ (X.add x x') = Hh A X M φ x + Hh A X M φ x' := text _ _ fun ψ m => by
      simp only [AddMonoidHom.add_apply, Hh_pure, q_addx]
    exact congrArg (fun F => F n) this
  addR x n n' := map_add _ _ _
  zeroL n := by
    have : Hh A X M φ X.zero = 0 := text _ _ fun ψ m => by
      simp only [AddMonoidHom.zero_apply, Hh_pure, q_zerox]
    exact congrArg (fun F => F n) this
  zeroR x := map_zero _
  bal x b n := by
    show Hh A X M φ (X.rsmul x b) n = Hh A X M φ x ((MZ A M).inst.lsmul b n)
    induction n using tind with
    | h0 =>
      rw [show (MZ A M).inst.lsmul b 0 = 0 from (MZ A M).inst.lsmul_zero b, map_zero, map_zero]
    | hp ψ m =>
      rw [show (MZ A M).inst.lsmul b (tensAPure ψ m) = tensAPure (daLeftAct A b ψ) m from
        leftModT_lsmul _ (nuA_compat A) _ _ _]
      rw [Hh_pure, Hh_pure, op_dl, q_bal, X.one_lsmul]
    | ha n n' hn hn' =>
      rw [show (MZ A M).inst.lsmul b (n + n') = (MZ A M).inst.lsmul b n + (MZ A M).inst.lsmul b n'
        from (MZ A M).inst.lsmul_add b n n', map_add, map_add, hn, hn']

def Gg (φ : Fin d → R.Carrier) : TZ A X M →+ T1 A X M := tlift _ (g_bil A X M φ)
theorem Gg_pure φ x n : Gg A X M φ (tensAPure x n) = Hh A X M φ x n := tlift_pure _ _ _ _

end ISO2

end OMA.S_mo_356594.Pf
namespace OMA.S_mo_356594.Pf
open OMA.S_mo_356594

variable {R : CommRingData} {d : Nat}

section ISO3
variable (A : FinFreeAlg R d) (X : Bimod A) (M : LeftMod A)

theorem Hh_addφ (φ φ' : Fin d → R.Carrier) (x : X.Carrier) :
    Hh A X M (φ + φ') x = Hh A X M φ x + Hh A X M φ' x := text _ _ fun ψ m => by
  simp only [AddMonoidHom.add_apply, Hh_pure, op_add_l, q_addΛ]
theorem Hh_zeroφ (x : X.Carrier) : Hh A X M 0 x = 0 := text _ _ fun ψ m => by
  simp only [AddMonoidHom.zero_apply, Hh_pure, op_zero_l, q_zeroΛ]

theorem G_bil : TBil (daRightActData A) (MT A X M).inst.toLeftAct (fun φ z => Gg A X M φ z) where
  addL φ φ' z := by
    have : Gg A X M (φ + φ') = Gg A X M φ + Gg A X M φ' := text _ _ fun x n => by
      rw [AddMonoidHom.add_apply]; erw [Gg_pure, Gg_pure, Gg_pure, Hh_addφ]; rfl
    exact congrArg (fun F => F z) this
  addR φ z z' := map_add _ _ _
  zeroL z := by
    have : Gg A X M 0 = 0 := text _ _ fun x n => by
      rw [AddMonoidHom.zero_apply]; erw [Gg_pure, Hh_zeroφ]; rfl
    exact congrArg (fun F => F z) this
  zeroR φ := map_zero _
  bal φ a z := by
    show Gg A X M (daRightAct A φ a) z = Gg A X M φ ((MT A X M).inst.lsmul a z)
    induction z using tind with
    | h0 =>
      rw [show (MT A X M).inst.lsmul a 0 = 0 from (MT A X M).inst.lsmul_zero a, map_zero, map_zero]
    | hp x n =>
      rw [show (MT A X M).inst.lsmul a (tensAPure x n) = tensAPure (X.lsmul a x) n from
        leftModT_lsmul _ (X_compat X) _ _ _]
      rw [Gg_pure, Gg_pure]
      have : Hh A X M (daRightAct A φ a) x = Hh A X M φ (X.lsmul a x) := text _ _ fun ψ m => by
        rw [Hh_pure, Hh_pure, op_drl, q_bal, X.rsmul_one]
      rw [this]
    | ha z z' hz hz' =>
      rw [show (MT A X M).inst.lsmul a (z + z') = (MT A X M).inst.lsmul a z + (MT A X M).inst.lsmul a z'
        from (MT A X M).inst.lsmul_add a z z', map_add, map_add, hz, hz']

def Gb : T2 A X M →+ T1 A X M := tlift _ (G_bil A X M)
theorem Gb_pure φ z : Gb A X M (tensAPure φ z) = Gg A X M φ z := tlift_pure _ _ _ _
theorem Gb_P3 φ x ψ m : Gb A X M (P3 A X M φ x ψ m) = Q1 A X M (op φ ψ) x m := by
  unfold P3; rw [Gb_pure, Gg_pure, Hh_pure]

theorem GF (t : T1 A X M) : Gb A X M (Fwd A X M t) = t := by
  induction t using tind with
  | h0 => rw [map_zero, map_zero]
  | hp s m =>
    induction s using nind with
    | h0 =>
      rw [show (tensAPure (0 : NuAe A X) m : T1 A X M) = 0 from pure_zeroL m, map_zero, map_zero]
    | hp Λ x =>
      rw [Fwd_pure, Fm_pure]
      unfold Nf
      simp only [map_sum, Gb_P3]
      rw [show (tensAPure (nuAePure Λ x : NuAe A X) m : T1 A X M) = QH A X M x m Λ from rfl]
      conv_rhs => rw [← sum_op Λ]
      simp only [map_sum, QH_apply]
    | ha s s' hs hs' =>
      rw [show (tensAPure (s + s') m : T1 A X M) = tensAPure s m + tensAPure s' m from
        pure_addL s s' m, map_add, map_add, hs, hs']
  | ha t t' ht ht' => rw [map_add, map_add, ht, ht']

theorem FG (y : T2 A X M) : Fwd A X M (Gb A X M y) = y := by
  induction y using tind with
  | h0 => rw [map_zero, map_zero]
  | hp φ z =>
    induction z using tind with
    | h0 => rw [p2_zeroR, map_zero, map_zero]
    | hp x n =>
      induction n using tind with
      | h0 => rw [pZ_zeroR, p2_zeroR, map_zero, map_zero]
      | hp ψ m =>
        show Fwd A X M (Gb A X M (P3 A X M φ x ψ m)) = P3 A X M φ x ψ m
        rw [Gb_P3]; unfold Q1; rw [Fwd_pure, Fm_pure, P3_expand]
      | ha n n' hn hn' => rw [pZ_addR, p2_addR, map_add, map_add, hn, hn']
    | ha z z' hz hz' => rw [p2_addR, map_add, map_add, hz, hz']
  | ha y y' hy hy' => rw [map_add, map_add, hy, hy']

theorem actT_P3 (a : Fin d → R.Carrier) φ x ψ m :
    actT (MT A X M).inst.toLeftAct (nuA_compat A) a (P3 A X M φ x ψ m) =
      P3 A X M (daLeftAct A a φ) x ψ m := actT_pure _ _ _ _ _

theorem Fm_lsmul (a : Fin d → R.Carrier) (m : M.Carrier) (s : NuAe A X) :
    Fm A X M m (nact A X a A.one s) = (nuAMod (MT A X M)).lsmul a (Fm A X M m s) := by
  show _ = actT (MT A X M).inst.toLeftAct (nuA_compat A) a (Fm A X M m s)
  induction s using nind with
  | h0 => rw [map_zero, map_zero, map_zero]
  | hp Λ x =>
    rw [nact_pure, Fm_pure, Fm_pure, fwd_lsmul A Λ a, ← NfH_apply, map_sum]
    simp only [map_sum, NfH_apply]
    conv_rhs => unfold Nf
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← P3_expand]; exact (actT_P3 A X M a _ _ _ _).symm
  | ha s s' hs hs' => rw [map_add, map_add, map_add, hs, hs', map_add]

def isoNak : LeftActIso (nuAeTensMod A X M).toLeftAct (nuAMod (MT A X M)).toLeftAct where
  toFun := Fwd A X M
  invFun := Gb A X M
  left_inv := GF A X M
  right_inv := FG A X M
  map_add x y := map_add (Fwd A X M) x y
  map_lsmul a t := by
    show Fwd A X M ((nuAeTensMod A X M).lsmul a t) = (nuAMod (MT A X M)).lsmul a (Fwd A X M t)
    induction t using tind with
    | h0 =>
      rw [show (nuAeTensMod A X M).lsmul a 0 = 0 from (nuAeTensMod A X M).lsmul_zero a, map_zero]
      exact ((nuAMod (MT A X M)).lsmul_zero a).symm
    | hp s m =>
      rw [show (nuAeTensMod A X M).lsmul a (tensAPure s m) = tensAPure (nact A X a A.one s) m from
        leftModT_lsmul _ (nuAeL_compat A X) _ _ _, Fwd_pure, Fwd_pure, Fm_lsmul]
    | ha t t' ht ht' =>
      rw [show (nuAeTensMod A X M).lsmul a (t + t') =
        (nuAeTensMod A X M).lsmul a t + (nuAeTensMod A X M).lsmul a t' from
        (nuAeTensMod A X M).lsmul_add a t t', map_add, map_add, ht, ht']
      exact ((nuAMod (MT A X M)).lsmul_add a _ _).symm

end ISO3

end OMA.S_mo_356594.Pf
namespace OMA.S_mo_356594.Pf
open OMA.S_mo_356594

variable {R : CommRingData} {d : Nat}

def isoTrans {α β γ : Type} {M : LeftAct R d α} {N : LeftAct R d β} {P : LeftAct R d γ}
    (I : LeftActIso M N) (J : LeftActIso N P) : LeftActIso M P where
  toFun x := J.toFun (I.toFun x)
  invFun z := I.invFun (J.invFun z)
  left_inv x := by rw [J.left_inv, I.left_inv]
  right_inv z := by rw [I.right_inv, J.right_inv]
  map_add x y := by rw [I.map_add, J.map_add]
  map_lsmul a x := by rw [I.map_lsmul, J.map_lsmul]

section Iso
variable {α β : Type} {M : LeftAct R d α} {N : LeftAct R d β} (I : LeftActIso M N)

theorem iso_inj {x y : α} (h : I.toFun x = I.toFun y) : x = y := by
  rw [← I.left_inv x, h, I.left_inv]

theorem iso_inv_add (x y : β) : I.invFun (N.add x y) = M.add (I.invFun x) (I.invFun y) :=
  iso_inj I (by rw [I.map_add, I.right_inv, I.right_inv, I.right_inv])

theorem iso_inv_lsmul (a : Fin d → R.Carrier) (y : β) :
    I.invFun (N.lsmul a y) = M.lsmul a (I.invFun y) :=
  iso_inj I (by rw [I.map_lsmul, I.right_inv, I.right_inv])

theorem iso_zero (hM : ∀ x, M.lsmul 0 x = M.zero) (hN : ∀ y, N.lsmul 0 y = N.zero) :
    I.toFun M.zero = N.zero := by
  rw [← hM M.zero, I.map_lsmul, hN]

theorem iso_inv_zero (hM : ∀ x, M.lsmul 0 x = M.zero) (hN : ∀ y, N.lsmul 0 y = N.zero) :
    I.invFun N.zero = M.zero := by
  rw [← hN N.zero, iso_inv_lsmul, hM]

end Iso

section NuMap
variable {A : FinFreeAlg R d}

abbrev TD (Z : LeftMod A) := TensA (daRightActData A) Z.inst.toLeftAct

theorem nuMap_bil (Z W : LeftMod A) (f : Z.Carrier → W.Carrier)
    (hadd : ∀ x y, f (Z.inst.add x y) = W.inst.add (f x) (f y)) (hzero : f Z.inst.zero = W.inst.zero)
    (hl : ∀ a x, f (Z.inst.lsmul a x) = W.inst.lsmul a (f x)) :
    TBil (daRightActData A) Z.inst.toLeftAct (fun φ z => (tensAPure φ (f z) : TD W)) where
  addL φ φ' z := pure_addL _ _ _
  addR φ z z' := by
    show (tensAPure φ (f (Z.inst.add z z')) : TD W) = _
    rw [hadd]; exact pure_addR _ _ _
  zeroL z := pure_zeroL _
  zeroR φ := by
    show (tensAPure φ (f Z.inst.zero) : TD W) = _
    rw [hzero]; exact pure_zeroR _
  bal φ a z := by
    show (tensAPure (daRightAct A φ a) (f z) : TD W) = tensAPure φ (f (Z.inst.lsmul a z))
    rw [hl]; exact pure_bal _ _ _

def nuMap (Z W : LeftMod A) (f : Z.Carrier → W.Carrier)
    (hadd : ∀ x y, f (Z.inst.add x y) = W.inst.add (f x) (f y)) (hzero : f Z.inst.zero = W.inst.zero)
    (hl : ∀ a x, f (Z.inst.lsmul a x) = W.inst.lsmul a (f x)) : TD Z →+ TD W :=
  tlift _ (nuMap_bil Z W f hadd hzero hl)

theorem nuMap_pure (Z W : LeftMod A) (f : Z.Carrier → W.Carrier) hadd hzero hl φ z :
    nuMap Z W f hadd hzero hl (tensAPure φ z) = tensAPure φ (f z) := tlift_pure _ _ _ _

theorem nuMap_lsmul (Z W : LeftMod A) (f : Z.Carrier → W.Carrier) hadd hzero hl
    (a : Fin d → R.Carrier) (t : TD Z) :
    nuMap Z W f hadd hzero hl ((nuAMod Z).lsmul a t) = (nuAMod W).lsmul a (nuMap Z W f hadd hzero hl t) := by
  show nuMap Z W f hadd hzero hl (actT _ (nuA_compat A) a t) = actT _ (nuA_compat A) a _
  induction t using tind with
  | h0 => rw [map_zero, map_zero, map_zero]
  | hp φ z => rw [actT_pure, nuMap_pure, nuMap_pure, actT_pure]
  | ha t t' ht ht' => rw [map_add, map_add, map_add, ht, ht', map_add]

theorem lmz_lsmul0 (Z : LeftMod A) (x : Z.Carrier) : Z.inst.lsmul 0 x = Z.inst.zero :=
  Z.inst.zero_lsmul x

def nuIso (Z W : LeftMod A) (I : LeftActIso Z.inst.toLeftAct W.inst.toLeftAct) :
    LeftActIso (nuAMod Z).toLeftAct (nuAMod W).toLeftAct where
  toFun := nuMap Z W I.toFun I.map_add (iso_zero I (lmz_lsmul0 Z) (lmz_lsmul0 W)) I.map_lsmul
  invFun := nuMap W Z I.invFun (iso_inv_add I) (iso_inv_zero I (lmz_lsmul0 Z) (lmz_lsmul0 W))
    (iso_inv_lsmul I)
  left_inv t := by
    induction t using tind with
    | h0 => rw [map_zero, map_zero]
    | hp φ z => rw [nuMap_pure, nuMap_pure, I.left_inv]
    | ha t t' ht ht' => rw [map_add, map_add, ht, ht']
  right_inv t := by
    induction t using tind with
    | h0 => rw [map_zero, map_zero]
    | hp φ z => rw [nuMap_pure, nuMap_pure, I.right_inv]
    | ha t t' ht ht' => rw [map_add, map_add, ht, ht']
  map_add x y := map_add _ x y
  map_lsmul a x := nuMap_lsmul Z W _ _ _ _ a x

theorem dsum_lsmul0 (Y P : LeftMod A) (p : Y.Carrier × P.Carrier) :
    (DirectSumAct Y.inst.toLeftAct P.inst.toLeftAct).lsmul 0 p =
      (DirectSumAct Y.inst.toLeftAct P.inst.toLeftAct).zero :=
  Prod.ext (Y.inst.zero_lsmul _) (P.inst.zero_lsmul _)

theorem lm_add_zero (Y : LeftMod A) (y : Y.Carrier) : Y.inst.add y Y.inst.zero = y := by
  rw [Y.inst.add_comm]; exact Y.inst.zero_add y

section Sum
variable {Z Y P : LeftMod A}
  (I : LeftActIso Z.inst.toLeftAct (DirectSumAct Y.inst.toLeftAct P.inst.toLeftAct))

theorem sI_zero : I.toFun Z.inst.zero = (Y.inst.zero, P.inst.zero) :=
  iso_zero I (lmz_lsmul0 Z) (dsum_lsmul0 Y P)
theorem sI_inv_zero : I.invFun (Y.inst.zero, P.inst.zero) = Z.inst.zero :=
  iso_inv_zero I (lmz_lsmul0 Z) (dsum_lsmul0 Y P)

theorem pr1_add (x y : Z.Carrier) :
    (I.toFun (Z.inst.add x y)).1 = Y.inst.add (I.toFun x).1 (I.toFun y).1 := by
  rw [I.map_add]; rfl
theorem pr2_add (x y : Z.Carrier) :
    (I.toFun (Z.inst.add x y)).2 = P.inst.add (I.toFun x).2 (I.toFun y).2 := by
  rw [I.map_add]; rfl
theorem pr1_zero : (I.toFun Z.inst.zero).1 = Y.inst.zero := by rw [sI_zero]
theorem pr2_zero : (I.toFun Z.inst.zero).2 = P.inst.zero := by rw [sI_zero]
theorem pr1_lsmul (a : Fin d → R.Carrier) (x : Z.Carrier) :
    (I.toFun (Z.inst.lsmul a x)).1 = Y.inst.lsmul a (I.toFun x).1 := by
  rw [I.map_lsmul]; rfl
theorem pr2_lsmul (a : Fin d → R.Carrier) (x : Z.Carrier) :
    (I.toFun (Z.inst.lsmul a x)).2 = P.inst.lsmul a (I.toFun x).2 := by
  rw [I.map_lsmul]; rfl
theorem in1_add (x y : Y.Carrier) :
    I.invFun (Y.inst.add x y, P.inst.zero) =
      Z.inst.add (I.invFun (x, P.inst.zero)) (I.invFun (y, P.inst.zero)) := by
  rw [← iso_inv_add]; congr 1; exact Prod.ext rfl (P.inst.zero_add _).symm
theorem in2_add (x y : P.Carrier) :
    I.invFun (Y.inst.zero, P.inst.add x y) =
      Z.inst.add (I.invFun (Y.inst.zero, x)) (I.invFun (Y.inst.zero, y)) := by
  rw [← iso_inv_add]; congr 1; exact Prod.ext (Y.inst.zero_add _).symm rfl
theorem in1_lsmul (a : Fin d → R.Carrier) (x : Y.Carrier) :
    I.invFun (Y.inst.lsmul a x, P.inst.zero) = Z.inst.lsmul a (I.invFun (x, P.inst.zero)) := by
  rw [← iso_inv_lsmul]; congr 1; exact Prod.ext rfl (P.inst.lsmul_zero a).symm
theorem in2_lsmul (a : Fin d → R.Carrier) (x : P.Carrier) :
    I.invFun (Y.inst.zero, P.inst.lsmul a x) = Z.inst.lsmul a (I.invFun (Y.inst.zero, x)) := by
  rw [← iso_inv_lsmul]; congr 1; exact Prod.ext (Y.inst.lsmul_zero a).symm rfl

def sp1 : TD Z →+ TD Y := nuMap Z Y (fun z => (I.toFun z).1) (pr1_add I) (pr1_zero I) (pr1_lsmul I)
def sp2 : TD Z →+ TD P := nuMap Z P (fun z => (I.toFun z).2) (pr2_add I) (pr2_zero I) (pr2_lsmul I)
def si1 : TD Y →+ TD Z :=
  nuMap Y Z (fun y => I.invFun (y, P.inst.zero)) (in1_add I) (sI_inv_zero I) (in1_lsmul I)
def si2 : TD P →+ TD Z :=
  nuMap P Z (fun p => I.invFun (Y.inst.zero, p)) (in2_add I) (sI_inv_zero I) (in2_lsmul I)

theorem sp1_pure φ z : sp1 I (tensAPure φ z) = tensAPure φ (I.toFun z).1 := nuMap_pure _ _ _ _ _ _ _ _
theorem sp2_pure φ z : sp2 I (tensAPure φ z) = tensAPure φ (I.toFun z).2 := nuMap_pure _ _ _ _ _ _ _ _
theorem si1_pure φ y : si1 I (tensAPure φ y) = tensAPure φ (I.invFun (y, P.inst.zero)) :=
  nuMap_pure _ _ _ _ _ _ _ _
theorem si2_pure φ p : si2 I (tensAPure φ p) = tensAPure φ (I.invFun (Y.inst.zero, p)) :=
  nuMap_pure _ _ _ _ _ _ _ _

def nuSum : LeftActIso (nuAMod Z).toLeftAct (DirectSumAct (nuAMod Y).toLeftAct (nuAMod P).toLeftAct) where
  toFun t := (sp1 I t, sp2 I t)
  invFun s := si1 I s.1 + si2 I s.2
  left_inv t := by
    show si1 I (sp1 I t) + si2 I (sp2 I t) = t
    induction t using tind with
    | h0 => rw [map_zero, map_zero, map_zero, map_zero, add_zero]
    | hp φ z =>
      rw [sp1_pure, sp2_pure, si1_pure, si2_pure]
      rw [show (tensAPure φ (I.invFun ((I.toFun z).1, P.inst.zero)) : TD Z) +
          tensAPure φ (I.invFun (Y.inst.zero, (I.toFun z).2)) =
          tensAPure φ (Z.inst.add (I.invFun ((I.toFun z).1, P.inst.zero))
            (I.invFun (Y.inst.zero, (I.toFun z).2))) from (pure_addR _ _ _).symm]
      rw [← iso_inv_add]
      show (tensAPure φ (I.invFun (Y.inst.add (I.toFun z).1 Y.inst.zero,
          P.inst.add P.inst.zero (I.toFun z).2)) : TD Z) = _
      rw [lm_add_zero, P.inst.zero_add, I.left_inv]
    | ha t t' ht ht' =>
      rw [map_add, map_add, map_add, map_add, add_add_add_comm, ht, ht']
  right_inv s := by
    obtain ⟨s₁, s₂⟩ := s
    refine Prod.ext ?_ ?_
    · show sp1 I (si1 I s₁ + si2 I s₂) = s₁
      rw [map_add]
      have e1 : sp1 I (si1 I s₁) = s₁ := by
        induction s₁ using tind with
        | h0 => rw [map_zero, map_zero]
        | hp φ y => rw [si1_pure, sp1_pure, I.right_inv]
        | ha t t' ht ht' => rw [map_add, map_add, ht, ht']
      have e2 : sp1 I (si2 I s₂) = 0 := by
        induction s₂ using tind with
        | h0 => rw [map_zero, map_zero]
        | hp φ y => rw [si2_pure, sp1_pure, I.right_inv]; exact pure_zeroR _
        | ha t t' ht ht' => rw [map_add, map_add, ht, ht', add_zero]
      rw [e1, e2, add_zero]
    · show sp2 I (si1 I s₁ + si2 I s₂) = s₂
      rw [map_add]
      have e1 : sp2 I (si1 I s₁) = 0 := by
        induction s₁ using tind with
        | h0 => rw [map_zero, map_zero]
        | hp φ y => rw [si1_pure, sp2_pure, I.right_inv]; exact pure_zeroR _
        | ha t t' ht ht' => rw [map_add, map_add, ht, ht', add_zero]
      have e2 : sp2 I (si2 I s₂) = s₂ := by
        induction s₂ using tind with
        | h0 => rw [map_zero, map_zero]
        | hp φ y => rw [si2_pure, sp2_pure, I.right_inv]
        | ha t t' ht ht' => rw [map_add, map_add, ht, ht']
      rw [e1, e2, zero_add]
  map_add x y := Prod.ext (map_add (sp1 I) x y) (map_add (sp2 I) x y)
  map_lsmul a x := Prod.ext (nuMap_lsmul Z Y _ _ _ _ a x) (nuMap_lsmul Z P _ _ _ _ a x)

end Sum

end NuMap

end OMA.S_mo_356594.Pf
namespace OMA.S_mo_356594.Pf
open OMA.S_mo_356594

variable {R : CommRingData} {d : Nat}

abbrev regBimod (A : FinFreeAlg R d) : Bimod A where
  Carrier := Fin d → R.Carrier
  zero := fun _ => R.zero
  add := vecAdd R
  lsmul := A.mul
  rsmul := A.mul
  add_assoc x y z := add_assoc x y z
  zero_add x := zero_add x
  add_comm x y := add_comm x y
  lsmul_add := A.mul_add
  add_lsmul := A.add_mul
  lsmul_zero a := mul_zero' A a
  zero_lsmul x := zero_mul' A x
  lsmul_mul a b x := A.mul_assoc a b x
  one_lsmul := A.one_mul
  rsmul_add x y a := A.add_mul x y a
  add_rsmul x a b := A.mul_add x a b
  rsmul_zero a := zero_mul' A a
  zero_rsmul x := mul_zero' A x
  rsmul_mul x a b := (A.mul_assoc x a b).symm
  rsmul_one := A.mul_one
  lr_assoc a x b := (A.mul_assoc a x b).symm
  r_central r x := by
    show A.mul (r • A.one) x = A.mul x (r • A.one)
    rw [smul_mul', mul_smul', A.one_mul, A.mul_one]

abbrev acmOf {A : FinFreeAlg R d} {β : Type} (Q : LeftModOn A β) : AddCommMonoid β where
  add := Q.add
  zero := Q.zero
  add_assoc := Q.add_assoc
  zero_add := Q.zero_add
  add_zero x := by
    show Q.add x Q.zero = x
    rw [Q.add_comm]; exact Q.zero_add x
  add_comm := Q.add_comm
  nsmul n x := @nsmulRec _ ⟨Q.zero⟩ ⟨Q.add⟩ n x
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

section Reg
variable {A : FinFreeAlg R d} (N : LeftMod A)

theorem reg_bil :
    @TBil R d _ _ (regBimod A).toRightAct N.inst.toLeftAct _ (acmOf N.inst)
      (fun x n => N.inst.lsmul x n) :=
  @TBil.mk R d _ _ (regBimod A).toRightAct N.inst.toLeftAct _ (acmOf N.inst) _
    (fun x y n => N.inst.add_lsmul x y n) (fun x n n' => N.inst.lsmul_add x n n')
    (fun n => N.inst.zero_lsmul n) (fun x => N.inst.lsmul_zero x)
    (fun x a n => N.inst.lsmul_mul x a n)

def regFwd (t : TensA (regBimod A).toRightAct N.inst.toLeftAct) : N.Carrier :=
  letI := acmOf N.inst
  tlift _ (reg_bil N) t

theorem regFwd_pure (x : Fin d → R.Carrier) (n : N.Carrier) :
    regFwd N (tensAPure x n) = N.inst.lsmul x n := by
  letI := acmOf N.inst
  exact tlift_pure _ (reg_bil N) x n

theorem regFwd_add (t t' : TensA (regBimod A).toRightAct N.inst.toLeftAct) :
    regFwd N (t + t') = N.inst.add (regFwd N t) (regFwd N t') := by
  letI := acmOf N.inst
  exact map_add (tlift _ (reg_bil N)) t t'

theorem regFwd_zero : regFwd N 0 = N.inst.zero := by
  letI := acmOf N.inst
  exact map_zero (tlift _ (reg_bil N))

def regIso : LeftActIso (bimodT (regBimod A) N).toLeftAct N.inst.toLeftAct where
  toFun := regFwd N
  invFun n := tensAPure A.one n
  left_inv t := by
    induction t using tind with
    | h0 =>
      rw [regFwd_zero]; exact pure_zeroR _
    | hp x n =>
      rw [regFwd_pure]
      have : (tensAPure ((regBimod A).toRightAct.rsmul A.one x) n :
          TensA (regBimod A).toRightAct N.inst.toLeftAct) = tensAPure A.one (N.inst.lsmul x n) :=
        pure_bal _ _ _
      rw [← this]
      show (tensAPure (A.mul A.one x) n : TensA (regBimod A).toRightAct N.inst.toLeftAct) = _
      rw [A.one_mul]
    | ha t t' ht ht' =>
      rw [regFwd_add]
      show (tensAPure A.one (N.inst.add (regFwd N t) (regFwd N t')) :
        TensA (regBimod A).toRightAct N.inst.toLeftAct) = _
      rw [pure_addR, ht, ht']
  right_inv n := by
    show regFwd N (tensAPure A.one n) = n
    rw [regFwd_pure, N.inst.one_lsmul]
  map_add x y := regFwd_add N x y
  map_lsmul a t := by
    show regFwd N ((bimodT (regBimod A) N).lsmul a t) = N.inst.lsmul a (regFwd N t)
    induction t using tind with
    | h0 =>
      rw [show (bimodT (regBimod A) N).lsmul a 0 = 0 from (bimodT (regBimod A) N).lsmul_zero a,
        regFwd_zero]
      exact (N.inst.lsmul_zero a).symm
    | hp x n =>
      rw [show (bimodT (regBimod A) N).lsmul a (tensAPure x n) = tensAPure (A.mul a x) n from
        leftModT_lsmul _ (X_compat (regBimod A)) _ _ _, regFwd_pure, regFwd_pure, N.inst.lsmul_mul]
    | ha t t' ht ht' =>
      rw [show (bimodT (regBimod A) N).lsmul a (t + t') =
        (bimodT (regBimod A) N).lsmul a t + (bimodT (regBimod A) N).lsmul a t' from
        (bimodT (regBimod A) N).lsmul_add a t t', regFwd_add, regFwd_add, ht, ht']
      exact (N.inst.lsmul_add a _ _).symm

end Reg

end OMA.S_mo_356594.Pf
namespace OMA.S_mo_356594.Pf
open OMA.S_mo_356594

abbrev R2 : CommRingData where
  Carrier := ZMod 2
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_comm := mul_comm
  mul_add := mul_add

def mul2 (u v : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  ![u 0 * v 0, u 1 * v 1, u 1 * v 2 + u 2 * v 0, u 0 * v 3 + u 3 * v 1]

def A2 : FinFreeAlg R2 4 where
  one := ![1, 1, 0, 0]
  mul := mul2
  mul_assoc a b c := by funext i; fin_cases i <;> simp [mul2] <;> ring
  one_mul a := by funext i; fin_cases i <;> simp [mul2]
  mul_one a := by funext i; fin_cases i <;> simp [mul2]
  mul_add a b c := by funext i; fin_cases i <;> simp [mul2, vecAdd] <;> ring
  add_mul a b c := by funext i; fin_cases i <;> simp [mul2, vecAdd] <;> ring
  mul_smul r a b := by funext i; fin_cases i <;> simp [mul2, vecSmul] <;> ring
  smul_mul r a b := by funext i; fin_cases i <;> simp [mul2, vecSmul] <;> ring

theorem A2_mul (u v : Fin 4 → ZMod 2) : A2.mul u v = mul2 u v := rfl

theorem dl2 (a φ : Fin 4 → ZMod 2) :
    daLeftAct A2 a φ = ![φ 0 * a 0 + φ 3 * a 3, φ 1 * a 1 + φ 2 * a 2, φ 2 * a 0, φ 3 * a 1] := by
  funext k; fin_cases k <;> simp [daLeftAct, vecPair, rFinSum, stdBasis, A2_mul, mul2, Fin.succ] <;> ring

theorem dr2 (φ b : Fin 4 → ZMod 2) :
    daRightAct A2 φ b = ![φ 0 * b 0 + φ 2 * b 2, φ 1 * b 1 + φ 3 * b 3, φ 2 * b 1, φ 3 * b 0] := by
  funext k; fin_cases k <;> simp [daRightAct, vecPair, rFinSum, stdBasis, A2_mul, mul2, Fin.succ] <;> ring

def σ2 (u : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 := ![u 1, u 0, u 3, u 2]
def F2 (x : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 := ![x 3, x 2, x 0, x 1]

abbrev S0 : LeftMod A2 :=
  ⟨ZMod 2,
    { zero := 0
      add := (· + ·)
      lsmul := fun a s => a 0 * s
      add_assoc := add_assoc
      zero_add := zero_add
      add_comm := add_comm
      lsmul_add := fun a x y => mul_add _ _ _
      add_lsmul := fun a b x => add_mul (a 0) (b 0) x
      lsmul_zero := fun a => mul_zero _
      zero_lsmul := fun x => zero_mul x
      lsmul_mul := fun a b x => by
        show mul2 a b 0 * x = a 0 * (b 0 * x)
        simp [mul2]; ring
      one_lsmul := fun x => by
        show (![1, 1, 0, 0] : Fin 4 → ZMod 2) 0 * x = x
        simp }⟩

abbrev S1 : LeftMod A2 :=
  ⟨ZMod 2,
    { zero := 0
      add := (· + ·)
      lsmul := fun a s => a 1 * s
      add_assoc := add_assoc
      zero_add := zero_add
      add_comm := add_comm
      lsmul_add := fun a x y => mul_add _ _ _
      add_lsmul := fun a b x => add_mul (a 1) (b 1) x
      lsmul_zero := fun a => mul_zero _
      zero_lsmul := fun x => zero_mul x
      lsmul_mul := fun a b x => by
        show mul2 a b 1 * x = a 1 * (b 1 * x)
        simp [mul2]; ring
      one_lsmul := fun x => by
        show (![1, 1, 0, 0] : Fin 4 → ZMod 2) 1 * x = x
        simp }⟩

theorem S0_lsmul (a : Fin 4 → ZMod 2) (s : ZMod 2) : S0.inst.lsmul a s = a 0 * s := rfl
theorem S1_lsmul (a : Fin 4 → ZMod 2) (s : ZMod 2) : S1.inst.lsmul a s = a 1 * s := rfl

theorem bil01 : TBil (daRightActData A2) S0.inst.toLeftAct (fun φ (s : ZMod 2) => φ 3 * s) where
  addL φ φ' s := by show (φ 3 + φ' 3) * s = _; ring
  addR φ s s' := by show φ 3 * (s + s') = _; ring
  zeroL s := by show (0 : ZMod 2) * s = 0; ring
  zeroR φ := by show φ 3 * 0 = 0; ring
  bal φ a s := by
    show daRightAct A2 φ a 3 * s = φ 3 * (a 0 * s)
    rw [dr2]; simp; ring

theorem bil10 : TBil (daRightActData A2) S1.inst.toLeftAct (fun φ (s : ZMod 2) => φ 2 * s) where
  addL φ φ' s := by show (φ 2 + φ' 2) * s = _; ring
  addR φ s s' := by show φ 2 * (s + s') = _; ring
  zeroL s := by show (0 : ZMod 2) * s = 0; ring
  zeroR φ := by show φ 2 * 0 = 0; ring
  bal φ a s := by
    show daRightAct A2 φ a 2 * s = φ 2 * (a 1 * s)
    rw [dr2]; simp; ring

theorem nf0 (φ : Fin 4 → ZMod 2) (s : ZMod 2) :
    (tensAPure φ s : TD S0) = tensAPure (stdBasis R2 4 3) (φ 3 * s) := by
  have hφ : φ = vecAdd R2 (vecAdd R2 (daRightAct A2 ![0, φ 1, φ 2, 0] ![0, 1, 0, 0])
      (daRightAct A2 ![0, 0, φ 0, 0] ![0, 0, 1, 0]))
      (daRightAct A2 (stdBasis R2 4 3) ![φ 3, φ 3, 0, 0]) := by
    rw [dr2, dr2, dr2]
    funext k; fin_cases k <;> simp [vecAdd, stdBasis]
  conv_lhs => rw [hφ]
  erw [pure_addL, pure_addL]
  erw [pure_bal, pure_bal, pure_bal]
  rw [S0_lsmul, S0_lsmul, S0_lsmul]
  simp only [Matrix.cons_val_zero, zero_mul]
  rw [show (tensAPure ![0, φ 1, φ 2, 0] (0 : ZMod 2) : TD S0) = 0 from pure_zeroR _,
    show (tensAPure ![0, 0, φ 0, 0] (0 : ZMod 2) : TD S0) = 0 from pure_zeroR _, zero_add, zero_add]

theorem nf1 (φ : Fin 4 → ZMod 2) (s : ZMod 2) :
    (tensAPure φ s : TD S1) = tensAPure (stdBasis R2 4 2) (φ 2 * s) := by
  have hφ : φ = vecAdd R2 (vecAdd R2 (daRightAct A2 ![φ 0, 0, 0, φ 3] ![1, 0, 0, 0])
      (daRightAct A2 ![0, 0, 0, φ 1] ![0, 0, 0, 1]))
      (daRightAct A2 (stdBasis R2 4 2) ![φ 2, φ 2, 0, 0]) := by
    rw [dr2, dr2, dr2]
    funext k; fin_cases k <;> simp [vecAdd, stdBasis]
  conv_lhs => rw [hφ]
  erw [pure_addL, pure_addL]
  erw [pure_bal, pure_bal, pure_bal]
  rw [S1_lsmul, S1_lsmul, S1_lsmul]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul]
  rw [show (tensAPure ![φ 0, 0, 0, φ 3] (0 : ZMod 2) : TD S1) = 0 from pure_zeroR _,
    show (tensAPure ![0, 0, 0, φ 1] (0 : ZMod 2) : TD S1) = 0 from pure_zeroR _, zero_add, zero_add]

end OMA.S_mo_356594.Pf
namespace OMA.S_mo_356594.Pf
open OMA.S_mo_356594

def iso01 : LeftActIso (nuAMod S0).toLeftAct S1.inst.toLeftAct where
  toFun := tlift _ bil01
  invFun s := tensAPure (stdBasis R2 4 3) s
  left_inv t := by
    induction t using tind with
    | h0 => rw [map_zero]; exact pure_zeroR _
    | hp φ s => rw [tlift_pure]; exact (nf0 φ s).symm
    | ha t t' ht ht' =>
      rw [map_add]
      rw [show (tensAPure (stdBasis R2 4 3) (tlift _ bil01 t + tlift _ bil01 t') : TD S0) =
        tensAPure (stdBasis R2 4 3) (tlift _ bil01 t) + tensAPure (stdBasis R2 4 3) (tlift _ bil01 t')
        from pure_addR _ _ _, ht, ht']
  right_inv s := by
    show tlift _ bil01 (tensAPure (stdBasis R2 4 3) s) = s
    rw [tlift_pure]; simp [stdBasis]
  map_add x y := map_add _ x y
  map_lsmul a t := by
    show tlift _ bil01 ((nuAMod S0).lsmul a t) = a 1 * tlift _ bil01 t
    induction t using tind with
    | h0 =>
      rw [show (nuAMod S0).lsmul a 0 = 0 from (nuAMod S0).lsmul_zero a, map_zero, mul_zero]
    | hp φ s =>
      rw [show (nuAMod S0).lsmul a (tensAPure φ s) = tensAPure (daLeftAct A2 a φ) s from
        leftModT_lsmul _ (nuA_compat A2) _ _ _, tlift_pure, tlift_pure, dl2]
      simp; ring
    | ha t t' ht ht' =>
      rw [show (nuAMod S0).lsmul a (t + t') = (nuAMod S0).lsmul a t + (nuAMod S0).lsmul a t' from
        (nuAMod S0).lsmul_add a t t', map_add, map_add, ht, ht', mul_add]

def iso10 : LeftActIso (nuAMod S1).toLeftAct S0.inst.toLeftAct where
  toFun := tlift _ bil10
  invFun s := tensAPure (stdBasis R2 4 2) s
  left_inv t := by
    induction t using tind with
    | h0 => rw [map_zero]; exact pure_zeroR _
    | hp φ s => rw [tlift_pure]; exact (nf1 φ s).symm
    | ha t t' ht ht' =>
      rw [map_add]
      rw [show (tensAPure (stdBasis R2 4 2) (tlift _ bil10 t + tlift _ bil10 t') : TD S1) =
        tensAPure (stdBasis R2 4 2) (tlift _ bil10 t) + tensAPure (stdBasis R2 4 2) (tlift _ bil10 t')
        from pure_addR _ _ _, ht, ht']
  right_inv s := by
    show tlift _ bil10 (tensAPure (stdBasis R2 4 2) s) = s
    rw [tlift_pure]; simp [stdBasis]
  map_add x y := map_add _ x y
  map_lsmul a t := by
    show tlift _ bil10 ((nuAMod S1).lsmul a t) = a 0 * tlift _ bil10 t
    induction t using tind with
    | h0 =>
      rw [show (nuAMod S1).lsmul a 0 = 0 from (nuAMod S1).lsmul_zero a, map_zero, mul_zero]
    | hp φ s =>
      rw [show (nuAMod S1).lsmul a (tensAPure φ s) = tensAPure (daLeftAct A2 a φ) s from
        leftModT_lsmul _ (nuA_compat A2) _ _ _, tlift_pure, tlift_pure, dl2]
      simp; ring
    | ha t t' ht ht' =>
      rw [show (nuAMod S1).lsmul a (t + t') = (nuAMod S1).lsmul a t + (nuAMod S1).lsmul a t' from
        (nuAMod S1).lsmul_add a t t', map_add, map_add, ht, ht', mul_add]

theorem not_iso01 : ¬ Nonempty (LeftActIso S0.inst.toLeftAct S1.inst.toLeftAct) := by
  rintro ⟨I⟩
  have h1 := I.map_lsmul ![1, 0, 0, 0] 1
  have h2 := I.map_lsmul ![0, 1, 0, 0] 1
  change I.toFun ((![1, 0, 0, 0] : Fin 4 → ZMod 2) 0 * 1) =
    (![1, 0, 0, 0] : Fin 4 → ZMod 2) 1 * I.toFun 1 at h1
  change I.toFun ((![0, 1, 0, 0] : Fin 4 → ZMod 2) 0 * 1) =
    (![0, 1, 0, 0] : Fin 4 → ZMod 2) 1 * I.toFun 1 at h2
  simp at h1 h2
  have h4 := iso_inj I h2
  exact absurd h4 (by decide)

theorem part2 :
    (∃ (R : CommRingData) (A : FinFreeAlg R 4)
       (σ : (Fin 4 → R.Carrier) → (Fin 4 → R.Carrier))
       (F : (Fin 4 → R.Carrier) → (Fin 4 → R.Carrier))
       (regA : Bimod A)
       (S0 S1 : LeftMod A)
       (nuA : ∀ (M : LeftMod A), LeftModOn A (TensA (daRightActData A) M.inst.toLeftAct))
       (nuAeA : RightModOn A (NuAe A regA))
       (nuAeATens : ∀ (M : LeftMod A), LeftModOn A (TensA nuAeA.toRightAct M.inst.toLeftAct)),
      (∀ a b, σ (A.mul a b) = A.mul (σ a) (σ b)) ∧
      (∀ a, σ (σ a) = a) ∧
      (∃ a, σ a ≠ a) ∧
      (∀ x y, F x = F y → x = y) ∧
      (∀ φ, ∃ x, F x = φ) ∧
      (∀ a x, F (A.mul a x) = daLeftAct A a (F x)) ∧
      (∀ x b, F (A.mul x (σ b)) = daRightAct A (F x) b) ∧
      (∃ h : regA.Carrier = (Fin 4 → R.Carrier),
        (∀ a x, cast h (regA.lsmul a x) = A.mul a (cast h x)) ∧
        (∀ x b, cast h (regA.rsmul x b) = A.mul (cast h x) b)) ∧
      (∀ M a φ m,
        (nuA M).lsmul a (tensAPure φ m) = tensAPure (daLeftAct A a φ) m) ∧
      (∀ Λ x b,
        nuAeA.rsmul (nuAePure Λ x) b = nuAePure (daeLeftAct A A.one b Λ) x) ∧
      (∀ M a Λ x m,
        (nuAeATens M).lsmul a (tensAPure (nuAePure Λ x) m) =
          tensAPure (nuAePure (daeLeftAct A a A.one Λ) x) m) ∧
      Nonempty (LeftActIso (nuA S0).toLeftAct S1.inst.toLeftAct) ∧
      Nonempty (LeftActIso (nuA S1).toLeftAct S0.inst.toLeftAct) ∧
      Nonempty (LeftActIso (nuAeATens S0).toLeftAct S0.inst.toLeftAct) ∧
      ¬ Nonempty (LeftActIso S0.inst.toLeftAct S1.inst.toLeftAct)) := by
  refine ⟨R2, A2, σ2, F2, regBimod A2, S0, S1, fun M => nuAMod M, nuAeR A2 (regBimod A2),
    fun M => nuAeTensMod A2 (regBimod A2) M, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b; show σ2 (mul2 a b) = mul2 (σ2 a) (σ2 b)
    funext i; fin_cases i <;> simp [σ2, mul2] <;> ring
  · intro a; funext i; fin_cases i <;> simp [σ2]
  · refine ⟨![1, 0, 0, 0], fun h => ?_⟩
    have := congrFun h 0
    simp [σ2] at this
  · intro x y h
    funext i
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp [F2] at h0 h1 h2 h3
    fin_cases i <;> simp [h0, h1, h2, h3]
  · intro φ; refine ⟨![φ 2, φ 3, φ 1, φ 0], ?_⟩
    funext i; fin_cases i <;> simp [F2]
  · intro a x; rw [dl2]; show F2 (mul2 a x) = _
    funext i; fin_cases i <;> simp [F2, mul2] <;> ring
  · intro x b; rw [dr2]; show F2 (mul2 x (σ2 b)) = _
    funext i; fin_cases i <;> simp [F2, mul2, σ2] <;> ring
  · exact ⟨rfl, fun a x => rfl, fun x b => rfl⟩
  · intro M a φ m; exact leftModT_lsmul _ _ _ _ _
  · intro Λ x b; exact nuAeR_rsmul A2 _ Λ x b
  · intro M a Λ x m
    exact (leftModT_lsmul _ _ _ _ _).trans
      (congrArg (fun s => tensAPure s m) (nact_pure A2 _ a A2.one Λ x))
  · exact ⟨iso01⟩
  · exact ⟨iso10⟩
  · exact ⟨isoTrans (isoNak A2 (regBimod A2) S0)
      (isoTrans (nuIso (MT A2 (regBimod A2) S0) (MZ A2 S0) (regIso (MZ A2 S0)))
        (isoTrans (nuIso (MZ A2 S0) S1 iso01) iso10))⟩
  · exact not_iso01

theorem part1 :
    (∀ (R : CommRingData) (d : Nat) (A : FinFreeAlg R d),
      ∃ (nuA : ∀ (M : LeftMod A), LeftModOn A (TensA (daRightActData A) M.inst.toLeftAct))
        (bimodTens : ∀ (X : Bimod A) (M : LeftMod A), LeftModOn A (TensA X.toRightAct M.inst.toLeftAct))
        (nuAeRight : ∀ (X : Bimod A), RightModOn A (NuAe A X))
        (nuAeTens : ∀ (X : Bimod A) (M : LeftMod A),
          LeftModOn A (TensA (nuAeRight X).toRightAct M.inst.toLeftAct)),
        (∀ M a φ m,
          (nuA M).lsmul a (tensAPure φ m) = tensAPure (daLeftAct A a φ) m) ∧
        (∀ X M a x m,
          (bimodTens X M).lsmul a (tensAPure x m) = tensAPure (X.lsmul a x) m) ∧
        (∀ X Λ x b,
          (nuAeRight X).rsmul (nuAePure Λ x) b = nuAePure (daeLeftAct A A.one b Λ) x) ∧
        (∀ X M a Λ x m,
          (nuAeTens X M).lsmul a (tensAPure (nuAePure Λ x) m) =
            tensAPure (nuAePure (daeLeftAct A a A.one Λ) x) m) ∧
        (∀ (X : Bimod A) (M : LeftMod A),
          Nonempty (LeftActIso
            (nuAeTens X M).toLeftAct
            (nuA ⟨_, bimodTens X ⟨_, nuA M⟩⟩).toLeftAct)) ∧
        (∀ (X : Bimod A) (M Y P : LeftMod A),
          Nonempty (LeftActIso
            (bimodTens X ⟨_, nuA M⟩).toLeftAct
            (DirectSumAct Y.inst.toLeftAct P.inst.toLeftAct)) →
          Nonempty (LeftActIso
            (nuAeTens X M).toLeftAct
            (DirectSumAct (nuA Y).toLeftAct (nuA P).toLeftAct)))) := by
  intro R d A
  refine ⟨fun M => nuAMod M, fun X M => bimodT X M, fun X => nuAeR A X,
    fun X M => nuAeTensMod A X M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M a φ m; exact leftModT_lsmul _ _ _ _ _
  · intro X M a x m; exact leftModT_lsmul _ _ _ _ _
  · intro X Λ x b; exact nuAeR_rsmul A X Λ x b
  · intro X M a Λ x m
    exact (leftModT_lsmul _ _ _ _ _).trans
      (congrArg (fun s => tensAPure s m) (nact_pure A X a A.one Λ x))
  · intro X M; exact ⟨isoNak A X M⟩
  · rintro X M Y P ⟨I⟩
    exact ⟨isoTrans (isoNak A X M) (nuSum (Z := MT A X M) I)⟩

end OMA.S_mo_356594.Pf

theorem OMA.solution : type_of% @OMA.S_mo_356594.main :=
  ⟨OMA.S_mo_356594.Pf.part1, OMA.S_mo_356594.Pf.part2⟩
