import OMAStatements.S_mo_454119
import Mathlib

open OMA.S_mo_454119
noncomputable section
namespace Tits

open Classical in
local instance fld (K : FieldS) : Field K.Carrier :=
  letI : Add K.Carrier := ⟨K.add⟩
  letI : Mul K.Carrier := ⟨K.mul⟩
  letI : Neg K.Carrier := ⟨K.neg⟩
  letI : Inv K.Carrier := ⟨fun a => if @Eq K.Carrier a K.zero then K.zero else K.inv a⟩
  letI : Zero K.Carrier := ⟨K.zero⟩
  letI : One K.Carrier := ⟨K.one⟩
  Field.ofMinimalAxioms _ K.add_assoc K.zero_add
    (fun a => (K.add_comm _ _).trans (K.add_neg_cancel a))
    K.mul_assoc K.mul_comm K.one_mul
    (fun a h => by
      change K.mul a (if a = K.zero then K.zero else K.inv a) = K.one
      change a ≠ K.zero at h
      rw [if_neg h, K.mul_inv_cancel _ h])
    (if_pos rfl) K.left_distrib ⟨_, _, K.zero_ne_one⟩

abbrev V (K : FieldS) (d : ℕ) := Fin d → K.Carrier
abbrev M (K : FieldS) (d : ℕ) := Fin d → V K d

variable {K : FieldS} {d : ℕ}

lemma ks {n : ℕ} (f : Fin n → K.Carrier) : kSum K f = ∑ i, f i := by
  induction n with
  | zero => simp [kSum]; rfl
  | succ n ih =>
    rw [kSum, ih, Fin.sum_univ_castSucc]
    rfl

lemma expandV (x : V K d) : ∑ i, x i • stdBasis K i = x := by
  funext j
  simp [Finset.sum_apply, stdBasis, show K.one = (1 : K.Carrier) from rfl,
    show K.zero = (0 : K.Carrier) from rfl]

def left (A : FinDimAlg K d) (x : V K d) : V K d →ₗ[K.Carrier] V K d where
  toFun := A.mul x
  map_add' := A.mul_add_right x
  map_smul' := fun c y => A.mul_smul_right c x y

def right (A : FinDimAlg K d) (y : V K d) : V K d →ₗ[K.Carrier] V K d where
  toFun x := A.mul x y
  map_add' := fun x z => A.mul_add_left x z y
  map_smul' := fun c x => A.mul_smul_left c x y

lemma leval (A : FinDimAlg K d) (x y : V K d) : left A x y = A.mul x y := rfl
lemma reval (A : FinDimAlg K d) (x y : V K d) : right A x y = A.mul y x := rfl

lemma zeroL (A : FinDimAlg K d) (x : V K d) : A.mul 0 x = 0 := (right A x).map_zero
lemma zeroR (A : FinDimAlg K d) (x : V K d) : A.mul x 0 = 0 := (left A x).map_zero

lemma independent (A : FinDimAlg K d) (hc : IsCentral K d A) (hd : IsDivision K d A)
    (σ : V K d →ₗ[K.Carrier] V K d) (hs : ∀ x, σ (σ x) = x)
    (s : Finset (Fin d)) (u : Fin d → V K d)
    (h : ∀ z, ∑ i ∈ s, A.mul (A.mul (u i) z) (σ (stdBasis K i)) = 0) :
    ∀ i ∈ s, u i = 0 := by
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    intro i hi
    by_contra hn
    obtain ⟨v, hv, hv'⟩ := hd _ hn
    let w := fun j => A.mul v (u j)
    have hw (z) : ∑ j ∈ s, A.mul (A.mul (w j) z) (σ (stdBasis K j)) = 0 := by
      have H := congrArg (left A v) (h z)
      rw [map_sum, map_zero] at H
      simpa only [leval, w, A.mul_assoc] using H
    have cent (j) (hj : j ∈ s) : ∃ c : K.Carrier, w j = c • A.one := by
      apply hc
      intro x
      let b := fun k => A.mul (w k) x - A.mul x (w k)
      have bi : b i = 0 := by simp [b, w, hv', A.one_mul, A.mul_one]
      have hb (z) : ∑ k ∈ s.erase i, A.mul (A.mul (b k) z) (σ (stdBasis K k)) = 0 := by
        rw [Finset.sum_erase _ (by simp [bi, zeroL])]
        have H := congrArg (left A x) (hw z)
        rw [map_sum, map_zero] at H
        change ∑ k ∈ s, right A (σ (stdBasis K k)) (right A z (b k)) = 0
        simp only [b, map_sub, Finset.sum_sub_distrib]
        simpa only [leval, reval, A.mul_assoc] using
          congrArg₂ (· - ·) (hw (A.mul x z)) H |>.trans (sub_zero _)
      apply sub_eq_zero.mp
      by_cases he : j = i
      · subst j; exact bi
      exact ih _ (Finset.erase_ssubset hi) b hb j (Finset.mem_erase.mpr ⟨he,hj⟩)
    have H := hw A.one
    simp only [A.mul_one] at H
    have H' := congrArg σ H
    rw [map_sum, map_zero] at H'
    have eval (j) (hj : j ∈ s) :
        σ (A.mul (w j) (σ (stdBasis K j))) i = if j = i then 1 else 0 := by
      by_cases e : j = i
      · subst j
        simp [w, hv', A.one_mul, hs, stdBasis]; rfl
      obtain ⟨c, h'⟩ := cent j hj
      rw [h', if_neg e]
      change σ (right A (σ (stdBasis K j)) (c • A.one)) i = 0
      rw [map_smul, map_smul]
      change c * σ (A.mul A.one (σ (stdBasis K j))) i = 0
      rw [A.one_mul, hs, stdBasis, if_neg (Ne.symm e)]
      exact mul_zero c
    have E := congrFun H' i
    rw [Finset.sum_apply, Finset.sum_congr rfl eval, Finset.sum_ite_eq' _ _ _, if_pos hi] at E
    exact one_ne_zero E

section
variable (A : FinDimAlg K d) (σ : V K d →ₗ[K.Carrier] V K d)

def act (T : M K d) : V K d →ₗ[K.Carrier] V K d :=
  ∑ j, (right A (σ (stdBasis K j))).comp (left A (fun i => T i j))

lemma actCol (T : M K d) (z : V K d) :
    act A σ T z = ∑ j, A.mul (A.mul (fun i => T i j) z) (σ (stdBasis K j)) := by
  simp only [act, LinearMap.sum_apply, LinearMap.comp_apply, leval, reval]

def evalT (z : V K d) : M K d →ₗ[K.Carrier] V K d where
  toFun T := act A σ T z
  map_add' := by
    intro T S
    simp only [actCol, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact map_add ((right A (σ (stdBasis K j))).comp (right A z))
      (fun i => T i j) (fun i => S i j)
  map_smul' := by
    intro c T
    simp only [actCol, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact map_smul ((right A (σ (stdBasis K j))).comp (right A z)) c (fun i => T i j)

def outer (x y : V K d) : M K d := fun i j => x i * y j

lemma pureAct (x y z : V K d) :
    evalT A σ z (outer x y) = A.mul (A.mul x z) (σ y) := by
  change act A σ _ z = left A (A.mul x z) (σ y)
  rw [actCol]
  conv => rhs; rw [← expandV y]
  simp only [map_sum, map_smul, leval]
  apply Finset.sum_congr rfl
  intro j _
  have e : (fun i => outer x y i j) = y j • x := by
    funext i; exact mul_comm _ _
  rw [e]
  exact map_smul ((right A (σ (stdBasis K j))).comp (right A z)) _ _

lemma expandT (T : M K d) (z : V K d) :
    act A σ T z = ∑ i, ∑ j, T i j • A.mul (A.mul (stdBasis K i) z) (σ (stdBasis K j)) := by
  rw [actCol, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have h := congrArg ((right A (σ (stdBasis K j))).comp (right A z))
    (expandV (fun i => T i j))
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h.symm

lemma multAct (hm : ∀ x y, σ (A.mul x y) = A.mul (σ y) (σ x))
    (T S : M K d) (z : V K d) :
    act A σ (tensorSqMul K A T S) z = act A σ T (act A σ S z) := by
  have h : tensorSqMul K A T S =
      ∑ i, ∑ j, ∑ k, ∑ l, (T i j * S k l) •
        outer (A.mul (stdBasis K i) (stdBasis K k)) (A.mul (stdBasis K j) (stdBasis K l)) := by
    funext a b
    simp only [tensorSqMul, ks, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, outer]
    rfl
  rw [h, expandT A σ T, expandT A σ S]
  change evalT A σ z _ = ∑ i, ∑ j, T i j •
    right A (σ (stdBasis K j)) (left A (stdBasis K i) _)
  simp only [map_sum, map_smul, pureAct, hm, Finset.smul_sum, leval, reval,
    A.mul_assoc, mul_smul]

def phi : M K d →ₗ[K.Carrier] M K d where
  toFun T i j := evalT A σ (stdBasis K j) T i
  map_add' := by intros; funext i j; simp
  map_smul' := by intros; funext i j; simp

lemma splitSq (hc : IsCentral K d A) (hd : IsDivision K d A)
    (hs : ∀ x, σ (σ x) = x)
    (hm : ∀ x y, σ (A.mul x y) = A.mul (σ y) (σ x)) : HasSplitSquare K d A := by
  have p (T : M K d) (i j) : phi A σ T i j = act A σ T (stdBasis K j) i := rfl
  have inj : Function.Injective (phi A σ) := by
    apply (injective_iff_map_eq_zero _).2
    intro T ht
    have H (z : V K d) : act A σ T z = 0 := by
      rw [← expandV z, map_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [map_smul, show act A σ T (stdBasis K j) = 0 from
        funext fun i => congrFun (congrFun ht i) j, smul_zero]
    funext i j
    exact congrFun (independent A hc hd σ hs Finset.univ (fun j i => T i j)
      (fun z => (actCol A σ T z).symm.trans (H z)) j (Finset.mem_univ _)) i
  refine ⟨phi A σ, fun T S i j => congrFun (congrFun (map_add (phi A σ) T S) i) j,
    fun c T i j => congrFun (congrFun (map_smul (phi A σ) c T) i) j, ?_, ?_,
    fun _ _ => @inj _ _, LinearMap.surjective_of_injective inj⟩
  · have one : σ A.one = A.one := by
      calc
        σ A.one = A.mul (σ A.one) (σ (σ A.one)) := by rw [hs, A.mul_one]
        _ = A.one := by rw [← hm, A.mul_one, hs]
    funext i j
    change evalT A σ (stdBasis K j) (outer A.one A.one) i = _
    rw [pureAct, one, A.one_mul, A.mul_one]
    rfl
  · intro T S
    funext i j
    rw [p, multAct A σ hm]
    rw [← expandV (act A σ S (stdBasis K j))]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      matMul, ks, p, show K.mul = (· * ·) from rfl, mul_comm]

end

lemma albert (K : FieldS) (m) (A : FinDimAlg K ((2*m)*(2*m)))
    (hc : IsCentral K _ A) (hd : IsDivision K _ A) (h : Nonempty (SympInv K m A)) :
    HasSplitSquare K _ A := by
  obtain ⟨s⟩ := h
  exact splitSq A ⟨⟨s.sigma, s.sigma_add⟩, s.sigma_smul⟩ hc hd s.sigma_invol s.sigma_mul

abbrev B := Bool × Bool
abbrev G := B × B

def bop (a b : B) : B := (a.1 ^^ b.1, a.2 ^^ b.2)
def op (a b : G) : G := (bop a.1 b.1, bop a.2 b.2)
def o : G := ((false,false),(false,false))
def crossB (a b : B) := a.2 && b.1
def crossG (a b : G) := crossB a.1 b.1 ^^ crossB a.2 b.2
def flipG (a : G) := (a.1.1 || a.1.2) ^^ (a.2.1 && a.2.2)

lemma opAssoc (a b c : G) : op (op a b) c = op a (op b c) := by
  simp [op, bop]

lemma opZero (a : G) : op o a = a ∧ op a o = a := by simp [op, o, bop]
lemma opComm (a b : G) : op a b = op b a := by simp [op, bop, Bool.xor_comm]
lemma opInj (a : G) : Function.Injective (fun b => op b a) := by
  have H (b) : op (op b a) a = b := by simp [op, bop]
  exact Function.LeftInverse.injective (g := fun b => op b a) H

lemma cocycle (a b c : G) :
    (crossG a b ^^ crossG (op a b) c) = (crossG b c ^^ crossG a (op b c)) := by
  have h : ∀ a b c : B, (crossB a b ^^ crossB (bop a b) c) =
      (crossB b c ^^ crossB a (bop b c)) := by decide
  have e : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by decide
  unfold crossG op
  dsimp
  rw [e, h, h, e]

lemma antiSign : ∀ a b : G,
    (crossG a b ^^ flipG (op a b)) = ((flipG b ^^ flipG a) ^^ crossG b a) := by decide

lemma noncentral : ∀ a : G, a ≠ o → ∃ b, crossG a b ≠ crossG b a := by decide

def idx : G ≃ Fin 16 := Fintype.equivOfCardEq (by simp [G,B])
abbrev Γ := Lex (Fin 4 → ℤ)
abbrev F := HahnSeries Γ ℚ

def bits (a : G) : Fin 4 → Bool := ![a.1.1,a.1.2,a.2.1,a.2.2]
def weight (a : G) : Γ := toLex fun i => if bits a i then 1 else 0
def carry (a b : G) : Γ := toLex fun i => if bits a i && bits b i then 1 else 0

lemma wlaw (a b : G) :
    carry a b + carry a b + weight (op a b) = weight a + weight b := by
  apply ofLex.injective
  funext i
  have h : bits (op a b) i = (bits a i ^^ bits b i) := by fin_cases i <;> rfl
  change (if bits a i && bits b i then (1:ℤ) else 0) +
    (if bits a i && bits b i then 1 else 0) + (if bits (op a b) i then 1 else 0) =
    (if bits a i then 1 else 0) + (if bits b i then 1 else 0)
  rw [h]; cases bits a i <;> cases bits b i <;> decide

lemma distinct (a b : G) (x y : Γ) (h : x+x+weight a = y+y+weight b) : a = b := by
  have e (i) : bits a i = bits b i := by
    have H := congrFun (congrArg ofLex h) i
    change ofLex x i + ofLex x i + (if bits a i then 1 else 0) =
      ofLex y i + ofLex y i + (if bits b i then 1 else 0) at H
    cases ha : bits a i <;> cases hb : bits b i <;> simp [ha,hb] at H ⊢ <;> omega
  exact Prod.ext (Prod.ext (e 0) (e 1)) (Prod.ext (e 2) (e 3))

def pack (R : Type) [Field R] : FieldS where
  Carrier := R
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  mul := (· * ·)
  inv := (·⁻¹)
  add_assoc := add_assoc
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel
  add_comm := add_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_comm := mul_comm
  left_distrib := mul_add
  zero_ne_one := zero_ne_one
  mul_inv_cancel := fun _ h => mul_inv_cancel₀ h

def L := pack F

open HahnSeries

def signQ (b : Bool) : ℚ := if b then -1 else 1
def twist (a b : G) : L.Carrier := (single (carry a b) (signQ (crossG a b)) : F)
def sg (a : G) : L.Carrier := if flipG a then -1 else 1

lemma signMul (p q : Bool) : signQ p * signQ q = signQ (p ^^ q) := by
  cases p <;> cases q <;> norm_num [signQ]

lemma sg_eq (a) : sg a = (single (0 : Γ) (signQ (flipG a)) : F) := by
  change (if flipG a then (-1:F) else 1) = _
  cases flipG a <;> simp [signQ]

lemma twistNe (a b) : twist a b ≠ 0 := by
  change (single (carry a b) (signQ (crossG a b)) : F) ≠ 0
  apply single_ne_zero
  unfold signQ; split <;> norm_num

lemma twistUnit (a) : twist o a = 1 ∧ twist a o = 1 := by
  have h : carry o a = 0 := by
    apply ofLex.injective
    funext i; fin_cases i <;> rfl
  have e : carry a o = 0 := by
    rw [show carry a o = carry o a by simp [carry, Bool.and_comm], h]
  change (single (carry o a) (signQ (crossG o a)) : F) = 1 ∧
    (single (carry a o) (signQ (crossG a o)) : F) = 1
  rw [h,e]
  simp [crossG,crossB,o,signQ]

lemma twistAssoc (a b c) :
    twist a b * twist (op a b) c = twist b c * twist a (op b c) := by
  have e : carry a b + carry (op a b) c = carry b c + carry a (op b c) := by
    have H := wlaw (op a b) c
    rw [opAssoc] at H
    apply ofLex.injective
    funext i
    have get (x y : Γ) (h : x = y) := congrFun (congrArg ofLex h) i
    have h1 := get _ _ H
    have h2 := get _ _ (wlaw a b)
    have h3 := get _ _ (wlaw b c)
    have h4 := get _ _ (wlaw a (op b c))
    have ev (x y : Γ) : ofLex (x+y) i = ofLex x i + ofLex y i := rfl
    simp only [ev] at h1 h2 h3 h4 ⊢
    omega
  change (single (carry a b) (signQ (crossG a b)) : F) *
    single (carry (op a b) c) (signQ (crossG (op a b) c)) =
    single (carry b c) (signQ (crossG b c)) *
    single (carry a (op b c)) (signQ (crossG a (op b c)))
  rw [single_mul_single, single_mul_single, signMul, signMul, e, cocycle]

lemma twistAnti (a b) :
    twist a b * sg (op a b) = sg b * sg a * twist b a := by
  rw [sg_eq, sg_eq, sg_eq]
  change (single (carry a b) (signQ (crossG a b)) : F) *
    single (0:Γ) (signQ (flipG (op a b))) =
    single (0:Γ) (signQ (flipG b)) * single (0:Γ) (signQ (flipG a)) *
    single (carry b a) (signQ (crossG b a))
  have h : carry a b = carry b a := by simp [carry,Bool.and_comm]
  simp only [single_mul_single, signMul, h, add_zero, zero_add, antiSign]

lemma twistDiff (a b) (h : crossG a b ≠ crossG b a) : twist a b ≠ twist b a := by
  intro he
  have H := congrArg (fun x : F => x.coeff (carry a b)) he
  change (single (carry a b) (signQ (crossG a b)) : F).coeff (carry a b) =
    (single (carry b a) (signQ (crossG b a)) : F).coeff (carry a b) at H
  rw [show carry b a = carry a b by simp [carry, Bool.and_comm]] at H
  cases e : crossG a b <;> cases f : crossG b a <;> simp [e,f,signQ] at h H <;> norm_num at H

abbrev W := V L 16
def E (a : G) : W := stdBasis L (idx a)

lemma entry (a b) : E a (idx b) = if b = a then 1 else 0 := by
  simp only [E, stdBasis, EmbeddingLike.apply_eq_iff_eq]; rfl

lemma decomp (x : W) : ∑ a, x (idx a) • E a = x :=
  (Equiv.sum_comp idx (fun i => x i • stdBasis L i)).trans (expandV x)

def extendG {U : Type} [AddCommGroup U] [Module L.Carrier U] (v : G → U) :
    W →ₗ[L.Carrier] U where
  toFun x := ∑ a, x (idx a) • v a
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum, mul_smul]

lemma exE {U : Type} [AddCommGroup U] [Module L.Carrier U] (v : G → U) (a) :
    extendG v (E a) = v a := by
  change ∑ b, E a (idx b) • v b = _
  simp [entry, ite_smul]

def prodG : W →ₗ[L.Carrier] W →ₗ[L.Carrier] W :=
  extendG (fun a => extendG (fun b => twist a b • E (op a b)))

lemma mulE (a b) : prodG (E a) (E b) = twist a b • E (op a b) := by
  rw [prodG, exE, exE]

lemma mulForm (x y : W) :
    prodG x y = ∑ a, ∑ b, (x (idx a) * y (idx b) * twist a b) • E (op a b) := by
  conv => lhs; rw [← decomp x, ← decomp y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, mulE, mul_smul]
  rw [Finset.sum_comm]
  simp only [smul_comm (y _ ) (x _)]

lemma mulAssocG (x y z : W) : prodG (prodG x y) z = prodG x (prodG y z) := by
  rw [← decomp x, ← decomp y, ← decomp z]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  simp only [mulE, map_smul, LinearMap.smul_apply, ← mul_smul, opAssoc]
  congr 1
  simp only [twistAssoc]

def alg : FinDimAlg L 16 where
  mul := fun x y => prodG x y
  one := E o
  mul_assoc := mulAssocG
  one_mul := by
    intro x; rw [← decomp x]
    simp only [map_sum, map_smul, mulE, (twistUnit _).1, (opZero _).1, one_smul]
  mul_one := by
    intro x; rw [← decomp x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      mulE, (twistUnit _).2, (opZero _).2, one_smul]
  mul_add_left := by
    intro x y z
    change prodG (x+y) z = _
    rw [map_add]; rfl
  mul_add_right := fun x => map_add (prodG x)
  mul_smul_left := by
    intro c x y
    change prodG (c • x) y = _
    rw [map_smul]; rfl
  mul_smul_right := fun c x => map_smul (prodG x) c
  one_ne_zero := by
    intro h
    have H := congrFun h (idx o)
    rw [entry, if_pos rfl] at H
    exact (one_ne_zero : (1 : L.Carrier) ≠ 0) H

def invol : W →ₗ[L.Carrier] W := extendG (fun a => sg a • E a)

lemma invE (a) : invol (E a) = sg a • E a := exE _ _

lemma invInv (x : W) : invol (invol x) = x := by
  rw [← decomp x]
  simp only [map_sum, map_smul, invE]
  apply Finset.sum_congr rfl
  intro a _
  unfold sg
  split <;> simp

lemma invMul (x y : W) : invol (prodG x y) = prodG (invol y) (invol x) := by
  rw [← decomp x, ← decomp y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, invE]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [mulE, invE, map_smul, ← mul_smul, opComm b a]
  simp only [mul_assoc, twistAnti]
  congr 1
  ring

def sy : Fin 6 ≃ {a : G // flipG a = false} :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin]; decide)

def sk : Fin 10 ≃ {a : G // flipG a = true} :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin]; decide)

lemma combSame {n : ℕ} (p : Bool) (e : Fin n ≃ {a : G // flipG a = p})
    (c : Fin n → L.Carrier) (i : Fin n) :
    linComb L (fun j => E (e j).val) c (idx (e i).val) = c i := by
  rw [linComb, ks]
  have he (j) : (e i).val = (e j).val ↔ i = j :=
    Subtype.val_injective.eq_iff.trans e.injective.eq_iff
  simp [entry, he, show L.mul = (· * ·) from rfl]

lemma combOther {n : ℕ} (p : Bool) (e : Fin n ≃ {a : G // flipG a = p})
    (c : Fin n → L.Carrier) (a : G) (ha : flipG a ≠ p) :
    linComb L (fun j => E (e j).val) c (idx a) = 0 := by
  rw [linComb, ks]
  apply Finset.sum_eq_zero
  intro j _
  have hn : a ≠ (e j).val := by rintro rfl; exact ha (e j).property
  rw [entry, if_neg hn]
  exact mul_zero _

def symp : SympInv L 2 alg where
  sigma := invol
  sigma_add := map_add invol
  sigma_smul := map_smul invol
  sigma_mul := invMul
  sigma_invol := invInv
  symBasis i := E (sy i).val
  skewBasis i := E (sk i).val
  symBasis_sym i := by rw [invE, sg, if_neg (by simp [(sy i).property]), one_smul]
  skewBasis_skew i := by rw [invE, sg, if_pos (sk i).property, neg_one_smul]; rfl
  sym_skew_indep := by
    intro c e H
    have h (a : G) : linComb L (fun j => E (sy j).val) c (idx a) +
        linComb L (fun j => E (sk j).val) e (idx a) = 0 := congrFun H (idx a)
    constructor
    · intro i
      have u := h (sy i).val
      rw [combSame, combOther true sk _ _ (by simp [(sy i).property]), add_zero] at u
      exact u
    · intro i
      have u := h (sk i).val
      rw [combSame, combOther false sy _ _ (by simp [(sk i).property]), zero_add] at u
      exact u

lemma centralG : IsCentral L 16 alg := by
  intro z hz
  refine ⟨z (idx o), ?_⟩
  change z = z (idx o) • E o
  funext i
  obtain ⟨a,rfl⟩ := idx.surjective i
  rw [Pi.smul_apply, smul_eq_mul, entry]
  by_cases ha : a = o
  · simp [ha]
  rw [if_neg ha, mul_zero]
  obtain ⟨b,hb⟩ := noncentral a ha
  have H : prodG z (E b) = prodG (E b) z := hz _
  rw [← decomp z] at H
  have he (c) : op a b = op c b ↔ a = c := (opInj b).eq_iff
  have hf (c) : op a b = op b c ↔ a = c := by rw [opComm b c, he]
  have h := congrFun H (idx (op a b))
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, mulE,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, entry, he, hf] at h
  simp at h
  exact h.resolve_left (twistDiff a b hb)

def ord (x : L.Carrier) := (x : F).order
def score (x : W) (a : G) := ord (x (idx a)) + ord (x (idx a)) + weight a

lemma minimum (x : W) (hx : x ≠ 0) :
    ∃ a, x (idx a) ≠ 0 ∧ ∀ c, x (idx c) ≠ 0 → score x a ≤ score x c := by
  classical
  let s := Finset.univ.filter fun a => x (idx a) ≠ 0
  have h : s.Nonempty := by
    by_contra hn
    apply hx
    funext i
    obtain ⟨a,rfl⟩ := idx.surjective i
    by_contra hh
    exact hn ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩⟩
  obtain ⟨a, ha, he⟩ := Finset.exists_min_image s (score x) h
  exact ⟨a, (Finset.mem_filter.mp ha).2, fun c hc =>
    he c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)⟩

def term (x y : W) (a b : G) := x (idx a) * y (idx b) * twist a b

lemma scoreMul (x y : W) (a b) (hx : x (idx a) ≠ 0) (hy : y (idx b) ≠ 0) :
    ord (term x y a b) + ord (term x y a b) + weight (op a b) =
      score x a + score y b := by
  have he : ord (term x y a b) = ord (x (idx a)) + ord (y (idx b)) + carry a b := by
    have aux (u v : F) (hu : u ≠ 0) (hv : v ≠ 0) :
        (u * v * single (carry a b) (signQ (crossG a b))).order =
        u.order + v.order + carry a b := by
      have hq : signQ (crossG a b) ≠ 0 := by unfold signQ; split <;> norm_num
      rw [order_mul (mul_ne_zero hu hv) (single_ne_zero hq), order_mul hu hv, order_single hq]
    exact aux _ _ hx hy
  rw [he]
  unfold score
  rw [add_add_add_comm (ord _ + ord _), add_assoc, wlaw]
  abel

def pick (a : G) (g : Γ) : W →+ ℚ where
  toFun x := (x (idx a) : F).coeff g
  map_zero' := by change (0:F).coeff g = 0; simp
  map_add' x y := (coeff.addMonoidHom g : F →+ ℚ).map_add (x (idx a)) (y (idx a))

lemma nonzeroG (x y : W) (hx : x ≠ 0) (hy : y ≠ 0) : prodG x y ≠ 0 := by
  obtain ⟨a,ha,hA⟩ := minimum x hx
  obtain ⟨b,hb,hB⟩ := minimum y hy
  let g := ord (term x y a b)
  let f := pick (op a b) g
  have eval (c d : G) :
      f (term x y c d • E (op c d)) =
        if op a b = op c d then (term x y c d : F).coeff g else 0 := by
    change (((term x y c d • E (op c d)) (idx (op a b))) : F).coeff g = _
    rw [Pi.smul_apply, smul_eq_mul, entry]
    split
    · rw [mul_one]
    · rw [mul_zero]; change (0:F).coeff g = 0; simp
  have vanish (c d : G) (hne : c ≠ a ∨ d ≠ b) : f (term x y c d • E (op c d)) = 0 := by
    by_cases hc : x (idx c) = 0
    · simp [term,hc]
    by_cases hd : y (idx d) = 0
    · simp [term,hd]
    rw [eval]
    split
    next he =>
      apply coeff_eq_zero_of_lt_order
      have h : score x a + score y b < score x c + score y d := by
        rcases hne with h | h
        · exact add_lt_add_of_lt_of_le ((hA c hc).lt_of_ne
            (fun he => h (distinct c a _ _ he.symm))) (hB d hd)
        · exact add_lt_add_of_le_of_lt (hA c hc) ((hB d hd).lt_of_ne
            (fun he => h (distinct d b _ _ he.symm)))
      rw [← scoreMul x y a b ha hb, ← scoreMul x y c d hc hd, he] at h
      exact lt_of_not_ge fun hn => h.not_ge (add_le_add_left (add_le_add hn hn) _)
    · rfl
  intro h
  rw [mulForm] at h
  have H := congrArg f h
  simp only [map_sum, map_zero] at H
  change ∑ c, ∑ d, f (term x y c d • E (op c d)) = 0 at H
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)
        (fun c _ hc => Finset.sum_eq_zero fun d _ => vanish c d (.inl hc)),
      Finset.sum_eq_single_of_mem b (Finset.mem_univ _) (fun d _ hd => vanish a d (.inr hd)),
      eval, if_pos rfl] at H
  exact (mul_ne_zero (mul_ne_zero ha hb) (twistNe a b)) (coeff_order_eq_zero.mp H)

lemma divG : IsDivision L 16 alg := by
  intro x hx
  have inj : Function.Injective (left alg x) :=
    (injective_iff_map_eq_zero _).2 fun y h => by
      by_contra hy
      exact nonzeroG x y hx hy h
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective inj alg.one
  change alg.mul x y = alg.one at hy
  refine ⟨y, hy, inj ?_⟩
  rw [leval, leval, ← alg.mul_assoc, hy, alg.one_mul, alg.mul_one]

abbrev Q := ratQ.Carrier
abbrev H := V ratQ 4

def valQ : Q → ℚ := Quotient.lift (fun a : RatPair => (a.num : ℚ) / a.den)
  (by
    intro a b h
    have ha := a.den_pos
    have hb := b.den_pos
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    change a.num * (b.den : ℤ) = b.num * (a.den : ℤ) at h
    exact_mod_cast h)

lemma valInj : Function.Injective valQ := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b h
  have ha := a.den_pos
  have hb := b.den_pos
  change (a.num : ℚ) / a.den = (b.num : ℚ) / b.den at h
  have e := (div_eq_div_iff (by positivity) (by positivity)).mp h
  apply Quotient.sound
  change a.num * (b.den : ℤ) = b.num * (a.den : ℤ)
  exact_mod_cast e

lemma valAdd (x y : Q) : valQ (x+y) = valQ x + valQ y := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  have ha := a.den_pos
  have hb := b.den_pos
  change ((↑(a.num * (b.den : ℤ) + b.num * (a.den : ℤ)) : ℚ) / ↑(a.den*b.den)) =
    (a.num : ℚ)/a.den + (b.num : ℚ)/b.den
  push_cast
  field_simp

lemma valMul (x y : Q) : valQ (x*y) = valQ x * valQ y := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  change ((↑(a.num*b.num) : ℚ)/↑(a.den*b.den)) =
    (a.num : ℚ)/a.den * ((b.num : ℚ)/b.den)
  push_cast
  rw [div_mul_div_comm]

lemma valZero : valQ 0 = 0 := by
  change ((↑(0:ℤ) : ℚ)/↑(1:ℕ)) = 0
  norm_num

lemma twice (x : Q) (h : x = -x) : x = 0 := by
  have e := congrArg valQ (show x+x = 0 by conv => lhs; rhs; rw [h]
                                           exact add_neg_cancel x)
  rw [valAdd, valZero] at e
  apply valInj
  rw [valZero]
  linarith

def hm (x y : H) : H :=
  ![x 0*y 0-x 1*y 1-x 2*y 2-x 3*y 3,
    x 0*y 1+x 1*y 0+x 2*y 3-x 3*y 2,
    x 0*y 2-x 1*y 3+x 2*y 0+x 3*y 1,
    x 0*y 3+x 1*y 2-x 2*y 1+x 3*y 0]

def conjH (x : H) : H := ![x 0, -x 1, -x 2, -x 3]

set_option maxHeartbeats 800000 in
def ham : FinDimAlg ratQ 4 where
  mul := hm
  one := ![1,0,0,0]
  mul_assoc := by
    intro x y z; funext i; fin_cases i <;> simp [hm] <;> ring
  one_mul := by intro x; funext i; fin_cases i <;> simp [hm]
  mul_one := by intro x; funext i; fin_cases i <;> simp [hm]
  mul_add_left := by
    intro x y z
    change hm (x+y) z = hm x z + hm y z
    funext i; fin_cases i <;> simp [hm] <;> ring
  mul_add_right := by
    intro x y z
    change hm x (y+z) = hm x y + hm x z
    funext i; fin_cases i <;> simp [hm] <;> ring
  mul_smul_left := by
    intro c x y
    change hm (c • x) y = c • hm x y
    funext i; fin_cases i <;> simp [hm] <;> ring
  mul_smul_right := by
    intro c x y
    change hm x (c • y) = c • hm x y
    funext i; fin_cases i <;> simp [hm] <;> ring
  one_ne_zero := fun h => (one_ne_zero : (1:Q) ≠ 0) (congrFun h 0)

lemma hCentral : IsCentral ratQ 4 ham := by
  intro z hz
  have e (x : H) (i) : hm z x i = hm x z i := congrFun (hz x) i
  have a := e ![0,1,0,0] 2
  have b := e ![0,1,0,0] 3
  have c := e ![0,0,1,0] 3
  simp [hm] at a b c
  have h1 := twice (z 1) (by grind)
  have h2 := twice (z 2) (by grind)
  have h3 := twice (z 3) (by grind)
  refine ⟨z 0, ?_⟩
  change z = z 0 • (![1,0,0,0] : H)
  funext i; fin_cases i <;> simp [h1,h2,h3]

def normH (x : H) := x 0*x 0 + x 1*x 1 + x 2*x 2 + x 3*x 3

lemma hDiv : IsDivision ratQ 4 ham := by
  intro x hx
  have hn : normH x ≠ 0 := by
    intro h
    apply hx
    have e := congrArg valQ h
    simp only [normH, valAdd, valMul, valZero] at e
    change x = (0 : H)
    funext i
    apply valInj
    rw [Pi.zero_apply, valZero]
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (valQ (x 0)), sq_nonneg (valQ (x 1)),
      sq_nonneg (valQ (x 2)), sq_nonneg (valQ (x 3))]
  have l : ham.mul x (conjH x) = normH x • ham.one := by
    change hm x (conjH x) = normH x • (![1,0,0,0] : H)
    funext i; fin_cases i <;> simp [hm, conjH, normH] <;> ring
  have r : ham.mul (conjH x) x = normH x • ham.one := by
    change hm (conjH x) x = normH x • (![1,0,0,0] : H)
    funext i; fin_cases i <;> simp [hm, conjH, normH] <;> ring
  refine ⟨(normH x)⁻¹ • conjH x, ?_, ?_⟩
  · change left ham x (_ • _) = _
    rw [map_smul, leval, l, inv_smul_smul₀ hn]
  · change right ham x (_ • _) = _
    rw [map_smul, reval, r, inv_smul_smul₀ hn]

def hs : SympInv ratQ 1 ham where
  sigma := conjH
  sigma_add := by
    intro x y
    change conjH (x+y) = conjH x + conjH y
    funext i; fin_cases i <;> simp [conjH, add_comm]
  sigma_smul := by
    intro c x
    change conjH (c • x) = c • conjH x
    funext i; fin_cases i <;> simp [conjH]
  sigma_mul := by
    intro x y
    change conjH (hm x y) = hm (conjH y) (conjH x)
    funext i; fin_cases i <;> simp [conjH, hm] <;> ring
  sigma_invol := by intro x; funext i; fin_cases i <;> simp [conjH]
  symBasis _ := stdBasis ratQ (0 : Fin 4)
  skewBasis j := stdBasis ratQ (Fin.succ (j : Fin 3))
  symBasis_sym := by
    intro i
    funext j; fin_cases j <;> simp [conjH, stdBasis, show ratQ.zero = (0:Q) from rfl]
  skewBasis_skew := by
    intro i
    change conjH (stdBasis ratQ (Fin.succ (i : Fin 3))) = -stdBasis ratQ i.succ
    funext j; fin_cases j <;> simp [conjH, stdBasis, Ne.symm (Fin.succ_ne_zero _), show ratQ.zero = (0:Q) from rfl]
  sym_skew_indep := by
    intro c e h
    have H (i : Fin 4) : (∑ j : Fin 1, c j * stdBasis ratQ (0:Fin 4) i) +
        (∑ j : Fin 3, e j * stdBasis ratQ j.succ i) = 0 := by
      have hh := congrFun h i
      simp only [vecAdd, linComb, ks] at hh
      exact hh
    constructor
    · intro i
      fin_cases i
      simpa [stdBasis, Ne.symm (Fin.succ_ne_zero _), show ratQ.zero = (0:Q) from rfl, show ratQ.one = (1:Q) from rfl]
        using H 0
    · intro i
      simpa [stdBasis, Ne.symm (Fin.succ_ne_zero _), show ratQ.zero = (0:Q) from rfl, show ratQ.one = (1:Q) from rfl]
        using H i.succ

end Tits
open Tits

theorem OMA.solution : type_of% @OMA.S_mo_454119.main := by
  refine ⟨albert, ⟨L, rfl, alg, centralG, divG, ⟨symp⟩⟩, ?_,
    ⟨rfl, ham, hCentral, hDiv, ⟨hs⟩⟩⟩
  rintro K hK m hm ⟨_, A, hc, hd, h⟩
  have := hK (2*m) A hc hd (albert K m A hc hd h)
  omega
