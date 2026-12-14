import OMAStatements.S_mo_416674
import Mathlib

open TensorProduct

noncomputable section

namespace OMA.Aux416674

def r81_gen {F : Type*} [Field F] (h3 : (3 : F) = 0) (s : F) (hs : s ^ 4 + s + 2 = 0) :
    s ^ 81 = s := by
  linear_combination ((1)*s^1 + (1)*s^2 + (1)*s^3 + (1)*s^4 + (2)*s^5 + (1)*s^7 + (2)*s^8 + (1)*s^9 + (1)*s^10 + (2)*s^11 + (1)*s^12 + (2)*s^13 + (2)*s^15 + (2)*s^17 + (2)*s^18 + (1)*s^19 + (1)*s^20 + (2)*s^22 + (1)*s^24 + (1)*s^25 + (1)*s^28 + (2)*s^29 + (2)*s^30 + (2)*s^31 + (2)*s^33 + (1)*s^34 + (2)*s^37 + (2)*s^41 + (2)*s^42 + (2)*s^43 + (2)*s^44 + (1)*s^45 + (2)*s^47 + (1)*s^48 + (2)*s^49 + (2)*s^50 + (1)*s^51 + (2)*s^52 + (1)*s^53 + (1)*s^55 + (1)*s^57 + (1)*s^58 + (2)*s^59 + (2)*s^60 + (1)*s^62 + (2)*s^64 + (2)*s^65 + (2)*s^68 + (1)*s^69 + (1)*s^70 + (1)*s^71 + (1)*s^73 + (2)*s^74 + (1)*s^77) * hs + ((-1)*s^1 + (-1)*s^2 + (-1)*s^3 + (-1)*s^4 + (-2)*s^5 + (-1)*s^6 + (-1)*s^7 + (-2)*s^8 + (-2)*s^9 + (-1)*s^10 + (-2)*s^11 + (-2)*s^12 + (-2)*s^13 + (-1)*s^14 + (-2)*s^15 + (-1)*s^16 + (-2)*s^17 + (-2)*s^18 + (-2)*s^19 + (-1)*s^20 + (-1)*s^21 + (-2)*s^22 + (-1)*s^23 + (-1)*s^24 + (-1)*s^25 + (-1)*s^26 + (-1)*s^28 + (-2)*s^29 + (-2)*s^30 + (-2)*s^31 + (-1)*s^32 + (-2)*s^33 + (-2)*s^34 + (-1)*s^35 + (-2)*s^37 + (-1)*s^38 + (-2)*s^41 + (-2)*s^42 + (-2)*s^43 + (-2)*s^44 + (-2)*s^45 + (-1)*s^46 + (-2)*s^47 + (-2)*s^48 + (-2)*s^49 + (-2)*s^50 + (-2)*s^51 + (-2)*s^52 + (-2)*s^53 + (-1)*s^54 + (-1)*s^55 + (-1)*s^56 + (-1)*s^57 + (-1)*s^58 + (-2)*s^59 + (-2)*s^60 + (-1)*s^61 + (-1)*s^62 + (-1)*s^63 + (-2)*s^64 + (-2)*s^65 + (-1)*s^66 + (-2)*s^68 + (-2)*s^69 + (-1)*s^70 + (-1)*s^71 + (-1)*s^72 + (-1)*s^73 + (-2)*s^74 + (-1)*s^75 + (-1)*s^77 + (-1)*s^78) * h3


instance fact3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩

def k : Type := ZMod 3
instance instFieldk : Field k := inferInstanceAs (Field (ZMod 3))
instance instDEk : DecidableEq k := inferInstanceAs (DecidableEq (ZMod 3))
instance instFtk : Fintype k := inferInstanceAs (Fintype (ZMod 3))

/-- companion matrix of x^4 + x + 2 -/
def C : Matrix (Fin 4) (Fin 4) k := !![0, 0, 0, -2; 1, 0, 0, -1; 0, 1, 0, 0; 0, 0, 1, 0]

def cc (j a b : Fin 4) : k := (C ^ (a.val + b.val)) j 0

def C_pow_col (j l : Fin 4) : (C ^ l.val) j 0 = if j = l then 1 else 0 := by
  revert j l; decide +kernel

def C_pow_mul (a b : Fin 4) : C ^ a.val * C ^ b.val = ∑ j, cc j a b • C ^ j.val := by
  revert a b; unfold cc; decide +kernel

section
variable {S : Type*} [CommRing S] [Algebra k S]

def Mat (x : Fin 4 → S) : Matrix (Fin 4) (Fin 4) S :=
  ∑ j, x j • (C ^ j.val).map (algebraMap k S)

def mulc (x y : Fin 4 → S) : Fin 4 → S :=
  fun j => ∑ a, ∑ b, algebraMap k S (cc j a b) * (x a * y b)

def Mat_col (x : Fin 4 → S) (j : Fin 4) : Mat x j 0 = x j := by
  simp only [Mat, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, C_pow_col, smul_eq_mul]
  simp

def Mat_inj {x y : Fin 4 → S} (h : Mat x = Mat y) : x = y := by
  funext j; rw [← Mat_col x j, ← Mat_col y j, h]

def Mat_apply (x : Fin 4 → S) (u v : Fin 4) :
    Mat x u v = ∑ j, x j * algebraMap k S ((C ^ j.val) u v) := by
  simp only [Mat, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

def key' (a b u v : Fin 4) :
    ∑ w, (C ^ a.val) u w * (C ^ b.val) w v = ∑ j, cc j a b * (C ^ j.val) u v := by
  have := congrArg (fun M => M u v) (C_pow_mul a b)
  simpa [Matrix.mul_apply, Matrix.sum_apply] using this

def Mat_mulc (x y : Fin 4 → S) : Mat (mulc x y) = Mat x * Mat y := by
  ext u v
  rw [Matrix.mul_apply]
  have h1 : ∑ w, Mat x u w * Mat y w v = ∑ a, ∑ b, x a * y b *
      algebraMap k S (∑ w, (C ^ a.val) u w * (C ^ b.val) w v) := by
    simp only [Mat_apply, Fin.sum_univ_four, map_add, map_mul]; ring
  rw [h1]
  simp only [key']
  simp only [Mat_apply, mulc, Fin.sum_univ_four, map_add, map_mul]; ring

def e0 : Fin 4 → S := fun j => if j = 0 then 1 else 0

def Mat_e0 : Mat (e0 : Fin 4 → S) = 1 := by
  simp [Mat, e0]

def map_Mat {S' : Type*} [CommRing S'] [Algebra k S'] (f : S →ₐ[k] S') (x : Fin 4 → S) :
    (Mat x).map f = Mat (fun j => f (x j)) := by
  ext u v
  simp [Mat, Matrix.sum_apply, map_sum, Matrix.map_apply]

def det_Mat_map {S' : Type*} [CommRing S'] [Algebra k S'] (f : S →ₐ[k] S') (x : Fin 4 → S) :
    f (Mat x).det = (Mat (fun j => f (x j))).det := by
  rw [← map_Mat, AlgHom.map_det]; rfl

end


def map_mulc {S S' : Type*} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
    (f : S →ₐ[k] S') (x y : Fin 4 → S) (j : Fin 4) :
    f (mulc x y j) = mulc (fun i => f (x i)) (fun i => f (y i)) j := by
  simp [mulc, map_sum, map_mul]

def mulc_assoc {S : Type*} [CommRing S] [Algebra k S] (x y z : Fin 4 → S) :
    mulc (mulc x y) z = mulc x (mulc y z) := by
  apply Mat_inj; rw [Mat_mulc, Mat_mulc, Mat_mulc, Mat_mulc, mul_assoc]

def mulc_e0 {S : Type*} [CommRing S] [Algebra k S] (y : Fin 4 → S) : mulc e0 y = y := by
  apply Mat_inj; rw [Mat_mulc, Mat_e0, one_mul]

def e0_mulc {S : Type*} [CommRing S] [Algebra k S] (y : Fin 4 → S) : mulc y e0 = y := by
  apply Mat_inj; rw [Mat_mulc, Mat_e0, mul_one]

abbrev MP := MvPolynomial (Fin 6) k

def Xv : Fin 4 → MP := fun j => MvPolynomial.X ⟨j.val, by omega⟩

def Nk : MP := (Mat Xv).det

def Irel : Ideal MP :=
  Ideal.span {Nk - MvPolynomial.X 4 ^ 2, MvPolynomial.X 4 * MvPolynomial.X 5 - 1}

def A : Type := MP ⧸ Irel
instance instCRA : CommRing A := inferInstanceAs (CommRing (MP ⧸ Irel))
instance instAlgA : Algebra k A := inferInstanceAs (Algebra k (MP ⧸ Irel))
def mkA : MP →ₐ[k] A := Ideal.Quotient.mkₐ k Irel
def mkA_surj : Function.Surjective mkA := Ideal.Quotient.mk_surjective
def mkA_eq_zero (p : MP) : mkA p = 0 ↔ p ∈ Irel := Ideal.Quotient.eq_zero_iff_mem

def xA (j : Fin 4) : A := mkA (Xv j)
def aA : A := mkA (MvPolynomial.X 4)
def bA : A := mkA (MvPolynomial.X 5)

section lift
variable {T : Type*} [CommRing T] [Algebra k T]

def aeval_Nk (g : Fin 6 → T) :
    MvPolynomial.aeval g Nk = (Mat (fun j : Fin 4 => g ⟨j.val, by omega⟩)).det := by
  rw [Nk, det_Mat_map]; simp [Xv]

def liftA_ker (x : Fin 4 → T) (a b : T) (h1 : (Mat x).det = a ^ 2) (h2 : a * b = 1) :
    ∀ p ∈ Irel, MvPolynomial.aeval (R := k) ![x 0, x 1, x 2, x 3, a, b] p = 0 := by
  intro p hp
  have : Irel ≤ RingHom.ker (MvPolynomial.aeval (R := k) ![x 0, x 1, x 2, x 3, a, b]) := by
    rw [Irel, Ideal.span_le]
    rintro q (rfl | rfl)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, aeval_Nk,
        MvPolynomial.aeval_X]
      have : (fun j : Fin 4 => (![x 0, x 1, x 2, x 3, a, b] : Fin 6 → T) ⟨j.val, by omega⟩) = x := by
        funext j; fin_cases j <;> rfl
      rw [this, h1]; simp
    · simp [h2]
  exact (RingHom.mem_ker).1 (this hp)

def liftA (x : Fin 4 → T) (a b : T) (h1 : (Mat x).det = a ^ 2) (h2 : a * b = 1) : A →ₐ[k] T :=
  Ideal.Quotient.liftₐ Irel (MvPolynomial.aeval ![x 0, x 1, x 2, x 3, a, b]) (liftA_ker x a b h1 h2)

variable (x : Fin 4 → T) (a b : T) (h1 : (Mat x).det = a ^ 2) (h2 : a * b = 1)

def liftA_mk (p : MP) : liftA x a b h1 h2 (mkA p) =
    MvPolynomial.aeval ![x 0, x 1, x 2, x 3, a, b] p := by
  rfl

@[simp] def liftA_x (j : Fin 4) : liftA x a b h1 h2 (xA j) = x j := by
  rw [xA, liftA_mk]; fin_cases j <;> simp [Xv]
@[simp] def liftA_a : liftA x a b h1 h2 aA = a := by
  rw [aA, liftA_mk]; simp
@[simp] def liftA_b : liftA x a b h1 h2 bA = b := by
  rw [bA, liftA_mk]; simp

end lift

def A_hom_ext {T : Type*} [Semiring T] [Algebra k T] {f g : A →ₐ[k] T}
    (hx : ∀ j, f (xA j) = g (xA j)) (ha : f aA = g aA) (hb : f bA = g bA) : f = g := by
  have : f.comp mkA = g.comp mkA := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · exact hx 0
    · exact hx 1
    · exact hx 2
    · exact hx 3
    · exact ha
    · exact hb
  ext y
  obtain ⟨p, rfl⟩ := mkA_surj y
  exact congrArg (fun h => h p) this

def mkA_Nk : mkA Nk = aA ^ 2 := by
  have h : Nk - MvPolynomial.X 4 ^ 2 ∈ Irel := Ideal.subset_span (by simp)
  have := (mkA_eq_zero _).2 h
  rw [map_sub, sub_eq_zero] at this
  rw [aA, ← map_pow]; exact this

def aA_bA : aA * bA = 1 := by
  have h : MvPolynomial.X 4 * MvPolynomial.X 5 - 1 ∈ Irel := Ideal.subset_span (by simp)
  have := (mkA_eq_zero _).2 h
  rw [map_sub, sub_eq_zero, map_mul] at this
  exact this

def det_A_map {T : Type*} [CommRing T] [Algebra k T] (f : A →ₐ[k] T) :
    (Mat (fun j => f (xA j))).det = f aA ^ 2 := by
  have e := det_Mat_map (f.comp mkA) Xv
  simp only [AlgHom.comp_apply] at e
  rw [← Nk, mkA_Nk, map_pow] at e
  exact e.symm

def det_xA : (Mat xA).det = aA ^ 2 := det_A_map (AlgHom.id k A)

section bialg
open Algebra.TensorProduct

def xL : Fin 4 → A ⊗[k] A := fun j => xA j ⊗ₜ[k] (1 : A)
def xR : Fin 4 → A ⊗[k] A := fun j => (1 : A) ⊗ₜ[k] xA j

def det_xL : (Mat xL).det = (aA ⊗ₜ[k] (1 : A)) ^ 2 := by
  have := det_A_map (T := A ⊗[k] A) (includeLeft (S := k) : A →ₐ[k] A ⊗[k] A)
  simp only [includeLeft_apply] at this; exact this

def det_xR : (Mat xR).det = ((1 : A) ⊗ₜ[k] aA) ^ 2 := by
  have := det_A_map (T := A ⊗[k] A) (includeRight (R := k) : A →ₐ[k] A ⊗[k] A)
  simp only [includeRight_apply] at this; exact this

def comul_aux1 : (Mat (mulc xL xR)).det = (aA ⊗ₜ[k] aA) ^ 2 := by
  have h : aA ⊗ₜ[k] aA = (aA ⊗ₜ[k] (1:A)) * ((1:A) ⊗ₜ[k] aA) := by
    simp
  rw [Mat_mulc, Matrix.det_mul, det_xL, det_xR, h]; ring

def comul_aux2 : (aA ⊗ₜ[k] aA) * (bA ⊗ₜ[k] bA) = 1 := by
  simp [aA_bA, Algebra.TensorProduct.one_def]

def comulA : A →ₐ[k] A ⊗[k] A :=
  liftA (mulc xL xR) (aA ⊗ₜ aA) (bA ⊗ₜ bA) comul_aux1 comul_aux2

def counitA : A →ₐ[k] k :=
  liftA e0 1 1 (by rw [Mat_e0]; simp) (by simp)

@[simp] def comulA_x (j : Fin 4) : comulA (xA j) = mulc xL xR j := liftA_x _ _ _ _ _ j
@[simp] def comulA_a : comulA aA = aA ⊗ₜ aA := liftA_a _ _ _ _ _
@[simp] def comulA_b : comulA bA = bA ⊗ₜ bA := liftA_b _ _ _ _ _
@[simp] def counitA_x (j : Fin 4) : counitA (xA j) = e0 j := liftA_x _ _ _ _ _ j
@[simp] def counitA_a : counitA aA = 1 := liftA_a _ _ _ _ _
@[simp] def counitA_b : counitA bA = 1 := liftA_b _ _ _ _ _

def GLm : A ⊗[k] A →ₐ[k] A ⊗[k] (A ⊗[k] A) :=
  (Algebra.TensorProduct.assoc k k k A A A).toAlgHom.comp
      (Algebra.TensorProduct.map comulA (.id k A))
def GRm : A ⊗[k] A →ₐ[k] A ⊗[k] (A ⊗[k] A) := Algebra.TensorProduct.map (.id k A) comulA

def y1 : Fin 4 → A ⊗[k] (A ⊗[k] A) := fun c => xA c ⊗ₜ[k] ((1 : A) ⊗ₜ[k] (1 : A))
def y2 : Fin 4 → A ⊗[k] (A ⊗[k] A) := fun c => (1 : A) ⊗ₜ[k] (xA c ⊗ₜ[k] (1 : A))
def y3 : Fin 4 → A ⊗[k] (A ⊗[k] A) := fun c => (1 : A) ⊗ₜ[k] ((1 : A) ⊗ₜ[k] xA c)

def GLm_xL : (fun a => GLm (xL a)) = mulc y1 y2 := by
  funext a
  have h := map_mulc (S := A ⊗[k] A) (S' := A ⊗[k] (A ⊗[k] A))
    ((Algebra.TensorProduct.assoc k k k A A A).toAlgHom.comp
    (includeLeft (S := k) : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A)) xL xR a
  simp only [AlgHom.comp_apply, includeLeft_apply] at h
  rw [show xL a = xA a ⊗ₜ[k] (1:A) from rfl]
  simp only [GLm, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, comulA_x, map_one]
  rw [h]
  congr 1

def GLm_xR : (fun b => GLm (xR b)) = y3 := by
  funext b
  simp only [GLm, xR, y3, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, map_one,
    AlgHom.id_apply]
  rw [Algebra.TensorProduct.one_def]
  exact Algebra.TensorProduct.assoc_tmul (R := k) (S := k) (A := A) (C := A) (D := A) 1 1 (xA b)

def GRm_xL : (fun a => GRm (xL a)) = y1 := by
  funext a
  simp only [GRm, xL, y1, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  rw [Algebra.TensorProduct.one_def]

def GRm_xR : (fun b => GRm (xR b)) = mulc y2 y3 := by
  funext b
  have h := map_mulc (S := A ⊗[k] A) (S' := A ⊗[k] (A ⊗[k] A))
    (includeRight (R := k) : A ⊗[k] A →ₐ[k] A ⊗[k] (A ⊗[k] A)) xL xR b
  simp only [includeRight_apply] at h
  rw [show xR b = (1:A) ⊗ₜ[k] xA b from rfl]
  simp only [GRm, Algebra.TensorProduct.map_tmul, comulA_x, map_one, AlgHom.id_apply]
  rw [h]
  congr 1

def coassocA : (Algebra.TensorProduct.assoc k k k A A A).toAlgHom.comp
      ((Algebra.TensorProduct.map comulA (.id k A)).comp comulA)
      = (Algebra.TensorProduct.map (.id k A) comulA).comp comulA := by
  rw [← AlgHom.comp_assoc]
  change GLm.comp comulA = GRm.comp comulA
  apply A_hom_ext
  · intro j
    simp only [AlgHom.comp_apply, comulA_x]
    rw [map_mulc, map_mulc, GLm_xL, GLm_xR, GRm_xL, GRm_xR, mulc_assoc]
  · simp [GLm, GRm]
  · simp [GLm, GRm]


def e0_tmul_one {B : Type*} [CommRing B] [Algebra k B] :
    (fun a => (e0 a : k) ⊗ₜ[k] (1:B)) = (e0 : Fin 4 → k ⊗[k] B) := by
  funext a; unfold e0; split_ifs
  · exact Algebra.TensorProduct.one_def.symm
  · exact TensorProduct.zero_tmul _ _

def one_tmul_e0 {B : Type*} [CommRing B] [Algebra k B] :
    (fun a => (1:B) ⊗ₜ[k] (e0 a : k)) = (e0 : Fin 4 → B ⊗[k] k) := by
  funext a; unfold e0; split_ifs
  · exact Algebra.TensorProduct.one_def.symm
  · exact TensorProduct.tmul_zero _ _

def rTensorA : (Algebra.TensorProduct.map counitA (.id k A)).comp comulA
      = (Algebra.TensorProduct.lid k A).symm := by
  apply A_hom_ext
  · intro j
    simp only [AlgHom.comp_apply, comulA_x]
    rw [map_mulc]
    have h1 : (fun i => (Algebra.TensorProduct.map counitA (.id k A)) (xL i)) = e0 := by
      rw [← e0_tmul_one]; funext i; simp [xL]
    have h2 : (fun i => (Algebra.TensorProduct.map counitA (.id k A)) (xR i)) =
        fun i => (1:k) ⊗ₜ[k] xA i := by
      funext i; simp [xR]
    rw [h1, h2, mulc_e0]; rfl
  · simp
  · simp

def lTensorA : (Algebra.TensorProduct.map (.id k A) counitA).comp comulA
      = (Algebra.TensorProduct.rid k k A).symm := by
  apply A_hom_ext
  · intro j
    simp only [AlgHom.comp_apply, comulA_x]
    rw [map_mulc]
    have h1 : (fun i => (Algebra.TensorProduct.map (.id k A) counitA) (xR i)) = e0 := by
      rw [← one_tmul_e0]; funext i; simp [xR]
    have h2 : (fun i => (Algebra.TensorProduct.map (.id k A) counitA) (xL i)) =
        fun i => xA i ⊗ₜ[k] (1:k) := by
      funext i; simp [xL]
    rw [h1, h2, e0_mulc]; rfl
  · simp
  · simp

end bialg

instance instBialgA : Bialgebra k A :=
  Bialgebra.ofAlgHom comulA counitA coassocA rTensorA lTensorA


section hopf

def Mat_comm {S : Type*} [CommRing S] [Algebra k S] (x : Fin 4 → S) :
    Mat x * C.map (algebraMap k S) = C.map (algebraMap k S) * Mat x := by
  simp only [Mat, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← pow_succ, ← pow_succ']

def col_trick {S : Type*} [CommRing S] [Algebra k S] (Z : Matrix (Fin 4) (Fin 4) S)
    (hZ : Z * C.map (algebraMap k S) = C.map (algebraMap k S) * Z) (u v : Fin 4) :
    Z u v = ∑ w, (C ^ v.val).map (algebraMap k S) u w * Z w 0 := by
  have hp : Z * (C ^ v.val).map (algebraMap k S) = (C ^ v.val).map (algebraMap k S) * Z := by
    rw [Matrix.map_pow]
    exact (Commute.pow_right hZ v.val).eq
  have h1 : (Z * (C ^ v.val).map (algebraMap k S)) u 0 = Z u v := by
    rw [Matrix.mul_apply]
    simp only [Matrix.map_apply, C_pow_col]
    simp
  rw [← h1, hp, Matrix.mul_apply]

def Mat_of_comm {S : Type*} [CommRing S] [Algebra k S] (Y : Matrix (Fin 4) (Fin 4) S)
    (hY : Y * C.map (algebraMap k S) = C.map (algebraMap k S) * Y) :
    Mat (fun j => Y j 0) = Y := by
  ext u v
  rw [col_trick _ (Mat_comm _) u v, col_trick Y hY u v]
  simp only [Mat_col]

def MA : Matrix (Fin 4) (Fin 4) A := Mat xA

def MA_unit : IsUnit MA.det := by
  rw [MA, det_xA]; exact (IsUnit.of_mul_eq_one _ aA_bA).pow 2

def MA_inv_comm : MA⁻¹ * C.map (algebraMap k A) = C.map (algebraMap k A) * MA⁻¹ := by
  have h := Mat_comm xA
  have l : MA⁻¹ * MA = 1 := Matrix.nonsing_inv_mul _ MA_unit
  have r : MA * MA⁻¹ = 1 := Matrix.mul_nonsing_inv _ MA_unit
  calc MA⁻¹ * C.map (algebraMap k A) = MA⁻¹ * C.map (algebraMap k A) * (MA * MA⁻¹) := by
        rw [r, mul_one]
    _ = MA⁻¹ * (MA * C.map (algebraMap k A)) * MA⁻¹ := by
        rw [MA, h]; simp only [Matrix.mul_assoc]
    _ = C.map (algebraMap k A) * MA⁻¹ := by
        rw [← Matrix.mul_assoc, l, Matrix.one_mul]

def sA : Fin 4 → A := fun j => MA⁻¹ j 0

def Mat_sA : Mat sA = MA⁻¹ := Mat_of_comm _ MA_inv_comm

def det_sA : (Mat sA).det = bA ^ 2 := by
  rw [Mat_sA]
  have l : MA⁻¹ * MA = 1 := Matrix.nonsing_inv_mul _ MA_unit
  have hd : (MA⁻¹).det * aA ^ 2 = 1 := by
    rw [← det_xA, ← MA, ← Matrix.det_mul, l, Matrix.det_one]
  calc (MA⁻¹).det = (MA⁻¹).det * (aA * bA) ^ 2 := by rw [aA_bA]; ring
    _ = ((MA⁻¹).det * aA ^ 2) * bA ^ 2 := by ring
    _ = bA ^ 2 := by rw [hd, one_mul]

def bA_aA : bA * aA = 1 := by rw [mul_comm]; exact aA_bA

def antipA : A →ₐ[k] A := liftA sA bA aA det_sA bA_aA

def mulc_sA : mulc sA xA = e0 := by
  apply Mat_inj
  rw [Mat_mulc, Mat_sA, Mat_e0]
  exact Matrix.nonsing_inv_mul _ MA_unit

def mulc_sA' : mulc xA sA = e0 := by
  apply Mat_inj
  rw [Mat_mulc, Mat_sA, Mat_e0]
  exact Matrix.mul_nonsing_inv _ MA_unit

def e0_A (j : Fin 4) : (e0 j : A) = algebraMap k A (e0 j) := by
  unfold e0; split_ifs <;> simp

instance instHopfA : HopfAlgebra k A :=
  HopfAlgebra.ofAlgHom antipA
    (by
      apply A_hom_ext
      · intro j
        rw [AlgHom.comp_apply, AlgHom.comp_apply]
        change _ = algebraMap k A (counitA (xA j))
        rw [show (Bialgebra.comulAlgHom k A) (xA j) = comulA (xA j) from rfl, comulA_x, map_mulc,
          counitA_x]
        have h1 : (fun i => (Algebra.TensorProduct.lift antipA (.id k A)
            (fun _ ↦ Commute.all _)) (xL i)) = sA := by
          funext i; simp [xL, antipA]
        have h2 : (fun i => (Algebra.TensorProduct.lift antipA (.id k A)
            (fun _ ↦ Commute.all _)) (xR i)) = xA := by
          funext i; simp [xR, antipA]
        rw [h1, h2, mulc_sA, e0_A]
      · change _ = algebraMap k A (counitA aA)
        rw [AlgHom.comp_apply, show (Bialgebra.comulAlgHom k A) aA = comulA aA from rfl, comulA_a]
        simp [antipA, bA_aA]
      · change _ = algebraMap k A (counitA bA)
        rw [AlgHom.comp_apply, show (Bialgebra.comulAlgHom k A) bA = comulA bA from rfl, comulA_b]
        simp [antipA, aA_bA])
    (by
      apply A_hom_ext
      · intro j
        rw [AlgHom.comp_apply, AlgHom.comp_apply]
        change _ = algebraMap k A (counitA (xA j))
        rw [show (Bialgebra.comulAlgHom k A) (xA j) = comulA (xA j) from rfl, comulA_x, map_mulc,
          counitA_x]
        have h1 : (fun i => (Algebra.TensorProduct.lift (.id k A) antipA
            (fun _ _ ↦ Commute.all _ _)) (xL i)) = xA := by
          funext i; simp [xL, antipA]
        have h2 : (fun i => (Algebra.TensorProduct.lift (.id k A) antipA
            (fun _ _ ↦ Commute.all _ _)) (xR i)) = sA := by
          funext i; simp [xR, antipA]
        rw [h1, h2, mulc_sA', e0_A]
      · change _ = algebraMap k A (counitA aA)
        rw [AlgHom.comp_apply, show (Bialgebra.comulAlgHom k A) aA = comulA aA from rfl, comulA_a]
        simp [antipA, aA_bA]
      · change _ = algebraMap k A (counitA bA)
        rw [AlgHom.comp_apply, show (Bialgebra.comulAlgHom k A) bA = comulA bA from rfl, comulA_b]
        simp [antipA, bA_aA])

end hopf

section roots

abbrev Kb := AlgebraicClosure k

instance charPk : CharP k 3 := inferInstanceAs (CharP (ZMod 3) 3)

instance charPKb : CharP Kb 3 :=
  charP_of_injective_algebraMap (algebraMap k Kb).injective 3

def three_Kb : (3 : Kb) = 0 := CharP.cast_eq_zero Kb 3

def exists_r : ∃ r : Kb, r ^ 4 + r + 2 = 0 := by
  have hdeg : (Polynomial.X ^ 4 + Polynomial.X + Polynomial.C (2 : Kb)).degree ≠ 0 := by
    rw [Polynomial.degree_add_C (by
      rw [Polynomial.degree_add_eq_left_of_degree_lt] <;> simp [Polynomial.degree_X_pow]),
      Polynomial.degree_add_eq_left_of_degree_lt] <;> simp [Polynomial.degree_X_pow]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
  exact ⟨z, by simpa [Polynomial.IsRoot] using hz⟩

def r : Kb := exists_r.choose
def hr : r ^ 4 + r + 2 = 0 := exists_r.choose_spec

def frob_root (s : Kb) (hs : s ^ 4 + s + 2 = 0) : (s ^ 3) ^ 4 + s ^ 3 + 2 = 0 := by
  have h3 := three_Kb
  have : (s ^ 4 + s + 2) ^ 3 = 0 := by rw [hs]; ring
  linear_combination this -
    (s^9 + 2*s^8 + s^6 + 4*s^5 + 4*s^4 + 2*s^2 + 4*s + 2) * h3

def ne1 : r ^ 3 ≠ r := by
  intro h
  have hQ : r ^ 3 - r = 0 := by rw [h]; ring
  have : (1 : Kb) = 0 := by
    linear_combination (r^2 + r + 2) * hr + (2*r^3 + 2*r^2 + 1) * hQ
      - (r^6 + r^5 + r^2 + r + 1) * three_Kb
  exact one_ne_zero this

def ne2 : r ^ 9 ≠ r := by
  intro h
  have hQ : r ^ 9 - r = 0 := by rw [h]; ring
  have : (1 : Kb) = 0 := by
    linear_combination (2*r^8 + 2*r^6 + r^5 + 2*r^4 + r^3 + r^2 + 2*r + 2) * hr
      + (r^3 + r) * hQ
      - (r^12 + r^10 + r^9 + 2*r^8 + r^7 + 2*r^6 + 2*r^5 + 2*r^4 + r^3 + r^2 + 2*r + 1) * three_Kb
  exact one_ne_zero this

def ne3 : r ^ 27 ≠ r := by
  intro h
  have hQ : r ^ 27 - r = 0 := by rw [h]; ring
  have : (1 : Kb) = 0 := by
    linear_combination (2*r^25 + r^24 + r^23 + r^22 + r^21 + r^17 + 2*r^14 + r^13 + r^11 + r^10
        + r^9 + 2*r^8 + 2*r^5 + 2*r^4 + r^2 + 2) * hr
      + (r^2 + 2*r + 2) * hQ
      - (r^29 + r^28 + r^27 + r^26 + 2*r^25 + r^24 + r^23 + r^22 + r^21 + r^18 + r^17 + r^15
        + 2*r^14 + r^13 + r^12 + r^11 + r^10 + 2*r^9 + 2*r^8 + r^6 + 2*r^5 + 2*r^4 + 1) * three_Kb
  exact one_ne_zero this

def pow3_inj (n : ℕ) (x y : Kb) (h : x ^ (3 ^ n) = y ^ (3 ^ n)) : x = y := by
  have : (x - y) ^ (3 ^ n) = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (by positivity) |>.1 this)

def ri : Fin 4 → Kb := fun i => r ^ (3 ^ i.val)

def ri_ne (a b : ℕ) (hab : a < b) (hb : b ≤ 3) : r ^ (3 ^ a) ≠ r ^ (3 ^ b) := by
  intro h
  have e : r ^ (3 ^ b) = (r ^ (3 ^ (b - a))) ^ (3 ^ a) := by
    rw [← pow_mul, ← pow_add]; congr 2; omega
  rw [e] at h
  have h2 := pow3_inj a _ _ h
  have : b - a = 1 ∨ b - a = 2 ∨ b - a = 3 := by omega
  rcases this with h' | h' | h' <;> rw [h'] at h2 <;> norm_num at h2
  · exact ne1 h2.symm
  · exact ne2 h2.symm
  · exact ne3 h2.symm

def ri_inj : Function.Injective ri := by
  intro i j h
  simp only [ri] at h
  rcases lt_trichotomy i.val j.val with h1 | h1 | h1
  · exact absurd h (ri_ne _ _ h1 (by omega))
  · exact Fin.ext h1
  · exact absurd h.symm (ri_ne _ _ h1 (by omega))

def ri_root (i : Fin 4) : ri i ^ 4 + ri i + 2 = 0 := by
  have h1 := frob_root r hr
  have h2 := frob_root _ h1
  have h3 := frob_root _ h2
  fin_cases i
  · simpa [ri] using hr
  · simpa [ri] using h1
  · simp only [ri]; rw [show (3:ℕ) ^ 2 = 3 * 3 by norm_num, pow_mul]; exact h2
  · simp only [ri]; rw [show (3:ℕ) ^ 3 = 3 * 3 * 3 by norm_num, pow_mul, pow_mul]; exact h3

def V : Matrix (Fin 4) (Fin 4) Kb := Matrix.vandermonde ri

def V_det : IsUnit V.det :=
  isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 ri_inj)

def W : Matrix (Fin 4) (Fin 4) Kb := V⁻¹
def VW : V * W = 1 := Matrix.mul_nonsing_inv _ V_det
def WV : W * V = 1 := Matrix.nonsing_inv_mul _ V_det

def alg2 : algebraMap k Kb 2 = 2 := by
  rw [← one_add_one_eq_two, map_add, map_one]; norm_num

def rho_base (s : Kb) (hs : s ^ 4 + s + 2 = 0) (v : Fin 4) :
    ∑ u, s ^ u.val * algebraMap k Kb (C u v) = s ^ (v.val + 1) := by
  fin_cases v <;> simp [C, Fin.sum_univ_four, alg2] <;> linear_combination (-1 : Kb) * hs

def rho (s : Kb) (hs : s ^ 4 + s + 2 = 0) (n : ℕ) (v : Fin 4) :
    ∑ w, s ^ w.val * algebraMap k Kb ((C ^ n) w v) = s ^ n * s ^ v.val := by
  induction n generalizing v with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ u, ∑ w, s ^ w.val * (algebraMap k Kb ((C ^ n) w u) * algebraMap k Kb (C u v)) =
        s ^ n * s ^ u.val * algebraMap k Kb (C u v) := by
      intro u; rw [← ih u, Finset.sum_mul]; congr 1; funext w; ring
    simp only [this]
    rw [show (∑ u, s ^ n * s ^ u.val * algebraMap k Kb (C u v)) =
      s ^ n * ∑ u, s ^ u.val * algebraMap k Kb (C u v) by rw [Finset.mul_sum]; congr 1; funext u; ring]
    rw [rho_base s hs v]; ring

end roots

section diag
variable {S : Type*} [CommRing S] [Algebra Kb S] [Algebra k S] [IsScalarTower k Kb S]

def root_cc (i a b : Fin 4) :
    ri i ^ a.val * ri i ^ b.val = ∑ j, ri i ^ j.val * algebraMap k Kb (cc j a b) := by
  have := rho (ri i) (ri_root i) (a.val + b.val) 0
  simp only [Fin.val_zero, pow_zero, mul_one] at this
  rw [← pow_add, ← this]; rfl

def ev (x : Fin 4 → S) (i : Fin 4) : S := ∑ j, algebraMap Kb S (ri i ^ j.val) * x j

def algk (c : k) : algebraMap k S c = algebraMap Kb S (algebraMap k Kb c) :=
  IsScalarTower.algebraMap_apply k Kb S c

def ev_mulc (x y : Fin 4 → S) (i : Fin 4) : ev (mulc x y) i = ev x i * ev y i := by
  have h1 : ev x i * ev y i = ∑ a : Fin 4, ∑ b : Fin 4,
      algebraMap Kb S (ri i ^ a.val * ri i ^ b.val) * (x a * y b) := by
    simp only [ev, Fin.sum_univ_four, map_mul]; ring
  rw [h1]
  simp only [root_cc]
  simp only [ev, mulc, Fin.sum_univ_four, map_add, map_mul, algk (S := S)]; ring

def VMat (x : Fin 4 → S) :
    V.map (algebraMap Kb S) * Mat x = Matrix.diagonal (ev x) * V.map (algebraMap Kb S) := by
  ext i l
  rw [Matrix.diagonal_mul, Matrix.mul_apply]
  have h1 : ∑ w, V.map (algebraMap Kb S) i w * Mat x w l = ∑ j : Fin 4, x j *
      algebraMap Kb S (∑ w : Fin 4, ri i ^ w.val * algebraMap k Kb ((C ^ j.val) w l)) := by
    simp only [V, Matrix.map_apply, Matrix.vandermonde_apply, Mat_apply, Fin.sum_univ_four,
      map_add, map_mul, algk (S := S)]; ring
  rw [h1]
  simp only [rho (ri i) (ri_root i)]
  simp only [ev, V, Matrix.map_apply, Matrix.vandermonde_apply, Fin.sum_univ_four, map_add,
    map_mul]; ring

def det_Mat_ev (x : Fin 4 → S) : (Mat x).det = ∏ i, ev x i := by
  have h := congrArg Matrix.det (VMat x)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h
  have hu : IsUnit (V.map (algebraMap Kb S)).det := by
    have e : algebraMap Kb S V.det = (V.map (algebraMap Kb S)).det := RingHom.map_det _ _
    rw [← e]; exact V_det.map _
  rw [mul_comm] at h
  exact hu.mul_right_cancel h

end diag

def W_ev {S : Type*} [CommRing S] [Algebra Kb S] [Algebra k S] [IsScalarTower k Kb S]
    (y : Fin 4 → S) (i : Fin 4) :
    ev (fun j => ∑ l, algebraMap Kb S (W j l) * y l) i = y i := by
  have h : ∀ l, ∑ j : Fin 4, ri i ^ j.val * W j l = (1 : Matrix (Fin 4) (Fin 4) Kb) i l := by
    intro l; rw [← VW, Matrix.mul_apply]; rfl
  have e : ev (fun j => ∑ l, algebraMap Kb S (W j l) * y l) i =
      ∑ l : Fin 4, algebraMap Kb S (∑ j : Fin 4, ri i ^ j.val * W j l) * y l := by
    simp only [ev, Fin.sum_univ_four, map_add, map_mul]; ring
  rw [e]; simp only [h, Matrix.one_apply]; simp

def W_sum {S : Type*} [CommRing S] [Algebra Kb S] [Algebra k S] [IsScalarTower k Kb S]
    (x : Fin 4 → S) (j : Fin 4) :
    ∑ l, algebraMap Kb S (W j l) * ev x l = x j := by
  have h : ∀ m, ∑ l : Fin 4, W j l * ri l ^ m.val = (1 : Matrix (Fin 4) (Fin 4) Kb) j m := by
    intro m; rw [← WV, Matrix.mul_apply]; rfl
  have e : ∑ l, algebraMap Kb S (W j l) * ev x l =
      ∑ m : Fin 4, algebraMap Kb S (∑ l : Fin 4, W j l * ri l ^ m.val) * x m := by
    simp only [ev, Fin.sum_univ_four, map_add, map_mul]; ring
  rw [e]; simp only [h, Matrix.one_apply]; simp

section base

abbrev KA := Kb ⊗[k] A
abbrev G := Fin 4 → ℤ
abbrev KG := AddMonoidAlgebra Kb G

def xT : Fin 4 → KA := fun j => (1 : Kb) ⊗ₜ[k] xA j
def aT : KA := (1 : Kb) ⊗ₜ[k] aA
def bT : KA := (1 : Kb) ⊗ₜ[k] bA

def det_xT : (Mat xT).det = aT ^ 2 := by
  have := det_A_map (T := KA) (Algebra.TensorProduct.includeRight (R := k) (A := Kb))
  simp only [Algebra.TensorProduct.includeRight_apply] at this
  exact this

def aT_bT : aT * bT = 1 := by
  rw [aT, bT, Algebra.TensorProduct.tmul_mul_tmul, one_mul, aA_bA, Algebra.TensorProduct.one_def]

def U (i : Fin 4) : KA := ev xT i

def prod_U : ∏ i, U i = aT ^ 2 := by rw [← det_xT, det_Mat_ev]; rfl

def aT_unit : IsUnit aT := IsUnit.of_mul_eq_one _ aT_bT

def U_unit (i : Fin 4) : IsUnit (U i) :=
  isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (prod_U ▸ aT_unit.pow 2)

def gen : Fin 4 → KAˣ := ![(U_unit 1).unit, (U_unit 2).unit, (U_unit 3).unit, aT_unit.unit]

def chi : Multiplicative G →* KAˣ where
  toFun v := ∏ l, gen l ^ (Multiplicative.toAdd v l)
  map_one' := by simp
  map_mul' v w := by
    simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

def Psi : KG →ₐ[Kb] KA := AddMonoidAlgebra.lift Kb KA G ((Units.coeHom KA).comp chi)

def Psi_single (g : G) : Psi (AddMonoidAlgebra.single g 1) = (chi (Multiplicative.ofAdd g) : KA) := by
  simp [Psi, AddMonoidAlgebra.lift_single]

def gv : Fin 4 → G := ![![-1, -1, -1, 2], Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]
def uG (l : Fin 4) : KG := AddMonoidAlgebra.single (gv l) 1
def aG : KG := AddMonoidAlgebra.single (Pi.single 3 1) 1
def bG : KG := AddMonoidAlgebra.single (-Pi.single 3 1) 1

def wu : Fin 4 → KG := fun j => ∑ l, algebraMap Kb KG (W j l) * uG l

def ev_wu (i : Fin 4) : ev wu i = uG i := W_ev uG i

def prod_uG : ∏ i, uG i = aG ^ 2 := by
  simp only [Fin.prod_univ_four, uG, aG, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_pow,
    one_mul, one_pow]
  congr 1
  funext m; fin_cases m <;> decide

def aG_bG : aG * bG = 1 := by
  rw [aG, bG, AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]; rfl

def phiA : A →ₐ[k] KG :=
  liftA wu aG bG (by rw [det_Mat_ev]; simp only [ev_wu]; exact prod_uG) aG_bG

def Phi : KA →ₐ[Kb] KG :=
  Algebra.TensorProduct.lift (Algebra.ofId Kb KG) phiA (fun _ _ => Commute.all _ _)

def ev_map {S S' : Type*} [CommRing S] [Algebra Kb S] [Algebra k S] [IsScalarTower k Kb S]
    [CommRing S'] [Algebra Kb S'] [Algebra k S'] [IsScalarTower k Kb S']
    (f : S →ₐ[Kb] S') (x : Fin 4 → S) (i : Fin 4) : f (ev x i) = ev (fun j => f (x j)) i := by
  simp [ev, map_sum, map_mul]

def aux_inv {R : Type*} [CommRing R] (u0 u1 u2 u3 i0 i1 i2 : R) (h0 : u1 * i0 = 1)
    (h1 : u2 * i1 = 1) (h2 : u3 * i2 = 1) : i0 * i1 * i2 * (u0 * u1 * u2 * u3) = u0 := by
  linear_combination (u0 * u2 * i1 * u3 * i2) * h0 + (u0 * u3 * i2) * h1 + u0 * h2

def chi_single (m : Fin 4) : (chi (Multiplicative.ofAdd (Pi.single m 1)) : KA) = (gen m : KA) := by
  simp only [chi, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [Finset.prod_eq_single m (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zpow_zero])
    (fun h => absurd (Finset.mem_univ m) h), Pi.single_eq_same, zpow_one]

def aux_inv2 {R : Type*} [CommRing R] (u0 u1 u2 u3 i0 i1 i2 a : R) (h0 : u1 * i0 = 1)
    (h1 : u2 * i1 = 1) (h2 : u3 * i2 = 1) (hP : u0 * u1 * u2 * u3 = a ^ 2) :
    a * a * i0 * i1 * i2 = u0 := by
  linear_combination (-(i0 * i1 * i2)) * hP + (u0 * u2 * i1 * u3 * i2) * h0 + (u0 * u3 * i2) * h1
    + u0 * h2

def chi_single' (m : Fin 4) : chi (Multiplicative.ofAdd (Pi.single m 1)) = gen m :=
  Units.ext (chi_single m)

def chi_gv (l : Fin 4) : (chi (Multiplicative.ofAdd (gv l)) : KA) = U l := by
  fin_cases l
  · have hg : gv 0 = (Pi.single 3 1 + Pi.single 3 1) + (-Pi.single 0 1) + (-Pi.single 1 1)
        + (-Pi.single 2 1) := by
      funext i; fin_cases i <;> rfl
    have hc : chi (Multiplicative.ofAdd (gv ((0 : Fin 4)))) =
        gen 3 * gen 3 * (gen 0)⁻¹ * (gen 1)⁻¹ * (gen 2)⁻¹ := by
      rw [hg, ofAdd_add, ofAdd_add, ofAdd_add, ofAdd_add, ofAdd_neg, ofAdd_neg, ofAdd_neg,
        map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv,
        chi_single', chi_single', chi_single', chi_single']
    show (chi (Multiplicative.ofAdd (gv 0)) : KA) = U 0
    rw [hc]
    have h0 : U 1 * (((gen 0)⁻¹ : KAˣ) : KA) = 1 := by
      rw [show U 1 = ((gen 0 : KAˣ) : KA) from rfl, Units.mul_inv]
    have h1 : U 2 * (((gen 1)⁻¹ : KAˣ) : KA) = 1 := by
      rw [show U 2 = ((gen 1 : KAˣ) : KA) from rfl, Units.mul_inv]
    have h2 : U 3 * (((gen 2)⁻¹ : KAˣ) : KA) = 1 := by
      rw [show U 3 = ((gen 2 : KAˣ) : KA) from rfl, Units.mul_inv]
    have hP := prod_U
    rw [Fin.prod_univ_four] at hP
    have h3 : ((gen 3 : KAˣ) : KA) = aT := rfl
    rw [Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, h3]
    exact aux_inv2 (U 0) (U 1) (U 2) (U 3) _ _ _ aT h0 h1 h2 hP
  · show (chi (Multiplicative.ofAdd (Pi.single 0 1)) : KA) = U 1
    rw [chi_single]; rfl
  · show (chi (Multiplicative.ofAdd (Pi.single 1 1)) : KA) = U 2
    rw [chi_single]; rfl
  · show (chi (Multiplicative.ofAdd (Pi.single 2 1)) : KA) = U 3
    rw [chi_single]; rfl

def Psi_uG (l : Fin 4) : Psi (uG l) = U l := by rw [uG, Psi_single, chi_gv]

def Psi_aG : Psi aG = aT := by
  rw [aG, Psi_single]
  simp [chi, Fin.prod_univ_four, gen]

def Phi_xT (j : Fin 4) : Phi (xT j) = wu j := by
  simp [Phi, xT, phiA, ← AddMonoidAlgebra.one_def]

def Phi_aT : Phi aT = aG := by simp [Phi, aT, phiA, ← AddMonoidAlgebra.one_def]
def Phi_bT : Phi bT = bG := by simp [Phi, bT, phiA, ← AddMonoidAlgebra.one_def]

def Phi_U (l : Fin 4) : Phi (U l) = uG l := by
  rw [U, ev_map]; simp only [Phi_xT]; exact ev_wu l

def Psi_Phi : Psi.comp Phi = AlgHom.id Kb KA := by
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · apply A_hom_ext
    · intro j
      change Psi (Phi (xT j)) = xT j
      rw [Phi_xT, wu, map_sum]
      simp only [map_mul, AlgHom.commutes, Psi_uG]
      exact W_sum xT j
    · change Psi (Phi aT) = aT
      rw [Phi_aT, Psi_aG]
    · change Psi (Phi bT) = bT
      rw [Phi_bT]
      have h1 : Psi aG * Psi bG = 1 := by rw [← map_mul, aG_bG, map_one]
      rw [Psi_aG] at h1
      calc Psi bG = (bT * aT) * Psi bG := by rw [mul_comm bT, aT_bT, one_mul]
        _ = bT := by rw [mul_assoc, h1, mul_one]

def Phi_Psi_single (g : G) :
    Phi (Psi (AddMonoidAlgebra.single g 1)) = AddMonoidAlgebra.single g 1 := by
  let H : AddSubgroup G :=
    { carrier := {g | Phi (Psi (AddMonoidAlgebra.single g 1)) = AddMonoidAlgebra.single g 1}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at *
        rw [← one_mul (1 : Kb), ← AddMonoidAlgebra.single_mul_single, map_mul, map_mul, ha, hb]
      zero_mem' := by
        simp only [Set.mem_setOf_eq]
        rw [← AddMonoidAlgebra.one_def, map_one, map_one]
      neg_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at *
        have e1 : AddMonoidAlgebra.single a (1:Kb) * AddMonoidAlgebra.single (-a) 1 = 1 := by
          rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]; rfl
        have e2 : Phi (Psi (AddMonoidAlgebra.single (-a) (1:Kb))) * AddMonoidAlgebra.single a 1 = 1 := by
          rw [← ha, ← map_mul, ← map_mul, AddMonoidAlgebra.single_mul_single, neg_add_cancel,
            one_mul, ← AddMonoidAlgebra.one_def, map_one, map_one]
        calc Phi (Psi (AddMonoidAlgebra.single (-a) (1:Kb)))
            = Phi (Psi (AddMonoidAlgebra.single (-a) (1:Kb))) *
              (AddMonoidAlgebra.single a 1 * AddMonoidAlgebra.single (-a) 1) := by rw [e1, mul_one]
          _ = AddMonoidAlgebra.single (-a) 1 := by rw [← mul_assoc, e2, one_mul] }
  have hb : ∀ i : Fin 4, Pi.single i 1 ∈ H := by
    intro i
    fin_cases i
    · show Phi (Psi (uG 1)) = uG 1
      rw [Psi_uG, Phi_U]
    · show Phi (Psi (uG 2)) = uG 2
      rw [Psi_uG, Phi_U]
    · show Phi (Psi (uG 3)) = uG 3
      rw [Psi_uG, Phi_U]
    · show Phi (Psi aG) = aG
      rw [Psi_aG, Phi_aT]
  have hall : g ∈ H := by
    rw [← Finset.univ_sum_single g]
    refine AddSubgroup.sum_mem _ (fun i _ => ?_)
    have : Pi.single i (g i) = g i • (Pi.single i (1:ℤ) : G) := by
      ext m; simp [Pi.single_apply]
    rw [this]; exact AddSubgroup.zsmul_mem _ (hb i) _
  exact hall

def Phi_Psi : Phi.comp Psi = AlgHom.id Kb KG :=
  AddMonoidAlgebra.algHom_ext (fun g => Phi_Psi_single g) (Subsingleton.elim _ _)

end base

section gl
open Algebra.TensorProduct

def ringhom_k {S S' : Type*} [CommRing S] [CommRing S'] [Algebra k S] [Algebra k S']
    (f : S →+* S') (c : k) : f (algebraMap k S c) = algebraMap k S' c := by
  have := RingHom.ext_zmod (n := 3) (f.comp (algebraMap k S)) (algebraMap k S')
  exact congrArg (fun g => g c) this

def map_mulc_rh {S S' : Type*} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
    (f : S →+* S') (x y : Fin 4 → S) (j : Fin 4) :
    f (mulc x y j) = mulc (fun i => f (x i)) (fun i => f (y i)) j := by
  simp [mulc, map_sum, map_mul, ringhom_k]

def comul_inclR (b : A) : Bialgebra.comulAlgHom Kb KA ((1 : Kb) ⊗ₜ[k] b) =
    Algebra.TensorProduct.mapRingHom (algebraMap k Kb)
        (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (A := Kb)))
        (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (A := Kb)))
        (by simp [← IsScalarTower.algebraMap_eq])
        (by simp [← IsScalarTower.algebraMap_eq]) (Bialgebra.comulAlgHom k A b) := by
  have h := RingHom.congr_fun (Bialgebra.comul_includeRight (R := k) (A := Kb) (B := A)) b
  exact h

def comul_xT (j : Fin 4) : Bialgebra.comulAlgHom Kb KA (xT j) =
    mulc (fun a => xT a ⊗ₜ[Kb] (1 : KA)) (fun b => (1 : KA) ⊗ₜ[Kb] xT b) j := by
  rw [xT, comul_inclR, show Bialgebra.comulAlgHom k A (xA j) = comulA (xA j) from rfl, comulA_x,
    map_mulc_rh]
  congr 1
  · funext i; simp [xL, xT, Algebra.TensorProduct.one_def]
  · funext i; simp [xR, xT, Algebra.TensorProduct.one_def]

def counit_xT (j : Fin 4) : Bialgebra.counitAlgHom Kb KA (xT j) = algebraMap k Kb (e0 j) := by
  have h := AlgHom.congr_fun (Bialgebra.counitAlgHom_comp_includeRight (R := k) (A := Kb) (B := A)) (xA j)
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, includeRight_apply] at h
  rw [xT, h]
  simp [Algebra.ofId_apply, show Bialgebra.counitAlgHom k A (xA j) = counitA (xA j) from rfl]

def gl_U (l : Fin 4) : IsGroupLikeElem Kb (U l) where
  counit_eq_one := by
    rw [← Bialgebra.counitAlgHom_apply, U, ev_map]
    simp only [counit_xT]
    simp [ev, e0, Fin.sum_univ_four]
  comul_eq_tmul_self := by
    rw [← Bialgebra.comulAlgHom_apply, U, ev_map]
    simp only [comul_xT]
    rw [ev_mulc]
    have e1 := ev_map (includeLeft (S := Kb) (R := Kb) (A := KA) (B := KA)) xT l
    have e2 := ev_map (includeRight (R := Kb) (A := KA) (B := KA)) xT l
    simp only [includeLeft_apply, includeRight_apply] at e1 e2
    rw [← e1, ← e2, tmul_mul_tmul, mul_one, one_mul]

def gl_aT : IsGroupLikeElem Kb aT where
  counit_eq_one := by
    have h := AlgHom.congr_fun (Bialgebra.counitAlgHom_comp_includeRight (R := k) (A := Kb) (B := A)) aA
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, includeRight_apply] at h
    rw [← Bialgebra.counitAlgHom_apply, aT, h]
    simp [Algebra.ofId_apply, show Bialgebra.counitAlgHom k A aA = counitA aA from rfl]
  comul_eq_tmul_self := by
    rw [← Bialgebra.comulAlgHom_apply, aT, comul_inclR,
      show Bialgebra.comulAlgHom k A aA = comulA aA from rfl, comulA_a, mapRingHom_tmul]
    rfl

def gl_zpow (u : KAˣ) (hu : IsGroupLikeElem Kb (u : KA)) (n : ℤ) :
    IsGroupLikeElem Kb ((u ^ n : KAˣ) : KA) := by
  cases n with
  | ofNat m => simpa [Units.val_pow_eq_pow_val] using hu.pow (n := m)
  | negSucc m =>
    rw [zpow_negSucc]
    apply IsGroupLikeElem.unitsInv
    simpa [Units.val_pow_eq_pow_val] using hu.pow (n := m + 1)

def gl_gen (l : Fin 4) : IsGroupLikeElem Kb ((gen l : KAˣ) : KA) := by
  fin_cases l
  · exact gl_U 1
  · exact gl_U 2
  · exact gl_U 3
  · exact gl_aT

def gl_chi (g : Multiplicative G) : IsGroupLikeElem Kb ((chi g : KAˣ) : KA) := by
  simp only [chi, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_prod]
  exact (groupLikeSubmonoid Kb KA).prod_mem (fun l _ => gl_zpow _ (gl_gen l) _)

def eqv : KG ≃ₐ[Kb] KA := AlgEquiv.ofAlgHom Psi Phi Psi_Phi Phi_Psi

def beqv : KG ≃ₐc[Kb] KA := BialgEquiv.ofAlgEquiv eqv
  (AddMonoidAlgebra.algHom_ext (fun g => by
      simp only [AlgHom.comp_apply]
      rw [show (eqv : KG →ₐ[Kb] KA) (AddMonoidAlgebra.single g 1) = Psi (AddMonoidAlgebra.single g 1)
        from rfl, Psi_single, Bialgebra.counitAlgHom_apply, (gl_chi _).counit_eq_one]
      simp) (Subsingleton.elim _ _))
  (AddMonoidAlgebra.algHom_ext (fun g => by
      simp only [AlgHom.comp_apply]
      rw [show (eqv : KG →ₐ[Kb] KA) (AddMonoidAlgebra.single g 1) = Psi (AddMonoidAlgebra.single g 1)
        from rfl, Psi_single]
      simp only [Bialgebra.comulAlgHom_apply]
      rw [(gl_chi _).comul_eq_tmul_self, (AddMonoidAlgebra.isGroupLikeElem_single_one (R := Kb) (A := Kb) g).comul_eq_tmul_self,
        Algebra.TensorProduct.map_tmul]
      rw [show (eqv : KG →ₐ[Kb] KA) (AddMonoidAlgebra.single g 1) = Psi (AddMonoidAlgebra.single g 1)
        from rfl, Psi_single]) (Subsingleton.elim _ _))

end gl

section points
open WithConv

variable {T : Type*} [CommRing T] [Algebra k T]

def conv_x (f g : WithConv (A →ₐ[k] T)) (j : Fin 4) :
    (f * g) (xA j) = mulc (fun i => f (xA i)) (fun i => g (xA i)) j := by
  rw [AlgHom.convMul_apply, show Coalgebra.comul (R := k) (xA j) = comulA (xA j) from rfl, comulA_x,
    map_mulc]
  congr 1 <;> funext i <;> simp [xL, xR]

def conv_a (f g : WithConv (A →ₐ[k] T)) : (f * g) aA = f aA * g aA := by
  rw [AlgHom.convMul_apply, show Coalgebra.comul (R := k) aA = comulA aA from rfl, comulA_a]
  simp

def conv_one_x (j : Fin 4) : (1 : WithConv (A →ₐ[k] T)) (xA j) = algebraMap k T (e0 j) := by
  rw [AlgHom.convOne_apply, show Coalgebra.counit (R := k) (xA j) = counitA (xA j) from rfl,
    counitA_x]

def conv_one_a : (1 : WithConv (A →ₐ[k] T)) aA = 1 := by
  rw [AlgHom.convOne_apply, show Coalgebra.counit (R := k) aA = counitA aA from rfl, counitA_a,
    map_one]

def conv_ext {f g : WithConv (A →ₐ[k] T)} (hx : ∀ j, f (xA j) = g (xA j)) (ha : f aA = g aA)
    (hb : f bA = g bA) : f = g := by
  have : f.ofConv = g.ofConv := A_hom_ext hx ha hb
  cases f; cases g; simp_all

def conv_b (f g : WithConv (A →ₐ[k] T)) : (f * g) bA = f bA * g bA := by
  rw [AlgHom.convMul_apply, show Coalgebra.comul (R := k) bA = comulA bA from rfl, comulA_b]
  simp

def conv_one_b : (1 : WithConv (A →ₐ[k] T)) bA = 1 := by
  rw [AlgHom.convOne_apply, show Coalgebra.counit (R := k) bA = counitA bA from rfl, counitA_b,
    map_one]

end points

section pts2
open WithConv

def sgn (t : ZMod 2) : k := if t = 0 then 1 else -1
def sgn_add (t u : ZMod 2) : sgn (t + u) = sgn t * sgn u := by revert t u; decide
def sgn_sq (t : ZMod 2) : sgn t * sgn t = 1 := by revert t; decide
def sgn_inj (t u : ZMod 2) (h : sgn t = sgn u) : t = u := by revert t u; decide

def vec (c : k) : Fin 4 → k := fun j => if j = 0 then c else 0

def Mat_vec (c : k) : Mat (vec c) = c • (1 : Matrix (Fin 4) (Fin 4) k) := by
  ext u v
  rw [Mat_apply]
  simp [vec, Fin.sum_univ_four, Matrix.one_apply]

def mulc_vec (c d : k) : mulc (vec c) (vec d) = vec (c * d) := by
  apply Mat_inj
  rw [Mat_mulc, Mat_vec, Mat_vec, Mat_vec, smul_mul_smul, mul_one]

def det_vec (c : k) (hc : c * c = 1) (a : k) (ha : a * a = 1) : (Mat (vec c)).det = a ^ 2 := by
  rw [Mat_vec, Matrix.det_smul, Matrix.det_one]
  simp only [Fintype.card_fin, mul_one]
  calc c ^ 4 = (c * c) * (c * c) := by ring
    _ = a ^ 2 := by rw [hc, show a ^ 2 = a * a by ring, ha]; ring

def pt (v : Fin 2 → Multiplicative (ZMod 2)) : A →ₐ[k] k :=
  liftA (vec (sgn (Multiplicative.toAdd (v 0)))) (sgn (Multiplicative.toAdd (v 1)))
    (sgn (Multiplicative.toAdd (v 1))) (det_vec _ (sgn_sq _) _ (sgn_sq _)) (sgn_sq _)

def phi2 : (Fin 2 → Multiplicative (ZMod 2)) →* WithConv (A →ₐ[k] k) where
  toFun v := toConv (pt v)
  map_one' := by
    apply conv_ext
    · intro j
      rw [conv_one_x]
      show pt 1 (xA j) = _
      simp only [pt, liftA_x]
      simp [vec, e0, sgn]
    · rw [conv_one_a]; show pt 1 aA = _; simp [pt, sgn]
    · rw [conv_one_b]; show pt 1 bA = _; simp [pt, sgn]
  map_mul' v w := by
    apply conv_ext
    · intro j
      rw [conv_x]
      show pt (v * w) (xA j) = mulc (fun i => pt v (xA i)) (fun i => pt w (xA i)) j
      simp only [pt, liftA_x]
      rw [mulc_vec]
      simp [sgn_add]
    · rw [conv_a]; show pt (v * w) aA = pt v aA * pt w aA; simp [pt, sgn_add]
    · rw [conv_b]; show pt (v * w) bA = pt v bA * pt w bA; simp [pt, sgn_add]

def phi2_inj : Function.Injective phi2 := by
  intro v w h
  have h' : pt v = pt w := congrArg ofConv h
  have h0 := congrArg (fun f => f (xA 0)) h'
  have h1 := congrArg (fun f => f aA) h'
  simp only [pt, liftA_x, liftA_a] at h0 h1
  simp only [vec, if_true] at h0
  funext i
  fin_cases i
  · exact congrArg Multiplicative.ofAdd (sgn_inj _ _ h0)
  · exact congrArg Multiplicative.ofAdd (sgn_inj _ _ h1)

def v2 : Fin 4 → k := ![0, 0, 1, 0]

def detC : C.det = 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, C, Matrix.submatrix]
  decide

def Mat_v2 : Mat v2 = C ^ 2 := by
  simp [Mat, v2, Fin.sum_univ_four]

def det_v2 : (Mat v2).det = 2 ^ 2 := by
  rw [Mat_v2, Matrix.det_pow, detC]

def two_two : (2 : k) * 2 = 1 := by decide

def p2 : A →ₐ[k] k := liftA v2 2 2 det_v2 two_two

def mulc_v2 : mulc v2 v2 1 = 2 := by unfold mulc v2 cc; decide +kernel

def split_sq (q : WithConv (AddMonoidAlgebra k (Fin 4 → ℤ) →ₐ[k] k)) : q * q = 1 := by
  apply WithConv.ofConv_injective
  apply AddMonoidAlgebra.algHom_ext _ (Subsingleton.elim _ _)
  intro g
  have hu : q (AddMonoidAlgebra.single g 1) * q (AddMonoidAlgebra.single (-g) 1) = 1 := by
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul,
      ← AddMonoidAlgebra.one_def, map_one]
  have hne : q (AddMonoidAlgebra.single g 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hu; exact zero_ne_one hu
  have key : ∀ c : k, c ≠ 0 → c * c = 1 := by decide
  change (q * q) (AddMonoidAlgebra.single g 1) =
    (1 : WithConv (AddMonoidAlgebra k (Fin 4 → ℤ) →ₐ[k] k)) (AddMonoidAlgebra.single g 1)
  rw [AlgHom.convMul_apply, AlgHom.convOne_apply]
  simp [key _ hne]

def not_split : IsEmpty (A ≃ₐc[k] AddMonoidAlgebra k (Fin 4 → ℤ)) := by
  refine ⟨fun e => ?_⟩
  let p : WithConv (A →ₐ[k] k) := WithConv.toConv p2
  have h := AlgHom.convMul_comp_bialgHom_distrib p p (e.symm : AddMonoidAlgebra k (Fin 4 → ℤ) →ₐc[k] A)
  rw [split_sq] at h
  have h2 := congrArg (fun f => f (e (xA 1))) h
  simp only [AlgHom.comp_apply] at h2
  have he : ((e.symm : AddMonoidAlgebra k (Fin 4 → ℤ) →ₐc[k] A) : AddMonoidAlgebra k (Fin 4 → ℤ) →ₐ[k] A)
      (e (xA 1)) = xA 1 := e.symm_apply_apply _
  rw [he] at h2
  have L : (p * p).ofConv (xA 1) = 2 := by
    show (p * p) (xA 1) = 2
    rw [conv_x]
    show mulc (fun i => p2 (xA i)) (fun i => p2 (xA i)) 1 = 2
    simp only [p2, liftA_x]; exact mulc_v2
  have R : (1 : WithConv (AddMonoidAlgebra k (Fin 4 → ℤ) →ₐ[k] k)).ofConv (e (xA 1)) = 0 := by
    show (1 : WithConv (AddMonoidAlgebra k (Fin 4 → ℤ) →ₐ[k] k)) (e (xA 1)) = 0
    rw [AlgHom.convOne_apply, CoalgHomClass.counit_comp_apply,
      show Coalgebra.counit (R := k) (xA 1) = counitA (xA 1) from rfl, counitA_x]
    simp [e0]
  rw [L, R] at h2
  exact absurd h2 (by decide)

end pts2

section kpts
open WithConv

def r81 : r ^ 81 = r := r81_gen three_Kb r hr

def ri_frob (i : Fin 4) : ri (i - 1) ^ 3 = ri i := by
  fin_cases i
  · show (r ^ 27) ^ 3 = r ^ 1
    rw [← pow_mul, pow_one]; exact r81
  · show (r ^ 1) ^ 3 = r ^ 3
    rw [← pow_mul]
  · show (r ^ 3) ^ 3 = r ^ 9
    rw [← pow_mul]
  · show (r ^ 9) ^ 3 = r ^ 27
    rw [← pow_mul]

def frobK : Kb →ₐ[k] Kb :=
  { frobenius Kb 3 with
    commutes' := fun c => ringhom_k (frobenius Kb 3) c }

def frobK_apply (x : Kb) : frobK x = x ^ 3 := by
  rw [show frobK x = frobenius Kb 3 x from rfl, frobenius_def]

def one_ne_neg : (1 : Kb) ≠ -1 := by
  intro h
  have : (1 : Kb) = 0 := by linear_combination three_Kb - h
  exact one_ne_zero this

def exists_zeta : ∃ z : Kb, z ^ 2 = -1 := IsAlgClosed.exists_pow_nat_eq (-1) (by norm_num)

def zeta : Kb := exists_zeta.choose
def hz : zeta ^ 2 = -1 := exists_zeta.choose_spec
def z4 : zeta ^ 4 = 1 := by
  rw [show zeta ^ 4 = (zeta ^ 2) ^ 2 by ring, hz]; ring
def zeta_ne : zeta ≠ 0 := by
  intro h; have := hz; rw [h] at this
  exact one_ne_neg (by linear_combination 2 * this)

def zpow_mod (n : ℕ) : zeta ^ n = zeta ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, z4, one_pow, one_mul]

def zp (t : ZMod 4) : Kb := zeta ^ t.val

def zp_add (s t : ZMod 4) : zp (s + t) = zp s * zp t := by
  rw [zp, ZMod.val_add, ← zpow_mod, pow_add]; rfl

def zp_zero : zp 0 = 1 := by simp [zp]

def zp_ne (t : ZMod 4) : zp t ≠ 0 := pow_ne_zero _ zeta_ne

def zp_cube (t : ZMod 4) : zp t ^ 3 = zp (3 * t) := by
  rw [show 3 * t = t + t + t by ring, zp_add, zp_add]; ring

def zp_eq_one (t : ZMod 4) (h : zp t = 1) : t = 0 := by
  fin_cases t
  · rfl
  · exfalso; change zeta ^ 1 = 1 at h
    rw [pow_one] at h
    have := hz; rw [h] at this; exact one_ne_neg (by linear_combination this)
  · exfalso; change zeta ^ 2 = 1 at h
    rw [hz] at h; exact one_ne_neg (by linear_combination -h)
  · exfalso; change zeta ^ 3 = 1 at h
    have h2 : zeta = -1 := by linear_combination -h + zeta * hz
    have := hz; rw [h2] at this; exact one_ne_neg (by linear_combination this)

def zp_inj (s t : ZMod 4) (h : zp s = zp t) : s = t := by
  have h1 : zp (s - t) * zp t = 1 * zp t := by rw [← zp_add, sub_add_cancel, h, one_mul]
  have h2 := zp_eq_one _ (mul_right_cancel₀ (zp_ne t) h1)
  exact sub_eq_zero.mp h2

def mu4 (x : Kb) (h : x ^ 4 = 1) : ∃ t, x = zp t := by
  have hp : (x - 1) * (x + 1) * (x - zeta) * (x + zeta) = 0 := by
    linear_combination h + (1 - x ^ 2) * hz
  rcases mul_eq_zero.mp hp with h3 | h3
  · rcases mul_eq_zero.mp h3 with h4 | h4
    · rcases mul_eq_zero.mp h4 with h5 | h5
      · exact ⟨0, by rw [zp_zero]; linear_combination h5⟩
      · refine ⟨2, ?_⟩; change x = zeta ^ 2; rw [hz]; linear_combination h5
    · exact ⟨1, by change x = zeta ^ 1; rw [pow_one]; linear_combination h4⟩
  · refine ⟨3, ?_⟩; change x = zeta ^ 3; linear_combination h3 - zeta * hz

abbrev V4 := Fin 4 → ZMod 4

abbrev PA := WithConv (A →ₐ[k] Kb)

def Uc (f : PA) (i : Fin 4) : Kb := ev (fun j => f.ofConv (xA j)) i
def av (f : PA) : Kb := f.ofConv aA

def Uc_mul (f g : PA) (i : Fin 4) : Uc (f * g) i = Uc f i * Uc g i := by
  unfold Uc
  rw [show (fun j => (f * g).ofConv (xA j)) =
      mulc (fun j => f.ofConv (xA j)) (fun j => g.ofConv (xA j)) from funext (conv_x f g)]
  exact ev_mulc _ _ i

def av_mul (f g : PA) : av (f * g) = av f * av g := conv_a f g

def Uc_one (i : Fin 4) : Uc 1 i = 1 := by
  unfold Uc
  rw [show (fun j => (1 : PA).ofConv (xA j)) = fun j => algebraMap k Kb (e0 j) from
    funext conv_one_x]
  simp [ev, e0, Fin.sum_univ_four]

def av_one : av 1 = 1 := conv_one_a

def prod_Uc (f : PA) : ∏ i, Uc f i = av f ^ 2 := by
  rw [av, ← det_A_map f.ofConv, det_Mat_ev]; rfl

def av_inv (f : PA) : f.ofConv bA = (av f)⁻¹ := by
  have hf : f.ofConv aA * f.ofConv bA = 1 := by rw [← map_mul, aA_bA, map_one]
  exact eq_inv_of_mul_eq_one_right hf

def pt_ext {f g : PA} (hU : ∀ i, Uc f i = Uc g i) (ha : av f = av g) : f = g := by
  apply conv_ext
  · intro j
    calc f.ofConv (xA j) = ∑ l, algebraMap Kb Kb (W j l) * Uc f l :=
          (W_sum (S := Kb) (fun j => f.ofConv (xA j)) j).symm
      _ = ∑ l, algebraMap Kb Kb (W j l) * Uc g l := by simp only [hU]
      _ = g.ofConv (xA j) := W_sum (S := Kb) (fun j => g.ofConv (xA j)) j
  · exact ha
  · show f.ofConv bA = g.ofConv bA
    rw [av_inv, av_inv, ha]

def mkPt (u : Fin 4 → Kb) (a : Kb) (h : ∏ i, u i = a ^ 2) (ha : a ≠ 0) : PA :=
  toConv (liftA (fun j => ∑ l, algebraMap Kb Kb (W j l) * u l) a a⁻¹
    (by rw [det_Mat_ev]; simp only [W_ev]; exact h) (mul_inv_cancel₀ ha))

def Uc_mkPt (u : Fin 4 → Kb) (a : Kb) (h : ∏ i, u i = a ^ 2) (ha : a ≠ 0) (i : Fin 4) :
    Uc (mkPt u a h ha) i = u i := by
  unfold Uc mkPt
  simp only [ofConv_toConv, liftA_x]
  exact W_ev u i

def av_mkPt (u : Fin 4 → Kb) (a : Kb) (h : ∏ i, u i = a ^ 2) (ha : a ≠ 0) :
    av (mkPt u a h ha) = a := by
  unfold av mkPt; simp only [ofConv_toConv, liftA_a]

def ua (v : V4) : Fin 4 → ZMod 4 := ![2 * v 3 - v 0 - v 1 - v 2, v 0, v 1, v 2]

def ua_sum (v : V4) : ∑ i, ua v i = 2 * v 3 := by
  simp [ua, Fin.sum_univ_four]; ring

def ua_add (v w : V4) (i : Fin 4) : ua (v + w) i = ua v i + ua w i := by
  fin_cases i <;> simp [ua] <;> ring

def uv (v : V4) (i : Fin 4) : Kb := zp (ua v i)

def prod_zp (t : Fin 4 → ZMod 4) : ∏ i, zp (t i) = zp (∑ i, t i) := by
  simp only [Fin.prod_univ_four, Fin.sum_univ_four, zp_add]

def uv_prod (v : V4) : ∏ i, uv v i = zp (v 3) ^ 2 := by
  unfold uv; rw [prod_zp, ua_sum, sq, ← zp_add, two_mul]

def psi (v : V4) : PA := mkPt (uv v) (zp (v 3)) (uv_prod v) (zp_ne _)

def Uc_psi (v : V4) (i : Fin 4) : Uc (psi v) i = zp (ua v i) := Uc_mkPt _ _ _ _ i
def av_psi (v : V4) : av (psi v) = zp (v 3) := av_mkPt _ _ _ _

def psi_add (v w : V4) : psi (v + w) = psi v * psi w := by
  apply pt_ext
  · intro i; rw [Uc_mul, Uc_psi, Uc_psi, Uc_psi, ua_add, zp_add]
  · rw [av_mul, av_psi, av_psi, av_psi, Pi.add_apply, zp_add]

def psi_zero : psi 0 = 1 := by
  apply pt_ext
  · intro i; rw [Uc_psi, Uc_one]
    have : ua 0 i = 0 := by fin_cases i <;> simp [ua]
    rw [this, zp_zero]
  · rw [av_psi, av_one]; simp [zp_zero]

def psi_inj (v w : V4) (h : psi v = psi w) : v = w := by
  have h1 := fun i => congrArg (fun f => Uc f i) h
  have h2 := congrArg av h
  simp only [Uc_psi] at h1
  rw [av_psi, av_psi] at h2
  funext i
  fin_cases i
  · exact zp_inj _ _ (h1 1)
  · exact zp_inj _ _ (h1 2)
  · exact zp_inj _ _ (h1 3)
  · exact zp_inj _ _ h2

def psi_surj (f : PA) (h : f * f * f * f = 1) : ∃ v, psi v = f := by
  have hU : ∀ i, ∃ t, Uc f i = zp t := fun i => mu4 _ (by
    have := congrArg (fun g => Uc g i) h
    simp only [Uc_mul, Uc_one] at this
    rw [← this]; ring)
  have hA : ∃ t, av f = zp t := mu4 _ (by
    have := congrArg av h
    simp only [av_mul, av_one] at this
    rw [← this]; ring)
  choose t ht using hU
  obtain ⟨s, hs⟩ := hA
  refine ⟨![t 1, t 2, t 3, s], ?_⟩
  have hp1 := uv_prod ![t 1, t 2, t 3, s]
  have hp2 := prod_Uc f
  rw [Fin.prod_univ_four] at hp1 hp2
  have e1 : uv ![t 1, t 2, t 3, s] 1 = Uc f 1 := by rw [ht 1]; rfl
  have e2 : uv ![t 1, t 2, t 3, s] 2 = Uc f 2 := by rw [ht 2]; rfl
  have e3 : uv ![t 1, t 2, t 3, s] 3 = Uc f 3 := by rw [ht 3]; rfl
  have es : zp (![t 1, t 2, t 3, s] 3) = av f := by rw [hs]; rfl
  rw [e1, e2, e3, es] at hp1
  have hne : Uc f 1 * Uc f 2 * Uc f 3 ≠ 0 := by
    rw [ht 1, ht 2, ht 3]
    exact mul_ne_zero (mul_ne_zero (zp_ne _) (zp_ne _)) (zp_ne _)
  have e0' : uv ![t 1, t 2, t 3, s] 0 = Uc f 0 := by
    apply mul_right_cancel₀ hne
    linear_combination hp1 - hp2
  apply pt_ext
  · intro i
    rw [Uc_psi]
    fin_cases i
    · exact e0'
    · exact e1
    · exact e2
    · exact e3
  · rw [av_psi]; exact es

def sig (f : PA) : PA := toConv (frobK.comp f.ofConv)

def Uc_sig (f : PA) (i : Fin 4) : Uc (sig f) i = Uc f (i - 1) ^ 3 := by
  unfold Uc ev sig
  simp only [ofConv_toConv, AlgHom.comp_apply, frobK_apply, Algebra.algebraMap_self,
    RingHom.id_apply]
  rw [sum_pow_char]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_pow, ← pow_mul, mul_comm j.val 3, pow_mul, ri_frob]

def av_sig (f : PA) : av (sig f) = av f ^ 3 := by
  unfold av sig; simp only [ofConv_toConv, AlgHom.comp_apply, frobK_apply]

def Ph (v : V4) : V4 := ![v 0 + v 1 + v 2 - 2 * v 3, -v 0, -v 1, -v 3]

def ua_Ph (v : V4) (i : Fin 4) : ua (Ph v) i = 3 * ua v (i - 1) := by
  have h4 : (4 : ZMod 4) = 0 := rfl
  fin_cases i
  · show ua (Ph v) 0 = 3 * ua v 3
    simp [ua, Ph]; linear_combination (-v 2) * h4
  · show ua (Ph v) 1 = 3 * ua v 0
    simp [ua, Ph]; linear_combination (v 0 + v 1 + v 2 - 2 * v 3) * h4
  · show ua (Ph v) 2 = 3 * ua v 1
    simp [ua, Ph]; linear_combination (-v 0) * h4
  · show ua (Ph v) 3 = 3 * ua v 2
    simp [ua, Ph]; linear_combination (-v 1) * h4

def V4_eta (v : V4) : v = ![v 0, v 1, v 2, v 3] := by
  funext i; fin_cases i <;> rfl

def psi_Ph (v : V4) : psi (Ph v) = sig (psi v) := by
  apply pt_ext
  · intro i
    rw [Uc_sig, Uc_psi, Uc_psi, zp_cube, ua_Ph]
  · rw [av_sig, av_psi, av_psi, zp_cube]
    congr 1
    show -v 3 = 3 * v 3
    generalize v 3 = c; revert c; decide

end kpts

section bc
open WithConv

def chiS (d : ℕ) (i0 : Fin d) : Multiplicative (Fin d → ℤ) →* Kb :=
  (Units.coeHom Kb).comp ((zpowersHom Kbˣ (-1)).comp
    (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin d => ℤ) i0)))

def chiS_apply (d : ℕ) (i0 : Fin d) (g : Fin d → ℤ) :
    chiS d i0 (Multiplicative.ofAdd g) = (((-1 : Kbˣ) ^ g i0 : Kbˣ) : Kb) := rfl

def chiS_sq (d : ℕ) (i0 : Fin d) (g : Fin d → ℤ) :
    chiS d i0 (Multiplicative.ofAdd g) * chiS d i0 (Multiplicative.ofAdd g) = 1 := by
  rw [chiS_apply, ← Units.val_mul, ← zpow_add, show g i0 + g i0 = 2 * g i0 by ring, zpow_mul]
  simp

def chiS_single (d : ℕ) (i0 : Fin d) :
    chiS d i0 (Multiplicative.ofAdd (Pi.single i0 1)) = -1 := by
  rw [chiS_apply]; simp

def G0 (d : ℕ) (i0 : Fin d) : AddMonoidAlgebra Kb (Fin d → ℤ) →ₐ[Kb] Kb :=
  AddMonoidAlgebra.lift Kb Kb (Fin d → ℤ) (chiS d i0)

def G0_single (d : ℕ) (i0 : Fin d) (g : Fin d → ℤ) :
    G0 d i0 (AddMonoidAlgebra.single g 1) = chiS d i0 (Multiplicative.ofAdd g) := by
  rw [G0, AddMonoidAlgebra.lift_single, one_smul]

def G0_sq (d : ℕ) (i0 : Fin d) : toConv (G0 d i0) * toConv (G0 d i0) = 1 := by
  apply WithConv.ofConv_injective
  apply AddMonoidAlgebra.algHom_ext _ (Subsingleton.elim _ _)
  intro g
  change (toConv (G0 d i0) * toConv (G0 d i0)) (AddMonoidAlgebra.single g 1) =
    (1 : WithConv (AddMonoidAlgebra Kb (Fin d → ℤ) →ₐ[Kb] Kb)) (AddMonoidAlgebra.single g 1)
  rw [AlgHom.convMul_apply, AlgHom.convOne_apply]
  simp [G0_single, chiS_sq]

def one_comp_coalg {B C : Type*} [CommRing B] [CommRing C] [Bialgebra k B] [Bialgebra k C]
    (h : B →ₐc[k] C) :
    (ofConv (1 : WithConv (C →ₐ[k] Kb))).comp (h : B →ₐ[k] C) = ofConv (1 : WithConv (B →ₐ[k] Kb)) := by
  apply AlgHom.ext; intro x
  change (1 : WithConv (C →ₐ[k] Kb)) (h x) = (1 : WithConv (B →ₐ[k] Kb)) x
  rw [AlgHom.convOne_apply, AlgHom.convOne_apply, CoalgHomClass.counit_comp_apply]

def one_comp_coalgKb {B C : Type*} [CommRing B] [CommRing C] [Bialgebra Kb B] [Bialgebra Kb C]
    (h : B →ₐc[Kb] C) :
    (ofConv (1 : WithConv (C →ₐ[Kb] Kb))).comp (h : B →ₐ[Kb] C) =
      ofConv (1 : WithConv (B →ₐ[Kb] Kb)) := by
  apply AlgHom.ext; intro x
  change (1 : WithConv (C →ₐ[Kb] Kb)) (h x) = (1 : WithConv (B →ₐ[Kb] Kb)) x
  rw [AlgHom.convOne_apply, AlgHom.convOne_apply, CoalgHomClass.counit_comp_apply]

def comul_inclR_gen (B : Type) [CommRing B] [HopfAlgebra k B] (b : B) :
    Bialgebra.comulAlgHom Kb (Kb ⊗[k] B) ((1 : Kb) ⊗ₜ[k] b) =
    Algebra.TensorProduct.mapRingHom (algebraMap k Kb)
        (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (A := Kb)))
        (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (A := Kb)))
        (by simp [← IsScalarTower.algebraMap_eq])
        (by simp [← IsScalarTower.algebraMap_eq]) (Bialgebra.comulAlgHom k B b) :=
  RingHom.congr_fun (Bialgebra.comul_includeRight (R := k) (A := Kb) (B := B)) b

def exists_pt2 (B : Type) [CommRing B] [HopfAlgebra k B] (d : ℕ) (hd : 0 < d)
    (iso : Kb ⊗[k] B ≃ₐc[Kb] AddMonoidAlgebra Kb (Fin d → ℤ)) :
    ∃ p : WithConv (B →ₐ[k] Kb), p * p = 1 ∧ p ≠ 1 := by
  let i0 : Fin d := ⟨0, hd⟩
  let G : Kb ⊗[k] B →ₐ[Kb] Kb :=
    (G0 d i0).comp (iso : Kb ⊗[k] B →ₐ[Kb] AddMonoidAlgebra Kb (Fin d → ℤ))
  have hGG : toConv G * toConv G = (1 : WithConv (Kb ⊗[k] B →ₐ[Kb] Kb)) := by
    have h := AlgHom.convMul_comp_bialgHom_distrib (toConv (G0 d i0)) (toConv (G0 d i0))
      (iso : Kb ⊗[k] B →ₐc[Kb] AddMonoidAlgebra Kb (Fin d → ℤ))
    rw [G0_sq, one_comp_coalgKb] at h
    apply WithConv.ofConv_injective
    exact h.symm
  let p : WithConv (B →ₐ[k] Kb) :=
    toConv ((G.restrictScalars k).comp Algebra.TensorProduct.includeRight)
  have key : ∀ t : B ⊗[k] B,
      Algebra.TensorProduct.lift G G (fun _ _ => Commute.all _ _)
        (Algebra.TensorProduct.mapRingHom (algebraMap k Kb)
          (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (A := Kb)))
          (RingHomClass.toRingHom (Algebra.TensorProduct.includeRight (A := Kb)))
          (by simp [← IsScalarTower.algebraMap_eq])
          (by simp [← IsScalarTower.algebraMap_eq]) t) =
      Algebra.TensorProduct.lift p.ofConv p.ofConv (fun _ _ => Commute.all _ _) t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b =>
      rw [Algebra.TensorProduct.mapRingHom_tmul, Algebra.TensorProduct.lift_tmul,
        Algebra.TensorProduct.lift_tmul]
      rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  refine ⟨p, ?_, ?_⟩
  · apply WithConv.ofConv_injective
    apply AlgHom.ext; intro x
    have h1 := congrArg (fun F : WithConv (Kb ⊗[k] B →ₐ[Kb] Kb) => F ((1 : Kb) ⊗ₜ[k] x)) hGG
    rw [AlgHom.convMul_apply, AlgHom.convOne_apply, ← Bialgebra.comulAlgHom_apply,
      comul_inclR_gen, key] at h1
    change (p * p) x = (1 : WithConv (B →ₐ[k] Kb)) x
    rw [AlgHom.convMul_apply, AlgHom.convOne_apply, ← Bialgebra.comulAlgHom_apply, h1]
    rw [TensorProduct.counit_tmul]
    simp [Algebra.algebraMap_eq_smul_one]
  · intro hp
    have hb : ∀ b : B, G ((1 : Kb) ⊗ₜ[k] b) = algebraMap k Kb (Coalgebra.counit b) := by
      intro b
      have := congrArg (fun F : WithConv (B →ₐ[k] Kb) => F b) hp
      rw [AlgHom.convOne_apply] at this
      exact this
    have hall : ∀ z : Kb ⊗[k] B, G z = Coalgebra.counit (R := Kb) z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul c b =>
        rw [show c ⊗ₜ[k] b = c • ((1 : Kb) ⊗ₜ[k] b) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          map_smul, hb, map_smul, TensorProduct.counit_tmul]
        simp [Algebra.algebraMap_eq_smul_one, mul_comm]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    let y := iso.symm (AddMonoidAlgebra.single (Pi.single i0 1) 1)
    have hy1 : G y = -1 := by
      show G0 d i0 (iso (iso.symm _)) = -1
      rw [BialgEquiv.apply_symm_apply, G0_single, chiS_single]
    have hy2 : Coalgebra.counit (R := Kb) y = 1 := by
      show Coalgebra.counit (R := Kb) (iso.symm _) = 1
      rw [CoalgHomClass.counit_comp_apply, AddMonoidAlgebra.counit_single]
      rfl
    rw [hall, hy2] at hy1
    exact one_ne_neg hy1

end bc

section fin
open WithConv

def bb (i : Fin 4) : V4 := fun j => if i = j then 1 else 0

def Mf (m0 m1 m2 m3 : V4) (v : V4) : V4 := v 0 • m0 + v 1 • m1 + v 2 • m2 + v 3 • m3

def add_lin (M : V4 → V4) (hM : ∀ a b, M (a + b) = M a + M b) (u : V4) :
    M u = Mf (M (bb 0)) (M (bb 1)) (M (bb 2)) (M (bb 3)) u := by
  have := LinearMap.pi_apply_eq_sum_univ ((AddMonoidHom.mk' M hM).toZModLinearMap 4) u
  rw [Fin.sum_univ_four] at this
  exact this

def mm1 (m0 : V4) : V4 := m0 - Ph m0
def mm2 (m0 : V4) : V4 := m0 - Ph (mm1 m0)
def mm3 (m0 : V4) (n0 n3 : ZMod 4) : V4 := ![n0, n0 - 2 * m0 1, n0 - 2 * m0 1 - 2 * m0 2, n3]

def hyp6 (m0 : V4) (n0 n3 : ZMod 4) : Prop :=
  m0 = Ph (mm2 m0) ∧ 2 * m0 3 = 0 ∧
  -2 * m0 0 - n0 = n0 + (n0 - 2 * m0 1) + (n0 - 2 * m0 1 - 2 * m0 2) - 2 * n3 ∧
  Mf m0 (mm1 m0) (mm2 m0) (mm3 m0 n0 n3) m0 = m0 ∧
  Mf m0 (mm1 m0) (mm2 m0) (mm3 m0 n0 n3) (mm3 m0 n0 n3) = mm3 m0 n0 n3

def concl6 (m0 : V4) (n0 n3 : ZMod 4) : Prop :=
  (m0 = 0 ∧ n0 = 0 ∧ n3 = 0) ∨ (m0 = ![1, 0, 0, 0] ∧ n0 = 0 ∧ n3 = 1)

instance (m0 : V4) (n0 n3 : ZMod 4) : Decidable (hyp6 m0 n0 n3) := by
  unfold hyp6; infer_instance
instance (m0 : V4) (n0 n3 : ZMod 4) : Decidable (concl6 m0 n0 n3) := by
  unfold concl6; infer_instance

def chk6 (a0 a1 a2 a3 n0 n3 : ZMod 4) : Bool :=
  !(decide (hyp6 ![a0, a1, a2, a3] n0 n3)) || decide (concl6 ![a0, a1, a2, a3] n0 n3)

def chk6_all : ∀ a0 a1 a2 a3 n0 n3 : ZMod 4, chk6 a0 a1 a2 a3 n0 n3 = true := by
  intro a0 a1
  fin_cases a0 <;> fin_cases a1 <;> decide +kernel

def fin6 (m0 : V4) (n0 n3 : ZMod 4) (h : hyp6 m0 n0 n3) : concl6 m0 n0 n3 := by
  have := chk6_all (m0 0) (m0 1) (m0 2) (m0 3) n0 n3
  simp only [chk6] at this
  rw [← V4_eta m0] at this
  simp only [ Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
    decide_eq_true_eq] at this
  rcases this with h' | h'
  · exact absurd h h'
  · exact h'

end fin

section indec
open WithConv

variable {A₁ A₂ : Type} [CommRing A₁] [HopfAlgebra k A₁] [CommRing A₂] [HopfAlgebra k A₂]

def prL : A₁ ⊗[k] A₂ →ₐc[k] A₁ :=
  (Bialgebra.TensorProduct.rid k k A₁ : A₁ ⊗[k] k →ₐc[k] A₁).comp
    (Bialgebra.TensorProduct.map (BialgHom.id k A₁) (Bialgebra.counitBialgHom k A₂))
def inL : A₁ →ₐc[k] A₁ ⊗[k] A₂ :=
  (Bialgebra.TensorProduct.map (BialgHom.id k A₁) (Bialgebra.unitBialgHom k A₂)).comp
    ((Bialgebra.TensorProduct.rid k k A₁).symm : A₁ →ₐc[k] A₁ ⊗[k] k)
def prR : A₁ ⊗[k] A₂ →ₐc[k] A₂ :=
  (Bialgebra.TensorProduct.lid k A₂ : k ⊗[k] A₂ →ₐc[k] A₂).comp
    (Bialgebra.TensorProduct.map (Bialgebra.counitBialgHom k A₁) (BialgHom.id k A₂))
def inR : A₂ →ₐc[k] A₁ ⊗[k] A₂ :=
  (Bialgebra.TensorProduct.map (Bialgebra.unitBialgHom k A₁) (BialgHom.id k A₂)).comp
    ((Bialgebra.TensorProduct.lid k A₂).symm : A₂ →ₐc[k] k ⊗[k] A₂)

def inL_apply (x : A₁) : inL (A₂ := A₂) x = x ⊗ₜ[k] 1 := by
  simp [inL, Bialgebra.unitBialgHom]
def inR_apply (y : A₂) : inR (A₁ := A₁) y = 1 ⊗ₜ[k] y := by
  simp [inR, Bialgebra.unitBialgHom]
def prL_tmul (x : A₁) (y : A₂) : prL (x ⊗ₜ[k] y) = Coalgebra.counit (R := k) y • x := by
  simp [prL]
def prR_tmul (x : A₁) (y : A₂) : prR (x ⊗ₜ[k] y) = Coalgebra.counit (R := k) x • y := by
  simp [prR]

def prL_inL (x : A₁) : prL (inL (A₂ := A₂) x) = x := by
  rw [inL_apply, prL_tmul, Bialgebra.counit_one, one_smul]
def prR_inR (y : A₂) : prR (inR (A₁ := A₁) y) = y := by
  rw [inR_apply, prR_tmul, Bialgebra.counit_one, one_smul]
def prR_inL (x : A₁) : prR (inL (A₂ := A₂) x) = algebraMap k A₂ (Coalgebra.counit x) := by
  rw [inL_apply, prR_tmul, Algebra.algebraMap_eq_smul_one]

def pull {B C : Type*} [CommRing B] [CommRing C] [Bialgebra k B] [Bialgebra k C]
    (h : B →ₐc[k] C) (f : WithConv (C →ₐ[k] Kb)) : WithConv (B →ₐ[k] Kb) :=
  toConv (f.ofConv.comp (h : B →ₐ[k] C))

def pull_mul {B C : Type*} [CommRing B] [CommRing C] [Bialgebra k B] [Bialgebra k C]
    (h : B →ₐc[k] C) (f g : WithConv (C →ₐ[k] Kb)) : pull h (f * g) = pull h f * pull h g := by
  unfold pull; rw [AlgHom.convMul_comp_bialgHom_distrib]

def pull_one {B C : Type*} [CommRing B] [CommRing C] [Bialgebra k B] [Bialgebra k C]
    (h : B →ₐc[k] C) : pull h (1 : WithConv (C →ₐ[k] Kb)) = 1 := by
  unfold pull; rw [one_comp_coalg]

def indec (d₁ d₂ : ℕ) (hd1 : 0 < d₁) (hd2 : 0 < d₂)
    (i1 : Kb ⊗[k] A₁ ≃ₐc[Kb] AddMonoidAlgebra Kb (Fin d₁ → ℤ))
    (i2 : Kb ⊗[k] A₂ ≃ₐc[Kb] AddMonoidAlgebra Kb (Fin d₂ → ℤ))
    (e : A ≃ₐc[k] A₁ ⊗[k] A₂) : False := by
  obtain ⟨p, hp2, hp1⟩ := exists_pt2 A₁ d₁ hd1 i1
  obtain ⟨q, hq2, hq1⟩ := exists_pt2 A₂ d₂ hd2 i2
  let eh : A →ₐc[k] A₁ ⊗[k] A₂ := e
  let ei : A₁ ⊗[k] A₂ →ₐc[k] A := e.symm
  have hee : ∀ y, eh (ei y) = y := fun y => e.apply_symm_apply y
  let Ψ : A →ₐc[k] A := (ei.comp inL).comp (prL.comp eh)
  have hΨ : ∀ x, Ψ (Ψ x) = Ψ x := by
    intro x
    show ei (inL (prL (eh (ei (inL (prL (eh x))))))) = ei (inL (prL (eh x)))
    rw [hee, prL_inL]
  let π : PA → PA := pull Ψ
  have πmul : ∀ f g, π (f * g) = π f * π g := pull_mul Ψ
  have πone : π 1 = 1 := pull_one Ψ
  have ππ : ∀ f, π (π f) = π f := by
    intro f
    apply congrArg toConv
    apply AlgHom.ext; intro x
    show f.ofConv (Ψ (Ψ x)) = f.ofConv (Ψ x)
    rw [hΨ]
  have πσ : ∀ f, π (sig f) = sig (π f) := fun f => rfl
  have h4 : ∀ v, π (psi v) * π (psi v) * π (psi v) * π (psi v) = 1 := by
    intro v
    rw [← πmul, ← πmul, ← πmul, ← psi_add, ← psi_add, ← psi_add]
    have : v + v + v + v = 0 := by
      funext i; simp only [Pi.add_apply, Pi.zero_apply]
      generalize v i = c; revert c; decide
    rw [this, psi_zero, πone]
  choose M hM using fun v => psi_surj (π (psi v)) (h4 v)
  have Madd : ∀ v w, M (v + w) = M v + M w := by
    intro v w; apply psi_inj
    rw [hM, psi_add, πmul, ← hM, ← hM, psi_add]
  have MPh : ∀ v, M (Ph v) = Ph (M v) := by
    intro v; apply psi_inj
    rw [hM, psi_Ph, πσ, ← hM, psi_Ph]
  have MM : ∀ v, M (M v) = M v := by
    intro v; apply psi_inj
    rw [hM (M v), hM v, ππ]
  -- nontrivial points
  let f : PA := pull (prL.comp eh) p
  let g : PA := pull (prR.comp eh) q
  have hf2 : f * f = 1 := by rw [← pull_mul, hp2, pull_one]
  have hg2 : g * g = 1 := by rw [← pull_mul, hq2, pull_one]
  have hπf : π f = f := by
    apply congrArg toConv
    apply AlgHom.ext; intro x
    show p.ofConv (prL (eh (ei (inL (prL (eh x)))))) = p.ofConv (prL (eh x))
    rw [hee, prL_inL]
  have hπg : π g = 1 := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext; intro x
    show q.ofConv (prR (eh (ei (inL (prL (eh x)))))) = (1 : PA) x
    rw [hee, prR_inL, AlgHom.commutes, AlgHom.convOne_apply,
      CoalgHomClass.counit_comp_apply, CoalgHomClass.counit_comp_apply]
  have hf1 : f ≠ 1 := by
    intro hf
    apply hp1
    apply WithConv.ofConv_injective
    apply AlgHom.ext; intro x
    have := congrArg (fun F : PA => F (ei (inL x))) hf
    change p.ofConv (prL (eh (ei (inL x)))) = _ at this
    rw [hee, prL_inL, AlgHom.convOne_apply, CoalgHomClass.counit_comp_apply,
      CoalgHomClass.counit_comp_apply] at this
    rw [this]; exact (AlgHom.convOne_apply x).symm
  have hg1 : g ≠ 1 := by
    intro hg
    apply hq1
    apply WithConv.ofConv_injective
    apply AlgHom.ext; intro y
    have := congrArg (fun F : PA => F (ei (inR y))) hg
    change q.ofConv (prR (eh (ei (inR y)))) = _ at this
    rw [hee, prR_inR, AlgHom.convOne_apply, CoalgHomClass.counit_comp_apply,
      CoalgHomClass.counit_comp_apply] at this
    rw [this]; exact (AlgHom.convOne_apply y).symm
  obtain ⟨v, hv⟩ := psi_surj f (by rw [hf2, one_mul, hf2])
  obtain ⟨w, hw⟩ := psi_surj g (by rw [hg2, one_mul, hg2])
  have Mv : M v = v := psi_inj _ _ (by rw [hM, hv, hπf])
  have Mw : M w = 0 := psi_inj _ _ (by rw [hM, hw, hπg, psi_zero])
  have v0 : v ≠ 0 := by intro h; rw [h, psi_zero] at hv; exact hf1 hv.symm
  have w0 : w ≠ 0 := by intro h; rw [h, psi_zero] at hw; exact hg1 hw.symm
  -- linear algebra
  have Msub : ∀ a b, M (a - b) = M a - M b := fun a b => map_sub (AddMonoidHom.mk' M Madd) a b
  have Mneg : ∀ a, M (-a) = -M a := fun a => map_neg (AddMonoidHom.mk' M Madd) a
  have lin := add_lin M Madd
  set m0 := M (bb 0)
  set m1 := M (bb 1)
  set m2 := M (bb 2)
  set m3 := M (bb 3)
  have r0 : Ph m0 = m0 - m1 := by
    rw [← MPh, show Ph (bb 0) = bb 0 - bb 1 by decide, Msub]
  have r1 : Ph m1 = m0 - m2 := by
    rw [← MPh, show Ph (bb 1) = bb 0 - bb 2 by decide, Msub]
  have r2 : Ph m2 = m0 := by
    rw [← MPh, show Ph (bb 2) = bb 0 by decide]
  have r3 : Ph m3 = -(m0 + m0) - m3 := by
    rw [← MPh, show Ph (bb 3) = -(bb 0 + bb 0) - bb 3 by decide, Msub, Mneg, Madd]
  have e1 : m1 = mm1 m0 := by rw [mm1, r0, sub_sub_cancel]
  have e2 : m2 = mm2 m0 := by rw [mm2, ← e1, r1, sub_sub_cancel]
  have e3 : m3 = mm3 m0 (m3 0) (m3 3) := by
    have c1 := congrFun r3 1
    have c2 := congrFun r3 2
    simp [Ph] at c1 c2
    funext i; fin_cases i
    · rfl
    · simp [mm3]; linear_combination c1
    · simp [mm3]; linear_combination c1 + c2
    · rfl
  have H : hyp6 m0 (m3 0) (m3 3) := by
    have c0 := congrFun r3 0
    have c3 := congrFun r3 3
    simp [Ph] at c0 c3
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← e2, r2]
    · linear_combination c3
    · have c1 := congrFun r3 1
      have c2 := congrFun r3 2
      simp [Ph] at c1 c2
      linear_combination -c0 + 2 * c1 + c2
    · rw [← e1, ← e2, ← e3, ← lin, MM]
    · rw [← e1, ← e2, ← e3, ← lin, MM]
  rcases fin6 m0 (m3 0) (m3 3) H with ⟨h0, hn0, hn3⟩ | ⟨h0, hn0, hn3⟩
  · apply v0
    rw [← Mv, lin, e1, e2, e3, h0, hn0, hn3]
    funext i; fin_cases i <;> simp [Mf, mm1, mm2, mm3, Ph]
  · apply w0
    rw [← Mw, lin, e1, e2, e3, h0, hn0, hn3]
    funext i; fin_cases i <;> simp [Mf, mm1, mm2, mm3, Ph]

end indec

end OMA.Aux416674

end

theorem OMA.solution : type_of% @OMA.S_mo_416674.main := by
  refine ⟨OMA.Aux416674.k, inferInstance, inferInstance, 4, OMA.Aux416674.A, inferInstance,
    inferInstance, ⟨⟨OMA.Aux416674.beqv.symm⟩, OMA.Aux416674.not_split, ?_, 2, 2, by norm_num,
    by norm_num, OMA.Aux416674.phi2, OMA.Aux416674.phi2_inj⟩⟩
  intro d₁ d₂ A₁ A₂ _ _ _ _ h1 h2 _ _ t1 t2
  obtain ⟨i1⟩ := t1
  obtain ⟨i2⟩ := t2
  exact ⟨fun e => OMA.Aux416674.indec d₁ d₂ h1 h2 i1 i2 e⟩
