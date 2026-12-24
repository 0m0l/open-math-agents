import OMAStatements.S_mo_444583
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# K-theory, non-cancellation, and Bass stable rank of the algebraic standard Podles sphere

For all `q ∈ (0, 1)`, proves existence and model-independent answers to all three questions in
`OMA.S_mo_444583.main`: injectivity and `K_0`-bijectivity into the enveloping unital C*-algebra
`ℂ • 1 + K(ℓ²(ℕ))`, failure of cancellation in `V(D)`, and failure of Bass stable rank one.
-/

namespace M444583
open scoped ComplexOrder Polynomial
open MulOpposite (op unop op_add op_mul op_sub op_one op_zero unop_injective smul_eq_mul_unop)
open Finset (range univ sum_congr sum_eq_single sum_eq_zero sum_comm sum_insert sum_range_succ
  sum_range_succ' mem_univ mem_range mul_sum sum_mul smul_sum sum_smul sum_add_distrib
  sum_sub_distrib sum_le_sum range_zero sum_empty mem_image mem_map sum_map sum_subset
  subset_univ)
open Filter (Tendsto atTop Eventually eventually_atTop tendsto_add_atTop_nat)
open Polynomial (aeval eval coeff natDegree aeval_X aeval_C eval_add eval_mul eval_sub
  eval_pow eval_X eval_C natDegree_X coeff_add coeff_C_mul coeff_zero degree_eq_natDegree)
open Algebra (algebraMap_eq_smul_one)
open Matrix (fromBlocks mulVec toLin' of_apply mul_apply map_apply
  submatrix_apply mulVec_mulVec mulVec_add mulVec_sub mulVec_zero sub_mulVec one_mulVec
  one_apply_ne toLin'_apply toLin'_one fromBlocks_apply₁₁ fromBlocks_apply₁₂
  fromBlocks_apply₂₁ fromBlocks_apply₂₂ conjTranspose_apply)
open Finsupp (single single_apply single_zero liftAddHom liftAddHom_apply_single
  finsetSum_apply mapRange sum_single_index)
open OMA.S_mo_444583
noncomputable section
section K0General
variable {R : Type} [Ring R]
lemma lco {α₁ α₂ β₁ β₂ γ₁ γ₂ : Type}
    [Fintype β₁] [Fintype β₂] [Fintype α₂] [Fintype γ₂]
    (A : Matrix α₁ β₁ R) (B : Matrix β₁ γ₁ R)
    (e₁ : α₂ → α₁) (e₂ : β₂ ≃ β₁) (e₃ : γ₂ → γ₁) :
    A.submatrix e₁ e₂ * B.submatrix e₂ e₃ = (A * B).submatrix e₁ e₃ := by
  ext i k
  simp only [mul_apply, submatrix_apply]
  exact e₂.sum_comp (fun j => A (e₁ i) j * B j (e₃ k))
lemma lbv {p q : IdemMat R} (hn : p.n = q.n)
    (he : ∀ i j : Fin p.n, p.e i j = q.e (i.cast hn) (j.cast hn)) : p = q := by
  cases p with
  | mk pn pe pidem =>
    cases q with
    | mk qn qe qidem =>
      dsimp at hn he
      subst hn
      have hmat : pe = qe := Matrix.ext he
      subst hmat
      rfl
def lcs (R : Type) [Ring R] : IdemMat R := ⟨0, 0, Matrix.mul_zero 0⟩
lemma lk7 (p q : IdemMat R) :
    IsIdempotentElem
      ((fromBlocks p.e 0 0 q.e).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) := by
  change (fromBlocks p.e 0 0 q.e).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
      (fromBlocks p.e 0 0 q.e).submatrix finSumFinEquiv.symm finSumFinEquiv.symm = _
  rw [lco, Matrix.fromBlocks_multiply]
  simp [p.idem, q.idem]
def l5 (p q : IdemMat R) : IdemMat R := ⟨p.n + q.n,
    (fromBlocks p.e 0 0 q.e).submatrix finSumFinEquiv.symm finSumFinEquiv.symm,
    lk7 p q⟩
def l0 (R : Type) [Ring R] (n : ℕ) : IdemMat R := ⟨n, 1, Matrix.mul_one 1⟩
lemma lk8 (p : IdemMat R) : IdemMvN p p := ⟨p.e, p.e, p.idem, p.idem⟩
lemma lfm {p q : IdemMat R} (h : IdemMvN p q) : IdemMvN q p := by
  rcases h with ⟨u, v, huv, hvu⟩
  exact ⟨v, u, hvu, huv⟩
lemma lgk {p q r : IdemMat R} (h1 : IdemMvN p q) (h2 : IdemMvN q r) : IdemMvN p r := by
  rcases h1 with ⟨u1, v1, hu1, hv1⟩
  rcases h2 with ⟨u2, v2, hu2, hv2⟩
  refine ⟨p.e * u1 * u2, v2 * v1 * p.e, ?_, ?_⟩
  · calc (p.e * u1 * u2) * (v2 * v1 * p.e)
        = p.e * u1 * (u2 * v2) * v1 * p.e := by simp only [Matrix.mul_assoc]
      _ = p.e * u1 * (v1 * u1) * v1 * p.e := by rw [hu2, hv1]
      _ = p.e * (u1 * v1) * (u1 * v1) * p.e := by simp only [Matrix.mul_assoc]
      _ = p.e := by simp [hu1, p.idem]
  · calc (v2 * v1 * p.e) * (p.e * u1 * u2)
        = v2 * v1 * (p.e * p.e) * u1 * u2 := by simp only [Matrix.mul_assoc]
      _ = v2 * (v1 * (u1 * v1) * u1) * u2 := by rw [p.idem, hu1]; simp only [Matrix.mul_assoc]
      _ = v2 * ((v1 * u1) * (v1 * u1)) * u2 := by simp only [Matrix.mul_assoc]
      _ = v2 * q.e * u2 := by rw [hv1, q.idem]
      _ = v2 * (u2 * v2) * u2 := by rw [hu2]
      _ = (v2 * u2) * (v2 * u2) := by simp only [Matrix.mul_assoc]
      _ = r.e := by rw [hv2, r.idem]
lemma ll4 {p q : IdemMat R} (h : IdemMvN p q) :
    ∃ (u : Matrix (Fin p.n) (Fin q.n) R) (v : Matrix (Fin q.n) (Fin p.n) R),
      u * v = p.e ∧ v * u = q.e ∧ p.e * u = u ∧ u * q.e = u ∧ q.e * v = v ∧ v * p.e = v := by
  rcases h with ⟨u, v, huv, hvu⟩
  refine ⟨p.e * u * q.e, q.e * v * p.e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc (p.e * u * q.e) * (q.e * v * p.e)
        = p.e * u * (q.e * q.e) * v * p.e := by simp only [Matrix.mul_assoc]
      _ = p.e * (u * v) * (u * v) * p.e := by rw [q.idem, ← hvu]; simp only [Matrix.mul_assoc]
      _ = p.e := by simp [huv, p.idem]
  · calc (q.e * v * p.e) * (p.e * u * q.e)
        = q.e * v * (p.e * p.e) * u * q.e := by simp only [Matrix.mul_assoc]
      _ = q.e * (v * u) * (v * u) * q.e := by rw [p.idem, ← huv]; simp only [Matrix.mul_assoc]
      _ = q.e := by simp [hvu, q.idem]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, p.idem]
  · rw [Matrix.mul_assoc, q.idem]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, q.idem]
  · rw [Matrix.mul_assoc, p.idem]
lemma lc3 {p q : IdemMat R} (σ : Fin p.n ≃ Fin q.n)
    (h : p.e = q.e.submatrix σ σ) : IdemMvN p q := by
  refine ⟨q.e.submatrix (⇑σ) id, q.e.submatrix id (⇑σ), ?_, ?_⟩
  · ext i j
    simp only [mul_apply, submatrix_apply, id_eq]
    have hq := congrFun (congrFun q.idem (σ i)) (σ j)
    simpa [mul_apply, h] using hq
  · ext i j
    simp only [mul_apply, submatrix_apply, id_eq]
    rw [σ.sum_comp (fun k => q.e i k * q.e k j)]
    exact congrFun (congrFun q.idem i) j
lemma lfn {p₁ p₂ q₁ q₂ : IdemMat R} (hp : IdemMvN p₁ p₂) (hq : IdemMvN q₁ q₂) :
    IdemMvN (l5 p₁ q₁) (l5 p₂ q₂) := by
  rcases hp with ⟨up, vp, hup, hvp⟩
  rcases hq with ⟨uq, vq, huq, hvq⟩
  refine ⟨(fromBlocks up 0 0 uq).submatrix finSumFinEquiv.symm finSumFinEquiv.symm,
    (fromBlocks vp 0 0 vq).submatrix finSumFinEquiv.symm finSumFinEquiv.symm, ?_, ?_⟩
  · change (fromBlocks up 0 0 uq).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
        (fromBlocks vp 0 0 vq).submatrix finSumFinEquiv.symm finSumFinEquiv.symm = _
    rw [lco, Matrix.fromBlocks_multiply]
    simp [l5, hup, huq]
  · change (fromBlocks vp 0 0 vq).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *
        (fromBlocks up 0 0 uq).submatrix finSumFinEquiv.symm finSumFinEquiv.symm = _
    rw [lco, Matrix.fromBlocks_multiply]
    simp [l5, hvp, hvq]
lemma lko (p : IdemMat R) : IdemMvN (l5 (lcs R) p) p := by
  let σ : Fin (0 + p.n) ≃ Fin p.n := finSumFinEquiv.symm.trans
      { toFun := fun s => s.elim Fin.elim0 id
        invFun := Sum.inr
        left_inv := fun s => by rcases s with i | j; exact i.elim0; rfl
        right_inv := fun _ => rfl }
  refine lc3 σ (Matrix.ext fun i j => ?_)
  exact (show ∀ a b : Fin 0 ⊕ Fin p.n, fromBlocks (0 : Matrix (Fin 0) (Fin 0) R) 0 0 p.e a b =
        p.e (Sum.elim Fin.elim0 id a) (Sum.elim Fin.elim0 id b) from by
    rintro (i0 | _) (j0 | _)
    · exact i0.elim0
    · exact i0.elim0
    · exact j0.elim0
    · rfl) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
lemma lkp (p : IdemMat R) : IdemMvN (l5 p (lcs R)) p := by
  let σ : Fin (p.n + 0) ≃ Fin p.n := finSumFinEquiv.symm.trans
      { toFun := fun s => s.elim id Fin.elim0
        invFun := Sum.inl
        left_inv := fun s => by rcases s with i | j; rfl; exact j.elim0
        right_inv := fun _ => rfl }
  refine lc3 σ (Matrix.ext fun i j => ?_)
  exact (show ∀ a b : Fin p.n ⊕ Fin 0, fromBlocks p.e 0 0 (0 : Matrix (Fin 0) (Fin 0) R) a b =
        p.e (Sum.elim id Fin.elim0 a) (Sum.elim id Fin.elim0 b) from by
    rintro (_ | i0) (_ | j0)
    · rfl
    · exact j0.elim0
    · exact i0.elim0
    · exact i0.elim0) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
lemma lkq (p q : IdemMat R) : IdemMvN (l5 p q) (l5 q p) := by
  let σ : Fin (p.n + q.n) ≃ Fin (q.n + p.n) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin p.n) (Fin q.n)).trans finSumFinEquiv)
  refine lc3 σ (Matrix.ext fun i j => ?_)
  change fromBlocks p.e 0 0 q.e (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) =
    fromBlocks q.e 0 0 p.e
      (finSumFinEquiv.symm (finSumFinEquiv (Equiv.sumComm _ _ (finSumFinEquiv.symm i))))
      (finSumFinEquiv.symm (finSumFinEquiv (Equiv.sumComm _ _ (finSumFinEquiv.symm j))))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases finSumFinEquiv.symm i with i1 | i2 <;> rcases finSumFinEquiv.symm j with j1 | j2 <;> rfl
lemma lk9 (p q r : IdemMat R) :
    IdemMvN (l5 (l5 p q) r) (l5 p (l5 q r)) := by
  let eL : Fin ((p.n + q.n) + r.n) ≃ (Fin p.n ⊕ Fin q.n) ⊕ Fin r.n :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  let eR : Fin (p.n + (q.n + r.n)) ≃ Fin p.n ⊕ (Fin q.n ⊕ Fin r.n) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
  let σ : Fin ((p.n + q.n) + r.n) ≃ Fin (p.n + (q.n + r.n)) :=
    eL.trans ((Equiv.sumAssoc (Fin p.n) (Fin q.n) (Fin r.n)).trans eR.symm)
  refine lc3 σ (Matrix.ext fun i j => ?_)
  have hval : ∀ (a b : (Fin p.n ⊕ Fin q.n) ⊕ Fin r.n), (l5 (l5 p q) r).e (eL.symm a) (eL.symm b) =
        (l5 p (l5 q r)).e (eR.symm (Equiv.sumAssoc _ _ _ a))
          (eR.symm (Equiv.sumAssoc _ _ _ b)) := by
    rintro ((i1 | i2) | i3) ((j1 | j2) | j3) <;>
      simp [l5, eL, eR, submatrix_apply]
  have h := hval (eL i) (eL j)
  have hi : eL.symm (eL i) = i := eL.symm_apply_apply i
  have hj : eL.symm (eL j) = j := eL.symm_apply_apply j
  change (l5 (l5 p q) r).e i j = (l5 p (l5 q r)).e (eR.symm (Equiv.sumAssoc _ _ _ (eL i)))
      (eR.symm (Equiv.sumAssoc _ _ _ (eL j)))
  rwa [hi, hj] at h
def lh6 (R : Type) [Ring R] : Setoid (IdemMat R) where
  r := IdemMvN
  iseqv := ⟨lk8, lfm, lgk⟩
def lfo (R : Type) [Ring R] : Type := Quotient (lh6 R)
def lkx : lfo R → lfo R → lfo R := Quotient.lift₂ (fun p q => Quotient.mk (lh6 R) (l5 p q))
    (fun _ _ _ _ hp hq => Quotient.sound (lfn hp hq))
def lka : lfo R := Quotient.mk (lh6 R) (lcs R)
instance instAddCommMonoidIdemQuot : AddCommMonoid (lfo R) where
  zero := lka
  add := lkx
  zero_add := Quotient.ind fun p => Quotient.sound (lko p)
  add_zero := Quotient.ind fun p => Quotient.sound (lkp p)
  add_assoc := Quotient.ind fun p => Quotient.ind fun q => Quotient.ind fun r =>
    Quotient.sound (lk9 p q r)
  add_comm := Quotient.ind fun p => Quotient.ind fun q =>
    Quotient.sound (lkq p q)
  nsmul n x := Nat.rec lka (fun _ acc => lkx acc x) n
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
def lcv (p : IdemMat R) : VMonoid R := (vMonoidCon R).mk' (single p 1)
lemma lh7 {x y : IdemMat R →₀ ℕ} (h : VMonoidStep R x y) :
    (vMonoidCon R).mk' x = (vMonoidCon R).mk' y :=
  (vMonoidCon R).eq.mpr (AddCon.addConGen_le.mp le_rfl _ _ h)
lemma lj9 : lcv (lcs R) = 0 := (lh7 VMonoidStep.zero).trans (vMonoidCon R).mk'.map_zero
lemma lh8 (p q : IdemMat R) : lcv p + lcv q = lcv (l5 p q) :=
  (((vMonoidCon R).mk'.map_add _ _).symm).trans
    (lh7 (VMonoidStep.block p q (lk7 p q)))
lemma ldq {p q : IdemMat R} (h : IdemMvN p q) : lcv p = lcv q := lh7 (VMonoidStep.mvn p q h)
def ljw (p : IdemMat R) : lfo R := Quotient.mk (lh6 R) p
def lew (R : Type) [Ring R] : (IdemMat R →₀ ℕ) →+ lfo R :=
  liftAddHom fun p => multiplesHom (lfo R) (ljw p)
lemma lb0 (p : IdemMat R) :
    lew R (single p 1) = ljw p :=
  (liftAddHom_apply_single _ p 1).trans (one_nsmul (ljw p))
def ljt (R : Type) [Ring R] : VMonoid R →+ lfo R :=
  (vMonoidCon R).lift (lew R) <| AddCon.addConGen_le.mpr fun x y step => by
    change lew R x = lew R y
    cases step with
    | zero =>
      rw [lb0, map_zero]; rfl
    | block p q h =>
      rw [map_add, lb0, lb0, lb0]
      rfl
    | mvn p q h =>
      rw [lb0, lb0]
      exact Quotient.sound h
lemma lgn (p : IdemMat R) :
    ljt R (lcv p) = Quotient.mk (lh6 R) p :=
  lb0 p
lemma llg {p q : IdemMat R} : lcv p = lcv q ↔ IdemMvN p q := by
  refine ⟨fun h => ?_, ldq⟩
  have hq := congrArg (ljt R) h
  rw [lgn, lgn] at hq
  exact Quotient.exact hq
lemma lkb (p : IdemMat R) : ∀ n : ℕ, ∃ q : IdemMat R, n • lcv p = lcv q
  | 0 => ⟨lcs R, by rw [zero_nsmul, lj9]⟩
  | n + 1 => by
    obtain ⟨q, hq⟩ := lkb p n
    exact ⟨l5 q p, by rw [succ_nsmul, hq, lh8]⟩
lemma lh9 (p : IdemMat R) :
    ∀ n : ℕ, (vMonoidCon R).mk' (single p n) = n • lcv p
  | 0 => by simp
  | n + 1 => by
    rw [Finsupp.single_add, map_add, lh9 p n, succ_nsmul]; rfl
lemma lf5 (x : VMonoid R) : ∃ p : IdemMat R, x = lcv p := by
  obtain ⟨f, rfl⟩ := AddCon.mk'_surjective x
  induction f using Finsupp.induction with
  | zero => exact ⟨lcs R, by rw [map_zero, lj9]⟩
  | single_add p n g _ _ ih =>
    rcases ih with ⟨q, hq⟩
    obtain ⟨r, hr⟩ := lkb p n
    exact ⟨l5 r q, by rw [map_add, lh9, hr, hq, lh8]⟩
lemma lgo {S : Type} [Ring S] (φ : R →+* S) (p : IdemMat R) :
    mapV φ (lcv p) = lcv (idemMap φ p) :=
  (liftAddHom_apply_single
    (fun q : IdemMat R => multiplesHom (VMonoid S) (lcv (idemMap φ q))) p 1).trans
    (one_nsmul (lcv (idemMap φ p)))
def lm6 {S : Type} [Ring S] (e : R ≃+* S) : VMonoid R ≃+ VMonoid S where
  toFun := mapV e.toRingHom
  invFun := mapV e.symm.toRingHom
  left_inv x := by
    rcases lf5 x with ⟨p, rfl⟩
    rw [lgo, lgo]
    congr 1
    exact lbv rfl fun i j => e.symm_apply_apply (p.e i j)
  right_inv y := by
    rcases lf5 y with ⟨p, rfl⟩
    rw [lgo, lgo]
    congr 1
    exact lbv rfl fun i j => e.apply_symm_apply (p.e i j)
  map_add' := (mapV e.toRingHom).map_add
def ln (p : IdemMat R) : K0 R := Algebra.GrothendieckAddGroup.of (lcv p)
lemma lex : ln (lcs R) = 0 := by
  rw [ln, lj9, map_zero]
lemma lbw (p q : IdemMat R) : ln (l5 p q) = ln p + ln q := by
  rw [ln, ← lh8, map_add]; rfl
lemma lab {p q : IdemMat R} (h : IdemMvN p q) : ln p = ln q := by
  rw [ln, ln, ldq h]
lemma ljx {G : Type} [AddCommGroup G] {f g : K0 R →+ G}
    (h : ∀ p : IdemMat R, f (ln p) = g (ln p)) : f = g :=
  Algebra.GrothendieckAddGroup.lift.symm.injective <| AddMonoidHom.ext fun a => by
    rcases lf5 a with ⟨p, rfl⟩
    exact h p
lemma ll5 {G : Type} [AddCommGroup G] (f : VMonoid R →+ G) (a : VMonoid R) :
    Algebra.GrothendieckAddGroup.lift f (Algebra.GrothendieckAddGroup.of a) = f a :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply f) a
lemma lg7 (H : AddSubgroup (K0 R)) (h : ∀ p : IdemMat R, ln p ∈ H)
    (x : K0 R) : x ∈ H := by
  have hf : QuotientAddGroup.mk' H = (0 : K0 R →+ K0 R ⧸ H) :=
    ljx fun p => (QuotientAddGroup.eq_zero_iff _).mpr (h p)
  exact (QuotientAddGroup.eq_zero_iff x).mp (DFunLike.congr_fun hf x)
lemma lec {S : Type} [Ring S] (φ : R →+* S) (p : IdemMat R) :
    mapK0 φ (ln p) = ln (idemMap φ p) := by
  unfold mapK0 ln
  rw [ll5, AddMonoidHom.coe_comp, Function.comp_apply, lgo]
lemma lij {S T : Type} [Ring S] [Ring T] (ψ : S →+* T) (φ : R →+* S) :
    (mapK0 ψ).comp (mapK0 φ) = mapK0 (ψ.comp φ) :=
  ljx fun p => by
    change mapK0 ψ (mapK0 φ (ln p)) = mapK0 (ψ.comp φ) (ln p)
    rw [lec, lec, lec]
    exact congrArg ln (lbv rfl fun _ _ => rfl)
lemma llx : mapK0 (RingHom.id R) = AddMonoidHom.id (K0 R) := ljx fun p => by
    change mapK0 (RingHom.id R) (ln p) = ln p
    rw [lec]
    exact congrArg ln (lbv rfl fun _ _ => rfl)
lemma lf8 {S : Type} [Ring S] (e : R ≃+* S) :
    Function.Bijective (mapK0 e.toRingHom) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨mapK0 e.symm.toRingHom, fun x => ?_, fun y => ?_⟩
  · have h := DFunLike.congr_fun (lij e.symm.toRingHom e.toRingHom) x
    have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := by ext; simp
    simpa [hid, llx] using h
  · have h := DFunLike.congr_fun (lij e.toRingHom e.symm.toRingHom) y
    have hid : e.toRingHom.comp e.symm.toRingHom = RingHom.id S := by ext; simp
    simpa [hid, llx] using h
lemma lck {n : ℕ} (a b : Matrix (Fin n) (Fin n) R)
    (ha : a * a = a) (hb : b * b = b) (hab : a * b = 0) (hba : b * a = 0)
    (hsum : (a + b) * (a + b) = a + b) :
    IdemMvN ⟨n, a + b, hsum⟩ (l5 ⟨n, a, ha⟩ ⟨n, b, hb⟩) := by
  let u0 : Matrix (Fin n) (Fin n ⊕ Fin n) R := fun i s => s.elim (a i) (b i)
  let v0 : Matrix (Fin n ⊕ Fin n) (Fin n) R := fun s j => s.elim (fun i => a i j) (fun i => b i j)
  refine ⟨u0.submatrix id (⇑finSumFinEquiv.symm), v0.submatrix (⇑finSumFinEquiv.symm) id, ?_, ?_⟩
  · change u0.submatrix id (⇑finSumFinEquiv.symm) * v0.submatrix (⇑finSumFinEquiv.symm) id = a + b
    rw [lco]
    ext i j
    change ∑ s : Fin n ⊕ Fin n, u0 i s * v0 s j = a i j + b i j
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (congrFun (congrFun ha i) j) (congrFun (congrFun hb i) j)
  · ext i j
    change ∑ k : Fin n, v0 (finSumFinEquiv.symm i) k * u0 k (finSumFinEquiv.symm j) =
      fromBlocks a 0 0 b (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
    rcases finSumFinEquiv.symm i with i1 | i2 <;> rcases finSumFinEquiv.symm j with j1 | j2
    · exact congrFun (congrFun ha i1) j1
    · exact congrFun (congrFun hab i1) j2
    · exact congrFun (congrFun hba i2) j1
    · exact congrFun (congrFun hb i2) j2
lemma lha {n : ℕ} (e f w winv : Matrix (Fin n) (Fin n) R)
    (he : e * e = e) (hf : f * f = f) (h1 : w * winv = 1) (h2 : winv * w = 1)
    (hfw : f * w = w * e) :
    IdemMvN ⟨n, f, hf⟩ ⟨n, e, he⟩ := by
  refine ⟨w * e, e * winv, ?_, ?_⟩
  · calc (w * e) * (e * winv) = (w * (e * e)) * winv := by simp only [Matrix.mul_assoc]
      _ = (f * w) * winv := by rw [he, hfw]
      _ = f := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  · calc (e * winv) * (w * e) = e * (winv * w) * e := by simp only [Matrix.mul_assoc]
      _ = e := by rw [h2, Matrix.mul_one, he]
def lfp {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) :
    (Fin n → R) →ₗ[Rᵐᵒᵖ] (Fin m → R) where
  toFun x := M.mulVec x
  map_add' x y := mulVec_add M x y
  map_smul' r x := by
    ext i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul_unop,
      RingHom.id_apply, sum_mul, mul_assoc]
def lbq (p : IdemMat R) : Submodule Rᵐᵒᵖ (Fin p.n → R) := LinearMap.range (lfp p.e)
abbrev lj (p : IdemMat R) : Type := lbq p
lemma l2 {p : IdemMat R} {x : Fin p.n → R} :
    x ∈ lbq p ↔ p.e.mulVec x = x := by
  refine ⟨?_, fun h => ⟨x, h⟩⟩
  rintro ⟨y, rfl⟩
  change p.e.mulVec (p.e.mulVec y) = p.e.mulVec y
  rw [mulVec_mulVec, p.idem]
def lbz (p : IdemMat R) : (Fin p.n → R) →ₗ[Rᵐᵒᵖ] lj p where
  toFun x := ⟨p.e.mulVec x, ⟨x, rfl⟩⟩
  map_add' x y := Subtype.ext (mulVec_add p.e x y)
  map_smul' r x := Subtype.ext ((lfp p.e).map_smul r x)
lemma ld3 (p : IdemMat R) (x : lj p) : lbz p x.1 = x := Subtype.ext (l2.mp x.2)
lemma lby {n : ℕ} {M : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (x : Fin n → R) (f : (Fin n → R) →ₗ[Rᵐᵒᵖ] M) :
    f x = ∑ j : Fin n, op (x j) • f (Pi.single j 1) := by
  have hx : x = ∑ j : Fin n, op (x j) • (Pi.single j (1 : R) : Fin n → R) := by
    ext i
    simp [Finset.sum_apply, smul_eq_mul_unop, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  exact sum_congr rfl fun j _ => f.map_smul _ _
def lik {n : ℕ} {M : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (v : Fin n → M) : (Fin n → R) →ₗ[Rᵐᵒᵖ] M where
  toFun x := ∑ j : Fin n, op (x j) • v j
  map_add' x y := by
    simp only [Pi.add_apply, op_add, add_smul, sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_smul]
    rfl
lemma lc6 (p : IdemMat R) {M N : Type}
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
    (π : M →ₗ[Rᵐᵒᵖ] N) (hπ : Function.Surjective π) (f : lj p →ₗ[Rᵐᵒᵖ] N) :
    ∃ g : lj p →ₗ[Rᵐᵒᵖ] M, π.comp g = f := by
  choose w hw using fun j : Fin p.n => hπ (f (lbz p (Pi.single j 1)))
  refine ⟨(lik w).comp (lbq p).subtype, ?_⟩
  ext x
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, lik,
    LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hw]
  have h := lby x.1 (f.comp (lbz p))
  simp only [LinearMap.coe_comp, Function.comp_apply, ld3] at h
  exact h.symm
lemma lei {p q : IdemMat R} :
    IdemMvN p q ↔ Nonempty (lj p ≃ₗ[Rᵐᵒᵖ] lj q) := by
  refine ⟨fun h => ?_, fun ⟨e⟩ => ?_⟩
  · obtain ⟨u, v, huv, hvu, hpu, _, hqv, _⟩ := ll4 h
    refine ⟨LinearEquiv.ofLinearMap
      { toFun := fun x => ⟨v.mulVec x.1, l2.mpr <| by
          rw [mulVec_mulVec, hqv]⟩
        map_add' := fun x y => Subtype.ext (mulVec_add v x.1 y.1)
        map_smul' := fun r x => Subtype.ext ((lfp v).map_smul r x.1) }
      { toFun := fun y => ⟨u.mulVec y.1, l2.mpr <| by
          rw [mulVec_mulVec, hpu]⟩
        map_add' := fun x y => Subtype.ext (mulVec_add u x.1 y.1)
        map_smul' := fun r x => Subtype.ext ((lfp u).map_smul r x.1) }
      (LinearMap.ext fun y => Subtype.ext <| by
        change v.mulVec (u.mulVec y.1) = y.1
        rw [mulVec_mulVec, hvu, l2.mp y.2])
      (LinearMap.ext fun x => Subtype.ext <| by
        change u.mulVec (v.mulVec x.1) = x.1
        rw [mulVec_mulVec, huv, l2.mp x.2])⟩
  · let u : Matrix (Fin p.n) (Fin q.n) R := fun i j => (e.symm (lbz q (Pi.single j 1))).1 i
    let v : Matrix (Fin q.n) (Fin p.n) R := fun j i => (e (lbz p (Pi.single i 1))).1 j
    have hv_eq : ∀ x : Fin p.n → R, v.mulVec x = (e (lbz p x)).1 := fun x => by
      have h := lby x ((lbq q).subtype.comp (e.toLinearMap.comp
        (lbz p)))
      ext j
      simpa [v, mulVec, dotProduct, Finset.sum_apply, smul_eq_mul_unop] using (congrFun h j).symm
    have hu_eq : ∀ y : Fin q.n → R, u.mulVec y = (e.symm (lbz q y)).1 := fun y => by
      have h := lby y ((lbq p).subtype.comp (e.symm.toLinearMap.comp
        (lbz q)))
      ext i
      simpa [u, mulVec, dotProduct, Finset.sum_apply, smul_eq_mul_unop] using (congrFun h i).symm
    refine ⟨u, v, ?_, ?_⟩
    · apply Matrix.ext_of_mulVec_single
      intro j
      rw [← mulVec_mulVec, hv_eq, hu_eq, ld3, LinearEquiv.symm_apply_apply]
      rfl
    · apply Matrix.ext_of_mulVec_single
      intro i
      rw [← mulVec_mulVec, hu_eq, hv_eq, ld3, LinearEquiv.apply_symm_apply]
      rfl
def ldd {M N : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    [AddCommGroup N] [Module Rᵐᵒᵖ N]
    (f : M →ₗ[Rᵐᵒᵖ] N) (g : N →ₗ[Rᵐᵒᵖ] M)
    (hfg : ∀ y, f (g y) = y) (hgf : ∀ x, g (f x) = x) : M ≃ₗ[Rᵐᵒᵖ] N :=
  { f with
    invFun := g
    left_inv := hgf
    right_inv := hfg }
def ldl (R : Type) [Ring R] (n : ℕ) : lj (l0 R n) ≃ₗ[Rᵐᵒᵖ] (Fin n → R) :=
  ldd (lbq (l0 R n)).subtype (lbz (l0 R n))
    (fun x => one_mulVec x)
    (fun x => ld3 _ x)
def ley (R : Type) [Ring R] : (Fin 1 → R) ≃ₗ[Rᵐᵒᵖ] R := ldd
    { toFun := fun x => x 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    { toFun := fun r _ => r, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    (fun _ => rfl)
    (fun x => funext fun i => congrArg x (Subsingleton.elim 0 i))
def lcc (p q : IdemMat R) :
    lj (l5 p q) ≃ₗ[Rᵐᵒᵖ] (lj p × lj q) := by
  let splitL : (Fin (p.n + q.n) → R) →ₗ[Rᵐᵒᵖ] (Fin p.n → R) :=
    { toFun := fun x i => x (finSumFinEquiv (Sum.inl i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let splitR : (Fin (p.n + q.n) → R) →ₗ[Rᵐᵒᵖ] (Fin q.n → R) :=
    { toFun := fun x j => x (finSumFinEquiv (Sum.inr j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let join : (Fin p.n → R) × (Fin q.n → R) →ₗ[Rᵐᵒᵖ] (Fin (p.n + q.n) → R) :=
    { toFun := fun y k => (finSumFinEquiv.symm k).elim y.1 y.2
      map_add' := fun a b => funext fun k => by
        exact (show ∀ s : Fin p.n ⊕ Fin q.n,
          Sum.elim (a.1 + b.1) (a.2 + b.2) s = Sum.elim a.1 a.2 s + Sum.elim b.1 b.2 s from
          fun s => by cases s <;> rfl) (finSumFinEquiv.symm k)
      map_smul' := fun r a => funext fun k => by
        exact (show ∀ s : Fin p.n ⊕ Fin q.n,
          Sum.elim (r • a.1) (r • a.2) s = r • Sum.elim a.1 a.2 s from
          fun s => by cases s <;> rfl) (finSumFinEquiv.symm k) }
  have hmul : ∀ (x : Fin p.n → R) (y : Fin q.n → R),
      (l5 p q).e.mulVec (join (x, y)) = join (p.e.mulVec x, q.e.mulVec y) := fun x y => by
    ext k
    change ∑ l : Fin (p.n + q.n),
        fromBlocks p.e 0 0 q.e (finSumFinEquiv.symm k) (finSumFinEquiv.symm l) *
          Sum.elim x y (finSumFinEquiv.symm l) =
      Sum.elim (p.e.mulVec x) (q.e.mulVec y) (finSumFinEquiv.symm k)
    rw [finSumFinEquiv.symm.sum_comp
      (fun s => fromBlocks p.e 0 0 q.e (finSumFinEquiv.symm k) s * Sum.elim x y s)]
    cases finSumFinEquiv.symm k <;> simp [mulVec, dotProduct]
  have hjs : ∀ z : Fin (p.n + q.n) → R, join (splitL z, splitR z) = z := fun z => by
    ext k
    change Sum.elim (splitL z) (splitR z) (finSumFinEquiv.symm k) = z k
    rcases hk : finSumFinEquiv.symm k with i | j
    · change z (finSumFinEquiv (Sum.inl i)) = z k
      rw [← hk, Equiv.apply_symm_apply]
    · change z (finSumFinEquiv (Sum.inr j)) = z k
      rw [← hk, Equiv.apply_symm_apply]
  refine ldd
    { toFun := fun z =>
        (⟨splitL z.1, l2.mpr <| by
            have hz := l2.mp z.2
            rw [← hjs z.1, hmul] at hz
            ext i
            have hi := congrFun hz (finSumFinEquiv (Sum.inl i))
            simpa [join, splitL] using hi⟩,
         ⟨splitR z.1, l2.mpr <| by
            have hz := l2.mp z.2
            rw [← hjs z.1, hmul] at hz
            ext j
            have hj := congrFun hz (finSumFinEquiv (Sum.inr j))
            simpa [join, splitR] using hj⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    { toFun := fun w => ⟨join (w.1.1, w.2.1), l2.mpr <| by
        rw [hmul, l2.mp w.1.2, l2.mp w.2.2]⟩
      map_add' := fun w₁ w₂ => Subtype.ext (join.map_add (w₁.1.1, w₁.2.1) (w₂.1.1, w₂.2.1))
      map_smul' := fun r w => Subtype.ext (join.map_smul r (w.1.1, w.2.1)) }
    (fun w => by
      apply Prod.ext <;> apply Subtype.ext <;> ext i <;> simp [join, splitL, splitR])
    (fun z => Subtype.ext (hjs z.1))
lemma lhq {n : ℕ} {P : Type} [AddCommGroup P] [Module Rᵐᵒᵖ P]
    (ι : P →ₗ[Rᵐᵒᵖ] (Fin n → R)) (π : (Fin n → R) →ₗ[Rᵐᵒᵖ] P)
    (hπ : π.comp ι = LinearMap.id) :
    ∃ p : IdemMat R, p.n = n ∧ Nonempty (P ≃ₗ[Rᵐᵒᵖ] lj p) := by
  let f : (Fin n → R) →ₗ[Rᵐᵒᵖ] (Fin n → R) := ι.comp π
  let e : Matrix (Fin n) (Fin n) R := fun i j => f (Pi.single j 1) i
  have he : ∀ x : Fin n → R, e.mulVec x = f x := fun x => by
    have h := lby x f
    ext i
    simpa [e, mulVec, dotProduct, Finset.sum_apply, smul_eq_mul_unop] using (congrFun h i).symm
  have hidem : e * e = e := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec, he, he]
    have h1 := DFunLike.congr_fun hπ (π (Pi.single j 1))
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at h1
    simp [f, h1]
  let p : IdemMat R := ⟨n, e, hidem⟩
  refine ⟨p, rfl, ⟨ldd
    { toFun := fun x => ⟨ι x, l2.mpr <| by
        change e.mulVec (ι x) = ι x
        rw [he]
        have h1 := DFunLike.congr_fun hπ x
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at h1
        simp [f, h1]⟩
      map_add' := fun x y => Subtype.ext (ι.map_add x y)
      map_smul' := fun r x => Subtype.ext (ι.map_smul r x) }
    (π.comp (lbq p).subtype)
    (fun y => Subtype.ext <| by
      have hy := l2.mp y.2
      change e.mulVec y.1 = y.1 at hy
      rwa [he] at hy)
    (fun x => DFunLike.congr_fun hπ x)⟩⟩
lemma lgv {P Q : Type}
    [AddCommGroup P] [Module Rᵐᵒᵖ P] [AddCommGroup Q] [Module Rᵐᵒᵖ Q]
    (r : IdemMat R) (e : (P × Q) ≃ₗ[Rᵐᵒᵖ] lj r) :
    ∃ p : IdemMat R, p.n = r.n ∧ Nonempty (P ≃ₗ[Rᵐᵒᵖ] lj p) :=
  lhq
    ((lbq r).subtype.comp (e.toLinearMap.comp (LinearMap.inl Rᵐᵒᵖ P Q)))
    ((LinearMap.fst Rᵐᵒᵖ P Q).comp (e.symm.toLinearMap.comp (lbz r)))
    (LinearMap.ext fun x => by simp [ld3])
structure RightSES (R : Type) [Ring R] (K E Q : Type)
    [AddCommGroup K] [Module Rᵐᵒᵖ K] [AddCommGroup E] [Module Rᵐᵒᵖ E]
    [AddCommGroup Q] [Module Rᵐᵒᵖ Q] : Prop where
  exists_maps :
    ∃ (i : K →ₗ[Rᵐᵒᵖ] E) (π : E →ₗ[Rᵐᵒᵖ] Q),
      Function.Injective i ∧ Function.Surjective π ∧ LinearMap.range i = LinearMap.ker π
lemma lf6 {K E : Type}
    [AddCommGroup K] [Module Rᵐᵒᵖ K] [AddCommGroup E] [Module Rᵐᵒᵖ E]
    (p : IdemMat R) (h : RightSES R K E (lj p)) :
    Nonempty (E ≃ₗ[Rᵐᵒᵖ] (K × lj p)) := by
  rcases h.exists_maps with ⟨i, π, hi, hπ, hex⟩
  obtain ⟨s, hs⟩ := lc6 p π hπ LinearMap.id
  have hmem : ∀ x : E, ∃ k : K, i k = x - s (π x) := fun x => by
    change x - s (π x) ∈ LinearMap.range i
    rw [hex, LinearMap.mem_ker, map_sub]
    have h1 : π (s (π x)) = π x := DFunLike.congr_fun hs (π x)
    rw [h1, sub_self]
  let r : E →ₗ[Rᵐᵒᵖ] K :=
    { toFun := fun x => (hmem x).choose
      map_add' := fun x y => hi <| by
        have hxy := (hmem (x + y)).choose_spec
        have hx := (hmem x).choose_spec
        have hy := (hmem y).choose_spec
        rw [i.map_add, hxy, hx, hy, π.map_add, s.map_add]
        abel
      map_smul' := fun c x => hi <| by
        have hcx := (hmem (c • x)).choose_spec
        have hx := (hmem x).choose_spec
        change i (hmem (c • x)).choose = i (c • (hmem x).choose)
        rw [i.map_smul, hcx, hx, π.map_smul, s.map_smul, smul_sub] }
  refine ⟨ldd (LinearMap.prod r π) (i.coprod s)
    (fun y => by
      have hi0 : π (i y.1) = 0 := LinearMap.mem_ker.mp (hex ▸ ⟨y.1, rfl⟩)
      have hs1 : π (s y.2) = y.2 := DFunLike.congr_fun hs y.2
      apply Prod.ext
      · apply hi
        change i (hmem (i y.1 + s y.2)).choose = i y.1
        rw [(hmem (i y.1 + s y.2)).choose_spec, map_add, hi0, zero_add, hs1, add_sub_cancel_right]
      · change π (i y.1 + s y.2) = y.2
        rw [map_add, hi0, zero_add, hs1])
    (fun x => by
      change i (hmem x).choose + s (π x) = x
      rw [(hmem x).choose_spec, sub_add_cancel])⟩
lemma lja {K₁ K₂ Q : Type}
    [AddCommGroup K₁] [Module Rᵐᵒᵖ K₁] [AddCommGroup K₂] [Module Rᵐᵒᵖ K₂]
    [AddCommGroup Q] [Module Rᵐᵒᵖ Q]
    (p₁ p₂ : IdemMat R)
    (h1 : RightSES R K₁ (lj p₁) Q) (h2 : RightSES R K₂ (lj p₂) Q) :
    Nonempty ((K₁ × lj p₂) ≃ₗ[Rᵐᵒᵖ] (K₂ × lj p₁)) := by
  rcases h1.exists_maps with ⟨i₁, π₁, hi₁, hπ₁, hex₁⟩
  rcases h2.exists_maps with ⟨i₂, π₂, hi₂, hπ₂, hex₂⟩
  let PB : Submodule Rᵐᵒᵖ (lj p₁ × lj p₂) :=
    LinearMap.ker (π₁.comp (LinearMap.fst Rᵐᵒᵖ _ _) - π₂.comp (LinearMap.snd Rᵐᵒᵖ _ _))
  have hses1 : RightSES R K₁ PB (lj p₂) := ⟨⟨
    { toFun := fun k => ⟨(i₁ k, 0), by
        have hk : π₁ (i₁ k) = 0 := LinearMap.mem_ker.mp (hex₁ ▸ ⟨k, rfl⟩)
        simp [PB, hk]⟩
      map_add' := fun _ _ => Subtype.ext (by simp)
      map_smul' := fun _ _ => Subtype.ext (by simp) },
    (LinearMap.snd Rᵐᵒᵖ _ _).comp PB.subtype,
    fun _ _ hab => hi₁ (congrArg (fun z : PB => z.1.1) hab),
    fun y => by
      obtain ⟨x, hx⟩ := hπ₁ (π₂ y)
      exact ⟨⟨(x, y), by simp [PB, hx]⟩, rfl⟩,
    by
      ext z
      refine ⟨?_, fun hz => ?_⟩
      · rintro ⟨k, rfl⟩; rfl
      · change z.1.2 = 0 at hz
        have hmem : π₁ z.1.1 - π₂ z.1.2 = 0 := z.2
        rw [hz, map_zero, sub_zero] at hmem
        obtain ⟨k, hk⟩ := hex₁.symm ▸ (show z.1.1 ∈ LinearMap.ker π₁ from hmem)
        exact ⟨k, Subtype.ext (Prod.ext hk hz.symm)⟩⟩⟩
  have hses2 : RightSES R K₂ PB (lj p₁) := ⟨⟨
    { toFun := fun k => ⟨(0, i₂ k), by
        have hk : π₂ (i₂ k) = 0 := LinearMap.mem_ker.mp (hex₂ ▸ ⟨k, rfl⟩)
        simp [PB, hk]⟩
      map_add' := fun _ _ => Subtype.ext (by simp)
      map_smul' := fun _ _ => Subtype.ext (by simp) },
    (LinearMap.fst Rᵐᵒᵖ _ _).comp PB.subtype,
    fun _ _ hab => hi₂ (congrArg (fun z : PB => z.1.2) hab),
    fun x => by
      obtain ⟨y, hy⟩ := hπ₂ (π₁ x)
      exact ⟨⟨(x, y), by simp [PB, hy]⟩, rfl⟩,
    by
      ext z
      refine ⟨?_, fun hz => ?_⟩
      · rintro ⟨k, rfl⟩; rfl
      · change z.1.1 = 0 at hz
        have hmem : π₁ z.1.1 - π₂ z.1.2 = 0 := z.2
        rw [hz, map_zero, zero_sub, neg_eq_zero] at hmem
        obtain ⟨k, hk⟩ := hex₂.symm ▸ (show z.1.2 ∈ LinearMap.ker π₂ from hmem)
        exact ⟨k, Subtype.ext (Prod.ext hz.symm hk)⟩⟩⟩
  obtain ⟨e₁⟩ := lf6 p₂ hses1
  obtain ⟨e₂⟩ := lf6 p₁ hses2
  exact ⟨e₁.symm.trans e₂⟩
def lao (H : AddSubgroup (K0 R)) (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M] : Prop :=
  ∃ (q₀ q₁ q₂ : IdemMat R) (K : Type) (instG : AddCommGroup K) (instM : Module Rᵐᵒᵖ K),
    letI := instG
    letI := instM
    ln q₀ ∈ H ∧ ln q₁ ∈ H ∧ ln q₂ ∈ H ∧ RightSES R K (lj q₀) M ∧ RightSES R (lj q₂) (lj q₁) K
lemma lcm (H : AddSubgroup (K0 R)) {M : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (q₀ q₁ : IdemMat R) (h0 : ln q₀ ∈ H) (h1 : ln q₁ ∈ H)
    (hses : RightSES R (lj q₁) (lj q₀) M) :
    lao H M :=
  ⟨q₀, q₁, lcs R, lj q₁, inferInstance, inferInstance, h0, h1,
    by rw [lex]; exact H.zero_mem, hses,
    ⟨⟨0, LinearMap.id, fun _ _ _ => Subtype.ext (funext fun i => i.elim0), Function.surjective_id,
      by
        ext x
        simp only [LinearMap.mem_range, LinearMap.zero_apply, LinearMap.mem_ker,
          LinearMap.id_apply]
        exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩⟩⟩⟩
lemma ldr (H : AddSubgroup (K0 R)) (M : Type)
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [Subsingleton M] :
    lao H M :=
  lcm H (lcs R) (lcs R)
    (by rw [lex]; exact H.zero_mem)
    (by rw [lex]; exact H.zero_mem)
    ⟨⟨LinearMap.id, 0, Function.injective_id, fun y => ⟨0, Subsingleton.elim _ y⟩,
      by
        ext x
        have hx : x = 0 := Subtype.ext (funext fun i => i.elim0)
        subst hx
        simp⟩⟩
lemma lds {H : AddSubgroup (K0 R)} {M N : Type}
    [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
    (e : M ≃ₗ[Rᵐᵒᵖ] N) (hM : lao H M) : lao H N := by
  rcases hM with ⟨q₀, q₁, q₂, K, iG, iM, h0, h1, h2, hses0, hses1⟩
  let _ := iG; let _ := iM
  rcases hses0.exists_maps with ⟨ι, π, hι, hπ, hex⟩
  refine ⟨q₀, q₁, q₂, K, iG, iM, h0, h1, h2, ⟨⟨ι, e.toLinearMap.comp π, hι,
    e.surjective.comp hπ, ?_⟩⟩, hses1⟩
  rw [hex]
  ext x
  simp
lemma ll6 {H : AddSubgroup (K0 R)} {A B C : Type}
    [AddCommGroup A] [Module Rᵐᵒᵖ A] [AddCommGroup B] [Module Rᵐᵒᵖ B]
    [AddCommGroup C] [Module Rᵐᵒᵖ C]
    (hses : RightSES R A B C) (hA : lao H A) (hC : lao H C) :
    lao H B := by
  rcases hses.exists_maps with ⟨f, g, hf, hg, hfg⟩
  rcases hA with ⟨a₀, a₁, a₂, KA, iGA, iMA, ha0, ha1, ha2, hA0, hA1⟩
  rcases hC with ⟨c₀, c₁, c₂, KC, iGC, iMC, hc0, hc1, hc2, hC0, hC1⟩
  let _ := iGA; let _ := iMA; let _ := iGC; let _ := iMC
  rcases hA0.exists_maps with ⟨iA₀, πA₀, hiA₀, hπA₀, hexA₀⟩
  rcases hA1.exists_maps with ⟨iA₁, πA₁, hiA₁, hπA₁, hexA₁⟩
  rcases hC0.exists_maps with ⟨iC₀, πC₀, hiC₀, hπC₀, hexC₀⟩
  rcases hC1.exists_maps with ⟨iC₁, πC₁, hiC₁, hπC₁, hexC₁⟩
  obtain ⟨sC₀, hsC₀⟩ := lc6 c₀ g hg πC₀
  let πB₀ : (lj a₀ × lj c₀) →ₗ[Rᵐᵒᵖ] B := (f.comp πA₀).coprod sC₀
  have hπB₀ : Function.Surjective πB₀ := fun b => by
    obtain ⟨zc, hzc⟩ := hπC₀ (g b)
    have hdiff : b - sC₀ zc ∈ LinearMap.range f := by
      rw [hfg, LinearMap.mem_ker, map_sub]
      have h1 : g (sC₀ zc) = πC₀ zc := DFunLike.congr_fun hsC₀ zc
      rw [h1, hzc, sub_self]
    obtain ⟨a, ha⟩ := hdiff
    obtain ⟨za, hza⟩ := hπA₀ a
    exact ⟨(za, zc), by simp [πB₀, hza, ha]⟩
  let KB := LinearMap.ker πB₀
  have hgp : ∀ z : lj a₀ × lj c₀, g (πB₀ z) = πC₀ z.2 := fun z => by
    change g (f (πA₀ z.1) + sC₀ z.2) = πC₀ z.2
    have h0 : g (f (πA₀ z.1)) = 0 := LinearMap.mem_ker.mp (hfg ▸ ⟨πA₀ z.1, rfl⟩)
    have h1 : g (sC₀ z.2) = πC₀ z.2 := DFunLike.congr_fun hsC₀ z.2
    rw [map_add, h0, zero_add, h1]
  have hKmem : ∀ z : KB, ∃ kc : KC, iC₀ kc = z.1.2 := fun z => by
    change z.1.2 ∈ LinearMap.range iC₀
    rw [hexC₀, LinearMap.mem_ker]
    have hz : πB₀ z.1 = 0 := z.2
    rw [← hgp z.1, hz, map_zero]
  let iK : KA →ₗ[Rᵐᵒᵖ] KB :=
    { toFun := fun ka => ⟨(iA₀ ka, 0), by
        have hk : πA₀ (iA₀ ka) = 0 := LinearMap.mem_ker.mp (hexA₀ ▸ ⟨ka, rfl⟩)
        change f (πA₀ (iA₀ ka)) + sC₀ 0 = 0
        rw [hk, map_zero, map_zero, add_zero]⟩
      map_add' := fun _ _ => Subtype.ext (by simp)
      map_smul' := fun _ _ => Subtype.ext (by simp) }
  let πK : KB →ₗ[Rᵐᵒᵖ] KC :=
    { toFun := fun z => (hKmem z).choose
      map_add' := fun x y => hiC₀ <| by
        rw [map_add, (hKmem (x + y)).choose_spec, (hKmem x).choose_spec, (hKmem y).choose_spec]
        rfl
      map_smul' := fun r x => hiC₀ <| by
        rw [map_smul, (hKmem (r • x)).choose_spec, (hKmem x).choose_spec]; rfl }
  have hkerK : ∀ z : KB, πK z = 0 → ∃ ka : KA, iK ka = z := fun z hkc => by
    have h2z : z.1.2 = 0 := by
      rw [← (hKmem z).choose_spec]
      change iC₀ (πK z) = 0
      rw [hkc, map_zero]
    have h1k : z.1.1 ∈ LinearMap.range iA₀ := by
      rw [hexA₀, LinearMap.mem_ker]
      apply hf
      have hz : f (πA₀ z.1.1) + sC₀ z.1.2 = 0 := z.2
      rw [h2z, map_zero, add_zero] at hz
      rw [hz, map_zero]
    obtain ⟨ka, hka⟩ := h1k
    exact ⟨ka, Subtype.ext (Prod.ext hka h2z.symm)⟩
  have hπK : Function.Surjective πK := fun kc => by
    have h0 : g (sC₀ (iC₀ kc)) = 0 := by
      have h1 : g (sC₀ (iC₀ kc)) = πC₀ (iC₀ kc) := DFunLike.congr_fun hsC₀ (iC₀ kc)
      rw [h1]
      exact LinearMap.mem_ker.mp (hexC₀ ▸ ⟨kc, rfl⟩)
    obtain ⟨a, ha⟩ := hfg.symm ▸ (show sC₀ (iC₀ kc) ∈ LinearMap.ker g from h0)
    obtain ⟨za, hza⟩ := hπA₀ (-a)
    have hmem' : (za, iC₀ kc) ∈ KB := by
      change f (πA₀ za) + sC₀ (iC₀ kc) = 0
      rw [hza, map_neg, ha, neg_add_cancel]
    exact ⟨⟨(za, iC₀ kc), hmem'⟩, hiC₀ (hKmem ⟨(za, iC₀ kc), hmem'⟩).choose_spec⟩
  obtain ⟨sC₁, hsC₁⟩ := @lc6 R _ c₁ KB KC _ _ iGC iMC πK hπK πC₁
  have hsC₁_eq : ∀ w : lj c₁, πK (sC₁ w) = πC₁ w := fun w => DFunLike.congr_fun hsC₁ w
  let πB₁ : (lj a₁ × lj c₁) →ₗ[Rᵐᵒᵖ] KB := (iK.comp πA₁).coprod sC₁
  have hπK_neg : ∀ z : KB, πK (-z) = -πK z := fun z =>
    eq_neg_of_add_eq_zero_left
      (by rw [← πK.map_add, show -z + z = (0 : KB) from neg_add_cancel z, πK.map_zero])
  have hπB₁ : Function.Surjective πB₁ := fun z => by
    obtain ⟨wc, hwc⟩ := hπC₁ (πK z)
    have hkc : πK (z - sC₁ wc) = 0 := by
      rw [show z - sC₁ wc = z + -sC₁ wc from sub_eq_add_neg z _, πK.map_add, hπK_neg,
        hsC₁_eq wc, hwc, add_neg_cancel]
    obtain ⟨ka, hka⟩ := hkerK (z - sC₁ wc) hkc
    obtain ⟨wa, hwa⟩ := hπA₁ ka
    refine ⟨(wa, wc), ?_⟩
    change iK (πA₁ wa) + sC₁ wc = z
    rw [hwa, hka]; exact sub_add_cancel z (sC₁ wc)
  have hlift : ∀ u : lj c₂, ∃ ka : KA, iK ka = -sC₁ (iC₁ u) := fun u =>
    hkerK (-sC₁ (iC₁ u)) <| by
      rw [hπK_neg, neg_eq_zero, hsC₁_eq (iC₁ u)]
      exact LinearMap.mem_ker.mp (hexC₁ ▸ ⟨u, rfl⟩)
  let α : lj c₂ →ₗ[Rᵐᵒᵖ] KA :=
    { toFun := fun u => (hlift u).choose
      map_add' := fun u v => hiA₀ <| by
        have hu : iA₀ (hlift u).choose = -(sC₁ (iC₁ u)).1.1 :=
          congrArg (fun z : KB => z.1.1) (hlift u).choose_spec
        have hv : iA₀ (hlift v).choose = -(sC₁ (iC₁ v)).1.1 :=
          congrArg (fun z : KB => z.1.1) (hlift v).choose_spec
        have huv : iA₀ (hlift (u + v)).choose = -(sC₁ (iC₁ (u + v))).1.1 :=
          congrArg (fun z : KB => z.1.1) (hlift (u + v)).choose_spec
        rw [iA₀.map_add, huv, hu, hv]
        have hadd : (sC₁ (iC₁ (u + v))).1.1 = (sC₁ (iC₁ u)).1.1 + (sC₁ (iC₁ v)).1.1 := by
          rw [iC₁.map_add, sC₁.map_add]; rfl
        rw [hadd]; abel
      map_smul' := fun r u => hiA₀ <| by
        have hu : iA₀ (hlift u).choose = -(sC₁ (iC₁ u)).1.1 :=
          congrArg (fun z : KB => z.1.1) (hlift u).choose_spec
        have hru : iA₀ (hlift (r • u)).choose = -(sC₁ (iC₁ (r • u))).1.1 :=
          congrArg (fun z : KB => z.1.1) (hlift (r • u)).choose_spec
        change iA₀ (hlift (r • u)).choose = iA₀ (r • (hlift u).choose)
        rw [hru, iA₀.map_smul, hu]
        have hsm : (sC₁ (iC₁ (r • u))).1.1 = r • (sC₁ (iC₁ u)).1.1 := by
          rw [iC₁.map_smul, sC₁.map_smul]; rfl
        rw [hsm]; exact (smul_neg r (sC₁ (iC₁ u)).1.1).symm }
  obtain ⟨β, hβ⟩ := @lc6 R _ c₂ (lj a₁) KA _ _ iGA iMA πA₁ hπA₁ α
  have hβ_eq : ∀ u : lj c₂, iK (πA₁ (β u)) + sC₁ (iC₁ u) = 0 := fun u => by
    have h1 : πA₁ (β u) = (hlift u).choose := DFunLike.congr_fun hβ u
    rw [h1, (hlift u).choose_spec]; exact neg_add_cancel (sC₁ (iC₁ u))
  let jB₁ : (lj a₂ × lj c₂) →ₗ[Rᵐᵒᵖ] (lj a₁ × lj c₁) :=
    { toFun := fun u => (iA₁ u.1 + β u.2, iC₁ u.2)
      map_add' := fun u v => by ext <;> simp [add_add_add_comm]
      map_smul' := fun r u => by ext <;> simp }
  have hjB₁_inj : Function.Injective jB₁ := fun u v huv => by
    have h2 : u.2 = v.2 := hiC₁ (congrArg Prod.snd huv)
    have h1' : iA₁ u.1 + β u.2 = iA₁ v.1 + β v.2 := congrArg Prod.fst huv
    rw [h2, add_left_inj] at h1'
    exact Prod.ext (hiA₁ h1') h2
  have hjB₁_ex : LinearMap.range jB₁ = LinearMap.ker πB₁ := by
    ext w
    refine ⟨?_, fun hw => ?_⟩
    · rintro ⟨u, rfl⟩
      change iK (πA₁ (iA₁ u.1 + β u.2)) + sC₁ (iC₁ u.2) = 0
      have h0 : πA₁ (iA₁ u.1) = 0 := LinearMap.mem_ker.mp (hexA₁ ▸ ⟨u.1, rfl⟩)
      rw [πA₁.map_add, h0, zero_add, hβ_eq]
    · change iK (πA₁ w.1) + sC₁ w.2 = 0 at hw
      have hwc : πC₁ w.2 = 0 := by
        have h := congrArg πK hw
        have hik0 : πK (iK (πA₁ w.1)) = 0 :=
          hiC₀ ((hKmem (iK (πA₁ w.1))).choose_spec.trans iC₀.map_zero.symm)
        rw [πK.map_add, πK.map_zero, hik0, zero_add, hsC₁_eq w.2] at h
        exact h
      obtain ⟨uc, huc⟩ := hexC₁.symm ▸ (show w.2 ∈ LinearMap.ker πC₁ from hwc)
      have hwa : πA₁ (w.1 - β uc) = 0 := by
        apply hiA₀
        have hdiff : iK (πA₁ (w.1 - β uc)) = 0 := by
          have hw' : iK (πA₁ w.1) + sC₁ (iC₁ uc) = 0 := by rwa [huc]
          have heq1 : iK (πA₁ w.1) = iK (πA₁ (β uc)) :=
            (eq_neg_of_add_eq_zero_left hw').trans (eq_neg_of_add_eq_zero_left (hβ_eq uc)).symm
          have hadd : iK (πA₁ (w.1 - β uc)) + iK (πA₁ (β uc)) = iK (πA₁ w.1) := by
            rw [← iK.map_add, ← πA₁.map_add, sub_add_cancel]
          exact add_right_cancel (hadd.trans (heq1.trans (zero_add _).symm))
        exact (congrArg (fun z : KB => z.1.1) hdiff).trans iA₀.map_zero.symm
      obtain ⟨ua, hua⟩ := hexA₁.symm ▸ (show w.1 - β uc ∈ LinearMap.ker πA₁ from hwa)
      exact ⟨(ua, uc), Prod.ext (by change iA₁ ua + β uc = w.1; rw [hua, sub_add_cancel]) huc⟩
  let e0 := lcc a₀ c₀
  let e1 := lcc a₁ c₁
  let e2 := lcc a₂ c₂
  refine ⟨l5 a₀ c₀, l5 a₁ c₁, l5 a₂ c₂, KB, inferInstance, inferInstance,
    by rw [lbw]; exact H.add_mem ha0 hc0,
    by rw [lbw]; exact H.add_mem ha1 hc1,
    by rw [lbw]; exact H.add_mem ha2 hc2,
    ⟨⟨e0.symm.toLinearMap.comp KB.subtype, πB₀.comp e0.toLinearMap,
      e0.symm.injective.comp Subtype.val_injective, hπB₀.comp e0.surjective, ?_⟩⟩,
    ⟨⟨e1.symm.toLinearMap.comp (jB₁.comp e2.toLinearMap), πB₁.comp e1.toLinearMap,
      e1.symm.injective.comp (hjB₁_inj.comp e2.injective), hπB₁.comp e1.surjective, ?_⟩⟩⟩
  · ext x
    refine ⟨?_, fun hx => ⟨⟨e0 x, hx⟩, by simp⟩⟩
    rintro ⟨z, rfl⟩
    simp
  · ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨u, rfl⟩
      have h : jB₁ (e2 u) ∈ LinearMap.ker πB₁ := hjB₁_ex ▸ ⟨e2 u, rfl⟩
      simpa using h
    · have h : e1 x ∈ LinearMap.range jB₁ := hjB₁_ex.symm ▸ hx
      rcases h with ⟨u, hu⟩
      exact ⟨e2.symm u, by simp [hu]⟩
lemma lde {H : AddSubgroup (K0 R)} {M : Type}
    [AddCommGroup M] [Module Rᵐᵒᵖ M] (N : Submodule Rᵐᵒᵖ M)
    (hN : lao H N) (hQ : lao H (M ⧸ N)) : lao H M :=
  ll6
    ⟨⟨N.subtype, N.mkQ, Subtype.val_injective, Submodule.mkQ_surjective N,
      by rw [Submodule.range_subtype, Submodule.ker_mkQ]⟩⟩
    hN hQ
lemma ljy {H : AddSubgroup (K0 R)} {M : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (f p : IdemMat R) (hf : ln f ∈ H) (hses : RightSES R (lj f) (lj p) M)
    (hM : lao H M) : ln p ∈ H := by
  rcases hM with ⟨q₀, q₁, q₂, K, iG, iM, hq0, hq1, hq2, hses0, hses1⟩
  let _ := iG; let _ := iM
  obtain ⟨eA⟩ := lja p q₀ hses hses0
  rcases hses1.exists_maps with ⟨i₁, π₁, hi₁, hπ₁, hex₁⟩
  let eFQ := lcc f q₀
  let eQP := lcc q₁ p
  have hsplit : RightSES R (lj q₂) (lj (l5 q₁ p)) (lj (l5 f q₀)) := ⟨⟨
    eQP.symm.toLinearMap.comp ((LinearMap.inl Rᵐᵒᵖ _ _).comp i₁),
    eFQ.symm.toLinearMap.comp (eA.symm.toLinearMap.comp
      ((π₁.prodMap LinearMap.id).comp eQP.toLinearMap)),
    eQP.symm.injective.comp (LinearMap.inl_injective.comp hi₁),
    eFQ.symm.surjective.comp (eA.symm.surjective.comp
      ((hπ₁.prodMap Function.surjective_id).comp eQP.surjective)),
    by
      ext x
      simp only [LinearMap.mem_range, LinearMap.coe_comp, Function.comp_apply,
        LinearMap.mem_ker, LinearEquiv.coe_coe, map_eq_zero_iff _ eFQ.symm.injective,
        map_eq_zero_iff _ eA.symm.injective, LinearMap.prodMap_apply, LinearMap.id_apply,
        Prod.mk_eq_zero]
      refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
      · rintro ⟨z, rfl⟩
        simp only [LinearEquiv.apply_symm_apply, LinearMap.inl_apply, and_true]
        exact LinearMap.mem_ker.mp (hex₁ ▸ ⟨z, rfl⟩)
      · obtain ⟨z, hz⟩ := hex₁.symm ▸ (show (eQP x).1 ∈ LinearMap.ker π₁ from h1)
        refine ⟨z, eQP.injective ?_⟩
        rw [LinearEquiv.apply_symm_apply]
        exact Prod.ext hz h2.symm⟩⟩
  obtain ⟨eS⟩ := lf6 (l5 f q₀) hsplit
  have hmvn : IdemMvN (l5 q₁ p) (l5 q₂ (l5 f q₀)) := lei.mpr ⟨eS.trans (lcc q₂ (l5 f q₀)).symm⟩
  have heq := lab hmvn
  rw [lbw, lbw, lbw] at heq
  have hp : ln p = (ln q₂ + (ln f + ln q₀)) - ln q₁ := eq_sub_of_add_eq' heq
  rw [hp]
  exact H.sub_mem (H.add_mem hq2 (H.add_mem hf hq0)) hq1
end K0General
section PodlesAlgebra
def xi (q : ℝ) : ℂ := (q : ℂ) ^ 2
lemma lmc {q : ℝ} (hq0 : 0 < q) : 0 < q ^ 2 := sq_pos_of_pos hq0
lemma lm7 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : q ^ 2 < 1 := by
  nlinarith
lemma la5 {q : ℝ} (hq0 : 0 < q) : xi q ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hq0.ne')
lemma ljb (q : ℝ) (k : ℤ) : xi q ^ k = ((q ^ 2 : ℝ) ^ k : ℝ) := by
  simp [xi]
lemma lbm {q : ℝ} (hq0 : 0 < q) (k : ℤ) : xi q ^ k ≠ 0 := zpow_ne_zero k (la5 hq0)
lemma lht {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {j k : ℤ}
    (h : xi q ^ j = xi q ^ k) : j = k := by
  rw [ljb, ljb] at h
  have hr : (q ^ 2 : ℝ) ^ j = (q ^ 2 : ℝ) ^ k := Complex.ofReal_injective h
  exact zpow_right_injective₀ (lmc hq0) (lm7 hq0 hq1).ne hr
lemma lct {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℤ} (hk : k ≠ 0) :
    xi q ^ k ≠ 1 := fun h =>
  hk (lht hq0 hq1 (h.trans (zpow_zero (xi q)).symm))
lemma ll3 (q : ℝ) : star (xi q) = xi q := by
  simp [xi]
abbrev len : Type := FreeAlgebra ℂ (Fin 3)
def leo : len := FreeAlgebra.ι ℂ 0
def lhu : len := FreeAlgebra.ι ℂ 1
def lfq : len := FreeAlgebra.ι ℂ 2
inductive PodlesRel (q : ℝ) : len → len → Prop
  | ab : PodlesRel q (leo * lhu) (xi q • (lhu * leo))
  | bsa : PodlesRel q (lfq * leo) (xi q • (leo * lfq))
  | bbs : PodlesRel q (lhu * lfq) (leo - leo ^ 2)
  | bsb : PodlesRel q (lfq * lhu) (xi q • leo - (xi q ^ 2) • leo ^ 2)
abbrev Podles (q : ℝ) : Type := RingQuot (PodlesRel q)
def pMk (q : ℝ) : len →ₐ[ℂ] Podles q := RingQuot.mkAlgHom ℂ (PodlesRel q)
def pA (q : ℝ) : Podles q := pMk q leo
def pB (q : ℝ) : Podles q := pMk q lhu
def pBs (q : ℝ) : Podles q := pMk q lfq
lemma led (q : ℝ) : pA q * pB q = xi q • (pB q * pA q) := by
  change pMk q leo * pMk q lhu = xi q • (pMk q lhu * pMk q leo)
  rw [← map_mul, ← map_mul, ← map_smul]
  exact RingQuot.mkAlgHom_rel ℂ PodlesRel.ab
lemma lfd (q : ℝ) : pBs q * pA q = xi q • (pA q * pBs q) := by
  change pMk q lfq * pMk q leo = xi q • (pMk q leo * pMk q lfq)
  rw [← map_mul, ← map_mul, ← map_smul]
  exact RingQuot.mkAlgHom_rel ℂ PodlesRel.bsa
lemma lep (q : ℝ) : pB q * pBs q = pA q - pA q ^ 2 := by
  change pMk q lhu * pMk q lfq = pMk q leo - pMk q leo ^ 2
  rw [← map_mul, ← map_pow, ← map_sub]
  exact RingQuot.mkAlgHom_rel ℂ PodlesRel.bbs
lemma lfe (q : ℝ) : pBs q * pB q = xi q • pA q - (xi q ^ 2) • pA q ^ 2 := by
  change pMk q lfq * pMk q lhu = xi q • pMk q leo - (xi q ^ 2) • pMk q leo ^ 2
  rw [← map_mul, ← map_pow, ← map_smul, ← map_smul, ← map_sub]
  exact RingQuot.mkAlgHom_rel ℂ PodlesRel.bsb
lemma lm2 {q : ℝ} (hq0 : 0 < q) : pA q * pBs q = (xi q)⁻¹ • (pBs q * pA q) := by
  rw [lfd, smul_smul, inv_mul_cancel₀ (la5 hq0), one_smul]
def lbb {q : ℝ} {S : Type} [Ring S] [Algebra ℂ S] (a b bs : S)
    (hab : a * b = xi q • (b * a))
    (hbsa : bs * a = xi q • (a * bs))
    (hbbs : b * bs = a - a ^ 2)
    (hbsb : bs * b = xi q • a - (xi q ^ 2) • a ^ 2) :
    Podles q →ₐ[ℂ] S :=
  RingQuot.liftAlgHom ℂ
    ⟨FreeAlgebra.lift ℂ ![a, b, bs], by
      intro x y hxy
      cases hxy with
      | ab => simpa [leo, lhu] using hab
      | bsa => simpa [leo, lfq] using hbsa
      | bbs => simpa [leo, lhu, lfq] using hbbs
      | bsb => simpa [leo, lhu, lfq] using hbsb⟩
lemma lai {q : ℝ} {S : Type} [Ring S] [Algebra ℂ S] (a b bs : S)
    (h1 : a * b = xi q • (b * a)) (h2 : bs * a = xi q • (a * bs))
    (h3 : b * bs = a - a ^ 2) (h4 : bs * b = xi q • a - (xi q ^ 2) • a ^ 2) :
    lbb a b bs h1 h2 h3 h4 (pA q) = a := by
  change (RingQuot.liftAlgHom ℂ _) (RingQuot.mkAlgHom ℂ (PodlesRel q) leo) = a
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp [leo]
lemma laa {q : ℝ} {S : Type} [Ring S] [Algebra ℂ S] (a b bs : S)
    (h1 : a * b = xi q • (b * a)) (h2 : bs * a = xi q • (a * bs))
    (h3 : b * bs = a - a ^ 2) (h4 : bs * b = xi q • a - (xi q ^ 2) • a ^ 2) :
    lbb a b bs h1 h2 h3 h4 (pB q) = b := by
  change (RingQuot.liftAlgHom ℂ _) (RingQuot.mkAlgHom ℂ (PodlesRel q) lhu) = b
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp [lhu]
lemma la9 {q : ℝ} {S : Type} [Ring S] [Algebra ℂ S] (a b bs : S)
    (h1 : a * b = xi q • (b * a)) (h2 : bs * a = xi q • (a * bs))
    (h3 : b * bs = a - a ^ 2) (h4 : bs * b = xi q • a - (xi q ^ 2) • a ^ 2) :
    lbb a b bs h1 h2 h3 h4 (pBs q) = bs := by
  change (RingQuot.liftAlgHom ℂ _) (RingQuot.mkAlgHom ℂ (PodlesRel q) lfq) = bs
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp [lfq]
lemma lfr {q : ℝ} {S : Type} [Ring S] [Algebra ℂ S]
    {φ ψ : Podles q →ₐ[ℂ] S}
    (hA : φ (pA q) = ψ (pA q)) (hB : φ (pB q) = ψ (pB q)) (hBs : φ (pBs q) = ψ (pBs q)) :
    φ = ψ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  ext i
  fin_cases i
  · exact hA
  · exact hB
  · exact hBs
lemma lhb {q : ℝ} {S : Type} [Ring S]
    {φ ψ : Podles q →+* S}
    (hC : ∀ c : ℂ, φ (algebraMap ℂ (Podles q) c) = ψ (algebraMap ℂ (Podles q) c))
    (hA : φ (pA q) = ψ (pA q)) (hB : φ (pB q) = ψ (pB q)) (hBs : φ (pBs q) = ψ (pBs q)) :
    φ = ψ := by
  have hmk : ∀ z : len, RingQuot.mkRingHom (PodlesRel q) z = pMk q z := fun z => by
    change RingQuot.mkRingHom (PodlesRel q) z = RingQuot.mkAlgHom ℂ (PodlesRel q) z
    exact (RingQuot.mkAlgHom_coe ℂ (PodlesRel q) ▸ rfl)
  apply RingQuot.ringQuot_ext
  ext z
  simp only [RingHom.coe_comp, Function.comp_apply, hmk]
  induction z using FreeAlgebra.induction with
  | grade0 c =>
    have hc : pMk q (algebraMap ℂ len c) = algebraMap ℂ (Podles q) c := (pMk q).commutes c
    rw [hc]; exact hC c
  | grade1 i =>
    fin_cases i
    · exact hA
    · exact hB
    · exact hBs
  | add x y hx hy => simp [map_add, hx, hy]
  | mul x y hx hy => simp [map_mul, hx, hy]
structure ConjOp (S : Type) where
  val : S
section ConjOpInst
variable {S : Type} [Ring S]
def lly (S : Type) [Ring S] : ConjOp S ≃ Sᵐᵒᵖ where
  toFun x := op x.val
  invFun y := ⟨y.unop⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl
instance instRingConjOp : Ring (ConjOp S) := (lly S).ring
lemma lbr {x y : ConjOp S} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg ConjOp.mk h
def llt (S : Type) [Ring S] [Algebra ℂ S] : ℂ →+* ConjOp S where
  toFun c := ⟨algebraMap ℂ S (star c)⟩
  map_one' := lbr (by change algebraMap ℂ S (star 1) = 1; rw [star_one, map_one])
  map_zero' := lbr (by change algebraMap ℂ S (star 0) = 0; rw [star_zero, map_zero])
  map_add' a b := lbr (by
    change algebraMap ℂ S (star (a + b)) = algebraMap ℂ S (star a) + algebraMap ℂ S (star b)
    rw [star_add, map_add])
  map_mul' a b := lbr (by
    change algebraMap ℂ S (star (a * b)) = algebraMap ℂ S (star b) * algebraMap ℂ S (star a)
    rw [star_mul, map_mul])
instance instAlgebraConjOp [Algebra ℂ S] : Algebra ℂ (ConjOp S) where
  algebraMap := llt S
  smul c x := ⟨star c • x.val⟩
  commutes' c x := congrArg ConjOp.mk (Algebra.commutes (star c) x.val).symm
  smul_def' c x := congrArg ConjOp.mk <| by
    change star c • x.val = x.val * algebraMap ℂ S (star c)
    rw [Algebra.smul_def, Algebra.commutes]
end ConjOpInst
def lg (q : ℝ) : Podles q →+* ConjOp (Podles q) :=
  (lbb (q := q) (S := ConjOp (Podles q)) ⟨pA q⟩ ⟨pBs q⟩ ⟨pB q⟩
    (congrArg ConjOp.mk <| by
      change pBs q * pA q = star (xi q) • (pA q * pBs q)
      rw [lfd, ll3])
    (congrArg ConjOp.mk <| by
      change pA q * pB q = star (xi q) • (pB q * pA q)
      rw [led, ll3])
    (congrArg ConjOp.mk <| by
      change pB q * pBs q = pA q - pA q ^ 2
      exact lep q)
    (congrArg ConjOp.mk <| by
      change pBs q * pB q = star (xi q) • pA q - star (xi q ^ 2) • pA q ^ 2
      rw [lfe, star_pow, ll3])).toRingHom
lemma lg9 (q : ℝ) : (lg q (pA q)).val = pA q :=
  congrArg ConjOp.val (lai (q := q) (S := ConjOp (Podles q))
    ⟨pA q⟩ ⟨pBs q⟩ ⟨pB q⟩ _ _ _ _)
lemma lga (q : ℝ) : (lg q (pB q)).val = pBs q :=
  congrArg ConjOp.val (laa (q := q) (S := ConjOp (Podles q))
    ⟨pA q⟩ ⟨pBs q⟩ ⟨pB q⟩ _ _ _ _)
lemma lfs (q : ℝ) : (lg q (pBs q)).val = pB q :=
  congrArg ConjOp.val (la9 (q := q) (S := ConjOp (Podles q))
    ⟨pA q⟩ ⟨pBs q⟩ ⟨pB q⟩ _ _ _ _)
lemma lcp (q : ℝ) (c : ℂ) :
    (lg q (algebraMap ℂ (Podles q) c)).val = algebraMap ℂ (Podles q) (star c) :=
  congrArg ConjOp.val ((lbb (q := q) (S := ConjOp (Podles q))
    ⟨pA q⟩ ⟨pBs q⟩ ⟨pB q⟩ _ _ _ _).commutes c)
lemma ljn (q : ℝ) (x : Podles q) :
    (lg q (lg q x).val).val = x := by
  let dbl : Podles q →+* Podles q :=
    { toFun := fun y => (lg q (lg q y).val).val
      map_one' := by
        have h1 : (lg q 1).val = 1 := congrArg ConjOp.val (map_one (lg q))
        change (lg q (lg q 1).val).val = 1
        rw [h1]; exact congrArg ConjOp.val (map_one (lg q))
      map_zero' := by
        have h1 : (lg q 0).val = 0 := congrArg ConjOp.val (map_zero (lg q))
        change (lg q (lg q 0).val).val = 0
        rw [h1]; exact congrArg ConjOp.val (map_zero (lg q))
      map_add' := fun a b => by
        have h1 : (lg q (a + b)).val = (lg q a).val + (lg q b).val :=
          congrArg ConjOp.val (map_add (lg q) a b)
        change (lg q (lg q (a + b)).val).val = _
        rw [h1]
        exact congrArg ConjOp.val
          (map_add (lg q) (lg q a).val (lg q b).val)
      map_mul' := fun a b => by
        have h1 : (lg q (a * b)).val = (lg q b).val * (lg q a).val :=
          congrArg ConjOp.val (map_mul (lg q) a b)
        change (lg q (lg q (a * b)).val).val = _
        rw [h1]
        exact congrArg ConjOp.val
          (map_mul (lg q) (lg q b).val (lg q a).val) }
  have hdbl : dbl = RingHom.id (Podles q) := lhb
      (fun c => by
        show (lg q (lg q (algebraMap ℂ (Podles q) c)).val).val = algebraMap ℂ (Podles q) c
        rw [lcp, lcp, star_star])
      (by show (lg q (lg q (pA q)).val).val = pA q
          rw [lg9, lg9])
      (by show (lg q (lg q (pB q)).val).val = pB q
          rw [lga, lfs])
      (by show (lg q (lg q (pBs q)).val).val = pBs q
          rw [lfs, lga])
  exact DFunLike.congr_fun hdbl x
instance instStarRingPodles (q : ℝ) : StarRing (Podles q) where
  star x := (lg q x).val
  star_involutive := ljn q
  star_mul x y := congrArg ConjOp.val (map_mul (lg q) x y)
  star_add x y := congrArg ConjOp.val (map_add (lg q) x y)
instance instStarModulePodles (q : ℝ) : StarModule ℂ (Podles q) where
  star_smul c x := by
    rw [Algebra.smul_def, star_mul]
    change (lg q x).val * (lg q (algebraMap ℂ (Podles q) c)).val = _
    rw [lcp, ← Algebra.commutes, ← Algebra.smul_def]
    rfl
lemma llu (q : ℝ) : star (pA q) = pA q := lg9 q
lemma lgl (q : ℝ) : star (pB q) = pBs q := lga q
lemma lma (q : ℝ) : star (pBs q) = pB q := lfs q
def ldf {q : ℝ} {S : Type} [Ring S] [StarRing S] [Algebra ℂ S] [StarModule ℂ S]
    (a b : S) (ha : star a = a)
    (hab : a * b = ((q : ℂ) ^ 2) • (b * a))
    (hbbs : b * star b = a - a ^ 2)
    (hbsb : star b * b = ((q : ℂ) ^ 2) • a - ((q : ℂ) ^ 4) • a ^ 2) :
    { φ : Podles q →⋆ₐ[ℂ] S // φ (pA q) = a ∧ φ (pB q) = b ∧ φ (pBs q) = star b } := by
  have hbsa : star b * a = xi q • (a * star b) := by
    have h := congrArg star hab
    rw [star_mul, star_smul, star_mul, ha] at h
    simpa [xi, ll3] using h
  have hbsb' : star b * b = xi q • a - (xi q ^ 2) • a ^ 2 := by
    have h4 : xi q ^ 2 = (q : ℂ) ^ 4 := by simp [xi]; ring
    rw [h4]; exact hbsb
  let φ : Podles q →ₐ[ℂ] S := lbb a b (star b) hab hbsa hbbs hbsb'
  have hφA : φ (pA q) = a := lai a b (star b) hab hbsa hbbs hbsb'
  have hφB : φ (pB q) = b := laa a b (star b) hab hbsa hbbs hbsb'
  have hφBs : φ (pBs q) = star b := la9 a b (star b) hab hbsa hbbs hbsb'
  refine ⟨{ φ with map_star' := fun x => ?_ }, hφA, hφB, hφBs⟩
  let lhs : Podles q →+* ConjOp S :=
    { toFun := fun y => ⟨φ (star y)⟩
      map_one' := lbr (by change φ (star 1) = 1; rw [star_one, map_one])
      map_zero' := lbr (by change φ (star 0) = 0; rw [star_zero, map_zero])
      map_add' := fun u v => lbr (by
        change φ (star (u + v)) = φ (star u) + φ (star v); rw [star_add, map_add])
      map_mul' := fun u v => lbr (by
        change φ (star (u * v)) = φ (star v) * φ (star u); rw [star_mul, map_mul]) }
  let rhs : Podles q →+* ConjOp S :=
    { toFun := fun y => ⟨star (φ y)⟩
      map_one' := lbr (by change star (φ 1) = 1; rw [map_one, star_one])
      map_zero' := lbr (by change star (φ 0) = 0; rw [map_zero, star_zero])
      map_add' := fun u v => lbr (by
        change star (φ (u + v)) = star (φ u) + star (φ v); rw [map_add, star_add])
      map_mul' := fun u v => lbr (by
        change star (φ (u * v)) = star (φ v) * star (φ u); rw [map_mul, star_mul]) }
  have heq : lhs = rhs := lhb
      (fun c => lbr <| by
        show φ (star (algebraMap ℂ (Podles q) c)) = star (φ (algebraMap ℂ (Podles q) c))
        have hsc : star (algebraMap ℂ (Podles q) c) = algebraMap ℂ (Podles q) (star c) := lcp q c
        rw [hsc, φ.commutes, φ.commutes, algebraMap_eq_smul_one,
          algebraMap_eq_smul_one, star_smul, star_one])
      (lbr <| by show φ (star (pA q)) = star (φ (pA q)); rw [llu, hφA, ha])
      (lbr <| by show φ (star (pB q)) = star (φ (pB q)); rw [lgl, hφBs, hφB])
      (lbr <| by
        show φ (star (pBs q)) = star (φ (pBs q)); rw [lma, hφB, hφBs, star_star])
  exact congrArg ConjOp.val (DFunLike.congr_fun heq x)
def lbx {q : ℝ} {S : Type} [Ring S] [StarRing S] [Algebra ℂ S] [StarModule ℂ S]
    (a b : S) (ha : star a = a) (hab : a * b = ((q : ℂ) ^ 2) • (b * a))
    (hbbs : b * star b = a - a ^ 2)
    (hbsb : star b * b = ((q : ℂ) ^ 2) • a - ((q : ℂ) ^ 4) • a ^ 2) :
    Podles q →⋆ₐ[ℂ] S :=
  (ldf a b ha hab hbbs hbsb).1
lemma ldg {q : ℝ} {S : Type} [Ring S] [StarRing S] [Algebra ℂ S] [StarModule ℂ S]
    (a b : S) (ha : star a = a) (hab : a * b = ((q : ℂ) ^ 2) • (b * a))
    (hbbs : b * star b = a - a ^ 2)
    (hbsb : star b * b = ((q : ℂ) ^ 2) • a - ((q : ℂ) ^ 4) • a ^ 2) :
    lbx a b ha hab hbbs hbsb (pA q) = a :=
  (ldf a b ha hab hbbs hbsb).2.1
lemma ldh {q : ℝ} {S : Type} [Ring S] [StarRing S] [Algebra ℂ S] [StarModule ℂ S]
    (a b : S) (ha : star a = a) (hab : a * b = ((q : ℂ) ^ 2) • (b * a))
    (hbbs : b * star b = a - a ^ 2)
    (hbsb : star b * b = ((q : ℂ) ^ 2) • a - ((q : ℂ) ^ 4) • a ^ 2) :
    lbx a b ha hab hbbs hbsb (pB q) = b :=
  (ldf a b ha hab hbbs hbsb).2.2.1
lemma liz {q : ℝ} {S : Type} [Ring S] [StarRing S] [Algebra ℂ S] [StarModule ℂ S]
    (a b : S) (ha : star a = a) (hab : a * b = ((q : ℂ) ^ 2) • (b * a))
    (hbbs : b * star b = a - a ^ 2)
    (hbsb : star b * b = ((q : ℂ) ^ 2) • a - ((q : ℂ) ^ 4) • a ^ 2) :
    lbx a b ha hab hbbs hbsb (pBs q) = star b :=
  (ldf a b ha hab hbbs hbsb).2.2.2
def podlesIsPodlesSphere (q : ℝ) : IsPodlesSphere q (Podles q) where
  genA := pA q
  genB := pB q
  star_genA := llu q
  genA_mul_genB := led q
  genB_mul_star := by rw [lgl]; exact lep q
  star_mul_genB := by
    rw [lgl, lfe]
    have h4 : xi q ^ 2 = (q : ℂ) ^ 4 := by simp [xi]; ring
    rw [h4]; rfl
  lift_unique S _ _ _ _ a b ha hab hbbs hbsb := by
    refine ⟨lbx a b ha hab hbbs hbsb, ⟨ldg a b ha hab hbbs hbsb, ldh a b ha hab hbbs hbsb⟩,
      fun ψ ⟨hψA, hψB⟩ => ?_⟩
    have halg : ψ.toAlgHom = (lbx a b ha hab hbbs hbsb).toAlgHom := lfr
        (hψA.trans (ldg a b ha hab hbbs hbsb).symm)
        (hψB.trans (ldh a b ha hab hbbs hbsb).symm)
        (by
          change ψ (pBs q) = lbx a b ha hab hbbs hbsb (pBs q)
          rw [← lgl, map_star, hψB, lgl, liz])
    exact StarAlgHom.ext fun x => DFunLike.congr_fun halg x
def podlesStarAlgEquiv {q : ℝ} {D : Type} [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]
    (hD : IsPodlesSphere q D) : Podles q ≃⋆ₐ[ℂ] D := by
  let toD : Podles q →⋆ₐ[ℂ] D := lbx hD.genA hD.genB hD.star_genA hD.genA_mul_genB
      hD.genB_mul_star hD.star_mul_genB
  have hex := hD.lift_unique (Podles q) (pA q) (pB q)
    (podlesIsPodlesSphere q).star_genA (podlesIsPodlesSphere q).genA_mul_genB
    (podlesIsPodlesSphere q).genB_mul_star (podlesIsPodlesSphere q).star_mul_genB
  let fromD : D →⋆ₐ[ℂ] Podles q := hex.choose
  have hfA : fromD hD.genA = pA q := hex.choose_spec.1.1
  have hfB : fromD hD.genB = pB q := hex.choose_spec.1.2
  have htA : toD (pA q) = hD.genA := ldg _ _ _ _ _ _
  have htB : toD (pB q) = hD.genB := ldh _ _ _ _ _ _
  have hL : fromD.comp toD = StarAlgHom.id ℂ (Podles q) := by
    obtain ⟨_, _, huniq⟩ := (podlesIsPodlesSphere q).lift_unique (Podles q) (pA q) (pB q)
      (podlesIsPodlesSphere q).star_genA (podlesIsPodlesSphere q).genA_mul_genB
      (podlesIsPodlesSphere q).genB_mul_star (podlesIsPodlesSphere q).star_mul_genB
    exact (huniq (fromD.comp toD) ⟨by change fromD (toD (pA q)) = _; rw [htA, hfA],
        by change fromD (toD (pB q)) = _; rw [htB, hfB]⟩).trans
      (huniq (StarAlgHom.id ℂ (Podles q)) ⟨rfl, rfl⟩).symm
  have hR : toD.comp fromD = StarAlgHom.id ℂ D := by
    obtain ⟨_, _, huniq⟩ := hD.lift_unique D hD.genA hD.genB
      hD.star_genA hD.genA_mul_genB hD.genB_mul_star hD.star_mul_genB
    exact (huniq (toD.comp fromD) ⟨by change toD (fromD hD.genA) = _; rw [hfA, htA],
        by change toD (fromD hD.genB) = _; rw [hfB, htB]⟩).trans
      (huniq (StarAlgHom.id ℂ D) ⟨rfl, rfl⟩).symm
  exact
    { toFun := toD
      invFun := fromD
      left_inv := fun x => DFunLike.congr_fun hL x
      right_inv := fun y => DFunLike.congr_fun hR y
      map_mul' := map_mul toD
      map_add' := map_add toD
      map_star' := map_star toD
      map_smul' := map_smul toD }
def lae : ℂ[X] := Polynomial.X - Polynomial.X ^ 2
lemma lhc : lae ≠ 0 := fun h => by
  have h1 := congrArg (coeff · 1) h
  simp [lae] at h1
lemma lfi (z : ℂ) : eval z lae = z - z ^ 2 := by
  simp [lae]
def lf (q : ℝ) (k : ℤ) : ℂ[X] →ₐ[ℂ] ℂ[X] := aeval ((xi q ^ k) • Polynomial.X)
lemma lcz (q : ℝ) (k : ℤ) :
    lf q k Polynomial.X = (xi q ^ k) • Polynomial.X := by
  simp [lf]
lemma lft (q : ℝ) : lf q 0 = AlgHom.id ℂ ℂ[X] := by
  apply Polynomial.algHom_ext
  simp [lf]
lemma ll7 {q : ℝ} (hq0 : 0 < q) (j k : ℤ) :
    (lf q j).comp (lf q k) = lf q (j + k) := by
  apply Polynomial.algHom_ext
  simp [lf, zpow_add₀ (la5 hq0), mul_comm, smul_smul]
lemma lbd {q : ℝ} (hq0 : 0 < q) (j k : ℤ) (f : ℂ[X]) :
    lf q j (lf q k f) = lf q (j + k) f :=
  DFunLike.congr_fun (ll7 hq0 j k) f
lemma leq (q : ℝ) (k : ℤ) (f : ℂ[X]) (z : ℂ) :
    eval z (lf q k f) = eval (xi q ^ k * z) f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n c =>
    simp [lf, Algebra.smul_def, mul_pow]
lemma ljo {q : ℝ} (hq0 : 0 < q) (k : ℤ) :
    Function.Injective (lf q k) := fun f g h => by
  have h1 := congrArg (lf q (-k)) h
  rw [lbd hq0, lbd hq0, neg_add_cancel, lft] at h1
  exact h1
lemma lcd {q : ℝ} (hq0 : 0 < q) (k : ℤ) {f : ℂ[X]} (hf : f ≠ 0) :
    lf q k f ≠ 0 := fun h =>
  hf (ljo hq0 k (h.trans (map_zero _).symm))
def lc (q : ℝ) : ℂ[X] →ₐ[ℂ] Podles q := aeval (pA q)
lemma lfu (q : ℝ) : lc q Polynomial.X = pA q := by
  simp [lc]
lemma ljk (q : ℝ) : lc q lae = pB q * pBs q := by
  simp [lc, lae, lep]
lemma ldt (q : ℝ) : lc q (lf q 1 lae) = pBs q * pB q := by
  simp [lc, lae, lf, lfe, mul_pow, Algebra.smul_def]
lemma llh (q : ℝ) (f : ℂ[X]) :
    lc q f * pB q = pB q * lc q (lf q 1 f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [add_mul, mul_add, hf, hg]
  | monomial n c =>
    have hpow : ∀ m : ℕ, pA q ^ m * pB q = pB q * ((xi q ^ m) • pA q ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        calc pA q ^ (m + 1) * pB q = pA q * (pA q ^ m * pB q) := by rw [pow_succ', mul_assoc]
          _ = (pA q * pB q) * ((xi q ^ m) • pA q ^ m) := by rw [ih, ← mul_assoc]
          _ = pB q * ((xi q ^ (m + 1)) • pA q ^ (m + 1)) := by
            rw [led, pow_succ', pow_succ']
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
              mul_comm (xi q ^ m), mul_assoc]
    have hc : lc q (Polynomial.C c) = c • (1 : Podles q) := by
      simp [lc, algebraMap_eq_smul_one]
    have hpc : lf q 1 (Polynomial.C c) = Polynomial.C c := by simp [lf]
    have hxpow : (xi q • Polynomial.X : ℂ[X]) ^ n = (xi q ^ n) • Polynomial.X ^ n := by
      rw [Algebra.smul_def, mul_pow, ← map_pow, ← Algebra.smul_def]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, lfu, hc, smul_mul_assoc,
      one_mul, smul_mul_assoc, hpow n, map_mul, hpc, map_pow, lcz, zpow_one, hxpow,
      map_mul, hc, AlgHom.map_smul_of_tower, map_pow, lfu]
    simp only [smul_mul_assoc, one_mul, mul_smul_comm, smul_smul, mul_comm c]
lemma ll8 {q : ℝ} (hq0 : 0 < q) (f : ℂ[X]) :
    lc q f * pBs q = pBs q * lc q (lf q (-1) f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [add_mul, mul_add, hf, hg]
  | monomial n c =>
    have hpow : ∀ m : ℕ, pA q ^ m * pBs q = pBs q * (((xi q)⁻¹ ^ m) • pA q ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        calc pA q ^ (m + 1) * pBs q = pA q * (pA q ^ m * pBs q) := by rw [pow_succ', mul_assoc]
          _ = (pA q * pBs q) * (((xi q)⁻¹ ^ m) • pA q ^ m) := by rw [ih, ← mul_assoc]
          _ = pBs q * (((xi q)⁻¹ ^ (m + 1)) • pA q ^ (m + 1)) := by
            rw [lm2 hq0, pow_succ', pow_succ']
            simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
              mul_comm ((xi q)⁻¹ ^ m), mul_assoc]
    have hc : lc q (Polynomial.C c) = c • (1 : Podles q) := by
      simp [lc, algebraMap_eq_smul_one]
    have hpc : lf q (-1) (Polynomial.C c) = Polynomial.C c := by simp [lf]
    have hxpow : ((xi q)⁻¹ • Polynomial.X : ℂ[X]) ^ n = ((xi q)⁻¹ ^ n) • Polynomial.X ^ n := by
      rw [Algebra.smul_def, mul_pow, ← map_pow, ← Algebra.smul_def]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, lfu, hc, smul_mul_assoc,
      one_mul, smul_mul_assoc, hpow n, map_mul, hpc, map_pow, lcz, zpow_neg_one, hxpow,
      map_mul, hc, AlgHom.map_smul_of_tower, map_pow, lfu]
    simp only [smul_mul_assoc, one_mul, mul_smul_comm, smul_smul, mul_comm c]
def la7 (q : ℝ) (d : ℤ) : Podles q := if 0 ≤ d then pB q ^ d.natAbs else pBs q ^ d.natAbs
lemma lc7 (q : ℝ) : la7 q 0 = 1 := by simp [la7]
lemma lx (q : ℝ) (m : ℕ) : la7 q (m : ℤ) = pB q ^ m := by
  simp [la7]
lemma lh (q : ℝ) (m : ℕ) : la7 q (-(m : ℤ)) = pBs q ^ m := by
  rcases m with _ | m
  · simp [la7]
  · unfold la7
    rw [if_neg (by omega), Int.natAbs_neg, Int.natAbs_natCast]
lemma lb6 {q : ℝ} (hq0 : 0 < q) (f : ℂ[X]) (d : ℤ) :
    lc q f * la7 q d = la7 q d * lc q (lf q d f) := by
  have hpos : ∀ m : ℕ, ∀ g : ℂ[X], lc q g * pB q ^ m = pB q ^ m * lc q (lf q (m : ℤ) g) := by
    intro m
    induction m with
    | zero => intro g; simp [lft]
    | succ m ih =>
      intro g
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, llh, ← mul_assoc, ← pow_succ, lbd hq0]
      have heq : (1 : ℤ) + (m : ℤ) = ((m + 1 : ℕ) : ℤ) := by omega
      rw [heq]
  have hneg : ∀ m : ℕ, ∀ g : ℂ[X], lc q g * pBs q ^ m = pBs q ^ m * lc q (lf q (-(m : ℤ)) g) := by
    intro m
    induction m with
    | zero => intro g; simp [lft]
    | succ m ih =>
      intro g
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, ll8 hq0, ← mul_assoc, ← pow_succ, lbd hq0]
      have heq : (-1 : ℤ) + -(m : ℤ) = -((m + 1 : ℕ) : ℤ) := by omega
      rw [heq]
  rcases Int.eq_nat_or_neg d with ⟨m, rfl | rfl⟩
  · rw [lx, hpos]
  · rw [lh, hneg]
abbrev lbh : Type := ℤ →₀ ℂ[X]
def ljc (F : ℤ → ℂ[X] →ₗ[ℂ] lbh) : Module.End ℂ lbh := Finsupp.lsum ℂ F
lemma lda (F : ℤ → ℂ[X] →ₗ[ℂ] lbh) (d : ℤ) (f : ℂ[X]) :
    ljc F (single d f) = F d f := by
  simp [ljc]
def lff (q : ℝ) : Module.End ℂ lbh := ljc fun d =>
    (Finsupp.lsingle d).comp (LinearMap.mulLeft ℂ ((xi q ^ d) • Polynomial.X))
def lhz (q : ℝ) : Module.End ℂ lbh := ljc fun d =>
    if 0 ≤ d then Finsupp.lsingle (d + 1)
    else (Finsupp.lsingle (d + 1)).comp (LinearMap.mulLeft ℂ (lf q (d + 1) lae))
def lfv (q : ℝ) : Module.End ℂ lbh := ljc fun d =>
    if d ≤ 0 then Finsupp.lsingle (d - 1)
    else (Finsupp.lsingle (d - 1)).comp (LinearMap.mulLeft ℂ (lf q d lae))
lemma ld0 (q : ℝ) (d : ℤ) (f : ℂ[X]) :
    lff q (single d f) = single d ((xi q ^ d) • Polynomial.X * f) := by
  simp [lff, lda]
lemma ldm (q : ℝ) (d : ℤ) (f : ℂ[X]) :
    lhz q (single d f) = if 0 ≤ d then single (d + 1) f
      else single (d + 1) (lf q (d + 1) lae * f) := by
  by_cases hd : 0 ≤ d <;> simp [lhz, lda, hd]
lemma ld4 (q : ℝ) (d : ℤ) (f : ℂ[X]) :
    lfv q (single d f) = if d ≤ 0 then single (d - 1) f
      else single (d - 1) (lf q d lae * f) := by
  by_cases hd : d ≤ 0 <;> simp [lfv, lda, hd]
lemma ljl {T₁ T₂ : Module.End ℂ lbh}
    (h : ∀ (d : ℤ) (f : ℂ[X]), T₁ (single d f) = T₂ (single d f)) :
    T₁ = T₂ :=
  Finsupp.lhom_ext fun d f => h d f
def lfw {q : ℝ} (hq0 : 0 < q) : Podles q →ₐ[ℂ] Module.End ℂ lbh := lbb (lff q) (lhz q) (lfv q)
    (ljl fun d f => by
      have hz : xi q ^ (d + 1) = xi q * xi q ^ d := by
        rw [zpow_add₀ (la5 hq0), zpow_one, mul_comm]
      by_cases hd : 0 ≤ d
      · simp only [Module.End.mul_apply, LinearMap.smul_apply, ldm, if_pos hd,
          ld0, Finsupp.smul_single, hz]
        congr 1; simp [Algebra.smul_def]; ring
      · simp only [Module.End.mul_apply, LinearMap.smul_apply, ldm, if_neg hd,
          ld0, Finsupp.smul_single, hz]
        congr 1; simp [Algebra.smul_def]; ring)
    (ljl fun d f => by
      have hz : xi q * xi q ^ (d - 1) = xi q ^ d := by
        rw [← zpow_one_add₀ (la5 hq0)]; congr 1; omega
      by_cases hd : d ≤ 0
      · simp only [Module.End.mul_apply, LinearMap.smul_apply, ld4, if_pos hd,
          ld0, Finsupp.smul_single]
        congr 1; simp [Algebra.smul_def, ← hz]; ring
      · simp only [Module.End.mul_apply, LinearMap.smul_apply, ld4, if_neg hd,
          ld0, Finsupp.smul_single]
        congr 1; simp [Algebra.smul_def, ← hz]; ring)
    (ljl fun d f => by
      have hlhs : lhz q (lfv q (single d f)) = single d (lf q d lae * f) := by
        by_cases hd : d ≤ 0
        · have hd' : ¬ 0 ≤ d - 1 := by omega
          rw [ld4, if_pos hd, ldm, if_neg hd', sub_add_cancel]
        · have hd' : 0 ≤ d - 1 := by omega
          rw [ld4, if_neg hd, ldm, if_pos hd', sub_add_cancel]
      have hrhs : (lff q - lff q ^ 2) (single d f) = single d (lf q d lae * f) := by
        have hps : lf q d lae = (xi q ^ d) • Polynomial.X - ((xi q ^ d) • Polynomial.X) ^ 2 := by
          simp [lae, lf]
        simp only [LinearMap.sub_apply, sq, Module.End.mul_apply, ld0, ← Finsupp.single_sub, hps]
        congr 1; simp [Algebra.smul_def]; ring
      exact hlhs.trans hrhs.symm)
    (ljl fun d f => by
      have hlhs : lfv q (lhz q (single d f)) = single d (lf q (d + 1) lae * f) := by
        by_cases hd : 0 ≤ d
        · have hd' : ¬ d + 1 ≤ 0 := by omega
          rw [ldm, if_pos hd, ld4, if_neg hd', add_sub_cancel_right]
        · have hd' : d + 1 ≤ 0 := by omega
          rw [ldm, if_neg hd, ld4, if_pos hd', add_sub_cancel_right]
      have hrhs : (xi q • lff q - (xi q ^ 2) • lff q ^ 2) (single d f) =
          single d (lf q (d + 1) lae * f) := by
        have hz : xi q ^ (d + 1) = xi q * xi q ^ d := by
          rw [zpow_add₀ (la5 hq0), zpow_one, mul_comm]
        have hps : lf q (d + 1) lae =
            ((xi q * xi q ^ d) • Polynomial.X) - ((xi q * xi q ^ d) • Polynomial.X) ^ 2 := by
          simp [lae, lf, hz]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, sq, Module.End.mul_apply,
          ld0, Finsupp.smul_single, ← Finsupp.single_sub, hps]
        congr 1; simp [Algebra.smul_def, map_mul]; ring
      exact hlhs.trans hrhs.symm)
def ly {q : ℝ} (hq0 : 0 < q) : Podles q →ₗ[ℂ] lbh where
  toFun x := lfw hq0 x (single 0 1)
  map_add' x y := by simp
  map_smul' c x := by simp
def lah (q : ℝ) : lbh →ₗ[ℂ] Podles q := Finsupp.lsum ℂ fun d =>
    { toFun := fun f => la7 q d * lc q f
      map_add' := fun f g => by rw [map_add, mul_add]
      map_smul' := fun c f => by rw [AlgHom.map_smul_of_tower, mul_smul_comm]; rfl }
lemma lv (q : ℝ) (d : ℤ) (f : ℂ[X]) :
    lah q (single d f) = la7 q d * lc q f := by
  simp [lah]
lemma lf9 {q : ℝ} (hq0 : 0 < q) (v : lbh) :
    ly hq0 (lah q v) = v := by
  have hA : lfw hq0 (pA q) = lff q := lai _ _ _ _ _ _ _
  have hB : lfw hq0 (pB q) = lhz q := laa _ _ _ _ _ _ _
  have hBs : lfw hq0 (pBs q) = lfv q := la9 _ _ _ _ _ _ _
  have hpoly : ∀ f : ℂ[X], lfw hq0 (lc q f) (single 0 1) = single 0 f := fun f => by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp [hf, hg]
    | monomial n c =>
      have hpow : ∀ m : ℕ, (lff q ^ m) (single 0 1) = single 0 (Polynomial.X ^ m) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', Module.End.mul_apply, ih]
          simp [lff, lda, pow_succ']
      simp [lc, hA, hpow, ← Polynomial.C_mul_X_pow_eq_monomial, Algebra.smul_def]
  have hpos : ∀ (m : ℕ) (f : ℂ[X]), (lhz q ^ m) (single 0 f) = single (m : ℤ) f := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      have hm : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
      simp [lhz, lda, hm]
  have hneg : ∀ (m : ℕ) (f : ℂ[X]), (lfv q ^ m) (single 0 f) = single (-(m : ℤ)) f := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih]
      have hm : -(m : ℤ) ≤ 0 := by omega
      have heq : -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) := by omega
      simp [lfv, lda, hm, heq]
  induction v using Finsupp.induction with
  | zero => simp
  | single_add d f g _ _ ih =>
    rw [map_add, map_add, ih, lv]
    congr 1
    change lfw hq0 (la7 q d * lc q f) (single 0 1) = _
    rw [map_mul, Module.End.mul_apply, hpoly]
    rcases Int.eq_nat_or_neg d with ⟨m, rfl | rfl⟩
    · rw [lx, map_pow, hB, hpos]
    · rw [lh, map_pow, hBs, hneg]
lemma laq {q : ℝ} (hq0 : 0 < q) (d₁ d₂ : ℤ) :
    ∃ c : ℂ[X], c ≠ 0 ∧ (d₁ * d₂ < 0 → eval 0 c = 0) ∧ (0 ≤ d₁ * d₂ → c = 1) ∧
        la7 q d₁ * la7 q d₂ = la7 q (d₁ + d₂) * lc q c := by
  have hpB_neg : ∀ k : ℕ,
      pB q * pBs q ^ (k + 1) = pBs q ^ k * lc q (lf q (-(k : ℤ)) lae) := fun k => by
    have h := lb6 hq0 lae (-(k : ℤ))
    rw [lh] at h
    rw [pow_succ', ← mul_assoc, ← ljk, h]
  have hpBs_pos : ∀ m : ℕ, pBs q * pB q ^ (m + 1) = pB q ^ m * lc q (lf q ((m + 1 : ℕ) : ℤ) lae) :=
    fun m => by
      rw [pow_succ', ← mul_assoc, ← ldt]
      have h := lb6 hq0 (lf q 1 lae) (m : ℤ)
      rw [lx, lbd hq0] at h
      have heq : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by omega
      rwa [heq] at h
  have hpos_neg : ∀ m k : ℕ, ∃ c : ℂ[X], c ≠ 0 ∧ (0 < m → 0 < k → eval 0 c = 0) ∧
        (m = 0 ∨ k = 0 → c = 1) ∧
        pB q ^ m * pBs q ^ k = la7 q ((m : ℤ) - (k : ℤ)) * lc q c := by
    intro m
    induction m with
    | zero =>
      intro k
      refine ⟨1, one_ne_zero, fun h => (lt_irrefl 0 h).elim, fun _ => rfl, ?_⟩
      rw [pow_zero, one_mul, Int.ofNat_zero, zero_sub, lh, map_one, mul_one]
    | succ m ih =>
      intro k
      rcases k with _ | k
      · refine ⟨1, one_ne_zero, fun _ h => (lt_irrefl 0 h).elim, fun _ => rfl, ?_⟩
        rw [pow_zero, mul_one, Int.ofNat_zero, sub_zero, lx, map_one, mul_one]
      · obtain ⟨c₀, hc₀, _, _, hmul⟩ := ih k
        refine ⟨c₀ * lf q (-(k : ℤ)) lae, mul_ne_zero hc₀ (lcd hq0 _ lhc),
          fun _ _ => by simp [leq, lfi],
          fun h => by rcases h with h | h <;> simp at h,
          ?_⟩
        have hsub : ((m + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = (m : ℤ) - (k : ℤ) := by omega
        rw [hsub, pow_succ, mul_assoc, hpB_neg, ← mul_assoc, hmul, mul_assoc, ← map_mul]
  have hneg_pos : ∀ k m : ℕ, ∃ c : ℂ[X], c ≠ 0 ∧ (0 < k → 0 < m → eval 0 c = 0) ∧
        (k = 0 ∨ m = 0 → c = 1) ∧
        pBs q ^ k * pB q ^ m = la7 q ((m : ℤ) - (k : ℤ)) * lc q c := by
    intro k
    induction k with
    | zero =>
      intro m
      refine ⟨1, one_ne_zero, fun h => (lt_irrefl 0 h).elim, fun _ => rfl, ?_⟩
      rw [pow_zero, one_mul, Int.ofNat_zero, sub_zero, lx, map_one, mul_one]
    | succ k ih =>
      intro m
      rcases m with _ | m
      · refine ⟨1, one_ne_zero, fun _ h => (lt_irrefl 0 h).elim, fun _ => rfl, ?_⟩
        rw [pow_zero, mul_one, Int.ofNat_zero, zero_sub, lh, map_one, mul_one]
      · obtain ⟨c₀, hc₀, _, _, hmul⟩ := ih m
        refine ⟨c₀ * lf q ((m + 1 : ℕ) : ℤ) lae, mul_ne_zero hc₀ (lcd hq0 _ lhc),
          fun _ _ => by simp [leq, lfi],
          fun h => by rcases h with h | h <;> simp at h,
          ?_⟩
        have hsub : ((m + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = (m : ℤ) - (k : ℤ) := by omega
        rw [hsub, pow_succ, mul_assoc, hpBs_pos, ← mul_assoc, hmul, mul_assoc, ← map_mul]
  rcases Int.eq_nat_or_neg d₁ with ⟨m₁, rfl | rfl⟩ <;>
    rcases Int.eq_nat_or_neg d₂ with ⟨m₂, rfl | rfl⟩
  · refine ⟨1, one_ne_zero, fun h => by
        have hnn : (0 : ℤ) ≤ (m₁ : ℤ) * (m₂ : ℤ) := by positivity
        exact (not_lt_of_ge hnn h).elim,
      fun _ => rfl, ?_⟩
    have hadd : (m₁ : ℤ) + (m₂ : ℤ) = ((m₁ + m₂ : ℕ) : ℤ) := by omega
    rw [lx, lx, hadd, lx, pow_add, map_one, mul_one]
  · obtain ⟨c, hc0, hcev, hc1, hmul⟩ := hpos_neg m₁ m₂
    refine ⟨c, hc0, fun h => hcev (by nlinarith) (by nlinarith), fun h => hc1 (by
        by_contra hne
        rcases not_or.mp hne with ⟨h1, h2⟩
        have hm1 : (0 : ℤ) < m₁ := by omega
        have hm2 : (0 : ℤ) < m₂ := by omega
        nlinarith), ?_⟩
    rw [lx, lh]
    simpa [sub_eq_add_neg] using hmul
  · obtain ⟨c, hc0, hcev, hc1, hmul⟩ := hneg_pos m₁ m₂
    refine ⟨c, hc0, fun h => hcev (by nlinarith) (by nlinarith), fun h => hc1 (by
        by_contra hne
        rcases not_or.mp hne with ⟨h1, h2⟩
        have hm1 : (0 : ℤ) < m₁ := by omega
        have hm2 : (0 : ℤ) < m₂ := by omega
        nlinarith), ?_⟩
    rw [lh, lx]
    have heq : -(m₁ : ℤ) + (m₂ : ℤ) = (m₂ : ℤ) - (m₁ : ℤ) := by omega
    rwa [heq]
  · refine ⟨1, one_ne_zero, fun h => by
        have hnn : (0 : ℤ) ≤ -(m₁ : ℤ) * -(m₂ : ℤ) := by nlinarith
        exact (not_lt_of_ge hnn h).elim,
      fun _ => rfl, ?_⟩
    have hadd : -(m₁ : ℤ) + -(m₂ : ℤ) = -((m₁ + m₂ : ℕ) : ℤ) := by omega
    rw [lh, lh, hadd, lh, pow_add, map_one, mul_one]
lemma ljz {q : ℝ} (hq0 : 0 < q) (d₁ d₂ : ℤ) (f₁ f₂ : ℂ[X]) :
    ∃ c : ℂ[X], c ≠ 0 ∧ (d₁ * d₂ < 0 → eval 0 c = 0) ∧ (0 ≤ d₁ * d₂ → c = 1) ∧
        lah q (single d₁ f₁) * lah q (single d₂ f₂) =
          lah q (single (d₁ + d₂) (c * lf q d₂ f₁ * f₂)) := by
  obtain ⟨c, hc0, hcev, hc1, hmul⟩ := laq hq0 d₁ d₂
  refine ⟨c, hc0, hcev, hc1, ?_⟩
  rw [lv, lv, lv]
  calc (la7 q d₁ * lc q f₁) * (la7 q d₂ * lc q f₂)
      = la7 q d₁ * (lc q f₁ * la7 q d₂) * lc q f₂ := by simp only [mul_assoc]
    _ = (la7 q d₁ * la7 q d₂) * (lc q (lf q d₂ f₁) * lc q f₂) := by
      rw [lb6 hq0]; simp only [mul_assoc]
    _ = la7 q (d₁ + d₂) * lc q (c * lf q d₂ f₁ * f₂) := by
      rw [hmul, mul_assoc, ← map_mul, ← map_mul, mul_assoc]
lemma lk0 {q : ℝ} (hq0 : 0 < q) : Function.Surjective (lah q) := by
  let S : Submodule ℂ (Podles q) := LinearMap.range (lah q)
  have hmul1 : ∀ (d₁ : ℤ) (f₁ : ℂ[X]) (y : lbh),
      lah q (single d₁ f₁) * lah q y ∈ S := fun d₁ f₁ y => by
    induction y using Finsupp.induction with
    | zero => simp [S]
    | single_add d₂ f₂ g₂ _ _ ihy =>
      rw [map_add, mul_add]
      obtain ⟨c, _, _, _, hxy⟩ := ljz hq0 d₁ d₂ f₁ f₂
      exact S.add_mem ⟨_, hxy.symm⟩ ihy
  have hmul : ∀ u ∈ S, ∀ v ∈ S, u * v ∈ S := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    induction x using Finsupp.induction with
    | zero => simp [S]
    | single_add d₁ f₁ g₁ _ _ ihx =>
      rw [map_add, add_mul]
      exact S.add_mem (hmul1 d₁ f₁ y) ihx
  let A : Subalgebra ℂ (Podles q) :=
    { carrier := { u | ∀ v ∈ S, u * v ∈ S }
      mul_mem' := fun {u₁ u₂} h1 h2 v hv => by rw [mul_assoc]; exact h1 _ (h2 v hv)
      one_mem' := fun v hv => by simpa using hv
      add_mem' := fun {u₁ u₂} h1 h2 v hv => by rw [add_mul]; exact S.add_mem (h1 v hv) (h2 v hv)
      zero_mem' := fun v _ => by simp [S]
      algebraMap_mem' := fun c v hv => by
        rw [algebraMap_eq_smul_one, smul_mul_assoc, one_mul]; exact S.smul_mem c hv }
  have h1S : (1 : Podles q) ∈ S := ⟨single 0 1, by simp [lv, lc7]⟩
  have hAS : pA q ∈ A := hmul _ ⟨single 0 Polynomial.X,
    by simp [lv, lc7, lfu]⟩
  have hBS : pB q ∈ A := hmul _ ⟨single ((1 : ℕ) : ℤ) 1,
    by rw [lv, lx, pow_one, map_one, mul_one]⟩
  have hBsS : pBs q ∈ A := hmul _ ⟨single (-((1 : ℕ) : ℤ)) 1,
    by rw [lv, lh, pow_one, map_one, mul_one]⟩
  have htop : ∀ x : Podles q, x ∈ A := fun x => by
    let inc : A →ₐ[ℂ] Podles q := A.val
    let lift : Podles q →ₐ[ℂ] A := lbb ⟨pA q, hAS⟩ ⟨pB q, hBS⟩ ⟨pBs q, hBsS⟩
        (Subtype.ext (led q))
        (Subtype.ext (lfd q))
        (Subtype.ext (lep q))
        (Subtype.ext (lfe q))
    have hid : inc.comp lift = AlgHom.id ℂ (Podles q) := lfr
        (congrArg Subtype.val (lai _ _ _ _ _ _ _))
        (congrArg Subtype.val (laa _ _ _ _ _ _ _))
        (congrArg Subtype.val (la9 _ _ _ _ _ _ _))
    have hx : (lift x).1 = x := DFunLike.congr_fun hid x
    rw [← hx]
    exact (lift x).2
  intro x
  have hxS : x ∈ S := by simpa using htop x 1 h1S
  exact hxS
lemma lax {q : ℝ} (hq0 : 0 < q) (x : Podles q) :
    lah q (ly hq0 x) = x := by
  obtain ⟨v, rfl⟩ := lk0 hq0 x
  rw [lf9 hq0]
def li6 {q : ℝ} (hq0 : 0 < q) : Podles q ≃ₗ[ℂ] lbh :=
  { ly hq0 with
    invFun := lah q
    left_inv := lax hq0
    right_inv := lf9 hq0 }
lemma lez {q : ℝ} (hq0 : 0 < q) (f : ℂ[X]) :
    ly hq0 (lc q f) = single 0 f := by
  have h : lc q f = lah q (single 0 f) := by
    simp [lv, lc7]
  rw [h, lf9 hq0]
lemma ldu {q : ℝ} (hq0 : 0 < q) : Function.Injective (lc q) := fun f g h => by
  have h1 := congrArg (fun x => ly hq0 x 0) h
  simpa [lez hq0] using h1
lemma ldv {q : ℝ} (hq0 : 0 < q) (d : ℤ) (f : ℂ[X]) :
    ly hq0 (la7 q d * lc q f) = single d f := by
  rw [← lv, lf9 hq0]
lemma liu {q : ℝ} (hq0 : 0 < q) (x y : Podles q) (k : ℤ) :
    ly hq0 (x * y) k = ∑ d₁ ∈ (ly hq0 x).support, ∑ d₂ ∈ (ly hq0 y).support, if d₁ + d₂ = k then
          (laq hq0 d₁ d₂).choose * lf q d₂ (ly hq0 x d₁) * ly hq0 y d₂
        else 0 := by
  have hExpand : ∀ z : Podles q,
      z = ∑ d ∈ (ly hq0 z).support, lah q (single d (ly hq0 z d)) := fun z => by
    conv_lhs => rw [← lax hq0 z]
    rw [← map_sum]
    congr 1
    exact (Finsupp.sum_single (ly hq0 z)).symm
  have hApp : ∀ {ι : Type} (s : Finset ι) (g : ι → lbh) (m : ℤ),
      (∑ i ∈ s, g i) m = ∑ i ∈ s, g i m := fun s g m =>
    let ev : lbh →+ ℂ[X] :=
      { toFun := fun v => v m, map_zero' := rfl, map_add' := fun _ _ => rfl }
    map_sum ev g s
  conv_lhs => rw [hExpand x, hExpand y]
  rw [sum_mul, map_sum, hApp]
  refine sum_congr rfl fun d₁ _ => ?_
  rw [mul_sum, map_sum, hApp]
  refine sum_congr rfl fun d₂ _ => ?_
  let c₁₂ : ℂ[X] := (laq hq0 d₁ d₂).choose
  have hc : la7 q d₁ * la7 q d₂ = la7 q (d₁ + d₂) * lc q c₁₂ := (laq hq0 d₁ d₂).choose_spec.2.2.2
  have hprod : lah q (single d₁ (ly hq0 x d₁)) * lah q (single d₂ (ly hq0 y d₂)) =
      lah q (single (d₁ + d₂)
        (c₁₂ * lf q d₂ (ly hq0 x d₁) * ly hq0 y d₂)) := by
    rw [lv, lv, lv]
    calc (la7 q d₁ * lc q (ly hq0 x d₁)) *
          (la7 q d₂ * lc q (ly hq0 y d₂))
        = (la7 q d₁ * la7 q d₂) * (lc q (lf q d₂ (ly hq0 x d₁)) * lc q (ly hq0 y d₂)) := by
          simp only [mul_assoc]
          rw [← mul_assoc (lc q _), lb6 hq0, mul_assoc]
      _ = _ := by rw [hc, mul_assoc, ← map_mul, ← map_mul, mul_assoc]
  rw [hprod, lf9 hq0, single_apply]
lemma le4 {q : ℝ} (hq0 : 0 < q) (x y : Podles q) (a b : ℤ)
    (huniq : ∀ d₁ ∈ (ly hq0 x).support, ∀ d₂ ∈ (ly hq0 y).support,
      d₁ + d₂ = a + b → d₁ = a ∧ d₂ = b) :
    ly hq0 (x * y) (a + b) = (laq hq0 a b).choose * lf q b (ly hq0 x a) * ly hq0 y b := by
  rw [liu hq0]
  by_cases ha : a ∈ (ly hq0 x).support
  · by_cases hb : b ∈ (ly hq0 y).support
    · rw [sum_eq_single a, sum_eq_single b, if_pos rfl]
      · intro d₂ hd₂ hne
        rw [if_neg (fun heq => hne (huniq a ha d₂ hd₂ heq).2)]
      · intro hnb; exact (hnb hb).elim
      · intro d₁ hd₁ hne
        refine sum_eq_zero fun d₂ hd₂ => ?_
        rw [if_neg (fun heq => hne (huniq d₁ hd₁ d₂ hd₂ heq).1)]
      · intro hna; exact (hna ha).elim
    · have h0 : ly hq0 y b = 0 := Finsupp.notMem_support_iff.mp hb
      rw [h0, mul_zero]
      refine sum_eq_zero fun d₁ hd₁ => sum_eq_zero fun d₂ hd₂ => ?_
      rw [if_neg (fun heq => hb ((huniq d₁ hd₁ d₂ hd₂ heq).2 ▸ hd₂))]
  · have h0 : ly hq0 x a = 0 := Finsupp.notMem_support_iff.mp ha
    rw [h0, map_zero, mul_zero, zero_mul]
    refine sum_eq_zero fun d₁ hd₁ => sum_eq_zero fun d₂ hd₂ => ?_
    rw [if_neg (fun heq => ha ((huniq d₁ hd₁ d₂ hd₂ heq).1 ▸ hd₁))]
lemma podles_isDomain {q : ℝ} (hq0 : 0 < q) : IsDomain (Podles q) := by
  have : Nontrivial (Podles q) := ⟨⟨0, 1, fun h => by
      have h1 : ly hq0 (0 : Podles q) 0 = ly hq0 (lc q 1) 0 := by
        rw [map_one]; exact congrArg (fun x => ly hq0 x 0) h
      have h0 : ly hq0 (0 : Podles q) 0 = 0 := by rw [(ly hq0).map_zero]; rfl
      rw [h0, lez hq0, Finsupp.single_eq_same] at h1
      exact zero_ne_one h1⟩⟩
  have : NoZeroDivisors (Podles q) := ⟨fun {x y} hxy => by
    by_contra hne
    rcases not_or.mp hne with ⟨hx, hy⟩
    have hsx : (ly hq0 x).support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h =>
        hx ((li6 hq0).injective (h.trans (map_zero _).symm))
    have hsy : (ly hq0 y).support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h =>
        hy ((li6 hq0).injective (h.trans (map_zero _).symm))
    let a := (ly hq0 x).support.max' hsx
    let b := (ly hq0 y).support.max' hsy
    have htop := le4 hq0 x y a b fun d₁ hd₁ d₂ hd₂ heq => by
      have h1 : d₁ ≤ a := Finset.le_max' _ d₁ hd₁
      have h2 : d₂ ≤ b := Finset.le_max' _ d₂ hd₂
      omega
    rw [hxy, map_zero, Finsupp.zero_apply] at htop
    have hxa : ly hq0 x a ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsx)
    have hyb : ly hq0 y b ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsy)
    have hc : (laq hq0 a b).choose ≠ 0 := (laq hq0 a b).choose_spec.1
    exact mul_ne_zero (mul_ne_zero hc (lcd hq0 b hxa)) hyb htop.symm⟩
  exact NoZeroDivisors.to_isDomain (Podles q)
lemma lk1 {q : ℝ} (hq0 : 0 < q) : pB q ≠ 0 := fun h => by
  have h1 : ly hq0 (la7 q ((1 : ℕ) : ℤ) * lc q 1) ((1 : ℕ) : ℤ) = 0 := by
    rw [lx, pow_one, map_one, mul_one, h, map_zero]; rfl
  rw [ldv hq0, Finsupp.single_eq_same] at h1
  exact one_ne_zero h1
lemma ljd {q : ℝ} (hq0 : 0 < q) : pBs q ≠ 0 := fun h => by
  have h1 : ly hq0 (la7 q (-((1 : ℕ) : ℤ)) * lc q 1) (-((1 : ℕ) : ℤ)) = 0 := by
    rw [lh, pow_one, map_one, mul_one, h, map_zero]; rfl
  rw [ldv hq0, Finsupp.single_eq_same] at h1
  exact one_ne_zero h1
lemma lhd {q : ℝ} (hq0 : 0 < q) {x y : Podles q} {h : ℂ[X]}
    (hh0 : eval 0 h ≠ 0) (hxy : x * y = lc q h) :
    ∃ f g : ℂ[X], x = lc q f ∧ y = lc q g ∧ f * g = h := by
  have hh : h ≠ 0 := fun h0 => hh0 (by simp [h0])
  have hxy_ne : x * y ≠ 0 := fun h0 => hh (ldu hq0 (by rw [← hxy, h0, map_zero]))
  have hx : x ≠ 0 := left_ne_zero_of_mul hxy_ne
  have hy : y ≠ 0 := right_ne_zero_of_mul hxy_ne
  have hsx : (ly hq0 x).support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 =>
      hx ((li6 hq0).injective (h0.trans (map_zero _).symm))
  have hsy : (ly hq0 y).support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 =>
      hy ((li6 hq0).injective (h0.trans (map_zero _).symm))
  let aMin := (ly hq0 x).support.min' hsx
  let aMax := (ly hq0 x).support.max' hsx
  let bMin := (ly hq0 y).support.min' hsy
  let bMax := (ly hq0 y).support.max' hsy
  have hmax0 : aMax + bMax = 0 := by
    have htop := le4 hq0 x y aMax bMax fun d₁ hd₁ d₂ hd₂ _ => by
      have := Finset.le_max' _ d₁ hd₁; have := Finset.le_max' _ d₂ hd₂; omega
    have hne : ly hq0 (x * y) (aMax + bMax) ≠ 0 := by
      rw [htop]
      exact mul_ne_zero
        (mul_ne_zero (laq hq0 aMax bMax).choose_spec.1
          (lcd hq0 bMax (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsx))))
        (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsy))
    rw [hxy, lez hq0, single_apply] at hne
    by_contra h0
    exact hne (if_neg (Ne.symm h0))
  have hmin0 : aMin + bMin = 0 := by
    have hbot := le4 hq0 x y aMin bMin fun d₁ hd₁ d₂ hd₂ _ => by
      have := Finset.min'_le _ d₁ hd₁; have := Finset.min'_le _ d₂ hd₂; omega
    have hne : ly hq0 (x * y) (aMin + bMin) ≠ 0 := by
      rw [hbot]
      exact mul_ne_zero
        (mul_ne_zero (laq hq0 aMin bMin).choose_spec.1
          (lcd hq0 bMin (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsx))))
        (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hsy))
    rw [hxy, lez hq0, single_apply] at hne
    by_contra h0
    exact hne (if_neg (Ne.symm h0))
  have ha_le : aMin ≤ aMax := Finset.min'_le _ aMax (Finset.max'_mem _ hsx)
  have hb_le : bMin ≤ bMax := Finset.min'_le _ bMax (Finset.max'_mem _ hsy)
  have ha_eq : aMin = aMax := by omega
  have hb_eq : bMin = -aMax := by omega
  have hb_eq' : bMax = -aMax := by omega
  have ha0 : aMax = 0 := by
    by_contra hne
    have hpos : 0 < aMax * aMax := mul_self_pos.mpr hne
    have hneg : aMax * bMax < 0 := by rw [hb_eq']; linarith
    have htop := le4 hq0 x y aMax bMax fun d₁ hd₁ d₂ hd₂ _ => by
      have := Finset.le_max' _ d₁ hd₁; have := Finset.le_max' _ d₂ hd₂; omega
    have htop0 : eval 0 (ly hq0 (x * y) (aMax + bMax)) = 0 := by
      have hev0 := (laq hq0 aMax bMax).choose_spec.2.1 hneg
      rw [htop]; simp [hev0]
    rw [hxy, lez hq0, hmax0, Finsupp.single_eq_same] at htop0
    exact hh0 htop0
  have hx_eq : ly hq0 x = single 0 (ly hq0 x 0) := Finsupp.ext fun d => by
      by_cases hd : d = 0
      · subst hd; simp
      · rw [Finsupp.single_eq_of_ne hd]
        by_contra hmem
        have h1 := Finset.min'_le _ d (Finsupp.mem_support_iff.mpr hmem)
        have h2 := Finset.le_max' _ d (Finsupp.mem_support_iff.mpr hmem)
        omega
  have hy_eq : ly hq0 y = single 0 (ly hq0 y 0) := Finsupp.ext fun d => by
      by_cases hd : d = 0
      · subst hd; simp
      · rw [Finsupp.single_eq_of_ne hd]
        by_contra hmem
        have h1 := Finset.min'_le _ d (Finsupp.mem_support_iff.mpr hmem)
        have h2 := Finset.le_max' _ d (Finsupp.mem_support_iff.mpr hmem)
        omega
  have hxf : x = lc q (ly hq0 x 0) := by
    have h1 := lax hq0 x
    rw [hx_eq, lv, lc7, one_mul] at h1
    exact h1.symm
  have hyg : y = lc q (ly hq0 y 0) := by
    have h1 := lax hq0 y
    rw [hy_eq, lv, lc7, one_mul] at h1
    exact h1.symm
  refine ⟨ly hq0 x 0, ly hq0 y 0, hxf, hyg, ?_⟩
  apply ldu hq0
  rw [map_mul, ← hxf, ← hyg, hxy]
def lb7 (q : ℝ) : Matrix (Fin 2) (Fin 2) (Podles q) := !![1 - pA q, pB q; pBs q, xi q • pA q]
lemma lgw (q : ℝ) : lb7 q * lb7 q = lb7 q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [lb7, mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · rw [lep, sub_mul, mul_sub, mul_one, one_mul,
      show pA q * (1 - pA q) = pA q - pA q ^ 2 by rw [mul_sub, mul_one, sq]]
    abel
  · rw [sub_mul, one_mul, led, Algebra.mul_smul_comm]
    abel
  · rw [mul_sub, mul_one, lfd, Algebra.smul_mul_assoc]
    abel
  · rw [lfe, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      show xi q * xi q = xi q ^ 2 from (sq (xi q)).symm,
      show pA q * pA q = pA q ^ 2 from (sq (pA q)).symm, sub_add_cancel]
def laz (q : ℝ) : IdemMat (Podles q) := ⟨2, lb7 q, lgw q⟩
def lbe (q : ℝ) : Matrix (Fin 2) (Fin 2) (Podles q) := !![1 - xi q • pA q, pBs q; pB q, pA q]
lemma lgx (q : ℝ) : lbe q * lbe q = lbe q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [lbe, mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · rw [lfe, sub_mul, mul_sub, mul_one, one_mul, Algebra.smul_mul_assoc,
      mul_sub, mul_one, Algebra.mul_smul_comm, smul_sub, smul_smul,
      show xi q * xi q = xi q ^ 2 from (sq (xi q)).symm,
      show pA q * pA q = pA q ^ 2 from (sq (pA q)).symm]
    abel
  · rw [sub_mul, one_mul, Algebra.smul_mul_assoc, lfd]
    abel
  · rw [mul_sub, mul_one, Algebra.mul_smul_comm, led]
    abel
  · rw [lep, ← sq]
    abel
def lc9 (q : ℝ) : IdemMat (Podles q) := ⟨2, lbe q, lgx q⟩
lemma lfj (q : ℝ) :
    IdemMvN (l5 (laz q) (lc9 q)) (l0 (Podles q) 2) := by
  let a := lb7 q
  let b : Matrix (Fin 2) (Fin 2) (Podles q) := 1 - a
  have ha : a * a = a := lgw q
  have hb : b * b = b := by
    simp only [b, mul_sub, sub_mul, mul_one, one_mul, ha, sub_self, sub_zero]
  have hab : a * b = 0 := by simp only [b, mul_sub, mul_one, ha, sub_self]
  have hba : b * a = 0 := by simp only [b, sub_mul, one_mul, ha, sub_self]
  have hsum : a + b = 1 := add_sub_cancel a 1
  have h1 : IdemMvN (l0 (Podles q) 2) (l5 (laz q) ⟨2, b, hb⟩) := by
    have h0 := lck a b ha hb hab hba (by rw [hsum, Matrix.mul_one])
    have heq : (l0 (Podles q) 2) = ⟨2, a + b, by rw [hsum, Matrix.mul_one]⟩ :=
      lbv rfl fun i j => by
        change (1 : Matrix (Fin 2) (Fin 2) (Podles q)) i j = (a + b) i j; rw [hsum]
    rw [heq]; exact h0
  let w : Matrix (Fin 2) (Fin 2) (Podles q) := !![0, 1; -1, 0]
  let winv : Matrix (Fin 2) (Fin 2) (Podles q) := !![0, -1; 1, 0]
  have hrm1 : ∀ x : Podles q, x * (-1) = -x := fun x => by
    calc x * (-1) = -(x * 1) := mul_neg x 1
      _ = -x := by rw [mul_one]
  have hlm1 : ∀ x : Podles q, (-1) * x = -x := fun x => by
    calc (-1) * x = -(1 * x) := neg_mul 1 x
      _ = -x := by rw [one_mul]
  have hneg1 : (-1 : Podles q) * (-1) = 1 := by rw [hrm1, neg_neg]
  have hw1 : w * winv = 1 := Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [w, winv, mul_apply, Fin.sum_univ_two, hneg1]
  have hw2 : winv * w = 1 := Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [w, winv, mul_apply, Fin.sum_univ_two, hneg1]
  have hbw : b * w = w * lbe q := Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [b, a, w, lb7, lbe, mul_apply, Fin.sum_univ_two, hrm1, hlm1]
  have h2 : IdemMvN ⟨2, b, hb⟩ (lc9 q) := lha (lbe q) b w winv (lgx q) hb hw1 hw2 hbw
  exact lfm (lgk h1 (lfn (lk8 _) h2))
lemma lf0 (q : ℝ) (x : lj (laz q)) :
    x.1 (0 : Fin 2) = (1 - pA q) * x.1 (0 : Fin 2) + pB q * x.1 (1 : Fin 2) := by
  have hx : (lb7 q).mulVec x.1 (0 : Fin 2) = x.1 (0 : Fin 2) :=
    congrFun (l2.mp x.2) (0 : Fin 2)
  simpa [lb7, mulVec, dotProduct, Fin.sum_univ_two] using hx.symm
def le2 (q : ℝ) : lj (laz q) →ₗ[(Podles q)ᵐᵒᵖ] Podles q where
  toFun x := x.1 (0 : Fin 2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma lj0 {q : ℝ} (hq0 : 0 < q) : Function.Injective (le2 q) := by
  have := podles_isDomain hq0
  intro x y hxy
  have hz : (x - y).1 (0 : Fin 2) = 0 := sub_eq_zero.mpr hxy
  have heq := lf0 q (x - y)
  rw [hz, mul_zero, zero_add] at heq
  have hz1 : (x - y).1 (1 : Fin 2) = 0 := (mul_eq_zero.mp heq.symm).resolve_left (lk1 hq0)
  apply sub_eq_zero.mp
  apply Subtype.ext
  funext (i : Fin 2); fin_cases i
  · exact hz
  · exact hz1
lemma lfx (q : ℝ) :
    1 - pA q ∈ LinearMap.range (le2 q) :=
  ⟨lbz (laz q) (Pi.single (0 : Fin 2) 1), by
    change (lb7 q).mulVec (Pi.single (0 : Fin 2) 1) 0 = 1 - pA q
    simp [lb7]⟩
lemma li0 (q : ℝ) :
    pB q ∈ LinearMap.range (le2 q) :=
  ⟨lbz (laz q) (Pi.single (1 : Fin 2) 1), by
    change (lb7 q).mulVec (Pi.single (1 : Fin 2) 1) 0 = pB q
    simp [lb7]⟩
def le3 (q : ℝ) : lj (lc9 q) →ₗ[(Podles q)ᵐᵒᵖ] Podles q where
  toFun x := x.1 (0 : Fin 2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma lf1 (q : ℝ) (x : lj (lc9 q)) :
    x.1 (0 : Fin 2) = (1 - xi q • pA q) * x.1 (0 : Fin 2) + pBs q * x.1 (1 : Fin 2) := by
  have hx : (lbe q).mulVec x.1 (0 : Fin 2) = x.1 (0 : Fin 2) :=
    congrFun (l2.mp x.2) (0 : Fin 2)
  simpa [lbe, mulVec, dotProduct, Fin.sum_univ_two] using hx.symm
lemma lj1 {q : ℝ} (hq0 : 0 < q) : Function.Injective (le3 q) := by
  have := podles_isDomain hq0
  intro x y hxy
  have hz : (x - y).1 (0 : Fin 2) = 0 := sub_eq_zero.mpr hxy
  have heq := lf1 q (x - y)
  rw [hz, mul_zero, zero_add] at heq
  have hz1 : (x - y).1 (1 : Fin 2) = 0 := (mul_eq_zero.mp heq.symm).resolve_left (ljd hq0)
  apply sub_eq_zero.mp
  apply Subtype.ext
  funext (i : Fin 2); fin_cases i
  · exact hz
  · exact hz1
lemma lfa (q : ℝ) :
    1 - xi q • pA q ∈ LinearMap.range (le3 q) :=
  ⟨lbz (lc9 q) (Pi.single (0 : Fin 2) 1), by
    change (lbe q).mulVec (Pi.single (0 : Fin 2) 1) 0 = 1 - xi q • pA q
    simp [lbe]⟩
lemma lhr (q : ℝ) :
    pBs q ∈ LinearMap.range (le3 q) :=
  ⟨lbz (lc9 q) (Pi.single (1 : Fin 2) 1), by
    change (lbe q).mulVec (Pi.single (1 : Fin 2) 1) 0 = pBs q
    simp [lbe]⟩
def li7 {q : ℝ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (rA rB rBs : Module.End ℂ V)
    (hab : rB.comp rA = xi q • rA.comp rB)
    (hbsa : rA.comp rBs = xi q • rBs.comp rA)
    (hbbs : rBs.comp rB = rA - rA.comp rA)
    (hbsb : rB.comp rBs = xi q • rA - (xi q ^ 2) • rA.comp rA) :
    { ρ : (Podles q)ᵐᵒᵖ →+* Module.End ℂ V //
        ρ (op (pA q)) = rA ∧
        ρ (op (pB q)) = rB ∧
        ρ (op (pBs q)) = rBs ∧
        ∀ c : ℂ, ρ (op (algebraMap ℂ (Podles q) c)) = c • (1 : Module.End ℂ V) } :=
  let φ : Podles q →ₐ[ℂ] (Module.End ℂ V)ᵐᵒᵖ := lbb (op rA) (op rB) (op rBs)
      (unop_injective hab)
      (unop_injective hbsa)
      (unop_injective hbbs)
      (unop_injective hbsb)
  ⟨{ toFun := fun x => (φ x.unop).unop
     map_one' := congrArg unop (map_one φ)
     map_zero' := congrArg unop (map_zero φ)
     map_add' := fun x y => congrArg unop (map_add φ x.unop y.unop)
     map_mul' := fun x y => by
       change (φ (y.unop * x.unop)).unop = (φ x.unop).unop * (φ y.unop).unop
       rw [map_mul]; rfl },
   congrArg unop (lai _ _ _ _ _ _ _),
   congrArg unop (laa _ _ _ _ _ _ _),
   congrArg unop (la9 _ _ _ _ _ _ _),
   fun c => LinearMap.ext fun v => by
     have hc : (φ (algebraMap ℂ (Podles q) c)).unop = c • (1 : Module.End ℂ V) := by
       rw [φ.commutes, algebraMap_eq_smul_one]; rfl
     exact DFunLike.congr_fun hc v⟩
def lgp (f : ℕ → (ℕ →₀ ℂ)) : Module.End ℂ (ℕ →₀ ℂ) :=
  Finsupp.lsum ℂ fun n => LinearMap.toSpanSingleton ℂ (ℕ →₀ ℂ) (f n)
lemma la4 (f : ℕ → (ℕ →₀ ℂ)) (n : ℕ) (c : ℂ) :
    lgp f (single n c) = c • f n := by
  simp [lgp]
lemma ler {T₁ T₂ : Module.End ℂ (ℕ →₀ ℂ)}
    (h : ∀ n : ℕ, T₁ (single n 1) = T₂ (single n 1)) : T₁ = T₂ :=
  Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)
structure Wge0 (q : ℝ) where
  val : ℕ →₀ ℂ
def lm8 (q : ℝ) : Wge0 q ≃ (ℕ →₀ ℂ) where
  toFun := Wge0.val
  invFun := Wge0.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl
instance (q : ℝ) : AddCommGroup (Wge0 q) := (lm8 q).addCommGroup
def lky (q : ℝ) : Module.End ℂ (ℕ →₀ ℂ) := lgp fun m => single m (xi q ^ m)
def lkr : Module.End ℂ (ℕ →₀ ℂ) := lgp fun m => single (m + 1) 1
def lkz (q : ℝ) : Module.End ℂ (ℕ →₀ ℂ) := lgp fun m =>
    match m with
    | 0 => 0
    | k + 1 => single k (xi q ^ (k + 1) * (1 - xi q ^ (k + 1)))
def lee (q : ℝ) := li7 (lky q) (lkz q) lkr
    (ler fun m => by
      cases m with
      | zero => simp [lky, lkz, la4]
      | succ k =>
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply, lky, lkz,
          la4, one_smul, Finsupp.smul_single, smul_eq_mul]
        congr 1; rw [pow_succ']; ring)
    (ler fun m => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply, lky, lkr,
        la4, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [pow_succ'])
    (ler fun m => by
      cases m with
      | zero => simp [lky, lkz, lkr, la4]
      | succ k =>
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply, lkz, lkr,
          lky, la4, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one, ← Finsupp.single_sub]
        congr 1; ring)
    (ler fun m => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, lkz, lkr, lky, la4, one_smul,
        Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_sub, pow_succ']
      congr 1; ring)
def lce (q : ℝ) : (Podles q)ᵐᵒᵖ →+* Module.End ℂ (ℕ →₀ ℂ) := (lee q).1
lemma lb8 {q : ℝ} {x y : Wge0 q} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg Wge0.mk h
instance instModuleRightWge0 (q : ℝ) : Module (Podles q)ᵐᵒᵖ (Wge0 q) where
  smul r x := ⟨lce q r x.val⟩
  one_smul x := lb8 (by change lce q 1 x.val = x.val; rw [map_one]; rfl)
  mul_smul r s x := lb8 (by
    change lce q (r * s) x.val = lce q r (lce q s x.val)
    rw [map_mul]; rfl)
  smul_zero r := lb8 (map_zero (lce q r))
  smul_add r x y := lb8 (map_add (lce q r) x.val y.val)
  add_smul r s x := lb8 (by
    change lce q (r + s) x.val = lce q r x.val + lce q s x.val
    rw [map_add]; rfl)
  zero_smul x := lb8 (by change lce q 0 x.val = 0; rw [map_zero]; rfl)
def lq (q : ℝ) (m : ℕ) : Wge0 q := ⟨single m 1⟩
def las (q : ℝ) (c : ℂ) (x : Wge0 q) : Wge0 q := op (algebraMap ℂ (Podles q) c) • x
lemma la2 (q : ℝ) (c : ℂ) (x : Wge0 q) : (las q c x).val = c • x.val :=
  DFunLike.congr_fun ((lee q).2.2.2.2 c) x.val
lemma lh1 (q : ℝ) (m : ℕ) :
    op (pA q) • lq q m = las q (xi q ^ m) (lq q m) :=
  lb8 <| by
    rw [la2]
    refine (DFunLike.congr_fun (lee q).2.1 (single m 1)).trans ?_
    simp [lq, lky, la4]
lemma lju (q : ℝ) (m : ℕ) :
    op (pBs q) • lq q m = lq q (m + 1) :=
  lb8 <| (DFunLike.congr_fun (lee q).2.2.2.1 (single m 1)).trans
    (by simp [lq, lkr, la4])
lemma lhv (q : ℝ) :
    op (pB q) • lq q 0 = 0 :=
  lb8 <| (DFunLike.congr_fun (lee q).2.2.1 (single 0 1)).trans
    (by simp [lkz, la4]; rfl)
lemma lhw (q : ℝ) (m : ℕ) :
    op (pB q) • lq q (m + 1) = las q (xi q ^ (m + 1) * (1 - xi q ^ (m + 1))) (lq q m) :=
  lb8 <| by
    rw [la2]
    refine (DFunLike.congr_fun (lee q).2.2.1 (single (m + 1) 1)).trans ?_
    simp [lq, lkz, la4, Finsupp.smul_single]
lemma la3 {q : ℝ} {M : Type} [AddCommGroup M] [Module (Podles q)ᵐᵒᵖ M]
    (v : M) (lam : ℂ)
    (hv : op (pA q) • v = op (algebraMap ℂ (Podles q) lam) • v)
    (f : ℂ[X]) :
    op (lc q f) • v = op (algebraMap ℂ (Podles q) (eval lam f)) • v := by
  have hcomm : ∀ c : ℂ, op (pA q) •
      (op (algebraMap ℂ (Podles q) c) • v) =
      op (algebraMap ℂ (Podles q) c) • (op (pA q) • v) := fun c => by
    rw [← mul_smul, ← mul_smul, ← op_mul, ← op_mul, Algebra.commutes]
  have hpow : ∀ n : ℕ, op (pA q ^ n) • v = op (algebraMap ℂ (Podles q) (lam ^ n)) • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, op_mul, mul_smul, ih, hcomm, hv, ← mul_smul,
        ← op_mul, ← map_mul, mul_comm, pow_succ]
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, op_add, add_smul, hf, hg, eval_add, map_add, op_add, add_smul]
  | monomial n c =>
    have hc : lc q (Polynomial.C c) = algebraMap ℂ (Podles q) c := by simp [lc]
    have hcommn : ∀ (c : ℂ) (x : Podles q), op x • (op (algebraMap ℂ (Podles q) c) • v) =
          op (algebraMap ℂ (Podles q) c) • (op x • v) := fun c x => by
      rw [← mul_smul, ← mul_smul, ← op_mul, ← op_mul, Algebra.commutes]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, lfu, hc,
      eval_mul, eval_C, eval_pow, eval_X,
      op_mul, mul_smul, hcommn, hpow, ← mul_smul, ← op_mul, ← map_mul, mul_comm]
lemma lf2 (q : ℝ) (m : ℕ) (f : ℂ[X]) :
    op (lc q f) • lq q m = las q (eval (xi q ^ m) f) (lq q m) :=
  la3 (lq q m) (xi q ^ m) (lh1 q m) f
lemma lej (q : ℝ) :
    ∀ m : ℕ, op (pBs q ^ m) • lq q 0 = lq q m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, op_mul, mul_smul, lej q m, lju]
def lau (q : ℝ) : Podles q →ₗ[(Podles q)ᵐᵒᵖ] Wge0 q where
  toFun d := op d • lq q 0
  map_add' a b := by rw [op_add, add_smul]
  map_smul' r a := by
    change op (a * r.unop) • lq q 0 = r • (op a • lq q 0)
    rw [← mul_smul]; rfl
lemma ldi (lam : ℂ) (hlam : lam ≠ 0) (f : ℂ[X]) :
    ∃ g : ℂ[X], f = (1 - Polynomial.C lam * Polynomial.X) * g + Polynomial.C (eval lam⁻¹ f) := by
  have hdvd : (Polynomial.X - Polynomial.C lam⁻¹) ∣
      (f - Polynomial.C (eval lam⁻¹ f)) := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_sub, eval_C, sub_self]
  rcases hdvd with ⟨g₀, hg₀⟩
  refine ⟨Polynomial.C (-lam⁻¹) * g₀, ?_⟩
  have hlin : (1 - Polynomial.C lam * Polynomial.X) * Polynomial.C (-lam⁻¹) =
      Polynomial.X - Polynomial.C lam⁻¹ := by
    have hmul : Polynomial.C lam * Polynomial.C (-lam⁻¹) = -1 := by
      rw [← Polynomial.C_mul, mul_neg, mul_inv_cancel₀ hlam, map_neg, map_one]
    calc (1 - Polynomial.C lam * Polynomial.X) * Polynomial.C (-lam⁻¹)
        = Polynomial.C (-lam⁻¹) -
            (Polynomial.C lam * Polynomial.C (-lam⁻¹)) * Polynomial.X := by ring
      _ = Polynomial.X - Polynomial.C lam⁻¹ := by rw [hmul, map_neg]; ring
  rw [← mul_assoc, hlin, ← hg₀, sub_add_cancel]
lemma lgb {q : ℝ} (hq0 : 0 < q) :
    Function.Surjective (lau q) ∧ LinearMap.range (le2 q) = LinearMap.ker (lau q) := by
  let I := LinearMap.range (le2 q)
  have h1A : 1 - pA q ∈ I := lfx q
  have hB : pB q ∈ I := li0 q
  have hsurj : Function.Surjective (lau q) := fun w => by
    have hind : ∀ v : ℕ →₀ ℂ, ∃ d : Podles q, (lau q d).val = v := fun v => by
      induction v using Finsupp.induction with
      | zero => exact ⟨0, by rw [map_zero]; rfl⟩
      | single_add m c g _ _ ih =>
        rcases ih with ⟨d, hd⟩
        refine ⟨c • pBs q ^ m + d, ?_⟩
        have h2 : lau q (c • pBs q ^ m) = las q c (lq q m) := by
          change op (c • pBs q ^ m) • lq q 0 = _
          rw [Algebra.smul_def, Algebra.commutes, op_mul, mul_smul, lej]; rfl
        rw [map_add]
        have hval : (lau q (c • pBs q ^ m) + lau q d).val =
            (lau q (c • pBs q ^ m)).val + (lau q d).val := rfl
        rw [hval, h2, la2, hd]
        simp [lq]
    obtain ⟨d, hd⟩ := hind w.val
    exact ⟨d, lb8 hd⟩
  have hker : I ≤ LinearMap.ker (lau q) := by
    rintro _ ⟨x, rfl⟩
    change lau q (x.1 (0 : Fin 2)) = 0
    rw [lf0 q x, map_add]
    have h1 : lau q ((1 - pA q) * x.1 (0 : Fin 2)) = 0 := by
      show op ((1 - pA q) * x.1 (0 : Fin 2)) • lq q 0 = 0
      rw [op_mul, mul_smul]
      have h0 : op (1 - pA q) • lq q 0 = 0 := by
        rw [op_sub, sub_smul, op_one, one_smul, lh1, pow_zero]
        exact lb8 (by
          show (lq q 0).val - (las q 1 (lq q 0)).val = 0
          rw [la2, one_smul, sub_self])
      rw [h0, smul_zero]
    have h2 : lau q (pB q * x.1 (1 : Fin 2)) = 0 := by
      show op (pB q * x.1 (1 : Fin 2)) • lq q 0 = 0
      rw [op_mul, mul_smul, lhv, smul_zero]
    rw [h1, h2, add_zero]
  refine ⟨hsurj, le_antisymm hker ?_⟩
  intro d hd
  let pbsSum : (ℕ →₀ ℂ) → Podles q := fun r => r.sum fun m c => c • pBs q ^ m
  have hpbsAdd : ∀ r₁ r₂, pbsSum (r₁ + r₂) = pbsSum r₁ + pbsSum r₂ := fun r₁ r₂ =>
    Finsupp.sum_add_index' (fun _ => zero_smul ℂ _) (fun _ _ _ => add_smul _ _ _)
  have hpbsSingle : ∀ m c, pbsSum (single m c) = c • pBs q ^ m := fun m c =>
    sum_single_index (zero_smul ℂ _)
  have hterm : ∀ (k : ℤ) (f : ℂ[X]), ∃ r : ℕ →₀ ℂ,
      lah q (single k f) - pbsSum r ∈ I := fun k f => by
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · rcases m with _ | m
      · obtain ⟨g, hg⟩ := ldi 1 one_ne_zero f
        let ev1 := eval 1 f
        have hg' : f = (1 - Polynomial.C 1 * Polynomial.X) * g + Polynomial.C ev1 := by
          simpa [ev1] using hg
        refine ⟨single 0 ev1, ?_⟩
        rw [lv, Int.ofNat_zero, lc7, one_mul, hg', map_add, map_mul, hpbsSingle]
        have hsub : lc q (1 - Polynomial.C 1 * Polynomial.X) * lc q g +
            lc q (Polynomial.C ev1) - ev1 • pBs q ^ 0 = (1 - pA q) * lc q g := by
          simp [lc, algebraMap_eq_smul_one]
        rw [hsub]
        exact I.smul_mem (op (lc q g)) h1A
      · refine ⟨0, ?_⟩
        have hz0 : pbsSum 0 = 0 := Finsupp.sum_zero_index
        rw [hz0, sub_zero, lv, lx, pow_succ', mul_assoc]
        exact I.smul_mem (op (pB q ^ m * lc q f)) hB
    · obtain ⟨g, hg⟩ := ldi (xi q ^ (-(m : ℤ))) (lbm hq0 _) f
      let evm := eval (xi q ^ m) f
      have hg' : f = (1 - Polynomial.C (xi q ^ (-(m : ℤ))) * Polynomial.X) * g +
          Polynomial.C evm := by
        have hinv : (xi q ^ (-(m : ℤ)))⁻¹ = xi q ^ m := by rw [zpow_neg, inv_inv, zpow_natCast]
        rw [hinv] at hg; exact hg
      refine ⟨single m evm, ?_⟩
      rw [lv, lh, hg', map_add, map_mul, mul_add, ← mul_assoc, hpbsSingle]
      have hcomm : pBs q ^ m * lc q (1 - Polynomial.C (xi q ^ (-(m : ℤ))) * Polynomial.X) =
          (1 - pA q) * pBs q ^ m := by
        have h := lb6 hq0 (1 - Polynomial.X) (-(m : ℤ))
        rw [lh] at h
        have hl : lc q (1 - Polynomial.X) = 1 - pA q := by simp [lc]
        have hr : lf q (-(m : ℤ)) (1 - Polynomial.X) =
            1 - Polynomial.C (xi q ^ (-(m : ℤ))) * Polynomial.X := by
          simp [lf, Algebra.smul_def]
        rw [hl, hr] at h
        exact h.symm
      rw [hcomm, mul_assoc]
      have hc : pBs q ^ m * lc q (Polynomial.C evm) = evm • pBs q ^ m := by
        rw [lc, aeval_C, Algebra.smul_def, Algebra.commutes]
      rw [hc, add_sub_cancel_right]
      exact I.smul_mem (op (pBs q ^ m * lc q g)) h1A
  have hmod : ∀ v : lbh, ∃ r : ℕ →₀ ℂ, lah q v - pbsSum r ∈ I := fun v => by
    induction v using Finsupp.induction with
    | zero =>
      refine ⟨0, ?_⟩
      have hz0 : pbsSum 0 = 0 := Finsupp.sum_zero_index
      rw [map_zero, hz0, sub_zero]; exact I.zero_mem
    | single_add k f g _ _ ih =>
      obtain ⟨r₁, hr₁⟩ := hterm k f
      obtain ⟨r₂, hr₂⟩ := ih
      refine ⟨r₁ + r₂, ?_⟩
      rw [map_add, hpbsAdd, add_sub_add_comm]
      exact I.add_mem hr₁ hr₂
  obtain ⟨r, hr⟩ := hmod (ly hq0 d)
  rw [lax hq0] at hr
  have hr0 : lau q (pbsSum r) = 0 := by
    have h1 : lau q (d - pbsSum r) = 0 := hker hr
    rw [map_sub, show lau q d = 0 from hd, zero_sub, neg_eq_zero] at h1
    exact h1
  have hrv : ∀ s : ℕ →₀ ℂ, (lau q (pbsSum s)).val = s := fun s => by
    induction s using Finsupp.induction with
    | zero =>
      have hz0 : pbsSum 0 = 0 := Finsupp.sum_zero_index
      rw [hz0, map_zero]; rfl
    | single_add m c g _ _ ih =>
      rw [hpbsAdd, map_add]
      change (lau q (pbsSum (single m c))).val + (lau q (pbsSum g)).val = _
      rw [ih, hpbsSingle]
      have h2 : lau q (c • pBs q ^ m) = las q c (lq q m) := by
        change op (c • pBs q ^ m) • lq q 0 = _
        rw [Algebra.smul_def, Algebra.commutes, op_mul, mul_smul, lej]; rfl
      rw [h2, la2]
      simp [lq, Finsupp.smul_single]
  have hreq : r = 0 := by rw [← hrv r, hr0]; rfl
  have hz0 : pbsSum 0 = 0 := Finsupp.sum_zero_index
  rwa [hreq, hz0, sub_zero] at hr
lemma llz {q : ℝ} (hq0 : 0 < q) :
    RightSES (Podles q) (lj (laz q)) (lj (l0 (Podles q) 1)) (Wge0 q) := by
  let e1 : lj (l0 (Podles q) 1) ≃ₗ[(Podles q)ᵐᵒᵖ] Podles q :=
    (ldl (Podles q) 1).trans (ley (Podles q))
  obtain ⟨hsurj, hex⟩ := lgb hq0
  refine ⟨⟨e1.symm.toLinearMap.comp (le2 q), (lau q).comp e1.toLinearMap,
    e1.symm.injective.comp (lj0 hq0), hsurj.comp e1.surjective, ?_⟩⟩
  ext x
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨z, rfl⟩
    have h : le2 q z ∈ LinearMap.ker (lau q) := hex ▸ ⟨z, rfl⟩
    simpa using h
  · have h : e1 x ∈ LinearMap.range (le2 q) := hex.symm ▸ hx
    rcases h with ⟨z, hz⟩
    exact ⟨z, e1.injective (by simpa using hz)⟩
structure Wlt0 (q : ℝ) where
  val : ℕ →₀ ℂ
def lm9 (q : ℝ) : Wlt0 q ≃ (ℕ →₀ ℂ) where
  toFun := Wlt0.val
  invFun := Wlt0.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl
instance (q : ℝ) : AddCommGroup (Wlt0 q) := (lm9 q).addCommGroup
def ll0 (q : ℝ) : Module.End ℂ (ℕ →₀ ℂ) := lgp fun k => single k (xi q ^ (-((k + 1 : ℕ) : ℤ)))
def llp : Module.End ℂ (ℕ →₀ ℂ) := lgp fun k => single (k + 1) 1
def lje (q : ℝ) : Module.End ℂ (ℕ →₀ ℂ) := lgp fun k =>
    match k with
    | 0 => 0
    | m + 1 =>
      single m (xi q ^ (-((m + 1 : ℕ) : ℤ)) * (1 - xi q ^ (-((m + 1 : ℕ) : ℤ))))
lemma lbg {q : ℝ} {x y : Wlt0 q} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg Wlt0.mk h
def lef {q : ℝ} (hq0 : 0 < q) := li7 (ll0 q) llp (lje q)
    (ler fun k => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply, ll0, llp,
        la4, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      congr 1
      rw [← zpow_one_add₀ (la5 hq0)]
      exact congrArg (xi q ^ ·) (by omega))
    (ler fun k => by
      cases k with
      | zero => simp [ll0, lje, la4]
      | succ m =>
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply, ll0, lje,
          la4, one_smul, Finsupp.smul_single, smul_eq_mul]
        congr 1
        have hz : xi q * xi q ^ (-((m + 1 + 1 : ℕ) : ℤ)) = xi q ^ (-((m + 1 : ℕ) : ℤ)) := by
          rw [← zpow_one_add₀ (la5 hq0)]
          exact congrArg (xi q ^ ·) (by omega)
        rw [← mul_assoc, hz, mul_comm])
    (ler fun k => by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply, ll0, llp,
        lje, la4, one_smul, Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_sub]
      congr 1; ring)
    (ler fun k => by
      cases k with
      | zero =>
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, ll0, llp, lje, la4, one_smul, map_zero,
          Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_sub]
        have h1 : xi q ^ (-((0 + 1 : ℕ) : ℤ)) = (xi q)⁻¹ := by simp
        rw [h1, mul_inv_cancel₀ (la5 hq0)]
        have h2 : xi q ^ 2 * ((xi q)⁻¹ * (xi q)⁻¹) = 1 := by
          field_simp [la5 hq0]
        rw [h2, sub_self, single_zero]
      | succ m =>
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sub_apply,
          LinearMap.smul_apply, ll0, llp, lje, la4, one_smul,
          Finsupp.smul_single, smul_eq_mul, ← Finsupp.single_sub]
        congr 1
        have hz : xi q * xi q ^ (-((m + 1 + 1 : ℕ) : ℤ)) = xi q ^ (-((m + 1 : ℕ) : ℤ)) := by
          rw [← zpow_one_add₀ (la5 hq0)]
          exact congrArg (xi q ^ ·) (by omega)
        have hcalc : xi q ^ (-((m + 1 : ℕ) : ℤ)) * (1 - xi q ^ (-((m + 1 : ℕ) : ℤ))) =
            xi q * xi q ^ (-((m + 1 + 1 : ℕ) : ℤ)) - xi q ^ 2 * (xi q ^ (-((m + 1 + 1 : ℕ) : ℤ)) *
                xi q ^ (-((m + 1 + 1 : ℕ) : ℤ))) := by
          rw [← hz]; ring
        simpa only [mul_one] using hcalc)
def lcf {q : ℝ} (hq0 : 0 < q) : (Podles q)ᵐᵒᵖ →+* Module.End ℂ (ℕ →₀ ℂ) := (lef hq0).1
instance instModuleRightWlt0 (q : ℝ) [hq : Fact (0 < q)] : Module (Podles q)ᵐᵒᵖ (Wlt0 q) where
  smul r x := ⟨lcf hq.out r x.val⟩
  one_smul x := lbg (by change lcf hq.out 1 x.val = x.val; rw [map_one]; rfl)
  mul_smul r s x := lbg (by
    change lcf hq.out (r * s) x.val = lcf hq.out r (lcf hq.out s x.val)
    rw [map_mul]; rfl)
  smul_zero r := lbg (map_zero (lcf hq.out r))
  smul_add r x y := lbg (map_add (lcf hq.out r) x.val y.val)
  add_smul r s x := lbg (by
    change lcf hq.out (r + s) x.val = lcf hq.out r x.val + lcf hq.out s x.val
    rw [map_add]; rfl)
  zero_smul x := lbg (by change lcf hq.out 0 x.val = 0; rw [map_zero]; rfl)
def lk (q : ℝ) (k : ℕ) : Wlt0 q := ⟨single k 1⟩
def lal (q : ℝ) [Fact (0 < q)] (c : ℂ) (x : Wlt0 q) : Wlt0 q := op (algebraMap ℂ (Podles q) c) • x
lemma l9 {q : ℝ} [hq : Fact (0 < q)] (c : ℂ) (x : Wlt0 q) :
    (lal q c x).val = c • x.val :=
  DFunLike.congr_fun ((lef hq.out).2.2.2.2 c) x.val
lemma ldj {q : ℝ} [hq : Fact (0 < q)] (k : ℕ) :
    op (pA q) • lk q k = lal q (xi q ^ (-((k + 1 : ℕ) : ℤ))) (lk q k) :=
  lbg <| by
    rw [l9]
    refine (DFunLike.congr_fun (lef hq.out).2.1 (single k 1)).trans ?_
    simp [lk, ll0, la4]
lemma lkc {q : ℝ} [hq : Fact (0 < q)] (k : ℕ) :
    op (pB q) • lk q k = lk q (k + 1) :=
  lbg <| (DFunLike.congr_fun (lef hq.out).2.2.1 (single k 1)).trans
    (by simp [lk, llp, la4])
lemma lfg {q : ℝ} [hq : Fact (0 < q)] :
    op (pBs q) • lk q 0 = 0 :=
  lbg <| (DFunLike.congr_fun (lef hq.out).2.2.2.1 (single 0 1)).trans
    (by simp [lje, la4]; rfl)
lemma le5 {q : ℝ} [hq : Fact (0 < q)] (k : ℕ) :
    op (pBs q) • lk q (k + 1) = lal q
        (xi q ^ (-((k + 1 : ℕ) : ℤ)) * (1 - xi q ^ (-((k + 1 : ℕ) : ℤ)))) (lk q k) :=
  lbg <| by
    rw [l9]
    refine (DFunLike.congr_fun (lef hq.out).2.2.2.1 (single (k + 1) 1)).trans ?_
    simp [lk, lje, la4, Finsupp.smul_single]
lemma lgc {q : ℝ} [Fact (0 < q)] :
    ∀ k : ℕ, op (pB q ^ k) • lk q 0 = lk q k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, op_mul, mul_smul, lgc k, lkc]
def lbi (q : ℝ) [Fact (0 < q)] : Podles q →ₗ[(Podles q)ᵐᵒᵖ] Wlt0 q where
  toFun d := op d • lk q 0
  map_add' a b := by rw [op_add, add_smul]
  map_smul' r a := by
    change op (a * r.unop) • lk q 0 = r • (op a • lk q 0)
    rw [← mul_smul]; rfl
lemma lgd {q : ℝ} [hq : Fact (0 < q)] :
    Function.Surjective (lbi q) ∧ LinearMap.range (le3 q) = LinearMap.ker (lbi q) := by
  have hq0 : 0 < q := hq.out
  let I := LinearMap.range (le3 q)
  have h1xA : 1 - xi q • pA q ∈ I := lfa q
  have hBs : pBs q ∈ I := lhr q
  have hker : I ≤ LinearMap.ker (lbi q) := by
    rintro _ ⟨x, rfl⟩
    change lbi q (x.1 (0 : Fin 2)) = 0
    rw [lf1 q x, map_add]
    have h1 : lbi q ((1 - xi q • pA q) * x.1 (0 : Fin 2)) = 0 := by
      show op ((1 - xi q • pA q) * x.1 (0 : Fin 2)) • lk q 0 = 0
      rw [op_mul, mul_smul]
      have h0 : op (1 - xi q • pA q) • lk q 0 = 0 := by
        have hpoly : 1 - xi q • pA q = lc q (1 - Polynomial.C (xi q) * Polynomial.X) := by
          simp [lc, Algebra.smul_def]
        rw [hpoly, la3 (lk q 0) _ (ldj 0)]
        refine lbg ?_
        change (lal q _ (lk q 0)).val = 0
        rw [l9]
        have hev : eval (xi q ^ (-((0 + 1 : ℕ) : ℤ)))
            (1 - Polynomial.C (xi q) * Polynomial.X) = 0 := by
          simp [mul_inv_cancel₀ (la5 hq0)]
        rw [hev, zero_smul]
      rw [h0, smul_zero]
    have h2 : lbi q (pBs q * x.1 (1 : Fin 2)) = 0 := by
      show op (pBs q * x.1 (1 : Fin 2)) • lk q 0 = 0
      rw [op_mul, mul_smul, lfg, smul_zero]
    rw [h1, h2, add_zero]
  let pbSum : (ℕ →₀ ℂ) → Podles q := fun r => r.sum fun k c => c • pB q ^ k
  have hpbAdd : ∀ r₁ r₂, pbSum (r₁ + r₂) = pbSum r₁ + pbSum r₂ := fun r₁ r₂ =>
    Finsupp.sum_add_index' (fun _ => zero_smul ℂ _) (fun _ _ _ => add_smul _ _ _)
  have hpbSingle : ∀ k c, pbSum (single k c) = c • pB q ^ k := fun k c =>
    sum_single_index (zero_smul ℂ _)
  have hcb : ∀ (c : ℂ) (k : ℕ), (lbi q (c • pB q ^ k)).val = single k c := fun c k => by
      have h2 : lbi q (c • pB q ^ k) = lal q c (lk q k) := by
        change op (c • pB q ^ k) • lk q 0 = _
        rw [Algebra.smul_def, Algebra.commutes, op_mul, mul_smul, lgc]
        rfl
      rw [h2, l9]
      simp [lk]
  have hsumVal : ∀ r : ℕ →₀ ℂ, (lbi q (pbSum r)).val = r := fun r => by
    induction r using Finsupp.induction with
    | zero =>
      have hz0 : pbSum 0 = 0 := Finsupp.sum_zero_index
      rw [hz0, map_zero]; rfl
    | single_add k c g _ _ ih =>
      rw [hpbAdd, map_add]
      change (lbi q (pbSum (single k c))).val + (lbi q (pbSum g)).val = _
      rw [hpbSingle, hcb, ih]
  refine ⟨fun w => ⟨pbSum w.val, lbg (hsumVal w.val)⟩, le_antisymm hker ?_⟩
  intro d hd
  have hterm : ∀ (n : ℤ) (f : ℂ[X]), ∃ r : ℕ →₀ ℂ,
      lah q (single n f) - pbSum r ∈ I := fun n f => by
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · obtain ⟨g, hg⟩ := ldi (xi q ^ ((k + 1 : ℕ) : ℤ))
        (lbm hq0 _) f
      have hinv : (xi q ^ ((k + 1 : ℕ) : ℤ))⁻¹ = xi q ^ (-((k + 1 : ℕ) : ℤ)) :=
        (zpow_neg (xi q) ((k + 1 : ℕ) : ℤ)).symm
      rw [hinv] at hg
      let ev := eval (xi q ^ (-((k + 1 : ℕ) : ℤ))) f
      refine ⟨single k ev, ?_⟩
      rw [lv, lx, hg, map_add, map_mul, mul_add, ← mul_assoc, hpbSingle]
      have hcomm : pB q ^ k * lc q (1 - Polynomial.C (xi q ^ ((k + 1 : ℕ) : ℤ)) *
          Polynomial.X) = (1 - xi q • pA q) * pB q ^ k := by
        have h := lb6 hq0 (1 - Polynomial.C (xi q) * Polynomial.X) (k : ℤ)
        rw [lx] at h
        have hl : lc q (1 - Polynomial.C (xi q) * Polynomial.X) = 1 - xi q • pA q := by
          simp [lc, Algebra.smul_def]
        have hr : lf q (k : ℤ) (1 - Polynomial.C (xi q) * Polynomial.X) =
            1 - Polynomial.C (xi q ^ ((k + 1 : ℕ) : ℤ)) * Polynomial.X := by
          have hz : xi q * xi q ^ (k : ℤ) = xi q ^ ((k + 1 : ℕ) : ℤ) := by
            rw [← zpow_one_add₀ (la5 hq0)]; exact congrArg (xi q ^ ·) (by omega)
          have hpc : lf q (k : ℤ) (Polynomial.C (xi q)) = Polynomial.C (xi q) := by
            simp [lf]
          rw [map_sub, map_one, map_mul, hpc, lcz, Algebra.smul_def, ← mul_assoc,
            show Polynomial.C (xi q) * (algebraMap ℂ ℂ[X]) (xi q ^ (k : ℤ)) =
              Polynomial.C (xi q ^ ((k + 1 : ℕ) : ℤ)) from by
                rw [← hz, map_mul]; rfl]
        rw [hl, hr] at h
        exact h.symm
      rw [hcomm, mul_assoc]
      have hc : pB q ^ k * lc q (Polynomial.C ev) = ev • pB q ^ k := by
        simp [lc, Algebra.smul_def, Algebra.commutes]
      rw [hc, add_sub_cancel_right]
      exact I.smul_mem (op (pB q ^ k * lc q g)) h1xA
    · rcases k with _ | k
      · obtain ⟨g, hg⟩ := ldi (xi q) (la5 hq0) f
        let ev := eval (xi q)⁻¹ f
        refine ⟨single 0 ev, ?_⟩
        rw [lv, Int.ofNat_zero, neg_zero, lc7, one_mul, hg, map_add, map_mul, hpbSingle]
        have hl : lc q (1 - Polynomial.C (xi q) * Polynomial.X) = 1 - xi q • pA q := by
          simp [lc, Algebra.smul_def]
        have hc : lc q (Polynomial.C ev) = ev • pB q ^ 0 := by
          simp [lc, algebraMap_eq_smul_one]
        rw [hl, hc, add_sub_cancel_right]
        exact I.smul_mem (op (lc q g)) h1xA
      · refine ⟨0, ?_⟩
        have hz0 : pbSum 0 = 0 := Finsupp.sum_zero_index
        rw [hz0, sub_zero, lv, lh, pow_succ', mul_assoc]
        exact I.smul_mem (op (pBs q ^ k * lc q f)) hBs
  have hmod : ∀ v : lbh, ∃ r : ℕ →₀ ℂ, lah q v - pbSum r ∈ I := fun v => by
    induction v using Finsupp.induction with
    | zero =>
      refine ⟨0, ?_⟩
      have hz0 : pbSum 0 = 0 := Finsupp.sum_zero_index
      rw [map_zero, hz0, sub_zero]; exact I.zero_mem
    | single_add n f g _ _ ih =>
      obtain ⟨r₁, hr₁⟩ := hterm n f
      obtain ⟨r₂, hr₂⟩ := ih
      refine ⟨r₁ + r₂, ?_⟩
      rw [map_add, hpbAdd, add_sub_add_comm]
      exact I.add_mem hr₁ hr₂
  obtain ⟨r, hr⟩ := hmod (ly hq0 d)
  rw [lax hq0] at hr
  have hr0 : lbi q (pbSum r) = 0 := by
    have h1 : lbi q (d - pbSum r) = 0 := hker hr
    rw [map_sub, show lbi q d = 0 from hd, zero_sub, neg_eq_zero] at h1
    exact h1
  have hreq : r = 0 := by rw [← hsumVal r, hr0]; rfl
  have hz0 : pbSum 0 = 0 := Finsupp.sum_zero_index
  rwa [hreq, hz0, sub_zero] at hr
lemma lm0 {q : ℝ} [hq : Fact (0 < q)] :
    RightSES (Podles q) (lj (lc9 q)) (lj (l0 (Podles q) 1)) (Wlt0 q) := by
  let e1 : lj (l0 (Podles q) 1) ≃ₗ[(Podles q)ᵐᵒᵖ] Podles q :=
    (ldl (Podles q) 1).trans (ley (Podles q))
  obtain ⟨hsurj, hex⟩ := lgd (q := q)
  refine ⟨⟨e1.symm.toLinearMap.comp (le3 q), (lbi q).comp e1.toLinearMap,
    e1.symm.injective.comp (lj1 hq.out), hsurj.comp e1.surjective, ?_⟩⟩
  ext x
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨z, rfl⟩
    have h : le3 q z ∈ LinearMap.ker (lbi q) := hex ▸ ⟨z, rfl⟩
    simpa using h
  · have h : e1 x ∈ LinearMap.range (le3 q) := hex.symm ▸ hx
    rcases h with ⟨z, hz⟩
    exact ⟨z, e1.injective (by simpa using hz)⟩
theorem podles_not_isCancelAdd {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ IsCancelAdd (VMonoid (Podles q)) := by
  have : Fact (0 < q) := ⟨hq0⟩
  let D := Podles q
  let φ : D →ₗ[Dᵐᵒᵖ] (Wge0 q × Wlt0 q) :=
    { toFun := fun d => (op d • lq q 0, op d • lk q 1)
      map_add' := fun a b => by simp [op_add, add_smul]
      map_smul' := fun r a => by
        apply Prod.ext <;>
        · change op (a * r.unop) • _ = r • (op a • _)
          rw [← mul_smul]; rfl }
  have hsmulC : ∀ (c : ℂ) (d : D), φ (c • d) = (las q c (φ d).1, lal q c (φ d).2) := fun c d => by
    have hcd : c • d = d * algebraMap ℂ D c := by rw [Algebra.smul_def, Algebra.commutes]
    rw [hcd]
    exact φ.map_smul (op (algebraMap ℂ D c)) d
  have hxi2_ne : 1 - xi q ^ 2 ≠ 0 := sub_ne_zero.mpr (by
      have hne := lct hq0 hq1 (k := 2) (by omega)
      simpa using hne.symm)
  have hxim2_ne : 1 - xi q ^ (-2 : ℤ) ≠ 0 :=
    sub_ne_zero.mpr (lct hq0 hq1 (k := -2) (by omega)).symm
  have hxim1_ne : xi q ^ (-1 : ℤ) * (1 - xi q ^ (-1 : ℤ)) ≠ 0 := mul_ne_zero (lbm hq0 (-1))
      (sub_ne_zero.mpr (lct hq0 hq1 (k := -1) (by omega)).symm)
  have he0_mem : (lq q 0, (0 : Wlt0 q)) ∈ LinearMap.range φ := by
    let g : ℂ[X] := 1 - Polynomial.C (xi q ^ 2) * Polynomial.X
    have hφg : φ (lc q g) = (las q (1 - xi q ^ 2) (lq q 0), 0) := by
      apply Prod.ext
      · change op (lc q g) • lq q 0 = _
        rw [lf2, pow_zero]
        have hev : eval 1 g = 1 - xi q ^ 2 := by simp [g]
        rw [hev]
      · change op (lc q g) • lk q 1 = 0
        rw [la3 (lk q 1) _ (ldj 1)]
        refine lbg ?_
        change (lal q _ (lk q 1)).val = 0
        rw [l9]
        have hev : eval (xi q ^ (-((1 + 1 : ℕ) : ℤ))) g = 0 := by
          have he2 : (-((1 + 1 : ℕ) : ℤ)) = -2 := by omega
          rw [he2]
          simp [g, zpow_neg, show xi q ^ (2 : ℤ) = xi q ^ 2 from rfl,
            mul_inv_cancel₀ (pow_ne_zero 2 (la5 hq0))]
        rw [hev, zero_smul]
    refine ⟨(1 - xi q ^ 2)⁻¹ • lc q g, ?_⟩
    rw [hsmulC, hφg]
    apply Prod.ext
    · exact lb8 (by
        rw [la2, la2, smul_smul, inv_mul_cancel₀ hxi2_ne, one_smul])
    · exact lbg (by rw [l9]; exact smul_zero _)
  have hf0_mem : ((0 : Wge0 q), lk q 0) ∈ LinearMap.range φ := by
    let g : ℂ[X] := 1 - Polynomial.X
    have hφg : φ (lc q g) = (0, lal q (1 - xi q ^ (-2 : ℤ)) (lk q 1)) := by
      apply Prod.ext
      · change op (lc q g) • lq q 0 = 0
        rw [lf2, pow_zero]
        exact lb8 (by rw [la2]; simp [g]; rfl)
      · change op (lc q g) • lk q 1 = _
        rw [la3 (lk q 1) _ (ldj 1)]
        have hev : eval (xi q ^ (-((1 + 1 : ℕ) : ℤ))) g = 1 - xi q ^ (-2 : ℤ) := by
          have he2 : (-((1 + 1 : ℕ) : ℤ)) = -2 := by omega
          rw [he2]; simp [g]
        rw [hev]; rfl
    have hf1 : ((0 : Wge0 q), lk q 1) ∈ LinearMap.range φ := by
      refine ⟨(1 - xi q ^ (-2 : ℤ))⁻¹ • lc q g, ?_⟩
      rw [hsmulC, hφg]
      apply Prod.ext
      · exact lb8 (by rw [la2]; exact smul_zero _)
      · exact lbg (by
          rw [l9, l9, smul_smul, inv_mul_cancel₀ hxim2_ne, one_smul])
    rcases hf1 with ⟨d₁, hd₁⟩
    let c₁ : ℂ := xi q ^ (-1 : ℤ) * (1 - xi q ^ (-1 : ℤ))
    refine ⟨c₁⁻¹ • (d₁ * pBs q), ?_⟩
    rw [hsmulC]
    have hd₁' : φ (d₁ * pBs q) = (0, lal q c₁ (lk q 0)) := by
      have hsm := φ.map_smul (op (pBs q)) d₁
      change φ (d₁ * pBs q) = op (pBs q) • φ d₁ at hsm
      rw [hsm, hd₁]
      apply Prod.ext
      · exact smul_zero _
      · simpa [c₁] using le5 (q := q) 0
    rw [hd₁']
    apply Prod.ext
    · exact lb8 (by rw [la2]; exact smul_zero _)
    · exact lbg (by
        rw [l9, l9, smul_smul, inv_mul_cancel₀ hxim1_ne, one_smul])
  have hφ_surj : Function.Surjective φ := fun ⟨w₁, w₂⟩ => by
    have hw₁ : (w₁, (0 : Wlt0 q)) ∈ LinearMap.range φ := by
      have hind : ∀ v : ℕ →₀ ℂ, (⟨v⟩, (0 : Wlt0 q)) ∈ LinearMap.range φ := fun v => by
        induction v using Finsupp.induction with
        | zero => exact ⟨0, by rw [map_zero]; rfl⟩
        | single_add m c g _ _ ih =>
          have hstep : (las q c (lq q m), (0 : Wlt0 q)) ∈ LinearMap.range φ := by
            have h1 := (LinearMap.range φ).smul_mem
              (op (pBs q ^ m * algebraMap ℂ D c)) he0_mem
            have heq : op (pBs q ^ m * algebraMap ℂ D c) •
                (lq q 0, (0 : Wlt0 q)) =
                (las q c (lq q m), 0) := by
              apply Prod.ext
              · show op (pBs q ^ m * algebraMap ℂ D c) • lq q 0 = _
                rw [op_mul, mul_smul, lej]; rfl
              · exact smul_zero _
            rwa [heq] at h1
          have hsum := (LinearMap.range φ).add_mem hstep ih
          convert hsum using 1
          apply Prod.ext
          · exact lb8 (by
              show single m c + g = (las q c (lq q m)).val + g
              rw [la2]; simp [lq])
          · simp
      exact hind w₁.val
    have hw₂ : ((0 : Wge0 q), w₂) ∈ LinearMap.range φ := by
      have hind : ∀ v : ℕ →₀ ℂ, ((0 : Wge0 q), ⟨v⟩) ∈ LinearMap.range φ := fun v => by
        induction v using Finsupp.induction with
        | zero => exact ⟨0, by rw [map_zero]; rfl⟩
        | single_add k c g _ _ ih =>
          have hstep : ((0 : Wge0 q), lal q c (lk q k)) ∈ LinearMap.range φ := by
            have h1 := (LinearMap.range φ).smul_mem
              (op (pB q ^ k * algebraMap ℂ D c)) hf0_mem
            have heq : op (pB q ^ k * algebraMap ℂ D c) •
                ((0 : Wge0 q), lk q 0) =
                ((0 : Wge0 q), lal q c (lk q k)) := by
              apply Prod.ext
              · exact smul_zero _
              · show op (pB q ^ k * algebraMap ℂ D c) • lk q 0 = _
                rw [op_mul, mul_smul, lgc]; rfl
            rwa [heq] at h1
          have hsum := (LinearMap.range φ).add_mem hstep ih
          convert hsum using 1
          apply Prod.ext
          · simp
          · exact lbg (by
              show single k c + g = (lal q c (lk q k)).val + g
              rw [l9]; simp [lk])
      exact hind w₂.val
    have htot := (LinearMap.range φ).add_mem hw₁ hw₂
    simpa using htot
  let P := LinearMap.ker φ
  let f1 := l0 D 1
  let e1 : lj f1 ≃ₗ[Dᵐᵒᵖ] D := (ldl D 1).trans (ley D)
  have hsesP : RightSES D P (lj f1) (Wge0 q × Wlt0 q) :=
    ⟨⟨e1.symm.toLinearMap.comp P.subtype, φ.comp e1.toLinearMap,
      e1.symm.injective.comp Subtype.val_injective, hφ_surj.comp e1.surjective, by
        ext x
        refine ⟨?_, fun hx => ⟨⟨e1 x, hx⟩, by simp⟩⟩
        rintro ⟨z, rfl⟩; simp⟩⟩
  let f11 := l5 f1 f1
  let bpbn := l5 (laz q) (lc9 q)
  obtain ⟨iPos, πPos, hiPos, hπPos, hexPos⟩ := (llz hq0).exists_maps
  obtain ⟨iNeg, πNeg, hiNeg, hπNeg, hexNeg⟩ := (lm0 (q := q)).exists_maps
  let eBP := lcc (laz q) (lc9 q)
  let eF11 := lcc f1 f1
  have hsesB : RightSES D (lj bpbn) (lj f11) (Wge0 q × Wlt0 q) :=
    ⟨⟨eF11.symm.toLinearMap.comp ((iPos.prodMap iNeg).comp eBP.toLinearMap),
      (πPos.prodMap πNeg).comp eF11.toLinearMap,
      eF11.symm.injective.comp ((hiPos.prodMap hiNeg).comp eBP.injective),
      (hπPos.prodMap hπNeg).comp eF11.surjective, by
        ext x
        refine ⟨?_, fun hx => ?_⟩
        · rintro ⟨z, rfl⟩
          simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
            LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.prodMap_apply]
          exact Prod.ext (LinearMap.mem_ker.mp (hexPos ▸ ⟨(eBP z).1, rfl⟩))
            (LinearMap.mem_ker.mp (hexNeg ▸ ⟨(eBP z).2, rfl⟩))
        · obtain ⟨z₁, hz₁⟩ := hexPos.symm ▸ (show (eF11 x).1 ∈ LinearMap.ker πPos from
            congrArg Prod.fst hx)
          obtain ⟨z₂, hz₂⟩ := hexNeg.symm ▸ (show (eF11 x).2 ∈ LinearMap.ker πNeg from
            congrArg Prod.snd hx)
          refine ⟨eBP.symm (z₁, z₂), eF11.injective ?_⟩
          simp [hz₁, hz₂]⟩⟩
  obtain ⟨eSch⟩ := lja f1 f11 hsesP hsesB
  obtain ⟨eBott⟩ := lei.mp (lfj q)
  let f2 := l0 D 2
  let eTot : (↥P × lj f11) ≃ₗ[Dᵐᵒᵖ] lj (l5 f2 f1) :=
    eSch.trans ((LinearEquiv.prodCongr eBott (LinearEquiv.refl Dᵐᵒᵖ _)).trans
      (lcc f2 f1).symm)
  obtain ⟨pP, _, ⟨eP⟩⟩ := lgv (P := ↥P) (Q := lj f11)
    (l5 f2 f1) eTot
  have hf11_f2 : IdemMvN f11 f2 := lc3 (Equiv.refl (Fin 2)) (by
    ext (i : Fin 2) (j : Fin 2); fin_cases i <;> fin_cases j <;> rfl)
  have hveq : lcv pP + lcv f2 = lcv f1 + lcv f2 := by
    have hm : IdemMvN (l5 pP f11) (l5 f2 f1) := lei.mpr
        ⟨(lcc pP f11).trans
          ((LinearEquiv.prodCongr eP.symm (LinearEquiv.refl Dᵐᵒᵖ _)).trans eTot)⟩
    rw [← ldq hf11_f2, lh8, ldq hm, ← lh8, ldq hf11_f2, add_comm]
  intro hcancel
  have hpP_eq : lcv pP = lcv f1 := add_right_cancel hveq
  obtain ⟨ePf1⟩ := lei.mp (llg.mp hpP_eq)
  let ψ : D ≃ₗ[Dᵐᵒᵖ] ↥P := e1.symm.trans (ePf1.symm.trans eP.symm)
  let x₀ : D := (ψ 1).1
  have hx₀P : φ x₀ = 0 := (ψ 1).2
  have hgen : ∀ z : D, φ z = 0 → ∃ y : D, x₀ * y = z := fun z hz => by
    let y : D := ψ.symm ⟨z, hz⟩
    refine ⟨y, ?_⟩
    have hy : ψ y = ⟨z, hz⟩ := ψ.apply_symm_apply ⟨z, hz⟩
    have hsm : ψ (1 * y) = op y • ψ 1 := ψ.map_smul (op y) 1
    rw [one_mul, hy] at hsm
    exact (congrArg Subtype.val hsm).symm
  let hPoly : ℂ[X] := (1 - Polynomial.X) * (1 - Polynomial.C (xi q ^ 2) * Polynomial.X)
  have hh0 : eval 0 hPoly ≠ 0 := by simp [hPoly]
  have hhP : φ (lc q hPoly) = 0 := by
    apply Prod.ext
    · change op (lc q hPoly) • lq q 0 = 0
      rw [lf2, pow_zero]
      exact lb8 (by rw [la2]; simp [hPoly]; rfl)
    · change op (lc q hPoly) • lk q 1 = 0
      rw [la3 (lk q 1) _ (ldj 1)]
      refine lbg ?_
      change (lal q _ (lk q 1)).val = 0
      rw [l9]
      have hev : eval (xi q ^ (-((1 + 1 : ℕ) : ℤ))) hPoly = 0 := by
        have he2 : (-((1 + 1 : ℕ) : ℤ)) = -2 := by omega
        rw [he2]
        simp [hPoly, zpow_neg, show xi q ^ (2 : ℤ) = xi q ^ 2 from rfl,
          mul_inv_cancel₀ (pow_ne_zero 2 (la5 hq0))]
      rw [hev, zero_smul]
  obtain ⟨y₁, hy₁⟩ := hgen (lc q hPoly) hhP
  obtain ⟨f, _, hxf, _, _⟩ := lhd hq0 hh0 hy₁
  have hfev : eval (xi q ^ (-2 : ℤ)) f = 0 := by
    have h2 : op (lc q f) • lk q 1 = 0 := by
      rw [← hxf]; exact congrArg Prod.snd hx₀P
    rw [la3 (lk q 1) _ (ldj 1)] at h2
    have h2v : (lal q _ (lk q 1)).val 1 = 0 := congrArg (fun w : Wlt0 q => w.val 1) h2
    rw [l9] at h2v
    have he2 : (-((1 + 1 : ℕ) : ℤ)) = -2 := by omega
    rw [he2] at h2v
    simpa [lk] using h2v
  let z₂ : D := (1 - pA q) * pBs q ^ 2
  have hz₂P : φ z₂ = 0 := by
    have hsm := φ.map_smul (op (pBs q ^ 2)) (1 - pA q)
    change φ z₂ = op (pBs q ^ 2) • φ (1 - pA q) at hsm
    rw [hsm]
    apply Prod.ext
    · change op (pBs q ^ 2) • (op (1 - pA q) • lq q 0) = 0
      have h0 : op (1 - pA q) • lq q 0 = 0 := by
        have hp : 1 - pA q = lc q (1 - Polynomial.X) := by simp [lc]
        rw [hp, lf2, pow_zero]
        exact lb8 (by rw [la2]; simp; rfl)
      rw [h0, smul_zero]
    · change op (pBs q ^ 2) • (op (1 - pA q) • lk q 1) = 0
      have hp : 1 - pA q = lc q (1 - Polynomial.X) := by simp [lc]
      rw [hp, la3 (lk q 1) _ (ldj 1)]
      have hcomm : ∀ (c : ℂ) (x : D) (w : Wlt0 q), op x • (op (algebraMap ℂ D c) • w) =
            op (algebraMap ℂ D c) • (op x • w) := fun c x w => by
        rw [← mul_smul, ← mul_smul, ← op_mul, ← op_mul, Algebra.commutes]
      rw [hcomm, sq, op_mul, mul_smul, le5 0]
      change op _ • (op (pBs q) •
        (op (algebraMap ℂ D _) • lk q 0)) = 0
      rw [hcomm, lfg, smul_zero, smul_zero]
  obtain ⟨y₂, hy₂⟩ := hgen z₂ hz₂P
  rw [hxf] at hy₂
  have hlhs : ly hq0 (lc q f * y₂) (-2) = lf q (-2) f * ly hq0 y₂ (-2) := by
    have h := liu hq0 (lc q f) y₂ (-2)
    rw [lez hq0] at h
    have h0 : f ≠ 0 := fun hf0 => by
      rw [hxf, hf0, map_zero, zero_mul] at hy₁
      have hh_zero : hPoly = 0 := ldu hq0 (hy₁.symm.trans (map_zero (lc q)).symm)
      exact hh0 (by rw [hh_zero, Polynomial.eval_zero])
    have hsupp : (single (0 : ℤ) f).support = {0} := by
      ext k; simp [h0]
    rw [h, hsupp, Finset.sum_singleton]
    simp only [Finsupp.single_eq_same, zero_add]
    by_cases hm : (-2 : ℤ) ∈ (ly hq0 y₂).support
    · rw [sum_eq_single (-2) (fun b _ hne => if_neg hne) (fun hn => (hn hm).elim), if_pos rfl]
      have hc1 : (laq hq0 0 (-2)).choose = 1 := (laq hq0 0 (-2)).choose_spec.2.2.1 (by simp)
      rw [hc1, one_mul]
    · rw [sum_eq_zero fun b hb => if_neg (fun he : b = -2 => hm (he ▸ hb)),
        Finsupp.notMem_support_iff.mp hm, mul_zero]
  have hrhs : ly hq0 z₂ (-2) = lf q (-2) (1 - Polynomial.X) := by
    have hz₂_eq : z₂ = la7 q (-2) * lc q (lf q (-2) (1 - Polynomial.X)) := by
      have h := lb6 hq0 (1 - Polynomial.X) (-2)
      have hl : lc q (1 - Polynomial.X) = 1 - pA q := by simp [lc]
      have hg : la7 q (-2) = pBs q ^ 2 := lh q 2
      rw [hl, hg] at h
      simpa [z₂, hg] using h
    rw [hz₂_eq, ldv hq0, Finsupp.single_eq_same]
  have hpoly_eq : lf q (-2) f * ly hq0 y₂ (-2) = lf q (-2) (1 - Polynomial.X) := by
    rw [← hlhs, hy₂, hrhs]
  have hev1 := congrArg (eval 1) hpoly_eq
  simp only [eval_mul, leq, mul_one, hfev, zero_mul, eval_sub, Polynomial.eval_one, eval_X] at hev1
  exact hxim2_ne hev1.symm
theorem podles_not_hasBassStableRankOne (q : ℝ) :
    ¬ HasBassStableRankOne (Podles q) := by
  let π : Podles q →ₐ[ℂ] ℂ[X] := lbb 0 Polynomial.X 0 (by simp) (by simp) (by simp) (by simp)
  have hπB : π (pB q) = Polynomial.X := laa _ _ _ _ _ _ _
  intro hsr
  have hunimod : pB q * pB q + (1 - pB q ^ 2) * 1 = 1 := by
    rw [mul_one, ← sq, add_sub_cancel]
  obtain ⟨c, u, hcu⟩ := hsr (pB q) (1 - pB q ^ 2) (pB q) 1 hunimod
  have hpoly : (Polynomial.X + (1 - Polynomial.X ^ 2) * π c) * π u = 1 := by
    have h := congrArg π hcu
    simpa [hπB] using h
  have hunit : IsUnit (Polynomial.X + (1 - Polynomial.X ^ 2) * π c) :=
    isUnit_iff_exists_inv.mpr ⟨π u, hpoly⟩
  have hdeg := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hunit)
  have hev1 := congrArg (eval 1) hdeg
  have hevm1 := congrArg (eval (-1)) hdeg
  simp only [eval_add, eval_mul, eval_sub, Polynomial.eval_one,
    eval_pow, eval_X, eval_C] at hev1 hevm1
  have hsame : (1 : ℂ) = -1 := by
    calc (1 : ℂ) = _ := by simpa using hev1
      _ = -1 := by simpa using hevm1.symm
  norm_num at hsame
end PodlesAlgebra
section PodlesK0Gen
lemma lgq {R : Type} [Ring R] {H : AddSubgroup (K0 R)}
    {M : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (q₀ q₁ : IdemMat R) (h0 : ln q₀ ∈ H) (h1 : ln q₁ ∈ H)
    (hses : RightSES R (lj q₁) (lj q₀) M)
    (τ : M →ₗ[Rᵐᵒᵖ] M) (hτ : Function.Injective τ) :
    lao H (M ⧸ LinearMap.range τ) := by
  rcases hses.exists_maps with ⟨ι, π, hι, hπ, hex⟩
  obtain ⟨Φ, hΦ⟩ := lc6 q₀ π hπ (τ.comp π)
  have hΦ_eq : ∀ x : lj q₀, π (Φ x) = τ (π x) := fun x => DFunLike.congr_fun hΦ x
  have hιπ : ∀ y : lj q₁, π (ι y) = 0 := fun y =>
    LinearMap.mem_ker.mp (by rw [← hex]; exact ⟨y, rfl⟩)
  have hΨ_ex : ∀ y : lj q₁, ∃ z : lj q₁, ι z = Φ (ι y) := fun y => by
    change Φ (ι y) ∈ LinearMap.range ι
    rw [hex, LinearMap.mem_ker, hΦ_eq, hιπ, map_zero]
  let Ψ : lj q₁ →ₗ[Rᵐᵒᵖ] lj q₁ :=
    { toFun := fun y => (hΨ_ex y).choose
      map_add' := fun a b => hι <| by
        calc ι (hΨ_ex (a + b)).choose = Φ (ι (a + b)) := (hΨ_ex (a + b)).choose_spec
          _ = Φ (ι a) + Φ (ι b) := by rw [map_add, map_add]
          _ = ι (hΨ_ex a).choose + ι (hΨ_ex b).choose := by
              rw [(hΨ_ex a).choose_spec, (hΨ_ex b).choose_spec]
          _ = ι ((hΨ_ex a).choose + (hΨ_ex b).choose) := (map_add ι _ _).symm
      map_smul' := fun r a => hι <| by
        calc ι (hΨ_ex (r • a)).choose = Φ (ι (r • a)) := (hΨ_ex (r • a)).choose_spec
          _ = r • Φ (ι a) := by rw [ι.map_smul, Φ.map_smul]
          _ = r • ι (hΨ_ex a).choose := by rw [(hΨ_ex a).choose_spec]
          _ = ι (r • (hΨ_ex a).choose) := (ι.map_smul r _).symm }
  let J := LinearMap.range τ
  let π₀ : lj q₀ →ₗ[Rᵐᵒᵖ] (M ⧸ J) := J.mkQ.comp π
  let K := LinearMap.ker π₀
  have hΦK : ∀ x : lj q₀, Φ x ∈ K := fun x => by
    show J.mkQ (π (Φ x)) = 0
    rw [hΦ_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨π x, rfl⟩
  have hιK : ∀ y : lj q₁, ι y ∈ K := fun y => by
    show J.mkQ (π (ι y)) = 0
    rw [hιπ, map_zero]
  let d₁ : (lj q₀ × lj q₁) →ₗ[Rᵐᵒᵖ] K :=
    { toFun := fun p => ⟨Φ p.1 + ι p.2, K.add_mem (hΦK p.1) (hιK p.2)⟩
      map_add' := fun a b => Subtype.ext (by
        show Φ (a.1 + b.1) + ι (a.2 + b.2) = (Φ a.1 + ι a.2) + (Φ b.1 + ι b.2)
        rw [map_add, map_add]; abel)
      map_smul' := fun r a => Subtype.ext (by
        show Φ (r • a.1) + ι (r • a.2) = r • (Φ a.1 + ι a.2)
        rw [Φ.map_smul, ι.map_smul, smul_add]) }
  have hd₁_surj : Function.Surjective d₁ := fun k => by
    have hk : π k.1 ∈ J := by
      have h0' : J.mkQ (π k.1) = 0 := k.2
      exact (Submodule.Quotient.mk_eq_zero J).mp h0'
    rcases hk with ⟨m, hm⟩
    obtain ⟨x, rfl⟩ := hπ m
    have hdiff : k.1 - Φ x ∈ LinearMap.range ι := by
      rw [hex, LinearMap.mem_ker, map_sub, hΦ_eq, hm, sub_self]
    rcases hdiff with ⟨y, hy⟩
    exact ⟨(x, y), Subtype.ext (by show Φ x + ι y = k.1; rw [hy, add_sub_cancel])⟩
  let d₂ : lj q₁ →ₗ[Rᵐᵒᵖ] (lj q₀ × lj q₁) :=
    { toFun := fun y => (ι y, -Ψ y)
      map_add' := fun a b => Prod.ext (map_add ι a b) (by
        show -Ψ (a + b) = -Ψ a + -Ψ b; rw [map_add, neg_add])
      map_smul' := fun r a => Prod.ext (ι.map_smul r a) (by
        show -Ψ (r • a) = r • -Ψ a; rw [Ψ.map_smul, smul_neg]) }
  have hd₂_inj : Function.Injective d₂ := fun a b hab => hι (congrArg Prod.fst hab)
  have hd_ex : LinearMap.range d₂ = LinearMap.ker d₁ := by
    ext p
    refine ⟨?_, fun hp => ?_⟩
    · rintro ⟨y, rfl⟩
      apply Subtype.ext
      show Φ (ι y) + ι (-Ψ y) = 0
      rw [map_neg, show ι (Ψ y) = Φ (ι y) from (hΨ_ex y).choose_spec, add_neg_cancel]
    · have hp0 : Φ p.1 + ι p.2 = 0 := congrArg Subtype.val hp
      have hτ0 : τ (π p.1) = 0 := by
        rw [← hΦ_eq]
        have h1' := congrArg π hp0
        rw [map_add, map_zero, hιπ, add_zero] at h1'
        exact h1'
      have hp1 : π p.1 = 0 := hτ (hτ0.trans τ.map_zero.symm)
      have hp1_mem : p.1 ∈ LinearMap.range ι := by rw [hex]; exact hp1
      obtain ⟨y, hy⟩ := hp1_mem
      have hp2 : p.2 = -Ψ y := hι <| by
        rw [map_neg, show ι (Ψ y) = Φ (ι y) from (hΨ_ex y).choose_spec, hy]
        exact eq_neg_of_add_eq_zero_right hp0
      exact ⟨y, Prod.ext hy hp2.symm⟩
  let e1 := lcc q₀ q₁
  refine ⟨q₀, l5 q₀ q₁, q₁, K, inferInstance, inferInstance,
    h0, by rw [lbw]; exact H.add_mem h0 h1, h1,
    ⟨⟨K.subtype, π₀, Subtype.val_injective, (Submodule.mkQ_surjective J).comp hπ,
      Submodule.range_subtype K⟩⟩,
    ⟨⟨e1.symm.toLinearMap.comp d₂, d₁.comp e1.toLinearMap,
      e1.symm.injective.comp hd₂_inj, hd₁_surj.comp e1.surjective, ?_⟩⟩⟩
  ext x
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨y, rfl⟩
    have h : d₂ y ∈ LinearMap.ker d₁ := hd_ex ▸ ⟨y, rfl⟩
    simpa using h
  · obtain ⟨y, hy⟩ := hd_ex.symm ▸ (show e1 x ∈ LinearMap.ker d₁ from hx)
    exact ⟨y, e1.injective (by simp [hy])⟩
def leg (R : Type) [Ring R] (S : Type) [AddCommGroup S] [Module Rᵐᵒᵖ S] : Prop :=
  ∀ x : S, x ≠ 0 → ∀ y : S, ∃ r : R, op r • x = y
lemma le6 {R : Type} [Ring R] {H : AddSubgroup (K0 R)}
    {S Q : Type} [AddCommGroup S] [Module Rᵐᵒᵖ S] [AddCommGroup Q] [Module Rᵐᵒᵖ Q]
    (hS : leg R S) (hSK : lao H S)
    (π : S →ₗ[Rᵐᵒᵖ] Q) (hπ : Function.Surjective π) :
    lao H Q := by
  by_cases hker : ∃ x : S, x ≠ 0 ∧ π x = 0
  · rcases hker with ⟨x, hx, hπx⟩
    have : Subsingleton Q := ⟨fun a b => by
      have hz : ∀ q : Q, q = 0 := fun q => by
        obtain ⟨y, rfl⟩ := hπ q
        obtain ⟨r, rfl⟩ := hS x hx y
        rw [π.map_smul, hπx, smul_zero]
      rw [hz a, hz b]⟩
    exact ldr H Q
  · have hinj : Function.Injective π := fun a b hab => by
      by_contra hne
      exact hker ⟨a - b, sub_ne_zero.mpr hne, by rw [map_sub, hab, sub_self]⟩
    exact lds (LinearEquiv.ofBijective π ⟨hinj, hπ⟩) hSK
lemma les {R : Type} [Ring R] {H : AddSubgroup (K0 R)}
    {S₁ S₂ Q M : Type}
    [AddCommGroup S₁] [Module Rᵐᵒᵖ S₁] [AddCommGroup S₂] [Module Rᵐᵒᵖ S₂]
    [AddCommGroup Q] [Module Rᵐᵒᵖ Q] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (hS₁ : leg R S₁) (hK₁ : lao H S₁)
    (hS₂ : leg R S₂) (hK₂ : lao H S₂)
    (ι : S₁ →ₗ[Rᵐᵒᵖ] Q) (π : Q →ₗ[Rᵐᵒᵖ] S₂)
    (hπ : Function.Surjective π) (hex : LinearMap.range ι = LinearMap.ker π)
    (f : Q →ₗ[Rᵐᵒᵖ] M) (hf : Function.Surjective f) :
    lao H M := by
  let N : Submodule Rᵐᵒᵖ M := LinearMap.range (f.comp ι)
  have hN : lao H ↥N := le6 hS₁ hK₁ (f.comp ι).rangeRestrict (LinearMap.surjective_rangeRestrict _)
  have hker : LinearMap.ker π ≤ LinearMap.ker (N.mkQ.comp f) := by
    rw [← hex]
    rintro _ ⟨s, rfl⟩
    show N.mkQ (f (ι s)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨s, rfl⟩
  choose sec hsec using hπ
  let g : S₂ →ₗ[Rᵐᵒᵖ] (M ⧸ N) :=
    { toFun := fun s => N.mkQ (f (sec s))
      map_add' := fun a b => by
        have h0 : sec (a + b) - (sec a + sec b) ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub, map_add, hsec, hsec, hsec, sub_self]
        have hm : (N.mkQ.comp f) (sec (a + b) - (sec a + sec b)) = 0 := hker h0
        rw [map_sub, map_add, sub_eq_zero] at hm
        exact hm
      map_smul' := fun r a => by
        have h0 : sec (r • a) - r • sec a ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub, π.map_smul, hsec, hsec, sub_self]
        have hm : (N.mkQ.comp f) (sec (r • a) - r • sec a) = 0 := hker h0
        rw [map_sub, LinearMap.map_smul, sub_eq_zero] at hm
        exact hm }
  have hg : Function.Surjective g := fun z => by
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective N z
    obtain ⟨x, rfl⟩ := hf m
    refine ⟨π x, ?_⟩
    have h0 : sec (π x) - x ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sub, hsec, sub_self]
    have hm : (N.mkQ.comp f) (sec (π x) - x) = 0 := hker h0
    rw [map_sub, sub_eq_zero] at hm
    exact hm
  exact lde N hN (le6 hS₂ hK₂ g hg)
def lc0 (q : ℝ) [hq : Fact (0 < q)] (k : ℤ) : RatFunc ℂ →+* RatFunc ℂ :=
  IsLocalization.map (M := nonZeroDivisors ℂ[X]) (T := nonZeroDivisors ℂ[X])
    (RatFunc ℂ) (lf q k).toRingHom
    (fun _ hs => mem_nonZeroDivisors_of_ne_zero
      (lcd hq.out k (nonZeroDivisors.ne_zero hs)))
lemma lbs (q : ℝ) [Fact (0 < q)] (k : ℤ) (f : ℂ[X]) :
    lc0 q k (algebraMap ℂ[X] (RatFunc ℂ) f) = algebraMap ℂ[X] (RatFunc ℂ) (lf q k f) :=
  IsLocalization.map_eq (T := nonZeroDivisors ℂ[X]) _ f
lemma lbc (q : ℝ) [Fact (0 < q)] :
    lc0 q 0 = RingHom.id (RatFunc ℂ) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors ℂ[X])
  refine RingHom.ext fun f => ?_
  simp only [RingHom.comp_apply, RingHom.id_apply, lbs, lft, AlgHom.coe_id, id_eq]
lemma lli (q : ℝ) [hq : Fact (0 < q)] (j k : ℤ) :
    (lc0 q j).comp (lc0 q k) = lc0 q (j + k) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors ℂ[X])
  refine RingHom.ext fun f => ?_
  simp only [RingHom.comp_apply, lbs, lbd hq.out]
lemma ljf (q : ℝ) [hq : Fact (0 < q)] (j k : ℤ) (r : RatFunc ℂ) :
    lc0 q j (lc0 q k r) = lc0 q (j + k) r :=
  DFunLike.congr_fun (lli q j k) r
lemma lge (q : ℝ) [Fact (0 < q)] (k : ℤ) {r : RatFunc ℂ} (hr : r ≠ 0) :
    lc0 q k r ≠ 0 :=
  (map_ne_zero (lc0 q k)).mpr hr
structure SkewLaur (q : ℝ) where
  val : ℤ →₀ RatFunc ℂ
lemma lap {q : ℝ} {x y : SkewLaur q} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg SkewLaur.mk h
def llj (q : ℝ) : SkewLaur q ≃ (ℤ →₀ RatFunc ℂ) where
  toFun := SkewLaur.val
  invFun := SkewLaur.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl
instance instAddCommGroupSkewLaur (q : ℝ) : AddCommGroup (SkewLaur q) := (llj q).addCommGroup
def lbp (q : ℝ) [Fact (0 < q)] (u v : ℤ →₀ RatFunc ℂ) : ℤ →₀ RatFunc ℂ :=
  u.sum fun d₁ r₁ => v.sum fun d₂ r₂ => single (d₁ + d₂) (lc0 q d₂ r₁ * r₂)
lemma leb (q : ℝ) [Fact (0 < q)] (d₁ d₂ : ℤ) (r₁ r₂ : RatFunc ℂ) :
    lbp q (single d₁ r₁) (single d₂ r₂) = single (d₁ + d₂) (lc0 q d₂ r₁ * r₂) := by
  unfold lbp
  rw [sum_single_index (by simp), sum_single_index (by simp)]
lemma le7 (q : ℝ) [Fact (0 < q)] (v : ℤ →₀ RatFunc ℂ) :
    lbp q 0 v = 0 := Finsupp.sum_zero_index
lemma lcy (q : ℝ) [Fact (0 < q)] (u : ℤ →₀ RatFunc ℂ) :
    lbp q u 0 = 0 := by
  unfold lbp; simp
lemma lek (q : ℝ) [Fact (0 < q)] (u₁ u₂ v : ℤ →₀ RatFunc ℂ) :
    lbp q (u₁ + u₂) v = lbp q u₁ v + lbp q u₂ v := by
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun d₁ a b => ?_)
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun d₂ r₂ => ?_
  rw [map_add, add_mul, Finsupp.single_add]
lemma lc4 (q : ℝ) [Fact (0 < q)] (u v₁ v₂ : ℤ →₀ RatFunc ℂ) :
    lbp q u (v₁ + v₂) = lbp q u v₁ + lbp q u v₂ := by
  unfold lbp
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun d₁ r₁ => ?_
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun d₂ a b => by
    rw [mul_add, Finsupp.single_add])
lemma ll9 (q : ℝ) [Fact (0 < q)] (u v w : ℤ →₀ RatFunc ℂ) :
    lbp q (lbp q u v) w = lbp q u (lbp q v w) := by
  induction u using Finsupp.induction with
  | zero => simp [le7]
  | single_add d₁ r₁ g₁ _ _ ihu =>
    simp only [lek, ihu, add_left_inj]
    clear ihu
    induction v using Finsupp.induction with
    | zero => simp [lcy, le7]
    | single_add d₂ r₂ g₂ _ _ ihv =>
      simp only [lc4, lek, ihv, add_left_inj]
      clear ihv
      induction w using Finsupp.induction with
      | zero => simp [lcy]
      | single_add d₃ r₃ g₃ _ _ ihw =>
        rw [lc4, lc4, lc4, ihw]
        congr 1
        simp only [leb]
        rw [add_assoc, map_mul, ljf, add_comm d₃ d₂, mul_assoc]
instance instRingSkewLaur (q : ℝ) [Fact (0 < q)] : Ring (SkewLaur q) :=
  { instAddCommGroupSkewLaur q with
    one := ⟨single 0 1⟩
    mul := fun x y => ⟨lbp q x.val y.val⟩
    zero_mul := fun x => lap (le7 q x.val)
    mul_zero := fun x => lap (lcy q x.val)
    left_distrib := fun a b c => lap (lc4 q a.val b.val c.val)
    right_distrib := fun a b c => lap (lek q a.val b.val c.val)
    mul_assoc := fun a b c => lap (ll9 q a.val b.val c.val)
    one_mul := fun a => lap <| by
      show lbp q (single 0 1) a.val = a.val
      induction a.val using Finsupp.induction with
      | zero => exact lcy q _
      | single_add d r g _ _ ih =>
        rw [lc4, leb, ih, zero_add, map_one, one_mul]
    mul_one := fun a => lap <| by
      show lbp q a.val (single 0 1) = a.val
      induction a.val using Finsupp.induction with
      | zero => exact le7 q _
      | single_add d r g _ _ ih =>
        rw [lek, leb, ih, add_zero, lbc, RingHom.id_apply, mul_one] }
def lcu (q : ℝ) (d : ℤ) (r : RatFunc ℂ) : SkewLaur q := ⟨single d r⟩
lemma lb1 (q : ℝ) [Fact (0 < q)] (d₁ d₂ : ℤ) (r₁ r₂ : RatFunc ℂ) :
    lcu q d₁ r₁ * lcu q d₂ r₂ = lcu q (d₁ + d₂) (lc0 q d₂ r₁ * r₂) :=
  lap (leb q d₁ d₂ r₁ r₂)
def l1 (f : ℂ[X]) : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) f
lemma lh0 : Function.Injective l1 := IsFractionRing.injective ℂ[X] (RatFunc ℂ)
lemma lk2 (q : ℝ) [Fact (0 < q)] (k : ℤ) (c : ℂ) :
    lc0 q k (l1 (Polynomial.C c)) = l1 (Polynomial.C c) := by
  unfold l1
  rw [lbs]
  congr 1
  simp [lf]
instance instAlgebraSkewLaur (q : ℝ) [Fact (0 < q)] : Algebra ℂ (SkewLaur q) where
  algebraMap :=
    { toFun := fun c => lcu q 0 (l1 (Polynomial.C c))
      map_one' := lap (by simp [lcu, l1]; rfl)
      map_zero' := lap (by simp [lcu, l1]; rfl)
      map_add' := fun a b => lap (by
        simp [lcu, l1, map_add, Finsupp.single_add]; rfl)
      map_mul' := fun a b => by
        rw [lb1, zero_add, lk2]
        unfold l1; rw [← map_mul, ← map_mul] }
  commutes' c x := by
    have hind : ∀ v : ℤ →₀ RatFunc ℂ, lcu q 0 (l1 (Polynomial.C c)) * ⟨v⟩ =
          ⟨v⟩ * lcu q 0 (l1 (Polynomial.C c)) := fun v => by
      induction v using Finsupp.induction with
      | zero =>
        change lcu q 0 _ * 0 = 0 * lcu q 0 _; simp
      | single_add d r g _ _ ih =>
        have hadd : (⟨single d r + g⟩ : SkewLaur q) = lcu q d r + ⟨g⟩ := rfl
        rw [hadd, mul_add, add_mul, ih, lb1, lb1, zero_add, add_zero,
          lk2, lbc, RingHom.id_apply, mul_comm]
    exact hind x.val
  smul c x := ⟨x.val.mapRange (fun r => l1 (Polynomial.C c) * r) (mul_zero _)⟩
  smul_def' c x := lap <| by
    show x.val.mapRange (fun r => l1 (Polynomial.C c) * r) (mul_zero _) =
      lbp q (single 0 (l1 (Polynomial.C c))) x.val
    induction x.val using Finsupp.induction with
    | zero => simp [lcy]
    | single_add d r g _ _ ih =>
      rw [Finsupp.mapRange_add (fun _ _ => mul_add _ _ _), lc4, ih,
        leb, zero_add, lk2, Finsupp.mapRange_single]
lemma lil (q : ℝ) [Fact (0 < q)] (c : ℂ) (d : ℤ) (r : RatFunc ℂ) :
    c • lcu q d r = lcu q d (l1 (Polynomial.C c) * r) :=
  lap (Finsupp.mapRange_single (hf := mul_zero _))
lemma ljg (q : ℝ) [Fact (0 < q)] (x y : SkewLaur q) (k : ℤ) :
    (x * y).val k = ∑ d₁ ∈ x.val.support, ∑ d₂ ∈ y.val.support,
        if d₁ + d₂ = k then lc0 q d₂ (x.val d₁) * y.val d₂ else 0 := by
  let ev : (ℤ →₀ RatFunc ℂ) →+ RatFunc ℂ :=
    { toFun := fun v => v k, map_zero' := rfl, map_add' := fun _ _ => rfl }
  show ev (lbp q x.val y.val) = _
  unfold lbp Finsupp.sum
  rw [map_sum]
  refine sum_congr rfl fun d₁ _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun d₂ _ => ?_
  change single (d₁ + d₂) (lc0 q d₂ (x.val d₁) * y.val d₂) k = _
  rw [single_apply]
lemma lj2 (q : ℝ) [Fact (0 < q)] {x y : SkewLaur q}
    {a₁ a₂ b₁ b₂ : ℤ}
    (hx : ∀ d ∈ x.val.support, a₁ ≤ d ∧ d ≤ a₂)
    (hy : ∀ d ∈ y.val.support, b₁ ≤ d ∧ d ≤ b₂)
    {k : ℤ} (hk : k ∈ (x * y).val.support) :
    a₁ + b₁ ≤ k ∧ k ≤ a₂ + b₂ := by
  have hne : (x * y).val k ≠ 0 := Finsupp.mem_support_iff.mp hk
  rw [ljg] at hne
  by_contra hbad
  refine hne (sum_eq_zero fun d₁ hd₁ => sum_eq_zero fun d₂ hd₂ => ?_)
  rw [if_neg]
  intro heq
  have h1 := hx d₁ hd₁; have h2 := hy d₂ hd₂
  exact hbad ⟨by omega, by omega⟩
lemma liv (q : ℝ) [Fact (0 < q)] (x y : SkewLaur q) (a b : ℤ)
    (huniq : ∀ d₁ ∈ x.val.support, ∀ d₂ ∈ y.val.support, d₁ + d₂ = a + b → d₁ = a ∧ d₂ = b) :
    (x * y).val (a + b) = lc0 q b (x.val a) * y.val b := by
  rw [ljg]
  by_cases ha : a ∈ x.val.support
  · by_cases hb : b ∈ y.val.support
    · rw [sum_eq_single a, sum_eq_single b, if_pos rfl]
      · intro d₂ hd₂ hne; exact if_neg fun h => hne (huniq a ha d₂ hd₂ h).2
      · intro h; exact (h hb).elim
      · intro d₁ hd₁ hne
        exact sum_eq_zero fun d₂ hd₂ => if_neg fun h => hne (huniq d₁ hd₁ d₂ hd₂ h).1
      · intro h; exact (h ha).elim
    · rw [Finsupp.notMem_support_iff.mp hb, mul_zero]
      exact sum_eq_zero fun d₁ hd₁ => sum_eq_zero fun d₂ hd₂ =>
        if_neg fun h => hb ((huniq d₁ hd₁ d₂ hd₂ h).2 ▸ hd₂)
  · rw [Finsupp.notMem_support_iff.mp ha, map_zero, zero_mul]
    exact sum_eq_zero fun d₁ hd₁ => sum_eq_zero fun d₂ hd₂ =>
      if_neg fun h => ha ((huniq d₁ hd₁ d₂ hd₂ h).1 ▸ hd₁)
lemma lav {q : ℝ} {x : SkewLaur q} (hx : x ≠ 0) :
    x.val.support.Nonempty :=
  Finsupp.support_nonempty_iff.mpr fun h => hx (lap h)
instance instIsDomainSkewLaur (q : ℝ) [Fact (0 < q)] : IsDomain (SkewLaur q) := by
  have : Nontrivial (SkewLaur q) := ⟨⟨0, 1, fun h => by
    have h1 : (0 : RatFunc ℂ) = 1 := by
      have h0 := congrArg (fun z : SkewLaur q => z.val 0) h
      change (0 : ℤ →₀ RatFunc ℂ) 0 = single (0 : ℤ) (1 : RatFunc ℂ) 0 at h0
      simp at h0
    exact zero_ne_one h1⟩⟩
  have : NoZeroDivisors (SkewLaur q) := ⟨fun {x y} hxy => by
    by_contra hne
    rcases not_or.mp hne with ⟨hx, hy⟩
    have hsx := lav hx
    have hsy := lav hy
    let a := x.val.support.max' hsx
    let b := y.val.support.max' hsy
    have htop := liv q x y a b fun d₁ hd₁ d₂ hd₂ _ => by
      have := Finset.le_max' _ d₁ hd₁; have := Finset.le_max' _ d₂ hd₂; omega
    have h0 : (x * y).val (a + b) = 0 := by rw [hxy]; rfl
    rw [h0] at htop
    exact mul_ne_zero
      (lge q b (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsx)))
      (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsy)) htop.symm⟩
  exact NoZeroDivisors.to_isDomain (SkewLaur q)
noncomputable def slWidth {q : ℝ} (x : SkewLaur q) : ℕ := by
  classical
  exact if hx : x = 0 then 0
    else (x.val.support.max' (lav hx) - x.val.support.min' (lav hx)).toNat
lemma lm3 (q : ℝ) [Fact (0 < q)] {b : SkewLaur q} (hb : b ≠ 0) :
    ∀ a : SkewLaur q, ∃ quo rem : SkewLaur q,
      a = b * quo + rem ∧ (rem = 0 ∨ slWidth rem < slWidth b) := by
  classical
  have hsb := lav hb
  let bMin := b.val.support.min' hsb
  let bMax := b.val.support.max' hsb
  have hble : bMin ≤ bMax := Finset.min'_le _ bMax (Finset.max'_mem _ hsb)
  have hbMax_ne : b.val bMax ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hsb)
  have hwb : (slWidth b : ℤ) = bMax - bMin := by
    simp only [slWidth, dif_neg hb]
    exact Int.toNat_of_nonneg (by omega)
  have hind : ∀ (w : ℕ) (a : SkewLaur q), slWidth a ≤ w →
      ∃ quo rem : SkewLaur q, a = b * quo + rem ∧ (rem = 0 ∨ slWidth rem < slWidth b) := by
    intro w
    induction w with
    | zero =>
      intro a haw
      by_cases ha : a = 0
      · exact ⟨0, 0, by simp [ha], Or.inl rfl⟩
      · by_cases hlt : 0 < slWidth b
        · exact ⟨0, a, by simp, Or.inr (lt_of_le_of_lt haw hlt)⟩
        · have hwb0 : slWidth b = 0 := by omega
          have hbeq : bMin = bMax := by omega
          have hsa := lav ha
          let aMax := a.val.support.max' hsa
          let aMin := a.val.support.min' hsa
          have ha_le : aMin ≤ aMax := Finset.min'_le _ aMax (Finset.max'_mem _ hsa)
          have hwa : (slWidth a : ℤ) = aMax - aMin := by
            simp only [slWidth, dif_neg ha]; exact Int.toNat_of_nonneg (by omega)
          have haeq : aMin = aMax := by
            have : slWidth a = 0 := by omega
            omega
          have hb_mon : b = lcu q bMax (b.val bMax) := lap <| Finsupp.ext fun d => by
            by_cases hd : d = bMax
            · subst hd; exact Finsupp.single_eq_same.symm
            · change b.val d = single bMax (b.val bMax) d
              rw [Finsupp.single_eq_of_ne hd]
              by_contra hm
              have := Finset.min'_le _ d (Finsupp.mem_support_iff.mpr hm)
              have := Finset.le_max' _ d (Finsupp.mem_support_iff.mpr hm)
              omega
          have ha_mon : a = lcu q aMax (a.val aMax) := lap <| Finsupp.ext fun d => by
            by_cases hd : d = aMax
            · subst hd; exact Finsupp.single_eq_same.symm
            · change a.val d = single aMax (a.val aMax) d
              rw [Finsupp.single_eq_of_ne hd]
              by_contra hm
              have := Finset.min'_le _ d (Finsupp.mem_support_iff.mpr hm)
              have := Finset.le_max' _ d (Finsupp.mem_support_iff.mpr hm)
              omega
          let k := aMax - bMax
          let r := (lc0 q k (b.val bMax))⁻¹ * a.val aMax
          refine ⟨lcu q k r, 0, ?_, Or.inl rfl⟩
          rw [add_zero, hb_mon, lb1, show bMax + k = aMax by omega,
            ← mul_assoc, mul_inv_cancel₀ (lge q k hbMax_ne), one_mul, ← ha_mon]
    | succ w ih =>
      intro a haw
      by_cases ha : a = 0
      · exact ⟨0, 0, by simp [ha], Or.inl rfl⟩
      · by_cases hlt : slWidth a < slWidth b
        · exact ⟨0, a, by simp, Or.inr hlt⟩
        · by_cases hle : slWidth a ≤ w
          · exact ih a hle
          · have hwa_eq : slWidth a = w + 1 := by omega
            have hsa := lav ha
            let aMin := a.val.support.min' hsa
            let aMax := a.val.support.max' hsa
            have ha_le : aMin ≤ aMax := Finset.min'_le _ aMax (Finset.max'_mem _ hsa)
            have hwa : (slWidth a : ℤ) = aMax - aMin := by
              simp only [slWidth, dif_neg ha]; exact Int.toNat_of_nonneg (by omega)
            let k := aMax - bMax
            let t := lcu q k ((lc0 q k (b.val bMax))⁻¹ * a.val aMax)
            let a' := a - b * t
            by_cases ha' : a' = 0
            · exact ⟨t, 0, by rw [add_zero, sub_eq_zero.mp ha'], Or.inl rfl⟩
            · have hsupp' : ∀ d ∈ a'.val.support, aMin ≤ d ∧ d ≤ aMax - 1 := by
                intro d hd
                have hne : a'.val d ≠ 0 := Finsupp.mem_support_iff.mp hd
                have hval : a'.val d = a.val d - (b * t).val d := rfl
                have hbt_bound : ∀ m ∈ (b * t).val.support, aMin ≤ m ∧ m ≤ aMax := by
                  intro m hm
                  have hbnd := lj2 q (x := b) (a₁ := bMin) (a₂ := bMax)
                    (fun i hi => ⟨Finset.min'_le _ i hi, Finset.le_max' _ i hi⟩)
                    (y := t) (b₁ := k) (b₂ := k)
                    (fun j hj => by
                      have hjk : j = k := by
                        by_contra hne'
                        exact Finsupp.mem_support_iff.mp hj (Finsupp.single_eq_of_ne hne')
                      omega) hm
                  omega
                have hge : aMin ≤ d := by
                  by_contra hlt'
                  have ha0 : a.val d = 0 := by
                    by_contra hm
                    exact hlt' (Finset.min'_le _ d (Finsupp.mem_support_iff.mpr hm))
                  have hbt0 : (b * t).val d = 0 := by
                    by_contra hm
                    exact hlt' (hbt_bound d (Finsupp.mem_support_iff.mpr hm)).1
                  exact hne (by rw [hval, ha0, hbt0, sub_zero])
                have hle_max : d ≤ aMax := by
                  by_contra hgt
                  have ha0 : a.val d = 0 := by
                    by_contra hm
                    exact hgt (Finset.le_max' _ d (Finsupp.mem_support_iff.mpr hm))
                  have hbt0 : (b * t).val d = 0 := by
                    by_contra hm
                    exact hgt (hbt_bound d (Finsupp.mem_support_iff.mpr hm)).2
                  exact hne (by rw [hval, ha0, hbt0, sub_zero])
                have hne_max : d ≠ aMax := by
                  rintro rfl
                  have htop := liv q b t bMax k fun d₁ hd₁ d₂ hd₂ _ => by
                    have hjk : d₂ = k := by
                      by_contra hne'
                      exact Finsupp.mem_support_iff.mp hd₂ (Finsupp.single_eq_of_ne hne')
                    have := Finset.le_max' _ d₁ hd₁
                    omega
                  have hbk : bMax + k = aMax := by omega
                  have ht_k : t.val k = (lc0 q k (b.val bMax))⁻¹ * a.val aMax :=
                    Finsupp.single_eq_same
                  rw [hbk, ht_k, ← mul_assoc, mul_inv_cancel₀ (lge q k hbMax_ne), one_mul] at htop
                  exact hne (by rw [hval, htop, sub_self])
                exact ⟨hge, by omega⟩
              have hwa'_le : slWidth a' ≤ w := by
                have hsa' := lav ha'
                have h1 := hsupp' _ (Finset.min'_mem _ hsa')
                have h2 := hsupp' _ (Finset.max'_mem _ hsa')
                simp only [slWidth, dif_neg ha']
                omega
              obtain ⟨q', r', hq', hr'⟩ := ih a' hwa'_le
              refine ⟨t + q', r', ?_, hr'⟩
              have ha_eq : a = b * t + a' := by simp [a']
              rw [ha_eq, hq', mul_add, add_assoc]
  exact fun a => hind (slWidth a) a le_rfl
lemma li8 (q : ℝ) [Fact (0 < q)]
    (J : Submodule (SkewLaur q)ᵐᵒᵖ (SkewLaur q)) :
    J = ⊥ ∨ ∃ g ∈ J, g ≠ 0 ∧ ∀ x ∈ J, ∃ y : SkewLaur q, x = g * y := by
  classical
  by_cases hex : ∃ n : ℕ, ∃ g ∈ J, g ≠ 0 ∧ slWidth g = n
  · right
    let n₀ := Nat.find hex
    obtain ⟨g, hgJ, hg0, hgw⟩ := Nat.find_spec hex
    refine ⟨g, hgJ, hg0, fun x hxJ => ?_⟩
    obtain ⟨quo, rem, hqr, hrem⟩ := lm3 q hg0 x
    rcases hrem with rfl | hlt
    · exact ⟨quo, by simpa using hqr⟩
    · by_cases hr0 : rem = 0
      · exact ⟨quo, by simpa [hr0] using hqr⟩
      · exfalso
        have hremJ : rem ∈ J := by
          rw [show rem = x - g * quo from eq_sub_of_add_eq' hqr.symm]
          exact J.sub_mem hxJ (J.smul_mem (op quo) hgJ)
        rw [hgw] at hlt
        exact Nat.find_min hex hlt ⟨rem, hremJ, hr0, rfl⟩
  · left
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    exact hex ⟨slWidth x, x, hx, hx0, rfl⟩
lemma lkd (q : ℝ) [Fact (0 < q)] :
    ∀ (m : ℕ) (S : Submodule (SkewLaur q)ᵐᵒᵖ (Fin m → SkewLaur q)),
      ∃ (r : ℕ), Nonempty ((Fin r → SkewLaur q) ≃ₗ[(SkewLaur q)ᵐᵒᵖ] ↥S) := by
  let L := SkewLaur q
  intro m
  induction m with
  | zero =>
    intro S
    refine ⟨0, ⟨ldd 0 0 (fun y => Subtype.ext (funext fun i => i.elim0))
      (fun x => funext fun i => i.elim0)⟩⟩
  | succ m ih =>
    intro S
    let π : ↥S →ₗ[Lᵐᵒᵖ] L :=
      { toFun := fun x => x.1 (Fin.last m)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let snoc0 : (Fin m → L) → (Fin (m + 1) → L) := fun v => Fin.snoc (α := fun _ => L) v 0
    have hsnoc_last : ∀ v, snoc0 v (Fin.last m) = 0 := fun v => by simp [snoc0]
    have hsnoc_cast : ∀ v (j : Fin m), snoc0 v j.castSucc = v j := fun v j => by simp [snoc0]
    have hsnoc_init_eq : ∀ v, Fin.init (snoc0 v) = v := fun v => by ext j; simp [Fin.init, snoc0]
    let S₀ : Submodule Lᵐᵒᵖ (Fin m → L) :=
      { carrier := { v | snoc0 v ∈ S }
        zero_mem' := by
          show snoc0 0 ∈ S
          have hz : snoc0 0 = 0 := by
            ext i; cases i using Fin.lastCases <;> simp [hsnoc_last, hsnoc_cast]
          rw [hz]; exact S.zero_mem
        add_mem' := fun {a b} ha hb => by
          show snoc0 (a + b) ∈ S
          have h : snoc0 (a + b) = snoc0 a + snoc0 b := by
            ext i; cases i using Fin.lastCases <;> simp [hsnoc_last, hsnoc_cast]
          rw [h]; exact S.add_mem ha hb
        smul_mem' := fun c {a} ha => by
          show snoc0 (c • a) ∈ S
          have h : snoc0 (c • a) = c • snoc0 a := by
            ext i; cases i using Fin.lastCases <;> simp [hsnoc_last, hsnoc_cast]
          rw [h]; exact S.smul_mem c ha }
    obtain ⟨r₀, ⟨e₀⟩⟩ := ih S₀
    have hsnoc_init : ∀ x : ↥S, π x = 0 → Fin.init x.1 ∈ S₀ ∧ snoc0 (Fin.init x.1) = x.1 :=
      fun x hx => by
        have heq : snoc0 (Fin.init x.1) = x.1 := by
          ext i; cases i using Fin.lastCases
          · rw [hsnoc_last]; exact hx.symm
          · rw [hsnoc_cast]; rfl
        exact ⟨by show snoc0 (Fin.init x.1) ∈ S; rw [heq]; exact x.2, heq⟩
    rcases li8 q (LinearMap.range π) with hbot | ⟨g, ⟨s₀, hs₀⟩, hg0, hgen⟩
    · have hπ0 : ∀ x : ↥S, π x = 0 := fun x =>
        (Submodule.mem_bot _).mp (by rw [← hbot]; exact ⟨x, rfl⟩)
      refine ⟨r₀, ⟨ldd
        { toFun := fun c => ⟨snoc0 (e₀ c).1, (e₀ c).2⟩
          map_add' := fun a b => Subtype.ext (by
            ext i; rw [map_add]; cases i using Fin.lastCases <;> simp [hsnoc_last, hsnoc_cast])
          map_smul' := fun c a => Subtype.ext (by
            ext i; rw [e₀.map_smul]; cases i using Fin.lastCases <;>
              simp [hsnoc_last, hsnoc_cast]) }
        { toFun := fun x => e₀.symm ⟨Fin.init x.1, (hsnoc_init x (hπ0 x)).1⟩
          map_add' := fun a b => by
            apply e₀.injective
            simp only [map_add, LinearEquiv.apply_symm_apply]
            exact Subtype.ext (funext fun _ => rfl)
          map_smul' := fun c a => by
            apply e₀.injective
            simp only [LinearEquiv.map_smul, LinearEquiv.apply_symm_apply]
            exact Subtype.ext (funext fun _ => rfl) }
        (fun x => Subtype.ext <| by
          show snoc0 (e₀ (e₀.symm ⟨Fin.init x.1, (hsnoc_init x (hπ0 x)).1⟩)).1 = x.1
          rw [LinearEquiv.apply_symm_apply]; exact (hsnoc_init x (hπ0 x)).2)
        (fun c => by
          apply e₀.injective
          change e₀ (e₀.symm ⟨Fin.init (snoc0 (e₀ c).1), _⟩) = e₀ c
          rw [LinearEquiv.apply_symm_apply]
          exact Subtype.ext (hsnoc_init_eq (e₀ c).1))⟩⟩
    · have hq_ex : ∀ x : ↥S, ∃ y : L, π x = g * y := fun x => hgen (π x) ⟨x, rfl⟩
      have hq_uniq : ∀ {y₁ y₂ : L}, g * y₁ = g * y₂ → y₁ = y₂ := fun h =>
        mul_left_cancel₀ hg0 h
      let coord : ↥S →ₗ[Lᵐᵒᵖ] L :=
        { toFun := fun x => (hq_ex x).choose
          map_add' := fun a b => hq_uniq <| by
            rw [mul_add, ← (hq_ex a).choose_spec, ← (hq_ex b).choose_spec,
              ← (hq_ex (a + b)).choose_spec, map_add]
          map_smul' := fun c a => hq_uniq <| by
            show g * (hq_ex (c • a)).choose = g * ((hq_ex a).choose * c.unop)
            rw [← mul_assoc, ← (hq_ex a).choose_spec, ← (hq_ex (c • a)).choose_spec]
            exact π.map_smul c a }
      have hrem0 : ∀ x : ↥S, π (x - op (coord x) • s₀) = 0 := fun x => by
        rw [map_sub, π.map_smul, hs₀]
        show π x - g * coord x = 0
        exact sub_eq_zero.mpr (hq_ex x).choose_spec
      refine ⟨r₀ + 1, ⟨ldd
        { toFun := fun c =>
            ⟨snoc0 (e₀ (Fin.init c)).1, (e₀ (Fin.init c)).2⟩ + op (c (Fin.last r₀)) • s₀
          map_add' := fun a b => Subtype.ext <| by
            have hinit : Fin.init (a + b) = Fin.init a + Fin.init b := rfl
            ext i
            change snoc0 (e₀ (Fin.init (a + b))).1 i + s₀.1 i * (a (Fin.last r₀) +
              b (Fin.last r₀)) =
              (snoc0 (e₀ (Fin.init a)).1 i + s₀.1 i * a (Fin.last r₀)) +
              (snoc0 (e₀ (Fin.init b)).1 i + s₀.1 i * b (Fin.last r₀))
            rw [hinit, map_add, mul_add]
            cases i using Fin.lastCases <;> simp [hsnoc_last, hsnoc_cast]; abel
          map_smul' := fun r a => Subtype.ext <| by
            have hinit : Fin.init (r • a) = r • Fin.init a := rfl
            ext i
            change snoc0 (e₀ (Fin.init (r • a))).1 i + s₀.1 i * (a (Fin.last r₀) * r.unop) =
              (snoc0 (e₀ (Fin.init a)).1 i + s₀.1 i * a (Fin.last r₀)) * r.unop
            rw [hinit, e₀.map_smul, add_mul, mul_assoc]
            congr 1
            cases i using Fin.lastCases <;> simp [hsnoc_last, hsnoc_cast] }
        { toFun := fun x =>
            Fin.snoc (α := fun _ => L) (e₀.symm ⟨Fin.init (x - op (coord x) • s₀).1,
              (hsnoc_init _ (hrem0 x)).1⟩) (coord x)
          map_add' := fun a b => by
            ext i; cases i using Fin.lastCases
            · simp [map_add]
            · rename_i j
              simp only [Fin.snoc_castSucc, Pi.add_apply]
              rw [← Pi.add_apply, ← map_add]
              refine congrFun (congrArg _ (Subtype.ext (funext fun k => ?_))) j
              change (a + b - op (coord (a + b)) • s₀).1 k.castSucc =
                (a.1 k.castSucc - s₀.1 k.castSucc * coord a) +
                  (b.1 k.castSucc - s₀.1 k.castSucc * coord b)
              rw [map_add]
              change (a.1 k.castSucc + b.1 k.castSucc) - s₀.1 k.castSucc * (coord a + coord b) = _
              rw [mul_add]; abel
          map_smul' := fun r a => by
            ext i; cases i using Fin.lastCases
            · simp [coord.map_smul]
            · rename_i j
              simp only [Fin.snoc_castSucc, Pi.smul_apply]
              rw [← Pi.smul_apply, ← e₀.symm.map_smul]
              refine congrFun (congrArg _ (Subtype.ext (funext fun k => ?_))) j
              change (r • a - op (coord (r • a)) • s₀).1 k.castSucc =
                (a.1 k.castSucc - s₀.1 k.castSucc * coord a) * r.unop
              rw [coord.map_smul]
              change (a.1 k.castSucc * r.unop) - s₀.1 k.castSucc * (coord a * r.unop) = _
              rw [sub_mul, mul_assoc] }
        (fun x => Subtype.ext <| by
          let rem : ↥S₀ := ⟨Fin.init (x - op (coord x) • s₀).1, (hsnoc_init _ (hrem0 x)).1⟩
          let v : Fin (r₀ + 1) → L := Fin.snoc (α := fun _ => L) (e₀.symm rem) (coord x)
          have hvi : Fin.init v = e₀.symm rem := by ext j; simp [v, Fin.init]
          have hvl : v (Fin.last r₀) = coord x := by simp [v]
          show snoc0 (e₀ (Fin.init v)).1 + (op (v (Fin.last r₀)) • s₀).1 = x.1
          rw [hvi, hvl, LinearEquiv.apply_symm_apply, (hsnoc_init _ (hrem0 x)).2]
          exact sub_add_cancel x.1 _)
        (fun c => by
          let z : ↥S := ⟨snoc0 (e₀ (Fin.init c)).1, (e₀ (Fin.init c)).2⟩ +
            op (c (Fin.last r₀)) • s₀
          have hcz : coord z = c (Fin.last r₀) := hq_uniq <| by
            rw [show g * coord z = π z from (hq_ex z).choose_spec.symm]
            change snoc0 (e₀ (Fin.init c)).1 (Fin.last m) +
              s₀.1 (Fin.last m) * c (Fin.last r₀) = g * c (Fin.last r₀)
            rw [hsnoc_last, zero_add, show s₀.1 (Fin.last m) = g from hs₀]
          ext i; cases i using Fin.lastCases
          · simpa [z] using hcz
          · rename_i j
            have hsub : z - op (coord z) • s₀ =
                ⟨snoc0 (e₀ (Fin.init c)).1, (e₀ (Fin.init c)).2⟩ := by
              rw [hcz]; exact add_sub_cancel_right _ _
            have harg : (⟨Fin.init (z - op (coord z) • s₀).1,
                (hsnoc_init _ (hrem0 z)).1⟩ : ↥S₀) = e₀ (Fin.init c) := by
              apply Subtype.ext
              show Fin.init (z - op (coord z) • s₀).1 = (e₀ (Fin.init c)).1
              rw [hsub]; exact hsnoc_init_eq _
            change Fin.snoc (α := fun _ => L)
              (e₀.symm ⟨Fin.init (z - op (coord z) • s₀).1,
                (hsnoc_init _ (hrem0 z)).1⟩) (coord z) j.castSucc = c j.castSucc
            rw [Fin.snoc_castSucc, harg, LinearEquiv.symm_apply_apply]; rfl)⟩⟩
def lca (q : ℝ) [hq : Fact (0 < q)] : Podles q →ₐ[ℂ] SkewLaur q := lbb
    (lcu q 0 (l1 Polynomial.X))
    (lcu q 1 1)
    (lcu q (-1) (l1 lae))
    (by
      rw [lb1, lb1, lil, zero_add, add_zero, mul_one, lbc, RingHom.id_apply, one_mul]
      congr 1
      unfold l1
      rw [lbs, lcz, zpow_one, Algebra.smul_def, map_mul]; rfl)
    (by
      rw [lb1, lb1, lil, add_zero, zero_add, lbc, RingHom.id_apply]
      congr 1
      unfold l1
      rw [lbs, lcz, zpow_neg_one, Algebra.smul_def, map_mul, ← mul_assoc, ← mul_assoc]
      have hmul : algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C (xi q)) *
          algebraMap ℂ[X] (RatFunc ℂ) ((algebraMap ℂ ℂ[X]) (xi q)⁻¹) = 1 := by
        rw [← map_mul]
        have : Polynomial.C (xi q) * (algebraMap ℂ ℂ[X]) (xi q)⁻¹ = 1 := by
          change Polynomial.C (xi q) * Polynomial.C (xi q)⁻¹ = 1
          rw [← map_mul, mul_inv_cancel₀ (la5 hq.out), map_one]
        rw [this, map_one]
      rw [hmul, one_mul, mul_comm])
    (by
      rw [lb1, show (1 : ℤ) + (-1) = 0 by omega, map_one, one_mul, sq, lb1,
        zero_add, lbc, RingHom.id_apply]
      apply lap
      show single 0 (l1 lae) = single 0 (l1 Polynomial.X) -
          single 0 (l1 Polynomial.X * l1 Polynomial.X)
      rw [← Finsupp.single_sub]
      congr 1; simp [lae, l1, sq])
    (by
      rw [lb1, show (-1 : ℤ) + 1 = 0 by omega, mul_one, sq, sq, lb1, zero_add,
        lbc, RingHom.id_apply, lil, lil]
      apply lap
      show single 0 (lc0 q 1 (l1 lae)) = single 0 _ - single 0 _
      rw [← Finsupp.single_sub]
      congr 1
      unfold l1
      rw [lbs, lae, map_sub, map_pow, lcz, zpow_one, Algebra.smul_def, Polynomial.algebraMap_eq]
      simp only [map_sub, map_mul, map_pow]; ring)
lemma ldw (q : ℝ) [Fact (0 < q)] (f : ℂ[X]) :
    lca q (lc q f) = lcu q 0 (l1 f) := by
  have hA : lca q (pA q) = lcu q 0 (l1 Polynomial.X) := lai _ _ _ _ _ _ _
  have hpow : ∀ n : ℕ, lca q (pA q) ^ n = lcu q 0 (l1 (Polynomial.X ^ n)) := by
    intro n
    induction n with
    | zero => simp [l1]; rfl
    | succ n ih =>
      rw [pow_succ, ih, hA, lb1, zero_add, lbc, RingHom.id_apply, pow_succ]
      unfold l1; rw [map_mul]
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg]
    exact lap (by
      show single 0 (l1 f) + single 0 (l1 g) = single 0 (l1 (f + g))
      unfold l1; rw [map_add, Finsupp.single_add])
  | monomial n c =>
    have hc : lc q (Polynomial.C c) = algebraMap ℂ (Podles q) c := by simp [lc]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, lfu, hc, map_mul, map_pow,
      hpow, AlgHom.commutes]
    change lcu q 0 (l1 (Polynomial.C c)) * lcu q 0 (l1 (Polynomial.X ^ n)) = _
    rw [lb1, zero_add, lbc, RingHom.id_apply]
    unfold l1; rw [map_mul]
def ldx (q : ℝ) : ℕ → ℂ[X]
  | 0 => 1
  | k + 1 => lf q (-1) (ldx q k) * lae
lemma lfy (q : ℝ) [hq : Fact (0 < q)] : ∀ k : ℕ, ldx q k ≠ 0
  | 0 => one_ne_zero
  | k + 1 => mul_ne_zero (lcd hq.out (-1) (lfy q k)) lhc
lemma lhe (q : ℝ) [Fact (0 < q)] :
    ∀ m : ℕ, lca q (pB q ^ m) = lcu q (m : ℤ) 1
  | 0 => by simp; rfl
  | m + 1 => by
    have hB : lca q (pB q) = lcu q 1 1 := laa _ _ _ _ _ _ _
    rw [pow_succ, map_mul, lhe q m, hB, lb1, map_one, one_mul]
    push_cast; rfl
lemma lgy (q : ℝ) [Fact (0 < q)] :
    ∀ k : ℕ, lca q (pBs q ^ k) = lcu q (-(k : ℤ)) (l1 (ldx q k))
  | 0 => by simp [ldx, l1]; rfl
  | k + 1 => by
    have hBs : lca q (pBs q) = lcu q (-1) (l1 lae) := la9 _ _ _ _ _ _ _
    rw [pow_succ, map_mul, lgy q k, hBs, lb1]
    have hd : -(k : ℤ) + (-1) = -((k + 1 : ℕ) : ℤ) := by omega
    rw [hd, ldx]
    congr 1
    unfold l1
    rw [lbs, map_mul]
lemma lke (q : ℝ) [hq : Fact (0 < q)] : Function.Injective (lca q) := by
  have hsingle : ∀ (d : ℤ) (f : ℂ[X]), lca q (lah q (single d f)) =
        lcu q d (l1 (if 0 ≤ d then f else ldx q d.natAbs * f)) := fun d f => by
    rw [lv, map_mul, ldw]
    rcases Int.eq_nat_or_neg d with ⟨m, rfl | rfl⟩
    · rw [lx, lhe, lb1, add_zero, lbc, RingHom.id_apply, one_mul, if_pos (Int.natCast_nonneg m)]
    · rcases m with _ | m
      · simp [lc7]
      · have hneg : ¬ (0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ) := by omega
        rw [lh, lgy, lb1, add_zero, lbc,
          RingHom.id_apply, if_neg hneg, Int.natAbs_neg, Int.natAbs_natCast]
        unfold l1; rw [map_mul]
  have hval : ∀ (v : lbh) (d : ℤ), (lca q (lah q v)).val d =
        l1 (if 0 ≤ d then v d else ldx q d.natAbs * v d) := fun v d => by
    induction v using Finsupp.induction with
    | zero => simp [l1]; rfl
    | single_add k f g _ _ ih =>
      rw [map_add, map_add]
      show (lca q (lah q (single k f))).val d + (lca q (lah q g)).val d = _
      rw [hsingle, ih]
      change single k _ d + _ = _
      by_cases hkd : k = d
      · subst hkd
        simp only [Finsupp.single_eq_same, Finsupp.add_apply]
        by_cases hd : 0 ≤ k <;> simp [hd, l1, mul_add]
      · simp only [Finsupp.single_eq_of_ne (Ne.symm hkd), zero_add, Finsupp.add_apply]
  intro x y hxy
  have h0 : lca q (lah q (ly hq.out (x - y))) = 0 := by
    rw [lax hq.out, map_sub, hxy, sub_self]
  have hv0 : ly hq.out (x - y) = 0 := Finsupp.ext fun d => by
    have hd : (lca q (lah q (ly hq.out (x - y)))).val d = 0 := by rw [h0]; rfl
    rw [hval] at hd
    have hp : (if 0 ≤ d then ly hq.out (x - y) d
        else ldx q d.natAbs * ly hq.out (x - y) d) = 0 :=
      lh0 (hd.trans (map_zero (algebraMap ℂ[X] (RatFunc ℂ))).symm)
    by_cases hge : 0 ≤ d
    · rwa [if_pos hge] at hp
    · rw [if_neg hge] at hp
      exact (mul_eq_zero.mp hp).resolve_left (lfy q d.natAbs)
  exact sub_eq_zero.mp ((li6 hq.out).injective (hv0.trans (map_zero _).symm))
lemma lla (q : ℝ) [Fact (0 < q)] (z : SkewLaur q) :
    ∃ (s : ℂ[X]), s ≠ 0 ∧ ∃ x : Podles q, z * lca q (lc q s) = lca q x := by
  have hsingle : ∀ (d : ℤ) (r : RatFunc ℂ), ∃ (s : ℂ[X]), s ≠ 0 ∧ ∃ x : Podles q,
        lcu q d r * lca q (lc q s) = lca q x := fun d r => by
    obtain ⟨⟨num, den⟩, hr⟩ := IsLocalization.surj (nonZeroDivisors ℂ[X]) r
    have hden0 : (den : ℂ[X]) ≠ 0 := nonZeroDivisors.ne_zero den.2
    have hmul_den : r * l1 (den : ℂ[X]) = l1 num := hr
    rcases Int.eq_nat_or_neg d with ⟨m, rfl | rfl⟩
    · refine ⟨den, hden0, pB q ^ m * lc q num, ?_⟩
      rw [map_mul, ldw, ldw, lhe, lb1, lb1,
        add_zero, lbc, RingHom.id_apply, RingHom.id_apply, hmul_den, one_mul]
    · refine ⟨ldx q m * den, mul_ne_zero (lfy q m) hden0,
        pBs q ^ m * lc q num, ?_⟩
      rw [ldw, map_mul, lgy, ldw, lb1, lb1, add_zero, lbc, RingHom.id_apply, RingHom.id_apply]
      congr 1
      have h1 : l1 (ldx q m * (den : ℂ[X])) = l1 (den : ℂ[X]) * l1 (ldx q m) := by
        simp [l1, mul_comm]
      rw [h1, ← mul_assoc, hmul_den, mul_comm]
  have hind : ∀ v : ℤ →₀ RatFunc ℂ, ∃ (s : ℂ[X]), s ≠ 0 ∧ ∃ x : Podles q,
        (⟨v⟩ : SkewLaur q) * lca q (lc q s) = lca q x := fun v => by
    induction v using Finsupp.induction with
    | zero =>
      exact ⟨1, one_ne_zero, 0, by change (0 : SkewLaur q) * _ = _; simp⟩
    | single_add d r g _ _ ih =>
      obtain ⟨s₁, hs₁, x₁, hx₁⟩ := hsingle d r
      obtain ⟨s₂, hs₂, x₂, hx₂⟩ := ih
      refine ⟨s₁ * s₂, mul_ne_zero hs₁ hs₂, x₁ * lc q s₂ + x₂ * lc q s₁, ?_⟩
      have hadd : (⟨single d r + g⟩ : SkewLaur q) = lcu q d r + ⟨g⟩ := rfl
      have hcomm : s₁ * s₂ = s₂ * s₁ := mul_comm s₁ s₂
      rw [hadd, add_mul, map_add]
      congr 1
      · rw [map_mul, map_mul, ← mul_assoc, hx₁, ← map_mul]
      · rw [hcomm, map_mul, map_mul, ← mul_assoc, hx₂, ← map_mul]
  exact hind z.val
lemma lhf (q : ℝ) [Fact (0 < q)] {m : ℕ} (z : Fin m → SkewLaur q) :
    ∃ (s : ℂ[X]), s ≠ 0 ∧ ∃ x : Fin m → Podles q,
      ∀ i : Fin m, z i * lca q (lc q s) = lca q (x i) := by
  choose sf hsf xf hxf using fun i : Fin m => lla q (z i)
  refine ⟨∏ i : Fin m, sf i, Finset.prod_ne_zero_iff.mpr fun i _ => hsf i,
    fun i => xf i * lc q (∏ j ∈ univ.erase i, sf j), fun i => ?_⟩
  have hprod : (∏ j : Fin m, sf j) = sf i * ∏ j ∈ univ.erase i, sf j :=
    (Finset.mul_prod_erase univ sf (mem_univ i)).symm
  rw [hprod, map_mul, map_mul, ← mul_assoc, hxf i, ← map_mul]
lemma lhg {q : ℝ} {P : Type} [AddCommGroup P] [Module (Podles q)ᵐᵒᵖ P]
    {r n : ℕ} (f : (Fin r → Podles q) →ₗ[(Podles q)ᵐᵒᵖ] P) (hf : Function.Injective f)
    (g : Fin n → P) (hspan : Submodule.span (Podles q)ᵐᵒᵖ (Set.range g) = ⊤)
    (s : Fin n → ℂ[X]) (hs0 : ∀ k, s k ≠ 0)
    (htors : ∀ k, op (lc q (s k)) • g k ∈ LinearMap.range f) :
    ∃ (M : Type) (iG : AddCommGroup M) (iM : Module (Podles q)ᵐᵒᵖ M), letI := iG; letI := iM
      RightSES (Podles q) (lj (l0 (Podles q) r)) P M ∧ ∃ (u : Fin n → M) (t : Fin n → ℂ[X]),
          (∀ k, t k ≠ 0) ∧
          (∀ k, op (lc q (t k)) • u k = 0) ∧
          Submodule.span (Podles q)ᵐᵒᵖ (Set.range u) = ⊤ := by
  let K := LinearMap.range f
  let ef := ldl (Podles q) r
  refine ⟨P ⧸ K, inferInstance, inferInstance,
    ⟨⟨f.comp ef.toLinearMap, K.mkQ, hf.comp ef.injective, Submodule.mkQ_surjective K, by
      have hrng : LinearMap.range (f.comp ef.toLinearMap) = K := by
        ext x; exact ⟨fun ⟨z, hz⟩ => ⟨ef z, hz⟩, fun ⟨c, hc⟩ => ⟨ef.symm c, by simp [hc]⟩⟩
      rw [hrng, Submodule.ker_mkQ]⟩⟩,
    fun k => K.mkQ (g k), s, hs0,
    fun k => by
      rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact htors k,
    top_unique fun z _ => ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective K z
  have hmap : K.mkQ x ∈ Submodule.map K.mkQ (Submodule.span (Podles q)ᵐᵒᵖ (Set.range g)) :=
    ⟨x, hspan.symm ▸ Submodule.mem_top, rfl⟩
  rw [Submodule.map_span] at hmap
  refine (Submodule.span_le.mpr ?_) hmap
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨k, rfl⟩
lemma li1 (q : ℝ) [hq : Fact (0 < q)] (p : IdemMat (Podles q)) :
    ∃ (r : ℕ) (M : Type) (iG : AddCommGroup M) (iM : Module (Podles q)ᵐᵒᵖ M),
      letI := iG; letI := iM
      RightSES (Podles q) (lj (l0 (Podles q) r)) (lj p) M ∧
        ∃ (u : Fin p.n → M) (s : Fin p.n → ℂ[X]), (∀ k, s k ≠ 0) ∧
          (∀ k, op (lc q (s k)) • u k = 0) ∧
          Submodule.span (Podles q)ᵐᵒᵖ (Set.range u) = ⊤ := by
  let η : Podles q →+* SkewLaur q := (lca q).toRingHom
  have hη_inj : Function.Injective η := lke q
  let pL : IdemMat (SkewLaur q) := idemMap η p
  obtain ⟨r, ⟨eL0⟩⟩ := lkd q p.n (lbq pL)
  let eL : (Fin r → SkewLaur q) ≃ₗ[(SkewLaur q)ᵐᵒᵖ] lj pL := eL0
  let v : Fin r → Fin p.n → SkewLaur q := fun j => (eL (Pi.single j 1)).1
  choose tf htf wf hwf using fun j : Fin r => lhf q (v j)
  have hwf_mem : ∀ j : Fin r, wf j ∈ lbq p := fun j => by
    rw [l2]
    ext i
    apply hη_inj
    have hvj : ∑ k : Fin p.n, η (p.e i k) * v j k = v j i := by
      have h0 := congrFun (l2.mp (eL (Pi.single j 1)).2) i
      simp only [pL, idemMap, mulVec, dotProduct, map_apply] at h0
      exact h0
    have hlhs : η (p.e.mulVec (wf j) i) =
        (∑ k : Fin p.n, η (p.e i k) * v j k) * η (lc q (tf j)) := by
      simp only [mulVec, dotProduct, map_sum, map_mul, sum_mul, mul_assoc]
      refine sum_congr rfl fun k _ => ?_
      rw [show v j k * η (lc q (tf j)) = η (wf j k) from hwf j k]
    rw [hlhs, hvj]
    exact hwf j i
  let wMod : Fin r → lj p := fun j => ⟨wf j, hwf_mem j⟩
  let ι₀ : (Fin r → Podles q) →ₗ[(Podles q)ᵐᵒᵖ] lj p := lik wMod
  have hι₀_inj : Function.Injective ι₀ := fun c₁ c₂ hc => by
    have h0 : ι₀ (c₁ - c₂) = 0 := by rw [map_sub, hc, sub_self]
    let dL : Fin r → SkewLaur q := fun j => η (lc q (tf j)) * η ((c₁ - c₂) j)
    have heL0 : eL dL = 0 := by
      apply Subtype.ext
      have hlin := lby dL ((lbq pL).subtype.comp eL.toLinearMap)
      change ((lbq pL).subtype.comp eL.toLinearMap) dL = 0
      rw [hlin]
      ext i
      have hi : ∑ j : Fin r, wf j i * (c₁ - c₂) j = 0 := by
        have h0i : (ι₀ (c₁ - c₂)).1 i = 0 := congrFun (congrArg Subtype.val h0) i
        rw [← h0i]
        change (∑ j : Fin r, wf j i * (c₁ - c₂) j) = (∑ j : Fin r, op ((c₁ - c₂) j) • wMod j).1 i
        have hval : ∀ s : Finset (Fin r), (∑ j ∈ s, op ((c₁ - c₂) j) • wMod j).1 i =
              ∑ j ∈ s, wf j i * (c₁ - c₂) j := fun s => by
          classical
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih =>
            rw [sum_insert ha, sum_insert ha]; exact congrArg (_ + ·) ih
        exact (hval univ).symm
      have hηi := congrArg η hi
      rw [map_zero, map_sum] at hηi
      change (∑ j : Fin r, op (dL j) • v j) i = 0
      rw [show (∑ j : Fin r, op (dL j) • v j) i =
        ∑ j : Fin r, (op (dL j) • v j) i from Finset.sum_apply i _ _, ← hηi]
      refine sum_congr rfl fun j _ => ?_
      change v j i * (η (lc q (tf j)) * η ((c₁ - c₂) j)) = η (wf j i * (c₁ - c₂) j)
      rw [← mul_assoc, show v j i * η (lc q (tf j)) = η (wf j i) from hwf j i, map_mul]
    have hdL0 : dL = 0 := eL.injective (heL0.trans eL.map_zero.symm)
    ext j
    have hj : η (lc q (tf j)) * η ((c₁ - c₂) j) = 0 := congrFun hdL0 j
    have htf_ne : η (lc q (tf j)) ≠ 0 := fun h =>
      htf j (ldu hq.out (hη_inj (h.trans (map_zero η).symm) |>.trans
        (map_zero (lc q)).symm))
    have hcj : (c₁ - c₂) j = 0 :=
      hη_inj (((mul_eq_zero.mp hj).resolve_left htf_ne).trans (map_zero η).symm)
    exact sub_eq_zero.mp hcj
  let gMod : Fin p.n → lj p := fun k => lbz p (Pi.single k 1)
  have htors : ∀ k : Fin p.n, ∃ s : ℂ[X], s ≠ 0 ∧
      op (lc q s) • gMod k ∈ LinearMap.range ι₀ := fun k => by
    let gkL : lj pL := ⟨fun i => η ((gMod k).1 i), l2.mpr <| by
      ext i
      have hgk := congrFun (l2.mp (gMod k).2) i
      change ∑ j : Fin p.n, η (p.e i j) * η ((gMod k).1 j) = η ((gMod k).1 i)
      simp only [← map_mul, ← map_sum]
      exact congrArg η hgk⟩
    let y : Fin r → SkewLaur q := eL.symm gkL
    have hy : ∀ i : Fin p.n, η ((gMod k).1 i) = ∑ j : Fin r, v j i * y j := fun i => by
      have h1 : ((lbq pL).subtype.comp eL.toLinearMap) y = gkL.1 :=
        congrArg Subtype.val (eL.apply_symm_apply gkL)
      have h2 := lby y ((lbq pL).subtype.comp eL.toLinearMap)
      rw [h1] at h2
      exact (congrFun h2 i).trans (Finset.sum_apply i _ _)
    let y' : Fin r → SkewLaur q := fun j => lcu q 0 (l1 (tf j))⁻¹ * y j
    have hy' : ∀ j : Fin r, η (lc q (tf j)) * y' j = y j := fun j => by
      change lca q (lc q (tf j)) * y' j = y j
      rw [ldw, ← mul_assoc, lb1, zero_add, lbc, RingHom.id_apply,
        mul_inv_cancel₀ (fun h => htf j (lh0
          (h.trans (map_zero (algebraMap ℂ[X] (RatFunc ℂ))).symm))),
        show lcu q 0 1 = (1 : SkewLaur q) from rfl, one_mul]
    obtain ⟨s, hs0, d, hd⟩ := lhf q y'
    refine ⟨s, hs0, d, Subtype.ext <| funext fun i => hη_inj ?_⟩
    have hsum_i : (ι₀ d).1 i = ∑ j : Fin r, wf j i * d j := by
      have hval : ∀ t : Finset (Fin r),
          (∑ j ∈ t, op (d j) • wMod j).1 i = ∑ j ∈ t, wf j i * d j := fun t => by
        classical
        induction t using Finset.induction_on with
        | empty => rfl
        | insert a t ha ih =>
          rw [sum_insert ha, sum_insert ha]; exact congrArg (_ + ·) ih
      exact hval univ
    show η ((ι₀ d).1 i) = η ((gMod k).1 i * lc q s)
    rw [hsum_i, map_sum, map_mul, hy i, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul]
    calc η (wf j i) * η (d j) = (v j i * η (lc q (tf j))) * (y' j * η (lc q s)) := by
          rw [show v j i * η (lc q (tf j)) = η (wf j i) from hwf j i,
            show y' j * η (lc q s) = η (d j) from hd j]
      _ = v j i * (η (lc q (tf j)) * y' j) * η (lc q s) := by simp only [mul_assoc]
      _ = v j i * y j * η (lc q s) := by rw [hy' j]
  choose sk hsk hmemk using htors
  refine ⟨r, lhg (P := lj p) ι₀ hι₀_inj gMod (top_unique fun x _ => ?_)
    sk hsk hmemk⟩
  have hx : x.1 = ∑ k : Fin p.n, op (x.1 k) • (Pi.single k 1 : Fin p.n → Podles q) := by
    ext i; simp [Finset.sum_apply, smul_eq_mul_unop, Pi.single_apply]
  have hx' : x = ∑ k : Fin p.n, op (x.1 k) • gMod k := by
    calc x = lbz p x.1 := (ld3 p x).symm
      _ = lbz p (∑ k : Fin p.n, op (x.1 k) • Pi.single k 1) := congrArg _ hx
      _ = ∑ k : Fin p.n, op (x.1 k) • gMod k := by
          rw [map_sum]; exact sum_congr rfl fun k _ => (lbz p).map_smul _ _
  rw [hx']
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
lemma li2 {q : ℝ} {M : Type} [AddCommGroup M] [Module (Podles q)ᵐᵒᵖ M]
    {ι : Type} [DecidableEq ι] (S : Finset ι) (e : ι → M) (μ : ι → ℂ) (c : ι → ℂ)
    (heig : ∀ i ∈ S, op (pA q) • e i = op (algebraMap ℂ (Podles q) (μ i)) • e i)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, μ i = μ j → i = j)
    {W : Submodule (Podles q)ᵐᵒᵖ M}
    (hsum : (∑ i ∈ S, op (algebraMap ℂ (Podles q) (c i)) • e i) ∈ W)
    {i₀ : ι} (hi₀ : i₀ ∈ S) (hc₀ : c i₀ ≠ 0) :
    e i₀ ∈ W := by
  let P : ℂ[X] := ∏ j ∈ S.erase i₀, (Polynomial.X - Polynomial.C (μ j))
  have hev_zero : ∀ i ∈ S, i ≠ i₀ → eval (μ i) P = 0 := fun i hi hne => by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hi⟩) (by simp)
  have hev_ne : eval (μ i₀) P ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rcases Finset.mem_erase.mp hj with ⟨hne, hjS⟩
    simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr fun h => hne (hinj i₀ hi₀ j hjS h).symm
  have hact := W.smul_mem (op (lc q P)) hsum
  rw [smul_sum] at hact
  have hsingle : (∑ i ∈ S, op (lc q P) •
      (op (algebraMap ℂ (Podles q) (c i)) • e i)) =
      op (algebraMap ℂ (Podles q) (c i₀ * eval (μ i₀) P)) • e i₀ := by
    rw [sum_eq_single i₀]
    · rw [← mul_smul, ← op_mul, Algebra.commutes, op_mul, mul_smul,
        la3 (e i₀) (μ i₀) (heig i₀ hi₀) P, ← mul_smul, ← op_mul, ← map_mul, mul_comm]
    · intro i hi hne
      rw [← mul_smul, ← op_mul, Algebra.commutes, op_mul, mul_smul,
        la3 (e i) (μ i) (heig i hi) P, hev_zero i hi hne, map_zero, op_zero, zero_smul, smul_zero]
    · intro h; exact (h hi₀).elim
  rw [hsingle] at hact
  have hscalar : c i₀ * eval (μ i₀) P ≠ 0 := mul_ne_zero hc₀ hev_ne
  have hscaled := W.smul_mem
    (op (algebraMap ℂ (Podles q) (c i₀ * eval (μ i₀) P)⁻¹)) hact
  rwa [← mul_smul, ← op_mul, ← map_mul, mul_inv_cancel₀ hscalar, map_one,
    op_one, one_smul] at hscaled
lemma li3 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    leg (Podles q) (Wge0 q) := by
  intro x hx y
  let W : Submodule (Podles q)ᵐᵒᵖ (Wge0 q) := Submodule.span (Podles q)ᵐᵒᵖ {x}
  have hxW : x ∈ W := Submodule.subset_span rfl
  have hsupp : x.val.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h => hx (lb8 h)
  obtain ⟨m₀, hm₀⟩ := hsupp
  have hx_sum : x = ∑ m ∈ x.val.support, op (algebraMap ℂ (Podles q) (x.val m)) • lq q m := by
    apply lb8
    let ev : Wge0 q →+ (ℕ →₀ ℂ) :=
      { toFun := Wge0.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change x.val = ev (∑ m ∈ x.val.support, las q (x.val m) (lq q m))
    rw [map_sum]
    conv_lhs => rw [← Finsupp.sum_single x.val]
    unfold Finsupp.sum
    refine sum_congr rfl fun m _ => ?_
    change single m (x.val m) = (las q (x.val m) (lq q m)).val
    rw [la2]; simp [lq, Finsupp.smul_single]
  have hmW : lq q m₀ ∈ W := li2 x.val.support (lq q) (fun m => xi q ^ m) (fun m => x.val m)
      (fun m _ => lh1 q m)
      (fun i _ j _ hij => by
        have h := lht hq0 hq1 (j := (i : ℤ)) (k := (j : ℤ)) (by simpa using hij)
        omega)
      (hx_sum ▸ hxW) hm₀ (Finsupp.mem_support_iff.mp hm₀)
  have h0W : lq q 0 ∈ W := by
    have hdown : ∀ m : ℕ, lq q m ∈ W → lq q 0 ∈ W := by
      intro m
      induction m with
      | zero => exact id
      | succ m ih =>
        intro hm1
        have h1 := W.smul_mem (op (pB q)) hm1
        rw [lhw] at h1
        let cm := xi q ^ (m + 1) * (1 - xi q ^ (m + 1))
        have hcm : cm ≠ 0 := mul_ne_zero (pow_ne_zero _ (la5 hq0))
          (sub_ne_zero.mpr (by
            have hne := lct hq0 hq1 (k := ((m + 1 : ℕ) : ℤ)) (by omega)
            rw [zpow_natCast] at hne; exact hne.symm))
        have h2 := W.smul_mem (op (algebraMap ℂ (Podles q) cm⁻¹)) h1
        have h2' : lq q m = op (algebraMap ℂ (Podles q) cm⁻¹) •
            las q cm (lq q m) := lb8 (by
          change _ = (las q cm⁻¹ (las q cm (lq q m))).val
          rw [la2, la2, smul_smul, inv_mul_cancel₀ hcm, one_smul])
        exact ih (h2'.symm ▸ h2)
    exact hdown m₀ hmW
  obtain ⟨d, rfl⟩ := (lgb hq0).1 y
  have hyW : lau q d ∈ W := W.smul_mem (op d) h0W
  rw [Submodule.mem_span_singleton] at hyW
  rcases hyW with ⟨r, hr⟩
  exact ⟨r.unop, hr⟩
lemma li4 {q : ℝ} [hq : Fact (0 < q)] (hq1 : q < 1) :
    leg (Podles q) (Wlt0 q) := by
  have hq0 := hq.out
  intro x hx y
  let W : Submodule (Podles q)ᵐᵒᵖ (Wlt0 q) := Submodule.span (Podles q)ᵐᵒᵖ {x}
  have hxW : x ∈ W := Submodule.subset_span rfl
  obtain ⟨k₀, hk₀⟩ := Finsupp.support_nonempty_iff.mpr fun h => hx (lbg h)
  have hx_sum : x = ∑ k ∈ x.val.support, op (algebraMap ℂ (Podles q) (x.val k)) • lk q k := by
    apply lbg
    let ev : Wlt0 q →+ (ℕ →₀ ℂ) :=
      { toFun := Wlt0.val, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change x.val = ev (∑ k ∈ x.val.support, lal q (x.val k) (lk q k))
    rw [map_sum]
    conv_lhs => rw [← Finsupp.sum_single x.val]
    unfold Finsupp.sum
    refine sum_congr rfl fun k _ => ?_
    change single k (x.val k) = (lal q (x.val k) (lk q k)).val
    rw [l9]; simp [lk, Finsupp.smul_single]
  have hkW : lk q k₀ ∈ W := li2 x.val.support (lk q)
      (fun k => xi q ^ (-((k + 1 : ℕ) : ℤ))) (fun k => x.val k)
      (fun k _ => ldj k)
      (fun i _ j _ hij => by have := lht hq0 hq1 hij; omega)
      (hx_sum ▸ hxW) hk₀ (Finsupp.mem_support_iff.mp hk₀)
  have h0W : lk q 0 ∈ W := by
    have hdown : ∀ k : ℕ, lk q k ∈ W → lk q 0 ∈ W := by
      intro k
      induction k with
      | zero => exact id
      | succ k ih =>
        intro hk1
        have h1 := W.smul_mem (op (pBs q)) hk1
        rw [le5] at h1
        let ck := xi q ^ (-((k + 1 : ℕ) : ℤ)) * (1 - xi q ^ (-((k + 1 : ℕ) : ℤ)))
        have hck : ck ≠ 0 := mul_ne_zero (lbm hq0 _)
          (sub_ne_zero.mpr (lct hq0 hq1 (by omega)).symm)
        have h2 := W.smul_mem (op (algebraMap ℂ (Podles q) ck⁻¹)) h1
        have h2' : lk q k = op (algebraMap ℂ (Podles q) ck⁻¹) •
            lal q ck (lk q k) := lbg (by
          change _ = (lal q ck⁻¹ (lal q ck (lk q k))).val
          rw [l9, l9, smul_smul, inv_mul_cancel₀ hck, one_smul])
        exact ih (h2'.symm ▸ h2)
    exact hdown k₀ hkW
  obtain ⟨d, rfl⟩ := (lgd (q := q)).1 y
  have hyW : lbi q d ∈ W := W.smul_mem (op d) h0W
  rw [Submodule.mem_span_singleton] at hyW
  rcases hyW with ⟨r, hr⟩
  exact ⟨r.unop, hr⟩
def liw {q : ℝ} (a : Podles q) : Podles q →ₗ[(Podles q)ᵐᵒᵖ] Podles q where
  toFun d := a * d
  map_add' x y := mul_add a x y
  map_smul' r x := by show a * (x * r.unop) = a * x * r.unop; exact (mul_assoc a x r.unop).symm
def ldy {q : ℝ} (a : Podles q) : Submodule (Podles q)ᵐᵒᵖ (Podles q) := LinearMap.range (liw a)
lemma ld5 {q : ℝ} {a x : Podles q} :
    x ∈ ldy a ↔ ∃ d : Podles q, a * d = x := Iff.rfl
lemma lh2 {q : ℝ} (hq0 : 0 < q)
    {H : AddSubgroup (K0 (Podles q))} (hf1 : ln (l0 (Podles q) 1) ∈ H)
    {a : Podles q} (ha : a ≠ 0) :
    lao H (Podles q ⧸ ldy a) := by
  have := podles_isDomain hq0
  let f1 := l0 (Podles q) 1
  let e1 : lj f1 ≃ₗ[(Podles q)ᵐᵒᵖ] Podles q := (ldl (Podles q) 1).trans (ley (Podles q))
  let lm := liw a
  refine lcm H f1 f1 hf1 hf1
    ⟨⟨e1.symm.toLinearMap.comp (lm.comp e1.toLinearMap), (ldy a).mkQ.comp e1.toLinearMap,
      e1.symm.injective.comp ((mul_right_injective₀ ha).comp e1.injective),
      (Submodule.mkQ_surjective _).comp e1.surjective, ?_⟩⟩
  ext x
  simp only [LinearMap.mem_range, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ld5]
  refine ⟨?_, fun ⟨d, hd⟩ => ⟨e1.symm d, e1.injective (by
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; exact hd)⟩⟩
  rintro ⟨z, rfl⟩
  exact ⟨e1 z, (LinearEquiv.apply_symm_apply e1 (a * e1 z)).symm⟩
lemma lfz {q : ℝ} (hq0 : 0 < q) (lam : ℂ) :
    let I := ldy (pA q - algebraMap ℂ (Podles q) lam)
    (∀ d : ℤ, op (pA q) • I.mkQ (la7 q d) =
      op (algebraMap ℂ (Podles q) (xi q ^ (-d) * lam)) • I.mkQ (la7 q d)) ∧
    (∀ x : Podles q ⧸ I, ∃ r : ℤ →₀ ℂ, x = ∑ d ∈ r.support,
        op (algebraMap ℂ (Podles q) (r d)) • I.mkQ (la7 q d)) := by
  intro I
  have heig : ∀ d : ℤ, la7 q d * (pA q - algebraMap ℂ (Podles q) (xi q ^ (-d) * lam)) ∈ I :=
    fun d => ld5.mpr <| by
      refine ⟨(xi q ^ (-d)) • la7 q d, ?_⟩
      have h := lb6 hq0 (Polynomial.X - Polynomial.C lam) d
      have hl : lc q (Polynomial.X - Polynomial.C lam) =
          pA q - algebraMap ℂ (Podles q) lam := by simp [lc]
      have hr : lc q (lf q d (Polynomial.X - Polynomial.C lam)) =
          (xi q ^ d) • (pA q - algebraMap ℂ (Podles q) (xi q ^ (-d) * lam)) := by
        have hc : lf q d (Polynomial.C lam) = Polynomial.C lam := by simp [lf]
        rw [map_sub, lcz, hc, map_sub, AlgHom.map_smul_of_tower, lfu, smul_sub]
        congr 1
        simp only [lc, aeval_C, algebraMap_eq_smul_one, smul_smul,
          ← mul_assoc, ← zpow_add₀ (la5 hq0), add_neg_cancel, zpow_zero, one_mul]
      rw [hl, hr] at h
      rw [Algebra.mul_smul_comm, h, Algebra.mul_smul_comm, smul_smul,
        ← zpow_add₀ (la5 hq0), neg_add_cancel, zpow_zero, one_smul]
  refine ⟨fun d => ?_, fun x => ?_⟩
  · apply sub_eq_zero.mp
    rw [← LinearMap.map_smul, ← LinearMap.map_smul, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    show la7 q d * pA q - la7 q d * algebraMap ℂ (Podles q) (xi q ^ (-d) * lam) ∈ I
    rw [← mul_sub]
    exact heig d
  · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective I x
    have hsingle : ∀ (d : ℤ) (f : ℂ[X]), I.mkQ (lah q (single d f)) =
          op (algebraMap ℂ (Podles q) (eval (xi q ^ (-d) * lam) f)) •
            I.mkQ (la7 q d) := fun d f => by
      rw [lv]
      change op (lc q f) • I.mkQ (la7 q d) = _
      refine la3 (I.mkQ (la7 q d)) (xi q ^ (-d) * lam) ?_ f
      apply sub_eq_zero.mp
      rw [← sub_smul, ← op_sub, ← LinearMap.map_smul, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact heig d
    have hind : ∀ v : lbh, ∃ r : ℤ →₀ ℂ, I.mkQ (lah q v) = r.sum fun d c =>
          op (algebraMap ℂ (Podles q) c) • I.mkQ (la7 q d) := fun v => by
      induction v using Finsupp.induction with
      | zero => exact ⟨0, by simp⟩
      | single_add d f g _ _ ih =>
        rcases ih with ⟨r, hr⟩
        let c := eval (xi q ^ (-d) * lam) f
        refine ⟨single d c + r, ?_⟩
        rw [map_add, map_add, hsingle, hr, Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ a b => by rw [map_add, op_add, add_smul]), sum_single_index (by simp)]
    obtain ⟨r, hr⟩ := hind (ly hq0 y)
    rw [lax hq0] at hr
    exact ⟨r, hr⟩
lemma lk3 {q : ℝ} (hq0 : 0 < q) (lam : ℂ) :
    pA q - algebraMap ℂ (Podles q) lam ≠ 0 := fun h => by
  have hf : lc q (Polynomial.X - Polynomial.C lam) = 0 := by simpa [lc] using h
  have h1 := congrArg (fun p => coeff p 1)
    (ldu hq0 (hf.trans (map_zero _).symm))
  simp at h1
lemma lim {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {H : AddSubgroup (K0 (Podles q))} (hf1 : ln (l0 (Podles q) 1) ∈ H)
    {lam : ℂ} (hlam0 : lam ≠ 0) (hlam_xi : ∀ n : ℤ, lam ≠ xi q ^ n)
    {M : Type} [AddCommGroup M] [Module (Podles q)ᵐᵒᵖ M] (u : M)
    (hu : op (pA q - algebraMap ℂ (Podles q) lam) • u = 0)
    (hgen : Submodule.span (Podles q)ᵐᵒᵖ {u} = ⊤) :
    lao H M := by
  let D := Podles q
  let I := ldy (pA q - algebraMap ℂ D lam)
  obtain ⟨heig, hexp⟩ := lfz hq0 lam
  have hμ_ne0 : ∀ d : ℤ, xi q ^ (-d) * lam ≠ 0 := fun d =>
    mul_ne_zero (lbm hq0 _) hlam0
  have hμ_ne1 : ∀ d : ℤ, 1 - xi q ^ (-d) * lam ≠ 0 := fun d =>
    sub_ne_zero.mpr fun h => hlam_xi d <| by
      have h1 : xi q ^ (-d) * lam = 1 := h.symm
      calc lam = xi q ^ d * (xi q ^ (-d) * lam) := by
            rw [← mul_assoc, ← zpow_add₀ (la5 hq0), add_neg_cancel, zpow_zero, one_mul]
        _ = xi q ^ d := by rw [h1, mul_one]
  have hsimp : leg D (D ⧸ I) := fun x hx y => by
    let W : Submodule Dᵐᵒᵖ (D ⧸ I) := Submodule.span Dᵐᵒᵖ {x}
    obtain ⟨r, hr⟩ := hexp x
    have hsr : r.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 =>
      hx (by rw [hr, h0]; simp)
    obtain ⟨d₀, hd₀⟩ := hsr
    have hdW : I.mkQ (la7 q d₀) ∈ W :=
      li2 r.support (fun d => I.mkQ (la7 q d)) (fun d => xi q ^ (-d) * lam)
        (fun d => r d) (fun d _ => heig d)
        (fun i _ j _ hij => by
          have h := lht hq0 hq1 (mul_right_cancel₀ hlam0 hij); omega)
        (hr ▸ Submodule.subset_span rfl) hd₀ (Finsupp.mem_support_iff.mp hd₀)
    have h0W : I.mkQ 1 ∈ W := by
      rcases Int.eq_nat_or_neg d₀ with ⟨m, rfl | rfl⟩
      · have hdown : ∀ k : ℕ, I.mkQ (pB q ^ k) ∈ W → I.mkQ 1 ∈ W := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            intro hk
            have h1 := W.smul_mem (op (pBs q)) hk
            change I.mkQ (pB q ^ (k + 1) * pBs q) ∈ W at h1
            rw [pow_succ, mul_assoc, ← ljk] at h1
            change op (lc q lae) • I.mkQ (pB q ^ k) ∈ W at h1
            rw [← lx, la3 _ _ (heig (k : ℤ)) lae, lx] at h1
            let ck := eval (xi q ^ (-(k : ℤ)) * lam) lae
            have hck : ck ≠ 0 := by
              have hfac : ck = (xi q ^ (-(k : ℤ)) * lam) * (1 - xi q ^ (-(k : ℤ)) * lam) := by
                simp [ck, lfi]; ring
              rw [hfac]; exact mul_ne_zero (hμ_ne0 _) (hμ_ne1 _)
            have h2 := W.smul_mem (op (algebraMap ℂ D ck⁻¹)) h1
            rw [← mul_smul, ← op_mul, ← map_mul, mul_inv_cancel₀ hck, map_one,
              op_one, one_smul] at h2
            exact ih h2
        exact hdown m (by rwa [lx] at hdW)
      · have hdown : ∀ k : ℕ, I.mkQ (pBs q ^ k) ∈ W → I.mkQ 1 ∈ W := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            intro hk
            have h1 := W.smul_mem (op (pB q)) hk
            change I.mkQ (pBs q ^ (k + 1) * pB q) ∈ W at h1
            rw [pow_succ, mul_assoc, ← ldt] at h1
            change op (lc q (lf q 1 lae)) • I.mkQ (pBs q ^ k) ∈ W at h1
            rw [← lh, la3 _ _ (heig (-(k : ℤ))) _, lh] at h1
            let ck := eval (xi q ^ (- -(k : ℤ)) * lam) (lf q 1 lae)
            have hck : ck ≠ 0 := by
              have heq : xi q * (xi q ^ (- -(k : ℤ)) * lam) =
                  xi q ^ (- -((k + 1 : ℕ) : ℤ)) * lam := by
                rw [← mul_assoc, ← zpow_one_add₀ (la5 hq0)]
                exact congrArg (· * lam) (congrArg (xi q ^ ·) (by omega))
              have hfac : ck = (xi q ^ (- -((k + 1 : ℕ) : ℤ)) * lam) *
                  (1 - xi q ^ (- -((k + 1 : ℕ) : ℤ)) * lam) := by
                simp only [ck, leq, zpow_one, heq, lfi]; ring
              rw [hfac]; exact mul_ne_zero (hμ_ne0 _) (hμ_ne1 _)
            have h2 := W.smul_mem (op (algebraMap ℂ D ck⁻¹)) h1
            rw [← mul_smul, ← op_mul, ← map_mul, mul_inv_cancel₀ hck, map_one,
              op_one, one_smul] at h2
            exact ih h2
        exact hdown m (by rwa [lh] at hdW)
    obtain ⟨d, rfl⟩ := Submodule.mkQ_surjective I y
    have hyW : I.mkQ d ∈ W := by
      have h0d := W.smul_mem (op d) h0W
      rwa [← LinearMap.map_smul, show op d • (1 : D) = d from one_mul d] at h0d
    rw [Submodule.mem_span_singleton] at hyW
    rcases hyW with ⟨s, hs⟩
    exact ⟨s.unop, hs⟩
  let f₀ : D →ₗ[Dᵐᵒᵖ] M :=
    { toFun := fun d => op d • u
      map_add' := fun a b => by rw [op_add, add_smul]
      map_smul' := fun r a => by
        show op (a * r.unop) • u = op r.unop • (op a • u)
        rw [op_mul, mul_smul] }
  have hker : I ≤ LinearMap.ker f₀ := fun _ hx => by
    rcases ld5.mp hx with ⟨d, rfl⟩
    show op ((pA q - algebraMap ℂ D lam) * d) • u = 0
    rw [op_mul, mul_smul, hu, smul_zero]
  let f : (D ⧸ I) →ₗ[Dᵐᵒᵖ] M := Submodule.liftQ I f₀ hker
  have hf_surj : Function.Surjective f := fun m => by
    have hm : m ∈ Submodule.span Dᵐᵒᵖ {u} := hgen.symm ▸ Submodule.mem_top
    rw [Submodule.mem_span_singleton] at hm
    rcases hm with ⟨r, rfl⟩
    exact ⟨I.mkQ r.unop, rfl⟩
  exact le6 hsimp
    (lh2 hq0 hf1 (lk3 hq0 lam)) f hf_surj
lemma lio {q : ℝ} [hq : Fact (0 < q)] (hq1 : q < 1)
    {H : AddSubgroup (K0 (Podles q))}
    (hWge : lao H (Wge0 q)) (hWlt : lao H (Wlt0 q))
    (n : ℤ) {M : Type} [AddCommGroup M] [Module (Podles q)ᵐᵒᵖ M] (u : M)
    (hu : op (pA q - algebraMap ℂ (Podles q) (xi q ^ n)) • u = 0)
    (hgen : Submodule.span (Podles q)ᵐᵒᵖ {u} = ⊤) :
    lao H M := by
  have hq0 := hq.out
  let D := Podles q
  let I := ldy (pA q - algebraMap ℂ D (xi q ^ n))
  obtain ⟨heig, hexp⟩ := lfz hq0 (xi q ^ n)
  let f₀ : D →ₗ[Dᵐᵒᵖ] M :=
    { toFun := fun d => op d • u
      map_add' := fun a b => by rw [op_add, add_smul]
      map_smul' := fun r a => by
        show op (a * r.unop) • u = op r.unop • (op a • u)
        rw [op_mul, mul_smul] }
  let f : (D ⧸ I) →ₗ[Dᵐᵒᵖ] M := Submodule.liftQ I f₀ (fun _ hx => by
    rcases ld5.mp hx with ⟨d, rfl⟩
    show op ((pA q - algebraMap ℂ D (xi q ^ n)) * d) • u = 0
    rw [op_mul, mul_smul, hu, smul_zero])
  have hf_surj : Function.Surjective f := fun m => by
    have hm : m ∈ Submodule.span Dᵐᵒᵖ {u} := hgen.symm ▸ Submodule.mem_top
    rw [Submodule.mem_span_singleton] at hm
    rcases hm with ⟨r, rfl⟩
    exact ⟨I.mkQ r.unop, rfl⟩
  have hlinMap : ∀ {N : Type} [AddCommGroup N] [Module Dᵐᵒᵖ N] (w : N),
      op (pA q) • w = op (algebraMap ℂ D (xi q ^ n)) • w →
      { π : (D ⧸ I) →ₗ[Dᵐᵒᵖ] N // ∀ d : D, π (I.mkQ d) = op d • w } :=
    fun {N} _ _ w hw =>
      let g : D →ₗ[Dᵐᵒᵖ] N :=
        { toFun := fun d => op d • w
          map_add' := fun a b => by rw [op_add, add_smul]
          map_smul' := fun r a => by
            show op (a * r.unop) • w = op r.unop • (op a • w)
            rw [op_mul, mul_smul] }
      ⟨Submodule.liftQ I g (fun _ hx => by
        rcases ld5.mp hx with ⟨d, rfl⟩
        show op ((pA q - algebraMap ℂ D (xi q ^ n)) * d) • w = 0
        rw [op_mul, mul_smul, op_sub, sub_smul, hw, sub_self, smul_zero]),
       fun _ => rfl⟩
  have hcases : (∃ m : ℕ, n = (m : ℤ)) ∨ (∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ)) := by
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · exact Or.inl ⟨m, rfl⟩
    · rcases m with _ | k
      · exact Or.inl ⟨0, by simp⟩
      · exact Or.inr ⟨k, rfl⟩
  rcases hcases with ⟨m, rfl⟩ | ⟨k, rfl⟩
  · -- Case n = m ≥ 0: exact 0 → Wlt0 → D ⧸ I → Wge0 → 0
    obtain ⟨π, hπ_ap⟩ := hlinMap (lq q m) (by rw [zpow_natCast]; exact lh1 q m)
    have hπ_surj : Function.Surjective π := fun y => by
      obtain ⟨d, rfl⟩ := li3 hq0 hq1 (lq q m)
        (fun h => (one_ne_zero (α := ℂ)) (by
          have h0 := congrArg (fun z : Wge0 q => z.val m) h
          change single m (1 : ℂ) m = (0 : ℕ →₀ ℂ) m at h0
          rw [Finsupp.single_eq_same] at h0; exact h0)) y
      exact ⟨I.mkQ d, hπ_ap d⟩
    let v₀ : D ⧸ I := I.mkQ (pB q ^ (m + 1))
    let ι₀ : D →ₗ[Dᵐᵒᵖ] (D ⧸ I) :=
      { toFun := fun d => op d • v₀
        map_add' := fun a b => by rw [op_add, add_smul]
        map_smul' := fun r a => by
          show op (a * r.unop) • v₀ = op r.unop • (op a • v₀)
          rw [op_mul, mul_smul] }
    have hv₀_A : op (pA q) • v₀ = op (algebraMap ℂ D (xi q)⁻¹) • v₀ := by
      have h := heig ((m + 1 : ℕ) : ℤ)
      rw [lx, ← zpow_add₀ (la5 hq0),
        show -((m + 1 : ℕ) : ℤ) + (m : ℤ) = -1 by omega, zpow_neg_one] at h
      exact h
    have hv₀_1xA : op (1 - xi q • pA q) • v₀ = 0 := by
      have hp : 1 - xi q • pA q = lc q (1 - Polynomial.C (xi q) * Polynomial.X) := by
        simp [lc, Algebra.smul_def]
      rw [hp, la3 v₀ (xi q)⁻¹ hv₀_A]
      simp [mul_inv_cancel₀ (la5 hq0)]
    have hv₀_Bs : op (pBs q) • v₀ = 0 := by
      change I.mkQ (pB q ^ (m + 1) * pBs q) = 0
      rw [pow_succ, mul_assoc, ← ljk]
      change op (lc q lae) • I.mkQ (pB q ^ m) = 0
      have hmA := heig (m : ℤ)
      rw [lx, ← zpow_add₀ (la5 hq0), neg_add_cancel, zpow_zero] at hmA
      rw [la3 _ 1 hmA lae]
      simp [lfi]
    have hker_wlt : LinearMap.ker (lbi q) ≤ LinearMap.ker ι₀ := by
      rw [← (lgd (q := q)).2]
      rintro _ ⟨x, rfl⟩
      show op (x.1 (0 : Fin 2)) • v₀ = 0
      rw [lf1 q x, op_add, add_smul, op_mul, mul_smul,
        hv₀_1xA, smul_zero, op_mul, mul_smul, hv₀_Bs, smul_zero, add_zero]
    choose wsec hwsec using (lgd (q := q)).1
    let ι : Wlt0 q →ₗ[Dᵐᵒᵖ] (D ⧸ I) :=
      { toFun := fun w => ι₀ (wsec w)
        map_add' := fun a b => sub_eq_zero.mp <| by
          rw [← map_add, ← map_sub]; exact hker_wlt (by rw [LinearMap.mem_ker, map_sub, map_add,
            hwsec, hwsec, hwsec, sub_self])
        map_smul' := fun r a => sub_eq_zero.mp <| by
          dsimp only [RingHom.id_apply]
          rw [← ι₀.map_smul, ← map_sub]; exact hker_wlt (by rw [LinearMap.mem_ker, map_sub,
            LinearMap.map_smul, hwsec, hwsec, sub_self]) }
    have hι_ap : ∀ d : D, ι (lbi q d) = I.mkQ (pB q ^ (m + 1) * d) := fun d =>
      sub_eq_zero.mp <| by
        change ι₀ (wsec (lbi q d)) - ι₀ d = 0
        rw [← map_sub]; exact hker_wlt (by rw [LinearMap.mem_ker, map_sub, hwsec, sub_self])
    have hwge_pB_pow : ∀ j ≤ m, ∃ c : ℂ, c ≠ 0 ∧
        op (pB q ^ j) • lq q m = las q c (lq q (m - j)) := by
      intro j
      induction j with
      | zero => intro _; exact ⟨1, one_ne_zero, lb8 (by rw [la2]; simp)⟩
      | succ j ih =>
        intro hj
        obtain ⟨c₀, hc₀, heq⟩ := ih (by omega)
        have hsub : m - j = (m - (j + 1)) + 1 := by omega
        let c₁ := xi q ^ (m - (j + 1) + 1) * (1 - xi q ^ (m - (j + 1) + 1))
        have hc₁ : c₁ ≠ 0 := mul_ne_zero (pow_ne_zero _ (la5 hq0))
          (sub_ne_zero.mpr (by
            have hne := lct hq0 hq1 (k := ((m - (j + 1) + 1 : ℕ) : ℤ)) (by omega)
            rw [zpow_natCast] at hne; exact hne.symm))
        refine ⟨c₀ * c₁, mul_ne_zero hc₀ hc₁, ?_⟩
        rw [pow_succ, op_mul, mul_smul, heq, hsub]
        change op (pB q) • (op (algebraMap ℂ D c₀) • _) = _
        rw [← mul_smul, ← op_mul, Algebra.commutes, op_mul, mul_smul, lhw]
        exact lb8 (by
          change (las q c₀ (las q c₁ _)).val = (las q (c₀ * c₁) _).val
          rw [la2, la2, la2, smul_smul])
    have hwge_pB_kill : op (pB q ^ (m + 1)) • lq q m = 0 := by
      obtain ⟨c, _, heq⟩ := hwge_pB_pow m le_rfl
      rw [Nat.sub_self] at heq
      rw [pow_succ, op_mul, mul_smul, heq]
      change op (pB q) • (op (algebraMap ℂ D c) • lq q 0) = 0
      rw [← mul_smul, ← op_mul, Algebra.commutes, op_mul, mul_smul, lhv, smul_zero]
    have hπ_gen : ∀ d : ℤ, d ≤ (m : ℤ) → ∃ c : ℂ, c ≠ 0 ∧
        π (I.mkQ (la7 q d)) = las q c (lq q (m - d).toNat) := fun d hd => by
      rw [hπ_ap]
      rcases Int.eq_nat_or_neg d with ⟨j, rfl | rfl⟩
      · have hjm : j ≤ m := by omega
        obtain ⟨c, hc, heq⟩ := hwge_pB_pow j hjm
        have htn : ((m : ℤ) - (j : ℤ)).toNat = m - j := by omega
        rw [lx, htn]; exact ⟨c, hc, heq⟩
      · have hstep : ∀ l : ℕ, op (pBs q ^ l) • lq q m = lq q (m + l) := by
          intro l; induction l with
          | zero => simp
          | succ l ihl => rw [pow_succ, op_mul, mul_smul, ihl, lju, add_assoc]
        have htn : ((m : ℤ) - -(j : ℤ)).toNat = m + j := by omega
        rw [lh, hstep, htn]
        exact ⟨1, one_ne_zero, lb8 (by rw [la2, one_smul])⟩
    have hex_seq : LinearMap.range ι = LinearMap.ker π := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨w, rfl⟩
        obtain ⟨d, rfl⟩ := (lgd (q := q)).1 w
        show π (ι (lbi q d)) = 0
        rw [hι_ap, hπ_ap, op_mul, mul_smul, hwge_pB_kill, smul_zero]
      · intro x hx
        obtain ⟨r, hr⟩ := hexp x
        have hsplit := (Finset.sum_filter_add_sum_filter_not r.support (fun d : ℤ => d ≤ (m : ℤ))
          (fun d => op (algebraMap ℂ D (r d)) • I.mkQ (la7 q d))).symm
        rw [hr, hsplit]
        have hgt_mem : (∑ d ∈ r.support with ¬ d ≤ (m : ℤ),
            op (algebraMap ℂ D (r d)) • I.mkQ (la7 q d)) ∈ LinearMap.range ι := by
          refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ ?_
          have hdm : (m : ℤ) < d := by
            have := (Finset.mem_filter.mp hd).2; omega
          let l : ℕ := (d - (m + 1)).toNat
          have hdeq : d = ((m + 1 + l : ℕ) : ℤ) := by omega
          rw [hdeq, lx, pow_add, ← hι_ap]
          exact ⟨lbi q (pB q ^ l), rfl⟩
        have hle_zero : (∑ d ∈ r.support with d ≤ (m : ℤ),
            op (algebraMap ℂ D (r d)) • I.mkQ (la7 q d)) = 0 := by
          have hπ0 : π (∑ d ∈ r.support with d ≤ (m : ℤ),
              op (algebraMap ℂ D (r d)) • I.mkQ (la7 q d)) = 0 := by
            have h1 : π x = 0 := hx
            rw [hr, hsplit, map_add] at h1
            rcases hgt_mem with ⟨w, hw⟩
            obtain ⟨dw, rfl⟩ := (lgd (q := q)).1 w
            have h2 : π (ι (lbi q dw)) = 0 := by
              rw [hι_ap, hπ_ap, op_mul, mul_smul, hwge_pB_kill, smul_zero]
            rw [← hw, h2, add_zero] at h1
            exact h1
          refine sum_eq_zero fun d₀ hd₀ => ?_
          have hd₀m : d₀ ≤ (m : ℤ) := (Finset.mem_filter.mp hd₀).2
          let ev : Wge0 q →+ ℂ :=
            { toFun := fun w => w.val ((m : ℤ) - d₀).toNat
              map_zero' := rfl
              map_add' := fun _ _ => rfl }
          have hev : ev (π (∑ d ∈ r.support with d ≤ (m : ℤ),
              op (algebraMap ℂ D (r d)) • I.mkQ (la7 q d))) = 0 := by
            rw [hπ0]; rfl
          rw [map_sum, map_sum, sum_eq_single d₀] at hev
          · obtain ⟨c, hc, hce⟩ := hπ_gen d₀ hd₀m
            rw [LinearMap.map_smul, hce] at hev
            change (las q (r d₀) (las q c _)).val _ = 0 at hev
            rw [la2, la2] at hev
            simp only [lq, Finsupp.smul_single, smul_eq_mul, mul_one,
              Finsupp.single_eq_same] at hev
            rw [(mul_eq_zero.mp hev).resolve_right hc, map_zero, op_zero, zero_smul]
          · intro d hd hne
            have hdm : d ≤ (m : ℤ) := (Finset.mem_filter.mp hd).2
            obtain ⟨c, _, hce⟩ := hπ_gen d hdm
            rw [LinearMap.map_smul, hce]
            change (las q (r d) (las q c _)).val _ = 0
            rw [la2, la2]
            have hne' : ((m : ℤ) - d).toNat ≠ ((m : ℤ) - d₀).toNat := by omega
            simp [lq, Finsupp.single_eq_of_ne (Ne.symm hne')]
          · intro h; exact (h hd₀).elim
        rw [hle_zero, zero_add]
        exact hgt_mem
    exact les (li4 hq1) hWlt (li3 hq0 hq1) hWge
      ι π hπ_surj hex_seq f hf_surj
  · -- Case n = -(k + 1) < 0: exact 0 → Wge0 → D ⧸ I → Wlt0 → 0
    obtain ⟨π, hπ_ap⟩ := hlinMap (lk q k) (ldj k)
    have hπ_surj : Function.Surjective π := fun y => by
      obtain ⟨d, rfl⟩ := li4 hq1 (lk q k)
        (fun h => (one_ne_zero (α := ℂ)) (by
          have h0 := congrArg (fun z : Wlt0 q => z.val k) h
          change single k (1 : ℂ) k = (0 : ℕ →₀ ℂ) k at h0
          rw [Finsupp.single_eq_same] at h0; exact h0)) y
      exact ⟨I.mkQ d, hπ_ap d⟩
    let v₀ : D ⧸ I := I.mkQ (pBs q ^ (k + 1))
    let ι₀ : D →ₗ[Dᵐᵒᵖ] (D ⧸ I) :=
      { toFun := fun d => op d • v₀
        map_add' := fun a b => by rw [op_add, add_smul]
        map_smul' := fun r a => by
          show op (a * r.unop) • v₀ = op r.unop • (op a • v₀)
          rw [op_mul, mul_smul] }
    have hv₀_A : op (pA q) • v₀ = v₀ := by
      have h := heig (-((k + 1 : ℕ) : ℤ))
      rw [lh, neg_neg, ← zpow_add₀ (la5 hq0), add_neg_cancel,
        zpow_zero, map_one, op_one, one_smul] at h
      exact h
    have hv₀_1A : op (1 - pA q) • v₀ = 0 := by
      rw [op_sub, sub_smul, op_one, one_smul, hv₀_A, sub_self]
    have hv₀_B : op (pB q) • v₀ = 0 := by
      change I.mkQ (pBs q ^ (k + 1) * pB q) = 0
      rw [pow_succ, mul_assoc, ← ldt]
      change op (lc q (lf q 1 lae)) • I.mkQ (pBs q ^ k) = 0
      have hkA := heig (-(k : ℤ))
      rw [lh, neg_neg, ← zpow_add₀ (la5 hq0),
        show (k : ℤ) + -((k + 1 : ℕ) : ℤ) = -1 by omega, zpow_neg_one] at hkA
      rw [la3 _ (xi q)⁻¹ hkA _]
      simp [leq, mul_inv_cancel₀ (la5 hq0), lfi]
    have hker_wge : LinearMap.ker (lau q) ≤ LinearMap.ker ι₀ := by
      rw [← (lgb hq0).2]
      rintro _ ⟨x, rfl⟩
      show op (x.1 (0 : Fin 2)) • v₀ = 0
      rw [lf0 q x, op_add, add_smul, op_mul, mul_smul,
        hv₀_1A, smul_zero, op_mul, mul_smul, hv₀_B, smul_zero, add_zero]
    choose wsec hwsec using (lgb hq0).1
    let ι : Wge0 q →ₗ[Dᵐᵒᵖ] (D ⧸ I) :=
      { toFun := fun w => ι₀ (wsec w)
        map_add' := fun a b => sub_eq_zero.mp <| by
          rw [← map_add, ← map_sub]; exact hker_wge (by rw [LinearMap.mem_ker, map_sub, map_add,
            hwsec, hwsec, hwsec, sub_self])
        map_smul' := fun r a => sub_eq_zero.mp <| by
          dsimp only [RingHom.id_apply]
          rw [← ι₀.map_smul, ← map_sub]; exact hker_wge (by rw [LinearMap.mem_ker, map_sub,
            LinearMap.map_smul, hwsec, hwsec, sub_self]) }
    have hι_ap : ∀ d : D, ι (lau q d) = I.mkQ (pBs q ^ (k + 1) * d) := fun d =>
      sub_eq_zero.mp <| by
        change ι₀ (wsec (lau q d)) - ι₀ d = 0
        rw [← map_sub]; exact hker_wge (by rw [LinearMap.mem_ker, map_sub, hwsec, sub_self])
    have hwlt_pBs_pow : ∀ j ≤ k, ∃ c : ℂ, c ≠ 0 ∧
        op (pBs q ^ j) • lk q k = lal q c (lk q (k - j)) := by
      intro j
      induction j with
      | zero => intro _; exact ⟨1, one_ne_zero, lbg (by rw [l9]; simp)⟩
      | succ j ih =>
        intro hj
        obtain ⟨c₀, hc₀, heq⟩ := ih (by omega)
        have hsub : k - j = (k - (j + 1)) + 1 := by omega
        let e1 : ℤ := -((k - (j + 1) + 1 : ℕ) : ℤ)
        let c₁ : ℂ := xi q ^ e1 * (1 - xi q ^ e1)
        have hc₁ : c₁ ≠ 0 := mul_ne_zero (lbm hq0 _)
          (sub_ne_zero.mpr (lct hq0 hq1 (by omega)).symm)
        refine ⟨c₀ * c₁, mul_ne_zero hc₀ hc₁, ?_⟩
        rw [pow_succ, op_mul, mul_smul, heq, hsub]
        change op (pBs q) • (op (algebraMap ℂ D c₀) • _) = _
        rw [← mul_smul, ← op_mul, Algebra.commutes, op_mul, mul_smul, le5]
        exact lbg (by
          change (lal q c₀ (lal q c₁ _)).val = (lal q (c₀ * c₁) _).val
          rw [l9, l9, l9, smul_smul])
    have hwlt_pBs_kill : op (pBs q ^ (k + 1)) • lk q k = 0 := by
      obtain ⟨c, _, heq⟩ := hwlt_pBs_pow k le_rfl
      rw [Nat.sub_self] at heq
      rw [pow_succ, op_mul, mul_smul, heq]
      change op (pBs q) • (op (algebraMap ℂ D c) • lk q 0) = 0
      rw [← mul_smul, ← op_mul, Algebra.commutes, op_mul, mul_smul, lfg, smul_zero]
    have hπ_gen : ∀ d : ℤ, -(k : ℤ) ≤ d → ∃ c : ℂ, c ≠ 0 ∧
        π (I.mkQ (la7 q d)) = lal q c (lk q ((k : ℤ) + d).toNat) := fun d hd => by
      rw [hπ_ap]
      rcases Int.eq_nat_or_neg d with ⟨j, rfl | rfl⟩
      · have hstep : ∀ l : ℕ, op (pB q ^ l) • lk q k = lk q (k + l) := by
          intro l; induction l with
          | zero => simp
          | succ l ihl => rw [pow_succ, op_mul, mul_smul, ihl, lkc, add_assoc]
        have htn : ((k : ℤ) + (j : ℤ)).toNat = k + j := by omega
        rw [lx, hstep, htn]
        exact ⟨1, one_ne_zero, lbg (by rw [l9, one_smul])⟩
      · have hjk : j ≤ k := by omega
        obtain ⟨c, hc, heq⟩ := hwlt_pBs_pow j hjk
        have htn : ((k : ℤ) + -(j : ℤ)).toNat = k - j := by omega
        rw [lh, htn]; exact ⟨c, hc, heq⟩
    have hex_seq : LinearMap.range ι = LinearMap.ker π := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨w, rfl⟩
        obtain ⟨d, rfl⟩ := (lgb hq0).1 w
        show π (ι (lau q d)) = 0
        rw [hι_ap, hπ_ap, op_mul, mul_smul, hwlt_pBs_kill, smul_zero]
      · intro x hx
        obtain ⟨r, hr⟩ := hexp x
        have hsplit := (Finset.sum_filter_add_sum_filter_not r.support (fun d : ℤ => -(k : ℤ) ≤ d)
          (fun d => op (algebraMap ℂ D (r d)) • I.mkQ (la7 q d))).symm
        rw [hr, hsplit]
        have hlt_mem : (∑ d ∈ r.support with ¬ -(k : ℤ) ≤ d,
            op (algebraMap ℂ D (r d)) • I.mkQ (la7 q d)) ∈ LinearMap.range ι := by
          refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ ?_
          have hdk : d < -(k : ℤ) := by have := (Finset.mem_filter.mp hd).2; omega
          let l : ℕ := (-d - (k + 1)).toNat
          have hdeq : d = -((k + 1 + l : ℕ) : ℤ) := by omega
          rw [hdeq, lh, pow_add, ← hι_ap]
          exact ⟨lau q (pBs q ^ l), rfl⟩
        have hge_zero : (∑ d ∈ r.support with -(k : ℤ) ≤ d,
            op (algebraMap ℂ D (r d)) • I.mkQ (la7 q d)) = 0 := by
          have hπ0 : π (∑ d ∈ r.support with -(k : ℤ) ≤ d,
              op (algebraMap ℂ D (r d)) • I.mkQ (la7 q d)) = 0 := by
            have h1 : π x = 0 := hx
            rw [hr, hsplit, map_add] at h1
            rcases hlt_mem with ⟨w, hw⟩
            obtain ⟨dw, rfl⟩ := (lgb hq0).1 w
            have h2 : π (ι (lau q dw)) = 0 := by
              rw [hι_ap, hπ_ap, op_mul, mul_smul, hwlt_pBs_kill, smul_zero]
            rw [← hw, h2, add_zero] at h1
            exact h1
          refine sum_eq_zero fun d₀ hd₀ => ?_
          have hd₀k : -(k : ℤ) ≤ d₀ := (Finset.mem_filter.mp hd₀).2
          let ev : Wlt0 q →+ ℂ :=
            { toFun := fun w => w.val ((k : ℤ) + d₀).toNat
              map_zero' := rfl
              map_add' := fun _ _ => rfl }
          have hev : ev (π (∑ d ∈ r.support with -(k : ℤ) ≤ d,
              op (algebraMap ℂ D (r d)) • I.mkQ (la7 q d))) = 0 := by
            rw [hπ0]; rfl
          rw [map_sum, map_sum, sum_eq_single d₀] at hev
          · obtain ⟨c, hc, hce⟩ := hπ_gen d₀ hd₀k
            rw [LinearMap.map_smul, hce] at hev
            change (lal q (r d₀) (lal q c _)).val _ = 0 at hev
            rw [l9, l9] at hev
            simp only [lk, Finsupp.smul_single, smul_eq_mul, mul_one,
              Finsupp.single_eq_same] at hev
            rw [(mul_eq_zero.mp hev).resolve_right hc, map_zero, op_zero, zero_smul]
          · intro d hd hne
            have hdk : -(k : ℤ) ≤ d := (Finset.mem_filter.mp hd).2
            obtain ⟨c, _, hce⟩ := hπ_gen d hdk
            rw [LinearMap.map_smul, hce]
            change (lal q (r d) (lal q c _)).val _ = 0
            rw [l9, l9]
            have hne' : ((k : ℤ) + d).toNat ≠ ((k : ℤ) + d₀).toNat := by omega
            simp [lk, Finsupp.single_eq_of_ne (Ne.symm hne')]
          · intro h; exact (h hd₀).elim
        rw [hge_zero, zero_add]
        exact hlt_mem
    exact les (li3 hq0 hq1) hWge (li4 hq1) hWlt
      ι π hπ_surj hex_seq f hf_surj
def l6 (q : ℝ) : Podles q →ₐ[ℂ] ℂ[X] :=
  lbb 0 Polynomial.X 0 (by simp) (by simp) (by simp) (by simp)
def l4 (q : ℝ) : Podles q →ₐ[ℂ] ℂ[X] :=
  lbb 0 0 Polynomial.X (by simp) (by simp) (by simp) (by simp)
lemma lix {q : ℝ} (hq0 : 0 < q) (x : Podles q) (m : ℕ) :
    (l6 q x).coeff m = eval 0 (ly hq0 x (m : ℤ)) := by
  have hA : l6 q (pA q) = 0 := lai _ _ _ _ _ _ _
  have hB : l6 q (pB q) = Polynomial.X := laa _ _ _ _ _ _ _
  have hBs : l6 q (pBs q) = 0 := la9 _ _ _ _ _ _ _
  have hpoly : ∀ f : ℂ[X], l6 q (lc q f) = Polynomial.C (eval 0 f) := fun f => by
      induction f using Polynomial.induction_on' with
      | add f g hf hg => simp [hf, hg]
      | monomial n c =>
        rcases n with _ | n
        · simp [lc, Polynomial.algebraMap_eq]
        · rw [← Polynomial.C_mul_X_pow_eq_monomial]
          simp [lc, hA, pow_succ]
  have hind : ∀ v : lbh, (l6 q (lah q v)).coeff m = eval 0 (v m) := fun v => by
      induction v using Finsupp.induction with
      | zero => simp
      | single_add d f g _ _ ih =>
        rw [map_add, map_add, coeff_add, ih, Finsupp.add_apply, eval_add]
        congr 1
        rw [lv, map_mul, hpoly]
        rcases Int.eq_nat_or_neg d with ⟨k, rfl | rfl⟩
        · rw [lx, map_pow, hB, mul_comm, Polynomial.coeff_C_mul_X_pow]
          by_cases hkm : m = k
          · subst hkm; simp
          · have hne : (k : ℤ) ≠ (m : ℤ) := by omega
            simp [hkm, Finsupp.single_eq_of_ne (Ne.symm hne)]
        · rcases k with _ | k
          · simp only [Int.ofNat_zero, neg_zero, lc7, map_one, one_mul, Polynomial.coeff_C]
            by_cases hm0 : m = 0
            · subst hm0; simp
            · have hne : (m : ℤ) ≠ 0 := by omega
              simp [hm0, Finsupp.single_eq_of_ne hne]
          · have hne : (m : ℤ) ≠ -((k + 1 : ℕ) : ℤ) := by omega
            rw [lh, map_pow, hBs, zero_pow (Nat.succ_ne_zero k), zero_mul,
              coeff_zero, Finsupp.single_eq_of_ne hne, Polynomial.eval_zero]
  conv_lhs => rw [← lax hq0 x]
  exact hind (ly hq0 x)
lemma lks {q : ℝ} (hq0 : 0 < q) (x : Podles q) (m : ℕ) :
    (l4 q x).coeff m = eval 0 (ly hq0 x (-(m : ℤ))) := by
  have hA : l4 q (pA q) = 0 := lai _ _ _ _ _ _ _
  have hB : l4 q (pB q) = 0 := laa _ _ _ _ _ _ _
  have hBs : l4 q (pBs q) = Polynomial.X := la9 _ _ _ _ _ _ _
  have hpoly : ∀ f : ℂ[X], l4 q (lc q f) = Polynomial.C (eval 0 f) := fun f => by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp [hf, hg]
    | monomial n c =>
      rcases n with _ | n
      · simp [lc, Polynomial.algebraMap_eq]
      · rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [lc, hA, pow_succ]
  have hind : ∀ v : lbh, (l4 q (lah q v)).coeff m = eval 0 (v (-(m : ℤ))) := fun v => by
    induction v using Finsupp.induction with
    | zero => simp
    | single_add d f g _ _ ih =>
      rw [map_add, map_add, coeff_add, ih, Finsupp.add_apply, eval_add]
      congr 1
      rw [lv, map_mul, hpoly]
      rcases Int.eq_nat_or_neg d with ⟨k, rfl | rfl⟩
      · rcases k with _ | k
        · simp only [Int.ofNat_zero, lc7, map_one, one_mul, Polynomial.coeff_C]
          by_cases hm0 : m = 0
          · subst hm0; simp
          · have hne : -(m : ℤ) ≠ 0 := by omega
            simp [hm0, Finsupp.single_eq_of_ne hne]
        · have hne : -(m : ℤ) ≠ ((k + 1 : ℕ) : ℤ) := by omega
          rw [lx, map_pow, hB, zero_pow (Nat.succ_ne_zero k), zero_mul,
            coeff_zero, Finsupp.single_eq_of_ne hne, Polynomial.eval_zero]
      · rw [lh, map_pow, hBs, mul_comm, Polynomial.coeff_C_mul_X_pow]
        by_cases hkm : m = k
        · subst hkm; simp
        · have hne : -(m : ℤ) ≠ -(k : ℤ) := by omega
          simp [hkm, Finsupp.single_eq_of_ne hne]
  conv_lhs => rw [← lax hq0 x]
  exact hind (ly hq0 x)
structure Mplus (q : ℝ) where
  val : ℂ[X]
lemma lc8 {q : ℝ} {x y : Mplus q} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg Mplus.mk h
instance (q : ℝ) : AddCommGroup (Mplus q) :=
  (show Mplus q ≃ ℂ[X] from ⟨Mplus.val, Mplus.mk, fun x => by cases x; rfl, fun _ => rfl⟩
    ).addCommGroup
instance instModuleRightMplus (q : ℝ) : Module (Podles q)ᵐᵒᵖ (Mplus q) where
  smul r x := ⟨x.val * l6 q r.unop⟩
  one_smul x := lc8 (by show x.val * l6 q 1 = x.val; rw [map_one, mul_one])
  mul_smul r s x := lc8 (by
    show x.val * l6 q (s.unop * r.unop) = x.val * l6 q s.unop * l6 q r.unop
    rw [map_mul, mul_assoc])
  smul_zero r := lc8 (zero_mul _)
  smul_add r x y := lc8 (add_mul x.val y.val _)
  add_smul r s x := lc8 (by
    show x.val * l6 q (r.unop + s.unop) = x.val * l6 q r.unop + x.val * l6 q s.unop
    rw [map_add, mul_add])
  zero_smul x := lc8 (by show x.val * l6 q 0 = 0; rw [map_zero, mul_zero])
structure Mminus (q : ℝ) where
  val : ℂ[X]
lemma lbj {q : ℝ} {x y : Mminus q} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg Mminus.mk h
instance (q : ℝ) : AddCommGroup (Mminus q) := (show Mminus q ≃ ℂ[X] from
    ⟨Mminus.val, Mminus.mk, fun x => by cases x; rfl, fun _ => rfl⟩).addCommGroup
instance instModuleRightMminus (q : ℝ) : Module (Podles q)ᵐᵒᵖ (Mminus q) where
  smul r x := ⟨x.val * l4 q r.unop⟩
  one_smul x := lbj (by show x.val * l4 q 1 = x.val; rw [map_one, mul_one])
  mul_smul r s x := lbj (by
    show x.val * l4 q (s.unop * r.unop) = x.val * l4 q s.unop * l4 q r.unop
    rw [map_mul, mul_assoc])
  smul_zero r := lbj (zero_mul _)
  smul_add r x y := lbj (add_mul x.val y.val _)
  add_smul r s x := lbj (by
    show x.val * l4 q (r.unop + s.unop) = x.val * l4 q r.unop + x.val * l4 q s.unop
    rw [map_add, mul_add])
  zero_smul x := lbj (by show x.val * l4 q 0 = 0; rw [map_zero, mul_zero])
lemma llq {q : ℝ} (hq0 : 0 < q) :
    RightSES (Podles q) (lj (l0 (Podles q) 1)) (lj (lc9 q)) (Mplus q) := by
  have := podles_isDomain hq0
  let D := Podles q
  let e1 : lj (l0 D 1) ≃ₗ[Dᵐᵒᵖ] D := (ldl D 1).trans (ley D)
  have hcol1 : (fun i : Fin 2 => lbe q i 1) ∈ lbq (lc9 q) := l2.mpr <| funext fun i =>
      congrFun (congrFun (lgx q) i) (1 : Fin 2)
  let col1 : lj (lc9 q) := ⟨fun i : Fin 2 => lbe q i 1, hcol1⟩
  let ι₀ : D →ₗ[Dᵐᵒᵖ] lj (lc9 q) :=
    { toFun := fun d => op d • col1
      map_add' := fun a b => by rw [op_add, add_smul]
      map_smul' := fun r a => by
        show op (a * r.unop) • col1 = op r.unop • (op a • col1)
        rw [op_mul, mul_smul] }
  have hι₀_inj : Function.Injective ι₀ := fun a b hab => by
    have h0 : pBs q * a = pBs q * b := congrFun (congrArg Subtype.val hab) (0 : Fin 2)
    exact mul_left_cancel₀ (ljd hq0) h0
  let π : lj (lc9 q) →ₗ[Dᵐᵒᵖ] Mplus q :=
    { toFun := fun x => ⟨l6 q (x.1 (0 : Fin 2))⟩
      map_add' := fun a b => lc8 (map_add (l6 q) _ _)
      map_smul' := fun r a => lc8 (map_mul (l6 q) (a.1 (0 : Fin 2)) r.unop) }
  have hπ_surj : Function.Surjective π := fun y => by
    have hA : l6 q (pA q) = 0 := lai _ _ _ _ _ _ _
    have hB : l6 q (pB q) = Polynomial.X := laa _ _ _ _ _ _ _
    let g0 : lj (lc9 q) := lbz (lc9 q) (Pi.single (0 : Fin 2) 1)
    have hπg0 : π g0 = ⟨1⟩ := lc8 <| by
      have hg0 : g0.1 (0 : Fin 2) = 1 - xi q • pA q := by
        change (lbe q).mulVec (Pi.single (0 : Fin 2) 1) 0 = _; simp [lbe]
      show l6 q (g0.1 (0 : Fin 2)) = 1
      rw [hg0, map_sub, map_one, map_smul, hA, smul_zero, sub_zero]
    let d : D := aeval (pB q) y.val
    have hπd : l6 q d = y.val := by
      have hd : ∀ p : ℂ[X], l6 q (aeval (pB q) p) = aeval (l6 q (pB q)) p := fun p => by
        induction p using Polynomial.induction_on' with
        | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
            map_mul, map_pow, aeval_X, aeval_X, aeval_C, aeval_C, AlgHom.commutes]
      rw [hd y.val, hB, Polynomial.aeval_X_left_apply]
    refine ⟨op d • g0, ?_⟩
    rw [π.map_smul, hπg0]
    exact lc8 (by show 1 * l6 q d = y.val; rw [one_mul, hπd])
  have htoPbw_xiA : ∀ (z : D) (d : ℤ),
      ly hq0 (xi q • (pA q * z)) d = (xi q ^ (d + 1)) • Polynomial.X * ly hq0 z d := by
    intro z d
    have hA : lfw hq0 (pA q) = lff q := lai _ _ _ _ _ _ _
    have h1 : ly hq0 (pA q * z) = lff q (ly hq0 z) := by
      show lfw hq0 (pA q * z) (single 0 1) = _
      rw [map_mul, Module.End.mul_apply, hA]; rfl
    have h2 : ∀ v : lbh, (lff q v) d = (xi q ^ d) • Polynomial.X * v d := fun v => by
      induction v using Finsupp.induction with
      | zero => simp
      | single_add k f g _ _ ih =>
        rw [map_add, Finsupp.add_apply, ih, ld0, Finsupp.add_apply]
        by_cases hkd : k = d
        · subst hkd; simp [mul_add]
        · simp [Finsupp.single_eq_of_ne (Ne.symm hkd)]
    rw [map_smul, h1, Finsupp.smul_apply, h2, zpow_add₀ (la5 hq0), zpow_one,
      mul_comm (xi q ^ d), ← smul_mul_assoc, smul_smul]
  have htoPbw_pBs : ∀ (z : D) (m : ℕ), ly hq0 (pBs q * z) (m : ℤ) =
        lf q ((m + 1 : ℕ) : ℤ) lae * ly hq0 z ((m + 1 : ℕ) : ℤ) := by
    intro z m
    have hBs : lfw hq0 (pBs q) = lfv q := la9 _ _ _ _ _ _ _
    have h1 : ly hq0 (pBs q * z) = lfv q (ly hq0 z) := by
      show lfw hq0 (pBs q * z) (single 0 1) = _
      rw [map_mul, Module.End.mul_apply, hBs]; rfl
    rw [h1]
    have h2 : ∀ v : lbh, (lfv q v) (m : ℤ) =
        lf q ((m + 1 : ℕ) : ℤ) lae * v ((m + 1 : ℕ) : ℤ) := fun v => by
      induction v using Finsupp.induction with
      | zero => simp
      | single_add k f g _ _ ih =>
        rw [map_add, Finsupp.add_apply, ih, ld4, Finsupp.add_apply]
        by_cases hk : k ≤ 0
        · have hne1 : (m : ℤ) ≠ k - 1 := by omega
          have hne2 : ((m + 1 : ℕ) : ℤ) ≠ k := by omega
          rw [if_pos hk, Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne2,
            zero_add, zero_add]
        · rw [if_neg hk]
          by_cases hkm : k = ((m + 1 : ℕ) : ℤ)
          · subst hkm
            have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
            rw [hsub, Finsupp.single_eq_same, Finsupp.single_eq_same, mul_add]
          · have hne1 : (m : ℤ) ≠ k - 1 := by omega
            rw [Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne (Ne.symm hkm), zero_add,
              zero_add]
    exact h2 (ly hq0 z)
  have hex : LinearMap.range ι₀ = LinearMap.ker π := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨d, rfl⟩
      apply lc8
      have hBs : l6 q (pBs q) = 0 := la9 _ _ _ _ _ _ _
      show l6 q (pBs q * d) = 0
      rw [map_mul, hBs, zero_mul]
    · intro x hx
      have hπ0 : l6 q (x.1 (0 : Fin 2)) = 0 := congrArg Mplus.val hx
      have hrel : xi q • (pA q * x.1 (0 : Fin 2)) = pBs q * x.1 (1 : Fin 2) := by
        have hm := lf1 q x
        have h1 : x.1 (0 : Fin 2) = x.1 (0 : Fin 2) - xi q • (pA q * x.1 (0 : Fin 2)) +
            pBs q * x.1 (1 : Fin 2) := by
          simpa [sub_mul, one_mul, Algebra.smul_mul_assoc] using hm
        exact eq_of_sub_eq_zero (by
          have h2 : (x.1 (0 : Fin 2) - xi q • (pA q * x.1 (0 : Fin 2)) +
              pBs q * x.1 (1 : Fin 2)) - x.1 (0 : Fin 2) = 0 := sub_eq_zero.mpr h1.symm
          rw [← neg_eq_zero, ← h2]; abel)
      have hterm : ∀ d ∈ (ly hq0 (x.1 (0 : Fin 2))).support,
          ∃ u : D, lah q (single d (ly hq0 (x.1 (0 : Fin 2)) d)) = pBs q * u := by
        intro d _
        rcases Int.eq_nat_or_neg d with ⟨m, rfl | rfl⟩
        · have hm := congrArg (fun z => ly hq0 z (m : ℤ)) hrel
          rw [htoPbw_xiA, htoPbw_pBs] at hm
          let cm : ℂ := xi q ^ ((m + 1 : ℕ) : ℤ)
          have hcm : cm ≠ 0 := lbm hq0 _
          have hcm_eq : xi q ^ ((m : ℤ) + 1) = cm := congrArg (xi q ^ ·) (by omega)
          have hp0_fac : lf q ((m + 1 : ℕ) : ℤ) lae =
              (cm • Polynomial.X) * (1 - cm • Polynomial.X) := by
            simp only [lae, map_sub, map_pow, lcz, cm, Algebra.smul_def]; ring
          rw [hcm_eq, hp0_fac, mul_assoc] at hm
          have hcx_ne : (cm • Polynomial.X : ℂ[X]) ≠ 0 := smul_ne_zero hcm Polynomial.X_ne_zero
          have hfeq : ly hq0 (x.1 (0 : Fin 2)) (m : ℤ) =
              (1 - cm • Polynomial.X) * ly hq0 (x.1 (1 : Fin 2)) ((m + 1 : ℕ) : ℤ) :=
            mul_left_cancel₀ hcx_ne hm
          have hev0 : eval 0 (ly hq0 (x.1 (0 : Fin 2)) (m : ℤ)) = 0 := by
            rw [← lix hq0, hπ0, coeff_zero]
          have hev1 : eval 0 (ly hq0 (x.1 (1 : Fin 2)) ((m + 1 : ℕ) : ℤ)) = 0 := by
            have h := congrArg (eval 0) hfeq
            rw [hev0] at h
            simpa [Algebra.smul_def] using h.symm
          have hdvd : Polynomial.X ∣ ly hq0 (x.1 (1 : Fin 2)) ((m + 1 : ℕ) : ℤ) := by
            simpa using (Polynomial.dvd_iff_isRoot (p := _) (a := 0)).mpr hev1
          rcases hdvd with ⟨rm, hrm⟩
          have hf2 : ly hq0 (x.1 (0 : Fin 2)) (m : ℤ) =
              lf q ((m + 1 : ℕ) : ℤ) lae * (cm⁻¹ • rm) := by
            rw [hfeq, hrm, hp0_fac]
            simp only [Algebra.smul_def]
            calc (1 - (algebraMap ℂ ℂ[X]) cm * Polynomial.X) * (Polynomial.X * rm)
                = ((algebraMap ℂ ℂ[X]) cm * (algebraMap ℂ ℂ[X]) cm⁻¹) *
                  ((1 - (algebraMap ℂ ℂ[X]) cm * Polynomial.X) * (Polynomial.X * rm)) := by
                  rw [← map_mul, mul_inv_cancel₀ hcm, map_one, one_mul]
              _ = _ := by ring
          refine ⟨pB q ^ (m + 1) * lc q (cm⁻¹ • rm), ?_⟩
          have hsh := lb6 hq0 (lf q 1 lae) (m : ℤ)
          rw [lx, lbd hq0, show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega] at hsh
          rw [lv, lx, hf2, map_mul, ← mul_assoc, ← hsh, ldt, pow_succ']
          simp only [mul_assoc]
        · rcases m with _ | m
          · have hm := congrArg (fun z => ly hq0 z ((0 : ℕ) : ℤ)) hrel
            rw [htoPbw_xiA, htoPbw_pBs] at hm
            let c0 : ℂ := xi q ^ ((1 : ℕ) : ℤ)
            have hc0 : c0 ≠ 0 := lbm hq0 _
            have hp0_fac : lf q ((1 : ℕ) : ℤ) lae =
                (c0 • Polynomial.X) * (1 - c0 • Polynomial.X) := by
              simp only [lae, map_sub, map_pow, lcz, c0, Algebra.smul_def]; ring
            have hfeq : ly hq0 (x.1 (0 : Fin 2)) 0 =
                (1 - c0 • Polynomial.X) * ly hq0 (x.1 (1 : Fin 2)) ((1 : ℕ) : ℤ) :=
              mul_left_cancel₀ (smul_ne_zero hc0 Polynomial.X_ne_zero)
                (by rw [hp0_fac, mul_assoc] at hm; simpa [c0] using hm)
            have hev0 : eval 0 (ly hq0 (x.1 (0 : Fin 2)) (0 : ℤ)) = 0 := by
              simpa using (lix hq0 (x.1 (0 : Fin 2)) 0).symm.trans (by simp [hπ0])
            have hev1 : eval 0 (ly hq0 (x.1 (1 : Fin 2)) ((1 : ℕ) : ℤ)) = 0 := by
              have h := congrArg (eval 0) hfeq
              rw [hev0] at h; simpa [Algebra.smul_def] using h.symm
            obtain ⟨r0, hr0⟩ : Polynomial.X ∣ ly hq0 (x.1 (1 : Fin 2)) ((1 : ℕ) : ℤ) := by
              simpa using (Polynomial.dvd_iff_isRoot (p := _) (a := 0)).mpr hev1
            have hf2 : ly hq0 (x.1 (0 : Fin 2)) 0 = lf q ((1 : ℕ) : ℤ) lae * (c0⁻¹ • r0) := by
              rw [hfeq, hr0, hp0_fac]; simp only [Algebra.smul_def]
              calc (1 - (algebraMap ℂ ℂ[X]) c0 * Polynomial.X) * (Polynomial.X * r0)
                  = ((algebraMap ℂ ℂ[X]) c0 * (algebraMap ℂ ℂ[X]) c0⁻¹) *
                    ((1 - (algebraMap ℂ ℂ[X]) c0 * Polynomial.X) * (Polynomial.X * r0)) := by
                    rw [← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
                _ = _ := by ring
            refine ⟨pB q * lc q (c0⁻¹ • r0), ?_⟩
            simp only [Int.ofNat_zero, neg_zero, lv, lc7, one_mul]
            rw [hf2, map_mul, show ((1 : ℕ) : ℤ) = 1 from rfl, ldt, ← mul_assoc]
          · exact ⟨pBs q ^ m * lc q (ly hq0 (x.1 (0 : Fin 2)) (-((m + 1 : ℕ) : ℤ))), by
              rw [lv, lh, pow_succ', mul_assoc]⟩
      choose uf huf using fun d : { d // d ∈ (ly hq0 (x.1 (0 : Fin 2))).support } =>
        hterm d.1 d.2
      let d₀ : D := ∑ d : { d // d ∈ (ly hq0 (x.1 (0 : Fin 2))).support }, uf d
      have hx0 : x.1 (0 : Fin 2) = pBs q * d₀ := by
        conv_lhs => rw [← lax hq0 (x.1 (0 : Fin 2)),
          ← Finsupp.sum_single (ly hq0 (x.1 (0 : Fin 2)))]
        unfold Finsupp.sum
        rw [map_sum, ← Finset.sum_coe_sort, mul_sum]
        exact sum_congr rfl fun d _ => huf d
      have hx1 : x.1 (1 : Fin 2) = pA q * d₀ := by
        apply mul_left_cancel₀ (ljd hq0)
        rw [← hrel, hx0, ← mul_assoc, ← smul_mul_assoc, ← lfd, mul_assoc]
      refine ⟨d₀, Subtype.ext <| funext fun (i : Fin 2) => ?_⟩
      fin_cases i
      · exact hx0.symm
      · exact hx1.symm
  refine ⟨⟨ι₀.comp e1.toLinearMap, π, hι₀_inj.comp e1.injective, hπ_surj, ?_⟩⟩
  have hrng : LinearMap.range (ι₀.comp e1.toLinearMap) = LinearMap.range ι₀ := by
    ext x; exact ⟨fun ⟨z, hz⟩ => ⟨e1 z, hz⟩, fun ⟨d, hd⟩ => ⟨e1.symm d, by simp [hd]⟩⟩
  rw [hrng, hex]
lemma llb {q : ℝ} (hq0 : 0 < q) :
    RightSES (Podles q) (lj (l0 (Podles q) 1)) (lj (laz q)) (Mminus q) := by
  have := podles_isDomain hq0
  let D := Podles q
  let e1 : lj (l0 D 1) ≃ₗ[Dᵐᵒᵖ] D := (ldl D 1).trans (ley D)
  have hcol1 : (fun i : Fin 2 => lb7 q i 1) ∈ lbq (laz q) := l2.mpr <| funext fun i =>
      congrFun (congrFun (lgw q) i) (1 : Fin 2)
  let col1 : lj (laz q) := ⟨fun i : Fin 2 => lb7 q i 1, hcol1⟩
  let ι₀ : D →ₗ[Dᵐᵒᵖ] lj (laz q) :=
    { toFun := fun d => op d • col1
      map_add' := fun a b => by rw [op_add, add_smul]
      map_smul' := fun r a => by
        show op (a * r.unop) • col1 = op r.unop • (op a • col1)
        rw [op_mul, mul_smul] }
  have hι₀_inj : Function.Injective ι₀ := fun a b hab => by
    have h0 : pB q * a = pB q * b := congrFun (congrArg Subtype.val hab) (0 : Fin 2)
    exact mul_left_cancel₀ (lk1 hq0) h0
  let π : lj (laz q) →ₗ[Dᵐᵒᵖ] Mminus q :=
    { toFun := fun x => ⟨l4 q (x.1 (0 : Fin 2))⟩
      map_add' := fun a b => lbj (map_add (l4 q) _ _)
      map_smul' := fun r a => lbj (map_mul (l4 q) (a.1 (0 : Fin 2)) r.unop) }
  have hπ_surj : Function.Surjective π := fun y => by
    have hA : l4 q (pA q) = 0 := lai _ _ _ _ _ _ _
    have hBs : l4 q (pBs q) = Polynomial.X := la9 _ _ _ _ _ _ _
    let g0 : lj (laz q) := lbz (laz q) (Pi.single (0 : Fin 2) 1)
    have hπg0 : π g0 = ⟨1⟩ := lbj <| by
      have hg0 : g0.1 (0 : Fin 2) = 1 - pA q := by
        change (lb7 q).mulVec (Pi.single (0 : Fin 2) 1) 0 = _; simp [lb7]
      show l4 q (g0.1 (0 : Fin 2)) = 1
      rw [hg0, map_sub, map_one, hA, sub_zero]
    let d : D := aeval (pBs q) y.val
    have hπd : l4 q d = y.val := by
      have hd : ∀ p : ℂ[X], l4 q (aeval (pBs q) p) = aeval (l4 q (pBs q)) p := fun p => by
        induction p using Polynomial.induction_on' with
        | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
            map_mul, map_pow, aeval_X, aeval_X, aeval_C, aeval_C, AlgHom.commutes]
      rw [hd y.val, hBs, Polynomial.aeval_X_left_apply]
    refine ⟨op d • g0, ?_⟩
    rw [π.map_smul, hπg0]
    exact lbj (by show 1 * l4 q d = y.val; rw [one_mul, hπd])
  have htoPbw_A : ∀ (z : D) (d : ℤ),
      ly hq0 (pA q * z) d = (xi q ^ d) • Polynomial.X * ly hq0 z d := fun z d => by
    have hA : lfw hq0 (pA q) = lff q := lai _ _ _ _ _ _ _
    have h1 : ly hq0 (pA q * z) = lff q (ly hq0 z) := by
      show lfw hq0 (pA q * z) (single 0 1) = _
      rw [map_mul, Module.End.mul_apply, hA]; rfl
    rw [h1]
    induction (ly hq0 z) using Finsupp.induction with
    | zero => simp
    | single_add k f g _ _ ih =>
      rw [map_add, Finsupp.add_apply, ih, ld0, Finsupp.add_apply]
      by_cases hkd : k = d
      · subst hkd; simp [mul_add]
      · simp [Finsupp.single_eq_of_ne (Ne.symm hkd)]
  have htoPbw_pB : ∀ (z : D) (m : ℕ), ly hq0 (pB q * z) (-(m : ℤ)) =
        lf q (-(m : ℤ)) lae * ly hq0 z (-((m + 1 : ℕ) : ℤ)) := fun z m => by
    have hB : lfw hq0 (pB q) = lhz q := laa _ _ _ _ _ _ _
    have h1 : ly hq0 (pB q * z) = lhz q (ly hq0 z) := by
      show lfw hq0 (pB q * z) (single 0 1) = _
      rw [map_mul, Module.End.mul_apply, hB]; rfl
    rw [h1]
    induction (ly hq0 z) using Finsupp.induction with
    | zero => simp
    | single_add k f g _ _ ih =>
      rw [map_add, Finsupp.add_apply, ih, ldm, Finsupp.add_apply]
      by_cases hk : 0 ≤ k
      · have hne1 : -(m : ℤ) ≠ k + 1 := by omega
        have hne2 : -((m + 1 : ℕ) : ℤ) ≠ k := by omega
        rw [if_pos hk, Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne2,
          zero_add, zero_add]
      · rw [if_neg hk]
        by_cases hkm : k = -((m + 1 : ℕ) : ℤ)
        · subst hkm
          have hadd : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
          rw [hadd, Finsupp.single_eq_same, Finsupp.single_eq_same, mul_add]
        · have hne1 : -(m : ℤ) ≠ k + 1 := by omega
          rw [Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne (Ne.symm hkm), zero_add,
            zero_add]
  have hex : LinearMap.range ι₀ = LinearMap.ker π := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨d, rfl⟩
      apply lbj
      have hB : l4 q (pB q) = 0 := laa _ _ _ _ _ _ _
      show l4 q (pB q * d) = 0
      rw [map_mul, hB, zero_mul]
    · intro x hx
      have hπ0 : l4 q (x.1 (0 : Fin 2)) = 0 := congrArg Mminus.val hx
      have hrel : pA q * x.1 (0 : Fin 2) = pB q * x.1 (1 : Fin 2) := by
        have hm := lf0 q x
        have h1 : x.1 (0 : Fin 2) = x.1 (0 : Fin 2) - pA q * x.1 (0 : Fin 2) +
            pB q * x.1 (1 : Fin 2) := by simpa [sub_mul, one_mul] using hm
        exact eq_of_sub_eq_zero (by
          have h2 : (x.1 (0 : Fin 2) - pA q * x.1 (0 : Fin 2) +
              pB q * x.1 (1 : Fin 2)) - x.1 (0 : Fin 2) = 0 := sub_eq_zero.mpr h1.symm
          rw [← neg_eq_zero, ← h2]; abel)
      have hneg_case : ∀ m : ℕ, ∃ u : D,
          lah q (single (-(m : ℤ)) (ly hq0 (x.1 (0 : Fin 2)) (-(m : ℤ)))) = pB q * u := fun m => by
        have hm := congrArg (fun z => ly hq0 z (-(m : ℤ))) hrel
        rw [htoPbw_A, htoPbw_pB] at hm
        let cm : ℂ := xi q ^ (-(m : ℤ))
        have hcm : cm ≠ 0 := lbm hq0 _
        have hp0_fac : lf q (-(m : ℤ)) lae = (cm • Polynomial.X) * (1 - cm • Polynomial.X) := by
          simp only [lae, map_sub, map_pow, lcz, cm, Algebra.smul_def]; ring
        rw [hp0_fac, mul_assoc] at hm
        have hfeq : ly hq0 (x.1 (0 : Fin 2)) (-(m : ℤ)) =
            (1 - cm • Polynomial.X) * ly hq0 (x.1 (1 : Fin 2)) (-((m + 1 : ℕ) : ℤ)) :=
          mul_left_cancel₀ (smul_ne_zero hcm Polynomial.X_ne_zero) hm
        have hev0 : eval 0 (ly hq0 (x.1 (0 : Fin 2)) (-(m : ℤ))) = 0 := by
          rw [← lks hq0, hπ0, coeff_zero]
        have hev1 : eval 0 (ly hq0 (x.1 (1 : Fin 2)) (-((m + 1 : ℕ) : ℤ))) = 0 := by
          have h := congrArg (eval 0) hfeq
          rw [hev0] at h; simpa [Algebra.smul_def] using h.symm
        obtain ⟨rm, hrm⟩ : Polynomial.X ∣ ly hq0 (x.1 (1 : Fin 2)) (-((m + 1 : ℕ) : ℤ)) := by
          simpa using (Polynomial.dvd_iff_isRoot (p := _) (a := 0)).mpr hev1
        have hf2 : ly hq0 (x.1 (0 : Fin 2)) (-(m : ℤ)) = lf q (-(m : ℤ)) lae * (cm⁻¹ • rm) := by
          rw [hfeq, hrm, hp0_fac]; simp only [Algebra.smul_def]
          calc (1 - (algebraMap ℂ ℂ[X]) cm * Polynomial.X) * (Polynomial.X * rm)
              = ((algebraMap ℂ ℂ[X]) cm * (algebraMap ℂ ℂ[X]) cm⁻¹) *
                ((1 - (algebraMap ℂ ℂ[X]) cm * Polynomial.X) * (Polynomial.X * rm)) := by
                rw [← map_mul, mul_inv_cancel₀ hcm, map_one, one_mul]
            _ = _ := by ring
        refine ⟨pBs q ^ (m + 1) * lc q (cm⁻¹ • rm), ?_⟩
        have hsh := lb6 hq0 lae (-(m : ℤ))
        rw [lh] at hsh
        rw [lv, lh, hf2, map_mul, ← mul_assoc, ← hsh, ljk, pow_succ']
        simp only [mul_assoc]
      have hterm : ∀ d : ℤ, ∃ u : D,
          lah q (single d (ly hq0 (x.1 (0 : Fin 2)) d)) = pB q * u := fun d => by
        rcases Int.eq_nat_or_neg d with ⟨m, rfl | rfl⟩
        · rcases m with _ | m
          · simpa using hneg_case 0
          · exact ⟨pB q ^ m * lc q (ly hq0 (x.1 (0 : Fin 2)) ((m + 1 : ℕ) : ℤ)), by
              rw [lv, lx, pow_succ', mul_assoc]⟩
        · exact hneg_case m
      choose uf huf using hterm
      let d₀ : D := ∑ d ∈ (ly hq0 (x.1 (0 : Fin 2))).support, uf d
      have hx0 : x.1 (0 : Fin 2) = pB q * d₀ := by
        conv_lhs => rw [← lax hq0 (x.1 (0 : Fin 2)),
          ← Finsupp.sum_single (ly hq0 (x.1 (0 : Fin 2)))]
        unfold Finsupp.sum
        rw [map_sum, mul_sum]
        exact sum_congr rfl fun d _ => huf d
      have hx1 : x.1 (1 : Fin 2) = (xi q • pA q) * d₀ := by
        apply mul_left_cancel₀ (lk1 hq0)
        rw [← hrel, hx0, ← mul_assoc, led, smul_mul_assoc, smul_mul_assoc,
          mul_assoc, mul_smul_comm]
      refine ⟨d₀, Subtype.ext <| funext fun (i : Fin 2) => ?_⟩
      fin_cases i
      · exact hx0.symm
      · exact hx1.symm
  refine ⟨⟨ι₀.comp e1.toLinearMap, π, hι₀_inj.comp e1.injective, hπ_surj, ?_⟩⟩
  have hrng : LinearMap.range (ι₀.comp e1.toLinearMap) = LinearMap.range ι₀ := by
    ext x; exact ⟨fun ⟨z, hz⟩ => ⟨e1 z, hz⟩, fun ⟨d, hd⟩ => ⟨e1.symm d, by simp [hd]⟩⟩
  rw [hrng, hex]
lemma lhh (q : ℝ) (p : ℂ[X]) :
    l6 q (aeval (pB q) p) = p := by
  have hX : l6 q (pB q) = Polynomial.X := laa _ _ _ _ _ _ _
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
      aeval_X, hX, aeval_C, AlgHom.commutes, Polynomial.algebraMap_eq]
lemma lgr (q : ℝ) (p : ℂ[X]) :
    l4 q (aeval (pBs q) p) = p := by
  have hX : l4 q (pBs q) = Polynomial.X := la9 _ _ _ _ _ _ _
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
      aeval_X, hX, aeval_C, AlgHom.commutes, Polynomial.algebraMap_eq]
lemma li9 {q : ℝ} {H : AddSubgroup (K0 (Podles q))}
    (hf1 : ln (l0 (Podles q) 1) ∈ H)
    (hbp : ln (laz q) ∈ H) (hbn : ln (lc9 q) ∈ H)
    (hq0 : 0 < q) :
    (∀ {N : Type} [AddCommGroup N] [Module (Podles q)ᵐᵒᵖ N]
        (φ : Mplus q →ₗ[(Podles q)ᵐᵒᵖ] N), Function.Surjective φ → lao H N) ∧
    (∀ {N : Type} [AddCommGroup N] [Module (Podles q)ᵐᵒᵖ N]
        (φ : Mminus q →ₗ[(Podles q)ᵐᵒᵖ] N), Function.Surjective φ → lao H N) := by
  have hplus : ∀ {N : Type} [AddCommGroup N] [Module (Podles q)ᵐᵒᵖ N]
      (φ : Mplus q →ₗ[(Podles q)ᵐᵒᵖ] N), Function.Surjective φ → lao H N := by
    intro N _ _ φ hφ
    let J : Ideal ℂ[X] :=
      { carrier := { f | φ ⟨f⟩ = 0 }
        add_mem' := fun {a b} ha hb => by
          show φ (⟨a⟩ + ⟨b⟩) = 0; rw [map_add, ha, hb, add_zero]
        zero_mem' := map_zero φ
        smul_mem' := fun g {f} hf => by
          have hmul : (⟨g * f⟩ : Mplus q) = op (aeval (pB q) g) • (⟨f⟩ : Mplus q) := lc8 (by
              show g * f = f * l6 q (aeval (pB q) g)
              rw [lhh, mul_comm])
          change φ ⟨g * f⟩ = 0
          rw [hmul, φ.map_smul, hf, smul_zero] }
    obtain ⟨g, hgJ⟩ := (IsPrincipalIdealRing.principal J).principal
    by_cases hg0 : g = 0
    · have hinj : Function.Injective φ := fun a b hab => lc8 <| sub_eq_zero.mp <| by
        have hm : a.val - b.val ∈ J := by
          show φ (a - b) = 0; rw [map_sub, hab, sub_self]
        rw [hgJ, hg0, Submodule.span_singleton_eq_bot.mpr rfl] at hm
        exact hm
      exact lds (LinearEquiv.ofBijective φ ⟨hinj, hφ⟩)
        (lcm H (lc9 q) (l0 (Podles q) 1) hbn hf1 (llq hq0))
    · let τ : Mplus q →ₗ[(Podles q)ᵐᵒᵖ] Mplus q :=
        { toFun := fun x => ⟨g * x.val⟩
          map_add' := fun a b => lc8 (mul_add g a.val b.val)
          map_smul' := fun r a => lc8 (by
            show g * (a.val * l6 q r.unop) = g * a.val * l6 q r.unop
            exact (mul_assoc g a.val _).symm) }
      have hτ_inj : Function.Injective τ := fun a b hab =>
        lc8 (mul_left_cancel₀ hg0 (congrArg Mplus.val hab))
      have hker : LinearMap.range τ = LinearMap.ker φ := by
        ext x
        constructor
        · rintro ⟨y, hy⟩
          have hx : x.val ∈ J := by
            rw [hgJ, Ideal.mem_span_singleton]
            exact ⟨y.val, (congrArg Mplus.val hy).symm⟩
          exact hx
        · intro hx
          have hx' : x.val ∈ J := hx
          rw [hgJ, Ideal.mem_span_singleton] at hx'
          rcases hx' with ⟨f, hf⟩
          exact ⟨⟨f⟩, lc8 hf.symm⟩
      let eQ : (Mplus q ⧸ LinearMap.range τ) ≃ₗ[(Podles q)ᵐᵒᵖ] N := LinearEquiv.ofBijective
          (Submodule.liftQ (LinearMap.range τ) φ hker.le)
          ⟨fun a b hab => by
            obtain ⟨xa, rfl⟩ := Submodule.mkQ_surjective _ a
            obtain ⟨xb, rfl⟩ := Submodule.mkQ_surjective _ b
            apply sub_eq_zero.mp
            rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hker,
              LinearMap.mem_ker, map_sub]
            exact sub_eq_zero.mpr hab,
           fun n => by obtain ⟨x, rfl⟩ := hφ n; exact ⟨Submodule.mkQ _ x, rfl⟩⟩
      exact lds eQ (lgq
        (lc9 q) (l0 (Podles q) 1) hbn hf1 (llq hq0) τ hτ_inj)
  have hminus : ∀ {N : Type} [AddCommGroup N] [Module (Podles q)ᵐᵒᵖ N]
      (φ : Mminus q →ₗ[(Podles q)ᵐᵒᵖ] N), Function.Surjective φ → lao H N := by
    intro N _ _ φ hφ
    let J : Ideal ℂ[X] :=
      { carrier := { f | φ ⟨f⟩ = 0 }
        add_mem' := fun {a b} ha hb => by
          show φ (⟨a⟩ + ⟨b⟩) = 0; rw [map_add, ha, hb, add_zero]
        zero_mem' := map_zero φ
        smul_mem' := fun g {f} hf => by
          have hmul : (⟨g * f⟩ : Mminus q) = op (aeval (pBs q) g) • (⟨f⟩ : Mminus q) := lbj (by
              show g * f = f * l4 q (aeval (pBs q) g)
              rw [lgr, mul_comm])
          change φ ⟨g * f⟩ = 0
          rw [hmul, φ.map_smul, hf, smul_zero] }
    obtain ⟨g, hgJ⟩ := (IsPrincipalIdealRing.principal J).principal
    by_cases hg0 : g = 0
    · have hinj : Function.Injective φ := fun a b hab => lbj <| sub_eq_zero.mp <| by
        have hm : a.val - b.val ∈ J := by
          show φ (a - b) = 0; rw [map_sub, hab, sub_self]
        rw [hgJ, hg0, Submodule.span_singleton_eq_bot.mpr rfl] at hm
        exact hm
      exact lds (LinearEquiv.ofBijective φ ⟨hinj, hφ⟩)
        (lcm H (laz q) (l0 (Podles q) 1) hbp hf1 (llb hq0))
    · let τ : Mminus q →ₗ[(Podles q)ᵐᵒᵖ] Mminus q :=
        { toFun := fun x => ⟨g * x.val⟩
          map_add' := fun a b => lbj (mul_add g a.val b.val)
          map_smul' := fun r a => lbj (by
            show g * (a.val * l4 q r.unop) = g * a.val * l4 q r.unop
            exact (mul_assoc g a.val _).symm) }
      have hτ_inj : Function.Injective τ := fun a b hab =>
        lbj (mul_left_cancel₀ hg0 (congrArg Mminus.val hab))
      have hker : LinearMap.range τ = LinearMap.ker φ := by
        ext x
        constructor
        · rintro ⟨y, hy⟩
          have hx : x.val ∈ J := by
            rw [hgJ, Ideal.mem_span_singleton]
            exact ⟨y.val, (congrArg Mminus.val hy).symm⟩
          exact hx
        · intro hx
          have hx' : x.val ∈ J := hx
          rw [hgJ, Ideal.mem_span_singleton] at hx'
          rcases hx' with ⟨f, hf⟩
          exact ⟨⟨f⟩, lbj hf.symm⟩
      let eQ : (Mminus q ⧸ LinearMap.range τ) ≃ₗ[(Podles q)ᵐᵒᵖ] N := LinearEquiv.ofBijective
          (Submodule.liftQ (LinearMap.range τ) φ hker.le)
          ⟨fun a b hab => by
            obtain ⟨xa, rfl⟩ := Submodule.mkQ_surjective _ a
            obtain ⟨xb, rfl⟩ := Submodule.mkQ_surjective _ b
            apply sub_eq_zero.mp
            rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hker,
              LinearMap.mem_ker, map_sub]
            exact sub_eq_zero.mpr hab,
           fun n => by obtain ⟨x, rfl⟩ := hφ n; exact ⟨Submodule.mkQ _ x, rfl⟩⟩
      exact lds eQ (lgq
        (laz q) (l0 (Podles q) 1) hbp hf1 (llb hq0) τ hτ_inj)
  exact ⟨hplus, hminus⟩
lemma ljp {q : ℝ} (hq0 : 0 < q)
    {H : AddSubgroup (K0 (Podles q))}
    (hf1 : ln (l0 (Podles q) 1) ∈ H)
    (hbp : ln (laz q) ∈ H) (hbn : ln (lc9 q) ∈ H)
    {M : Type} [AddCommGroup M] [Module (Podles q)ᵐᵒᵖ M] (u : M)
    (hu : op (pA q) • u = 0)
    (hgen : Submodule.span (Podles q)ᵐᵒᵖ {u} = ⊤) :
    lao H M := by
  let D := Podles q
  obtain ⟨hplus, hminus⟩ := li9 hf1 hbp hbn hq0
  have hpolyLift : ∀ {N : Type} [AddCommGroup N] [Module Dᵐᵒᵖ N] (w : N)
      (hA : op (pA q) • w = 0)
      (hkill : (op (pBs q) • w = 0) ∨ (op (pB q) • w = 0)),
      (op (pBs q) • w = 0 → ∀ d : D, op d • w = op (aeval (pB q) (l6 q d)) • w) ∧
      (op (pB q) • w = 0 → ∀ d : D, op d • w = op (aeval (pBs q) (l4 q d)) • w) := by
    intro N _ _ w hA _
    have hkill_alg : ∀ (π : D →ₐ[ℂ] ℂ[X]) (gen : D),
        (∀ x : D, op x • w = op (aeval gen (π x)) • w) ↔
          (∀ x : D, op x • w = op (aeval gen (π x)) • w) :=
      fun _ _ => Iff.rfl
    clear hkill_alg
    classical
    have mkEq : ∀ (g : D) (hB' : g = pB q ∧ op (pBs q) • w = 0 ∨
        g = pBs q ∧ op (pB q) • w = 0) (d : D),
        op d • w = op (aeval g
            (if g = pB q then l6 q d else l4 q d)) • w := by
      intro g hB'
      have hcomm : ∀ (d : D), d ∈ ({ x : D | ∀ y : D,
          (op y • w = 0 → False) → True } : Set D) := fun _ _ _ => trivial
      clear hcomm
      have hof : ∀ f : ℂ[X], op (lc q f) • w = op (algebraMap ℂ D (eval 0 f)) • w :=
        la3 w 0 (by simpa using hA)
      have hsingle : ∀ (k : ℤ) (f : ℂ[X]), op (lah q (single k f)) • w = op (aeval g
              (if g = pB q then l6 q (lah q (single k f))
               else l4 q (lah q (single k f)))) • w := fun k f => by
        rcases hB' with ⟨rfl, hBs0⟩ | ⟨rfl, hB0⟩
        · rw [if_pos rfl, lv, op_mul, mul_smul]
          have hpf : l6 q (lc q f) = Polynomial.C (eval 0 f) := by
            have hpA : l6 q (pA q) = 0 := lai _ _ _ _ _ _ _
            induction f using Polynomial.induction_on' with
            | add a b ha hb => simp [ha, hb]
            | monomial n c =>
              rcases n with _ | n
              · simp [lc, Polynomial.algebraMap_eq]
              · rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [lc, hpA, pow_succ]
          have hpB : l6 q (pB q) = Polynomial.X := laa _ _ _ _ _ _ _
          have hpBs : l6 q (pBs q) = 0 := la9 _ _ _ _ _ _ _
          rw [map_mul, hpf]
          rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
          · rw [lx, map_pow, hpB, map_mul, map_pow, aeval_X, aeval_C]
            have hwA : ∀ m : ℕ, op (pA q) • (op (pB q ^ m) • w) = 0 := by
              intro m; induction m with
              | zero => simpa using hA
              | succ m ih =>
                have hpBA : pB q * pA q = (xi q)⁻¹ • (pA q * pB q) := by
                  rw [led, smul_smul, inv_mul_cancel₀ (la5 hq0), one_smul]
                rw [pow_succ, op_mul, mul_smul, ← mul_smul, ← op_mul,
                  hpBA, Algebra.smul_def, Algebra.commutes, op_mul, mul_smul,
                  op_mul, mul_smul, ih, smul_zero, smul_zero]
            rw [op_mul, mul_smul, la3 _ 0 (by simpa using hwA m) f]
          · rcases m with _ | m
            · simp only [Int.ofNat_zero, neg_zero, lc7, map_one, one_mul,
                op_one, one_smul, hof, aeval_C]
            · rw [lh, map_pow, hpBs, zero_pow (Nat.succ_ne_zero m), zero_mul,
                map_zero, op_zero, zero_smul, pow_succ', op_mul,
                mul_smul, hBs0, smul_zero, smul_zero]
        · have hne : pBs q ≠ pB q := fun h => by
            have h1 := congrArg (l6 q) h
            have : (0 : ℂ[X]) = Polynomial.X := (la9 _ _ _ _ _ _ _).symm.trans (h1.trans
                (laa _ _ _ _ _ _ _))
            exact Polynomial.X_ne_zero this.symm
          rw [if_neg hne, lv, op_mul, mul_smul]
          have hpf : l4 q (lc q f) = Polynomial.C (eval 0 f) := by
            have hpA : l4 q (pA q) = 0 := lai _ _ _ _ _ _ _
            induction f using Polynomial.induction_on' with
            | add a b ha hb => simp [ha, hb]
            | monomial n c =>
              rcases n with _ | n
              · simp [lc, Polynomial.algebraMap_eq]
              · rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [lc, hpA, pow_succ]
          have hpB : l4 q (pB q) = 0 := laa _ _ _ _ _ _ _
          have hpBs : l4 q (pBs q) = Polynomial.X := la9 _ _ _ _ _ _ _
          rw [map_mul, hpf]
          rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
          · rcases m with _ | m
            · simp only [Int.ofNat_zero, lc7, map_one, one_mul, op_one, one_smul, hof, aeval_C]
            · rw [lx, map_pow, hpB, zero_pow (Nat.succ_ne_zero m), zero_mul,
                map_zero, op_zero, zero_smul, pow_succ', op_mul,
                mul_smul, hB0, smul_zero, smul_zero]
          · have hwA : ∀ m : ℕ, op (pA q) • (op (pBs q ^ m) • w) = 0 := by
              intro m; induction m with
              | zero => simpa using hA
              | succ m ih =>
                rw [pow_succ, op_mul, mul_smul, ← mul_smul, ← op_mul,
                  lfd, Algebra.smul_def, Algebra.commutes, op_mul, mul_smul,
                  op_mul, mul_smul, ih, smul_zero, smul_zero]
            rw [lh, map_pow, hpBs, map_mul, map_pow, aeval_X, aeval_C, op_mul, mul_smul,
              la3 _ 0 (by simpa using hwA m) f]
      intro d
      conv_lhs => rw [← lax hq0 d]
      conv_rhs => rw [← lax hq0 d]
      induction (ly hq0 d) using Finsupp.induction with
      | zero => simp
      | single_add k f r _ _ ih =>
        by_cases hgb : g = pB q
        · simp only [if_pos hgb] at hsingle ih ⊢
          rw [map_add, op_add, add_smul, hsingle, ih, map_add, map_add, op_add, add_smul]
        · simp only [if_neg hgb] at hsingle ih ⊢
          rw [map_add, op_add, add_smul, hsingle, ih, map_add, map_add, op_add, add_smul]
    refine ⟨fun hBs d => ?_, fun hB d => ?_⟩
    · simpa using mkEq (pB q) (Or.inl ⟨rfl, hBs⟩) d
    · have hne : pBs q ≠ pB q := fun h => by
        have h1 := congrArg (l6 q) h
        have : (0 : ℂ[X]) = Polynomial.X :=
          (la9 _ _ _ _ _ _ _).symm.trans (h1.trans (laa _ _ _ _ _ _ _))
        exact Polynomial.X_ne_zero this.symm
      simpa [hne] using mkEq (pBs q) (Or.inr ⟨rfl, hB⟩) d
  let u₁ : M := op (pB q) • u
  let N : Submodule Dᵐᵒᵖ M := Submodule.span Dᵐᵒᵖ {u₁}
  have hu₁A : op (pA q) • u₁ = 0 := by
    show op (pA q) • (op (pB q) • u) = 0
    have hpBA : pB q * pA q = (xi q)⁻¹ • (pA q * pB q) := by
      rw [led, smul_smul, inv_mul_cancel₀ (la5 hq0), one_smul]
    rw [← mul_smul, ← op_mul, hpBA, Algebra.smul_def, Algebra.commutes,
      op_mul, mul_smul, op_mul, mul_smul, hu, smul_zero, smul_zero]
  have hu₁Bs : op (pBs q) • u₁ = 0 := by
    show op (pBs q) • (op (pB q) • u) = 0
    rw [← mul_smul, ← op_mul, lep, sq, op_sub, sub_smul, hu,
      op_mul, mul_smul, hu, smul_zero, sub_zero]
  have hN_in : lao H ↥N := by
    let w : ↥N := ⟨u₁, Submodule.subset_span rfl⟩
    have hwA : op (pA q) • w = 0 := Subtype.ext hu₁A
    have hwBs : op (pBs q) • w = 0 := Subtype.ext hu₁Bs
    have hred := (hpolyLift w hwA (Or.inl hwBs)).1 hwBs
    let φ : Mplus q →ₗ[Dᵐᵒᵖ] ↥N :=
      { toFun := fun x => op (aeval (pB q) x.val) • w
        map_add' := fun a b => by
          show op (aeval (pB q) (a.val + b.val)) • w = _
          rw [map_add, op_add, add_smul]
        map_smul' := fun r a => by
          show op (aeval (pB q) (a.val * l6 q r.unop)) • w =
            op r.unop • (op (aeval (pB q) a.val) • w)
          rw [map_mul, op_mul, mul_smul]
          have hcomm : aeval (pB q) a.val * aeval (pB q) (l6 q r.unop)
              = aeval (pB q) (l6 q r.unop) * aeval (pB q) a.val := by
            rw [← map_mul, mul_comm, map_mul]
          rw [← mul_smul, ← op_mul, hcomm, ← mul_smul, ← op_mul,
            hred (aeval (pB q) a.val * r.unop), map_mul, lhh q a.val, map_mul, hcomm] }
    have hφ_surj : Function.Surjective φ := fun z => by
      have hz := z.2
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨r, hr⟩
      refine ⟨⟨l6 q r.unop⟩, ?_⟩
      have h1 : op r.unop • w = z := Subtype.ext hr
      simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, ← h1] using (hred r.unop).symm
    exact hplus φ hφ_surj
  have hQ_in : lao H (M ⧸ N) := by
    let w : M ⧸ N := N.mkQ u
    have hwA : op (pA q) • w = 0 := by
      rw [← LinearMap.map_smul, hu, map_zero]
    have hwB : op (pB q) • w = 0 := by
      rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span rfl
    have hred := (hpolyLift w hwA (Or.inr hwB)).2 hwB
    let φ : Mminus q →ₗ[Dᵐᵒᵖ] (M ⧸ N) :=
      { toFun := fun x => op (aeval (pBs q) x.val) • w
        map_add' := fun a b => by
          show op (aeval (pBs q) (a.val + b.val)) • w = _
          rw [map_add, op_add, add_smul]
        map_smul' := fun r a => by
          dsimp only [RingHom.id_apply]
          show op (aeval (pBs q) (a.val * l4 q r.unop)) • w =
            op r.unop • (op (aeval (pBs q) a.val) • w)
          symm
          rw [← mul_smul, ← op_mul, hred (aeval (pBs q) a.val * r.unop), map_mul, lgr q a.val] }
    have hφ_surj : Function.Surjective φ := fun z => by
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective N z
      have hm : m ∈ Submodule.span Dᵐᵒᵖ {u} := hgen.symm ▸ Submodule.mem_top
      rw [Submodule.mem_span_singleton] at hm
      rcases hm with ⟨r, rfl⟩
      refine ⟨⟨l4 q r.unop⟩, ?_⟩
      change _ = op r.unop • w
      exact (hred r.unop).symm
    exact hminus φ hφ_surj
  exact lde N hN_in hQ_in
def lbk (q : ℝ) : AddSubgroup (K0 (Podles q)) :=
  AddSubgroup.closure {ln (l0 (Podles q) 1), ln (laz q)}
lemma lcq (q : ℝ) :
    ∀ n : ℕ, ln (l0 (Podles q) n) ∈ lbk q
  | 0 => by
    have heq : l0 (Podles q) 0 = lcs (Podles q) := lbv rfl fun i => i.elim0
    rw [heq, lex]; exact (lbk q).zero_mem
  | n + 1 => by
    have hmvn : IdemMvN (l0 (Podles q) (n + 1))
        (l5 (l0 (Podles q) n) (l0 (Podles q) 1)) :=
      lc3 (Equiv.refl (Fin (n + 1))) <| Matrix.ext fun (i j : Fin (n + 1)) => by
        show (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (Podles q)) i j =
          fromBlocks (1 : Matrix (Fin n) (Fin n) (Podles q)) 0 0
            (1 : Matrix (Fin 1) (Fin 1) (Podles q))
            (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
        by_cases hij : i = j
        · subst hij
          rw [Matrix.one_apply_eq]
          cases finSumFinEquiv.symm i <;> simp
        · rw [one_apply_ne hij]
          have hne : finSumFinEquiv.symm i ≠ finSumFinEquiv.symm j := fun h =>
            hij (finSumFinEquiv.symm.injective h)
          rcases hi : finSumFinEquiv.symm i with i1 | i2 <;>
            rcases hj : finSumFinEquiv.symm j with j1 | j2
          · have : i1 ≠ j1 := fun h => hne (by rw [hi, hj, h])
            simp [one_apply_ne this]
          · rfl
          · rfl
          · have : i2 ≠ j2 := fun h => hne (by rw [hi, hj, h])
            simp [one_apply_ne this]
    rw [lab hmvn, lbw]
    exact (lbk q).add_mem (lcq q n)
      (AddSubgroup.subset_closure (by simp))
lemma lfk (q : ℝ) : ln (laz q) ∈ lbk q := AddSubgroup.subset_closure (by simp)
lemma lia (q : ℝ) : ln (lc9 q) ∈ lbk q := by
  have h := lab (lfj q)
  rw [lbw] at h
  have heq : ln (lc9 q) = ln (l0 (Podles q) 2) - ln (laz q) := eq_sub_of_add_eq' h
  rw [heq]
  exact (lbk q).sub_mem (lcq q 2) (lfk q)
lemma lip {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ (deg : ℕ) {M : Type} [AddCommGroup M] [Module (Podles q)ᵐᵒᵖ M]
      (u : M) (s : ℂ[X]),
      s ≠ 0 → s.natDegree ≤ deg →
      op (lc q s) • u = 0 →
      Submodule.span (Podles q)ᵐᵒᵖ {u} = ⊤ →
      lao (lbk q) M := by
  have : Fact (0 < q) := ⟨hq0⟩
  let D := Podles q
  let H := lbk q
  have hf1 : ln (l0 D 1) ∈ H := lcq q 1
  have hbp : ln (laz q) ∈ H := lfk q
  have hbn : ln (lc9 q) ∈ H := lia q
  have hWge : lao H (Wge0 q) := lcm H (l0 D 1) (laz q) hf1 hbp (llz hq0)
  have hWlt : lao H (Wlt0 q) := lcm H (l0 D 1) (lc9 q) hf1 hbn (lm0 (q := q))
  have hlinear : ∀ (lam : ℂ) {M : Type} [AddCommGroup M] [Module Dᵐᵒᵖ M] (u : M),
      op (pA q - algebraMap ℂ D lam) • u = 0 →
      Submodule.span Dᵐᵒᵖ {u} = ⊤ →
      lao H M := by
    intro lam M _ _ u hu hgen
    by_cases hlam0 : lam = 0
    · subst hlam0
      exact ljp hq0 hf1 hbp hbn u (by simpa using hu) hgen
    · by_cases hxi : ∃ n : ℤ, lam = xi q ^ n
      · rcases hxi with ⟨n, rfl⟩
        exact lio hq1 hWge hWlt n u hu hgen
      · exact lim hq0 hq1 hf1 hlam0 (fun n h => hxi ⟨n, h⟩) u hu hgen
  intro deg
  induction deg with
  | zero =>
    intro M _ _ u s hs0 hdeg hsu hgen
    have hsc := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    let c := s.coeff 0
    have hc0 : c ≠ 0 := fun h => hs0 (by rw [hsc]; change Polynomial.C c = 0; simp [h])
    have hu0 : u = 0 := by
      have h1 : op (algebraMap ℂ D c) • u = 0 := by
        rw [hsc] at hsu; simpa [lc] using hsu
      have h2 := congrArg (op (algebraMap ℂ D c⁻¹) • ·) h1
      simpa [← mul_smul, ← op_mul, ← map_mul, mul_inv_cancel₀ hc0] using h2
    have : Subsingleton M := ⟨fun a b => by
      have hz : ∀ m : M, m = 0 := fun m => by
        have hm : m ∈ Submodule.span Dᵐᵒᵖ {u} := hgen.symm ▸ Submodule.mem_top
        rw [Submodule.mem_span_singleton] at hm
        rcases hm with ⟨r, rfl⟩; rw [hu0, smul_zero]
      rw [hz a, hz b]⟩
    exact ldr H M
  | succ deg ih =>
    intro M _ _ u s hs0 hdeg hsu hgen
    by_cases hle : s.natDegree ≤ deg
    · exact ih u s hs0 hle hsu hgen
    · have hpos : s.natDegree ≠ 0 := by omega
      obtain ⟨lam, hroot⟩ := IsAlgClosed.exists_root s (by
        rw [degree_eq_natDegree hs0]; exact_mod_cast hpos)
      obtain ⟨s₁, hs₁_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
      have hs₁0 : s₁ ≠ 0 := fun h => hs0 (by rw [hs₁_eq, h, mul_zero])
      have hs₁_deg : s₁.natDegree ≤ deg := by
        have h1 := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero lam) hs₁0
        rw [← hs₁_eq, Polynomial.natDegree_X_sub_C] at h1
        omega
      let a := pA q - algebraMap ℂ D lam
      let u' := op a • u
      let N : Submodule Dᵐᵒᵖ M := Submodule.span Dᵐᵒᵖ {u'}
      have hu'_kill : op (lc q s₁) • u' = 0 := by
        show op (lc q s₁) • (op a • u) = 0
        rw [← mul_smul, ← op_mul]
        have haf : a * lc q s₁ = lc q s := by
          rw [hs₁_eq, map_mul]; congr 1; simp [a, D, lc]
        rw [haf, hsu]
      let wN : ↥N := ⟨u', Submodule.subset_span rfl⟩
      have hN : lao H ↥N := ih wN s₁ hs₁0 hs₁_deg (Subtype.ext hu'_kill) (top_unique fun z _ => by
          have hz := z.2
          rw [Submodule.mem_span_singleton] at hz
          rcases hz with ⟨r, hr⟩
          exact Submodule.mem_span_singleton.mpr ⟨r, Subtype.ext hr⟩)
      let wQ : M ⧸ N := N.mkQ u
      have hQ : lao H (M ⧸ N) := hlinear lam wQ
          (by
            rw [← LinearMap.map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact Submodule.subset_span rfl)
          (top_unique fun z _ => by
            obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective N z
            have hm : m ∈ Submodule.span Dᵐᵒᵖ {u} := hgen.symm ▸ Submodule.mem_top
            rw [Submodule.mem_span_singleton] at hm
            rcases hm with ⟨r, rfl⟩
            exact Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)
      exact lde N hN hQ
lemma lg0 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ (n : ℕ) {M : Type} [AddCommGroup M] [Module (Podles q)ᵐᵒᵖ M]
      (u : Fin n → M) (s : Fin n → ℂ[X]),
      (∀ k, s k ≠ 0) →
      (∀ k, op (lc q (s k)) • u k = 0) →
      Submodule.span (Podles q)ᵐᵒᵖ (Set.range u) = ⊤ →
      lao (lbk q) M
  | 0, M, _, _, u, _, _, _, hspan =>
    have : Subsingleton M := ⟨fun a b => by
      have h0 : ∀ x : M, x = 0 := fun x => by
        have hx : x ∈ Submodule.span (Podles q)ᵐᵒᵖ (Set.range u) := hspan.symm ▸ Submodule.mem_top
        have hemp : Set.range u = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => i.elim0
        rw [hemp, Submodule.span_empty] at hx; exact hx
      rw [h0 a, h0 b]⟩
    ldr _ M
  | n + 1, M, _, _, u, s, hs0, hkill, hspan => by
    let N : Submodule (Podles q)ᵐᵒᵖ M := Submodule.span (Podles q)ᵐᵒᵖ {u 0}
    let u0 : ↥N := ⟨u 0, Submodule.subset_span rfl⟩
    have hN : lao (lbk q) ↥N := lip hq0 hq1 (s 0).natDegree u0 (s 0) (hs0 0) le_rfl
        (Subtype.ext (hkill 0))
        (top_unique fun z _ => by
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp z.2
          exact Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext hc⟩)
    let u' : Fin n → M ⧸ N := fun j => N.mkQ (u j.succ)
    let s' : Fin n → ℂ[X] := fun j => s j.succ
    have hQ : lao (lbk q) (M ⧸ N) := lg0 hq0 hq1 n u' s' (fun j => hs0 j.succ)
        (fun j => by rw [← LinearMap.map_smul, hkill j.succ, map_zero])
        (top_unique fun z _ => by
          obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective N z
          have hm : m ∈ Submodule.span (Podles q)ᵐᵒᵖ (Set.range u) := hspan.symm ▸ Submodule.mem_top
          have hmap : N.mkQ m ∈ Submodule.map N.mkQ (Submodule.span (Podles q)ᵐᵒᵖ (Set.range u)) :=
            ⟨m, hm, rfl⟩
          rw [Submodule.map_span] at hmap
          refine (Submodule.span_le.mpr ?_) hmap
          rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
          refine k.cases ?_ (fun j => Submodule.subset_span ⟨j, rfl⟩)
          have h0 : N.mkQ (u 0) = 0 :=
            (Submodule.Quotient.mk_eq_zero N).mpr (Submodule.subset_span rfl)
          rw [h0]; exact Submodule.zero_mem _)
    exact lde N hN hQ
theorem podles_k0_generated {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (x : K0 (Podles q)) :
    x ∈ lbk q := by
  have : Fact (0 < q) := ⟨hq0⟩
  refine lg7 (lbk q) (fun p => ?_) x
  obtain ⟨r, M, iG, iM, hses, u, s, hs0, hkill, hspan⟩ := li1 q p
  exact @ljy (Podles q) _ (lbk q) M iG iM
    (l0 (Podles q) r) p (lcq q r) hses
    (@lg0 q hq0 hq1 p.n M iG iM u s hs0 hkill hspan)
end PodlesK0Gen
section EnvelopingCStar
abbrev H2 : Type := lp (fun _ : ℕ => ℂ) 2
abbrev BH : Type := H2 →L[ℂ] H2
lemma liq : (2 : ENNReal).toReal = 2 := by norm_num
def law (n : ℕ) : H2 := lp.single 2 n (1 : ℂ)
lemma lb2 (n k : ℕ) : (law n : ℕ → ℂ) k = if k = n then 1 else 0 := by
  simp [law, lp.single_apply, Pi.single_apply]
lemma lkt (n : ℕ) : ‖law n‖ = 1 := by
  simp [law, lp.norm_single]
lemma lcw (n : ℕ) (x : H2) : inner ℂ (law n) x = x n := by
  simp [law, lp.inner_single_left]
lemma lku (x : H2) (n : ℕ) : inner ℂ x (law n) = star (x n) := by
  simp [law, lp.inner_single_right]
lemma lmb (x : H2) (n : ℕ) : ‖x n‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num) x n
lemma lhi (x : H2) (s : Finset ℕ) : ∑ i ∈ s, ‖x i‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (2 : ℝ) := by
  have h := lp.sum_rpow_le_norm_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x s
  simpa only [liq] using h
lemma ll2 {f : ℕ → ℂ} {C : ℝ} (_hC : 0 ≤ C)
    (hf : ∀ s : Finset ℕ, ∑ i ∈ s, ‖f i‖ ^ (2 : ℝ) ≤ C ^ (2 : ℝ)) : Memℓp f 2 :=
  memℓp_gen' (C := C ^ (2 : ℝ)) fun s => by simpa only [liq] using hf s
lemma lm4 {x : H2} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ s : Finset ℕ, ∑ i ∈ s, ‖x i‖ ^ (2 : ℝ) ≤ C ^ (2 : ℝ)) : ‖x‖ ≤ C :=
  lp.norm_le_of_forall_sum_le (by rw [liq]; positivity) hC fun s => by
    simpa only [liq] using hf s
def lb (i j : ℕ) : BH := (innerSL ℂ (law j)).smulRight (law i)
lemma ldn (i j : ℕ) (x : H2) : lb i j x = x j • law i := by
  simp [lb, lcw]
lemma l3 (i j : ℕ) (x : H2) (k : ℕ) :
    (lb i j x : ℕ → ℂ) k = if k = i then x j else 0 := by
  simp [ldn, lb2]
lemma lir (i j k : ℕ) : lb i j (law k) = if k = j then law i else 0 := by
  rw [ldn, lb2]
  by_cases h : k = j
  · subst h; simp
  · simp [h, Ne.symm h]
lemma le8 (i j : ℕ) : star (lb i j) = lb j i := by
  refine ContinuousLinearMap.ext fun y => ext_inner_right ℂ fun x => ?_
  change inner ℂ ((ContinuousLinearMap.adjoint (lb i j)) y) x = inner ℂ (lb j i y) x
  rw [ContinuousLinearMap.adjoint_inner_left, ldn, ldn,
    inner_smul_right, inner_smul_left, lku, lcw, starRingEnd_apply, mul_comm]
lemma la8 (i j k l : ℕ) :
    lb i j * lb k l = if j = k then lb i l else 0 := by
  refine ContinuousLinearMap.ext fun x => ?_
  change lb i j (lb k l x) = _
  rw [ldn k l x, map_smul, lir]
  by_cases hjk : j = k
  · subst hjk; simp [ldn]
  · rw [if_neg hjk, if_neg (Ne.symm hjk), smul_zero]; rfl
def ljm (F : (ℕ → ℂ) → (ℕ → ℂ))
    (hadd : ∀ f g, F (f + g) = F f + F g)
    (hsmul : ∀ (c : ℂ) f, F (c • f) = c • F f)
    {C : ℝ} (hC : 0 ≤ C)
    (hbnd : ∀ (x : H2) (s : Finset ℕ), ∑ i ∈ s, ‖F x i‖ ^ (2 : ℝ) ≤ (C * ‖x‖) ^ (2 : ℝ)) :
    BH :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨F x, ll2 (mul_nonneg hC (norm_nonneg x)) (hbnd x)⟩
      map_add' := fun x y => Subtype.ext (hadd x y)
      map_smul' := fun c x => Subtype.ext (hsmul c x) }
    C
    (fun x => lm4 (mul_nonneg hC (norm_nonneg x)) (hbnd x))
lemma lhx (F : (ℕ → ℂ) → (ℕ → ℂ)) (hadd hsmul) {C : ℝ} (hC : 0 ≤ C) (hbnd) :
    ‖ljm F hadd hsmul hC hbnd‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _
lemma lb9 (r : ℝ) : r ^ (2 : ℝ) = r ^ 2 := Real.rpow_natCast r 2
def leh (d : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C) : BH := ljm (fun f n => d n * f n)
    (fun f g => funext fun n => mul_add (d n) (f n) (g n))
    (fun c f => funext fun n => mul_left_comm (d n) c (f n))
    hC
    (fun x s => by
      have h1 : ∑ i ∈ s, ‖d i * x i‖ ^ (2 : ℝ) ≤ C ^ 2 * ∑ i ∈ s, ‖x i‖ ^ (2 : ℝ) := by
        rw [mul_sum]
        refine sum_le_sum fun i _ => ?_
        rw [lb9 _, lb9 _, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2) (sq_nonneg _)
      refine h1.trans ?_
      rw [lb9 (C * ‖x‖), mul_pow, ← lb9 ‖x‖]
      exact mul_le_mul_of_nonneg_left (lhi x s) (sq_nonneg C))
lemma la0 (d : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C) (x : H2) (n : ℕ) :
    (leh d hC hd x : ℕ → ℂ) n = d n * x n := rfl
lemma ldz (d : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C) :
    ‖leh d hC hd‖ ≤ C :=
  lhx _ _ _ hC _
lemma ll1 (d : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C) :
    star (leh d hC hd) = leh (fun n => star (d n)) hC (fun n => by simpa using hd n) := by
  refine ContinuousLinearMap.ext fun y => lp.ext <| funext fun n => ?_
  rw [← lcw, show star (leh d hC hd) = ContinuousLinearMap.adjoint (leh d hC hd)
    from rfl, ContinuousLinearMap.adjoint_inner_right, la0,
    show leh d hC hd (law n) = d n • law n from lp.ext (funext fun k => by
      by_cases h : k = n <;> simp [la0, lb2, h]), inner_smul_left, lcw, starRingEnd_apply]
def lan (d : ℕ → ℂ) (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => d n * f n
def le0 (d : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C) : BH := ljm (lan d)
    (fun f g => funext fun k => by cases k with | zero => simp [lan] | succ n =>
      simp [lan, mul_add])
    (fun c f => funext fun k => by cases k with | zero => simp [lan] | succ n =>
      simp [lan, mul_left_comm])
    hC
    (fun x s => by
      let t : Finset ℕ := s.biUnion fun k => match k with | 0 => ∅ | n + 1 => {n}
      have h1 : ∑ k ∈ s, ‖lan d x k‖ ^ (2 : ℝ) ≤ C ^ 2 * ∑ n ∈ t, ‖x n‖ ^ (2 : ℝ) := by
        calc ∑ k ∈ s, ‖lan d x k‖ ^ (2 : ℝ)
            ≤ ∑ n ∈ t, (C ^ 2 * ‖x n‖ ^ (2 : ℝ)) := by
              have hsub : ∀ k ∈ s, ‖lan d x k‖ ^ (2 : ℝ) ≤
                  match k with | 0 => 0 | n + 1 => C ^ 2 * ‖x n‖ ^ (2 : ℝ) := by
                intro k _
                cases k with
                | zero => simp [lan]
                | succ n =>
                  change ‖d n * x n‖ ^ (2 : ℝ) ≤ C ^ 2 * ‖x n‖ ^ (2 : ℝ)
                  rw [lb9 _, lb9 _, norm_mul, mul_pow]
                  exact mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (norm_nonneg _) (hd n) 2) (sq_nonneg _)
              refine (sum_le_sum hsub).trans ?_
              rw [Finset.sum_biUnion]
              · refine sum_le_sum fun k _ => ?_
                cases k <;> simp
              · intro a _ b _ hab
                cases a <;> cases b <;> simp_all
          _ = C ^ 2 * ∑ n ∈ t, ‖x n‖ ^ (2 : ℝ) := (mul_sum _ _ _).symm
      refine h1.trans ?_
      rw [lb9 (C * ‖x‖), mul_pow, ← lb9 ‖x‖]
      exact mul_le_mul_of_nonneg_left (lhi x t) (sq_nonneg C))
lemma lag (d : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C) (x : H2) (k : ℕ) :
    (le0 d hC hd x : ℕ → ℂ) k = lan d x k := rfl
lemma lkv (d : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C) :
    ‖le0 d hC hd‖ ≤ C :=
  lhx _ _ _ hC _
def lhj (d : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C) : BH :=
  ljm (fun f n => d n * f (n + 1))
    (fun f g => funext fun n => mul_add (d n) (f (n + 1)) (g (n + 1)))
    (fun c f => funext fun n => mul_left_comm (d n) c (f (n + 1)))
    hC
    (fun x s => by
      let t : Finset ℕ := s.image (· + 1)
      have h1 : ∑ n ∈ s, ‖d n * x (n + 1)‖ ^ (2 : ℝ) ≤ C ^ 2 * ∑ k ∈ t, ‖x k‖ ^ (2 : ℝ) := by
        rw [Finset.sum_image fun a _ b _ h => Nat.succ.inj h, mul_sum]
        refine sum_le_sum fun n _ => ?_
        rw [lb9 _, lb9 _, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hd n) 2) (sq_nonneg _)
      refine h1.trans ?_
      rw [lb9 (C * ‖x‖), mul_pow, ← lb9 ‖x‖]
      exact mul_le_mul_of_nonneg_left (lhi x t) (sq_nonneg C))
lemma ld6 (d : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C) (x : H2) (n : ℕ) :
    (lhj d hC hd x : ℕ → ℂ) n = d n * x (n + 1) := rfl
lemma lfb (d : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C) :
    star (le0 d hC hd) = lhj (fun n => star (d n)) hC (fun n => by simpa using hd n) := by
  refine ContinuousLinearMap.ext fun y => lp.ext <| funext fun n => ?_
  have he : le0 d hC hd (law n) = d n • law (n + 1) := lp.ext <| funext fun k => by
    cases k with
    | zero => simp [lag, lan, lb2]
    | succ m =>
      simp only [lag, lan, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lb2]
      by_cases hmn : m = n <;> simp [hmn]
  rw [← lcw, show star (le0 d hC hd) =
    ContinuousLinearMap.adjoint (le0 d hC hd) from rfl,
    ContinuousLinearMap.adjoint_inner_right, he, inner_smul_left, lcw, ld6, starRingEnd_apply]
lemma li5 (d : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C) :
    star (lhj d hC hd) = le0 (fun n => star (d n)) hC (fun n => by simpa using hd n) := by
  have h := congrArg star (lfb (fun n => star (d n)) hC (fun n => by simpa using hd n))
  rw [star_star] at h
  convert h.symm using 1
  ext x n; simp
lemma lhk (d : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C)
    (h0 : Tendsto d atTop (nhds 0)) :
    Tendsto (fun N => ∑ n ∈ range N, d n • lb n n)
      atTop (nhds (leh d hC hd)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at h0
  obtain ⟨N₀, hN₀⟩ := h0 (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_eq_norm]
  let d' : ℕ → ℂ := fun n => if n < N then 0 else d n
  have hd' : ∀ n, ‖d' n‖ ≤ ε / 2 := fun n => by
    by_cases hn : n < N
    · simp [d', hn, le_of_lt (half_pos hε)]
    · simp only [d', if_neg hn]
      exact le_of_lt (by simpa using hN₀ n (by omega))
  have heq : (∑ n ∈ range N, d n • lb n n) - leh d hC hd =
      -leh d' (le_of_lt (half_pos hε)) hd' := by
    refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun k => ?_
    have hsum : ∀ L, ((∑ n ∈ range L, d n • lb n n) x : ℕ → ℂ) k =
        if k < L then d k * x k else 0 := fun L => by
      induction L with
      | zero => simp
      | succ M ih =>
        rw [sum_range_succ, add_apply, lp.coeFn_add, Pi.add_apply, ih,
          smul_apply, lp.coeFn_smul, Pi.smul_apply, l3, smul_eq_mul]
        by_cases hkM : k = M
        · subst hkM; simp
        · by_cases hk : k < M
          · simp [hkM, hk, show k < M + 1 by omega]
          · simp [hkM, hk, show ¬ k < M + 1 by omega]
    simp only [sub_apply, neg_apply, lp.coeFn_sub,
      lp.coeFn_neg, Pi.sub_apply, Pi.neg_apply, hsum N, la0, d']
    by_cases hk : k < N <;> simp [hk]
  rw [heq, norm_neg]
  exact lt_of_le_of_lt (ldz d' _ hd') (half_lt_self hε)
lemma lgs (d : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n, ‖d n‖ ≤ C)
    (h0 : Tendsto d atTop (nhds 0)) :
    Tendsto (fun N => ∑ n ∈ range N, d n • lb (n + 1) n)
      atTop (nhds (le0 d hC hd)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at h0
  obtain ⟨N₀, hN₀⟩ := h0 (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_eq_norm]
  let d' : ℕ → ℂ := fun n => if n < N then 0 else d n
  have hd' : ∀ n, ‖d' n‖ ≤ ε / 2 := fun n => by
    by_cases hn : n < N
    · simp [d', hn, le_of_lt (half_pos hε)]
    · simp only [d', if_neg hn]
      exact le_of_lt (by simpa using hN₀ n (by omega))
  have heq : (∑ n ∈ range N, d n • lb (n + 1) n) - le0 d hC hd =
      -le0 d' (le_of_lt (half_pos hε)) hd' := by
    refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun k => ?_
    have hsum : ∀ L, ((∑ n ∈ range L, d n • lb (n + 1) n) x : ℕ → ℂ) k =
        match k with | 0 => 0 | m + 1 => if m < L then d m * x m else 0 := fun L => by
      induction L with
      | zero => cases k <;> simp
      | succ M ih =>
        rw [sum_range_succ, add_apply, lp.coeFn_add, Pi.add_apply, ih,
          smul_apply, lp.coeFn_smul, Pi.smul_apply, l3, smul_eq_mul]
        cases k with
        | zero => simp
        | succ m =>
          by_cases hmM : m = M
          · subst hmM; simp
          · have hne : m + 1 ≠ M + 1 := by omega
            dsimp only
            rw [if_neg hne, mul_zero, add_zero]
            by_cases hm : m < M
            · rw [if_pos hm, if_pos (by omega)]
            · rw [if_neg hm, if_neg (by omega)]
    simp only [sub_apply, neg_apply, lp.coeFn_sub,
      lp.coeFn_neg, Pi.sub_apply, Pi.neg_apply, hsum N, lag, d']
    cases k with
    | zero => simp [lan]
    | succ m => by_cases hm : m < N <;> simp [lan, hm]
  rw [heq, norm_neg]
  exact lt_of_le_of_lt (lkv d' _ hd') (half_lt_self hε)
def la (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : BH := ∑ i : Fin N, ∑ j : Fin N, M i j • lb i.1 j.1
lemma laf (N : ℕ) : la N 0 = 0 := by simp [la]
lemma lbn (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    la N (A + B) = la N A + la N B := by
  simp [la, add_smul, sum_add_distrib]
lemma lcn (N : ℕ) (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    la N (c • A) = c • la N A := by
  simp [la, smul_sum, smul_smul]
lemma lba (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    la N (A - B) = la N A - la N B := by
  simp [la, sub_smul, sum_sub_distrib]
lemma lib (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    star (la N A) = la N A.conjTranspose := by
  simp only [la, star_sum, star_smul, le8, conjTranspose_apply]
  exact sum_comm
lemma lf7 {E : Type} [Ring E] [Algebra ℂ E] (F : ℕ → ℕ → E)
    (hF : ∀ i j k l, F i j * F k l = if j = k then F i l else 0)
    (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    (∑ i : Fin N, ∑ l : Fin N, (A * B) i l • F i.1 l.1) =
      (∑ i : Fin N, ∑ j : Fin N, A i j • F i.1 j.1) *
        (∑ k : Fin N, ∑ l : Fin N, B k l • F k.1 l.1) := by
  have hr : ∀ k l : Fin N, (∑ i : Fin N, ∑ j : Fin N, A i j • F i.1 j.1) * (B k l • F k.1 l.1) =
        ∑ i : Fin N, (A i k * B k l) • F i.1 l.1 := fun k l => by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    rw [sum_eq_single k
      (fun j _ hjk => by
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hF, if_neg (Fin.val_ne_of_ne hjk),
          smul_zero, smul_zero])
      (fun h => (h (mem_univ k)).elim)]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hF, if_pos rfl]
    simp [smul_smul, mul_comm]
  have h1 : (∑ i : Fin N, ∑ l : Fin N, (A * B) i l • F i.1 l.1) =
      ∑ i : Fin N, ∑ k : Fin N, ∑ l : Fin N, (A i k * B k l) • F i.1 l.1 :=
    sum_congr rfl fun i _ => by
      simp only [mul_apply, sum_smul]
      exact sum_comm (s := univ) (t := univ)
  have h2 : (∑ k : Fin N, ∑ i : Fin N, ∑ l : Fin N, (A i k * B k l) • F i.1 l.1) =
      ∑ k : Fin N, ∑ l : Fin N, ∑ i : Fin N, (A i k * B k l) • F i.1 l.1 :=
    sum_congr rfl fun k _ => sum_comm
  have h3 : (∑ i : Fin N, ∑ j : Fin N, A i j • F i.1 j.1) *
      (∑ k : Fin N, ∑ l : Fin N, B k l • F k.1 l.1) =
      ∑ k : Fin N, ∑ l : Fin N, ∑ i : Fin N, (A i k * B k l) • F i.1 l.1 := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by
      rw [mul_sum]; exact sum_congr rfl fun l _ => hr k l
  rw [h1, sum_comm, h2, h3]
lemma laj (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    la N (A * B) = la N A * la N B :=
  lf7 lb la8 N A B
lemma lg1 (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    (la N A (law j.1) : ℕ → ℂ) i.1 = A i j := by
  have happ : ∀ (x : H2) (k : ℕ), (la N A x : ℕ → ℂ) k =
        ∑ a : Fin N, ∑ b : Fin N, A a b * (lb a.1 b.1 x : ℕ → ℂ) k := fun x k => by
    let ev : BH →+ ℂ :=
      { toFun := fun T => (T x : ℕ → ℂ) k
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have h1 := map_sum ev (fun a : Fin N => ∑ b : Fin N, A a b • lb a.1 b.1) univ
    have h2 : (∑ a : Fin N, ev (∑ b : Fin N, A a b • lb a.1 b.1)) =
        ∑ a : Fin N, ∑ b : Fin N, ev (A a b • lb a.1 b.1) :=
      sum_congr rfl fun a _ => map_sum ev _ univ
    exact h1.trans h2
  rw [happ]
  simp [l3, lb2, Fin.val_inj]
lemma lcl (N : ℕ) : Function.Injective (la N) := fun A B h =>
  Matrix.ext fun i j => by rw [← lg1 N A i j, ← lg1 N B i j, h]
def lgf {N M : ℕ} (_h : N ≤ M) (A : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j =>
    if hi : i.1 < N then if hj : j.1 < N then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0
lemma lcx {N M : ℕ} (h : N ≤ M) (A : Matrix (Fin N) (Fin N) ℂ) :
    la M (lgf h A) = la N A := by
  classical
  unfold la lgf
  let emb : Fin N ↪ Fin M := ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 h⟩,
    fun a b hab => Fin.ext (Fin.mk.inj hab)⟩
  have hrow : ∀ i : Fin M, (∑ j : Fin M, Matrix.of (fun (a b : Fin M) =>
        if ha : a.1 < N then if hb : b.1 < N then A ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0 else 0) i j •
          lb i.1 j.1) =
      if hi : i.1 < N then ∑ j : Fin N, A ⟨i.1, hi⟩ j • lb i.1 j.1 else 0 := fun i => by
    by_cases hi : i.1 < N
    · simp only [of_apply, dif_pos hi]
      refine (sum_subset (subset_univ (univ.map emb)) fun j _ hj => by
        have hjn : ¬ j.1 < N := fun hlt =>
          hj (mem_map.mpr ⟨⟨j.1, hlt⟩, mem_univ _, rfl⟩)
        rw [dif_neg hjn, zero_smul]).symm.trans ?_
      rw [sum_map]
      exact sum_congr rfl fun b _ => by have hb : (emb b).1 = b.1 := rfl; simp only [hb,
        dif_pos b.2, Fin.eta]
    · simp [dif_neg hi]
  simp_rw [hrow]
  refine (sum_subset (subset_univ (univ.map emb)) fun i _ hi => by
    have hin : ¬ i.1 < N := fun hlt =>
      hi (mem_map.mpr ⟨⟨i.1, hlt⟩, mem_univ _, rfl⟩)
    rw [dif_neg hin]).symm.trans ?_
  rw [sum_map]
  exact sum_congr rfl fun i _ => by have hi : (emb i).1 = i.1 := rfl; simp only [hi, dif_pos i.2,
    Fin.eta]
def ld (N : ℕ) : BH := ∑ k ∈ range N, lb k k
lemma lac (N : ℕ) : ld N = la N 1 := by
  unfold ld la
  rw [← Fin.sum_univ_eq_sum_range (fun i => lb i i) N]
  refine sum_congr rfl fun i _ => ?_
  simp [Matrix.one_apply]
lemma ldb : ∀ N : ℕ, ld N = leh (fun n => if n < N then 1 else 0) zero_le_one
      (fun n => by split_ifs <;> simp)
  | 0 => ContinuousLinearMap.ext fun x => lp.ext <| funext fun k => by simp [ld, la0]
  | M + 1 => ContinuousLinearMap.ext fun x => lp.ext <| funext fun k => by
    have hM := congrArg (fun T : BH => (T x : ℕ → ℂ) k) (ldb M)
    simp only [ld, sum_range_succ, add_apply, lp.coeFn_add, Pi.add_apply, l3, la0] at hM ⊢
    rw [hM]
    by_cases hkM : k = M
    · subst hkM; simp
    · by_cases hk : k < M
      · have hk1 : k < M + 1 := by omega
        simp [hkM, hk, hk1]
      · have hk1 : ¬ k < M + 1 := by omega
        simp [hkM, hk, hk1]
lemma le1 (N : ℕ) :
    (1 : BH) - ld N = leh (fun n => if n < N then 0 else 1) zero_le_one
      (fun n => by split_ifs <;> simp) := by
  refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun k => ?_
  rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, ldb, la0, la0]
  by_cases hk : k < N <;> simp [hk]
lemma lcb (N : ℕ) : ‖ld N‖ ≤ 1 := by
  rw [ldb]; exact ldz _ _ _
lemma lj3 (N : ℕ) : ‖(1 : BH) - ld N‖ ≤ 1 := by
  rw [le1]; exact ldz _ _ _
lemma lak (N M : ℕ) : ld N * ld M = ld (min N M) := by
  refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun k => ?_
  change (ld N (ld M x) : ℕ → ℂ) k = _
  simp only [ldb, la0]
  by_cases h1 : k < N <;> by_cases h2 : k < M <;> simp [h1, h2]
lemma lm5 (N : ℕ) : star (ld N) = ld N := by
  simp [ld, le8]
lemma lel (N i j : ℕ) :
    ld N * lb i j = if i < N then lb i j else 0 := by
  simp [ld, sum_mul, la8]
lemma lem (N i j : ℕ) :
    lb i j * ld N = if j < N then lb i j else 0 := by
  simp only [ld, mul_sum, la8]
  by_cases hj : j < N
  · rw [if_pos hj, sum_eq_single j (fun b _ hb => if_neg (Ne.symm hb))
      (fun h => (h (mem_range.mpr hj)).elim), if_pos rfl]
  · rw [if_neg hj]
    exact sum_eq_zero fun b hb => if_neg (by have := mem_range.mp hb; omega)
lemma lay {N M : ℕ} (h : N ≤ M) (A : Matrix (Fin N) (Fin N) ℂ) :
    ld M * la N A = la N A := by
  simp only [la, mul_sum, Algebra.mul_smul_comm, lel]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [if_pos (lt_of_lt_of_le i.2 h)]
lemma lar {N M : ℕ} (h : N ≤ M) (A : Matrix (Fin N) (Fin N) ℂ) :
    la N A * ld M = la N A := by
  simp only [la, sum_mul, Algebra.smul_mul_assoc, lem]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [if_pos (lt_of_lt_of_le j.2 h)]
lemma ls (N : ℕ) (T : BH) :
    ld N * T * ld N = la N (Matrix.of fun i j : Fin N => (T (law j.1) : ℕ → ℂ) i.1) := by
  simp only [ld, sum_mul, mul_sum, la, of_apply]
  rw [sum_comm, ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range N, lb i i * T * lb j j) N]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => lb i.1 i.1 * T * lb j j) N]
  refine sum_congr rfl fun j _ => ?_
  refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun k => ?_
  change (lb i.1 i.1 (T (lb j.1 j.1 x)) : ℕ → ℂ) k = _
  rw [ldn j.1 j.1 x, map_smul, l3, smul_apply]
  change (if k = i.1 then (x j.1) * (T (law j.1) : ℕ → ℂ) i.1 else 0) =
    (T (law j.1) : ℕ → ℂ) i.1 * (lb i.1 j.1 x : ℕ → ℂ) k
  rw [l3]
  by_cases hki : k = i.1 <;> simp [hki, mul_comm]
def le9 : Set BH :=
  { T : BH | ∃ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ), T = la N A }
def KSet : Set BH := closure le9
lemma lc1 : IsClosed KSet := isClosed_closure
lemma lz (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) : la N A ∈ KSet := subset_closure ⟨N, A, rfl⟩
lemma lu (i j : ℕ) : lb i j ∈ KSet := by
  let N := max i j + 1
  have hi : i < N := by omega
  have hj : j < N := by omega
  let A : Matrix (Fin N) (Fin N) ℂ := Matrix.single ⟨i, hi⟩ ⟨j, hj⟩ 1
  have h : la N A = lb i j := by
    simp only [la, A, Matrix.single]
    rw [sum_eq_single ⟨i, hi⟩ (fun a _ ha => sum_eq_zero fun b _ => by
      simp [ha.symm]) (fun h => (h (mem_univ _)).elim),
      sum_eq_single ⟨j, hj⟩ (fun b _ hb => by simp [hb.symm])
      (fun h => (h (mem_univ _)).elim)]
    simp
  rw [← h]; exact lz N A
lemma lc2 : (0 : BH) ∈ KSet := by
  simpa [laf] using lz 0 0
lemma llc {S T : BH} (hS : S ∈ le9) (hT : T ∈ le9) :
    S + T ∈ le9 := by
  rcases hS with ⟨N₁, A₁, rfl⟩; rcases hT with ⟨N₂, A₂, rfl⟩
  refine ⟨max N₁ N₂, lgf (le_max_left _ _) A₁ + lgf (le_max_right _ _) A₂, ?_⟩
  rw [lbn, lcx, lcx]
lemma lld {S T : BH} (hS : S ∈ le9) (hT : T ∈ le9) :
    S * T ∈ le9 := by
  rcases hS with ⟨N₁, A₁, rfl⟩; rcases hT with ⟨N₂, A₂, rfl⟩
  refine ⟨max N₁ N₂, lgf (le_max_left _ _) A₁ * lgf (le_max_right _ _) A₂, ?_⟩
  rw [laj, lcx, lcx]
lemma ldk {S T : BH} (hS : S ∈ KSet) (hT : T ∈ KSet) : S + T ∈ KSet := by
  have h1 : ∀ A ∈ le9, S + A ∈ KSet := fun A hA =>
    (lc1.preimage (continuous_add_const A)).closure_subset_iff.mpr
      (fun B hB => subset_closure (llc hB hA)) hS
  exact (lc1.preimage (continuous_const_add S)).closure_subset_iff.mpr h1 hT
lemma lat (c : ℂ) {T : BH} (hT : T ∈ KSet) : c • T ∈ KSet :=
  (lc1.preimage (continuous_const_smul c)).closure_subset_iff.mpr
    (fun _ h => by rcases h with ⟨N, A, rfl⟩; exact subset_closure ⟨N, c • A, (lcn N c A).symm⟩) hT
lemma lm1 {T : BH} (hT : T ∈ KSet) : -T ∈ KSet := by
  simpa using lat (-1 : ℂ) hT
lemma lic {S T : BH} (hS : S ∈ KSet) (hT : T ∈ KSet) : S - T ∈ KSet := by
  rw [sub_eq_add_neg]; exact ldk hS (lm1 hT)
lemma lgg {T : BH} (hT : T ∈ KSet) : star T ∈ KSet :=
  (lc1.preimage continuous_star).closure_subset_iff.mpr
    (fun _ h => by
      rcases h with ⟨N, A, rfl⟩; exact subset_closure ⟨N, A.conjTranspose, lib N A⟩) hT
lemma lfc {S T : BH} (hS : S ∈ KSet) (hT : T ∈ KSet) : S * T ∈ KSet := by
  have h1 : ∀ A ∈ le9, S * A ∈ KSet := fun A hA =>
    (lc1.preimage (continuous_mul_const A)).closure_subset_iff.mpr
      (fun B hB => subset_closure (lld hB hA)) hS
  exact (lc1.preimage (continuous_const_mul S)).closure_subset_iff.mpr h1 hT
lemma ld7 {ι : Type} (s : Finset ι) (f : ι → BH) (hf : ∀ i ∈ s, f i ∈ KSet) :
    ∑ i ∈ s, f i ∈ KSet := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lc2
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact ldk (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
lemma lbo {T : BH} (hT : T ∈ KSet) :
    Tendsto (fun N => ‖T * (1 - ld N)‖) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S, ⟨N₀, A, rfl⟩, hTS⟩ := Metric.mem_closure_iff.mp hT ε hε
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have h0 : la N₀ A * (1 - ld N) = 0 := by
    rw [mul_sub, mul_one, lar hN, sub_self]
  have heq : T * (1 - ld N) = (T - la N₀ A) * (1 - ld N) := by
    rw [sub_mul, h0, sub_zero]
  rw [heq]
  refine lt_of_le_of_lt ((norm_mul_le _ _).trans ?_) (by rwa [dist_eq_norm] at hTS)
  exact mul_le_of_le_one_right (norm_nonneg _) (lj3 N)
lemma lgh {T : BH} (hT : T ∈ KSet) :
    Tendsto (fun N => ‖(1 - ld N) * T‖) atTop (nhds 0) := by
  have h := lbo (lgg hT)
  convert h using 1
  ext N
  rw [← norm_star, star_mul, star_sub, star_one, lm5]
lemma lbf {T : BH} (hT : T ∈ KSet) :
    Tendsto (fun N => ld N * T * ld N) atTop (nhds T) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
    (by simpa using (lgh hT).add (lbo hT))
  have hid : ld N * T * ld N - T = -((1 - ld N) * T + ld N * (T * (1 - ld N))) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]; abel
  rw [hid, norm_neg]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (lcb N))
lemma lfl (c : ℂ) {T : BH} (hT : T ∈ KSet) :
    ‖c‖ ≤ ‖c • (1 : BH) + T‖ := by
  have hlim : Tendsto (fun N => ‖c • (1 : BH) + T‖ + ‖T * (1 - ld N)‖)
      atTop (nhds ‖c • (1 : BH) + T‖) := by
    simpa using (lbo hT).const_add ‖c • (1 : BH) + T‖
  refine ge_of_tendsto hlim (Eventually.of_forall fun N => ?_)
  have he : ((1 : BH) - ld N) (law N) = law N := by
    refine lp.ext <| funext fun k => ?_
    rw [le1, la0, lb2]
    by_cases hk : k = N
    · subst hk; simp
    · simp [hk]
  have hTe : T (law N) = (T * (1 - ld N)) (law N) := by
    change T (law N) = T (((1 : BH) - ld N) (law N)); rw [he]
  calc ‖c‖ = ‖c • law N‖ := by rw [norm_smul, lkt, mul_one]
    _ = ‖(c • (1 : BH) + T) (law N) - T (law N)‖ := by
        simp [add_apply]
    _ ≤ ‖(c • (1 : BH) + T) (law N)‖ + ‖T (law N)‖ := norm_sub_le _ _
    _ ≤ ‖c • (1 : BH) + T‖ + ‖T * (1 - ld N)‖ := by
        refine add_le_add ?_ ?_
        · simpa [lkt] using (c • (1 : BH) + T).le_opNorm (law N)
        · rw [hTe]; simpa [lkt] using (T * (1 - ld N)).le_opNorm (law N)
lemma ljq (c : ℂ) : c • (1 : BH) ∈ KSet ↔ c = 0 := by
  refine ⟨fun h => norm_eq_zero.mp <| le_antisymm ?_ (norm_nonneg c),
    fun h => by rw [h, zero_smul]; exact lc2⟩
  simpa using lfl c (lm1 h)
def CAlg : StarSubalgebra ℂ BH where
  carrier := { S : BH | ∃ c : ℂ, S - c • (1 : BH) ∈ KSet }
  mul_mem' := fun {S₁ S₂} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => by
    refine ⟨c₁ * c₂, ?_⟩
    have hid : S₁ * S₂ - (c₁ * c₂) • (1 : BH) =
        (S₁ - c₁ • 1) * (S₂ - c₂ • 1) + c₁ • (S₂ - c₂ • 1) + c₂ • (S₁ - c₁ • 1) := by
      simp only [sub_mul, mul_sub, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one,
        one_mul, smul_sub, smul_smul, mul_comm c₂ c₁]
      abel
    rw [hid]
    exact ldk (ldk (lfc h₁ h₂) (lat c₁ h₂)) (lat c₂ h₁)
  one_mem' := ⟨1, by simpa using lc2⟩
  add_mem' := fun {S₁ S₂} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ + c₂, by
    rw [show S₁ + S₂ - (c₁ + c₂) • (1 : BH) = (S₁ - c₁ • 1) + (S₂ - c₂ • 1) by
      rw [add_smul]; abel]
    exact ldk h₁ h₂⟩
  zero_mem' := ⟨0, by simpa using lc2⟩
  algebraMap_mem' := fun c => ⟨c, by
    rw [algebraMap_eq_smul_one, sub_self]; exact lc2⟩
  star_mem' := fun {S} ⟨c, h⟩ => ⟨star c, by
    simpa [star_sub, star_smul] using lgg h⟩
lemma ll {T : BH} (hT : T ∈ KSet) : T ∈ CAlg := ⟨0, by simpa using hT⟩
lemma llk : IsClosed (CAlg : Set BH) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u S hu hlim
  choose cf hcf using hu
  have hcau : CauchySeq cf := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hdiff : (u m - u n) - (cf m - cf n) • (1 : BH) ∈ KSet := by
      rw [show (u m - u n) - (cf m - cf n) • (1 : BH) =
        (u m - cf m • 1) - (u n - cf n • 1) by rw [sub_smul]; abel]
      exact lic (hcf m) (hcf n)
    refine lt_of_le_of_lt ?_ (by simpa [dist_eq_norm] using hN m hm n hn)
    have hle := lfl (cf m - cf n) hdiff
    simpa using hle
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨c, lc1.mem_of_tendsto
    (hlim.sub (hc.smul_const (1 : BH))) (Eventually.of_forall hcf)⟩
instance instCStarAlgebraCAlg : CStarAlgebra ↥CAlg :=
  StarSubalgebra.cstarAlgebra CAlg (h_closed := llk)
lemma ld1 {S : BH} {c₁ c₂ : ℂ}
    (h₁ : S - c₁ • (1 : BH) ∈ KSet) (h₂ : S - c₂ • (1 : BH) ∈ KSet) : c₁ = c₂ := by
  have h : (c₂ - c₁) • (1 : BH) ∈ KSet := by
    rw [sub_smul, show c₂ • (1 : BH) - c₁ • 1 = (S - c₁ • 1) - (S - c₂ • 1) by abel]
    exact lic h₁ h₂
  exact (sub_eq_zero.mp ((ljq _).mp h)).symm
def l7 : ↥CAlg →⋆ₐ[ℂ] ℂ where
  toFun S := S.2.choose
  map_one' := ld1 (1 : ↥CAlg).2.choose_spec (by simpa using lc2)
  map_mul' S₁ S₂ := ld1 (S₁ * S₂).2.choose_spec <| by
    have hid : S₁.1 * S₂.1 - (S₁.2.choose * S₂.2.choose) • (1 : BH) =
        (S₁.1 - S₁.2.choose • 1) * (S₂.1 - S₂.2.choose • 1) +
        S₁.2.choose • (S₂.1 - S₂.2.choose • 1) +
        S₂.2.choose • (S₁.1 - S₁.2.choose • 1) := by
      simp only [sub_mul, mul_sub, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one,
        one_mul, smul_sub, smul_smul, mul_comm S₂.2.choose S₁.2.choose]; abel
    exact hid ▸ ldk (ldk (lfc S₁.2.choose_spec S₂.2.choose_spec)
      (lat _ S₂.2.choose_spec)) (lat _ S₁.2.choose_spec)
  map_zero' := ld1 (0 : ↥CAlg).2.choose_spec (by simpa using lc2)
  map_add' S₁ S₂ := ld1 (S₁ + S₂).2.choose_spec <| by
    have hid : S₁.1 + S₂.1 - (S₁.2.choose + S₂.2.choose) • (1 : BH) =
        (S₁.1 - S₁.2.choose • 1) + (S₂.1 - S₂.2.choose • 1) := by rw [add_smul]; abel
    exact hid ▸ ldk S₁.2.choose_spec S₂.2.choose_spec
  commutes' c := ld1 (algebraMap ℂ ↥CAlg c).2.choose_spec <| by
    change c • (1 : BH) - c • (1 : BH) ∈ KSet; rw [sub_self]; exact lc2
  map_star' S := ld1 (star S).2.choose_spec <| by
    simpa [star_sub, star_smul] using lgg S.2.choose_spec
lemma lr (S : ↥CAlg) : S.1 - l7 S • (1 : BH) ∈ KSet := S.2.choose_spec
lemma lg2 {S : ↥CAlg} (hS : S.1 ∈ KSet) : l7 S = 0 := ld1 (lr S) (by simpa using hS)
def lcg (q : ℝ) (n : ℕ) : ℝ := Real.sqrt (q ^ (2 * (n + 1)) * (1 - q ^ (2 * (n + 1))))
lemma lh5 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : 0 < lcg q n :=
  Real.sqrt_pos.mpr <| mul_pos (pow_pos hq0 _)
    (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega)))
lemma lkf (q : ℝ) (n : ℕ) : 0 ≤ lcg q n := Real.sqrt_nonneg _
lemma lle {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    lcg q n ^ 2 = q ^ (2 * (n + 1)) * (1 - q ^ (2 * (n + 1))) :=
  Real.sq_sqrt (mul_nonneg (pow_nonneg hq0.le _)
    (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)))
lemma llv {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : lcg q n ≤ 1 := by
  rw [lcg]
  refine Real.sqrt_le_one.mpr ?_
  have h1 : 0 ≤ q ^ (2 * (n + 1)) := pow_nonneg hq0.le _
  have h2 : q ^ (2 * (n + 1)) ≤ 1 := pow_le_one₀ hq0.le hq1.le
  nlinarith
lemma lll {q : ℝ} (hq0 : 0 < q) (_hq1 : q < 1) (n : ℕ) :
    lcg q n ≤ q ^ (n + 1) := by
  have h1 : 0 ≤ q ^ (2 * (n + 1)) := pow_nonneg hq0.le _
  have h2 : 1 - q ^ (2 * (n + 1)) ≤ 1 := by linarith
  have h3 : q ^ (2 * (n + 1)) * (1 - q ^ (2 * (n + 1))) ≤ (q ^ (n + 1)) ^ 2 := by
    calc q ^ (2 * (n + 1)) * (1 - q ^ (2 * (n + 1))) ≤ q ^ (2 * (n + 1)) * 1 :=
          mul_le_mul_of_nonneg_left h2 h1
      _ = (q ^ (n + 1)) ^ 2 := by ring
  exact (Real.sqrt_le_sqrt h3).trans_eq (Real.sqrt_sq (pow_nonneg hq0.le _))
def lg3 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : BH :=
  leh (fun n => ((q ^ (2 * n) : ℝ) : ℂ)) zero_le_one fun n => by
    rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hq0.le _)]
    exact pow_le_one₀ hq0.le hq1.le
def lgi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : BH :=
  le0 (fun n => (lcg q n : ℂ)) zero_le_one fun n => by
    rw [Complex.norm_real, Real.norm_of_nonneg (lkf q n)]
    exact llv hq0 hq1 n
lemma lkg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun N => ∑ n ∈ range N, ((q ^ (2 * n) : ℝ) : ℂ) • lb n n)
      atTop (nhds (lg3 hq0 hq1)) := by
  refine lhk _ _ _ ?_
  have hq2 : 0 ≤ q ^ 2 ∧ q ^ 2 < 1 := ⟨sq_nonneg q, by nlinarith⟩
  have hr : Tendsto (fun n : ℕ => q ^ (2 * n)) atTop (nhds 0) := by
    simpa [pow_mul] using tendsto_pow_atTop_nhds_zero_of_lt_one hq2.1 hq2.2
  exact Complex.ofReal_zero ▸ (Complex.continuous_ofReal.tendsto 0).comp hr
lemma lkh {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun N => ∑ n ∈ range N, (lcg q n : ℂ) • lb (n + 1) n)
      atTop (nhds (lgi hq0 hq1)) := by
  refine lgs _ _ _ ?_
  have hr : Tendsto (fun n : ℕ => lcg q n) atTop (nhds 0) := squeeze_zero (lkf q) (lll hq0 hq1)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp (tendsto_add_atTop_nat 1))
  exact Complex.ofReal_zero ▸ (Complex.continuous_ofReal.tendsto 0).comp hr
lemma llm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : lg3 hq0 hq1 ∈ KSet :=
  lc1.mem_of_tendsto (lkg hq0 hq1) <| Eventually.of_forall fun _ =>
    ld7 _ _ fun n _ => lat _ (lu n n)
lemma lln {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : lgi hq0 hq1 ∈ KSet :=
  lc1.mem_of_tendsto (lkh hq0 hq1) <| Eventually.of_forall fun _ =>
    ld7 _ _ fun n _ => lat _ (lu (n + 1) n)
def cA {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ↥CAlg := ⟨lg3 hq0 hq1, ll (llm hq0 hq1)⟩
def cB {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ↥CAlg := ⟨lgi hq0 hq1, ll (lln hq0 hq1)⟩
lemma lid {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (lcg q n : ℂ) * (lcg q n : ℂ) = (q : ℂ) ^ (2 * (n + 1)) * (1 - (q : ℂ) ^ (2 * (n + 1))) := by
  have h := congrArg (fun r : ℝ => (r : ℂ)) (lle hq0 hq1 n)
  push_cast at h
  simpa [sq] using h
def iotaQ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : Podles q →⋆ₐ[ℂ] ↥CAlg :=
  lbx (cA hq0 hq1) (cB hq0 hq1)
    (Subtype.ext <| by
      change star (lg3 hq0 hq1) = lg3 hq0 hq1
      rw [lg3, ll1]; ext x n; simp [la0])
    (Subtype.ext <| by
      refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun k => ?_
      change (lg3 hq0 hq1 (lgi hq0 hq1 x) : ℕ → ℂ) k =
        (q : ℂ) ^ 2 * (lgi hq0 hq1 (lg3 hq0 hq1 x) : ℕ → ℂ) k
      cases k with
      | zero => simp [lg3, lgi, la0, lag, lan]
      | succ n =>
        simp only [lg3, lgi, la0, lag, lan, Complex.ofReal_pow]
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; ring)
    (Subtype.ext <| by
      refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun k => ?_
      change (lgi hq0 hq1 ((star (lgi hq0 hq1)) x) : ℕ → ℂ) k =
        (lg3 hq0 hq1 x : ℕ → ℂ) k - (lg3 hq0 hq1 (lg3 hq0 hq1 x) : ℕ → ℂ) k
      rw [lgi, lfb]
      cases k with
      | zero => simp [lg3, la0, lag, lan]
      | succ n =>
        simp only [lg3, la0, lag, lan, ld6,
          Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow, ← mul_assoc, lid hq0 hq1 n]
        ring)
    (Subtype.ext <| by
      refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun n => ?_
      change ((star (lgi hq0 hq1)) (lgi hq0 hq1 x) : ℕ → ℂ) n =
        (q : ℂ) ^ 2 * (lg3 hq0 hq1 x : ℕ → ℂ) n -
          (q : ℂ) ^ 4 * (lg3 hq0 hq1 (lg3 hq0 hq1 x) : ℕ → ℂ) n
      rw [lgi, lfb]
      simp only [lg3, la0, lag, lan, ld6,
        Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow, ← mul_assoc, lid hq0 hq1 n]
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; ring)
lemma lki {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    iotaQ hq0 hq1 (pA q) = cA hq0 hq1 := ldg _ _ _ _ _ _
lemma lhl {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    iotaQ hq0 hq1 (pB q) = cB hq0 hq1 := ldh _ _ _ _ _ _
lemma lkj {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (f : ℂ[X]) (n : ℕ) :
    (iotaQ hq0 hq1 (lc q f)).1 (law n) = eval (xi q ^ n) f • law n := by
  have hA : ∀ k : ℕ, (iotaQ hq0 hq1 (pA q) ^ k).1 (law n) = (xi q ^ n) ^ k • law n := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change (iotaQ hq0 hq1 (pA q)).1 ((iotaQ hq0 hq1 (pA q) ^ k).1 (law n)) = _
      rw [ih, map_smul, lki]
      have he : lg3 hq0 hq1 (law n) = xi q ^ n • law n := lp.ext <| funext fun j => by
        by_cases h : j = n <;> simp [lg3, la0, lb2, xi, pow_mul, h]
      change _ • lg3 hq0 hq1 (law n) = _
      rw [he, smul_smul, pow_succ]
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, eval_add, add_smul]
    exact congrArg₂ (· + ·) hf hg
  | monomial k c =>
    have hc : lc q (Polynomial.C c) = algebraMap ℂ (Podles q) c := by simp [lc]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, lfu, hc, map_mul, map_pow,
      AlgHomClass.commutes, eval_mul, eval_C, eval_pow, eval_X]
    change c • (iotaQ hq0 hq1 (pA q) ^ k).1 (law n) = _
    rw [hA k, smul_smul]
lemma lhy {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (d : ℤ) (n : ℕ)
    (hnd : 0 ≤ (n : ℤ) + d) :
    ∃ r : ℝ, 0 < r ∧ (iotaQ hq0 hq1 (la7 q d)).1 (law n) = (r : ℂ) • law ((n : ℤ) + d).toNat := by
  rcases Int.eq_nat_or_neg d with ⟨m, rfl | rfl⟩
  · have hstep : ∀ k : ℕ, ∃ r : ℝ, 0 < r ∧
        (iotaQ hq0 hq1 (pB q ^ k)).1 (law n) = (r : ℂ) • law (n + k) := fun k => by
      induction k with
      | zero => exact ⟨1, one_pos, by simp⟩
      | succ k ih =>
        obtain ⟨r, hr, heq⟩ := ih
        refine ⟨lcg q (n + k) * r, mul_pos (lh5 hq0 hq1 _) hr, ?_⟩
        rw [pow_succ', map_mul]
        change (iotaQ hq0 hq1 (pB q)).1 ((iotaQ hq0 hq1 (pB q ^ k)).1 (law n)) = _
        rw [heq, map_smul, lhl]
        have he : lgi hq0 hq1 (law (n + k)) = (lcg q (n + k) : ℂ) • law (n + k + 1) :=
          lp.ext <| funext fun j => by
            cases j with
            | zero =>
              rw [lgi, lag, lan]
              change (0 : ℂ) = (lcg q (n + k) : ℂ) * (law (n + k + 1) : ℕ → ℂ) 0
              simp [lb2]
            | succ l =>
              simp only [lgi, lag, lan, lb2, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
              by_cases hl : l = n + k <;> simp [hl]
        change (r : ℂ) • lgi hq0 hq1 (law (n + k)) = _
        rw [he, smul_smul, Complex.ofReal_mul, mul_comm, Nat.add_assoc]
    obtain ⟨r, hr, heq⟩ := hstep m
    exact ⟨r, hr, by rw [lx, show ((n : ℤ) + (m : ℤ)).toNat = n + m by omega]; exact heq⟩
  · have hmn : m ≤ n := by omega
    have hstep : ∀ k ≤ n, ∃ r : ℝ, 0 < r ∧
        (iotaQ hq0 hq1 (pBs q ^ k)).1 (law n) = (r : ℂ) • law (n - k) := by
      intro k; induction k with
      | zero => intro _; exact ⟨1, one_pos, by simp⟩
      | succ k ih =>
        intro hk
        obtain ⟨r, hr, heq⟩ := ih (by omega)
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        refine ⟨lcg q (n - (k + 1)) * r, mul_pos (lh5 hq0 hq1 _) hr, ?_⟩
        rw [pow_succ', map_mul]
        have hs1 : iotaQ hq0 hq1 (pBs q) = star (iotaQ hq0 hq1 (pB q)) := by
          rw [← map_star, lgl]
        rw [hs1]
        change (star (iotaQ hq0 hq1 (pB q))).1 ((iotaQ hq0 hq1 (pBs q ^ k)).1 (law n)) = _
        rw [heq, map_smul, lhl, hsub]
        have he : (star (lgi hq0 hq1)) (law ((n - (k + 1)) + 1)) =
            (lcg q (n - (k + 1)) : ℂ) • law (n - (k + 1)) :=
          lp.ext <| funext fun j => by
            rw [lgi, lfb, ld6, lb2, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lb2]
            by_cases hj : j = n - (k + 1) <;> simp [hj]
        change (r : ℂ) • (star (lgi hq0 hq1)) (law ((n - (k + 1)) + 1)) = _
        rw [he, smul_smul, Complex.ofReal_mul, mul_comm]
    obtain ⟨r, hr, heq⟩ := hstep m hmn
    exact ⟨r, hr, by
      rw [lh, show ((n : ℤ) + -(m : ℤ)).toNat = n - m by omega]; exact heq⟩
theorem iotaQ_injective {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Function.Injective (iotaQ hq0 hq1) := by
  intro x y hxy
  have h0 : iotaQ hq0 hq1 (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  let v := ly hq0 (x - y)
  have hv0 : v = 0 := Finsupp.ext fun d => by
    by_contra hvd
    let f := v d
    let N₁ : ℕ := v.support.sup (fun j => j.natAbs) + 1
    have hroot' : ∀ k : ℕ, eval (xi q ^ (N₁ + k)) f = 0 := fun k => by
      let n := N₁ + k
      have hall : ∀ j ∈ v.support, 0 ≤ (n : ℤ) + j := fun j hj => by
        have hle : j.natAbs ≤ v.support.sup (fun l => l.natAbs) :=
          Finset.le_sup (f := fun l : ℤ => l.natAbs) hj
        omega
      have hnd : 0 ≤ (n : ℤ) + d := hall d (Finsupp.mem_support_iff.mpr hvd)
      let m := ((n : ℤ) + d).toNat
      have hsingle_coord : ∀ j : ℤ, 0 ≤ (n : ℤ) + j → ∀ g : ℂ[X],
          ((iotaQ hq0 hq1 (lah q (single j g))).1 (law n) : ℕ → ℂ) m = if j = d then
              ((iotaQ hq0 hq1 (la7 q d)).1 (law n) : ℕ → ℂ) m * eval (xi q ^ n) g
            else 0 := fun j hj g => by
        rw [lv, map_mul]
        change ((iotaQ hq0 hq1 (la7 q j)).1
          ((iotaQ hq0 hq1 (lc q g)).1 (law n)) : ℕ → ℂ) m = _
        rw [lkj, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hjd : j = d
        · subst hjd; simp [mul_comm]
        · rw [if_neg hjd]
          obtain ⟨rj, _, hrj⟩ := lhy hq0 hq1 j n hj
          have hne_m : m ≠ ((n : ℤ) + j).toNat := by omega
          rw [hrj, lp.coeFn_smul, Pi.smul_apply, lb2, if_neg hne_m, smul_zero, mul_zero]
      let ev : ↥CAlg →+ ℂ :=
        { toFun := fun S => (S.1 (law n) : ℕ → ℂ) m
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have hzero : ev (iotaQ hq0 hq1 (lah q v)) = 0 := by
        rw [lax hq0, h0, map_zero]
      have hdecomp : lah q v = ∑ j ∈ v.support, lah q (single j (v j)) := by
        conv_lhs => rw [← Finsupp.sum_single v]
        unfold Finsupp.sum; rw [map_sum]
      rw [hdecomp, map_sum, map_sum] at hzero
      have hsum : (∑ j ∈ v.support, ev (iotaQ hq0 hq1 (lah q (single j (v j))))) =
          ((iotaQ hq0 hq1 (la7 q d)).1 (law n) : ℕ → ℂ) m * eval (xi q ^ n) f := by
        rw [sum_eq_single d
          (fun j hj hjd => by
            change ((iotaQ hq0 hq1 _).1 (law n) : ℕ → ℂ) m = 0
            rw [hsingle_coord j (hall j hj), if_neg hjd])
          (fun h => (h (Finsupp.mem_support_iff.mpr hvd)).elim)]
        change ((iotaQ hq0 hq1 _).1 (law n) : ℕ → ℂ) m = _
        rw [hsingle_coord d hnd, if_pos rfl]
      rw [hsum] at hzero
      obtain ⟨r, hr, hre⟩ := lhy hq0 hq1 d n hnd
      rw [hre, lp.coeFn_smul, Pi.smul_apply, lb2, if_pos rfl, smul_eq_mul, mul_one] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (Complex.ofReal_ne_zero.mpr hr.ne')
    let pts : Finset ℂ := (range (f.natDegree + 1)).image (fun k => xi q ^ (N₁ + k))
    have hcard : pts.card = f.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ fun a b hab => by
        have hz : xi q ^ ((N₁ + a : ℕ) : ℤ) = xi q ^ ((N₁ + b : ℕ) : ℤ) := by
          simpa only [zpow_natCast] using hab
        have h1 : xi q ^ (((N₁ + a : ℕ) : ℤ) - ((N₁ + b : ℕ) : ℤ)) = 1 := by
          rw [zpow_sub₀ (la5 hq0), hz, div_self (lbm hq0 _)]
        by_contra hne
        exact lct hq0 hq1 (by omega) h1, Finset.card_range]
    have hsub : pts.val ⊆ f.roots := fun z hz => by
      obtain ⟨k, _, rfl⟩ := mem_image.mp (Finset.mem_def.mpr hz)
      exact (Polynomial.mem_roots hvd).mpr (hroot' k)
    have hle : pts.card ≤ f.natDegree :=
      (Multiset.card_le_card (Multiset.le_iff_subset pts.nodup |>.mpr hsub)).trans
        (Polynomial.card_roots' f)
    omega
  exact sub_eq_zero.mp ((li6 hq0).injective (hv0.trans (map_zero _).symm))
theorem iotaQ_denseRange {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    DenseRange (iotaQ hq0 hq1) := by
  let cl : Set ↥CAlg := closure (Set.range (iotaQ hq0 hq1))
  have hcl : IsClosed cl := isClosed_closure
  have hmem : ∀ x : Podles q, iotaQ hq0 hq1 x ∈ cl := fun x => subset_closure ⟨x, rfl⟩
  have hone : (1 : ↥CAlg) ∈ cl := by simpa using hmem 1
  have hzero : (0 : ↥CAlg) ∈ cl := by simpa using hmem 0
  have hadd : ∀ {x y}, x ∈ cl → y ∈ cl → x + y ∈ cl := fun {x y} hx hy => by
    have h1 : ∀ z ∈ Set.range (iotaQ hq0 hq1), x + z ∈ cl := fun _ hz => by
      rcases hz with ⟨b, rfl⟩
      exact (hcl.preimage (continuous_add_const _)).closure_subset_iff.mpr
        (fun _ ha => by
          rcases ha with ⟨a, rfl⟩; change _ + _ ∈ cl; rw [← map_add]; exact hmem (a + b)) hx
    exact (hcl.preimage (continuous_const_add x)).closure_subset_iff.mpr h1 hy
  have hmul : ∀ {x y}, x ∈ cl → y ∈ cl → x * y ∈ cl := fun {x y} hx hy => by
    have h1 : ∀ z ∈ Set.range (iotaQ hq0 hq1), x * z ∈ cl := fun _ hz => by
      rcases hz with ⟨b, rfl⟩
      exact (hcl.preimage (continuous_mul_const _)).closure_subset_iff.mpr
        (fun _ ha => by
          rcases ha with ⟨a, rfl⟩; change _ * _ ∈ cl; rw [← map_mul]; exact hmem (a * b)) hx
    exact (hcl.preimage (continuous_const_mul x)).closure_subset_iff.mpr h1 hy
  have hsmul : ∀ (c : ℂ) {x}, x ∈ cl → c • x ∈ cl := fun c {x} hx =>
    (hcl.preimage (continuous_const_smul c)).closure_subset_iff.mpr
      (fun _ ha => by
        rcases ha with ⟨a, rfl⟩; change c • _ ∈ cl; rw [← map_smul]; exact hmem (c • a)) hx
  have hsub : ∀ {x y}, x ∈ cl → y ∈ cl → x - y ∈ cl := fun hx hy => by
    simpa [sub_eq_add_neg] using hadd hx (hsmul (-1) hy)
  have hstar : ∀ {x}, x ∈ cl → star x ∈ cl := fun hx =>
    (hcl.preimage continuous_star).closure_subset_iff.mpr
      (fun _ ha => by
        rcases ha with ⟨a, rfl⟩; change star _ ∈ cl; rw [← map_star]; exact hmem (star a)) hx
  have hpow : ∀ {x}, x ∈ cl → ∀ m : ℕ, x ^ m ∈ cl := fun hx m => by
    induction m with | zero => simpa using hone | succ m ih => rw [pow_succ]; exact hmul ih hx
  have hcA : cA hq0 hq1 ∈ cl := lki hq0 hq1 ▸ hmem (pA q)
  have hcB : cB hq0 hq1 ∈ cl := lhl hq0 hq1 ▸ hmem (pB q)
  let mkU : ℕ → ℕ → ↥CAlg := fun i j => ⟨lb i j, ll (lu i j)⟩
  have hdiag : ∀ n : ℕ, mkU n n ∈ cl := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hprev : (⟨∑ k ∈ range n, ((q ^ (2 * k) : ℝ) : ℂ) • lb k k,
          ll (ld7 _ _ fun k _ => lat _ (lu k k))⟩ :
            ↥CAlg) ∈ cl := by
        have hfin : ∀ m ≤ n, (⟨∑ k ∈ range m, ((q ^ (2 * k) : ℝ) : ℂ) • lb k k,
              ll (ld7 _ _ fun k _ => lat _ (lu k k))⟩ :
                ↥CAlg) ∈ cl := by
          intro m; induction m with
          | zero => intro _; exact hzero
          | succ m ihm =>
            intro hm
            have h1 := ihm (by omega)
            have h2 := hsmul ((q ^ (2 * m) : ℝ) : ℂ) (ih m (by omega))
            convert hadd h1 h2 using 1
            exact Subtype.ext (sum_range_succ _ m)
        exact hfin n le_rfl
      let an : ↥CAlg := ((q ^ (2 * n) : ℝ) : ℂ)⁻¹ • (cA hq0 hq1 -
        ⟨∑ k ∈ range n, ((q ^ (2 * k) : ℝ) : ℂ) • lb k k, ll (ld7 _ _ fun k _ => lat _ (lu k k))⟩)
      have han_cl : an ∈ cl := hsmul _ (hsub hcA hprev)
      have han_val : ∀ (x : H2) (j : ℕ),
          (an.1 x : ℕ → ℂ) j = if j < n then 0 else ((q ^ (2 * (j - n)) : ℝ) : ℂ) * x j := by
        intro x j
        have hsum : ((∑ k ∈ range n, ((q ^ (2 * k) : ℝ) : ℂ) • lb k k) x : ℕ → ℂ) j =
            if j < n then ((q ^ (2 * j) : ℝ) : ℂ) * x j else 0 := by
          clear hprev han_cl
          induction n with
          | zero => simp
          | succ m ihm =>
            rw [sum_range_succ, add_apply, lp.coeFn_add, Pi.add_apply,
              ihm (fun k hk => ih k (by omega)), smul_apply, lp.coeFn_smul,
              Pi.smul_apply, l3, smul_eq_mul]
            by_cases hjm : j = m
            · subst hjm; simp
            · by_cases hj : j < m
              · have hj1 : j < m + 1 := by omega
                simp [hjm, hj, hj1]
              · have hj1 : ¬ j < m + 1 := by omega
                simp [hjm, hj, hj1]
        change ((q ^ (2 * n) : ℝ) : ℂ)⁻¹ * ((lg3 hq0 hq1 x : ℕ → ℂ) j -
            ((∑ k ∈ range n, ((q ^ (2 * k) : ℝ) : ℂ) • lb k k) x : ℕ → ℂ) j) = _
        rw [hsum, lg3, la0]
        by_cases hj : j < n
        · simp [hj]
        · rw [if_neg hj, if_neg hj, sub_zero, ← mul_assoc]
          congr 1
          have hsub : 2 * j = 2 * n + 2 * (j - n) := by omega
          have hqn : ((q ^ (2 * n) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hq0.ne')
          rw [hsub, pow_add, Complex.ofReal_mul, inv_mul_cancel_left₀ hqn]
      have hpow_bnd : ∀ m : ℕ, ‖an ^ (m + 1) - mkU n n‖ ≤ q ^ (2 * (m + 1)) := fun m => by
        let dm : ℕ → ℂ := fun j => if n < j then ((q ^ (2 * (j - n) * (m + 1)) : ℝ) : ℂ) else 0
        have hdm : ∀ j, ‖dm j‖ ≤ q ^ (2 * (m + 1)) := fun j => by
          by_cases hj : n < j
          · simp only [dm, if_pos hj, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hq0.le _)]
            exact pow_le_pow_of_le_one hq0.le hq1.le (by
              have : 1 ≤ j - n := by omega
              nlinarith)
          · simp [dm, if_neg hj, pow_nonneg hq0.le]
        have heq : (an ^ (m + 1)).1 - (mkU n n).1 = leh dm (pow_nonneg hq0.le _) hdm := by
          have hp : ∀ r : ℕ, r ≥ 1 → ∀ (x : H2) (j : ℕ), ((an ^ r).1 x : ℕ → ℂ) j =
                if j < n then 0 else ((q ^ (2 * (j - n) * r) : ℝ) : ℂ) * x j := by
            intro r hr
            induction r with
            | zero => omega
            | succ r ihr =>
              intro x j
              rcases r with _ | r
              · simpa [pow_one] using han_val x j
              · rw [pow_succ']
                change (an.1 ((an ^ (r + 1)).1 x) : ℕ → ℂ) j = _
                rw [han_val, ihr (by omega)]
                by_cases hj : j < n
                · simp [hj]
                · simp only [if_neg hj, ← mul_assoc, ← Complex.ofReal_mul, ← pow_add]
                  congr 3; ring
          ext x j
          change ((an ^ (m + 1)).1 x : ℕ → ℂ) j - (lb n n x : ℕ → ℂ) j = dm j * x j
          rw [hp (m + 1) (by omega), l3]
          by_cases h1 : j < n
          · have h2 : j ≠ n := by omega
            have h3 : ¬ n < j := by omega
            simp [dm, h1, h2, h3]
          · by_cases h2 : j = n
            · subst h2; simp [dm]
            · have h3 : n < j := by omega
              simp [dm, h1, h2, h3]
        change ‖(an ^ (m + 1)).1 - (mkU n n).1‖ ≤ _
        rw [heq]; exact ldz dm _ hdm
      have htend : Tendsto (fun m : ℕ => an ^ (m + 1)) atTop (nhds (mkU n n)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hq2 : Tendsto (fun m : ℕ => q ^ (2 * (m + 1))) atTop (nhds 0) := by
          have h1 : Tendsto (fun k : ℕ => (q ^ 2) ^ k) atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q) (by nlinarith)
          convert h1.comp (tendsto_add_atTop_nat 1) using 1
          ext m; exact pow_mul q 2 (m + 1)
        exact squeeze_zero (fun _ => norm_nonneg _) hpow_bnd hq2
      exact hcl.mem_of_tendsto htend (Eventually.of_forall fun m => hpow han_cl (m + 1))
  have hcol0 : ∀ i : ℕ, mkU i 0 ∈ cl := fun i => by
    induction i with
    | zero => exact hdiag 0
    | succ i ih =>
      have hstep : mkU (i + 1) i = (lcg q i : ℂ)⁻¹ • (cB hq0 hq1 * mkU i i) := Subtype.ext <| by
        refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun k => ?_
        change (lb (i + 1) i x : ℕ → ℂ) k = (lcg q i : ℂ)⁻¹ * (lgi hq0 hq1 (lb i i x) : ℕ → ℂ) k
        have hc : (lcg q i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lh5 hq0 hq1 i).ne'
        cases k with
        | zero => simp [l3, lgi, lag, lan]
        | succ m =>
          simp only [l3, lgi, lag, lan]
          by_cases hmi : m = i
          · subst hmi; simp [inv_mul_cancel_left₀ hc]
          · simp [hmi]
      have h1 : mkU (i + 1) i ∈ cl := hstep ▸ hsmul _ (hmul hcB (hdiag i))
      have h2 : mkU (i + 1) 0 = mkU (i + 1) i * mkU i 0 := Subtype.ext <| by
        change lb (i + 1) 0 = lb (i + 1) i * lb i 0; simp [la8]
      exact h2 ▸ hmul h1 ih
  have hunit : ∀ i j : ℕ, mkU i j ∈ cl := fun i j => by
    have h : mkU i j = mkU i 0 * star (mkU j 0) := Subtype.ext <| by
      change lb i j = lb i 0 * star (lb j 0)
      rw [le8, la8, if_pos rfl]
    exact h ▸ hmul (hcol0 i) (hstar (hcol0 j))
  have hsum_cl : ∀ {ι : Type} (s : Finset ι) (f : ι → ↥CAlg),
      (∀ a ∈ s, f a ∈ cl) → ∑ a ∈ s, f a ∈ cl := fun s f hf => by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hzero
    | insert a s ha ih =>
      rw [sum_insert ha]
      exact hadd (hf a (Finset.mem_insert_self a s))
        (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
  have hfin_cl : ∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ), (⟨la N A, ll (lz N A)⟩ : ↥CAlg) ∈ cl :=
    fun N A => by
      have heq : (⟨la N A, ll (lz N A)⟩ : ↥CAlg) =
          ∑ i : Fin N, ∑ j : Fin N, A i j • mkU i.1 j.1 := Subtype.ext <| by
        change la N A = CAlg.subtype (∑ i, ∑ j, A i j • mkU i.1 j.1)
        simp only [la, map_sum, map_smul]; rfl
      rw [heq]
      exact hsum_cl _ _ fun i _ => hsum_cl _ _ fun j _ => hsmul _ (hunit i.1 j.1)
  have hK_cl : ∀ (T : BH) (hT : T ∈ KSet), (⟨T, ll hT⟩ : ↥CAlg) ∈ cl := fun T hT => by
      rw [← hcl.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨S, ⟨N, A, rfl⟩, hTS⟩ := Metric.mem_closure_iff.mp hT ε hε
      exact ⟨⟨la N A, ll (lz N A)⟩, hfin_cl N A, hTS⟩
  intro S
  have hdecomp : S = l7 S • (1 : ↥CAlg) + ⟨S.1 - l7 S • (1 : BH), ll (lr S)⟩ :=
    Subtype.ext (add_sub_cancel _ _).symm
  rw [hdecomp]
  exact hadd (hsmul (l7 S) hone) (hK_cl _ (lr S))
lemma lk4 {A E : Type} [CStarAlgebra A] [CStarAlgebra E]
    (θ : A →⋆ₐ[ℂ] E) (x : A) : ‖θ x‖ ≤ ‖x‖ := by
  have hsa : ∀ y : A, IsSelfAdjoint y → ‖θ y‖ ≤ ‖y‖ := fun y hy => by
    have hθy : IsSelfAdjoint (θ y) := by
      rw [isSelfAdjoint_iff, ← map_star, hy.star_eq]
    have hrad : spectralRadius ℂ (θ y) ≤ spectralRadius ℂ y :=
      iSup₂_le fun z hz => le_iSup₂_of_le z (AlgHom.spectrum_apply_subset θ y hz) le_rfl
    rw [hθy.spectralRadius_eq_nnnorm, hy.spectralRadius_eq_nnnorm] at hrad
    exact_mod_cast hrad
  have hsq : ‖θ x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h1 : ‖star (θ x) * θ x‖ = ‖θ x‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]
    have h2 : ‖star x * x‖ = ‖x‖ ^ 2 := by rw [CStarRing.norm_star_mul_self, sq]
    rw [← h1, ← h2, ← map_star, ← map_mul]
    exact hsa (star x * x) (IsSelfAdjoint.star_mul_self x)
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) (by simpa [sq] using hsq)
lemma ld9 {A E : Type} [CStarAlgebra A] [CStarAlgebra E]
    (θ : A →⋆ₐ[ℂ] E) : Continuous θ := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε =>
    ⟨ε, hε, fun {y} hxy => ?_⟩
  rw [dist_eq_norm, ← map_sub]
  exact lt_of_le_of_lt (lk4 θ (y - x)) (by rwa [dist_eq_norm] at hxy)
lemma lj4 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {E : Type} [CStarAlgebra E] {a b : E}
    (ha : IsSelfAdjoint a)
    (hab : a * b = ((q : ℂ) ^ 2) • (b * a))
    (hbbs : b * star b = a - a ^ 2) :
    ∀ t ∈ spectrum ℝ a, t = 0 ∨ ∃ n : ℕ, t = q ^ (2 * n) := by
  let _ := CStarAlgebra.spectralOrder E
  have := CStarAlgebra.spectralOrderedRing E
  have hnonneg : (0 : E) ≤ a - a ^ 2 := by
    have : (0 : E) ≤ star (star b) * star b := star_mul_self_nonneg (star b)
    rwa [star_star, hbbs] at this
  have h01 : ∀ t ∈ spectrum ℝ a, 0 ≤ t ∧ t ≤ 1 := fun t ht => by
    have hcfc : cfc (fun x : ℝ => x - x ^ 2) a = a - a ^ 2 := by
      rw [cfc_sub .., cfc_pow .., cfc_id' ℝ a]
    have hge : 0 ≤ t - t ^ 2 :=
      (cfc_nonneg_iff (fun x : ℝ => x - x ^ 2) a).mp (hcfc.symm ▸ hnonneg) t ht
    exact ⟨by nlinarith, by nlinarith⟩
  have hjump : ∀ t ∈ spectrum ℝ a, 0 < t → t < 1 → q⁻¹ ^ 2 * t ∈ spectrum ℝ a := by
    intro t ht ht0 ht1
    by_contra hnot
    let s : ℝ := q⁻¹ ^ 2 * t
    have hunit : IsUnit (algebraMap ℝ E s - a) := by
      rwa [spectrum.mem_iff, not_not] at hnot
    rcases hunit with ⟨u, hu⟩
    have hq2_ne : (q : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hq0.ne')
    let d : E := algebraMap ℝ E t - a
    let d' : E := (t : ℂ) • (1 : E) - ((q : ℂ) ^ 2) • a
    have hd_eq : d = (t : ℂ) • (1 : E) - a := by
      rw [show d = algebraMap ℝ E t - a from rfl, algebraMap_eq_smul_one, ← Complex.coe_smul]
    have hd'_eq : d' = ((q : ℂ) ^ 2) • (algebraMap ℝ E s - a) := by
      have hqs : (q : ℂ) ^ 2 * (s : ℂ) = (t : ℂ) := by
        simp [s, mul_inv_cancel_left₀ hq2_ne]
      rw [algebraMap_eq_smul_one, smul_sub, ← Complex.coe_smul, smul_smul, hqs]
    let w : E := ((q : ℂ) ^ 2)⁻¹ • (↑u⁻¹ : E)
    have hdw1 : d' * w = 1 := by
      rw [hd'_eq, ← hu, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        mul_inv_cancel₀ hq2_ne, one_smul, Units.mul_inv]
    have hdw2 : w * d' = 1 := by
      rw [hd'_eq, ← hu, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        inv_mul_cancel₀ hq2_ne, one_smul, Units.inv_mul]
    have hint1 : d * b = b * d' := by
      simp only [hd_eq, d', sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        one_mul, mul_one, hab]
    have hint2 : star b * d = d' * star b := by
      have h := congrArg star hint1
      have hsd : star d = d := by
        simp [hd_eq, star_sub, star_smul, ha.star_eq]
      have hsd' : star d' = d' := by
        simp [d', star_sub, star_smul, ha.star_eq]
      rwa [star_mul, star_mul, hsd, hsd'] at h
    let c : ℂ := ((t * (1 - t) : ℝ) : ℂ)
    have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero ht0.ne' (by linarith))
    let y : E := c⁻¹ • (b * w * star b - (a - ((1 - t : ℝ) : ℂ) • (1 : E)))
    have hpoly1 : a - a ^ 2 - d * (a - ((1 - t : ℝ) : ℂ) • (1 : E)) = c • (1 : E) := by
      have hexp : d * (a - ((1 - t : ℝ) : ℂ) • (1 : E)) = a - a ^ 2 - c • (1 : E) := by
        have hct : (t : ℂ) * ((1 - t : ℝ) : ℂ) = c := by simp [c]
        have h1t : ((1 - t : ℝ) : ℂ) • a = a - (t : ℂ) • a := by
          rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
        calc d * (a - ((1 - t : ℝ) : ℂ) • (1 : E))
            = (t : ℂ) • a - a ^ 2 - ((t : ℂ) * ((1 - t : ℝ) : ℂ)) • (1 : E) +
                ((1 - t : ℝ) : ℂ) • a := by
              rw [hd_eq, mul_sub, sub_mul, sub_mul, Algebra.smul_mul_assoc, one_mul, sq,
                Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, smul_smul,
                mul_comm ((1 - t : ℝ) : ℂ) (t : ℂ),
                Algebra.mul_smul_comm, mul_one, sub_sub_eq_add_sub]; abel
          _ = a - a ^ 2 - c • (1 : E) := by rw [hct, h1t]; abel
      rw [hexp]; abel
    have hpoly2 : a - a ^ 2 - (a - ((1 - t : ℝ) : ℂ) • (1 : E)) * d = c • (1 : E) := by
      have hcomm : (a - ((1 - t : ℝ) : ℂ) • (1 : E)) * d =
          d * (a - ((1 - t : ℝ) : ℂ) • (1 : E)) := by
        have hl : (a - ((1 - t : ℝ) : ℂ) • (1 : E)) * d =
            (t : ℂ) • a - ((1 - t : ℝ) : ℂ) • (t : ℂ) • (1 : E) - a * a +
              ((1 - t : ℝ) : ℂ) • a := by
          rw [hd_eq, mul_sub, sub_mul, sub_mul, Algebra.mul_smul_comm, mul_one,
            Algebra.smul_mul_assoc, one_mul, Algebra.smul_mul_assoc, one_mul]; abel
        have hr : d * (a - ((1 - t : ℝ) : ℂ) • (1 : E)) =
            (t : ℂ) • a - a * a - (t : ℂ) • ((1 - t : ℝ) : ℂ) • (1 : E) +
              ((1 - t : ℝ) : ℂ) • a := by
          rw [hd_eq, mul_sub, sub_mul, sub_mul, Algebra.smul_mul_assoc, one_mul,
            Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one,
            Algebra.mul_smul_comm, mul_one, smul_smul, mul_comm ((1 - t : ℝ) : ℂ) (t : ℂ),
            ← smul_smul]; abel
        rw [hl, hr, smul_smul, smul_smul, mul_comm ((1 - t : ℝ) : ℂ) (t : ℂ)]; abel
      rw [hcomm]; exact hpoly1
    have hdy : d * y = 1 := by
      have h1 : d * (b * w * star b) = a - a ^ 2 := by
        calc d * (b * w * star b) = ((d * b) * w) * star b := by simp only [mul_assoc]
          _ = (b * (d' * w)) * star b := by rw [hint1, mul_assoc b d' w]
          _ = a - a ^ 2 := by rw [hdw1, mul_one, hbbs]
      rw [show d * y = c⁻¹ • (d * (b * w * star b) - d * (a - ((1 - t : ℝ) : ℂ) • 1)) by
        rw [Algebra.mul_smul_comm, mul_sub], h1, hpoly1, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hyd : y * d = 1 := by
      have h1 : b * w * star b * d = a - a ^ 2 := by
        calc b * w * star b * d = b * (w * (star b * d)) := by simp only [mul_assoc]
          _ = b * ((w * d') * star b) := by rw [hint2, mul_assoc w d']
          _ = a - a ^ 2 := by rw [hdw2, one_mul, hbbs]
      rw [show y * d = c⁻¹ • (b * w * star b * d - (a - ((1 - t : ℝ) : ℂ) • 1) * d) by
        rw [Algebra.smul_mul_assoc, sub_mul], h1, hpoly2, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact ht ⟨⟨d, y, hdy, hyd⟩, rfl⟩
  intro t ht
  by_contra hno
  push Not at hno
  rcases hno with ⟨ht0, hne⟩
  have hind : ∀ n : ℕ, (q⁻¹ ^ 2) ^ n * t ∈ spectrum ℝ a := fun n => by
    induction n with
    | zero => simpa using ht
    | succ n ih =>
      have ⟨hge, hle⟩ := h01 _ ih
      have hpos : 0 < (q⁻¹ ^ 2) ^ n * t := mul_pos (pow_pos (pow_pos (inv_pos.mpr hq0) 2) n)
          (lt_of_le_of_ne (h01 t ht).1 (Ne.symm ht0))
      have hlt1 : (q⁻¹ ^ 2) ^ n * t < 1 := lt_of_le_of_ne hle fun heq => hne n <| by
        have hqinv : (q⁻¹ ^ 2) ^ n * q ^ (2 * n) = 1 := by
          rw [← pow_mul, ← mul_pow, inv_mul_cancel₀ hq0.ne', one_pow]
        calc t = 1 * t := (one_mul t).symm
          _ = q ^ (2 * n) * ((q⁻¹ ^ 2) ^ n * t) := by rw [← hqinv]; ring
          _ = q ^ (2 * n) := by rw [heq, mul_one]
      rw [pow_succ', mul_assoc]
      exact hjump _ ih hpos hlt1
  have hgt1 : 1 < q⁻¹ ^ 2 := by
    have : 1 < q⁻¹ := (one_lt_inv₀ hq0).mpr hq1
    nlinarith
  have htpos : 0 < t := lt_of_le_of_ne (h01 t ht).1 (Ne.symm ht0)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one htpos (inv_lt_one_of_one_lt₀ hgt1)
  have hbig : 1 < (q⁻¹ ^ 2) ^ n * t := by
    rw [inv_pow] at hn
    have hp : 0 < (q⁻¹ ^ 2) ^ n := pow_pos (by linarith) n
    have := mul_lt_mul_of_pos_left hn hp
    rwa [mul_inv_cancel₀ hp.ne'] at this
  linarith [(h01 _ (hind n)).2]
def lch (q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  let lo := q ^ (2 * n + 1)
  let mid := q ^ (2 * n)
  if n = 0 then
    max 0 (min 1 ((x - q) / (1 - q)))
  else
    let hi := q ^ (2 * n - 1)
    if x ≤ mid then max 0 ((x - lo) / (mid - lo))
    else max 0 ((hi - x) / (hi - mid))
lemma lc5 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) :
    Continuous (lch q n) := by
  unfold lch
  by_cases hn : n = 0
  · simp only [if_pos hn]
    exact continuous_const.max
      (continuous_const.min ((continuous_id.sub continuous_const).div_const _))
  · simp only [if_neg hn]
    refine Continuous.if_le
      (continuous_const.max ((continuous_id.sub continuous_const).div_const _))
      (continuous_const.max ((continuous_const.sub continuous_id).div_const _))
      continuous_id continuous_const fun x hx => ?_
    subst hx
    have h1 : q ^ (2 * n) - q ^ (2 * n + 1) ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by omega)))
    have h2 : q ^ (2 * n - 1) - q ^ (2 * n) ≠ 0 :=
      sub_ne_zero.mpr (ne_of_gt (pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by omega)))
    rw [div_self h1, div_self h2]
lemma lgt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : lch q n 0 = 0 := by
  unfold lch
  by_cases hn : n = 0
  · simp only [if_pos hn]
    have hneg : (0 - q) / (1 - q) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [min_eq_right (by linarith), max_eq_left hneg]
  · simp only [if_neg hn, if_pos (pow_nonneg hq0.le (2 * n))]
    have hlt : q ^ (2 * n + 1) < q ^ (2 * n) := pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by omega)
    have hneg : (0 - q ^ (2 * n + 1)) / (q ^ (2 * n) - q ^ (2 * n + 1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [pow_pos hq0 (2 * n + 1)]) (by linarith)
    exact max_eq_left hneg
lemma lcj {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n k : ℕ) :
    lch q n (q ^ (2 * k)) = if k = n then 1 else 0 := by
  unfold lch
  by_cases hn : n = 0
  · subst hn; simp only [if_true]
    rcases k with _ | k
    · simp [div_self (show 1 - q ≠ 0 by linarith)]
    · simp only [Nat.succ_ne_zero, if_false]
      have hle : q ^ (2 * (k + 1)) ≤ q := by
        simpa using pow_le_pow_of_le_one hq0.le hq1.le (show 1 ≤ 2 * (k + 1) by omega)
      have hneg : (q ^ (2 * (k + 1)) - q) / (1 - q) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      rw [min_eq_right (by linarith), max_eq_left hneg]
  · simp only [if_neg hn]
    by_cases hkn : k = n
    · subst hkn
      have hlt : q ^ (2 * k + 1) < q ^ (2 * k) := pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by omega)
      rw [if_pos le_rfl, if_pos rfl, div_self (by linarith), max_eq_right zero_le_one]
    · rw [if_neg hkn]
      by_cases hgt : n < k
      · have hle1 : q ^ (2 * k) ≤ q ^ (2 * n + 1) :=
          pow_le_pow_of_le_one hq0.le hq1.le (by omega)
        have hlt : q ^ (2 * n + 1) < q ^ (2 * n) := pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by omega)
        rw [if_pos (by linarith)]
        exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      · have hlt_kn : k < n := by omega
        have hge1 : q ^ (2 * n - 1) ≤ q ^ (2 * k) := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
        have hlt : q ^ (2 * n) < q ^ (2 * n - 1) := pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by omega)
        rw [if_neg (by linarith)]
        exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
lemma lkk {E : Type} [CStarAlgebra E] (F : ℕ → ℕ → E)
    (hFstar : ∀ i j, star (F i j) = F j i)
    (hFmul : ∀ i j k l, F i j * F k l = if j = k then F i l else 0)
    (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖∑ i : Fin N, ∑ j : Fin N, A i j • F i.1 j.1‖ ≤ ‖la N A‖ := by
  let psi : Matrix (Fin N) (Fin N) ℂ → E := fun M =>
    ∑ i : Fin N, ∑ j : Fin N, M i j • F i.1 j.1
  have hpsi_add : ∀ M₁ M₂, psi (M₁ + M₂) = psi M₁ + psi M₂ := fun M₁ M₂ => by
    simp [psi, add_smul, sum_add_distrib]
  have hpsi_smul : ∀ (c : ℂ) M, psi (c • M) = c • psi M := fun c M => by
    simp [psi, smul_sum, smul_smul]
  have hpsi_sub : ∀ M₁ M₂, psi (M₁ - M₂) = psi M₁ - psi M₂ := fun M₁ M₂ => by
    simp [psi, sub_smul, sum_sub_distrib]
  have hpsi_star : ∀ M, star (psi M) = psi M.conjTranspose := fun M => by
    simp only [psi, star_sum, star_smul, hFstar, conjTranspose_apply]
    exact sum_comm
  have hpsi_mul : ∀ M₁ M₂, psi (M₁ * M₂) = psi M₁ * psi M₂ := fun M₁ M₂ => by
    exact lf7 F hFmul N M₁ M₂
  let pE : E := psi 1
  have hpE_mul : ∀ M, pE * psi M = psi M ∧ psi M * pE = psi M := fun M =>
    ⟨by rw [← hpsi_mul, Matrix.one_mul], by rw [← hpsi_mul, Matrix.mul_one]⟩
  have hmat_inv : ∀ B : Matrix (Fin N) (Fin N) ℂ, ‖la N B‖ < 1 →
      ∃ R : Matrix (Fin N) (Fin N) ℂ, (1 - B) * R = 1 ∧ R * (1 - B) = 1 := fun B hB => by
    have hinj : Function.Injective (toLin' (1 - B)) := fun u v huv => by
      let w := u - v
      have hw : B.mulVec w = w := by
        have h0 : (1 - B).mulVec w = 0 := by
          change toLin' (1 - B) (u - v) = 0; rw [map_sub, huv, sub_self]
        rw [sub_mulVec, one_mulVec, sub_eq_zero] at h0
        exact h0.symm
      let x : H2 := ∑ j : Fin N, w j • law j.1
      have hBx : la N B x = x := by
        have hlhs : la N B x = ∑ i : Fin N, (∑ j : Fin N, B i j * w j) • law i.1 := by
          simp only [la, x, map_sum, map_smul, sum_apply, smul_apply, lir, smul_sum, sum_smul]
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [sum_eq_single j
            (fun k _ hkj => by simp [Fin.val_ne_of_ne hkj])
            (fun h => (h (mem_univ j)).elim)]
          simp [smul_smul, mul_comm]
        rw [hlhs]
        conv_rhs => change ∑ i : Fin N, w i • law i.1; rw [← hw]
        rfl
      have hx0 : ‖x‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hne)
        have hle : ‖x‖ ≤ ‖la N B‖ * ‖x‖ := by
          conv_lhs => rw [← hBx]
          exact (la N B).le_opNorm x
        nlinarith
      have hx_zero : x = 0 := norm_eq_zero.mp hx0
      ext j
      have hj : (x : ℕ → ℂ) j.1 = 0 := by rw [hx_zero]; rfl
      have hxj : (x : ℕ → ℂ) j.1 = w j := by
        let ev : H2 →+ ℂ :=
          { toFun := fun z => (z : ℕ → ℂ) j.1
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hs : (x : ℕ → ℂ) j.1 = ∑ k : Fin N, ev (w k • law k.1) :=
          map_sum ev (fun k : Fin N => w k • law k.1) univ
        rw [hs]
        change ∑ k : Fin N, (w k • law k.1 : ℕ → ℂ) j.1 = w j
        simp [lb2, Fin.val_inj]
      exact sub_eq_zero.mp (hxj.symm.trans hj)
    have hbij : Function.Bijective (toLin' (1 - B)) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e := LinearEquiv.ofBijective (toLin' (1 - B)) hbij
    let R := LinearMap.toMatrix' e.symm.toLinearMap
    refine ⟨R, ?_, ?_⟩
    · apply toLin'.injective
      rw [Matrix.toLin'_mul, toLin'_one, Matrix.toLin'_toMatrix']
      exact LinearMap.ext e.apply_symm_apply
    · apply toLin'.injective
      rw [Matrix.toLin'_mul, toLin'_one, Matrix.toLin'_toMatrix']
      exact LinearMap.ext e.symm_apply_apply
  have hsa : ∀ M : Matrix (Fin N) (Fin N) ℂ, M.conjTranspose = M →
      ‖psi M‖ ≤ ‖la N M‖ := fun M hM => by
    have hpsi_sa : IsSelfAdjoint (psi M) := by rw [isSelfAdjoint_iff, hpsi_star, hM]
    have hspec : ∀ z ∈ spectrum ℂ (psi M), ‖z‖ ≤ ‖la N M‖ := fun z hz => by
      by_contra hgt
      push Not at hgt
      have hz0 : z ≠ 0 := fun h => by simp [h] at hgt; linarith [norm_nonneg (la N M)]
      have hlt1 : ‖la N (z⁻¹ • M)‖ < 1 := by
        rw [lcn, norm_smul, norm_inv]
        exact (inv_mul_lt_iff₀ (norm_pos_iff.mpr hz0)).mpr (by simpa using hgt)
      obtain ⟨R, hR1, hR2⟩ := hmat_inv (z⁻¹ • M) hlt1
      let u1 : E := 1 - z⁻¹ • psi M
      let u2 : E := (1 - pE) + psi R
      have hu1_eq : u1 = (1 - pE) + psi (1 - z⁻¹ • M) := by
        simp [u1, pE, hpsi_sub, hpsi_smul]
      have horth1 : (1 - pE) * (1 - pE) = 1 - pE := by
        have hp2 : pE * pE = pE := (hpE_mul 1).1
        rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, mul_one, hp2, sub_self, sub_zero]
      have horth2 : ∀ X, (1 - pE) * psi X = 0 ∧ psi X * (1 - pE) = 0 := fun X =>
        ⟨by rw [sub_mul, one_mul, (hpE_mul X).1, sub_self],
         by rw [mul_sub, mul_one, (hpE_mul X).2, sub_self]⟩
      have hmul1 : u1 * u2 = 1 := by
        rw [hu1_eq]
        simp only [u2, add_mul, mul_add, horth1, (horth2 R).1, (horth2 _).2, add_zero, zero_add,
          ← hpsi_mul, hR1]
        exact sub_add_cancel 1 pE
      have hmul2 : u2 * u1 = 1 := by
        rw [hu1_eq]
        simp only [u2, add_mul, mul_add, horth1, (horth2 R).2, (horth2 _).1, add_zero, zero_add,
          ← hpsi_mul, hR2]
        exact sub_add_cancel 1 pE
      have hdiff : algebraMap ℂ E z - psi M = z • u1 := by
        simp [u1, algebraMap_eq_smul_one, smul_sub, smul_smul, mul_inv_cancel₀ hz0]
      exact hz ⟨⟨z • u1, z⁻¹ • u2,
        by rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
            mul_inv_cancel₀ hz0, one_smul, hmul1],
        by rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
            inv_mul_cancel₀ hz0, one_smul, hmul2]⟩, hdiff.symm⟩
    have hrad : spectralRadius ℂ (psi M) ≤ ‖la N M‖₊ := by
      refine iSup₂_le fun z hz => ?_
      have : (‖z‖₊ : ENNReal) ≤ (‖la N M‖₊ : ENNReal) :=
        ENNReal.coe_le_coe.mpr (by exact_mod_cast hspec z hz)
      simpa [enorm_eq_nnnorm] using this
    rw [hpsi_sa.spectralRadius_eq_nnnorm] at hrad
    exact_mod_cast (ENNReal.coe_le_coe.mp hrad)
  have hsq : ‖psi A‖ ^ 2 ≤ ‖la N A‖ ^ 2 := by
    rw [sq, ← CStarRing.norm_star_mul_self, sq, ← CStarRing.norm_star_mul_self,
      hpsi_star, ← hpsi_mul, lib, ← laj]
    exact hsa (A.conjTranspose * A) (by simp [Matrix.conjTranspose_mul])
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)
lemma lj5 {E : Type} [CStarAlgebra E] (F : ℕ → ℕ → E)
    (hFstar : ∀ i j, star (F i j) = F j i)
    (hFmul : ∀ i j k l, F i j * F k l = if j = k then F i l else 0) :
    ∃ ψ : ↥CAlg →⋆ₐ[ℂ] E, ∀ i j : ℕ,
      ψ ⟨lb i j, ⟨0, by rw [zero_smul, sub_zero]; exact lu i j⟩⟩ = F i j := by
  let psiN : ∀ N : ℕ, Matrix (Fin N) (Fin N) ℂ → E := fun N A =>
    ∑ i : Fin N, ∑ j : Fin N, A i j • F i.1 j.1
  have hpsiN_pad : ∀ {N M : ℕ} (h : N ≤ M) (A : Matrix (Fin N) (Fin N) ℂ),
      psiN M (lgf h A) = psiN N A := fun {N M} h A => by
    let emb : Fin N ↪ Fin M := ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 h⟩,
      fun x y hxy => Fin.ext (Fin.mk.inj hxy)⟩
    have hrow : ∀ i : Fin M, (∑ j : Fin M, lgf h A i j • F i.1 j.1) =
        if hi : i.1 < N then ∑ j : Fin N, A ⟨i.1, hi⟩ j • F i.1 j.1 else 0 := fun i => by
      by_cases hi : i.1 < N
      · simp only [lgf, of_apply, dif_pos hi]
        refine (sum_subset (subset_univ (univ.map emb)) fun j _ hj => by
          have hjn : ¬ j.1 < N := fun hlt =>
            hj (mem_map.mpr ⟨⟨j.1, hlt⟩, mem_univ _, rfl⟩)
          rw [dif_neg hjn, zero_smul]).symm.trans ?_
        rw [sum_map]; exact sum_congr rfl fun j _ => by
          have hj : (emb j).1 = j.1 := rfl; simp only [hj, dif_pos j.2, Fin.eta]
      · simp [lgf, dif_neg hi]
    simp only [psiN, hrow]
    refine (sum_subset (subset_univ (univ.map emb)) fun i _ hi => by
      have hin : ¬ i.1 < N := fun hlt =>
        hi (mem_map.mpr ⟨⟨i.1, hlt⟩, mem_univ _, rfl⟩)
      rw [dif_neg hin]).symm.trans ?_
    rw [sum_map]; exact sum_congr rfl fun i _ => by have hi : (emb i).1 = i.1 := rfl; simp only [hi,
      dif_pos i.2, Fin.eta]
  have hpsiN_sub_le : ∀ (N₁ N₂ : ℕ) (A₁ : Matrix (Fin N₁) (Fin N₁) ℂ)
      (A₂ : Matrix (Fin N₂) (Fin N₂) ℂ),
      ‖psiN N₁ A₁ - psiN N₂ A₂‖ ≤ ‖la N₁ A₁ - la N₂ A₂‖ :=
    fun N₁ N₂ A₁ A₂ => by
      let M := max N₁ N₂
      let B₁ := lgf (le_max_left N₁ N₂) A₁
      let B₂ := lgf (le_max_right N₁ N₂) A₂
      rw [← hpsiN_pad (le_max_left N₁ N₂) A₁, ← hpsiN_pad (le_max_right N₁ N₂) A₂,
        ← lcx (le_max_left N₁ N₂) A₁, ← lcx (le_max_right N₁ N₂) A₂, ← lba]
      have hsub : psiN M B₁ - psiN M B₂ = psiN M (B₁ - B₂) := by
        simp [psiN, sub_smul, sum_sub_distrib]
      rw [hsub]
      exact lkk F hFstar hFmul M (B₁ - B₂)
  let matOf : ∀ N : ℕ, BH → Matrix (Fin N) (Fin N) ℂ := fun N T =>
    Matrix.of fun i j : Fin N => (T (law j.1) : ℕ → ℂ) i.1
  let approxE : ℕ → BH → E := fun N T => psiN N (matOf N T)
  have happrox_conv : ∀ {T : BH}, T ∈ KSet → ∃ y : E,
      Tendsto (fun N => approxE N T) atTop (nhds y) := fun {T} hT => by
    refine cauchySeq_tendsto_of_complete ?_
    rw [Metric.cauchySeq_iff]
    have hc := Metric.cauchySeq_iff.mp (lbf hT).cauchySeq
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hc ε hε
    refine ⟨N₀, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (hpsiN_sub_le m n (matOf m T) (matOf n T)) ?_
    rw [← ls, ← ls, ← dist_eq_norm]
    exact hN₀ m hm n hn
  let psiK : ∀ T : BH, T ∈ KSet → E := fun T hT => (happrox_conv hT).choose
  have hpsiK_spec : ∀ (T : BH) (hT : T ∈ KSet),
      Tendsto (fun N => approxE N T) atTop (nhds (psiK T hT)) :=
    fun T hT => (happrox_conv hT).choose_spec
  have hpsiK_fin : ∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ),
      psiK (la N A) (lz N A) = psiN N A := fun N A => by
    refine tendsto_nhds_unique (hpsiK_spec (la N A) (lz N A))
      (tendsto_atTop_of_eventually_const (i₀ := N) fun M hM => ?_)
    have heq : matOf M (la N A) = lgf hM A := by
      apply lcl M
      rw [← ls, lcx, lay hM, lar hM]
    change psiN M (matOf M (la N A)) = psiN N A
    rw [heq, hpsiN_pad]
  have hpsiK_unit : ∀ i j : ℕ, psiK (lb i j) (lu i j) = F i j := fun i j => by
    let N := max i j + 1
    have hi : i < N := by omega
    have hj : j < N := by omega
    let A : Matrix (Fin N) (Fin N) ℂ := Matrix.single ⟨i, hi⟩ ⟨j, hj⟩ 1
    have hA : la N A = lb i j := by
      simp only [la, A, Matrix.single]
      rw [sum_eq_single ⟨i, hi⟩ (fun x _ hx => sum_eq_zero fun y _ => by
          simp [hx.symm]) (fun h => (h (mem_univ _)).elim),
        sum_eq_single ⟨j, hj⟩ (fun y _ hy => by simp [hy.symm])
          (fun h => (h (mem_univ _)).elim)]
      simp
    have h := hpsiK_fin N A
    simp_rw [hA] at h
    rw [h]
    simp only [psiN, A, Matrix.single]
    rw [sum_eq_single ⟨i, hi⟩ (fun x _ hx => sum_eq_zero fun y _ => by
        simp [hx.symm]) (fun h => (h (mem_univ _)).elim),
      sum_eq_single ⟨j, hj⟩ (fun y _ hy => by simp [hy.symm])
        (fun h => (h (mem_univ _)).elim)]
    simp
  have hpsiK_zero : psiK 0 lc2 = 0 := by
    have h := hpsiK_fin 0 0; simpa [laf, psiN] using h
  have hpsiK_add : ∀ {T₁ T₂} (h₁ : T₁ ∈ KSet) (h₂ : T₂ ∈ KSet),
      psiK (T₁ + T₂) (ldk h₁ h₂) = psiK T₁ h₁ + psiK T₂ h₂ := fun {T₁ T₂} h₁ h₂ => by
    refine tendsto_nhds_unique (hpsiK_spec (T₁ + T₂) (ldk h₁ h₂)) ?_
    convert (hpsiK_spec T₁ h₁).add (hpsiK_spec T₂ h₂) using 1
    ext N; simp [approxE, matOf, psiN, add_smul, sum_add_distrib]
  have hpsiK_smul : ∀ (c : ℂ) {T} (h : T ∈ KSet),
      psiK (c • T) (lat c h) = c • psiK T h := fun c {T} h => by
    refine tendsto_nhds_unique (hpsiK_spec (c • T) (lat c h)) ?_
    convert (hpsiK_spec T h).const_smul c using 1
    ext N; simp [approxE, matOf, psiN, smul_sum, smul_smul]
  have hpsiK_star : ∀ {T} (h : T ∈ KSet),
      psiK (star T) (lgg h) = star (psiK T h) := fun {T} h => by
    refine tendsto_nhds_unique (hpsiK_spec (star T) (lgg h)) ?_
    convert (hpsiK_spec T h).star using 1
    ext N
    have hm : matOf N (star T) = (matOf N T).conjTranspose := Matrix.ext fun i j => by
      simp only [matOf, of_apply, conjTranspose_apply, ← lcw]
      change inner ℂ (law i.1) ((ContinuousLinearMap.adjoint T) (law j.1)) = _
      rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, starRingEnd_apply]
    simp only [approxE, hm, psiN, star_sum, star_smul, hFstar, conjTranspose_apply]
    exact sum_comm.symm
  have hpsiK_norm : ∀ {T} (h : T ∈ KSet), ‖psiK T h‖ ≤ ‖T‖ := fun {T} h =>
    le_of_tendsto_of_tendsto (hpsiK_spec _ h).norm (lbf h).norm
      (Eventually.of_forall fun N => by
        show ‖approxE N T‖ ≤ ‖ld N * T * ld N‖
        rw [ls]; exact lkk F hFstar hFmul N (matOf N T))
  have hpsiK_cont : ∀ {u : ℕ → BH} {T : BH} (hu : ∀ n, u n ∈ KSet) (hT : T ∈ KSet),
      Tendsto u atTop (nhds T) →
      Tendsto (fun n => psiK (u n) (hu n)) atTop (nhds (psiK T hT)) :=
    fun {u T} hu hT hlim => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
      have hsub : psiK (u n) (hu n) - psiK T hT = psiK (u n - T) (lic (hu n) hT) := by
        have h1 := hpsiK_add (hu n) (lat (-1) hT)
        rw [hpsiK_smul (-1) hT] at h1
        simpa [sub_eq_add_neg] using h1.symm
      rw [hsub]; exact hpsiK_norm (lic (hu n) hT)
  have hpsiK_mul : ∀ {T₁ T₂} (h₁ : T₁ ∈ KSet) (h₂ : T₂ ∈ KSet),
      psiK (T₁ * T₂) (lfc h₁ h₂) = psiK T₁ h₁ * psiK T₂ h₂ := fun {T₁ T₂} h₁ h₂ => by
    let u₁ : ℕ → BH := fun N => ld N * T₁ * ld N
    let u₂ : ℕ → BH := fun N => ld N * T₂ * ld N
    have hu₁ : ∀ N, u₁ N ∈ KSet := fun N => by
      show ld N * T₁ * ld N ∈ KSet
      rw [ls]; exact lz N _
    have hu₂ : ∀ N, u₂ N ∈ KSet := fun N => by
      show ld N * T₂ * ld N ∈ KSet
      rw [ls]; exact lz N _
    have hl := hpsiK_cont (fun N => lfc (hu₁ N) (hu₂ N)) (lfc h₁ h₂)
      ((lbf h₁).mul (lbf h₂))
    have hr := (hpsiK_cont hu₁ h₁ (lbf h₁)).mul
      (hpsiK_cont hu₂ h₂ (lbf h₂))
    have hstep : ∀ N, psiK (u₁ N * u₂ N) (lfc (hu₁ N) (hu₂ N)) =
        psiK (u₁ N) (hu₁ N) * psiK (u₂ N) (hu₂ N) := fun N => by
      have hc1 : u₁ N = la N (matOf N T₁) := ls N T₁
      have hc2 : u₂ N = la N (matOf N T₂) := ls N T₂
      have hc12 : u₁ N * u₂ N = la N (matOf N T₁ * matOf N T₂) := by
        rw [hc1, hc2, laj]
      have e1 : psiK (u₁ N) (hu₁ N) = psiN N (matOf N T₁) := by
        simpa [hc1] using hpsiK_fin N (matOf N T₁)
      have e2 : psiK (u₂ N) (hu₂ N) = psiN N (matOf N T₂) := by
        simpa [hc2] using hpsiK_fin N (matOf N T₂)
      have e12 : psiK (u₁ N * u₂ N) (lfc (hu₁ N) (hu₂ N)) = psiN N (matOf N T₁ * matOf N T₂) := by
        simpa [hc12] using hpsiK_fin N (matOf N T₁ * matOf N T₂)
      rw [e12, e1, e2]
      exact lf7 F hFmul N (matOf N T₁) (matOf N T₂)
    simp_rw [hstep] at hl
    exact tendsto_nhds_unique hl hr
  have hpsiK_congr : ∀ {A B : BH} (hA : A ∈ KSet) (hB : B ∈ KSet), A = B →
      psiK A hA = psiK B hB := fun hA _ h => by subst h; rfl
  let ψ : ↥CAlg →⋆ₐ[ℂ] E :=
    { toFun := fun S => l7 S • (1 : E) + psiK (S.1 - l7 S • 1) (lr S)
      map_one' := by simp [map_one, hpsiK_zero]
      map_zero' := by simp [map_zero, hpsiK_zero]
      map_add' := fun S₁ S₂ => by
        have heq : (S₁ + S₂).1 - l7 (S₁ + S₂) • (1 : BH) =
            (S₁.1 - l7 S₁ • 1) + (S₂.1 - l7 S₂ • 1) := by
          change S₁.1 + S₂.1 - _ = _; rw [map_add, add_smul]; abel
        have h1 : psiK ((S₁ + S₂).1 - l7 (S₁ + S₂) • 1) (lr (S₁ + S₂)) =
            psiK (S₁.1 - l7 S₁ • 1) (lr S₁) + psiK (S₂.1 - l7 S₂ • 1) (lr S₂) := by
          rw [← hpsiK_add (lr S₁) (lr S₂)]; exact hpsiK_congr (lr (S₁ +
            S₂)) (ldk (lr S₁) (lr S₂)) heq
        rw [h1, map_add, add_smul]; abel
      map_mul' := fun S₁ S₂ => by
        let c₁ := l7 S₁; let c₂ := l7 S₂
        let T₁ := S₁.1 - c₁ • (1 : BH); let T₂ := S₂.1 - c₂ • (1 : BH)
        have heq : (S₁ * S₂).1 - l7 (S₁ * S₂) • (1 : BH) = (T₁ * T₂ + c₁ • T₂) + c₂ • T₁ := by
          change S₁.1 * S₂.1 - _ = _
          simp only [map_mul, c₁, c₂, T₁, T₂, sub_mul, mul_sub, Algebra.mul_smul_comm,
            Algebra.smul_mul_assoc, mul_one, one_mul, smul_sub, smul_smul,
            mul_comm (l7 S₂) (l7 S₁)]; abel
        have h1 : psiK ((S₁ * S₂).1 - l7 (S₁ * S₂) • 1) (lr (S₁ * S₂)) =
            psiK T₁ (lr S₁) * psiK T₂ (lr S₂) + c₁ • psiK T₂ (lr S₂) + c₂ • psiK T₁ (lr S₁) := by
          have ha1 := hpsiK_add (lfc (lr S₁) (lr S₂))
            (lat c₁ (lr S₂))
          have ha2 := hpsiK_add (ldk (lfc (lr S₁) (lr S₂))
            (lat c₁ (lr S₂))) (lat c₂ (lr S₁))
          rw [← hpsiK_mul (lr S₁) (lr S₂), ← hpsiK_smul c₁ (lr S₂), ← hpsiK_smul c₂ (lr S₁),
            ← ha1, ← ha2]
          exact hpsiK_congr (lr (S₁ * S₂))
            (ldk (ldk (lfc (lr S₁) (lr S₂))
              (lat c₁ (lr S₂))) (lat c₂ (lr S₁))) heq
        rw [h1, map_mul]
        change (c₁ * c₂) • (1 : E) + (psiK T₁ (lr S₁) * psiK T₂ (lr S₂) +
              c₁ • psiK T₂ (lr S₂) + c₂ • psiK T₁ (lr S₁)) =
          (c₁ • (1 : E) + psiK T₁ (lr S₁)) * (c₂ • (1 : E) + psiK T₂ (lr S₂))
        simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          one_mul, mul_one]
        rw [smul_add, smul_smul, mul_comm c₂ c₁]; abel
      commutes' := fun c => by
        have h0 : (algebraMap ℂ ↥CAlg c).1 - l7 (algebraMap ℂ ↥CAlg c) • (1 : BH) = 0 := by
          rw [AlgHomClass.commutes]; change c • (1 : BH) - c • 1 = 0; exact sub_self _
        have hk : psiK ((algebraMap ℂ ↥CAlg c).1 - l7 (algebraMap ℂ ↥CAlg c) • 1)
            (lr _) = 0 := by
          rw [← hpsiK_zero]; exact hpsiK_congr (lr _) lc2 h0
        rw [hk, add_zero, AlgHomClass.commutes]; change c • (1 : E) = _; rw [algebraMap_eq_smul_one]
      map_star' := fun S => by
        have heq : (star S).1 - l7 (star S) • (1 : BH) = star (S.1 - l7 S • 1) := by
          rw [map_star]; change star S.1 - star (l7 S) • 1 = _; simp [star_sub, star_smul]
        have h1 : psiK ((star S).1 - l7 (star S) • 1) (lr (star S)) =
            star (psiK (S.1 - l7 S • 1) (lr S)) := by
          rw [← hpsiK_star (lr S)]; exact hpsiK_congr (lr (star S)) (lgg (lr S)) heq
        rw [h1, map_star, star_add, star_smul, star_one] }
  refine ⟨ψ, fun i j => ?_⟩
  let u : ↥CAlg := ⟨lb i j, ⟨0, by rw [zero_smul, sub_zero]; exact lu i j⟩⟩
  have he0 : l7 u = 0 := lg2 (lu i j)
  show l7 u • (1 : E) + psiK (u.1 - l7 u • 1) (lr u) = F i j
  rw [← hpsiK_unit i j, hpsiK_congr (lr u) (lu i j) (by simp [u, he0]), he0, zero_smul, zero_add]
theorem iotaQ_enveloping {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsEnvelopingCStarCompletion ↥CAlg (iotaQ hq0 hq1) := by
  refine ⟨iotaQ_denseRange hq0 hq1, fun E _ φ => ?_⟩
  let a : E := φ (pA q)
  let b : E := φ (pB q)
  have ha_star : star a = a := by simp [a, ← map_star, llu]
  have ha : IsSelfAdjoint a := ha_star
  have hab : a * b = ((q : ℂ) ^ 2) • (b * a) := by
    simpa [a, b, xi, map_mul, map_smul] using congrArg φ (led q)
  have hbbs : b * star b = a - a ^ 2 := by
    have h := congrArg φ (lep q)
    rwa [show pBs q = star (pB q) from (lgl q).symm, map_mul, map_star, map_sub, map_pow] at h
  have hbsb : star b * b = ((q : ℂ) ^ 2) • a - ((q : ℂ) ^ 4) • a ^ 2 := by
    have h := congrArg φ (lfe q)
    rw [show pBs q = star (pB q) from (lgl q).symm, map_mul, map_star, map_sub, map_smul,
      map_smul, map_pow] at h
    simp only [xi] at h
    convert h using 3; ring
  have hspec : ∀ t ∈ spectrum ℝ a, t = 0 ∨ ∃ k : ℕ, t = q ^ (2 * k) := lj4 hq0 hq1 ha hab hbbs
  let Q : ℕ → E := fun n => cfc (lch q n) a
  have htent_cont : ∀ n, ContinuousOn (lch q n) (spectrum ℝ a) := fun n =>
    (lc5 hq0 hq1 n).continuousOn
  have hQ_star : ∀ n, star (Q n) = Q n := fun n => by
    simp only [Q, ← cfc_star]; rfl
  have hQ_mul : ∀ m n, Q m * Q n = if m = n then Q m else 0 := fun m n => by
    simp only [Q, ← cfc_mul _ _ a (htent_cont m) (htent_cont n)]
    by_cases hmn : m = n
    · subst hmn; rw [if_pos rfl]
      refine cfc_congr fun t ht => ?_
      rcases hspec t ht with rfl | ⟨k, rfl⟩
      · simp [lgt hq0 hq1]
      · by_cases hkm : k = m <;> simp [lcj hq0 hq1, hkm]
    · rw [if_neg hmn, ← cfc_zero ℝ a]
      refine cfc_congr fun t ht => ?_
      rcases hspec t ht with rfl | ⟨k, rfl⟩
      · simp [lgt hq0 hq1]
      · by_cases hkm : k = m
        · subst hkm; simp [lcj hq0 hq1, hmn]
        · simp [lcj hq0 hq1, hkm]
  have ha_mul_Q : ∀ n, a * Q n = ((q ^ (2 * n) : ℝ) : ℂ) • Q n := fun n => by
    have h : cfc (id : ℝ → ℝ) a * cfc (lch q n) a = cfc (fun x => q ^ (2 * n) * lch q n x) a := by
      rw [← cfc_mul _ _ a continuousOn_id (htent_cont n)]
      refine cfc_congr fun t ht => ?_
      rcases hspec t ht with rfl | ⟨k, rfl⟩
      · simp [lgt hq0 hq1]
      · by_cases hkn : k = n
        · subst hkn; simp [lcj hq0 hq1]
        · simp [lcj hq0 hq1, hkn]
    rw [cfc_id ℝ a, cfc_const_mul (q ^ (2 * n)) (lch q n) a (htent_cont n),
      ← Complex.coe_smul] at h
    exact h
  have hQ_mul_a : ∀ n, Q n * a = ((q ^ (2 * n) : ℝ) : ℂ) • Q n := fun n => by
    have h := congrArg star (ha_mul_Q n)
    simpa [star_mul, star_smul, ha_star, hQ_star] using h
  let aFn : ℕ → ℝ → ℝ := fun n x => x - ∑ k ∈ range n, q ^ (2 * k) * lch q k x
  have haFn_cont : ∀ n, Continuous (aFn n) := fun n =>
    continuous_id.sub (continuous_finsetSum _ fun k _ =>
      continuous_const.mul (lc5 hq0 hq1 k))
  let aSeq : ℕ → E := fun n => a - ∑ k ∈ range n, ((q ^ (2 * k) : ℝ) : ℂ) • Q k
  have haSeq_cfc : ∀ n, aSeq n = cfc (aFn n) a := fun n => by
    induction n with
    | zero => simp [aSeq, aFn, cfc_id' ℝ a]
    | succ n ih =>
      have h1 : aSeq (n + 1) = aSeq n - ((q ^ (2 * n) : ℝ) : ℂ) • Q n := by
        simp [aSeq, sum_range_succ, sub_sub]
      have h2 : aFn (n + 1) = fun x => aFn n x - q ^ (2 * n) * lch q n x := by
        ext x; simp [aFn, sum_range_succ, sub_sub]
      have hcm : ((q ^ (2 * n) : ℝ) : ℂ) • Q n = cfc (fun x => q ^ (2 * n) * lch q n x) a := by
        rw [Complex.coe_smul, ← cfc_const_mul (q ^ (2 * n)) (lch q n) a (htent_cont n)]
      rw [h1, ih, hcm, h2,
        ← cfc_sub (aFn n) (fun x => q ^ (2 * n) * lch q n x) a (haFn_cont n).continuousOn
          (continuous_const.mul (lc5 hq0 hq1 n)).continuousOn]
  have haFn_spec : ∀ (n : ℕ) (t : ℝ), t ∈ spectrum ℝ a →
      aFn n t = if ∀ k < n, t ≠ q ^ (2 * k) then t else 0 := fun n t ht => by
    rcases hspec t ht with rfl | ⟨j, rfl⟩
    · have hne : ∀ k < n, (0 : ℝ) ≠ q ^ (2 * k) := fun k _ => (pow_pos hq0 _).ne
      rw [if_pos hne]; simp [aFn, lgt hq0 hq1]
    · by_cases hjn : j < n
      · have hnot : ¬ ∀ k < n, q ^ (2 * j) ≠ q ^ (2 * k) := fun h => h j hjn rfl
        rw [if_neg hnot]; simp only [aFn, lcj hq0 hq1]
        rw [sum_eq_single j (fun k _ hkj => by simp [Ne.symm hkj])
          (fun h => (h (mem_range.mpr hjn)).elim)]
        simp
      · have hall : ∀ k < n, q ^ (2 * j) ≠ q ^ (2 * k) := fun k hk h => by
          have hlt : q ^ (2 * j) < q ^ (2 * k) := pow_lt_pow_right_of_lt_one₀ hq0 hq1 (by omega)
          linarith
        rw [if_pos hall]; simp only [aFn, lcj hq0 hq1]
        rw [sum_eq_zero fun k hk => by
          have hne : j ≠ k := by have := mem_range.mp hk; omega
          simp [hne], sub_zero]
  have haSeq_pow_tendsto : ∀ n : ℕ,
      Tendsto (fun m : ℕ => (((q ^ (2 * n) : ℝ) : ℂ)⁻¹ • aSeq n) ^ (m + 1))
        atTop (nhds (Q n)) := fun n => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hq2 : Tendsto (fun m : ℕ => q ^ (2 * (m + 1))) atTop (nhds 0) := by
      have : Tendsto (fun k : ℕ => (q ^ 2) ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q) (by nlinarith)
      simpa only [Function.comp_def, pow_mul] using this.comp (tendsto_add_atTop_nat 1)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hq2
    let g : ℝ → ℝ := fun x => ((q ^ (2 * n))⁻¹ * aFn n x) ^ (m + 1) - lch q n x
    have hg_cont : Continuous g :=
      ((continuous_const.mul (haFn_cont n)).pow (m + 1)).sub (lc5 hq0 hq1 n)
    have hcfc_eq : (((q ^ (2 * n) : ℝ) : ℂ)⁻¹ • aSeq n) ^ (m + 1) - Q n = cfc g a := by
      simp only [g]
      have h1 : (((q ^ (2 * n) : ℝ) : ℂ)⁻¹ • aSeq n) ^ (m + 1) =
          cfc (fun x => ((q ^ (2 * n))⁻¹ * aFn n x) ^ (m + 1)) a := by
        rw [← Complex.ofReal_inv, Complex.coe_smul, haSeq_cfc,
          ← cfc_const_mul (q ^ (2 * n))⁻¹ (aFn n) a (haFn_cont n).continuousOn,
          ← cfc_pow (fun x => (q ^ (2 * n))⁻¹ * aFn n x) (m + 1) a
            (continuous_const.mul (haFn_cont n)).continuousOn]
      rw [h1, ← cfc_sub (fun x => ((q ^ (2 * n))⁻¹ * aFn n x) ^ (m + 1)) (lch q n) a
        ((continuous_const.mul (haFn_cont n)).pow (m + 1)).continuousOn (htent_cont n)]
    rw [hcfc_eq]
    refine norm_cfc_le (pow_nonneg hq0.le _) fun t ht => ?_
    simp only [g, haFn_spec n t ht]
    rcases hspec t ht with rfl | ⟨j, rfl⟩
    · simp [lgt hq0 hq1, pow_nonneg hq0.le]
    · by_cases hjn : j < n
      · have hnot : ¬ ∀ k < n, q ^ (2 * j) ≠ q ^ (2 * k) := fun h => h j hjn rfl
        have hne : j ≠ n := by omega
        simp [if_neg hnot, lcj hq0 hq1, hne, pow_nonneg hq0.le]
      · have hall : ∀ k < n, q ^ (2 * j) ≠ q ^ (2 * k) := fun k hk h => by
          have := pow_lt_pow_right_of_lt_one₀ hq0 hq1 (show 2 * k < 2 * j by omega); linarith
        rw [if_pos hall, lcj hq0 hq1]
        by_cases hjeq : j = n
        · subst hjeq
          rw [if_pos rfl, inv_mul_cancel₀ (pow_ne_zero _ hq0.ne'), one_pow, sub_self, norm_zero]
          exact pow_nonneg hq0.le _
        · rw [if_neg hjeq, sub_zero]
          have hsub : 2 * j = 2 * n + 2 * (j - n) := by omega
          have hbase : (q ^ (2 * n))⁻¹ * q ^ (2 * j) = q ^ (2 * (j - n)) := by
            rw [hsub, pow_add, inv_mul_cancel_left₀ (pow_ne_zero _ hq0.ne')]
          rw [hbase, ← pow_mul, Real.norm_of_nonneg (pow_nonneg hq0.le _)]
          exact pow_le_pow_of_le_one hq0.le hq1.le (by
            have : 1 ≤ j - n := by omega
            nlinarith)
  have hQ0_b : Q 0 * b = 0 := by
    have hpow_ab : ∀ m : ℕ, a ^ m * b = ((q ^ (2 * m) : ℝ) : ℂ) • (b * a ^ m) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, mul_assoc, hab, Algebra.mul_smul_comm, ← mul_assoc, ih,
          Algebra.smul_mul_assoc, smul_smul, ← mul_assoc, pow_succ,
          show 2 * (m + 1) = 2 + 2 * m by omega, pow_add]
        congr 1; push_cast; ring
    have hl : Tendsto (fun m : ℕ => a ^ (m + 1) * b) atTop (nhds (Q 0 * b)) := by
      simpa [aSeq] using (haSeq_pow_tendsto 0).mul_const b
    have hr : Tendsto (fun m : ℕ => a ^ (m + 1) * b) atTop (nhds 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun m : ℕ => q ^ (2 * (m + 1)) * ‖b‖) atTop (nhds 0) := by
        have h1 : Tendsto (fun k : ℕ => (q ^ 2) ^ k) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q) (by nlinarith)
        simpa only [Function.comp_def, pow_mul,
          zero_mul] using (h1.comp (tendsto_add_atTop_nat 1)).mul_const ‖b‖
      refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) h0
      have hnorm_a : ‖a ^ (m + 1)‖ ≤ 1 := by
        have hc : a ^ (m + 1) = cfc (fun x : ℝ => x ^ (m + 1)) a := by
          rw [cfc_pow_id (R := ℝ) a (m + 1)]
        rw [hc]
        refine norm_cfc_le zero_le_one fun t ht => ?_
        rcases hspec t ht with rfl | ⟨k, rfl⟩
        · simp
        · rw [← pow_mul, Real.norm_of_nonneg (pow_nonneg hq0.le _)]
          exact pow_le_one₀ hq0.le hq1.le
      rw [sub_zero, hpow_ab, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hq0.le _)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0.le _)
      exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg b) hnorm_a)
    exact tendsto_nhds_unique hl hr
  have hQ_intertwine : ∀ n : ℕ, Q (n + 1) * b = b * Q n := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have haSeq_rel : aSeq (n + 1) * b = ((q ^ 2 : ℝ) : ℂ) • (b * aSeq n) := by
        have hsum : (∑ k ∈ range (n + 1), ((q ^ (2 * k) : ℝ) : ℂ) • Q k) * b = ((q ^ 2 : ℝ) : ℂ) •
              (b * ∑ k ∈ range n, ((q ^ (2 * k) : ℝ) : ℂ) • Q k) := by
          rw [sum_range_succ', add_mul, sum_mul, mul_sum, smul_sum]
          simp only [Nat.mul_zero, pow_zero, Complex.ofReal_one, one_smul, hQ0_b, add_zero,
            Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
          refine sum_congr rfl fun k hk => ?_
          rw [ih k (mem_range.mp hk)]
          congr 1
          rw [← Complex.ofReal_mul, ← pow_add, show 2 + 2 * k = 2 * (k + 1) by omega]
        simp only [aSeq, sub_mul, mul_sub, smul_sub, hsum, hab]; rw [Complex.ofReal_pow]
      have hpow_rel : ∀ m : ℕ, (((q ^ (2 * (n + 1)) : ℝ) : ℂ)⁻¹ • aSeq (n + 1)) ^ m * b =
            b * (((q ^ (2 * n) : ℝ) : ℂ)⁻¹ • aSeq n) ^ m := fun m => by
        have h1 : (((q ^ (2 * (n + 1)) : ℝ) : ℂ)⁻¹ • aSeq (n + 1)) * b =
            b * (((q ^ (2 * n) : ℝ) : ℂ)⁻¹ • aSeq n) := by
          rw [Algebra.smul_mul_assoc, haSeq_rel, smul_smul, Algebra.mul_smul_comm]
          congr 1
          rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, Complex.ofReal_mul, mul_inv,
            mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hq0.ne')),
            mul_one]
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, mul_assoc, h1, ← mul_assoc, ihm, mul_assoc, ← pow_succ]
      have hl := (haSeq_pow_tendsto (n + 1)).mul_const b
      have hr := (haSeq_pow_tendsto n).const_mul b
      simp_rw [hpow_rel] at hl
      exact tendsto_nhds_unique hl hr
  have ha_tendsto : Tendsto
      (fun N => ∑ n ∈ range N, ((q ^ (2 * n) : ℝ) : ℂ) • Q n)
      atTop (nhds a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hq2 : Tendsto (fun N : ℕ => q ^ (2 * N)) atTop (nhds 0) := by
      simpa [pow_mul] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q) (by nlinarith : q ^ 2 < 1)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hq2
    rw [norm_sub_rev, show a - ∑ n ∈ range N, ((q ^ (2 * n) : ℝ) : ℂ) • Q n = aSeq N
      from rfl, haSeq_cfc N]
    refine norm_cfc_le (pow_nonneg hq0.le _) fun t ht => ?_
    rw [haFn_spec N t ht]
    rcases hspec t ht with rfl | ⟨j, rfl⟩
    · simp [pow_nonneg hq0.le]
    · split_ifs with h
      · have hjN : N ≤ j := by
          by_contra hlt; exact h j (by omega) rfl
        rw [Real.norm_of_nonneg (pow_nonneg hq0.le _)]
        exact pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      · simp [pow_nonneg hq0.le]
  have hb_tendsto : Tendsto (fun N => ∑ n ∈ range N, b * Q n)
      atTop (nhds b) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hq1_lim : Tendsto (fun N : ℕ => q ^ (N + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp (tendsto_add_atTop_nat 1)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hq1_lim
    rw [norm_sub_rev]
    let rN : E := b * (1 - ∑ n ∈ range N, Q n)
    have hrN : b - ∑ n ∈ range N, b * Q n = rN := by
      simp [rN, mul_sub, mul_one, mul_sum]
    rw [hrN]
    let gN : ℝ → ℝ := fun x =>
      (1 - ∑ n ∈ range N, lch q n x) * (q ^ 2 * x - q ^ 4 * x ^ 2) *
      (1 - ∑ n ∈ range N, lch q n x)
    have hp_cont : Continuous (fun x => 1 - ∑ n ∈ range N, lch q n x) :=
      continuous_const.sub (continuous_finsetSum _ fun n _ => lc5 hq0 hq1 n)
    have hq_cont : Continuous (fun x : ℝ => q ^ 2 * x - q ^ 4 * x ^ 2) :=
      (continuous_const.mul continuous_id).sub (continuous_const.mul (continuous_id.pow 2))
    have hp_cfc : (1 : E) - ∑ n ∈ range N, Q n =
        cfc (fun x => 1 - ∑ n ∈ range N, lch q n x) a := by
      have hs : ∀ M : ℕ, ∑ n ∈ range M, Q n =
          cfc (fun x => ∑ n ∈ range M, lch q n x) a := fun M => by
        induction M with
        | zero => simp only [range_zero, sum_empty]; exact (cfc_zero ℝ a).symm
        | succ M ih =>
          simp only [sum_range_succ]
          rw [ih, ← cfc_add (hf :=
            (continuous_finsetSum _ fun n _ => lc5 hq0 hq1 n).continuousOn)
            (hg := htent_cont M)]
      have hone_cfc : (1 : E) = cfc (fun _ : ℝ => (1 : ℝ)) a := (cfc_one ℝ a).symm
      rw [hs N, hone_cfc, ← cfc_sub (fun _ : ℝ => (1 : ℝ))
        (fun x => ∑ n ∈ range N, lch q n x) a continuousOn_const
        (continuous_finsetSum _ fun n _ => lc5 hq0 hq1 n).continuousOn]
    have hq_cfc : ((q : ℂ) ^ 2) • a - ((q : ℂ) ^ 4) • a ^ 2 =
        cfc (fun x : ℝ => q ^ 2 * x - q ^ 4 * x ^ 2) a := by
      have ht1 : ((q : ℂ) ^ 2) • a = cfc (fun x : ℝ => q ^ 2 * x) a := by
        rw [← Complex.ofReal_pow, Complex.coe_smul,
          cfc_const_mul (q ^ 2) (fun x : ℝ => x) a continuousOn_id, cfc_id' ℝ a]
      have ht2 : ((q : ℂ) ^ 4) • a ^ 2 = cfc (fun x : ℝ => q ^ 4 * x ^ 2) a := by
        rw [← Complex.ofReal_pow, Complex.coe_smul, ← cfc_pow_id (R := ℝ) a 2,
          ← cfc_const_mul (q ^ 4) (fun x : ℝ => x ^ 2) a (continuous_id.pow 2).continuousOn]
      rw [ht1, ht2, ← cfc_sub (fun x : ℝ => q ^ 2 * x) (fun x : ℝ => q ^ 4 * x ^ 2) a
        (continuous_const.mul continuous_id).continuousOn
        (continuous_const.mul (continuous_id.pow 2)).continuousOn]
    have hsr : star rN * rN = cfc gN a := by
      have hsp : star ((1 : E) - ∑ n ∈ range N, Q n) = (1 : E) - ∑ n ∈ range N, Q n := by
        simp [star_sub, star_sum, hQ_star]
      have h1 : star rN * rN = (1 - ∑ n ∈ range N, Q n) * (star b * b) *
          (1 - ∑ n ∈ range N, Q n) := by
        simp [rN, star_mul, hsp, mul_assoc]
      rw [h1, hbsb, hp_cfc, hq_cfc, ← cfc_mul (fun x => 1 - ∑ n ∈ range N, lch q n x)
          (fun x : ℝ => q ^ 2 * x - q ^ 4 * x ^ 2) a hp_cont.continuousOn hq_cont.continuousOn,
        ← cfc_mul (fun x => (1 - ∑ n ∈ range N, lch q n x) * (q ^ 2 * x - q ^ 4 * x ^ 2))
          (fun x => 1 - ∑ n ∈ range N, lch q n x) a
          (hp_cont.mul hq_cont).continuousOn hp_cont.continuousOn]
    have hsq : ‖rN‖ ^ 2 ≤ (q ^ (N + 1)) ^ 2 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hsr]
      refine norm_cfc_le (sq_nonneg _) fun t ht => ?_
      simp only [gN]
      rcases hspec t ht with rfl | ⟨j, rfl⟩
      · simp [sq_nonneg]
      · by_cases hjN : j < N
        · have hs1 : ∑ n ∈ range N, lch q n (q ^ (2 * j)) = 1 := by
            rw [sum_eq_single j
              (fun n _ hnj => by rw [lcj hq0 hq1, if_neg (Ne.symm hnj)])
              (fun h => (h (mem_range.mpr hjN)).elim), lcj hq0 hq1, if_pos rfl]
          rw [hs1, sub_self, zero_mul, zero_mul, norm_zero]
          exact sq_nonneg _
        · have hs0 : ∑ n ∈ range N, lch q n (q ^ (2 * j)) = 0 :=
            sum_eq_zero fun n hn => by
              rw [lcj hq0 hq1, if_neg (by have := mem_range.mp hn; omega)]
          rw [hs0, sub_zero, one_mul, mul_one]
          have hval : q ^ 2 * q ^ (2 * j) - q ^ 4 * (q ^ (2 * j)) ^ 2 =
              q ^ (2 * (j + 1)) * (1 - q ^ (2 * (j + 1))) := by
            have h1 : q ^ 2 * q ^ (2 * j) = q ^ (2 * (j + 1)) := by
              rw [← pow_add]; congr 1; omega
            have h2 : q ^ 4 * (q ^ (2 * j)) ^ 2 = q ^ (2 * (j + 1)) * q ^ (2 * (j + 1)) := by
              rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
            rw [h1, h2]; ring
          rw [hval, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hq0.le _)
            (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)))]
          calc q ^ (2 * (j + 1)) * (1 - q ^ (2 * (j + 1)))
              ≤ q ^ (2 * (j + 1)) * 1 :=
                mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hq0.le (2 * (j + 1))])
                  (pow_nonneg hq0.le _)
            _ = q ^ (2 * (j + 1)) := mul_one _
            _ ≤ q ^ (2 * (N + 1)) := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
            _ = (q ^ (N + 1)) ^ 2 := by ring
    exact nonneg_le_nonneg_of_sq_le_sq (pow_nonneg hq0.le _) (by simpa [sq] using hsq)
  let V : ℕ → E := fun n => (lcg q n : ℂ)⁻¹ • (b * Q n)
  have hV_right : ∀ n, V n * Q n = V n := fun n => by
    simp [V, Algebra.smul_mul_assoc, mul_assoc, hQ_mul]
  have hV_left : ∀ n, Q (n + 1) * V n = V n := fun n => by
    show Q (n + 1) * ((lcg q n : ℂ)⁻¹ • (b * Q n)) = (lcg q n : ℂ)⁻¹ • (b * Q n)
    rw [Algebra.mul_smul_comm, ← mul_assoc, hQ_intertwine, mul_assoc, hQ_mul, if_pos rfl]
  have hQ_a2_Q : ∀ k, Q k * a ^ 2 * Q k = ((q ^ (2 * k) : ℝ) : ℂ) ^ 2 • Q k := fun k => by
    calc Q k * a ^ 2 * Q k = ((Q k * a) * a) * Q k := by simp only [sq, mul_assoc]
      _ = ((q ^ (2 * k) : ℝ) : ℂ) ^ 2 • Q k := by
          rw [hQ_mul_a, Algebra.smul_mul_assoc, hQ_mul_a, smul_smul, Algebra.smul_mul_assoc,
            hQ_mul, if_pos rfl, sq]
  have hQ_a_Q : ∀ k, Q k * a * Q k = ((q ^ (2 * k) : ℝ) : ℂ) • Q k := fun k => by
    rw [hQ_mul_a, Algebra.smul_mul_assoc, hQ_mul, if_pos rfl]
  have hVsV : ∀ n, star (V n) * V n = Q n := fun n => by
    have hc : ((lcg q n ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (lh5 hq0 hq1 n).ne')
    have hcs : star ((lcg q n : ℂ)⁻¹) = (lcg q n : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have hmid : Q n * star b * (b * Q n) = ((lcg q n ^ 2 : ℝ) : ℂ) • Q n := by
      have h1 : Q n * star b * (b * Q n) = Q n * (star b * b) * Q n := by simp only [mul_assoc]
      rw [h1, hbsb, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hQ_a_Q, hQ_a2_Q, smul_smul, smul_smul,
        ← sub_smul, lle hq0 hq1 n]
      congr 1; push_cast; rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; ring
    simp only [V, star_smul, hcs, star_mul, hQ_star, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, hmid]
    rw [← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, ← sq, inv_mul_cancel₀ hc, one_smul]
  have hVVs : ∀ n, V n * star (V n) = Q (n + 1) := fun n => by
    have hc : ((lcg q n ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (lh5 hq0 hq1 n).ne')
    have hcs : star ((lcg q n : ℂ)⁻¹) = (lcg q n : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    have hint_s : Q n * star b = star b * Q (n + 1) := by
      simpa [star_mul, hQ_star] using (congrArg star (hQ_intertwine n)).symm
    have hmid : b * Q n * (Q n * star b) = ((lcg q n ^ 2 : ℝ) : ℂ) • Q (n + 1) := by
      have h1 : b * Q n * (Q n * star b) = Q (n + 1) * (b * star b) * Q (n + 1) := by
        rw [← hQ_intertwine, hint_s]; simp only [mul_assoc]
      rw [h1, hbbs, mul_sub, sub_mul, hQ_a_Q, hQ_a2_Q, ← sub_smul, lle hq0 hq1 n]
      congr 1; push_cast; ring
    simp only [V, star_smul, hcs, star_mul, hQ_star, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, hmid]
    rw [← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, ← sq, inv_mul_cancel₀ hc, one_smul]
  let W : ℕ → E := fun n => Nat.rec (Q 0) (fun k wk => V k * wk) n
  have hW_props : ∀ n, Q n * W n = W n ∧ W n * star (W n) = Q n ∧ star (W n) * W n = Q 0 ∧
      W n * Q 0 = W n := fun n => by
    induction n with
    | zero =>
      change Q 0 * Q 0 = Q 0 ∧ Q 0 * star (Q 0) = Q 0 ∧ star (Q 0) * Q 0 = Q 0 ∧ Q 0 * Q 0 = Q 0
      simp [hQ_star, hQ_mul]
    | succ n ih =>
      rcases ih with ⟨h1, h2, h3, h4⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · show Q (n + 1) * (V n * W n) = V n * W n; rw [← mul_assoc, hV_left]
      · show V n * W n * star (V n * W n) = Q (n + 1)
        rw [star_mul, mul_assoc, ← mul_assoc (W n), h2, ← mul_assoc, hV_right, hVVs]
      · show star (V n * W n) * (V n * W n) = Q 0
        rw [star_mul, mul_assoc, ← mul_assoc (star (V n)), hVsV, h1, h3]
      · show V n * W n * Q 0 = V n * W n; rw [mul_assoc, h4]
  let F : ℕ → ℕ → E := fun i j => W i * star (W j)
  have hFstar : ∀ i j, star (F i j) = F j i := fun i j => by simp [F, star_mul]
  have hFmul : ∀ i j k l, F i j * F k l = if j = k then F i l else 0 := fun i j k l => by
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl]
      show W i * star (W j) * (W j * star (W l)) = W i * star (W l)
      rw [mul_assoc, ← mul_assoc (star (W j)), (hW_props j).2.2.1, ← mul_assoc, (hW_props i).2.2.2]
    · rw [if_neg hjk]
      have h0 : star (W j) * W k = 0 := by
        rw [← (hW_props j).1, ← (hW_props k).1, star_mul, hQ_star, mul_assoc,
          ← mul_assoc (Q j), hQ_mul, if_neg hjk, zero_mul, mul_zero]
      show W i * star (W j) * (W k * star (W l)) = 0
      rw [mul_assoc, ← mul_assoc (star (W j)), h0, zero_mul, mul_zero]
  have hF_diag : ∀ n, F n n = Q n := fun n => (hW_props n).2.1
  have hF_shift : ∀ n, (lcg q n : ℂ) • F (n + 1) n = b * Q n := fun n => by
    have h1 : F (n + 1) n = V n := by
      show V n * W n * star (W n) = V n
      rw [mul_assoc, (hW_props n).2.1, hV_right]
    rw [h1, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (lh5 hq0 hq1 n).ne'), one_smul]
  obtain ⟨ψ, hψu⟩ := lj5 F hFstar hFmul
  let uC : ℕ → ℕ → ↥CAlg := fun i j => ⟨lb i j, ⟨0, by rw [zero_smul, sub_zero]; exact lu i j⟩⟩
  have hψA : ψ (cA hq0 hq1) = a := by
    have ht : Tendsto
        (fun N => ∑ n ∈ range N, ((q ^ (2 * n) : ℝ) : ℂ) • uC n n)
        atTop (nhds (cA hq0 hq1)) := Metric.tendsto_atTop.mpr fun ε hε => by
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (lkg hq0 hq1) ε hε
      refine ⟨N₀, fun N hN => ?_⟩
      have hv : ((∑ n ∈ range N, ((q ^ (2 * n) : ℝ) : ℂ) • uC n n) : ↥CAlg).1 =
          ∑ n ∈ range N, ((q ^ (2 * n) : ℝ) : ℂ) • lb n n :=
        map_sum CAlg.subtype (fun n => ((q ^ (2 * n) : ℝ) : ℂ) • uC n n) (range N)
      change dist ((∑ n ∈ range N, ((q ^ (2 * n) : ℝ) : ℂ) • uC n n) : ↥CAlg).1
        (lg3 hq0 hq1) < ε
      rw [hv]; exact hN₀ N hN
    have hlim := (ld9 ψ).continuousAt.tendsto.comp ht
    have hstep : ∀ N, (ψ ∘ fun M => ∑ n ∈ range M, ((q ^ (2 * n) : ℝ) : ℂ) • uC n n) N =
        ∑ n ∈ range N, ((q ^ (2 * n) : ℝ) : ℂ) • Q n := fun N => by
      rw [Function.comp_apply, map_sum]; exact sum_congr rfl fun n _ => by rw [map_smul, hψu n n,
        hF_diag]
    rw [funext hstep] at hlim
    exact tendsto_nhds_unique hlim ha_tendsto
  have hψB : ψ (cB hq0 hq1) = b := by
    have ht : Tendsto
        (fun N => ∑ n ∈ range N, (lcg q n : ℂ) • uC (n + 1) n)
        atTop (nhds (cB hq0 hq1)) := Metric.tendsto_atTop.mpr fun ε hε => by
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (lkh hq0 hq1) ε hε
      refine ⟨N₀, fun N hN => ?_⟩
      have hv : ((∑ n ∈ range N, (lcg q n : ℂ) • uC (n + 1) n) : ↥CAlg).1 =
          ∑ n ∈ range N, (lcg q n : ℂ) • lb (n + 1) n :=
        map_sum CAlg.subtype (fun n => (lcg q n : ℂ) • uC (n + 1) n) (range N)
      change dist ((∑ n ∈ range N, (lcg q n : ℂ) • uC (n + 1) n) : ↥CAlg).1
        (lgi hq0 hq1) < ε
      rw [hv]; exact hN₀ N hN
    have hlim := (ld9 ψ).continuousAt.tendsto.comp ht
    have hstep : ∀ N, (ψ ∘ fun M => ∑ n ∈ range M, (lcg q n : ℂ) • uC (n + 1) n) N =
        ∑ n ∈ range N, b * Q n := fun N => by
      rw [Function.comp_apply, map_sum]; exact sum_congr rfl fun n _ => by rw [map_smul,
        hψu (n + 1) n, hF_shift]
    rw [funext hstep] at hlim
    exact tendsto_nhds_unique hlim hb_tendsto
  have hcomp : ψ.comp (iotaQ hq0 hq1) = φ := by
    have halg : (ψ.comp (iotaQ hq0 hq1)).toAlgHom = φ.toAlgHom := lfr
        (by change ψ (iotaQ hq0 hq1 (pA q)) = a; rw [lki, hψA])
        (by change ψ (iotaQ hq0 hq1 (pB q)) = b; rw [lhl, hψB])
        (by change ψ (iotaQ hq0 hq1 (pBs q)) = φ (pBs q)
            rw [show pBs q = star (pB q) from (lgl q).symm, map_star, map_star,
              map_star, lhl, hψB])
    exact StarAlgHom.ext fun x => DFunLike.congr_fun halg x
  refine ⟨ψ, hcomp, fun ψ' hψ' => StarAlgHom.ext fun S => ?_⟩
  have hcl_eq : IsClosed {T : ↥CAlg | ψ' T = ψ T} := isClosed_eq (ld9 ψ') (ld9 ψ)
  have hsub : Set.range (iotaQ hq0 hq1) ⊆ {T : ↥CAlg | ψ' T = ψ T} := by
    rintro _ ⟨x, rfl⟩
    exact (DFunLike.congr_fun hψ' x).trans (DFunLike.congr_fun hcomp x).symm
  exact closure_minimal hsub hcl_eq ((iotaQ_denseRange hq0 hq1).closure_eq.symm ▸ Set.mem_univ S)
end EnvelopingCStar
section CStarK0
def lad {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) : ℤ :=
  (Module.finrank ℂ (LinearMap.range (toLin' A)) : ℤ)
lemma lgm (M : ℕ) : lad (0 : Matrix (Fin M) (Fin M) ℂ) = 0 := by
  simp [lad]
lemma lkl (r : ℕ) : lad (1 : Matrix (Fin r) (Fin r) ℂ) = (r : ℤ) := by
  rw [lad, toLin'_one, LinearMap.range_id, finrank_top, Module.finrank_fin_fun]
lemma lhm {M₁ M₂ : ℕ} {A : Matrix (Fin M₁) (Fin M₁) ℂ}
    {B : Matrix (Fin M₂) (Fin M₂) ℂ}
    (f : ↥(LinearMap.range (toLin' A)) →ₗ[ℂ] ↥(LinearMap.range (toLin' B)))
    (hf : Function.Injective f) :
    lad A ≤ lad B :=
  Int.ofNat_le.mpr (LinearMap.finrank_le_finrank_of_injective hf)
lemma llw {M₁ M₂ : ℕ} {A : Matrix (Fin M₁) (Fin M₁) ℂ}
    {B : Matrix (Fin M₂) (Fin M₂) ℂ}
    (U : Matrix (Fin M₁) (Fin M₂) ℂ) (V : Matrix (Fin M₂) (Fin M₁) ℂ)
    (hA : A * A = A) (hB : B * B = B) (hUV : U * V = A) (hVU : V * U = B) :
    lad A = lad B := by
  have hle : ∀ {K₁ K₂ : ℕ} {E : Matrix (Fin K₁) (Fin K₁) ℂ} {F : Matrix (Fin K₂) (Fin K₂) ℂ}
      (P : Matrix (Fin K₁) (Fin K₂) ℂ) (Q : Matrix (Fin K₂) (Fin K₁) ℂ),
      E * E = E → F * F = F → P * Q = E → Q * P = F → lad E ≤ lad F :=
    fun {K₁ K₂ E F} P Q hE _ hPQ hQP => by
      let Q' := F * Q
      have hmem : ∀ x : LinearMap.range (toLin' E),
          toLin' Q' x.1 ∈ LinearMap.range (toLin' F) := fun x =>
        ⟨toLin' Q x.1, by change F.mulVec (Q.mulVec x.1) = (F * Q).mulVec x.1; rw [mulVec_mulVec]⟩
      let f : ↥(LinearMap.range (toLin' E)) →ₗ[ℂ]
          ↥(LinearMap.range (toLin' F)) :=
        { toFun := fun x => ⟨toLin' Q' x.1, hmem x⟩
          map_add' := fun x y => Subtype.ext (map_add (toLin' Q') x.1 y.1)
          map_smul' := fun c x => Subtype.ext ((toLin' Q').map_smul c x.1) }
      refine lhm f fun x y hxy => Subtype.ext <| by
        have hsub : x.1 - y.1 ∈ LinearMap.range (toLin' E) := (x - y).2
        rcases hsub with ⟨z, hz⟩
        have hfix : E.mulVec (x.1 - y.1) = x.1 - y.1 := by
          rw [← hz, toLin'_apply, mulVec_mulVec, hE]
        have h0 : Q'.mulVec (x.1 - y.1) = 0 := by
          have := congrArg Subtype.val hxy
          change Q'.mulVec x.1 = Q'.mulVec y.1 at this
          rw [mulVec_sub, this, sub_self]
        have hPQ' : P * Q' = E := by
          calc P * (F * Q) = P * ((Q * P) * Q) := by rw [hQP]
            _ = (P * Q) * (P * Q) := by simp only [Matrix.mul_assoc]
            _ = E := by rw [hPQ, hE]
        apply sub_eq_zero.mp
        calc x.1 - y.1 = E.mulVec (x.1 - y.1) := hfix.symm
          _ = (P * Q').mulVec (x.1 - y.1) := by rw [hPQ']
          _ = 0 := by rw [← mulVec_mulVec, h0, mulVec_zero]
  exact le_antisymm (hle U V hA hB hUV hVU) (hle V U hB hA hVU hUV)
lemma lif {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {M₁ M₂ : ℕ}
    (e₁ : Fin M₁ ≃ ι₁) (e₂ : Fin M₂ ≃ ι₂) (σ : ι₁ ≃ ι₂)
    (A : Matrix ι₁ ι₁ ℂ) :
    lad (A.submatrix e₁ e₁) = lad (A.submatrix (e₂.trans σ.symm) (e₂.trans σ.symm)) := by
  let τ : Fin M₁ ≃ Fin M₂ := (e₁.trans σ).trans e₂.symm
  let lin₁ := toLin' (A.submatrix e₁ e₁)
  let lin₂ := toLin' (A.submatrix (e₂.trans σ.symm) (e₂.trans σ.symm))
  have hmem : ∀ x : LinearMap.range lin₁, (fun j => x.1 (τ.symm j)) ∈ LinearMap.range lin₂ := by
    rintro ⟨_, ⟨v, rfl⟩⟩
    refine ⟨fun j => v (τ.symm j), funext fun j => ?_⟩
    simp only [lin₁, lin₂, toLin'_apply, mulVec, dotProduct, submatrix_apply]
    rw [← Equiv.sum_comp τ.symm (fun k => A (e₁ (τ.symm j)) (e₁ k) * v k)]
    exact sum_congr rfl fun k _ => by simp [τ]
  let f : ↥(LinearMap.range lin₁) →ₗ[ℂ] ↥(LinearMap.range lin₂) :=
    { toFun := fun x => ⟨fun j => x.1 (τ.symm j), hmem x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hbij : Function.Bijective f := ⟨fun x y h => Subtype.ext <| funext fun i => by
      have := congrFun (congrArg Subtype.val h) (τ i); simpa [f] using this,
     fun ⟨_, ⟨w, rfl⟩⟩ => ⟨⟨_, ⟨fun i => w (τ i), rfl⟩⟩, Subtype.ext <| funext fun j => by
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, lin₁, lin₂, toLin'_apply,
        mulVec, dotProduct, submatrix_apply]
      exact (sum_congr rfl fun i _ => by
        show A (e₁ (τ.symm j)) (e₁ i) * w (τ i) =
          A ((e₂.trans σ.symm) j) ((e₂.trans σ.symm) (τ i)) * w (τ i)
        simp [τ]).trans
        (Equiv.sum_comp τ (fun k => A ((e₂.trans σ.symm) j) ((e₂.trans σ.symm) k) * w k))⟩⟩
  simp only [lad, Int.ofNat_inj]
  exact LinearEquiv.finrank_eq (LinearEquiv.ofBijective f hbij)
lemma lfh {M₁ M₂ : ℕ} (A : Matrix (Fin M₁) (Fin M₁) ℂ)
    (B : Matrix (Fin M₂) (Fin M₂) ℂ) :
    lad ((fromBlocks A 0 0 B).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm) = lad A + lad B := by
  let C := (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let RA := LinearMap.range (toLin' A)
  let RB := LinearMap.range (toLin' B)
  let RC := LinearMap.range (toLin' C)
  let toSum : (↥RA × ↥RB) → (Fin (M₁ + M₂) → ℂ) := fun p k =>
    Sum.elim p.1.1 p.2.1 (finSumFinEquiv.symm k)
  have hmem : ∀ p : ↥RA × ↥RB, toSum p ∈ RC := by
    rintro ⟨⟨_, ⟨u, rfl⟩⟩, ⟨_, ⟨v, rfl⟩⟩⟩
    refine ⟨fun k => Sum.elim u v (finSumFinEquiv.symm k), funext fun k => ?_⟩
    simp only [C, toLin'_apply, mulVec, dotProduct, submatrix_apply, toSum]
    rw [← Equiv.sum_comp finSumFinEquiv (fun s =>
      fromBlocks A 0 0 B (finSumFinEquiv.symm k) (finSumFinEquiv.symm s) *
        Sum.elim u v (finSumFinEquiv.symm s))]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
    cases h : finSumFinEquiv.symm k <;> simp [fromBlocks, mulVec, dotProduct]
  let f : (↥RA × ↥RB) →ₗ[ℂ] ↥RC :=
    { toFun := fun p => ⟨toSum p, hmem p⟩
      map_add' := fun a b => Subtype.ext <| funext fun k => by
        change toSum (a + b) k = toSum a k + toSum b k
        simp only [toSum]; cases finSumFinEquiv.symm k <;> rfl
      map_smul' := fun c a => Subtype.ext <| funext fun k => by
        change toSum (c • a) k = c • toSum a k
        simp only [toSum]; cases finSumFinEquiv.symm k <;> rfl }
  have hinj : Function.Injective f := fun p q h => by
    apply Prod.ext <;> apply Subtype.ext <;> ext i
    · have := congrFun (congrArg Subtype.val h) (finSumFinEquiv (Sum.inl i))
      simpa [f, toSum] using this
    · have := congrFun (congrArg Subtype.val h) (finSumFinEquiv (Sum.inr i))
      simpa [f, toSum] using this
  have hsurj : Function.Surjective f := by
    rintro ⟨_, ⟨w, rfl⟩⟩
    let u : Fin M₁ → ℂ := fun i => w (finSumFinEquiv (Sum.inl i))
    let v : Fin M₂ → ℂ := fun j => w (finSumFinEquiv (Sum.inr j))
    refine ⟨(⟨_, ⟨u, rfl⟩⟩, ⟨_, ⟨v, rfl⟩⟩), Subtype.ext <| funext fun k => ?_⟩
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, toSum, C, toLin'_apply,
      mulVec, dotProduct, submatrix_apply]
    symm
    rw [← Equiv.sum_comp finSumFinEquiv (fun s =>
      fromBlocks A 0 0 B (finSumFinEquiv.symm k) (finSumFinEquiv.symm s) * w s)]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type]
    cases finSumFinEquiv.symm k <;> simp [fromBlocks, u, v, mulVec, dotProduct]
  have hfin : Module.finrank ℂ ↥RC = Module.finrank ℂ ↥RA + Module.finrank ℂ ↥RB := by
    rw [← LinearEquiv.finrank_eq (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩), Module.finrank_prod]
  show (Module.finrank ℂ ↥RC : ℤ) = (Module.finrank ℂ ↥RA : ℤ) + (Module.finrank ℂ ↥RB : ℤ)
  exact_mod_cast hfin
lemma lg8 (p : IdemMat ℂ) :
    IdemMvN p (l0 ℂ (Module.finrank ℂ (LinearMap.range (toLin' p.e)))) := by
  let R := LinearMap.range (toLin' p.e)
  let r := Module.finrank ℂ ↥R
  let b := Module.finBasis ℂ ↥R
  let u : Matrix (Fin p.n) (Fin r) ℂ := Matrix.of fun i j => (b j).1 i
  have hproj : ∀ x : Fin p.n → ℂ, p.e.mulVec x ∈ R := fun x => ⟨x, rfl⟩
  let v : Matrix (Fin r) (Fin p.n) ℂ := Matrix.of fun j k =>
    b.repr ⟨p.e.mulVec (Pi.single k 1), hproj _⟩ j
  have hfix : ∀ y : ↥R, p.e.mulVec y.1 = y.1 := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    change p.e.mulVec (p.e.mulVec x) = p.e.mulVec x
    rw [mulVec_mulVec, p.idem]
  have huv : u * v = p.e := Matrix.ext fun i k => by
    have hsum := b.sum_repr ⟨p.e.mulVec (Pi.single k 1), hproj _⟩
    have hi := congrFun (congrArg Subtype.val hsum) i
    let ev : ↥R →+ ℂ :=
      { toFun := fun y => y.1 i, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hval : (∑ j : Fin r, b.repr ⟨p.e.mulVec (Pi.single k 1), hproj _⟩ j • b j).1 i =
        ∑ j : Fin r, (b j).1 i * b.repr ⟨p.e.mulVec (Pi.single k 1), hproj _⟩ j := by
      have hs : (∑ j : Fin r, b.repr ⟨p.e.mulVec (Pi.single k 1), hproj _⟩ j • b j).1 i =
          ∑ j : Fin r, ev (b.repr ⟨p.e.mulVec (Pi.single k 1), hproj _⟩ j • b j) :=
        map_sum ev (fun j : Fin r => b.repr ⟨p.e.mulVec (Pi.single k 1), hproj _⟩ j • b j)
          univ
      rw [hs]; exact sum_congr rfl fun j _ => mul_comm _ _
    rw [hval] at hi
    simpa [u, v, mul_apply, mulVec, dotProduct, Pi.single_apply] using hi
  have hvu : v * u = 1 := Matrix.ext fun j l => by
    let gk : Fin p.n → ↥R := fun k => (b l).1 k • ⟨p.e.mulVec (Pi.single k 1), hproj _⟩
    have hlin : (∑ k : Fin p.n, gk k) = b l := Subtype.ext <| funext fun i => by
      let ev : ↥R →+ ℂ :=
        { toFun := fun y => y.1 i, map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hs : (∑ k : Fin p.n, gk k).1 i = ∑ k : Fin p.n, ev (gk k) := map_sum ev gk univ
      rw [hs]
      conv_rhs => rw [← hfix (b l)]
      change ∑ k : Fin p.n, (b l).1 k * p.e.mulVec (Pi.single k 1) i = p.e.mulVec (b l).1 i
      simp [mulVec, dotProduct, Pi.single_apply, mul_comm]
    have hrep : (b.repr (∑ k : Fin p.n, gk k)) j = (b.repr (b l)) j :=
      congrArg (fun y => b.repr y j) hlin
    rw [map_sum, finsetSum_apply, Module.Basis.repr_self, single_apply] at hrep
    simp only [gk, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      mul_comm ((b l).1 _)] at hrep
    rw [mul_apply, Matrix.one_apply]
    have hif : (if j = l then (1 : ℂ) else 0) = if l = j then 1 else 0 := by
      by_cases h : j = l <;> simp [h, eq_comm]
    rw [hif, ← hrep]; rfl
  exact ⟨u, v, huv, hvu⟩
def lb3 {B : Type} [NormedRing B] {m : ℕ} (A : Matrix (Fin m) (Fin m) B) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, ‖A i j‖
lemma lcr {B : Type} [NormedRing B] {m : ℕ} (A : Matrix (Fin m) (Fin m) B) :
    0 ≤ lb3 A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
lemma ljh {B : Type} [NormedRing B] {m : ℕ} (A : Matrix (Fin m) (Fin m) B)
    (i j : Fin m) : ‖A i j‖ ≤ lb3 A :=
  (Finset.single_le_sum (fun _ _ => norm_nonneg _) (mem_univ j)).trans
    (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (mem_univ i))
lemma llr {B : Type} [NormedRing B] {m : ℕ} (A : Matrix (Fin m) (Fin m) B) :
    lb3 (-A) = lb3 A := by simp [lb3]
lemma lg4 {B : Type} [NormedRing B] {m : ℕ} (A C : Matrix (Fin m) (Fin m) B) :
    lb3 (A + C) ≤ lb3 A + lb3 C := by
  simp only [lb3, ← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => norm_add_le _ _
lemma lkm {B : Type} [NormedRing B] {m : ℕ} (A C : Matrix (Fin m) (Fin m) B) :
    lb3 (A - C) ≤ lb3 A + lb3 C := by
  simpa [sub_eq_add_neg, llr] using lg4 A (-C)
lemma lh3 {B : Type} [NormedRing B] {m : ℕ} (A C : Matrix (Fin m) (Fin m) B) :
    lb3 (A * C) ≤ lb3 A * lb3 C := by
  calc ∑ i : Fin m, ∑ j : Fin m, ‖(A * C) i j‖
      ≤ ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, ‖A i k‖ * ‖C k j‖ :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => by
          rw [mul_apply]
          exact (norm_sum_le _ _).trans (sum_le_sum fun k _ => norm_mul_le _ _)
    _ = ∑ i : Fin m, ∑ k : Fin m, ‖A i k‖ * ∑ j : Fin m, ‖C k j‖ :=
        sum_congr rfl fun i _ => by
          rw [sum_comm]; exact sum_congr rfl fun k _ => (mul_sum _ _ _).symm
    _ ≤ ∑ i : Fin m, ∑ k : Fin m, ‖A i k‖ * lb3 C := sum_le_sum fun i _ => sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
              (mem_univ k)) (norm_nonneg _)
    _ = lb3 A * lb3 C := by simp [lb3, sum_mul]
lemma lig {B : Type} [NormedRing B] [CompleteSpace B] {m : ℕ}
    (X : Matrix (Fin m) (Fin m) B) (hX : lb3 X < 1) :
    ∃ Y : Matrix (Fin m) (Fin m) B, (1 - X) * Y = 1 ∧ Y * (1 - X) = 1 := by
  let r := lb3 X
  have hr0 : 0 ≤ r := lcr X
  have hpow : ∀ k : ℕ, 1 ≤ k → lb3 (X ^ k) ≤ r ^ k := fun k hk => by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp [r]
      · rw [pow_succ, pow_succ]
        exact (lh3 _ _).trans (mul_le_mul (ih (by omega)) le_rfl hr0 (pow_nonneg hr0 _))
  let S : ℕ → Matrix (Fin m) (Fin m) B := fun N => ∑ k ∈ range N, X ^ k
  have hconv : ∀ i j : Fin m, ∃ y : B, Tendsto (fun N => S N i j) atTop (nhds y) := fun i j => by
    refine cauchySeq_tendsto_of_complete ?_
    have hdist : ∀ N : ℕ, dist (S (N + 1) i j) (S (N + 1 + 1) i j) ≤ r * r ^ N := fun N => by
      rw [dist_comm, dist_eq_norm]
      have hsub : S (N + 2) i j - S (N + 1) i j = (X ^ (N + 1)) i j := by
        simp [S, sum_range_succ, Matrix.add_apply]
      rw [hsub, ← pow_succ']
      exact (ljh _ i j).trans (hpow (N + 1) (by omega))
    have hc := cauchySeq_of_le_geometric r r hX hdist
    rw [Metric.cauchySeq_iff] at hc ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hc ε hε
    refine ⟨N₀ + 1, fun a ha b hb => ?_⟩
    simpa [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega] using
      hN₀ (a - 1) (by omega) (b - 1) (by omega)
  choose Yf hYf using hconv
  let Y : Matrix (Fin m) (Fin m) B := Matrix.of fun i j => Yf i j
  have htend_pow : ∀ i j : Fin m,
      Tendsto (fun N => (1 - X ^ (N + 1) : Matrix (Fin m) (Fin m) B) i j)
        atTop (nhds ((1 : Matrix (Fin m) (Fin m) B) i j)) := fun i j => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hX).comp (tendsto_add_atTop_nat 1))
    have h : (1 - X ^ (N + 1) : Matrix (Fin m) (Fin m) B) i j -
        (1 : Matrix (Fin m) (Fin m) B) i j = -((X ^ (N + 1)) i j) := by simp
    rw [h, norm_neg]
    exact (ljh _ i j).trans (hpow (N + 1) (by omega))
  have htel1 : ∀ N, (1 - X) * S N = 1 - X ^ N := fun N => by
    induction N with
    | zero => simp [S]
    | succ N ih =>
      simp only [S, sum_range_succ, mul_add, sub_mul, one_mul, ← pow_succ'] at ih ⊢
      ext i j; have hij := congrFun (congrFun ih i) j
      simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢
      rw [hij]; abel
  have htel2 : ∀ N, S N * (1 - X) = 1 - X ^ N := fun N => by
    induction N with
    | zero => simp [S]
    | succ N ih =>
      simp only [S, sum_range_succ, add_mul, mul_sub, mul_one, ← pow_succ] at ih ⊢
      ext i j; have hij := congrFun (congrFun ih i) j
      simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢
      rw [show (∑ k ∈ range N, X ^ k) i j + (X ^ N) i j -
        (((∑ k ∈ range N, X ^ k) * X) i j + (X ^ (N + 1)) i j) =
        ((∑ k ∈ range N, X ^ k) i j - ((∑ k ∈ range N, X ^ k) * X) i j) +
          ((X ^ N) i j - (X ^ (N + 1)) i j) by abel, hij]; abel
  refine ⟨Y, Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩
  · have hl : Tendsto (fun N => ((1 - X) * S (N + 1)) i j)
        atTop (nhds (((1 - X) * Y) i j)) := by
      simp only [mul_apply, Y, of_apply]
      exact tendsto_finsetSum _ fun k _ =>
        ((hYf k j).comp (tendsto_add_atTop_nat 1)).const_mul _
    simp_rw [htel1] at hl
    exact tendsto_nhds_unique hl (htend_pow i j)
  · have hl : Tendsto (fun N => (S (N + 1) * (1 - X)) i j)
        atTop (nhds ((Y * (1 - X)) i j)) := by
      simp only [mul_apply, Y, of_apply]
      exact tendsto_finsetSum _ fun k _ =>
        ((hYf i k).comp (tendsto_add_atTop_nat 1)).mul_const _
    simp_rw [htel2] at hl
    exact tendsto_nhds_unique hl (htend_pow i j)
lemma lis {B : Type} [NormedRing B] [CompleteSpace B] {m : ℕ}
    (e f : Matrix (Fin m) (Fin m) B) (he : e * e = e) (hf : f * f = f)
    (hclose : lb3 (f - e) * (lb3 (1 : Matrix (Fin m) (Fin m) B) + 2 * lb3 e) < 1) :
    IdemMvN ⟨m, f, hf⟩ ⟨m, e, he⟩ := by
  let X : Matrix (Fin m) (Fin m) B := -(f - e) * (e + e - 1)
  have hX : lb3 X < 1 := by
    refine lt_of_le_of_lt ((lh3 _ _).trans ?_) hclose
    rw [llr]
    refine mul_le_mul_of_nonneg_left ?_ (lcr _)
    have hs1 := lkm (e + e) (1 : Matrix (Fin m) (Fin m) B)
    have hs2 := lg4 e e
    linarith
  obtain ⟨winv, hw1, hw2⟩ := lig X hX
  have hfw : f * (1 - X) = (1 - X) * e := by
    have hl : f * (1 - X) = f * e := by
      have hf2 : f * (f - e) = f - f * e := by rw [mul_sub, hf]
      calc f * (1 - X) = f + (f * (f - e)) * (e + e - 1) := by
            simp only [X, neg_mul, sub_neg_eq_add, mul_add, mul_one, Matrix.mul_assoc]
        _ = f * e := by
            rw [hf2, sub_mul, mul_sub, mul_add, mul_sub, mul_add, mul_one, mul_one,
              Matrix.mul_assoc, he]
            ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; abel
    have hr : (1 - X) * e = f * e := by
      have he2 : (e + e - 1) * e = e := by
        rw [sub_mul, add_mul, one_mul, he]; ext i j; simp [Matrix.add_apply, Matrix.sub_apply]
      calc (1 - X) * e = e + (f - e) * ((e + e - 1) * e) := by
            simp only [X, neg_mul, sub_neg_eq_add, add_mul, one_mul, Matrix.mul_assoc]
        _ = f * e := by
            rw [he2, sub_mul, he]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; abel
    rw [hl, hr]
  exact lha e f (1 - X) winv he hf hw1 hw2 hfw
lemma lih {M : ℕ} (x₀ : Matrix (Fin M) (Fin M) ℂ)
    (h1 : ‖la M (x₀ * x₀ - x₀)‖ ≤ 1 / 8)
    (h2 : 2 * (3 + 2 * ‖la M x₀‖) * ‖la M (x₀ * x₀ - x₀)‖ ≤ 1) :
    ∃ e : Matrix (Fin M) (Fin M) ℂ, e * e = e ∧ ‖la M (e - x₀)‖ ≤
        2 * (3 + 2 * ‖la M x₀‖) * ‖la M (x₀ * x₀ - x₀)‖ := by
  let δ₀ : ℝ := ‖la M (x₀ * x₀ - x₀)‖
  let K : ℝ := 3 + 2 * ‖la M x₀‖
  have hδ₀ : 0 ≤ δ₀ := norm_nonneg _
  have hK : 0 ≤ K := by positivity
  let step : Matrix (Fin M) (Fin M) ℂ → Matrix (Fin M) (Fin M) ℂ :=
    fun y => y + (1 - (2 : ℂ) • y) * (y * y - y)
  have hstep_def : ∀ y, (step y) * (step y) - step y =
        ((4 : ℂ) • (y * y - y) - (3 : ℂ) • 1) * ((y * y - y) * (y * y - y)) := fun y => by
    simp only [step, add_mul, mul_add, sub_mul, mul_sub, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, one_mul, Matrix.mul_assoc]
    norm_num
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  let x : ℕ → Matrix (Fin M) (Fin M) ℂ := fun k => Nat.rec x₀ (fun _ y => step y) k
  have hind : ∀ k : ℕ, ‖la M (x k * x k - x k)‖ ≤ (1 / 2 : ℝ) ^ k * δ₀ ∧
      ‖la M (x k - x₀)‖ ≤ 2 * K * δ₀ * (1 - (1 / 2 : ℝ) ^ k) := fun k => by
    induction k with
    | zero => simp [x, δ₀, laf]
    | succ k ih =>
      rcases ih with ⟨hdk, hxk⟩
      have hdk_le : ‖la M (x k * x k - x k)‖ ≤ 1 / 8 := by
        have hp : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        exact hdk.trans ((mul_le_of_le_one_left hδ₀ hp).trans h1)
      have hxk_norm : ‖la M (x k)‖ ≤ ‖la M x₀‖ + 1 := by
        have heq : la M (x k) = la M x₀ + la M (x k - x₀) := by
          rw [← lbn]; congr 1; abel
        have hle1 : 2 * K * δ₀ * (1 - (1 / 2 : ℝ) ^ k) ≤ 1 := by
          have : 1 - (1 / 2 : ℝ) ^ k ≤ 1 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) k]
          exact (mul_le_of_le_one_right (by positivity) this).trans h2
        rw [heq]; linarith [norm_add_le (la M x₀) (la M (x k - x₀))]
      have hstep_norm : ‖la M (x (k + 1) - x k)‖ ≤ K * ((1 / 2 : ℝ) ^ k * δ₀) := by
        have hdiff : x (k + 1) - x k = (1 - (2 : ℂ) • x k) * (x k * x k - x k) :=
          add_sub_cancel_left _ _
        rw [hdiff, laj, lba, ← lac, lcn]
        refine (norm_mul_le _ _).trans (mul_le_mul ?_ hdk (norm_nonneg _) hK)
        have h12 : ‖(2 : ℂ) • la M (x k)‖ = 2 * ‖la M (x k)‖ := by
          rw [norm_smul]; norm_num
        linarith [norm_sub_le (ld M) ((2 : ℂ) • la M (x k)), lcb M]
      refine ⟨?_, ?_⟩
      · change ‖la M (step (x k) * step (x k) - step (x k))‖ ≤ _
        rw [hstep_def, laj, laj, lba, lcn, lcn, ← lac]
        let dB := la M (x k * x k - x k)
        have hfac : ‖(4 : ℂ) • dB - (3 : ℂ) • ld M‖ ≤ 4 := by
          have h4 : ‖(4 : ℂ) • dB‖ = 4 * ‖dB‖ := by rw [norm_smul]; norm_num
          have h3 : ‖(3 : ℂ) • ld M‖ = 3 * ‖ld M‖ := by rw [norm_smul]; norm_num
          linarith [norm_sub_le ((4 : ℂ) • dB) ((3 : ℂ) • ld M), lcb M, hdk_le]
        have hprod : ‖((4 : ℂ) • dB - (3 : ℂ) • ld M) * (dB * dB)‖ ≤ (1 / 2 : ℝ) * ‖dB‖ := by
          calc ‖((4 : ℂ) • dB - (3 : ℂ) • ld M) * (dB * dB)‖
              ≤ ‖(4 : ℂ) • dB - (3 : ℂ) • ld M‖ * ‖dB * dB‖ := norm_mul_le _ _
            _ ≤ 4 * (‖dB‖ * ‖dB‖) := mul_le_mul hfac (norm_mul_le _ _) (norm_nonneg _) (by norm_num)
            _ = (4 * ‖dB‖) * ‖dB‖ := by ring
            _ ≤ (1 / 2 : ℝ) * ‖dB‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        refine hprod.trans ?_
        rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left hdk (by norm_num)
      · have hsplit : la M (x (k + 1) - x₀) =
            la M (x k - x₀) + la M (x (k + 1) - x k) := by
          rw [← lbn]; congr 1; abel
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        calc ‖la M (x k - x₀)‖ + ‖la M (x (k + 1) - x k)‖
            ≤ 2 * K * δ₀ * (1 - (1 / 2 : ℝ) ^ k) + K * ((1 / 2 : ℝ) ^ k * δ₀) :=
              add_le_add hxk hstep_norm
          _ = 2 * K * δ₀ * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by ring
  have hcau : CauchySeq (fun k => la M (x k)) :=
    cauchySeq_of_le_geometric (1 / 2) (K * δ₀) (by norm_num) fun k => by
      rw [dist_comm, dist_eq_norm, ← lba]
      have hdiff : x (k + 1) - x k = (1 - (2 : ℂ) • x k) * (x k * x k - x k) :=
        add_sub_cancel_left _ _
      rw [hdiff, laj, lba, ← lac, lcn]
      have hxk := (hind k).2
      have hxk_norm : ‖la M (x k)‖ ≤ ‖la M x₀‖ + 1 := by
        have heq : la M (x k) = la M x₀ + la M (x k - x₀) := by
          rw [← lbn]; congr 1; abel
        have hle1 : 2 * K * δ₀ * (1 - (1 / 2 : ℝ) ^ k) ≤ 1 := by
          have : 1 - (1 / 2 : ℝ) ^ k ≤ 1 := by
            linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
          exact (mul_le_of_le_one_right (by positivity) this).trans h2
        rw [heq]; linarith [norm_add_le (la M x₀) (la M (x k - x₀))]
      have h12 : ‖(2 : ℂ) • la M (x k)‖ = 2 * ‖la M (x k)‖ := by
        rw [norm_smul]; norm_num
      have hfac : ‖ld M - (2 : ℂ) • la M (x k)‖ ≤ K := by
        linarith [norm_sub_le (ld M) ((2 : ℂ) • la M (x k)), lcb M]
      calc ‖(ld M - (2 : ℂ) • la M (x k)) * la M (x k * x k - x k)‖
          ≤ K * ((1 / 2 : ℝ) ^ k * δ₀) :=
            (norm_mul_le _ _).trans (mul_le_mul hfac (hind k).1 (norm_nonneg _) hK)
        _ = K * δ₀ * (1 / 2 : ℝ) ^ k := by ring
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hcau
  let e : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun i j => (T (law j.1) : ℕ → ℂ) i.1
  have hTe : T = la M e := by
    have hcomp : ld M * T * ld M = T := by
      refine tendsto_nhds_unique
        (((hT.const_mul (ld M)).mul_const (ld M))) ?_
      convert hT using 1; ext k
      rw [lay le_rfl, lar le_rfl]
    rw [← hcomp, ls]
  rw [hTe] at hT
  have he_idem : e * e = e := by
    apply lcl M
    apply sub_eq_zero.mp
    rw [laj]
    have hl : Tendsto (fun k => la M (x k * x k - x k)) atTop
        (nhds (la M e * la M e - la M e)) := by
      simp_rw [lba, laj]
      exact (hT.mul hT).sub hT
    have hr : Tendsto (fun k => la M (x k * x k - x k))
        atTop (nhds 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => by simpa using (hind k).1) ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const δ₀
    exact tendsto_nhds_unique hl hr
  have he_dist : ‖la M (e - x₀)‖ ≤ 2 * K * δ₀ := by
    rw [lba]
    refine le_of_tendsto (hT.sub_const (la M x₀)).norm
      (Eventually.of_forall fun k => ?_)
    rw [← lba]
    refine (hind k).2.trans (mul_le_of_le_one_right (by positivity) ?_)
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  exact ⟨e, he_idem, he_dist⟩
def l8 {n₁ n₂ N : ℕ}
    (X : Matrix (Fin n₁) (Fin n₂) (Matrix (Fin N) (Fin N) ℂ)) :
    Matrix (Fin (n₁ * N)) (Fin (n₂ * N)) ℂ :=
  Matrix.of fun p q =>
    X (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1
      (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2
def lw {n₁ n₂ N : ℕ}
    (E : Matrix (Fin (n₁ * N)) (Fin (n₂ * N)) ℂ) :
    Matrix (Fin n₁) (Fin n₂) (Matrix (Fin N) (Fin N) ℂ) :=
  Matrix.of fun i j => Matrix.of fun a b =>
    E (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b))
lemma lji {n₁ n₂ N : ℕ} (E : Matrix (Fin (n₁ * N)) (Fin (n₂ * N)) ℂ) :
    l8 (lw E) = E := by
  ext p q; simp only [l8, lw, of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
lemma leu {n₁ n₂ N : ℕ} (X : Matrix (Fin n₁) (Fin n₂) (Matrix (Fin N) (Fin N) ℂ)) :
    lw (l8 X) = X := by
  ext i j a b; simp only [l8, lw, of_apply, Equiv.symm_apply_apply]
lemma ld2 {n₁ n₂ n₃ N : ℕ}
    (X : Matrix (Fin n₁) (Fin n₂) (Matrix (Fin N) (Fin N) ℂ))
    (Y : Matrix (Fin n₂) (Fin n₃) (Matrix (Fin N) (Fin N) ℂ)) :
    l8 (X * Y) = l8 X * l8 Y := by
  ext p q
  simp only [l8, of_apply, mul_apply, Matrix.sum_apply]
  have h1 := Equiv.sum_comp finProdFinEquiv (fun r : Fin (n₂ * N) =>
    X (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm r).1
      (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm r).2 *
    Y (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm q).1
      (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm q).2)
  rw [← h1, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
lemma ljv {n₁ n₂ N : ℕ}
    (X Y : Matrix (Fin n₁) (Fin n₂) (Matrix (Fin N) (Fin N) ℂ)) :
    l8 (X - Y) = l8 X - l8 Y := by
  ext p q; simp [l8]
lemma lk5 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (f g : Fin N → ℕ)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ‖∑ a : Fin N, ∑ b : Fin N, A a b • lb (f a) (g b)‖ ≤ ‖la N A‖ := by
  let Uf : BH := ∑ a : Fin N, lb (f a) a.1
  let Vg : BH := ∑ b : Fin N, lb b.1 (g b)
  have heq : (∑ a : Fin N, ∑ b : Fin N, A a b • lb (f a) (g b)) = Uf * la N A * Vg := by
    have hterm : ∀ x y : Fin N,
        Uf * (A x y • lb x.1 y.1) * Vg = A x y • lb (f x) (g y) := fun x y => by
      have h1 : Uf * (A x y • lb x.1 y.1) = A x y • lb (f x) y.1 := by
        simp only [Uf, sum_mul, Algebra.mul_smul_comm, la8]
        rw [sum_eq_single x (fun i _ hix => by simp [Fin.val_ne_of_ne hix])
          (fun h => (h (mem_univ x)).elim), if_pos rfl]
      rw [h1]; simp only [Vg, mul_sum, Algebra.smul_mul_assoc, la8]
      rw [sum_eq_single y (fun j _ hjy => by simp [Fin.val_ne_of_ne (Ne.symm hjy)])
        (fun h => (h (mem_univ y)).elim), if_pos rfl]
    symm
    simp only [la, mul_sum, sum_mul, hterm]
  have hVg : ‖Vg‖ ≤ 1 := by
    have hsq : ‖star Vg * Vg‖ ≤ 1 := by
      have hproj : star Vg * Vg = leh (fun k => if k ∈ univ.image g then 1 else 0) zero_le_one
            (fun k => by split_ifs <;> simp) := by
        simp only [Vg, star_sum, le8, sum_mul, mul_sum, la8]
        have hs : (∑ x : Fin N, ∑ i : Fin N, if i.1 = x.1 then lb (g i) (g x) else 0) =
            ∑ x : Fin N, lb (g x) (g x) :=
          sum_congr rfl fun x _ => by simp [Fin.val_inj]
        rw [hs]
        refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun k => ?_
        let ev : BH →+ ℂ :=
          { toFun := fun T => (T x : ℕ → ℂ) k, map_zero' := rfl, map_add' := fun _ _ => rfl }
        have hms : ((∑ i : Fin N, lb (g i) (g i)) x : ℕ → ℂ) k =
            ∑ i : Fin N, (lb (g i) (g i) x : ℕ → ℂ) k := map_sum ev _ univ
        rw [hms, la0]
        by_cases hk : k ∈ univ.image g
        · obtain ⟨i₀, _, rfl⟩ := mem_image.mp hk
          rw [if_pos hk, one_mul, sum_eq_single i₀
            (fun i _ hi => by simp [l3, hg.ne hi.symm])
            (fun h => (h (mem_univ _)).elim)]
          simp [l3]
        · rw [if_neg hk, zero_mul]
          refine sum_eq_zero fun i _ => ?_
          have hne : k ≠ g i := fun h => hk (mem_image.mpr ⟨i, mem_univ _, h.symm⟩)
          simp [l3, hne]
      rw [hproj]; exact ldz _ _ _
    have h2 : ‖Vg‖ * ‖Vg‖ ≤ 1 := CStarRing.norm_star_mul_self (x := Vg) ▸ hsq
    nlinarith [norm_nonneg Vg]
  have hUf : ‖Uf‖ ≤ 1 := by
    have hsq : ‖Uf * star Uf‖ ≤ 1 := by
      have hproj : Uf * star Uf = leh (fun k => if k ∈ univ.image f then 1 else 0) zero_le_one
            (fun k => by split_ifs <;> simp) := by
        simp only [Uf, star_sum, le8, sum_mul, mul_sum, la8]
        have hs : (∑ x : Fin N, ∑ i : Fin N, if i.1 = x.1 then lb (f i) (f x) else 0) =
            ∑ x : Fin N, lb (f x) (f x) :=
          sum_congr rfl fun x _ => by simp [Fin.val_inj]
        rw [hs]
        refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun k => ?_
        let ev : BH →+ ℂ :=
          { toFun := fun T => (T x : ℕ → ℂ) k, map_zero' := rfl, map_add' := fun _ _ => rfl }
        have hms : ((∑ i : Fin N, lb (f i) (f i)) x : ℕ → ℂ) k =
            ∑ i : Fin N, (lb (f i) (f i) x : ℕ → ℂ) k := map_sum ev _ univ
        rw [hms, la0]
        by_cases hk : k ∈ univ.image f
        · obtain ⟨i₀, _, rfl⟩ := mem_image.mp hk
          rw [if_pos hk, one_mul, sum_eq_single i₀
            (fun i _ hi => by simp [l3, hf.ne hi.symm])
            (fun h => (h (mem_univ _)).elim)]
          simp [l3]
        · rw [if_neg hk, zero_mul]
          refine sum_eq_zero fun i _ => ?_
          have hne : k ≠ f i := fun h => hk (mem_image.mpr ⟨i, mem_univ _, h.symm⟩)
          simp [l3, hne]
      rw [hproj]; exact ldz _ _ _
    have h2 : ‖Uf‖ * ‖Uf‖ ≤ 1 := CStarRing.norm_self_mul_star (x := Uf) ▸ hsq
    nlinarith [norm_nonneg Uf]
  rw [heq]
  calc ‖Uf * la N A * Vg‖
      ≤ ‖Uf * la N A‖ * ‖Vg‖ := norm_mul_le _ _
    _ ≤ ‖Uf * la N A‖ := mul_le_of_le_one_right (norm_nonneg _) hVg
    _ ≤ ‖Uf‖ * ‖la N A‖ := norm_mul_le _ _
    _ ≤ ‖la N A‖ := mul_le_of_le_one_left (norm_nonneg _) hUf
lemma lg5 {n N : ℕ}
    (X : Matrix (Fin n) (Fin n) (Matrix (Fin N) (Fin N) ℂ)) :
    ‖la (n * N) (l8 X)‖ ≤
      ∑ i : Fin n, ∑ j : Fin n, ‖la N (X i j)‖ := by
  have heq : la (n * N) (l8 X) = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin N, ∑ b : Fin N,
        X i j a b • lb (finProdFinEquiv (i, a)).1 (finProdFinEquiv (j, b)).1 := by
    unfold la
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    calc ∑ a : Fin N, ∑ q : Fin (n * N),
            l8 X (finProdFinEquiv (i, a)) q •
              lb (finProdFinEquiv (i, a)).1 q.1
        = ∑ a : Fin N, ∑ j : Fin n, ∑ b : Fin N,
            X i j a b • lb (finProdFinEquiv (i, a)).1 (finProdFinEquiv (j, b)).1 :=
          sum_congr rfl fun a _ => by
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
            exact sum_congr rfl fun j _ => sum_congr rfl fun b _ => by
              simp only [l8, of_apply, Equiv.symm_apply_apply]
      _ = _ := sum_comm
  rw [heq]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun j _ =>
      lk5 (X i j) _ _
        (fun a₁ a₂ h => by
          have := finProdFinEquiv.injective (Fin.ext h); exact (Prod.mk.inj this).2)
        (fun b₁ b₂ h => by
          have := finProdFinEquiv.injective (Fin.ext h); exact (Prod.mk.inj this).2)))
lemma ljr {n N : ℕ}
    (E : Matrix (Fin (n * N)) (Fin (n * N)) ℂ) (i j : Fin n) :
    ‖la N (lw E i j)‖ ≤ ‖la (n * N) E‖ := by
  let Ui : BH := ∑ a : Fin N, lb a.1 (finProdFinEquiv (i, a)).1
  let Vj : BH := ∑ b : Fin N, lb (finProdFinEquiv (j, b)).1 b.1
  have heq : la N (lw E i j) = Ui * la (n * N) E * Vj := by
    simp only [Ui, Vj, la, lw, of_apply, sum_mul, mul_sum,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sum, la8]
    symm
    have hinner : ∀ (p q : Fin (n * N)) (b : Fin N),
        (∑ a : Fin N, (if (finProdFinEquiv (i, a)).1 = p.1 then lb a.1 q.1 else 0) *
          lb (finProdFinEquiv (j, b)).1 b.1) =
        ∑ a : Fin N, if p = finProdFinEquiv (i, a) ∧ q = finProdFinEquiv (j, b) then
          lb a.1 b.1 else 0 := fun p q b =>
      sum_congr rfl fun a _ => by
        by_cases h1 : p = finProdFinEquiv (i, a)
        · subst h1; simp only [if_true, true_and, la8, Fin.val_inj]
        · rw [if_neg (Fin.val_ne_of_ne (Ne.symm h1)), zero_mul, if_neg (fun h => h1 h.1)]
    have hstep : ∀ b : Fin N, (∑ p : Fin (n * N), ∑ q : Fin (n * N), ∑ a : Fin N,
          E p q • ((if (finProdFinEquiv (i, a)).1 = p.1 then lb a.1 q.1 else (0 : BH)) *
            lb (finProdFinEquiv (j, b)).1 b.1)) =
        ∑ a : Fin N, E (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) • lb a.1 b.1 :=
      fun b => by
        have h1 : ∀ p : Fin (n * N), (∑ q : Fin (n * N), ∑ a : Fin N,
              E p q • ((if (finProdFinEquiv (i, a)).1 = p.1 then lb a.1 q.1 else (0 : BH)) *
                lb (finProdFinEquiv (j, b)).1 b.1)) =
            ∑ a : Fin N, if p = finProdFinEquiv (i, a) then
              E p (finProdFinEquiv (j, b)) • lb a.1 b.1 else 0 := fun p => by
          have h1a : (∑ q : Fin (n * N), ∑ a : Fin N,
              E p q • ((if (finProdFinEquiv (i, a)).1 = p.1 then lb a.1 q.1 else (0 : BH)) *
                lb (finProdFinEquiv (j, b)).1 b.1)) =
              ∑ q : Fin (n * N), ∑ a : Fin N,
                E p q • (if p = finProdFinEquiv (i, a) ∧ q = finProdFinEquiv (j, b) then
                  lb a.1 b.1 else 0) :=
            sum_congr rfl fun q _ => by
              rw [← smul_sum, hinner p q b, smul_sum]
          rw [h1a, sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_eq_single (finProdFinEquiv (j, b))
            (fun q _ hq => by simp [hq]) (fun h => (h (mem_univ _)).elim)]
          by_cases hp : p = finProdFinEquiv (i, a) <;> simp [hp]
        simp_rw [h1]; rw [sum_comm]
        exact sum_congr rfl fun a _ => by simp
    exact (sum_congr rfl fun b _ => hstep b).trans sum_comm
  have hVj : ‖Vj‖ ≤ 1 := by
    have hproj : star Vj * Vj = ld N := by
      simp only [Vj, star_sum, le8, sum_mul, mul_sum, la8]
      rw [ld, ← Fin.sum_univ_eq_sum_range (fun b => lb b b) N]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_eq_single b (fun c _ hcb => if_neg fun h =>
          hcb (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext h))).2)
        (fun h => (h (mem_univ _)).elim), if_pos rfl]
    have hsq : ‖Vj‖ * ‖Vj‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, hproj]; exact lcb N
    nlinarith [norm_nonneg Vj]
  have hUi : ‖Ui‖ ≤ 1 := by
    have hproj : Ui * star Ui = ld N := by
      simp only [Ui, star_sum, le8, sum_mul, mul_sum, la8]
      rw [ld, ← Fin.sum_univ_eq_sum_range (fun a => lb a a) N]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_eq_single a (fun c _ hca => if_neg fun h =>
          hca (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext h))).2)
        (fun h => (h (mem_univ _)).elim), if_pos rfl]
    have hsq : ‖Ui‖ * ‖Ui‖ ≤ 1 := by
      rw [← CStarRing.norm_self_mul_star, hproj]; exact lcb N
    nlinarith [norm_nonneg Ui]
  rw [heq]
  calc ‖Ui * la (n * N) E * Vj‖
      ≤ ‖Ui * la (n * N) E‖ * ‖Vj‖ := norm_mul_le _ _
    _ ≤ ‖Ui * la (n * N) E‖ := mul_le_of_le_one_right (norm_nonneg _) hVj
    _ ≤ ‖Ui‖ * ‖la (n * N) E‖ := norm_mul_le _ _
    _ ≤ ‖la (n * N) E‖ := mul_le_of_le_one_left (norm_nonneg _) hUi
def la6 (N : ℕ) (T : BH) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b : Fin N => (T (law b.1) : ℕ → ℂ) a.1
def li (N : ℕ) (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) : ↥CAlg := ⟨c • (1 - ld N) + la N A, ⟨c, by
    rw [show c • (1 - ld N) + la N A - c • (1 : BH) =
      la N A - c • ld N by rw [smul_sub]; abel, lac]
    exact lic (lz N A) (lat c (lz N 1))⟩⟩
lemma lj6 (N : ℕ) (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    l7 (li N c A) = c :=
  ld1 (lr _) (by
    change c • (1 - ld N) + la N A - c • (1 : BH) ∈ KSet
    rw [smul_sub, show c • (1 : BH) - c • ld N + la N A - c • 1 =
      la N A - c • ld N by abel, lac]
    exact lic (lz N A) (lat c (lz N 1)))
lemma ld8 (N : ℕ) (c₁ c₂ : ℂ) (A₁ A₂ : Matrix (Fin N) (Fin N) ℂ) :
    li N c₁ A₁ * li N c₂ A₂ = li N (c₁ * c₂) (A₁ * A₂) := Subtype.ext <| by
  have h1 : (1 - ld N) * (1 - ld N) = 1 - ld N := by
    simp [mul_sub, sub_mul, lak]
  have h2 : ∀ A, (1 - ld N) * la N A = 0 := fun A => by
    rw [sub_mul, one_mul, lay le_rfl, sub_self]
  have h3 : ∀ A, la N A * (1 - ld N) = 0 := fun A => by
    rw [mul_sub, mul_one, lar le_rfl, sub_self]
  change (c₁ • (1 - ld N) + la N A₁) * (c₂ • (1 - ld N) + la N A₂) =
    (c₁ * c₂) • (1 - ld N) + la N (A₁ * A₂)
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    h1, h2, h3, smul_zero, add_zero, zero_add, laj, mul_comm c₂ c₁]
def lb4 (N : ℕ) (p : IdemMat ↥CAlg) : Prop := ∀ i j : Fin p.n, p.e i j =
    li N (l7 (p.e i j)) (la6 N (p.e i j).1)
def la1 (N : ℕ) (p : IdemMat ↥CAlg) : Matrix (Fin (p.n * N)) (Fin (p.n * N)) ℂ :=
  l8 (Matrix.of fun i j : Fin p.n => la6 N (p.e i j).1)
lemma ldo (p : IdemMat ↥CAlg) :
    p.e.map l7 * p.e.map l7 = p.e.map l7 := by
  ext i j
  have h := congrArg l7 (congrFun (congrFun p.idem i) j)
  simpa [mul_apply, map_sum, map_mul] using h
lemma lgu {N : ℕ} {p : IdemMat ↥CAlg} (hp : lb4 N p) :
    la1 N p * la1 N p = la1 N p := by
  unfold la1
  rw [← ld2]
  congr 1
  ext i j : 1
  apply lcl N
  have hij := congrArg Subtype.val (congrFun (congrFun p.idem i) j)
  have hmul : (ld N) * ((p.e * p.e) i j).1 * (ld N) =
      la N ((Matrix.of (fun a b => la6 N (p.e a b).1) *
        Matrix.of (fun a b => la6 N (p.e a b).1)) i j) := by
    have hsum : ((p.e * p.e) i j).1 = (p.e.map l7 * p.e.map l7) i j • (1 - ld N) +
          ∑ k : Fin p.n, la N (la6 N (p.e i k).1 * la6 N (p.e k j).1) := by
      have hterm : ∀ k : Fin p.n, p.e i k * p.e k j = li N (l7 (p.e i k) * l7 (p.e k j))
            (la6 N (p.e i k).1 * la6 N (p.e k j).1) := fun k => by
        conv_lhs => rw [hp i k, hp k j]
        exact ld8 N _ _ _ _
      simp only [mul_apply, hterm]
      change (CAlg.subtype (∑ k, li N _ _)) = _
      simp [map_sum, li, sum_add_distrib, sum_smul]
    have horth : ld N * (1 - ld N) = 0 := by simp [mul_sub, lak]
    rw [hsum, mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, horth,
      zero_mul, smul_zero, zero_add, mul_sum, sum_mul]
    simp only [mul_apply, of_apply, lay le_rfl, lar le_rfl]
    clear hsum hij
    induction (univ : Finset (Fin p.n)) using Finset.induction_on with
    | empty => simp [laf]
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, lbn, ih]
  rw [← hmul, hij, ls]; rfl
lemma lev {N M : ℕ} (h : N ≤ M) {p : IdemMat ↥CAlg} (hp : lb4 N p) :
    lb4 M p := fun i j => Subtype.ext <| by
  have hij := congrArg Subtype.val (hp i j)
  have hsplit : (1 - ld N) = (1 - ld M) + ld M * (1 - ld N) * ld M := by
    have h1 : ld M * ld N = ld N := by rw [lak, min_eq_right h]
    have h2 : ld N * ld M = ld N := by rw [lak, min_eq_left h]
    have h3 : ld M * ld M = ld M := by rw [lak, min_self]
    simp only [mul_sub, sub_mul, mul_one, h1, h2, h3]; abel
  have hcomp : ld M * (p.e i j).1 * ld M = l7 (p.e i j) • (ld M * (1 - ld N) * ld M) +
        la N (la6 N (p.e i j).1) := by
    conv_lhs => rw [hij]
    simp [li, mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, lay h, lar h]
  show (p.e i j).1 = l7 (p.e i j) • (1 - ld M) + la M (la6 M (p.e i j).1)
  rw [la6, ← ls M (p.e i j).1, hcomp]
  conv_lhs => rw [hij]
  change l7 (p.e i j) • (1 - ld N) + la N (la6 N (p.e i j).1) = _
  conv_lhs => rw [hsplit]
  rw [smul_add, add_assoc]
lemma ljs (N : ℕ) {p : IdemMat ↥CAlg} (hp : lb4 N p) :
    lad (la1 (N + 1) p) = lad (la1 N p) + lad (p.e.map l7) := by
  let σ : Fin p.n × Fin (N + 1) ≃ (Fin p.n × Fin N) ⊕ Fin p.n :=
    { toFun := fun ⟨i, a⟩ =>
        if ha : a.1 < N then Sum.inl (i, ⟨a.1, ha⟩) else Sum.inr i
      invFun := Sum.elim (fun ⟨i, a⟩ => (i, a.castSucc)) (fun i => (i, Fin.last N))
      left_inv := fun ⟨i, a⟩ => by
        by_cases ha : a.1 < N
        · simp [ha]
        · have : a = Fin.last N := Fin.ext (by have := a.2; show a.1 = N; omega)
          subst this; simp
      right_inv := fun s => by
        cases s with
        | inl x => simp [x.2.2]
        | inr i => simp }
  let A1 : Matrix (Fin p.n × Fin (N + 1)) (Fin p.n × Fin (N + 1)) ℂ :=
    Matrix.of fun x y => la6 (N + 1) (p.e x.1 y.1).1 x.2 y.2
  have hA1_entry : ∀ (i j : Fin p.n) (a b : Fin (N + 1)), la6 (N + 1) (p.e i j).1 a b =
        if ha : a.1 < N then
          if hb : b.1 < N then la6 N (p.e i j).1 ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0
        else if b.1 < N then 0 else l7 (p.e i j) := fun i j a b => by
    have hij := congrArg (fun T : BH => (T (law b.1) : ℕ → ℂ) a.1)
      (congrArg Subtype.val (hp i j))
    change la6 (N + 1) (p.e i j).1 a b = l7 (p.e i j) * (((1 : BH) - ld N) (law b.1) : ℕ → ℂ) a.1 +
        (la N (la6 N (p.e i j).1) (law b.1) : ℕ → ℂ) a.1 at hij
    rw [hij, le1, la0, lb2]
    by_cases ha : a.1 < N
    · by_cases hb : b.1 < N
      · have hfe := lg1 N (la6 N (p.e i j).1) ⟨a.1, ha⟩ ⟨b.1, hb⟩
        simp [ha, hb, hfe]
      · have h0 : la N (la6 N (p.e i j).1) (law b.1) = 0 := by
          rw [← lar le_rfl (la6 N (p.e i j).1)]
          change la N _ (ld N (law b.1)) = 0
          have hp0 : ld N (law b.1) = 0 := lp.ext <| funext fun k => by
            rw [ldb, la0, lb2]
            by_cases hkb : k = b.1
            · subst hkb; simp [hb]
            · simp [hkb]
          rw [hp0, map_zero]
        simp [ha, hb, h0]
    · have h0 : (la N (la6 N (p.e i j).1) (law b.1) : ℕ → ℂ) a.1 = 0 := by
        rw [← lay le_rfl (la6 N (p.e i j).1)]
        change (ld N (la N _ (law b.1)) : ℕ → ℂ) a.1 = 0
        rw [ldb, la0, if_neg ha, zero_mul]
      by_cases hb : b.1 < N
      · have hne : a.1 ≠ b.1 := by omega
        simp [ha, hb, hne, h0]
      · have hab : a = b := Fin.ext (by have := a.2; have := b.2; omega)
        subst hab; simp [ha, h0]
  let e₂ : Fin (p.n * N + p.n) ≃ (Fin p.n × Fin N) ⊕ Fin p.n :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _))
  have hre := lif finProdFinEquiv.symm e₂ σ A1
  have hl : A1.submatrix finProdFinEquiv.symm finProdFinEquiv.symm = la1 (N + 1) p := by
    ext x y; simp [A1, la1, l8]
  have hr : A1.submatrix (e₂.trans σ.symm) (e₂.trans σ.symm) =
      (fromBlocks (la1 N p) 0 0 (p.e.map l7)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext x y
    simp only [submatrix_apply, e₂, Equiv.trans_apply]
    cases hx : finSumFinEquiv.symm x with
    | inl x₁ =>
      cases hy : finSumFinEquiv.symm y with
      | inl y₁ =>
        simp only [Equiv.sumCongr_apply, Sum.map_inl, σ,
          Equiv.coe_fn_symm_mk, Sum.elim_inl, A1, of_apply, Fin.val_castSucc,
          hA1_entry, Fin.is_lt, dite_true, fromBlocks_apply₁₁, la1, l8, Fin.eta]
      | inr y₂ =>
        simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply, σ,
          Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr, A1, of_apply,
          hA1_entry, Fin.val_castSucc, Fin.is_lt, dite_true, Fin.val_last, lt_self_iff_false,
          dite_false, fromBlocks_apply₁₂, Matrix.zero_apply]
    | inr x₂ =>
      cases hy : finSumFinEquiv.symm y with
      | inl y₁ =>
        simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply, σ,
          Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr, A1, of_apply,
          hA1_entry, Fin.val_castSucc, Fin.is_lt, dite_true, Fin.val_last, lt_self_iff_false,
          dite_false, if_true, fromBlocks_apply₂₁, Matrix.zero_apply]
      | inr y₂ =>
        simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, σ,
          Equiv.coe_fn_symm_mk, Sum.elim_inr, A1, of_apply, hA1_entry, Fin.val_last,
          lt_self_iff_false, dite_false, if_false, fromBlocks_apply₂₂, map_apply]
  rw [hl, hr, lfh] at hre
  exact hre
def lbt (N : ℕ) (p : IdemMat ↥CAlg) : ℤ × ℤ :=
  (lad (p.e.map l7), lad (la1 N p) - (N : ℤ) * lad (p.e.map l7))
lemma liy {N M : ℕ} (h : N ≤ M) {p : IdemMat ↥CAlg} (hp : lb4 N p) :
    lbt M p = lbt N p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : lb4 (N + k) p := lev (Nat.le_add_right N k) hp
    rw [← ih, lbt, lbt, ← Nat.add_assoc, ljs (N + k) hk]
    ext
    · rfl
    · push_cast; ring
lemma lhn {ι : Type} (N : ℕ) (s : Finset ι) (fc : ι → ℂ)
    (fB : ι → Matrix (Fin N) (Fin N) ℂ) :
    ∑ k ∈ s, li N (fc k) (fB k) = li N (∑ k ∈ s, fc k) (∑ k ∈ s, fB k) := by
  classical
  induction s using Finset.induction_on with
  | empty => apply Subtype.ext; simp [li, laf]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, sum_insert ha, ih]
    apply Subtype.ext
    change (fc a • (1 - ld N) + la N (fB a)) +
        ((∑ k ∈ s, fc k) • (1 - ld N) + la N (∑ k ∈ s, fB k)) =
      (fc a + ∑ k ∈ s, fc k) • (1 - ld N) + la N (fB a + ∑ k ∈ s, fB k)
    rw [add_smul, lbn]; abel
lemma lit {n N : ℕ} (c : Matrix (Fin n) (Fin n) ℂ) (hc : c * c = c)
    (X : Matrix (Fin n) (Fin n) (Matrix (Fin N) (Fin N) ℂ)) {B₀ L₀ : ℝ}
    (hL₀ : 0 < L₀) (hnorm : ‖la (n * N) (l8 X)‖ ≤ B₀)
    (hdef : ‖la (n * N) (l8 X * l8 X - l8 X)‖ <
      min (1 / 8) (min (1 / (2 * (3 + 2 * B₀)))
        (1 / (4 * L₀ * ((n : ℝ) ^ 2 + 1) * (2 * (3 + 2 * B₀)))))) :
    ∃ (f : Matrix (Fin n) (Fin n) ↥CAlg) (hf : f * f = f), lb4 N ⟨n, f, hf⟩ ∧
      lb3 (f - Matrix.of fun i j => li N (c i j) (X i j)) ≤ 1 / (4 * L₀) := by
  let x₀ := l8 X
  let K₀ : ℝ := 3 + 2 * B₀
  have hK₀_pos : 0 < K₀ := by linarith [norm_nonneg (la (n * N) x₀)]
  have hK_le : 3 + 2 * ‖la (n * N) x₀‖ ≤ K₀ := by linarith
  have h1 : ‖la (n * N) (x₀ * x₀ - x₀)‖ ≤ 1 / 8 := hdef.le.trans (min_le_left _ _)
  have h2 : 2 * (3 + 2 * ‖la (n * N) x₀‖) * ‖la (n * N) (x₀ * x₀ - x₀)‖ ≤ 1 := by
    have hle : ‖la (n * N) (x₀ * x₀ - x₀)‖ ≤ 1 / (2 * K₀) :=
      hdef.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2K : (0 : ℝ) < 2 * K₀ := mul_pos two_pos hK₀_pos
    exact (mul_le_mul (by linarith) hle (norm_nonneg _) h2K.le).trans_eq
      (mul_one_div_cancel h2K.ne')
  obtain ⟨eN, heN_idem, heN_dist⟩ := lih x₀ h1 h2
  let E := lw eN
  have hE_idem : E * E = E := by
    have hpE : l8 (E * E) = l8 E := by rw [ld2, lji, heN_idem]
    rw [← leu (E * E), hpE, leu]
  let f : Matrix (Fin n) (Fin n) ↥CAlg := Matrix.of fun i j => li N (c i j) (E i j)
  have hf_idem : f * f = f := Matrix.ext fun i j => by
    have hc_ij : ∑ k : Fin n, c i k * c k j = c i j := congrFun (congrFun hc i) j
    have hE_ij : ∑ k : Fin n, E i k * E k j = E i j := congrFun (congrFun hE_idem i) j
    simp only [mul_apply, f, of_apply, ld8]
    rw [lhn, hc_ij, hE_ij]
  have hf_adapt : lb4 N ⟨n, f, hf_idem⟩ := fun i j => by
    have heps : l7 (f i j) = c i j := lj6 N (c i j) (E i j)
    have hmat : la6 N (f i j).1 = E i j := lcl N <| by
      have horth : ld N * (1 - ld N) = 0 := by simp [mul_sub, lak]
      rw [la6, ← ls]
      change ld N * (c i j • (1 - ld N) + la N (E i j)) * ld N = _
      rw [mul_add, Algebra.mul_smul_comm, horth, smul_zero, zero_add, lay le_rfl, lar le_rfl]
    change f i j = li N (l7 (f i j)) (la6 N (f i j).1)
    rw [heps, hmat]; rfl
  refine ⟨f, hf_idem, hf_adapt, ?_⟩
  have hbound : ‖la (n * N) (eN - x₀)‖ ≤ 1 / (4 * L₀ * ((n : ℝ) ^ 2 + 1)) := by
    have hle : ‖la (n * N) (x₀ * x₀ - x₀)‖ ≤
        1 / (4 * L₀ * ((n : ℝ) ^ 2 + 1) * (2 * K₀)) :=
      hdef.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hK2 : (2 * K₀ : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hK₀_pos.ne'
    have := hL₀
    refine (heN_dist.trans (mul_le_mul (by linarith) hle (norm_nonneg _)
      (mul_pos two_pos hK₀_pos).le)).trans_eq ?_
    rw [one_div, mul_inv, mul_comm _ (2 * K₀)⁻¹, ← mul_assoc, mul_inv_cancel₀ hK2,
      one_mul, one_div]
  have hent : ∀ i j : Fin n, ‖f i j - li N (c i j) (X i j)‖ ≤ ‖la (n * N) (eN - x₀)‖ :=
    fun i j => by
      have hu : lw (eN - x₀) i j = E i j - X i j := by
        have hup : lw (eN - x₀) = lw eN - lw (l8 X) := rfl
        rw [hup, leu]; rfl
      have hsub : (f i j - li N (c i j) (X i j)).1 = la N (lw (eN - x₀) i j) := by
        rw [hu, lba]
        exact add_sub_add_left_eq_sub (la N (E i j)) (la N (X i j))
          (c i j • (1 - ld N))
      change ‖(f i j - li N (c i j) (X i j)).1‖ ≤ _
      rw [hsub]; exact ljr (eN - x₀) i j
  have hn1 : 0 < (n : ℝ) ^ 2 + 1 := add_pos_of_nonneg_of_pos (sq_nonneg _) one_pos
  calc lb3 (f - Matrix.of fun i j => li N (c i j) (X i j))
      ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖la (n * N) (eN - x₀)‖ :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hent i j
    _ = (n : ℝ) ^ 2 * ‖la (n * N) (eN - x₀)‖ := by simp [sq, mul_assoc]
    _ ≤ ((n : ℝ) ^ 2 + 1) * (1 / (4 * L₀ * ((n : ℝ) ^ 2 + 1))) :=
        mul_le_mul (by linarith) hbound (norm_nonneg _) hn1.le
    _ = 1 / (4 * L₀) := by
        rw [one_div, mul_inv, mul_comm _ ((n : ℝ) ^ 2 + 1)⁻¹, ← mul_assoc,
          mul_inv_cancel₀ hn1.ne', one_mul, one_div]
lemma lbl (p : IdemMat ↥CAlg) :
    ∃ (N : ℕ) (r : IdemMat ↥CAlg), lb4 N r ∧ IdemMvN p r := by
  let n := p.n
  let c : Matrix (Fin n) (Fin n) ℂ := p.e.map l7
  have hc_idem : c * c = c := ldo p
  let T : Fin n → Fin n → BH := fun i j => (p.e i j).1 - c i j • (1 : BH)
  have hT : ∀ i j, T i j ∈ KSet := fun i j => lr (p.e i j)
  let qN : ℕ → Matrix (Fin n) (Fin n) ↥CAlg := fun N =>
    Matrix.of fun i j => li N (c i j) (la6 N (p.e i j).1)
  have hqN_diff : ∀ (N : ℕ) (i j : Fin n),
      (qN N i j - p.e i j).1 = ld N * T i j * ld N - T i j := fun N i j => by
    have hp_eq : (p.e i j).1 = c i j • (1 : BH) + T i j := (add_sub_cancel _ _).symm
    have hcomp : la N (la6 N (p.e i j).1) = c i j • ld N + ld N * T i j * ld N := by
      rw [la6, ← ls, hp_eq, mul_add, add_mul, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, mul_one, lak, min_self]
    change c i j • (1 - ld N) + la N (la6 N (p.e i j).1) - (p.e i j).1 = _
    rw [hcomp, hp_eq, smul_sub]; abel
  have hqN_tend : Tendsto (fun N => lb3 (qN N - p.e)) atTop (nhds 0) := by
    have h0 : ∀ i j : Fin n, Tendsto (fun N => ‖qN N i j - p.e i j‖)
        atTop (nhds 0) := fun i j => by
      have h := tendsto_iff_norm_sub_tendsto_zero.mp (lbf (hT i j))
      convert h using 1; ext N; change ‖(qN N i j - p.e i j).1‖ = _; rw [hqN_diff]
    simpa [lb3] using tendsto_finsetSum univ fun i _ =>
      tendsto_finsetSum univ fun j _ => h0 i j
  have hqN_def_tend : Tendsto (fun N => lb3 (qN N * qN N - qN N))
      atTop (nhds 0) := by
    refine squeeze_zero (fun _ => lcr _) (fun N => ?_) (by
      have h1 := (hqN_tend.add_const (lb3 p.e)).mul hqN_tend
      have h2 := hqN_tend.const_mul (lb3 p.e)
      simpa using (h1.add h2).add hqN_tend)
    have hid : qN N * qN N - qN N = qN N * (qN N - p.e) + (qN N - p.e) * p.e - (qN N - p.e) := by
      simp only [mul_sub, sub_mul, p.idem]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; abel
    have hqn_le : lb3 (qN N) ≤ lb3 (qN N - p.e) + lb3 p.e := by
      simpa only [sub_add_cancel] using lg4 (qN N - p.e) p.e
    rw [hid]
    have ha1 := lkm (qN N * (qN N - p.e) + (qN N - p.e) * p.e) (qN N - p.e)
    have ha2 := lg4 (qN N * (qN N - p.e)) ((qN N - p.e) * p.e)
    have hm1 : lb3 (qN N * (qN N - p.e)) ≤
        (lb3 (qN N - p.e) + lb3 p.e) * lb3 (qN N - p.e) :=
      (lh3 _ _).trans (mul_le_mul_of_nonneg_right hqn_le (lcr _))
    have hm2 := lh3 (qN N - p.e) p.e
    linarith
  let B₀ : ℝ := lb3 p.e
  let K₀ : ℝ := 3 + 2 * B₀
  let L₀ : ℝ := lb3 (1 : Matrix (Fin n) (Fin n) ↥CAlg) + 2 * lb3 p.e + 1
  have hK₀_pos : 0 < K₀ := by linarith [lcr p.e]
  have hL₀_pos : 0 < L₀ := by
    linarith [lcr (1 : Matrix (Fin n) (Fin n) ↥CAlg), lcr p.e]
  let η : ℝ := min (1 / 8) (min (1 / (2 * K₀)) (1 / (4 * L₀ * ((n : ℝ) ^ 2 + 1) * (2 * K₀))))
  have hη_pos : 0 < η := by positivity
  obtain ⟨N₁,
    hN₁⟩ := (Metric.tendsto_atTop.mp hqN_tend) (1 / (2 * L₀)) (one_div_pos.mpr (by linarith))
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hqN_def_tend) η hη_pos
  let N := max N₁ N₂
  have hd1 : lb3 (qN N - p.e) < 1 / (2 * L₀) := by
    have h := hN₁ N (le_max_left _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (lcr _)] at h
  have hd2 : lb3 (qN N * qN N - qN N) < η := by
    have h := hN₂ N (le_max_right _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (lcr _)] at h
  let X : Matrix (Fin n) (Fin n) (Matrix (Fin N) (Fin N) ℂ) :=
    Matrix.of fun i j => la6 N (p.e i j).1
  have hx₀_norm : ‖la (n * N) (l8 X)‖ ≤ B₀ :=
    (lg5 X).trans (sum_le_sum fun i _ => sum_le_sum fun j _ => by
      simp only [X, of_apply, la6, ← ls]
      exact ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (lcb N))).trans ((norm_mul_le _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (lcb N))))
  have hx₀_def : ‖la (n * N) (l8 X * l8 X - l8 X)‖ ≤
      lb3 (qN N * qN N - qN N) := by
    rw [← ld2, ← ljv]
    refine (lg5 _).trans (sum_le_sum fun i _ =>
      sum_le_sum fun j _ => ?_)
    have hmul : (qN N * qN N) i j = li N ((c * c) i j) ((X * X) i j) := by
      simp only [mul_apply, qN, X, of_apply, ld8]
      exact lhn N univ _ _
    have hent : ((qN N * qN N - qN N) i j).1 = la N ((X * X - X) i j) := by
      change ((qN N * qN N) i j).1 - (qN N i j).1 = _
      rw [hmul, hc_idem, Matrix.sub_apply, lba]
      exact add_sub_add_left_eq_sub _ _ (c i j • (1 - ld N))
    rw [← hent]; exact le_rfl
  obtain ⟨f, hf_idem, hf_adapt, hf_qN⟩ :=
    lit c hc_idem X hL₀_pos hx₀_norm (lt_of_le_of_lt hx₀_def hd2)
  have hf_close : lb3 (f - p.e) * (lb3 (1 : Matrix (Fin n) (Fin n) ↥CAlg) + 2 * lb3 p.e) < 1 := by
    have htri : lb3 (f - p.e) < 1 / L₀ := by
      have : f - p.e = (f - qN N) + (qN N - p.e) := (sub_add_sub_cancel f (qN N) p.e).symm
      rw [this]
      have hsum : 1 / (4 * L₀) + 1 / (2 * L₀) < 1 / L₀ := by
        have : 1 / (4 * L₀) + 1 / (2 * L₀) = (3 / 4 : ℝ) * (1 / L₀) := by
          simp only [one_div, mul_inv]; ring
        rw [this]
        have : 0 < 1 / L₀ := one_div_pos.mpr hL₀_pos
        linarith
      have hfq : lb3 (f - qN N) ≤ 1 / (4 * L₀) := hf_qN
      linarith [lg4 (f - qN N) (qN N - p.e)]
    calc lb3 (f - p.e) * (lb3 (1 : Matrix (Fin n) (Fin n) ↥CAlg) + 2 * lb3 p.e)
        ≤ lb3 (f - p.e) * L₀ := mul_le_mul_of_nonneg_left (by simp [L₀]) (lcr _)
      _ < (1 / L₀) * L₀ := mul_lt_mul_of_pos_right htri hL₀_pos
      _ = 1 := one_div_mul_cancel hL₀_pos.ne'
  exact ⟨N, ⟨n, f, hf_idem⟩, hf_adapt, lfm (lis p.e f p.idem hf_idem hf_close)⟩
lemma lgj {M₁ M₂ : ℕ}
    (E : Matrix (Fin M₁) (Fin M₁) ℂ) (F : Matrix (Fin M₂) (Fin M₂) ℂ)
    (P : Matrix (Fin M₁) (Fin M₂) ℂ) (Q : Matrix (Fin M₂) (Fin M₁) ℂ)
    (hE : E * E = E) (hFQ : F * Q = Q) (hclose : ‖la M₁ (E - P * Q)‖ < 1) :
    lad E ≤ lad F := by
  have hmem : ∀ z : LinearMap.range (toLin' E),
      toLin' Q z.1 ∈ LinearMap.range (toLin' F) := fun z =>
    ⟨toLin' Q z.1, by
      change F.mulVec (Q.mulVec z.1) = Q.mulVec z.1; rw [mulVec_mulVec, hFQ]⟩
  let lin : ↥(LinearMap.range (toLin' E)) →ₗ[ℂ] ↥(LinearMap.range (toLin' F)) :=
    { toFun := fun z => ⟨toLin' Q z.1, hmem z⟩
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x => Subtype.ext (LinearMap.map_smul _ c x.1) }
  refine lhm lin fun z₁ z₂ hz => Subtype.ext <| by
    let w := z₁.1 - z₂.1
    have hw_fix : E.mulVec w = w := by
      rcases (z₁ - z₂).2 with ⟨t, ht⟩
      have ht' : E.mulVec t = z₁.1 - z₂.1 := ht
      change E.mulVec (z₁.1 - z₂.1) = z₁.1 - z₂.1
      rw [← ht', mulVec_mulVec, hE]
    have hw0 : Q.mulVec w = 0 := by
      have h1 : Q.mulVec z₁.1 = Q.mulVec z₂.1 := congrArg Subtype.val hz
      rw [mulVec_sub, h1, sub_self]
    let D := E - P * Q
    have hDw : D.mulVec w = w := by
      rw [sub_mulVec, ← mulVec_mulVec, hw0, mulVec_zero, sub_zero, hw_fix]
    let vec : H2 := ∑ t : Fin M₁, w t • law t.1
    have hDvec : la M₁ D vec = vec := by
      simp only [la, vec, map_sum, map_smul, sum_apply, smul_apply, lir, smul_sum]
      conv_rhs => rw [← hDw]
      simp only [mulVec, dotProduct, sum_smul]
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_eq_single s (fun r _ hrs => by simp [Fin.val_ne_of_ne hrs])
        (fun h => (h (mem_univ s)).elim)]
      simp [smul_smul, mul_comm]
    have hvec0 : vec = 0 := norm_eq_zero.mp <| by
      by_contra hne
      have hpos : 0 < ‖vec‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have hle : ‖vec‖ ≤ ‖la M₁ D‖ * ‖vec‖ := by
        calc ‖vec‖ = ‖la M₁ D vec‖ := by rw [hDvec]
          _ ≤ ‖la M₁ D‖ * ‖vec‖ := (la M₁ D).le_opNorm vec
      nlinarith
    ext t
    have ht : (vec : ℕ → ℂ) t.1 = 0 := by rw [hvec0]; rfl
    let ev : H2 →+ ℂ :=
      { toFun := fun y => (y : ℕ → ℂ) t.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hvt : (vec : ℕ → ℂ) t.1 = w t := by
      have hs : (vec : ℕ → ℂ) t.1 = ∑ s : Fin M₁, ev (w s • law s.1) :=
        map_sum ev (fun s : Fin M₁ => w s • law s.1) univ
      rw [hs]
      change ∑ s : Fin M₁, (w s • law s.1 : ℕ → ℂ) t.1 = w t
      simp [lb2, Fin.val_inj]
    exact sub_eq_zero.mp (hvt.symm.trans ht)
lemma ljj {N₁ N₂ : ℕ} {p r : IdemMat ↥CAlg}
    (hp : lb4 N₁ p) (hr : lb4 N₂ r) (hmvn : IdemMvN p r) :
    lbt N₁ p = lbt N₂ r := by
  rcases hmvn with ⟨u₀, v₀, hu₀v₀, hv₀u₀⟩
  let u : Matrix (Fin p.n) (Fin r.n) ↥CAlg := p.e * u₀ * r.e
  let v : Matrix (Fin r.n) (Fin p.n) ↥CAlg := r.e * v₀ * p.e
  have huv : u * v = p.e := by
    calc p.e * u₀ * r.e * (r.e * v₀ * p.e)
        = p.e * u₀ * (r.e * r.e) * v₀ * p.e := by simp only [Matrix.mul_assoc]
      _ = p.e * u₀ * (v₀ * u₀) * v₀ * p.e := by rw [r.idem, hv₀u₀]
      _ = p.e * (u₀ * v₀) * (u₀ * v₀) * p.e := by simp only [Matrix.mul_assoc]
      _ = p.e := by rw [hu₀v₀, p.idem, p.idem, p.idem]
  have hvu : v * u = r.e := by
    calc r.e * v₀ * p.e * (p.e * u₀ * r.e)
        = r.e * v₀ * (p.e * p.e) * u₀ * r.e := by simp only [Matrix.mul_assoc]
      _ = r.e * v₀ * (u₀ * v₀) * u₀ * r.e := by rw [p.idem, hu₀v₀]
      _ = r.e * (v₀ * u₀) * (v₀ * u₀) * r.e := by simp only [Matrix.mul_assoc]
      _ = r.e := by rw [hv₀u₀, r.idem, r.idem, r.idem]
  have hrv : r.e * v = v := by simp only [v, ← Matrix.mul_assoc, r.idem]
  have hpu : p.e * u = u := by simp only [u, ← Matrix.mul_assoc, p.idem]
  have hr0 : lad (p.e.map l7) = lad (r.e.map l7) := llw (u.map l7) (v.map l7) (ldo p) (ldo r)
      (Matrix.ext fun i k => by
        simpa [mul_apply, map_sum, map_mul] using
          congrArg l7 (congrFun (congrFun huv i) k))
      (Matrix.ext fun j l => by
        simpa [mul_apply, map_sum, map_mul] using
          congrArg l7 (congrFun (congrFun hvu j) l))
  have hrank_le : ∀ {K : ℕ} {a b : IdemMat ↥CAlg}
      (w₁ : Matrix (Fin a.n) (Fin b.n) ↥CAlg) (w₂ : Matrix (Fin b.n) (Fin a.n) ↥CAlg),
      w₁ * w₂ = a.e → b.e * w₂ = w₂ →
      (∀ M ≥ K, lb4 M a ∧ lb4 M b) →
      ∃ M₀ ≥ K, ∀ M ≥ M₀, lad (la1 M a) ≤ lad (la1 M b) :=
    fun {K a b} w₁ w₂ hw₁₂ hbw₂ had => by
      let err : ℕ → ℝ := fun M =>
        ∑ i : Fin a.n, ∑ k : Fin a.n, ∑ j : Fin b.n,
          ‖((w₁ i j).1 - l7 (w₁ i j) • (1 : BH)) * (1 - ld M)‖ * ‖w₂ j k‖
      have herr : Tendsto err atTop (nhds 0) := by
        simpa [err] using tendsto_finsetSum univ fun i _ =>
          tendsto_finsetSum univ fun k _ =>
            tendsto_finsetSum univ fun j _ =>
              (lbo (lr (w₁ i j))).mul_const ‖w₂ j k‖
      obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp herr) (1 / 2) (by norm_num)
      refine ⟨max K M₁, le_max_left _ _, fun M hM => ?_⟩
      have hMK : K ≤ M := (le_max_left K M₁).trans hM
      have hMM₁ : M₁ ≤ M := (le_max_right K M₁).trans hM
      have ⟨haM, hbM⟩ := had M hMK
      have herr_lt : err M < 1 := by
        have h := hM₁ M hMM₁
        have hnn : 0 ≤ err M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => by positivity
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h
        linarith
      let W₁ : Matrix (Fin a.n) (Fin b.n) (Matrix (Fin M) (Fin M) ℂ) :=
        Matrix.of fun i j => la6 M (w₁ i j).1
      let W₂ : Matrix (Fin b.n) (Fin a.n) (Matrix (Fin M) (Fin M) ℂ) :=
        Matrix.of fun j k => la6 M (w₂ j k).1
      let eA := la1 M a
      let eB := la1 M b
      have hdiff_lt : ‖la (a.n * M) (eA - l8 W₁ * l8 W₂)‖ < 1 := by
        have hpack : eA - l8 W₁ * l8 W₂ =
            l8 (Matrix.of (fun i k => la6 M (a.e i k).1) - W₁ * W₂) := by
          rw [ljv, ld2]; rfl
        rw [hpack]
        refine lt_of_le_of_lt ((lg5 _).trans ?_) herr_lt
        refine sum_le_sum fun i _ => sum_le_sum fun k _ => ?_
        have hent : la M
            ((Matrix.of (fun i k => la6 M (a.e i k).1) - W₁ * W₂) i k) =
            ∑ j : Fin b.n, ld M * ((w₁ i j).1 - l7 (w₁ i j) • 1) *
              (1 - ld M) * (w₂ j k).1 * ld M := by
          have hsum_fe : la M ((W₁ * W₂) i k) = ∑ j : Fin b.n,
                (ld M * (w₁ i j).1 * ld M) * (ld M * (w₂ j k).1 * ld M) := by
            simp only [mul_apply, W₁, W₂, of_apply]
            induction (univ : Finset (Fin b.n)) using Finset.induction_on with
            | empty => simp [laf]
            | insert x s hx ih =>
              rw [sum_insert hx, sum_insert hx, lbn, ih, laj, la6, ← ls, la6, ← ls]
          have ha_fe : la M (la6 M (a.e i k).1) =
              ∑ j : Fin b.n, ld M * (w₁ i j).1 * (w₂ j k).1 * ld M := by
            rw [la6, ← ls, ← hw₁₂]
            change ld M * (CAlg.subtype (∑ j, w₁ i j * w₂ j k)) * ld M = _
            simp [map_sum, mul_sum, sum_mul, mul_assoc]
          rw [Matrix.sub_apply, lba, of_apply, ha_fe, hsum_fe, ← sum_sub_distrib]
          refine sum_congr rfl fun j _ => ?_
          have hp2 : ld M * ld M = ld M := by rw [lak, min_self]
          have horth : ld M * (1 - ld M) = 0 := by simp [mul_sub, hp2]
          have h1 : ld M * (w₁ i j).1 * (w₂ j k).1 * ld M -
              (ld M * (w₁ i j).1 * ld M) * (ld M * (w₂ j k).1 * ld M) =
              ld M * (w₁ i j).1 * (1 - ld M) * (w₂ j k).1 * ld M := by
            have hpp : ld M * (ld M * ((w₂ j k).1 * ld M)) =
                ld M * ((w₂ j k).1 * ld M) := by rw [← mul_assoc, hp2]
            simp only [mul_sub, sub_mul, mul_one, mul_assoc, hpp]
          have h2 : ld M * (w₁ i j).1 * (1 - ld M) =
              ld M * ((w₁ i j).1 - l7 (w₁ i j) • 1) * (1 - ld M) := by
            have hs : ld M * ((w₁ i j).1 - l7 (w₁ i j) • 1) * (1 - ld M) =
                ld M * (w₁ i j).1 * (1 - ld M) - l7 (w₁ i j) • (ld M * (1 - ld M)) := by
              rw [mul_sub (ld M), sub_mul, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc]
            rw [hs, horth, smul_zero, sub_zero]
          rw [h1, h2]
        rw [hent]
        refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
        let S := ((w₁ i j).1 - l7 (w₁ i j) • (1 : BH)) * (1 - ld M)
        have hassoc : ld M * ((w₁ i j).1 - l7 (w₁ i j) • 1) *
            (1 - ld M) * (w₂ j k).1 * ld M = ld M * (S * (w₂ j k).1) * ld M := by
          simp [S, mul_assoc]
        rw [hassoc]
        calc ‖ld M * (S * (w₂ j k).1) * ld M‖
            ≤ ‖ld M * (S * (w₂ j k).1)‖ :=
              (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (lcb M))
          _ ≤ ‖S * (w₂ j k).1‖ :=
              (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (lcb M))
          _ ≤ ‖S‖ * ‖w₂ j k‖ := norm_mul_le _ _
      have heBW₂ : eB * l8 W₂ = l8 W₂ := by
        unfold eB la1
        rw [← ld2]; congr 1; ext j k : 1
        apply lcl M
        have hjk := congrArg (fun T => ld M * T * ld M)
          (congrArg Subtype.val (congrFun (congrFun hbw₂ j) k))
        have hcomm : ∀ j₁ j₂ : Fin b.n,
            ld M * (b.e j₁ j₂).1 = la M (la6 M (b.e j₁ j₂).1) := fun j₁ j₂ => by
          conv_lhs => rw [hbM j₁ j₂]
          change ld M * (l7 _ • (1 - ld M) + la M _) = _
          have horth : ld M * (1 - ld M) = 0 := by simp [mul_sub, lak]
          simp [mul_add, Algebra.mul_smul_comm, horth, lay le_rfl]
        have hlhs : ld M * ((b.e * w₂) j k).1 * ld M =
            ∑ l : Fin b.n, la M (la6 M (b.e j l).1 * la6 M (w₂ l k).1) := by
          change ld M * (CAlg.subtype (∑ l, b.e j l * w₂ l k)) * ld M = _
          simp only [map_sum, mul_sum, sum_mul]
          refine sum_congr rfl fun l _ => ?_
          change ld M * ((b.e j l).1 * (w₂ l k).1) * ld M = _
          rw [← mul_assoc, hcomm j l, ← lar le_rfl (la6 M (b.e j l).1),
            mul_assoc, mul_assoc, show ld M * ((w₂ l k).1 * ld M) =
              ld M * (w₂ l k).1 * ld M by rw [mul_assoc], ls, laj]; rfl
        rw [hlhs, ls] at hjk
        change _ = la M (la6 M (w₂ j k).1)
        rw [la6, ← hjk]
        simp only [mul_apply, W₂, of_apply]
        induction (univ : Finset (Fin b.n)) using Finset.induction_on with
        | empty => simp [laf]
        | insert x s hx ih => rw [sum_insert hx, sum_insert hx, lbn, ih]
      exact lgj eA eB (l8 W₁) (l8 W₂)
        (lgu haM) heBW₂ hdiff_lt
  let K := max N₁ N₂
  have had : ∀ M ≥ K, lb4 M p ∧ lb4 M r := fun M hM =>
    ⟨lev ((le_max_left N₁ N₂).trans hM) hp, lev ((le_max_right N₁ N₂).trans hM) hr⟩
  obtain ⟨M₁, hM₁K, hle1⟩ := hrank_le u v huv hrv had
  obtain ⟨M₂, _, hle2⟩ := hrank_le v u hvu hpu fun M hM => (had M hM).symm
  let M := max M₁ M₂
  have hMK : K ≤ M := hM₁K.trans (le_max_left _ _)
  have hrM : lad (la1 M p) = lad (la1 M r) :=
    le_antisymm (hle1 M (le_max_left _ _)) (hle2 M (le_max_right _ _))
  rw [← liy ((le_max_left N₁ N₂).trans hMK) hp, ← liy ((le_max_right N₁ N₂).trans hMK) hr]
  simp only [lbt, hr0, hrM]
lemma llo {N : ℕ} {p r : IdemMat ↥CAlg} (hp : lb4 N p) (hr : lb4 N r) :
    lb4 N (l5 p r) ∧ lbt N (l5 p r) = lbt N p + lbt N r := by
  have hent : ∀ i j, (l5 p r).e i j =
      fromBlocks p.e 0 0 r.e (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) :=
    fun _ _ => rfl
  have had : lb4 N (l5 p r) := fun i j => by
    rw [hent i j]
    cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j
    · exact hp _ _
    · apply Subtype.ext
      have hz : la6 N 0 = 0 := Matrix.ext fun _ _ => rfl
      simp [fromBlocks, li, hz, laf]
    · apply Subtype.ext
      have hz : la6 N 0 = 0 := Matrix.ext fun _ _ => rfl
      simp [fromBlocks, li, hz, laf]
    · exact hr _ _
  refine ⟨had, ?_⟩
  have h1 : lad ((l5 p r).e.map l7) = lad (p.e.map l7) + lad (r.e.map l7) := by
    have heq : (l5 p r).e.map l7 = (fromBlocks (p.e.map l7) 0 0 (r.e.map l7)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := Matrix.ext fun i j => by
      change l7 ((l5 p r).e i j) = fromBlocks (p.e.map l7) 0 0 (r.e.map l7)
          (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
      rw [hent i j]
      cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp [fromBlocks]
    exact heq ▸ lfh (p.e.map l7) (r.e.map l7)
  have h2 : lad (la1 N (l5 p r)) = lad (la1 N p) + lad (la1 N r) := by
    let σ : Fin (p.n + r.n) × Fin N ≃ (Fin p.n × Fin N) ⊕ (Fin r.n × Fin N) :=
      { toFun := fun ⟨i, a⟩ => match finSumFinEquiv.symm i with
          | Sum.inl i₁ => Sum.inl (i₁, a)
          | Sum.inr i₂ => Sum.inr (i₂, a)
        invFun := Sum.elim (fun ⟨i₁, a⟩ => (finSumFinEquiv (Sum.inl i₁), a))
          (fun ⟨i₂, a⟩ => (finSumFinEquiv (Sum.inr i₂), a))
        left_inv := fun ⟨i, a⟩ => by
          dsimp only
          cases h : finSumFinEquiv.symm i with
          | inl i₁ => simp only [Sum.elim_inl]; rw [← h, Equiv.apply_symm_apply]
          | inr i₂ => simp only [Sum.elim_inr]; rw [← h, Equiv.apply_symm_apply]
        right_inv := fun s => by cases s <;> simp }
    let e₂ : Fin (p.n * N + r.n * N) ≃ (Fin p.n × Fin N) ⊕ (Fin r.n × Fin N) :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)
    let A : Matrix (Fin (p.n + r.n) × Fin N) (Fin (p.n + r.n) × Fin N) ℂ :=
      Matrix.of fun x y => la6 N ((l5 p r).e x.1 y.1).1 x.2 y.2
    have hre := lif finProdFinEquiv.symm e₂ σ A
    have hl : A.submatrix finProdFinEquiv.symm finProdFinEquiv.symm = la1 N (l5 p r) := rfl
    have hr' : A.submatrix (e₂.trans σ.symm) (e₂.trans σ.symm) =
        (fromBlocks (la1 N p) 0 0 (la1 N r)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := Matrix.ext fun x y => by
      simp only [submatrix_apply, e₂, Equiv.trans_apply]
      have hll : ∀ i₁ j₁, (l5 p r).e (finSumFinEquiv (Sum.inl i₁))
          (finSumFinEquiv (Sum.inl j₁)) = p.e i₁ j₁ := fun i₁ j₁ => by
        simpa using hent (finSumFinEquiv (Sum.inl i₁)) (finSumFinEquiv (Sum.inl j₁))
      have hlr : ∀ i₁ j₂, (l5 p r).e (finSumFinEquiv (Sum.inl i₁))
          (finSumFinEquiv (Sum.inr j₂)) = 0 := fun i₁ j₂ => by
        simpa using hent (finSumFinEquiv (Sum.inl i₁)) (finSumFinEquiv (Sum.inr j₂))
      have hrl : ∀ i₂ j₁, (l5 p r).e (finSumFinEquiv (Sum.inr i₂))
          (finSumFinEquiv (Sum.inl j₁)) = 0 := fun i₂ j₁ => by
        simpa using hent (finSumFinEquiv (Sum.inr i₂)) (finSumFinEquiv (Sum.inl j₁))
      have hrr : ∀ i₂ j₂, (l5 p r).e (finSumFinEquiv (Sum.inr i₂))
          (finSumFinEquiv (Sum.inr j₂)) = r.e i₂ j₂ := fun i₂ j₂ => by
        simpa using hent (finSumFinEquiv (Sum.inr i₂)) (finSumFinEquiv (Sum.inr j₂))
      cases finSumFinEquiv.symm x with
      | inl x₁ =>
        cases finSumFinEquiv.symm y with
        | inl y₁ =>
          exact congrFun (congrFun (congrArg (fun z : ↥CAlg => la6 N z.1) (hll _ _)) _) _
        | inr y₂ =>
          exact congrFun (congrFun (congrArg (fun z : ↥CAlg => la6 N z.1) (hlr _ _)) _) _
      | inr x₂ =>
        cases finSumFinEquiv.symm y with
        | inl y₁ =>
          exact congrFun (congrFun (congrArg (fun z : ↥CAlg => la6 N z.1) (hrl _ _)) _) _
        | inr y₂ =>
          exact congrFun (congrFun (congrArg (fun z : ↥CAlg => la6 N z.1) (hrr _ _)) _) _
    rw [hl, hr', lfh] at hre
    exact hre
  simp only [lbt, h1, h2, Prod.mk_add_mk]
  ext
  · rfl
  · ring
def lci (p : IdemMat ↥CAlg) : ℤ × ℤ :=
  let h := lbl p
  lbt h.choose h.choose_spec.choose
lemma ldc {N : ℕ} {p : IdemMat ↥CAlg} (hp : lb4 N p) :
    lci p = lbt N p := by
  let h := lbl p
  exact ljj h.choose_spec.choose_spec.1 hp (lfm h.choose_spec.choose_spec.2)
lemma lf3 {p r : IdemMat ↥CAlg} (hmvn : IdemMvN p r) :
    lci p = lci r := by
  let hp := lbl p
  let hr := lbl r
  exact ljj hp.choose_spec.choose_spec.1 hr.choose_spec.choose_spec.1
    (lgk (lfm hp.choose_spec.choose_spec.2)
      (lgk hmvn hr.choose_spec.choose_spec.2))
lemma lkw (p r : IdemMat ↥CAlg) :
    lci (l5 p r) = lci p + lci r := by
  obtain ⟨N₁, p', hp', hmp⟩ := lbl p
  obtain ⟨N₂, r', hr', hmr⟩ := lbl r
  let N := max N₁ N₂
  have hpN := lev (le_max_left N₁ N₂) hp'
  have hrN := lev (le_max_right N₁ N₂) hr'
  obtain ⟨hadd, hidx⟩ := llo hpN hrN
  rw [lf3 (lfn hmp hmr), lf3 hmp, lf3 hmr, ldc hadd, ldc hpN, ldc hrN, hidx]
lemma lkn : lci (lcs ↥CAlg) = 0 := by
  have had : lb4 0 (lcs ↥CAlg) := fun i => i.elim0
  rw [ldc had]
  have h0a : (lcs ↥CAlg).e.map l7 = 0 := Matrix.ext fun i => i.elim0
  have h0b : la1 0 (lcs ↥CAlg) = 0 := Matrix.ext fun i => i.elim0
  rw [lbt, h0a, h0b, lgm, lgm]; simp
def lg6 : (IdemMat ↥CAlg →₀ ℕ) →+ ℤ × ℤ := liftAddHom fun p : IdemMat ↥CAlg =>
    { toFun := fun k : ℕ => k • lci p
      map_zero' := zero_nsmul _
      map_add' := fun a b => add_nsmul _ a b }
lemma lbu (p : IdemMat ↥CAlg) :
    lg6 (single p 1) = lci p := by
  simp [lg6]
def lls : VMonoid ↥CAlg →+ ℤ × ℤ :=
  (vMonoidCon ↥CAlg).lift lg6 <| AddCon.addConGen_le.mpr fun x y h => by
    change lg6 x = lg6 y
    cases h with
    | zero => rw [lbu, map_zero]; exact lkn
    | block p r _ =>
      rw [map_add, lbu, lbu, lbu]
      exact (lkw p r).symm
    | mvn p r hmvn =>
      rw [lbu, lbu]; exact lf3 hmvn
def lea : K0 ↥CAlg →+ ℤ × ℤ := Algebra.GrothendieckAddGroup.lift lls
lemma lho (p : IdemMat ↥CAlg) :
    lea (ln p) = lci p := by
  change Algebra.GrothendieckAddGroup.lift lls
    (Algebra.GrothendieckAddGroup.of (lcv p)) = lci p
  rw [ll5]
  exact lbu p
def ldp : IdemMat ↥CAlg := ⟨1, Matrix.of fun _ _ => ⟨lb 0 0, ll (lu 0 0)⟩,
    Matrix.ext fun _ _ => Subtype.ext <| by
      simp [mul_apply, la8]⟩
lemma lhp : lea (ln (l0 ↥CAlg 1)) = (1, 0) := by
  rw [lho]
  have had : lb4 0 (l0 ↥CAlg 1) := fun i j => Subtype.ext <| by
    fin_cases i; fin_cases j
    simp [l0, li, ld, la]
  rw [ldc had]
  have h1 : (l0 ↥CAlg 1).e.map l7 = 1 := Matrix.ext fun i j => by
    fin_cases i; fin_cases j; simp [l0]
  have h0 : la1 0 (l0 ↥CAlg 1) = 0 := Matrix.ext fun i => i.elim0
  rw [lbt, h1, h0]; change (lad (1 : Matrix (Fin 1) (Fin 1) ℂ), _) = _; rw [lkl 1, lgm]; simp
lemma llf : lea (ln ldp) = (0, 1) := by
  rw [lho]
  have heps : l7 (⟨lb 0 0, ll (lu 0 0)⟩ : ↥CAlg) = 0 := lg2 (lu 0 0)
  have had : lb4 1 ldp := fun i j => Subtype.ext <| by
    fin_cases i; fin_cases j
    simp [ldp, li, heps, la, la6, l3, lb2]
  rw [ldc had]
  have h0 : ldp.e.map l7 = 0 := Matrix.ext fun i j => by
    fin_cases i; fin_cases j; simp [ldp, heps]
  have h1 : la1 1 ldp = 1 := Matrix.ext fun (i j : Fin 1) => by
    fin_cases i; fin_cases j
    change (lb 0 0 (law 0) : ℕ → ℂ) 0 = 1
    simp [l3, lb2]
  rw [lbt, h0, h1]; change (_, lad (1 : Matrix (Fin 1) (Fin 1) ℂ) - _) = _
  rw [lgm, lkl 1]; simp
def lb5 : AddSubgroup (K0 ↥CAlg) :=
  AddSubgroup.closure {ln (l0 ↥CAlg 1), ln ldp}
lemma lj7 (n N : ℕ) (E : Matrix (Fin (n * N)) (Fin (n * N)) ℂ)
    (hE : E * E = E) :
    ln (⟨n, Matrix.of fun i j => li N 0 (lw E i j), Matrix.ext fun i j => Subtype.ext <| by
        have hE' : lw E * lw E = lw E := by
          have : l8 (lw E * lw E) = l8 (lw E) := by
            rw [ld2, lji, hE]
          simpa [leu] using congrArg lw this
        have hij := congrFun (congrFun hE' i) j
        simp only [mul_apply, of_apply, ld8, mul_zero]
        have hsub : (∑ k : Fin n, li N 0 (lw E i k * lw E k j)).1 =
            ∑ k : Fin n, la N (lw E i k * lw E k j) := by
          simp [li]
        change (∑ k : Fin n, li N 0 (lw E i k * lw E k j)).1 =
          (0 : ℂ) • (1 - ld N) + la N (lw E i j)
        rw [hsub, zero_smul, zero_add, ← hij, mul_apply]
        induction (univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp [laf]
        | insert a s ha ih =>
          rw [sum_insert ha, sum_insert ha, ih, lbn]⟩ :
        IdemMat ↥CAlg) ∈ lb5 := by
  have he0 : ln ldp ∈ lb5 := AddSubgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  let ekkIdem : ℕ → IdemMat ↥CAlg := fun k =>
    ⟨1, Matrix.of fun _ _ => ⟨lb k k, ll (lu k k)⟩,
      Matrix.ext fun _ _ => Subtype.ext <| by simp [mul_apply, la8]⟩
  have hekk : ∀ k : ℕ, ln (ekkIdem k) ∈ lb5 := fun k => by
    have hmvn : IdemMvN (ekkIdem k) ldp := ⟨Matrix.of fun _ _ => ⟨lb k 0, ll (lu k 0)⟩,
       Matrix.of fun _ _ => ⟨lb 0 k, ll (lu 0 k)⟩,
       Matrix.ext fun _ _ => Subtype.ext <| by
         show (∑ _ : Fin 1, (⟨lb k 0, ll (lu k 0)⟩ : ↥CAlg) * ⟨lb 0 k, ll (lu 0 k)⟩).1 = lb k k
         rw [Fin.sum_univ_one]; change lb k 0 * lb 0 k = lb k k; simp [la8],
       Matrix.ext fun _ _ => Subtype.ext <| by
         show (∑ _ : Fin 1, (⟨lb 0 k, ll (lu 0 k)⟩ : ↥CAlg) * ⟨lb k 0, ll (lu k 0)⟩).1 = lb 0 0
         rw [Fin.sum_univ_one]; change lb 0 k * lb k 0 = lb 0 0; simp [la8]⟩
    rw [lab hmvn]; exact he0
  have hfinMat_mem : ∀ (M : ℕ) (E : Matrix (Fin M) (Fin M) ℂ) (hE : E * E = E),
      ln (⟨1, Matrix.of fun _ _ =>
        ⟨la M E, ll (lz M E)⟩,
        Matrix.ext fun _ _ => Subtype.ext <| by
          simp [mul_apply, ← laj, hE]⟩ : IdemMat ↥CAlg) ∈ lb5 :=
    fun M E hE => by
      obtain ⟨U, V, hUV, hVU⟩ := lg8 ⟨M, E, hE⟩
      let r := Module.finrank ℂ (LinearMap.range (toLin' E))
      have hproj_r : ∀ k : ℕ, ln (⟨1, Matrix.of fun _ _ =>
            ⟨ld k, ll (by rw [lac]; exact lz k 1)⟩,
            Matrix.ext fun _ _ => Subtype.ext <| by
              simp [mul_apply, lak]⟩ : IdemMat ↥CAlg) ∈ lb5 :=
        fun k => by
          induction k with
          | zero =>
            have h0 : IdemMvN (⟨1, Matrix.of fun _ _ =>
                ⟨ld 0, ll (by simp [ld, lc2])⟩,
                Matrix.ext fun _ _ => Subtype.ext <| by
                  simp [mul_apply, ld]⟩ : IdemMat ↥CAlg) (lcs ↥CAlg) :=
              ⟨0, 0, Matrix.ext fun _ _ => Subtype.ext (by simp [ld]), Matrix.ext fun i => i.elim0⟩
            rw [lab h0, lex]; exact lb5.zero_mem
          | succ k ih =>
            have hsum := lck
              (Matrix.of fun _ _ : Fin 1 =>
                (⟨ld k, ll (by
                  rw [lac]; exact lz k 1)⟩ : ↥CAlg))
              (ekkIdem k).e
              (Matrix.ext fun _ _ => Subtype.ext (by simp [mul_apply, lak]))
              (ekkIdem k).idem
              (Matrix.ext fun _ _ => Subtype.ext (by
                simp [ekkIdem, mul_apply, lel]))
              (Matrix.ext fun _ _ => Subtype.ext (by
                simp [ekkIdem, mul_apply, lem]))
              (Matrix.ext fun i j => Subtype.ext (by
                simp only [mul_apply, Fin.sum_univ_one, Matrix.add_apply, of_apply]
                change (ld k + lb k k) * (ld k + lb k k) = ld k + lb k k
                simp [add_mul, mul_add, lak, lel, lem, la8]))
            have heq : (⟨1, Matrix.of fun _ _ =>
                ⟨ld (k + 1), ll (by
                  rw [lac]; exact lz (k + 1) 1)⟩,
                Matrix.ext fun _ _ => Subtype.ext (by
                  simp [mul_apply, lak])⟩ : IdemMat ↥CAlg) =
                ⟨1, (Matrix.of fun _ _ : Fin 1 =>
                  (⟨ld k, ll (by
                    rw [lac]; exact lz k 1)⟩ : ↥CAlg)) +
                  (ekkIdem k).e,
                  Matrix.ext fun i j => Subtype.ext (by
                    simp only [mul_apply, Fin.sum_univ_one, Matrix.add_apply, of_apply]
                    change (ld k + lb k k) * (ld k + lb k k) = ld k + lb k k
                    simp [add_mul, mul_add, lak, lel, lem, la8])⟩ :=
              lbv rfl fun (i j : Fin 1) => Subtype.ext <| by
                fin_cases i; fin_cases j
                change ld (k + 1) = ld k + lb k k
                simp [ld, sum_range_succ]
            rw [heq, lab hsum, lbw]
            exact lb5.add_mem ih (hekk k)
      let uOp : BH := ∑ i : Fin M, ∑ j : Fin r, U i j • lb i.1 j.1
      let vOp : BH := ∑ j : Fin r, ∑ i : Fin M, V j i • lb j.1 i.1
      have huK : uOp ∈ KSet := ld7 _ _ fun i _ =>
        ld7 _ _ fun j _ => lat _ (lu i.1 j.1)
      have hvK : vOp ∈ KSet := ld7 _ _ fun j _ =>
        ld7 _ _ fun i _ => lat _ (lu j.1 i.1)
      have hrect : ∀ {a b c : ℕ} (P : Matrix (Fin a) (Fin b) ℂ) (Q : Matrix (Fin b) (Fin c) ℂ),
          (∑ i : Fin a, ∑ j : Fin b, P i j • lb i.1 j.1) *
            (∑ k : Fin b, ∑ l : Fin c, Q k l • lb k.1 l.1) =
          ∑ i : Fin a, ∑ l : Fin c, (P * Q) i l • lb i.1 l.1 := fun {a b c} P Q => by
        have hr1 : ∀ k : Fin b, ∀ l : Fin c,
            (∑ i : Fin a, ∑ j : Fin b, P i j • lb i.1 j.1) * (Q k l • lb k.1 l.1) =
              ∑ i : Fin a, (P i k * Q k l) • lb i.1 l.1 := fun k l => by
          rw [sum_mul]; refine sum_congr rfl fun i _ => ?_
          rw [sum_mul, sum_eq_single k
            (fun j _ hjk => by
              rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, la8,
                if_neg (Fin.val_ne_of_ne hjk), smul_zero, smul_zero])
            (fun h => (h (mem_univ k)).elim)]
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, la8, if_pos rfl, smul_smul, mul_comm]
        have h1 : (∑ i : Fin a, ∑ l : Fin c, (P * Q) i l • lb i.1 l.1) =
            ∑ i : Fin a, ∑ k : Fin b, ∑ l : Fin c, (P i k * Q k l) • lb i.1 l.1 :=
          sum_congr rfl fun i _ => by
            simp only [mul_apply, sum_smul]
            exact sum_comm (s := univ) (t := univ)
        have h2 : (∑ k : Fin b, ∑ i : Fin a, ∑ l : Fin c, (P i k * Q k l) • lb i.1 l.1) =
            ∑ k : Fin b, ∑ l : Fin c, ∑ i : Fin a, (P i k * Q k l) • lb i.1 l.1 :=
          sum_congr rfl fun k _ => sum_comm
        have h3 : (∑ i : Fin a, ∑ j : Fin b, P i j • lb i.1 j.1) *
            (∑ k : Fin b, ∑ l : Fin c, Q k l • lb k.1 l.1) =
            ∑ k : Fin b, ∑ l : Fin c, ∑ i : Fin a, (P i k * Q k l) • lb i.1 l.1 := by
          rw [mul_sum]; exact sum_congr rfl fun k _ => by
            rw [mul_sum]; exact sum_congr rfl fun l _ => hr1 k l
        rw [h3, h1, sum_comm (s := (univ : Finset (Fin a))), h2]
      have huv_eq : uOp * vOp = la M E := by
        have hUV' : U * V = E := hUV
        rw [← hUV']; exact hrect U V
      have hvu_eq : vOp * uOp = ld r := by
        have hVU' : V * U = (1 : Matrix (Fin r) (Fin r) ℂ) := hVU
        rw [lac, ← hVU']; exact hrect V U
      have hmvn : IdemMvN
          (⟨1, Matrix.of fun _ _ =>
            ⟨la M E, ll (lz M E)⟩,
            Matrix.ext fun _ _ => Subtype.ext (by
              simp [mul_apply, ← laj, hE])⟩ : IdemMat ↥CAlg)
          ⟨1, Matrix.of fun _ _ =>
            ⟨ld r, ll (by
              rw [lac]; exact lz r 1)⟩,
            Matrix.ext fun _ _ => Subtype.ext (by
              simp [mul_apply, lak])⟩ :=
        ⟨Matrix.of fun _ _ => ⟨uOp, ll huK⟩, Matrix.of fun _ _ => ⟨vOp, ll hvK⟩,
         Matrix.ext fun _ _ => Subtype.ext (by simp [mul_apply, huv_eq]),
         Matrix.ext fun _ _ => Subtype.ext (by simp [mul_apply, hvu_eq])⟩
      rw [lab hmvn]; exact hproj_r r
  let uM : Matrix (Fin n) (Fin 1) ↥CAlg := Matrix.of fun i _ =>
    ⟨∑ a : Fin N, ∑ q : Fin (n * N), E (finProdFinEquiv (i, a)) q • lb a.1 q.1,
      ll (ld7 _ _ fun _ _ =>
        ld7 _ _ fun _ _ => lat _ (lu _ _))⟩
  let vM : Matrix (Fin 1) (Fin n) ↥CAlg := Matrix.of fun _ j =>
    ⟨∑ p : Fin (n * N), ∑ b : Fin N, E p (finProdFinEquiv (j, b)) • lb p.1 b.1,
      ll (ld7 _ _ fun _ _ =>
        ld7 _ _ fun _ _ => lat _ (lu _ _))⟩
  rw [lab (q := (⟨1, Matrix.of fun _ _ =>
    ⟨la (n * N) E, ll (lz (n * N) E)⟩, Matrix.ext fun _ _ => Subtype.ext (by
      simp [mul_apply, ← laj, hE])⟩ : IdemMat ↥CAlg)) ?_]
  · exact hfinMat_mem (n * N) E hE
  refine ⟨uM, vM, Matrix.ext fun i j => Subtype.ext ?_, Matrix.ext fun _ _ => Subtype.ext ?_⟩
  · simp only [mul_apply, Fin.sum_univ_one, uM, vM, of_apply, li, zero_smul, zero_add]
    change (∑ a : Fin N, ∑ q : Fin (n * N), E (finProdFinEquiv (i, a)) q • lb a.1 q.1) *
      (∑ p : Fin (n * N), ∑ b : Fin N, E p (finProdFinEquiv (j, b)) • lb p.1 b.1) =
      la N (lw E i j)
    have hEij : ∀ a b : Fin N,
        ∑ q : Fin (n * N), E (finProdFinEquiv (i, a)) q * E q (finProdFinEquiv (j, b)) =
          E (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) := fun a b => by
      simpa [mul_apply] using
        congrFun (congrFun hE (finProdFinEquiv (i, a))) (finProdFinEquiv (j, b))
    have h1 : ∀ p : Fin (n * N), ∀ b : Fin N,
        (∑ a : Fin N, ∑ q : Fin (n * N), E (finProdFinEquiv (i, a)) q • lb a.1 q.1) *
          (E p (finProdFinEquiv (j, b)) • lb p.1 b.1) =
        ∑ a : Fin N, (E (finProdFinEquiv (i, a)) p * E p (finProdFinEquiv (j, b))) •
          lb a.1 b.1 := fun p b => by
      rw [sum_mul]; refine sum_congr rfl fun a _ => ?_
      rw [sum_mul, sum_eq_single p
        (fun q _ hqp => by
          rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, la8,
            if_neg (Fin.val_ne_of_ne hqp), smul_zero, smul_zero])
        (fun h => (h (mem_univ p)).elim)]
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, la8, if_pos rfl, smul_smul, mul_comm]
    have h2 : (∑ a : Fin N, ∑ q : Fin (n * N), E (finProdFinEquiv (i, a)) q • lb a.1 q.1) *
        (∑ p : Fin (n * N), ∑ b : Fin N, E p (finProdFinEquiv (j, b)) • lb p.1 b.1) =
        ∑ p : Fin (n * N), ∑ b : Fin N, ∑ a : Fin N,
          (E (finProdFinEquiv (i, a)) p * E p (finProdFinEquiv (j, b))) • lb a.1 b.1 := by
      rw [mul_sum]; exact sum_congr rfl fun p _ => by
        rw [mul_sum]; exact sum_congr rfl fun b _ => h1 p b
    have h3 : la N (lw E i j) = ∑ p : Fin (n * N), ∑ a : Fin N, ∑ b : Fin N,
          (E (finProdFinEquiv (i, a)) p * E p (finProdFinEquiv (j, b))) • lb a.1 b.1 := by
      have h3a : la N (lw E i j) = ∑ a : Fin N, ∑ p : Fin (n * N), ∑ b : Fin N,
            (E (finProdFinEquiv (i, a)) p * E p (finProdFinEquiv (j, b))) • lb a.1 b.1 :=
        sum_congr rfl fun a _ =>
          (sum_congr rfl fun b _ => by
            simp only [lw, of_apply]; rw [← hEij a b, sum_smul]).trans
            sum_comm
      rw [h3a, sum_comm]
    rw [h2, h3]; exact sum_congr rfl fun p _ => sum_comm
  · have hsub : ((vM * uM) 0 0).1 = ∑ i : Fin n,
        (∑ p : Fin (n * N), ∑ b : Fin N, E p (finProdFinEquiv (i, b)) • lb p.1 b.1) *
        (∑ a : Fin N, ∑ q : Fin (n * N), E (finProdFinEquiv (i, a)) q • lb a.1 q.1) := by
      simp [mul_apply, vM, uM]
    change ((vM * uM) _ _).1 = la (n * N) E
    have h00 : ∀ a b : Fin 1, ((vM * uM) a b).1 = ((vM * uM) 0 0).1 := fun a b => by
      fin_cases a; fin_cases b; rfl
    rw [h00, hsub]
    have hEpq : ∀ p q : Fin (n * N), ∑ i : Fin n, ∑ b : Fin N,
          E p (finProdFinEquiv (i, b)) * E (finProdFinEquiv (i, b)) q = E p q := fun p q => by
      have h1 := Fintype.sum_prod_type (fun s : Fin n × Fin N =>
        E p (finProdFinEquiv s) * E (finProdFinEquiv s) q)
      have h2 := Equiv.sum_comp finProdFinEquiv (fun r : Fin (n * N) => E p r * E r q)
      have h3 : ∑ r : Fin (n * N), E p r * E r q = E p q := congrFun (congrFun hE p) q
      exact h1.symm.trans (h2.trans h3)
    have hterm : ∀ i : Fin n,
        (∑ p : Fin (n * N), ∑ b : Fin N, E p (finProdFinEquiv (i, b)) • lb p.1 b.1) *
        (∑ a : Fin N, ∑ q : Fin (n * N), E (finProdFinEquiv (i, a)) q • lb a.1 q.1) =
        ∑ p : Fin (n * N), ∑ q : Fin (n * N),
          (∑ b : Fin N, E p (finProdFinEquiv (i, b)) * E (finProdFinEquiv (i, b)) q) •
            lb p.1 q.1 := fun i => by
      have h1 : ∀ a : Fin N, ∀ q : Fin (n * N),
          (∑ p : Fin (n * N), ∑ b : Fin N, E p (finProdFinEquiv (i, b)) • lb p.1 b.1) *
            (E (finProdFinEquiv (i, a)) q • lb a.1 q.1) =
          ∑ p : Fin (n * N), (E p (finProdFinEquiv (i, a)) * E (finProdFinEquiv (i, a)) q) •
            lb p.1 q.1 := fun a q => by
        rw [sum_mul]; refine sum_congr rfl fun p _ => ?_
        rw [sum_mul, sum_eq_single a
          (fun b _ hba => by
            rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, la8,
              if_neg (Fin.val_ne_of_ne hba), smul_zero, smul_zero])
          (fun h => (h (mem_univ a)).elim)]
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, la8, if_pos rfl, smul_smul, mul_comm]
      have h2 : (∑ p : Fin (n * N), ∑ b : Fin N, E p (finProdFinEquiv (i, b)) • lb p.1 b.1) *
          (∑ a : Fin N, ∑ q : Fin (n * N), E (finProdFinEquiv (i, a)) q • lb a.1 q.1) =
          ∑ a : Fin N, ∑ q : Fin (n * N), ∑ p : Fin (n * N),
            (E p (finProdFinEquiv (i, a)) * E (finProdFinEquiv (i, a)) q) • lb p.1 q.1 := by
        rw [mul_sum]; exact sum_congr rfl fun a _ => by
          rw [mul_sum]; exact sum_congr rfl fun q _ => h1 a q
      have h3 : (∑ p : Fin (n * N), ∑ q : Fin (n * N),
          (∑ b : Fin N, E p (finProdFinEquiv (i, b)) * E (finProdFinEquiv (i, b)) q) •
            lb p.1 q.1) =
          ∑ a : Fin N, ∑ p : Fin (n * N), ∑ q : Fin (n * N),
            (E p (finProdFinEquiv (i, a)) * E (finProdFinEquiv (i, a)) q) • lb p.1 q.1 := by
        have h3a : (∑ p : Fin (n * N), ∑ q : Fin (n * N),
            (∑ b : Fin N, E p (finProdFinEquiv (i, b)) * E (finProdFinEquiv (i, b)) q) •
              lb p.1 q.1) =
            ∑ p : Fin (n * N), ∑ a : Fin N, ∑ q : Fin (n * N),
              (E p (finProdFinEquiv (i, a)) * E (finProdFinEquiv (i, a)) q) • lb p.1 q.1 :=
          sum_congr rfl fun p _ => by
            simp only [sum_smul]
            exact sum_comm (s := univ) (t := univ)
        rw [h3a, sum_comm]
      rw [h2, h3]; exact sum_congr rfl fun a _ => sum_comm
    simp_rw [hterm]
    have hf : la (n * N) E = ∑ i : Fin n, ∑ p : Fin (n * N), ∑ q : Fin (n * N),
          (∑ b : Fin N, E p (finProdFinEquiv (i, b)) * E (finProdFinEquiv (i, b)) q) •
            lb p.1 q.1 := by
      have hf1 : la (n * N) E = ∑ p : Fin (n * N), ∑ i : Fin n, ∑ q : Fin (n * N),
            (∑ b : Fin N, E p (finProdFinEquiv (i, b)) * E (finProdFinEquiv (i, b)) q) •
              lb p.1 q.1 :=
        sum_congr rfl fun p _ =>
          (sum_congr rfl fun q _ => by rw [← hEpq p q, sum_smul]).trans
            sum_comm
      rw [hf1, sum_comm]
    rw [hf]
lemma lk6 (x : K0 ↥CAlg) : x ∈ lb5 := by
  have hf1 : ln (l0 ↥CAlg 1) ∈ lb5 := AddSubgroup.subset_closure (Set.mem_insert _ _)
  have he0 : ln ldp ∈ lb5 := AddSubgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hfree : ∀ r : ℕ, ln (l0 ↥CAlg r) ∈ lb5 := fun r => by
    induction r with
    | zero =>
      have hz : l0 ↥CAlg 0 = lcs ↥CAlg := lbv rfl fun i => i.elim0
      rw [hz, lex]; exact lb5.zero_mem
    | succ r ih =>
      have hmvn : IdemMvN (l0 ↥CAlg (r + 1))
          (l5 (l0 ↥CAlg r) (l0 ↥CAlg 1)) :=
        lc3 (Equiv.refl (Fin (r + 1))) <| Matrix.ext fun (i j : Fin (r + 1)) => by
          show (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ↥CAlg) i j =
            fromBlocks (1 : Matrix (Fin r) (Fin r) ↥CAlg) 0 0
              (1 : Matrix (Fin 1) (Fin 1) ↥CAlg) (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
          by_cases hij : i = j
          · subst hij; cases finSumFinEquiv.symm i <;> simp [fromBlocks]
          · have hne : finSumFinEquiv.symm i ≠ finSumFinEquiv.symm j :=
              fun h => hij (finSumFinEquiv.symm.injective h)
            rw [one_apply_ne hij]
            cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
              simp_all [fromBlocks]
      rw [lab hmvn, lbw]; exact lb5.add_mem ih hf1
  have hfinBlock_mem := lj7
  have hscalar_mem : ∀ (p₀ : IdemMat ℂ),
      ln (idemMap (Algebra.ofId ℂ ↥CAlg).toRingHom p₀) ∈ lb5 := fun p₀ => by
    obtain ⟨U, V, hUV, hVU⟩ := lg8 p₀
    let r := Module.finrank ℂ (LinearMap.range (toLin' p₀.e))
    have hmvn : IdemMvN (idemMap (Algebra.ofId ℂ ↥CAlg).toRingHom p₀)
        (idemMap (Algebra.ofId ℂ ↥CAlg).toRingHom (l0 ℂ r)) :=
      ⟨U.map (Algebra.ofId ℂ ↥CAlg).toRingHom, V.map (Algebra.ofId ℂ ↥CAlg).toRingHom,
        Matrix.ext fun i j => by
          show ∑ k, algebraMap ℂ ↥CAlg (U i k) * algebraMap ℂ ↥CAlg (V k j) =
            algebraMap ℂ ↥CAlg (p₀.e i j)
          simp_rw [← map_mul, ← map_sum]
          exact congrArg (algebraMap ℂ ↥CAlg) (congrFun (congrFun hUV i) j),
        Matrix.ext fun i j => by
          show ∑ k, algebraMap ℂ ↥CAlg (V i k) * algebraMap ℂ ↥CAlg (U k j) =
            algebraMap ℂ ↥CAlg ((1 : Matrix (Fin r) (Fin r) ℂ) i j)
          simp_rw [← map_mul, ← map_sum]
          exact congrArg (algebraMap ℂ ↥CAlg) (congrFun (congrFun hVU i) j)⟩
    have hfr : idemMap (Algebra.ofId ℂ ↥CAlg).toRingHom (l0 ℂ r) = l0 ↥CAlg r :=
      lbv rfl fun (i j : Fin r) => by
        change algebraMap ℂ ↥CAlg ((1 : Matrix (Fin r) (Fin r) ℂ) i j) =
          (1 : Matrix (Fin r) (Fin r) ↥CAlg) i j
        by_cases hij : i = j
        · subst hij; simp
        · rw [one_apply_ne hij, one_apply_ne hij, map_zero]
    rw [lab hmvn, hfr]; exact hfree r
  refine lg7 lb5 (fun p => ?_) x
  obtain ⟨N, r, hr_ad, hmvn⟩ := lbl p
  rw [lab hmvn]
  let n := r.n
  let c : Matrix (Fin n) (Fin n) ℂ := r.e.map l7
  have hc : c * c = c := ldo r
  let eN := la1 N r
  have heN : eN * eN = eN := lgu hr_ad
  let tail : Matrix (Fin n) (Fin n) ↥CAlg := Matrix.of fun i j => li N (c i j) 0
  let head : Matrix (Fin n) (Fin n) ↥CAlg := Matrix.of fun i j =>
    li N 0 (lw eN i j)
  let cHead : Matrix (Fin n) (Fin n) ↥CAlg := Matrix.of fun i j =>
    li N 0 (c i j • (1 : Matrix (Fin N) (Fin N) ℂ))
  have hsum_mk : ∀ (a₁ a₂ : ℂ) (B₁ B₂ : Matrix (Fin N) (Fin N) ℂ), li N a₁ B₁ + li N a₂ B₂ =
        li N (a₁ + a₂) (B₁ + B₂) := fun a₁ a₂ B₁ B₂ =>
    Subtype.ext <| by
      change (a₁ • (1 - ld N) + la N B₁) + (a₂ • (1 - ld N) + la N B₂) =
        (a₁ + a₂) • (1 - ld N) + la N (B₁ + B₂)
      rw [add_smul, lbn]; abel
  have hmul_mat : ∀ (a₁ a₂ : Matrix (Fin n) (Fin n) ℂ)
      (B₁ B₂ : Matrix (Fin n) (Fin n) (Matrix (Fin N) (Fin N) ℂ)),
      (Matrix.of fun i j => li N (a₁ i j) (B₁ i j)) *
      (Matrix.of fun i j => li N (a₂ i j) (B₂ i j)) =
      Matrix.of fun i j => li N ((a₁ * a₂) i j) ((B₁ * B₂) i j) :=
    fun a₁ a₂ B₁ B₂ => Matrix.ext fun i j => by
      simp only [mul_apply, of_apply, ld8]
      clear tail head cHead
      induction (univ : Finset (Fin n)) using Finset.induction_on with
      | empty => apply Subtype.ext; simp [li, laf]
      | insert k s hk ih => rw [sum_insert hk, sum_insert hk, sum_insert hk, ih, hsum_mk]
  have htail_idem : tail * tail = tail := by
    simpa [tail, hc] using hmul_mat c c 0 0
  have heN' : lw eN * lw eN = lw eN := by
    have : l8 (lw eN * lw eN) = l8 (lw eN) := by
      rw [ld2, lji, heN]
    simpa [leu] using congrArg lw this
  have hhead_idem : head * head = head := by
    simpa [head, heN'] using hmul_mat 0 0 (lw eN) (lw eN)
  have hcB_mul : (Matrix.of fun i j => c i j • (1 : Matrix (Fin N) (Fin N) ℂ)) *
      (Matrix.of fun i j => c i j • (1 : Matrix (Fin N) (Fin N) ℂ)) =
      Matrix.of fun i j => c i j • (1 : Matrix (Fin N) (Fin N) ℂ) := Matrix.ext fun i j => by
    have hcij : ∑ k : Fin n, c i k * c k j = c i j := by
      simpa [mul_apply] using congrFun (congrFun hc i) j
    simp only [mul_apply, of_apply, smul_mul_smul_comm, mul_one, ← sum_smul, hcij]
  have hcHead_idem : cHead * cHead = cHead := by
    simpa [cHead, hcB_mul] using hmul_mat 0 0
      (Matrix.of fun i j => c i j • 1) (Matrix.of fun i j => c i j • 1)
  have hr_split : ln r = ln ⟨n, tail, htail_idem⟩ + ln ⟨n, head, hhead_idem⟩ := by
    have horth1 : tail * head = 0 := by
      refine (hmul_mat c 0 0 (lw eN)).trans (Matrix.ext fun i j => Subtype.ext <| by simp [li, laf])
    have horth2 : head * tail = 0 := by
      refine (hmul_mat 0 c (lw eN) 0).trans (Matrix.ext fun i j => Subtype.ext <| by simp [li, laf])
    have hreq : r.e = tail + head := Matrix.ext fun i j => by
      conv_lhs => rw [hr_ad i j]
      simp [tail, head, hsum_mk, c, eN, la1, leu]
    have hmvn1 := lck tail head htail_idem hhead_idem horth1 horth2
      (by rw [← hreq]; exact r.idem)
    have hidem_eq : r = ⟨n, tail + head, by rw [← hreq]; exact r.idem⟩ :=
      lbv rfl fun i j => congrFun (congrFun hreq i) j
    rw [hidem_eq, lab hmvn1, lbw]
  have htail_add : ln ⟨n, tail, htail_idem⟩ + ln ⟨n, cHead, hcHead_idem⟩ =
      ln (idemMap (Algebra.ofId ℂ ↥CAlg).toRingHom ⟨n, c, hc⟩) := by
    have horth1 : tail * cHead = 0 := by
      refine (hmul_mat c 0 0 (Matrix.of fun i j => c i j • 1)).trans (Matrix.ext fun i j =>
        Subtype.ext <| by simp [li, laf])
    have horth2 : cHead * tail = 0 := by
      refine (hmul_mat 0 c (Matrix.of fun i j => c i j • 1) 0).trans (Matrix.ext fun i j =>
        Subtype.ext <| by simp [li, laf])
    have hsum_eq : tail + cHead = (idemMap (Algebra.ofId ℂ ↥CAlg).toRingHom ⟨n, c, hc⟩).e :=
      Matrix.ext fun i j => Subtype.ext <| by
        simp only [Matrix.add_apply, tail, cHead, of_apply, hsum_mk, add_zero, zero_add,
          idemMap, map_apply]
        change c i j • (1 - ld N) + la N (c i j • 1) = c i j • (1 : BH)
        rw [lcn, ← lac, smul_sub, sub_add_cancel]
    have hmvn2 := lck tail cHead htail_idem hcHead_idem horth1 horth2
      (by rw [hsum_eq]; exact (idemMap (Algebra.ofId ℂ ↥CAlg).toRingHom ⟨n, c, hc⟩).idem)
    have hidem_eq : idemMap (Algebra.ofId ℂ ↥CAlg).toRingHom ⟨n, c, hc⟩ =
        ⟨n, tail + cHead, by rw [hsum_eq]; exact (idemMap _ ⟨n, c, hc⟩).idem⟩ :=
      lbv rfl fun i j => (congrFun (congrFun hsum_eq i) j).symm
    rw [hidem_eq, lab hmvn2, lbw]
  have hhead_in : ln ⟨n, head, hhead_idem⟩ ∈ lb5 := hfinBlock_mem n N eN heN
  have hcHead_in : ln ⟨n, cHead, hcHead_idem⟩ ∈ lb5 := by
    let cPack := l8 (Matrix.of fun i j : Fin n => c i j • (1 : Matrix (Fin N) (Fin N) ℂ))
    have hcPack : cPack * cPack = cPack := by simp [cPack, ← ld2, hcB_mul]
    have h := hfinBlock_mem n N cPack hcPack
    convert h using 2
    exact lbv rfl fun i j => by simp [cHead, cPack, leu]
  have htail_in : ln ⟨n, tail, htail_idem⟩ ∈ lb5 := by
    have : ln ⟨n, tail, htail_idem⟩ = ln (idemMap (Algebra.ofId ℂ ↥CAlg).toRingHom ⟨n, c, hc⟩) -
          ln ⟨n, cHead, hcHead_idem⟩ := eq_sub_of_add_eq htail_add
    rw [this]; exact lb5.sub_mem (hscalar_mem ⟨n, c, hc⟩) hcHead_in
  rw [hr_split]; exact lb5.add_mem htail_in hhead_in
lemma lj8 {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    mapK0 (iotaQ hq0 hq1).toRingHom (ln (laz q)) + ln ldp = ln (l0 ↥CAlg 1) := by
  let sd : ℕ → ℂ := fun n => if n = 0 then 0 else (Real.sqrt (1 - q ^ (2 * n)) : ℂ)
  have hsd_le : ∀ n, ‖sd n‖ ≤ 1 := fun n => by
    by_cases hn : n = 0
    · simp [sd, hn]
    · simp only [sd, if_neg hn, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr (by linarith [pow_nonneg hq0.le (2 * n)])
  let sOp : BH := leh sd zero_le_one hsd_le
  have hsK : sOp - (1 : BH) ∈ KSet := by
    let sd1 : ℕ → ℂ := fun n => sd n - 1
    have hsd1_le : ∀ n, ‖sd1 n‖ ≤ 2 := fun n =>
      (norm_sub_le _ _).trans (by linarith [hsd_le n, norm_one (α := ℂ)])
    have heq : sOp - 1 = leh sd1 (by norm_num) hsd1_le := by
      refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun n => ?_
      simp [sOp, sd1, la0, sub_mul]
    have htend : Tendsto sd1 atTop (nhds 0) := by
      have hq2 : Tendsto (fun n : ℕ => q ^ (2 * n)) atTop (nhds 0) := by
        simpa [pow_mul] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q) (by nlinarith : q ^ 2 < 1)
      have hsq : Tendsto (fun n : ℕ => Real.sqrt (1 - q ^ (2 * n)) - 1)
          atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => 1 - q ^ (2 * n)) atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub hq2
        simpa using ((Real.continuous_sqrt.tendsto 1).comp h1).sub_const 1
      have hc : Tendsto (fun n : ℕ => ((Real.sqrt (1 - q ^ (2 * n)) - 1 : ℝ) : ℂ))
          atTop (nhds 0) := by
        simpa only [Function.comp_def,
          Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp hsq
      refine hc.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
      have hne : n ≠ 0 := by omega
      simp [sd1, sd, hne]
    rw [heq]
    exact lc1.mem_of_tendsto (lhk sd1 _ hsd1_le htend)
      (Eventually.of_forall fun N =>
        ld7 _ _ fun n _ => lat _ (lu n n))
  let cS : ↥CAlg := ⟨sOp, ⟨1, by rw [one_smul]; exact hsK⟩⟩
  let td : ℕ → ℂ := fun n => ((q ^ (n + 1) : ℝ) : ℂ)
  have htd_le : ∀ n, ‖td n‖ ≤ 1 := fun n => by
    simp only [td, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hq0.le _)]
    exact pow_le_one₀ hq0.le hq1.le
  let tOp : BH := lhj td zero_le_one htd_le
  have htK : tOp ∈ KSet := by
    have hrt : le0 td zero_le_one htd_le ∈ KSet := by
      have htend : Tendsto td atTop (nhds 0) := by
        have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp
          (tendsto_add_atTop_nat 1)
        simpa only [td, Function.comp_def,
          Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp h1
      exact lc1.mem_of_tendsto (lgs td _ htd_le htend)
        (Eventually.of_forall fun N =>
          ld7 _ _ fun n _ => lat _ (lu (n + 1) n))
    have hst : star (le0 td zero_le_one htd_le) = tOp := by
      rw [lfb]; refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun n => ?_
      simp [tOp, td, ld6]
    rw [← hst]; exact lgg hrt
  let cT : ↥CAlg := ⟨tOp, ll htK⟩
  have hcS_star : star cS = cS := Subtype.ext <| by
    change star sOp = sOp; rw [ll1]
    refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun n => ?_
    by_cases hn : n = 0 <;> simp [sOp, sd, hn, la0]
  have hcS_sq : cS * cS = 1 - cA hq0 hq1 := Subtype.ext <| by
    refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun n => ?_
    change (sOp (sOp x) : ℕ → ℂ) n = x n - (lg3 hq0 hq1 x : ℕ → ℂ) n
    simp only [sOp, lg3, la0, ← mul_assoc]
    rcases n with _ | n
    · simp [sd]
    · have hsq1 : ((Real.sqrt (1 - q ^ (2 * (n + 1))) : ℂ) *
          (Real.sqrt (1 - q ^ (2 * (n + 1))) : ℂ)) = 1 - ((q ^ (2 * (n + 1)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)),
          Complex.ofReal_sub, Complex.ofReal_one]
      simp only [sd, Nat.succ_ne_zero, if_false, hsq1]; ring
  have hcST : cS * star cT = cB hq0 hq1 := Subtype.ext <| by
    refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun k => ?_
    change (sOp ((star tOp) x) : ℕ → ℂ) k = (lgi hq0 hq1 x : ℕ → ℂ) k
    rw [show star tOp = star (lhj td zero_le_one htd_le) from rfl, li5]
    cases k with
    | zero => simp [sOp, lgi, la0, lag, lan]
    | succ n =>
      simp only [sOp, lgi, la0, lag, lan, sd, td, Nat.succ_ne_zero,
        if_false, Complex.star_def, Complex.conj_ofReal, ← mul_assoc]
      congr 1
      have h1 : Real.sqrt (1 - q ^ (2 * (n + 1))) * q ^ (n + 1) = lcg q n := by
        rw [lcg, mul_comm, Real.sqrt_mul (pow_nonneg hq0.le _),
          show 2 * (n + 1) = (n + 1) * 2 by ring, pow_mul, Real.sqrt_sq (pow_nonneg hq0.le _),
          mul_comm]
      have hc := congrArg (fun r : ℝ => (r : ℂ)) h1
      simpa using hc
  have hcTS : cT * cS = star (cB hq0 hq1) := by
    have h := congrArg star hcST
    simpa [star_mul, hcS_star] using h
  have hcTTs : cT * star cT = xi q • cA hq0 hq1 := Subtype.ext <| by
    refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun n => ?_
    change (tOp ((star tOp) x) : ℕ → ℂ) n = xi q * (lg3 hq0 hq1 x : ℕ → ℂ) n
    rw [show star tOp = star (lhj td zero_le_one htd_le) from rfl, li5]
    simp only [tOp, lg3, ld6, lag, lan, la0, td, xi,
      Complex.star_def, Complex.conj_ofReal, ← mul_assoc]
    congr 1
    rw [← Complex.ofReal_mul, ← pow_add, show n + 1 + (n + 1) = 2 + 2 * n by omega,
      pow_add, Complex.ofReal_mul, Complex.ofReal_pow]
  let e00 : ↥CAlg := ⟨lb 0 0, ll (lu 0 0)⟩
  have hsum1 : cS * cS + star cT * cT = 1 - e00 := Subtype.ext <| by
    refine ContinuousLinearMap.ext fun x => lp.ext <| funext fun k => ?_
    change (sOp (sOp x) : ℕ → ℂ) k + ((star tOp) (tOp x) : ℕ → ℂ) k = x k - (lb 0 0 x : ℕ → ℂ) k
    rw [show star tOp = star (lhj td zero_le_one htd_le) from rfl, li5]
    cases k with
    | zero => simp [sOp, tOp, sd, la0, lag, lan, l3]
    | succ n =>
      have hsq1 : (Real.sqrt (1 - q ^ (2 * (n + 1))) : ℂ) *
          (Real.sqrt (1 - q ^ (2 * (n + 1))) : ℂ) = 1 - ((q ^ (2 * (n + 1)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)),
          Complex.ofReal_sub, Complex.ofReal_one]
      have hsq2 : ((q ^ (n + 1) : ℝ) : ℂ) * ((q ^ (n + 1) : ℝ) : ℂ) =
          ((q ^ (2 * (n + 1)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← pow_add, show n + 1 + (n + 1) = 2 * (n + 1) by omega]
      simp only [sOp, tOp, sd, td, Nat.succ_ne_zero, if_false, la0, lag,
        lan, ld6, l3, sub_zero, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, hsq1, hsq2]
      ring
  have he1 : (1 - e00) * (1 - e00) = 1 - e00 := Subtype.ext <| by
    change (1 - lb 0 0) * (1 - lb 0 0) = 1 - lb 0 0
    simp [mul_sub, sub_mul, la8]
  let p1 : IdemMat ↥CAlg :=
    ⟨1, Matrix.of fun _ _ => 1 - e00, Matrix.ext fun _ _ => by simp [mul_apply, he1]⟩
  let uM : Matrix (Fin 2) (Fin 1) ↥CAlg := Matrix.of fun i _ => if i = 0 then cS else cT
  let vM : Matrix (Fin 1) (Fin 2) ↥CAlg := Matrix.of fun _ j => if j = 0 then cS else star cT
  have hmvn1 : IdemMvN (idemMap (iotaQ hq0 hq1).toRingHom (laz q)) p1 := by
    have hBs : iotaQ hq0 hq1 (pBs q) = star (cB hq0 hq1) := by
      rw [show pBs q = star (pB q) from (lgl q).symm, map_star, lhl]
    refine ⟨uM, vM, Matrix.ext fun (i j : Fin 2) => ?_, Matrix.ext fun (i j : Fin 1) => ?_⟩
    · change (uM * vM) i j = iotaQ hq0 hq1 (lb7 q i j)
      rw [mul_apply, Fin.sum_univ_one]
      fin_cases i <;> fin_cases j <;>
        simp [uM, vM, lb7, hcS_sq, hcST, hcTS, hcTTs, lki, lhl, hBs]
    · change (vM * uM) i j = 1 - e00
      rw [mul_apply, Fin.sum_univ_two]
      fin_cases i; fin_cases j; simp [uM, vM, hsum1]
  have hmvn2 : IdemMvN (l0 ↥CAlg 1) (l5 p1 ldp) := by
    let a1 : Matrix (Fin 1) (Fin 1) ↥CAlg := p1.e
    let b1 : Matrix (Fin 1) (Fin 1) ↥CAlg := ldp.e
    have horth1 : a1 * b1 = 0 := Matrix.ext fun _ _ => Subtype.ext <| by
      simp only [a1, b1, p1, ldp, e00, mul_apply, Fin.sum_univ_one, of_apply, Matrix.zero_apply]
      change (1 - lb 0 0) * lb 0 0 = 0; simp [sub_mul, la8]
    have horth2 : b1 * a1 = 0 := Matrix.ext fun _ _ => Subtype.ext <| by
      simp only [a1, b1, p1, ldp, e00, mul_apply, Fin.sum_univ_one, of_apply, Matrix.zero_apply]
      change lb 0 0 * (1 - lb 0 0) = 0; simp [mul_sub, la8]
    have hadd_eq : a1 + b1 = 1 := Matrix.ext fun i j => by
      fin_cases i; fin_cases j; change (1 - e00) + e00 = 1; exact sub_add_cancel 1 e00
    have h0 := lck a1 b1 p1.idem ldp.idem horth1 horth2
      (by rw [hadd_eq, Matrix.mul_one])
    have heq : l0 ↥CAlg 1 = ⟨1, a1 + b1, by rw [hadd_eq, Matrix.mul_one]⟩ :=
      lbv rfl fun i j => (congrFun (congrFun hadd_eq i) j).symm
    rw [heq]; exact h0
  rw [lec, lab hmvn1, lab hmvn2, lbw]
theorem iotaQ_mapK0_bijective {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Function.Bijective (mapK0 (iotaQ hq0 hq1).toRingHom) := by
  let φ := mapK0 (iotaQ hq0 hq1).toRingHom
  have hmap1 : φ (ln (l0 (Podles q) 1)) = ln (l0 ↥CAlg 1) := by
    rw [lec]
    congr 1
    exact lbv rfl fun (i j : Fin 1) => by
      fin_cases i; fin_cases j; change (iotaQ hq0 hq1) 1 = 1; exact map_one _
  have hrel := lj8 hq0 hq1
  refine ⟨?_, ?_⟩
  · -- Injectivity via lea : K0 ↥CAlg →+ ℤ × ℤ and podles_k0_generated
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hmem : x ∈ lbk q := podles_k0_generated hq0 hq1 x
    have hspan : ∃ a b : ℤ, x = a • ln (l0 (Podles q) 1) + b • ln (laz q) := by
      refine AddSubgroup.closure_induction
        (fun y hy => ?_)
        ⟨0, 0, by simp⟩
        (fun _ _ _ _ ⟨a₁, b₁, h₁⟩ ⟨a₂, b₂, h₂⟩ =>
          ⟨a₁ + a₂, b₁ + b₂, by rw [h₁, h₂, add_zsmul, add_zsmul]; abel⟩)
        (fun _ _ ⟨a, b, h⟩ => ⟨-a, -b, by rw [h, neg_zsmul, neg_zsmul]; abel⟩)
        hmem
      rcases hy with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    rcases hspan with ⟨a, b, rfl⟩
    have hinv_bp : lea (φ (ln (laz q))) = (1, -1) := by
      have h := congrArg lea hrel
      rw [map_add, llf, lhp] at h
      ext
      · have h1 : (lea (φ (ln (laz q)))).1 + 0 = 1 := congrArg Prod.fst h
        omega
      · have h2 : (lea (φ (ln (laz q)))).2 + 1 = 0 := congrArg Prod.snd h
        omega
    have h0 : lea (φ (a • ln (l0 (Podles q) 1) + b • ln (laz q))) =
        (0, 0) := by rw [hx, map_zero]; rfl
    rw [map_add, map_zsmul, map_zsmul, map_add, map_zsmul, map_zsmul, hmap1, lhp, hinv_bp] at h0
    have h1 : a * 1 + b * 1 = 0 := congrArg Prod.fst h0
    have h2 : a * 0 + b * (-1) = 0 := congrArg Prod.snd h0
    have hb : b = 0 := by omega
    have ha : a = 0 := by omega
    simp [ha, hb]
  · -- Surjectivity: both generators of K0 ↥CAlg lie in φ.range
    intro y
    have hy : y ∈ φ.range := by
      refine (AddSubgroup.closure_le φ.range).mpr ?_ (lk6 y)
      rintro _ (rfl | rfl)
      · exact ⟨ln (l0 (Podles q) 1), hmap1⟩
      · refine ⟨ln (l0 (Podles q) 1) - ln (laz q), ?_⟩
        rw [map_sub, hmap1]
        exact (eq_sub_of_add_eq' hrel).symm
    exact hy
lemma lgz {D₁ D₂ C : Type}
    [Ring D₁] [StarRing D₁] [Algebra ℂ D₁] [StarModule ℂ D₁]
    [Ring D₂] [StarRing D₂] [Algebra ℂ D₂] [StarModule ℂ D₂]
    [CStarAlgebra C] {ι : D₁ →⋆ₐ[ℂ] C}
    (hι : IsEnvelopingCStarCompletion C ι) (e : D₂ ≃⋆ₐ[ℂ] D₁) :
    IsEnvelopingCStarCompletion C (ι.comp e.toStarAlgHom) := by
  refine ⟨?_, fun E _ φ => ?_⟩
  · have hrng : Set.range (ι.comp e.toStarAlgHom) = Set.range ι := by
      ext c; exact ⟨fun ⟨x, hx⟩ => ⟨e x, hx⟩, fun ⟨y, hy⟩ => ⟨e.symm y, by simp [← hy]⟩⟩
    intro c
    have hc : c ∈ closure (Set.range ι) := hι.denseRange c
    rwa [← hrng] at hc
  · obtain ⟨ψ, hψ, huniq⟩ := hι.universal E (φ.comp e.symm.toStarAlgHom)
    refine ⟨ψ, StarAlgHom.ext fun x => by
        simpa [StarAlgHom.comp_apply] using DFunLike.congr_fun hψ (e x),
      fun ψ' hψ' => huniq ψ' (StarAlgHom.ext fun y => by
        simpa [StarAlgHom.comp_apply] using DFunLike.congr_fun hψ' (e.symm y))⟩
lemma lii {D C₁ C₂ : Type}
    [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]
    [CStarAlgebra C₁] [CStarAlgebra C₂]
    {ι₁ : D →⋆ₐ[ℂ] C₁} {ι₂ : D →⋆ₐ[ℂ] C₂}
    (h₁ : IsEnvelopingCStarCompletion C₁ ι₁) (h₂ : IsEnvelopingCStarCompletion C₂ ι₂) :
    ∃ e : C₁ ≃⋆ₐ[ℂ] C₂, e.toStarAlgHom.comp ι₁ = ι₂ := by
  obtain ⟨f, hf, _⟩ := h₁.universal C₂ ι₂
  obtain ⟨g, hg, _⟩ := h₂.universal C₁ ι₁
  have hgf : g.comp f = StarAlgHom.id ℂ C₁ := by
    have ⟨_, _, hu⟩ := h₁.universal C₁ ι₁
    refine (hu (g.comp f) ?_).trans (hu (StarAlgHom.id ℂ C₁) rfl).symm
    show (g.comp f).comp ι₁ = ι₁; rw [StarAlgHom.comp_assoc, hf, hg]
  have hfg : f.comp g = StarAlgHom.id ℂ C₂ := by
    have ⟨_, _, hu⟩ := h₂.universal C₂ ι₂
    refine (hu (f.comp g) ?_).trans (hu (StarAlgHom.id ℂ C₂) rfl).symm
    show (f.comp g).comp ι₂ = ι₂; rw [StarAlgHom.comp_assoc, hg, hf]
  exact ⟨
    { toFun := f
      invFun := g
      left_inv := fun x => DFunLike.congr_fun hgf x
      right_inv := fun y => DFunLike.congr_fun hfg y
      map_mul' := map_mul f
      map_add' := map_add f
      map_smul' := map_smul f
      map_star' := map_star f }, hf⟩
lemma lh4 {A B : Type} [AddCommMonoid A] [AddCommMonoid B]
    (e : A ≃+ B) (h : ¬ IsCancelAdd A) : ¬ IsCancelAdd B := fun hB => by
  have : IsLeftCancelAdd A := ⟨fun a b c (hab : a + b = a + c) => e.injective <|
    @add_left_cancel B _ hB.toIsLeftCancelAdd (e a) (e b) (e c)
      (by rw [← map_add, ← map_add, hab])⟩
  have : IsRightCancelAdd A := ⟨fun a b c (hab : b + a = c + a) => e.injective <|
    @add_right_cancel B _ hB.toIsRightCancelAdd (e b) (e a) (e c)
      (by rw [← map_add, ← map_add, hab])⟩
  exact h ⟨⟩
lemma lf4 {R S : Type} [Ring R] [Ring S]
    (e : R ≃+* S) (h : ¬ HasBassStableRankOne R) : ¬ HasBassStableRankOne S := fun hS =>
  h fun a₁ a₂ b₁ b₂ hab => by
    have h1 : e a₁ * e b₁ + e a₂ * e b₂ = 1 := by
      rw [← map_mul, ← map_mul, ← map_add, hab, map_one]
    obtain ⟨c, u, hcu⟩ := hS (e a₁) (e a₂) (e b₁) (e b₂) h1
    refine ⟨e.symm c, e.symm u, e.injective ?_⟩
    simpa [map_mul, map_add, map_one] using hcu
end CStarK0
end
end M444583

theorem OMA.solution : type_of% @OMA.S_mo_444583.main := by
  intro q hq0 hq1
  refine ⟨⟨M444583.Podles q, ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    ⟨M444583.podlesIsPodlesSphere q⟩⟩, ?_⟩
  intro D _ _ _ _ hD
  let eD : M444583.Podles q ≃⋆ₐ[ℂ] D := M444583.podlesStarAlgEquiv hD
  let ι₀ : D →⋆ₐ[ℂ] ↥M444583.CAlg := (M444583.iotaQ hq0 hq1).comp eD.symm.toStarAlgHom
  have hι₀_env : OMA.S_mo_444583.IsEnvelopingCStarCompletion ↥M444583.CAlg ι₀ :=
    M444583.lgz (M444583.iotaQ_enveloping hq0 hq1) eD.symm
  have hι₀_inj : Function.Injective ι₀ :=
    (M444583.iotaQ_injective hq0 hq1).comp eD.symm.injective
  have hι₀_k0 : Function.Bijective (OMA.S_mo_444583.mapK0 ι₀.toRingHom) := by
    have hring0 : ι₀.toRingHom =
        (M444583.iotaQ hq0 hq1).toRingHom.comp eD.symm.toRingEquiv.toRingHom := rfl
    rw [hring0, ← M444583.lij]
    exact (M444583.iotaQ_mapK0_bijective hq0 hq1).comp
      (M444583.lf8 eD.symm.toRingEquiv)
  refine ⟨⟨↥M444583.CAlg, inferInstance, ι₀, hι₀_env⟩,
    fun C _ ι hι => ?_,
    M444583.lh4 (M444583.lm6 eD.toRingEquiv)
      (M444583.podles_not_isCancelAdd hq0 hq1),
    M444583.lf4 eD.toRingEquiv
      (M444583.podles_not_hasBassStableRankOne q)⟩
  obtain ⟨eC, heC⟩ := M444583.lii hι₀_env hι
  refine ⟨?_, ?_⟩
  · rw [← heC]; exact eC.injective.comp hι₀_inj
  · have hring : ι.toRingHom = eC.toRingEquiv.toRingHom.comp ι₀.toRingHom := by
      ext x; exact (DFunLike.congr_fun heC x).symm
    rw [hring, ← M444583.lij]
    exact (M444583.lf8 eC.toRingEquiv).comp hι₀_k0
