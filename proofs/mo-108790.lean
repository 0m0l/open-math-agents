import OMAStatements.S_mo_108790
import Mathlib

-- Credit: @pankajarm

namespace X222W2H

open OMA.S_mo_108790

instance vZero {K : CRing} (V : KMod K) : Zero V.Carrier := ⟨V.zero⟩
instance vAdd {K : CRing} (V : KMod K) : Add V.Carrier := ⟨V.add⟩
instance vNeg {K : CRing} (V : KMod K) : Neg V.Carrier := ⟨V.neg⟩

instance vACG {K : CRing} (V : KMod K) : AddCommGroup V.Carrier where
  add_assoc := V.add_assoc
  zero_add := V.zero_add
  add_zero := fun a => (V.add_comm a V.zero).trans (V.zero_add a)
  add_comm := V.add_comm
  neg_add_cancel := fun a => (V.add_comm _ _).trans (V.add_neg_cancel a)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance kZero (K : CRing) : Zero K.Carrier := ⟨K.zero⟩
instance kOne (K : CRing) : One K.Carrier := ⟨K.one⟩
instance kAdd (K : CRing) : Add K.Carrier := ⟨K.add⟩
instance kNeg (K : CRing) : Neg K.Carrier := ⟨K.neg⟩
instance kMul (K : CRing) : Mul K.Carrier := ⟨K.mul⟩

theorem k_rdist (K : CRing) (a b c : K.Carrier) : K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

theorem k_mul_zero (K : CRing) (x : K.Carrier) : K.mul x K.zero = K.zero := by
  have h : K.add (K.mul x K.zero) (K.mul x K.zero) = K.mul x K.zero := by
    rw [← K.left_distrib, K.zero_add]
  have h2 := congrArg (fun z => K.add z (K.neg (K.mul x K.zero))) h
  rw [K.add_assoc, K.add_neg_cancel, K.add_comm _ K.zero, K.zero_add] at h2
  exact h2

instance kCR (K : CRing) : CommRing K.Carrier where
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := fun a => (K.add_comm a K.zero).trans (K.zero_add a)
  add_comm := K.add_comm
  neg_add_cancel := fun a => (K.add_comm _ _).trans (K.add_neg_cancel a)
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one := fun a => (K.mul_comm a K.one).trans (K.one_mul a)
  left_distrib := K.left_distrib
  right_distrib := k_rdist K
  zero_mul := fun a => (K.mul_comm K.zero a).trans (k_mul_zero K a)
  mul_zero := k_mul_zero K
  mul_comm := K.mul_comm
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec

theorem kadd_eq (K : CRing) (a b : K.Carrier) : K.add a b = a + b := rfl
theorem kmul_eq (K : CRing) (a b : K.Carrier) : K.mul a b = a * b := rfl
theorem kneg_eq (K : CRing) (a : K.Carrier) : K.neg a = -a := rfl
theorem kzero_eq (K : CRing) : K.zero = 0 := rfl
theorem kone_eq (K : CRing) : K.one = 1 := rfl


abbrev EE {K : CRing} (V : KMod K) := AddMonoid.End V.Carrier

theorem lin_map_zero {K : CRing} {V : KMod K} (f : LinEnd K V) : f.toFun V.zero = V.zero := by
  have h := f.map_add V.zero V.zero
  change f.toFun (0 + 0) = f.toFun 0 + f.toFun 0 at h
  change f.toFun 0 = 0
  rw [add_zero] at h
  exact (left_eq_add.mp h)

def phi {K : CRing} {V : KMod K} (f : LinEnd K V) : EE V where
  toFun := f.toFun
  map_zero' := lin_map_zero f
  map_add' := f.map_add

theorem phi_apply {K : CRing} {V : KMod K} (f : LinEnd K V) (v : V.Carrier) :
    phi f v = f.toFun v := rfl

theorem phi_inj {K : CRing} {V : KMod K} {f g : LinEnd K V} (h : phi f = phi g) : f = g := by
  cases f; cases g
  have : ∀ v, phi _ v = phi _ v := fun v => congrArg (fun F : EE V => F v) h
  simp only [phi_apply] at this
  congr
  exact funext this

theorem phi_inj_iff {K : CRing} {V : KMod K} {f g : LinEnd K V} : f = g ↔ phi f = phi g :=
  ⟨fun h => h ▸ rfl, phi_inj⟩

@[simp] theorem phi_add {K : CRing} {V : KMod K} (f g : LinEnd K V) :
    phi (linAdd K V f g) = phi f + phi g := by ext; rfl

@[simp] theorem phi_neg {K : CRing} {V : KMod K} (f : LinEnd K V) :
    phi (linNeg K V f) = - phi f := by ext; rfl

@[simp] theorem phi_zero {K : CRing} {V : KMod K} : phi (linZero K V) = 0 := by ext; rfl

@[simp] theorem phi_id {K : CRing} {V : KMod K} : phi (linId K V) = 1 := by ext; rfl

@[simp] theorem phi_comp {K : CRing} {V : KMod K} (f g : LinEnd K V) :
    phi (linComp K V f g) = phi f * phi g := by ext; rfl

@[simp] theorem phi_sum {K : CRing} {V : KMod K} {m : Nat} (f : Fin m → LinEnd K V) :
    phi (linSum K V f) = ∑ i, phi (f i) := by
  induction m with
  | zero => simp [linSum]
  | succ m ih => simp [linSum, ih, Fin.sum_univ_castSucc]

@[simp] theorem phi_alt {K : CRing} {V : KMod K} (k : Nat) (f : LinEnd K V) :
    phi (altSign K V k f) = (-1) ^ k * phi f := by
  induction k with
  | zero => simp [altSign]
  | succ k ih => simp [altSign, ih, pow_succ]

def S {K : CRing} (V : KMod K) (c : K.Carrier) : EE V where
  toFun := fun v => V.smul c v
  map_zero' := lin_map_zero (V := V) ⟨fun v => V.smul c v, V.smul_add c, fun d x => by
    rw [← V.mul_smul, ← V.mul_smul, K.mul_comm]⟩
  map_add' := V.smul_add c

theorem S_apply {K : CRing} (V : KMod K) (c : K.Carrier) (v : V.Carrier) : S V c v = V.smul c v := rfl

theorem S_comm {K : CRing} {V : KMod K} (c : K.Carrier) (f : LinEnd K V) :
    phi f * S V c = S V c * phi f := by
  ext v; exact f.map_smul c v

theorem S_comm_mul {K : CRing} {V : KMod K} (c : K.Carrier) (f : LinEnd K V) (X : EE V) :
    phi f * (S V c * X) = S V c * (phi f * X) := by
  rw [← mul_assoc, S_comm, mul_assoc]

section
variable {K : CRing} {A : KAlg K} {V : KMod K}

theorem R_add (ρ : AlgRep K A V) (x y : A.Carrier) :
    phi (ρ.act (A.add x y)) = phi (ρ.act x) + phi (ρ.act y) := by rw [ρ.map_add, phi_add]

theorem R_mul (ρ : AlgRep K A V) (x y : A.Carrier) :
    phi (ρ.act (A.mul x y)) = phi (ρ.act x) * phi (ρ.act y) := by rw [ρ.map_mul, phi_comp]

theorem R_one (ρ : AlgRep K A V) : phi (ρ.act A.one) = 1 := by rw [ρ.map_one, phi_id]

theorem R_smul (ρ : AlgRep K A V) (c : K.Carrier) (x : A.Carrier) :
    phi (ρ.act (A.smul c x)) = S V c * phi (ρ.act x) := by
  ext v; exact ρ.map_smul c x v

theorem cochain_add {n : Nat} (f : HochCochain K A V n) (a : Fin n → A.Carrier) (i : Fin n)
    (x y : A.Carrier) :
    phi (f.fn (updAt a i (A.add x y))) = phi (f.fn (updAt a i x)) + phi (f.fn (updAt a i y)) := by
  rw [f.map_add_at, phi_add]

theorem cochain_smul {n : Nat} (f : HochCochain K A V n) (a : Fin n → A.Carrier) (i : Fin n)
    (c : K.Carrier) (x : A.Carrier) :
    phi (f.fn (updAt a i (A.smul c x))) = S V c * phi (f.fn (updAt a i x)) := by
  ext v; exact f.map_smul_at a i c x v

theorem phi_delta (ρ : AlgRep K A V) {n : Nat} (f : HochCochain K A V n) (a : Fin (n + 1) → A.Carrier) :
    phi (hochDiffFn K A V ρ f a) = phi (ρ.act (a 0)) * phi (f.fn (tailVec a)) +
      ∑ i : Fin n, (-1) ^ (i.val + 1) * phi (f.fn (mulAt i a)) +
      (-1) ^ (n + 1) * (phi (f.fn (initVec a)) * phi (ρ.act (a (Fin.last n)))) := by
  simp [hochDiffFn]

theorem cocycle_iff (ρ : AlgRep K A V) {n : Nat} (f : HochCochain K A V n) :
    IsHochCocycle K A V ρ f ↔ ∀ a, phi (hochDiffFn K A V ρ f a) = 0 := by
  simp only [IsHochCocycle, phi_inj_iff, phi_zero]

def mkCochain (n : Nat) (G : (Fin n → A.Carrier) → LinEnd K V)
    (hadd : ∀ a i x y, phi (G (updAt a i (A.add x y))) = phi (G (updAt a i x)) + phi (G (updAt a i y)))
    (hsmul : ∀ a i c x, phi (G (updAt a i (A.smul c x))) = S V c * phi (G (updAt a i x))) :
    HochCochain K A V n where
  fn := G
  map_add_at a i x y := phi_inj (by rw [hadd, phi_add])
  map_smul_at a i c x v := congrArg (fun F : EE V => F v) (hsmul a i c x)

theorem upd1 {α : Type} (a : Fin 1 → α) (i : Fin 1) (x : α) : updAt a i x = fun _ => x := by
  funext j; simp [updAt, Subsingleton.elim j i]

theorem one_fn (f : HochCochain K A V 1) (a : Fin 1 → A.Carrier) : f.fn a = f.fn (fun _ => a 0) := by
  congr 1; funext j; rw [Subsingleton.elim j 0]

theorem zero_fn (f : HochCochain K A V 0) (a : Fin 0 → A.Carrier) : f.fn a = f.fn Fin.elim0 := by
  congr 1; funext j; exact j.elim0

theorem two_fn (f : HochCochain K A V 2) (a : Fin 2 → A.Carrier) : f.fn a = f.fn ![a 0, a 1] := by
  congr 1; funext j; fin_cases j <;> rfl

theorem lin1_add (f : HochCochain K A V 1) (x y : A.Carrier) :
    phi (f.fn (fun _ => A.add x y)) = phi (f.fn (fun _ => x)) + phi (f.fn (fun _ => y)) := by
  have := cochain_add f (fun _ => x) 0 x y
  simpa only [upd1] using this

theorem lin1_smul (f : HochCochain K A V 1) (c : K.Carrier) (x : A.Carrier) :
    phi (f.fn (fun _ => A.smul c x)) = S V c * phi (f.fn (fun _ => x)) := by
  have := cochain_smul f (fun _ => x) 0 c x
  simpa only [upd1] using this

def mk0 (T : LinEnd K V) : HochCochain K A V 0 :=
  mkCochain 0 (fun _ => T) (fun _ i => i.elim0) (fun _ i => i.elim0)

def mk1 (G : A.Carrier → LinEnd K V)
    (hadd : ∀ x y, phi (G (A.add x y)) = phi (G x) + phi (G y))
    (hsmul : ∀ c x, phi (G (A.smul c x)) = S V c * phi (G x)) : HochCochain K A V 1 :=
  mkCochain 1 (fun a => G (a 0))
    (fun a i x y => by simp only [upd1]; exact hadd x y)
    (fun a i c x => by simp only [upd1]; exact hsmul c x)

def mk2 (G : A.Carrier → A.Carrier → LinEnd K V)
    (hadd1 : ∀ x y z, phi (G (A.add x y) z) = phi (G x z) + phi (G y z))
    (hadd2 : ∀ x y z, phi (G z (A.add x y)) = phi (G z x) + phi (G z y))
    (hsmul1 : ∀ c x z, phi (G (A.smul c x) z) = S V c * phi (G x z))
    (hsmul2 : ∀ c x z, phi (G z (A.smul c x)) = S V c * phi (G z x)) : HochCochain K A V 2 :=
  mkCochain 2 (fun a => G (a 0) (a 1))
    (fun a i x y => by fin_cases i <;> simp [updAt, hadd1, hadd2])
    (fun a i c x => by fin_cases i <;> simp [updAt, hsmul1, hsmul2])

theorem delta0 (ρ : AlgRep K A V) (f : HochCochain K A V 0) (a : Fin 1 → A.Carrier) :
    phi (hochDiffFn K A V ρ f a) = phi (ρ.act (a 0)) * phi (f.fn Fin.elim0) -
      phi (f.fn Fin.elim0) * phi (ρ.act (a 0)) := by
  rw [phi_delta, zero_fn f (tailVec a), zero_fn f (initVec a)]
  simp [sub_eq_add_neg]

theorem delta1 (ρ : AlgRep K A V) (f : HochCochain K A V 1) (a : Fin 2 → A.Carrier) :
    phi (hochDiffFn K A V ρ f a) = phi (ρ.act (a 0)) * phi (f.fn (fun _ => a 1)) -
      phi (f.fn (fun _ => A.mul (a 0) (a 1))) + phi (f.fn (fun _ => a 0)) * phi (ρ.act (a 1)) := by
  rw [phi_delta, one_fn f (tailVec a), one_fn f (initVec a), Fin.sum_univ_one,
    one_fn f (mulAt 0 a)]
  simp [tailVec, initVec, mulAt, sub_eq_add_neg]

theorem delta2 (ρ : AlgRep K A V) (f : HochCochain K A V 2) (a : Fin 3 → A.Carrier) :
    phi (hochDiffFn K A V ρ f a) = phi (ρ.act (a 0)) * phi (f.fn ![a 1, a 2]) -
      phi (f.fn ![A.mul (a 0) (a 1), a 2]) + phi (f.fn ![a 0, A.mul (a 1) (a 2)]) -
      phi (f.fn ![a 0, a 1]) * phi (ρ.act (a 2)) := by
  rw [phi_delta, two_fn f (tailVec a), two_fn f (initVec a)]
  simp only [Fin.sum_univ_two]
  rw [two_fn f (mulAt 0 a), two_fn f (mulAt 1 a)]
  simp [tailVec, initVec, mulAt, sub_eq_add_neg, pow_succ]
  abel

end

section
variable {K : CRing} {A : KAlg K} {V : KMod K}

theorem part2 (ρ : AlgRep K A V) (T : HochCochain K A V 0) :
    IsHochCocycle K A V ρ T ↔
      ∀ a : A.Carrier, linComp K V (ρ.act a) (T.fn Fin.elim0) = linComp K V (T.fn Fin.elim0) (ρ.act a) := by
  rw [cocycle_iff]
  simp only [delta0, phi_inj_iff, phi_comp, sub_eq_zero]
  constructor
  · intro h x; exact h (fun _ => x)
  · intro h a; exact h (a 0)

def hcSub {n : Nat} (f g : HochCochain K A V n) : HochCochain K A V n :=
  mkCochain n (fun a => linAdd K V (f.fn a) (linNeg K V (g.fn a)))
    (fun a i x y => by simp only [phi_add, phi_neg, cochain_add]; abel)
    (fun a i c x => by simp only [phi_add, phi_neg, cochain_smul, mul_add, mul_neg])

theorem part3a (ρ : AlgRep K A V) (ρ1 : HochCochain K A V 1) :
    IsHochCocycle K A V ρ ρ1 ↔ IsFirstOrderDef K A V ρ ρ1 := by
  rw [cocycle_iff]
  simp only [delta1, IsFirstOrderDef, phi_inj_iff, phi_add, phi_comp]
  constructor
  · intro h x y
    have := h ![x, y]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [← sub_eq_zero, ← neg_eq_zero, ← this]; abel
  · intro h a
    rw [h (a 0) (a 1)]; abel

theorem part3b (ρ : AlgRep K A V) (ρ1 ρ1' : HochCochain K A V 1) :
    IsGaugeEquiv K A V ρ ρ1 ρ1' ↔
      ∃ d : HochCochain K A V 1,
        (∀ a, d.fn a = linAdd K V (ρ1'.fn a) (linNeg K V (ρ1.fn a))) ∧
        IsHochCoboundary K A V ρ d := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨hcSub ρ1' ρ1, fun a => rfl, mk0 T, fun a => ?_⟩
    rw [phi_inj_iff, delta0]
    have := congrArg phi (hT (a 0))
    simp only [phi_add, phi_neg, phi_comp] at this
    show _ = phi (linAdd K V (ρ1'.fn a) (linNeg K V (ρ1.fn a)))
    rw [one_fn ρ1' a, one_fn ρ1 a, phi_add, phi_neg, this]
    simp only [mk0, mkCochain]; abel
  · rintro ⟨d, hd, g, hg⟩
    refine ⟨g.fn Fin.elim0, fun x => ?_⟩
    have h1 := hg (fun _ => x)
    rw [phi_inj_iff, delta0, hd] at h1
    rw [phi_inj_iff]
    simp only [phi_add, phi_neg, phi_comp] at h1 ⊢
    rw [← h1]; abel

theorem part3c (ρ : AlgRep K A V) (ρ1 : HochCochain K A V 1) :
    IsSplitSelfExt K A V ρ ρ1 ↔ IsHochCoboundary K A V ρ ρ1 := by
  constructor
  · rintro ⟨s, hs⟩
    have hs' : ∀ x, phi (ρ.act x) * phi s + phi (ρ1.fn fun _ => x) = phi s * phi (ρ.act x) :=
      fun x => by ext v; exact hs x v
    refine ⟨mk0 (linNeg K V s), fun a => ?_⟩
    rw [phi_inj_iff, delta0, one_fn ρ1 a]
    simp only [mk0, mkCochain, phi_neg]
    rw [← sub_eq_zero, ← neg_eq_zero, ← sub_eq_zero.2 (hs' (a 0))]
    noncomm_ring
  · rintro ⟨g, hg⟩
    refine ⟨linNeg K V (g.fn Fin.elim0), fun x v => ?_⟩
    have h1 := hg (fun _ => x)
    rw [phi_inj_iff, delta0] at h1
    have key : phi (ρ.act x) * phi (linNeg K V (g.fn Fin.elim0)) + phi (ρ1.fn fun _ => x) =
        phi (linNeg K V (g.fn Fin.elim0)) * phi (ρ.act x) := by
      rw [← h1, phi_neg]; noncomm_ring
    exact congrArg (fun F : EE V => F v) key

theorem part4c (ρ : AlgRep K A V) (ρ1 ρ1' : HochCochain K A V 1)
    (h1 : IsFirstOrderDef K A V ρ ρ1) (_h2 : IsFirstOrderDef K A V ρ ρ1')
    (hg : IsGaugeEquiv K A V ρ ρ1 ρ1') :
    ∃ dObs : HochCochain K A V 2,
      (∀ a, dObs.fn a =
        linAdd K V
          (linComp K V (ρ1'.fn (fun _ => a 0)) (ρ1'.fn (fun _ => a 1)))
          (linNeg K V (linComp K V (ρ1.fn (fun _ => a 0)) (ρ1.fn (fun _ => a 1))))) ∧
      IsHochCoboundary K A V ρ dObs := by
  obtain ⟨T, hT⟩ := hg
  have hT' : ∀ x, phi (ρ1'.fn fun _ => x) =
      phi (ρ1.fn fun _ => x) + phi (ρ.act x) * phi T - phi T * phi (ρ.act x) := by
    intro x
    have := congrArg phi (hT x)
    simp only [phi_add, phi_neg, phi_comp] at this
    rw [← sub_eq_zero, ← sub_eq_zero.2 this]; abel
  have h1' : ∀ x y, phi (ρ1.fn fun _ => A.mul x y) =
      phi (ρ.act x) * phi (ρ1.fn fun _ => y) + phi (ρ1.fn fun _ => x) * phi (ρ.act y) := by
    intro x y
    have := congrArg phi (h1 x y)
    simpa only [phi_add, phi_comp] using this
  let dObs : HochCochain K A V 2 :=
    mk2 (fun x y => linAdd K V (linComp K V (ρ1'.fn (fun _ => x)) (ρ1'.fn (fun _ => y)))
          (linNeg K V (linComp K V (ρ1.fn (fun _ => x)) (ρ1.fn (fun _ => y)))))
      (fun x y z => by simp only [phi_add, phi_neg, phi_comp, lin1_add, add_mul]; abel)
      (fun x y z => by simp only [phi_add, phi_neg, phi_comp, lin1_add, mul_add]; abel)
      (fun c x z => by simp only [phi_add, phi_neg, phi_comp, lin1_smul, mul_add, mul_neg, mul_assoc])
      (fun c x z => by
        simp only [phi_add, phi_neg, phi_comp, lin1_smul, mul_add, mul_neg, S_comm_mul])
  refine ⟨dObs, fun a => rfl, ?_⟩
  let g : HochCochain K A V 1 :=
    mk1 (fun x => linAdd K V (linAdd K V (linComp K V T (ρ1.fn (fun _ => x)))
          (linNeg K V (linComp K V (ρ1.fn (fun _ => x)) T)))
          (linAdd K V (linComp K V (linComp K V T (ρ.act x)) T)
            (linNeg K V (linComp K V (linComp K V (ρ.act x) T) T))))
      (fun x y => by simp only [phi_add, phi_neg, phi_comp, lin1_add, R_add, mul_add, add_mul]; abel)
      (fun c x => by
        simp only [phi_add, phi_neg, phi_comp, lin1_smul, R_smul, mul_add, mul_neg, mul_assoc,
          S_comm_mul])
  refine ⟨g, fun a => ?_⟩
  rw [phi_inj_iff, delta1]
  show _ = phi (linAdd K V (linComp K V (ρ1'.fn (fun _ => a 0)) (ρ1'.fn (fun _ => a 1)))
          (linNeg K V (linComp K V (ρ1.fn (fun _ => a 0)) (ρ1.fn (fun _ => a 1)))))
  simp only [g, mk1, mkCochain, phi_add, phi_neg, phi_comp, hT', h1', R_mul]
  noncomm_ring

end

section
variable {K : CRing}

theorem S_mul (V : KMod K) (c d : K.Carrier) : S V c * S V d = S V (K.mul c d) := by
  ext v; exact (V.mul_smul c d v).symm

theorem S_add (V : KMod K) (c d : K.Carrier) : S V c + S V d = S V (K.add c d) := by
  ext v; exact (V.add_smul c d v).symm

theorem S_zero_self : S (selfMod K) K.zero = 0 := by
  ext v; revert v; show ∀ v : K.Carrier, K.mul K.zero v = K.zero
  intro v; rw [kmul_eq, kzero_eq, zero_mul]

theorem S_neg_self (c : K.Carrier) : -S (selfMod K) c = S (selfMod K) (K.neg c) := by
  ext v; revert v; show ∀ v : K.Carrier, K.neg (K.mul c v) = K.mul (K.neg c) v
  intro v; simp only [kmul_eq, kneg_eq]; ring

theorem S_inj_self {c d : K.Carrier} (h : S (selfMod K) c = S (selfMod K) d) : c = d := by
  have := congrArg (fun F : EE (selfMod K) => F K.one) h
  change K.mul c K.one = K.mul d K.one at this
  rw [kmul_eq, kmul_eq, kone_eq, mul_one, mul_one] at this; exact this

def rho1D (K : CRing) : HochCochain K (dualNumAlg K) (selfMod K) 1 :=
  mk1 (fun p => { toFun := fun v => K.mul p.2 v
                  map_add := fun x y => K.left_distrib p.2 x y
                  map_smul := fun c x => by
                    revert x; show ∀ x : K.Carrier, K.mul p.2 (K.mul c x) = K.mul c (K.mul p.2 x)
                    intro x; simp only [kmul_eq]; ring })
    (fun x y => by
      ext v; revert v
      show ∀ v : K.Carrier, K.mul (K.add x.2 y.2) v = K.add (K.mul x.2 v) (K.mul y.2 v)
      intro v; simp only [kmul_eq, kadd_eq]; ring)
    (fun c x => by
      ext v; revert v; show ∀ v : K.Carrier, K.mul (K.mul c x.2) v = K.mul c (K.mul x.2 v)
      intro v; simp only [kmul_eq]; ring)

theorem rho1D_eq (p : (dualNumAlg K).Carrier) :
    phi ((rho1D K).fn fun _ => p) = S (selfMod K) p.2 := by ext v; rfl

theorem augD_eq (p : (dualNumAlg K).Carrier) :
    phi ((dualNumAugRep K).act p) = S (selfMod K) p.1 := by ext v; rfl

def xD (K : CRing) : (dualNumAlg K).Carrier := (K.zero, K.one)

theorem S_xD : S (selfMod K) (xD K).1 = 0 := S_zero_self

theorem part6 (hK : K.one ≠ K.zero) :
    ∃ ρ1 : HochCochain K (dualNumAlg K) (selfMod K) 1,
        IsFirstOrderDef K (dualNumAlg K) (selfMod K) (dualNumAugRep K) ρ1 ∧
        ¬ IsHochCoboundary K (dualNumAlg K) (selfMod K) (dualNumAugRep K) ρ1 ∧
        ∃ obs : HochCochain K (dualNumAlg K) (selfMod K) 2,
          (∀ a, obs.fn a =
            linComp K (selfMod K) (ρ1.fn (fun _ => a 0)) (ρ1.fn (fun _ => a 1))) ∧
          IsHochCocycle K (dualNumAlg K) (selfMod K) (dualNumAugRep K) obs ∧
          ¬ IsHochCoboundary K (dualNumAlg K) (selfMod K) (dualNumAugRep K) obs := by
  refine ⟨rho1D K, ?_, ?_, ?_⟩
  · intro x y
    rw [phi_inj_iff]
    simp only [phi_add, phi_comp, rho1D_eq, augD_eq, S_mul, S_add]
    rfl
  · rintro ⟨g, hg⟩
    have h1 := hg (fun _ => xD K)
    rw [phi_inj_iff, delta0, augD_eq, rho1D_eq] at h1
    rw [S_xD, zero_mul, mul_zero, sub_zero] at h1
    have := congrArg (fun F : EE (selfMod K) => F K.one) h1
    change K.zero = K.mul K.one K.one at this
    rw [kmul_eq, kone_eq, mul_one] at this
    exact hK this.symm
  · let obs : HochCochain K (dualNumAlg K) (selfMod K) 2 :=
      mk2 (fun x y => linComp K (selfMod K) ((rho1D K).fn (fun _ => x)) ((rho1D K).fn (fun _ => y)))
        (fun x y z => by simp only [phi_comp, lin1_add, add_mul])
        (fun x y z => by simp only [phi_comp, lin1_add, mul_add])
        (fun c x z => by simp only [phi_comp, lin1_smul, mul_assoc])
        (fun c x z => by simp only [phi_comp, lin1_smul, S_comm_mul])
    refine ⟨obs, fun a => rfl, ?_, ?_⟩
    · rw [cocycle_iff]
      intro a
      rw [delta2]
      simp only [obs, mk2, mkCochain, phi_comp, rho1D_eq, augD_eq, S_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      simp only [sub_eq_add_neg]
      rw [S_neg_self, S_neg_self, S_add, S_add,
        S_add, ← S_zero_self]
      congr 1
      simp only [dualNumAlg, kadd_eq, kmul_eq, kneg_eq, kzero_eq]
      ring
    · rintro ⟨g, hg⟩
      have h1 := hg ![xD K, xD K]
      rw [phi_inj_iff, delta1] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, augD_eq] at h1
      rw [S_xD, zero_mul, mul_zero, add_zero] at h1
      have hxx : (dualNumAlg K).mul (xD K) (xD K) = (dualNumAlg K).smul K.zero (xD K) := by
        simp only [dualNumAlg, xD, kadd_eq, kmul_eq, kzero_eq, kone_eq]
        ext <;> simp
      rw [hxx, lin1_smul, S_zero_self, zero_mul, zero_sub, neg_zero] at h1
      have h2 : phi (obs.fn ![xD K, xD K]) = S (selfMod K) (K.mul K.one K.one) := by
        simp only [obs, mk2, mkCochain, phi_comp, rho1D_eq, S_mul, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        rfl
      rw [h2, ← S_zero_self] at h1
      have h3 := S_inj_self h1
      apply hK
      rw [h3, kmul_eq, kone_eq, one_mul]

end


section
variable {K : CRing} {A : KAlg K} {V : KMod K}

open Polynomial

def Qg (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1) (j : Nat) (x : A.Carrier) : EE V :=
  if h : j < m + 1 then phi ((ρs ⟨j, h⟩).fn fun _ => x) else 0

theorem Qg_mk (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1) (j : Nat) (x : A.Carrier)
    (h : j < m + 1) : Qg m ρs j x = phi ((ρs ⟨j, h⟩).fn fun _ => x) := dif_pos h

theorem Qg_big (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1) (j : Nat) (x : A.Carrier)
    (h : m + 1 ≤ j) : Qg m ρs j x = 0 := dif_neg (by omega)

theorem order_iff (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1) :
    (∀ (k : Fin (m + 1)) (a b : A.Carrier),
      (ρs k).fn (fun _ => A.mul a b) =
        linSum K V (fun j : Fin (k.val + 1) =>
          linComp K V
            ((ρs ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩).fn (fun _ => a))
            ((ρs ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩).fn (fun _ => b)))) ↔
    ∀ k, k ≤ m → ∀ a b, Qg m ρs k (A.mul a b) =
      ∑ j ∈ Finset.range (k + 1), Qg m ρs j a * Qg m ρs (k - j) b := by
  have key : ∀ (k : Fin (m + 1)) (a b : A.Carrier),
      phi (linSum K V (fun j : Fin (k.val + 1) =>
          linComp K V
            ((ρs ⟨j.val, Nat.lt_of_lt_of_le j.isLt k.isLt⟩).fn (fun _ => a))
            ((ρs ⟨k.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩).fn (fun _ => b)))) =
      ∑ j ∈ Finset.range (k.val + 1), Qg m ρs j a * Qg m ρs (k.val - j) b := by
    intro k a b
    rw [phi_sum, ← Fin.sum_univ_eq_sum_range (fun j => Qg m ρs j a * Qg m ρs (k.val - j) b)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [phi_comp, Qg_mk m ρs j.val a (by omega), Qg_mk m ρs (k.val - j.val) b (by omega)]
  constructor
  · intro h k hk a b
    have := congrArg phi (h ⟨k, by omega⟩ a b)
    rw [key] at this
    rw [Qg_mk m ρs k _ (by omega)]
    exact this
  · intro h k a b
    rw [phi_inj_iff, key, ← Qg_mk m ρs k.val _ k.isLt]
    exact h k.val (by omega) a b

theorem obs_range (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1) (a : Fin 2 → A.Carrier) :
    phi (obsFn K A V m ρs a) =
      ∑ j ∈ Finset.range m, Qg m ρs (j + 1) (a 0) * Qg m ρs (m - j) (a 1) := by
  unfold obsFn
  rw [phi_sum, ← Fin.sum_univ_eq_sum_range (fun j => Qg m ρs (j + 1) (a 0) * Qg m ρs (m - j) (a 1))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [phi_comp, Qg_mk m ρs (j.val + 1) _ (by omega), Qg_mk m ρs (m - j.val) _ (by omega)]

theorem Qg_add (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1) (j : Nat) (x y : A.Carrier) :
    Qg m ρs j (A.add x y) = Qg m ρs j x + Qg m ρs j y := by
  unfold Qg; split
  · exact lin1_add _ x y
  · simp

theorem Qg_smul (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1) (j : Nat) (c : K.Carrier)
    (x : A.Carrier) : Qg m ρs j (A.smul c x) = S V c * Qg m ρs j x := by
  unfold Qg; split
  · exact lin1_smul _ c x
  · simp

theorem Qg_S_comm (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1) (j : Nat) (c : K.Carrier)
    (x : A.Carrier) (X : EE V) : Qg m ρs j x * (S V c * X) = S V c * (Qg m ρs j x * X) := by
  unfold Qg; split
  · exact S_comm_mul _ _ _
  · simp

theorem fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

noncomputable def pol (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1) (x : A.Carrier) : (EE V)[X] :=
  ∑ j ∈ Finset.range (m + 1), monomial j (Qg m ρs j x)

theorem coeff_pol (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1) (x : A.Carrier) (k : Nat) :
    (pol m ρs x).coeff k = Qg m ρs k x := by
  unfold pol
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  · rw [Qg_big]; simp at *; omega

theorem coeff_pol_mul (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1) (x y : A.Carrier) (k : Nat) :
    (pol m ρs x * pol m ρs y).coeff k =
      ∑ j ∈ Finset.range (k + 1), Qg m ρs j x * Qg m ρs (k - j) y := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (pol m ρs x).coeff i * (pol m ρs y).coeff j)]
  simp only [coeff_pol]

theorem obs_coeff (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1) (x y : A.Carrier) :
    (pol m ρs x * pol m ρs y).coeff (m + 1) =
      ∑ j ∈ Finset.range m, Qg m ρs (j + 1) x * Qg m ρs (m - j) y := by
  rw [coeff_pol_mul, Finset.sum_range_succ, Finset.sum_range_succ']
  rw [Qg_big m ρs (m + 1) x le_rfl, Qg_big m ρs (m + 1 - 0) y (by omega)]
  simp only [zero_mul, mul_zero, add_zero]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 2
  omega

theorem trunc_left (m : Nat) (E F : (EE V)[X]) (hE : ∀ k, k ≤ m → E.coeff k = 0) :
    (E * F).coeff (m + 1) = E.coeff (m + 1) * F.coeff 0 := by
  rw [coeff_mul, Finset.sum_eq_single (m + 1, 0)]
  · intro p hp hne
    have hp := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have : p.1 ≤ m := by
      rcases p with ⟨i, j⟩
      simp only at hp ⊢
      by_contra hc
      apply hne
      simp only [Prod.mk.injEq]
      omega
    rw [hE _ this, zero_mul]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h

theorem trunc_right (m : Nat) (E F : (EE V)[X]) (hE : ∀ k, k ≤ m → E.coeff k = 0) :
    (F * E).coeff (m + 1) = F.coeff 0 * E.coeff (m + 1) := by
  rw [coeff_mul, Finset.sum_eq_single (0, m + 1)]
  · intro p hp hne
    have hp := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have : p.2 ≤ m := by
      rcases p with ⟨i, j⟩
      simp only at hp ⊢
      by_contra hc
      apply hne
      simp only [Prod.mk.injEq]
      omega
    rw [hE _ this, mul_zero]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h

def negC (g : HochCochain K A V 1) : HochCochain K A V 1 :=
  mk1 (fun x => linNeg K V (g.fn fun _ => x))
    (fun x y => by simp only [phi_neg, lin1_add]; abel)
    (fun c x => by simp only [phi_neg, lin1_smul, mul_neg])

theorem Qg_ext (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1)
    (ρs' : Fin (m + 2) → HochCochain K A V 1) (h : ∀ k : Fin (m + 1), ρs' k.castSucc = ρs k)
    (j : Nat) (hj : j ≤ m) (x : A.Carrier) : Qg (m + 1) ρs' j x = Qg m ρs j x := by
  rw [Qg_mk _ _ _ _ (by omega), Qg_mk _ _ _ _ (by omega), ← h ⟨j, by omega⟩]
  rfl

theorem part4 (ρ : AlgRep K A V) (m : Nat) (ρs : Fin (m + 1) → HochCochain K A V 1)
    (hρ : IsOrderMDef K A V ρ m ρs) :
    ∃ obs : HochCochain K A V 2,
      (∀ a, obs.fn a = obsFn K A V m ρs a) ∧
      IsHochCocycle K A V ρ obs ∧
      ((∃ ρs' : Fin (m + 2) → HochCochain K A V 1,
          IsOrderMDef K A V ρ (m + 1) ρs' ∧
          ∀ k : Fin (m + 1), ρs' k.castSucc = ρs k) ↔
        IsHochCoboundary K A V ρ obs) := by
  obtain ⟨h0, hord⟩ := hρ
  have hQ := (order_iff m ρs).1 hord
  have hQ0 : ∀ x, Qg m ρs 0 x = phi (ρ.act x) := by
    intro x; rw [Qg_mk m ρs 0 x (by omega)]; exact congrArg phi (h0 x)
  let obs : HochCochain K A V 2 :=
    mkCochain 2 (fun a => obsFn K A V m ρs a)
      (fun a i x y => by
        simp only [obs_range]
        rcases fin2_cases i with rfl | rfl
        · simp [updAt, Qg_add, add_mul, Finset.sum_add_distrib]
        · simp [updAt, Qg_add, mul_add, Finset.sum_add_distrib])
      (fun a i c x => by
        simp only [obs_range]
        rcases fin2_cases i with rfl | rfl
        · simp [updAt, Qg_smul, mul_assoc, Finset.mul_sum]
        · simp [updAt, Qg_smul, Qg_S_comm, Finset.mul_sum])
  have hobs : ∀ x y, phi (obs.fn ![x, y]) = (pol m ρs x * pol m ρs y).coeff (m + 1) := by
    intro x y
    rw [obs_coeff]
    exact obs_range m ρs ![x, y]
  refine ⟨obs, fun a => rfl, ?_, ?_⟩
  · rw [cocycle_iff]
    intro a
    rw [delta2, hobs, hobs, hobs, hobs]
    have hE : ∀ x y, ∀ k, k ≤ m → (pol m ρs (A.mul x y) - pol m ρs x * pol m ρs y).coeff k = 0 := by
      intro x y k hk
      rw [coeff_sub, coeff_pol, coeff_pol_mul, hQ k hk, sub_self]
    have hEm : ∀ x y, (pol m ρs (A.mul x y) - pol m ρs x * pol m ρs y).coeff (m + 1) =
        - (pol m ρs x * pol m ρs y).coeff (m + 1) := by
      intro x y
      rw [coeff_sub, coeff_pol, Qg_big m ρs (m + 1) _ le_rfl, zero_sub]
    have e1 : pol m ρs (a 0) * pol m ρs (a 1) * pol m ρs (a 2) =
        pol m ρs (A.mul (a 0) (a 1)) * pol m ρs (a 2) -
        (pol m ρs (A.mul (a 0) (a 1)) - pol m ρs (a 0) * pol m ρs (a 1)) * pol m ρs (a 2) := by
      rw [sub_mul, sub_sub_cancel]
    have e2 : pol m ρs (a 0) * (pol m ρs (a 1) * pol m ρs (a 2)) =
        pol m ρs (a 0) * pol m ρs (A.mul (a 1) (a 2)) -
        pol m ρs (a 0) * (pol m ρs (A.mul (a 1) (a 2)) - pol m ρs (a 1) * pol m ρs (a 2)) := by
      rw [mul_sub, sub_sub_cancel]
    have c1 := congrArg (fun P => P.coeff (m + 1)) e1
    have c2 := congrArg (fun P => P.coeff (m + 1)) e2
    simp only [coeff_sub] at c1 c2
    rw [trunc_left m _ _ (hE _ _), hEm] at c1
    rw [trunc_right m _ _ (hE _ _), hEm] at c2
    rw [mul_assoc] at c1
    have c3 := c1.symm.trans c2
    simp only [coeff_pol, hQ0] at c3
    rw [← sub_eq_zero] at c3
    rw [← neg_eq_zero, ← c3]
    noncomm_ring
  · constructor
    · rintro ⟨ρs', ⟨h0', hord'⟩, hext⟩
      have hQ' := (order_iff (m + 1) ρs').1 hord'
      refine ⟨negC (ρs' (Fin.last (m + 1))), fun a => ?_⟩
      rw [phi_inj_iff, delta1, two_fn obs a, hobs, obs_coeff]
      have hl : ∀ x, phi ((ρs' (Fin.last (m + 1))).fn fun _ => x) = Qg (m + 1) ρs' (m + 1) x := by
        intro x; rw [Qg_mk _ _ _ _ (by omega)]; rfl
      have hm := hQ' (m + 1) le_rfl (a 0) (a 1)
      rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hm
      simp only [negC, mk1, mkCochain, phi_neg, hl]
      rw [hm]
      have hmid : ∑ j ∈ Finset.range m, Qg (m + 1) ρs' (j + 1) (a 0) * Qg (m + 1) ρs' (m + 1 - (j + 1)) (a 1)
          = ∑ j ∈ Finset.range m, Qg m ρs (j + 1) (a 0) * Qg m ρs (m - j) (a 1) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        rw [Finset.mem_range] at hj
        rw [Qg_ext m ρs ρs' hext _ (by omega), Qg_ext m ρs ρs' hext _ (by omega)]
        congr 2; omega
      rw [hmid]
      simp only [Nat.sub_zero, Nat.sub_self, Qg_ext m ρs ρs' hext 0 (Nat.zero_le _), hQ0]
      noncomm_ring
    · rintro ⟨g, hg⟩
      let ρs' : Fin (m + 2) → HochCochain K A V 1 :=
        Fin.snoc (α := fun _ => HochCochain K A V 1) ρs (negC g)
      have hext : ∀ k : Fin (m + 1), ρs' k.castSucc = ρs k := fun k => Fin.snoc_castSucc _ _ _
      have hlast : ∀ x, Qg (m + 1) ρs' (m + 1) x = - phi (g.fn fun _ => x) := by
        intro x
        rw [Qg_mk _ _ _ _ (by omega)]
        show phi ((ρs' (Fin.last (m + 1))).fn _) = _
        simp only [ρs', Fin.snoc_last, negC, mk1, mkCochain, phi_neg]
      refine ⟨ρs', ⟨fun a => ?_, ?_⟩, hext⟩
      · rw [show (0 : Fin (m + 2)) = Fin.castSucc 0 from rfl, hext]; exact h0 a
      · rw [order_iff]
        intro k hk a b
        rcases Nat.lt_or_ge k (m + 1) with hk' | hk'
        · rw [Qg_ext m ρs ρs' hext k (by omega), hQ k (by omega)]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [Finset.mem_range] at hj
          rw [Qg_ext m ρs ρs' hext j (by omega), Qg_ext m ρs ρs' hext (k - j) (by omega)]
        · have hk2 : k = m + 1 := by omega
          subst hk2
          rw [Finset.sum_range_succ, Finset.sum_range_succ', hlast, hlast]
          have hmid : ∑ j ∈ Finset.range m, Qg (m + 1) ρs' (j + 1) a * Qg (m + 1) ρs' (m + 1 - (j + 1)) b
              = ∑ j ∈ Finset.range m, Qg m ρs (j + 1) a * Qg m ρs (m - j) b := by
            refine Finset.sum_congr rfl (fun j hj => ?_)
            rw [Finset.mem_range] at hj
            rw [Qg_ext m ρs ρs' hext _ (by omega), Qg_ext m ρs ρs' hext _ (by omega)]
            congr 2; omega
          simp only [Nat.sub_zero, Nat.sub_self, Qg_ext m ρs ρs' hext 0 (Nat.zero_le _), hQ0, hlast]
          rw [hmid]
          have h1 := hg ![a, b]
          rw [phi_inj_iff, delta1, two_fn obs, hobs, obs_coeff] at h1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
          rw [← h1]
          noncomm_ring

end


section
variable {K : CRing} {A : KAlg K} {V : KMod K}

theorem hc_ext {n : Nat} {f g : HochCochain K A V n} (h : ∀ t, f.fn t = g.fn t) : f = g := by
  cases f; cases g
  simp only [HochCochain.mk.injEq]
  exact funext h

theorem part1b (ρ : AlgRep K A V) {n : Nat} (f : HochCochain K A V n) :
    barToHoch K A V ρ (hochToBar K A V ρ f) = f := by
  apply hc_ext
  intro t
  rw [phi_inj_iff]
  ext v
  show (ρ.act A.one).toFun ((f.fn t).toFun v) = (f.fn t).toFun v
  rw [ρ.map_one]; rfl

theorem part1c (ρ : AlgRep K A V) {n : Nat} (ψ : BarHom K A V ρ n) :
    hochToBar K A V ρ (barToHoch K A V ρ ψ) = ψ := by
  have h : ∀ a0 t v, (hochToBar K A V ρ (barToHoch K A V ρ ψ)).eval a0 t v = ψ.eval a0 t v := by
    intro a0 t v
    show (ρ.act a0).toFun (ψ.eval A.one t v) = ψ.eval a0 t v
    rw [← ψ.left_equiv, A.mul_one]
  cases ψ
  simp only [hochToBar, barToHoch, BarHom.mk.injEq]
  funext a0 t v
  exact h a0 t v

theorem modSum_eq {m : Nat} (f : Fin m → V.Carrier) : modSum K V f = ∑ i, f i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [modSum, ih, Fin.sum_univ_castSucc]; rfl

theorem altSignV_eq (k : Nat) (x : V.Carrier) : altSignV K V k x = ((-1 : EE V) ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [altSignV, ih, pow_succ]
    show V.neg _ = ((-1 : EE V) ^ k) (((-1 : EE V)) x)
    rw [show ((-1 : EE V)) x = -x from rfl, map_neg]
    rfl

theorem sum_apply_E {ι : Type} (s : Finset ι) (F : ι → EE V) (v : V.Carrier) :
    (∑ i ∈ s, F i) v = ∑ i ∈ s, F i v := AddMonoidHom.finsetSum_apply _ _ _

theorem npow_comm (k : Nat) (X Y : EE V) : X * ((-1) ^ k * Y) = (-1) ^ k * (X * Y) := by
  rw [← mul_assoc, ← mul_assoc, ((Commute.neg_one_right X).pow_right k).eq]

theorem part1d (ρ : AlgRep K A V) {n : Nat} (f : HochCochain K A V n) (a0 : A.Carrier)
    (a : Fin (n + 1) → A.Carrier) (v : V.Carrier) :
    barDiffEval K A V ρ (hochToBar K A V ρ f) a0 a v =
      (ρ.act a0).toFun ((hochDiffFn K A V ρ f a).toFun v) := by
  have h1 : (ρ.act (A.mul a0 (a 0))).toFun ((f.fn (tailVec a)).toFun v) =
      (phi (ρ.act a0) * phi (ρ.act (a 0)) * phi (f.fn (tailVec a))) v := by
    rw [← R_mul]; rfl
  have h2 : modSum K V (fun i : Fin n => altSignV K V (i.val + 1)
      ((ρ.act a0).toFun ((f.fn (mulAt i a)).toFun v))) =
      (∑ i : Fin n, (-1) ^ (i.val + 1) * (phi (ρ.act a0) * phi (f.fn (mulAt i a)))) v := by
    rw [modSum_eq, sum_apply_E]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [altSignV_eq]; rfl
  have h3 : altSignV K V (n + 1) ((ρ.act a0).toFun ((f.fn (initVec a)).toFun
      ((ρ.act (a (Fin.last n))).toFun v))) =
      ((-1) ^ (n + 1) * (phi (ρ.act a0) * (phi (f.fn (initVec a)) * phi (ρ.act (a (Fin.last n)))))) v := by
    rw [altSignV_eq]; rfl
  have hR : (ρ.act a0).toFun ((hochDiffFn K A V ρ f a).toFun v) =
      (phi (ρ.act a0) * phi (hochDiffFn K A V ρ f a)) v := rfl
  unfold barDiffEval
  simp only [hochToBar]
  rw [h1, h2, h3, hR, phi_delta]
  rw [show ∀ (P Q : EE V), V.add (P v) (Q v) = (P + Q) v from fun P Q => rfl,
    show ∀ (P Q : EE V), V.add (P v) (Q v) = (P + Q) v from fun P Q => rfl]
  congr 1
  simp only [mul_add, Finset.mul_sum, npow_comm, mul_assoc]

end


section
variable {K : CRing} {A : KAlg K} {V : KMod K}

def cns {n : Nat} (x : A.Carrier) (t : Fin n → A.Carrier) : Fin (n + 1) → A.Carrier :=
  Fin.cons x t

@[simp] theorem cns_zero {n : Nat} (x : A.Carrier) (t : Fin n → A.Carrier) : cns x t 0 = x := rfl

@[simp] theorem cns_succ {n : Nat} (x : A.Carrier) (t : Fin n → A.Carrier) (i : Fin n) :
    cns x t i.succ = t i := by simp [cns]

theorem cns_upd {n : Nat} (x : A.Carrier) (t : Fin n → A.Carrier) (i : Fin n) (y : A.Carrier) :
    cns x (updAt t i y) = updAt (cns x t) i.succ y := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [updAt, (Fin.succ_ne_zero i).symm]
  · simp [updAt, Fin.succ_inj]

theorem upd0_cns {n : Nat} (w : A.Carrier) (t : Fin n → A.Carrier) (y : A.Carrier) :
    updAt (cns w t) 0 y = cns y t := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [updAt]
  · simp [updAt, Fin.succ_ne_zero]

theorem tail_cns {n : Nat} (x : A.Carrier) (a : Fin n → A.Carrier) : tailVec (cns x a) = a := by
  funext j; simp [tailVec]

theorem mulAt_cns0 {n : Nat} (x : A.Carrier) (a : Fin (n + 1) → A.Carrier) :
    mulAt (A := A) (0 : Fin (n + 1)) (cns x a) = cns (A.mul x (a 0)) (tailVec a) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [mulAt]
    simp only [Fin.val_zero, lt_self_iff_false, if_false, if_true, Fin.castSucc_zero, cns_zero]
    rw [cns_succ]
  · simp only [mulAt, Fin.val_succ, Fin.val_zero]
    simp [tailVec]

theorem mulAt_cns_succ {n : Nat} (x : A.Carrier) (a : Fin (n + 1) → A.Carrier) (i : Fin n) :
    mulAt (A := A) i.succ (cns x a) = cns x (mulAt i a) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [mulAt, Fin.val_succ, Fin.val_zero]
    simp
  · simp only [mulAt, Fin.val_succ]
    rw [← Fin.succ_castSucc, cns_succ, cns_succ, cns_succ]
    simp only [Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
    rfl

theorem init_cns {n : Nat} (x : A.Carrier) (a : Fin (n + 1) → A.Carrier) :
    initVec (cns x a) = cns x (initVec a) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [initVec]
  · simp only [initVec]
    rw [← Fin.succ_castSucc, cns_succ, cns_succ]
    rfl

theorem cns_last {n : Nat} (x : A.Carrier) (a : Fin (n + 1) → A.Carrier) :
    cns x a (Fin.last (n + 1)) = a (Fin.last n) := by
  rw [← Fin.succ_last, cns_succ]

end


section
variable {K : CRing} {A : KAlg K} {V : KMod K}

def sepG (ρ : AlgRep K A V) (sep : SepIdempotent K A) {n : Nat} (f : HochCochain K A V (n + 1)) :
    HochCochain K A V n :=
  mkCochain n (fun t => linSum K V (fun k => linComp K V (ρ.act (sep.u k)) (f.fn (cns (sep.v k) t))))
    (fun a i x y => by
      simp only [phi_sum, phi_comp, cns_upd, cochain_add, mul_add, Finset.sum_add_distrib])
    (fun a i c x => by
      simp only [phi_sum, phi_comp, cns_upd, cochain_smul, S_comm_mul, Finset.mul_sum])

theorem sepG_phi (ρ : AlgRep K A V) (sep : SepIdempotent K A) {n : Nat} (f : HochCochain K A V (n + 1))
    (t : Fin n → A.Carrier) :
    phi ((sepG ρ sep f).fn t) = ∑ k, phi (ρ.act (sep.u k)) * phi (f.fn (cns (sep.v k) t)) := by
  simp [sepG, mkCochain]

theorem neg1_succ (k : Nat) : ((-1 : EE V)) ^ (k + 1) = - (-1) ^ k := by
  rw [pow_succ, mul_neg_one]

theorem part5 (ρ : AlgRep K A V) (sep : SepIdempotent K A) (n : Nat) (f : HochCochain K A V (n + 1))
    (hf : IsHochCocycle K A V ρ f) : IsHochCoboundary K A V ρ f := by
  have hsum1 : ∑ k, phi (ρ.act (sep.u k)) * phi (ρ.act (sep.v k)) = 1 := by
    have := congrArg phi (sep.mul_sum_one V ρ)
    simpa using this
  have hcent : ∀ (a0 : A.Carrier) (t : Fin n → A.Carrier),
      ∑ k, phi (ρ.act (A.mul a0 (sep.u k))) * phi (f.fn (cns (sep.v k) t)) =
      ∑ k, phi (ρ.act (sep.u k)) * phi (f.fn (cns (A.mul (sep.v k) a0) t)) := by
    intro a0 t
    have := sep.central V a0 (fun x y => linComp K V (ρ.act x) (f.fn (cns y t)))
      (fun x y z => by rw [phi_inj_iff]; simp only [phi_comp, phi_add, R_add, add_mul])
      (fun x y z => by
        rw [phi_inj_iff]
        simp only [phi_comp, phi_add]
        rw [← upd0_cns x t (A.add y z), cochain_add, upd0_cns, upd0_cns, mul_add])
      (fun c x y w => ρ.map_smul c x _)
      (fun c x y w => by
        show (ρ.act x).toFun ((f.fn (cns (A.smul c y) t)).toFun w) =
          V.smul c ((ρ.act x).toFun ((f.fn (cns y t)).toFun w))
        rw [← upd0_cns y t (A.smul c y), f.map_smul_at, upd0_cns, (ρ.act x).map_smul])
    have := congrArg phi this
    simpa only [phi_sum, phi_comp] using this
  refine ⟨sepG ρ sep f, fun a => ?_⟩
  have hk : ∀ k, phi (ρ.act (sep.v k)) * phi (f.fn a) -
      phi (f.fn (cns (A.mul (sep.v k) (a 0)) (tailVec a))) -
      ∑ i : Fin n, (-1) ^ (i.val + 1) * phi (f.fn (cns (sep.v k) (mulAt i a))) -
      (-1) ^ (n + 1) * (phi (f.fn (cns (sep.v k) (initVec a))) * phi (ρ.act (a (Fin.last n)))) = 0 := by
    intro k
    have h0 := (cocycle_iff ρ f).1 hf (cns (sep.v k) a)
    rw [phi_delta, Fin.sum_univ_succ] at h0
    simp only [cns_zero, tail_cns, mulAt_cns0, mulAt_cns_succ, init_cns, cns_last, Fin.val_zero,
      Fin.val_succ] at h0
    rw [← h0]
    simp only [neg1_succ, pow_zero, neg_mul, one_mul, neg_neg, Finset.sum_neg_distrib]
    abel
  rw [phi_inj_iff, phi_delta]
  simp only [sepG_phi]
  rw [Finset.mul_sum]
  simp only [← mul_assoc, ← R_mul]
  rw [hcent]
  have htot : ∑ k, phi (ρ.act (sep.u k)) * (phi (ρ.act (sep.v k)) * phi (f.fn a) -
      phi (f.fn (cns (A.mul (sep.v k) (a 0)) (tailVec a))) -
      ∑ i : Fin n, (-1) ^ (i.val + 1) * phi (f.fn (cns (sep.v k) (mulAt i a))) -
      (-1) ^ (n + 1) * (phi (f.fn (cns (sep.v k) (initVec a))) * phi (ρ.act (a (Fin.last n))))) = 0 := by
    simp only [hk, mul_zero, Finset.sum_const_zero]
  simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, hsum1, one_mul] at htot
  rw [← sub_eq_zero, ← neg_eq_zero, ← htot]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc, npow_comm]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))]
  abel

end


section
variable {K : CRing} {A : KAlg K} {V : KMod K}

theorem simpl {n : Nat} (a : Fin (n + 2) → A.Carrier) (i j : Nat) (hij : i ≤ j) (hj : j < n) :
    mulAt (A := A) (⟨i, by omega⟩ : Fin n) (mulAt (⟨j + 1, by omega⟩ : Fin (n + 1)) a) =
      mulAt (⟨j, hj⟩ : Fin n) (mulAt (⟨i, by omega⟩ : Fin (n + 1)) a) := by
  funext k
  simp only [mulAt, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> (try simp only [Fin.val_castSucc, Fin.val_succ] at *) <;>
    first
    | rfl
    | (exfalso; omega)
    | (congr 1; ext; simp; omega)
    | (congr 1 <;> (congr 1; ext; simp; omega))
    | (rw [A.mul_assoc]; congr 1 <;> (congr 1; ext; simp; omega))

def invo {n : Nat} (p : Fin (n + 1) × Fin n) : Fin (n + 1) × Fin n :=
  if h : p.1.val ≤ p.2.val then (⟨p.2.val + 1, by omega⟩, ⟨p.1.val, by omega⟩)
  else (⟨p.2.val, by omega⟩, ⟨p.1.val - 1, by omega⟩)

theorem invo_invo {n : Nat} (p : Fin (n + 1) × Fin n) : invo (invo p) = p := by
  rcases p with ⟨i, j⟩
  unfold invo
  by_cases h : i.val ≤ j.val
  · simp only [h, dif_pos]
    rw [dif_neg (by show ¬ (j.val + 1 ≤ i.val); omega)]
    ext <;> simp
  · simp only [h, dif_neg, not_false_eq_true]
    rw [dif_pos (by show j.val ≤ i.val - 1; omega)]
    ext <;> simp <;> omega

theorem invo_ne {n : Nat} (p : Fin (n + 1) × Fin n) : invo p ≠ p := by
  rcases p with ⟨i, j⟩
  unfold invo
  by_cases h : i.val ≤ j.val
  · rw [dif_pos h]; intro e; have := congrArg (fun q => q.1.val) e; simp at this; omega
  · rw [dif_neg h]; intro e; have := congrArg (fun q => q.1.val) e; simp at this; omega

theorem neg1_L2 (a b : Nat) (Z : EE V) :
    (-1 : EE V) ^ a * ((-1) ^ b * Z) + (-1) ^ (b + 1) * ((-1) ^ a * Z) = 0 := by
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, show b + 1 + a = (a + b) + 1 by omega,
    pow_succ]
  noncomm_ring

theorem double_sum_zero {n : Nat} (F : (Fin n → A.Carrier) → EE V) (a : Fin (n + 2) → A.Carrier) :
    ∑ i : Fin (n + 1), (-1 : EE V) ^ (i.val + 1) *
      ∑ j : Fin n, (-1) ^ (j.val + 1) * F (mulAt j (mulAt i a)) = 0 := by
  simp only [Finset.mul_sum]
  rw [← Finset.sum_product' (f := fun (i : Fin (n + 1)) (j : Fin n) =>
    (-1 : EE V) ^ (i.val + 1) * ((-1) ^ (j.val + 1) * F (mulAt j (mulAt i a))))]
  refine Finset.sum_ninvolution invo ?_ (fun p _ => invo_ne p) (fun p => by simp) invo_invo
  rintro ⟨i, j⟩
  unfold invo
  by_cases h : i.val ≤ j.val
  · rw [dif_pos h]
    simp only
    rw [simpl a i.val j.val h j.isLt]
    simp only [Fin.eta]
    exact neg1_L2 (i.val + 1) (j.val + 1) _
  · rw [dif_neg h]
    simp only
    have e : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp; omega)
    have hs := simpl a j.val (i.val - 1) (by omega) (by omega)
    rw [e] at hs
    rw [← hs]
    simp only [Fin.eta]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val), add_comm]
    exact neg1_L2 (j.val + 1) i.val _

end


section
variable {K : CRing} {A : KAlg K} {V : KMod K}

theorem M1 {n : Nat} (a : Fin (n + 2) → A.Carrier) :
    mulAt (A := A) (0 : Fin (n + 1)) a 0 = A.mul (a 0) (tailVec a 0) := by
  simp only [mulAt, tailVec]; simp

theorem M2 {n : Nat} (a : Fin (n + 2) → A.Carrier) :
    tailVec (mulAt (A := A) (0 : Fin (n + 1)) a) = tailVec (tailVec a) := by
  funext k
  simp only [mulAt, tailVec, Fin.val_succ, Fin.val_zero]
  simp

theorem M3 {n : Nat} (a : Fin (n + 2) → A.Carrier) (i : Fin n) :
    mulAt (A := A) i.succ a 0 = a 0 := by
  simp only [mulAt, Fin.val_succ, Fin.val_zero]; simp

theorem M4 {n : Nat} (a : Fin (n + 2) → A.Carrier) (i : Fin n) :
    tailVec (mulAt (A := A) i.succ a) = mulAt i (tailVec a) := by
  funext k
  simp only [mulAt, tailVec, Fin.val_succ, Fin.val_castSucc]
  split_ifs <;> first
    | rfl
    | (exfalso; omega)
    | (congr 1; ext; simp; omega)
    | (congr 1 <;> (congr 1; ext; simp; omega))

theorem M5 {n : Nat} (a : Fin (n + 2) → A.Carrier) :
    initVec (mulAt (A := A) (Fin.last n) a) = initVec (initVec a) := by
  funext k
  simp only [mulAt, initVec, Fin.val_castSucc, Fin.val_last]
  split_ifs <;> first
    | rfl
    | (exfalso; omega)

theorem M6 {n : Nat} (a : Fin (n + 2) → A.Carrier) :
    mulAt (A := A) (Fin.last n) a (Fin.last n) = A.mul (initVec a (Fin.last n)) (a (Fin.last (n + 1))) := by
  simp only [mulAt, initVec]; simp

theorem M7 {n : Nat} (a : Fin (n + 2) → A.Carrier) (i : Fin n) :
    initVec (mulAt (A := A) i.castSucc a) = mulAt i (initVec a) := by
  funext k
  simp only [mulAt, initVec, Fin.val_castSucc]
  split_ifs <;> first
    | rfl
    | (exfalso; omega)
    | (congr 1; ext; simp; omega)
    | (congr 1 <;> (congr 1; ext; simp; omega))

theorem M8 {n : Nat} (a : Fin (n + 2) → A.Carrier) (i : Fin n) :
    mulAt (A := A) i.castSucc a (Fin.last n) = a (Fin.last (n + 1)) := by
  simp only [mulAt, Fin.val_castSucc, Fin.val_last]
  rw [if_neg (by omega), if_neg (by omega)]
  rfl

theorem M9 {n : Nat} (a : Fin (n + 2) → A.Carrier) :
    tailVec (initVec a) = initVec (tailVec a) := by
  funext k; rfl

theorem M10 {n : Nat} (a : Fin (n + 2) → A.Carrier) : initVec a 0 = a 0 := rfl

theorem M11 {n : Nat} (a : Fin (n + 2) → A.Carrier) :
    tailVec a (Fin.last n) = a (Fin.last (n + 1)) := rfl

theorem gA (X Y Z : EE V) : (-1 : EE V) ^ (0 + 1) * (X * Y * Z) = -(X * (Y * Z)) := by
  simp [mul_assoc]

theorem gB {m : Nat} (X : EE V) (Y : Fin m → EE V) :
    ∑ x : Fin m, (-1 : EE V) ^ (x.val + 1 + 1) * (X * Y x) = -(X * ∑ i : Fin m, (-1) ^ (i.val + 1) * Y i) := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [npow_comm, pow_succ]
  noncomm_ring

theorem gC (n : Nat) (X Y Z : EE V) :
    (-1 : EE V) ^ (n + 1 + 1) * (X * Y * Z) = -(X * ((-1) ^ (n + 1) * (Y * Z))) := by
  rw [npow_comm, pow_succ]
  noncomm_ring

theorem gD {m : Nat} (n : Nat) (Y : Fin m → EE V) (Z : EE V) :
    (-1 : EE V) ^ (n + 1 + 1) * ((∑ i : Fin m, (-1) ^ (i.val + 1) * Y i) * Z) =
      -(∑ x : Fin m, (-1) ^ (x.val + 1) * ((-1) ^ (n + 1) * (Y x * Z))) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
    show n + 1 + 1 + (i.val + 1) = (i.val + 1 + (n + 1)) + 1 by omega, pow_succ]
  noncomm_ring

theorem gE (n : Nat) (Y Z1 Z2 : EE V) :
    (-1 : EE V) ^ (n + 1 + 1) * ((-1) ^ (n + 1) * (Y * Z1) * Z2) =
      -((-1) ^ (n + 1) * ((-1) ^ (n + 1) * (Y * (Z1 * Z2)))) := by
  rw [pow_succ]
  noncomm_ring

theorem delta_sq (ρ : AlgRep K A V) {n : Nat} (f : HochCochain K A V n) (a : Fin (n + 2) → A.Carrier) :
    phi (ρ.act (a 0)) * phi (hochDiffFn K A V ρ f (tailVec a)) +
      ∑ i : Fin (n + 1), (-1) ^ (i.val + 1) * phi (hochDiffFn K A V ρ f (mulAt i a)) +
      (-1) ^ (n + 1 + 1) * (phi (hochDiffFn K A V ρ f (initVec a)) *
        phi (ρ.act (a (Fin.last (n + 1))))) = 0 := by
  simp only [phi_delta]
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ (f := fun x : Fin (n + 1) => (-1 : EE V) ^ (x.val + 1) *
    (phi (ρ.act (mulAt x a 0)) * phi (f.fn (tailVec (mulAt x a)))))]
  rw [Fin.sum_univ_castSucc (f := fun x : Fin (n + 1) => (-1 : EE V) ^ (x.val + 1) *
    ((-1) ^ (n + 1) * (phi (f.fn (initVec (mulAt x a))) * phi (ρ.act (mulAt x a (Fin.last n))))))]
  have h2 := double_sum_zero (V := V) (fun b => phi (f.fn b)) a
  rw [h2]
  simp only [M1, M2, M3, M4, M5, M6, M7, M8, M9, M10, M11, R_mul, Fin.val_zero, Fin.val_succ,
    Fin.val_castSucc, Fin.val_last]
  rw [gA, gB, gC, gD, gE]
  abel

end


section
variable {K : CRing} {A : KAlg K} {V : KMod K}

theorem U5a {n : Nat} (a : Fin (n + 1) → A.Carrier) (i : Fin n) (j : Fin (n + 1)) (z : A.Carrier)
    (h : j.val < i.val) : mulAt (A := A) i (updAt a j z) = updAt (mulAt i a) ⟨j.val, by omega⟩ z := by
  funext k
  simp only [mulAt, updAt]
  split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_mk] at *) <;>
    first
    | rfl
    | (exfalso; omega)
    | (congr 1; apply Fin.ext; simp; omega)
    | (congr 1 <;> congr 1 <;> apply Fin.ext <;> simp <;> omega)
    | (congr 1 <;> first | rfl | (congr 1; apply Fin.ext; simp; omega))

theorem U5b {n : Nat} (a : Fin (n + 1) → A.Carrier) (i : Fin n) (j : Fin (n + 1)) (z : A.Carrier)
    (h : j.val = i.val) : mulAt (A := A) i (updAt a j z) = updAt (mulAt i a) i (A.mul z (a i.succ)) := by
  funext k
  simp only [mulAt, updAt]
  split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_mk] at *) <;>
    first
    | rfl
    | (exfalso; omega)
    | (congr 1; apply Fin.ext; simp; omega)
    | (congr 1 <;> congr 1 <;> apply Fin.ext <;> simp <;> omega)
    | (congr 1 <;> first | rfl | (congr 1; apply Fin.ext; simp; omega))

theorem U5c {n : Nat} (a : Fin (n + 1) → A.Carrier) (i : Fin n) (j : Fin (n + 1)) (z : A.Carrier)
    (h : j.val = i.val + 1) :
    mulAt (A := A) i (updAt a j z) = updAt (mulAt i a) i (A.mul (a i.castSucc) z) := by
  funext k
  simp only [mulAt, updAt]
  split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_mk] at *) <;>
    first
    | rfl
    | (exfalso; omega)
    | (congr 1; apply Fin.ext; simp; omega)
    | (congr 1 <;> congr 1 <;> apply Fin.ext <;> simp <;> omega)
    | (congr 1 <;> first | rfl | (congr 1; apply Fin.ext; simp; omega))

theorem U5d {n : Nat} (a : Fin (n + 1) → A.Carrier) (i : Fin n) (j : Fin (n + 1)) (z : A.Carrier)
    (h : i.val + 1 < j.val) :
    mulAt (A := A) i (updAt a j z) = updAt (mulAt i a) ⟨j.val - 1, by omega⟩ z := by
  funext k
  simp only [mulAt, updAt]
  split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_mk] at *) <;>
    first
    | rfl
    | (exfalso; omega)
    | (congr 1; apply Fin.ext; simp; omega)
    | (congr 1 <;> congr 1 <;> apply Fin.ext <;> simp <;> omega)
    | (congr 1 <;> first | rfl | (congr 1; apply Fin.ext; simp; omega))


theorem tail_upd0 {n : Nat} (a : Fin (n + 1) → A.Carrier) (z : A.Carrier) :
    tailVec (updAt a 0 z) = tailVec a := by
  funext k; simp [tailVec, updAt, Fin.succ_ne_zero]

theorem upd0_0 {n : Nat} (a : Fin (n + 1) → A.Carrier) (z : A.Carrier) : updAt a 0 z 0 = z := by
  simp [updAt]

theorem tail_upd_succ {n : Nat} (a : Fin (n + 1) → A.Carrier) (j : Fin n) (z : A.Carrier) :
    tailVec (updAt a j.succ z) = updAt (tailVec a) j z := by
  funext k; simp [tailVec, updAt, Fin.succ_inj]

theorem upd_succ_0 {n : Nat} (a : Fin (n + 1) → A.Carrier) (j : Fin n) (z : A.Carrier) :
    updAt a j.succ z 0 = a 0 := by
  simp [updAt, (Fin.succ_ne_zero j).symm]

theorem init_upd_last {n : Nat} (a : Fin (n + 1) → A.Carrier) (z : A.Carrier) :
    initVec (updAt a (Fin.last n) z) = initVec a := by
  funext k; simp [initVec, updAt, Fin.castSucc_ne_last]

theorem upd_last_last {n : Nat} (a : Fin (n + 1) → A.Carrier) (z : A.Carrier) :
    updAt a (Fin.last n) z (Fin.last n) = z := by
  simp [updAt]

theorem init_upd_cs {n : Nat} (a : Fin (n + 1) → A.Carrier) (j : Fin n) (z : A.Carrier) :
    initVec (updAt a j.castSucc z) = updAt (initVec a) j z := by
  funext k; simp [initVec, updAt, Fin.castSucc_inj]

theorem upd_cs_last {n : Nat} (a : Fin (n + 1) → A.Carrier) (j : Fin n) (z : A.Carrier) :
    updAt a j.castSucc z (Fin.last n) = a (Fin.last n) := by
  simp [updAt, (Fin.castSucc_ne_last j).symm]

def LinAt {n : Nat} (V : KMod K) (j : Fin n) (G : (Fin n → A.Carrier) → EE V) : Prop :=
  (∀ a x y, G (updAt a j (A.add x y)) = G (updAt a j x) + G (updAt a j y)) ∧
  (∀ a c x, G (updAt a j (A.smul c x)) = S V c * G (updAt a j x))

theorem LinAt_add {n : Nat} {j : Fin n} {G H : (Fin n → A.Carrier) → EE V}
    (hG : LinAt V j G) (hH : LinAt V j H) : LinAt V j (fun a => G a + H a) := by
  refine ⟨fun a x y => ?_, fun a c x => ?_⟩
  · simp only [hG.1, hH.1]; abel
  · simp only [hG.2, hH.2, mul_add]

theorem LinAt_sum {n m : Nat} {j : Fin n} {G : Fin m → (Fin n → A.Carrier) → EE V}
    (hG : ∀ i, LinAt V j (G i)) : LinAt V j (fun a => ∑ i, G i a) := by
  refine ⟨fun a x y => ?_, fun a c x => ?_⟩
  · simp only [(hG _).1, Finset.sum_add_distrib]
  · simp only [(hG _).2, Finset.mul_sum]

theorem LinAt_neg1 {n : Nat} {j : Fin n} {G : (Fin n → A.Carrier) → EE V} (k : Nat)
    (hG : LinAt V j G) : LinAt V j (fun a => (-1) ^ k * G a) := by
  refine ⟨fun a x y => ?_, fun a c x => ?_⟩
  · simp only [hG.1, mul_add]
  · simp only [hG.2]
    rw [← mul_assoc, ← mul_assoc, ((Commute.neg_one_left (S V c)).pow_left k).eq]

theorem lin_mul (f : HochCochain K A V n) (i : Fin n) (j : Fin (n + 1)) :
    LinAt V j (fun a => phi (f.fn (mulAt i a))) := by
  rcases lt_trichotomy j.val i.val with h | h | h
  · refine ⟨fun a x y => ?_, fun a c x => ?_⟩
    · simp only [U5a _ i j _ h, cochain_add]
    · simp only [U5a _ i j _ h, cochain_smul]
  · refine ⟨fun a x y => ?_, fun a c x => ?_⟩
    · simp only [U5b _ i j _ h, A.right_distrib, cochain_add]
    · simp only [U5b _ i j _ h, ← A.smul_mul_assoc, cochain_smul]
  · rcases Nat.lt_or_ge (i.val + 1) j.val with h' | h'
    · refine ⟨fun a x y => ?_, fun a c x => ?_⟩
      · simp only [U5d _ i j _ h', cochain_add]
      · simp only [U5d _ i j _ h', cochain_smul]
    · have h'' : j.val = i.val + 1 := by omega
      refine ⟨fun a x y => ?_, fun a c x => ?_⟩
      · simp only [U5c _ i j _ h'', A.left_distrib, cochain_add]
      · simp only [U5c _ i j _ h'', ← A.mul_smul_comm, cochain_smul]

theorem lin_T0 (ρ : AlgRep K A V) (f : HochCochain K A V n) (j : Fin (n + 1)) :
    LinAt V j (fun a => phi (ρ.act (a 0)) * phi (f.fn (tailVec a))) := by
  refine Fin.cases ?_ (fun j => ?_) j
  · refine ⟨fun a x y => ?_, fun a c x => ?_⟩
    · simp only [tail_upd0, upd0_0, R_add, add_mul]
    · simp only [tail_upd0, upd0_0, R_smul, mul_assoc]
  · refine ⟨fun a x y => ?_, fun a c x => ?_⟩
    · simp only [tail_upd_succ, upd_succ_0, cochain_add, mul_add]
    · simp only [tail_upd_succ, upd_succ_0, cochain_smul, S_comm_mul]

theorem lin_Tl (ρ : AlgRep K A V) (f : HochCochain K A V n) (j : Fin (n + 1)) :
    LinAt V j (fun a => phi (f.fn (initVec a)) * phi (ρ.act (a (Fin.last n)))) := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · refine ⟨fun a x y => ?_, fun a c x => ?_⟩
    · simp only [init_upd_last, upd_last_last, R_add, mul_add]
    · simp only [init_upd_last, upd_last_last, R_smul, S_comm_mul]
  · refine ⟨fun a x y => ?_, fun a c x => ?_⟩
    · simp only [init_upd_cs, upd_cs_last, cochain_add, add_mul]
    · simp only [init_upd_cs, upd_cs_last, cochain_smul, mul_assoc]

theorem lin_delta (ρ : AlgRep K A V) (f : HochCochain K A V n) (j : Fin (n + 1)) :
    LinAt V j (fun a => phi (hochDiffFn K A V ρ f a)) := by
  have e : (fun a => phi (hochDiffFn K A V ρ f a)) = fun a =>
      (phi (ρ.act (a 0)) * phi (f.fn (tailVec a)) +
      ∑ i : Fin n, (-1) ^ (i.val + 1) * phi (f.fn (mulAt i a))) +
      (-1) ^ (n + 1) * (phi (f.fn (initVec a)) * phi (ρ.act (a (Fin.last n)))) :=
    funext (phi_delta ρ f)
  rw [e]
  exact LinAt_add (LinAt_add (lin_T0 ρ f j) (LinAt_sum (fun i => LinAt_neg1 _ (lin_mul f i j))))
    (LinAt_neg1 _ (lin_Tl ρ f j))

def dCochain (ρ : AlgRep K A V) (f : HochCochain K A V n) : HochCochain K A V (n + 1) :=
  mkCochain (n + 1) (fun a => hochDiffFn K A V ρ f a)
    (fun a j x y => (lin_delta ρ f j).1 a x y) (fun a j c x => (lin_delta ρ f j).2 a c x)

theorem part1a (ρ : AlgRep K A V) (f : HochCochain K A V n) :
    ∃ df : HochCochain K A V (n + 1),
      (∀ a, df.fn a = hochDiffFn K A V ρ f a) ∧ IsHochCocycle K A V ρ df := by
  refine ⟨dCochain ρ f, fun a => rfl, ?_⟩
  rw [cocycle_iff]
  intro a
  rw [phi_delta]
  exact delta_sq ρ f a

end

end X222W2H

open OMA.S_mo_108790 in
theorem OMA.solution : type_of% @OMA.S_mo_108790.main :=
  ⟨fun _ _ _ ρ _ => ⟨fun f => X222W2H.part1a ρ f, fun f => X222W2H.part1b ρ f,
      fun ψ => X222W2H.part1c ρ ψ, fun f a0 a v => X222W2H.part1d ρ f a0 a v⟩,
    fun _ _ _ ρ T => X222W2H.part2 ρ T,
    fun _ _ _ ρ ρ1 => ⟨X222W2H.part3a ρ ρ1, fun ρ1' => X222W2H.part3b ρ ρ1 ρ1', X222W2H.part3c ρ ρ1⟩,
    fun _ _ _ ρ m ρs h => X222W2H.part4 ρ m ρs h,
    fun _ _ _ ρ ρ1 ρ1' h1 h2 hg => X222W2H.part4c ρ ρ1 ρ1' h1 h2 hg,
    fun _ _ _ ρ sep n f hf => X222W2H.part5 ρ sep n f hf,
    fun _ hK => X222W2H.part6 hK⟩
