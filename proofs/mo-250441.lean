import OMAStatements.S_mo_250441
import Mathlib
-- Credit: @pankajarm

namespace OMA.X253B

open OMA.S_mo_250441

universe u

section perm
variable {R : Type u} [CommRing R]

def permIso (A B : FreeAlg R) (σ : Fin A.rank ≃ Fin B.rank)
    (hmul : ∀ i j k, B.mul (σ i) (σ j) (σ k) = A.mul i j k) (hone : ∀ i, B.one (σ i) = A.one i) :
    FreeAlgIso A B where
  toMat l k := if σ k = l then 1 else 0
  invMat k l := if σ k = l then 1 else 0
  to_inv i j := by
    rw [Finset.sum_eq_single (σ.symm i)]
    · by_cases h : i = j <;> simp [h]
    · intro b _ hb
      have : σ b ≠ i := fun h => hb (by rw [← h]; simp)
      simp [this]
    · simp
  inv_to i j := by
    rw [Finset.sum_eq_single (σ i)]
    · by_cases h : i = j
      · simp [h]
      · have : σ j ≠ σ i := fun h' => h (σ.injective h').symm
        simp [h, this]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  map_one j := by
    rw [Finset.sum_eq_single (σ.symm j)]
    · simp [← hone]
    · intro b _ hb
      have : σ b ≠ j := fun h => hb (by rw [← h]; simp)
      simp [this]
    · simp
  map_mul a b l := by
    rw [Finset.sum_eq_single (σ.symm l), Finset.sum_eq_single (σ a), Finset.sum_eq_single (σ b)]
    · simp only [Equiv.apply_symm_apply, if_true, one_mul]
      rw [← hmul a b (σ.symm l), Equiv.apply_symm_apply]
    all_goals first
      | (intro x _ hx; simp [Ne.symm hx]; done)
      | (intro x _ hx; refine Finset.sum_eq_zero fun y _ => ?_; simp [Ne.symm hx]; done)
      | (intro x _ hx
         have : σ x ≠ l := fun h => hx (by rw [← h]; simp)
         simp [this]; done)
      | simp

def tIdx (A B : FreeAlg R) : Fin (tensorAlg A B).rank ≃ Fin A.rank × Fin B.rank := finProdFinEquiv.symm

theorem tmul (A B : FreeAlg R) (i j k : Fin (tensorAlg A B).rank) :
    (tensorAlg A B).mul i j k = A.mul (tIdx A B i).1 (tIdx A B j).1 (tIdx A B k).1 *
      B.mul (tIdx A B i).2 (tIdx A B j).2 (tIdx A B k).2 := rfl
theorem tone (A B : FreeAlg R) (i : Fin (tensorAlg A B).rank) :
    (tensorAlg A B).one i = A.one (tIdx A B i).1 * B.one (tIdx A B i).2 := rfl

theorem equiv_of_perm (A B : AzumayaAlg R) (σ : Fin A.rank ≃ Fin B.rank)
    (hmul : ∀ i j k, B.mul (σ i) (σ j) (σ k) = A.mul i j k) (hone : ∀ i, B.one (σ i) = A.one i) :
    BrauerGroup.mk A = BrauerGroup.mk B := by
  apply Quot.sound
  refine ⟨1, 1, Nat.one_pos, Nat.one_pos, ⟨permIso _ _
    ((tIdx _ _).trans ((Equiv.prodCongr σ (Equiv.refl _)).trans (tIdx _ _).symm)) ?_ ?_⟩⟩
  · intro i j k
    simp only [tmul, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_fst,
      Prod.map_snd, Equiv.refl_apply, hmul]
  · intro i
    simp only [tone, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_fst,
      Prod.map_snd, Equiv.refl_apply, hone]

theorem mul_mk (A B : AzumayaAlg R) :
    BrauerGroup.mul (BrauerGroup.mk A) (BrauerGroup.mk B) = BrauerGroup.mk (A.tensor B) := rfl

theorem amul (A B : AzumayaAlg R) (i j k : Fin (A.tensor B).rank) :
    (A.tensor B).mul i j k = A.mul (tIdx A.toFreeAlg B.toFreeAlg i).1 (tIdx A.toFreeAlg B.toFreeAlg j).1
      (tIdx A.toFreeAlg B.toFreeAlg k).1 *
      B.mul (tIdx A.toFreeAlg B.toFreeAlg i).2 (tIdx A.toFreeAlg B.toFreeAlg j).2
        (tIdx A.toFreeAlg B.toFreeAlg k).2 := rfl
theorem aone (A B : AzumayaAlg R) (i : Fin (A.tensor B).rank) :
    (A.tensor B).one i = A.one (tIdx A.toFreeAlg B.toFreeAlg i).1 * B.one (tIdx A.toFreeAlg B.toFreeAlg i).2 := rfl

def aIdx (A B : AzumayaAlg R) : Fin (A.tensor B).rank ≃ Fin A.rank × Fin B.rank := finProdFinEquiv.symm

theorem amul' (A B : AzumayaAlg R) (i j k : Fin (A.tensor B).rank) :
    (A.tensor B).mul i j k = A.mul (aIdx A B i).1 (aIdx A B j).1 (aIdx A B k).1 *
      B.mul (aIdx A B i).2 (aIdx A B j).2 (aIdx A B k).2 := rfl
theorem aone' (A B : AzumayaAlg R) (i : Fin (A.tensor B).rank) :
    (A.tensor B).one i = A.one (aIdx A B i).1 * B.one (aIdx A B i).2 := rfl

theorem br_assoc (A B C : AzumayaAlg R) :
    BrauerGroup.mul (BrauerGroup.mul (BrauerGroup.mk A) (BrauerGroup.mk B)) (BrauerGroup.mk C) =
      BrauerGroup.mul (BrauerGroup.mk A) (BrauerGroup.mul (BrauerGroup.mk B) (BrauerGroup.mk C)) := by
  rw [mul_mk, mul_mk, mul_mk, mul_mk]
  refine equiv_of_perm _ _ ((aIdx _ _).trans ((Equiv.prodCongr (aIdx A B) (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) (aIdx B C).symm).trans
    (aIdx _ _).symm)))) ?_ ?_
  · intro i j k
    simp only [amul', Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_fst,
      Prod.map_snd, Equiv.refl_apply, Equiv.prodAssoc_apply]
    ring
  · intro i
    simp only [aone', Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_fst,
      Prod.map_snd, Equiv.refl_apply, Equiv.prodAssoc_apply]
    ring

theorem br_comm (A B : AzumayaAlg R) :
    BrauerGroup.mul (BrauerGroup.mk A) (BrauerGroup.mk B) =
      BrauerGroup.mul (BrauerGroup.mk B) (BrauerGroup.mk A) := by
  rw [mul_mk, mul_mk]
  refine equiv_of_perm _ _ ((aIdx _ _).trans ((Equiv.prodComm _ _).trans (aIdx _ _).symm)) ?_ ?_
  · intro i j k
    simp only [amul', Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodComm_apply, Prod.fst_swap,
      Prod.snd_swap]
    ring
  · intro i
    simp only [aone', Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodComm_apply, Prod.fst_swap,
      Prod.snd_swap]
    ring

theorem br_unit (A : AzumayaAlg R) :
    BrauerGroup.mul (BrauerGroup.mk A) (BrauerGroup.trivial R) = BrauerGroup.mk A := by
  rw [BrauerGroup.trivial, mul_mk]
  refine equiv_of_perm _ _ ((aIdx _ _).trans ((Equiv.prodCongr (Equiv.refl _)
    (show Fin (trivialAzumaya R).rank ≃ PUnit.{1} from Equiv.equivPUnit (Fin 1))).trans
    (Equiv.prodPUnit _))) ?_ ?_
  · intro i j k
    rw [amul']
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Equiv.refl_apply,
      Equiv.prodPUnit_apply]
    exact (mul_one _).symm
  · intro i
    rw [aone']
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Equiv.refl_apply,
      Equiv.prodPUnit_apply]
    exact (mul_one _).symm

end perm


theorem pullback_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T)
    (x : BrauerGroup R) : BrauerGroup.pullback g (BrauerGroup.pullback f x) =
      BrauerGroup.pullback (g.comp f) x := by
  induction x using Quot.ind
  rfl

theorem pullback_trivial {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    BrauerGroup.pullback f (BrauerGroup.trivial R) = BrauerGroup.trivial S := by
  show BrauerGroup.mk ((trivialAzumaya R).baseChange f) = BrauerGroup.mk (trivialAzumaya S)
  have : (trivialAzumaya R).baseChange f = trivialAzumaya S := by
    simp only [AzumayaAlg.baseChange, trivialAzumaya, AzumayaAlg.mk.injEq, FreeAlg.mk.injEq, map_one]
    simp
  rw [this]

theorem part2 (k : Type u) [Field k] (C : AffSubcat k) (pt : C.Obj)
    (e : letI := C.commRing pt; C.ring pt ≃+* k)
    (toPt : ∀ X : C.Obj, C.Hom X pt) (c : FunctorialBrauerClass C) :
    (∀ X : C.Obj,
        letI := C.commRing pt
        letI := C.commRing X
        c.val X = BrauerGroup.pullback
          ((C.comap (toPt X)).comp e.symm.toRingHom)
          (BrauerGroup.pullback e.toRingHom (c.val pt))) ∧
      ((∀ α : S_mo_250441.BrauerGroup k, α = BrauerGroup.trivial k) →
        ∀ X : C.Obj, c.val X = @BrauerGroup.trivial (C.ring X) (C.commRing X)) := by
  letI := C.commRing pt
  have h1 : ∀ X : C.Obj,
      letI := C.commRing X
      c.val X = BrauerGroup.pullback
          ((C.comap (toPt X)).comp e.symm.toRingHom)
          (BrauerGroup.pullback e.toRingHom (c.val pt)) := by
    intro X
    let _ := C.commRing X
    rw [pullback_comp, c.natural (toPt X)]
    congr 1
    ext x
    simp
  refine ⟨h1, fun hk X => ?_⟩
  letI := C.commRing X
  rw [h1 X, hk (BrauerGroup.pullback e.toRingHom (c.val pt)), pullback_trivial]

section inv
variable {R : Type u} [CommRing R]

def sIdx (A : AzumayaAlg R) :
    Fin (tensorAlg (A.tensor A.op).toFreeAlg (matAlg R 1 Nat.one_pos)).rank ≃ Fin A.rank × Fin A.rank :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin 1))).trans
    (Equiv.prodUnique _ _))

def tIdx' (A : AzumayaAlg R) :
    Fin (tensorAlg (trivialAzumaya R).toFreeAlg (matAlg R A.rank A.rank_pos)).rank ≃
      Fin A.rank × Fin A.rank :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl (Fin 1)) finProdFinEquiv.symm).trans
    (Equiv.uniqueProd _ _))

theorem smul_eq (A : AzumayaAlg R) (i j k) :
    (tensorAlg (A.tensor A.op).toFreeAlg (matAlg R 1 Nat.one_pos)).mul i j k =
      A.mul (sIdx A i).1 (sIdx A j).1 (sIdx A k).1 * A.mul (sIdx A j).2 (sIdx A i).2 (sIdx A k).2 := by
  show (A.tensor A.op).mul _ _ _ * (matAlg R 1 Nat.one_pos).mul _ _ _ = _
  rw [show (matAlg R 1 Nat.one_pos).mul (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2
    (finProdFinEquiv.symm k).2 = (1 : R) from
    if_pos ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, mul_one]
  rfl

theorem sone_eq (A : AzumayaAlg R) (i) :
    (tensorAlg (A.tensor A.op).toFreeAlg (matAlg R 1 Nat.one_pos)).one i =
      A.one (sIdx A i).1 * A.one (sIdx A i).2 := by
  show (A.tensor A.op).one _ * (matAlg R 1 Nat.one_pos).one _ = _
  rw [show (matAlg R 1 Nat.one_pos).one (finProdFinEquiv.symm i).2 = (1 : R) from
    if_pos (Subsingleton.elim _ _), mul_one]
  rfl

theorem tmul_eq (A : AzumayaAlg R) (i j k) :
    (tensorAlg (trivialAzumaya R).toFreeAlg (matAlg R A.rank A.rank_pos)).mul i j k =
      if (tIdx' A i).2 = (tIdx' A j).1 ∧ (tIdx' A i).1 = (tIdx' A k).1 ∧ (tIdx' A j).2 = (tIdx' A k).2
      then 1 else 0 := by
  show (1 : R) * _ = _
  rw [one_mul]
  rfl

theorem tone_eq (A : AzumayaAlg R) (i) :
    (tensorAlg (trivialAzumaya R).toFreeAlg (matAlg R A.rank A.rank_pos)).one i =
      if (tIdx' A i).1 = (tIdx' A i).2 then 1 else 0 := by
  show (1 : R) * _ = _
  rw [one_mul]
  rfl

theorem tri {α : Type*} [Fintype α] (f g : α → α → α → R) (e : α × α × α ≃ α × α × α)
    (h : ∀ x y z, f x y z = g (e (x, y, z)).1 (e (x, y, z)).2.1 (e (x, y, z)).2.2) :
    ∑ x, ∑ y, ∑ z, f x y z = ∑ x, ∑ y, ∑ z, g x y z := by
  have H : ∀ F : α → α → α → R, ∑ x, ∑ y, ∑ z, F x y z = ∑ p : α × α × α, F p.1 p.2.1 p.2.2 := by
    intro F
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type]
  rw [H f, H g]
  exact Fintype.sum_equiv e _ _ (fun p => h p.1 p.2.1 p.2.2)

def e231 {α : Type*} : α × α × α ≃ α × α × α where
  toFun p := (p.2.2, p.1, p.2.1)
  invFun p := (p.2.1, p.2.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl

def e312 {α : Type*} : α × α × α ≃ α × α × α where
  toFun p := (p.2.1, p.2.2, p.1)
  invFun p := (p.2.2, p.1, p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def e132 {α : Type*} : α × α × α ≃ α × α × α where
  toFun p := (p.1, p.2.2, p.2.1)
  invFun p := (p.1, p.2.2, p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def e213 {α : Type*} : α × α × α ≃ α × α × α where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def e321 {α : Type*} : α × α × α ≃ α × α × α where
  toFun p := (p.2.2, p.2.1, p.1)
  invFun p := (p.2.2, p.2.1, p.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem core (A : FreeAlg R) (a1 a2 b1 b2 c d : Fin A.rank) :
    ∑ k1, ∑ k2, (∑ r, A.mul k1 c r * A.mul r k2 d) * (A.mul a1 b1 k1 * A.mul b2 a2 k2) =
      ∑ m, (∑ r, A.mul a1 m r * A.mul r a2 d) * (∑ r, A.mul b1 c r * A.mul r b2 m) := by
  have L : ∑ k1, ∑ k2, (∑ r, A.mul k1 c r * A.mul r k2 d) * (A.mul a1 b1 k1 * A.mul b2 a2 k2) =
      ∑ r, (∑ k1, A.mul a1 b1 k1 * A.mul k1 c r) * (∑ k2, A.mul r k2 d * A.mul b2 a2 k2) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact tri _ _ e321 (fun x y z => by simp only [e321, Equiv.coe_fn_mk]; ring)
  rw [L]
  simp only [A.mul_assoc a1 b1 c, ← A.mul_assoc _ b2 a2 d]
  have R2 : ∑ m, (∑ r, A.mul a1 m r * A.mul r a2 d) * (∑ r, A.mul b1 c r * A.mul r b2 m) =
      ∑ s, A.mul b1 c s * ∑ t, A.mul t a2 d * (∑ m, A.mul a1 m t * A.mul s b2 m) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact tri _ _ e312 (fun x y z => by simp only [e312, Equiv.coe_fn_mk]; ring)
  rw [R2]
  simp only [← A.mul_assoc a1 _ b2]
  simp only [Finset.sum_mul, Finset.mul_sum]
  first
    | exact tri _ _ e321 (fun x y z => by simp only [e321, Equiv.coe_fn_mk]; ring)
    | exact tri _ _ e312 (fun x y z => by simp only [e312, Equiv.coe_fn_mk]; ring)
    | exact tri _ _ e231 (fun x y z => by simp only [e231, Equiv.coe_fn_mk]; ring)
    | exact tri _ _ e132 (fun x y z => by simp only [e132, Equiv.coe_fn_mk]; ring)
    | exact tri _ _ e213 (fun x y z => by simp only [e213, Equiv.coe_fn_mk]; ring)
    | exact tri _ _ (Equiv.refl _) (fun x y z => by simp only [Equiv.refl_apply]; ring)

theorem sum_s (A : AzumayaAlg R) (F : Fin (tensorAlg (A.tensor A.op).toFreeAlg (matAlg R 1 Nat.one_pos)).rank → R) :
    ∑ k, F k = ∑ x : Fin A.rank × Fin A.rank, F ((sIdx A).symm x) :=
  ((sIdx A).symm.sum_comp F).symm

theorem sum_t (A : AzumayaAlg R)
    (F : Fin (tensorAlg (trivialAzumaya R).toFreeAlg (matAlg R A.rank A.rank_pos)).rank → R) :
    ∑ k, F k = ∑ x : Fin A.rank × Fin A.rank, F ((tIdx' A).symm x) :=
  ((tIdx' A).symm.sum_comp F).symm

def invIso (A : AzumayaAlg R) : FreeAlgIso (tensorAlg (A.tensor A.op).toFreeAlg (matAlg R 1 Nat.one_pos))
    (tensorAlg (trivialAzumaya R).toFreeAlg (matAlg R A.rank A.rank_pos)) where
  toMat l k := envMatrix A.toFreeAlg (tIdx' A l) (sIdx A k)
  invMat k l := A.envInv (sIdx A k) (tIdx' A l)
  to_inv i j := by
    rw [sum_s]
    simp only [Equiv.apply_symm_apply]
    rw [A.env_mul_inv]
    simp only [(tIdx' A).injective.eq_iff]
  inv_to i j := by
    rw [sum_t]
    simp only [Equiv.apply_symm_apply]
    rw [A.inv_mul_env]
    simp only [(sIdx A).injective.eq_iff]
  map_one j := by
    rw [sum_s, tone_eq]
    simp only [sone_eq, Equiv.apply_symm_apply, envMatrix]
    rw [Fintype.sum_prod_type]
    have h1 := A.one_mul
    have h2 := A.mul_one
    calc ∑ a, ∑ b, (∑ r, A.mul a (tIdx' A j).2 r * A.mul r b (tIdx' A j).1) * (A.one a * A.one b)
        = ∑ r, (∑ a, A.one a * A.mul a (tIdx' A j).2 r) * (∑ b, A.mul r b (tIdx' A j).1 * A.one b) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          first
            | exact tri _ _ e321 (fun x y z => by simp only [e321, Equiv.coe_fn_mk]; ring)
            | exact tri _ _ e312 (fun x y z => by simp only [e312, Equiv.coe_fn_mk]; ring)
            | exact tri _ _ e231 (fun x y z => by simp only [e231, Equiv.coe_fn_mk]; ring)
            | exact tri _ _ e132 (fun x y z => by simp only [e132, Equiv.coe_fn_mk]; ring)
            | exact tri _ _ e213 (fun x y z => by simp only [e213, Equiv.coe_fn_mk]; ring)
      _ = _ := by
          simp only [h1, h2]
          rw [Finset.sum_eq_single (tIdx' A j).2]
          · by_cases h : (tIdx' A j).1 = (tIdx' A j).2
            · simp [h]
            · simp [h, Ne.symm h]
          · intro b _ hb; simp [Ne.symm hb]
          · simp
  map_mul a b l := by
    rw [sum_s]
    simp only [smul_eq, Equiv.apply_symm_apply, envMatrix]
    rw [Fintype.sum_prod_type, core]
    simp only [sum_t (A := A) (fun p => _), tmul_eq, Equiv.apply_symm_apply]
    simp only [Fintype.sum_prod_type]
    symm
    rw [Finset.sum_eq_single (tIdx' A l).1]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single m]
      · rw [Finset.sum_eq_single (tIdx' A l).2]
        · simp
        · intro y _ hy; simp only [true_and]; rw [if_neg hy]; ring
        · simp
      · intro y _ hy
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [if_neg (fun h => hy (h.1.symm))]; ring
      · simp
    · intro y _ hy
      refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun v _ => ?_
      simp [hy]
    · simp

theorem br_inv (A : AzumayaAlg R) :
    BrauerGroup.mul (BrauerGroup.mk A) (BrauerGroup.mk A.op) = BrauerGroup.trivial R := by
  rw [mul_mk]
  exact Quot.sound ⟨1, A.rank, Nat.one_pos, A.rank_pos, ⟨invIso A⟩⟩

end inv

section quat
variable {R : Type u} [CommRing R]

def qidx (a b : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] a b

def qcoef (u v : R) (a b : Fin 4) : R :=
  ![![1, 1, 1, 1], ![1, u, 1, u], ![1, -1, v, -v], ![1, -u, v, -(u * v)]] a b

def qmul (u v : R) (a b c : Fin 4) : R := if c = qidx a b then qcoef u v a b else 0

def qone (a : Fin 4) : R := if a = 0 then 1 else 0

set_option maxHeartbeats 4000000 in
theorem q_assoc (u v : R) (i j k l : Fin 4) :
    ∑ r, qmul u v i j r * qmul u v r k l = ∑ r, qmul u v i r l * qmul u v j k r := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Fin.sum_univ_four, qmul, qidx, qcoef] <;> ring

def sq (u v : R) : Fin 4 → R := ![u * v, v, u, -1]

def Np (u v : R) (p q : Fin 4 × Fin 4) : R :=
  ∑ m, sq u v m * qmul u v q.1 m p.1 * (sq u v q.2 * qmul u v q.2 m p.2)

def Eq4 (u v : R) (p s : Fin 4 × Fin 4) : R := ∑ r, qmul u v s.1 p.2 r * qmul u v r s.2 p.1

set_option maxHeartbeats 20000000 in
theorem EN (u v : R) (p q : Fin 4 × Fin 4) :
    ∑ s, Eq4 u v p s * Np u v s q = if p = q then 4 * u ^ 2 * v ^ 2 else 0 := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only [Eq4, Np, Fintype.sum_prod_type, Fin.sum_univ_four]
  fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;> simp [qmul, qidx, qcoef, sq] <;> ring

theorem q_one_mul (u v : R) (i j : Fin 4) :
    ∑ r, qone r * qmul u v r i j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, qmul, qidx, qcoef, qone]

theorem q_mul_one (u v : R) (i j : Fin 4) :
    ∑ r, qmul u v i r j * qone r = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, qmul, qidx, qcoef, qone]

def qFree (u v : R) : FreeAlg R where
  rank := 4
  rank_pos := by norm_num
  mul := qmul u v
  one := qone
  mul_assoc := q_assoc u v
  one_mul := q_one_mul u v
  mul_one := q_mul_one u v

theorem env_q (u v : R) (p s : Fin 4 × Fin 4) : envMatrix (qFree u v) p s = Eq4 u v p s := rfl

theorem cst (u v uI vI h : R) (hu : u * uI = 1) (hv : v * vI = 1) (hh : 2 * h = 1) :
    h * h * uI * uI * vI * vI * (4 * u ^ 2 * v ^ 2) = 1 := by
  linear_combination (h * 2 + 1) * (u * uI) ^ 2 * (v * vI) ^ 2 * hh +
    (u * uI + 1) * (v * vI) ^ 2 * hu + (v * vI + 1) * hv

def EMat (u v : R) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) R := fun p s => Eq4 u v p s

def NMat (u v uI vI h : R) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) R :=
  fun s q => h * h * uI * uI * vI * vI * Np u v s q

theorem EN' (u v uI vI h : R) (hu : u * uI = 1) (hv : v * vI = 1) (hh : 2 * h = 1)
    (p q : Fin 4 × Fin 4) :
    ∑ s, Eq4 u v p s * (h * h * uI * uI * vI * vI * Np u v s q) = if p = q then 1 else 0 := by
  have := EN u v p q
  simp only [mul_left_comm _ (h * h * uI * uI * vI * vI), ← Finset.mul_sum, this]
  split_ifs
  · exact cst u v uI vI h hu hv hh
  · ring

theorem EM_mul (u v uI vI h : R) (hu : u * uI = 1) (hv : v * vI = 1) (hh : 2 * h = 1) :
    EMat u v * NMat u v uI vI h = 1 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact EN' u v uI vI h hu hv hh p q

def quatAz (u v uI vI h : R) (hu : u * uI = 1) (hv : v * vI = 1) (hh : 2 * h = 1) : AzumayaAlg R where
  toFreeAlg := qFree u v
  envInv s q := h * h * uI * uI * vI * vI * Np u v s q
  env_mul_inv p q := EN' u v uI vI h hu hv hh p q
  inv_mul_env p q := by
    have h1 : NMat u v uI vI h * EMat u v = 1 := mul_eq_one_comm.mp (EM_mul u v uI vI h hu hv hh)
    have := congrFun (congrFun h1 p) q
    calc _ = (NMat u v uI vI h * EMat u v) p q := rfl
      _ = (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) R) p q := this
      _ = _ := Matrix.one_apply

theorem qmul_map {S : Type u} [CommRing S] (φ : R →+* S) (u v : R) (a b c : Fin 4) :
    φ (qmul u v a b c) = qmul (φ u) (φ v) a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [qmul, qidx, qcoef]

theorem qone_map {S : Type u} [CommRing S] (φ : R →+* S) (a : Fin 4) :
    φ (qone a) = qone a := by
  fin_cases a <;> simp [qone]

theorem sq_map {S : Type u} [CommRing S] (φ : R →+* S) (u v : R) (a : Fin 4) :
    φ (sq u v a) = sq (φ u) (φ v) a := by
  fin_cases a <;> simp [sq]

theorem Np_map {S : Type u} [CommRing S] (φ : R →+* S) (u v : R) (p q : Fin 4 × Fin 4) :
    φ (Np u v p q) = Np (φ u) (φ v) p q := by
  simp only [Np, map_sum, map_mul, qmul_map, sq_map]

theorem quatAz_base {S : Type u} [CommRing S] (φ : R →+* S) (u v uI vI h : R)
    (hu : u * uI = 1) (hv : v * vI = 1) (hh : 2 * h = 1) (hu' : φ u * φ uI = 1)
    (hv' : φ v * φ vI = 1) (hh' : 2 * φ h = 1) :
    (quatAz u v uI vI h hu hv hh).baseChange φ = quatAz (φ u) (φ v) (φ uI) (φ vI) (φ h) hu' hv' hh' := by
  simp only [AzumayaAlg.baseChange, quatAz, qFree]
  congr 1
  · congr 1
    all_goals first
      | (funext a b c; exact qmul_map φ u v a b c)
      | (funext a; exact qone_map φ a)
      | exact proof_irrel_heq _ _
  · funext p q
    simp only [map_mul, Np_map]
  all_goals exact proof_irrel_heq _ _

theorem quatAz_congr (u v uI vI h u' v' uI' vI' h' : R)
    (hu : u * uI = 1) (hv : v * vI = 1) (hh : 2 * h = 1)
    (hu' : u' * uI' = 1) (hv' : v' * vI' = 1) (hh' : 2 * h' = 1)
    (e1 : u = u') (e2 : v = v') (e3 : uI = uI') (e4 : vI = vI') (e5 : h = h') :
    quatAz u v uI vI h hu hv hh = quatAz u' v' uI' vI' h' hu' hv' hh' := by
  subst e1 e2 e3 e4 e5; rfl

def sgq : Fin 4 → R := ![1, -1, -1, -1]

theorem sgq_sq (a : Fin 4) : sgq (R := R) a * sgq a = 1 := by fin_cases a <;> simp [sgq]

theorem sgq_mul (u v : R) (a b l : Fin 4) :
    sgq l * qmul u v a b l = sgq a * sgq b * qmul u v b a l := by
  fin_cases a <;> fin_cases b <;> fin_cases l <;> simp [sgq, qmul, qidx, qcoef] <;> ring

theorem sgq_one (j : Fin 4) : sgq (R := R) j * qone j = qone j := by fin_cases j <;> simp [sgq, qone]

section opiso
variable (u v uI vI h : R) (hu : u * uI = 1) (hv : v * vI = 1) (hh : 2 * h = 1)

theorem m1_mul (x y z : Fin (matAlg R 1 Nat.one_pos).rank) : (matAlg R 1 Nat.one_pos).mul x y z = 1 :=
  if_pos ⟨Subsingleton.elim (α := Fin 1) _ _, Subsingleton.elim (α := Fin 1) _ _,
    Subsingleton.elim (α := Fin 1) _ _⟩

theorem m1_one (x : Fin (matAlg R 1 Nat.one_pos).rank) : (matAlg R 1 Nat.one_pos).one x = 1 :=
  if_pos (Subsingleton.elim (α := Fin 1) _ _)

def fs (i : Fin (4 * 1)) : Fin 4 := (finProdFinEquiv.symm i).1

theorem qt_mul (i j k : Fin (4 * 1)) :
    (tensorAlg (quatAz u v uI vI h hu hv hh).toFreeAlg (matAlg R 1 Nat.one_pos)).mul i j k =
      qmul u v (fs i) (fs j) (fs k) := by
  show qmul u v _ _ _ * (matAlg R 1 Nat.one_pos).mul _ _ _ = _
  rw [m1_mul, mul_one]
  rfl

theorem qto_mul (i j k : Fin (4 * 1)) :
    (tensorAlg (quatAz u v uI vI h hu hv hh).op.toFreeAlg (matAlg R 1 Nat.one_pos)).mul i j k =
      qmul u v (fs j) (fs i) (fs k) := by
  show qmul u v _ _ _ * (matAlg R 1 Nat.one_pos).mul _ _ _ = _
  rw [m1_mul, mul_one]
  rfl

theorem qt_one (i : Fin (4 * 1)) :
    (tensorAlg (quatAz u v uI vI h hu hv hh).toFreeAlg (matAlg R 1 Nat.one_pos)).one i = qone (fs i) := by
  show qone _ * (matAlg R 1 Nat.one_pos).one _ = _
  rw [m1_one, mul_one]
  rfl

theorem qto_one (i : Fin (4 * 1)) :
    (tensorAlg (quatAz u v uI vI h hu hv hh).op.toFreeAlg (matAlg R 1 Nat.one_pos)).one i = qone (fs i) := by
  show qone _ * (matAlg R 1 Nat.one_pos).one _ = _
  rw [m1_one, mul_one]
  rfl

def opIso : FreeAlgIso (tensorAlg (quatAz u v uI vI h hu hv hh).toFreeAlg (matAlg R 1 Nat.one_pos))
    (tensorAlg (quatAz u v uI vI h hu hv hh).op.toFreeAlg (matAlg R 1 Nat.one_pos)) where
  toMat l k := if (l : ℕ) = (k : ℕ) then sgq (fs k) else 0
  invMat k l := if (k : ℕ) = (l : ℕ) then sgq (fs k) else 0
  to_inv i j := by
    refine (Finset.sum_eq_single (⟨i, i.isLt⟩ : Fin (4 * 1)) (fun b _ hb => ?_)
      (fun h' => absurd (Finset.mem_univ _) h')).trans ?_
    · rw [if_neg (fun h' => hb (Fin.ext h'.symm)), zero_mul]
    · by_cases hij : (i : ℕ) = j
      · have : i = j := Fin.ext hij
        subst this
        simp only [if_true]
        exact sgq_sq _
      · simp [hij, (Fin.ext_iff).not.mpr hij]
  inv_to i j := by
    refine (Finset.sum_eq_single (⟨i, i.isLt⟩ : Fin (4 * 1)) (fun b _ hb => ?_)
      (fun h' => absurd (Finset.mem_univ _) h')).trans ?_
    · rw [if_neg (fun h' => hb (Fin.ext h'.symm)), zero_mul]
    · by_cases hij : (i : ℕ) = j
      · have : i = j := Fin.ext hij
        subst this
        simp only [if_true]
        exact sgq_sq _
      · simp [hij, (Fin.ext_iff).not.mpr hij]
  map_one j := by
    refine (Finset.sum_eq_single (⟨j, j.isLt⟩ : Fin (4 * 1)) (fun b _ hb => ?_)
      (fun h' => absurd (Finset.mem_univ _) h')).trans ?_
    · rw [if_neg (fun h' => hb (Fin.ext h'.symm)), zero_mul]
    · simp only [if_true]
      exact (congrArg (fun t => sgq (fs ⟨j, j.isLt⟩) * t) (qt_one u v uI vI h hu hv hh ⟨j, j.isLt⟩)).trans
        ((sgq_one _).trans (qto_one u v uI vI h hu hv hh j).symm)
  map_mul a b l := by
    refine (Finset.sum_eq_single (⟨l, l.isLt⟩ : Fin (4 * 1)) (fun c _ hc => ?_)
      (fun h' => absurd (Finset.mem_univ _) h')).trans ?_
    · rw [if_neg (fun h' => hc (Fin.ext h'.symm)), zero_mul]
    refine Eq.trans ?_ (Finset.sum_eq_single (⟨a, a.isLt⟩ : Fin (4 * 1)) (fun c _ hc => ?_)
      (fun h' => absurd (Finset.mem_univ _) h')).symm
    · refine Eq.trans ?_ (Finset.sum_eq_single (⟨b, b.isLt⟩ : Fin (4 * 1)) (fun c _ hc => ?_)
        (fun h' => absurd (Finset.mem_univ _) h')).symm
      · simp only [if_true]
        have e1 := qt_mul u v uI vI h hu hv hh a b ⟨l, l.isLt⟩
        have e2 := qto_mul u v uI vI h hu hv hh ⟨a, a.isLt⟩ ⟨b, b.isLt⟩ l
        exact (congrArg (fun t => sgq (fs ⟨l, l.isLt⟩) * t) e1).trans ((sgq_mul u v _ _ _).trans
          (congrArg (fun t => sgq (fs a) * sgq (fs b) * t) e2.symm))
      · rw [if_neg (fun h' => hc (Fin.ext h')), mul_zero, zero_mul]
    · refine Finset.sum_eq_zero fun d _ => ?_
      rw [if_neg (fun h' => hc (Fin.ext h')), zero_mul, zero_mul]

theorem q_eq_op : BrauerGroup.mk (quatAz u v uI vI h hu hv hh) =
    BrauerGroup.mk (quatAz u v uI vI h hu hv hh).op :=
  Quot.sound ⟨1, 1, Nat.one_pos, Nat.one_pos, ⟨opIso u v uI vI h hu hv hh⟩⟩

theorem q_tors : BrauerGroup.mul (BrauerGroup.mk (quatAz u v uI vI h hu hv hh))
    (BrauerGroup.mk (quatAz u v uI vI h hu hv hh)) = BrauerGroup.trivial R := by
  calc _ = BrauerGroup.mul (BrauerGroup.mk (quatAz u v uI vI h hu hv hh))
        (BrauerGroup.mk (quatAz u v uI vI h hu hv hh).op) := by rw [← q_eq_op]
    _ = _ := br_inv _

end opiso

end quat

section good
variable {R : Type u} [CommRing R]

def vmul (A : FreeAlg R) (x y : Fin A.rank → R) : Fin A.rank → R :=
  fun k => ∑ i, ∑ j, x i * y j * A.mul i j k

def Good (A : FreeAlg R) : Prop :=
  ∃ a : Fin A.rank → R, a ≠ 0 ∧ ∀ x, ∃ l : R, vmul A (vmul A a x) a = l • a

theorem swap4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → R) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc _ = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d := Finset.sum_congr rfl fun a _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun c _ => Finset.sum_comm

theorem vmul_zero_left (A : FreeAlg R) (y : Fin A.rank → R) : vmul A 0 y = 0 := by
  funext k; simp [vmul]

theorem vmul_zero_right (A : FreeAlg R) (x : Fin A.rank → R) : vmul A x 0 = 0 := by
  funext k; simp [vmul]

theorem vmul_smul_left (A : FreeAlg R) (c : R) (x y : Fin A.rank → R) :
    vmul A (c • x) y = c • vmul A x y := by
  funext k; simp only [vmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

section iso
variable {A B : FreeAlg R} (e : FreeAlgIso A B)

def Tv (x : Fin A.rank → R) : Fin B.rank → R := fun l => ∑ k, e.toMat l k * x k
def Ti (y : Fin B.rank → R) : Fin A.rank → R := fun k => ∑ l, e.invMat k l * y l

theorem T_Ti (y : Fin B.rank → R) : Tv e (Ti e y) = y := by
  funext l
  simp only [Tv, Ti, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ j, ∑ k, e.toMat l k * (e.invMat k j * y j) = (if l = j then 1 else 0) * y j := by
    intro j; rw [← e.to_inv l j, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem Ti_T (x : Fin A.rank → R) : Ti e (Tv e x) = x := by
  funext l
  simp only [Tv, Ti, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ j, ∑ k, e.invMat l k * (e.toMat k j * x j) = (if l = j then 1 else 0) * x j := by
    intro j; rw [← e.inv_to l j, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem T_smul (c : R) (x : Fin A.rank → R) : Tv e (c • x) = c • Tv e x := by
  funext l; simp only [Tv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem T_mul (x y : Fin A.rank → R) : Tv e (vmul A x y) = vmul B (Tv e x) (Tv e y) := by
  funext l
  simp only [Tv, vmul, Finset.mul_sum, Finset.sum_mul]
  have h1 : ∀ i j, ∑ k, e.toMat l k * (x i * y j * A.mul i j k) =
      x i * y j * ∑ p, ∑ q, e.toMat p i * e.toMat q j * B.mul p q l := by
    intro i j; rw [← e.map_mul i j l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Finset.sum_comm]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  simp only [h1, Finset.mul_sum]
  rw [swap4]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Ti_mul (x y : Fin B.rank → R) : Ti e (vmul B x y) = vmul A (Ti e x) (Ti e y) := by
  conv_lhs => rw [← T_Ti e x, ← T_Ti e y, ← T_mul]
  exact Ti_T e _

theorem good_iso (e : FreeAlgIso A B) : Good A ↔ Good B := by
  constructor
  · rintro ⟨a, ha, hx⟩
    refine ⟨Tv e a, fun h0 => ha ?_, fun y => ?_⟩
    · rw [← Ti_T e a, h0]; funext k; simp [Ti]
    · obtain ⟨l, hl⟩ := hx (Ti e y)
      refine ⟨l, ?_⟩
      rw [← T_Ti e y, ← T_mul, ← T_mul, hl, T_smul]
  · rintro ⟨a, ha, hx⟩
    refine ⟨Ti e a, fun h0 => ha ?_, fun y => ?_⟩
    · rw [← T_Ti e a, h0]; funext k; simp [Tv]
    · obtain ⟨l, hl⟩ := hx (Tv e y)
      refine ⟨l, ?_⟩
      rw [← Ti_T e y, ← Ti_mul, ← Ti_mul, hl]
      funext k; simp only [Ti, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring

end iso

section blk
variable (A : FreeAlg R) (d : ℕ) (hd : 0 < d)

def EE : Fin A.rank × (Fin d × Fin d) ≃ Fin (tensorAlg A (matAlg R d hd)).rank :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

theorem EE_apply (p : Fin A.rank × (Fin d × Fin d)) :
    EE A d hd p = finProdFinEquiv (p.1, finProdFinEquiv p.2) := rfl

theorem EE_mul (p q s : Fin A.rank × (Fin d × Fin d)) :
    (tensorAlg A (matAlg R d hd)).mul (EE A d hd p) (EE A d hd q) (EE A d hd s) =
      A.mul p.1 q.1 s.1 * (if p.2.2 = q.2.1 ∧ p.2.1 = s.2.1 ∧ q.2.2 = s.2.2 then 1 else 0) := by
  rw [EE_apply, EE_apply, EE_apply]
  simp only [tensorAlg, matAlg, Equiv.symm_apply_apply, mul_ite, mul_one, mul_zero]

def Zb (z : Fin (tensorAlg A (matAlg R d hd)).rank → R) (r c : Fin d) : Fin A.rank → R :=
  fun β => z (EE A d hd (β, r, c))

theorem blk (z x : Fin (tensorAlg A (matAlg R d hd)).rank → R) (r c : Fin d) :
    Zb A d hd (vmul _ z x) r c = ∑ m, vmul A (Zb A d hd z r m) (Zb A d hd x m c) := by
  funext α
  simp only [Zb, vmul, Finset.sum_apply]
  rw [← (EE A d hd).sum_comp]
  simp only [← (EE A d hd).sum_comp (fun j => _ * x j * _), EE_mul, Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Finset.sum_comm

theorem vmul_ite_left (P : Prop) [Decidable P] (a y : Fin A.rank → R) :
    vmul A (if P then a else 0) y = if P then vmul A a y else 0 := by
  split_ifs
  · rfl
  · funext k; simp [vmul]

theorem vmul_ite_right (P : Prop) [Decidable P] (a y : Fin A.rank → R) :
    vmul A y (if P then a else 0) = if P then vmul A y a else 0 := by
  split_ifs
  · rfl
  · funext k; simp [vmul]

theorem vmul_sum_left (f : Fin d → Fin A.rank → R) (y : Fin A.rank → R) :
    vmul A (∑ m : Fin d, f m : Fin A.rank → R) y = ∑ m : Fin d, vmul A (f m) y := by
  funext k; simp only [vmul, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun (m : Fin d) i => _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem Zb_ext (z w : Fin (tensorAlg A (matAlg R d hd)).rank → R)
    (h : ∀ r c, Zb A d hd z r c = Zb A d hd w r c) : z = w := by
  funext i
  obtain ⟨⟨β, r, c⟩, rfl⟩ := (EE A d hd).surjective i
  exact congrFun (h r c) β

theorem Zb_smul (l : R) (z : Fin (tensorAlg A (matAlg R d hd)).rank → R) (r c : Fin d) :
    Zb A d hd (l • z) r c = l • Zb A d hd z r c := rfl

theorem Zb_ind (o1 o2 : Fin d) (y : Fin A.rank → R) (m n : Fin d) :
    Zb A d hd (fun j => if ((EE A d hd).symm j).2.1 = o1 ∧ ((EE A d hd).symm j).2.2 = o2
      then y ((EE A d hd).symm j).1 else 0) m n = if m = o1 ∧ n = o2 then y else 0 := by
  funext β
  simp only [Zb, Equiv.symm_apply_apply]
  split_ifs <;> rfl

theorem good_tensor : Good A ↔ Good (tensorAlg A (matAlg R d hd)) := by
  constructor
  · rintro ⟨a, ha, hx⟩
    let o : Fin d := ⟨0, hd⟩
    let z : Fin (tensorAlg A (matAlg R d hd)).rank → R := fun j =>
      if ((EE A d hd).symm j).2.1 = o ∧ ((EE A d hd).symm j).2.2 = o then a ((EE A d hd).symm j).1 else 0
    have hz : ∀ m n, Zb A d hd z m n = if m = o ∧ n = o then a else 0 := Zb_ind A d hd o o a
    refine ⟨z, fun h0 => ha ?_, fun x => ?_⟩
    · have := hz o o
      rw [h0] at this
      simp only [and_self, if_true] at this
      rw [← this]; rfl
    · obtain ⟨l, hl⟩ := hx (Zb A d hd x o o)
      refine ⟨l, Zb_ext A d hd _ _ fun r c => ?_⟩
      rw [blk, Zb_smul, hz]
      simp only [blk, hz, vmul_sum_left, ite_and, vmul_ite_left, vmul_ite_right,
        vmul_zero_left, vmul_zero_right, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
        if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
      split_ifs <;> simp [hl]
  · rintro ⟨z, hz0, hx⟩
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
      by_contra h; push Not at h; exact hz0 (funext h)
    obtain ⟨⟨β0, r0, c0⟩, rfl⟩ := (EE A d hd).surjective i
    refine ⟨Zb A d hd z r0 c0, fun h0 => hi (congrFun h0 β0), fun y => ?_⟩
    obtain ⟨l, hl⟩ := hx (fun j => if ((EE A d hd).symm j).2.1 = c0 ∧ ((EE A d hd).symm j).2.2 = r0
      then y ((EE A d hd).symm j).1 else 0)
    refine ⟨l, ?_⟩
    have := congrArg (fun w => Zb A d hd w r0 c0) hl
    simp only [Zb_smul] at this
    rw [← this, blk]
    simp only [blk]
    simp only [Zb_ind]
    simp only [ vmul_sum_left, ite_and, vmul_ite_left, vmul_ite_right,
        vmul_zero_left, vmul_zero_right, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
        if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
end blk

end good

section aniso
variable {k : Type u} [Field k]

def Bd (f : AddMonoidAlgebra k (ℤ × ℤ)) (m : ℤ × ℤ) : Prop :=
  ∀ e ∈ f.coeff.support, toLex e ≤ toLex m

theorem lex_add_lt {a b c d : ℤ × ℤ} (h1 : toLex a ≤ toLex c) (h2 : toLex b ≤ toLex d)
    (h : a ≠ c ∨ b ≠ d) : toLex (a + b) < toLex (c + d) := by
  rcases h with h | h
  · have := lt_of_le_of_ne h1 (fun e => h (toLex.injective e))
    exact add_lt_add_of_lt_of_le this h2
  · have := lt_of_le_of_ne h2 (fun e => h (toLex.injective e))
    exact add_lt_add_of_le_of_lt h1 this

theorem coeff_top (f g : AddMonoidAlgebra k (ℤ × ℤ)) (mf mg : ℤ × ℤ) (hf : Bd f mf) (hg : Bd g mg) :
    (f * g).coeff (mf + mg) = f.coeff mf * g.coeff mg := by
  classical
  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
  by_cases hmf : mf ∈ f.coeff.support
  · rw [Finset.sum_eq_single mf]
    · rw [Finsupp.sum]
      by_cases hmg : mg ∈ g.coeff.support
      · rw [Finset.sum_eq_single mg, if_pos rfl]
        · intro b hb hne
          refine if_neg fun he => ?_
          have := lex_add_lt (le_refl (toLex mf)) (hg b hb) (Or.inr hne)
          rw [he] at this; exact lt_irrefl _ this
        · intro h; exact absurd hmg h
      · rw [Finsupp.notMem_support_iff.mp hmg, mul_zero]
        refine Finset.sum_eq_zero fun b hb => if_neg fun he => ?_
        have hne : b ≠ mg := fun e => hmg (e ▸ hb)
        have := lex_add_lt (le_refl (toLex mf)) (hg b hb) (Or.inr hne)
        rw [he] at this; exact lt_irrefl _ this
    · intro a ha hne
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun b hb => if_neg fun he => ?_
      have := lex_add_lt (hf a ha) (hg b hb) (Or.inl hne)
      rw [he] at this; exact lt_irrefl _ this
    · intro h; exact absurd hmf h
  · rw [Finsupp.notMem_support_iff.mp hmf, zero_mul]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun b hb => if_neg fun he => ?_
    have hne : a ≠ mf := fun e => hmf (e ▸ ha)
    have := lex_add_lt (hf a ha) (hg b hb) (Or.inl hne)
    rw [he] at this; exact lt_irrefl _ this

theorem bd_mul (f g : AddMonoidAlgebra k (ℤ × ℤ)) (mf mg : ℤ × ℤ) (hf : Bd f mf) (hg : Bd g mg) :
    Bd (f * g) (mf + mg) := by
  classical
  intro e he
  have := AddMonoidAlgebra.support_coeff_mul_subset f g he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp this
  exact add_le_add (hf a ha) (hg b hb)

theorem exists_top (f : AddMonoidAlgebra k (ℤ × ℤ)) (hf : f ≠ 0) :
    ∃ m, Bd f m ∧ f.coeff m ≠ 0 := by
  have hne : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]; intro h; exact hf (AddMonoidAlgebra.coeff_injective h)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image f.coeff.support toLex hne
  exact ⟨m, hmax, Finsupp.mem_support_iff.mp hm⟩

theorem bd_single (e : ℤ × ℤ) (c : k) : Bd (AddMonoidAlgebra.single e c) e := by
  classical
  intro x hx
  rw [AddMonoidAlgebra.coeff_single] at hx
  have := Finsupp.support_single_subset hx
  rw [Finset.mem_singleton.mp this]

def eps : Fin 4 → ℤ × ℤ := ![(0, 0), (1, 0), (0, 1), (1, 1)]
def sgn : Fin 4 → k := ![1, -1, -1, 1]

theorem gen_ne (T : Fin 4 → AddMonoidAlgebra k (ℤ × ℤ)) (M : Fin 4 → ℤ × ℤ) (S : Finset (Fin 4))
    (hS : S.Nonempty) (h1 : ∀ i ∈ S, Bd (T i) (M i) ∧ (T i).coeff (M i) ≠ 0)
    (h0 : ∀ i ∉ S, T i = 0) (hinj : ∀ i ∈ S, ∀ j ∈ S, M i = M j → i = j) : ∑ i, T i ≠ 0 := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image S (fun i => toLex (M i)) hS
  intro hsum
  have hc := congrArg (fun f : AddMonoidAlgebra k (ℤ × ℤ) => f.coeff (M i)) hsum
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.coe_zero, Pi.zero_apply] at hc
  rw [Finset.sum_eq_single i] at hc
  · exact (h1 i hi).2 hc
  · intro j _ hji
    by_cases hj : j ∈ S
    · by_contra hne
      have hle := (h1 j hj).1 (M i) (Finsupp.mem_support_iff.mpr hne)
      have := le_antisymm hle (hmax j hj)
      exact hji (hinj j hj i hi (toLex.injective this).symm)
    · rw [h0 j hj]; rfl
  · intro h; exact absurd (Finset.mem_univ i) h


theorem aniso (a : Fin 4 → AddMonoidAlgebra k (ℤ × ℤ))
    (h : ∑ i, AddMonoidAlgebra.single (eps i) (sgn i) * (a i * a i) = 0) : ∀ i, a i = 0 := by
  classical
  by_contra hne
  push Not at hne
  let m : Fin 4 → ℤ × ℤ := fun i => if hi : a i = 0 then 0 else Classical.choose (exists_top (a i) hi)
  have hm : ∀ i, a i ≠ 0 → Bd (a i) (m i) ∧ (a i).coeff (m i) ≠ 0 := by
    intro i hi
    simp only [m, dif_neg hi]
    exact Classical.choose_spec (exists_top (a i) hi)
  refine gen_ne _ (fun i => eps i + (m i + m i)) (Finset.univ.filter fun i => a i ≠ 0) ?_ ?_ ?_ ?_ h
  · obtain ⟨i, hi⟩ := hne; exact ⟨i, by simpa using hi⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨hb, hc⟩ := hm i hi
    refine ⟨bd_mul _ _ _ _ (bd_single _ _) (bd_mul _ _ _ _ hb hb), ?_⟩
    rw [coeff_top _ _ _ _ (bd_single _ _) (bd_mul _ _ _ _ hb hb), coeff_top _ _ _ _ hb hb,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    have hs : sgn (k := k) i ≠ 0 := by fin_cases i <;> simp [sgn]
    exact mul_ne_zero hs (mul_ne_zero hc hc)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    rw [hi, mul_zero, mul_zero]
  · intro i _ j _ hij
    have h1 := congrArg Prod.fst hij
    have h2 := congrArg Prod.snd hij
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    fin_cases i <;> fin_cases j <;> simp [eps] at h1 h2 ⊢ <;> omega

theorem aniso4 (a0 a1 a2 a3 : AddMonoidAlgebra k (ℤ × ℤ))
    (h : a0 * a0 - AddMonoidAlgebra.single (1, 0) 1 * (a1 * a1) - AddMonoidAlgebra.single (0, 1) 1 * (a2 * a2)
      + AddMonoidAlgebra.single (1, 0) 1 * AddMonoidAlgebra.single (0, 1) 1 * (a3 * a3) = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  have := aniso ![a0, a1, a2, a3] (by
    rw [Fin.sum_univ_four]
    show AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) (1 : k) * (a0 * a0)
      + AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) (-1 : k) * (a1 * a1)
      + AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) (-1 : k) * (a2 * a2)
      + AddMonoidAlgebra.single ((1 : ℤ), (1 : ℤ)) (1 : k) * (a3 * a3) = 0
    rw [← h, AddMonoidAlgebra.single_mul_single]
    have e0 : AddMonoidAlgebra.single ((0 : ℤ), (0 : ℤ)) (1 : k) = 1 := rfl
    have e1 : ∀ e : ℤ × ℤ, AddMonoidAlgebra.single e (-1 : k) = -AddMonoidAlgebra.single e 1 := by
      intro e; rw [AddMonoidAlgebra.single_neg]
    have e2 : ((1 : ℤ), (0 : ℤ)) + (0, 1) = (1, 1) := rfl
    rw [e1, e1, e0, e2, mul_one]
    ring)
  exact ⟨this 0, this 1, this 2, this 3⟩

end aniso

section ng
variable {k : Type u} [Field k]

noncomputable def qv (u v : AddMonoidAlgebra k (ℤ × ℤ)) (x y : Fin 4 → AddMonoidAlgebra k (ℤ × ℤ)) :
    Fin 4 → AddMonoidAlgebra k (ℤ × ℤ) :=
  fun c => ∑ i, ∑ j, x i * y j * qmul u v i j c

theorem not_good_core (a : Fin 4 → AddMonoidAlgebra k (ℤ × ℤ)) (ha : a ≠ 0)
    (hx : ∀ x, ∃ l : AddMonoidAlgebra k (ℤ × ℤ),
      qv (AddMonoidAlgebra.single (1, 0) 1) (AddMonoidAlgebra.single (0, 1) 1)
        (qv (AddMonoidAlgebra.single (1, 0) 1) (AddMonoidAlgebra.single (0, 1) 1) a x) a = l • a) :
    False := by
  set u : AddMonoidAlgebra k (ℤ × ℤ) := AddMonoidAlgebra.single (1, 0) 1 with hu
  set v : AddMonoidAlgebra k (ℤ × ℤ) := AddMonoidAlgebra.single (0, 1) 1 with hv
  have hone : qv u v a qone = a := by
    funext c; fin_cases c <;> simp [qv, Fin.sum_univ_four, qmul, qone, qidx, qcoef]
  obtain ⟨l, hl⟩ := hx qone
  rw [hone] at hl
  have E0 := congrFun hl 0
  have E1 := congrFun hl 1
  have E2 := congrFun hl 2
  have E3 := congrFun hl 3
  simp [qv, Fin.sum_univ_four, qmul, qidx, qcoef] at E0 E1 E2 E3
  by_cases h123 : a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0
  · obtain ⟨h1, h2, h3⟩ := h123
    have h0 : a 0 ≠ 0 := by
      intro h0; apply ha; funext c; fin_cases c <;> simp [h0, h1, h2, h3]
    obtain ⟨l', hl'⟩ := hx (fun j => if j = 1 then 1 else 0)
    have F1 := congrFun hl' 1
    simp [qv, Fin.sum_univ_four, qmul, qidx, qcoef, h1, h2, h3] at F1
    exact h0 (by simpa using F1)
  · have hl2 : l = 2 * a 0 := by
      by_cases h1 : a 1 = 0
      · by_cases h2 : a 2 = 0
        · have h3 : a 3 ≠ 0 := fun h3 => h123 ⟨h1, h2, h3⟩
          have : (2 * a 0 - l) * a 3 = 0 := by linear_combination E3
          exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h3)).symm
        · have : (2 * a 0 - l) * a 2 = 0 := by linear_combination E2
          exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h2)).symm
      · have : (2 * a 0 - l) * a 1 = 0 := by linear_combination E1
        exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h1)).symm
    subst hl2
    have := aniso4 (a 0) (a 1) (a 2) (a 3) (by linear_combination -E0)
    exact h123 ⟨this.2.1, this.2.2.1, this.2.2.2⟩
end ng

section cls
variable {R : Type u} [CommRing R]

theorem good_class (A B : AzumayaAlg R) (h : BrauerGroup.mk A = BrauerGroup.mk B) :
    Good A.toFreeAlg ↔ Good B.toFreeAlg := by
  have := Quot.eqvGen_exact h
  clear h
  induction this with
  | rel x y hxy =>
    obtain ⟨d1, d2, h1, h2, ⟨e⟩⟩ := hxy
    exact (good_tensor _ d1 h1).trans ((good_iso e).trans (good_tensor _ d2 h2).symm)
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem good_trivial [Nontrivial R] : Good (trivialAzumaya R).toFreeAlg := by
  refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨0, Nat.one_pos⟩),
    fun x => ⟨x ⟨0, Nat.one_pos⟩, ?_⟩⟩
  funext c
  simp only [vmul, trivialAzumaya, mul_one]
  change (∑ _i : Fin 1, ∑ _j : Fin 1, ∑ _i' : Fin 1, ∑ j' : Fin 1, 1 * x j') = x ⟨0, Nat.one_pos⟩ * 1
  simp only [Fin.sum_univ_one, one_mul, mul_one]
  exact Fintype.sum_unique (fun j : Fin 1 => x j)
end cls

section part3
variable {k : Type u} [Field k]

theorem inv_uniq {S : Type u} [CommRing S] (w a b : S) (ha : w * a = 1) (hb : w * b = 1) : a = b := by
  linear_combination b * ha - a * hb

theorem two_inv_map (h2 : (2 : k) ≠ 0) {S : Type u} [CommRing S] (φ : k →+* S) : 2 * φ 2⁻¹ = 1 := by
  rw [← map_ofNat φ 2, ← map_mul, mul_inv_cancel₀ h2, map_one]

noncomputable def qa (h2 : (2 : k) ≠ 0) (X : PairUnitObj k) : @BrauerGroup X.R X.commRing :=
  letI := X.commRing
  BrauerGroup.mk (quatAz X.u X.v X.uInv X.vInv (X.algebraMap 2⁻¹) X.u_mul_inv X.v_mul_inv
    (two_inv_map h2 X.algebraMap))

theorem qa_nat (h2 : (2 : k) ≠ 0) {X Y : PairUnitObj k} (f : PairUnitHom X Y) :
    qa h2 X = @BrauerGroup.pullback Y.R X.R Y.commRing X.commRing f.comap (qa h2 Y) := by
  letI := X.commRing
  letI := Y.commRing
  have hu' : f.comap Y.u * f.comap Y.uInv = 1 := by rw [← map_mul, Y.u_mul_inv, map_one]
  have hv' : f.comap Y.v * f.comap Y.vInv = 1 := by rw [← map_mul, Y.v_mul_inv, map_one]
  have hh' : 2 * f.comap (Y.algebraMap 2⁻¹) = 1 := by
    rw [← map_ofNat f.comap 2, ← map_mul, two_inv_map h2 Y.algebraMap, map_one]
  show BrauerGroup.mk _ = BrauerGroup.mk (AzumayaAlg.baseChange f.comap _)
  rw [quatAz_base f.comap Y.u Y.v Y.uInv Y.vInv (Y.algebraMap 2⁻¹) Y.u_mul_inv Y.v_mul_inv
    (two_inv_map h2 Y.algebraMap) hu' hv' hh']
  congr 1
  apply quatAz_congr
  · exact f.map_u.symm
  · exact f.map_v.symm
  · exact inv_uniq X.u _ _ X.u_mul_inv (by rw [← f.map_u]; exact hu')
  · exact inv_uniq X.v _ _ X.v_mul_inv (by rw [← f.map_v]; exact hv')
  · exact inv_uniq 2 _ _ (two_inv_map h2 X.algebraMap) hh'

noncomputable def qc (h2 : (2 : k) ≠ 0) : FunctorialBrauerClass (pairUnitSubcat k) where
  val X := qa h2 X
  natural f := qa_nat h2 f

theorem torus_ne (uI vI h : LaurentPoly2 k)
    (hu : AddMonoidAlgebra.single (1, 0) 1 * uI = 1) (hv : AddMonoidAlgebra.single (0, 1) 1 * vI = 1)
    (hh : 2 * h = 1) :
    BrauerGroup.mk (quatAz (AddMonoidAlgebra.single (1, 0) 1) (AddMonoidAlgebra.single (0, 1) 1)
      uI vI h hu hv hh) ≠ BrauerGroup.trivial (LaurentPoly2 k) := by
  intro heq
  obtain ⟨a, ha, hx⟩ := (good_class _ _ heq).mpr good_trivial
  exact not_good_core a ha hx
end part3

end OMA.X253B

theorem OMA.solution : type_of% @OMA.S_mo_250441.main := by
  intro k _
  refine ⟨fun R _ A B C => ⟨OMA.X253B.br_assoc A B C, OMA.X253B.br_comm A B, OMA.X253B.br_unit A,
    OMA.X253B.br_inv A⟩, fun C pt e toPt c => OMA.X253B.part2 k C pt e toPt c,
    fun h2 => ⟨OMA.X253B.qc h2, fun X => ?_, ?_⟩⟩
  · letI := X.commRing
    exact OMA.X253B.q_tors _ _ _ _ _ _ _ _
  · exact OMA.X253B.torus_ne _ _ _ _ _ _
