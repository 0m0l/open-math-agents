import OMAStatements.S_mo_508770
import Mathlib

open OMA.S_mo_508770
open scoped Matrix BigOperators

namespace OMA.P_mo_508770

instance (R : InvRing) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add (fun a => (R.add_comm _ _).trans (R.add_neg_cancel a))
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

instance (R : InvRing) : StarRing R.Carrier where
  star := R.star
  star_involutive := R.star_invol
  star_mul a b := (R.star_mul a b).trans (R.mul_comm _ _)
  star_add := R.star_add

variable (R : InvRing)

lemma msum (n : ℕ) (f : Fin n → R.Carrier) : matSum R n f = ∑ i, f i := by
  induction n with
  | zero => rw [matSum, Fin.sum_univ_zero]; rfl
  | succ n ih =>
    rw [matSum, Fin.sum_univ_castSucc, ih]
    rfl

@[simp] lemma mmul {p q r : ℕ} (A : Matrix (Fin p) (Fin q) R.Carrier) (B : Matrix (Fin q) (Fin r) R.Carrier) :
    matMul R A B = A * B := by
  funext i j
  exact msum R q _

@[simp] lemma mid (n : ℕ) : matId R n = (1 : Matrix (Fin n) (Fin n) R.Carrier) := by
  funext i j
  change (if i = j then R.one else R.zero) = (1 : Matrix (Fin n) (Fin n) R.Carrier) i j
  rw [Matrix.one_apply]
  rfl

@[simp] lemma mz {p q : ℕ} : matZero R p q = (0 : Matrix (Fin p) (Fin q) R.Carrier) := rfl
@[simp] lemma md {p q : ℕ} (A : Matrix (Fin p) (Fin q) R.Carrier) : matDag R A = (A : Matrix (Fin p) (Fin q) R.Carrier)ᴴ := rfl
@[simp] lemma ms {p q : ℕ} (A B : Matrix (Fin p) (Fin q) R.Carrier) : matSub R A B = A - B := rfl

lemma bl {p q : ℕ} (X : Matrix (Fin p) (Fin p) R.Carrier) (Y : Matrix (Fin p) (Fin q) R.Carrier) (W : Matrix (Fin q) (Fin p) R.Carrier) (Z : Matrix (Fin q) (Fin q) R.Carrier) :
    Matrix.submatrix (blockMat R X Y W Z)
      (finSumFinEquiv : Fin p ⊕ Fin q ≃ _) finSumFinEquiv = Matrix.fromBlocks X Y W Z := by
  ext (i|i) (j|j) <;> simp [Matrix.submatrix, blockMat, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd, i.isLt, j.isLt]

lemma blinj {p q : ℕ} {A B : Matrix (Fin (p+q)) (Fin (p+q)) R.Carrier}
    (h : A.submatrix (finSumFinEquiv : Fin p ⊕ Fin q ≃ _) finSumFinEquiv =
      B.submatrix (finSumFinEquiv : Fin p ⊕ Fin q ≃ _) finSumFinEquiv) : A = B :=
  (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm).injective h

lemma schurStab {p q : ℕ} (X : Matrix (Fin p) (Fin p) R.Carrier) (Y : Matrix (Fin p) (Fin q) R.Carrier) (Z Zi : Matrix (Fin q) (Fin q) R.Carrier)
    (hB : IsHermitian R (blockMat R X Y (matDag R Y) Z))
    (hS : IsHermitian R (schurComp R X Y Zi))
    (hL : matMul R Z Zi = matId R q) (hR : matMul R Zi Z = matId R q) :
    CongStabEquiv R ⟨p+q, ⟨blockMat R X Y (matDag R Y) Z, hB⟩⟩ ⟨p, ⟨schurComp R X Y Zi, hS⟩⟩ := by
  classical
  let M : Matrix (Fin (p+q)) (Fin (p+q)) R.Carrier := blockMat R X Y (matDag R Y) Z
  let S : Matrix (Fin p) (Fin p) R.Carrier := schurComp R X Y Zi
  let W : Matrix (Fin q) (Fin p) R.Carrier := Zi * Yᴴ
  let U : Matrix (Fin (p+q)) (Fin (p+q)) R.Carrier := blockMat R (matId R p) (matZero R p q) (-W) (matId R q)
  let V : Matrix (Fin (p+q)) (Fin (p+q)) R.Carrier := blockMat R (matId R p) (matZero R p q) W (matId R q)
  let e : Fin p ⊕ Fin q ≃ Fin (p+q) := finSumFinEquiv
  have hL' : Z * Zi = 1 := by erw [← mmul, ← mid]; exact hL
  have hR' : Zi * Z = 1 := by erw [← mmul, ← mid]; exact hR
  have hm : M.submatrix e e = Matrix.fromBlocks X Y Yᴴ Z := by
    dsimp [M, e]
    erw [bl]
  have hu0 : U.submatrix e e = Matrix.fromBlocks 1 0 (-W) 1 := by
    dsimp [U, e]
    erw [bl, mid, mid]
  have hv0 : V.submatrix e e = Matrix.fromBlocks 1 0 W 1 := by
    dsimp [V, e]
    erw [bl, mid, mid]
  have hmH : Mᴴ = M := hB
  have hz : Zᴴ = Z := by
    have h := congrArg (fun A : Matrix (Fin (p+q)) (Fin (p+q)) R.Carrier => A.submatrix e e) hmH
    rw [← Matrix.conjTranspose_submatrix, hm, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_inj] at h
    exact h.2.2.2
  have hzi : Ziᴴ = Zi := by
    have h := congrArg Matrix.conjTranspose hL'
    simp only [Matrix.conjTranspose_mul, hz, Matrix.conjTranspose_one] at h
    calc
      _ = Ziᴴ * (Z * Zi) := by rw [hL', Matrix.mul_one]
      _ = Zi := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  have hu : IsInv R U := by
    refine ⟨V, ?_, ?_⟩
    · erw [mmul, mid]
      apply blinj R (p:=p) (q:=q)
      change (U * V).submatrix e e = (1 : Matrix (Fin (p+q)) (Fin (p+q)) R.Carrier).submatrix e e
      rw [← Matrix.submatrix_mul_equiv U V e e e, hu0, hv0, Matrix.fromBlocks_multiply, Matrix.submatrix_one_equiv e]
      simp
    · erw [mmul, mid]
      apply blinj R (p:=p) (q:=q)
      change (V * U).submatrix e e = (1 : Matrix (Fin (p+q)) (Fin (p+q)) R.Carrier).submatrix e e
      rw [← Matrix.submatrix_mul_equiv V U e e e, hu0, hv0, Matrix.fromBlocks_multiply, Matrix.submatrix_one_equiv e]
      simp
  have hs : S = X - Y * Zi * Yᴴ := by
    dsimp [S,schurComp]
    erw [ms,mmul,mmul]
  have hdiag : Matrix.submatrix (diagBlock R S Z) e e = Matrix.fromBlocks S 0 0 Z := by
    dsimp [e,diagBlock]
    erw [bl]
  have hc' : Uᴴ * M * U = diagBlock R S Z := by
    apply blinj R (p:=p) (q:=q)
    change (Uᴴ * M * U).submatrix e e = Matrix.submatrix (diagBlock R S Z) e e
    rw [← Matrix.submatrix_mul_equiv (Uᴴ * M) U e e e, ← Matrix.submatrix_mul_equiv Uᴴ M e e e, ← Matrix.conjTranspose_submatrix, hu0, hm, hdiag,
      Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, hs]
    have hw1 : Wᴴ = Y * Zi := by simp [W,hzi]
    have hw2 : Wᴴ * Z = Y := by rw [hw1, Matrix.mul_assoc, hR', Matrix.mul_one]
    have hw3 : Z * W = Yᴴ := by change Z * (Zi * Yᴴ) = Yᴴ; rw [← Matrix.mul_assoc, hL', Matrix.one_mul]
    simp [← hw1, hw2, hw3, sub_eq_add_neg]
  have hc : matMul R (matMul R (matDag R U) M) U = diagBlock R S Z := by
    erw [mmul, mmul, md]
    exact hc'
  have hd : IsHermitian R (diagBlock R S Z) := by
    change (diagBlock R S Z : Matrix (Fin (p+q)) (Fin (p+q)) R.Carrier)ᴴ = diagBlock R S Z
    rw [← hc', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hmH, Matrix.mul_assoc]
  exact CongStabEquiv.trans (by
    have h := CongStabEquiv.cong M hB U hu (hc.symm ▸ hd)
    have he : (⟨p+q, ⟨matMul R (matMul R (matDag R U) M) U, hc.symm ▸ hd⟩⟩ : HermMat R) = ⟨p+q, ⟨diagBlock R S Z, hd⟩⟩ := Sigma.ext rfl (heq_of_eq (Subtype.ext hc))
    rw [he] at h
    exact h) (CongStabEquiv.stab S Z hS hz hd ⟨Zi, hL, hR⟩)

lemma stabSchur {p q : ℕ} {X : Matrix (Fin p) (Fin p) R.Carrier} {Z : Matrix (Fin q) (Fin q) R.Carrier}
    (hX : IsHermitian R X) (_hZ : IsHermitian R Z) (hD : IsHermitian R (diagBlock R X Z))
    (hI : IsInv R Z) : CongSchurEquiv R ⟨p+q, ⟨diagBlock R X Z, hD⟩⟩ ⟨p, ⟨X, hX⟩⟩ := by
  obtain ⟨Zi,hL,hR⟩ := hI
  have hY : matDag R (matZero R p q) = matZero R q p := by funext i j; exact R.star_zero
  have hS : schurComp R X (matZero R p q) Zi = X := by unfold schurComp; erw [mmul, mmul, ms, mz, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  have hB : blockMat R X (matZero R p q) (matDag R (matZero R p q)) Z = diagBlock R X Z := by rw [hY]; rfl
  have h := CongSchurEquiv.schur X (matZero R p q) Z Zi (hB.symm ▸ hD) (hS.symm ▸ hX) hL hR
  simpa only [hB,hS] using h

lemma rel (M N : HermMat R) : CongSchurEquiv R M N ↔ CongStabEquiv R M N := by
  constructor <;> intro h <;> induction h
  all_goals first | exact CongStabEquiv.refl _ | exact CongSchurEquiv.refl _ | exact CongStabEquiv.symm (by assumption) | exact CongSchurEquiv.symm (by assumption) | exact CongStabEquiv.trans (by assumption) (by assumption) | exact CongSchurEquiv.trans (by assumption) (by assumption) | exact CongStabEquiv.cong _ (by assumption) _ (by assumption) (by assumption) | exact CongSchurEquiv.cong _ (by assumption) _ (by assumption) (by assumption) | exact schurStab R _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption) | exact stabSchur R (by assumption) (by assumption) (by assumption) (by assumption)

lemma hermEq {m n : ℕ} (M : Matrix (Fin m) (Fin m) R.Carrier) (N : Matrix (Fin n) (Fin n) R.Carrier) (hM : IsHermitian R M)
    (hN : IsHermitian R N) (e : m = n) (h : HEq M N) :
    (⟨m, ⟨M, hM⟩⟩ : HermMat R) = ⟨n, ⟨N, hN⟩⟩ := by
  subst n
  cases h
  rfl

lemma collapse (n : ℕ) (Z : Matrix (Fin n) (Fin n) R.Carrier) (hZ : IsHermitian R Z) (hI : IsInv R Z) :
    CongSchurEquiv R ⟨n, ⟨Z,hZ⟩⟩ (zeroHerm R 0) := by
  have hd : IsHermitian R (diagBlock R (matZero R 0 0) Z) := by
    funext i j
    simpa [matDag, diagBlock, blockMat] using congrFun (congrFun hZ ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
  have hh := stabSchur R (zeroHerm R 0).2.2 hZ hd hI
  have he := hermEq R _ Z hd hZ (Nat.zero_add n) ((Fin.heq_fun₂_iff (Nat.zero_add n) (Nat.zero_add n)).mpr (by
    intro i j; simp [diagBlock, blockMat]))
  change CongSchurEquiv R ⟨0+n, ⟨diagBlock R (matZero R 0 0) Z, hd⟩⟩ (zeroHerm R 0) at hh
  rw [he] at hh
  exact hh

def rhom {R S : InvRing} (e : InvRingHom R S) : R.Carrier →+* S.Carrier where
  toFun := e.toFun
  map_zero' := e.map_zero
  map_one' := e.map_one
  map_add' := e.map_add
  map_mul' := e.map_mul

lemma mapMul {R S : InvRing} (e : InvRingHom R S) {p q r : ℕ} (A : Matrix (Fin p) (Fin q) R.Carrier) (B : Matrix (Fin q) (Fin r) R.Carrier) :
    mapMat e (matMul R A B) = matMul S (mapMat e A) (mapMat e B) := by
  erw [mmul, mmul]
  exact Matrix.map_mul (L := (A : Matrix (Fin p) (Fin q) R.Carrier)) (M := (B : Matrix (Fin q) (Fin r) R.Carrier)) (f := rhom e)

lemma mapId {R S : InvRing} (e : InvRingHom R S) (n : ℕ) : mapMat e (matId R n) = matId S n := by
  funext i j
  by_cases h : i = j <;> simp [mapMat, matId, h, e.map_zero, e.map_one]

lemma mapDag {R S : InvRing} (e : InvRingHom R S) {p q : ℕ} (A : Matrix (Fin p) (Fin q) R.Carrier) :
    mapMat e (matDag R A) = matDag S (mapMat e A) := by
  funext i j
  exact e.map_star _

lemma mapDiag {R S : InvRing} (e : InvRingHom R S) {p q : ℕ} (X : Matrix (Fin p) (Fin p) R.Carrier) (Z : Matrix (Fin q) (Fin q) R.Carrier) :
    mapMat e (diagBlock R X Z) = diagBlock S (mapMat e X) (mapMat e Z) := by
  funext i j
  by_cases hi : i.val < p <;> by_cases hj : j.val < p <;> simp [mapMat, diagBlock, blockMat, hi, hj, matZero, e.map_zero]

def Ker {α ι : Type} [CommRing α] [Fintype ι] (M : Matrix ι ι α) :=
  {v : ι → α // M *ᵥ v = 0}

lemma kerCong {α ι : Type} [CommRing α] [StarRing α] [Fintype ι] [DecidableEq ι]
    (M A B : Matrix ι ι α) (hL : A * B = 1) (hR : B * A = 1) :
    Nonempty (Ker M ≃ Ker (Aᴴ * M * A)) := by
  have hD : Bᴴ * Aᴴ = 1 := by simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose hL
  refine ⟨{ toFun := fun v => ⟨B *ᵥ v.1, ?_⟩, invFun := fun v => ⟨A *ᵥ v.1, ?_⟩,
            left_inv := ?_, right_inv := ?_ }⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Aᴴ * M), hL, Matrix.mul_one, ← Matrix.mulVec_mulVec, v.2, Matrix.mulVec_zero]
  · have h := congrArg (fun t => Bᴴ *ᵥ t) v.2
    simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hD, Matrix.mulVec_zero] using h
  · intro v; apply Subtype.ext; simp [Matrix.mulVec_mulVec, hL]
  · intro v; apply Subtype.ext; simp [Matrix.mulVec_mulVec, hR]

lemma kerReindex {α ι κ : Type} [CommRing α] [Fintype ι] [Fintype κ]
    (M : Matrix ι ι α) (e : κ ≃ ι) :
    Nonempty (Ker M ≃ Ker (M.submatrix e e)) := by
  refine ⟨(Equiv.arrowCongr e.symm (Equiv.refl α)).subtypeEquiv ?_⟩
  intro v
  change M *ᵥ v = 0 ↔ M.submatrix e e *ᵥ (v ∘ e) = 0
  rw [Matrix.submatrix_mulVec_equiv]
  have h : (v ∘ e) ∘ e.symm = v := by ext i; simp
  rw [h]
  exact ⟨fun h => by simp [h], fun h => funext fun i => by simpa using congrFun h (e.symm i)⟩

lemma kerBlock {α ι κ : Type} [CommRing α] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι ι α) (Z Zi : Matrix κ κ α) (hR : Zi * Z = 1) :
    Nonempty (Ker (Matrix.fromBlocks X 0 0 Z) ≃ Ker X) := by
  have h (v : ι ⊕ κ → α) : Matrix.fromBlocks X 0 0 Z *ᵥ v = 0 ↔
      X *ᵥ (v ∘ Sum.inl) = 0 ∧ v ∘ Sum.inr = 0 := by
    simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
    constructor
    · intro hh
      have hl : X *ᵥ (v ∘ Sum.inl) = 0 := funext fun i => congrFun hh (Sum.inl i)
      have hr : Z *ᵥ (v ∘ Sum.inr) = 0 := funext fun i => congrFun hh (Sum.inr i)
      exact ⟨hl, by simpa [Matrix.mulVec_mulVec, hR] using congrArg (fun t => Zi *ᵥ t) hr⟩
    · rintro ⟨hl, hr⟩; rw [hl,hr,Matrix.mulVec_zero]; funext i; cases i <;> rfl
  refine ⟨{ toFun := fun v => ⟨v.1 ∘ Sum.inl, ((h v.1).mp v.2).1⟩,
            invFun := fun v => ⟨Sum.elim v.1 0, (h _).mpr ⟨v.2,rfl⟩⟩,
            left_inv := ?_, right_inv := fun v => rfl }⟩
  intro v; apply Subtype.ext; funext i; cases i with
  | inl i => rfl
  | inr i => exact (congrFun (((h v.1).mp v.2).2) i).symm

lemma kerRel {R S : InvRing} (e : InvRingHom R S) (M N : HermMat R) (h : CongStabEquiv R M N) :
    Nonempty (Ker (mapMat e M.2.1 : Matrix (Fin M.1) (Fin M.1) S.Carrier) ≃
              Ker (mapMat e N.2.1 : Matrix (Fin N.1) (Fin N.1) S.Carrier)) := by
  induction h with
  | refl M => exact ⟨Equiv.refl _⟩
  | symm h ih => exact ih.map Equiv.symm
  | trans h₁ h₂ ih₁ ih₂ => exact ⟨ih₁.some.trans ih₂.some⟩
  | cong M hM A hA hC =>
    obtain ⟨B,hL,hR⟩ := hA
    change Nonempty (Ker (mapMat e M) ≃ Ker (mapMat e (matMul R (matMul R (matDag R A) M) A)))
    erw [mapMul, mapMul, mapDag, mmul, mmul, md]
    exact kerCong (mapMat e M) (mapMat e A) (mapMat e B)
      (by erw [← mmul,← mapMul,hL,mapId,mid]) (by erw [← mmul,← mapMul,hR,mapId,mid])
  | @stab p q X Z hX hZ hD hI =>
    obtain ⟨Zi,hL,hR⟩ := hI
    have h0 := kerReindex (mapMat e (diagBlock R X Z) : Matrix (Fin (p+q)) (Fin (p+q)) S.Carrier)
      (finSumFinEquiv : Fin p ⊕ Fin q ≃ _)
    erw [mapDiag, diagBlock, bl, mz, mz] at h0
    have h1 := kerBlock (mapMat e X) (mapMat e Z) (mapMat e Zi) (by erw [← mmul,← mapMul,hR,mapId,mid])
    change Nonempty (Ker (mapMat e (diagBlock R X Z)) ≃ Ker (mapMat e X))
    erw [mapDiag, diagBlock, mz, mz]
    exact ⟨h0.some.trans h1.some⟩

def f2ker (n : ℕ) (M : Matrix (Fin n) (Fin n) f2Ring.Carrier) :
    {v : Fin n → Bool // inKerF2 M v} ≃ Ker (M : Matrix (Fin n) (Fin n) f2Ring.Carrier) :=
  Equiv.subtypeEquivRight fun v => by
    unfold inKerF2
    simp only [msum]
    exact ⟨fun h => funext h, fun h => congrFun h⟩

lemma invKer {R : InvRing} (e : InvRingHom R f2Ring) (M N : HermMat R) (h : CongSchurEquiv R M N) :
    Nonempty (Equiv { v : Fin M.1 → Bool // inKerF2 (mapMat e M.2.1) v }
      { w : Fin N.1 → Bool // inKerF2 (mapMat e N.2.1) w }) :=
  ⟨(f2ker _ _).trans ((kerRel e M N ((rel R M N).mp h)).some.trans (f2ker _ _).symm)⟩

lemma zeroCard {R : InvRing} (e : InvRingHom R f2Ring) (p q : ℕ)
    (h : CongSchurEquiv R (zeroHerm R p) (zeroHerm R q)) : p = q := by
  have eqv (n : ℕ) : (Fin n → Bool) ≃ {v : Fin n → Bool // inKerF2 (mapMat e (zeroHerm R n).2.1) v} :=
    { toFun := fun v => ⟨v, by
        have hm : mapMat e (zeroHerm R n).2.1 = matZero f2Ring n n := by funext i j; exact e.map_zero
        rw [hm]
        have hz : ∀ k (f : Fin k → Bool), matSum f2Ring k (fun j => f2Ring.mul false (f j)) = false := by
          intro k
          induction k with
          | zero => intro f; rfl
          | succ k ih => intro f; rw [matSum, ih]; rfl
        exact fun i => hz n v⟩,
      invFun := Subtype.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hc := Fintype.card_congr ((eqv p).trans ((invKer e _ _ h).some.trans (eqv q).symm))
  apply (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective
  simpa [Fintype.card_fun] using hc

end OMA.P_mo_508770

open OMA.P_mo_508770

theorem OMA.solution : type_of% @OMA.S_mo_508770.main := by
  refine ⟨rel, collapse, @invKer, ?_, ?_⟩
  · intro R e p q; exact zeroCard e p q
  · exact zeroCard (⟨id, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ : InvRingHom f2Ring f2Ring)

