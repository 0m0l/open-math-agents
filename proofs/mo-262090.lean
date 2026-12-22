import OMAStatements.S_mo_262090

open OMA.S_mo_262090

namespace OMA.P_mo_262090

/-! ## Section 1: Basic Ring, Algebra, `finSum`, and `TensorElem` Lemmas -/

private theorem q_add_zero (K : CommQRing) (a : K.carrier) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

private theorem q_zero_mul (K : CommQRing) (a : K.carrier) : K.mul K.zero a = K.zero := by
  have h1 : K.add (K.mul K.zero a) (K.mul K.zero a) = K.mul K.zero a := by
    rw [K.mul_comm K.zero a, ← K.left_distrib, K.zero_add]
  have h2 := congrArg (fun t => K.add t (K.neg (K.mul K.zero a))) h1
  rw [K.add_assoc, K.add_neg, q_add_zero] at h2
  exact h2

private theorem q_mul_zero (K : CommQRing) (a : K.carrier) : K.mul a K.zero = K.zero := by
  rw [K.mul_comm]; exact q_zero_mul K a

private theorem q_invFact_zero (K : CommQRing) : K.invFact 0 = K.one := by
  have h : K.mul (K.add K.zero K.one) (K.invFact 0) = K.one := K.mul_invPos 1 Nat.zero_lt_one
  rw [K.zero_add, K.one_mul] at h
  exact h

private theorem alg_add_zero {K : CommQRing} (A : CommKAlg K) (a : A.carrier) :
    A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem alg_zero_mul {K : CommQRing} (A : CommKAlg K) (a : A.carrier) :
    A.mul A.zero a = A.zero := by
  calc A.mul A.zero a = A.mul (A.smul K.zero A.one) a := by rw [A.smul_zero]
    _ = A.smul K.zero (A.mul A.one a) := A.smul_mul_left K.zero A.one a
    _ = A.zero := A.smul_zero (A.mul A.one a)

private theorem alg_mul_zero {K : CommQRing} (A : CommKAlg K) (a : A.carrier) :
    A.mul a A.zero = A.zero := by
  rw [A.mul_comm]; exact alg_zero_mul A a

private theorem alg_smul_zero_right {K : CommQRing} (A : CommKAlg K) (r : K.carrier) :
    A.smul r A.zero = A.zero := by
  rw [← A.smul_zero A.one, ← A.smul_mul_assoc, q_mul_zero, A.smul_zero]

private theorem finSum_congr {α : Type 0} (z : α) (add : α → α → α) :
    ∀ {n : Nat} {f g : Fin n → α}, (∀ i, f i = g i) →
      finSum z add f = finSum z add g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    dsimp only [finSum]
    rw [finSum_congr z add (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
        h ⟨n, Nat.lt_succ_self n⟩]

private theorem finSum_zero {α : Type 0} (z : α) (add : α → α → α) (hzz : add z z = z) :
    ∀ {n : Nat} (f : Fin n → α), (∀ i, f i = z) → finSum z add f = z
  | 0, _, _ => rfl
  | n + 1, f, h => by
    dsimp only [finSum]
    rw [finSum_zero z add hzz (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩),
        h ⟨n, Nat.lt_succ_self n⟩, hzz]

private theorem finSum_map {α β : Type 0}
    (z₁ : α) (add₁ : α → α → α) (z₂ : β) (add₂ : β → β → β)
    (φ : α → β) (h0 : φ z₁ = z₂) (hadd : ∀ x y, φ (add₁ x y) = add₂ (φ x) (φ y)) :
    ∀ {n : Nat} (f : Fin n → α),
      φ (finSum z₁ add₁ f) = finSum z₂ add₂ (fun i => φ (f i))
  | 0, _ => h0
  | n + 1, f => by
    dsimp only [finSum]
    rw [hadd, finSum_map z₁ add₁ z₂ add₂ φ h0 hadd (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

private theorem finSum_eval {K : CommQRing} {A : CommKAlg K} {W : WeilAlg K} :
    ∀ {n : Nat} (F : Fin n → TensorElem A W) (l : Fin (W.dim + 1)),
      finSum tensorZero tensorAdd F l = finSum A.zero A.add (fun i => F i l)
  | 0, _, _ => rfl
  | n + 1, F, l => by
    dsimp only [finSum, tensorAdd]
    rw [finSum_eval (fun i => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) l]

private theorem finSum_add {α : Type 0} (z : α) (add : α → α → α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hz : ∀ a, add z a = a) :
    ∀ {n : Nat} (f g : Fin n → α),
      finSum z add (fun i => add (f i) (g i)) = add (finSum z add f) (finSum z add g)
  | 0, _, _ => (hz z).symm
  | n + 1, f, g => by
    dsimp only [finSum]
    rw [finSum_add z add hassoc hcomm hz
          (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    have h4 : ∀ a b c d : α, add (add a b) (add c d) = add (add a c) (add b d) := fun a b c d => by
      rw [hassoc, ← hassoc b c d, hcomm b c, hassoc c b d, ← hassoc]
    exact h4 _ _ _ _

private theorem finSum_swap {α : Type 0} (z : α) (add : α → α → α)
    (hassoc : ∀ a b c, add (add a b) c = add a (add b c))
    (hcomm : ∀ a b, add a b = add b a)
    (hz : ∀ a, add z a = a) :
    ∀ {n m : Nat} (f : Fin n → Fin m → α),
      finSum z add (fun i => finSum z add (fun j => f i j)) =
      finSum z add (fun j => finSum z add (fun i => f i j))
  | 0, _, _ => (finSum_zero z add (hz z) _ (fun _ => rfl)).symm
  | n + 1, _, f => by
    dsimp only [finSum]
    rw [finSum_swap z add hassoc hcomm hz (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j)]
    rw [← finSum_add z add hassoc hcomm hz]

private theorem finSum_delta_alg {K : CommQRing} (A : CommKAlg K) :
    ∀ {n : Nat} (t : Fin n) (g : Fin n → A.carrier),
      finSum A.zero A.add (fun i => if t.val = i.val then g i else A.zero) = g t
  | 0, t, _ => Fin.elim0 t
  | n + 1, t, g => by
    dsimp only [finSum]
    by_cases htn : t.val = n
    · have hlow :
          finSum A.zero A.add
            (fun i : Fin n => if t.val = i.val then g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else A.zero) =
          A.zero := by
        apply finSum_zero A.zero A.add (A.zero_add A.zero)
        intro i
        have hne : t.val ≠ i.val := by have := i.isLt; omega
        rw [if_neg hne]
      rw [hlow, A.zero_add, if_pos htn]
      exact congrArg g (Fin.ext htn.symm)
    · have htlt : t.val < n := by have := t.isLt; omega
      rw [if_neg htn, alg_add_zero]
      exact finSum_delta_alg A ⟨t.val, htlt⟩ (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem finSum_delta_qring (K : CommQRing) :
    ∀ {n : Nat} (t : Fin n) (g : Fin n → K.carrier),
      finSum K.zero K.add (fun i => if t.val = i.val then g i else K.zero) = g t
  | 0, t, _ => Fin.elim0 t
  | n + 1, t, g => by
    dsimp only [finSum]
    by_cases htn : t.val = n
    · have hlow :
          finSum K.zero K.add
            (fun i : Fin n => if t.val = i.val then g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ else K.zero) =
          K.zero := by
        apply finSum_zero K.zero K.add (K.zero_add K.zero)
        intro i
        have hne : t.val ≠ i.val := by have := i.isLt; omega
        rw [if_neg hne]
      rw [hlow, K.zero_add, if_pos htn]
      exact congrArg g (Fin.ext htn.symm)
    · have htlt : t.val < n := by have := t.isLt; omega
      rw [if_neg htn, q_add_zero]
      exact finSum_delta_qring K ⟨t.val, htlt⟩ (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem tensorMul_comm {K : CommQRing} {A : CommKAlg K} {W : WeilAlg K}
    (u v : TensorElem A W) : tensorMul u v = tensorMul v u := by
  funext l
  dsimp only [tensorMul]
  rw [finSum_swap A.zero A.add A.add_assoc A.add_comm A.zero_add]
  apply finSum_congr
  intro i
  apply finSum_congr
  intro j
  rw [W.comm j i l, A.mul_comm]

private theorem tensorMul_zero_left {K : CommQRing} {A : CommKAlg K} {W : WeilAlg K}
    (u : TensorElem A W) : tensorMul tensorZero u = tensorZero := by
  funext l
  dsimp only [tensorMul, tensorZero]
  apply finSum_zero A.zero A.add (A.zero_add A.zero)
  intro i
  apply finSum_zero A.zero A.add (A.zero_add A.zero)
  intro j
  rw [alg_zero_mul, alg_smul_zero_right]

private theorem tensorPow_zero_succ {K : CommQRing} {A : CommKAlg K} {W : WeilAlg K}
    (k : Nat) : tensorPow (tensorZero (A := A) (W := W)) (k + 1) = tensorZero := by
  dsimp only [tensorPow]
  exact tensorMul_zero_left _

private theorem tensorMul_ofBase_one_left {K : CommQRing} {A : CommKAlg K} {W : WeilAlg K}
    (u : TensorElem A W) : tensorMul (tensorOfBase A.one) u = u := by
  funext l
  dsimp only [tensorMul, tensorOfBase]
  have houter :
      (fun i : Fin (W.dim + 1) =>
        finSum A.zero A.add fun j =>
          A.smul (W.mulCoeff i j l) (A.mul (if i.val = 0 then A.one else A.zero) (u j))) =
      (fun i : Fin (W.dim + 1) =>
        if (⟨0, Nat.zero_lt_succ W.dim⟩ : Fin (W.dim + 1)).val = i.val then
          finSum A.zero A.add (fun j => A.smul (W.mulCoeff i j l) (u j))
        else A.zero) := by
    funext i
    by_cases hi : i.val = 0
    · have hi' : (0 : Nat) = i.val := hi.symm
      rw [if_pos hi']
      apply finSum_congr
      intro j
      rw [if_pos hi, A.one_mul]
    · have hi' : ¬ ((0 : Nat) = i.val) := fun h => hi h.symm
      rw [if_neg hi']
      apply finSum_zero A.zero A.add (A.zero_add A.zero)
      intro j
      rw [if_neg hi, alg_zero_mul, alg_smul_zero_right]
  rw [houter, finSum_delta_alg]
  have hinner :
      (fun j : Fin (W.dim + 1) => A.smul (W.mulCoeff ⟨0, Nat.zero_lt_succ W.dim⟩ j l) (u j)) =
      (fun j : Fin (W.dim + 1) => if l.val = j.val then u j else A.zero) := by
    funext j
    rw [W.unit_left]
    by_cases hjl : j.val = l.val
    · rw [if_pos hjl, if_pos hjl.symm, A.smul_one]
    · have hlj : ¬ (l.val = j.val) := fun h => hjl h.symm
      rw [if_neg hjl, if_neg hlj, A.smul_zero]
  rw [hinner]
  exact finSum_delta_alg A l u

private theorem tensorMul_ofBase_one_right {K : CommQRing} {A : CommKAlg K} {W : WeilAlg K}
    (u : TensorElem A W) : tensorMul u (tensorOfBase A.one) = u := by
  rw [tensorMul_comm, tensorMul_ofBase_one_left]

private theorem tensorAdd_zero_left {K : CommQRing} {A : CommKAlg K} {W : WeilAlg K}
    (u : TensorElem A W) : tensorAdd tensorZero u = u := by
  funext l
  exact A.zero_add (u l)

private theorem tensorSmulK_one {K : CommQRing} {A : CommKAlg K} {W : WeilAlg K}
    (u : TensorElem A W) : tensorSmulK K.one u = u := by
  funext l
  exact A.smul_one (u l)

private theorem tensorSmulK_zero_right {K : CommQRing} {A : CommKAlg K} {W : WeilAlg K}
    (r : K.carrier) : tensorSmulK r (tensorZero (A := A) (W := W)) = tensorZero := by
  funext l
  exact alg_smul_zero_right A r

private theorem mapBaseTensor_tensorOfBase {K : CommQRing} {A B : CommKAlg K} {W : WeilAlg K}
    (φ : A.carrier → B.carrier) (h0 : φ A.zero = B.zero) (a : A.carrier) :
    mapBaseTensor (W := W) φ (tensorOfBase a) = tensorOfBase (φ a) := by
  funext l
  dsimp only [mapBaseTensor, tensorOfBase]
  by_cases hl : l.val = 0
  · rw [if_pos hl, if_pos hl]
  · rw [if_neg hl, if_neg hl, h0]

private theorem mapBaseTensor_pullback_tensorMul {K : CommQRing} (S : SmoothIntSystem K)
    {N₁ N₂ : S.Man} (g : S.Hom N₂ N₁) {W : WeilAlg K}
    (u v : TensorElem (S.CInf N₁) W) :
    mapBaseTensor (S.pullback g) (tensorMul u v) =
      tensorMul (mapBaseTensor (S.pullback g) u) (mapBaseTensor (S.pullback g) v) := by
  funext l
  dsimp only [mapBaseTensor, tensorMul]
  rw [finSum_map _ _ _ _ (S.pullback g) (S.pullback_zero g) (S.pullback_add g)]
  apply finSum_congr
  intro i
  rw [finSum_map _ _ _ _ (S.pullback g) (S.pullback_zero g) (S.pullback_add g)]
  apply finSum_congr
  intro j
  rw [S.pullback_smul, S.pullback_mul]

private theorem mapBaseTensor_pullback_tensorPow {K : CommQRing} (S : SmoothIntSystem K)
    {N₁ N₂ : S.Man} (g : S.Hom N₂ N₁) {W : WeilAlg K}
    (u : TensorElem (S.CInf N₁) W) :
    ∀ k : Nat,
      mapBaseTensor (S.pullback g) (tensorPow u k) =
        tensorPow (mapBaseTensor (S.pullback g) u) k
  | 0 => by
    dsimp only [tensorPow]
    rw [mapBaseTensor_tensorOfBase (S.pullback g) (S.pullback_zero g), S.pullback_one]
  | k + 1 => by
    dsimp only [tensorPow]
    rw [mapBaseTensor_pullback_tensorMul, mapBaseTensor_pullback_tensorPow S g u k]

/-- Key projection formula: $I_M((\pi_1^* a) \cdot F) = a \cdot I_M(F)$ in $C^\infty(N) \otimes W$. -/
private theorem mapBaseTensor_intM_tensorMul_left {K : CommQRing} (S : SmoothIntSystem K)
    (N : S.Man) {W : WeilAlg K}
    (a : TensorElem (S.CInf N) W)
    (F : TensorElem (S.CInf (S.prodM N)) W) :
    mapBaseTensor (S.intM N)
      (tensorMul (mapBaseTensor (S.pullback (S.projN N)) a) F) =
    tensorMul a (mapBaseTensor (S.intM N) F) := by
  funext l
  dsimp only [mapBaseTensor, tensorMul]
  rw [finSum_map _ _ _ _ (S.intM N) (S.intM_zero N) (S.intM_add N)]
  apply finSum_congr
  intro i
  rw [finSum_map _ _ _ _ (S.intM N) (S.intM_zero N) (S.intM_add N)]
  apply finSum_congr
  intro j
  rw [S.intM_smul, S.intM_mul_base]

private theorem mapBaseTensor_intM_tensorMul_right {K : CommQRing} (S : SmoothIntSystem K)
    (N : S.Man) {W : WeilAlg K}
    (F : TensorElem (S.CInf (S.prodM N)) W)
    (a : TensorElem (S.CInf N) W) :
    mapBaseTensor (S.intM N)
      (tensorMul F (mapBaseTensor (S.pullback (S.projN N)) a)) =
    tensorMul (mapBaseTensor (S.intM N) F) a := by
  rw [tensorMul_comm, mapBaseTensor_intM_tensorMul_left, tensorMul_comm]

/-! ## Section 2: Part (1) — Construction of $\overline{\varphi}$, Naturality, Linearity & Sheaf Descent -/

private theorem horiz_iter_leibniz {K : CommQRing} {S : SmoothIntSystem K} {N : S.Man}
    (V : HorizDeriv S N) :
    ∀ (k : Nat) (f : (S.CInf (S.prodM N)).carrier),
      V.base.iter k (S.intM N f) = S.intM N (V.liftM.iter k f)
  | 0, _ => rfl
  | k + 1, f => by
    dsimp only [KDeriv.iter]
    rw [horiz_iter_leibniz V k f, V.leibniz]

private theorem mapBaseTensor_intM_taylor {K : CommQRing} {S : SmoothIntSystem K}
    {X₂ X₁ : CahiersObj S} (ψ : CahiersMor S X₂ X₁)
    (f : (S.CInf (S.prodM X₁.base)).carrier) :
    taylorExpand (S.pullback ψ.baseMap) ψ.vecField.base ψ.shift (S.intM X₁.base f) =
      mapBaseTensor (S.intM X₂.base)
        (taylorExpand (S.pullback (S.mapProdM ψ.baseMap)) ψ.vecField.liftM
          (mapBaseTensor (S.pullback (S.projN X₂.base)) ψ.shift) f) := by
  funext l
  dsimp only [mapBaseTensor, taylorExpand]
  rw [finSum_eval, finSum_eval,
      finSum_map _ _ _ _ (S.intM X₂.base) (S.intM_zero X₂.base) (S.intM_add X₂.base)]
  apply finSum_congr
  intro k
  dsimp only [tensorSmulK]
  rw [S.intM_smul]
  apply congrArg ((S.CInf X₂.base).smul (K.invFact k.val))
  have hpow :
      tensorPow (mapBaseTensor (S.pullback (S.projN X₂.base)) ψ.shift) k.val =
        mapBaseTensor (S.pullback (S.projN X₂.base)) (tensorPow ψ.shift k.val) :=
    (mapBaseTensor_pullback_tensorPow S (S.projN X₂.base) ψ.shift k.val).symm
  rw [hpow]
  have hmul := congrFun
    (mapBaseTensor_intM_tensorMul_right S X₂.base
      (tensorOfBase (S.pullback (S.mapProdM ψ.baseMap) (ψ.vecField.liftM.iter k.val f)))
      (tensorPow ψ.shift k.val)) l
  dsimp only [mapBaseTensor] at hmul
  rw [hmul]
  have hbase :
      mapBaseTensor (W := X₂.weil) (S.intM X₂.base)
        (tensorOfBase (S.pullback (S.mapProdM ψ.baseMap) (ψ.vecField.liftM.iter k.val f))) =
      tensorOfBase (S.pullback ψ.baseMap (ψ.vecField.base.iter k.val (S.intM X₁.base f))) := by
    rw [mapBaseTensor_tensorOfBase (S.intM X₂.base) (S.intM_zero X₂.base),
        horiz_iter_leibniz ψ.vecField k.val f, S.intM_pullback]
  rw [hbase]

/-- The smooth integration morphism $\overline{\varphi} : R^M \to R$ in the Cahiers topos,
    given at each stage $X = (N, W)$ by $\overline{\varphi}_X = I_M \otimes \mathrm{id}_W$. -/
private def phiBar {K : CommQRing} (S : SmoothIntSystem K) : SmoothToposHom S where
  comp X F := mapBaseTensor (S.intM X.base) F
  natural {X₂ X₁} ψ F := by
    funext l
    dsimp only [actR, actRM, mapBaseTensor]
    rw [finSum_eval, finSum_eval,
        finSum_map _ _ _ _ (S.intM X₂.base) (S.intM_zero X₂.base) (S.intM_add X₂.base)]
    apply finSum_congr
    intro i
    have hmat :
        (fun j => (S.CInf (S.prodM X₂.base)).smul (ψ.weilMap.mat i j) (S.CInf (S.prodM X₂.base)).one) =
        mapBaseTensor (W := X₂.weil) (S.pullback (S.projN X₂.base))
          (fun j => (S.CInf X₂.base).smul (ψ.weilMap.mat i j) (S.CInf X₂.base).one) := by
      funext j
      dsimp only [mapBaseTensor]
      rw [S.pullback_smul, S.pullback_one]
    rw [hmat]
    have hmul := congrFun
      (mapBaseTensor_intM_tensorMul_right S X₂.base
        (taylorExpand (S.pullback (S.mapProdM ψ.baseMap)) ψ.vecField.liftM
          (mapBaseTensor (S.pullback (S.projN X₂.base)) ψ.shift) (F i))
        (fun j => (S.CInf X₂.base).smul (ψ.weilMap.mat i j) (S.CInf X₂.base).one)) l
    dsimp only [mapBaseTensor] at hmul
    rw [hmul, ← mapBaseTensor_intM_taylor ψ (F i)]

private theorem phiBar_isInternalRLinear {K : CommQRing} (S : SmoothIntSystem K) :
    IsInternalRLinear (phiBar S) := by
  constructor
  · intro X F₁ F₂
    funext l
    exact S.intM_add X.base (F₁ l) (F₂ l)
  · intro X a F
    exact mapBaseTensor_intM_tensorMul_left S X.base a F

private theorem part1_existence :
    ∀ (K : CommQRing) (S : SmoothIntSystem K),
      ∃ φBar : SmoothToposHom S,
        IsInternalRLinear φBar ∧
        (∀ F : TensorElem (S.CInf (S.prodM S.pt)) (trivialWeil K),
          φBar.comp ⟨S.pt, trivialWeil K⟩ F ⟨0, Nat.zero_lt_one⟩ =
            S.intM S.pt (F ⟨0, Nat.zero_lt_one⟩)) ∧
        (∀ (N : S.Man) (W : WeilAlg K) (U : OpenCover S N)
          (F : TensorElem (S.CInf (S.prodM N)) W)
          (g : TensorElem (S.CInf N) W),
          (∀ i : U.Idx,
            mapBaseTensor (S.pullback (U.incl i)) g =
              φBar.comp ⟨U.patch i, W⟩
                (mapBaseTensor (S.pullback (S.mapProdM (U.incl i))) F)) →
          g = φBar.comp ⟨N, W⟩ F) := by
  intro K S
  refine ⟨phiBar S, phiBar_isInternalRLinear S, fun _ => rfl, ?_⟩
  intro N W U F g hglue
  funext l
  apply U.jointly_monic
  intro i
  have hi := congrFun (hglue i) l
  dsimp only [mapBaseTensor, phiBar] at hi ⊢
  rw [hi, S.intM_pullback]

/-! ## Section 3: Parts (2a) & (2b) — Uniqueness on Manifold Stages and All Weil Stages -/

private def zeroDeriv {K : CommQRing} (A : CommKAlg K) : KDeriv A where
  deriv := fun _ => A.zero
  deriv_zero := rfl
  deriv_add := fun _ _ => (A.zero_add A.zero).symm
  deriv_smul := fun r _ => (alg_smul_zero_right A r).symm
  deriv_mul := fun a b => by
    rw [alg_zero_mul, alg_mul_zero, A.zero_add]

private def zeroHorizDeriv {K : CommQRing} (S : SmoothIntSystem K) (N : S.Man) :
    HorizDeriv S N where
  base := zeroDeriv (S.CInf N)
  liftM := zeroDeriv (S.CInf (S.prodM N))
  leibniz := fun _ => (S.intM_zero N).symm

private def unitWeilHom {K : CommQRing} (W : WeilAlg K) : WeilHom (trivialWeil K) W where
  mat := fun _ j => if j.val = 0 then K.one else K.zero
  map_one := fun _ => rfl
  map_mul := fun i₁ i₂ l => by
    have hL :
        finSum K.zero K.add
          (fun r : Fin ((trivialWeil K).dim + 1) =>
            K.mul ((trivialWeil K).mulCoeff i₁ i₂ r) (if l.val = 0 then K.one else K.zero)) =
        (if l.val = 0 then K.one else K.zero) := by
      dsimp only [trivialWeil, finSum]
      rw [K.zero_add, K.one_mul]
    rw [hL]
    have houter :
        (fun p : Fin (W.dim + 1) =>
          finSum K.zero K.add fun q =>
            K.mul (K.mul (if p.val = 0 then K.one else K.zero)
                         (if q.val = 0 then K.one else K.zero))
                  (W.mulCoeff p q l)) =
        (fun p : Fin (W.dim + 1) =>
          if (⟨0, Nat.zero_lt_succ W.dim⟩ : Fin (W.dim + 1)).val = p.val then
            finSum K.zero K.add (fun q =>
              if (⟨0, Nat.zero_lt_succ W.dim⟩ : Fin (W.dim + 1)).val = q.val then
                W.mulCoeff p q l
              else K.zero)
          else K.zero) := by
      funext p
      by_cases hp : p.val = 0
      · rw [if_pos hp.symm]
        apply finSum_congr
        intro q
        by_cases hq : q.val = 0
        · rw [if_pos hp, if_pos hq, if_pos hq.symm, K.one_mul, K.one_mul]
        · have hq' : ¬ ((0 : Nat) = q.val) := fun h => hq h.symm
          rw [if_pos hp, if_neg hq, if_neg hq', q_mul_zero, q_zero_mul]
      · have hp' : ¬ ((0 : Nat) = p.val) := fun h => hp h.symm
        rw [if_neg hp']
        apply finSum_zero K.zero K.add (K.zero_add K.zero)
        intro q
        rw [if_neg hp, q_zero_mul, q_zero_mul]
    rw [houter, finSum_delta_qring, finSum_delta_qring, W.unit_left]
    by_cases hl : l.val = 0
    · rw [if_pos hl, if_pos hl.symm]
    · have hl' : ¬ ((0 : Nat) = l.val) := fun h => hl h.symm
      rw [if_neg hl, if_neg hl']

private def pureTrivMor {K : CommQRing} (S : SmoothIntSystem K)
    {N₁ N₂ : S.Man} (g : S.Hom N₂ N₁) (W : WeilAlg K) :
    CahiersMor S ⟨N₂, W⟩ ⟨N₁, trivialWeil K⟩ where
  baseMap := g
  vecField := zeroHorizDeriv S N₁
  shift := tensorZero
  shift_nilp := rfl
  weilMap := unitWeilHom W

private theorem taylorExpand_zero_shift {K : CommQRing} {A B : CommKAlg K} {W : WeilAlg K}
    (hstar : A.carrier → B.carrier) (V : KDeriv A) (a : A.carrier) :
    taylorExpand (W := W) hstar V tensorZero a = tensorOfBase (hstar a) := by
  funext l
  dsimp only [taylorExpand]
  rw [finSum_eval]
  have hterm :
      (fun k : Fin (W.nilpOrder + 1) =>
        tensorSmulK (K.invFact k.val)
          (tensorMul (tensorOfBase (hstar (V.iter k.val a)))
            (tensorPow (tensorZero (A := B) (W := W)) k.val)) l) =
      (fun k : Fin (W.nilpOrder + 1) =>
        if (⟨0, Nat.zero_lt_succ W.nilpOrder⟩ : Fin (W.nilpOrder + 1)).val = k.val then
          tensorOfBase (W := W) (hstar a) l
        else B.zero) := by
    funext k
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 =>
      dsimp only [KDeriv.iter, tensorPow]
      rw [if_pos rfl, q_invFact_zero, tensorMul_ofBase_one_right, tensorSmulK_one]
    | k' + 1 =>
      have hne : ¬ ((0 : Nat) = k' + 1) := Nat.succ_ne_zero k' |>.symm
      rw [if_neg hne, tensorPow_zero_succ, tensorMul_comm, tensorMul_zero_left,
          tensorSmulK_zero_right]
      rfl
  rw [hterm, finSum_delta_alg]

private theorem actR_pureTrivMor {K : CommQRing} (S : SmoothIntSystem K)
    {N₁ N₂ : S.Man} (g : S.Hom N₂ N₁) (W : WeilAlg K)
    (u : TensorElem (S.CInf N₁) (trivialWeil K)) :
    actR (pureTrivMor S g W) u =
      tensorOfBase (S.pullback g (u ⟨0, Nat.zero_lt_one⟩)) := by
  dsimp only [actR, pureTrivMor, trivialWeil, finSum]
  rw [tensorAdd_zero_left, taylorExpand_zero_shift]
  have hunit :
      (fun l => (S.CInf N₂).smul ((unitWeilHom W).mat ⟨0, Nat.zero_lt_one⟩ l) (S.CInf N₂).one) =
      tensorOfBase (S.CInf N₂).one := by
    funext l
    dsimp only [unitWeilHom, tensorOfBase]
    by_cases hl : l.val = 0
    · rw [if_pos hl, if_pos hl, (S.CInf N₂).smul_one]
    · rw [if_neg hl, if_neg hl, (S.CInf N₂).smul_zero]
  exact (congrArg (tensorMul _) hunit).trans (tensorMul_ofBase_one_right _)

private theorem actRM_pureTrivMor {K : CommQRing} (S : SmoothIntSystem K)
    {N₁ N₂ : S.Man} (g : S.Hom N₂ N₁) (W : WeilAlg K)
    (F : TensorElem (S.CInf (S.prodM N₁)) (trivialWeil K)) :
    actRM (pureTrivMor S g W) F =
      tensorOfBase (S.pullback (S.mapProdM g) (F ⟨0, Nat.zero_lt_one⟩)) := by
  dsimp only [actRM, pureTrivMor, trivialWeil, finSum]
  have hshift :
      mapBaseTensor (W := W) (S.pullback (S.projN N₂)) tensorZero = tensorZero := by
    funext l
    exact S.pullback_zero (S.projN N₂)
  rw [tensorAdd_zero_left, hshift, taylorExpand_zero_shift]
  have hunit :
      (fun l => (S.CInf (S.prodM N₂)).smul ((unitWeilHom W).mat ⟨0, Nat.zero_lt_one⟩ l)
        (S.CInf (S.prodM N₂)).one) =
      tensorOfBase (S.CInf (S.prodM N₂)).one := by
    funext l
    dsimp only [unitWeilHom, tensorOfBase]
    by_cases hl : l.val = 0
    · rw [if_pos hl, if_pos hl, (S.CInf (S.prodM N₂)).smul_one]
    · rw [if_neg hl, if_neg hl, (S.CInf (S.prodM N₂)).smul_zero]
  exact (congrArg (tensorMul _) hunit).trans (tensorMul_ofBase_one_right _)

private theorem part2a_uniqueness_manifold :
    ∀ (K : CommQRing) (S : SmoothIntSystem K) (ψ₁ ψ₂ : SmoothToposHom S),
      (∀ F : TensorElem (S.CInf (S.prodM S.pt)) (trivialWeil K),
        ψ₁.comp ⟨S.pt, trivialWeil K⟩ F = ψ₂.comp ⟨S.pt, trivialWeil K⟩ F) →
      ∀ (N : S.Man) (F : TensorElem (S.CInf (S.prodM N)) (trivialWeil K)),
        ψ₁.comp ⟨N, trivialWeil K⟩ F = ψ₂.comp ⟨N, trivialWeil K⟩ F := by
  intro K S ψ₁ ψ₂ hpt N F
  funext l
  have hl : l = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp l.isLt))
  rw [hl]
  apply S.pt_ext
  intro x
  have h1 := congrFun (ψ₁.natural (pureTrivMor S (S.ptMap x) (trivialWeil K)) F) ⟨0, Nat.zero_lt_one⟩
  have h2 := congrFun (ψ₂.natural (pureTrivMor S (S.ptMap x) (trivialWeil K)) F) ⟨0, Nat.zero_lt_one⟩
  rw [actR_pureTrivMor] at h1 h2
  dsimp only [tensorOfBase] at h1 h2
  rw [if_pos rfl] at h1 h2
  rw [h1, h2, hpt]

private def tensorBasis {K : CommQRing} {A : CommKAlg K} {W : WeilAlg K}
    (i : Fin (W.dim + 1)) : TensorElem A W :=
  fun l => if i.val = l.val then A.one else A.zero

private theorem tensorMul_basis_ofBase {K : CommQRing} {A : CommKAlg K} {W : WeilAlg K}
    (i : Fin (W.dim + 1)) (a : A.carrier) :
    tensorMul (tensorBasis (A := A) (W := W) i) (tensorOfBase a) =
      fun l => if i.val = l.val then a else A.zero := by
  funext l
  dsimp only [tensorMul, tensorBasis, tensorOfBase]
  have houter :
      (fun p : Fin (W.dim + 1) =>
        finSum A.zero A.add fun q =>
          A.smul (W.mulCoeff p q l)
            (A.mul (if i.val = p.val then A.one else A.zero) (if q.val = 0 then a else A.zero))) =
      (fun p : Fin (W.dim + 1) =>
        if i.val = p.val then
          finSum A.zero A.add fun q =>
            if (⟨0, Nat.zero_lt_succ W.dim⟩ : Fin (W.dim + 1)).val = q.val then
              A.smul (W.mulCoeff p q l) a
            else A.zero
        else A.zero) := by
    funext p
    by_cases hp : i.val = p.val
    · rw [if_pos hp, if_pos hp]
      apply finSum_congr
      intro q
      by_cases hq : q.val = 0
      · rw [if_pos hq, if_pos hq.symm, A.one_mul]
      · have hq' : ¬ ((0 : Nat) = q.val) := fun h => hq h.symm
        rw [if_neg hq, if_neg hq', alg_mul_zero, alg_smul_zero_right]
    · rw [if_neg hp, if_neg hp]
      apply finSum_zero A.zero A.add (A.zero_add A.zero)
      intro q
      rw [alg_zero_mul, alg_smul_zero_right]
  rw [houter, finSum_delta_alg, finSum_delta_alg, W.comm, W.unit_left]
  by_cases hil : i.val = l.val
  · rw [if_pos hil, if_pos hil, A.smul_one]
  · rw [if_neg hil, if_neg hil, A.smul_zero]

private theorem tensorElem_basis_decomp {K : CommQRing} (S : SmoothIntSystem K)
    (N : S.Man) (W : WeilAlg K) (F : TensorElem (S.CInf (S.prodM N)) W) :
    F = finSum tensorZero tensorAdd (fun i : Fin (W.dim + 1) =>
      tensorMul (mapBaseTensor (S.pullback (S.projN N)) (tensorBasis i)) (tensorOfBase (F i))) := by
  funext l
  rw [finSum_eval]
  have hterm :
      (fun i : Fin (W.dim + 1) =>
        tensorMul (mapBaseTensor (S.pullback (S.projN N)) (tensorBasis i)) (tensorOfBase (F i)) l) =
      (fun i : Fin (W.dim + 1) => if l.val = i.val then F i else (S.CInf (S.prodM N)).zero) := by
    funext i
    have hpb :
        mapBaseTensor (S.pullback (S.projN N)) (tensorBasis (A := S.CInf N) (W := W) i) =
        tensorBasis (A := S.CInf (S.prodM N)) (W := W) i := by
      funext j
      dsimp only [mapBaseTensor, tensorBasis]
      by_cases hij : i.val = j.val
      · rw [if_pos hij, if_pos hij, S.pullback_one]
      · rw [if_neg hij, if_neg hij, S.pullback_zero]
    rw [hpb, tensorMul_basis_ofBase]
    dsimp only
    by_cases hli : l.val = i.val
    · rw [if_pos hli.symm, if_pos hli]
    · have hil : ¬ (i.val = l.val) := fun h => hli h.symm
      rw [if_neg hil, if_neg hli]
  rw [hterm]
  exact (finSum_delta_alg (S.CInf (S.prodM N)) l F).symm

private theorem internalRLinear_map_zero {K : CommQRing} {S : SmoothIntSystem K}
    {Φ : SmoothToposHom S} (hlin : IsInternalRLinear Φ) (X : CahiersObj S) :
    Φ.comp X tensorZero = tensorZero := by
  have hmul := hlin.2 X tensorZero tensorZero
  have hpb : mapBaseTensor (S.pullback (S.projN X.base)) (tensorZero (W := X.weil)) = tensorZero := by
    funext l
    exact S.pullback_zero (S.projN X.base)
  rw [hpb, tensorMul_zero_left, tensorMul_zero_left] at hmul
  exact hmul

private theorem internalRLinear_map_finSum {K : CommQRing} {S : SmoothIntSystem K}
    {Φ : SmoothToposHom S} (hlin : IsInternalRLinear Φ) (X : CahiersObj S) :
    ∀ {n : Nat} (G : Fin n → TensorElem (S.CInf (S.prodM X.base)) X.weil),
      Φ.comp X (finSum tensorZero tensorAdd G) =
        finSum tensorZero tensorAdd (fun i => Φ.comp X (G i))
  | 0, _ => internalRLinear_map_zero hlin X
  | n + 1, G => by
    dsimp only [finSum]
    rw [hlin.1 X, internalRLinear_map_finSum hlin X (fun i => G ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]

private theorem part2b_uniqueness_all_weil :
    ∀ (K : CommQRing) (S : SmoothIntSystem K) (ψ₁ ψ₂ : SmoothToposHom S),
      IsInternalRLinear ψ₁ → IsInternalRLinear ψ₂ →
      (∀ F : TensorElem (S.CInf (S.prodM S.pt)) (trivialWeil K),
        ψ₁.comp ⟨S.pt, trivialWeil K⟩ F = ψ₂.comp ⟨S.pt, trivialWeil K⟩ F) →
      ∀ (X : CahiersObj S) (F : TensorElem (S.CInf (S.prodM X.base)) X.weil),
        ψ₁.comp X F = ψ₂.comp X F := by
  intro K S ψ₁ ψ₂ hlin₁ hlin₂ hpt X F
  rcases X with ⟨N, W⟩
  dsimp only at F
  have hdecomp := tensorElem_basis_decomp S N W F
  rw [hdecomp]
  rw [internalRLinear_map_finSum hlin₁ ⟨N, W⟩, internalRLinear_map_finSum hlin₂ ⟨N, W⟩]
  apply finSum_congr
  intro i
  rw [hlin₁.2 ⟨N, W⟩, hlin₂.2 ⟨N, W⟩]
  apply congrArg (tensorMul (tensorBasis i))
  let Fi : TensorElem (S.CInf (S.prodM N)) (trivialWeil K) := fun _ => F i
  have hact :
      tensorOfBase (W := W) (F i) = actRM (pureTrivMor S (S.id N) W) Fi := by
    have h := actRM_pureTrivMor S (S.id N) W Fi
    rw [S.mapProdM_id, S.pullback_id] at h
    exact h.symm
  rw [hact]
  exact (ψ₁.natural (pureTrivMor S (S.id N) W) Fi).symm.trans
    ((congrArg (actR (pureTrivMor S (S.id N) W))
      (part2a_uniqueness_manifold K S ψ₁ ψ₂ hpt N Fi)).trans
      (ψ₂.natural (pureTrivMor S (S.id N) W) Fi))

/-! ## Section 4: Part (3) — Concrete Non-Vacuous Instantiation Over $\mathbb{Q}$ -/

private structure RatRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

private def ratEquiv (a b : RatRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

private def MyRat : Type 0 := Quot ratEquiv

private def ratMk (n : Int) (d : Nat) (hd : 0 < d) : MyRat :=
  Quot.mk ratEquiv ⟨n, d, hd⟩

private def ratZero : MyRat := ratMk 0 1 Nat.zero_lt_one
private def ratOne : MyRat := ratMk 1 1 Nat.zero_lt_one

private def ratAddRaw (a b : RatRaw) : RatRaw :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def ratNegRaw (a : RatRaw) : RatRaw :=
  ⟨-a.num, a.den, a.den_pos⟩

private def ratMulRaw (a b : RatRaw) : RatRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private theorem ratAdd_resp_left (a₁ a₂ b : RatRaw) (h : ratEquiv a₁ a₂) :
    ratEquiv (ratAddRaw a₁ b) (ratAddRaw a₂ b) := by
  dsimp only [ratEquiv, ratAddRaw] at h ⊢
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 : a₁.num * ↑b.den * (↑a₂.den * ↑b.den) = a₂.num * ↑b.den * (↑a₁.den * ↑b.den) := by
    calc a₁.num * ↑b.den * (↑a₂.den * ↑b.den)
        = (a₁.num * ↑a₂.den) * (↑b.den * ↑b.den) := by
          rw [Int.mul_assoc, Int.mul_left_comm (↑b.den) (↑a₂.den), ← Int.mul_assoc]
      _ = (a₂.num * ↑a₁.den) * (↑b.den * ↑b.den) := by rw [h]
      _ = a₂.num * ↑b.den * (↑a₁.den * ↑b.den) := by
          rw [Int.mul_assoc, Int.mul_left_comm (↑a₁.den) (↑b.den), ← Int.mul_assoc]
  have h2 : b.num * ↑a₁.den * (↑a₂.den * ↑b.den) = b.num * ↑a₂.den * (↑a₁.den * ↑b.den) := by
    rw [Int.mul_assoc, Int.mul_left_comm (↑a₁.den) (↑a₂.den), ← Int.mul_assoc]
  rw [h1, h2]

private theorem ratAdd_resp_right (a b₁ b₂ : RatRaw) (h : ratEquiv b₁ b₂) :
    ratEquiv (ratAddRaw a b₁) (ratAddRaw a b₂) := by
  dsimp only [ratEquiv, ratAddRaw] at h ⊢
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 : a.num * ↑b₁.den * (↑a.den * ↑b₂.den) = a.num * ↑b₂.den * (↑a.den * ↑b₁.den) := by
    calc a.num * ↑b₁.den * (↑a.den * ↑b₂.den)
        = a.num * (↑a.den * (↑b₁.den * ↑b₂.den)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (↑b₁.den) (↑a.den)]
      _ = a.num * (↑a.den * (↑b₂.den * ↑b₁.den)) := by rw [Int.mul_comm (↑b₁.den) (↑b₂.den)]
      _ = a.num * ↑b₂.den * (↑a.den * ↑b₁.den) := by
          rw [Int.mul_left_comm (↑a.den) (↑b₂.den), ← Int.mul_assoc]
  have h2 : b₁.num * ↑a.den * (↑a.den * ↑b₂.den) = b₂.num * ↑a.den * (↑a.den * ↑b₁.den) := by
    calc b₁.num * ↑a.den * (↑a.den * ↑b₂.den)
        = (b₁.num * ↑b₂.den) * (↑a.den * ↑a.den) := by
          rw [Int.mul_assoc, Int.mul_comm (↑a.den) (↑b₂.den), Int.mul_left_comm (↑a.den) (↑b₂.den),
              ← Int.mul_assoc]
      _ = (b₂.num * ↑b₁.den) * (↑a.den * ↑a.den) := by rw [h]
      _ = b₂.num * ↑a.den * (↑a.den * ↑b₁.den) := by
          rw [Int.mul_assoc, Int.mul_left_comm (↑b₁.den) (↑a.den), Int.mul_comm (↑b₁.den) (↑a.den),
              ← Int.mul_assoc]
  rw [h1, h2]

private def ratAdd (x y : MyRat) : MyRat :=
  Quot.liftOn x
    (fun a => Quot.liftOn y
      (fun b => Quot.mk ratEquiv (ratAddRaw a b))
      (fun b₁ b₂ hb => Quot.sound (ratAdd_resp_right a b₁ b₂ hb)))
    (fun a₁ a₂ ha => by
      induction y using Quot.ind with
      | _ b => exact Quot.sound (ratAdd_resp_left a₁ a₂ b ha))

private def ratNeg (x : MyRat) : MyRat :=
  Quot.liftOn x
    (fun a => Quot.mk ratEquiv (ratNegRaw a))
    (fun a₁ a₂ ha => Quot.sound (by
      dsimp only [ratEquiv, ratNegRaw] at ha ⊢
      rw [Int.neg_mul, Int.neg_mul, ha]))

private theorem ratMul_resp_left (a₁ a₂ b : RatRaw) (h : ratEquiv a₁ a₂) :
    ratEquiv (ratMulRaw a₁ b) (ratMulRaw a₂ b) := by
  dsimp only [ratEquiv, ratMulRaw] at h ⊢
  rw [Int.natCast_mul, Int.natCast_mul]
  calc a₁.num * b.num * (↑a₂.den * ↑b.den)
      = (a₁.num * ↑a₂.den) * (b.num * ↑b.den) := by
        rw [Int.mul_assoc, Int.mul_left_comm b.num (↑a₂.den), ← Int.mul_assoc]
    _ = (a₂.num * ↑a₁.den) * (b.num * ↑b.den) := by rw [h]
    _ = a₂.num * b.num * (↑a₁.den * ↑b.den) := by
        rw [Int.mul_assoc, Int.mul_left_comm (↑a₁.den) b.num, ← Int.mul_assoc]

private theorem ratMul_resp_right (a b₁ b₂ : RatRaw) (h : ratEquiv b₁ b₂) :
    ratEquiv (ratMulRaw a b₁) (ratMulRaw a b₂) := by
  dsimp only [ratEquiv, ratMulRaw] at h ⊢
  rw [Int.natCast_mul, Int.natCast_mul]
  calc a.num * b₁.num * (↑a.den * ↑b₂.den)
      = (a.num * ↑a.den) * (b₁.num * ↑b₂.den) := by
        rw [Int.mul_assoc, Int.mul_left_comm b₁.num (↑a.den), ← Int.mul_assoc]
    _ = (a.num * ↑a.den) * (b₂.num * ↑b₁.den) := by rw [h]
    _ = a.num * b₂.num * (↑a.den * ↑b₁.den) := by
        rw [Int.mul_assoc, Int.mul_left_comm (↑a.den) b₂.num, ← Int.mul_assoc]

private def ratMul (x y : MyRat) : MyRat :=
  Quot.liftOn x
    (fun a => Quot.liftOn y
      (fun b => Quot.mk ratEquiv (ratMulRaw a b))
      (fun b₁ b₂ hb => Quot.sound (ratMul_resp_right a b₁ b₂ hb)))
    (fun a₁ a₂ ha => by
      induction y using Quot.ind with
      | _ b => exact Quot.sound (ratMul_resp_left a₁ a₂ b ha))

private theorem rat_natRec_eq (n : Nat) :
    Nat.rec ratZero (fun _ acc => ratAdd acc ratOne) n = ratMk (n : Int) 1 Nat.zero_lt_one := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only
    rw [ih]
    apply Quot.sound
    dsimp only [ratEquiv, ratAddRaw]
    omega

private def myRatQRing : CommQRing where
  carrier := MyRat
  zero := ratZero
  one := ratOne
  add := ratAdd
  neg := ratNeg
  mul := ratMul
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    apply Quot.sound
    dsimp only [ratEquiv, ratAddRaw]
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
        Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul,
        Int.add_mul, Int.add_mul, Int.add_assoc]
    have h1 : a.num * ↑b.den * ↑c.den * (↑a.den * (↑b.den * ↑c.den)) =
              a.num * (↑b.den * ↑c.den) * (↑a.den * ↑b.den * ↑c.den) := by
      rw [Int.mul_assoc a.num (↑b.den) (↑c.den), Int.mul_assoc (↑a.den) (↑b.den) (↑c.den)]
    have h2 : b.num * ↑a.den * ↑c.den * (↑a.den * (↑b.den * ↑c.den)) =
              b.num * ↑c.den * ↑a.den * (↑a.den * ↑b.den * ↑c.den) := by
      rw [Int.mul_assoc (↑a.den) (↑b.den) (↑c.den), Int.mul_assoc b.num (↑a.den) (↑c.den),
          Int.mul_comm (↑a.den) (↑c.den), ← Int.mul_assoc b.num (↑c.den) (↑a.den)]
    have h3 : c.num * (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den)) =
              c.num * ↑b.den * ↑a.den * (↑a.den * ↑b.den * ↑c.den) := by
      rw [Int.mul_assoc (↑a.den) (↑b.den) (↑c.den), Int.mul_comm (↑a.den) (↑b.den),
          ← Int.mul_assoc c.num (↑b.den) (↑a.den)]
    rw [h1, h2, h3]
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    apply Quot.sound
    dsimp only [ratEquiv, ratAddRaw]
    rw [Int.add_comm (a.num * ↑b.den), Nat.mul_comm a.den b.den]
  zero_add := fun x => by
    induction x using Quot.ind with | _ a =>
    apply Quot.sound
    dsimp only [ratEquiv, ratAddRaw]
    rw [Int.zero_mul, Int.zero_add, Nat.one_mul, Int.natCast_one, Int.mul_one]
  add_neg := fun x => by
    induction x using Quot.ind with | _ a =>
    apply Quot.sound
    dsimp only [ratEquiv, ratAddRaw, ratNegRaw]
    rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    apply Quot.sound
    dsimp only [ratEquiv, ratMulRaw]
    rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]
  mul_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    apply Quot.sound
    dsimp only [ratEquiv, ratMulRaw]
    rw [Int.mul_comm a.num b.num, Nat.mul_comm a.den b.den]
  one_mul := fun x => by
    induction x using Quot.ind with | _ a =>
    apply Quot.sound
    dsimp only [ratEquiv, ratMulRaw]
    rw [Int.one_mul, Nat.one_mul]
  left_distrib := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    apply Quot.sound
    dsimp only [ratEquiv, ratAddRaw, ratMulRaw]
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
        Int.mul_add, Int.add_mul, Int.add_mul]
    have h1 : a.num * (b.num * ↑c.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den)) =
              a.num * b.num * (↑a.den * ↑c.den) * (↑a.den * (↑b.den * ↑c.den)) := by
      calc a.num * (b.num * ↑c.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den))
          = (a.num * b.num) * (↑c.den * ((↑a.den * ↑b.den) * (↑a.den * ↑c.den))) := by
            rw [← Int.mul_assoc a.num b.num (↑c.den), Int.mul_assoc (a.num * b.num)]
        _ = (a.num * b.num) * ((↑a.den * ↑c.den) * (↑a.den * (↑b.den * ↑c.den))) := by
            congr 1
            calc (↑c.den : Int) * (↑a.den * ↑b.den * (↑a.den * ↑c.den))
                = (↑a.den * ↑c.den) * (↑c.den * (↑a.den * ↑b.den)) := by
                  rw [Int.mul_comm (↑a.den * ↑b.den) (↑a.den * ↑c.den),
                      Int.mul_left_comm (↑c.den) (↑a.den * ↑c.den)]
              _ = (↑a.den * ↑c.den) * (↑a.den * (↑b.den * ↑c.den)) := by
                  congr 1
                  rw [Int.mul_comm (↑c.den) (↑a.den * ↑b.den), Int.mul_assoc]
        _ = a.num * b.num * (↑a.den * ↑c.den) * (↑a.den * (↑b.den * ↑c.den)) := by
            rw [← Int.mul_assoc]
    have h2 : a.num * (c.num * ↑b.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den)) =
              a.num * c.num * (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den)) := by
      calc a.num * (c.num * ↑b.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den))
          = (a.num * c.num) * (↑b.den * ((↑a.den * ↑b.den) * (↑a.den * ↑c.den))) := by
            rw [← Int.mul_assoc a.num c.num (↑b.den), Int.mul_assoc (a.num * c.num)]
        _ = (a.num * c.num) * ((↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den))) := by
            congr 1
            calc (↑b.den : Int) * (↑a.den * ↑b.den * (↑a.den * ↑c.den))
                = (↑a.den * ↑b.den) * (↑b.den * (↑a.den * ↑c.den)) := by
                  rw [Int.mul_left_comm (↑b.den) (↑a.den * ↑b.den)]
              _ = (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den)) := by
                  congr 1
                  rw [Int.mul_left_comm (↑b.den) (↑a.den)]
        _ = a.num * c.num * (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den)) := by
            rw [← Int.mul_assoc]
    rw [h1, h2]
  invPos := fun n hn => ratMk 1 n hn
  mul_invPos := fun n hn => by
    rw [rat_natRec_eq n]
    apply Quot.sound
    dsimp only [ratEquiv, ratMulRaw]
    omega

private def ratIsZero (x : MyRat) : Prop :=
  Quot.liftOn x (fun a => a.num = 0) (fun a b hab => propext (by
    dsimp only [ratEquiv] at hab
    have ha : (0 : Int) < (a.den : Int) := Int.natCast_pos.mpr a.den_pos
    have hb : (0 : Int) < (b.den : Int) := Int.natCast_pos.mpr b.den_pos
    constructor
    · intro h
      rw [h, Int.zero_mul] at hab
      rcases Int.mul_eq_zero.mp hab.symm with hbn | had
      · exact hbn
      · omega
    · intro h
      rw [h, Int.zero_mul] at hab
      rcases Int.mul_eq_zero.mp hab with han | hbd
      · exact han
      · omega))

private theorem myRat_one_ne_zero : myRatQRing.one ≠ myRatQRing.zero := by
  intro h
  have h0 : ratIsZero myRatQRing.one := by rw [h]; exact rfl
  exact (by decide : (1 : Int) ≠ 0) h0

private theorem myRat_two_ne_zero :
    myRatQRing.add myRatQRing.one myRatQRing.one ≠ myRatQRing.zero := by
  intro h
  have h0 : ratIsZero (myRatQRing.add myRatQRing.one myRatQRing.one) := by rw [h]; exact rfl
  exact (by decide : (1 : Int) * 1 + 1 * 1 ≠ 0) h0

/-- Function algebra $C^\infty(N) = \mathrm{Fin}(n+1) \to \mathbb{Q}$ on the discrete
    compact smooth 0-manifold $N = \{0, \dots, n\}$. -/
private def fnAlg (n : Nat) : CommKAlg myRatQRing where
  carrier := Fin (n + 1) → myRatQRing.carrier
  zero := fun _ => myRatQRing.zero
  one := fun _ => myRatQRing.one
  add := fun f g i => myRatQRing.add (f i) (g i)
  neg := fun f i => myRatQRing.neg (f i)
  mul := fun f g i => myRatQRing.mul (f i) (g i)
  smul := fun r f i => myRatQRing.mul r (f i)
  add_assoc := fun a b c => funext fun i => myRatQRing.add_assoc (a i) (b i) (c i)
  add_comm := fun a b => funext fun i => myRatQRing.add_comm (a i) (b i)
  zero_add := fun a => funext fun i => myRatQRing.zero_add (a i)
  add_neg := fun a => funext fun i => myRatQRing.add_neg (a i)
  mul_assoc := fun a b c => funext fun i => myRatQRing.mul_assoc (a i) (b i) (c i)
  mul_comm := fun a b => funext fun i => myRatQRing.mul_comm (a i) (b i)
  one_mul := fun a => funext fun i => myRatQRing.one_mul (a i)
  left_distrib := fun a b c => funext fun i => myRatQRing.left_distrib (a i) (b i) (c i)
  smul_one := fun a => funext fun i => myRatQRing.one_mul (a i)
  smul_zero := fun a => funext fun i => q_zero_mul myRatQRing (a i)
  smul_add_left := fun r s a => funext fun i => by
    rw [myRatQRing.mul_comm (myRatQRing.add r s), myRatQRing.left_distrib,
        myRatQRing.mul_comm (a i) r, myRatQRing.mul_comm (a i) s]
  smul_add_right := fun r a b => funext fun i => myRatQRing.left_distrib r (a i) (b i)
  smul_mul_assoc := fun r s a => funext fun i => myRatQRing.mul_assoc r s (a i)
  smul_mul_left := fun r a b => funext fun i => myRatQRing.mul_assoc r (a i) (b i)

private theorem q_add4 (K : CommQRing) (a b c d : K.carrier) :
    K.add (K.add a b) (K.add c d) = K.add (K.add a c) (K.add b d) := by
  rw [K.add_assoc, ← K.add_assoc b c d, K.add_comm b c, K.add_assoc c b d, ← K.add_assoc]

/-- Concrete smooth manifold integration system over $\mathbb{Q}$ with compact 0-manifold
    $M = \{0, 1\}$ and counting-measure fiberwise integral $I_M(f)(x) = f(x,0) + f(x,1)$. -/
private def discreteSmoothSystem : SmoothIntSystem myRatQRing where
  Man := Nat
  pt := 0
  Hom := fun n₂ n₁ => Fin (n₂ + 1) → Fin (n₁ + 1)
  id := fun _ i => i
  comp := fun g f i => g (f i)
  toPt := fun _ _ => ⟨0, Nat.zero_lt_one⟩
  ptOf := fun n => Fin (n + 1)
  ptMap := fun x _ => x
  CInf := fnAlg
  pullback := fun g f i => f (g i)
  pullback_id := fun _ => rfl
  pullback_comp := fun _ _ _ => rfl
  pullback_zero := fun _ => rfl
  pullback_one := fun _ => rfl
  pullback_add := fun _ _ _ => rfl
  pullback_mul := fun _ _ _ => rfl
  pullback_smul := fun _ _ _ => rfl
  evalPt := fun f => f ⟨0, Nat.zero_lt_one⟩
  pt_ext := fun _ _ h => funext h
  prodM := fun n => 2 * n + 1
  projN := fun n i => ⟨i.val / 2, by have := i.isLt; omega⟩
  mapProdM := fun g i =>
    ⟨2 * (g ⟨i.val / 2, by have := i.isLt; omega⟩).val + i.val % 2,
      by have := (g ⟨i.val / 2, by have := i.isLt; omega⟩).isLt; omega⟩
  projN_nat := fun g => by
    funext i
    apply Fin.ext
    dsimp only
    omega
  mapProdM_id := fun n => by
    funext i
    apply Fin.ext
    dsimp only
    omega
  intM := fun n f i =>
    myRatQRing.add (f ⟨2 * i.val, by have := i.isLt; omega⟩)
                   (f ⟨2 * i.val + 1, by have := i.isLt; omega⟩)
  intM_zero := fun _ => funext fun _ => myRatQRing.zero_add myRatQRing.zero
  intM_add := fun _ f g => funext fun i =>
    q_add4 myRatQRing
      (f ⟨2 * i.val, by have := i.isLt; omega⟩)
      (g ⟨2 * i.val, by have := i.isLt; omega⟩)
      (f ⟨2 * i.val + 1, by have := i.isLt; omega⟩)
      (g ⟨2 * i.val + 1, by have := i.isLt; omega⟩)
  intM_smul := fun _ r f => funext fun i =>
    (myRatQRing.left_distrib r
      (f ⟨2 * i.val, by have := i.isLt; omega⟩)
      (f ⟨2 * i.val + 1, by have := i.isLt; omega⟩)).symm
  intM_pullback := fun {N₁ N₂} g f => funext fun i => by
    have hi0 : (⟨(2 * i.val) / 2, by have := i.isLt; omega⟩ : Fin (N₂ + 1)) = i :=
      Fin.ext (by dsimp only; omega)
    have hi1 : (⟨(2 * i.val + 1) / 2, by have := i.isLt; omega⟩ : Fin (N₂ + 1)) = i :=
      Fin.ext (by dsimp only; omega)
    have h0 : (⟨2 * (g ⟨(2 * i.val) / 2, by have := i.isLt; omega⟩).val + (2 * i.val) % 2,
                by have := (g ⟨(2 * i.val) / 2, by have := i.isLt; omega⟩).isLt; omega⟩ :
              Fin (2 * N₁ + 2)) =
              ⟨2 * (g i).val, by have := (g i).isLt; omega⟩ := by
      apply Fin.ext
      dsimp only
      rw [hi0]
      omega
    have h1 : (⟨2 * (g ⟨(2 * i.val + 1) / 2, by have := i.isLt; omega⟩).val + (2 * i.val + 1) % 2,
                by have := (g ⟨(2 * i.val + 1) / 2, by have := i.isLt; omega⟩).isLt; omega⟩ :
              Fin (2 * N₁ + 2)) =
              ⟨2 * (g i).val + 1, by have := (g i).isLt; omega⟩ := by
      apply Fin.ext
      dsimp only
      rw [hi1]
      omega
    dsimp only
    rw [h0, h1]
  intM_mul_base := fun n a f => funext fun i => by
    have h0 : (⟨(2 * i.val) / 2, by have := i.isLt; omega⟩ : Fin (n + 1)) = i :=
      Fin.ext (by dsimp only; omega)
    have h1 : (⟨(2 * i.val + 1) / 2, by have := i.isLt; omega⟩ : Fin (n + 1)) = i :=
      Fin.ext (by dsimp only; omega)
    change myRatQRing.add
        (myRatQRing.mul (a ⟨(2 * i.val) / 2, by have := i.isLt; omega⟩)
          (f ⟨2 * i.val, by have := i.isLt; omega⟩))
        (myRatQRing.mul (a ⟨(2 * i.val + 1) / 2, by have := i.isLt; omega⟩)
          (f ⟨2 * i.val + 1, by have := i.isLt; omega⟩)) =
      myRatQRing.mul (a i)
        (myRatQRing.add (f ⟨2 * i.val, by have := i.isLt; omega⟩)
                        (f ⟨2 * i.val + 1, by have := i.isLt; omega⟩))
    rw [h0, h1, ← myRatQRing.left_distrib]

private theorem part3_nonvacuous :
    ∃ (K : CommQRing) (S : SmoothIntSystem K) (N : S.Man)
      (F : TensorElem (S.CInf (S.prodM N)) (dualWeil K)),
      K.one ≠ K.zero ∧
      ∀ φBar : SmoothToposHom S,
        IsInternalRLinear φBar →
        (∀ G : TensorElem (S.CInf (S.prodM S.pt)) (trivialWeil K),
          φBar.comp ⟨S.pt, trivialWeil K⟩ G ⟨0, Nat.zero_lt_one⟩ =
            S.intM S.pt (G ⟨0, Nat.zero_lt_one⟩)) →
        φBar.comp ⟨N, dualWeil K⟩ F ⟨1, Nat.lt_succ_self 1⟩ ≠ (S.CInf N).zero := by
  let S := discreteSmoothSystem
  let F : TensorElem (S.CInf (S.prodM S.pt)) (dualWeil myRatQRing) :=
    fun l =>
      match l.val with
      | 0 => (S.CInf (S.prodM S.pt)).zero
      | _ + 1 => (S.CInf (S.prodM S.pt)).one
  refine ⟨myRatQRing, S, S.pt, F, myRat_one_ne_zero, ?_⟩
  intro φBar hlin hpt
  have hpt_eq :
      ∀ G : TensorElem (S.CInf (S.prodM S.pt)) (trivialWeil myRatQRing),
        φBar.comp ⟨S.pt, trivialWeil myRatQRing⟩ G =
          (phiBar S).comp ⟨S.pt, trivialWeil myRatQRing⟩ G := by
    intro G
    funext l
    have hl : l = ⟨0, Nat.zero_lt_one⟩ :=
      Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp l.isLt))
    rw [hl]
    exact hpt G
  have heq := congrFun
    (part2b_uniqueness_all_weil myRatQRing S φBar (phiBar S)
      hlin (phiBar_isInternalRLinear S) hpt_eq
      ⟨S.pt, dualWeil myRatQRing⟩ F)
    ⟨1, Nat.lt_succ_self 1⟩
  rw [heq]
  intro hzero
  have hval := congrFun hzero ⟨0, Nat.zero_lt_one⟩
  exact myRat_two_ne_zero hval

end OMA.P_mo_262090

theorem OMA.solution : type_of% @OMA.S_mo_262090.main :=
  ⟨OMA.P_mo_262090.part1_existence,
   OMA.P_mo_262090.part2a_uniqueness_manifold,
   OMA.P_mo_262090.part2b_uniqueness_all_weil,
   OMA.P_mo_262090.part3_nonvacuous⟩
