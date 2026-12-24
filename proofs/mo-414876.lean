import OMAStatements.S_mo_414876

open OMA.S_mo_414876

/-! ## Section 1: Private Commutative Ring, Power, and Finite Sum/Product Lemmas -/

private theorem ring_add_zero (R : CRing) (a : R.carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_mul_one (R : CRing) (a : R.carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

private theorem ring_mul_zero (R : CRing) (a : R.carrier) : R.mul a R.zero = R.zero := by
  have h1 : R.add (R.mul a R.zero) (R.mul a R.zero) = R.mul a R.zero := by
    rw [← R.left_distrib, R.zero_add]
  have h2 : R.add (R.neg (R.mul a R.zero)) (R.add (R.mul a R.zero) (R.mul a R.zero)) =
      R.add (R.neg (R.mul a R.zero)) (R.mul a R.zero) := congrArg (R.add _) h1
  rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
  exact h2

private theorem ring_zero_mul (R : CRing) (a : R.carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, ring_mul_zero]

private theorem ring_mul_four (R : CRing) (a b c d : R.carrier) :
    R.mul (R.mul a b) (R.mul c d) = R.mul (R.mul a c) (R.mul b d) := by
  rw [R.mul_assoc, ← R.mul_assoc b c d, R.mul_comm b c, R.mul_assoc c b d, ← R.mul_assoc]

private theorem ring_inv_unique (R : CRing) {x y z : R.carrier}
    (hy : R.mul x y = R.one) (hz : R.mul x z = R.one) : y = z := by
  calc y = R.mul R.one y := (R.one_mul y).symm
    _ = R.mul (R.mul x z) y := by rw [hz]
    _ = R.mul z (R.mul x y) := by rw [R.mul_comm x z, R.mul_assoc]
    _ = R.mul z R.one := by rw [hy]
    _ = z := ring_mul_one R z

private theorem ring_cancel_right (R : CRing) {u uInv a b : R.carrier}
    (hu : R.mul u uInv = R.one) (hab : R.mul a u = R.mul b u) : a = b := by
  calc a = R.mul a R.one := (ring_mul_one R a).symm
    _ = R.mul a (R.mul u uInv) := by rw [hu]
    _ = R.mul (R.mul a u) uInv := (R.mul_assoc a u uInv).symm
    _ = R.mul (R.mul b u) uInv := by rw [hab]
    _ = R.mul b (R.mul u uInv) := R.mul_assoc b u uInv
    _ = R.mul b R.one := by rw [hu]
    _ = b := ring_mul_one R b

private theorem powNat_mul (R : CRing) (a b : R.carrier) :
    ∀ n : Nat, powNat R (R.mul a b) n = R.mul (powNat R a n) (powNat R b n)
  | 0 => by dsimp [powNat]; rw [R.one_mul]
  | n + 1 => by
      dsimp [powNat]
      rw [powNat_mul R a b n, ring_mul_four]

private theorem powNat_add (R : CRing) (a : R.carrier) :
    ∀ m n : Nat, powNat R a (m + n) = R.mul (powNat R a m) (powNat R a n)
  | m, 0 => by dsimp [powNat]; rw [ring_mul_one]
  | m, n + 1 => by
      change powNat R a ((m + n) + 1) = _
      dsimp [powNat]
      rw [powNat_add R a m n, R.mul_assoc]

private theorem powInt_mul (R : CRing) (a aInv b bInv : R.carrier) :
    ∀ k : Int,
      powInt R (R.mul a b) (R.mul aInv bInv) k =
        R.mul (powInt R a aInv k) (powInt R b bInv k)
  | Int.ofNat n => powNat_mul R a b n
  | Int.negSucc n => powNat_mul R aInv bInv (n + 1)

private theorem powNat_invol_even (R : CRing) {ε : R.carrier} (hε : R.mul ε ε = R.one) :
    ∀ n : Nat, powNat R ε (2 * n) = R.one
  | 0 => rfl
  | n + 1 => by
      have h : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [h]
      dsimp [powNat]
      rw [powNat_invol_even R hε n, R.one_mul, hε]

private theorem powNat_invol_sub (R : CRing) {ε : R.carrier} (hε : R.mul ε ε = R.one) :
    ∀ m n : Nat, n ≤ m → powNat R ε (m - n) = R.mul (powNat R ε m) (powNat R ε n)
  | m, n, hle => by
      have hm : m = (m - n) + n := (Nat.sub_add_cancel hle).symm
      calc powNat R ε (m - n)
          = R.mul (powNat R ε (m - n)) R.one := (ring_mul_one R _).symm
        _ = R.mul (powNat R ε (m - n)) (powNat R ε (2 * n)) := by rw [powNat_invol_even R hε n]
        _ = R.mul (powNat R ε (m - n)) (R.mul (powNat R ε n) (powNat R ε n)) := by
              have h2 : 2 * n = n + n := by omega
              rw [h2, powNat_add]
        _ = R.mul (R.mul (powNat R ε (m - n)) (powNat R ε n)) (powNat R ε n) :=
              (R.mul_assoc _ _ _).symm
        _ = R.mul (powNat R ε ((m - n) + n)) (powNat R ε n) := by rw [← powNat_add]
        _ = R.mul (powNat R ε m) (powNat R ε n) := by rw [← hm]

private theorem powInt_invol_eq_natAbs (R : CRing) {ε : R.carrier} :
    ∀ k : Int, powInt R ε ε k = powNat R ε k.natAbs
  | Int.ofNat _ => rfl
  | Int.negSucc _ => rfl

private theorem powInt_invol_add (R : CRing) {ε : R.carrier} (hε : R.mul ε ε = R.one)
    (a b : Int) :
    powInt R ε ε (a + b) = R.mul (powInt R ε ε a) (powInt R ε ε b) := by
  rw [powInt_invol_eq_natAbs, powInt_invol_eq_natAbs, powInt_invol_eq_natAbs]
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          change powNat R ε (m + n) = R.mul (powNat R ε m) (powNat R ε n)
          exact powNat_add R ε m n
      | negSucc n =>
          change powNat R ε ((m : Int) + Int.negSucc n).natAbs =
            R.mul (powNat R ε m) (powNat R ε (n + 1))
          if hle : n + 1 ≤ m then
            have hsub : (m : Int) + Int.negSucc n = ((m - (n + 1) : Nat) : Int) := by omega
            rw [hsub]
            exact powNat_invol_sub R hε m (n + 1) hle
          else
            have hsub : (m : Int) + Int.negSucc n = Int.negSucc (n - m) := by omega
            rw [hsub]
            have heq : n - m + 1 = (n + 1) - m := by omega
            change powNat R ε (n - m + 1) = R.mul (powNat R ε m) (powNat R ε (n + 1))
            rw [heq, powNat_invol_sub R hε (n + 1) m (by omega), R.mul_comm]
  | negSucc m =>
      cases b with
      | ofNat n =>
          change powNat R ε (Int.negSucc m + (n : Int)).natAbs =
            R.mul (powNat R ε (m + 1)) (powNat R ε n)
          if hle : m + 1 ≤ n then
            have hsub : Int.negSucc m + (n : Int) = ((n - (m + 1) : Nat) : Int) := by omega
            rw [hsub]
            change powNat R ε (n - (m + 1)) = R.mul (powNat R ε (m + 1)) (powNat R ε n)
            rw [powNat_invol_sub R hε n (m + 1) hle, R.mul_comm]
          else
            have hsub : Int.negSucc m + (n : Int) = Int.negSucc (m - n) := by omega
            rw [hsub]
            have heq : m - n + 1 = (m + 1) - n := by omega
            change powNat R ε (m - n + 1) = R.mul (powNat R ε (m + 1)) (powNat R ε n)
            rw [heq]
            exact powNat_invol_sub R hε (m + 1) n (by omega)
      | negSucc n =>
          have hsum : (Int.negSucc m + Int.negSucc n).natAbs = (m + 1) + (n + 1) := by omega
          rw [hsum]
          exact powNat_add R ε (m + 1) (n + 1)

private theorem powInt_invol_neg (R : CRing) {ε : R.carrier} (a : Int) :
    powInt R ε ε (-a) = powInt R ε ε a := by
  rw [powInt_invol_eq_natAbs, powInt_invol_eq_natAbs]
  have h : (-a).natAbs = a.natAbs := Int.natAbs_neg a
  rw [h]

private theorem finSum_congr (R : CRing) :
    ∀ {n : Nat} {f g : Fin n → R.carrier}, (∀ i, f i = g i) → finSum R f = finSum R g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
      dsimp [finSum]
      rw [finSum_congr R (fun i : Fin n => h i.castSucc), h (Fin.last n)]

private theorem finSum_mul_left (R : CRing) (c : R.carrier) :
    ∀ {n : Nat} (f : Fin n → R.carrier),
      R.mul c (finSum R f) = finSum R (fun i => R.mul c (f i))
  | 0, _ => ring_mul_zero R c
  | n + 1, f => by
      dsimp [finSum]
      rw [R.left_distrib, finSum_mul_left R c (fun i : Fin n => f i.castSucc)]

private theorem finSum_mul_right (R : CRing) (c : R.carrier) :
    ∀ {n : Nat} (f : Fin n → R.carrier),
      R.mul (finSum R f) c = finSum R (fun i => R.mul (f i) c)
  | n, f => by
      rw [R.mul_comm, finSum_mul_left]
      exact finSum_congr R (fun i => R.mul_comm c (f i))

private theorem finSum_mul_finSum (R : CRing) {n₁ n₂ : Nat}
    (f : Fin n₁ → R.carrier) (g : Fin n₂ → R.carrier) :
    R.mul (finSum R f) (finSum R g) =
      finSum R (fun i : Fin n₁ => finSum R (fun j : Fin n₂ => R.mul (f i) (g j))) := by
  rw [finSum_mul_right]
  exact finSum_congr R (fun i => finSum_mul_left R (f i) g)

private theorem finSum_add_split (R : CRing) :
    ∀ {m n : Nat} (f : Fin (m + n) → R.carrier),
      finSum R f =
        R.add
          (finSum R (fun i : Fin m => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩))
          (finSum R (fun j : Fin n => f ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩))
  | m, 0, f => by
      dsimp [finSum]
      rw [ring_add_zero]
  | m, n + 1, f => by
      dsimp [finSum]
      rw [finSum_add_split R (fun i : Fin (m + n) => f i.castSucc), R.add_assoc]
      rfl

private theorem finSum_cast (R : CRing) {n m : Nat} (h : n = m) (f : Fin n → R.carrier) :
    finSum R f = finSum R (fun i : Fin m => f (castIdx h i)) := by
  cases h
  exact finSum_congr R (fun i => congrArg f (Fin.ext rfl))

private theorem finSum_prod (R : CRing) :
    ∀ {n₁ n₂ : Nat} (f : Fin (n₁ * n₂) → R.carrier),
      finSum R f = finSum R (fun i : Fin n₁ => finSum R (fun j : Fin n₂ => f (pairIdx i j)))
  | 0, _, _ => by
      dsimp [finSum]
      rw [finSum_cast R (Nat.zero_mul _)]
      rfl
  | n₁ + 1, n₂, f => by
      have hmul : (n₁ + 1) * n₂ = n₁ * n₂ + n₂ := Nat.succ_mul n₁ n₂
      rw [finSum_cast R hmul, finSum_add_split R]
      dsimp [finSum]
      rw [finSum_prod R (fun k : Fin (n₁ * n₂) =>
        f (castIdx hmul ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩))]
      have h1 :
          finSum R (fun i : Fin n₁ => finSum R (fun j : Fin n₂ =>
            f (castIdx hmul ⟨(pairIdx i j).val,
              Nat.lt_of_lt_of_le (pairIdx i j).isLt (Nat.le_add_right _ _)⟩))) =
          finSum R (fun i : Fin n₁ => finSum R (fun j : Fin n₂ => f (pairIdx i.castSucc j))) :=
        finSum_congr R (fun i => finSum_congr R (fun j => congrArg f (Fin.ext rfl)))
      have h2 :
          finSum R (fun j : Fin n₂ =>
            f (castIdx hmul ⟨n₁ * n₂ + j.val, Nat.add_lt_add_left j.isLt (n₁ * n₂)⟩)) =
          finSum R (fun j : Fin n₂ => f (pairIdx (Fin.last n₁) j)) :=
        finSum_congr R (fun j => congrArg f (Fin.ext rfl))
      rw [h1, h2]

private theorem finProd_mul (R : CRing) :
    ∀ {n : Nat} (f g : Fin n → R.carrier),
      finProd R (fun i => R.mul (f i) (g i)) = R.mul (finProd R f) (finProd R g)
  | 0, _, _ => by dsimp [finProd]; rw [R.one_mul]
  | n + 1, f, g => by
      dsimp [finProd]
      rw [finProd_mul R (fun i : Fin n => f i.castSucc) (fun i : Fin n => g i.castSucc),
          ring_mul_four]

private theorem finProd_congr (R : CRing) :
    ∀ {n : Nat} {f g : Fin n → R.carrier}, (∀ i, f i = g i) → finProd R f = finProd R g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
      dsimp [finProd]
      rw [finProd_congr R (fun i : Fin n => h i.castSucc), h (Fin.last n)]

/-! ## Section 2: Pairing Bijection Helpers -/

private def fstIdx {n₁ n₂ : Nat} (k : Fin (n₁ * n₂)) : Fin n₁ :=
  ⟨k.val / n₂, Nat.div_lt_of_lt_mul (Nat.mul_comm n₁ n₂ ▸ k.isLt)⟩

private def sndIdx {n₁ n₂ : Nat} (h2 : 0 < n₂) (k : Fin (n₁ * n₂)) : Fin n₂ :=
  ⟨k.val % n₂, Nat.mod_lt k.val h2⟩

private theorem pairIdx_fst_snd {n₁ n₂ : Nat} (h2 : 0 < n₂) (k : Fin (n₁ * n₂)) :
    pairIdx (fstIdx k) (sndIdx h2 k) = k := by
  apply Fin.ext
  dsimp [pairIdx, fstIdx, sndIdx]
  rw [Nat.mul_comm (k.val / n₂) n₂]
  exact Nat.div_add_mod k.val n₂

private theorem fstIdx_pairIdx {n₁ n₂ : Nat} (i : Fin n₁) (j : Fin n₂) :
    fstIdx (pairIdx i j) = i := by
  apply Fin.ext
  dsimp [fstIdx, pairIdx]
  have h2 : 0 < n₂ := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  rw [Nat.mul_comm i.val n₂, Nat.mul_add_div h2, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

private theorem sndIdx_pairIdx {n₁ n₂ : Nat} (h2 : 0 < n₂) (i : Fin n₁) (j : Fin n₂) :
    sndIdx h2 (pairIdx i j) = j := by
  apply Fin.ext
  dsimp [sndIdx, pairIdx]
  rw [Nat.mul_comm i.val n₂, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

private theorem pairIdx_eq_iff {n₁ n₂ : Nat} (h2 : 0 < n₂)
    (i₁ i₂ : Fin n₁) (j₁ j₂ : Fin n₂) :
    pairIdx i₁ j₁ = pairIdx i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  constructor
  · intro h
    have h1 : fstIdx (pairIdx i₁ j₁) = fstIdx (pairIdx i₂ j₂) := congrArg fstIdx h
    have h2' : sndIdx h2 (pairIdx i₁ j₁) = sndIdx h2 (pairIdx i₂ j₂) := congrArg (sndIdx h2) h
    rw [fstIdx_pairIdx, fstIdx_pairIdx] at h1
    rw [sndIdx_pairIdx, sndIdx_pairIdx] at h2'
    exact ⟨h1, h2'⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem castIdx_eq_iff {n m : Nat} (h : n = m) (a b : Fin m) :
    castIdx h a = castIdx h b ↔ a = b := by
  constructor
  · intro hab; have hv : (castIdx h a).val = (castIdx h b).val := congrArg Fin.val hab; exact Fin.ext hv
  · intro hab; rw [hab]

private theorem castIdx_zero {n₁ n₂ m : Nat} (h1 : 0 < n₁) (h2 : 0 < n₂)
    (hm : 0 < m) (h : m = n₁ * n₂) :
    castIdx h (pairIdx ⟨0, h1⟩ ⟨0, h2⟩) = ⟨0, hm⟩ := by
  apply Fin.ext
  dsimp [castIdx, pairIdx]
  exact Nat.zero_mul n₂

/-! ## Section 3: Part 1 — Existence & Modularity of Deligne Product -/

private def deligneProd {R : CRing} (D E : ModularDatum R) (ε : R.carrier)
    (hε : R.mul ε ε = R.one) : ModularDatum R where
  rank := D.rank * E.rank
  rank_pos := Nat.mul_pos D.rank_pos E.rank_pos
  dual := fun k => pairIdx (D.dual (fstIdx k)) (E.dual (sndIdx E.rank_pos k))
  dual_zero := by
    apply Fin.ext
    have h1 : fstIdx (⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩ : Fin (D.rank * E.rank)) =
        ⟨0, D.rank_pos⟩ := by
      exact Fin.ext (Nat.zero_div E.rank)
    have h2 : sndIdx E.rank_pos (⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩ : Fin (D.rank * E.rank)) =
        ⟨0, E.rank_pos⟩ := by
      exact Fin.ext (Nat.zero_mod E.rank)
    rw [h1, h2, D.dual_zero, E.dual_zero]
    dsimp [pairIdx]
    exact Nat.zero_mul E.rank
  dual_invol := fun k => by
    rw [fstIdx_pairIdx, sndIdx_pairIdx, D.dual_invol, E.dual_invol, pairIdx_fst_snd]
  S := fun a b => R.mul (D.S (fstIdx a) (fstIdx b)) (E.S (sndIdx E.rank_pos a) (sndIdx E.rank_pos b))
  S_symm := fun a b => by rw [D.S_symm, E.S_symm]
  S_zero_zero := by
    have h1 : fstIdx (⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩ : Fin (D.rank * E.rank)) =
        ⟨0, D.rank_pos⟩ := by
      exact Fin.ext (Nat.zero_div E.rank)
    have h2 : sndIdx E.rank_pos (⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩ : Fin (D.rank * E.rank)) =
        ⟨0, E.rank_pos⟩ := by
      exact Fin.ext (Nat.zero_mod E.rank)
    rw [h1, h2, D.S_zero_zero, E.S_zero_zero, R.one_mul]
  S_dual := fun a b => by
    rw [fstIdx_pairIdx, sndIdx_pairIdx, fstIdx_pairIdx, sndIdx_pairIdx, D.S_dual, E.S_dual]
  dInv := fun k => R.mul (D.dInv (fstIdx k)) (E.dInv (sndIdx E.rank_pos k))
  d_mul_dInv := fun k => by
    have h1 : fstIdx (⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩ : Fin (D.rank * E.rank)) =
        ⟨0, D.rank_pos⟩ := by
      exact Fin.ext (Nat.zero_div E.rank)
    have h2 : sndIdx E.rank_pos (⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩ : Fin (D.rank * E.rank)) =
        ⟨0, E.rank_pos⟩ := by
      exact Fin.ext (Nat.zero_mod E.rank)
    rw [h1, h2, ring_mul_four, D.d_mul_dInv, E.d_mul_dInv, R.one_mul]
  theta := fun k => R.mul (D.theta (fstIdx k)) (E.theta (sndIdx E.rank_pos k))
  thetaInv := fun k => R.mul (D.thetaInv (fstIdx k)) (E.thetaInv (sndIdx E.rank_pos k))
  theta_zero := by
    have h1 : fstIdx (⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩ : Fin (D.rank * E.rank)) =
        ⟨0, D.rank_pos⟩ := by
      exact Fin.ext (Nat.zero_div E.rank)
    have h2 : sndIdx E.rank_pos (⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩ : Fin (D.rank * E.rank)) =
        ⟨0, E.rank_pos⟩ := by
      exact Fin.ext (Nat.zero_mod E.rank)
    rw [h1, h2, D.theta_zero, E.theta_zero, R.one_mul]
  theta_dual := fun k => by
    rw [fstIdx_pairIdx, sndIdx_pairIdx, D.theta_dual, E.theta_dual]
  theta_mul_inv := fun k => by
    rw [ring_mul_four, D.theta_mul_inv, E.theta_mul_inv, R.one_mul]
  D := R.mul ε (R.mul D.D E.D)
  DInv := R.mul ε (R.mul D.DInv E.DInv)
  D_mul_DInv := by
    rw [ring_mul_four, hε, R.one_mul, ring_mul_four, D.D_mul_DInv, E.D_mul_DInv, R.one_mul]
  D_sq := by
    have h01 : fstIdx (⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩ : Fin (D.rank * E.rank)) =
        ⟨0, D.rank_pos⟩ := by
      exact Fin.ext (Nat.zero_div E.rank)
    have h02 : sndIdx E.rank_pos (⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩ : Fin (D.rank * E.rank)) =
        ⟨0, E.rank_pos⟩ := by
      exact Fin.ext (Nat.zero_mod E.rank)
    rw [finSum_prod R]
    have hcongr :
        finSum R (fun i : Fin D.rank => finSum R (fun j : Fin E.rank =>
          R.mul
            (R.mul (D.S (fstIdx ⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩) (fstIdx (pairIdx i j)))
                   (E.S (sndIdx E.rank_pos ⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩) (sndIdx E.rank_pos (pairIdx i j))))
            (R.mul (D.S (fstIdx ⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩) (fstIdx (pairIdx i j)))
                   (E.S (sndIdx E.rank_pos ⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩) (sndIdx E.rank_pos (pairIdx i j)))))) =
        finSum R (fun i : Fin D.rank => finSum R (fun j : Fin E.rank =>
          R.mul (R.mul (D.S ⟨0, D.rank_pos⟩ i) (D.S ⟨0, D.rank_pos⟩ i))
                (R.mul (E.S ⟨0, E.rank_pos⟩ j) (E.S ⟨0, E.rank_pos⟩ j)))) :=
      finSum_congr R (fun i => finSum_congr R (fun j => by
        rw [h01, h02, fstIdx_pairIdx, sndIdx_pairIdx, ring_mul_four]))
    rw [hcongr, ← finSum_mul_finSum, ← D.D_sq, ← E.D_sq, ring_mul_four, hε, R.one_mul, ring_mul_four]
  S_modularity := fun a b => by
    rw [finSum_prod R]
    have hcongr :
        finSum R (fun i : Fin D.rank => finSum R (fun j : Fin E.rank =>
          R.mul
            (R.mul (D.S (fstIdx a) (fstIdx (pairIdx i j)))
                   (E.S (sndIdx E.rank_pos a) (sndIdx E.rank_pos (pairIdx i j))))
            (R.mul (D.S (fstIdx (pairIdx i j)) (fstIdx (pairIdx (D.dual (fstIdx b)) (E.dual (sndIdx E.rank_pos b)))))
                   (E.S (sndIdx E.rank_pos (pairIdx i j)) (sndIdx E.rank_pos (pairIdx (D.dual (fstIdx b)) (E.dual (sndIdx E.rank_pos b)))))))) =
        finSum R (fun i : Fin D.rank => finSum R (fun j : Fin E.rank =>
          R.mul (R.mul (D.S (fstIdx a) i) (D.S i (D.dual (fstIdx b))))
                (R.mul (E.S (sndIdx E.rank_pos a) j) (E.S j (E.dual (sndIdx E.rank_pos b)))))) :=
      finSum_congr R (fun i => finSum_congr R (fun j => by
        rw [fstIdx_pairIdx, sndIdx_pairIdx, fstIdx_pairIdx, sndIdx_pairIdx, ring_mul_four]))
    rw [hcongr, ← finSum_mul_finSum, D.S_modularity, E.S_modularity]
    if hab : a = b then
      subst hab
      rw [if_pos rfl, if_pos rfl, if_pos rfl, ring_mul_four R ε (R.mul D.D E.D), hε, R.one_mul, ring_mul_four]
    else
      rw [if_neg hab]
      if h1 : fstIdx a = fstIdx b then
        have h2 : sndIdx E.rank_pos a ≠ sndIdx E.rank_pos b := by
          intro h2
          apply hab
          rw [← pairIdx_fst_snd E.rank_pos a, ← pairIdx_fst_snd E.rank_pos b, h1, h2]
        rw [if_pos h1, if_neg h2, ring_mul_zero]
      else
        rw [if_neg h1, ring_zero_mul]
  gauss_prod := by
    have h01 : fstIdx (⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩ : Fin (D.rank * E.rank)) =
        ⟨0, D.rank_pos⟩ := by
      exact Fin.ext (Nat.zero_div E.rank)
    have h02 : sndIdx E.rank_pos (⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩ : Fin (D.rank * E.rank)) =
        ⟨0, E.rank_pos⟩ := by
      exact Fin.ext (Nat.zero_mod E.rank)
    have hp :
        finSum R (fun k : Fin (D.rank * E.rank) =>
          R.mul (R.mul
            (R.mul (D.S (fstIdx ⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩) (fstIdx k))
                   (E.S (sndIdx E.rank_pos ⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩) (sndIdx E.rank_pos k)))
            (R.mul (D.S (fstIdx ⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩) (fstIdx k))
                   (E.S (sndIdx E.rank_pos ⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩) (sndIdx E.rank_pos k))))
            (R.mul (D.theta (fstIdx k)) (E.theta (sndIdx E.rank_pos k)))) =
        R.mul (gaussPlus D) (gaussPlus E) := by
      rw [finSum_prod R, gaussPlus, gaussPlus, finSum_mul_finSum]
      exact finSum_congr R (fun i => finSum_congr R (fun j => by
        dsimp [qdim]
        rw [h01, h02, fstIdx_pairIdx, sndIdx_pairIdx, ring_mul_four R (D.S ⟨0, D.rank_pos⟩ i) (E.S ⟨0, E.rank_pos⟩ j), ring_mul_four]))
    have hm :
        finSum R (fun k : Fin (D.rank * E.rank) =>
          R.mul (R.mul
            (R.mul (D.S (fstIdx ⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩) (fstIdx k))
                   (E.S (sndIdx E.rank_pos ⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩) (sndIdx E.rank_pos k)))
            (R.mul (D.S (fstIdx ⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩) (fstIdx k))
                   (E.S (sndIdx E.rank_pos ⟨0, Nat.mul_pos D.rank_pos E.rank_pos⟩) (sndIdx E.rank_pos k))))
            (R.mul (D.thetaInv (fstIdx k)) (E.thetaInv (sndIdx E.rank_pos k)))) =
        R.mul (gaussMinus D) (gaussMinus E) := by
      rw [finSum_prod R, gaussMinus, gaussMinus, finSum_mul_finSum]
      exact finSum_congr R (fun i => finSum_congr R (fun j => by
        dsimp [qdim]
        rw [h01, h02, fstIdx_pairIdx, sndIdx_pairIdx, ring_mul_four R (D.S ⟨0, D.rank_pos⟩ i) (E.S ⟨0, E.rank_pos⟩ j), ring_mul_four]))
    rw [hp, hm, ring_mul_four]
    dsimp [gaussPlus, gaussMinus, qdim]
    rw [D.gauss_prod, E.gauss_prod, ring_mul_four R ε (R.mul D.D E.D), hε, R.one_mul, ring_mul_four]

private theorem deligneProd_isDeligne {R : CRing} (D E : ModularDatum R) (ε : R.carrier)
    (hε : R.mul ε ε = R.one) : IsDeligneProduct (deligneProd D E ε hε) D E ε := by
  refine ⟨hε, rfl, rfl, ?_, ?_, ?_⟩
  · intro i₁ j₁ i₂ j₂
    dsimp [deligneProd, castIdx]
    rw [fstIdx_pairIdx, fstIdx_pairIdx, sndIdx_pairIdx, sndIdx_pairIdx]
  · intro i j
    dsimp [deligneProd, castIdx]
    rw [fstIdx_pairIdx, sndIdx_pairIdx]
  · intro i j
    dsimp [deligneProd, castIdx]
    rw [fstIdx_pairIdx, sndIdx_pairIdx]

private theorem part1_deligne_exists (R : CRing) (D E : ModularDatum R) (ε : R.carrier)
    (hε : R.mul ε ε = R.one) : ∃ C : ModularDatum R, IsDeligneProduct C D E ε :=
  ⟨deligneProd D E ε hε, deligneProd_isDeligne D E ε hε⟩

/-! ## Section 4: Part 2 — Universal Reshetikhin-Turaev TFT Factorization -/

private theorem deligne_qdim {R : CRing} {C D E : ModularDatum R}
    (hrank : C.rank = D.rank * E.rank)
    (hS : ∀ i₁ j₁ i₂ j₂,
      C.S (castIdx hrank (pairIdx i₁ j₁)) (castIdx hrank (pairIdx i₂ j₂)) =
        R.mul (D.S i₁ i₂) (E.S j₁ j₂))
    (i : Fin D.rank) (j : Fin E.rank) :
    qdim C (castIdx hrank (pairIdx i j)) = R.mul (qdim D i) (qdim E j) := by
  dsimp [qdim]
  rw [← castIdx_zero D.rank_pos E.rank_pos C.rank_pos hrank]
  exact hS ⟨0, D.rank_pos⟩ ⟨0, E.rank_pos⟩ i j

private theorem deligne_dInv {R : CRing} {C D E : ModularDatum R}
    (hrank : C.rank = D.rank * E.rank)
    (hS : ∀ i₁ j₁ i₂ j₂,
      C.S (castIdx hrank (pairIdx i₁ j₁)) (castIdx hrank (pairIdx i₂ j₂)) =
        R.mul (D.S i₁ i₂) (E.S j₁ j₂))
    (i : Fin D.rank) (j : Fin E.rank) :
    C.dInv (castIdx hrank (pairIdx i j)) = R.mul (D.dInv i) (E.dInv j) := by
  apply ring_inv_unique R (C.d_mul_dInv (castIdx hrank (pairIdx i j)))
  have hq := deligne_qdim hrank hS i j
  dsimp [qdim] at hq
  rw [hq, ring_mul_four, D.d_mul_dInv, E.d_mul_dInv, R.one_mul]

private theorem deligne_thetaInv {R : CRing} {C D E : ModularDatum R}
    (hrank : C.rank = D.rank * E.rank)
    (hT : ∀ i j, C.theta (castIdx hrank (pairIdx i j)) = R.mul (D.theta i) (E.theta j))
    (i : Fin D.rank) (j : Fin E.rank) :
    C.thetaInv (castIdx hrank (pairIdx i j)) = R.mul (D.thetaInv i) (E.thetaInv j) := by
  apply ring_inv_unique R (C.theta_mul_inv (castIdx hrank (pairIdx i j)))
  rw [hT i j, ring_mul_four, D.theta_mul_inv, E.theta_mul_inv, R.one_mul]

private theorem deligne_DInv {R : CRing} {C D E : ModularDatum R} {ε : R.carrier}
    (hε : R.mul ε ε = R.one) (hD : C.D = R.mul ε (R.mul D.D E.D)) :
    C.DInv = R.mul ε (R.mul D.DInv E.DInv) := by
  apply ring_inv_unique R C.D_mul_DInv
  rw [hD, ring_mul_four, hε, R.one_mul, ring_mul_four, D.D_mul_DInv, E.D_mul_DInv, R.one_mul]

private theorem deligne_gauss_anomaly {R : CRing} {C D E : ModularDatum R} {ε : R.carrier}
    (hε : R.mul ε ε = R.one) (hrank : C.rank = D.rank * E.rank)
    (hD : C.D = R.mul ε (R.mul D.D E.D))
    (hS : ∀ i₁ j₁ i₂ j₂,
      C.S (castIdx hrank (pairIdx i₁ j₁)) (castIdx hrank (pairIdx i₂ j₂)) =
        R.mul (D.S i₁ i₂) (E.S j₁ j₂))
    (hT : ∀ i j, C.theta (castIdx hrank (pairIdx i j)) = R.mul (D.theta i) (E.theta j)) :
    gaussPlus C = R.mul (gaussPlus D) (gaussPlus E) ∧
    gaussMinus C = R.mul (gaussMinus D) (gaussMinus E) ∧
    anomaly C = R.mul ε (R.mul (anomaly D) (anomaly E)) ∧
    anomalyInv C = R.mul ε (R.mul (anomalyInv D) (anomalyInv E)) := by
  have hp : gaussPlus C = R.mul (gaussPlus D) (gaussPlus E) := by
    dsimp [gaussPlus]
    rw [finSum_cast R hrank, finSum_prod R, finSum_mul_finSum]
    exact finSum_congr R (fun i => finSum_congr R (fun j => by
      rw [deligne_qdim hrank hS i j, hT i j, ring_mul_four R (qdim D i) (qdim E j), ring_mul_four]))
  have hm : gaussMinus C = R.mul (gaussMinus D) (gaussMinus E) := by
    dsimp [gaussMinus]
    rw [finSum_cast R hrank, finSum_prod R, finSum_mul_finSum]
    exact finSum_congr R (fun i => finSum_congr R (fun j => by
      rw [deligne_qdim hrank hS i j, deligne_thetaInv hrank hT i j, ring_mul_four R (qdim D i) (qdim E j), ring_mul_four]))
  have hDInv := deligne_DInv hε hD
  have hκ : anomaly C = R.mul ε (R.mul (anomaly D) (anomaly E)) := by
    dsimp [anomaly]
    rw [hp, hDInv, R.mul_comm ε (R.mul D.DInv E.DInv), ← R.mul_assoc, ring_mul_four, R.mul_comm _ ε]
  have hκInv : anomalyInv C = R.mul ε (R.mul (anomalyInv D) (anomalyInv E)) := by
    dsimp [anomalyInv]
    rw [hm, hDInv, R.mul_comm ε (R.mul D.DInv E.DInv), ← R.mul_assoc, ring_mul_four, R.mul_comm _ ε]
  exact ⟨hp, hm, hκ, hκInv⟩

private theorem deligne_verlinde {R : CRing} {C D E : ModularDatum R} {ε : R.carrier}
    (hε : R.mul ε ε = R.one) (hrank : C.rank = D.rank * E.rank)
    (hD : C.D = R.mul ε (R.mul D.D E.D))
    (hS : ∀ i₁ j₁ i₂ j₂,
      C.S (castIdx hrank (pairIdx i₁ j₁)) (castIdx hrank (pairIdx i₂ j₂)) =
        R.mul (D.S i₁ i₂) (E.S j₁ j₂)) :
    ∀ g : Nat, verlindeDim C g = R.mul (verlindeDim D g) (verlindeDim E g)
  | 0 => by dsimp [verlindeDim]; rw [R.one_mul]
  | g' + 1 => by
      dsimp [verlindeDim]
      have hD2 : R.mul C.D C.D = R.mul (R.mul D.D D.D) (R.mul E.D E.D) := by
        rw [hD, ring_mul_four, hε, R.one_mul, ring_mul_four]
      rw [finSum_cast R hrank, finSum_prod R, finSum_mul_finSum]
      exact finSum_congr R (fun i => finSum_congr R (fun j => by
        rw [hD2, deligne_dInv hrank hS i j, powNat_mul R (R.mul D.D D.D) (R.mul E.D E.D) g', powNat_mul R (D.dInv i) (E.dInv j) (2 * g'), ring_mul_four]))

private theorem deligne_sl2GenMat {R : CRing} {C D E : ModularDatum R} {ε : R.carrier}
    (hε : R.mul ε ε = R.one) (hrank : C.rank = D.rank * E.rank)
    (hD : C.D = R.mul ε (R.mul D.D E.D))
    (hS : ∀ i₁ j₁ i₂ j₂,
      C.S (castIdx hrank (pairIdx i₁ j₁)) (castIdx hrank (pairIdx i₂ j₂)) =
        R.mul (D.S i₁ i₂) (E.S j₁ j₂))
    (hT : ∀ i j, C.theta (castIdx hrank (pairIdx i j)) = R.mul (D.theta i) (E.theta j))
    (hDual : ∀ i j, C.dual (castIdx hrank (pairIdx i j)) = castIdx hrank (pairIdx (D.dual i) (E.dual j)))
    (g : SL2Gen) (i₁ i₂ : Fin D.rank) (j₁ j₂ : Fin E.rank) :
    sl2GenMat C g (castIdx hrank (pairIdx i₁ j₁)) (castIdx hrank (pairIdx i₂ j₂)) =
      R.mul (powNat R ε (sCount [g]))
        (R.mul (sl2GenMat D g i₁ i₂) (sl2GenMat E g j₁ j₂)) := by
  have hDInv := deligne_DInv hε hD
  cases g with
  | S =>
      dsimp [sl2GenMat, sCount, powNat]
      rw [R.one_mul, hDInv, hS i₁ j₁ i₂ j₂, R.mul_assoc, ring_mul_four]
  | SInv =>
      dsimp [sl2GenMat, sCount, powNat]
      rw [R.one_mul, hDInv, hDual i₂ j₂, hS i₁ j₁ (D.dual i₂) (E.dual j₂), R.mul_assoc, ring_mul_four]
  | T =>
      dsimp [sl2GenMat, sCount, powNat]
      rw [R.one_mul]
      if h1 : i₁ = i₂ then
        if h2 : j₁ = j₂ then
          subst h1; subst h2
          rw [if_pos rfl, if_pos rfl, if_pos rfl, hT]
        else
          have hne : castIdx hrank (pairIdx i₁ j₁) ≠ castIdx hrank (pairIdx i₂ j₂) := by
            intro h
            have hp := (pairIdx_eq_iff E.rank_pos i₁ i₂ j₁ j₂).mp ((castIdx_eq_iff hrank _ _).mp h)
            exact h2 hp.2
          rw [if_neg hne, if_pos h1, if_neg h2, ring_mul_zero]
      else
        have hne : castIdx hrank (pairIdx i₁ j₁) ≠ castIdx hrank (pairIdx i₂ j₂) := by
          intro h
          have hp := (pairIdx_eq_iff E.rank_pos i₁ i₂ j₁ j₂).mp ((castIdx_eq_iff hrank _ _).mp h)
          exact h1 hp.1
        rw [if_neg hne, if_neg h1, ring_zero_mul]
  | TInv =>
      dsimp [sl2GenMat, sCount, powNat]
      rw [R.one_mul]
      if h1 : i₁ = i₂ then
        if h2 : j₁ = j₂ then
          subst h1; subst h2
          rw [if_pos rfl, if_pos rfl, if_pos rfl, deligne_thetaInv hrank hT]
        else
          have hne : castIdx hrank (pairIdx i₁ j₁) ≠ castIdx hrank (pairIdx i₂ j₂) := by
            intro h
            have hp := (pairIdx_eq_iff E.rank_pos i₁ i₂ j₁ j₂).mp ((castIdx_eq_iff hrank _ _).mp h)
            exact h2 hp.2
          rw [if_neg hne, if_pos h1, if_neg h2, ring_mul_zero]
      else
        have hne : castIdx hrank (pairIdx i₁ j₁) ≠ castIdx hrank (pairIdx i₂ j₂) := by
          intro h
          have hp := (pairIdx_eq_iff E.rank_pos i₁ i₂ j₁ j₂).mp ((castIdx_eq_iff hrank _ _).mp h)
          exact h1 hp.1
        rw [if_neg hne, if_neg h1, ring_zero_mul]

private theorem deligne_sl2Rep {R : CRing} {C D E : ModularDatum R} {ε : R.carrier}
    (hε : R.mul ε ε = R.one) (hrank : C.rank = D.rank * E.rank)
    (hD : C.D = R.mul ε (R.mul D.D E.D))
    (hS : ∀ i₁ j₁ i₂ j₂,
      C.S (castIdx hrank (pairIdx i₁ j₁)) (castIdx hrank (pairIdx i₂ j₂)) =
        R.mul (D.S i₁ i₂) (E.S j₁ j₂))
    (hT : ∀ i j, C.theta (castIdx hrank (pairIdx i j)) = R.mul (D.theta i) (E.theta j))
    (hDual : ∀ i j, C.dual (castIdx hrank (pairIdx i j)) = castIdx hrank (pairIdx (D.dual i) (E.dual j))) :
    ∀ (w : List SL2Gen) (i₁ i₂ : Fin D.rank) (j₁ j₂ : Fin E.rank),
      sl2Rep C w (castIdx hrank (pairIdx i₁ j₁)) (castIdx hrank (pairIdx i₂ j₂)) =
        R.mul (powNat R ε (sCount w))
          (R.mul (sl2Rep D w i₁ i₂) (sl2Rep E w j₁ j₂))
  | [], i₁, i₂, j₁, j₂ => by
      dsimp [sl2Rep, sCount, powNat]
      rw [R.one_mul]
      if h1 : i₁ = i₂ then
        if h2 : j₁ = j₂ then
          subst h1; subst h2
          rw [if_pos rfl, if_pos rfl, if_pos rfl, R.one_mul]
        else
          have hne : castIdx hrank (pairIdx i₁ j₁) ≠ castIdx hrank (pairIdx i₂ j₂) := by
            intro h
            have hp := (pairIdx_eq_iff E.rank_pos i₁ i₂ j₁ j₂).mp ((castIdx_eq_iff hrank _ _).mp h)
            exact h2 hp.2
          rw [if_neg hne, if_pos h1, if_neg h2, ring_mul_zero]
      else
        have hne : castIdx hrank (pairIdx i₁ j₁) ≠ castIdx hrank (pairIdx i₂ j₂) := by
          intro h
          have hp := (pairIdx_eq_iff E.rank_pos i₁ i₂ j₁ j₂).mp ((castIdx_eq_iff hrank _ _).mp h)
          exact h1 hp.1
        rw [if_neg hne, if_neg h1, ring_zero_mul]
  | g :: ws, i₁, i₂, j₁, j₂ => by
      dsimp [sl2Rep, matMul]
      rw [finSum_cast R hrank, finSum_prod R]
      have hsc : sCount (g :: ws) = sCount [g] + sCount ws := by
        cases g <;> dsimp [sCount] <;> omega
      have hcongr :
          finSum R (fun k₁ : Fin D.rank => finSum R (fun k₂ : Fin E.rank =>
            R.mul
              (sl2GenMat C g (castIdx hrank (pairIdx i₁ j₁)) (castIdx hrank (pairIdx k₁ k₂)))
              (sl2Rep C ws (castIdx hrank (pairIdx k₁ k₂)) (castIdx hrank (pairIdx i₂ j₂))))) =
          finSum R (fun k₁ : Fin D.rank => finSum R (fun k₂ : Fin E.rank =>
            R.mul (powNat R ε (sCount (g :: ws)))
              (R.mul (R.mul (sl2GenMat D g i₁ k₁) (sl2Rep D ws k₁ i₂))
                     (R.mul (sl2GenMat E g j₁ k₂) (sl2Rep E ws k₂ j₂))))) :=
        finSum_congr R (fun k₁ => finSum_congr R (fun k₂ => by
          rw [deligne_sl2GenMat hε hrank hD hS hT hDual g i₁ k₁ j₁ k₂,
              deligne_sl2Rep hε hrank hD hS hT hDual ws k₁ i₂ k₂ j₂,
              ring_mul_four, ← powNat_add, ← hsc, ring_mul_four]))
      rw [hcongr]
      have hpull :
          finSum R (fun k₁ : Fin D.rank => finSum R (fun k₂ : Fin E.rank =>
            R.mul (powNat R ε (sCount (g :: ws)))
              (R.mul (R.mul (sl2GenMat D g i₁ k₁) (sl2Rep D ws k₁ i₂))
                     (R.mul (sl2GenMat E g j₁ k₂) (sl2Rep E ws k₂ j₂))))) =
          R.mul (powNat R ε (sCount (g :: ws)))
            (finSum R (fun k₁ : Fin D.rank => finSum R (fun k₂ : Fin E.rank =>
              R.mul (R.mul (sl2GenMat D g i₁ k₁) (sl2Rep D ws k₁ i₂))
                    (R.mul (sl2GenMat E g j₁ k₂) (sl2Rep E ws k₂ j₂))))) := by
        rw [finSum_mul_left]
        exact finSum_congr R (fun k₁ => (finSum_mul_left R _ _).symm)
      rw [hpull, ← finSum_mul_finSum]

private theorem deligne_torusBundleInv {R : CRing} {C D E : ModularDatum R} {ε : R.carrier}
    (hε : R.mul ε ε = R.one) (hrank : C.rank = D.rank * E.rank)
    (hD : C.D = R.mul ε (R.mul D.D E.D))
    (hS : ∀ i₁ j₁ i₂ j₂,
      C.S (castIdx hrank (pairIdx i₁ j₁)) (castIdx hrank (pairIdx i₂ j₂)) =
        R.mul (D.S i₁ i₂) (E.S j₁ j₂))
    (hT : ∀ i j, C.theta (castIdx hrank (pairIdx i j)) = R.mul (D.theta i) (E.theta j))
    (hDual : ∀ i j, C.dual (castIdx hrank (pairIdx i j)) = castIdx hrank (pairIdx (D.dual i) (E.dual j)))
    (w : List SL2Gen) :
    torusBundleInv C w =
      R.mul (powNat R ε (sCount w)) (R.mul (torusBundleInv D w) (torusBundleInv E w)) := by
  dsimp [torusBundleInv, matTrace]
  rw [finSum_cast R hrank, finSum_prod R]
  have hcongr :
      finSum R (fun i : Fin D.rank => finSum R (fun j : Fin E.rank =>
        sl2Rep C w (castIdx hrank (pairIdx i j)) (castIdx hrank (pairIdx i j)))) =
      finSum R (fun i : Fin D.rank => finSum R (fun j : Fin E.rank =>
        R.mul (powNat R ε (sCount w)) (R.mul (sl2Rep D w i i) (sl2Rep E w j j)))) :=
    finSum_congr R (fun i => finSum_congr R (fun j =>
      deligne_sl2Rep hε hrank hD hS hT hDual w i i j j))
  rw [hcongr]
  have hpull :
      finSum R (fun i : Fin D.rank => finSum R (fun j : Fin E.rank =>
        R.mul (powNat R ε (sCount w)) (R.mul (sl2Rep D w i i) (sl2Rep E w j j)))) =
      R.mul (powNat R ε (sCount w))
        (finSum R (fun i : Fin D.rank => finSum R (fun j : Fin E.rank =>
          R.mul (sl2Rep D w i i) (sl2Rep E w j j)))) := by
    rw [finSum_mul_left]
    exact finSum_congr R (fun i => (finSum_mul_left R _ _).symm)
  rw [hpull, ← finSum_mul_finSum]

private theorem colorSum_factor (R : CRing) {n n₁ n₂ : Nat} (hrank : n = n₁ * n₂) :
    ∀ (c : Nat)
      (fD : (Fin c → Fin n₁) → R.carrier)
      (fE : (Fin c → Fin n₂) → R.carrier)
      (fC : (Fin c → Fin n) → R.carrier),
      (∀ (colD : Fin c → Fin n₁) (colE : Fin c → Fin n₂),
        fC (fun a => castIdx hrank (pairIdx (colD a) (colE a))) = R.mul (fD colD) (fE colE)) →
      colorSum R n c fC = R.mul (colorSum R n₁ c fD) (colorSum R n₂ c fE)
  | 0, fD, fE, fC, hf => by
      dsimp [colorSum]
      have h0 : (fun i : Fin 0 => Fin.elim0 i) =
          (fun a : Fin 0 => castIdx hrank (pairIdx (Fin.elim0 a) (Fin.elim0 a))) :=
        funext (fun i => Fin.elim0 i)
      rw [h0]
      exact hf (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  | c + 1, fD, fE, fC, hf => by
      dsimp [colorSum]
      rw [finSum_cast R hrank, finSum_prod R, finSum_mul_finSum]
      apply finSum_congr R
      intro aD
      apply finSum_congr R
      intro aE
      apply colorSum_factor R hrank c
      intro colD colE
      have hext :
          (fun i : Fin (c + 1) =>
            if h : i.val < c then castIdx hrank (pairIdx (colD ⟨i.val, h⟩) (colE ⟨i.val, h⟩))
            else castIdx hrank (pairIdx aD aE)) =
          (fun i : Fin (c + 1) =>
            castIdx hrank (pairIdx
              (if h : i.val < c then colD ⟨i.val, h⟩ else aD)
              (if h : i.val < c then colE ⟨i.val, h⟩ else aE))) := by
        funext i
        split <;> rfl
      rw [hext]
      exact hf
        (fun i : Fin (c + 1) => if h : i.val < c then colD ⟨i.val, h⟩ else aD)
        (fun i : Fin (c + 1) => if h : i.val < c then colE ⟨i.val, h⟩ else aE)

private theorem deligne_wrtInv {R : CRing} {C D E : ModularDatum R} {ε : R.carrier}
    (hε : R.mul ε ε = R.one) (hrank : C.rank = D.rank * E.rank)
    (hD : C.D = R.mul ε (R.mul D.D E.D))
    (hS : ∀ i₁ j₁ i₂ j₂,
      C.S (castIdx hrank (pairIdx i₁ j₁)) (castIdx hrank (pairIdx i₂ j₂)) =
        R.mul (D.S i₁ i₂) (E.S j₁ j₂))
    (hT : ∀ i j, C.theta (castIdx hrank (pairIdx i j)) = R.mul (D.theta i) (E.theta j))
    (c : Nat) (σ : Int)
    (J_D : (Fin c → Fin D.rank) → R.carrier)
    (J_E : (Fin c → Fin E.rank) → R.carrier)
    (J_C : (Fin c → Fin C.rank) → R.carrier)
    (hJ : ∀ (colD : Fin c → Fin D.rank) (colE : Fin c → Fin E.rank),
      J_C (fun a => castIdx hrank (pairIdx (colD a) (colE a))) = R.mul (J_D colD) (J_E colE)) :
    wrtInv C c σ J_C =
      R.mul (powInt R ε ε (-σ - Int.ofNat (c + 1)))
        (R.mul (wrtInv D c σ J_D) (wrtInv E c σ J_E)) := by
  have hga := deligne_gauss_anomaly hε hrank hD hS hT
  have hDInv := deligne_DInv hε hD
  have hsum :
      colorSum R C.rank c (fun col =>
        R.mul (finProd R (fun a : Fin c => qdim C (col a))) (J_C col)) =
      R.mul
        (colorSum R D.rank c (fun col =>
          R.mul (finProd R (fun a : Fin c => qdim D (col a))) (J_D col)))
        (colorSum R E.rank c (fun col =>
          R.mul (finProd R (fun a : Fin c => qdim E (col a))) (J_E col))) := by
    apply colorSum_factor R hrank c
    intro colD colE
    have hp : finProd R (fun a : Fin c => qdim C (castIdx hrank (pairIdx (colD a) (colE a)))) =
        R.mul (finProd R (fun a : Fin c => qdim D (colD a)))
              (finProd R (fun a : Fin c => qdim E (colE a))) := by
      rw [← finProd_mul]
      exact finProd_congr R (fun a => deligne_qdim hrank hS (colD a) (colE a))
    rw [hp, hJ colD colE, ring_mul_four]
  dsimp [wrtInv]
  rw [hga.2.2.2, hga.2.2.1, hDInv, powInt_mul, powInt_mul, powNat_mul, powNat_mul, hsum]
  have hε_exp :
      R.mul (powInt R ε ε σ) (powNat R ε (c + 1)) =
      powInt R ε ε (-σ - Int.ofNat (c + 1)) := by
    have h1 : powNat R ε (c + 1) = powInt R ε ε (Int.ofNat (c + 1)) := rfl
    rw [h1, ← powInt_invol_add R hε σ (Int.ofNat (c + 1)), ← powInt_invol_neg R]
    have h2 : -(σ + Int.ofNat (c + 1)) = -σ - Int.ofNat (c + 1) := by omega
    rw [h2]
  rw [ring_mul_four (R := R) (powInt R ε ε σ) _ (powNat R ε (c + 1)) _,
      hε_exp, R.mul_assoc]
  apply congrArg (R.mul _)
  rw [ring_mul_four R (powInt R (anomalyInv D) (anomaly D) σ), ring_mul_four]

private theorem deligne_lensSpaceInv {R : CRing} {C D E : ModularDatum R} {ε : R.carrier}
    (hε : R.mul ε ε = R.one) (hrank : C.rank = D.rank * E.rank)
    (hD : C.D = R.mul ε (R.mul D.D E.D))
    (hS : ∀ i₁ j₁ i₂ j₂,
      C.S (castIdx hrank (pairIdx i₁ j₁)) (castIdx hrank (pairIdx i₂ j₂)) =
        R.mul (D.S i₁ i₂) (E.S j₁ j₂))
    (hT : ∀ i j, C.theta (castIdx hrank (pairIdx i j)) = R.mul (D.theta i) (E.theta j))
    (p σ : Int) :
    lensSpaceInv C p σ =
      R.mul (powInt R ε ε (-σ - 2))
        (R.mul (lensSpaceInv D p σ) (lensSpaceInv E p σ)) := by
  dsimp [lensSpaceInv]
  exact deligne_wrtInv hε hrank hD hS hT 1 σ _ _ _ (fun colD colE => by
    dsimp only
    rw [deligne_qdim hrank hS (colD 0) (colE 0),
        hT (colD 0) (colE 0),
        deligne_thetaInv hrank hT (colD 0) (colE 0),
        powInt_mul, ring_mul_four])

private theorem transparent_eq_zero {R : CRing} (M : ModularDatum R) (i : Fin M.rank)
    (htrans : ∀ j : Fin M.rank, M.S j i = R.mul (qdim M j) (qdim M i)) :
    i = ⟨0, M.rank_pos⟩ := by
  if hi : i = ⟨0, M.rank_pos⟩ then
    exact hi
  else
    have hdual_ne : M.dual i ≠ ⟨0, M.rank_pos⟩ := by
      intro h
      apply hi
      calc i = M.dual (M.dual i) := (M.dual_invol i).symm
        _ = M.dual ⟨0, M.rank_pos⟩ := by rw [h]
        _ = ⟨0, M.rank_pos⟩ := M.dual_zero
    have hsum1 : finSum R (fun k => R.mul (M.S ⟨0, M.rank_pos⟩ k) (M.S k (M.dual (M.dual i)))) =
        R.zero := by
      rw [M.S_modularity ⟨0, M.rank_pos⟩ (M.dual i)]
      have hne : (⟨0, M.rank_pos⟩ : Fin M.rank) ≠ M.dual i := fun h => hdual_ne h.symm
      rw [if_neg hne]
    have hsum2 : finSum R (fun k => R.mul (M.S ⟨0, M.rank_pos⟩ k) (M.S k i)) =
        R.mul (R.mul M.D M.D) (qdim M i) := by
      have hcongr :
          finSum R (fun k => R.mul (M.S ⟨0, M.rank_pos⟩ k) (M.S k i)) =
          finSum R (fun k => R.mul (R.mul (M.S ⟨0, M.rank_pos⟩ k) (M.S ⟨0, M.rank_pos⟩ k)) (qdim M i)) :=
        finSum_congr R (fun k => by rw [htrans k, qdim, ← R.mul_assoc])
      rw [hcongr, ← finSum_mul_right, ← M.D_sq]
    rw [M.dual_invol] at hsum1
    have hzero : R.mul (R.mul M.D M.D) (qdim M i) = R.zero := by rw [← hsum2, hsum1]
    have h1 : R.mul (R.mul M.D M.D) (R.mul (qdim M i) (M.dInv i)) = R.zero := by
      rw [← R.mul_assoc, hzero, ring_zero_mul]
    rw [qdim, M.d_mul_dInv, ring_mul_one] at h1
    have h2 : R.mul (R.mul M.D M.D) (R.mul M.DInv M.DInv) = R.zero := by
      rw [h1, ring_zero_mul]
    rw [ring_mul_four, M.D_mul_DInv, R.one_mul] at h2
    exact absurd h2 R.one_ne_zero

private theorem deligne_muger {R : CRing} {C D E : ModularDatum R}
    (hrank : C.rank = D.rank * E.rank)
    (hS : ∀ i₁ j₁ i₂ j₂,
      C.S (castIdx hrank (pairIdx i₁ j₁)) (castIdx hrank (pairIdx i₂ j₂)) =
        R.mul (D.S i₁ i₂) (E.S j₁ j₂)) :
    (∀ i j,
      inMugerCentralizer C
        (fun x => ∃ i' : Fin D.rank, x = castIdx hrank (pairIdx i' ⟨0, E.rank_pos⟩))
        (castIdx hrank (pairIdx i j)) ↔ i = ⟨0, D.rank_pos⟩) ∧
    (∀ i j,
      inMugerCentralizer C
        (fun x => ∃ j' : Fin E.rank, x = castIdx hrank (pairIdx ⟨0, D.rank_pos⟩ j'))
        (castIdx hrank (pairIdx i j)) ↔ j = ⟨0, E.rank_pos⟩) := by
  constructor
  · intro i j
    constructor
    · intro hM
      apply transparent_eq_zero D i
      intro i'
      have h := hM (castIdx hrank (pairIdx i' ⟨0, E.rank_pos⟩)) ⟨i', rfl⟩
      rw [hS i' ⟨0, E.rank_pos⟩ i j, deligne_qdim hrank hS i' ⟨0, E.rank_pos⟩,
          deligne_qdim hrank hS i j] at h
      dsimp [qdim] at h
      rw [E.S_zero_zero, ring_mul_one, ← R.mul_assoc] at h
      exact ring_cancel_right R (E.d_mul_dInv j) h
    · intro hi x hx
      rcases hx with ⟨i', rfl⟩
      subst hi
      rw [hS i' ⟨0, E.rank_pos⟩ ⟨0, D.rank_pos⟩ j,
          deligne_qdim hrank hS i' ⟨0, E.rank_pos⟩,
          deligne_qdim hrank hS ⟨0, D.rank_pos⟩ j]
      dsimp [qdim]
      rw [D.S_symm i' ⟨0, D.rank_pos⟩, D.S_zero_zero, E.S_zero_zero, ring_mul_one, R.one_mul]
  · intro i j
    constructor
    · intro hM
      apply transparent_eq_zero E j
      intro j'
      have h := hM (castIdx hrank (pairIdx ⟨0, D.rank_pos⟩ j')) ⟨j', rfl⟩
      rw [hS ⟨0, D.rank_pos⟩ j' i j, deligne_qdim hrank hS ⟨0, D.rank_pos⟩ j',
          deligne_qdim hrank hS i j] at h
      dsimp [qdim] at h
      rw [D.S_zero_zero, R.one_mul, R.mul_comm (E.S ⟨0, E.rank_pos⟩ j') _,
          R.mul_assoc, R.mul_comm (E.S ⟨0, E.rank_pos⟩ j) (E.S ⟨0, E.rank_pos⟩ j')] at h
      rw [R.mul_comm (D.S ⟨0, D.rank_pos⟩ i) (E.S j' j),
          R.mul_comm (D.S ⟨0, D.rank_pos⟩ i) (R.mul (E.S ⟨0, E.rank_pos⟩ j') (E.S ⟨0, E.rank_pos⟩ j))] at h
      exact ring_cancel_right R (D.d_mul_dInv i) h
    · intro hj x hx
      rcases hx with ⟨j', rfl⟩
      subst hj
      rw [hS ⟨0, D.rank_pos⟩ j' i ⟨0, E.rank_pos⟩,
          deligne_qdim hrank hS ⟨0, D.rank_pos⟩ j',
          deligne_qdim hrank hS i ⟨0, E.rank_pos⟩]
      dsimp [qdim]
      rw [E.S_symm j' ⟨0, E.rank_pos⟩, D.S_zero_zero, E.S_zero_zero, R.one_mul, ring_mul_one, R.mul_comm]

private theorem part2_factorization (R : CRing) (C D E : ModularDatum R) (ε : R.carrier)
    (h : IsDeligneProduct C D E ε) :
    (gaussPlus C = R.mul (gaussPlus D) (gaussPlus E) ∧
     gaussMinus C = R.mul (gaussMinus D) (gaussMinus E) ∧
     anomaly C = R.mul ε (R.mul (anomaly D) (anomaly E))) ∧
    (∀ g : Nat, verlindeDim C g = R.mul (verlindeDim D g) (verlindeDim E g)) ∧
    (∀ w : List SL2Gen,
      torusBundleInv C w =
        R.mul (powNat R ε (sCount w)) (R.mul (torusBundleInv D w) (torusBundleInv E w))) ∧
    ((∀ (c : Nat) (σ : Int) (hrank : C.rank = D.rank * E.rank)
        (J_D : (Fin c → Fin D.rank) → R.carrier)
        (J_E : (Fin c → Fin E.rank) → R.carrier)
        (J_C : (Fin c → Fin C.rank) → R.carrier),
        (∀ (colD : Fin c → Fin D.rank) (colE : Fin c → Fin E.rank),
          J_C (fun a => castIdx hrank (pairIdx (colD a) (colE a))) =
            R.mul (J_D colD) (J_E colE)) →
        wrtInv C c σ J_C =
          R.mul (powInt R ε ε (-σ - Int.ofNat (c + 1)))
            (R.mul (wrtInv D c σ J_D) (wrtInv E c σ J_E))) ∧
     (∀ (p σ : Int),
        lensSpaceInv C p σ =
          R.mul (powInt R ε ε (-σ - 2))
            (R.mul (lensSpaceInv D p σ) (lensSpaceInv E p σ)))) ∧
    (∀ hrank : C.rank = D.rank * E.rank,
      (∀ i j,
        inMugerCentralizer C
          (fun x => ∃ i' : Fin D.rank, x = castIdx hrank (pairIdx i' ⟨0, E.rank_pos⟩))
          (castIdx hrank (pairIdx i j)) ↔ i = ⟨0, D.rank_pos⟩) ∧
      (∀ i j,
        inMugerCentralizer C
          (fun x => ∃ j' : Fin E.rank, x = castIdx hrank (pairIdx ⟨0, D.rank_pos⟩ j'))
          (castIdx hrank (pairIdx i j)) ↔ j = ⟨0, E.rank_pos⟩)) := by
  rcases h with ⟨hε, hrank, hD, hS, hT, hDual⟩
  have hga := deligne_gauss_anomaly hε hrank hD hS hT
  refine ⟨⟨hga.1, hga.2.1, hga.2.2.1⟩,
          deligne_verlinde hε hrank hD hS,
          deligne_torusBundleInv hε hrank hD hS hT hDual,
          ⟨fun c σ hrank' J_D J_E J_C hJ => deligne_wrtInv hε hrank' hD hS hT c σ J_D J_E J_C hJ,
           deligne_lensSpaceInv hε hrank hD hS hT⟩,
          fun hrank' => deligne_muger hrank' hS⟩

/-! ## Section 5: Part 3 — Converse Reconstruction Uniqueness -/

private theorem part3_converse (R : CRing) (C₁ C₂ D E : ModularDatum R) (ε : R.carrier)
    (h1 : IsDeligneProduct C₁ D E ε) (h2 : IsDeligneProduct C₂ D E ε) :
    gaussPlus C₁ = gaussPlus C₂ ∧
    gaussMinus C₁ = gaussMinus C₂ ∧
    anomaly C₁ = anomaly C₂ ∧
    (∀ g : Nat, verlindeDim C₁ g = verlindeDim C₂ g) ∧
    (∀ w : List SL2Gen, torusBundleInv C₁ w = torusBundleInv C₂ w) ∧
    (∀ p σ : Int, lensSpaceInv C₁ p σ = lensSpaceInv C₂ p σ) := by
  have f1 := part2_factorization R C₁ D E ε h1
  have f2 := part2_factorization R C₂ D E ε h2
  refine ⟨f1.1.1.trans f2.1.1.symm,
          f1.1.2.1.trans f2.1.2.1.symm,
          f1.1.2.2.trans f2.1.2.2.symm,
          fun g => (f1.2.1 g).trans (f2.2.1 g).symm,
          fun w => (f1.2.2.1 w).trans (f2.2.2.1 w).symm,
          fun p σ => (f1.2.2.2.1.2 p σ).trans (f2.2.2.2.1.2 p σ).symm⟩

/-! ## Section 6: Part 4 — Concrete Realization over `Q` (Toric Code ⊠ Three-Fermion) -/

/-- Shared 4×4 `S`-matrix of the Toric Code `Z(Vec_{Z/2})` and Three-Fermion `SO(8)_1` categories. -/
private def sMat4 (i j : Fin 4) : Rat :=
  match i.val, j.val with
  | 0, _ => 1
  | _, 0 => 1
  | 1, 1 => 1
  | 1, _ => -1
  | 2, 2 => 1
  | 2, _ => -1
  | 3, 3 => 1
  | _, _ => -1

/-- Toric Code modular datum `T = Z(Vec_{Z/2})` over `ratCRing`: `rank = 4`, `D = 2`, `κ = 1`. -/
private def toricCodeDatum : ModularDatum ratCRing where
  rank := 4
  rank_pos := by decide
  dual := fun i => i
  dual_zero := rfl
  dual_invol := fun _ => rfl
  S := sMat4
  S_symm := by decide +kernel
  S_zero_zero := rfl
  S_dual := fun _ _ => rfl
  dInv := fun _ => 1
  d_mul_dInv := by decide +kernel
  theta := fun i => if i.val = 3 then -1 else 1
  thetaInv := fun i => if i.val = 3 then -1 else 1
  theta_zero := rfl
  theta_dual := fun _ => rfl
  theta_mul_inv := by decide +kernel
  D := 2
  DInv := (1 : Rat) / 2
  D_mul_DInv := by decide +kernel
  D_sq := by decide +kernel
  S_modularity := by decide +kernel
  gauss_prod := by decide +kernel

/-- Three-Fermion modular datum `F = SO(8)_1` over `ratCRing`: `rank = 4`, `D = 2`, `κ = -1`. -/
private def threeFermionDatum : ModularDatum ratCRing where
  rank := 4
  rank_pos := by decide
  dual := fun i => i
  dual_zero := rfl
  dual_invol := fun _ => rfl
  S := sMat4
  S_symm := by decide +kernel
  S_zero_zero := rfl
  S_dual := fun _ _ => rfl
  dInv := fun _ => 1
  d_mul_dInv := by decide +kernel
  theta := fun i => if i.val = 0 then 1 else -1
  thetaInv := fun i => if i.val = 0 then 1 else -1
  theta_zero := rfl
  theta_dual := fun _ => rfl
  theta_mul_inv := by decide +kernel
  D := 2
  DInv := (1 : Rat) / 2
  D_mul_DInv := by decide +kernel
  D_sq := by decide +kernel
  S_modularity := by decide +kernel
  gauss_prod := by decide +kernel

private theorem powNat_one_rat : ∀ n : Nat, powNat ratCRing 1 n = 1
  | 0 => rfl
  | n + 1 => by dsimp [powNat]; rw [powNat_one_rat n]; decide +kernel

private theorem verlinde_rank4_unit (M : ModularDatum ratCRing)
    (hr : M.rank = 4) (hD : M.D = 2) (hd : ∀ i : Fin M.rank, M.dInv i = 1) :
    ∀ g : Nat, verlindeDim M g = powNat ratCRing 4 g
  | 0 => rfl
  | g' + 1 => by
      dsimp [verlindeDim]
      rw [finSum_cast ratCRing hr]
      have hcongr :
          finSum ratCRing (fun i : Fin 4 =>
            ratCRing.mul (powNat ratCRing (ratCRing.mul M.D M.D) g')
              (powNat ratCRing (M.dInv (castIdx hr i)) (2 * g'))) =
          finSum ratCRing (fun _ : Fin 4 => powNat ratCRing 4 g') :=
        finSum_congr ratCRing (fun i => by
          rw [hD, hd (castIdx hr i), powNat_one_rat (2 * g')]
          have h4 : ratCRing.mul 2 2 = 4 := by decide +kernel
          rw [h4, ring_mul_one ratCRing])
      rw [hcongr]
      dsimp [finSum, powNat]
      have h4sum : ∀ x : Rat, (((0 + x) + x) + x) + x = x * 4 := by
        intro x
        have h1 : (0 : Rat) + x = x := Rat.zero_add x
        rw [h1]
        have h2 : x + x = x * 2 := by
          have : (2 : Rat) = 1 + 1 := by decide +kernel
          rw [this, Rat.mul_add, Rat.mul_one]
        have h3 : (x + x) + x = x * 3 := by
          have : (3 : Rat) = 2 + 1 := by decide +kernel
          rw [h2, this, Rat.mul_add, Rat.mul_one]
        have h4 : (4 : Rat) = 3 + 1 := by decide +kernel
        rw [h3, h4, Rat.mul_add, Rat.mul_one]
      exact h4sum (powNat ratCRing 4 g')

private theorem part4_concrete_rat :
    ∃ (T F C C' : ModularDatum ratCRing),
      T.rank = 4 ∧ F.rank = 4 ∧ C.rank = 16 ∧ C'.rank = 16 ∧
      IsDeligneProduct C T F 1 ∧
      IsDeligneProduct C' T F (-1) ∧
      anomaly T = 1 ∧ anomaly F = -1 ∧
      anomaly C = -1 ∧ anomaly C' = 1 ∧
      anomaly C ≠ anomaly C' ∧
      C.DInv = (1 : Rat) / 4 ∧ C'.DInv = -(1 : Rat) / 4 ∧
      lensSpaceInv T 2 1 = 1 ∧
      lensSpaceInv F 2 1 = -1 ∧
      lensSpaceInv C 2 1 = -1 ∧
      (∀ g : Nat,
        verlindeDim T g = powNat ratCRing 4 g ∧
        verlindeDim F g = powNat ratCRing 4 g ∧
        verlindeDim C g = powNat ratCRing 16 g) := by
  have h1 : ratCRing.mul 1 1 = ratCRing.one := by decide +kernel
  have hm1 : ratCRing.mul (-1) (-1) = ratCRing.one := by decide +kernel
  let C := deligneProd toricCodeDatum threeFermionDatum 1 h1
  let C' := deligneProd toricCodeDatum threeFermionDatum (-1) hm1
  have hC : IsDeligneProduct C toricCodeDatum threeFermionDatum 1 :=
    deligneProd_isDeligne toricCodeDatum threeFermionDatum 1 h1
  have hC' : IsDeligneProduct C' toricCodeDatum threeFermionDatum (-1) :=
    deligneProd_isDeligne toricCodeDatum threeFermionDatum (-1) hm1
  have hT_anom : anomaly toricCodeDatum = 1 := by decide +kernel
  have hF_anom : anomaly threeFermionDatum = -1 := by decide +kernel
  have hC_fac := part2_factorization ratCRing C toricCodeDatum threeFermionDatum 1 hC
  have hC'_fac := part2_factorization ratCRing C' toricCodeDatum threeFermionDatum (-1) hC'
  have hC_anom : anomaly C = -1 := by
    rw [hC_fac.1.2.2, hT_anom, hF_anom]; decide +kernel
  have hC'_anom : anomaly C' = 1 := by
    rw [hC'_fac.1.2.2, hT_anom, hF_anom]; decide +kernel
  have hT_lens : lensSpaceInv toricCodeDatum 2 1 = 1 := by decide +kernel
  have hF_lens : lensSpaceInv threeFermionDatum 2 1 = -1 := by decide +kernel
  have hC_lens : lensSpaceInv C 2 1 = -1 := by
    rw [hC_fac.2.2.2.1.2 2 1, hT_lens, hF_lens]; decide +kernel
  have hT_ver : ∀ g, verlindeDim toricCodeDatum g = powNat ratCRing 4 g :=
    verlinde_rank4_unit toricCodeDatum rfl rfl (fun _ => rfl)
  have hF_ver : ∀ g, verlindeDim threeFermionDatum g = powNat ratCRing 4 g :=
    verlinde_rank4_unit threeFermionDatum rfl rfl (fun _ => rfl)
  refine ⟨toricCodeDatum, threeFermionDatum, C, C',
          rfl, rfl, rfl, rfl, hC, hC',
          hT_anom, hF_anom, hC_anom, hC'_anom,
          by rw [hC_anom, hC'_anom]; decide +kernel,
          by dsimp [C, deligneProd, toricCodeDatum, threeFermionDatum]; decide +kernel,
          by dsimp [C', deligneProd, toricCodeDatum, threeFermionDatum]; decide +kernel,
          hT_lens, hF_lens, hC_lens, ?_⟩
  intro g
  refine ⟨hT_ver g, hF_ver g, ?_⟩
  rw [hC_fac.2.1 g, hT_ver g, hF_ver g, ← powNat_mul]
  have h16 : ratCRing.mul 4 4 = 16 := by decide +kernel
  rw [h16]

/-! ## Final Solution -/

theorem OMA.solution : type_of% @OMA.S_mo_414876.main :=
  ⟨part1_deligne_exists, part2_factorization, part3_converse, part4_concrete_rat⟩
