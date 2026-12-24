import OMAStatements.S_mo_431160
import Mathlib.Init

open OMA.S_mo_431160

namespace OMA.P_mo_431160

/-!
# Proof of MathOverflow 431160 (Concrete polynomial quotient ring, residue duality,
  Euler trace formula, and Z[sqrt(-5)] Dedekind witness)

Pure `Mathlib.Init`, zero `Classical.choice`.
-/

-- ============================================================================
-- Section 1: Basic commutative ring & sumFin lemmas
-- ============================================================================

private theorem cr_add_right_neg (CR : CommRingData) (a : CR.R) :
    CR.add a (CR.neg a) = CR.zero := by
  rw [CR.add_comm, CR.add_left_neg]

private theorem cr_neg_zero (CR : CommRingData) : CR.neg CR.zero = CR.zero := by
  calc CR.neg CR.zero = CR.add (CR.neg CR.zero) CR.zero := (CR.add_zero _).symm
    _ = CR.zero := CR.add_left_neg CR.zero

private theorem cr_add_neg_cancel_right (CR : CommRingData) (a b : CR.R) :
    CR.add (CR.add a b) (CR.neg b) = a := by
  rw [CR.add_assoc, cr_add_right_neg, CR.add_zero]

private theorem cr_add_neg_cancel_left (CR : CommRingData) (a b : CR.R) :
    CR.add (CR.add a (CR.neg b)) b = a := by
  rw [CR.add_assoc, CR.add_left_neg, CR.add_zero]

private theorem cr_right_distrib (CR : CommRingData) (a b c : CR.R) :
    CR.mul (CR.add a b) c = CR.add (CR.mul a c) (CR.mul b c) := by
  rw [CR.mul_comm, CR.left_distrib, CR.mul_comm c a, CR.mul_comm c b]

private theorem cr_mul_neg (CR : CommRingData) (a b : CR.R) :
    CR.mul a (CR.neg b) = CR.neg (CR.mul a b) := by
  have h : CR.add (CR.mul a (CR.neg b)) (CR.mul a b) = CR.zero := by
    rw [← CR.left_distrib, CR.add_left_neg, CR.mul_zero]
  calc CR.mul a (CR.neg b)
      = CR.add (CR.mul a (CR.neg b)) CR.zero := (CR.add_zero _).symm
    _ = CR.add (CR.mul a (CR.neg b)) (CR.add (CR.mul a b) (CR.neg (CR.mul a b))) := by
        rw [cr_add_right_neg]
    _ = CR.add (CR.add (CR.mul a (CR.neg b)) (CR.mul a b)) (CR.neg (CR.mul a b)) :=
        (CR.add_assoc _ _ _).symm
    _ = CR.add CR.zero (CR.neg (CR.mul a b)) := by rw [h]
    _ = CR.neg (CR.mul a b) := CR.zero_add _

private theorem cr_neg_mul (CR : CommRingData) (a b : CR.R) :
    CR.mul (CR.neg a) b = CR.neg (CR.mul a b) := by
  rw [CR.mul_comm, cr_mul_neg, CR.mul_comm]

private theorem cr_neg_add (CR : CommRingData) (a b : CR.R) :
    CR.neg (CR.add a b) = CR.add (CR.neg a) (CR.neg b) := by
  have h : CR.add (CR.add (CR.neg a) (CR.neg b)) (CR.add a b) = CR.zero := by
    calc CR.add (CR.add (CR.neg a) (CR.neg b)) (CR.add a b)
        = CR.add (CR.neg a) (CR.add (CR.neg b) (CR.add a b)) := CR.add_assoc _ _ _
      _ = CR.add (CR.neg a) (CR.add (CR.neg b) (CR.add b a)) := by rw [CR.add_comm a b]
      _ = CR.add (CR.neg a) (CR.add (CR.add (CR.neg b) b) a) := by rw [CR.add_assoc]
      _ = CR.add (CR.neg a) (CR.add CR.zero a) := by rw [CR.add_left_neg]
      _ = CR.add (CR.neg a) a := by rw [CR.zero_add]
      _ = CR.zero := CR.add_left_neg a
  calc CR.neg (CR.add a b)
      = CR.add CR.zero (CR.neg (CR.add a b)) := (CR.zero_add _).symm
    _ = CR.add (CR.add (CR.add (CR.neg a) (CR.neg b)) (CR.add a b)) (CR.neg (CR.add a b)) := by
        rw [h]
    _ = CR.add (CR.neg a) (CR.neg b) := cr_add_neg_cancel_right CR _ _

private theorem cr_neg_neg (CR : CommRingData) (a : CR.R) :
    CR.neg (CR.neg a) = a := by
  calc CR.neg (CR.neg a)
      = CR.add (CR.neg (CR.neg a)) CR.zero := (CR.add_zero _).symm
    _ = CR.add (CR.neg (CR.neg a)) (CR.add (CR.neg a) a) := by rw [CR.add_left_neg]
    _ = CR.add (CR.add (CR.neg (CR.neg a)) (CR.neg a)) a := (CR.add_assoc _ _ _).symm
    _ = CR.add CR.zero a := by rw [CR.add_left_neg]
    _ = a := CR.zero_add a

private theorem sumFin_congr (CR : CommRingData) :
    ∀ (k : Nat) (g1 g2 : Fin k → CR.R),
      (∀ i : Fin k, g1 i = g2 i) → sumFin CR k g1 = sumFin CR k g2
  | 0, _, _, _ => rfl
  | k + 1, g1, g2, h => by
      unfold sumFin
      rw [sumFin_congr CR k _ _ (fun i => h ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩),
          h ⟨k, Nat.lt_succ_self k⟩]

private theorem sumFin_cast (CR : CommRingData) {k1 k2 : Nat} (hk : k1 = k2)
    (g1 : Fin k1 → CR.R) (g2 : Fin k2 → CR.R)
    (h : ∀ (i : Nat) (h1 : i < k1) (h2 : i < k2), g1 ⟨i, h1⟩ = g2 ⟨i, h2⟩) :
    sumFin CR k1 g1 = sumFin CR k2 g2 := by
  subst hk
  exact sumFin_congr CR k1 g1 g2 (fun i => h i.1 i.2 i.2)

private theorem sumFin_eq_zero (CR : CommRingData) :
    ∀ (k : Nat) (g : Fin k → CR.R),
      (∀ i : Fin k, g i = CR.zero) → sumFin CR k g = CR.zero
  | 0, _, _ => rfl
  | k + 1, g, h => by
      unfold sumFin
      rw [sumFin_eq_zero CR k _ (fun i => h ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩),
          h ⟨k, Nat.lt_succ_self k⟩, CR.zero_add]

private theorem sumFin_one (CR : CommRingData) (g : Fin 1 → CR.R) :
    sumFin CR 1 g = g ⟨0, by decide⟩ :=
  CR.zero_add _

private theorem sumFin_two (CR : CommRingData) (g : Fin 2 → CR.R) :
    sumFin CR 2 g = CR.add (g ⟨0, by decide⟩) (g ⟨1, by decide⟩) := by
  unfold sumFin
  rw [sumFin_one]

private theorem sumFin_three (CR : CommRingData) (g : Fin 3 → CR.R) :
    sumFin CR 3 g = CR.add (CR.add (g ⟨0, by decide⟩) (g ⟨1, by decide⟩)) (g ⟨2, by decide⟩) := by
  unfold sumFin
  rw [sumFin_two]

private theorem sumFin_split_zero_prefix (CR : CommRingData) :
    ∀ (n p : Nat) (hp : p < n) (g : Fin n → CR.R),
      (∀ i : Fin n, i.1 < p → g i = CR.zero) →
      sumFin CR n g =
        CR.add (g ⟨p, hp⟩)
          (sumFin CR (n - 1 - p) (fun r => g ⟨p + 1 + r.1, by omega⟩))
  | 0, _, hp, _, _ => False.elim (Nat.not_lt_zero _ hp)
  | d + 1, p, hp, g, hZero => by
      by_cases hpd : p = d
      · subst hpd
        have hSub : p + 1 - 1 - p = 0 := by omega
        change CR.add (sumFin CR p (fun i => g ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self p)⟩))
            (g ⟨p, hp⟩) = _
        have hPref : sumFin CR p (fun i => g ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self p)⟩) =
            CR.zero :=
          sumFin_eq_zero CR p _ (fun i => hZero ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self p)⟩ i.2)
        have hTail0 :
            sumFin CR (p + 1 - 1 - p) (fun r => g ⟨p + 1 + r.1, by omega⟩) = CR.zero := by
          rw [sumFin_cast CR hSub _ (fun _ => CR.zero) (fun _ _ h2 => False.elim (Nat.not_lt_zero _ h2))]
          rfl
        rw [hPref, CR.zero_add, hTail0, CR.add_zero]
      · have hlt : p < d := by omega
        have hStep : d + 1 - 1 - p = (d - 1 - p) + 1 := by omega
        let g' : Fin d → CR.R := fun i => g ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self d)⟩
        have hIH := sumFin_split_zero_prefix CR d p hlt g'
          (fun i hi => hZero ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self d)⟩ hi)
        change CR.add (sumFin CR d g') (g ⟨d, Nat.lt_succ_self d⟩) = _
        rw [hIH, CR.add_assoc]
        apply congrArg (CR.add (g ⟨p, hp⟩))
        have hTail :
            sumFin CR (d + 1 - 1 - p) (fun r => g ⟨p + 1 + r.1, by omega⟩) =
            CR.add
              (sumFin CR (d - 1 - p) (fun r => g ⟨p + 1 + r.1, by omega⟩))
              (g ⟨d, Nat.lt_succ_self d⟩) := by
          rw [sumFin_cast CR hStep _ (fun r => g ⟨p + 1 + r.1, by omega⟩) (fun _ _ _ => rfl)]
          change CR.add
            (sumFin CR (d - 1 - p) (fun r => g ⟨p + 1 + r.1, by omega⟩))
            (g ⟨p + 1 + (d - 1 - p), by omega⟩) = _
          apply congrArg (CR.add (sumFin CR (d - 1 - p) (fun r => g ⟨p + 1 + r.1, by omega⟩)))
          exact congrArg g (Fin.ext (show p + 1 + (d - 1 - p) = d by omega))
        rw [hTail]

-- ============================================================================
-- Section 2: Exactness and splitting of 0 -> R^m -> R[x]/(f) -> R -> 0
-- ============================================================================

private theorem exact_pushforward_seq (CR : CommRingData) (m : Nat) :
    (∀ g1 g2 : Fin m → CR.R, inclReg CR m g1 = inclReg CR m g2 → g1 = g2) ∧
    (∀ r : CR.R, ∃ h : QuotRingVec CR m, resInf CR m h = r) ∧
    (∀ h : QuotRingVec CR m, resInf CR m h = CR.zero ↔ ∃ g : Fin m → CR.R, inclReg CR m g = h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g1 g2 hEq
    funext i
    have hi := congrFun hEq ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self m)⟩
    unfold inclReg at hi
    simp only [i.2, dite_true] at hi
    exact hi
  · intro r
    exact ⟨fun _ => r, rfl⟩
  · intro h
    constructor
    · intro hRes
      refine ⟨fun i => h ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self m)⟩, ?_⟩
      funext i
      unfold inclReg
      by_cases hi : i.1 < m
      · simp only [hi, dite_true]
      · simp only [hi, dite_false]
        have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.1 = m by omega)
        rw [him]
        exact hRes.symm
    · rintro ⟨g, rfl⟩
      unfold resInf inclReg
      have hNot : ¬ (m < m) := Nat.lt_irrefl m
      simp only [hNot, dite_false]

-- ============================================================================
-- Section 3: Unimodularity of residue pairing & rank-1 freeness of omega_{Z/S}
-- ============================================================================

private theorem mulX_basis_lt {CR : CommRingData} {m : Nat} (f : MonicPoly CR m)
    (k : Nat) (hk : k < m) :
    mulX f (basisVec CR m ⟨k, Nat.lt_trans hk (Nat.lt_succ_self m)⟩) =
      basisVec CR m ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
  funext i
  unfold mulX basisVec
  have hkm : ¬ (m = k) := by omega
  simp only [hkm, ite_false, CR.zero_mul, cr_neg_zero]
  by_cases hi0 : i.1 = 0
  · simp only [hi0, dite_true]
    have h0ne : ¬ (0 = k + 1) := by omega
    simp only [h0ne, ite_false]
  · simp only [hi0, dite_false, CR.add_zero]
    by_cases hik : i.1 - 1 = k
    · have hik' : i.1 = k + 1 := by omega
      rw [if_pos hik, if_pos hik']
    · have hik' : ¬ (i.1 = k + 1) := by omega
      rw [if_neg hik, if_neg hik']

private theorem mulXPow_basis_add {CR : CommRingData} {m : Nat} (f : MonicPoly CR m)
    (j : Nat) :
    ∀ (r : Nat) (hjr : j + r ≤ m),
      mulXPow f r (basisVec CR m ⟨j, by omega⟩) = basisVec CR m ⟨j + r, by omega⟩
  | 0, _ => rfl
  | r + 1, hjr => by
      unfold mulXPow
      rw [mulXPow_basis_add f j r (by omega)]
      exact mulX_basis_lt f (j + r) (by omega)

private def gram {CR : CommRingData} {m : Nat} (f : MonicPoly CR m)
    (i j : Fin (m + 1)) : CR.R :=
  mulXPow f i.1 (basisVec CR m j) ⟨m, Nat.lt_succ_self m⟩

private theorem gram_lt {CR : CommRingData} {m : Nat} (f : MonicPoly CR m)
    {i j : Fin (m + 1)} (h : i.1 + j.1 < m) :
    gram f i j = CR.zero := by
  unfold gram
  have hj : j = ⟨j.1, by omega⟩ := rfl
  rw [hj, mulXPow_basis_add f j.1 i.1 (by omega)]
  unfold basisVec
  have hne : ¬ (m = j.1 + i.1) := by omega
  simp only [hne, ite_false]

private theorem gram_eq {CR : CommRingData} {m : Nat} (f : MonicPoly CR m)
    {i j : Fin (m + 1)} (h : i.1 + j.1 = m) :
    gram f i j = CR.one := by
  unfold gram
  have hj : j = ⟨j.1, by omega⟩ := rfl
  rw [hj, mulXPow_basis_add f j.1 i.1 (by omega)]
  unfold basisVec
  have heq : m = j.1 + i.1 := by omega
  simp only [heq, ite_true]

private theorem dualMap_expand {CR : CommRingData} {m : Nat} (f : MonicPoly CR m)
    (a : QuotRingVec CR m) (j : Fin (m + 1)) :
    dualMap f a j =
      CR.add (a ⟨m - j.1, by omega⟩)
        (sumFin CR j.1 (fun r =>
          CR.mul (a ⟨m - j.1 + 1 + r.1, by omega⟩)
            (gram f ⟨m - j.1 + 1 + r.1, by omega⟩ j))) := by
  unfold dualMap resPairing resInf mulB
  have hSplit := sumFin_split_zero_prefix CR (m + 1) (m - j.1) (by omega)
    (fun i => CR.mul (a i) (gram f i j))
    (fun i hi => by
      rw [gram_lt f (by omega), CR.mul_zero])
  change sumFin CR (m + 1) (fun i => CR.mul (a i) (gram f i j)) = _
  rw [hSplit, gram_eq f (show m - j.1 + j.1 = m by omega), CR.mul_one]
  apply congrArg (CR.add (a ⟨m - j.1, by omega⟩))
  have hSub : m + 1 - 1 - (m - j.1) = j.1 := by omega
  exact sumFin_cast CR hSub _ _ (fun _ _ _ => rfl)

private def dualMapInvAux {CR : CommRingData} {m : Nat} (f : MonicPoly CR m)
    (lam : Fin (m + 1) → CR.R) : Nat → CR.R
  | 0 => lam ⟨0, Nat.zero_lt_succ m⟩
  | k + 1 =>
      if hk : k + 1 ≤ m then
        CR.add (lam ⟨k + 1, by omega⟩)
          (CR.neg (sumFin CR (k + 1) (fun r =>
            CR.mul (dualMapInvAux f lam (k - r.1))
              (gram f ⟨m - (k + 1) + 1 + r.1, by omega⟩ ⟨k + 1, by omega⟩))))
      else CR.zero

private theorem dualMapInvAux_succ {CR : CommRingData} {m : Nat} (f : MonicPoly CR m)
    (lam : Fin (m + 1) → CR.R) (k : Nat) (hk : k + 1 ≤ m) :
    dualMapInvAux f lam (k + 1) =
      CR.add (lam ⟨k + 1, by omega⟩)
        (CR.neg (sumFin CR (k + 1) (fun r =>
          CR.mul (dualMapInvAux f lam (k - r.1))
            (gram f ⟨m - (k + 1) + 1 + r.1, by omega⟩ ⟨k + 1, by omega⟩)))) := by
  conv => lhs; rw [dualMapInvAux]
  simp only [hk, dite_true]

private def dualMapInv {CR : CommRingData} {m : Nat} (f : MonicPoly CR m)
    (lam : Fin (m + 1) → CR.R) : QuotRingVec CR m :=
  fun i => dualMapInvAux f lam (m - i.1)

private theorem dualMapInv_right {CR : CommRingData} {m : Nat} (f : MonicPoly CR m)
    (lam : Fin (m + 1) → CR.R) :
    dualMap f (dualMapInv f lam) = lam := by
  funext j
  rw [dualMap_expand f (dualMapInv f lam) j]
  cases j with
  | mk jv hj =>
    cases jv with
    | zero =>
      unfold dualMapInv dualMapInvAux sumFin
      have hm : m - (m - 0) = 0 := by omega
      simp only [hm, CR.add_zero]
    | succ k =>
      have hk : k + 1 ≤ m := by omega
      unfold dualMapInv
      have hIdx : m - (m - (k + 1)) = k + 1 := by omega
      rw [hIdx]
      have hSumEq :
          sumFin CR (k + 1) (fun r =>
            CR.mul (dualMapInvAux f lam (m - (m - (k + 1) + 1 + r.1)))
              (gram f ⟨m - (k + 1) + 1 + r.1, by omega⟩ ⟨k + 1, hj⟩)) =
          sumFin CR (k + 1) (fun r =>
            CR.mul (dualMapInvAux f lam (k - r.1))
              (gram f ⟨m - (k + 1) + 1 + r.1, by omega⟩ ⟨k + 1, by omega⟩)) := by
        apply sumFin_congr
        intro r
        have hr : m - (m - (k + 1) + 1 + r.1) = k - r.1 := by omega
        rw [hr]
      rw [hSumEq, dualMapInvAux_succ f lam k hk]
      exact cr_add_neg_cancel_left CR (lam ⟨k + 1, hj⟩) _

private theorem dualMapInv_left_aux {CR : CommRingData} {m : Nat} (f : MonicPoly CR m)
    (a : QuotRingVec CR m) :
    ∀ (k : Nat) (hk : k ≤ m),
      dualMapInvAux f (dualMap f a) k = a ⟨m - k, by omega⟩ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    cases k with
    | zero =>
      unfold dualMapInvAux
      rw [dualMap_expand f a ⟨0, Nat.zero_lt_succ m⟩]
      unfold sumFin
      exact CR.add_zero _
    | succ k =>
      rw [dualMapInvAux_succ f (dualMap f a) k hk]
      rw [dualMap_expand f a ⟨k + 1, by omega⟩]
      have hSumEq :
          sumFin CR (k + 1) (fun r =>
            CR.mul (dualMapInvAux f (dualMap f a) (k - r.1))
              (gram f ⟨m - (k + 1) + 1 + r.1, by omega⟩ ⟨k + 1, by omega⟩)) =
          sumFin CR (k + 1) (fun r =>
            CR.mul (a ⟨m - (k + 1) + 1 + r.1, by omega⟩)
              (gram f ⟨m - (k + 1) + 1 + r.1, by omega⟩ ⟨k + 1, by omega⟩)) := by
        apply sumFin_congr
        intro r
        have hIH := ih (k - r.1) (by omega) (by omega)
        rw [hIH]
        have hIdx : m - (k - r.1) = m - (k + 1) + 1 + r.1 := by omega
        have hFin : (⟨m - (k - r.1), by omega⟩ : Fin (m + 1)) =
            ⟨m - (k + 1) + 1 + r.1, by omega⟩ := Fin.ext hIdx
        rw [hFin]
      rw [hSumEq]
      exact cr_add_neg_cancel_right CR (a ⟨m - (k + 1), by omega⟩) _

private theorem dualMap_isBijectiveIso (CR : CommRingData) (m : Nat) (f : MonicPoly CR m) :
    IsBijectiveIso (dualMap f) := by
  refine ⟨dualMapInv f, ?_, dualMapInv_right f⟩
  intro a
  funext i
  unfold dualMapInv
  have h := dualMapInv_left_aux f a (m - i.1) (by omega)
  rw [h]
  exact congrArg a (Fin.ext (show m - (m - i.1) = i.1 by omega))

-- ============================================================================
-- Section 4: Euler's trace formula Tr_{B/R}(a) = beta_f(a, f') (deg 2 & 3)
-- ============================================================================

private theorem euler_trace_quad (CR : CommRingData) (f : MonicPoly CR 1)
    (a : QuotRingVec CR 1) :
    traceB f a = resPairing f a (derivQuad f) := by
  let a0 := a ⟨0, by decide⟩
  let a1 := a ⟨1, by decide⟩
  let c1 := f.coeff ⟨1, by decide⟩
  have hL : traceB f a = CR.add (CR.add a0 a0) (CR.neg (CR.mul a1 c1)) := by
    unfold traceB
    rw [sumFin_two]
    dsimp only [mulB]
    rw [sumFin_two, sumFin_two]
    dsimp only [mulXPow, mulX, basisVec]
    simp [CR.zero_add, CR.add_zero, CR.mul_zero, CR.zero_mul, CR.mul_one, CR.one_mul,
          cr_neg_zero, cr_mul_neg]
    exact (CR.add_assoc a0 a0 (CR.neg (CR.mul a1 c1))).symm
  have hR : resPairing f a (derivQuad f) = CR.add (CR.add a0 a0) (CR.neg (CR.mul a1 c1)) := by
    unfold resPairing resInf mulB
    rw [sumFin_two]
    dsimp only [mulXPow, mulX, derivQuad]
    simp [CR.left_distrib, cr_right_distrib, CR.mul_one, CR.one_mul, cr_mul_neg, cr_neg_add]
    apply congrArg (CR.add (CR.add a0 a0))
    rw [← CR.add_assoc, cr_add_right_neg, CR.zero_add]
    rfl
  rw [hL, hR]

private theorem euler_trace_cubic (CR : CommRingData) (f : MonicPoly CR 2)
    (a : QuotRingVec CR 2) :
    traceB f a = resPairing f a (derivCubic f) := by
  let a0 := a ⟨0, by decide⟩
  let a1 := a ⟨1, by decide⟩
  let a2 := a ⟨2, by decide⟩
  let c1 := f.coeff ⟨1, by decide⟩
  let c2 := f.coeff ⟨2, by decide⟩
  let t0 := CR.add (CR.add a0 a0) a0
  let t1 := CR.neg (CR.mul a1 c2)
  let t2 := CR.add (CR.mul a2 (CR.mul c2 c2))
              (CR.neg (CR.add (CR.mul a2 c1) (CR.mul a2 c1)))
  have hL : traceB f a = CR.add (CR.add t0 t1) t2 := by
    unfold traceB
    rw [sumFin_three]
    dsimp only [mulB]
    rw [sumFin_three, sumFin_three, sumFin_three]
    dsimp only [mulXPow, mulX, basisVec]
    simp [CR.zero_add, CR.add_zero, CR.mul_zero, CR.zero_mul, CR.mul_one, CR.one_mul,
          cr_neg_zero, CR.left_distrib, cr_mul_neg, cr_neg_mul, cr_neg_neg]
    let u := CR.neg (CR.mul a2 c1)
    let v := CR.neg (CR.mul a1 c2)
    let w := CR.mul a2 (CR.mul c2 c2)
    calc CR.add (CR.add a0 (CR.add a0 u)) (CR.add (CR.add a0 v) (CR.add u w))
        = CR.add (CR.add (CR.add a0 a0) u) (CR.add a0 (CR.add v (CR.add u w))) := by
            rw [CR.add_assoc a0 a0 u, CR.add_assoc a0 v (CR.add u w)]
      _ = CR.add (CR.add a0 a0) (CR.add u (CR.add a0 (CR.add v (CR.add u w)))) :=
            CR.add_assoc _ _ _
      _ = CR.add (CR.add a0 a0) (CR.add a0 (CR.add u (CR.add v (CR.add u w)))) := by
            apply congrArg (CR.add (CR.add a0 a0))
            rw [← CR.add_assoc u a0, CR.add_comm u a0, CR.add_assoc]
      _ = CR.add (CR.add (CR.add a0 a0) a0) (CR.add u (CR.add v (CR.add u w))) :=
            (CR.add_assoc _ _ _).symm
      _ = CR.add (CR.add (CR.add a0 a0) a0) (CR.add v (CR.add u (CR.add u w))) := by
            apply congrArg (CR.add (CR.add (CR.add a0 a0) a0))
            rw [← CR.add_assoc u v, CR.add_comm u v, CR.add_assoc]
      _ = CR.add (CR.add (CR.add (CR.add a0 a0) a0) v) (CR.add u (CR.add u w)) :=
            (CR.add_assoc _ _ _).symm
      _ = CR.add (CR.add (CR.add (CR.add a0 a0) a0) v) (CR.add w (CR.add u u)) := by
            apply congrArg (CR.add (CR.add (CR.add (CR.add a0 a0) a0) v))
            rw [← CR.add_assoc u u w, CR.add_comm (CR.add u u) w]
      _ = CR.add (CR.add t0 t1) t2 := by
            show CR.add (CR.add t0 t1) (CR.add w (CR.add (CR.neg (CR.mul a2 c1)) (CR.neg (CR.mul a2 c1)))) =
              CR.add (CR.add t0 t1) (CR.add w (CR.neg (CR.add (CR.mul a2 c1) (CR.mul a2 c1))))
            rw [cr_neg_add]
  have hR : resPairing f a (derivCubic f) = CR.add (CR.add t0 t1) t2 := by
    unfold resPairing resInf mulB
    rw [sumFin_three]
    dsimp only [mulXPow, mulX, derivCubic]
    simp [CR.left_distrib, cr_right_distrib, CR.mul_one, CR.one_mul,
          cr_mul_neg, cr_neg_mul, cr_neg_add, cr_neg_neg]
    let p := CR.mul a1 c2
    let q := CR.mul a2 c1
    let r := CR.mul a2 (CR.mul c2 c2)
    have hMid :
        CR.add (CR.add p p) (CR.add (CR.add (CR.neg p) (CR.neg p)) (CR.neg p)) = CR.neg p := by
      rw [← CR.add_assoc (CR.add p p), ← cr_neg_add, cr_add_right_neg, CR.zero_add]
    have hQ :
        CR.add q (CR.add (CR.add (CR.neg q) (CR.neg q)) (CR.neg q)) =
          CR.add (CR.neg q) (CR.neg q) := by
      rw [CR.add_assoc (CR.neg q), ← CR.add_assoc q (CR.neg q), cr_add_right_neg, CR.zero_add]
    have hR3 :
        CR.add (CR.add (CR.neg r) (CR.neg r)) (CR.add (CR.add r r) r) = r := by
      rw [← CR.add_assoc (CR.add (CR.neg r) (CR.neg r)), ← cr_neg_add, CR.add_left_neg, CR.zero_add]
    change CR.add
      (CR.add (CR.add (CR.add a0 a0) a0)
        (CR.add (CR.add p p) (CR.add (CR.add (CR.neg p) (CR.neg p)) (CR.neg p))))
      (CR.add
        (CR.add q (CR.add (CR.add (CR.neg q) (CR.neg q)) (CR.neg q)))
        (CR.add (CR.add (CR.neg r) (CR.neg r))
          (CR.add (CR.add r r) r))) = _
    rw [hMid, hQ, hR3]
    show CR.add (CR.add t0 t1) (CR.add (CR.add (CR.neg q) (CR.neg q)) r) =
      CR.add (CR.add t0 t1) (CR.add r (CR.neg (CR.add q q)))
    rw [CR.add_comm (CR.add (CR.neg q) (CR.neg q)) r, cr_neg_add]
  rw [hL, hR]

-- ============================================================================
-- Section 5: Concrete Dedekind witness Z[x]/(x^2 + 5) ~= Z[sqrt(-5)]
-- ============================================================================

private def toInt (x : intRing.R) : Int := x

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg hnx hnx

private theorem mulB_sqrtNeg5_coord (u v : QuotRingVec intRing 1) :
    toInt (mulB polySqrtNeg5 u v ⟨0, by decide⟩) =
      toInt (u ⟨0, by decide⟩) * toInt (v ⟨0, by decide⟩) -
        5 * (toInt (u ⟨1, by decide⟩) * toInt (v ⟨1, by decide⟩)) ∧
    toInt (mulB polySqrtNeg5 u v ⟨1, by decide⟩) =
      toInt (u ⟨0, by decide⟩) * toInt (v ⟨1, by decide⟩) +
        toInt (u ⟨1, by decide⟩) * toInt (v ⟨0, by decide⟩) := by
  constructor
  · unfold mulB
    rw [sumFin_two]
    dsimp only [mulXPow, mulX, polySqrtNeg5, intRing]
    change toInt (u ⟨0, by decide⟩) * toInt (v ⟨0, by decide⟩) +
      toInt (u ⟨1, by decide⟩) * -(toInt (v ⟨1, by decide⟩) * 5) =
      toInt (u ⟨0, by decide⟩) * toInt (v ⟨0, by decide⟩) -
        5 * (toInt (u ⟨1, by decide⟩) * toInt (v ⟨1, by decide⟩))
    rw [Int.mul_neg, Int.mul_comm (toInt (v ⟨1, by decide⟩)) 5, ← Int.mul_assoc,
        Int.mul_comm (toInt (u ⟨1, by decide⟩)) 5, Int.mul_assoc]
    omega
  · unfold mulB
    rw [sumFin_two]
    dsimp only [mulXPow, mulX, polySqrtNeg5, intRing]
    change toInt (u ⟨0, by decide⟩) * toInt (v ⟨1, by decide⟩) +
      toInt (u ⟨1, by decide⟩) * (toInt (v ⟨0, by decide⟩) + -(toInt (v ⟨1, by decide⟩) * 0)) =
      toInt (u ⟨0, by decide⟩) * toInt (v ⟨1, by decide⟩) +
        toInt (u ⟨1, by decide⟩) * toInt (v ⟨0, by decide⟩)
    simp

private theorem norm_mul_sqrtNeg5 (a b c d : Int) :
    (a * c - 5 * (b * d)) * (a * c - 5 * (b * d)) +
      5 * ((a * d + b * c) * (a * d + b * c)) =
    (a * a + 5 * (b * b)) * (c * c + 5 * (d * d)) := by
  have h1 : (a * c - 5 * (b * d)) * (a * c - 5 * (b * d)) =
      a * a * (c * c) - 10 * (a * b * c * d) + 25 * (b * b * (d * d)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have e1 : a * c * (a * c) = a * a * (c * c) := by
      rw [Int.mul_assoc, ← Int.mul_assoc c a c, Int.mul_comm c a, Int.mul_assoc, Int.mul_assoc]
    have e2 : a * c * (5 * (b * d)) = 5 * (a * b * c * d) := by
      rw [← Int.mul_assoc, Int.mul_comm (a * c) 5, Int.mul_assoc 5 (a * c),
          Int.mul_assoc a c, ← Int.mul_assoc c b d, Int.mul_comm c b, Int.mul_assoc,
          Int.mul_assoc, Int.mul_assoc]
    have e3 : 5 * (b * d) * (a * c) = 5 * (a * b * c * d) := by
      rw [Int.mul_comm (5 * (b * d)) (a * c), e2]
    have e4 : 5 * (b * d) * (5 * (b * d)) = 25 * (b * b * (d * d)) := by
      have hbd : b * d * (b * d) = b * b * (d * d) := by
        rw [Int.mul_assoc, ← Int.mul_assoc d b d, Int.mul_comm d b, Int.mul_assoc, Int.mul_assoc]
      calc 5 * (b * d) * (5 * (b * d))
          = 5 * (b * d * (5 * (b * d))) := Int.mul_assoc _ _ _
        _ = 5 * (5 * (b * d * (b * d))) := by
            rw [← Int.mul_assoc (b * d) 5, Int.mul_comm (b * d) 5, Int.mul_assoc]
        _ = 25 * (b * b * (d * d)) := by rw [← Int.mul_assoc, hbd]; rfl
    rw [e1, e2, e3, e4]
    omega
  have h2 : (a * d + b * c) * (a * d + b * c) =
      a * a * (d * d) + 2 * (a * b * c * d) + b * b * (c * c) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : a * d * (a * d) = a * a * (d * d) := by
      rw [Int.mul_assoc, ← Int.mul_assoc d a d, Int.mul_comm d a, Int.mul_assoc, Int.mul_assoc]
    have e2 : a * d * (b * c) = a * b * c * d := by
      rw [Int.mul_assoc, ← Int.mul_assoc d b c, Int.mul_comm d b, Int.mul_assoc b d c,
          Int.mul_comm d c, ← Int.mul_assoc, ← Int.mul_assoc]
    have e3 : b * c * (a * d) = a * b * c * d := by
      rw [Int.mul_comm (b * c) (a * d), e2]
    have e4 : b * c * (b * c) = b * b * (c * c) := by
      rw [Int.mul_assoc, ← Int.mul_assoc c b c, Int.mul_comm c b, Int.mul_assoc, Int.mul_assoc]
    rw [e1, e2, e3, e4]
    omega
  have h3 : (a * a + 5 * (b * b)) * (c * c + 5 * (d * d)) =
      a * a * (c * c) + 5 * (a * a * (d * d)) + 5 * (b * b * (c * c)) +
      25 * (b * b * (d * d)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have e1 : a * a * (5 * (d * d)) = 5 * (a * a * (d * d)) := by
      rw [← Int.mul_assoc, Int.mul_comm (a * a) 5, Int.mul_assoc]
    have e2 : 5 * (b * b) * (c * c) = 5 * (b * b * (c * c)) := Int.mul_assoc _ _ _
    have e3 : 5 * (b * b) * (5 * (d * d)) = 25 * (b * b * (d * d)) := by
      calc 5 * (b * b) * (5 * (d * d))
          = 5 * (b * b * (5 * (d * d))) := Int.mul_assoc _ _ _
        _ = 5 * (5 * (b * b * (d * d))) := by
            rw [← Int.mul_assoc (b * b) 5, Int.mul_comm (b * b) 5, Int.mul_assoc]
        _ = 25 * (b * b * (d * d)) := by rw [← Int.mul_assoc]; rfl
    rw [e1, e2, e3]
    omega
  rw [h1, h2, h3]
  omega

private theorem ideal2OnePlusX_not_principal :
    ¬ ∃ g : QuotRingVec intRing 1,
        ∀ w : QuotRingVec intRing 1,
          InIdeal2OnePlusX w ↔ ∃ q : QuotRingVec intRing 1, mulB polySqrtNeg5 g q = w := by
  rintro ⟨g, hGen⟩
  let u : Int := toInt (g ⟨0, by decide⟩)
  let v : Int := toInt (g ⟨1, by decide⟩)
  have h2In : InIdeal2OnePlusX (fun j => if j.1 = 0 then (2 : Int) else (0 : Int)) := by
    refine ⟨fun j => if j.1 = 0 then (1 : Int) else (0 : Int), fun _ => (0 : Int), ?_⟩
    intro i
    have hM1 := mulB_sqrtNeg5_coord (fun j => if j.1 = 0 then (2 : Int) else (0 : Int))
      (fun j => if j.1 = 0 then (1 : Int) else (0 : Int))
    have hM2 := mulB_sqrtNeg5_coord (fun _ => (1 : Int)) (fun _ => (0 : Int))
    cases i with
    | mk iv hi =>
      match iv, hi with
      | 0, _ =>
        change toInt (mulB polySqrtNeg5 _ _ ⟨0, by decide⟩) +
          toInt (mulB polySqrtNeg5 _ _ ⟨0, by decide⟩) = 2
        rw [hM1.1, hM2.1]
        rfl
      | 1, _ =>
        change toInt (mulB polySqrtNeg5 _ _ ⟨1, by decide⟩) +
          toInt (mulB polySqrtNeg5 _ _ ⟨1, by decide⟩) = 0
        rw [hM1.2, hM2.2]
        rfl
  have h1xIn : InIdeal2OnePlusX (fun _ => (1 : Int)) := by
    refine ⟨fun _ => (0 : Int), fun j => if j.1 = 0 then (1 : Int) else (0 : Int), ?_⟩
    intro i
    have hM1 := mulB_sqrtNeg5_coord (fun j => if j.1 = 0 then (2 : Int) else (0 : Int))
      (fun _ => (0 : Int))
    have hM2 := mulB_sqrtNeg5_coord (fun _ => (1 : Int))
      (fun j => if j.1 = 0 then (1 : Int) else (0 : Int))
    cases i with
    | mk iv hi =>
      match iv, hi with
      | 0, _ =>
        change toInt (mulB polySqrtNeg5 _ _ ⟨0, by decide⟩) +
          toInt (mulB polySqrtNeg5 _ _ ⟨0, by decide⟩) = 1
        rw [hM1.1, hM2.1]
        rfl
      | 1, _ =>
        change toInt (mulB polySqrtNeg5 _ _ ⟨1, by decide⟩) +
          toInt (mulB polySqrtNeg5 _ _ ⟨1, by decide⟩) = 1
        rw [hM1.2, hM2.2]
        rfl
  rcases (hGen _).mp h2In with ⟨q1, hq1⟩
  rcases (hGen _).mp h1xIn with ⟨q2, hq2⟩
  have hCoord1 := mulB_sqrtNeg5_coord g q1
  have hCoord2 := mulB_sqrtNeg5_coord g q2
  have h10 : u * toInt (q1 ⟨0, by decide⟩) - 5 * (v * toInt (q1 ⟨1, by decide⟩)) = 2 := by
    rw [← hCoord1.1, hq1]
    rfl
  have h11 : u * toInt (q1 ⟨1, by decide⟩) + v * toInt (q1 ⟨0, by decide⟩) = 0 := by
    rw [← hCoord1.2, hq1]
    rfl
  have h20 : u * toInt (q2 ⟨0, by decide⟩) - 5 * (v * toInt (q2 ⟨1, by decide⟩)) = 1 := by
    rw [← hCoord2.1, hq2]
    rfl
  have h21 : u * toInt (q2 ⟨1, by decide⟩) + v * toInt (q2 ⟨0, by decide⟩) = 1 := by
    rw [← hCoord2.2, hq2]
    rfl
  let Ng : Int := u * u + 5 * (v * v)
  let N1 : Int :=
    toInt (q1 ⟨0, by decide⟩) * toInt (q1 ⟨0, by decide⟩) +
      5 * (toInt (q1 ⟨1, by decide⟩) * toInt (q1 ⟨1, by decide⟩))
  let N2 : Int :=
    toInt (q2 ⟨0, by decide⟩) * toInt (q2 ⟨0, by decide⟩) +
      5 * (toInt (q2 ⟨1, by decide⟩) * toInt (q2 ⟨1, by decide⟩))
  have hN1 : Ng * N1 = 4 := by
    have h := norm_mul_sqrtNeg5 u v (toInt (q1 ⟨0, by decide⟩)) (toInt (q1 ⟨1, by decide⟩))
    rw [h10, h11] at h
    exact h.symm
  have hN2 : Ng * N2 = 6 := by
    have h := norm_mul_sqrtNeg5 u v (toInt (q2 ⟨0, by decide⟩)) (toInt (q2 ⟨1, by decide⟩))
    rw [h20, h21] at h
    exact h.symm
  have hNgDiff : Ng * (N2 - N1) = 2 := by
    rw [Int.mul_sub, hN2, hN1]
    rfl
  have hNgNonneg : 0 ≤ Ng := by
    have hu2 : 0 ≤ u * u := int_sq_nonneg u
    have hv2 : 0 ≤ v * v := int_sq_nonneg v
    omega
  have hNgLe2 : Ng ≤ 2 := by
    by_cases hGt : Ng > 2
    · have hDiffPos : 0 < N2 - N1 := by
        by_cases hLe0 : N2 - N1 ≤ 0
        · have hProd : Ng * (N2 - N1) ≤ 0 :=
            Int.mul_nonpos_of_nonneg_of_nonpos hNgNonneg hLe0
          omega
        · omega
      have hGe3 : 3 ≤ Ng * (N2 - N1) := by
        have h1 : Ng * 1 ≤ Ng * (N2 - N1) := Int.mul_le_mul_of_nonneg_left (by omega) hNgNonneg
        omega
      omega
    · omega
  have hv0 : v = 0 := by
    by_cases hv : v = 0
    · exact hv
    · have hv2 : 1 ≤ v * v := by
        by_cases hvp : 0 < v
        · have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ v by omega) (by omega : (0 : Int) ≤ v)
          omega
        · have hvn : 0 < -v := by omega
          have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ -v by omega) (by omega : (0 : Int) ≤ -v)
          have hEq : (-v) * (-v) = v * v := Int.neg_mul_neg v v
          omega
      have hu2 : 0 ≤ u * u := int_sq_nonneg u
      omega
  have hu2Le2 : u * u ≤ 2 := by
    have hNgEq : Ng = u * u := by
      change u * u + 5 * (v * v) = u * u
      rw [hv0]
      simp
    omega
  have huUnit : u = 1 ∨ u = -1 := by
    by_cases hu0 : u = 0
    · have hNg0 : Ng = 0 := by
        change u * u + 5 * (v * v) = 0
        rw [hu0, hv0]
        rfl
      rw [hNg0] at hNgDiff
      simp at hNgDiff
    · by_cases hup : u ≥ 2
      · have := Int.mul_le_mul_of_nonneg_left hup (by omega : (0 : Int) ≤ u)
        have := Int.mul_le_mul_of_nonneg_right hup (by omega : (0 : Int) ≤ 2)
        omega
      · by_cases hun : u ≤ -2
        · have h1 : (-u) * (-u) = u * u := Int.neg_mul_neg u u
          have h2 : 2 ≤ -u := by omega
          have := Int.mul_le_mul_of_nonneg_left h2 (by omega : (0 : Int) ≤ -u)
          have := Int.mul_le_mul_of_nonneg_right h2 (by omega : (0 : Int) ≤ 2)
          omega
        · omega
  have hOneIn : InIdeal2OnePlusX (fun j => if j.1 = 0 then (1 : Int) else (0 : Int)) := by
    apply (hGen _).mpr
    refine ⟨fun j => if j.1 = 0 then u else (0 : Int), ?_⟩
    funext i
    have hM := mulB_sqrtNeg5_coord g (fun j => if j.1 = 0 then u else (0 : Int))
    cases i with
    | mk iv hi =>
      match iv, hi with
      | 0, _ =>
        change toInt (mulB polySqrtNeg5 g _ ⟨0, by decide⟩) = (1 : Int)
        rw [hM.1]
        change u * u - 5 * (v * 0) = 1
        rcases huUnit with hu1 | hu1 <;> rw [hu1, hv0] <;> rfl
      | 1, _ =>
        change toInt (mulB polySqrtNeg5 g _ ⟨1, by decide⟩) = (0 : Int)
        rw [hM.2]
        change u * 0 + v * u = 0
        rw [hv0]
        simp
  rcases hOneIn with ⟨r, s, hrs⟩
  have hM1 := mulB_sqrtNeg5_coord (fun j => if j.1 = 0 then (2 : Int) else (0 : Int)) r
  have hM2 := mulB_sqrtNeg5_coord (fun _ => (1 : Int)) s
  have hE0 := hrs ⟨0, by decide⟩
  have hE1 := hrs ⟨1, by decide⟩
  change toInt (mulB polySqrtNeg5 _ r ⟨0, by decide⟩) +
    toInt (mulB polySqrtNeg5 _ s ⟨0, by decide⟩) = 1 at hE0
  change toInt (mulB polySqrtNeg5 _ r ⟨1, by decide⟩) +
    toInt (mulB polySqrtNeg5 _ s ⟨1, by decide⟩) = 0 at hE1
  rw [hM1.1, hM2.1] at hE0
  rw [hM1.2, hM2.2] at hE1
  change (2 * toInt (r ⟨0, by decide⟩) - 5 * (0 * toInt (r ⟨1, by decide⟩))) +
      (1 * toInt (s ⟨0, by decide⟩) - 5 * (1 * toInt (s ⟨1, by decide⟩))) = 1 at hE0
  change (2 * toInt (r ⟨1, by decide⟩) + 0 * toInt (r ⟨0, by decide⟩)) +
      (1 * toInt (s ⟨1, by decide⟩) + 1 * toInt (s ⟨0, by decide⟩)) = 0 at hE1
  omega

private theorem main_proof : type_of% @OMA.S_mo_431160.main :=
  ⟨exact_pushforward_seq,
   dualMap_isBijectiveIso,
   euler_trace_quad,
   euler_trace_cubic,
   ⟨dualMap_isBijectiveIso intRing 1 polySqrtNeg5, ideal2OnePlusX_not_principal⟩⟩

end OMA.P_mo_431160

theorem OMA.solution : type_of% @OMA.S_mo_431160.main :=
  OMA.P_mo_431160.main_proof
