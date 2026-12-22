import OMAStatements.S_mo_320676
import Mathlib
-- Credit: @pankajarm

namespace OMA.X195w6A
open OMA.S_mo_320676

theorem fsum_eq : ∀ {k : Nat} (f : Fin k → Int), finSumInt f = ∑ i, f i
  | 0, f => by simp [finSumInt]
  | k + 1, f => by
    rw [Fin.sum_univ_castSucc, ← fsum_eq (fun i => f i.castSucc)]
    rfl

theorem dot_eq {n : Nat} (χ v : Fin n → Int) : dot χ v = ∑ i, χ i * v i := fsum_eq _

theorem lin_eq {k n : Nat} (v : Fin k → (Fin n → Int)) (c : Fin k → Int) (t : Fin n) :
    linComb v c t = ∑ j, c j * v j t := fsum_eq _

theorem amc {n r : Nat} (D : SplitRootDatum n r) (j k : Fin r) :
    ∑ i, D.adj j i * dot (D.root i) (D.coroot k) = if j = k then D.detC else 0 := by
  rw [← fsum_eq]; exact D.adj_mul_cartan j k

theorem cma {n r : Nat} (D : SplitRootDatum n r) (i l : Fin r) :
    ∑ j, dot (D.root i) (D.coroot j) * D.adj j l = if i = l then D.detC else 0 := by
  rw [← fsum_eq]; exact D.cartan_mul_adj i l

/-- pairing of a root combination with a coroot -/
theorem dot_lin_coroot {n r : Nat} (D : SplitRootDatum n r) (c : Fin r → Int)
    (χ : Fin n → Int) (k : Fin r) :
    dot (isogenyCharMap D c χ) (D.coroot k) =
      ∑ i, c i * dot (D.root i) (D.coroot k) + dot χ (D.coroot k) := by
  simp only [isogenyCharMap, vecAdd, dot_eq, lin_eq, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun t _ => by ring))

theorem dot_root_dual {n r : Nat} (D : SplitRootDatum n r) (c : Fin r → Int)
    (μ : Fin n → Int) (k : Fin r) :
    dot (D.root k) (dualIsogenyCocharMap D c μ) =
      ∑ j, dot (D.root k) (D.coroot j) * c j + dot (D.root k) μ := by
  simp only [dualIsogenyCocharMap, vecAdd, dot_eq, lin_eq, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun t _ => by ring))

theorem recover1 {n r : Nat} (D : SplitRootDatum n r) (c : Fin r → Int) (l : Fin r) :
    ∑ k, (∑ i, c i * dot (D.root i) (D.coroot k)) * D.adj k l = D.detC * c l := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have : ∀ i, ∑ k, c i * dot (D.root i) (D.coroot k) * D.adj k l
      = c i * (if i = l then D.detC else 0) := by
    intro i; rw [← cma D i l, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp only [this, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem recover2 {n r : Nat} (D : SplitRootDatum n r) (c : Fin r → Int) (l : Fin r) :
    ∑ k, D.adj l k * (∑ j, dot (D.root k) (D.coroot j) * c j) = D.detC * c l := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ j, ∑ k, D.adj l k * (dot (D.root k) (D.coroot j) * c j)
      = (if l = j then D.detC else 0) * c j := by
    intro j; rw [← amc D l j, Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp only [this, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem sgn_mul {d : Int} : Int.ofNat d.natAbs = d.sign * d := by
  rw [Int.sign_mul_self]; rfl

theorem part1 (n r : Nat) (D : SplitRootDatum n r) :
      (∀ c1 c2 χ1 χ2, InAbChar D χ1 → InAbChar D χ2 →
        isogenyCharMap D c1 χ1 = isogenyCharMap D c2 χ2 → c1 = c2 ∧ χ1 = χ2) ∧
      (0 < D.detC.natAbs ∧
        ∀ w : Fin n → Int, ∃ c : Fin r → Int, ∃ χ : Fin n → Int,
          InAbChar D χ ∧ vecScale (Int.ofNat D.detC.natAbs) w = isogenyCharMap D c χ) ∧
      (∀ i : Fin r, isogenyCharMap D (stdBasis i) (zeroVec n) = D.root i) ∧
      (∀ j : Fin r, isogenyAdCocharMap D (D.coroot j) = adCoroot D j) ∧
      (∀ i j : Fin r, dot (stdBasis i) (adCoroot D j) = dot (D.root i) (D.coroot j)) ∧
      (∀ i : Fin r, dot (stdBasis i) (adCoroot D i) = 2) ∧
      (∀ (c : Fin r → Int) (v : Fin n → Int),
        dot (isogenyCharMap D c (zeroVec n)) v = dot c (isogenyAdCocharMap D v)) := by
  have hstd : ∀ i j : Fin r, dot (stdBasis i) (adCoroot D j) = dot (D.root i) (D.coroot j) := by
    intro i j
    simp [dot_eq, stdBasis, adCoroot]
  refine ⟨?_, ⟨Int.natAbs_pos.mpr D.detC_ne_zero, ?_⟩, ?_, fun j => rfl, hstd,
    fun i => by rw [hstd]; exact D.pairing_diag i, ?_⟩
  · intro c1 c2 χ1 χ2 h1 h2 heq
    have hk : ∀ k, ∑ i, c1 i * dot (D.root i) (D.coroot k) =
        ∑ i, c2 i * dot (D.root i) (D.coroot k) := by
      intro k
      have := dot_lin_coroot D c1 χ1 k
      rw [heq, dot_lin_coroot, h1 k, h2 k] at this
      linarith
    have hc : c1 = c2 := by
      funext l
      have e1 := recover1 D c1 l
      have e2 := recover1 D c2 l
      simp only [hk] at e1
      exact mul_left_cancel₀ D.detC_ne_zero (e1.symm.trans e2)
    subst hc
    refine ⟨rfl, ?_⟩
    funext t
    have := congrFun heq t
    simp only [isogenyCharMap, vecAdd] at this
    linarith
  · intro w
    refine ⟨fun i => D.detC.sign * ∑ j, dot w (D.coroot j) * D.adj j i,
      vecSub (vecScale (Int.ofNat D.detC.natAbs) w)
        (linComb D.root (fun i => D.detC.sign * ∑ j, dot w (D.coroot j) * D.adj j i)), ?_, ?_⟩
    · intro k
      have h0 : dot (isogenyCharMap D
          (fun i => D.detC.sign * ∑ j, dot w (D.coroot j) * D.adj j i)
          (vecSub (vecScale (Int.ofNat D.detC.natAbs) w)
            (linComb D.root (fun i => D.detC.sign * ∑ j, dot w (D.coroot j) * D.adj j i))))
          (D.coroot k) = dot (vecScale (Int.ofNat D.detC.natAbs) w) (D.coroot k) := by
        congr 1; funext t; simp [isogenyCharMap, vecAdd, vecSub]
      rw [dot_lin_coroot] at h0
      have h1 : ∑ i, D.detC.sign * (∑ j, dot w (D.coroot j) * D.adj j i) *
          dot (D.root i) (D.coroot k) = D.detC.sign * D.detC * dot w (D.coroot k) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        have : ∀ j, ∑ i, D.detC.sign * (dot w (D.coroot j) * D.adj j i) *
            dot (D.root i) (D.coroot k) =
            D.detC.sign * dot w (D.coroot j) * (if j = k then D.detC else 0) := by
          intro j; rw [← amc, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        simp only [this, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring
      have h2 : dot (vecScale (Int.ofNat D.detC.natAbs) w) (D.coroot k) =
          D.detC.sign * D.detC * dot w (D.coroot k) := by
        rw [← sgn_mul]; simp only [dot_eq, vecScale, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      linarith
    · funext t; simp [isogenyCharMap, vecAdd, vecSub]
  · intro i
    funext t
    simp [isogenyCharMap, vecAdd, zeroVec, lin_eq, stdBasis]
  · intro c v
    simp only [isogenyCharMap, vecAdd, zeroVec, add_zero, isogenyAdCocharMap, dot_eq, lin_eq,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

theorem part2 (n r : Nat) (D : SplitRootDatum n r) :
      (∀ c1 c2 μ1 μ2, InCenterCochar D μ1 → InCenterCochar D μ2 →
        dualIsogenyCocharMap D c1 μ1 = dualIsogenyCocharMap D c2 μ2 → c1 = c2 ∧ μ1 = μ2) ∧
      (∀ v : Fin n → Int, ∃ c : Fin r → Int, ∃ μ : Fin n → Int,
        InCenterCochar D μ ∧ vecScale (Int.ofNat D.detC.natAbs) v = dualIsogenyCocharMap D c μ) := by
  refine ⟨?_, ?_⟩
  · intro c1 c2 μ1 μ2 h1 h2 heq
    have hk : ∀ k, ∑ j, dot (D.root k) (D.coroot j) * c1 j =
        ∑ j, dot (D.root k) (D.coroot j) * c2 j := by
      intro k
      have := dot_root_dual D c1 μ1 k
      rw [heq, dot_root_dual, h1 k, h2 k] at this
      linarith
    have hc : c1 = c2 := by
      funext l
      have e1 := recover2 D c1 l
      have e2 := recover2 D c2 l
      simp only [hk] at e1
      exact mul_left_cancel₀ D.detC_ne_zero (e1.symm.trans e2)
    subst hc
    refine ⟨rfl, ?_⟩
    funext t
    have := congrFun heq t
    simp only [dualIsogenyCocharMap, vecAdd] at this
    linarith
  · intro v
    refine ⟨fun j => D.detC.sign * ∑ i, D.adj j i * dot (D.root i) v,
      vecSub (vecScale (Int.ofNat D.detC.natAbs) v)
        (linComb D.coroot (fun j => D.detC.sign * ∑ i, D.adj j i * dot (D.root i) v)), ?_, ?_⟩
    · intro k
      have h0 : dot (D.root k) (dualIsogenyCocharMap D
          (fun j => D.detC.sign * ∑ i, D.adj j i * dot (D.root i) v)
          (vecSub (vecScale (Int.ofNat D.detC.natAbs) v)
            (linComb D.coroot (fun j => D.detC.sign * ∑ i, D.adj j i * dot (D.root i) v)))) =
          dot (D.root k) (vecScale (Int.ofNat D.detC.natAbs) v) := by
        congr 1; funext t; simp [dualIsogenyCocharMap, vecAdd, vecSub]
      rw [dot_root_dual] at h0
      have h1 : ∑ j, dot (D.root k) (D.coroot j) *
          (D.detC.sign * ∑ i, D.adj j i * dot (D.root i) v) =
          D.detC.sign * D.detC * dot (D.root k) v := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        have : ∀ i, ∑ j, dot (D.root k) (D.coroot j) * (D.detC.sign * (D.adj j i *
            dot (D.root i) v)) =
            D.detC.sign * dot (D.root i) v * (if k = i then D.detC else 0) := by
          intro i; rw [← cma, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        simp only [this, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        ring
      have h2 : dot (D.root k) (vecScale (Int.ofNat D.detC.natAbs) v) =
          D.detC.sign * D.detC * dot (D.root k) v := by
        rw [← sgn_mul]; simp only [dot_eq, vecScale, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      linarith
    · funext t; simp [dualIsogenyCocharMap, vecAdd, vecSub]

theorem part3 (n r : Nat) (D : SplitRootDatum n r) :
      (∀ w : Fin n → Int, InAbChar D (centerPowerProj D w)) ∧
      (∀ c : Fin r → Int, centerPowerProj D (linComb D.root c) = zeroVec n) ∧
      (∀ (w μ : Fin n → Int), InCenterCochar D μ →
        dot (centerPowerProj D w) μ = D.detC * dot w μ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w k
    have e : centerPowerProj D w = vecAdd (vecScale D.detC w)
        (linComb D.root (fun i => -∑ j, dot w (D.coroot j) * D.adj j i)) := by
      funext t; simp [centerPowerProj, vecAdd, vecSub, lin_eq, fsum_eq, Finset.sum_neg_distrib]; ring
    have e2 : vecAdd (vecScale D.detC w)
        (linComb D.root (fun i => -∑ j, dot w (D.coroot j) * D.adj j i)) =
        isogenyCharMap D (fun i => -∑ j, dot w (D.coroot j) * D.adj j i) (vecScale D.detC w) := by
      funext t; simp [isogenyCharMap, vecAdd]; ring
    rw [e, e2, dot_lin_coroot]
    have h1 : ∑ i, (-∑ j, dot w (D.coroot j) * D.adj j i) * dot (D.root i) (D.coroot k) =
        - (D.detC * dot w (D.coroot k)) := by
      simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ j, ∑ i, dot w (D.coroot j) * D.adj j i * dot (D.root i) (D.coroot k) =
          dot w (D.coroot j) * (if j = k then D.detC else 0) := by
        intro j; rw [← amc, Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      simp only [this, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    have h2 : dot (vecScale D.detC w) (D.coroot k) = D.detC * dot w (D.coroot k) := by
      simp only [dot_eq, vecScale, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h1, h2]; ring
  · intro c
    have hw : ∀ j, dot (linComb D.root c) (D.coroot j) = ∑ i, c i * dot (D.root i) (D.coroot j) := by
      intro j
      have := dot_lin_coroot D c (zeroVec n) j
      have hz : dot (zeroVec n) (D.coroot j) = 0 := by simp [dot_eq, zeroVec]
      rw [hz, add_zero] at this
      rw [← this]; congr 1; funext t; simp [isogenyCharMap, vecAdd, zeroVec]
    have hcoef : (fun i => finSumInt (fun j => dot (linComb D.root c) (D.coroot j) * D.adj j i))
        = fun i => D.detC * c i := by
      funext i; rw [fsum_eq]; simp only [hw]; exact recover1 D c i
    funext t
    simp only [centerPowerProj, vecSub, vecScale, zeroVec]
    rw [hcoef]
    simp only [lin_eq, Finset.mul_sum]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · intro w μ hμ
    have : ∑ i, linComb D.root (fun i => finSumInt (fun j => dot w (D.coroot j) * D.adj j i)) i
        * μ i = 0 := by
      simp only [lin_eq, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      have := hμ j
      rw [dot_eq] at this
      rw [← mul_zero (finSumInt (fun k => dot w (D.coroot k) * D.adj k j)), ← this, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [dot_eq]
    simp only [centerPowerProj, vecSub, vecScale, sub_mul, Finset.sum_sub_distrib]
    rw [this, sub_zero, dot_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem gln_lin (n : Nat) (c : Fin (n - 1) → Int) (t : Fin n) :
    linComb (glnRoot n) c t =
      (if h : t.val < n - 1 then c ⟨t.val, h⟩ else 0) -
      (if h : 1 ≤ t.val then c ⟨t.val - 1, by have := t.isLt; omega⟩ else 0) := by
  rw [lin_eq]
  have hsplit : ∀ j : Fin (n - 1), c j * glnRoot n j t =
      (if t.val = j.val then c j else 0) - (if t.val = j.val + 1 then c j else 0) := by
    intro j
    simp only [glnRoot]
    split_ifs <;> omega
  simp only [hsplit, Finset.sum_sub_distrib]
  congr 1
  · split_ifs with h
    · rw [Finset.sum_eq_single (⟨t.val, h⟩ : Fin (n - 1))]
      · simp
      · intro b _ hb
        rw [if_neg]; intro he; exact hb (Fin.ext he.symm)
      · simp
    · refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [if_neg]; intro he; have := j.isLt; omega
  · split_ifs with h
    · rw [Finset.sum_eq_single (⟨t.val - 1, by have := t.isLt; omega⟩ : Fin (n - 1))]
      · simp only [ite_eq_left_iff]; intro hh; omega
      · intro b _ hb
        rw [if_neg]; intro he; apply hb; ext; simp; omega
      · simp
    · refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [if_neg]; omega

theorem gln_sum (n : Nat) (c : Fin (n - 1) → Int) (m : Int) :
    ∑ t, glnIsogenyCharMap n c m t = n * m := by
  simp only [glnIsogenyCharMap, vecAdd, vecScale, glnDet, mul_one, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, lin_eq]
  rw [Finset.sum_comm]
  have : ∀ j : Fin (n - 1), ∑ t : Fin n, c j * glnRoot n j t = 0 := by
    intro j
    rw [← Finset.mul_sum]
    have h1 : ∑ t : Fin n, glnRoot n j t =
        ∑ t : Fin n, ((if t = ⟨j.val, by omega⟩ then 1 else 0) -
          (if t = ⟨j.val + 1, by omega⟩ then 1 else 0)) := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      simp only [glnRoot, Fin.ext_iff]
      split_ifs <;> omega
    rw [h1, Finset.sum_sub_distrib]
    simp
  simp [this]

def pre (n : Nat) (w : Fin n → Int) (q : Int) (i : Nat) : Int :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin n => t.val < i), (w t - q)

theorem pre_step (n : Nat) (w : Fin n → Int) (q : Int) (t : Fin n) :
    pre n w q (t.val + 1) - pre n w q t.val = w t - q := by
  simp only [pre, Finset.sum_filter, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single t]
  · simp
  · intro b _ hb
    have : b.val ≠ t.val := fun h => hb (Fin.ext h)
    split_ifs <;> omega
  · simp

theorem pre_zero (n : Nat) (w : Fin n → Int) (q : Int) : pre n w q 0 = 0 := by
  simp [pre]

theorem pre_full (n : Nat) (w : Fin n → Int) (q : Int) (hq : ∑ t, w t = n * q) :
    pre n w q n = 0 := by
  simp only [pre]
  rw [Finset.filter_true_of_mem (fun t _ => t.isLt), Finset.sum_sub_distrib, hq]
  simp

theorem part4 (n : Nat) (hn : 2 ≤ n) :
      (∀ c1 c2 m1 m2,
        glnIsogenyCharMap n c1 m1 = glnIsogenyCharMap n c2 m2 → c1 = c2 ∧ m1 = m2) ∧
      (∀ w : Fin n → Int,
        (∃ c m, w = glnIsogenyCharMap n c m) ↔
        (∃ q : Int, finSumInt w = Int.ofNat n * q)) ∧
      (∀ w : Fin n → Int, ∃ c m, vecScale (Int.ofNat n) w = glnIsogenyCharMap n c m) ∧
      (¬ ∃ c m, stdBasis (⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩ : Fin n) =
        glnIsogenyCharMap n c m) ∧
      dot (glnDet n) (glnDet n) = Int.ofNat n := by
  have hcoord : ∀ c m (t : Fin n), glnIsogenyCharMap n c m t =
      (if h : t.val < n - 1 then c ⟨t.val, h⟩ else 0) -
      (if h : 1 ≤ t.val then c ⟨t.val - 1, by have := t.isLt; omega⟩ else 0) + m := by
    intro c m t
    simp [glnIsogenyCharMap, vecAdd, vecScale, glnDet, gln_lin]
  have hiff : ∀ w : Fin n → Int,
        (∃ c m, w = glnIsogenyCharMap n c m) ↔
        (∃ q : Int, finSumInt w = Int.ofNat n * q) := by
    intro w
    constructor
    · rintro ⟨c, m, rfl⟩
      exact ⟨m, by rw [fsum_eq, gln_sum]; rfl⟩
    · rintro ⟨q, hq⟩
      rw [fsum_eq] at hq
      refine ⟨fun j => pre n w q (j.val + 1), q, ?_⟩
      funext t
      rw [hcoord]
      have hA : (if h : t.val < n - 1 then pre n w q (t.val + 1) else 0) =
          pre n w q (t.val + 1) := by
        split_ifs with h
        · rfl
        · have : t.val + 1 = n := by have := t.isLt; omega
          rw [this, pre_full n w q hq]
      have hB : (if h : 1 ≤ t.val then pre n w q (t.val - 1 + 1) else 0) = pre n w q t.val := by
        split_ifs with h
        · congr 1; omega
        · have : t.val = 0 := by omega
          rw [this, pre_zero]
      simp only at hA hB ⊢
      rw [hA, hB]
      have := pre_step n w q t
      linarith
  refine ⟨?_, hiff, ?_, ?_, ?_⟩
  · intro c1 c2 m1 m2 heq
    have hm : m1 = m2 := by
      have h := gln_sum n c1 m1
      rw [heq, gln_sum] at h
      have hn0 : (n : Int) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      exact (mul_left_cancel₀ hn0 h).symm
    subst hm
    refine ⟨?_, rfl⟩
    have key : ∀ i (h : i < n - 1), c1 ⟨i, h⟩ = c2 ⟨i, h⟩ := by
      intro i
      induction i with
      | zero =>
        intro h
        have := congrFun heq ⟨0, by omega⟩
        rw [hcoord, hcoord] at this
        simp only [dif_pos h] at this
        simpa using this
      | succ i ih =>
        intro h
        have := congrFun heq ⟨i + 1, by omega⟩
        rw [hcoord, hcoord] at this
        simp only [dif_pos h, dif_pos (show 1 ≤ i + 1 by omega)] at this
        have e := ih (by omega)
        simp only [Nat.add_sub_cancel] at this
        rw [e] at this
        linarith
    funext j
    exact key j.val j.isLt
  · intro w
    refine (hiff _).mpr ⟨∑ t, w t, ?_⟩
    rw [fsum_eq]
    simp [vecScale, Finset.mul_sum]
  · rintro ⟨c, m, h⟩
    have := (hiff _).mp ⟨c, m, h⟩
    obtain ⟨q, hq⟩ := this
    rw [fsum_eq] at hq
    have h1 : ∑ t : Fin n, stdBasis (⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩ : Fin n) t = 1 := by
      simp [stdBasis]
    rw [h1] at hq
    have : (n : Int) ∣ 1 := ⟨q, hq⟩
    have := Int.eq_one_of_dvd_one (by positivity) this
    omega
  · simp [dot_eq, glnDet]

theorem solution' :
    (∀ (n r : Nat) (D : SplitRootDatum n r),
      (∀ c1 c2 χ1 χ2, InAbChar D χ1 → InAbChar D χ2 →
        isogenyCharMap D c1 χ1 = isogenyCharMap D c2 χ2 → c1 = c2 ∧ χ1 = χ2) ∧
      (0 < D.detC.natAbs ∧
        ∀ w : Fin n → Int, ∃ c : Fin r → Int, ∃ χ : Fin n → Int,
          InAbChar D χ ∧ vecScale (Int.ofNat D.detC.natAbs) w = isogenyCharMap D c χ) ∧
      (∀ i : Fin r, isogenyCharMap D (stdBasis i) (zeroVec n) = D.root i) ∧
      (∀ j : Fin r, isogenyAdCocharMap D (D.coroot j) = adCoroot D j) ∧
      (∀ i j : Fin r, dot (stdBasis i) (adCoroot D j) = dot (D.root i) (D.coroot j)) ∧
      (∀ i : Fin r, dot (stdBasis i) (adCoroot D i) = 2) ∧
      (∀ (c : Fin r → Int) (v : Fin n → Int),
        dot (isogenyCharMap D c (zeroVec n)) v = dot c (isogenyAdCocharMap D v))) ∧
    (∀ (n r : Nat) (D : SplitRootDatum n r),
      (∀ c1 c2 μ1 μ2, InCenterCochar D μ1 → InCenterCochar D μ2 →
        dualIsogenyCocharMap D c1 μ1 = dualIsogenyCocharMap D c2 μ2 → c1 = c2 ∧ μ1 = μ2) ∧
      (∀ v : Fin n → Int, ∃ c : Fin r → Int, ∃ μ : Fin n → Int,
        InCenterCochar D μ ∧ vecScale (Int.ofNat D.detC.natAbs) v = dualIsogenyCocharMap D c μ)) ∧
    (∀ (n r : Nat) (D : SplitRootDatum n r),
      (∀ w : Fin n → Int, InAbChar D (centerPowerProj D w)) ∧
      (∀ c : Fin r → Int, centerPowerProj D (linComb D.root c) = zeroVec n) ∧
      (∀ (w μ : Fin n → Int), InCenterCochar D μ →
        dot (centerPowerProj D w) μ = D.detC * dot w μ)) ∧
    (∀ (n : Nat) (hn : 2 ≤ n),
      (∀ c1 c2 m1 m2,
        glnIsogenyCharMap n c1 m1 = glnIsogenyCharMap n c2 m2 → c1 = c2 ∧ m1 = m2) ∧
      (∀ w : Fin n → Int,
        (∃ c m, w = glnIsogenyCharMap n c m) ↔
        (∃ q : Int, finSumInt w = Int.ofNat n * q)) ∧
      (∀ w : Fin n → Int, ∃ c m, vecScale (Int.ofNat n) w = glnIsogenyCharMap n c m) ∧
      (¬ ∃ c m, stdBasis (⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩ : Fin n) =
        glnIsogenyCharMap n c m) ∧
      dot (glnDet n) (glnDet n) = Int.ofNat n) :=
  ⟨part1, part2, part3, part4⟩

end OMA.X195w6A

theorem OMA.solution : type_of% @OMA.S_mo_320676.main := OMA.X195w6A.solution'
