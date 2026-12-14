import OMAReductions.R_oeis_a284815_R2

/-!
步骤 oeis-a284815.R2.H1 的形式化证明：
对任意 26 ≤ n < 97，首先利用模 10、20、100、200、400 及 32、64 推出基础整除因子 baseM n ∣ r；
接着通过受迫零余数传播得到更强整除因子 M ∣ r，直接排除 37 个满足 (n + 1) ∣ M 的情形；
对剩余 34 个情形，将各位非零数字表示为有界整数变量 y_i ∈ [0, U_i]，由同余式 S ≡ r (mod L)
经对偶格 LLL 乘子 w_r 导出精确整数线性方程组 ∑ b_{r,j} y_j = 0，再模小素数 p0 线性组合推出
所有影响 r % (n + 1) 的变量均为 0，与 0 < r % (n + 1) 矛盾。
-/

namespace OMA.Proof_oeis_a284815_R2_H1

open Finset

private structure VarCert where
  kind : ℕ
  q : ℕ
  step : ℕ
  upper : ℕ
  cModL : ℕ
  eModL : ℕ
  deriving Inhabited

private inductive CaseCert where
  | dead (n : ℕ) (adds : List ℕ)
  | alive (n : ℕ) (adds : List ℕ) (L : ℕ) (vars : List VarCert)
      (ws : List ℕ) (p0 : ℕ) (tcombs : List (ℕ × List ℕ))
  deriving Inhabited

private def caseN : CaseCert → ℕ
  | CaseCert.dead n _ => n
  | CaseCert.alive n _ _ _ _ _ _ => n

private def lcmRange : ℕ → ℕ
  | 0 => 1
  | k + 1 => if k + 1 < 2 then 1 else Nat.lcm (lcmRange k) (k + 1)

private def baseM (n : ℕ) : ℕ :=
  if 64 ≤ n + 1 then 4800 else if 32 ≤ n + 1 then 2400 else 1200

private def canForceZero (N M m : ℕ) : Bool :=
  decide (2 ≤ m ∧ m ≤ N) &&
  (List.range 9).all fun i =>
    let x := i + 1
    (List.range (N / m)).any fun t =>
      let km := (t + 1) * m
      (List.range 10).all fun y =>
        decide (!(Nat.gcd km M ∣ y) || y % m != x)

private def forceDivs (N : ℕ) : ℕ → List ℕ → ℕ
  | M, [] => M
  | M, m :: ms =>
    if canForceZero N M m then forceDivs N (Nat.lcm M m) ms else M

private def digitCoeff (v : VarCert) (m : ℕ) : ℕ :=
  if v.kind == 0 then if m % v.q == 0 then v.step else 0
  else if v.kind == 1 then if m == 7 || m == 14 then 2 else if m == 21 then 9 else 0
  else if v.kind == 2 then if m == 7 || m == 14 || m == 21 then 6 else 0
  else if v.kind == 3 then if m == 9 || m == 18 || m == 27 then 6 else 0
  else if m == 27 then 9 else 0

private def evalVar (r : ℕ) (v : VarCert) : ℕ :=
  if v.kind == 0 then (r % v.q) / v.step
  else if v.kind == 1 then if r % 7 == 2 then 1 else 0
  else if v.kind == 2 then if r % 7 == 6 then 1 else 0
  else if v.kind == 3 then if r % 9 == 6 then 1 else 0
  else if r % 27 == 9 then 1 else 0

private def stepBound (N M q : ℕ) : ℕ :=
  ((List.range (N / q)).map fun t => Nat.gcd ((t + 1) * q) M).foldl Nat.lcm 1

private def pow10ModAux (L cur : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => cur :: pow10ModAux L (cur * 10 % L) k

private def cSumFromPow10Aux (L j : ℕ) (v : VarCert) : List ℕ → ℕ
  | [] => 0
  | p :: ps => (digitCoeff v (j + 2) * p + cSumFromPow10Aux L (j + 1) v ps) % L

private def checkVarBasic (N M L : ℕ) (p10 : List ℕ) (v : VarCert) : Bool :=
  (v.cModL == cSumFromPow10Aux L 0 v p10) &&
  if v.kind == 0 then
    decide (10 ≤ v.q ∧ v.q ≤ N ∧ 0 < v.step) &&
    (stepBound N M v.q % v.step == 0) &&
    (v.upper == 9 / v.step)
  else
    decide (v.kind ≤ 4 ∧ v.upper = 1)

private def checkDigitAt (M : ℕ) (vars : List VarCert) (m : ℕ) : Bool :=
  vars.all (fun v => v.eModL % m == digitCoeff v m % m) &&
  if M % m == 0 then
    vars.all fun v => digitCoeff v m == 0
  else if (m == 7 || m == 14 || m == 21) && M % 7 != 0 then
    (vars.countP (fun v => v.kind == 1) == 1) &&
    (vars.countP (fun v => v.kind == 2) == 1) &&
    vars.all (fun v => v.kind == 1 || v.kind == 2 || digitCoeff v m == 0)
  else if (m == 9 || m == 18 || m == 27) && M % 9 != 0 then
    (vars.countP (fun v => v.kind == 3) == 1) &&
    (vars.countP (fun v => v.kind == 4) == 1) &&
    vars.all (fun v => v.kind == 3 || v.kind == 4 || digitCoeff v m == 0)
  else
    let hits := vars.filter fun v => digitCoeff v m != 0
    (hits.length == 1) && hits.all (fun v => v.kind == 0)

private def centerMod (x L : ℕ) : ℤ :=
  let m := x % L
  if 2 * m ≤ L then (m : ℤ) else (m : ℤ) - (L : ℤ)

private def posBound : List ℤ → List VarCert → ℤ
  | b :: bs, v :: vs => (if 0 < b then b * (v.upper : ℤ) else 0) + posBound bs vs
  | _, _ => 0

private def negBound : List ℤ → List VarCert → ℤ
  | b :: bs, v :: vs => (if b < 0 then (-b) * (v.upper : ℤ) else 0) + negBound bs vs
  | _, _ => 0

private def colCombMod (p0 : ℤ) (j : ℕ) : List ℕ → List (List ℤ) → ℤ
  | c :: cs, row :: rows => ((c : ℤ) * row.getD j 0 + colCombMod p0 j cs rows) % p0
  | _, _ => 0

private def checkDual (N L : ℕ) (vars : List VarCert) (ws : List ℕ)
    (p0 : ℕ) (tcombs : List (ℕ × List ℕ)) : Bool :=
  let hs := vars.map fun v => (v.cModL + L - v.eModL % L) % L
  let rows := ws.map fun w => hs.map fun h => centerMod (w * h) L
  decide (0 < L ∧ 9 < p0) &&
  rows.all (fun row => decide (posBound row vars < (L : ℤ) ∧ negBound row vars < (L : ℤ))) &&
  tcombs.all (fun tc =>
    (tc.2.length == rows.length) &&
    (List.range vars.length).all fun j =>
      colCombMod (p0 : ℤ) j tc.2 rows == if j == tc.1 then 1 else 0) &&
  (List.range vars.length).all fun j =>
    (digitCoeff (vars.getD j default) N == 0) || tcombs.any (fun tc => tc.1 == j)

private def checkCase : CaseCert → Bool
  | CaseCert.dead n adds =>
    let N := n + 1
    let M := forceDivs N (baseM n) adds
    decide (26 ≤ n ∧ n < 97) && (M % N == 0)
  | CaseCert.alive n adds L vars ws p0 tcombs =>
    let N := n + 1
    let M := forceDivs N (baseM n) adds
    let p10 := pow10ModAux L (1 % L) n
    decide (26 ≤ n ∧ n < 97) &&
    (L == lcmRange N) &&
    vars.all (checkVarBasic N M L p10) &&
    (List.range n).all (fun j => checkDigitAt M vars (j + 2)) &&
    checkDual N L vars ws p0 tcombs

private def checkTableAux (idx : ℕ) : List CaseCert → Bool
  | [] => idx == 97
  | c :: cs => (caseN c == idx) && checkCase c && checkTableAux (idx + 1) cs

-- ---- 基础引理 ----

private lemma lcmRange_eq : ∀ k : ℕ, lcmRange k = (Finset.Icc 2 k).lcm id
  | 0 => by simp [lcmRange]
  | 1 => by simp [lcmRange]
  | k + 2 => by
    have ih := lcmRange_eq (k + 1)
    unfold lcmRange
    have hlt : ¬ (k + 2 < 2) := by omega
    simp only [hlt, ↓reduceIte, ih]
    rw [show Finset.Icc 2 (k + 2) = insert (k + 2) (Finset.Icc 2 (k + 1)) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.lcm_insert, Nat.lcm_comm]
    rfl

private lemma dvd_mod_of_dvd {a b d : ℕ} (hda : d ∣ a) (hdb : d ∣ b) : d ∣ a % b := by
  have h := Nat.div_add_mod a b
  have h1 : d ∣ b * (a / b) := dvd_mul_of_dvd_left hdb (a / b)
  exact (Nat.dvd_add_right h1).mp (h.symm ▸ hda)

private lemma S_mod_trunc {n r d k : ℕ} (hk : k ≤ n) (hd : d ∣ 10 ^ k) :
    (∑ j ∈ range n, r % (j + 2) * 10 ^ j) % d =
      (∑ j ∈ range k, r % (j + 2) * 10 ^ j) % d := by
  have hsplit : range n = range k ∪ (range n \ range k) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_range]
    omega
  have hdisj : Disjoint (range k) (range n \ range k) := disjoint_sdiff_self_right
  rw [hsplit, Finset.sum_union hdisj]
  have hdvd : d ∣ ∑ j ∈ range n \ range k, r % (j + 2) * 10 ^ j := by
    refine Finset.dvd_sum fun j hj => ?_
    have hjk : k ≤ j := by
      simp only [Finset.mem_sdiff, Finset.mem_range] at hj
      omega
    exact dvd_mul_of_dvd_right (dvd_trans hd (Nat.pow_dvd_pow 10 hjk)) _
  obtain ⟨t, ht⟩ := hdvd
  rw [ht, Nat.add_mul_mod_self_left]

private lemma dvd_1200 {n r : ℕ} (hn : 26 ≤ n)
    (hrem : ∀ j < n, r % (j + 2) < 10)
    (hS : (∑ j ∈ range n, r % (j + 2) * 10 ^ j) % (Finset.Icc 2 (n + 1)).lcm id = r) :
    1200 ∣ r := by
  let L := (Finset.Icc 2 (n + 1)).lcm id
  let S := ∑ j ∈ range n, r % (j + 2) * 10 ^ j
  have hL : ∀ m, 2 ≤ m → m ≤ n + 1 → m ∣ L := fun m h1 h2 =>
    Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  have hrm : ∀ m, 2 ≤ m → m ≤ n + 1 → r % m < 10 := fun m h1 h2 => by
    have := hrem (m - 2) (by omega)
    rwa [show m - 2 + 2 = m by omega] at this
  have hmod : ∀ d, d ∣ L → S % d = r % d := fun d hd => by
    calc S % d = (S % L) % d := (Nat.mod_mod_of_dvd S hd).symm
      _ = r % d := by rw [hS]
  have h10L : 10 ∣ L := hL 10 (by omega) (by omega)
  have h100L : 100 ∣ L :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) (hL 4 (by omega) (by omega)) (hL 25 (by omega) (by omega))
  have h200L : 200 ∣ L :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) (hL 8 (by omega) (by omega)) (hL 25 (by omega) (by omega))
  have h400L : 400 ∣ L :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) (hL 16 (by omega) (by omega)) (hL 25 (by omega) (by omega))
  have hr10 : r % 10 = r % 2 := by
    have h1 := (hmod 10 h10L).symm.trans (S_mod_trunc (n := n) (r := r) (d := 10) (k := 1) (by omega) (by decide))
    simp only [Finset.sum_range_one, pow_zero, mul_one] at h1
    omega
  have hr20_lt : r % 20 < 10 := hrm 20 (by omega) (by omega)
  have hr25_lt : r % 25 < 10 := hrm 25 (by omega) (by omega)
  have hr24_lt : r % 24 < 10 := hrm 24 (by omega) (by omega)
  have hr100 : r % 100 = r % 2 + 10 * (r % 3) := by
    have h1 := (hmod 100 h100L).symm.trans (S_mod_trunc (n := n) (r := r) (d := 100) (k := 2) (by omega) (by decide))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, mul_one] at h1
    rw [show (1 : ℕ) + 2 = 3 by rfl] at h1
    omega
  have hr3 : r % 3 = 0 := by
    have h20 : r % 20 = (r % 100) % 20 := (Nat.mod_mod_of_dvd r (by decide)).symm
    have h25 : r % 25 = (r % 100) % 25 := (Nat.mod_mod_of_dvd r (by decide)).symm
    have hxy : ∀ x < 2, ∀ y < 3, (x + 10 * y) % 20 < 10 → (x + 10 * y) % 25 < 10 → y = 0 := by decide
    exact hxy (r % 2) (by omega) (r % 3) (by omega)
      (by rw [← hr100, ← h20]; exact hr20_lt) (by rw [← hr100, ← h25]; exact hr25_lt)
  have hr4 : r % 4 = r % 2 := by
    have h4 : r % 4 = (r % 100) % 4 := (Nat.mod_mod_of_dvd r (by decide)).symm
    omega
  have hr200 : r % 200 = 101 * (r % 2) := by
    have h1 := (hmod 200 h200L).symm.trans (S_mod_trunc (n := n) (r := r) (d := 200) (k := 3) (by omega) (by decide))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, mul_one] at h1
    rw [show (1 : ℕ) + 2 = 3 by rfl, show (2 : ℕ) + 2 = 4 by rfl, hr3, hr4] at h1
    norm_num at h1
    omega
  have hr2 : r % 2 = 0 := by
    have h8 : r % 8 = (r % 200) % 8 := (Nat.mod_mod_of_dvd r (by decide)).symm
    have h24_3 : r % 3 = (r % 24) % 3 := (Nat.mod_mod_of_dvd r (by decide)).symm
    have h24_8 : r % 8 = (r % 24) % 8 := (Nat.mod_mod_of_dvd r (by decide)).symm
    omega
  have hr5 : r % 5 = 0 := by
    have h5 : r % 5 = (r % 100) % 5 := (Nat.mod_mod_of_dvd r (by decide)).symm
    omega
  have hr400 : r % 400 = 0 := by
    have h1 := (hmod 400 h400L).symm.trans (S_mod_trunc (n := n) (r := r) (d := 400) (k := 4) (by omega) (by decide))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, mul_one] at h1
    rw [show (1 : ℕ) + 2 = 3 by rfl, show (2 : ℕ) + 2 = 4 by rfl, show (3 : ℕ) + 2 = 5 by rfl,
      hr4, hr2, hr3, hr5] at h1
    simpa using h1
  rw [show (1200 : ℕ) = Nat.lcm 400 3 by decide]
  exact Nat.lcm_dvd (Nat.dvd_of_mod_eq_zero hr400) (Nat.dvd_of_mod_eq_zero hr3)

private lemma baseM_dvd {n r : ℕ} (hn : 26 ≤ n)
    (hrem : ∀ j < n, r % (j + 2) < 10)
    (hS : (∑ j ∈ range n, r % (j + 2) * 10 ^ j) % (Finset.Icc 2 (n + 1)).lcm id = r) :
    baseM n ∣ r := by
  have h1200 : 1200 ∣ r := dvd_1200 hn hrem hS
  have hr2 : r % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide) h1200)
  have hr3 : r % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide) h1200)
  have hr4 : r % 4 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide) h1200)
  have hr5 : r % 5 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide) h1200)
  have hr6 : r % 6 = 0 := Nat.mod_eq_zero_of_dvd (dvd_trans (by decide) h1200)
  let L := (Finset.Icc 2 (n + 1)).lcm id
  let S := ∑ j ∈ range n, r % (j + 2) * 10 ^ j
  have hL : ∀ m, 2 ≤ m → m ≤ n + 1 → m ∣ L := fun m h1 h2 =>
    Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  have hrm : ∀ m, 2 ≤ m → m ≤ n + 1 → r % m < 10 := fun m h1 h2 => by
    have := hrem (m - 2) (by omega)
    rwa [show m - 2 + 2 = m by omega] at this
  have hmod : ∀ d, d ∣ L → S % d = r % d := fun d hd => by
    calc S % d = (S % L) % d := (Nat.mod_mod_of_dvd S hd).symm
      _ = r % d := by rw [hS]
  unfold baseM
  split_ifs with h64 h32
  · have hr7 : r % 7 = 0 := by
      have h14 := hrm 14 (by omega) (by omega)
      have h21 := hrm 21 (by omega) (by omega)
      have h28 := hrm 28 (by omega) (by omega)
      have h14_2 : r % 14 % 2 = 0 := by rw [Nat.mod_mod_of_dvd r (by decide)]; exact hr2
      have h21_3 : r % 21 % 3 = 0 := by rw [Nat.mod_mod_of_dvd r (by decide)]; exact hr3
      have h28_4 : r % 28 % 4 = 0 := by rw [Nat.mod_mod_of_dvd r (by decide)]; exact hr4
      have h14_7 : r % 14 % 7 = r % 7 := Nat.mod_mod_of_dvd r (by decide)
      have h21_7 : r % 21 % 7 = r % 7 := Nat.mod_mod_of_dvd r (by decide)
      have h28_7 : r % 28 % 7 = r % 7 := Nat.mod_mod_of_dvd r (by decide)
      have hdec : ∀ a : Fin 10, ∀ b : Fin 10, ∀ c : Fin 10,
          a.val % 2 = 0 → b.val % 3 = 0 → c.val % 4 = 0 →
          a.val % 7 = b.val % 7 → b.val % 7 = c.val % 7 → a.val % 7 = 0 := by decide
      rw [← h14_7]
      exact hdec ⟨r % 14, h14⟩ ⟨r % 21, h21⟩ ⟨r % 28, h28⟩ h14_2 h21_3 h28_4
        (h14_7.trans h21_7.symm) (h21_7.trans h28_7.symm)
    have h64L : 64 ∣ L := hL 64 (by omega) h64
    have hr64 : r % 64 = 0 := by
      have h1 := (hmod 64 h64L).symm.trans (S_mod_trunc (n := n) (r := r) (d := 64) (k := 6) (by omega) (by decide))
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
      rw [show (0 : ℕ) + 2 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl, show (2 : ℕ) + 2 = 4 by rfl,
        show (3 : ℕ) + 2 = 5 by rfl, show (4 : ℕ) + 2 = 6 by rfl, show (5 : ℕ) + 2 = 7 by rfl,
        hr2, hr3, hr4, hr5, hr6, hr7] at h1
      simpa using h1
    rw [show (4800 : ℕ) = Nat.lcm 1200 64 by decide]
    exact Nat.lcm_dvd h1200 (Nat.dvd_of_mod_eq_zero hr64)
  · have h32L : 32 ∣ L := hL 32 (by omega) h32
    have hr32 : r % 32 = 0 := by
      have h1 := (hmod 32 h32L).symm.trans (S_mod_trunc (n := n) (r := r) (d := 32) (k := 5) (by omega) (by decide))
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
      rw [show (0 : ℕ) + 2 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl, show (2 : ℕ) + 2 = 4 by rfl,
        show (3 : ℕ) + 2 = 5 by rfl, show (4 : ℕ) + 2 = 6 by rfl,
        hr2, hr3, hr4, hr5, hr6] at h1
      simpa using h1
    rw [show (2400 : ℕ) = Nat.lcm 1200 32 by decide]
    exact Nat.lcm_dvd h1200 (Nat.dvd_of_mod_eq_zero hr32)
  · exact h1200

private lemma canForceZero_sound {n r M m : ℕ}
    (hrem : ∀ j < n, r % (j + 2) < 10) (hM : M ∣ r)
    (hok : canForceZero (n + 1) M m = true) : m ∣ r := by
  unfold canForceZero at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne] at hok
  obtain ⟨⟨hm2, hmN⟩, hall⟩ := hok
  by_contra hndvd
  have hrm_pos : 0 < r % m := Nat.pos_of_ne_zero fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
  have hrm_lt : r % m < 10 := by
    have := hrem (m - 2) (by omega)
    rwa [show m - 2 + 2 = m by omega] at this
  obtain ⟨t, ht, hbad⟩ := hall (r % m - 1) (by omega)
  have hkm2 : 2 ≤ (t + 1) * m := by nlinarith
  have hkmN : (t + 1) * m ≤ n + 1 := by
    have h1 : t + 1 ≤ (n + 1) / m := by omega
    exact le_trans (Nat.mul_le_mul_right m h1) (Nat.div_mul_le_self (n + 1) m)
  have hy_lt : r % ((t + 1) * m) < 10 := by
    have := hrem ((t + 1) * m - 2) (by omega)
    rwa [show (t + 1) * m - 2 + 2 = (t + 1) * m by omega] at this
  have hspec := hbad (r % ((t + 1) * m)) hy_lt
  have hgdvd : Nat.gcd ((t + 1) * m) M ∣ r % ((t + 1) * m) :=
    dvd_mod_of_dvd (dvd_trans (Nat.gcd_dvd_right _ _) hM) (Nat.gcd_dvd_left _ _)
  have hymod : r % ((t + 1) * m) % m = r % m := Nat.mod_mod_of_dvd r (dvd_mul_left m (t + 1))
  rcases hspec with hnot | hne
  · exact (of_decide_eq_false hnot) hgdvd
  · omega

private lemma forceDivs_dvd {n r : ℕ} (hrem : ∀ j < n, r % (j + 2) < 10) :
    ∀ (adds : List ℕ) (M : ℕ), M ∣ r → forceDivs (n + 1) M adds ∣ r
  | [], M, hM => hM
  | m :: ms, M, hM => by
    unfold forceDivs
    split_ifs with h
    · exact forceDivs_dvd hrem ms (Nat.lcm M m) (Nat.lcm_dvd hM (canForceZero_sound hrem hM h))
    · exact hM

private lemma baseM_1200_dvd (n : ℕ) : 1200 ∣ baseM n := by
  unfold baseM
  split_ifs <;> decide

private lemma forceDivs_dvd_init (N : ℕ) : ∀ (adds : List ℕ) (M : ℕ), M ∣ forceDivs N M adds
  | [], M => dvd_refl M
  | m :: ms, M => by
    unfold forceDivs
    split_ifs
    · exact dvd_trans (Nat.dvd_lcm_left M m) (forceDivs_dvd_init N ms _)
    · exact dvd_refl M

private lemma stepBound_dvd {n r M q : ℕ}
    (hrem : ∀ j < n, r % (j + 2) < 10) (hM : M ∣ r) (hq10 : 10 ≤ q) :
    stepBound (n + 1) M q ∣ r % q := by
  have hfold : ∀ (l : List ℕ) (acc : ℕ), acc ∣ r % q →
      (∀ d ∈ l, d ∣ r % q) → l.foldl Nat.lcm acc ∣ r % q := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons d ds ih =>
      intro acc hacc hall
      exact ih (Nat.lcm acc d) (Nat.lcm_dvd hacc (hall d (List.mem_cons_self ..)))
        (fun x hx => hall x (List.mem_cons_of_mem d hx))
  refine hfold _ 1 (one_dvd _) ?_
  intro d hd
  simp only [List.mem_map, List.mem_range] at hd
  obtain ⟨t, ht, rfl⟩ := hd
  have hkm2 : 2 ≤ (t + 1) * q := by nlinarith
  have hkmN : (t + 1) * q ≤ n + 1 :=
    le_trans (Nat.mul_le_mul_right q (by omega : t + 1 ≤ (n + 1) / q)) (Nat.div_mul_le_self (n + 1) q)
  have hkm_lt : r % ((t + 1) * q) < 10 := by
    have := hrem ((t + 1) * q - 2) (by omega)
    rwa [show (t + 1) * q - 2 + 2 = (t + 1) * q by omega] at this
  have heq : r % ((t + 1) * q) = r % q := by
    have h1 := Nat.mod_mod_of_dvd r (dvd_mul_left q (t + 1))
    rw [Nat.mod_eq_of_lt (by omega : r % ((t + 1) * q) < q)] at h1
    exact h1
  rw [← heq]
  exact dvd_mod_of_dvd (dvd_trans (Nat.gcd_dvd_right _ _) hM) (Nat.gcd_dvd_left _ _)

private lemma evalVar_le_upper {n r M L : ℕ} {p10 : List ℕ} {v : VarCert}
    (hrem : ∀ j < n, r % (j + 2) < 10)
    (hv : checkVarBasic (n + 1) M L p10 v = true) :
    evalVar r v ≤ v.upper ∧ v.upper ≤ 9 := by
  unfold checkVarBasic at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨_, hrest⟩ := hv
  by_cases h0 : v.kind = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
    obtain ⟨⟨⟨hq10, hqN, _⟩, _⟩, hup⟩ := hrest
    have hlt : r % v.q < 10 := by
      have := hrem (v.q - 2) (by omega)
      rwa [show v.q - 2 + 2 = v.q by omega] at this
    unfold evalVar
    simp only [h0, beq_self_eq_true, ↓reduceIte]
    rw [hup]
    exact ⟨Nat.div_le_div_right (by omega), Nat.div_le_self 9 v.step⟩
  · have h0b : (v.kind == 0) = false := beq_false_of_ne h0
    simp only [h0b, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hrest
    obtain ⟨_, hup⟩ := hrest
    unfold evalVar
    simp only [h0b, Bool.false_eq_true, ↓reduceIte]
    rw [hup]
    constructor
    · split_ifs <;> omega
    · omega

private lemma list_sum_eq_single_of_filter_length_one {α : Type*} (l : List α)
    (f : α → ℕ) (h : (l.filter (fun x => f x != 0)).length = 1) :
    ∀ x ∈ l, f x ≠ 0 → (l.map f).sum = f x := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    intro x hx hfx
    by_cases hfa : f a = 0
    · have hf : (a :: as).filter (fun y => f y != 0) = as.filter (fun y => f y != 0) := by
        simp [hfa]
      rw [hf] at h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (hfx hfa).elim
      · simp only [List.map_cons, List.sum_cons, hfa, zero_add]
        exact ih h x hx' hfx
    · have hf : (a :: as).filter (fun y => f y != 0) = a :: as.filter (fun y => f y != 0) := by
        simp [hfa]
      rw [hf, List.length_cons] at h
      have hempty : as.filter (fun y => f y != 0) = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hall0 : ∀ y ∈ as, f y = 0 := by
        intro y hy
        by_contra hfy
        have : y ∈ as.filter (fun z => f z != 0) := List.mem_filter.mpr ⟨hy, by simp [hfy]⟩
        rw [hempty] at this
        simp at this
      have hsum0 : (as.map f).sum = 0 := by
        have : as.map f = List.replicate as.length 0 := by
          apply List.eq_replicate_iff.mpr
          refine ⟨by simp, fun z hz => ?_⟩
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
          exact hall0 y hy
        rw [this]; simp
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp [hsum0]
      · exact (hfx (hall0 x hx')).elim

private lemma list_sum_pair_of_countP {α : Type*} (l : List α) (p1 p2 : α → Bool)
    (f : α → ℕ) (v1 v2 : ℕ)
    (hdisj : ∀ x ∈ l, !(p1 x && p2 x) = true)
    (hc1 : l.countP p1 = 1) (hc2 : l.countP p2 = 1)
    (hf1 : ∀ x ∈ l, p1 x = true → f x = v1)
    (hf2 : ∀ x ∈ l, p2 x = true → f x = v2)
    (hf0 : ∀ x ∈ l, p1 x = false → p2 x = false → f x = 0) :
    (l.map f).sum = v1 + v2 := by
  have hgeneral : ∀ (s : List α),
      (∀ x ∈ s, !(p1 x && p2 x) = true) →
      (∀ x ∈ s, p1 x = true → f x = v1) →
      (∀ x ∈ s, p2 x = true → f x = v2) →
      (∀ x ∈ s, p1 x = false → p2 x = false → f x = 0) →
      (s.map f).sum = s.countP p1 * v1 + s.countP p2 * v2 := by
    intro s
    induction s with
    | nil => intros; simp
    | cons a as ih =>
      intro hd h1 h2 h0
      have ih' := ih
        (fun x hx => hd x (List.mem_cons_of_mem a hx))
        (fun x hx => h1 x (List.mem_cons_of_mem a hx))
        (fun x hx => h2 x (List.mem_cons_of_mem a hx))
        (fun x hx => h0 x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, List.sum_cons, List.countP_cons, ih']
      cases hp1 : p1 a <;> cases hp2 : p2 a
      · have hfa := h0 a (List.mem_cons_self ..) hp1 hp2
        simp [hfa]
      · have hfa := h2 a (List.mem_cons_self ..) hp2
        simp [hfa]; ring
      · have hfa := h1 a (List.mem_cons_self ..) hp1
        simp [hfa]; ring
      · have := hd a (List.mem_cons_self ..)
        simp [hp1, hp2] at this
  have := hgeneral l hdisj hf1 hf2 hf0
  rw [hc1, hc2] at this
  simpa using this

private lemma mod7_cases (a b : ℕ) (ha : a < 10) (ha2 : a % 2 = 0)
    (hb : b < 10) (hb3 : b % 3 = 0) (hab : a % 7 = b % 7) :
    (a % 7 = 0 ∧ a = 0 ∧ b = 0) ∨ (a % 7 = 2 ∧ a = 2 ∧ b = 9) ∨ (a % 7 = 6 ∧ a = 6 ∧ b = 6) := by
  have h : ∀ a : Fin 10, ∀ b : Fin 10, a.val % 2 = 0 → b.val % 3 = 0 → a.val % 7 = b.val % 7 →
      (a.val % 7 = 0 ∧ a.val = 0 ∧ b.val = 0) ∨ (a.val % 7 = 2 ∧ a.val = 2 ∧ b.val = 9) ∨
      (a.val % 7 = 6 ∧ a.val = 6 ∧ b.val = 6) := by decide
  exact h ⟨a, ha⟩ ⟨b, hb⟩ ha2 hb3 hab

private lemma mod9_cases (a b : ℕ) (ha : a < 10) (ha6 : a % 6 = 0)
    (hb : b < 10) (hab : a % 9 = b % 9) :
    (a % 9 = 0 ∧ a = 0 ∧ b = 0) ∨ (a % 9 = 0 ∧ a = 0 ∧ b = 9) ∨ (a % 9 = 6 ∧ a = 6 ∧ b = 6) := by
  have h : ∀ a : Fin 10, ∀ b : Fin 10, a.val % 6 = 0 → a.val % 9 = b.val % 9 →
      (a.val % 9 = 0 ∧ a.val = 0 ∧ b.val = 0) ∨ (a.val % 9 = 0 ∧ a.val = 0 ∧ b.val = 9) ∨
      (a.val % 9 = 6 ∧ a.val = 6 ∧ b.val = 6) := by decide
  exact h ⟨a, ha⟩ ⟨b, hb⟩ ha6 hab

private lemma digit_decomp_at {n r M L m : ℕ} {p10 : List ℕ} {vars : List VarCert}
    (hn : 26 ≤ n) (hm2 : 2 ≤ m) (hmN : m ≤ n + 1)
    (hrem : ∀ j < n, r % (j + 2) < 10) (hM : M ∣ r) (h1200 : 1200 ∣ M)
    (hvars : vars.all (checkVarBasic (n + 1) M L p10) = true)
    (hdig : checkDigitAt M vars m = true) :
    r % m = (vars.map fun v => digitCoeff v m * evalVar r v).sum := by
  have hrm : ∀ k, 2 ≤ k → k ≤ n + 1 → r % k < 10 := fun k h1 h2 => by
    have := hrem (k - 2) (by omega)
    rwa [show k - 2 + 2 = k by omega] at this
  unfold checkDigitAt at hdig
  simp only [Bool.and_eq_true] at hdig
  obtain ⟨_, hbranch⟩ := hdig
  split_ifs at hbranch with hMm h7 h9
  · have hmdvd : m ∣ r := dvd_trans (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hMm)) hM
    rw [Nat.mod_eq_zero_of_dvd hmdvd]
    symm
    have hzero : ∀ v ∈ vars, digitCoeff v m * evalVar r v = 0 := by
      intro v hv
      have h0 := beq_iff_eq.mp (List.all_eq_true.mp hbranch v hv)
      simp [h0]
    have : (vars.map fun v => digitCoeff v m * evalVar r v) = List.replicate vars.length 0 := by
      apply List.eq_replicate_iff.mpr
      refine ⟨by simp, fun z hz => ?_⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
      exact hzero v hv
    rw [this]; simp
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hbranch
    obtain ⟨⟨hc1, hc2⟩, hall⟩ := hbranch
    have h2r : 2 ∣ r := dvd_trans (dvd_trans (by decide : 2 ∣ 1200) h1200) hM
    have h3r : 3 ∣ r := dvd_trans (dvd_trans (by decide : 3 ∣ 1200) h1200) hM
    have hr14 := hrm 14 (by omega) (by omega)
    have hr21 := hrm 21 (by omega) (by omega)
    have hsum := list_sum_pair_of_countP vars (fun v => v.kind == 1) (fun v => v.kind == 2)
      (fun v => digitCoeff v m * evalVar r v)
      ((if m = 7 ∨ m = 14 then 2 else if m = 21 then 9 else 0) * (if r % 7 = 2 then 1 else 0))
      ((if (m = 7 ∨ m = 14) ∨ m = 21 then 6 else 0) * (if r % 7 = 6 then 1 else 0))
      (fun v _ => by rcases eq_or_ne v.kind 1 with hk | hk <;> simp [hk])
      (by simpa [List.countP_eq_length_filter] using hc1)
      (by simpa [List.countP_eq_length_filter] using hc2)
      (fun v _ hv1 => by
        have hk : v.kind = 1 := beq_iff_eq.mp hv1
        simp [digitCoeff, evalVar, hk])
      (fun v _ hv2 => by
        have hk : v.kind = 2 := beq_iff_eq.mp hv2
        simp [digitCoeff, evalVar, hk])
      (fun v hv hv1 hv2 => by
        have hk1 : v.kind ≠ 1 := by simpa using hv1
        have hk2 : v.kind ≠ 2 := by simpa using hv2
        rcases hall v hv with (h | h) | h
        · exact (hk1 h).elim
        · exact (hk2 h).elim
        · simp [h])
    rw [hsum]
    have h14_2 : r % 14 % 2 = 0 := by rw [Nat.mod_mod_of_dvd r (by decide)]; exact Nat.mod_eq_zero_of_dvd h2r
    have h21_3 : r % 21 % 3 = 0 := by rw [Nat.mod_mod_of_dvd r (by decide)]; exact Nat.mod_eq_zero_of_dvd h3r
    have h14_7 : r % 14 % 7 = r % 7 := Nat.mod_mod_of_dvd r (by decide)
    have h21_7 : r % 21 % 7 = r % 7 := Nat.mod_mod_of_dvd r (by decide)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h7
    rcases mod7_cases (r % 14) (r % 21) hr14 h14_2 hr21 h21_3 (h14_7.trans h21_7.symm) with
      ⟨h7v, h14v, h21v⟩ | ⟨h7v, h14v, h21v⟩ | ⟨h7v, h14v, h21v⟩ <;>
    · rw [h14_7] at h7v
      rcases h7.1 with (rfl | rfl) | rfl <;> simp [h7v, h14v, h21v]
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hbranch
    obtain ⟨⟨hc3, hc4⟩, hall⟩ := hbranch
    have h6r : 6 ∣ r := dvd_trans (dvd_trans (by decide : 6 ∣ 1200) h1200) hM
    have hr18 := hrm 18 (by omega) (by omega)
    have hr27 := hrm 27 (by omega) (by omega)
    have hsum := list_sum_pair_of_countP vars (fun v => v.kind == 3) (fun v => v.kind == 4)
      (fun v => digitCoeff v m * evalVar r v)
      ((if (m = 9 ∨ m = 18) ∨ m = 27 then 6 else 0) * (if r % 9 = 6 then 1 else 0))
      ((if m = 27 then 9 else 0) * (if r % 27 = 9 then 1 else 0))
      (fun v _ => by rcases eq_or_ne v.kind 3 with hk | hk <;> simp [hk])
      (by simpa [List.countP_eq_length_filter] using hc3)
      (by simpa [List.countP_eq_length_filter] using hc4)
      (fun v _ hv3 => by
        have hk : v.kind = 3 := beq_iff_eq.mp hv3
        simp [digitCoeff, evalVar, hk])
      (fun v _ hv4 => by
        have hk : v.kind = 4 := beq_iff_eq.mp hv4
        simp [digitCoeff, evalVar, hk])
      (fun v hv hv3 hv4 => by
        have hk3 : v.kind ≠ 3 := by simpa using hv3
        have hk4 : v.kind ≠ 4 := by simpa using hv4
        rcases hall v hv with (h | h) | h
        · exact (hk3 h).elim
        · exact (hk4 h).elim
        · simp [h])
    rw [hsum]
    have h18_6 : r % 18 % 6 = 0 := by rw [Nat.mod_mod_of_dvd r (by decide)]; exact Nat.mod_eq_zero_of_dvd h6r
    have h18_9 : r % 18 % 9 = r % 9 := Nat.mod_mod_of_dvd r (by decide)
    have h27_9 : r % 27 % 9 = r % 9 := Nat.mod_mod_of_dvd r (by decide)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h9
    rcases mod9_cases (r % 18) (r % 27) hr18 h18_6 hr27 (h18_9.trans h27_9.symm) with
      ⟨h9v, h18v, h27v⟩ | ⟨h9v, h18v, h27v⟩ | ⟨h9v, h18v, h27v⟩ <;>
    · rw [h18_9] at h9v
      rcases h9.1 with (rfl | rfl) | rfl <;> simp [h9v, h18v, h27v]
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hbranch
    obtain ⟨hlen, hall0⟩ := hbranch
    have hne_nil : vars.filter (fun v => digitCoeff v m != 0) ≠ [] := by
      intro he; simp [he] at hlen
    obtain ⟨v, hv_mem⟩ := List.exists_mem_of_ne_nil _ hne_nil
    have hv_vars : v ∈ vars := (List.mem_filter.mp hv_mem).1
    have hv_dc_ne : digitCoeff v m ≠ 0 := by
      have := (List.mem_filter.mp hv_mem).2
      simpa using this
    have hv_k0 : v.kind = 0 := hall0 v hv_mem
    have hvb := List.all_eq_true.mp hvars v hv_vars
    unfold checkVarBasic at hvb
    simp only [hv_k0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hvb
    obtain ⟨_, ⟨⟨hq10, hqN, hstep_pos⟩, hstep_dvd_sb⟩, _⟩ := hvb
    have hqm : v.q ∣ m := by
      unfold digitCoeff at hv_dc_ne
      simp only [hv_k0, beq_self_eq_true, ↓reduceIte] at hv_dc_ne
      by_contra hnd
      have hne0 : m % v.q ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
      simp [hne0] at hv_dc_ne
    have hstep_dvd : v.step ∣ r % v.q :=
      dvd_trans (Nat.dvd_of_mod_eq_zero hstep_dvd_sb) (stepBound_dvd hrem hM hq10)
    have hrm_eq : r % m = r % v.q := by
      have h1 := Nat.mod_mod_of_dvd r hqm
      have hlt := hrm m hm2 hmN
      rw [Nat.mod_eq_of_lt (by omega : r % m < v.q)] at h1
      exact h1
    have hval : digitCoeff v m * evalVar r v = r % m := by
      unfold digitCoeff evalVar
      simp only [hv_k0, beq_self_eq_true, ↓reduceIte, Nat.mod_eq_zero_of_dvd hqm]
      rw [Nat.mul_div_cancel' hstep_dvd, hrm_eq]
    have huniq : ∀ u, u ∈ vars.filter (fun w => digitCoeff w m != 0) → u = v := by
      cases hfl : vars.filter (fun w => digitCoeff w m != 0) with
      | nil => simp [hfl] at hlen
      | cons x xs =>
        rw [hfl] at hlen hv_mem
        have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
        subst hxs
        intro u hu
        simp only [List.mem_singleton] at hu hv_mem
        exact hu.trans hv_mem.symm
    by_cases hrm0 : r % m = 0
    · rw [hrm0]
      have hzero : ∀ u ∈ vars, digitCoeff u m * evalVar r u = 0 := by
        intro u hu
        by_cases hu0 : digitCoeff u m = 0
        · simp [hu0]
        · have huv : u = v := huniq u (List.mem_filter.mpr ⟨hu, by simp [hu0]⟩)
          rw [huv, hval, hrm0]
      symm
      have : (vars.map fun u => digitCoeff u m * evalVar r u) = List.replicate vars.length 0 := by
        apply List.eq_replicate_iff.mpr
        refine ⟨by simp, fun z hz => ?_⟩
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
        exact hzero u hu
      rw [this]; simp
    · have hfx : digitCoeff v m * evalVar r v ≠ 0 := by rw [hval]; exact hrm0
      have hflt : (vars.filter fun u => digitCoeff u m * evalVar r u != 0).length = 1 := by
        have hsub : vars.filter (fun u => digitCoeff u m * evalVar r u != 0) =
            vars.filter (fun u => digitCoeff u m != 0) := by
          apply List.filter_congr
          intro u hu
          by_cases hu0 : digitCoeff u m = 0
          · simp [hu0]
          · have huv : u = v := huniq u (List.mem_filter.mpr ⟨hu, by simp [hu0]⟩)
            rw [huv]
            have h1 : (digitCoeff v m * evalVar r v != 0) = true := bne_iff_ne.mpr hfx
            have h2 : (digitCoeff v m != 0) = true := bne_iff_ne.mpr hv_dc_ne
            rw [h1, h2]
        rw [hsub, hlen]
      rw [list_sum_eq_single_of_filter_length_one vars _ hflt v hv_vars hfx, hval]

private lemma cSumFromPow10Aux_mod (L : ℕ) (v : VarCert) :
    ∀ (k j cur : ℕ), cur % L = 10 ^ j % L →
      cSumFromPow10Aux L j v (pow10ModAux L cur k) % L =
        (∑ i ∈ range k, digitCoeff v (j + i + 2) * 10 ^ (j + i)) % L
  | 0, _, _, _ => by simp [pow10ModAux, cSumFromPow10Aux]
  | k + 1, j, cur, hcur => by
    simp only [pow10ModAux, cSumFromPow10Aux]
    have hnext : (cur * 10 % L) % L = 10 ^ (j + 1) % L := by
      rw [Nat.mod_mod, pow_succ, Nat.mul_mod, hcur, ← Nat.mul_mod]
    have ih := cSumFromPow10Aux_mod L v k (j + 1) (cur * 10 % L) hnext
    rw [Nat.mod_mod, Nat.add_mod, ih, Nat.mul_mod, hcur, ← Nat.mul_mod, ← Nat.add_mod]
    rw [Finset.sum_range_succ']
    have hshift : (∑ i ∈ range k, digitCoeff v (j + 1 + i + 2) * 10 ^ (j + 1 + i)) =
        ∑ i ∈ range k, digitCoeff v (j + (i + 1) + 2) * 10 ^ (j + (i + 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show j + 1 + i + 2 = j + (i + 1) + 2 by omega, show j + 1 + i = j + (i + 1) by omega]
    rw [hshift, add_comm]
    simp

private lemma list_map_sum_range_swap {α : Type*} (l : List α) (n : ℕ) (f : α → ℕ → ℕ) :
    (∑ j ∈ range n, (l.map fun x => f x j).sum) =
      (l.map fun x => ∑ j ∈ range n, f x j).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private lemma list_sum_mod_eq {α : Type*} (l : List α) (f g : α → ℤ) (m : ℤ)
    (h : ∀ x ∈ l, m ∣ f x - g x) :
    m ∣ (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    have heq : f a + (as.map f).sum - (g a + (as.map g).sum) =
        (f a - g a) + ((as.map f).sum - (as.map g).sum) := by ring
    rw [heq]
    exact dvd_add h1 h2

private lemma centerMod_sub_dvd (x L : ℕ) : (L : ℤ) ∣ centerMod x L - (x : ℤ) := by
  unfold centerMod
  dsimp only
  have h1 : (L : ℤ) ∣ ((x % L : ℕ) : ℤ) - (x : ℤ) := by
    have hdiv := Nat.div_add_mod x L
    refine ⟨-((x / L : ℕ) : ℤ), ?_⟩
    have hdiv_z : (L : ℤ) * (x / L : ℕ) + (x % L : ℕ) = (x : ℤ) := by exact_mod_cast hdiv
    linarith
  split_ifs
  · exact h1
  · have : ((x % L : ℕ) : ℤ) - (L : ℤ) - (x : ℤ) = (((x % L : ℕ) : ℤ) - (x : ℤ)) - (L : ℤ) := by ring
    rw [this]
    exact dvd_sub h1 (dvd_refl _)

private def zipDot : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + zipDot as bs
  | _, _ => 0

private lemma zipDot_bounds (r : ℕ) :
    ∀ (bs : List ℤ) (vs : List VarCert),
      (∀ v ∈ vs, evalVar r v ≤ v.upper) →
      -(negBound bs vs) ≤ zipDot bs (vs.map fun v => (evalVar r v : ℤ)) ∧
        zipDot bs (vs.map fun v => (evalVar r v : ℤ)) ≤ posBound bs vs
  | [], _, _ => by simp [negBound, posBound, zipDot]
  | _ :: _, [], _ => by simp [negBound, posBound, zipDot]
  | b :: bs, v :: vs, hle => by
    have hv : (evalVar r v : ℤ) ≤ (v.upper : ℤ) := by exact_mod_cast hle v (List.mem_cons_self ..)
    have hv0 : (0 : ℤ) ≤ (evalVar r v : ℤ) := Int.natCast_nonneg _
    have ih := zipDot_bounds r bs vs fun u hu => hle u (List.mem_cons_of_mem v hu)
    simp only [List.map_cons, zipDot, posBound, negBound]
    constructor
    · by_cases hbn : b < 0
      · simp only [hbn, ↓reduceIte]
        nlinarith
      · simp only [hbn, ↓reduceIte, zero_add]
        have : 0 ≤ b * (evalVar r v : ℤ) := mul_nonneg (by omega) hv0
        linarith
    · by_cases hbp : 0 < b
      · simp only [hbp, ↓reduceIte]
        nlinarith
      · simp only [hbp, ↓reduceIte, zero_add]
        have : b * (evalVar r v : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) hv0
        linarith

private lemma zipDot_eq_sum_range (bs ys : List ℤ) (hlen : bs.length = ys.length) :
    zipDot bs ys = ∑ j ∈ range ys.length, bs.getD j 0 * ys.getD j 0 := by
  induction bs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [zipDot]
    | cons _ _ => simp at hlen
  | cons b bs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [zipDot, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
        List.getD_cons_succ, ih ys hlen, add_comm]

private lemma colCombMod_dvd (p0 : ℤ) (j : ℕ) :
    ∀ (cs : List ℕ) (rows : List (List ℤ)),
      p0 ∣ (∑ i ∈ range cs.length, (cs.getD i 0 : ℤ) * (rows.getD i []).getD j 0) -
        colCombMod p0 j cs rows
  | [], _ => by simp [colCombMod]
  | c :: cs, [] => by
    simp only [colCombMod, List.length_cons, List.getD_nil, mul_zero,
      Finset.sum_const_zero, sub_zero, dvd_zero]
  | c :: cs, row :: rows => by
    simp only [colCombMod, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ]
    have ih := colCombMod_dvd p0 j cs rows
    set A := (c : ℤ) * row.getD j 0
    set B := ∑ x ∈ range cs.length, (cs.getD x 0 : ℤ) * (rows.getD x []).getD j 0
    set C := colCombMod p0 j cs rows
    have hmod : p0 ∣ (A + C) - (A + C) % p0 := by
      have hdiv := Int.mul_ediv_add_emod (A + C) p0
      refine ⟨(A + C) / p0, by linarith⟩
    have heq : (B + A) - (A + C) % p0 = (B - C) + ((A + C) - (A + C) % p0) := by ring
    rw [heq]
    exact dvd_add ih hmod

private lemma int_dvd_sub_of_mod_eq {a b m : ℕ} (h : a % m = b % m) :
    (m : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  refine ⟨(a / m : ℕ) - (b / m : ℕ), ?_⟩
  have ha' : (m : ℤ) * (a / m : ℕ) + (a % m : ℕ) = (a : ℤ) := by exact_mod_cast ha
  have hb' : (m : ℤ) * (b / m : ℕ) + (b % m : ℕ) = (b : ℤ) := by exact_mod_cast hb
  have hm : ((a % m : ℕ) : ℤ) = ((b % m : ℕ) : ℤ) := by exact_mod_cast h
  linarith

private lemma zipDot_map_eval {α : Type*} (l : List α) (f : α → ℕ) (g : α → ℕ) :
    zipDot ((l.map f).map Int.ofNat) (l.map fun x => Int.ofNat (g x)) =
      (l.map fun x => Int.ofNat (f x) * Int.ofNat (g x)).sum := by
  induction l with
  | nil => simp [zipDot]
  | cons x xs ih => simp only [List.map_cons, zipDot, List.sum_cons, ih]

private lemma list_map_nat_cast_sum {α : Type*} (l : List α) (f g : α → ℕ) :
    (((l.map fun x => f x * g x).sum : ℕ) : ℤ) =
      (l.map fun x => (f x : ℤ) * (g x : ℤ)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma list_map_sum_range_eq {α : Type*} [Inhabited α] (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ j ∈ range l.length, f (l.getD j default) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
      List.getD_cons_zero, List.getD_cons_succ, ih, add_comm]

private lemma checkCase_sound {c : CaseCert} {r : ℕ}
    (hc : checkCase c = true)
    (hrL : r < (Finset.Icc 2 (caseN c + 1)).lcm id)
    (hrem : ∀ j < caseN c, r % (j + 2) < 10)
    (hpos : 0 < r % (caseN c + 1))
    (hS : (∑ j ∈ range (caseN c), r % (j + 2) * 10 ^ j) %
        (Finset.Icc 2 (caseN c + 1)).lcm id = r) : False := by
  cases c with
  | dead n adds =>
    simp only [caseN] at hrL hrem hpos hS
    unfold checkCase at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨hn26, _⟩, hMN⟩ := hc
    have hM : forceDivs (n + 1) (baseM n) adds ∣ r :=
      forceDivs_dvd hrem adds (baseM n) (baseM_dvd hn26 hrem hS)
    have hNr : (n + 1) ∣ r := dvd_trans (Nat.dvd_of_mod_eq_zero hMN) hM
    rw [Nat.mod_eq_zero_of_dvd hNr] at hpos
    omega
  | alive n adds L vars ws p0 tcombs =>
    simp only [caseN] at hrL hrem hpos hS
    unfold checkCase at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨hn26, _⟩, hLeq⟩, hvars⟩, hdigs⟩, hdual⟩ := hc
    have hL_eq : L = (Finset.Icc 2 (n + 1)).lcm id := hLeq.trans (lcmRange_eq (n + 1))
    set M := forceDivs (n + 1) (baseM n) adds
    set p10 := pow10ModAux L (1 % L) n
    have hM : M ∣ r := forceDivs_dvd hrem adds (baseM n) (baseM_dvd hn26 hrem hS)
    have h1200 : 1200 ∣ M := dvd_trans (baseM_1200_dvd n) (forceDivs_dvd_init (n + 1) adds (baseM n))
    have hS' : (∑ j ∈ range n, r % (j + 2) * 10 ^ j) % L = r := by rwa [hL_eq]
    have hdig_at : ∀ m, 2 ≤ m → m ≤ n + 1 → checkDigitAt M vars m = true := by
      intro m h1 h2
      have := List.all_eq_true.mp hdigs (m - 2) (List.mem_range.mpr (by omega))
      rwa [show m - 2 + 2 = m by omega] at this
    have hdecomp : ∀ m, 2 ≤ m → m ≤ n + 1 →
        r % m = (vars.map fun v => digitCoeff v m * evalVar r v).sum :=
      fun m h1 h2 => digit_decomp_at hn26 h1 h2 hrem hM h1200 hvars (hdig_at m h1 h2)
    -- 1. 证明 L ∣ ∑ cModL * evalVar - S
    have hS_dvd : (L : ℤ) ∣
        (vars.map fun v => (v.cModL : ℤ) * (evalVar r v : ℤ)).sum -
          ((∑ j ∈ range n, r % (j + 2) * 10 ^ j : ℕ) : ℤ) := by
      have hS_eq : (∑ j ∈ range n, r % (j + 2) * 10 ^ j) =
          (vars.map fun v => (∑ j ∈ range n, digitCoeff v (j + 2) * 10 ^ j) * evalVar r v).sum := by
        calc (∑ j ∈ range n, r % (j + 2) * 10 ^ j)
            = ∑ j ∈ range n, (vars.map fun v => digitCoeff v (j + 2) * evalVar r v).sum * 10 ^ j := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [hdecomp (j + 2) (by omega) (by have := Finset.mem_range.mp hj; omega)]
          _ = ∑ j ∈ range n, (vars.map fun v => digitCoeff v (j + 2) * evalVar r v * 10 ^ j).sum := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [List.sum_map_mul_right]
          _ = (vars.map fun v => ∑ j ∈ range n, digitCoeff v (j + 2) * evalVar r v * 10 ^ j).sum :=
              list_map_sum_range_swap vars n _
          _ = (vars.map fun v => (∑ j ∈ range n, digitCoeff v (j + 2) * 10 ^ j) * evalVar r v).sum := by
              congr 1; apply List.map_congr_left; intro v _
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
      rw [hS_eq, list_map_nat_cast_sum]
      refine list_sum_mod_eq vars _ _ (L : ℤ) fun v hv => ?_
      have hvb := List.all_eq_true.mp hvars v hv
      unfold checkVarBasic at hvb
      simp only [Bool.and_eq_true, beq_iff_eq] at hvb
      have hc_mod : v.cModL % L = (∑ j ∈ range n, digitCoeff v (j + 2) * 10 ^ j) % L := by
        rw [hvb.1]
        have := cSumFromPow10Aux_mod L v n 0 (1 % L) (by simp)
        simpa using this
      have hdvd_c : (L : ℤ) ∣ (v.cModL : ℤ) - ((∑ j ∈ range n, digitCoeff v (j + 2) * 10 ^ j : ℕ) : ℤ) :=
        int_dvd_sub_of_mod_eq hc_mod
      have : (v.cModL : ℤ) * (evalVar r v : ℤ) -
          ((∑ j ∈ range n, digitCoeff v (j + 2) * 10 ^ j : ℕ) : ℤ) * (evalVar r v : ℤ) =
          ((v.cModL : ℤ) - ((∑ j ∈ range n, digitCoeff v (j + 2) * 10 ^ j : ℕ) : ℤ)) * (evalVar r v : ℤ) := by ring
      rw [this]
      exact dvd_mul_of_dvd_left hdvd_c _
    -- 2. 证明 L ∣ ∑ eModL * evalVar - r
    have hr_dvd : (L : ℤ) ∣
        (vars.map fun v => (v.eModL : ℤ) * (evalVar r v : ℤ)).sum - (r : ℤ) := by
      set diff : ℤ := (vars.map fun v => (v.eModL : ℤ) * (evalVar r v : ℤ)).sum - (r : ℤ)
      have hnat : L ∣ diff.natAbs := by
        rw [hL_eq]
        refine Finset.lcm_dvd fun m hm => ?_
        have ⟨hm2, hmN⟩ := Finset.mem_Icc.mp hm
        refine Int.natCast_dvd.mp ?_
        have hda := hdig_at m hm2 hmN
        unfold checkDigitAt at hda
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hda
        have hterm : (m : ℤ) ∣
            (vars.map fun v => (v.eModL : ℤ) * (evalVar r v : ℤ)).sum -
              (vars.map fun v => (digitCoeff v m : ℤ) * (evalVar r v : ℤ)).sum := by
          refine list_sum_mod_eq vars _ _ (m : ℤ) fun v hv => ?_
          have hd := int_dvd_sub_of_mod_eq (hda.1 v hv)
          have : (v.eModL : ℤ) * (evalVar r v : ℤ) - (digitCoeff v m : ℤ) * (evalVar r v : ℤ) =
              ((v.eModL : ℤ) - (digitCoeff v m : ℤ)) * (evalVar r v : ℤ) := by ring
          rw [this]
          exact dvd_mul_of_dvd_left hd _
        have hrm_eq : (vars.map fun v => (digitCoeff v m : ℤ) * (evalVar r v : ℤ)).sum = ((r % m : ℕ) : ℤ) := by
          rw [hdecomp m hm2 hmN, list_map_nat_cast_sum]
        have hrm_dvd : (m : ℤ) ∣ ((r % m : ℕ) : ℤ) - (r : ℤ) := by
          have hdiv := Nat.div_add_mod r m
          refine ⟨-((r / m : ℕ) : ℤ), ?_⟩
          have : (m : ℤ) * (r / m : ℕ) + (r % m : ℕ) = (r : ℤ) := by exact_mod_cast hdiv
          linarith
        have heq : diff = ((vars.map fun v => (v.eModL : ℤ) * (evalVar r v : ℤ)).sum -
            (vars.map fun v => (digitCoeff v m : ℤ) * (evalVar r v : ℤ)).sum) + (((r % m : ℕ) : ℤ) - (r : ℤ)) := by
          dsimp only [diff]; rw [hrm_eq]; ring
        rw [heq]
        exact dvd_add hterm hrm_dvd
      exact Int.natCast_dvd.mpr hnat
    -- 3. 结合 S % L = r 得到 L ∣ zipDot hs ys
    set hs := vars.map fun v => (v.cModL + L - v.eModL % L) % L
    set ys := vars.map fun v => Int.ofNat (evalVar r v)
    have hH_dvd : (L : ℤ) ∣ zipDot (hs.map Int.ofNat) ys := by
      have hSr : (L : ℤ) ∣ ((∑ j ∈ range n, r % (j + 2) * 10 ^ j : ℕ) : ℤ) - (r : ℤ) := by
        have hdiv := Nat.div_add_mod (∑ j ∈ range n, r % (j + 2) * 10 ^ j) L
        rw [hS'] at hdiv
        refine ⟨((∑ j ∈ range n, r % (j + 2) * 10 ^ j) / L : ℕ), ?_⟩
        have : (L : ℤ) * ((∑ j ∈ range n, r % (j + 2) * 10 ^ j) / L : ℕ) + (r : ℤ) =
            ((∑ j ∈ range n, r % (j + 2) * 10 ^ j : ℕ) : ℤ) := by exact_mod_cast hdiv
        linarith
      have hce : (L : ℤ) ∣
          (vars.map fun v => ((v.cModL : ℤ) - (v.eModL : ℤ)) * (evalVar r v : ℤ)).sum := by
        have hsplit : (vars.map fun v => ((v.cModL : ℤ) - (v.eModL : ℤ)) * (evalVar r v : ℤ)).sum =
            ((vars.map fun v => (v.cModL : ℤ) * (evalVar r v : ℤ)).sum -
              ((∑ j ∈ range n, r % (j + 2) * 10 ^ j : ℕ) : ℤ)) +
            (((∑ j ∈ range n, r % (j + 2) * 10 ^ j : ℕ) : ℤ) - (r : ℤ)) -
            ((vars.map fun v => (v.eModL : ℤ) * (evalVar r v : ℤ)).sum - (r : ℤ)) := by
          have : ∀ l : List VarCert,
              (l.map fun v => ((v.cModL : ℤ) - (v.eModL : ℤ)) * (evalVar r v : ℤ)).sum =
              (l.map fun v => (v.cModL : ℤ) * (evalVar r v : ℤ)).sum -
              (l.map fun v => (v.eModL : ℤ) * (evalVar r v : ℤ)).sum := by
            intro l; induction l with
            | nil => simp
            | cons v vs ih => simp [ih]; ring
          rw [this vars]; ring
        rw [hsplit]
        exact dvd_sub (dvd_add hS_dvd hSr) hr_dvd
      have hzip_eq : zipDot (hs.map Int.ofNat) ys =
          (vars.map fun v => (((v.cModL + L - v.eModL % L) % L : ℕ) : ℤ) * (evalVar r v : ℤ)).sum :=
        zipDot_map_eval vars (fun v => (v.cModL + L - v.eModL % L) % L) (evalVar r)
      rw [hzip_eq]
      have hdiff_h : (L : ℤ) ∣
          (vars.map fun v => (((v.cModL + L - v.eModL % L) % L : ℕ) : ℤ) * (evalVar r v : ℤ)).sum -
            (vars.map fun v => ((v.cModL : ℤ) - (v.eModL : ℤ)) * (evalVar r v : ℤ)).sum := by
        refine list_sum_mod_eq vars _ _ (L : ℤ) fun v _ => ?_
        have hLpos : 0 < L := by
          unfold checkDual at hdual
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hdual
          exact hdual.1.1.1.1
        have hlt_em : v.eModL % L < L := Nat.mod_lt v.eModL hLpos
        have hsub_cast : (((v.cModL + L - v.eModL % L : ℕ) : ℤ)) =
            (v.cModL : ℤ) + (L : ℤ) - ((v.eModL % L : ℕ) : ℤ) := by omega
        have h1 : (L : ℤ) ∣ (((v.cModL + L - v.eModL % L) % L : ℕ) : ℤ) - ((v.cModL : ℤ) - (v.eModL : ℤ)) := by
          have ha : (L : ℤ) ∣ (((v.cModL + L - v.eModL % L) % L : ℕ) : ℤ) - (((v.cModL + L - v.eModL % L : ℕ) : ℤ)) := by
            have hd := Nat.div_add_mod (v.cModL + L - v.eModL % L) L
            refine ⟨-(((v.cModL + L - v.eModL % L) / L : ℕ) : ℤ), ?_⟩
            have : (L : ℤ) * ((v.cModL + L - v.eModL % L) / L : ℕ) + ((v.cModL + L - v.eModL % L) % L : ℕ) =
                ((v.cModL + L - v.eModL % L : ℕ) : ℤ) := by exact_mod_cast hd
            linarith
          have hb : (L : ℤ) ∣ (v.eModL : ℤ) - ((v.eModL % L : ℕ) : ℤ) := by
            have hd := Nat.div_add_mod v.eModL L
            refine ⟨((v.eModL / L : ℕ) : ℤ), ?_⟩
            have : (L : ℤ) * (v.eModL / L : ℕ) + (v.eModL % L : ℕ) = (v.eModL : ℤ) := by exact_mod_cast hd
            linarith
          have heq : (((v.cModL + L - v.eModL % L) % L : ℕ) : ℤ) - ((v.cModL : ℤ) - (v.eModL : ℤ)) =
              ((((v.cModL + L - v.eModL % L) % L : ℕ) : ℤ) - ((v.cModL + L - v.eModL % L : ℕ) : ℤ)) +
              (L : ℤ) + ((v.eModL : ℤ) - ((v.eModL % L : ℕ) : ℤ)) := by rw [hsub_cast]; ring
          rw [heq]
          exact dvd_add (dvd_add ha (dvd_refl _)) hb
        have : (((v.cModL + L - v.eModL % L) % L : ℕ) : ℤ) * (evalVar r v : ℤ) -
            ((v.cModL : ℤ) - (v.eModL : ℤ)) * (evalVar r v : ℤ) =
            ((((v.cModL + L - v.eModL % L) % L : ℕ) : ℤ) - ((v.cModL : ℤ) - (v.eModL : ℤ))) * (evalVar r v : ℤ) := by ring
        rw [this]
        exact dvd_mul_of_dvd_left h1 _
      have heq : (vars.map fun v => (((v.cModL + L - v.eModL % L) % L : ℕ) : ℤ) * (evalVar r v : ℤ)).sum =
          ((vars.map fun v => (((v.cModL + L - v.eModL % L) % L : ℕ) : ℤ) * (evalVar r v : ℤ)).sum -
            (vars.map fun v => ((v.cModL : ℤ) - (v.eModL : ℤ)) * (evalVar r v : ℤ)).sum) +
          (vars.map fun v => ((v.cModL : ℤ) - (v.eModL : ℤ)) * (evalVar r v : ℤ)).sum := by ring
      rw [heq]
      exact dvd_add hdiff_h hce
    -- 4. 对每个乘子 w ∈ ws 导出精确整数方程 zipDot row ys = 0
    unfold checkDual at hdual
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      beq_iff_eq, Bool.or_eq_true, List.any_eq_true] at hdual
    obtain ⟨⟨⟨⟨hLpos, hp0_gt9⟩, hrows_bnd⟩, htcombs_ok⟩, hN_cov⟩ := hdual
    set rows := ws.map fun w => hs.map fun h => centerMod (w * h) L
    have hy_le_up : ∀ v ∈ vars, evalVar r v ≤ v.upper :=
      fun v hv => (evalVar_le_upper hrem (List.all_eq_true.mp hvars v hv)).1
    have hy_le_9 : ∀ v ∈ vars, evalVar r v ≤ 9 := fun v hv =>
      le_trans (evalVar_le_upper hrem (List.all_eq_true.mp hvars v hv)).1
        (evalVar_le_upper hrem (List.all_eq_true.mp hvars v hv)).2
    have hrow_zero : ∀ row ∈ rows, zipDot row ys = 0 := by
      intro row hrow
      have ⟨hpos_lt, hneg_lt⟩ := hrows_bnd row hrow
      have ⟨hlo, hhi⟩ := zipDot_bounds r row vars hy_le_up
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hrow
      have hdvd_row : (L : ℤ) ∣ zipDot (hs.map fun h => centerMod (w * h) L) ys := by
        have hstep : (L : ℤ) ∣
            zipDot (hs.map fun h => centerMod (w * h) L) ys - (w : ℤ) * zipDot (hs.map Int.ofNat) ys := by
          have : ∀ (ls : List ℕ) (vs : List ℤ),
              (L : ℤ) ∣ zipDot (ls.map fun h => centerMod (w * h) L) vs -
                (w : ℤ) * zipDot (ls.map Int.ofNat) vs := by
            intro ls
            induction ls with
            | nil => intro vs; simp [zipDot]
            | cons h ls ih =>
              intro vs
              cases vs with
              | nil => simp [zipDot]
              | cons y vs =>
                simp only [List.map_cons, zipDot]
                have h1 := centerMod_sub_dvd (w * h) L
                have h2 := ih vs
                have heq : centerMod (w * h) L * y + zipDot (ls.map fun h => centerMod (w * h) L) vs -
                    (w : ℤ) * (Int.ofNat h * y + zipDot (ls.map Int.ofNat) vs) =
                    (centerMod (w * h) L - ((w * h : ℕ) : ℤ)) * y +
                    (zipDot (ls.map fun h => centerMod (w * h) L) vs -
                      (w : ℤ) * zipDot (ls.map Int.ofNat) vs) := by
                  simp only [Int.ofNat_eq_natCast, Nat.cast_mul]
                  ring
                rw [heq]
                exact dvd_add (dvd_mul_of_dvd_left h1 y) h2
          exact this hs ys
        have hwH : (L : ℤ) ∣ (w : ℤ) * zipDot (hs.map Int.ofNat) ys := dvd_mul_of_dvd_right hH_dvd _
        have heq : zipDot (hs.map fun h => centerMod (w * h) L) ys =
            (zipDot (hs.map fun h => centerMod (w * h) L) ys - (w : ℤ) * zipDot (hs.map Int.ofNat) ys) +
            (w : ℤ) * zipDot (hs.map Int.ofNat) ys := by ring
        rw [heq]
        exact dvd_add hstep hwH
      obtain ⟨k, hk⟩ := hdvd_row
      change -(negBound (hs.map fun h => centerMod (w * h) L) vars) ≤
        zipDot (hs.map fun h => centerMod (w * h) L) ys at hlo
      change zipDot (hs.map fun h => centerMod (w * h) L) ys ≤
        posBound (hs.map fun h => centerMod (w * h) L) vars at hhi
      have hLz : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hLpos
      have hk0 : k = 0 := by nlinarith
      rw [hk, hk0, mul_zero]
    -- 5. 模 p0 推出每个目标变量 evalVar r (vars[t]) = 0
    have htarget_zero : ∀ tc ∈ tcombs, tc.1 < vars.length → evalVar r (vars.getD tc.1 default) = 0 := by
      intro tc htc ht_lt
      have ⟨hclen, hcols⟩ := htcombs_ok tc htc
      have hcomb_zero : (∑ i ∈ range tc.2.length, (tc.2.getD i 0 : ℤ) *
          ∑ j ∈ range vars.length, (rows.getD i []).getD j 0 * ys.getD j 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi_lt : i < rows.length := by have := Finset.mem_range.mp hi; omega
        have hrow_mem : rows.getD i [] ∈ rows := by
          rw [List.getD_eq_getElem _ _ hi_lt]
          exact List.getElem_mem hi_lt
        have hrow_len : (rows.getD i []).length = ys.length := by
          obtain ⟨w, _, hw⟩ := List.mem_map.mp hrow_mem
          rw [← hw]; simp [hs, ys]
        have hdot := hrow_zero (rows.getD i []) hrow_mem
        rw [zipDot_eq_sum_range _ _ hrow_len] at hdot
        have hylen : ys.length = vars.length := by simp [ys]
        rw [hylen] at hdot
        rw [hdot, mul_zero]
      have hswap : (∑ j ∈ range vars.length,
          (∑ i ∈ range tc.2.length, (tc.2.getD i 0 : ℤ) * (rows.getD i []).getD j 0) * ys.getD j 0) = 0 := by
        calc (∑ j ∈ range vars.length,
              (∑ i ∈ range tc.2.length, (tc.2.getD i 0 : ℤ) * (rows.getD i []).getD j 0) * ys.getD j 0)
            = ∑ j ∈ range vars.length, ∑ i ∈ range tc.2.length,
                (tc.2.getD i 0 : ℤ) * ((rows.getD i []).getD j 0 * ys.getD j 0) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i ∈ range tc.2.length, ∑ j ∈ range vars.length,
                (tc.2.getD i 0 : ℤ) * ((rows.getD i []).getD j 0 * ys.getD j 0) := Finset.sum_comm
          _ = ∑ i ∈ range tc.2.length, (tc.2.getD i 0 : ℤ) *
                ∑ j ∈ range vars.length, (rows.getD i []).getD j 0 * ys.getD j 0 := by
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
          _ = 0 := hcomb_zero
      have hp0_dvd_sum : (p0 : ℤ) ∣
          (∑ j ∈ range vars.length,
            (∑ i ∈ range tc.2.length, (tc.2.getD i 0 : ℤ) * (rows.getD i []).getD j 0) * ys.getD j 0) -
          (∑ j ∈ range vars.length, (if j = tc.1 then (1 : ℤ) else 0) * ys.getD j 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun j hj => ?_
        have hj_lt := Finset.mem_range.mp hj
        have hcol := hcols j hj_lt
        have hd := colCombMod_dvd (p0 : ℤ) j tc.2 rows
        rw [hcol] at hd
        have heq : (∑ i ∈ range tc.2.length, (tc.2.getD i 0 : ℤ) * (rows.getD i []).getD j 0) * ys.getD j 0 -
            (if j = tc.1 then (1 : ℤ) else 0) * ys.getD j 0 =
            ((∑ i ∈ range tc.2.length, (tc.2.getD i 0 : ℤ) * (rows.getD i []).getD j 0) -
              (if j = tc.1 then (1 : ℤ) else 0)) * ys.getD j 0 := by ring
        rw [heq]
        exact dvd_mul_of_dvd_left hd _
      rw [hswap, zero_sub, dvd_neg] at hp0_dvd_sum
      have hsingle : (∑ j ∈ range vars.length, (if j = tc.1 then (1 : ℤ) else 0) * ys.getD j 0) = ys.getD tc.1 0 := by
        rw [Finset.sum_eq_single tc.1]
        · simp
        · intro j _ hne; simp [hne]
        · intro hnot; exact (hnot (Finset.mem_range.mpr ht_lt)).elim
      rw [hsingle] at hp0_dvd_sum
      have hyt_eq : ys.getD tc.1 0 = (evalVar r (vars.getD tc.1 default) : ℤ) := by
        have hylen : tc.1 < ys.length := by simp [ys, ht_lt]
        rw [List.getD_eq_getElem _ _ hylen, List.getD_eq_getElem _ _ ht_lt]
        simp [ys]
      rw [hyt_eq] at hp0_dvd_sum
      have hle9 : evalVar r (vars.getD tc.1 default) ≤ 9 := by
        apply hy_le_9
        rw [List.getD_eq_getElem _ _ ht_lt]
        exact List.getElem_mem ht_lt
      have hdvd_nat : p0 ∣ evalVar r (vars.getD tc.1 default) := Int.natCast_dvd_natCast.mp hp0_dvd_sum
      exact Nat.eq_zero_of_dvd_of_lt hdvd_nat (by omega)
    -- 6. 推出 r % (n + 1) = 0，与 0 < r % (n + 1) 矛盾
    have hrN_zero : r % (n + 1) = 0 := by
      rw [hdecomp (n + 1) (by omega) le_rfl,
        list_map_sum_range_eq vars (fun v => digitCoeff v (n + 1) * evalVar r v)]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_lt := Finset.mem_range.mp hj
      rcases hN_cov j hj_lt with hdc0 | ⟨tc, htc, htj⟩
      · rw [hdc0, zero_mul]
      · have hzero := htarget_zero tc htc (by omega)
        rw [htj] at hzero
        rw [hzero, mul_zero]
    omega

private lemma checkTableAux_lookup :
    ∀ (idx : ℕ) (cs : List CaseCert),
      checkTableAux idx cs = true →
      ∀ n, idx ≤ n → n < 97 → ∃ c ∈ cs, caseN c = n ∧ checkCase c = true
  | idx, [], h, n, h1, h2 => by
    unfold checkTableAux at h
    have : idx = 97 := beq_iff_eq.mp h
    omega
  | idx, c :: cs, h, n, h1, h2 => by
    unfold checkTableAux at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hcn, hok⟩, hrest⟩ := h
    by_cases heq : n = idx
    · exact ⟨c, List.mem_cons_self .., hcn.trans heq.symm, hok⟩
    · obtain ⟨c', hc', hcn', hok'⟩ := checkTableAux_lookup (idx + 1) cs hrest n (by omega) h2
      exact ⟨c', List.mem_cons_of_mem c hc', hcn', hok'⟩

private def certTable : List CaseCert := [
  CaseCert.alive 26 [] 80313433200 [⟨1, 7, 1, 1, 76211042800, 22946695200⟩, ⟨2, 7, 1, 1, 5753080800, 68840085600⟩, ⟨3, 27, 1, 1, 22768686000, 35694859200⟩, ⟨4, 27, 1, 1, 30284564400, 53542288800⟩, ⟨0, 11, 2, 4, 72762091600, 73012212000⟩, ⟨0, 13, 2, 4, 18629208400, 18533869200⟩, ⟨0, 17, 1, 9, 17443226800, 75589113600⟩, ⟨0, 19, 1, 9, 57740582800, 21135114000⟩, ⟨0, 23, 1, 9, 32556725200, 31426995600⟩] [80135548475, 3292396589, 11772193979, 12144358110, 77895830302, 27876964194, 22002732766, 76206160985, 10785966380] 101 [(2, [58, 0, 29, 72, 43, 0, 0, 29, 0]), (3, [58, 29, 0, 43, 29, 29, 0, 29, 0])],
  CaseCert.dead 27 [7],
  CaseCert.alive 28 [7] 2329089562800 [⟨3, 27, 1, 1, 2271544815600, 517575458400⟩, ⟨4, 27, 1, 1, 592478596800, 776363187600⟩, ⟨0, 11, 2, 4, 875896423600, 635206244400⟩, ⟨0, 13, 2, 4, 420196374400, 179160735600⟩, ⟨0, 17, 1, 9, 820577558800, 959036878800⟩, ⟨0, 19, 1, 9, 539621182000, 1225836612000⟩, ⟨0, 23, 1, 9, 2040392555200, 1316441926800⟩, ⟨0, 29, 1, 9, 630977748400, 80313433200⟩] [2088020652383, 2280950685621, 686931458445, 1705241162936, 63574274410, 894680474082, 819834590030, 2316581489249] 101 [(7, [10, 84, 2, 15, 80, 13, 16, 90])],
  CaseCert.dead 29 [7],
  CaseCert.alive 30 [7] 72201776446800 [⟨3, 27, 1, 1, 16246082192400, 40112098026000⟩, ⟨4, 27, 1, 1, 23883374224800, 24067258815600⟩, ⟨0, 11, 2, 4, 68419493744800, 26255191435200⟩, ⟨0, 13, 2, 4, 63305614570000, 44431862428800⟩, ⟨0, 17, 1, 9, 61376906191600, 38224469883600⟩, ⟨0, 19, 1, 9, 539621182000, 15200373988800⟩, ⟨0, 23, 1, 9, 53280362936800, 50227322745600⟩, ⟨0, 29, 1, 9, 630977748400, 37345746438000⟩, ⟨0, 31, 1, 9, 63097774840000, 32607253879200⟩] [37485143111962, 6059843349043, 54188596374311, 3376069974171, 29703394988890, 27721545931687, 30588029272810, 20313541335011, 59375373512575] 101 [(8, [85, 58, 65, 36, 9, 52, 55, 58, 75])],
  CaseCert.dead 31 [7],
  CaseCert.alive 32 [7] 144403552893600 [⟨3, 27, 1, 1, 88447858639200, 112313874472800⟩, ⟨4, 27, 1, 1, 23883374224800, 96269035262400⟩, ⟨0, 11, 6, 1, 85788974217600, 78765574305600⟩, ⟨0, 13, 2, 4, 135507391016800, 44431862428800⟩, ⟨0, 17, 1, 9, 133578682638400, 110426246330400⟩, ⟨0, 19, 1, 9, 72741397628800, 15200373988800⟩, ⟨0, 23, 1, 9, 53280362936800, 50227322745600⟩, ⟨0, 29, 1, 9, 72832754195200, 109547522884800⟩, ⟨0, 31, 1, 9, 63097774840000, 32607253879200⟩] [107262079689060, 114333839305483, 127029758686096, 54271856580848, 97720550916255, 2148913873587, 44084842761259, 137927686866158, 129603552296352] 101 [(2, [0, 0, 0, 57, 0, 13, 88, 0, 88])],
  CaseCert.alive 33 [7] 144403552893600 [⟨3, 27, 1, 1, 88447858639200, 112313874472800⟩, ⟨4, 27, 1, 1, 23883374224800, 96269035262400⟩, ⟨0, 11, 6, 1, 85788974217600, 78765574305600⟩, ⟨0, 13, 2, 4, 135507391016800, 44431862428800⟩, ⟨0, 17, 2, 4, 109598263376800, 76448939767200⟩, ⟨0, 19, 1, 9, 72741397628800, 15200373988800⟩, ⟨0, 23, 1, 9, 53280362936800, 50227322745600⟩, ⟨0, 29, 1, 9, 72832754195200, 109547522884800⟩, ⟨0, 31, 1, 9, 63097774840000, 32607253879200⟩] [8442532610346, 127029758686096, 124425260605613, 25038185938186, 115169882250938, 126692572519740, 1877137042123, 46888065296090, 118807831385865] 101 [(4, [78, 49, 93, 49, 70, 62, 44, 26, 62])],
  CaseCert.dead 34 [7],
  CaseCert.dead 35 [7, 9],
  CaseCert.alive 36 [7, 9] 5342931457063200 [⟨0, 27, 9, 1, 457094032905600, 3561954304708800⟩, ⟨0, 11, 6, 1, 85788974217600, 3400047290858400⟩, ⟨0, 13, 2, 4, 1435139367059200, 4520942002130400⟩, ⟨0, 17, 2, 4, 4008494191504000, 942870257128800⟩, ⟨0, 19, 1, 9, 3827233772862400, 4780517619477600⟩, ⟨0, 23, 1, 9, 919701680298400, 3949123250872800⟩, ⟨0, 29, 1, 9, 1516868283131200, 1842390157608000⟩, ⟨0, 31, 1, 9, 2084747515350400, 4653520946474400⟩, ⟨0, 37, 1, 9, 5118913281181600, 2743667504978400⟩] [4515760895682646, 281849341755296, 575641969732296, 4794291575458893, 1389313458664314, 3257960065508857, 3055922983752591, 959387068716738, 3775693755222794] 101 [(8, [82, 74, 46, 52, 98, 35, 20, 0, 59])],
  CaseCert.alive 37 [7, 9] 5342931457063200 [⟨0, 27, 9, 1, 457094032905600, 3561954304708800⟩, ⟨0, 11, 6, 1, 85788974217600, 3400047290858400⟩, ⟨0, 13, 2, 4, 1435139367059200, 4520942002130400⟩, ⟨0, 17, 2, 4, 4008494191504000, 942870257128800⟩, ⟨0, 19, 2, 4, 3174104028092800, 4218103781892000⟩, ⟨0, 23, 1, 9, 919701680298400, 3949123250872800⟩, ⟨0, 29, 1, 9, 1516868283131200, 1842390157608000⟩, ⟨0, 31, 1, 9, 2084747515350400, 4653520946474400⟩, ⟨0, 37, 1, 9, 5118913281181600, 2743667504978400⟩] [4243694841027789, 545321219625258, 878466506830586, 253688590769523, 4008739277706825, 2005490186988445, 5248179695671010, 3225470707655015, 4628896060287837] 101 [(4, [56, 21, 63, 69, 59, 42, 80, 17, 38])],
  CaseCert.alive 38 [7, 9] 5342931457063200 [⟨0, 27, 9, 1, 457094032905600, 3561954304708800⟩, ⟨0, 11, 6, 1, 85788974217600, 3400047290858400⟩, ⟨0, 13, 6, 1, 3467798998797600, 2876963092264800⟩, ⟨0, 17, 2, 4, 4008494191504000, 942870257128800⟩, ⟨0, 19, 2, 4, 3174104028092800, 4218103781892000⟩, ⟨0, 23, 1, 9, 919701680298400, 3949123250872800⟩, ⟨0, 29, 1, 9, 1516868283131200, 1842390157608000⟩, ⟨0, 31, 1, 9, 2084747515350400, 4653520946474400⟩, ⟨0, 37, 1, 9, 5118913281181600, 2743667504978400⟩] [208373574913608, 2382297940677126, 1658199642279337, 2157648633316191, 1211346931444135, 4563162747824714, 3573021875331181, 1491068844225299, 4175362350785184] 101 [(2, [87, 14, 7, 94, 14, 35, 14, 0, 94])],
  CaseCert.dead 39 [7, 9],
  CaseCert.alive 40 [7, 9] 219060189739591200 [⟨0, 27, 9, 1, 134030380459485600, 73020063246530400⟩, ⟨0, 11, 6, 1, 171059595600240000, 99572813517996000⟩, ⟨0, 13, 6, 1, 35525387741176800, 168507838261224000⟩, ⟨0, 17, 2, 4, 153610574989273600, 193288402711404000⟩, ⟨0, 19, 2, 4, 190176705025304800, 57647418352524000⟩, ⟨0, 23, 1, 9, 209294028505763200, 142865341134516000⟩, ⟨0, 29, 1, 9, 199205332194469600, 188844991154820000⟩, ⟨0, 31, 1, 9, 205116142883752000, 84797492802422400⟩, ⟨0, 37, 1, 9, 10461844738244800, 82887639360926400⟩, ⟨0, 41, 1, 9, 126736876662997600, 58772246027695200⟩] [132035654549278999, 59230311171781448, 102861770939759396, 150183828581359476, 97470538539129586, 189107538639071405, 118091504126540338, 208014648427708444, 44041654109835800, 70187928786195348] 101 [(9, [33, 54, 40, 76, 42, 57, 1, 28, 93, 67])],
  CaseCert.dead 41 [7, 9],
  CaseCert.alive 42 [7, 9] 9419588158802421600 [⟨0, 27, 9, 1, 8020197211084768800, 3139862719600807200⟩, ⟨0, 11, 6, 1, 7838166236485932000, 5137957177528593600⟩, ⟨0, 13, 6, 1, 6169210700449730400, 6521253340709368800⟩, ⟨0, 17, 2, 4, 7382596836395783200, 7203214474378322400⟩, ⟨0, 19, 2, 4, 3695139740858764000, 495767797831706400⟩, ⟨0, 23, 1, 9, 1523655166943310400, 7371851602541025600⟩, ⟨0, 29, 1, 9, 8523492542298935200, 2598507078290323200⟩, ⟨0, 31, 1, 9, 4586319937675576000, 303857682542013600⟩, ⟨0, 37, 1, 9, 7239448106144754400, 6873753521288253600⟩, ⟨0, 41, 1, 9, 4946061050934004000, 5973397368996657600⟩, ⟨0, 43, 1, 9, 4787520835674476800, 5038384364010597600⟩] [1542895162978422309, 8646464661044275777, 583665822215668907, 7146516116622869297, 2074214669900991244, 3880619042006379931, 4543572055114365220, 7203788681774045640, 2544221256901439379, 4925799551647042903, 3407187592485313564] 101 [(10, [97, 68, 97, 24, 3, 43, 50, 16, 49, 25, 20])],
  CaseCert.dead 43 [7, 9, 11],
  CaseCert.dead 44 [7, 9, 11],
  CaseCert.alive 45 [7, 9, 11] 9419588158802421600 [⟨0, 27, 9, 1, 8020197211084768800, 3139862719600807200⟩, ⟨0, 13, 6, 1, 6169210700449730400, 6521253340709368800⟩, ⟨0, 17, 2, 4, 7382596836395783200, 7203214474378322400⟩, ⟨0, 19, 2, 4, 3695139740858764000, 495767797831706400⟩, ⟨0, 23, 2, 4, 7787412339579875200, 5324115046279629600⟩, ⟨0, 29, 1, 9, 8523492542298935200, 2598507078290323200⟩, ⟨0, 31, 1, 9, 4586319937675576000, 303857682542013600⟩, ⟨0, 37, 1, 9, 7239448106144754400, 6873753521288253600⟩, ⟨0, 41, 1, 9, 4946061050934004000, 5973397368996657600⟩, ⟨0, 43, 1, 9, 4787520835674476800, 5038384364010597600⟩] [3120626129094756038, 8108333336213775112, 1557502776898419416, 4195321704518677688, 2092208492620344224, 6973096963844761307, 5769815319338024061, 8019802381426373083, 6064487243445748440, 8629297603829185589] 101 [(4, [39, 34, 13, 39, 82, 43, 15, 6, 34, 82])],
  CaseCert.alive 46 [7, 9, 11] 442720643463713815200 [⟨0, 27, 9, 1, 205831548545935622400, 295147095642475876800⟩, ⟨0, 13, 6, 1, 373533148893744172800, 204332604675560222400⟩, ⟨0, 17, 2, 4, 16802184995198204800, 26042390791983165600⟩, ⟨0, 19, 2, 4, 210926079234512039200, 396118470467533413600⟩, ⟨0, 23, 2, 4, 262116292627245258400, 250233407175142591200⟩, ⟨0, 29, 1, 9, 319369901782778848000, 351123268953979922400⟩, ⟨0, 31, 1, 9, 61103848890490105600, 28562622158949278400⟩, ⟨0, 37, 1, 9, 431120915252253726400, 430755220667397225600⟩, ⟨0, 41, 1, 9, 438247116355845397600, 194365160545045089600⟩, ⟨0, 43, 1, 9, 438088576140585870400, 391241498874909883200⟩, ⟨0, 47, 1, 9, 164994332410502596000, 56517528952814529600⟩] [139012591575641038245, 125438710121851034487, 148638556499801990698, 47767494472532660075, 66044653589317679695, 219025652748234779961, 386021955346414186961, 253227607382995052528, 186842848191451687624, 418556191956248162831, 346993656916353929732] 101 [(10, [35, 77, 27, 98, 14, 65, 80, 9, 65, 3, 13])],
  CaseCert.dead 47 [7, 9, 11],
  CaseCert.alive 48 [7, 9, 11] 3099044504245996706400 [⟨0, 27, 9, 1, 648552192009649437600, 2066029669497331137600⟩, ⟨0, 49, 7, 1, 831386030249939063200, 2213603217318569076000⟩, ⟨0, 13, 6, 1, 816253792357457988000, 2860656465457843113600⟩, ⟨0, 17, 2, 4, 2673126045777481096000, 911483677719410796000⟩, ⟨0, 19, 2, 4, 1981808653089367300000, 2609721687786102489600⟩, ⟨0, 23, 2, 4, 262116292627245258400, 2021115981029997852000⟩, ⟨0, 29, 1, 9, 319369901782778848000, 2564726486272548998400⟩, ⟨0, 31, 1, 9, 946545135817917736000, 1799445196013804539200⟩, ⟨0, 37, 1, 9, 873841558715967541600, 1758917151058538671200⟩, ⟨0, 41, 1, 9, 2209129690210700658400, 1965247734399900350400⟩, ⟨0, 43, 1, 9, 880809219604299685600, 2162124072729765144000⟩, ⟨0, 47, 1, 9, 607714975874216411200, 1384679459343955975200⟩] [2304558453042577332032, 1377489277316532877283, 1144196456934391852633, 458566049993800038949, 2853928558552159816400, 1458538534880158112298, 2056482837051770618696, 1765172460193373798616, 174906578690295839896, 2281034936192933393499, 103879448710878882471, 3062245678314944110172] 101 [(1, [74, 69, 37, 96, 69, 0, 27, 64, 69, 27, 5, 74])],
  CaseCert.dead 49 [7, 9, 11],
  CaseCert.alive 50 [7, 9, 11] 3099044504245996706400 [⟨0, 27, 9, 1, 648552192009649437600, 2066029669497331137600⟩, ⟨0, 49, 7, 1, 831386030249939063200, 2213603217318569076000⟩, ⟨0, 13, 6, 1, 816253792357457988000, 2860656465457843113600⟩, ⟨0, 17, 6, 1, 1362204623427874372800, 2734451033158232388000⟩, ⟨0, 19, 2, 4, 1981808653089367300000, 2609721687786102489600⟩, ⟨0, 23, 2, 4, 262116292627245258400, 2021115981029997852000⟩, ⟨0, 29, 1, 9, 319369901782778848000, 2564726486272548998400⟩, ⟨0, 31, 1, 9, 946545135817917736000, 1799445196013804539200⟩, ⟨0, 37, 1, 9, 873841558715967541600, 1758917151058538671200⟩, ⟨0, 41, 1, 9, 2209129690210700658400, 1965247734399900350400⟩, ⟨0, 43, 1, 9, 880809219604299685600, 2162124072729765144000⟩, ⟨0, 47, 1, 9, 607714975874216411200, 1384679459343955975200⟩] [2548380619640175012048, 1050406523445402517749, 3058519601773825986470, 1269344728556390051435, 671606461415329299382, 1962206024987455165534, 1595872322151421072489, 1510530159770425945678, 637910001243827457383, 925813412099503657427, 3065944967087357568234, 2297668268265806512939] 101 [(3, [64, 32, 64, 0, 69, 22, 37, 10, 0, 32, 0, 64])],
  CaseCert.dead 51 [7, 9, 11, 13],
  CaseCert.alive 52 [7, 9, 11, 13] 164249358725037825439200 [⟨0, 27, 9, 1, 155600777404309484757600, 54749786241679275146400⟩, ⟨0, 49, 7, 1, 109297943678859823787200, 70392582310730496616800⟩, ⟨0, 17, 6, 1, 78838317229577792032800, 154587631741212071001600⟩, ⟨0, 19, 2, 4, 147636900352651212500800, 129670546361871967452000⟩, ⟨0, 23, 2, 4, 139719118983697097046400, 85695317595671908924800⟩, ⟨0, 29, 1, 9, 49904081969718726150400, 5663770990518545704800⟩, ⟨0, 31, 1, 9, 62927435220737851864000, 153652625904067643152800⟩, ⟨0, 37, 1, 9, 56656642635143908256800, 159810186867604370697600⟩, ⟨0, 41, 1, 9, 70388108783622628199200, 36054737281105864120800⟩, ⟨0, 43, 1, 9, 140337811910674151473600, 11459257585467755263200⟩, ⟨0, 47, 1, 9, 31598160018334183475200, 94356014586723857167200⟩, ⟨0, 53, 1, 9, 32636170131655032143200, 34089489546705963770400⟩] [70406465325677518163146, 67599419297813919401965, 26955384724047800881281, 89607269557768761618714, 72190467283373442690508, 152850963872992669416065, 57669571814020759154973, 150982623749950550652938, 160959356289056002210174, 25818679463850230852794, 147339277800737113772337, 112927174061030136113091] 101 [(11, [97, 0, 31, 29, 52, 55, 83, 27, 67, 42, 45, 74])],
  CaseCert.dead 53 [7, 9, 11, 13, 27],
  CaseCert.dead 54 [7, 9, 11, 13, 27],
  CaseCert.dead 55 [7, 9, 11, 13, 27],
  CaseCert.alive 56 [7, 9, 11, 13, 27] 164249358725037825439200 [⟨0, 49, 7, 1, 109297943678859823787200, 70392582310730496616800⟩, ⟨0, 17, 6, 1, 78838317229577792032800, 154587631741212071001600⟩, ⟨0, 19, 6, 1, 103765163008851692481600, 60512921635540251477600⟩, ⟨0, 23, 2, 4, 139719118983697097046400, 85695317595671908924800⟩, ⟨0, 29, 1, 9, 49904081969718726150400, 5663770990518545704800⟩, ⟨0, 31, 1, 9, 62927435220737851864000, 153652625904067643152800⟩, ⟨0, 37, 1, 9, 56656642635143908256800, 159810186867604370697600⟩, ⟨0, 41, 1, 9, 70388108783622628199200, 36054737281105864120800⟩, ⟨0, 43, 1, 9, 140337811910674151473600, 11459257585467755263200⟩, ⟨0, 47, 1, 9, 31598160018334183475200, 94356014586723857167200⟩, ⟨0, 53, 1, 9, 32636170131655032143200, 34089489546705963770400⟩] [69783326325298854942409, 159170104257353166945926, 67673642595420129997573, 128524572459889741799509, 84270749732233486781206, 4114713750059225590052, 117673108868658537360090, 75387450041703639074904, 87902623033539897499799, 48278244923674274102295, 85731425220768119336777] 101 [(2, [68, 39, 66, 68, 31, 29, 68, 2, 93, 60, 72])],
  CaseCert.alive 57 [7, 9, 11, 13, 27] 164249358725037825439200 [⟨0, 49, 7, 1, 109297943678859823787200, 70392582310730496616800⟩, ⟨0, 17, 6, 1, 78838317229577792032800, 154587631741212071001600⟩, ⟨0, 19, 6, 1, 103765163008851692481600, 60512921635540251477600⟩, ⟨0, 23, 2, 4, 139719118983697097046400, 85695317595671908924800⟩, ⟨0, 29, 2, 4, 64318761942683138492800, 11327541981037091409600⟩, ⟨0, 31, 1, 9, 62927435220737851864000, 153652625904067643152800⟩, ⟨0, 37, 1, 9, 56656642635143908256800, 159810186867604370697600⟩, ⟨0, 41, 1, 9, 70388108783622628199200, 36054737281105864120800⟩, ⟨0, 43, 1, 9, 140337811910674151473600, 11459257585467755263200⟩, ⟨0, 47, 1, 9, 31598160018334183475200, 94356014586723857167200⟩, ⟨0, 53, 1, 9, 32636170131655032143200, 34089489546705963770400⟩] [127678837394136817017895, 48943944763204185381227, 106201458682013218285023, 83487603531020786398410, 51067780435257194148051, 50456664304589711542316, 60380930953463392677151, 120154783404894288486922, 84270749732233486781206, 14125219412237128602320, 33654305050373656553699] 101 [(4, [100, 91, 24, 82, 64, 14, 16, 37, 10, 47, 39])],
  CaseCert.alive 58 [7, 9, 11, 13, 27] 9690712164777231700912800 [⟨0, 49, 7, 1, 8157516521205713270308000, 1384387452111033100130400⟩, ⟨0, 17, 6, 1, 9112553047106658191188800, 1140083784091439023636800⟩, ⟨0, 19, 6, 1, 1417760032809154295995200, 6630487270637053269045600⟩, ⟨0, 23, 2, 4, 8352187055235588369006400, 3370682492096428417708800⟩, ⟨0, 29, 2, 4, 8441036056919612235892000, 668324976881188393166400⟩, ⟨0, 31, 1, 9, 1541171663746078280816800, 3438639800404824151936800⟩, ⟨0, 37, 1, 9, 9254620731237262132852000, 1309555697942869148772000⟩, ⟨0, 41, 1, 9, 9596850914835816503672800, 4963535499032240627296800⟩, ⟨0, 43, 1, 9, 304587170635711976912800, 4281942584436451216682400⟩, ⟨0, 47, 1, 9, 2988086617069015041380800, 2886595112912366889633600⟩, ⟨0, 53, 1, 9, 3974620779532562842684000, 8410806784523635061169600⟩, ⟨0, 59, 1, 9, 4257285675592249717818400, 7391221142626702144764000⟩] [3649899800552491335388026, 9628429766339046394678568, 8608934902208207549745114, 9127253180358034690787571, 5443219704442098151234903, 2117704361016182868013221, 7782949841424780189877011, 1761376499996874176945708, 7988385821607647502721503, 5933678623355300950602998, 9366229596403895338793360, 8956881120202766272453577] 101 [(11, [36, 55, 86, 49, 28, 14, 81, 59, 7, 87, 62, 22])],
  CaseCert.dead 59 [7, 9, 11, 13, 27],
  CaseCert.alive 60 [7, 9, 11, 13, 27] 591133442051411133755680800 [⟨0, 49, 7, 1, 260116032805413737494040800, 253342903736319057323863200⟩, ⟨0, 17, 6, 1, 571173858604186096844131200, 243407887903522231546456800⟩, ⟨0, 19, 6, 1, 146778442504467629809687200, 248898291390067845791865600⟩, ⟨0, 23, 2, 4, 8352187055235588369006400, 565431988049175867070651200⟩, ⟨0, 29, 2, 4, 357306673988899953468752800, 407678235897524919831504000⟩, ⟨0, 31, 1, 9, 98448293311518395289944800, 381376414226716860487536000⟩, ⟨0, 37, 1, 9, 338738834333663139963887200, 175742374663933039765202400⟩, ⟨0, 41, 1, 9, 193720382045603218821016000, 576715553220888910981152000⟩, ⟨0, 43, 1, 9, 455768058915165601919814400, 178714761550426621833112800⟩, ⟨0, 47, 1, 9, 41750935276177941845032000, 12577307277689598590546400⟩, ⟨0, 53, 1, 9, 362530970876290135776457600, 211915762244845500780338400⟩, ⟨0, 59, 1, 9, 62401558664255639923295200, 520998965875819982293142400⟩, ⟨0, 61, 1, 9, 328821445911452654772712000, 407009910920643731438337600⟩] [115252705661374042957474880, 496647025595134867768803735, 265950415769197667047276710, 345341031031318155208200993, 361234263960331967239721647, 347935100251458605433647907, 112187894350093698812720171, 465666166478825407892109410, 91493715417786700752183772, 271957451309590153868050432, 360038323227408819405132886, 172484727729395895750445624, 537979400278360757167678776] 101 [(12, [27, 58, 72, 62, 24, 56, 7, 41, 72, 54, 66, 98, 30])],
  CaseCert.alive 61 [7, 9, 11, 13, 27] 591133442051411133755680800 [⟨0, 49, 7, 1, 260116032805413737494040800, 253342903736319057323863200⟩, ⟨0, 17, 6, 1, 571173858604186096844131200, 243407887903522231546456800⟩, ⟨0, 19, 6, 1, 146778442504467629809687200, 248898291390067845791865600⟩, ⟨0, 23, 2, 4, 8352187055235588369006400, 565431988049175867070651200⟩, ⟨0, 29, 2, 4, 357306673988899953468752800, 407678235897524919831504000⟩, ⟨0, 31, 2, 4, 270857642286567414721640800, 171619386402022587219391200⟩, ⟨0, 37, 1, 9, 338738834333663139963887200, 175742374663933039765202400⟩, ⟨0, 41, 1, 9, 193720382045603218821016000, 576715553220888910981152000⟩, ⟨0, 43, 1, 9, 455768058915165601919814400, 178714761550426621833112800⟩, ⟨0, 47, 1, 9, 41750935276177941845032000, 12577307277689598590546400⟩, ⟨0, 53, 1, 9, 362530970876290135776457600, 211915762244845500780338400⟩, ⟨0, 59, 1, 9, 62401558664255639923295200, 520998965875819982293142400⟩, ⟨0, 61, 1, 9, 328821445911452654772712000, 407009910920643731438337600⟩] [572933157914098867672801754, 520698544059817549236680684, 244954681838312639371604348, 376528657224936098339301789, 368440384372745156496075040, 78023120618047911554528252, 266467490657302212931210593, 281379893592341329165540260, 139416007903822784183788327, 138194125283677138156927820, 432685888156158041726143002, 114291513760635672424921856, 323803874269809926614126060] 101 [(5, [38, 9, 55, 20, 31, 85, 62, 14, 53, 43, 42, 40, 80])],
  CaseCert.dead 62 [7, 9, 11, 13, 27],
  CaseCert.dead 63 [7, 9, 11, 13, 27],
  CaseCert.dead 64 [7, 9, 11, 13, 27],
  CaseCert.dead 65 [7, 9, 11, 13, 27],
  CaseCert.alive 66 [7, 9, 11, 13, 27] 79211881234889091923261227200 [⟨0, 49, 7, 1, 50506458607175360106726908800, 33947949100666753681397668800⟩, ⟨0, 17, 6, 1, 44315048570408609994764510400, 23297612127908556448018008000⟩, ⟨0, 19, 6, 1, 55122188553285703069088001600, 33352371046269091336109990400⟩, ⟨0, 23, 2, 4, 50845828203476593091357555200, 20663969017797154414763798400⟩, ⟨0, 29, 2, 4, 68337652509901180335372044800, 38240218527187837480195075200⟩, ⟨0, 31, 2, 4, 18595994345880312561147745600, 10220887901276011861065964800⟩, ⟨0, 37, 1, 9, 69501351554348765789378540800, 49239818064931057141486708800⟩, ⟨0, 41, 1, 9, 8469588570765359091400547200, 50231924685539424146458339200⟩, ⟨0, 43, 1, 9, 54840044727644989907442448000, 68159060597462707003736404800⟩, ⟨0, 47, 1, 9, 16593487312715689687004094400, 33707183504208124222664352000⟩, ⟨0, 53, 1, 9, 24007868652932735486003689600, 71739062250465592685217715200⟩, ⟨0, 59, 1, 9, 14840737609949533983815315200, 24166336647932265332520374400⟩, ⟨0, 61, 1, 9, 58259898766949743762829430400, 44150884622725067629358716800⟩, ⟨0, 67, 1, 9, 35389976225987822337361763200, 43743874711804423897920379200⟩] [36090695692887549311324543950, 29035381624378435932585467804, 65481772156261917252468585249, 3781560961229808273926690633, 59940379188005512089619069436, 16257912647878977470093019159, 59065870686319996002892584339, 12067419195718818783457872617, 25527572008844457243932100129, 42906943653777542947869880684, 44994458945897886502650816309, 38208202558889442865350159611, 57484359109479887611023496225, 52325194645914373499553270683] 101 [(13, [4, 15, 90, 18, 28, 73, 32, 85, 90, 92, 48, 18, 40, 14])],
  CaseCert.dead 67 [7, 9, 11, 13, 17, 27],
  CaseCert.alive 68 [7, 9, 11, 13, 17, 27] 79211881234889091923261227200 [⟨0, 49, 7, 1, 50506458607175360106726908800, 33947949100666753681397668800⟩, ⟨0, 19, 6, 1, 55122188553285703069088001600, 33352371046269091336109990400⟩, ⟨0, 23, 6, 1, 78527168017957454333860468800, 61991907053391463244291395200⟩, ⟨0, 29, 2, 4, 68337652509901180335372044800, 38240218527187837480195075200⟩, ⟨0, 31, 2, 4, 18595994345880312561147745600, 10220887901276011861065964800⟩, ⟨0, 37, 1, 9, 69501351554348765789378540800, 49239818064931057141486708800⟩, ⟨0, 41, 1, 9, 8469588570765359091400547200, 50231924685539424146458339200⟩, ⟨0, 43, 1, 9, 54840044727644989907442448000, 68159060597462707003736404800⟩, ⟨0, 47, 1, 9, 16593487312715689687004094400, 33707183504208124222664352000⟩, ⟨0, 53, 1, 9, 24007868652932735486003689600, 71739062250465592685217715200⟩, ⟨0, 59, 1, 9, 14840737609949533983815315200, 24166336647932265332520374400⟩, ⟨0, 61, 1, 9, 58259898766949743762829430400, 44150884622725067629358716800⟩, ⟨0, 67, 1, 9, 35389976225987822337361763200, 43743874711804423897920379200⟩] [42025278331495981386103968574, 21032829161885728617701429800, 22360241733658110765412579492, 58639831275280998710521575973, 71128968257231888058598406346, 3755592241811249291653805243, 57075129755046577684641162416, 49527751646842025145763085531, 16117419188947527880729019884, 55529875508064425753913492693, 20583822715626346509733464547, 63954274583011811775463901013, 38034262181621681971217344745] 101 [(2, [85, 19, 79, 11, 11, 11, 41, 11, 8, 41, 57, 41, 71])],
  CaseCert.dead 69 [7, 9, 11, 13, 17, 27],
  CaseCert.alive 70 [7, 9, 11, 13, 17, 27] 5624043567677125526551547131200 [⟨0, 49, 7, 1, 5516126263814522702811751585600, 2410304386147339511379234484800⟩, ⟨0, 19, 6, 1, 5441530112525743953850851451200, 1776013758213829113647856988800⟩, ⟨0, 23, 6, 1, 3643061823587966590880615692800, 2200712700395396945172344529600⟩, ⟨0, 29, 2, 4, 3791296070549688500728649723200, 1939325368164526043638464528000⟩, ⟨0, 31, 2, 4, 3979190056090334908724209105600, 5079781286934177894949784505600⟩, ⟨0, 37, 1, 9, 4505366700708137913492007264000, 2584020017581381998685845979200⟩, ⟨0, 41, 1, 9, 5078029987603667242180119088000, 2743435886671768549537340064000⟩, ⟨0, 43, 1, 9, 1639077669425426828372666992000, 1177125397885909993929393585600⟩, ⟨0, 47, 1, 9, 2313738043124499355461579683200, 4786420057597553639618337984000⟩, ⟨0, 53, 1, 9, 895338562236712746641877188800, 4032333123994920188848279075200⟩, ⟨0, 59, 1, 9, 2074349649717065923988607222400, 2955005942338828666493185780800⟩, ⟨0, 61, 1, 9, 4969396535330073443005025516800, 3687897421427623296099375168000⟩, ⟨0, 67, 1, 9, 2887017700681995131574765942400, 2182464668053809905825973513600⟩, ⟨0, 71, 1, 9, 1961373933265987958567999550400, 2693203961986229125390881724800⟩] [2274118637689015720869731817107, 4384796248656484153120169275291, 1245089388235973429318014545217, 207891420450135786431664517762, 5354608842883405541524720506634, 2046169884732713104402498078261, 1294138659536962226120383588642, 4912587752246551555513073929691, 2466828335799447171739452500225, 2269974598043381492241475956928, 3988481370176157837242358384443, 4891243632223007749700251256810, 1771222875542170352649419257737, 2373549463520979753822641046148] 101 [(13, [57, 1, 31, 86, 23, 40, 60, 8, 18, 40, 27, 87, 0, 28])],
  CaseCert.dead 71 [7, 9, 11, 13, 17, 27],
  CaseCert.alive 72 [7, 9, 11, 13, 17, 27] 410555180440430163438262940577600 [⟨0, 49, 7, 1, 224853825403222418238322089702400, 58650740062918594776894705796800⟩, ⟨0, 19, 6, 1, 151666662872131007644191076862400, 367338845657226988339498420516800⟩, ⟨0, 23, 6, 1, 161116281718547481334323935366400, 142801801892323535108961022809600⟩, ⟨0, 29, 2, 4, 290617518022083090354857553414400, 283141503752020802371215821088000⟩, ⟨0, 31, 2, 4, 245813063466206732550440735747200, 145680870478862316058738462785600⟩, ⟨0, 37, 1, 9, 235091152975470284502105439643200, 221921719156989277534196184096000⟩, ⟨0, 41, 1, 9, 72566552799729173560798684662400, 160216655781631283292980659737600⟩, ⟨0, 43, 1, 9, 277217212485604577629398476420800, 372364000864576194746331504244800⟩, ⟨0, 47, 1, 9, 103546522261312758833389428044800, 139763465681848566276855469132800⟩, ⟨0, 53, 1, 9, 400202431867312625131801723504000, 302106642210882573096080277028800⟩, ⟨0, 59, 1, 9, 221412048789124961459498945339200, 396638055679737615525101484964800⟩, ⟨0, 61, 1, 9, 381780315569697483721958683307200, 296138162940638150676779825990400⟩, ⟨0, 67, 1, 9, 126615976189578756715708802828800, 300256773754941462813057971467200⟩, ⟨0, 71, 1, 9, 7585417500943113485119546681600, 98301944612497363076767182955200⟩, ⟨0, 73, 1, 9, 347986569653881185073691727582400, 56240435676771255265515471312000⟩] [180729526928307640133650427680881, 325360704132845561871170448024308, 294993725823731052357545443929824, 295358590641101527249880621383246, 23040280479525671951960738302735, 112386586505342322046533947346780, 71334291321444148026611192219633, 386295281258183481527272772049359, 297979519232465939254009112045080, 378043431360280062887085228120380, 244176871403049667757735818591270, 229592231570635826934146472204126, 9799192434651335284571979402751, 254317579845204619118478704262520, 84628087666881480040328440616727] 101 [(14, [35, 89, 64, 14, 55, 76, 93, 13, 48, 85, 0, 39, 63, 14, 70])],
  CaseCert.alive 73 [7, 9, 11, 13, 17, 27] 410555180440430163438262940577600 [⟨0, 49, 7, 1, 224853825403222418238322089702400, 58650740062918594776894705796800⟩, ⟨0, 19, 6, 1, 151666662872131007644191076862400, 367338845657226988339498420516800⟩, ⟨0, 23, 6, 1, 161116281718547481334323935366400, 142801801892323535108961022809600⟩, ⟨0, 29, 2, 4, 290617518022083090354857553414400, 283141503752020802371215821088000⟩, ⟨0, 31, 2, 4, 245813063466206732550440735747200, 145680870478862316058738462785600⟩, ⟨0, 37, 2, 4, 39920451100821328589312500537600, 33288257873548391630129427614400⟩, ⟨0, 41, 1, 9, 72566552799729173560798684662400, 160216655781631283292980659737600⟩, ⟨0, 43, 1, 9, 277217212485604577629398476420800, 372364000864576194746331504244800⟩, ⟨0, 47, 1, 9, 103546522261312758833389428044800, 139763465681848566276855469132800⟩, ⟨0, 53, 1, 9, 400202431867312625131801723504000, 302106642210882573096080277028800⟩, ⟨0, 59, 1, 9, 221412048789124961459498945339200, 396638055679737615525101484964800⟩, ⟨0, 61, 1, 9, 381780315569697483721958683307200, 296138162940638150676779825990400⟩, ⟨0, 67, 1, 9, 126615976189578756715708802828800, 300256773754941462813057971467200⟩, ⟨0, 71, 1, 9, 7585417500943113485119546681600, 98301944612497363076767182955200⟩, ⟨0, 73, 1, 9, 347986569653881185073691727582400, 56240435676771255265515471312000⟩] [41624993556723425801914651005340, 96212528314268866698261293283701, 279237117645478504299892722461723, 56331828144512487687514078384564, 134733814566383596366251145098646, 195146456694462103119713395078247, 189999595512797971611177280967443, 54248464994943776054366992601780, 175628368649307124545427101494375, 204224478057811150834298628749767, 319649190038151727844256799186419, 47998312778570508177976643938284, 300324790430732971412513661668507, 350202017105277968143077937522488, 72827764439578959964888618666757] 101 [(5, [26, 88, 18, 2, 99, 24, 14, 87, 93, 51, 85, 25, 93, 97, 76])],
  CaseCert.dead 74 [7, 9, 11, 13, 17, 27],
  CaseCert.dead 75 [7, 9, 11, 13, 17, 19, 27],
  CaseCert.dead 76 [7, 9, 11, 13, 17, 19, 27],
  CaseCert.dead 77 [7, 9, 11, 13, 17, 19, 27],
  CaseCert.alive 78 [7, 9, 11, 13, 17, 19, 27] 32433859254793982911622772305630400 [⟨0, 49, 7, 1, 6793736712450105033250529138944000, 18533633859882275949498727031788800⟩, ⟨0, 23, 6, 1, 8782775070967580913537845687496000, 14101677936866949092009901002448000⟩, ⟨0, 29, 2, 4, 18765600637841440445076689879406400, 13420907277845786032395629919571200⟩, ⟨0, 31, 2, 4, 26110789431213307029161005992136000, 29295098681749403920175407243795200⟩, ⟨0, 37, 2, 4, 26315451999288351788638140697504000, 7012726325360861170080599417433600⟩, ⟨0, 41, 1, 9, 31685315446712851758307045109137600, 17403534234279698147700024163996800⟩, ⟨0, 43, 1, 9, 22447196956268833403295597267611200, 14331240135839201751647271483883200⟩, ⟨0, 47, 1, 9, 29663519513972284526388321149632000, 16561970683299055103807373092236800⟩, ⟨0, 53, 1, 9, 30781285784459144719563259326246400, 17134869040268519274064860840710400⟩, ⟨0, 59, 1, 9, 28960274679619236402137904785771200, 29135500686509849056203507325396800⟩, ⟨0, 61, 1, 9, 9413994285259161079363743376014400, 8507241771749241419442038637542400⟩, ⟨0, 67, 1, 9, 1768836697951299410468760565139200, 15490798450050857510028786772838400⟩, ⟨0, 71, 1, 9, 11913685650273417853194744823432000, 5024964109897659324335922469886400⟩, ⟨0, 73, 1, 9, 23749631854758400501054679340505600, 11551785488008815831536877807484800⟩, ⟨0, 79, 1, 9, 3283154016101984727565252350860800, 11906100232772474739709625276750400⟩] [19083119420566931287175501971607622, 422849350076493588180067149545132, 22630774853081894922865711444209841, 8977172150053060100031164738425991, 14777183101380851890602306740446185, 7202259304119069387938063491207927, 6513192189042304514174488166881727, 28905314771070266347898352028913895, 3713165650421218692767336131644807, 9491534956615948006358625079305093, 18997643055585411911427254219533501, 525232410525259360464322794493095, 17183409950234794066686304244292139, 31921900849781400803263353705006351, 22124760715695795971857098132779301] 101 [(14, [21, 15, 39, 99, 73, 81, 82, 76, 99, 80, 39, 13, 12, 28, 41])],
  CaseCert.dead 79 [7, 9, 11, 13, 17, 19, 27],
  CaseCert.dead 80 [7, 9, 11, 13, 17, 19, 27, 81],
  CaseCert.alive 81 [7, 9, 11, 13, 17, 19, 27, 81] 97301577764381948734868316916891200 [⟨0, 49, 7, 1, 39227595967244087944873301444574400, 83401352369470241772744271643049600⟩, ⟨0, 23, 6, 1, 8782775070967580913537845687496000, 46535537191660932003632673308078400⟩, ⟨0, 29, 2, 4, 51199459892635423356699462185036800, 13420907277845786032395629919571200⟩, ⟨0, 31, 2, 4, 90978507940801272852406550603396800, 94162817191337369743420951855056000⟩, ⟨0, 37, 2, 4, 58749311254082334700260913003134400, 39446585580154844081703371723064000⟩, ⟨0, 41, 2, 4, 13171375119422644676073241591273600, 2373209213765413383777276022363200⟩, ⟨0, 43, 1, 9, 54881056211062816314918369573241600, 79198958645427167574892816095144000⟩, ⟨0, 47, 1, 9, 29663519513972284526388321149632000, 16561970683299055103807373092236800⟩, ⟨0, 53, 1, 9, 63215145039253127631186031631876800, 49568728295062502185687633146340800⟩, ⟨0, 59, 1, 9, 61394133934413219313760677091401600, 94003219196097814879449051936657600⟩, ⟨0, 61, 1, 9, 9413994285259161079363743376014400, 73374960281337207242687583248803200⟩, ⟨0, 67, 1, 9, 66636555207539265233714305176400000, 47924657704844840421651559078468800⟩, ⟨0, 71, 1, 9, 44347544905067400764817517129062400, 69892682619485625147581467081147200⟩, ⟨0, 73, 1, 9, 56183491109552383412677451646136000, 43985644742802798743159650113115200⟩, ⟨0, 79, 1, 9, 3283154016101984727565252350860800, 44339959487566457651332397582380800⟩] [8421191950093739526830378672909930, 34246922762268860410264941293376901, 60799857681788147291078070314165652, 61291477739462621637526608942945501, 6265318142575565631839500375810809, 53222365806897419794873110923021410, 94863018561601022721215702466913335, 85725701896759913252838916079873300, 18436244291119393321513333021389673, 71045627601321713493305462997061520, 44479544544616845613958976077564488, 74132598581943816933886425712234315, 69057261340196460211253081493477377, 21898852596366866493413180759454677, 16085748936523335704731534263487724] 101 [(5, [88, 88, 68, 79, 55, 49, 8, 14, 83, 62, 54, 34, 94, 9, 99])],
  CaseCert.alive 82 [7, 9, 11, 13, 17, 19, 27, 81] 8076030954443701744994070304101969600 [⟨0, 49, 7, 1, 7434147506060272191794865387128305600, 1153718707777671677856295757728852800⟩, ⟨0, 23, 6, 1, 1176401708243550965731957648690190400, 3160186025651883291519418814648596800⟩, ⟨0, 29, 2, 4, 3651357837174767526546827188110011200, 7797547128428401684821860983270867200⟩, ⟨0, 31, 2, 4, 1842406907699676350080036255107438400, 7294479571755601576123676403705004800⟩, ⟨0, 37, 2, 4, 4340018732886888079034466857346347200, 3055795496275995254862621196146691200⟩, ⟨0, 41, 2, 4, 4878250263338520081419489087435833600, 196976364742529310853513909856145600⟩, ⟨0, 43, 1, 9, 2584722078084993483421494609412412800, 3192849447105649527090678957435662400⟩, ⟨0, 47, 1, 9, 3921726630089250233921120997825280000, 7216878725247563261484062824942185600⟩, ⟨0, 53, 1, 9, 5998611388666552000458153363562240000, 5790361816393597477542918331242921600⟩, ⟨0, 59, 1, 9, 2104727266986434142745995332346116800, 7391621551524743969994572820703497600⟩, ⟨0, 61, 1, 9, 495921883107168904753705327960470400, 6884485403788073618683469767431187200⟩, ⟨0, 67, 1, 9, 5126318598955400599446866784854742400, 2772368835107539404997964432751422400⟩, ⟨0, 71, 1, 9, 4617521699831018991303628412222948800, 2502432126729034343519289390003427200⟩, ⟨0, 73, 1, 9, 1418405579810899665700833888482612800, 7633508710364594800062888369630628800⟩, ⟨0, 79, 1, 9, 4187250997884525780326902879777182400, 920054159367003996265147249834401600⟩, ⟨0, 83, 1, 9, 6365511009107957219768341307213593600, 7394919910093028103849992085683731200⟩] [4332202025825793409554468450020162682, 5044537382072518228245101790374932412, 3885053185551323948257450131685052250, 5168052494603469960148031024340123074, 7245855182834123960733982126878224068, 2318193858630279478271172451106769884, 368339935496222639929827817714402477, 1452227934766545416804968083415225649, 1257401705230814913177718882792587926, 7887042770144365757568417079318165311, 7559047067777881651779926377861602664, 3805094704184217371798430579752975444, 207858527448717157849497371547230852, 5298013166362178740644012642702607188, 3643188937274537236715389963852959450, 663078505009014070930794883783478769] 101 [(15, [83, 32, 70, 27, 81, 22, 50, 25, 27, 51, 50, 7, 45, 72, 74, 82])],
  CaseCert.dead 83 [7, 9, 11, 13, 17, 19, 27, 81],
  CaseCert.dead 84 [7, 9, 11, 13, 17, 19, 27, 81],
  CaseCert.alive 85 [7, 9, 11, 13, 17, 19, 27, 81] 8076030954443701744994070304101969600 [⟨0, 49, 7, 1, 7434147506060272191794865387128305600, 1153718707777671677856295757728852800⟩, ⟨0, 23, 6, 1, 1176401708243550965731957648690190400, 3160186025651883291519418814648596800⟩, ⟨0, 29, 2, 4, 3651357837174767526546827188110011200, 7797547128428401684821860983270867200⟩, ⟨0, 31, 2, 4, 1842406907699676350080036255107438400, 7294479571755601576123676403705004800⟩, ⟨0, 37, 2, 4, 4340018732886888079034466857346347200, 3055795496275995254862621196146691200⟩, ⟨0, 41, 2, 4, 4878250263338520081419489087435833600, 196976364742529310853513909856145600⟩, ⟨0, 43, 2, 4, 290647214366774647876734077205966400, 6385698894211299054181357914871324800⟩, ⟨0, 47, 1, 9, 3921726630089250233921120997825280000, 7216878725247563261484062824942185600⟩, ⟨0, 53, 1, 9, 5998611388666552000458153363562240000, 5790361816393597477542918331242921600⟩, ⟨0, 59, 1, 9, 2104727266986434142745995332346116800, 7391621551524743969994572820703497600⟩, ⟨0, 61, 1, 9, 495921883107168904753705327960470400, 6884485403788073618683469767431187200⟩, ⟨0, 67, 1, 9, 5126318598955400599446866784854742400, 2772368835107539404997964432751422400⟩, ⟨0, 71, 1, 9, 4617521699831018991303628412222948800, 2502432126729034343519289390003427200⟩, ⟨0, 73, 1, 9, 1418405579810899665700833888482612800, 7633508710364594800062888369630628800⟩, ⟨0, 79, 1, 9, 4187250997884525780326902879777182400, 920054159367003996265147249834401600⟩, ⟨0, 83, 1, 9, 6365511009107957219768341307213593600, 7394919910093028103849992085683731200⟩] [4690680873188513349469582595905370944, 7080567105911494480655813832925621354, 3729806949991056824983775935732665387, 4300566028089626227940303461303684355, 4956514981351376929385079223124376709, 2135248957744143773370083660569488053, 3822599982272816820755340956150105410, 6934105329169366640288328000118751322, 1146841800762403818052630354665859578, 6089568932682959693270371393254164152, 8027708470812762350149215740886371121, 5319692653044368796406789717661206650, 4750883250930542861054754213047358461, 4433196558421010506085723798888518599, 3400294846232949127017896341845678402, 3786523827418424568505334313237773046] 101 [(6, [2, 98, 46, 68, 45, 86, 26, 59, 49, 92, 45, 50, 66, 21, 20, 61])],
  CaseCert.alive 86 [7, 9, 11, 13, 17, 19, 27, 81] 8076030954443701744994070304101969600 [⟨0, 49, 7, 1, 7434147506060272191794865387128305600, 1153718707777671677856295757728852800⟩, ⟨0, 23, 6, 1, 1176401708243550965731957648690190400, 3160186025651883291519418814648596800⟩, ⟨0, 29, 6, 1, 1882691482970862675552022485497740800, 7240579476397801564477442341608662400⟩, ⟨0, 31, 2, 4, 1842406907699676350080036255107438400, 7294479571755601576123676403705004800⟩, ⟨0, 37, 2, 4, 4340018732886888079034466857346347200, 3055795496275995254862621196146691200⟩, ⟨0, 41, 2, 4, 4878250263338520081419489087435833600, 196976364742529310853513909856145600⟩, ⟨0, 43, 2, 4, 290647214366774647876734077205966400, 6385698894211299054181357914871324800⟩, ⟨0, 47, 1, 9, 3921726630089250233921120997825280000, 7216878725247563261484062824942185600⟩, ⟨0, 53, 1, 9, 5998611388666552000458153363562240000, 5790361816393597477542918331242921600⟩, ⟨0, 59, 1, 9, 2104727266986434142745995332346116800, 7391621551524743969994572820703497600⟩, ⟨0, 61, 1, 9, 495921883107168904753705327960470400, 6884485403788073618683469767431187200⟩, ⟨0, 67, 1, 9, 5126318598955400599446866784854742400, 2772368835107539404997964432751422400⟩, ⟨0, 71, 1, 9, 4617521699831018991303628412222948800, 2502432126729034343519289390003427200⟩, ⟨0, 73, 1, 9, 1418405579810899665700833888482612800, 7633508710364594800062888369630628800⟩, ⟨0, 79, 1, 9, 4187250997884525780326902879777182400, 920054159367003996265147249834401600⟩, ⟨0, 83, 1, 9, 6365511009107957219768341307213593600, 7394919910093028103849992085683731200⟩] [3907358526675068196703357328826360656, 6127677575157203581435155980672513734, 7308227845212524465223121704836806987, 1847604110673014766636746346953072125, 2059851667618838167309685140701071548, 2896986281743453453247499573376362606, 5447410416871797373805857651739367399, 1593254520346184020486752778370481749, 5736625289366930211550938264022526382, 148786935983401721646384749721682605, 4179628772554054523692400966424146985, 1762884611996950266759524160386110102, 6607860902401723228975094105995216664, 474599160038489713515645582012109988, 7438109444165138601519947899607602683, 3661014731588766802077951182001309492] 101 [(2, [61, 20, 75, 87, 95, 58, 20, 46, 0, 95, 52, 20, 92, 52, 69, 0])],
  CaseCert.dead 87 [7, 9, 11, 13, 17, 19, 27, 81],
  CaseCert.alive 88 [7, 9, 11, 13, 17, 19, 27, 81] 718766754945489455304472257065075294400 [⟨0, 49, 7, 1, 645440592907112710046326419411183904000, 308042894976638337987630967313603697600⟩, ⟨0, 23, 6, 1, 98088773161567971905660801297913825600, 625014569517816917656062832230500256000⟩, ⟨0, 29, 6, 1, 276467743934056722005350412824964707200, 322205786699702169619246184201585476800⟩, ⟨0, 31, 2, 4, 365263799857666254874813199939696070400, 556464584473927320235720457082638937600⟩, ⟨0, 37, 2, 4, 408141566455071975328737982062444827200, 641062240897328433109394175220202289600⟩, ⟨0, 41, 2, 4, 174474900306656256726294965473577195200, 105185378772510651995776427863181750400⟩, ⟨0, 43, 2, 4, 169887297257684511292752210463347328000, 668620237158594842143695122851232832000⟩, ⟨0, 47, 1, 9, 658080233940029091578440815630084817600, 15292909679691265006478133129044155200⟩, ⟨0, 53, 1, 9, 393648097201964235760173527960456780800, 54246547543055807947507340155854739200⟩, ⟨0, 59, 1, 9, 389754213080284117902461369929240657600, 596941881225914971354561705020147278400⟩, ⟨0, 61, 1, 9, 162016540971981203804635111409999862400, 329925723581536143418446281931509971200⟩, ⟨0, 67, 1, 9, 45506473371173909324417218305364590400, 697311030917265889474488010585520808000⟩, ⟨0, 71, 1, 9, 85377831244268036441244331453242644800, 172099082170046770988394765776144788800⟩, ⟨0, 73, 1, 9, 631348820026419635775238317608436241600, 177230158753682331444938364755771990400⟩, ⟨0, 79, 1, 9, 634117665444493261889864386599730811200, 655078561469306845340784841882093939200⟩, ⟨0, 83, 1, 9, 216342315824644202589614169213864803200, 588869148630039553743423053981025542400⟩, ⟨0, 89, 1, 9, 710253601331437521064559847790338544000, 621854383492165034364543413415851659200⟩] [299164453211247508979225041178240226341, 418308987516575860128334264575516468622, 284968435702029015514435498246347132051, 601500486228015447871055144784938960208, 372407393553344159801980844095048797069, 113978113404209887703439642719643027207, 711143783415528088832566158646912430139, 455612389634308906890867813759319750966, 443423773796418334743101453510499872578, 210671163608871109917835443001126561232, 363687015947112624171223675504928420584, 542589920755043299031487961102671563892, 277425703657417000527173965488230608157, 488394147096583433712560560667434775401, 218506648345462420127961276855950616837, 447454737273264669738048382661822146234, 391245898554142036650080436504256201021] 101 [(16, [71, 16, 79, 19, 18, 29, 62, 80, 10, 33, 11, 55, 7, 37, 11, 80, 35])],
  CaseCert.dead 89 [7, 9, 11, 13, 17, 19, 27, 81],
  CaseCert.dead 90 [7, 9, 11, 13, 17, 19, 27, 81],
  CaseCert.dead 91 [7, 9, 11, 13, 17, 19, 23, 27, 81],
  CaseCert.alive 92 [7, 9, 11, 13, 17, 19, 23, 27, 81] 718766754945489455304472257065075294400 [⟨0, 49, 7, 1, 645440592907112710046326419411183904000, 308042894976638337987630967313603697600⟩, ⟨0, 29, 6, 1, 276467743934056722005350412824964707200, 322205786699702169619246184201585476800⟩, ⟨0, 31, 6, 1, 630970567754457636055185631817523235200, 231860243530803050098216857117766224000⟩, ⟨0, 37, 2, 4, 408141566455071975328737982062444827200, 641062240897328433109394175220202289600⟩, ⟨0, 41, 2, 4, 174474900306656256726294965473577195200, 105185378772510651995776427863181750400⟩, ⟨0, 43, 2, 4, 169887297257684511292752210463347328000, 668620237158594842143695122851232832000⟩, ⟨0, 47, 1, 9, 658080233940029091578440815630084817600, 15292909679691265006478133129044155200⟩, ⟨0, 53, 1, 9, 393648097201964235760173527960456780800, 54246547543055807947507340155854739200⟩, ⟨0, 59, 1, 9, 389754213080284117902461369929240657600, 596941881225914971354561705020147278400⟩, ⟨0, 61, 1, 9, 162016540971981203804635111409999862400, 329925723581536143418446281931509971200⟩, ⟨0, 67, 1, 9, 45506473371173909324417218305364590400, 697311030917265889474488010585520808000⟩, ⟨0, 71, 1, 9, 85377831244268036441244331453242644800, 172099082170046770988394765776144788800⟩, ⟨0, 73, 1, 9, 631348820026419635775238317608436241600, 177230158753682331444938364755771990400⟩, ⟨0, 79, 1, 9, 634117665444493261889864386599730811200, 655078561469306845340784841882093939200⟩, ⟨0, 83, 1, 9, 216342315824644202589614169213864803200, 588869148630039553743423053981025542400⟩, ⟨0, 89, 1, 9, 710253601331437521064559847790338544000, 621854383492165034364543413415851659200⟩] [322874355482472649373275080749500303464, 469562048148875415218870793906940228345, 70799062383234660362713980769482559470, 261478532190818165550291154992158463897, 93527530972170913501999634917915078381, 331729089669054994644067942297551295064, 496967632257232039087465819621253280471, 315827106929192169668303521592034573628, 564024167501911374869519600763523215702, 350568363976719068544784861574151648484, 340822120690855137570914551177049852571, 2328478410157006638706309811543189466, 325621336926364042542743145599172047682, 314943255034225463960574501734193981352, 324312011880241106337383601653910069332, 155257480671174309097042731531122606906] 101 [(2, [0, 12, 75, 45, 62, 12, 69, 63, 37, 19, 76, 13, 32, 71, 38, 19])],
  CaseCert.alive 93 [7, 9, 11, 13, 17, 19, 23, 27, 81] 718766754945489455304472257065075294400 [⟨0, 49, 7, 1, 645440592907112710046326419411183904000, 308042894976638337987630967313603697600⟩, ⟨0, 29, 6, 1, 276467743934056722005350412824964707200, 322205786699702169619246184201585476800⟩, ⟨0, 31, 6, 1, 630970567754457636055185631817523235200, 231860243530803050098216857117766224000⟩, ⟨0, 37, 2, 4, 408141566455071975328737982062444827200, 641062240897328433109394175220202289600⟩, ⟨0, 41, 2, 4, 174474900306656256726294965473577195200, 105185378772510651995776427863181750400⟩, ⟨0, 43, 2, 4, 169887297257684511292752210463347328000, 668620237158594842143695122851232832000⟩, ⟨0, 47, 2, 4, 6346613466750906360859156943311480000, 30585819359382530012956266258088310400⟩, ⟨0, 53, 1, 9, 393648097201964235760173527960456780800, 54246547543055807947507340155854739200⟩, ⟨0, 59, 1, 9, 389754213080284117902461369929240657600, 596941881225914971354561705020147278400⟩, ⟨0, 61, 1, 9, 162016540971981203804635111409999862400, 329925723581536143418446281931509971200⟩, ⟨0, 67, 1, 9, 45506473371173909324417218305364590400, 697311030917265889474488010585520808000⟩, ⟨0, 71, 1, 9, 85377831244268036441244331453242644800, 172099082170046770988394765776144788800⟩, ⟨0, 73, 1, 9, 631348820026419635775238317608436241600, 177230158753682331444938364755771990400⟩, ⟨0, 79, 1, 9, 634117665444493261889864386599730811200, 655078561469306845340784841882093939200⟩, ⟨0, 83, 1, 9, 216342315824644202589614169213864803200, 588869148630039553743423053981025542400⟩, ⟨0, 89, 1, 9, 710253601331437521064559847790338544000, 621854383492165034364543413415851659200⟩] [216188548378299328602220134787769579289, 154194773009138765760893113370492485578, 368238460655638401026236609981236426407, 342191307788064829740191073154268650005, 306900605641717860892946115427186374431, 521176371066699060262995430468167557594, 226626868124419702989245440101960366861, 198460902355758044512862556928740207541, 210593279196880381791973087249325189331, 406508374714313682474432718468995219664, 511631975788530942573890594771292210254, 489922530391521950225121682494537963708, 158535213890848861268403252112959872841, 166407493272191368257150312340874738908, 503836526365657132755721942274103774200, 524706063206136461513390701511888093177] 101 [(6, [82, 63, 57, 54, 87, 2, 38, 89, 90, 97, 64, 2, 43, 23, 95, 99])],
  CaseCert.dead 94 [7, 9, 11, 13, 17, 19, 23, 27, 81],
  CaseCert.dead 95 [7, 9, 11, 13, 17, 19, 23, 27, 81],
  CaseCert.alive 96 [7, 9, 11, 13, 17, 19, 23, 27, 81] 69720375229712477164533808935312303556800 [⟨0, 49, 7, 1, 42333912379745501117705717329185550979200, 39840214416978558379733605105892744889600⟩, ⟨0, 29, 6, 1, 25433304167026187657661879410102600011200, 24041508699900854194666830667349070192000⟩, ⟨0, 31, 6, 1, 14287538911718757286840158516053953828800, 40482798520478212547148663252761982710400⟩, ⟨0, 37, 2, 4, 34908945803838565829943406321186058958400, 60298702901372953223380591511621451724800⟩, ⟨0, 41, 2, 4, 5924608939870571899162073021994179550400, 42512423920556388514959639594702624120000⟩, ⟨0, 43, 2, 4, 54077393918169393659128171490343994408000, 50263526328397367258152280860341428145600⟩, ⟨0, 47, 2, 4, 26600716546449860752626332668351097372800, 47469191645761686580108125232553057740800⟩, ⟨0, 53, 1, 9, 59332522002732099570726898607296630921600, 38148884559653996939084536964604845342400⟩, ⟨0, 59, 1, 9, 64359995403228845640000492248720941859200, 43722947177955282289622897128924664942400⟩, ⟨0, 61, 1, 9, 21725019189336664862938802823362258694400, 62862633403839118754907532646593060584000⟩, ⟨0, 67, 1, 9, 10827007797553515738891501074281494006400, 60354951691392890679745685346986770243200⟩, ⟨0, 71, 1, 9, 64055619021392829558539275210244943846400, 56954672722863713740041703073917093046400⟩, ⟨0, 73, 1, 9, 61007756235447533881350907911074760971200, 18146399032390918714056744791382654350400⟩, ⟨0, 79, 1, 9, 57416691306138160230943172694740679068800, 3530145581251264666558673870142395116800⟩, ⟨0, 83, 1, 9, 19623044699352859495810365109970897752000, 63840343583833111620536981675707651449600⟩, ⟨0, 89, 1, 9, 35929824593660420830983700443979027969600, 33685125110984679978370267238409315201600⟩, ⟨0, 97, 1, 9, 22890122706942917954106101253936925019200, 10062734569236852374262611598911054121600⟩] [28392423449427111150946747911429707954085, 28928441511556303523000556959609923100288, 54901700933840664300347852406443508059885, 57701436475746791361354617304038625410437, 4563192839573395587987879328659144887764, 49840655081557666231191606333699692080605, 44027216258212854383006364599037963132019, 37557916094261767705923732456708181721304, 44040769247804091918957857207457274519876, 49613007853467481842442046541013777834584, 3121231303161696443051740792515763458893, 21673132153154002965693962675449870870976, 33242754800111091038834816172306767296359, 15154291418509113244870678665152154088799, 22095753277158811046449880140687717962824, 53903321213829745243534027889923171216275, 37340040723873613583613035072862399776146] 101 [(16, [39, 6, 91, 65, 88, 16, 16, 66, 70, 18, 75, 23, 69, 62, 71, 62, 52])]
]

set_option maxRecDepth 65536 in
private theorem certTable_ok : checkTableAux 26 certTable = true := by
  decide +kernel

end OMA.Proof_oeis_a284815_R2_H1

theorem OMA.solution : OMA.R_oeis_a284815_R2.H1 := by
  intro n hn26 hn97
  dsimp only
  intro r hrL hrem hpos hS
  obtain ⟨c, _, hcn, hok⟩ := OMA.Proof_oeis_a284815_R2_H1.checkTableAux_lookup 26
    OMA.Proof_oeis_a284815_R2_H1.certTable OMA.Proof_oeis_a284815_R2_H1.certTable_ok n hn26 hn97
  rw [← hcn] at hrL hrem hpos hS
  exact OMA.Proof_oeis_a284815_R2_H1.checkCase_sound hok hrL hrem hpos hS
