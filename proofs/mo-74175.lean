import OMAStatements.S_mo_74175

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace MO74175

open OMA.S_mo_74175

/-! ### Section 1: Elementary properties of `f n` -/

lemma f_symm : ∀ (n : ℕ) (x : ℝ), f n (1 - x) = f n x
  | 0, x => by simp only [f]; ring
  | n + 1, x => by simp only [f]; rw [sub_sub_cancel]; ring

lemma f_nonneg : ∀ (n : ℕ) {x : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ f n x
  | 0, x, hx0, hx1 => by simp only [f]; nlinarith
  | n + 1, x, hx0, hx1 => by
    simp only [f]
    have h1 : 0 ≤ f n (x ^ 2) := f_nonneg n (sq_nonneg x) (by nlinarith)
    have h2 : 0 ≤ f n ((1 - x) ^ 2) := f_nonneg n (sq_nonneg (1 - x)) (by nlinarith)
    linarith

lemma x8 : ∀ (n : ℕ) {x : ℝ}, 0 ≤ x → x ≤ 1 → f n x ≤ x
  | 0, x, hx0, hx1 => by simp only [f]; nlinarith
  | n + 1, x, hx0, hx1 => by
    simp only [f]
    have h1 : f n (x ^ 2) ≤ x ^ 2 := x8 n (sq_nonneg x) (by nlinarith)
    have h2 : f n ((1 - x) ^ 2) ≤ 1 - (1 - x) ^ 2 := by
      rw [← f_symm]
      exact x8 n (by nlinarith) (by nlinarith)
    linarith

lemma z8 (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : f n x ≤ 1 - x := by
  rw [← f_symm]
  exact x8 n (by linarith) (by linarith)

lemma x6 : ∀ (n : ℕ) {x y : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
    |f n x - f n y| ≤ |x - y|
  | 0, x, y, hx0, hx1, hy0, hy1 => by
    simp only [f]
    have heq : x * (1 - x) - y * (1 - y) = (x - y) * (1 - x - y) := by ring
    rw [heq, abs_mul]
    have h1 : |1 - x - y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (x - y)]
  | n + 1, x, y, hx0, hx1, hy0, hy1 => by
    simp only [f]
    have h1 := x6 n (sq_nonneg x) (by nlinarith : x ^ 2 ≤ 1)
      (sq_nonneg y) (by nlinarith : y ^ 2 ≤ 1)
    have h2 := x6 n (sq_nonneg (1 - x)) (by nlinarith : (1 - x) ^ 2 ≤ 1)
      (sq_nonneg (1 - y)) (by nlinarith : (1 - y) ^ 2 ≤ 1)
    have ha : |x ^ 2 - y ^ 2| = |x - y| * (x + y) := by
      rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul,
        abs_of_nonneg (show 0 ≤ x + y by linarith)]
    have hb : |(1 - x) ^ 2 - (1 - y) ^ 2| = |x - y| * (2 - x - y) := by
      rw [show (1 - x) ^ 2 - (1 - y) ^ 2 = -(x - y) * (2 - x - y) by ring, abs_mul, abs_neg,
        abs_of_nonneg (show 0 ≤ 2 - x - y by linarith)]
    have htri : |(f n (x ^ 2) + f n ((1 - x) ^ 2)) / 2 - (f n (y ^ 2) + f n ((1 - y) ^ 2)) / 2| ≤
        (|f n (x ^ 2) - f n (y ^ 2)| + |f n ((1 - x) ^ 2) - f n ((1 - y) ^ 2)|) / 2 := by
      rw [show (f n (x ^ 2) + f n ((1 - x) ^ 2)) / 2 - (f n (y ^ 2) + f n ((1 - y) ^ 2)) / 2 =
        ((f n (x ^ 2) - f n (y ^ 2)) + (f n ((1 - x) ^ 2) - f n ((1 - y) ^ 2))) / 2 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le (f n (x ^ 2) - f n (y ^ 2)) (f n ((1 - x) ^ 2) - f n ((1 - y) ^ 2))]
    linarith

/-! ### Section 2: Chebyshev polynomials and algebraic identities -/

noncomputable def chebT : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

lemma v5 : ∀ (n : ℕ) (θ : ℝ), chebT n (Real.cos θ) = Real.cos ((n : ℝ) * θ)
  | 0, θ => by simp [chebT]
  | 1, θ => by simp [chebT]
  | n + 2, θ => by
    rw [chebT, v5 (n + 1) θ, v5 n θ]
    have h1 : Real.cos (((n + 2 : ℕ) : ℝ) * θ) =
        Real.cos (((n + 1 : ℕ) : ℝ) * θ + θ) := by push_cast; ring_nf
    have h2 : Real.cos ((n : ℝ) * θ) =
        Real.cos (((n + 1 : ℕ) : ℝ) * θ - θ) := by push_cast; ring_nf
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring

lemma t5 (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) : |chebT n x| ≤ 1 := by
  have hx' := abs_le.mp hx
  rw [← Real.cos_arccos hx'.1 hx'.2, v5]
  exact Real.abs_cos_le_one _

lemma x9 : ∀ (n : ℕ) (x : ℝ), chebT n (-x) = (-1 : ℝ) ^ n * chebT n x
  | 0, x => by simp [chebT]
  | 1, x => by simp [chebT]
  | n + 2, x => by
    rw [chebT, chebT, x9 (n + 1) x, x9 n x]
    ring

lemma qy (n : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    chebT (2 * n) u = chebT n (2 * u ^ 2 - 1) := by
  have hu' := abs_le.mp hu
  set θ := Real.arccos u
  have hcos : Real.cos θ = u := Real.cos_arccos hu'.1 hu'.2
  have h2 : Real.cos (2 * θ) = 2 * u ^ 2 - 1 := by rw [Real.cos_two_mul, hcos]
  rw [← h2, ← hcos, v5, v5]
  congr 1; push_cast; ring

lemma v6 : ∀ (k : ℕ) (u : ℝ),
    2 * u * chebT k u = chebT (k + 1) u + chebT (if k = 0 then 1 else k - 1) u
  | 0, u => by simp [chebT]; ring
  | k + 1, u => by simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; rw [chebT]; ring

lemma qz : ∀ (k : ℕ) (u : ℝ),
    2 * (2 * u ^ 2 - 1) * chebT k u =
      chebT (k + 2) u + chebT (if k = 0 then 2 else if k = 1 then 1 else k - 2) u
  | 0, u => by simp [chebT]; ring
  | 1, u => by simp [chebT]; ring
  | k + 2, u => by
    have h1 := v6 (k + 2) u
    have h2 := v6 (k + 3) u
    have h3 := v6 (k + 1) u
    simp only [if_neg (show k + 2 ≠ 0 by omega), if_neg (show k + 2 ≠ 1 by omega),
      if_neg (show k + 3 ≠ 0 by omega), if_neg (show k + 1 ≠ 0 by omega),
      show k + 2 - 1 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega,
      show k + 1 - 1 = k by omega, show k + 2 - 2 = k by omega,
      show k + 2 + 1 = k + 3 by omega, show k + 3 + 1 = k + 4 by omega,
      show k + 1 + 1 = k + 2 by omega] at h1 h2 h3 ⊢
    linear_combination 2 * u * h1 + h2 + h3

lemma t6 : ∀ (n : ℕ) (θ : ℝ), |Real.sin ((n : ℝ) * θ)| ≤ (n : ℝ) * |Real.sin θ|
  | 0, θ => by simp
  | n + 1, θ => by
    have heq : ((n + 1 : ℕ) : ℝ) * θ = (n : ℝ) * θ + θ := by push_cast; ring
    rw [heq, Real.sin_add]
    have h1 := t6 n θ
    have htri := abs_add_le (Real.sin ((n : ℝ) * θ) * Real.cos θ)
      (Real.cos ((n : ℝ) * θ) * Real.sin θ)
    rw [abs_mul, abs_mul] at htri
    have hc1 := Real.abs_cos_le_one θ
    have hc2 := Real.abs_cos_le_one ((n : ℝ) * θ)
    have hmul1 : |Real.sin ((n : ℝ) * θ)| * |Real.cos θ| ≤ |Real.sin ((n : ℝ) * θ)| :=
      mul_le_of_le_one_right (abs_nonneg _) hc1
    have hmul2 : |Real.cos ((n : ℝ) * θ)| * |Real.sin θ| ≤ |Real.sin θ| :=
      mul_le_of_le_one_left (abs_nonneg _) hc2
    push_cast
    linarith

lemma qv (n : ℕ) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |chebT n a - chebT n b| ≤ (n : ℝ) ^ 2 * |a - b| := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  set α := Real.arccos a
  set β := Real.arccos b
  have hca : Real.cos α = a := Real.cos_arccos ha'.1 ha'.2
  have hcb : Real.cos β = b := Real.cos_arccos hb'.1 hb'.2
  rw [← hca, ← hcb, v5, v5, Real.cos_sub_cos, Real.cos_sub_cos]
  have h1 : (((n : ℝ) * α + (n : ℝ) * β) / 2) = (n : ℝ) * ((α + β) / 2) := by ring
  have h2 : (((n : ℝ) * α - (n : ℝ) * β) / 2) = (n : ℝ) * ((α - β) / 2) := by ring
  rw [h1, h2]
  simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs1 := t6 n ((α + β) / 2)
  have hs2 := t6 n ((α - β) / 2)
  have hprod : |Real.sin ((n : ℝ) * ((α + β) / 2))| * |Real.sin ((n : ℝ) * ((α - β) / 2))| ≤
      ((n : ℝ) * |Real.sin ((α + β) / 2)|) * ((n : ℝ) * |Real.sin ((α - β) / 2)|) :=
    mul_le_mul hs1 hs2 (abs_nonneg _) (by positivity)
  linarith

/-! ### Section 3: Computable Chebyshev operator (Part 1) and soundness -/

def q5 : Nat := 1152921504606846976  -- 2^60
def biasB : Nat := 115292150460684697600000  -- 100000 * 2^60
def t9 : Nat := 576460752

def u6 : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: u6 xs ys

def s6 : List Int → List Int → List Int
  | [], ys => ys.map (fun y => -16 * y)
  | xs, [] => xs
  | x :: xs, y :: ys => (x - 16 * y) :: s6 xs ys

def mul8q (v : List Int) : List Int :=
  let a0 := v.headD 0
  let a1 := (v.drop 1).headD 0
  let t0 := v.map (fun x => -2 * x)
  let t1 := 0 :: v.map (fun x => 4 * x)
  let t2 := u6 [0, 4 * a0] ((v.drop 1).map (fun x => 4 * x))
  let t3 := 0 :: 0 :: v
  let t4 := u6 [0, a1, a0] (v.drop 2)
  u6 (u6 t0 t1) (u6 t2 (u6 t3 t4))

def r4 : List Int → List Int
  | [] => []
  | [x] => [x]
  | x :: _ :: rest => x :: r4 rest

def q9 (maxM : Nat) : List (List Int) :=
  let rec go : Nat → List Int → List Int → List (List Int) → List (List Int)
    | 0, _, _, acc => acc.reverse
    | n + 1, wPrev2, wPrev1, acc =>
      let wOdd := s6 (mul8q wPrev1) wPrev2
      let wEven := s6 (mul8q wOdd) wPrev1
      go n wOdd wEven (r4 wEven :: acc)
  match maxM with
  | 0 => [[1]]
  | m + 1 =>
    let w0 : List Int := [1]
    let w1 : List Int := [-1, 4, 1]
    let w2 := s6 (mul8q w1) w0
    go m w1 w2 [r4 w2, [1]]

def r7 (cj : Int) (den : Int) : List Int → List Int → List Int × Nat
  | acc, [] => (acc, 0)
  | [], v :: vs =>
    let (rest, cnt) := r7 cj den [] vs
    (Int.tdiv (cj * v) den :: rest, cnt + 1)
  | a :: as, v :: vs =>
    let (rest, cnt) := r7 cj den as vs
    ((a + Int.tdiv (cj * v) den) :: rest, cnt + 1)

def qd (wEven : List (List Int)) (cs : List Int) : List Int × Nat :=
  let rec go : List Int → List (List Int) → Int → List Int → Nat → List Int × Nat
    | [], _, _, acc, err => (acc, err)
    | _, [], _, acc, err => (acc, err)
    | cj :: cs', wj :: ws', den, acc, err =>
      let (acc', cnt) := r7 cj den acc wj
      go cs' ws' (den * 16) acc' (err + cnt)
  go cs wEven 1 [] 0

def y6 : List Int → Nat
  | [] => 0
  | x :: xs => x.natAbs + y6 xs

def stepT (wEven : List (List Int)) (mOut : Nat) (st : List Int × Nat) : List Int × Nat :=
  let (cs, eps) := st
  let (full, rErr) := qd wEven cs
  let kept := full.take (mOut + 1)
  let tailErr := y6 (full.drop (mOut + 1))
  (kept, eps + tailErr + rErr)

def z7 (wEven : List (List Int)) : List Int × Nat :=
  ([3, 5, 9, 13, 19, 26, 36, 50, 69, 95, 118] : List Nat).foldl
    (fun st mOut => stepT wEven mOut st) ([144115188075855872, -144115188075855872], 0)

def uj : List Int × Nat := z7 (q9 95)

def v7 : List Int := [
  16596705225237956, -13537398058152538, -1681629615853132, -562873663994509,
  -264607410900401, -146898143681778, -94587253234635, -62291140646656,
  -46152288451138, -32347912302014, -27009040359220, -17864591451704,
  -14906517640758, -14037077522550, -10300182030381, -4768650754009,
  -8847357168750, -7423571039816, -5477331915873, -4353114365518,
  -4589565419134, -3752726923773, -4497853332276, -1768937344274,
  -2385983552824, -2157217437244, -1760567727987, -1216161335956,
  -2070111399412, -2257554537689, -1722736601927, -1615345155954,
  -1674718752246, -1333740369474, -1105363173585, -912521512111,
  -838146390500, -780418767083, -645878218864, -447223074077,
  -299900998487, -237853238558, -244481814419, -272522679197,
  -312060366805, -367346681779, -429900801692, -490578268779,
  -542278784132, -581205469990, -607642188728, -624290060262,
  -634329098729, -639881478215, -641324788589, -637735700097,
  -628032314518, -611834592420, -589623906301, -562445855261,
  -531537930666, -498088416266, -463145070992, -427607604812,
  -392245903245, -357705568654, -324500992908, -293007441504,
  -263469496005, -236014268984, -210678055101, -187429469003,
  -166196403089, -146883761171, -129386198067, -113591360531,
  -99389751934, -86672293723, -75332277003, -65261945664,
  -56358748760, -48521349399, -41650380516, -35651821312,
  -30435707452, -25916375485, -22014554822, -18658243784,
  -15779043206, -13316541898, -11216784355, -9430609035,
  -7914888457, -6631729066, -5547603252, -4633356532,
  -3864591561, -3218014804, -2676567755, -2222946555,
  -1843401379, -1527493730, -1263560067, -1043990719,
  -861531317, -710318316, -584378997, -480859526,
  -394551708, -323773764, -265074220, -216886293,
  -177010588, -144665695, -117610973, -95812307,
  -77609867, -63285042, -50861085
]

noncomputable def q7 (k : ℕ) : List Int → ℝ → ℝ
  | [], _ => 0
  | a :: as, u => (a : ℝ) * chebT k u + q7 (k + 1) as u

noncomputable def q6 (j : ℕ) : List Int → ℝ → ℝ
  | [], _ => 0
  | c :: cs, u => (c : ℝ) * chebT (2 * j) u + q6 (j + 1) cs u

lemma v8 : ∀ (k : ℕ) (xs ys : List Int) (u : ℝ),
    q7 k (u6 xs ys) u = q7 k xs u + q7 k ys u
  | _, [], ys, _ => by simp [u6, q7]
  | _, x :: xs, [], _ => by simp [u6, q7]
  | k, x :: xs, y :: ys, u => by
    simp only [u6, q7, Int.cast_add]
    rw [v8 (k + 1) xs ys u]; ring

lemma s4 (m : Int) : ∀ (k : ℕ) (xs : List Int) (u : ℝ),
    q7 k (xs.map (fun x => m * x)) u = (m : ℝ) * q7 k xs u
  | _, [], _ => by simp [q7]
  | k, x :: xs, u => by
    simp only [List.map_cons, q7, Int.cast_mul]
    rw [s4 m (k + 1) xs u]; ring

lemma r9 : ∀ (k : ℕ) (xs ys : List Int) (u : ℝ),
    q7 k (s6 xs ys) u = q7 k xs u - 16 * q7 k ys u
  | k, [], ys, u => by
    simp only [s6, q7, zero_sub]
    rw [s4 (-16) k ys u]; push_cast; ring
  | _, x :: xs, [], _ => by simp [s6, q7]
  | k, x :: xs, y :: ys, u => by
    simp only [s6, q7, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    rw [r9 (k + 1) xs ys u]; ring

lemma z4 (k : ℕ) (xs : List Int) (u : ℝ) :
    2 * u * q7 (k + 1) xs u =
      q7 (k + 2) xs u + q7 k xs u := by
  induction xs generalizing k with
  | nil => simp [q7]
  | cons x xs ih =>
    simp only [q7]
    have hm := v6 (k + 1) u
    simp only [if_neg (show k + 1 ≠ 0 by omega), show k + 1 - 1 = k by omega,
      show k + 1 + 1 = k + 2 by omega] at hm
    have hih := ih (k + 1)
    rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 2 = k + 2 + 1 by omega] at hih
    rw [show k + 1 + 1 = k + 2 by omega]
    linear_combination (x : ℝ) * hm + hih

lemma z5 (k : ℕ) (xs : List Int) (u : ℝ) :
    2 * (2 * u ^ 2 - 1) * q7 (k + 2) xs u =
      q7 (k + 4) xs u + q7 k xs u := by
  induction xs generalizing k with
  | nil => simp [q7]
  | cons x xs ih =>
    simp only [q7]
    have hm := qz (k + 2) u
    simp only [if_neg (show k + 2 ≠ 0 by omega), if_neg (show k + 2 ≠ 1 by omega),
      show k + 2 - 2 = k by omega, show k + 2 + 2 = k + 4 by omega] at hm
    have hih := ih (k + 1)
    rw [show k + 1 + 2 = k + 2 + 1 by omega, show k + 1 + 4 = k + 4 + 1 by omega] at hih
    linear_combination (x : ℝ) * hm + hih

lemma w7 (v : List Int) (u : ℝ) :
    q7 0 (mul8q v) u = 4 * (u ^ 2 + 2 * u - 1) * q7 0 v u := by
  unfold mul8q
  simp only [v8, s4]
  cases v with
  | nil => simp [q7]
  | cons a0 rest =>
    cases rest with
    | nil =>
      simp [q7, chebT]
      ring
    | cons a1 rest2 =>
      have hs1 := z4 0 (a1 :: rest2) u
      have hs2 := z5 0 rest2 u
      simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero, q7,
        s4, Int.cast_zero, zero_mul, zero_add, Int.cast_mul, Int.cast_ofNat,
        Int.cast_neg, chebT] at hs1 hs2 ⊢
      linarith

lemma t7 : ∀ (k : ℕ) (v : List Int) (u : ℝ),
    (q7 (2 * k) v u + q7 (2 * k) v (-u)) / 2 =
      q6 k (r4 v) u
  | _, [], _ => by simp [q7, q6, r4]
  | k, [x], u => by
    simp only [q7, q6, r4, add_zero, x9]
    have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    rw [hpow]; ring
  | k, x :: y :: rest, u => by
    simp only [q7, q6, r4]
    have ih := t7 (k + 1) rest u
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    rw [x9 (2 * k), x9 (2 * k + 1)]
    have hpe : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have hpo : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, hpe]; ring
    rw [hpe, hpo]
    linarith

lemma w8 : ∀ (n m : ℕ) (wPrev2 wPrev1 : List Int) (acc : List (List Int)),
    (∀ u, q7 0 wPrev2 u = (4 : ℝ) ^ (2 * m - 1) * chebT (2 * m - 1) ((u ^ 2 + 2 * u - 1) / 2)) →
    (∀ u, q7 0 wPrev1 u = (4 : ℝ) ^ (2 * m) * chebT (2 * m) ((u ^ 2 + 2 * u - 1) / 2)) →
    m ≥ 1 →
    acc.length = m + 1 →
    (∀ j (hj : j < acc.length) (u : ℝ),
      q6 0 (acc.reverse[j]'(by simpa using hj)) u =
        (4 : ℝ) ^ (2 * j) * ((chebT (2 * j) ((u ^ 2 + 2 * u - 1) / 2) +
          chebT (2 * j) ((u ^ 2 - 2 * u - 1) / 2)) / 2)) →
    let res := q9.go n wPrev2 wPrev1 acc
    res.length = m + 1 + n ∧
    ∀ j (hj : j < res.length) (u : ℝ),
      q6 0 (res[j]'hj) u =
        (4 : ℝ) ^ (2 * j) * ((chebT (2 * j) ((u ^ 2 + 2 * u - 1) / 2) +
          chebT (2 * j) ((u ^ 2 - 2 * u - 1) / 2)) / 2)
  | 0, m, _, _, acc, _, _, _, hlen, hacc => by
    simp only [q9.go, Nat.add_zero]
    exact ⟨by simpa using hlen, fun j hj u => hacc j (by simpa using hj) u⟩
  | n + 1, m, wPrev2, wPrev1, acc, h2, h1, hm, hlen, hacc => by
    simp only [q9.go]
    set wOdd := s6 (mul8q wPrev1) wPrev2
    set wEven := s6 (mul8q wOdd) wPrev1
    have hOdd : ∀ u, q7 0 wOdd u =
        (4 : ℝ) ^ (2 * m + 1) * chebT (2 * m + 1) ((u ^ 2 + 2 * u - 1) / 2) := by
      intro u
      simp only [wOdd, r9, w7, h1 u, h2 u]
      have hsub : 2 * m - 1 + 2 = 2 * m + 1 := by omega
      have hsub1 : 2 * m - 1 + 1 = 2 * m := by omega
      have hch : chebT (2 * m + 1) ((u ^ 2 + 2 * u - 1) / 2) =
          2 * ((u ^ 2 + 2 * u - 1) / 2) * chebT (2 * m) ((u ^ 2 + 2 * u - 1) / 2) -
          chebT (2 * m - 1) ((u ^ 2 + 2 * u - 1) / 2) := by
        rw [← hsub, chebT, hsub1]
      rw [hch]
      have hp1 : (4 : ℝ) ^ (2 * m) = 4 * (4 : ℝ) ^ (2 * m - 1) := by
        conv_lhs => rw [← hsub1, pow_succ]
        ring
      have hp2 : (4 : ℝ) ^ (2 * m + 1) = 16 * (4 : ℝ) ^ (2 * m - 1) := by
        conv_lhs => rw [← hsub, pow_succ, pow_succ]
        ring
      rw [hp2, hp1]; ring
    have hEv : ∀ u, q7 0 wEven u =
        (4 : ℝ) ^ (2 * (m + 1)) * chebT (2 * (m + 1)) ((u ^ 2 + 2 * u - 1) / 2) := by
      intro u
      simp only [wEven, r9, w7, hOdd u, h1 u]
      have hch : chebT (2 * (m + 1)) ((u ^ 2 + 2 * u - 1) / 2) =
          2 * ((u ^ 2 + 2 * u - 1) / 2) * chebT (2 * m + 1) ((u ^ 2 + 2 * u - 1) / 2) -
          chebT (2 * m) ((u ^ 2 + 2 * u - 1) / 2) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, chebT]
      rw [hch, show 2 * (m + 1) = (2 * m) + 2 by omega, pow_add, pow_add]
      ring
    have hlen' : (r4 wEven :: acc).length = (m + 1) + 1 := by simp [hlen]
    have hacc' : ∀ j (hj : j < (r4 wEven :: acc).length) (u : ℝ),
        q6 0 ((r4 wEven :: acc).reverse[j]'(by simpa using hj)) u =
          (4 : ℝ) ^ (2 * j) * ((chebT (2 * j) ((u ^ 2 + 2 * u - 1) / 2) +
            chebT (2 * j) ((u ^ 2 - 2 * u - 1) / 2)) / 2) := by
      intro j hj u
      simp only [List.reverse_cons]
      by_cases hjm : j < acc.reverse.length
      · rw [List.getElem_append_left hjm]
        exact hacc j (by simpa using hjm) u
      · have hj_eq : j = m + 1 := by
          simp only [List.length_cons, List.length_reverse] at hj hjm
          omega
        subst hj_eq
        have hidx : (acc.reverse ++ [r4 wEven])[m + 1]'(by simp [hlen]) =
            r4 wEven := by
          rw [List.getElem_append_right (by simp [hlen])]
          simp [hlen]
        rw [hidx, ← t7 0 wEven u, hEv u, hEv (-u)]
        have hneg : ((-u) ^ 2 + 2 * -u - 1) / 2 = (u ^ 2 - 2 * u - 1) / 2 := by ring
        rw [hneg]; ring
    have hrec := w8 n (m + 1) wOdd wEven (r4 wEven :: acc)
      (by simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using hOdd)
      hEv (by omega) hlen' hacc'
    refine ⟨?_, hrec.2⟩
    linarith [hrec.1]

lemma qw (maxM : ℕ) :
    (q9 maxM).length = maxM + 1 ∧
    ∀ j (hj : j < (q9 maxM).length) (u : ℝ),
      q6 0 ((q9 maxM)[j]'hj) u =
        (4 : ℝ) ^ (2 * j) * ((chebT (2 * j) ((u ^ 2 + 2 * u - 1) / 2) +
          chebT (2 * j) ((u ^ 2 - 2 * u - 1) / 2)) / 2) := by
  cases maxM with
  | zero =>
    refine ⟨rfl, fun j hj u => ?_⟩
    have hj0 : j = 0 := by simpa [q9] using hj
    subst hj0
    simp [q9, q6, chebT]
  | succ m =>
    simp only [q9]
    set w0 : List Int := [1]
    set w1 : List Int := [-1, 4, 1]
    set w2 := s6 (mul8q w1) w0
    have hw0 : ∀ u, q7 0 w0 u = (4 : ℝ) ^ 0 * chebT 0 ((u ^ 2 + 2 * u - 1) / 2) := by
      intro u; simp [w0, q7, chebT]
    have hw1 : ∀ u, q7 0 w1 u = (4 : ℝ) ^ 1 * chebT 1 ((u ^ 2 + 2 * u - 1) / 2) := by
      intro u; simp [w1, q7, chebT]; ring
    have hw2 : ∀ u, q7 0 w2 u = (4 : ℝ) ^ 2 * chebT 2 ((u ^ 2 + 2 * u - 1) / 2) := by
      intro u; simp [w2, r9, w7, hw1 u, hw0 u, chebT]; ring
    have hacc : ∀ j (hj : j < ([r4 w2, [1]] : List (List Int)).length) (u : ℝ),
        q6 0 (([r4 w2, [1]] : List (List Int)).reverse[j]'(by simpa using hj)) u =
          (4 : ℝ) ^ (2 * j) * ((chebT (2 * j) ((u ^ 2 + 2 * u - 1) / 2) +
            chebT (2 * j) ((u ^ 2 - 2 * u - 1) / 2)) / 2) := by
      intro j hj u
      have hj2 : j = 0 ∨ j = 1 := by simp at hj; omega
      rcases hj2 with rfl | rfl
      · simp [q6, chebT]
      · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.getElem_cons_succ, List.getElem_cons_zero]
        rw [← t7 0 w2 u, hw2 u, hw2 (-u)]
        have hneg : ((-u) ^ 2 + 2 * -u - 1) / 2 = (u ^ 2 - 2 * u - 1) / 2 := by ring
        rw [hneg]; ring
    have hres := w8 m 1 w1 w2 [r4 w2, [1]] hw1 hw2 (le_refl 1) rfl hacc
    have hlen_go : (q9.go m w1 w2 [r4 w2, [1]]).length = 1 + 1 + m := hres.1
    refine ⟨by rw [hlen_go]; omega, hres.2⟩

lemma y3 (a d : Int) (hd : 0 < d) :
    |(Int.tdiv a d : ℝ) - (a : ℝ) / (d : ℝ)| ≤ 1 := by
  cases d with
  | negSucc _ => omega
  | ofNat m =>
    have hm : 0 < m := by
      cases m with
      | zero => exact absurd hd (by decide)
      | succ k => exact Nat.succ_pos k
    have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    cases a with
    | ofNat n =>
      change |((n / m : ℕ) : ℝ) - (n : ℝ) / (m : ℝ)| ≤ 1
      have h1 : (n / m) * m ≤ n := Nat.div_mul_le_self n m
      have h2 : n < (n / m + 1) * m := by
        have := Nat.div_add_mod n m
        have := Nat.mod_lt n hm
        nlinarith
      have h1r : ((n / m : ℕ) : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      have h2r : (n : ℝ) < (((n / m : ℕ) : ℝ) + 1) * (m : ℝ) := by exact_mod_cast h2
      have hlo : (n : ℝ) / (m : ℝ) - 1 ≤ ((n / m : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hmr]; linarith
      have hhi : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hmr]; exact h1r
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    | negSucc n =>
      have ht : Int.tdiv (Int.negSucc n) (Int.ofNat m) = -(((n + 1) / m : ℕ) : Int) := rfl
      have ha : (Int.negSucc n : ℝ) = -((n + 1 : ℕ) : ℝ) := by simp
      rw [ht, ha, Int.cast_neg, Int.cast_natCast]
      have h1 : ((n + 1) / m) * m ≤ n + 1 := Nat.div_mul_le_self (n + 1) m
      have h2 : n + 1 < ((n + 1) / m + 1) * m := by
        have := Nat.div_add_mod (n + 1) m
        have := Nat.mod_lt (n + 1) hm
        nlinarith
      have h1r : (((n + 1) / m : ℕ) : ℝ) * (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      have h2r : ((n + 1 : ℕ) : ℝ) < ((((n + 1) / m : ℕ) : ℝ) + 1) * (m : ℝ) := by exact_mod_cast h2
      have hlo : ((n + 1 : ℕ) : ℝ) / (m : ℝ) - 1 ≤ (((n + 1) / m : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hmr]; linarith
      have hhi : (((n + 1) / m : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hmr]; exact h1r
      have hcast : ((Int.ofNat m : Int) : ℝ) = (m : ℝ) := by simp
      rw [hcast, neg_div]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma t8 (cj den : Int) (hden : 0 < den) :
    ∀ (k : ℕ) (acc w : List Int) (u : ℝ) (_ : |u| ≤ 1),
      let (res, cnt) := r7 cj den acc w
      |q6 k res u - (q6 k acc u + (cj : ℝ) * q6 k w u / (den : ℝ))| ≤
        (cnt : ℝ)
  | k, acc, [], u, _ => by simp [r7, q6]
  | k, [], v :: vs, u, hu => by
    simp only [r7]
    have ih := t8 cj den hden (k + 1) [] vs u hu
    set p := r7 cj den [] vs
    simp only [q6] at ih ⊢
    have h1 := y3 (cj * v) den hden
    have hc := t5 (2 * k) hu
    have hterm : |(Int.tdiv (cj * v) den : ℝ) * chebT (2 * k) u -
        (cj : ℝ) * ((v : ℝ) * chebT (2 * k) u) / (den : ℝ)| ≤ 1 := by
      have heq : (Int.tdiv (cj * v) den : ℝ) * chebT (2 * k) u -
          (cj : ℝ) * ((v : ℝ) * chebT (2 * k) u) / (den : ℝ) =
          ((Int.tdiv (cj * v) den : ℝ) - ((cj * v : Int) : ℝ) / (den : ℝ)) * chebT (2 * k) u := by
        push_cast; ring
      rw [heq, abs_mul]
      exact mul_le_one₀ h1 (abs_nonneg _) hc
    have heq2 : ((Int.tdiv (cj * v) den : ℝ) * chebT (2 * k) u + q6 (k + 1) p.1 u) -
        (0 + (cj : ℝ) * ((v : ℝ) * chebT (2 * k) u + q6 (k + 1) vs u) / (den : ℝ)) =
        ((Int.tdiv (cj * v) den : ℝ) * chebT (2 * k) u -
          (cj : ℝ) * ((v : ℝ) * chebT (2 * k) u) / (den : ℝ)) +
        (q6 (k + 1) p.1 u - (0 + (cj : ℝ) * q6 (k + 1) vs u / (den : ℝ))) := by
      ring
    rw [heq2]; push_cast
    linarith [abs_add_le
      ((Int.tdiv (cj * v) den : ℝ) * chebT (2 * k) u -
        (cj : ℝ) * ((v : ℝ) * chebT (2 * k) u) / (den : ℝ))
      (q6 (k + 1) p.1 u - (0 + (cj : ℝ) * q6 (k + 1) vs u / (den : ℝ)))]
  | k, a :: as, v :: vs, u, hu => by
    simp only [r7]
    have ih := t8 cj den hden (k + 1) as vs u hu
    set p := r7 cj den as vs
    simp only [q6] at ih ⊢
    have h1 := y3 (cj * v) den hden
    have hc := t5 (2 * k) hu
    have hterm : |(Int.tdiv (cj * v) den : ℝ) * chebT (2 * k) u -
        (cj : ℝ) * ((v : ℝ) * chebT (2 * k) u) / (den : ℝ)| ≤ 1 := by
      have heq : (Int.tdiv (cj * v) den : ℝ) * chebT (2 * k) u -
          (cj : ℝ) * ((v : ℝ) * chebT (2 * k) u) / (den : ℝ) =
          ((Int.tdiv (cj * v) den : ℝ) - ((cj * v : Int) : ℝ) / (den : ℝ)) * chebT (2 * k) u := by
        push_cast; ring
      rw [heq, abs_mul]
      exact mul_le_one₀ h1 (abs_nonneg _) hc
    have heq2 : (((a + Int.tdiv (cj * v) den : Int) : ℝ) * chebT (2 * k) u +
        q6 (k + 1) p.1 u) -
        (((a : ℝ) * chebT (2 * k) u + q6 (k + 1) as u) +
          (cj : ℝ) * ((v : ℝ) * chebT (2 * k) u + q6 (k + 1) vs u) / (den : ℝ)) =
        ((Int.tdiv (cj * v) den : ℝ) * chebT (2 * k) u -
          (cj : ℝ) * ((v : ℝ) * chebT (2 * k) u) / (den : ℝ)) +
        (q6 (k + 1) p.1 u -
          (q6 (k + 1) as u + (cj : ℝ) * q6 (k + 1) vs u / (den : ℝ))) := by
      push_cast; ring
    rw [heq2]; push_cast
    linarith [abs_add_le
      ((Int.tdiv (cj * v) den : ℝ) * chebT (2 * k) u -
        (cj : ℝ) * ((v : ℝ) * chebT (2 * k) u) / (den : ℝ))
      (q6 (k + 1) p.1 u -
        (q6 (k + 1) as u + (cj : ℝ) * q6 (k + 1) vs u / (den : ℝ)))]

lemma y7 : ∀ (cs : List Int) (ws : List (List Int)) (j : ℕ) (acc : List Int)
    (err : ℕ) (u : ℝ) (_ : |u| ≤ 1),
    cs.length ≤ ws.length →
    (∀ i (hi : i < ws.length),
      q6 0 (ws[i]'hi) u =
        (4 : ℝ) ^ (2 * (j + i)) * ((chebT (2 * (j + i)) ((u ^ 2 + 2 * u - 1) / 2) +
          chebT (2 * (j + i)) ((u ^ 2 - 2 * u - 1) / 2)) / 2)) →
    let (res, err') := qd.go cs ws ((16 : Int) ^ j) acc err
    |q6 0 res u -
      (q6 0 acc u +
        (q6 j cs ((u ^ 2 + 2 * u - 1) / 2) +
         q6 j cs ((u ^ 2 - 2 * u - 1) / 2)) / 2)| ≤
      ((err' - err : ℕ) : ℝ) ∧ err ≤ err'
  | [], _, _, acc, err, _, _, _, _ => by
    simp [qd.go, q6]
  | _ :: _, [], _, _, _, _, _, hlen, _ => by simp at hlen
  | cj :: cs', wj :: ws', j, acc, err, u, hu, hlen, hws => by
    simp only [qd.go]
    have hden_pos : (0 : Int) < (16 : Int) ^ j := by positivity
    have hstep := t8 cj ((16 : Int) ^ j) hden_pos 0 acc wj u hu
    set p := r7 cj ((16 : Int) ^ j) acc wj
    have hws' : ∀ i (hi : i < ws'.length),
        q6 0 (ws'[i]'hi) u =
          (4 : ℝ) ^ (2 * (j + 1 + i)) * ((chebT (2 * (j + 1 + i)) ((u ^ 2 + 2 * u - 1) / 2) +
            chebT (2 * (j + 1 + i)) ((u ^ 2 - 2 * u - 1) / 2)) / 2) := by
      intro i hi
      have h := hws (i + 1) (by simpa using Nat.succ_lt_succ hi)
      simpa [show j + (i + 1) = j + 1 + i by omega] using h
    have hpow_eq : (16 : Int) ^ j * 16 = (16 : Int) ^ (j + 1) := by rw [pow_succ]
    rw [hpow_eq]
    have ih := y7 cs' ws' (j + 1) p.1 (err + p.2) u hu
      (by simp at hlen; omega) hws'
    set q := qd.go cs' ws' ((16 : Int) ^ (j + 1)) p.1 (err + p.2)
    have hwj0 := hws 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hwj0
    have hden_eq : (((16 : Int) ^ j : Int) : ℝ) = (4 : ℝ) ^ (2 * j) := by
      push_cast; rw [pow_mul]; norm_num
    have hden_ne : (4 : ℝ) ^ (2 * j) ≠ 0 := by positivity
    have hterm : (cj : ℝ) * q6 0 wj u / (((16 : Int) ^ j : Int) : ℝ) =
        (cj : ℝ) * ((chebT (2 * j) ((u ^ 2 + 2 * u - 1) / 2) +
          chebT (2 * j) ((u ^ 2 - 2 * u - 1) / 2)) / 2) := by
      rw [hwj0, hden_eq]; field_simp [hden_ne]
    have hle2 : err + p.2 ≤ q.2 := ih.2
    refine ⟨?_, by omega⟩
    have hsub : ((q.2 - err : ℕ) : ℝ) = ((q.2 - (err + p.2) : ℕ) : ℝ) + (p.2 : ℝ) := by
      have : q.2 - err = q.2 - (err + p.2) + p.2 := by omega
      rw [this]; push_cast; ring
    rw [hsub]
    simp only [q6]
    have hsplit : q6 0 q.1 u -
        (q6 0 acc u +
          (((cj : ℝ) * chebT (2 * j) ((u ^ 2 + 2 * u - 1) / 2) +
            q6 (j + 1) cs' ((u ^ 2 + 2 * u - 1) / 2)) +
           ((cj : ℝ) * chebT (2 * j) ((u ^ 2 - 2 * u - 1) / 2) +
            q6 (j + 1) cs' ((u ^ 2 - 2 * u - 1) / 2))) / 2) =
        (q6 0 q.1 u -
          (q6 0 p.1 u +
            (q6 (j + 1) cs' ((u ^ 2 + 2 * u - 1) / 2) +
             q6 (j + 1) cs' ((u ^ 2 - 2 * u - 1) / 2)) / 2)) +
        (q6 0 p.1 u -
          (q6 0 acc u + (cj : ℝ) * q6 0 wj u / (((16 : Int) ^ j : Int) : ℝ))) := by
      rw [hterm]; ring
    rw [hsplit]
    linarith [abs_add_le
      (q6 0 q.1 u -
        (q6 0 p.1 u +
          (q6 (j + 1) cs' ((u ^ 2 + 2 * u - 1) / 2) +
           q6 (j + 1) cs' ((u ^ 2 - 2 * u - 1) / 2)) / 2))
      (q6 0 p.1 u -
        (q6 0 acc u + (cj : ℝ) * q6 0 wj u / (((16 : Int) ^ j : Int) : ℝ))),
      ih.1, hstep]

lemma u7 : ∀ (k m : ℕ) (xs : List Int) (u : ℝ),
    q6 k xs u =
      q6 k (xs.take m) u + q6 (k + m) (xs.drop m) u
  | k, 0, xs, u => by simp [q6]
  | k, m + 1, [], u => by simp [q6]
  | k, m + 1, x :: xs, u => by
    simp only [List.take_succ_cons, List.drop_succ_cons, q6]
    rw [u7 (k + 1) m xs u, show k + 1 + m = k + (m + 1) by omega]
    ring

lemma s9 : ∀ (k : ℕ) (xs : List Int) (u : ℝ),
    |u| ≤ 1 → |q6 k xs u| ≤ (y6 xs : ℝ)
  | _, [], _, _ => by simp [q6, y6]
  | k, x :: xs, u, hu => by
    simp only [q6, y6, Nat.cast_add]
    have ih := s9 (k + 1) xs u hu
    have hc := t5 (2 * k) hu
    have hx : |(x : ℝ) * chebT (2 * k) u| ≤ (x.natAbs : ℝ) := by
      rw [abs_mul, show |(x : ℝ)| = (x.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hc
    linarith [abs_add_le ((x : ℝ) * chebT (2 * k) u) (q6 (k + 1) xs u)]

lemma uq (maxM k mOut : ℕ) (cs : List Int) (eps : ℕ)
    (hlen : cs.length ≤ maxM + 1)
    (happrox : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |f k x - q6 0 cs (2 * x - 1) / (q5 : ℝ)| ≤ (eps : ℝ) / (q5 : ℝ)) :
    (stepT (q9 maxM) mOut (cs, eps)).1.length ≤ mOut + 1 ∧
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |f (k + 1) x - q6 0 (stepT (q9 maxM) mOut (cs, eps)).1 (2 * x - 1) / (q5 : ℝ)| ≤
        ((stepT (q9 maxM) mOut (cs, eps)).2 : ℝ) / (q5 : ℝ) := by
  simp only [stepT]
  set wEven := q9 maxM
  set p := qd wEven cs
  refine ⟨List.length_take_le (mOut + 1) p.1, fun x hx0 hx1 => ?_⟩
  have hS : (0 : ℝ) < (q5 : ℝ) := by norm_num [q5]
  set u := 2 * x - 1
  have hu : |u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hq1 : (u ^ 2 + 2 * u - 1) / 2 = 2 * x ^ 2 - 1 := by simp only [u]; ring
  have hq2 : (u ^ 2 - 2 * u - 1) / 2 = 2 * (1 - x) ^ 2 - 1 := by simp only [u]; ring
  have hw := qw maxM
  have happ := y7 cs wEven 0 [] 0 u hu (by rw [hw.1]; exact hlen)
    (by intro i hi; simpa using hw.2 i hi u)
  simp only [Nat.sub_zero, q6, zero_add, hq1, hq2, pow_zero] at happ
  have htail := s9 (mOut + 1) (p.1.drop (mOut + 1)) u hu
  have hsplit := u7 0 (mOut + 1) p.1 u
  simp only [zero_add] at hsplit
  have hf1 := happrox (x ^ 2) (sq_nonneg x) (by nlinarith)
  have hf2 := happrox ((1 - x) ^ 2) (sq_nonneg (1 - x)) (by nlinarith)
  have hT : |f (k + 1) x -
      ((q6 0 cs (2 * x ^ 2 - 1) + q6 0 cs (2 * (1 - x) ^ 2 - 1)) / 2) / (q5 : ℝ)| ≤
      (eps : ℝ) / (q5 : ℝ) := by
    simp only [f]
    have heq : (f k (x ^ 2) + f k ((1 - x) ^ 2)) / 2 -
        (q6 0 cs (2 * x ^ 2 - 1) + q6 0 cs (2 * (1 - x) ^ 2 - 1)) / 2 / (q5 : ℝ) =
        ((f k (x ^ 2) - q6 0 cs (2 * x ^ 2 - 1) / (q5 : ℝ)) +
         (f k ((1 - x) ^ 2) - q6 0 cs (2 * (1 - x) ^ 2 - 1) / (q5 : ℝ))) / 2 := by ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le
      (f k (x ^ 2) - q6 0 cs (2 * x ^ 2 - 1) / (q5 : ℝ))
      (f k ((1 - x) ^ 2) - q6 0 cs (2 * (1 - x) ^ 2 - 1) / (q5 : ℝ))]
  have hdiv : |q6 0 p.1 u / (q5 : ℝ) -
      ((q6 0 cs (2 * x ^ 2 - 1) + q6 0 cs (2 * (1 - x) ^ 2 - 1)) / 2) / (q5 : ℝ)| ≤
      (p.2 : ℝ) / (q5 : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right happ.1 (le_of_lt hS)
  have htrunc : |q6 0 (p.1.take (mOut + 1)) u / (q5 : ℝ) -
      q6 0 p.1 u / (q5 : ℝ)| ≤ (y6 (p.1.drop (mOut + 1)) : ℝ) / (q5 : ℝ) := by
    rw [hsplit, show q6 0 (p.1.take (mOut + 1)) u / (q5 : ℝ) -
      (q6 0 (p.1.take (mOut + 1)) u + q6 (mOut + 1) (p.1.drop (mOut + 1)) u) / (q5 : ℝ) =
      -(q6 (mOut + 1) (p.1.drop (mOut + 1)) u / (q5 : ℝ)) by ring,
      abs_neg, abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right htail (le_of_lt hS)
  have htri : |f (k + 1) x - q6 0 (p.1.take (mOut + 1)) u / (q5 : ℝ)| ≤
      |f (k + 1) x - ((q6 0 cs (2 * x ^ 2 - 1) + q6 0 cs (2 * (1 - x) ^ 2 - 1)) / 2) / (q5 : ℝ)| +
      |q6 0 p.1 u / (q5 : ℝ) - ((q6 0 cs (2 * x ^ 2 - 1) + q6 0 cs (2 * (1 - x) ^ 2 - 1)) / 2) / (q5 : ℝ)| +
      |q6 0 (p.1.take (mOut + 1)) u / (q5 : ℝ) - q6 0 p.1 u / (q5 : ℝ)| := by
    have heq : f (k + 1) x - q6 0 (p.1.take (mOut + 1)) u / (q5 : ℝ) =
      (f (k + 1) x - ((q6 0 cs (2 * x ^ 2 - 1) + q6 0 cs (2 * (1 - x) ^ 2 - 1)) / 2) / (q5 : ℝ)) -
      (q6 0 p.1 u / (q5 : ℝ) - ((q6 0 cs (2 * x ^ 2 - 1) + q6 0 cs (2 * (1 - x) ^ 2 - 1)) / 2) / (q5 : ℝ)) -
      (q6 0 (p.1.take (mOut + 1)) u / (q5 : ℝ) - q6 0 p.1 u / (q5 : ℝ)) := by ring
    rw [heq]
    have := abs_sub
      ((f (k + 1) x - ((q6 0 cs (2 * x ^ 2 - 1) + q6 0 cs (2 * (1 - x) ^ 2 - 1)) / 2) / (q5 : ℝ)) -
       (q6 0 p.1 u / (q5 : ℝ) - ((q6 0 cs (2 * x ^ 2 - 1) + q6 0 cs (2 * (1 - x) ^ 2 - 1)) / 2) / (q5 : ℝ)))
      (q6 0 (p.1.take (mOut + 1)) u / (q5 : ℝ) - q6 0 p.1 u / (q5 : ℝ))
    have := abs_sub
      (f (k + 1) x - ((q6 0 cs (2 * x ^ 2 - 1) + q6 0 cs (2 * (1 - x) ^ 2 - 1)) / 2) / (q5 : ℝ))
      (q6 0 p.1 u / (q5 : ℝ) - ((q6 0 cs (2 * x ^ 2 - 1) + q6 0 cs (2 * (1 - x) ^ 2 - 1)) / 2) / (q5 : ℝ))
    linarith
  have hsum : ((eps + y6 (p.1.drop (mOut + 1)) + p.2 : ℕ) : ℝ) / (q5 : ℝ) =
      (eps : ℝ) / (q5 : ℝ) + (y6 (p.1.drop (mOut + 1)) : ℝ) / (q5 : ℝ) +
      (p.2 : ℝ) / (q5 : ℝ) := by push_cast; ring
  linarith

lemma uu : uj = (v7, 216933545) := by
  decide +kernel

lemma y4 (maxM : ℕ) (wEven : List (List Int)) (hw : wEven = q9 maxM) :
    ∀ (sched : List ℕ) (k : ℕ) (cs : List Int) (eps : ℕ),
      cs.length ≤ maxM + 1 →
      (∀ m ∈ sched.dropLast, m ≤ maxM) →
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        |f k x - q6 0 cs (2 * x - 1) / (q5 : ℝ)| ≤ (eps : ℝ) / (q5 : ℝ)) →
      let res := sched.foldl (fun st mOut => stepT wEven mOut st) (cs, eps)
      ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        |f (k + sched.length) x - q6 0 res.1 (2 * x - 1) / (q5 : ℝ)| ≤
          (res.2 : ℝ) / (q5 : ℝ)
  | [], k, cs, eps, _, _, happrox => by simpa using happrox
  | m :: ms, k, cs, eps, hlen, hsched, happrox => by
    simp only [List.foldl_cons, List.length_cons]
    have hstep := uq maxM k m cs eps hlen happrox
    rw [← hw] at hstep
    set st' := stepT wEven m (cs, eps)
    cases ms with
    | nil =>
      exact hstep.2
    | cons m' ms' =>
      have hm : m ≤ maxM := hsched m (by simp)
      have hms : ∀ a ∈ (m' :: ms').dropLast, a ≤ maxM := by
        intro a ha
        exact hsched a (by simp [List.dropLast_cons_of_ne_nil, ha])
      have hst1 : st'.1.length ≤ m + 1 := hstep.1
      have ih := y4 maxM wEven hw (m' :: ms') (k + 1) st'.1 st'.2
        (by omega) hms hstep.2
      intro x hx0 hx1
      have h := ih x hx0 hx1
      rw [show k + ((m' :: ms').length + 1) = k + 1 + (m' :: ms').length by omega]
      exact h

lemma vh (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |f 11 x - q6 0 v7 (2 * x - 1) / (q5 : ℝ)| ≤
      (216933545 : ℝ) / (q5 : ℝ) := by
  have h0 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      |f 0 y - q6 0 [144115188075855872, -144115188075855872] (2 * y - 1) / (q5 : ℝ)| ≤
        ((0 : ℕ) : ℝ) / (q5 : ℝ) := by
    intro y _ _
    simp only [f, q6, chebT, q5]
    norm_num
    ring
  have hgen : ∀ (wEven : List (List Int)), wEven = q9 95 →
      ∀ (res : List Int × Nat), z7 wEven = res →
      |f 11 x - q6 0 res.1 (2 * x - 1) / (q5 : ℝ)| ≤
        (res.2 : ℝ) / (q5 : ℝ) := by
    intro wEven hw res hres
    rw [← hres]
    exact y4 95 wEven hw
      [3, 5, 9, 13, 19, 26, 36, 50, 69, 95, 118] 0
      [144115188075855872, -144115188075855872] 0
      (by decide) (by decide) h0 x hx0 hx1
  exact hgen (q9 95) rfl (v7, 216933545) uu

/-! ### Section 4: Pure-Nat Clenshaw evaluation and pruned tree bounds (Part 2) -/

def vk : List Int → List Nat
  | [] => []
  | c0 :: rest => (rest.map (fun c => (c + 4 * (biasB : Int)).toNat)).reverse ++
      [(c0 + 3 * (biasB : Int)).toNat]

def u8 : List Nat := vk v7

def s5 : Nat := 216933665

def r8 (u twoU twoBuS : Nat) : List Nat → Nat → Nat → Bool → Nat × Bool
  | [], y1, _, ok => (y1, ok)
  | [c0], y1, y2, ok =>
    let lhs := c0 + (u * y1) / q5
    let rhs := y1 + (biasB * u) / q5 + y2
    (lhs - rhs, ok && decide (rhs ≤ lhs))
  | c :: rest, y1, y2, ok =>
    let lhs := c + (twoU * y1) / q5
    let rhs := y1 + y1 + twoBuS + y2
    r8 u twoU twoBuS rest (lhs - rhs) y1 (ok && decide (rhs ≤ lhs))

def r5 (cNat : List Nat) (xi : Nat) : Nat × Bool :=
  let d := if 2 * xi ≥ q5 then 2 * xi - q5 else q5 - 2 * xi
  let u := (2 * d * d) / q5
  let twoU := 2 * u
  let twoBuS := (2 * biasB * u) / q5
  r8 u twoU twoBuS cNat biasB biasB true

def y5 (cNat : List Nat) : Nat → Nat → Nat → Nat × Bool
  | 0, xi, xerr =>
    let m := if xi ≤ q5 - xi then xi else q5 - xi
    if m < t9 then
      (biasB, true)
    else
      let (v, ok) := r5 cNat xi
      let tote := xerr + s5
      (v - tote, ok && decide (tote ≤ v))
  | d' + 1, xi, xerr =>
    let m := if xi ≤ q5 - xi then xi else q5 - xi
    if m < t9 then
      (biasB * (2 ^ (d' + 1)), true)
    else
      let x1 := (xi * xi) / q5
      let x2 := ((q5 - xi) * (q5 - xi)) / q5
      let en := 2 * xerr + 1
      let (lo1, ok1) := y5 cNat d' x1 en
      let (lo2, ok2) := y5 cNat d' x2 en
      (lo1 + lo2, ok1 && ok2)

def y8 (cNat : List Nat) : Nat → Nat → Nat → Nat × Bool
  | 0, xi, xerr =>
    let m := if xi ≤ q5 - xi then xi else q5 - xi
    if m < t9 then
      (biasB + m + xerr, true)
    else
      let (v, ok) := r5 cNat xi
      let tote := xerr + s5
      (v + tote, ok)
  | d' + 1, xi, xerr =>
    let m := if xi ≤ q5 - xi then xi else q5 - xi
    if m < t9 then
      ((biasB + m + xerr) * (2 ^ (d' + 1)), true)
    else
      let x1 := (xi * xi) / q5
      let x2 := ((q5 - xi) * (q5 - xi)) / q5
      let en := 2 * xerr + 1
      let (hi1, ok1) := y8 cNat d' x1 en
      let (hi2, ok2) := y8 cNat d' x2 en
      (hi1 + hi2, ok1 && ok2)

lemma s7 (a : ℕ) :
    (a : ℝ) / (q5 : ℝ) - 1 ≤ ((a / q5 : ℕ) : ℝ) ∧
    ((a / q5 : ℕ) : ℝ) ≤ (a : ℝ) / (q5 : ℝ) := by
  have hS : (0 : ℝ) < (q5 : ℝ) := by norm_num [q5]
  have h1 : (a / q5) * q5 ≤ a := Nat.div_mul_le_self a q5
  have h2 : a < (a / q5 + 1) * q5 := by
    have := Nat.div_add_mod a q5
    have hlt := Nat.mod_lt a (by decide : 0 < q5)
    nlinarith
  have h1r : ((a / q5 : ℕ) : ℝ) * (q5 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
  have h2r : (a : ℝ) < (((a / q5 : ℕ) : ℝ) + 1) * (q5 : ℝ) := by exact_mod_cast h2
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hS]; linarith
  · rw [le_div_iff₀ hS]; exact h1r

noncomputable def r6 : List Int → ℝ → ℝ
  | [], _ => 0
  | c :: cs, r => (c : ℝ) * chebT cs.length r + r6 cs r

noncomputable def q8 (k : ℕ) : List Int → ℝ → ℝ
  | [], _ => 0
  | c :: cs, r => (c : ℝ) * chebT k r + q8 (k + 1) cs r

lemma s8 : ∀ (j : ℕ) (cs : List Int) (u : ℝ),
    |u| ≤ 1 → q6 j cs u = q8 j cs (2 * u ^ 2 - 1)
  | _, [], _, _ => by simp [q6, q8]
  | j, c :: cs, u, hu => by
    simp only [q6, q8, qy j hu]
    rw [s8 (j + 1) cs u hu]

lemma w9 : ∀ (k : ℕ) (xs ys : List Int) (r : ℝ),
    q8 k (xs ++ ys) r = q8 k xs r + q8 (k + xs.length) ys r
  | _, [], ys, _ => by simp [q8]
  | k, x :: xs, ys, r => by
    simp only [List.cons_append, q8, List.length_cons]
    rw [w9 (k + 1) xs ys r, show k + 1 + xs.length = k + (xs.length + 1) by omega]
    ring

lemma z6 (cs : List Int) (r : ℝ) :
    r6 cs.reverse r = q8 0 cs r := by
  induction cs using List.reverseRecOn with
  | nil => simp [r6, q8]
  | append_singleton xs x ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, r6,
      List.length_reverse, ih, w9, q8, q8]
    simp only [zero_add, add_zero]
    ring

def r3 : List Nat → List Int → Prop
  | [], [] => True
  | [n0], [c0] => (n0 : ℝ) = (c0 : ℝ) + 3 * (biasB : ℝ)
  | n :: ns, c :: cs => ns ≠ [] ∧ (n : ℝ) = (c : ℝ) + 4 * (biasB : ℝ) ∧ r3 ns cs
  | _, _ => False

lemma v9 : ∀ (xs : List Int),
    (∀ c ∈ xs, -4 * (biasB : Int) ≤ c) →
    ∀ (c0 : Int), -3 * (biasB : Int) ≤ c0 →
    r3 ((xs.map (fun c => (c + 4 * (biasB : Int)).toNat)) ++ [(c0 + 3 * (biasB : Int)).toNat])
      (xs ++ [c0])
  | [], _, c0, hc0 => by
    simp only [List.map_nil, List.nil_append, r3]
    have hnn : 0 ≤ c0 + 3 * (biasB : Int) := by omega
    have hcast : (((c0 + 3 * (biasB : Int)).toNat : Int) : ℝ) = ((c0 + 3 * (biasB : Int) : Int) : ℝ) := by
      rw [Int.toNat_of_nonneg hnn]
    rw [← Int.cast_natCast, hcast]; push_cast; ring
  | c :: cs, hcs, c0, hc0 => by
    simp only [List.map_cons, List.cons_append]
    have hc : 0 ≤ c + 4 * (biasB : Int) := by
      have := hcs c List.mem_cons_self
      omega
    have hrest := v9 cs (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) c0 hc0
    cases cs with
    | nil =>
      simp only [List.map_nil, List.nil_append, r3] at hrest ⊢
      refine ⟨List.cons_ne_nil _ _, ?_, hrest⟩
      have hcast : (((c + 4 * (biasB : Int)).toNat : Int) : ℝ) = ((c + 4 * (biasB : Int) : Int) : ℝ) := by
        rw [Int.toNat_of_nonneg hc]
      rw [← Int.cast_natCast, hcast]; push_cast; ring
    | cons c' cs' =>
      simp only [List.map_cons, List.cons_append, r3] at hrest ⊢
      refine ⟨List.cons_ne_nil _ _, ?_, hrest⟩
      have hcast : (((c + 4 * (biasB : Int)).toNat : Int) : ℝ) = ((c + 4 * (biasB : Int) : Int) : ℝ) := by
        rw [Int.toNat_of_nonneg hc]
      rw [← Int.cast_natCast, hcast]; push_cast; ring

lemma qg (c0 : Int) (rest : List Int)
    (h0 : -3 * (biasB : Int) ≤ c0) (hr : ∀ c ∈ rest, -4 * (biasB : Int) ≤ c) :
    r3 (vk (c0 :: rest)) (c0 :: rest).reverse := by
  simp only [vk, List.reverse_cons, ← List.map_reverse]
  exact v9 rest.reverse
    (fun c hc => hr c (List.mem_reverse.mp hc)) c0 h0

lemma x5 (u : ℕ) (hu : u ≤ 2 * q5) :
    ∀ (ns : List Nat) (cs : List Int) (y1 y2 : ℕ) (okIn : Bool),
      r3 ns cs →
      ns ≠ [] →
      let r : ℝ := (u : ℝ) / (q5 : ℝ) - 1
      let (res, okOut) := r8 u (2 * u) ((2 * biasB * u) / q5) ns y1 y2 okIn
      okOut = true →
      okIn = true ∧
      |((res : ℝ) - (biasB : ℝ)) -
        (r6 cs r + ((y1 : ℝ) - (biasB : ℝ)) * chebT ns.length r -
          ((y2 : ℝ) - (biasB : ℝ)) * chebT (ns.length - 1) r)| ≤ (ns.length : ℝ)
  | [], _, _, _, _, _, hne => absurd rfl hne
  | [n0], [], _, _, _, hsh, _ => by simp [r3] at hsh
  | [n0], _ :: _ :: _, _, _, _, hsh, _ => by simp [r3] at hsh
  | [n0], [c0], y1, y2, okIn, hsh, _ => by
    simp only [r8, Bool.and_eq_true, decide_eq_true_eq]
    intro ⟨hok, hle⟩
    refine ⟨hok, ?_⟩
    simp only [r3] at hsh
    simp only [List.length_singleton, Nat.sub_self, r6, List.length_nil, chebT,
      mul_one, add_zero, Nat.cast_one]
    have hsub : (((n0 + u * y1 / q5 - (y1 + biasB * u / q5 + y2) : ℕ) : ℝ)) =
        (n0 : ℝ) + ((u * y1 / q5 : ℕ) : ℝ) -
        ((y1 : ℝ) + ((biasB * u / q5 : ℕ) : ℝ) + (y2 : ℝ)) := by
      rw [Nat.cast_sub hle]; push_cast; ring
    rw [hsub, hsh]
    have hd1 := s7 (u * y1)
    have hd2 := s7 (biasB * u)
    push_cast at hd1 hd2
    have hdiff : ((c0 : ℝ) + 3 * (biasB : ℝ) + ((u * y1 / q5 : ℕ) : ℝ) -
        ((y1 : ℝ) + ((biasB * u / q5 : ℕ) : ℝ) + (y2 : ℝ)) - (biasB : ℝ)) -
        ((c0 : ℝ) + ((y1 : ℝ) - (biasB : ℝ)) * ((u : ℝ) / (q5 : ℝ) - 1) -
          ((y2 : ℝ) - (biasB : ℝ))) =
        (((u * y1 / q5 : ℕ) : ℝ) - (u : ℝ) * (y1 : ℝ) / (q5 : ℝ)) -
        (((biasB * u / q5 : ℕ) : ℝ) - (biasB : ℝ) * (u : ℝ) / (q5 : ℝ)) := by ring
    rw [hdiff]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  | n :: n' :: ns, [], _, _, _, hsh, _ => by simp [r3] at hsh
  | n :: n' :: ns, [c], _, _, _, hsh, _ => by simp [r3] at hsh
  | n :: n' :: ns, c :: c' :: cs, y1, y2, okIn, hsh, _ => by
    simp only [r8]
    set lhs := n + 2 * u * y1 / q5
    set rhs := y1 + y1 + 2 * biasB * u / q5 + y2
    have ih := x5 u hu (n' :: ns) (c' :: cs) (lhs - rhs) y1
      (okIn && decide (rhs ≤ lhs)) hsh.2.2 (List.cons_ne_nil _ _)
    intro hokOut
    obtain ⟨hokMid, hbound⟩ := ih hokOut
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hokMid
    refine ⟨hokMid.1, ?_⟩
    set r : ℝ := (u : ℝ) / (q5 : ℝ) - 1
    have hr : |r| ≤ 1 := by
      have hS : (0 : ℝ) < (q5 : ℝ) := by norm_num [q5]
      have hu' : (u : ℝ) ≤ 2 * (q5 : ℝ) := by exact_mod_cast hu
      have h0 : 0 ≤ (u : ℝ) / (q5 : ℝ) := by positivity
      have h2 : (u : ℝ) / (q5 : ℝ) ≤ 2 := by rw [div_le_iff₀ hS]; exact hu'
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsub : ((lhs - rhs : ℕ) : ℝ) = (lhs : ℝ) - (rhs : ℝ) := Nat.cast_sub hokMid.2
    have hd1 := s7 (2 * u * y1)
    have hd2 := s7 (2 * biasB * u)
    push_cast at hd1 hd2
    set δ : ℝ := (((lhs - rhs : ℕ) : ℝ) - (biasB : ℝ)) -
      ((c : ℝ) + 2 * r * ((y1 : ℝ) - (biasB : ℝ)) - ((y2 : ℝ) - (biasB : ℝ)))
    have hδ_eq : δ =
        (((2 * u * y1 / q5 : ℕ) : ℝ) - 2 * (u : ℝ) * (y1 : ℝ) / (q5 : ℝ)) -
        (((2 * biasB * u / q5 : ℕ) : ℝ) - 2 * (biasB : ℝ) * (u : ℝ) / (q5 : ℝ)) := by
      simp only [δ, r, hsub, lhs, rhs]
      push_cast
      rw [hsh.2.1]; ring
    have hδ : |δ| ≤ 1 := by rw [hδ_eq]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hlen_eq : (c' :: cs).length = (n' :: ns).length := by
      clear ih hbound hokOut hokMid
      have aux : ∀ a b, r3 a b → a.length = b.length := by
        intro a
        induction a with
        | nil => intro b h; cases b <;> simp_all [r3]
        | cons x xs ihx =>
          intro b h
          cases xs with
          | nil =>
            cases b with
            | nil => simp [r3] at h
            | cons y ys => cases ys with | nil => rfl | cons _ _ => simp [r3] at h
          | cons x2 xs2 =>
            cases b with
            | nil => simp [r3] at h
            | cons y ys =>
              cases ys with
              | nil => simp [r3] at h
              | cons y2 ys2 => simp [ihx (y2 :: ys2) h.2.2]
      exact (aux (n' :: ns) (c' :: cs) hsh.2.2).symm
    set m := (n' :: ns).length
    have hm_pos : 1 ≤ m := by simp [m]
    have hcheb_rec : chebT (m + 1) r = 2 * r * chebT m r - chebT (m - 1) r := by
      obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [hk, show k + 1 + 1 = k + 2 by omega, Nat.add_sub_cancel, chebT]
    have hcheb_le := t5 m hr
    have hsplit : r6 (c' :: cs) r + (((lhs - rhs : ℕ) : ℝ) - (biasB : ℝ)) * chebT m r -
        ((y1 : ℝ) - (biasB : ℝ)) * chebT (m - 1) r =
        (r6 (c :: c' :: cs) r + ((y1 : ℝ) - (biasB : ℝ)) * chebT (m + 1) r -
          ((y2 : ℝ) - (biasB : ℝ)) * chebT m r) + δ * chebT m r := by
      simp only [r6, hlen_eq, hcheb_rec]
      have : ((lhs - rhs : ℕ) : ℝ) - (biasB : ℝ) =
          (c : ℝ) + 2 * r * ((y1 : ℝ) - (biasB : ℝ)) - ((y2 : ℝ) - (biasB : ℝ)) + δ := by
        simp only [δ]; ring
      rw [this]; ring
    simp only [List.length_cons, Nat.add_sub_cancel] at hbound ⊢
    change |((r8 u (2 * u) (2 * biasB * u / q5) (n' :: ns) (lhs - rhs) y1
      (okIn && decide (rhs ≤ lhs))).1 : ℝ) - (biasB : ℝ) -
      (r6 (c :: c' :: cs) r + ((y1 : ℝ) - (biasB : ℝ)) * chebT (m + 1) r -
        ((y2 : ℝ) - (biasB : ℝ)) * chebT m r)| ≤ ((m + 1 : ℕ) : ℝ)
    have hrew : ((r8 u (2 * u) (2 * biasB * u / q5) (n' :: ns) (lhs - rhs) y1
        (okIn && decide (rhs ≤ lhs))).1 : ℝ) - (biasB : ℝ) -
        (r6 (c :: c' :: cs) r + ((y1 : ℝ) - (biasB : ℝ)) * chebT (m + 1) r -
          ((y2 : ℝ) - (biasB : ℝ)) * chebT m r) =
        (((r8 u (2 * u) (2 * biasB * u / q5) (n' :: ns) (lhs - rhs) y1
          (okIn && decide (rhs ≤ lhs))).1 : ℝ) - (biasB : ℝ) -
          (r6 (c' :: cs) r + (((lhs - rhs : ℕ) : ℝ) - (biasB : ℝ)) * chebT m r -
            ((y1 : ℝ) - (biasB : ℝ)) * chebT (m - 1) r)) + δ * chebT m r := by
      rw [hsplit]; ring
    rw [hrew]
    have hδc : |δ * chebT m r| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ hδ (abs_nonneg _) hcheb_le
    push_cast
    linarith [abs_add_le
      (((r8 u (2 * u) (2 * biasB * u / q5) (n' :: ns) (lhs - rhs) y1
          (okIn && decide (rhs ≤ lhs))).1 : ℝ) - (biasB : ℝ) -
        (r6 (c' :: cs) r + (((lhs - rhs : ℕ) : ℝ) - (biasB : ℝ)) * chebT m r -
          ((y1 : ℝ) - (biasB : ℝ)) * chebT (m - 1) r))
      (δ * chebT m r)]

def w5 (k : ℕ) : List Int → ℕ
  | [] => 0
  | c :: cs => c.natAbs * k * k + w5 (k + 1) cs

lemma u9 : ∀ (k : ℕ) (cs : List Int) {a b : ℝ},
    |a| ≤ 1 → |b| ≤ 1 →
    |q8 k cs a - q8 k cs b| ≤ (w5 k cs : ℝ) * |a - b|
  | _, [], _, _, _, _ => by simp [q8, w5]
  | k, c :: cs, a, b, ha, hb => by
    simp only [q8, w5, Nat.cast_add, Nat.cast_mul]
    have ih := u9 (k + 1) cs ha hb
    have hlip := qv k ha hb
    have h1 : |(c : ℝ) * chebT k a - (c : ℝ) * chebT k b| ≤
        (c.natAbs : ℝ) * (k : ℝ) * (k : ℝ) * |a - b| := by
      rw [← mul_sub, abs_mul,
        show |(c : ℝ)| = (c.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
      have : (c.natAbs : ℝ) * |chebT k a - chebT k b| ≤ (c.natAbs : ℝ) * ((k : ℝ) ^ 2 * |a - b|) :=
        mul_le_mul_of_nonneg_left hlip (Nat.cast_nonneg _)
      linarith
    have hrew : ((c : ℝ) * chebT k a + q8 (k + 1) cs a) -
        ((c : ℝ) * chebT k b + q8 (k + 1) cs b) =
        ((c : ℝ) * chebT k a - (c : ℝ) * chebT k b) +
        (q8 (k + 1) cs a - q8 (k + 1) cs b) := by ring
    rw [hrew]
    linarith [abs_add_le
      ((c : ℝ) * chebT k a - (c : ℝ) * chebT k b)
      (q8 (k + 1) cs a - q8 (k + 1) cs b)]

lemma qo : r3 u8 v7.reverse := by
  unfold u8
  have hcheck : v7.all (fun c => decide (-3 * (biasB : Int) ≤ c)) = true := by decide +kernel
  cases hc : v7 with
  | nil => simp [v7] at hc
  | cons c0 rest =>
    rw [hc] at hcheck
    simp only [List.all_cons, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    exact qg c0 rest hcheck.1 (fun c hmem => by have := hcheck.2 c hmem; omega)

lemma qu : w5 0 v7 ≤ q5 := by decide +kernel

lemma y9 (cNat : List Nat) (cInt : List Int)
    (hsh : r3 cNat cInt.reverse) (hne : cNat ≠ []) (hlen : cNat.length = 119)
    (hsq : w5 0 cInt ≤ q5)
    (hf11 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      |f 11 x - q6 0 cInt (2 * x - 1) / (q5 : ℝ)| ≤
        (216933545 : ℝ) / (q5 : ℝ))
    (xi : ℕ) (hxi : xi ≤ q5) :
    (r5 cNat xi).2 = true →
    |f 11 ((xi : ℝ) / (q5 : ℝ)) - (((r5 cNat xi).1 : ℝ) - (biasB : ℝ)) / (q5 : ℝ)| ≤
      (s5 : ℝ) / (q5 : ℝ) := by
  simp only [r5]
  intro hok
  have hS : (0 : ℝ) < (q5 : ℝ) := by norm_num [q5]
  set d := if 2 * xi ≥ q5 then 2 * xi - q5 else q5 - 2 * xi
  have hd_le : d ≤ q5 := by
    simp only [d]; split_ifs <;> omega
  set u := 2 * d * d / q5
  have hu_le : u ≤ 2 * q5 := by
    have : 2 * d * d ≤ (2 * q5) * q5 := by nlinarith
    exact Nat.div_le_of_le_mul this
  have hgo := x5 u hu_le cNat cInt.reverse biasB biasB true
    hsh hne hok
  set v := (r8 u (2 * u) (2 * biasB * u / q5) cNat biasB biasB true).1
  have hclen : |((v : ℝ) - (biasB : ℝ)) - q8 0 cInt ((u : ℝ) / (q5 : ℝ) - 1)| ≤ 119 := by
    have h := hgo.2
    rw [hlen, sub_self, zero_mul, zero_mul, add_zero, sub_zero, z6] at h
    exact_mod_cast h
  set x : ℝ := (xi : ℝ) / (q5 : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [div_le_one hS]; exact_mod_cast hxi
  have hf11x := hf11 x hx0 hx1
  have hu_true : |2 * x - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [s8 0 cInt (2 * x - 1) hu_true] at hf11x
  set rTrue : ℝ := 2 * (2 * x - 1) ^ 2 - 1
  set rApp : ℝ := (u : ℝ) / (q5 : ℝ) - 1
  have hrTrue_abs : |rTrue| ≤ 1 := by
    have hsq1 : (2 * x - 1) ^ 2 ≤ 1 := by nlinarith
    have hsq0 : 0 ≤ (2 * x - 1) ^ 2 := sq_nonneg _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hrApp_abs : |rApp| ≤ 1 := by
    have hu' : (u : ℝ) ≤ 2 * (q5 : ℝ) := by exact_mod_cast hu_le
    have h0 : 0 ≤ (u : ℝ) / (q5 : ℝ) := by positivity
    have h2 : (u : ℝ) / (q5 : ℝ) ≤ 2 := by rw [div_le_iff₀ hS]; exact hu'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hd_eq : (d : ℝ) ^ 2 = (2 * (xi : ℝ) - (q5 : ℝ)) ^ 2 := by
    simp only [d]
    split_ifs with h
    · rw [Nat.cast_sub h]; push_cast; ring
    · rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hr_diff : |rTrue - rApp| ≤ 1 / (q5 : ℝ) := by
    have hdiv := s7 (2 * d * d)
    have h2dd : ((2 * d * d : ℕ) : ℝ) / (q5 : ℝ) / (q5 : ℝ) = 2 * (2 * x - 1) ^ 2 := by
      have : ((2 * d * d : ℕ) : ℝ) = 2 * (d : ℝ) ^ 2 := by push_cast; ring
      rw [this, hd_eq]; simp only [x]; field_simp [ne_of_gt hS]
    have h1 : (2 * (2 * x - 1) ^ 2) - 1 / (q5 : ℝ) ≤ (u : ℝ) / (q5 : ℝ) := by
      have := div_le_div_of_nonneg_right hdiv.1 (le_of_lt hS)
      rw [sub_div, h2dd] at this
      exact this
    have h2 : (u : ℝ) / (q5 : ℝ) ≤ 2 * (2 * x - 1) ^ 2 := by
      have := div_le_div_of_nonneg_right hdiv.2 (le_of_lt hS)
      rw [h2dd] at this
      exact this
    simp only [rTrue, rApp]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlip := u9 0 cInt hrTrue_abs hrApp_abs
  have hsq_le : (w5 0 cInt : ℝ) ≤ (q5 : ℝ) := by exact_mod_cast hsq
  have hlip2 : |q8 0 cInt rTrue - q8 0 cInt rApp| ≤ 1 := by
    have h1 : (w5 0 cInt : ℝ) * |rTrue - rApp| ≤ (q5 : ℝ) * (1 / (q5 : ℝ)) :=
      mul_le_mul hsq_le hr_diff (abs_nonneg _) (le_of_lt hS)
    rw [mul_one_div_cancel (ne_of_gt hS)] at h1
    exact le_trans hlip h1
  have hlip3 : |q8 0 cInt rTrue / (q5 : ℝ) -
      q8 0 cInt rApp / (q5 : ℝ)| ≤ 1 / (q5 : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right hlip2 (le_of_lt hS)
  have hclen2 : |q8 0 cInt rApp / (q5 : ℝ) - ((v : ℝ) - (biasB : ℝ)) / (q5 : ℝ)| ≤
      119 / (q5 : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hS, abs_sub_comm]
    exact div_le_div_of_nonneg_right hclen (le_of_lt hS)
  have htri : |f 11 x - ((v : ℝ) - (biasB : ℝ)) / (q5 : ℝ)| ≤
      |f 11 x - q8 0 cInt rTrue / (q5 : ℝ)| +
      |q8 0 cInt rTrue / (q5 : ℝ) - q8 0 cInt rApp / (q5 : ℝ)| +
      |q8 0 cInt rApp / (q5 : ℝ) - ((v : ℝ) - (biasB : ℝ)) / (q5 : ℝ)| := by
    have heq : f 11 x - ((v : ℝ) - (biasB : ℝ)) / (q5 : ℝ) =
      (f 11 x - q8 0 cInt rTrue / (q5 : ℝ)) +
      ((q8 0 cInt rTrue / (q5 : ℝ) - q8 0 cInt rApp / (q5 : ℝ)) +
       (q8 0 cInt rApp / (q5 : ℝ) - ((v : ℝ) - (biasB : ℝ)) / (q5 : ℝ))) := by ring
    rw [heq]
    have := abs_add_le (f 11 x - q8 0 cInt rTrue / (q5 : ℝ))
      ((q8 0 cInt rTrue / (q5 : ℝ) - q8 0 cInt rApp / (q5 : ℝ)) +
       (q8 0 cInt rApp / (q5 : ℝ) - ((v : ℝ) - (biasB : ℝ)) / (q5 : ℝ)))
    have := abs_add_le
      (q8 0 cInt rTrue / (q5 : ℝ) - q8 0 cInt rApp / (q5 : ℝ))
      (q8 0 cInt rApp / (q5 : ℝ) - ((v : ℝ) - (biasB : ℝ)) / (q5 : ℝ))
    linarith
  have heps : (s5 : ℝ) / (q5 : ℝ) =
      (216933545 : ℝ) / (q5 : ℝ) + 1 / (q5 : ℝ) + 119 / (q5 : ℝ) := by
    norm_num [s5]; ring
  linarith

lemma sw : u8 ≠ [] := by decide +kernel
lemma tj : u8.length = 119 := by decide +kernel

lemma w6 (xi : ℕ) (hxi : xi ≤ q5) :
    (r5 u8 xi).2 = true →
    |f 11 ((xi : ℝ) / (q5 : ℝ)) - (((r5 u8 xi).1 : ℝ) - (biasB : ℝ)) / (q5 : ℝ)| ≤
      (s5 : ℝ) / (q5 : ℝ) :=
  y9 u8 v7 qo sw tj
    qu vh xi hxi

lemma x7 {x : ℝ} {xi xerr : ℕ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hxi : xi ≤ q5)
    (herr : |x - (xi : ℝ) / (q5 : ℝ)| ≤ (xerr : ℝ) / (q5 : ℝ)) :
    (xi * xi) / q5 ≤ q5 ∧
    |x ^ 2 - (((xi * xi / q5 : ℕ) : ℝ) / (q5 : ℝ))| ≤
      ((2 * xerr + 1 : ℕ) : ℝ) / (q5 : ℝ) := by
  have hS : (0 : ℝ) < (q5 : ℝ) := by norm_num [q5]
  refine ⟨Nat.div_le_of_le_mul (Nat.mul_le_mul hxi hxi), ?_⟩
  have h1 : |x ^ 2 - ((xi : ℝ) / (q5 : ℝ)) ^ 2| ≤ 2 * |x - (xi : ℝ) / (q5 : ℝ)| := by
    have hx_le : (xi : ℝ) / (q5 : ℝ) ≤ 1 := by rw [div_le_one hS]; exact_mod_cast hxi
    have hx_ge : 0 ≤ (xi : ℝ) / (q5 : ℝ) := by positivity
    rw [show x ^ 2 - ((xi : ℝ) / (q5 : ℝ)) ^ 2 =
      (x - (xi : ℝ) / (q5 : ℝ)) * (x + (xi : ℝ) / (q5 : ℝ)) by ring,
      abs_mul, abs_of_nonneg (show 0 ≤ x + (xi : ℝ) / (q5 : ℝ) by linarith)]
    nlinarith [abs_nonneg (x - (xi : ℝ) / (q5 : ℝ))]
  have hdiv := s7 (xi * xi)
  have h2 : |((xi : ℝ) / (q5 : ℝ)) ^ 2 - ((xi * xi / q5 : ℕ) : ℝ) / (q5 : ℝ)| ≤
      1 / (q5 : ℝ) := by
    have hsq : ((xi * xi : ℕ) : ℝ) / (q5 : ℝ) / (q5 : ℝ) = ((xi : ℝ) / (q5 : ℝ)) ^ 2 := by
      push_cast; ring
    have ha := div_le_div_of_nonneg_right hdiv.1 (le_of_lt hS)
    have hb := div_le_div_of_nonneg_right hdiv.2 (le_of_lt hS)
    rw [sub_div, hsq] at ha; rw [hsq] at hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htri := abs_add_le
    (x ^ 2 - ((xi : ℝ) / (q5 : ℝ)) ^ 2)
    (((xi : ℝ) / (q5 : ℝ)) ^ 2 - ((xi * xi / q5 : ℕ) : ℝ) / (q5 : ℝ))
  have heq : x ^ 2 - ((xi * xi / q5 : ℕ) : ℝ) / (q5 : ℝ) =
    (x ^ 2 - ((xi : ℝ) / (q5 : ℝ)) ^ 2) +
    (((xi : ℝ) / (q5 : ℝ)) ^ 2 - ((xi * xi / q5 : ℕ) : ℝ) / (q5 : ℝ)) := by ring
  rw [heq]; push_cast
  linarith [show ((2 : ℝ) * (xerr : ℝ) + 1) / (q5 : ℝ) =
    2 * ((xerr : ℝ) / (q5 : ℝ)) + 1 / (q5 : ℝ) by ring]

lemma tw (k0 : ℕ) (cNat : List Nat)
    (hclen : ∀ xi : ℕ, xi ≤ q5 → (r5 cNat xi).2 = true →
      |f k0 ((xi : ℝ) / (q5 : ℝ)) - (((r5 cNat xi).1 : ℝ) - (biasB : ℝ)) / (q5 : ℝ)| ≤
        (s5 : ℝ) / (q5 : ℝ)) :
    ∀ (d : ℕ) (x : ℝ) (xi xerr : ℕ),
    0 ≤ x → x ≤ 1 → xi ≤ q5 →
    |x - (xi : ℝ) / (q5 : ℝ)| ≤ (xerr : ℝ) / (q5 : ℝ) →
    (y5 cNat d xi xerr).2 = true →
    ((y5 cNat d xi xerr).1 : ℝ) ≤ (f (k0 + d) x * (q5 : ℝ) + (biasB : ℝ)) * (2 : ℝ) ^ d := by
  intro d
  induction d with
  | zero =>
    intro x xi xerr hx0 hx1 hxi herr
    simp only [y5, Nat.add_zero, pow_zero, mul_one]
    have hS : (0 : ℝ) < (q5 : ℝ) := by norm_num [q5]
    by_cases hm : (if xi ≤ q5 - xi then xi else q5 - xi) < t9
    · simp only [hm, ↓reduceIte]
      intro _
      have hf := f_nonneg k0 hx0 hx1
      have hfS : 0 ≤ f k0 x * (q5 : ℝ) := mul_nonneg hf (le_of_lt hS)
      linarith
    · simp only [hm, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      intro ⟨hok, hle⟩
      have hcl := hclen xi hxi hok
      set v := (r5 cNat xi).1
      have hxi0 : 0 ≤ (xi : ℝ) / (q5 : ℝ) := by positivity
      have hxi1 : (xi : ℝ) / (q5 : ℝ) ≤ 1 := by rw [div_le_one hS]; exact_mod_cast hxi
      have hlip := x6 k0 hx0 hx1 hxi0 hxi1
      have hdiff : |f k0 x - ((v : ℝ) - (biasB : ℝ)) / (q5 : ℝ)| ≤
          ((xerr + s5 : ℕ) : ℝ) / (q5 : ℝ) := by
        have heq : f k0 x - ((v : ℝ) - (biasB : ℝ)) / (q5 : ℝ) =
          (f k0 x - f k0 ((xi : ℝ) / (q5 : ℝ))) +
          (f k0 ((xi : ℝ) / (q5 : ℝ)) - ((v : ℝ) - (biasB : ℝ)) / (q5 : ℝ)) := by ring
        rw [heq]; push_cast
        linarith [abs_add_le (f k0 x - f k0 ((xi : ℝ) / (q5 : ℝ)))
          (f k0 ((xi : ℝ) / (q5 : ℝ)) - ((v : ℝ) - (biasB : ℝ)) / (q5 : ℝ)),
          show ((xerr : ℝ) + (s5 : ℝ)) / (q5 : ℝ) =
            (xerr : ℝ) / (q5 : ℝ) + (s5 : ℝ) / (q5 : ℝ) by ring]
      have h1 := (abs_le.mp hdiff).1
      rw [Nat.cast_sub hle]
      have hmul : -((xerr + s5 : ℕ) : ℝ) ≤
          f k0 x * (q5 : ℝ) - ((v : ℝ) - (biasB : ℝ)) := by
        have := mul_le_mul_of_nonneg_right h1 (le_of_lt hS)
        rw [neg_mul, div_mul_cancel₀ _ (ne_of_gt hS), sub_mul, div_mul_cancel₀ _ (ne_of_gt hS)] at this
        exact this
      push_cast at hmul ⊢; linarith
  | succ d' ih =>
    intro x xi xerr hx0 hx1 hxi herr
    simp only [y5]
    have hS : (0 : ℝ) < (q5 : ℝ) := by norm_num [q5]
    by_cases hm : (if xi ≤ q5 - xi then xi else q5 - xi) < t9
    · simp only [hm, ↓reduceIte]
      intro _
      push_cast
      have hf := f_nonneg (k0 + (d' + 1)) hx0 hx1
      have hfS : 0 ≤ f (k0 + (d' + 1)) x * (q5 : ℝ) := mul_nonneg hf (le_of_lt hS)
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (d' + 1) := by positivity
      nlinarith
    · simp only [hm, ↓reduceIte, Bool.and_eq_true]
      intro ⟨hok1, hok2⟩
      have hs1 := x7 hx0 hx1 hxi herr
      have h1sub : |(1 - x) - ((q5 - xi : ℕ) : ℝ) / (q5 : ℝ)| ≤ (xerr : ℝ) / (q5 : ℝ) := by
        rw [Nat.cast_sub hxi, sub_div, div_self (ne_of_gt hS)]
        rw [show (1 - x) - (1 - (xi : ℝ) / (q5 : ℝ)) = -(x - (xi : ℝ) / (q5 : ℝ)) by ring,
          abs_neg]
        exact herr
      have hs2 := x7 (by linarith : 0 ≤ 1 - x) (by linarith : 1 - x ≤ 1)
        (Nat.sub_le q5 xi) h1sub
      have ih1 := ih (x ^ 2) (xi * xi / q5) (2 * xerr + 1)
        (sq_nonneg x) (by nlinarith) hs1.1 hs1.2 hok1
      have ih2 := ih ((1 - x) ^ 2) ((q5 - xi) * (q5 - xi) / q5) (2 * xerr + 1)
        (sq_nonneg (1 - x)) (by nlinarith) hs2.1 hs2.2 hok2
      rw [Nat.cast_add, show k0 + (d' + 1) = (k0 + d') + 1 by omega, f, pow_succ]
      linarith

lemma uh (k0 : ℕ) (cNat : List Nat)
    (hclen : ∀ xi : ℕ, xi ≤ q5 → (r5 cNat xi).2 = true →
      |f k0 ((xi : ℝ) / (q5 : ℝ)) - (((r5 cNat xi).1 : ℝ) - (biasB : ℝ)) / (q5 : ℝ)| ≤
        (s5 : ℝ) / (q5 : ℝ)) :
    ∀ (d : ℕ) (x : ℝ) (xi xerr : ℕ),
    0 ≤ x → x ≤ 1 → xi ≤ q5 →
    |x - (xi : ℝ) / (q5 : ℝ)| ≤ (xerr : ℝ) / (q5 : ℝ) →
    (y8 cNat d xi xerr).2 = true →
    (f (k0 + d) x * (q5 : ℝ) + (biasB : ℝ)) * (2 : ℝ) ^ d ≤ ((y8 cNat d xi xerr).1 : ℝ) := by
  intro d
  induction d with
  | zero =>
    intro x xi xerr hx0 hx1 hxi herr
    simp only [y8, Nat.add_zero, pow_zero, mul_one]
    have hS : (0 : ℝ) < (q5 : ℝ) := by norm_num [q5]
    by_cases hm : (if xi ≤ q5 - xi then xi else q5 - xi) < t9
    · simp only [hm, ↓reduceIte]
      intro _
      set m := if xi ≤ q5 - xi then xi else q5 - xi
      have hfm : f k0 x ≤ ((m : ℝ) + (xerr : ℝ)) / (q5 : ℝ) := by
        have hle := abs_le.mp herr
        by_cases hc : xi ≤ q5 - xi
        · have hm_eq : m = xi := if_pos hc
          rw [hm_eq]
          have hf1 := x8 k0 hx0 hx1
          linarith [show ((xi : ℝ) + (xerr : ℝ)) / (q5 : ℝ) =
            (xi : ℝ) / (q5 : ℝ) + (xerr : ℝ) / (q5 : ℝ) by ring]
        · have hm_eq : m = q5 - xi := if_neg hc
          rw [hm_eq, Nat.cast_sub hxi]
          have hf2 := z8 k0 hx0 hx1
          have : ((q5 : ℝ) - (xi : ℝ) + (xerr : ℝ)) / (q5 : ℝ) =
            1 - (xi : ℝ) / (q5 : ℝ) + (xerr : ℝ) / (q5 : ℝ) := by
            field_simp [ne_of_gt hS]
          linarith
      have hmul : f k0 x * (q5 : ℝ) ≤ (m : ℝ) + (xerr : ℝ) := by
        have := mul_le_mul_of_nonneg_right hfm (le_of_lt hS)
        rwa [div_mul_cancel₀ _ (ne_of_gt hS)] at this
      push_cast; linarith
    · simp only [hm, ↓reduceIte]
      intro hok
      have hcl := hclen xi hxi hok
      set v := (r5 cNat xi).1
      have hxi0 : 0 ≤ (xi : ℝ) / (q5 : ℝ) := by positivity
      have hxi1 : (xi : ℝ) / (q5 : ℝ) ≤ 1 := by rw [div_le_one hS]; exact_mod_cast hxi
      have hlip := x6 k0 hx0 hx1 hxi0 hxi1
      have hdiff : |f k0 x - ((v : ℝ) - (biasB : ℝ)) / (q5 : ℝ)| ≤
          ((xerr + s5 : ℕ) : ℝ) / (q5 : ℝ) := by
        have heq : f k0 x - ((v : ℝ) - (biasB : ℝ)) / (q5 : ℝ) =
          (f k0 x - f k0 ((xi : ℝ) / (q5 : ℝ))) +
          (f k0 ((xi : ℝ) / (q5 : ℝ)) - ((v : ℝ) - (biasB : ℝ)) / (q5 : ℝ)) := by ring
        rw [heq]; push_cast
        linarith [abs_add_le (f k0 x - f k0 ((xi : ℝ) / (q5 : ℝ)))
          (f k0 ((xi : ℝ) / (q5 : ℝ)) - ((v : ℝ) - (biasB : ℝ)) / (q5 : ℝ)),
          show ((xerr : ℝ) + (s5 : ℝ)) / (q5 : ℝ) =
            (xerr : ℝ) / (q5 : ℝ) + (s5 : ℝ) / (q5 : ℝ) by ring]
      have h2 := (abs_le.mp hdiff).2
      have hmul : f k0 x * (q5 : ℝ) - ((v : ℝ) - (biasB : ℝ)) ≤ ((xerr + s5 : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_right h2 (le_of_lt hS)
        rw [div_mul_cancel₀ _ (ne_of_gt hS), sub_mul, div_mul_cancel₀ _ (ne_of_gt hS)] at this
        exact this
      push_cast at hmul ⊢; linarith
  | succ d' ih =>
    intro x xi xerr hx0 hx1 hxi herr
    simp only [y8]
    have hS : (0 : ℝ) < (q5 : ℝ) := by norm_num [q5]
    by_cases hm : (if xi ≤ q5 - xi then xi else q5 - xi) < t9
    · simp only [hm, ↓reduceIte]
      intro _
      set m := if xi ≤ q5 - xi then xi else q5 - xi
      have hfm : f (k0 + (d' + 1)) x ≤ ((m : ℝ) + (xerr : ℝ)) / (q5 : ℝ) := by
        have hle := abs_le.mp herr
        by_cases hc : xi ≤ q5 - xi
        · have hm_eq : m = xi := if_pos hc
          rw [hm_eq]
          have hf1 := x8 (k0 + (d' + 1)) hx0 hx1
          linarith [show ((xi : ℝ) + (xerr : ℝ)) / (q5 : ℝ) =
            (xi : ℝ) / (q5 : ℝ) + (xerr : ℝ) / (q5 : ℝ) by ring]
        · have hm_eq : m = q5 - xi := if_neg hc
          rw [hm_eq, Nat.cast_sub hxi]
          have hf2 := z8 (k0 + (d' + 1)) hx0 hx1
          have : ((q5 : ℝ) - (xi : ℝ) + (xerr : ℝ)) / (q5 : ℝ) =
            1 - (xi : ℝ) / (q5 : ℝ) + (xerr : ℝ) / (q5 : ℝ) := by
            field_simp [ne_of_gt hS]
          linarith
      have hmul : f (k0 + (d' + 1)) x * (q5 : ℝ) ≤ (m : ℝ) + (xerr : ℝ) := by
        have := mul_le_mul_of_nonneg_right hfm (le_of_lt hS)
        rwa [div_mul_cancel₀ _ (ne_of_gt hS)] at this
      push_cast
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (d' + 1) := by positivity
      nlinarith
    · simp only [hm, ↓reduceIte, Bool.and_eq_true]
      intro ⟨hok1, hok2⟩
      have hs1 := x7 hx0 hx1 hxi herr
      have h1sub : |(1 - x) - ((q5 - xi : ℕ) : ℝ) / (q5 : ℝ)| ≤ (xerr : ℝ) / (q5 : ℝ) := by
        rw [Nat.cast_sub hxi, sub_div, div_self (ne_of_gt hS)]
        rw [show (1 - x) - (1 - (xi : ℝ) / (q5 : ℝ)) = -(x - (xi : ℝ) / (q5 : ℝ)) by ring,
          abs_neg]
        exact herr
      have hs2 := x7 (by linarith : 0 ≤ 1 - x) (by linarith : 1 - x ≤ 1)
        (Nat.sub_le q5 xi) h1sub
      have ih1 := ih (x ^ 2) (xi * xi / q5) (2 * xerr + 1)
        (sq_nonneg x) (by nlinarith) hs1.1 hs1.2 hok1
      have ih2 := ih ((1 - x) ^ 2) ((q5 - xi) * (q5 - xi) / q5) (2 * xerr + 1)
        (sq_nonneg (1 - x)) (by nlinarith) hs2.1 hs2.2 hok2
      rw [Nat.cast_add, show k0 + (d' + 1) = (k0 + d') + 1 by omega, f, pow_succ]
      linarith

/-! ### Section 5: Final kernel certificates and counterexample at n = 24 -/

lemma vq : y5 u8 12 287105575756496896 0 = (472236658059367498620206514, true) := by
  decide +kernel

lemma wc : y5 u8 12 289357375570182144 0 = (472236658093272114384835989, true) := by
  decide +kernel

lemma wn : y8 u8 12 288230376151711744 0 = (472236658076317477949212938, true) := by
  decide +kernel

lemma z9 (d xi xerr lo : ℕ) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hxi : xi ≤ q5)
    (herr : |x - (xi : ℝ) / (q5 : ℝ)| ≤ (xerr : ℝ) / (q5 : ℝ))
    (hcert : y5 u8 d xi xerr = (lo, true)) :
    (lo : ℝ) ≤ (f (11 + d) x * (q5 : ℝ) + (biasB : ℝ)) * (2 : ℝ) ^ d := by
  have h := tw 11 u8 w6 d x xi xerr hx0 hx1 hxi herr
  rw [hcert] at h
  exact h rfl

lemma tq (d xi xerr hi : ℕ) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hxi : xi ≤ q5)
    (herr : |x - (xi : ℝ) / (q5 : ℝ)| ≤ (xerr : ℝ) / (q5 : ℝ))
    (hcert : y8 u8 d xi xerr = (hi, true)) :
    (f (11 + d) x * (q5 : ℝ) + (biasB : ℝ)) * (2 : ℝ) ^ d ≤ (hi : ℝ) := by
  have h := uh 11 u8 w6 d x xi xerr hx0 hx1 hxi herr
  rw [hcert] at h
  exact h rfl

lemma f24_counterexample : f 24 (1 / 2 : ℝ) < f 24 (511 / 1024 : ℝ) := by
  have hL' := z9 12 287105575756496896 0 472236658059367498620206514
    (261121 / 1048576 : ℝ) (by norm_num) (by norm_num) (by decide)
    (by norm_num [q5]) vq
  have hR' := z9 12 289357375570182144 0 472236658093272114384835989
    (263169 / 1048576 : ℝ) (by norm_num) (by norm_num) (by decide)
    (by norm_num [q5]) wc
  have hH' := tq 12 288230376151711744 0 472236658076317477949212938
    (1 / 4 : ℝ) (by norm_num) (by norm_num) (by decide)
    (by norm_num [q5]) wn
  have hf24_x0 : f 24 (511 / 1024 : ℝ) =
      (f 23 (261121 / 1048576 : ℝ) + f 23 (263169 / 1048576 : ℝ)) / 2 := by
    rw [show f 24 (511 / 1024 : ℝ) =
      (f 23 ((511 / 1024 : ℝ) ^ 2) + f 23 ((1 - 511 / 1024 : ℝ) ^ 2)) / 2 from rfl]
    rw [show (511 / 1024 : ℝ) ^ 2 = 261121 / 1048576 by norm_num,
      show (1 - 511 / 1024 : ℝ) ^ 2 = 263169 / 1048576 by norm_num]
  have hf24_half : f 24 (1 / 2 : ℝ) = f 23 (1 / 4 : ℝ) := by
    rw [show f 24 (1 / 2 : ℝ) = (f 23 ((1 / 2 : ℝ) ^ 2) + f 23 ((1 - 1 / 2 : ℝ) ^ 2)) / 2 from rfl]
    rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, show (1 - 1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
    ring
  rw [show (11 + 12 : ℕ) = 23 from rfl] at hL' hR' hH'
  generalize f 23 (261121 / 1048576 : ℝ) = yL at hL' hf24_x0
  generalize f 23 (263169 / 1048576 : ℝ) = yR at hR' hf24_x0
  generalize f 23 (1 / 4 : ℝ) = yH at hH' hf24_half
  rw [hf24_x0, hf24_half]
  norm_num [q5, biasB] at hL' hR' hH'
  linarith

end MO74175

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_74175.main) := by
  intro hmain
  have h24 := (hmain 24).1
  have hle : OMA.S_mo_74175.f 24 (511 / 1024 : ℝ) ≤ OMA.S_mo_74175.f 24 (1 / 2 : ℝ) :=
    h24 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  exact not_le_of_gt MO74175.f24_counterexample hle
