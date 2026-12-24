import OMAReductions.R_oeis_a059100_R1

-- Reused from the merged proof file proofs/oeis-a059100.lean of this repository (Apache 2.0), adapted to this step.

open OMA.S_oeis_a059100

structure Mat2 where (a b c d : ℝ)

def Mat2.one : Mat2 := ⟨1, 0, 0, 1⟩

def Mat2.step (x : ℕ) : Mat2 := ⟨x, 1, 1, 0⟩

def Mat2.mul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

def Mat2.transpose (M : Mat2) : Mat2 := ⟨M.a, M.c, M.b, M.d⟩

def Mat2.det (M : Mat2) := M.a * M.d - M.b * M.c

lemma Mat2.one_mul (M : Mat2) : Mat2.mul Mat2.one M = M := by
  cases M; simp [Mat2.mul, Mat2.one]

lemma Mat2.mul_one (M : Mat2) : Mat2.mul M Mat2.one = M := by
  cases M; simp [Mat2.mul, Mat2.one]

lemma Mat2.mul_assoc (A B C : Mat2) :
    Mat2.mul (Mat2.mul A B) C = Mat2.mul A (Mat2.mul B C) := by
  simp only [Mat2.mul]; congr 1 <;> ring

lemma Mat2.transpose_mul (A B : Mat2) :
    (Mat2.mul A B).transpose = Mat2.mul B.transpose A.transpose := by
  simp only [Mat2.mul, Mat2.transpose]; congr 1 <;> ring

lemma Mat2.det_mul (A B : Mat2) : (Mat2.mul A B).det = A.det * B.det := by
  simp only [Mat2.mul, Mat2.det]; ring

def matProd : List ℕ → Mat2
  | [] => Mat2.one
  | x :: xs => Mat2.mul (Mat2.step x) (matProd xs)

lemma matProd_append (xs ys : List ℕ) :
    matProd (xs ++ ys) = Mat2.mul (matProd xs) (matProd ys) := by
  induction xs <;> simp [matProd, Mat2.one_mul, Mat2.mul_assoc, *]

lemma matProd_reverse (xs : List ℕ) : matProd xs.reverse = (matProd xs).transpose := by
  induction xs <;> simp [matProd_append, matProd, Mat2.mul_one, Mat2.transpose_mul, *] <;> rfl

lemma det_matProd (xs : List ℕ) : (matProd xs).det = (-1) ^ xs.length := by
  induction xs <;> simp [matProd, Mat2.det_mul, pow_succ', *] <;> simp [Mat2.det, Mat2.one, Mat2.step]

lemma matProd_pos (xs : List ℕ) (h : ∀ d ∈ xs, 1 ≤ d) :
    0 < (matProd xs).a ∧ 0 ≤ (matProd xs).b ∧ 0 ≤ (matProd xs).c ∧ 0 ≤ (matProd xs).d := by
  induction xs with
  | nil => simp [matProd, Mat2.one]
  | cons x xs ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih fun d hd => h d (by simp [hd])
    have : (1:ℝ) ≤ x := by exact_mod_cast h x (by simp)
    simp only [matProd, Mat2.mul, Mat2.step]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

def shV (c : ℕ) : ℕ → List ℕ
  | 0 => [c + 6, c + 4]
  | k + 1 => shV c k ++ [c + 4, c + 2] ++ (shV c k).reverse

lemma shV_prop (c k : ℕ) :
    Even (shV c k).length ∧ k < (shV c k).length ∧
      ∀ d ∈ (c + 3) :: shV c k, 1 ≤ d ∧ d ≤ c + 6 := by
  induction k <;> simp_all [shV, Nat.even_add, or_imp, forall_and] <;> omega

lemma fold (A : List ℕ) (c : ℕ) (h : (matProd A).det = -1) :
    (matProd (A ++ [c + 4, c + 2] ++ A.reverse)).a = (matProd (A ++ [c + 3])).a ^ 2 ∧
    (matProd (A ++ [c + 4, c + 2] ++ A.reverse)).c =
      (matProd (A ++ [c + 3])).c * (matProd (A ++ [c + 3])).a + 1 := by
  simp only [matProd_append, matProd_reverse, matProd, Mat2.mul_one]
  generalize matProd A = U at *
  simp only [Mat2.mul, Mat2.step, Mat2.transpose, Mat2.det] at *
  push_cast
  constructor <;> [ring; linear_combination -h]

lemma main_id (c k : ℕ) :
    (matProd ((c + 3) :: shV c k ++ [c + 3])).a = ((c:ℝ) + 4) ^ 2 ^ (k + 2) ∧
    (matProd ((c + 3) :: shV c k ++ [c + 3])).c =
      ((c:ℝ) + 4) ^ 2 ^ (k + 2) * ∑ r ∈ Finset.range (k + 3), 1 / ((c:ℝ) + 4) ^ 2 ^ r := by
  induction k with
  | zero =>
    simp [shV, matProd, Mat2.mul, Mat2.step, Mat2.one, Finset.sum_range_succ]
    constructor <;> [ring; (field_simp; ring)]
  | succ k ih =>
    have e : (c + 3) :: shV c (k + 1) ++ [c + 3] =
        (c + 3) :: shV c k ++ [c + 4, c + 2] ++ ((c + 3) :: shV c k).reverse := by simp [shV]
    have hdet : (matProd ((c + 3) :: shV c k)).det = -1 := by
      rw [det_matProd, List.length_cons, pow_succ, (shV_prop c k).1.neg_one_pow]; ring
    obtain ⟨h1, h2⟩ := fold _ c hdet
    rw [e, h1, h2, Finset.sum_range_succ, ih.1, ih.2]
    exact ⟨by ring, by field_simp; ring_nf⟩

noncomputable def cfEval : List ℕ → ℝ → ℝ
  | [], t => t
  | a :: ds, t => 1 / ((a : ℝ) + cfEval ds t)

lemma cfEval_bounds (ds : List ℕ) (t : ℝ)
    (hds : ∀ d ∈ ds, 1 ≤ d) (ht0 : 0 < t) (ht1 : t < 1) :
    0 < cfEval ds t ∧ cfEval ds t < 1 := by
  induction ds with
  | nil => exact ⟨ht0, ht1⟩
  | cons a ds ih =>
    have ha : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hds a (by simp)
    rcases ih (fun d hd => hds d (by simp [hd])) with ⟨h0, _⟩
    have hden : (1 : ℝ) < (a : ℝ) + cfEval ds t := by linarith
    simp only [cfEval]
    refine ⟨by positivity, ?_⟩
    exact (div_lt_one (by linarith)).mpr hden

lemma cfEval_eq_matProd (ds : List ℕ) (t : ℝ) (hds : ∀ d ∈ ds, 1 ≤ d) (ht0 : 0 < t) :
    cfEval ds t =
      ((matProd ds).c + (matProd ds).d * t) / ((matProd ds).a + (matProd ds).b * t) := by
  induction ds with
  | nil => simp [cfEval, matProd, Mat2.one]
  | cons a ds ih =>
    have hds' : ∀ d ∈ ds, 1 ≤ d := fun d hd => hds d (by simp [hd])
    obtain ⟨h1, h2, h3, h4⟩ := matProd_pos ds hds'
    have : (1:ℝ) ≤ a := by exact_mod_cast hds a (by simp)
    simp only [cfEval, matProd, Mat2.mul, Mat2.step, ih hds']
    field_simp
    ring

lemma of_s_get?_int_add (a : ℤ) (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) (k : ℕ) :
    (GenContFract.of ((a : ℝ) + y)).s.get? k = (GenContFract.of y).s.get? k := by
  have hf1 : Int.fract ((a : ℝ) + y) = y := by
    rw [Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨le_of_lt hy0, hy1⟩]
  have hf2 : Int.fract y = y := Int.fract_eq_self.mpr ⟨le_of_lt hy0, hy1⟩
  have hy_ne : y ≠ 0 := ne_of_gt hy0
  cases k with
  | zero =>
    change (GenContFract.of ((a : ℝ) + y)).s.head = (GenContFract.of y).s.head
    rw [GenContFract.of_s_head (by rw [hf1]; exact hy_ne),
      GenContFract.of_s_head (by rw [hf2]; exact hy_ne), hf1, hf2]
  | succ k =>
    rw [GenContFract.of_s_succ, GenContFract.of_s_succ, hf1, hf2]

lemma of_s_get?_cfEval (ds : List ℕ) (t : ℝ)
    (hds : ∀ d ∈ ds, 1 ≤ d) (ht0 : 0 < t) (ht1 : t < 1) :
    ∀ i (hi : i < ds.length),
      (GenContFract.of (cfEval ds t)).s.get? i = some ⟨1, (ds[i] : ℝ)⟩ := by
  induction ds with
  | nil => intro i hi; simp at hi
  | cons a ds ih =>
    intro i hi
    have hds' : ∀ d ∈ ds, 1 ≤ d := fun d hd => hds d (by simp [hd])
    rcases cfEval_bounds ds t hds' ht0 ht1 with ⟨hy0, hy1⟩
    rcases cfEval_bounds (a :: ds) t hds ht0 ht1 with ⟨hv0, hv1⟩
    have hfv : Int.fract (cfEval (a :: ds) t) = cfEval (a :: ds) t :=
      Int.fract_eq_self.mpr ⟨le_of_lt hv0, hv1⟩
    have hfv_ne : Int.fract (cfEval (a :: ds) t) ≠ 0 := by rw [hfv]; exact ne_of_gt hv0
    have hinv : (Int.fract (cfEval (a :: ds) t))⁻¹ = ((a : ℤ) : ℝ) + cfEval ds t := by
      rw [hfv]
      simp only [cfEval, one_div, inv_inv, Int.cast_natCast]
    cases i with
    | zero =>
      change (GenContFract.of (cfEval (a :: ds) t)).s.head = some ⟨1, (a : ℝ)⟩
      rw [GenContFract.of_s_head hfv_ne, hinv]
      have hfl : ⌊((a : ℤ) : ℝ) + cfEval ds t⌋ = (a : ℤ) :=
        Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      rw [hfl]
      simp
    | succ k =>
      rw [GenContFract.of_s_succ, hinv, of_s_get?_int_add (a : ℤ) (cfEval ds t) hy0 hy1 k]
      have hk : k < ds.length := by simpa using hi
      simpa using ih hds' k hk

lemma tail (y : ℝ) (hy : 4 ≤ y) (j : ℕ) :
    0 ≤ ∑' r, 1 / y ^ 2 ^ r - ∑ r ∈ Finset.range j, 1 / y ^ 2 ^ r ∧
      (∑' r, 1 / y ^ 2 ^ r - ∑ r ∈ Finset.range j, 1 / y ^ 2 ^ r) * y ^ 2 ^ j ≤ 2 := by
  have h0 : 0 < y := by linarith
  have key : ∀ j r : ℕ, 1 / y ^ 2 ^ (r + j) ≤ (1 / 2) ^ r * (1 / y ^ 2 ^ j) := fun j r => by
    have hz : 1 / y ^ 2 ^ j ≤ 1 / 2 := by
      gcongr; linarith [le_self_pow₀ (by linarith : 1 ≤ y) (by positivity : 2 ^ j ≠ 0)]
    rw [pow_add, pow_mul', ← one_div_pow]
    exact (pow_le_pow_of_le_one (by positivity) (by linarith) Nat.lt_two_pow_self).trans
      (by rw [pow_succ]; gcongr)
  have hs : Summable fun r => 1 / y ^ 2 ^ r := by
    simpa using (summable_geometric_two.mul_right _).of_nonneg_of_le (fun _ => by positivity) (key 0)
  rw [← hs.sum_add_tsum_nat_add j, add_sub_cancel_left]
  refine ⟨tsum_nonneg fun _ => by positivity, ?_⟩
  rw [← le_div_iff₀ (by positivity)]
  calc _ ≤ ∑' r, (1 / 2 : ℝ) ^ r * (1 / y ^ 2 ^ j) :=
        ((summable_nat_add_iff j).2 hs).tsum_le_tsum (key j) (summable_geometric_two.mul_right _)
    _ = _ := by rw [tsum_mul_right, tsum_geometric_two]; ring

lemma key (c k i : ℕ) (hi : i < ((c + 3) :: shV c k).length) :
    (GenContFract.of (∑' r, 1 / ((c:ℝ) + 4) ^ 2 ^ r)).partDens.get? i =
      some (((c + 3) :: shV c k)[i] : ℝ) := by
  obtain ⟨hev, -, hd⟩ := shV_prop c k
  have hd' : ∀ d ∈ (c + 3) :: shV c k, 1 ≤ d := fun d h => (hd d h).1
  obtain ⟨h1, h2⟩ := main_id c k
  obtain ⟨he0, he1⟩ := tail ((c:ℝ) + 4) (by linarith) (k + 3)
  have h3 := det_matProd ((c + 3) :: shV c k)
  rw [Mat2.det, List.length_cons, pow_succ, hev.neg_one_pow, one_mul] at h3
  rw [matProd_append] at h1 h2
  obtain ⟨hA, hB, -, -⟩ := matProd_pos _ hd'
  set U := matProd ((c + 3) :: shV c k)
  rw [pow_succ, pow_mul] at he1
  set Q := ((c:ℝ) + 4) ^ 2 ^ (k + 2)
  set S := ∑ r ∈ Finset.range (k + 3), 1 / ((c:ℝ) + 4) ^ 2 ^ r
  set x := ∑' r, 1 / ((c:ℝ) + 4) ^ 2 ^ r
  simp [matProd, Mat2.mul, Mat2.step, Mat2.one] at h1 h2
  have hQ : 0 < Q := by positivity
  have hw : 0 ≤ Q * (x - S) := mul_nonneg hQ.le he0
  have hAw : U.a * (Q * (x - S)) < 1 := by
    nlinarith [mul_le_mul_of_nonneg_left he1 hA.le, mul_nonneg hA.le (Nat.cast_nonneg c : (0:ℝ) ≤ c)]
  set t := (1 - U.a * (Q * (x - S))) / (c + 3 + U.b * (Q * (x - S))) with ht
  have ht0 : 0 < t := div_pos (by linarith) (by positivity)
  have ht1 : t < 1 := (div_lt_one (by positivity)).2 (by nlinarith)
  have := of_s_get?_cfEval _ t hd' ht0 ht1 i hi
  rw [cfEval_eq_matProd _ t hd' ht0] at this
  have hx : (U.c + U.d * t) / (U.a + U.b * t) = x := by
    rw [div_eq_iff (by positivity), ht]
    field_simp
    linear_combination h2 - x * h1 - Q * (x - S) * h3
  rw [hx] at this
  exact GenContFract.partDen_eq_s_b this

theorem OMA.solution : OMA.R_oeis_a059100_R1.H2 := by
  rintro n hn b ⟨i, hi⟩
  obtain ⟨c, hc⟩ : ∃ c, n ^ 2 = c + 4 := ⟨_, (Nat.sub_add_cancel (Nat.pow_le_pow_left hn 2)).symm⟩
  have hl : i < ((c + 3) :: shV c i).length := Nat.lt_succ_of_lt (shV_prop c i).2.1
  have : s n = ∑' r, 1 / ((c:ℝ) + 4) ^ 2 ^ r :=
    tsum_congr fun r => by rw [pow_succ', pow_mul, ← Nat.cast_pow, hc]; push_cast; rfl
  rw [this, key c i i hl, Option.some.injEq] at hi
  have := ((shV_prop c i).2.2 _ (List.getElem_mem hl)).2
  rw [← hi]
  norm_cast
  omega
