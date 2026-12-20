import OMAStatements.S_mo_340004
import Mathlib

-- Problem: mo-340004
-- Upstream: https://mathoverflow.net/questions/340004
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace Pf340004
open OMA.S_mo_340004

theorem sumFin_eq {k : Type} [Field k] : ∀ (m : ℕ) (f : Fin m → k), sumFin m f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | m+1, f => by rw [sumFin, sumFin_eq m, Fin.sum_univ_castSucc]

theorem sumTuple_eq {k : Type} [Field k] (d : ℕ) :
    ∀ (n : ℕ) (f : (Fin n → Fin d) → k), sumTuple d n f = ∑ t, f t
  | 0, f => by
      rw [sumTuple, Fintype.sum_unique]; exact congrArg f (Subsingleton.elim _ _)
  | n+1, f => by
      rw [sumTuple, sumFin_eq]
      simp only [sumTuple_eq d n]
      rw [← Fintype.sum_prod_type' (fun a t => f (tupleCons a t))]
      exact Fintype.sum_equiv (Fin.consEquiv (fun _ => Fin d)) _ _ (fun x => rfl)

theorem kron_one' {k : Type} [Field k] {α : Type} [i1 : DecidableEq α] [i2 : DecidableEq α]
    (x y : α) : (@kronecker k _ α i1 x y) = (1 : Matrix α α k) x y := by
  rw [Matrix.one_apply]; unfold kronecker; split_ifs <;> rfl

abbrev Tu (d n : ℕ) := Fin n → Fin d
abbrev Mt (k : Type) (d n : ℕ) := Matrix (Tu d n) (Tu d n) k

theorem matMul_eq {k : Type} [Field k] {d n : ℕ} (A B : MatT k d n) :
    (Matrix.of (matMul A B) : Mt k d n) = Matrix.of A * Matrix.of B := by
  ext I J; rw [Matrix.mul_apply]; exact sumTuple_eq _ _ _

theorem matId_eq {k : Type} [Field k] {d n : ℕ} :
    (Matrix.of (matId d n) : Mt k d n) = 1 := by
  ext I J; exact kron_one' I J

def loc {k : Type} [Field k] {d n : ℕ} (M : Fin d → Fin d → Fin d → Fin d → k) (i : ℕ) (hi : i + 1 < n) :
    Mt k d n := Matrix.of (localMat M i hi)

def spl (d a b N : ℕ) (h : a + b = N) : Tu d N ≃ Tu d a × Tu d b where
  toFun X := (fun i => X ⟨i.val, by omega⟩, fun j => X ⟨a + j.val, by omega⟩)
  invFun p i := if h' : i.val < a then p.1 ⟨i.val, h'⟩ else p.2 ⟨i.val - a, by omega⟩
  left_inv X := by
    funext i; dsimp only; split_ifs with h'
    · rfl
    · congr 1; apply Fin.ext; show a + (i.val - a) = i.val; omega
  right_inv p := by
    apply Prod.ext
    · funext i; simp
    · funext i; simp

def tens {k : Type} [Field k] {d a b N : ℕ} (h : a + b = N) (A : Mt k d a) (B : Mt k d b) : Mt k d N :=
  (Matrix.kroneckerMap (fun x y => x * y) A B).submatrix (spl d a b N h) (spl d a b N h)

section tens
variable {k : Type} [Field k] {d a b N : ℕ} (h : a + b = N)

theorem tens_mul (A A' : Mt k d a) (B B' : Mt k d b) :
    tens h A B * tens h A' B' = tens h (A * A') (B * B') := by
  unfold tens
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

theorem tens_one : tens h (1 : Mt k d a) (1 : Mt k d b) = 1 := by
  unfold tens
  rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem lft_local (M : Fin d → Fin d → Fin d → Fin d → k) (i : ℕ) (hi : i + 1 < a) (hi' : i + 1 < N) :
    tens h (loc M i hi : Mt k d a) 1 = loc M i hi' := by
  ext X Y
  show _ = localMat M i hi' X Y
  show (localMat M i hi (fun i => X ⟨i.val, by omega⟩) (fun i => Y ⟨i.val, by omega⟩)) *
    (1 : Mt k d b) (fun j => X ⟨a + j.val, by omega⟩) (fun j => Y ⟨a + j.val, by omega⟩) = _
  rw [Matrix.one_apply]
  unfold localMat
  have key : (∀ r : Fin N, r.val ≠ i → r.val ≠ i + 1 → X r = Y r) ↔
      (∀ r : Fin a, r.val ≠ i → r.val ≠ i + 1 → X ⟨r.val, by omega⟩ = Y ⟨r.val, by omega⟩) ∧
      ((fun j : Fin b => X ⟨a + j.val, by omega⟩) = (fun j => Y ⟨a + j.val, by omega⟩)) := by
    constructor
    · intro H
      exact ⟨fun r h1 h2 => H _ h1 h2, funext fun j => H _ (by simp; omega) (by simp; omega)⟩
    · rintro ⟨H1, H2⟩ r h1 h2
      by_cases hr : r.val < a
      · exact H1 ⟨r.val, hr⟩ h1 h2
      · have := congrFun H2 ⟨r.val - a, by omega⟩
        have e : (⟨a + (r.val - a), by omega⟩ : Fin N) = r := Fin.ext (by simp; omega)
        simpa only [e] using this
  by_cases c1 : (∀ r : Fin a, r.val ≠ i → r.val ≠ i + 1 → X ⟨r.val, by omega⟩ = Y ⟨r.val, by omega⟩)
  · by_cases c2 : ((fun j : Fin b => X ⟨a + j.val, by omega⟩) = (fun j => Y ⟨a + j.val, by omega⟩))
    · rw [if_pos c1, if_pos c2, if_pos (key.2 ⟨c1, c2⟩), mul_one]
    · rw [if_neg c2, if_neg (fun H => c2 (key.1 H).2), mul_zero]
  · rw [if_neg c1, if_neg (fun H => c1 (key.1 H).1), zero_mul]

theorem rgt_local (M : Fin d → Fin d → Fin d → Fin d → k) (i j : ℕ) (hi : i + 1 < b) (hj : a + i = j)
    (hi' : j + 1 < N) :
    tens h (1 : Mt k d a) (loc M i hi : Mt k d b) = loc M j hi' := by
  subst hj
  ext X Y
  show _ = localMat M (a + i) hi' X Y
  show (1 : Mt k d a) (fun i => X ⟨i.val, by omega⟩) (fun i => Y ⟨i.val, by omega⟩) *
    (localMat M i hi (fun j => X ⟨a + j.val, by omega⟩) (fun j => Y ⟨a + j.val, by omega⟩)) = _
  rw [Matrix.one_apply]
  unfold localMat
  have key : (∀ r : Fin N, r.val ≠ a + i → r.val ≠ a + i + 1 → X r = Y r) ↔
      ((fun i : Fin a => X ⟨i.val, by omega⟩) = (fun i => Y ⟨i.val, by omega⟩)) ∧
      (∀ r : Fin b, r.val ≠ i → r.val ≠ i + 1 → X ⟨a + r.val, by omega⟩ = Y ⟨a + r.val, by omega⟩) := by
    constructor
    · intro H
      exact ⟨funext fun j => H _ (by simp; omega) (by simp; omega),
        fun r h1 h2 => H _ (by simp; omega) (by simp; omega)⟩
    · rintro ⟨H1, H2⟩ r h1 h2
      by_cases hr : r.val < a
      · exact congrFun H1 ⟨r.val, hr⟩
      · have := H2 ⟨r.val - a, by omega⟩ (by simp; omega) (by simp; omega)
        have e : (⟨a + (r.val - a), by omega⟩ : Fin N) = r := Fin.ext (by simp; omega)
        simpa only [e] using this
  by_cases c1 : ((fun i : Fin a => X ⟨i.val, by omega⟩) = (fun i => Y ⟨i.val, by omega⟩))
  · by_cases c2 : (∀ r : Fin b, r.val ≠ i → r.val ≠ i + 1 → X ⟨a + r.val, by omega⟩ = Y ⟨a + r.val, by omega⟩)
    · rw [if_pos c1, if_pos c2, if_pos (key.2 ⟨c1, c2⟩), one_mul]; rfl
    · rw [if_neg c2, if_neg (fun H => c2 (key.1 H).2), mul_zero]
  · rw [if_neg c1, if_neg (fun H => c1 (key.1 H).1), zero_mul]

theorem tens_mul_apply (A : Mt k d a) (B : Mt k d b) (X : Mt k d N) (I : Tu d a) (J : Tu d b) (Z) :
    (tens h A B * X) ((spl d a b N h).symm (I, J)) Z =
      ∑ P, ∑ Q, A I P * B J Q * X ((spl d a b N h).symm (P, Q)) Z := by
  rw [Matrix.mul_apply, ← Fintype.sum_prod_type', ← (spl d a b N h).symm.sum_comp]
  apply Finset.sum_congr rfl; intro x _
  simp [tens]

theorem mul_tens_apply (A : Mt k d a) (B : Mt k d b) (X : Mt k d N) (I : Tu d a) (J : Tu d b) (Z) :
    (X * tens h A B) Z ((spl d a b N h).symm (I, J)) =
      ∑ P, ∑ Q, X Z ((spl d a b N h).symm (P, Q)) * (A P I * B Q J) := by
  rw [Matrix.mul_apply, ← Fintype.sum_prod_type', ← (spl d a b N h).symm.sum_comp]
  apply Finset.sum_congr rfl; intro x _
  simp [tens]
end tens

section small
variable {k : Type} [Field k] {d : ℕ}
def t3 (a b c : Fin d) : Tu d 3 := tupleCons a (tupleCons b (tupleCons c (fun i => Fin.elim0 i)))
def t2 (a b : Fin d) : Tu d 2 := tupleCons a (tupleCons b (fun i => Fin.elim0 i))

theorem sum3 (F : Tu d 3 → k) : ∑ t, F t = ∑ a, ∑ b, ∑ c, F (t3 a b c) := by
  rw [← sumTuple_eq]; simp only [sumTuple, sumFin_eq]; rfl
theorem sum2 (F : Tu d 2 → k) : ∑ t, F t = ∑ a, ∑ b, F (t2 a b) := by
  rw [← sumTuple_eq]; simp only [sumTuple, sumFin_eq]; rfl
theorem t3_eta (I : Tu d 3) : I = t3 (I 0) (I 1) (I 2) := by
  funext i; fin_cases i <;> rfl
theorem t2_eta (I : Tu d 2) : I = t2 (I 0) (I 1) := by
  funext i; fin_cases i <;> rfl

theorem loc30 (M : Fin d → Fin d → Fin d → Fin d → k) (a b c x y z : Fin d) (h : 0 + 1 < 3) :
    loc M 0 h (t3 a b c) (t3 x y z) = M a b x y * kronecker c z := by
  show localMat M 0 h (t3 a b c) (t3 x y z) = _
  unfold localMat kronecker
  have : (∀ r : Fin 3, r.val ≠ 0 → r.val ≠ 0 + 1 → t3 a b c r = t3 x y z r) ↔ c = z := by
    constructor
    · intro H; exact H 2 (by decide) (by decide)
    · intro H r h1 h2; fin_cases r
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact H
  by_cases hc : c = z
  · rw [if_pos (this.2 hc), if_pos hc, mul_one]; rfl
  · rw [if_neg (fun H => hc (this.1 H)), if_neg hc, mul_zero]

theorem loc31 (M : Fin d → Fin d → Fin d → Fin d → k) (a b c x y z : Fin d) (h : 1 + 1 < 3) :
    loc M 1 h (t3 a b c) (t3 x y z) = kronecker a x * M b c y z := by
  show localMat M 1 h (t3 a b c) (t3 x y z) = _
  unfold localMat kronecker
  have : (∀ r : Fin 3, r.val ≠ 1 → r.val ≠ 1 + 1 → t3 a b c r = t3 x y z r) ↔ a = x := by
    constructor
    · intro H; exact H 0 (by decide) (by decide)
    · intro H r h1 h2; fin_cases r
      · exact H
      · exact absurd rfl h1
      · exact absurd rfl h2
  by_cases hc : a = x
  · rw [if_pos (this.2 hc), if_pos hc, one_mul]; rfl
  · rw [if_neg (fun H => hc (this.1 H)), if_neg hc, zero_mul]

theorem loc2 (M : Fin d → Fin d → Fin d → Fin d → k) (a b x y : Fin d) (h : 0 + 1 < 2) :
    loc M 0 h (t2 a b) (t2 x y) = M a b x y := by
  show localMat M 0 h (t2 a b) (t2 x y) = _
  unfold localMat
  rw [if_pos]
  · rfl
  · intro r h1 h2; fin_cases r
    · exact absurd rfl h1
    · exact absurd rfl h2

theorem yb3 (Y : YBOperator k d) :
    (loc Y.mat 0 (by omega) : Mt k d 3) * (loc Y.mat 1 (by omega) : Mt k d 3) * (loc Y.mat 0 (by omega) : Mt k d 3) =
    (loc Y.mat 1 (by omega) : Mt k d 3) * (loc Y.mat 0 (by omega) : Mt k d 3) * (loc Y.mat 1 (by omega) : Mt k d 3) := by
  ext I J
  rw [t3_eta I, t3_eta J, mul_assoc, mul_assoc]
  have := Y.ybe (I 0) (I 1) (I 2) (J 0) (J 1) (J 2)
  simp only [sumFin_eq] at this
  simp only [Matrix.mul_apply, sum3, loc30, loc31, Finset.mul_sum]
  refine Eq.trans ?_ (this.trans ?_)
  · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring

theorem inv2 (M M' : Fin d → Fin d → Fin d → Fin d → k)
    (H : ∀ a b e f : Fin d, sumFin d (fun x => sumFin d (fun y => M a b x y * M' x y e f)) =
        kronecker (a, b) (e, f)) :
    (loc M 0 (by omega) : Mt k d 2) * (loc M' 0 (by omega) : Mt k d 2) = 1 := by
  ext I J
  have := H (I 0) (I 1) (J 0) (J 1)
  simp only [sumFin_eq] at this
  rw [Matrix.mul_apply, sum2]
  rw [t2_eta I, t2_eta J]
  simp only [loc2]
  refine this.trans ?_
  rw [Matrix.one_apply, kronecker]
  have e : ((I 0, I 1) = (J 0, J 1)) ↔ (t2 (I 0) (I 1) = t2 (J 0) (J 1)) := by
    constructor
    · intro h; rw [Prod.mk.injEq] at h; rw [h.1, h.2]
    · intro h; exact Prod.ext (congrFun h 0) (congrFun h 1)
  by_cases h : ((I 0, I 1) = (J 0, J 1))
  · rw [if_pos h, if_pos (e.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (e.2 h'))]
end small

section G
variable {k : Type} [Field k] {d : ℕ}
def G (M : Fin d → Fin d → Fin d → Fin d → k) (N i : ℕ) : Mt k d N :=
  if h : i + 1 < N then loc M i h else 1

theorem G_far (M : Fin d → Fin d → Fin d → Fin d → k) (N i j : ℕ) (hij : i + 2 ≤ j) :
    G M N i * G M N j = G M N j * G M N i := by
  by_cases hj : j + 1 < N
  · have hi : i + 1 < N := by omega
    have h : (i + 2) + (N - (i + 2)) = N := by omega
    rw [G, G, dif_pos hi, dif_pos hj, ← lft_local h M i (by omega) hi,
      ← rgt_local h M (j - (i+2)) j (by omega) (by omega) hj, tens_mul, tens_mul]
    simp
  · rw [G, G, dif_neg hj]; simp

theorem G_br (Y : YBOperator k d) (N i : ℕ) (hi : i + 2 < N) :
    G Y.mat N i * G Y.mat N (i+1) * G Y.mat N i = G Y.mat N (i+1) * G Y.mat N i * G Y.mat N (i+1) := by
  have h : i + (N - i) = N := by omega
  have h3 : 3 + (N - i - 3) = N - i := by omega
  have e0 : G Y.mat N i = tens h 1 (tens h3 (loc Y.mat 0 (by omega)) 1) := by
    rw [G, dif_pos (by omega), lft_local h3 _ 0 (by omega) (by omega), rgt_local h _ 0 i (by omega) (by omega)]
  have e1 : G Y.mat N (i+1) = tens h 1 (tens h3 (loc Y.mat 1 (by omega)) 1) := by
    rw [G, dif_pos (by omega), lft_local h3 _ 1 (by omega) (by omega), rgt_local h _ 1 (i+1) (by omega) (by omega)]
  rw [e0, e1]; simp only [tens_mul, yb3]

theorem G_inv (M M' : Fin d → Fin d → Fin d → Fin d → k)
    (H : ∀ a b e f : Fin d, sumFin d (fun x => sumFin d (fun y => M a b x y * M' x y e f)) =
        kronecker (a, b) (e, f)) (N i : ℕ) : G M N i * G M' N i = 1 := by
  by_cases hi : i + 1 < N
  · have h : i + (N - i) = N := by omega
    have h3 : 2 + (N - i - 2) = N - i := by omega
    have e0 : ∀ M : Fin d → Fin d → Fin d → Fin d → k,
        G M N i = tens h 1 (tens h3 (loc M 0 (by omega)) 1) := by
      intro M
      rw [G, dif_pos (by omega), lft_local h3 _ 0 (by omega) (by omega), rgt_local h _ 0 i (by omega) (by omega)]
    rw [e0, e0]; simp only [tens_mul, inv2 M M' H, mul_one, tens_one]
  · rw [G, G, dif_neg hi, dif_neg hi, mul_one]
end G

section braid
variable {R : Type} [Monoid R] (g g' : ℕ → R) (N : ℕ)

def mv (g : ℕ → R) : ℕ → ℕ → R
  | _, 0 => 1
  | p, k+1 => mv g (p+1) k * g p

def bk (g : ℕ → R) (n : ℕ) : ℕ → ℕ → R
  | _, 0 => 1
  | p, m+1 => mv g p n * bk g n (p+1) m

variable (hfar : ∀ i j, i + 2 ≤ j → g i * g j = g j * g i)
  (hbr : ∀ i, i + 2 < N → g i * g (i+1) * g i = g (i+1) * g i * g (i+1))

include hfar in
theorem mv_far (j : ℕ) : ∀ (n p : ℕ), (j + 2 ≤ p ∨ p + n + 1 ≤ j) → g j * mv g p n = mv g p n * g j
  | 0, p, _ => by simp [mv]
  | n+1, p, h => by
    have e : g j * g p = g p * g j := by
      rcases h with h | h
      · exact hfar _ _ h
      · exact (hfar _ _ (by omega)).symm
    rw [mv, ← mul_assoc, mv_far j n (p+1) (by omega), mul_assoc, e, mul_assoc]

include hfar hbr in
theorem mv_nat : ∀ (n p i : ℕ), p ≤ i → i + 1 < p + n → p + n < N →
    mv g p n * g (i+1) = g i * mv g p n
  | 0, p, i, h1, h2, _ => by omega
  | n+1, p, i, h1, h2, h3 => by
    by_cases hi : i = p
    · subst hi
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n-1, by omega⟩
      rw [mv, mv]
      have := mv_far g hfar i n (i+1+1) (by omega)
      rw [← mul_assoc, ← mul_assoc, this]
      simp only [mul_assoc]
      have b := hbr i (by omega)
      simp only [mul_assoc] at b
      rw [← b]
    · rw [mv, mul_assoc, hfar p (i+1) (by omega), ← mul_assoc, mv_nat n (p+1) i (by omega) (by omega) (by omega),
        mul_assoc]

include hfar hbr in
theorem mv_two : ∀ (n p : ℕ), p + n + 1 < N →
    mv g p n * mv g (p+1) n * g p = g (p+n) * (mv g p n * mv g (p+1) n)
  | 0, p, _ => by simp [mv]
  | n+1, p, h => by
    have IH := mv_two n (p+1) (by omega)
    have c := mv_far g hfar p n (p+1+1) (by omega)
    have e : mv g p (n+1) * mv g (p+1) (n+1) = mv g (p+1) n * mv g (p+1+1) n * (g p * g (p+1)) := by
      rw [mv, mv, mul_assoc, ← mul_assoc (g p), c]; simp only [mul_assoc]
    rw [e, mul_assoc, hbr p (by omega), show p + (n+1) = p+1+n by omega, ← mul_assoc, ← mul_assoc, ← mul_assoc, IH]
    simp only [mul_assoc]

include hfar in
theorem bk_far (n j : ℕ) : ∀ (m p : ℕ), j + 2 ≤ p → g j * bk g n p m = bk g n p m * g j
  | 0, p, _ => by simp [bk]
  | m+1, p, h => by
    rw [bk, ← mul_assoc, mv_far g hfar j n p (by omega), mul_assoc, bk_far n j m (p+1) (by omega), mul_assoc]

include hfar hbr in
theorem nat_b (n i : ℕ) (hi : i + 1 < n) : ∀ (m p : ℕ), p + m + n ≤ N →
    g (p+i) * bk g n p m = bk g n p m * g (p+m+i)
  | 0, p, _ => by simp [bk]
  | m+1, p, h => by
    have := nat_b n i hi m (p+1) (by omega)
    rw [bk, mul_assoc, show p + (m+1) + i = p+1+m+i by omega, ← this, ← mul_assoc, ← mul_assoc,
      show p+1+i = p+i+1 by omega, mv_nat g N hfar hbr n p (p+i) (by omega) (by omega) (by omega)]

include hfar hbr in
theorem nat_a (n : ℕ) : ∀ (m p i : ℕ), i + 1 < m → p + m + n ≤ N →
    g (p+n+i) * bk g n p m = bk g n p m * g (p+i)
  | 0, p, i, hi, _ => by omega
  | m+1, p, 0, hi, h => by
    obtain ⟨m, rfl⟩ : ∃ n', m = n' + 1 := ⟨m-1, by omega⟩
    rw [bk, bk]
    have c := bk_far g hfar n p m (p+1+1) (by omega)
    have t := mv_two g N hfar hbr n p (by omega)
    simp only [add_zero]
    calc _ = g (p+n) * (mv g p n * mv g (p+1) n) * bk g n (p+1+1) m := by simp only [mul_assoc]
      _ = _ := by rw [← t]; simp only [mul_assoc]; rw [c]
  | m+1, p, i+1, hi, h => by
    have := nat_a n m (p+1) i (by omega) (by omega)
    rw [bk, ← mul_assoc, mv_far g hfar (p+n+(i+1)) n p (by omega), mul_assoc,
      show p+n+(i+1) = p+1+n+i by omega, this, show p+(i+1) = p+1+i by omega, mul_assoc]

def ev (g g' : ℕ → R) : {n : ℕ} → BraidWord n → ℕ → R
  | _, .nil, _ => 1
  | _, .gen i _, o => g (o+i)
  | _, .invGen i _, o => g' (o+i)
  | _, .comp a b, o => ev g g' a o * ev g g' b o

theorem ev_shift (p o : ℕ) {n : ℕ} (w : BraidWord n) : ev g g' (w.shiftLeft p) o = ev g g' w (o+p) := by
  induction w with
  | nil => simp [BraidWord.shiftLeft, ev]
  | gen i h => simp [BraidWord.shiftLeft, ev, add_assoc]
  | invGen i h => simp [BraidWord.shiftLeft, ev, add_assoc]
  | comp a b ha hb => simp [BraidWord.shiftLeft, ev, ha, hb]

theorem ev_cast {a b : ℕ} (h : a = b) (w : BraidWord a) (o : ℕ) : ev g g' (h ▸ w) o = ev g g' w o := by
  subst h; rfl

theorem ev_mv (o : ℕ) {M : ℕ} : ∀ (n p : ℕ) (h : p + n < M), ev g g' (moveOneAcross p n h) o = mv g (o+p) n
  | 0, p, h => by simp [moveOneAcross, ev, mv]
  | n+1, p, h => by
    rw [moveOneAcross, ev, ev_mv o n (p+1), mv, ev, add_assoc]

theorem ev_bk (n : ℕ) : ∀ (m o : ℕ), ev g g' (blockBraidWord m n) o = bk g n o m
  | 0, o => by rw [blockBraidWord, ev, bk]
  | m+1, o => by
    rw [blockBraidWord, ev, ev_mv, bk]
    congr 1
    refine (ev_cast g g' _ _ o).trans ?_
    rw [ev_shift, ev_bk n m]

variable (h1 : ∀ i, g i * g' i = 1) (h2 : ∀ i, g' i * g i = 1)

include h1 h2 in
theorem flip_inv {i j : ℕ} {x : R} (h : g i * x = x * g j) : g' i * x = x * g' j := by
  calc g' i * x = g' i * (x * g j) * g' j := by rw [mul_assoc, mul_assoc, h1, mul_one]
    _ = x * g' j := by rw [← h, ← mul_assoc, h2, one_mul]

include hfar hbr h1 h2 in
theorem word_b {m n : ℕ} (hN : m + n ≤ N) (w : BraidWord n) :
    ev g g' w 0 * bk g n 0 m = bk g n 0 m * ev g g' w m := by
  induction w with
  | nil => simp [ev]
  | gen i h => simpa [ev] using nat_b g N hfar hbr n i h m 0 (by omega)
  | invGen i h =>
    rw [ev, ev]
    refine flip_inv g g' h1 h2 ?_
    simpa using nat_b g N hfar hbr n i h m 0 (by omega)
  | comp a b ha hb => rw [ev, ev, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

include hfar hbr h1 h2 in
theorem word_a {m n : ℕ} (hN : m + n ≤ N) (w : BraidWord m) :
    ev g g' w n * bk g n 0 m = bk g n 0 m * ev g g' w 0 := by
  induction w with
  | nil => simp [ev]
  | gen i h => simpa [ev] using nat_a g N hfar hbr n m 0 i h (by omega)
  | invGen i h =>
    rw [ev, ev]
    refine flip_inv g g' h1 h2 ?_
    simpa using nat_a g N hfar hbr n m 0 i h (by omega)
  | comp a b ha hb => rw [ev, ev, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
end braid

section rform
variable {k : Type} [Field k] {d : ℕ} (Y : YBOperator k d)

def rho (n : ℕ) (w : BraidWord n) : Mt k d n := Matrix.of (ybWordMat Y n w)

theorem rho_nil (n : ℕ) : rho Y n .nil = 1 := matId_eq
theorem rho_gen (n i : ℕ) (h) : rho Y n (.gen i h) = loc Y.mat i h := rfl
theorem rho_inv (n i : ℕ) (h) : rho Y n (.invGen i h) = loc Y.invMat i h := rfl
theorem rho_comp (n : ℕ) (a b : BraidWord n) : rho Y n (.comp a b) = rho Y n a * rho Y n b :=
  matMul_eq _ _

theorem lft_rho {a b N : ℕ} (h : a + b = N) (w : BraidWord a) :
    tens h (rho Y a w) 1 = ev (G Y.mat N) (G Y.invMat N) w 0 := by
  induction w with
  | nil => rw [rho_nil, tens_one, ev]
  | gen i hi => rw [rho_gen, lft_local h _ i hi (by omega), ev, G, zero_add, dif_pos]
  | invGen i hi => rw [rho_inv, lft_local h _ i hi (by omega), ev, G, zero_add, dif_pos]
  | comp x y hx hy => rw [rho_comp, ev, ← hx, ← hy, tens_mul, mul_one]

theorem rgt_rho {a b N : ℕ} (h : a + b = N) (w : BraidWord b) :
    tens h 1 (rho Y b w) = ev (G Y.mat N) (G Y.invMat N) w a := by
  induction w with
  | nil => rw [rho_nil, tens_one, ev]
  | gen i hi => rw [rho_gen, rgt_local h _ i (a+i) hi rfl (by omega), ev, G, dif_pos]
  | invGen i hi => rw [rho_inv, rgt_local h _ i (a+i) hi rfl (by omega), ev, G, dif_pos]
  | comp x y hx hy => rw [rho_comp, ev, ← hx, ← hy, tens_mul, mul_one]

theorem rho_ev {N : ℕ} (w : BraidWord N) : rho Y N w = ev (G Y.mat N) (G Y.invMat N) w 0 := by
  induction w with
  | nil => rw [rho_nil, ev]
  | gen i hi => rw [rho_gen, ev, G, zero_add, dif_pos hi]
  | invGen i hi => rw [rho_inv, ev, G, zero_add, dif_pos hi]
  | comp x y hx hy => rw [rho_comp, ev, ← hx, ← hy]

def bt (m n : ℕ) (L : Tu d n) (J I : Tu d m) (K : Tu d n) : k :=
  rho Y (m+n) (blockBraidWord m n) ((spl d n m (m+n) (by omega)).symm (L, J)) ((spl d m n (m+n) rfl).symm (I, K))

theorem bt_a (m n : ℕ) (w : BraidWord m) (L : Tu d n) (I J : Tu d m) (K : Tu d n) :
    ∑ P, rho Y m w I P * bt Y m n L P J K = ∑ Q, bt Y m n L I Q K * rho Y m w Q J := by
  have H := word_a (G Y.mat (m+n)) (G Y.invMat (m+n)) (m+n) (G_far _ _) (G_br Y _)
    (G_inv _ _ Y.mul_inv _) (G_inv _ _ Y.inv_mul _) (le_refl (m+n)) w
  rw [← ev_bk _ (G Y.invMat (m+n)), ← rho_ev, ← rgt_rho Y (show n + m = m + n by omega), ← lft_rho Y (rfl : m + n = m+n)] at H
  have H' := congrFun (congrFun H ((spl d n m (m+n) (by omega)).symm (L, I))) ((spl d m n (m+n) rfl).symm (J, K))
  rw [tens_mul_apply, mul_tens_apply] at H'
  simpa [Matrix.one_apply, bt] using H'

theorem bt_b (m n : ℕ) (w : BraidWord n) (L : Tu d n) (I J : Tu d m) (K : Tu d n) :
    ∑ P, rho Y n w L P * bt Y m n P I J K = ∑ Q, bt Y m n L I J Q * rho Y n w Q K := by
  have H := word_b (G Y.mat (m+n)) (G Y.invMat (m+n)) (m+n) (G_far _ _) (G_br Y _)
    (G_inv _ _ Y.mul_inv _) (G_inv _ _ Y.inv_mul _) (le_refl (m+n)) w
  rw [← ev_bk _ (G Y.invMat (m+n)), ← rho_ev, ← lft_rho Y (show n + m = m + n by omega), ← rgt_rho Y (rfl : m + n = m+n)] at H
  have H' := congrFun (congrFun H ((spl d n m (m+n) (by omega)).symm (L, I))) ((spl d m n (m+n) rfl).symm (J, K))
  rw [tens_mul_apply, mul_tens_apply] at H'
  simpa [Matrix.one_apply, bt] using H'

theorem rform_eq (m n : ℕ) (x : MatT k d m) (y : MatT k d n) :
    rawRForm Y m n x y = ∑ J, ∑ I, ∑ L, ∑ K, x J I * y L K * bt Y m n L J I K := by
  unfold rawRForm; simp only [sumTuple_eq]; rfl

theorem rform_eq2 (m n : ℕ) (x : MatT k d m) (y : MatT k d n) :
    rawRForm Y m n x y = ∑ J, ∑ I, x J I * ∑ L, ∑ K, y L K * bt Y m n L J I K := by
  rw [rform_eq]
  simp only [Finset.mul_sum, mul_assoc]

theorem sum4 {α β : Type} [Fintype α] [Fintype β] (F : α → α → β → β → k) :
    ∑ J, ∑ I, ∑ L, ∑ K, F J I L K = ∑ L, ∑ K, ∑ J, ∑ I, F J I L K := by
  have e1 := Fintype.sum_prod_type' (fun J I => ∑ L, ∑ K, F J I L K)
  have e2 := Fintype.sum_prod_type' (fun L K => ∑ J, ∑ I, F J I L K)
  rw [← e1, ← e2]
  have e3 : ∀ p : α × α, ∑ L, ∑ K, F p.1 p.2 L K = ∑ q : β × β, F p.1 p.2 q.1 q.2 :=
    fun p => (Fintype.sum_prod_type' (fun L K => F p.1 p.2 L K)).symm
  have e4 : ∀ q : β × β, ∑ J, ∑ I, F J I q.1 q.2 = ∑ p : α × α, F p.1 p.2 q.1 q.2 :=
    fun q => (Fintype.sum_prod_type' (fun J I => F J I q.1 q.2)).symm
  simp only [e3, e4]
  exact Finset.sum_comm

theorem rform_eq1 (m n : ℕ) (x : MatT k d m) (y : MatT k d n) :
    rawRForm Y m n x y = ∑ L, ∑ K, y L K * ∑ J, ∑ I, x J I * bt Y m n L J I K := by
  rw [rform_eq, sum4]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem dinat_sum (m : ℕ) (w : BraidWord m) (I J : Tu d m) (f : Tu d m → Tu d m → k) :
    ∑ P, ∑ Q, dinatGen Y m w I J P Q * f P Q =
      (∑ P, rho Y m w I P * f P J) - ∑ Q, f I Q * rho Y m w Q J := by
  unfold dinatGen
  simp only [kron_one', sub_mul, Finset.sum_sub_distrib, Matrix.one_apply]
  congr 1
  · simp [rho]
  · simp [rho, mul_comm]

theorem dinat_zero (m : ℕ) (f : Tu d m → Tu d m → k)
    (hf : ∀ w I J, ∑ P, rho Y m w I P * f P J = ∑ Q, f I Q * rho Y m w Q J) (x : MatT k d m)
    (hx : DinatSub Y m x) : ∑ P, ∑ Q, x P Q * f P Q = 0 := by
  induction hx with
  | zero => simp
  | gen w I J => rw [dinat_sum, hf w I J, sub_self]
  | add _ _ h1 h2 => simp only [add_mul, Finset.sum_add_distrib, h1, h2, add_zero]
  | smul a _ h => simp only [mul_assoc, ← Finset.mul_sum, h, mul_zero]

theorem van1 (m n : ℕ) (x y) (hx : DinatSub Y m x) : rawRForm Y m n x y = 0 := by
  rw [rform_eq1]
  refine Finset.sum_eq_zero fun L _ => Finset.sum_eq_zero fun K _ => ?_
  rw [dinat_zero Y m (fun J I => bt Y m n L J I K) (fun w I J => bt_a Y m n w L I J K) x hx, mul_zero]

theorem van2 (m n : ℕ) (x y) (hy : DinatSub Y n y) : rawRForm Y m n x y = 0 := by
  rw [rform_eq2]
  refine Finset.sum_eq_zero fun J _ => Finset.sum_eq_zero fun I _ => ?_
  rw [dinat_zero Y n (fun L K => bt Y m n L J I K) (fun w L K => bt_b Y m n w L J I K) y hy, mul_zero]

theorem rform_unit (m n : ℕ) (J A : Tu d m) (L B : Tu d n) :
    rawRForm Y m n (fun U W => kronecker U J * kronecker W A) (fun U W => kronecker U L * kronecker W B)
     = bt Y m n L J A B := by
  rw [rform_eq2]; simp only [kron_one', Matrix.one_apply, mul_assoc, ← Finset.mul_sum]
  simp

theorem quasi (m n : ℕ) (I J : Tu d m) (K L : Tu d n) :
        coendMk Y (m + n) (fun P Q =>
          sumTuple d m (fun A => sumTuple d n (fun B =>
            rawRForm Y m n
              (fun U W => kronecker U J * kronecker W A)
              (fun U W => kronecker U L * kronecker W B) *
            rawCoendMul
              (fun U W => kronecker U A * kronecker W I)
              (fun U W => kronecker U B * kronecker W K) P Q))) =
        coendMk Y (m + n) (fun P Q =>
          sumTuple d m (fun A => sumTuple d n (fun B =>
            rawRForm Y m n
              (fun U W => kronecker U A * kronecker W I)
              (fun U W => kronecker U B * kronecker W K) *
            rawCoendMul
              (fun U W => kronecker U L * kronecker W B)
              (fun U W => kronecker U J * kronecker W A)
              (tupleSwapLen P) (tupleSwapLen Q)))) := by
  apply Quot.sound
  have e := DinatSub.gen (Y := Y) (blockBraidWord m n) ((spl d n m (m+n) (by omega)).symm (L, J))
    ((spl d m n (m+n) rfl).symm (I, K))
  refine Eq.mp (congrArg _ ?_) e
  funext P Q
  simp only [rform_unit, sumTuple_eq]
  unfold dinatGen
  congr 1
  · have : ∀ A B, rawCoendMul (k := k) (fun U W => kronecker U A * kronecker W I)
              (fun U W => kronecker U B * kronecker W K) P Q =
        (if A = (spl d m n (m+n) rfl P).1 then 1 else 0) * ((if B = (spl d m n (m+n) rfl P).2 then 1 else 0) *
          (if Q = (spl d m n (m+n) rfl).symm (I, K) then 1 else 0)) := by
      intro A B
      have e : (Q = (spl d m n (m+n) rfl).symm (I, K)) ↔ ((spl d m n (m+n) rfl Q).1 = I ∧ (spl d m n (m+n) rfl Q).2 = K) := by
        rw [Equiv.eq_symm_apply, Prod.ext_iff]
      rw [if_congr e rfl rfl]
      show kronecker (spl d m n (m+n) rfl P).1 A * kronecker (spl d m n (m+n) rfl Q).1 I *
        (kronecker (spl d m n (m+n) rfl P).2 B * kronecker (spl d m n (m+n) rfl Q).2 K) = _
      simp only [kron_one', Matrix.one_apply, eq_comm (b := A), eq_comm (b := B), ite_and]
      split_ifs <;> simp
    simp only [this]
    simp only [kron_one', Matrix.one_apply]
    simp [bt, rho]
  · have : ∀ A B, rawCoendMul (k := k) (fun U W => kronecker U L * kronecker W B)
              (fun U W => kronecker U J * kronecker W A) (tupleSwapLen P) (tupleSwapLen Q) =
        (if A = (spl d n m (m+n) (by omega) Q).2 then 1 else 0) * ((if B = (spl d n m (m+n) (by omega) Q).1 then 1 else 0) *
          (if P = (spl d n m (m+n) (by omega)).symm (L, J) then 1 else 0)) := by
      intro A B
      have e : (P = (spl d n m (m+n) (by omega)).symm (L, J)) ↔ ((spl d n m (m+n) (by omega) P).1 = L ∧ (spl d n m (m+n) (by omega) P).2 = J) := by
        rw [Equiv.eq_symm_apply, Prod.ext_iff]
      rw [if_congr e rfl rfl]
      show kronecker (spl d n m (m+n) (by omega) P).1 L * kronecker (spl d n m (m+n) (by omega) Q).1 B *
        (kronecker (spl d n m (m+n) (by omega) P).2 J * kronecker (spl d n m (m+n) (by omega) Q).2 A) = _
      simp only [kron_one', Matrix.one_apply, eq_comm (b := A), eq_comm (b := B), ite_and]
      split_ifs <;> simp
    simp only [this]
    simp only [kron_one', Matrix.one_apply]
    simp [bt, rho]
end rform

section dual
variable {k : Type} [Field k] {d : ℕ} (Y : YBOperator k d) (n : ℕ)

theorem comm_iff (f : MatT k d n) (w : BraidWord n) :
    matMul f (ybWordMat Y n w) = matMul (ybWordMat Y n w) f ↔
    ∀ I J, ∑ P, rho Y n w I P * f P J = ∑ Q, f I Q * rho Y n w Q J := by
  constructor
  · intro h I J
    have := congrFun (congrFun h I) J
    unfold matMul at this
    rw [sumTuple_eq, sumTuple_eq] at this
    exact this.symm
  · intro h
    funext I J
    unfold matMul
    rw [sumTuple_eq, sumTuple_eq]
    exact (h I J).symm

theorem E_ext {Y : YBOperator k d} {n : ℕ} {f g : CentralizerElem Y n} (h : f.mat = g.mat) : f = g := by
  cases f; cases g; cases h; rfl

def unitE (I J : Tu d n) : MatT k d n := fun P Q => kronecker P I * kronecker Q J

theorem eval_eq (α : CoendDual Y n) (x : MatT k d n) :
    α.eval x = ∑ I, ∑ J, x I J * α.eval (unitE n I J) := by
  let l : (Tu d n → Tu d n → k) →ₗ[k] k :=
    { toFun := α.eval, map_add' := α.map_add, map_smul' := α.map_smul }
  have hx : x = ∑ I, ∑ J, x I J • (unitE n I J : Tu d n → Tu d n → k) := by
    funext P Q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unitE, kron_one', Matrix.one_apply]
    simp
  have : l x = ∑ I, ∑ J, x I J • l (unitE n I J) := by
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul]
  exact this

def toC (α : CoendDual Y n) : CentralizerElem Y n where
  mat I J := α.eval (unitE n I J)
  comm w := by
    rw [comm_iff]
    intro I J
    have := α.vanish_dinat _ (DinatSub.gen w I J)
    rw [eval_eq, dinat_sum Y n w I J (fun I J => α.eval (unitE n I J)), sub_eq_zero] at this
    exact this

def ofC (f : CentralizerElem Y n) : CoendDual Y n where
  eval x := sumTuple d n (fun I => sumTuple d n (fun J => x I J * f.mat I J))
  map_add x y := by simp only [sumTuple_eq, add_mul, Finset.sum_add_distrib]
  map_smul a x := by simp only [sumTuple_eq, mul_assoc, Finset.mul_sum]
  vanish_dinat x hx := by
    simp only [sumTuple_eq]
    exact dinat_zero Y n f.mat (fun w => (comm_iff Y n f.mat w).1 (f.comm w)) x hx

theorem D_ext {α β : CoendDual Y n} (h : α.eval = β.eval) : α = β := by
  cases α; cases β; cases h; rfl

theorem part1 : ∃ (toCent : CoendDual Y n → CentralizerElem Y n)
        (ofCent : CentralizerElem Y n → CoendDual Y n),
        (∀ α, ofCent (toCent α) = α) ∧
        (∀ f, toCent (ofCent f) = f) ∧
        (∀ α γ x, coendDualConv α γ x = (ofCent (centMul (toCent α) (toCent γ))).eval x) := by
  refine ⟨toC Y n, ofC Y n, ?_, ?_, ?_⟩
  · intro α
    apply D_ext
    funext x
    rw [eval_eq Y n α x]
    show sumTuple d n _ = _
    simp only [sumTuple_eq]; rfl
  · intro f
    apply E_ext
    funext I J
    show sumTuple d n _ = _
    simp only [sumTuple_eq, unitE, kron_one', Matrix.one_apply]
    simp
  · intro α γ x; rfl
end dual

section mods
variable {k : Type} [Field k]

instance vecZero (V : Vec k) : Zero V.carrier := ⟨V.zero⟩
instance vecAdd (V : Vec k) : Add V.carrier := ⟨V.add⟩
instance vecNeg (V : Vec k) : Neg V.carrier := ⟨V.neg⟩
instance vecGroup (V : Vec k) : AddCommGroup V.carrier where
  add_assoc := V.add_assoc
  zero_add := V.zero_add
  add_zero x := (V.add_comm x V.zero).trans (V.zero_add x)
  add_comm := V.add_comm
  neg_add_cancel x := (V.add_comm _ _).trans (V.add_neg_cancel x)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance vecSMul (V : Vec k) : SMul k V.carrier := ⟨V.smul⟩
instance vecMod (V : Vec k) : Module k V.carrier :=
  Module.ofMinimalAxioms V.smul_add V.add_smul V.mul_smul V.one_smul

theorem sumFinVec_eq (V : Vec k) : ∀ (m : ℕ) (f : Fin m → V.carrier), sumFinVec V m f = ∑ i, f i
  | 0, f => by rw [Fin.sum_univ_zero]; rfl
  | m+1, f => by rw [sumFinVec, sumFinVec_eq V m, Fin.sum_univ_castSucc]; rfl

theorem sumTupleVec_eq (V : Vec k) (d : ℕ) :
    ∀ (n : ℕ) (f : (Fin n → Fin d) → V.carrier), sumTupleVec V d n f = ∑ t, f t
  | 0, f => by
      rw [sumTupleVec, Fintype.sum_unique]; exact congrArg f (Subsingleton.elim _ _)
  | n+1, f => by
      rw [sumTupleVec, sumFinVec_eq]
      simp only [sumTupleVec_eq V d n]
      rw [← Fintype.sum_prod_type' (fun a t => f (tupleCons a t))]
      exact Fintype.sum_equiv (Fin.consEquiv (fun _ => Fin d)) _ _ (fun x => rfl)

theorem foldl_eq (V : Vec k) : ∀ (r : ℕ) (f : Fin r → V.carrier),
    Fin.foldl r (fun acc i => V.add acc (f i)) V.zero = ∑ i, f i
  | 0, f => by rw [Fin.sum_univ_zero, Fin.foldl_zero]; rfl
  | r+1, f => by
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, foldl_eq V r (fun i => f i.castSucc)]; rfl

theorem fd_of (V : Vec k) [Module.Finite k V.carrier] : IsFiniteDim V := by
  let b := Module.finBasis k V.carrier
  refine ⟨_, b, fun x i => b.repr x i, ?_, ?_⟩
  · intro x
    exact (b.sum_repr x).symm.trans (foldl_eq V _ (fun i => b.repr x i • b i)).symm
  · intro c i
    have e := foldl_eq V _ (fun i => c i • b i)
    refine (congrArg (fun z => b.repr z i) e).trans ?_
    show b.repr (∑ i, c i • b i) i = c i
    rw [b.repr_sum_self]

variable {d : ℕ} (Y : YBOperator k d) (n : ℕ)

def AA : Subalgebra k (Mt k d n) := Subalgebra.centralizer k (Set.range (rho Y n))

variable {Y n}
def toE (a : AA Y n) : CentralizerElem Y n where
  mat := a.1
  comm w := by
    have h := (Subalgebra.mem_centralizer_iff k).1 a.2 _ ⟨w, rfl⟩
    apply Matrix.of.injective
    exact (matMul_eq a.1 _).trans (h.symm.trans (matMul_eq _ a.1).symm)

def ofE (f : CentralizerElem Y n) : AA Y n := ⟨Matrix.of f.mat, by
  refine (Subalgebra.mem_centralizer_iff k).2 ?_
  rintro _ ⟨w, rfl⟩
  have := congrArg Matrix.of (f.comm w)
  rw [matMul_eq, matMul_eq] at this
  exact this.symm⟩

theorem toE_ofE (f : CentralizerElem Y n) : toE (ofE f) = f := rfl
theorem toE_mul (a b : AA Y n) : toE (a * b) = centMul (toE a) (toE b) :=
  E_ext (Matrix.of.injective (matMul_eq _ _)).symm
theorem toE_add (a b : AA Y n) : toE (a + b) = centAdd (toE a) (toE b) := E_ext rfl
theorem toE_one : toE (1 : AA Y n) = centOne :=
  E_ext (Matrix.of.injective matId_eq).symm
theorem toE_smul (c : k) (a : AA Y n) : toE (c • a) = centSmul c (toE a) := E_ext rfl
theorem ofE_mul (f g : CentralizerElem Y n) : ofE (centMul f g) = ofE f * ofE g := Subtype.ext (matMul_eq _ _)
theorem ofE_one : ofE (centOne : CentralizerElem Y n) = 1 := Subtype.ext matId_eq
theorem ofE_add (f g : CentralizerElem Y n) : ofE (centAdd f g) = ofE f + ofE g := rfl
theorem ofE_smul (c : k) (f : CentralizerElem Y n) : ofE (centSmul c f) = c • ofE f := rfl

instance cSMul (M : CentMod Y n) : SMul (AA Y n) M.space.carrier := ⟨fun a x => M.act (toE a) x⟩
instance cMod (M : CentMod Y n) : Module (AA Y n) M.space.carrier :=
  Module.ofMinimalAxioms (fun a x y => M.act_add_vec _ _ _)
    (fun a b x => (congrArg (fun e => M.act e x) (toE_add a b)).trans (M.act_add_elem _ _ _))
    (fun a b x => (congrArg (fun e => M.act e x) (toE_mul a b)).trans (M.act_mul _ _ _))
    (fun x => (congrArg (fun e => M.act e x) toE_one).trans (M.act_one _))

instance cTower (M : CentMod Y n) : IsScalarTower k (AA Y n) M.space.carrier :=
  ⟨fun c a x => (congrArg (fun e => M.act e x) (toE_smul c a)).trans (M.act_smul_elem _ _ _)⟩

def homOf {M N : CentMod Y n} (f : M.space.carrier →ₗ[AA Y n] N.space.carrier) : CentModHom M N where
  toLin := { toFun := f, map_add := f.map_add, map_smul := fun a x => LinearMap.map_smul_of_tower f a x }
  map_act g x := f.map_smul (ofE g) x

def linOf {M N : CentMod Y n} (h : CentModHom M N) : M.space.carrier →ₗ[AA Y n] N.space.carrier where
  toFun := h.toLin.toFun
  map_add' := h.toLin.map_add
  map_smul' a x := h.map_act (toE a) x

def linK {M N : CentMod Y n} (h : CentModHom M N) : M.space.carrier →ₗ[k] N.space.carrier where
  toFun := h.toLin.toFun
  map_add' := h.toLin.map_add
  map_smul' := h.toLin.map_smul

section X
variable {X : Type} [AddCommGroup X] [Module (AA Y n) X]
theorem x1 (x : X) : algebraMap k (AA Y n) 1 • x = x := by rw [map_one, one_smul]
theorem x2 (a b : k) (x : X) : algebraMap k (AA Y n) (a * b) • x =
    algebraMap k (AA Y n) a • (algebraMap k (AA Y n) b • x) := by rw [map_mul, mul_smul]
theorem x3 (a b : k) (x : X) : algebraMap k (AA Y n) (a + b) • x =
    algebraMap k (AA Y n) a • x + algebraMap k (AA Y n) b • x := by rw [map_add, add_smul]
theorem x4 (f : CentralizerElem Y n) (a : k) (x : X) :
    ofE f • (algebraMap k (AA Y n) a • x) = algebraMap k (AA Y n) a • (ofE f • x) := by
  rw [← mul_smul, ← mul_smul, Algebra.commutes]
theorem x5 (f g : CentralizerElem Y n) (x : X) : ofE (centAdd f g) • x = ofE f • x + ofE g • x := by
  rw [ofE_add, add_smul]
theorem x6 (a : k) (f : CentralizerElem Y n) (x : X) :
    ofE (centSmul a f) • x = algebraMap k (AA Y n) a • (ofE f • x) := by
  rw [ofE_smul, Algebra.smul_def, mul_smul]
theorem x7 (x : X) : ofE (centOne : CentralizerElem Y n) • x = x := by rw [ofE_one, one_smul]
theorem x8 (f g : CentralizerElem Y n) (x : X) : ofE (centMul f g) • x = ofE f • (ofE g • x) := by
  rw [ofE_mul, mul_smul]
theorem x9 (a : AA Y n) (x y : X) : a • (x + y) = a • x + a • y := smul_add _ _ _
end X

def ofMod (X : Type) [AddCommGroup X] [Module (AA Y n) X] : CentMod Y n where
  space := {
    carrier := X
    zero := 0
    add := fun x y => x + y
    neg := fun x => -x
    smul := fun c x => algebraMap k (AA Y n) c • x
    add_assoc := add_assoc
    zero_add := zero_add
    add_comm := add_comm
    add_neg_cancel := add_neg_cancel
    one_smul := x1 (X := X)
    mul_smul := x2 (X := X)
    smul_add := fun a => x9 (X := X) (algebraMap k (AA Y n) a)
    add_smul := x3 (X := X) }
  act := fun f => (fun x : X => ofE f • x)
  act_add_vec := fun f => x9 (X := X) (ofE f)
  act_smul_vec := x4 (X := X)
  act_add_elem := x5 (X := X)
  act_smul_elem := x6 (X := X)
  act_one := x7 (X := X)
  act_mul := x8 (X := X)

def homFrom {X : Type} [AddCommGroup X] [Module (AA Y n) X] {N : CentMod Y n}
    (f : X →ₗ[AA Y n] N.space.carrier) : CentModHom (ofMod X) N where
  toLin := { toFun := f, map_add := f.map_add, map_smul := fun a x => by
              refine (f.map_smul (algebraMap k (AA Y n) a) x).trans ?_
              exact algebraMap_smul (AA Y n) a (f x) }
  map_act g x := f.map_smul (ofE g) x

theorem taut_smul (a : AA Y n) (v : (tautMod Y n).space.carrier) (I : Tu d n) :
    (a • v : (tautMod Y n).space.carrier) I = ∑ J, a.1 I J * v J := sumTuple_eq _ _ _

theorem arb_smul (Λ : Type) (a : AA Y n) (v : (arbDirectSumMod (tautMod Y n) Λ).space.carrier) (l : Λ) (I : Tu d n) :
    (a • v : (arbDirectSumMod (tautMod Y n) Λ).space.carrier) l I = ∑ J, a.1 I J * v l J := sumTuple_eq _ _ _

def incL {ι Λ : Type} (e : Λ → ι × Tu d n) :
    (ι →₀ AA Y n) →ₗ[AA Y n] (arbDirectSumMod (tautMod Y n) Λ).space.carrier where
  toFun x := fun l I => (x (e l).1).1 I (e l).2
  map_add' x y := rfl
  map_smul' a x := by
    funext l I
    refine Eq.trans ?_ (arb_smul Λ a _ l I).symm
    show (a.1 * (x (e l).1).1) I (e l).2 = _
    rw [Matrix.mul_apply]

theorem subq (M : CentMod Y n) (ι Λ : Type) (b : ι → M.space.carrier) (e : Λ → ι × Tu d n)
    (he : Function.Surjective e) (hb : Function.Surjective (Finsupp.linearCombination (AA Y n) b)) :
    IsSubquotient M (arbDirectSumMod (tautMod Y n) Λ) := by
  refine ⟨ofMod (ι →₀ AA Y n), homFrom (X := ι →₀ AA Y n) (incL e),
    homFrom (X := ι →₀ AA Y n) (Finsupp.linearCombination (AA Y n) b), ?_, hb⟩
  intro (x : ι →₀ AA Y n) (y : ι →₀ AA Y n) hxy
  refine Finsupp.ext fun i => Subtype.ext ?_
  ext I J
  obtain ⟨l, hl⟩ := he (i, J)
  have : (x (e l).1).1 I (e l).2 = (y (e l).1).1 I (e l).2 := congrFun (congrFun hxy l) I
  rw [hl] at this
  exact this

theorem part3a (M : CentMod Y n) (h : IsFiniteDim M.space) :
    ∃ r : ℕ, IsSubquotient M (directSumMod (tautMod Y n) r) := by
  obtain ⟨s, b, c, h1, -⟩ := h
  refine ⟨Fintype.card (Fin s × Tu d n), subq M (Fin s) (Fin (Fintype.card (Fin s × Tu d n))) b
    (Fintype.equivFin (Fin s × Tu d n)).symm (Equiv.surjective _) ?_⟩
  intro x
  refine ⟨∑ i, Finsupp.single i (algebraMap k (AA Y n) (c x i)), ?_⟩
  rw [map_sum]
  simp only [Finsupp.linearCombination_single]
  refine Eq.trans ?_ (h1 x).symm
  refine Eq.trans ?_ (foldl_eq M.space s (fun i => c x i • b i)).symm
  exact Finset.sum_congr rfl fun i _ => algebraMap_smul (AA Y n) (c x i) (b i)

theorem part3b (M : CentMod Y n) : ∃ Λ : Type, IsSubquotient M (arbDirectSumMod (tautMod Y n) Λ) := by
  refine ⟨M.space.carrier × Tu d n, subq M M.space.carrier _ id id Function.surjective_id ?_⟩
  intro x
  exact ⟨Finsupp.single x 1, by rw [Finsupp.linearCombination_single, one_smul]; rfl⟩

theorem finP (r : ℕ) : Module.Finite k (directSumMod (tautMod Y n) r).space.carrier :=
  Module.Finite.of_injective
    ({ toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      (directSumMod (tautMod Y n) r).space.carrier →ₗ[k] (Fin r → Tu d n → k)) (fun _ _ h => h)

theorem finT : Module.Finite k (tautMod Y n).space.carrier :=
  Module.Finite.of_injective
    ({ toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      (tautMod Y n).space.carrier →ₗ[k] (Tu d n → k)) (fun _ _ h => h)

theorem part4 (hs : IsSemisimpleCent Y n) (M : CentMod Y n) (h : IsFiniteDim M.space) :
    ∃ r : ℕ, IsDirectSummand M (directSumMod (tautMod Y n) r) := by
  obtain ⟨r, S, inc, proj, hi, hp⟩ := part3a M h
  haveI := finP (Y := Y) (n := n) r
  haveI : Module.Finite k S.space.carrier := Module.Finite.of_injective (linK inc) hi
  obtain ⟨ret, hret⟩ := hs.1 S _ (fd_of _) inc hi
  obtain ⟨sec, hsec⟩ := hs.2 S M (fd_of _) proj hp
  refine ⟨r, homOf ((linOf inc).comp (linOf sec)), homOf ((linOf proj).comp (linOf ret)), fun x => ?_⟩
  show proj.toLin.toFun (ret.toLin.toFun (inc.toLin.toFun (sec.toLin.toFun x))) = x
  rw [hret, hsec]

theorem ss_of (h : IsSemisimpleRing (AA Y n)) : IsSemisimpleCent Y n := by
  constructor
  · intro S P _ inc hi
    have hi' : Function.Injective (linOf inc) := hi
    have hM : IsSemisimpleModule (AA Y n) P.space.carrier := inferInstance
    obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property (R := AA Y n) (M := P.space.carrier)
      (N := S.space.carrier) (P := S.space.carrier) (linOf inc) hi' LinearMap.id
    exact ⟨homOf r, fun s => LinearMap.congr_fun hr s⟩
  · intro S M _ proj hp
    obtain ⟨r, hr⟩ := IsSemisimpleModule.lifting_property (linOf proj) hp LinearMap.id
    exact ⟨homOf r, fun s => LinearMap.congr_fun hr s⟩

def coL (M : RightComod Y n) (I J : Tu d n) : M.space.carrier →ₗ[k] M.space.carrier where
  toFun m := M.coact m I J
  map_add' x y := M.coact_add x y I J
  map_smul' a x := M.coact_smul a x I J

def actL (M : RightComod Y n) (f : MatT k d n) : M.space.carrier →ₗ[k] M.space.carrier :=
  ∑ I, ∑ J, f I J • coL M I J

theorem actL_eq (M : RightComod Y n) (f : MatT k d n) (m : M.space.carrier) :
    sumTupleVec M.space d n (fun I => sumTupleVec M.space d n (fun J =>
              M.space.smul (f I J) (M.coact m I J))) = actL M f m := by
  simp only [sumTupleVec_eq, actL, LinearMap.sum_apply, LinearMap.smul_apply]; rfl

def ofCo (M : RightComod Y n) : CentMod Y n where
  space := M.space
  act f m := sumTupleVec M.space d n (fun I => sumTupleVec M.space d n (fun J =>
              M.space.smul (f.mat I J) (M.coact m I J)))
  act_add_vec f x y := by simp only [actL_eq]; exact (actL M f.mat).map_add x y
  act_smul_vec f a x := by simp only [actL_eq]; exact (actL M f.mat).map_smul a x
  act_add_elem f g x := by
    simp only [actL_eq]
    show actL M (fun I J => f.mat I J + g.mat I J) x = actL M f.mat x + actL M g.mat x
    simp only [actL, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
  act_smul_elem a f x := by
    simp only [actL_eq]
    show actL M (fun I J => a * f.mat I J) x = a • actL M f.mat x
    simp only [actL, LinearMap.sum_apply, LinearMap.smul_apply, mul_smul, Finset.smul_sum]
  act_one x := by
    simp only [actL_eq]
    refine Eq.trans ?_ (M.counit x)
    show actL M (fun I J => kronecker I J) x = _
    simp only [sumTupleVec_eq, actL, LinearMap.sum_apply, LinearMap.smul_apply, kron_one', Matrix.one_apply]
    simp; rfl
  act_mul f g x := by
    refine (M.coassoc f g x).symm.trans ?_
    simp only [actL_eq]
    simp only [sumTupleVec_eq]
    show ∑ I, ∑ J, f.mat I J • (∑ P, ∑ Q, g.mat P Q • coL M I J (coL M P Q x)) = _
    have e : ∀ z, actL M f.mat z = ∑ I, ∑ J, f.mat I J • coL M I J z := by
      intro z; simp only [actL, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [e]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    simp only [actL, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]

theorem part2b (M : CentMod Y n) : ∃ (C : RightComod Y n) (h : M.space = C.space),
          ∀ (f : CentralizerElem Y n) (m : M.space.carrier),
            sumTupleVec C.space d n (fun I => sumTupleVec C.space d n (fun J =>
              C.space.smul (f.mat I J) (C.coact (h ▸ m) I J))) =
            h ▸ M.act f m := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (AA Y n).val.toLinearMap
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hp : ∀ a : AA Y n, π a.1 = a := fun a => LinearMap.congr_fun hπ a
  have key : ∀ (f : CentralizerElem Y n) (m : M.space.carrier),
      ∑ I, ∑ J, f.mat I J • (π (Matrix.single I J 1) • m) = ofE f • m := by
    intro f m
    have e : (ofE f) = ∑ I, ∑ J, f.mat I J • π (Matrix.single I J 1) := by
      conv_lhs => rw [← hp (ofE f), Matrix.matrix_eq_sum_single (ofE f).1]
      simp only [map_sum, ← map_smul]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
      rw [Matrix.smul_single, smul_eq_mul, mul_one]; rfl
    rw [e]
    simp only [Finset.sum_smul, smul_assoc]
  let C : RightComod Y n :=
    { space := M.space
      coact := fun m I J => π (Matrix.single I J 1) • m
      coact_add := fun a b I J => smul_add _ _ _
      coact_smul := fun a m I J => M.act_smul_vec _ _ _
      counit := fun m => by
        rw [sumTupleVec_eq, ← Finset.sum_smul, ← map_sum]
        have : ∑ I : Tu d n, (Matrix.single I I 1 : Mt k d n) = 1 := by
          ext P Q; simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, ite_and]
        rw [this]
        have h1 := hp 1
        rw [show π 1 = 1 from h1, one_smul]
      coassoc := fun f g m => by
        simp only [sumTupleVec_eq]
        refine Eq.trans ?_ (key (centMul f g) m).symm
        rw [ofE_mul, mul_smul, ← key f, ← key g]
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
        refine congrArg (fun z : M.space.carrier => f.mat I J • z) ?_
        simp only [Finset.smul_sum]
        refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
        exact (M.act_smul_vec _ _ _).symm }
  refine ⟨C, rfl, fun f m => ?_⟩
  simp only [sumTupleVec_eq]
  exact key f m
end mods

section swap
variable {k : Type} [Field k]

def sw : Tu 2 2 ≃ Tu 2 2 where
  toFun I := t2 (I 1) (I 0)
  invFun I := t2 (I 1) (I 0)
  left_inv I := (t2_eta I).symm
  right_inv I := (t2_eta I).symm

theorem sw_sw (I : Tu 2 2) : sw (sw I) = I := sw.left_inv I

theorem loc_sw (I J : Tu 2 2) (h : 0 + 1 < 2) : loc (swapYB k).mat 0 h I J = if J = sw I then 1 else 0 := by
  rw [t2_eta I, t2_eta J, loc2]
  show kronecker (I 0) (J 1) * kronecker (I 1) (J 0) = _
  have e : (t2 (J 0) (J 1) = sw (t2 (I 0) (I 1))) ↔ (I 0 = J 1 ∧ I 1 = J 0) := by
    constructor
    · intro h; exact ⟨(congrFun h 1).symm, (congrFun h 0).symm⟩
    · rintro ⟨h1, h2⟩; show t2 (J 0) (J 1) = t2 (I 1) (I 0); rw [h1, h2]
  rw [if_congr e rfl rfl, ite_and]
  unfold kronecker; split_ifs <;> simp

theorem eq_sw (I J : Tu 2 2) : (J = sw I) ↔ (I = sw J) := by
  constructor
  · rintro rfl; exact (sw_sw I).symm
  · rintro rfl; exact (sw_sw J).symm

theorem loc_mul (X : Mt k 2 2) (h : 0 + 1 < 2) (I J) : (loc (swapYB k).mat 0 h * X) I J = X (sw I) J := by
  rw [Matrix.mul_apply]; simp [loc_sw]

theorem mul_loc (X : Mt k 2 2) (h : 0 + 1 < 2) (I J) : (X * loc (swapYB k).mat 0 h) I J = X I (sw J) := by
  rw [Matrix.mul_apply]; simp [loc_sw, eq_sw _ J]

theorem memA (X : Mt k 2 2) : X ∈ AA (swapYB k) 2 ↔ ∀ I J, X (sw I) J = X I (sw J) := by
  rw [AA, Subalgebra.mem_centralizer_iff]
  constructor
  · intro H I J
    have := congrFun (congrFun (H _ ⟨.gen 0 (by omega), rfl⟩) I) J
    rw [rho_gen, loc_mul, mul_loc] at this
    exact this
  · intro H
    have H0 : ∀ h, loc (swapYB k).mat 0 h * X = X * loc (swapYB k).mat 0 h := by
      intro h; ext I J; rw [loc_mul, mul_loc, H]
    rintro _ ⟨w, rfl⟩
    induction w with
    | nil => rw [rho_nil, one_mul, mul_one]
    | gen i hi => obtain rfl : i = 0 := by omega
                  exact H0 _
    | invGen i hi => obtain rfl : i = 0 := by omega
                     exact H0 _
    | comp a b ha hb => rw [rho_comp, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

def ff : Module.End k (Tu 2 2 → k) := LinearMap.funLeft k k sw

theorem ff_single (J : Tu 2 2) : ff (Pi.single J (1:k)) = Pi.single (sw J) 1 := by
  funext I
  show (Pi.single J (1:k) : Tu 2 2 → k) (sw I) = _
  rw [Pi.single_apply, Pi.single_apply]
  refine if_congr ?_ rfl rfl
  rw [eq_comm, eq_sw]

noncomputable def th :Module.End (Polynomial k) (Module.AEval' (ff (k := k))) →+* Mt k 2 2 where
  toFun φ := LinearMap.toMatrix' ((Module.AEval'.of ff).symm.toLinearMap ∘ₗ (φ.restrictScalars k) ∘ₗ (Module.AEval'.of ff).toLinearMap)
  map_one' := by
    rw [← LinearMap.toMatrix'_id]; congr 1
  map_mul' φ ψ := by
    rw [← LinearMap.toMatrix'_comp]; congr 1
  map_zero' := by
    rw [← map_zero LinearMap.toMatrix']; congr 1
  map_add' φ ψ := by
    rw [← map_add]; congr 1

theorem tm (f : (Tu 2 2 → k) →ₗ[k] (Tu 2 2 → k)) (I J : Tu 2 2) :
    LinearMap.toMatrix' f I J = f (Pi.single J 1) I := by
  rw [LinearMap.toMatrix'_apply]

theorem th_mem (φ) : th φ ∈ AA (swapYB k) 2 := by
  rw [memA]
  intro I J
  show LinearMap.toMatrix' _ _ _ = LinearMap.toMatrix' _ _ _
  rw [tm, tm, ← ff_single]
  show ff ((Module.AEval'.of ff).symm (φ ((Module.AEval'.of ff) (Pi.single J 1)))) I =
    (Module.AEval'.of ff).symm (φ ((Module.AEval'.of ff) (ff (Pi.single J 1)))) I
  refine congrFun ?_ I
  rw [← Module.AEval'.X_smul_of, map_smul]
  apply (Module.AEval'.of ff).injective
  rw [← Module.AEval'.X_smul_of, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem ssA (h2 : (1 + 1 : k) ≠ 0) : IsSemisimpleRing (AA (swapYB k) 2) := by
  have hs : (ff (k := k)).IsSemisimple := by
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := Polynomial.X ^ 2 - Polynomial.C 1) ?_ ?_
    · refine (Polynomial.separable_X_pow_sub_C (1:k) (n := 2) ?_ one_ne_zero).squarefree
      rw [Nat.cast_ofNat, ← one_add_one_eq_two]; exact h2
    · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, sub_eq_zero, pow_two]
      refine LinearMap.ext fun v => funext fun I => ?_
      show v (sw (sw I)) = v I
      rw [sw_sw]
  haveI : IsSemisimpleModule (Polynomial k) (Module.AEval' (ff (k := k))) := hs
  haveI := IsSemisimpleRing.moduleEnd (Polynomial k) (Module.AEval' (ff (k := k)))
  refine @RingHom.isSemisimpleRing_of_surjective (Module.End (Polynomial k) (Module.AEval' (ff (k := k))))
    (AA (swapYB k) 2) _ _ (th.codRestrict (AA (swapYB k) 2) th_mem) ?_ _
  rintro ⟨a, ha⟩
  rw [memA] at ha
  have hc : ∀ v, Matrix.toLin' a (ff v) = ff (Matrix.toLin' a v) := by
    intro v; funext I
    show ∑ J, a I J * ff v J = ∑ J, a (sw I) J * v J
    rw [← Equiv.sum_comp sw]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [← ha]
    show _ * v (sw (sw J)) = _
    rw [sw_sw]
  refine ⟨LinearMap.ofAEval ff ((Module.AEval'.of ff).toLinearMap ∘ₗ Matrix.toLin' a) ?_, Subtype.ext ?_⟩
  · intro m
    show Module.AEval'.of ff (Matrix.toLin' a (ff m)) = Polynomial.X • Module.AEval'.of ff (Matrix.toLin' a m)
    rw [Module.AEval'.X_smul_of, hc]
  · show LinearMap.toMatrix' _ = a
    refine Eq.trans ?_ (LinearMap.toMatrix'_toLin' a)
    congr 1

theorem one_add_F2 (x y : F2) : (x + y) + (y + x) = 0 := by cases x <;> cases y <;> rfl

abbrev TT := tautMod (swapYB F2) 2

def Nl : (TT).space.carrier →ₗ[AA (swapYB F2) 2] (TT).space.carrier where
  toFun v := fun I => v I + v (sw I)
  map_add' x y := by funext I; exact add_add_add_comm (x I) (y I) (x (sw I)) (y (sw I))
  map_smul' a v := by
    funext I
    refine Eq.trans (congrArg₂ (fun s t : F2 => s + t) (taut_smul a v I) (taut_smul a v (sw I))) ?_
    refine Eq.trans ?_ (taut_smul a _ I).symm
    rw [← Equiv.sum_comp sw (fun J => a.1 (sw I) J * v J), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [(memA a.1).1 a.2, sw_sw, ← mul_add]

def mk (X : Mt F2 2 2) (h : ∀ I J, X (sw I) J = X I (sw J)) : AA (swapYB F2) 2 := ⟨X, (memA X).2 h⟩

def sA : AA (swapYB F2) 2 := mk (Matrix.of fun I J => if J = sw I then 1 else 0) (by
  intro I J
  show (if J = sw (sw I) then (1:F2) else 0) = if sw J = sw I then 1 else 0
  rw [sw_sw]; exact if_congr sw.injective.eq_iff.symm rfl rfl)

def pA : AA (swapYB F2) 2 := mk (Matrix.of fun I J => if I 0 ≠ I 1 ∧ J = I then 1 else 0) (by
  intro I J
  show (if I 1 ≠ I 0 ∧ J = sw I then (1:F2) else 0) = if I 0 ≠ I 1 ∧ sw J = I then 1 else 0
  refine if_congr ?_ rfl rfl
  rw [eq_sw, eq_comm (a := sw J), ne_comm])

theorem sA_act (v : (TT).space.carrier) (I) : (sA • v : (TT).space.carrier) I = v (sw I) := by
  rw [taut_smul]
  show ∑ J, (if J = sw I then (1:F2) else 0) * v J = _
  refine (Finset.sum_eq_single (sw I) ?_ ?_).trans ?_
  · intro b _ hb; rw [if_neg hb, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_pos rfl, one_mul]

theorem pA_act (v : (TT).space.carrier) (I) : (pA • v : (TT).space.carrier) I = if I 0 ≠ I 1 then v I else 0 := by
  rw [taut_smul]
  show ∑ J, (if I 0 ≠ I 1 ∧ J = I then (1:F2) else 0) * v J = _
  by_cases h : I 0 ≠ I 1
  · rw [if_pos h]
    refine (Finset.sum_eq_single I ?_ ?_).trans ?_
    · intro b _ hb; rw [if_neg (fun h' => hb h'.2), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_pos ⟨h, rfl⟩, one_mul]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun b _ => by rw [if_neg (fun h' => h h'.1), zero_mul]

theorem nA_act (v : (TT).space.carrier) : ((1 + sA : AA (swapYB F2) 2) • v : (TT).space.carrier) = Nl v := by
  rw [add_smul, one_smul]
  funext I
  exact congrArg (fun t : F2 => v I + t) (sA_act v I)

abbrev W0 : CentMod (swapYB F2) 2 := ofMod (LinearMap.range Nl)

def w0v : (TT).space.carrier := fun I => if I = t2 0 1 then (1:F2) else 0

theorem swt : sw (t2 0 1) = t2 1 0 := rfl

theorem part5 : ∃ (W₀ : CentMod (swapYB F2) 2),
      IsFiniteDim W₀.space ∧
      IsSubquotient W₀ (tautMod (swapYB F2) 2) ∧
      ∀ r : Nat, ¬ IsDirectSummand W₀ (directSumMod (tautMod (swapYB F2) 2) r) := by
  have hinj : Function.Injective (homFrom (X := ↥(LinearMap.range Nl)) (N := TT) (LinearMap.range Nl).subtype).toLin.toFun :=
    Subtype.val_injective
  refine ⟨W0, ?_, ?_, ?_⟩
  · haveI := finT (Y := swapYB F2) (n := 2)
    haveI : Module.Finite F2 W0.space.carrier := Module.Finite.of_injective
      (linK (homFrom (X := ↥(LinearMap.range Nl)) (N := TT) (LinearMap.range Nl).subtype)) hinj
    exact fd_of _
  · exact ⟨W0, homFrom (X := ↥(LinearMap.range Nl)) (LinearMap.range Nl).subtype, homOf LinearMap.id, hinj, Function.surjective_id⟩
  · rintro r ⟨inc, ret, H⟩
    let w : LinearMap.range Nl := ⟨Nl w0v, ⟨w0v, rfl⟩⟩
    have n01 : t2 (0 : Fin 2) 1 ≠ t2 1 0 := fun h => absurd (congrFun h 0) (by decide)
    have hs : sA • w = w := by
      apply Subtype.ext; funext I
      refine (sA_act _ I).trans ?_
      show w0v (sw I) + w0v (sw (sw I)) = w0v I + w0v (sw I)
      rw [sw_sw, add_comm]
    have hp : pA • w = w := by
      apply Subtype.ext; funext I
      refine (pA_act _ I).trans ?_
      by_cases h : I 0 ≠ I 1
      · rw [if_pos h]
      · rw [if_neg h]
        show (0:F2) = (if I = t2 0 1 then (1:F2) else 0) + (if sw I = t2 0 1 then (1:F2) else 0)
        rw [if_neg, if_neg, add_zero]
        · intro e; apply h; have e0 := congrFun e 0; have e1 := congrFun e 1
          intro h'
          have : (0 : Fin 2) = 1 := e0.symm.trans (h'.symm.trans e1)
          exact absurd this (by decide)
        · intro e; apply h; rw [e]; decide
    let y : Fin r → Tu 2 2 → F2 := inc.toLin.toFun w
    have ys : ∀ i I, y i (sw I) = y i I := by
      intro i I
      have h1 := inc.map_act (toE sA) w
      have h2 : inc.toLin.toFun (W0.act (toE sA) w) = inc.toLin.toFun w := congrArg _ hs
      rw [h2] at h1
      exact ((sA_act (y i) I).symm.trans (congrFun (congrFun h1 i) I).symm)
    have yp : ∀ i I, (if I 0 ≠ I 1 then y i I else 0) = y i I := by
      intro i I
      have h1 := inc.map_act (toE pA) w
      have h2 : inc.toLin.toFun (W0.act (toE pA) w) = inc.toLin.toFun w := congrArg _ hp
      rw [h2] at h1
      exact ((pA_act (y i) I).symm.trans (congrFun (congrFun h1 i) I).symm)
    let u : Fin r → Tu 2 2 → F2 := fun i I => if I = t2 0 1 then y i (t2 0 1) else 0
    have yu : (inc.toLin.toFun w) = (directSumMod TT r).act (toE (1 + sA)) u := by
      funext i
      refine Eq.trans ?_ (nA_act (u i)).symm
      funext I
      show y i I = (if I = t2 0 1 then y i (t2 0 1) else 0) + (if sw I = t2 0 1 then y i (t2 0 1) else 0)
      by_cases h1 : I = t2 0 1
      · rw [if_pos h1, if_neg, add_zero, h1]
        rw [h1, swt]; exact n01.symm
      · rw [if_neg h1, zero_add]
        by_cases h2 : sw I = t2 0 1
        · rw [if_pos h2, ← h2, ys]
        · rw [if_neg h2, ← yp, if_neg]
          intro h3
          have : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
          rcases this _ _ h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
          · apply h1; rw [t2_eta I, h4, h5]
          · apply h2; show t2 (I 1) (I 0) = _; rw [h4, h5]
    have hw0 := (ret.map_act (toE (1 + sA)) u).symm.trans ((congrArg ret.toLin.toFun yu).symm.trans (H w))
    suffices hz : ∀ z : LinearMap.range Nl, W0.act (toE (1 + sA)) z = w → False from hz _ hw0
    rintro ⟨_, q, rfl⟩ hw
    have e1 : ((1 + sA : AA (swapYB F2) 2) • (Nl q) : (TT).space.carrier) = Nl w0v := congrArg Subtype.val hw
    rw [nA_act] at e1
    have e2 := congrFun e1 (t2 0 1)
    have e3 : (q (t2 0 1) + q (sw (t2 0 1))) + (q (sw (t2 0 1)) + q (sw (sw (t2 0 1)))) =
      (if t2 0 1 = t2 0 1 then (1:F2) else 0) + (if sw (t2 0 1) = t2 0 1 then (1:F2) else 0) := e2
    rw [sw_sw, one_add_F2, if_pos rfl, swt, if_neg n01.symm, add_zero] at e3
    exact zero_ne_one e3
end swap
end Pf340004

theorem OMA.solution : type_of% @OMA.S_mo_340004.main := by
  refine ⟨fun k _ d Y n => Pf340004.part1 Y n,
    fun k _ d Y m n => ⟨Pf340004.van1 Y m n, Pf340004.van2 Y m n, Pf340004.quasi Y m n⟩,
    fun k _ d Y n => ⟨fun M => ⟨Pf340004.ofCo M, rfl, fun f m => rfl⟩, Pf340004.part2b⟩,
    fun k _ d Y n M => ⟨Pf340004.part3a M, Pf340004.part3b M⟩,
    fun k _ d Y n => Pf340004.part4,
    fun k _ h => ⟨Pf340004.ss_of (Pf340004.ssA h), Pf340004.part4 (Pf340004.ss_of (Pf340004.ssA h))⟩,
    Pf340004.part5⟩
