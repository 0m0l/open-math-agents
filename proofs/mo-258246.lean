import OMAStatements.S_mo_258246
import Mathlib

-- Problem: mo-258246
-- Upstream: https://mathoverflow.net/questions/258246
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_258246 Finset
namespace OMA.Aux_mo_258246

abbrev V := ℕ → ℚ
def prev (v : V) : V
  | 0 => 0
  | n+1 => v n

def w (a b : V) (k : ℕ) := jacobiIter a b k (basisVec 0)

lemma step (a b : V) (k n : ℕ) :
    w a b (k+1) n = prev a n * prev (w a b k) n + b n * w a b k n +
      a n * w a b k (n+1) := by
  cases n <;> simp [w, jacobiIter, jacobiApply, prev]

lemma vanish (a b : V) (k n : ℕ) (h : k < n) : w a b k n = 0 := by
  induction k generalizing n with
  | zero => simp [w, jacobiIter, basisVec, h.ne']
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n => simp [step, prev, ih n (by omega), ih (n+1) (by omega), ih (n+2) (by omega)]

lemma diag (a b : V) (n : ℕ) :
    w a b (n+1) (n+1) = a n * w a b n n := by
  simp [step, prev, vanish a b n (n+1) (by omega), vanish a b n (n+2) (by omega)]

lemma recover (a b c d : V) (ha : ∀ n, 0 < a n) (hc : ∀ n, 0 < c n)
    (h : ∀ k, spectralMoment a b k = spectralMoment c d k) (n : ℕ) :
    a n = c n ∧ b n = d n := by
  have aux (i : ℕ) : 0 < w a b i i ∧ prev a i = prev c i ∧
      (∀ k, prev (w a b k) i = prev (w c d k) i) ∧ (∀ k, w a b k i = w c d k i) := by
    induction i with
    | zero => exact ⟨by simp [w, jacobiIter, basisVec], rfl, fun _ => rfl, h⟩
    | succ i ih =>
      obtain ⟨hp, he, hf, hg⟩ := ih
      have eq (k : ℕ) := hg (k+1)
      simp only [step, he, hf, ← hg] at eq
      have eb := eq i
      rw [vanish a b i (i+1) (by omega), vanish c d i (i+1) (by omega)] at eb
      have hb : b i = d i := mul_right_cancel₀ hp.ne' (by linarith)
      have ex (k : ℕ) : a i * w a b k (i+1) = c i * w c d k (i+1) := by
        specialize eq k
        rw [hb] at eq
        exact add_left_cancel eq
      have t := ex (i+1)
      rw [diag, diag, ← hg, ← mul_assoc, ← mul_assoc] at t
      have u := mul_right_cancel₀ hp.ne' t
      have ea : a i = c i := by nlinarith [ha i, hc i]
      refine ⟨by rw [diag]; exact mul_pos (ha i) hp, ea, hg, fun k => ?_⟩
      exact mul_left_cancel₀ (ha i).ne' (by rw [ex, ea])
  obtain ⟨hp, he, hf, hg⟩ := aux n
  have t := hg (n+1)
  rw [step, step, he, hf, ← hg n, vanish a b n (n+1) (by omega),
    vanish c d n (n+1) (by omega)] at t
  exact ⟨(aux (n+1)).2.1, mul_right_cancel₀ hp.ne' (by linarith)⟩

lemma cd (a b : V) (ha : ∀ n, a n ≠ 0) (n : ℕ) (x y : ℚ) :
    (x-y) * (∑ k ∈ range (n+1), jacobiPolyEval a b k x * jacobiPolyEval a b k y) =
      a n * (jacobiPolyEval a b (n+1) x * jacobiPolyEval a b n y -
        jacobiPolyEval a b n x * jacobiPolyEval a b (n+1) y) := by
  induction n with
  | zero =>
    simp [jacobiPolyEval]
    field_simp [ha]
    ring
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    simp only [jacobiPolyEval]
    field_simp [ha]
    ring

lemma extend {N : ℕ} {v : V} (h : HasSupport N v) :
    l2NormSq (N+1) v = l2NormSq N v := by
  simp [l2NormSq, sum_range_succ, h N le_rfl]

lemma shifts {N : ℕ} {v : V} (h : HasSupport N v) :
    (∑ k ∈ range (N+1), (prev v k)^2) = l2NormSq N v ∧
    (∑ k ∈ range (N+1), (v (k+1))^2) ≤ l2NormSq N v := by
  constructor
  · rw [sum_range_succ']
    simp [prev, l2NormSq]
  · have t := sum_range_succ' (fun k => v k ^ 2) (N+1)
    change l2NormSq (N+1+1) v = _ at t
    rw [extend (N := N+1) (v := v) (fun k hk => h k (by omega)), extend h] at t
    linarith [sq_nonneg (v 0)]

lemma free (v : V) (k : ℕ) : freeJacobiApply v k = prev v k + v (k+1) := by
  cases k <;> simp [freeJacobiApply, jacobiApply, prev]

lemma freeBound {N : ℕ} {v : V} (h : HasSupport N v) :
    l2NormSq (N+1) (freeJacobiApply v) ≤ 4 * l2NormSq N v := by
  calc
    _ ≤ ∑ k ∈ range (N+1), (2*(prev v k)^2 + 2*(v (k+1))^2) := by
      apply sum_le_sum
      intro k _
      rw [free]
      nlinarith [sq_nonneg (prev v k - v (k+1))]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, (shifts h).1]
      linarith [(shifts h).2]

lemma ray (N : ℕ) (v : V) (h : HasSupport N v) :
    |l2Inner N v (freeJacobiApply v)| ≤ 2*l2NormSq N v := by
  have t := freeBound h
  unfold l2NormSq at t
  rw [sum_range_succ] at t
  have u : ∀ s : ℚ, s^2 = 1 →
      4*s*l2Inner N v (freeJacobiApply v) ≤ 4*l2NormSq N v + l2NormSq N (freeJacobiApply v) := by
    intro s hs
    unfold l2Inner l2NormSq
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro k _
    nlinarith [sq_nonneg (2*s*v k - freeJacobiApply v k),
      congrArg (fun z => z * v k ^ 2) hs]
  have p := u 1 (by norm_num)
  have q := u (-1) (by norm_num)
  unfold l2NormSq at *
  apply abs_le.mpr
  constructor <;> linarith [sq_nonneg (freeJacobiApply v N)]

lemma coerc (l : ℚ) (hl : 2 < |l|) (N : ℕ) (v : V) (h : HasSupport N v) :
    (|l|-2)^2*l2NormSq N v ≤ l2NormSq (N+1) (fun k => freeJacobiApply v k - l*v k) := by
  have t := mul_le_mul_of_nonneg_left (freeBound h) (show 0 ≤ |l|-2 by linarith)
  have u : (2*l^2-4*|l|)*l2NormSq (N+1) v ≤
      2*l2NormSq (N+1) (fun k => freeJacobiApply v k - l*v k) +
      (|l|-2)*l2NormSq (N+1) (freeJacobiApply v) := by
    unfold l2NormSq
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro k _
    rcases le_total 0 l with g|g
    · rw [abs_of_nonneg g]
      nlinarith [mul_nonneg g (sq_nonneg (freeJacobiApply v k - 2*v k))]
    · rw [abs_of_nonpos g]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg g (sq_nonneg (freeJacobiApply v k + 2*v k))]
  rw [extend h] at u
  rw [sub_sq, sq_abs]
  linarith

lemma small (e : ℚ) (he : 0 < e) : ∃ r : ℚ, 0 < r ∧ 9*r^2 ≤ e := by
  refine ⟨min 1 (e/9), by positivity, ?_⟩
  have h := min_le_left (1 : ℚ) (e/9)
  have g := min_le_right (1 : ℚ) (e/9)
  nlinarith [show 0 < min 1 (e/9) by positivity]

lemma term (x y r : ℚ) (h : |x| ≤ r ∨ y = 0) : (x*y)^2 ≤ r^2*y^2 := by
  rcases h with g|g
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs x, abs_nonneg x]) (sq_nonneg _)
  · simp [g]

lemma bound (a b c d v : V) (N : ℕ) (hv : HasSupport N v) (r : ℚ)
    (ha : ∀ k, |a k - c k| ≤ r ∨ (v k = 0 ∧ v (k+1) = 0))
    (hb : ∀ k, |b k - d k| ≤ r ∨ v k = 0) :
    l2NormSq (N+1) (fun k => jacobiApply a b v k - jacobiApply c d v k) ≤
      9*r^2*l2NormSq N v := by
  calc
    _ ≤ ∑ k ∈ range (N+1), 3*r^2*((prev v k)^2 + (v k)^2 + (v (k+1))^2) := by
      apply sum_le_sum
      intro k _
      let x := (prev a k - prev c k)*prev v k
      let y := (b k - d k)*v k
      let z := (a k - c k)*v (k+1)
      have eq : jacobiApply a b v k - jacobiApply c d v k = x+y+z := by
        dsimp [x,y,z]
        cases k <;> simp [prev, jacobiApply] <;> ring
      have hx : x^2 ≤ r^2*(prev v k)^2 := by
        apply term
        cases k with
        | zero => exact Or.inr rfl
        | succ k => exact (ha k).imp_right And.left
      have hy : y^2 ≤ r^2*(v k)^2 := term _ _ _ (hb k)
      have hz : z^2 ≤ r^2*(v (k+1))^2 := term _ _ _ ((ha k).imp_right And.right)
      dsimp only
      rw [eq]
      nlinarith only [hx,hy,hz,sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, sum_add_distrib, (shifts hv).1]
      have g := mul_le_mul_of_nonneg_left (shifts hv).2 (sq_nonneg r)
      have t := extend hv
      unfold l2NormSq at *
      rw [t]
      linarith

lemma nn (N : ℕ) (v : V) : 0 ≤ l2NormSq N v := sum_nonneg fun _ _ => sq_nonneg _

lemma compact (a b : V) : InSzegoClass a b ↔
    ∀ e : ℚ, 0 < e → ∃ M : ℕ, ∀ (N : ℕ) (v : V), HasSupport N v →
      l2NormSq (N+1) (fun k => jacobiPerturb a b v k - jacobiPerturbTrunc a b M v k) ≤
        e*l2NormSq N v := by
  constructor
  · intro h e he
    obtain ⟨r, hr, ht⟩ := small e he
    obtain ⟨M, hM⟩ := h r hr
    refine ⟨M, fun N v hv => ?_⟩
    simp only [jacobiPerturbTrunc, jacobiPerturb, sub_sub_sub_cancel_right]
    refine le_trans (bound _ _ _ _ v N hv r ?_ ?_) (mul_le_mul_of_nonneg_right ht (nn N v))
    · intro k
      left
      split
      · simpa using hr.le
      · exact (hM k (by omega)).2.le
    · intro k
      left
      split
      · simpa using hr.le
      · simpa using (hM k (by omega)).1.le
  · intro h e he
    obtain ⟨M, hM⟩ := h (e^2/2) (by positivity)
    refine ⟨M, fun n hn => ?_⟩
    have t := hM (n+1) (basisVec n) (by
      intro k hk
      simp [basisVec, show k ≠ n by omega])
    have u : l2NormSq (n+1) (basisVec n) = 1 := by
      simp [l2NormSq, basisVec]
    rw [u, mul_one] at t
    let f := fun k => jacobiPerturb a b (basisVec n) k - jacobiPerturbTrunc a b M (basisVec n) k
    have g (k : ℕ) (hk : k < n+2) : |f k| < e := by
      have z : (f k)^2 ≤ e^2/2 := le_trans
        (single_le_sum (f := fun i => (f i)^2) (fun i _ => sq_nonneg _) (mem_range.mpr hk)) t
      nlinarith [sq_abs (f k)]
    have p := g n (by omega)
    have q := g (n+1) (by omega)
    constructor
    · cases n <;> simp [f,jacobiPerturbTrunc,jacobiPerturb,jacobiApply,basisVec,
        if_neg (not_lt.mpr hn)] at p ⊢ <;> exact p
    · simpa [f,jacobiPerturbTrunc,jacobiPerturb,jacobiApply,basisVec,
        if_neg (not_lt.mpr hn)] using q

lemma hs (a b : V) (h : IsHilbertSchmidt a b) : InSzegoClass a b := by
  obtain ⟨C,hC⟩ := h
  intro e he
  let s := fun n => l2NormSq n b + l2NormSq n (fun k => a k - 1)
  by_contra g
  push Not at g
  have grow (m : ℕ) : ∃ n, (m : ℚ)*e^2 ≤ s n := by
    induction m with
    | zero => exact ⟨0, by simp [s,l2NormSq]⟩
    | succ m ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨k,hk,hbad⟩ := g n
      have mono (v : V) : l2NormSq n v ≤ l2NormSq k v :=
        sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun _ _ _ => sq_nonneg _)
      have t : s n ≤ s k := add_le_add (mono _) (mono _)
      have u : e^2 ≤ (b k)^2 + (a k - 1)^2 := by
        by_cases p : |b k| < e
        · nlinarith [hbad p, sq_abs (a k-1), sq_nonneg (b k)]
        · nlinarith [sq_abs (b k), sq_nonneg (a k-1)]
      have z : s (k+1) = s k + ((b k)^2 + (a k-1)^2) := by
        simp only [s, l2NormSq, sum_range_succ]
        ring
      exact ⟨k+1, by push_cast; linarith⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (C/e^2)
  obtain ⟨n,hn⟩ := grow m
  exact (not_lt.mpr (hn.trans (hC n))) ((div_lt_iff₀ (by positivity : 0 < e^2)).mp hm)

def wave (l : ℚ) : V
  | 0 => 0
  | 1 => 1
  | n+2 => l*wave l (n+1) - wave l n

lemma waves (l : ℚ) (hl : |l| ≤ 2) :
    ∃ (u : V) (B : ℚ), 0 < B ∧ (∀ n, u n ^ 2 ≤ B) ∧
      (∀ n, 1 ≤ 2*((u n)^2 + (u (n+1))^2)) ∧
      ∀ n, u n + u (n+2) = l*u (n+1) := by
  rcases hl.eq_or_lt with h|h
  · have t : (l/2)^2 = 1 := by nlinarith [sq_abs l]
    refine ⟨fun n => (l/2)^n, 1, by norm_num, ?_, ?_, ?_⟩
    · intro n
      rw [← pow_mul, Nat.mul_comm, pow_mul, t, one_pow]
    · intro n
      rw [← pow_mul, Nat.mul_comm, pow_mul, t, one_pow]
      nlinarith [sq_nonneg ((l/2)^(n+1))]
    · intro n
      dsimp only
      rw [pow_add, t, pow_succ]
      linear_combination -2 * (l/2)^n * t
  have hp : 0 < 4-l^2 := by nlinarith [sq_abs l, abs_nonneg l]
  have inv (n : ℕ) : (wave l n)^2 + (wave l (n+1))^2 - l*wave l n*wave l (n+1) = 1 := by
    induction n with
    | zero => norm_num [wave]
    | succ n ih =>
      rw [show wave l (n+1+1) = l*wave l (n+1) - wave l n by rfl]
      linarith
  refine ⟨wave l, 4/(4-l^2), by positivity, ?_, ?_, ?_⟩
  · intro n
    apply (le_div_iff₀ hp).mpr
    linarith [inv n, sq_nonneg (2*wave l (n+1) - l*wave l n)]
  · intro n
    linarith [inv n, sq_nonneg (2*wave l (n+1) + l*wave l n),
      mul_nonneg hp.le (sq_nonneg (wave l n))]
  · intro n
    simp only [wave]
    ring

lemma test (l : ℚ) (hl : |l| ≤ 2) (M : ℕ) (e : ℚ) (he : 0 < e) :
    ∃ (N : ℕ) (v : V), M < N ∧ HasSupport N v ∧ (∀ k, k ≤ M → v k = 0) ∧
      0 < l2NormSq N v ∧
      l2NormSq (N+1) (fun k => freeJacobiApply v k - l*v k) < e*l2NormSq N v := by
  obtain ⟨u,B,hB,ub,lo,recU⟩ := waves l hl
  obtain ⟨m, hm⟩ := exists_nat_gt (144*B/e)
  have size := (div_lt_iff₀ he).mp hm
  let N := M+1+2*m+2
  let v : V := fun k => if M < k ∧ k < N then u k else 0
  have off (k : ℕ) (h : k ≤ M ∨ N ≤ k) : v k = 0 := if_neg (by omega)
  have onv (k : ℕ) (h : M < k) (g : k < N) : v k = u k := if_pos ⟨h,g⟩
  have hv : HasSupport N v := fun k hk => off k (.inr hk)
  have lower (i : ℕ) (hi : i ≤ m+1) :
      (i : ℚ) ≤ 2*l2NormSq (M+1+2*i) v := by
    induction i with
    | zero => simp only [Nat.cast_zero]; exact mul_nonneg (by norm_num) (nn _ _)
    | succ i ih =>
      specialize ih (by omega)
      let j := M+1+2*i
      have t : l2NormSq (M+1+2*(i+1)) v = l2NormSq j v + (u j)^2 + (u (j+1))^2 := by
        rw [show M+1+2*(i+1) = j+1+1 by omega]
        unfold l2NormSq
        rw [sum_range_succ, sum_range_succ, onv j (by omega) (by omega),
          onv (j+1) (by omega) (by omega)]
      rw [t, Nat.cast_succ]
      change (i : ℚ) ≤ 2*l2NormSq j v at ih
      linarith [lo j]
  have low := lower (m+1) le_rfl
  rw [show M+1+2*(m+1) = N by omega, Nat.cast_succ] at low
  refine ⟨N,v,by omega,hv,fun k hk => off k (.inl hk),by linarith [Nat.cast_nonneg (α := ℚ) m],?_⟩
  let f := fun k => freeJacobiApply v k - l*v k
  have vb (k : ℕ) : (v k)^2 ≤ B := by
    unfold v
    split
    · exact ub k
    · simpa using hB.le
  have fb (k : ℕ) : (f k)^2 ≤ 18*B := by
    have pb : (prev v k)^2 ≤ B := by
      cases k with
      | zero => simpa [prev] using hB.le
      | succ k => exact vb k
    have lb : (l*v k)^2 ≤ 4*B := by
      rw [mul_pow]
      exact mul_le_mul (by nlinarith [sq_abs l, abs_nonneg l]) (vb k) (sq_nonneg _) (by norm_num)
    unfold f
    rw [free]
    linarith only [pb, vb (k+1), lb, sq_nonneg (prev v k - v (k+1)),
      sq_nonneg (prev v k + l*v k), sq_nonneg (v (k+1) + l*v k)]
  have zero (k : ℕ) (hk : k < N+1) (g : k ≠ M) (p : k ≠ M+1)
      (q : k ≠ N-1) (r : k ≠ N) : f k = 0 := by
    unfold f
    rw [free]
    by_cases h : k < M
    · have t : prev v k = 0 := by
        cases k with
        | zero => rfl
        | succ k => exact off k (by omega)
      rw [t, off k (by omega), off (k+1) (by omega)]
      ring
    · cases k with
      | zero => omega
      | succ k =>
        rw [prev, onv k (by omega) (by omega), onv (k+1) (by omega) (by omega),
          onv (k+2) (by omega) (by omega), recU, sub_self]
  let D := fun i k : ℕ => if k = i then 18*B else 0
  have dn (i k : ℕ) : 0 ≤ D i k := by unfold D; split <;> positivity
  have ds (i : ℕ) : (∑ k ∈ range (N+1), D i k) ≤ 18*B := by
    simp only [D, sum_ite_eq']
    split <;> linarith
  calc
    _ ≤ ∑ k ∈ range (N+1), (D M k + D (M+1) k + D (N-1) k + D N k) := by
      apply sum_le_sum
      intro k hk
      change (f k)^2 ≤ _
      have t (i : ℕ) (h : k = i) : (f k)^2 ≤ D i k := by simpa [D,h] using fb k
      have a := dn M k
      have b := dn (M+1) k
      have c := dn (N-1) k
      have d := dn N k
      by_cases g : k = M
      · linarith [t _ g]
      by_cases p : k = M+1
      · linarith [t _ p]
      by_cases q : k = N-1
      · linarith [t _ q]
      by_cases r : k = N
      · linarith [t _ r]
      rw [zero k (mem_range.mp hk) g p q r]
      linarith
    _ ≤ 72*B := by
      simp only [sum_add_distrib]
      linarith [ds M,ds (M+1),ds (N-1),ds N]
    _ < _ := by linarith [mul_le_mul_of_nonneg_left low he.le]

end OMA.Aux_mo_258246

open OMA.Aux_mo_258246

theorem OMA.solution : type_of% @OMA.S_mo_258246.main := by
  refine ⟨recover, cd, ⟨coerc, ray, ?_⟩, ⟨compact, hs⟩, ?_⟩
  · intro l hl e he
    obtain ⟨N,v,_,hv,_,hp,ht⟩ := test l hl 0 e he
    exact ⟨N,v,hv,hp,ht⟩
  intro a b h l hl M e he
  obtain ⟨r,hr,ht⟩ := small (e/4) (by positivity)
  obtain ⟨K,hK⟩ := h r hr
  obtain ⟨N,v,hn,hv,hz,hp,hu⟩ := test l hl (max K M) (e/4) (by positivity)
  refine ⟨N,v,by omega,hv,fun k hk => hz k (by omega),hp,?_⟩
  have t : l2NormSq (N+1) (fun k => jacobiApply a b v k - freeJacobiApply v k) ≤
      9*r^2*l2NormSq N v := by
    unfold freeJacobiApply
    apply bound a b _ _ v N hv r
    · intro k
      by_cases g : K ≤ k
      · exact Or.inl (hK k g).2.le
      · exact Or.inr ⟨hz k (by omega), hz (k+1) (by omega)⟩
    · intro k
      by_cases g : K ≤ k
      · left
        simpa using (hK k g).1.le
      · exact Or.inr (hz k (by omega))
  calc
    _ ≤ 2*l2NormSq (N+1) (fun k => jacobiApply a b v k - freeJacobiApply v k) +
        2*l2NormSq (N+1) (fun k => freeJacobiApply v k - l*v k) := by
      unfold l2NormSq
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro k _
      dsimp only
      linarith only [sq_nonneg (jacobiApply a b v k - 2*freeJacobiApply v k + l*v k)]
    _ < _ := by linarith [mul_le_mul_of_nonneg_right ht hp.le]
