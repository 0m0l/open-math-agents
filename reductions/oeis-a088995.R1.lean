import OMAStatements.S_oeis_a088995

-- Reduction oeis-a088995.R1 of A088995: Least k > 0 such that the first n digits of 2^k and 5^k are identical.
-- Credit: @minimumnz
/-!
The two obstructions were identified by @wzwzwz9394 in the desk notes,
building on the window and continued-fraction analyses by @speech115
and @marbin2050. Here the forward implication from separation estimates
to the conjecture uses a direct Dirichlet approximation instead of the
continued-fraction crossing formulas.

At n+1 digits the normalized midpoint is 10^n sqrt(10). The second
hypothesis controls its distance from integer boundaries. For the first,
we use a finite-scale rational approximation lower bound for log 2 / log 10.
A reduced fraction close to this ratio gives a grid hitting the half-turn.
The first estimate ensures a fine enough mesh and rules out short hits.
See quantitative for explicit two-sided bounds before taking logarithms.
-/

namespace OMA.R_oeis_a088995_R1

open OMA.S_oeis_a088995 Filter Real

def H1 : Prop := ∃ c : ℕ, ∀ᶠ n : ℕ in atTop,
  ∀ q : ℕ, 0 < q → q ≤ 2*10^(2*n) → ∀ p : ℤ,
    1 ≤ (log ((n:ℝ)+1))^c * q * |(q:ℝ)*log 2 - (p:ℝ)*log 10|

def H2 : Prop := ∃ d : ℕ, ∀ᶠ n : ℕ in atTop,
  ∀ m : ℕ, 1 ≤ (log ((n:ℝ)+1))^d * |10^n * sqrt 10 - m|


lemma dropDigits (x u : ℕ) : (Nat.digits 10 x).drop u = Nat.digits 10 (x / 10 ^ u) := by
  induction u generalizing x with
  | zero => simp
  | succ u ih =>
    by_cases hx : x = 0
    · simp [hx]
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx, List.drop_succ_cons, ih,
      Nat.div_div_eq_div_mul, pow_succ']

lemma leadingPart (x n u : ℕ) (_hx : 0 < x) (hl : (Nat.digits 10 x).length = n + u + 1) :
    (Nat.digits 10 x).reverse.take (n+1) = (Nat.digits 10 (x / 10^u)).reverse := by
  rw [List.take_reverse, hl, show n + u + 1 - (n+1) = u by omega, dropDigits]

lemma common {n k : ℕ} (h : sameFirstDigits (n+1) k) :
    ∃ u v m : ℕ, 10^n ≤ m ∧ m * 10^u ≤ 2^k ∧ 2^k < (m+1)*10^u ∧
      m * 10^v ≤ 5^k ∧ 5^k < (m+1)*10^v := by
  obtain ⟨h₂,h₅,h⟩ := h
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h₂
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le h₅
  rw [add_right_comm] at hu hv
  rw [leadingPart _ _ _ (by positivity) hu, leadingPart _ _ _ (by positivity) hv] at h
  have he := congrArg (Nat.ofDigits 10) (List.reverse_injective h)
  rw [Nat.ofDigits_digits, Nat.ofDigits_digits] at he
  refine ⟨u,v,2^k / 10^u,?_,Nat.div_mul_le_self _ _,?_,?_,?_⟩
  · rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add]
    rw [Nat.length_digits _ _ (by decide) (by positivity)] at hu
    rw [← Nat.succ.inj hu]
    exact Nat.pow_log_le_self _ (by positivity)
  · exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  · rw [he]; exact Nat.div_mul_le_self _ _
  · rw [he]; exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)

lemma force {n x u m : ℕ} (hx : 0 < x) (h₁ : 10^n ≤ m) (h₂ : m < 10^(n+1))
    (lo : log m + u * log 10 < log x)
    (hi : log x < log ((m : ℝ)+1) + u * log 10) :
    n + 1 ≤ (Nat.digits 10 x).length ∧
    (Nat.digits 10 x).reverse.take (n+1) = (Nat.digits 10 m).reverse := by
  have hm : 0 < m := lt_of_lt_of_le (by positivity) h₁
  rw [← log_pow, ← log_mul (by positivity) (by positivity),
    log_lt_log_iff (by positivity) (by positivity)] at lo hi
  have h₃ : m * 10^u < x := by exact_mod_cast lo
  have h₄ : x < (m+1)*10^u := by exact_mod_cast hi
  have hl : (Nat.digits 10 x).length = n + u + 1 := by
    rw [Nat.length_digits _ _ (by decide) hx.ne']
    congr 1
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · rw [pow_add]; exact le_trans (Nat.mul_le_mul_right _ h₁) h₃.le
    · rw [add_right_comm, pow_add]
      exact lt_of_lt_of_le h₄ (Nat.mul_le_mul_right _ h₂)
  rw [leadingPart _ _ _ hx hl, Nat.div_eq_of_lt_le h₃.le h₄]
  exact ⟨by omega, rfl⟩

lemma tens : 1 < log 10 ∧ log 10 ≤ 9 ∧ 1/2 < log 2 ∧ 1/2 < log 5 ∧
    log 2 + log 5 = log 10 := by
  have h : log 2 < log 5 := log_lt_log (by norm_num) (by norm_num)
  have e : log 2 + log 5 = log 10 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have a := log_two_gt_d9
  exact ⟨by linarith,by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)],
    by linarith,by linarith,e⟩

lemma interval {x u m k : ℕ} (hm : 0 < m) (hx : 0 < x)
    (lo : m*10^u ≤ x^k) (hi : x^k < (m+1)*10^u) :
    log m ≤ k * log x - u * log 10 ∧ k * log x - u * log 10 < log ((m:ℝ)+1) := by
  have l : (m:ℝ)*10^u ≤ (x:ℝ)^k := by exact_mod_cast lo
  have h : (x:ℝ)^k < ((m:ℝ)+1)*10^u := by exact_mod_cast hi
  have a := log_le_log (by positivity) l
  have b := log_lt_log (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at a b
  constructor <;> linarith

lemma necessary {n k : ℕ} (h : sameFirstDigits (n+1) k) :
    ∃ p : ℤ, |↑(2*k : ℕ) * log 2 - (p:ℝ) * log 10| * 10^n < 1 := by
  obtain ⟨u,v,m,hm,l,r,t,w⟩ := common h
  have hp : 0 < m := lt_of_lt_of_le (by positivity) hm
  obtain ⟨a,b⟩ := interval hp (by decide) l r
  obtain ⟨c,d⟩ := interval hp (by decide) t w
  have hmp : 0 < (m:ℝ) := by positivity
  have y := log_le_sub_one_of_pos (show 0 < ((m:ℝ)+1)/m by positivity)
  rw [log_div (by positivity) (by positivity), add_div, div_self hmp.ne'] at y
  have e := congrArg ((k:ℝ) * ·) tens.2.2.2.2
  have z := one_div_le_one_div_of_le (by positivity : (0:ℝ)<10^n)
    (by exact_mod_cast hm : (10:ℝ)^n ≤ m)
  refine ⟨(k:ℤ) + u - v, ?_⟩
  rw [← lt_div_iff₀ (by positivity)]
  push_cast at *
  apply abs_lt.mpr
  constructor <;> linarith

lemma halfGrid {p : ℤ} {q : ℕ} (hq : 0 < q) (hc : IsCoprime p (q:ℤ)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ q ∧ ∃ j : ℤ,
      |2 * (k:ℝ) * p - (2*(j:ℝ)+1)*q| ≤ 1 := by
  obtain ⟨s,t,hst⟩ := hc
  let Q : ℤ := q
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast hq
  let b := Q / 2
  let x := b * s - 1
  let k := x % Q + 1
  have hk : 0 < k := by dsimp [k]; linarith [Int.emod_nonneg x hQ.ne']
  have hu : k ≤ Q := by dsimp [k]; linarith [Int.emod_lt_of_pos x hQ]
  let j := -(b*t + x / Q * p)
  have e : k * p - j * Q = b := by
    change s * p + t * Q = 1 at hst
    have r : k + Q*(x / Q) = b*s := by
      dsimp [k]; have h := Int.emod_add_mul_ediv x Q
      rw [show x = b*s-1 from rfl] at *; linarith
    dsimp [j]
    linear_combination p * r + b * hst
  have z : |2*k*p-(2*j+1)*Q| ≤ 1 := by
    rw [abs_le]; dsimp [b] at e; constructor <;> linarith [Int.emod_add_mul_ediv Q 2,
      Int.emod_nonneg Q (by decide : (2:ℤ) ≠ 0), Int.emod_lt_of_pos Q (by decide : (0:ℤ)<2)]
  refine ⟨k.toNat,by omega,?_,j,?_⟩
  · change k ≤ (q:ℤ) at hu; omega
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg hk.le]
    change |2*k*p-(2*j+1)*(q:ℤ)| ≤ 1 at z
    exact_mod_cast z

lemma rationalGrid (N : ℕ) (hN : 0 < N) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∃ p : ℤ, IsCoprime p (q:ℤ) ∧
      |(q:ℝ)*log 2 - (p:ℝ)*log 10| * N ≤ 9 := by
  obtain ⟨r,hr,he⟩ := exists_rat_abs_sub_le_and_den_le (log 2 / log 10) hN
  refine ⟨r.den,r.den_pos,he,r.num,r.isCoprime_num_den,?_⟩
  have hq : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have ht : 0 < log 10 := log_pos (by norm_num)
  rw [Rat.cast_def] at hr
  have e : (r.den:ℝ)*log 2 - r.num*log 10 =
      (log 2/log 10 - r.num/r.den) * ((r.den:ℝ)*log 10) := by field_simp
  rw [e,abs_mul,abs_of_pos (mul_pos hq ht)]
  have h := (le_div_iff₀ (by positivity)).mp hr
  calc
    _ ≤ |log 2/log 10 - (r.num:ℝ)/r.den| * ((r.den:ℝ)*log 10) * (N+1) := by gcongr; linarith
    _ = |log 2/log 10 - (r.num:ℝ)/r.den| * (((N:ℝ)+1)*r.den) * log 10 := by ring
    _ ≤ 1 * log 10 := mul_le_mul_of_nonneg_right h ht.le
    _ ≤ 9 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]

lemma gridError {q N : ℕ} (hq : 0 < q) (hN : q ≤ N)
    {p : ℤ} (hc : IsCoprime p (q:ℤ))
    (h : |(q:ℝ)*log 2 - (p:ℝ)*log 10| * N ≤ 9) :
    ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ ∃ j : ℤ,
      |2 * (k:ℝ) * log 2 - (2*(j:ℝ)+1)*log 10| * q ≤ 27 := by
  obtain ⟨k,hk,hle,j,hj⟩ := halfGrid hq hc
  refine ⟨k,hk,hle.trans hN,j,?_⟩
  have ht : 0 < log 10 := log_pos (by norm_num)
  have h₁ : |(q:ℝ)*log 2 - (p:ℝ)*log 10| * k ≤ 9 :=
    le_trans (by gcongr; exact hle.trans hN) h
  have h₂ := mul_le_mul_of_nonneg_right hj ht.le
  rw [← abs_of_pos (by positivity : 0 < (q:ℝ)), ← abs_mul,
    show (2 * (k:ℝ) * log 2 - (2*(j:ℝ)+1)*log 10)*q =
      ((q:ℝ)*log 2 - (p:ℝ)*log 10) * (2*k) + (2*k*p - (2*(j:ℝ)+1)*q)*log 10 by ring]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*k), abs_mul, abs_of_pos ht]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]

lemma logGap {x y D T : ℝ} (hx : 0 < x) (hy : x ≤ y) (ht : y ≤ 10*T)
    (hd : 0 < D) (h : 1 ≤ D * (y-x)) :
    1 ≤ (log y - log x) * (10*D*T) := by
  have hp : 0 < y := lt_of_lt_of_le hx hy
  have r := log_le_sub_one_of_pos (show 0 < x/y by positivity)
  rw [log_div hx.ne' hp.ne'] at r
  have s := (le_div_iff₀ hp).mp (show log x - log y + 1 ≤ x/y by linarith)
  have t : 0 ≤ log y - log x := sub_nonneg.mpr (log_le_log hx hy)
  calc
    1 ≤ D * (y-x) := h
    _ ≤ D * ((log y - log x) * y) := by gcongr; linarith
    _ ≤ D * ((log y - log x) * (10*T)) := by gcongr
    _ = _ := by ring

lemma boundary {n : ℕ} {D : ℝ} (hd : 0 < D)
    (h : ∀ m : ℕ, 1 ≤ D * |10^n * sqrt 10 - m|) :
    ∃ m : ℕ, 10^n ≤ m ∧ m < 10^(n+1) ∧
      1 ≤ (((n:ℝ) + 1/2)*log 10 - log m) * (10*D*10^n) ∧
      1 ≤ (log ((m:ℝ)+1) - ((n:ℝ)+1/2)*log 10) * (10*D*10^n) := by
  let y : ℝ := 10^n * sqrt 10
  let m := ⌊y⌋₊
  have hp : 0 < (10:ℝ)^n := by positivity
  have ha : (10:ℝ)^n ≤ y := le_mul_of_one_le_right hp.le (by norm_num)
  have hb : y < (10:ℝ)^(n+1) := by
    rw [pow_succ]
    exact mul_lt_mul_of_pos_left (by norm_num) hp
  have he : log y = ((n:ℝ)+1/2)*log 10 := by
    dsimp [y]; rw [log_mul (by positivity) (by positivity),log_pow,log_sqrt (by norm_num)]; ring
  have ml : 10^n ≤ m := Nat.le_floor (by push_cast; exact ha)
  have mh : (m:ℝ) ≤ y := Nat.floor_le (hp.le.trans ha)
  have mr : m < 10^(n+1) := by exact_mod_cast mh.trans_lt hb
  have mr' : (m:ℝ)+1 ≤ 10*10^n := by
    rw [mul_comm,← pow_succ]; exact_mod_cast Nat.succ_le_of_lt mr
  have mt : y < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have mp : (0:ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by positivity) ml : 0 < m)
  refine ⟨m,ml,mr,?_⟩
  rw [← he]
  have hl := h m
  have hu := h (m+1)
  change 1 ≤ D * |y - m| at hl
  change 1 ≤ D * |y - ↑(m+1 : ℕ)| at hu
  rw [abs_of_nonneg (sub_nonneg.mpr mh)] at hl
  rw [Nat.cast_add,Nat.cast_one,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr mt.le)] at hu
  exact ⟨logGap mp mh (mt.le.trans mr') hd hl, logGap (hp.trans_le ha) mt.le mr' hd hu⟩

lemma oneSide {n m x k : ℕ} (hx : 0 < x) (hh : 1/2 < log x)
    (hk : 20*((n:ℝ)+1) ≤ k) (hm : 10^n ≤ m) (hu : m < 10^(n+1))
    {u : ℤ} (hl : log m + u * log 10 < k * log x)
    (hr : k * log x < log ((m:ℝ)+1) + u * log 10) :
    n+1 ≤ (Nat.digits 10 (x^k)).length ∧
    (Nat.digits 10 (x^k)).reverse.take (n+1) = (Nat.digits 10 m).reverse := by
  have a : (m:ℝ)+1 ≤ 10^(n+1) := by exact_mod_cast Nat.succ_le_of_lt hu
  have b := log_le_log (by positivity) a
  rw [log_pow, Nat.cast_succ] at b
  have up : 0 ≤ u := by
    by_contra! un
    have c : (u:ℝ)*log 10 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast un.le) (by positivity)
    nlinarith [tens.2.1, show 0 ≤ (n:ℝ) by positivity, show 0 ≤ (k:ℝ) by positivity]
  apply force (u:=u.toNat) (by positivity) hm hu
  · rw [Nat.cast_pow,log_pow,← Int.cast_natCast (R:=ℝ) u.toNat,Int.toNat_of_nonneg up]
    exact hl
  · rw [Nat.cast_pow,log_pow,← Int.cast_natCast (R:=ℝ) u.toNat,Int.toNat_of_nonneg up]
    exact hr

lemma sufficient {n k : ℕ} {j : ℤ} {D : ℝ} (hd : 0 < D)
    (h : ∀ m : ℕ, 1 ≤ D * |10^n * sqrt 10 - m|)
    (hk : 20*((n:ℝ)+1) ≤ k)
    (hw : |2*(k:ℝ)*log 2 - (2*(j:ℝ)+1)*log 10| * (10*D*10^n) < 1) :
    sameFirstDigits (n+1) k := by
  obtain ⟨m,hm,hu,hl,hr⟩ := boundary hd h
  have a := lt_of_mul_lt_mul_right (hw.trans_le hl) (by positivity)
  have b := lt_of_mul_lt_mul_right (hw.trans_le hr) (by positivity)
  obtain ⟨al,ar⟩ := abs_lt.mp a
  obtain ⟨bl,br⟩ := abs_lt.mp b
  have e := congrArg ((k:ℝ) * ·) tens.2.2.2.2
  obtain ⟨l,u⟩ := oneSide (x:=2) (u:=(j-n)) (by decide) (by simpa using tens.2.2.1) hk hm hu
    (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨r,v⟩ := oneSide (x:=5) (u:=(k:ℤ)-j-1-n) (by decide) (by simpa using tens.2.2.2.1)
    hk hm hu (by push_cast; linarith) (by push_cast; linarith)
  exact ⟨l,r,u.trans v.symm⟩

lemma ceilingBound {n : ℕ} {L D : ℝ} (hl : 1 ≤ L) (hd : 1 ≤ D)
    (h : 20000*L*D*((n:ℝ)+1) ≤ 10^n) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 10^(2*n) ∧ 10000*L*D*10^n ≤ N ∧
      (N:ℝ) ≤ 20000*L*D*10^n := by
  have ht : (1:ℝ) ≤ 10^n := one_le_pow₀ (by norm_num)
  have h₁ : (1:ℝ) ≤ 10000*L*D*10^n := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hl) hd) ht
  let N := ⌈10000*L*D*10^n⌉₊
  have hn : 10000*L*D*10^n ≤ N := Nat.le_ceil _
  have hh : (N:ℝ) ≤ 20000*L*D*10^n := by
    have a : (N:ℝ) < 10000*L*D*10^n+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  refine ⟨N,by exact_mod_cast (h₁.trans hn : (1:ℝ) ≤ N),?_,hn,hh⟩
  have hh' : 20000*L*D ≤ 10^n :=
    le_trans (le_mul_of_one_le_right (by positivity) (by simp)) h
  have hc : (N:ℝ) ≤ 10^(2*n) := by
    rw [two_mul,pow_add]
    exact hh.trans (mul_le_mul_of_nonneg_right hh' (by positivity))
  exact_mod_cast hc

lemma quantitative {n : ℕ} {L D : ℝ} (hl : 1 ≤ L) (hd : 1 ≤ D)
    (hs : 20000*L*D*((n:ℝ)+1) ≤ 10^n)
    (A : ∀ q : ℕ, 0 < q → q ≤ 2*10^(2*n) → ∀ p : ℤ,
      1 ≤ L * q * |(q:ℝ)*log 2 - (p:ℝ)*log 10|)
    (B : ∀ m : ℕ, 1 ≤ D * |10^n * sqrt 10 - m|) :
    0 < a (n+1) ∧ 10^n ≤ 2*L*a (n+1) ∧ (a (n+1):ℝ) ≤ 20000*L*D*10^n := by
  obtain ⟨N,hn,hu,ha,hb⟩ := ceilingBound hl hd hs
  obtain ⟨q,hq,hqn,p,hc,hy⟩ := rationalGrid N hn
  obtain ⟨k,hk,hkn,j,hw⟩ := gridError hq hqn hc hy
  have hp : 0 < (q:ℝ) := by positivity
  have g : 10000*L*D*10^n ≤ L*q*9 := by
    calc
      _ ≤ (N:ℝ) := ha
      _ ≤ L*q*|(q:ℝ)*log 2 - (p:ℝ)*log 10| * N :=
        le_mul_of_one_le_left (by positivity) (A q hq (by omega) p)
      _ ≤ L*q*9 := by rw [mul_assoc]; gcongr
  have hbig : 1000*D*10^n ≤ q := by
    apply le_of_mul_le_mul_left _ (show 0 < 9*L by positivity)
    linarith [show 0 ≤ L*D*10^n by positivity]
  have he : |2*(k:ℝ)*log 2 - (2*(j:ℝ)+1)*log 10| * (10*D*10^n) < 1 := by
    have t := mul_le_mul_of_nonneg_left hbig (abs_nonneg (2*(k:ℝ)*log 2 - (2*(j:ℝ)+1)*log 10))
    linarith
  have hh := A (2*k) (by omega) (by omega) (2*j+1)
  push_cast at hh
  have hkp : 20*((n:ℝ)+1) ≤ k := by
    have z : 10*D*10^n ≤ L*(2*k) := by
      calc
        _ ≤ L*(2*k)*|2*(k:ℝ)*log 2 - (2*(j:ℝ)+1)*log 10| * (10*D*10^n) :=
          le_mul_of_one_le_left (by positivity) hh
        _ ≤ L*(2*k) := by rw [mul_assoc]; exact mul_le_of_le_one_right (by positivity) he.le
    apply le_of_mul_le_mul_left _ (show 0 < 2*L by positivity)
    have j₁ := le_mul_of_one_le_left (show 0 ≤ (10:ℝ)*10^n by positivity) hd
    have j₂ := le_mul_of_one_le_right (show 0 ≤ 20000*L*((n:ℝ)+1) by positivity) hd
    linarith [show 0 ≤ L*((n:ℝ)+1) by positivity]
  have hit : k ∈ {i | 0 < i ∧ sameFirstDigits (n+1) i} :=
    ⟨hk,sufficient (by positivity) B hkp he⟩
  have hmin : 0 < a (n+1) ∧ sameFirstDigits (n+1) (a (n+1)) := Nat.sInf_mem ⟨k,hit⟩
  have hle : a (n+1) ≤ k := Nat.sInf_le hit
  refine ⟨hmin.1,?_,le_trans (by exact_mod_cast hle.trans hkn) hb⟩
  obtain ⟨r,hr⟩ := necessary hmin.2
  have v := A (2*a (n+1)) (by have := hmin.1; omega) (by omega) r
  have t := mul_le_mul_of_nonneg_right v (show 0 ≤ (10:ℝ)^n by positivity)
  have w := mul_le_mul_of_nonneg_left hr.le (show 0 ≤ L * ↑(2*a (n+1):ℕ) by positivity)
  push_cast at t w
  linarith

lemma growth (c d : ℕ) : ∀ᶠ n : ℕ in atTop,
    20000 * (log ((n:ℝ)+1))^c * (log ((n:ℝ)+1))^d * ((n:ℝ)+1) ≤ 10^n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt (c+d+1) (by norm_num : (1:ℝ)<10)
  filter_upwards [eventually_ge_atTop 1, h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/40000))]
    with n hn he
  change (n:ℝ)^(c+d+1)/10^n < 1/40000 at he
  rw [div_lt_iff₀ (by positivity), pow_succ,pow_add] at he
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₀ : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by simp)
  have h₁ : log ((n:ℝ)+1) ≤ n := by
    linarith [log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity)]
  calc
    _ ≤ 20000 * (n:ℝ)^c * (n:ℝ)^d * (2*n) := by gcongr; linarith
    _ ≤ 10^n := by linarith

lemma asymBound {n : ℕ} {c d : ℕ}
    (h : 1 ≤ log (log ((n:ℝ)+1))) (hp : 0 < a (n+1))
    (hl : 10^n ≤ 2*(log ((n:ℝ)+1))^c*a (n+1))
    (hu : (a (n+1):ℝ) ≤ 20000*(log ((n:ℝ)+1))^c*(log ((n:ℝ)+1))^d*10^n)
    (hs : 1 ≤ log ((n:ℝ)+1)) :
    ‖log ((a (n+1):ℝ)/10^(n+1))‖ ≤ (20010 + (c:ℝ) + d)*‖log (log ((n:ℝ)+1))‖ := by
  have a₁ := log_le_log (by positivity) hl
  have a₂ := log_le_log (by positivity) hu
  rw [log_pow,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow] at a₁
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow,log_pow,log_pow] at a₂
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (show 0 < log (log ((n:ℝ)+1)) by linarith),
    log_div (by positivity) (by positivity),log_pow,Nat.cast_add,Nat.cast_one,abs_le]
  have h₁ := log_le_sub_one_of_pos (show (0:ℝ)<20000 by norm_num)
  have h₂ := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have h₃ := tens.1
  have h₄ := tens.2.1
  have h₅ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (show 0 ≤ log (log ((n:ℝ)+1)) by linarith)
  constructor <;> linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088995.main := by
  rintro ⟨c,A⟩ ⟨d,B⟩
  refine Asymptotics.isBigO_iff.mpr ⟨20010 + (c:ℝ) + d,?_⟩
  have ht : Tendsto (fun n : ℕ => log ((n:ℝ)+1)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((((A.and B).and (growth c d)).and (ht.eventually (eventually_ge_atTop 1))).and
      ((tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)))
  filter_upwards [eventually_ge_atTop (N+1)] with m hm
  obtain _ | n := m
  · omega
  obtain ⟨⟨⟨⟨a₁,b₁⟩,g⟩,h₁⟩,h₂⟩ := hN n (by omega)
  obtain ⟨p,l,u⟩ := quantitative (one_le_pow₀ h₁) (one_le_pow₀ h₁) g a₁ b₁
  simpa only [Nat.cast_succ] using asymBound (c:=c) (d:=d) h₂ p l u h₁

end OMA.R_oeis_a088995_R1
