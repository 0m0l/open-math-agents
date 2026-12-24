import OMAReductions.R_oeis_a069748_R1_H1_R1
import Mathlib

/-!
# A069748, palindromic cubes ending in 7
-- Credit: @Cameron-Lyons with Codex

Suppose n has L digits and write it as 7 + 10^g u with 10 ∤ u.
We prove g ≥ 17, L ≥ 4g + 5 and the following restrictions in increasing
place order. The digits from place g to place 2g−1 all belong to {0,2,9}.
They begin with 292 and end with 29. The three following digits must be
084 or 086. The two remaining problems concern those two branches.

The argument uses the first g digits of 147u, then tracks the quadratic
term in (7 + 10^g u)^3. Palindrome symmetry turns the new digit at 2g+2
into the lower bound on L. The shorter gaps are eliminated by a certified
prefix tree split at explicit intermediate nodes.

Sources include the two-ended filter in note 645302 by @i-kacba, the
7-prefix searches of @pankajarm (note 2526138), the 0/292 phenomenon
of @bdharris26 (PR 206840), and @LRC07 on the 72 prefix, cited below.
-/

namespace OMA.R_oeis_a069748_R1_H1_R1_H3_R2

section
/- Read the low digits of a natural as a possibly zero-padded prefix.
This function is used for both the root and the cube. -/
lemma reader_exists : ∃ R : ℕ → ℕ → ℕ, (∀ n, R n 0 = 0) ∧
    (∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10) := by
  exact ⟨fun n r => Nat.rec (motive := fun _ => ℕ) 0 (fun i a => 10*a+n/10^i%10) r,
    fun _ => rfl, fun _ _ => rfl⟩

-- Credit: @LRC07 for digit, reflect and the prefix interval calculation.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f84ae4dea18d8da153546a08e29fb3dae9ed0497/proofs/oeis-a191355.R1.H2.R2.H2.lean#L13-L30 (via LTS Wiki)
lemma digit_at {n d : ℕ} (hi : d < (Nat.digits 10 n).length) :
    n / 10^d % 10 = (Nat.digits 10 n)[d] := by
  rw [Nat.self_div_pow_eq_ofDigits_drop d n (by decide : 2≤10),
    List.drop_eq_getElem_cons hi,Nat.ofDigits_cons,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (Nat.digits_lt_base (by decide) (List.getElem_mem hi))]

lemma digit_reflect {n N d : ℕ}
    (pal : (Nat.digits 10 n).reverse = Nat.digits 10 n)
    (len : (Nat.digits 10 n).length=N) (hd : d<N) :
    n / 10^d % 10 = n / 10^(N-1-d) % 10 := by
  rw [digit_at (by omega),digit_at (by omega)]
  have p := congrArg (fun l : List ℕ => l[d]?) pal
  rw [List.getElem?_reverse (by omega),
    show (Nat.digits 10 n).length-1-d=N-1-d by omega,
    List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)] at p
  exact (Option.some.inj p).symm

lemma reader_bound {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    (n d : ℕ) : R n d < 10^d := by
  induction d with
  | zero => simp [rz]
  | succ d ih => rw [rs, pow_succ]; omega

lemma reader_split {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    (n a b : ℕ) :
    R n (a+b) = R n a * 10^b + R (n / 10^a) b := by
  induction b with
  | zero => simp [rz]
  | succ b ih =>
    rw [← Nat.add_assoc, rs, ih, rs, Nat.div_div_eq_div_mul, pow_add, pow_succ]
    ring

lemma reader_const {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    (x a b : ℕ) (hx : x < 10^a) :
    R x (a+b) = R x a * 10^b := by
  rw [reader_split rz rs, Nat.div_eq_of_lt hx]
  have h : R 0 b = 0 := by
    induction b with
    | zero => exact rz _
    | succ b ih => simp [rs,ih]
  rw [h, add_zero]

lemma reader_mod {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    (x a : ℕ) : R (x % 10^a) a = R x a := by
  induction a generalizing x with
  | zero => rw [rz,rz]
  | succ i ih =>
    rw [rs,rs x i,←ih (x%10^(i+1)),←ih x,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 (Nat.le_succ i)),
      pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mod]

lemma reader_from_high {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    {n N d : ℕ}
    (pal : (Nat.digits 10 n).reverse = Nat.digits 10 n)
    (len : (Nat.digits 10 n).length=N) (hd : d≤N) :
    R n d = n / 10^(N-d) := by
  induction d with
  | zero =>
    have h := (Nat.digits_length_le_iff (by decide : 1<10) n).mp len.le
    rw [rz,Nat.sub_zero,Nat.div_eq_of_lt h]
  | succ d ih =>
    rw [rs, ih (by omega), digit_reflect pal len hd,
      show N-1-d=N-(d+1) by omega, show N-d=N-(d+1)+1 by omega, pow_succ,
      ← Nat.div_div_eq_div_mul]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f84ae4dea18d8da153546a08e29fb3dae9ed0497/proofs/oeis-a191355.R1.H2.R2.H2.lean#L78-L97 (via LTS Wiki)
lemma reader_window {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    {n N d : ℕ}
    (pal : (Nat.digits 10 n).reverse = Nat.digits 10 n)
    (cp : (Nat.digits 10 (n^3)).reverse = Nat.digits 10 (n^3))
    (len : (Nat.digits 10 n).length=N) (cl : (Nat.digits 10 (n^3)).length=3*N)
    (hd : d≤N) :
    (R n d)^3 < (R (n^3) d+1)*(10^d)^2 ∧ R (n^3) d*(10^d)^2 < (R n d+1)^3 := by
  rw [reader_from_high rz rs pal len hd, reader_from_high rz rs cp cl (by omega)]
  let t := 10^(N-d)
  let a := n/t
  let b := n^3/10^(3*N-d)
  have eq : 10^(3*N-d)=(10^d)^2*t^3 := by
    unfold t
    rw [←pow_mul,←pow_mul,←pow_add]
    congr 1
    omega
  have lo : a*t ≤ n := Nat.div_mul_le_self _ _
  have hi : n < (a+1)*t := (Nat.div_lt_iff_lt_mul (by unfold t;positivity)).mp (by exact Nat.lt_succ_self _)
  have u : b*10^(3*N-d) ≤ n^3 := Nat.div_mul_le_self _ _
  have v : n^3 < (b+1)*10^(3*N-d) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (by exact Nat.lt_succ_self _)
  rw [eq,←mul_assoc] at u v
  have l := (Nat.pow_le_pow_left lo 3).trans_lt v
  have r := u.trans_lt (Nat.pow_lt_pow_left hi (by decide : 3≠0))
  rw [mul_pow a] at l
  rw [mul_pow (a+1)] at r
  exact ⟨Nat.lt_of_mul_lt_mul_right l,Nat.lt_of_mul_lt_mul_right r⟩
end

section
/- If the two prefixes are 7 followed by zeros plus A, and 343
followed by zeros plus B, expand the two endpoint inequalities.
The scale m will be 10^g and p will be 10^r. -/
lemma unpack {a b A B M : ℕ}
    (ha : 10*a = 7*M + 10*A) (hb : 1000*b = 343*M + 1000*B)
    (lo : a^3 < (b+1)*M^2) (hi : b*M^2 < (a+1)^3) :
    147*A*M^2 + (210*A^2*M + 100*A^3) < (100*B+100)*M^2 ∧
    100*B*M^2 < 147*(A+1)*M^2 + (210*(A+1)^2*M + 100*(A+1)^3) := by
  have e : (7*M+10*A)^3 < (343*M+1000*B+1000)*M^2 := by
    rw [← ha, ← hb]
    linarith only [lo]
  have f : (343*M+1000*B)*M^2 < (7*M+10*A+10)^3 := by
    rw [← ha, ← hb]
    linarith only [hi]
  constructor <;> linarith only [e, f]

lemma early_small {p m z : ℕ} (hm : 1000000 ≤ m) (hp : 0 < p)
    (h : 1000*p ≤ m) (hz : z ≤ p) :
    210*z^2*(m*p) + 100*z^3 < 19*(m*p)^2 := by
  have h1 := Nat.mul_le_mul_right (m*p) (Nat.pow_le_pow_left hz 2)
  have h2 := Nat.pow_le_pow_left hz 3
  have h3 := Nat.mul_le_mul_right (m*p^2) h
  have h4 := Nat.mul_le_mul_right (p^3) hm
  have h5 : 0 < m*p^3 := by positivity
  linarith only [h1,h2,h3,h4,h5]

lemma early_three {p m z : ℕ} (hm : 1000000 ≤ m) (hp : 0 < p)
    (h : p ≤ m) (hz : 10*z ≤ 3*p) :
    210*z^2*(m*p) + 100*z^3 < 19*(m*p)^2 := by
  have h1 := Nat.mul_le_mul_right (m*p) (Nat.pow_le_pow_left hz 2)
  have h2 := Nat.pow_le_pow_left (show z ≤ p by omega) 3
  have h3 := Nat.mul_le_mul_right (m*p^2) h
  have h4 := Nat.mul_le_mul_right (p^3) hm
  have h5 : 0 < m*p^3 := by positivity
  linarith only [h1,h2,h3,h4,h5]

lemma late_scale {p m w A : ℕ} (hm : 1000000 ≤ m) (hp : 0 < p)
    (h : p = m*w) (hl : 292*p ≤ 1000*A) (hu : 10000*(A+1) ≤ 2923*p) :
    17905*w*(m*p)^2 ≤ 1000*(210*A^2*(m*p) + 100*A^3) ∧
    1000*(210*(A+1)^2*(m*p) + 100*(A+1)^3) < 17943*w*(m*p)^2 := by
  have h1 := Nat.mul_le_mul_right (m*p) (Nat.pow_le_pow_left hl 2)
  have h2 := Nat.mul_le_mul_right (m*p) (Nat.pow_le_pow_left hu 2)
  have h3 := Nat.pow_le_pow_left (show A+1 ≤ p by omega) 3
  have h4 := Nat.mul_le_mul_right (p^3) hm
  have h5 : 0 < m*p^3 := by positivity
  have h6 : m*p^3 = w*(m*p)^2 := by rw [h]; ring
  constructor
  · linarith only [h1,h5,h6,Nat.zero_le (A^3)]
  · linarith only [h2,h3,h4,h5,h6]

lemma early_diff {a b A B M : ℕ} (_hp : 0 < M)
    (ha : 10*a = 7*M + 10*A) (hb : 1000*b = 343*M + 1000*B)
    (lo : a^3 < (b+1)*M^2) (hi : b*M^2 < (a+1)^3)
    (est : 210*(A+1)^2*M + 100*(A+1)^3 < 19*M^2) :
    -165 ≤ 147*(A : ℤ) - 100*(B : ℤ) ∧ 147*(A : ℤ) - 100*(B : ℤ) ≤ 99 := by
  obtain ⟨x,y⟩ := unpack ha hb lo hi
  have h1 : 147*A < 100*B+100 := Nat.lt_of_mul_lt_mul_right
    ((Nat.le_add_right _ _).trans_lt x)
  have h2 : 100*B < 147*A+166 := Nat.lt_of_mul_lt_mul_right
    (show 100*B*M^2 < (147*A+166)*M^2 by linarith only [y,est])
  omega

lemma late_diff {a b A B m p w : ℕ} (hm : 1000000 ≤ m) (hp : 0 < p)
    (h : p = m*w) (hl : 292*p ≤ 1000*A) (hu : 10000*(A+1) ≤ 2923*p)
    (ha : 10*a = 7*(m*p) + 10*A) (hb : 1000*b = 343*(m*p) + 1000*B)
    (lo : a^3 < (b+1)*(m*p)^2) (hi : b*(m*p)^2 < (a+1)^3) :
    -147000-17943*(w:ℤ) < 1000*(147*(A : ℤ)-100*(B : ℤ)) ∧
    1000*(147*(A : ℤ)-100*(B : ℤ)) < 100000-17905*(w:ℤ) := by
  obtain ⟨x,y⟩ := unpack ha hb lo hi
  obtain ⟨u,v⟩ := late_scale hm hp h hl hu
  have h1 : 147000*A+17905*w < 100000*B+100000 := Nat.lt_of_mul_lt_mul_right
    (show (147000*A+17905*w)*(m*p)^2 < (100000*B+100000)*(m*p)^2 by linarith only [x,u])
  have h2 : 100000*B < 147000*A+147000+17943*w := Nat.lt_of_mul_lt_mul_right
    (show 100000*B*(m*p)^2 < (147000*A+147000+17943*w)*(m*p)^2 by linarith only [y,v])
  omega
end

section
lemma reader_top {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    (n d t : ℕ) (h : t ≤ d) :
    R n t * 10^d ≤ R n d * 10^t ∧ (R n d+1)*10^t ≤ (R n t+1)*10^d := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [reader_split rz rs n t b, pow_add]
  have e := reader_bound rz rs (n / 10^t) b
  have f := Nat.mul_le_mul_right (10^t) e
  have g := Nat.zero_le (R (n / 10^t) b * 10^t)
  constructor <;> linarith only [f,g]

lemma read_shift {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    {x t g : ℕ} (r y : ℕ) (hx : x < 10^t) (h : t ≤ g)
    (hfix : R x t = x) :
    10^t * R (x+10^g*y) (g+r) = x*(10^g*10^r) + 10^t * R y r := by
  have xg : x < 10^g := hx.trans_le (Nat.pow_le_pow_right (by decide) h)
  have hl : 10^t * R x g = x * 10^g := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [reader_const rz rs x t b hx, hfix, pow_add]; ring
  rw [reader_split rz rs (x+10^g*y) g r, ← reader_mod rz rs (x+10^g*y) g,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt xg, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt xg, zero_add]
  linear_combination (10:ℕ)^r * hl

lemma transported_window {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    {u v g r N : ℕ} (hg : 6 ≤ g)
    (ht : (7+10^g*u)^3=343+10^g*v)
    (pal : (Nat.digits 10 (7+10^g*u)).reverse = Nat.digits 10 (7+10^g*u))
    (cp : (Nat.digits 10 ((7+10^g*u)^3)).reverse = Nat.digits 10 ((7+10^g*u)^3))
    (len : (Nat.digits 10 (7+10^g*u)).length=N)
    (cl : (Nat.digits 10 ((7+10^g*u)^3)).length=3*N) (hd : g+r≤N) :
    ∃ a b : ℕ,
      10*a = 7*(10^g*10^r) + 10*R u r ∧
      1000*b = 343*(10^g*10^r) + 1000*R v r ∧
      a^3 < (b+1)*(10^g*10^r)^2 ∧ b*(10^g*10^r)^2 < (a+1)^3 := by
  have h := reader_window rz rs pal cp len cl hd
  rw [ht, pow_add] at h
  refine ⟨_,_,?_,?_,h⟩
  · exact read_shift rz rs (t:=1) r u (by decide) (by omega) (by simp [rs,rz])
  · exact read_shift rz rs (t:=3) r v (by decide) (by omega) (by
      rw [rs,rs,rs,rz]; decide)

lemma linear_difference {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    {u v g r : ℕ} (hg : 6 ≤ g) (hr : 0 < r) (hrg : r ≤ g)
    (h2 : r=1 ∨ u%10=2)
    (hw : ∃ a b : ℕ,
      10*a = 7*(10^g*10^r) + 10*R u r ∧
      1000*b = 343*(10^g*10^r) + 1000*R v r ∧
      a^3 < (b+1)*(10^g*10^r)^2 ∧ b*(10^g*10^r)^2 < (a+1)^3) :
    -165 ≤ 147*(R u r:ℤ)-100*(R v r:ℤ) ∧ 147*(R u r:ℤ)-100*(R v r:ℤ) ≤ 99 := by
  obtain ⟨a,b,ha,hb,lo,hi⟩ := hw
  have hm : 1000000 ≤ 10^g := Nat.pow_le_pow_right (show (0:ℕ)<10 by decide) hg
  refine early_diff (by positivity) ha hb lo hi ?_
  rcases h2 with e|e
  · refine early_small hm (by positivity) ?_ (reader_bound rz rs u r)
    rw [e]; omega
  · refine early_three hm (by positivity) (Nat.pow_le_pow_right (by decide) hrg) ?_
    have hs := (reader_top rz rs u r 1 hr).2
    simp [rs,rz,e] at hs
    omega

lemma quadratic_difference {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    {u v g : ℕ} (hg : 6 ≤ g)
    (h3 : R u 3=292) (h4 : R u 4≤2922)
    (hw : ∃ a b : ℕ,
      10*a = 7*(10^g*10^(g+3)) + 10*R u (g+3) ∧
      1000*b = 343*(10^g*10^(g+3)) + 1000*R v (g+3) ∧
      a^3 < (b+1)*(10^g*10^(g+3))^2 ∧ b*(10^g*10^(g+3))^2 < (a+1)^3) :
    -18090 < 147*(R u (g+3):ℤ)-100*(R v (g+3):ℤ) ∧
    147*(R u (g+3):ℤ)-100*(R v (g+3):ℤ) < -17805 := by
  obtain ⟨a,b,ha,hb,lo,hi⟩ := hw
  have hm : 1000000 ≤ 10^g := Nat.pow_le_pow_right (show (0:ℕ)<10 by decide) hg
  have hl : 292*10^(g+3) ≤ 1000*R u (g+3) := by
    have h := (reader_top rz rs u (g+3) 3 (by omega)).1
    rw [h3,mul_comm (R u _)] at h
    exact h
  have hu : 10000*(R u (g+3)+1) ≤ 2923*10^(g+3) := by
    have h := (reader_top rz rs u (g+3) 4 (by omega)).2
    rw [mul_comm (R u _+1)] at h
    exact h.trans (Nat.mul_le_mul_right _ (by omega))
  have he := late_diff hm (by positivity) (pow_add 10 g 3) hl hu ha hb lo hi
  omega
end

section
lemma shift_quotient (u p : ℕ) (hp : 0 < p) :
    147*u / p = 147*(u/p) + 147*(u%p)/p := by
  have h : 147*u = 147*(u%p) + p*(147*(u/p)) := by
    rw [mul_left_comm p 147, ← mul_add, Nat.mod_add_div]
  rw [h,Nat.add_mul_div_left _ _ hp,add_comm]

lemma carry_update (u p : ℕ) (hp : 0 < p) :
    let c := 147*(u%p)/p
    let j := u / p % 10
    (147*j+c)%10 = 147*u/p%10 ∧
      (147*j+c)/10 = 147*(u%(p*10))/(p*10) := by
  intro c j
  have e : 147*(u%(p*10))/p = 147*j+c := by
    unfold j c
    rw [Nat.mod_mul, mul_add, mul_left_comm 147 p, Nat.add_mul_div_left _ _ hp, add_comm]
  rw [← e]
  constructor
  · rw [← Nat.mod_mul_right_div_self (147*u) p 10, ← Nat.mul_mod_mod,
      Nat.mod_mul_right_div_self]
  · rw [Nat.div_div_eq_div_mul]

lemma trunc_congr {g v u : ℕ} (hv : v = 147*u+10^g*(21*u^2+10^g*u^3))
    {r : ℕ} (hr : r ≤ g) : v % 10^r = (147*u) % 10^r := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [hv,pow_add,mul_assoc (10^r),Nat.add_mul_mod_self_left]

lemma offset_congr {g v u : ℕ} (hg : 6 ≤ g)
    (hv : v = 147*u+10^g*(21*u^2+10^g*u^3)) (hu : u % 1000 = 292) :
    let p := 10^g
    (v/p)%1000 = (147*(u/p%1000)+147*(u%p)/p+21*292^2)%1000 := by
  let p := 10^g
  have hp : 0 < p := by unfold p; positivity
  have hz : p % 1000 = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 10 (by omega : 3≤g))
  change (v/p)%1000 = _
  change v = 147*u+p*(21*u^2+p*u^3) at hv
  rw [hv,Nat.add_mul_div_left _ _ hp, shift_quotient u p hp]
  have a : (21*u^2+p*u^3)%1000 = 21*292^2%1000 := by
    rw [Nat.add_mod, Nat.mul_mod p, hz, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod,
        Nat.mul_mod 21, Nat.pow_mod u, hu, ← Nat.mul_mod]
  rw [Nat.add_mod _ (21*u^2+p*u^3),a,←Nat.add_mod]
  rw [Nat.add_mod, Nat.add_mod (147*_) (147*_/_), Nat.mul_mod 147 (u/p)]
  dsimp only [p]
  omega
end

section
/- The six states below also occur in @bdharris26's linear block test
in PR 206840. Here we follow them into the quadratic region and force
the three new digits as well as the state just before them. -/
lemma linear_table :
    ∀ p ∈ ([(0,0),(29,-106),(135,63),(42,24),(4,40),(33,-66)] : List (ℕ × ℤ)), ∀ j : Fin 10,
    let h := 147*j.val + p.1
    let D := 10*p.2 + 147*(j.val:ℤ) - 100*((h%10:ℕ):ℤ)
    (-165 : ℤ) ≤ D → D ≤ 99 →
    (j.val = 0 ∨ j.val = 2 ∨ j.val = 9) ∧
    (h/10, D) ∈ ([(0,0),(29,-106),(135,63),(42,24),(4,40),(33,-66)] : List (ℕ × ℤ)) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma four_digits :
    ∀ h t j : Fin 10, let y := 1000*h.val+100*t.val+10*j.val+2
    let rev := fun x : ℕ => 1000*(x%10) + 100*(x/10%10) + 10*(x/100%10) + x/1000%10
    let D := 147*(rev y:ℤ)-100*(rev (147*y):ℤ)
    y%10=2 → -165 ≤ D → D ≤ 99 → y=292 ∨ y=2292 := by
  decide +kernel

lemma low_four :
    ∀ j : Fin 10000, let y := j.val
    let rev := fun x : ℕ => 1000*(x%10) + 100*(x/10%10) + 10*(x/100%10) + x/1000%10
    let D := 147*(rev y:ℤ)-100*(rev (147*y):ℤ)
    y%10=2 → -165 ≤ D → D ≤ 99 → y=292 ∨ y=2292 := by
  intro j y rev D h2
  have e : y = 1000*(j.val/1000)+100*(j.val/100%10)+10*(j.val/10%10)+2 := by
    dsimp only [y] at *; omega
  dsimp only [D,rev]
  rw [e]
  exact four_digits ⟨j.val/1000,by omega⟩ ⟨j.val/100%10,by omega⟩ ⟨j.val/10%10,by omega⟩ (by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
lemma cube_digits :
    ∀ p ∈ ([(0,0),(29,-106),(135,63),(42,24),(4,40),(33,-66)] : List (ℕ × ℤ)), ∀ h t a : Fin 10, let x := 100*h.val+10*t.val+a.val
    let rev := fun x : ℕ => 100*(x%10) + 10*(x/10%10) + x/100%10
    let D := 1000*p.2 + 147*(rev x : ℤ) -
      100*(rev (147*x+p.1+21*292^2) : ℤ)
    (-18090 : ℤ) < D → D < -17805 →
    p.1=135 ∧ p.2=63 ∧ (x=480 ∨ x=680) := by
  decide +kernel

lemma nonlinear_table :
    ∀ p ∈ ([(0,0),(29,-106),(135,63),(42,24),(4,40),(33,-66)] : List (ℕ × ℤ)), ∀ j : Fin 1000,
    let rev := fun x : ℕ => 100*(x%10) + 10*(x/10%10) + x/100%10
    let D := 1000*p.2 + 147*(rev j.val : ℤ) -
      100*(rev (147*j.val+p.1+21*292^2) : ℤ)
    (-18090 : ℤ) < D → D < -17805 →
    p.1=135 ∧ p.2=63 ∧ (j.val=480 ∨ j.val=680) := by
  intro p hp j rev D
  have e : j.val = 100*(j.val/100)+10*(j.val/10%10)+j.val%10 := by omega
  dsimp only [D,rev]
  rw [e]
  exact cube_digits p hp ⟨j.val/100,by omega⟩ ⟨j.val/10%10,by omega⟩ ⟨j.val%10,by omega⟩
end

section
lemma reader_three {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    (u : ℕ) :
    R u 3 = 100*(u%10)+10*(u/10%10)+u/100%10 := by
  rw [rs,rs,rs,rz]
  simp only [pow_zero,Nat.div_one,pow_one,show 10^2=100 by decide]
  ring

lemma reader_four {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    (u : ℕ) :
    R u 4 = 1000*(u%10)+100*(u/10%10)+10*(u/100%10)+u/1000%10 := by
  rw [rs, reader_three rz rs, show 10^3=1000 by decide]
  ring

lemma reader_as_linear {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    {u v g r : ℕ} (hv : v=147*u+10^g*(21*u^2+10^g*u^3))
    (hr : r ≤ g) : R v r = R (147*u) r := by
  rw [← reader_mod rz rs v r, trunc_congr hv hr, reader_mod rz rs]

lemma force_units {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    {u v g : ℕ} (hg : 6 ≤ g)
    (hv : v=147*u+10^g*(21*u^2+10^g*u^3)) (hu : u%10 ≠ 0)
    (h : -165 ≤ 147*(R u 1:ℤ)-100*(R v 1:ℤ) ∧ 147*(R u 1:ℤ)-100*(R v 1:ℤ) ≤ 99) :
    u%10 = 2 := by
  rw [reader_as_linear rz rs hv (by omega : 1 ≤ g)] at h
  simp only [rs,rz,Nat.div_one,pow_zero,mul_zero,zero_add] at h
  rw [← Nat.mul_mod_mod] at h
  have one : ∀ j : Fin 10, j.val ≠ 0 →
      -165 ≤ 147*(j.val:ℤ)-100*(((147*j.val)%10:ℕ):ℤ) ∧
      147*(j.val:ℤ)-100*(((147*j.val)%10:ℕ):ℤ) ≤ 99 → j.val=2 := by decide +kernel
  exact one ⟨_,Nat.mod_lt u (by decide : 0<10)⟩ hu h

lemma force_four {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    {u v g : ℕ} (hg : 6 ≤ g)
    (hv : v=147*u+10^g*(21*u^2+10^g*u^3)) (hu : u%10 = 2)
    (h : -165 ≤ 147*(R u 4:ℤ)-100*(R v 4:ℤ) ∧ 147*(R u 4:ℤ)-100*(R v 4:ℤ) ≤ 99) :
    (u%10000=292 ∨ u%10000=2292) ∧ u%1000=292 ∧ u/10%10=9 ∧ R u 3=292 ∧ R u 4≤2922 := by
  have aux := reader_as_linear rz rs hv (by omega : 4 ≤ g)
  rw [aux, ← reader_mod rz rs u 4, ← reader_mod rz rs (147*u) 4,
    ← Nat.mul_mod_mod, reader_mod rz rs (147*(u%10^4)) 4] at h
  rw [reader_four rz rs, reader_four rz rs, show 10^4=10000 by decide] at h
  have fin := low_four ⟨u%10000,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) h.1 h.2
  dsimp only at fin
  rw [reader_three rz rs, reader_four rz rs]
  omega

lemma propagate_state {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    {u v g : ℕ}
    (hv : v=147*u+10^g*(21*u^2+10^g*u^3)) {a : ℕ} (ha : a≤g)
    (bounds : ∀ r, 0<r → r≤a →
      -165 ≤ 147*(R u r:ℤ)-100*(R v r:ℤ) ∧ 147*(R u r:ℤ)-100*(R v r:ℤ) ≤ 99) :
    (∀ d < a, u/10^d%10=0 ∨ u/10^d%10=2 ∨ u/10^d%10=9) ∧
    (147*(u%10^a)/10^a,147*(R u a:ℤ)-100*(R v a:ℤ)) ∈ ([(0,0),(29,-106),(135,63),(42,24),(4,40),(33,-66)] : List (ℕ × ℤ)) := by
  induction a with
  | zero =>
    refine ⟨by simp,?_⟩
    rw [rz,rz]
    simp [Nat.mod_one]
  | succ a ih =>
    obtain ⟨digits,prior⟩ := ih (by omega) (fun r hr hb => bounds r hr (by omega))
    have e := bounds (a+1) (by omega) le_rfl
    have hc := carry_update u (10^a) (by positivity)
    dsimp only at hc
    have rel :
        147*(R u (a+1):ℤ)-100*(R v (a+1):ℤ) =
        10*(147*(R u a:ℤ)-100*(R v a:ℤ)) + 147*((u/10^a%10:ℕ):ℤ)
        -100*(((147*(u/10^a%10)+147*(u%10^a)/10^a)%10:ℕ):ℤ) := by
      rw [reader_as_linear rz rs hv ha,
        reader_as_linear rz rs hv (by omega : a ≤ g), rs u a, rs (147*u) a, hc.1]
      push_cast
      ring
    rw [rel] at e
    obtain ⟨last,after⟩ := linear_table _ prior ⟨u/10^a%10,Nat.mod_lt _ (by decide)⟩ e.1 e.2
    constructor
    · intro d hd
      by_cases h : d=a
      · subst d
        exact last
      · exact digits d (by omega)
    · rw [rel,pow_succ,← hc.2]
      exact after
end

section
lemma quadratic_digits {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    {u v g : ℕ} (hg : 6 ≤ g)
    (hv : v=147*u+10^g*(21*u^2+10^g*u^3))
    (hu : u%1000=292)
    (start : (147*(u%10^g)/10^g,147*(R u g:ℤ)-100*(R v g:ℤ)) ∈ ([(0,0),(29,-106),(135,63),(42,24),(4,40),(33,-66)] : List (ℕ × ℤ)))
    (h : -18090 < 147*(R u (g+3):ℤ)-100*(R v (g+3):ℤ) ∧
     147*(R u (g+3):ℤ)-100*(R v (g+3):ℤ)< -17805) :
    147*(u%10^g)/10^g = 135 ∧
      (u/10^g%1000=480 ∨ u/10^g%1000=680) := by
  let z := u/10^g%1000
  let c := 147*(u%10^g)/10^g
  have ur : R (u/10^g) 3 = R z 3 := (reader_mod rz rs _ 3).symm
  have vr : R (v/10^g) 3 = R (147*z+c+21*292^2) 3 := by
    rw [← reader_mod rz rs (v/10^g) 3, show 10^3=1000 by decide, offset_congr hg hv hu]
    exact reader_mod rz rs _ 3
  rw [reader_split rz rs u g 3,reader_split rz rs v g 3,ur,vr] at h
  have step := nonlinear_table _ start ⟨z,Nat.mod_lt _ (by decide)⟩
  dsimp only at step
  rw [reader_three rz rs,reader_three rz rs] at h
  dsimp only [c] at h
  push_cast at h
  have hs : c=135 ∧ 147*(R u g:ℤ)-100*(R v g:ℤ)=63 ∧ (z=480 ∨ z=680) := by
    apply step <;> push_cast <;> linarith only [h.1,h.2]
  exact ⟨hs.1,hs.2.2⟩

lemma previous_pair {g u : ℕ} (hg : 6 ≤ g)
    (hc : 147*(u%10^g)/10^g=135)
    (hd : ∀ d < g, u/10^d%10=0 ∨ u/10^d%10=2 ∨ u/10^d%10=9) :
    u/10^(g-2)%100 = 92 := by
  let p := 10^(g-2)
  let z := u%10^g
  have hp : 0 < p := by dsimp [p]; positivity
  have h : 10^g = p*100 := by
    dsimp [p]
    rw [show (100:ℕ)=10^2 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
  have lo : 135*(p*100) ≤ 147*z := by
    rw [← h]
    exact (Nat.le_div_iff_mul_le (by positivity)).mp hc.ge
  have hi : 147*z < 136*(p*100) := by
    rw [← h]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (by dsimp only [z]; omega)
  have a : 91 ≤ z/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have b : z/p < 93 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  have w : z/p = u/p%100 := by
    dsimp only [z]
    rw [h, Nat.mod_mul_right_div_self]
  have hval : u/p%10=0 ∨ u/p%10=2 ∨ u/p%10=9 := hd (g-2) (by omega)
  change u/p%100=92
  omega
end

section
lemma gap_zeros {g r : ℕ} (u : ℕ) (hr : 1≤r) (h : r < g) :
    (7+10^g*u)/10^r%10 = 0 := by
  have e : 7 < 10^r := lt_of_lt_of_le (by decide : 7 < 10^1) (Nat.pow_le_pow_right (by decide) hr)
  obtain ⟨a,he⟩ := Nat.exists_eq_add_of_le h
  rw [he,pow_add,pow_succ, mul_assoc, mul_assoc,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt e, zero_add,
    Nat.mul_mod_right]

lemma after_gap {g : ℕ} (hg : 6≤g) (u r : ℕ) :
    (7+10^g*u)/10^(g+r) = u/10^r := by
  have e : 7 < 10^g := lt_of_lt_of_le (by decide : 7 < 10^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt e, zero_add]

lemma first_length {g u N : ℕ} (hg : 6 ≤ g) (hN : g<N)
    (pal : (Nat.digits 10 (7+10^g*u)).reverse = Nat.digits 10 (7+10^g*u))
    (len : (Nat.digits 10 (7+10^g*u)).length=N)
    (hd : ∀ d < min g (N-g), u/10^d%10=0 ∨ u/10^d%10=2 ∨ u/10^d%10=9) :
    2*g < N := by
  by_contra! short
  have first := digit_reflect pal len (show 0<N by omega)
  have e : (7+10^g*u)%10=7 := by
    obtain ⟨b,he⟩ := Nat.exists_eq_add_of_le (show 1≤g by omega)
    rw [he,pow_add,pow_one,mul_assoc,Nat.add_mul_mod_self_left]
  rw [pow_zero,Nat.div_one,e,Nat.sub_zero,show N-1 = g+(N-1-g) by omega, after_gap hg] at first
  have last := hd (N-1-g) (by omega)
  omega

lemma second_length {g u N : ℕ} (hg : 6 ≤ g) (hN : 2*g<N)
    (pal : (Nat.digits 10 (7+10^g*u)).reverse = Nat.digits 10 (7+10^g*u))
    (len : (Nat.digits 10 (7+10^g*u)).length=N)
    (h2 : u%10=2) (h9 : u/10%10=9) :
    2*g+3 ≤ N := by
  by_contra! short
  have eq := digit_reflect pal len (show g+1<N by omega)
  rw [after_gap hg u 1,pow_one,h9] at eq
  rcases (show N-1-(g+1)<g ∨ N-1-(g+1)=g by omega) with h|h
  · rw [gap_zeros u (by omega) h] at eq
    omega
  · have he := after_gap hg u 0
    rw [add_zero,pow_zero,Nat.div_one] at he
    rw [h,he,h2] at eq
    omega

lemma final_length {g u N : ℕ} (hg : 6 ≤ g) (hN : 2*g+3≤N)
    (pal : (Nat.digits 10 (7+10^g*u)).reverse = Nat.digits 10 (7+10^g*u))
    (len : (Nat.digits 10 (7+10^g*u)).length=N)
    (hd : ∀ d < g, u/10^d%10=0 ∨ u/10^d%10=2 ∨ u/10^d%10=9)
    (hf : u/10^g%1000=480 ∨ u/10^g%1000=680) :
    4*g+5 ≤ N := by
  by_contra! short
  let v := 7+10^g*u
  let d := N-1-(2*g+2)
  have eq : v/10^(2*g+2)%10=v/10^d%10 := digit_reflect pal len (by omega)
  have lo : 0≤d ∧ d<2*g+2 := by dsimp [d];omega
  have upper (j : ℕ) : v/10^(2*g+j) = u/10^g/10^j := by
    rw [show 2*g+j=g+(g+j) by omega,after_gap hg u, pow_add,Nat.div_div_eq_div_mul]
  rw [upper 2,show 10^2=100 by decide] at eq
  by_cases z : d=0
  · have e : v%10=7 := by
      dsimp [v]
      obtain ⟨b,he⟩ := Nat.exists_eq_add_of_le (show 1≤g by omega)
      rw [he,pow_add,pow_one,mul_assoc,Nat.add_mul_mod_self_left]
    rw [z,pow_zero,Nat.div_one,e] at eq
    omega
  by_cases h : d<g
  · have hz : v/10^d%10=0 := gap_zeros u (by omega) h
    omega
  by_cases h' : d<2*g
  · have hz : v/10^d=u/10^(d-g) := by
      rw [show d=g+(d-g) by omega, after_gap hg u, show g+(d-g)-g=d-g by omega]
    have t := hd (d-g) (by omega)
    omega
  rcases (show d=2*g+0 ∨ d=2*g+1 by omega) with e|e
  · rw [e,upper,pow_zero,Nat.div_one] at eq
    omega
  · rw [e,upper,pow_one] at eq
    omega
end

section
/-- The internal digits on either side of twice the first gap. The input
digit 7 is at index 0. The reading direction is from low to high. -/
theorem doubled_gap {g u N : ℕ} (hg : 6 ≤ g) (hu : u%10 ≠ 0)
    (pal : (Nat.digits 10 (7+10^g*u)).reverse = Nat.digits 10 (7+10^g*u))
    (cp : (Nat.digits 10 ((7+10^g*u)^3)).reverse = Nat.digits 10 ((7+10^g*u)^3))
    (len : (Nat.digits 10 (7+10^g*u)).length=N)
    (cl : (Nat.digits 10 ((7+10^g*u)^3)).length=3*N) :
    4*g+5 ≤ N ∧ (u%10000=292 ∨ u%10000=2292) ∧
    (∀ d < g, u/10^d%10=0 ∨ u/10^d%10=2 ∨ u/10^d%10=9) ∧
    u/10^(g-2)%100=92 ∧
    (u/10^g%1000=480 ∨ u/10^g%1000=680) := by
  obtain ⟨R,rz,rs⟩ := reader_exists
  let v := 147*u+10^g*(21*u^2+10^g*u^3)
  have hv : v = 147*u+10^g*(21*u^2+10^g*u^3) := rfl
  have ht : (7+10^g*u)^3=343+10^g*v := by unfold v; ring
  have hN : g<N := by
    rw [← len, Nat.lt_digits_length_iff (by decide : 1<10)]
    have z : 0 < u := by omega
    exact (Nat.le_mul_of_pos_right _ z).trans (Nat.le_add_left _ _)
  have win := fun (r : ℕ) (h : g+r≤N) =>
    transported_window rz rs hg ht pal cp len cl h
  have h1 := linear_difference rz rs hg (by decide : 0<1) (by omega) (Or.inl rfl)
    (win 1 (by omega))
  have h2 := force_units rz rs hg hv hu h1
  have bnd := fun (r : ℕ) (h : 0<r) (e : r ≤ min g (N-g)) =>
    linear_difference rz rs hg h (by omega) (Or.inr h2) (win r (by omega))
  obtain ⟨digits,state⟩ := propagate_state rz rs hv (min_le_left g (N-g)) bnd
  have long := first_length hg hN pal len digits
  rw [min_eq_left (show g≤N-g by omega)] at digits state
  obtain ⟨low,three,nine,h3,h4⟩ := force_four rz rs hg hv h2 (bnd 4 (by decide) (by omega))
  have next := second_length hg long pal len h2 nine
  have late := quadratic_difference rz rs hg h3 h4 (win (g+3) (by omega))
  obtain ⟨pair,block⟩ := quadratic_digits rz rs hg hv three state late
  exact ⟨final_length hg next pal len digits block,low,digits,previous_pair hg pair digits,block⟩
end

section
-- The two rows converging to .73, adapted from the proof by @LRC07.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f23a6273c49b4082ce40740c7b71fd35e03b978c/proofs/oeis-a191355.R1.H2.R2.H2.lean#L151-L171 (via LTS Wiki)
/-- The first nonlinear term in (s+73) vanishes modulo 100 times L. -/
lemma carry {s z l : ℕ} (hz : 1000000 ≤ z) (hl : 1≤l)
    (hs : s+73=100000*z*l) :
    s^3/(1000000*z)%10 = (15987*l-1)/10%10 := by
  have ge : 146 ≤ s := by nlinarith
  let L := 100000*z
  let k := 1000*z*l*l*(s-146)
  have eq : s^3+389017=L*(100*k+15987*l) := by
    calc
      s^3+389017 = (s+73)^2*(s-146)+15987*(s+73) := by
        obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le ge
        rw [ht,Nat.add_sub_cancel_left];ring
      _ = _ := by rw [hs];unfold L k;ring
  have hL : 389017 < L := by unfold L;omega
  have h : s^3 / L = 100*k+15987*l-1 := by
    apply ((Nat.div_mod_unique (a:=s^3) (d:=100*k+15987*l-1) (c:=L-389017)
      (by omega : 0<L)).mpr _).1
    have m : L ≤ L*(100*k+15987*l) := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_sub, Nat.mul_one]
    omega
  rw [show 1000000*z=L*10 by unfold L;ring,←Nat.div_div_eq_div_mul,h]
  rw [show (100*k+15987*l-1)/10=(15987*l-1)/10+10*k by omega,Nat.add_mul_mod_self_left]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f23a6273c49b4082ce40740c7b71fd35e03b978c/proofs/oeis-a191355.R1.H2.R2.H2.lean#L175-L194 (via LTS Wiki)
/-- Integer bounds for the slope of the cube on this very short interval. -/
lemma slope {a b z A B : ℕ} (hz : 1000000 ≤ z) (_hA : 1 ≤ A) (ha : A ≤ 30)
    (ea : a + A = 7300000*z) (eb : b + B = 3890170*z)
    (lo : a^3 < (b+1)*(10000000*z)^2) (hi : b*(10000000*z)^2 < (a+1)^3) :
    10000*B < 15987*A+10000 ∧ 15987*(A-1) ≤ 10000*B := by
  rw [Nat.mul_sub,Nat.mul_one,Nat.sub_le_iff_le_add]
  zify at *
  rw [show (a:ℤ)=7300000*z-A by linarith,show (b:ℤ)=3890170*z-B by linarith] at lo hi
  constructor
  · by_contra! bad
    have e := mul_le_mul_of_nonneg_right bad (sq_nonneg (z:ℤ))
    have g := mul_nonneg (sq_nonneg (A:ℤ)) (by linarith : 0≤3*7300000*(z:ℤ)-A)
    linarith only [lo,e,g]
  · by_contra! bad
    have e := mul_le_mul_of_nonneg_right (show 10000*(B:ℤ)+15987+1 ≤ 15987*A by omega)
      (sq_nonneg (z:ℤ))
    have l : ((A:ℤ)-1)^2 ≤ 900 := by nlinarith
    have err := mul_le_mul_of_nonneg_right l (by linarith : 0≤(z:ℤ))
    have k := mul_le_mul_of_nonneg_right hz (by linarith : 0≤(z:ℤ))
    have p : 0≤((A:ℤ)-1)^3 := pow_nonneg (by linarith) _
    linarith only [hi,e,err,k,p,hz]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f23a6273c49b4082ce40740c7b71fd35e03b978c/proofs/oeis-a191355.R1.H2.R2.H2.lean#L204-L210 (via LTS Wiki)
lemma transitions : ∀ r ∈ ([(10,1,1),(8,3,5)] : List (ℕ × ℕ × ℕ)), ∀ i : Fin 10,
    let l := r.1+10*i.val
    let A := 10*r.2.1-i.val
    let B := 10*r.2.2-((15987*l-1)/10%10)
    10000*B < 15987*A+10000 ∧ 15987*(A-1) ≤ 10000*B →
      (l/10,A,B) ∈ ([(10,1,1),(8,3,5)] : List (ℕ × ℕ × ℕ)) ∧ l=10*(l/10) := by
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f23a6273c49b4082ce40740c7b71fd35e03b978c/proofs/oeis-a191355.R1.H2.R2.H2.lean#L212-L250 (via LTS Wiki)
lemma frozen_step {z s a b : ℕ} (hz : 1000000 ≤ z)
    (h : ∃ r ∈ ([(10,1,1),(8,3,5)] : List (ℕ × ℕ × ℕ)),
      s+73=100000*z*r.1 ∧ a+r.2.1=730000*z ∧ b+r.2.2=389017*z)
    (i : Fin 10) :
    let t := s+1000000*z*i.val
    let x := 10*a+i.val
    let y := 10*b+t^3/(1000000*z)%10
    x^3 < (y+1)*(10000000*z)^2 → y*(10000000*z)^2 < (x+1)^3 →
    ∃ r ∈ ([(10,1,1),(8,3,5)] : List (ℕ × ℕ × ℕ)), t+73=100000*(10*z)*r.1 ∧
      x+r.2.1=730000*(10*z) ∧ y+r.2.2=389017*(10*z) := by
  intro t x y lo hi
  obtain ⟨r,hr,hs,ha,hb⟩ := h
  let l := r.1+10*i.val
  let A := 10*r.2.1-i.val
  let B := 10*r.2.2-((15987*l-1)/10%10)
  have bounds : 1 ≤ r.1 ∧ 1 ≤ r.2.1 ∧ r.2.1 ≤ 3 ∧ 1 ≤ r.2.2 := by
    simp at hr
    rcases hr with rfl|rfl <;> decide
  have e : t+73=100000*z*l := by
    unfold l t
    rw [add_right_comm,hs]
    ring
  have cub := carry hz (by unfold l;omega : 1≤l) e
  have ea : x + A = 7300000*z := by unfold x A; omega
  have eb : y + B = 3890170*z := by
    unfold y B
    rw [cub]
    omega
  have test := slope hz (by unfold A;omega) (by unfold A;omega) ea eb lo hi
  obtain ⟨mem,eq⟩ := transitions r hr i test
  refine ⟨(l/10,A,B),mem,?_,?_,?_⟩
  · change t+73=100000*(10*z)*(l/10)
    change l=10*(l/10) at eq
    rw [e]
    calc
      _ = 100000*z*(10*(l/10)) := congrArg (fun a => 100000*z*a) eq
      _ = _ := by ring
  · change x+A=_
    omega
  · change y+B=_
    omega
end

section
lemma grow_state {R : ℕ → ℕ → ℕ}
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    (n d : ℕ) :
    let p := 10^d
    let j := n/p%10
    n%10^(d+1)=n%p+p*j ∧
    R n (d+1) = 10*R n d+j ∧
    R (n^3) (d+1)=10*R (n^3) d+(n%p+p*j)^3/p%10 := by
  intro p j
  have he : n%p+p*j=n%(p*10) := Nat.mod_mul.symm
  refine ⟨?_,rs _ _,?_⟩
  · rw [pow_succ];exact he.symm
  · rw [rs, he, ←Nat.mod_mul_right_div_self ((n%(p*10))^3) p 10,
      ←Nat.pow_mod,Nat.mod_mul_right_div_self]

lemma end_eq {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    {n N : ℕ} (pal : (Nat.digits 10 n).reverse = Nat.digits 10 n)
    (len : (Nat.digits 10 n).length=N) : n%10^N=R n N := by
  have h := (Nat.digits_length_le_iff (by decide : 1<10) n).mp len.le
  rw [reader_from_high rz rs pal len le_rfl,Nat.mod_eq_of_lt h,Nat.sub_self,pow_zero,Nat.div_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f84ae4dea18d8da153546a08e29fb3dae9ed0497/proofs/oeis-a191355.R1.H2.R2.H2.lean#L253-L285 (via LTS Wiki)
lemma frozen_impossible {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    {n N d z : ℕ} (pal : (Nat.digits 10 n).reverse = Nat.digits 10 n)
    (cp : (Nat.digits 10 (n^3)).reverse = Nat.digits 10 (n^3))
    (len : (Nat.digits 10 n).length=N) (cl : (Nat.digits 10 (n^3)).length=3*N)
    (hd : d ≤ N) (hz : 1000000 ≤ z) (hP : 10^d=1000000*z)
    (state : ∃ r ∈ ([(10,1,1),(8,3,5)] : List (ℕ × ℕ × ℕ)),
        n%10^d+73=100000*z*r.1 ∧ R n d+r.2.1=730000*z ∧ R (n^3) d+r.2.2=389017*z) :
    False := by
  generalize he : N-d = f
  induction f generalizing d z with
  | zero =>
    obtain rfl : d = N := by omega
    obtain ⟨q,hq,hs,ha,_⟩ := state
    have e := end_eq rz rs pal len
    simp at hq
    rcases hq with rfl | rfl <;> dsimp only at hs ha <;> omega
  | succ f ih =>
    have hx : d+1 ≤ N := by omega
    have hw := reader_window rz rs pal cp len cl hx
    obtain ⟨hs,ha,hb⟩ := grow_state rs n d
    have em : 10^(d+1)=10000000*z := by rw [pow_succ,hP];ring
    rw [ha,hb,em,hP] at hw
    rw [hP] at state
    have next := frozen_step hz state ⟨n/(1000000*z)%10,Nat.mod_lt _ (by decide)⟩ hw.1 hw.2
    refine ih (d:=d+1) (z:=10*z) hx (by omega) (by omega) ?_ (by omega)
    rw [ha,hb,hs,hP]
    exact next
end

section
/-- Split the finite cube computations at certified intermediate nodes.
Every shortcut must be proved for exactly the four values at that node. -/
lemma certify (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
    (stop : ℕ → ℕ → ℕ → ℕ → Bool)
    (good : ∀ p s a b, stop p s a b = true → P p s a b)
    (k p s a b : ℕ)
    (ok : Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
      (fun _ _ _ _ => false)
      (fun _ next p s a b => stop p s a b ||
        ((decide (p < 10000000) || s != a) && (List.range 10).all (fun j =>
          let t := s+p*j
          let x := 10*a+j
          let y := 10*b+t^3/p%10
          !decide (x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3) ||
          next (10*p) t x y))) k p s a b = true) : P p s a b := by
  induction k generalizing p s a b with
  | zero => contradiction
  | succ k ih =>
    dsimp only at ok
    simp only [Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ok
    rcases ok with h | ⟨finish,next⟩
    · exact good _ _ _ _ h
    apply step _ _ _ _ finish
    intro j hj t x y valid
    apply ih
    have choice := List.all_eq_true.mp next j (List.mem_range.mpr hj)
    dsimp only [t,x,y] at valid
    simpa only [valid.1,valid.2,and_self,decide_true,Bool.not_true,Bool.false_or] using choice

lemma from_root {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
  (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    {n N : ℕ} (h7 : n%10=7) (hN : 7≤N)
    (pal : (Nat.digits 10 n).reverse = Nat.digits 10 n)
    (cp : (Nat.digits 10 (n^3)).reverse = Nat.digits 10 (n^3))
    (len : (Nat.digits 10 n).length=N) (cl : (Nat.digits 10 (n^3)).length=3*N)
    (cert : ∀ P : ℕ → ℕ → ℕ → ℕ → Prop,
      ∀ (_step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b), ∀ (_base : ∀ a b, P 100000000000000000 7 a b)
    (_f1 : P 1000000000000 999999999927 729999999999 389016999999)
    (_f2 : P 1000000000000 799999999927 729999999997 389016999995), P 10 7 7 3) :
    n%10^17 = 7 := by
  let P := fun p s a b : ℕ => ∀ d≤N, 10^d=p → n%10^d=s → R n d=a → R (n^3) d=b → n%10^17=7
  have step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b := by
    intro p s a b finish next d hd ep es ea eb
    subst p s a b
    have hs : d<N := by
      by_contra! he
      obtain rfl : d=N := by omega
      have hP : 10000000≤10^d := Nat.pow_le_pow_right (show 0<10 by decide) hN
      have heq := end_eq rz rs pal len
      rcases finish with q|q <;> omega
    obtain ⟨h1,h2,h3⟩ := grow_state rs n d
    specialize next (n/10^d%10) (Nat.mod_lt _ (by decide))
    dsimp only at next
    rw [←h3, ←h2, ←h1, mul_comm 10 (10^d), ←pow_succ] at next
    exact next (reader_window rz rs pal cp len cl hs) (d+1) hs rfl rfl rfl rfl
  have root : P 10 7 7 3 := by
    refine cert P step ?_ ?_ ?_
    · intro _ _ d _ hp es _ _
      change 10^d=10^17 at hp
      rwa [←hp]
    · intro d hd hp es ea eb
      exfalso
      apply frozen_impossible rz rs pal cp len cl hd (le_refl 1000000) hp
      exact ⟨(10,1,1),by decide,by dsimp; omega,by dsimp; omega,by dsimp; omega⟩
    · intro d hd hp es ea eb
      exfalso
      apply frozen_impossible rz rs pal cp len cl hd (le_refl 1000000) hp
      exact ⟨(8,3,5),by decide,by dsimp; omega,by dsimp; omega,by dsimp; omega⟩
  have h3 : n^3%10=3 := by rw [Nat.pow_mod,h7]
  apply root 1 (by omega) rfl h7 <;> simp only [rs,rz,pow_zero,Nat.div_one,h7,h3,mul_zero,zero_add]
end

section
-- Subtree boundaries are certified by the preceding lemmas.
-- Every step tests all ten digits using the exact cube interval.

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_0 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
     : P (10^43) 2000290868092000000000002920000000000000007 7000000000000000292000000000002908680920002 3430000000000000429240000000004293666392404 := by
  refine certify P step (fun _ _ _ _ =>
      false) ?_ 159 _ _ _ _ ?_
  · intro p s a b h
    contradiction
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_1 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
     : P (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 49619912268687100501105031677530311426673619615613962650271676736050455041021107913849125152628435792095852046309162787390905340104279031189140434225792456245267964652608758461444167403793772296116372106921064198690643590521137469213320232990336884209235376901146276152624856222039239213286057696993872132373524159886739798188725276730000292290868092000000000002920000000000000007 70000000000000002920000000000029086809229200003767252788189793768895142537323127839969675068231293293022265842625167264110967353290248863309923202331296473112509534609689146012960127361169227739730476144416485780625646976254265429752243404198113097240104350909378726190364025859029753482625152194831970112014055405063767617205626931651691637662411303577613050110500178686221991694 34300000000000004292400000000042936663966924009107557591308103143585366390382183546284736552580374603664413568740825080640962325674834624261798852342028759667174280761756743779912833784558190763946361869104118350996815105758138238007465625254362994644009763408956336942070801207191570287690915953771295387716992868168890283034333178100576668684379404018786455605108986493806765568 := by
  refine certify P step (fun _ _ _ _ =>
      false) ?_ 188 _ _ _ _ ?_
  · intro p s a b h
    contradiction
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_2 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
    (_base : ∀ a b, P 100000000000000000 7 a b)
    (_f1 : P 1000000000000 999999999927 729999999999 389016999999)
    (_f2 : P 1000000000000 799999999927 729999999997 389016999995) : P (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 426673619615613962650271676736050455041021107913849125152628435792095852046309162787390905340104279031189140434225792456245267964652608758461444167403793772296116372106921064198690643590521137469213320232990336884209235376901146276152624856222039239213286057696993872132373524159886739798188725276730000292290868092000000000002920000000000000007 700000000000000029200000000000290868092292000037672527881897937688951425373231278399696750682312932930222658426251672641109673532902488633099232023312964731125095346096891460129601273611692277397304761444164857806256469762542654297522434041981130972401043509093787261903640258590297534826251521948319701120140554050637676172056269316516916376624 343000000000000042924000000000429366639669240091075575913081031435853663903821835462847365525803746036644135687408250806409623256748346242617988523420287596671742807617567437799128337845581907639463618691041183509968151057581382380074656252543629946440097634089563369420708012071915702876909159537712953877169928681688902830343331781005766686843 := by
  refine certify P step (fun p s a b =>
      decide ((p = 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ∧ s = 49619912268687100501105031677530311426673619615613962650271676736050455041021107913849125152628435792095852046309162787390905340104279031189140434225792456245267964652608758461444167403793772296116372106921064198690643590521137469213320232990336884209235376901146276152624856222039239213286057696993872132373524159886739798188725276730000292290868092000000000002920000000000000007 ∧ a = 70000000000000002920000000000029086809229200003767252788189793768895142537323127839969675068231293293022265842625167264110967353290248863309923202331296473112509534609689146012960127361169227739730476144416485780625646976254265429752243404198113097240104350909378726190364025859029753482625152194831970112014055405063767617205626931651691637662411303577613050110500178686221991694 ∧ b = 34300000000000004292400000000042936663966924009107557591308103143585366390382183546284736552580374603664413568740825080640962325674834624261798852342028759667174280761756743779912833784558190763946361869104118350996815105758138238007465625254362994644009763408956336942070801207191570287690915953771295387716992868168890283034333178100576668684379404018786455605108986493806765568))) ?_ 116 _ _ _ _ ?_
  · intro p s a b h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    · exact subtree_1 P step
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_3 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
     : P (10^239) 60434225792456245267964652608758461444167403793772296116372106921064198690643590521137469213320232990336884209235376901146276152624856222039239213286057696993872132373524159886739798188725276730000292290868092000000000002920000000000000007 70000000000000002920000000000029086809229200003767252788189793768895142537323127839969675068231293293022265842625167264110967353290248863309923202331296473112509534609689146012960127361169227739730476144416485780625646976254265429752243406 34300000000000004292400000000042936663966924009107557591308103143585366390382183546284736552580374603664413568740825080640962325674834624261798852342028759667174280761756743779912833784558190763946361869104118350996815105758138238007465629 := by
  refine certify P step (fun _ _ _ _ =>
      false) ?_ 198 _ _ _ _ ?_
  · intro p s a b h
    contradiction
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_4 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
     : P (10^203) 24167403793772296116372106921064198690643590521137469213320232990336884209235376901146276152624856222039239213286057696993872132373524159886739798188725276730000292290868092000000000002920000000000000007 70000000000000002920000000000029086809229200003767252788189793768895142537323127839969675068231293293022265842625167264110967353290248863309923202331296473112509534609689146012960127361169227739730476142 34300000000000004292400000000042936663966924009107557591308103143585366390382183546284736552580374603664413568740825080640962325674834624261798852342028759667174280761756743779912833784558190763946361865 := by
  refine certify P step (fun _ _ _ _ =>
      false) ?_ 163 _ _ _ _ ?_
  · intro p s a b h
    contradiction
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_5 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
    (base : ∀ a b, P 100000000000000000 7 a b)
    (f1 : P 1000000000000 999999999927 729999999999 389016999999)
    (f2 : P 1000000000000 799999999927 729999999997 389016999995) : P (10^187) 6116372106921064198690643590521137469213320232990336884209235376901146276152624856222039239213286057696993872132373524159886739798188725276730000292290868092000000000002920000000000000007 7000000000000000292000000000002908680922920000376725278818979376889514253732312783996967506823129329302226584262516726411096735329024886330992320233129647311250953460968914601296012736116 3430000000000000429240000000004293666396692400910755759130810314358536639038218354628473655258037460366441356874082508064096232567483462426179885234202875966717428076175674377991283378455 := by
  refine certify P step (fun p s a b =>
      decide ((p = 10^203 ∧ s = 24167403793772296116372106921064198690643590521137469213320232990336884209235376901146276152624856222039239213286057696993872132373524159886739798188725276730000292290868092000000000002920000000000000007 ∧ a = 70000000000000002920000000000029086809229200003767252788189793768895142537323127839969675068231293293022265842625167264110967353290248863309923202331296473112509534609689146012960127361169227739730476142 ∧ b = 34300000000000004292400000000042936663966924009107557591308103143585366390382183546284736552580374603664413568740825080640962325674834624261798852342028759667174280761756743779912833784558190763946361865) ∨
        (p = 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ∧ s = 426673619615613962650271676736050455041021107913849125152628435792095852046309162787390905340104279031189140434225792456245267964652608758461444167403793772296116372106921064198690643590521137469213320232990336884209235376901146276152624856222039239213286057696993872132373524159886739798188725276730000292290868092000000000002920000000000000007 ∧ a = 700000000000000029200000000000290868092292000037672527881897937688951425373231278399696750682312932930222658426251672641109673532902488633099232023312964731125095346096891460129601273611692277397304761444164857806256469762542654297522434041981130972401043509093787261903640258590297534826251521948319701120140554050637676172056269316516916376624 ∧ b = 343000000000000042924000000000429366639669240091075575913081031435853663903821835462847365525803746036644135687408250806409623256748346242617988523420287596671742807617567437799128337845581907639463618691041183509968151057581382380074656252543629946440097634089563369420708012071915702876909159537712953877169928681688902830343331781005766686843) ∨
        (p = 10^239 ∧ s = 60434225792456245267964652608758461444167403793772296116372106921064198690643590521137469213320232990336884209235376901146276152624856222039239213286057696993872132373524159886739798188725276730000292290868092000000000002920000000000000007 ∧ a = 70000000000000002920000000000029086809229200003767252788189793768895142537323127839969675068231293293022265842625167264110967353290248863309923202331296473112509534609689146012960127361169227739730476144416485780625646976254265429752243406 ∧ b = 34300000000000004292400000000042936663966924009107557591308103143585366390382183546284736552580374603664413568740825080640962325674834624261798852342028759667174280761756743779912833784558190763946361869104118350996815105758138238007465629))) ?_ 224 _ _ _ _ ?_
  · intro p s a b h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · exact subtree_4 P step
    · exact subtree_2 P step base f1 f2
    · exact subtree_3 P step
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_6 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
     : P (10^179) 26921064198690643590521137469213320232990336884209235376901146276152624856222039239213286057696993872132373524159886739798188725276730000292290868092000000000002920000000000000007 70000000000000002920000000000029086809229200003767252788189793768895142537323127839969675068231293293022265842625167264110967353290248863309923202331296473112509534609689146012962 34300000000000004292400000000042936663966924009107557591308103143585366390382183546284736552580374603664413568740825080640962325674834624261798852342028759667174280761756743779916 := by
  refine certify P step (fun _ _ _ _ =>
      false) ?_ 111 _ _ _ _ ?_
  · intro p s a b h
    contradiction
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_7 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
    (base : ∀ a b, P 100000000000000000 7 a b)
    (f1 : P 1000000000000 999999999927 729999999999 389016999999)
    (f2 : P 1000000000000 799999999927 729999999997 389016999995) : P (10^138) 336884209235376901146276152624856222039239213286057696993872132373524159886739798188725276730000292290868092000000000002920000000000000007 700000000000000029200000000000290868092292000037672527881897937688951425373231278399696750682312932930222658426251672641109673532902488633 343000000000000042924000000000429366639669240091075575913081031435853663903821835462847365525803746036644135687408250806409623256748346242 := by
  refine certify P step (fun p s a b =>
      decide ((p = 10^187 ∧ s = 6116372106921064198690643590521137469213320232990336884209235376901146276152624856222039239213286057696993872132373524159886739798188725276730000292290868092000000000002920000000000000007 ∧ a = 7000000000000000292000000000002908680922920000376725278818979376889514253732312783996967506823129329302226584262516726411096735329024886330992320233129647311250953460968914601296012736116 ∧ b = 3430000000000000429240000000004293666396692400910755759130810314358536639038218354628473655258037460366441356874082508064096232567483462426179885234202875966717428076175674377991283378455) ∨
        (p = 10^179 ∧ s = 26921064198690643590521137469213320232990336884209235376901146276152624856222039239213286057696993872132373524159886739798188725276730000292290868092000000000002920000000000000007 ∧ a = 70000000000000002920000000000029086809229200003767252788189793768895142537323127839969675068231293293022265842625167264110967353290248863309923202331296473112509534609689146012962 ∧ b = 34300000000000004292400000000042936663966924009107557591308103143585366390382183546284736552580374603664413568740825080640962325674834624261798852342028759667174280761756743779916))) ?_ 139 _ _ _ _ ?_
  · intro p s a b h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · exact subtree_5 P step base f1 f2
    · exact subtree_6 P step
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_8 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
    (base : ∀ a b, P 100000000000000000 7 a b)
    (f1 : P 1000000000000 999999999927 729999999999 389016999999)
    (f2 : P 1000000000000 799999999927 729999999997 389016999995) : P (10^83) 93872132373524159886739798188725276730000292290868092000000000002920000000000000007 70000000000000002920000000000029086809229200003767252788189793768895142537323127839 34300000000000004292400000000042936663966924009107557591308103143585366390382183546 := by
  refine certify P step (fun p s a b =>
      decide ((p = 10^138 ∧ s = 336884209235376901146276152624856222039239213286057696993872132373524159886739798188725276730000292290868092000000000002920000000000000007 ∧ a = 700000000000000029200000000000290868092292000037672527881897937688951425373231278399696750682312932930222658426251672641109673532902488633 ∧ b = 343000000000000042924000000000429366639669240091075575913081031435853663903821835462847365525803746036644135687408250806409623256748346242))) ?_ 181 _ _ _ _ ?_
  · intro p s a b h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    · exact subtree_7 P step base f1 f2
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_9 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
    (_base : ∀ a b, P 100000000000000000 7 a b)
    (_f1 : P 1000000000000 999999999927 729999999999 389016999999)
    (_f2 : P 1000000000000 799999999927 729999999997 389016999995) : P (10^40) 290868092000000000002920000000000000007 7000000000000000292000000000002908680920 3430000000000000429240000000004293666392 := by
  refine certify P step (fun p s a b =>
      decide ((p = 10^43 ∧ s = 2000290868092000000000002920000000000000007 ∧ a = 7000000000000000292000000000002908680920002 ∧ b = 3430000000000000429240000000004293666392404))) ?_ 102 _ _ _ _ ?_
  · intro p s a b h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    · exact subtree_0 P step
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_10 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
     : P (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) 29773375681305616704973155827034919403938469011865403250430100089915201241635505292663131251392061986957216205047158335079819080563889885980974935498315690865569489230896927445763162147289829806556068200185100866995142537698010542725278818730000290868092292000000002920000000000000007 70000000000000002920000000029229086809200003781887252724501089673524159966800158100286065560892898274126136754472969803298496556809651389453947908958898836508091897053385174050261275968916029315213136629250553614210251998000103405230456811096483930491943072855137940761650318657337792 34300000000000004292400000042966936663924009144031957512046270226093663845309053613579486757740974076602208944417937615618697377053605536194862122432133205129173482741419800946068767443038822421732505282185931874409679712506517094973553187208289017141645454095386578988236768441061700 := by
  refine certify P step (fun _ _ _ _ =>
      false) ?_ 165 _ _ _ _ ?_
  · intro p s a b h
    contradiction
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_11 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
    (_base : ∀ a b, P 100000000000000000 7 a b)
    (_f1 : P 1000000000000 999999999927 729999999999 389016999999)
    (_f2 : P 1000000000000 799999999927 729999999997 389016999995) : P (10^209) 35505292663131251392061986957216205047158335079819080563889885980974935498315690865569489230896927445763162147289829806556068200185100866995142537698010542725278818730000290868092292000000002920000000000000007 70000000000000002920000000029229086809200003781887252724501089673524159966800158100286065560892898274126136754472969803298496556809651389453947908958898836508091897053385174050261275968916029315213136629250553 34300000000000004292400000042966936663924009144031957512046270226093663845309053613579486757740974076602208944417937615618697377053605536194862122432133205129173482741419800946068767443038822421732505282185931 := by
  refine certify P step (fun p s a b =>
      decide ((p = 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ∧ s = 29773375681305616704973155827034919403938469011865403250430100089915201241635505292663131251392061986957216205047158335079819080563889885980974935498315690865569489230896927445763162147289829806556068200185100866995142537698010542725278818730000290868092292000000002920000000000000007 ∧ a = 70000000000000002920000000029229086809200003781887252724501089673524159966800158100286065560892898274126136754472969803298496556809651389453947908958898836508091897053385174050261275968916029315213136629250553614210251998000103405230456811096483930491943072855137940761650318657337792 ∧ b = 34300000000000004292400000042966936663924009144031957512046270226093663845309053613579486757740974076602208944417937615618697377053605536194862122432133205129173482741419800946068767443038822421732505282185931874409679712506517094973553187208289017141645454095386578988236768441061700))) ?_ 162 _ _ _ _ ?_
  · intro p s a b h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    · exact subtree_10 P step
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_12 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
    (base : ∀ a b, P 100000000000000000 7 a b)
    (f1 : P 1000000000000 999999999927 729999999999 389016999999)
    (f2 : P 1000000000000 799999999927 729999999997 389016999995) : P (10^106) 3162147289829806556068200185100866995142537698010542725278818730000290868092292000000002920000000000000007 7000000000000000292000000002922908680920000378188725272450108967352415996680015810028606556089289827412613 3430000000000000429240000004296693666392400914403195751204627022609366384530905361357948675774097407660220 := by
  refine certify P step (fun p s a b =>
      decide ((p = 10^209 ∧ s = 35505292663131251392061986957216205047158335079819080563889885980974935498315690865569489230896927445763162147289829806556068200185100866995142537698010542725278818730000290868092292000000002920000000000000007 ∧ a = 70000000000000002920000000029229086809200003781887252724501089673524159966800158100286065560892898274126136754472969803298496556809651389453947908958898836508091897053385174050261275968916029315213136629250553 ∧ b = 34300000000000004292400000042966936663924009144031957512046270226093663845309053613579486757740974076602208944417937615618697377053605536194862122432133205129173482741419800946068767443038822421732505282185931))) ?_ 170 _ _ _ _ ?_
  · intro p s a b h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    · exact subtree_11 P step base f1 f2
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_13 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
    (base : ∀ a b, P 100000000000000000 7 a b)
    (f1 : P 1000000000000 999999999927 729999999999 389016999999)
    (f2 : P 1000000000000 799999999927 729999999997 389016999995) : P (10^28) 2000000002920000000000000007 7000000000000000292000000002 3430000000000000429240000004 := by
  refine certify P step (fun p s a b =>
      decide ((p = 10^106 ∧ s = 3162147289829806556068200185100866995142537698010542725278818730000290868092292000000002920000000000000007 ∧ a = 7000000000000000292000000002922908680920000378188725272450108967352415996680015810028606556089289827412613 ∧ b = 3430000000000000429240000004296693666392400914403195751204627022609366384530905361357948675774097407660220))) ?_ 156 _ _ _ _ ?_
  · intro p s a b h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    · exact subtree_12 P step base f1 f2
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_14 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
    (base : ∀ a b, P 100000000000000000 7 a b)
    (f1 : P 1000000000000 999999999927 729999999999 389016999999)
    (f2 : P 1000000000000 799999999927 729999999997 389016999995) : P (10^20) 2920000000000000007 70000000000000002920 34300000000000004292 := by
  refine certify P step (fun p s a b =>
      decide ((p = 10^40 ∧ s = 290868092000000000002920000000000000007 ∧ a = 7000000000000000292000000000002908680920 ∧ b = 3430000000000000429240000000004293666392) ∨
        (p = 10^83 ∧ s = 93872132373524159886739798188725276730000292290868092000000000002920000000000000007 ∧ a = 70000000000000002920000000000029086809229200003767252788189793768895142537323127839 ∧ b = 34300000000000004292400000000042936663966924009107557591308103143585366390382183546) ∨
        (p = 10^28 ∧ s = 2000000002920000000000000007 ∧ a = 7000000000000000292000000002 ∧ b = 3430000000000000429240000004))) ?_ 117 _ _ _ _ ?_
  · intro p s a b h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · exact subtree_9 P step base f1 f2
    · exact subtree_8 P step base f1 f2
    · exact subtree_13 P step base f1 f2
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_15 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
     : P (10^26) 20000000292000000000000007 70000000000000029200000002 34300000000000042924000004 := by
  refine certify P step (fun _ _ _ _ =>
      false) ?_ 169 _ _ _ _ ?_
  · intro p s a b h
    contradiction
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_16 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
    (_base : ∀ a b, P 100000000000000000 7 a b)
    (_f1 : P 1000000000000 999999999927 729999999999 389016999999)
    (_f2 : P 1000000000000 799999999927 729999999997 389016999995) : P (10^19) 292000000000000007 7000000000000002920 3430000000000004292 := by
  refine certify P step (fun p s a b =>
      decide ((p = 10^26 ∧ s = 20000000292000000000000007 ∧ a = 70000000000000029200000002 ∧ b = 34300000000000042924000004))) ?_ 126 _ _ _ _ ?_
  · intro p s a b h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    · exact subtree_15 P step
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_17 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
     : P (10^231) 751605542816610400806335770438736890898649458209312558664247799153303654121154762510225827401678668008475343622408794038268149920082047747662951100672812157590951257477951599539647698725276510292029086809200000000029200000000000007 700000000000002920000000002908680920292015672527896746935995159774752159095751218276001159266747740280029941862830497804226343574800866876104728522015267451121456303351997742466855213902854946898098637834077533608004016618245506157 343000000000004292400000004293666392829298735575902697117414359739692920801548600359219391504558493253907744804271287263205600969166952779342242906175518407176869253496344941742237940676755173884745284478920535694790730759077545465 := by
  refine certify P step (fun _ _ _ _ =>
      false) ?_ 142 _ _ _ _ ?_
  · intro p s a b h
    contradiction
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_18 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
    (_base : ∀ a b, P 100000000000000000 7 a b)
    (_f1 : P 1000000000000 999999999927 729999999999 389016999999)
    (_f2 : P 1000000000000 799999999927 729999999997 389016999995) : P (10^89) 51100672812157590951257477951599539647698725276510292029086809200000000029200000000000007 70000000000000292000000000290868092029201567252789674693599515977475215909575121827600115 34300000000000429240000000429366639282929873557590269711741435973969292080154860035921939 := by
  refine certify P step (fun p s a b =>
      decide ((p = 10^231 ∧ s = 751605542816610400806335770438736890898649458209312558664247799153303654121154762510225827401678668008475343622408794038268149920082047747662951100672812157590951257477951599539647698725276510292029086809200000000029200000000000007 ∧ a = 700000000000002920000000002908680920292015672527896746935995159774752159095751218276001159266747740280029941862830497804226343574800866876104728522015267451121456303351997742466855213902854946898098637834077533608004016618245506157 ∧ b = 343000000000004292400000004293666392829298735575902697117414359739692920801548600359219391504558493253907744804271287263205600969166952779342242906175518407176869253496344941742237940676755173884745284478920535694790730759077545465))) ?_ 189 _ _ _ _ ?_
  · intro p s a b h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    · exact subtree_17 P step
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_19 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
    (base : ∀ a b, P 100000000000000000 7 a b)
    (f1 : P 1000000000000 999999999927 729999999999 389016999999)
    (f2 : P 1000000000000 799999999927 729999999997 389016999995) : P (10^49) 8725276510292029086809200000000029200000000000007 7000000000000029200000000029086809202920156725278 3430000000000042924000000042936663928292987355759 := by
  refine certify P step (fun p s a b =>
      decide ((p = 10^89 ∧ s = 51100672812157590951257477951599539647698725276510292029086809200000000029200000000000007 ∧ a = 70000000000000292000000000290868092029201567252789674693599515977475215909575121827600115 ∧ b = 34300000000000429240000000429366639282929873557590269711741435973969292080154860035921939))) ?_ 221 _ _ _ _ ?_
  · intro p s a b h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    · exact subtree_18 P step base f1 f2
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_20 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
    (base : ∀ a b, P 100000000000000000 7 a b)
    (f1 : P 1000000000000 999999999927 729999999999 389016999999)
    (f2 : P 1000000000000 799999999927 729999999997 389016999995) : P (10^23) 29200000000000007 70000000000000292000000 34300000000000429240000 := by
  refine certify P step (fun p s a b =>
      decide ((p = 10^49 ∧ s = 8725276510292029086809200000000029200000000000007 ∧ a = 7000000000000029200000000029086809202920156725278 ∧ b = 3430000000000042924000000042936663928292987355759))) ?_ 126 _ _ _ _ ?_
  · intro p s a b h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    · exact subtree_19 P step base f1 f2
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_21 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
     : P (10^14) 20000000000007 70000000000002 34300000000004 := by
  refine certify P step (fun _ _ _ _ =>
      false) ?_ 143 _ _ _ _ ?_
  · intro p s a b h
    contradiction
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_22 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
    (base : ∀ a b, P 100000000000000000 7 a b)
    (f1 : P 1000000000000 999999999927 729999999999 389016999999)
    (f2 : P 1000000000000 799999999927 729999999997 389016999995) : P (10^13) 7 7000000000000 3430000000000 := by
  refine certify P step (fun p s a b =>
      decide ((p = 10^17 ∧ s = 7 ∧ a = 70000000000000000 ∧ b = 34300000000000000) ∨
        (p = 10^20 ∧ s = 2920000000000000007 ∧ a = 70000000000000002920 ∧ b = 34300000000000004292) ∨
        (p = 10^19 ∧ s = 292000000000000007 ∧ a = 7000000000000002920 ∧ b = 3430000000000004292) ∨
        (p = 10^23 ∧ s = 29200000000000007 ∧ a = 70000000000000292000000 ∧ b = 34300000000000429240000) ∨
        (p = 10^14 ∧ s = 20000000000007 ∧ a = 70000000000002 ∧ b = 34300000000004))) ?_ 91 _ _ _ _ ?_
  · intro p s a b h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · exact base 70000000000000000 34300000000000000
    · exact subtree_14 P step base f1 f2
    · exact subtree_16 P step base f1 f2
    · exact subtree_20 P step base f1 f2
    · exact subtree_21 P step
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_23 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
     : P (10^28) 2290868092000002920000000007 7000000000292000002908680922 3430000000429240004293666396 := by
  refine certify P step (fun _ _ _ _ =>
      false) ?_ 209 _ _ _ _ ?_
  · intro p s a b h
    contradiction
  · decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
lemma subtree_24 (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (step : ∀ p s a b : ℕ, (p<10000000 ∨ s≠a) →
      (∀ j<10, let t := s+p*j
               let x := 10*a+j
               let y := 10*b+t^3/p%10
               x^3 < (y+1)*(10*p)^2 ∧ y*(10*p)^2 < (x+1)^3 →
               P (10*p) t x y) → P p s a b)
    (base : ∀ a b, P 100000000000000000 7 a b)
    (f1 : P 1000000000000 999999999927 729999999999 389016999999)
    (f2 : P 1000000000000 799999999927 729999999997 389016999995) : P (10^1) 7 7 3 := by
  refine certify P step (fun p s a b =>
      decide ((p = 10^13 ∧ s = 7 ∧ a = 7000000000000 ∧ b = 3430000000000) ∨
        (p = 10^28 ∧ s = 2290868092000002920000000007 ∧ a = 7000000000292000002908680922 ∧ b = 3430000000429240004293666396) ∨
        (p = 10^12 ∧ s = 799999999927 ∧ a = 729999999997 ∧ b = 389016999995) ∨
        (p = 10^12 ∧ s = 999999999927 ∧ a = 729999999999 ∧ b = 389016999999))) ?_ 169 _ _ _ _ ?_
  · intro p s a b h
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · exact subtree_22 P step base f1 f2
    · exact subtree_23 P step
    · exact f2
    · exact f1
  · decide +kernel
end

section
lemma strip_places (t : ℕ) (ht : 0<t) :
    ∃ k u : ℕ, u%10 ≠ 0 ∧ t=10^k*u := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases he : t%10=0
    · obtain ⟨k,u,h,e⟩ := ih (t/10) (Nat.div_lt_self ht (by decide)) (by omega)
      refine ⟨k+1,u,h,?_⟩
      rw [pow_succ', mul_assoc, ←e]
      omega
    exact ⟨0,t,he,by simp⟩

lemma split_places {n : ℕ} (hn : 10^6 ≤ n) (he : n%10^17=7) :
    ∃ g u : ℕ, 17≤g ∧ u%10 ≠ 0 ∧ n=7+10^g*u := by
  have h := Nat.mod_add_div n (10^17)
  rw [he] at h
  obtain ⟨k,u,h0,e⟩ := strip_places (n/10^17) (by omega)
  refine ⟨17+k,u,by omega,h0,?_⟩
  rw [pow_add,mul_assoc,←e,h]

/-- The only outstanding branch with digits 29084 in increasing place order. -/
def H1 : Prop :=
  ∀ g u : ℕ, 17≤g → (u%10000=292 ∨ u%10000=2292) →
    (∀ d < g, u/10^d%10=0 ∨ u/10^d%10=2 ∨ u/10^d%10=9) →
    u/10^(g-2)%100=92 → u/10^g%1000=480 →
    let n := 7+10^g*u
    4*g+5 ≤ (Nat.digits 10 n).length →
    (Nat.digits 10 n).reverse = Nat.digits 10 n →
    (Nat.digits 10 (n^3)).reverse ≠ Nat.digits 10 (n^3)

/-- The only outstanding branch with digits 29086 in increasing place order. -/
def H2 : Prop :=
  ∀ g u : ℕ, 17≤g → (u%10000=292 ∨ u%10000=2292) →
    (∀ d < g, u/10^d%10=0 ∨ u/10^d%10=2 ∨ u/10^d%10=9) →
    u/10^(g-2)%100=92 → u/10^g%1000=680 →
    let n := 7+10^g*u
    4*g+5 ≤ (Nat.digits 10 n).length →
    (Nat.digits 10 n).reverse = Nat.digits 10 n →
    (Nat.digits 10 (n^3)).reverse ≠ Nat.digits 10 (n^3)

theorem main : H1 → H2 → OMA.R_oeis_a069748_R1_H1_R1.H3 := by
  intro one two n d hn h7 len cl pal cp
  obtain ⟨R,rz,rs⟩ := reader_exists
  have hd : 7≤d+1 := by
    rw [←len]
    exact (Nat.lt_digits_length_iff (by decide : 1<10) n).mpr hn
  have hcl : (Nat.digits 10 (n^3)).length = 3*(d+1) := by omega
  have small := from_root rz rs h7 hd pal cp len hcl subtree_24
  obtain ⟨g,u,hg,h0,rfl⟩ := split_places hn small
  obtain ⟨long,first,ds,pair,h|h⟩ := doubled_gap (by omega) h0 pal cp len hcl
  · exact one g u hg first ds pair h (len.symm ▸ long) pal cp
  · exact two g u hg first ds pair h (len.symm ▸ long) pal cp
end

end OMA.R_oeis_a069748_R1_H1_R1_H3_R2
