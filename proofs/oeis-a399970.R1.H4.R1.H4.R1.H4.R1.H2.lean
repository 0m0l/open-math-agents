import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1
import Mathlib
namespace QuadIndex
def T (A : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => A
  | n+2 => 2*A*T A (n+1)-T A n

def S (A : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => 2*A*S A (n+1)-S A n

private lemma firstSteps (A : ℤ) (i : ℕ) :
    T A (i+1)=A*T A i + (A^2-1)*S A i ∧
    S A (i+1)=T A i+A*S A i := by
  induction i with
  | zero => simp [T,S]
  | succ i ih =>
    rw [show i.succ+1=i+2 by rfl,T,S]
    rw [ih.1,ih.2]
    constructor <;> ring

private lemma invariant (A : ℤ) (n : ℕ) :
    T A n^2-(A^2-1)*S A n^2=1 := by
  induction n with
  | zero => simp [T,S]
  | succ n ih =>
    rw [(firstSteps A n).1,(firstSteps A n).2]
    linear_combination ih

theorem congruences (a c : ℤ) (n : ℕ) :
    ∃ i j : ℤ, T (2*a*c+1) n=1+2*n^2*a*c+2*c^2*i ∧
               S (2*a*c+1) n=n+c*j := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨0,0,by simp [T],by simp [S]⟩
  | one => exact ⟨0,0,by simp [T,add_comm],by simp [S]⟩
  | more n h k =>
    obtain ⟨i,j,e,f⟩:=h
    obtain ⟨u,v,g,l⟩:=k
    refine ⟨4*a^2*((n:ℤ)+1)^2+2*(2*a*c+1)*u-i,4*a*(n+1)+2*(2*a*c+1)*v-j,?_,?_⟩
    · rw [T,g,e]
      push_cast
      ring
    · rw [S,l,f]
      push_cast
      ring

private lemma sequence {A : ℤ} (ha : 1<A) (i : ℕ) :
    1≤T A i ∧ T A i<T A (i+1) := by
  induction i with
  | zero => simp [T,ha]
  | succ i ih =>
    change 1≤T A (i+1) ∧ T A (i+1)<T A (i+2)
    rw [T]
    constructor
    · omega
    · nlinarith only [ih.2,mul_le_mul_of_nonneg_right ha.le
        (show 0≤T A (i+1) by omega)]

private lemma wronskian {A B : ℤ} (ha : 1<A) (ab : A<B) (i : ℕ) :
    T A (i+1)*T B i<T B (i+1)*T A i := by
  induction i with
  | zero => simpa [T] using ab
  | succ i ih =>
    change T A (i+2)*T B (i+1)<T B (i+2)*T A (i+1)
    rw [T.eq_3 A i,T.eq_3 B i]
    have u := (sequence ha (i+1)).1
    have v := (sequence (ha.trans ab) (i+1)).1
    nlinarith only [ih,mul_lt_mul_of_pos_right ab
      (mul_pos (show 0<T A (i+1) by omega) (show 0<T B (i+1) by omega))]

private theorem ratio {a b c : ℤ} (ha : 0<a) (ab : a<b) (cg : a+b<c) {n m : ℕ}
    (hn : 2 ≤ n) (nm : n ≤ m) :
    b*(c-a)*T (2*a*c+1) n < a*(c-b)*T (2*b*c+1) m := by
  have hc : 1<c := by omega
  have hc0 : 0<c := by omega
  have hb := ha.trans ab
  let A:=2*a*c+1
  let B:=2*b*c+1
  have h1 : 1<A := by unfold A;nlinarith [mul_pos ha hc0]
  have h2 : A<B := by unfold A B;nlinarith [mul_lt_mul_of_pos_right ab hc0]
  have h3 := h1.trans h2
  have strong : b*(c-a)*T A n < a*(c-b)*T B n := by
    clear nm
    induction n, hn using Nat.le_induction with
    | base =>
      have k : 0<8*a*b*c*(c-a-b)-8*a*b-1 := by
        nlinarith only [mul_le_mul_of_nonneg_left (show 1≤c-a-b by omega)
          (show 0≤a*b*c by positivity),mul_lt_mul_of_pos_left hc (mul_pos ha hb),
          show 0<a*b by positivity]
      unfold A B
      simp only [T]
      nlinarith only [mul_pos hc0 (mul_pos (sub_pos.mpr ab) k)]
    | succ i _ ih =>
      have p := (sequence h1 i).1
      have q := (sequence h1 (i+1)).1
      apply lt_of_mul_lt_mul_right _ (show 0≤T A i by omega)
      have k := mul_lt_mul_of_pos_right ih (show 0<T A (i+1) by omega)
      have l := mul_lt_mul_of_pos_left (wronskian h1 h2 i)
        (mul_pos ha (show 0<c-b by omega))
      linarith only [k,l]
  have inc : StrictMono (T B) := strictMono_nat_of_lt_succ fun i => (sequence h3 i).2
  exact lt_of_lt_of_le strong (mul_le_mul_of_nonneg_left (inc.monotone nm)
    (mul_nonneg ha.le (sub_nonneg.mpr (by omega))))
theorem quadratic {a c v U z : ℤ} {n : ℕ}
    (hu : U^2*c=(a*c+1)*(a*v^2+c-a))
    (ez : z=T (2*a*c+1) n * v + 2*c*S (2*a*c+1) n * U) :
    a*(v^2-2*T (2*a*c+1) n*z*v+z^2)=(c-a)*((T (2*a*c+1) n)^2-1) := by
  let A:=2*a*c+1
  rw [ez]
  have f := invariant A n
  unfold A at f
  linear_combination 4*a*c*(S (2*a*c+1) n)^2*hu -
    (a*v^2+c-a)*f

private theorem constraint {a b c z v A B : ℤ} (ha : 0 < a) (ab : a < b) (bc : b < c)
    (hz : 0<z) (la : 1 < A) (lb : 1 < B)
    (ea : a*(v^2-2*A*z*v+z^2)=(c-a)*(A^2-1))
    (eb : b*(v^2-2*B*z*v+z^2)=(c-b)*(B^2-1)) :
    ¬ b*(c-a)*A<a*(c-b)*B := by
  intro h
  have hb := ha.trans ab
  have hc := hb.trans bc
  have l : a*(c-b)<b*(c-a) := by nlinarith only [mul_lt_mul_of_pos_right ab hc]
  have le : A<B := by
    by_contra! h'
    nlinarith only [h,mul_le_mul_of_nonneg_left h' (mul_pos ha (sub_pos.mpr bc)).le,
      mul_lt_mul_of_pos_right l (show 0<A by omega)]
  have l1 := mul_lt_mul_of_pos_right h (show 0<A*B by nlinarith)
  have l2 : a*(c-b)*A<b*(c-a)*B :=
    lt_trans (mul_lt_mul_of_pos_right l (by omega))
      (mul_lt_mul_of_pos_left le (mul_pos hb (by omega)))
  have l3 := mul_pos (mul_pos (mul_pos ha hb) (sub_pos.mpr le))
    (show 0<v^2+z^2 by nlinarith [sq_nonneg v])
  linarith only [l1,l2,l3,congrArg (fun w => b*B*w) ea,congrArg (fun w => a*A*w) eb]

theorem indices {a b c z v U V : ℤ} {n m : ℕ}
    (ha : 0<a) (ab : a<b) (cg : a+b<c) (hz : 0<z)
    (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hu : U^2*c=(a*c+1)*(a*v^2+c-a))
    (hv : V^2*c=(b*c+1)*(b*v^2+c-b))
    (ea : z=T (2*a*c+1) n * v + 2*c*S (2*a*c+1) n * U)
    (eb : z=T (2*b*c+1) m * v + 2*c*S (2*b*c+1) m * V) :
    m < n ∧ c ∣ ((n:ℤ)^2*a-(m:ℤ)^2*b)*v+n*U-m*V := by
  have hb := ha.trans ab
  have hc : 0<c := by omega
  have tc {a : ℤ} (p : 0<a) {i : ℕ} (h : 2 ≤ i) : 1<T (2*a*c+1) i := by
    have q : 1<2*a*c+1 := by nlinarith only [mul_pos p hc]
    have mon : StrictMono (T (2*a*c+1)) :=
      strictMono_nat_of_lt_succ fun i => (sequence q i).2
    simpa [T] using mon (show 0 < i by omega)
  constructor
  · by_contra! h
    exact constraint ha ab (by omega : b<c) hz (tc ha hn) (tc hb hm)
      (quadratic hu ea) (quadratic hv eb) (ratio ha ab cg hn h)
  obtain ⟨i,j,e,f⟩:=congruences a c n
  obtain ⟨k,l,g,h⟩:=congruences b c m
  rw [e,f] at ea
  rw [g,h] at eb
  refine ⟨(k-i)*v+l*V-j*U,?_⟩
  apply mul_left_cancel₀ (show 2*c≠0 by omega)
  linear_combination eb-ea
end QuadIndex
namespace QuadIndex
private lemma step (a c : ℤ) (m : ℕ) :
    T (2*a*c+1) (m+2) - T (2*a*c+1) (m+1) =
    (T (2*a*c+1) (m+1) - T (2*a*c+1) m) + 4*a*c*T (2*a*c+1) (m+1) := by
  rw [T.eq_3]
  ring

private lemma scale {a b c : ℤ} (ha : 0<a) (ab : a<b) (hc : 0<c) (m : ℕ) :
    (a^m * T (2*b*c+1) m ≤ b^m * T (2*a*c+1) m) ∧
    (a^(m+1)*(T (2*b*c+1) (m+1)-T (2*b*c+1) m) ≤
     b^(m+1)*(T (2*a*c+1) (m+1)-T (2*a*c+1) m)) := by
  have hb := ha.trans ab
  let A:=2*a*c+1
  let B:=2*b*c+1
  have hB : 1<B := by unfold B;nlinarith [mul_pos hb hc]
  induction m with
  | zero =>
    simp only [T,Nat.zero_add,pow_zero,pow_one,one_mul]
    constructor <;> nlinarith
  | succ m ih =>
    obtain ⟨le,dl⟩:=ih
    have le' : a^(m+1)*T B (m+1) ≤ b^(m+1)*T A (m+1) := by
      change a^m*T B m ≤ b^m*T A m at le
      change a^(m+1)*(T B (m+1)-T B m) ≤ b^(m+1)*(T A (m+1)-T A m) at dl
      have u := (sequence hB m).1
      rw [pow_succ,pow_succ] at dl ⊢
      linarith only [dl,mul_le_mul_of_nonneg_left le hb.le,
        mul_lt_mul_of_pos_right ab (mul_pos (pow_pos ha m) (show 0<T B m by omega))]
    refine ⟨le',?_⟩
    rw [step b,step a]
    change a^(m+1)*(T B (m+1)-T B m) ≤ b^(m+1)*(T A (m+1)-T A m) at dl
    have k := sub_pos.mpr (sequence hB m).2
    change a^(m+1+1)*(T B (m+1)-T B m+4*b*c*T B (m+1)) ≤
      b^(m+1+1)*(T A (m+1)-T A m+4*a*c*T A (m+1))
    rw [pow_succ a (m+1),pow_succ b (m+1)]
    linarith only [mul_le_mul_of_nonneg_left dl hb.le,
      mul_lt_mul_of_pos_right ab (mul_pos (pow_pos ha (m+1)) k),
      mul_le_mul_of_nonneg_left le' (show 0≤4*a*b*c by positivity)]

private lemma growth {a c : ℤ} (ha : 0<a) (hc : 0<c) {m : ℕ} (hm : 1 ≤ m)
    (k : ℕ) :
    (4*a*c+1)^k*T (2*a*c+1) m ≤ T (2*a*c+1) (m+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have u : 1<2*a*c+1 := by nlinarith [mul_pos ha hc]
    obtain ⟨j,ej⟩ : ∃ j, m+k=j+1 := ⟨m+k-1,by omega⟩
    rw [ej] at ih
    rw [←Nat.add_assoc,ej]
    rw [T.eq_3,pow_succ]
    linarith only [(sequence u j).2,mul_le_mul_of_nonneg_left ih
      (show 0≤4*a*c+1 by positivity)]

theorem estimate {a b c : ℤ} (ha : 0<a) (ab : a<b) (hc : 0<c) {m n : ℕ}
    (hm : 1 ≤ m) (mn : m ≤ n) (lt : T (2*a*c+1) n < T (2*b*c+1) m) :
    (4*a*c+1)^(n-m)*a^m < b^m := by
  have l := growth ha hc hm (n-m)
  rw [Nat.add_sub_of_le mn] at l
  have r := (scale ha ab hc m).1
  have p := (sequence (show 1<2*a*c+1 by nlinarith [mul_pos ha hc]) m).1
  apply lt_of_mul_lt_mul_right _ (show 0≤T (2*a*c+1) m by omega)
  linarith only [r,mul_lt_mul_of_pos_left (lt_of_le_of_lt l lt) (pow_pos ha m)]
end QuadIndex
namespace QuadIndex
private lemma curve {m n : ℕ} (hm : 1 ≤ m) (mn : m ≤ n) :
    (n:ℝ)^m≤3^(n-m)*(m:ℝ)^m := by
  have pm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let t:=((n-m:ℕ):ℝ)/m
  have l : (n:ℝ)/m≤Real.exp t := by
    have e : (n:ℝ)/m=t+1 := by
      unfold t
      rw [Nat.cast_sub mn]
      field_simp
      ring
    rw [e]
    exact Real.add_one_le_exp t
  have u := pow_le_pow_left₀ (by positivity) l m
  rw [div_pow,← Real.exp_nat_mul] at u
  have r : (m:ℝ)*t=↑(n-m:ℕ) := by unfold t;field_simp
  rw [r,show Real.exp ((n-m:ℕ):ℝ)=Real.exp 1^(n-m) by
    rw [← Real.exp_nat_mul,mul_one]] at u
  have s : Real.exp 1≤3 := by linarith only [Real.exp_one_lt_d9]
  exact (div_le_iff₀ (pow_pos pm _)).mp (u.trans (pow_le_pow_left₀ (Real.exp_pos _).le s _))

theorem cubic {a b c : ℤ} {m n : ℕ}
    (ha : 0<a) (hc : 8≤c) (hb : 0<b)
    (hm : 1 ≤ m) (mn : m ≤ n) (est : (4*a*c+1)^(n-m)*a^m<b^m) :
    a*(n:ℤ)^3<b*(m:ℤ)^3 := by
  have v : (n:ℤ)^m≤3^(n-m)*(m:ℤ)^m := by exact_mod_cast curve hm mn
  have g : 27≤4*a*c+1 := by nlinarith
  have j : ((n:ℤ)^3)^m ≤ (4*a*c+1)^(n-m)*((m:ℤ)^3)^m := by
    have k := pow_le_pow_left₀ (by positivity) v 3
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm m 3,Nat.mul_comm (n-m) 3,
      pow_mul,pow_mul,pow_mul] at k
    exact k.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) g _) (by positivity))
  by_contra! h
  have l := pow_le_pow_left₀ (by positivity) h m
  rw [mul_pow,mul_pow] at l
  have ph : 0 < (m:ℤ) := by exact_mod_cast (show 0 < m by omega)
  linarith only [l,mul_le_mul_of_nonneg_left j (pow_pos ha m).le,
    mul_lt_mul_of_pos_right est (show 0<((m:ℤ)^3)^m by positivity)]
end QuadIndex

namespace QuadPell
theorem orderD {a b c z v A B : ℤ} (ha : 0 < a) (ab : a < b) (bc : b < c)
    (la : 1 < A) (lb : 1 < B)
    (ea : a*(v^2-2*A*z*v+z^2)=(c-a)*(A^2-1))
    (eb : b*(v^2-2*B*z*v+z^2)=(c-b)*(B^2-1)) : A < B := by
  have hc : 0 < c := by omega
  by_contra! h
  have n : 0 ≤ (A-B)*(A*B+1) := mul_nonneg (by omega)
    (by nlinarith only [mul_pos (by omega : 0<A) (by omega : 0<B)])
  have h1 : A*(B^2-1) ≤ B*(A^2-1) := by linarith only [n]
  have h2 : a*(c-b) < b*(c-a) := by nlinarith only [mul_lt_mul_of_pos_right ab hc]
  have h3 := mul_lt_mul_of_pos_right h2
    (show 0 < A*(B^2-1) from mul_pos (by omega) (by nlinarith only [lb]))
  have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ b*(c-a) from mul_nonneg (by omega) (by omega))
  have p := mul_nonneg (show 0 ≤ a*b*(A-B) by
    exact mul_nonneg (mul_nonneg ha.le (by omega)) (by omega)) (add_nonneg (sq_nonneg v) (sq_nonneg z))
  linarith only [p,h3,h4,congrArg (fun w => b*B*w) ea,congrArg (fun w => a*A*w) eb]
end QuadPell
namespace QuadIndex
private theorem value {a c v U : ℤ} {P : ℕ → ℤ}
    (p : P 0=v) (q : P 1=(2*a*c+1)*v+2*c*U)
    (f : ∀ i, P (i+2)=2*(2*a*c+1)*P (i+1)-P i) (j : ℕ) :
    P j=T (2*a*c+1) j*v+2*c*S (2*a*c+1) j*U := by
  induction j using Nat.twoStepInduction with
  | zero => simp [p,T,S]
  | one => simp [q,T,S]
  | more i ih ik =>
    rw [f,ih,ik,T.eq_3,S.eq_3]
    ring
end QuadIndex

open QuadIndex in
theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro a b c v U V P Q n m ha ab cg hc hn hm hu hv p q f r s g hz hit
  have ea := value p q f n
  have eb := hit.trans (value r s g m)
  obtain ⟨mn,dvd⟩ := indices ha ab cg hz (by omega : 2 ≤ n) hm hu hv ea eb
  have cp : 0<c := by omega
  have hb := ha.trans ab
  have tc {a : ℤ} (p : 0<a) {i : ℕ} (h : 2 ≤ i) : 1<T (2*a*c+1) i := by
    have u : 1<2*a*c+1 := by nlinarith [mul_pos p cp]
    have mon : StrictMono (T (2*a*c+1)) :=
      strictMono_nat_of_lt_succ fun i => (sequence u i).2
    simpa [T] using mon (show 0 < i by omega)
  have lt := QuadPell.orderD ha ab (show b<c by omega)
    (tc ha (by omega : 2 ≤ n)) (tc hb hm) (quadratic hu ea) (quadratic hv eb)
  have est := estimate ha ab cp (show 1 ≤ m by omega) mn.le lt
  have nm : n<2*m := by
    by_contra! h
    have base : b≤4*a*c+1 := by
      nlinarith only [mul_le_mul_of_nonneg_right (show 1≤a by omega) cp.le,show b<c by omega,hb]
    have k := pow_le_pow_left₀ hb.le base m
    have l := pow_le_pow_right₀ (show 1≤4*a*c+1 by omega) (show m ≤ n-m by omega)
    exact est.not_ge (le_trans (k.trans l)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by omega))))
  exact ⟨by omega,mn,nm,est,cubic ha hc hb (by omega) mn.le est,dvd⟩
