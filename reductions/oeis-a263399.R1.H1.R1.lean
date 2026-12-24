import OMAReductions.R_oeis_a263399_R1
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic

namespace OMA.R_oeis_a263399_R1_H1_R1
open OMA.S_oeis_a263399
-- Credit: @bravehon8690

/- Write p,q,r,s for the four primes, a=q-p and b=s-r.
For fixed b the search below is finite: 0<a<b, 0<|d|<4b and D is
a positive divisor of a nonzero explicit integer. The two linear
identities determine x=p+q and y=r+s, hence p,r. The last equation
determines k. This is a gap cutoff, not an index cutoff. -/

def H1 : Prop := ∀ a b d D : ℤ, b ≤ 80 → 0 < a → a < b →
  -4*b < d → d < 4*b → d ≠ 0 →
  let h := b^2-a^2
  d ≠ h → d ≠ -h → 0 < D → D ∣ a*b*d*(d-h)*(d+h) →
  ∀ (m n : ℕ), 0 < m → m < n →
    let p := pr m
    let r := pr n
    let x := 2*p+a
    let y := 2*r+b
    pr (m+1) = p+a → pr (n+1) = r+b →
    h*x = a*D-b*d → h*y = b*D-a*d →
    ∀ k : ℤ, -2*p < k → k ≤ 2*p → 4*k*D = d*(x*y-a*b) → k = -9

def H2 : Prop := ∀ a b d D : ℤ, 80 < b → 0 < a → a < b →
  -4*b < d → d < 4*b → d ≠ 0 →
  let h := b^2-a^2
  d ≠ h → d ≠ -h → 0 < D → D ∣ a*b*d*(d-h)*(d+h) →
  ∀ (m n : ℕ), 0 < m → m < n →
    let p := pr m
    let r := pr n
    let x := 2*p+a
    let y := 2*r+b
    pr (m+1) = p+a → pr (n+1) = r+b →
    h*x = a*D-b*d → h*y = b*D-a*d →
    ∀ k : ℤ, -2*p < k → k ≤ 2*p → 4*k*D = d*(x*y-a*b) → k = -9

theorem gap_constraints (p r a b k : ℤ) (hp : 2 ≤ p) (hr : p < r)
    (ha : 0 < a) (hb : 0 < b) (par : b = 2 ∨ 4 ≤ b)
    (lo : -2*p < k) (hi : k ≤ 2*p)
    (eq : (k+(p+a)^2)*(k+r^2) = (k+(r+b)^2)*(k+p^2)) :
    let x := 2*p+a
    let y := 2*r+b
    let D := b*y-a*x
    let d := a*y-b*x
    let h := b^2-a^2
    a < b ∧ -4*b < d ∧ d < 4*b ∧ d ≠ h ∧ d ≠ -h ∧
    0 < D ∧ D ∣ a*b*d*(d-h)*(d+h) ∧ 4*k*D = d*(x*y-a*b) := by
  intro x y D d h
  have px : 0 < x := by dsimp [x]; omega
  have py : 0 < y := by dsimp [y]; omega
  have den : 0 < k+p^2 := by nlinarith
  have pos : 0 < D := by
    have id : D*(k+p^2) = a*x*((r-p)*(r+p)) := by
      dsimp [D,x,y]
      linear_combination -eq
    have rp : 0 < r-p := by omega
    have pp : 0 < p := by omega
    have rr : 0 < r := by omega
    exact pos_of_mul_pos_left (id.symm ▸ (by positivity : 0 < a*x*((r-p)*(r+p)))) den.le
  have cross : 4*k*D = d*(x*y-a*b) := by
    dsimp [D,d,x,y]
    linear_combination -4 * eq
  have lower : 2*p*y < x*y-a*b := by
    have h : 0 < a*(2*r) := by have : 0 < r := by omega
                               positivity
    dsimp [x,y]
    linarith
  have large : 8*p < x*y-a*b := by
    have : 4 < y := by dsimp [y]; omega
    nlinarith only [lower,this,hp]
  have pp : 0 < p := by omega
  have ab : a < b := by
    by_contra! ba
    have dd : D ≤ d := by
      dsimp [D,d]
      linarith only [mul_nonneg (sub_nonneg.mpr ba) (show 0 ≤ x+y by omega)]
    linarith only [cross,mul_lt_mul_of_pos_left large pos, mul_le_mul_of_nonneg_right dd
      (show 0 ≤ x*y-a*b by omega), mul_le_mul_of_nonneg_right hi pos.le]
  have strict : D < b*y := by dsimp [D]; linarith only [mul_pos ha px]
  have bound : 8*p*D < 4*b*(x*y-a*b) := by
    linarith [mul_lt_mul_of_pos_left strict pp,mul_lt_mul_of_pos_left lower hb]
  have dl : -4*b < d := by
    by_contra! e
    linarith [mul_le_mul_of_nonneg_right e (show 0 ≤ x*y-a*b by omega),
      mul_lt_mul_of_pos_right lo pos]
  have du : d < 4*b := by
    by_contra! e
    linarith [mul_le_mul_of_nonneg_right e (show 0 ≤ x*y-a*b by omega),
      mul_le_mul_of_nonneg_right hi pos.le]
  have oddCase (e : b = 2) : d ≠ h ∧ d ≠ -h := by
    have ea : a = 1 := by omega
    dsimp [d,h,x,y]
    rw [e,ea]
    norm_num
    omega
  have ne1 : d ≠ h := by
    rcases par with e|e
    · exact (oddCase e).1
    intro hh
    have id : (4*k-(b*x-a^2))*D = (d-h)*x*(y-a) := by
      dsimp [D,d,h,x,y] at cross ⊢
      linear_combination cross
    rw [hh, sub_self, zero_mul, zero_mul] at id
    have bad := (mul_eq_zero.mp id).resolve_right pos.ne'
    dsimp [x] at bad
    nlinarith only [bad,hi,e,hp,ha,ab,pp]
  have ne2 : d ≠ -h := by
    rcases par with e|e
    · exact (oddCase e).2
    intro hh
    have id : (4*k+(b*x+a^2))*D = (d+h)*x*(y+a) := by
      dsimp [D,d,h,x,y] at cross ⊢
      linear_combination cross
    rw [hh, neg_add_cancel, zero_mul, zero_mul] at id
    have bad := (mul_eq_zero.mp id).resolve_right pos.ne'
    dsimp [x] at bad
    nlinarith only [bad,lo,e,hp,ha,ab,pp]
  refine ⟨ab,dl,du,ne1,ne2,pos,?_,cross⟩
  refine ⟨4*k*h^2-d*(a*b*D-(a^2+b^2)*d),?_⟩
  dsimp [D,d,h] at cross ⊢
  linear_combination -(b^2-a^2)^2 * cross

theorem ordered_primes {m n : ℕ} (hm : 0 < m) (mn : m < n) :
    2 ≤ pr m ∧ pr m < pr n := by
  have h := Nat.nth_mem_of_infinite (p:=Nat.Prime) Nat.infinite_setOfPred_prime (m-1)
  unfold pr
  constructor
  · exact_mod_cast h.two_le
  · exact_mod_cast Nat.nth_strictMono (p:=Nat.Prime) Nat.infinite_setOfPred_prime
      (show m-1 < n-1 by omega)

theorem no_zero {m n : ℕ} (hm : 0 < m) (mn : m < n) :
    pr (m+1) * pr n ≠ pr m * pr (n+1) := by
  have lt1 := (ordered_primes hm (Nat.lt_succ_self m)).2
  have lt2 := (ordered_primes hm mn).2
  have prime (i : ℕ) := Nat.nth_mem_of_infinite (p:=Nat.Prime) Nat.infinite_setOfPred_prime (i-1)
  intro e
  have dvd : pr m ∣ pr (m+1) * pr n := ⟨pr (n+1),e⟩
  unfold pr at dvd lt1 lt2
  rw [← Nat.cast_mul, Int.natCast_dvd_natCast] at dvd
  rcases (prime m).dvd_mul.mp dvd with h|h
  · exact lt1.ne (congrArg (Nat.cast : ℕ → ℤ)
      ((Nat.prime_dvd_prime_iff_eq (prime m) (prime (m+1))).mp h))
  · exact lt2.ne (congrArg (Nat.cast : ℕ → ℤ)
      ((Nat.prime_dvd_prime_iff_eq (prime m) (prime n)).mp h))

theorem gap_parity {n : ℕ} (hn : 0 < n) (r : 2 < pr n) :
    pr (n+1)-pr n = 2 ∨ 4 ≤ pr (n+1)-pr n := by
  have lt := (ordered_primes hn (Nat.lt_succ_self n)).2
  have prime (i : ℕ) := Nat.nth_mem_of_infinite (p:=Nat.Prime) Nat.infinite_setOfPred_prime (i-1)
  change pr n < pr (n+1) at lt
  have odd (i : ℕ) (h : 2 < pr i) : Odd (pr i) := by
    have ne : Nat.nth Nat.Prime (i-1) ≠ 2 := by
      intro eq
      unfold pr at h
      rw [eq] at h
      norm_num at h
    obtain ⟨x,hx⟩ := (prime i).odd_of_ne_two ne
    exact ⟨x,by unfold pr; exact_mod_cast hx⟩
  obtain ⟨x,hx⟩ := odd n r
  obtain ⟨y,hy⟩ := odd (n+1) (r.trans lt)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a263399_R1.H1 := by
  intro small large k m n hm mn lo hi ratios
  obtain ⟨hp,hr⟩ := ordered_primes hm mn
  have hup := (ordered_primes hm (Nat.lt_succ_self m)).2
  have hur := (ordered_primes (by omega : 0 < n) (Nat.lt_succ_self n)).2
  let p := pr m
  let r := pr n
  let a := pr (m+1)-p
  let b := pr (n+1)-r
  have ha : 0 < a := sub_pos.mpr hup
  have hb : 0 < b := sub_pos.mpr hur
  have qa : pr (m+1) = p+a := by dsimp [a,p]; omega
  have sb : pr (n+1) = r+b := by dsimp [b,r]; omega
  have dp : 0 < k+pr m^2 := by nlinarith only [hp,lo]
  have dr : 0 < k+pr n^2 := by nlinarith only [hp,hr,dp]
  have eq : (k+(p+a)^2)*(k+r^2) = (k+(r+b)^2)*(k+p^2) := by
    rw [← qa,← sb]
    unfold p r
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast dp.ne')
      (by exact_mod_cast dr.ne')).mp ratios
  let x := 2*p+a
  let y := 2*r+b
  let D := b*y-a*x
  let d := a*y-b*x
  let h := b^2-a^2
  have par := gap_parity (by omega : 0 < n) (by omega)
  obtain ⟨ab,dl,du,ne1,ne2,pos,dvd,cross⟩ :=
    gap_constraints p r a b k hp hr ha hb par lo hi eq
  have nz : d ≠ 0 := by
    intro z
    apply no_zero hm mn
    rw [qa,sb]
    dsimp [d,x,y] at z
    change (p+a)*r = p*(r+b)
    linarith only [z]
  have dx : h*x = a*D-b*d := by dsimp [h,D,d]; ring
  have dy : h*y = b*D-a*d := by dsimp [h,D,d]; ring
  rcases le_or_gt b 80 with cut|cut
  · exact small a b d D cut ha ab dl du nz ne1 ne2 pos dvd m n hm mn qa sb dx dy k lo hi cross
  · exact large a b d D cut ha ab dl du nz ne1 ne2 pos dvd m n hm mn qa sb dx dy k lo hi cross

end OMA.R_oeis_a263399_R1_H1_R1

