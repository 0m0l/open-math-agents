import OMAReductions.R_oeis_a093811_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @IbnouT
-- Agent: Codex
-- Model: GPT-6

namespace RecordDigitBound
open Finset OMA.S_oeis_a093811

theorem sum_tens {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    (∑ v ∈ range (n*10), f v) =
      ∑ p ∈ range n, ∑ d ∈ range 10, f (p*10+d) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ (fun p => ∑ d ∈ range 10, f (p*10+d)) n]

def digitProd (n : ℕ) := (Nat.digits 10 n).prod

theorem digitProd_append {a d : ℕ} (ha : 0<a) (hd : d<10) :
    digitProd (a*10+d) = d*digitProd a := by
  unfold digitProd
  rw [Nat.digits_def' (by decide : 1<10) (by omega : 0<a*10+d), List.prod_cons]
  rw [show (a*10+d)%10=d by omega, show (a*10+d)/10=a by omega]

theorem quotient_gap {n q r w : ℕ} (hn : 0<n) (hq : q∣n) (hr : r∣n)
    (hlt : q<r) (hsize : (q*r)*w ≤ n) : n/r+w ≤ n/q := by
  have qp := Nat.pos_of_dvd_of_pos hq hn
  have rp := Nat.pos_of_dvd_of_pos hr hn
  have hleft : (q*r)*(n/r)=q*n := by rw [Nat.mul_assoc,Nat.mul_div_cancel' hr]
  have hright : (q*r)*(n/q)=r*n := by rw [Nat.mul_comm q r,Nat.mul_assoc,Nat.mul_div_cancel' hq]
  apply Nat.le_of_mul_le_mul_left (c := q*r) _ (by positivity)
  rw [Nat.mul_add,hleft,hright]
  calc
    _ ≤ q*n+n := Nat.add_le_add_left hsize _
    _ = (q+1)*n := (Nat.succ_mul q n).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hlt

theorem sum_prefix_blocks {B I : Finset ℕ} {u : ℕ → ℕ} (w : ℕ)
    (hinj : Set.InjOn u ↑B) (hI : ∀ q ∈ B, u q / 10^w ∈ I)
    (f : ℕ → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ q ∈ B, f (u q) ≤ ∑ r ∈ I, ∑ t ∈ range (10^w), f (r*10^w+t) := by
  let pair (q : ℕ) := (u q/10^w, u q%10^w)
  let weight (v : ℕ × ℕ) := f (v.1*10^w+v.2)
  have recover (q : ℕ) : (pair q).1*10^w+(pair q).2=u q := Nat.div_add_mod' _ _
  have hp : Set.InjOn pair ↑B := by
    intro a ha b hb hab
    apply hinj ha hb
    rw [← recover a,← recover b,hab]
  have sub : B.image pair ⊆ I ×ˢ range (10^w) := by
    intro p h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact mem_product.mpr ⟨hI _ hq, mem_range.mpr (Nat.mod_lt _ (by positivity))⟩
  calc
    _ = ∑ v ∈ B.image pair, weight v := by
      rw [sum_image hp]
      exact sum_congr rfl (fun q _ => congrArg f (recover q).symm)
    _ ≤ ∑ v ∈ I ×ˢ range (10^w), weight v :=
      sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => hf _)
    _ = _ := sum_product' I _ (fun r t => f (r*10^w+t))

theorem digitProd_suffix_bound (n s : ℕ) : digitProd n ≤ digitProd (n/10^s)*9^s := by
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    have h : digitProd n ≤ digitProd (n/10)*9 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [digitProd]
      unfold digitProd
      rw [Nat.digits_def' (by decide : 1<10) (Nat.pos_of_ne_zero hn), List.prod_cons, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    calc
      _ ≤ _ := h.trans (Nat.mul_le_mul_right 9 (ih (n/10)))
      _ = _ := by rw [Nat.div_div_eq_div_mul, pow_succ' 10, pow_succ 9, Nat.mul_assoc]

theorem quotient_value_inj {n : ℕ} {B : Finset ℕ} (hn : 0<n) (hd : ∀ q ∈ B, q∣n) :
    Set.InjOn (fun q => n/q-1) ↑B := by
  intro q hq r hr eq
  have hp (t : ℕ) (ht : t∈B) := Nat.div_pos (Nat.le_of_dvd hn (hd t ht)) (Nat.pos_of_dvd_of_pos (hd t ht) hn)
  have hq' := hp _ hq
  have hr' := hp _ hr
  have he : n/q = n/r := by change n/q-1=n/r-1 at eq; omega
  have hqr := Nat.mul_div_cancel' (hd q hq)
  have hrr := Nat.mul_div_cancel' (hd r hr)
  rw [he] at hqr
  exact Nat.eq_of_mul_eq_mul_right hr' (hqr.trans hrr.symm)

theorem ordinary_group (p : ℕ) :
    (∑ d ∈ range 10, digitProd (p*10+d)) = 45*digitProd p + if p=0 then 1 else 0 := by
  by_cases hp : p=0
  · subst p
    decide
  · simp only [hp, if_false, add_zero]
    have he : (∑ d ∈ range 10, d)=45 := by decide
    rw [← he, sum_mul]
    exact sum_congr rfl (fun d hd => digitProd_append (Nat.pos_of_ne_zero hp) (mem_range.mp hd))

theorem ordinary_prefix_sum (w : ℕ) :
    (∑ v ∈ range (10^w), digitProd v)+1 ≤ 2*45^w := by
  induction w with
  | zero => simp [digitProd]
  | succ w ih =>
    rw [pow_succ, sum_tens]
    simp_rw [ordinary_group]
    rw [sum_add_distrib, ← mul_sum]
    simp only [sum_ite_eq', mem_range, Nat.pow_pos (by decide : 0<10), if_true]
    rw [pow_succ]
    omega

theorem ordinary_inj {n s : ℕ} {B : Finset ℕ} (hn : 0<n) (hd : ∀ q ∈ B, q∣n)
    (hsize : ∀ q ∈ B, q*q*10^s ≤ n) :
    Set.InjOn (fun q => (n/q)/10^s) ↑B := by
  have lt {q r : ℕ} (hq : q∈B) (hr : r∈B) (h : q<r) : (n/r)/10^s<(n/q)/10^s := by
    have hh := (Nat.mul_le_mul_right (10^s) (Nat.mul_le_mul_right r h.le)).trans (hsize _ hr)
    have hv := Nat.div_le_div_right (c := 10^s) (quotient_gap hn (hd q hq) (hd r hr) h hh)
    rwa [Nat.add_div_right _ (by positivity)] at hv
  intro q hq r hr he
  rcases lt_trichotomy q r with h | h | h
  · exact False.elim ((lt hq hr h).ne he.symm)
  · exact h
  · exact False.elim ((lt hr hq h).ne he)

theorem ordinary_decade_nat {n j k : ℕ} (hn : 0<n) (hn0 : 10^k≤n) (hn1 : n<10^(k+1))
    (B : Finset ℕ) (hd : ∀ q∈B, q∣n) (hB : ∀ q∈B, 10^j≤q ∧ q<10^(j+1)) (hjk : j≤k) :
    let s := k-(2*j+2); let w := k+1-j-s
    (∑ q ∈ B, digitProd (n/q)) ≤ (2*45^w)*9^s := by
  let s := k-(2*j+2)
  let w := k+1-j-s
  let u (q : ℕ) := n/q/10^s
  have inj : Set.InjOn u ↑B := by
    by_cases h : 2*j+2≤k
    · apply ordinary_inj hn hd
      intro q hq
      have hh := (hB q hq).2.le
      calc
        _ ≤ (10^(j+1)*10^(j+1))*10^s := by gcongr
        _ = 10^k := by rw [← pow_add,← pow_add]; congr 1; dsimp [s]; omega
        _ ≤ n := hn0
    · have z : s=0 := by dsimp [s]; omega
      intro a ha b hb e
      have eq : n/a=n/b := by simpa only [u,z,pow_zero,Nat.div_one] using e
      exact quotient_value_inj hn hd ha hb (congrArg (fun x : ℕ => x-1) eq)
  have sub : B.image u ⊆ range (10^w) := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    have hqpos := Nat.pos_of_dvd_of_pos (hd _ hq) hn
    have p : k+1=w+s+j := by dsimp [w,s]; omega
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0<10^s)).mpr
    apply (Nat.div_lt_iff_lt_mul hqpos).mpr
    calc
      _ < 10^(k+1) := hn1
      _ = 10^w * 10^s * 10^j := by rw [p,pow_add,pow_add]
      _ ≤ _ := Nat.mul_le_mul_left _ (hB _ hq).1
  have hsum : (∑ q ∈ B, digitProd (u q)) ≤ 2*45^w := by
    calc
      _ = ∑ v ∈ B.image u, digitProd v := by rw [sum_image inj]
      _ ≤ ∑ v ∈ range (10^w), digitProd v := sum_le_sum_of_subset sub
      _ ≤ _ := (Nat.le_add_right _ _).trans (ordinary_prefix_sum w)
  calc
    _ ≤ ∑ q ∈ B, digitProd (u q)*9^s := sum_le_sum (fun q _ => digitProd_suffix_bound _ _)
    _ = _ := (sum_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hsum

/-- Exact digit-product sum of every completion of a positive decimal prefix. -/
theorem linear_completions {a : ℕ} (ha : 0<a) (w : ℕ) :
    (∑ d∈range (10^w), digitProd (a*10^w+d))=digitProd a*45^w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [pow_succ,sum_tens]
    have row (p : ℕ) : (∑ d∈range 10,digitProd (a*(10^w*10)+(p*10+d))) =
        digitProd (a*10^w+p)*45 := by
      simp_rw [show ∀ d : ℕ, a*(10^w*10)+(p*10+d)=(a*10^w+p)*10+d from fun d => by ring]
      rw [ordinary_group,if_neg (by positivity : a*10^w+p≠0),add_zero,Nat.mul_comm]
    simp_rw [row]
    rw [← sum_mul,ih,pow_succ,Nat.mul_assoc]

def halfRight (a c : ℕ) : ℕ := if c=0 then Nat.sqrt (4*a) else
  if c=1 then Nat.sqrt (40*a) else 20

def halfLeft (a c : ℕ) : ℕ := if c=0 then 2 else halfRight a (c-1)

def halfRange (a c : ℕ) : Finset ℕ :=
  Icc (20*10^c*a/halfRight a c) (20*10^c*(a+1)/halfLeft a c)

def halfWeight (a c : ℕ) : ℕ :=
  if halfLeft a c < halfRight a c then ∑ r∈halfRange a c,digitProd r else 0

def halfMembers (B : Finset ℕ) (a j c : ℕ) : Finset ℕ :=
  B.filter fun q => halfLeft a c*10^j≤2*q ∧ 2*q<halfRight a c*10^j

private theorem table_cell : ∀ a : Fin 10, 0<a.val → ∀ c : Fin 3,
    0<halfLeft a c ∧ halfLeft a c≤halfRight a c ∧
    (halfRight a c)^2≤4*a.val*10^c.val ∧ 0<20*10^c.val*a.val/halfRight a c := by decide +kernel

theorem half_table_cost : ∀ a : Fin 10, 0<a.val →
    81*halfWeight a 0+9*halfWeight a 1+halfWeight a 2 ≤ 233280 := by
  decide +kernel

theorem half_members_split {a j : ℕ} {B : Finset ℕ} (a0 : 0<a) (a10 : a<10)
    (band : ∀ q∈B,10^j≤q ∧ q<10^(j+1)) (f : ℕ→ℕ) :
    (∑ q∈B, f q)=(∑ q∈halfMembers B a j 0,f q)+(∑ q∈halfMembers B a j 1,f q)+
      (∑ q∈halfMembers B a j 2,f q) := by
  have ord := Nat.mul_le_mul_right (10^j) (table_cell ⟨a,a10⟩ a0 1).2.1
  change halfRight a 0*10^j≤halfRight a 1*10^j at ord
  simp only [halfMembers,sum_filter]
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  obtain ⟨low,high⟩ := band q hq
  rw [pow_succ] at high
  change f q = ((if 2*10^j≤2*q ∧ 2*q<halfRight a 0*10^j then f q else 0)+
    (if halfRight a 0*10^j≤2*q ∧ 2*q<halfRight a 1*10^j then f q else 0))+
    (if halfRight a 1*10^j≤2*q ∧ 2*q<20*10^j then f q else 0)
  by_cases h : 2*q<halfRight a 0*10^j
  · simp [h,show 2*10^j≤2*q by omega,show ¬halfRight a 0*10^j≤2*q by omega,
      show ¬halfRight a 1*10^j≤2*q by omega]
  · by_cases h' : 2*q<halfRight a 1*10^j
    · simp [h,h',show halfRight a 0*10^j≤2*q by omega,show ¬halfRight a 1*10^j≤2*q by omega]
    · simp [h,h',show halfRight a 1*10^j≤2*q by omega,show 2*q<20*10^j by omega]

private theorem half_prefix {n q a L H j c ell h : ℕ} (div : q∣n)
    (lp : 0<L) (hp : 0<H) (shape : h=j+c+1+ell)
    (nlo : a*10^h≤n) (nhi : n<(a+1)*10^h)
    (qlo : L*10^j≤2*q) (qhi : 2*q≤H*10^j) :
    n/q/10^ell ∈ Icc (20*10^c*a/H) (20*10^c*(a+1)/L) := by
  let d:=n/q
  have qd : q*d=n := Nat.mul_div_cancel' div
  have td : (10:ℕ)^h=10^j*10^c*10*10^ell := by rw [shape]; simp [pow_add]
  have low : (20*10^c*a)*10^ell≤H*d := by
    apply Nat.le_of_mul_le_mul_left (c:=10^j) _ (by positivity)
    calc
      _ = 2*(a*10^h) := by rw [td]; ring
      _ ≤ 2*n := Nat.mul_le_mul_left _ nlo
      _ = (2*q)*d := by rw [←qd]; ring
      _ ≤ (H*10^j)*d := Nat.mul_le_mul_right _ qhi
      _ = _ := by ring
  have high : L*d≤(20*10^c*(a+1))*10^ell := by
    apply Nat.le_of_mul_le_mul_left (c:=10^j) _ (by positivity)
    calc
      _ = (L*10^j)*d := by ring
      _ ≤ (2*q)*d := Nat.mul_le_mul_right _ qlo
      _ = 2*n := by rw [←qd]; ring
      _ ≤ 2*((a+1)*10^h) := Nat.mul_le_mul_left _ nhi.le
      _ = _ := by rw [td]; ring
  apply mem_Icc.mpr
  constructor
  · apply (Nat.le_div_iff_mul_le (by positivity : 0<10^ell)).mpr
    apply Nat.le_of_mul_le_mul_left (c:=H) _ hp
    calc
      _ = ((20*10^c*a/H)*H)*10^ell := by ring
      _ ≤ (20*10^c*a)*10^ell := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ ≤ _ := low
  · apply (Nat.le_div_iff_mul_le lp).mpr
    apply Nat.le_of_mul_le_mul_left (c:=10^ell) _ (by positivity)
    calc
      _ = L*((d/10^ell)*10^ell) := by ring
      _ ≤ L*d := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ ≤ _ := by simpa [Nat.mul_comm] using high

private theorem half_spacing {n q a H j c s h : ℕ} (shape : h=2*j+c+s)
    (nlo : a*10^h≤n) (qhi : 2*q≤H*10^j) (edge : H^2≤4*a*10^c) :
    q*q*10^s≤n := by
  apply Nat.le_of_mul_le_mul_left (c:=4) _ (by decide)
  calc
    _ = (2*q)*(2*q)*10^s := by ring
    _ ≤ (H*10^j)*(H*10^j)*10^s := by gcongr
    _ = H^2*((10^j)^2*10^s) := by ring
    _ ≤ (4*a*10^c)*((10^j)^2*10^s) := Nat.mul_le_mul_right _ edge
    _ = 4*(a*10^h) := by rw [shape,two_mul]; simp only [pow_add]; ring
    _ ≤ 4*n := Nat.mul_le_mul_left _ nlo

theorem half_cell_bound {n a h j c : ℕ} {B : Finset ℕ} (np : 0<n) (a0 : 0<a) (a10 : a<10)
    (c3 : c<3) (j1 : 1≤j) (room : j+c+1≤h)
    (nlo : a*10^h≤n) (nhi : n<(a+1)*10^h) (hd : ∀ q∈B,q∣n) :
    45*9^c*9^j*(∑ q∈halfMembers B a j c,digitProd (n/q)) ≤
      (5^j*9^h)*halfWeight a c := by
  let S:=halfMembers B a j c
  let s:=h-(2*j+c)
  let w:=h-(j+c+1)-s
  have add : h=j+c+1+(s+w) := by dsimp [s,w]; omega
  have width : w+1≤j := by dsimp [s,w]; omega
  obtain ⟨lp,order,edge,pos⟩ := table_cell ⟨a,a10⟩ a0 ⟨c,c3⟩
  by_cases use : halfLeft a c<halfRight a c
  · have spec {q : ℕ} (hq : q∈S) := (mem_filter.mp hq : q∈B ∧ _)
    have inj : Set.InjOn (fun q => (n/q)/10^s) ↑S := by
      by_cases large : 2*j+c≤h
      · apply ordinary_inj np (fun _ hq => hd _ (spec hq).1)
        intro q hq
        exact half_spacing (by dsimp [s]; omega : h=2*j+c+s) nlo (spec hq).2.2.le edge
      · have zero : s=0 := by dsimp [s]; omega
        intro q hq r hr eq
        apply quotient_value_inj np (fun x (hx : x∈S) => hd x (spec hx).1) hq hr
        simpa [zero] using congrArg (fun z : ℕ => z-1) eq
    have wherePrefix (q : ℕ) (hq : q∈S) : (n/q/10^s)/10^w ∈ halfRange a c := by
      rw [Nat.div_div_eq_div_mul (n/q),←pow_add]
      exact half_prefix (hd _ (spec hq).1) lp (lp.trans_le order) add nlo nhi (spec hq).2.1 (spec hq).2.2.le
    have blocks := sum_prefix_blocks w inj wherePrefix (fun d => (digitProd d:ℝ)) (by intro; positivity)
    have fill (v : ℕ) (hv : v∈halfRange a c) :
        (∑ z∈range (10^w),(digitProd (v*10^w+z):ℝ)) = (digitProd v:ℝ)*45^w := by
      exact_mod_cast linear_completions (pos.trans_le (mem_Icc.mp hv).1) w
    rw [sum_congr rfl fill,←sum_mul] at blocks
    have blocksN : (∑ q∈S,digitProd (n/q/10^s))≤(∑ v∈halfRange a c,digitProd v)*45^w := by exact_mod_cast blocks
    have total : (∑ q∈S,digitProd (n/q)) ≤ ((∑ v∈halfRange a c,digitProd v)*45^w)*9^s := by
      calc
        _ ≤ ∑ q∈S,digitProd (n/q/10^s)*9^s := sum_le_sum (fun q _ => digitProd_suffix_bound _ _)
        _ = _ := (sum_mul ..).symm
        _ ≤ _ := Nat.mul_le_mul_right _ blocksN
    rw [halfWeight,if_pos use]
    change 45*9^c*9^j*(∑ q∈S,digitProd (n/q))≤_
    apply (Nat.mul_le_mul_left _ total).trans
    have mul : (45:ℕ)^w=5^w*9^w := by rw [←mul_pow]; norm_num
    have nine : (9:ℕ)^h=9^j*9^c*9*9^s*9^w := by rw [add]; simp only [pow_add,pow_one]; ring
    have five := Nat.pow_le_pow_right (by decide : 0<5) width
    calc
      _ = (5^(w+1)*9^h)*(∑ v∈halfRange a c,digitProd v) := by rw [mul,nine,pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ five)
  · have empty : S=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      have hh := (mem_filter.mp hq : q∈B ∧ _).2
      exact (not_lt_of_ge (Nat.mul_le_mul_right (10^j) (Nat.le_of_not_gt use))) (hh.1.trans_lt hh.2)
    change 45*9^c*9^j*(∑ q∈S,digitProd (n/q))≤_
    simp [empty]

theorem linear_band_nat {n h j : ℕ} (np : 0<n) (nlo : 10^h≤n) (nhi : n<10^(h+1))
    (B : Finset ℕ) (hd : ∀ q∈B,q∣n) (band : ∀ q∈B,10^j≤q ∧ q<10^(j+1))
    (j2 : 2≤j) (room : 3≤j ∨ 5≤h) :
    9^j*(∑ q∈B,digitProd (n/q)) ≤ 64*(5^j*9^h) := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨q,hq⟩
  · simp
  have jh : j≤h := by
    have v := (band q hq).1.trans (Nat.le_of_dvd np (hd q hq))
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp (v.trans_lt nhi)
    omega
  by_cases long : j+3≤h
  · let a:=n/10^h
    have p : 0<(10:ℕ)^h := by positivity
    have ap : 0<a := Nat.div_pos nlo p
    have short : a<10 := by
      apply (Nat.div_lt_iff_lt_mul p).mpr
      simpa [pow_succ,Nat.mul_comm] using nhi
    have down : a*10^h≤n := Nat.div_mul_le_self _ _
    have up : n<(a+1)*10^h := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self a)
    have cell (c : ℕ) (c3 : c<3) := half_cell_bound np ap short c3 (by omega : 1≤j)
      (by omega : j+c+1≤h) down up hd
    have c0:=cell 0 (by decide)
    have c1:=cell 1 (by decide)
    have c2:=cell 2 (by decide)
    have total:=Nat.mul_le_mul_left (5^j*9^h) (half_table_cost ⟨a,short⟩ ap)
    change (5^j*9^h)*(81*halfWeight a 0+9*halfWeight a 1+halfWeight a 2) ≤ _ at total
    rw [half_members_split ap short band]
    norm_num1 at c0 c1 c2
    nlinarith only [c0,c1,c2,total]
  · let m:=h+1-j
    have mj : m≤j := by dsimp [m]; omega
    have hm : j+m=h+1 := by dsimp [m]; omega
    have raw:=ordinary_decade_nat np nlo nhi B hd band jh
    have z : h-(2*j+2)=0 := by omega
    change (∑ q∈B,digitProd (n/q))≤2*45^(h+1-j-(h-(2*j+2)))*9^(h-(2*j+2)) at raw
    simp only [z,Nat.sub_zero,pow_zero,mul_one] at raw
    have mul : (45:ℕ)^m=5^m*9^m := by rw [←mul_pow]; norm_num
    have pp : (9:ℕ)^j*9^m=9^h*9 := by rw [←pow_add,hm,pow_succ]
    calc
      _ ≤ 9^j*(2*45^m) := Nat.mul_le_mul_left _ raw
      _ = 2*(5^m*(9^j*9^m)) := by rw [mul]; ring
      _ = 18*(5^m*9^h) := by rw [pp]; ring
      _ ≤ _ := Nat.mul_le_mul (by decide) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) mj))

theorem linear_tail {n h J : ℕ} (np : 0<n) (nlo : 10^h≤n) (nhi : n<10^(h+1))
    (j2 : 2≤J) (room : 3≤J ∨ 5≤h) :
    (∑ q∈n.divisors with 10^J≤q,(digitProd (n/q):ℝ)) ≤
      16*(5/9:ℝ)^J*9^(h+1) := by
  let S:=n.divisors.filter (fun q => 10^J≤q)
  let M:=max J h+1
  have hd (q : ℕ) (hq : q∈S) := Nat.dvd_of_mem_divisors (mem_filter.mp hq).1
  have cover (q : ℕ) (hq : q∈S) : Nat.log 10 q ∈ Ico J M := by
    apply mem_Ico.mpr
    refine ⟨(Nat.le_log_iff_pow_le (by decide) (Nat.pos_of_dvd_of_pos (hd _ hq) np).ne').mpr
      (mem_filter.mp hq).2,?_⟩
    have le := (Nat.pow_log_le_self 10 (Nat.pos_of_dvd_of_pos (hd _ hq) np).ne').trans
      (Nat.le_of_dvd np (hd _ hq))
    have hh := (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp (le.trans_lt nhi)
    dsimp [M]; omega
  have per (j : ℕ) (hj : j∈Ico J M) :
      (∑ q∈S with Nat.log 10 q=j, (digitProd (n/q):ℝ)) ≤
        (64*9^h)*(5/9:ℝ)^j := by
    have lo: J≤j := (mem_Ico.mp hj).1
    let T:=S.filter (fun q => Nat.log 10 q=j)
    have b (q : ℕ) (hq : q∈T) : 10^j≤q ∧ q<10^(j+1) := by
      obtain ⟨hq',eq⟩ := mem_filter.mp hq
      rw [←eq]
      exact ⟨Nat.pow_log_le_self 10 (Nat.pos_of_dvd_of_pos (hd _ hq') np).ne',
        Nat.lt_pow_succ_log_self (by decide : 1<10) _⟩
    have v:=linear_band_nat np nlo nhi T (fun q hq => hd q (mem_filter.mp hq).1) b
      (by omega) (by omega)
    have realV : (9:ℝ)^j*(∑ q∈T,(digitProd (n/q):ℝ))≤64*(5^j*9^h) := by exact_mod_cast v
    rw [div_pow,←mul_div_assoc]
    apply (le_div_iff₀ (by positivity : 0<(9:ℝ)^j)).mpr
    change (∑ q∈T,(digitProd (n/q):ℝ))*9^j≤_
    linarith only [realV]
  have jm : J≤M := by dsimp [M]; omega
  have geom := geom_sum_Ico_mul_neg (5/9:ℝ) jm
  have bound : (∑ j∈Ico J M,(5/9:ℝ)^j)≤ (9/4)*(5/9:ℝ)^J := by
    have pos : 0≤(5/9:ℝ)^M := by positivity
    linarith only [geom,pos]
  calc
    _ = ∑ j∈Ico J M, ∑ q∈S with Nat.log 10 q=j,(digitProd (n/q):ℝ) :=
      (sum_fiberwise_of_maps_to cover _).symm
    _ ≤ _ := sum_le_sum per
    _ = (64*9^h)*(∑ j∈Ico J M,(5/9:ℝ)^j) := (mul_sum ..).symm
    _ ≤ (64*9^h)*((9/4)*(5/9:ℝ)^J) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- Exact large-cofactor statement of the two-below record reduction. -/

def earlierHead (q : ℕ) : ℕ := (range (99/q+1)).sup digitProd

private theorem earlierHead_total : (∑ q∈Ico 1 100,earlierHead q)=385 := by decide +kernel

theorem earlier_small_cofactors {K n : ℕ} (big : 16≤K) (lt : n<10^(K-1)) :
    (∑ q∈n.divisors with q<100,digitProd (n/q)) ≤ 385*9^(K-3) := by
  let B:=n.divisors.filter (fun q => q<100)
  have sub : B ⊆ Ico 1 100 := by
    intro q hq
    obtain ⟨d,less⟩ := mem_filter.mp hq
    obtain ⟨div,ne⟩ := Nat.mem_divisors.mp d
    exact mem_Ico.mpr ⟨Nat.pos_of_dvd_of_pos div (Nat.pos_of_ne_zero ne),less⟩
  have shape : 10^(K-1)=100*10^(K-3) := by
    rw [show K-1=2+(K-3) by omega,pow_add]; norm_num
  have bound : n/10^(K-3)<100 := (Nat.div_lt_iff_lt_mul (by positivity : 0<(10:ℕ)^(K-3))).mpr (shape ▸ lt)
  have per (q : ℕ) : digitProd (n/q) ≤ earlierHead q*9^(K-3) := by
    apply (digitProd_suffix_bound _ _).trans
    apply Nat.mul_le_mul_right
    have le : n/q/10^(K-3) ≤ 99/q := by
      rw [Nat.div_div_eq_div_mul,Nat.mul_comm q,← Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right (by omega)
    exact le_sup (f:=digitProd) (mem_range.mpr (by omega : n/q/10^(K-3)<99/q+1))
  calc
    _ ≤ ∑ q∈B,earlierHead q*9^(K-3) := sum_le_sum (fun q _ => per q)
    _ ≤ ∑ q∈Ico 1 100,earlierHead q*9^(K-3) := sum_le_sum_of_subset sub
    _ = _ := by rw [←sum_mul,earlierHead_total]

/-- Both record thresholds exceed the entire contribution of every earlier decade. -/
theorem earlier_decade_sum {K n : ℕ} (big : 16≤K) (lt : n<10^(K-1)) :
    digitProductSum n ≤ 785*9^(K-3) := by
  by_cases small : n<10^5
  · have sub : n.divisors⊆range (10^5) := by
      intro d hd
      obtain ⟨div,ne⟩ := Nat.mem_divisors.mp hd
      exact mem_range.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero ne) div).trans_lt small)
    have cap (d : ℕ) (hd : d∈range (10^5)) : digitProd d≤9^5 := by
      simpa only [Nat.div_eq_of_lt (mem_range.mp hd),show digitProd 0=1 by decide,one_mul]
        using digitProd_suffix_bound d 5
    calc
      _ = ∑ d∈n.divisors,digitProd d := rfl
      _ ≤ ∑ d∈range (10^5),digitProd d := sum_le_sum_of_subset sub
      _ ≤ ∑ _d∈range (10^5),(9:ℕ)^5 := sum_le_sum cap
      _ = 10^5*9^5 := by rw [sum_const,card_range,nsmul_eq_mul]; norm_num
      _ ≤ 785*9^13 := by decide
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · let h:=Nat.log 10 n
    have np : 0<n := by omega
    have lower : 10^h≤n := Nat.pow_log_le_self _ np.ne'
    have upper : n<10^(h+1) := Nat.lt_pow_succ_log_self (by decide) _
    have h5 : 5≤h := (Nat.le_log_iff_pow_le (by decide) np.ne').mpr (by omega)
    have hk : h+1≤K-1 := (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp (lower.trans_lt lt)
    have t:=linear_tail (J:=2) np lower upper (by decide) (Or.inr h5)
    have pow : (9:ℝ)^(h+1)≤9^(K-1) := pow_le_pow_right₀ (by norm_num) hk
    have b:=t.trans (mul_le_mul_of_nonneg_left pow (by positivity))
    rw [show K-1=(K-3)+2 by omega,pow_add] at b
    norm_num at b
    have tail : (∑ q∈n.divisors with 100≤q,digitProd (n/q))≤400*9^(K-3) := by
      exact_mod_cast (show (∑ q∈n.divisors with 100≤q,(digitProd (n/q):ℝ))≤400*9^(K-3) by linarith only [b])
    have head:=earlier_small_cofactors big lt
    have split:=sum_filter_add_sum_filter_not n.divisors (fun q => q<100) (fun q => digitProd (n/q))
    simp only [not_lt] at split
    have total : digitProductSum n=∑ q∈n.divisors,digitProd (n/q) :=
      (Nat.sum_divisorsAntidiagonal (fun d _ => (Nat.digits 10 d).prod)).symm.trans
      (Nat.sum_divisorsAntidiagonal' (fun d _ => (Nat.digits 10 d).prod))
    omega

end RecordDigitBound

namespace RecordDigitBound
open Finset OMA.S_oeis_a093811

theorem four_earlier_decades (K n : ℕ) (big : 16≤K) (lt : n<10^(K-1)) :
    81*digitProductSum n < 94*9^K := by
  have bound:=earlier_decade_sum big lt
  have shape : (9:ℕ)^K=9^(K-3)*9^3 := by rw [←pow_add]; congr 1; omega
  rw [shape]
  have p : 0<(9:ℕ)^(K-3) := by positivity
  omega

end RecordDigitBound

theorem OMA.solution : OMA.R_oeis_a093811_R2_H2_R1_H2_R1.H2 :=
  RecordDigitBound.four_earlier_decades
