import OMAReductions.R_oeis_a093811_R1_H3_R1_H1_R1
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

theorem earlier_small_cofactors {K n : ℕ} (big : 3≤K) (lt : n<10^(K-1)) :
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

/-- For short inputs, every cofactor from 100 upwards leaves a different
quotient with at most three digits. -/
theorem earlier_short_tail {K n : ℕ} (big : 3≤K) (lt : n<10^(K-1)) (small : n<10^5) :
    (∑ q∈n.divisors with 100≤q,digitProd (n/q))≤400*9^(K-3) := by
  by_cases zero : n=0
  · simp [zero]
  let B:=n.divisors.filter (fun q => 100≤q)
  let u:=min (K-3) 3
  have inj : Set.InjOn (fun q => n/q) ↑B := by
    intro q hq r hr same
    exact quotient_value_inj (Nat.pos_of_ne_zero zero) (B:=B)
      (fun a ha => (Nat.mem_divisors.mp (mem_filter.mp ha).1).1) hq hr
      (congrArg (fun z : ℕ => z-1) same)
  have shape : (10:ℕ)^(K-1)=10^(K-3)*100 := by
    rw [show K-1=(K-3)+2 by omega,pow_add]; rfl
  have sub : B.image (fun q => n/q) ⊆ range (10^u) := by
    intro d hd
    obtain ⟨q,hq,rfl⟩:=mem_image.mp hd
    have h100:=(mem_filter.mp hq).2
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<q)).mpr
    by_cases low : K-3≤3
    · have e : u=K-3 := min_eq_left low
      rw [e]
      exact (lt.trans_le (shape.le.trans (Nat.mul_le_mul_left _ h100)))
    · have e : u=3 := min_eq_right (by omega)
      rw [e]
      exact (show n<10^3*100 from small).trans_le (Nat.mul_le_mul_left _ h100)
  have u3 : u≤3 := min_le_right .. 
  have uk : u≤K-3 := min_le_left ..
  have five : (5:ℕ)^u≤125 := Nat.pow_le_pow_right (by decide) u3
  calc
    _ = ∑ d∈B.image (fun q => n/q),digitProd d := (sum_image inj).symm
    _ ≤ ∑ d∈range (10^u),digitProd d := sum_le_sum_of_subset sub
    _ ≤ 2*45^u := (Nat.le_add_right _ _).trans (ordinary_prefix_sum u)
    _ = (2*5^u)*9^u := by rw [mul_assoc,←mul_pow]; rfl
    _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) uk)

/-- Both record thresholds exceed every earlier decade, even for the
smallest exponents required in the two conjectures. -/
theorem earlier_decade_sum {K n : ℕ} (big : 3≤K) (lt : n<10^(K-1)) :
    digitProductSum n ≤ 785*9^(K-3) := by
  have tail : (∑ q∈n.divisors with 100≤q,digitProd (n/q))≤400*9^(K-3) := by
    by_cases small : n<10^5
    · exact earlier_short_tail big lt small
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
      exact_mod_cast (show (∑ q∈n.divisors with 100≤q,(digitProd (n/q):ℝ))≤400*9^(K-3) by linarith only [b])
  have head:=earlier_small_cofactors big lt
  have split:=sum_filter_add_sum_filter_not n.divisors (fun q => q<100) (fun q => digitProd (n/q))
  simp only [not_lt] at split
  have total : digitProductSum n=∑ q∈n.divisors,digitProd (n/q) :=
    (Nat.sum_divisorsAntidiagonal (fun d _ => (Nat.digits 10 d).prod)).symm.trans
    (Nat.sum_divisorsAntidiagonal' (fun d _ => (Nat.digits 10 d).prod))
  omega

end RecordDigitBound

namespace DivisorDigitSuffix
open Finset OMA.S_oeis_a093811

def dp (n : ℕ) := (Nat.digits 10 n).prod

theorem dp_step {n : ℕ} (h : 0 < n) : dp n = n%10 * dp (n/10) := by
  simp only [dp, Nat.digits_def' (by decide : 1 < 10) h, List.prod_cons]

def factorValue : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e)::xs => p^e * factorValue xs

def goodFactors : List (ℕ × ℕ) → Prop
  | [] => True
  | (p,_)::xs => p.Prime ∧ p.Coprime (factorValue xs) ∧ goodFactors xs

def factorScore : List (ℕ × ℕ) → ℕ → ℕ
  | [], r => dp r
  | (p,e)::xs, r => ((List.range (e+1)).map fun j => factorScore xs (r * p^j)).sum

theorem factorScore_eq (xs : List (ℕ × ℕ)) (h : goodFactors xs) (r : ℕ) :
    factorScore xs r = ∑ d ∈ (factorValue xs).divisors, dp (r*d) := by
  induction xs generalizing r with
  | nil => simp [factorValue,factorScore]
  | cons entry xs ih =>
    rcases entry with ⟨p,e⟩
    obtain ⟨prime,cop,tail⟩ := h
    have unique : (p^e).Coprime (factorValue xs) := cop.pow_left e
    simp only [factorScore,factorValue,Nat.divisors_mul,Finset.mul_def,
      sum_image (by exact unique.mul_injOn_divisors),
      sum_product' (f := fun a b => dp (r*(a*b))), Nat.sum_divisors_prime_pow prime,
      ih tail,mul_assoc]
    rw [← List.sum_toFinset _ (List.nodup_range (n := e+1))]
    rw [show (List.range (e+1)).toFinset = Finset.range (e+1) by ext; simp]

theorem factorCheck_sound {n : ℕ} {f : List (ℕ × ℕ)}
    (value : factorValue f = n) (good : goodFactors f) :
    digitProductSum n = factorScore f 1 := by
  rw [←value,factorScore_eq f good]
  simp only [one_mul,digitProductSum,dp]

/-- A fixed digit budget allows the kernel to use ordinary quotient and
remainder on literals, while a larger-than-expected input falls back to dp. -/
def fastDigit : ℕ → ℕ → ℕ
  | 0, n => dp n
  | k+1, n => if n=0 then 1 else n%10 * fastDigit k (n/10)

theorem fastDigit_eq (k n : ℕ) : fastDigit k n=dp n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases h : n=0
    · simp [h,fastDigit,dp]
    · rw [fastDigit,if_neg h,ih,←dp_step (Nat.pos_of_ne_zero h)]

def fastScore : List (ℕ × ℕ) → ℕ → ℕ
  | [], r => fastDigit 12 r
  | (p,e)::xs, r => ((List.range (e+1)).map fun j => fastScore xs (r*p^j)).sum

theorem fastScore_eq (xs : List (ℕ × ℕ)) (r : ℕ) : fastScore xs r=factorScore xs r := by
  induction xs generalizing r with
  | nil => exact fastDigit_eq _ _
  | cons e xs ih => rcases e with ⟨p,e⟩; simp only [fastScore,factorScore,ih]

theorem dp_le_self {n : ℕ} (h : 0<n) : dp n≤n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<10
    · simp only [dp,Nat.digits_of_lt 10 n h.ne' small,List.prod_singleton,le_refl]
    have qp : 0<n/10 := Nat.div_pos (by omega) (by decide)
    rw [dp_step h]
    have le := Nat.mul_le_mul (by omega : n%10 ≤ 9) (ih _ (Nat.div_lt_self h (by decide)) qp)
    omega

/-- Within the top ten-integer block the last digit increases. Every
earlier block is bounded by choosing 9 for its last digit. -/
def intervalDigit : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi+1
  | k+1, lo, hi =>
    let top := fastDigit 16 hi
    if lo/10=hi/10 then top
    else max top (9*intervalDigit k (lo/10) (hi/10-1))

theorem dp_same_block {n hi : ℕ} (u : n≤hi) (eq : n/10=hi/10) : dp n ≤ dp hi := by
  by_cases z : n=0
  · subst n
    have lt : hi<10 := by omega
    by_cases hz : hi=0
    · simp [hz]
    simp [dp,Nat.digits_of_lt 10 hi hz lt]
    omega
  have pos := Nat.pos_of_ne_zero z
  rw [dp_step pos,dp_step (by omega : 0<hi),eq]
  exact Nat.mul_le_mul_right _ (by omega)

theorem intervalDigit_sound {n lo hi : ℕ} (l : lo≤n) (u : n≤hi) (k : ℕ) :
    dp n ≤ intervalDigit k lo hi := by
  have cap (x : ℕ) : dp x ≤ 9*dp (x/10) := by
    by_cases z : x=0
    · simp [z,dp]
    rw [dp_step (Nat.pos_of_ne_zero z)]
    exact Nat.mul_le_mul_right _ (by omega)
  induction k generalizing n lo hi with
  | zero =>
    by_cases z : n=0
    · simp [z,dp,intervalDigit]
    · exact (dp_le_self (Nat.pos_of_ne_zero z)).trans (by change n≤hi+1; omega)
  | succ k ih =>
    simp only [intervalDigit,fastDigit_eq]
    split
    next eq => exact dp_same_block u (by omega)
    next ne =>
      by_cases eq : n/10=hi/10
      · exact (dp_same_block u eq).trans (le_max_left _ _)
      · apply le_trans _ (le_max_right _ _)
        apply (cap n).trans
        apply Nat.mul_le_mul_left
        exact ih (by omega) (by omega)

end DivisorDigitSuffix
namespace RecordDigitBound

open OMA.S_oeis_a093811 DivisorDigitSuffix

theorem initial_factored_value {n v : ℕ} (xs : List (ℕ × ℕ))
    (hv : factorValue xs=n) (good : goodFactors xs) (score : fastScore xs 1=v) :
    digitProductSum n=v :=
  (factorCheck_sound hv good).trans ((fastScore_eq xs 1).symm.trans score)

theorem record_of_prior {n v : ℕ} (pos : 0<n) (value : digitProductSum n=v)
    (prior : ∀ m, 0 < m → m≤n-1 → digitProductSum m<v) : recordAt n := by
  refine ⟨pos,?_⟩
  intro m mp before
  rw [value]
  exact prior m mp (by omega)

theorem next_pair_record {n a b c : ℕ} (record : recordAt n)
    (first : digitProductSum n=a) (second : digitProductSum (n+1)=b)
    (third : digitProductSum (n+2)=c) (ac : a<c) (bc : b<c) : recordAt (n+2) := by
  refine ⟨by omega,?_⟩
  intro m mp before
  rw [third]
  by_cases small : m<n
  · have h:=record.2 m mp small
    omega
  · obtain rfl | rfl : m=n ∨ m=n+1 := by omega
    · omega
    · omega

end RecordDigitBound

namespace RecordDigitBound
open Finset DivisorDigitSuffix OMA.S_oeis_a093811

def lowProduct : ℕ → ℕ → ℕ
  | 0, _ => 1
  | w+1, n => n%10 * lowProduct w (n/10)

theorem split_low_full (w n : ℕ) (long : 0<w → 10^(w-1)≤n) :
    digitProd n=lowProduct w n*digitProd (n/10^w) := by
  induction w generalizing n with
  | zero => simp [lowProduct]
  | succ w ih =>
    have hn : 10^w≤n := by simpa using long (by omega)
    have pos : 0<n := (by positivity : 0<(10:ℕ)^w).trans_le hn
    have step : digitProd n=n%10*digitProd (n/10) := by
      unfold digitProd
      rw [Nat.digits_def' (by decide : 1<10) pos,List.prod_cons]
    have tail : 0<w → 10^(w-1)≤n/10 := by
      intro wp
      obtain ⟨u,rfl⟩ : ∃ u,w=u+1 := ⟨w-1,by omega⟩
      rw [pow_succ] at hn
      simpa using (Nat.le_div_iff_mul_le (by decide : 0<10)).mpr hn
    rw [step,lowProduct,ih _ tail,Nat.div_div_eq_div_mul,pow_succ' 10 w,mul_assoc]

def lowDigits : ℕ → ℕ
  | 0 => 0
  | k+1 => lowDigits k + fastDigit 12 (k+1)

theorem lowDigits_eq (k : ℕ) :
    lowDigits k=∑ d∈Ico 1 (k+1),digitProd d := by
  induction k with
  | zero => simp [lowDigits]
  | succ k ih => rw [lowDigits,ih,sum_Ico_succ_top (by omega : 1≤k+1),fastDigit_eq]; rfl

theorem finite_tail_bound {n r : ℕ} (np : 0<n) (right : n≤r) (k : ℕ) :
    (∑ q∈n.divisors with ¬q≤k,digitProd (n/q)) ≤ lowDigits (r/(k+1)) := by
  let B:=n.divisors.filter (fun q => ¬q≤k)
  change (∑ q∈B,digitProd (n/q)) ≤ _
  rw [lowDigits_eq]
  have inj : Set.InjOn (fun q => n/q) ↑B := by
    intro q hq p hp eq
    exact quotient_value_inj np (B:=B)
      (fun d hd => Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
      hq hp (congrArg (fun z : ℕ => z-1) eq)
  rw [←sum_image inj]
  apply sum_le_sum_of_subset
  intro d hd
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
  obtain ⟨dv,hk⟩ := mem_filter.mp hq
  apply mem_Ico.mpr
  constructor
  · exact Nat.div_pos (Nat.le_of_dvd np (Nat.dvd_of_mem_divisors dv)) (Nat.pos_of_mem_divisors dv)
  · exact Nat.lt_succ_of_le ((Nat.div_le_div_right right).trans
      (Nat.div_le_div_left (by omega : k+1≤q) (by omega)))

def bandTriangle : ℕ → ℕ
  | 0 => 0
  | r+1 => bandTriangle r+(r+1)

private theorem low_block {a : ℕ} (pos : 0<a) {b : ℕ} (small : b<10) :
    lowDigits (10*a+b) = lowDigits (10*a-1)+bandTriangle b*dp a := by
  induction b with
  | zero =>
    rw [Nat.add_zero,show 10*a=(10*a-1)+1 by omega,lowDigits,fastDigit_eq]
    rw [show 10*a-1+1=10*a by omega,dp_step (by omega : 0<10*a)]
    simp [bandTriangle]
  | succ b ih =>
    have step : 10*a+(b+1)=(10*a+b)+1 := by omega
    rw [step,lowDigits,fastDigit_eq,ih (by omega),dp_step (by omega : 0<10*a+b+1)]
    rw [show (10*a+b+1)%10=b+1 by omega, show (10*a+b+1)/10=a by omega,
      bandTriangle]
    ring

private theorem low_nines (a : ℕ) : lowDigits (10*(a+1)-1)=45*(1+lowDigits a) := by
  induction a with
  | zero => decide +kernel
  | succ a ih =>
    rw [show 10*(a+1+1)-1=10*(a+1)+9 by omega,low_block (by omega) (by decide),
      ih,show lowDigits (a+1)=lowDigits a+fastDigit 12 (a+1) by rfl,fastDigit_eq]
    change 45*(1+lowDigits a)+45*dp (a+1)=_
    ring

def fastLow : ℕ → ℕ → ℕ
  | 0,n => lowDigits n
  | k+1,n =>
    let a:=n/10
    let b:=n%10
    if a=0 then bandTriangle b
    else 45*(1+fastLow k (a-1))+bandTriangle b*fastDigit 12 a

theorem fastLow_eq (k n : ℕ) : fastLow k n=lowDigits n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [fastLow]
    split_ifs with h
    · have lt : n<10 := by omega
      interval_cases n <;> decide +kernel
    · have pos : 0<n/10 := by omega
      have e := low_block pos (Nat.mod_lt n (by decide : 0<10))
      rw [Nat.div_add_mod] at e
      have nines := low_nines (n/10-1)
      rw [Nat.sub_add_cancel pos] at nines
      rw [e,nines,ih,fastDigit_eq]

def windowSuffix (w x u : ℕ) :=
  ((range (10^w)).filter (fun y => (u*y)%(10^w)=x)).sup (lowProduct w)

theorem low_product_mod (w d : ℕ) : lowProduct w (d%10^w)=lowProduct w d := by
  induction w generalizing d with
  | zero => simp [lowProduct]
  | succ w ih =>
    rw [lowProduct,lowProduct,pow_succ',Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_mul_right ..),ih]

theorem window_suffix_dvd (w : ℕ) {q n : ℕ} (factor : q∣n) :
    lowProduct w (n/q)≤windowSuffix w (n%10^w) (q%10^w) := by
  rw [←low_product_mod w (n/q)]
  apply le_sup
  apply mem_filter.mpr
  exact ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),by rw [←Nat.mul_mod,q.mul_div_cancel' factor]⟩

def windowScore (w lo hi Q x : ℕ) :=
  ∑ q∈Ico 1 Q,intervalDigit 16 (lo/q) (hi/q)*windowSuffix w x (q%10^w)

/-- A shared leading interval and a fixed ending rigorously bound all inputs
in that part of a decimal decade. Only the upper bound for the complementary
small divisors depends on the absolute magnitude of the inputs. -/
theorem window_sum_bound {n w lo hi Q : ℕ} (np : 0<n) (qp : 0<Q)
    (long : 10^(w-1)*Q≤n) (lower : lo≤n/10^w) (upper : n/10^w≤hi) :
    digitProductSum n ≤ windowScore w lo hi Q (n%10^w)+fastLow 16 (((hi+1)*10^w-1)/Q) := by
  let A:=n.divisors.filter (fun q => q≤Q-1)
  have maxn : n≤(hi+1)*10^w-1 := by
    have h:= (Nat.div_lt_iff_lt_mul (by positivity : 0<(10:ℕ)^w)).mp (Nat.lt_succ_of_le upper)
    change n<(hi+1)*10^w at h
    omega
  have tail:=finite_tail_bound np maxn (Q-1)
  rw [Nat.sub_add_cancel qp] at tail
  have head : (∑ q∈A,digitProd (n/q)) ≤ windowScore w lo hi Q (n%10^w) := by
    have sub : A ⊆ Ico 1 Q := by
      intro q hq
      obtain ⟨dv,lt⟩:=mem_filter.mp hq
      exact mem_Ico.mpr ⟨Nat.pos_of_mem_divisors dv,by omega⟩
    unfold windowScore
    apply le_trans _ (sum_le_sum_of_subset sub)
    apply sum_le_sum
    intro q hq
    obtain ⟨dv,small⟩:=mem_filter.mp hq
    have large : 10^(w-1)≤n/q := (Nat.le_div_iff_mul_le (Nat.pos_of_mem_divisors dv)).mpr
      ((Nat.mul_le_mul_left _ (show q≤Q by omega)).trans long)
    rw [split_low_full w (n/q) (fun _ => large),Nat.mul_comm (lowProduct w _)]
    have eq : n/q/10^w=n/10^w/q := by rw [Nat.div_div_eq_div_mul,Nat.mul_comm q,←Nat.div_div_eq_div_mul]
    rw [eq]
    exact Nat.mul_le_mul (intervalDigit_sound (Nat.div_le_div_right lower) (Nat.div_le_div_right upper) 16)
      (window_suffix_dvd w (Nat.dvd_of_mem_divisors dv))
  have split:=sum_filter_add_sum_filter_not n.divisors (fun q => q≤Q-1) (fun q => digitProd (n/q))
  have total : digitProductSum n=∑ q∈n.divisors,digitProd (n/q) :=
    (Nat.sum_divisorsAntidiagonal (fun d _ => (Nat.digits 10 d).prod)).symm.trans
    (Nat.sum_divisorsAntidiagonal' (fun d _ => (Nat.digits 10 d).prod))
  rw [fastLow_eq,total,←split]
  exact Nat.add_le_add head tail

def packDigits (B : ℕ) (c : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => c start + B*packDigits B c (start+1) n

theorem unpack_digit {B : ℕ} (hB : 0<B) (c : ℕ → ℕ) (j start n : ℕ) (hj : j<n)
    (small : ∀ i<n, c (start+i)<B) : packDigits B c start n / B^j % B = c (start+j) := by
  induction j generalizing start n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have h := small 0 (Nat.zero_lt_succ n)
      simp [packDigits,Nat.mod_eq_of_lt (by simpa using h : c start<B)]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h := small 0 (Nat.zero_lt_succ n)
      rw [packDigits,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (by simpa using h : c start<B),zero_add]
      rw [show start+(j+1)=start+1+j by omega]
      exact ih (start+1) n (by omega) (fun i hi => by
        rw [show start+1+i=start+(i+1) by omega]; exact small _ (by omega))

theorem packDigits_sum (B : ℕ) (c : ℕ → ℕ) (start n : ℕ) :
    packDigits B c start n = ∑ i∈range n, c (start+i)*B^i := by
  induction n generalizing start with
  | zero => simp [packDigits]
  | succ n ih =>
    rw [packDigits,sum_range_succ',ih,mul_sum]
    simp only [pow_zero,mul_one,Nat.add_zero]
    rw [add_comm (c start)]
    apply congrArg (·+c start)
    apply sum_congr rfl
    intro i hi
    rw [show start+1+i=start+(i+1) by omega,pow_succ]; ring

def quotientStop (A l r : ℕ) := if A/l=0 then r else min r (A/(A/l)+1)

theorem quotient_stop_range {A l r : ℕ} (lt : l<r) :
    l<quotientStop A l r ∧ quotientStop A l r≤r := by
  unfold quotientStop
  split_ifs with h
  · exact ⟨lt,le_rfl⟩
  · refine ⟨lt_min lt (Nat.lt_succ_of_le ?_),min_le_left ..⟩
    apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)).mpr
    simpa only [Nat.mul_comm l] using Nat.div_mul_le_self A l

def windowPeriod (M : ℕ) (cum : ℕ→ℕ) (t : ℕ) := t/M*cum M + cum (t%M)

theorem window_period_eq {M : ℕ} (mp : 0<M) (f cum : ℕ→ℕ)
    (hc : ∀ t≤M,cum t=∑ u∈range t,f u) (t : ℕ) :
    windowPeriod M cum t=∑ q∈range t,f (q%M) := by
  have shift (k n : ℕ) (hn : n≤M) :
      (∑ j∈range n,f ((k*M+j)%M))=cum n := by
    rw [hc _ hn]
    apply sum_congr rfl
    intro j hj
    rw [Nat.mul_add_mod',Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le hn)]
  have whole (k : ℕ) : (∑ q∈range (k*M),f (q%M))=k*cum M := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,sum_range_add,shift k M le_rfl,ih,Nat.succ_mul]
  have split:=sum_range_add (fun q => f (q%M)) (t/M*M) (t%M)
  rw [Nat.div_add_mod',whole,shift _ _ (Nat.mod_lt t mp).le] at split
  exact split.symm

theorem interval_digit_upper (k lo hi : ℕ) (bounds : lo≤hi) : intervalDigit k lo hi ≤ hi+1 := by
  induction k generalizing lo hi with
  | zero => rfl
  | succ k ih =>
    have top : dp hi≤hi+1 := by
      by_cases h : hi=0
      · simp [h,dp]
      · exact (dp_le_self (Nat.pos_of_ne_zero h)).trans (Nat.le_succ _)
    simp only [intervalDigit,fastDigit_eq]
    split_ifs with eq
    · exact top
    · have less : lo/10≤hi/10-1 := by omega
      exact max_le top ((Nat.mul_le_mul_left 9 (ih _ _ less)).trans (by omega))

def windowCapScore (cap : ℕ → ℕ → ℕ) (w lo hi Q x : ℕ) :=
  ∑ q∈Ico 1 Q,intervalDigit 16 (lo/q) (hi/q)*cap (q%10^w) x

theorem window_upper_score {cap : ℕ → ℕ → ℕ} {w lo hi Q x : ℕ}
    (envelope : ∀ u<10^w,∀ y<10^w,lowProduct w y≤cap u ((u*y)%10^w)) :
    windowScore w lo hi Q x≤windowCapScore cap w lo hi Q x := by
  apply sum_le_sum
  intro q _
  apply Nat.mul_le_mul_left
  apply Finset.sup_le
  intro y hy
  obtain ⟨bound,hit⟩:=mem_filter.mp hy
  simpa only [hit] using envelope (q%10^w) (Nat.mod_lt _ (by positivity)) y (mem_range.mp bound)

end RecordDigitBound
namespace RecordDigitBound.SmallWindow
open Finset RecordDigitBound OMA.S_oeis_a093811

private def columns (j : ℕ) : ℕ := match j/16 with
  | 0 => match j%16 with
    | 0 => 0x51
    | 1 => 0xa321fb65a90d92120244070c142030404007ee18aa4670a8e0e01b305490f1824303005aa119e325078a0a012203860a1018202003660a921e3048606009101c305080c1010012203860a10182020000000000000000000
    | 2 => 0x14404800fc03600b4024006c0120024000012004000e003000a00200060010002000000fc03800c402a008c01c005400e001c00000d803000a80240078018004800c001800000b4028008c01e0064014003c00a0014000
    | 3 => 0x12928863d201987e0093624316900c90700363169214a0488460031e9010cc00451c001ec048a50202a00e00c0648402a01010e000661f8228e0090620062a002118008700002a00d8e00603802a000126c007b00031500
    | 4 => 0x510000048000003f0000036000002d00000360000030000002a0000024000001e00000480000040000003800000300000028000002d00000280000023000001e0000019000003f00000380000031000002a0000023
    | 5 => 0xa20000001200000001f80000003600000005a0000000900000000d800000012000000012000000000000000240000000400000000700000000c00000001400000002000000003000000004000000004000000000
    | 6 => 0x6002401440100078048002001800fc000004803600fc00c00b4038001802400c4000006c02a00b4012008c028002401c008c000005401e012000e0064040001c01400e0000003c03000d800a00a0030001402000a8000
    | 7 => 0x4610390502289e06007200920c826c30c007e500b01440db61e01508106168a00903002a902803c11f92360001804e0792480090062304a000304aa1200e000c2118690600000e701c028016862a01c1000a028e24c0600
    | 8 => 0x380000051000003000000480000028000003f000002d00000360000028000002d00000230000036000001e00000300000019000002a000003f00000240000038000001e00000310000048000002a00000400000023
    | 9 => 0x21049032918c0a2001061850f2a7120000062079846c1f80120020a247143600209000a30aa05a00390360030e30900061c612000e40d800a30aa05a00412001051238a1b0012001881e611b07e000020c30a1e54e2400
    | 10 => 0x144000000000000000480000000000000000fc000000000000000360000000000000000b40000000000000002400000000000000006c0000000000000001200000000000000002400000000000000000
    | 11 => 0x20712285090e10028800e307901e303809120006143060a0c01fc07e0028812202806ce1c36001030608016b062c1680061018048a152a50900020400da046911a036000802460e1e3c70c1200004902a60c982a40480
    | 12 => 0x28000002400000510000023000001e0000048000001e0000048000003f000001900000400000036000003f0000038000002d000003800000300000036000003100000280000030000002a000002d000002a0000023
    | 13 => 0xc61b120a6032000007aaa210a301210a80300090a472011054001925a400100a71f8018924021ea04001c00ab61220f400231180003120e5a20218700049e7e005200e9038024c000632e00083800d8636314000651880
    | 14 => 0x8c018001c03800a0012014401e004800000c40200024048006400c00d802a006000000fc0140018030008c0100120036003c00000a801c002004000b400a00b4024005400000e00240014028007800e00fc030006c000
    | 15 => 0x360000000c0000000288000000120000000500000001200000000480000002000000007e0000000000000000c000000036000000090000000040000000168000000400000000100000000900000001c000000000
    | _ => 0
  | 1 => match j%16 with
    | 0 => 0x1e00000380000030000005100000190000030000002a0000048000003f00000280000024000003f0000038000002d000001e0000036000003100000280000048000002d000002a0000023000004000000360000023
    | 1 => 0x38902401e4092a0c0039802a000aa260d8070304104611b0624011800b20a1236c04801c701300a3001e0001f9012614067e30a80541030032012361800aa006e050e129018000500205a2241230018880e20f025a00780
    | 2 => 0x1800e0060024006402400c40400144000001c010006c014007802a00e004800b40000020012003c018008c03000fc02800d8000002400a004801c00a0036008c03000fc000001400c005402000b401e00a80380120000
    | 3 => 0x4209200030e30900018a2a9029246e28800830c001461540000028e361079e63204800c400082891c0024003920630caa7e20d8010003103cc0010480048212511b60e61680001061850007206c000861e716862aa1f80
    | 4 => 0x51000000000000000000000000000000000480000000000000000000000000000000003f000000000000000000000000000000000360000000000000000000000000000000002d
    | 5 => 0x12611aa5a1048a0e0001038914000c20300a220a9e46901860a024001c60f2000102007f203923270d820601b400030a1830001005ae1f861e50a9202012307000510244000036a18b60a3078e120092054c00081830400
    | 6 => 0xb403000c403000b4014004800e0020000014402800a802a00a0024003c00c001c0000120048008c024008c020006c00a001800000fc04000fc01e007801c0060012001400000d803800e0036006401800540100024000
    | 7 => 0x630d8a3ce04800e0061e6c416800430e002ac2882146029862000062420cb01090000126168e51200882a0092a90002900851500360048628a03a07e0031248311c000107001e91f9200201904600c3600107a00c71c00
    | 8 => 0x3f000002800000380000024000002d0000051000003800000230000030000001e000003600000480000031000001e000002800000480000030000003f000002a0000019000002d0000040000002a00000360000023
    | 9 => 0xa200000000000000000000000000000000000000000120000000000000000000000000000000000000000002400000000000000000000000000000000000000000040
    | 10 => 0x5403600d801200780400018020008c000003c02a014400e00b4030002401800e0000006001e00fc00a008c048001c02400a8000004803000b40100064038001401c00fc000006c024012000c00a0028002001400c4000
    | 11 => 0x2a700a050116b612000101020c92249000062102c014328922a00e2004a16866c006000e504903c00daa0601c080d2078e0060c0046901b00021f861e00718006118248c03007e30380284049e360150008e028a9030900
    | 12 => 0x230000048000003600000380000028000002a0000051000001e0000040000002d0000031000002d00000240000048000001900000380000036000002a0000028000001e000003f000003f000003000000300000023
    | 13 => 0x630d8832c03a07e0020e0030f361ca24000a401904600ab0a2003120c5140638e00000e004985a311c012004021870012552090012107a00a618803600006249051e70212000220a801e91f905a0010a3010a2a0061b00
    | 14 => 0x6c00000000000000036000000000000000144000000000000000120000000000000000b400000000000000048000000000000000024000000000000000240000000000000000fc00000000000000000
    | 15 => 0x24a1c0628700060c004a06200798361028000615361450c02080289046c02902a001809020e2a00309120401f802a916881e400806d2071e501060e00016c00e61180123048048e00123c9030a1000db07e30ca00620380
    | _ => 0
  | 2 => match j%16 with
    | 0 => 0x38000001e000002d0000038000001e00000300000036000005100000310000019000002800000300000048000002a000002d0000048000002a000003f00000230000028000004000000240000036000003f0000023
    | 1 => 0x20a201081c004923620a200a511802491b0e46e04207000db6a20000002103800c309061e60210380079e5a30f300e7188030c24125b20000000018612105100630a80186120a32a03185400aaa7e414401291f80
    | 2 => 0xfc024002404000a001000fc02a005400000a80180018028006400a0144036006c00000e00200020038008c00e00d80240048000008c014001404800b40120120030006000000c401c001c030007800c00b401e003c000
    | 3 => 0x7e00000009000000004800000040000000050000000040000000288000000360000000360000000000000001c000000020000000010000000120000000168000000120000000900000000c00000000c000000000
    | 4 => 0x30000003f00000280000036000001900000240000031000004000000510000028000003600000230000030000003f000001e000002a00000380000048000002d000002d000001e000002a000003800000480000023
    | 5 => 0x1c504001e324061801f880ae00065ac01805490120460091e3000a981220a0ea23078000303400a21b360c0188006a14023690d803870010324001224003900f2050a7e0048070102305a1122a00011a00260f121260a80
    | 6 => 0x1c0120048020006402a00fc0300120000002000a00540240078030008c0380144000002400c0060014008c03600a804000b4000001400e006c01800a001e00c404800d80000018010003c01c00b402400e002800fc000
    | 7 => 0x8403180061c106c00292127029e7e61f800c00620149002090003821e907aa0ea2880101090028c073000004862a10cb62ae04800020c083c00e40240008a36311864720d8004300105031500480018e06516926221680
    | 8 => 0x3f0000000000000000000000000000000005100000000000000000000000000000000036000000000000000000000000000000000480000000000000000000000000000000002d
    | 9 => 0x36e039e5a30a820a009300061408240020012a1f92461079206000207030f001840100a261886329048e02024105400a200c300007e211b61e7018a1201b0038c051800204005b20aaa0a50d860e012401c900103010300
    | 10 => 0xd8040008c02a00b4018006000a001c00000b403800fc02400a001400540120018000014403000e001e008c02400480100014000012002800c40360078020003c00e002400000fc04800a8030006401c006c00c0020000
    | 11 => 0x36c1f8e3ca02902a0030600016c010715001e60d8614200807e00c2a6c30ca00830700060289250e0398460061224102800091c002a9168a28601880e0003690411b00c50e00123048201204a0620091e48207900410000
    | 12 => 0x2d000003000000310000030000002d000003f0000040000003f000001e000001e00000510000028000002a000002a00000280000036000003800000380000036000001900000480000048000002300000240000023
    | 13 => 0x120000000400000000d80000002000000005a0000000c00000001f8000000400000000a2000000000000000040000000120000000300000000900000001400000003600000007000000012000000024000000000
    | 14 => 0x4802a012000a0078038002401400a8000006c01e00d801000b4028001c02000fc0000054030014400c008c040001401800c4000003c02400fc01200640300020024008c000006003600b400e00a0048001801c00e0000
    | 15 => 0xe302b050004921e01c000460c8e9000300467048014216aa36007100ce168224609007e101a03c428861201520002078a6cc00002a503c00010d9e2a0000808a1192003060062900902831fb60600e1811202864890c00
    | _ => 0
  | 3 => match j%16 with
    | 0 => 0x31000003f000001e000002800000280000038000004800000240000030000002d000003f0000051000002a000003800000190000023000002d00000300000040000001e000002a0000036000003600000480000023
    | 1 => 0xa0078032011805a003022410f065421b000e10a8846318907e00406303141270624001220d905a61fa0a20000a005001e00a000002301980a903b0120010e0c7052a1ce090006404a01ec0ac036002121890a363921200
    | 2 => 0x144000000000000000000000000000000000000000000000000000000000000000000000000000000000000048
    | 3 => 0x4920e3628906120800dc02ac07a0124018024e072a147030e04004b00e90298063008000a001e005000a00028a07e6169036204809061c125030c061001f9062311882a103806c215063c109020c016804600c801e00280
    | 4 => 0x4800000360000036000002a000001e00000400000030000002d000002300000190000038000002a0000051000003f000002d000003000000240000048000003800000280000028000001e000003f00000310000023
    | 5 => 0x30912060b2041838001b67e30a100291880183001246a02080000a9e36100400e50a8000c1b0a1e200205400486a240f200611f8024609025ae03101c00daa5a2050012711800c0240e3260100700079212014300a30380
    | 6 => 0xe001c001804800a000e00b40360060000008c0240020030006401200fc024003c00000c40180014040008c00c0144030005400000fc020001c02800b401000d801e006c00000a80140024038007800a012002a0048000
    | 7 => 0x900000001200000001c0000000360000000500000000900000000c0000000120000000100000000000000002880000004000000007e0000000c00000001680000002000000003600000004000000004800000000
    | 8 => 0x24000002300000480000048000001900000360000038000003800000360000028000002a000002a00000280000051000001e000001e000003f0000040000003f000002d000003000000310000030000002d0000023
    | 9 => 0x101101e2121e24018a0132000212304803850330464243600003880660a0a5a90a8070900000a1091218011980ee1412a2001801c302203231b2a3001f800220506366078054704405a000060c00a900aa0f0e7ec0d80
    | 10 => 0x2000c006c01c006403000a804800fc000002400e003c020007803600c4028012000000140100048024008c01e00e003001440000018012005401400a002400fc03800b4000001c00a006001800b402a008c04000d8000
    | 11 => 0xc10c100090740480038636502aa2b21680102001814c0e006c0048a06707b64621f8000303202801510900008e1290c86626288004406003c31c2000001921e111927ea04800800908506003024002822a3169e0ee0d80
    | 12 => 0x4800000000000000000000000000000000036000000000000000000000000000000000510000000000000000000000000000000003f0000000000000000000000000000000002d
    | 13 => 0x5a218925a5018e06012005431410003010037211864630d8a02009403800f08302000012e0ab63210a8612000301cc0a002410400a2a03aa1e907820e02420009052018003007e61f9e0a704920a01b1070600180c40200
    | 14 => 0xfc02800e002400b401c003c010001800000d804800c401e00a0018006c00e001400000b404000a8036008c014006000c00240000144038008c0300078024005400a0020000012003000fc02a00640200048012001c000
    | 15 => 0x2a604923c600a0460002a48116b00811c001201f8a15203900e009120040c900070e003690d8250a018062003366c202c00c300001e3288e28204982a00c1e24011a0049150006c168600e02887e0060690307801050700
    | _ => 0
  | 4 => match j%16 with
    | 0 => 0x480000038000002a000001e000002d000002d00000480000038000002a000001e000003f00000300000023000003600000280000051000004000000310000024000001900000360000028000003f00000300000023
    | 1 => 0x300000000c00000002400000001200000005a000000120000000040000000200000000700000000000000000d8000000360000000a2000000040000000140000000400000000120000000900000001f800000000
    | 2 => 0x3c01e00b400c0078030001c01c00c40000060030012001200b40480014014008c000004802400d800e008c038002002000e0000006c036014400a0064028001801800a8000005402a00fc01000a0040002402400fc000
    | 3 => 0x7e904c05041faa2a015180ca0c8a48606002a3019014104860600000012169290c0c0062703b03c3169e1e00e10086078624303000e1008000028b63601c2010e118e6c9090046502a02820d92120070804202820000000
    | 4 => 0x3f00000360000024000004000000280000023000003f000002a0000048000002d000002a00000480000030000002800000190000031000005100000360000030000001e0000038000002d000001e00000380000023
    | 5 => 0xe201a03231fb0360040a0c90f1200e1200123048046603c05a0000e181141e1d21b0002407885a90a807e00112243002a38224000600a900ac1190a200202305053654600000a10d981e018a012003060070a0670a0900
    | 6 => 0xfc00000000000000024000000000000000024000000000000000480000000000000000b4000000000000000120000000000000001440000000000000003600000000000000006c00000000000000000
    | 7 => 0x6c6002a2810c0a04016907e907802a200804821c1e14909060000d8062602a01e104802521512007060210004c04631698120038000e0e0650503120c028b02a01190064028090a07363c3000e0801fa00ec0c883630180
    | 8 => 0x300000030000003f000003f000001e0000028000002a00000360000038000001900000480000024000002d0000031000002d0000040000001e0000051000002a000002800000380000036000004800000230000023
    | 9 => 0x243240a0ae02005400d9e1240a000e31f800cc120246600181c007867e200300691180306000e1f2030870001aa3600f1012503801801b065aa01203800a92a2305400a118800090912322041000004b65a114200270a80
    | 10 => 0xc4014002002800a000c0120024006c00000fc01c0014038006401000b4030004800000a8024001c048008c00a00fc01e006000000e0018002403000b400e014402a003c000008c0200018040007801200d80360054000
    | 11 => 0x9000000000000000000000000000000000000000000120000000000000000000000000000000000000000002880000000000000000000000000000000000000000040
    | 12 => 0x36000002a0000040000002d0000019000002a000003f000003000000480000028000001e000003100000480000036000001e0000030000002300000380000051000002d000002400000380000028000003f0000023
    | 13 => 0x70703201e10036300119006200127e907801c1004046312120c01fa00ea0a061200d8054502100a0242a2400a88032140e5a604800090430322090600018980a60502a2c0a8038301005a41b1e180038012e0f0a3630180
    | 14 => 0x240100054018006403600e003800d80000014012006001c007801e00fc04000fc000001800a006c020008c024008c0480120000001c00c003c02400a002a00a80280144000002000e004801400b403000c403000b4000
    | 15 => 0x103060800c1520240048e1e302b662a0d8000409101401c3048000922a507867ee16800400c1828300406c001823670c920f21f8008100203c607009000286069119e2a228800c203005090e10000038a12116aa4660480
    | _ => 0
  | 5 => match j%16 with
    | 0 => 0x360000000000000000000000000000000003f00000000000000000000000000000000048000000000000000000000000000000000510000000000000000000000000000000002d
    | 1 => 0x7ea0a865a707860201b201c0141818100005a603b64650482120121000c0f100c004003621faa32301920e009007090a080040300132189e1e10d8e0a0004054605003030200a2e11920a90a8a060243038300202420100
    | 2 => 0x12003800a801e00b4020005400c001400000fc030008c03600a001c004800a002400000d802800fc030008c018003c012002000000b404800e002a0078014006c010001c000014404000c40240064024006000e0018000
    | 3 => 0x1e016823c203886200c1290216a00050000069048e14e01a02a006364800c800c115002a31f8650604907e0001e00302b0047070012c0d92292028046009066c111901031c00366288a00a00980e0032a24407c00890e00
    | 4 => 0x3600000400000023000002a000002d0000048000002800000310000036000001e000002d0000038000003f00000240000028000003f0000048000002a00000300000019000005100000300000038000001e0000023
    | 5 => 0x700000000900000000400000004000000005a000000040000000240000000360000000300000000000000001f800000020000000012000000120000000140000000120000000a20000000c00000000d800000000
    | 6 => 0x6c03000fc00e0078028001402400e0000005402400b400a00b4040002001c00a8000003c0360120010008c030001801400fc000006002a00d800c0064048002402000c4000004801e014401200a0038001c018008c000
    | 7 => 0x62501805030d863600e0800e0c8600c09000e903a01401f9e1201c18082168e483000046300c03c204b62a0070010a078290906007e7029000416920601510052118a2400c002a104b028128aa1e000200c602926c60300
    | 8 => 0x2a000002d000002a000003000000280000031000003600000300000038000002d0000038000003f000003600000400000019000003f0000048000001e0000048000001e00000230000051000002400000280000023
    | 9 => 0x1240a983260a9012000123070f1e38609000200da046911a03600102009142a54a120006101805ac18b05a002060c1003670e1b000a204880a01fc07e0030a183050601224000e307901e30380a20040e2450a121c20000
    | 10 => 0x240000000000000001200000000000000006c000000000000000240000000000000000b4000000000000000360000000000000000fc0000000000000004800000000000000014400000000000000000
    | 11 => 0x90e151e28303020001fb0466078806004806ca0e12141001210016a02a30280364038048607060090c0e0c00d900e016a02a302802420036507090a08004807ec11981e201800121c2a3c5060604028c06290c901210080
    | 12 => 0x40000002a00000480000031000001e00000380000024000003f000002a00000190000030000001e00000360000023000002d00000280000036000002d000003f000002800000480000030000005100000380000023
    | 13 => 0x18c090e0aa00107000a865a00a4006703800062406462030038004aa1230020123188024012121ee01180000d927e10f000a90a800c9000a5a6040854007b636405300251f803031b0233202201c0019ea2214100e11180
    | 14 => 0xa8020001403000a000a00d8030003c00000e0014001c040006400e012001e0054000008c01c0024028008c01200b402a006c00000c4024001803800b400c00fc036004800000fc0180020048007801001440240060000
    | 15 => 0x100000000400000000c0000000200000000500000000c00000001c000000040000000090000000000000000048000000120000000360000000900000001680000003600000007e00000012000000028800000000
    | _ => 0
  | 6 => match j%16 with
    | 0 => 0x2a00000310000038000003f0000019000001e00000230000028000002d00000280000030000003800000400000048000001e0000024000002a00000300000036000002d0000036000003f000004800000510000023
    | 1 => 0x54300301e01b120000a800e6000e3600a800070200462002a180189002e0a027e6018038104200a4120630003a00a2140a12c07807050140321241e0c0118812a05125a30d801c903105a309362401f980720f06a290480
    | 2 => 0x1400a003c014006401e008c02800b4000001800c0048018007802400a803000d8000001c00e005401c008c02a00c403800fc0000020010006002000a003000e004001200000024012006c02400b403600fc0480144000
    | 3 => 0x8206102860e2048004103081430710240018612307922a60d8008206102860e20480028a1e50c9e46a16800c309183c915306c0038e2a711aa62e1f801040c2050c1c40900049236916b67f22880
    | _ => 0
  | _ => 0

def cumulative (j : ℕ) : ℕ := match j/16 with
  | 0 => match j%16 with
    | 0 => 0x0
    | 1 => 0x51
    | 2 => 0x510000000000000048000000000000003f0000000000000036000000000000002d0000000000000024000000000000001b0000000000000012000000000000000900000000000000000000000000000048000000000000004000000000000000380000000000000030000000000000002800000000000000200000000000000018000000000000001000000000000000080000000000000000000000000000003f00000000000000380000000000000031000000000000002a0000000000000023000000000000001c0000000000000015000000000000000e0000000000000007000000000000000000000000000000360000000000000030000000000000002a0000000000000024000000000000001e00000000000000180000000000000012000000000000000c00000000000000060000000000000000000000000000002d00000000000000280000000000000023000000000000001e00000000000000190000000000000014000000000000000f000000000000000a0000000000000005000000000000000000000000000000240000000000000020000000000000001c000000000000001800000000000000140000000000000010000000000000000c000000000000000800000000000000040000000000000000000000000000001b000000000000001800000000000000150000000000000012000000000000000f000000000000000c000000000000000900000000000000060000000000000003000000000000000000000000000000120000000000000010000000000000000e000000000000000c000000000000000a0000000000000008000000000000000600000000000000040000000000000002000000000000000000000000000000090000000000000008000000000000000700000000000000060000000000000005000000000000000400000000000000030000000000000002000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051
    | 3 => 0x510000000000000099000000000000003f000000000000007e000000000000002d0000000000000063000000000000001b00000000000000480000000000000009000000000000002d000000000000004800000000000000640000000000000038000000000000004b000000000000002800000000000000320000000000000018000000000000001900000000000000080000000000000000000000000000003f00000000000000800000000000000031000000000000006a000000000000002300000000000000540000000000000015000000000000003e0000000000000007000000000000002800000000000000360000000000000050000000000000002a000000000000003c000000000000001e00000000000000280000000000000012000000000000001400000000000000060000000000000000000000000000002d00000000000000670000000000000023000000000000005600000000000000190000000000000045000000000000000f0000000000000034000000000000000500000000000000230000000000000024000000000000003c000000000000001c000000000000002d0000000000000014000000000000001e000000000000000c000000000000000f00000000000000040000000000000000000000000000001b000000000000004e00000000000000150000000000000042000000000000000f00000000000000360000000000000009000000000000002a0000000000000003000000000000001e00000000000000120000000000000028000000000000000e000000000000001e000000000000000a00000000000000140000000000000006000000000000000a00000000000000020000000000000000000000000000000900000000000000350000000000000007000000000000002e000000000000000500000000000000270000000000000003000000000000002000000000000000010000000000000019000000000000000000000000000000140000000000000000000000000000000f0000000000000000000000000000000a0000000000000000000000000000000500000000000000000000000000000051
    | 4 => 0x5a00000000000000bd00000000000000900000000000000084000000000000004b00000000000000ab000000000000001e00000000000000600000000000000048000000000000002d000000000000005a000000000000009a000000000000004a000000000000005700000000000000550000000000000042000000000000001e000000000000003d00000000000000160000000000000000000000000000005a000000000000008c000000000000005e000000000000007c000000000000002d000000000000007c000000000000001e0000000000000046000000000000002a0000000000000028000000000000003c000000000000006e000000000000007200000000000000400000000000000037000000000000006800000000000000140000000000000028000000000000003e0000000000000000000000000000003c0000000000000097000000000000002c00000000000000600000000000000041000000000000004d00000000000000140000000000000054000000000000000c0000000000000023000000000000003c00000000000000420000000000000040000000000000003d0000000000000019000000000000003e0000000000000014000000000000001300000000000000200000000000000000000000000000001e0000000000000066000000000000005400000000000000440000000000000023000000000000006e000000000000000a000000000000003a0000000000000034000000000000001e000000000000001e0000000000000052000000000000000e0000000000000026000000000000002d0000000000000014000000000000000a000000000000002600000000000000020000000000000000000000000000001e00000000000000350000000000000022000000000000003c0000000000000005000000000000003f000000000000000a000000000000002000000000000000160000000000000019000000000000000000000000000000260000000000000036000000000000000f000000000000000f000000000000003a00000000000000000000000000000011000000000000002a0000000000000051
    | 5 => 0x5a00000000000000bd000000000000009000000000000000d5000000000000004b00000000000000ab000000000000001e00000000000000a80000000000000048000000000000002d000000000000005a00000000000000d9000000000000004a000000000000005700000000000000550000000000000078000000000000001e000000000000003d0000000000000016000000000000002d000000000000005a000000000000008c000000000000005e00000000000000b2000000000000002d000000000000007c000000000000001e0000000000000076000000000000002a0000000000000028000000000000003c0000000000000098000000000000007200000000000000400000000000000037000000000000008c00000000000000140000000000000028000000000000003e000000000000001e000000000000003c0000000000000097000000000000002c00000000000000a80000000000000041000000000000004d00000000000000140000000000000094000000000000000c0000000000000023000000000000003c000000000000007a0000000000000040000000000000003d0000000000000019000000000000006e0000000000000014000000000000001300000000000000200000000000000028000000000000001e0000000000000066000000000000005400000000000000710000000000000023000000000000006e000000000000000a00000000000000620000000000000034000000000000001e000000000000001e0000000000000075000000000000000e0000000000000026000000000000002d0000000000000032000000000000000a000000000000002600000000000000020000000000000019000000000000001e00000000000000350000000000000022000000000000007b0000000000000005000000000000003f000000000000000a000000000000005800000000000000160000000000000019000000000000000000000000000000570000000000000036000000000000000f000000000000000f000000000000006400000000000000000000000000000011000000000000002a0000000000000074
    | 6 => 0x5a00000000000000bd000000000000009000000000000000d5000000000000009c00000000000000ab000000000000001e00000000000000a800000000000000480000000000000075000000000000005a00000000000000d9000000000000004a000000000000005700000000000000940000000000000078000000000000001e000000000000003d00000000000000160000000000000063000000000000005a000000000000008c000000000000005e00000000000000b2000000000000005a000000000000007c000000000000001e0000000000000076000000000000002a000000000000004c000000000000003c0000000000000098000000000000007200000000000000400000000000000052000000000000008c00000000000000140000000000000028000000000000003e0000000000000030000000000000003c0000000000000097000000000000002c00000000000000a8000000000000004a000000000000004d00000000000000140000000000000094000000000000000c0000000000000023000000000000003c000000000000007a0000000000000040000000000000003d0000000000000061000000000000006e0000000000000014000000000000001300000000000000200000000000000068000000000000001e000000000000006600000000000000540000000000000071000000000000005b000000000000006e000000000000000a00000000000000620000000000000034000000000000004e000000000000001e0000000000000075000000000000000e000000000000002600000000000000550000000000000032000000000000000a000000000000002600000000000000020000000000000039000000000000001e00000000000000350000000000000022000000000000007b000000000000001d000000000000003f000000000000000a000000000000005800000000000000160000000000000029000000000000000000000000000000570000000000000036000000000000000f0000000000000017000000000000006400000000000000000000000000000011000000000000002a0000000000000074
    | 7 => 0x5a00000000000000d5000000000000009000000000000000f9000000000000009c00000000000000fc000000000000001e00000000000000b800000000000000480000000000000093000000000000005a0000000000000121000000000000004a000000000000005f00000000000000940000000000000090000000000000001e000000000000007c00000000000000160000000000000063000000000000005a000000000000009e000000000000005e00000000000000e8000000000000005a00000000000000bb000000000000001e0000000000000082000000000000002a0000000000000079000000000000003c00000000000000d000000000000000720000000000000046000000000000005200000000000000b000000000000000140000000000000059000000000000003e0000000000000030000000000000003c00000000000000b2000000000000002c00000000000000d2000000000000004a000000000000007a000000000000001400000000000000a6000000000000000c0000000000000046000000000000003c00000000000000a2000000000000004000000000000000460000000000000061000000000000008a0000000000000014000000000000003600000000000000200000000000000068000000000000001e000000000000007b0000000000000054000000000000008f000000000000005b00000000000000b6000000000000000a000000000000007000000000000000340000000000000067000000000000001e00000000000000b5000000000000000e000000000000002d00000000000000550000000000000046000000000000000a000000000000005e00000000000000020000000000000039000000000000001e0000000000000044000000000000002200000000000000ab000000000000001d0000000000000075000000000000000a0000000000000062000000000000001600000000000000510000000000000000000000000000008700000000000000360000000000000014000000000000001700000000000000840000000000000000000000000000003b000000000000002a0000000000000074
    | 8 => 0x7d00000000000000d90000000000000097000000000000010900000000000000c40000000000000104000000000000006f00000000000000d6000000000000004b000000000000009300000000000000680000000000000141000000000000004e00000000000000a700000000000000ad000000000000009200000000000000540000000000000088000000000000002e0000000000000063000000000000009900000000000000b2000000000000005f0000000000000118000000000000006400000000000000cb000000000000003900000000000000b800000000000000390000000000000079000000000000006600000000000000d8000000000000007a000000000000005e000000000000007f00000000000000ba0000000000000014000000000000007d00000000000000440000000000000030000000000000005100000000000000d6000000000000003100000000000000d20000000000000068000000000000007e000000000000005300000000000000b800000000000000270000000000000046000000000000003c00000000000000ba0000000000000042000000000000007e0000000000000070000000000000009c0000000000000038000000000000003600000000000000320000000000000068000000000000004f0000000000000087000000000000005d00000000000000af000000000000005b00000000000000c20000000000000013000000000000009a000000000000003d0000000000000067000000000000003a00000000000000b5000000000000001400000000000000350000000000000078000000000000004c000000000000005200000000000000760000000000000002000000000000003900000000000000250000000000000060000000000000002500000000000000eb0000000000000031000000000000007500000000000000370000000000000068000000000000002b0000000000000051000000000000003800000000000000970000000000000036000000000000003c000000000000001c00000000000000920000000000000012000000000000006b00000000000000360000000000000074
    | 9 => 0x7d00000000000000d90000000000000097000000000000014100000000000000c40000000000000104000000000000006f0000000000000127000000000000004b000000000000009300000000000000680000000000000171000000000000004e00000000000000a700000000000000ad00000000000000da00000000000000540000000000000088000000000000002e000000000000008b000000000000009900000000000000b2000000000000005f0000000000000157000000000000006400000000000000cb000000000000003900000000000000e5000000000000003900000000000000790000000000000066000000000000010e000000000000007a000000000000005e000000000000007f00000000000000e20000000000000014000000000000007d0000000000000044000000000000005d000000000000005100000000000000d6000000000000003100000000000000f50000000000000068000000000000007e000000000000005300000000000000ee00000000000000270000000000000046000000000000003c00000000000000d80000000000000042000000000000007e000000000000007000000000000000cc0000000000000038000000000000003600000000000000320000000000000081000000000000004f0000000000000087000000000000005d00000000000000d9000000000000005b00000000000000c2000000000000001300000000000000d9000000000000003d0000000000000067000000000000003a00000000000000d900000000000000140000000000000035000000000000007800000000000000840000000000000052000000000000007600000000000000020000000000000057000000000000002500000000000000600000000000000025000000000000011c00000000000000310000000000000075000000000000003700000000000000b0000000000000002b0000000000000051000000000000003800000000000000c10000000000000036000000000000003c000000000000001c00000000000000d20000000000000012000000000000006b00000000000000360000000000000097
    | 10 => 0x7e00000000000000dd00000000000000a0000000000000015100000000000000dd000000000000012800000000000000a00000000000000167000000000000009c0000000000000093000000000000006a0000000000000177000000000000005a00000000000000bb00000000000000cb0000000000000104000000000000008c00000000000000d0000000000000002e000000000000008b000000000000009c00000000000000ba000000000000006e000000000000016f000000000000008700000000000000fb000000000000007800000000000000e500000000000000420000000000000079000000000000006a0000000000000118000000000000008c000000000000007a00000000000000a70000000000000118000000000000001400000000000000850000000000000056000000000000005d000000000000005600000000000000e2000000000000004600000000000001150000000000000095000000000000007e000000000000005a00000000000000fe00000000000000420000000000000046000000000000004200000000000000e6000000000000005a00000000000000a2000000000000007000000000000000d20000000000000046000000000000004e0000000000000056000000000000008100000000000000560000000000000097000000000000007800000000000000d9000000000000006000000000000000ce000000000000002800000000000000f9000000000000006a0000000000000067000000000000004200000000000000eb0000000000000014000000000000003900000000000000820000000000000096000000000000006e000000000000009e00000000000000380000000000000057000000000000002e0000000000000060000000000000002800000000000001240000000000000040000000000000008d000000000000005a00000000000000e0000000000000006a0000000000000051000000000000003800000000000000c3000000000000003c0000000000000048000000000000003000000000000000f0000000000000003c00000000000000a3000000000000007e0000000000000097
    | 11 => 0x7e00000000000000dd00000000000000a0000000000000015100000000000000dd000000000000012800000000000000a00000000000000167000000000000009c00000000000000e4000000000000006a0000000000000177000000000000005a00000000000000bb00000000000000cb0000000000000104000000000000008c00000000000000d0000000000000002e00000000000000d3000000000000009c00000000000000ba000000000000006e000000000000016f000000000000008700000000000000fb000000000000007800000000000000e5000000000000004200000000000000b8000000000000006a0000000000000118000000000000008c000000000000007a00000000000000a700000000000001180000000000000014000000000000008500000000000000560000000000000093000000000000005600000000000000e2000000000000004600000000000001150000000000000095000000000000007e000000000000005a00000000000000fe00000000000000420000000000000073000000000000004200000000000000e6000000000000005a00000000000000a2000000000000007000000000000000d20000000000000046000000000000004e000000000000005600000000000000a500000000000000560000000000000097000000000000007800000000000000d9000000000000006000000000000000ce000000000000002800000000000000f9000000000000006a0000000000000082000000000000004200000000000000eb0000000000000014000000000000003900000000000000820000000000000096000000000000006e000000000000009e00000000000000380000000000000069000000000000002e0000000000000060000000000000002800000000000001240000000000000040000000000000008d000000000000005a00000000000000e0000000000000006a000000000000005a000000000000003800000000000000c3000000000000003c0000000000000048000000000000003000000000000000f0000000000000003c00000000000000a3000000000000007e0000000000000097
    | 12 => 0x7e00000000000000e500000000000000ae000000000000016300000000000000f1000000000000013c00000000000000b2000000000000017500000000000000a400000000000000e400000000000000bb0000000000000177000000000000006100000000000000c700000000000000da0000000000000114000000000000009b00000000000000dc000000000000003500000000000000d300000000000000e40000000000000102000000000000006e000000000000017500000000000000910000000000000107000000000000008400000000000000ef000000000000004800000000000000b800000000000000a9000000000000015800000000000000cb000000000000007a00000000000000ac0000000000000120000000000000001d000000000000008d000000000000005b0000000000000093000000000000008c000000000000011a000000000000007e000000000000014b000000000000009500000000000000820000000000000060000000000000010400000000000000460000000000000073000000000000006f0000000000000116000000000000008b00000000000000d2000000000000009d00000000000000d200000000000000490000000000000052000000000000005900000000000000a5000000000000007a00000000000000bf00000000000000a20000000000000103000000000000008800000000000000f2000000000000002800000000000000fb000000000000006c0000000000000082000000000000005d000000000000010b0000000000000037000000000000005d00000000000000a500000000000000b60000000000000089000000000000009e000000000000003900000000000000690000000000000040000000000000007800000000000000440000000000000142000000000000005e00000000000000a9000000000000007200000000000000f2000000000000006a000000000000005a000000000000004100000000000000d30000000000000051000000000000006000000000000000490000000000000108000000000000005100000000000000b300000000000000870000000000000097
    | 13 => 0x7e00000000000000e500000000000000ae000000000000018b00000000000000f1000000000000013c00000000000000b2000000000000019900000000000000a400000000000000e400000000000000bb00000000000001c8000000000000006100000000000000c700000000000000da0000000000000137000000000000009b00000000000000dc000000000000003500000000000000f100000000000000e40000000000000102000000000000006e00000000000001bd000000000000009100000000000001070000000000000084000000000000010d000000000000004800000000000000b800000000000000a900000000000001a000000000000000cb000000000000007a00000000000000ac000000000000015f000000000000001d000000000000008d000000000000005b00000000000000ac000000000000008c000000000000011a000000000000007e000000000000018b000000000000009500000000000000820000000000000060000000000000013a00000000000000460000000000000073000000000000006f0000000000000155000000000000008b00000000000000d2000000000000009d000000000000010a00000000000000490000000000000052000000000000005900000000000000d2000000000000007a00000000000000bf00000000000000a2000000000000013b000000000000008800000000000000f20000000000000028000000000000012b000000000000006c0000000000000082000000000000005d00000000000001410000000000000037000000000000005d00000000000000a500000000000000e70000000000000089000000000000009e000000000000003900000000000000910000000000000040000000000000007800000000000000440000000000000172000000000000005e00000000000000a90000000000000072000000000000011c000000000000006a000000000000005a000000000000004100000000000001000000000000000051000000000000006000000000000000490000000000000132000000000000005100000000000000b3000000000000008700000000000000ba
    | 14 => 0x8400000000000000fd00000000000000e4000000000000019d00000000000000f6000000000000015400000000000000b800000000000001b900000000000000a400000000000000e400000000000000ca00000000000001f200000000000000b200000000000000cb00000000000000ee000000000000016700000000000000a400000000000000e0000000000000004a00000000000000f100000000000000fc0000000000000102000000000000008000000000000001c700000000000000b4000000000000014f0000000000000086000000000000011d000000000000007200000000000000b800000000000000ac00000000000001b200000000000000f8000000000000008a00000000000000ac000000000000016f000000000000002200000000000000a9000000000000009a00000000000000ac0000000000000098000000000000013e00000000000000c6000000000000018d00000000000000a400000000000000aa0000000000000068000000000000013a000000000000005400000000000000730000000000000084000000000000018b000000000000009400000000000000da00000000000000bb000000000000014a000000000000004a000000000000005e000000000000007c00000000000000d2000000000000007a00000000000000cb00000000000000c6000000000000014900000000000000b500000000000000fa000000000000002c000000000000014300000000000000a400000000000000820000000000000066000000000000015f0000000000000076000000000000005d00000000000000af0000000000000107000000000000009000000000000000c200000000000000400000000000000091000000000000005200000000000000a800000000000000440000000000000178000000000000007700000000000000e1000000000000007200000000000001240000000000000086000000000000005a000000000000005c0000000000000106000000000000006c000000000000006c00000000000000710000000000000132000000000000005400000000000000c700000000000000b800000000000000ba
    | 15 => 0x84000000000000012000000000000000e400000000000001b500000000000000f6000000000000015b00000000000000b800000000000001f100000000000000a4000000000000010c00000000000000ca000000000000020400000000000000b2000000000000011c00000000000000ee000000000000018500000000000000a400000000000000f2000000000000004a00000000000000f100000000000000fc0000000000000133000000000000008000000000000001e700000000000000b4000000000000015800000000000000860000000000000165000000000000007200000000000000d100000000000000ac00000000000001be00000000000000f800000000000000c000000000000000ac0000000000000199000000000000002200000000000000c1000000000000009a00000000000000ac0000000000000098000000000000017d00000000000000c600000000000001a100000000000000a400000000000000b00000000000000068000000000000016a000000000000005400000000000000960000000000000084000000000000019b0000000000000094000000000000012200000000000000bb0000000000000180000000000000004a000000000000006d000000000000007c00000000000000d2000000000000007a00000000000000f500000000000000c6000000000000016500000000000000b50000000000000102000000000000002c000000000000018300000000000000a400000000000000af000000000000006600000000000001690000000000000076000000000000008a00000000000000af000000000000012b000000000000009000000000000000d700000000000000400000000000000091000000000000005200000000000000e00000000000000044000000000000019c000000000000007700000000000000e60000000000000072000000000000014c00000000000000860000000000000078000000000000005c0000000000000114000000000000006c00000000000000ab00000000000000710000000000000162000000000000005400000000000000e200000000000000b800000000000000ba
    | _ => 0
  | 1 => match j%16 with
    | 0 => 0x84000000000000012000000000000000e400000000000001b50000000000000111000000000000015b00000000000000b800000000000001f100000000000000a4000000000000013c00000000000000ca000000000000020400000000000000b2000000000000011c000000000000013f000000000000018500000000000000a400000000000000f2000000000000004a000000000000010300000000000000fc0000000000000133000000000000008000000000000001e700000000000000dc0000000000000158000000000000008600000000000001650000000000000072000000000000011900000000000000ac00000000000001be00000000000000f800000000000000c000000000000000b50000000000000199000000000000002200000000000000c1000000000000009a00000000000000cc0000000000000098000000000000017d00000000000000c600000000000001a100000000000000e300000000000000b00000000000000068000000000000016a000000000000005400000000000000960000000000000084000000000000019b0000000000000094000000000000012200000000000000d30000000000000180000000000000004a000000000000006d000000000000007c0000000000000108000000000000007a00000000000000f500000000000000c6000000000000016500000000000000fd0000000000000102000000000000002c000000000000018300000000000000a400000000000000bf000000000000006600000000000001690000000000000076000000000000008a00000000000000dc000000000000012b000000000000009000000000000000d7000000000000004000000000000000d1000000000000005200000000000000e00000000000000044000000000000019c000000000000007f00000000000000e60000000000000072000000000000014c0000000000000086000000000000009c000000000000005c0000000000000114000000000000006c00000000000000ab00000000000000a90000000000000162000000000000005400000000000000e200000000000000b800000000000000ba
    | 1 => 0x84000000000000012000000000000000e400000000000001d30000000000000111000000000000015b00000000000000b8000000000000022900000000000000a4000000000000013c00000000000000ca000000000000023400000000000000b2000000000000011c000000000000013f00000000000001d600000000000000a400000000000000f2000000000000004a000000000000011c00000000000000fc00000000000001330000000000000080000000000000021700000000000000dc00000000000001580000000000000086000000000000018f0000000000000072000000000000011900000000000000ac000000000000020600000000000000f800000000000000c000000000000000b500000000000001d8000000000000002200000000000000c1000000000000009a00000000000000f40000000000000098000000000000017d00000000000000c600000000000001c500000000000000e300000000000000b0000000000000006800000000000001a900000000000000540000000000000096000000000000008400000000000001d30000000000000094000000000000012200000000000000d300000000000001ad000000000000004a000000000000006d000000000000007c0000000000000126000000000000007a00000000000000f500000000000000c6000000000000019b00000000000000fd0000000000000102000000000000002c00000000000001b400000000000000a400000000000000bf000000000000006600000000000001910000000000000076000000000000008a00000000000000dc0000000000000173000000000000009000000000000000d7000000000000004000000000000000fe000000000000005200000000000000e0000000000000004400000000000001c6000000000000007f00000000000000e60000000000000072000000000000016f0000000000000086000000000000009c000000000000005c0000000000000154000000000000006c00000000000000ab00000000000000a90000000000000198000000000000005400000000000000e200000000000000b800000000000000dd
    | 2 => 0xa0000000000000014400000000000000e800000000000002130000000000000120000000000000016b00000000000000ca000000000000025300000000000000aa000000000000013c00000000000000d1000000000000024c00000000000000b30000000000000144000000000000013f00000000000001e000000000000000f5000000000000010a0000000000000065000000000000011c0000000000000134000000000000013f0000000000000088000000000000022700000000000000ff000000000000015c00000000000000bc00000000000001950000000000000084000000000000011900000000000000cf000000000000020600000000000000fd000000000000010800000000000000c900000000000001ea000000000000003d00000000000000f100000000000000a300000000000000f400000000000000a6000000000000019900000000000000c800000000000001f500000000000000e800000000000000bc000000000000006800000000000001c70000000000000054000000000000009600000000000000c300000000000001e3000000000000009d000000000000013a00000000000000fb00000000000001b3000000000000008900000000000000790000000000000091000000000000012600000000000000a400000000000000f900000000000000cc000000000000019b00000000000001160000000000000102000000000000005000000000000001ea00000000000000b000000000000000bf000000000000007b00000000000001b1000000000000007900000000000000c200000000000000e60000000000000181000000000000009900000000000000fb000000000000004300000000000000fe000000000000005200000000000000f4000000000000004400000000000001e600000000000000ac00000000000000ee00000000000000ba0000000000000181000000000000009e000000000000009c000000000000008d000000000000015c000000000000007300000000000000b300000000000000c7000000000000019a000000000000008100000000000000e200000000000000c700000000000000dd
    | 3 => 0xa0000000000000014a00000000000000e800000000000002210000000000000120000000000000018300000000000000ca000000000000027700000000000000aa000000000000015500000000000000d1000000000000027000000000000000b30000000000000175000000000000013f000000000000022000000000000000f5000000000000015b0000000000000065000000000000011c000000000000013400000000000001460000000000000088000000000000023700000000000000ff000000000000017700000000000000bc00000000000001a90000000000000084000000000000013700000000000000cf000000000000023000000000000000fd000000000000014000000000000000c90000000000000232000000000000003d000000000000011e00000000000000a300000000000000f400000000000000a600000000000001a100000000000000c8000000000000020700000000000000e800000000000000cb000000000000006800000000000001df000000000000005400000000000000b900000000000000c30000000000000213000000000000009d000000000000017900000000000000fb00000000000001db000000000000008900000000000000af0000000000000091000000000000012600000000000000a4000000000000010200000000000000cc00000000000001a5000000000000011600000000000001140000000000000050000000000000020600000000000000b000000000000000e7000000000000007b00000000000001e7000000000000007900000000000000e500000000000000e600000000000001b10000000000000099000000000000013a000000000000004300000000000000fe000000000000005200000000000000f9000000000000004400000000000001f200000000000000ac000000000000010300000000000000ba00000000000001a1000000000000009e00000000000000c9000000000000008d000000000000017a000000000000007300000000000000dd00000000000000c700000000000001d20000000000000081000000000000012a00000000000000c700000000000000dd
    | 4 => 0xa2000000000000015200000000000000fa00000000000002410000000000000120000000000000018f00000000000000e600000000000002a700000000000000f2000000000000015500000000000000d4000000000000027a00000000000000c80000000000000199000000000000014400000000000002320000000000000118000000000000019300000000000000b6000000000000011c0000000000000138000000000000015200000000000000a000000000000002370000000000000109000000000000018f00000000000000e600000000000001e90000000000000084000000000000013700000000000000d4000000000000023e0000000000000118000000000000014400000000000000d80000000000000250000000000000006e000000000000016600000000000000ac00000000000000f400000000000000ac00000000000001b100000000000000c8000000000000020f00000000000000fc00000000000000ef00000000000000a000000000000001df000000000000006600000000000000b900000000000000ca000000000000022500000000000000a000000000000001850000000000000114000000000000020500000000000000c800000000000000b700000000000000ac000000000000012600000000000000ac000000000000010200000000000000d200000000000001b5000000000000013400000000000001440000000000000050000000000000021600000000000000d400000000000000e7000000000000008400000000000001e9000000000000008200000000000000f9000000000000010900000000000001e700000000000000a00000000000000152000000000000007000000000000000fe000000000000005200000000000000fd0000000000000050000000000000020a00000000000000d4000000000000010300000000000000c800000000000001c100000000000000d400000000000000c9000000000000008e0000000000000180000000000000008200000000000000f900000000000000f400000000000001d800000000000000960000000000000152000000000000010600000000000000dd
    | 5 => 0xa2000000000000015200000000000000fa00000000000002410000000000000120000000000000018f00000000000000e600000000000002a700000000000000f2000000000000015500000000000000d4000000000000027a00000000000000c80000000000000199000000000000014400000000000002320000000000000118000000000000019300000000000000b6000000000000016d0000000000000138000000000000015200000000000000a000000000000002370000000000000109000000000000018f00000000000000e600000000000001e90000000000000084000000000000013700000000000000d4000000000000023e0000000000000118000000000000014400000000000000d80000000000000250000000000000006e000000000000016600000000000000ac000000000000013c00000000000000ac00000000000001b100000000000000c8000000000000020f00000000000000fc00000000000000ef00000000000000a000000000000001df000000000000006600000000000000b900000000000000ca000000000000022500000000000000a000000000000001850000000000000114000000000000020500000000000000c800000000000000b700000000000000ac000000000000016500000000000000ac000000000000010200000000000000d200000000000001b5000000000000013400000000000001440000000000000050000000000000021600000000000000d400000000000000e7000000000000008400000000000001e9000000000000008200000000000000f9000000000000010900000000000001e700000000000000a0000000000000015200000000000000700000000000000134000000000000005200000000000000fd0000000000000050000000000000020a00000000000000d4000000000000010300000000000000c800000000000001c100000000000000d400000000000000c9000000000000008e0000000000000180000000000000008200000000000000f900000000000000f400000000000001d8000000000000009600000000000001520000000000000106000000000000010a
    | 6 => 0xab000000000000016a000000000000011d000000000000026b000000000000014d000000000000019300000000000000ef00000000000002b100000000000000f9000000000000015500000000000000d4000000000000028a00000000000000e400000000000001bd000000000000016c0000000000000232000000000000011e000000000000019b00000000000000bc000000000000016d0000000000000189000000000000015a00000000000000b50000000000000255000000000000012c00000000000001b300000000000000e900000000000001ef00000000000000890000000000000137000000000000011c000000000000023e0000000000000126000000000000015c00000000000000f60000000000000270000000000000006e000000000000016a00000000000000b0000000000000013c00000000000000eb00000000000001f900000000000000cf00000000000002210000000000000115000000000000010b00000000000000bb00000000000001e1000000000000006900000000000000b90000000000000100000000000000026500000000000000a000000000000001910000000000000128000000000000021d00000000000000e000000000000000b700000000000000ae000000000000016500000000000000d9000000000000013a000000000000011100000000000001bb000000000000014300000000000001580000000000000065000000000000022800000000000000d500000000000000e700000000000000a8000000000000021900000000000000ba00000000000000f9000000000000011300000000000001f700000000000000b2000000000000016200000000000000700000000000000134000000000000006d00000000000001250000000000000081000000000000024000000000000000d9000000000000010f00000000000000d700000000000001cf00000000000000dd00000000000000c900000000000000a000000000000001a000000000000000ac000000000000012900000000000000f400000000000001e000000000000000a2000000000000015e000000000000010e000000000000010a
    | 7 => 0xab0000000000000197000000000000011d000000000000029b000000000000014d00000000000001c400000000000000ef00000000000002e100000000000000f9000000000000018200000000000000d4000000000000029e00000000000000e400000000000001cf000000000000016c0000000000000240000000000000011e00000000000001a300000000000000bc000000000000016d000000000000018900000000000001ab00000000000000b5000000000000027d000000000000012c00000000000001dd00000000000000e900000000000002190000000000000089000000000000015f000000000000011c00000000000002620000000000000126000000000000016b00000000000000f6000000000000027c000000000000006e000000000000017100000000000000b0000000000000013c00000000000000eb000000000000024100000000000000cf00000000000002690000000000000115000000000000012e00000000000000bb0000000000000205000000000000006900000000000000dc0000000000000100000000000000028500000000000000a000000000000001ac0000000000000128000000000000022700000000000000e000000000000000bd00000000000000ae000000000000016500000000000000d90000000000000179000000000000011100000000000001fb000000000000014300000000000001970000000000000065000000000000024600000000000000d5000000000000010500000000000000a8000000000000023500000000000000ba00000000000001110000000000000113000000000000020900000000000000b2000000000000016700000000000000700000000000000134000000000000006d000000000000015b0000000000000081000000000000027800000000000000d9000000000000014700000000000000d7000000000000020500000000000000dd00000000000000e200000000000000a000000000000001b800000000000000ac000000000000013e00000000000000f400000000000001f000000000000000a20000000000000167000000000000010e000000000000010a
    | 8 => 0xae00000000000001a3000000000000013800000000000002a5000000000000016b00000000000001fc00000000000000f800000000000002e10000000000000100000000000000018200000000000000e000000000000002bc000000000000011a00000000000001df00000000000001990000000000000240000000000000012000000000000001af00000000000000d8000000000000016d000000000000019e00000000000001db0000000000000106000000000000027f000000000000013600000000000001f500000000000000ee000000000000023100000000000000ba000000000000015f000000000000011c000000000000026800000000000001380000000000000173000000000000010f00000000000002ac0000000000000076000000000000019500000000000000b0000000000000013c00000000000000f4000000000000025900000000000000fc0000000000000277000000000000013d000000000000017600000000000000bc000000000000020d000000000000007e00000000000000dc000000000000011200000000000002af00000000000000e800000000000001ac000000000000012d000000000000023700000000000000e400000000000000d100000000000000d8000000000000016500000000000000f40000000000000179000000000000011a0000000000000201000000000000015700000000000001bf000000000000006c00000000000002660000000000000114000000000000010500000000000000ae000000000000024700000000000000de000000000000011d0000000000000136000000000000024900000000000000b2000000000000016b000000000000007e0000000000000134000000000000007c000000000000017f00000000000000c0000000000000028a00000000000000d9000000000000014f00000000000000da0000000000000215000000000000010000000000000000e200000000000000b800000000000001ee00000000000000ac00000000000001420000000000000103000000000000021000000000000000a800000000000001830000000000000146000000000000010a
    | 9 => 0xae00000000000001a3000000000000013800000000000002e4000000000000016b00000000000001fc00000000000000f800000000000003090000000000000100000000000000018200000000000000e000000000000002f4000000000000011a00000000000001df00000000000001990000000000000264000000000000012000000000000001af00000000000000d8000000000000019a000000000000019e00000000000001db000000000000010600000000000002d0000000000000013600000000000001f500000000000000ee000000000000026900000000000000ba000000000000015f000000000000011c000000000000028b00000000000001380000000000000173000000000000010f00000000000002dc0000000000000076000000000000019500000000000000b0000000000000015a00000000000000f4000000000000025900000000000000fc00000000000002ad000000000000013d000000000000017600000000000000bc0000000000000255000000000000007e00000000000000dc000000000000011200000000000002e000000000000000e800000000000001ac000000000000012d000000000000025500000000000000e400000000000000d100000000000000d8000000000000018d00000000000000f40000000000000179000000000000011a0000000000000249000000000000015700000000000001bf000000000000006c00000000000002960000000000000114000000000000010500000000000000ae000000000000028600000000000000de000000000000011d0000000000000136000000000000027300000000000000b2000000000000016b000000000000007e000000000000014d000000000000007c000000000000017f00000000000000c000000000000002b700000000000000d9000000000000014f00000000000000da0000000000000255000000000000010000000000000000e200000000000000b8000000000000021800000000000000ac00000000000001420000000000000103000000000000024600000000000000a800000000000001830000000000000146000000000000012d
    | 10 => 0xae00000000000001a3000000000000013800000000000002e4000000000000016b00000000000001fc00000000000000f800000000000003090000000000000100000000000000018200000000000000e000000000000002f4000000000000011a00000000000001df00000000000001990000000000000264000000000000012000000000000001af00000000000000d8000000000000019a000000000000019e00000000000001db000000000000010600000000000002d0000000000000018700000000000001f500000000000000ee000000000000026900000000000000ba000000000000015f000000000000011c000000000000028b00000000000001380000000000000173000000000000010f00000000000002dc0000000000000076000000000000019500000000000000b0000000000000015a00000000000000f4000000000000025900000000000000fc00000000000002ad000000000000013d000000000000017600000000000000bc0000000000000255000000000000007e0000000000000124000000000000011200000000000002e000000000000000e800000000000001ac000000000000012d000000000000025500000000000000e400000000000000d100000000000000d8000000000000018d00000000000000f40000000000000179000000000000011a0000000000000249000000000000015700000000000001bf000000000000006c00000000000002960000000000000114000000000000010500000000000000ae000000000000028600000000000000de000000000000011d000000000000017e000000000000027300000000000000b2000000000000016b000000000000007e000000000000014d000000000000007c000000000000017f00000000000000c000000000000002b700000000000000d9000000000000014f00000000000000da0000000000000255000000000000010000000000000000e200000000000000b8000000000000021800000000000000ac00000000000001420000000000000103000000000000024600000000000000a800000000000001830000000000000146000000000000016d
    | 11 => 0xae00000000000001b80000000000000138000000000000031a000000000000016b000000000000023200000000000000f8000000000000031b000000000000010000000000000001a000000000000000e00000000000000334000000000000011a00000000000001e500000000000001990000000000000284000000000000012000000000000001d200000000000000d8000000000000019a000000000000019e00000000000001ea000000000000010600000000000002fa0000000000000187000000000000024600000000000000ee000000000000027700000000000000ba000000000000018c000000000000011c00000000000002bb0000000000000138000000000000017c000000000000010f00000000000002f4000000000000007600000000000001cd00000000000000b0000000000000015a00000000000000f4000000000000027100000000000000fc00000000000002cb000000000000013d00000000000001b500000000000000bc000000000000025f000000000000007e00000000000001470000000000000112000000000000032800000000000000e800000000000001b3000000000000012d000000000000027900000000000000e400000000000000fb00000000000000d8000000000000018d00000000000000f4000000000000018b000000000000011a0000000000000279000000000000015700000000000001ec000000000000006c00000000000002a60000000000000114000000000000011e00000000000000ae00000000000002be00000000000000de0000000000000122000000000000017e000000000000028f00000000000000b200000000000001aa000000000000007e000000000000014d000000000000007c000000000000019a00000000000000c000000000000002db00000000000000d9000000000000019700000000000000da00000000000002610000000000000100000000000000010a00000000000000b8000000000000024000000000000000ac000000000000014a0000000000000103000000000000025a00000000000000a800000000000001b40000000000000146000000000000016d
    | 12 => 0xc300000000000001d40000000000000139000000000000033a0000000000000193000000000000023600000000000001250000000000000351000000000000010900000000000001a000000000000000e00000000000000344000000000000012200000000000001ed00000000000001b20000000000000296000000000000013200000000000001f600000000000000d8000000000000019a00000000000001cf00000000000001ee000000000000010b000000000000033a00000000000001910000000000000252000000000000013f000000000000028900000000000000cf000000000000018c000000000000013800000000000002db000000000000013a00000000000001a4000000000000013c00000000000002fa00000000000000ac00000000000001cd00000000000000bc000000000000015a00000000000000fb0000000000000285000000000000010500000000000002db000000000000015b00000000000001b500000000000000d7000000000000028900000000000000810000000000000147000000000000014a000000000000033000000000000000ee00000000000001fb000000000000013c000000000000028700000000000000e4000000000000011300000000000000f0000000000000018d000000000000011700000000000001af000000000000011d00000000000002a9000000000000015700000000000001f400000000000000ab00000000000002ac0000000000000123000000000000011e00000000000000bc00000000000002d600000000000000de000000000000013a00000000000001a1000000000000029100000000000000d600000000000001da0000000000000084000000000000014d00000000000000bb00000000000001a600000000000000c700000000000002db00000000000000ed00000000000001a700000000000000e3000000000000027f000000000000011b000000000000010a00000000000000e2000000000000024000000000000000b000000000000001820000000000000108000000000000026400000000000000f000000000000001c00000000000000158000000000000016d
    | 13 => 0xc300000000000001d40000000000000139000000000000035d0000000000000193000000000000023600000000000001250000000000000399000000000000010900000000000001a000000000000000e0000000000000037a000000000000012200000000000001ed00000000000001b200000000000002ce000000000000013200000000000001f600000000000000d800000000000001c200000000000001cf00000000000001ee000000000000010b000000000000036400000000000001910000000000000252000000000000013f00000000000002da00000000000000cf000000000000018c000000000000013800000000000002f9000000000000013a00000000000001a4000000000000013c000000000000033a00000000000000ac00000000000001cd00000000000000bc000000000000018700000000000000fb00000000000002850000000000000105000000000000030c000000000000015b00000000000001b500000000000000d700000000000002b600000000000000810000000000000147000000000000014a000000000000035400000000000000ee00000000000001fb000000000000013c00000000000002cf00000000000000e4000000000000011300000000000000f000000000000001a6000000000000011700000000000001af000000000000011d00000000000002e1000000000000015700000000000001f400000000000000ab00000000000002e20000000000000123000000000000011e00000000000000bc000000000000030000000000000000de000000000000013a00000000000001a100000000000002b900000000000000d600000000000001da0000000000000084000000000000016b00000000000000bb00000000000001a600000000000000c7000000000000031a00000000000000ed00000000000001a700000000000000e300000000000002be000000000000011b000000000000010a00000000000000e2000000000000027000000000000000b000000000000001820000000000000108000000000000029400000000000000f000000000000001c000000000000001580000000000000190
    | 14 => 0xc600000000000001e00000000000000154000000000000036500000000000001ac0000000000000266000000000000012c00000000000003b9000000000000014800000000000001a000000000000000e40000000000000388000000000000012200000000000001f900000000000001d000000000000003040000000000000140000000000000021e000000000000012000000000000001c200000000000001d400000000000001fe000000000000010e000000000000037400000000000001b400000000000002520000000000000154000000000000030a0000000000000120000000000000018c000000000000013e000000000000030b000000000000014000000000000001b80000000000000164000000000000034000000000000000c8000000000000020500000000000000bc000000000000018700000000000001020000000000000285000000000000010e0000000000000324000000000000018800000000000001c100000000000000fa00000000000002f6000000000000008a00000000000001470000000000000152000000000000035600000000000000fa0000000000000217000000000000013c00000000000002e1000000000000010e000000000000015b000000000000010200000000000001a6000000000000012000000000000001b3000000000000012c0000000000000301000000000000015c000000000000020c00000000000000dc00000000000002e2000000000000013e000000000000011e00000000000000bc000000000000030600000000000000f0000000000000015e00000000000001ab00000000000002d7000000000000010e00000000000001e200000000000000a8000000000000016b00000000000000bc00000000000001ae00000000000000dc000000000000031a00000000000000fc00000000000001cb000000000000012200000000000002ce0000000000000148000000000000010a00000000000000e4000000000000027a00000000000000c80000000000000186000000000000011c00000000000002be00000000000000f000000000000001d8000000000000018e0000000000000190
    | 15 => 0xc600000000000001e00000000000000154000000000000036500000000000001ac0000000000000266000000000000012c00000000000003b9000000000000014800000000000001bb00000000000000e40000000000000388000000000000012200000000000001f900000000000001d000000000000003040000000000000140000000000000021e000000000000012000000000000001f800000000000001d400000000000001fe000000000000010e000000000000037400000000000001b400000000000002520000000000000154000000000000030a000000000000012000000000000001dd000000000000013e000000000000030b000000000000014000000000000001b80000000000000164000000000000034000000000000000c8000000000000020500000000000000bc000000000000019900000000000001020000000000000285000000000000010e0000000000000324000000000000018800000000000001c100000000000000fa00000000000002f6000000000000008a00000000000001740000000000000152000000000000035600000000000000fa0000000000000217000000000000013c00000000000002e1000000000000010e000000000000015b000000000000010200000000000001ee000000000000012000000000000001b3000000000000012c0000000000000301000000000000015c000000000000020c00000000000000dc00000000000002e2000000000000013e000000000000012700000000000000bc000000000000030600000000000000f0000000000000015e00000000000001ab00000000000002d7000000000000010e00000000000001e200000000000000a8000000000000018f00000000000000bc00000000000001ae00000000000000dc000000000000031a00000000000000fc00000000000001cb000000000000012200000000000002ce0000000000000148000000000000014900000000000000e4000000000000027a00000000000000c80000000000000186000000000000011c00000000000002be00000000000000f000000000000001d8000000000000018e0000000000000190
    | _ => 0
  | 2 => match j%16 with
    | 0 => 0xd80000000000000208000000000000018c000000000000036b00000000000001c00000000000000282000000000000012c00000000000003bf000000000000014e00000000000001bb00000000000000ed00000000000003a8000000000000015300000000000001f900000000000001df000000000000031c000000000000015b0000000000000222000000000000012500000000000001f800000000000001d40000000000000216000000000000013800000000000003aa00000000000001be0000000000000266000000000000016c000000000000030c000000000000012400000000000001dd000000000000018f000000000000031b000000000000016300000000000001e80000000000000169000000000000035000000000000000dd000000000000020500000000000000bf0000000000000199000000000000014a000000000000028d000000000000012a000000000000034e000000000000018800000000000001cd000000000000010c0000000000000308000000000000008c000000000000017400000000000001910000000000000356000000000000010f000000000000023b000000000000016900000000000002e9000000000000011d000000000000016b000000000000010300000000000001ee000000000000015600000000000001fb000000000000013a000000000000031f0000000000000184000000000000021000000000000000e800000000000002f0000000000000013e000000000000012700000000000000e9000000000000034600000000000000f7000000000000017600000000000001ce00000000000002d7000000000000011700000000000001ee00000000000000b1000000000000018f00000000000000e000000000000001e600000000000000dc000000000000032c000000000000011a00000000000001ef000000000000012800000000000002d80000000000000150000000000000014900000000000000ff00000000000002aa00000000000001070000000000000192000000000000013500000000000002de00000000000000f300000000000001e000000000000001950000000000000190
    | 1 => 0xd80000000000000208000000000000018c00000000000003a300000000000001c00000000000000282000000000000012c00000000000003dd000000000000014e00000000000001bb00000000000000ed00000000000003d5000000000000015300000000000001f900000000000001df0000000000000354000000000000015b00000000000002220000000000000125000000000000021600000000000001d40000000000000216000000000000013800000000000003da00000000000001be0000000000000266000000000000016c0000000000000342000000000000012400000000000001dd000000000000018f000000000000036c000000000000016300000000000001e80000000000000169000000000000038100000000000000dd000000000000020500000000000000bf00000000000001b2000000000000014a000000000000028d000000000000012a0000000000000376000000000000018800000000000001cd000000000000010c0000000000000338000000000000008c00000000000001740000000000000191000000000000039e000000000000010f000000000000023b00000000000001690000000000000313000000000000011d000000000000016b0000000000000103000000000000021b000000000000015600000000000001fb000000000000013a00000000000003670000000000000184000000000000021000000000000000e8000000000000031a000000000000013e000000000000012700000000000000e9000000000000038500000000000000f7000000000000017600000000000001ce00000000000002fa000000000000011700000000000001ee00000000000000b100000000000001b700000000000000e000000000000001e600000000000000dc000000000000036c000000000000011a00000000000001ef000000000000012800000000000002fc0000000000000150000000000000014900000000000000ff00000000000002e0000000000000010700000000000001920000000000000135000000000000031d00000000000000f300000000000001e0000000000000019500000000000001b3
    | 2 => 0xd80000000000000208000000000000018c00000000000003a500000000000001c5000000000000028a000000000000012e00000000000003e5000000000000015c00000000000001bb00000000000000f600000000000003e7000000000000016e000000000000020100000000000001f30000000000000374000000000000016000000000000002360000000000000148000000000000021600000000000001e6000000000000023a000000000000016e00000000000003e800000000000001e1000000000000029e00000000000001740000000000000362000000000000015c00000000000001dd00000000000001aa00000000000003a200000000000001b400000000000001e80000000000000169000000000000038100000000000000de000000000000020900000000000000c600000000000001b200000000000001500000000000000299000000000000013c000000000000037c000000000000019700000000000001e50000000000000110000000000000034800000000000000a8000000000000017400000000000001a000000000000003bc000000000000013c000000000000024700000000000001870000000000000343000000000000012400000000000001870000000000000134000000000000021b000000000000016e000000000000022b0000000000000182000000000000037900000000000001b1000000000000025800000000000000e8000000000000031a000000000000013e000000000000012700000000000000ec000000000000038b0000000000000100000000000000017a00000000000001d8000000000000030a000000000000011a00000000000001fa00000000000000c600000000000001b700000000000000ec00000000000001fe0000000000000100000000000000037600000000000001330000000000000217000000000000012e0000000000000314000000000000017a00000000000001490000000000000114000000000000030a000000000000014600000000000001a2000000000000015d000000000000035d00000000000000fc000000000000020400000000000001d400000000000001b3
    | 3 => 0xd80000000000000247000000000000018c00000000000003c900000000000001c50000000000000293000000000000012e0000000000000425000000000000015c00000000000001e300000000000000f600000000000003f7000000000000016e000000000000024000000000000001f3000000000000039e0000000000000160000000000000024b0000000000000148000000000000021600000000000001e60000000000000264000000000000016e000000000000040000000000000001e100000000000002a40000000000000174000000000000038a000000000000015c00000000000001f600000000000001aa00000000000003ac00000000000001b40000000000000239000000000000016900000000000003b700000000000000de000000000000022400000000000000c600000000000001b2000000000000015000000000000002d1000000000000013c000000000000039c000000000000019700000000000001ed0000000000000110000000000000038000000000000000a8000000000000019700000000000001a000000000000003ca000000000000013c000000000000027d00000000000001870000000000000367000000000000012400000000000001990000000000000134000000000000021b000000000000016e000000000000024e0000000000000182000000000000038d00000000000001b1000000000000025d00000000000000e80000000000000362000000000000013e000000000000015400000000000000ec000000000000039d000000000000010000000000000001c200000000000001d8000000000000033a000000000000011a000000000000021200000000000000c600000000000001b700000000000000ec000000000000022f000000000000010000000000000003920000000000000133000000000000021e000000000000012e0000000000000344000000000000017a000000000000016700000000000001140000000000000316000000000000014600000000000001cf000000000000015d000000000000037b00000000000000fc000000000000021300000000000001d400000000000001b3
    | 4 => 0xd80000000000000247000000000000018c00000000000003c900000000000002040000000000000293000000000000012e0000000000000425000000000000015c000000000000020700000000000000f600000000000003f7000000000000016e000000000000024000000000000001fc000000000000039e0000000000000160000000000000024b0000000000000148000000000000025600000000000001e60000000000000264000000000000016e0000000000000400000000000000020900000000000002a40000000000000174000000000000038a000000000000015c000000000000020600000000000001aa00000000000003ac00000000000001b4000000000000023900000000000001ba00000000000003b700000000000000de000000000000022400000000000000c600000000000001e8000000000000015000000000000002d1000000000000013c000000000000039c00000000000001b200000000000001ed0000000000000110000000000000038000000000000000a8000000000000019700000000000001a000000000000003ca000000000000013c000000000000027d00000000000001bf0000000000000367000000000000012400000000000001990000000000000134000000000000023b000000000000016e000000000000024e0000000000000182000000000000038d00000000000001b9000000000000025d00000000000000e80000000000000362000000000000013e000000000000019c00000000000000ec000000000000039d000000000000010000000000000001c20000000000000205000000000000033a000000000000011a000000000000021200000000000000c600000000000001c900000000000000ec000000000000022f00000000000001000000000000000392000000000000017b000000000000021e000000000000012e0000000000000344000000000000017a000000000000019700000000000001140000000000000316000000000000014600000000000001cf0000000000000175000000000000037b00000000000000fc000000000000021300000000000001d400000000000001b3
    | 5 => 0xd80000000000000247000000000000018c00000000000003f900000000000002040000000000000293000000000000012e0000000000000464000000000000015c000000000000020700000000000000f6000000000000041f000000000000016e000000000000024000000000000001fc00000000000003d40000000000000160000000000000024b0000000000000148000000000000026f00000000000001e60000000000000264000000000000016e0000000000000424000000000000020900000000000002a4000000000000017400000000000003bb000000000000015c000000000000020600000000000001aa00000000000003ec00000000000001b4000000000000023900000000000001ba000000000000040800000000000000de000000000000022400000000000000c60000000000000210000000000000015000000000000002d1000000000000013c00000000000003d200000000000001b200000000000001ed000000000000011000000000000003a300000000000000a8000000000000019700000000000001a000000000000003fa000000000000013c000000000000027d00000000000001bf00000000000003a60000000000000124000000000000019900000000000001340000000000000259000000000000016e000000000000024e000000000000018200000000000003b700000000000001b9000000000000025d00000000000000e8000000000000039a000000000000013e000000000000019c00000000000000ec00000000000003e5000000000000010000000000000001c200000000000002050000000000000367000000000000011a000000000000021200000000000000c600000000000001f600000000000000ec000000000000022f000000000000010000000000000003b0000000000000017b000000000000021e000000000000012e000000000000036e000000000000017a00000000000001970000000000000114000000000000034e000000000000014600000000000001cf000000000000017500000000000003c300000000000000fc000000000000021300000000000001d400000000000001d6
    | 6 => 0xe6000000000000025b000000000000019400000000000003f90000000000000213000000000000029f0000000000000176000000000000046a00000000000001680000000000000207000000000000013500000000000004270000000000000173000000000000027800000000000001fc00000000000003da000000000000018d000000000000027b000000000000014b000000000000026f0000000000000210000000000000028800000000000001700000000000000444000000000000022c00000000000002a4000000000000018600000000000003d90000000000000174000000000000020600000000000001bf000000000000040400000000000001bd000000000000024100000000000001ce0000000000000416000000000000012f000000000000023000000000000000d50000000000000210000000000000015000000000000002dd0000000000000142000000000000041200000000000001b700000000000001f5000000000000014600000000000003d900000000000000ae000000000000019700000000000001d100000000000003fa000000000000013f00000000000002a500000000000001e700000000000003a8000000000000013f00000000000001bd000000000000014f0000000000000259000000000000018a000000000000026a000000000000018200000000000003c700000000000001d2000000000000026d00000000000000e800000000000003ac0000000000000150000000000000019c00000000000000f300000000000003f50000000000000107000000000000020a000000000000020f00000000000003710000000000000159000000000000021200000000000000cf00000000000001f600000000000001240000000000000233000000000000010400000000000003e000000000000001a8000000000000022200000000000001520000000000000398000000000000017a00000000000001970000000000000137000000000000036e000000000000014700000000000001e7000000000000019300000000000003d50000000000000105000000000000022b00000000000001e900000000000001d6
    | 7 => 0xe600000000000002620000000000000194000000000000040b000000000000021300000000000002b10000000000000176000000000000048a0000000000000168000000000000022000000000000001350000000000000451000000000000017300000000000002b700000000000001fc000000000000040a000000000000018d00000000000002c3000000000000014b000000000000026f000000000000021000000000000002900000000000000170000000000000044e000000000000022c00000000000002b9000000000000018600000000000003fd0000000000000174000000000000022400000000000001bf000000000000043400000000000001bd000000000000026400000000000001ce000000000000044e000000000000012f000000000000028100000000000000d50000000000000210000000000000015000000000000002e60000000000000142000000000000041e00000000000001b7000000000000020d000000000000014600000000000003ed00000000000000ae00000000000001ba00000000000001d10000000000000430000000000000013f00000000000002cf00000000000001e700000000000003e8000000000000013f00000000000001ea000000000000014f0000000000000259000000000000018a000000000000026f000000000000018200000000000003d500000000000001d2000000000000028800000000000000e800000000000003c4000000000000015000000000000001c400000000000000f300000000000004130000000000000107000000000000023b000000000000020f00000000000003b90000000000000159000000000000024800000000000000cf00000000000001f600000000000001240000000000000239000000000000010400000000000003f000000000000001a80000000000000231000000000000015200000000000003b4000000000000017a00000000000001c4000000000000013700000000000003920000000000000147000000000000021f000000000000019300000000000003fd0000000000000105000000000000026a00000000000001e900000000000001d6
    | 8 => 0xea0000000000000272000000000000019a0000000000000423000000000000021300000000000002c900000000000001ae000000000000049a000000000000019e0000000000000220000000000000013a0000000000000463000000000000017c00000000000002d30000000000000201000000000000042800000000000001cc00000000000002db000000000000018a000000000000026f00000000000002160000000000000290000000000000017c000000000000046e000000000000023600000000000002dd0000000000000186000000000000041d00000000000001bc000000000000022400000000000001c6000000000000043600000000000001cc000000000000028800000000000001dd0000000000000478000000000000013600000000000002a900000000000001260000000000000210000000000000015800000000000002ea0000000000000154000000000000041e00000000000001cb000000000000023d0000000000000154000000000000041d00000000000000ae00000000000001ba00000000000001da0000000000000436000000000000015400000000000002d30000000000000200000000000000041e0000000000000154000000000000022200000000000001580000000000000259000000000000018a0000000000000277000000000000019a00000000000003dd00000000000001f0000000000000028800000000000001040000000000000404000000000000016200000000000001c400000000000000f4000000000000041d00000000000001220000000000000247000000000000023200000000000003bf000000000000017c000000000000029000000000000000ea00000000000001f6000000000000012600000000000002450000000000000104000000000000040000000000000001d0000000000000023d000000000000017c00000000000003b4000000000000019e00000000000001c4000000000000013a00000000000003a0000000000000014a000000000000023300000000000001c0000000000000040f00000000000001360000000000000272000000000000021600000000000001d6
    | 9 => 0xea0000000000000272000000000000019a0000000000000423000000000000021300000000000002c900000000000001ae000000000000049a000000000000019e0000000000000220000000000000013a0000000000000463000000000000017c00000000000002d30000000000000201000000000000042800000000000001cc00000000000002db000000000000018a00000000000002ae00000000000002160000000000000290000000000000017c000000000000046e000000000000023600000000000002dd0000000000000186000000000000041d00000000000001bc000000000000022400000000000001c6000000000000043600000000000001cc000000000000028800000000000001dd0000000000000478000000000000013600000000000002a900000000000001260000000000000261000000000000015800000000000002ea0000000000000154000000000000041e00000000000001cb000000000000023d0000000000000154000000000000041d00000000000000ae00000000000001ba00000000000001da0000000000000436000000000000015400000000000002d30000000000000200000000000000041e000000000000015400000000000002220000000000000158000000000000028f000000000000018a0000000000000277000000000000019a00000000000003dd00000000000001f0000000000000028800000000000001040000000000000404000000000000016200000000000001c400000000000000f4000000000000041d00000000000001220000000000000247000000000000023200000000000003bf000000000000017c000000000000029000000000000000ea000000000000023e000000000000012600000000000002450000000000000104000000000000040000000000000001d0000000000000023d000000000000017c00000000000003b4000000000000019e00000000000001c4000000000000013a00000000000003a0000000000000014a000000000000023300000000000001c0000000000000040f0000000000000136000000000000027200000000000002160000000000000203
    | 10 => 0x10500000000000002aa00000000000001a10000000000000441000000000000024000000000000002d500000000000001c3000000000000049c00000000000001a30000000000000220000000000000014c0000000000000493000000000000017c00000000000002eb0000000000000229000000000000043000000000000001de00000000000002db000000000000018e00000000000002ae000000000000021f00000000000002b800000000000001bb0000000000000480000000000000025900000000000002e10000000000000195000000000000042f00000000000001bf000000000000022400000000000001c600000000000004560000000000000204000000000000029400000000000001fb0000000000000478000000000000014200000000000002b90000000000000128000000000000026100000000000001a900000000000003020000000000000185000000000000042400000000000001e40000000000000261000000000000015d000000000000042b00000000000000af00000000000001ba00000000000002220000000000000446000000000000017e00000000000002d30000000000000214000000000000043e000000000000015a000000000000022e0000000000000158000000000000028f00000000000001c9000000000000027f00000000000001bd000000000000041300000000000001ff00000000000002a40000000000000107000000000000040e000000000000016b00000000000001c4000000000000012a000000000000041d000000000000013e0000000000000277000000000000023c00000000000003d7000000000000017c000000000000029800000000000000f2000000000000023e0000000000000153000000000000028d0000000000000119000000000000042a00000000000001d50000000000000251000000000000019700000000000003ba00000000000001a500000000000001c4000000000000015e00000000000003e00000000000000158000000000000025700000000000001c0000000000000041f000000000000014e0000000000000276000000000000021c0000000000000203
    | 11 => 0x10500000000000002e000000000000001a10000000000000481000000000000024000000000000002f800000000000001c300000000000004c600000000000001a3000000000000024d000000000000014c00000000000004ab000000000000017c00000000000003030000000000000229000000000000043a00000000000001de00000000000002e2000000000000018e00000000000002ae000000000000021f00000000000002e500000000000001bb00000000000004b8000000000000025900000000000003200000000000000195000000000000045300000000000001bf000000000000024c00000000000001c6000000000000046a000000000000020400000000000002a900000000000001fb000000000000048a000000000000014200000000000002bf0000000000000128000000000000026100000000000001a900000000000003530000000000000185000000000000045400000000000001e40000000000000299000000000000015d000000000000044900000000000000af00000000000001dd0000000000000222000000000000046a000000000000017e00000000000002e50000000000000214000000000000044e000000000000015a00000000000002330000000000000158000000000000028f00000000000001c900000000000002c700000000000001bd000000000000043b00000000000001ff00000000000002d500000000000001070000000000000444000000000000016b00000000000001e2000000000000012a000000000000043d000000000000013e0000000000000286000000000000023c00000000000003e5000000000000017c00000000000002a100000000000000f2000000000000023e000000000000015300000000000002cc0000000000000119000000000000047200000000000001d5000000000000027b000000000000019700000000000003ea00000000000001a500000000000001dd000000000000015e00000000000003fc0000000000000158000000000000027200000000000001c0000000000000042b000000000000014e000000000000027e000000000000021c0000000000000203
    | 12 => 0x120000000000000031000000000000001e0000000000000048f000000000000025e000000000000032000000000000001c800000000000004d600000000000001b8000000000000024d000000000000015200000000000004b1000000000000017c00000000000003030000000000000256000000000000047a00000000000001e600000000000002fe00000000000001b800000000000002ae000000000000022e00000000000002fd00000000000001d600000000000004be000000000000026300000000000003280000000000000196000000000000045300000000000001fe000000000000024c00000000000001de0000000000000494000000000000023a00000000000002b5000000000000021400000000000004aa000000000000014600000000000002cb0000000000000136000000000000026100000000000001ac000000000000035300000000000001d60000000000000466000000000000020c00000000000002d10000000000000164000000000000046100000000000000d200000000000001dd000000000000022e000000000000047c000000000000019000000000000002e90000000000000219000000000000044e000000000000015a00000000000002570000000000000190000000000000028f00000000000001de00000000000002eb00000000000001ea0000000000000445000000000000021300000000000002ed000000000000010a000000000000044c000000000000017200000000000001e2000000000000012a000000000000047300000000000001860000000000000296000000000000025f0000000000000415000000000000018200000000000002b5000000000000010e000000000000023e000000000000015c00000000000002d80000000000000122000000000000047400000000000001d500000000000002c300000000000001a0000000000000040a00000000000001d600000000000001dd0000000000000170000000000000041a000000000000017c000000000000027a00000000000001cf000000000000043b00000000000001500000000000000282000000000000021c0000000000000203
    | 13 => 0x120000000000000031000000000000001e000000000000004bc000000000000025e000000000000032000000000000001c8000000000000050600000000000001b8000000000000024d000000000000015200000000000004e2000000000000017c0000000000000303000000000000025600000000000004aa00000000000001e600000000000002fe00000000000001b800000000000002db000000000000022e00000000000002fd00000000000001d600000000000004fd000000000000026300000000000003280000000000000196000000000000049300000000000001fe000000000000024c00000000000001de00000000000004d3000000000000023a00000000000002b5000000000000021400000000000004c8000000000000014600000000000002cb0000000000000136000000000000027f00000000000001ac000000000000035300000000000001d600000000000004b7000000000000020c00000000000002d10000000000000164000000000000048900000000000000d200000000000001dd000000000000022e00000000000004a6000000000000019000000000000002e900000000000002190000000000000478000000000000015a0000000000000257000000000000019000000000000002b700000000000001de00000000000002eb00000000000001ea000000000000047b000000000000021300000000000002ed000000000000010a0000000000000484000000000000017200000000000001e2000000000000012a00000000000004ab00000000000001860000000000000296000000000000025f000000000000044b000000000000018200000000000002b5000000000000010e0000000000000257000000000000015c00000000000002d8000000000000012200000000000004bc00000000000001d500000000000002c300000000000001a0000000000000045200000000000001d600000000000001dd0000000000000170000000000000043d000000000000017c000000000000027a00000000000001cf000000000000045f00000000000001500000000000000282000000000000021c0000000000000226
    | 14 => 0x120000000000000031000000000000001e000000000000004bc0000000000000267000000000000032000000000000001c8000000000000050600000000000001b8000000000000025d000000000000015200000000000004e2000000000000017c0000000000000303000000000000027100000000000004aa00000000000001e600000000000002fe00000000000001b800000000000002fb000000000000022e00000000000002fd00000000000001d600000000000004fd000000000000029000000000000003280000000000000196000000000000049300000000000001fe000000000000027c00000000000001de00000000000004d3000000000000023a00000000000002b5000000000000025300000000000004c8000000000000014600000000000002cb000000000000013600000000000002bf00000000000001ac000000000000035300000000000001d600000000000004b7000000000000025d00000000000002d10000000000000164000000000000048900000000000000d200000000000001dd000000000000022e00000000000004a6000000000000019000000000000002e900000000000002210000000000000478000000000000015a0000000000000257000000000000019000000000000002c900000000000001de00000000000002eb00000000000001ea000000000000047b000000000000022b00000000000002ed000000000000010a000000000000048400000000000001720000000000000206000000000000012a00000000000004ab000000000000018600000000000002960000000000000287000000000000044b000000000000018200000000000002b5000000000000010e000000000000028d000000000000015c00000000000002d8000000000000012200000000000004bc000000000000020d00000000000002c300000000000001a0000000000000045200000000000001d600000000000002250000000000000170000000000000043d000000000000017c000000000000027a0000000000000217000000000000045f00000000000001500000000000000282000000000000021c0000000000000226
    | 15 => 0x120000000000000032200000000000001e000000000000004e60000000000000267000000000000036800000000000001c8000000000000051000000000000001b8000000000000027b0000000000000152000000000000051a000000000000017c000000000000030c000000000000027100000000000004be00000000000001e6000000000000032800000000000001b800000000000002fb000000000000022e000000000000031800000000000001d6000000000000051b0000000000000290000000000000035e000000000000019600000000000004a300000000000001fe00000000000002a900000000000001de00000000000004fb000000000000023a00000000000002bc000000000000025300000000000004e80000000000000146000000000000030a000000000000013600000000000002bf00000000000001ac000000000000036800000000000001d600000000000004e7000000000000025d00000000000003220000000000000164000000000000049500000000000000d20000000000000200000000000000022e00000000000004e6000000000000019000000000000002ee00000000000002210000000000000490000000000000015a0000000000000288000000000000019000000000000002c900000000000001de00000000000002fa00000000000001ea000000000000049f000000000000022b000000000000032c000000000000010a00000000000004960000000000000172000000000000021f000000000000012a00000000000004db0000000000000186000000000000029e0000000000000287000000000000046f000000000000018200000000000002d8000000000000010e000000000000028d000000000000015c00000000000002f0000000000000012200000000000004f2000000000000020d00000000000002f000000000000001a0000000000000046000000000000001d6000000000000024d00000000000001700000000000000485000000000000017c00000000000002800000000000000217000000000000047b000000000000015000000000000002ba000000000000021c0000000000000226
    | _ => 0
  | 3 => match j%16 with
    | 0 => 0x127000000000000032e00000000000001e50000000000000516000000000000028f000000000000036800000000000001d1000000000000052200000000000001c7000000000000027b000000000000018a000000000000051a000000000000017e0000000000000324000000000000028a00000000000004cc000000000000022e000000000000032800000000000001be00000000000002fb0000000000000251000000000000033400000000000001df000000000000051b000000000000029a000000000000036600000000000001c300000000000004cd000000000000021900000000000002a900000000000001ec000000000000050b000000000000024000000000000002f4000000000000028000000000000004ea00000000000001580000000000000322000000000000014800000000000002bf00000000000001eb000000000000036c00000000000001d90000000000000507000000000000027b000000000000033200000000000001b5000000000000049b00000000000000db000000000000020000000000000002580000000000000506000000000000019000000000000002f60000000000000230000000000000049a000000000000019000000000000002b8000000000000019000000000000002c900000000000001f3000000000000030e00000000000001f100000000000004df000000000000022b0000000000000330000000000000012500000000000004b40000000000000187000000000000021f000000000000012a00000000000004e3000000000000018a00000000000002c600000000000002aa0000000000000481000000000000018200000000000002e4000000000000011a000000000000028d000000000000018d000000000000031400000000000001230000000000000502000000000000022100000000000002fc00000000000001df000000000000049600000000000001d9000000000000024d000000000000018c000000000000049d000000000000018400000000000002c8000000000000021c0000000000000481000000000000017400000000000002de00000000000002340000000000000226
    | 1 => 0x127000000000000032e00000000000001e50000000000000547000000000000028f000000000000036800000000000001d1000000000000056100000000000001c7000000000000027b000000000000018a0000000000000538000000000000017e0000000000000324000000000000028a00000000000004f4000000000000022e000000000000032800000000000001be00000000000003230000000000000251000000000000033400000000000001df0000000000000553000000000000029a000000000000036600000000000001c30000000000000515000000000000021900000000000002a900000000000001ec000000000000052f000000000000024000000000000002f40000000000000280000000000000051a00000000000001580000000000000322000000000000014800000000000002ec00000000000001eb000000000000036c00000000000001d90000000000000546000000000000027b000000000000033200000000000001b500000000000004ec00000000000000db000000000000020000000000000002580000000000000530000000000000019000000000000002f6000000000000023000000000000004d2000000000000019000000000000002b8000000000000019000000000000002e200000000000001f3000000000000030e00000000000001f10000000000000502000000000000022b0000000000000330000000000000012500000000000004e10000000000000187000000000000021f000000000000012a0000000000000513000000000000018a00000000000002c600000000000002aa00000000000004c1000000000000018200000000000002e4000000000000011a00000000000002ab000000000000018d00000000000003140000000000000123000000000000052c000000000000022100000000000002fc00000000000001df00000000000004cc00000000000001d9000000000000024d000000000000018c00000000000004d3000000000000018400000000000002c8000000000000021c00000000000004c9000000000000017400000000000002de00000000000002340000000000000249
    | 2 => 0x12c000000000000032e00000000000001f4000000000000054700000000000002a8000000000000036800000000000001f4000000000000056100000000000001f4000000000000027b0000000000000190000000000000053a0000000000000190000000000000032800000000000002a800000000000004fa0000000000000258000000000000033000000000000001f400000000000003230000000000000258000000000000033800000000000001f4000000000000055b00000000000002bd000000000000037200000000000001f40000000000000525000000000000025800000000000002a900000000000001f400000000000005350000000000000258000000000000030000000000000002a8000000000000052c0000000000000190000000000000033a000000000000019000000000000002ec00000000000001f4000000000000037400000000000001f4000000000000055600000000000002a8000000000000034a00000000000001f4000000000000050c000000000000012c00000000000002000000000000000258000000000000053a0000000000000190000000000000030a000000000000023000000000000004f0000000000000019000000000000002e0000000000000019000000000000002e200000000000001f4000000000000031a00000000000001f4000000000000051a00000000000002300000000000000354000000000000012c00000000000005110000000000000190000000000000021f000000000000012c0000000000000521000000000000019000000000000002e200000000000002b400000000000004eb0000000000000190000000000000031c000000000000012c00000000000002ab00000000000001900000000000000324000000000000012c000000000000054c0000000000000230000000000000032c00000000000001f4000000000000050c00000000000001f4000000000000024d000000000000019000000000000004e5000000000000019000000000000002ec000000000000023000000000000004ff0000000000000190000000000000032600000000000002580000000000000249
    | 3 => 0x12c000000000000032e00000000000001f4000000000000054700000000000002a8000000000000036800000000000001f4000000000000056100000000000001f4000000000000027b0000000000000190000000000000053a0000000000000190000000000000032800000000000002a800000000000004fa0000000000000258000000000000033000000000000001f400000000000003230000000000000258000000000000033800000000000001f4000000000000055b00000000000002bd000000000000037200000000000001f40000000000000525000000000000025800000000000002a900000000000001f400000000000005350000000000000258000000000000030000000000000002a8000000000000052c0000000000000190000000000000033a000000000000019000000000000002ec00000000000001f4000000000000037400000000000001f4000000000000055600000000000002a8000000000000034a00000000000001f4000000000000050c000000000000012c00000000000002510000000000000258000000000000053a0000000000000190000000000000030a000000000000023000000000000004f0000000000000019000000000000002e0000000000000019000000000000002e200000000000001f4000000000000031a00000000000001f4000000000000051a00000000000002300000000000000354000000000000012c00000000000005110000000000000190000000000000021f000000000000012c0000000000000521000000000000019000000000000002e200000000000002b400000000000004eb0000000000000190000000000000031c000000000000012c00000000000002ab00000000000001900000000000000324000000000000012c000000000000054c0000000000000230000000000000032c00000000000001f4000000000000050c00000000000001f4000000000000024d000000000000019000000000000004e5000000000000019000000000000002ec000000000000023000000000000004ff0000000000000190000000000000032600000000000002580000000000000291
    | 4 => 0x15000000000000003760000000000000210000000000000057d00000000000002bc000000000000038c0000000000000200000000000000057300000000000001f8000000000000027b00000000000001ab000000000000057a00000000000001a5000000000000035800000000000002b7000000000000051a0000000000000261000000000000034000000000000001f70000000000000323000000000000026a00000000000003700000000000000202000000000000058500000000000002c7000000000000038e00000000000001fa0000000000000533000000000000025a00000000000002a900000000000001fd0000000000000565000000000000025f000000000000032400000000000002ad000000000000054400000000000001930000000000000346000000000000019100000000000002ec00000000000001f4000000000000039c00000000000001f4000000000000057400000000000002a8000000000000035e00000000000001f40000000000000516000000000000012c000000000000025100000000000002a9000000000000055a00000000000001cf0000000000000322000000000000025d000000000000050000000000000001ab00000000000002e8000000000000019900000000000002e2000000000000023c0000000000000332000000000000022c000000000000052c00000000000002580000000000000360000000000000014400000000000005170000000000000198000000000000021f000000000000016b000000000000053100000000000001c100000000000002ee00000000000002d700000000000004f300000000000001a50000000000000320000000000000013300000000000002ab00000000000001c6000000000000032c00000000000001560000000000000552000000000000024e00000000000003300000000000000206000000000000050e00000000000001fa000000000000024d00000000000001bd00000000000004e500000000000001b300000000000002ec000000000000024900000000000004ff000000000000019f0000000000000326000000000000025d0000000000000291
    | 5 => 0x1500000000000000376000000000000021000000000000005c500000000000002bc000000000000038c000000000000020000000000000005a900000000000001f8000000000000027b00000000000001ab00000000000005b000000000000001a5000000000000035800000000000002b700000000000005440000000000000261000000000000034000000000000001f70000000000000341000000000000026a0000000000000370000000000000020200000000000005c500000000000002c7000000000000038e00000000000001fa0000000000000563000000000000025a00000000000002a900000000000001fd0000000000000592000000000000025f000000000000032400000000000002ad0000000000000567000000000000019300000000000003460000000000000191000000000000030500000000000001f4000000000000039c00000000000001f400000000000005ac00000000000002a8000000000000035e00000000000001f40000000000000540000000000000012c000000000000025100000000000002a900000000000005ab00000000000001cf0000000000000322000000000000025d000000000000053f00000000000001ab00000000000002e80000000000000199000000000000030f000000000000023c0000000000000332000000000000022c000000000000055c000000000000025800000000000003600000000000000144000000000000053b0000000000000198000000000000021f000000000000016b000000000000057900000000000001c100000000000002ee00000000000002d7000000000000052b00000000000001a50000000000000320000000000000013300000000000002d300000000000001c6000000000000032c0000000000000156000000000000057a000000000000024e00000000000003300000000000000206000000000000052c00000000000001fa000000000000024d00000000000001bd000000000000052400000000000001b300000000000002ec00000000000002490000000000000530000000000000019f0000000000000326000000000000025d00000000000002b4
    | 6 => 0x168000000000000039a000000000000023400000000000005cb00000000000002c100000000000003d4000000000000020800000000000005c10000000000000214000000000000027b00000000000001ae00000000000005e600000000000001e4000000000000036400000000000002cb000000000000055400000000000002620000000000000364000000000000022800000000000003410000000000000276000000000000037c000000000000020200000000000005d700000000000002ea00000000000003b600000000000001fe000000000000056b000000000000025a00000000000002a9000000000000021200000000000005b0000000000000027a000000000000032800000000000002ad00000000000005a7000000000000019a000000000000035a00000000000001a6000000000000030500000000000001f400000000000003cc000000000000022a00000000000005b600000000000002b7000000000000036600000000000001f400000000000005600000000000000156000000000000025100000000000002b200000000000005b100000000000002200000000000000332000000000000027b000000000000055f00000000000001ae00000000000002ec00000000000001d8000000000000030f000000000000024e000000000000034a000000000000023e000000000000055e00000000000002850000000000000398000000000000014a000000000000054b00000000000001a6000000000000021f000000000000018600000000000005a300000000000001ee00000000000002f600000000000002e1000000000000052b00000000000001ae000000000000033c000000000000015600000000000002d300000000000001cc000000000000032c000000000000019e0000000000000588000000000000026700000000000003480000000000000208000000000000052c0000000000000232000000000000024d00000000000001cc000000000000053600000000000001bc00000000000002ec0000000000000271000000000000056000000000000001a40000000000000332000000000000026400000000000002b4
    | 7 => 0x16800000000000003d2000000000000023400000000000005e700000000000002c100000000000003da00000000000002080000000000000609000000000000021400000000000002a300000000000001ae00000000000005f400000000000001e4000000000000039100000000000002cb000000000000058a0000000000000262000000000000037c000000000000022800000000000003410000000000000276000000000000039f000000000000020200000000000005fb00000000000002ea00000000000003be00000000000001fe000000000000059b000000000000025a00000000000002c2000000000000021200000000000005c2000000000000027a000000000000036700000000000002ad00000000000005cb000000000000019a000000000000036900000000000001a6000000000000030500000000000001f400000000000003fd000000000000022a00000000000005ce00000000000002b7000000000000036b00000000000001f400000000000005a00000000000000156000000000000027400000000000002b200000000000005bd00000000000002200000000000000383000000000000027b000000000000058f00000000000001ae000000000000030100000000000001d8000000000000030f000000000000024e0000000000000389000000000000023e000000000000057e0000000000000285000000000000039f000000000000014a000000000000057300000000000001a6000000000000024c000000000000018600000000000005b300000000000001ee000000000000032c00000000000002e1000000000000054900000000000001ae0000000000000357000000000000015600000000000002d300000000000001cc0000000000000356000000000000019e000000000000059c00000000000002670000000000000351000000000000020800000000000005640000000000000232000000000000026b00000000000001cc000000000000054000000000000001bc00000000000003340000000000000271000000000000058a00000000000001a40000000000000344000000000000026400000000000002b4
    | 8 => 0x16800000000000003d2000000000000023400000000000005e7000000000000030900000000000003da00000000000002080000000000000609000000000000021400000000000002eb00000000000001ae00000000000005f400000000000001e400000000000003910000000000000303000000000000058a0000000000000262000000000000037c000000000000022800000000000003770000000000000276000000000000039f000000000000020200000000000005fb000000000000031200000000000003be00000000000001fe000000000000059b000000000000025a00000000000002e6000000000000021200000000000005c2000000000000027a000000000000036700000000000002c500000000000005cb000000000000019a000000000000036900000000000001a6000000000000031700000000000001f400000000000003fd000000000000022a00000000000005ce00000000000002bf000000000000036b00000000000001f400000000000005a00000000000000156000000000000027400000000000002b200000000000005bd0000000000000220000000000000038300000000000002cc000000000000058f00000000000001ae000000000000030100000000000001d8000000000000034f000000000000024e0000000000000389000000000000023e000000000000057e00000000000002c4000000000000039f000000000000014a000000000000057300000000000001a6000000000000027c000000000000018600000000000005b300000000000001ee000000000000032c000000000000030e000000000000054900000000000001ae0000000000000357000000000000015600000000000002f300000000000001cc0000000000000356000000000000019e000000000000059c00000000000002820000000000000351000000000000020800000000000005640000000000000232000000000000027b00000000000001cc000000000000054000000000000001bc0000000000000334000000000000027a000000000000058a00000000000001a40000000000000344000000000000026400000000000002b4
    | 9 => 0x16800000000000003d20000000000000234000000000000060b000000000000030900000000000003da0000000000000208000000000000062c000000000000021400000000000002eb00000000000001ae000000000000063c00000000000001e40000000000000391000000000000030300000000000005d20000000000000262000000000000037c000000000000022800000000000003900000000000000276000000000000039f00000000000002020000000000000631000000000000031200000000000003be00000000000001fe00000000000005d3000000000000025a00000000000002e6000000000000021200000000000005fa000000000000027a000000000000036700000000000002c50000000000000601000000000000019a000000000000036900000000000001a6000000000000033f00000000000001f400000000000003fd000000000000022a00000000000005f800000000000002bf000000000000036b00000000000001f400000000000005ca0000000000000156000000000000027400000000000002b200000000000005e50000000000000220000000000000038300000000000002cc00000000000005e000000000000001ae000000000000030100000000000001d8000000000000036d000000000000024e0000000000000389000000000000023e000000000000059c00000000000002c4000000000000039f000000000000014a00000000000005b200000000000001a6000000000000027c000000000000018600000000000005f300000000000001ee000000000000032c000000000000030e000000000000058800000000000001ae00000000000003570000000000000156000000000000032000000000000001cc0000000000000356000000000000019e00000000000005cc00000000000002820000000000000351000000000000020800000000000005950000000000000232000000000000027b00000000000001cc000000000000057000000000000001bc0000000000000334000000000000027a00000000000005b700000000000001a40000000000000344000000000000026400000000000002d7
    | 10 => 0x16800000000000003d60000000000000236000000000000061b000000000000031800000000000003e2000000000000022c000000000000064a000000000000022600000000000002eb00000000000001df000000000000065c00000000000001ed00000000000003d9000000000000030300000000000005d4000000000000026b000000000000038800000000000002310000000000000390000000000000029200000000000003b300000000000002080000000000000661000000000000033500000000000003ce00000000000002460000000000000609000000000000025a00000000000002e600000000000002190000000000000602000000000000027d000000000000037f00000000000002d9000000000000060b00000000000001c7000000000000038d00000000000001bb000000000000033f000000000000022c0000000000000421000000000000022a00000000000005f800000000000002c4000000000000036f000000000000020600000000000005dc0000000000000162000000000000027400000000000002d500000000000005fd000000000000022700000000000003bb00000000000002f400000000000005f200000000000001ff000000000000030100000000000001db000000000000036d000000000000025c0000000000000395000000000000024200000000000005bc00000000000002dd00000000000003ab000000000000018000000000000005dc00000000000001be000000000000027c00000000000001c500000000000005f300000000000001ef00000000000003340000000000000318000000000000058e00000000000001c9000000000000036f0000000000000165000000000000032000000000000001f6000000000000037200000000000001a6000000000000060c00000000000002af00000000000003510000000000000208000000000000059b0000000000000238000000000000027b00000000000001e1000000000000058000000000000001c1000000000000035c000000000000029800000000000005c500000000000001e30000000000000374000000000000027f00000000000002d7
    | 11 => 0x16800000000000003de00000000000002360000000000000627000000000000031800000000000003fd000000000000022c00000000000006660000000000000226000000000000030400000000000001df000000000000068c00000000000001ed00000000000004030000000000000303000000000000061c000000000000026b00000000000003c700000000000002310000000000000390000000000000029200000000000003bc0000000000000208000000000000066f000000000000033500000000000003dd00000000000002460000000000000629000000000000025a000000000000030400000000000002190000000000000638000000000000027d00000000000003b000000000000002d9000000000000063300000000000001c700000000000003d500000000000001bb000000000000033f000000000000022c0000000000000426000000000000022a000000000000060800000000000002c40000000000000381000000000000020600000000000006000000000000000162000000000000029700000000000002d5000000000000061b000000000000022700000000000003f300000000000002f4000000000000062200000000000001ff000000000000035200000000000001db000000000000036d000000000000025c000000000000039b000000000000024200000000000005ce00000000000002dd00000000000003c0000000000000018000000000000005f000000000000001be00000000000002a400000000000001c5000000000000061700000000000001ef0000000000000373000000000000031800000000000005c600000000000001c9000000000000039c0000000000000165000000000000032000000000000001f6000000000000037900000000000001a6000000000000061600000000000002af0000000000000369000000000000020800000000000005b3000000000000023800000000000002a800000000000001e100000000000005aa00000000000001c1000000000000037f0000000000000298000000000000060500000000000001e300000000000003aa000000000000027f00000000000002d7
    | 12 => 0x16e00000000000003e2000000000000024e000000000000063700000000000003180000000000000421000000000000023a00000000000006a6000000000000024a000000000000030400000000000001e6000000000000069200000000000002080000000000000417000000000000030800000000000006460000000000000280000000000000040f000000000000025e0000000000000390000000000000029a00000000000003c400000000000002080000000000000687000000000000033f000000000000040d000000000000026200000000000006290000000000000290000000000000030400000000000002220000000000000642000000000000028000000000000003cc00000000000002e8000000000000066900000000000001ea00000000000003dd00000000000001fa000000000000033f000000000000022c00000000000004320000000000000230000000000000062800000000000002d800000000000003810000000000000230000000000000061000000000000001aa000000000000029700000000000002d6000000000000062900000000000002300000000000000417000000000000030d00000000000006280000000000000230000000000000036a000000000000022c000000000000036d000000000000025e00000000000003ab000000000000024e00000000000005ce00000000000002fb00000000000003cc00000000000001b8000000000000061000000000000001be00000000000002a400000000000001c8000000000000062900000000000001fe0000000000000377000000000000033b00000000000005d8000000000000020800000000000003c4000000000000016e000000000000032000000000000001fa000000000000037900000000000001b8000000000000061e00000000000002d70000000000000381000000000000020800000000000005e3000000000000024a00000000000002a800000000000001e600000000000005ac00000000000001d6000000000000038b00000000000002c5000000000000062300000000000001ea00000000000003e2000000000000029a00000000000002d7
    | 13 => 0x16e00000000000003e2000000000000024e000000000000063700000000000003180000000000000421000000000000023a00000000000006a6000000000000024a000000000000030400000000000001e6000000000000069200000000000002080000000000000417000000000000030800000000000006460000000000000280000000000000040f000000000000025e00000000000003d8000000000000029a00000000000003c400000000000002080000000000000687000000000000033f000000000000040d000000000000026200000000000006290000000000000290000000000000030400000000000002220000000000000642000000000000028000000000000003cc00000000000002e8000000000000066900000000000001ea00000000000003dd00000000000001fa0000000000000375000000000000022c00000000000004320000000000000230000000000000062800000000000002d800000000000003810000000000000230000000000000061000000000000001aa000000000000029700000000000002d6000000000000062900000000000002300000000000000417000000000000030d00000000000006280000000000000230000000000000036a000000000000022c00000000000003be000000000000025e00000000000003ab000000000000024e00000000000005ce00000000000002fb00000000000003cc00000000000001b8000000000000061000000000000001be00000000000002a400000000000001c8000000000000062900000000000001fe0000000000000377000000000000033b00000000000005d8000000000000020800000000000003c4000000000000016e000000000000035f00000000000001fa000000000000037900000000000001b8000000000000061e00000000000002d70000000000000381000000000000020800000000000005e3000000000000024a00000000000002a800000000000001e600000000000005ac00000000000001d6000000000000038b00000000000002c5000000000000062300000000000001ea00000000000003e2000000000000029a0000000000000304
    | 14 => 0x19b00000000000003ea000000000000027f000000000000064900000000000003450000000000000435000000000000023d00000000000006b4000000000000024d0000000000000304000000000000020a000000000000069200000000000002320000000000000423000000000000033000000000000006560000000000000280000000000000041b000000000000026000000000000003d800000000000002b5000000000000040c000000000000022b000000000000068d00000000000003620000000000000419000000000000027d00000000000006330000000000000291000000000000030400000000000002340000000000000682000000000000029c00000000000003cc00000000000003060000000000000671000000000000020200000000000003e500000000000001fa00000000000003750000000000000235000000000000046a0000000000000245000000000000065e00000000000002f100000000000003850000000000000245000000000000061600000000000001b3000000000000029700000000000002d60000000000000659000000000000023e0000000000000447000000000000032100000000000006280000000000000242000000000000036e000000000000023400000000000003be00000000000002af00000000000003d3000000000000025500000000000005f8000000000000030a00000000000003f000000000000001c7000000000000061200000000000001c500000000000002a40000000000000210000000000000064900000000000001fe000000000000039b000000000000034500000000000005f8000000000000021400000000000003c40000000000000174000000000000035f0000000000000239000000000000039100000000000001f7000000000000063c00000000000002dc000000000000039d000000000000021100000000000005f5000000000000024f00000000000002a8000000000000021c00000000000005bc000000000000020e00000000000003a300000000000002c5000000000000063b00000000000001f000000000000003f2000000000000029e0000000000000304
    | 15 => 0x19b0000000000000429000000000000027f00000000000006710000000000000345000000000000046d000000000000023d00000000000006d8000000000000024d0000000000000331000000000000020a00000000000006ae000000000000023200000000000004320000000000000330000000000000066600000000000002800000000000000421000000000000026000000000000003d800000000000002b50000000000000442000000000000022b00000000000006d50000000000000362000000000000044a000000000000027d00000000000006510000000000000291000000000000032c0000000000000234000000000000069a000000000000029c00000000000003e70000000000000306000000000000067f000000000000020200000000000003ea00000000000001fa0000000000000375000000000000023500000000000004970000000000000245000000000000069e00000000000002f100000000000003af0000000000000245000000000000064c00000000000001b300000000000002ba00000000000002d6000000000000066d000000000000023e000000000000045f0000000000000321000000000000063400000000000002420000000000000377000000000000023400000000000003be00000000000002af000000000000042400000000000002550000000000000630000000000000030a000000000000041300000000000001c7000000000000064200000000000001c500000000000002c20000000000000210000000000000066d00000000000001fe00000000000003b000000000000003450000000000000602000000000000021400000000000003cc0000000000000174000000000000035f000000000000023900000000000003d900000000000001f7000000000000066c00000000000002dc00000000000003dc0000000000000211000000000000061f000000000000024f00000000000002c1000000000000021c00000000000005dc000000000000020e00000000000003b500000000000002c5000000000000064d00000000000001f000000000000003f9000000000000029e0000000000000304
    | _ => 0
  | 4 => match j%16 with
    | 0 => 0x1b000000000000004410000000000000288000000000000068300000000000003630000000000000485000000000000023e00000000000006f800000000000002700000000000000331000000000000020a00000000000006d800000000000002560000000000000436000000000000035d000000000000069600000000000002840000000000000425000000000000029800000000000003d800000000000002be0000000000000442000000000000026a00000000000006df000000000000036c0000000000000492000000000000028400000000000006610000000000000298000000000000032c000000000000024600000000000006ac000000000000029c00000000000003f7000000000000031f000000000000068f0000000000000202000000000000040600000000000002160000000000000375000000000000025000000000000004bb000000000000026000000000000006a0000000000000031900000000000003d70000000000000248000000000000064c00000000000001e400000000000002ba00000000000002dc00000000000006a3000000000000027400000000000004670000000000000326000000000000067400000000000002480000000000000383000000000000023400000000000003be00000000000002be000000000000043000000000000002a6000000000000063e000000000000031e000000000000041b00000000000001d0000000000000065a00000000000001da00000000000002c20000000000000228000000000000068b000000000000021000000000000003b000000000000003680000000000000622000000000000021600000000000003f0000000000000019e000000000000035f000000000000023c00000000000004090000000000000224000000000000067200000000000002dc000000000000041400000000000002160000000000000627000000000000028e00000000000002c1000000000000022800000000000005e2000000000000025600000000000003c100000000000002d4000000000000064d00000000000001f8000000000000040d00000000000002ac0000000000000304
    | 1 => 0x1b00000000000000441000000000000028800000000000006cb00000000000003630000000000000485000000000000023e000000000000073000000000000002700000000000000331000000000000020a000000000000070200000000000002560000000000000436000000000000035d00000000000006b4000000000000028400000000000004250000000000000298000000000000040500000000000002be0000000000000442000000000000026a000000000000070c000000000000036c0000000000000492000000000000028400000000000006a90000000000000298000000000000032c000000000000024600000000000006e4000000000000029c00000000000003f7000000000000031f00000000000006b90000000000000202000000000000040600000000000002160000000000000393000000000000025000000000000004bb000000000000026000000000000006df000000000000031900000000000003d70000000000000248000000000000067c00000000000001e400000000000002ba00000000000002dc00000000000006c600000000000002740000000000000467000000000000032600000000000006aa00000000000002480000000000000383000000000000023400000000000003e600000000000002be000000000000043000000000000002a6000000000000068f000000000000031e000000000000041b00000000000001d0000000000000069a00000000000001da00000000000002c2000000000000022800000000000006bc000000000000021000000000000003b000000000000003680000000000000646000000000000021600000000000003f0000000000000019e0000000000000378000000000000023c0000000000000409000000000000022400000000000006a800000000000002dc00000000000004140000000000000216000000000000064f000000000000028e00000000000002c100000000000002280000000000000621000000000000025600000000000003c100000000000002d4000000000000067d00000000000001f8000000000000040d00000000000002ac0000000000000327
    | 2 => 0x1b00000000000000441000000000000028800000000000006cb000000000000037b0000000000000485000000000000023e000000000000073000000000000002700000000000000361000000000000020a00000000000007020000000000000256000000000000043600000000000003a500000000000006b4000000000000028400000000000004250000000000000298000000000000041700000000000002be0000000000000442000000000000026a000000000000070c00000000000003990000000000000492000000000000028400000000000006a900000000000002980000000000000374000000000000024600000000000006e4000000000000029c00000000000003f7000000000000032700000000000006b900000000000002020000000000000406000000000000021600000000000003b3000000000000025000000000000004bb000000000000026000000000000006df000000000000035100000000000003d70000000000000248000000000000067c00000000000001e400000000000002ba00000000000002dc00000000000006c600000000000002740000000000000467000000000000034100000000000006aa000000000000024800000000000003830000000000000234000000000000041c00000000000002be000000000000043000000000000002a6000000000000068f000000000000036f000000000000041b00000000000001d0000000000000069a00000000000001da00000000000002d2000000000000022800000000000006bc000000000000021000000000000003b000000000000003900000000000000646000000000000021600000000000003f0000000000000019e00000000000003b8000000000000023c0000000000000409000000000000022400000000000006a800000000000002e500000000000004140000000000000216000000000000064f000000000000028e00000000000002e500000000000002280000000000000621000000000000025600000000000003c10000000000000313000000000000067d00000000000001f8000000000000040d00000000000002ac0000000000000327
    | 3 => 0x1b00000000000000450000000000000028800000000000006e9000000000000037b00000000000004b2000000000000023e000000000000073c0000000000000270000000000000037f000000000000020a00000000000007320000000000000256000000000000043d00000000000003a500000000000006d0000000000000028400000000000004560000000000000298000000000000041700000000000002be000000000000045a000000000000026a000000000000073c000000000000039900000000000004da000000000000028400000000000006bb000000000000029800000000000003a10000000000000246000000000000072c000000000000029c00000000000003fc000000000000032700000000000006cd00000000000002020000000000000429000000000000021600000000000003b3000000000000025000000000000004cd000000000000026000000000000007030000000000000351000000000000040d0000000000000248000000000000068a00000000000001e400000000000002dd00000000000002dc00000000000006fe0000000000000274000000000000046f000000000000034100000000000006ca000000000000024800000000000003bb0000000000000234000000000000041c00000000000002be000000000000044b00000000000002a600000000000006c5000000000000036f000000000000046c00000000000001d000000000000006a400000000000001da00000000000002eb000000000000022800000000000006e4000000000000021000000000000003b60000000000000390000000000000065e0000000000000216000000000000041a000000000000019e00000000000003b8000000000000023c000000000000041e000000000000022400000000000006d200000000000002e500000000000004530000000000000216000000000000065f000000000000028e000000000000030d00000000000002280000000000000661000000000000025600000000000003ca000000000000031300000000000006a100000000000001f8000000000000044c00000000000002ac0000000000000327
    | 4 => 0x1ef00000000000004740000000000000291000000000000072900000000000003a300000000000004c2000000000000027d00000000000007660000000000000285000000000000037f0000000000000234000000000000074a000000000000025c000000000000046500000000000003be00000000000006da00000000000002a8000000000000046e00000000000002a4000000000000041700000000000002d30000000000000466000000000000026d000000000000074c00000000000003a300000000000004de000000000000028d00000000000006c1000000000000029b00000000000003a10000000000000246000000000000072c000000000000029c0000000000000444000000000000035400000000000006df000000000000024a0000000000000459000000000000022e00000000000003b3000000000000028100000000000004e900000000000002670000000000000733000000000000036f0000000000000419000000000000027500000000000006a800000000000001f300000000000002dd00000000000002f8000000000000070e00000000000002780000000000000487000000000000035000000000000006d0000000000000025a00000000000003c7000000000000023a000000000000041c00000000000002c5000000000000044f00000000000002a700000000000006c5000000000000036f000000000000046c000000000000022100000000000006da00000000000001f500000000000002eb00000000000002600000000000000704000000000000021800000000000003ee00000000000003b3000000000000066c000000000000024c000000000000043e00000000000001b000000000000003b8000000000000025f0000000000000432000000000000022900000000000006f200000000000002f9000000000000045b000000000000023100000000000006710000000000000297000000000000030d00000000000002360000000000000669000000000000025800000000000003d2000000000000031800000000000006a300000000000001f8000000000000044c00000000000002ac0000000000000327
    | 5 => 0x1ef00000000000004740000000000000291000000000000076800000000000003a300000000000004c2000000000000027d000000000000079c0000000000000285000000000000037f0000000000000234000000000000076e000000000000025c000000000000046500000000000003be000000000000071a00000000000002a8000000000000046e00000000000002a4000000000000043f00000000000002d30000000000000466000000000000026d000000000000076f00000000000003a300000000000004de000000000000028d0000000000000700000000000000029b00000000000003a100000000000002460000000000000756000000000000029c000000000000044400000000000003540000000000000727000000000000024a0000000000000459000000000000022e00000000000003e0000000000000028100000000000004e90000000000000267000000000000075d000000000000036f0000000000000419000000000000027500000000000006f000000000000001f300000000000002dd00000000000002f8000000000000073e00000000000002780000000000000487000000000000035000000000000006f8000000000000025a00000000000003c7000000000000023a000000000000043500000000000002c5000000000000044f00000000000002a700000000000006f6000000000000036f000000000000046c0000000000000221000000000000072b00000000000001f500000000000002eb0000000000000260000000000000073a000000000000021800000000000003ee00000000000003b3000000000000069c000000000000024c000000000000043e00000000000001b000000000000003d6000000000000025f00000000000004320000000000000229000000000000072a00000000000002f9000000000000045b0000000000000231000000000000069e0000000000000297000000000000030d00000000000002360000000000000687000000000000025800000000000003d2000000000000031800000000000006db00000000000001f8000000000000044c00000000000002ac000000000000034a
    | 6 => 0x1f6000000000000047c0000000000000294000000000000078800000000000003bc00000000000004ce00000000000002bc00000000000007cc00000000000002a0000000000000037f000000000000023c00000000000007780000000000000262000000000000048900000000000003dc000000000000072c00000000000002a800000000000004a600000000000002c8000000000000043f00000000000002dc00000000000004720000000000000276000000000000076f00000000000003c600000000000004f60000000000000294000000000000074000000000000002c800000000000003a10000000000000246000000000000076400000000000002a80000000000000448000000000000037c0000000000000745000000000000025800000000000004a1000000000000026400000000000003e0000000000000028200000000000004f900000000000002760000000000000765000000000000039c000000000000043d000000000000028a00000000000006f0000000000000023200000000000002dd00000000000002fa0000000000000750000000000000028a000000000000049300000000000003500000000000000722000000000000027600000000000003cf0000000000000282000000000000043500000000000002c8000000000000044f00000000000002bc00000000000007060000000000000374000000000000049c0000000000000244000000000000073b000000000000024600000000000002eb0000000000000264000000000000073c0000000000000230000000000000040200000000000003bd00000000000006d20000000000000276000000000000045600000000000001b000000000000003d600000000000002640000000000000436000000000000024400000000000007420000000000000308000000000000045b000000000000026200000000000006be00000000000002a0000000000000030d000000000000023c000000000000068d000000000000025800000000000003ee000000000000032c00000000000006e10000000000000230000000000000047400000000000002be000000000000034a
    | 7 => 0x1f6000000000000047c0000000000000294000000000000078800000000000003bc00000000000004ce00000000000002bc00000000000007cc00000000000002a000000000000003be000000000000023c00000000000007780000000000000262000000000000048900000000000003dc000000000000072c00000000000002a800000000000004a600000000000002c8000000000000046300000000000002dc00000000000004720000000000000276000000000000076f00000000000003c600000000000004f60000000000000294000000000000074000000000000002c800000000000003aa0000000000000246000000000000076400000000000002a80000000000000448000000000000037c0000000000000745000000000000025800000000000004a100000000000002640000000000000428000000000000028200000000000004f900000000000002760000000000000765000000000000039c000000000000043d000000000000028a00000000000006f00000000000000232000000000000030a00000000000002fa0000000000000750000000000000028a000000000000049300000000000003500000000000000722000000000000027600000000000003cf0000000000000282000000000000044700000000000002c8000000000000044f00000000000002bc00000000000007060000000000000374000000000000049c0000000000000244000000000000073b0000000000000246000000000000033c0000000000000264000000000000073c0000000000000230000000000000040200000000000003bd00000000000006d20000000000000276000000000000045600000000000001b0000000000000040c00000000000002640000000000000436000000000000024400000000000007420000000000000308000000000000045b000000000000026200000000000006be00000000000002a00000000000000328000000000000023c000000000000068d000000000000025800000000000003ee000000000000032c00000000000006e10000000000000230000000000000047400000000000002be000000000000034a
    | 8 => 0x22c0000000000000494000000000000029400000000000007b200000000000003d000000000000004d200000000000002d400000000000007d600000000000002a200000000000003be0000000000000269000000000000078800000000000002a100000000000004ad00000000000003eb000000000000072c00000000000002bd00000000000004ae00000000000002c900000000000004630000000000000300000000000000047a00000000000002ae000000000000078d00000000000003d0000000000000051a00000000000002a6000000000000074600000000000002c800000000000003aa0000000000000261000000000000076400000000000002d9000000000000046000000000000003810000000000000765000000000000026700000000000004a5000000000000026d00000000000004280000000000000294000000000000054100000000000002a00000000000000777000000000000039c0000000000000459000000000000029600000000000006f2000000000000023a000000000000030a0000000000000303000000000000079000000000000002ad000000000000049f000000000000037d000000000000073a000000000000027f00000000000003cf0000000000000289000000000000044700000000000002c8000000000000048700000000000002d8000000000000070c000000000000039c00000000000004b0000000000000024a000000000000074d000000000000024c000000000000033c00000000000002b5000000000000076c0000000000000245000000000000040200000000000003e000000000000006e20000000000000279000000000000046600000000000001b5000000000000040c00000000000002ac000000000000045e0000000000000252000000000000077800000000000003260000000000000467000000000000026200000000000006cc00000000000002a40000000000000328000000000000027b00000000000006ad000000000000025f000000000000041e000000000000034500000000000006e9000000000000024b000000000000048000000000000002c1000000000000034a
    | 9 => 0x22c0000000000000494000000000000029400000000000007e200000000000003d000000000000004d200000000000002d4000000000000080600000000000002a200000000000003be000000000000026900000000000007c700000000000002a100000000000004ad00000000000003eb000000000000076b00000000000002bd00000000000004ae00000000000002c900000000000004810000000000000300000000000000047a00000000000002ae00000000000007b500000000000003d0000000000000051a00000000000002a6000000000000077000000000000002c800000000000003aa0000000000000261000000000000079a00000000000002d900000000000004600000000000000381000000000000079d000000000000026700000000000004a5000000000000026d00000000000004410000000000000294000000000000054100000000000002a000000000000007bf000000000000039c000000000000045900000000000002960000000000000716000000000000023a000000000000030a000000000000030300000000000007bd00000000000002ad000000000000049f000000000000037d000000000000076b000000000000027f00000000000003cf0000000000000289000000000000047400000000000002c8000000000000048700000000000002d8000000000000074c000000000000039c00000000000004b0000000000000024a000000000000076b000000000000024c000000000000033c00000000000002b500000000000007bd0000000000000245000000000000040200000000000003e0000000000000070c0000000000000279000000000000046600000000000001b5000000000000043400000000000002ac000000000000045e000000000000025200000000000007b0000000000000032600000000000004670000000000000262000000000000070200000000000002a40000000000000328000000000000027b00000000000006f5000000000000025f000000000000041e0000000000000345000000000000070c000000000000024b000000000000048000000000000002c1000000000000036d
    | 10 => 0x23e00000000000004a000000000000002dc00000000000007ec00000000000003d5000000000000050a00000000000002d8000000000000080600000000000002cc00000000000003be000000000000028400000000000007e500000000000002aa00000000000004bd00000000000003ff000000000000076b00000000000002c400000000000004ba00000000000003080000000000000481000000000000030600000000000004aa00000000000002d200000000000007b700000000000003f3000000000000053200000000000002a6000000000000078800000000000002d600000000000003aa000000000000027000000000000007a000000000000003180000000000000468000000000000038100000000000007cd000000000000026a00000000000004c90000000000000290000000000000044100000000000002ac000000000000055900000000000002a000000000000007cd00000000000003ab00000000000004a1000000000000029c000000000000071e0000000000000272000000000000030a000000000000030600000000000007e700000000000002c8000000000000049f000000000000039b000000000000077b000000000000028800000000000003e30000000000000290000000000000047400000000000002d40000000000000487000000000000030e000000000000075200000000000003c900000000000004d8000000000000024c000000000000078b0000000000000268000000000000033c00000000000002ca00000000000007cf0000000000000296000000000000040e00000000000003ea000000000000074c000000000000027e000000000000046a00000000000001e6000000000000043400000000000002ac0000000000000482000000000000026400000000000007c2000000000000033f000000000000046f000000000000026a000000000000071200000000000002a400000000000003280000000000000284000000000000072b000000000000028c0000000000000422000000000000036d000000000000072c000000000000024c000000000000049c00000000000002d6000000000000036d
    | 11 => 0x23e00000000000004d100000000000002dc000000000000080000000000000003d5000000000000051200000000000002d8000000000000082e00000000000002cc00000000000003e6000000000000028400000000000007f100000000000002aa000000000000050500000000000003ff000000000000078f00000000000002c400000000000004d500000000000003080000000000000481000000000000030600000000000004e900000000000002d200000000000007d300000000000003f3000000000000053700000000000002a600000000000007c000000000000002d600000000000003c3000000000000027000000000000007b000000000000003180000000000000495000000000000038100000000000007fd000000000000026a00000000000004db0000000000000290000000000000044100000000000002ac000000000000058300000000000002a000000000000007f100000000000003ab00000000000004a8000000000000029c00000000000007660000000000000272000000000000032d000000000000030600000000000007f100000000000002c800000000000004de000000000000039b0000000000000799000000000000028800000000000003fb0000000000000290000000000000047400000000000002d400000000000004bf000000000000030e000000000000076a00000000000003c900000000000004e1000000000000024c00000000000007bb0000000000000268000000000000036900000000000002ca00000000000007dd0000000000000296000000000000045f00000000000003ea0000000000000776000000000000027e000000000000047900000000000001e6000000000000043400000000000002ac00000000000004a5000000000000026400000000000007e2000000000000033f0000000000000475000000000000026a000000000000075200000000000002a400000000000003460000000000000284000000000000073d000000000000028c0000000000000458000000000000036d0000000000000762000000000000024c00000000000004b100000000000002d6000000000000036d
    | 12 => 0x23e00000000000004d100000000000002dc000000000000080000000000000003d5000000000000051200000000000002d8000000000000082e00000000000002cc00000000000003e6000000000000028400000000000007f100000000000002aa000000000000050500000000000003ff000000000000078f00000000000002c400000000000004d500000000000003080000000000000481000000000000030600000000000004e900000000000002d200000000000007d3000000000000043b000000000000053700000000000002a600000000000007c000000000000002d600000000000003c3000000000000027000000000000007b000000000000003180000000000000495000000000000038100000000000007fd000000000000026a00000000000004db0000000000000290000000000000044100000000000002ac000000000000058300000000000002a000000000000007f100000000000003ab00000000000004a8000000000000029c000000000000076600000000000002720000000000000375000000000000030600000000000007f100000000000002c800000000000004de000000000000039b0000000000000799000000000000028800000000000003fb0000000000000290000000000000047400000000000002d400000000000004bf000000000000030e000000000000076a00000000000003c900000000000004e1000000000000024c00000000000007bb0000000000000268000000000000036900000000000002ca00000000000007dd0000000000000296000000000000045f000000000000043b0000000000000776000000000000027e000000000000047900000000000001e6000000000000043400000000000002ac00000000000004a5000000000000026400000000000007e2000000000000033f0000000000000475000000000000026a000000000000075200000000000002a400000000000003460000000000000284000000000000073d000000000000028c0000000000000458000000000000036d0000000000000762000000000000024c00000000000004b100000000000002d600000000000003ad
    | 13 => 0x23e00000000000004d100000000000002dc000000000000083600000000000003d5000000000000051200000000000002d8000000000000085800000000000002cc00000000000003e60000000000000284000000000000083100000000000002aa000000000000050500000000000003ff00000000000007bc00000000000002c400000000000004d50000000000000308000000000000049a000000000000030600000000000004e900000000000002d200000000000007fd000000000000043b000000000000053700000000000002a600000000000007ff00000000000002d600000000000003c3000000000000027000000000000007e00000000000000318000000000000049500000000000003810000000000000845000000000000026a00000000000004db0000000000000290000000000000046900000000000002ac000000000000058300000000000002a0000000000000080f00000000000003ab00000000000004a8000000000000029c0000000000000797000000000000027200000000000003750000000000000306000000000000083900000000000002c800000000000004de000000000000039b00000000000007cf000000000000028800000000000003fb0000000000000290000000000000049200000000000002d400000000000004bf000000000000030e000000000000079a00000000000003c900000000000004e1000000000000024c00000000000007de0000000000000268000000000000036900000000000002ca00000000000008150000000000000296000000000000045f000000000000043b00000000000007c7000000000000027e000000000000047900000000000001e6000000000000046100000000000002ac00000000000004a500000000000002640000000000000806000000000000033f0000000000000475000000000000026a000000000000078a00000000000002a4000000000000034600000000000002840000000000000765000000000000028c0000000000000458000000000000036d00000000000007a1000000000000024c00000000000004b100000000000002d600000000000003d0
    | 14 => 0x27600000000000004ed00000000000002e2000000000000085600000000000003e4000000000000051600000000000002d8000000000000088e00000000000002e400000000000003e600000000000002a7000000000000084100000000000002ad000000000000050d00000000000003ff00000000000007ce000000000000030300000000000004f90000000000000317000000000000049a000000000000031400000000000004ed00000000000002d2000000000000083d000000000000045e000000000000054300000000000002ca000000000000081100000000000002dc00000000000003c300000000000002af0000000000000800000000000000031f00000000000004bd0000000000000395000000000000084b000000000000027300000000000004db00000000000002ab000000000000046900000000000002d6000000000000059700000000000002a4000000000000081f00000000000003b000000000000004a800000000000002e400000000000007c100000000000002840000000000000375000000000000031b000000000000084100000000000002c9000000000000052600000000000003c300000000000007dd00000000000002b500000000000004130000000000000299000000000000049200000000000002d400000000000004e3000000000000031600000000000007ca00000000000003e200000000000004e9000000000000025e00000000000007e40000000000000268000000000000036900000000000002fb000000000000082d000000000000029b0000000000000477000000000000044500000000000007c900000000000002cf00000000000004a900000000000001fb000000000000046100000000000002c800000000000004b100000000000002660000000000000806000000000000036c000000000000048500000000000002a000000000000007a800000000000002b00000000000000346000000000000028b000000000000076500000000000002950000000000000490000000000000038b00000000000007ab000000000000026700000000000004bd00000000000002d900000000000003d0
    | 15 => 0x27600000000000004f600000000000002e2000000000000086600000000000003e4000000000000052b00000000000002d800000000000008a600000000000002e400000000000003ff00000000000002a7000000000000087700000000000002ad000000000000054500000000000003ff00000000000008060000000000000303000000000000052f0000000000000317000000000000049a000000000000031400000000000004f200000000000002d2000000000000084f000000000000045e000000000000055b00000000000002ca000000000000082d00000000000002dc00000000000003e100000000000002af000000000000081e000000000000031f00000000000004fc0000000000000395000000000000088b0000000000000273000000000000051a00000000000002ab000000000000046900000000000002d6000000000000059d00000000000002a4000000000000082900000000000003b000000000000004c300000000000002e400000000000007e100000000000002840000000000000398000000000000031b000000000000086500000000000002c9000000000000054900000000000003c3000000000000082500000000000002b5000000000000045b0000000000000299000000000000049200000000000002d400000000000004ea000000000000031600000000000007d600000000000003e200000000000004f8000000000000025e00000000000008080000000000000268000000000000039100000000000002fb0000000000000857000000000000029b00000000000004a1000000000000044500000000000007f100000000000002cf00000000000004fa00000000000001fb000000000000046100000000000002c800000000000004b900000000000002660000000000000814000000000000036c000000000000049700000000000002a000000000000007bc00000000000002b00000000000000373000000000000028b0000000000000795000000000000029500000000000004c1000000000000038b00000000000007db000000000000026700000000000004ea00000000000002d900000000000003d0
    | _ => 0
  | 5 => match j%16 with
    | 0 => 0x27e000000000000050200000000000002ee000000000000086e00000000000003e4000000000000055b000000000000030200000000000008c600000000000002f600000000000003ff00000000000002b0000000000000088500000000000002bc00000000000005510000000000000404000000000000083c000000000000033400000000000005570000000000000332000000000000049a0000000000000314000000000000050200000000000002e4000000000000085f0000000000000468000000000000055b0000000000000302000000000000085d000000000000030000000000000003e100000000000002b000000000000008300000000000000334000000000000051000000000000003a4000000000000089100000000000002b2000000000000055200000000000002d8000000000000046900000000000002d8000000000000059d00000000000002bc000000000000084100000000000003c400000000000004cf00000000000002e4000000000000082100000000000002ba0000000000000398000000000000031e000000000000086700000000000002e4000000000000056500000000000003dc000000000000083700000000000002bc00000000000004a300000000000002d8000000000000049200000000000002d800000000000004ee000000000000031600000000000007f600000000000004000000000000000510000000000000026c000000000000080800000000000002b000000000000003910000000000000300000000000000085d000000000000029e00000000000004c50000000000000468000000000000080f00000000000002e40000000000000502000000000000024c000000000000046100000000000002ce00000000000004c1000000000000026c0000000000000814000000000000039400000000000004bb00000000000002bc00000000000007cc00000000000002b000000000000003730000000000000292000000000000079f000000000000029e00000000000004c500000000000003b80000000000000805000000000000028a000000000000050200000000000002e200000000000003d0
    | 1 => 0x27e000000000000050200000000000002ee000000000000086e00000000000003e4000000000000055b000000000000030200000000000008c600000000000002f600000000000003ff00000000000002b0000000000000088500000000000002bc00000000000005510000000000000404000000000000083c00000000000003340000000000000557000000000000033200000000000004d00000000000000314000000000000050200000000000002e4000000000000085f0000000000000468000000000000055b0000000000000302000000000000085d000000000000030000000000000003e100000000000002b000000000000008300000000000000334000000000000051000000000000003a4000000000000089100000000000002b2000000000000055200000000000002d800000000000004a800000000000002d8000000000000059d00000000000002bc000000000000084100000000000003c400000000000004cf00000000000002e4000000000000082100000000000002ba0000000000000398000000000000031e000000000000086700000000000002e4000000000000056500000000000003dc000000000000083700000000000002bc00000000000004a300000000000002d800000000000004da00000000000002d800000000000004ee000000000000031600000000000007f600000000000004000000000000000510000000000000026c000000000000080800000000000002b000000000000003910000000000000300000000000000085d000000000000029e00000000000004c50000000000000468000000000000080f00000000000002e40000000000000502000000000000024c00000000000004b200000000000002ce00000000000004c1000000000000026c0000000000000814000000000000039400000000000004bb00000000000002bc00000000000007cc00000000000002b000000000000003730000000000000292000000000000079f000000000000029e00000000000004c500000000000003b80000000000000805000000000000028a000000000000050200000000000002e200000000000003fd
    | 2 => 0x2bd000000000000052a0000000000000303000000000000087400000000000004110000000000000577000000000000031100000000000008cc00000000000002f700000000000003ff00000000000002e600000000000008a500000000000002ca0000000000000551000000000000042c00000000000008540000000000000340000000000000055b000000000000033200000000000004d00000000000000341000000000000051a00000000000002eb0000000000000895000000000000048b000000000000056f000000000000030b000000000000085f000000000000030900000000000003e100000000000002d400000000000008400000000000000334000000000000054000000000000003c200000000000008a100000000000002b8000000000000055200000000000002e000000000000004a800000000000002f300000000000005a500000000000002fb000000000000086b00000000000003dd00000000000004db00000000000002e7000000000000083300000000000002c1000000000000039800000000000003300000000000000867000000000000031c000000000000058900000000000003f0000000000000083f00000000000002bc00000000000004b300000000000002de00000000000004da00000000000002e1000000000000053600000000000003470000000000000814000000000000040f00000000000005140000000000000287000000000000081600000000000002b500000000000003910000000000000300000000000000089d00000000000002c800000000000004dd0000000000000472000000000000080f00000000000002fc000000000000050e000000000000025000000000000004b2000000000000031f00000000000004f9000000000000028f0000000000000826000000000000039900000000000004df00000000000002d100000000000007d600000000000002b3000000000000037300000000000002da00000000000007cf00000000000002ba00000000000004d100000000000003b80000000000000825000000000000029c000000000000050a00000000000002e400000000000003fd
    | 3 => 0x2bd0000000000000572000000000000030300000000000008ac000000000000041100000000000005a1000000000000031100000000000008ea00000000000002f7000000000000042c00000000000002e600000000000008c500000000000002ca0000000000000566000000000000042c000000000000086000000000000003400000000000000560000000000000033200000000000004d00000000000000341000000000000055900000000000002eb00000000000008c5000000000000048b0000000000000592000000000000030b00000000000008950000000000000309000000000000040900000000000002d4000000000000085c0000000000000334000000000000055200000000000003c200000000000008ab00000000000002b8000000000000055b00000000000002e000000000000004a800000000000002f300000000000005db00000000000002fb000000000000089300000000000003dd000000000000051a00000000000002e7000000000000086300000000000002c100000000000003bb0000000000000330000000000000087f000000000000031c000000000000059800000000000003f0000000000000085100000000000002bc00000000000004bb00000000000002de00000000000004da00000000000002e100000000000005630000000000000347000000000000085c000000000000040f000000000000054c0000000000000287000000000000084000000000000002b500000000000003af000000000000030000000000000008b100000000000002c800000000000004f80000000000000472000000000000081f00000000000002fc0000000000000515000000000000025000000000000004b2000000000000031f000000000000054a000000000000028f00000000000008660000000000000399000000000000051000000000000002d100000000000007fa00000000000002b3000000000000038c00000000000002da00000000000007f300000000000002ba00000000000004e900000000000003b80000000000000833000000000000029c000000000000051000000000000002e400000000000003fd
    | 4 => 0x2cc0000000000000572000000000000033000000000000008ae000000000000042f00000000000005a9000000000000031800000000000008f20000000000000328000000000000042c00000000000002fe00000000000008d70000000000000312000000000000056e0000000000000459000000000000088000000000000003400000000000000574000000000000033200000000000004d00000000000000344000000000000057d00000000000002f400000000000008d3000000000000049500000000000005ca000000000000030e00000000000008b5000000000000031e000000000000040900000000000002e000000000000008920000000000000358000000000000055200000000000003db00000000000008ab00000000000002be000000000000055f000000000000030a00000000000004a8000000000000030800000000000005e7000000000000033a00000000000008990000000000000405000000000000053200000000000002f00000000000000873000000000000030000000000000003bb0000000000000330000000000000089d000000000000031c00000000000005a400000000000003f5000000000000088100000000000002be00000000000004d700000000000002ec00000000000004da00000000000002ea00000000000005930000000000000362000000000000086e00000000000004230000000000000594000000000000028c000000000000084000000000000002d800000000000003af000000000000031200000000000008b700000000000002fe00000000000004fc0000000000000495000000000000082f00000000000003040000000000000521000000000000028800000000000004b2000000000000033a000000000000056200000000000002e000000000000008700000000000000399000000000000053800000000000002d2000000000000081200000000000002ba000000000000038c00000000000002e0000000000000081d00000000000002cc00000000000004f900000000000003c7000000000000087300000000000002a00000000000000534000000000000030000000000000003fd
    | 5 => 0x2cc0000000000000572000000000000033000000000000008e4000000000000042f00000000000005a9000000000000031800000000000009320000000000000328000000000000042c00000000000002fe00000000000008fa0000000000000312000000000000056e000000000000045900000000000008aa00000000000003400000000000000574000000000000033200000000000004fd0000000000000344000000000000057d00000000000002f4000000000000091b000000000000049500000000000005ca000000000000030e00000000000008dd000000000000031e000000000000040900000000000002e000000000000008c30000000000000358000000000000055200000000000003db00000000000008e100000000000002be000000000000055f000000000000030a00000000000004c6000000000000030800000000000005e7000000000000033a00000000000008c60000000000000405000000000000053200000000000002f000000000000008ab000000000000030000000000000003bb000000000000033000000000000008dc000000000000031c00000000000005a400000000000003f500000000000008a500000000000002be00000000000004d700000000000002ec000000000000050200000000000002ea0000000000000593000000000000036200000000000008ad00000000000004230000000000000594000000000000028c000000000000088800000000000002d800000000000003af000000000000031200000000000008e100000000000002fe00000000000004fc0000000000000495000000000000085f00000000000003040000000000000521000000000000028800000000000004cb000000000000033a000000000000056200000000000002e000000000000008c10000000000000399000000000000053800000000000002d2000000000000084200000000000002ba000000000000038c00000000000002e0000000000000085500000000000002cc00000000000004f900000000000003c7000000000000089100000000000002a0000000000000053400000000000003000000000000000420
    | 6 => 0x2cc0000000000000572000000000000033000000000000008e4000000000000046700000000000005a9000000000000031800000000000009320000000000000328000000000000045000000000000002fe00000000000008fa0000000000000312000000000000056e000000000000046100000000000008aa000000000000034000000000000005740000000000000332000000000000053d0000000000000344000000000000057d00000000000002f4000000000000091b00000000000004c200000000000005ca000000000000030e00000000000008dd000000000000031e000000000000041900000000000002e000000000000008c300000000000003580000000000000552000000000000042300000000000008e100000000000002be000000000000055f000000000000030a00000000000004fc000000000000030800000000000005e7000000000000033a00000000000008c6000000000000041d000000000000053200000000000002f000000000000008ab000000000000030000000000000003bb000000000000033000000000000008dc000000000000031c00000000000005a4000000000000043400000000000008a500000000000002be00000000000004d700000000000002ec000000000000052200000000000002ea0000000000000593000000000000036200000000000008ad000000000000042c0000000000000594000000000000028c000000000000088800000000000002d800000000000003f7000000000000031200000000000008e100000000000002fe00000000000004fc00000000000004bd000000000000085f00000000000003040000000000000521000000000000028800000000000004dd000000000000033a000000000000056200000000000002e000000000000008c100000000000003ea000000000000053800000000000002d2000000000000084200000000000002ba00000000000003bc00000000000002e0000000000000085500000000000002cc00000000000004f900000000000003e2000000000000089100000000000002a0000000000000053400000000000003000000000000000420
    | 7 => 0x2cc000000000000058d00000000000003300000000000000914000000000000046700000000000005e8000000000000031800000000000009400000000000000328000000000000046e00000000000002fe000000000000092200000000000003120000000000000573000000000000046100000000000008ce000000000000034000000000000005ac0000000000000332000000000000053d0000000000000344000000000000059200000000000002f4000000000000093f00000000000004c200000000000005f7000000000000030e00000000000008e7000000000000031e000000000000044600000000000002e000000000000009030000000000000358000000000000055a000000000000042300000000000008fd00000000000002be0000000000000589000000000000030a00000000000004fc000000000000030800000000000005f6000000000000033a00000000000008fc000000000000041d000000000000057a00000000000002f000000000000008bb000000000000030000000000000003de0000000000000330000000000000090c000000000000031c00000000000005aa000000000000043400000000000008b900000000000002be000000000000051600000000000002ec000000000000052200000000000002ea00000000000005ab000000000000036200000000000008d7000000000000042c00000000000005ca000000000000028c000000000000089400000000000002d800000000000004100000000000000312000000000000092900000000000002fe000000000000050500000000000004bd000000000000087f00000000000003040000000000000552000000000000028800000000000004dd000000000000033a000000000000057400000000000002e000000000000008df00000000000003ea000000000000058900000000000002d2000000000000085400000000000002ba00000000000003e400000000000002e0000000000000088d00000000000002cc000000000000050000000000000003e200000000000008a900000000000002a0000000000000055700000000000003000000000000000420
    | 8 => 0x2fd00000000000005a100000000000003330000000000000914000000000000048f00000000000005f4000000000000033300000000000009460000000000000343000000000000046e000000000000031a000000000000092a000000000000031200000000000005ab000000000000047a00000000000008d4000000000000034000000000000005dc0000000000000344000000000000053d000000000000034b00000000000005b600000000000002fb000000000000095f00000000000004cc00000000000005f7000000000000034d0000000000000905000000000000032700000000000004460000000000000318000000000000091b000000000000035c00000000000005620000000000000450000000000000090b00000000000002e20000000000000595000000000000030a00000000000004fc000000000000032b0000000000000602000000000000033b000000000000093c000000000000043b000000000000058200000000000002f900000000000008f1000000000000031500000000000003de000000000000033e000000000000090c000000000000032400000000000005d2000000000000044300000000000008bb0000000000000306000000000000053a00000000000002f80000000000000522000000000000032900000000000005c7000000000000036700000000000008e7000000000000042c00000000000005da00000000000002b900000000000008a600000000000002db0000000000000410000000000000033c00000000000009390000000000000300000000000000054d00000000000004e000000000000008890000000000000316000000000000055200000000000002a000000000000004dd000000000000034f000000000000057800000000000002e9000000000000090f00000000000003fe000000000000058d0000000000000323000000000000087e00000000000002c900000000000003e400000000000002e000000000000008ad00000000000002d2000000000000051800000000000003e700000000000008bb00000000000002d6000000000000056f00000000000003060000000000000420
    | 9 => 0x2fd00000000000005a10000000000000333000000000000093e000000000000048f00000000000005f4000000000000033300000000000009730000000000000343000000000000046e000000000000031a0000000000000954000000000000031200000000000005ab000000000000047a0000000000000904000000000000034000000000000005dc00000000000003440000000000000565000000000000034b00000000000005b600000000000002fb000000000000099000000000000004cc00000000000005f7000000000000034d000000000000093b000000000000032700000000000004460000000000000318000000000000094b000000000000035c00000000000005620000000000000450000000000000094300000000000002e20000000000000595000000000000030a0000000000000529000000000000032b0000000000000602000000000000033b0000000000000974000000000000043b000000000000058200000000000002f90000000000000930000000000000031500000000000003de000000000000033e0000000000000942000000000000032400000000000005d2000000000000044300000000000008fb0000000000000306000000000000053a00000000000002f8000000000000053b000000000000032900000000000005c700000000000003670000000000000926000000000000042c00000000000005da00000000000002b900000000000008ee00000000000002db0000000000000410000000000000033c00000000000009570000000000000300000000000000054d00000000000004e000000000000008d10000000000000316000000000000055200000000000002a000000000000004fb000000000000034f000000000000057800000000000002e9000000000000093200000000000003fe000000000000058d000000000000032300000000000008cf00000000000002c900000000000003e400000000000002e000000000000008d100000000000002d2000000000000051800000000000003e700000000000008e300000000000002d6000000000000056f00000000000003060000000000000443
    | 10 => 0x30600000000000005b10000000000000348000000000000095600000000000004a8000000000000060c00000000000003480000000000000983000000000000034c000000000000046e000000000000031a0000000000000966000000000000032a00000000000005c700000000000004980000000000000922000000000000035c00000000000005f400000000000003560000000000000565000000000000034c00000000000005b6000000000000031600000000000009b000000000000004ef000000000000061b0000000000000370000000000000095b00000000000003420000000000000446000000000000031a000000000000094d000000000000035c00000000000005860000000000000478000000000000096d000000000000030c00000000000005bd000000000000032e0000000000000529000000000000032e0000000000000606000000000000033e0000000000000974000000000000046800000000000005b2000000000000032a0000000000000960000000000000034200000000000003de00000000000003420000000000000948000000000000032a00000000000005d600000000000004430000000000000931000000000000033e0000000000000572000000000000032e000000000000053b000000000000032e00000000000005cf0000000000000370000000000000092e000000000000043100000000000005da00000000000002f8000000000000092e000000000000031a000000000000041000000000000003420000000000000961000000000000030c000000000000055900000000000004ea00000000000008d70000000000000316000000000000059a00000000000002e800000000000004fb0000000000000356000000000000058400000000000002f80000000000000942000000000000040d0000000000000599000000000000032a00000000000008cf000000000000031a00000000000003e400000000000002e800000000000008df00000000000002e4000000000000052c00000000000003fb00000000000008f500000000000002e4000000000000057700000000000003060000000000000443
    | 11 => 0x30600000000000005b10000000000000348000000000000095600000000000004a8000000000000060c00000000000003480000000000000983000000000000034c0000000000000477000000000000031a0000000000000966000000000000032a00000000000005c700000000000004980000000000000922000000000000035c00000000000005f400000000000003560000000000000577000000000000034c00000000000005b6000000000000031600000000000009b000000000000004ef000000000000061b0000000000000370000000000000095b00000000000003420000000000000461000000000000031a000000000000094d000000000000035c00000000000005860000000000000478000000000000096d000000000000030c00000000000005bd000000000000032e000000000000054d000000000000032e0000000000000606000000000000033e0000000000000974000000000000046800000000000005b2000000000000032a00000000000009600000000000000342000000000000040b00000000000003420000000000000948000000000000032a00000000000005d600000000000004430000000000000931000000000000033e0000000000000572000000000000032e0000000000000571000000000000032e00000000000005cf0000000000000370000000000000092e000000000000043100000000000005da00000000000002f8000000000000092e000000000000031a000000000000044f00000000000003420000000000000961000000000000030c000000000000055900000000000004ea00000000000008d70000000000000316000000000000059a00000000000002e800000000000005430000000000000356000000000000058400000000000002f80000000000000942000000000000040d0000000000000599000000000000032a00000000000008cf000000000000031a000000000000043500000000000002e800000000000008df00000000000002e4000000000000052c00000000000003fb00000000000008f500000000000002e4000000000000057700000000000003060000000000000443
    | 12 => 0x34e00000000000005e90000000000000372000000000000097400000000000004bc0000000000000618000000000000034e0000000000000985000000000000034c000000000000047700000000000003590000000000000996000000000000034d00000000000005df00000000000004a7000000000000092a000000000000035f00000000000005f4000000000000035f0000000000000577000000000000038200000000000005de000000000000033200000000000009c200000000000004f9000000000000061f0000000000000370000000000000096d000000000000034a00000000000004610000000000000347000000000000096d00000000000003710000000000000592000000000000047d000000000000096d000000000000032700000000000005cd0000000000000335000000000000054d0000000000000352000000000000061e000000000000034c000000000000097a000000000000046800000000000005d60000000000000342000000000000096e0000000000000348000000000000040b000000000000035d0000000000000958000000000000033100000000000005d6000000000000047000000000000009510000000000000353000000000000057e00000000000003330000000000000571000000000000034000000000000005d700000000000003700000000000000964000000000000045900000000000005f6000000000000030a0000000000000938000000000000031e000000000000044f000000000000034b0000000000000961000000000000034b0000000000000589000000000000050d00000000000008ef000000000000032500000000000005a200000000000002eb0000000000000543000000000000035600000000000005cc0000000000000330000000000000096c000000000000042b00000000000005ad000000000000033600000000000008d5000000000000031c00000000000004350000000000000339000000000000091f000000000000031500000000000005500000000000000414000000000000090500000000000002ed000000000000057b00000000000003070000000000000443
    | 13 => 0x34e00000000000005e9000000000000037200000000000009b400000000000004bc0000000000000618000000000000034e00000000000009af000000000000034c0000000000000477000000000000035900000000000009de000000000000034d00000000000005df00000000000004a7000000000000095b000000000000035f00000000000005f4000000000000035f0000000000000595000000000000038200000000000005de000000000000033200000000000009fa00000000000004f9000000000000061f00000000000003700000000000000991000000000000034a0000000000000461000000000000034700000000000009ac00000000000003710000000000000592000000000000047d0000000000000997000000000000032700000000000005cd000000000000033500000000000005660000000000000352000000000000061e000000000000034c00000000000009aa000000000000046800000000000005d60000000000000342000000000000098c0000000000000348000000000000040b000000000000035d000000000000098e000000000000033100000000000005d6000000000000047000000000000009740000000000000353000000000000057e0000000000000333000000000000059e000000000000034000000000000005d70000000000000370000000000000098c000000000000045900000000000005f6000000000000030a000000000000096e000000000000031e000000000000044f000000000000034b000000000000098e000000000000034b0000000000000589000000000000050d000000000000092e000000000000032500000000000005a200000000000002eb000000000000056b000000000000035600000000000005cc000000000000033000000000000009b4000000000000042b00000000000005ad00000000000003360000000000000905000000000000031c000000000000043500000000000003390000000000000970000000000000031500000000000005500000000000000414000000000000093d00000000000002ed000000000000057b00000000000003070000000000000466
    | 14 => 0x35a0000000000000619000000000000038400000000000009c200000000000004c10000000000000640000000000000034e00000000000009bf00000000000003840000000000000477000000000000036e00000000000009e4000000000000037a00000000000005df00000000000004bb000000000000099b0000000000000362000000000000061000000000000003660000000000000595000000000000038200000000000005f6000000000000037a0000000000000a00000000000000051c00000000000006270000000000000376000000000000099100000000000003660000000000000461000000000000035000000000000009d6000000000000037a000000000000059e000000000000047d00000000000009b7000000000000033000000000000005d9000000000000036600000000000005660000000000000364000000000000061e000000000000037000000000000009bc0000000000000477000000000000060e000000000000034400000000000009a40000000000000348000000000000040b000000000000037800000000000009a0000000000000037000000000000005da000000000000048e0000000000000974000000000000035800000000000005a20000000000000348000000000000059e000000000000034600000000000005fb000000000000037000000000000009960000000000000486000000000000060e000000000000031200000000000009760000000000000348000000000000044f000000000000035a00000000000009c4000000000000036600000000000005990000000000000517000000000000095e000000000000032600000000000005b6000000000000032a000000000000056b000000000000036e00000000000005d8000000000000036600000000000009b6000000000000044400000000000005f5000000000000033a0000000000000925000000000000032a0000000000000435000000000000033c000000000000098e00000000000003660000000000000558000000000000043c000000000000094d00000000000002f4000000000000057f000000000000032a0000000000000466
    | 15 => 0x35a0000000000000643000000000000038400000000000009e200000000000004c10000000000000645000000000000034e00000000000009ef0000000000000384000000000000049f000000000000036e00000000000009ee000000000000037a000000000000061500000000000004bb00000000000009cb0000000000000362000000000000061f000000000000036600000000000005950000000000000382000000000000062e000000000000037a0000000000000a14000000000000051c000000000000062e000000000000037600000000000009d10000000000000366000000000000047a000000000000035000000000000009e4000000000000037a00000000000005e6000000000000047d00000000000009d5000000000000033000000000000005ee0000000000000366000000000000056600000000000003640000000000000641000000000000037000000000000009d800000000000004770000000000000617000000000000034400000000000009cc0000000000000348000000000000042e000000000000037800000000000009b200000000000003700000000000000607000000000000048e000000000000099e000000000000035800000000000005bd0000000000000348000000000000059e0000000000000346000000000000062c000000000000037000000000000009ba00000000000004860000000000000614000000000000031200000000000009ae0000000000000348000000000000047c000000000000035a00000000000009d0000000000000036600000000000005d800000000000005170000000000000994000000000000032600000000000005c8000000000000032a000000000000056b000000000000036e0000000000000617000000000000036600000000000009ce000000000000044400000000000005fd000000000000033a000000000000096d000000000000032a0000000000000453000000000000033c000000000000099e000000000000036600000000000005a9000000000000043c000000000000097100000000000002f40000000000000597000000000000032a0000000000000466
    | _ => 0
  | 6 => match j%16 with
    | 0 => 0x35a0000000000000643000000000000038400000000000009e200000000000004c90000000000000645000000000000034e00000000000009ef000000000000038400000000000004af000000000000036e00000000000009ee000000000000037a000000000000061500000000000004d300000000000009cb0000000000000362000000000000061f000000000000036600000000000005b50000000000000382000000000000062e000000000000037a0000000000000a140000000000000544000000000000062e000000000000037600000000000009d1000000000000036600000000000004aa000000000000035000000000000009e4000000000000037a00000000000005e600000000000004b500000000000009d5000000000000033000000000000005ee000000000000036600000000000005a600000000000003640000000000000641000000000000037000000000000009d800000000000004bf0000000000000617000000000000034400000000000009cc0000000000000348000000000000042e000000000000037800000000000009b2000000000000037000000000000006070000000000000497000000000000099e000000000000035800000000000005bd000000000000034800000000000005b00000000000000346000000000000062c000000000000037000000000000009ba00000000000004a10000000000000614000000000000031200000000000009ae000000000000034800000000000004a0000000000000035a00000000000009d0000000000000036600000000000005d800000000000005440000000000000994000000000000032600000000000005c8000000000000032a00000000000005a1000000000000036e0000000000000617000000000000036600000000000009ce000000000000048300000000000005fd000000000000033a000000000000096d000000000000032a000000000000049b000000000000033c000000000000099e000000000000036600000000000005a9000000000000048d000000000000097100000000000002f40000000000000597000000000000032a0000000000000466
    | 1 => 0x35a000000000000064300000000000003840000000000000a0c00000000000004c90000000000000645000000000000034e0000000000000a20000000000000038400000000000004af000000000000036e0000000000000a26000000000000037a000000000000061500000000000004d30000000000000a0a0000000000000362000000000000061f000000000000036600000000000005ce0000000000000382000000000000062e000000000000037a0000000000000a320000000000000544000000000000062e000000000000037600000000000009f4000000000000036600000000000004aa00000000000003500000000000000a0c000000000000037a00000000000005e600000000000004b50000000000000a02000000000000033000000000000005ee000000000000036600000000000005ce0000000000000364000000000000064100000000000003700000000000000a0800000000000004bf000000000000061700000000000003440000000000000a040000000000000348000000000000042e000000000000037800000000000009f200000000000003700000000000000607000000000000049700000000000009e6000000000000035800000000000005bd000000000000034800000000000005ce0000000000000346000000000000062c000000000000037000000000000009de00000000000004a10000000000000614000000000000031200000000000009d8000000000000034800000000000004a0000000000000035a0000000000000a00000000000000036600000000000005d8000000000000054400000000000009ca000000000000032600000000000005c8000000000000032a00000000000005ce000000000000036e000000000000061700000000000003660000000000000a04000000000000048300000000000005fd000000000000033a00000000000009ac000000000000032a000000000000049b000000000000033c00000000000009e6000000000000036600000000000005a9000000000000048d00000000000009c200000000000002f40000000000000597000000000000032a0000000000000489
    | 2 => 0x384000000000000064f00000000000003840000000000000a3c00000000000004d8000000000000064500000000000003840000000000000a32000000000000038400000000000004af00000000000003830000000000000a260000000000000381000000000000062d00000000000004d30000000000000a18000000000000037d000000000000061f000000000000037b00000000000005ce0000000000000382000000000000064a000000000000037e0000000000000a320000000000000567000000000000063600000000000003760000000000000a1e000000000000037200000000000004aa00000000000003810000000000000a1c000000000000037b000000000000061e00000000000004c90000000000000a04000000000000036f0000000000000606000000000000036900000000000005ce0000000000000380000000000000064500000000000003780000000000000a2800000000000004c4000000000000062700000000000003680000000000000a0a0000000000000360000000000000042e000000000000037f0000000000000a120000000000000375000000000000060f00000000000004bf00000000000009f0000000000000036100000000000005ed000000000000035700000000000005ce000000000000037e000000000000064000000000000003720000000000000a1e00000000000004ba0000000000000618000000000000035a00000000000009f6000000000000034e00000000000004a0000000000000037d0000000000000a08000000000000036f0000000000000600000000000000054e00000000000009dc000000000000035300000000000005d4000000000000034500000000000005ce000000000000037c000000000000063b000000000000036c0000000000000a1400000000000004b00000000000000609000000000000034c00000000000009e2000000000000033c000000000000049b000000000000037b00000000000009fe000000000000036900000000000005f100000000000004ab00000000000009c8000000000000034500000000000005bb00000000000003330000000000000489
    | 3 => 0x384000000000000065400000000000003840000000000000a4600000000000004d8000000000000065400000000000003840000000000000a46000000000000038400000000000004c800000000000003830000000000000a440000000000000381000000000000065000000000000004d30000000000000a40000000000000037d000000000000064c000000000000037b00000000000005ce00000000000003820000000000000650000000000000037e0000000000000a3e0000000000000567000000000000064800000000000003760000000000000a36000000000000037200000000000004c800000000000003810000000000000a40000000000000037b000000000000064800000000000004c90000000000000a34000000000000036f000000000000063c000000000000036900000000000005ce0000000000000380000000000000064c00000000000003780000000000000a3600000000000004c4000000000000063c00000000000003680000000000000a2600000000000003600000000000000451000000000000037f0000000000000a3c0000000000000375000000000000064000000000000004bf0000000000000a280000000000000361000000000000062c000000000000035700000000000005ce000000000000037e000000000000064800000000000003720000000000000a2e00000000000004ba0000000000000630000000000000035a0000000000000a16000000000000034e00000000000004c8000000000000037d0000000000000a38000000000000036f0000000000000638000000000000054e0000000000000a1c0000000000000353000000000000061c000000000000034500000000000005ce000000000000037c0000000000000644000000000000036c0000000000000a2600000000000004b00000000000000624000000000000034c0000000000000a06000000000000033c00000000000004c8000000000000037b0000000000000a340000000000000369000000000000063000000000000004ab0000000000000a100000000000000345000000000000060c00000000000003330000000000000489
    | 4 => 0x384000000000000065400000000000003840000000000000a4600000000000004d8000000000000065400000000000003840000000000000a46000000000000038400000000000004c800000000000003840000000000000a460000000000000384000000000000065400000000000004d80000000000000a4600000000000003840000000000000654000000000000038400000000000005ce0000000000000384000000000000065400000000000003840000000000000a460000000000000571000000000000065400000000000003840000000000000a46000000000000038400000000000004c800000000000003840000000000000a460000000000000384000000000000065400000000000004d80000000000000a4600000000000003840000000000000654000000000000038400000000000005ce0000000000000384000000000000065400000000000003840000000000000a4600000000000004d8000000000000065400000000000003840000000000000a460000000000000384000000000000045100000000000003840000000000000a460000000000000384000000000000065400000000000004d80000000000000a4600000000000003840000000000000654000000000000038400000000000005ce0000000000000384000000000000065400000000000003840000000000000a4600000000000004d8000000000000065400000000000003840000000000000a46000000000000038400000000000004c800000000000003840000000000000a460000000000000384000000000000065400000000000005710000000000000a4600000000000003840000000000000654000000000000038400000000000005ce0000000000000384000000000000065400000000000003840000000000000a4600000000000004d8000000000000065400000000000003840000000000000a46000000000000038400000000000004c800000000000003840000000000000a460000000000000384000000000000065400000000000004d80000000000000a460000000000000384000000000000065400000000000003840000000000000489
    | _ => 0
  | _ => 0

def cap (u x : ℕ) := (columns u >>> (7*x))%128

private theorem pointwise : (List.range 100).all (fun u => (List.range 100).all fun y =>
    decide (lowProduct 2 y≤cap u ((u*y)%100)))=true := by decide +kernel

theorem envelope (u : ℕ) (hu : u<100) (y : ℕ) (hy : y<100) :
    lowProduct 2 y≤cap u ((u*y)%100) :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp pointwise u (List.mem_range.mpr hu)) y (List.mem_range.mpr hy))

set_option maxRecDepth 20000 in
private theorem steps : (List.range 100).all (fun j => decide
    (cumulative (j+1)=cumulative j+packDigits (2^64) (cap j) 0 100))=true := by decide +kernel

theorem cumulative_spec (t : ℕ) (ht : t≤100) :
    cumulative t=∑ u∈range t,packDigits (2^64) (cap u) 0 100 := by
  induction t with
  | zero => decide +kernel
  | succ j ih =>
    have eq := of_decide_eq_true (List.all_eq_true.mp steps j (List.mem_range.mpr (by omega)))
    rw [sum_range_succ,←ih (by omega)]
    exact eq

def WindowClaim (Q stop target start len mask : ℕ) : Prop :=
  ∀ n, 0<n → 10*Q≤n → n<stop → start≤n/100 → n/100<start+len →
    mask.testBit (n%100)=true → digitProductSum n<target

theorem union_window {Q stop target start len left right : ℕ}
    (a : WindowClaim Q stop target start len left) (b : WindowClaim Q stop target start len right) :
    WindowClaim Q stop target start len (left ||| right) := by
  intro n np long below lower upper bit
  rw [Nat.testBit_or,Bool.or_eq_true] at bit
  exact bit.elim (a n np long below lower upper) (b n np long below lower upper)

theorem children_window {Q stop target start step mask : ℕ} (pos : 0<step)
    (children : ∀ j : Fin 10, WindowClaim Q stop target (start+j.val*step) step mask) :
    WindowClaim Q stop target start (10*step) mask := by
  intro n np long below lower upper bit
  let t:=n/100-start
  have ht : t<10*step := by dsimp [t]; omega
  let j : Fin 10 := ⟨t/step,(Nat.div_lt_iff_lt_mul pos).mpr ht⟩
  have recover := Nat.div_add_mod' t step
  have short := Nat.mod_lt t pos
  have split : n/100=start+t := by dsimp [t]; omega
  apply children j n np long below _ _ bit <;> dsimp only [j] <;> omega

theorem singleton_window {Q stop target start mask : ℕ} (xs : List ℕ)
    (cover : (List.range 100).all (fun x => !mask.testBit x || xs.contains x)=true)
    (values : ∀ x∈xs,start*100+x<stop → digitProductSum (start*100+x)<target) :
    WindowClaim Q stop target start 1 mask := by
  intro n _ _ below left right bit
  have eq : n=start*100+n%100 := by omega
  have hit:=List.all_eq_true.mp cover (n%100) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [bit,Bool.not_true,Bool.false_or,List.contains_iff_mem] at hit
  have value:=values _ hit (eq ▸ below)
  rwa [←eq] at value

open OMA.S_oeis_a093811 DivisorDigitSuffix

def chunkEnd (lo hi g a b : ℕ) :=
  max (min (quotientStop lo a b) (quotientStop hi a b)) (min b (a+a/g))

theorem chunk_range {lo hi g a b : ℕ} (lt : a<b) :
    a<chunkEnd lo hi g a b ∧ chunkEnd lo hi g a b≤b := by
  have h:=quotient_stop_range (A:=lo) lt
  have j:=quotient_stop_range (A:=hi) lt
  exact ⟨(lt_min h.1 j.1).trans_le (le_max_left ..),max_le ((min_le_left ..).trans h.2) (min_le_left ..)⟩

def chunkWeight (lo hi g : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_ => 0
  | d+1,a,b,q =>
    let e:=chunkEnd lo hi g a b
    if q<e then intervalDigit 16 (lo/(e-1)) (hi/a) else chunkWeight lo hi g d e b q

def chunkTotal (lo hi g : ℕ) (cum : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | d+1,a,b =>
    if a<b then
      let e:=chunkEnd lo hi g a b
      intervalDigit 16 (lo/(e-1)) (hi/a)*(windowPeriod 100 cum e-windowPeriod 100 cum a)+
        chunkTotal lo hi g cum d e b
    else 0

theorem chunk_bounds {lo hi g a b d u q : ℕ} (lower : lo≤u) (upper : u≤hi)
    (ap : 0<a) (room : b-a≤d) (mem : q∈Ico a b) :
    dp (u/q) ≤ chunkWeight lo hi g d a b q ∧ chunkWeight lo hi g d a b q≤hi+1 := by
  obtain ⟨aq,qb⟩:=mem_Ico.mp mem
  induction d generalizing a with
  | zero => omega
  | succ d ih =>
    let e:=chunkEnd lo hi g a b
    have h:=chunk_range (lo:=lo) (hi:=hi) (g:=g) (aq.trans_lt qb)
    change a<e ∧ e≤b at h
    rw [chunkWeight]
    by_cases first : q<e
    · rw [if_pos first]
      have left : lo/(e-1)≤u/q :=
        (Nat.div_le_div_left (by omega : q≤e-1) (by omega)).trans (Nat.div_le_div_right lower)
      have right : u/q≤hi/a := (Nat.div_le_div_right upper).trans (Nat.div_le_div_left aq ap)
      exact ⟨intervalDigit_sound left right _, (interval_digit_upper _ _ _ (left.trans right)).trans
        (Nat.succ_le_succ (Nat.div_le_self hi a))⟩
    · rw [if_neg first]
      exact ih (ap.trans h.1) (by omega) (mem_Ico.mpr ⟨by omega,qb⟩) (by omega)

theorem chunk_total_eq {lo hi g a b d : ℕ} (f cum : ℕ→ℕ)
    (hc : ∀ t≤100,cum t=∑ u∈range t,f u) (ap : 0<a) (room : b-a≤d) :
    chunkTotal lo hi g cum d a b=
      ∑ q∈Ico a b,chunkWeight lo hi g d a b q*f (q%100) := by
  induction d generalizing a with
  | zero => rw [chunkTotal,Ico_eq_empty_of_le (by omega : b≤a),sum_empty]
  | succ d ih =>
    by_cases lt : a<b
    · let e:=chunkEnd lo hi g a b
      have he : a<e ∧ e≤b := chunk_range lt
      have mass : windowPeriod 100 cum e-windowPeriod 100 cum a = ∑ q∈Ico a e,f (q%100) := by
        rw [window_period_eq (by decide) f cum hc,window_period_eq (by decide) f cum hc]
        exact Nat.sub_eq_of_eq_add' (sum_range_add_sum_Ico (fun q => f (q%100)) he.1.le).symm
      rw [chunkTotal,if_pos lt]
      change intervalDigit 16 (lo/(e-1)) (hi/a)*(windowPeriod 100 cum e-windowPeriod 100 cum a)+
        chunkTotal lo hi g cum d e b=_
      rw [mass,mul_sum,ih (ap.trans he.1) (by omega),←sum_Ico_consecutive _ he.1.le he.2]
      apply congrArg₂ (· + ·) <;> apply sum_congr rfl
      · intro q hq; rw [chunkWeight,if_pos (mem_Ico.mp hq).2]
      · intro q hq; rw [chunkWeight,if_neg (not_lt.mpr (mem_Ico.mp hq).1)]
    · rw [chunkTotal,if_neg lt,Ico_eq_empty_of_le (by omega : b≤a),sum_empty]

def chunkLane (lo hi g a b x : ℕ) :=
  ∑ q∈Ico a b,chunkWeight lo hi g b a b q*cap (q%100) x

def chunkPack (lo hi g a b : ℕ) := chunkTotal lo hi g cumulative b a b

theorem chunk_pack_eq {lo hi g a b : ℕ} (ap : 0<a) :
    chunkPack lo hi g a b=packDigits (2^64) (chunkLane lo hi g a b) 0 100 := by
  rw [chunkPack,chunk_total_eq (fun u => packDigits (2^64) (cap u) 0 100) cumulative
    cumulative_spec ap (Nat.sub_le ..),packDigits_sum]
  simp only [packDigits_sum,mul_sum,Nat.zero_add,chunkLane,sum_mul,mul_assoc]
  exact sum_comm

theorem chunk_lane_upper {lo hi g a b z x : ℕ} (low : lo≤z) (high : z≤hi)
    (ap : 0<a) (hx : x<100) (room : (b-a)*((hi+1)*128)<2^64) :
    (∑ q∈Ico a b,dp (z/q)*cap (q%100) x) ≤ chunkPack lo hi g a b/(2^64)^x%(2^64) := by
  have fits (y : ℕ) (_ : y<100) : chunkLane lo hi g a b y<2^64 := by
    apply lt_of_le_of_lt _ room
    calc
      _ ≤ ∑ _q∈Ico a b,(hi+1)*128 := sum_le_sum (fun q hq =>
        Nat.mul_le_mul (chunk_bounds (g:=g) low high ap (Nat.sub_le ..) hq).2
          (Nat.mod_lt _ (by decide : 0<128)).le)
      _ = _ := by simp [Nat.card_Ico]
  rw [chunk_pack_eq ap,unpack_digit (by decide) _ x 0 100 hx (by simpa using fits),Nat.zero_add]
  exact sum_le_sum (fun q hq => Nat.mul_le_mul_right _ (chunk_bounds (g:=g) low high ap (Nat.sub_le ..) hq).1)

theorem coarse_bound {lo hi Q g n : ℕ} (np : 0<n) (qp : 0<Q) (long : 10*Q≤n)
    (low : lo≤n/100) (high : n/100≤hi) (room : Q*((hi+1)*128)<2^64) :
    digitProductSum n ≤ chunkPack lo hi g 1 Q/(2^64)^(n%100)%(2^64)+
      fastLow 16 (((hi+1)*100-1)/Q) := by
  let z:=n/100
  have h:=window_sum_bound (w:=2) (lo:=z) (hi:=z) np qp long le_rfl le_rfl
  have w:=window_upper_score (w:=2) (lo:=z) (hi:=z) (Q:=Q) (x:=n%100) envelope
  have ident (v : ℕ) : intervalDigit 16 v v=dp v := by
    change (if v/10=v/10 then fastDigit 16 v else _)=_
    rw [if_pos rfl,fastDigit_eq]
  simp only [windowCapScore,ident] at w
  have head:=chunk_lane_upper (g:=g) low high (by decide : 0<1)
    (Nat.mod_lt n (by decide : 0<100))
    ((Nat.mul_le_mul_right _ (Nat.sub_le Q 1)).trans_lt room)
  have tail : fastLow 16 (((z+1)*100-1)/Q)≤fastLow 16 (((hi+1)*100-1)/Q) := by
    rw [fastLow_eq,fastLow_eq,lowDigits_eq,lowDigits_eq]
    apply sum_le_sum_of_subset
    apply Ico_subset_Ico_right
    apply Nat.succ_le_succ
    exact Nat.div_le_div_right (show (z+1)*100-1≤(hi+1)*100-1 by dsimp [z]; omega)
  exact h.trans (Nat.add_le_add (w.trans head) tail)

def coarsePass (lo hi q target g mask : ℕ) :=
  let total:=chunkPack lo hi g 1 q
  let tail:=fastLow 16 (((hi+1)*100-1)/q)
  (List.range 100).all fun x => !mask.testBit x ||
    decide (total/(2^64)^x%(2^64)+tail<target)

theorem coarse_checked_window {Q stop target start len mask q g : ℕ}
    (tested : coarsePass start (start+len-1) q target g mask=true)
    (qp : 0<q) (qle : q≤Q) (room : q*((start+len-1+1)*128)<2^64) :
    WindowClaim Q stop target start len mask := by
  intro n np long _ lower upper selected
  have test:=List.all_eq_true.mp tested (n%100) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [selected,Bool.not_true,Bool.false_or] at test
  exact (coarse_bound (g:=g) np qp ((Nat.mul_le_mul_left _ qle).trans long) lower
    (by omega) room).trans_lt (of_decide_eq_true test)

end RecordDigitBound.SmallWindow

namespace RecordDigitBound.SmallWindow.K8D2

open OMA.S_oeis_a093811 DivisorDigitSuffix

abbrev decadeWindow := WindowClaim 10000 99999998 57453816

private theorem verified {start len mask q g : ℕ}
    (checks : coarsePass start (start+len-1) q 57453816 g mask=true ∧
      0<q ∧ q≤10000 ∧ q*((start+len-1+1)*128)<2^64) :
    decadeWindow start len mask :=
  coarse_checked_window checks.1 checks.2.1 checks.2.2.1 checks.2.2.2

set_option maxRecDepth 100000 in
theorem w_700000_10000 : decadeWindow 700000 10000 0x5515055150511505111011110 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_710000_10000 : decadeWindow 710000 10000 0x5515055150511505111011110 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_720000_10000 : decadeWindow 720000 10000 0x5515055150511505111011110 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_730000_10000 : decadeWindow 730000 10000 0x5515055150511505111011110 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_740000_10000 : decadeWindow 740000 10000 0x5515055150511505111011110 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_750000_1000 : decadeWindow 750000 1000 0x1010010000000000000000000 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_751000_1000 : decadeWindow 751000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_752000_1000 : decadeWindow 752000 1000 0x1010010000000000000000000 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_753000_1000 : decadeWindow 753000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_754000_1000 : decadeWindow 754000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_755000_1000 : decadeWindow 755000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_756000_1000 : decadeWindow 756000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_757000_1000 : decadeWindow 757000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_758000_1000 : decadeWindow 758000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_759000_1000 : decadeWindow 759000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_750000_10000 : decadeWindow 750000 10000 0x5515055150511505111011110 := by
  have good : decadeWindow 750000 10000 0x4505045150511505111011110 :=
    verified (q:=5000) (g:=128) (by decide +kernel)
  apply union_window (left:=0x4505045150511505111011110) (right:=0x1010010000000000000000000) good
  apply children_window (step:=1000) (by decide)
  intro j
  fin_cases j
  · exact w_750000_1000
  · exact w_751000_1000
  · exact w_752000_1000
  · exact w_753000_1000
  · exact w_754000_1000
  · exact w_755000_1000
  · exact w_756000_1000
  · exact w_757000_1000
  · exact w_758000_1000
  · exact w_759000_1000

set_option maxRecDepth 100000 in
theorem w_760000_1000 : decadeWindow 760000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_761000_1000 : decadeWindow 761000 1000 0x10000000000000000000000 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_762000_1000 : decadeWindow 762000 1000 0x10000000000000000000000 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_763000_1000 : decadeWindow 763000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_764000_1000 : decadeWindow 764000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_765000_1000 : decadeWindow 765000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_766000_1000 : decadeWindow 766000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_767000_1000 : decadeWindow 767000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_768000_1000 : decadeWindow 768000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_769000_1000 : decadeWindow 769000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_760000_10000 : decadeWindow 760000 10000 0x5515055150511505111011110 := by
  have good : decadeWindow 760000 10000 0x5505055150511505111011110 :=
    verified (q:=5000) (g:=256) (by decide +kernel)
  apply union_window (left:=0x5505055150511505111011110) (right:=0x10000000000000000000000) good
  apply children_window (step:=1000) (by decide)
  intro j
  fin_cases j
  · exact w_760000_1000
  · exact w_761000_1000
  · exact w_762000_1000
  · exact w_763000_1000
  · exact w_764000_1000
  · exact w_765000_1000
  · exact w_766000_1000
  · exact w_767000_1000
  · exact w_768000_1000
  · exact w_769000_1000

set_option maxRecDepth 100000 in
theorem w_770000_1000 : decadeWindow 770000 1000 0x5010010100100000000000000 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_771000_1000 : decadeWindow 771000 1000 0x5010010100100000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_772000_1000 : decadeWindow 772000 1000 0x5010010100100000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_773000_1000 : decadeWindow 773000 1000 0x5010010100100000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_774000_1000 : decadeWindow 774000 1000 0x5010010100100000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_775000_1000 : decadeWindow 775000 1000 0x5010010100100000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_776000_1000 : decadeWindow 776000 1000 0x5010010100100000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_777000_1000 : decadeWindow 777000 1000 0x5010010100100000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_778000_1000 : decadeWindow 778000 1000 0x5010010100100000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_779000_100 : decadeWindow 779000 100 0x10000000000000000000000 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_779100_100 : decadeWindow 779100 100 0x10000000000000000000000 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_779200_100 : decadeWindow 779200 100 0x10000000000000000000000 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_779300_100 : decadeWindow 779300 100 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_779400_100 : decadeWindow 779400 100 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_779500_100 : decadeWindow 779500 100 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_779600_100 : decadeWindow 779600 100 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_779700_100 : decadeWindow 779700 100 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_779800_100 : decadeWindow 779800 100 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_779900_100 : decadeWindow 779900 100 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=256) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_779000_1000 : decadeWindow 779000 1000 0x5010010100100000000000000 := by
  have good : decadeWindow 779000 1000 0x5000010100100000000000000 :=
    verified (q:=5000) (g:=512) (by decide +kernel)
  apply union_window (left:=0x5000010100100000000000000) (right:=0x10000000000000000000000) good
  apply children_window (step:=100) (by decide)
  intro j
  fin_cases j
  · exact w_779000_100
  · exact w_779100_100
  · exact w_779200_100
  · exact w_779300_100
  · exact w_779400_100
  · exact w_779500_100
  · exact w_779600_100
  · exact w_779700_100
  · exact w_779800_100
  · exact w_779900_100

set_option maxRecDepth 100000 in
theorem w_770000_10000 : decadeWindow 770000 10000 0x5515055150511505111011110 := by
  have good : decadeWindow 770000 10000 0x505045050411505111011110 :=
    verified (q:=5000) (g:=256) (by decide +kernel)
  apply union_window (left:=0x505045050411505111011110) (right:=0x5010010100100000000000000) good
  apply children_window (step:=1000) (by decide)
  intro j
  fin_cases j
  · exact w_770000_1000
  · exact w_771000_1000
  · exact w_772000_1000
  · exact w_773000_1000
  · exact w_774000_1000
  · exact w_775000_1000
  · exact w_776000_1000
  · exact w_777000_1000
  · exact w_778000_1000
  · exact w_779000_1000

set_option maxRecDepth 100000 in
theorem w_780000_1000 : decadeWindow 780000 1000 0x1010010100000000000000000 := by
  exact verified (q:=5000) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_781000_1000 : decadeWindow 781000 1000 0x1010010100000000000000000 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_782000_1000 : decadeWindow 782000 1000 0x1010010100000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_783000_1000 : decadeWindow 783000 1000 0x1010010100000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_784000_1000 : decadeWindow 784000 1000 0x1010010100000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_785000_1000 : decadeWindow 785000 1000 0x1010010100000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_786000_1000 : decadeWindow 786000 1000 0x1010010100000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_787000_1000 : decadeWindow 787000 1000 0x1010010100000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_788000_1000 : decadeWindow 788000 1000 0x1010010100000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_789000_1000 : decadeWindow 789000 1000 0x1010010100000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_780000_10000 : decadeWindow 780000 10000 0x5515055150511505111011110 := by
  have good : decadeWindow 780000 10000 0x4505045050511505111011110 :=
    verified (q:=5000) (g:=128) (by decide +kernel)
  apply union_window (left:=0x4505045050511505111011110) (right:=0x1010010100000000000000000) good
  apply children_window (step:=1000) (by decide)
  intro j
  fin_cases j
  · exact w_780000_1000
  · exact w_781000_1000
  · exact w_782000_1000
  · exact w_783000_1000
  · exact w_784000_1000
  · exact w_785000_1000
  · exact w_786000_1000
  · exact w_787000_1000
  · exact w_788000_1000
  · exact w_789000_1000

set_option maxRecDepth 100000 in
theorem w_790000_1000 : decadeWindow 790000 1000 0x5111050110101000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_791000_1000 : decadeWindow 791000 1000 0x5111050110101000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_792000_1000 : decadeWindow 792000 1000 0x5111050110101000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_793000_1000 : decadeWindow 793000 1000 0x5111050110101000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_794000_1000 : decadeWindow 794000 1000 0x5111050110101000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_795000_1000 : decadeWindow 795000 1000 0x5111050110101000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_796000_1000 : decadeWindow 796000 1000 0x5111050110101000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_797000_1000 : decadeWindow 797000 1000 0x5111050110101000000000000 := by
  exact verified (q:=5000) (g:=512) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_798000_1000 : decadeWindow 798000 1000 0x5111050110101000000000000 := by
  exact verified (q:=5000) (g:=256) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_799000_100 : decadeWindow 799000 100 0x5010010000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_799100_100 : decadeWindow 799100 100 0x5010010000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_799200_100 : decadeWindow 799200 100 0x5010010000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_799300_100 : decadeWindow 799300 100 0x5010010000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_799400_100 : decadeWindow 799400 100 0x5010010000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_799500_100 : decadeWindow 799500 100 0x5010010000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_799600_100 : decadeWindow 799600 100 0x5010010000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_799700_100 : decadeWindow 799700 100 0x5010010000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_799800_100 : decadeWindow 799800 100 0x5010010000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_799900_10 : decadeWindow 799900 10 0x1010000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_799910_10 : decadeWindow 799910 10 0x1010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_799920_10 : decadeWindow 799920 10 0x1010000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_799930_10 : decadeWindow 799930 10 0x1010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_799940_10 : decadeWindow 799940 10 0x1010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_799950_10 : decadeWindow 799950 10 0x1010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_799960_10 : decadeWindow 799960 10 0x1010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_799970_10 : decadeWindow 799970 10 0x1010000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_799980_10 : decadeWindow 799980 10 0x1010000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_799990_1 : decadeWindow 799990 1 0x1010000000000000000000000 := by
  apply singleton_window [88, 96] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 79999088=5089756 := initial_factored_value [(2, 4), (13, 1), (384611, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 79999088 < 57453816
    rw [h]; decide
  · have h : digitProductSum 79999096=7391241 := initial_factored_value [(2, 3), (31, 1), (163, 1), (1979, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 79999096 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_799991_1 : decadeWindow 799991 1 0x1010000000000000000000000 := by
  apply singleton_window [88, 96] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 79999188=10326303 := initial_factored_value [(2, 2), (3, 1), (6666599, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 79999188 < 57453816
    rw [h]; decide
  · have h : digitProductSum 79999196=13354694 := initial_factored_value [(2, 2), (19, 1), (151, 1), (6971, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 79999196 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_799992_1 : decadeWindow 799992 1 0x1010000000000000000000000 := by
  apply singleton_window [88, 96] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 79999288=8038886 := initial_factored_value [(2, 3), (307, 1), (32573, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 79999288 < 57453816
    rw [h]; decide
  · have h : digitProductSum 79999296=10555270 := initial_factored_value [(2, 6), (3, 1), (13, 1), (32051, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 79999296 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_799993_1 : decadeWindow 799993 1 0x1010000000000000000000000 := by
  apply singleton_window [88, 96] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 79999388=14555691 := initial_factored_value [(2, 2), (7, 1), (317, 1), (9013, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 79999388 < 57453816
    rw [h]; decide
  · have h : digitProductSum 79999396=17840539 := initial_factored_value [(2, 2), (179, 1), (111731, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 79999396 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_799994_1 : decadeWindow 799994 1 0x1010000000000000000000000 := by
  apply singleton_window [88, 96] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 79999488=18329187 := initial_factored_value [(2, 9), (3, 5), (643, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 79999488 < 57453816
    rw [h]; decide
  · have h : digitProductSum 79999496=17038932 := initial_factored_value [(2, 3), (9999937, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 79999496 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_799995_1 : decadeWindow 799995 1 0x1010000000000000000000000 := by
  apply singleton_window [88, 96] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 79999588=22963507 := initial_factored_value [(2, 2), (19999897, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 79999588 < 57453816
    rw [h]; decide
  · have h : digitProductSum 79999596=27319921 := initial_factored_value [(2, 2), (3, 3), (740737, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 79999596 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_799996_1 : decadeWindow 799996 1 0x1010000000000000000000000 := by
  apply singleton_window [88, 96] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 79999688=20884076 := initial_factored_value [(2, 3), (17, 1), (103, 1), (5711, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 79999688 < 57453816
    rw [h]; decide
  · have h : digitProductSum 79999696=21338272 := initial_factored_value [(2, 4), (7, 1), (714283, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 79999696 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_799997_1 : decadeWindow 799997 1 0x1010000000000000000000000 := by
  apply singleton_window [88, 96] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 79999788=28913814 := initial_factored_value [(2, 2), (3, 1), (11, 1), (606059, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 79999788 < 57453816
    rw [h]; decide
  · have h : digitProductSum 79999796=30878221 := initial_factored_value [(2, 2), (23, 1), (869563, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 79999796 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_799998_1 : decadeWindow 799998 1 0x1010000000000000000000000 := by
  apply singleton_window [88, 96] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 79999888=30839552 := initial_factored_value [(2, 4), (23, 1), (149, 1), (1459, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 79999888 < 57453816
    rw [h]; decide
  · have h : digitProductSum 79999896=30979620 := initial_factored_value [(2, 3), (3, 1), (53, 1), (109, 1), (577, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 79999896 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_799999_1 : decadeWindow 799999 1 0x1010000000000000000000000 := by
  apply singleton_window [88, 96] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 79999988=36669376 := initial_factored_value [(2, 2), (59, 1), (257, 1), (1319, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 79999988 < 57453816
    rw [h]; decide
  · have h : digitProductSum 79999996=39858082 := initial_factored_value [(2, 2), (19999999, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 79999996 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_799990_10 : decadeWindow 799990 10 0x1010000000000000000000000 := by
  apply children_window (step:=1) (by decide)
  intro j
  fin_cases j
  · exact w_799990_1
  · exact w_799991_1
  · exact w_799992_1
  · exact w_799993_1
  · exact w_799994_1
  · exact w_799995_1
  · exact w_799996_1
  · exact w_799997_1
  · exact w_799998_1
  · exact w_799999_1

set_option maxRecDepth 100000 in
theorem w_799900_100 : decadeWindow 799900 100 0x5010010000000000000000000 := by
  have good : decadeWindow 799900 100 0x4000010000000000000000000 :=
    verified (q:=10000) (g:=512) (by decide +kernel)
  apply union_window (left:=0x4000010000000000000000000) (right:=0x1010000000000000000000000) good
  apply children_window (step:=10) (by decide)
  intro j
  fin_cases j
  · exact w_799900_10
  · exact w_799910_10
  · exact w_799920_10
  · exact w_799930_10
  · exact w_799940_10
  · exact w_799950_10
  · exact w_799960_10
  · exact w_799970_10
  · exact w_799980_10
  · exact w_799990_10

set_option maxRecDepth 100000 in
theorem w_799000_1000 : decadeWindow 799000 1000 0x5111050110101000000000000 := by
  have good : decadeWindow 799000 1000 0x101040110101000000000000 :=
    verified (q:=5000) (g:=512) (by decide +kernel)
  apply union_window (left:=0x101040110101000000000000) (right:=0x5010010000000000000000000) good
  apply children_window (step:=100) (by decide)
  intro j
  fin_cases j
  · exact w_799000_100
  · exact w_799100_100
  · exact w_799200_100
  · exact w_799300_100
  · exact w_799400_100
  · exact w_799500_100
  · exact w_799600_100
  · exact w_799700_100
  · exact w_799800_100
  · exact w_799900_100

set_option maxRecDepth 100000 in
theorem w_790000_10000 : decadeWindow 790000 10000 0x5515055150511505111011110 := by
  have good : decadeWindow 790000 10000 0x404005040410505111011110 :=
    verified (q:=5000) (g:=256) (by decide +kernel)
  apply union_window (left:=0x404005040410505111011110) (right:=0x5111050110101000000000000) good
  apply children_window (step:=1000) (by decide)
  intro j
  fin_cases j
  · exact w_790000_1000
  · exact w_791000_1000
  · exact w_792000_1000
  · exact w_793000_1000
  · exact w_794000_1000
  · exact w_795000_1000
  · exact w_796000_1000
  · exact w_797000_1000
  · exact w_798000_1000
  · exact w_799000_1000

set_option maxRecDepth 100000 in
theorem w_800000_10000 : decadeWindow 800000 10000 0xfd374dd1d0551505511011110 := by
  exact verified (q:=2500) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_810000_10000 : decadeWindow 810000 10000 0xfd374dd1d0551505511011110 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_820000_10000 : decadeWindow 820000 10000 0xfd374dd1d0551505511011110 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_830000_10000 : decadeWindow 830000 10000 0xfd374dd1d0551505511011110 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_840000_10000 : decadeWindow 840000 10000 0xfd374dd1d0551505511011110 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_850000_1000 : decadeWindow 850000 1000 0x10000000000000000000000 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_851000_1000 : decadeWindow 851000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_852000_1000 : decadeWindow 852000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_853000_1000 : decadeWindow 853000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_854000_1000 : decadeWindow 854000 1000 0x10000000000000000000000 := by
  exact verified (q:=2500) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_855000_1000 : decadeWindow 855000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_856000_1000 : decadeWindow 856000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_857000_1000 : decadeWindow 857000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_858000_1000 : decadeWindow 858000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_859000_1000 : decadeWindow 859000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_850000_10000 : decadeWindow 850000 10000 0xfd374dd1d0551505511011110 := by
  have good : decadeWindow 850000 10000 0xfd274dd1d0551505511011110 :=
    verified (q:=5000) (g:=128) (by decide +kernel)
  apply union_window (left:=0xfd274dd1d0551505511011110) (right:=0x10000000000000000000000) good
  apply children_window (step:=1000) (by decide)
  intro j
  fin_cases j
  · exact w_850000_1000
  · exact w_851000_1000
  · exact w_852000_1000
  · exact w_853000_1000
  · exact w_854000_1000
  · exact w_855000_1000
  · exact w_856000_1000
  · exact w_857000_1000
  · exact w_858000_1000
  · exact w_859000_1000

set_option maxRecDepth 100000 in
theorem w_860000_1000 : decadeWindow 860000 1000 0x1010000100000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_861000_1000 : decadeWindow 861000 1000 0x1010000100000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_862000_1000 : decadeWindow 862000 1000 0x1010000100000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_863000_1000 : decadeWindow 863000 1000 0x1010000100000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_864000_1000 : decadeWindow 864000 1000 0x1010000100000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_865000_1000 : decadeWindow 865000 1000 0x1010000100000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_866000_1000 : decadeWindow 866000 1000 0x1010000100000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_867000_1000 : decadeWindow 867000 1000 0x1010000100000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_868000_1000 : decadeWindow 868000 1000 0x1010000100000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_869000_1000 : decadeWindow 869000 1000 0x1010000100000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_860000_10000 : decadeWindow 860000 10000 0xfd374dd1d0551505511011110 := by
  have good : decadeWindow 860000 10000 0xed274dd0d0551505511011110 :=
    verified (q:=5000) (g:=128) (by decide +kernel)
  apply union_window (left:=0xed274dd0d0551505511011110) (right:=0x1010000100000000000000000) good
  apply children_window (step:=1000) (by decide)
  intro j
  fin_cases j
  · exact w_860000_1000
  · exact w_861000_1000
  · exact w_862000_1000
  · exact w_863000_1000
  · exact w_864000_1000
  · exact w_865000_1000
  · exact w_866000_1000
  · exact w_867000_1000
  · exact w_868000_1000
  · exact w_869000_1000

set_option maxRecDepth 100000 in
theorem w_870000_1000 : decadeWindow 870000 1000 0x5010010100000000000000000 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_871000_1000 : decadeWindow 871000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_872000_1000 : decadeWindow 872000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_873000_1000 : decadeWindow 873000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_874000_1000 : decadeWindow 874000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_875000_1000 : decadeWindow 875000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_876000_1000 : decadeWindow 876000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_877000_1000 : decadeWindow 877000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_878000_1000 : decadeWindow 878000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_879000_1000 : decadeWindow 879000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=256) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_870000_10000 : decadeWindow 870000 10000 0xfd374dd1d0551505511011110 := by
  have good : decadeWindow 870000 10000 0xad274cd0d0551505511011110 :=
    verified (q:=5000) (g:=512) (by decide +kernel)
  apply union_window (left:=0xad274cd0d0551505511011110) (right:=0x5010010100000000000000000) good
  apply children_window (step:=1000) (by decide)
  intro j
  fin_cases j
  · exact w_870000_1000
  · exact w_871000_1000
  · exact w_872000_1000
  · exact w_873000_1000
  · exact w_874000_1000
  · exact w_875000_1000
  · exact w_876000_1000
  · exact w_877000_1000
  · exact w_878000_1000
  · exact w_879000_1000

set_option maxRecDepth 100000 in
theorem w_880000_1000 : decadeWindow 880000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_881000_1000 : decadeWindow 881000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_882000_1000 : decadeWindow 882000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_883000_1000 : decadeWindow 883000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_884000_1000 : decadeWindow 884000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_885000_1000 : decadeWindow 885000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_886000_1000 : decadeWindow 886000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_887000_1000 : decadeWindow 887000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_888000_1000 : decadeWindow 888000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_889000_1000 : decadeWindow 889000 1000 0x5010010100000000000000000 := by
  exact verified (q:=10000) (g:=256) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_880000_10000 : decadeWindow 880000 10000 0xfd374dd1d0551505511011110 := by
  have good : decadeWindow 880000 10000 0xad274cd0d0551505511011110 :=
    verified (q:=5000) (g:=512) (by decide +kernel)
  apply union_window (left:=0xad274cd0d0551505511011110) (right:=0x5010010100000000000000000) good
  apply children_window (step:=1000) (by decide)
  intro j
  fin_cases j
  · exact w_880000_1000
  · exact w_881000_1000
  · exact w_882000_1000
  · exact w_883000_1000
  · exact w_884000_1000
  · exact w_885000_1000
  · exact w_886000_1000
  · exact w_887000_1000
  · exact w_888000_1000
  · exact w_889000_1000

set_option maxRecDepth 100000 in
theorem w_890000_1000 : decadeWindow 890000 1000 0x5511050110501000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_891000_1000 : decadeWindow 891000 1000 0x5511050110501000000000000 := by
  exact verified (q:=2500) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_892000_1000 : decadeWindow 892000 1000 0x5511050110501000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_893000_1000 : decadeWindow 893000 1000 0x5511050110501000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_894000_1000 : decadeWindow 894000 1000 0x5511050110501000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_895000_1000 : decadeWindow 895000 1000 0x5511050110501000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_896000_1000 : decadeWindow 896000 1000 0x5511050110501000000000000 := by
  exact verified (q:=5000) (g:=256) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_897000_1000 : decadeWindow 897000 1000 0x5511050110501000000000000 := by
  exact verified (q:=5000) (g:=256) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_898000_100 : decadeWindow 898000 100 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_898100_100 : decadeWindow 898100 100 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_898200_100 : decadeWindow 898200 100 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_898300_100 : decadeWindow 898300 100 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_898400_100 : decadeWindow 898400 100 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_898500_100 : decadeWindow 898500 100 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_898600_100 : decadeWindow 898600 100 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_898700_100 : decadeWindow 898700 100 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_898800_100 : decadeWindow 898800 100 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_898900_100 : decadeWindow 898900 100 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_898000_1000 : decadeWindow 898000 1000 0x5511050110501000000000000 := by
  have good : decadeWindow 898000 1000 0x5501050110501000000000000 :=
    verified (q:=5000) (g:=128) (by decide +kernel)
  apply union_window (left:=0x5501050110501000000000000) (right:=0x10000000000000000000000) good
  apply children_window (step:=100) (by decide)
  intro j
  fin_cases j
  · exact w_898000_100
  · exact w_898100_100
  · exact w_898200_100
  · exact w_898300_100
  · exact w_898400_100
  · exact w_898500_100
  · exact w_898600_100
  · exact w_898700_100
  · exact w_898800_100
  · exact w_898900_100

set_option maxRecDepth 100000 in
theorem w_899000_100 : decadeWindow 899000 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_899100_100 : decadeWindow 899100 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_899200_100 : decadeWindow 899200 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_899300_100 : decadeWindow 899300 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_899400_100 : decadeWindow 899400 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_899500_100 : decadeWindow 899500 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_899600_100 : decadeWindow 899600 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_899700_100 : decadeWindow 899700 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_899800_100 : decadeWindow 899800 100 0x5010000000000000000000000 := by
  exact verified (q:=10000) (g:=256) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_899900_10 : decadeWindow 899900 10 0x4010000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_899910_10 : decadeWindow 899910 10 0x4010000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_899920_10 : decadeWindow 899920 10 0x4010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_899930_10 : decadeWindow 899930 10 0x4010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_899940_10 : decadeWindow 899940 10 0x4010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_899950_10 : decadeWindow 899950 10 0x4010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_899960_10 : decadeWindow 899960 10 0x4010000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_899970_10 : decadeWindow 899970 10 0x4010000000000000000000000 := by
  exact verified (q:=10000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_899980_10 : decadeWindow 899980 10 0x4010000000000000000000000 := by
  exact verified (q:=5000) (g:=512) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_899990_1 : decadeWindow 899990 1 0x4010000000000000000000000 := by
  apply singleton_window [88, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 89999088=6510299 := initial_factored_value [(2, 4), (3, 1), (17, 1), (53, 1), (2081, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 89999088 < 57453816
    rw [h]; decide
  · have h : digitProductSum 89999098=2101278 := initial_factored_value [(2, 1), (7, 1), (173, 1), (37159, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 89999098 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_899991_1 : decadeWindow 899991 1 0x4010000000000000000000000 := by
  apply singleton_window [88, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 89999188=6032478 := initial_factored_value [(2, 2), (1487, 1), (15131, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 89999188 < 57453816
    rw [h]; decide
  · have h : digitProductSum 89999198=8503195 := initial_factored_value [(2, 1), (107, 1), (420557, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 89999198 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_899992_1 : decadeWindow 899992 1 0x4010000000000000000000000 := by
  apply singleton_window [88, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 89999288=7880343 := initial_factored_value [(2, 3), (11249911, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 89999288 < 57453816
    rw [h]; decide
  · have h : digitProductSum 89999298=14338001 := initial_factored_value [(2, 1), (3, 2), (4999961, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 89999298 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_899993_1 : decadeWindow 899993 1 0x4010000000000000000000000 := by
  apply singleton_window [88, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 89999388=21701087 := initial_factored_value [(2, 2), (3, 2), (2499983, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 89999388 < 57453816
    rw [h]; decide
  · have h : digitProductSum 89999398=17006115 := initial_factored_value [(2, 1), (44999699, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 89999398 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_899994_1 : decadeWindow 899994 1 0x4010000000000000000000000 := by
  apply singleton_window [88, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 89999488=15007955 := initial_factored_value [(2, 7), (703121, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 89999488 < 57453816
    rw [h]; decide
  · have h : digitProductSum 89999498=18055875 := initial_factored_value [(2, 1), (44999749, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 89999498 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_899995_1 : decadeWindow 899995 1 0x4010000000000000000000000 := by
  apply singleton_window [88, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 89999588=20404402 := initial_factored_value [(2, 2), (7, 1), (3214271, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 89999588 < 57453816
    rw [h]; decide
  · have h : digitProductSum 89999598=29683691 := initial_factored_value [(2, 1), (3, 1), (13, 2), (17, 1), (23, 1), (227, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 89999598 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_899996_1 : decadeWindow 899996 1 0x4010000000000000000000000 := by
  apply singleton_window [88, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 89999688=29225581 := initial_factored_value [(2, 3), (3, 1), (37, 1), (43, 1), (2357, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 89999688 < 57453816
    rw [h]; decide
  · have h : digitProductSum 89999698=26034051 := initial_factored_value [(2, 1), (44999849, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 89999698 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_899997_1 : decadeWindow 899997 1 0x4010000000000000000000000 := by
  apply singleton_window [88, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 89999788=27201551 := initial_factored_value [(2, 2), (2087, 1), (10781, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 89999788 < 57453816
    rw [h]; decide
  · have h : digitProductSum 89999798=34111004 := initial_factored_value [(2, 1), (7, 1), (163, 1), (39439, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 89999798 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_899998_1 : decadeWindow 899998 1 0x4010000000000000000000000 := by
  apply singleton_window [88, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 89999888=28867718 := initial_factored_value [(2, 4), (11, 1), (61, 1), (83, 1), (101, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 89999888 < 57453816
    rw [h]; decide
  · have h : digitProductSum 89999898=38919999 := initial_factored_value [(2, 1), (3, 1), (59, 1), (97, 1), (2621, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 89999898 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_899999_1 : decadeWindow 899999 1 0x4010000000000000000000000 := by
  apply singleton_window [88, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 89999988=44711173 := initial_factored_value [(2, 2), (3, 1), (13, 1), (701, 1), (823, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 89999988 < 57453816
    rw [h]; decide
  · have h : digitProductSum 89999998=42569968 := initial_factored_value [(2, 1), (11, 1), (19, 1), (139, 1), (1549, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 89999998 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_899990_10 : decadeWindow 899990 10 0x4010000000000000000000000 := by
  apply children_window (step:=1) (by decide)
  intro j
  fin_cases j
  · exact w_899990_1
  · exact w_899991_1
  · exact w_899992_1
  · exact w_899993_1
  · exact w_899994_1
  · exact w_899995_1
  · exact w_899996_1
  · exact w_899997_1
  · exact w_899998_1
  · exact w_899999_1

set_option maxRecDepth 100000 in
theorem w_899900_100 : decadeWindow 899900 100 0x5010000000000000000000000 := by
  have good : decadeWindow 899900 100 0x1000000000000000000000000 :=
    verified (q:=5000) (g:=1024) (by decide +kernel)
  apply union_window (left:=0x1000000000000000000000000) (right:=0x4010000000000000000000000) good
  apply children_window (step:=10) (by decide)
  intro j
  fin_cases j
  · exact w_899900_10
  · exact w_899910_10
  · exact w_899920_10
  · exact w_899930_10
  · exact w_899940_10
  · exact w_899950_10
  · exact w_899960_10
  · exact w_899970_10
  · exact w_899980_10
  · exact w_899990_10

set_option maxRecDepth 100000 in
theorem w_899000_1000 : decadeWindow 899000 1000 0x5511050110501000000000000 := by
  have good : decadeWindow 899000 1000 0x501050110501000000000000 :=
    verified (q:=10000) (g:=512) (by decide +kernel)
  apply union_window (left:=0x501050110501000000000000) (right:=0x5010000000000000000000000) good
  apply children_window (step:=100) (by decide)
  intro j
  fin_cases j
  · exact w_899000_100
  · exact w_899100_100
  · exact w_899200_100
  · exact w_899300_100
  · exact w_899400_100
  · exact w_899500_100
  · exact w_899600_100
  · exact w_899700_100
  · exact w_899800_100
  · exact w_899900_100

set_option maxRecDepth 100000 in
theorem w_890000_10000 : decadeWindow 890000 10000 0xfd374dd1d0551505511011110 := by
  have good : decadeWindow 890000 10000 0xa82648d0c0050505511011110 :=
    verified (q:=10000) (g:=512) (by decide +kernel)
  apply union_window (left:=0xa82648d0c0050505511011110) (right:=0x5511050110501000000000000) good
  apply children_window (step:=1000) (by decide)
  intro j
  fin_cases j
  · exact w_890000_1000
  · exact w_891000_1000
  · exact w_892000_1000
  · exact w_893000_1000
  · exact w_894000_1000
  · exact w_895000_1000
  · exact w_896000_1000
  · exact w_897000_1000
  · exact w_898000_1000
  · exact w_899000_1000

set_option maxRecDepth 100000 in
theorem w_900000_10000 : decadeWindow 900000 10000 0xfd3f4dd354551505515055110 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_910000_10000 : decadeWindow 910000 10000 0xfd3f4dd354551505515055110 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_920000_10000 : decadeWindow 920000 10000 0xfd3f4dd354551505515055110 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_930000_1000 : decadeWindow 930000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_931000_1000 : decadeWindow 931000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_932000_1000 : decadeWindow 932000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_933000_1000 : decadeWindow 933000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_934000_1000 : decadeWindow 934000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_935000_1000 : decadeWindow 935000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_936000_1000 : decadeWindow 936000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_937000_1000 : decadeWindow 937000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_938000_1000 : decadeWindow 938000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_939000_1000 : decadeWindow 939000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_930000_10000 : decadeWindow 930000 10000 0xfd3f4dd354551505515055110 := by
  have good : decadeWindow 930000 10000 0xed2f4cd354551505515055110 :=
    verified (q:=10000) (g:=512) (by decide +kernel)
  apply union_window (left:=0xed2f4cd354551505515055110) (right:=0x1010010000000000000000000) good
  apply children_window (step:=1000) (by decide)
  intro j
  fin_cases j
  · exact w_930000_1000
  · exact w_931000_1000
  · exact w_932000_1000
  · exact w_933000_1000
  · exact w_934000_1000
  · exact w_935000_1000
  · exact w_936000_1000
  · exact w_937000_1000
  · exact w_938000_1000
  · exact w_939000_1000

set_option maxRecDepth 100000 in
theorem w_940000_1000 : decadeWindow 940000 1000 0x1010010100000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_941000_1000 : decadeWindow 941000 1000 0x1010010100000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_942000_1000 : decadeWindow 942000 1000 0x1010010100000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_943000_1000 : decadeWindow 943000 1000 0x1010010100000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_944000_1000 : decadeWindow 944000 1000 0x1010010100000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_945000_1000 : decadeWindow 945000 1000 0x1010010100000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_946000_1000 : decadeWindow 946000 1000 0x1010010100000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_947000_1000 : decadeWindow 947000 1000 0x1010010100000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_948000_1000 : decadeWindow 948000 1000 0x1010010100000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_949000_1000 : decadeWindow 949000 1000 0x1010010100000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_940000_10000 : decadeWindow 940000 10000 0xfd3f4dd354551505515055110 := by
  have good : decadeWindow 940000 10000 0xed2f4cd254551505515055110 :=
    verified (q:=10000) (g:=256) (by decide +kernel)
  apply union_window (left:=0xed2f4cd254551505515055110) (right:=0x1010010100000000000000000) good
  apply children_window (step:=1000) (by decide)
  intro j
  fin_cases j
  · exact w_940000_1000
  · exact w_941000_1000
  · exact w_942000_1000
  · exact w_943000_1000
  · exact w_944000_1000
  · exact w_945000_1000
  · exact w_946000_1000
  · exact w_947000_1000
  · exact w_948000_1000
  · exact w_949000_1000

set_option maxRecDepth 100000 in
theorem w_950000_1000 : decadeWindow 950000 1000 0x5111051110111001010010000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_951000_1000 : decadeWindow 951000 1000 0x5111051110111001010010000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_952000_1000 : decadeWindow 952000 1000 0x5111051110111001010010000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_953000_1000 : decadeWindow 953000 1000 0x5111051110111001010010000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_954000_1000 : decadeWindow 954000 1000 0x5111051110111001010010000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_955000_1000 : decadeWindow 955000 1000 0x5111051110111001010010000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_956000_1000 : decadeWindow 956000 1000 0x5111051110111001010010000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_957000_1000 : decadeWindow 957000 1000 0x5111051110111001010010000 := by
  exact verified (q:=5000) (g:=256) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_958000_1000 : decadeWindow 958000 1000 0x5111051110111001010010000 := by
  exact verified (q:=5000) (g:=256) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_959000_100 : decadeWindow 959000 100 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_959100_100 : decadeWindow 959100 100 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_959200_100 : decadeWindow 959200 100 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_959300_100 : decadeWindow 959300 100 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_959400_100 : decadeWindow 959400 100 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_959500_100 : decadeWindow 959500 100 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_959600_100 : decadeWindow 959600 100 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_959700_100 : decadeWindow 959700 100 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_959800_100 : decadeWindow 959800 100 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_959900_10 : decadeWindow 959900 10 0x1010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_959910_10 : decadeWindow 959910 10 0x1010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_959920_10 : decadeWindow 959920 10 0x1010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_959930_10 : decadeWindow 959930 10 0x1010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_959940_10 : decadeWindow 959940 10 0x1010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_959950_10 : decadeWindow 959950 10 0x1010000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_959960_10 : decadeWindow 959960 10 0x1010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_959970_10 : decadeWindow 959970 10 0x1010000000000000000000000 := by
  exact verified (q:=10000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_959980_10 : decadeWindow 959980 10 0x1010000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_959990_1 : decadeWindow 959990 1 0x1000000000000000000000000 := by
  apply singleton_window [96] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 95999096=4456990 := initial_factored_value [(2, 3), (19, 1), (631573, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 95999096 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_959991_1 : decadeWindow 959991 1 0x1000000000000000000000000 := by
  apply singleton_window [96] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 95999196=13178893 := initial_factored_value [(2, 2), (3, 1), (1667, 1), (4799, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 95999196 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_959992_1 : decadeWindow 959992 1 0x1000000000000000000000000 := by
  apply singleton_window [96] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 95999296=9686591 := initial_factored_value [(2, 6), (103, 1), (14563, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 95999296 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_959993_1 : decadeWindow 959993 1 0x1000000000000000000000000 := by
  apply singleton_window [96] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 95999396=15398457 := initial_factored_value [(2, 2), (29, 1), (827581, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 95999396 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_959994_1 : decadeWindow 959994 1 0x1000000000000000000000000 := by
  apply singleton_window [96] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 95999496=16161716 := initial_factored_value [(2, 3), (3, 1), (1361, 1), (2939, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 95999496 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_959995_1 : decadeWindow 959995 1 0x1000000000000000000000000 := by
  apply singleton_window [96] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 95999596=22075858 := initial_factored_value [(2, 2), (7, 1), (11, 1), (311687, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 95999596 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_959996_1 : decadeWindow 959996 1 0x1000000000000000000000000 := by
  apply singleton_window [96] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 95999696=16636909 := initial_factored_value [(2, 4), (13, 1), (41, 1), (11257, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 95999696 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_959997_1 : decadeWindow 959997 1 0x1000000000000000000000000 := by
  apply singleton_window [96] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 95999796=28349967 := initial_factored_value [(2, 2), (3, 3), (888887, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 95999796 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_959998_1 : decadeWindow 959998 1 0x1000000000000000000000000 := by
  apply singleton_window [96] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 95999896=21520095 := initial_factored_value [(2, 3), (11999987, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 95999896 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_959999_1 : decadeWindow 959999 1 0x1000000000000000000000000 := by
  apply singleton_window [96] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 95999996=32358859 := initial_factored_value [(2, 2), (23999999, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 95999996 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_959990_10 : decadeWindow 959990 10 0x1010000000000000000000000 := by
  have good : decadeWindow 959990 10 0x10000000000000000000000 :=
    verified (q:=10000) (g:=512) (by decide +kernel)
  apply union_window (left:=0x10000000000000000000000) (right:=0x1000000000000000000000000) good
  apply children_window (step:=1) (by decide)
  intro j
  fin_cases j
  · exact w_959990_1
  · exact w_959991_1
  · exact w_959992_1
  · exact w_959993_1
  · exact w_959994_1
  · exact w_959995_1
  · exact w_959996_1
  · exact w_959997_1
  · exact w_959998_1
  · exact w_959999_1

set_option maxRecDepth 100000 in
theorem w_959900_100 : decadeWindow 959900 100 0x1010010000000000000000000 := by
  have good : decadeWindow 959900 100 0x10000000000000000000 :=
    verified (q:=10000) (g:=256) (by decide +kernel)
  apply union_window (left:=0x10000000000000000000) (right:=0x1010000000000000000000000) good
  apply children_window (step:=10) (by decide)
  intro j
  fin_cases j
  · exact w_959900_10
  · exact w_959910_10
  · exact w_959920_10
  · exact w_959930_10
  · exact w_959940_10
  · exact w_959950_10
  · exact w_959960_10
  · exact w_959970_10
  · exact w_959980_10
  · exact w_959990_10

set_option maxRecDepth 100000 in
theorem w_959000_1000 : decadeWindow 959000 1000 0x5111051110111001010010000 := by
  have good : decadeWindow 959000 1000 0x4101041110111001010010000 :=
    verified (q:=5000) (g:=512) (by decide +kernel)
  apply union_window (left:=0x4101041110111001010010000) (right:=0x1010010000000000000000000) good
  apply children_window (step:=100) (by decide)
  intro j
  fin_cases j
  · exact w_959000_100
  · exact w_959100_100
  · exact w_959200_100
  · exact w_959300_100
  · exact w_959400_100
  · exact w_959500_100
  · exact w_959600_100
  · exact w_959700_100
  · exact w_959800_100
  · exact w_959900_100

set_option maxRecDepth 100000 in
theorem w_950000_10000 : decadeWindow 950000 10000 0xfd3f4dd354551505515055110 := by
  have good : decadeWindow 950000 10000 0xac2e48c244440504505045110 :=
    verified (q:=10000) (g:=256) (by decide +kernel)
  apply union_window (left:=0xac2e48c244440504505045110) (right:=0x5111051110111001010010000) good
  apply children_window (step:=1000) (by decide)
  intro j
  fin_cases j
  · exact w_950000_1000
  · exact w_951000_1000
  · exact w_952000_1000
  · exact w_953000_1000
  · exact w_954000_1000
  · exact w_955000_1000
  · exact w_956000_1000
  · exact w_957000_1000
  · exact w_958000_1000
  · exact w_959000_1000

set_option maxRecDepth 100000 in
theorem w_960000_1000 : decadeWindow 960000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_961000_1000 : decadeWindow 961000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_962000_1000 : decadeWindow 962000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_963000_1000 : decadeWindow 963000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_964000_1000 : decadeWindow 964000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_965000_1000 : decadeWindow 965000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_966000_1000 : decadeWindow 966000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_967000_1000 : decadeWindow 967000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_968000_1000 : decadeWindow 968000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_969000_1000 : decadeWindow 969000 1000 0x5010010100000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_960000_10000 : decadeWindow 960000 10000 0xfd3f4dd354551505515055110 := by
  have good : decadeWindow 960000 10000 0xad2f4cd254551505515055110 :=
    verified (q:=10000) (g:=256) (by decide +kernel)
  apply union_window (left:=0xad2f4cd254551505515055110) (right:=0x5010010100000000000000000) good
  apply children_window (step:=1000) (by decide)
  intro j
  fin_cases j
  · exact w_960000_1000
  · exact w_961000_1000
  · exact w_962000_1000
  · exact w_963000_1000
  · exact w_964000_1000
  · exact w_965000_1000
  · exact w_966000_1000
  · exact w_967000_1000
  · exact w_968000_1000
  · exact w_969000_1000

set_option maxRecDepth 100000 in
theorem w_970000_1000 : decadeWindow 970000 1000 0x5111051100501001000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_971000_1000 : decadeWindow 971000 1000 0x5111051100501001000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_972000_1000 : decadeWindow 972000 1000 0x5111051100501001000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_973000_1000 : decadeWindow 973000 1000 0x5111051100501001000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_974000_1000 : decadeWindow 974000 1000 0x5111051100501001000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_975000_1000 : decadeWindow 975000 1000 0x5111051100501001000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_976000_1000 : decadeWindow 976000 1000 0x5111051100501001000000000 := by
  exact verified (q:=10000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_977000_100 : decadeWindow 977000 100 0x1000000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_977100_100 : decadeWindow 977100 100 0x1000000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_977200_100 : decadeWindow 977200 100 0x1000000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_977300_100 : decadeWindow 977300 100 0x1000000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_977400_100 : decadeWindow 977400 100 0x1000000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_977500_100 : decadeWindow 977500 100 0x1000000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_977600_100 : decadeWindow 977600 100 0x1000000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_977700_100 : decadeWindow 977700 100 0x1000000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_977800_100 : decadeWindow 977800 100 0x1000000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_977900_100 : decadeWindow 977900 100 0x1000000000000000000000000 := by
  exact verified (q:=5000) (g:=256) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_977000_1000 : decadeWindow 977000 1000 0x5111051100501001000000000 := by
  have good : decadeWindow 977000 1000 0x4111051100501001000000000 :=
    verified (q:=10000) (g:=512) (by decide +kernel)
  apply union_window (left:=0x4111051100501001000000000) (right:=0x1000000000000000000000000) good
  apply children_window (step:=100) (by decide)
  intro j
  fin_cases j
  · exact w_977000_100
  · exact w_977100_100
  · exact w_977200_100
  · exact w_977300_100
  · exact w_977400_100
  · exact w_977500_100
  · exact w_977600_100
  · exact w_977700_100
  · exact w_977800_100
  · exact w_977900_100

set_option maxRecDepth 100000 in
theorem w_978000_1000 : decadeWindow 978000 1000 0x5111051100501001000000000 := by
  exact verified (q:=10000) (g:=256) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_979000_100 : decadeWindow 979000 100 0x5010010000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_979100_100 : decadeWindow 979100 100 0x5010010000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_979200_100 : decadeWindow 979200 100 0x5010010000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_979300_100 : decadeWindow 979300 100 0x5010010000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_979400_100 : decadeWindow 979400 100 0x5010010000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_979500_100 : decadeWindow 979500 100 0x5010010000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_979600_100 : decadeWindow 979600 100 0x5010010000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_979700_100 : decadeWindow 979700 100 0x5010010000000000000000000 := by
  exact verified (q:=5000) (g:=256) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_979800_100 : decadeWindow 979800 100 0x5010010000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_979900_10 : decadeWindow 979900 10 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_979910_10 : decadeWindow 979910 10 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_979920_10 : decadeWindow 979920 10 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_979930_10 : decadeWindow 979930 10 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_979940_10 : decadeWindow 979940 10 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_979950_10 : decadeWindow 979950 10 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_979960_10 : decadeWindow 979960 10 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_979970_10 : decadeWindow 979970 10 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=256) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_979980_10 : decadeWindow 979980 10 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_979990_1 : decadeWindow 979990 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 97999096=4531471 := initial_factored_value [(2, 3), (13, 1), (83, 1), (11353, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 97999096 < 57453816
    rw [h]; decide
  · have h : digitProductSum 97999098=4342908 := initial_factored_value [(2, 1), (3, 1), (16333183, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 97999098 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_979991_1 : decadeWindow 979991 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 97999196=12347809 := initial_factored_value [(2, 2), (24499799, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 97999196 < 57453816
    rw [h]; decide
  · have h : digitProductSum 97999198=12757894 := initial_factored_value [(2, 1), (11, 1), (1201, 1), (3709, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 97999198 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_979992_1 : decadeWindow 979992 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 97999296=9681546 := initial_factored_value [(2, 6), (3, 1), (127, 1), (4019, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 97999296 < 57453816
    rw [h]; decide
  · have h : digitProductSum 97999298=11652339 := initial_factored_value [(2, 1), (48999649, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 97999298 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_979993_1 : decadeWindow 979993 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 97999396=18282234 := initial_factored_value [(2, 2), (11, 1), (2227259, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 97999396 < 57453816
    rw [h]; decide
  · have h : digitProductSum 97999398=23121635 := initial_factored_value [(2, 1), (3, 2), (7, 1), (709, 1), (1097, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 97999398 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_979994_1 : decadeWindow 979994 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 97999496=17173692 := initial_factored_value [(2, 3), (7, 1), (1749991, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 97999496 < 57453816
    rw [h]; decide
  · have h : digitProductSum 97999498=19105635 := initial_factored_value [(2, 1), (48999749, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 97999498 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_979995_1 : decadeWindow 979995 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 97999596=25955836 := initial_factored_value [(2, 2), (3, 2), (23, 1), (71, 1), (1667, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 97999596 < 57453816
    rw [h]; decide
  · have h : digitProductSum 97999598=29760699 := initial_factored_value [(2, 1), (48999799, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 97999598 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_979996_1 : decadeWindow 979996 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 97999696=21393154 := initial_factored_value [(2, 4), (17, 1), (360293, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 97999696 < 57453816
    rw [h]; decide
  · have h : digitProductSum 97999698=26799996 := initial_factored_value [(2, 1), (3, 1), (16333283, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 97999698 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_979997_1 : decadeWindow 979997 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 97999796=31743165 := initial_factored_value [(2, 2), (19, 1), (647, 1), (1993, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 97999796 < 57453816
    rw [h]; decide
  · have h : digitProductSum 97999798=38565877 := initial_factored_value [(2, 1), (13, 1), (17, 1), (221719, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 97999798 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_979998_1 : decadeWindow 979998 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 97999896=27411750 := initial_factored_value [(2, 3), (3, 1), (101, 1), (40429, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 97999896 < 57453816
    rw [h]; decide
  · have h : digitProductSum 97999898=34012767 := initial_factored_value [(2, 1), (349, 1), (140401, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 97999898 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_979999_1 : decadeWindow 979999 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 97999996=39339726 := initial_factored_value [(2, 2), (193, 1), (126943, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 97999996 < 57453816
    rw [h]; decide
  · have h : digitProductSum 97999998=47058366 := initial_factored_value [(2, 1), (3, 1), (2333, 1), (7001, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 97999998 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_979990_10 : decadeWindow 979990 10 0x5010000000000000000000000 := by
  have good : decadeWindow 979990 10 0x10000000000000000000000 :=
    verified (q:=10000) (g:=512) (by decide +kernel)
  apply union_window (left:=0x10000000000000000000000) (right:=0x5000000000000000000000000) good
  apply children_window (step:=1) (by decide)
  intro j
  fin_cases j
  · exact w_979990_1
  · exact w_979991_1
  · exact w_979992_1
  · exact w_979993_1
  · exact w_979994_1
  · exact w_979995_1
  · exact w_979996_1
  · exact w_979997_1
  · exact w_979998_1
  · exact w_979999_1

set_option maxRecDepth 100000 in
theorem w_979900_100 : decadeWindow 979900 100 0x5010010000000000000000000 := by
  have good : decadeWindow 979900 100 0x10000000000000000000 :=
    verified (q:=10000) (g:=256) (by decide +kernel)
  apply union_window (left:=0x10000000000000000000) (right:=0x5010000000000000000000000) good
  apply children_window (step:=10) (by decide)
  intro j
  fin_cases j
  · exact w_979900_10
  · exact w_979910_10
  · exact w_979920_10
  · exact w_979930_10
  · exact w_979940_10
  · exact w_979950_10
  · exact w_979960_10
  · exact w_979970_10
  · exact w_979980_10
  · exact w_979990_10

set_option maxRecDepth 100000 in
theorem w_979000_1000 : decadeWindow 979000 1000 0x5111051100501001000000000 := by
  have good : decadeWindow 979000 1000 0x101041100501001000000000 :=
    verified (q:=10000) (g:=1024) (by decide +kernel)
  apply union_window (left:=0x101041100501001000000000) (right:=0x5010010000000000000000000) good
  apply children_window (step:=100) (by decide)
  intro j
  fin_cases j
  · exact w_979000_100
  · exact w_979100_100
  · exact w_979200_100
  · exact w_979300_100
  · exact w_979400_100
  · exact w_979500_100
  · exact w_979600_100
  · exact w_979700_100
  · exact w_979800_100
  · exact w_979900_100

set_option maxRecDepth 100000 in
theorem w_970000_10000 : decadeWindow 970000 10000 0xfd3f4dd354551505515055110 := by
  have good : decadeWindow 970000 10000 0xac2e48c254050504515055110 :=
    verified (q:=10000) (g:=256) (by decide +kernel)
  apply union_window (left:=0xac2e48c254050504515055110) (right:=0x5111051100501001000000000) good
  apply children_window (step:=1000) (by decide)
  intro j
  fin_cases j
  · exact w_970000_1000
  · exact w_971000_1000
  · exact w_972000_1000
  · exact w_973000_1000
  · exact w_974000_1000
  · exact w_975000_1000
  · exact w_976000_1000
  · exact w_977000_1000
  · exact w_978000_1000
  · exact w_979000_1000

set_option maxRecDepth 100000 in
theorem w_980000_1000 : decadeWindow 980000 1000 0x5111050100501000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_981000_1000 : decadeWindow 981000 1000 0x5111050100501000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_982000_1000 : decadeWindow 982000 1000 0x5111050100501000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_983000_1000 : decadeWindow 983000 1000 0x5111050100501000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_984000_1000 : decadeWindow 984000 1000 0x5111050100501000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_985000_1000 : decadeWindow 985000 1000 0x5111050100501000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_986000_1000 : decadeWindow 986000 1000 0x5111050100501000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_987000_1000 : decadeWindow 987000 1000 0x5111050100501000000000000 := by
  exact verified (q:=10000) (g:=256) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_988000_1000 : decadeWindow 988000 1000 0x5111050100501000000000000 := by
  exact verified (q:=10000) (g:=256) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_989000_100 : decadeWindow 989000 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_989100_100 : decadeWindow 989100 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_989200_100 : decadeWindow 989200 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_989300_100 : decadeWindow 989300 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_989400_100 : decadeWindow 989400 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_989500_100 : decadeWindow 989500 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_989600_100 : decadeWindow 989600 100 0x5010000000000000000000000 := by
  exact verified (q:=10000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_989700_100 : decadeWindow 989700 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_989800_100 : decadeWindow 989800 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=256) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_989900_10 : decadeWindow 989900 10 0x4010000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_989910_10 : decadeWindow 989910 10 0x4010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_989920_10 : decadeWindow 989920 10 0x4010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_989930_10 : decadeWindow 989930 10 0x4010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_989940_10 : decadeWindow 989940 10 0x4010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_989950_10 : decadeWindow 989950 10 0x4010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_989960_10 : decadeWindow 989960 10 0x4010000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_989970_10 : decadeWindow 989970 10 0x4010000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_989980_10 : decadeWindow 989980 10 0x4010000000000000000000000 := by
  exact verified (q:=5000) (g:=256) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_989990_1 : decadeWindow 989990 1 0x4010000000000000000000000 := by
  apply singleton_window [88, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 98999088=3179568 := initial_factored_value [(2, 4), (3, 1), (709, 1), (2909, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 98999088 < 57453816
    rw [h]; decide
  · have h : digitProductSum 98999098=3047740 := initial_factored_value [(2, 1), (11, 1), (29, 1), (155171, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 98999098 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_989991_1 : decadeWindow 989991 1 0x4010000000000000000000000 := by
  apply singleton_window [88, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 98999188=6350125 := initial_factored_value [(2, 2), (1123, 1), (22039, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 98999188 < 57453816
    rw [h]; decide
  · have h : digitProductSum 98999198=8564321 := initial_factored_value [(2, 1), (37, 1), (197, 1), (6791, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 98999198 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_989992_1 : decadeWindow 989992 1 0x4010000000000000000000000 := by
  apply singleton_window [88, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 98999288=7909767 := initial_factored_value [(2, 3), (1873, 1), (6607, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 98999288 < 57453816
    rw [h]; decide
  · have h : digitProductSum 98999298=11640701 := initial_factored_value [(2, 1), (3, 2), (5499961, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 98999298 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_989993_1 : decadeWindow 989993 1 0x4010000000000000000000000 := by
  apply singleton_window [88, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 98999388=16786152 := initial_factored_value [(2, 2), (3, 3), (29, 1), (73, 1), (433, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 98999388 < 57453816
    rw [h]; decide
  · have h : digitProductSum 98999398=17098338 := initial_factored_value [(2, 1), (17, 1), (181, 1), (16087, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 98999398 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_989994_1 : decadeWindow 989994 1 0x4010000000000000000000000 := by
  apply singleton_window [88, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 98999488=15280892 := initial_factored_value [(2, 6), (7, 1), (137, 1), (1613, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 98999488 < 57453816
    rw [h]; decide
  · have h : digitProductSum 98999498=18072672 := initial_factored_value [(2, 1), (13, 1), (23, 1), (165551, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 98999498 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_989995_1 : decadeWindow 989995 1 0x4010000000000000000000000 := by
  apply singleton_window [88, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 98999588=20806958 := initial_factored_value [(2, 2), (43, 1), (575579, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 98999588 < 57453816
    rw [h]; decide
  · have h : digitProductSum 98999598=26926356 := initial_factored_value [(2, 1), (3, 1), (16499933, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 98999598 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_989996_1 : decadeWindow 989996 1 0x4010000000000000000000000 := by
  apply singleton_window [88, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 98999688=24354746 := initial_factored_value [(2, 3), (3, 1), (1549, 1), (2663, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 98999688 < 57453816
    rw [h]; decide
  · have h : digitProductSum 98999698=26035194 := initial_factored_value [(2, 1), (7, 2), (1010201, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 98999698 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_989997_1 : decadeWindow 989997 1 0x4010000000000000000000000 := by
  apply singleton_window [88, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 98999788=27385163 := initial_factored_value [(2, 2), (1061, 1), (23327, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 98999788 < 57453816
    rw [h]; decide
  · have h : digitProductSum 98999798=34015570 := initial_factored_value [(2, 1), (79, 1), (626581, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 98999798 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_989998_1 : decadeWindow 989998 1 0x4010000000000000000000000 := by
  apply singleton_window [88, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 98999888=28968163 := initial_factored_value [(2, 4), (13, 1), (179, 1), (2659, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 98999888 < 57453816
    rw [h]; decide
  · have h : digitProductSum 98999898=35857310 := initial_factored_value [(2, 1), (3, 1), (587, 1), (28109, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 98999898 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_989999_1 : decadeWindow 989999 1 0x4010000000000000000000000 := by
  apply singleton_window [88, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 98999988=39115082 := initial_factored_value [(2, 2), (3, 1), (31, 1), (266129, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 98999988 < 57453816
    rw [h]; decide
  · have h : digitProductSum 98999998=42519759 := initial_factored_value [(2, 1), (101, 1), (257, 1), (1907, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 98999998 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_989990_10 : decadeWindow 989990 10 0x4010000000000000000000000 := by
  apply children_window (step:=1) (by decide)
  intro j
  fin_cases j
  · exact w_989990_1
  · exact w_989991_1
  · exact w_989992_1
  · exact w_989993_1
  · exact w_989994_1
  · exact w_989995_1
  · exact w_989996_1
  · exact w_989997_1
  · exact w_989998_1
  · exact w_989999_1

set_option maxRecDepth 100000 in
theorem w_989900_100 : decadeWindow 989900 100 0x5010000000000000000000000 := by
  have good : decadeWindow 989900 100 0x1000000000000000000000000 :=
    verified (q:=10000) (g:=512) (by decide +kernel)
  apply union_window (left:=0x1000000000000000000000000) (right:=0x4010000000000000000000000) good
  apply children_window (step:=10) (by decide)
  intro j
  fin_cases j
  · exact w_989900_10
  · exact w_989910_10
  · exact w_989920_10
  · exact w_989930_10
  · exact w_989940_10
  · exact w_989950_10
  · exact w_989960_10
  · exact w_989970_10
  · exact w_989980_10
  · exact w_989990_10

set_option maxRecDepth 100000 in
theorem w_989000_1000 : decadeWindow 989000 1000 0x5111050100501000000000000 := by
  have good : decadeWindow 989000 1000 0x101050100501000000000000 :=
    verified (q:=10000) (g:=1024) (by decide +kernel)
  apply union_window (left:=0x101050100501000000000000) (right:=0x5010000000000000000000000) good
  apply children_window (step:=100) (by decide)
  intro j
  fin_cases j
  · exact w_989000_100
  · exact w_989100_100
  · exact w_989200_100
  · exact w_989300_100
  · exact w_989400_100
  · exact w_989500_100
  · exact w_989600_100
  · exact w_989700_100
  · exact w_989800_100
  · exact w_989900_100

set_option maxRecDepth 100000 in
theorem w_980000_10000 : decadeWindow 980000 10000 0xfd3f4dd354551505515055110 := by
  have good : decadeWindow 980000 10000 0xac2e48d254050505515055110 :=
    verified (q:=10000) (g:=512) (by decide +kernel)
  apply union_window (left:=0xac2e48d254050505515055110) (right:=0x5111050100501000000000000) good
  apply children_window (step:=1000) (by decide)
  intro j
  fin_cases j
  · exact w_980000_1000
  · exact w_981000_1000
  · exact w_982000_1000
  · exact w_983000_1000
  · exact w_984000_1000
  · exact w_985000_1000
  · exact w_986000_1000
  · exact w_987000_1000
  · exact w_988000_1000
  · exact w_989000_1000

set_option maxRecDepth 100000 in
theorem w_990000_1000 : decadeWindow 990000 1000 0xd515051110511001010000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_991000_1000 : decadeWindow 991000 1000 0xd515051110511001010000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_992000_1000 : decadeWindow 992000 1000 0xd515051110511001010000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_993000_1000 : decadeWindow 993000 1000 0xd515051110511001010000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_994000_1000 : decadeWindow 994000 1000 0xd515051110511001010000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_995000_100 : decadeWindow 995000 100 0x1000000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_995100_100 : decadeWindow 995100 100 0x1000000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_995200_100 : decadeWindow 995200 100 0x1000000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_995300_100 : decadeWindow 995300 100 0x1000000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_995400_100 : decadeWindow 995400 100 0x1000000000000000000000000 := by
  exact verified (q:=10000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_995500_100 : decadeWindow 995500 100 0x1000000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_995600_100 : decadeWindow 995600 100 0x1000000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_995700_100 : decadeWindow 995700 100 0x1000000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_995800_100 : decadeWindow 995800 100 0x1000000000000000000000000 := by
  exact verified (q:=10000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_995900_100 : decadeWindow 995900 100 0x1000000000000000000000000 := by
  exact verified (q:=10000) (g:=256) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_995000_1000 : decadeWindow 995000 1000 0xd515051110511001010000000 := by
  have good : decadeWindow 995000 1000 0xc515051110511001010000000 :=
    verified (q:=10000) (g:=512) (by decide +kernel)
  apply union_window (left:=0xc515051110511001010000000) (right:=0x1000000000000000000000000) good
  apply children_window (step:=100) (by decide)
  intro j
  fin_cases j
  · exact w_995000_100
  · exact w_995100_100
  · exact w_995200_100
  · exact w_995300_100
  · exact w_995400_100
  · exact w_995500_100
  · exact w_995600_100
  · exact w_995700_100
  · exact w_995800_100
  · exact w_995900_100

set_option maxRecDepth 100000 in
theorem w_996000_1000 : decadeWindow 996000 1000 0xd515051110511001010000000 := by
  exact verified (q:=5000) (g:=256) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_997000_100 : decadeWindow 997000 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_997100_100 : decadeWindow 997100 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_997200_100 : decadeWindow 997200 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_997300_100 : decadeWindow 997300 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_997400_100 : decadeWindow 997400 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_997500_100 : decadeWindow 997500 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_997600_100 : decadeWindow 997600 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_997700_100 : decadeWindow 997700 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=256) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_997800_100 : decadeWindow 997800 100 0x5010000000000000000000000 := by
  exact verified (q:=10000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_997900_10 : decadeWindow 997900 10 0x5000000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_997910_10 : decadeWindow 997910 10 0x5000000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_997920_10 : decadeWindow 997920 10 0x5000000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_997930_10 : decadeWindow 997930 10 0x5000000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_997940_10 : decadeWindow 997940 10 0x5000000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_997950_10 : decadeWindow 997950 10 0x5000000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_997960_10 : decadeWindow 997960 10 0x5000000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_997970_10 : decadeWindow 997970 10 0x5000000000000000000000000 := by
  exact verified (q:=10000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_997980_10 : decadeWindow 997980 10 0x5000000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_997990_1 : decadeWindow 997990 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 99799096=4400272 := initial_factored_value [(2, 3), (19, 1), (419, 1), (1567, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99799096 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99799098=4310601 := initial_factored_value [(2, 1), (3, 1), (7, 1), (2376169, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99799098 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_997991_1 : decadeWindow 997991 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 99799196=12375276 := initial_factored_value [(2, 2), (7, 1), (3564257, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99799196 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99799198=12755157 := initial_factored_value [(2, 1), (3251, 1), (15349, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99799198 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_997992_1 : decadeWindow 997992 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 99799296=9799127 := initial_factored_value [(2, 8), (3, 1), (199, 1), (653, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99799296 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99799298=11652731 := initial_factored_value [(2, 1), (607, 1), (82207, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99799298 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_997993_1 : decadeWindow 997993 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 99799396=18264373 := initial_factored_value [(2, 2), (24949849, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99799396 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99799398=21444812 := initial_factored_value [(2, 1), (3, 3), (281, 1), (6577, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99799398 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_997994_1 : decadeWindow 997994 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 99799496=15768663 := initial_factored_value [(2, 3), (12474937, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99799496 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99799498=19126954 := initial_factored_value [(2, 1), (29, 1), (139, 1), (12379, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99799498 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_997995_1 : decadeWindow 997995 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 99799596=26357580 := initial_factored_value [(2, 2), (3, 2), (13, 1), (213247, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99799596 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99799598=29760999 := initial_factored_value [(2, 1), (2309, 1), (21611, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99799598 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_997996_1 : decadeWindow 997996 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 99799696=21077717 := initial_factored_value [(2, 4), (2269, 1), (2749, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99799696 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99799698=26691552 := initial_factored_value [(2, 1), (3, 1), (83, 1), (200401, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99799698 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_997997_1 : decadeWindow 997997 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 99799796=31639448 := initial_factored_value [(2, 2), (379, 1), (65831, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99799796 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99799798=38293599 := initial_factored_value [(2, 1), (7, 1), (59, 1), (120823, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99799798 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_997998_1 : decadeWindow 997998 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 99799896=27478845 := initial_factored_value [(2, 3), (3, 1), (7, 1), (594047, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99799896 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99799898=34091186 := initial_factored_value [(2, 1), (11, 1), (23, 1), (197233, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99799898 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_997999_1 : decadeWindow 997999 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 99799996=39435939 := initial_factored_value [(2, 2), (17, 1), (103, 1), (14249, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99799996 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99799998=46915536 := initial_factored_value [(2, 1), (3, 1), (16633333, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99799998 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_997990_10 : decadeWindow 997990 10 0x5000000000000000000000000 := by
  apply children_window (step:=1) (by decide)
  intro j
  fin_cases j
  · exact w_997990_1
  · exact w_997991_1
  · exact w_997992_1
  · exact w_997993_1
  · exact w_997994_1
  · exact w_997995_1
  · exact w_997996_1
  · exact w_997997_1
  · exact w_997998_1
  · exact w_997999_1

set_option maxRecDepth 100000 in
theorem w_997900_100 : decadeWindow 997900 100 0x5010000000000000000000000 := by
  have good : decadeWindow 997900 100 0x10000000000000000000000 :=
    verified (q:=10000) (g:=512) (by decide +kernel)
  apply union_window (left:=0x10000000000000000000000) (right:=0x5000000000000000000000000) good
  apply children_window (step:=10) (by decide)
  intro j
  fin_cases j
  · exact w_997900_10
  · exact w_997910_10
  · exact w_997920_10
  · exact w_997930_10
  · exact w_997940_10
  · exact w_997950_10
  · exact w_997960_10
  · exact w_997970_10
  · exact w_997980_10
  · exact w_997990_10

set_option maxRecDepth 100000 in
theorem w_997000_1000 : decadeWindow 997000 1000 0xd515051110511001010000000 := by
  have good : decadeWindow 997000 1000 0x8505051110511001010000000 :=
    verified (q:=10000) (g:=1024) (by decide +kernel)
  apply union_window (left:=0x8505051110511001010000000) (right:=0x5010000000000000000000000) good
  apply children_window (step:=100) (by decide)
  intro j
  fin_cases j
  · exact w_997000_100
  · exact w_997100_100
  · exact w_997200_100
  · exact w_997300_100
  · exact w_997400_100
  · exact w_997500_100
  · exact w_997600_100
  · exact w_997700_100
  · exact w_997800_100
  · exact w_997900_100

set_option maxRecDepth 100000 in
theorem w_998000_100 : decadeWindow 998000 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_998100_100 : decadeWindow 998100 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_998200_100 : decadeWindow 998200 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_998300_100 : decadeWindow 998300 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_998400_100 : decadeWindow 998400 100 0x5010000000000000000000000 := by
  exact verified (q:=10000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_998500_100 : decadeWindow 998500 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_998600_100 : decadeWindow 998600 100 0x5010000000000000000000000 := by
  exact verified (q:=10000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_998700_100 : decadeWindow 998700 100 0x5010000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_998800_100 : decadeWindow 998800 100 0x5010000000000000000000000 := by
  exact verified (q:=10000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_998900_10 : decadeWindow 998900 10 0x4000000000000000000000000 := by
  exact verified (q:=5000) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_998910_10 : decadeWindow 998910 10 0x4000000000000000000000000 := by
  exact verified (q:=5000) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_998920_10 : decadeWindow 998920 10 0x4000000000000000000000000 := by
  exact verified (q:=10000) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_998930_10 : decadeWindow 998930 10 0x4000000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_998940_10 : decadeWindow 998940 10 0x4000000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_998950_10 : decadeWindow 998950 10 0x4000000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_998960_10 : decadeWindow 998960 10 0x4000000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_998970_10 : decadeWindow 998970 10 0x4000000000000000000000000 := by
  exact verified (q:=10000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_998980_10 : decadeWindow 998980 10 0x4000000000000000000000000 := by
  exact verified (q:=10000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_998990_1 : decadeWindow 998990 1 0x4000000000000000000000000 := by
  apply singleton_window [98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 99899098=2282460 := initial_factored_value [(2, 1), (13, 1), (373, 1), (10301, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99899098 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_998991_1 : decadeWindow 998991 1 0x4000000000000000000000000 := by
  apply singleton_window [98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 99899198=8529539 := initial_factored_value [(2, 1), (7, 1), (1601, 1), (4457, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99899198 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_998992_1 : decadeWindow 998992 1 0x4000000000000000000000000 := by
  apply singleton_window [98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 99899298=11302183 := initial_factored_value [(2, 1), (3, 3), (31, 1), (83, 1), (719, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99899298 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_998993_1 : decadeWindow 998993 1 0x4000000000000000000000000 := by
  apply singleton_window [98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 99899398=17006115 := initial_factored_value [(2, 1), (49949699, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99899398 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_998994_1 : decadeWindow 998994 1 0x4000000000000000000000000 := by
  apply singleton_window [98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 99899498=18107936 := initial_factored_value [(2, 1), (257, 1), (263, 1), (739, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99899498 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_998995_1 : decadeWindow 998995 1 0x4000000000000000000000000 := by
  apply singleton_window [98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 99899598=26034060 := initial_factored_value [(2, 1), (3, 1), (16649933, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99899598 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_998996_1 : decadeWindow 998996 1 0x4000000000000000000000000 := by
  apply singleton_window [98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 99899698=26077491 := initial_factored_value [(2, 1), (41, 1), (71, 1), (17159, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99899698 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_998997_1 : decadeWindow 998997 1 0x4000000000000000000000000 := by
  apply singleton_window [98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 99899798=34020721 := initial_factored_value [(2, 1), (2777, 1), (17987, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99899798 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_998998_1 : decadeWindow 998998 1 0x4000000000000000000000000 := by
  apply singleton_window [98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 99899898=34879721 := initial_factored_value [(2, 1), (3, 1), (7, 1), (2378569, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99899898 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_998999_1 : decadeWindow 998999 1 0x4000000000000000000000000 := by
  apply singleton_window [98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 99899998=42515288 := initial_factored_value [(2, 1), (11, 1), (4540909, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99899998 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_998990_10 : decadeWindow 998990 10 0x4000000000000000000000000 := by
  apply children_window (step:=1) (by decide)
  intro j
  fin_cases j
  · exact w_998990_1
  · exact w_998991_1
  · exact w_998992_1
  · exact w_998993_1
  · exact w_998994_1
  · exact w_998995_1
  · exact w_998996_1
  · exact w_998997_1
  · exact w_998998_1
  · exact w_998999_1

set_option maxRecDepth 100000 in
theorem w_998900_100 : decadeWindow 998900 100 0x5010000000000000000000000 := by
  have good : decadeWindow 998900 100 0x1010000000000000000000000 :=
    verified (q:=10000) (g:=2048) (by decide +kernel)
  apply union_window (left:=0x1010000000000000000000000) (right:=0x4000000000000000000000000) good
  apply children_window (step:=10) (by decide)
  intro j
  fin_cases j
  · exact w_998900_10
  · exact w_998910_10
  · exact w_998920_10
  · exact w_998930_10
  · exact w_998940_10
  · exact w_998950_10
  · exact w_998960_10
  · exact w_998970_10
  · exact w_998980_10
  · exact w_998990_10

set_option maxRecDepth 100000 in
theorem w_998000_1000 : decadeWindow 998000 1000 0xd515051110511001010000000 := by
  have good : decadeWindow 998000 1000 0x8505051110511001010000000 :=
    verified (q:=10000) (g:=256) (by decide +kernel)
  apply union_window (left:=0x8505051110511001010000000) (right:=0x5010000000000000000000000) good
  apply children_window (step:=100) (by decide)
  intro j
  fin_cases j
  · exact w_998000_100
  · exact w_998100_100
  · exact w_998200_100
  · exact w_998300_100
  · exact w_998400_100
  · exact w_998500_100
  · exact w_998600_100
  · exact w_998700_100
  · exact w_998800_100
  · exact w_998900_100

set_option maxRecDepth 100000 in
theorem w_999000_100 : decadeWindow 999000 100 0x5010050100100000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999100_100 : decadeWindow 999100 100 0x5010050100100000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999200_100 : decadeWindow 999200 100 0x5010050100100000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999300_100 : decadeWindow 999300 100 0x5010050100100000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999400_100 : decadeWindow 999400 100 0x5010050100100000000000000 := by
  exact verified (q:=10000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999500_100 : decadeWindow 999500 100 0x5010050100100000000000000 := by
  exact verified (q:=10000) (g:=512) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999600_100 : decadeWindow 999600 100 0x5010050100100000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999700_10 : decadeWindow 999700 10 0x5000000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999710_10 : decadeWindow 999710 10 0x5000000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999720_10 : decadeWindow 999720 10 0x5000000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999730_10 : decadeWindow 999730 10 0x5000000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999740_10 : decadeWindow 999740 10 0x5000000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999750_10 : decadeWindow 999750 10 0x5000000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999760_10 : decadeWindow 999760 10 0x5000000000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999770_10 : decadeWindow 999770 10 0x5000000000000000000000000 := by
  exact verified (q:=10000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999780_10 : decadeWindow 999780 10 0x5000000000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999790_1 : decadeWindow 999790 1 0x4000000000000000000000000 := by
  apply singleton_window [98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 99979098=4275114 := initial_factored_value [(2, 1), (3, 1), (577, 1), (28879, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99979098 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999791_1 : decadeWindow 999791 1 0x4000000000000000000000000 := by
  apply singleton_window [98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 99979198=12754592 := initial_factored_value [(2, 1), (11, 1), (4544509, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99979198 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999792_1 : decadeWindow 999792 1 0x4000000000000000000000000 := by
  apply singleton_window [98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 99979298=11754509 := initial_factored_value [(2, 1), (23, 1), (29, 1), (149, 1), (503, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99979298 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999793_1 : decadeWindow 999793 1 0x4000000000000000000000000 := by
  apply singleton_window [98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 99979398=21325165 := initial_factored_value [(2, 1), (3, 2), (79, 1), (70309, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99979398 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999794_1 : decadeWindow 999794 1 0x4000000000000000000000000 := by
  apply singleton_window [98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 99979498=19105635 := initial_factored_value [(2, 1), (49989749, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99979498 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999795_1 : decadeWindow 999795 1 0x4000000000000000000000000 := by
  apply singleton_window [98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 99979598=29760699 := initial_factored_value [(2, 1), (49989799, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99979598 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999796_1 : decadeWindow 999796 1 0x4000000000000000000000000 := by
  apply singleton_window [98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 99979698=27223447 := initial_factored_value [(2, 1), (3, 1), (7, 3), (13, 1), (37, 1), (101, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99979698 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999797_1 : decadeWindow 999797 1 0x4000000000000000000000000 := by
  apply singleton_window [98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 99979798=38267258 := initial_factored_value [(2, 1), (157, 1), (318407, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99979798 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999798_1 : decadeWindow 999798 1 0x4000000000000000000000000 := by
  apply singleton_window [98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 99979898=34035453 := initial_factored_value [(2, 1), (31, 1), (317, 1), (5087, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99979898 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999799_1 : decadeWindow 999799 1 0x4000000000000000000000000 := by
  apply singleton_window [98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  · have h : digitProductSum 99979998=46863172 := initial_factored_value [(2, 1), (3, 1), (47, 1), (354539, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99979998 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999790_10 : decadeWindow 999790 10 0x5000000000000000000000000 := by
  have good : decadeWindow 999790 10 0x1000000000000000000000000 :=
    verified (q:=10000) (g:=1024) (by decide +kernel)
  apply union_window (left:=0x1000000000000000000000000) (right:=0x4000000000000000000000000) good
  apply children_window (step:=1) (by decide)
  intro j
  fin_cases j
  · exact w_999790_1
  · exact w_999791_1
  · exact w_999792_1
  · exact w_999793_1
  · exact w_999794_1
  · exact w_999795_1
  · exact w_999796_1
  · exact w_999797_1
  · exact w_999798_1
  · exact w_999799_1

set_option maxRecDepth 100000 in
theorem w_999700_100 : decadeWindow 999700 100 0x5010050100100000000000000 := by
  have good : decadeWindow 999700 100 0x10050100100000000000000 :=
    verified (q:=10000) (g:=256) (by decide +kernel)
  apply union_window (left:=0x10050100100000000000000) (right:=0x5000000000000000000000000) good
  apply children_window (step:=10) (by decide)
  intro j
  fin_cases j
  · exact w_999700_10
  · exact w_999710_10
  · exact w_999720_10
  · exact w_999730_10
  · exact w_999740_10
  · exact w_999750_10
  · exact w_999760_10
  · exact w_999770_10
  · exact w_999780_10
  · exact w_999790_10

set_option maxRecDepth 100000 in
theorem w_999800_100 : decadeWindow 999800 100 0x5010050100100000000000000 := by
  exact verified (q:=10000) (g:=512) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999900_10 : decadeWindow 999900 10 0x5010050000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999910_10 : decadeWindow 999910 10 0x5010050000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999920_10 : decadeWindow 999920 10 0x5010050000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999930_10 : decadeWindow 999930 10 0x5010050000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999940_10 : decadeWindow 999940 10 0x5010050000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999950_10 : decadeWindow 999950 10 0x5010050000000000000000000 := by
  exact verified (q:=5000) (g:=256) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999960_10 : decadeWindow 999960 10 0x5010050000000000000000000 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999970_1 : decadeWindow 999970 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 99997096=4160706 := initial_factored_value [(2, 3), (557, 1), (22441, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99997096 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99997098=4356186 := initial_factored_value [(2, 1), (3, 1), (67, 1), (248749, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99997098 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999971_1 : decadeWindow 999971 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 99997196=12003108 := initial_factored_value [(2, 2), (13, 1), (17, 1), (31, 1), (41, 1), (89, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99997196 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99997198=12778654 := initial_factored_value [(2, 1), (7, 1), (569, 1), (12553, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99997198 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999972_1 : decadeWindow 999972 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 99997296=9854595 := initial_factored_value [(2, 4), (3, 1), (7, 1), (359, 1), (829, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99997296 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99997298=11696315 := initial_factored_value [(2, 1), (17, 1), (73, 1), (40289, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99997298 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999973_1 : decadeWindow 999973 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 99997396=18252667 := initial_factored_value [(2, 2), (137, 1), (251, 1), (727, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99997396 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99997398=21318905 := initial_factored_value [(2, 1), (3, 2), (743, 1), (7477, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99997398 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999974_1 : decadeWindow 999974 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 99997496=15853335 := initial_factored_value [(2, 3), (12499687, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99997496 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99997498=19105635 := initial_factored_value [(2, 1), (49998749, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99997498 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999975_1 : decadeWindow 999975 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 99997596=25970573 := initial_factored_value [(2, 2), (3, 2), (167, 1), (16633, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99997596 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99997598=29762979 := initial_factored_value [(2, 1), (2297, 1), (21767, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99997598 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999976_1 : decadeWindow 999976 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 99997696=21197181 := initial_factored_value [(2, 11), (157, 1), (311, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99997696 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99997698=26687664 := initial_factored_value [(2, 1), (3, 1), (23, 1), (724621, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99997698 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999977_1 : decadeWindow 999977 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 99997796=31637149 := initial_factored_value [(2, 2), (24999449, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99997796 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99997798=38269407 := initial_factored_value [(2, 1), (19, 1), (587, 1), (4483, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99997798 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999978_1 : decadeWindow 999978 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 99997896=27411756 := initial_factored_value [(2, 3), (3, 1), (389, 1), (10711, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99997896 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99997898=34331162 := initial_factored_value [(2, 1), (7, 1), (11, 1), (13, 1), (199, 1), (251, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99997898 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999979_1 : decadeWindow 999979 1 0x5000000000000000000000000 := by
  apply singleton_window [96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have h : digitProductSum 99997996=39367043 := initial_factored_value [(2, 2), (7, 1), (797, 1), (4481, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99997996 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99997998=46844537 := initial_factored_value [(2, 1), (3, 1), (457, 1), (36469, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99997998 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999970_10 : decadeWindow 999970 10 0x5010050000000000000000000 := by
  have good : decadeWindow 999970 10 0x10050000000000000000000 :=
    verified (q:=10000) (g:=256) (by decide +kernel)
  apply union_window (left:=0x10050000000000000000000) (right:=0x5000000000000000000000000) good
  apply children_window (step:=1) (by decide)
  intro j
  fin_cases j
  · exact w_999970_1
  · exact w_999971_1
  · exact w_999972_1
  · exact w_999973_1
  · exact w_999974_1
  · exact w_999975_1
  · exact w_999976_1
  · exact w_999977_1
  · exact w_999978_1
  · exact w_999979_1

set_option maxRecDepth 100000 in
theorem w_999980_10 : decadeWindow 999980 10 0x5010050000000000000000000 := by
  exact verified (q:=10000) (g:=512) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_999990_1 : decadeWindow 999990 1 0x5010050000000000000000000 := by
  apply singleton_window [76, 78, 88, 96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : digitProductSum 99999076=5366359 := initial_factored_value [(2, 2), (29, 1), (862061, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999076 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999078=3688932 := initial_factored_value [(2, 1), (3, 1), (23, 1), (724631, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999078 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999088=3204322 := initial_factored_value [(2, 4), (7, 1), (892849, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999088 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999096=5704162 := initial_factored_value [(2, 3), (3, 1), (4166629, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999096 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999098=4723938 := initial_factored_value [(2, 1), (71, 1), (704219, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999098 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999991_1 : decadeWindow 999991 1 0x5010050000000000000000000 := by
  apply singleton_window [76, 78, 88, 96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : digitProductSum 99999176=12674409 := initial_factored_value [(2, 3), (12499897, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999176 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999178=12754587 := initial_factored_value [(2, 1), (49999589, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999178 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999188=11084011 := initial_factored_value [(2, 2), (601, 1), (41597, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999188 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999196=16024879 := initial_factored_value [(2, 2), (11, 1), (73, 1), (163, 1), (191, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999196 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999198=15122348 := initial_factored_value [(2, 1), (3, 4), (13, 1), (103, 1), (461, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999198 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999992_1 : decadeWindow 999992 1 0x5010050000000000000000000 := by
  apply singleton_window [76, 78, 88, 96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : digitProductSum 99999276=9359023 := initial_factored_value [(2, 2), (3, 1), (13, 1), (443, 1), (1447, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999276 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999278=10865019 := initial_factored_value [(2, 1), (49999639, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999278 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999288=10849289 := initial_factored_value [(2, 3), (3, 2), (421, 1), (3299, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999288 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999296=11960861 := initial_factored_value [(2, 6), (659, 1), (2371, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999296 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999298=14179562 := initial_factored_value [(2, 1), (7, 2), (1020401, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999298 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999993_1 : decadeWindow 999993 1 0x5010050000000000000000000 := by
  apply singleton_window [76, 78, 88, 96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : digitProductSum 99999376=18335421 := initial_factored_value [(2, 4), (67, 1), (93283, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999376 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999378=21404088 := initial_factored_value [(2, 1), (3, 2), (419, 1), (13259, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999378 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999388=18312487 := initial_factored_value [(2, 2), (24999847, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999388 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999396=23047596 := initial_factored_value [(2, 2), (3, 2), (7, 2), (83, 1), (683, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999396 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999398=25509171 := initial_factored_value [(2, 1), (49999699, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999398 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999994_1 : decadeWindow 999994 1 0x5010050000000000000000000 := by
  apply singleton_window [76, 78, 88, 96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : digitProductSum 99999476=16849974 := initial_factored_value [(2, 2), (193, 1), (129533, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999476 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999478=18187095 := initial_factored_value [(2, 1), (49999739, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999478 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999488=19089371 := initial_factored_value [(2, 8), (73, 1), (5351, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999488 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999496=20091877 := initial_factored_value [(2, 3), (61, 1), (204917, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999496 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999498=23783880 := initial_factored_value [(2, 1), (3, 1), (16666583, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999498 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999995_1 : decadeWindow 999995 1 0x5010050000000000000000000 := by
  apply singleton_window [76, 78, 88, 96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : digitProductSum 99999576=26811832 := initial_factored_value [(2, 3), (3, 3), (17, 1), (113, 1), (241, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999576 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999578=29828155 := initial_factored_value [(2, 1), (7, 1), (191, 1), (37397, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999578 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999588=29063067 := initial_factored_value [(2, 2), (3, 1), (13, 1), (137, 1), (4679, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999588 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999596=32960895 := initial_factored_value [(2, 2), (43, 1), (581393, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999596 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999598=36147433 := initial_factored_value [(2, 1), (29, 1), (1724131, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999598 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999996_1 : decadeWindow 999996 1 0x5010050000000000000000000 := by
  apply singleton_window [76, 78, 88, 96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : digitProductSum 99999676=20534712 := initial_factored_value [(2, 2), (7, 1), (23, 1), (31, 1), (5009, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999676 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999678=25581262 := initial_factored_value [(2, 1), (3, 1), (17, 1), (37, 1), (26497, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999678 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999688=26291119 := initial_factored_value [(2, 3), (89, 1), (140449, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999688 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999696=26442672 := initial_factored_value [(2, 4), (3, 1), (101, 1), (20627, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999696 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999698=33104368 := initial_factored_value [(2, 1), (19, 1), (521, 1), (5051, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999698 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999997_1 : decadeWindow 999997 1 0x5010050000000000000000000 := by
  apply singleton_window [76, 78, 88, 96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : digitProductSum 99999776=31926798 := initial_factored_value [(2, 5), (401, 1), (7793, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999776 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999778=38282241 := initial_factored_value [(2, 1), (67, 1), (746267, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999778 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999788=35547948 := initial_factored_value [(2, 2), (7, 2), (510203, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999788 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999796=39367706 := initial_factored_value [(2, 2), (13, 1), (1923073, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999796 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999798=46854960 := initial_factored_value [(2, 1), (3, 1), (1811, 1), (9203, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999798 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999998_1 : decadeWindow 999998 1 0x5010050000000000000000000 := by
  apply singleton_window [76, 78, 88, 96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : digitProductSum 99999876=28542798 := initial_factored_value [(2, 2), (3, 1), (8333323, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999876 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999878=32888852 := initial_factored_value [(2, 1), (11, 1), (4545449, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999878 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999888=35615903 := initial_factored_value [(2, 4), (3, 1), (19, 2), (29, 1), (199, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999888 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999896=34863711 := initial_factored_value [(2, 3), (12499987, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999896 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999898=42542819 := initial_factored_value [(2, 1), (101, 1), (131, 1), (3779, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999898 < 57453816
    rw [h]; decide

set_option maxRecDepth 100000 in
theorem w_999999_1 : decadeWindow 999999 1 0x5010050000000000000000000 := by
  apply singleton_window [76, 78, 88, 96, 98] (by decide +kernel)
  intro x hx before
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have h : digitProductSum 99999976=39780732 := initial_factored_value [(2, 3), (53, 1), (235849, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999976 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999978=46924274 := initial_factored_value [(2, 1), (3, 1), (13, 1), (1282051, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999978 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999988=45859540 := initial_factored_value [(2, 2), (11, 1), (2272727, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999988 < 57453816
    rw [h]; decide
  · have h : digitProductSum 99999996=50294844 := initial_factored_value [(2, 2), (3, 1), (1667, 1), (4999, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
    change digitProductSum 99999996 < 57453816
    rw [h]; decide
  · omega

set_option maxRecDepth 100000 in
theorem w_999990_10 : decadeWindow 999990 10 0x5010050000000000000000000 := by
  apply children_window (step:=1) (by decide)
  intro j
  fin_cases j
  · exact w_999990_1
  · exact w_999991_1
  · exact w_999992_1
  · exact w_999993_1
  · exact w_999994_1
  · exact w_999995_1
  · exact w_999996_1
  · exact w_999997_1
  · exact w_999998_1
  · exact w_999999_1

set_option maxRecDepth 100000 in
theorem w_999900_100 : decadeWindow 999900 100 0x5010050100100000000000000 := by
  have good : decadeWindow 999900 100 0x100100000000000000 :=
    verified (q:=10000) (g:=512) (by decide +kernel)
  apply union_window (left:=0x100100000000000000) (right:=0x5010050000000000000000000) good
  apply children_window (step:=10) (by decide)
  intro j
  fin_cases j
  · exact w_999900_10
  · exact w_999910_10
  · exact w_999920_10
  · exact w_999930_10
  · exact w_999940_10
  · exact w_999950_10
  · exact w_999960_10
  · exact w_999970_10
  · exact w_999980_10
  · exact w_999990_10

set_option maxRecDepth 100000 in
theorem w_999000_1000 : decadeWindow 999000 1000 0xd515051110511001010000000 := by
  have good : decadeWindow 999000 1000 0x8505001010411001010000000 :=
    verified (q:=10000) (g:=256) (by decide +kernel)
  apply union_window (left:=0x8505001010411001010000000) (right:=0x5010050100100000000000000) good
  apply children_window (step:=100) (by decide)
  intro j
  fin_cases j
  · exact w_999000_100
  · exact w_999100_100
  · exact w_999200_100
  · exact w_999300_100
  · exact w_999400_100
  · exact w_999500_100
  · exact w_999600_100
  · exact w_999700_100
  · exact w_999800_100
  · exact w_999900_100

set_option maxRecDepth 100000 in
theorem w_990000_10000 : decadeWindow 990000 10000 0xfd3f4dd354551505515055110 := by
  have good : decadeWindow 990000 10000 0x282a48c244040504505055110 :=
    verified (q:=10000) (g:=512) (by decide +kernel)
  apply union_window (left:=0x282a48c244040504505055110) (right:=0xd515051110511001010000000) good
  apply children_window (step:=1000) (by decide)
  intro j
  fin_cases j
  · exact w_990000_1000
  · exact w_991000_1000
  · exact w_992000_1000
  · exact w_993000_1000
  · exact w_994000_1000
  · exact w_995000_1000
  · exact w_996000_1000
  · exact w_997000_1000
  · exact w_998000_1000
  · exact w_999000_1000

set_option maxRecDepth 100000 in
theorem w_100000_100000 : decadeWindow 100000 100000 0xfffffffffffffffffffffffff := by
  exact verified (q:=625) (g:=1) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_200000_100000 : decadeWindow 200000 100000 0xfffffffffffffffffffffffff := by
  exact verified (q:=1250) (g:=1) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_300000_10000 : decadeWindow 300000 10000 0x1010000000000000000000000 := by
  exact verified (q:=1250) (g:=1) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_310000_10000 : decadeWindow 310000 10000 0x1010000000000000000000000 := by
  exact verified (q:=1250) (g:=1) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_320000_10000 : decadeWindow 320000 10000 0x1010000000000000000000000 := by
  exact verified (q:=1250) (g:=1) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_330000_10000 : decadeWindow 330000 10000 0x1010000000000000000000000 := by
  exact verified (q:=2500) (g:=1) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_340000_10000 : decadeWindow 340000 10000 0x1010000000000000000000000 := by
  exact verified (q:=2500) (g:=1) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_350000_10000 : decadeWindow 350000 10000 0x1010000000000000000000000 := by
  exact verified (q:=1250) (g:=2) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_360000_10000 : decadeWindow 360000 10000 0x1010000000000000000000000 := by
  exact verified (q:=2500) (g:=2) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_370000_10000 : decadeWindow 370000 10000 0x1010000000000000000000000 := by
  exact verified (q:=2500) (g:=2) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_380000_10000 : decadeWindow 380000 10000 0x1010000000000000000000000 := by
  exact verified (q:=1250) (g:=4) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_390000_10000 : decadeWindow 390000 10000 0x1010000000000000000000000 := by
  exact verified (q:=2500) (g:=4) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_300000_100000 : decadeWindow 300000 100000 0xfffffffffffffffffffffffff := by
  have good : decadeWindow 300000 100000 0xefeffffffffffffffffffffff :=
    verified (q:=2500) (g:=4) (by decide +kernel)
  apply union_window (left:=0xefeffffffffffffffffffffff) (right:=0x1010000000000000000000000) good
  apply children_window (step:=10000) (by decide)
  intro j
  fin_cases j
  · exact w_300000_10000
  · exact w_310000_10000
  · exact w_320000_10000
  · exact w_330000_10000
  · exact w_340000_10000
  · exact w_350000_10000
  · exact w_360000_10000
  · exact w_370000_10000
  · exact w_380000_10000
  · exact w_390000_10000

set_option maxRecDepth 100000 in
theorem w_400000_10000 : decadeWindow 400000 10000 0x1110010100101000000000000 := by
  exact verified (q:=2500) (g:=2) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_410000_10000 : decadeWindow 410000 10000 0x1110010100101000000000000 := by
  exact verified (q:=2500) (g:=2) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_420000_10000 : decadeWindow 420000 10000 0x1110010100101000000000000 := by
  exact verified (q:=2500) (g:=2) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_430000_10000 : decadeWindow 430000 10000 0x1110010100101000000000000 := by
  exact verified (q:=1250) (g:=4) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_440000_10000 : decadeWindow 440000 10000 0x1110010100101000000000000 := by
  exact verified (q:=2500) (g:=4) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_450000_10000 : decadeWindow 450000 10000 0x1110010100101000000000000 := by
  exact verified (q:=2500) (g:=4) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_460000_10000 : decadeWindow 460000 10000 0x1110010100101000000000000 := by
  exact verified (q:=2500) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_470000_10000 : decadeWindow 470000 10000 0x1110010100101000000000000 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_480000_10000 : decadeWindow 480000 10000 0x1110010100101000000000000 := by
  exact verified (q:=2500) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_490000_10000 : decadeWindow 490000 10000 0x1110010100101000000000000 := by
  exact verified (q:=5000) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_400000_100000 : decadeWindow 400000 100000 0xfffffffffffffffffffffffff := by
  have good : decadeWindow 400000 100000 0xeeeffefeffefeffffffffffff :=
    verified (q:=2500) (g:=8) (by decide +kernel)
  apply union_window (left:=0xeeeffefeffefeffffffffffff) (right:=0x1110010100101000000000000) good
  apply children_window (step:=10000) (by decide)
  intro j
  fin_cases j
  · exact w_400000_10000
  · exact w_410000_10000
  · exact w_420000_10000
  · exact w_430000_10000
  · exact w_440000_10000
  · exact w_450000_10000
  · exact w_460000_10000
  · exact w_470000_10000
  · exact w_480000_10000
  · exact w_490000_10000

set_option maxRecDepth 100000 in
theorem w_500000_10000 : decadeWindow 500000 10000 0x5511051110511101111011110 := by
  exact verified (q:=2500) (g:=4) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_510000_10000 : decadeWindow 510000 10000 0x5511051110511101111011110 := by
  exact verified (q:=2500) (g:=4) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_520000_10000 : decadeWindow 520000 10000 0x5511051110511101111011110 := by
  exact verified (q:=5000) (g:=4) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_530000_10000 : decadeWindow 530000 10000 0x5511051110511101111011110 := by
  exact verified (q:=5000) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_540000_10000 : decadeWindow 540000 10000 0x5511051110511101111011110 := by
  exact verified (q:=2500) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_550000_10000 : decadeWindow 550000 10000 0x5511051110511101111011110 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_560000_10000 : decadeWindow 560000 10000 0x5511051110511101111011110 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_570000_10000 : decadeWindow 570000 10000 0x5511051110511101111011110 := by
  exact verified (q:=2500) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_580000_10000 : decadeWindow 580000 10000 0x5511051110511101111011110 := by
  exact verified (q:=2500) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_590000_1000 : decadeWindow 590000 1000 0x1010010000000000000000000 := by
  exact verified (q:=2500) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_591000_1000 : decadeWindow 591000 1000 0x1010010000000000000000000 := by
  exact verified (q:=2500) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_592000_1000 : decadeWindow 592000 1000 0x1010010000000000000000000 := by
  exact verified (q:=2500) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_593000_1000 : decadeWindow 593000 1000 0x1010010000000000000000000 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_594000_1000 : decadeWindow 594000 1000 0x1010010000000000000000000 := by
  exact verified (q:=2500) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_595000_1000 : decadeWindow 595000 1000 0x1010010000000000000000000 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_596000_1000 : decadeWindow 596000 1000 0x1010010000000000000000000 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_597000_1000 : decadeWindow 597000 1000 0x1010010000000000000000000 := by
  exact verified (q:=2500) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_598000_1000 : decadeWindow 598000 1000 0x1010010000000000000000000 := by
  exact verified (q:=2500) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_599000_1000 : decadeWindow 599000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_590000_10000 : decadeWindow 590000 10000 0x5511051110511101111011110 := by
  have good : decadeWindow 590000 10000 0x4501041110511101111011110 :=
    verified (q:=5000) (g:=64) (by decide +kernel)
  apply union_window (left:=0x4501041110511101111011110) (right:=0x1010010000000000000000000) good
  apply children_window (step:=1000) (by decide)
  intro j
  fin_cases j
  · exact w_590000_1000
  · exact w_591000_1000
  · exact w_592000_1000
  · exact w_593000_1000
  · exact w_594000_1000
  · exact w_595000_1000
  · exact w_596000_1000
  · exact w_597000_1000
  · exact w_598000_1000
  · exact w_599000_1000

set_option maxRecDepth 100000 in
theorem w_500000_100000 : decadeWindow 500000 100000 0xfffffffffffffffffffffffff := by
  have good : decadeWindow 500000 100000 0xaaeefaeeefaeeefeeeefeeeef :=
    verified (q:=5000) (g:=8) (by decide +kernel)
  apply union_window (left:=0xaaeefaeeefaeeefeeeefeeeef) (right:=0x5511051110511101111011110) good
  apply children_window (step:=10000) (by decide)
  intro j
  fin_cases j
  · exact w_500000_10000
  · exact w_510000_10000
  · exact w_520000_10000
  · exact w_530000_10000
  · exact w_540000_10000
  · exact w_550000_10000
  · exact w_560000_10000
  · exact w_570000_10000
  · exact w_580000_10000
  · exact w_590000_10000

set_option maxRecDepth 100000 in
theorem w_600000_10000 : decadeWindow 600000 10000 0x5115051110511101111011110 := by
  exact verified (q:=2500) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_610000_10000 : decadeWindow 610000 10000 0x5115051110511101111011110 := by
  exact verified (q:=2500) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_620000_10000 : decadeWindow 620000 10000 0x5115051110511101111011110 := by
  exact verified (q:=5000) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_630000_10000 : decadeWindow 630000 10000 0x5115051110511101111011110 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_640000_10000 : decadeWindow 640000 10000 0x5115051110511101111011110 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_650000_10000 : decadeWindow 650000 10000 0x5115051110511101111011110 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_660000_10000 : decadeWindow 660000 10000 0x5115051110511101111011110 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_670000_10000 : decadeWindow 670000 10000 0x5115051110511101111011110 := by
  exact verified (q:=5000) (g:=128) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_680000_1000 : decadeWindow 680000 1000 0x10000000000000000000000 := by
  exact verified (q:=2500) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_681000_1000 : decadeWindow 681000 1000 0x10000000000000000000000 := by
  exact verified (q:=2500) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_682000_1000 : decadeWindow 682000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_683000_1000 : decadeWindow 683000 1000 0x10000000000000000000000 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_684000_1000 : decadeWindow 684000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_685000_1000 : decadeWindow 685000 1000 0x10000000000000000000000 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_686000_1000 : decadeWindow 686000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_687000_1000 : decadeWindow 687000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_688000_1000 : decadeWindow 688000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_689000_1000 : decadeWindow 689000 1000 0x10000000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_680000_10000 : decadeWindow 680000 10000 0x5115051110511101111011110 := by
  have good : decadeWindow 680000 10000 0x5105051110511101111011110 :=
    verified (q:=5000) (g:=64) (by decide +kernel)
  apply union_window (left:=0x5105051110511101111011110) (right:=0x10000000000000000000000) good
  apply children_window (step:=1000) (by decide)
  intro j
  fin_cases j
  · exact w_680000_1000
  · exact w_681000_1000
  · exact w_682000_1000
  · exact w_683000_1000
  · exact w_684000_1000
  · exact w_685000_1000
  · exact w_686000_1000
  · exact w_687000_1000
  · exact w_688000_1000
  · exact w_689000_1000

set_option maxRecDepth 100000 in
theorem w_690000_1000 : decadeWindow 690000 1000 0x1010010000000000000000000 := by
  exact verified (q:=2500) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_691000_1000 : decadeWindow 691000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=8) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_692000_1000 : decadeWindow 692000 1000 0x1010010000000000000000000 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_693000_1000 : decadeWindow 693000 1000 0x1010010000000000000000000 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_694000_1000 : decadeWindow 694000 1000 0x1010010000000000000000000 := by
  exact verified (q:=2500) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_695000_1000 : decadeWindow 695000 1000 0x1010010000000000000000000 := by
  exact verified (q:=2500) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_696000_1000 : decadeWindow 696000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=16) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_697000_1000 : decadeWindow 697000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_698000_1000 : decadeWindow 698000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=32) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_699000_1000 : decadeWindow 699000 1000 0x1010010000000000000000000 := by
  exact verified (q:=5000) (g:=64) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem w_690000_10000 : decadeWindow 690000 10000 0x5115051110511101111011110 := by
  have good : decadeWindow 690000 10000 0x4105041110511101111011110 :=
    verified (q:=5000) (g:=128) (by decide +kernel)
  apply union_window (left:=0x4105041110511101111011110) (right:=0x1010010000000000000000000) good
  apply children_window (step:=1000) (by decide)
  intro j
  fin_cases j
  · exact w_690000_1000
  · exact w_691000_1000
  · exact w_692000_1000
  · exact w_693000_1000
  · exact w_694000_1000
  · exact w_695000_1000
  · exact w_696000_1000
  · exact w_697000_1000
  · exact w_698000_1000
  · exact w_699000_1000

set_option maxRecDepth 100000 in
theorem w_600000_100000 : decadeWindow 600000 100000 0xfffffffffffffffffffffffff := by
  have good : decadeWindow 600000 100000 0xaeeafaeeefaeeefeeeefeeeef :=
    verified (q:=5000) (g:=16) (by decide +kernel)
  apply union_window (left:=0xaeeafaeeefaeeefeeeefeeeef) (right:=0x5115051110511101111011110) good
  apply children_window (step:=10000) (by decide)
  intro j
  fin_cases j
  · exact w_600000_10000
  · exact w_610000_10000
  · exact w_620000_10000
  · exact w_630000_10000
  · exact w_640000_10000
  · exact w_650000_10000
  · exact w_660000_10000
  · exact w_670000_10000
  · exact w_680000_10000
  · exact w_690000_10000

set_option maxRecDepth 100000 in
theorem w_700000_100000 : decadeWindow 700000 100000 0xfffffffffffffffffffffffff := by
  have good : decadeWindow 700000 100000 0xaaeafaaeafaeeafaeeefeeeef :=
    verified (q:=5000) (g:=32) (by decide +kernel)
  apply union_window (left:=0xaaeafaaeafaeeafaeeefeeeef) (right:=0x5515055150511505111011110) good
  apply children_window (step:=10000) (by decide)
  intro j
  fin_cases j
  · exact w_700000_10000
  · exact w_710000_10000
  · exact w_720000_10000
  · exact w_730000_10000
  · exact w_740000_10000
  · exact w_750000_10000
  · exact w_760000_10000
  · exact w_770000_10000
  · exact w_780000_10000
  · exact w_790000_10000

set_option maxRecDepth 100000 in
theorem w_800000_100000 : decadeWindow 800000 100000 0xfffffffffffffffffffffffff := by
  have good : decadeWindow 800000 100000 0x2c8b22e2faaeafaaeefeeeef :=
    verified (q:=10000) (g:=64) (by decide +kernel)
  apply union_window (left:=0x2c8b22e2faaeafaaeefeeeef) (right:=0xfd374dd1d0551505511011110) good
  apply children_window (step:=10000) (by decide)
  intro j
  fin_cases j
  · exact w_800000_10000
  · exact w_810000_10000
  · exact w_820000_10000
  · exact w_830000_10000
  · exact w_840000_10000
  · exact w_850000_10000
  · exact w_860000_10000
  · exact w_870000_10000
  · exact w_880000_10000
  · exact w_890000_10000

set_option maxRecDepth 100000 in
theorem w_900000_100000 : decadeWindow 900000 100000 0xfffffffffffffffffffffffff := by
  have good : decadeWindow 900000 100000 0x2c0b22cabaaeafaaeafaaeef :=
    verified (q:=10000) (g:=128) (by decide +kernel)
  apply union_window (left:=0x2c0b22cabaaeafaaeafaaeef) (right:=0xfd3f4dd354551505515055110) good
  apply children_window (step:=10000) (by decide)
  intro j
  fin_cases j
  · exact w_900000_10000
  · exact w_910000_10000
  · exact w_920000_10000
  · exact w_930000_10000
  · exact w_940000_10000
  · exact w_950000_10000
  · exact w_960000_10000
  · exact w_970000_10000
  · exact w_980000_10000
  · exact w_990000_10000

theorem record : recordAt 99999998 := by
  have val : digitProductSum 99999998=57453816 := initial_factored_value [(2, 1), (7, 1), (23, 1), (310559, 1)] (by decide +kernel)
      (by norm_num [goodFactors,factorValue]) (by decide +kernel)
  refine ⟨by decide, ?_⟩
  intro n np before
  rw [val]
  by_cases small : n<10000000
  · exact (earlier_decade_sum (K:=8) (by decide) small).trans_lt (by decide)
  · have bits : (List.range 100).all (fun x => (0xfffffffffffffffffffffffff:ℕ).testBit x)=true := by decide +kernel
    have bit:=List.all_eq_true.mp bits (n%100) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have lead : 1≤n/10000000 := by omega
    have last : n/10000000≤9 := by omega
    interval_cases h : n/10000000
    · exact w_100000_100000 n np (by omega) before (by omega) (by omega) bit
    · exact w_200000_100000 n np (by omega) before (by omega) (by omega) bit
    · exact w_300000_100000 n np (by omega) before (by omega) (by omega) bit
    · exact w_400000_100000 n np (by omega) before (by omega) (by omega) bit
    · exact w_500000_100000 n np (by omega) before (by omega) (by omega) bit
    · exact w_600000_100000 n np (by omega) before (by omega) (by omega) bit
    · exact w_700000_100000 n np (by omega) before (by omega) (by omega) bit
    · exact w_800000_100000 n np (by omega) before (by omega) (by omega) bit
    · exact w_900000_100000 n np (by omega) before (by omega) (by omega) bit

end RecordDigitBound.SmallWindow.K8D2

theorem OMA.solution : OMA.R_oeis_a093811_R1_H3_R1_H1_R1.H2 := RecordDigitBound.SmallWindow.K8D2.record
