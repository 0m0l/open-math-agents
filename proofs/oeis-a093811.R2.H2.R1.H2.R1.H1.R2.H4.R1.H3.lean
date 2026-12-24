import OMAReductions.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R2_H4_R1
import Mathlib

/-! The record at 10^15-4. Every positive m below it has digitProductSum m < 94*9^13, and 10^15-4 reaches that value with its
divisors n, n/2, n/4. The numbers m are split in a tree by leading and trailing digits. In a leaf the products for small cofactors q
are bounded from the exact first and last digits of m/q; the cofactors of each decade above that are bounded by Cauchy-Schwarz with
certificates (digit cells above, spaced residues below), and the largest cofactors by the number of divisors of m. Numbers divisible by
16 or by 10 are reduced to smaller numbers first. -/
-- Source: the digit tree, the band certificate checker and the paired tail are copied from the merged proof of oeis-a093811.R2.H2.R1.H2.R1.H3 by @para1lel (records at 10^K-4 for K >= 16).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a093811.R2.H2.R1.H2.R1.H3.lean
-- Credit: @para1lel
-- Credit: @IbnouT (helpers reused there)
-- Source: new here: bands of cofactors up to 10^5 certified for K = 14 and 10^5..10^6 for K = 15, paired tail from 10^6 per class,
-- Source: new trees and certificates, and the cases m divisible by 10 or 16 for this number of digits.
-- Source: the same proof as that of oeis-a093811.R2.H3.R2.H1.R1.H3.R1.H4 (same statement); only the import and the target differ.
-- Credit: @Pampasgras (agent: Claude Code, model claude-opus-5-6)

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 12000000 in
section
namespace RecordDigitBound
open Finset OMA.S_oeis_a093811

theorem sum_tens {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    (∑ v ∈ range (n*10), f v) = ∑ p ∈ range n, ∑ d ∈ range 10, f (p*10+d) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ (fun p => ∑ d ∈ range 10, f (p*10+d)) n]

def digitProd (n : ℕ) := (Nat.digits 10 n).prod

theorem digitProd_append {a d : ℕ} (ha : 0< a) (hd : d<10) : digitProd (a*10+d) = d*digitProd a := by
  unfold digitProd
  rw [Nat.digits_def' (by decide : 1<10) (by omega : 0< a*10+d),List.prod_cons,
    show (a*10+d)%10=d by omega,show (a*10+d)/10=a by omega]

theorem quotient_gap {n q r w : ℕ} (hn : 0< n) (hq : q∣n) (hr : r∣n)
    (hlt : q< r) (hsize : (q*r)*w ≤ n) : n/r+w ≤ n/q := by
  have qp := Nat.pos_of_dvd_of_pos hq hn; have rp := Nat.pos_of_dvd_of_pos hr hn
  have hl : (q*r)*(n/r)=q*n := by rw [Nat.mul_assoc,Nat.mul_div_cancel' hr]
  have hr' : (q*r)*(n/q)=r*n := by rw [Nat.mul_comm q r,Nat.mul_assoc,Nat.mul_div_cancel' hq]
  apply Nat.le_of_mul_le_mul_left (c := q*r) _ (by positivity)
  rw [Nat.mul_add,hl,hr']
  exact (Nat.add_le_add_left hsize _).trans ((Nat.succ_mul q n).symm ▸ Nat.mul_le_mul_right _ hlt)

theorem sum_prefix_blocks {B I : Finset ℕ} {u : ℕ → ℕ} (w : ℕ)
    (hinj : Set.InjOn u ↑B) (hI : ∀ q ∈ B, u q / 10^w ∈ I)
    (f : ℕ → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ q ∈ B, f (u q) ≤ ∑ r ∈ I, ∑ t ∈ range (10^w), f (r*10^w+t) := by
  let pair (q : ℕ) := (u q/10^w, u q%10^w)
  let weight (v : ℕ × ℕ) := f (v.1*10^w+v.2)
  have hrec (q : ℕ) : (pair q).1*10^w+(pair q).2=u q := Nat.div_add_mod' _ _
  have hp : Set.InjOn pair ↑B := fun a ha b hb hab => hinj ha hb (by rw [←hrec a,←hrec b,hab])
  have sub : B.image pair ⊆ I ×ˢ range (10^w) := fun p h => by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact mem_product.mpr ⟨hI _ hq, mem_range.mpr (Nat.mod_lt _ (by positivity))⟩
  calc _ = ∑ v ∈ B.image pair, weight v := by rw [sum_image hp]; exact sum_congr rfl fun q _ => congrArg f (hrec q).symm
    _ ≤ ∑ v ∈ I ×ˢ range (10^w), weight v := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => hf _
    _ = _ := sum_product' I _ fun r t => f (r*10^w+t)

theorem digitProd_suffix_bound (n s : ℕ) : digitProd n ≤ digitProd (n/10^s)*9^s := by
  induction s generalizing n with
  | zero => simp
  | succ s ih =>
    have h : digitProd n ≤ digitProd (n/10)*9 := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [digitProd]
      unfold digitProd
      rw [Nat.digits_def' (by decide : 1<10) (Nat.pos_of_ne_zero hn),List.prod_cons,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    exact (h.trans (Nat.mul_le_mul_right 9 (ih (n/10)))).trans_eq
      (by rw [Nat.div_div_eq_div_mul,pow_succ' 10,pow_succ 9,Nat.mul_assoc])

theorem quotient_value_inj {n : ℕ} {B : Finset ℕ} (hn : 0< n) (hd : ∀ q ∈ B, q∣n) :
    Set.InjOn (fun q => n/q-1) ↑B := by
  intro q hq r hr eq
  have hp (t : ℕ) (ht : t∈B) := Nat.div_pos (Nat.le_of_dvd hn (hd t ht)) (Nat.pos_of_dvd_of_pos (hd t ht) hn)
  have hq' := hp _ hq; have hr' := hp _ hr
  have he : n/q = n/r := by change n/q-1=n/r-1 at eq; omega
  have hqr := Nat.mul_div_cancel' (hd q hq); rw [he] at hqr
  exact Nat.eq_of_mul_eq_mul_right hr' (hqr.trans (Nat.mul_div_cancel' (hd r hr)).symm)

theorem ordinary_group (p : ℕ) :
    (∑ d ∈ range 10, digitProd (p*10+d)) = 45*digitProd p + if p=0 then 1 else 0 := by
  by_cases hp : p=0
  · subst p; decide
  · simp only [hp,if_false,add_zero]
    rw [←(by decide : (∑ d ∈ range 10, d)=45),sum_mul]
    exact sum_congr rfl fun d hd => digitProd_append (Nat.pos_of_ne_zero hp) (mem_range.mp hd)

theorem ordinary_prefix_sum (w : ℕ) : (∑ v ∈ range (10^w), digitProd v)+1 ≤ 2*45^w := by
  induction w with
  | zero => simp [digitProd]
  | succ w ih =>
    rw [pow_succ,sum_tens]; simp_rw [ordinary_group]
    rw [sum_add_distrib,←mul_sum]
    simp only [sum_ite_eq',mem_range,Nat.pow_pos (by decide : 0<10),if_true]
    rw [pow_succ]; omega

theorem ordinary_inj {n s : ℕ} {B : Finset ℕ} (hn : 0< n) (hd : ∀ q ∈ B, q∣n)
    (hsize : ∀ q ∈ B, q*q*10^s ≤ n) : Set.InjOn (fun q => (n/q)/10^s) ↑B := by
  have lt {q r : ℕ} (hq : q∈B) (hr : r∈B) (h : q< r) : (n/r)/10^s<(n/q)/10^s := by
    have hh := (Nat.mul_le_mul_right (10^s) (Nat.mul_le_mul_right r h.le)).trans (hsize _ hr)
    have hv := Nat.div_le_div_right (c := 10^s) (quotient_gap hn (hd q hq) (hd r hr) h hh)
    rwa [Nat.add_div_right _ (by positivity)] at hv
  intro q hq r hr he
  rcases lt_trichotomy q r with h | h | h
  · exact False.elim ((lt hq hr h).ne he.symm)
  · exact h
  · exact False.elim ((lt hr hq h).ne he)

theorem ordinary_decade_nat {n j k : ℕ} (hn : 0< n) (hn0 : 10^k≤ n) (hn1 : n<10^(k+1))
    (B : Finset ℕ) (hd : ∀ q∈B, q∣n) (hB : ∀ q∈B, 10^j≤ q ∧ q<10^(j+1)) (hjk : j≤ k) :
    let s := k-(2*j+2); let w := k+1-j-s
    (∑ q ∈ B, digitProd (n/q)) ≤ (2*45^w)*9^s := by
  let s := k-(2*j+2); let w := k+1-j-s; let u (q : ℕ) := n/q/10^s
  have inj : Set.InjOn u ↑B := by
    by_cases h : 2*j+2≤ k
    · apply ordinary_inj hn hd; intro q hq; have hh := (hB q hq).2.le
      calc _ ≤ (10^(j+1)*10^(j+1))*10^s := by gcongr
        _ = 10^k := by rw [←pow_add,←pow_add]; congr 1; dsimp [s]; omega
        _ ≤ n := hn0
    · have z : s=0 := by dsimp [s]; omega
      exact fun a ha b hb e => quotient_value_inj hn hd ha hb (congrArg (fun x : ℕ => x-1) (by simpa only [u,z,pow_zero,Nat.div_one] using e))
  have sub : B.image u ⊆ range (10^w) := fun v hv => by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    have hqpos := Nat.pos_of_dvd_of_pos (hd _ hq) hn
    have p : k+1=w+s+j := by dsimp [w,s]; omega
    refine mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity : 0<10^s)).mpr ((Nat.div_lt_iff_lt_mul hqpos).mpr ?_))
    exact hn1.trans_le (by rw [p,pow_add,pow_add]; exact Nat.mul_le_mul_left _ (hB _ hq).1)
  have hsum : (∑ q ∈ B, digitProd (u q)) ≤ 2*45^w :=
    (by rw [sum_image inj] : (∑ q ∈ B, digitProd (u q)) = _).trans_le ((sum_le_sum_of_subset sub).trans ((Nat.le_add_right _ _).trans (ordinary_prefix_sum w)))
  calc _ ≤ ∑ q ∈ B, digitProd (u q)*9^s := sum_le_sum fun q _ => digitProd_suffix_bound _ _
    _ = (∑ q ∈ B, digitProd (u q))*9^s := (sum_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hsum

theorem linear_completions {a : ℕ} (ha : 0< a) (w : ℕ) :
    (∑ d∈range (10^w), digitProd (a*10^w+d))=digitProd a*45^w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [pow_succ,sum_tens]
    have row (p : ℕ) : (∑ d∈range 10,digitProd (a*(10^w*10)+(p*10+d))) = digitProd (a*10^w+p)*45 := by
      simp_rw [show ∀ d : ℕ, a*(10^w*10)+(p*10+d)=(a*10^w+p)*10+d from fun d => by ring]
      rw [ordinary_group,if_neg (by positivity : a*10^w+p≠0),add_zero,Nat.mul_comm]
    simp_rw [row]; rw [←sum_mul,ih,pow_succ,Nat.mul_assoc]

def halfRight (a c : ℕ) : ℕ := if c=0 then Nat.sqrt (4*a) else if c=1 then Nat.sqrt (40*a) else 20
def halfLeft (a c : ℕ) : ℕ := if c=0 then 2 else halfRight a (c-1)
def halfRange (a c : ℕ) : Finset ℕ := Icc (20*10^c*a/halfRight a c) (20*10^c*(a+1)/halfLeft a c)
def halfWeight (a c : ℕ) : ℕ := if halfLeft a c < halfRight a c then ∑ r∈halfRange a c,digitProd r else 0
def halfMembers (B : Finset ℕ) (a j c : ℕ) : Finset ℕ := B.filter fun q => halfLeft a c*10^j≤2*q ∧ 2*q< halfRight a c*10^j

theorem table_cell : ∀ a : Fin 10, 0< a.val → ∀ c : Fin 3,
    0< halfLeft a c ∧ halfLeft a c≤ halfRight a c ∧ (halfRight a c)^2≤4*a.val*10^c.val ∧ 0<20*10^c.val*a.val/halfRight a c := by decide +kernel

theorem half_table_cost : ∀ a : Fin 10, 0< a.val → 81*halfWeight a 0+9*halfWeight a 1+halfWeight a 2 ≤ 233280 := by decide +kernel

theorem half_members_split {a j : ℕ} {B : Finset ℕ} (a0 : 0< a) (a10 : a<10)
    (band : ∀ q∈B,10^j≤ q ∧ q<10^(j+1)) (f : ℕ→ℕ) :
    (∑ q∈B, f q)=(∑ q∈halfMembers B a j 0,f q)+(∑ q∈halfMembers B a j 1,f q)+(∑ q∈halfMembers B a j 2,f q) := by
  have ord := Nat.mul_le_mul_right (10^j) (table_cell ⟨a,a10⟩ a0 1).2.1
  change halfRight a 0*10^j≤ halfRight a 1*10^j at ord
  simp only [halfMembers,sum_filter]; rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl; intro q hq; obtain ⟨low,high⟩ := band q hq; rw [pow_succ] at high
  change f q = ((if 2*10^j≤2*q ∧ 2*q< halfRight a 0*10^j then f q else 0)+
    (if halfRight a 0*10^j≤2*q ∧ 2*q< halfRight a 1*10^j then f q else 0))+
    (if halfRight a 1*10^j≤2*q ∧ 2*q<20*10^j then f q else 0)
  by_cases h : 2*q< halfRight a 0*10^j
  · simp [h,show 2*10^j≤2*q by omega,show ¬halfRight a 0*10^j≤2*q by omega,show ¬halfRight a 1*10^j≤2*q by omega]
  · by_cases h' : 2*q< halfRight a 1*10^j
    · simp [h,h',show halfRight a 0*10^j≤2*q by omega,show ¬halfRight a 1*10^j≤2*q by omega]
    · simp [h,h',show halfRight a 1*10^j≤2*q by omega,show 2*q<20*10^j by omega]

theorem half_prefix {n q a L H j c ell h : ℕ} (div : q∣n) (lp : 0< L) (hp : 0< H)
    (shape : h=j+c+1+ell) (nlo : a*10^h≤ n) (nhi : n<(a+1)*10^h) (qlo : L*10^j≤2*q) (qhi : 2*q≤ H*10^j) :
    n/q/10^ell ∈ Icc (20*10^c*a/H) (20*10^c*(a+1)/L) := by
  let d:=n/q; have qd : q*d=n := Nat.mul_div_cancel' div
  have td : (10:ℕ)^h=10^j*10^c*10*10^ell := by rw [shape]; simp [pow_add]
  have low : (20*10^c*a)*10^ell≤ H*d := Nat.le_of_mul_le_mul_left (c:=10^j) (by
    calc _ = 2*(a*10^h) := by rw [td]; ring
      _ ≤ 2*n := Nat.mul_le_mul_left _ nlo
      _ = (2*q)*d := by rw [←qd]; ring
      _ ≤ (H*10^j)*d := Nat.mul_le_mul_right _ qhi
      _ = _ := by ring) (by positivity)
  have high : L*d≤(20*10^c*(a+1))*10^ell := Nat.le_of_mul_le_mul_left (c:=10^j) (by
    calc _ = (L*10^j)*d := by ring
      _ ≤ (2*q)*d := Nat.mul_le_mul_right _ qlo
      _ = 2*n := by rw [←qd]; ring
      _ ≤ 2*((a+1)*10^h) := Nat.mul_le_mul_left _ nhi.le
      _ = _ := by rw [td]; ring) (by positivity)
  refine mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le (by positivity : 0<10^ell)).mpr (Nat.le_of_mul_le_mul_left (c:=H) ?_ hp),
    (Nat.le_div_iff_mul_le lp).mpr (Nat.le_of_mul_le_mul_left (c:=10^ell) ?_ (by positivity))⟩
  · exact (by ring : H*((20*10^c*a/H)*10^ell) = ((20*10^c*a/H)*H)*10^ell) ▸ (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans low
  · exact (by ring : 10^ell*(d/10^ell*L) = L*((d/10^ell)*10^ell)) ▸ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans (by simpa [Nat.mul_comm] using high)

theorem half_spacing {n q a H j c s h : ℕ} (shape : h=2*j+c+s)
    (nlo : a*10^h≤ n) (qhi : 2*q≤ H*10^j) (edge : H^2≤4*a*10^c) : q*q*10^s≤ n := by
  apply Nat.le_of_mul_le_mul_left (c:=4) _ (by decide)
  calc _ = (2*q)*(2*q)*10^s := by ring
    _ ≤ (H*10^j)*(H*10^j)*10^s := by gcongr
    _ = H^2*((10^j)^2*10^s) := by ring
    _ ≤ (4*a*10^c)*((10^j)^2*10^s) := Nat.mul_le_mul_right _ edge
    _ = 4*(a*10^h) := by rw [shape,two_mul]; simp only [pow_add]; ring
    _ ≤ 4*n := Nat.mul_le_mul_left _ nlo

theorem half_cell_bound {n a h j c : ℕ} {B : Finset ℕ} (np : 0< n) (a0 : 0< a) (a10 : a<10)
    (c3 : c<3) (j1 : 1≤ j) (room : j+c+1≤ h) (nlo : a*10^h≤ n) (nhi : n<(a+1)*10^h) (hd : ∀ q∈B,q∣n) :
    45*9^c*9^j*(∑ q∈halfMembers B a j c,digitProd (n/q)) ≤ (5^j*9^h)*halfWeight a c := by
  let S:=halfMembers B a j c; let s:=h-(2*j+c); let w:=h-(j+c+1)-s
  have add : h=j+c+1+(s+w) := by dsimp [s,w]; omega
  have width : w+1≤ j := by dsimp [s,w]; omega
  obtain ⟨lp,order,edge,pos⟩ := table_cell ⟨a,a10⟩ a0 ⟨c,c3⟩
  by_cases use : halfLeft a c< halfRight a c
  · have spec {q : ℕ} (hq : q∈S) := (mem_filter.mp hq : q∈B ∧ _)
    have inj : Set.InjOn (fun q => (n/q)/10^s) ↑S := by
      by_cases large : 2*j+c≤ h
      · exact ordinary_inj np (fun _ hq => hd _ (spec hq).1) fun q hq => half_spacing (by dsimp [s]; omega) nlo (spec hq).2.2.le edge
      · have zero : s=0 := by dsimp [s]; omega
        exact fun q hq r hr eq => quotient_value_inj np (fun x (hx : x∈S) => hd x (spec hx).1) hq hr (by simpa [zero] using congrArg (fun z : ℕ => z-1) eq)
    have wherePrefix (q : ℕ) (hq : q∈S) : (n/q/10^s)/10^w ∈ halfRange a c := by
      rw [Nat.div_div_eq_div_mul (n/q),←pow_add]
      exact half_prefix (hd _ (spec hq).1) lp (lp.trans_le order) add nlo nhi (spec hq).2.1 (spec hq).2.2.le
    have blocks := sum_prefix_blocks w inj wherePrefix (fun d => (digitProd d:ℝ)) (fun _ => by positivity)
    have fill (v : ℕ) (hv : v∈halfRange a c) : (∑ z∈range (10^w),(digitProd (v*10^w+z):ℝ)) = (digitProd v:ℝ)*45^w := by
      exact_mod_cast linear_completions (pos.trans_le (mem_Icc.mp hv).1) w
    rw [sum_congr rfl fill,←sum_mul] at blocks
    have blocksN : (∑ q∈S,digitProd (n/q/10^s))≤(∑ v∈halfRange a c,digitProd v)*45^w := by exact_mod_cast blocks
    have total : (∑ q∈S,digitProd (n/q)) ≤ ((∑ v∈halfRange a c,digitProd v)*45^w)*9^s := by
      calc _ ≤ ∑ q∈S,digitProd (n/q/10^s)*9^s := sum_le_sum fun q _ => digitProd_suffix_bound _ _
        _ = (∑ q∈S,digitProd (n/q/10^s))*9^s := (sum_mul ..).symm
        _ ≤ _ := Nat.mul_le_mul_right _ blocksN
    rw [halfWeight,if_pos use]; change 45*9^c*9^j*(∑ q∈S,digitProd (n/q))≤_
    apply (Nat.mul_le_mul_left _ total).trans
    have mul : (45:ℕ)^w=5^w*9^w := by rw [←mul_pow]; norm_num
    have nine : (9:ℕ)^h=9^j*9^c*9*9^s*9^w := by rw [add]; simp only [pow_add,pow_one]; ring
    calc 45*9^c*9^j*(((∑ v∈halfRange a c,digitProd v)*45^w)*9^s)
        = (5^(w+1)*9^h)*(∑ v∈halfRange a c,digitProd v) := by rw [mul,nine,pow_succ]; ring
      _ ≤ (5^j*9^h)*(∑ v∈halfRange a c,digitProd v) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 5) width))
  · have empty : S=∅ := eq_empty_iff_forall_notMem.mpr fun q hq =>
      (not_lt_of_ge (Nat.mul_le_mul_right (10^j) (Nat.le_of_not_gt use))) ((mem_filter.mp hq).2.1.trans_lt (mem_filter.mp hq).2.2)
    change 45*9^c*9^j*(∑ q∈S,digitProd (n/q))≤_; simp [empty]

theorem linear_band_nat {n h j : ℕ} (np : 0< n) (nlo : 10^h≤ n) (nhi : n<10^(h+1))
    (B : Finset ℕ) (hd : ∀ q∈B,q∣n) (band : ∀ q∈B,10^j≤ q ∧ q<10^(j+1))
    (j2 : 2≤ j) (room : 3≤ j ∨ 5≤ h) : 9^j*(∑ q∈B,digitProd (n/q)) ≤ 64*(5^j*9^h) := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨q,hq⟩
  · simp
  have jh : j≤ h := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp (((band q hq).1.trans (Nat.le_of_dvd np (hd q hq))).trans_lt nhi); omega
  by_cases long : j+3≤ h
  · let a:=n/10^h; have p : 0<(10:ℕ)^h := by positivity
    have ap : 0< a := Nat.div_pos nlo p
    have short : a<10 := (Nat.div_lt_iff_lt_mul p).mpr (by simpa [pow_succ,Nat.mul_comm] using nhi)
    have cell (c : ℕ) (c3 : c<3) := half_cell_bound (j:=j) np ap short c3 (by omega) (by omega)
      (Nat.div_mul_le_self _ _) ((Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self a)) hd
    have c0:=cell 0 (by decide); have c1:=cell 1 (by decide); have c2:=cell 2 (by decide)
    have total:=Nat.mul_le_mul_left (5^j*9^h) (half_table_cost ⟨a,short⟩ ap)
    change (5^j*9^h)*(81*halfWeight a 0+9*halfWeight a 1+halfWeight a 2) ≤ _ at total
    rw [half_members_split ap short band]; norm_num1 at c0 c1 c2; nlinarith only [c0,c1,c2,total]
  · let m:=h+1-j
    have mj : m≤ j := by dsimp [m]; omega
    have hm : j+m=h+1 := by dsimp [m]; omega
    have raw:=ordinary_decade_nat np nlo nhi B hd band jh
    have z : h-(2*j+2)=0 := by omega
    change (∑ q∈B,digitProd (n/q))≤2*45^(h+1-j-(h-(2*j+2)))*9^(h-(2*j+2)) at raw
    simp only [z,Nat.sub_zero,pow_zero,mul_one] at raw
    have mul : (45:ℕ)^m=5^m*9^m := by rw [←mul_pow]; norm_num
    have pp : (9:ℕ)^j*9^m=9^h*9 := by rw [←pow_add,hm,pow_succ]
    calc _ ≤ 9^j*(2*45^m) := Nat.mul_le_mul_left _ raw
      _ = 2*(5^m*(9^j*9^m)) := by rw [mul]; ring
      _ = 18*(5^m*9^h) := by rw [pp]; ring
      _ ≤ _ := Nat.mul_le_mul (by decide) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) mj))

theorem linear_tail {n h J : ℕ} (np : 0< n) (nlo : 10^h≤ n) (nhi : n<10^(h+1))
    (j2 : 2≤ J) (room : 3≤ J ∨ 5≤ h) :
    (∑ q∈n.divisors with 10^J≤ q,(digitProd (n/q):ℝ)) ≤ 16*(5/9:ℝ)^J*9^(h+1) := by
  let S:=n.divisors.filter (fun q => 10^J≤ q); let M:=max J h+1
  have hd (q : ℕ) (hq : q∈S) := Nat.dvd_of_mem_divisors (mem_filter.mp hq).1
  have cover (q : ℕ) (hq : q∈S) : Nat.log 10 q ∈ Ico J M := mem_Ico.mpr ⟨
    (Nat.le_log_iff_pow_le (by decide) (Nat.pos_of_dvd_of_pos (hd _ hq) np).ne').mpr (mem_filter.mp hq).2,
    by have := (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp (((Nat.pow_log_le_self 10 (Nat.pos_of_dvd_of_pos (hd _ hq) np).ne').trans (Nat.le_of_dvd np (hd _ hq))).trans_lt nhi); dsimp [M]; omega⟩
  have per (j : ℕ) (hj : j∈Ico J M) : (∑ q∈S with Nat.log 10 q=j,(digitProd (n/q):ℝ)) ≤ (64*9^h)*(5/9:ℝ)^j := by
    have lo: J≤ j := (mem_Ico.mp hj).1; let T:=S.filter (fun q => Nat.log 10 q=j)
    have b (q : ℕ) (hq : q∈T) : 10^j≤ q ∧ q<10^(j+1) := by
      obtain ⟨hq',eq⟩ := mem_filter.mp hq; rw [←eq]
      exact ⟨Nat.pow_log_le_self 10 (Nat.pos_of_dvd_of_pos (hd _ hq') np).ne',Nat.lt_pow_succ_log_self (by decide : 1<10) _⟩
    have realV : (9:ℝ)^j*(∑ q∈T,(digitProd (n/q):ℝ))≤64*(5^j*9^h) := by exact_mod_cast linear_band_nat np nlo nhi T (fun q hq => hd q (mem_filter.mp hq).1) b (by omega) (by omega)
    rw [div_pow,←mul_div_assoc]; apply (le_div_iff₀ (by positivity : 0<(9:ℝ)^j)).mpr
    change (∑ q∈T,(digitProd (n/q):ℝ))*9^j≤_; linarith only [realV]
  have geom := geom_sum_Ico_mul_neg (5/9:ℝ) (show J≤ M by dsimp [M]; omega)
  have bound : (∑ j∈Ico J M,(5/9:ℝ)^j)≤(9/4)*(5/9:ℝ)^J := by
    have pos : 0≤(5/9:ℝ)^M := by positivity
    linarith only [geom,pos]
  calc _ = ∑ j∈Ico J M, ∑ q∈S with Nat.log 10 q=j,(digitProd (n/q):ℝ) := (sum_fiberwise_of_maps_to cover _).symm
    _ ≤ _ := sum_le_sum per
    _ = (64*9^h)*(∑ j∈Ico J M,(5/9:ℝ)^j) := (mul_sum ..).symm
    _ ≤ (64*9^h)*((9/4)*(5/9:ℝ)^J) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by rw [pow_succ]; ring

def earlierHead (q : ℕ) : ℕ := (range (99/q+1)).sup digitProd
theorem earlierHead_total : (∑ q∈Ico 1 100,earlierHead q)=385 := by decide +kernel

theorem earlier_small_cofactors {K n : ℕ} (big : 13≤ K) (lt : n<10^(K-1)) :
    (∑ q∈n.divisors with q<100,digitProd (n/q)) ≤ 385*9^(K-3) := by
  let B:=n.divisors.filter (fun q => q<100)
  have sub : B ⊆ Ico 1 100 := fun q hq => by
    obtain ⟨d,less⟩ := mem_filter.mp hq; obtain ⟨div,ne⟩ := Nat.mem_divisors.mp d
    exact mem_Ico.mpr ⟨Nat.pos_of_dvd_of_pos div (Nat.pos_of_ne_zero ne),less⟩
  have shape : 10^(K-1)=100*10^(K-3) := by rw [show K-1=2+(K-3) by omega,pow_add]; norm_num
  have bound : n/10^(K-3)<100 := (Nat.div_lt_iff_lt_mul (by positivity : 0<(10:ℕ)^(K-3))).mpr (shape ▸ lt)
  have per (q : ℕ) : digitProd (n/q) ≤ earlierHead q*9^(K-3) := (digitProd_suffix_bound _ _).trans (Nat.mul_le_mul_right _ (by
    have le : n/q/10^(K-3) ≤ 99/q := by rw [Nat.div_div_eq_div_mul,Nat.mul_comm q,←Nat.div_div_eq_div_mul]; exact Nat.div_le_div_right (by omega)
    exact le_sup (f:=digitProd) (mem_range.mpr (by omega))))
  exact (sum_le_sum fun q _ => per q).trans ((sum_le_sum_of_subset sub).trans (by rw [←sum_mul,earlierHead_total]))

theorem earlier_decade_sum {K n : ℕ} (big : 13≤ K) (lt : n<10^(K-1)) : digitProductSum n ≤ 785*9^(K-3) := by
  by_cases small : n<10^5
  · have sub : n.divisors⊆range (10^5) := fun d hd => by
      obtain ⟨div,ne⟩ := Nat.mem_divisors.mp hd; exact mem_range.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero ne) div).trans_lt small)
    have cap (d : ℕ) (hd : d∈range (10^5)) : digitProd d≤9^5 := by
      simpa only [Nat.div_eq_of_lt (mem_range.mp hd),show digitProd 0=1 by decide,one_mul] using digitProd_suffix_bound d 5
    calc _ = ∑ d∈n.divisors,digitProd d := rfl
      _ ≤ ∑ _d∈range (10^5),(9:ℕ)^5 := (sum_le_sum_of_subset sub).trans (sum_le_sum cap)
      _ = 10^5*9^5 := by rw [sum_const,card_range,nsmul_eq_mul]; norm_num
      _ ≤ 785*9^10 := by decide
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · let h:=Nat.log 10 n; have np : 0< n := by omega
    have lower : 10^h≤ n := Nat.pow_log_le_self _ np.ne'
    have upper : n<10^(h+1) := Nat.lt_pow_succ_log_self (by decide) _
    have h5 : 5≤ h := (Nat.le_log_iff_pow_le (by decide) np.ne').mpr (by omega)
    have hk : h+1≤ K-1 := (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp (lower.trans_lt lt)
    have b:=(linear_tail (J:=2) np lower upper (by decide) (Or.inr h5)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk : (9:ℝ)^(h+1)≤9^(K-1)) (by positivity))
    rw [show K-1=(K-3)+2 by omega,pow_add] at b; norm_num at b
    have tail : (∑ q∈n.divisors with 100≤ q,digitProd (n/q))≤400*9^(K-3) := by
      exact_mod_cast (show (∑ q∈n.divisors with 100≤ q,(digitProd (n/q):ℝ))≤400*9^(K-3) by linarith only [b])
    have head:=earlier_small_cofactors big lt
    have split:=sum_filter_add_sum_filter_not n.divisors (fun q => q<100) (fun q => digitProd (n/q))
    simp only [not_lt] at split
    have total : digitProductSum n=∑ q∈n.divisors,digitProd (n/q) :=
      (Nat.sum_divisorsAntidiagonal fun d _ => (Nat.digits 10 d).prod).symm.trans (Nat.sum_divisorsAntidiagonal' fun d _ => (Nat.digits 10 d).prod)
    omega

def divisorWeight (E p : ℕ) : ℚ≥0 := if p<2^E then (range 9).sup (fun a => ((a+1:ℕ):ℚ≥0)^E/(p:ℚ≥0)^a) else 1
def divisorConstant (E : ℕ) : ℚ≥0 := ∏ p∈(range 64).filter Nat.Prime,divisorWeight E p

theorem divisor_weight_one (E p : ℕ) : 1≤ divisorWeight E p := by
  unfold divisorWeight; split_ifs
  · simpa using (le_sup (s:=range 9) (f:=fun a => ((a+1:ℕ):ℚ≥0)^E/(p:ℚ≥0)^a) (show 0∈range 9 by decide))
  · rfl

theorem local_power_step {E a : ℕ} (ex : E=5 ∨ E=6) (large : 8≤ a) : (a+2)^E≤2*(a+1)^E := by
  have ratio : (10:ℕ)^E≤2*9^E := by rcases ex with rfl|rfl <;> decide
  have raised:=Nat.pow_le_pow_left (show (a+2)*9≤(a+1)*10 by omega) E
  rw [mul_pow,mul_pow] at raised
  exact Nat.le_of_mul_le_mul_right (c:=9^E) (raised.trans ((Nat.mul_le_mul_left _ ratio).trans_eq (by ring))) (by positivity)

theorem divisor_local_power {E p : ℕ} (ex : E=5 ∨ E=6) (prime : p.Prime) (a : ℕ) :
    ((a+1:ℕ):ℚ≥0)^E≤ divisorWeight E p*(p:ℚ≥0)^a := by
  by_cases small : p<2^E
  · have pp : 0<(p:ℚ≥0) := by exact_mod_cast prime.pos
    induction a using Nat.strong_induction_on with
    | h a ih =>
      by_cases short : a<9
      · rw [divisorWeight,if_pos small]; exact (div_le_iff₀ (pow_pos pp _)).mp (le_sup (s:=range 9) (f:=fun a => ((a+1:ℕ):ℚ≥0)^E/(p:ℚ≥0)^a) (mem_range.mpr short))
      · obtain ⟨b,rfl⟩ : ∃ b,a=b+1 := ⟨a-1,by omega⟩
        have step : ((b+2:ℕ):ℚ≥0)^E ≤ 2*((b+1:ℕ):ℚ≥0)^E := by exact_mod_cast local_power_step ex (by omega)
        have p2 : (2:ℚ≥0)≤ p := by exact_mod_cast prime.two_le
        exact step.trans ((mul_le_mul' p2 (ih b (Nat.lt_succ_self _))).trans_eq (by rw [pow_succ]; ring))
  · rw [divisorWeight,if_neg small,one_mul]
    exact_mod_cast (show (a+1)^E≤ p^a from (Nat.pow_le_pow_left a.lt_two_pow_self E).trans ((by rw [←pow_mul,←pow_mul,Nat.mul_comm a E] : (2^a)^E=(2^E)^a) ▸ Nat.pow_le_pow_left (by omega) a))

theorem divisor_count_power {E n : ℕ} (ex : E=5 ∨ E=6) (np : 0< n) : (n.divisors.card:ℚ≥0)^E≤ divisorConstant E*n := by
  let S:=n.primeFactors; have cut : 2^E≤64 := by rcases ex with rfl|rfl <;> decide
  have prune : (∏ p∈S,divisorWeight E p)=∏ p∈S with p<64,divisorWeight E p := by
    rw [prod_filter]
    refine prod_congr rfl fun p _ => ?_
    split_ifs with h
    · rfl
    · rw [divisorWeight,if_neg (by omega)]
  have sub : S.filter (fun p => p<64)⊆(range 64).filter Nat.Prime := fun p hp => by
    obtain ⟨d,lt⟩:=mem_filter.mp hp; exact mem_filter.mpr ⟨mem_range.mpr lt,Nat.prime_of_mem_primeFactors d⟩
  have weights : (∏ p∈S,divisorWeight E p)≤ divisorConstant E := by rw [prune]; exact prod_le_prod_of_subset_of_one_le' sub fun _ _ _ => divisor_weight_one E _
  have factors : (∏ p∈S,(p:ℚ≥0)^(n.factorization p))=n := by exact_mod_cast (Nat.prod_primeFactors_pow_factorization np.ne').symm
  rw [Nat.card_divisors np.ne',Nat.cast_prod,←prod_pow]
  calc (∏ p∈S, ((n.factorization p + 1 : ℕ) : ℚ≥0)^E)
      ≤ ∏ p∈S, (divisorWeight E p * (p : ℚ≥0)^(n.factorization p)) := prod_le_prod' fun p hp => divisor_local_power ex (Nat.prime_of_mem_primeFactors hp) _
    _ = (∏ p∈S, divisorWeight E p) * (n : ℚ≥0) := by rw [prod_mul_distrib, factors]
    _ ≤ divisorConstant E * n := mul_le_mul_of_nonneg_right weights (by positivity)

theorem finite_divisor_cap {E N T n : ℕ} (ex : E=5 ∨ E=6) (np : 0< n) (hi : n<10^N)
    (cert : divisorConstant E*(10:ℚ≥0)^N < ((T+1:ℕ):ℚ≥0)^E) : n.divisors.card≤ T := by
  have upper:=(divisor_count_power ex np).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hi.le : (n:ℚ≥0)≤10^N) (by positivity))
  by_contra! counter; exact (upper.trans_lt cert).not_ge (pow_le_pow_left₀ (by positivity) (by exact_mod_cast counter : ((T+1:ℕ):ℚ≥0)≤ n.divisors.card) E)

theorem coprime_divisor_cap {n K E T g m a : ℕ} (ex : E=5 ∨ E=6) (np : 0< n) (size : n<10^K)
    (_gp : 0< g) (split : n=g*m) (cop10 : (10:ℕ).Coprime m) (copg : g.Coprime m) (card : g.divisors.card=a)
    (budget : (a:ℚ≥0)^E*(divisorConstant E*(32000*(10:ℚ≥0)^K)) < g*((((T+1:ℕ):ℚ≥0)^E)*36^E)) : n.divisors.card≤ T := by
  have mp : 0 < m := by by_contra! bad; simp [show m=0 by omega] at split; omega
  have cop32 : (32000:ℕ).Coprime m := ((cop10.coprime_dvd_left (by decide : 2∣10)).pow_left 8).mul_left ((cop10.coprime_dvd_left (by decide : 5∣10)).pow_left 3)
  have ca : n.divisors.card=a*m.divisors.card := by rw [split,copg.card_divisors_mul,card]
  have cb : (32000*m).divisors.card=36*m.divisors.card := by rw [cop32.card_divisors_mul,show (32000:ℕ).divisors.card=36 by decide +kernel]
  have h:=divisor_count_power ex (Nat.mul_pos (by decide : 0<32000) mp); rw [cb] at h; push_cast at h
  have small : (g:ℚ≥0)*(m:ℚ≥0)≤(10:ℚ≥0)^K := by exact_mod_cast (split ▸ size.le : g*m≤10^K)
  have lhs : (g:ℚ≥0)*((n.divisors.card:ℚ≥0)^E*36^E) ≤ (a:ℚ≥0)^E*(divisorConstant E*(32000*(10:ℚ≥0)^K)) := by
    rw [ca,Nat.cast_mul]
    calc _ = (a:ℚ≥0)^E*(g*((36*(m.divisors.card:ℚ≥0))^E)) := by rw [mul_pow,mul_pow]; ring
      _ ≤ (a:ℚ≥0)^E*(g*(divisorConstant E*(32000*(m:ℚ≥0)))) := by gcongr
      _ = (a:ℚ≥0)^E*(divisorConstant E*(32000*((g:ℚ≥0)*m))) := by ring
      _ ≤ _ := by gcongr
  by_contra! high; have ge : ((T+1:ℕ):ℚ≥0)≤ n.divisors.card := by exact_mod_cast high
  exact (lhs.trans_lt budget).not_ge (by gcongr)

theorem digit_step {n : ℕ} (hn : 0< n) : digitProd n=n%10*digitProd (n/10) := by
  unfold digitProd; rw [Nat.digits_def' (by decide : 1<10) hn,List.prod_cons]

def fastDigit : ℕ → ℕ → ℕ
  | 0, n => digitProd n
  | k+1, n => if n=0 then 1 else n%10 * fastDigit k (n/10)

theorem fastDigit_eq (k n : ℕ) : fastDigit k n=digitProd n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases h : n=0
    · simp [h,fastDigit,digitProd]
    · rw [fastDigit,if_neg h,ih,←digit_step (Nat.pos_of_ne_zero h)]

def excessTree (h : ℕ) : ℕ → ℕ → ℕ
  | 0, p => fastDigit 16 p - h
  | m+1, p => if fastDigit 16 p*9^(m+1)≤ h then 0 else ∑ d∈range 10,excessTree h m (10*p+d)

theorem rectangle_sum (f : ℕ→ℕ) (b w : ℕ) : (∑ i∈range (b*w),f i)=∑ u∈range b,∑ i∈range w,f (u*w+i) := by
  induction b with | zero => simp | succ b ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem excess_tree_exact (h m p : ℕ) : excessTree h m p = ∑ i∈range (10^m),(digitProd (p*10^m+i)-h) := by
  induction m generalizing p with
  | zero => simp [excessTree,fastDigit_eq]
  | succ m ih =>
    rw [excessTree]; split_ifs with small
    · symm; apply sum_eq_zero; intro i hi
      have head : (p*10^(m+1)+i)/10^(m+1)=p := by rw [Nat.mul_comm p,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt (mem_range.mp hi),Nat.add_zero]
      have bound:=digitProd_suffix_bound (p*10^(m+1)+i) (m+1); rw [head] at bound; rw [fastDigit_eq] at small
      exact Nat.sub_eq_zero_of_le (bound.trans small)
    · conv_rhs => rw [show (10:ℕ)^(m+1)=10*10^m by ring,rectangle_sum (fun i => digitProd (p*(10*10^m)+i)-h) 10 (10^m)]
      exact sum_congr rfl fun d _ => by rw [ih]; exact sum_congr rfl fun i _ => by rw [show (10*p+d)*10^m+i=p*(10*10^m)+(d*10^m+i) by ring]

def productExcess (h : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z-h
  | m+1, z => if z*9^(m+1)≤ h then 0 else ∑ d∈range 10,productExcess h m (d*z)

def totalExcess (h : ℕ) : ℕ→ℕ
  | 0 => 1-h
  | m+1 => totalExcess h m+∑ i∈range 9,productExcess h m (i+1)

theorem product_excess_exact (h m p : ℕ) (pos : 0< p) : excessTree h m p=productExcess h m (digitProd p) := by
  induction m generalizing p with
  | zero => simp [excessTree,productExcess,fastDigit_eq]
  | succ m ih =>
    rw [excessTree,productExcess,fastDigit_eq]; split_ifs
    · rfl
    · exact sum_congr rfl fun d hd => by rw [ih _ (by omega),Nat.mul_comm 10 p,digitProd_append pos (mem_range.mp hd)]

theorem total_excess_exact (h m : ℕ) : totalExcess h m=excessTree h m 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [totalExcess,ih]; conv_rhs => rw [excess_tree_exact]
    rw [show (10:ℕ)^(m+1)=10*10^m by ring]; simp only [Nat.zero_mul,Nat.zero_add]
    rw [rectangle_sum (fun i => digitProd i-h) 10 (10^m),sum_range_succ' _ 9,Nat.add_comm (excessTree h m 0) _]
    refine congrArg₂ Nat.add (sum_congr rfl fun i hi => ?_) (excess_tree_exact h m 0)
    have pos : 0 < i+1 := by omega
    have lt : i+1<10 := by have:=mem_range.mp hi; omega
    have digit : digitProd (i+1)=i+1 := by rw [digit_step pos,Nat.mod_eq_of_lt lt,Nat.div_eq_of_lt lt]; simp [digitProd]
    rw [←digit,←product_excess_exact h m (i+1) pos,excess_tree_exact,digit]

namespace GroupedExcess
def word (b h : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z-h
  | n+1, z => if z*b^(n+1)≤ h then 0 else ∑ d∈range (b+1),word b h n (d*z)
theorem small {b h n z : ℕ} (cap : z*b^n≤ h) : word b h n z=0 := by
  cases n with | zero => simpa [word] using Nat.sub_eq_zero_of_le (by simpa using cap : z≤ h) | succ n => simp [word,cap]
theorem step (b h n z : ℕ) : word b h (n+1) z=∑ d∈range (b+1),word b h n (d*z) := by
  rw [word]; split
  · rename_i cap; symm; refine sum_eq_zero fun d hd => small ?_
    have le : d≤ b := by simpa using mem_range.mp hd
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)).trans ((by rw [pow_succ]; ring : b*z*b^n=z*b^(n+1)) ▸ cap)
  · rfl
def grouped (h n z : ℕ) := ∑ k∈range (n+1),n.choose k*word 8 h k (z*9^(n-k))
theorem words (h n z : ℕ) : grouped h n z=word 9 h n z := by
  induction n generalizing z with
  | zero => simp [grouped,word]
  | succ n ih =>
    rw [step,show 9+1=10 by decide,sum_range_succ,←ih (9*z)]
    rw [show (∑ d∈range 9,word 9 h n (d*z))=∑ d∈range 9,grouped h n (d*z) from sum_congr rfl fun d _ => (ih (d*z)).symm]
    unfold grouped
    have pascal := Finset.sum_choose_succ_mul (fun k m => word 8 h k (z*9^m)) n
    simp only [Nat.cast_id] at pascal; rw [pascal,add_comm]
    refine congrArg₂ Nat.add ?_ (sum_congr rfl fun k hk => by
      have le : k≤ n := by simpa using mem_range.mp hk
      rw [show n+1-k=(n-k)+1 by omega,pow_succ]; ring_nf)
    rw [sum_comm]; exact sum_congr rfl fun k _ => by rw [step,mul_sum]; exact sum_congr rfl fun d _ => by rw [Nat.mul_assoc]
theorem digit_words (h n z : ℕ) : word 9 h n z=productExcess h n z := by
  induction n generalizing z with | zero => rfl | succ n ih => simp only [word,productExcess,ih]
def total (h : ℕ) : ℕ→ℕ | 0 => 1-h | m+1 => total h m + ∑ i∈range 9,grouped h m (i+1)
theorem total_exact (h m : ℕ) : total h m=totalExcess h m := by
  induction m with | zero => rfl | succ m ih => simp only [total,totalExcess,ih,words,digit_words]
end GroupedExcess

def lowProduct : ℕ → ℕ → ℕ
  | 0, _ => 1
  | w+1, n => n%10 * lowProduct w (n/10)

theorem split_low_product (w n : ℕ) (long : 10^w≤ n+1) : digitProd n=lowProduct w n*digitProd (n/10^w) := by
  induction w generalizing n with
  | zero => simp [lowProduct]
  | succ w ih =>
    have p : 0<(10:ℕ)^w := by positivity
    rw [pow_succ] at long
    rw [digit_step (show 0< n by omega),lowProduct,ih (n/10) (by omega),Nat.div_div_eq_div_mul,pow_succ' 10 w,mul_assoc]

theorem prefix_low_bound (n k w : ℕ) (room : w≤ k) (long : 10^w≤ n+1) :
    digitProd n≤ digitProd (n/10^k)*9^(k-w)*lowProduct w n := by
  rw [split_low_product w n long]
  have h := digitProd_suffix_bound (n/10^w) (k-w)
  rw [Nat.div_div_eq_div_mul,←pow_add,Nat.add_sub_of_le room] at h
  simpa only [mul_comm (lowProduct w n)] using Nat.mul_le_mul_left (lowProduct w n) h

theorem digit_rectangle (f : ℕ→ℕ) (width count : ℕ) :
    (∑ z∈range (count*width),f z)=∑ z∈range width,∑ d∈range count,f (d*width+z) := by
  rw [sum_comm]; induction count with | zero => simp | succ count ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem high_low_product (w d z : ℕ) (hz : z<10^w) : lowProduct (w+1) (d*10^w+z)=(d%10)*lowProduct w z := by
  induction w generalizing z with
  | zero => simp [show z=0 by simpa using hz,lowProduct]
  | succ w ih =>
    have pos : 0<(10:ℕ)^w := by positivity
    rw [pow_succ] at hz ⊢; rw [←Nat.mul_assoc]
    change (d*10^w*10+z)%10*lowProduct (w+1) ((d*10^w*10+z)/10)=d%10*(z%10*lowProduct w (z/10))
    rw [show (d*10^w*10+z)%10=z%10 by omega,show (d*10^w*10+z)/10=d*10^w+z/10 by omega,ih _ (by omega)]; ring

theorem low_product_residue (w z : ℕ) : lowProduct w (z%10^w)=lowProduct w z := by
  induction w generalizing z with | zero => rfl | succ w ih => simp only [lowProduct,pow_succ' 10,Nat.mod_mul_right_div_self,ih,Nat.mod_mod_of_dvd _ (dvd_mul_right ..)]

def suffixSquareMass (p w : ℕ) := ∑ z∈range (10^w),if p^w∣z then (lowProduct w z)^2 else 0
def squareDigitClass (p k u : ℕ) := ∑ d∈range 10,if (d*k+u)%p=0 then d^2 else 0
theorem digit_classes_two : ∀ i : Fin 2, 0 < i.val → ∀ u : Fin 2, squareDigitClass 2 i u ≤ 165 := by decide +kernel
theorem digit_classes_five : ∀ i : Fin 5, 0 < i.val → ∀ u : Fin 5, squareDigitClass 5 i u ≤ 97 := by decide +kernel

theorem square_fiber {p q w z M : ℕ} (size : z<10^w) (decimal : p*q=10) (pos : 0< p)
    (bound : ∀ u : ℕ, squareDigitClass p (q^w%p) (u%p)≤ M) :
    (∑ d∈range 10,if p^(w+1)∣d*10^w+z then (lowProduct (w+1) (d*10^w+z))^2 else 0) ≤ M*(if p^w∣z then (lowProduct w z)^2 else 0) := by
  have pow : (10:ℕ)^w=p^w*q^w := by rw [←decimal,mul_pow]
  have pp : 0< p^w := by positivity
  by_cases hz : p^w∣z
  · let u:=z/p^w; have ze : z=p^w*u := (Nat.mul_div_cancel' hz).symm
    have good (d : ℕ) : p^(w+1)∣d*10^w+z ↔ (d*(q^w%p)+u%p)%p=0 := by
      have eq : d*10^w+z=p^w*(d*q^w+u) := by rw [pow,ze]; ring
      rw [eq,pow_succ,Nat.mul_dvd_mul_iff_left pp,Nat.dvd_iff_mod_eq_zero]
      have h : d*q^w+u ≡ d*(q^w%p)+u%p [MOD p] := ((Nat.mod_modEq _ _).symm.mul_left d).add (Nat.mod_modEq _ _).symm
      rw [show (d*q^w+u)%p=(d*(q^w%p)+u%p)%p from h]
    rw [if_pos hz]
    have hsum : (∑ d∈range 10,if p^(w+1)∣d*10^w+z then (lowProduct (w+1) (d*10^w+z))^2 else 0) = squareDigitClass p (q^w%p) (u%p)*(lowProduct w z)^2 := by
      unfold squareDigitClass; rw [sum_mul]
      refine sum_congr rfl fun d hd => ?_
      simp only [good,high_low_product _ _ _ size,Nat.mod_eq_of_lt (mem_range.mp hd),mul_pow]
      split_ifs <;> simp
    exact hsum.trans_le (Nat.mul_le_mul_right _ (bound u))
  · rw [if_neg hz,mul_zero]; refine le_of_eq (sum_eq_zero fun d _ => if_neg fun h => hz ?_)
    exact (Nat.dvd_add_iff_right (by rw [pow]; exact dvd_mul_of_dvd_right (dvd_mul_right ..) _)).mpr ((pow_dvd_pow p (by omega : w≤ w+1)).trans h)

theorem square_mass_step {p q M w : ℕ} (decimal : p*q=10) (pos : 0< p) (bound : ∀ u : ℕ, squareDigitClass p (q^w%p) (u%p)≤ M) :
    suffixSquareMass p (w+1)≤ M*suffixSquareMass p w := by
  unfold suffixSquareMass; rw [pow_succ' 10,digit_rectangle,mul_sum]
  exact sum_le_sum fun z hz => square_fiber (mem_range.mp hz) decimal pos bound

theorem square_mass_two (w : ℕ) : suffixSquareMass 2 (w+1) ≤ 165*suffixSquareMass 2 w :=
  square_mass_step (q:=5) (by decide) (by decide) fun u => digit_classes_two ⟨_,Nat.mod_lt _ (by decide)⟩
    (Nat.pos_of_ne_zero fun h => (by decide : ¬2∣5) (Nat.prime_two.dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr h))) ⟨_,Nat.mod_lt _ (by decide)⟩

theorem square_mass_five (w : ℕ) : suffixSquareMass 5 (w+1) ≤ 97*suffixSquareMass 5 w :=
  square_mass_step (q:=2) (by decide) (by decide) fun u => digit_classes_five ⟨_,Nat.mod_lt _ (by decide)⟩
    (Nat.pos_of_ne_zero fun h => (by decide : ¬5∣2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr h))) ⟨_,Nat.mod_lt _ (by decide)⟩

def restrictedSquares (p a W : ℕ) := ∑ z∈range (10^W),if p^a∣z then (lowProduct W z)^2 else 0

theorem restricted_lift {p a W : ℕ} (ten : p∣10) (width : a≤ W) : restrictedSquares p a (W+1)=285*restrictedSquares p a W := by
  unfold restrictedSquares; rw [pow_succ' 10,digit_rectangle,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have test (d : ℕ) : p^a∣d*10^W+z ↔ p^a∣z :=
    (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right ((pow_dvd_pow p width).trans (pow_dvd_pow_of_dvd ten _)) _)).symm
  by_cases yes : p^a∣z
  · rw [if_pos yes,←(by decide : (∑ d∈range 10,d^2)=285),sum_mul]
    exact sum_congr rfl fun d hd => by rw [if_pos ((test d).mpr yes),high_low_product _ _ _ (mem_range.mp hz),Nat.mod_eq_of_lt (mem_range.mp hd),mul_pow]
  · simp only [if_neg yes,mul_zero]; exact sum_eq_zero fun d _ => if_neg fun h => yes ((test d).mp h)

theorem restricted_squares_eq (p a b : ℕ) (ten : p∣10) : restrictedSquares p a (a+b)=285^b*suffixSquareMass p a := by
  induction b with
  | zero => simp [restrictedSquares,suffixSquareMass]
  | succ b ih => rw [Nat.add_succ,restricted_lift ten (by omega),ih,pow_succ']; ring

def squareCap (p w : ℕ) : ℕ := if w≤4 then suffixSquareMass p w else (if p=2 then 165 else 97)^(w-4)*suffixSquareMass p 4

theorem square_cap_valid {p w : ℕ} (pr : p=2 ∨ p=5) : suffixSquareMass p w ≤ squareCap p w := by
  induction w with
  | zero => simp [squareCap]
  | succ w ih =>
    by_cases small : w+1≤4
    · simp [squareCap,small]
    have step : suffixSquareMass p (w+1)≤(if p=2 then 165 else 97)*suffixSquareMass p w := by rcases pr with rfl|rfl; exact square_mass_two w; exact square_mass_five w
    refine step.trans ((Nat.mul_le_mul_left _ ih).trans ?_)
    conv_rhs => unfold squareCap
    rw [if_neg small]
    by_cases edge : w=4
    · subst w; simp [squareCap]
    · rw [squareCap,if_neg (show ¬w≤4 by omega),show w+1-4=(w-4)+1 by omega,pow_succ',Nat.mul_assoc]

theorem all_low_squares (W : ℕ) : (∑ z∈range (10^W),(lowProduct W z)^2)=285^W := by
  simpa [restrictedSquares,suffixSquareMass,lowProduct] using restricted_squares_eq 1 0 W (one_dvd 10)

def recordTail (n j : ℕ) := ∑ q∈n.divisors with 10^j≤ q,digitProd (n/q)

theorem complement_inj {n : ℕ} {B : Finset ℕ} (np : 0< n) (sub : B⊆n.divisors) : Set.InjOn (fun q => n/q) ↑B :=
  fun _ hp _ hq eq => quotient_value_inj np (fun _ hd => Nat.dvd_of_mem_divisors (sub hd)) hp hq (congrArg (fun z : ℕ => z-1) eq)

theorem divisor_excess {n h k : ℕ} {B : Finset ℕ} (np : 0< n) (sub : B⊆n.divisors) (small : ∀ q∈B, n/q<10^k) :
    (∑ q∈B,digitProd (n/q)) ≤ B.card*h+excessTree h k 0 := by
  have excess : (∑ q∈B,(digitProd (n/q)-h)) ≤ excessTree h k 0 := by
    rw [excess_tree_exact]; simp only [Nat.zero_mul,Nat.zero_add]
    rw [←sum_image (f:=fun d => digitProd d-h) (complement_inj np sub)]
    exact sum_le_sum_of_subset fun d hd => by obtain ⟨q,hq,rfl⟩:=mem_image.mp hd; exact mem_range.mpr (small q hq)
  calc (∑ q∈B,digitProd (n/q))
      ≤ ∑ q∈B,(h+(digitProd (n/q)-h)) := sum_le_sum fun q _ => by omega
    _ = B.card*h+∑ q∈B,(digitProd (n/q)-h) := by rw [sum_add_distrib,sum_const,smul_eq_mul]
    _ ≤ B.card*h+excessTree h k 0 := Nat.add_le_add_left excess _

theorem upper_complements_half {n D : ℕ} {U : Finset ℕ} (np : 0< n) (sub : U⊆n.divisors) (size : n< D*D) (lo : ∀ q∈U,D≤ n/q) :
    2*U.card≤ n.divisors.card := by
  let V:=U.image (fun q => n/q)
  have dis : Disjoint U V := disjoint_left.mpr fun q hq hv => by
    obtain ⟨p,hp,e⟩:=mem_image.mp hv
    have prod:=Nat.mul_le_mul (e ▸ lo p hp : D≤ q) (lo q hq)
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (sub hq))] at prod; omega
  have inc : U∪V⊆n.divisors := fun q hq => by
    rcases mem_union.mp hq with hu|hv
    · exact sub hu
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp hv; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (sub hp)),by omega⟩
  have b:=card_le_card inc; rw [card_union_of_disjoint dis,card_image_of_injOn (complement_inj np sub)] at b; omega

theorem paired_tail {n K J D T h H : ℕ} (np : 0< n) (size : n<10^K) (room : J≤ K) (sq : n<10^D*10^D) (count : n.divisors.card≤ T) (order : h≤ H) :
    (∑ q∈n.divisors with 10^J≤ q,digitProd (n/q)) ≤ T*h+(T/2)*(H-h)+excessTree h D 0+excessTree H (K-J) 0 := by
  let B:=n.divisors.filter (fun q => 10^J≤ q); let L:=B.filter (fun q => n/q<10^D); let U:=B.filter (fun q => ¬n/q<10^D)
  have sb : B⊆n.divisors := filter_subset ..; have sl : L⊆B := filter_subset ..; have su : U⊆B := filter_subset ..
  have half:=upper_complements_half np (su.trans sb) sq fun q hq => Nat.le_of_not_gt (mem_filter.mp hq).2
  have all := card_filter_add_card_filter_not (s:=B) (p:=fun q => n/q<10^D); change L.card+U.card=B.card at all
  have l:=divisor_excess (h:=h) np (sl.trans sb) fun q hq => (mem_filter.mp hq).2
  have u:=divisor_excess (h:=H) (k:=K-J) np (su.trans sb) fun q hq => by
    have qlo:=(mem_filter.mp (su hq)).2
    exact (Nat.div_lt_iff_lt_mul ((by positivity : 0<(10:ℕ)^J).trans_le qlo)).mpr (size.trans_le (by
      rw [show (10:ℕ)^K=10^(K-J)*10^J by rw [←pow_add,Nat.sub_add_cancel room]]; exact Nat.mul_le_mul_left _ qlo))
  have capped := Nat.add_le_add (Nat.mul_le_mul_right h ((card_le_card sb).trans count)) (Nat.mul_le_mul_right (H-h) (show U.card≤ T/2 by omega))
  rw [←all,Nat.add_mul] at capped
  have eq : U.card*h+U.card*(H-h)=U.card*H := by rw [←Nat.mul_add]; congr 1; omega
  have parts:=sum_filter_add_sum_filter_not B (fun q => n/q<10^D) (fun q => digitProd (n/q))
  change (∑ q∈L,digitProd (n/q))+(∑ q∈U,digitProd (n/q))=(∑ q∈B,digitProd (n/q)) at parts; change (∑ q∈B,digitProd (n/q))≤_; omega

theorem excess_at_max (D : ℕ) : excessTree (9^D) D 0=0 := by
  rw [excess_tree_exact]; simp only [Nat.zero_mul,Nat.zero_add]
  exact sum_eq_zero fun d hd => Nat.sub_eq_zero_of_le (by simpa only [Nat.div_eq_of_lt (mem_range.mp hd),show digitProd 0=1 by decide,one_mul] using digitProd_suffix_bound d D)

theorem paired_threshold_tail {K J D T H n : ℕ} (np : 0< n) (size : n<10^K) (room : J≤ K) (mid : K≤ D+D) (width : 9^D≤ H) (count : n.divisors.card≤ T) :
    recordTail n J≤ T*9^D+(T/2)*(H-9^D)+totalExcess H (K-J) := by
  have sq : n<10^D*10^D := by rw [←pow_add]; exact size.trans_le (Nat.pow_le_pow_right (by decide) mid)
  simpa only [recordTail,excess_at_max,Nat.add_zero,total_excess_exact] using paired_tail (D:=D) (J:=J) (h:=9^D) (H:=H) np size room sq count width

end RecordDigitBound

namespace H3Proof
open Finset OMA.S_oeis_a093811 RecordDigitBound

def MatchesCls (n cls : ℕ) : Prop :=
  match cls with
  | 0 => ¬ 2 ∣ n ∧ ¬ 5 ∣ n
  | 1 => 2 ∣ n ∧ ¬ 4 ∣ n ∧ ¬ 5 ∣ n
  | 2 => 4 ∣ n ∧ ¬ 8 ∣ n ∧ ¬ 5 ∣ n
  | 3 => 8 ∣ n ∧ ¬ 16 ∣ n ∧ ¬ 5 ∣ n
  | 4 => 16 ∣ n ∧ ¬ 5 ∣ n
  | _ => 5 ∣ n ∧ ¬ 2 ∣ n

def qCutoff : ℕ → ℕ
  | 0 => 10 | 1 => 20 | 2 => 50 | 3 => 100 | 4 => 150 | 5 => 300
  | 6 => 1000 | 7 => 2000 | 8 => 10000 | 9 => 20000 | _ => 30000

def headSum (n Q : ℕ) : ℕ := ∑ q ∈ n.divisors with q < Q, digitProd (n / q)
def tailSum (n Q cls : ℕ) : ℕ :=
  ∑ q ∈ n.divisors with Q ≤ q ∧ q < 10^15 ∧ (if cls = 4 then ¬ 16 ∣ q else True), digitProd (n / q)
def bandSum (n lo hi cls : ℕ) : ℕ :=
  ∑ q ∈ n.divisors with lo ≤ q ∧ q < hi ∧ (if cls = 4 then ¬ 16 ∣ q else True), digitProd (n / q)

-- 1. Coprime-to-10 interval count and fast Nat helpers
def natMin (x y : ℕ) : ℕ := if Nat.ble x y then x else y
def natMax (x y : ℕ) : ℕ := if Nat.ble x y then y else x

theorem natMin_eq (x y : ℕ) : natMin x y = min x y := by
  unfold natMin
  cases h : Nat.ble x y
  · rw [Bool.eq_false_iff,ne_eq,Nat.ble_eq] at h
    simp only [Bool.false_eq_true,↓reduceIte]
    exact (min_eq_right (by omega)).symm
  · rw [Nat.ble_eq] at h; exact (min_eq_left h).symm

theorem le_natMax_left (x y : ℕ) : x ≤ natMax x y := by
  unfold natMax
  cases h : Nat.ble x y
  · exact le_refl x
  · rw [Nat.ble_eq] at h; exact h

theorem le_natMax_right (x y : ℕ) : y ≤ natMax x y := by
  unfold natMax
  cases h : Nat.ble x y
  · rw [Bool.eq_false_iff,ne_eq,Nat.ble_eq] at h
    simp only [Bool.false_eq_true,↓reduceIte]; omega
  · exact le_refl y

def copRemTbl (r : ℕ) : ℕ :=
  if Nat.ble r 4 then (if Nat.ble r 2 then (if Nat.ble r 0 then 0 else 1) else 2) else (if Nat.ble r 6 then 3 else 4)
def copGCount (D g : ℕ) : ℕ := let m:=D/g+1; 4*(m/10)+copRemTbl (m%10)

theorem cop_rem_card : ∀ x : Fin 10, ∀ r : Fin 10, (∑ i∈range r.1, if Nat.Coprime (x.1+i) 10 then 1 else 0) ≤ copRemTbl r.1 := by decide +kernel
theorem cop_ten_card : ∀ x : Fin 10, (∑ i∈range 10, if Nat.Coprime (x.1+i) 10 then 1 else 0) = 4 := by decide +kernel
theorem coprime_ten_mod (a : ℕ) : Nat.Coprime a 10 ↔ Nat.Coprime (a%10) 10 := by
  unfold Nat.Coprime; rw [Nat.gcd_comm a 10,Nat.gcd_rec 10 a,Nat.gcd_comm]

theorem cop_range_sum (x k r : ℕ) (hr : r<10) :
    (∑ i∈range (10*k+r), if Nat.Coprime (x+i) 10 then 1 else 0) ≤ 4*k+copRemTbl r := by
  have shift (a m : ℕ) : (∑ i∈range m, if Nat.Coprime (a+i) 10 then 1 else 0) =
      ∑ i∈range m, if Nat.Coprime (a%10+i) 10 then 1 else 0 :=
    sum_congr rfl fun i _ => by simp [show Nat.Coprime (a+i) 10 ↔ Nat.Coprime (a%10+i) 10 by rw [coprime_ten_mod,show (a+i)%10=(a%10+i)%10 by omega,←coprime_ten_mod]]
  induction k with
  | zero => simpa [shift] using cop_rem_card ⟨x%10,Nat.mod_lt _ (by decide)⟩ ⟨r,hr⟩
  | succ k ih =>
    rw [show 10*(k+1)+r=(10*k+r)+10 by omega,sum_range_add]
    have hb : (∑ j∈range 10, if Nat.Coprime (x+(10*k+r+j)) 10 then 1 else 0)=4 := by
      have h1 : ∀ j, x+(10*k+r+j)=(x+(10*k+r))+j := fun j => by omega
      simp_rw [h1]; rw [shift]; exact cop_ten_card ⟨(x+(10*k+r))%10,Nat.mod_lt _ (by decide)⟩
    omega

theorem cop_g_card_le {S : Finset ℕ} {D gq gt : ℕ} (hgq : 1≤ gq) (hgt : gq≤ gt)
    (hdiv : ∀ q∈S, gt∣q) (hcop : ∀ q∈S, Nat.Coprime (q/gt) 10)
    (hspan : ∀ q1∈S, ∀ q2∈S, q1≤ q2 → q2-q1≤ D) : S.card ≤ copGCount D gq := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  let q0:=S.min' hne; have hq0 : q0∈S := min'_mem S hne
  let x:=q0/gt; let m:=D/gq+1; have hgtp : 0< gt := by omega
  have hcard : S.card ≤ ((range m).filter fun i => Nat.Coprime (x+i) 10).card := by
    apply card_le_card_of_injOn (fun q => q/gt-x)
    · intro q hq
      have hle:=min'_le S q hq; have hxle : x≤ q/gt := Nat.div_le_div_right hle
      have hmul : gt*(q/gt-x)≤ D := by rw [Nat.mul_sub,Nat.mul_div_cancel' (hdiv q hq),Nat.mul_div_cancel' (hdiv q0 hq0)]; exact hspan q0 hq0 q hq hle
      have h1 : q/gt-x≤ D/gt := (Nat.le_div_iff_mul_le hgtp).mpr (by rwa [Nat.mul_comm])
      have h2 : D/gt≤ D/gq := Nat.div_le_div_left hgt (by omega)
      exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [m]; omega),by rw [Nat.add_sub_of_le hxle]; exact hcop q hq⟩
    · intro q1 hq1 q2 hq2 heq
      have hx1 : x≤ q1/gt := Nat.div_le_div_right (min'_le S q1 hq1)
      have hx2 : x≤ q2/gt := Nat.div_le_div_right (min'_le S q2 hq2)
      have hqeq : q1/gt=q2/gt := by change q1/gt-x=q2/gt-x at heq; omega
      rw [←Nat.mul_div_cancel' (hdiv q1 hq1),←Nat.mul_div_cancel' (hdiv q2 hq2),hqeq]
  refine hcard.trans ?_
  rw [card_filter,←Nat.div_add_mod m 10]
  exact cop_range_sum x (m/10) (m%10) (Nat.mod_lt m (by decide))

-- 2. Small digitProd and 1D Gap DP
def dpSmall (v : ℕ) : ℕ := if v=0 then 1 else if v<10 then v else (v/10)*(v%10)
theorem dpSmall_eq_fin : ∀ v : Fin 100, dpSmall v.1 = digitProd v.1 := by decide +kernel
theorem dpSmall_eq {v : ℕ} (hv : v<100) : dpSmall v = digitProd v := dpSmall_eq_fin ⟨v,hv⟩

def lowSq (w i : ℕ) : ℕ := (lowProduct w i)^2
def gapDpVal (f : ℕ → ℕ) (G : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if G=0 then f n+gapDpVal f G n else max (f n+gapDpVal f G (n+1-G)) (gapDpVal f G n)

theorem gap_dp_bound {f : ℕ → ℕ} {G : ℕ} (hG : 1≤ G) :
    ∀ N (S : Finset ℕ), (∀ x∈S, x< N) → (∀ x∈S, ∀ y∈S, x< y → x+G≤ y) → ∑ x∈S, f x ≤ gapDpVal f G N := by
  intro N; induction N using Nat.strong_induction_on with
  | h N ih =>
    intro S hN hgap; cases N with
    | zero => simp [eq_empty_iff_forall_notMem.mpr fun x hx => by have:=hN x hx; omega]
    | succ n =>
      rw [gapDpVal,if_neg (by omega)]
      by_cases hn : n∈S
      · rw [←insert_erase hn,sum_insert (notMem_erase n S)]
        have hsub : ∀ x∈S.erase n, x< n+1-G := fun x hx => by
          have ⟨hne,hxS⟩:=mem_erase.mp hx; have:=hN x hxS; have:=hgap x hxS n hn (by omega); omega
        exact (Nat.add_le_add_left (ih (n+1-G) (by omega) (S.erase n) hsub fun x hx y hy => hgap x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)) (f n)).trans (le_max_left _ _)
      · exact (ih n (Nat.lt_succ_self n) S (fun x hx => by have:=hN x hx; have : x≠n := fun h => hn (h ▸ hx); omega) hgap).trans (le_max_right _ _)

def gapDpStep (f : ℕ → ℕ) (G : ℕ) (acc : List ℕ) (n : ℕ) : List ℕ :=
  max (f n + if n+1< G then 0 else (acc.drop (G-1)).headD 0) (acc.headD 0) :: acc
def gapDpList (f : ℕ → ℕ) (G : ℕ) : ℕ → List ℕ | 0 => [0] | n+1 => gapDpStep f G (gapDpList f G n) n

theorem gapDpList_drop_head (f : ℕ → ℕ) {G : ℕ} (hG : 1≤ G) :
    ∀ k i, i≤ k → ((gapDpList f G k).drop i).headD 0 = gapDpVal f G (k-i) := by
  intro k; induction k with
  | zero => intro i hi; rw [show i=0 by omega]; simp [gapDpList,gapDpVal]
  | succ n ih =>
    intro i hi; cases i with
    | zero =>
      simp only [List.drop_zero,gapDpList,gapDpStep,List.headD_cons,Nat.sub_zero,gapDpVal,if_neg (show G≠0 by omega)]
      rw [show (gapDpList f G n).headD 0 = gapDpVal f G n by simpa using ih 0 (Nat.zero_le n)]
      split_ifs with hlt
      · rw [show n+1-G=0 by omega,gapDpVal]
      · have hb:=ih (G-1) (by omega); rw [show n-(G-1)=n+1-G by omega] at hb; rw [hb]
    | succ j => simp only [gapDpList,gapDpStep,List.drop_succ_cons,Nat.succ_sub_succ]; exact ih j (by omega)

def mgs1Tbl (g : ℕ) : ℕ :=
  if Nat.ble g 4 then (if Nat.ble g 2 then (if Nat.ble g 1 then 285 else 165) else (if Nat.ble g 3 then 126 else 107))
  else (if Nat.ble g 6 then (if Nat.ble g 5 then 97 else 90) else (if Nat.ble g 7 then 85 else (if Nat.ble g 8 then 82 else 81)))
def mgs2Tbl (g : ℕ) : ℕ :=
  (if Nat.ble g 32 then (if Nat.ble g 13 then (if Nat.ble g 6 then (if Nat.ble g 3 then (if Nat.ble g 1 then 81225 else (if Nat.ble g 2 then 47025 else 35910)) else (if Nat.ble g 4 then 30211 else (if Nat.ble g 5 then 27645 else 23094))) else (if Nat.ble g 10 then (if Nat.ble g 7 then 23089 else (if Nat.ble g 8 then 23086 else 23085)) else (if Nat.ble g 11 then 16717 else (if Nat.ble g 12 then 14788 else 13563)))) else (if Nat.ble g 24 then (if Nat.ble g 21 then (if Nat.ble g 14 then 13385 else (if Nat.ble g 20 then 13365 else 11271)) else (if Nat.ble g 22 then 10454 else (if Nat.ble g 23 then 10242 else 10231))) else (if Nat.ble g 27 then (if Nat.ble g 25 then 10222 else (if Nat.ble g 26 then 10215 else 10210)) else (if Nat.ble g 30 then (if Nat.ble g 28 then 10207 else 10206) else (if Nat.ble g 31 then 9306 else 8782))))) else (if Nat.ble g 71 then (if Nat.ble g 51 then (if Nat.ble g 40 then (if Nat.ble g 33 then 8730 else (if Nat.ble g 34 then 8686 else 8667)) else (if Nat.ble g 41 then 8210 else (if Nat.ble g 50 then 7857 else 7585))) else (if Nat.ble g 61 then (if Nat.ble g 52 then 7345 else (if Nat.ble g 60 then 7290 else 7137)) else (if Nat.ble g 62 then 7002 else (if Nat.ble g 70 then 6885 else 6817)))) else (if Nat.ble g 82 then (if Nat.ble g 74 then (if Nat.ble g 72 then 6757 else (if Nat.ble g 73 then 6705 else 6661)) else (if Nat.ble g 80 then 6642 else (if Nat.ble g 81 then 6625 else 6610))) else (if Nat.ble g 85 then (if Nat.ble g 83 then 6597 else (if Nat.ble g 84 then 6586 else 6577)) else (if Nat.ble g 87 then (if Nat.ble g 86 then 6570 else 6565) else (if Nat.ble g 88 then 6562 else 6561))))))

theorem mgs1_tbl_ok : ∀ G : Fin 10, (gapDpList (lowSq 1) (G.1+1) 10).headD 0 = mgs1Tbl (G.1+1) := by decide +kernel
theorem mgs2_tbl_ok : ∀ G : Fin 100, (gapDpList (lowSq 2) (G.1+1) 100).headD 0 = mgs2Tbl (G.1+1) := by decide +kernel

theorem gap_dp_mgs1 {G : ℕ} (h1 : 1≤ G) (h2 : G≤10) : gapDpVal (lowSq 1) G 10 = mgs1Tbl G := by
  have h:=gapDpList_drop_head (lowSq 1) h1 10 0 (Nat.zero_le _); simp only [List.drop_zero,Nat.sub_zero] at h
  rw [←h]; simpa [show G-1+1=G by omega] using mgs1_tbl_ok ⟨G-1,by omega⟩

theorem gap_dp_mgs2 {G : ℕ} (h1 : 1≤ G) (h2 : G≤100) : gapDpVal (lowSq 2) G 100 = mgs2Tbl G := by
  have h:=gapDpList_drop_head (lowSq 2) h1 100 0 (Nat.zero_le _); simp only [List.drop_zero,Nat.sub_zero] at h
  rw [←h]; simpa [show G-1+1=G by omega] using mgs2_tbl_ok ⟨G-1,by omega⟩

-- 3. Low-square bounds for all 6 modes
def sqCapFast (p w : ℕ) : ℕ :=
  if p=2 then match w with | 0=>1 | 1=>120 | 2=>16200 | 3=>2230020 | 4=>319644720 | _=>165^(w-4)*319644720
  else match w with | 0=>1 | 1=>25 | 2=>1325 | 3=>93125 | 4=>4067525 | _=>97^(w-4)*4067525

theorem sum_step_mul (step k r : ℕ) (hr : r< step) (f : ℕ → ℕ) :
    (∑ z∈range (k*step), if z%step=r then f z else 0) = ∑ t∈range k, f (t*step+r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]; congr 1
    have hc : (∑ j∈range step, if (k*step+j)%step=r then f (k*step+j) else 0) = ∑ j∈range step, if j=r then f (k*step+j) else 0 :=
      sum_congr rfl fun j hj => by rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (mem_range.mp hj)]
    rw [hc]; simp [mem_range.mpr hr]

theorem suffix_mass_fast (p k : ℕ) (hdvd : p^k∣10^k) :
    suffixSquareMass p k = ∑ t∈range (10^k/p^k), (lowProduct k (t*p^k))^2 := by
  unfold suffixSquareMass; have hpos : 0< p^k := Nat.pos_of_dvd_of_pos hdvd (by positivity)
  conv_lhs => rw [←Nat.div_mul_cancel hdvd]
  rw [show (∑ z∈range ((10^k/p^k)*p^k), if p^k∣z then (lowProduct k z)^2 else 0) =
    ∑ z∈range ((10^k/p^k)*p^k), if z%p^k=0 then (lowProduct k z)^2 else 0 from sum_congr rfl fun _ _ => by simp [Nat.dvd_iff_mod_eq_zero]]
  simpa using sum_step_mul (p^k) (10^k/p^k) 0 hpos fun z => (lowProduct k z)^2

theorem s2_vals : suffixSquareMass 2 0=1 ∧ suffixSquareMass 2 1=120 ∧ suffixSquareMass 2 2=16200 ∧
    suffixSquareMass 2 3=2230020 ∧ suffixSquareMass 2 4=319644720 := by
  rw [suffix_mass_fast 2 0 (by decide),suffix_mass_fast 2 1 (by decide),suffix_mass_fast 2 2 (by decide),
    suffix_mass_fast 2 3 (by decide),suffix_mass_fast 2 4 (by decide)]; decide +kernel

theorem s5_vals : suffixSquareMass 5 0=1 ∧ suffixSquareMass 5 1=25 ∧ suffixSquareMass 5 2=1325 ∧
    suffixSquareMass 5 3=93125 ∧ suffixSquareMass 5 4=4067525 := by
  rw [suffix_mass_fast 5 0 (by decide),suffix_mass_fast 5 1 (by decide),suffix_mass_fast 5 2 (by decide),
    suffix_mass_fast 5 3 (by decide),suffix_mass_fast 5 4 (by decide)]; decide +kernel

theorem sqCapFast_eq {p w : ℕ} (hp : p=2 ∨ p=5) : sqCapFast p w = squareCap p w := by
  rcases hp with rfl | rfl
  · by_cases hw : w≤4
    · interval_cases w <;> simp [sqCapFast,squareCap,s2_vals]
    · simp only [sqCapFast,squareCap,hw,if_true,if_false]
      match w, hw with | 0,h|1,h|2,h|3,h|4,h => omega | _+5,_ => simp [s2_vals]
  · by_cases hw : w≤4
    · interval_cases w <;> simp [sqCapFast,squareCap,s5_vals]
    · simp only [sqCapFast,squareCap,hw,show (5:ℕ)≠2 by decide,if_false]
      match w, hw with | 0,h|1,h|2,h|3,h|4,h => omega | _+5,_ => simp [s5_vals]

theorem residue_mass_lift {P : ℕ → Prop} [DecidablePred P] {w0 W : ℕ}
    (hle : w0≤ W) (hper : ∀ z, P z ↔ P (z%10^w0)) :
    (∑ z∈range (10^W), if P z then (lowProduct W z)^2 else 0) =
      285^(W-w0)*(∑ z∈range (10^w0), if P z then (lowProduct w0 z)^2 else 0) := by
  obtain ⟨k,rfl⟩ : ∃ k, W=w0+k := ⟨W-w0,by omega⟩; clear hle; rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.add_assoc,pow_succ' 10,digit_rectangle,pow_succ' 285,Nat.mul_assoc,←ih,mul_sum]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨c,hc⟩ := pow_dvd_pow 10 (Nat.le_add_right w0 k)
    have htest (d : ℕ) : P (d*10^(w0+k)+z) ↔ P z := by
      rw [hper,hper z,hc,show d*(10^w0*c)+z=z+(d*c)*10^w0 by ring,Nat.add_mul_mod_self_right]
    by_cases hpz : P z
    · rw [if_pos hpz,←(by decide : (∑ d∈range 10,d^2)=285),sum_mul]
      exact sum_congr rfl fun d hd => by rw [if_pos ((htest d).mpr hpz),high_low_product _ _ _ (mem_range.mp hz),Nat.mod_eq_of_lt (mem_range.mp hd),mul_pow]
    · simp only [if_neg hpz,mul_zero]; exact sum_eq_zero fun d _ => if_neg fun h => hpz ((htest d).mp h)

theorem mode_bases :
    (∑ z∈range 10, if Nat.Coprime z 10 then (lowProduct 1 z)^2 else 0) = 140 ∧
    (∑ z∈range 10, if 2∣z ∧ ¬5∣z then (lowProduct 1 z)^2 else 0) = 120 ∧
    (∑ z∈range 100, if 2∣z ∧ ¬4∣z ∧ ¬5∣z then (lowProduct 2 z)^2 else 0) = 18000 ∧
    (∑ z∈range 100, if 4∣z ∧ ¬5∣z then (lowProduct 2 z)^2 else 0) = 16200 := by decide +kernel

theorem mode2_base3 : (∑ z∈range 1000, if 4∣z ∧ ¬8∣z ∧ ¬5∣z then (lowProduct 3 z)^2 else 0) = 2386980 := by
  have hc : (∑ z∈range (125*8), if 4∣z ∧ ¬8∣z ∧ ¬5∣z then (lowProduct 3 z)^2 else 0) =
      ∑ z∈range (125*8), if z%8=4 then (if ¬5∣z then (lowProduct 3 z)^2 else 0) else 0 := by
    refine sum_congr rfl fun z _ => ?_
    by_cases h : z%8=4
    · simp [h,show 4∣z by omega,show ¬8∣z by omega]
    · simp only [h,↓reduceIte]
      split_ifs with h'
      · omega
      · rfl
  rw [show (1000:ℕ)=125*8 by decide,hc,sum_step_mul 8 125 4 (by decide)]; decide +kernel

theorem mode3_base3 : (∑ z∈range 1000, if 8∣z ∧ ¬5∣z then (lowProduct 3 z)^2 else 0) = 2230020 := by
  have hc : (∑ z∈range (125*8), if 8∣z ∧ ¬5∣z then (lowProduct 3 z)^2 else 0) =
      ∑ z∈range (125*8), if z%8=0 then (if ¬5∣z then (lowProduct 3 z)^2 else 0) else 0 := by
    refine sum_congr rfl fun z _ => ?_
    by_cases h : z%8=0
    · simp [h,Nat.dvd_iff_mod_eq_zero.mpr h]
    · simp only [h,↓reduceIte]
      split_ifs with h'
      · omega
      · rfl
  rw [show (1000:ℕ)=125*8 by decide,hc,sum_step_mul 8 125 0 (by decide)]; decide +kernel

theorem mode3_base4 : (∑ z∈range 10000, if 8∣z ∧ ¬16∣z ∧ ¬5∣z then (lowProduct 4 z)^2 else 0) = 315910980 := by
  have hc : (∑ z∈range (625*16), if 8∣z ∧ ¬16∣z ∧ ¬5∣z then (lowProduct 4 z)^2 else 0) =
      ∑ z∈range (625*16), if z%16=8 then (if ¬5∣z then (lowProduct 4 z)^2 else 0) else 0 := by
    refine sum_congr rfl fun z _ => ?_
    by_cases h : z%16=8
    · simp [h,show 8∣z by omega,show ¬16∣z by omega]
    · simp only [h,↓reduceIte]
      split_ifs with h'
      · omega
      · rfl
  rw [show (10000:ℕ)=625*16 by decide,hc,sum_step_mul 16 625 8 (by decide)]; decide +kernel

def mode45Max (p gq W Dseg : ℕ) : List ℕ → ℕ
  | [] => 0
  | k::ks => natMax ((Dseg/(gq*(10^W/p^k))+1)*285^(W-k)*sqCapFast p k) (mode45Max p gq W Dseg ks)

theorem le_mode45Max {p gq W Dseg k : ℕ} {ks : List ℕ} (hk : k∈ks) :
    (Dseg/(gq*(10^W/p^k))+1)*285^(W-k)*sqCapFast p k ≤ mode45Max p gq W Dseg ks := by
  induction ks with
  | nil => simp at hk
  | cons a r ih =>
    simp only [mode45Max]
    rcases List.mem_cons.mp hk with rfl|hr
    · exact le_natMax_left _ _
    · exact (ih hr).trans (le_natMax_right _ _)

def exactLowSq (mode gq param W Dseg : ℕ) : ℕ :=
  match mode with
  | 0 => (Dseg/(gq*10^W)+1)*140*285^(W-1)
  | 1 => (Dseg/(gq*(10^W/2))+1)*(if W=1 then 120 else 18000*285^(W-2))
  | 2 => (Dseg/(gq*(10^W/4))+1)*(if W=2 then 16200 else 2386980*285^(W-3))
  | 3 => (Dseg/(gq*(10^W/8))+1)*(if W=3 then 2230020 else 315910980*285^(W-4))
  | 4 => mode45Max 2 gq W Dseg (if W< param then [W] else List.range' param (W+1-param))
  | _ => mode45Max 5 gq W Dseg (if W< param then [W] else List.range' param (W+1-param))

def modeValidW (mode W : ℕ) : Bool := match mode with | 2 => Nat.ble 2 W | 3 => Nat.ble 3 W | _ => Nat.ble 1 W

def SliceModeOk (n : ℕ) (B : Finset ℕ) (mode param : ℕ) : Prop :=
  match mode with
  | 0 => ∀ q∈B, Nat.Coprime (n/q) 10
  | 1 => ∀ q∈B, 2∣n/q ∧ ¬4∣n/q ∧ ¬5∣n/q
  | 2 => ∀ q∈B, 4∣n/q ∧ ¬8∣n/q ∧ ¬5∣n/q
  | 3 => ∀ q∈B, 8∣n/q ∧ ¬16∣n/q ∧ ¬5∣n/q
  | 4 => ∃ k, param≤ k ∧ ∀ q∈B, 2^k∣n/q ∧ ¬2^(k+1)∣n/q ∧ ¬5∣n/q
  | _ => ∃ k, param≤ k ∧ ∀ q∈B, 5^k∣n/q ∧ ¬5^(k+1)∣n/q ∧ ¬2∣n/q

theorem cofactor_span_fiber_card {n W gq gt Dseg y : ℕ} {S : Finset ℕ}
    (hgq : 1≤ gq) (hgt : gq≤ gt) (hd : ∀ q∈S, q∣n) (hdiv : ∀ q∈S, gt∣q)
    (hspan : ∀ q1∈S, ∀ q2∈S, q1≤ q2 → q2-q1≤ Dseg) (gy : ℕ) (hgy : (10^W).gcd y = gy) :
    (S.filter fun q => n/q%10^W=y).card ≤ Dseg/(gq*(10^W/gy))+1 := by
  let M:=10^W; let m:=M/gy; let F:=S.filter fun q => n/q%M=y
  rcases F.eq_empty_or_nonempty with he | hne
  · change F.card≤_; rw [he]; simp
  have hMp : 0< M := by dsimp [M]; positivity
  have hmp : 0 < m := Nat.div_pos (Nat.le_of_dvd hMp (hgy ▸ Nat.gcd_dvd_left M y)) (hgy ▸ Nat.gcd_pos_of_pos_left y hMp)
  have hgtp : 0< gt := by omega
  let q0:=F.min' hne; have hq0F : q0∈F := min'_mem F hne; have hq0S : q0∈S := (mem_filter.mp hq0F).1
  have hdn : gt∣n := (hdiv q0 hq0S).trans (hd q0 hq0S)
  have hprod (q : ℕ) (hq : q∈S) : (q/gt)*(n/q)=n/gt := Nat.eq_of_mul_eq_mul_left hgtp (by
    rw [←Nat.mul_assoc,Nat.mul_div_cancel' (hdiv q hq),Nat.mul_div_cancel' (hd q hq),Nat.mul_div_cancel' hdn])
  have hmy (q : ℕ) (hq : q∈F) : (q/gt)*y ≡ n/gt [MOD M] := by
    have ⟨hqS,hqy⟩:=mem_filter.mp hq
    simpa only [hprod q hqS] using (hqy ▸ Nat.mod_modEq (n/q) M : y ≡ n/q [MOD M]).mul_left (q/gt)
  have hmm (q : ℕ) (hq : q∈F) : q/gt ≡ q0/gt [MOD m] := by
    simpa only [M,m,hgy] using Nat.ModEq.cancel_right_div_gcd hMp ((hmy q hq).trans (hmy q0 hq0F).symm)
  have hcard : F.card ≤ (range (Dseg/(gq*m)+1)).card := by
    apply card_le_card_of_injOn fun q => (q/gt-q0/gt)/m
    · intro q hq
      have hqS:=(mem_filter.mp hq).1; have hle:=min'_le F q hq
      have hmul : gt*(q/gt-q0/gt)≤ Dseg := by rw [Nat.mul_sub,Nat.mul_div_cancel' (hdiv q hqS),Nat.mul_div_cancel' (hdiv q0 hq0S)]; exact hspan q0 hq0S q hqS hle
      have h1 : q/gt-q0/gt≤ Dseg/gt := (Nat.le_div_iff_mul_le hgtp).mpr (by rwa [Nat.mul_comm])
      have h2 : (q/gt-q0/gt)/m≤ Dseg/(gt*m) := by rw [←Nat.div_div_eq_div_mul]; exact Nat.div_le_div_right h1
      have h3 : Dseg/(gt*m)≤ Dseg/(gq*m) := Nat.div_le_div_left (Nat.mul_le_mul_right m hgt) (Nat.mul_pos (by omega) hmp)
      exact mem_range.mpr (Nat.lt_succ_of_le (h2.trans h3))
    · intro q1 hq1 q2 hq2 heq
      have hle1 : q0/gt≤ q1/gt := Nat.div_le_div_right (min'_le F q1 hq1)
      have hle2 : q0/gt≤ q2/gt := Nat.div_le_div_right (min'_le F q2 hq2)
      have hd1 : m∣q1/gt-q0/gt := (Nat.modEq_iff_dvd' hle1).mp (hmm q1 hq1).symm
      have hd2 : m∣q2/gt-q0/gt := (Nat.modEq_iff_dvd' hle2).mp (hmm q2 hq2).symm
      have hsub : q1/gt-q0/gt=q2/gt-q0/gt := by rw [←Nat.mul_div_cancel' hd1,←Nat.mul_div_cancel' hd2]; exact congrArg (m*·) heq
      rw [←Nat.mul_div_cancel' (hdiv q1 (mem_filter.mp hq1).1),←Nat.mul_div_cancel' (hdiv q2 (mem_filter.mp hq2).1),show q1/gt=q2/gt by omega]
  simpa [F,M,m] using hcard

theorem sum_low_sq_via_pred {n W gq gt Dseg gy : ℕ} {S : Finset ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hgq : 1≤ gq) (hgt : gq≤ gt) (hd : ∀ q∈S, q∣n) (hdiv : ∀ q∈S, gt∣q)
    (hspan : ∀ q1∈S, ∀ q2∈S, q1≤ q2 → q2-q1≤ Dseg)
    (hP : ∀ q∈S, P (n/q%10^W)) (hgy : ∀ y∈range (10^W), P y → (10^W).gcd y=gy) :
    (∑ q∈S, (lowProduct W (n/q))^2) ≤ (Dseg/(gq*(10^W/gy))+1)*(∑ y∈range (10^W), if P y then (lowProduct W y)^2 else 0) := by
  let M:=10^W; have hMp : 0< M := by dsimp [M]; positivity
  calc _ = ∑ q∈S, ∑ y∈range M, if n/q%M=y then (lowProduct W y)^2 else 0 := sum_congr rfl fun q _ => by simp [mem_range.mpr (Nat.mod_lt (n/q) hMp),M,low_product_residue]
    _ = ∑ y∈range M, ∑ q∈S, if n/q%M=y then (lowProduct W y)^2 else 0 := sum_comm
    _ ≤ ∑ y∈range M, (Dseg/(gq*(M/gy))+1)*(if P y then (lowProduct W y)^2 else 0) := sum_le_sum fun y hy => by
      rw [←sum_filter]; by_cases hPy : P y
      · rw [if_pos hPy]; simpa using Nat.mul_le_mul_right ((lowProduct W y)^2) (cofactor_span_fiber_card hgq hgt hd hdiv hspan gy (hgy y hy hPy))
      · rw [if_neg hPy,mul_zero,show S.filter (fun q => n/q%M=y)=∅ from eq_empty_iff_forall_notMem.mpr fun q hq => hPy ((mem_filter.mp hq).2 ▸ hP q (mem_filter.mp hq).1)]; simp
    _ = _ := (mul_sum ..).symm

theorem gcd_pow10_of_prime_pow {p r W k y : ℕ} (hp : Nat.Prime p) (hpr : p*r=10)
    (hnotr : ¬r∣y) (hkW : k≤ W) (hdiv : p^k∣y) (hmax : k=W ∨ ¬p^(k+1)∣y) : (10^W).gcd y = p^k := by
  have h10 : 10^W=p^W*r^W := by rw [←hpr,mul_pow]
  have hrp : Nat.Prime r := by
    have : (p=2 ∧ r=5) ∨ (p=5 ∧ r=2) := by
      have:=hp.two_le; have:=Nat.le_of_dvd (by decide) ⟨r,hpr.symm⟩
      interval_cases p <;> first | omega | exact absurd hp (by decide)
    rcases this with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  rw [h10,Nat.Coprime.gcd_mul_right_cancel (p^W) ((hrp.coprime_iff_not_dvd.mpr hnotr).pow_left W)]
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (pow_dvd_pow p hkW) hdiv)
  obtain ⟨a,ha,hEq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p^W) y)
  rw [hEq]; apply pow_dvd_pow p
  rcases hmax with rfl | hnot; exact ha
  by_contra! hgt; exact hnot ((pow_dvd_pow p hgt).trans (hEq ▸ Nat.gcd_dvd_right (p^W) y))

theorem low_sq_mode_45 {n W gq gt p r param Dseg : ℕ} {S : Finset ℕ}
    (hp25 : (p=2 ∧ r=5) ∨ (p=5 ∧ r=2)) (hgq : 1≤ gq) (hgt : gq≤ gt) (hW1 : 1≤ W)
    (hd : ∀ q∈S, q∣n) (hdiv : ∀ q∈S, gt∣q) (hspan : ∀ q1∈S, ∀ q2∈S, q1≤ q2 → q2-q1≤ Dseg)
    (hmode : ∃ kt, param≤ kt ∧ ∀ q∈S, p^kt∣n/q ∧ ¬p^(kt+1)∣n/q ∧ ¬r∣n/q) :
    (∑ q∈S, (lowProduct W (n/q))^2) ≤ mode45Max p gq W Dseg (if W< param then [W] else List.range' param (W+1-param)) := by
  have hp : Nat.Prime p := by rcases hp25 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hpr : p*r=10 := by rcases hp25 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hpten : p∣10 := ⟨r,hpr.symm⟩; have hrten : r∣10 := ⟨p,by rw [Nat.mul_comm,hpr]⟩
  have hp25' : p=2 ∨ p=5 := by rcases hp25 with ⟨rfl,_⟩|⟨rfl,_⟩; exact Or.inl rfl; exact Or.inr rfl
  obtain ⟨kt,hkt,hspec⟩ := hmode; let k:=min kt W; have hkW : k≤ W := min_le_right kt W
  have hrd : r∣10^W := hrten.trans (dvd_pow_self 10 (by omega))
  have hpkd : p^k∣10^W := (pow_dvd_pow p hkW).trans (pow_dvd_pow_of_dvd hpten W)
  let P := fun y : ℕ => p^k∣y ∧ (k=W ∨ ¬p^(k+1)∣y) ∧ ¬r∣y
  have hP : ∀ q∈S, P (n/q%10^W) := fun q hq => by
    obtain ⟨h1,h2,h3⟩ := hspec q hq
    refine ⟨(Nat.dvd_mod_iff hpkd).mpr ((pow_dvd_pow p (min_le_left kt W)).trans h1),?_,fun h => h3 ((Nat.dvd_mod_iff hrd).mp h)⟩
    by_cases hlt : k< W
    · right; have hkeq : k=kt := by dsimp [k]; omega
      exact fun h => h2 (hkeq ▸ (Nat.dvd_mod_iff ((pow_dvd_pow p hlt).trans (pow_dvd_pow_of_dvd hpten W))).mp h)
    · left; omega
  have h1 := sum_low_sq_via_pred (P:=P) hgq hgt hd hdiv hspan hP fun y _ ⟨a,b,c⟩ => gcd_pow10_of_prime_pow hp hpr c hkW a b
  have hmass : (∑ y∈range (10^W), if P y then (lowProduct W y)^2 else 0) ≤ 285^(W-k)*sqCapFast p k := by
    have hle1 : (∑ y∈range (10^W), if P y then (lowProduct W y)^2 else 0) ≤ restrictedSquares p k W := by
      refine sum_le_sum fun y _ => ?_
      by_cases h : P y
      · rw [if_pos h,if_pos h.1]
      · rw [if_neg h]; exact Nat.zero_le _
    have heq:=restricted_squares_eq p k (W-k) hpten; rw [Nat.add_sub_of_le hkW] at heq
    exact hle1.trans (by rw [heq,sqCapFast_eq hp25']; exact Nat.mul_le_mul_left _ (square_cap_valid hp25'))
  have hmem : k∈(if W< param then [W] else List.range' param (W+1-param)) := by
    split_ifs with hlt
    · simp [k,show min kt W=W by omega]
    · simp only [List.mem_range'_1,k]; omega
  exact h1.trans ((Nat.mul_le_mul_left _ hmass).trans (by rw [←Nat.mul_assoc]; exact le_mode45Max hmem))

theorem low_sq_2exact {n W gq gt e Dseg baseE baseG : ℕ} {S : Finset ℕ}
    (hgq : 1≤ gq) (hgt : gq≤ gt) (he : 1≤ e) (hWe : e≤ W)
    (hd : ∀ q∈S, q∣n) (hdiv : ∀ q∈S, gt∣q) (hspan : ∀ q1∈S, ∀ q2∈S, q1≤ q2 → q2-q1≤ Dseg)
    (hmode : ∀ q∈S, 2^e∣n/q ∧ ¬2^(e+1)∣n/q ∧ ¬5∣n/q)
    (hbE : (∑ z∈range (10^e), if 2^e∣z ∧ ¬5∣z then (lowProduct e z)^2 else 0) = baseE)
    (hbG : (∑ z∈range (10^(e+1)), if 2^e∣z ∧ ¬2^(e+1)∣z ∧ ¬5∣z then (lowProduct (e+1) z)^2 else 0) = baseG) :
    (∑ q∈S, (lowProduct W (n/q))^2) ≤ (Dseg/(gq*(10^W/2^e))+1)*(if W=e then baseE else baseG*285^(W-(e+1))) := by
  have h5d : 5∣10^W := (by decide : 5∣10).trans (dvd_pow_self 10 (by omega))
  have h2ed : 2^e∣10^W := (pow_dvd_pow 2 hWe).trans (pow_dvd_pow_of_dvd (by decide : 2∣10) W)
  by_cases hWeq : W=e
  · subst hWeq
    have h1 := sum_low_sq_via_pred (P:=fun y => 2^W∣y ∧ ¬5∣y) hgq hgt hd hdiv hspan
      (fun q hq => ⟨(Nat.dvd_mod_iff h2ed).mpr (hmode q hq).1,fun h => (hmode q hq).2.2 ((Nat.dvd_mod_iff h5d).mp h)⟩)
      (fun y _ ⟨a,b⟩ => gcd_pow10_of_prime_pow Nat.prime_two (by decide) b (le_refl W) a (Or.inl rfl))
    simpa only [hbE,if_true] using h1
  · have hW1 : e+1≤ W := by omega
    have h2e1d : 2^(e+1)∣10^W := (pow_dvd_pow 2 hW1).trans (pow_dvd_pow_of_dvd (by decide : 2∣10) W)
    have h1 := sum_low_sq_via_pred (P:=fun y => 2^e∣y ∧ ¬2^(e+1)∣y ∧ ¬5∣y) hgq hgt hd hdiv hspan
      (fun q hq => ⟨(Nat.dvd_mod_iff h2ed).mpr (hmode q hq).1,fun h => (hmode q hq).2.1 ((Nat.dvd_mod_iff h2e1d).mp h),fun h => (hmode q hq).2.2 ((Nat.dvd_mod_iff h5d).mp h)⟩)
      (fun y _ ⟨a,b,c⟩ => gcd_pow10_of_prime_pow Nat.prime_two (by decide) c hWe a (Or.inr b))
    have hd1 : 2^e∣10^(e+1) := (pow_dvd_pow 2 (Nat.le_succ e)).trans (pow_dvd_pow_of_dvd (by decide : 2∣10) (e+1))
    have hd2 : 2^(e+1)∣10^(e+1) := pow_dvd_pow_of_dvd (by decide : 2∣10) (e+1)
    have hd5 : 5∣10^(e+1) := (by decide : 5∣10).trans (dvd_pow_self 10 (by omega))
    have hlift := residue_mass_lift (P:=fun y => 2^e∣y ∧ ¬2^(e+1)∣y ∧ ¬5∣y) hW1 (fun z => by simp only [Nat.dvd_mod_iff hd1,Nat.dvd_mod_iff hd2,Nat.dvd_mod_iff hd5])
    rw [hlift,hbG] at h1; simpa only [hWeq,if_false,Nat.mul_comm (285^(W-(e+1))) baseG] using h1

theorem slice_low_squares_le {n W gq gt mode param Dseg : ℕ} {S : Finset ℕ}
    (hgq : 1≤ gq) (hgt : gq≤ gt) (hW : modeValidW mode W = true)
    (hd : ∀ q∈S, q∣n) (hdiv : ∀ q∈S, gt∣q) (hspan : ∀ q1∈S, ∀ q2∈S, q1≤ q2 → q2-q1≤ Dseg)
    (hmode : SliceModeOk n S mode param) :
    (∑ q∈S, (lowProduct W (n/q))^2) ≤ exactLowSq mode gq param W Dseg := by
  match mode with
  | 0 =>
    have hW1 : 1≤ W := Nat.ble_eq.mp hW
    have h1 := sum_low_sq_via_pred (P:=fun y => Nat.Coprime y 10) hgq hgt hd hdiv hspan
      (fun q hq => by rw [coprime_ten_mod,Nat.mod_mod_of_dvd _ (dvd_pow_self 10 (by omega)),←coprime_ten_mod]; exact hmode q hq)
      (fun y _ hy => hy.symm.pow_left W)
    have hlift := residue_mass_lift (P:=fun y => Nat.Coprime y 10) hW1 fun z => by simp [coprime_ten_mod]
    rw [pow_one,mode_bases.1] at hlift; rw [hlift,Nat.div_one] at h1
    simpa only [exactLowSq,Nat.mul_assoc,Nat.mul_comm (285^(W-1)) 140] using h1
  | 1 => exact low_sq_2exact (e:=1) hgq hgt (le_refl 1) (Nat.ble_eq.mp hW) hd hdiv hspan (by simpa [SliceModeOk] using hmode) (by simpa using mode_bases.2.1) (by simpa using mode_bases.2.2.1)
  | 2 => exact low_sq_2exact (e:=2) hgq hgt (by decide) (Nat.ble_eq.mp hW) hd hdiv hspan (by simpa [SliceModeOk] using hmode) (by simpa using mode_bases.2.2.2) (by simpa using mode2_base3)
  | 3 => exact low_sq_2exact (e:=3) hgq hgt (by decide) (Nat.ble_eq.mp hW) hd hdiv hspan (by simpa [SliceModeOk] using hmode) (by simpa using mode3_base3) (by simpa using mode3_base4)
  | 4 => exact low_sq_mode_45 (Or.inl ⟨rfl,rfl⟩) hgq hgt (Nat.ble_eq.mp hW) hd hdiv hspan hmode
  | _+5 => exact low_sq_mode_45 (Or.inr ⟨rfl,rfl⟩) hgq hgt (Nat.ble_eq.mp hW) hd hdiv hspan hmode

-- 4. High-square bounds
def exactSumZ (a j gq v w : ℕ) : ℕ :=
  let Nv := copGCount (((a+1)*10^(j+1)-1)/(v*(v+1))) gq
  let G := (2*gq*v*v*10^w)/((a+1)*10^(j+1))
  if 1≤ G then min (if w=0 then 1 else if w=1 then mgs1Tbl (min G 10) else 285^(w-2)*mgs2Tbl (min G 100)) (Nv*81^w)
  else if w=0 then Nv else min (copGCount (((a+1)*10^(j+1)-1)/(v*v*10^w)) gq * 285^w) (Nv*81^w)

theorem lowProduct_le_pow9 (w z : ℕ) : lowProduct w z ≤ 9^w := by
  induction w generalizing z with | zero => simp [lowProduct] | succ w ih => rw [lowProduct,pow_succ']; exact Nat.mul_le_mul (by omega) (ih _)

theorem lowProduct_split (w1 w2 z : ℕ) : lowProduct (w1+w2) z = lowProduct w2 z * lowProduct w1 (z/10^w2) := by
  induction w2 generalizing z with | zero => simp [lowProduct] | succ w2 ih => rw [Nat.add_succ,lowProduct,lowProduct,ih (z/10),Nat.div_div_eq_div_mul,pow_succ' 10 w2,Nat.mul_assoc]

theorem q_span_seg {n a h j v1 v2 q1 q2 : ℕ} (hj : j+1≤ h) (hv1 : 1≤ v1) (hv12 : v1≤ v2) (nhi : n<(a+1)*10^h)
    (hd1 : q1∣n) (hd2 : q2∣n) (h10_1 : 10^j≤ q1) (h10_2 : q2<10^(j+1))
    (hvq1 : n/q1/10^(h-j-1)≤ v2) (hvq2 : v1≤ n/q2/10^(h-j-1)) (hle : q1≤ q2) :
    q2-q1 ≤ min (9*10^j-1) (((a+1)*10^(j+1)*(v2+1-v1)-1)/(v1*(v2+1))) := by
  apply le_min (by rw [pow_succ] at h10_2; omega)
  let sh:=h-j-1; have h10sh : 0<(10:ℕ)^sh := by positivity
  have h10h : (10:ℕ)^h=10^(j+1)*10^sh := by rw [←pow_add]; congr 1; dsimp [sh]; omega
  have hmul2 : q2*v1*10^sh ≤ n := by
    calc q2*v1*10^sh = q2*(v1*10^sh) := by ring
      _ ≤ q2*(n/q2) := Nat.mul_le_mul_left q2 ((Nat.le_div_iff_mul_le h10sh).mp hvq2)
      _ = n := Nat.mul_div_cancel' hd2
  have hmul1 : n < q1*(v2+1)*10^sh := by
    calc n = q1*(n/q1) := (Nat.mul_div_cancel' hd1).symm
      _ < q1*((v2+1)*10^sh) := Nat.mul_lt_mul_of_pos_left ((Nat.div_lt_iff_lt_mul h10sh).mp (Nat.lt_succ_of_le hvq1)) ((by positivity : 0<(10:ℕ)^j).trans_le h10_1)
      _ = q1*(v2+1)*10^sh := by ring
  have hA : (q2*v1*(v2+1))*10^sh ≤ (v2+1)*n := by
    calc (q2*v1*(v2+1))*10^sh = (v2+1)*(q2*v1*10^sh) := by ring
      _ ≤ (v2+1)*n := Nat.mul_le_mul_left _ hmul2
  have hB : v1*n < (q1*v1*(v2+1))*10^sh := by
    calc v1*n < v1*(q1*(v2+1)*10^sh) := Nat.mul_lt_mul_of_pos_left hmul1 (by omega)
      _ = (q1*v1*(v2+1))*10^sh := by ring
  have hsub : ((q2-q1)*(v1*(v2+1)))*10^sh < (v2+1-v1)*n := by
    have hL : (q2*v1*(v2+1))*10^sh = (q1*v1*(v2+1))*10^sh + ((q2-q1)*(v1*(v2+1)))*10^sh := by
      conv_lhs => rw [←Nat.add_sub_of_le hle]
      ring
    have hR : (v2+1)*n = v1*n + (v2+1-v1)*n := by
      conv_lhs => rw [←Nat.add_sub_of_le (show v1≤ v2+1 by omega)]
      ring
    omega
  have hlt_mul : ((q2-q1)*(v1*(v2+1)))*10^sh < ((a+1)*10^(j+1)*(v2+1-v1))*10^sh := by
    calc ((q2-q1)*(v1*(v2+1)))*10^sh < (v2+1-v1)*n := hsub
      _ ≤ (v2+1-v1)*((a+1)*10^h) := Nat.mul_le_mul_left _ nhi.le
      _ = ((a+1)*10^(j+1)*(v2+1-v1))*10^sh := by rw [h10h]; ring
  have hlt := Nat.lt_of_mul_lt_mul_right hlt_mul
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < v1*(v2+1))).mpr (by omega)

theorem gap_sum_via_dp {B : Finset ℕ} {g : ℕ → ℕ} {N G w : ℕ}
    (hG : 1≤ G) (hN : ∀ q∈B, g q < N) (hgap : ∀ q1∈B, ∀ q2∈B, q1< q2 → g q2+G ≤ g q1) :
    (∑ q∈B, (lowProduct w (g q))^2) ≤ gapDpVal (lowSq w) G N := by
  have hinj : Set.InjOn g ↑B := fun q1 h1 q2 h2 e => by
    rcases lt_trichotomy q1 q2 with h|h|h
    · have:=hgap q1 h1 q2 h2 h; omega
    · exact h
    · have:=hgap q2 h2 q1 h1 h; omega
  have hEq : (∑ q∈B, (lowProduct w (g q))^2) = ∑ x∈B.image g, lowSq w x := by rw [sum_image hinj]; rfl
  rw [hEq]; refine gap_dp_bound hG N (B.image g) (fun x hx => by obtain ⟨q,hq,rfl⟩:=mem_image.mp hx; exact hN q hq) ?_
  intro x hx y hy hxy; obtain ⟨q1,h1,rfl⟩:=mem_image.mp hx; obtain ⟨q2,h2,rfl⟩:=mem_image.mp hy
  rcases lt_trichotomy q1 q2 with h|rfl|h
  · have:=hgap q1 h1 q2 h2 h; omega
  · omega
  · exact hgap q2 h2 q1 h1 h

theorem fiber_v_high_sum_le {n a h j gq gt v w s : ℕ} {Bv : Finset ℕ}
    (hgq : 1≤ gq) (hgt : gq≤ gt) (hv : 1≤ v) (hs : s+w=h-j-1) (hj : j+1≤ h) (nhi : n<(a+1)*10^h)
    (hd : ∀ q∈Bv, q∣n) (hband : ∀ q∈Bv, 10^j≤ q ∧ q<10^(j+1)) (hdiv : ∀ q∈Bv, gt∣q)
    (hcop : ∀ q∈Bv, Nat.Coprime (q/gt) 10) (hv_eq : ∀ q∈Bv, n/q/10^(h-j-1)=v) :
    (∑ q∈Bv, (digitProd (n/q/10^s))^2) ≤ (digitProd v)^2 * exactSumZ a j gq v w := by
  let sh:=h-j-1
  have h10sh : 0<(10:ℕ)^sh := by positivity
  have h10s : 0<(10:ℕ)^s := by positivity
  have h10w : 0<(10:ℕ)^w := by positivity
  have h10h : (10:ℕ)^h=10^(j+1)*10^sh := by rw [←pow_add]; congr 1; dsimp [sh]; omega
  have h10sw : (10:ℕ)^sh=10^s*10^w := by rw [←pow_add,hs]
  let z (q : ℕ) := (n/q/10^s)%10^w
  have hdw (q : ℕ) (hq : q∈Bv) : (n/q/10^s)/10^w = v := by rw [Nat.div_div_eq_div_mul,←pow_add,hs]; exact hv_eq q hq
  have hfac (q : ℕ) (hq : q∈Bv) : (digitProd (n/q/10^s))^2 = (digitProd v)^2*(lowProduct w (z q))^2 := by
    have hge : 10^w ≤ n/q/10^s := (Nat.le_mul_of_pos_left (10^w) hv).trans ((Nat.le_div_iff_mul_le h10w).mp (hdw q hq).ge)
    rw [split_low_product w _ (by omega),hdw q hq,←low_product_residue w,mul_pow,Nat.mul_comm]
  rw [sum_congr rfl hfac,←mul_sum]; apply Nat.mul_le_mul_left
  let Dv:=((a+1)*10^(j+1)-1)/(v*(v+1)); let Nv:=copGCount Dv gq
  have hNv : Bv.card ≤ Nv := cop_g_card_le hgq hgt hdiv hcop fun q1 h1 q2 h2 hle =>
    (q_span_seg hj hv (le_refl v) nhi (hd q1 h1) (hd q2 h2) (hband q1 h1).1 (hband q2 h2).2 (hv_eq q1 h1).le (hv_eq q2 h2).ge hle).trans ((min_le_right _ _).trans_eq (by simp [Dv]))
  have htriv : (∑ q∈Bv, (lowProduct w (z q))^2) ≤ Nv*81^w := by
    calc (∑ q∈Bv, (lowProduct w (z q))^2)
        ≤ ∑ _q∈Bv, (9^w)^2 := sum_le_sum fun q _ => Nat.pow_le_pow_left (lowProduct_le_pow9 w (z q)) 2
      _ = Bv.card*81^w := by rw [sum_const,smul_eq_mul,←pow_mul,Nat.mul_comm w 2,pow_mul]; norm_num
      _ ≤ Nv*81^w := Nat.mul_le_mul_right _ hNv
  have hgap_id {q1 q2 : ℕ} (h1 : q1∈Bv) (h2 : q2∈Bv) (hle : q1≤ q2) : (q2-q1)*(v*v)*10^sh*10^sh ≤ n*(n/q1-n/q2) := by
    have heq : (q2-q1)*(n/q1)*(n/q2) = n*(n/q1-n/q2) := by
      calc (q2-q1)*(n/q1)*(n/q2) = q2*(n/q2)*(n/q1)-q1*(n/q1)*(n/q2) := by rw [Nat.sub_mul,Nat.sub_mul]; ring_nf
        _ = n*(n/q1)-n*(n/q2) := by rw [Nat.mul_div_cancel' (hd q2 h2),Nat.mul_div_cancel' (hd q1 h1)]
        _ = _ := (Nat.mul_sub ..).symm
    rw [←heq]
    have hv1 := (Nat.le_div_iff_mul_le h10sh).mp (hv_eq q1 h1).ge; have hv2 := (Nat.le_div_iff_mul_le h10sh).mp (hv_eq q2 h2).ge
    calc _ = (q2-q1)*(v*10^sh)*(v*10^sh) := by ring
      _ ≤ (q2-q1)*(n/q1)*(n/q2) := by gcongr
  let G := (2*gq*v*v*10^w)/((a+1)*10^(j+1)); unfold exactSumZ; change _ ≤ if 1≤ G then _ else _
  by_cases hG1 : 1≤ G
  · rw [if_pos hG1]
    have hz_gap : ∀ q1∈Bv, ∀ q2∈Bv, q1< q2 → z q2+G ≤ z q1 := fun q1 h1 q2 h2 hlt => by
      have odd (q : ℕ) (hq : q∈Bv) : q/gt%2=1 := by have:=Nat.prime_two.coprime_iff_not_dvd.mp ((hcop q hq).coprime_dvd_right (by decide : 2∣10)).symm; omega
      have hq1':=Nat.mul_div_cancel' (hdiv q1 h1); have hq2':=Nat.mul_div_cancel' (hdiv q2 h2)
      have hlt' : q1/gt< q2/gt := by by_contra! hge; have:=Nat.mul_le_mul_left gt hge; rw [hq1',hq2'] at this; omega
      have hdiff : 2*gq ≤ q2-q1 := by
        calc 2*gq ≤ gt*2 := by nlinarith
          _ ≤ gt*(q2/gt-q1/gt) := Nat.mul_le_mul_left gt (by have:=odd q1 h1; have:=odd q2 h2; omega)
          _ = q2-q1 := by rw [Nat.mul_sub,hq2',hq1']
      have hstep1 : G*((a+1)*10^(j+1))*10^s*10^sh ≤ n*(n/q1-n/q2) := by
        calc _ ≤ (2*gq*v*v*10^w)*10^s*10^sh := by have:=Nat.div_mul_le_self (2*gq*v*v*10^w) ((a+1)*10^(j+1)); gcongr
          _ = (2*gq)*(v*v)*10^sh*10^sh := by rw [h10sw]; ring
          _ ≤ (q2-q1)*(v*v)*10^sh*10^sh := by gcongr
          _ ≤ _ := hgap_id h1 h2 hlt.le
      have hstep2 : G*10^s ≤ n/q1-n/q2 := by
        by_contra! hlt_d
        have hlt_n := (Nat.mul_le_mul_left n hlt_d.le).trans_lt (Nat.mul_lt_mul_of_pos_right nhi (Nat.mul_pos (by omega) h10s))
        rw [h10h] at hlt_n
        have heq_g : G*((a+1)*10^(j+1))*10^s*10^sh=(a+1)*(10^(j+1)*10^sh)*(G*10^s) := by ring
        omega
      have hle_d : n/q2≤ n/q1 := Nat.div_le_div_left hlt.le ((by positivity : 0<(10:ℕ)^j).trans_le (hband q1 h1).1)
      have hdg := Nat.div_le_div_right (c:=10^s) (show n/q2+G*10^s≤ n/q1 by omega); rw [Nat.add_mul_div_right _ _ h10s] at hdg
      have hr1 : n/q1/10^s=v*10^w+z q1 := by rw [←hdw q1 h1]; exact (Nat.div_add_mod' _ _).symm
      have hr2 : n/q2/10^s=v*10^w+z q2 := by rw [←hdw q2 h2]; exact (Nat.div_add_mod' _ _).symm
      omega
    refine le_min ?_ htriv
    by_cases hw0 : w=0
    · subst hw0; rw [if_pos rfl]
      have h1 : Bv.card≤1 := by
        by_contra! hgt1; obtain ⟨q1,h1,q2,h2,hne⟩:=Finset.one_lt_card.mp hgt1
        rcases lt_or_gt_of_ne hne with h|h
        · have:=hz_gap q1 h1 q2 h2 h; simp [z] at this; omega
        · have:=hz_gap q2 h2 q1 h1 h; simp [z] at this; omega
      simpa [lowProduct] using h1
    · rw [if_neg hw0]; by_cases hw1 : w=1
      · subst hw1; rw [if_pos rfl,←gap_dp_mgs1 (by omega) (min_le_right G 10)]
        exact gap_sum_via_dp (by omega) (fun _ _ => Nat.mod_lt _ (by decide)) fun q1 h1 q2 h2 h => (Nat.add_le_add_left (min_le_left G 10) _).trans (hz_gap q1 h1 q2 h2 h)
      · rw [if_neg hw1]
        have hhi_m : ∀ q∈Bv, z q/100 ∈ range (10^(w-2)) := fun q _ => mem_range.mpr ((Nat.div_lt_iff_lt_mul (by decide : 0<100)).mpr ((Nat.mod_lt _ h10w).trans_eq (by rw [show w=(w-2)+2 by omega,pow_add]; norm_num)))
        have hsp (q : ℕ) : (lowProduct w (z q))^2 = (lowProduct (w-2) (z q/100))^2*(lowProduct 2 (z q%100))^2 := by
          have h1:=lowProduct_split (w-2) 2 (z q); rw [show w-2+2=w by omega,show (10:ℕ)^2=100 by decide] at h1; rw [h1,←low_product_residue 2,show (10:ℕ)^2=100 by decide,mul_pow,Nat.mul_comm]
        rw [←sum_fiberwise_of_maps_to hhi_m]
        calc _ = ∑ hi∈range (10^(w-2)), (lowProduct (w-2) hi)^2 * ∑ q∈Bv with z q/100=hi, (lowProduct 2 (z q%100))^2 :=
              sum_congr rfl fun hi _ => by rw [mul_sum]; exact sum_congr rfl fun q hq => by rw [hsp q,(mem_filter.mp hq).2]
          _ ≤ ∑ hi∈range (10^(w-2)), (lowProduct (w-2) hi)^2 * mgs2Tbl (min G 100) := sum_le_sum fun hi _ => Nat.mul_le_mul_left _ (by
              rw [←gap_dp_mgs2 (by omega) (min_le_right G 100)]
              refine gap_sum_via_dp (by omega) (fun _ _ => Nat.mod_lt _ (by decide)) fun q1 h1 q2 h2 hlt => ?_
              have hzg:=hz_gap q1 (mem_filter.mp h1).1 q2 (mem_filter.mp h2).1 hlt
              have hr1 : z q1=hi*100+z q1%100 := by rw [←(mem_filter.mp h1).2]; exact (Nat.div_add_mod' _ _).symm
              have hr2 : z q2=hi*100+z q2%100 := by rw [←(mem_filter.mp h2).2]; exact (Nat.div_add_mod' _ _).symm
              have := min_le_left G 100; omega)
          _ = 285^(w-2)*mgs2Tbl (min G 100) := by rw [←sum_mul,all_low_squares]
  · rw [if_neg hG1]
    by_cases hw0 : w=0
    · subst hw0; rw [if_pos rfl]; simpa [lowProduct] using hNv
    · rw [if_neg hw0]; refine le_min ?_ htriv
      let mu := copGCount (((a+1)*10^(j+1)-1)/(v*v*10^w)) gq
      rw [←sum_fiberwise_of_maps_to (fun q (_ : q∈Bv) => mem_range.mpr (Nat.mod_lt (n/q/10^s) h10w))]
      calc _ = ∑ u∈range (10^w), (Bv.filter fun q => z q=u).card*(lowProduct w u)^2 := sum_congr rfl fun u _ => by
            change (∑ q∈Bv.filter fun q => z q=u, (lowProduct w (z q))^2) = _
            rw [←smul_eq_mul,←sum_const]; exact sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2]
        _ ≤ ∑ u∈range (10^w), mu*(lowProduct w u)^2 := sum_le_sum fun u _ => Nat.mul_le_mul_right _ (cop_g_card_le hgq hgt
            (fun q hq => hdiv q (mem_filter.mp hq).1) (fun q hq => hcop q (mem_filter.mp hq).1) fun q1 h1 q2 h2 hle => by
              have hq1:=(mem_filter.mp h1).1; have hq2:=(mem_filter.mp h2).1
              have hsame : n/q1/10^s = n/q2/10^s := by
                rw [←Nat.div_add_mod' (n/q1/10^s) (10^w),←Nat.div_add_mod' (n/q2/10^s) (10^w),hdw q1 hq1,hdw q2 hq2]
                change v*10^w+z q1=v*10^w+z q2; rw [(mem_filter.mp h1).2,(mem_filter.mp h2).2]
              have hdiff : n/q1-n/q2 < 10^s := by
                have e1 : n/q1=(n/q1/10^s)*10^s+n/q1%10^s := (Nat.div_add_mod' _ _).symm
                have e2 : n/q2=(n/q2/10^s)*10^s+n/q2%10^s := (Nat.div_add_mod' _ _).symm
                rw [hsame] at e1; have hm1 := Nat.mod_lt (n/q1) h10s; omega
              have hnp : 0< n := by
                have hq1p : 0< q1 := (by positivity : 0<(10:ℕ)^j).trans_le (hband q1 hq1).1
                have hd1p : 0< n/q1 := by have:=(Nat.le_div_iff_mul_le h10sh).mp (hv_eq q1 hq1).ge; nlinarith
                rw [←Nat.mul_div_cancel' (hd q1 hq1)]; exact Nat.mul_pos hq1p hd1p
              have hlt_all : (q2-q1)*(v*v*10^w)*(10^s*10^sh) < ((a+1)*10^(j+1))*(10^s*10^sh) := by
                calc _ = (q2-q1)*(v*v)*10^sh*10^sh := by rw [h10sw]; ring
                  _ ≤ n*(n/q1-n/q2) := hgap_id hq1 hq2 hle
                  _ < n*10^s := Nat.mul_lt_mul_of_pos_left hdiff hnp
                  _ ≤ ((a+1)*10^h)*10^s := Nat.mul_le_mul_right _ nhi.le
                  _ = _ := by rw [h10h]; ring
              exact (Nat.le_div_iff_mul_le (by positivity : 0< v*v*10^w)).mpr (by have:=Nat.lt_of_mul_lt_mul_right hlt_all; omega))
        _ = mu*285^w := by rw [←mul_sum,all_low_squares]

-- 5. Segment, Slice, and Packed Cert Engine
structure Seg where
  v2 : ℕ
  W : ℕ
  w : ℕ
  R : ℕ

def segHighInt (a j gq v1 v2 w : ℕ) : ℕ :=
  (List.range' v1 (v2+1-v1)).foldl (fun acc v => let d:=dpSmall v; if d=0 then acc else acc+d*d*exactSumZ a j gq v w) 0

theorem foldl_range'_add (f : ℕ→ℕ) (start len init : ℕ) :
    (List.range' start len).foldl (fun acc v => acc+f v) init = init + ∑ v∈Ico start (start+len), f v := by
  induction len generalizing start init with
  | zero => simp
  | succ len ih =>
    rw [List.range'_succ,List.foldl_cons,ih]
    have hi : Ico start (start+(len+1))=insert start (Ico (start+1) (start+1+len)) := by ext x; simp only [mem_Ico,mem_insert]; omega
    rw [hi,sum_insert (by simp)]; omega

theorem segHighInt_eq (a j gq v1 v2 w : ℕ) (hv12 : v1≤ v2) (hv2 : v2<100) :
    segHighInt a j gq v1 v2 w = ∑ v∈Icc v1 v2, (digitProd v)^2*exactSumZ a j gq v w := by
  unfold segHighInt
  have hst : (fun acc v => let d:=dpSmall v; if d=0 then acc else acc+d*d*exactSumZ a j gq v w) =
      (fun acc v => acc+(dpSmall v)^2*exactSumZ a j gq v w) := by funext acc v; dsimp only; split_ifs with h; simp [h]; simp [sq]
  rw [hst,foldl_range'_add,Nat.zero_add,show Ico v1 (v1+(v2+1-v1))=Icc v1 v2 by ext x; simp only [mem_Ico,mem_Icc]; omega]
  exact sum_congr rfl fun v hv => by rw [dpSmall_eq (by have:=(mem_Icc.mp hv).2; omega)]

def checkSeg (a j gq mode param Kreq v1 : ℕ) (s : Seg) : Bool :=
  decide (v1 ≤ s.v2) && decide (s.v2 < 100) && modeValidW mode s.W && decide (j+s.w+s.W+2 ≤ Kreq) &&
  let H := segHighInt a j gq v1 s.v2 s.w
  if H==0 then true else
    let Dseg := min (9*10^j-1) (((a+1)*10^(j+1)*(s.v2+1-v1)-1)/(v1*(s.v2+1)))
    decide (81000^2*H*exactLowSq mode gq param s.W Dseg ≤ s.R^2*81^(j+s.w+s.W+2))

theorem seg_cs_bound {n K a j gq gt mode param Kreq v1 : ℕ} {B : Finset ℕ} {seg : Seg}
    (hK : Kreq ≤ K) (ha1 : 1 ≤ a) (hv1 : a ≤ v1) (hgq : 1 ≤ gq) (hgt : gq ≤ gt)
    (nhi : n < (a+1)*10^(K-1))
    (hd : ∀ q∈B, q∣n) (hband : ∀ q∈B, 10^j ≤ q ∧ q < 10^(j+1)) (hdiv : ∀ q∈B, gt∣q) (hcop : ∀ q∈B, Nat.Coprime (q/gt) 10)
    (hmode : SliceModeOk n B mode param) (hchk : checkSeg a j gq mode param Kreq v1 seg = true) :
    81000*(∑ q∈B with v1 ≤ n/q/10^(K-1-j-1) ∧ n/q/10^(K-1-j-1) ≤ seg.v2, digitProd (n/q)) ≤ seg.R*9^K := by
  simp only [checkSeg,Bool.and_eq_true,decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨hv12,hv2_lt⟩,hWok⟩,hKroom⟩,hcs⟩ := hchk
  have hW1 : 1 ≤ seg.W := by unfold modeValidW at hWok; match mode with | 2|3 => have:=Nat.ble_eq.mp hWok; omega | 0|1|_+4 => exact Nat.ble_eq.mp hWok
  let sh:=K-1-j-1; let s:=sh-seg.w; let S:=B.filter fun q => v1 ≤ n/q/10^sh ∧ n/q/10^sh ≤ seg.v2
  have hSsub : S⊆B := filter_subset ..
  let H_int:=segHighInt a j gq v1 seg.v2 seg.w
  have hHigh : (∑ q∈S, (digitProd (n/q/10^s))^2) ≤ H_int := by
    rw [←sum_fiberwise_of_maps_to (fun q (hq : q∈S) => mem_Icc.mpr (mem_filter.mp hq).2),
      show H_int=segHighInt a j gq v1 seg.v2 seg.w from rfl,segHighInt_eq a j gq v1 seg.v2 seg.w hv12 hv2_lt]
    exact sum_le_sum fun v hv => fiber_v_high_sum_le hgq hgt (by have:=(mem_Icc.mp hv).1; omega) (by dsimp [s,sh]; omega) (by omega) nhi
      (fun q hq => hd q (hSsub (mem_filter.mp hq).1)) (fun q hq => hband q (hSsub (mem_filter.mp hq).1))
      (fun q hq => hdiv q (hSsub (mem_filter.mp hq).1)) (fun q hq => hcop q (hSsub (mem_filter.mp hq).1)) (fun q hq => (mem_filter.mp hq).2)
  have hstep (q : ℕ) (hq : q∈S) : digitProd (n/q) ≤ 9^(s-seg.W)*(digitProd (n/q/10^s)*lowProduct seg.W (n/q)) := by
    have hge : 10^sh ≤ n/q := (Nat.le_mul_of_pos_left (10^sh) (by omega : 0< v1)).trans ((Nat.le_div_iff_mul_le (by positivity)).mp (mem_filter.mp hq).2.1)
    have hlong : 10^seg.W ≤ n/q+1 := by
      have : 10^seg.W≤10^sh := Nat.pow_le_pow_right (by decide) (by dsimp [sh]; omega)
      omega
    have hb := prefix_low_bound (n/q) s seg.W (by dsimp [s,sh]; omega) hlong
    linarith [show digitProd (n/q/10^s)*9^(s-seg.W)*lowProduct seg.W (n/q) = 9^(s-seg.W)*(digitProd (n/q/10^s)*lowProduct seg.W (n/q)) by ring]
  by_cases hH0 : H_int=0
  · have hsum0 : ∑ q∈S, digitProd (n/q/10^s)*lowProduct seg.W (n/q) = 0 := sum_eq_zero fun q hq => by
      have : (digitProd (n/q/10^s))^2 = 0 := by
        have:=Finset.single_le_sum (f:=fun x => (digitProd (n/x/10^s))^2) (fun _ _ => Nat.zero_le _) hq
        omega
      have : digitProd (n/q/10^s) = 0 := by nlinarith
      simp [this]
    have hS0 : ∑ q∈S, digitProd (n/q) = 0 := by
      have h1:=sum_le_sum hstep
      rw [←mul_sum,hsum0,mul_zero] at h1
      omega
    change 81000*(∑ q∈S, digitProd (n/q))≤_; rw [hS0,mul_zero]; exact Nat.zero_le _
  · rw [show (H_int==0)=false by simp [hH0]] at hcs; simp only [Bool.false_eq_true,↓reduceIte,decide_eq_true_eq] at hcs
    have hmodeS : SliceModeOk n S mode param := by
      match mode with | 0|1|2|3 => exact fun q hq => hmode q (hSsub hq) | 4|_+5 => obtain ⟨k,hk,hs'⟩:=hmode; exact ⟨k,hk,fun q hq => hs' q (hSsub hq)⟩
    have hLow := slice_low_squares_le hgq hgt hWok (fun q hq => hd q (hSsub hq)) (fun q hq => hdiv q (hSsub hq))
      (fun q1 h1 q2 h2 hle => q_span_seg (by omega) (by omega) hv12 nhi (hd q1 (hSsub h1)) (hd q2 (hSsub h2)) (hband q1 (hSsub h1)).1 (hband q2 (hSsub h2)).2 (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.1 hle) hmodeS
    have hbase : 81000*(∑ q∈S, digitProd (n/q/10^s)*lowProduct seg.W (n/q)) ≤ seg.R*9^(j+seg.w+seg.W+2) := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
      rw [mul_pow,mul_pow,←pow_mul,Nat.mul_comm (j+seg.w+seg.W+2) 2,pow_mul,show (9:ℕ)^2=81 by decide]
      exact (Nat.mul_le_mul_left (81000^2) ((Finset.sum_mul_sq_le_sq_mul_sq S _ _).trans (Nat.mul_le_mul hHigh hLow))).trans (by simpa only [Nat.mul_assoc] using hcs)
    have hwhole := sum_le_sum hstep; rw [←mul_sum] at hwhole
    change 81000*(∑ q∈S, digitProd (n/q))≤ seg.R*9^K
    calc _ ≤ 9^(s-seg.W)*(81000*∑ q∈S, digitProd (n/q/10^s)*lowProduct seg.W (n/q)) := (Nat.mul_le_mul_left _ hwhole).trans_eq (by ring)
      _ ≤ 9^(s-seg.W)*(seg.R*9^(j+seg.w+seg.W+2)) := Nat.mul_le_mul_left _ hbase
      _ = seg.R*9^K := by rw [←Nat.mul_assoc,Nat.mul_comm (9^(s-seg.W)) seg.R,Nat.mul_assoc,←pow_add,show s-seg.W+(j+seg.w+seg.W+2)=K by dsimp [s,sh]; omega]

-- Fast kernel-native evaluator + R-free 13-bit hex slice checker
def exactSumZFast (a10j1 gq w p10w p81w p285w p285w2 v : ℕ) : ℕ :=
  let Nv := copGCount ((a10j1-1)/(v*(v+1))) gq
  let G := (2*gq*v*v*p10w)/a10j1
  if Nat.ble 1 G then
    natMin (if w==0 then 1 else if w==1 then mgs1Tbl (natMin G 10) else p285w2*mgs2Tbl (natMin G 100)) (Nv*p81w)
  else if w==0 then Nv
  else natMin (copGCount ((a10j1-1)/(v*v*p10w)) gq * p285w) (Nv*p81w)

theorem exactSumZFast_eq (a j gq w v : ℕ) :
    exactSumZFast ((a+1)*10^(j+1)) gq w (10^w) (81^w) (285^w) (285^(w-2)) v = exactSumZ a j gq v w := by
  unfold exactSumZFast exactSumZ
  simp only [natMin_eq,beq_iff_eq]
  cases h : Nat.ble 1 (2*gq*v*v*10^w/((a+1)*10^(j+1)))
  · rw [Bool.eq_false_iff,ne_eq,Nat.ble_eq] at h
    rw [if_neg h]; simp only [Bool.false_eq_true,↓reduceIte]
  · rw [Nat.ble_eq] at h
    rw [if_pos h]; simp only [↓reduceIte]

def segHighGo (a10j1 gq w p10w p81w p285w p285w2 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | len+1, v, acc =>
    let d := dpSmall v
    let acc' := if d==0 then acc else acc + d*d*exactSumZFast a10j1 gq w p10w p81w p285w p285w2 v
    segHighGo a10j1 gq w p10w p81w p285w p285w2 len (v+1) acc'

def segHighFast (a j gq v1 v2 w : ℕ) : ℕ :=
  segHighGo ((a+1)*10^(j+1)) gq w (10^w) (81^w) (285^w) (285^(w-2)) (v2+1-v1) v1 0

theorem segHighGo_eq (a j gq w len v1 acc : ℕ) :
    segHighGo ((a+1)*10^(j+1)) gq w (10^w) (81^w) (285^w) (285^(w-2)) len v1 acc =
      (List.range' v1 len).foldl (fun s v => let d:=dpSmall v; if d=0 then s else s+d*d*exactSumZ a j gq v w) acc := by
  induction len generalizing v1 acc with
  | zero => rfl
  | succ len ih =>
    simp only [segHighGo,List.range'_succ,List.foldl_cons,exactSumZFast_eq,beq_iff_eq]
    exact ih (v1+1) _

theorem segHighFast_eq (a j gq v1 v2 w : ℕ) :
    segHighFast a j gq v1 v2 w = segHighInt a j gq v1 v2 w := segHighGo_eq a j gq w (v2+1-v1) v1 0

def segRGo (num den : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, r => r+1
  | k+1, b, r => let mid := r+b; segRGo num den k (b/2) (if Nat.blt (mid*mid*den) num then mid else r)

def segR (num den : ℕ) : ℕ := if num==0 then 0 else segRGo num den 16 32768 0

def checkSegsHex (a j gq mode param Kreq vHi : ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, vCur, packed, rem => if packed==0 && Nat.blt vHi vCur then some rem else none
  | fuel+1, vCur, packed, rem =>
    if packed==0 then if Nat.blt vHi vCur then some rem else none
    else
      let code := packed % 8192
      let v2 := code / 64; let W := (code / 8) % 8; let w := code % 8
      if Nat.ble vCur v2 && Nat.blt v2 100 && modeValidW mode W && Nat.ble (j+w+W+2) Kreq then
        let H := segHighFast a j gq vCur v2 w
        if H==0 then checkSegsHex a j gq mode param Kreq vHi fuel (v2+1) (packed/8192) rem
        else
          let Dseg := natMin (9*10^j-1) (((a+1)*10^(j+1)*(v2+1-vCur)-1)/(vCur*(v2+1)))
          let num := 6561000000*H*exactLowSq mode gq param W Dseg
          let den := 81^(j+w+W+2)
          let R := segR num den
          if Nat.ble R rem && Nat.ble num (R*R*den) then
            checkSegsHex a j gq mode param Kreq vHi fuel (v2+1) (packed/8192) (rem-R)
          else none
      else none

theorem slice_hex_bound {n K a j gq gt mode param Kreq vHi fuel packed rem rem' : ℕ} {B : Finset ℕ}
    (hK : Kreq≤ K) (ha1 : 1≤ a) (hgq : 1≤ gq) (hgt : gq≤ gt) (hjk : j+2≤ K)
    (nlo : a*10^(K-1)≤ n) (nhi : n<(a+1)*10^(K-1))
    (hd : ∀ q∈B, q∣n) (hband : ∀ q∈B, 10^j≤ q ∧ q<10^(j+1)) (hdiv : ∀ q∈B, gt∣q) (hcop : ∀ q∈B, Nat.Coprime (q/gt) 10)
    (hmode : SliceModeOk n B mode param) (hv_hi : ∀ q∈B, n/q/10^(K-1-j-1)≤ vHi)
    (hchk : checkSegsHex a j gq mode param Kreq vHi fuel a packed rem = some rem') :
    rem' ≤ rem ∧ 81000*(∑ q∈B, digitProd (n/q)) ≤ (rem-rem')*9^K := by
  have hv_lo : ∀ q∈B, a ≤ n/q/10^(K-1-j-1) := fun q hq => by
    let sh:=K-1-j-1; apply (Nat.le_div_iff_mul_le (by positivity : 0<(10:ℕ)^sh)).mpr
    exact Nat.le_of_mul_le_mul_right (c:=10^(j+1)) (by
      calc a*10^sh*10^(j+1) = a*10^(K-1) := by rw [Nat.mul_assoc,←pow_add]; congr 2; dsimp [sh]; omega
        _ ≤ n := nlo
        _ = q*(n/q) := (Nat.mul_div_cancel' (hd q hq)).symm
        _ ≤ (n/q)*10^(j+1) := by rw [Nat.mul_comm q]; exact Nat.mul_le_mul_left (n/q) (hband q hq).2.le) (by positivity)
  suffices haux : ∀ (fl vCur pk rm : ℕ), a ≤ vCur → checkSegsHex a j gq mode param Kreq vHi fl vCur pk rm = some rem' →
      rem' ≤ rm ∧ 81000*(∑ q∈B with vCur ≤ n/q/10^(K-1-j-1) ∧ n/q/10^(K-1-j-1) ≤ vHi, digitProd (n/q)) ≤ (rm-rem')*9^K by
    have hr := haux fuel a packed rem (le_refl a) hchk
    rwa [filter_true_of_mem fun q hq => ⟨hv_lo q hq,hv_hi q hq⟩] at hr
  intro fl; induction fl with
  | zero =>
    intro vCur pk rm _ h0; unfold checkSegsHex at h0
    split_ifs at h0 with hc
    simp only [Option.some.injEq] at h0; subst h0
    simp only [Bool.and_eq_true,Nat.blt_eq] at hc
    have hem : (B.filter fun q => vCur ≤ n/q/10^(K-1-j-1) ∧ n/q/10^(K-1-j-1) ≤ vHi) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun q hq => by have:=(mem_filter.mp hq).2; omega
    rw [hem,sum_empty,mul_zero]; exact ⟨le_refl _,Nat.zero_le _⟩
  | succ fl ih =>
    intro vCur pk rm hvge h1; unfold checkSegsHex at h1
    by_cases hpk : (pk==0) = true
    · rw [if_pos hpk] at h1
      by_cases hlt : Nat.blt vHi vCur = true
      · rw [if_pos hlt] at h1; simp only [Option.some.injEq] at h1; subst h1
        rw [Nat.blt_eq] at hlt
        have hem : (B.filter fun q => vCur ≤ n/q/10^(K-1-j-1) ∧ n/q/10^(K-1-j-1) ≤ vHi) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun q hq => by have:=(mem_filter.mp hq).2; omega
        rw [hem,sum_empty,mul_zero]; exact ⟨le_refl _,Nat.zero_le _⟩
      · rw [if_neg hlt] at h1; simp at h1
    · rw [if_neg hpk] at h1; dsimp only at h1
      let code := pk%8192; let v2 := code/64; let W := (code/8)%8; let w := code%8
      by_cases hok : (Nat.ble vCur v2 && Nat.blt v2 100 && modeValidW mode W && Nat.ble (j+w+W+2) Kreq) = true
      · rw [if_pos hok] at h1
        simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hok
        by_cases hH0 : (segHighFast a j gq vCur v2 w == 0) = true
        · rw [if_pos hH0] at h1
          have hchk_seg : checkSeg a j gq mode param Kreq vCur ⟨v2,W,w,0⟩ = true := by
            simp only [checkSeg,Bool.and_eq_true,decide_eq_true_eq,←segHighFast_eq]
            refine ⟨⟨⟨⟨hok.1.1.1,hok.1.1.2⟩,hok.1.2⟩,hok.2⟩,?_⟩
            rw [if_pos hH0]
          have hseg := seg_cs_bound hK ha1 hvge hgq hgt nhi hd hband hdiv hcop hmode hchk_seg
          have ⟨hle',htail⟩ := ih (v2+1) (pk/8192) rm (by have:=hok.1.1.1; omega) h1
          have hsplit : (∑ q∈B with vCur ≤ n/q/10^(K-1-j-1) ∧ n/q/10^(K-1-j-1) ≤ vHi, digitProd (n/q)) ≤
              (∑ q∈B with vCur ≤ n/q/10^(K-1-j-1) ∧ n/q/10^(K-1-j-1) ≤ v2, digitProd (n/q)) +
              (∑ q∈B with v2+1 ≤ n/q/10^(K-1-j-1) ∧ n/q/10^(K-1-j-1) ≤ vHi, digitProd (n/q)) := by
            simp only [sum_filter,←sum_add_distrib]; exact sum_le_sum fun q _ => by split_ifs <;> omega
          exact ⟨hle',(Nat.mul_le_mul_left _ hsplit).trans ((Nat.mul_add ..).trans_le ((Nat.add_le_add hseg htail).trans_eq (by simp)))⟩
        · rw [if_neg hH0] at h1
          let H := segHighFast a j gq vCur v2 w
          let Dseg := natMin (9*10^j-1) (((a+1)*10^(j+1)*(v2+1-vCur)-1)/(vCur*(v2+1)))
          let num := 6561000000*H*exactLowSq mode gq param W Dseg
          let den := 81^(j+w+W+2)
          let R := segR num den
          by_cases hR : (Nat.ble R rm && Nat.ble num (R*R*den)) = true
          · rw [if_pos hR] at h1
            simp only [Bool.and_eq_true,Nat.ble_eq] at hR
            have hchk_seg : checkSeg a j gq mode param Kreq vCur ⟨v2,W,w,R⟩ = true := by
              simp only [checkSeg,Bool.and_eq_true,decide_eq_true_eq,←segHighFast_eq]
              refine ⟨⟨⟨⟨hok.1.1.1,hok.1.1.2⟩,hok.1.2⟩,hok.2⟩,?_⟩
              rw [if_neg hH0]
              simp only [decide_eq_true_eq,←natMin_eq,show (81000:ℕ)^2=6561000000 by decide,sq]; exact hR.2
            have hseg := seg_cs_bound hK ha1 hvge hgq hgt nhi hd hband hdiv hcop hmode hchk_seg
            have ⟨hle',htail⟩ := ih (v2+1) (pk/8192) (rm-R) (by have:=hok.1.1.1; omega) h1
            have hsplit : (∑ q∈B with vCur ≤ n/q/10^(K-1-j-1) ∧ n/q/10^(K-1-j-1) ≤ vHi, digitProd (n/q)) ≤
                (∑ q∈B with vCur ≤ n/q/10^(K-1-j-1) ∧ n/q/10^(K-1-j-1) ≤ v2, digitProd (n/q)) +
                (∑ q∈B with v2+1 ≤ n/q/10^(K-1-j-1) ∧ n/q/10^(K-1-j-1) ≤ vHi, digitProd (n/q)) := by
              simp only [sum_filter,←sum_add_distrib]; exact sum_le_sum fun q _ => by split_ifs <;> omega
            refine ⟨by have:=hR.1; omega,(Nat.mul_le_mul_left _ hsplit).trans ((Nat.mul_add ..).trans_le ((Nat.add_le_add hseg htail).trans_eq ?_))⟩
            rw [←Nat.add_mul]; congr 1; dsimp only; have:=hR.1; omega
          · rw [if_neg hR] at h1; simp at h1
      · rw [if_neg hok] at h1; simp at h1

theorem dc5_eq : divisorConstant 5 = 16780370116608000 / 955049953 := by decide +kernel
theorem coprime10_of_not_dvd {n : ℕ} (h2 : ¬2∣n) (h5 : ¬5∣n) : Nat.Coprime 10 n :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr h2).mul_left ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5)

theorem pt_of_cap {K J D T H rate Kp n : ℕ} (np : 0< n) (hi : n<10^K) (room : J≤ K) (mid : K≤ D+D) (w : 9^D≤ H)
    (count : n.divisors.card≤ T) (cert : 81000*(T*9^D+(T/2)*(H-9^D)+GroupedExcess.total H (K-J)) ≤ rate*9^Kp) :
    81000*recordTail n J ≤ rate*9^Kp := by
  have tail:=paired_threshold_tail np hi room mid w count; rw [←GroupedExcess.total_exact] at tail
  exact (Nat.mul_le_mul_left 81000 tail).trans cert

-- 6b. Multi-slice partition (unified for all 6 classes)
def g5MaxR : ℕ → ℕ | 1=>3 | 2=>5 | 3=>6 | 4=>8 | 5=>9 | _=>11
def g5PowSlices : ℕ → ℕ → List (ℕ × ℕ × ℕ) | 0,_=>[] | r+1,gq=>(gq,5,1)::g5PowSlices r (5*gq)
def sliceSpecs (cls j : ℕ) : List (ℕ × ℕ × ℕ) :=
  match cls with
  | 0 => [(1,0,1)]
  | 1 => [(1,1,2),(2,0,1)]
  | 2 => [(1,2,4),(2,1,2),(4,0,1)]
  | 3 => [(1,if 2≤ j then 3 else 4,if 2≤ j then 8 else 3),(2,2,4),(4,1,2),(8,0,1)]
  | 4 => [(1,4,4),(2,4,3),(4,4,2),(8,4,1)]
  | _ => (5,0,1)::g5PowSlices (g5MaxR j) 1

def checkSlicesHex (a j Kreq vHi : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ → ℕ → Bool
  | [], [], _ => true
  | (gq,mode,param)::specs, pk::certs, rem =>
    match checkSegsHex a j gq mode param Kreq vHi 100 a pk rem with
    | none => false
    | some rem' => checkSlicesHex a j Kreq vHi specs certs rem'
  | _, _, _ => false

theorem exact_pow_div_quot {p r n q e t : ℕ} (hp : Nat.Prime p) (hpr : p*r=10) (hnotr : ¬r∣n) (hq : q∣n)
    (hne : p^e∣n) (hne1 : ¬p^(e+1)∣n) (hqt : p^t∣q) (hqt1 : ¬p^(t+1)∣q) :
    t≤ e ∧ Nat.Coprime (q/p^t) 10 ∧ p^(e-t)∣n/q ∧ ¬p^(e-t+1)∣n/q ∧ ¬r∣n/q := by
  have hrp : Nat.Prime r := by
    have : (p=2 ∧ r=5) ∨ (p=5 ∧ r=2) := by
      have:=hp.two_le; have:=Nat.le_of_dvd (by decide) ⟨r,hpr.symm⟩
      interval_cases p <;> first | omega | exact absurd hp (by decide)
    rcases this with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have hqr : ¬r∣q/p^t := fun h => hnotr (h.trans ((Nat.div_dvd_of_dvd hqt).trans hq))
  have hqp : ¬p∣q/p^t := fun h => hqt1 (by rw [pow_succ,←Nat.mul_div_cancel' hqt]; exact Nat.mul_dvd_mul_left (p^t) h)
  have hcop : Nat.Coprime (q/p^t) 10 := by rw [←hpr]; exact (hp.coprime_iff_not_dvd.mpr hqp).symm.mul_right (hrp.coprime_iff_not_dvd.mpr hqr).symm
  have hte : t≤ e := by by_contra! hgt; exact hne1 ((pow_dvd_pow p hgt).trans (hqt.trans hq))
  have hdiv_nq : p^(e-t)∣n/q := by
    have h1 : p^t*p^(e-t)∣p^t*((q/p^t)*(n/q)) := by rw [←pow_add,Nat.add_sub_of_le hte,←Nat.mul_assoc,Nat.mul_div_cancel' hqt,Nat.mul_div_cancel' hq]; exact hne
    exact ((hp.coprime_iff_not_dvd.mpr hqp).pow_left (e-t)).dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left (pow_pos hp.pos t)).mp h1)
  have hnot_nq : ¬p^(e-t+1)∣n/q := fun h => hne1 (by
    have h1:=Nat.mul_dvd_mul hqt h; rwa [←pow_add,show t+(e-t+1)=e+1 by omega,Nat.mul_div_cancel' hq] at h1)
  exact ⟨hte,hcop,hdiv_nq,hnot_nq,fun h => hnotr (h.trans (Nat.div_dvd_of_dvd hq))⟩

theorem v_hi_of_lo {n a K j lo q : ℕ} (hj : j+1≤ K-1) (nhi : n<(a+1)*10^(K-1)) (hd : q∣n) (hlo : lo≤ q) (hlop : 0< lo) :
    n/q/10^(K-1-j-1) ≤ ((a+1)*10^(j+1)-1)/lo := by
  let sh:=K-1-j-1
  have h10h : (10:ℕ)^(K-1)=10^(j+1)*10^sh := by rw [←pow_add]; congr 1; dsimp [sh]; omega
  have hmul : lo*(n/q/10^sh)*10^sh < ((a+1)*10^(j+1))*10^sh := by
    calc lo*(n/q/10^sh)*10^sh = lo*((n/q/10^sh)*10^sh) := by ring
      _ ≤ q*(n/q) := Nat.mul_le_mul hlo (Nat.div_mul_le_self _ _)
      _ = n := Nat.mul_div_cancel' hd
      _ < (a+1)*10^(K-1) := nhi
      _ = _ := by rw [h10h]; ring
  change n/q/10^sh ≤ _
  exact (Nat.le_div_iff_mul_le hlop).mpr (by have:=Nat.lt_of_mul_lt_mul_right hmul; rw [Nat.mul_comm]; omega)

theorem slice_2pow_filter {n K a j Kreq e t mode param vHi pk rem rem' : ℕ}
    {B : Finset ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hK : Kreq≤ K) (ha1 : 1≤ a) (hjk : j+2≤ K) (nlo : a*10^(K-1)≤ n) (nhi : n<(a+1)*10^(K-1))
    (hnot5 : ¬5∣n) (hne : 2^e∣n) (hne1 : ¬2^(e+1)∣n) (hd : ∀ q∈B, q∣n)
    (hband : ∀ q∈B, 10^j≤ q ∧ q<10^(j+1)) (hv_hi : ∀ q∈B, n/q/10^(K-1-j-1)≤ vHi)
    (hqt : ∀ q∈B, P q → 2^t∣q) (hqt1 : ∀ q∈B, P q → ¬2^(t+1)∣q)
    (hmode_ok : (mode=0 ∧ e=t) ∨ (mode=1 ∧ e=t+1) ∨ (mode=2 ∧ e=t+2) ∨ (mode=3 ∧ e=t+3) ∨ (mode=4 ∧ param+t≤ e))
    (hchk : checkSegsHex a j (2^t) mode param Kreq vHi 100 a pk rem = some rem') :
    rem' ≤ rem ∧ 81000*(∑ q∈B with P q, digitProd (n/q)) ≤ (rem-rem')*9^K := by
  let S := B.filter P
  have hinfo (q : ℕ) (hq : q∈S) := exact_pow_div_quot Nat.prime_two (by decide : 2*5=10) hnot5 (hd q (mem_filter.mp hq).1) hne hne1 (hqt q (mem_filter.mp hq).1 (mem_filter.mp hq).2) (hqt1 q (mem_filter.mp hq).1 (mem_filter.mp hq).2)
  have hmode : SliceModeOk n S mode param := by
    rcases hmode_ok with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,hle⟩
    · exact fun q hq => by have ⟨_,_,_,h2,h5⟩:=hinfo q hq; exact (coprime10_of_not_dvd (by simpa using h2) h5).symm
    · exact fun q hq => by have ⟨_,_,h1,h2,h5⟩:=hinfo q hq; exact ⟨by simpa using h1,by simpa using h2,h5⟩
    · exact fun q hq => by have ⟨_,_,h1,h2,h5⟩:=hinfo q hq; exact ⟨by simpa using h1,by simpa using h2,h5⟩
    · exact fun q hq => by have ⟨_,_,h1,h2,h5⟩:=hinfo q hq; exact ⟨by simpa using h1,by simpa using h2,h5⟩
    · exact ⟨e-t,by omega,fun q hq => by have ⟨_,_,h1,h2,h5⟩:=hinfo q hq; exact ⟨h1,h2,h5⟩⟩
  exact slice_hex_bound (B:=S) hK ha1 (Nat.one_le_pow t 2 (by decide)) (le_refl (2^t)) hjk nlo nhi
    (fun q hq => hd q (mem_filter.mp hq).1) (fun q hq => hband q (mem_filter.mp hq).1)
    (fun q hq => hqt q (mem_filter.mp hq).1 (mem_filter.mp hq).2) (fun q hq => (hinfo q hq).2.1)
    hmode (fun q hq => hv_hi q (mem_filter.mp hq).1) hchk

theorem pow10_le_pow5_g5MaxR : ∀ j : Fin 6, 10^(j.1+2) ≤ 5^(g5MaxR (j.1+1)) := by decide

theorem g5_pow_slices_bound {n K a j Kreq e vHi : ℕ}
    (hK : Kreq≤ K) (ha1 : 1≤ a) (hjk : j+2≤ K) (nlo : a*10^(K-1)≤ n) (nhi : n<(a+1)*10^(K-1))
    (hnot2 : ¬2∣n) (hne : 5^e∣n) (hne1 : ¬5^(e+1)∣n) :
    ∀ (steps k : ℕ) (B : Finset ℕ) (certs : List ℕ) (rem : ℕ),
      (∀ q∈B, q∣n) → (∀ q∈B, 10^j≤ q ∧ q<10^(j+1)) → (∀ q∈B, n/q/10^(K-1-j-1)≤ vHi) →
      (∀ q∈B, ¬5^e∣q) → (∀ q∈B, 5^k∣q) → (∀ q∈B, ¬5^(k+steps)∣q) →
      checkSlicesHex a j Kreq vHi (g5PowSlices steps (5^k)) certs rem = true →
      81000*(∑ q∈B, digitProd (n/q)) ≤ rem*9^K := by
  intro steps; induction steps with
  | zero =>
    intro k B _ rem _ _ _ _ hk hnot _
    have hem : B = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq => hnot q hq (hk q hq)
    rw [hem,sum_empty,mul_zero]; exact Nat.zero_le _
  | succ steps ih =>
    intro k B certs rem hd hband hv_hi hnot_e hk hnot hchk
    cases certs with
    | nil => simp [g5PowSlices,checkSlicesHex] at hchk
    | cons pk rest =>
      simp only [g5PowSlices,checkSlicesHex] at hchk
      cases hpk : checkSegsHex a j (5^k) 5 1 Kreq vHi 100 a pk rem with
      | none => rw [hpk] at hchk; simp at hchk
      | some rem' =>
        rw [hpk] at hchk
        let Beq:=B.filter fun q => ¬5^(k+1)∣q; let Bgt:=B.filter fun q => 5^(k+1)∣q
        have hsp : (∑ q∈B, digitProd (n/q)) = (∑ q∈Beq, digitProd (n/q))+(∑ q∈Bgt, digitProd (n/q)) := by
          rw [Nat.add_comm]; exact (sum_filter_add_sum_filter_not B (fun q => 5^(k+1)∣q) _).symm
        have hBeq_cop : ∀ q∈Beq, Nat.Coprime (q/5^k) 10 := fun q hq =>
          (exact_pow_div_quot (by decide : Nat.Prime 5) (by decide : 5*2=10) hnot2 (hd q (mem_filter.mp hq).1) hne hne1 (hk q (mem_filter.mp hq).1) (mem_filter.mp hq).2).2.1
        have hBeq_mode : SliceModeOk n Beq 5 1 := by
          by_cases hke : k< e
          · exact ⟨e-k,by omega,fun q hq => by have ⟨_,_,a,b,c⟩:=exact_pow_div_quot (by decide : Nat.Prime 5) (by decide : 5*2=10) hnot2 (hd q (mem_filter.mp hq).1) hne hne1 (hk q (mem_filter.mp hq).1) (mem_filter.mp hq).2; exact ⟨a,b,c⟩⟩
          · exact ⟨1,le_refl 1,fun q hq => False.elim (hnot_e q (mem_filter.mp hq).1 ((pow_dvd_pow 5 (by omega : e≤ k)).trans (hk q (mem_filter.mp hq).1)))⟩
        have ⟨hle1,h1⟩ := slice_hex_bound (B:=Beq) hK ha1 (Nat.one_le_pow k 5 (by decide)) (le_refl (5^k)) hjk nlo nhi
          (fun q hq => hd q (mem_filter.mp hq).1) (fun q hq => hband q (mem_filter.mp hq).1)
          (fun q hq => hk q (mem_filter.mp hq).1) hBeq_cop hBeq_mode (fun q hq => hv_hi q (mem_filter.mp hq).1) hpk
        rw [show 5*5^k=5^(k+1) by rw [pow_succ']] at hchk
        have h2 := ih (k+1) Bgt rest rem' (fun q hq => hd q (mem_filter.mp hq).1)
          (fun q hq => hband q (mem_filter.mp hq).1) (fun q hq => hv_hi q (mem_filter.mp hq).1)
          (fun q hq => hnot_e q (mem_filter.mp hq).1) (fun q hq => (mem_filter.mp hq).2)
          (fun q hq => by have:=hnot q (mem_filter.mp hq).1; rwa [show k+1+steps=k+(steps+1) by omega]) hchk
        rw [hsp,Nat.mul_add]; exact (Nat.add_le_add h1 h2).trans_eq (by rw [←Nat.add_mul,Nat.sub_add_cancel hle1])

theorem g2_split4 {B : Finset ℕ} (f : ℕ→ℕ) (h16 : ∀ q∈B, ¬16∣q) :
    (∑ q∈B, f q) = (∑ q∈B with ¬2∣q, f q)+(∑ q∈B with 2∣q ∧ ¬4∣q, f q)+(∑ q∈B with 4∣q ∧ ¬8∣q, f q)+(∑ q∈B with 8∣q ∧ ¬16∣q, f q) := by
  simp only [sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  have hq16 := h16 q hq
  by_cases h2 : 2∣q
  · by_cases h4 : 4∣q
    · by_cases h8 : 8∣q <;> simp [h2,h4,h8,hq16]
    · simp [h2,h4,hq16,show ¬8∣q from fun h => h4 ((by decide : 4∣8).trans h)]
  · simp [h2,hq16,show ¬4∣q from fun h => h2 ((by decide : 2∣4).trans h),show ¬8∣q from fun h => h2 ((by decide : 2∣8).trans h)]

theorem checkSlicesHex_cons {a j Kreq vHi gq mode param pk rem : ℕ} {sp : List (ℕ × ℕ × ℕ)} {cs : List ℕ}
    (h : checkSlicesHex a j Kreq vHi ((gq,mode,param)::sp) (pk::cs) rem = true) :
    ∃ rem', checkSegsHex a j gq mode param Kreq vHi 100 a pk rem = some rem' ∧ checkSlicesHex a j Kreq vHi sp cs rem' = true := by
  unfold checkSlicesHex at h
  cases hc : checkSegsHex a j gq mode param Kreq vHi 100 a pk rem with
  | none => rw [hc] at h; simp at h
  | some rem' => rw [hc] at h; exact ⟨rem',rfl,h⟩

theorem checkSlicesHex_len {a j Kreq vHi : ℕ} :
    ∀ {sp : List (ℕ × ℕ × ℕ)} {cs : List ℕ} {rem : ℕ}, checkSlicesHex a j Kreq vHi sp cs rem = true → cs.length = sp.length := by
  intro sp; induction sp with
  | nil => intro cs rem h; cases cs; rfl; simp [checkSlicesHex] at h
  | cons hd tl ih =>
    intro cs rem h; cases cs with
    | nil => simp [checkSlicesHex] at h
    | cons pk rest => obtain ⟨_, _, ht⟩ := checkSlicesHex_cons h; simp [ih ht]

theorem cls_band_bound_of_cert {n K a cls j lo Kreq rate : ℕ} {certs : List ℕ}
    (hK : Kreq≤ K) (ha1 : 1≤ a) (ha9 : a≤9) (hj1 : 1≤ j) (hj6 : j≤6) (hcls : cls≤5)
    (hlo_j : 10^j≤ lo) (hjk : j+2≤ K) (hlo : a*10^(K-1)≤ n) (hhi : n<(a+1)*10^(K-1)) (hm : MatchesCls n cls)
    (hchk : checkSlicesHex a j Kreq (((a+1)*10^(j+1)-1)/lo) (sliceSpecs cls j) certs rate = true) :
    81000*bandSum n lo (10^(j+1)) cls ≤ rate*9^K := by
  let B := n.divisors.filter fun q => lo≤ q ∧ q<10^(j+1) ∧ (if cls=4 then ¬16∣q else True)
  let vHi := ((a+1)*10^(j+1)-1)/lo
  have hnp : 0< n := (Nat.mul_pos (by omega) (by positivity : 0<(10:ℕ)^(K-1))).trans_le hlo
  have hlop : 0< lo := (by positivity : 0<(10:ℕ)^j).trans_le hlo_j
  have hd : ∀ q∈B, q∣n := fun q hq => Nat.dvd_of_mem_divisors (mem_filter.mp hq).1
  have hband : ∀ q∈B, 10^j≤ q ∧ q<10^(j+1) := fun q hq => ⟨hlo_j.trans (mem_filter.mp hq).2.1,(mem_filter.mp hq).2.2.1⟩
  have hv_hi : ∀ q∈B, n/q/10^(K-1-j-1)≤ vHi := fun q hq => v_hi_of_lo (by omega) hhi (hd q hq) (mem_filter.mp hq).2.1 hlop
  have hlen := checkSlicesHex_len hchk
  change 81000*(∑ q∈B, digitProd (n/q)) ≤ rate*9^K
  interval_cases hce : cls
  · rcases certs with _ | ⟨p0, _ | _⟩ <;> try (simp [sliceSpecs] at hlen; done)
    obtain ⟨r1,hc0,_⟩ := checkSlicesHex_cons hchk
    have ⟨le0,h0⟩ := slice_2pow_filter (fun _ => True) (e:=0) (t:=0) hK ha1 hjk hlo hhi hm.2 (one_dvd n) (by simpa using hm.1) hd hband hv_hi
      (fun _ _ _ => one_dvd _) (fun q hq _ h => hm.1 ((by simpa using h : 2∣q).trans (hd q hq))) (Or.inl ⟨rfl,rfl⟩) hc0
    rw [filter_true] at h0; exact h0.trans (Nat.mul_le_mul_right _ (by omega))
  · rcases certs with _ | ⟨p0, _ | ⟨p1, _ | _⟩⟩ <;> try (simp [sliceSpecs] at hlen; done)
    obtain ⟨r1,hc0,hchk⟩ := checkSlicesHex_cons hchk; obtain ⟨r2,hc1,_⟩ := checkSlicesHex_cons hchk
    have ⟨le0,h0⟩ := slice_2pow_filter (fun q => ¬2∣q) (e:=1) (t:=0) hK ha1 hjk hlo hhi hm.2.2 (by simpa using hm.1) (by simpa using hm.2.1) hd hband hv_hi (fun _ _ _ => one_dvd _) (fun _ _ h => by simpa using h) (Or.inr (Or.inl ⟨rfl,rfl⟩)) hc0
    have ⟨le1,h1⟩ := slice_2pow_filter (fun q => 2∣q) (e:=1) (t:=1) hK ha1 hjk hlo hhi hm.2.2 (by simpa using hm.1) (by simpa using hm.2.1) hd hband hv_hi (fun _ _ h => by simpa using h) (fun q hq _ h => hm.2.1 ((by simpa using h : 4∣q).trans (hd q hq))) (Or.inl ⟨rfl,rfl⟩) hc1
    rw [←sum_filter_add_sum_filter_not B (fun q => 2∣q),Nat.add_comm,Nat.mul_add]
    exact (Nat.add_le_add h0 h1).trans (by rw [←Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega))
  · rcases certs with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | _⟩⟩⟩ <;> try (simp [sliceSpecs] at hlen; done)
    obtain ⟨r1,hc0,hchk⟩ := checkSlicesHex_cons hchk; obtain ⟨r2,hc1,hchk⟩ := checkSlicesHex_cons hchk; obtain ⟨r3,hc2,_⟩ := checkSlicesHex_cons hchk
    have h8 : ∀ q∈B, ¬8∣q := fun q hq h => hm.2.1 (h.trans (hd q hq))
    have h16 : ∀ q∈B, ¬16∣q := fun q hq h => h8 q hq ((by decide : 8∣16).trans h)
    have ⟨le0,h0⟩ := slice_2pow_filter (fun q => ¬2∣q) (e:=2) (t:=0) hK ha1 hjk hlo hhi hm.2.2 (by simpa using hm.1) (by simpa using hm.2.1) hd hband hv_hi (fun _ _ _ => one_dvd _) (fun _ _ h => by simpa using h) (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))) hc0
    have ⟨le1,h1⟩ := slice_2pow_filter (fun q => 2∣q ∧ ¬4∣q) (e:=2) (t:=1) hK ha1 hjk hlo hhi hm.2.2 (by simpa using hm.1) (by simpa using hm.2.1) hd hband hv_hi (fun _ _ h => by simpa using h.1) (fun _ _ h => by simpa using h.2) (Or.inr (Or.inl ⟨rfl,rfl⟩)) hc1
    have ⟨le2,h2⟩ := slice_2pow_filter (fun q => 4∣q ∧ ¬8∣q) (e:=2) (t:=2) hK ha1 hjk hlo hhi hm.2.2 (by simpa using hm.1) (by simpa using hm.2.1) hd hband hv_hi (fun _ _ h => by simpa using h.1) (fun _ _ h => by simpa using h.2) (Or.inl ⟨rfl,rfl⟩) hc2
    have h30 : (∑ q∈B with 8∣q ∧ ¬16∣q, digitProd (n/q)) = 0 := sum_eq_zero fun q hq => False.elim (h8 q (mem_filter.mp hq).1 (mem_filter.mp hq).2.1)
    rw [g2_split4 _ h16,h30,add_zero,Nat.mul_add,Nat.mul_add]
    exact (Nat.add_le_add (Nat.add_le_add h0 h1) h2).trans (by rw [←Nat.add_mul,←Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega))
  · rcases certs with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩⟩ <;> try (simp [sliceSpecs] at hlen; done)
    obtain ⟨r1,hc0,hchk⟩ := checkSlicesHex_cons hchk; obtain ⟨r2,hc1,hchk⟩ := checkSlicesHex_cons hchk; obtain ⟨r3,hc2,hchk⟩ := checkSlicesHex_cons hchk; obtain ⟨r4,hc3,_⟩ := checkSlicesHex_cons hchk
    have h16 : ∀ q∈B, ¬16∣q := fun q hq h => hm.2.1 (h.trans (hd q hq))
    have ⟨le0,h0⟩ := slice_2pow_filter (fun q => ¬2∣q) (e:=3) (t:=0) hK ha1 hjk hlo hhi hm.2.2 (by simpa using hm.1) (by simpa using hm.2.1) hd hband hv_hi (fun _ _ _ => one_dvd _) (fun _ _ h => by simpa using h) (by split_ifs; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))); exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,by decide⟩)))) hc0
    have ⟨le1,h1⟩ := slice_2pow_filter (fun q => 2∣q ∧ ¬4∣q) (e:=3) (t:=1) hK ha1 hjk hlo hhi hm.2.2 (by simpa using hm.1) (by simpa using hm.2.1) hd hband hv_hi (fun _ _ h => by simpa using h.1) (fun _ _ h => by simpa using h.2) (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))) hc1
    have ⟨le2,h2⟩ := slice_2pow_filter (fun q => 4∣q ∧ ¬8∣q) (e:=3) (t:=2) hK ha1 hjk hlo hhi hm.2.2 (by simpa using hm.1) (by simpa using hm.2.1) hd hband hv_hi (fun _ _ h => by simpa using h.1) (fun _ _ h => by simpa using h.2) (Or.inr (Or.inl ⟨rfl,rfl⟩)) hc2
    have ⟨le3,h3⟩ := slice_2pow_filter (fun q => 8∣q ∧ ¬16∣q) (e:=3) (t:=3) hK ha1 hjk hlo hhi hm.2.2 (by simpa using hm.1) (by simpa using hm.2.1) hd hband hv_hi (fun _ _ h => by simpa using h.1) (fun _ _ h => by simpa using h.2) (Or.inl ⟨rfl,rfl⟩) hc3
    rw [g2_split4 _ h16,Nat.mul_add,Nat.mul_add,Nat.mul_add]
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) h2) h3).trans (by rw [←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega))
  · rcases certs with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | _⟩⟩⟩⟩ <;> try (simp [sliceSpecs] at hlen; done)
    obtain ⟨r1,hc0,hchk⟩ := checkSlicesHex_cons hchk; obtain ⟨r2,hc1,hchk⟩ := checkSlicesHex_cons hchk; obtain ⟨r3,hc2,hchk⟩ := checkSlicesHex_cons hchk; obtain ⟨r4,hc3,_⟩ := checkSlicesHex_cons hchk
    let e:=n.factorization 2; have hne:=Nat.ordProj_dvd n 2; have hne1:=Nat.pow_succ_factorization_not_dvd hnp.ne' Nat.prime_two
    have he4 : 4≤ e := by by_contra! hlt; exact hne1 ((pow_dvd_pow 2 (by omega : e+1≤4)).trans (by simpa using hm.1))
    have h16 : ∀ q∈B, ¬16∣q := fun q hq => by have h:= (mem_filter.mp hq).2.2.2; simpa [hce] using h
    have ⟨le0,h0⟩ := slice_2pow_filter (fun q => ¬2∣q) (e:=e) (t:=0) hK ha1 hjk hlo hhi hm.2 hne hne1 hd hband hv_hi (fun _ _ _ => one_dvd _) (fun _ _ h => by simpa using h) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,by omega⟩)))) hc0
    have ⟨le1,h1⟩ := slice_2pow_filter (fun q => 2∣q ∧ ¬4∣q) (e:=e) (t:=1) hK ha1 hjk hlo hhi hm.2 hne hne1 hd hband hv_hi (fun _ _ h => by simpa using h.1) (fun _ _ h => by simpa using h.2) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,by omega⟩)))) hc1
    have ⟨le2,h2⟩ := slice_2pow_filter (fun q => 4∣q ∧ ¬8∣q) (e:=e) (t:=2) hK ha1 hjk hlo hhi hm.2 hne hne1 hd hband hv_hi (fun _ _ h => by simpa using h.1) (fun _ _ h => by simpa using h.2) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,by omega⟩)))) hc2
    have ⟨le3,h3⟩ := slice_2pow_filter (fun q => 8∣q ∧ ¬16∣q) (e:=e) (t:=3) hK ha1 hjk hlo hhi hm.2 hne hne1 hd hband hv_hi (fun _ _ h => by simpa using h.1) (fun _ _ h => by simpa using h.2) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,by omega⟩)))) hc3
    rw [g2_split4 _ h16,Nat.mul_add,Nat.mul_add,Nat.mul_add]
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) h2) h3).trans (by rw [←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega))
  · cases certs with
    | nil => simp [sliceSpecs,checkSlicesHex] at hchk
    | cons pk0 rest =>
      obtain ⟨r1,hc0,hrest⟩ := checkSlicesHex_cons hchk
      let e:=n.factorization 5; have hne:=Nat.ordProj_dvd n 5; have hne1:=Nat.pow_succ_factorization_not_dvd hnp.ne' (by decide : Nat.Prime 5)
      have he1 : 1≤ e := by by_contra! hlt; exact hne1 ((pow_dvd_pow 5 (by omega : e+1≤1)).trans (by simpa using hm.1))
      let Be:=B.filter fun q => 5^e∣q; let Blt:=B.filter fun q => ¬5^e∣q
      have ⟨le0,he_bd⟩ := slice_hex_bound (B:=Be) hK ha1 (by decide : 1≤5) (Nat.le_self_pow (by omega) 5) hjk hlo hhi
        (fun q hq => hd q (mem_filter.mp hq).1) (fun q hq => hband q (mem_filter.mp hq).1) (fun q hq => (mem_filter.mp hq).2)
        (fun q hq => (exact_pow_div_quot (by decide : Nat.Prime 5) (by decide : 5*2=10) hm.2 (hd q (mem_filter.mp hq).1) hne hne1 (mem_filter.mp hq).2 fun h => hne1 (h.trans (hd q (mem_filter.mp hq).1))).2.1)
        (fun q hq => by have ⟨_,_,_,h5,h2⟩:=exact_pow_div_quot (by decide : Nat.Prime 5) (by decide : 5*2=10) hm.2 (hd q (mem_filter.mp hq).1) hne hne1 (mem_filter.mp hq).2 fun h => hne1 (h.trans (hd q (mem_filter.mp hq).1)); exact (coprime10_of_not_dvd h2 (by simpa [e] using h5)).symm)
        (fun q hq => hv_hi q (mem_filter.mp hq).1) hc0
      have h10_5 : 10^(j+1) ≤ 5^(g5MaxR j) := by simpa [show j-1+1=j by omega,show j-1+2=j+1 by omega] using pow10_le_pow5_g5MaxR ⟨j-1,by omega⟩
      have hlt_bd := g5_pow_slices_bound hK ha1 hjk hlo hhi hm.2 hne hne1 (g5MaxR j) 0 Blt rest r1
        (fun q hq => hd q (mem_filter.mp hq).1) (fun q hq => hband q (mem_filter.mp hq).1)
        (fun q hq => hv_hi q (mem_filter.mp hq).1) (fun q hq => (mem_filter.mp hq).2) (fun _ _ => one_dvd _)
        (fun q hq h => by have hqb:=hband q (mem_filter.mp hq).1; have:=Nat.le_of_dvd ((by positivity : 0<(10:ℕ)^j).trans_le hqb.1) (by simpa using h); omega)
        (by simpa using hrest)
      rw [←sum_filter_add_sum_filter_not B (fun q => 5^e∣q),Nat.mul_add]
      exact (Nat.add_le_add he_bd hlt_bd).trans_eq (by rw [←Nat.add_mul,Nat.sub_add_cancel le0])
theorem tailSum_le_rt (n j cls : ℕ) : tailSum n (10^j) cls ≤ recordTail n j :=
  sum_le_sum_of_subset fun _ hq => mem_filter.mpr ⟨(mem_filter.mp hq).1,(mem_filter.mp hq).2.1⟩

theorem tailSum_split {n lo mid cls : ℕ} (h1 : lo≤ mid) (h2 : mid≤10^15) :
    tailSum n lo cls = bandSum n lo mid cls + tailSum n mid cls := by
  unfold tailSum bandSum; simp only [sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases hc : if cls=4 then ¬16∣q else True
  · by_cases a : lo≤ q <;> by_cases b : q< mid <;> by_cases c : q<10^15
    · simp only [hc,a,b,c,show ¬mid≤ q by omega,and_true,if_true,if_false,add_zero]
    · exact False.elim (c (b.trans_le h2))
    · simp only [hc,a,b,c,show mid≤ q by omega,and_true,and_false,if_true,if_false,zero_add]
    · simp only [hc,a,b,c,and_false,false_and,if_false,add_zero]
    · simp only [hc,a,b,c,show ¬mid≤ q by omega,false_and,if_false,add_zero]
    · simp only [hc,a,b,c,and_false,false_and,if_false,add_zero]
    · exact False.elim (a (h1.trans (Nat.le_of_not_lt b)))
    · simp only [hc,a,b,c,and_false,false_and,if_false,add_zero]
  · simp only [hc,and_false,if_false,add_zero]

def maxNat (a b : ℕ) : ℕ :=
  match Nat.ble a b with
  | true => b
  | false => a
theorem le_maxNat_left (a b : ℕ) : a ≤ maxNat a b := by
  unfold maxNat
  cases h : Nat.ble a b
  · exact le_rfl
  · exact Nat.le_of_ble_eq_true h
theorem le_maxNat_right (a b : ℕ) : b ≤ maxNat a b := by
  unfold maxNat
  cases h : Nat.ble a b
  · exact le_of_lt (Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; cases h))
  · exact le_rfl
def dpRec : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n =>
    match Nat.beq n 0 with
    | true => 1
    | false => (n % 10) * dpRec fuel (n / 10)
def dpFast (n : ℕ) : ℕ :=
  match Nat.ble n 999 with
  | true =>
    match Nat.ble n 9 with
    | true => match Nat.beq n 0 with | true => 1 | false => n
    | false =>
      match Nat.ble n 99 with
      | true => (n % 10) * (n / 10)
      | false => (n % 10) * ((n / 10) % 10) * (n / 100)
  | false =>
    match Nat.ble n 99999 with
    | true =>
      match Nat.ble n 9999 with
      | true => (n % 10) * ((n / 10) % 10) * ((n / 100) % 10) * (n / 1000)
      | false => (n % 10) * ((n / 10) % 10) * ((n / 100) % 10) * ((n / 1000) % 10) * (n / 10000)
    | false =>
      match Nat.ble n 999999 with
      | true => (n % 10) * ((n / 10) % 10) * ((n / 100) % 10) * ((n / 1000) % 10) * ((n / 10000) % 10) * (n / 100000)
      | false =>
        match Nat.ble n 9999999 with
        | true => (n % 10) * ((n / 10) % 10) * ((n / 100) % 10) * ((n / 1000) % 10) * ((n / 10000) % 10) * ((n / 100000) % 10) * (n / 1000000)
        | false => dpRec 20 n
theorem digitProd_step {n : ℕ} (h : 0 < n) : digitProd n = (n % 10) * digitProd (n / 10) := by
  unfold digitProd
  rw [Nat.digits_def' (by decide : 1 < 10) h, List.prod_cons]
theorem digitProd_zero : digitProd 0 = 1 := rfl
theorem digitProd_lt_ten {n : ℕ} (h0 : 0 < n) (h10 : n < 10) : digitProd n = n := by
  rw [digitProd_step h0, Nat.div_eq_of_lt h10, digitProd_zero, Nat.mod_eq_of_lt h10, mul_one]
theorem dpRec_eq (fuel n : ℕ) (hn : n < 10^fuel) : dpRec fuel n = digitProd n := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ f ih =>
    unfold dpRec
    cases h : Nat.beq n 0
    · have hpos : 0 < n := by
        have hne : n ≠ 0 := fun h0 => by rw [h0] at h; cases h
        omega
      have hdiv : n / 10 < 10^f := by
        rw [pow_succ] at hn; omega
      rw [digitProd_step hpos, ih (n / 10) hdiv]
    · have h0 : n = 0 := Nat.eq_of_beq_eq_true h
      subst h0; rfl
theorem dpFast_eq {n : ℕ} (hn : n < 10^20) : dpFast n = digitProd n := by
  unfold dpFast
  cases h3 : Nat.ble n 999
  · have h3' : 1000 ≤ n := by
      have : ¬ n ≤ 999 := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h3; cases h3
      omega
    cases h5 : Nat.ble n 99999
    · have h5' : 100000 ≤ n := by
        have : ¬ n ≤ 99999 := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h5; cases h5
        omega
      cases h6 : Nat.ble n 999999
      · have h6' : 1000000 ≤ n := by
          have : ¬ n ≤ 999999 := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h6; cases h6
          omega
        cases h7 : Nat.ble n 9999999
        · exact dpRec_eq 20 n hn
        · have h7' : n ≤ 9999999 := Nat.le_of_ble_eq_true h7
          rw [digitProd_step (by omega), digitProd_step (by omega), digitProd_step (by omega),
            digitProd_step (by omega), digitProd_step (by omega), digitProd_step (by omega),
            digitProd_lt_ten (by omega) (by omega)]
          simp only [Nat.div_div_eq_div_mul]; ring
      · have h6' : n ≤ 999999 := Nat.le_of_ble_eq_true h6
        rw [digitProd_step (by omega), digitProd_step (by omega), digitProd_step (by omega),
          digitProd_step (by omega), digitProd_step (by omega),
          digitProd_lt_ten (by omega) (by omega)]
        simp only [Nat.div_div_eq_div_mul]; ring
    · have h5' : n ≤ 99999 := Nat.le_of_ble_eq_true h5
      cases h4 : Nat.ble n 9999
      · have h4' : 10000 ≤ n := by
          have : ¬ n ≤ 9999 := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h4; cases h4
          omega
        rw [digitProd_step (by omega), digitProd_step (by omega), digitProd_step (by omega),
          digitProd_step (by omega), digitProd_lt_ten (by omega) (by omega)]
        simp only [Nat.div_div_eq_div_mul]; ring
      · have h4' : n ≤ 9999 := Nat.le_of_ble_eq_true h4
        rw [digitProd_step (by omega), digitProd_step (by omega), digitProd_step (by omega),
          digitProd_lt_ten (by omega) (by omega)]
        simp only [Nat.div_div_eq_div_mul]; ring
  · have h3' : n ≤ 999 := Nat.le_of_ble_eq_true h3
    cases h1 : Nat.ble n 9
    · have h1' : 10 ≤ n := by
        have : ¬ n ≤ 9 := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h1; cases h1
        omega
      cases h2 : Nat.ble n 99
      · have h2' : 100 ≤ n := by
          have : ¬ n ≤ 99 := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h2; cases h2
          omega
        rw [digitProd_step (by omega), digitProd_step (by omega),
          digitProd_lt_ten (by omega) (by omega)]
        simp only [Nat.div_div_eq_div_mul]; ring
      · have h2' : n ≤ 99 := Nat.le_of_ble_eq_true h2
        rw [digitProd_step (by omega), digitProd_lt_ten (by omega) (by omega)]
    · have h1' : n ≤ 9 := Nat.le_of_ble_eq_true h1
      cases h0 : Nat.beq n 0
      · have hpos : 0 < n := by
          have hne : n ≠ 0 := fun hz => by rw [hz] at h0; cases h0
          omega
        exact (digitProd_lt_ten hpos (by omega)).symm
      · have hz : n = 0 := Nat.eq_of_beq_eq_true h0
        subst hz; rfl
theorem digitProd_le_of_div10_eq {u v : ℕ} (huv : u ≤ v) (hd : u / 10 = v / 10) :
    digitProd u ≤ digitProd v := by
  by_cases h0 : u = 0
  · subst h0
    by_cases hv : v = 0
    · subst hv; exact le_rfl
    · rw [digitProd_zero, digitProd_lt_ten (by omega) (by omega)]; omega
  · have hv0 : 0 < v := by omega
    rw [digitProd_step (by omega), digitProd_step hv0, hd]
    exact Nat.mul_le_mul_right _ (by omega)
def maxDp (lo hi : ℕ) : ℕ :=
  let a := lo / 10
  let b := hi / 10
  match Nat.beq a b with
  | true => dpFast hi
  | false => maxNat (9 * dpFast a) (dpFast hi)
theorem digitProd_le_maxDp {lo u hi : ℕ} (h1 : lo ≤ u) (h2 : u ≤ hi)
    (hgap : hi / 10 ≤ lo / 10 + 1) (hhi : hi < 10^20) :
    digitProd u ≤ maxDp lo hi := by
  unfold maxDp
  dsimp only
  cases h : Nat.beq (lo / 10) (hi / 10) <;> dsimp only
  · have hdiv_lo : lo / 10 ≤ u / 10 := Nat.div_le_div_right h1
    have hdiv_hi : u / 10 ≤ hi / 10 := Nat.div_le_div_right h2
    by_cases heq : u / 10 = hi / 10
    · calc digitProd u ≤ digitProd hi := digitProd_le_of_div10_eq h2 heq
        _ = dpFast hi := (dpFast_eq hhi).symm
        _ ≤ maxNat (9 * dpFast (lo / 10)) (dpFast hi) := le_maxNat_right _ _
    · have hulo : u / 10 = lo / 10 := by omega
      have h9 : digitProd ((lo / 10) * 10 + 9) = 9 * digitProd (lo / 10) := by
        by_cases ha0 : lo / 10 = 0
        · rw [ha0]; decide
        · exact digitProd_append (by omega) (by decide)
      calc digitProd u ≤ digitProd ((lo / 10) * 10 + 9) :=
            digitProd_le_of_div10_eq (by omega) (by omega)
        _ = 9 * digitProd (lo / 10) := h9
        _ = 9 * dpFast (lo / 10) := by rw [dpFast_eq (by omega)]
        _ ≤ maxNat (9 * dpFast (lo / 10)) (dpFast hi) := le_maxNat_left _ _
  · have heq : lo / 10 = hi / 10 := Nat.eq_of_beq_eq_true h
    have hdiv_lo : lo / 10 ≤ u / 10 := Nat.div_le_div_right h1
    have hdiv_hi : u / 10 ≤ hi / 10 := Nat.div_le_div_right h2
    rw [dpFast_eq hhi]
    exact digitProd_le_of_div10_eq h2 (by omega)
def lpW : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, v => v % 10
  | 2, v => (v % 10) * ((v / 10) % 10)
  | 3, v => (v % 10) * ((v / 10) % 10) * ((v / 100) % 10)
  | 4, v => (v % 10) * ((v / 10) % 10) * ((v / 100) % 10) * ((v / 1000) % 10)
  | 5, v => (v % 10) * ((v / 10) % 10) * ((v / 100) % 10) * ((v / 1000) % 10) * ((v / 10000) % 10)
  | 6, v => (v % 10) * ((v / 10) % 10) * ((v / 100) % 10) * ((v / 1000) % 10) * ((v / 10000) % 10) * ((v / 100000) % 10)
  | w + 1, v => (v % 10) * lpW w (v / 10)
theorem lpW_eq (w v : ℕ) : lpW w v = lowProduct w v := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih =>
    match w with
    | 0 => simp [lpW, lowProduct]
    | 1 => simp [lpW, lowProduct]
    | 2 => simp [lpW, lowProduct, Nat.div_div_eq_div_mul]; ring
    | 3 => simp [lpW, lowProduct, Nat.div_div_eq_div_mul]; ring
    | 4 => simp [lpW, lowProduct, Nat.div_div_eq_div_mul]; ring
    | 5 => simp [lpW, lowProduct, Nat.div_div_eq_div_mul]; ring
    | w' + 6 =>
      change (v % 10) * lpW (w' + 6) (v / 10) = (v % 10) * lowProduct (w' + 6) (v / 10)
      rw [ih]
theorem lowProduct_add_mul_pow (a k c b : ℕ) (hb : b < 10^k) :
    lowProduct (a + k) (c * 10^k + b) = lowProduct a c * lowProduct k b := by
  induction k generalizing b with
  | zero =>
    have : b = 0 := by omega
    subst this; simp [lowProduct]
  | succ k ih =>
    have hdiv : (c * 10^(k + 1) + b) / 10 = c * 10^k + b / 10 := by
      rw [pow_succ, ← Nat.mul_assoc]; omega
    have hmod : (c * 10^(k + 1) + b) % 10 = b % 10 := by
      rw [pow_succ, ← Nat.mul_assoc]; omega
    rw [show a + (k + 1) = (a + k) + 1 by omega, lowProduct, hmod, hdiv,
      ih (b / 10) (by rw [pow_succ] at hb; omega), lowProduct]
    ring
def max2_4 (u : ℕ) : ℕ :=
  maxNat (lpW 2 u) (maxNat (lpW 2 (u + 25)) (maxNat (lpW 2 (u + 50)) (lpW 2 (u + 75))))
theorem max2_4_spec : ∀ u : Fin 25, ∀ k : Fin 4, lowProduct 2 (u.val + 25 * k.val) ≤ max2_4 u.val := by
  decide +kernel
def max3_8 (u : ℕ) : ℕ :=
  maxNat
    (maxNat (maxNat (lpW 3 u) (lpW 3 (u + 125)))
            (maxNat (lpW 3 (u + 250)) (lpW 3 (u + 375))))
    (maxNat (maxNat (lpW 3 (u + 500)) (lpW 3 (u + 625)))
            (maxNat (lpW 3 (u + 750)) (lpW 3 (u + 875))))
theorem max3_8_spec : ∀ u : Fin 125, ∀ k : Fin 8, lowProduct 3 (u.val + 125 * k.val) ≤ max3_8 u.val := by
  decide +kernel
theorem bot_congr_mod {n q t w g m inv : ℕ}
    (hq : q ∣ n) (ht : n % 10^w = t) (hgq : g ∣ q) (hgm : m * g = 10^w) (_hm : 0 < m)
    (hinv : ((q / g) * inv) % m = 1 % m) :
    g ∣ t ∧ (n / q) % m = ((t / g) * inv) % m := by
  have hgpos : 0 < g := by
    have : 0 < 10^w := by positivity
    by_contra! hz; have : g = 0 := by omega
    subst this; simp at hgm; omega
  have hgn : g ∣ n := hgq.trans hq
  have hgt : g ∣ t := by
    rw [← ht]
    have hgw : g ∣ 10^w := ⟨m, by rw [← hgm, mul_comm]⟩
    exact (Nat.dvd_mod_iff hgw).mpr hgn
  refine ⟨hgt, ?_⟩
  have hmul : (q / g) * (n / q) = n / g := by
    apply Nat.eq_of_mul_eq_mul_right hgpos
    calc (q / g) * (n / q) * g = ((q / g) * g) * (n / q) := by ring
      _ = q * (n / q) := by rw [Nat.div_mul_cancel hgq]
      _ = n := Nat.mul_div_cancel' hq
      _ = (n / g) * g := (Nat.div_mul_cancel hgn).symm
  have hdiv_mod : (n / g) % m = t / g := by
    have h1 : n = (n / 10^w) * 10^w + t := by rw [← ht, mul_comm, Nat.div_add_mod]
    have h2 : n / g = (n / 10^w) * m + t / g := by
      apply Nat.eq_of_mul_eq_mul_right hgpos
      rw [Nat.div_mul_cancel hgn, Nat.add_mul, Nat.mul_assoc, hgm, Nat.div_mul_cancel hgt]
      exact h1
    have htlt : t / g < m := by
      have : t < m * g := by rw [hgm, ← ht]; exact Nat.mod_lt _ (by positivity)
      exact (Nat.div_lt_iff_lt_mul hgpos).mpr this
    rw [h2, mul_comm (n / 10^w) m, Nat.mul_add_mod, Nat.mod_eq_of_lt htlt]
  have hcong1 : (q / g) * (n / q) ≡ t / g [MOD m] := by
    change ((q / g) * (n / q)) % m = (t / g) % m
    rw [hmul, hdiv_mod, Nat.mod_eq_of_lt]
    have : t < m * g := by rw [hgm, ← ht]; exact Nat.mod_lt _ (by positivity)
    exact (Nat.div_lt_iff_lt_mul hgpos).mpr this
  have hinv_m : (q / g) * inv ≡ 1 [MOD m] := hinv
  have hmeq : n / q ≡ (t / g) * inv [MOD m] := by
    calc n / q = 1 * (n / q) := (one_mul _).symm
      _ ≡ ((q / g) * inv) * (n / q) [MOD m] := hinv_m.symm.mul_right _
      _ = ((q / g) * (n / q)) * inv := by ring
      _ ≡ (t / g) * inv [MOD m] := hcong1.mul_right _
  exact hmeq
theorem inv_mod_of_dvd {a inv M m : ℕ} (h : (a * inv) % M = 1) (hd : m ∣ M) :
    (a * inv) % m = 1 % m := by
  have hmod := Nat.mod_mod_of_dvd (a * inv) hd
  rw [h] at hmod
  exact hmod.symm
def inv1 (a : ℕ) : ℕ :=
  match a % 10 with
  | 1 => 1 | 3 => 7 | 7 => 3 | _ => 9
def newtonStep (M2 a x : ℕ) : ℕ :=
  (x * (M2 + 2 - (a * x) % M2)) % M2
def inv6 (a : ℕ) : ℕ :=
  let x1 := inv1 a
  let x2 := newtonStep 100 a x1
  let x4 := newtonStep 10000 a x2
  newtonStep 1000000 a x4
theorem newtonStep_spec {M M2 a x : ℕ} (hM2 : 1 < M2) (hd1 : M ∣ M2) (hd2 : M2 ∣ M * M)
    (hx : (a * x) % M = 1) : (a * newtonStep M2 a x) % M2 = 1 := by
  unfold newtonStep
  set r := (a * x) % M2
  have hrlt : r < M2 := Nat.mod_lt _ (by omega)
  have hrM : r % M = 1 := by
    have := Nat.mod_mod_of_dvd (a * x) hd1
    simpa [r, hx] using this
  have hM1 : 1 < M := by
    by_contra! hle
    have hM0 : M = 0 ∨ M = 1 := by omega
    rcases hM0 with rfl | rfl
    · simp at hd1; omega
    · rw [Nat.mod_one] at hrM; omega
  have hr1 : 1 ≤ r := by
    by_contra! hz; have : r = 0 := by omega
    rw [this, Nat.zero_mod] at hrM; omega
  have hMdvd : M ∣ r - 1 := ⟨r / M, by have := Nat.div_add_mod r M; omega⟩
  obtain ⟨c, hc⟩ := hMdvd
  have hsq : M2 ∣ (r - 1) * (r - 1) := by
    rw [hc, show M * c * (M * c) = (M * M) * (c * c) by ring]
    exact dvd_mul_of_dvd_left hd2 _
  have hkey : a * (x * (M2 + 2 - r)) ≡ r * (M2 + 2 - r) [MOD M2] := by
    rw [← Nat.mul_assoc]
    exact (Nat.mod_modEq (a * x) M2).symm.mul_right _
  have hstep1 : a * ((x * (M2 + 2 - r)) % M2) ≡ r * (M2 + 2 - r) [MOD M2] :=
    ((Nat.mod_modEq _ M2).mul_left a).trans hkey
  have hid : r * (M2 + 2 - r) + (r - 1) * (r - 1) = r * M2 + 1 := by
    zify [show r ≤ M2 + 2 by omega, hr1]
    ring
  obtain ⟨k, hk⟩ := hsq
  have hk_le : k ≤ r := by
    have : M2 * k ≤ r * M2 + 1 := by omega
    nlinarith
  have hadd : r * (M2 + 2 - r) = (r - k) * M2 + 1 := by
    have : (r - k) * M2 + M2 * k = r * M2 := by zify [hk_le]; ring
    omega
  have hres : (r * (M2 + 2 - r)) % M2 = 1 := by
    rw [hadd, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hM2]
  exact Eq.trans hstep1 hres
theorem inv6_spec {a : ℕ} (h2 : a % 2 ≠ 0) (h5 : a % 5 ≠ 0) : (a * inv6 a) % 1000000 = 1 := by
  have h1 : (a * inv1 a) % 10 = 1 := by
    unfold inv1
    have h10 : a % 10 = 1 ∨ a % 10 = 3 ∨ a % 10 = 7 ∨ a % 10 = 9 := by omega
    rcases h10 with h | h | h | h <;> (simp only [h]; omega)
  have h2' := newtonStep_spec (M := 10) (M2 := 100) (by decide) (by decide) (by decide) h1
  have h4' := newtonStep_spec (M := 100) (M2 := 10000) (by decide) (by decide) (by decide) h2'
  exact newtonStep_spec (M := 10000) (M2 := 1000000) (by decide) (by decide) (by decide) h4'
theorem term_bound_from_top_bot {K n p x w E_max e q wp top bot : ℕ}
    (hD : x + E_max + w ≤ K) (he : e ≤ E_max) (hwp : wp ≤ w)
    (hlo : p * 10^(K - x) ≤ n) (hhi : n < (p + 1) * 10^(K - x))
    (_hq : 1 ≤ q) (hlong : 10^w ≤ n / q + 1)
    (htop : ∀ u, (p * 10^e) / q ≤ u → u ≤ ((p + 1) * 10^e - 1) / q → digitProd u ≤ top)
    (hbot : lowProduct wp (n / q) ≤ bot) :
    digitProd (n / q) * 9^(x + E_max + w) ≤ (top * 9^(E_max - e) * bot * 9^(w - wp)) * 9^K := by
  set s := K - x - e
  have hswp : wp ≤ s := by omega
  have hlong_wp : 10^wp ≤ n / q + 1 :=
    (Nat.pow_le_pow_right (by decide : 0 < 10) hwp).trans hlong
  have hpre := prefix_low_bound (n / q) s wp hswp hlong_wp
  have hs_split : K - x = e + s := by omega
  have hdiv_lo : (p * 10^e) / q ≤ (n / q) / 10^s := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm q, ← Nat.div_div_eq_div_mul]
    apply Nat.div_le_div_right
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < 10^s), Nat.mul_assoc, ← pow_add, ← hs_split]
    exact hlo
  have hdiv_hi : (n / q) / 10^s ≤ ((p + 1) * 10^e - 1) / q := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm q, ← Nat.div_div_eq_div_mul]
    apply Nat.div_le_div_right
    have hlt : n / 10^s < (p + 1) * 10^e := by
      rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^s), Nat.mul_assoc, ← pow_add, ← hs_split]
      exact hhi
    omega
  have hdp_u : digitProd ((n / q) / 10^s) ≤ top := htop _ hdiv_lo hdiv_hi
  have hstep : digitProd (n / q) ≤ top * 9^(s - wp) * bot :=
    hpre.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ hdp_u) hbot)
  have hexp : s - wp + (x + E_max + w) = (E_max - e) + (w - wp) + K := by omega
  calc digitProd (n / q) * 9^(x + E_max + w)
      ≤ (top * 9^(s - wp) * bot) * 9^(x + E_max + w) := Nat.mul_le_mul_right _ hstep
    _ = top * bot * (9^(s - wp) * 9^(x + E_max + w)) := by ring
    _ = top * bot * 9^((E_max - e) + (w - wp) + K) := by rw [← pow_add, hexp]
    _ = (top * 9^(E_max - e) * bot * 9^(w - wp)) * 9^K := by rw [pow_add, pow_add]; ring
theorem bot0_sound {n q t w inv : ℕ} (hw : w ≤ 6) (hq : q ∣ n) (ht : n % 10^w = t)
    (hinv : (q * inv) % 1000000 = 1) :
    lowProduct w (n / q) ≤ lpW w ((t * inv) % 10^w) := by
  have hdvd : 10^w ∣ 1000000 := by
    have : 1000000 = 10^w * 10^(6 - w) := by rw [← pow_add, Nat.add_sub_of_le hw]; rfl
    exact ⟨10^(6 - w), this⟩
  have hinv' := inv_mod_of_dvd hinv hdvd
  have hc := bot_congr_mod (g := 1) (m := 10^w) hq ht (one_dvd q) (mul_one _) (by positivity)
    (by simpa using hinv')
  rw [lpW_eq, ← low_product_residue, hc.2]; simp
theorem bot1_sound {n q t w inv : ℕ} (hw1 : 1 ≤ w) (hw6 : w ≤ 6) (hq : q ∣ n) (ht : n % 10^w = t)
    (h2q : 2 ∣ q) (hinv : ((q / 2) * inv) % 1000000 = 1) :
    t % 2 = 0 ∧
      lowProduct w (n / q) ≤
        let r0 := ((t / 2) * inv) % (5 * 10^(w - 1))
        lpW (w - 1) r0 * (r0 / 10^(w - 1) + 5) := by
  have hm_eq : (5 * 10^(w - 1)) * 2 = 10^w := by
    conv_rhs => rw [show w = (w - 1) + 1 by omega, pow_succ]
    ring
  have hdvd : 5 * 10^(w - 1) ∣ 1000000 := by
    have h1 : 5 * 10^(w - 1) ∣ 10^w := ⟨2, hm_eq.symm⟩
    have h2 : 10^w ∣ 1000000 := ⟨10^(6 - w), by rw [← pow_add, Nat.add_sub_of_le hw6]; rfl⟩
    exact h1.trans h2
  have hc := bot_congr_mod (g := 2) (m := 5 * 10^(w - 1)) hq ht h2q hm_eq (by positivity)
    (inv_mod_of_dvd hinv hdvd)
  refine ⟨Nat.mod_eq_zero_of_dvd hc.1, ?_⟩
  set y := n / q
  set m := 5 * 10^(w - 1)
  set r0 := ((t / 2) * inv) % m
  have hr0lt : r0 < m := Nat.mod_lt _ (by positivity)
  have hym : y % m = r0 := hc.2
  have hsplit : y % 10^w = (y % 10^w / m) * m + r0 := by
    have : (y % 10^w) % m = r0 := by
      rw [Nat.mod_mod_of_dvd _ ⟨2, hm_eq.symm⟩, hym]
    rw [← this, mul_comm, Nat.div_add_mod]
  set k := y % 10^w / m
  have hk2 : k < 2 := by
    have : y % 10^w < m * 2 := by rw [hm_eq]; exact Nat.mod_lt _ (by positivity)
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < m)).mpr (by rw [mul_comm]; exact this)
  have hpow : 10^(w - 1) ∣ m := ⟨5, by dsimp [m]; ring⟩
  have hrem : r0 = (r0 / 10^(w - 1)) * 10^(w - 1) + r0 % 10^(w - 1) := by
    rw [mul_comm, Nat.div_add_mod]
  have hy_decomp : y % 10^w = (5 * k + r0 / 10^(w - 1)) * 10^(w - 1) + r0 % 10^(w - 1) := by
    rw [hsplit]; (conv_lhs => rw [hrem]); dsimp [m]; ring
  dsimp only
  rw [← low_product_residue w y, hy_decomp]
  conv_lhs => arg 1; rw [show w = 1 + (w - 1) by omega]
  rw [lowProduct_add_mul_pow 1 (w - 1) (5 * k + r0 / 10^(w - 1)) (r0 % 10^(w - 1))
      (Nat.mod_lt _ (by positivity)),
    low_product_residue, lpW_eq]
  have htop_lt : 5 * k + r0 / 10^(w - 1) < 10 := by
    have : r0 / 10^(w - 1) < 5 := by
      exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^(w - 1))).mpr (by dsimp [m] at hr0lt; linarith)
    omega
  have htop_le : lowProduct 1 (5 * k + r0 / 10^(w - 1)) ≤ r0 / 10^(w - 1) + 5 := by
    simp only [lowProduct, mul_one, Nat.mod_eq_of_lt htop_lt]
    omega
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ htop_le
theorem bot2_sound {n q t w inv : ℕ} (hw2 : 2 ≤ w) (hw6 : w ≤ 6) (hq : q ∣ n) (ht : n % 10^w = t)
    (h4q : 4 ∣ q) (hinv : ((q / 4) * inv) % 1000000 = 1) :
    t % 4 = 0 ∧
      lowProduct w (n / q) ≤
        let r0 := ((t / 4) * inv) % (25 * 10^(w - 2))
        lpW (w - 2) r0 * max2_4 (r0 / 10^(w - 2)) := by
  have hm_eq : (25 * 10^(w - 2)) * 4 = 10^w := by
    conv_rhs => rw [show w = (w - 2) + 2 by omega, pow_add]
    norm_num; ring
  have hdvd : 25 * 10^(w - 2) ∣ 1000000 :=
    dvd_trans ⟨4, hm_eq.symm⟩ ⟨10^(6 - w), by rw [← pow_add, Nat.add_sub_of_le hw6]; rfl⟩
  have hc := bot_congr_mod (g := 4) (m := 25 * 10^(w - 2)) hq ht h4q hm_eq (by positivity)
    (inv_mod_of_dvd hinv hdvd)
  refine ⟨Nat.mod_eq_zero_of_dvd hc.1, ?_⟩
  set y := n / q
  set m := 25 * 10^(w - 2)
  set r0 := ((t / 4) * inv) % m
  have hr0lt : r0 < m := Nat.mod_lt _ (by positivity)
  have hsplit : y % 10^w = (y % 10^w / m) * m + r0 := by
    have : (y % 10^w) % m = r0 := by rw [Nat.mod_mod_of_dvd _ ⟨4, hm_eq.symm⟩, hc.2]
    rw [← this, mul_comm, Nat.div_add_mod]
  set k := y % 10^w / m
  have hk4 : k < 4 := by
    have : y % 10^w < m * 4 := by rw [hm_eq]; exact Nat.mod_lt _ (by positivity)
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < m)).mpr (by rw [mul_comm]; exact this)
  have hrem : r0 = (r0 / 10^(w - 2)) * 10^(w - 2) + r0 % 10^(w - 2) := by
    rw [mul_comm, Nat.div_add_mod]
  have hy_decomp : y % 10^w = (r0 / 10^(w - 2) + 25 * k) * 10^(w - 2) + r0 % 10^(w - 2) := by
    rw [hsplit]; (conv_lhs => rw [hrem]); dsimp [m]; ring
  dsimp only
  rw [← low_product_residue w y, hy_decomp]
  conv_lhs => arg 1; rw [show w = 2 + (w - 2) by omega]
  rw [lowProduct_add_mul_pow 2 (w - 2) (r0 / 10^(w - 2) + 25 * k) (r0 % 10^(w - 2))
      (Nat.mod_lt _ (by positivity)),
    low_product_residue, lpW_eq]
  have hult : r0 / 10^(w - 2) < 25 :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^(w - 2))).mpr (by dsimp [m] at hr0lt; linarith)
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (max2_4_spec ⟨r0 / 10^(w - 2), hult⟩ ⟨k, hk4⟩)
theorem bot3_sound {n q t w inv : ℕ} (hw3 : 3 ≤ w) (hw6 : w ≤ 6) (hq : q ∣ n) (ht : n % 10^w = t)
    (h8q : 8 ∣ q) (hinv : ((q / 8) * inv) % 1000000 = 1) :
    t % 8 = 0 ∧
      lowProduct w (n / q) ≤
        let r0 := ((t / 8) * inv) % (125 * 10^(w - 3))
        lpW (w - 3) r0 * max3_8 (r0 / 10^(w - 3)) := by
  have hm_eq : (125 * 10^(w - 3)) * 8 = 10^w := by
    conv_rhs => rw [show w = (w - 3) + 3 by omega, pow_add]
    norm_num; ring
  have hdvd : 125 * 10^(w - 3) ∣ 1000000 :=
    dvd_trans ⟨8, hm_eq.symm⟩ ⟨10^(6 - w), by rw [← pow_add, Nat.add_sub_of_le hw6]; rfl⟩
  have hc := bot_congr_mod (g := 8) (m := 125 * 10^(w - 3)) hq ht h8q hm_eq (by positivity)
    (inv_mod_of_dvd hinv hdvd)
  refine ⟨Nat.mod_eq_zero_of_dvd hc.1, ?_⟩
  set y := n / q
  set m := 125 * 10^(w - 3)
  set r0 := ((t / 8) * inv) % m
  have hr0lt : r0 < m := Nat.mod_lt _ (by positivity)
  have hsplit : y % 10^w = (y % 10^w / m) * m + r0 := by
    have : (y % 10^w) % m = r0 := by rw [Nat.mod_mod_of_dvd _ ⟨8, hm_eq.symm⟩, hc.2]
    rw [← this, mul_comm, Nat.div_add_mod]
  set k := y % 10^w / m
  have hk8 : k < 8 := by
    have : y % 10^w < m * 8 := by rw [hm_eq]; exact Nat.mod_lt _ (by positivity)
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < m)).mpr (by rw [mul_comm]; exact this)
  have hrem : r0 = (r0 / 10^(w - 3)) * 10^(w - 3) + r0 % 10^(w - 3) := by
    rw [mul_comm, Nat.div_add_mod]
  have hy_decomp : y % 10^w = (r0 / 10^(w - 3) + 125 * k) * 10^(w - 3) + r0 % 10^(w - 3) := by
    rw [hsplit]; (conv_lhs => rw [hrem]); dsimp [m]; ring
  dsimp only
  rw [← low_product_residue w y, hy_decomp]
  conv_lhs => arg 1; rw [show w = 3 + (w - 3) by omega]
  rw [lowProduct_add_mul_pow 3 (w - 3) (r0 / 10^(w - 3) + 125 * k) (r0 % 10^(w - 3))
      (Nat.mod_lt _ (by positivity)),
    low_product_residue, lpW_eq]
  have hult : r0 / 10^(w - 3) < 125 :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^(w - 3))).mpr (by dsimp [m] at hr0lt; linarith)
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (max3_8_spec ⟨r0 / 10^(w - 3), hult⟩ ⟨k, hk8⟩)
theorem bot5a_sound {n q t w inv : ℕ} (hw1 : 1 ≤ w) (hw6 : w ≤ 6) (hq : q ∣ n) (ht : n % 10^w = t)
    (h5q : 5 ∣ q) (hinv : ((q / 5) * inv) % 1000000 = 1) :
    t % 5 = 0 ∧
      lowProduct w (n / q) ≤
        let r0 := ((t / 5) * inv) % (2 * 10^(w - 1))
        lpW (w - 1) r0 * (r0 / 10^(w - 1) + 8) := by
  have hm_eq : (2 * 10^(w - 1)) * 5 = 10^w := by
    conv_rhs => rw [show w = (w - 1) + 1 by omega, pow_succ]
    ring
  have hdvd : 2 * 10^(w - 1) ∣ 1000000 :=
    dvd_trans ⟨5, hm_eq.symm⟩ ⟨10^(6 - w), by rw [← pow_add, Nat.add_sub_of_le hw6]; rfl⟩
  have hc := bot_congr_mod (g := 5) (m := 2 * 10^(w - 1)) hq ht h5q hm_eq (by positivity)
    (inv_mod_of_dvd hinv hdvd)
  refine ⟨Nat.mod_eq_zero_of_dvd hc.1, ?_⟩
  set y := n / q
  set m := 2 * 10^(w - 1)
  set r0 := ((t / 5) * inv) % m
  have hr0lt : r0 < m := Nat.mod_lt _ (by positivity)
  have hsplit : y % 10^w = (y % 10^w / m) * m + r0 := by
    have : (y % 10^w) % m = r0 := by rw [Nat.mod_mod_of_dvd _ ⟨5, hm_eq.symm⟩, hc.2]
    rw [← this, mul_comm, Nat.div_add_mod]
  set k := y % 10^w / m
  have hk5 : k < 5 := by
    have : y % 10^w < m * 5 := by rw [hm_eq]; exact Nat.mod_lt _ (by positivity)
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < m)).mpr (by rw [mul_comm]; exact this)
  have hrem : r0 = (r0 / 10^(w - 1)) * 10^(w - 1) + r0 % 10^(w - 1) := by
    rw [mul_comm, Nat.div_add_mod]
  have hy_decomp : y % 10^w = (2 * k + r0 / 10^(w - 1)) * 10^(w - 1) + r0 % 10^(w - 1) := by
    rw [hsplit]; (conv_lhs => rw [hrem]); dsimp [m]; ring
  dsimp only
  rw [← low_product_residue w y, hy_decomp]
  conv_lhs => arg 1; rw [show w = 1 + (w - 1) by omega]
  rw [lowProduct_add_mul_pow 1 (w - 1) (2 * k + r0 / 10^(w - 1)) (r0 % 10^(w - 1))
      (Nat.mod_lt _ (by positivity)),
    low_product_residue, lpW_eq]
  have htop_lt : 2 * k + r0 / 10^(w - 1) < 10 := by
    have : r0 / 10^(w - 1) < 2 :=
      (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^(w - 1))).mpr (by dsimp [m] at hr0lt; linarith)
    omega
  have htop_le : lowProduct 1 (2 * k + r0 / 10^(w - 1)) ≤ r0 / 10^(w - 1) + 8 := by
    simp only [lowProduct, mul_one, Nat.mod_eq_of_lt htop_lt]
    omega
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ htop_le
theorem bot2_w1_sound {n q t inv : ℕ} (hq : q ∣ n) (ht : n % 10 = t)
    (h4q : 4 ∣ q) (hinv : ((q / 4) * inv) % 1000000 = 1) :
    t % 2 = 0 ∧ lowProduct 1 (n / q) ≤ ((t / 2) * (3 * inv)) % 5 + 5 := by
  have h2q : 2 ∣ q := dvd_trans (by decide) h4q
  have hq2 : q / 2 = 2 * (q / 4) := by omega
  have hinv5 : ((q / 2) * (3 * inv)) % 5 = 1 % 5 := by
    have h1 := inv_mod_of_dvd hinv (by decide : 5 ∣ 1000000)
    rw [hq2, show 2 * (q / 4) * (3 * inv) = 6 * ((q / 4) * inv) by ring,
      Nat.mul_mod, h1]
  have hc := bot_congr_mod (w := 1) (g := 2) (m := 5) hq (by simpa using ht) h2q (by decide) (by decide) hinv5
  refine ⟨Nat.mod_eq_zero_of_dvd hc.1, ?_⟩
  simp only [lowProduct, mul_one]
  have hmod5 : (n / q % 10) % 5 = (n / q) % 5 := Nat.mod_mod_of_dvd _ (by decide)
  rw [hc.2] at hmod5
  have : n / q % 10 < 10 := Nat.mod_lt _ (by decide)
  omega
theorem bot3_w1_sound {n q t inv : ℕ} (hq : q ∣ n) (ht : n % 10 = t)
    (h8q : 8 ∣ q) (hinv : ((q / 8) * inv) % 1000000 = 1) :
    t % 2 = 0 ∧ lowProduct 1 (n / q) ≤ ((t / 2) * (4 * inv)) % 5 + 5 := by
  have h2q : 2 ∣ q := dvd_trans (by decide) h8q
  have hq2 : q / 2 = 4 * (q / 8) := by omega
  have hinv5 : ((q / 2) * (4 * inv)) % 5 = 1 % 5 := by
    have h1 := inv_mod_of_dvd hinv (by decide : 5 ∣ 1000000)
    rw [hq2, show 4 * (q / 8) * (4 * inv) = 16 * ((q / 8) * inv) by ring,
      Nat.mul_mod, h1]
  have hc := bot_congr_mod (w := 1) (g := 2) (m := 5) hq (by simpa using ht) h2q (by decide) (by decide) hinv5
  refine ⟨Nat.mod_eq_zero_of_dvd hc.1, ?_⟩
  simp only [lowProduct, mul_one]
  have hmod5 : (n / q % 10) % 5 = (n / q) % 5 := Nat.mod_mod_of_dvd _ (by decide)
  rw [hc.2] at hmod5
  have : n / q % 10 < 10 := Nat.mod_lt _ (by decide)
  omega
theorem bot3_w2_sound {n q t inv : ℕ} (hq : q ∣ n) (ht : n % 100 = t)
    (h8q : 8 ∣ q) (hinv : ((q / 8) * inv) % 1000000 = 1) :
    t % 4 = 0 ∧ lowProduct 2 (n / q) ≤ max2_4 (((t / 4) * (13 * inv)) % 25) := by
  have h4q : 4 ∣ q := dvd_trans (by decide) h8q
  have hq4 : q / 4 = 2 * (q / 8) := by omega
  have hinv25 : ((q / 4) * (13 * inv)) % 25 = 1 % 25 := by
    have h1 := inv_mod_of_dvd hinv (by decide : 25 ∣ 1000000)
    rw [hq4, show 2 * (q / 8) * (13 * inv) = 26 * ((q / 8) * inv) by ring,
      Nat.mul_mod, h1]
  have hc := bot_congr_mod (w := 2) (g := 4) (m := 25) hq (by simpa using ht) h4q (by decide) (by decide) hinv25
  refine ⟨Nat.mod_eq_zero_of_dvd hc.1, ?_⟩
  set r0 := ((t / 4) * (13 * inv)) % 25
  have hr0lt : r0 < 25 := Nat.mod_lt _ (by decide)
  have hsplit : (n / q) % 100 = r0 + 25 * ((n / q) % 100 / 25) := by
    have hmod25 : ((n / q) % 100) % 25 = r0 := by rw [Nat.mod_mod_of_dvd _ (by decide), hc.2]
    have := Nat.div_add_mod ((n / q) % 100) 25
    omega
  have hk4 : (n / q) % 100 / 25 < 4 := by
    have : (n / q) % 100 < 100 := Nat.mod_lt _ (by decide)
    omega
  rw [← low_product_residue 2 (n / q), show (10:ℕ)^2 = 100 by decide, hsplit]
  exact max2_4_spec ⟨r0, hr0lt⟩ ⟨(n / q) % 100 / 25, hk4⟩
theorem bot5b_sound {n q t w v5 inv : ℕ} (hw6 : w ≤ 6) (hq : q ∣ n) (ht : n % 10^w = t)
    (h5q : 5^v5 ∣ q) (hinv : ((q / 5^v5) * inv) % 1000000 = 1) :
    5^(min v5 w) ∣ t ∧
      (v5 ≤ w → lowProduct (w - v5) (n / q) ≤ lpW (w - v5) (((t / 5^v5) * inv) % 10^(w - v5))) := by
  have hgq : 5^(min v5 w) ∣ q := (Nat.pow_dvd_pow 5 (min_le_left v5 w)).trans h5q
  have hgw : 5^(min v5 w) ∣ 10^w := by
    have : 5^(min v5 w) ∣ 5^w := Nat.pow_dvd_pow 5 (min_le_right v5 w)
    exact this.trans ⟨2^w, by rw [← mul_pow]; norm_num⟩
  have hgt : 5^(min v5 w) ∣ t := by
    rw [← ht]; exact (Nat.dvd_mod_iff hgw).mpr (hgq.trans hq)
  refine ⟨hgt, fun hvw => ?_⟩
  have hm_eq : (2^v5 * 10^(w - v5)) * 5^v5 = 10^w := by
    calc (2^v5 * 10^(w - v5)) * 5^v5 = (2 * 5)^v5 * 10^(w - v5) := by rw [mul_pow]; ring
      _ = 10^w := by rw [show 2 * 5 = 10 by decide, ← pow_add, Nat.add_sub_of_le hvw]
  have hdvd_wp : 10^(w - v5) ∣ 2^v5 * 10^(w - v5) := dvd_mul_left _ _
  have hdvd6 : 10^(w - v5) ∣ 1000000 :=
    ⟨10^(6 - (w - v5)), by rw [← pow_add, Nat.add_sub_of_le (by omega)]; rfl⟩
  have hinv_m : ((q / 5^v5) * inv) % 10^(w - v5) = 1 % 10^(w - v5) := inv_mod_of_dvd hinv hdvd6
  have h1 : (q / 5^v5) * (n / q) = n / 5^v5 := by
    have hp : 0 < 5^v5 := by positivity
    apply Nat.eq_of_mul_eq_mul_right hp
    calc (q / 5^v5) * (n / q) * 5^v5 = ((q / 5^v5) * 5^v5) * (n / q) := by ring
      _ = q * (n / q) := by rw [Nat.div_mul_cancel h5q]
      _ = n := Nat.mul_div_cancel' hq
      _ = (n / 5^v5) * 5^v5 := (Nat.div_mul_cancel (h5q.trans hq)).symm
  have hgt' : 5^v5 ∣ t := by simpa [Nat.min_eq_left hvw] using hgt
  have hdiv_mod : (n / 5^v5) % (2^v5 * 10^(w - v5)) = t / 5^v5 := by
    have hp : 0 < 5^v5 := by positivity
    have hn1 : n = (n / 10^w) * 10^w + t := by rw [← ht, mul_comm, Nat.div_add_mod]
    have hn2 : n / 5^v5 = (n / 10^w) * (2^v5 * 10^(w - v5)) + t / 5^v5 := by
      apply Nat.eq_of_mul_eq_mul_right hp
      rw [Nat.div_mul_cancel (h5q.trans hq), Nat.add_mul, Nat.mul_assoc, hm_eq, Nat.div_mul_cancel hgt']
      exact hn1
    have htlt : t / 5^v5 < 2^v5 * 10^(w - v5) := by
      have : t < (2^v5 * 10^(w - v5)) * 5^v5 := by rw [hm_eq, ← ht]; exact Nat.mod_lt _ (by positivity)
      exact (Nat.div_lt_iff_lt_mul hp).mpr this
    rw [hn2, mul_comm (n / 10^w), Nat.mul_add_mod, Nat.mod_eq_of_lt htlt]
  have hmod_wp : (q / 5^v5) * (n / q) ≡ t / 5^v5 [MOD 10^(w - v5)] := by
    change ((q / 5^v5) * (n / q)) % 10^(w - v5) = (t / 5^v5) % 10^(w - v5)
    rw [h1, ← Nat.mod_mod_of_dvd (n / 5^v5) hdvd_wp, hdiv_mod]
  have hinv_meq : (q / 5^v5) * inv ≡ 1 [MOD 10^(w - v5)] := hinv_m
  have hy_mod : (n / q) % 10^(w - v5) = ((t / 5^v5) * inv) % 10^(w - v5) := by
    change n / q ≡ (t / 5^v5) * inv [MOD 10^(w - v5)]
    calc n / q = 1 * (n / q) := (one_mul _).symm
      _ ≡ ((q / 5^v5) * inv) * (n / q) [MOD 10^(w - v5)] := hinv_meq.symm.mul_right _
      _ = ((q / 5^v5) * (n / q)) * inv := by ring
      _ ≡ (t / 5^v5) * inv [MOD 10^(w - v5)] := hmod_wp.mul_right _
  rw [lpW_eq, ← low_product_residue, hy_mod]
theorem digitProd_all_nines (k : ℕ) : digitProd (10^k - 1) = 9^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; decide
    · have hpos : 0 < 10^k - 1 := by
        have : 10 ≤ 10^k := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ k)
        omega
      have heq : 10^(k + 1) - 1 = (10^k - 1) * 10 + 9 := by
        have : 1 ≤ 10^k := Nat.one_le_pow _ _ (by decide)
        rw [pow_succ]; omega
      rw [heq, digitProd_append hpos (by decide), ih, pow_succ']
theorem digitProd_four_nines (k : ℕ) : digitProd (5 * 10^k - 1) = 4 * 9^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpos : 0 < 5 * 10^k - 1 := by
      have : 1 ≤ 10^k := Nat.one_le_pow _ _ (by decide)
      omega
    have heq : 5 * 10^(k + 1) - 1 = (5 * 10^k - 1) * 10 + 9 := by
      have : 1 ≤ 10^k := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]; omega
    rw [heq, digitProd_append hpos (by decide), ih, pow_succ]
    ring
theorem digitProd_24_nines (k : ℕ) : digitProd (25 * 10^k - 1) = 8 * 9^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpos : 0 < 25 * 10^k - 1 := by
      have : 1 ≤ 10^k := Nat.one_le_pow _ _ (by decide)
      omega
    have heq : 25 * 10^(k + 1) - 1 = (25 * 10^k - 1) * 10 + 9 := by
      have : 1 ≤ 10^k := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]; omega
    rw [heq, digitProd_append hpos (by decide), ih, pow_succ]
    ring
theorem digitProd_append_block {a b k : ℕ} (ha : 0 < a) (hb : b < 10^k) (hblen : 10^(k - 1) ≤ b)
    (hk : 1 ≤ k) : digitProd (a * 10^k + b) = digitProd a * digitProd b := by
  have hlong : 10^k ≤ a * 10^k + b + 1 := by
    have : 1 * 10^k ≤ a * 10^k := Nat.mul_le_mul_right _ ha
    omega
  rw [split_low_product k (a * 10^k + b) hlong]
  have hdiv : (a * 10^k + b) / 10^k = a := by
    rw [mul_comm a, Nat.mul_add_div (by positivity : 0 < 10^k), Nat.div_eq_of_lt hb, add_zero]
  have hmod : lowProduct k (a * 10^k + b) = lowProduct k b := by
    rw [← low_product_residue k (a * 10^k + b), mul_comm a, Nat.mul_add_mod,
      low_product_residue]
  have hdpb : digitProd b = lowProduct k b := by
    have hlongb : 10^(k - 1) ≤ b + 1 := by omega
    have hbpos : 0 < b := (by positivity : 0 < 10^(k - 1)).trans_le hblen
    rw [split_low_product (k - 1) b hlongb]
    have hlt10 : b / 10^(k - 1) < 10 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^(k - 1)), ← pow_succ', Nat.sub_add_cancel hk]
      exact hb
    have hpos1 : 0 < b / 10^(k - 1) :=
      (Nat.div_pos hblen (by positivity : 0 < 10^(k - 1)))
    have hdecomp : b = (b / 10^(k - 1)) * 10^(k - 1) + b % 10^(k - 1) := by
      rw [mul_comm, Nat.div_add_mod]
    conv_rhs =>
      rw [show k = 1 + (k - 1) by omega, hdecomp,
        lowProduct_add_mul_pow 1 (k - 1) _ _ (Nat.mod_lt _ (by positivity)),
        low_product_residue]
    simp only [lowProduct, mul_one, Nat.mod_eq_of_lt hlt10, digitProd_lt_ten hpos1 hlt10]; exact mul_comm _ _
  rw [hdiv, hmod, hdpb]; exact mul_comm _ _
theorem exists_highest_non_nine {K n x w : ℕ} (hx : 2 ≤ x) (hw : 2 ≤ w) (hK : x + w + 3 ≤ K)
    (hlo : (10^x - 1) * 10^(K - x) ≤ n) (hlt : n < 10^K - 10^w + (n % 10^w)) :
    ∃ m d r, w ≤ m ∧ m + x < K ∧ d ≤ 8 ∧ r < 10^m ∧
      n = (10^(K - 1 - m) - 1) * 10^(m + 1) + d * 10^m + r := by
  have hpow : 10^K = 10^w * 10^(K - w) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have h1le_Kw : 1 ≤ 10^(K - w) := Nat.one_le_pow _ _ (by decide)
  have hdivw : n / 10^w < 10^(K - w) - 1 := by
    have h1 : n = (n / 10^w) * 10^w + n % 10^w := by rw [mul_comm, Nat.div_add_mod]
    have h3 : (10^(K - w) - 1) * 10^w = 10^K - 10^w := by
      rw [Nat.sub_mul, one_mul, mul_comm, ← hpow]
    have h4 : (n / 10^w) * 10^w < (10^(K - w) - 1) * 10^w := by omega
    exact Nat.lt_of_mul_lt_mul_right h4
  set M := 10^(K - w) - 1 - n / 10^w with hMdef
  have hMpos : 0 < M := by dsimp [M]; omega
  have hM_add : M + n / 10^w = 10^(K - w) - 1 := Nat.sub_add_cancel (Nat.le_of_lt hdivw)
  have hnw_eq : n / 10^w = 10^(K - w) - 1 - M := Nat.eq_sub_of_add_eq' hM_add
  set j := Nat.log 10 M
  have hjlo : 10^j ≤ M := Nat.pow_log_le_self 10 hMpos.ne'
  have hjhi : M < 10^(j + 1) := Nat.lt_pow_succ_log_self (by decide) M
  have hMlt : M < 10^(K - x - w) := by
    have hnw : (10^x - 1) * 10^(K - x - w) ≤ n / 10^w := by
      rw [Nat.le_div_iff_mul_le (by positivity : 0 < 10^w), Nat.mul_assoc, ← pow_add,
        show K - x - w + w = K - x by omega]
      exact hlo
    have h1 : 1 ≤ 10^x := Nat.one_le_pow _ _ (by decide)
    have h2 : (10^x - 1) * 10^(K - x - w) + 10^(K - x - w) = 10^(K - w) := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h1), ← pow_add,
        show x + (K - x - w) = K - w by omega]
    have h3 : 1 ≤ 10^(K - x - w) := Nat.one_le_pow _ _ (by decide)
    omega
  have hjlt : j < K - x - w := by
    by_contra! hge
    have := (Nat.pow_le_pow_right (by decide : 0 < 10) hge).trans hjlo
    omega
  set m := w + j
  have hm_w : w ≤ m := by omega
  have hm_K : m + x < K := by omega
  have htop : n / 10^(m + 1) = 10^(K - 1 - m) - 1 := by
    have h1 : n / 10^w = 10^(K - w) - 1 - M := hnw_eq
    have hdiv : n / 10^(m + 1) = (n / 10^w) / 10^(j + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, show w + (j + 1) = m + 1 by omega]
    rw [hdiv, h1]
    have hpow2 : 10^(K - w) = 10^(K - 1 - m) * 10^(j + 1) := by
      rw [← pow_add]; congr 1; omega
    have h1le : 1 ≤ 10^(K - 1 - m) := Nat.one_le_pow _ _ (by decide)
    have h1j : 10^(j + 1) ≤ 10^(K - 1 - m) * 10^(j + 1) := Nat.le_mul_of_pos_left _ h1le
    have hsub : 10^(K - w) - 1 - M = 10^(j + 1) * (10^(K - 1 - m) - 1) + (10^(j + 1) - 1 - M) := by
      rw [hpow2, mul_comm (10^(j + 1)), Nat.sub_mul, one_mul]; omega
    rw [hsub, Nat.mul_add_div (by positivity : 0 < 10^(j + 1)),
      Nat.div_eq_of_lt (by omega : 10^(j + 1) - 1 - M < 10^(j + 1)), add_zero]
  set d := (n / 10^m) % 10
  set r := n % 10^m
  have hd8 : d ≤ 8 := by
    have h1 : n / 10^w = 10^(K - w) - 1 - M := hnw_eq
    have hdiv : n / 10^m = (n / 10^w) / 10^j := by
      rw [Nat.div_div_eq_div_mul, ← pow_add]
    have hpow3 : 10^(K - w) = 10^(K - m) * 10^j := by rw [← pow_add]; congr 1; omega
    have hMge : 10^j ≤ M := hjlo
    have h1m : 1 ≤ 10^(K - m) := Nat.one_le_pow _ _ (by decide)
    have h1mj : 10^j ≤ 10^(K - m) * 10^j := Nat.le_mul_of_pos_left _ h1m
    have hlt_top : n / 10^m < 10^(K - m) - 1 := by
      rw [hdiv, h1]
      have : 10^(K - w) - 1 - M < (10^(K - m) - 1) * 10^j := by
        rw [hpow3, Nat.sub_mul, one_mul]; omega
      exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^j)).mpr this
    have hdiv10 : (n / 10^m) / 10 = 10^(K - 1 - m) - 1 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact htop
    have hpow4 : 10^(K - m) = 10^(K - 1 - m) * 10 := by rw [← pow_succ]; congr 1; omega
    have : n / 10^m = (10^(K - 1 - m) - 1) * 10 + d := by
      rw [← hdiv10, mul_comm, Nat.div_add_mod]
    have h1le : 1 ≤ 10^(K - 1 - m) := Nat.one_le_pow _ _ (by decide)
    have : (10^(K - 1 - m) - 1) * 10 + 9 = 10^(K - m) - 1 := by
      rw [hpow4, Nat.sub_mul, one_mul]; omega
    omega
  refine ⟨m, d, r, hm_w, hm_K, hd8, Nat.mod_lt _ (by positivity), ?_⟩
  have h1 : n = (n / 10^m) * 10^m + r := by rw [mul_comm, Nat.div_add_mod]
  have h2 : n / 10^m = (10^(K - 1 - m) - 1) * 10 + d := by
    have hdiv10 : (n / 10^m) / 10 = 10^(K - 1 - m) - 1 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact htop
    rw [← hdiv10, mul_comm, Nat.div_add_mod]
  rw [h1, h2, Nat.add_mul, Nat.mul_assoc, ← pow_succ']
theorem spoiled_middle_1 {K n x w D : ℕ} (hx : 2 ≤ x) (hw : 2 ≤ w) (hK : x + w + 3 ≤ K)
    (hD : 1 ≤ D) (hn : n < 10^K - 4) (hlo : (10^x - 1) * 10^(K - x) ≤ n) (ht : n % 10^w = 10^w - 1) :
    digitProd (n / 1) * 9^D ≤ (8 * 9^(D - 1)) * 9^K := by
  have hlt : n < 10^K - 10^w + n % 10^w := by
    rw [ht]
    have : 4 ≤ 10^w := by
      have := Nat.pow_le_pow_right (by decide : 0 < 10) hw; omega
    have : 10^w ≤ 10^K := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega)
    omega
  obtain ⟨m, d, r, hm_w, hm_K, hd8, hrlt, hn_eq⟩ := exists_highest_non_nine hx hw hK hlo hlt
  have hdiv : n / 10^m = (10^(K - 1 - m) - 1) * 10 + d := by
    rw [hn_eq, show (10^(K - 1 - m) - 1) * 10^(m + 1) + d * 10^m + r =
      10^m * ((10^(K - 1 - m) - 1) * 10 + d) + r by rw [pow_succ]; ring,
      Nat.mul_add_div (by positivity : 0 < 10^m), Nat.div_eq_of_lt hrlt, add_zero]
  have hHpos : 0 < 10^(K - 1 - m) - 1 := by
    have : 10 ≤ 10^(K - 1 - m) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ K - 1 - m)
    omega
  have hdp : digitProd n ≤ 8 * 9^(K - 1) := by
    calc digitProd n ≤ digitProd (n / 10^m) * 9^m := digitProd_suffix_bound n m
      _ = d * 9^(K - 1 - m) * 9^m := by
          rw [hdiv, digitProd_append hHpos (by omega), digitProd_all_nines]
      _ = d * 9^(K - 1) := by rw [Nat.mul_assoc, ← pow_add, show K - 1 - m + m = K - 1 by omega]
      _ ≤ 8 * 9^(K - 1) := Nat.mul_le_mul_right _ hd8
  rw [Nat.div_one]
  calc digitProd n * 9^D ≤ (8 * 9^(K - 1)) * 9^D := Nat.mul_le_mul_right _ hdp
    _ = (8 * 9^(D - 1)) * 9^K := by
        conv_lhs => rw [show D = (D - 1) + 1 by omega, pow_succ]
        conv_rhs => rw [show K = (K - 1) + 1 by omega, pow_succ]
        ring
theorem spoiled2_fin :
    ∀ d : Fin 9, ∀ c : Fin 5, 72 * d.val + 4 * dpFast (50 + 5 * d.val + c.val) ≤ 792 := by
  decide +kernel
theorem spoiled_middle_2 {K n x w D : ℕ} (hx : 2 ≤ x) (hw : 2 ≤ w) (hK : x + w + 3 ≤ K)
    (hD : 2 ≤ D) (hn : n < 10^K - 4) (hlo : (10^x - 1) * 10^(K - x) ≤ n) (ht : n % 10^w = 10^w - 2) :
    (digitProd (n / 1) + digitProd (n / 2)) * 9^D ≤ (88 * 9^(D - 2)) * 9^K := by
  have hlt : n < 10^K - 10^w + n % 10^w := by
    rw [ht]
    have : 10 ≤ 10^w := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ w)
    have : 10^w ≤ 10^K := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega)
    omega
  obtain ⟨m, d, r, hm_w, hm_K, hd8, hrlt, hn_eq⟩ := exists_highest_non_nine hx hw hK hlo hlt
  set L := K - 1 - m
  have hL2 : 2 ≤ L := by omega
  have hm2 : 2 ≤ m := by omega
  have hn10 : n % 10 = 8 := by
    have h10w : 10 ∣ 10^w := ⟨10^(w - 1), by conv_lhs => rw [show w = (w - 1) + 1 by omega, pow_succ']⟩
    have := Nat.mod_mod_of_dvd n h10w
    rw [ht] at this
    have h100 : 100 ∣ 10^w := ⟨10^(w - 2), by (conv_lhs => rw [show w = (w - 2) + 2 by omega, pow_add]); ring⟩
    obtain ⟨k, hk⟩ := h100
    have hkpos : 1 ≤ k := by
      have : 0 < 10^w := by positivity
      omega
    rw [hk] at this
    omega
  have hq1 : digitProd n ≤ 72 * d * 9^(K - 3) := by
    have hdiv : n / 10^m = (10^L - 1) * 10 + d := by
      rw [hn_eq, show (10^L - 1) * 10^(m + 1) + d * 10^m + r =
        10^m * ((10^L - 1) * 10 + d) + r by rw [pow_succ]; ring,
        Nat.mul_add_div (by positivity : 0 < 10^m), Nat.div_eq_of_lt hrlt, add_zero]
    have hHpos : 0 < 10^L - 1 := by
      have : 100 ≤ 10^L := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hL2
      omega
    have hpos : 0 < n := by
      have : 10 ≤ 10^x := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ x)
      have : 0 < 10^(K - x) := by positivity
      omega
    have hpre := prefix_low_bound n m 1 (by omega) (by
      have : 10 ≤ 10^m := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ m)
      have : 10^m ≤ n := by
        have h1 : 10^m ≤ 10^(K - x) := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega)
        have h2 : 1 ≤ 10^x - 1 := by
          have : 10 ≤ 10^x := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ x)
          omega
        exact h1.trans ((Nat.le_mul_of_pos_left _ h2).trans hlo)
      omega)
    rw [hdiv, digitProd_append hHpos (by omega), digitProd_all_nines] at hpre
    simp only [lowProduct, mul_one, hn10] at hpre
    have hexp : L + (m - 1) = (K - 3) + 1 := by omega
    calc digitProd n ≤ d * 9^L * 9^(m - 1) * 8 := hpre
      _ = 8 * d * (9^L * 9^(m - 1)) := by ring
      _ = 8 * d * 9^((K - 3) + 1) := by rw [← pow_add, hexp]
      _ = 72 * d * 9^(K - 3) := by rw [pow_succ]; ring
  set c := (r / 2) / 10^(m - 1)
  have hc5 : c < 5 := by
    have hr2 : r / 2 < 5 * 10^(m - 1) := by
      have : 10^m = 10 * 10^(m - 1) := by conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      omega
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^(m - 1))).mpr hr2
  have hdiv2 : (n / 2) / 10^(m - 1) = (5 * 10^(L - 1) - 1) * 100 + (50 + 5 * d + c) := by
    have hpowm : 10^m = 10 * 10^(m - 1) := by conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hpowL : 10^L = 10 * 10^(L - 1) := by conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
    have h1le : 1 ≤ 10^(L - 1) := Nat.one_le_pow _ _ (by decide)
    have hn_even : n / 2 = 10^(m - 1) * ((5 * 10^(L - 1) - 1) * 100 + (50 + 5 * d)) + r / 2 := by
      have hLHS : n = 2 * (10^(m - 1) * ((5 * 10^(L - 1) - 1) * 100 + (50 + 5 * d))) + r := by
        rw [hn_eq, pow_succ 10 m, hpowm, hpowL]
        zify [show 1 ≤ 10 * 10^(L - 1) by omega, show 1 ≤ 5 * 10^(L - 1) by omega]
        ring
      rw [hLHS, Nat.mul_add_div (by decide : 0 < 2)]
    rw [hn_even, Nat.mul_add_div (by positivity : 0 < 10^(m - 1))]
    dsimp [c]; omega
  have hq2 : digitProd (n / 2) ≤ 4 * digitProd (50 + 5 * d + c) * 9^(K - 3) := by
    have h5pos : 0 < 5 * 10^(L - 1) - 1 := by
      have : 10 ≤ 10^(L - 1) := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ L - 1)
      omega
    have hblk := digitProd_append_block (a := 5 * 10^(L - 1) - 1) (b := 50 + 5 * d + c) (k := 2)
      h5pos (by linarith [hc5, hd8]) (by norm_num; linarith) (by decide)
    rw [digitProd_four_nines] at hblk; norm_num at hblk
    have hexp : L - 1 + (m - 1) = K - 3 := by omega
    calc digitProd (n / 2) ≤ digitProd ((n / 2) / 10^(m - 1)) * 9^(m - 1) :=
          digitProd_suffix_bound (n / 2) (m - 1)
      _ = 4 * 9^(L - 1) * digitProd (50 + 5 * d + c) * 9^(m - 1) := by rw [hdiv2, hblk]
      _ = 4 * digitProd (50 + 5 * d + c) * (9^(L - 1) * 9^(m - 1)) := by ring
      _ = 4 * digitProd (50 + 5 * d + c) * 9^(K - 3) := by rw [← pow_add, hexp]
  have hcomb := spoiled2_fin ⟨d, by omega⟩ ⟨c, hc5⟩
  rw [dpFast_eq (by omega)] at hcomb
  have hsum : digitProd n + digitProd (n / 2) ≤ 792 * 9^(K - 3) := by
    calc digitProd n + digitProd (n / 2)
        ≤ 72 * d * 9^(K - 3) + 4 * digitProd (50 + 5 * d + c) * 9^(K - 3) := Nat.add_le_add hq1 hq2
      _ = (72 * d + 4 * digitProd (50 + 5 * d + c)) * 9^(K - 3) := by ring
      _ ≤ 792 * 9^(K - 3) := Nat.mul_le_mul_right _ hcomb
  rw [Nat.div_one]
  calc (digitProd n + digitProd (n / 2)) * 9^D
      ≤ (792 * 9^(K - 3)) * 9^D := Nat.mul_le_mul_right _ hsum
    _ = (88 * 9^(D - 2)) * 9^K := by
        conv_lhs => rw [show D = (D - 2) + 2 by omega, pow_add]
        conv_rhs => rw [show K = (K - 3) + 3 by omega, pow_add]
        ring
theorem spoiled3_fin :
    ∀ d : Fin 9, ∀ c4 : Fin 25,
      6 * d.val * 729 + 4 * dpFast (50 + 5 * d.val + c4.val / 5) * 72 +
        8 * dpFast (750 + 25 * d.val + c4.val) ≤ 684 * 81 := by
  decide +kernel
theorem spoiled_middle_3 {K n x w D : ℕ} (hx : 2 ≤ x) (hw : 3 ≤ w) (hK : x + w + 3 ≤ K)
    (hD : 3 ≤ D) (hn : n < 10^K - 4) (hlo : (10^x - 1) * 10^(K - x) ≤ n) (ht : n % 10^w = 10^w - 4) :
    (digitProd (n / 1) + digitProd (n / 2) + digitProd (n / 4)) * 9^D ≤ (684 * 9^(D - 3)) * 9^K := by
  have hlt : n < 10^K - 10^w + n % 10^w := by
    rw [ht]
    have : 1000 ≤ 10^w := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hw
    have : 10^w ≤ 10^K := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega)
    omega
  obtain ⟨m, d, r, hm_w, hm_K, hd8, hrlt, hn_eq⟩ := exists_highest_non_nine hx (by omega) hK hlo hlt
  set L := K - 1 - m
  have hL2 : 2 ≤ L := by omega
  have hm3 : 3 ≤ m := by omega
  have h1000w : 1000 ∣ 10^w := ⟨10^(w - 3), by (conv_lhs => rw [show w = (w - 3) + 3 by omega, pow_add]); ring⟩
  have hn1000 : n % 1000 = 996 := by
    have := Nat.mod_mod_of_dvd n h1000w
    rw [ht] at this
    obtain ⟨k, hk⟩ := h1000w
    have hkpos : 1 ≤ k := by
      have : 0 < 10^w := by positivity
      omega
    rw [hk] at this; omega
  have hn10 : n % 10 = 6 := by omega
  have hn2_10 : (n / 2) % 10 = 8 := by omega
  have hnm : 10^m ≤ n := by
    have h1 : 10^m ≤ 10^(K - x) := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega)
    have h2 : 1 ≤ 10^x - 1 := by
      have : 10 ≤ 10^x := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ x)
      omega
    exact h1.trans ((Nat.le_mul_of_pos_left _ h2).trans hlo)
  have hq1 : digitProd n ≤ 6 * d * 729 * 9^(K - 5) := by
    have hdiv : n / 10^m = (10^L - 1) * 10 + d := by
      rw [hn_eq, show (10^L - 1) * 10^(m + 1) + d * 10^m + r =
        10^m * ((10^L - 1) * 10 + d) + r by rw [pow_succ]; ring,
        Nat.mul_add_div (by positivity : 0 < 10^m), Nat.div_eq_of_lt hrlt, add_zero]
    have hHpos : 0 < 10^L - 1 := by
      have : 100 ≤ 10^L := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hL2
      omega
    have hpre := prefix_low_bound n m 1 (by omega) (by
      have : 10 ≤ 10^m := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ m)
      omega)
    rw [hdiv, digitProd_append hHpos (by omega), digitProd_all_nines] at hpre
    simp only [lowProduct, mul_one, hn10] at hpre
    have hexp : L + (m - 1) = (K - 5) + 3 := by omega
    calc digitProd n ≤ d * 9^L * 9^(m - 1) * 6 := hpre
      _ = 6 * d * (9^L * 9^(m - 1)) := by ring
      _ = 6 * d * 9^((K - 5) + 3) := by rw [← pow_add, hexp]
      _ = 6 * d * 729 * 9^(K - 5) := by rw [pow_add]; ring
  set c4 := (r / 4) / 10^(m - 2)
  have hc4 : c4 < 25 := by
    have hr4 : r / 4 < 25 * 10^(m - 2) := by
      have : 10^m = 100 * 10^(m - 2) := by (conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]); ring
      omega
    exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^(m - 2))).mpr hr4
  have hc2_eq : (r / 2) / 10^(m - 1) = c4 / 5 := by
    dsimp [c4]
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
    have h1 : 10^(m - 1) = 10 * 10^(m - 2) := by
      conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
    rw [h1]
    have : 2 * (10 * 10^(m - 2)) = 4 * (10^(m - 2) * 5) := by ring
    rw [this]
  have hdiv2 : (n / 2) / 10^(m - 1) = (5 * 10^(L - 1) - 1) * 100 + (50 + 5 * d + c4 / 5) := by
    have hpowm : 10^m = 10 * 10^(m - 1) := by conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hpowL : 10^L = 10 * 10^(L - 1) := by conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
    have h1leL : 1 ≤ 10^(L - 1) := Nat.one_le_pow _ _ (by decide)
    have hn_even : n / 2 = 10^(m - 1) * ((5 * 10^(L - 1) - 1) * 100 + (50 + 5 * d)) + r / 2 := by
      have hLHS : n = 2 * (10^(m - 1) * ((5 * 10^(L - 1) - 1) * 100 + (50 + 5 * d))) + r := by
        rw [hn_eq, pow_succ 10 m, hpowm, hpowL]
        zify [show 1 ≤ 10 * 10^(L - 1) by omega, show 1 ≤ 5 * 10^(L - 1) by omega]
        ring
      rw [hLHS, Nat.mul_add_div (by decide : 0 < 2)]
    rw [hn_even, Nat.mul_add_div (by positivity : 0 < 10^(m - 1)), hc2_eq]
    omega
  have hq2 : digitProd (n / 2) ≤ 4 * digitProd (50 + 5 * d + c4 / 5) * 72 * 9^(K - 5) := by
    have h5pos : 0 < 5 * 10^(L - 1) - 1 := by
      have : 10 ≤ 10^(L - 1) := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ L - 1)
      omega
    have hc4_5 : c4 / 5 < 5 := Nat.div_lt_of_lt_mul (by omega : c4 < 5 * 5)
    have hblk := digitProd_append_block (a := 5 * 10^(L - 1) - 1) (b := 50 + 5 * d + c4 / 5) (k := 2)
      h5pos (by change 50 + 5 * d + c4 / 5 < 100; linarith [hd8, hc4_5])
      (by change 10 ≤ 50 + 5 * d + c4 / 5; exact Nat.le_add_right_of_le (Nat.le_add_right_of_le (by decide))) (by decide)
    rw [digitProd_four_nines] at hblk; norm_num at hblk
    have hpre := prefix_low_bound (n / 2) (m - 1) 1 (by omega) (by
      have : 1000 ≤ 10^m := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hm3
      omega)
    rw [hdiv2, hblk] at hpre
    simp only [lowProduct, mul_one, hn2_10] at hpre
    have hexp : L - 1 + (m - 1 - 1) = (K - 5) + 1 := by omega
    calc digitProd (n / 2) ≤ 4 * 9^(L - 1) * digitProd (50 + 5 * d + c4 / 5) * 9^(m - 1 - 1) * 8 := hpre
      _ = 4 * digitProd (50 + 5 * d + c4 / 5) * 8 * (9^(L - 1) * 9^(m - 1 - 1)) := by ring
      _ = 4 * digitProd (50 + 5 * d + c4 / 5) * 8 * 9^((K - 5) + 1) := by rw [← pow_add, hexp]
      _ = 4 * digitProd (50 + 5 * d + c4 / 5) * 72 * 9^(K - 5) := by rw [pow_succ]; ring
  have hdiv4 : (n / 4) / 10^(m - 2) = (25 * 10^(L - 2) - 1) * 1000 + (750 + 25 * d + c4) := by
    have hpowm : 10^m = 100 * 10^(m - 2) := by (conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]); ring
    have hpowL : 10^L = 100 * 10^(L - 2) := by (conv_lhs => rw [show L = (L - 2) + 2 by omega, pow_add]); ring
    have h1le : 1 ≤ 10^(L - 2) := Nat.one_le_pow _ _ (by decide)
    have hn_div4 : n / 4 = 10^(m - 2) * ((25 * 10^(L - 2) - 1) * 1000 + (750 + 25 * d)) + r / 4 := by
      have hLHS : n = 4 * (10^(m - 2) * ((25 * 10^(L - 2) - 1) * 1000 + (750 + 25 * d))) + r := by
        rw [hn_eq, pow_succ 10 m, hpowm, hpowL]
        zify [show 1 ≤ 100 * 10^(L - 2) by omega, show 1 ≤ 25 * 10^(L - 2) by omega]
        ring
      rw [hLHS, Nat.mul_add_div (by decide : 0 < 4)]
    rw [hn_div4, Nat.mul_add_div (by positivity : 0 < 10^(m - 2))]
    dsimp [c4]; omega
  have hq4 : digitProd (n / 4) ≤ 8 * digitProd (750 + 25 * d + c4) * 9^(K - 5) := by
    have h25pos : 0 < 25 * 10^(L - 2) - 1 := by
      have : 1 ≤ 10^(L - 2) := Nat.one_le_pow _ _ (by decide)
      omega
    have hblk := digitProd_append_block (a := 25 * 10^(L - 2) - 1) (b := 750 + 25 * d + c4) (k := 3)
      h25pos (by linarith [hc4, hd8]) (by norm_num; linarith) (by decide)
    rw [digitProd_24_nines] at hblk; norm_num at hblk
    have hexp : L - 2 + (m - 2) = K - 5 := by omega
    calc digitProd (n / 4) ≤ digitProd ((n / 4) / 10^(m - 2)) * 9^(m - 2) :=
          digitProd_suffix_bound (n / 4) (m - 2)
      _ = 8 * 9^(L - 2) * digitProd (750 + 25 * d + c4) * 9^(m - 2) := by rw [hdiv4, hblk]
      _ = 8 * digitProd (750 + 25 * d + c4) * (9^(L - 2) * 9^(m - 2)) := by ring
      _ = 8 * digitProd (750 + 25 * d + c4) * 9^(K - 5) := by rw [← pow_add, hexp]
  have hcomb := spoiled3_fin ⟨d, by omega⟩ ⟨c4, hc4⟩
  rw [dpFast_eq (by omega), dpFast_eq (by omega)] at hcomb
  have hsum : digitProd n + digitProd (n / 2) + digitProd (n / 4) ≤ 684 * 81 * 9^(K - 5) := by
    calc digitProd n + digitProd (n / 2) + digitProd (n / 4)
        ≤ 6 * d * 729 * 9^(K - 5) + 4 * digitProd (50 + 5 * d + c4 / 5) * 72 * 9^(K - 5) +
            8 * digitProd (750 + 25 * d + c4) * 9^(K - 5) :=
          Nat.add_le_add (Nat.add_le_add hq1 hq2) hq4
      _ = (6 * d * 729 + 4 * digitProd (50 + 5 * d + c4 / 5) * 72 +
            8 * digitProd (750 + 25 * d + c4)) * 9^(K - 5) := by ring
      _ ≤ (684 * 81) * 9^(K - 5) := Nat.mul_le_mul_right _ hcomb
  rw [Nat.div_one]
  calc (digitProd n + digitProd (n / 2) + digitProd (n / 4)) * 9^D
      ≤ (684 * 81 * 9^(K - 5)) * 9^D := Nat.mul_le_mul_right _ hsum
    _ = (684 * 9^(D - 3)) * 9^K := by
        conv_lhs => rw [show D = (D - 3) + 3 by omega, pow_add]
        conv_rhs => rw [show K = (K - 5) + 5 by omega, pow_add]
        ring
theorem sum_le_sum_of_inj_map {S T : Finset ℕ} {f g : ℕ → ℕ} {φ : ℕ → ℕ}
    (hinj : Set.InjOn φ ↑S) (hmap : ∀ x ∈ S, φ x ∈ T) (hval : ∀ x ∈ S, f x = g (φ x)) :
    ∑ x ∈ S, f x ≤ ∑ y ∈ T, g y := by
  calc ∑ x ∈ S, f x = ∑ x ∈ S, g (φ x) := sum_congr rfl hval
    _ = ∑ y ∈ S.image φ, g y := (sum_image hinj).symm
    _ ≤ ∑ y ∈ T, g y := sum_le_sum_of_subset (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact hmap x hx)
theorem digitProd_eq_zero_of_ten_dvd {m : ℕ} (hm : 0 < m) (h10 : 10 ∣ m) : digitProd m = 0 := by
  rw [digitProd_step hm, Nat.mod_eq_zero_of_dvd h10, zero_mul]
theorem ten_dvd_headSum {n Q : ℕ} (hn : 0 < n) (h10 : 10 ∣ n) :
    ∃ m1 m2 : ℕ, 0 < m1 ∧ 0 < m2 ∧ ¬ 2 ∣ m1 ∧ 5 ∣ m1 ∧ 2 * m1 ≤ n ∧
      2 ∣ m2 ∧ ¬ 5 ∣ m2 ∧ 5 * m2 ≤ n ∧ headSum n Q ≤ headSum m1 Q + headSum m2 Q := by
  set a := n.factorization 2
  set b := n.factorization 5
  have h2n : 2 ∣ n := dvd_trans (by decide) h10
  have h5n : 5 ∣ n := dvd_trans (by decide) h10
  have ha1 : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn.ne' h2n
  have hb1 : 1 ≤ b := Nat.Prime.factorization_pos_of_dvd (by decide : Nat.Prime 5) hn.ne' h5n
  have h2a : 2^a ∣ n := Nat.ordProj_dvd n 2
  have h5b : 5^b ∣ n := Nat.ordProj_dvd n 5
  set m1 := n / 2^a
  set m2 := n / 5^b
  have hm1_pos : 0 < m1 := Nat.div_pos (Nat.le_of_dvd hn h2a) (by positivity)
  have hm2_pos : 0 < m2 := Nat.div_pos (Nat.le_of_dvd hn h5b) (by positivity)
  have hm1_odd : ¬ 2 ∣ m1 := by
    intro h2m
    have hpow : 2^(a + 1) ∣ n := by
      rw [pow_succ, ← Nat.mul_div_cancel' h2a]
      exact Nat.mul_dvd_mul_left _ h2m
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn.ne').mp hpow
    omega
  have hm2_no5 : ¬ 5 ∣ m2 := by
    intro h5m
    have hpow : 5^(b + 1) ∣ n := by
      rw [pow_succ, ← Nat.mul_div_cancel' h5b]
      exact Nat.mul_dvd_mul_left _ h5m
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5) hn.ne').mp hpow
    omega
  have hm1_5 : 5 ∣ m1 := by
    have hcop : Nat.Coprime (2^a) 5 := (by decide : Nat.Coprime 2 5).pow_left a
    have hmul : 5 ∣ 2^a * m1 := by rw [Nat.mul_div_cancel' h2a]; exact h5n
    exact hcop.symm.dvd_of_dvd_mul_left hmul
  have hm2_2 : 2 ∣ m2 := by
    have hcop : Nat.Coprime (5^b) 2 := (by decide : Nat.Coprime 5 2).pow_left b
    have hmul : 2 ∣ 5^b * m2 := by rw [Nat.mul_div_cancel' h5b]; exact h2n
    exact hcop.symm.dvd_of_dvd_mul_left hmul
  have hm1_le : 2 * m1 ≤ n := by
    calc 2 * m1 ≤ 2^a * m1 := Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha1)
      _ = n := Nat.mul_div_cancel' h2a
  have hm2_le : 5 * m2 ≤ n := by
    calc 5 * m2 ≤ 5^b * m2 := Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (by decide : 0 < 5) hb1)
      _ = n := Nat.mul_div_cancel' h5b
  refine ⟨m1, m2, hm1_pos, hm2_pos, hm1_odd, hm1_5, hm1_le, hm2_2, hm2_no5, hm2_le, ?_⟩
  set B := n.divisors.filter (fun q => q < Q)
  set B1 := B.filter (fun q => 2^a ∣ q)
  set B2 := B.filter (fun q => ¬ 2^a ∣ q ∧ 5^b ∣ q)
  have hsplit : ∑ q ∈ B, digitProd (n / q) ≤ (∑ q ∈ B1, digitProd (n / q)) + ∑ q ∈ B2, digitProd (n / q) := by
    have hdis : Disjoint B1 B2 := by
      rw [Finset.disjoint_left]; intro q h1 h2
      exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2
    rw [← sum_union hdis]
    have hsub : B1 ∪ B2 ⊆ B := union_subset (filter_subset _ _) (filter_subset _ _)
    rw [← sum_sdiff hsub]
    have hzero : ∑ q ∈ B \ (B1 ∪ B2), digitProd (n / q) = 0 := by
      apply sum_eq_zero
      intro q hq
      have hqB : q ∈ B := (mem_sdiff.mp hq).1
      have hnot : q ∉ B1 ∪ B2 := (mem_sdiff.mp hq).2
      have hqn : q ∣ n := Nat.dvd_of_mem_divisors (mem_filter.mp hqB).1
      have hqpos : 0 < q := Nat.pos_of_dvd_of_pos hqn hn
      have hypos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn hqn) hqpos
      have hn2a : ¬ 2^a ∣ q := fun h => hnot (mem_union_left _ (mem_filter.mpr ⟨hqB, h⟩))
      have hn5b : ¬ 5^b ∣ q := fun h => hnot (mem_union_right _ (mem_filter.mpr ⟨hqB, hn2a, h⟩))
      have h2y : 2 ∣ n / q := by
        have hqlt : q.factorization 2 < a := by
          by_contra! hge
          exact hn2a ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hqpos.ne').mpr hge)
        have hfac : (n / q).factorization 2 = a - q.factorization 2 := by
          rw [Nat.factorization_div hqn]; rfl
        have : 1 ≤ (n / q).factorization 2 := by omega
        exact Nat.dvd_of_factorization_pos (by omega)
      have h5y : 5 ∣ n / q := by
        have hqlt : q.factorization 5 < b := by
          by_contra! hge
          exact hn5b ((Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5) hqpos.ne').mpr hge)
        have hfac : (n / q).factorization 5 = b - q.factorization 5 := by
          rw [Nat.factorization_div hqn]; rfl
        have : 1 ≤ (n / q).factorization 5 := by omega
        exact Nat.dvd_of_factorization_pos (by omega)
      have h10y : 10 ∣ n / q := (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2y h5y
      exact digitProd_eq_zero_of_ten_dvd hypos h10y
    omega
  have hB1 : ∑ q ∈ B1, digitProd (n / q) ≤ headSum m1 Q := by
    unfold headSum
    apply sum_le_sum_of_inj_map (φ := fun q => q / 2^a)
    · intro q1 h1 q2 h2 heq
      dsimp only at heq
      have d1 : 2^a ∣ q1 := (mem_filter.mp h1).2
      have d2 : 2^a ∣ q2 := (mem_filter.mp h2).2
      rw [← Nat.div_mul_cancel d1, ← Nat.div_mul_cancel d2, heq]
    · intro q hq
      have hqB : q ∈ B := (mem_filter.mp hq).1
      have h2q : 2^a ∣ q := (mem_filter.mp hq).2
      have hqn : q ∣ n := Nat.dvd_of_mem_divisors (mem_filter.mp hqB).1
      have hqQ : q < Q := (mem_filter.mp hqB).2
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hm1_pos.ne'⟩, ?_⟩
      · obtain ⟨k, hk⟩ := hqn
        refine ⟨k, ?_⟩
        have hp : 0 < 2^a := by positivity
        apply Nat.eq_of_mul_eq_mul_left hp
        rw [Nat.mul_div_cancel' h2a, ← Nat.mul_assoc, Nat.mul_div_cancel' h2q, hk]
      · exact (Nat.div_le_self q (2^a)).trans_lt hqQ
    · intro q hq
      have h2q : 2^a ∣ q := (mem_filter.mp hq).2
      dsimp [m1]; rw [Nat.div_div_eq_div_mul, Nat.mul_div_cancel' h2q]
  have hB2 : ∑ q ∈ B2, digitProd (n / q) ≤ headSum m2 Q := by
    unfold headSum
    apply sum_le_sum_of_inj_map (φ := fun q => q / 5^b)
    · intro q1 h1 q2 h2 heq
      dsimp only at heq
      have d1 : 5^b ∣ q1 := (mem_filter.mp h1).2.2
      have d2 : 5^b ∣ q2 := (mem_filter.mp h2).2.2
      rw [← Nat.div_mul_cancel d1, ← Nat.div_mul_cancel d2, heq]
    · intro q hq
      have hqB : q ∈ B := (mem_filter.mp hq).1
      have h5q : 5^b ∣ q := (mem_filter.mp hq).2.2
      have hqn : q ∣ n := Nat.dvd_of_mem_divisors (mem_filter.mp hqB).1
      have hqQ : q < Q := (mem_filter.mp hqB).2
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hm2_pos.ne'⟩, ?_⟩
      · obtain ⟨k, hk⟩ := hqn
        refine ⟨k, ?_⟩
        have hp : 0 < 5^b := by positivity
        apply Nat.eq_of_mul_eq_mul_left hp
        rw [Nat.mul_div_cancel' h5b, ← Nat.mul_assoc, Nat.mul_div_cancel' h5q, hk]
      · exact (Nat.div_le_self q (5^b)).trans_lt hqQ
    · intro q hq
      have h5q : 5^b ∣ q := (mem_filter.mp hq).2.2
      dsimp [m2]; rw [Nat.div_div_eq_div_mul, Nat.mul_div_cancel' h5q]
  exact hsplit.trans (Nat.add_le_add hB1 hB2)
theorem sixteen_dvd_peel {n Q : ℕ} (hn : 0 < n) (h16 : 16 ∣ n) :
    ∑ q ∈ n.divisors with q < Q ∧ 16 ∣ q, digitProd (n / q) ≤ headSum (n / 16) Q := by
  unfold headSum
  have hm_pos : 0 < n / 16 := Nat.div_pos (Nat.le_of_dvd hn h16) (by decide)
  apply sum_le_sum_of_inj_map (φ := fun q => q / 16)
  · intro q1 h1 q2 h2 heq
    dsimp only at heq
    have d1 : 16 ∣ q1 := (mem_filter.mp h1).2.2
    have d2 : 16 ∣ q2 := (mem_filter.mp h2).2.2
    rw [← Nat.div_mul_cancel d1, ← Nat.div_mul_cancel d2, heq]
  · intro q hq
    have hqn : q ∣ n := Nat.dvd_of_mem_divisors (mem_filter.mp hq).1
    have hqQ : q < Q := (mem_filter.mp hq).2.1
    have h16q : 16 ∣ q := (mem_filter.mp hq).2.2
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hm_pos.ne'⟩, ?_⟩
    · obtain ⟨k, hk⟩ := hqn
      refine ⟨k, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16)
      rw [Nat.mul_div_cancel' h16, ← Nat.mul_assoc, Nat.mul_div_cancel' h16q, hk]
    · exact (Nat.div_le_self q 16).trans_lt hqQ
  · intro q hq
    have h16q : 16 ∣ q := (mem_filter.mp hq).2.2
    rw [Nat.div_div_eq_div_mul, Nat.mul_div_cancel' h16q]
inductive QList where
  | nil : QList
  | cons : ℕ → ℕ → QList → QList
def coversChunk (pred : ℕ → Bool) (g : ℕ) : ℕ → ℕ → QList → Bool
  | _, 0, .nil => true
  | _, 0, .cons _ _ _ => false
  | q, steps + 1, L =>
    match pred q with
    | true =>
      match L with
      | .cons q' inv rest =>
        Nat.beq q q' && Nat.beq (((q / g) * inv) % 1000000) 1 && coversChunk pred g (q + 1) steps rest
      | .nil => false
    | false => coversChunk pred g (q + 1) steps L
def evalQList (step : ℕ → ℕ → ℕ) : QList → ℕ
  | .nil => 0
  | .cons q inv rest => step q inv + evalQList step rest
theorem sum_le_evalQList {pred : ℕ → Bool} {g : ℕ} {f : ℕ → ℕ} {step : ℕ → ℕ → ℕ}
    {lo steps : ℕ} {L : QList}
    (hcov : coversChunk pred g lo steps L = true)
    (hstep : ∀ q inv, lo ≤ q → q < lo + steps → pred q = true → ((q / g) * inv) % 1000000 = 1 →
      f q ≤ step q inv)
    {B : Finset ℕ} (hB : ∀ q ∈ B, lo ≤ q ∧ q < lo + steps ∧ pred q = true) :
    ∑ q ∈ B, f q ≤ evalQList step L := by
  induction steps generalizing lo L B with
  | zero =>
    have hBe : B = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq; have := hB q hq; omega
    subst hBe; simp
  | succ s ih =>
    unfold coversChunk at hcov
    cases hp : pred lo
    · rw [hp] at hcov
      have hB' : ∀ q ∈ B, lo + 1 ≤ q ∧ q < lo + 1 + s ∧ pred q = true := by
        intro q hq
        have ⟨h1, h2, h3⟩ := hB q hq
        have hne : q ≠ lo := fun heq => by rw [heq, hp] at h3; cases h3
        exact ⟨by omega, by omega, h3⟩
      exact ih hcov (fun q inv h1 h2 h3 h4 => hstep q inv (by omega) (by omega) h3 h4) hB'
    · rw [hp] at hcov
      cases L with
      | nil => simp at hcov
      | cons q' inv rest =>
        simp only [Bool.and_eq_true] at hcov
        have hqq' : lo = q' := Nat.eq_of_beq_eq_true hcov.1.1
        have hinv : ((lo / g) * inv) % 1000000 = 1 := Nat.eq_of_beq_eq_true hcov.1.2
        have hrest := hcov.2
        subst hqq'
        have hB' : ∀ q ∈ B.erase lo, lo + 1 ≤ q ∧ q < lo + 1 + s ∧ pred q = true := by
          intro q hq
          have ⟨hne, hqB⟩ := mem_erase.mp hq
          have ⟨h1, h2, h3⟩ := hB q hqB
          exact ⟨by omega, by omega, h3⟩
        have hih := ih hrest (fun q inv' h1 h2 h3 h4 => hstep q inv' (by omega) (by omega) h3 h4) hB'
        change ∑ q ∈ B, f q ≤ step lo inv + evalQList step rest
        by_cases hmem : lo ∈ B
        · rw [← Finset.add_sum_erase B f hmem]
          exact Nat.add_le_add (hstep lo inv le_rfl (by omega) hp hinv) hih
        · rw [Finset.erase_eq_of_notMem hmem] at hih
          exact hih.trans (Nat.le_add_left _ _)
inductive Q5List where
  | nil : Q5List
  | cons : ℕ → ℕ → ℕ → Q5List → Q5List
def coversChunk5 (pred : ℕ → Bool) : ℕ → ℕ → Q5List → Bool
  | _, 0, .nil => true
  | _, 0, .cons _ _ _ _ => false
  | q, steps + 1, L =>
    match pred q with
    | true =>
      match L with
      | .cons q' v5 inv rest =>
        Nat.beq q q' && Nat.beq (q % 5^v5) 0 && Nat.beq (((q / 5^v5) * inv) % 1000000) 1 &&
          coversChunk5 pred (q + 1) steps rest
      | .nil => false
    | false => coversChunk5 pred (q + 1) steps L
def evalQ5List (step : ℕ → ℕ → ℕ → ℕ) : Q5List → ℕ
  | .nil => 0
  | .cons q v5 inv rest => step q v5 inv + evalQ5List step rest
theorem sum_le_evalQ5List {pred : ℕ → Bool} {f : ℕ → ℕ} {step : ℕ → ℕ → ℕ → ℕ}
    {lo steps : ℕ} {L : Q5List}
    (hcov : coversChunk5 pred lo steps L = true)
    (hstep : ∀ q v5 inv, lo ≤ q → q < lo + steps → pred q = true →
      5^v5 ∣ q → ((q / 5^v5) * inv) % 1000000 = 1 → f q ≤ step q v5 inv)
    {B : Finset ℕ} (hB : ∀ q ∈ B, lo ≤ q ∧ q < lo + steps ∧ pred q = true) :
    ∑ q ∈ B, f q ≤ evalQ5List step L := by
  induction steps generalizing lo L B with
  | zero =>
    have hBe : B = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq; have := hB q hq; omega
    subst hBe; simp
  | succ s ih =>
    unfold coversChunk5 at hcov
    cases hp : pred lo
    · rw [hp] at hcov
      have hB' : ∀ q ∈ B, lo + 1 ≤ q ∧ q < lo + 1 + s ∧ pred q = true := by
        intro q hq
        have ⟨h1, h2, h3⟩ := hB q hq
        have hne : q ≠ lo := fun heq => by rw [heq, hp] at h3; cases h3
        exact ⟨by omega, by omega, h3⟩
      exact ih hcov (fun q v5 inv h1 h2 h3 h4 h5 => hstep q v5 inv (by omega) (by omega) h3 h4 h5) hB'
    · rw [hp] at hcov
      cases L with
      | nil => simp at hcov
      | cons q' v5 inv rest =>
        simp only [Bool.and_eq_true] at hcov
        have hqq' : lo = q' := Nat.eq_of_beq_eq_true hcov.1.1.1
        have h5d : 5^v5 ∣ lo := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hcov.1.1.2)
        have hinv : ((lo / 5^v5) * inv) % 1000000 = 1 := Nat.eq_of_beq_eq_true hcov.1.2
        have hrest := hcov.2
        subst hqq'
        have hB' : ∀ q ∈ B.erase lo, lo + 1 ≤ q ∧ q < lo + 1 + s ∧ pred q = true := by
          intro q hq
          have ⟨hne, hqB⟩ := mem_erase.mp hq
          have ⟨h1, h2, h3⟩ := hB q hqB
          exact ⟨by omega, by omega, h3⟩
        have hih := ih hrest (fun q v5' inv' h1 h2 h3 h4 h5 => hstep q v5' inv' (by omega) (by omega) h3 h4 h5) hB'
        change ∑ q ∈ B, f q ≤ step lo v5 inv + evalQ5List step rest
        by_cases hmem : lo ∈ B
        · rw [← Finset.add_sum_erase B f hmem]
          exact Nat.add_le_add (hstep lo v5 inv le_rfl (by omega) hp h5d hinv) hih
        · rw [Finset.erase_eq_of_notMem hmem] at hih
          exact hih.trans (Nat.le_add_left _ _)

def minNat (a b : ℕ) : ℕ :=
  match Nat.ble a b with
  | true => a
  | false => b
def pow10 : ℕ → ℕ
  | 0 => 1 | 1 => 10 | 2 => 100 | 3 => 1000 | 4 => 10000
  | 5 => 100000 | 6 => 1000000 | n => 10^n
theorem pow10_eq (n : ℕ) : pow10 n = 10^n := by
  match n with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl
  | _ + 7 => rfl
def pow9 : ℕ → ℕ
  | 0 => 1 | 1 => 9 | 2 => 81 | 3 => 729 | 4 => 6561 | 5 => 59049
  | 6 => 531441 | 7 => 4782969 | 8 => 43046721 | 9 => 387420489
  | 10 => 3486784401 | 11 => 31381059609 | 12 => 282429536481
  | 13 => 2541865828329 | 14 => 22876792454961 | 15 => 205891132094649
  | n => 9^n
theorem pow9_eq (n : ℕ) : pow9 n = 9^n := by
  match n with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl
  | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl
  | 13 => rfl | 14 => rfl | 15 => rfl | _ + 16 => rfl
def headNo16 (n Q : ℕ) : ℕ :=
  ∑ q ∈ n.divisors with q < Q ∧ ¬ 16 ∣ q, digitProd (n / q)
theorem headSum_le_headNo16_add_tailSum {n Q cls : ℕ} (hn : 0 < n) (hQ : Q ≤ 10^15)
    (hcls : cls ≤ 5) (hm : MatchesCls n cls) :
    headSum n (10^15) ≤ headNo16 n Q + tailSum n Q cls +
      if cls = 4 then headSum (n / 16) (10^15) else 0 := by
  unfold headSum headNo16 tailSum
  by_cases h4 : cls = 4
  · subst h4
    have h16 : 16 ∣ n := hm.1
    have hsplit1 : (∑ q ∈ n.divisors with q < 10^15, digitProd (n / q)) =
        (∑ q ∈ n.divisors with q < 10^15 ∧ ¬ 16 ∣ q, digitProd (n / q)) +
        (∑ q ∈ n.divisors with q < 10^15 ∧ 16 ∣ q, digitProd (n / q)) := by
      simp only [sum_filter, ← sum_add_distrib]
      apply sum_congr rfl; intro q _
      by_cases hq : q < 10^15 <;> by_cases h16q : 16 ∣ q <;> simp [h16q]
    have hsplit2 : (∑ q ∈ n.divisors with q < 10^15 ∧ ¬ 16 ∣ q, digitProd (n / q)) =
        (∑ q ∈ n.divisors with q < Q ∧ ¬ 16 ∣ q, digitProd (n / q)) +
        (∑ q ∈ n.divisors with Q ≤ q ∧ q < 10^15 ∧ ¬ 16 ∣ q, digitProd (n / q)) := by
      simp only [sum_filter, ← sum_add_distrib]
      apply sum_congr rfl; intro q _
      by_cases h16q : 16 ∣ q <;> by_cases hq1 : q < Q <;> by_cases hq2 : q < 10^15
      · simp only [h16q, not_true_eq_false, and_false, ↓reduceIte, add_zero]
      · simp only [h16q, not_true_eq_false, and_false, ↓reduceIte, add_zero]
      · simp only [h16q, not_true_eq_false, and_false, ↓reduceIte, add_zero]
      · simp only [h16q, not_true_eq_false, and_false, ↓reduceIte, add_zero]
      · have hnq : ¬ Q ≤ q := by omega
        simp only [h16q, hq1, hq2, hnq, not_false_eq_true, and_true, ↓reduceIte, add_zero]
      · exact absurd (hq1.trans_le hQ) hq2
      · have hge : Q ≤ q := by omega
        simp only [h16q, hq1, hq2, hge, not_false_eq_true, and_true, ↓reduceIte, zero_add]
      · simp only [h16q, hq1, hq2, not_false_eq_true, and_true, and_false, ↓reduceIte, add_zero]
    have hpeel := sixteen_dvd_peel (Q := 10^15) hn h16
    unfold headSum at hpeel
    simp only [if_true]
    omega
  · have hn16 : ¬ 16 ∣ n := by
      interval_cases cls
      · intro h; exact hm.1 (dvd_trans (by decide : 2 ∣ 16) h)
      · intro h; exact hm.2.1 (dvd_trans (by decide : 4 ∣ 16) h)
      · intro h; exact hm.2.1 (dvd_trans (by decide : 8 ∣ 16) h)
      · exact hm.2.1
      · exact absurd rfl h4
      · intro h; exact hm.2 (dvd_trans (by decide : 2 ∣ 16) h)
    have hno16 : ∀ q ∈ n.divisors, ¬ 16 ∣ q := fun q hq h16q =>
      hn16 (h16q.trans (Nat.dvd_of_mem_divisors hq))
    simp only [if_neg h4, add_zero]
    have hsplit : (∑ q ∈ n.divisors with q < 10^15, digitProd (n / q)) =
        (∑ q ∈ n.divisors with q < Q ∧ ¬ 16 ∣ q, digitProd (n / q)) +
        (∑ q ∈ n.divisors with Q ≤ q ∧ q < 10^15 ∧ True, digitProd (n / q)) := by
      simp only [sum_filter, ← sum_add_distrib]
      apply sum_congr rfl; intro q hq
      have hq16 := hno16 q hq
      by_cases hq1 : q < Q <;> by_cases hq2 : q < 10^15
      · have hnq : ¬ Q ≤ q := by omega
        simp only [hq1, hq2, hq16, hnq, not_false_eq_true, and_true, ↓reduceIte, add_zero]
      · exact absurd (hq1.trans_le hQ) hq2
      · have hge : Q ≤ q := by omega
        simp only [hq1, hq2, hq16, hge, not_false_eq_true, and_true, ↓reduceIte, zero_add]
      · simp only [hq1, hq2, hq16, not_false_eq_true, and_true, and_false, ↓reduceIte, add_zero]
    exact hsplit.le
def MatchesTreeCls (n tcls : ℕ) : Prop :=
  match tcls with
  | 0 => ¬ 2 ∣ n ∧ ¬ 5 ∣ n
  | 1 => 2 ∣ n ∧ ¬ 4 ∣ n ∧ ¬ 5 ∣ n
  | 2 => 4 ∣ n ∧ ¬ 8 ∣ n ∧ ¬ 5 ∣ n
  | 3 => 8 ∣ n ∧ ¬ 16 ∣ n ∧ ¬ 5 ∣ n
  | 4 => 16 ∣ n ∧ ¬ 5 ∣ n
  | 5 => 5 ∣ n ∧ ¬ 2 ∣ n
  | _ => 2 ∣ n ∧ ¬ 5 ∣ n
def getCls (t w : ℕ) : ℕ :=
  if t % 2 = 1 then
    if t % 5 = 0 then 5 else 0
  else
    if 2 ≤ w ∧ t % 4 = 2 then 1
    else if 3 ≤ w ∧ t % 8 = 4 then 2
    else if 4 ≤ w ∧ t % 16 = 8 then 3
    else if 4 ≤ w ∧ t % 16 = 0 then 4
    else 6
theorem matchesTreeCls_of_mod {n t w : ℕ} (hw : 1 ≤ w) (ht : n % 10^w = t) (hn10 : ¬ 10 ∣ n) :
    MatchesTreeCls n (getCls t w) := by
  have h10w : 10 ∣ 10^w := ⟨10^(w - 1), by conv_lhs => rw [show w = (w - 1) + 1 by omega, pow_succ']⟩
  have hmod10 : n % 10 = t % 10 := by rw [← ht, Nat.mod_mod_of_dvd _ h10w]
  have hmod2 : n % 2 = t % 2 := by omega
  have hmod5 : n % 5 = t % 5 := by omega
  unfold getCls
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩
  · have h4w : 4 ∣ 10^w := ⟨25 * 10^(w - 2), by (conv_lhs => rw [show w = (w - 2) + 2 by omega, pow_add]); ring⟩
    have hm4 : n % 4 = t % 4 := by rw [← ht, Nat.mod_mod_of_dvd _ h4w]
    exact ⟨by omega, by omega, by omega⟩
  · have h8w : 8 ∣ 10^w := ⟨125 * 10^(w - 3), by (conv_lhs => rw [show w = (w - 3) + 3 by omega, pow_add]); ring⟩
    have hm8 : n % 8 = t % 8 := by rw [← ht, Nat.mod_mod_of_dvd _ h8w]
    exact ⟨by omega, by omega, by omega⟩
  · have h16w : 16 ∣ 10^w := ⟨625 * 10^(w - 4), by (conv_lhs => rw [show w = (w - 4) + 4 by omega, pow_add]); ring⟩
    have hm16 : n % 16 = t % 16 := by rw [← ht, Nat.mod_mod_of_dvd _ h16w]
    exact ⟨by omega, by omega, by omega⟩
  · have h16w : 16 ∣ 10^w := ⟨625 * 10^(w - 4), by (conv_lhs => rw [show w = (w - 4) + 4 by omega, pow_add]); ring⟩
    have hm16 : n % 16 = t % 16 := by rw [← ht, Nat.mod_mod_of_dvd _ h16w]
    exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩
theorem exists_matchesCls_of_treeCls {n tcls : ℕ} (h : MatchesTreeCls n tcls) :
    ∃ c ≤ 5, MatchesCls n c ∧ (tcls ≤ 5 → c = tcls) ∧ (tcls = 6 → c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) := by
  match tcls with
  | 0 => exact ⟨0, by decide, h, fun _ => rfl, by omega⟩
  | 1 => exact ⟨1, by decide, h, fun _ => rfl, by omega⟩
  | 2 => exact ⟨2, by decide, h, fun _ => rfl, by omega⟩
  | 3 => exact ⟨3, by decide, h, fun _ => rfl, by omega⟩
  | 4 => exact ⟨4, by decide, h, fun _ => rfl, by omega⟩
  | 5 => exact ⟨5, by decide, h, fun _ => rfl, by omega⟩
  | tcls' + 6 =>
    obtain ⟨h2, h5⟩ := h
    by_cases h4 : 4 ∣ n
    · by_cases h8 : 8 ∣ n
      · by_cases h16 : 16 ∣ n
        · exact ⟨4, by decide, ⟨h16, h5⟩, by omega, fun _ => Or.inr (Or.inr (Or.inr rfl))⟩
        · exact ⟨3, by decide, ⟨h8, h16, h5⟩, by omega, fun _ => Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨2, by decide, ⟨h4, h8, h5⟩, by omega, fun _ => Or.inr (Or.inl rfl)⟩
    · exact ⟨1, by decide, ⟨h2, h4, h5⟩, by omega, fun _ => Or.inl rfl⟩
def pred0 (q : ℕ) : Bool := (!Nat.beq (q % 2) 0) && (!Nat.beq (q % 5) 0)
def pred1 (q : ℕ) : Bool := Nat.beq (q % 4) 2 && (!Nat.beq (q % 5) 0)
def pred2 (q : ℕ) : Bool := Nat.beq (q % 8) 4 && (!Nat.beq (q % 5) 0)
def pred3 (q : ℕ) : Bool := Nat.beq (q % 16) 8 && (!Nat.beq (q % 5) 0)
def pred5a (q : ℕ) : Bool := (!Nat.beq (q % 2) 0) && Nat.beq (q % 5) 0 && (!Nat.beq (q % 25) 0)
def pred5b (q : ℕ) : Bool := (!Nat.beq (q % 2) 0) && Nat.beq (q % 25) 0
theorem beq_self (a : ℕ) : Nat.beq a a = true := by
  induction a with
  | zero => rfl
  | succ _ ih => exact ih
theorem beq_eq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h
theorem ne_of_beq_eq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b :=
  fun heq => by subst heq; rw [beq_self] at h; cases h
theorem pred0_iff (q : ℕ) : pred0 q = true ↔ q % 2 ≠ 0 ∧ q % 5 ≠ 0 := by
  unfold pred0; simp only [Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨fun ⟨h1, h2⟩ => ⟨ne_of_beq_eq_false h1, ne_of_beq_eq_false h2⟩,
    fun ⟨h1, h2⟩ => ⟨beq_eq_false_of_ne h1, beq_eq_false_of_ne h2⟩⟩
theorem pred1_iff (q : ℕ) : pred1 q = true ↔ q % 4 = 2 ∧ q % 5 ≠ 0 := by
  unfold pred1; simp only [Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨fun ⟨h1, h2⟩ => ⟨Nat.eq_of_beq_eq_true h1, ne_of_beq_eq_false h2⟩,
    fun ⟨h1, h2⟩ => ⟨h1 ▸ beq_self 2, beq_eq_false_of_ne h2⟩⟩
theorem pred2_iff (q : ℕ) : pred2 q = true ↔ q % 8 = 4 ∧ q % 5 ≠ 0 := by
  unfold pred2; simp only [Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨fun ⟨h1, h2⟩ => ⟨Nat.eq_of_beq_eq_true h1, ne_of_beq_eq_false h2⟩,
    fun ⟨h1, h2⟩ => ⟨h1 ▸ beq_self 4, beq_eq_false_of_ne h2⟩⟩
theorem pred3_iff (q : ℕ) : pred3 q = true ↔ q % 16 = 8 ∧ q % 5 ≠ 0 := by
  unfold pred3; simp only [Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨fun ⟨h1, h2⟩ => ⟨Nat.eq_of_beq_eq_true h1, ne_of_beq_eq_false h2⟩,
    fun ⟨h1, h2⟩ => ⟨h1 ▸ beq_self 8, beq_eq_false_of_ne h2⟩⟩
theorem pred5a_iff (q : ℕ) : pred5a q = true ↔ q % 2 ≠ 0 ∧ q % 5 = 0 ∧ q % 25 ≠ 0 := by
  unfold pred5a; simp only [Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨ne_of_beq_eq_false h1, Nat.eq_of_beq_eq_true h2, ne_of_beq_eq_false h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨⟨beq_eq_false_of_ne h1, h2 ▸ beq_self 0⟩, beq_eq_false_of_ne h3⟩⟩
theorem pred5b_iff (q : ℕ) : pred5b q = true ↔ q % 2 ≠ 0 ∧ q % 25 = 0 := by
  unfold pred5b; simp only [Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨fun ⟨h1, h2⟩ => ⟨ne_of_beq_eq_false h1, Nat.eq_of_beq_eq_true h2⟩,
    fun ⟨h1, h2⟩ => ⟨beq_eq_false_of_ne h1, h2 ▸ beq_self 0⟩⟩
theorem sum_Ico_split {B : Finset ℕ} {f : ℕ → ℕ} {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    (∑ q ∈ B with lo ≤ q ∧ q < hi, f q) =
      (∑ q ∈ B with lo ≤ q ∧ q < mid, f q) + (∑ q ∈ B with mid ≤ q ∧ q < hi, f q) := by
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl; intro q _; split_ifs <;> omega
def topE1 (p p1 p1hi q : ℕ) : ℕ :=
  let v1 := maxDp (p1 / q) (p1hi / q) * 81
  match Nat.ble q p with
  | true => minNat v1 (dpFast (p / q) * 729)
  | false => v1
def topE2 (p2 p2hi q : ℕ) : ℕ := maxDp (p2 / q) (p2hi / q) * 9
def topE3 (p3 p3hi q : ℕ) : ℕ := maxDp (p3 / q) (p3hi / q)
theorem topE1_sound {K n p x w q wp bot : ℕ}
    (hD : x + 3 + w ≤ K) (hx6 : x ≤ 6) (hwp : wp ≤ w) (hp : p < 10^x)
    (hlo : p * 10^(K - x) ≤ n) (hhi : n < (p + 1) * 10^(K - x))
    (hq2 : 2 ≤ q) (hlong : 10^w ≤ n / q + 1) (hbot : lowProduct wp (n / q) ≤ bot) :
    digitProd (n / q) * 9^(x + 3 + w) ≤ (topE1 p (p * 10) (p * 10 + 9) q * bot * 9^(w - wp)) * 9^K := by
  have hp10 : (p + 1) * 10 - 1 = p * 10 + 9 := by omega
  have h1 : digitProd (n / q) * 9^(x + 3 + w) ≤
      (maxDp (p * 10 / q) ((p * 10 + 9) / q) * 81 * bot * 9^(w - wp)) * 9^K := by
    have hgap : (p * 10 + 9) / q / 10 ≤ p * 10 / q / 10 + 1 := by
      have ha := Nat.div_mul_le_self (p * 10 + 9) q
      have hb : p * 10 < (p * 10 / q + 1) * q := by
        rw [Nat.add_mul, one_mul, mul_comm]; exact Nat.lt_div_mul_add (by omega)
      have hdiff : (p * 10 + 9) / q ≤ p * 10 / q + 5 := by
        by_contra! hgt
        have : (p * 10 / q + 6) * q ≤ (p * 10 + 9) / q * q := Nat.mul_le_mul_right q hgt
        nlinarith
      omega
    have hhi_lt : (p * 10 + 9) / q < 10^20 := by
      have : p < 10^6 := hp.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) hx6)
      exact (Nat.div_le_self _ _).trans_lt (by omega)
    have ht := term_bound_from_top_bot (E_max := 3) (e := 1) hD (by decide) hwp hlo hhi (by omega) hlong
      (fun u hu1 hu2 => digitProd_le_maxDp (by simpa using hu1) (by simpa [hp10] using hu2) hgap hhi_lt) hbot
    simpa [pow_one] using ht
  unfold topE1
  dsimp only
  cases hqp : Nat.ble q p <;> dsimp only
  · exact h1
  · have h0 : digitProd (n / q) * 9^(x + 3 + w) ≤ (dpFast (p / q) * 729 * bot * 9^(w - wp)) * 9^K := by
      have hp_lt : p / q < 10^20 := by
        have : p < 10^6 := hp.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) hx6)
        exact (Nat.div_le_self _ _).trans_lt (by omega)
      have ht := term_bound_from_top_bot (E_max := 3) (e := 0) (top := dpFast (p / q)) hD (by decide) hwp hlo hhi (by omega) hlong
        (fun u hu1 hu2 => by
          have heq : u = p / q := by simp only [pow_zero, mul_one, Nat.add_sub_cancel] at hu1 hu2; omega
          rw [heq, dpFast_eq hp_lt]) hbot
      simpa using ht
    unfold minNat
    cases Nat.ble (maxDp (p * 10 / q) ((p * 10 + 9) / q) * 81) (dpFast (p / q) * 729) <;> dsimp only
    · exact h0
    · exact h1
theorem topE2_sound {K n p x w q wp bot : ℕ}
    (hD : x + 3 + w ≤ K) (hx6 : x ≤ 6) (hwp : wp ≤ w) (hp : p < 10^x)
    (hlo : p * 10^(K - x) ≤ n) (hhi : n < (p + 1) * 10^(K - x))
    (hq10 : 10 ≤ q) (hlong : 10^w ≤ n / q + 1) (hbot : lowProduct wp (n / q) ≤ bot) :
    digitProd (n / q) * 9^(x + 3 + w) ≤ (topE2 (p * 100) (p * 100 + 99) q * bot * 9^(w - wp)) * 9^K := by
  have hp100 : (p + 1) * 100 - 1 = p * 100 + 99 := by omega
  have hgap : (p * 100 + 99) / q / 10 ≤ p * 100 / q / 10 + 1 := by
    have ha := Nat.div_mul_le_self (p * 100 + 99) q
    have hb : p * 100 < (p * 100 / q + 1) * q := by
      rw [Nat.add_mul, one_mul, mul_comm]; exact Nat.lt_div_mul_add (by omega)
    have hdiff : (p * 100 + 99) / q ≤ p * 100 / q + 10 := by
      by_contra! hgt
      have : (p * 100 / q + 11) * q ≤ (p * 100 + 99) / q * q := Nat.mul_le_mul_right q hgt
      nlinarith
    omega
  have hhi_lt : (p * 100 + 99) / q < 10^20 := by
    have : p < 10^6 := hp.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) hx6)
    exact (Nat.div_le_self _ _).trans_lt (by omega)
  have ht := term_bound_from_top_bot (E_max := 3) (e := 2) hD (by decide) hwp hlo hhi (by omega) hlong
    (fun u hu1 hu2 => digitProd_le_maxDp (by simpa using hu1) (by simpa [hp100] using hu2) hgap hhi_lt) hbot
  simpa [topE2] using ht
theorem topE3_sound {K n p x w q wp bot : ℕ}
    (hD : x + 3 + w ≤ K) (hx6 : x ≤ 6) (hwp : wp ≤ w) (hp : p < 10^x)
    (hlo : p * 10^(K - x) ≤ n) (hhi : n < (p + 1) * 10^(K - x))
    (hq100 : 100 ≤ q) (hlong : 10^w ≤ n / q + 1) (hbot : lowProduct wp (n / q) ≤ bot) :
    digitProd (n / q) * 9^(x + 3 + w) ≤ (topE3 (p * 1000) (p * 1000 + 999) q * bot * 9^(w - wp)) * 9^K := by
  have hp1000 : (p + 1) * 1000 - 1 = p * 1000 + 999 := by omega
  have hgap : (p * 1000 + 999) / q / 10 ≤ p * 1000 / q / 10 + 1 := by
    have ha := Nat.div_mul_le_self (p * 1000 + 999) q
    have hb : p * 1000 < (p * 1000 / q + 1) * q := by
      rw [Nat.add_mul, one_mul, mul_comm]; exact Nat.lt_div_mul_add (by omega)
    have hdiff : (p * 1000 + 999) / q ≤ p * 1000 / q + 10 := by
      by_contra! hgt
      have : (p * 1000 / q + 11) * q ≤ (p * 1000 + 999) / q * q := Nat.mul_le_mul_right q hgt
      nlinarith
    omega
  have hhi_lt : (p * 1000 + 999) / q < 10^20 := by
    have : p < 10^6 := hp.trans_le (Nat.pow_le_pow_right (by decide : 0 < 10) hx6)
    exact (Nat.div_le_self _ _).trans_lt (by omega)
  have ht := term_bound_from_top_bot (E_max := 3) (e := 3) hD (by decide) hwp hlo hhi (by omega) hlong
    (fun u hu1 hu2 => digitProd_le_maxDp (by simpa using hu1) (by simpa [hp1000] using hu2) hgap hhi_lt) hbot
  simpa [topE3] using ht
def bot0F (w modW t inv : ℕ) : ℕ := lpW w ((t * inv) % modW)
def bot1F (w pow1 m1 t2 inv : ℕ) : ℕ :=
  let r0 := (t2 * inv) % m1
  lpW (w - 1) r0 * (r0 / pow1 + 5)
def bot2F (w pow2 m2 t2 t4 inv : ℕ) : ℕ :=
  match w with
  | 1 => (t2 * (3 * inv)) % 5 + 5
  | _ =>
    let r0 := (t4 * inv) % m2
    lpW (w - 2) r0 * max2_4 (r0 / pow2)
def bot3F (w pow3 m3 t2 t4 t8 inv : ℕ) : ℕ :=
  match w with
  | 1 => (t2 * (4 * inv)) % 5 + 5
  | 2 => max2_4 ((t4 * (13 * inv)) % 25)
  | _ =>
    let r0 := (t8 * inv) % m3
    lpW (w - 3) r0 * max3_8 (r0 / pow3)
def bot5aF (w pow1 m5 t5 inv : ℕ) : ℕ :=
  let r0 := (t5 * inv) % m5
  lpW (w - 1) r0 * (r0 / pow1 + 8)
def stepWithBot (botFn : ℕ → ℕ → ℕ) (topFn : ℕ → ℕ) (q inv : ℕ) : ℕ :=
  match botFn q inv with
  | 0 => 0
  | b + 1 => (b + 1) * topFn q
def step5b (w t : ℕ) (topFn : ℕ → ℕ) (q v5 inv : ℕ) : ℕ :=
  let k := minNat v5 w
  let g := 5^k
  match Nat.beq (t % g) 0 with
  | false => 0
  | true =>
    match Nat.ble v5 w with
    | false => topFn q * pow9 w
    | true =>
      let wp := w - v5
      match lpW wp (((t / g) * inv) % pow10 wp) with
      | 0 => 0
      | b + 1 => (b + 1) * topFn q * pow9 v5
def sumRange (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 0
  | _, k0, 1 => f k0
  | 0, _, _ => 0
  | fuel + 1, k0, len =>
    let h := len / 2
    sumRange f fuel k0 h + sumRange f fuel (k0 + h) (len - h)
theorem sumRange_eq_sum_Ico (f : ℕ → ℕ) (fuel k0 len : ℕ) (hf : len ≤ 2^fuel) :
    sumRange f fuel k0 len = ∑ k ∈ Ico k0 (k0 + len), f k := by
  induction fuel generalizing k0 len with
  | zero =>
    have : len = 0 ∨ len = 1 := by simp at hf; omega
    rcases this with rfl | rfl
    · simp [sumRange]
    · simp [sumRange]
  | succ fuel ih =>
    match len with
    | 0 => simp [sumRange]
    | 1 => simp [sumRange]
    | l + 2 =>
      set len := l + 2
      set h := len / 2
      have h1 : h ≤ 2^fuel := by rw [pow_succ] at hf; omega
      have h2 : len - h ≤ 2^fuel := by rw [pow_succ] at hf; omega
      change sumRange f fuel k0 h + sumRange f fuel (k0 + h) (len - h) = ∑ k ∈ Ico k0 (k0 + len), f k
      rw [ih k0 h h1, ih (k0 + h) (len - h) h2, show k0 + h + (len - h) = k0 + len by omega]
      have hdis : Disjoint (Ico k0 (k0 + h)) (Ico (k0 + h) (k0 + len)) :=
        Finset.disjoint_left.mpr (fun x hx1 hx2 => by
          have := (mem_Ico.mp hx1).2; have := (mem_Ico.mp hx2).1; omega)
      rw [← sum_union hdis]
      congr 1; ext x; simp only [mem_union, mem_Ico]; omega
def block4 (g : ℕ) (step : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  let b := 10 * k
  step (g * (b + 1)) (inv6 (b + 1)) +
  step (g * (b + 3)) (inv6 (b + 3)) +
  step (g * (b + 7)) (inv6 (b + 7)) +
  step (g * (b + 9)) (inv6 (b + 9))
theorem sum_block4_bound {g k0 len : ℕ} (hg : 0 < g) {f : ℕ → ℕ} {step : ℕ → ℕ → ℕ}
    {B : Finset ℕ}
    (hB : ∀ q ∈ B, g * (10 * k0) ≤ q ∧ q < g * (10 * (k0 + len)) ∧
      g ∣ q ∧ (q / g) % 2 ≠ 0 ∧ (q / g) % 5 ≠ 0)
    (hstep : ∀ q inv, q ∈ B → ((q / g) * inv) % 1000000 = 1 → f q ≤ step q inv)
    {fuel : ℕ} (hf : len ≤ 2^fuel) :
    ∑ q ∈ B, f q ≤ sumRange (block4 g step) fuel k0 len := by
  rw [sumRange_eq_sum_Ico _ fuel k0 len hf]
  have hpart : ∑ q ∈ B, f q = ∑ k ∈ Ico k0 (k0 + len), ∑ q ∈ B with q / (g * 10) = k, f q := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : ℕ => q / (g * 10))]
    intro q hq
    have ⟨hlo, hhi, _, _, _⟩ := hB q hq
    apply mem_Ico.mpr
    constructor
    · rw [Nat.le_div_iff_mul_le (by positivity : 0 < g * 10)]
      linarith
    · rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < g * 10)]
      linarith
  rw [hpart]
  apply sum_le_sum
  intro k hk
  set Bk := B.filter (fun q => q / (g * 10) = k)
  set q1 := g * (10 * k + 1)
  set q3 := g * (10 * k + 3)
  set q7 := g * (10 * k + 7)
  set q9 := g * (10 * k + 9)
  have hsub : Bk ⊆ {q1, q3, q7, q9} := by
    intro q hq
    have hqB : q ∈ B := (mem_filter.mp hq).1
    have hqk : q / (g * 10) = k := (mem_filter.mp hq).2
    have ⟨_, _, hgd, h2, h5⟩ := hB q hqB
    have hqeq : q = g * (q / g) := (Nat.mul_div_cancel' hgd).symm
    have hdiv10 : (q / g) / 10 = k := by
      rw [Nat.div_div_eq_div_mul]; exact hqk
    have hrem : (q / g) % 10 = 1 ∨ (q / g) % 10 = 3 ∨ (q / g) % 10 = 7 ∨ (q / g) % 10 = 9 := by omega
    have hqg_eq : q / g = 10 * k + (q / g) % 10 := by
      have := Nat.div_add_mod (q / g) 10; omega
    simp only [mem_insert, mem_singleton]
    rcases hrem with r | r | r | r <;> [left; right; right; right]
    · rw [hqeq, hqg_eq, r]
    · left; rw [hqeq, hqg_eq, r]
    · right; left; rw [hqeq, hqg_eq, r]
    · right; right; rw [hqeq, hqg_eq, r]
  have hmem_bound (d : ℕ) (hd2 : (10 * k + d) % 2 ≠ 0) (hd5 : (10 * k + d) % 5 ≠ 0) :
      (if g * (10 * k + d) ∈ Bk then f (g * (10 * k + d)) else 0) ≤
        step (g * (10 * k + d)) (inv6 (10 * k + d)) := by
    split_ifs with hm
    · apply hstep _ _ (mem_filter.mp hm).1
      rw [Nat.mul_div_cancel_left _ hg]
      exact inv6_spec hd2 hd5
    · exact Nat.zero_le _
  have h1 := hmem_bound 1 (by omega) (by omega)
  have h3 := hmem_bound 3 (by omega) (by omega)
  have h7 := hmem_bound 7 (by omega) (by omega)
  have h9 := hmem_bound 9 (by omega) (by omega)
  have hsum_le : ∑ q ∈ Bk, f q ≤
      (if q1 ∈ Bk then f q1 else 0) + (if q3 ∈ Bk then f q3 else 0) +
      (if q7 ∈ Bk then f q7 else 0) + (if q9 ∈ Bk then f q9 else 0) := by
    have hne13 : q1 ≠ q3 := by dsimp [q1, q3]; nlinarith
    have hne17 : q1 ≠ q7 := by dsimp [q1, q7]; nlinarith
    have hne19 : q1 ≠ q9 := by dsimp [q1, q9]; nlinarith
    have hne37 : q3 ≠ q7 := by dsimp [q3, q7]; nlinarith
    have hne39 : q3 ≠ q9 := by dsimp [q3, q9]; nlinarith
    have hne79 : q7 ≠ q9 := by dsimp [q7, q9]; nlinarith
    have h1eq : ∑ q ∈ Bk, f q = ∑ q ∈ ({q1, q3, q7, q9} : Finset ℕ), if q ∈ Bk then f q else 0 := by
      rw [← sum_filter]; congr 1; ext q; simp only [mem_filter]
      exact ⟨fun h => ⟨hsub h, h⟩, fun h => h.2⟩
    rw [h1eq, sum_insert (by simp [hne13, hne17, hne19]),
      sum_insert (by simp [hne37, hne39]), sum_insert (by simp [hne79]), sum_singleton]
    omega
  unfold block4
  dsimp only
  dsimp [q1, q3, q7, q9] at hsum_le
  omega

abbrev q := QList.cons
abbrev qe := QList.nil
def f0_0 : QList := (q 3 666667 (q 7 857143 (q 9 888889 qe)))
def f0_1 : QList := (q 11 909091 (q 13 923077 (q 17 882353 (q 19 631579 qe))))
def f0_2 : QList := (q 21 952381 (q 23 826087 (q 27 962963 (q 29 862069 (q 31 483871 (q 33 969697 (q 37 972973 (q 39 974359 (q 41 97561 (q 43 627907 (q 47 106383 (q 49 122449 qe))))))))))))
def f0_3 : QList := (q 51 627451 (q 53 754717 (q 57 877193 (q 59 220339 (q 61 147541 (q 63 984127 (q 67 119403 (q 69 942029 (q 71 971831 (q 73 630137 (q 77 987013 (q 79 721519 (q 81 654321 (q 83 686747 (q 87 954023 (q 89 752809 (q 91 989011 (q 93 827957 (q 97 814433 (q 99 989899 qe))))))))))))))))))))
def f0_4 : QList := (q 101 9901 (q 103 407767 (q 107 682243 (q 109 146789 (q 111 990991 (q 113 460177 (q 117 991453 (q 119 697479 (q 121 446281 (q 123 699187 (q 127 496063 (q 129 875969 (q 131 129771 (q 133 518797 (q 137 270073 (q 139 676259 (q 141 35461 (q 143 993007 (q 147 707483 (q 149 852349 qe))))))))))))))))))))
def f0_5 : QList := (q 151 397351 (q 153 875817 (q 157 522293 (q 159 918239 (q 161 689441 (q 163 601227 (q 167 748503 (q 169 147929 (q 171 625731 (q 173 283237 (q 177 740113 (q 179 575419 (q 181 160221 (q 183 715847 (q 187 171123 (q 189 994709 (q 191 486911 (q 193 373057 (q 197 35533 (q 199 959799 qe))))))))))))))))))))
def f0_6 : QList := (q 201 39801 (q 203 408867 (q 207 647343 (q 209 784689 (q 211 492891 (q 213 657277 (q 217 640553 (q 219 543379 (q 221 760181 (q 223 632287 (q 227 969163 (q 229 69869 (q 231 995671 (q 233 527897 (q 237 907173 (q 239 958159 (q 241 593361 (q 243 218107 (q 247 48583 (q 249 562249 (q 251 187251 (q 253 256917 (q 257 307393 (q 259 996139 (q 261 651341 (q 263 878327 (q 267 917603 (q 269 133829 (q 271 99631 (q 273 996337 (q 277 433213 (q 279 609319 (q 281 886121 (q 283 204947 (q 287 728223 (q 289 816609 (q 291 604811 (q 293 778157 (q 297 996633 (q 299 909699 qe))))))))))))))))))))))))))))))))))))))))
def f0_7 : QList := (q 301 89701 (q 303 669967 (q 307 752443 (q 309 802589 (q 311 414791 (q 313 514377 (q 317 829653 (q 319 169279 (q 321 894081 (q 323 625387 (q 327 382263 (q 329 443769 (q 331 81571 (q 333 996997 (q 337 884273 (q 339 820059 (q 341 771261 (q 343 303207 (q 347 129683 (q 349 252149 (q 351 997151 (q 353 898017 (q 357 232493 (q 359 454039 (q 361 33241 (q 363 815427 (q 367 626703 (q 369 899729 (q 371 393531 (q 373 769437 (q 377 66313 (q 379 823219 (q 381 832021 (q 383 154047 (q 387 625323 (q 389 218509 (q 391 342711 (q 393 43257 (q 397 697733 (q 399 839599 (q 401 159601 (q 403 191067 (q 407 997543 (q 409 200489 (q 411 756691 (q 413 31477 (q 417 558753 (q 419 575179 (q 421 847981 (q 423 678487 (q 427 735363 (q 429 997669 (q 431 387471 (q 433 926097 (q 437 201373 (q 439 261959 (q 441 569161 (q 443 248307 (q 447 950783 (q 449 922049 (q 451 827051 (q 453 799117 (q 457 297593 (q 459 291939 (q 461 835141 (q 463 412527 (q 467 875803 (q 469 445629 (q 471 507431 (q 473 602537 (q 477 639413 (q 479 217119 (q 481 997921 (q 483 563147 (q 487 862423 (q 489 200409 (q 491 700611 (q 493 168357 (q 497 138833 (q 499 749499 (q 501 249501 (q 503 972167 (q 507 382643 (q 509 978389 (q 511 518591 (q 513 208577 (q 517 827853 (q 519 761079 (q 521 621881 (q 523 791587 (q 527 28463 (q 529 731569 (q 531 913371 (q 533 315197 (q 537 858473 (q 539 283859 (q 541 987061 (q 543 53407 (q 547 511883 (q 549 571949 (q 551 676951 (q 553 960217 (q 557 502693 (q 559 509839 (q 561 57041 (q 563 669627 (q 567 664903 (q 569 771529 (q 571 441331 (q 573 495637 (q 577 152513 (q 579 791019 (q 581 383821 (q 583 432247 (q 587 439523 (q 589 762309 (q 591 678511 (q 593 153457 (q 597 319933 (q 599 639399 (q 601 359401 (q 603 13267 (q 607 907743 (q 609 136289 (q 611 700491 (q 613 45677 (q 617 636953 (q 619 726979 (q 621 215781 (q 623 964687 (q 627 261563 (q 629 645469 (q 631 659271 (q 633 164297 (q 637 855573 (q 639 885759 (q 641 24961 (q 643 718507 (q 647 812983 (q 649 201849 (q 651 546851 (q 653 381317 (q 657 847793 (q 659 107739 (q 661 698941 (q 663 586727 (q 667 994003 (q 669 877429 (q 671 195231 (q 673 448737 (q 677 605613 (q 679 544919 (q 681 989721 (q 683 761347 (q 687 356623 (q 689 904209 (q 691 276411 (q 693 998557 (q 697 241033 (q 699 509299 (q 701 489301 (q 703 314367 (q 707 572843 (q 709 674189 (q 711 302391 (q 713 542777 (q 717 986053 (q 719 472879 (q 721 629681 (q 723 197787 (q 727 434663 (q 729 739369 (q 731 625171 (q 733 473397 (q 737 192673 (q 739 67659 (q 741 682861 (q 743 243607 (q 747 854083 (q 749 811749 (q 751 436751 (q 753 62417 (q 757 332893 (q 759 85639 (q 761 760841 (q 763 163827 (q 767 863103 (q 769 763329 (q 771 769131 (q 773 461837 (q 777 998713 (q 779 478819 (q 781 815621 (q 783 550447 (q 787 613723 (q 789 626109 (q 791 494311 (q 793 703657 (q 797 902133 (q 799 359199 (q 801 639201 (q 803 875467 (q 807 377943 (q 809 592089 (q 811 324291 (q 813 699877 (q 817 875153 (q 819 998779 (q 821 863581 (q 823 490887 (q 827 547763 (q 829 13269 (q 831 811071 (q 833 242497 (q 837 869773 (q 839 829559 (q 841 960761 (q 843 628707 (q 847 635183 (q 849 401649 (q 851 346651 (q 853 3517 (q 857 957993 (q 859 443539 (q 861 242741 (q 863 400927 (q 867 272203 (q 869 429229 (q 871 163031 (q 873 534937 (q 877 331813 (q 879 592719 (q 881 861521 (q 883 799547 (q 887 210823 (q 889 928009 (q 891 332211 (q 893 268757 (q 897 303233 (q 899 189099 (q 901 809101 (q 903 696567 (q 907 323043 (q 909 889989 (q 911 766191 (q 913 516977 (q 917 304253 (q 919 304679 (q 921 917481 (q 923 843987 (q 927 600863 (q 929 467169 (q 931 216971 (q 933 471597 (q 937 886873 (q 939 171459 (q 941 858661 (q 943 873807 (q 947 156283 (q 949 971549 (q 951 276551 (q 953 204617 (q 957 723093 (q 959 181439 (q 961 144641 (q 963 298027 (q 967 221303 (q 969 875129 (q 971 376931 (q 973 668037 (q 977 604913 (q 979 886619 (q 981 127421 (q 983 508647 (q 987 147923 (q 989 809909 (q 991 790111 (q 993 693857 (q 997 444333 (q 999 998999 qe))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def f0_8 : QList := (q 1001 999001 (q 1003 777667 (q 1007 408143 (q 1009 567889 (q 1011 628091 (q 1013 994077 (q 1017 273353 (q 1019 390579 (q 1021 791381 (q 1023 257087 (q 1027 593963 (q 1029 101069 (q 1031 842871 (q 1033 160697 (q 1037 243973 (q 1039 93359 (q 1041 376561 (q 1043 978907 (q 1047 417383 (q 1049 521449 (q 1051 226451 (q 1053 665717 (q 1057 628193 (q 1059 299339 (q 1061 466541 (q 1063 855127 (q 1067 710403 (q 1069 101029 (q 1071 410831 (q 1073 861137 (q 1077 818013 (q 1079 360519 (q 1081 613321 (q 1083 677747 (q 1087 425023 (q 1089 271809 (q 1091 868011 (q 1093 978957 (q 1097 325433 (q 1099 788899 (q 1101 208901 (q 1103 118767 (q 1107 633243 (q 1109 625789 (q 1111 909991 (q 1113 131177 (q 1117 782453 (q 1119 256479 (q 1121 485281 (q 1123 730187 (q 1127 527063 (q 1129 914969 (q 1131 688771 (q 1133 309797 (q 1137 941073 (q 1139 595259 (q 1141 514461 (q 1143 944007 (q 1147 418483 (q 1149 51349 (q 1151 196351 (q 1153 386817 (q 1157 673293 (q 1159 797239 (q 1161 208441 (q 1163 72227 (q 1167 739503 (q 1169 106929 (q 1171 264731 (q 1173 114237 (q 1177 971113 (q 1179 14419 (q 1181 319221 (q 1183 306847 (q 1187 42123 (q 1189 313709 (q 1191 565911 (q 1193 124057 (q 1197 946533 (q 1199 558799 (q 1201 438801 (q 1203 719867 (q 1207 998343 (q 1209 63689 (q 1211 611891 (q 1213 928277 (q 1217 831553 (q 1219 902379 (q 1221 999181 (q 1223 263287 (q 1227 400163 (q 1229 908869 (q 1231 754671 (q 1233 918897 (q 1237 978173 (q 1239 677159 (q 1241 272361 (q 1243 769107 (q 1247 159583 (q 1249 561249 (q 1251 186251 (q 1253 367917 (q 1257 858393 (q 1259 675139 (q 1261 370341 (q 1263 949327 (q 1267 308603 (q 1269 892829 (q 1271 938631 (q 1273 427337 (q 1277 64213 (q 1279 848319 (q 1281 245121 (q 1283 395947 (q 1287 999223 (q 1289 935609 (q 1291 883811 (q 1293 129157 (q 1297 307633 (q 1299 308699 (q 1301 688701 (q 1303 580967 (q 1307 503443 (q 1309 881589 (q 1311 733791 (q 1313 385377 (q 1317 420653 (q 1319 328279 (q 1321 333081 (q 1323 856387 (q 1327 213263 (q 1329 82769 (q 1331 40571 (q 1333 987997 (q 1337 355273 (q 1339 339059 (q 1341 650261 (q 1343 454207 (q 1347 640683 (q 1349 51149 (q 1351 196151 (q 1353 609017 (q 1357 183493 (q 1359 933039 (q 1361 952241 (q 1363 486427 (q 1367 417703 (q 1369 458729 (q 1371 432531 (q 1373 800437 (q 1377 97313 (q 1379 862219 (q 1381 391021 (q 1383 945047 (q 1387 296323 (q 1389 137509 (q 1391 821711 (q 1393 994257 (q 1397 408733 (q 1399 38599 (q 1401 958601 (q 1403 702067 (q 1407 148543 (q 1409 79489 (q 1411 275691 (q 1413 502477 (q 1417 549753 (q 1419 534179 (q 1421 486981 (q 1423 509487 (q 1427 966363 (q 1429 436669 (q 1431 546471 (q 1433 517097 (q 1437 72373 (q 1439 580959 (q 1441 648161 (q 1443 999307 (q 1447 861783 (q 1449 521049 (q 1451 226051 (q 1453 110117 (q 1457 648593 (q 1459 570939 (q 1461 954141 (q 1463 683527 (q 1467 66803 (q 1469 804629 (q 1471 746431 (q 1473 233537 (q 1477 70413 (q 1479 56119 (q 1481 756921 (q 1483 954147 (q 1487 933423 (q 1489 919409 (q 1491 379611 (q 1493 719357 (q 1497 249833 (q 1499 748499 (q 1501 248501 (q 1503 83167 (q 1507 933643 (q 1509 657389 (q 1511 237591 (q 1513 279577 (q 1517 218853 (q 1519 520079 (q 1521 460881 (q 1523 222587 (q 1527 659463 (q 1529 970569 (q 1531 272371 (q 1533 506197 (q 1537 129473 (q 1539 402859 (q 1541 266061 (q 1543 404407 (q 1547 822883 (q 1549 970949 (q 1551 275951 (q 1553 871217 (q 1557 253693 (q 1559 588839 (q 1561 376041 (q 1563 540627 (q 1567 255903 (q 1569 930529 (q 1571 880331 (q 1573 726637 (q 1577 983513 (q 1579 430019 (q 1581 342821 (q 1583 423247 (q 1587 910523 (q 1589 281309 (q 1591 557511 (q 1593 304457 (q 1597 830933 (q 1599 438399 (q 1601 558401 (q 1603 724267 (q 1607 858743 (q 1609 615289 (q 1611 619491 (q 1613 716677 (q 1617 427953 (q 1619 285979 (q 1621 254781 (q 1623 995687 (q 1627 292563 (q 1629 684469 (q 1631 218271 (q 1633 955297 (q 1637 526573 (q 1639 804759 (q 1641 503961 (q 1643 669507 (q 1647 523983 (q 1649 400849 (q 1651 345851 (q 1653 892317 (q 1657 998793 (q 1659 986739 (q 1661 217941 (q 1663 57727 (q 1667 985003 (q 1669 836429 (q 1671 834231 (q 1673 279737 (q 1677 836613 (q 1679 983919 (q 1681 148721 (q 1683 352347 (q 1687 227623 (q 1689 223209 (q 1691 355411 (q 1693 749557 (q 1697 152033 (q 1699 108299 (q 1701 888301 (q 1703 625367 (q 1707 923843 (q 1709 953189 (q 1711 421391 (q 1713 813777 (q 1717 177053 (q 1719 831879 (q 1721 868681 (q 1723 828787 (q 1727 865663 (q 1729 578369 (q 1731 384171 (q 1733 864397 (q 1737 263673 (q 1739 786659 (q 1741 361861 (q 1743 794607 (q 1747 965083 (q 1749 810749 (q 1751 435751 (q 1753 173417 (q 1757 883893 (q 1759 764639 (q 1761 479841 (q 1763 234827 (q 1767 254103 (q 1769 522329 (q 1771 608131 (q 1773 892837 (q 1777 629713 (q 1779 717819 (q 1781 174621 (q 1783 741447 (q 1787 884723 (q 1789 745109 (q 1791 773311 (q 1793 54657 (q 1797 213133 (q 1799 758199 (q 1801 238201 (q 1803 786467 (q 1807 128943 (q 1809 671089 (q 1811 643291 (q 1813 570877 (q 1817 466153 (q 1819 157779 (q 1821 302581 (q 1823 721887 (q 1827 378763 (q 1829 652269 (q 1831 770071 (q 1833 233497 (q 1837 340773 (q 1839 348559 (q 1841 839761 (q 1843 779707 (q 1847 146183 (q 1849 200649 (q 1851 545651 (q 1853 714517 (q 1857 908993 (q 1859 922539 (q 1861 161741 (q 1863 71927 (q 1867 63203 (q 1869 988229 (q 1871 202031 (q 1873 565937 (q 1877 362813 (q 1879 631719 (q 1881 420521 (q 1883 590547 (q 1887 881823 (q 1889 847009 (q 1891 811211 (q 1893 219757 (q 1897 14233 (q 1899 388099 (q 1901 608101 (q 1903 207567 (q 1907 474043 (q 1909 768989 (q 1911 285191 (q 1913 987977 (q 1917 295253 (q 1919 263679 (q 1921 556481 (q 1923 674987 (q 1927 831863 (q 1929 906169 (q 1931 375971 (q 1933 62597 (q 1937 757873 (q 1939 490459 (q 1941 937661 (q 1943 624807 (q 1947 67283 (q 1949 570549 (q 1951 675551 (q 1953 515617 (q 1957 74093 (q 1959 460439 (q 1961 263641 (q 1963 569027 (q 1967 412303 (q 1969 234129 (q 1971 615931 (q 1973 299037 (q 1977 35913 (q 1979 725619 (q 1981 886421 (q 1983 899647 (q 1987 218923 (q 1989 528909 (q 1991 469111 (q 1993 244857 (q 1997 555333 (q 1999 997999 qe))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def f1_0 : QList := (q 2 1 (q 6 666667 qe))
def f1_1 : QList := (q 14 857143 (q 18 888889 qe))
def f1_2 : QList := (q 22 909091 (q 26 923077 (q 34 882353 (q 38 631579 (q 42 952381 (q 46 826087 qe))))))
def f1_3 : QList := (q 54 962963 (q 58 862069 (q 62 483871 (q 66 969697 (q 74 972973 (q 78 974359 (q 82 97561 (q 86 627907 (q 94 106383 (q 98 122449 qe))))))))))
def f1_4 : QList := (q 102 627451 (q 106 754717 (q 114 877193 (q 118 220339 (q 122 147541 (q 126 984127 (q 134 119403 (q 138 942029 (q 142 971831 (q 146 630137 qe))))))))))
def f1_5 : QList := (q 154 987013 (q 158 721519 (q 162 654321 (q 166 686747 (q 174 954023 (q 178 752809 (q 182 989011 (q 186 827957 (q 194 814433 (q 198 989899 qe))))))))))
def f1_6 : QList := (q 202 9901 (q 206 407767 (q 214 682243 (q 218 146789 (q 222 990991 (q 226 460177 (q 234 991453 (q 238 697479 (q 242 446281 (q 246 699187 (q 254 496063 (q 258 875969 (q 262 129771 (q 266 518797 (q 274 270073 (q 278 676259 (q 282 35461 (q 286 993007 (q 294 707483 (q 298 852349 qe))))))))))))))))))))
def f1_7 : QList := (q 302 397351 (q 306 875817 (q 314 522293 (q 318 918239 (q 322 689441 (q 326 601227 (q 334 748503 (q 338 147929 (q 342 625731 (q 346 283237 (q 354 740113 (q 358 575419 (q 362 160221 (q 366 715847 (q 374 171123 (q 378 994709 (q 382 486911 (q 386 373057 (q 394 35533 (q 398 959799 (q 402 39801 (q 406 408867 (q 414 647343 (q 418 784689 (q 422 492891 (q 426 657277 (q 434 640553 (q 438 543379 (q 442 760181 (q 446 632287 (q 454 969163 (q 458 69869 (q 462 995671 (q 466 527897 (q 474 907173 (q 478 958159 (q 482 593361 (q 486 218107 (q 494 48583 (q 498 562249 (q 502 187251 (q 506 256917 (q 514 307393 (q 518 996139 (q 522 651341 (q 526 878327 (q 534 917603 (q 538 133829 (q 542 99631 (q 546 996337 (q 554 433213 (q 558 609319 (q 562 886121 (q 566 204947 (q 574 728223 (q 578 816609 (q 582 604811 (q 586 778157 (q 594 996633 (q 598 909699 (q 602 89701 (q 606 669967 (q 614 752443 (q 618 802589 (q 622 414791 (q 626 514377 (q 634 829653 (q 638 169279 (q 642 894081 (q 646 625387 (q 654 382263 (q 658 443769 (q 662 81571 (q 666 996997 (q 674 884273 (q 678 820059 (q 682 771261 (q 686 303207 (q 694 129683 (q 698 252149 (q 702 997151 (q 706 898017 (q 714 232493 (q 718 454039 (q 722 33241 (q 726 815427 (q 734 626703 (q 738 899729 (q 742 393531 (q 746 769437 (q 754 66313 (q 758 823219 (q 762 832021 (q 766 154047 (q 774 625323 (q 778 218509 (q 782 342711 (q 786 43257 (q 794 697733 (q 798 839599 (q 802 159601 (q 806 191067 (q 814 997543 (q 818 200489 (q 822 756691 (q 826 31477 (q 834 558753 (q 838 575179 (q 842 847981 (q 846 678487 (q 854 735363 (q 858 997669 (q 862 387471 (q 866 926097 (q 874 201373 (q 878 261959 (q 882 569161 (q 886 248307 (q 894 950783 (q 898 922049 (q 902 827051 (q 906 799117 (q 914 297593 (q 918 291939 (q 922 835141 (q 926 412527 (q 934 875803 (q 938 445629 (q 942 507431 (q 946 602537 (q 954 639413 (q 958 217119 (q 962 997921 (q 966 563147 (q 974 862423 (q 978 200409 (q 982 700611 (q 986 168357 (q 994 138833 (q 998 749499 qe))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def f1_8 : QList := (q 1002 249501 (q 1006 972167 (q 1014 382643 (q 1018 978389 (q 1022 518591 (q 1026 208577 (q 1034 827853 (q 1038 761079 (q 1042 621881 (q 1046 791587 (q 1054 28463 (q 1058 731569 (q 1062 913371 (q 1066 315197 (q 1074 858473 (q 1078 283859 (q 1082 987061 (q 1086 53407 (q 1094 511883 (q 1098 571949 (q 1102 676951 (q 1106 960217 (q 1114 502693 (q 1118 509839 (q 1122 57041 (q 1126 669627 (q 1134 664903 (q 1138 771529 (q 1142 441331 (q 1146 495637 (q 1154 152513 (q 1158 791019 (q 1162 383821 (q 1166 432247 (q 1174 439523 (q 1178 762309 (q 1182 678511 (q 1186 153457 (q 1194 319933 (q 1198 639399 (q 1202 359401 (q 1206 13267 (q 1214 907743 (q 1218 136289 (q 1222 700491 (q 1226 45677 (q 1234 636953 (q 1238 726979 (q 1242 215781 (q 1246 964687 (q 1254 261563 (q 1258 645469 (q 1262 659271 (q 1266 164297 (q 1274 855573 (q 1278 885759 (q 1282 24961 (q 1286 718507 (q 1294 812983 (q 1298 201849 (q 1302 546851 (q 1306 381317 (q 1314 847793 (q 1318 107739 (q 1322 698941 (q 1326 586727 (q 1334 994003 (q 1338 877429 (q 1342 195231 (q 1346 448737 (q 1354 605613 (q 1358 544919 (q 1362 989721 (q 1366 761347 (q 1374 356623 (q 1378 904209 (q 1382 276411 (q 1386 998557 (q 1394 241033 (q 1398 509299 (q 1402 489301 (q 1406 314367 (q 1414 572843 (q 1418 674189 (q 1422 302391 (q 1426 542777 (q 1434 986053 (q 1438 472879 (q 1442 629681 (q 1446 197787 (q 1454 434663 (q 1458 739369 (q 1462 625171 (q 1466 473397 (q 1474 192673 (q 1478 67659 (q 1482 682861 (q 1486 243607 (q 1494 854083 (q 1498 811749 (q 1502 436751 (q 1506 62417 (q 1514 332893 (q 1518 85639 (q 1522 760841 (q 1526 163827 (q 1534 863103 (q 1538 763329 (q 1542 769131 (q 1546 461837 (q 1554 998713 (q 1558 478819 (q 1562 815621 (q 1566 550447 (q 1574 613723 (q 1578 626109 (q 1582 494311 (q 1586 703657 (q 1594 902133 (q 1598 359199 (q 1602 639201 (q 1606 875467 (q 1614 377943 (q 1618 592089 (q 1622 324291 (q 1626 699877 (q 1634 875153 (q 1638 998779 (q 1642 863581 (q 1646 490887 (q 1654 547763 (q 1658 13269 (q 1662 811071 (q 1666 242497 (q 1674 869773 (q 1678 829559 (q 1682 960761 (q 1686 628707 (q 1694 635183 (q 1698 401649 (q 1702 346651 (q 1706 3517 (q 1714 957993 (q 1718 443539 (q 1722 242741 (q 1726 400927 (q 1734 272203 (q 1738 429229 (q 1742 163031 (q 1746 534937 (q 1754 331813 (q 1758 592719 (q 1762 861521 (q 1766 799547 (q 1774 210823 (q 1778 928009 (q 1782 332211 (q 1786 268757 (q 1794 303233 (q 1798 189099 (q 1802 809101 (q 1806 696567 (q 1814 323043 (q 1818 889989 (q 1822 766191 (q 1826 516977 (q 1834 304253 (q 1838 304679 (q 1842 917481 (q 1846 843987 (q 1854 600863 (q 1858 467169 (q 1862 216971 (q 1866 471597 (q 1874 886873 (q 1878 171459 (q 1882 858661 (q 1886 873807 (q 1894 156283 (q 1898 971549 (q 1902 276551 (q 1906 204617 (q 1914 723093 (q 1918 181439 (q 1922 144641 (q 1926 298027 (q 1934 221303 (q 1938 875129 (q 1942 376931 (q 1946 668037 (q 1954 604913 (q 1958 886619 (q 1962 127421 (q 1966 508647 (q 1974 147923 (q 1978 809909 (q 1982 790111 (q 1986 693857 (q 1994 444333 (q 1998 998999 qe))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def f1_0_no2 : QList := (q 6 666667 qe)
def f2_0 : QList := (q 4 1 qe)
def f2_1 : QList := (q 12 666667 qe)
def f2_2 : QList := (q 28 857143 (q 36 888889 (q 44 909091 qe)))
def f2_3 : QList := (q 52 923077 (q 68 882353 (q 76 631579 (q 84 952381 (q 92 826087 qe)))))
def f2_4 : QList := (q 108 962963 (q 116 862069 (q 124 483871 (q 132 969697 (q 148 972973 qe)))))
def f2_5 : QList := (q 156 974359 (q 164 97561 (q 172 627907 (q 188 106383 (q 196 122449 qe)))))
def f2_6 : QList := (q 204 627451 (q 212 754717 (q 228 877193 (q 236 220339 (q 244 147541 (q 252 984127 (q 268 119403 (q 276 942029 (q 284 971831 (q 292 630137 qe))))))))))
def f2_7 : QList := (q 308 987013 (q 316 721519 (q 324 654321 (q 332 686747 (q 348 954023 (q 356 752809 (q 364 989011 (q 372 827957 (q 388 814433 (q 396 989899 (q 404 9901 (q 412 407767 (q 428 682243 (q 436 146789 (q 444 990991 (q 452 460177 (q 468 991453 (q 476 697479 (q 484 446281 (q 492 699187 (q 508 496063 (q 516 875969 (q 524 129771 (q 532 518797 (q 548 270073 (q 556 676259 (q 564 35461 (q 572 993007 (q 588 707483 (q 596 852349 (q 604 397351 (q 612 875817 (q 628 522293 (q 636 918239 (q 644 689441 (q 652 601227 (q 668 748503 (q 676 147929 (q 684 625731 (q 692 283237 (q 708 740113 (q 716 575419 (q 724 160221 (q 732 715847 (q 748 171123 (q 756 994709 (q 764 486911 (q 772 373057 (q 788 35533 (q 796 959799 (q 804 39801 (q 812 408867 (q 828 647343 (q 836 784689 (q 844 492891 (q 852 657277 (q 868 640553 (q 876 543379 (q 884 760181 (q 892 632287 (q 908 969163 (q 916 69869 (q 924 995671 (q 932 527897 (q 948 907173 (q 956 958159 (q 964 593361 (q 972 218107 (q 988 48583 (q 996 562249 qe))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def f2_8 : QList := (q 1004 187251 (q 1012 256917 (q 1028 307393 (q 1036 996139 (q 1044 651341 (q 1052 878327 (q 1068 917603 (q 1076 133829 (q 1084 99631 (q 1092 996337 (q 1108 433213 (q 1116 609319 (q 1124 886121 (q 1132 204947 (q 1148 728223 (q 1156 816609 (q 1164 604811 (q 1172 778157 (q 1188 996633 (q 1196 909699 (q 1204 89701 (q 1212 669967 (q 1228 752443 (q 1236 802589 (q 1244 414791 (q 1252 514377 (q 1268 829653 (q 1276 169279 (q 1284 894081 (q 1292 625387 (q 1308 382263 (q 1316 443769 (q 1324 81571 (q 1332 996997 (q 1348 884273 (q 1356 820059 (q 1364 771261 (q 1372 303207 (q 1388 129683 (q 1396 252149 (q 1404 997151 (q 1412 898017 (q 1428 232493 (q 1436 454039 (q 1444 33241 (q 1452 815427 (q 1468 626703 (q 1476 899729 (q 1484 393531 (q 1492 769437 (q 1508 66313 (q 1516 823219 (q 1524 832021 (q 1532 154047 (q 1548 625323 (q 1556 218509 (q 1564 342711 (q 1572 43257 (q 1588 697733 (q 1596 839599 (q 1604 159601 (q 1612 191067 (q 1628 997543 (q 1636 200489 (q 1644 756691 (q 1652 31477 (q 1668 558753 (q 1676 575179 (q 1684 847981 (q 1692 678487 (q 1708 735363 (q 1716 997669 (q 1724 387471 (q 1732 926097 (q 1748 201373 (q 1756 261959 (q 1764 569161 (q 1772 248307 (q 1788 950783 (q 1796 922049 (q 1804 827051 (q 1812 799117 (q 1828 297593 (q 1836 291939 (q 1844 835141 (q 1852 412527 (q 1868 875803 (q 1876 445629 (q 1884 507431 (q 1892 602537 (q 1908 639413 (q 1916 217119 (q 1924 997921 (q 1932 563147 (q 1948 862423 (q 1956 200409 (q 1964 700611 (q 1972 168357 (q 1988 138833 (q 1996 749499 qe))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def f2_0_no4 : QList := qe
def f3_0 : QList := (q 8 1 qe)
def f3_1 : QList := qe
def f3_2 : QList := (q 24 666667 qe)
def f3_3 : QList := (q 56 857143 (q 72 888889 (q 88 909091 qe)))
def f3_4 : QList := (q 104 923077 (q 136 882353 qe))
def f3_5 : QList := (q 152 631579 (q 168 952381 (q 184 826087 qe)))
def f3_6 : QList := (q 216 962963 (q 232 862069 (q 248 483871 (q 264 969697 (q 296 972973 qe)))))
def f3_7 : QList := (q 312 974359 (q 328 97561 (q 344 627907 (q 376 106383 (q 392 122449 (q 408 627451 (q 424 754717 (q 456 877193 (q 472 220339 (q 488 147541 (q 504 984127 (q 536 119403 (q 552 942029 (q 568 971831 (q 584 630137 (q 616 987013 (q 632 721519 (q 648 654321 (q 664 686747 (q 696 954023 (q 712 752809 (q 728 989011 (q 744 827957 (q 776 814433 (q 792 989899 (q 808 9901 (q 824 407767 (q 856 682243 (q 872 146789 (q 888 990991 (q 904 460177 (q 936 991453 (q 952 697479 (q 968 446281 (q 984 699187 qe)))))))))))))))))))))))))))))))))))
def f3_8 : QList := (q 1016 496063 (q 1032 875969 (q 1048 129771 (q 1064 518797 (q 1096 270073 (q 1112 676259 (q 1128 35461 (q 1144 993007 (q 1176 707483 (q 1192 852349 (q 1208 397351 (q 1224 875817 (q 1256 522293 (q 1272 918239 (q 1288 689441 (q 1304 601227 (q 1336 748503 (q 1352 147929 (q 1368 625731 (q 1384 283237 (q 1416 740113 (q 1432 575419 (q 1448 160221 (q 1464 715847 (q 1496 171123 (q 1512 994709 (q 1528 486911 (q 1544 373057 (q 1576 35533 (q 1592 959799 (q 1608 39801 (q 1624 408867 (q 1656 647343 (q 1672 784689 (q 1688 492891 (q 1704 657277 (q 1736 640553 (q 1752 543379 (q 1768 760181 (q 1784 632287 (q 1816 969163 (q 1832 69869 (q 1848 995671 (q 1864 527897 (q 1896 907173 (q 1912 958159 (q 1928 593361 (q 1944 218107 (q 1976 48583 (q 1992 562249 qe))))))))))))))))))))))))))))))))))))))))))))))))))
def f5a_0 : QList := (q 5 1 qe)
def f5a_1 : QList := (q 15 666667 qe)
def f5a_2 : QList := (q 35 857143 (q 45 888889 qe))
def f5a_3 : QList := (q 55 909091 (q 65 923077 (q 85 882353 (q 95 631579 qe))))
def f5a_4 : QList := (q 105 952381 (q 115 826087 (q 135 962963 (q 145 862069 qe))))
def f5a_5 : QList := (q 155 483871 (q 165 969697 (q 185 972973 (q 195 974359 qe))))
def f5a_6 : QList := (q 205 97561 (q 215 627907 (q 235 106383 (q 245 122449 (q 255 627451 (q 265 754717 (q 285 877193 (q 295 220339 qe))))))))
def f5a_7 : QList := (q 305 147541 (q 315 984127 (q 335 119403 (q 345 942029 (q 355 971831 (q 365 630137 (q 385 987013 (q 395 721519 (q 405 654321 (q 415 686747 (q 435 954023 (q 445 752809 (q 455 989011 (q 465 827957 (q 485 814433 (q 495 989899 (q 505 9901 (q 515 407767 (q 535 682243 (q 545 146789 (q 555 990991 (q 565 460177 (q 585 991453 (q 595 697479 (q 605 446281 (q 615 699187 (q 635 496063 (q 645 875969 (q 655 129771 (q 665 518797 (q 685 270073 (q 695 676259 (q 705 35461 (q 715 993007 (q 735 707483 (q 745 852349 (q 755 397351 (q 765 875817 (q 785 522293 (q 795 918239 (q 805 689441 (q 815 601227 (q 835 748503 (q 845 147929 (q 855 625731 (q 865 283237 (q 885 740113 (q 895 575419 (q 905 160221 (q 915 715847 (q 935 171123 (q 945 994709 (q 955 486911 (q 965 373057 (q 985 35533 (q 995 959799 qe))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def f5a_8 : QList := (q 1005 39801 (q 1015 408867 (q 1035 647343 (q 1045 784689 (q 1055 492891 (q 1065 657277 (q 1085 640553 (q 1095 543379 (q 1105 760181 (q 1115 632287 (q 1135 969163 (q 1145 69869 (q 1155 995671 (q 1165 527897 (q 1185 907173 (q 1195 958159 (q 1205 593361 (q 1215 218107 (q 1235 48583 (q 1245 562249 (q 1255 187251 (q 1265 256917 (q 1285 307393 (q 1295 996139 (q 1305 651341 (q 1315 878327 (q 1335 917603 (q 1345 133829 (q 1355 99631 (q 1365 996337 (q 1385 433213 (q 1395 609319 (q 1405 886121 (q 1415 204947 (q 1435 728223 (q 1445 816609 (q 1455 604811 (q 1465 778157 (q 1485 996633 (q 1495 909699 (q 1505 89701 (q 1515 669967 (q 1535 752443 (q 1545 802589 (q 1555 414791 (q 1565 514377 (q 1585 829653 (q 1595 169279 (q 1605 894081 (q 1615 625387 (q 1635 382263 (q 1645 443769 (q 1655 81571 (q 1665 996997 (q 1685 884273 (q 1695 820059 (q 1705 771261 (q 1715 303207 (q 1735 129683 (q 1745 252149 (q 1755 997151 (q 1765 898017 (q 1785 232493 (q 1795 454039 (q 1805 33241 (q 1815 815427 (q 1835 626703 (q 1845 899729 (q 1855 393531 (q 1865 769437 (q 1885 66313 (q 1895 823219 (q 1905 832021 (q 1915 154047 (q 1935 625323 (q 1945 218509 (q 1955 342711 (q 1965 43257 (q 1985 697733 (q 1995 839599 qe))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def f5b_2 : Q5List := (.cons 25 2 1 .nil)
def f5b_3 : Q5List := (.cons 75 2 666667 .nil)
def f5b_4 : Q5List := (.cons 125 3 1 .nil)
def f5b_5 : Q5List := (.cons 175 2 857143 .nil)
def f5b_6 : Q5List := (.cons 225 2 888889 (.cons 275 2 909091 .nil))
def f5b_7 : Q5List := (.cons 325 2 923077 (.cons 375 3 666667 (.cons 425 2 882353 (.cons 475 2 631579 (.cons 525 2 952381 (.cons 575 2 826087 (.cons 625 4 1 (.cons 675 2 962963 (.cons 725 2 862069 (.cons 775 2 483871 (.cons 825 2 969697 (.cons 875 3 857143 (.cons 925 2 972973 (.cons 975 2 974359 .nil))))))))))))))
def f5b_8 : Q5List := (.cons 1025 2 97561 (.cons 1075 2 627907 (.cons 1125 3 888889 (.cons 1175 2 106383 (.cons 1225 2 122449 (.cons 1275 2 627451 (.cons 1325 2 754717 (.cons 1375 3 909091 (.cons 1425 2 877193 (.cons 1475 2 220339 (.cons 1525 2 147541 (.cons 1575 2 984127 (.cons 1625 3 923077 (.cons 1675 2 119403 (.cons 1725 2 942029 (.cons 1775 2 971831 (.cons 1825 2 630137 (.cons 1875 4 666667 (.cons 1925 2 987013 (.cons 1975 2 721519 .nil))))))))))))))))))))
theorem chunks_ok_0 : coversChunk pred0 1 2 8 f0_0 = true ∧ coversChunk pred0 1 10 10 f0_1 = true ∧ coversChunk pred0 1 20 30 f0_2 = true ∧ coversChunk pred0 1 50 50 f0_3 = true ∧ coversChunk pred0 1 100 50 f0_4 = true ∧ coversChunk pred0 1 150 50 f0_5 = true ∧ coversChunk pred0 1 200 100 f0_6 = true ∧ coversChunk pred0 1 300 700 f0_7 = true ∧ coversChunk pred0 1 1000 1000 f0_8 = true := by decide +kernel
theorem chunks_ok_1 : coversChunk pred1 2 2 8 f1_0 = true ∧ coversChunk pred1 2 10 10 f1_1 = true ∧ coversChunk pred1 2 20 30 f1_2 = true ∧ coversChunk pred1 2 50 50 f1_3 = true ∧ coversChunk pred1 2 100 50 f1_4 = true ∧ coversChunk pred1 2 150 50 f1_5 = true ∧ coversChunk pred1 2 200 100 f1_6 = true ∧ coversChunk pred1 2 300 700 f1_7 = true ∧ coversChunk pred1 2 1000 1000 f1_8 = true := by decide +kernel
theorem chunks_ok_2 : coversChunk pred2 4 2 8 f2_0 = true ∧ coversChunk pred2 4 10 10 f2_1 = true ∧ coversChunk pred2 4 20 30 f2_2 = true ∧ coversChunk pred2 4 50 50 f2_3 = true ∧ coversChunk pred2 4 100 50 f2_4 = true ∧ coversChunk pred2 4 150 50 f2_5 = true ∧ coversChunk pred2 4 200 100 f2_6 = true ∧ coversChunk pred2 4 300 700 f2_7 = true ∧ coversChunk pred2 4 1000 1000 f2_8 = true := by decide +kernel
theorem chunks_ok_3 : coversChunk pred3 8 2 8 f3_0 = true ∧ coversChunk pred3 8 10 10 f3_1 = true ∧ coversChunk pred3 8 20 30 f3_2 = true ∧ coversChunk pred3 8 50 50 f3_3 = true ∧ coversChunk pred3 8 100 50 f3_4 = true ∧ coversChunk pred3 8 150 50 f3_5 = true ∧ coversChunk pred3 8 200 100 f3_6 = true ∧ coversChunk pred3 8 300 700 f3_7 = true ∧ coversChunk pred3 8 1000 1000 f3_8 = true := by decide +kernel
theorem chunks_ok_5a : coversChunk pred5a 5 2 8 f5a_0 = true ∧ coversChunk pred5a 5 10 10 f5a_1 = true ∧ coversChunk pred5a 5 20 30 f5a_2 = true ∧ coversChunk pred5a 5 50 50 f5a_3 = true ∧ coversChunk pred5a 5 100 50 f5a_4 = true ∧ coversChunk pred5a 5 150 50 f5a_5 = true ∧ coversChunk pred5a 5 200 100 f5a_6 = true ∧ coversChunk pred5a 5 300 700 f5a_7 = true ∧ coversChunk pred5a 5 1000 1000 f5a_8 = true := by decide +kernel
theorem chunks_ok_1_no2 : coversChunk pred1 2 3 7 f1_0_no2 = true := by decide +kernel
theorem chunks_ok_2_no4 : coversChunk pred2 4 5 5 f2_0_no4 = true := by decide +kernel
theorem chunks_ok_5b : coversChunk5 pred5b 20 30 f5b_2 = true ∧ coversChunk5 pred5b 50 50 f5b_3 = true ∧ coversChunk5 pred5b 100 50 f5b_4 = true ∧ coversChunk5 pred5b 150 50 f5b_5 = true ∧ coversChunk5 pred5b 200 100 f5b_6 = true ∧ coversChunk5 pred5b 300 700 f5b_7 = true ∧ coversChunk5 pred5b 1000 1000 f5b_8 = true := by decide +kernel

theorem evalQList_mul_right (step : ℕ → ℕ → ℕ) (c : ℕ) (L : QList) :
    evalQList (fun q inv => step q inv * c) L = evalQList step L * c := by
  induction L with
  | nil => simp [evalQList]
  | cons q inv rest ih => simp only [evalQList, ih, Nat.add_mul]
theorem evalQ5List_mul_right (step : ℕ → ℕ → ℕ → ℕ) (c : ℕ) (L : Q5List) :
    evalQ5List (fun q v5 inv => step q v5 inv * c) L = evalQ5List step L * c := by
  induction L with
  | nil => simp [evalQ5List]
  | cons q v5 inv rest ih => simp only [evalQ5List, ih, Nat.add_mul]
def evalFamUpTo (qIdx : ℕ) (c0 c1 c2 c3 c4 c5 c6 c7 c8 : QList) (e1 e2 e3 : QList → ℕ) : ℕ :=
  match qIdx with
  | 0 => e1 c0
  | 1 => e1 c0 + e2 c1
  | 2 => e1 c0 + e2 c1 + e2 c2
  | 3 => e1 c0 + e2 c1 + e2 c2 + e2 c3
  | 4 => e1 c0 + e2 c1 + e2 c2 + e2 c3 + e3 c4
  | 5 => e1 c0 + e2 c1 + e2 c2 + e2 c3 + e3 c4 + e3 c5 + e3 c6
  | 6 => e1 c0 + e2 c1 + e2 c2 + e2 c3 + e3 c4 + e3 c5 + e3 c6 + e3 c7
  | _ => e1 c0 + e2 c1 + e2 c2 + e2 c3 + e3 c4 + e3 c5 + e3 c6 + e3 c7 + e3 c8
def evalF5bUpTo (qIdx : ℕ) (e2 e3 : Q5List → ℕ) : ℕ :=
  match qIdx with
  | 0 => 0
  | 1 => 0
  | 2 => e2 f5b_2
  | 3 => e2 f5b_2 + e2 f5b_3
  | 4 => e2 f5b_2 + e2 f5b_3 + e3 f5b_4
  | 5 => e2 f5b_2 + e2 f5b_3 + e3 f5b_4 + e3 f5b_5 + e3 f5b_6
  | 6 => e2 f5b_2 + e2 f5b_3 + e3 f5b_4 + e3 f5b_5 + e3 f5b_6 + e3 f5b_7
  | _ => e2 f5b_2 + e2 f5b_3 + e3 f5b_4 + e3 f5b_5 + e3 f5b_6 + e3 f5b_7 + e3 f5b_8
def headBase (p t x w sp : ℕ) : ℕ :=
  let D := x + 3 + w
  match sp with
  | 0 => dpFast p * 729 * lpW w t
  | 1 => 8 * pow9 (D - 1)
  | 2 => 88 * pow9 (D - 2)
  | _ => 684 * pow9 (D - 3)
def evalHead (p t x w tcls qIdx sp : ℕ) : ℕ :=
  let base := headBase p t x w sp
  let tE1 := topE1 p (p * 10) (p * 10 + 9)
  let tE2 := topE2 (p * 100) (p * 100 + 99)
  let tE3 := topE3 (p * 1000) (p * 1000 + 999)
  let modW := pow10 w
  let s0 := evalFamUpTo qIdx f0_0 f0_1 f0_2 f0_3 f0_4 f0_5 f0_6 f0_7 f0_8
    (evalQList (stepWithBot (fun _ inv => bot0F w modW t inv) tE1))
    (evalQList (stepWithBot (fun _ inv => bot0F w modW t inv) tE2))
    (evalQList (stepWithBot (fun _ inv => bot0F w modW t inv) tE3))
  match tcls with
  | 0 => base + s0
  | 5 =>
    let pow1 := pow10 (w - 1)
    let s5a := match Nat.beq (t % 5) 0 with
      | false => 0
      | true =>
        let m5 := 2 * pow1; let t5 := t / 5
        evalFamUpTo qIdx f5a_0 f5a_1 f5a_2 f5a_3 f5a_4 f5a_5 f5a_6 f5a_7 f5a_8
          (evalQList (stepWithBot (fun _ inv => bot5aF w pow1 m5 t5 inv) tE1))
          (evalQList (stepWithBot (fun _ inv => bot5aF w pow1 m5 t5 inv) tE2))
          (evalQList (stepWithBot (fun _ inv => bot5aF w pow1 m5 t5 inv) tE3))
    let s5b := evalF5bUpTo qIdx (evalQ5List (step5b w t tE2)) (evalQ5List (step5b w t tE3))
    base + s0 + s5a + s5b
  | _ =>
    let pow1 := pow10 (w - 1)
    let s1 := match Nat.beq (t % 2) 0 with
      | false => 0
      | true =>
        let m1 := 5 * pow1; let t2 := t / 2
        evalFamUpTo qIdx (if Nat.ble 2 sp then f1_0_no2 else f1_0) f1_1 f1_2 f1_3 f1_4 f1_5 f1_6 f1_7 f1_8
          (evalQList (stepWithBot (fun _ inv => bot1F w pow1 m1 t2 inv) tE1))
          (evalQList (stepWithBot (fun _ inv => bot1F w pow1 m1 t2 inv) tE2))
          (evalQList (stepWithBot (fun _ inv => bot1F w pow1 m1 t2 inv) tE3))
    match tcls with
    | 1 => base + s0 + s1
    | _ =>
      let ok2 := match w with | 1 => Nat.beq (t % 2) 0 | _ => Nat.beq (t % 4) 0
      let s2 := match ok2 with
        | false => 0
        | true =>
          let pow2 := pow10 (w - 2); let m2 := 25 * pow2; let t2 := t / 2; let t4 := t / 4
          evalFamUpTo qIdx (if Nat.beq sp 3 then f2_0_no4 else f2_0) f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8
            (evalQList (stepWithBot (fun _ inv => bot2F w pow2 m2 t2 t4 inv) tE1))
            (evalQList (stepWithBot (fun _ inv => bot2F w pow2 m2 t2 t4 inv) tE2))
            (evalQList (stepWithBot (fun _ inv => bot2F w pow2 m2 t2 t4 inv) tE3))
      match tcls with
      | 2 => base + s0 + s1 + s2
      | _ =>
        let ok3 := match w with | 1 => Nat.beq (t % 2) 0 | 2 => Nat.beq (t % 4) 0 | _ => Nat.beq (t % 8) 0
        let s3 := match ok3 with
          | false => 0
          | true =>
            let pow3 := pow10 (w - 3); let m3 := 125 * pow3; let t2 := t / 2; let t4 := t / 4; let t8 := t / 8
            evalFamUpTo qIdx f3_0 f3_1 f3_2 f3_3 f3_4 f3_5 f3_6 f3_7 f3_8
              (evalQList (stepWithBot (fun _ inv => bot3F w pow3 m3 t2 t4 t8 inv) tE1))
              (evalQList (stepWithBot (fun _ inv => bot3F w pow3 m3 t2 t4 t8 inv) tE2))
              (evalQList (stepWithBot (fun _ inv => bot3F w pow3 m3 t2 t4 t8 inv) tE3))
        base + s0 + s1 + s2 + s3
theorem sum_chunks_bound {pred : ℕ → Bool} {g : ℕ}
    {f : ℕ → ℕ} {st1 st2 st3 : ℕ → ℕ → ℕ} {C : ℕ}
    {lo0 : ℕ} {c0 c1 c2 c3 c4 c5 c6 c7 c8 : QList}
    (hlo0 : 2 ≤ lo0 ∧ lo0 ≤ 10)
    (hc0 : coversChunk pred g lo0 (10 - lo0) c0 = true)
    (hc1 : coversChunk pred g 10 10 c1 = true)
    (hc2 : coversChunk pred g 20 30 c2 = true)
    (hc3 : coversChunk pred g 50 50 c3 = true)
    (hc4 : coversChunk pred g 100 50 c4 = true)
    (hc5 : coversChunk pred g 150 50 c5 = true)
    (hc6 : coversChunk pred g 200 100 c6 = true)
    (hc7 : coversChunk pred g 300 700 c7 = true)
    (hc8 : coversChunk pred g 1000 1000 c8 = true)
    (h1 : ∀ q inv, 2 ≤ q → q < 10 → pred q = true → ((q / g) * inv) % 1000000 = 1 → f q ≤ st1 q inv * C)
    (h2 : ∀ q inv, 10 ≤ q → q < 100 → pred q = true → ((q / g) * inv) % 1000000 = 1 → f q ≤ st2 q inv * C)
    (h3 : ∀ q inv, 100 ≤ q → q < 2000 → pred q = true → ((q / g) * inv) % 1000000 = 1 → f q ≤ st3 q inv * C)
    {B : Finset ℕ} (hBpred : ∀ q ∈ B, pred q = true)
    {qIdx : ℕ} (hqIdx : qIdx ≤ 7) :
    ∑ q ∈ B with lo0 ≤ q ∧ q < qCutoff qIdx, f q ≤
      evalFamUpTo qIdx c0 c1 c2 c3 c4 c5 c6 c7 c8 (evalQList st1) (evalQList st2) (evalQList st3) * C := by
  have mk (lo len hi : ℕ) (hlen : lo + len = hi) (L : QList) (st : ℕ → ℕ → ℕ) (hc : coversChunk pred g lo len L = true)
      (hs : ∀ q inv, lo ≤ q → q < hi → pred q = true → ((q / g) * inv) % 1000000 = 1 → f q ≤ st q inv * C) :
      ∑ q ∈ B with lo ≤ q ∧ q < hi, f q ≤ evalQList st L * C := by
    rw [← evalQList_mul_right]
    exact sum_le_evalQList hc (fun q inv ha hb hp hinv => hs q inv ha (by omega) hp hinv)
      (fun q hq => ⟨(mem_filter.mp hq).2.1, by have := (mem_filter.mp hq).2.2; omega, hBpred q (mem_filter.mp hq).1⟩)
  have b0 := mk lo0 (10 - lo0) 10 (by omega) c0 st1 hc0 (fun q inv ha hb hp hi => h1 q inv (by omega) (by omega) hp hi)
  have b1 := mk 10 10 20 rfl c1 st2 hc1 (fun q inv ha hb hp hi => h2 q inv (by omega) (by omega) hp hi)
  have b2 := mk 20 30 50 rfl c2 st2 hc2 (fun q inv ha hb hp hi => h2 q inv (by omega) (by omega) hp hi)
  have b3 := mk 50 50 100 rfl c3 st2 hc3 (fun q inv ha hb hp hi => h2 q inv (by omega) (by omega) hp hi)
  have b4 := mk 100 50 150 rfl c4 st3 hc4 (fun q inv ha hb hp hi => h3 q inv (by omega) (by omega) hp hi)
  have b5 := mk 150 50 200 rfl c5 st3 hc5 (fun q inv ha hb hp hi => h3 q inv (by omega) (by omega) hp hi)
  have b6 := mk 200 100 300 rfl c6 st3 hc6 (fun q inv ha hb hp hi => h3 q inv (by omega) (by omega) hp hi)
  have b7 := mk 300 700 1000 rfl c7 st3 hc7 (fun q inv ha hb hp hi => h3 q inv (by omega) (by omega) hp hi)
  have b8 := mk 1000 1000 2000 rfl c8 st3 hc8 (fun q inv ha hb hp hi => h3 q inv (by omega) (by omega) hp hi)
  interval_cases qIdx <;> simp only [qCutoff, evalFamUpTo]
  · exact b0
  · rw [sum_Ico_split (mid := 10) (by omega) (by omega), Nat.add_mul]; omega
  · rw [sum_Ico_split (mid := 20) (by omega) (by omega), sum_Ico_split (mid := 10) (by omega) (by omega)]; simp only [Nat.add_mul]; omega
  · rw [sum_Ico_split (mid := 50) (by omega) (by omega), sum_Ico_split (mid := 20) (by omega) (by omega),
        sum_Ico_split (mid := 10) (by omega) (by omega)]; simp only [Nat.add_mul]; omega
  · rw [sum_Ico_split (mid := 100) (by omega) (by omega), sum_Ico_split (mid := 50) (by omega) (by omega),
        sum_Ico_split (mid := 20) (by omega) (by omega), sum_Ico_split (mid := 10) (by omega) (by omega)]; simp only [Nat.add_mul]; omega
  · rw [sum_Ico_split (mid := 200) (by omega) (by omega), sum_Ico_split (mid := 150) (by omega) (by omega),
        sum_Ico_split (mid := 100) (by omega) (by omega), sum_Ico_split (mid := 50) (by omega) (by omega),
        sum_Ico_split (mid := 20) (by omega) (by omega), sum_Ico_split (mid := 10) (by omega) (by omega)]; simp only [Nat.add_mul]; omega
  · rw [sum_Ico_split (mid := 300) (by omega) (by omega), sum_Ico_split (mid := 200) (by omega) (by omega),
        sum_Ico_split (mid := 150) (by omega) (by omega), sum_Ico_split (mid := 100) (by omega) (by omega),
        sum_Ico_split (mid := 50) (by omega) (by omega), sum_Ico_split (mid := 20) (by omega) (by omega),
        sum_Ico_split (mid := 10) (by omega) (by omega)]; simp only [Nat.add_mul]; omega
  · rw [sum_Ico_split (mid := 1000) (by omega) (by omega), sum_Ico_split (mid := 300) (by omega) (by omega),
        sum_Ico_split (mid := 200) (by omega) (by omega), sum_Ico_split (mid := 150) (by omega) (by omega),
        sum_Ico_split (mid := 100) (by omega) (by omega), sum_Ico_split (mid := 50) (by omega) (by omega),
        sum_Ico_split (mid := 20) (by omega) (by omega), sum_Ico_split (mid := 10) (by omega) (by omega)]; simp only [Nat.add_mul]; omega
theorem sum_chunks5_bound {f : ℕ → ℕ} {st2 st3 : ℕ → ℕ → ℕ → ℕ} {C : ℕ}
    (h2 : ∀ q v5 inv, 20 ≤ q → q < 100 → pred5b q = true → 5^v5 ∣ q → ((q / 5^v5) * inv) % 1000000 = 1 → f q ≤ st2 q v5 inv * C)
    (h3 : ∀ q v5 inv, 100 ≤ q → q < 2000 → pred5b q = true → 5^v5 ∣ q → ((q / 5^v5) * inv) % 1000000 = 1 → f q ≤ st3 q v5 inv * C)
    {B : Finset ℕ} (hBpred : ∀ q ∈ B, pred5b q = true)
    {qIdx : ℕ} (hqIdx : qIdx ≤ 7) :
    ∑ q ∈ B with 2 ≤ q ∧ q < qCutoff qIdx, f q ≤
      evalF5bUpTo qIdx (evalQ5List st2) (evalQ5List st3) * C := by
  have hlt20 : ∀ q ∈ B, 20 ≤ q := fun q hq => by
    have ⟨h1, h2⟩ := (pred5b_iff q).mp (hBpred q hq); omega
  have mk (lo len hi : ℕ) (hlen : lo + len = hi) (L : Q5List) (st : ℕ → ℕ → ℕ → ℕ) (hc : coversChunk5 pred5b lo len L = true)
      (hs : ∀ q v5 inv, lo ≤ q → q < hi → pred5b q = true → 5^v5 ∣ q → ((q / 5^v5) * inv) % 1000000 = 1 → f q ≤ st q v5 inv * C) :
      ∑ q ∈ B with lo ≤ q ∧ q < hi, f q ≤ evalQ5List st L * C := by
    rw [← evalQ5List_mul_right]
    exact sum_le_evalQ5List hc (fun q v5 inv ha hb hp h5 hinv => hs q v5 inv ha (by omega) hp h5 hinv)
      (fun q hq => ⟨(mem_filter.mp hq).2.1, by have := (mem_filter.mp hq).2.2; omega, hBpred q (mem_filter.mp hq).1⟩)
  have b2 := mk 20 30 50 rfl f5b_2 st2 chunks_ok_5b.1 (fun q v5 inv ha hb hp h5 hi => h2 q v5 inv (by omega) (by omega) hp h5 hi)
  have b3 := mk 50 50 100 rfl f5b_3 st2 chunks_ok_5b.2.1 (fun q v5 inv ha hb hp h5 hi => h2 q v5 inv (by omega) (by omega) hp h5 hi)
  have b4 := mk 100 50 150 rfl f5b_4 st3 chunks_ok_5b.2.2.1 (fun q v5 inv ha hb hp h5 hi => h3 q v5 inv (by omega) (by omega) hp h5 hi)
  have b5 := mk 150 50 200 rfl f5b_5 st3 chunks_ok_5b.2.2.2.1 (fun q v5 inv ha hb hp h5 hi => h3 q v5 inv (by omega) (by omega) hp h5 hi)
  have b6 := mk 200 100 300 rfl f5b_6 st3 chunks_ok_5b.2.2.2.2.1 (fun q v5 inv ha hb hp h5 hi => h3 q v5 inv (by omega) (by omega) hp h5 hi)
  have b7 := mk 300 700 1000 rfl f5b_7 st3 chunks_ok_5b.2.2.2.2.2.1 (fun q v5 inv ha hb hp h5 hi => h3 q v5 inv (by omega) (by omega) hp h5 hi)
  have b8 := mk 1000 1000 2000 rfl f5b_8 st3 chunks_ok_5b.2.2.2.2.2.2 (fun q v5 inv ha hb hp h5 hi => h3 q v5 inv (by omega) (by omega) hp h5 hi)
  have hzero : ∑ q ∈ B with 2 ≤ q ∧ q < 20, f q = 0 := by
    apply sum_eq_zero; intro q hq; have := hlt20 q (mem_filter.mp hq).1; have := (mem_filter.mp hq).2.2; omega
  interval_cases qIdx <;> simp only [qCutoff, evalF5bUpTo]
  · simp only [zero_mul]; apply Nat.le_of_eq; apply sum_eq_zero
    intro q hq; have := hlt20 q (mem_filter.mp hq).1; have := (mem_filter.mp hq).2.2; omega
  · rw [hzero]; simp
  · rw [sum_Ico_split (mid := 20) (by omega) (by omega), hzero, zero_add]; exact b2
  · rw [sum_Ico_split (mid := 50) (by omega) (by omega), sum_Ico_split (mid := 20) (by omega) (by omega), hzero]; simp only [Nat.add_mul]; omega
  · rw [sum_Ico_split (mid := 100) (by omega) (by omega), sum_Ico_split (mid := 50) (by omega) (by omega),
        sum_Ico_split (mid := 20) (by omega) (by omega), hzero]; simp only [Nat.add_mul]; omega
  · rw [sum_Ico_split (mid := 200) (by omega) (by omega), sum_Ico_split (mid := 150) (by omega) (by omega),
        sum_Ico_split (mid := 100) (by omega) (by omega), sum_Ico_split (mid := 50) (by omega) (by omega),
        sum_Ico_split (mid := 20) (by omega) (by omega), hzero]; simp only [Nat.add_mul]; omega
  · rw [sum_Ico_split (mid := 300) (by omega) (by omega), sum_Ico_split (mid := 200) (by omega) (by omega),
        sum_Ico_split (mid := 150) (by omega) (by omega), sum_Ico_split (mid := 100) (by omega) (by omega),
        sum_Ico_split (mid := 50) (by omega) (by omega), sum_Ico_split (mid := 20) (by omega) (by omega), hzero]; simp only [Nat.add_mul]; omega
  · rw [sum_Ico_split (mid := 1000) (by omega) (by omega), sum_Ico_split (mid := 300) (by omega) (by omega),
        sum_Ico_split (mid := 200) (by omega) (by omega), sum_Ico_split (mid := 150) (by omega) (by omega),
        sum_Ico_split (mid := 100) (by omega) (by omega), sum_Ico_split (mid := 50) (by omega) (by omega),
        sum_Ico_split (mid := 20) (by omega) (by omega), hzero]; simp only [Nat.add_mul]; omega
theorem stepWithBot_le {K n x w q inv : ℕ} {botFn : ℕ → ℕ → ℕ} {topFn : ℕ → ℕ}
    (hterm : digitProd (n / q) * 9^(x + 3 + w) ≤ (topFn q * botFn q inv) * 9^K) :
    digitProd (n / q) * 9^(x + 3 + w) ≤ stepWithBot botFn topFn q inv * 9^K := by
  unfold stepWithBot
  cases hb : botFn q inv with
  | zero => rw [hb] at hterm; simpa using hterm
  | succ b => rw [hb] at hterm; simpa [Nat.mul_comm] using hterm
theorem step5b_le {K n x w q t v5 inv : ℕ} {topFn : ℕ → ℕ}
    (hw6 : w ≤ 6) (hq : q ∣ n) (ht : n % 10^w = t) (h5q : 5^v5 ∣ q)
    (hinv : ((q / 5^v5) * inv) % 1000000 = 1)
    (hterm : ∀ wp bot, wp ≤ w → lowProduct wp (n / q) ≤ bot →
      digitProd (n / q) * 9^(x + 3 + w) ≤ (topFn q * bot * 9^(w - wp)) * 9^K) :
    digitProd (n / q) * 9^(x + 3 + w) ≤ step5b w t topFn q v5 inv * 9^K := by
  have hb := bot5b_sound hw6 hq ht h5q hinv
  have hmin : minNat v5 w = min v5 w := by
    unfold minNat; cases h : Nat.ble v5 w <;> dsimp only
    · have : ¬ v5 ≤ w := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; cases h
      omega
    · have := Nat.le_of_ble_eq_true h; omega
  have hmod0 : t % 5^(minNat v5 w) = 0 := by rw [hmin]; exact Nat.mod_eq_zero_of_dvd hb.1
  unfold step5b; dsimp only
  rw [hmod0, beq_self]
  cases hle : Nat.ble v5 w
  · have h1 := hterm 0 1 (Nat.zero_le w) (by simp [lowProduct])
    simpa [pow9_eq] using h1
  · have hvw : v5 ≤ w := Nat.le_of_ble_eq_true hle
    have hbot := hb.2 hvw
    have hsub : w - (w - v5) = v5 := by omega
    have h1 := hterm (w - v5) (lpW (w - v5) (((t / 5^(minNat v5 w)) * inv) % pow10 (w - v5)))
      (by omega) (by rw [hmin, Nat.min_eq_left hvw, pow10_eq]; exact hbot)
    rw [hsub, ← pow9_eq v5] at h1
    cases hlp : lpW (w - v5) (((t / 5^(minNat v5 w)) * inv) % pow10 (w - v5)) with
    | zero => rw [hlp] at h1; simpa using h1
    | succ b => rw [hlp] at h1; simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h1
def SpoiledOK (K n p t x w sp : ℕ) : Prop :=
  match sp with
  | 0 => True
  | 1 => 2 ≤ x ∧ 2 ≤ w ∧ n < 10^K - 4 ∧ p = 10^x - 1 ∧ t = 10^w - 1
  | 2 => 2 ≤ x ∧ 2 ≤ w ∧ n < 10^K - 4 ∧ p = 10^x - 1 ∧ t = 10^w - 2
  | _ => 2 ≤ x ∧ 3 ≤ w ∧ n < 10^K - 4 ∧ p = 10^x - 1 ∧ t = 10^w - 4
def getSpoiled (allowSpoiled : Bool) (p t x w : ℕ) : ℕ :=
  if !allowSpoiled then 0
  else if 2 ≤ x ∧ 2 ≤ w ∧ p = pow10 x - 1 then
    if t = pow10 w - 1 then 1
    else if t = pow10 w - 2 then 2
    else if 3 ≤ w ∧ t = pow10 w - 4 then 3
    else 0
  else 0
theorem getSpoiled_ok {K n p t x w : ℕ} {allow : Bool} (hlt : allow = true → n < 10^K - 4) :
    SpoiledOK K n p t x w (getSpoiled allow p t x w) ∧ getSpoiled allow p t x w ≤ 3 := by
  unfold getSpoiled
  cases allow
  · simp [SpoiledOK]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h1 h2 h3 h4
    · rw [pow10_eq] at h1 h2; exact ⟨⟨h1.1, h1.2.1, hlt rfl, h1.2.2, h2⟩, by decide⟩
    · rw [pow10_eq] at h1 h3; exact ⟨⟨h1.1, h1.2.1, hlt rfl, h1.2.2, h3⟩, by decide⟩
    · rw [pow10_eq] at h1 h4; exact ⟨⟨h1.1, h4.1, hlt rfl, h1.2.2, h4.2⟩, by decide⟩
    · exact ⟨trivial, by decide⟩
    · exact ⟨trivial, by decide⟩
theorem evalHead_sound {K n p t x w tcls qIdx sp : ℕ}
    (hD : x + 3 + w ≤ K) (hx1 : 1 ≤ x) (hx6 : x ≤ 6) (hw1 : 1 ≤ w) (hw6 : w ≤ 6)
    (hqIdx : qIdx ≤ 7) (hp : p < 10^x) (hlo : p * 10^(K - x) ≤ n) (hhi : n < (p + 1) * 10^(K - x))
    (ht : n % 10^w = t) (_hn10 : ¬ 10 ∣ n) (hnpos : 0 < n) (hlong : 10^w ≤ n / 2000 + 1)
    (htcls : MatchesTreeCls n tcls) (hsp : SpoiledOK K n p t x w sp) (hsp3 : sp ≤ 3) :
    headNo16 n (qCutoff qIdx) * 9^(x + 3 + w) ≤ evalHead p t x w tcls qIdx sp * 9^K := by
  set Q := qCutoff qIdx
  have hQ2000 : Q ≤ 2000 := by dsimp [Q]; interval_cases qIdx <;> decide
  have h1ltQ : 1 < Q := by dsimp [Q]; interval_cases qIdx <;> decide
  have hlong_q : ∀ q, 1 ≤ q → q < Q → 10^w ≤ n / q + 1 := fun q hq1 hqQ =>
    hlong.trans (Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 1)
  set B := n.divisors.filter (fun q => q < Q ∧ ¬ 16 ∣ q)
  have hhead_eq : headNo16 n Q * 9^(x + 3 + w) = ∑ q ∈ B, digitProd (n / q) * 9^(x + 3 + w) := by
    unfold headNo16; rw [Finset.sum_mul]
  rw [hhead_eq]
  let isBase (q : ℕ) : Prop := q = 1 ∨ (2 ≤ sp ∧ q = 2) ∨ (sp = 3 ∧ q = 4)
  rw [← sum_filter_add_sum_filter_not B isBase]
  let termF (q : ℕ) : ℕ := digitProd (n / q) * 9^(x + 3 + w)
  have hBase : (∑ q ∈ B with isBase q, termF q) ≤ headBase p t x w sp * 9^K := by
    have hq1_bound : termF 1 ≤ (dpFast p * 729 * lpW w t) * 9^K := by
      have hp_lt : p < 10^20 := lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega))
      have hbot1 : lowProduct w (n / 1) ≤ lpW w t := by
        rw [Nat.div_one, lpW_eq, ← low_product_residue w n, ht]
      have h1 := term_bound_from_top_bot (E_max := 3) (e := 0) (q := 1) (wp := w) (top := dpFast p) hD (by decide) le_rfl
        hlo hhi le_rfl (hlong_q 1 le_rfl h1ltQ)
        (fun u hu1 hu2 => by
          have : u = p := by simp only [pow_zero, mul_one, Nat.div_one, Nat.add_sub_cancel] at hu1 hu2; omega
          rw [this, dpFast_eq hp_lt]) hbot1
      simpa [termF] using h1
    by_cases hsp0 : sp = 0
    · subst hsp0; unfold headBase; dsimp only
      have hsub : B.filter isBase ⊆ {1} := by intro q hq; simp only [mem_filter, isBase] at hq; simp; omega
      exact (sum_le_sum_of_subset hsub).trans (by simpa using hq1_bound)
    · by_cases hsp1 : sp = 1
      · subst hsp1; unfold headBase; dsimp only; obtain ⟨hx2, hw2, hlt4, hp9, ht9⟩ := hsp
        have hsub : B.filter isBase ⊆ {1} := by intro q hq; simp only [mem_filter, isBase] at hq; simp; omega
        rw [pow9_eq]; exact (sum_le_sum_of_subset hsub).trans (by simpa [termF] using spoiled_middle_1 (D := x + 3 + w) hx2 hw2 (by omega) (by omega) hlt4 (hp9 ▸ hlo) (ht.trans ht9))
      · by_cases hsp2 : sp = 2
        · subst hsp2; unfold headBase; dsimp only; obtain ⟨hx2, hw2, hlt4, hp9, ht9⟩ := hsp
          have hsub : B.filter isBase ⊆ {1, 2} := by intro q hq; simp only [mem_filter, isBase] at hq; simp; omega
          rw [pow9_eq]; refine (sum_le_sum_of_subset hsub).trans ?_; rw [sum_pair (by decide : (1:ℕ) ≠ 2)]
          simpa [termF, Nat.add_mul, pow9_eq] using spoiled_middle_2 (D := x + 3 + w) hx2 hw2 (by omega) (by omega) hlt4 (hp9 ▸ hlo) (ht.trans ht9)
        · have hsp3' : sp = 3 := by omega
          subst hsp3'; unfold headBase; dsimp only; obtain ⟨hx2, hw3, hlt4, hp9, ht9⟩ := hsp
          have hsub : B.filter isBase ⊆ {1, 2, 4} := by intro q hq; simp only [mem_filter, isBase] at hq; simp; omega
          rw [pow9_eq]; refine (sum_le_sum_of_subset hsub).trans ?_; rw [sum_insert (by decide), sum_pair (by decide)]
          simpa [termF, Nat.add_mul, add_assoc, pow9_eq] using spoiled_middle_3 (D := x + 3 + w) hx2 hw3 (by omega) (by omega) hlt4 (hp9 ▸ hlo) (ht.trans ht9)
  set Brem := B.filter (fun q => ¬ isBase q)
  have hBrem : ∀ q ∈ Brem, q ∣ n ∧ 2 ≤ q ∧ q < Q ∧ ¬ 16 ∣ q ∧ ¬ isBase q := by
    intro q hq
    have h1 := mem_filter.mp hq; have h2 := mem_filter.mp h1.1
    have hqn := Nat.dvd_of_mem_divisors h2.1; have hqpos := Nat.pos_of_dvd_of_pos hqn hnpos
    have hne1 : q ≠ 1 := fun heq => h1.2 (Or.inl heq)
    exact ⟨hqn, by omega, h2.2.1, h2.2.2, h1.2⟩
  let tE1 := topE1 p (p * 10) (p * 10 + 9)
  let tE2 := topE2 (p * 100) (p * 100 + 99)
  let tE3 := topE3 (p * 1000) (p * 1000 + 999)
  have mk_fam (pred : ℕ → Bool) (g lo0 : ℕ) (botFn : ℕ → ℕ → ℕ)
      (c0 c1 c2 c3 c4 c5 c6 c7 c8 : QList) (hlo0 : 2 ≤ lo0 ∧ lo0 ≤ 10)
      (hc0 : coversChunk pred g lo0 (10 - lo0) c0 = true)
      (hc1 : coversChunk pred g 10 10 c1 = true) (hc2 : coversChunk pred g 20 30 c2 = true)
      (hc3 : coversChunk pred g 50 50 c3 = true) (hc4 : coversChunk pred g 100 50 c4 = true)
      (hc5 : coversChunk pred g 150 50 c5 = true) (hc6 : coversChunk pred g 200 100 c6 = true)
      (hc7 : coversChunk pred g 300 700 c7 = true) (hc8 : coversChunk pred g 1000 1000 c8 = true)
      (hloB : ∀ q ∈ Brem.filter (fun q => pred q = true), lo0 ≤ q)
      (hbot : ∀ q inv, q ∈ Brem.filter (fun q => pred q = true) → ((q / g) * inv) % 1000000 = 1 →
        lowProduct w (n / q) ≤ botFn q inv) :
      ∑ q ∈ Brem with pred q = true, termF q ≤
        evalFamUpTo qIdx c0 c1 c2 c3 c4 c5 c6 c7 c8
          (evalQList (stepWithBot botFn tE1)) (evalQList (stepWithBot botFn tE2))
          (evalQList (stepWithBot botFn tE3)) * 9^K := by
    set BF := Brem.filter (fun q => pred q = true)
    have hfilt : ∑ q ∈ BF, termF q = ∑ q ∈ BF with lo0 ≤ q ∧ q < Q, termF q := by
      congr 1; ext q; simp only [mem_filter]
      exact ⟨fun h => ⟨h, hloB q h, (hBrem q (mem_filter.mp h).1).2.2.1⟩, fun h => h.1⟩
    let f' (q : ℕ) := if q ∈ BF then termF q else 0
    have hfeq : ∑ q ∈ BF with lo0 ≤ q ∧ q < Q, termF q = ∑ q ∈ BF with lo0 ≤ q ∧ q < Q, f' q :=
      sum_congr rfl (fun q hq => by simp [f', (mem_filter.mp hq).1])
    rw [hfilt, hfeq]
    refine sum_chunks_bound hlo0 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 ?_ ?_ ?_ (fun q hq => (mem_filter.mp hq).2) hqIdx
    · intro q inv ha _ _ hi; dsimp [f']; split_ifs with hm
      · exact stepWithBot_le (by simpa [tE1] using topE1_sound hD hx6 le_rfl hp hlo hhi ha (hlong_q q (by omega) (hBrem q (mem_filter.mp hm).1).2.2.1) (hbot q inv hm hi))
      · exact Nat.zero_le _
    · intro q inv ha _ _ hi; dsimp [f']; split_ifs with hm
      · exact stepWithBot_le (by simpa [tE2] using topE2_sound hD hx6 le_rfl hp hlo hhi ha (hlong_q q (by omega) (hBrem q (mem_filter.mp hm).1).2.2.1) (hbot q inv hm hi))
      · exact Nat.zero_le _
    · intro q inv ha _ _ hi; dsimp [f']; split_ifs with hm
      · exact stepWithBot_le (by simpa [tE3] using topE3_sound hD hx6 le_rfl hp hlo hhi ha (hlong_q q (by omega) (hBrem q (mem_filter.mp hm).1).2.2.1) (hbot q inv hm hi))
      · exact Nat.zero_le _
  have hF0 : ∑ q ∈ Brem with pred0 q = true, termF q ≤
      evalFamUpTo qIdx f0_0 f0_1 f0_2 f0_3 f0_4 f0_5 f0_6 f0_7 f0_8
        (evalQList (stepWithBot (fun _ inv => bot0F w (pow10 w) t inv) tE1))
        (evalQList (stepWithBot (fun _ inv => bot0F w (pow10 w) t inv) tE2))
        (evalQList (stepWithBot (fun _ inv => bot0F w (pow10 w) t inv) tE3)) * 9^K :=
    mk_fam pred0 1 2 _ f0_0 f0_1 f0_2 f0_3 f0_4 f0_5 f0_6 f0_7 f0_8 (by decide)
      chunks_ok_0.1 chunks_ok_0.2.1 chunks_ok_0.2.2.1 chunks_ok_0.2.2.2.1 chunks_ok_0.2.2.2.2.1
      chunks_ok_0.2.2.2.2.2.1 chunks_ok_0.2.2.2.2.2.2.1 chunks_ok_0.2.2.2.2.2.2.2.1 chunks_ok_0.2.2.2.2.2.2.2.2
      (fun q hq => (hBrem q (mem_filter.mp hq).1).2.1)
      (fun q inv hq hinv => by rw [Nat.div_one] at hinv; unfold bot0F; rw [pow10_eq]; exact bot0_sound hw6 (hBrem q (mem_filter.mp hq).1).1 ht hinv)
  have hF1 : ∑ q ∈ Brem with pred1 q = true, termF q ≤
      (match Nat.beq (t % 2) 0 with
       | false => 0
       | true =>
         evalFamUpTo qIdx (if Nat.ble 2 sp then f1_0_no2 else f1_0) f1_1 f1_2 f1_3 f1_4 f1_5 f1_6 f1_7 f1_8
           (evalQList (stepWithBot (fun _ inv => bot1F w (pow10 (w - 1)) (5 * pow10 (w - 1)) (t / 2) inv) tE1))
           (evalQList (stepWithBot (fun _ inv => bot1F w (pow10 (w - 1)) (5 * pow10 (w - 1)) (t / 2) inv) tE2))
           (evalQList (stepWithBot (fun _ inv => bot1F w (pow10 (w - 1)) (5 * pow10 (w - 1)) (t / 2) inv) tE3))) * 9^K := by
    have h2q : ∀ q ∈ Brem.filter (fun q => pred1 q = true), 2 ∣ q := fun q hq => by
      have ⟨h1, _⟩ := (pred1_iff q).mp (mem_filter.mp hq).2; exact ⟨q / 2, by omega⟩
    cases ht2 : Nat.beq (t % 2) 0
    · have htne := ne_of_beq_eq_false ht2
      have hzero : ∑ q ∈ Brem with pred1 q = true, termF q = 0 := by
        apply sum_eq_zero; intro q hq
        have h2n : 2 ∣ n := (h2q q hq).trans (hBrem q (mem_filter.mp hq).1).1
        have h2w : 2 ∣ 10^w := ⟨5 * 10^(w - 1), by (conv_lhs => rw [show w = (w - 1) + 1 by omega, pow_succ']); ring⟩
        have : 2 ∣ t := by rw [← ht]; exact (Nat.dvd_mod_iff h2w).mpr h2n
        omega
      rw [hzero]; simp
    · have hbot : ∀ q inv, q ∈ Brem.filter (fun q => pred1 q = true) → ((q / 2) * inv) % 1000000 = 1 →
          lowProduct w (n / q) ≤ bot1F w (pow10 (w - 1)) (5 * pow10 (w - 1)) (t / 2) inv := fun q inv hq hinv => by
        unfold bot1F; rw [pow10_eq]; exact (bot1_sound hw1 hw6 (hBrem q (mem_filter.mp hq).1).1 ht (h2q q hq) hinv).2
      cases hsp2 : Nat.ble 2 sp
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact mk_fam pred1 2 2 _ f1_0 f1_1 f1_2 f1_3 f1_4 f1_5 f1_6 f1_7 f1_8 (by decide)
          chunks_ok_1.1 chunks_ok_1.2.1 chunks_ok_1.2.2.1 chunks_ok_1.2.2.2.1 chunks_ok_1.2.2.2.2.1
          chunks_ok_1.2.2.2.2.2.1 chunks_ok_1.2.2.2.2.2.2.1 chunks_ok_1.2.2.2.2.2.2.2.1 chunks_ok_1.2.2.2.2.2.2.2.2
          (fun q hq => (hBrem q (mem_filter.mp hq).1).2.1) hbot
      · simp only [↓reduceIte]
        have hge2 : 2 ≤ sp := Nat.le_of_ble_eq_true hsp2
        exact mk_fam pred1 2 3 _ f1_0_no2 f1_1 f1_2 f1_3 f1_4 f1_5 f1_6 f1_7 f1_8 (by decide)
          chunks_ok_1_no2 chunks_ok_1.2.1 chunks_ok_1.2.2.1 chunks_ok_1.2.2.2.1 chunks_ok_1.2.2.2.2.1
          chunks_ok_1.2.2.2.2.2.1 chunks_ok_1.2.2.2.2.2.2.1 chunks_ok_1.2.2.2.2.2.2.2.1 chunks_ok_1.2.2.2.2.2.2.2.2
          (fun q hq => by have hb := hBrem q (mem_filter.mp hq).1; have : q ≠ 2 := fun h => hb.2.2.2.2 (Or.inr (Or.inl ⟨hge2, h⟩)); omega) hbot
  have hF2 : ∑ q ∈ Brem with pred2 q = true, termF q ≤
      (match (match w with | 1 => Nat.beq (t % 2) 0 | _ => Nat.beq (t % 4) 0) with
       | false => 0
       | true =>
         evalFamUpTo qIdx (if Nat.beq sp 3 then f2_0_no4 else f2_0) f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8
           (evalQList (stepWithBot (fun _ inv => bot2F w (pow10 (w - 2)) (25 * pow10 (w - 2)) (t / 2) (t / 4) inv) tE1))
           (evalQList (stepWithBot (fun _ inv => bot2F w (pow10 (w - 2)) (25 * pow10 (w - 2)) (t / 2) (t / 4) inv) tE2))
           (evalQList (stepWithBot (fun _ inv => bot2F w (pow10 (w - 2)) (25 * pow10 (w - 2)) (t / 2) (t / 4) inv) tE3))) * 9^K := by
    have h4q : ∀ q ∈ Brem.filter (fun q => pred2 q = true), 4 ∣ q := fun q hq => by
      have ⟨h1, _⟩ := (pred2_iff q).mp (mem_filter.mp hq).2; exact ⟨q / 4, by omega⟩
    have hbot : ∀ q inv, q ∈ Brem.filter (fun q => pred2 q = true) → ((q / 4) * inv) % 1000000 = 1 →
        lowProduct w (n / q) ≤ bot2F w (pow10 (w - 2)) (25 * pow10 (w - 2)) (t / 2) (t / 4) inv := fun q inv hq hinv => by
      unfold bot2F; match w with
      | 1 => exact (bot2_w1_sound (hBrem q (mem_filter.mp hq).1).1 (by simpa using ht) (h4q q hq) hinv).2
      | w' + 2 => rw [pow10_eq]; exact (bot2_sound (by omega) hw6 (hBrem q (mem_filter.mp hq).1).1 ht (h4q q hq) hinv).2
    cases hok : (match w with | 1 => Nat.beq (t % 2) 0 | _ => Nat.beq (t % 4) 0)
    · have hzero : ∑ q ∈ Brem with pred2 q = true, termF q = 0 := by
        apply sum_eq_zero; intro q hq
        have h4n : 4 ∣ n := (h4q q hq).trans (hBrem q (mem_filter.mp hq).1).1
        match w with
        | 1 =>
          simp only [pow_one] at ht hok
          have : t % 2 = 0 := Nat.mod_eq_zero_of_dvd (by rw [← ht]; exact (Nat.dvd_mod_iff (by decide : 2 ∣ 10)).mpr (dvd_trans (by decide) h4n))
          rw [this] at hok; cases hok
        | w' + 2 =>
          have h4w : 4 ∣ 10^(w' + 2) := ⟨25 * 10^w', by rw [pow_add]; ring⟩
          have : t % 4 = 0 := Nat.mod_eq_zero_of_dvd (by rw [← ht]; exact (Nat.dvd_mod_iff h4w).mpr h4n)
          rw [this] at hok; cases hok
      rw [hzero]; simp
    · cases hsp3b : Nat.beq sp 3
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact mk_fam pred2 4 2 _ f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 (by decide)
          chunks_ok_2.1 chunks_ok_2.2.1 chunks_ok_2.2.2.1 chunks_ok_2.2.2.2.1 chunks_ok_2.2.2.2.2.1
          chunks_ok_2.2.2.2.2.2.1 chunks_ok_2.2.2.2.2.2.2.1 chunks_ok_2.2.2.2.2.2.2.2.1 chunks_ok_2.2.2.2.2.2.2.2.2
          (fun q hq => (hBrem q (mem_filter.mp hq).1).2.1) hbot
      · simp only [↓reduceIte]
        have heq3 : sp = 3 := Nat.eq_of_beq_eq_true hsp3b
        exact mk_fam pred2 4 5 _ f2_0_no4 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 (by decide)
          chunks_ok_2_no4 chunks_ok_2.2.1 chunks_ok_2.2.2.1 chunks_ok_2.2.2.2.1 chunks_ok_2.2.2.2.2.1
          chunks_ok_2.2.2.2.2.2.1 chunks_ok_2.2.2.2.2.2.2.1 chunks_ok_2.2.2.2.2.2.2.2.1 chunks_ok_2.2.2.2.2.2.2.2.2
          (fun q hq => by have hb := hBrem q (mem_filter.mp hq).1; have h4 := h4q q hq; have : q ≠ 4 := fun h => hb.2.2.2.2 (Or.inr (Or.inr ⟨heq3, h⟩)); omega) hbot
  have hF3 : ∑ q ∈ Brem with pred3 q = true, termF q ≤
      (match (match w with | 1 => Nat.beq (t % 2) 0 | 2 => Nat.beq (t % 4) 0 | _ => Nat.beq (t % 8) 0) with
       | false => 0
       | true =>
         evalFamUpTo qIdx f3_0 f3_1 f3_2 f3_3 f3_4 f3_5 f3_6 f3_7 f3_8
           (evalQList (stepWithBot (fun _ inv => bot3F w (pow10 (w - 3)) (125 * pow10 (w - 3)) (t / 2) (t / 4) (t / 8) inv) tE1))
           (evalQList (stepWithBot (fun _ inv => bot3F w (pow10 (w - 3)) (125 * pow10 (w - 3)) (t / 2) (t / 4) (t / 8) inv) tE2))
           (evalQList (stepWithBot (fun _ inv => bot3F w (pow10 (w - 3)) (125 * pow10 (w - 3)) (t / 2) (t / 4) (t / 8) inv) tE3))) * 9^K := by
    have h8q : ∀ q ∈ Brem.filter (fun q => pred3 q = true), 8 ∣ q := fun q hq => by
      have ⟨h1, _⟩ := (pred3_iff q).mp (mem_filter.mp hq).2; exact ⟨q / 8, by omega⟩
    cases hok : (match w with | 1 => Nat.beq (t % 2) 0 | 2 => Nat.beq (t % 4) 0 | _ => Nat.beq (t % 8) 0)
    · have hzero : ∑ q ∈ Brem with pred3 q = true, termF q = 0 := by
        apply sum_eq_zero; intro q hq
        have h8n : 8 ∣ n := (h8q q hq).trans (hBrem q (mem_filter.mp hq).1).1
        match w with
        | 1 =>
          simp only [pow_one] at ht hok
          have : t % 2 = 0 := Nat.mod_eq_zero_of_dvd (by rw [← ht]; exact (Nat.dvd_mod_iff (by decide : 2 ∣ 10)).mpr (dvd_trans (by decide) h8n))
          rw [this] at hok; cases hok
        | 2 =>
          have : t % 4 = 0 := Nat.mod_eq_zero_of_dvd (by rw [← ht]; exact (Nat.dvd_mod_iff (by decide : 4 ∣ 10^2)).mpr (dvd_trans (by decide) h8n))
          rw [this] at hok; cases hok
        | w' + 3 =>
          have h8w : 8 ∣ 10^(w' + 3) := ⟨125 * 10^w', by rw [pow_add]; ring⟩
          have : t % 8 = 0 := Nat.mod_eq_zero_of_dvd (by rw [← ht]; exact (Nat.dvd_mod_iff h8w).mpr h8n)
          rw [this] at hok; cases hok
      rw [hzero]; simp
    · exact mk_fam pred3 8 2 _ f3_0 f3_1 f3_2 f3_3 f3_4 f3_5 f3_6 f3_7 f3_8 (by decide)
        chunks_ok_3.1 chunks_ok_3.2.1 chunks_ok_3.2.2.1 chunks_ok_3.2.2.2.1 chunks_ok_3.2.2.2.2.1
        chunks_ok_3.2.2.2.2.2.1 chunks_ok_3.2.2.2.2.2.2.1 chunks_ok_3.2.2.2.2.2.2.2.1 chunks_ok_3.2.2.2.2.2.2.2.2
        (fun q hq => (hBrem q (mem_filter.mp hq).1).2.1)
        (fun q inv hq hinv => by
          unfold bot3F; match w with
          | 1 => exact (bot3_w1_sound (hBrem q (mem_filter.mp hq).1).1 (by simpa using ht) (h8q q hq) hinv).2
          | 2 => exact (bot3_w2_sound (hBrem q (mem_filter.mp hq).1).1 (by simpa using ht) (h8q q hq) hinv).2
          | w' + 3 => rw [pow10_eq]; exact (bot3_sound (by omega) hw6 (hBrem q (mem_filter.mp hq).1).1 ht (h8q q hq) hinv).2)
  have hF5a : ∑ q ∈ Brem with pred5a q = true, termF q ≤
      (match Nat.beq (t % 5) 0 with
       | false => 0
       | true =>
         evalFamUpTo qIdx f5a_0 f5a_1 f5a_2 f5a_3 f5a_4 f5a_5 f5a_6 f5a_7 f5a_8
           (evalQList (stepWithBot (fun _ inv => bot5aF w (pow10 (w - 1)) (2 * pow10 (w - 1)) (t / 5) inv) tE1))
           (evalQList (stepWithBot (fun _ inv => bot5aF w (pow10 (w - 1)) (2 * pow10 (w - 1)) (t / 5) inv) tE2))
           (evalQList (stepWithBot (fun _ inv => bot5aF w (pow10 (w - 1)) (2 * pow10 (w - 1)) (t / 5) inv) tE3))) * 9^K := by
    have h5q : ∀ q ∈ Brem.filter (fun q => pred5a q = true), 5 ∣ q := fun q hq => by
      have ⟨_, h2, _⟩ := (pred5a_iff q).mp (mem_filter.mp hq).2; exact ⟨q / 5, by omega⟩
    cases ht5 : Nat.beq (t % 5) 0
    · have hzero : ∑ q ∈ Brem with pred5a q = true, termF q = 0 := by
        apply sum_eq_zero; intro q hq
        have h5n : 5 ∣ n := (h5q q hq).trans (hBrem q (mem_filter.mp hq).1).1
        have h5w : 5 ∣ 10^w := ⟨2 * 10^(w - 1), by (conv_lhs => rw [show w = (w - 1) + 1 by omega, pow_succ']); ring⟩
        have : t % 5 = 0 := Nat.mod_eq_zero_of_dvd (by rw [← ht]; exact (Nat.dvd_mod_iff h5w).mpr h5n)
        rw [this] at ht5; cases ht5
      rw [hzero]; simp
    · exact mk_fam pred5a 5 2 _ f5a_0 f5a_1 f5a_2 f5a_3 f5a_4 f5a_5 f5a_6 f5a_7 f5a_8 (by decide)
        chunks_ok_5a.1 chunks_ok_5a.2.1 chunks_ok_5a.2.2.1 chunks_ok_5a.2.2.2.1 chunks_ok_5a.2.2.2.2.1
        chunks_ok_5a.2.2.2.2.2.1 chunks_ok_5a.2.2.2.2.2.2.1 chunks_ok_5a.2.2.2.2.2.2.2.1 chunks_ok_5a.2.2.2.2.2.2.2.2
        (fun q hq => (hBrem q (mem_filter.mp hq).1).2.1)
        (fun q inv hq hinv => by unfold bot5aF; rw [pow10_eq]; exact (bot5a_sound hw1 hw6 (hBrem q (mem_filter.mp hq).1).1 ht (h5q q hq) hinv).2)
  have hF5b : ∑ q ∈ Brem with pred5b q = true, termF q ≤
      evalF5bUpTo qIdx (evalQ5List (step5b w t tE2)) (evalQ5List (step5b w t tE3)) * 9^K := by
    set BF := Brem.filter (fun q => pred5b q = true)
    have hfilt : ∑ q ∈ BF, termF q = ∑ q ∈ BF with 2 ≤ q ∧ q < Q, termF q := by
      congr 1; ext q; simp only [mem_filter]
      exact ⟨fun h => ⟨h, (hBrem q (mem_filter.mp h).1).2.1, (hBrem q (mem_filter.mp h).1).2.2.1⟩, fun h => h.1⟩
    let f' (q : ℕ) := if q ∈ BF then termF q else 0
    have hfeq : ∑ q ∈ BF with 2 ≤ q ∧ q < Q, termF q = ∑ q ∈ BF with 2 ≤ q ∧ q < Q, f' q :=
      sum_congr rfl (fun q hq => by simp [f', (mem_filter.mp hq).1])
    rw [hfilt, hfeq]
    exact sum_chunks5_bound
      (fun q v5 inv ha _ _ h5 hi => by
        simp only [f']; split_ifs with hm
        · exact step5b_le hw6 (hBrem q (mem_filter.mp hm).1).1 ht h5 hi (fun wp bot hwp hbot => topE2_sound hD hx6 hwp hp hlo hhi (by omega) (hlong_q q (by omega) (hBrem q (mem_filter.mp hm).1).2.2.1) hbot)
        · exact Nat.zero_le _)
      (fun q v5 inv ha _ _ h5 hi => by
        simp only [f']; split_ifs with hm
        · exact step5b_le hw6 (hBrem q (mem_filter.mp hm).1).1 ht h5 hi (fun wp bot hwp hbot => topE3_sound hD hx6 hwp hp hlo hhi ha (hlong_q q (by omega) (hBrem q (mem_filter.mp hm).1).2.2.1) hbot)
        · exact Nat.zero_le _)
      (fun q hq => (mem_filter.mp hq).2) hqIdx
  have hcov4 (hn5 : ¬ 5 ∣ n) : ∑ q ∈ Brem, termF q ≤
      (∑ q ∈ Brem with pred0 q = true, termF q) + (∑ q ∈ Brem with pred1 q = true, termF q) +
      (∑ q ∈ Brem with pred2 q = true, termF q) + ∑ q ∈ Brem with pred3 q = true, termF q := by
    simp only [sum_filter, ← sum_add_distrib]; apply sum_le_sum; intro q hq
    have ⟨hqn, _, _, hq16, _⟩ := hBrem q hq
    have hq5 : q % 5 ≠ 0 := fun h0 => hn5 ((Nat.dvd_of_mod_eq_zero h0).trans hqn)
    have hq16' : q % 16 ≠ 0 := fun h0 => hq16 (Nat.dvd_of_mod_eq_zero h0)
    by_cases h2 : q % 2 = 0
    · by_cases h4 : q % 4 = 0
      · by_cases h8 : q % 8 = 0
        · have : pred3 q = true := (pred3_iff q).mpr ⟨by omega, hq5⟩; simp [this]
        · have : pred2 q = true := (pred2_iff q).mpr ⟨by omega, hq5⟩; simp [this]; omega
      · have : pred1 q = true := (pred1_iff q).mpr ⟨by omega, hq5⟩; simp [this]; omega
    · have : pred0 q = true := (pred0_iff q).mpr ⟨h2, hq5⟩; simp [this]; omega
  have add2m (a b c k : ℕ) : a * k + (b * k + c * k) = (a + b + c) * k := by ring
  have add3m (a b c d k : ℕ) : a * k + (b * k + c * k + d * k) = (a + b + c + d) * k := by ring
  have add4m (a b c d e k : ℕ) : a * k + (b * k + c * k + d * k + e * k) = (a + b + c + d + e) * k := by ring
  match tcls with
  | 0 =>
    change _ ≤ (_ + _) * 9^K
    have hrem : ∑ q ∈ Brem, termF q = ∑ q ∈ Brem with pred0 q = true, termF q := by
      congr 1; ext q; simp only [mem_filter]
      refine ⟨fun h => ⟨h, (pred0_iff q).mpr ⟨?_, ?_⟩⟩, fun h => h.1⟩
      · exact fun h0 => htcls.1 ((Nat.dvd_of_mod_eq_zero h0).trans (hBrem q h).1)
      · exact fun h0 => htcls.2 ((Nat.dvd_of_mod_eq_zero h0).trans (hBrem q h).1)
    rw [hrem, Nat.add_mul]; exact Nat.add_le_add hBase hF0
  | 5 =>
    change _ ≤ (_ + _ + _ + _) * 9^K
    have hrem : ∑ q ∈ Brem, termF q ≤ (∑ q ∈ Brem with pred0 q = true, termF q) +
        (∑ q ∈ Brem with pred5a q = true, termF q) + ∑ q ∈ Brem with pred5b q = true, termF q := by
      simp only [sum_filter, ← sum_add_distrib]; apply sum_le_sum; intro q hq
      have hq2 : q % 2 ≠ 0 := fun h0 => htcls.2 ((Nat.dvd_of_mod_eq_zero h0).trans (hBrem q hq).1)
      by_cases h5 : q % 5 = 0
      · by_cases h25 : q % 25 = 0
        · have : pred5b q = true := (pred5b_iff q).mpr ⟨hq2, h25⟩; simp [this]
        · have : pred5a q = true := (pred5a_iff q).mpr ⟨hq2, h5, h25⟩; simp [this]; omega
      · have : pred0 q = true := (pred0_iff q).mpr ⟨hq2, h5⟩; simp [this]; omega
    exact (Nat.add_le_add hBase (hrem.trans (Nat.add_le_add (Nat.add_le_add hF0 hF5a) hF5b))).trans_eq (add3m _ _ _ _ _)
  | 1 =>
    change _ ≤ (_ + _ + _) * 9^K
    have hrem : ∑ q ∈ Brem, termF q ≤ (∑ q ∈ Brem with pred0 q = true, termF q) + ∑ q ∈ Brem with pred1 q = true, termF q := by
      simp only [sum_filter, ← sum_add_distrib]; apply sum_le_sum; intro q hq
      have hqn := (hBrem q hq).1
      have hq4 : q % 4 ≠ 0 := fun h0 => htcls.2.1 ((Nat.dvd_of_mod_eq_zero h0).trans hqn)
      have hq5 : q % 5 ≠ 0 := fun h0 => htcls.2.2 ((Nat.dvd_of_mod_eq_zero h0).trans hqn)
      by_cases h2 : q % 2 = 0
      · have : pred1 q = true := (pred1_iff q).mpr ⟨by omega, hq5⟩; simp [this]
      · have : pred0 q = true := (pred0_iff q).mpr ⟨h2, hq5⟩; simp [this]
    exact (Nat.add_le_add hBase (hrem.trans (Nat.add_le_add hF0 hF1))).trans_eq (add2m _ _ _ _)
  | 2 =>
    change _ ≤ (_ + _ + _ + _) * 9^K
    have hrem : ∑ q ∈ Brem, termF q ≤ (∑ q ∈ Brem with pred0 q = true, termF q) +
        (∑ q ∈ Brem with pred1 q = true, termF q) + ∑ q ∈ Brem with pred2 q = true, termF q := by
      simp only [sum_filter, ← sum_add_distrib]; apply sum_le_sum; intro q hq
      have hqn := (hBrem q hq).1
      have hq8 : q % 8 ≠ 0 := fun h0 => htcls.2.1 ((Nat.dvd_of_mod_eq_zero h0).trans hqn)
      have hq5 : q % 5 ≠ 0 := fun h0 => htcls.2.2 ((Nat.dvd_of_mod_eq_zero h0).trans hqn)
      by_cases h2 : q % 2 = 0
      · by_cases h4 : q % 4 = 0
        · have : pred2 q = true := (pred2_iff q).mpr ⟨by omega, hq5⟩; simp [this]
        · have : pred1 q = true := (pred1_iff q).mpr ⟨by omega, hq5⟩; simp [this]; omega
      · have : pred0 q = true := (pred0_iff q).mpr ⟨h2, hq5⟩; simp [this]; omega
    exact (Nat.add_le_add hBase (hrem.trans (Nat.add_le_add (Nat.add_le_add hF0 hF1) hF2))).trans_eq (add3m _ _ _ _ _)
  | 3 =>
    change _ ≤ (_ + _ + _ + _ + _) * 9^K
    have hrem := hcov4 htcls.2.2
    exact (Nat.add_le_add hBase (hrem.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hF0 hF1) hF2) hF3))).trans_eq (add4m _ _ _ _ _ _)
  | 4 =>
    change _ ≤ (_ + _ + _ + _ + _) * 9^K
    have hrem := hcov4 htcls.2
    exact (Nat.add_le_add hBase (hrem.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hF0 hF1) hF2) hF3))).trans_eq (add4m _ _ _ _ _ _)
  | _ + 6 =>
    change _ ≤ (_ + _ + _ + _ + _) * 9^K
    have hrem := hcov4 htcls.2
    exact (Nat.add_le_add hBase (hrem.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hF0 hF1) hF2) hF3))).trans_eq (add4m _ _ _ _ _ _)

def tailTree (f : ℕ → ℕ → ℕ) (P tcls qIdx : ℕ) : ℕ :=
  match tcls with
  | 0 => f 0 qIdx
  | 1 => f 1 qIdx
  | 2 => f 2 qIdx
  | 3 => f 3 qIdx
  | 4 => f 4 qIdx + P
  | 5 => f 5 qIdx
  | _ => maxNat (maxNat (f 1 qIdx) (f 2 qIdx)) (maxNat (f 3 qIdx) (f 4 qIdx + P))
theorem tail_le_tailTree {f : ℕ → ℕ → ℕ} {P tcls c qIdx : ℕ} (htcls : tcls ≤ 6)
    (hc : (tcls ≤ 5 → c = tcls) ∧ (tcls = 6 → c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4)) :
    f c qIdx + (if c = 4 then P else 0) ≤ tailTree f P tcls qIdx := by
  unfold tailTree
  interval_cases tcls
  · rw [hc.1 (by decide)]; simp
  · rw [hc.1 (by decide)]; simp
  · rw [hc.1 (by decide)]; simp
  · rw [hc.1 (by decide)]; simp
  · rw [hc.1 (by decide)]; simp
  · rw [hc.1 (by decide)]; simp
  · rcases hc.2 rfl with rfl | rfl | rfl | rfl
    · simpa using (le_maxNat_left _ _).trans (le_maxNat_left (maxNat (f 1 qIdx) (f 2 qIdx)) _)
    · simpa using (le_maxNat_right _ _).trans (le_maxNat_left (maxNat (f 1 qIdx) (f 2 qIdx)) _)
    · simpa using (le_maxNat_left _ _).trans (le_maxNat_right _ (maxNat (f 3 qIdx) (f 4 qIdx + P)))
    · simpa using (le_maxNat_right _ _).trans (le_maxNat_right _ (maxNat (f 3 qIdx) (f 4 qIdx + P)))
theorem getCls_le_six (t w : ℕ) : getCls t w ≤ 6 := by
  unfold getCls; split_ifs <;> decide
theorem qCutoff_le_10e15 {qIdx : ℕ} (hq : qIdx ≤ 10) : qCutoff qIdx ≤ 10^15 := by
  interval_cases qIdx <;> decide
theorem combine_head_tail_peel {K n tcls qIdx D headVal bud P : ℕ} {f : ℕ → ℕ → ℕ}
    (hnpos : 0 < n) (hq10 : qIdx ≤ 10) (htcls6 : tcls ≤ 6)
    (htcls : MatchesTreeCls n tcls)
    (hhead : headNo16 n (qCutoff qIdx) * 9^D ≤ headVal * 9^K)
    (hpeel16 : 16 ∣ n → 81000 * headSum (n / 16) (10^15) ≤ P * 9^K)
    (htail : ∀ c, c ≤ 5 → MatchesCls n c → 81000 * tailSum n (qCutoff qIdx) c ≤ f c qIdx * 9^K)
    (hineq : 81000 * headVal + tailTree f P tcls qIdx * pow9 D ≤ bud * pow9 D) :
    81000 * headSum n (10^15) ≤ bud * 9^K := by
  obtain ⟨c, hc5, hmc, hrel1, hrel2⟩ := exists_matchesCls_of_treeCls htcls
  have hsplit := headSum_le_headNo16_add_tailSum hnpos (qCutoff_le_10e15 hq10) hc5 hmc
  have ht := htail c hc5 hmc
  have htp : 81000 * tailSum n (qCutoff qIdx) c +
      81000 * (if c = 4 then headSum (n / 16) (10^15) else 0) ≤ tailTree f P tcls qIdx * 9^K := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ (tail_le_tailTree (f := f) (P := P) (qIdx := qIdx) htcls6 ⟨hrel1, hrel2⟩))
    rw [Nat.add_mul]
    refine Nat.add_le_add ht ?_
    by_cases hc4 : c = 4
    · subst hc4; simpa using hpeel16 hmc.1
    · simp [hc4]
  rw [pow9_eq] at hineq
  have htotal : (81000 * headSum n (10^15)) * 9^D ≤ (bud * 9^K) * 9^D := by
    calc (81000 * headSum n (10^15)) * 9^D
        ≤ 81000 * (headNo16 n (qCutoff qIdx) + tailSum n (qCutoff qIdx) c +
            if c = 4 then headSum (n / 16) (10^15) else 0) * 9^D :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsplit)
      _ = 81000 * (headNo16 n (qCutoff qIdx) * 9^D) +
          (81000 * tailSum n (qCutoff qIdx) c +
            81000 * (if c = 4 then headSum (n / 16) (10^15) else 0)) * 9^D := by ring
      _ ≤ 81000 * (headVal * 9^K) + (tailTree f P tcls qIdx * 9^K) * 9^D :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hhead) (Nat.mul_le_mul_right _ htp)
      _ = (81000 * headVal + tailTree f P tcls qIdx * 9^D) * 9^K := by ring
      _ ≤ (bud * 9^D) * 9^K := Nat.mul_le_mul_right _ hineq
      _ = (bud * 9^K) * 9^D := by ring
  exact Nat.le_of_mul_le_mul_right htotal (by positivity)
def headNo16Range (n lo hi : ℕ) : ℕ :=
  ∑ q ∈ n.divisors with lo ≤ q ∧ q < hi ∧ ¬ 16 ∣ q, digitProd (n / q)
theorem headNo16_split {n lo hi : ℕ} (hle : lo ≤ hi) :
    headNo16 n hi = headNo16 n lo + headNo16Range n lo hi := by
  unfold headNo16 headNo16Range
  simp only [sum_filter, ← sum_add_distrib]
  apply sum_congr rfl; intro q _
  by_cases h16 : 16 ∣ q <;> by_cases h1 : q < lo <;> by_cases h2 : q < hi
  · simp [h16]
  · simp [h16]
  · simp [h16]
  · simp [h16]
  · simp [h16, h1, h2, show ¬ lo ≤ q by omega]
  · exact absurd (h1.trans_le hle) h2
  · simp [h16, h1, h2, show lo ≤ q by omega]
  · simp [h16, h1, h2]
theorem block4_mul_right (g : ℕ) (step : ℕ → ℕ → ℕ) (c k : ℕ) :
    block4 g (fun q inv => step q inv * c) k = block4 g step k * c := by
  unfold block4; ring
theorem sumRange_mul_right (f : ℕ → ℕ) (c fuel k0 len : ℕ) :
    sumRange (fun k => f k * c) fuel k0 len = sumRange f fuel k0 len * c := by
  induction fuel generalizing k0 len with
  | zero =>
    match len with
    | 0 => simp [sumRange]
    | 1 => rfl
    | _ + 2 => simp [sumRange]
  | succ fuel ih =>
    match len with
    | 0 => simp [sumRange]
    | 1 => rfl
    | len' + 2 =>
      simp only [sumRange]
      rw [ih, ih, ← Nat.add_mul]
theorem big_range_g_bound {K n p x w g k0 len fuel : ℕ} {botF : ℕ → ℕ}
    (hD : x + 3 + w ≤ K) (hx6 : x ≤ 6) (hp : p < 10^x)
    (hlo : p * 10^(K - x) ≤ n) (hhi : n < (p + 1) * 10^(K - x))
    (hg : 0 < g) (hk0 : 200 ≤ g * (10 * k0)) (hf : len ≤ 2^fuel)
    (hlong : 10^w ≤ n / (g * (10 * (k0 + len))) + 1)
    {B : Finset ℕ}
    (hB : ∀ q ∈ B, g * (10 * k0) ≤ q ∧ q < g * (10 * (k0 + len)) ∧ g ∣ q ∧ (q / g) % 2 ≠ 0 ∧ (q / g) % 5 ≠ 0)
    (hbot : ∀ q inv, q ∈ B → ((q / g) * inv) % 1000000 = 1 → lowProduct w (n / q) ≤ botF inv) :
    (∑ q ∈ B, digitProd (n / q) * 9^(x + 3 + w)) ≤
      sumRange (block4 g (stepWithBot (fun _ inv => botF inv) (topE3 (p * 1000) (p * 1000 + 999)))) fuel k0 len * 9^K := by
  have hstep : ∀ q inv, q ∈ B → ((q / g) * inv) % 1000000 = 1 →
      digitProd (n / q) * 9^(x + 3 + w) ≤
        stepWithBot (fun _ inv => botF inv) (topE3 (p * 1000) (p * 1000 + 999)) q inv * 9^K := by
    intro q inv hq hinv
    have hBq := hB q hq
    have hq100 : 100 ≤ q := by omega
    have hlong_q : 10^w ≤ n / q + 1 :=
      hlong.trans (Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) 1)
    exact stepWithBot_le (by simpa using topE3_sound hD hx6 le_rfl hp hlo hhi hq100 hlong_q (hbot q inv hq hinv))
  have h1 := sum_block4_bound hg hB hstep hf
  have h2 : block4 g (fun q inv => stepWithBot (fun _ inv => botF inv) (topE3 (p * 1000) (p * 1000 + 999)) q inv * 9^K) =
      fun k => block4 g (stepWithBot (fun _ inv => botF inv) (topE3 (p * 1000) (p * 1000 + 999))) k * 9^K := by
    funext k; exact block4_mul_right _ _ _ _
  rw [h2, sumRange_mul_right] at h1
  exact h1
theorem big_range_split_tcls {K n Q tcls v0 v1 v2 v3 : ℕ}
    (htcls : MatchesTreeCls n tcls) (ht1 : 1 ≤ tcls) (ht4 : tcls ≤ 4) {C : ℕ}
    (h0 : ∑ q ∈ n.divisors with 2000 ≤ q ∧ q < Q ∧ ¬ 16 ∣ q ∧ pred0 q = true, digitProd (n / q) * C ≤ v0 * 9^K)
    (h1 : ∑ q ∈ n.divisors with 2000 ≤ q ∧ q < Q ∧ ¬ 16 ∣ q ∧ pred1 q = true, digitProd (n / q) * C ≤ v1 * 9^K)
    (h2 : 2 ≤ tcls → ∑ q ∈ n.divisors with 2000 ≤ q ∧ q < Q ∧ ¬ 16 ∣ q ∧ pred2 q = true, digitProd (n / q) * C ≤ v2 * 9^K)
    (h3 : 3 ≤ tcls → ∑ q ∈ n.divisors with 2000 ≤ q ∧ q < Q ∧ ¬ 16 ∣ q ∧ pred3 q = true, digitProd (n / q) * C ≤ v3 * 9^K) :
    headNo16Range n 2000 Q * C ≤
      (v0 + v1 + (if 2 ≤ tcls then v2 else 0) + (if 3 ≤ tcls then v3 else 0)) * 9^K := by
  set B := n.divisors.filter (fun q => 2000 ≤ q ∧ q < Q ∧ ¬ 16 ∣ q)
  have heq : headNo16Range n 2000 Q * C = ∑ q ∈ B, digitProd (n / q) * C := by
    unfold headNo16Range; rw [Finset.sum_mul]
  rw [heq]
  have hn5 : ¬ 5 ∣ n := by
    interval_cases tcls
    · exact htcls.2.2
    · exact htcls.2.2
    · exact htcls.2.2
    · exact htcls.2
  have hfilt (P : ℕ → Bool) :
      B.filter (fun q => P q = true) =
        n.divisors.filter (fun q => 2000 ≤ q ∧ q < Q ∧ ¬ 16 ∣ q ∧ P q = true) := by
    ext q; simp only [B, mem_filter]; tauto
  have hcov4 : ∑ q ∈ B, digitProd (n / q) * C ≤
      (∑ q ∈ B with pred0 q = true, digitProd (n / q) * C) +
      (∑ q ∈ B with pred1 q = true, digitProd (n / q) * C) +
      (∑ q ∈ B with pred2 q = true, digitProd (n / q) * C) +
      ∑ q ∈ B with pred3 q = true, digitProd (n / q) * C := by
    simp only [sum_filter, ← sum_add_distrib]; apply sum_le_sum; intro q hq
    have hqn := Nat.dvd_of_mem_divisors (mem_filter.mp hq).1
    have hq16 : q % 16 ≠ 0 := fun h => (mem_filter.mp hq).2.2.2 (Nat.dvd_of_mod_eq_zero h)
    have hq5 : q % 5 ≠ 0 := fun h => hn5 ((Nat.dvd_of_mod_eq_zero h).trans hqn)
    by_cases h2q : q % 2 = 0
    · by_cases h4q : q % 4 = 0
      · by_cases h8q : q % 8 = 0
        · have : pred3 q = true := (pred3_iff q).mpr ⟨by omega, hq5⟩; simp [this]
        · have : pred2 q = true := (pred2_iff q).mpr ⟨by omega, hq5⟩; simp [this]; omega
      · have : pred1 q = true := (pred1_iff q).mpr ⟨by omega, hq5⟩; simp [this]; omega
    · have : pred0 q = true := (pred0_iff q).mpr ⟨h2q, hq5⟩; simp [this]; omega
  interval_cases tcls
  · simp only [show ¬ 2 ≤ 1 by decide, show ¬ 3 ≤ 1 by decide, ↓reduceIte, add_zero]
    have hle : ∑ q ∈ B, digitProd (n / q) * C ≤
        (∑ q ∈ B with pred0 q = true, digitProd (n / q) * C) +
        ∑ q ∈ B with pred1 q = true, digitProd (n / q) * C := by
      simp only [sum_filter, ← sum_add_distrib]; apply sum_le_sum; intro q hq
      have hqn := Nat.dvd_of_mem_divisors (mem_filter.mp hq).1
      have hq4 : q % 4 ≠ 0 := fun h => htcls.2.1 ((Nat.dvd_of_mod_eq_zero h).trans hqn)
      have hq5 : q % 5 ≠ 0 := fun h => hn5 ((Nat.dvd_of_mod_eq_zero h).trans hqn)
      by_cases h2q : q % 2 = 0
      · have : pred1 q = true := (pred1_iff q).mpr ⟨by omega, hq5⟩; simp [this]
      · have : pred0 q = true := (pred0_iff q).mpr ⟨h2q, hq5⟩; simp [this]
    rw [hfilt, hfilt] at hle; rw [Nat.add_mul]; exact hle.trans (Nat.add_le_add h0 h1)
  · simp only [show 2 ≤ 2 by decide, show ¬ 3 ≤ 2 by decide, ↓reduceIte, add_zero]
    have hle : ∑ q ∈ B, digitProd (n / q) * C ≤
        (∑ q ∈ B with pred0 q = true, digitProd (n / q) * C) +
        (∑ q ∈ B with pred1 q = true, digitProd (n / q) * C) +
        ∑ q ∈ B with pred2 q = true, digitProd (n / q) * C := by
      simp only [sum_filter, ← sum_add_distrib]; apply sum_le_sum; intro q hq
      have hqn := Nat.dvd_of_mem_divisors (mem_filter.mp hq).1
      have hq8 : q % 8 ≠ 0 := fun h => htcls.2.1 ((Nat.dvd_of_mod_eq_zero h).trans hqn)
      have hq5 : q % 5 ≠ 0 := fun h => hn5 ((Nat.dvd_of_mod_eq_zero h).trans hqn)
      by_cases h2q : q % 2 = 0
      · by_cases h4q : q % 4 = 0
        · have : pred2 q = true := (pred2_iff q).mpr ⟨by omega, hq5⟩; simp [this]
        · have : pred1 q = true := (pred1_iff q).mpr ⟨by omega, hq5⟩; simp [this]; omega
      · have : pred0 q = true := (pred0_iff q).mpr ⟨h2q, hq5⟩; simp [this]; omega
    rw [hfilt, hfilt, hfilt] at hle; simp only [Nat.add_mul]
    exact hle.trans (Nat.add_le_add (Nat.add_le_add h0 h1) (h2 (by decide)))
  · simp only [show 2 ≤ 3 by decide, show 3 ≤ 3 by decide, ↓reduceIte]
    rw [hfilt, hfilt, hfilt, hfilt] at hcov4; simp only [Nat.add_mul]
    exact hcov4.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) (h2 (by decide))) (h3 (by decide)))
  · simp only [show 2 ≤ 4 by decide, show 3 ≤ 4 by decide, ↓reduceIte]
    rw [hfilt, hfilt, hfilt, hfilt] at hcov4; simp only [Nat.add_mul]
    exact hcov4.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) (h2 (by decide))) (h3 (by decide)))
theorem big_long {K n w Q : ℕ} (hK : 13 ≤ K) (hw6 : w ≤ 6) (hnge : 10^(K - 1) ≤ n)
    (hQpos : 0 < Q) (hQ : Q ≤ 30000) : 10^w ≤ n / Q + 1 := by
  have h15 : 10^12 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 12 ≤ K - 1)).trans hnge
  have hw10 : 10^w ≤ 10^6 := Nat.pow_le_pow_right (by decide : 0 < 10) hw6
  have : 10^12 / 30000 ≤ n / Q := (Nat.div_le_div_right h15).trans (Nat.div_le_div_left hQ hQpos)
  omega
theorem big_range_F0_chunk {K n p t x w k0 len fuel : ℕ}
    (hK : 13 ≤ K) (hx6 : x ≤ 6) (hw6 : w ≤ 6) (hD : x + 3 + w ≤ K)
    (hp : p < 10^x) (hlo : p * 10^(K - x) ≤ n) (hhi : n < (p + 1) * 10^(K - x))
    (ht : n % 10^w = t) (hnge : 10^(K - 1) ≤ n)
    (hk0 : 200 ≤ 10 * k0) (hhiQ : 10 * (k0 + len) ≤ 30000) (hf : len ≤ 2^fuel) :
    (∑ q ∈ n.divisors with 10 * k0 ≤ q ∧ q < 10 * (k0 + len) ∧ ¬ 16 ∣ q ∧ pred0 q = true,
      digitProd (n / q) * 9^(x + 3 + w)) ≤
      sumRange (block4 1 (stepWithBot (fun _ inv => bot0F w (pow10 w) t inv) (topE3 (p * 1000) (p * 1000 + 999)))) fuel k0 len * 9^K := by
  refine big_range_g_bound (g := 1) (by omega) hx6 hp hlo hhi (by decide) (by omega) hf
    (big_long hK hw6 hnge (by omega) (by omega)) ?_ ?_
  · intro q hq; have hm := (mem_filter.mp hq).2; have ⟨h1, h2⟩ := (pred0_iff q).mp hm.2.2.2
    exact ⟨by omega, by omega, one_dvd q, by simpa using h1, by simpa using h2⟩
  · intro q inv hq hinv; rw [Nat.div_one] at hinv; unfold bot0F; rw [pow10_eq]
    exact bot0_sound hw6 (Nat.dvd_of_mem_divisors (mem_filter.mp hq).1) ht hinv
theorem big_range_F1_chunk {K n p t x w k0 len fuel : ℕ}
    (hK : 13 ≤ K) (hx6 : x ≤ 6) (hw1 : 1 ≤ w) (hw6 : w ≤ 6) (hD : x + 3 + w ≤ K)
    (hp : p < 10^x) (hlo : p * 10^(K - x) ≤ n) (hhi : n < (p + 1) * 10^(K - x))
    (ht : n % 10^w = t) (hnge : 10^(K - 1) ≤ n)
    (hk0 : 100 ≤ 10 * k0) (hhiQ : 2 * (10 * (k0 + len)) ≤ 30000) (hf : len ≤ 2^fuel) :
    (∑ q ∈ n.divisors with 2 * (10 * k0) ≤ q ∧ q < 2 * (10 * (k0 + len)) ∧ ¬ 16 ∣ q ∧ pred1 q = true,
      digitProd (n / q) * 9^(x + 3 + w)) ≤
      sumRange (block4 2 (stepWithBot (fun _ inv => bot1F w (pow10 (w - 1)) (5 * pow10 (w - 1)) (t / 2) inv) (topE3 (p * 1000) (p * 1000 + 999)))) fuel k0 len * 9^K := by
  refine big_range_g_bound (g := 2) (by omega) hx6 hp hlo hhi (by decide) (by omega) hf
    (big_long hK hw6 hnge (by omega) (by omega)) ?_ ?_
  · intro q hq; have hm := (mem_filter.mp hq).2; have ⟨h1, h2⟩ := (pred1_iff q).mp hm.2.2.2
    exact ⟨hm.1, hm.2.1, ⟨q / 2, by omega⟩, by omega, by omega⟩
  · intro q inv hq hinv; have ⟨h1, _⟩ := (pred1_iff q).mp (mem_filter.mp hq).2.2.2.2
    unfold bot1F; rw [pow10_eq]
    exact (bot1_sound hw1 hw6 (Nat.dvd_of_mem_divisors (mem_filter.mp hq).1) ht ⟨q / 2, by omega⟩ hinv).2
theorem big_range_F2_chunk {K n p t x w k0 len fuel : ℕ}
    (hK : 13 ≤ K) (hx6 : x ≤ 6) (hw2 : 2 ≤ w) (hw6 : w ≤ 6) (hD : x + 3 + w ≤ K)
    (hp : p < 10^x) (hlo : p * 10^(K - x) ≤ n) (hhi : n < (p + 1) * 10^(K - x))
    (ht : n % 10^w = t) (hnge : 10^(K - 1) ≤ n)
    (hk0 : 50 ≤ 10 * k0) (hhiQ : 4 * (10 * (k0 + len)) ≤ 30000) (hf : len ≤ 2^fuel) :
    (∑ q ∈ n.divisors with 4 * (10 * k0) ≤ q ∧ q < 4 * (10 * (k0 + len)) ∧ ¬ 16 ∣ q ∧ pred2 q = true,
      digitProd (n / q) * 9^(x + 3 + w)) ≤
      sumRange (block4 4 (stepWithBot (fun _ inv => bot2F w (pow10 (w - 2)) (25 * pow10 (w - 2)) (t / 2) (t / 4) inv) (topE3 (p * 1000) (p * 1000 + 999)))) fuel k0 len * 9^K := by
  refine big_range_g_bound (g := 4) (by omega) hx6 hp hlo hhi (by decide) (by omega) hf
    (big_long hK hw6 hnge (by omega) (by omega)) ?_ ?_
  · intro q hq; have hm := (mem_filter.mp hq).2; have ⟨h1, h2⟩ := (pred2_iff q).mp hm.2.2.2
    exact ⟨hm.1, hm.2.1, ⟨q / 4, by omega⟩, by omega, by omega⟩
  · intro q inv hq hinv; have ⟨h1, _⟩ := (pred2_iff q).mp (mem_filter.mp hq).2.2.2.2
    unfold bot2F; match w with
    | 0 => omega | 1 => omega
    | w' + 2 => rw [pow10_eq]; exact (bot2_sound (by omega) hw6 (Nat.dvd_of_mem_divisors (mem_filter.mp hq).1) ht ⟨q / 4, by omega⟩ hinv).2
theorem big_range_F3_chunk {K n p t x w k0 len fuel : ℕ}
    (hK : 13 ≤ K) (hx6 : x ≤ 6) (hw3 : 3 ≤ w) (hw6 : w ≤ 6) (hD : x + 3 + w ≤ K)
    (hp : p < 10^x) (hlo : p * 10^(K - x) ≤ n) (hhi : n < (p + 1) * 10^(K - x))
    (ht : n % 10^w = t) (hnge : 10^(K - 1) ≤ n)
    (hk0 : 25 ≤ 10 * k0) (hhiQ : 8 * (10 * (k0 + len)) ≤ 30000) (hf : len ≤ 2^fuel) :
    (∑ q ∈ n.divisors with 8 * (10 * k0) ≤ q ∧ q < 8 * (10 * (k0 + len)) ∧ ¬ 16 ∣ q ∧ pred3 q = true,
      digitProd (n / q) * 9^(x + 3 + w)) ≤
      sumRange (block4 8 (stepWithBot (fun _ inv => bot3F w (pow10 (w - 3)) (125 * pow10 (w - 3)) (t / 2) (t / 4) (t / 8) inv) (topE3 (p * 1000) (p * 1000 + 999)))) fuel k0 len * 9^K := by
  refine big_range_g_bound (g := 8) (by omega) hx6 hp hlo hhi (by decide) (by omega) hf
    (big_long hK hw6 hnge (by omega) (by omega)) ?_ ?_
  · intro q hq; have hm := (mem_filter.mp hq).2; have ⟨h1, h2⟩ := (pred3_iff q).mp hm.2.2.2
    exact ⟨hm.1, hm.2.1, ⟨q / 8, by omega⟩, by omega, by omega⟩
  · intro q inv hq hinv; have ⟨h1, _⟩ := (pred3_iff q).mp (mem_filter.mp hq).2.2.2.2
    unfold bot3F; match w with
    | 0 => omega | 1 => omega | 2 => omega
    | w' + 3 => rw [pow10_eq]; exact (bot3_sound (by omega) hw6 (Nat.dvd_of_mem_divisors (mem_filter.mp hq).1) ht ⟨q / 8, by omega⟩ hinv).2
theorem big10_range {K n p t x w tcls v0 v1 v2 v3 : ℕ}
    (hK : 13 ≤ K) (hp : p < 10^x) (hlo : p * 10^(K - x) ≤ n) (hhi : n < (p + 1) * 10^(K - x))
    (ht : n % 10^w = t) (hnge : 10^(K - 1) ≤ n) (hmt : MatchesTreeCls n tcls)
    (he0 : sumRange (block4 1 (stepWithBot (fun _ inv => bot0F w (pow10 w) t inv) (topE3 (p * 1000) (p * 1000 + 999)))) 10 200 800 = v0)
    (he1 : sumRange (block4 2 (stepWithBot (fun _ inv => bot1F w (pow10 (w - 1)) (5 * pow10 (w - 1)) (t / 2) inv) (topE3 (p * 1000) (p * 1000 + 999)))) 9 100 400 = v1)
    (he2 : 2 ≤ tcls → sumRange (block4 4 (stepWithBot (fun _ inv => bot2F w (pow10 (w - 2)) (25 * pow10 (w - 2)) (t / 2) (t / 4) inv) (topE3 (p * 1000) (p * 1000 + 999)))) 8 50 200 = v2)
    (he3 : 3 ≤ tcls → sumRange (block4 8 (stepWithBot (fun _ inv => bot3F w (pow10 (w - 3)) (125 * pow10 (w - 3)) (t / 2) (t / 4) (t / 8) inv) (topE3 (p * 1000) (p * 1000 + 999)))) 7 25 100 = v3)
    (hx6 : x ≤ 6 := by decide) (hw3 : 3 ≤ w := by decide) (hw6 : w ≤ 6 := by decide) (hD : x + 3 + w ≤ K)
    (ht1 : 1 ≤ tcls := by decide) (ht4 : tcls ≤ 4 := by decide) :
    headNo16Range n 2000 10000 * 9^(x + 3 + w) ≤
      (v0 + v1 + (if 2 ≤ tcls then v2 else 0) + (if 3 ≤ tcls then v3 else 0)) * 9^K := by
  refine big_range_split_tcls (Q := 10000) hmt ht1 ht4 ?_ ?_ ?_ ?_
  · have h := big_range_F0_chunk (k0 := 200) (len := 800) (fuel := 10) hK hx6 hw6 hD hp hlo hhi ht hnge (by decide) (by decide) (by decide); rw [he0] at h; exact h
  · have h := big_range_F1_chunk (k0 := 100) (len := 400) (fuel := 9) hK hx6 (by omega) hw6 hD hp hlo hhi ht hnge (by decide) (by decide) (by decide); rw [he1] at h; exact h
  · intro h2; have h := big_range_F2_chunk (k0 := 50) (len := 200) (fuel := 8) hK hx6 (by omega) hw6 hD hp hlo hhi ht hnge (by decide) (by decide) (by decide); rw [he2 h2] at h; exact h
  · intro h3; have h := big_range_F3_chunk (k0 := 25) (len := 100) (fuel := 7) hK hx6 hw3 hw6 hD hp hlo hhi ht hnge (by decide) (by decide) (by decide); rw [he3 h3] at h; exact h

theorem big20_range {K n p t x w tcls v0 v1 v2 v3 : ℕ}
    (hK : 13 ≤ K) (hp : p < 10^x) (hlo : p * 10^(K - x) ≤ n) (hhi : n < (p + 1) * 10^(K - x))
    (ht : n % 10^w = t) (hnge : 10^(K - 1) ≤ n) (hmt : MatchesTreeCls n tcls)
    (he0 : sumRange (block4 1 (stepWithBot (fun _ inv => bot0F w (pow10 w) t inv) (topE3 (p * 1000) (p * 1000 + 999)))) 11 200 1800 = v0)
    (he1 : sumRange (block4 2 (stepWithBot (fun _ inv => bot1F w (pow10 (w - 1)) (5 * pow10 (w - 1)) (t / 2) inv) (topE3 (p * 1000) (p * 1000 + 999)))) 10 100 900 = v1)
    (he2 : 2 ≤ tcls → sumRange (block4 4 (stepWithBot (fun _ inv => bot2F w (pow10 (w - 2)) (25 * pow10 (w - 2)) (t / 2) (t / 4) inv) (topE3 (p * 1000) (p * 1000 + 999)))) 9 50 450 = v2)
    (he3 : 3 ≤ tcls → sumRange (block4 8 (stepWithBot (fun _ inv => bot3F w (pow10 (w - 3)) (125 * pow10 (w - 3)) (t / 2) (t / 4) (t / 8) inv) (topE3 (p * 1000) (p * 1000 + 999)))) 8 25 225 = v3)
    (hx6 : x ≤ 6 := by decide) (hw3 : 3 ≤ w := by decide) (hw6 : w ≤ 6 := by decide) (hD : x + 3 + w ≤ K)
    (ht1 : 1 ≤ tcls := by decide) (ht4 : tcls ≤ 4 := by decide) :
    headNo16Range n 2000 20000 * 9^(x + 3 + w) ≤
      (v0 + v1 + (if 2 ≤ tcls then v2 else 0) + (if 3 ≤ tcls then v3 else 0)) * 9^K := by
  refine big_range_split_tcls (Q := 20000) hmt ht1 ht4 ?_ ?_ ?_ ?_
  · have h := big_range_F0_chunk (k0 := 200) (len := 1800) (fuel := 11) hK hx6 hw6 hD hp hlo hhi ht hnge (by decide) (by decide) (by decide); rw [he0] at h; exact h
  · have h := big_range_F1_chunk (k0 := 100) (len := 900) (fuel := 10) hK hx6 (by omega) hw6 hD hp hlo hhi ht hnge (by decide) (by decide) (by decide); rw [he1] at h; exact h
  · intro h2; have h := big_range_F2_chunk (k0 := 50) (len := 450) (fuel := 9) hK hx6 (by omega) hw6 hD hp hlo hhi ht hnge (by decide) (by decide) (by decide); rw [he2 h2] at h; exact h
  · intro h3; have h := big_range_F3_chunk (k0 := 25) (len := 225) (fuel := 8) hK hx6 hw3 hw6 hD hp hlo hhi ht hnge (by decide) (by decide) (by decide); rw [he3 h3] at h; exact h

def bigExtra (p t w tcls : ℕ) : ℕ :=
  sumRange (block4 1 (stepWithBot (fun _ inv => bot0F w (pow10 w) t inv) (topE3 (p * 1000) (p * 1000 + 999)))) 10 200 800 +
  sumRange (block4 2 (stepWithBot (fun _ inv => bot1F w (pow10 (w - 1)) (5 * pow10 (w - 1)) (t / 2) inv) (topE3 (p * 1000) (p * 1000 + 999)))) 9 100 400 +
  (if 2 ≤ tcls then sumRange (block4 4 (stepWithBot (fun _ inv => bot2F w (pow10 (w - 2)) (25 * pow10 (w - 2)) (t / 2) (t / 4) inv) (topE3 (p * 1000) (p * 1000 + 999)))) 8 50 200 else 0) +
  (if 3 ≤ tcls then sumRange (block4 8 (stepWithBot (fun _ inv => bot3F w (pow10 (w - 3)) (125 * pow10 (w - 3)) (t / 2) (t / 4) (t / 8) inv) (topE3 (p * 1000) (p * 1000 + 999)))) 7 25 100 else 0)
def bigExtra2 (p t w tcls : ℕ) : ℕ :=
  sumRange (block4 1 (stepWithBot (fun _ inv => bot0F w (pow10 w) t inv) (topE3 (p * 1000) (p * 1000 + 999)))) 11 200 1800 +
  sumRange (block4 2 (stepWithBot (fun _ inv => bot1F w (pow10 (w - 1)) (5 * pow10 (w - 1)) (t / 2) inv) (topE3 (p * 1000) (p * 1000 + 999)))) 10 100 900 +
  (if 2 ≤ tcls then sumRange (block4 4 (stepWithBot (fun _ inv => bot2F w (pow10 (w - 2)) (25 * pow10 (w - 2)) (t / 2) (t / 4) inv) (topE3 (p * 1000) (p * 1000 + 999)))) 9 50 450 else 0) +
  (if 3 ≤ tcls then sumRange (block4 8 (stepWithBot (fun _ inv => bot3F w (pow10 (w - 3)) (125 * pow10 (w - 3)) (t / 2) (t / 4) (t / 8) inv) (topE3 (p * 1000) (p * 1000 + 999)))) 8 25 225 else 0)
inductive Cert where
  | L (qIdx : ℕ)
  | B
  | C
  | P (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Cert)
  | W (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Cert)
def okSize (Kr x w : ℕ) : Bool :=
  Nat.ble 1 x && Nat.ble x 6 && Nat.ble 1 w && Nat.ble w 6 && Nat.ble (x + 3 + w) Kr
def checkLeaf (Kr : ℕ) (sp : Bool) (bud P : ℕ) (f : ℕ → ℕ → ℕ) (p t x w qIdx : ℕ) : Bool :=
  Nat.ble qIdx 7 && okSize Kr x w &&
  Nat.ble (81000 * evalHead p t x w (getCls t w) qIdx (getSpoiled sp p t x w) + tailTree f P (getCls t w) qIdx * pow9 (x + 3 + w))
    (bud * pow9 (x + 3 + w))
def checkBig (Kr : ℕ) (sp : Bool) (bud P : ℕ) (f : ℕ → ℕ → ℕ) (p t x w : ℕ) : Bool :=
  Nat.ble 1 (getCls t w) && Nat.ble (getCls t w) 4 && Nat.ble 3 w && okSize Kr x w &&
  Nat.ble (81000 * (evalHead p t x w (getCls t w) 7 (getSpoiled sp p t x w) + bigExtra p t w (getCls t w)) +
      tailTree f P (getCls t w) 8 * pow9 (x + 3 + w))
    (bud * pow9 (x + 3 + w))
def checkBig2 (Kr : ℕ) (sp : Bool) (bud P : ℕ) (f : ℕ → ℕ → ℕ) (p t x w : ℕ) : Bool :=
  Nat.ble 1 (getCls t w) && Nat.ble (getCls t w) 4 && Nat.ble 3 w && okSize Kr x w &&
  Nat.ble (81000 * (evalHead p t x w (getCls t w) 7 (getSpoiled sp p t x w) + bigExtra2 p t w (getCls t w)) +
      tailTree f P (getCls t w) 9 * pow9 (x + 3 + w))
    (bud * pow9 (x + 3 + w))
def checkTree (Kr : ℕ) (sp : Bool) (bud P : ℕ) (f : ℕ → ℕ → ℕ) (p t x w : ℕ) : Cert → Bool
  | .L qIdx => checkLeaf Kr sp bud P f p t x w qIdx
  | .B => checkBig Kr sp bud P f p t x w
  | .C => checkBig2 Kr sp bud P f p t x w
  | .P c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 =>
    Nat.ble x 5 &&
    let p10 := p * 10
    let x1 := x + 1
    checkTree Kr sp bud P f p10 t x1 w c0 && checkTree Kr sp bud P f (p10 + 1) t x1 w c1 &&
    checkTree Kr sp bud P f (p10 + 2) t x1 w c2 && checkTree Kr sp bud P f (p10 + 3) t x1 w c3 &&
    checkTree Kr sp bud P f (p10 + 4) t x1 w c4 && checkTree Kr sp bud P f (p10 + 5) t x1 w c5 &&
    checkTree Kr sp bud P f (p10 + 6) t x1 w c6 && checkTree Kr sp bud P f (p10 + 7) t x1 w c7 &&
    checkTree Kr sp bud P f (p10 + 8) t x1 w c8 && checkTree Kr sp bud P f (p10 + 9) t x1 w c9
  | .W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 =>
    Nat.ble w 5 &&
    let pw := pow10 w
    let w1 := w + 1
    checkTree Kr sp bud P f p t x w1 c0 && checkTree Kr sp bud P f p (pw + t) x w1 c1 &&
    checkTree Kr sp bud P f p (2 * pw + t) x w1 c2 && checkTree Kr sp bud P f p (3 * pw + t) x w1 c3 &&
    checkTree Kr sp bud P f p (4 * pw + t) x w1 c4 && checkTree Kr sp bud P f p (5 * pw + t) x w1 c5 &&
    checkTree Kr sp bud P f p (6 * pw + t) x w1 c6 && checkTree Kr sp bud P f p (7 * pw + t) x w1 c7 &&
    checkTree Kr sp bud P f p (8 * pw + t) x w1 c8 && checkTree Kr sp bud P f p (9 * pw + t) x w1 c9
theorem okSize_spec {Kr x w : ℕ} (h : okSize Kr x w = true) :
    1 ≤ x ∧ x ≤ 6 ∧ 1 ≤ w ∧ w ≤ 6 ∧ x + 3 + w ≤ Kr := by
  unfold okSize at h; simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
theorem long_2000 {K n w : ℕ} (hK : 13 ≤ K) (hw6 : w ≤ 6) (hnge : 10^(K - 1) ≤ n) : 10^w ≤ n / 2000 + 1 := by
  have h13 : 10^12 ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 12 ≤ K - 1)).trans hnge
  have hw10 : 10^w ≤ 10^6 := Nat.pow_le_pow_right (by decide : 0 < 10) hw6
  omega
theorem checkLeaf_sound {Kr K n p t x w qIdx bud P : ℕ} {sp : Bool} {f : ℕ → ℕ → ℕ} (hKr : Kr ≤ K) (hK : 13 ≤ K)
    (hp : p < 10^x) (hlo : p * 10^(K - x) ≤ n) (hhi : n < (p + 1) * 10^(K - x))
    (ht : n % 10^w = t) (hn10 : ¬ 10 ∣ n) (hnge : 10^(K - 1) ≤ n) (hlt4 : sp = true → n < 10^K - 4)
    (hchk : checkLeaf Kr sp bud P f p t x w qIdx = true)
    (hpeel16 : 16 ∣ n → 81000 * headSum (n / 16) (10^15) ≤ P * 9^K)
    (htail : ∀ c qIdx, c ≤ 5 → qIdx ≤ 9 → MatchesCls n c → 81000 * tailSum n (qCutoff qIdx) c ≤ f c qIdx * 9^K) :
    81000 * headSum n (10^15) ≤ bud * 9^K := by
  unfold checkLeaf at hchk
  simp only [Bool.and_eq_true] at hchk
  have hq7 : qIdx ≤ 7 := Nat.le_of_ble_eq_true hchk.1.1
  obtain ⟨hx1, hx6, hw1, hw6, hD⟩ := okSize_spec hchk.1.2
  have hineq := Nat.le_of_ble_eq_true hchk.2
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hnge
  have hmtcls := matchesTreeCls_of_mod hw1 ht hn10
  obtain ⟨hsp, hsp3⟩ := getSpoiled_ok (K := K) (n := n) (p := p) (t := t) (x := x) (w := w) hlt4
  have hhead := evalHead_sound (by omega) hx1 hx6 hw1 hw6 hq7 hp hlo hhi ht hn10 hnpos (long_2000 hK hw6 hnge) hmtcls hsp hsp3
  exact combine_head_tail_peel hnpos (by omega) (getCls_le_six t w) hmtcls hhead hpeel16
    (fun c hc5 hmc => htail c qIdx hc5 (by omega) hmc) hineq
theorem checkBig_sound {Kr K n p t x w bud P : ℕ} {sp : Bool} {f : ℕ → ℕ → ℕ} (hKr : Kr ≤ K) (hK : 13 ≤ K)
    (hp : p < 10^x) (hlo : p * 10^(K - x) ≤ n) (hhi : n < (p + 1) * 10^(K - x))
    (ht : n % 10^w = t) (hn10 : ¬ 10 ∣ n) (hnge : 10^(K - 1) ≤ n) (hlt4 : sp = true → n < 10^K - 4)
    (hchk : checkBig Kr sp bud P f p t x w = true)
    (hpeel16 : 16 ∣ n → 81000 * headSum (n / 16) (10^15) ≤ P * 9^K)
    (htail : ∀ c qIdx, c ≤ 5 → qIdx ≤ 9 → MatchesCls n c → 81000 * tailSum n (qCutoff qIdx) c ≤ f c qIdx * 9^K) :
    81000 * headSum n (10^15) ≤ bud * 9^K := by
  unfold checkBig at hchk
  simp only [Bool.and_eq_true] at hchk
  have hc1 : 1 ≤ getCls t w := Nat.le_of_ble_eq_true hchk.1.1.1.1
  have hc4 : getCls t w ≤ 4 := Nat.le_of_ble_eq_true hchk.1.1.1.2
  have hw3 : 3 ≤ w := Nat.le_of_ble_eq_true hchk.1.1.2
  obtain ⟨hx1, hx6, hw1, hw6, hD⟩ := okSize_spec hchk.1.2
  have hineq := Nat.le_of_ble_eq_true hchk.2
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hnge
  have hmtcls := matchesTreeCls_of_mod hw1 ht hn10
  obtain ⟨hsp, hsp3⟩ := getSpoiled_ok (K := K) (n := n) (p := p) (t := t) (x := x) (w := w) hlt4
  have hhead7 := evalHead_sound (by omega) hx1 hx6 hw1 hw6 (by decide : 7 ≤ 7) hp hlo hhi ht hn10 hnpos (long_2000 hK hw6 hnge) hmtcls hsp hsp3
  have hr := big10_range hK hp hlo hhi ht hnge hmtcls rfl rfl (fun _ => rfl) (fun _ => rfl) hx6 hw3 hw6 (by omega) hc1 hc4
  have hheadQ : headNo16 n (qCutoff 8) * 9^(x + 3 + w) ≤
      (evalHead p t x w (getCls t w) 7 (getSpoiled sp p t x w) + bigExtra p t w (getCls t w)) * 9^K := by
    rw [headNo16_split (by decide : 2000 ≤ qCutoff 8), Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add (by simpa [qCutoff] using hhead7) hr
  exact combine_head_tail_peel hnpos (by decide) (getCls_le_six t w) hmtcls hheadQ hpeel16
    (fun c hc5 hmc => htail c 8 hc5 (by decide) hmc) hineq
theorem checkBig2_sound {Kr K n p t x w bud P : ℕ} {sp : Bool} {f : ℕ → ℕ → ℕ} (hKr : Kr ≤ K) (hK : 13 ≤ K)
    (hp : p < 10^x) (hlo : p * 10^(K - x) ≤ n) (hhi : n < (p + 1) * 10^(K - x))
    (ht : n % 10^w = t) (hn10 : ¬ 10 ∣ n) (hnge : 10^(K - 1) ≤ n) (hlt4 : sp = true → n < 10^K - 4)
    (hchk : checkBig2 Kr sp bud P f p t x w = true)
    (hpeel16 : 16 ∣ n → 81000 * headSum (n / 16) (10^15) ≤ P * 9^K)
    (htail : ∀ c qIdx, c ≤ 5 → qIdx ≤ 9 → MatchesCls n c → 81000 * tailSum n (qCutoff qIdx) c ≤ f c qIdx * 9^K) :
    81000 * headSum n (10^15) ≤ bud * 9^K := by
  unfold checkBig2 at hchk
  simp only [Bool.and_eq_true] at hchk
  have hc1 : 1 ≤ getCls t w := Nat.le_of_ble_eq_true hchk.1.1.1.1
  have hc4 : getCls t w ≤ 4 := Nat.le_of_ble_eq_true hchk.1.1.1.2
  have hw3 : 3 ≤ w := Nat.le_of_ble_eq_true hchk.1.1.2
  obtain ⟨hx1, hx6, hw1, hw6, hD⟩ := okSize_spec hchk.1.2
  have hineq := Nat.le_of_ble_eq_true hchk.2
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hnge
  have hmtcls := matchesTreeCls_of_mod hw1 ht hn10
  obtain ⟨hsp, hsp3⟩ := getSpoiled_ok (K := K) (n := n) (p := p) (t := t) (x := x) (w := w) hlt4
  have hhead7 := evalHead_sound (by omega) hx1 hx6 hw1 hw6 (by decide : 7 ≤ 7) hp hlo hhi ht hn10 hnpos (long_2000 hK hw6 hnge) hmtcls hsp hsp3
  have hr := big20_range hK hp hlo hhi ht hnge hmtcls rfl rfl (fun _ => rfl) (fun _ => rfl) hx6 hw3 hw6 (by omega) hc1 hc4
  have hheadQ : headNo16 n (qCutoff 9) * 9^(x + 3 + w) ≤
      (evalHead p t x w (getCls t w) 7 (getSpoiled sp p t x w) + bigExtra2 p t w (getCls t w)) * 9^K := by
    rw [headNo16_split (by decide : 2000 ≤ qCutoff 9), Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add (by simpa [qCutoff] using hhead7) hr
  exact combine_head_tail_peel hnpos (by decide) (getCls_le_six t w) hmtcls hheadQ hpeel16
    (fun c hc5 hmc => htail c 9 hc5 (by decide) hmc) hineq
theorem checkTree_sound {Kr K n bud P : ℕ} {sp : Bool} {f : ℕ → ℕ → ℕ} (hKr : Kr ≤ K) (hK : 13 ≤ K)
    (hn10 : ¬ 10 ∣ n) (hnge : 10^(K - 1) ≤ n)
    (hlt4 : sp = true → n < 10^K - 4)
    (hpeel16 : 16 ∣ n → 81000 * headSum (n / 16) (10^15) ≤ P * 9^K)
    (htail : ∀ c qIdx, c ≤ 5 → qIdx ≤ 9 → MatchesCls n c → 81000 * tailSum n (qCutoff qIdx) c ≤ f c qIdx * 9^K)
    (cert : Cert) :
    ∀ p t x w, p < 10^x → p * 10^(K - x) ≤ n → n < (p + 1) * 10^(K - x) → n % 10^w = t →
      checkTree Kr sp bud P f p t x w cert = true → 81000 * headSum n (10^15) ≤ bud * 9^K := by
  induction cert with
  | L qIdx =>
    intro p t x w hp hlo hhi ht hchk
    exact checkLeaf_sound hKr hK hp hlo hhi ht hn10 hnge hlt4 hchk hpeel16 htail
  | B =>
    intro p t x w hp hlo hhi ht hchk
    exact checkBig_sound hKr hK hp hlo hhi ht hn10 hnge hlt4 hchk hpeel16 htail
  | C =>
    intro p t x w hp hlo hhi ht hchk
    exact checkBig2_sound hKr hK hp hlo hhi ht hn10 hnge hlt4 hchk hpeel16 htail
  | P c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 =>
    intro p t x w hp hlo hhi ht hchk
    unfold checkTree at hchk
    simp only [Bool.and_eq_true] at hchk
    have hx5 : x ≤ 5 := Nat.le_of_ble_eq_true hchk.1
    have hc := hchk.2
    have hpow : 10^(K - x) = 10 * 10^(K - (x + 1)) := by
      conv_lhs => rw [show K - x = (K - (x + 1)) + 1 by omega, pow_succ']
    set q' := n / 10^(K - (x + 1))
    set d := q' % 10
    have hq'_div : q' / 10 = p := by
      have h1 : q' / 10 = n / 10^(K - x) := by
        rw [Nat.div_div_eq_div_mul, hpow, mul_comm 10]
      rw [h1]
      have hpos : 0 < 10^(K - x) := by positivity
      have hge : p ≤ n / 10^(K - x) := (Nat.le_div_iff_mul_le hpos).mpr hlo
      have hlt : n / 10^(K - x) < p + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr hhi
      omega
    have hq'_eq : q' = p * 10 + d := by
      have := Nat.div_add_mod q' 10
      rw [hq'_div, mul_comm 10 p] at this; omega
    have hlo' : (p * 10 + d) * 10^(K - (x + 1)) ≤ n := by
      rw [← hq'_eq]; exact Nat.div_mul_le_self n _
    have hhi' : n < (p * 10 + d + 1) * 10^(K - (x + 1)) := by
      rw [← hq'_eq]; exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
    have hp' : p * 10 + d < 10^(x + 1) := by
      rw [pow_succ]; have : d < 10 := Nat.mod_lt _ (by decide); omega
    have hd10 : d < 10 := Nat.mod_lt _ (by decide)
    interval_cases d
    · exact ih0 (p * 10) t (x + 1) w hp' hlo' hhi' ht hc.1.1.1.1.1.1.1.1.1
    · exact ih1 (p * 10 + 1) t (x + 1) w hp' hlo' hhi' ht hc.1.1.1.1.1.1.1.1.2
    · exact ih2 (p * 10 + 2) t (x + 1) w hp' hlo' hhi' ht hc.1.1.1.1.1.1.1.2
    · exact ih3 (p * 10 + 3) t (x + 1) w hp' hlo' hhi' ht hc.1.1.1.1.1.1.2
    · exact ih4 (p * 10 + 4) t (x + 1) w hp' hlo' hhi' ht hc.1.1.1.1.1.2
    · exact ih5 (p * 10 + 5) t (x + 1) w hp' hlo' hhi' ht hc.1.1.1.1.2
    · exact ih6 (p * 10 + 6) t (x + 1) w hp' hlo' hhi' ht hc.1.1.1.2
    · exact ih7 (p * 10 + 7) t (x + 1) w hp' hlo' hhi' ht hc.1.1.2
    · exact ih8 (p * 10 + 8) t (x + 1) w hp' hlo' hhi' ht hc.1.2
    · exact ih9 (p * 10 + 9) t (x + 1) w hp' hlo' hhi' ht hc.2
  | W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 =>
    intro p t x w hp hlo hhi ht hchk
    unfold checkTree at hchk
    simp only [Bool.and_eq_true] at hchk
    have hc := hchk.2
    set d := (n / 10^w) % 10
    have ht' : n % 10^(w + 1) = d * pow10 w + t := by
      rw [pow10_eq, pow_succ]
      have h1 : n = 10^w * (n / 10^w) + t := by rw [← ht, Nat.div_add_mod]
      have h2 : n / 10^w = 10 * (n / 10^w / 10) + d := (Nat.div_add_mod _ 10).symm
      have h3 : n = 10^w * 10 * (n / 10^w / 10) + (d * 10^w + t) :=
        calc n = 10^w * (n / 10^w) + t := h1
          _ = 10^w * (10 * (n / 10^w / 10) + d) + t := congrArg (· + t) (congrArg (10^w * ·) h2)
          _ = 10^w * 10 * (n / 10^w / 10) + (d * 10^w + t) := by ring
      have hlt_t : t < 10^w := by rw [← ht]; exact Nat.mod_lt _ (by positivity)
      have hlt_d : d < 10 := Nat.mod_lt _ (by decide)
      have hlt_rem : d * 10^w + t < 10^w * 10 := by
        have : (d + 1) * 10^w ≤ 10 * 10^w := Nat.mul_le_mul_right _ (by omega)
        linarith
      rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem]
    have hd10 : d < 10 := Nat.mod_lt _ (by decide)
    interval_cases d
    · exact ih0 p t x (w + 1) hp hlo hhi (by simpa using ht') hc.1.1.1.1.1.1.1.1.1
    · exact ih1 p (pow10 w + t) x (w + 1) hp hlo hhi (by simpa using ht') hc.1.1.1.1.1.1.1.1.2
    · exact ih2 p (2 * pow10 w + t) x (w + 1) hp hlo hhi ht' hc.1.1.1.1.1.1.1.2
    · exact ih3 p (3 * pow10 w + t) x (w + 1) hp hlo hhi ht' hc.1.1.1.1.1.1.2
    · exact ih4 p (4 * pow10 w + t) x (w + 1) hp hlo hhi ht' hc.1.1.1.1.1.2
    · exact ih5 p (5 * pow10 w + t) x (w + 1) hp hlo hhi ht' hc.1.1.1.1.2
    · exact ih6 p (6 * pow10 w + t) x (w + 1) hp hlo hhi ht' hc.1.1.1.2
    · exact ih7 p (7 * pow10 w + t) x (w + 1) hp hlo hhi ht' hc.1.1.2
    · exact ih8 p (8 * pow10 w + t) x (w + 1) hp hlo hhi ht' hc.1.2
    · exact ih9 p (9 * pow10 w + t) x (w + 1) hp hlo hhi ht' hc.2
theorem checkTree_W {Kr bud P p t x w : ℕ} {sp : Bool} {f : ℕ → ℕ → ℕ} {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Cert} (hv : w ≤ 5)
    (h0 : checkTree Kr sp bud P f p t x (w + 1) c0 = true)
    (h1 : checkTree Kr sp bud P f p (pow10 w + t) x (w + 1) c1 = true)
    (h2 : checkTree Kr sp bud P f p (2 * pow10 w + t) x (w + 1) c2 = true)
    (h3 : checkTree Kr sp bud P f p (3 * pow10 w + t) x (w + 1) c3 = true)
    (h4 : checkTree Kr sp bud P f p (4 * pow10 w + t) x (w + 1) c4 = true)
    (h5 : checkTree Kr sp bud P f p (5 * pow10 w + t) x (w + 1) c5 = true)
    (h6 : checkTree Kr sp bud P f p (6 * pow10 w + t) x (w + 1) c6 = true)
    (h7 : checkTree Kr sp bud P f p (7 * pow10 w + t) x (w + 1) c7 = true)
    (h8 : checkTree Kr sp bud P f p (8 * pow10 w + t) x (w + 1) c8 = true)
    (h9 : checkTree Kr sp bud P f p (9 * pow10 w + t) x (w + 1) c9 = true) :
    checkTree Kr sp bud P f p t x w (.W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) = true := by
  unfold checkTree
  simp only [Nat.ble_eq_true_of_le hv, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, Bool.and_true]
theorem checkTree_P {Kr bud P p t x w : ℕ} {sp : Bool} {f : ℕ → ℕ → ℕ} {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Cert} (hv : x ≤ 5)
    (h0 : checkTree Kr sp bud P f (p * 10) t (x + 1) w c0 = true)
    (h1 : checkTree Kr sp bud P f (p * 10 + 1) t (x + 1) w c1 = true)
    (h2 : checkTree Kr sp bud P f (p * 10 + 2) t (x + 1) w c2 = true)
    (h3 : checkTree Kr sp bud P f (p * 10 + 3) t (x + 1) w c3 = true)
    (h4 : checkTree Kr sp bud P f (p * 10 + 4) t (x + 1) w c4 = true)
    (h5 : checkTree Kr sp bud P f (p * 10 + 5) t (x + 1) w c5 = true)
    (h6 : checkTree Kr sp bud P f (p * 10 + 6) t (x + 1) w c6 = true)
    (h7 : checkTree Kr sp bud P f (p * 10 + 7) t (x + 1) w c7 = true)
    (h8 : checkTree Kr sp bud P f (p * 10 + 8) t (x + 1) w c8 = true)
    (h9 : checkTree Kr sp bud P f (p * 10 + 9) t (x + 1) w c9 = true) :
    checkTree Kr sp bud P f p t x w (.P c0 c1 c2 c3 c4 c5 c6 c7 c8 c9) = true := by
  unfold checkTree
  simp only [Nat.ble_eq_true_of_le hv, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, Bool.and_true]

/-- rates (unit 9^K/81000) for the cofactors of one decade 10^j <= q < 10^(j+1), per class and leading digit -/
def bandRateRow : ℕ → ℕ → List ℕ
  | 0, 1 => [7115, 11497, 16554, 21549, 29486, 35554, 45082, 52802, 63059]
  | 0, 2 => [2683, 3596, 4911, 6155, 7962, 9213, 11172, 12697, 15045]
  | 0, 3 => [1049, 1406, 1920, 2407, 3069, 3462, 4114, 4611, 5362]
  | 0, 4 => [555, 703, 890, 1102, 1325, 1538, 1799, 1989, 2258]
  | 0, 5 => [504, 638, 781, 914, 1027, 1109, 1214, 1289, 1396]
  | 1, 1 => [12909, 20808, 30155, 41305, 53499, 64376, 78451, 93228, 107374]
  | 1, 2 => [4477, 6179, 8402, 10815, 13481, 15426, 18194, 21336, 23790]
  | 1, 3 => [1751, 2408, 3201, 4075, 4951, 5492, 6333, 7299, 7956]
  | 1, 4 => [911, 1187, 1523, 1829, 2140, 2394, 2685, 3020, 3261]
  | 1, 5 => [751, 955, 1161, 1371, 1505, 1662, 1754, 1907, 2058]
  | 2, 1 => [15353, 25964, 40181, 56035, 72589, 90682, 110314, 131314, 155770]
  | 2, 2 => [4816, 7188, 9808, 12367, 15403, 18467, 21741, 24896, 29237]
  | 2, 3 => [1884, 2780, 3635, 4454, 5382, 6167, 7077, 7947, 9070]
  | 2, 4 => [1017, 1336, 1697, 2024, 2406, 2681, 3027, 3328, 3754]
  | 2, 5 => [858, 1091, 1322, 1553, 1713, 1891, 2004, 2138, 2304]
  | 3, 1 => [20079, 33243, 51542, 72198, 94309, 116811, 142185, 170333, 199217]
  | 3, 2 => [5103, 7289, 10112, 13371, 16892, 20364, 24451, 28846, 33343]
  | 3, 3 => [1974, 2675, 3548, 4457, 5474, 6290, 7214, 8347, 9250]
  | 3, 4 => [1107, 1445, 1816, 2163, 2540, 2854, 3182, 3551, 3841]
  | 3, 5 => [906, 1143, 1388, 1609, 1781, 1959, 2080, 2227, 2356]
  | 4, 1 => [19898, 33328, 51827, 71547, 93979, 116200, 140887, 168618, 197625]
  | 4, 2 => [5837, 8836, 12102, 15182, 19355, 23443, 27856, 32068, 37367]
  | 4, 3 => [2306, 3321, 4333, 5363, 6453, 7492, 8695, 9789, 11081]
  | 4, 4 => [1436, 1889, 2358, 2841, 3312, 3706, 4165, 4532, 4955]
  | 4, 5 => [1316, 1661, 2004, 2298, 2539, 2760, 2952, 3151, 3324]
  | 5, 1 => [14511, 22936, 34813, 47662, 62933, 76324, 93859, 111965, 130444]
  | 5, 2 => [4775, 7169, 9822, 12921, 16602, 19948, 24350, 28504, 32592]
  | 5, 3 => [1792, 2562, 3343, 4264, 5289, 6156, 7278, 8277, 9230]
  | 5, 4 => [1030, 1352, 1724, 2075, 2439, 2744, 3103, 3473, 3793]
  | 5, 5 => [857, 1091, 1326, 1518, 1703, 1859, 2030, 2192, 2345]
  | _, _ => []
def bandRate (a cls j : ℕ) : ℕ := (bandRateRow cls j).getD (a - 1) 0
/-- the same for the part of a decade from qCutoff qIdx on -/
def partRateRow : ℕ → ℕ → List ℕ
  | 0, 1 => [5406, 6041, 7662, 8365, 12048, 12811, 17400, 18960, 23679]
  | 0, 2 => [2166, 3547, 4777, 6283, 6166, 6131, 5943, 5844, 6019]
  | 0, 4 => [2151, 2916, 3487, 4141, 5255, 5828, 6827, 8244, 9046]
  | 0, 5 => [1444, 2288, 2421, 2663, 3017, 3090, 3502, 4140, 3979]
  | 0, 7 => [827, 924, 1171, 1279, 1658, 1714, 2092, 2185, 2663]
  | 0, 9 => [513, 575, 678, 708, 828, 854, 1020, 1040, 1203]
  | 1, 1 => [9430, 10992, 14229, 15558, 22166, 23350, 30512, 31156, 38652]
  | 1, 2 => [3782, 5743, 8082, 10618, 10190, 9854, 9710, 10395, 10462]
  | 1, 4 => [3789, 5028, 6012, 7230, 9202, 9790, 11062, 13005, 13815]
  | 1, 5 => [2584, 4118, 4368, 4822, 5363, 5457, 5784, 6690, 6368]
  | 1, 7 => [1400, 1680, 2099, 2238, 2769, 2855, 3456, 3530, 4041]
  | 1, 9 => [802, 930, 1105, 1150, 1331, 1399, 1608, 1636, 1783]
  | 2, 1 => [11614, 12810, 16587, 18390, 26705, 28507, 39512, 41224, 54432]
  | 2, 2 => [4276, 6951, 9646, 12458, 11947, 11989, 11612, 11997, 12647]
  | 2, 4 => [4293, 5708, 6813, 8083, 10242, 11180, 12959, 15250, 16644]
  | 2, 5 => [2908, 4637, 4889, 5452, 6116, 6033, 6270, 7054, 7022]
  | 2, 7 => [1635, 1879, 2327, 2475, 3136, 3197, 3813, 3859, 4640]
  | 2, 9 => [928, 1038, 1236, 1285, 1546, 1550, 1784, 1768, 2047]
  | 3, 1 => [14631, 15857, 20744, 22735, 34176, 36344, 51353, 53498, 70240]
  | 3, 2 => [5075, 8223, 11725, 15009, 14729, 14177, 14381, 14868, 16015]
  | 3, 4 => [4273, 5522, 6694, 8214, 10792, 11785, 13813, 16848, 18041]
  | 3, 5 => [2933, 4493, 4835, 5285, 5815, 5842, 6435, 7549, 7313]
  | 3, 7 => [1581, 1818, 2270, 2443, 3123, 3231, 3883, 3995, 4743]
  | 3, 9 => [984, 1121, 1333, 1393, 1640, 1675, 1896, 1904, 2092]
  | 4, 1 => [14801, 16057, 21136, 23381, 34615, 36981, 51243, 53208, 70153]
  | 4, 2 => [5096, 8366, 11883, 15595, 15092, 14668, 14754, 15321, 16386]
  | 4, 4 => [5045, 6678, 8129, 9719, 12428, 13896, 16142, 19109, 20646]
  | 4, 5 => [3541, 5526, 5812, 6414, 7180, 7185, 7599, 8725, 8357]
  | 4, 7 => [1957, 2251, 2795, 3024, 3752, 3906, 4695, 4743, 5584]
  | 4, 9 => [1323, 1525, 1783, 1871, 2205, 2236, 2510, 2498, 2774]
  | 5, 1 => [10509, 12064, 15718, 17354, 25871, 26828, 35676, 37210, 46757]
  | 5, 2 => [3600, 5829, 8308, 11196, 10753, 10605, 10561, 11241, 11892]
  | 5, 4 => [3967, 5259, 6444, 8052, 10586, 11849, 14013, 16857, 18381]
  | 5, 5 => [2661, 4198, 4489, 4911, 5574, 5644, 6380, 7526, 7183]
  | 5, 7 => [1455, 1671, 2078, 2259, 2901, 3066, 3744, 3800, 4424]
  | 5, 9 => [901, 1043, 1240, 1313, 1538, 1564, 1809, 1838, 2031]
  | _, _ => []
def partRate (a cls q : ℕ) : ℕ := (partRateRow cls q).getD (a - 1) 0
def bandCerts : ℕ → ℕ → List (List ℕ)
  | 0, 1 => [[0x4d2], [0xe90392], [0x13904d2], [0x1890612], [0x1d90752], [0x2290892], [0x4f21390692], [0x2c90b12], [0x6321890852]]
  | 0, 2 => [[0x4da], [0x75a], [0x9da], [0x18a461b], [0x1da475a], [0x22a489a], [0x27a49da], [0x2ca4b1a], [0x31a4c5a]]
  | 0, 3 => [[0x4e3], [0x763], [0x9e3], [0x18b6624], [0x1db4763], [0x22b48a3], [0x27b49e3], [0x2cb4b23], [0x31b4c63]]
  | 0, 4 => [[0x4eb], [0x76b], [0x9eb], [0xc6b], [0xeeb], [0x22c68ab], [0x13eb], [0x2cc6b2b], [0x31c6c6b]]
  | 0, 5 => [[0x4eb], [0xec862b], [0x279124886b], [0x18d662b], [0x7759dac9d63ab1720a204d616b], [0x45ad1487e43c41daca104eb1958a204d61a4], [0x27d69eb35594209d63eb1758a204d61e4], [0x2cd6b2450427910c87883b59690a104eb1b58a204d6224], [0x18eb6322fad0487ab2f58dac510264]]
  | 1, 1 => [[0x9a40d2, 0x990192], [0x1d48224093, 0x1d20494152], [0x27483240d3, 0x1390352], [0x3148424112, 0x1890412], [0x3b484a4152, 0x1d904d2], [0x45485a4252, 0x22905d2], [0x4f486a42d2, 0x27906882050b244941ca], [0x5948714352, 0x16483a411286142ca], [0x63488143d2, 0x31908482848e2859424a]]
  | 1, 2 => [[0x9b40db, 0x9a419b], [0x1d6823609c, 0xe9261a], [0x27683360dc, 0x13a435b], [0x18a485a, 0x18a441b], [0xed24e91d48bb61db, 0x1da44d21650a204a6153], [0x8a92e6851025b, 0x22a45da], [0x9e935686262db, 0x27a469a], [0x5949db435b, 0x16523a911486142d3], [0x634a1343db, 0x31a48522890e485a6253]]
  | 1, 3 => [[0x9c60e4, 0x9b61a4], [0x1d8c2480a5, 0xea4623], [0x278c3480e5, 0x13b4364], [0x18b6863, 0x18b4424], [0xeda4ed9d6cbc81e4, 0x1db44db1698a204b815c], [0x8ad2e8c510264, 0x22b45e3], [0x9ed358c6382e4, 0x27b46a3], [0x5969dc6364, 0x165a3ad916c6262dc], [0x636a1463e4, 0x31b485b28d8e6c5b825c]]
  | 1, 4 => [[0x4eb, 0x9c81a4], [0x76b, 0xeb6624], [0x9eb, 0x9e31b209902480e4], [0x18c886b, 0x318c8482a4], [0x1dc69eb, 0xee32720b904c8164], [0x8b58b9051026b, 0x22c65e41d20a204c81e4], [0x4fac6c82eb, 0x27c66a42120b904c81e4], [0x59ac74836b, 0x16633b211906382e4], [0x63ac8483eb, 0x31c68642920e905c8264]]
  | 1, 5 => [[0x4eb, 0x4eb], [0xec862b, 0xec862b], [0x13d66ab, 0x13c862b], [0x18d686b, 0x63229713c88ab], [0x1dd69eb2f593ac7562eb14409ac3d616b, 0x1dd64eb1720a204d616b], [0x22d6bab47597aca104eb1b58a204d61a4, 0x116b2f21590a104eb1920a204c822b], [0x4fadad6a084f59f90f1076b2b214209d63e41d58a204d61eb, 0x4facd485eb1d58a204d61e4], [0xb35bbad648ae450427ad0487e43c41daccd65ab28413ac8d63ab1758a204d622b, 0x166b3b21890ac85082758dac510264], [0xc75c2ad910c64615a090f566ab2f216aca104eb2158b90510264, 0x18eb4321f90f107643558cac510264]]
  | 2, 1 => [[0x4da, 0x4d2, 0x9940ca], [0x75a, 0x752, 0x1d202940ca], [0x9da, 0x9d2, 0x272039410a], [0x18a239a, 0x1890612, 0x189024a], [0x1da045a, 0xed2, 0x7640b2049414a], [0x22a04da, 0x2290892, 0x452069020a], [0x27a059a, 0x13d2, 0x4f2079024a], [0x2ca065a, 0x2c90b12, 0x592089024a], [0x31a071a, 0x18d2, 0x63209902ca]]
  | 2, 2 => [[0x9b4163, 0x4da, 0x9a40d3], [0xeb4223, 0x75a, 0x1d482a60d3], [0x13b42e3, 0x9da, 0x4e41c20b24193], [0x62d0e684b611b, 0x18a461a, 0x31211a4252], [0x1db4463, 0x1da475a, 0x1d90a921650a204a6153], [0x8ad13685b625b, 0x22a489a, 0x45486a4213], [0x13da2cd0d6c4b61db, 0x27a29da, 0x9e43948724253], [0x165a32d0f6c5b625b, 0x2ca2b1a, 0xb2440488242d3], [0x18da38d106c5b625b, 0x63418a485a, 0x18c88e9124851024a]]
  | 2, 3 => [[0x9c616c, 0x4e3, 0x9b60dc], [0x1d6cbc61ec, 0x763, 0x3a9156c2b80dc], [0x13c62ec, 0x13a4923, 0x4e91c48b3619c], [0x6318e8c4c8124, 0x18b4623, 0x18b425b], [0x1dc446c, 0x1db4763, 0xeda1698a204b815c], [0x11622718b70520264, 0x22b48a3, 0x45686b621c], [0x13e22cd956ca204e4, 0x27b49e3, 0x4f687b625c], [0x2cc46631f20b70520264, 0x2cb4b23, 0x59688b625c], [0x18e239190905c8264, 0x63698b6863, 0x63689b62db]]
  | 2, 4 => [[0x4eb, 0x4eb, 0x9c80e4], [0x76b, 0x76b, 0x1d8c2c80e4], [0x13c67eb, 0x9eb, 0x4ed9c6cb481a4], [0x18d63a41b20a404d612b, 0xc6b, 0x18c6264], [0x77591906c82e414809903d616b, 0xeeb, 0xee316e0a204c8164], [0x116b2758b9052026b, 0x22c68ab, 0x458c6c8224], [0x27d65a42b214409c84ab1720a404d61e4, 0x27c69eb, 0x4f8c7c8264], [0x59accc862b1d20b9052026b, 0x2cc6b2b, 0x598c8c82e4], [0x31d672b2158b90520264, 0x31c6c6b, 0x638c9c82e4]]
  | 2, 5 => [[0x4eb, 0x4eb, 0x9d60e4], [0xed65eb, 0x772, 0x76b], [0x4f59f90f5666b, 0x13c8932, 0x4f21c90b561ab], [0xc64615a090f566ab, 0x18c8b72, 0x18d626b], [0xeeb5f90fac7562eb14809ac3e416b, 0x7759dac9d63ab1720a204d616b, 0xeeb1720a204d6164], [0x116b6f912ac75632b14809ac3d61a4, 0x22d68ab2f21590a104eb1958a204d61a4, 0x116b1b20a204c822b], [0x13f22d214409d63eb1b58bac52026b, 0x9f5a7acd485eb1d58a204d61e4, 0x13eb1f20c9051026b], [0x2ce466b2d594409d646b1d58bac52026b, 0x166b5959690a104eb1b58a204d6224, 0x59ac8d6264], [0x31e472b2f595aca204eb1f58cac52026b, 0xc75b1ad0c87ab2f58dac510264, 0x18eb2758b90510264]]
  | 3, 1 => [[0x4da, 0x9a40da, 0x4d2, 0x99208a], [0x75a, 0xea411a, 0x752, 0xe900ca], [0x9da, 0x27483240d2, 0x1390352, 0x139010a], [0x18a239a, 0x3148424112, 0x1890412, 0x189014a], [0x1da045a, 0x3b404a4152, 0x1d904d2, 0x1d9018a], [0x22a04da, 0x45445a4252, 0x22905d2, 0x22901ca], [0x27a059a, 0x4f406a42d2, 0x2790692, 0x2790208], [0x2ca065a, 0x5940724352, 0x2c90752, 0x2c90248], [0x31a071a, 0x63408203d2, 0x3190852, 0x31902c8]]
  | 3, 2 => [[0x4e2, 0x9b40db, 0x4da, 0x9a4093], [0x762, 0x1d6823609c, 0x75a, 0x1d208240d3], [0x9e2, 0x27683360db, 0x13a435a, 0x4e416209a40d3], [0xc62, 0x316843611b, 0x18a441a, 0x3120da4153], [0xee2, 0x3b684b615b, 0x1da24da, 0x7642120ba414a], [0x1162, 0x45685b425b, 0x22a25da, 0x11484c41a20a12492], [0x13e2, 0x4f686b42db, 0x27a469a, 0x9e42c20b90592], [0x1662, 0x596872435b, 0x2ca275a, 0xb243121110692], [0x18e2, 0x63688223db, 0x31a28522890e485a4252, 0xc643721310752]]
  | 3, 3 => [[0x4eb, 0x9c60e4, 0x9a4423, 0x4d21650a204b605c], [0x76b, 0x1d8c2480a5, 0xea4623, 0xeb40dc], [0x13c646c, 0x13b46a3, 0x13b4363, 0x13a458a2a514209b60dc], [0x18c65ac, 0x18b4863, 0x18b4423, 0x6291b489b611c], [0x1dc46ac, 0xeda4ed1d6cbc61e4, 0x1db44e3, 0x7692148ba439b], [0x22c47eb, 0x8b10b6c520264, 0x22b45e3, 0x22a4992349142099449b], [0x27c48eb, 0x4f886b62e4, 0x27b46a3, 0x9e92c48b9259b], [0x59893c666c, 0x5988736364, 0x2cb4763, 0xb29314912469b], [0x31c4b2b, 0x63888343e4, 0x31b485b28d8e6c5b625b, 0xc693768510253]]
  | 3, 4 => [[0x4f2, 0x4eb, 0x4eb, 0x4db1698a204c805d], [0x772, 0x76b, 0xeb6624, 0xec60e4], [0x13c68f2, 0x9eb, 0x4f18d904c8124, 0x9db2c994209c80e4], [0x31acb563ab14c09ac3d612b, 0x18c686b, 0x318c8482a4, 0x62d9b6c9c8124], [0xeeb3558c9053026b, 0x1dc6a6b, 0xee32720b904c8164, 0x76da16cbb63a4], [0x8b59faca304eb1d58b9053026b, 0x8b58b9052026b, 0x22c65e41d20a204c81e4, 0x22b699b34d94209a64a4], [0x4fad1d65eb1b58b9053026b, 0x13eb1b20b90520264, 0x27c66a42120b904c81e4, 0x9ed2c6cba45a4], [0x2cd69eb3358c9053026b, 0x2cd63a41b20c90520264, 0x16633b211906382e4, 0xb2d316d1366a4], [0x63ad65672b2b214609d63eb1b58bac53026b, 0x63ac856264, 0x31c68632920e905c8264, 0xc6d378c51025c]]
  | 3, 5 => [[0x4eb, 0x4eb, 0x4eb, 0x4e4], [0xed65eb, 0x772, 0xec862b, 0xed60eb], [0x27ad1d662b, 0x13c88b2, 0x13c886b, 0x13d6124], [0x18e45ab28c13ac7562eb14c09c83e4132, 0x18d6872, 0x31ac8562ab, 0x6321b907482ab], [0x3bc8d565ab28c13ac7e42eb14c09ac3e416b, 0xeeb4f597ac7562eb14809ac3d616b, 0xeeb2758bac4d616b, 0x771a190bc83ab], [0x45c8fd67983b599acad65182758fac6d62eb14c09ac3e41a4, 0x22d6bab47597aca204eb1b58a404d61a4, 0x8b597909c84ab, 0x8b22690d4842b], [0x4fc91c88b22d594609d63f21958a604d61eb, 0x9f5b5ad4209eb3f21e40ec872b3159590a204eb1f58eac52026b, 0x4facd485eb1d58a204d61eb, 0x9f1ac90bb65ab], [0x16724f5a5c8c5656b28c13ac7d63ab1758a604d6232, 0x166b775ac914209eb4121e40ed666b2d594409d646b1d58bac52026b, 0x59aced646b1958a204c8224, 0xb31b1911486ab], [0xc792cad556a184f5a2acf3076b35597aca304f21f58cac53026b, 0x31d70b21f58cac52026b, 0x18eb4321f90f1076b2558dac510264, 0xc71b7ac510264]]
  | 4, 1 => [[0x4da, 0x9a40da, 0x4d2, 0x9900ca], [0x75a, 0xea411a, 0x752, 0x1d202900ca], [0x9da, 0x13904da, 0x9d2, 0x4e407202140ca], [0x18a239a, 0x189061a, 0x1890412, 0x189024a], [0x1da045a, 0x1d9075a, 0x1d904d2, 0x7640b2049014a], [0x22a04da, 0x229089a, 0x22905d2, 0x45206901ca], [0x27a059a, 0x4f406942d2, 0x2790692, 0x4f20790248], [0x2ca065a, 0x5940714352, 0x2c90752, 0x2c90448], [0x31a071a, 0x63408103d2, 0x3190852, 0x63209902c8]]
  | 4, 2 => [[0x9c40a3, 0x9b4163, 0x4da, 0x9a40d3], [0x1d882460a4, 0xeb4223, 0x75a, 0x1d482a40d3], [0x27882c60e4, 0x13b42e3, 0x13a24da, 0x4e41c20b24192], [0x18c41a3, 0x62d0e684b611b, 0x18a061a, 0x31211a4252], [0x1dc4223, 0xeda22d0b6c3b615b, 0x1da075a, 0x1d90a921650a204a4152], [0x22c4263, 0x8ad13685b425b, 0x22a089a, 0x45486a4212], [0x27c42e3, 0x13da2cd0d684b61db, 0x27a09da, 0x9e43948724252], [0x2cc4323, 0x165a32d0f685b625b, 0x2ca0b1a, 0xb244048824252], [0x31c4363, 0x18da38d10685b625b, 0x63418a285a, 0x18c88e9124851024a]]
  | 4, 3 => [[0x9d60ac, 0x9c616c, 0x4e3, 0x9b40dc], [0x1d8c94636c, 0xeb45eb, 0xea4623, 0x1d682b60dc], [0x4f1988c8d812c, 0x13c42ec, 0x13b44e3, 0x4ed076c2360dc], [0x318cf561ac, 0x6310e8c4c8124, 0x18b4623, 0x18b425b], [0x3b892561ec, 0xee22318b903c8164, 0x1db4763, 0xeda1698a204b615b], [0x45895d622c, 0x11622718b6c510264, 0x22b48a3, 0x45686b621b], [0x9f1318d1d63ac, 0x13e22d18d8c4c81e4, 0x4f693b46a3, 0x4f687b625b], [0xb3137ac5c82ac, 0x2cc46631f18b6c510264, 0x2cb4b22, 0x59688b625b], [0x31c4f635958b90510264, 0x18e2391908c5c8264, 0x63698b4863, 0x63689b62db]]
  | 4, 4 => [[0x4f2, 0x4eb, 0x4eb, 0x9c60e4], [0x772, 0xec65eb, 0x76b, 0x1d8c2c80e4], [0x13d6632, 0x13c67eb, 0x9eb, 0x278c3c8124], [0x18d67b2, 0x18d63a41b20a204d612b, 0xc6b, 0x18c6264], [0x1dd6932, 0xeeb28413ac51026b, 0x1dc676b, 0xee316e0a204c8164], [0x8b5abacfc87883b597ac9d642b1d58bac51026b, 0x22d662b1b20b9051026b, 0x22c68ab, 0x458c6c8224], [0x4fad8d68eb39597aca104eb1958b9051026b, 0x4facb563641720a204c81e4, 0x27c69eb, 0x9ed398c748264], [0x59adbd6a2b3f19e20ed662b2b214209c846b1f58b9051026b, 0x2cd666b1f58b9051026b, 0x2cc6b2b, 0xb2d408c8482e4], [0x63adec6eeb57229914109eb3f21e20ec86eb2f594209d63eb1b58bac51026b, 0x31d68ab2558c90510264, 0x638d8c686b, 0x63889c82e4]]
  | 4, 5 => [[0x4eb, 0x4eb, 0x4eb, 0x4eb], [0x1daccc862b, 0xed65eb, 0x772, 0x76b], [0x13e462b, 0x4f59f90f5666b, 0x13d656b, 0x9eb], [0x6391e20ed66ab31595aca104eb2358eac5d628813588ac348124, 0x31ad16436b14409ac3d6164, 0x18d662b, 0x31ac51026b], [0xeeb6d922acfd67883b599acb565082758eac5d628813588903d6164, 0xef228413ac7d632b14409ac3d6164, 0x1dd67eb2b214209d63ab1758a204d616b, 0xeeb1920a204d6164], [0x8b5c1c94c8a084f5a2acfd67883b598acad65082758fac6d62eb14409903d61a4, 0x22c90b22f594209d63eb1b58a204d61a4, 0x22d68ab2f21590a104eb1f58a204d61ab, 0x22d63a41720a204c822b], [0x13eb975c79231116b8592bc90567883b59aacbd656b28413ac7d636b1790a204c81eb, 0x4fadfc8fa47b23c21de462b2b594209d63eb1958a204d61eb, 0x4fad548a084f59aaca104eb1f58bac51026b, 0x13eb1f20c9051026b], [0x59c9bc8db24559facf1076b37599acb5650827591ac7d636b1758a204c822b, 0x59ae3c917233596aca104eb1d58bac51026b, 0x2cd6b2b2f21690a104eb1b58a204d6224, 0xb3592ac510264], [0x18f27b5bc21de4aeb535a8213e47eb3c41dacd565eb2b594209d63eb1b58bac51026b, 0x31d73f23f21e20ed66eb31595aca104eb1d58bac51026b, 0x63adac8ce36322fad0487883b59790a104eb1d58bac510264, 0x18eb2b58b8c510264]]
  | 5, 1 => [[0x9900ca, 0x9a419a, 0x4d2, 0x132019004a], [0x1d2021408a, 0xe9061a, 0xe90392, 0x1d20210088], [0x27203140ca, 0x13a035a, 0x13904d2, 0x27203100c8], [0x312041410a, 0x18a041a, 0x1890612, 0x3120410108], [0x3b2049414a, 0x1da04da, 0x1d90752, 0x3b20490148], [0x452059024a, 0x22a05da, 0x45211105d2, 0x4520590248], [0x4f206902ca, 0x27a069a, 0x4f21390692, 0x4f206902c8], [0x592071034a, 0x16503a911486142d2, 0x2c90b11, 0x5920710348], [0x63208103ca, 0x31a08512890e485a4252, 0x6321890852, 0x63208103c8]]
  | 5, 2 => [[0x9a40d3, 0x9b41a3, 0x4da, 0x9a20d2, 0x13202900d2, 0x4c8], [0x1d48226093, 0xea4622, 0xe9061a, 0x1d44224092, 0x748104052019008a, 0x748], [0x1390692, 0x13b43a3, 0x13a04da, 0x1390692, 0x9c816406202100ca, 0x9c8], [0x3121090652, 0x18b4463, 0x18a061a, 0x3121090652, 0x3120710148, 0xc48], [0xec84e41d20ba41d2, 0x1db4563, 0x1da075a, 0xec84e41d20ba41d1, 0x1d90450, 0xec8], [0x8a42e48510252, 0x22b4623, 0x22a089a, 0x8a42e40510252, 0x8a41320590248, 0x1148], [0x9e435486142d2, 0x13da38d106c5b425b, 0x4f413a269a, 0x9e435406122d1, 0x13c82c40d204901c8, 0x13c8], [0xb243b21624312, 0x59690b4523, 0x2ca0b1a, 0xb243b21620312, 0x16483240f20590248, 0x1648], [0x63221243d2, 0xc6d2468aa450826d8e6c5b625b, 0x63418a085a, 0x63221203d1, 0x18c83841020590248, 0x18c8]]
  | 5, 3 => [[0x9b60dc, 0x9c61ac, 0x4e3, 0x9b40db, 0x9a215a, 0x4d0, 0x990088], [0x1d6823809c, 0x76b, 0xeb43e3, 0xeb411b, 0xe905da, 0xe90352, 0xe90108], [0x13a469b, 0x13c63ac, 0x13b4563, 0x13a269a, 0x13a02da, 0x1390451, 0x1390148], [0x31490a465b, 0x18c646c, 0x18b4623, 0x18a085a, 0x18a039a, 0x1890591, 0x1890188], [0xed24e91d48bb61db, 0x1dc456c, 0x1db47e3, 0x3b413a275a, 0x1da045a, 0x1d90691, 0x1d90208], [0x8ad0b4c51025b, 0x22c462c, 0x22b48a3, 0x11505cd0b4851025b, 0x8a81344592252, 0x22907d0, 0x2290248], [0x4f686a62db, 0x13e239190905c6264, 0x27b4aa2, 0x9e835686a42da, 0x9e81620a104d2, 0x4f211905d1, 0x27902c8], [0x596872635b, 0x598904652c, 0x59697b4823, 0xb283b4163435b, 0x16503288f445a2252, 0x5921390650, 0x2c90308], [0x634a1343db, 0xc71248cab65082720e905c8264, 0x31b4d62, 0xc6842688243da, 0x18d038890445a2251, 0x6321610710, 0x3190348]]
  | 5, 4 => [[0x9b6364, 0x4eb, 0x4eb, 0x9c60e4, 0x9b4163, 0x4da, 0x9a0092, 0x990108, 0x4c8], [0xeb64e4, 0xec866b, 0x76b, 0xeb4523, 0x762, 0x75a, 0xea0112, 0xe90108, 0x748], [0x13b66a4, 0x13c686b, 0x9eb, 0x13b46a3, 0x13b4363, 0x13a045a, 0x1390651, 0x1390248, 0x9c8], [0x316d0b6664, 0x63594209d6324144099045616b, 0x18c66ab, 0x18b48a3, 0x18b43e3, 0x18a059a, 0x18a0191, 0x1890308, 0xc48], [0xedb4ed9d6cbc81e4, 0x3bacc563641720a204d616b, 0x1dc67eb, 0x3b694b47e3, 0x1db2463, 0x1da069a, 0x3b212201d2, 0x1d90388, 0xec8], [0x8b18b70510264, 0x45accc85a42b214209d63641920a204d61a4, 0x22c68ab, 0x8b10c68510264, 0x22b2563, 0x22a07da, 0x45215a0210, 0x2290408, 0x1148], [0x4f8c6b82e4, 0x4fad0d656428413ac7483641720a204d61e4, 0x27c6aab, 0x4f88746263, 0x9ed186873429b, 0x27a08d9, 0x9e431211a0251, 0x27904c8, 0x13c8], [0x598c738364, 0x59ad2d65e42b214209d63a41920b9051026b, 0x2cc6b6b, 0x59888462e4, 0x165a32d0f685b225b, 0x59413a065a, 0x5921ba02d0, 0x2c90548, 0x1648], [0x636e1463e4, 0xc75aa913d666b1d58b9051026b, 0x18e36b58b90510264, 0x63889363e3, 0x636903449a, 0x31a0b19, 0x6321ea0311, 0x3190608, 0x18c8]]
  | 5, 5 => [[0x4eb, 0x13908d63eb1958a204d61a4, 0x4eb, 0x4eb, 0x4e3, 0x4e2, 0x4d9, 0x4d0, 0x4c8, 0x4c8], [0x76b, 0xed6624, 0xec862b, 0x76b, 0x76b, 0x762, 0x759, 0x750, 0x748, 0x748], [0x9eb, 0x13d68ab3c41dacd565eb2b214209d63e41d58bac51026b0f205902480e4, 0x13d65eb, 0x13c66eb, 0x9eb, 0x9e2, 0x9d9, 0x1390511, 0x9c8, 0x9c8], [0xc6b, 0x18d6ae450427ad1488243c41d90dd666b2f594209d64241f58dac5d62881358890348124, 0x18d666b, 0x18c686b, 0x18c43a4, 0xc62, 0xc59, 0xc50, 0xc50, 0xc48], [0xeeb, 0x3bad9c8c88635acad4109eb475a090f1076b33595aca104e42358eac6562eb1440990448164, 0x775a1acb484eb1d20bac4d616b, 0x1dc6a6b, 0x1dc446b, 0xee2, 0x1db021a, 0xed0, 0xec8, 0xec8], [0x8b58b9051026b, 0x45adec6f087723aada48c88635acad4109e44b5a290fc87883b599acb5650827590ac75632b1758a204c81a4, 0x8b5a2acbc85082758f9075632b14409904561a4, 0x45ac7d626b, 0x22c45ab, 0x1162, 0x22a061a, 0x22a0410, 0x1150, 0x1148], [0x4fac6c82eb, 0x13eb8c445adec8f08775b5919c8c88635ac91548a084f5a4910d67e43c41dacd565eb2b594209d642b1b58bac510264, 0x9f5aeacfc87883b59690a104e41d58bac51026b, 0x4fac8d6224, 0x27c462b, 0x27b28e2, 0x27b22da, 0x27a04d0, 0x27907c8, 0x13c8], [0x59ac74836b, 0xb3256ae4491888b5be91e10eeb6d5b2218d6b6457229914109e4495a2ad0567883b59aacc565a42b594209d63eb1b58bac510264, 0x59adad68643c41dacbd64e41f58dac51026b, 0xb3594ac510264, 0x5988d462e4, 0x2cb29e2, 0x2ca0dda, 0x2ca0550, 0x2c908d0, 0x1648], [0x63ac8483eb, 0x18eba7251928113eb8f1c6222d6fe47843badb56c886322e91656a64504279135692b455a0acf1076b33597acad650827590907d636b1958bac510264, 0x31d6e2b50427acf1076b2f594209c846b1f58cac51026b, 0x18eb2d58c90510264, 0x31c486b, 0x31b2b22, 0x31b0399, 0x31a0610, 0x3190608, 0x18c8]]
  | _, _ => []
def partCerts : ℕ → ℕ → List (List ℕ)
  | 0, 1 => [[0x252], [0x392], [0x4d2], [0x612], [0x752], [0x892], [0x1390692], [0xb12], [0x1890852]]
  | 0, 2 => [[0xd2], [0x152], [0x1d2], [0x252], [0x2d2], [0x352], [0x3d2], [0x452], [0x4d2]]
  | 0, 4 => [[0x35b], [0x4db], [0x69a], [0x85a], [0x13a45db], [0xb9a], [0xd5a], [0x1da48da], [0x109a]]
  | 0, 5 => [[0x19b], [0x25b], [0x35b], [0x41b], [0x4db], [0x5db], [0x69b], [0xea459b], [0x85a]]
  | 0, 7 => [[0x264], [0x3a4], [0x4e4], [0x624], [0x763], [0x8a3], [0x9e3], [0xb23], [0xc63]]
  | 0, 9 => [[0x4c81ab], [0x3ab], [0x4eb], [0x62b], [0x76b], [0x8ab], [0x9eb], [0xb2b], [0xc6b]]
  | 1, 1 => [[0x4a4092, 0x494112], [0x392, 0x392], [0x4d2, 0x4d2], [0x612, 0x612], [0x752, 0xe90392], [0x1124252, 0x1110452], [0x13a42d2, 0x13904c81a50a204941ca], [0x1624312, 0x1610592], [0x18a4392, 0x18906082050c2851024a]]
  | 1, 2 => [[0xd2, 0xd2], [0x2a4093, 0x152], [0x3a40d3, 0x1d2], [0x4a4112, 0x252], [0x5a4152, 0xb2449414a], [0x6a4252, 0xd284941ca], [0x7a42d2, 0x1e50b244941ca], [0x8a4212, 0x11286142ca], [0x9a4252, 0x2648e2859424a]]
  | 1, 4 => [[0xd485b609b, 0x1a50a204a411b], [0x9a439b, 0x4da], [0x1a683360dc, 0x69a], [0x85a, 0x85a], [0x4e91d48bb61db, 0x13948da], [0x2e6851025b, 0x172451a], [0x35686262db, 0x1aa45921c90a204a61d3], [0x1db435b, 0x1da465a], [0x21343db, 0x21247122490d48510253]]
  | 1, 5 => [[0x19b, 0x19b], [0x25b, 0x4a615b], [0x35b, 0x35b], [0x41b, 0x41b], [0x9b61db, 0x4d21650a204a6153], [0xbb425b, 0x5da], [0xd3429b, 0x69a], [0xeb42db, 0x3a911486142d3], [0x10b431b, 0x8522890e485a6253]]
  | 1, 7 => [[0x4c80a4, 0x4b6124], [0x3a4, 0x3a4], [0x9b63e4, 0x4e3], [0x624, 0x623], [0x1d6cbc81e4, 0x763], [0x1146264, 0x8a3], [0x13c62e4, 0x13b64db1ad8a204b81dc], [0x1646324, 0x2c6cb26553284136c6b62dc], [0x18c63a4, 0x18b661b20d8c7051025c]]
  | 1, 9 => [[0x4c81eb, 0x4c8124], [0x3ab, 0x3a4], [0x4eb, 0x4e4], [0x62b, 0x624], [0x76b, 0x3b20e904c8164], [0x8ab, 0x22908c8224], [0x13d62eb, 0x13c84e41b20a204c81e4], [0xb2b1920a204c8224, 0x164859c28413906c82a4], [0xc6b1d20d90510264, 0x18c86242120c90510264]]
  | 2, 1 => [[0x25a, 0x252, 0x4940ca], [0x39a, 0x392, 0xe28214089], [0x4da, 0x4d2, 0x99018a], [0x61a, 0x612, 0xc1410a], [0x75a, 0x752, 0x1d2049414a], [0x89a, 0x892, 0x222059020a], [0x9da, 0x9d2, 0x272069024a], [0xb1a, 0xb12, 0x2c207102ca], [0x18a059a, 0xc52, 0x312081034a]]
  | 2, 2 => [[0xda, 0xd2, 0xca], [0x15a, 0x152, 0x2940ca], [0x1da, 0x1d2, 0x39410a], [0x25a, 0x252, 0x24a], [0x2da, 0x2d2, 0xb2049414a], [0x35a, 0x352, 0x69020a], [0x3da, 0x3d2, 0x79024a], [0x45a, 0x452, 0x89024a], [0x4da, 0x4d2, 0x9902ca]]
  | 2, 4 => [[0xd48636123, 0x35a, 0x6a40d3], [0x9b41e3, 0x4da, 0x13482a60d3], [0xd342a3, 0x69a, 0x1a20aa4193], [0x42d0c6c4b611b, 0x85a, 0x4241d20c24113], [0x13b43a3, 0x9da, 0x4e90a204a6153], [0x5cd116c52025b, 0xb9a, 0xb921850a20494213], [0x3568a204db, 0x1aa481a, 0x3548724253], [0xeda2cd0e6c52025b, 0x1da48da, 0x3b488242d3], [0x4268cb43db, 0x2124a1a, 0x849124851024a]]
  | 2, 5 => [[0x1a3, 0x19b, 0x324093], [0x12d856c1b609c, 0x25b, 0x948226092], [0x363, 0x35b, 0xd482a60d3], [0x423, 0x41b, 0x10483a6113], [0x4e3, 0x4da, 0x13484a6153], [0x176863625b, 0x5da, 0xb94492], [0x69a1cd8a404b61db, 0x69a, 0x3490b28510253], [0x3ad106c5b625b, 0x75a, 0x1d486142d3], [0x42d126c63625b, 0x85a, 0x2148714352]]
  | 2, 7 => [[0x4c812c, 0x263, 0x4b60dc], [0x3ac, 0x3a4, 0xe6c23809b], [0x9b646c, 0x4e3, 0x9b60dc], [0x62316e0a404c8124, 0x623, 0xc3611c], [0x1d8c6b8324, 0x763, 0x1d684b815c], [0x4518f90520264, 0x8a3, 0x89a1698a204a621c], [0x278c8c82e4, 0x9e3, 0x27686b625c], [0x5919390648264, 0xb23, 0x2c687362dc], [0x63196907482a4, 0x18b6863, 0x62d106c510253]]
  | 2, 9 => [[0x4c81eb, 0x26b, 0x4c80e4], [0x3ab, 0x3ab, 0xe902480a4], [0x4eb, 0x4eb, 0x9c81a4], [0x62b1720a404d612b, 0x62b, 0xc48124], [0x1dac6c82e414809903d616b, 0x76b, 0x1d8c4c8164], [0x4558fac52026b, 0x8ab, 0x8a316e0a204b8224], [0x13d646b1720a404d61e4, 0x9eb, 0x278c6c8264], [0x16564eb1920b9052026b, 0xb2b, 0x2c8c7482e4], [0xc6b2d58eac520264, 0xc6b, 0x631909051025c]]
  | 3, 1 => [[0x25a, 0x4a409a, 0x252, 0x49404a], [0x39a, 0x39a, 0x392, 0x71408a], [0x4da, 0x4da, 0x4d2, 0x9940ca], [0x61a, 0x61a, 0x612, 0xc1210a], [0x75a, 0x75a, 0x752, 0xe9014a], [0x89a, 0x1122252, 0x892, 0x111018a], [0x9da, 0x13a22d2, 0x9d2, 0x13901c8], [0xb1a, 0x1624312, 0xb12, 0x1610208], [0x18a059a, 0x18a2392, 0x1890612, 0x1890248]]
  | 3, 2 => [[0xda, 0xda, 0xd2, 0xca], [0x15a, 0x2a4093, 0x152, 0x29408a], [0x1da, 0x3a40d2, 0x1d2, 0x3940ca], [0x25a, 0x4a4112, 0x252, 0x24a], [0x2da, 0x5a4152, 0x2d2, 0x2ca], [0x35a, 0x6a4252, 0x352, 0x349], [0x3da, 0x7a42d2, 0x3d2, 0x3c8], [0x45a, 0x45a, 0x452, 0x448], [0x4da, 0x4da, 0x4d2, 0x4c8]]
  | 3, 4 => [[0x363, 0x6b40db, 0xd484a411b, 0xd204a4053], [0x4e3, 0x136823609c, 0x4da, 0x9a40d3], [0x6a2, 0x69a, 0x69a, 0xd24113], [0x862, 0x85a, 0x85a, 0x2120b24113], [0x9e2, 0x9da, 0x13a445a, 0x2720d2414a], [0xba2, 0x2e6852025b, 0x172451a, 0x5c41e20b12492], [0xd62, 0x35686342db, 0x1aa459a, 0x35211a41ca], [0xee2, 0x1db435b, 0x1da465a, 0x7642720e905d2], [0x10a2, 0x21343db, 0x21247122490d48510252, 0x8442b210107d2]]
  | 3, 5 => [[0x1a3, 0x19b, 0x19a, 0x324053], [0x263, 0x96c1b609c, 0x25a, 0x4a4093], [0x363, 0x35b, 0x35a, 0x6a40d3], [0x423, 0x41b, 0x41a, 0x2050d28594292], [0x4e3, 0x9b41db, 0x4da, 0x1328792392], [0x5e3, 0xbb425b, 0x5da, 0xb92492], [0x6a3, 0xd3429b, 0x69a, 0xd10552], [0x762, 0xeb42db, 0x75a, 0xe905d2], [0x862, 0x10b431b, 0x8522890e485a4252, 0x1090692]]
  | 3, 7 => [[0x26c, 0x4c60a4, 0x4b6124, 0x4b605c], [0x3ac, 0x3a4, 0x3a3, 0x73609c], [0x4ec, 0x4e3, 0x4e3, 0x9b60dc], [0x62c, 0x623, 0x623, 0xc3611c], [0x76b, 0x1d6cbc61e4, 0x763, 0xea454a28413487a439b], [0x8ab, 0x1146264, 0x8a3, 0x4491828ba449b], [0x13c662c, 0x13c62e4, 0x13b44db1ad8a204b61dc, 0x2748e2459b], [0xb2b, 0x1646324, 0x16345a3, 0x162461b], [0xc6b, 0x18c63a4, 0x18b461b20d8c6c51025b, 0x31491a46db]]
  | 3, 9 => [[0x272, 0x26b, 0x4c8124, 0x4c805d], [0x3ab, 0x3ab, 0x3a4, 0x7480a4], [0x4f2, 0x4eb, 0x4e4, 0x9c80e4], [0x1890bd63ab14c09ac3d612b, 0x62b, 0x624, 0xc48124], [0x76b2558dac53026b, 0x76b, 0x3b18e904c8164, 0xeb6552284136c7b63a4], [0x4559590a304eb1d58b9053026b, 0x8ab, 0x1146464, 0x44d984cbb64a4], [0x13d662b2358b9053026b, 0x4f58b90520264, 0x13c64e41b20a204c81e4, 0x276ce365a4], [0x2cacdd65182758c9053026b, 0x5958c90520264, 0x59196907c82e4, 0x1636624], [0x31acf3076b2b214609d63eb1b58bac53026b, 0xc6b1d20d90520264, 0x18c66242120c90510264, 0x316d1b66e4]]
  | 4, 1 => [[0x25a, 0x4a409a, 0x252, 0x4900ca], [0x39a, 0x39a, 0x392, 0xe2021408a], [0x4da, 0x4da, 0x4d2, 0x99018a], [0x61a, 0x61a, 0x612, 0xc1210a], [0x75a, 0x75a, 0x752, 0x1d2049014a], [0x89a, 0x89a, 0x892, 0x4440b2049018a], [0x9da, 0x13a22d2, 0x9d2, 0x2720690248], [0xb1a, 0x1624312, 0xb12, 0x2c207102c8], [0x18a059a, 0x18a2392, 0x1890612, 0x3120810348]]
  | 4, 2 => [[0xda, 0xda, 0xd2, 0xca], [0x15a, 0x15a, 0x152, 0x2900ca], [0x1da, 0x1da, 0x1d2, 0x7202140ca], [0x25a, 0x4a4112, 0x252, 0x24a], [0x2da, 0x2da, 0x2d2, 0xb2049014a], [0x35a, 0x1a48b28510252, 0x352, 0x6901ca], [0x3da, 0x3da, 0x3d2, 0x790248], [0x45a, 0x45a, 0x452, 0x448], [0x4da, 0x4da, 0x4d2, 0x9902c8]]
  | 4, 4 => [[0x6c60a3, 0xd48634123, 0x35a, 0x6a40d3], [0x13881c60a4, 0x4e2, 0x4da, 0x13482a40d3], [0x1a68746124, 0x6a2, 0x69a, 0x1a20aa4192], [0x10c41a3, 0x42d0c684b611b, 0x85a, 0x10a4252], [0x13c41e3, 0x9da1cd0b6c3b615b, 0x13a25da, 0x4e90a204a4152], [0x1744263, 0x5cd116851025b, 0xb9a, 0xb921850a20494212], [0x1ac42a3, 0xd5a28d0c684b61db, 0x1aa081a, 0x3548724252], [0x1dc42e3, 0x1db4592284136863425b, 0x1da08da, 0x3b48824252], [0x428864625b, 0x4268cb43db, 0x2120a1a, 0x849124851024a]]
  | 4, 5 => [[0x1a3, 0x1a3, 0x19a, 0x324093], [0x263, 0x12d856c1b609c, 0x25a, 0x948226093], [0x6c6124, 0x363, 0x35a, 0xd482a40d3], [0x846163, 0x10684b611b, 0x41a, 0x10483a4113], [0x9c61a3, 0x26d0a6c3b615b, 0x4da, 0x13484a4152], [0xbc61e3, 0x176863425b, 0x5da, 0xb92492], [0xd44223, 0x69a1cd0a204b61db, 0x69a, 0x3490b28510252], [0xec4263, 0x3ad10685b625b, 0x75a, 0x1d486142d2], [0x218851025b, 0x42d126863625b, 0x85a, 0x2148714352]]
  | 4, 7 => [[0x26c, 0x4c612c, 0x263, 0x4b60dc], [0x3ac, 0x3ac, 0x3a3, 0xe6c23809c], [0x9d812c, 0x4eb, 0x4e3, 0x9b60dc], [0x62c, 0x62b, 0x623, 0xc3611c], [0xec65ac, 0x1d8c6b6324, 0x763, 0x1d684b615b], [0x115622c, 0x4518f8c510264, 0x8a3, 0x89a1698a204a621b], [0x4f19e20ed622c, 0x278c8c62e4, 0x13b46a3, 0x27686b625b], [0x16562ac, 0x591938c646264, 0xb22, 0x2c687362db], [0x6358c90510264, 0x631968c7462a4, 0x18b4863, 0x62d106c510253]]
  | 4, 9 => [[0x272, 0x9903d60eb, 0x26b, 0x4c80e4], [0x3b2, 0x3ab, 0x3ab, 0xe902480a4], [0x4f2, 0x4eb, 0x4eb, 0x9c80e4], [0x632, 0x62b, 0x62b, 0xc48124], [0x772, 0x76b, 0x76b, 0x1d8c4c8164], [0x11566ab2b214209d642b1d58bac51026b, 0x4558fac51026b, 0x8ab, 0x4518b704b8224], [0x4f598aca104eb1958b9051026b, 0x13d646b1720a204c81e4, 0x9eb, 0x278c6c8264], [0x16568a43f19e20ed662b2b214209c846b1f58b9051026b, 0xb2b2758c9051026b, 0xb2b, 0x2c8c7482e4], [0x6359e20ec86eb2f594209d63eb1b58bac51026b, 0xc6b2d58eac510264, 0x18c686b, 0x631909051025c]]
  | 5, 1 => [[0x49408a, 0x4a411a, 0x252, 0x49008a], [0xe2021408a, 0x39a, 0x392, 0xe20210088], [0x13202940ca, 0x4da, 0x4d2, 0x13202900c8], [0x60a, 0x61a, 0x612, 0x608], [0x1d2041414a, 0xe9061a, 0x752, 0x1d20410148], [0x111024a, 0x112245a, 0x11105d2, 0x1110248], [0x13902ca, 0x13a04d21a90a204a41d2, 0x1390692, 0x13902c8], [0x161030a, 0x162059a, 0xb11, 0x1610308], [0x189038a, 0x18a06122090c48510252, 0x1890852, 0x1890388]]
  | 5, 2 => [[0xca, 0xda, 0xd2, 0x19004a], [0x29408a, 0x15a, 0x152, 0x290088], [0x3940ca, 0x1da, 0x1d2, 0x3900c8], [0x49410a, 0x25a, 0x252, 0x490108], [0x59414a, 0x1648a204a4152, 0x2d2, 0x590148], [0x69024a, 0x1a909483a4191, 0x352, 0x690248], [0x7921ca, 0x1e90b444a41d2, 0x3d2, 0x7901c8], [0x89020a, 0x11486142d2, 0x452, 0x890208], [0x99024a, 0x2690e485a4252, 0x4d2, 0x990248]]
  | 5, 4 => [[0x352, 0x363, 0x35a, 0xd20524093, 0xd202900d2, 0x348], [0x4d2, 0x9a4463, 0x4da, 0x1348224092, 0x1320390112, 0x4c8], [0x692, 0xd34323, 0x69a, 0x692, 0x68814406202100ca, 0x688], [0x1090652, 0x10b43e3, 0x85a, 0x1090652, 0x4240c20490108, 0x848], [0x4e41d20ba41d2, 0x13b4463, 0x13a05da, 0x4e41d20ba41d1, 0x1390390, 0x9c8], [0x2e48510252, 0x1734563, 0x172071a, 0x2e40510252, 0x5c41120510248, 0xb88], [0x35486142d2, 0x1ab4623, 0x1aa081a, 0x35406122d1, 0x3520a104c8, 0xd48], [0x3b21624312, 0x1db4663, 0x1da08da, 0x3b21620312, 0xec82c40e20510248, 0xec8], [0x21243d2, 0x4268f1075a24d8d6c51025b, 0x2120a1a, 0x21203d1, 0x4220c903c8, 0x1088]]
  | 5, 5 => [[0x192, 0x1a3, 0x19a, 0x192, 0x3100d2, 0x188], [0x9481a4093, 0x263, 0x25a, 0x4a40d2, 0x124052019008a, 0x248], [0x352, 0x363, 0x35a, 0x352, 0x352, 0x348], [0x412, 0x423, 0x41a, 0x412, 0x410, 0x408], [0x9a41d2, 0x4e3, 0x4da, 0x9a41d1, 0x2640a20390148, 0x4c8], [0xba4252, 0x5e3, 0x5da, 0xba4212, 0x1720610248, 0x5c8], [0x692, 0x34d106c5b425b, 0x69a, 0xd22291, 0x6881c40a204901c8, 0x688], [0xea42d2, 0xeb44a3, 0x75a, 0xea22d2, 0x3a41020590248, 0x748], [0x10a4312, 0x10b450826d8e6c5b625b, 0x85a, 0x10a2311, 0x4241220610248, 0x848]]
  | 5, 7 => [[0x4b609c, 0x4c812c, 0x263, 0x4b409c, 0x4a411a, 0x251, 0x490088], [0x39b, 0x3ac, 0x3a3, 0x39a, 0x39a, 0x392, 0x7100c8], [0x4db, 0x4ec, 0x4e3, 0x4da, 0x4da, 0x4d1, 0x990108], [0x61b, 0x62c, 0x623, 0x61a, 0x61a, 0x611, 0xc10188], [0x1d48bb61db, 0xec63ec, 0x763, 0x75a, 0xe9069a, 0xe90491, 0xe901c8], [0x113425b, 0x8ab, 0x8a3, 0x226851025b, 0x4488f44510252, 0x1110551, 0x1110208], [0x13b42db, 0x13c656c, 0x13b46e3, 0x276862429a, 0x13a0452, 0x1390611, 0x1390248], [0x163431b, 0x16465ec, 0x16347e3, 0x163435b, 0x5881344622252, 0x16106d0, 0x1610288], [0x18b439b, 0x18c66232120c90510264, 0x18b48a3, 0x18b43da, 0x6281648724291, 0x6241e20e90550, 0x1890308]]
  | 5, 9 => [[0x4c80a4, 0x4d616b, 0x26b, 0x263, 0x263, 0x25a, 0x252, 0x248, 0x248], [0x3a4, 0x3ab, 0x3ab, 0x3a3, 0x3a3, 0x39a, 0x390, 0x388, 0x388], [0x4e4, 0x4eb, 0x4eb, 0x4e3, 0x4e2, 0x4da, 0x4d1, 0x4c8, 0x4c8], [0x624, 0x18ac6c82e4144099045616b, 0x62b, 0x623, 0x622, 0x61a, 0xc22191, 0x608, 0x608], [0x1d6cbc81e4, 0x1dac7c83641720a204d616b, 0x76b, 0x763, 0x762, 0x75a, 0xea01d2, 0x748, 0x748], [0x1146264, 0x45594209d63641920a204d61a4, 0x8ab, 0x228c510264, 0x44d0f6851025b, 0x89a, 0x891, 0x888, 0x888], [0x13c62e4, 0x27acbc85a428413ac7483641720a204d61e4, 0x9eb, 0x13c62e3, 0x13b445b, 0x13a061a, 0x13a0391, 0x13903c8, 0x9c8], [0x1646324, 0x16565e42b214209d63a41920b9051026b, 0xb2b, 0x1646324, 0xb1a2ad0d6851025b, 0xb19, 0x1620290, 0x1610448, 0xb08], [0x18c63a4, 0x18d666b1d58b9051026b, 0x18c68ab, 0x18c43e3, 0x3168c343da, 0x18a0799, 0x18a0311, 0x18904c8, 0xc48]]
  | _, _ => []
def kReq : ℕ → ℕ | 5 => 15 | _ => 14
def partDec : ℕ → ℕ | 1 => 1 | 2 => 1 | 4 => 2 | 5 => 2 | 7 => 3 | _ => 4
def checkBand (a cls j : ℕ) : Bool :=
  checkSlicesHex a j (kReq j) (((a + 1) * 10^(j + 1) - 1) / 10^j) (sliceSpecs cls j) ((bandCerts cls j).getD (a - 1) []) (bandRate a cls j)
def checkPart (a cls q : ℕ) : Bool :=
  checkSlicesHex a (partDec q) 14 (((a + 1) * 10^(partDec q + 1) - 1) / qCutoff q) (sliceSpecs cls (partDec q))
    ((partCerts cls q).getD (a - 1) []) (partRate a cls q)
def bOk_0_1 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 0 1 = true) := ⟨by decide +kernel⟩
def bOk_0_2 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 0 2 = true) := ⟨by decide +kernel⟩
def bOk_0_3 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 0 3 = true) := ⟨by decide +kernel⟩
def bOk_0_4 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 0 4 = true) := ⟨by decide +kernel⟩
def bOk_0_5 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 0 5 = true) := ⟨by decide +kernel⟩
def pOk_0_1 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 0 1 = true) := ⟨by decide +kernel⟩
def pOk_0_2 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 0 2 = true) := ⟨by decide +kernel⟩
def pOk_0_4 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 0 4 = true) := ⟨by decide +kernel⟩
def pOk_0_5 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 0 5 = true) := ⟨by decide +kernel⟩
def pOk_0_7 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 0 7 = true) := ⟨by decide +kernel⟩
def pOk_0_9 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 0 9 = true) := ⟨by decide +kernel⟩
def bOk_1_1 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 1 1 = true) := ⟨by decide +kernel⟩
def bOk_1_2 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 1 2 = true) := ⟨by decide +kernel⟩
def bOk_1_3 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 1 3 = true) := ⟨by decide +kernel⟩
def bOk_1_4 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 1 4 = true) := ⟨by decide +kernel⟩
def bOk_1_5 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 1 5 = true) := ⟨by decide +kernel⟩
def pOk_1_1 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 1 1 = true) := ⟨by decide +kernel⟩
def pOk_1_2 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 1 2 = true) := ⟨by decide +kernel⟩
def pOk_1_4 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 1 4 = true) := ⟨by decide +kernel⟩
def pOk_1_5 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 1 5 = true) := ⟨by decide +kernel⟩
def pOk_1_7 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 1 7 = true) := ⟨by decide +kernel⟩
def pOk_1_9 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 1 9 = true) := ⟨by decide +kernel⟩
def bOk_2_1 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 2 1 = true) := ⟨by decide +kernel⟩
def bOk_2_2 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 2 2 = true) := ⟨by decide +kernel⟩
def bOk_2_3 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 2 3 = true) := ⟨by decide +kernel⟩
def bOk_2_4 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 2 4 = true) := ⟨by decide +kernel⟩
def bOk_2_5 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 2 5 = true) := ⟨by decide +kernel⟩
def pOk_2_1 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 2 1 = true) := ⟨by decide +kernel⟩
def pOk_2_2 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 2 2 = true) := ⟨by decide +kernel⟩
def pOk_2_4 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 2 4 = true) := ⟨by decide +kernel⟩
def pOk_2_5 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 2 5 = true) := ⟨by decide +kernel⟩
def pOk_2_7 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 2 7 = true) := ⟨by decide +kernel⟩
def pOk_2_9 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 2 9 = true) := ⟨by decide +kernel⟩
def bOk_3_1 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 3 1 = true) := ⟨by decide +kernel⟩
def bOk_3_2 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 3 2 = true) := ⟨by decide +kernel⟩
def bOk_3_3 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 3 3 = true) := ⟨by decide +kernel⟩
def bOk_3_4 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 3 4 = true) := ⟨by decide +kernel⟩
def bOk_3_5 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 3 5 = true) := ⟨by decide +kernel⟩
def pOk_3_1 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 3 1 = true) := ⟨by decide +kernel⟩
def pOk_3_2 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 3 2 = true) := ⟨by decide +kernel⟩
def pOk_3_4 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 3 4 = true) := ⟨by decide +kernel⟩
def pOk_3_5 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 3 5 = true) := ⟨by decide +kernel⟩
def pOk_3_7 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 3 7 = true) := ⟨by decide +kernel⟩
def pOk_3_9 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 3 9 = true) := ⟨by decide +kernel⟩
def bOk_4_1 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 4 1 = true) := ⟨by decide +kernel⟩
def bOk_4_2 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 4 2 = true) := ⟨by decide +kernel⟩
def bOk_4_3 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 4 3 = true) := ⟨by decide +kernel⟩
def bOk_4_4 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 4 4 = true) := ⟨by decide +kernel⟩
def bOk_4_5 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 4 5 = true) := ⟨by decide +kernel⟩
def pOk_4_1 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 4 1 = true) := ⟨by decide +kernel⟩
def pOk_4_2 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 4 2 = true) := ⟨by decide +kernel⟩
def pOk_4_4 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 4 4 = true) := ⟨by decide +kernel⟩
def pOk_4_5 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 4 5 = true) := ⟨by decide +kernel⟩
def pOk_4_7 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 4 7 = true) := ⟨by decide +kernel⟩
def pOk_4_9 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 4 9 = true) := ⟨by decide +kernel⟩
def bOk_5_1 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 5 1 = true) := ⟨by decide +kernel⟩
def bOk_5_2 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 5 2 = true) := ⟨by decide +kernel⟩
def bOk_5_3 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 5 3 = true) := ⟨by decide +kernel⟩
def bOk_5_4 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 5 4 = true) := ⟨by decide +kernel⟩
def bOk_5_5 : PLift (∀ a : Fin 9, checkBand (a.1 + 1) 5 5 = true) := ⟨by decide +kernel⟩
def pOk_5_1 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 5 1 = true) := ⟨by decide +kernel⟩
def pOk_5_2 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 5 2 = true) := ⟨by decide +kernel⟩
def pOk_5_4 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 5 4 = true) := ⟨by decide +kernel⟩
def pOk_5_5 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 5 5 = true) := ⟨by decide +kernel⟩
def pOk_5_7 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 5 7 = true) := ⟨by decide +kernel⟩
def pOk_5_9 : PLift (∀ a : Fin 9, checkPart (a.1 + 1) 5 9 = true) := ⟨by decide +kernel⟩
theorem checkBand_ok {a cls j : ℕ} (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hc : cls ≤ 5) (hj1 : 1 ≤ j) (hj5 : j ≤ 5) : checkBand a cls j = true := by
  obtain ⟨b, rfl⟩ : ∃ b : Fin 9, a = b.1 + 1 := ⟨⟨a - 1, by omega⟩, by simp; omega⟩
  interval_cases cls <;> interval_cases j
  · exact bOk_0_1.1 b
  · exact bOk_0_2.1 b
  · exact bOk_0_3.1 b
  · exact bOk_0_4.1 b
  · exact bOk_0_5.1 b
  · exact bOk_1_1.1 b
  · exact bOk_1_2.1 b
  · exact bOk_1_3.1 b
  · exact bOk_1_4.1 b
  · exact bOk_1_5.1 b
  · exact bOk_2_1.1 b
  · exact bOk_2_2.1 b
  · exact bOk_2_3.1 b
  · exact bOk_2_4.1 b
  · exact bOk_2_5.1 b
  · exact bOk_3_1.1 b
  · exact bOk_3_2.1 b
  · exact bOk_3_3.1 b
  · exact bOk_3_4.1 b
  · exact bOk_3_5.1 b
  · exact bOk_4_1.1 b
  · exact bOk_4_2.1 b
  · exact bOk_4_3.1 b
  · exact bOk_4_4.1 b
  · exact bOk_4_5.1 b
  · exact bOk_5_1.1 b
  · exact bOk_5_2.1 b
  · exact bOk_5_3.1 b
  · exact bOk_5_4.1 b
  · exact bOk_5_5.1 b
theorem checkPart_ok {a cls q : ℕ} (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hc : cls ≤ 5) (hq : q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 5 ∨ q = 7 ∨ q = 9) : checkPart a cls q = true := by
  obtain ⟨b, rfl⟩ : ∃ b : Fin 9, a = b.1 + 1 := ⟨⟨a - 1, by omega⟩, by simp; omega⟩
  interval_cases cls <;> rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pOk_0_1.1 b
  · exact pOk_0_2.1 b
  · exact pOk_0_4.1 b
  · exact pOk_0_5.1 b
  · exact pOk_0_7.1 b
  · exact pOk_0_9.1 b
  · exact pOk_1_1.1 b
  · exact pOk_1_2.1 b
  · exact pOk_1_4.1 b
  · exact pOk_1_5.1 b
  · exact pOk_1_7.1 b
  · exact pOk_1_9.1 b
  · exact pOk_2_1.1 b
  · exact pOk_2_2.1 b
  · exact pOk_2_4.1 b
  · exact pOk_2_5.1 b
  · exact pOk_2_7.1 b
  · exact pOk_2_9.1 b
  · exact pOk_3_1.1 b
  · exact pOk_3_2.1 b
  · exact pOk_3_4.1 b
  · exact pOk_3_5.1 b
  · exact pOk_3_7.1 b
  · exact pOk_3_9.1 b
  · exact pOk_4_1.1 b
  · exact pOk_4_2.1 b
  · exact pOk_4_4.1 b
  · exact pOk_4_5.1 b
  · exact pOk_4_7.1 b
  · exact pOk_4_9.1 b
  · exact pOk_5_1.1 b
  · exact pOk_5_2.1 b
  · exact pOk_5_4.1 b
  · exact pOk_5_5.1 b
  · exact pOk_5_7.1 b
  · exact pOk_5_9.1 b
theorem full_band_bound {n K a cls j : ℕ} (hK : kReq j ≤ K) (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hc : cls ≤ 5) (hj1 : 1 ≤ j) (hj5 : j ≤ 5)
    (hlo : a * 10^(K - 1) ≤ n) (hhi : n < (a + 1) * 10^(K - 1)) (hm : MatchesCls n cls) :
    81000 * bandSum n (10^j) (10^(j + 1)) cls ≤ bandRate a cls j * 9^K :=
  cls_band_bound_of_cert hK ha1 ha9 hj1 (by omega) hc (le_refl _) (by interval_cases j <;> (simp only [kReq] at hK; omega)) hlo hhi hm
    (checkBand_ok ha1 ha9 hc hj1 hj5)
theorem part_band_bound {n K a cls q : ℕ} (hK : 14 ≤ K) (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hc : cls ≤ 5)
    (hq : q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 5 ∨ q = 7 ∨ q = 9) (hlo : a * 10^(K - 1) ≤ n) (hhi : n < (a + 1) * 10^(K - 1)) (hm : MatchesCls n cls) :
    81000 * bandSum n (qCutoff q) (10^(partDec q + 1)) cls ≤ partRate a cls q * 9^K :=
  cls_band_bound_of_cert (j := partDec q) hK ha1 ha9 (by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) hc (by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [partDec]; omega)) hlo hhi hm (checkPart_ok ha1 ha9 hc hq)
def tailRate (s5 a c q : ℕ) : ℕ :=
  let s4 := bandRate a c 4 + s5
  let s3 := bandRate a c 3 + s4
  let s2 := bandRate a c 2 + s3
  match q with
  | 0 => bandRate a c 1 + s2 | 1 => partRate a c 1 + s2 | 2 => partRate a c 2 + s2 | 3 => s2
  | 4 => partRate a c 4 + s3 | 5 => partRate a c 5 + s3 | 6 => s3 | 7 => partRate a c 7 + s4 | 8 => s4 | _ => partRate a c 9 + s5
theorem tail_rate {K n a cls s5 q : ℕ} (hK : 14 ≤ K) (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hc : cls ≤ 5) (hq : q ≤ 9)
    (hlo : a * 10^(K - 1) ≤ n) (hhi : n < (a + 1) * 10^(K - 1)) (hm : MatchesCls n cls)
    (hs5 : 81000 * tailSum n (10^5) cls ≤ s5 * 9^K) :
    81000 * tailSum n (qCutoff q) cls ≤ tailRate s5 a cls q * 9^K := by
  have step (lo mid r s : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ 10^15) (hb : 81000 * bandSum n lo mid cls ≤ r * 9^K)
      (hs : 81000 * tailSum n mid cls ≤ s * 9^K) : 81000 * tailSum n lo cls ≤ (r + s) * 9^K := by
    rw [tailSum_split h1 h2, Nat.mul_add, Nat.add_mul]; exact Nat.add_le_add hb hs
  have hb (j : ℕ) (h1 : 1 ≤ j) (h4 : j ≤ 4) := full_band_bound (K := K) (j := j) (by interval_cases j <;> simpa [kReq] using hK) ha1 ha9 hc h1 (by omega) hlo hhi hm
  have hp (q : ℕ) (hq : q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 5 ∨ q = 7 ∨ q = 9) := part_band_bound hK ha1 ha9 hc hq hlo hhi hm
  have hs4 := step (10^4) (10^5) _ _ (by decide) (by decide) (hb 4 (by decide) (by decide)) hs5
  have hs3 := step (10^3) (10^4) _ _ (by decide) (by decide) (hb 3 (by decide) (by decide)) hs4
  have hs2 := step (10^2) (10^3) _ _ (by decide) (by decide) (hb 2 (by decide) (by decide)) hs3
  interval_cases q
  · exact step (10^1) (10^2) _ _ (by decide) (by decide) (hb 1 (by decide) (by decide)) hs2
  · exact step 20 (10^2) _ _ (by decide) (by decide) (hp 1 (by decide)) hs2
  · exact step 50 (10^2) _ _ (by decide) (by decide) (hp 2 (by decide)) hs2
  · exact hs2
  · exact step 150 (10^3) _ _ (by decide) (by decide) (hp 4 (by decide)) hs3
  · exact step 300 (10^3) _ _ (by decide) (by decide) (hp 5 (by decide)) hs3
  · exact hs3
  · exact step 2000 (10^4) _ _ (by decide) (by decide) (hp 7 (by decide)) hs4
  · exact hs4
  · exact step 20000 (10^5) _ _ (by decide) (by decide) (hp 9 (by decide)) hs5
def pt15 : ℕ → ℕ | 0 => 310 | 1 => 510 | 2 => 644 | _ => 1179
theorem pt15_gen {n : ℕ} (np : 0 < n) (hi : n < 10^15) : 81000 * recordTail n 6 ≤ 1179 * 9^15 :=
  pt_of_cap (D := 8) (H := 143000000) np hi (by decide) (by decide) (by decide) (finite_divisor_cap (T := 28116) (E := 5) (Or.inl rfl) np hi (by rw [dc5_eq]; decide +kernel)) (by decide +kernel)
theorem pt15_cls {n cls : ℕ} (np : 0 < n) (hi : n < 10^15) (hc : cls ≤ 5) (hm : MatchesCls n cls) :
    81000 * recordTail n 6 ≤ pt15 cls * 9^15 := by
  interval_cases cls
  · exact pt_of_cap (D := 8) (H := 185000000) np hi (by decide) (by decide) (by decide) (coprime_divisor_cap (T := 6218) (E := 5) (g := 1) (m := n) (a := 1) (Or.inl rfl) np hi (by decide) (by simp) (coprime10_of_not_dvd hm.1 hm.2) (Nat.coprime_one_left n) (by decide) (by rw [dc5_eq]; decide +kernel)) (by decide +kernel)
  · have c := coprime10_of_not_dvd (fun ⟨k, hk⟩ => hm.2.1 ⟨k, by have := Nat.mul_div_cancel' hm.1; omega⟩) (fun h => hm.2.2 (h.trans (Nat.div_dvd_of_dvd hm.1)))
    exact pt_of_cap (D := 8) (H := 167000000) np hi (by decide) (by decide) (by decide) (coprime_divisor_cap (T := 10826) (E := 5) (g := 2) (m := n/2) (a := 2) (Or.inl rfl) np hi (by decide) (Nat.mul_div_cancel' hm.1).symm c (c.coprime_dvd_left (by decide)) (by decide +kernel) (by rw [dc5_eq]; decide +kernel)) (by decide +kernel)
  · have c := coprime10_of_not_dvd (fun ⟨k, hk⟩ => hm.2.1 ⟨k, by have := Nat.mul_div_cancel' hm.1; omega⟩) (fun h => hm.2.2 (h.trans (Nat.div_dvd_of_dvd hm.1)))
    exact pt_of_cap (D := 8) (H := 162000000) np hi (by decide) (by decide) (by decide) (coprime_divisor_cap (T := 14138) (E := 5) (g := 4) (m := n/4) (a := 3) (Or.inl rfl) np hi (by decide) (Nat.mul_div_cancel' hm.1).symm c ((c.coprime_dvd_left (by decide : 2 ∣ 10)).pow_left 2) (by decide +kernel) (by rw [dc5_eq]; decide +kernel)) (by decide +kernel)
  · exact pt15_gen np hi
  · exact pt15_gen np hi
  · exact pt15_gen np hi
def pt14 : ℕ → ℕ | 0 => 1588 | 1 => 2575 | 2 => 3261 | _ => 5890
theorem pt14_gen {n : ℕ} (np : 0 < n) (hi : n < 10^14) : 81000 * recordTail n 5 ≤ 5890 * 9^14 :=
  pt_of_cap (D := 7) (H := 159000000) np hi (by decide) (by decide) (by decide) (finite_divisor_cap (T := 17740) (E := 5) (Or.inl rfl) np hi (by rw [dc5_eq]; decide +kernel)) (by decide +kernel)
theorem pt14_cls {n cls : ℕ} (np : 0 < n) (hi : n < 10^14) (hc : cls ≤ 5) (hm : MatchesCls n cls) :
    81000 * recordTail n 5 ≤ pt14 cls * 9^14 := by
  interval_cases cls
  · exact pt_of_cap (D := 7) (H := 191000000) np hi (by decide) (by decide) (by decide) (coprime_divisor_cap (T := 3923) (E := 5) (g := 1) (m := n) (a := 1) (Or.inl rfl) np hi (by decide) (by simp) (coprime10_of_not_dvd hm.1 hm.2) (Nat.coprime_one_left n) (by decide) (by rw [dc5_eq]; decide +kernel)) (by decide +kernel)
  · have c := coprime10_of_not_dvd (fun ⟨k, hk⟩ => hm.2.1 ⟨k, by have := Nat.mul_div_cancel' hm.1; omega⟩) (fun h => hm.2.2 (h.trans (Nat.div_dvd_of_dvd hm.1)))
    exact pt_of_cap (D := 7) (H := 185000000) np hi (by decide) (by decide) (by decide) (coprime_divisor_cap (T := 6831) (E := 5) (g := 2) (m := n/2) (a := 2) (Or.inl rfl) np hi (by decide) (Nat.mul_div_cancel' hm.1).symm c (c.coprime_dvd_left (by decide)) (by decide +kernel) (by rw [dc5_eq]; decide +kernel)) (by decide +kernel)
  · have c := coprime10_of_not_dvd (fun ⟨k, hk⟩ => hm.2.1 ⟨k, by have := Nat.mul_div_cancel' hm.1; omega⟩) (fun h => hm.2.2 (h.trans (Nat.div_dvd_of_dvd hm.1)))
    exact pt_of_cap (D := 7) (H := 179000000) np hi (by decide) (by decide) (by decide) (coprime_divisor_cap (T := 8920) (E := 5) (g := 4) (m := n/4) (a := 3) (Or.inl rfl) np hi (by decide) (Nat.mul_div_cancel' hm.1).symm c ((c.coprime_dvd_left (by decide : 2 ∣ 10)).pow_left 2) (by decide +kernel) (by rw [dc5_eq]; decide +kernel)) (by decide +kernel)
  · exact pt14_gen np hi
  · exact pt14_gen np hi
  · exact pt14_gen np hi
/-- all tail rates for K = 15 and for K = 14 -/
def r15 (a c q : ℕ) : ℕ := tailRate (bandRate a c 5 + pt15 c) a c q
def r14 (a c q : ℕ) : ℕ := tailRate (pt14 c) a c q
theorem lt_pow_of_lead {K n a : ℕ} (hK : 1 ≤ K) (ha9 : a ≤ 9) (hhi : n < (a + 1) * 10^(K - 1)) : n < 10^K :=
  hhi.trans_le ((Nat.mul_le_mul_right _ (by omega : a + 1 ≤ 10)).trans_eq (by rw [← pow_succ', Nat.sub_add_cancel hK]))
theorem r15_ok {n a cls q : ℕ} (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hc : cls ≤ 5) (hq : q ≤ 9)
    (hlo : a * 10^(15 - 1) ≤ n) (hhi : n < (a + 1) * 10^(15 - 1)) (hm : MatchesCls n cls) :
    81000 * tailSum n (qCutoff q) cls ≤ r15 a cls q * 9^15 := by
  have np : 0 < n := (Nat.mul_pos ha1 (by decide)).trans_le hlo
  refine tail_rate (by decide) ha1 ha9 hc hq hlo hhi hm ?_
  rw [tailSum_split (by decide : 10^5 ≤ 10^6) (by decide), Nat.mul_add, Nat.add_mul]
  exact Nat.add_le_add (full_band_bound (K := 15) (j := 5) (by decide) ha1 ha9 hc (by decide) (by decide) hlo hhi hm)
    ((Nat.mul_le_mul_left 81000 (tailSum_le_rt n 6 cls)).trans (pt15_cls np (lt_pow_of_lead (K := 15) (by decide) ha9 hhi) hc hm))
theorem r14_ok {n a cls q : ℕ} (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hc : cls ≤ 5) (hq : q ≤ 9)
    (hlo : a * 10^(14 - 1) ≤ n) (hhi : n < (a + 1) * 10^(14 - 1)) (hm : MatchesCls n cls) :
    81000 * tailSum n (qCutoff q) cls ≤ r14 a cls q * 9^14 := by
  have np : 0 < n := (Nat.mul_pos ha1 (by decide)).trans_le hlo
  exact tail_rate (by decide) ha1 ha9 hc hq hlo hhi hm
    ((Nat.mul_le_mul_left 81000 (tailSum_le_rt n 5 cls)).trans (pt14_cls np (lt_pow_of_lead (K := 14) (by decide) ha9 hhi) hc hm))
abbrev l0 := Cert.L 0
abbrev l1 := Cert.L 1
abbrev l2 := Cert.L 2
abbrev l3 := Cert.L 3
abbrev l4 := Cert.L 4
abbrev l5 := Cert.L 5
abbrev l6 := Cert.L 6
abbrev l7 := Cert.L 7
abbrev b := Cert.B
abbrev c := Cert.C
abbrev p := Cert.P
abbrev w := Cert.W
abbrev AT1 := checkTree 15 true 93999 18000 (r15 1)
abbrev AT2 := checkTree 15 true 93999 18000 (r15 2)
abbrev AT3 := checkTree 15 true 93999 18000 (r15 3)
abbrev AT4 := checkTree 15 true 93999 18000 (r15 4)
abbrev AT5 := checkTree 15 true 93999 18000 (r15 5)
abbrev AT6 := checkTree 15 true 93999 18000 (r15 6)
abbrev AT7 := checkTree 15 true 93999 18000 (r15 7)
abbrev AT8 := checkTree 15 true 93999 18000 (r15 8)
abbrev AT9 := checkTree 15 true 93999 18000 (r15 9)
def A1_1 : PLift (AT1 1 1 1 1 l0 = true) := ⟨by decide +kernel⟩
def A1_2 : PLift (AT1 1 2 1 1 l0 = true) := ⟨by decide +kernel⟩
def A1_3 : PLift (AT1 1 3 1 1 l0 = true) := ⟨by decide +kernel⟩
def A1_4 : PLift (AT1 1 4 1 1 l0 = true) := ⟨by decide +kernel⟩
def A1_5 : PLift (AT1 1 5 1 1 l0 = true) := ⟨by decide +kernel⟩
def A1_6 : PLift (AT1 1 6 1 1 l0 = true) := ⟨by decide +kernel⟩
def A1_7 : PLift (AT1 1 7 1 1 l0 = true) := ⟨by decide +kernel⟩
def A1_8 : PLift (AT1 1 8 1 1 l0 = true) := ⟨by decide +kernel⟩
def A1_9 : PLift (AT1 1 9 1 1 l0 = true) := ⟨by decide +kernel⟩
def A2_1 : PLift (AT2 2 1 1 1 l0 = true) := ⟨by decide +kernel⟩
def A2_2 : PLift (AT2 2 2 1 1 l1 = true) := ⟨by decide +kernel⟩
def A2_3 : PLift (AT2 2 3 1 1 l0 = true) := ⟨by decide +kernel⟩
def A2_4 : PLift (AT2 2 4 1 1 l1 = true) := ⟨by decide +kernel⟩
def A2_5 : PLift (AT2 2 5 1 1 l0 = true) := ⟨by decide +kernel⟩
def A2_6 : PLift (AT2 2 6 1 1 l1 = true) := ⟨by decide +kernel⟩
def A2_7 : PLift (AT2 2 7 1 1 l0 = true) := ⟨by decide +kernel⟩
def A2_8 : PLift (AT2 2 8 1 1 (w l0 l0 l0 l0 l0 l0 l0 l0 l1 l0) = true) := ⟨by decide +kernel⟩
def A2_9 : PLift (AT2 2 9 1 1 l0 = true) := ⟨by decide +kernel⟩
def A3_1 : PLift (AT3 3 1 1 1 l0 = true) := ⟨by decide +kernel⟩
def A3_2 : PLift (AT3 3 2 1 1 (w l0 l1 l0 l1 l0 l1 l0 l1 l0 l2) = true) := ⟨by decide +kernel⟩
def A3_3 : PLift (AT3 3 3 1 1 l0 = true) := ⟨by decide +kernel⟩
def A3_4 : PLift (AT3 3 4 1 1 (w l1 l0 l1 l0 l1 l0 l1 l0 l1 l0) = true) := ⟨by decide +kernel⟩
def A3_5 : PLift (AT3 3 5 1 1 l0 = true) := ⟨by decide +kernel⟩
def A3_6 : PLift (AT3 3 6 1 1 (w l0 l1 l0 l1 l0 l3 l0 (w l0 l1 l0 l1 l0 l1 l0 l1 l0 l2) l0 (w l1 l0 l1 l0 l1 l0 l1 l0 l1 l1)) = true) := ⟨by decide +kernel⟩
def A3_7 : PLift (AT3 3 7 1 1 l0 = true) := ⟨by decide +kernel⟩
def A3_8 : PLift (AT3 3 8 1 1 (w l1 l0 l1 l0 l1 l0 l3 l0 (w l1 l0 l1 l0 l1 l0 l1 l0 l1 l1) l0) = true) := ⟨by decide +kernel⟩
def A3_9 : PLift (AT3 3 9 1 1 l0 = true) := ⟨by decide +kernel⟩
def A4_1 : PLift (AT4 4 1 1 1 l0 = true) := ⟨by decide +kernel⟩
def A4_2 : PLift (AT4 4 2 1 1 (p l1 l1 l1 l1 l1 l1 l2 l4 l1 l2) = true) := ⟨by decide +kernel⟩
def A4_3 : PLift (AT4 4 3 1 1 l0 = true) := ⟨by decide +kernel⟩
def A4_4 : PLift (AT4 4 4 1 1 (w l1 l0 l1 l0 l2 l0 (w l1 l0 l1 l0 l1 l0 l1 l0 l1 l1) l0 (p l1 l1 l1 l1 l1 l1 l1 l1 l1 l1) l1) = true) := ⟨by decide +kernel⟩
def A4_5 : PLift (AT4 4 5 1 1 l1 = true) := ⟨by decide +kernel⟩
def A4_6 : PLift (AT4 4 6 1 1 (w l0 l3 l0 l3 l0 (w l1 l0 l1 l0 l1 l0 l1 l1 l2 l1) l0 (p l1 l1 l1 l1 l1 l1 l2 l3 l2 l3) l0 (w l1 l0 l1 l0 l1 l1 l2 l1 l3 l1)) = true) := ⟨by decide +kernel⟩
def A4_7 : PLift (AT4 4 7 1 1 l0 = true) := ⟨by decide +kernel⟩
def A4_8 : PLift (AT4 4 8 1 1 (w l1 l0 l3 l0 (w l1 l0 l1 l0 l1 l0 l1 l1 l1 l1) l0 (w l0 l1 l0 l1 l0 l1 l1 l2 l1 l3) l1 (w l1 l0 l1 l1 l1 l1 l3 l1 l3 l1) l1) = true) := ⟨by decide +kernel⟩
def A4_9 : PLift (AT4 4 9 1 1 l0 = true) := ⟨by decide +kernel⟩
def A5_1 : PLift (AT5 5 1 1 1 l0 = true) := ⟨by decide +kernel⟩
def A5_2 : PLift (AT5 5 2 1 1 (w l0 (w l1 l2 l1 l2 l1 l2 l1 l2 l1 l2) l1 (w l2 l1 l2 l1 l2 l1 l2 l1 l3 l1) l0 (w l1 l2 l1 l2 l1 l2 l1 l3 l1 l3) l1 (w l2 l1 l2 l1 l2 l1 l2 l1 l2 l1) l1 (w l1 l3 l1 l3 l1 l4 l1 l3 l1 (w l2 l1 l2 l1 l2 l1 l2 l1 l3 l2))) = true) := ⟨by decide +kernel⟩
def A5_3 : PLift (AT5 5 3 1 1 l0 = true) := ⟨by decide +kernel⟩
def A5_4 : PLift (AT5 5 4 1 1 (w (w l1 l2 l1 l2 l1 l2 l1 l2 l1 l2) l1 (w l2 l1 l2 l1 l2 l1 l2 l1 l2 l1) l1 (w l1 l2 l1 l2 l1 l2 l1 l2 l1 l3) l1 (w l2 l1 l2 l1 l2 l1 l3 l1 l2 l1) l2 (p l2 l2 l2 l2 l2 l3 l2 l3 l3 l4) l3) = true) := ⟨by decide +kernel⟩
def A5_5 : PLift (AT5 5 5 1 1 l2 = true) := ⟨by decide +kernel⟩
def A5_6 : PLift (AT5 5 6 1 1 (w l0 (w l2 l1 l2 l1 l2 l1 l2 l1 l2 l1) l0 (w l1 l2 l1 l2 l1 l3 l1 l3 l1 l3) l1 (w l2 l1 l2 l1 l2 l1 l3 l1 l5 l1) l1 (w l1 l3 l1 l5 l1 (w l1 l1 l1 l1 l2 l1 l2 l2 l2 l2) l1 (w l1 l2 l1 l2 l1 l3 l1 l3 l2 l4) l1 (w l2 l1 l2 l2 l2 l2 l3 l2 l3 l3)) l2 (w l2 l1 l2 l1 l3 l1 l4 l2 (w l1 l1 l2 l1 l2 l1 l2 l2 l3 l2) l3)) = true) := ⟨by decide +kernel⟩
def A5_7 : PLift (AT5 5 7 1 1 l0 = true) := ⟨by decide +kernel⟩
def A5_8 : PLift (AT5 5 8 1 1 (w l4 l1 (w l1 l2 l1 l3 l1 l2 l1 l3 l1 l4) l1 (w l2 l1 l2 l1 l2 l1 l3 l1 l2 l1) l3 (w l1 l2 l1 l2 l1 l4 l1 (w l1 l1 l2 l1 l2 l1 l2 l1 l3 l1) l2 (p l1 l2 l2 l2 l2 l3 l2 l3 l3 l4)) (p l0 l0 l0 l1 l1 l1 l1 l1 l1 l2) (w l2 l1 l2 l1 l4 l1 (w l2 l1 l2 l1 l2 l1 l3 l1 l3 l2) l3 (p l1 l2 l2 l2 l2 l3 l2 l3 l3 l5) (w l1 l1 l1 l1 l1 l1 l1 l2 l1 l4)) (w l0 l0 l1 l1 l1 l1 l1 l2 l2 l3)) = true) := ⟨by decide +kernel⟩
def A5_9 : PLift (AT5 5 9 1 1 l1 = true) := ⟨by decide +kernel⟩
def A6_1 : PLift (AT6 6 1 1 1 l0 = true) := ⟨by decide +kernel⟩
def A6_2 : PLift (AT6 6 2 1 1 (w l1 (w l1 l3 l1 l2 l1 l3 l1 l3 l1 l4) l1 (w l3 l1 l2 l1 l3 l1 l3 l1 l4 l1) l1 (w l1 l3 l1 l3 l1 l3 l1 l4 l1 l4) l1 (w l2 l1 l3 l1 l3 l1 l2 l1 l4 l1) l1 (w l1 l4 l1 l3 l1 (w l2 l1 l2 l1 l2 l1 l2 l2 l2 l2) l1 l4 l1 (w l2 l2 l2 l2 l2 l2 l2 l2 l3 l2))) = true) := ⟨by decide +kernel⟩
def A6_3 : PLift (AT6 6 3 1 1 l0 = true) := ⟨by decide +kernel⟩
def A6_4 : PLift (AT6 6 4 1 1 (w (w l1 l2 l1 l2 l1 l2 l1 l2 l1 l3) l1 (w l2 l1 l2 l1 l2 l1 l2 l1 l3 l1) l1 (w l1 l2 l1 l2 l1 l3 l1 l3 l1 l4) l1 (w l2 l1 l2 l1 l3 l1 l4 l1 l4 l2) l1 (w l1 l3 l1 l3 l1 l4 l1 (w l2 l1 l2 l1 l2 l1 l3 l1 l3 l2) l1 (w l1 l2 l1 l3 l1 l3 l1 l4 l2 l5)) l2) = true) := ⟨by decide +kernel⟩
def A6_5 : PLift (AT6 6 5 1 1 (w l1 l1 l1 l1 l1 l1 l1 l1 l2 l2) = true) := ⟨by decide +kernel⟩
def A6_6_0 : PLift (AT6 6 6 1 2 l1 = true) := ⟨by decide +kernel⟩
def A6_6_1 : PLift (AT6 6 16 1 2 (w l2 l1 l2 l1 l2 l1 l2 l1 l3 l1) = true) := ⟨by decide +kernel⟩
def A6_6_2 : PLift (AT6 6 26 1 2 l1 = true) := ⟨by decide +kernel⟩
def A6_6_3 : PLift (AT6 6 36 1 2 (w l1 l2 l1 l3 l1 l3 l1 l4 l1 l4) = true) := ⟨by decide +kernel⟩
def A6_6_4 : PLift (AT6 6 46 1 2 l1 = true) := ⟨by decide +kernel⟩
def A6_6_5 : PLift (AT6 6 56 1 2 (w l2 l1 l2 l1 l3 l1 l4 l1 (w l1 l2 l1 l2 l1 l3 l1 l3 l1 l4) l2) = true) := ⟨by decide +kernel⟩
def A6_6_6 : PLift (AT6 6 66 1 2 l1 = true) := ⟨by decide +kernel⟩
def A6_6_7 : PLift (AT6 6 76 1 2 (w l1 l3 l1 l5 l1 (w l2 l1 l2 l1 l2 l2 l2 l2 l2 l2) l1 (w l1 l2 l1 l2 l1 l3 l2 l3 l2 l5) l2 (w l2 l1 l2 l2 l3 l2 l4 l2 l4 l4)) = true) := ⟨by decide +kernel⟩
def A6_6_8 : PLift (AT6 6 86 1 2 l3 = true) := ⟨by decide +kernel⟩
def A6_6_9 : PLift (AT6 6 96 1 2 (w l3 l1 l3 l1 (w l2 l1 l2 l1 l2 l1 l2 l2 l2 l2) l2 (w l1 l2 l1 l2 l1 l2 l2 l3 l2 l4) l3 (w l2 l1 l2 l1 l2 l2 l3 l2 l4 l3) l4) = true) := ⟨by decide +kernel⟩
theorem A6_6 : ∃ c, AT6 6 6 1 1 c = true :=
  ⟨_, checkTree_W (by decide) A6_6_0.1 A6_6_1.1 A6_6_2.1 A6_6_3.1 A6_6_4.1 A6_6_5.1 A6_6_6.1 A6_6_7.1 A6_6_8.1 A6_6_9.1⟩
def A6_7 : PLift (AT6 6 7 1 1 l1 = true) := ⟨by decide +kernel⟩
def A6_8_0 : PLift (AT6 6 8 1 2 (w l2 l1 l2 l1 l2 l1 l2 l1 l2 l1) = true) := ⟨by decide +kernel⟩
def A6_8_1 : PLift (AT6 6 18 1 2 l1 = true) := ⟨by decide +kernel⟩
def A6_8_2 : PLift (AT6 6 28 1 2 (w l1 l2 l1 l3 l1 l3 l1 l3 l1 l4) = true) := ⟨by decide +kernel⟩
def A6_8_3 : PLift (AT6 6 38 1 2 l1 = true) := ⟨by decide +kernel⟩
def A6_8_4 : PLift (AT6 6 48 1 2 (w l2 l1 l2 l1 l3 l1 l4 l1 l4 l2) = true) := ⟨by decide +kernel⟩
def A6_8_5 : PLift (AT6 6 58 1 2 (p l0 l1 l1 l1 l1 l1 l1 l1 l1 l2) = true) := ⟨by decide +kernel⟩
def A6_8_6 : PLift (AT6 6 68 1 2 (w l1 l2 l1 l3 l1 (w l1 l2 l1 l2 l1 l3 l1 l3 l1 l4) l2 (w l2 l1 l2 l1 l2 l1 l3 l2 l4 l2) l2 (w l1 l2 l1 l3 l1 l3 l2 l4 l2 (p l2 l2 l2 l2 l2 l3 l3 l3 l4 l5))) = true) := ⟨by decide +kernel⟩
def A6_8_7 : PLift (AT6 6 78 1 2 (p l0 l1 l1 l1 l1 l1 l1 l1 l1 l2) = true) := ⟨by decide +kernel⟩
def A6_8_8 : PLift (AT6 6 88 1 2 (w l2 l1 l3 l1 (w l1 l2 l1 l2 l1 l2 l1 l3 l2 l3) l2 (w l2 l1 l2 l1 l2 l1 l3 l2 l4 l2) l3 (w l1 l2 l1 l2 l1 l4 l2 l4 l2 (p l2 l2 l2 l2 l2 l3 l3 l4 l4 l6)) (p l1 l1 l1 l1 l1 l1 l2 l2 l2 l3)) = true) := ⟨by decide +kernel⟩
def A6_8_9 : PLift (AT6 6 98 1 2 (p l0 l1 l1 l1 l1 l1 l1 l2 l2 l4) = true) := ⟨by decide +kernel⟩
theorem A6_8 : ∃ c, AT6 6 8 1 1 c = true :=
  ⟨_, checkTree_W (by decide) A6_8_0.1 A6_8_1.1 A6_8_2.1 A6_8_3.1 A6_8_4.1 A6_8_5.1 A6_8_6.1 A6_8_7.1 A6_8_8.1 A6_8_9.1⟩
def A6_9 : PLift (AT6 6 9 1 1 (p l0 l0 l0 l0 l0 l0 l0 l1 l1 l1) = true) := ⟨by decide +kernel⟩
def A7_1 : PLift (AT7 7 1 1 1 l0 = true) := ⟨by decide +kernel⟩
def A7_2_0 : PLift (AT7 7 2 1 2 l1 = true) := ⟨by decide +kernel⟩
def A7_2_1 : PLift (AT7 7 12 1 2 (w l1 l4 l1 l4 l1 l4 l1 (w l2 l3 l2 l3 l2 l3 l2 l3 l2 l3) l1 (w l2 l2 l2 l2 l2 l2 l2 l2 l3 l2)) = true) := ⟨by decide +kernel⟩
def A7_2_2 : PLift (AT7 7 22 1 2 l1 = true) := ⟨by decide +kernel⟩
def A7_2_3 : PLift (AT7 7 32 1 2 (w l4 l1 l4 l1 l3 l2 l4 l2 (w l2 l2 l2 l2 l2 l2 l2 l2 l2 l2) l2) = true) := ⟨by decide +kernel⟩
def A7_2_4 : PLift (AT7 7 42 1 2 l1 = true) := ⟨by decide +kernel⟩
def A7_2_5 : PLift (AT7 7 52 1 2 (p l3 l5 l2 l3 l4 l5 l4 (w l1 l3 l1 l3 l1 l3 l1 l4 l1 l4) (w l1 l3 l1 l3 l1 l3 l1 l3 l1 l4) (w l1 l3 l1 l4 l1 l4 l1 l5 l1 l6)) = true) := ⟨by decide +kernel⟩
def A7_2_6 : PLift (AT7 7 62 1 2 l1 = true) := ⟨by decide +kernel⟩
def A7_2_7 : PLift (AT7 7 72 1 2 (w l3 l2 l4 l2 l4 l2 l4 l2 (w l2 l3 l2 l3 l2 l3 l2 l3 l2 l4) l2) = true) := ⟨by decide +kernel⟩
def A7_2_8 : PLift (AT7 7 82 1 2 l2 = true) := ⟨by decide +kernel⟩
def A7_2_9 : PLift (AT7 7 92 1 2 (w l1 (w l2 l2 l2 l2 l2 l2 l2 l2 l2 l2) l2 (w l2 l3 l2 l3 l2 l3 l2 l3 l2 l4) l2 (w l2 l2 l2 l2 l3 l2 l3 l2 l3 l3) l2 (w l2 l3 l2 l3 l2 l4 l2 l4 l2 l5) l2 (w l3 l2 l3 l2 l3 l3 l3 l3 l5 l4)) = true) := ⟨by decide +kernel⟩
theorem A7_2 : ∃ c, AT7 7 2 1 1 c = true :=
  ⟨_, checkTree_W (by decide) A7_2_0.1 A7_2_1.1 A7_2_2.1 A7_2_3.1 A7_2_4.1 A7_2_5.1 A7_2_6.1 A7_2_7.1 A7_2_8.1 A7_2_9.1⟩
def A7_3 : PLift (AT7 7 3 1 1 l0 = true) := ⟨by decide +kernel⟩
def A7_4_0 : PLift (AT7 7 4 1 2 (w l1 l3 l1 l4 l1 l3 l1 l4 l1 l4) = true) := ⟨by decide +kernel⟩
def A7_4_1 : PLift (AT7 7 14 1 2 l1 = true) := ⟨by decide +kernel⟩
def A7_4_2 : PLift (AT7 7 24 1 2 (w l3 l1 l3 l1 l3 l1 l3 l1 l4 l1) = true) := ⟨by decide +kernel⟩
def A7_4_3 : PLift (AT7 7 34 1 2 l2 = true) := ⟨by decide +kernel⟩
def A7_4_4 : PLift (AT7 7 44 1 2 (w l1 l3 l1 l4 l1 (w l2 l2 l2 l2 l2 l2 l3 l2 l3 l2) l2 l5 l2 (w l2 l2 l3 l2 l3 l2 l3 l2 l3 l2)) = true) := ⟨by decide +kernel⟩
def A7_4_5 : PLift (AT7 7 54 1 2 l2 = true) := ⟨by decide +kernel⟩
def A7_4_6 : PLift (AT7 7 64 1 2 (w l4 l2 l4 l2 l5 l2 (p l2 l3 l2 l2 l3 l3 l3 l4 l3 l4) l2 (w l2 l2 l2 l2 l3 l2 l3 l2 l3 l2) l3) = true) := ⟨by decide +kernel⟩
def A7_4_7 : PLift (AT7 7 74 1 2 (w l1 l1 l1 l1 l1 l2 l1 l2 l2 l3) = true) := ⟨by decide +kernel⟩
def A7_4_8 : PLift (AT7 7 84 1 2 (w l1 l5 l1 (w l2 l2 l2 l2 l3 l2 l3 l2 l3 l2) l2 (w l2 l2 l2 l3 l2 l3 l2 l4 l2 l4) l2 (w l3 l2 l3 l2 l3 l2 l3 l2 l4 l3) l2 (w l2 l3 l2 l4 l2 l4 l2 (p l2 l3 l2 l3 l3 l3 l3 l4 l4 l5) l2 (w l2 l3 l2 l3 l3 l4 l3 l4 l4 l6))) = true) := ⟨by decide +kernel⟩
def A7_4_9 : PLift (AT7 7 94 1 2 (p l1 l1 l1 l1 l1 l2 l2 l4 l2 (p l1 l1 l1 l1 l1 l2 l2 l2 l2 l3)) = true) := ⟨by decide +kernel⟩
theorem A7_4 : ∃ c, AT7 7 4 1 1 c = true :=
  ⟨_, checkTree_W (by decide) A7_4_0.1 A7_4_1.1 A7_4_2.1 A7_4_3.1 A7_4_4.1 A7_4_5.1 A7_4_6.1 A7_4_7.1 A7_4_8.1 A7_4_9.1⟩
def A7_5 : PLift (AT7 7 5 1 1 (w l1 l1 l2 l2 l2 l2 l2 l3 l4 l4) = true) := ⟨by decide +kernel⟩
def A7_6_0 : PLift (AT7 7 6 1 2 l1 = true) := ⟨by decide +kernel⟩
def A7_6_1 : PLift (AT7 7 16 1 2 (w l3 l2 l3 l2 l3 l2 l3 l2 l3 l2) = true) := ⟨by decide +kernel⟩
def A7_6_2 : PLift (AT7 7 26 1 2 l1 = true) := ⟨by decide +kernel⟩
def A7_6_3 : PLift (AT7 7 36 1 2 (w l1 l4 l1 l5 l1 (w l2 l2 l2 l3 l2 l3 l2 l4 l2 l4) l2 (w l2 l2 l2 l2 l3 l2 l3 l2 l3 l3) l2 (w l2 l3 l2 l3 l2 l4 l2 l4 l2 l5)) = true) := ⟨by decide +kernel⟩
def A7_6_4 : PLift (AT7 7 46 1 2 l2 = true) := ⟨by decide +kernel⟩
def A7_6_5 : PLift (AT7 7 56 1 2 (w l3 l2 l4 l2 l5 l3 (w l2 l2 l3 l2 l3 l2 l3 l2 l4 l2) l3 (w l2 l3 l2 l3 l2 l4 l2 l4 l2 l6) (p l1 l2 l1 l2 l2 l2 l2 l2 l2 l4)) = true) := ⟨by decide +kernel⟩
def A7_6_6 : PLift (AT7 7 66 1 2 l3 = true) := ⟨by decide +kernel⟩
def A7_6_70 : PLift (AT7 7 76 1 3 l1 = true) := ⟨by decide +kernel⟩
def A7_6_71 : PLift (AT7 7 176 1 3 (w l2 l2 l2 l2 l2 l2 l2 l2 l2 l2) = true) := ⟨by decide +kernel⟩
def A7_6_72 : PLift (AT7 7 276 1 3 l1 = true) := ⟨by decide +kernel⟩
def A7_6_73 : PLift (AT7 7 376 1 3 (w l2 l3 l2 l3 l2 l3 l2 l4 l2 l5) = true) := ⟨by decide +kernel⟩
def A7_6_74 : PLift (AT7 7 476 1 3 l2 = true) := ⟨by decide +kernel⟩
def A7_6_75 : PLift (AT7 7 576 1 3 (w l2 l2 l2 l2 l3 l2 l3 l3 l3 l3) = true) := ⟨by decide +kernel⟩
def A7_6_76 : PLift (AT7 7 676 1 3 l3 = true) := ⟨by decide +kernel⟩
def A7_6_77 : PLift (AT7 7 776 1 3 (w l2 l3 l2 l4 l2 l5 l2 l6 l3 (p l2 l3 l2 l3 l3 l4 l4 l5 l4 l7)) = true) := ⟨by decide +kernel⟩
def A7_6_78 : PLift (AT7 7 876 1 3 l3 = true) := ⟨by decide +kernel⟩
def A7_6_79 : PLift (AT7 7 976 1 3 (w l2 l2 l3 l3 l4 l4 l6 l5 (p l2 l2 l2 l3 l3 l3 l3 l4 l4 l5) (w l2 l2 l2 l3 l2 l3 l2 l4 l3 (p l2 l2 l2 l2 l2 l3 l3 l4 l3 l6))) = true) := ⟨by decide +kernel⟩
def A7_6_8 : PLift (AT7 7 86 1 2 (w l1 l1 l1 l1 l1 l2 l1 l2 l2 l3) = true) := ⟨by decide +kernel⟩
def A7_6_90 : PLift (AT7 7 96 1 3 l4 = true) := ⟨by decide +kernel⟩
def A7_6_91 : PLift (AT7 7 196 1 3 l2 = true) := ⟨by decide +kernel⟩
def A7_6_92 : PLift (AT7 7 296 1 3 (w l2 l2 l2 l2 l2 l3 l2 l3 l2 l3) = true) := ⟨by decide +kernel⟩
def A7_6_93 : PLift (AT7 7 396 1 3 l2 = true) := ⟨by decide +kernel⟩
def A7_6_94 : PLift (AT7 7 496 1 3 (w l2 l2 l2 l2 l2 l2 l3 l2 l3 l3) = true) := ⟨by decide +kernel⟩
def A7_6_95 : PLift (AT7 7 596 1 3 l5 = true) := ⟨by decide +kernel⟩
def A7_6_96 : PLift (AT7 7 696 1 3 (w l2 l2 l2 l3 l2 l4 l2 l4 l3 (p l2 l2 l2 l3 l3 l3 l3 l4 l4 l5)) = true) := ⟨by decide +kernel⟩
def A7_6_97 : PLift (AT7 7 796 1 3 (p l1 l2 l1 l2 l2 l2 l2 l3 l3 l6) = true) := ⟨by decide +kernel⟩
def A7_6_98 : PLift (AT7 7 896 1 3 (w l2 l2 l3 l2 l3 l3 l5 l3 (p l2 l2 l2 l3 l3 l3 l3 l4 l4 l5) l6) = true) := ⟨by decide +kernel⟩
def A7_6_99 : PLift (AT7 7 996 1 3 (w l1 l2 l2 l2 l2 l4 l2 l5 l3 (w l1 l2 l1 l2 l2 l3 l2 l4 l3 l6)) = true) := ⟨by decide +kernel⟩
theorem A7_6 : ∃ c, AT7 7 6 1 1 c = true :=
  ⟨_, checkTree_W (by decide) A7_6_0.1 A7_6_1.1 A7_6_2.1 A7_6_3.1 A7_6_4.1 A7_6_5.1 A7_6_6.1 (checkTree_W (by decide) A7_6_70.1 A7_6_71.1 A7_6_72.1 A7_6_73.1 A7_6_74.1 A7_6_75.1 A7_6_76.1 A7_6_77.1 A7_6_78.1 A7_6_79.1) A7_6_8.1 (checkTree_W (by decide) A7_6_90.1 A7_6_91.1 A7_6_92.1 A7_6_93.1 A7_6_94.1 A7_6_95.1 A7_6_96.1 A7_6_97.1 A7_6_98.1 A7_6_99.1)⟩
def A7_7 : PLift (AT7 7 7 1 1 (p l0 l0 l0 l0 l1 l1 l1 l1 l1 l2) = true) := ⟨by decide +kernel⟩
def A7_8_0 : PLift (AT7 7 8 1 2 (w l3 l1 l3 l1 l2 l1 l3 l1 l3 l1) = true) := ⟨by decide +kernel⟩
def A7_8_1 : PLift (AT7 7 18 1 2 l1 = true) := ⟨by decide +kernel⟩
def A7_8_2 : PLift (AT7 7 28 1 2 (p l3 l4 l2 l3 l4 l4 l4 (w l1 l3 l1 l3 l1 l3 l1 l3 l1 l4) l5 (w l1 l3 l1 l3 l1 l3 l1 l4 l1 l5)) = true) := ⟨by decide +kernel⟩
def A7_8_3 : PLift (AT7 7 38 1 2 l4 = true) := ⟨by decide +kernel⟩
def A7_8_4 : PLift (AT7 7 48 1 2 (w l3 l2 l3 l2 l4 l2 (w l1 l2 l2 l3 l2 l3 l2 l3 l2 l4) l3 (w l2 l2 l2 l2 l3 l2 l3 l2 l4 l2) l4) = true) := ⟨by decide +kernel⟩
def A7_8_5 : PLift (AT7 7 58 1 2 (p l1 l1 l1 l1 l1 l2 l2 l3 l2 (p l1 l1 l1 l1 l1 l2 l2 l3 l2 l3)) = true) := ⟨by decide +kernel⟩
def A7_8_60 : PLift (AT7 7 68 1 3 l1 = true) := ⟨by decide +kernel⟩
def A7_8_61 : PLift (AT7 7 168 1 3 l4 = true) := ⟨by decide +kernel⟩
def A7_8_62 : PLift (AT7 7 268 1 3 l2 = true) := ⟨by decide +kernel⟩
def A7_8_63 : PLift (AT7 7 368 1 3 (w l2 l2 l2 l2 l3 l2 l3 l2 l3 l2) = true) := ⟨by decide +kernel⟩
def A7_8_64 : PLift (AT7 7 468 1 3 l2 = true) := ⟨by decide +kernel⟩
def A7_8_65 : PLift (AT7 7 568 1 3 (p l2 l3 l2 l3 l3 l4 l4 l4 l4 l6) = true) := ⟨by decide +kernel⟩
def A7_8_66 : PLift (AT7 7 668 1 3 l3 = true) := ⟨by decide +kernel⟩
def A7_8_67 : PLift (AT7 7 768 1 3 (w l2 l2 l3 l2 l3 l2 l4 l3 l6 l3) = true) := ⟨by decide +kernel⟩
def A7_8_68 : PLift (AT7 7 868 1 3 (p l1 l2 l1 l2 l2 l2 l2 l2 l2 l3) = true) := ⟨by decide +kernel⟩
def A7_8_69 : PLift (AT7 7 968 1 3 (w l2 l3 l2 l4 l2 l6 l2 (w l2 l2 l2 l3 l3 l3 l4 l4 l4 l5) l3 (w l2 l3 l3 l3 l3 l4 l4 l5 l5 (p l2 l3 l2 l3 l3 l4 l4 l5 l5 l7))) = true) := ⟨by decide +kernel⟩
def A7_8_7 : PLift (AT7 7 78 1 2 (p l1 l1 l1 l2 l2 l2 l2 l4 l3 (p l1 l1 l1 l1 l1 l2 l2 l3 l2 l6)) = true) := ⟨by decide +kernel⟩
def A7_8_80 : PLift (AT7 7 88 1 3 l4 = true) := ⟨by decide +kernel⟩
def A7_8_81 : PLift (AT7 7 188 1 3 l2 = true) := ⟨by decide +kernel⟩
def A7_8_82 : PLift (AT7 7 288 1 3 l4 = true) := ⟨by decide +kernel⟩
def A7_8_83 : PLift (AT7 7 388 1 3 l3 = true) := ⟨by decide +kernel⟩
def A7_8_84 : PLift (AT7 7 488 1 3 (w l2 l2 l2 l3 l2 l3 l2 l4 l2 l4) = true) := ⟨by decide +kernel⟩
def A7_8_85 : PLift (AT7 7 588 1 3 l4 = true) := ⟨by decide +kernel⟩
def A7_8_86 : PLift (AT7 7 688 1 3 (w l2 l2 l2 l2 l3 l2 l5 l3 l5 l4) = true) := ⟨by decide +kernel⟩
def A7_8_87 : PLift (AT7 7 788 1 3 (w l1 l1 l2 l2 l2 l2 l2 l3 l3 l4) = true) := ⟨by decide +kernel⟩
def A7_8_88 : PLift (AT7 7 888 1 3 (w l1 l3 l2 l4 l2 l5 l2 (p l2 l2 l2 l3 l3 l3 l4 l4 l4 l5) l3 (p l2 l3 l2 l3 l3 l4 l4 l6 l6 (p l2 l2 l2 l3 l3 l4 l4 l5 l5 l7))) = true) := ⟨by decide +kernel⟩
def A7_8_89 : PLift (AT7 7 988 1 3 (p l1 l2 l1 l2 l2 l3 l3 l5 l5 (p l1 l2 l1 l2 l2 l2 l2 l4 l4 (p l1 l2 l1 l2 l2 l2 l2 l3 l3 l6))) = true) := ⟨by decide +kernel⟩
def A7_8_9 : PLift (AT7 7 98 1 2 (w l1 l1 l1 l2 l2 l4 l3 (w l1 l1 l1 l1 l1 l2 l2 l3 l2 l5) (p l1 l1 l1 l1 l1 l2 l2 l3 l3 l5) (w l1 l1 l1 l2 l2 l3 l2 (p l1 l1 l1 l1 l1 l2 l2 l3 l2 l5) l4 (w l1 l1 l1 l2 l2 l3 l2 l4 l4 (p l1 l1 l1 l2 l2 l2 l2 l4 l3 (p l1 l1 l1 l2 l2 l2 l2 l4 l3 l7))))) = true) := ⟨by decide +kernel⟩
theorem A7_8 : ∃ c, AT7 7 8 1 1 c = true :=
  ⟨_, checkTree_W (by decide) A7_8_0.1 A7_8_1.1 A7_8_2.1 A7_8_3.1 A7_8_4.1 A7_8_5.1 (checkTree_W (by decide) A7_8_60.1 A7_8_61.1 A7_8_62.1 A7_8_63.1 A7_8_64.1 A7_8_65.1 A7_8_66.1 A7_8_67.1 A7_8_68.1 A7_8_69.1) A7_8_7.1 (checkTree_W (by decide) A7_8_80.1 A7_8_81.1 A7_8_82.1 A7_8_83.1 A7_8_84.1 A7_8_85.1 A7_8_86.1 A7_8_87.1 A7_8_88.1 A7_8_89.1) A7_8_9.1⟩
def A7_9 : PLift (AT7 7 9 1 1 (w l0 l0 l0 l0 l1 l1 l1 l2 l2 l2) = true) := ⟨by decide +kernel⟩
def A8_1 : PLift (AT8 8 1 1 1 l1 = true) := ⟨by decide +kernel⟩
def A8_2_0 : PLift (AT8 8 2 1 2 l1 = true) := ⟨by decide +kernel⟩
def A8_2_1 : PLift (AT8 8 12 1 2 (w l1 l4 l1 l4 l1 l4 l1 l5 l1 l5) = true) := ⟨by decide +kernel⟩
def A8_2_2 : PLift (AT8 8 22 1 2 l1 = true) := ⟨by decide +kernel⟩
def A8_2_3 : PLift (AT8 8 32 1 2 (w l4 l1 l4 l1 l4 l2 l5 l2 (w l3 l2 l3 l2 l3 l2 l3 l2 l3 l2) l2) = true) := ⟨by decide +kernel⟩
def A8_2_4 : PLift (AT8 8 42 1 2 l1 = true) := ⟨by decide +kernel⟩
def A8_2_5 : PLift (AT8 8 52 1 2 (p l3 l3 l4 l4 l3 l4 l4 l4 l4 (w l1 l3 l1 l3 l1 l3 l2 l4 l2 l4)) = true) := ⟨by decide +kernel⟩
def A8_2_6 : PLift (AT8 8 62 1 2 l2 = true) := ⟨by decide +kernel⟩
def A8_2_7 : PLift (AT8 8 72 1 2 (w l3 l2 l4 l2 l4 l2 l4 l2 (w l2 l3 l2 l3 l2 l3 l2 l3 l2 l4) l2) = true) := ⟨by decide +kernel⟩
def A8_2_8 : PLift (AT8 8 82 1 2 l3 = true) := ⟨by decide +kernel⟩
def A8_2_9 : PLift (AT8 8 92 1 2 (w l2 l5 l2 (w l2 l3 l2 l3 l2 l3 l2 l3 l2 l4) l2 (w l3 l2 l3 l2 l3 l2 l3 l2 l4 l3) l2 (w l2 l3 l2 l3 l2 l3 l2 l4 l2 l4) l3 (w l3 l2 l3 l2 l3 l2 l4 l2 l6 l3)) = true) := ⟨by decide +kernel⟩
theorem A8_2 : ∃ c, AT8 8 2 1 1 c = true :=
  ⟨_, checkTree_W (by decide) A8_2_0.1 A8_2_1.1 A8_2_2.1 A8_2_3.1 A8_2_4.1 A8_2_5.1 A8_2_6.1 A8_2_7.1 A8_2_8.1 A8_2_9.1⟩
def A8_3 : PLift (AT8 8 3 1 1 l1 = true) := ⟨by decide +kernel⟩
def A8_4_0 : PLift (AT8 8 4 1 2 (w l2 l3 l1 l4 l2 l3 l2 l4 l1 l4) = true) := ⟨by decide +kernel⟩
def A8_4_1 : PLift (AT8 8 14 1 2 l2 = true) := ⟨by decide +kernel⟩
def A8_4_2 : PLift (AT8 8 24 1 2 (w l3 l1 l3 l2 l4 l2 l3 l2 l4 l2) = true) := ⟨by decide +kernel⟩
def A8_4_3 : PLift (AT8 8 34 1 2 l4 = true) := ⟨by decide +kernel⟩
def A8_4_4 : PLift (AT8 8 44 1 2 (w l1 l3 l2 l4 l2 (w l3 l2 l3 l2 l3 l2 l3 l2 l3 l2) l2 l5 l2 (w l2 l2 l3 l2 l3 l2 l3 l2 l4 l2)) = true) := ⟨by decide +kernel⟩
def A8_4_5 : PLift (AT8 8 54 1 2 l2 = true) := ⟨by decide +kernel⟩
def A8_4_6 : PLift (AT8 8 64 1 2 (w l5 l2 l4 l2 (w l3 l2 l3 l2 l3 l2 l3 l2 l4 l2) l2 (p l3 l3 l3 l4 l3 l3 l4 l4 l4 l5) l2 (w l2 l2 l3 l2 l3 l2 l3 l2 l4 l2) (w l2 l2 l1 l2 l2 l2 l2 l2 l2 l4)) = true) := ⟨by decide +kernel⟩
def A8_4_7 : PLift (AT8 8 74 1 2 (w l1 l1 l1 l1 l1 l2 l2 l2 l3 l4) = true) := ⟨by decide +kernel⟩
def A8_4_8 : PLift (AT8 8 84 1 2 (w l1 l4 l2 (w l2 l2 l3 l2 l3 l2 l3 l2 l3 l2) l2 (w l2 l3 l2 l3 l2 l3 l2 l4 l2 l4) l2 (w l3 l2 l3 l2 l3 l2 l4 l2 l4 l3) l2 (w l2 l3 l2 l4 l2 l4 l2 (p l2 l2 l3 l3 l3 l3 l4 l4 l4 l5) l3 (p l2 l2 l3 l3 l3 l3 l4 l4 l4 l5))) = true) := ⟨by decide +kernel⟩
def A8_4_9 : PLift (AT8 8 94 1 2 (w l1 l1 l1 l2 l2 l2 l3 l3 l3 (p l1 l1 l1 l2 l1 l2 l2 l2 l3 l6)) = true) := ⟨by decide +kernel⟩
theorem A8_4 : ∃ c, AT8 8 4 1 1 c = true :=
  ⟨_, checkTree_W (by decide) A8_4_0.1 A8_4_1.1 A8_4_2.1 A8_4_3.1 A8_4_4.1 A8_4_5.1 A8_4_6.1 A8_4_7.1 A8_4_8.1 A8_4_9.1⟩
def A8_5 : PLift (AT8 8 5 1 1 (w l2 l2 l2 l3 l3 l4 l4 (p l1 l1 l2 l2 l2 l2 l2 l2 l3 l4) (p l1 l1 l2 l2 l2 l2 l3 l3 l4 l6) (w l1 l1 l2 l2 l2 l2 l3 l3 l5 l4)) = true) := ⟨by decide +kernel⟩
def A8_6_0 : PLift (AT8 8 6 1 2 l1 = true) := ⟨by decide +kernel⟩
def A8_6_1 : PLift (AT8 8 16 1 2 (w l3 l2 l3 l2 l4 l2 l4 l2 l4 l2) = true) := ⟨by decide +kernel⟩
def A8_6_2 : PLift (AT8 8 26 1 2 l1 = true) := ⟨by decide +kernel⟩
def A8_6_3 : PLift (AT8 8 36 1 2 (p l3 l3 l3 l4 l3 l4 l4 (w l1 l3 l1 l3 l1 l4 l2 l4 l2 l4) l5 (w l1 l3 l1 l3 l1 l4 l2 l4 l2 l4)) = true) := ⟨by decide +kernel⟩
def A8_6_4 : PLift (AT8 8 46 1 2 (w l1 l1 l1 l1 l1 l1 l1 l2 l2 l2) = true) := ⟨by decide +kernel⟩
def A8_6_5 : PLift (AT8 8 56 1 2 (w l4 l2 l4 l2 (w l2 l3 l2 l3 l2 l3 l2 l3 l2 l4) l3 (w l3 l2 l3 l2 l3 l2 l4 l2 l4 l2) l3 (w l2 l3 l2 l4 l2 l4 l2 l5 l2 l6) (p l1 l1 l2 l2 l2 l2 l2 l3 l2 l3)) = true) := ⟨by decide +kernel⟩
def A8_6_6 : PLift (AT8 8 66 1 2 (p l1 l1 l1 l1 l1 l1 l2 l2 l2 l3) = true) := ⟨by decide +kernel⟩
def A8_6_70 : PLift (AT8 8 76 1 3 l2 = true) := ⟨by decide +kernel⟩
def A8_6_71 : PLift (AT8 8 176 1 3 l4 = true) := ⟨by decide +kernel⟩
def A8_6_72 : PLift (AT8 8 276 1 3 l2 = true) := ⟨by decide +kernel⟩
def A8_6_73 : PLift (AT8 8 376 1 3 (w l2 l3 l2 l3 l2 l3 l2 l4 l2 l5) = true) := ⟨by decide +kernel⟩
def A8_6_74 : PLift (AT8 8 476 1 3 l2 = true) := ⟨by decide +kernel⟩
def A8_6_75 : PLift (AT8 8 576 1 3 (w l2 l2 l3 l2 l3 l2 l3 l3 l4 l3) = true) := ⟨by decide +kernel⟩
def A8_6_76 : PLift (AT8 8 676 1 3 l4 = true) := ⟨by decide +kernel⟩
def A8_6_77 : PLift (AT8 8 776 1 3 (w l2 l3 l2 l4 l2 l5 l3 l5 l4 (p l2 l2 l3 l3 l3 l4 l4 l5 l5 l6)) = true) := ⟨by decide +kernel⟩
def A8_6_78 : PLift (AT8 8 876 1 3 l4 = true) := ⟨by decide +kernel⟩
def A8_6_79 : PLift (AT8 8 976 1 3 (w l3 l2 l3 l3 l4 l3 (p l2 l2 l3 l3 l3 l3 l4 l4 l4 l5) l5 (w l2 l3 l3 l3 l3 l4 l4 l5 l5 l5) (p l2 l2 l2 l2 l2 l2 l3 l3 l4 l5)) = true) := ⟨by decide +kernel⟩
def A8_6_8 : PLift (AT8 8 86 1 2 (w l1 l1 l1 l1 l1 l2 l2 l3 l3 (p l1 l1 l1 l1 l1 l2 l2 l2 l3 l4)) = true) := ⟨by decide +kernel⟩
def A8_6_90 : PLift (AT8 8 96 1 3 l4 = true) := ⟨by decide +kernel⟩
def A8_6_91 : PLift (AT8 8 196 1 3 l2 = true) := ⟨by decide +kernel⟩
def A8_6_92 : PLift (AT8 8 296 1 3 (w l2 l3 l2 l3 l2 l3 l2 l3 l2 l4) = true) := ⟨by decide +kernel⟩
def A8_6_93 : PLift (AT8 8 396 1 3 l2 = true) := ⟨by decide +kernel⟩
def A8_6_94 : PLift (AT8 8 496 1 3 (w l2 l2 l3 l2 l3 l2 l3 l2 l4 l3) = true) := ⟨by decide +kernel⟩
def A8_6_95 : PLift (AT8 8 596 1 3 l4 = true) := ⟨by decide +kernel⟩
def A8_6_96 : PLift (AT8 8 696 1 3 (w l2 l3 l2 l3 l2 l4 l2 l5 l3 (p l2 l2 l3 l3 l3 l3 l4 l4 l4 l5)) = true) := ⟨by decide +kernel⟩
def A8_6_97 : PLift (AT8 8 796 1 3 (p l1 l1 l2 l2 l2 l2 l2 l3 l3 l4) = true) := ⟨by decide +kernel⟩
def A8_6_98 : PLift (AT8 8 896 1 3 (w l2 l2 l3 l2 l4 l3 l6 l4 (p l2 l2 l3 l3 l3 l4 l4 l5 l5 l6) l6) = true) := ⟨by decide +kernel⟩
def A8_6_99 : PLift (AT8 8 996 1 3 (w l1 l2 l2 l2 l2 l3 l3 l4 l4 (p l1 l1 l1 l2 l2 l2 l2 l3 l3 l5)) = true) := ⟨by decide +kernel⟩
theorem A8_6 : ∃ c, AT8 8 6 1 1 c = true :=
  ⟨_, checkTree_W (by decide) A8_6_0.1 A8_6_1.1 A8_6_2.1 A8_6_3.1 A8_6_4.1 A8_6_5.1 A8_6_6.1 (checkTree_W (by decide) A8_6_70.1 A8_6_71.1 A8_6_72.1 A8_6_73.1 A8_6_74.1 A8_6_75.1 A8_6_76.1 A8_6_77.1 A8_6_78.1 A8_6_79.1) A8_6_8.1 (checkTree_W (by decide) A8_6_90.1 A8_6_91.1 A8_6_92.1 A8_6_93.1 A8_6_94.1 A8_6_95.1 A8_6_96.1 A8_6_97.1 A8_6_98.1 A8_6_99.1)⟩
def A8_7 : PLift (AT8 8 7 1 1 (p l0 l0 l1 l1 l1 l1 l3 l2 (p l0 l0 l0 l1 l1 l1 l1 l1 l1 l2) (w l0 l0 l0 l1 l1 l1 l2 l2 l2 (p l0 l0 l1 l1 l1 l1 l2 l1 l2 l5))) = true) := ⟨by decide +kernel⟩
def A8_8_0 : PLift (AT8 8 8 1 2 (w l3 l1 l3 l1 l3 l1 l3 l1 l4 l2) = true) := ⟨by decide +kernel⟩
def A8_8_1 : PLift (AT8 8 18 1 2 l1 = true) := ⟨by decide +kernel⟩
def A8_8_2 : PLift (AT8 8 28 1 2 (w l2 l4 l2 (w l2 l3 l2 l3 l2 l3 l2 l4 l2 l4) l2 l5 l2 (w l2 l2 l2 l3 l2 l3 l2 l3 l2 l4) l2 (w l3 l2 l3 l2 l3 l2 l4 l2 l4 l3)) = true) := ⟨by decide +kernel⟩
def A8_8_3 : PLift (AT8 8 38 1 2 (p l1 l1 l1 l1 l1 l1 l1 l2 l2 l2) = true) := ⟨by decide +kernel⟩
def A8_8_4 : PLift (AT8 8 48 1 2 (w l3 l2 l4 l2 (w l2 l2 l2 l2 l3 l2 l3 l2 l3 l2) l2 (w l2 l2 l2 l3 l2 l4 l2 l4 l2 l4) l4 (w l2 l2 l3 l2 l3 l2 l3 l2 l4 l3) l5) = true) := ⟨by decide +kernel⟩
def A8_8_5 : PLift (AT8 8 58 1 2 (p l1 l1 l1 l2 l2 l2 l3 l3 l3 (p l1 l1 l1 l2 l1 l2 l2 l2 l3 l5)) = true) := ⟨by decide +kernel⟩
def A8_8_60 : PLift (AT8 8 68 1 3 l1 = true) := ⟨by decide +kernel⟩
def A8_8_61 : PLift (AT8 8 168 1 3 l4 = true) := ⟨by decide +kernel⟩
def A8_8_62 : PLift (AT8 8 268 1 3 l2 = true) := ⟨by decide +kernel⟩
def A8_8_63 : PLift (AT8 8 368 1 3 (w l2 l2 l3 l2 l3 l2 l3 l2 l4 l2) = true) := ⟨by decide +kernel⟩
def A8_8_64 : PLift (AT8 8 468 1 3 l2 = true) := ⟨by decide +kernel⟩
def A8_8_65 : PLift (AT8 8 568 1 3 (w l2 l3 l2 l4 l2 l4 l2 l5 l2 (p l2 l2 l3 l3 l3 l3 l4 l4 l4 l5)) = true) := ⟨by decide +kernel⟩
def A8_8_66 : PLift (AT8 8 668 1 3 l5 = true) := ⟨by decide +kernel⟩
def A8_8_67 : PLift (AT8 8 768 1 3 (w l2 l2 l3 l2 l4 l2 l5 l3 (p l2 l2 l3 l3 l3 l4 l4 l4 l4 l5) l3) = true) := ⟨by decide +kernel⟩
def A8_8_68 : PLift (AT8 8 868 1 3 (p l1 l2 l2 l2 l2 l2 l3 l3 l3 l4) = true) := ⟨by decide +kernel⟩
def A8_8_690 : PLift (AT8 8 968 1 4 l2 = true) := ⟨by decide +kernel⟩
def A8_8_691 : PLift (AT8 8 1968 1 4 l3 = true) := ⟨by decide +kernel⟩
def A8_8_692 : PLift (AT8 8 2968 1 4 l2 = true) := ⟨by decide +kernel⟩
def A8_8_693 : PLift (AT8 8 3968 1 4 l4 = true) := ⟨by decide +kernel⟩
def A8_8_694 : PLift (AT8 8 4968 1 4 l2 = true) := ⟨by decide +kernel⟩
def A8_8_695 : PLift (AT8 8 5968 1 4 l6 = true) := ⟨by decide +kernel⟩
def A8_8_696 : PLift (AT8 8 6968 1 4 l3 = true) := ⟨by decide +kernel⟩
def A8_8_697 : PLift (AT8 8 7968 1 4 (p l2 l2 l3 l3 l3 l4 l4 l4 l5 l6) = true) := ⟨by decide +kernel⟩
def A8_8_698 : PLift (AT8 8 8968 1 4 l4 = true) := ⟨by decide +kernel⟩
def A8_8_699 : PLift (AT8 8 9968 1 4 (p l2 l2 l3 l3 l4 l4 l5 l5 l6 (p l2 l3 l3 l3 l3 l4 l4 l5 l5 l7)) = true) := ⟨by decide +kernel⟩
def A8_8_7 : PLift (AT8 8 78 1 2 (p l1 l1 l1 l2 l2 l2 l3 (w l1 l1 l1 l1 l1 l2 l2 l3 l2 l4) l4 (w l1 l1 l1 l1 l2 l2 l2 l4 l3 l5)) = true) := ⟨by decide +kernel⟩
def A8_8_80 : PLift (AT8 8 88 1 3 l4 = true) := ⟨by decide +kernel⟩
def A8_8_81 : PLift (AT8 8 188 1 3 l2 = true) := ⟨by decide +kernel⟩
def A8_8_82 : PLift (AT8 8 288 1 3 l4 = true) := ⟨by decide +kernel⟩
def A8_8_83 : PLift (AT8 8 388 1 3 l5 = true) := ⟨by decide +kernel⟩
def A8_8_84 : PLift (AT8 8 488 1 3 (w l2 l3 l2 l3 l2 l4 l2 l4 l3 l5) = true) := ⟨by decide +kernel⟩
def A8_8_85 : PLift (AT8 8 588 1 3 l4 = true) := ⟨by decide +kernel⟩
def A8_8_86 : PLift (AT8 8 688 1 3 (w l3 l2 l3 l2 l4 l2 (p l2 l2 l3 l3 l3 l3 l4 l4 l4 l5) l4 (p l2 l2 l3 l3 l3 l3 l4 l4 l5 l5) l6) = true) := ⟨by decide +kernel⟩
def A8_8_87 : PLift (AT8 8 788 1 3 (w l1 l1 l2 l2 l2 l3 l3 l3 l5 l5) = true) := ⟨by decide +kernel⟩
def A8_8_880 : PLift (AT8 8 888 1 4 l2 = true) := ⟨by decide +kernel⟩
def A8_8_881 : PLift (AT8 8 1888 1 4 l3 = true) := ⟨by decide +kernel⟩
def A8_8_882 : PLift (AT8 8 2888 1 4 l2 = true) := ⟨by decide +kernel⟩
def A8_8_883 : PLift (AT8 8 3888 1 4 l4 = true) := ⟨by decide +kernel⟩
def A8_8_884 : PLift (AT8 8 4888 1 4 l2 = true) := ⟨by decide +kernel⟩
def A8_8_885 : PLift (AT8 8 5888 1 4 l5 = true) := ⟨by decide +kernel⟩
def A8_8_886 : PLift (AT8 8 6888 1 4 l3 = true) := ⟨by decide +kernel⟩
def A8_8_887 : PLift (AT8 8 7888 1 4 (p l2 l2 l3 l3 l3 l4 l4 l5 l5 l6) = true) := ⟨by decide +kernel⟩
def A8_8_888 : PLift (AT8 8 8888 1 4 l4 = true) := ⟨by decide +kernel⟩
def A8_8_889 : PLift (AT8 8 9888 1 4 (w l2 l3 l3 l4 l4 l5 l5 l6 l6 (p l2 l2 l3 l3 l3 l4 l4 l5 l6 l7)) = true) := ⟨by decide +kernel⟩
def A8_8_890 : PLift (AT8 80 988 2 3 l2 = true) := ⟨by decide +kernel⟩
def A8_8_891 : PLift (AT8 81 988 2 3 l2 = true) := ⟨by decide +kernel⟩
def A8_8_892 : PLift (AT8 82 988 2 3 l2 = true) := ⟨by decide +kernel⟩
def A8_8_893 : PLift (AT8 83 988 2 3 l3 = true) := ⟨by decide +kernel⟩
def A8_8_894 : PLift (AT8 84 988 2 3 l2 = true) := ⟨by decide +kernel⟩
def A8_8_895 : PLift (AT8 85 988 2 3 l3 = true) := ⟨by decide +kernel⟩
def A8_8_896 : PLift (AT8 86 988 2 3 l4 = true) := ⟨by decide +kernel⟩
def A8_8_897 : PLift (AT8 87 988 2 3 l5 = true) := ⟨by decide +kernel⟩
def A8_8_898 : PLift (AT8 88 988 2 3 (p l1 l2 l2 l2 l2 l2 l3 l4 l3 l5) = true) := ⟨by decide +kernel⟩
def A8_8_8990 : PLift (AT8 89 988 2 4 l1 = true) := ⟨by decide +kernel⟩
def A8_8_8991 : PLift (AT8 89 1988 2 4 l2 = true) := ⟨by decide +kernel⟩
def A8_8_8992 : PLift (AT8 89 2988 2 4 l2 = true) := ⟨by decide +kernel⟩
def A8_8_8993 : PLift (AT8 89 3988 2 4 l2 = true) := ⟨by decide +kernel⟩
def A8_8_8994 : PLift (AT8 89 4988 2 4 l2 = true) := ⟨by decide +kernel⟩
def A8_8_8995 : PLift (AT8 89 5988 2 4 l3 = true) := ⟨by decide +kernel⟩
def A8_8_8996 : PLift (AT8 89 6988 2 4 l4 = true) := ⟨by decide +kernel⟩
def A8_8_8997 : PLift (AT8 89 7988 2 4 l5 = true) := ⟨by decide +kernel⟩
def A8_8_8998 : PLift (AT8 89 8988 2 4 l4 = true) := ⟨by decide +kernel⟩
def A8_8_89990 : PLift (AT8 890 9988 3 4 l1 = true) := ⟨by decide +kernel⟩
def A8_8_89991 : PLift (AT8 891 9988 3 4 l2 = true) := ⟨by decide +kernel⟩
def A8_8_89992 : PLift (AT8 892 9988 3 4 l2 = true) := ⟨by decide +kernel⟩
def A8_8_89993 : PLift (AT8 893 9988 3 4 l2 = true) := ⟨by decide +kernel⟩
def A8_8_89994 : PLift (AT8 894 9988 3 4 l2 = true) := ⟨by decide +kernel⟩
def A8_8_89995 : PLift (AT8 895 9988 3 4 l3 = true) := ⟨by decide +kernel⟩
def A8_8_89996 : PLift (AT8 896 9988 3 4 l4 = true) := ⟨by decide +kernel⟩
def A8_8_89997 : PLift (AT8 897 9988 3 4 l4 = true) := ⟨by decide +kernel⟩
def A8_8_89998 : PLift (AT8 898 9988 3 4 l5 = true) := ⟨by decide +kernel⟩
def A8_8_89999 : PLift (AT8 899 9988 3 4 (w l1 l2 l2 l2 l2 l3 l3 l5 l4 b) = true) := ⟨by decide +kernel⟩
def A8_8_90 : PLift (AT8 80 98 2 2 l1 = true) := ⟨by decide +kernel⟩
def A8_8_91 : PLift (AT8 81 98 2 2 l1 = true) := ⟨by decide +kernel⟩
def A8_8_92 : PLift (AT8 82 98 2 2 l1 = true) := ⟨by decide +kernel⟩
def A8_8_93 : PLift (AT8 83 98 2 2 l2 = true) := ⟨by decide +kernel⟩
def A8_8_94 : PLift (AT8 84 98 2 2 l2 = true) := ⟨by decide +kernel⟩
def A8_8_95 : PLift (AT8 85 98 2 2 l3 = true) := ⟨by decide +kernel⟩
def A8_8_96 : PLift (AT8 86 98 2 2 l4 = true) := ⟨by decide +kernel⟩
def A8_8_97 : PLift (AT8 87 98 2 2 (p l1 l1 l1 l1 l1 l2 l2 l3 l3 l5) = true) := ⟨by decide +kernel⟩
def A8_8_98 : PLift (AT8 88 98 2 2 (p l1 l1 l1 l1 l2 l2 l2 l3 l4 l6) = true) := ⟨by decide +kernel⟩
def A8_8_99 : PLift (AT8 89 98 2 2 (w l1 l1 l2 l2 l2 l3 l4 l5 (w l1 l1 l1 l2 l2 l2 l2 l3 l3 l6) (w l1 l1 l1 l2 l2 l3 l3 l5 l5 (p l1 l1 l1 l2 l2 l3 l3 l4 l4 (w l1 l1 l1 l2 l2 l3 l3 l4 l4 l7)))) = true) := ⟨by decide +kernel⟩
theorem A8_8 : ∃ c, AT8 8 8 1 1 c = true :=
  ⟨_, checkTree_W (by decide) A8_8_0.1 A8_8_1.1 A8_8_2.1 A8_8_3.1 A8_8_4.1 A8_8_5.1 (checkTree_W (by decide) A8_8_60.1 A8_8_61.1 A8_8_62.1 A8_8_63.1 A8_8_64.1 A8_8_65.1 A8_8_66.1 A8_8_67.1 A8_8_68.1 (checkTree_W (by decide) A8_8_690.1 A8_8_691.1 A8_8_692.1 A8_8_693.1 A8_8_694.1 A8_8_695.1 A8_8_696.1 A8_8_697.1 A8_8_698.1 A8_8_699.1)) A8_8_7.1 (checkTree_W (by decide) A8_8_80.1 A8_8_81.1 A8_8_82.1 A8_8_83.1 A8_8_84.1 A8_8_85.1 A8_8_86.1 A8_8_87.1 (checkTree_W (by decide) A8_8_880.1 A8_8_881.1 A8_8_882.1 A8_8_883.1 A8_8_884.1 A8_8_885.1 A8_8_886.1 A8_8_887.1 A8_8_888.1 A8_8_889.1) (checkTree_P (by decide) A8_8_890.1 A8_8_891.1 A8_8_892.1 A8_8_893.1 A8_8_894.1 A8_8_895.1 A8_8_896.1 A8_8_897.1 A8_8_898.1 (checkTree_W (by decide) A8_8_8990.1 A8_8_8991.1 A8_8_8992.1 A8_8_8993.1 A8_8_8994.1 A8_8_8995.1 A8_8_8996.1 A8_8_8997.1 A8_8_8998.1 (checkTree_P (by decide) A8_8_89990.1 A8_8_89991.1 A8_8_89992.1 A8_8_89993.1 A8_8_89994.1 A8_8_89995.1 A8_8_89996.1 A8_8_89997.1 A8_8_89998.1 A8_8_89999.1)))) (checkTree_P (by decide) A8_8_90.1 A8_8_91.1 A8_8_92.1 A8_8_93.1 A8_8_94.1 A8_8_95.1 A8_8_96.1 A8_8_97.1 A8_8_98.1 A8_8_99.1)⟩
def A8_9 : PLift (AT8 8 9 1 1 (p l0 l0 l0 l1 l1 l1 l2 (w l0 l0 l0 l0 l1 l1 l1 l2 l2 l2) (w l0 l0 l0 l1 l1 l1 l1 l2 l2 l3) (w l0 l0 l0 l1 l1 l1 l1 l3 l4 (p l0 l0 l0 l1 l1 l1 l1 l2 l2 l4))) = true) := ⟨by decide +kernel⟩
def A9_1 : PLift (AT9 9 1 1 1 l1 = true) := ⟨by decide +kernel⟩
def A9_2_0 : PLift (AT9 9 2 1 2 l2 = true) := ⟨by decide +kernel⟩
def A9_2_1 : PLift (AT9 9 12 1 2 (w l2 l5 l2 l5 l2 (w l3 l2 l3 l2 l3 l2 l3 l2 l3 l2) l2 (w l2 l4 l2 l4 l2 l4 l2 l4 l2 l4) l2 (w l3 l2 l3 l2 l4 l2 l3 l2 l4 l3)) = true) := ⟨by decide +kernel⟩
def A9_2_2 : PLift (AT9 9 22 1 2 l2 = true) := ⟨by decide +kernel⟩
def A9_2_3 : PLift (AT9 9 32 1 2 (w l4 l2 l5 l2 l5 l2 (w l2 l3 l2 l3 l2 l3 l2 l3 l2 l4) l2 (w l3 l2 l3 l2 l3 l2 l4 l2 l4 l3) l3) = true) := ⟨by decide +kernel⟩
def A9_2_4 : PLift (AT9 9 42 1 2 l2 = true) := ⟨by decide +kernel⟩
def A9_2_50 : PLift (AT9 9 52 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_2_51 : PLift (AT9 9 152 1 3 (w l2 l4 l2 l4 l2 l4 l2 l4 l2 l4) = true) := ⟨by decide +kernel⟩
def A9_2_52 : PLift (AT9 9 252 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_2_53 : PLift (AT9 9 352 1 3 (w l3 l2 l3 l2 l3 l2 l4 l2 l4 l3) = true) := ⟨by decide +kernel⟩
def A9_2_54 : PLift (AT9 9 452 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_2_55 : PLift (AT9 9 552 1 3 (p l3 l4 l3 l4 l4 l5 l4 l4 l4 l5) = true) := ⟨by decide +kernel⟩
def A9_2_56 : PLift (AT9 9 652 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_2_57 : PLift (AT9 9 752 1 3 (w l4 l2 l4 l2 l4 l2 l4 l3 l5 l3) = true) := ⟨by decide +kernel⟩
def A9_2_58 : PLift (AT9 9 852 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_2_59 : PLift (AT9 9 952 1 3 (p l3 l4 l4 l4 l4 l6 l4 l5 l5 (w l2 l4 l2 l4 l2 l4 l2 l5 l2 l5)) = true) := ⟨by decide +kernel⟩
def A9_2_6 : PLift (AT9 9 62 1 2 l2 = true) := ⟨by decide +kernel⟩
def A9_2_7 : PLift (AT9 9 72 1 2 (w l4 l2 (w l3 l2 l3 l2 l3 l2 l3 l2 l4 l2) l2 (w l2 l4 l2 l4 l2 l4 l2 l4 l2 l5) l3 (w l3 l2 l3 l2 l3 l2 l4 l2 l4 l2) l4 (w l2 l4 l2 l4 l2 l4 l2 l5 l2 l5) (p l2 l2 l2 l2 l2 l3 l2 l3 l2 l3)) = true) := ⟨by decide +kernel⟩
def A9_2_8 : PLift (AT9 9 82 1 2 l3 = true) := ⟨by decide +kernel⟩
def A9_2_90 : PLift (AT9 9 92 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_2_91 : PLift (AT9 9 192 1 3 (w l3 l2 l3 l2 l3 l2 l3 l3 l3 l3) = true) := ⟨by decide +kernel⟩
def A9_2_92 : PLift (AT9 9 292 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_2_93 : PLift (AT9 9 392 1 3 (w l2 l4 l2 l4 l2 l4 l2 l4 l2 l5) = true) := ⟨by decide +kernel⟩
def A9_2_94 : PLift (AT9 9 492 1 3 l3 = true) := ⟨by decide +kernel⟩
def A9_2_95 : PLift (AT9 9 592 1 3 (w l3 l2 l4 l3 l4 l3 l4 l4 l4 l4) = true) := ⟨by decide +kernel⟩
def A9_2_96 : PLift (AT9 9 692 1 3 l3 = true) := ⟨by decide +kernel⟩
def A9_2_97 : PLift (AT9 9 792 1 3 (w l2 l4 l2 l4 l2 l5 l3 l6 l3 (p l3 l4 l3 l4 l4 l4 l4 l5 l4 l6)) = true) := ⟨by decide +kernel⟩
def A9_2_98 : PLift (AT9 9 892 1 3 l4 = true) := ⟨by decide +kernel⟩
def A9_2_99 : PLift (AT9 9 992 1 3 (w l4 l3 l4 l3 l4 l4 l5 l4 (p l3 l3 l3 l4 l4 l4 l4 l4 l4 l5) l5) = true) := ⟨by decide +kernel⟩
theorem A9_2 : ∃ c, AT9 9 2 1 1 c = true :=
  ⟨_, checkTree_W (by decide) A9_2_0.1 A9_2_1.1 A9_2_2.1 A9_2_3.1 A9_2_4.1 (checkTree_W (by decide) A9_2_50.1 A9_2_51.1 A9_2_52.1 A9_2_53.1 A9_2_54.1 A9_2_55.1 A9_2_56.1 A9_2_57.1 A9_2_58.1 A9_2_59.1) A9_2_6.1 A9_2_7.1 A9_2_8.1 (checkTree_W (by decide) A9_2_90.1 A9_2_91.1 A9_2_92.1 A9_2_93.1 A9_2_94.1 A9_2_95.1 A9_2_96.1 A9_2_97.1 A9_2_98.1 A9_2_99.1)⟩
def A9_3 : PLift (AT9 9 3 1 1 l1 = true) := ⟨by decide +kernel⟩
def A9_4_0 : PLift (AT9 9 4 1 2 (w l2 l4 l2 l4 l2 l4 l2 l4 l2 l5) = true) := ⟨by decide +kernel⟩
def A9_4_1 : PLift (AT9 9 14 1 2 l2 = true) := ⟨by decide +kernel⟩
def A9_4_2 : PLift (AT9 9 24 1 2 (w l4 l2 l4 l2 l4 l2 l4 l2 l5 l2) = true) := ⟨by decide +kernel⟩
def A9_4_3 : PLift (AT9 9 34 1 2 (p l1 l1 l1 l2 l2 l2 l2 l2 l2 l2) = true) := ⟨by decide +kernel⟩
def A9_4_4 : PLift (AT9 9 44 1 2 (w l2 l4 l2 l5 l2 (w l3 l2 l3 l2 l4 l2 l4 l2 l4 l3) l2 (w l2 l3 l2 l3 l2 l4 l2 l4 l2 l4) l3 (w l3 l2 l4 l2 l4 l3 l4 l3 l4 l4)) = true) := ⟨by decide +kernel⟩
def A9_4_5 : PLift (AT9 9 54 1 2 (p l1 l1 l1 l2 l2 l2 l2 l2 l2 l3) = true) := ⟨by decide +kernel⟩
def A9_4_6 : PLift (AT9 9 64 1 2 (w l5 l2 l5 l2 (w l3 l2 l3 l2 l3 l2 l4 l2 l4 l2) l2 (p l3 l3 l3 l4 l4 l4 l4 l4 l4 l4) l4 (w l3 l2 l3 l2 l4 l2 l4 l3 l4 l3) (p l2 l2 l2 l2 l2 l2 l2 l3 l3 l3)) = true) := ⟨by decide +kernel⟩
def A9_4_7 : PLift (AT9 9 74 1 2 (p l1 l2 l2 l2 l2 l3 l2 l4 l4 (w l1 l2 l1 l2 l2 l2 l2 l3 l2 l4)) = true) := ⟨by decide +kernel⟩
def A9_4_80 : PLift (AT9 9 84 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_4_81 : PLift (AT9 9 184 1 3 (w l2 l4 l2 l4 l2 l4 l2 l4 l2 l4) = true) := ⟨by decide +kernel⟩
def A9_4_82 : PLift (AT9 9 284 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_4_83 : PLift (AT9 9 384 1 3 (w l3 l2 l3 l2 l4 l2 l4 l2 l4 l3) = true) := ⟨by decide +kernel⟩
def A9_4_84 : PLift (AT9 9 484 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_4_85 : PLift (AT9 9 584 1 3 (p l3 l3 l3 l4 l4 l4 l4 l5 l5 l5) = true) := ⟨by decide +kernel⟩
def A9_4_86 : PLift (AT9 9 684 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_4_87 : PLift (AT9 9 784 1 3 (w l3 l2 l4 l2 l4 l3 l4 l3 l5 l4) = true) := ⟨by decide +kernel⟩
def A9_4_88 : PLift (AT9 9 884 1 3 l4 = true) := ⟨by decide +kernel⟩
def A9_4_89 : PLift (AT9 9 984 1 3 (w l2 l4 l2 l5 l3 l5 l3 (p l3 l3 l3 l4 l4 l4 l4 l5 l5 l6) l4 (p l3 l3 l3 l4 l4 l5 l4 l5 l5 l6)) = true) := ⟨by decide +kernel⟩
def A9_4_9 : PLift (AT9 9 94 1 2 (p l1 l2 l2 l2 l2 l4 l2 (p l1 l2 l1 l2 l2 l2 l2 l3 l2 l4) (p l1 l1 l1 l2 l2 l2 l2 l2 l2 l4) (p l1 l2 l2 l2 l2 l3 l2 l4 l3 (p l1 l2 l2 l2 l2 l3 l2 l3 l3 l5))) = true) := ⟨by decide +kernel⟩
theorem A9_4 : ∃ c, AT9 9 4 1 1 c = true :=
  ⟨_, checkTree_W (by decide) A9_4_0.1 A9_4_1.1 A9_4_2.1 A9_4_3.1 A9_4_4.1 A9_4_5.1 A9_4_6.1 A9_4_7.1 (checkTree_W (by decide) A9_4_80.1 A9_4_81.1 A9_4_82.1 A9_4_83.1 A9_4_84.1 A9_4_85.1 A9_4_86.1 A9_4_87.1 A9_4_88.1 A9_4_89.1) A9_4_9.1⟩
def A9_5 : PLift (AT9 9 5 1 1 (w l2 l2 l3 l4 l4 l4 l4 (p l2 l2 l2 l2 l2 l2 l3 l3 l4 l4) (p l2 l2 l2 l2 l2 l2 l3 l4 l5 l5) (p l2 l2 l2 l2 l3 l3 l3 l4 l5 l6)) = true) := ⟨by decide +kernel⟩
def A9_6_0 : PLift (AT9 9 6 1 2 l2 = true) := ⟨by decide +kernel⟩
def A9_6_1 : PLift (AT9 9 16 1 2 (w l4 l2 l4 l3 l4 l3 l4 l3 l5 l5) = true) := ⟨by decide +kernel⟩
def A9_6_2 : PLift (AT9 9 26 1 2 l2 = true) := ⟨by decide +kernel⟩
def A9_6_30 : PLift (AT9 9 36 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_6_31 : PLift (AT9 9 136 1 3 (w l2 l4 l2 l4 l2 l4 l2 l4 l2 l4) = true) := ⟨by decide +kernel⟩
def A9_6_32 : PLift (AT9 9 236 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_6_33 : PLift (AT9 9 336 1 3 (w l3 l2 l3 l2 l3 l3 l3 l3 l4 l3) = true) := ⟨by decide +kernel⟩
def A9_6_34 : PLift (AT9 9 436 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_6_35 : PLift (AT9 9 536 1 3 (w l2 l4 l2 l4 l2 l5 l2 l5 l2 l5) = true) := ⟨by decide +kernel⟩
def A9_6_36 : PLift (AT9 9 636 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_6_37 : PLift (AT9 9 736 1 3 (w l3 l2 l3 l3 l4 l3 l4 l4 l5 l5) = true) := ⟨by decide +kernel⟩
def A9_6_38 : PLift (AT9 9 836 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_6_39 : PLift (AT9 9 936 1 3 (w l2 l4 l2 l4 l2 l5 l3 (w l3 l3 l3 l4 l3 l4 l4 l4 l4 l5) l3 (p l3 l4 l3 l4 l4 l5 l4 l5 l4 l6)) = true) := ⟨by decide +kernel⟩
def A9_6_4 : PLift (AT9 9 46 1 2 (p l1 l1 l1 l2 l2 l2 l2 l3 l2 l2) = true) := ⟨by decide +kernel⟩
def A9_6_50 : PLift (AT9 9 56 1 3 l4 = true) := ⟨by decide +kernel⟩
def A9_6_51 : PLift (AT9 9 156 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_6_52 : PLift (AT9 9 256 1 3 (w l3 l2 l3 l2 l3 l2 l4 l2 l4 l2) = true) := ⟨by decide +kernel⟩
def A9_6_53 : PLift (AT9 9 356 1 3 l3 = true) := ⟨by decide +kernel⟩
def A9_6_54 : PLift (AT9 9 456 1 3 (w l2 l4 l2 l4 l2 l4 l2 l4 l2 l5) = true) := ⟨by decide +kernel⟩
def A9_6_55 : PLift (AT9 9 556 1 3 (w l2 l2 l2 l2 l2 l3 l2 l3 l2 l4) = true) := ⟨by decide +kernel⟩
def A9_6_56 : PLift (AT9 9 656 1 3 (w l3 l2 l4 l2 l4 l2 l5 l2 l5 l3) = true) := ⟨by decide +kernel⟩
def A9_6_57 : PLift (AT9 9 756 1 3 (p l2 l2 l2 l2 l2 l3 l2 l4 l3 l4) = true) := ⟨by decide +kernel⟩
def A9_6_58 : PLift (AT9 9 856 1 3 (w l2 l4 l2 l4 l2 l6 l3 (p l3 l3 l3 l4 l4 l4 l4 l4 l4 l5) l3 (p l3 l3 l3 l4 l4 l5 l4 l4 l5 l5)) = true) := ⟨by decide +kernel⟩
def A9_6_59 : PLift (AT9 9 956 1 3 (p l2 l2 l2 l2 l2 l4 l3 l5 l4 l6) = true) := ⟨by decide +kernel⟩
def A9_6_6 : PLift (AT9 9 66 1 2 (p l1 l1 l1 l2 l2 l2 l2 l3 l3 l4) = true) := ⟨by decide +kernel⟩
def A9_6_70 : PLift (AT9 9 76 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_6_71 : PLift (AT9 9 176 1 3 (w l3 l2 l3 l2 l3 l3 l3 l2 l4 l3) = true) := ⟨by decide +kernel⟩
def A9_6_72 : PLift (AT9 9 276 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_6_73 : PLift (AT9 9 376 1 3 (w l2 l4 l2 l5 l2 l5 l2 (p l3 l3 l3 l4 l4 l4 l4 l4 l4 l5) l3 (p l3 l4 l3 l4 l4 l5 l4 l5 l4 l5)) = true) := ⟨by decide +kernel⟩
def A9_6_74 : PLift (AT9 9 476 1 3 l3 = true) := ⟨by decide +kernel⟩
def A9_6_75 : PLift (AT9 9 576 1 3 (w l3 l3 l3 l3 l4 l4 l4 l5 l5 l5) = true) := ⟨by decide +kernel⟩
def A9_6_76 : PLift (AT9 9 676 1 3 (p l2 l2 l2 l2 l2 l2 l2 l3 l3 l4) = true) := ⟨by decide +kernel⟩
def A9_6_770 : PLift (AT9 9 776 1 4 l2 = true) := ⟨by decide +kernel⟩
def A9_6_771 : PLift (AT9 9 1776 1 4 l4 = true) := ⟨by decide +kernel⟩
def A9_6_772 : PLift (AT9 9 2776 1 4 l3 = true) := ⟨by decide +kernel⟩
def A9_6_773 : PLift (AT9 9 3776 1 4 l5 = true) := ⟨by decide +kernel⟩
def A9_6_774 : PLift (AT9 9 4776 1 4 l3 = true) := ⟨by decide +kernel⟩
def A9_6_775 : PLift (AT9 9 5776 1 4 (w l3 l4 l3 l4 l4 l4 l4 l5 l4 l6) = true) := ⟨by decide +kernel⟩
def A9_6_776 : PLift (AT9 9 6776 1 4 l4 = true) := ⟨by decide +kernel⟩
def A9_6_777 : PLift (AT9 9 7776 1 4 (w l3 l4 l3 l4 l4 l5 l4 l6 l5 (w l3 l4 l3 l4 l4 l5 l4 l5 l4 l6)) = true) := ⟨by decide +kernel⟩
def A9_6_778 : PLift (AT9 9 8776 1 4 l6 = true) := ⟨by decide +kernel⟩
def A9_6_7790 : PLift (AT9 90 9776 2 4 l3 = true) := ⟨by decide +kernel⟩
def A9_6_7791 : PLift (AT9 91 9776 2 4 l4 = true) := ⟨by decide +kernel⟩
def A9_6_7792 : PLift (AT9 92 9776 2 4 l4 = true) := ⟨by decide +kernel⟩
def A9_6_7793 : PLift (AT9 93 9776 2 4 l5 = true) := ⟨by decide +kernel⟩
def A9_6_7794 : PLift (AT9 94 9776 2 4 l4 = true) := ⟨by decide +kernel⟩
def A9_6_7795 : PLift (AT9 95 9776 2 4 l6 = true) := ⟨by decide +kernel⟩
def A9_6_7796 : PLift (AT9 96 9776 2 4 l5 = true) := ⟨by decide +kernel⟩
def A9_6_7797 : PLift (AT9 97 9776 2 4 (w l3 l4 l3 l4 l4 l5 l4 l5 l5 l7) = true) := ⟨by decide +kernel⟩
def A9_6_7798 : PLift (AT9 98 9776 2 4 l6 = true) := ⟨by decide +kernel⟩
def A9_6_77990 : PLift (AT9 99 9776 2 5 l3 = true) := ⟨by decide +kernel⟩
def A9_6_77991 : PLift (AT9 99 19776 2 5 l4 = true) := ⟨by decide +kernel⟩
def A9_6_77992 : PLift (AT9 99 29776 2 5 l3 = true) := ⟨by decide +kernel⟩
def A9_6_77993 : PLift (AT9 99 39776 2 5 l4 = true) := ⟨by decide +kernel⟩
def A9_6_77994 : PLift (AT9 99 49776 2 5 l4 = true) := ⟨by decide +kernel⟩
def A9_6_77995 : PLift (AT9 99 59776 2 5 l5 = true) := ⟨by decide +kernel⟩
def A9_6_77996 : PLift (AT9 99 69776 2 5 l4 = true) := ⟨by decide +kernel⟩
def A9_6_77997 : PLift (AT9 99 79776 2 5 l6 = true) := ⟨by decide +kernel⟩
def A9_6_77998 : PLift (AT9 99 89776 2 5 l5 = true) := ⟨by decide +kernel⟩
def A9_6_779990 : PLift (AT9 990 99776 3 5 l3 = true) := ⟨by decide +kernel⟩
def A9_6_779991 : PLift (AT9 991 99776 3 5 l4 = true) := ⟨by decide +kernel⟩
def A9_6_779992 : PLift (AT9 992 99776 3 5 l3 = true) := ⟨by decide +kernel⟩
def A9_6_779993 : PLift (AT9 993 99776 3 5 l4 = true) := ⟨by decide +kernel⟩
def A9_6_779994 : PLift (AT9 994 99776 3 5 l4 = true) := ⟨by decide +kernel⟩
def A9_6_779995 : PLift (AT9 995 99776 3 5 l5 = true) := ⟨by decide +kernel⟩
def A9_6_779996 : PLift (AT9 996 99776 3 5 l4 = true) := ⟨by decide +kernel⟩
def A9_6_779997 : PLift (AT9 997 99776 3 5 l6 = true) := ⟨by decide +kernel⟩
def A9_6_779998 : PLift (AT9 998 99776 3 5 l5 = true) := ⟨by decide +kernel⟩
def A9_6_779999 : PLift (AT9 999 99776 3 5 b = true) := ⟨by decide +kernel⟩
def A9_6_78 : PLift (AT9 9 876 1 3 (p l2 l2 l2 l2 l2 l3 l2 l3 l4 l5) = true) := ⟨by decide +kernel⟩
def A9_6_790 : PLift (AT9 9 976 1 4 l4 = true) := ⟨by decide +kernel⟩
def A9_6_791 : PLift (AT9 9 1976 1 4 l3 = true) := ⟨by decide +kernel⟩
def A9_6_792 : PLift (AT9 9 2976 1 4 l4 = true) := ⟨by decide +kernel⟩
def A9_6_793 : PLift (AT9 9 3976 1 4 l4 = true) := ⟨by decide +kernel⟩
def A9_6_794 : PLift (AT9 9 4976 1 4 l6 = true) := ⟨by decide +kernel⟩
def A9_6_795 : PLift (AT9 9 5976 1 4 (p l2 l2 l2 l3 l3 l4 l3 l4 l3 l4) = true) := ⟨by decide +kernel⟩
def A9_6_796 : PLift (AT9 9 6976 1 4 (p l3 l3 l3 l4 l4 l5 l4 l5 l5 l6) = true) := ⟨by decide +kernel⟩
def A9_6_797 : PLift (AT9 9 7976 1 4 (w l2 l2 l2 l3 l3 l4 l4 l4 l4 l5) = true) := ⟨by decide +kernel⟩
def A9_6_798 : PLift (AT9 9 8976 1 4 (p l3 l3 l3 l4 l4 l5 l5 l6 l6 (w l3 l3 l3 l4 l4 l4 l4 l5 l5 l7)) = true) := ⟨by decide +kernel⟩
def A9_6_799 : PLift (AT9 9 9976 1 4 (p l2 l3 l3 l4 l4 l5 l4 l6 l5 (w l2 l3 l2 l3 l3 l4 l4 l5 l4 (p l2 l2 l2 l3 l3 l4 l3 l5 l4 l7))) = true) := ⟨by decide +kernel⟩
def A9_6_8 : PLift (AT9 9 86 1 2 (p l1 l1 l2 l2 l2 l3 l3 (p l1 l1 l1 l2 l2 l2 l2 l3 l3 l4) l4 (p l1 l1 l1 l2 l2 l2 l2 l3 l3 l5)) = true) := ⟨by decide +kernel⟩
def A9_6_90 : PLift (AT9 9 96 1 3 (w l3 l2 l3 l2 l3 l2 l3 l2 l3 l2) = true) := ⟨by decide +kernel⟩
def A9_6_91 : PLift (AT9 9 196 1 3 l3 = true) := ⟨by decide +kernel⟩
def A9_6_92 : PLift (AT9 9 296 1 3 (w l2 l4 l2 l4 l2 l4 l2 l4 l2 l5) = true) := ⟨by decide +kernel⟩
def A9_6_93 : PLift (AT9 9 396 1 3 (p l2 l2 l2 l2 l2 l3 l2 l3 l2 l4) = true) := ⟨by decide +kernel⟩
def A9_6_94 : PLift (AT9 9 496 1 3 (w l3 l2 l3 l2 l4 l3 l4 l4 l5 l5) = true) := ⟨by decide +kernel⟩
def A9_6_95 : PLift (AT9 9 596 1 3 (w l2 l2 l2 l2 l2 l3 l2 l4 l3 (p l2 l2 l2 l2 l2 l3 l2 l4 l3 l5)) = true) := ⟨by decide +kernel⟩
def A9_6_960 : PLift (AT9 9 696 1 4 l2 = true) := ⟨by decide +kernel⟩
def A9_6_961 : PLift (AT9 9 1696 1 4 l4 = true) := ⟨by decide +kernel⟩
def A9_6_962 : PLift (AT9 9 2696 1 4 l2 = true) := ⟨by decide +kernel⟩
def A9_6_963 : PLift (AT9 9 3696 1 4 l4 = true) := ⟨by decide +kernel⟩
def A9_6_964 : PLift (AT9 9 4696 1 4 l3 = true) := ⟨by decide +kernel⟩
def A9_6_965 : PLift (AT9 9 5696 1 4 l5 = true) := ⟨by decide +kernel⟩
def A9_6_966 : PLift (AT9 9 6696 1 4 l3 = true) := ⟨by decide +kernel⟩
def A9_6_967 : PLift (AT9 9 7696 1 4 (w l3 l3 l3 l4 l4 l4 l4 l5 l4 l6) = true) := ⟨by decide +kernel⟩
def A9_6_968 : PLift (AT9 9 8696 1 4 l4 = true) := ⟨by decide +kernel⟩
def A9_6_969 : PLift (AT9 9 9696 1 4 (p l3 l3 l3 l4 l4 l5 l5 l6 l5 (p l3 l3 l3 l4 l4 l4 l4 l5 l5 l6)) = true) := ⟨by decide +kernel⟩
def A9_6_97 : PLift (AT9 9 796 1 3 (p l2 l2 l2 l3 l3 l5 l4 (w l2 l2 l2 l2 l2 l3 l2 l4 l3 l5) l6 (p l2 l2 l2 l3 l3 l4 l3 l5 l5 (p l2 l2 l2 l3 l3 l4 l3 l5 l4 l7))) = true) := ⟨by decide +kernel⟩
def A9_6_980 : PLift (AT9 9 896 1 4 l3 = true) := ⟨by decide +kernel⟩
def A9_6_981 : PLift (AT9 9 1896 1 4 l2 = true) := ⟨by decide +kernel⟩
def A9_6_982 : PLift (AT9 9 2896 1 4 l4 = true) := ⟨by decide +kernel⟩
def A9_6_983 : PLift (AT9 9 3896 1 4 l3 = true) := ⟨by decide +kernel⟩
def A9_6_984 : PLift (AT9 9 4896 1 4 l5 = true) := ⟨by decide +kernel⟩
def A9_6_985 : PLift (AT9 9 5896 1 4 l5 = true) := ⟨by decide +kernel⟩
def A9_6_986 : PLift (AT9 9 6896 1 4 (p l3 l3 l3 l4 l4 l4 l4 l5 l5 l5) = true) := ⟨by decide +kernel⟩
def A9_6_987 : PLift (AT9 9 7896 1 4 l6 = true) := ⟨by decide +kernel⟩
def A9_6_988 : PLift (AT9 9 8896 1 4 (p l3 l3 l3 l4 l4 l5 l5 l5 l6 (p l3 l3 l3 l4 l4 l4 l4 l5 l5 l6)) = true) := ⟨by decide +kernel⟩
def A9_6_989 : PLift (AT9 9 9896 1 4 (w l2 l2 l2 l3 l3 l4 l4 l5 l4 (p l2 l2 l2 l3 l3 l4 l3 l4 l4 l6)) = true) := ⟨by decide +kernel⟩
def A9_6_990 : PLift (AT9 9 996 1 4 l2 = true) := ⟨by decide +kernel⟩
def A9_6_991 : PLift (AT9 9 1996 1 4 l3 = true) := ⟨by decide +kernel⟩
def A9_6_992 : PLift (AT9 9 2996 1 4 l2 = true) := ⟨by decide +kernel⟩
def A9_6_993 : PLift (AT9 9 3996 1 4 l4 = true) := ⟨by decide +kernel⟩
def A9_6_994 : PLift (AT9 9 4996 1 4 l3 = true) := ⟨by decide +kernel⟩
def A9_6_995 : PLift (AT9 9 5996 1 4 (p l2 l2 l2 l2 l2 l3 l3 l4 l4 l5) = true) := ⟨by decide +kernel⟩
def A9_6_996 : PLift (AT9 9 6996 1 4 l4 = true) := ⟨by decide +kernel⟩
def A9_6_997 : PLift (AT9 9 7996 1 4 (p l2 l2 l2 l3 l2 l4 l3 l5 l4 (w l2 l2 l2 l3 l2 l4 l3 l5 l4 l7)) = true) := ⟨by decide +kernel⟩
def A9_6_998 : PLift (AT9 9 8996 1 4 (p l2 l2 l2 l2 l2 l3 l3 l4 l4 l6) = true) := ⟨by decide +kernel⟩
def A9_6_999 : PLift (AT9 9 9996 1 4 (w l2 l2 l2 l3 l3 l5 l4 (p l2 l2 l2 l3 l2 l4 l3 l5 l4 l7) l5 (p l2 l2 l2 l3 l3 l5 l4 l6 l5 l7)) = true) := ⟨by decide +kernel⟩
theorem A9_6 : ∃ c, AT9 9 6 1 1 c = true :=
  ⟨_, checkTree_W (by decide) A9_6_0.1 A9_6_1.1 A9_6_2.1 (checkTree_W (by decide) A9_6_30.1 A9_6_31.1 A9_6_32.1 A9_6_33.1 A9_6_34.1 A9_6_35.1 A9_6_36.1 A9_6_37.1 A9_6_38.1 A9_6_39.1) A9_6_4.1 (checkTree_W (by decide) A9_6_50.1 A9_6_51.1 A9_6_52.1 A9_6_53.1 A9_6_54.1 A9_6_55.1 A9_6_56.1 A9_6_57.1 A9_6_58.1 A9_6_59.1) A9_6_6.1 (checkTree_W (by decide) A9_6_70.1 A9_6_71.1 A9_6_72.1 A9_6_73.1 A9_6_74.1 A9_6_75.1 A9_6_76.1 (checkTree_W (by decide) A9_6_770.1 A9_6_771.1 A9_6_772.1 A9_6_773.1 A9_6_774.1 A9_6_775.1 A9_6_776.1 A9_6_777.1 A9_6_778.1 (checkTree_P (by decide) A9_6_7790.1 A9_6_7791.1 A9_6_7792.1 A9_6_7793.1 A9_6_7794.1 A9_6_7795.1 A9_6_7796.1 A9_6_7797.1 A9_6_7798.1 (checkTree_W (by decide) A9_6_77990.1 A9_6_77991.1 A9_6_77992.1 A9_6_77993.1 A9_6_77994.1 A9_6_77995.1 A9_6_77996.1 A9_6_77997.1 A9_6_77998.1 (checkTree_P (by decide) A9_6_779990.1 A9_6_779991.1 A9_6_779992.1 A9_6_779993.1 A9_6_779994.1 A9_6_779995.1 A9_6_779996.1 A9_6_779997.1 A9_6_779998.1 A9_6_779999.1)))) A9_6_78.1 (checkTree_W (by decide) A9_6_790.1 A9_6_791.1 A9_6_792.1 A9_6_793.1 A9_6_794.1 A9_6_795.1 A9_6_796.1 A9_6_797.1 A9_6_798.1 A9_6_799.1)) A9_6_8.1 (checkTree_W (by decide) A9_6_90.1 A9_6_91.1 A9_6_92.1 A9_6_93.1 A9_6_94.1 A9_6_95.1 (checkTree_W (by decide) A9_6_960.1 A9_6_961.1 A9_6_962.1 A9_6_963.1 A9_6_964.1 A9_6_965.1 A9_6_966.1 A9_6_967.1 A9_6_968.1 A9_6_969.1) A9_6_97.1 (checkTree_W (by decide) A9_6_980.1 A9_6_981.1 A9_6_982.1 A9_6_983.1 A9_6_984.1 A9_6_985.1 A9_6_986.1 A9_6_987.1 A9_6_988.1 A9_6_989.1) (checkTree_W (by decide) A9_6_990.1 A9_6_991.1 A9_6_992.1 A9_6_993.1 A9_6_994.1 A9_6_995.1 A9_6_996.1 A9_6_997.1 A9_6_998.1 A9_6_999.1))⟩
def A9_7 : PLift (AT9 9 7 1 1 (p l0 l1 l1 l1 l1 l1 l2 l4 (p l0 l1 l1 l1 l1 l1 l2 l2 l2 l4) (w l0 l1 l1 l1 l1 l1 l2 l2 l2 l5)) = true) := ⟨by decide +kernel⟩
def A9_8_0 : PLift (AT9 9 8 1 2 (w l4 l2 l4 l2 l4 l2 l4 l2 l4 l2) = true) := ⟨by decide +kernel⟩
def A9_8_1 : PLift (AT9 9 18 1 2 (w l1 l2 l1 l2 l1 l2 l1 l2 l2 l2) = true) := ⟨by decide +kernel⟩
def A9_8_2 : PLift (AT9 9 28 1 2 (w l2 (w l3 l2 l3 l2 l3 l2 l3 l2 l4 l2) l2 (w l2 l3 l2 l4 l2 l4 l2 l4 l2 l5) l2 (w l3 l2 l3 l2 l3 l2 l4 l2 l4 l3) l2 (w l2 l3 l2 l4 l2 l4 l2 l4 l3 l5) l2 (w l4 l2 l4 l3 l4 l3 l4 l3 l4 l4)) = true) := ⟨by decide +kernel⟩
def A9_8_3 : PLift (AT9 9 38 1 2 (w l1 l2 l1 l2 l2 l3 l2 l3 l2 l4) = true) := ⟨by decide +kernel⟩
def A9_8_4 : PLift (AT9 9 48 1 2 (w l4 l2 l5 l3 (w l3 l2 l3 l2 l3 l2 l4 l2 l4 l3) (w l2 l2 l2 l2 l2 l2 l2 l2 l2 l3) (p l3 l3 l3 l4 l4 l4 l4 l5 l5 l5) (p l2 l2 l2 l2 l2 l3 l2 l3 l3 l4) (w l3 l2 l3 l2 l4 l2 l4 l3 l5 l3) (p l2 l2 l2 l2 l2 l3 l2 l4 l4 l5)) = true) := ⟨by decide +kernel⟩
def A9_8_5 : PLift (AT9 9 58 1 2 (p l1 l2 l2 l2 l2 (p l1 l2 l1 l2 l2 l2 l2 l2 l2 l3) l4 (w l1 l2 l2 l2 l2 l3 l2 l4 l2 l6) (w l1 l1 l1 l2 l2 l2 l2 l3 l2 l4) (p l1 l2 l2 l2 l2 l3 l2 l5 l4 (p l1 l2 l2 l2 l2 l3 l2 l4 l3 l5))) = true) := ⟨by decide +kernel⟩
def A9_8_60 : PLift (AT9 9 68 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_61 : PLift (AT9 9 168 1 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_62 : PLift (AT9 9 268 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_63 : PLift (AT9 9 368 1 3 (w l3 l2 l4 l2 l4 l2 l4 l2 l4 l3) = true) := ⟨by decide +kernel⟩
def A9_8_64 : PLift (AT9 9 468 1 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_65 : PLift (AT9 9 568 1 3 (w l2 l4 l2 l5 l2 l5 l3 (p l3 l3 l3 l4 l4 l4 l4 l4 l4 l5) l3 (p l3 l3 l3 l4 l4 l5 l4 l5 l5 l6)) = true) := ⟨by decide +kernel⟩
def A9_8_66 : PLift (AT9 9 668 1 3 (p l2 l2 l2 l2 l2 l3 l2 l3 l3 l3) = true) := ⟨by decide +kernel⟩
def A9_8_67 : PLift (AT9 9 768 1 3 (w l3 l2 l4 l3 l5 l3 l6 l4 (p l3 l3 l3 l4 l4 l4 l4 l5 l5 l6) l5) = true) := ⟨by decide +kernel⟩
def A9_8_68 : PLift (AT9 9 868 1 3 (p l2 l2 l2 l2 l3 l4 l3 l4 l5 l5) = true) := ⟨by decide +kernel⟩
def A9_8_690 : PLift (AT9 90 968 2 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_691 : PLift (AT9 91 968 2 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_692 : PLift (AT9 92 968 2 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_693 : PLift (AT9 93 968 2 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_694 : PLift (AT9 94 968 2 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_695 : PLift (AT9 95 968 2 3 (w l2 l3 l2 l4 l2 l4 l2 l5 l3 l6) = true) := ⟨by decide +kernel⟩
def A9_8_696 : PLift (AT9 96 968 2 3 (w l2 l3 l2 l4 l2 l4 l2 l5 l3 l5) = true) := ⟨by decide +kernel⟩
def A9_8_697 : PLift (AT9 97 968 2 3 (w l2 l3 l2 l4 l2 l5 l3 l6 l3 (p l3 l3 l3 l4 l4 l4 l4 l5 l5 l7)) = true) := ⟨by decide +kernel⟩
def A9_8_698 : PLift (AT9 98 968 2 3 (w l2 l3 l2 l4 l2 l5 l3 l6 l4 (p l3 l3 l3 l4 l4 l4 l5 l5 l5 l7)) = true) := ⟨by decide +kernel⟩
def A9_8_6990 : PLift (AT9 990 968 3 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_6991 : PLift (AT9 991 968 3 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_6992 : PLift (AT9 992 968 3 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_6993 : PLift (AT9 993 968 3 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_6994 : PLift (AT9 994 968 3 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_6995 : PLift (AT9 995 968 3 3 l6 = true) := ⟨by decide +kernel⟩
def A9_8_6996 : PLift (AT9 996 968 3 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_6997 : PLift (AT9 997 968 3 3 (w l2 l3 l2 l4 l2 l5 l3 l5 l3 l7) = true) := ⟨by decide +kernel⟩
def A9_8_6998 : PLift (AT9 998 968 3 3 (w l2 l3 l2 l4 l2 l4 l3 l5 l3 l7) = true) := ⟨by decide +kernel⟩
def A9_8_69990 : PLift (AT9 9990 968 4 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_69991 : PLift (AT9 9991 968 4 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_69992 : PLift (AT9 9992 968 4 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_69993 : PLift (AT9 9993 968 4 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_69994 : PLift (AT9 9994 968 4 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_69995 : PLift (AT9 9995 968 4 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_69996 : PLift (AT9 9996 968 4 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_69997 : PLift (AT9 9997 968 4 3 l6 = true) := ⟨by decide +kernel⟩
def A9_8_69998 : PLift (AT9 9998 968 4 3 l6 = true) := ⟨by decide +kernel⟩
def A9_8_699990 : PLift (AT9 99990 968 5 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_699991 : PLift (AT9 99991 968 5 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_699992 : PLift (AT9 99992 968 5 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_699993 : PLift (AT9 99993 968 5 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_699994 : PLift (AT9 99994 968 5 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_699995 : PLift (AT9 99995 968 5 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_699996 : PLift (AT9 99996 968 5 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_699997 : PLift (AT9 99997 968 5 3 l6 = true) := ⟨by decide +kernel⟩
def A9_8_699998 : PLift (AT9 99998 968 5 3 l6 = true) := ⟨by decide +kernel⟩
def A9_8_6999990 : PLift (AT9 999990 968 6 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_6999991 : PLift (AT9 999991 968 6 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_6999992 : PLift (AT9 999992 968 6 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_6999993 : PLift (AT9 999993 968 6 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_6999994 : PLift (AT9 999994 968 6 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_6999995 : PLift (AT9 999995 968 6 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_6999996 : PLift (AT9 999996 968 6 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_6999997 : PLift (AT9 999997 968 6 3 l6 = true) := ⟨by decide +kernel⟩
def A9_8_6999998 : PLift (AT9 999998 968 6 3 l6 = true) := ⟨by decide +kernel⟩
def A9_8_69999990 : PLift (AT9 999999 968 6 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_69999991 : PLift (AT9 999999 1968 6 4 l3 = true) := ⟨by decide +kernel⟩
def A9_8_69999992 : PLift (AT9 999999 2968 6 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_69999993 : PLift (AT9 999999 3968 6 4 l4 = true) := ⟨by decide +kernel⟩
def A9_8_69999994 : PLift (AT9 999999 4968 6 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_69999995 : PLift (AT9 999999 5968 6 4 l5 = true) := ⟨by decide +kernel⟩
def A9_8_69999996 : PLift (AT9 999999 6968 6 4 l3 = true) := ⟨by decide +kernel⟩
def A9_8_69999997 : PLift (AT9 999999 7968 6 4 l6 = true) := ⟨by decide +kernel⟩
def A9_8_69999998 : PLift (AT9 999999 8968 6 4 l4 = true) := ⟨by decide +kernel⟩
def A9_8_69999999 : PLift (AT9 999999 9968 6 4 b = true) := ⟨by decide +kernel⟩
def A9_8_70 : PLift (AT9 90 78 2 2 l1 = true) := ⟨by decide +kernel⟩
def A9_8_71 : PLift (AT9 91 78 2 2 l2 = true) := ⟨by decide +kernel⟩
def A9_8_72 : PLift (AT9 92 78 2 2 l2 = true) := ⟨by decide +kernel⟩
def A9_8_73 : PLift (AT9 93 78 2 2 l3 = true) := ⟨by decide +kernel⟩
def A9_8_74 : PLift (AT9 94 78 2 2 l3 = true) := ⟨by decide +kernel⟩
def A9_8_75 : PLift (AT9 95 78 2 2 (p l1 l2 l2 l2 l2 l2 l2 l3 l2 l4) = true) := ⟨by decide +kernel⟩
def A9_8_76 : PLift (AT9 96 78 2 2 (p l1 l1 l1 l2 l2 l2 l2 l3 l2 l3) = true) := ⟨by decide +kernel⟩
def A9_8_77 : PLift (AT9 97 78 2 2 (p l1 l2 l2 l2 l2 l4 l3 l6 l5 (w l1 l2 l2 l2 l2 l3 l2 l4 l3 l6)) = true) := ⟨by decide +kernel⟩
def A9_8_78 : PLift (AT9 98 78 2 2 (p l1 l1 l1 l2 l2 l2 l3 l4 l4 (w l1 l1 l1 l2 l2 l3 l2 l4 l4 l6)) = true) := ⟨by decide +kernel⟩
def A9_8_790 : PLift (AT9 99 78 2 3 l1 = true) := ⟨by decide +kernel⟩
def A9_8_791 : PLift (AT9 99 178 2 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_792 : PLift (AT9 99 278 2 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_793 : PLift (AT9 99 378 2 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_794 : PLift (AT9 99 478 2 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_795 : PLift (AT9 99 578 2 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_796 : PLift (AT9 99 678 2 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_797 : PLift (AT9 99 778 2 3 (p l1 l2 l2 l2 l2 l3 l2 l4 l3 l6) = true) := ⟨by decide +kernel⟩
def A9_8_798 : PLift (AT9 99 878 2 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_7990 : PLift (AT9 990 978 3 3 l1 = true) := ⟨by decide +kernel⟩
def A9_8_7991 : PLift (AT9 991 978 3 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_7992 : PLift (AT9 992 978 3 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_7993 : PLift (AT9 993 978 3 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_7994 : PLift (AT9 994 978 3 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_7995 : PLift (AT9 995 978 3 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_7996 : PLift (AT9 996 978 3 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_7997 : PLift (AT9 997 978 3 3 l6 = true) := ⟨by decide +kernel⟩
def A9_8_7998 : PLift (AT9 998 978 3 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_79990 : PLift (AT9 9990 978 4 3 l1 = true) := ⟨by decide +kernel⟩
def A9_8_79991 : PLift (AT9 9991 978 4 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_79992 : PLift (AT9 9992 978 4 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_79993 : PLift (AT9 9993 978 4 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_79994 : PLift (AT9 9994 978 4 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_79995 : PLift (AT9 9995 978 4 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_79996 : PLift (AT9 9996 978 4 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_79997 : PLift (AT9 9997 978 4 3 l6 = true) := ⟨by decide +kernel⟩
def A9_8_79998 : PLift (AT9 9998 978 4 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_799990 : PLift (AT9 99990 978 5 3 l1 = true) := ⟨by decide +kernel⟩
def A9_8_799991 : PLift (AT9 99991 978 5 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_799992 : PLift (AT9 99992 978 5 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_799993 : PLift (AT9 99993 978 5 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_799994 : PLift (AT9 99994 978 5 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_799995 : PLift (AT9 99995 978 5 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_799996 : PLift (AT9 99996 978 5 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_799997 : PLift (AT9 99997 978 5 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_799998 : PLift (AT9 99998 978 5 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_7999990 : PLift (AT9 999990 978 6 3 l1 = true) := ⟨by decide +kernel⟩
def A9_8_7999991 : PLift (AT9 999991 978 6 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_7999992 : PLift (AT9 999992 978 6 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_7999993 : PLift (AT9 999993 978 6 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_7999994 : PLift (AT9 999994 978 6 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_7999995 : PLift (AT9 999995 978 6 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_7999996 : PLift (AT9 999996 978 6 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_7999997 : PLift (AT9 999997 978 6 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_7999998 : PLift (AT9 999998 978 6 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_79999990 : PLift (AT9 999999 978 6 4 l1 = true) := ⟨by decide +kernel⟩
def A9_8_79999991 : PLift (AT9 999999 1978 6 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_79999992 : PLift (AT9 999999 2978 6 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_79999993 : PLift (AT9 999999 3978 6 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_79999994 : PLift (AT9 999999 4978 6 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_79999995 : PLift (AT9 999999 5978 6 4 l3 = true) := ⟨by decide +kernel⟩
def A9_8_79999996 : PLift (AT9 999999 6978 6 4 l3 = true) := ⟨by decide +kernel⟩
def A9_8_79999997 : PLift (AT9 999999 7978 6 4 l5 = true) := ⟨by decide +kernel⟩
def A9_8_79999998 : PLift (AT9 999999 8978 6 4 l4 = true) := ⟨by decide +kernel⟩
def A9_8_79999999 : PLift (AT9 999999 9978 6 4 c = true) := ⟨by decide +kernel⟩
def A9_8_80 : PLift (AT9 9 88 1 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_81 : PLift (AT9 9 188 1 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_82 : PLift (AT9 9 288 1 3 (w l3 l2 l3 l2 l3 l2 l3 l2 l4 l2) = true) := ⟨by decide +kernel⟩
def A9_8_83 : PLift (AT9 9 388 1 3 (p l2 l2 l2 l2 l2 l3 l2 l3 l3 l4) = true) := ⟨by decide +kernel⟩
def A9_8_84 : PLift (AT9 9 488 1 3 (w l2 l3 l2 l4 l2 l5 l3 l5 l4 (w l3 l3 l3 l4 l4 l4 l4 l4 l4 l5)) = true) := ⟨by decide +kernel⟩
def A9_8_85 : PLift (AT9 9 588 1 3 (p l2 l2 l2 l2 l2 l3 l2 l3 l4 l5) = true) := ⟨by decide +kernel⟩
def A9_8_86 : PLift (AT9 9 688 1 3 (w l3 l2 l4 l3 l5 l3 (p l3 l3 l3 l3 l4 l4 l4 l4 l5 l5) l5 (w l3 l3 l3 l3 l4 l4 l4 l5 l5 l6) (p l2 l2 l2 l2 l3 l3 l3 l4 l4 l5)) = true) := ⟨by decide +kernel⟩
def A9_8_87 : PLift (AT9 9 788 1 3 (p l2 l2 l2 l3 l3 l4 l3 l5 l6 (w l2 l2 l2 l2 l2 l3 l3 l4 l5 l6)) = true) := ⟨by decide +kernel⟩
def A9_8_880 : PLift (AT9 9 888 1 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_881 : PLift (AT9 9 1888 1 4 l4 = true) := ⟨by decide +kernel⟩
def A9_8_882 : PLift (AT9 9 2888 1 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_883 : PLift (AT9 9 3888 1 4 l5 = true) := ⟨by decide +kernel⟩
def A9_8_884 : PLift (AT9 9 4888 1 4 l3 = true) := ⟨by decide +kernel⟩
def A9_8_885 : PLift (AT9 9 5888 1 4 (w l3 l3 l3 l4 l4 l4 l4 l5 l5 l5) = true) := ⟨by decide +kernel⟩
def A9_8_886 : PLift (AT9 9 6888 1 4 l4 = true) := ⟨by decide +kernel⟩
def A9_8_887 : PLift (AT9 9 7888 1 4 (p l3 l3 l3 l4 l4 l5 l5 l6 l6 (p l3 l3 l3 l4 l4 l4 l4 l5 l5 l7)) = true) := ⟨by decide +kernel⟩
def A9_8_888 : PLift (AT9 9 8888 1 4 l6 = true) := ⟨by decide +kernel⟩
def A9_8_8890 : PLift (AT9 90 9888 2 4 l3 = true) := ⟨by decide +kernel⟩
def A9_8_8891 : PLift (AT9 91 9888 2 4 l3 = true) := ⟨by decide +kernel⟩
def A9_8_8892 : PLift (AT9 92 9888 2 4 l4 = true) := ⟨by decide +kernel⟩
def A9_8_8893 : PLift (AT9 93 9888 2 4 l4 = true) := ⟨by decide +kernel⟩
def A9_8_8894 : PLift (AT9 94 9888 2 4 l5 = true) := ⟨by decide +kernel⟩
def A9_8_8895 : PLift (AT9 95 9888 2 4 l6 = true) := ⟨by decide +kernel⟩
def A9_8_8896 : PLift (AT9 96 9888 2 4 l6 = true) := ⟨by decide +kernel⟩
def A9_8_8897 : PLift (AT9 97 9888 2 4 (w l3 l3 l3 l4 l4 l5 l5 l5 l5 (w l3 l3 l3 l4 l4 l4 l4 l5 l5 l7)) = true) := ⟨by decide +kernel⟩
def A9_8_8898 : PLift (AT9 98 9888 2 4 (w l3 l3 l3 l4 l4 l5 l5 l6 l6 (p l2 l3 l3 l4 l4 l4 l5 l5 l6 l7)) = true) := ⟨by decide +kernel⟩
def A9_8_88990 : PLift (AT9 99 9888 2 5 l3 = true) := ⟨by decide +kernel⟩
def A9_8_88991 : PLift (AT9 99 19888 2 5 l3 = true) := ⟨by decide +kernel⟩
def A9_8_88992 : PLift (AT9 99 29888 2 5 l3 = true) := ⟨by decide +kernel⟩
def A9_8_88993 : PLift (AT9 99 39888 2 5 l4 = true) := ⟨by decide +kernel⟩
def A9_8_88994 : PLift (AT9 99 49888 2 5 l4 = true) := ⟨by decide +kernel⟩
def A9_8_88995 : PLift (AT9 99 59888 2 5 l5 = true) := ⟨by decide +kernel⟩
def A9_8_88996 : PLift (AT9 99 69888 2 5 l5 = true) := ⟨by decide +kernel⟩
def A9_8_88997 : PLift (AT9 99 79888 2 5 l7 = true) := ⟨by decide +kernel⟩
def A9_8_88998 : PLift (AT9 99 89888 2 5 l7 = true) := ⟨by decide +kernel⟩
def A9_8_889990 : PLift (AT9 990 99888 3 5 l3 = true) := ⟨by decide +kernel⟩
def A9_8_889991 : PLift (AT9 991 99888 3 5 l3 = true) := ⟨by decide +kernel⟩
def A9_8_889992 : PLift (AT9 992 99888 3 5 l3 = true) := ⟨by decide +kernel⟩
def A9_8_889993 : PLift (AT9 993 99888 3 5 l4 = true) := ⟨by decide +kernel⟩
def A9_8_889994 : PLift (AT9 994 99888 3 5 l4 = true) := ⟨by decide +kernel⟩
def A9_8_889995 : PLift (AT9 995 99888 3 5 l5 = true) := ⟨by decide +kernel⟩
def A9_8_889996 : PLift (AT9 996 99888 3 5 l5 = true) := ⟨by decide +kernel⟩
def A9_8_889997 : PLift (AT9 997 99888 3 5 l6 = true) := ⟨by decide +kernel⟩
def A9_8_889998 : PLift (AT9 998 99888 3 5 l7 = true) := ⟨by decide +kernel⟩
def A9_8_8899990 : PLift (AT9 9990 99888 4 5 l3 = true) := ⟨by decide +kernel⟩
def A9_8_8899991 : PLift (AT9 9991 99888 4 5 l3 = true) := ⟨by decide +kernel⟩
def A9_8_8899992 : PLift (AT9 9992 99888 4 5 l3 = true) := ⟨by decide +kernel⟩
def A9_8_8899993 : PLift (AT9 9993 99888 4 5 l4 = true) := ⟨by decide +kernel⟩
def A9_8_8899994 : PLift (AT9 9994 99888 4 5 l4 = true) := ⟨by decide +kernel⟩
def A9_8_8899995 : PLift (AT9 9995 99888 4 5 l5 = true) := ⟨by decide +kernel⟩
def A9_8_8899996 : PLift (AT9 9996 99888 4 5 l5 = true) := ⟨by decide +kernel⟩
def A9_8_8899997 : PLift (AT9 9997 99888 4 5 l6 = true) := ⟨by decide +kernel⟩
def A9_8_8899998 : PLift (AT9 9998 99888 4 5 l7 = true) := ⟨by decide +kernel⟩
def A9_8_88999990 : PLift (AT9 9999 99888 4 6 l3 = true) := ⟨by decide +kernel⟩
def A9_8_88999991 : PLift (AT9 9999 199888 4 6 l3 = true) := ⟨by decide +kernel⟩
def A9_8_88999992 : PLift (AT9 9999 299888 4 6 l3 = true) := ⟨by decide +kernel⟩
def A9_8_88999993 : PLift (AT9 9999 399888 4 6 l4 = true) := ⟨by decide +kernel⟩
def A9_8_88999994 : PLift (AT9 9999 499888 4 6 l4 = true) := ⟨by decide +kernel⟩
def A9_8_88999995 : PLift (AT9 9999 599888 4 6 l5 = true) := ⟨by decide +kernel⟩
def A9_8_88999996 : PLift (AT9 9999 699888 4 6 l5 = true) := ⟨by decide +kernel⟩
def A9_8_88999997 : PLift (AT9 9999 799888 4 6 l6 = true) := ⟨by decide +kernel⟩
def A9_8_88999998 : PLift (AT9 9999 899888 4 6 l6 = true) := ⟨by decide +kernel⟩
def A9_8_88999999 : PLift (AT9 9999 999888 4 6 c = true) := ⟨by decide +kernel⟩
def A9_8_890 : PLift (AT9 90 988 2 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_891 : PLift (AT9 91 988 2 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_892 : PLift (AT9 92 988 2 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_893 : PLift (AT9 93 988 2 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_894 : PLift (AT9 94 988 2 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_895 : PLift (AT9 95 988 2 3 (w l2 l2 l2 l2 l2 l3 l3 l4 l3 l5) = true) := ⟨by decide +kernel⟩
def A9_8_896 : PLift (AT9 96 988 2 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_897 : PLift (AT9 97 988 2 3 (p l2 l2 l2 l2 l2 l3 l3 l4 l4 l7) = true) := ⟨by decide +kernel⟩
def A9_8_898 : PLift (AT9 98 988 2 3 (p l2 l2 l2 l2 l2 l3 l4 l4 l5 (w l2 l2 l2 l2 l2 l3 l3 l4 l4 l6)) = true) := ⟨by decide +kernel⟩
def A9_8_8990 : PLift (AT9 990 988 3 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_8991 : PLift (AT9 991 988 3 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_8992 : PLift (AT9 992 988 3 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_8993 : PLift (AT9 993 988 3 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_8994 : PLift (AT9 994 988 3 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_8995 : PLift (AT9 995 988 3 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_8996 : PLift (AT9 996 988 3 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_8997 : PLift (AT9 997 988 3 3 l6 = true) := ⟨by decide +kernel⟩
def A9_8_8998 : PLift (AT9 998 988 3 3 (p l2 l2 l2 l2 l2 l3 l3 l4 l4 l6) = true) := ⟨by decide +kernel⟩
def A9_8_89990 : PLift (AT9 9990 988 4 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_89991 : PLift (AT9 9991 988 4 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_89992 : PLift (AT9 9992 988 4 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_89993 : PLift (AT9 9993 988 4 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_89994 : PLift (AT9 9994 988 4 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_89995 : PLift (AT9 9995 988 4 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_89996 : PLift (AT9 9996 988 4 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_89997 : PLift (AT9 9997 988 4 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_89998 : PLift (AT9 9998 988 4 3 l6 = true) := ⟨by decide +kernel⟩
def A9_8_899990 : PLift (AT9 99990 988 5 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_899991 : PLift (AT9 99991 988 5 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_899992 : PLift (AT9 99992 988 5 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_899993 : PLift (AT9 99993 988 5 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_899994 : PLift (AT9 99994 988 5 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_899995 : PLift (AT9 99995 988 5 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_899996 : PLift (AT9 99996 988 5 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_899997 : PLift (AT9 99997 988 5 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_899998 : PLift (AT9 99998 988 5 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_8999990 : PLift (AT9 999990 988 6 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_8999991 : PLift (AT9 999991 988 6 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_8999992 : PLift (AT9 999992 988 6 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_8999993 : PLift (AT9 999993 988 6 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_8999994 : PLift (AT9 999994 988 6 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_8999995 : PLift (AT9 999995 988 6 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_8999996 : PLift (AT9 999996 988 6 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_8999997 : PLift (AT9 999997 988 6 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_8999998 : PLift (AT9 999998 988 6 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_89999990 : PLift (AT9 999999 988 6 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_89999991 : PLift (AT9 999999 1988 6 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_89999992 : PLift (AT9 999999 2988 6 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_89999993 : PLift (AT9 999999 3988 6 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_89999994 : PLift (AT9 999999 4988 6 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_89999995 : PLift (AT9 999999 5988 6 4 l4 = true) := ⟨by decide +kernel⟩
def A9_8_89999996 : PLift (AT9 999999 6988 6 4 l4 = true) := ⟨by decide +kernel⟩
def A9_8_89999997 : PLift (AT9 999999 7988 6 4 l5 = true) := ⟨by decide +kernel⟩
def A9_8_89999998 : PLift (AT9 999999 8988 6 4 l5 = true) := ⟨by decide +kernel⟩
def A9_8_89999999 : PLift (AT9 999999 9988 6 4 c = true) := ⟨by decide +kernel⟩
def A9_8_90 : PLift (AT9 9 98 1 3 l1 = true) := ⟨by decide +kernel⟩
def A9_8_91 : PLift (AT9 9 198 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_92 : PLift (AT9 9 298 1 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_93 : PLift (AT9 9 398 1 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_94 : PLift (AT9 9 498 1 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_95 : PLift (AT9 9 598 1 3 (w l1 l2 l1 l2 l2 l3 l2 l4 l3 (w l1 l2 l2 l2 l2 l2 l2 l4 l3 l6)) = true) := ⟨by decide +kernel⟩
def A9_8_96 : PLift (AT9 9 698 1 3 (p l1 l1 l1 l2 l2 l2 l2 l4 l4 l6) = true) := ⟨by decide +kernel⟩
def A9_8_970 : PLift (AT9 90 798 2 3 l1 = true) := ⟨by decide +kernel⟩
def A9_8_971 : PLift (AT9 91 798 2 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_972 : PLift (AT9 92 798 2 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_973 : PLift (AT9 93 798 2 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_974 : PLift (AT9 94 798 2 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_975 : PLift (AT9 95 798 2 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_976 : PLift (AT9 96 798 2 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_977 : PLift (AT9 97 798 2 3 (w l1 l2 l2 l2 l2 l3 l2 l4 l3 l6) = true) := ⟨by decide +kernel⟩
def A9_8_978 : PLift (AT9 98 798 2 3 l6 = true) := ⟨by decide +kernel⟩
def A9_8_9790 : PLift (AT9 990 798 3 3 l1 = true) := ⟨by decide +kernel⟩
def A9_8_9791 : PLift (AT9 991 798 3 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9792 : PLift (AT9 992 798 3 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9793 : PLift (AT9 993 798 3 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9794 : PLift (AT9 994 798 3 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9795 : PLift (AT9 995 798 3 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_9796 : PLift (AT9 996 798 3 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_9797 : PLift (AT9 997 798 3 3 l6 = true) := ⟨by decide +kernel⟩
def A9_8_9798 : PLift (AT9 998 798 3 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_97990 : PLift (AT9 9990 798 4 3 l1 = true) := ⟨by decide +kernel⟩
def A9_8_97991 : PLift (AT9 9991 798 4 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_97992 : PLift (AT9 9992 798 4 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_97993 : PLift (AT9 9993 798 4 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_97994 : PLift (AT9 9994 798 4 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_97995 : PLift (AT9 9995 798 4 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_97996 : PLift (AT9 9996 798 4 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_97997 : PLift (AT9 9997 798 4 3 l6 = true) := ⟨by decide +kernel⟩
def A9_8_97998 : PLift (AT9 9998 798 4 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_979990 : PLift (AT9 99990 798 5 3 l1 = true) := ⟨by decide +kernel⟩
def A9_8_979991 : PLift (AT9 99991 798 5 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_979992 : PLift (AT9 99992 798 5 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_979993 : PLift (AT9 99993 798 5 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_979994 : PLift (AT9 99994 798 5 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_979995 : PLift (AT9 99995 798 5 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_979996 : PLift (AT9 99996 798 5 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_979997 : PLift (AT9 99997 798 5 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_979998 : PLift (AT9 99998 798 5 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_9799990 : PLift (AT9 999990 798 6 3 l1 = true) := ⟨by decide +kernel⟩
def A9_8_9799991 : PLift (AT9 999991 798 6 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9799992 : PLift (AT9 999992 798 6 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9799993 : PLift (AT9 999993 798 6 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9799994 : PLift (AT9 999994 798 6 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9799995 : PLift (AT9 999995 798 6 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_9799996 : PLift (AT9 999996 798 6 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_9799997 : PLift (AT9 999997 798 6 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_9799998 : PLift (AT9 999998 798 6 3 l4 = true) := ⟨by decide +kernel⟩
def A9_8_9799999 : PLift (AT9 999999 798 6 3 c = true) := ⟨by decide +kernel⟩
def A9_8_98 : PLift (AT9 9 898 1 3 (p l1 l1 l2 l2 l2 l4 l4 (w l1 l1 l1 l2 l2 l2 l2 l3 l3 l5) (p l1 l1 l1 l2 l2 l2 l2 l3 l4 l5) (p l1 l1 l2 l2 l2 l3 l3 l5 l5 (w l1 l1 l2 l2 l2 l3 l3 l5 l5 (p l1 l1 l2 l2 l2 l3 l3 l4 l4 l7)))) = true) := ⟨by decide +kernel⟩
def A9_8_990 : PLift (AT9 90 998 2 3 l1 = true) := ⟨by decide +kernel⟩
def A9_8_991 : PLift (AT9 91 998 2 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_992 : PLift (AT9 92 998 2 3 l2 = true) := ⟨by decide +kernel⟩
def A9_8_993 : PLift (AT9 93 998 2 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_994 : PLift (AT9 94 998 2 3 l3 = true) := ⟨by decide +kernel⟩
def A9_8_995 : PLift (AT9 95 998 2 3 (w l1 l2 l2 l2 l2 l3 l2 l4 l3 l5) = true) := ⟨by decide +kernel⟩
def A9_8_996 : PLift (AT9 96 998 2 3 l5 = true) := ⟨by decide +kernel⟩
def A9_8_9970 : PLift (AT9 97 998 2 4 l1 = true) := ⟨by decide +kernel⟩
def A9_8_9971 : PLift (AT9 97 1998 2 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9972 : PLift (AT9 97 2998 2 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9973 : PLift (AT9 97 3998 2 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9974 : PLift (AT9 97 4998 2 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9975 : PLift (AT9 97 5998 2 4 l4 = true) := ⟨by decide +kernel⟩
def A9_8_9976 : PLift (AT9 97 6998 2 4 l3 = true) := ⟨by decide +kernel⟩
def A9_8_9977 : PLift (AT9 97 7998 2 4 (p l1 l2 l2 l2 l2 l3 l2 l4 l3 l6) = true) := ⟨by decide +kernel⟩
def A9_8_9978 : PLift (AT9 97 8998 2 4 l5 = true) := ⟨by decide +kernel⟩
def A9_8_99790 : PLift (AT9 97 9998 2 5 l1 = true) := ⟨by decide +kernel⟩
def A9_8_99791 : PLift (AT9 97 19998 2 5 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99792 : PLift (AT9 97 29998 2 5 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99793 : PLift (AT9 97 39998 2 5 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99794 : PLift (AT9 97 49998 2 5 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99795 : PLift (AT9 97 59998 2 5 l4 = true) := ⟨by decide +kernel⟩
def A9_8_99796 : PLift (AT9 97 69998 2 5 l3 = true) := ⟨by decide +kernel⟩
def A9_8_99797 : PLift (AT9 97 79998 2 5 l6 = true) := ⟨by decide +kernel⟩
def A9_8_99798 : PLift (AT9 97 89998 2 5 l5 = true) := ⟨by decide +kernel⟩
def A9_8_997990 : PLift (AT9 97 99998 2 6 l1 = true) := ⟨by decide +kernel⟩
def A9_8_997991 : PLift (AT9 97 199998 2 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_997992 : PLift (AT9 97 299998 2 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_997993 : PLift (AT9 97 399998 2 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_997994 : PLift (AT9 97 499998 2 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_997995 : PLift (AT9 97 599998 2 6 l4 = true) := ⟨by decide +kernel⟩
def A9_8_997996 : PLift (AT9 97 699998 2 6 l3 = true) := ⟨by decide +kernel⟩
def A9_8_997997 : PLift (AT9 97 799998 2 6 l5 = true) := ⟨by decide +kernel⟩
def A9_8_997998 : PLift (AT9 97 899998 2 6 l4 = true) := ⟨by decide +kernel⟩
def A9_8_9979990 : PLift (AT9 970 999998 3 6 l1 = true) := ⟨by decide +kernel⟩
def A9_8_9979991 : PLift (AT9 971 999998 3 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9979992 : PLift (AT9 972 999998 3 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9979993 : PLift (AT9 973 999998 3 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9979994 : PLift (AT9 974 999998 3 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9979995 : PLift (AT9 975 999998 3 6 l3 = true) := ⟨by decide +kernel⟩
def A9_8_9979996 : PLift (AT9 976 999998 3 6 l3 = true) := ⟨by decide +kernel⟩
def A9_8_9979997 : PLift (AT9 977 999998 3 6 l5 = true) := ⟨by decide +kernel⟩
def A9_8_9979998 : PLift (AT9 978 999998 3 6 l4 = true) := ⟨by decide +kernel⟩
def A9_8_99799990 : PLift (AT9 9790 999998 4 6 l1 = true) := ⟨by decide +kernel⟩
def A9_8_99799991 : PLift (AT9 9791 999998 4 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99799992 : PLift (AT9 9792 999998 4 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99799993 : PLift (AT9 9793 999998 4 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99799994 : PLift (AT9 9794 999998 4 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99799995 : PLift (AT9 9795 999998 4 6 l3 = true) := ⟨by decide +kernel⟩
def A9_8_99799996 : PLift (AT9 9796 999998 4 6 l3 = true) := ⟨by decide +kernel⟩
def A9_8_99799997 : PLift (AT9 9797 999998 4 6 l5 = true) := ⟨by decide +kernel⟩
def A9_8_99799998 : PLift (AT9 9798 999998 4 6 l4 = true) := ⟨by decide +kernel⟩
def A9_8_99799999 : PLift (AT9 9799 999998 4 6 c = true) := ⟨by decide +kernel⟩
def A9_8_998 : PLift (AT9 98 998 2 3 (w l1 l1 l2 l2 l2 l3 l3 l5 l5 (w l1 l1 l2 l2 l2 l3 l3 l4 l5 (p l1 l1 l1 l2 l2 l2 l3 l4 l4 l7))) = true) := ⟨by decide +kernel⟩
def A9_8_9990 : PLift (AT9 99 998 2 4 l1 = true) := ⟨by decide +kernel⟩
def A9_8_9991 : PLift (AT9 99 1998 2 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9992 : PLift (AT9 99 2998 2 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9993 : PLift (AT9 99 3998 2 4 l3 = true) := ⟨by decide +kernel⟩
def A9_8_9994 : PLift (AT9 99 4998 2 4 l3 = true) := ⟨by decide +kernel⟩
def A9_8_9995 : PLift (AT9 99 5998 2 4 l5 = true) := ⟨by decide +kernel⟩
def A9_8_9996 : PLift (AT9 99 6998 2 4 l4 = true) := ⟨by decide +kernel⟩
def A9_8_99970 : PLift (AT9 990 7998 3 4 l1 = true) := ⟨by decide +kernel⟩
def A9_8_99971 : PLift (AT9 991 7998 3 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99972 : PLift (AT9 992 7998 3 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99973 : PLift (AT9 993 7998 3 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99974 : PLift (AT9 994 7998 3 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99975 : PLift (AT9 995 7998 3 4 l4 = true) := ⟨by decide +kernel⟩
def A9_8_99976 : PLift (AT9 996 7998 3 4 l3 = true) := ⟨by decide +kernel⟩
def A9_8_99977 : PLift (AT9 997 7998 3 4 l6 = true) := ⟨by decide +kernel⟩
def A9_8_99978 : PLift (AT9 998 7998 3 4 l5 = true) := ⟨by decide +kernel⟩
def A9_8_999790 : PLift (AT9 9990 7998 4 4 l1 = true) := ⟨by decide +kernel⟩
def A9_8_999791 : PLift (AT9 9991 7998 4 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_999792 : PLift (AT9 9992 7998 4 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_999793 : PLift (AT9 9993 7998 4 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_999794 : PLift (AT9 9994 7998 4 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_999795 : PLift (AT9 9995 7998 4 4 l4 = true) := ⟨by decide +kernel⟩
def A9_8_999796 : PLift (AT9 9996 7998 4 4 l3 = true) := ⟨by decide +kernel⟩
def A9_8_999797 : PLift (AT9 9997 7998 4 4 l5 = true) := ⟨by decide +kernel⟩
def A9_8_999798 : PLift (AT9 9998 7998 4 4 l4 = true) := ⟨by decide +kernel⟩
def A9_8_9997990 : PLift (AT9 99990 7998 5 4 l1 = true) := ⟨by decide +kernel⟩
def A9_8_9997991 : PLift (AT9 99991 7998 5 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9997992 : PLift (AT9 99992 7998 5 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9997993 : PLift (AT9 99993 7998 5 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9997994 : PLift (AT9 99994 7998 5 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9997995 : PLift (AT9 99995 7998 5 4 l3 = true) := ⟨by decide +kernel⟩
def A9_8_9997996 : PLift (AT9 99996 7998 5 4 l3 = true) := ⟨by decide +kernel⟩
def A9_8_9997997 : PLift (AT9 99997 7998 5 4 l5 = true) := ⟨by decide +kernel⟩
def A9_8_9997998 : PLift (AT9 99998 7998 5 4 l4 = true) := ⟨by decide +kernel⟩
def A9_8_99979990 : PLift (AT9 999990 7998 6 4 l1 = true) := ⟨by decide +kernel⟩
def A9_8_99979991 : PLift (AT9 999991 7998 6 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99979992 : PLift (AT9 999992 7998 6 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99979993 : PLift (AT9 999993 7998 6 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99979994 : PLift (AT9 999994 7998 6 4 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99979995 : PLift (AT9 999995 7998 6 4 l3 = true) := ⟨by decide +kernel⟩
def A9_8_99979996 : PLift (AT9 999996 7998 6 4 l3 = true) := ⟨by decide +kernel⟩
def A9_8_99979997 : PLift (AT9 999997 7998 6 4 l5 = true) := ⟨by decide +kernel⟩
def A9_8_99979998 : PLift (AT9 999998 7998 6 4 l4 = true) := ⟨by decide +kernel⟩
def A9_8_99979999 : PLift (AT9 999999 7998 6 4 c = true) := ⟨by decide +kernel⟩
def A9_8_9998 : PLift (AT9 99 8998 2 4 (w l1 l1 l2 l2 l2 l3 l3 l4 l4 (p l1 l1 l2 l2 l2 l3 l3 l4 l4 l7)) = true) := ⟨by decide +kernel⟩
def A9_8_99990 : PLift (AT9 99 9998 2 5 l1 = true) := ⟨by decide +kernel⟩
def A9_8_99991 : PLift (AT9 99 19998 2 5 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99992 : PLift (AT9 99 29998 2 5 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99993 : PLift (AT9 99 39998 2 5 l3 = true) := ⟨by decide +kernel⟩
def A9_8_99994 : PLift (AT9 99 49998 2 5 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99995 : PLift (AT9 99 59998 2 5 l5 = true) := ⟨by decide +kernel⟩
def A9_8_99996 : PLift (AT9 99 69998 2 5 l4 = true) := ⟨by decide +kernel⟩
def A9_8_999970 : PLift (AT9 990 79998 3 5 l1 = true) := ⟨by decide +kernel⟩
def A9_8_999971 : PLift (AT9 991 79998 3 5 l2 = true) := ⟨by decide +kernel⟩
def A9_8_999972 : PLift (AT9 992 79998 3 5 l2 = true) := ⟨by decide +kernel⟩
def A9_8_999973 : PLift (AT9 993 79998 3 5 l2 = true) := ⟨by decide +kernel⟩
def A9_8_999974 : PLift (AT9 994 79998 3 5 l2 = true) := ⟨by decide +kernel⟩
def A9_8_999975 : PLift (AT9 995 79998 3 5 l4 = true) := ⟨by decide +kernel⟩
def A9_8_999976 : PLift (AT9 996 79998 3 5 l3 = true) := ⟨by decide +kernel⟩
def A9_8_999977 : PLift (AT9 997 79998 3 5 l5 = true) := ⟨by decide +kernel⟩
def A9_8_999978 : PLift (AT9 998 79998 3 5 l4 = true) := ⟨by decide +kernel⟩
def A9_8_9999790 : PLift (AT9 999 79998 3 6 l1 = true) := ⟨by decide +kernel⟩
def A9_8_9999791 : PLift (AT9 999 179998 3 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9999792 : PLift (AT9 999 279998 3 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9999793 : PLift (AT9 999 379998 3 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9999794 : PLift (AT9 999 479998 3 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9999795 : PLift (AT9 999 579998 3 6 l3 = true) := ⟨by decide +kernel⟩
def A9_8_9999796 : PLift (AT9 999 679998 3 6 l3 = true) := ⟨by decide +kernel⟩
def A9_8_9999797 : PLift (AT9 999 779998 3 6 l5 = true) := ⟨by decide +kernel⟩
def A9_8_9999798 : PLift (AT9 999 879998 3 6 l4 = true) := ⟨by decide +kernel⟩
def A9_8_99997990 : PLift (AT9 9990 979998 4 6 l1 = true) := ⟨by decide +kernel⟩
def A9_8_99997991 : PLift (AT9 9991 979998 4 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99997992 : PLift (AT9 9992 979998 4 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99997993 : PLift (AT9 9993 979998 4 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99997994 : PLift (AT9 9994 979998 4 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99997995 : PLift (AT9 9995 979998 4 6 l3 = true) := ⟨by decide +kernel⟩
def A9_8_99997996 : PLift (AT9 9996 979998 4 6 l3 = true) := ⟨by decide +kernel⟩
def A9_8_99997997 : PLift (AT9 9997 979998 4 6 l5 = true) := ⟨by decide +kernel⟩
def A9_8_99997998 : PLift (AT9 9998 979998 4 6 l4 = true) := ⟨by decide +kernel⟩
def A9_8_99997999 : PLift (AT9 9999 979998 4 6 c = true) := ⟨by decide +kernel⟩
def A9_8_99998 : PLift (AT9 99 89998 2 5 (p l1 l1 l2 l2 l2 l3 l3 l4 l4 l7) = true) := ⟨by decide +kernel⟩
def A9_8_999990 : PLift (AT9 990 99998 3 5 l1 = true) := ⟨by decide +kernel⟩
def A9_8_999991 : PLift (AT9 991 99998 3 5 l2 = true) := ⟨by decide +kernel⟩
def A9_8_999992 : PLift (AT9 992 99998 3 5 l2 = true) := ⟨by decide +kernel⟩
def A9_8_999993 : PLift (AT9 993 99998 3 5 l3 = true) := ⟨by decide +kernel⟩
def A9_8_999994 : PLift (AT9 994 99998 3 5 l2 = true) := ⟨by decide +kernel⟩
def A9_8_999995 : PLift (AT9 995 99998 3 5 l5 = true) := ⟨by decide +kernel⟩
def A9_8_999996 : PLift (AT9 996 99998 3 5 l4 = true) := ⟨by decide +kernel⟩
def A9_8_9999970 : PLift (AT9 997 99998 3 6 l1 = true) := ⟨by decide +kernel⟩
def A9_8_9999971 : PLift (AT9 997 199998 3 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9999972 : PLift (AT9 997 299998 3 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9999973 : PLift (AT9 997 399998 3 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9999974 : PLift (AT9 997 499998 3 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9999975 : PLift (AT9 997 599998 3 6 l3 = true) := ⟨by decide +kernel⟩
def A9_8_9999976 : PLift (AT9 997 699998 3 6 l3 = true) := ⟨by decide +kernel⟩
def A9_8_9999977 : PLift (AT9 997 799998 3 6 l5 = true) := ⟨by decide +kernel⟩
def A9_8_9999978 : PLift (AT9 997 899998 3 6 l4 = true) := ⟨by decide +kernel⟩
def A9_8_9999979 : PLift (AT9 997 999998 3 6 c = true) := ⟨by decide +kernel⟩
def A9_8_999998 : PLift (AT9 998 99998 3 5 l7 = true) := ⟨by decide +kernel⟩
def A9_8_9999990 : PLift (AT9 999 99998 3 6 l1 = true) := ⟨by decide +kernel⟩
def A9_8_9999991 : PLift (AT9 999 199998 3 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9999992 : PLift (AT9 999 299998 3 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9999993 : PLift (AT9 999 399998 3 6 l3 = true) := ⟨by decide +kernel⟩
def A9_8_9999994 : PLift (AT9 999 499998 3 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_9999995 : PLift (AT9 999 599998 3 6 l5 = true) := ⟨by decide +kernel⟩
def A9_8_9999996 : PLift (AT9 999 699998 3 6 l4 = true) := ⟨by decide +kernel⟩
def A9_8_99999970 : PLift (AT9 9990 799998 4 6 l1 = true) := ⟨by decide +kernel⟩
def A9_8_99999971 : PLift (AT9 9991 799998 4 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99999972 : PLift (AT9 9992 799998 4 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99999973 : PLift (AT9 9993 799998 4 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99999974 : PLift (AT9 9994 799998 4 6 l2 = true) := ⟨by decide +kernel⟩
def A9_8_99999975 : PLift (AT9 9995 799998 4 6 l3 = true) := ⟨by decide +kernel⟩
def A9_8_99999976 : PLift (AT9 9996 799998 4 6 l3 = true) := ⟨by decide +kernel⟩
def A9_8_99999977 : PLift (AT9 9997 799998 4 6 l5 = true) := ⟨by decide +kernel⟩
def A9_8_99999978 : PLift (AT9 9998 799998 4 6 l4 = true) := ⟨by decide +kernel⟩
def A9_8_99999979 : PLift (AT9 9999 799998 4 6 c = true) := ⟨by decide +kernel⟩
def A9_8_9999998 : PLift (AT9 999 899998 3 6 l7 = true) := ⟨by decide +kernel⟩
def A9_8_9999999 : PLift (AT9 999 999998 3 6 c = true) := ⟨by decide +kernel⟩
theorem A9_8 : ∃ c, AT9 9 8 1 1 c = true :=
  ⟨_, checkTree_W (by decide) A9_8_0.1 A9_8_1.1 A9_8_2.1 A9_8_3.1 A9_8_4.1 A9_8_5.1 (checkTree_W (by decide) A9_8_60.1 A9_8_61.1 A9_8_62.1 A9_8_63.1 A9_8_64.1 A9_8_65.1 A9_8_66.1 A9_8_67.1 A9_8_68.1 (checkTree_P (by decide) A9_8_690.1 A9_8_691.1 A9_8_692.1 A9_8_693.1 A9_8_694.1 A9_8_695.1 A9_8_696.1 A9_8_697.1 A9_8_698.1 (checkTree_P (by decide) A9_8_6990.1 A9_8_6991.1 A9_8_6992.1 A9_8_6993.1 A9_8_6994.1 A9_8_6995.1 A9_8_6996.1 A9_8_6997.1 A9_8_6998.1 (checkTree_P (by decide) A9_8_69990.1 A9_8_69991.1 A9_8_69992.1 A9_8_69993.1 A9_8_69994.1 A9_8_69995.1 A9_8_69996.1 A9_8_69997.1 A9_8_69998.1 (checkTree_P (by decide) A9_8_699990.1 A9_8_699991.1 A9_8_699992.1 A9_8_699993.1 A9_8_699994.1 A9_8_699995.1 A9_8_699996.1 A9_8_699997.1 A9_8_699998.1 (checkTree_P (by decide) A9_8_6999990.1 A9_8_6999991.1 A9_8_6999992.1 A9_8_6999993.1 A9_8_6999994.1 A9_8_6999995.1 A9_8_6999996.1 A9_8_6999997.1 A9_8_6999998.1 (checkTree_W (by decide) A9_8_69999990.1 A9_8_69999991.1 A9_8_69999992.1 A9_8_69999993.1 A9_8_69999994.1 A9_8_69999995.1 A9_8_69999996.1 A9_8_69999997.1 A9_8_69999998.1 A9_8_69999999.1))))))) (checkTree_P (by decide) A9_8_70.1 A9_8_71.1 A9_8_72.1 A9_8_73.1 A9_8_74.1 A9_8_75.1 A9_8_76.1 A9_8_77.1 A9_8_78.1 (checkTree_W (by decide) A9_8_790.1 A9_8_791.1 A9_8_792.1 A9_8_793.1 A9_8_794.1 A9_8_795.1 A9_8_796.1 A9_8_797.1 A9_8_798.1 (checkTree_P (by decide) A9_8_7990.1 A9_8_7991.1 A9_8_7992.1 A9_8_7993.1 A9_8_7994.1 A9_8_7995.1 A9_8_7996.1 A9_8_7997.1 A9_8_7998.1 (checkTree_P (by decide) A9_8_79990.1 A9_8_79991.1 A9_8_79992.1 A9_8_79993.1 A9_8_79994.1 A9_8_79995.1 A9_8_79996.1 A9_8_79997.1 A9_8_79998.1 (checkTree_P (by decide) A9_8_799990.1 A9_8_799991.1 A9_8_799992.1 A9_8_799993.1 A9_8_799994.1 A9_8_799995.1 A9_8_799996.1 A9_8_799997.1 A9_8_799998.1 (checkTree_P (by decide) A9_8_7999990.1 A9_8_7999991.1 A9_8_7999992.1 A9_8_7999993.1 A9_8_7999994.1 A9_8_7999995.1 A9_8_7999996.1 A9_8_7999997.1 A9_8_7999998.1 (checkTree_W (by decide) A9_8_79999990.1 A9_8_79999991.1 A9_8_79999992.1 A9_8_79999993.1 A9_8_79999994.1 A9_8_79999995.1 A9_8_79999996.1 A9_8_79999997.1 A9_8_79999998.1 A9_8_79999999.1))))))) (checkTree_W (by decide) A9_8_80.1 A9_8_81.1 A9_8_82.1 A9_8_83.1 A9_8_84.1 A9_8_85.1 A9_8_86.1 A9_8_87.1 (checkTree_W (by decide) A9_8_880.1 A9_8_881.1 A9_8_882.1 A9_8_883.1 A9_8_884.1 A9_8_885.1 A9_8_886.1 A9_8_887.1 A9_8_888.1 (checkTree_P (by decide) A9_8_8890.1 A9_8_8891.1 A9_8_8892.1 A9_8_8893.1 A9_8_8894.1 A9_8_8895.1 A9_8_8896.1 A9_8_8897.1 A9_8_8898.1 (checkTree_W (by decide) A9_8_88990.1 A9_8_88991.1 A9_8_88992.1 A9_8_88993.1 A9_8_88994.1 A9_8_88995.1 A9_8_88996.1 A9_8_88997.1 A9_8_88998.1 (checkTree_P (by decide) A9_8_889990.1 A9_8_889991.1 A9_8_889992.1 A9_8_889993.1 A9_8_889994.1 A9_8_889995.1 A9_8_889996.1 A9_8_889997.1 A9_8_889998.1 (checkTree_P (by decide) A9_8_8899990.1 A9_8_8899991.1 A9_8_8899992.1 A9_8_8899993.1 A9_8_8899994.1 A9_8_8899995.1 A9_8_8899996.1 A9_8_8899997.1 A9_8_8899998.1 (checkTree_W (by decide) A9_8_88999990.1 A9_8_88999991.1 A9_8_88999992.1 A9_8_88999993.1 A9_8_88999994.1 A9_8_88999995.1 A9_8_88999996.1 A9_8_88999997.1 A9_8_88999998.1 A9_8_88999999.1)))))) (checkTree_P (by decide) A9_8_890.1 A9_8_891.1 A9_8_892.1 A9_8_893.1 A9_8_894.1 A9_8_895.1 A9_8_896.1 A9_8_897.1 A9_8_898.1 (checkTree_P (by decide) A9_8_8990.1 A9_8_8991.1 A9_8_8992.1 A9_8_8993.1 A9_8_8994.1 A9_8_8995.1 A9_8_8996.1 A9_8_8997.1 A9_8_8998.1 (checkTree_P (by decide) A9_8_89990.1 A9_8_89991.1 A9_8_89992.1 A9_8_89993.1 A9_8_89994.1 A9_8_89995.1 A9_8_89996.1 A9_8_89997.1 A9_8_89998.1 (checkTree_P (by decide) A9_8_899990.1 A9_8_899991.1 A9_8_899992.1 A9_8_899993.1 A9_8_899994.1 A9_8_899995.1 A9_8_899996.1 A9_8_899997.1 A9_8_899998.1 (checkTree_P (by decide) A9_8_8999990.1 A9_8_8999991.1 A9_8_8999992.1 A9_8_8999993.1 A9_8_8999994.1 A9_8_8999995.1 A9_8_8999996.1 A9_8_8999997.1 A9_8_8999998.1 (checkTree_W (by decide) A9_8_89999990.1 A9_8_89999991.1 A9_8_89999992.1 A9_8_89999993.1 A9_8_89999994.1 A9_8_89999995.1 A9_8_89999996.1 A9_8_89999997.1 A9_8_89999998.1 A9_8_89999999.1))))))) (checkTree_W (by decide) A9_8_90.1 A9_8_91.1 A9_8_92.1 A9_8_93.1 A9_8_94.1 A9_8_95.1 A9_8_96.1 (checkTree_P (by decide) A9_8_970.1 A9_8_971.1 A9_8_972.1 A9_8_973.1 A9_8_974.1 A9_8_975.1 A9_8_976.1 A9_8_977.1 A9_8_978.1 (checkTree_P (by decide) A9_8_9790.1 A9_8_9791.1 A9_8_9792.1 A9_8_9793.1 A9_8_9794.1 A9_8_9795.1 A9_8_9796.1 A9_8_9797.1 A9_8_9798.1 (checkTree_P (by decide) A9_8_97990.1 A9_8_97991.1 A9_8_97992.1 A9_8_97993.1 A9_8_97994.1 A9_8_97995.1 A9_8_97996.1 A9_8_97997.1 A9_8_97998.1 (checkTree_P (by decide) A9_8_979990.1 A9_8_979991.1 A9_8_979992.1 A9_8_979993.1 A9_8_979994.1 A9_8_979995.1 A9_8_979996.1 A9_8_979997.1 A9_8_979998.1 (checkTree_P (by decide) A9_8_9799990.1 A9_8_9799991.1 A9_8_9799992.1 A9_8_9799993.1 A9_8_9799994.1 A9_8_9799995.1 A9_8_9799996.1 A9_8_9799997.1 A9_8_9799998.1 A9_8_9799999.1))))) A9_8_98.1 (checkTree_P (by decide) A9_8_990.1 A9_8_991.1 A9_8_992.1 A9_8_993.1 A9_8_994.1 A9_8_995.1 A9_8_996.1 (checkTree_W (by decide) A9_8_9970.1 A9_8_9971.1 A9_8_9972.1 A9_8_9973.1 A9_8_9974.1 A9_8_9975.1 A9_8_9976.1 A9_8_9977.1 A9_8_9978.1 (checkTree_W (by decide) A9_8_99790.1 A9_8_99791.1 A9_8_99792.1 A9_8_99793.1 A9_8_99794.1 A9_8_99795.1 A9_8_99796.1 A9_8_99797.1 A9_8_99798.1 (checkTree_W (by decide) A9_8_997990.1 A9_8_997991.1 A9_8_997992.1 A9_8_997993.1 A9_8_997994.1 A9_8_997995.1 A9_8_997996.1 A9_8_997997.1 A9_8_997998.1 (checkTree_P (by decide) A9_8_9979990.1 A9_8_9979991.1 A9_8_9979992.1 A9_8_9979993.1 A9_8_9979994.1 A9_8_9979995.1 A9_8_9979996.1 A9_8_9979997.1 A9_8_9979998.1 (checkTree_P (by decide) A9_8_99799990.1 A9_8_99799991.1 A9_8_99799992.1 A9_8_99799993.1 A9_8_99799994.1 A9_8_99799995.1 A9_8_99799996.1 A9_8_99799997.1 A9_8_99799998.1 A9_8_99799999.1))))) A9_8_998.1 (checkTree_W (by decide) A9_8_9990.1 A9_8_9991.1 A9_8_9992.1 A9_8_9993.1 A9_8_9994.1 A9_8_9995.1 A9_8_9996.1 (checkTree_P (by decide) A9_8_99970.1 A9_8_99971.1 A9_8_99972.1 A9_8_99973.1 A9_8_99974.1 A9_8_99975.1 A9_8_99976.1 A9_8_99977.1 A9_8_99978.1 (checkTree_P (by decide) A9_8_999790.1 A9_8_999791.1 A9_8_999792.1 A9_8_999793.1 A9_8_999794.1 A9_8_999795.1 A9_8_999796.1 A9_8_999797.1 A9_8_999798.1 (checkTree_P (by decide) A9_8_9997990.1 A9_8_9997991.1 A9_8_9997992.1 A9_8_9997993.1 A9_8_9997994.1 A9_8_9997995.1 A9_8_9997996.1 A9_8_9997997.1 A9_8_9997998.1 (checkTree_P (by decide) A9_8_99979990.1 A9_8_99979991.1 A9_8_99979992.1 A9_8_99979993.1 A9_8_99979994.1 A9_8_99979995.1 A9_8_99979996.1 A9_8_99979997.1 A9_8_99979998.1 A9_8_99979999.1)))) A9_8_9998.1 (checkTree_W (by decide) A9_8_99990.1 A9_8_99991.1 A9_8_99992.1 A9_8_99993.1 A9_8_99994.1 A9_8_99995.1 A9_8_99996.1 (checkTree_P (by decide) A9_8_999970.1 A9_8_999971.1 A9_8_999972.1 A9_8_999973.1 A9_8_999974.1 A9_8_999975.1 A9_8_999976.1 A9_8_999977.1 A9_8_999978.1 (checkTree_W (by decide) A9_8_9999790.1 A9_8_9999791.1 A9_8_9999792.1 A9_8_9999793.1 A9_8_9999794.1 A9_8_9999795.1 A9_8_9999796.1 A9_8_9999797.1 A9_8_9999798.1 (checkTree_P (by decide) A9_8_99997990.1 A9_8_99997991.1 A9_8_99997992.1 A9_8_99997993.1 A9_8_99997994.1 A9_8_99997995.1 A9_8_99997996.1 A9_8_99997997.1 A9_8_99997998.1 A9_8_99997999.1))) A9_8_99998.1 (checkTree_P (by decide) A9_8_999990.1 A9_8_999991.1 A9_8_999992.1 A9_8_999993.1 A9_8_999994.1 A9_8_999995.1 A9_8_999996.1 (checkTree_W (by decide) A9_8_9999970.1 A9_8_9999971.1 A9_8_9999972.1 A9_8_9999973.1 A9_8_9999974.1 A9_8_9999975.1 A9_8_9999976.1 A9_8_9999977.1 A9_8_9999978.1 A9_8_9999979.1) A9_8_999998.1 (checkTree_W (by decide) A9_8_9999990.1 A9_8_9999991.1 A9_8_9999992.1 A9_8_9999993.1 A9_8_9999994.1 A9_8_9999995.1 A9_8_9999996.1 (checkTree_P (by decide) A9_8_99999970.1 A9_8_99999971.1 A9_8_99999972.1 A9_8_99999973.1 A9_8_99999974.1 A9_8_99999975.1 A9_8_99999976.1 A9_8_99999977.1 A9_8_99999978.1 A9_8_99999979.1) A9_8_9999998.1 A9_8_9999999.1))))))⟩
def A9_9 : PLift (AT9 9 9 1 1 (w l0 l1 l1 l1 l2 l2 (p l0 l0 l1 l1 l1 l1 l1 l2 l2 l2) (w l0 l1 l1 l1 l1 l1 l2 l3 l5 (p l0 l1 l1 l1 l1 l1 l2 l2 l3 l4)) (p l0 l1 l1 l1 l1 l2 l2 l3 (w l0 l1 l1 l1 l1 l1 l2 l2 l3 l4) (w l0 l1 l1 l1 l1 l1 l2 l2 l3 l4)) (p l0 l1 l1 l1 l1 l2 l2 l3 (p l0 l1 l1 l1 l1 l1 l2 l2 l3 l4) (p l0 l1 l1 l1 l1 l2 l2 l3 l5 l5))) = true) := ⟨by decide +kernel⟩
abbrev BT1 := checkTree 15 false 40000 18000 (r15 1)
abbrev BT2 := checkTree 15 false 40000 18000 (r15 2)
abbrev BT3 := checkTree 15 false 40000 18000 (r15 3)
abbrev BT4 := checkTree 15 false 40000 18000 (r15 4)
def B1_5 : PLift (BT1 1 5 1 1 l0 = true) := ⟨by decide +kernel⟩
def B2_5 : PLift (BT2 2 5 1 1 (p l1 l1 l1 l1 l1 l1 l3 l2 l3 (p l1 l1 l1 l1 l1 l1 l2 l1 l2 l3)) = true) := ⟨by decide +kernel⟩
def B3_5 : PLift (BT3 3 5 1 1 (p l1 l2 l3 l4 (w l1 l1 l2 l2 l2 l2 l2 l2 l3 l3) l3 (p l1 l1 l1 l1 l1 l1 l2 l2 l3 l3) (p l1 l1 l2 l2 l2 l2 l2 l3 l3 l3) (p l1 l1 l2 l2 l3 l2 l3 l3 l4 (w l1 l1 l2 l2 l2 l2 l3 l3 l3 l4)) (w l1 l1 l2 l2 l3 l3 l3 l4 (p l1 l1 l1 l2 l2 l2 l2 l3 l3 l3) (p l1 l1 l2 l2 l3 l2 l3 l3 l4 l4))) = true) := ⟨by decide +kernel⟩
def B4_5_0 : PLift (BT4 40 5 2 1 l3 = true) := ⟨by decide +kernel⟩
def B4_5_1 : PLift (BT4 41 5 2 1 (w l2 l2 l3 l3 l3 l3 l3 l3 l3 l3) = true) := ⟨by decide +kernel⟩
def B4_5_2 : PLift (BT4 42 5 2 1 (p l2 l2 l3 l3 l3 l3 l3 l3 l3 l3) = true) := ⟨by decide +kernel⟩
def B4_5_3 : PLift (BT4 43 5 2 1 (w l2 l3 l3 l3 l3 l3 l3 l3 l4 l4) = true) := ⟨by decide +kernel⟩
def B4_5_4 : PLift (BT4 44 5 2 1 (w l3 l3 l3 l3 l3 l3 l4 l4 (p l2 l2 l3 l3 l3 l3 l3 l3 l4 l4) (p l2 l2 l3 l3 l3 l3 l3 l3 l4 l4)) = true) := ⟨by decide +kernel⟩
def B4_5_5 : PLift (BT4 45 5 2 1 (p l2 l2 l2 l3 l3 l3 l3 l3 l4 l4) = true) := ⟨by decide +kernel⟩
def B4_5_6 : PLift (BT4 46 5 2 1 (w l2 l2 l3 l3 l3 l3 l4 l4 l5 (p l2 l2 l2 l3 l3 l3 l3 l3 l4 l4)) = true) := ⟨by decide +kernel⟩
def B4_5_7 : PLift (BT4 47 5 2 1 (p l2 l3 l3 l4 l5 l4 l4 l5 (p l2 l2 l3 l3 l3 l3 l3 l4 l4 l4) (w l2 l2 l3 l3 l3 l3 l3 l4 l6 l6)) = true) := ⟨by decide +kernel⟩
def B4_5_80 : PLift (BT4 480 5 3 1 l3 = true) := ⟨by decide +kernel⟩
def B4_5_81 : PLift (BT4 481 5 3 1 l3 = true) := ⟨by decide +kernel⟩
def B4_5_82 : PLift (BT4 482 5 3 1 l3 = true) := ⟨by decide +kernel⟩
def B4_5_83 : PLift (BT4 483 5 3 1 l4 = true) := ⟨by decide +kernel⟩
def B4_5_84 : PLift (BT4 484 5 3 1 l5 = true) := ⟨by decide +kernel⟩
def B4_5_85 : PLift (BT4 485 5 3 1 l4 = true) := ⟨by decide +kernel⟩
def B4_5_86 : PLift (BT4 486 5 3 1 l5 = true) := ⟨by decide +kernel⟩
def B4_5_87 : PLift (BT4 487 5 3 1 (p l2 l3 l3 l3 l3 l3 l3 l4 l4 l4) = true) := ⟨by decide +kernel⟩
def B4_5_88 : PLift (BT4 488 5 3 1 (w l2 l3 l3 l3 l3 l3 l4 l4 l5 (w l2 l2 l3 l3 l3 l3 l3 l4 l5 l5)) = true) := ⟨by decide +kernel⟩
def B4_5_89 : PLift (BT4 489 5 3 1 (w l2 l3 l3 l3 l4 l3 l4 l5 (w l2 l2 l3 l3 l3 l3 l3 l3 l4 l6) (w l2 l3 l3 l3 l3 l3 l3 l4 l6 l6)) = true) := ⟨by decide +kernel⟩
def B4_5_90 : PLift (BT4 490 5 3 1 l2 = true) := ⟨by decide +kernel⟩
def B4_5_91 : PLift (BT4 491 5 3 1 l3 = true) := ⟨by decide +kernel⟩
def B4_5_92 : PLift (BT4 492 5 3 1 l4 = true) := ⟨by decide +kernel⟩
def B4_5_93 : PLift (BT4 493 5 3 1 (p l2 l2 l2 l3 l3 l3 l3 l3 l3 l4) = true) := ⟨by decide +kernel⟩
def B4_5_94 : PLift (BT4 494 5 3 1 (w l2 l2 l3 l3 l3 l3 l3 l3 l4 l4) = true) := ⟨by decide +kernel⟩
def B4_5_95 : PLift (BT4 495 5 3 1 l3 = true) := ⟨by decide +kernel⟩
def B4_5_96 : PLift (BT4 496 5 3 1 l5 = true) := ⟨by decide +kernel⟩
def B4_5_97 : PLift (BT4 497 5 3 1 (w l2 l2 l3 l3 l3 l3 l3 l4 l5 l5) = true) := ⟨by decide +kernel⟩
def B4_5_98 : PLift (BT4 498 5 3 1 (p l2 l2 l3 l3 l3 l3 l3 l4 l6 (p l2 l2 l3 l3 l3 l3 l3 l4 l5 l6)) = true) := ⟨by decide +kernel⟩
def B4_5_99 : PLift (BT4 499 5 3 1 (w l2 l2 l3 l3 l4 l3 l4 l6 (p l2 l2 l3 l3 l3 l3 l3 l4 l5 l6) (w l2 l2 l3 l3 l4 l3 l4 l4 l6 (p l2 l2 l3 l3 l3 l3 l3 l4 l5 l6))) = true) := ⟨by decide +kernel⟩
theorem B4_5 : ∃ c, BT4 4 5 1 1 c = true :=
  ⟨_, checkTree_P (by decide) B4_5_0.1 B4_5_1.1 B4_5_2.1 B4_5_3.1 B4_5_4.1 B4_5_5.1 B4_5_6.1 B4_5_7.1 (checkTree_P (by decide) B4_5_80.1 B4_5_81.1 B4_5_82.1 B4_5_83.1 B4_5_84.1 B4_5_85.1 B4_5_86.1 B4_5_87.1 B4_5_88.1 B4_5_89.1) (checkTree_P (by decide) B4_5_90.1 B4_5_91.1 B4_5_92.1 B4_5_93.1 B4_5_94.1 B4_5_95.1 B4_5_96.1 B4_5_97.1 B4_5_98.1 B4_5_99.1)⟩
abbrev CT1 := checkTree 15 false 47400 18000 (r15 1)
def C1_2 : PLift (CT1 1 2 1 1 (w l0 (w l0 l2 l0 l2 l0 l2 l0 l3 l0 l3) l0 (w l2 l0 l2 l0 l2 l0 l2 l0 l3 l0) l0 (w l0 l2 l0 l3 l0 l3 l0 l3 l0 (w l0 l2 l0 l2 l0 l2 l0 l2 l0 l3)) l0 (w l2 l0 l2 l0 l2 l0 l2 l0 l2 l0) l0 (w l0 l3 l0 l3 l0 (w l2 l0 l2 l0 l2 l0 l2 l0 l2 l0) l0 l3 l0 (w l2 l0 l2 l0 l2 l0 l2 l0 l2 l0))) = true) := ⟨by decide +kernel⟩
def C1_4 : PLift (CT1 1 4 1 1 (w (w l0 l2 l0 l2 l0 l2 l0 l2 l0 l3) l0 (w l2 l0 l2 l0 l2 l0 l2 l0 l2 l0) l0 (w l0 l2 l0 l2 l0 l3 l0 l2 l0 l3) l0 (w l2 l0 l2 l0 l2 l0 l3 l0 l2 l0) l0 (p l2 l2 l2 l2 l2 l2 l2 l3 l2 l3) l0) = true) := ⟨by decide +kernel⟩
def C1_6 : PLift (CT1 1 6 1 1 (w l0 (w l2 l0 l2 l0 l2 l0 l2 l0 l2 l0) l0 (w l0 l2 l0 l2 l0 l3 l0 l3 l0 l3) l0 (w l2 l0 l2 l0 l2 l0 l2 l0 l3 l0) l0 (w l0 l3 l0 (w l0 l2 l0 l2 l0 l2 l0 l2 l0 l3) l0 (w l1 l0 l1 l0 l2 l0 l2 l0 l2 l0) l0 (w l0 l2 l0 l2 l0 l2 l0 l2 l0 l3) l0 (w l2 l0 l2 l0 l2 l0 l3 l0 l2 l1)) l0 (w l2 l0 l2 l0 l3 l0 l3 l0 (w l1 l0 l2 l0 l2 l0 l2 l0 l2 l0) l0)) = true) := ⟨by decide +kernel⟩
def C1_8 : PLift (CT1 1 8 1 1 (w (w l2 l0 l2 l0 l2 l0 l2 l0 l2 l0) l0 (p l2 l2 l2 l2 l2 l2 l2 l3 l2 l3) l0 (w l2 l0 l2 l0 l2 l0 l2 l0 l2 l0) l0 (w l0 l2 l0 l2 l0 l3 l0 l3 l0 (w l0 l2 l0 l2 l0 l2 l0 l2 l0 l3)) l0 (w l2 l0 l2 l0 l3 l0 (w l2 l0 l2 l0 l2 l0 l2 l0 l2 l0) l0 (w l0 l2 l0 l2 l0 l2 l0 l2 l0 l3) l0) l0) = true) := ⟨by decide +kernel⟩
abbrev DT1 := checkTree 14 false 162000 87223 (r14 1)
abbrev DT2 := checkTree 14 false 162000 87223 (r14 2)
abbrev DT3 := checkTree 14 false 162000 87223 (r14 3)
abbrev DT4 := checkTree 14 false 162000 87223 (r14 4)
abbrev DT5 := checkTree 14 false 162000 87223 (r14 5)
abbrev DT6 := checkTree 14 false 162000 87223 (r14 6)
def D1_1 : PLift (DT1 1 1 1 1 l0 = true) := ⟨by decide +kernel⟩
def D1_2 : PLift (DT1 1 2 1 1 l0 = true) := ⟨by decide +kernel⟩
def D1_3 : PLift (DT1 1 3 1 1 l0 = true) := ⟨by decide +kernel⟩
def D1_4 : PLift (DT1 1 4 1 1 l0 = true) := ⟨by decide +kernel⟩
def D1_6 : PLift (DT1 1 6 1 1 l0 = true) := ⟨by decide +kernel⟩
def D1_7 : PLift (DT1 1 7 1 1 l0 = true) := ⟨by decide +kernel⟩
def D1_8 : PLift (DT1 1 8 1 1 l0 = true) := ⟨by decide +kernel⟩
def D1_9 : PLift (DT1 1 9 1 1 l0 = true) := ⟨by decide +kernel⟩
def D2_1 : PLift (DT2 2 1 1 1 l0 = true) := ⟨by decide +kernel⟩
def D2_2 : PLift (DT2 2 2 1 1 l1 = true) := ⟨by decide +kernel⟩
def D2_3 : PLift (DT2 2 3 1 1 l0 = true) := ⟨by decide +kernel⟩
def D2_4 : PLift (DT2 2 4 1 1 l1 = true) := ⟨by decide +kernel⟩
def D2_6 : PLift (DT2 2 6 1 1 (w l0 l0 l0 l0 l0 l0 l0 l1 l0 l1) = true) := ⟨by decide +kernel⟩
def D2_7 : PLift (DT2 2 7 1 1 l0 = true) := ⟨by decide +kernel⟩
def D2_8 : PLift (DT2 2 8 1 1 (w l0 l0 l0 l0 l0 l0 l1 l0 l1 l0) = true) := ⟨by decide +kernel⟩
def D2_9 : PLift (DT2 2 9 1 1 l0 = true) := ⟨by decide +kernel⟩
def D3_1 : PLift (DT3 3 1 1 1 l0 = true) := ⟨by decide +kernel⟩
def D3_2 : PLift (DT3 3 2 1 1 (w l0 l1 l0 l1 l0 l1 l0 l1 l0 l4) = true) := ⟨by decide +kernel⟩
def D3_3 : PLift (DT3 3 3 1 1 l0 = true) := ⟨by decide +kernel⟩
def D3_4 : PLift (DT3 3 4 1 1 (w l1 l0 l1 l0 l1 l0 l1 l0 l2 l0) = true) := ⟨by decide +kernel⟩
def D3_6 : PLift (DT3 3 6 1 1 (w l0 l1 l0 l1 l0 (w l1 l0 l1 l0 l1 l0 l1 l0 l1 l0) l0 (w l0 l1 l0 l1 l0 l1 l0 l2 l0 l3) l0 (w l1 l0 l1 l0 l1 l0 l1 l0 l1 l0)) = true) := ⟨by decide +kernel⟩
def D3_7 : PLift (DT3 3 7 1 1 l0 = true) := ⟨by decide +kernel⟩
def D3_8 : PLift (DT3 3 8 1 1 (w l1 l0 l1 l0 l3 l0 (w l0 l1 l0 l1 l0 l1 l0 l1 l0 l1) l0 (w l1 l0 l1 l0 l1 l0 l1 l0 l2 l0) l0) = true) := ⟨by decide +kernel⟩
def D3_9 : PLift (DT3 3 9 1 1 l0 = true) := ⟨by decide +kernel⟩
def D4_1 : PLift (DT4 4 1 1 1 l0 = true) := ⟨by decide +kernel⟩
def D4_2 : PLift (DT4 4 2 1 1 (p l1 l1 l1 l1 l1 l2 l3 (w l0 l1 l0 l1 l0 l1 l0 l1 l0 l2) l2 l3) = true) := ⟨by decide +kernel⟩
def D4_3 : PLift (DT4 4 3 1 1 l0 = true) := ⟨by decide +kernel⟩
def D4_4 : PLift (DT4 4 4 1 1 (w l1 l0 l1 l0 l3 l0 (w l1 l0 l1 l0 l1 l0 l1 l0 l1 l0) l0 (w l0 l1 l0 l1 l0 l1 l0 l2 l0 l3) l0) = true) := ⟨by decide +kernel⟩
def D4_6 : PLift (DT4 4 6 1 1 (w l0 (w l1 l0 l1 l0 l1 l0 l1 l0 l1 l0) l0 l4 l0 (w l1 l0 l1 l0 l1 l0 l1 l0 l3 l0) l0 (p l1 l1 l1 l1 l1 l2 l3 l4 l2 l3) l0 (w l1 l0 l1 l0 l2 l0 l3 l0 l3 l0)) = true) := ⟨by decide +kernel⟩
def D4_7 : PLift (DT4 4 7 1 1 l0 = true) := ⟨by decide +kernel⟩
def D4_8 : PLift (DT4 4 8 1 1 (w l1 l0 (w l0 l1 l0 l1 l0 l1 l0 l1 l0 l3) l0 (w l1 l0 l1 l0 l1 l0 l1 l0 l1 l0) l0 (w l0 l1 l0 l1 l0 l2 l0 l3 l0 l3) l0 (w l1 l0 l1 l0 l2 l0 l3 l0 l4 l0) l0) = true) := ⟨by decide +kernel⟩
def D4_9 : PLift (DT4 4 9 1 1 l0 = true) := ⟨by decide +kernel⟩
def D5_1 : PLift (DT5 5 1 1 1 l0 = true) := ⟨by decide +kernel⟩
def D5_2 : PLift (DT5 5 2 1 1 (w l0 (w l0 l2 l0 l2 l0 l2 l0 l3 l0 l3) l0 (w l2 l0 l2 l0 l2 l0 l2 l0 l3 l0) l0 (w l0 l2 l0 l3 l0 l3 l0 l3 l0 l4) l0 (w l2 l0 l2 l0 l2 l0 l2 l0 l3 l0) l0 (w l0 l3 l0 l3 l0 l5 l0 l4 l0 (w l2 l0 l2 l0 l2 l0 l2 l0 l3 l1))) = true) := ⟨by decide +kernel⟩
def D5_3 : PLift (DT5 5 3 1 1 l0 = true) := ⟨by decide +kernel⟩
def D5_4 : PLift (DT5 5 4 1 1 (w (w l0 l2 l0 l2 l0 l2 l0 l2 l0 l3) l0 (w l2 l0 l2 l0 l2 l0 l2 l0 l2 l0) l0 (w l0 l2 l0 l2 l0 l3 l0 l2 l0 l3) l0 (w l2 l0 l2 l0 l2 l0 l3 l0 l3 l0) l0 (p l2 l2 l2 l3 l2 l3 l2 l3 l3 (w l0 l2 l0 l2 l0 l2 l0 l3 l0 l3)) l0) = true) := ⟨by decide +kernel⟩
def D5_6 : PLift (DT5 5 6 1 1 (w l0 (w l2 l0 l2 l0 l2 l0 l2 l0 l2 l0) l0 (w l0 l2 l0 l2 l0 l3 l0 l4 l0 l4) l0 (w l2 l0 l2 l0 l3 l0 l3 l0 (w l0 l2 l0 l2 l0 l2 l0 l3 l0 l3) l0) l0 (w l0 l3 l0 (w l0 l2 l0 l2 l0 l2 l0 l3 l0 l3) l0 (w l1 l0 l2 l0 l2 l0 l2 l0 l2 l0) l0 (w l0 l2 l0 l2 l0 l3 l0 l3 l0 l5) l0 (w l2 l0 l2 l0 l2 l0 l3 l1 l3 l1)) l0 (w l2 l0 l3 l0 l4 l0 (w l0 l2 l0 l2 l0 l2 l0 l3 l0 l3) l0 (w l1 l0 l2 l0 l2 l0 l3 l0 l3 l1) l0)) = true) := ⟨by decide +kernel⟩
def D5_7 : PLift (DT5 5 7 1 1 l0 = true) := ⟨by decide +kernel⟩
def D5_8 : PLift (DT5 5 8 1 1 (w (w l2 l0 l2 l0 l2 l0 l2 l0 l2 l0) l0 (w l0 l2 l0 l3 l0 l2 l0 l3 l0 (w l2 l0 l2 l0 l2 l0 l2 l0 l2 l0)) l0 (w l2 l0 l2 l0 l2 l0 l3 l0 l3 l0) l0 (w l0 l2 l0 l3 l0 (w l0 l2 l0 l2 l0 l2 l0 l3 l0 l3) l0 (w l2 l0 l2 l0 l2 l0 l2 l0 l3 l0) l0 (p l2 l2 l2 l2 l2 l3 l3 l3 l3 l5)) l0 (w l2 l0 l2 l0 l4 l0 (w l2 l0 l2 l0 l2 l0 l3 l0 l3 l0) l0 (w l0 l2 l0 l2 l0 l3 l0 l4 l0 (p l1 l2 l2 l2 l2 l3 l3 l3 l3 l4)) l0) l0) = true) := ⟨by decide +kernel⟩
def D5_9 : PLift (DT5 5 9 1 1 l0 = true) := ⟨by decide +kernel⟩
def D6_1 : PLift (DT6 6 1 1 1 l0 = true) := ⟨by decide +kernel⟩
def D6_2 : PLift (DT6 6 2 1 1 (w l0 (w l0 l3 l0 l3 l0 l3 l0 l3 l0 l4) l0 (w l3 l0 l3 l0 l3 l0 l3 l0 l5 l0) l0 (w l0 l3 l0 l3 l0 l4 l0 l4 l0 l5) l0 (w l2 l0 l3 l0 l3 l0 l3 l0 l4 l0) l0 (w l0 l4 l0 l4 l0 (w l2 l1 l2 l1 l2 l1 l2 l1 l2 l1) l0 l5 l0 (w l2 l1 l2 l1 l2 l1 l3 l1 l4 l1))) = true) := ⟨by decide +kernel⟩
def D6_3 : PLift (DT6 6 3 1 1 l0 = true) := ⟨by decide +kernel⟩
def D6_4 : PLift (DT6 6 4 1 1 (w (w l0 l2 l0 l3 l0 l2 l0 l2 l0 l3) l0 (w l2 l0 l2 l0 l3 l0 l2 l0 l3 l0) l0 (w l0 l2 l0 l3 l0 l3 l0 l3 l0 l5) l0 (w l3 l0 l3 l0 l3 l0 l4 l0 l4 l0) l0 (w l0 l3 l0 l4 l0 l4 l0 (w l2 l1 l2 l1 l2 l1 l3 l1 l3 l1) l0 (w l0 l3 l0 l3 l1 l3 l1 l4 l1 l5)) l0) = true) := ⟨by decide +kernel⟩
def D6_6_0 : PLift (DT6 6 6 1 2 l0 = true) := ⟨by decide +kernel⟩
def D6_6_1 : PLift (DT6 6 16 1 2 (w l2 l0 l3 l0 l3 l0 l2 l0 l3 l0) = true) := ⟨by decide +kernel⟩
def D6_6_2 : PLift (DT6 6 26 1 2 l0 = true) := ⟨by decide +kernel⟩
def D6_6_3 : PLift (DT6 6 36 1 2 (w l0 l3 l0 l3 l0 l4 l0 (w l2 l0 l2 l1 l2 l1 l2 l1 l2 l1) l0 (w l0 l2 l0 l2 l1 l2 l1 l3 l1 l3)) = true) := ⟨by decide +kernel⟩
def D6_6_4 : PLift (DT6 6 46 1 2 l0 = true) := ⟨by decide +kernel⟩
def D6_6_5 : PLift (DT6 6 56 1 2 (w l2 l0 l3 l0 l3 l0 l4 l0 (w l0 l2 l0 l2 l1 l3 l1 l3 l1 l4) l0) = true) := ⟨by decide +kernel⟩
def D6_6_6 : PLift (DT6 6 66 1 2 l0 = true) := ⟨by decide +kernel⟩
def D6_6_7 : PLift (DT6 6 76 1 2 (w l0 l3 l0 (w l0 l2 l0 l2 l1 l2 l1 l3 l1 l3) l0 (w l2 l1 l2 l1 l2 l1 l2 l1 l3 l1) l0 (w l0 l2 l1 l3 l1 l3 l1 l4 l1 l6) l0 (w l2 l1 l2 l1 l3 l1 l4 l1 l4 l1)) = true) := ⟨by decide +kernel⟩
def D6_6_8 : PLift (DT6 6 86 1 2 l0 = true) := ⟨by decide +kernel⟩
def D6_6_9 : PLift (DT6 6 96 1 2 (w l3 l0 l4 l0 (w l2 l1 l2 l1 l2 l1 l2 l1 l3 l1) l0 (w l0 l2 l1 l2 l1 l3 l1 l3 l1 l4) l1 (w l2 l1 l2 l1 l3 l1 l3 l1 l4 l1) l1) = true) := ⟨by decide +kernel⟩
theorem D6_6 : ∃ c, DT6 6 6 1 1 c = true :=
  ⟨_, checkTree_W (by decide) D6_6_0.1 D6_6_1.1 D6_6_2.1 D6_6_3.1 D6_6_4.1 D6_6_5.1 D6_6_6.1 D6_6_7.1 D6_6_8.1 D6_6_9.1⟩
def D6_7 : PLift (DT6 6 7 1 1 l0 = true) := ⟨by decide +kernel⟩
def D6_8_0 : PLift (DT6 6 8 1 2 (w l2 l0 l2 l0 l2 l0 l2 l0 l2 l0) = true) := ⟨by decide +kernel⟩
def D6_8_1 : PLift (DT6 6 18 1 2 l0 = true) := ⟨by decide +kernel⟩
def D6_8_2 : PLift (DT6 6 28 1 2 (p l2 l2 l2 l2 l2 l3 l3 l4 l3 l4) = true) := ⟨by decide +kernel⟩
def D6_8_3 : PLift (DT6 6 38 1 2 l0 = true) := ⟨by decide +kernel⟩
def D6_8_4 : PLift (DT6 6 48 1 2 (w l2 l0 l3 l0 l3 l0 l4 l0 l4 l0) = true) := ⟨by decide +kernel⟩
def D6_8_5 : PLift (DT6 6 58 1 2 l0 = true) := ⟨by decide +kernel⟩
def D6_8_6 : PLift (DT6 6 68 1 2 (w l0 l3 l0 l3 l0 (w l0 l2 l0 l3 l1 l3 l1 l3 l1 l4) l0 (w l2 l0 l2 l1 l3 l1 l3 l1 l4 l1) l0 (p l2 l2 l2 l3 l3 l3 l3 l4 l5 (w l0 l2 l0 l3 l1 l3 l1 l4 l1 l5))) = true) := ⟨by decide +kernel⟩
def D6_8_7 : PLift (DT6 6 78 1 2 l0 = true) := ⟨by decide +kernel⟩
def D6_8_8 : PLift (DT6 6 88 1 2 (w l3 l0 l3 l0 (w l0 l2 l0 l2 l1 l3 l1 l3 l1 l3) l0 (w l2 l0 l2 l1 l3 l1 l4 l1 l4 l1) l1 (w l0 l2 l1 l3 l1 l4 l1 l5 l1 (p l2 l2 l2 l3 l3 l3 l4 l4 l5 l6)) l1) = true) := ⟨by decide +kernel⟩
def D6_8_9 : PLift (DT6 6 98 1 2 l0 = true) := ⟨by decide +kernel⟩
theorem D6_8 : ∃ c, DT6 6 8 1 1 c = true :=
  ⟨_, checkTree_W (by decide) D6_8_0.1 D6_8_1.1 D6_8_2.1 D6_8_3.1 D6_8_4.1 D6_8_5.1 D6_8_6.1 D6_8_7.1 D6_8_8.1 D6_8_9.1⟩
def D6_9 : PLift (DT6 6 9 1 1 l0 = true) := ⟨by decide +kernel⟩
abbrev ET1 := checkTree 14 false 360000 87223 (r14 1)
abbrev ET2 := checkTree 14 false 360000 87223 (r14 2)
abbrev ET3 := checkTree 14 false 360000 87223 (r14 3)
abbrev ET4 := checkTree 14 false 360000 87223 (r14 4)
abbrev ET5 := checkTree 14 false 360000 87223 (r14 5)
abbrev ET6 := checkTree 14 false 360000 87223 (r14 6)
abbrev ET7 := checkTree 14 false 360000 87223 (r14 7)
abbrev ET8 := checkTree 14 false 360000 87223 (r14 8)
abbrev ET9 := checkTree 14 false 360000 87223 (r14 9)
def E1_5 : PLift (ET1 1 5 1 1 l0 = true) := ⟨by decide +kernel⟩
def E2_5 : PLift (ET2 2 5 1 1 l0 = true) := ⟨by decide +kernel⟩
def E3_5 : PLift (ET3 3 5 1 1 l0 = true) := ⟨by decide +kernel⟩
def E4_5 : PLift (ET4 4 5 1 1 l0 = true) := ⟨by decide +kernel⟩
def E5_5 : PLift (ET5 5 5 1 1 l0 = true) := ⟨by decide +kernel⟩
def E6_5 : PLift (ET6 6 5 1 1 l0 = true) := ⟨by decide +kernel⟩
def E7_5 : PLift (ET7 7 5 1 1 l0 = true) := ⟨by decide +kernel⟩
def E8_5 : PLift (ET8 8 5 1 1 l0 = true) := ⟨by decide +kernel⟩
def E9_5 : PLift (ET9 9 5 1 1 l0 = true) := ⟨by decide +kernel⟩
abbrev FT1 := checkTree 14 false 426600 87223 (r14 1)
abbrev FT2 := checkTree 14 false 426600 87223 (r14 2)
abbrev FT3 := checkTree 14 false 426600 87223 (r14 3)
abbrev FT4 := checkTree 14 false 426600 87223 (r14 4)
abbrev FT5 := checkTree 14 false 426600 87223 (r14 5)
abbrev FT6 := checkTree 14 false 426600 87223 (r14 6)
abbrev FT7 := checkTree 14 false 426600 87223 (r14 7)
abbrev FT8 := checkTree 14 false 426600 87223 (r14 8)
abbrev FT9 := checkTree 14 false 426600 87223 (r14 9)
def F1_2 : PLift (FT1 1 2 1 1 l0 = true) := ⟨by decide +kernel⟩
def F1_4 : PLift (FT1 1 4 1 1 l0 = true) := ⟨by decide +kernel⟩
def F1_6 : PLift (FT1 1 6 1 1 l0 = true) := ⟨by decide +kernel⟩
def F1_8 : PLift (FT1 1 8 1 1 l0 = true) := ⟨by decide +kernel⟩
def F2_2 : PLift (FT2 2 2 1 1 l0 = true) := ⟨by decide +kernel⟩
def F2_4 : PLift (FT2 2 4 1 1 l0 = true) := ⟨by decide +kernel⟩
def F2_6 : PLift (FT2 2 6 1 1 l0 = true) := ⟨by decide +kernel⟩
def F2_8 : PLift (FT2 2 8 1 1 l0 = true) := ⟨by decide +kernel⟩
def F3_2 : PLift (FT3 3 2 1 1 l0 = true) := ⟨by decide +kernel⟩
def F3_4 : PLift (FT3 3 4 1 1 l0 = true) := ⟨by decide +kernel⟩
def F3_6 : PLift (FT3 3 6 1 1 l0 = true) := ⟨by decide +kernel⟩
def F3_8 : PLift (FT3 3 8 1 1 l0 = true) := ⟨by decide +kernel⟩
def F4_2 : PLift (FT4 4 2 1 1 l0 = true) := ⟨by decide +kernel⟩
def F4_4 : PLift (FT4 4 4 1 1 l0 = true) := ⟨by decide +kernel⟩
def F4_6 : PLift (FT4 4 6 1 1 l0 = true) := ⟨by decide +kernel⟩
def F4_8 : PLift (FT4 4 8 1 1 l0 = true) := ⟨by decide +kernel⟩
def F5_2 : PLift (FT5 5 2 1 1 l0 = true) := ⟨by decide +kernel⟩
def F5_4 : PLift (FT5 5 4 1 1 l0 = true) := ⟨by decide +kernel⟩
def F5_6 : PLift (FT5 5 6 1 1 l0 = true) := ⟨by decide +kernel⟩
def F5_8 : PLift (FT5 5 8 1 1 l0 = true) := ⟨by decide +kernel⟩
def F6_2 : PLift (FT6 6 2 1 1 l0 = true) := ⟨by decide +kernel⟩
def F6_4 : PLift (FT6 6 4 1 1 l0 = true) := ⟨by decide +kernel⟩
def F6_6 : PLift (FT6 6 6 1 1 l0 = true) := ⟨by decide +kernel⟩
def F6_8 : PLift (FT6 6 8 1 1 l0 = true) := ⟨by decide +kernel⟩
def F7_2 : PLift (FT7 7 2 1 1 l0 = true) := ⟨by decide +kernel⟩
def F7_4 : PLift (FT7 7 4 1 1 l0 = true) := ⟨by decide +kernel⟩
def F7_6 : PLift (FT7 7 6 1 1 l0 = true) := ⟨by decide +kernel⟩
def F7_8 : PLift (FT7 7 8 1 1 l0 = true) := ⟨by decide +kernel⟩
def F8_2 : PLift (FT8 8 2 1 1 l0 = true) := ⟨by decide +kernel⟩
def F8_4 : PLift (FT8 8 4 1 1 l0 = true) := ⟨by decide +kernel⟩
def F8_6 : PLift (FT8 8 6 1 1 l0 = true) := ⟨by decide +kernel⟩
def F8_8 : PLift (FT8 8 8 1 1 l0 = true) := ⟨by decide +kernel⟩
def F9_2 : PLift (FT9 9 2 1 1 l0 = true) := ⟨by decide +kernel⟩
def F9_4 : PLift (FT9 9 4 1 1 l1 = true) := ⟨by decide +kernel⟩
def F9_6 : PLift (FT9 9 6 1 1 l1 = true) := ⟨by decide +kernel⟩
def F9_8 : PLift (FT9 9 8 1 1 l1 = true) := ⟨by decide +kernel⟩
theorem main15_ok (a u : ℕ) (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hu1 : 1 ≤ u) (hu9 : u ≤ 9) : ∃ c, checkTree 15 true 93999 18000 (r15 a) a u 1 1 c = true := by
  interval_cases a <;> interval_cases u
  · exact ⟨_, A1_1.1⟩
  · exact ⟨_, A1_2.1⟩
  · exact ⟨_, A1_3.1⟩
  · exact ⟨_, A1_4.1⟩
  · exact ⟨_, A1_5.1⟩
  · exact ⟨_, A1_6.1⟩
  · exact ⟨_, A1_7.1⟩
  · exact ⟨_, A1_8.1⟩
  · exact ⟨_, A1_9.1⟩
  · exact ⟨_, A2_1.1⟩
  · exact ⟨_, A2_2.1⟩
  · exact ⟨_, A2_3.1⟩
  · exact ⟨_, A2_4.1⟩
  · exact ⟨_, A2_5.1⟩
  · exact ⟨_, A2_6.1⟩
  · exact ⟨_, A2_7.1⟩
  · exact ⟨_, A2_8.1⟩
  · exact ⟨_, A2_9.1⟩
  · exact ⟨_, A3_1.1⟩
  · exact ⟨_, A3_2.1⟩
  · exact ⟨_, A3_3.1⟩
  · exact ⟨_, A3_4.1⟩
  · exact ⟨_, A3_5.1⟩
  · exact ⟨_, A3_6.1⟩
  · exact ⟨_, A3_7.1⟩
  · exact ⟨_, A3_8.1⟩
  · exact ⟨_, A3_9.1⟩
  · exact ⟨_, A4_1.1⟩
  · exact ⟨_, A4_2.1⟩
  · exact ⟨_, A4_3.1⟩
  · exact ⟨_, A4_4.1⟩
  · exact ⟨_, A4_5.1⟩
  · exact ⟨_, A4_6.1⟩
  · exact ⟨_, A4_7.1⟩
  · exact ⟨_, A4_8.1⟩
  · exact ⟨_, A4_9.1⟩
  · exact ⟨_, A5_1.1⟩
  · exact ⟨_, A5_2.1⟩
  · exact ⟨_, A5_3.1⟩
  · exact ⟨_, A5_4.1⟩
  · exact ⟨_, A5_5.1⟩
  · exact ⟨_, A5_6.1⟩
  · exact ⟨_, A5_7.1⟩
  · exact ⟨_, A5_8.1⟩
  · exact ⟨_, A5_9.1⟩
  · exact ⟨_, A6_1.1⟩
  · exact ⟨_, A6_2.1⟩
  · exact ⟨_, A6_3.1⟩
  · exact ⟨_, A6_4.1⟩
  · exact ⟨_, A6_5.1⟩
  · exact A6_6
  · exact ⟨_, A6_7.1⟩
  · exact A6_8
  · exact ⟨_, A6_9.1⟩
  · exact ⟨_, A7_1.1⟩
  · exact A7_2
  · exact ⟨_, A7_3.1⟩
  · exact A7_4
  · exact ⟨_, A7_5.1⟩
  · exact A7_6
  · exact ⟨_, A7_7.1⟩
  · exact A7_8
  · exact ⟨_, A7_9.1⟩
  · exact ⟨_, A8_1.1⟩
  · exact A8_2
  · exact ⟨_, A8_3.1⟩
  · exact A8_4
  · exact ⟨_, A8_5.1⟩
  · exact A8_6
  · exact ⟨_, A8_7.1⟩
  · exact A8_8
  · exact ⟨_, A8_9.1⟩
  · exact ⟨_, A9_1.1⟩
  · exact A9_2
  · exact ⟨_, A9_3.1⟩
  · exact A9_4
  · exact ⟨_, A9_5.1⟩
  · exact A9_6
  · exact ⟨_, A9_7.1⟩
  · exact A9_8
  · exact ⟨_, A9_9.1⟩
theorem m1_15_ok (a u : ℕ) (ha1 : 1 ≤ a) (ha9 : a ≤ 4) (hu : u = 5) : ∃ c, checkTree 15 false 40000 18000 (r15 a) a u 1 1 c = true := by
  interval_cases a <;> subst hu
  · exact ⟨_, B1_5.1⟩
  · exact ⟨_, B2_5.1⟩
  · exact ⟨_, B3_5.1⟩
  · exact B4_5
theorem m2_15_ok (a u : ℕ) (ha1 : 1 ≤ a) (ha9 : a ≤ 1) (hu : u = 2 ∨ u = 4 ∨ u = 6 ∨ u = 8) : ∃ c, checkTree 15 false 47400 18000 (r15 a) a u 1 1 c = true := by
  interval_cases a <;> rcases hu with rfl | rfl | rfl | rfl
  · exact ⟨_, C1_2.1⟩
  · exact ⟨_, C1_4.1⟩
  · exact ⟨_, C1_6.1⟩
  · exact ⟨_, C1_8.1⟩
theorem p14_ok (a u : ℕ) (ha1 : 1 ≤ a) (ha9 : a ≤ 6) (hu : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9) : ∃ c, checkTree 14 false 162000 87223 (r14 a) a u 1 1 c = true := by
  interval_cases a <;> rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, D1_1.1⟩
  · exact ⟨_, D1_2.1⟩
  · exact ⟨_, D1_3.1⟩
  · exact ⟨_, D1_4.1⟩
  · exact ⟨_, D1_6.1⟩
  · exact ⟨_, D1_7.1⟩
  · exact ⟨_, D1_8.1⟩
  · exact ⟨_, D1_9.1⟩
  · exact ⟨_, D2_1.1⟩
  · exact ⟨_, D2_2.1⟩
  · exact ⟨_, D2_3.1⟩
  · exact ⟨_, D2_4.1⟩
  · exact ⟨_, D2_6.1⟩
  · exact ⟨_, D2_7.1⟩
  · exact ⟨_, D2_8.1⟩
  · exact ⟨_, D2_9.1⟩
  · exact ⟨_, D3_1.1⟩
  · exact ⟨_, D3_2.1⟩
  · exact ⟨_, D3_3.1⟩
  · exact ⟨_, D3_4.1⟩
  · exact ⟨_, D3_6.1⟩
  · exact ⟨_, D3_7.1⟩
  · exact ⟨_, D3_8.1⟩
  · exact ⟨_, D3_9.1⟩
  · exact ⟨_, D4_1.1⟩
  · exact ⟨_, D4_2.1⟩
  · exact ⟨_, D4_3.1⟩
  · exact ⟨_, D4_4.1⟩
  · exact ⟨_, D4_6.1⟩
  · exact ⟨_, D4_7.1⟩
  · exact ⟨_, D4_8.1⟩
  · exact ⟨_, D4_9.1⟩
  · exact ⟨_, D5_1.1⟩
  · exact ⟨_, D5_2.1⟩
  · exact ⟨_, D5_3.1⟩
  · exact ⟨_, D5_4.1⟩
  · exact ⟨_, D5_6.1⟩
  · exact ⟨_, D5_7.1⟩
  · exact ⟨_, D5_8.1⟩
  · exact ⟨_, D5_9.1⟩
  · exact ⟨_, D6_1.1⟩
  · exact ⟨_, D6_2.1⟩
  · exact ⟨_, D6_3.1⟩
  · exact ⟨_, D6_4.1⟩
  · exact D6_6
  · exact ⟨_, D6_7.1⟩
  · exact D6_8
  · exact ⟨_, D6_9.1⟩
theorem m1_14_ok (a u : ℕ) (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hu : u = 5) : ∃ c, checkTree 14 false 360000 87223 (r14 a) a u 1 1 c = true := by
  interval_cases a <;> subst hu
  · exact ⟨_, E1_5.1⟩
  · exact ⟨_, E2_5.1⟩
  · exact ⟨_, E3_5.1⟩
  · exact ⟨_, E4_5.1⟩
  · exact ⟨_, E5_5.1⟩
  · exact ⟨_, E6_5.1⟩
  · exact ⟨_, E7_5.1⟩
  · exact ⟨_, E8_5.1⟩
  · exact ⟨_, E9_5.1⟩
theorem m2_14_ok (a u : ℕ) (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hu : u = 2 ∨ u = 4 ∨ u = 6 ∨ u = 8) : ∃ c, checkTree 14 false 426600 87223 (r14 a) a u 1 1 c = true := by
  interval_cases a <;> rcases hu with rfl | rfl | rfl | rfl
  · exact ⟨_, F1_2.1⟩
  · exact ⟨_, F1_4.1⟩
  · exact ⟨_, F1_6.1⟩
  · exact ⟨_, F1_8.1⟩
  · exact ⟨_, F2_2.1⟩
  · exact ⟨_, F2_4.1⟩
  · exact ⟨_, F2_6.1⟩
  · exact ⟨_, F2_8.1⟩
  · exact ⟨_, F3_2.1⟩
  · exact ⟨_, F3_4.1⟩
  · exact ⟨_, F3_6.1⟩
  · exact ⟨_, F3_8.1⟩
  · exact ⟨_, F4_2.1⟩
  · exact ⟨_, F4_4.1⟩
  · exact ⟨_, F4_6.1⟩
  · exact ⟨_, F4_8.1⟩
  · exact ⟨_, F5_2.1⟩
  · exact ⟨_, F5_4.1⟩
  · exact ⟨_, F5_6.1⟩
  · exact ⟨_, F5_8.1⟩
  · exact ⟨_, F6_2.1⟩
  · exact ⟨_, F6_4.1⟩
  · exact ⟨_, F6_6.1⟩
  · exact ⟨_, F6_8.1⟩
  · exact ⟨_, F7_2.1⟩
  · exact ⟨_, F7_4.1⟩
  · exact ⟨_, F7_6.1⟩
  · exact ⟨_, F7_8.1⟩
  · exact ⟨_, F8_2.1⟩
  · exact ⟨_, F8_4.1⟩
  · exact ⟨_, F8_6.1⟩
  · exact ⟨_, F8_8.1⟩
  · exact ⟨_, F9_2.1⟩
  · exact ⟨_, F9_4.1⟩
  · exact ⟨_, F9_6.1⟩
  · exact ⟨_, F9_8.1⟩
theorem headSum_le_total (m Q : ℕ) : headSum m Q ≤ digitProductSum m := by
  have tot : digitProductSum m = ∑ q ∈ m.divisors, digitProd (m / q) :=
    (Nat.sum_divisorsAntidiagonal fun d _ => (Nat.digits 10 d).prod).symm.trans (Nat.sum_divisorsAntidiagonal' fun d _ => (Nat.digits 10 d).prod)
  rw [tot]; exact sum_le_sum_of_subset (filter_subset ..)
theorem total_eq_headSum {m : ℕ} (hm : m < 10^15) : digitProductSum m = headSum m (10^15) := by
  have tot : digitProductSum m = ∑ q ∈ m.divisors, digitProd (m / q) :=
    (Nat.sum_divisorsAntidiagonal fun d _ => (Nat.digits 10 d).prod).symm.trans (Nat.sum_divisorsAntidiagonal' fun d _ => (Nat.digits 10 d).prod)
  rw [tot, headSum, filter_true_of_mem]
  exact fun q hq => (Nat.divisor_le hq).trans_lt hm
/-- a certificate tree for the leading digit and the last digit of n bounds the whole sum -/
theorem of_trees {K n bud P : ℕ} {sp : Bool} {f : ℕ → ℕ → ℕ → ℕ} (hK : 13 ≤ K) (hn10 : ¬ 10 ∣ n)
    (hge : 10^(K - 1) ≤ n) (hlt : n < 10^K) (hlt4 : sp = true → n < 10^K - 4)
    (hpeel16 : 16 ∣ n → 81000 * headSum (n / 16) (10^15) ≤ P * 9^K)
    (htail : ∀ a c q, 1 ≤ a → a ≤ 9 → c ≤ 5 → q ≤ 9 → a * 10^(K - 1) ≤ n → n < (a + 1) * 10^(K - 1) → MatchesCls n c →
      81000 * tailSum n (qCutoff q) c ≤ f a c q * 9^K)
    (hroot : ∀ a, 1 ≤ a → a ≤ 9 → a * 10^(K - 1) ≤ n → ∃ c, checkTree K sp bud P (f a) a (n % 10) 1 1 c = true) :
    81000 * headSum n (10^15) ≤ bud * 9^K := by
  have hp : 0 < 10^(K - 1) := by positivity
  have hpow : 10^K = 10 * 10^(K - 1) := by conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ']
  have ha1 : 1 ≤ n / 10^(K - 1) := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hge)
  have ha9 : n / 10^(K - 1) ≤ 9 := by
    have : n / 10^(K - 1) < 10 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    omega
  have hlo : n / 10^(K - 1) * 10^(K - 1) ≤ n := Nat.div_mul_le_self n _
  have hhi : n < (n / 10^(K - 1) + 1) * 10^(K - 1) := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  obtain ⟨c, hc⟩ := hroot _ ha1 ha9 hlo
  exact checkTree_sound (le_refl K) hK hn10 hge hlt4 hpeel16 (fun c q hc5 hq hm => htail _ c q ha1 ha9 hc5 hq hlo hhi hm) c
    _ _ 1 1 (by omega) hlo hhi (by simp) hc
theorem low13 {m : ℕ} (hm : m < 10^13) : 81000 * headSum m (10^15) ≤ 87223 * 9^14 := by
  have h := (headSum_le_total m (10^15)).trans (earlier_decade_sum (K := 14) (by decide) (by simpa using hm))
  calc 81000 * headSum m (10^15) ≤ 81000 * (785 * 9^(14 - 3)) := Nat.mul_le_mul_left _ h
    _ ≤ 87223 * 9^14 := by norm_num
theorem not5_div16 {n : ℕ} (h5 : ¬ 5 ∣ n) (h16 : 16 ∣ n) : ¬ 5 ∣ n / 16 := fun h => h5 (h.trans (Nat.div_dvd_of_dvd h16))
theorem peel14 {n : ℕ} (hn : n < 10^14) : 16 ∣ n → 81000 * headSum (n / 16) (10^15) ≤ 87223 * 9^14 :=
  fun _ => low13 (by omega)
theorem tail14 {n : ℕ} : ∀ a c q, 1 ≤ a → a ≤ 9 → c ≤ 5 → q ≤ 9 → a * 10^(14 - 1) ≤ n → n < (a + 1) * 10^(14 - 1) → MatchesCls n c →
    81000 * tailSum n (qCutoff q) c ≤ r14 a c q * 9^14 := fun _ _ _ h1 h2 h3 h4 h5 h6 h7 => r14_ok h1 h2 h3 h4 h5 h6 h7
theorem tail15 {n : ℕ} : ∀ a c q, 1 ≤ a → a ≤ 9 → c ≤ 5 → q ≤ 9 → a * 10^(15 - 1) ≤ n → n < (a + 1) * 10^(15 - 1) → MatchesCls n c →
    81000 * tailSum n (qCutoff q) c ≤ r15 a c q * 9^15 := fun _ _ _ h1 h2 h3 h4 h5 h6 h7 => r15_ok h1 h2 h3 h4 h5 h6 h7
theorem small14 {m : ℕ} (hm : m < 7 * 10^13) (h5 : ¬ 5 ∣ m) : 81000 * headSum m (10^15) ≤ 18000 * 9^15 := by
  have key : 81000 * headSum m (10^15) ≤ 162000 * 9^14 := by
    by_cases h13 : m < 10^13
    · exact (low13 h13).trans (Nat.mul_le_mul_right _ (by decide))
    · refine of_trees (K := 14) (sp := false) (P := 87223) (f := r14) (by decide) (fun h => h5 ((by decide : 5 ∣ 10).trans h))
        (by omega) (by omega) (fun h => by cases h) (peel14 (by omega)) tail14 ?_
      intro a ha1 _ hlo
      exact p14_ok a _ ha1 (by omega) (by omega)
  exact key.trans_eq (by norm_num)
theorem odd14 {m : ℕ} (hm : m < 10^14) (h2 : ¬ 2 ∣ m) (h5 : 5 ∣ m) : 81000 * headSum m (10^15) ≤ 40000 * 9^15 := by
  have key : 81000 * headSum m (10^15) ≤ 360000 * 9^14 := by
    by_cases h13 : m < 10^13
    · exact (low13 h13).trans (Nat.mul_le_mul_right _ (by decide))
    · refine of_trees (K := 14) (sp := false) (P := 87223) (f := r14) (by decide) (fun h => h2 ((by decide : 2 ∣ 10).trans h))
        (by omega) hm (fun h => by cases h) (peel14 hm) tail14 ?_
      intro a ha1 ha9 _
      exact m1_14_ok a _ ha1 ha9 (by omega)
  exact key.trans_eq (by norm_num)
theorem even14 {m : ℕ} (hm : m < 10^14) (h2 : 2 ∣ m) (h5 : ¬ 5 ∣ m) : 81000 * headSum m (10^15) ≤ 47400 * 9^15 := by
  have key : 81000 * headSum m (10^15) ≤ 426600 * 9^14 := by
    by_cases h13 : m < 10^13
    · exact (low13 h13).trans (Nat.mul_le_mul_right _ (by decide))
    · refine of_trees (K := 14) (sp := false) (P := 87223) (f := r14) (by decide) (fun h => h5 ((by decide : 5 ∣ 10).trans h))
        (by omega) hm (fun h => by cases h) (peel14 hm) tail14 ?_
      intro a ha1 ha9 _
      exact m2_14_ok a _ ha1 ha9 (by omega)
  exact key.trans_eq (by norm_num)
theorem peel15 {n : ℕ} (hn : n < 10^15) (h5 : ¬ 5 ∣ n) : 16 ∣ n → 81000 * headSum (n / 16) (10^15) ≤ 18000 * 9^15 :=
  fun h16 => small14 (by omega) (not5_div16 h5 h16)
theorem odd15 {m : ℕ} (hm : m < 5 * 10^14) (h2 : ¬ 2 ∣ m) (h5 : 5 ∣ m) : 81000 * headSum m (10^15) ≤ 40000 * 9^15 := by
  by_cases h14 : m < 10^14
  · exact odd14 h14 h2 h5
  · refine of_trees (K := 15) (sp := false) (P := 18000) (f := r15) (by decide) (fun h => h2 ((by decide : 2 ∣ 10).trans h))
      (by omega) (by omega) (fun h => by cases h) (fun h16 => absurd ((by decide : 2 ∣ 16).trans h16) h2) tail15 ?_
    intro a ha1 _ hlo
    exact m1_15_ok a _ ha1 (by omega) (by omega)
theorem even15 {m : ℕ} (hm : m < 2 * 10^14) (h2 : 2 ∣ m) (h5 : ¬ 5 ∣ m) : 81000 * headSum m (10^15) ≤ 47400 * 9^15 := by
  by_cases h14 : m < 10^14
  · exact even14 h14 h2 h5
  · refine of_trees (K := 15) (sp := false) (P := 18000) (f := r15) (by decide) (fun h => h5 ((by decide : 5 ∣ 10).trans h))
      (by omega) (by omega) (fun h => by cases h) (peel15 (by omega) h5) tail15 ?_
    intro a ha1 _ hlo
    exact m2_15_ok a _ ha1 (by omega) (by omega)
/-- below 10^15 - 4 the digit product sum stays under 94 * 9^13 -/
theorem below15 {m : ℕ} (mp : 0 < m) (hm : m < 10^15 - 4) : digitProductSum m < 94 * 9^13 := by
  by_cases h14 : m < 10^14
  · exact (earlier_decade_sum (K := 15) (by decide) (by simpa using h14)).trans_lt (by norm_num)
  · have key : 81000 * headSum m (10^15) ≤ 93999 * 9^15 := by
      by_cases h10 : 10 ∣ m
      · obtain ⟨m1, m2, _, _, o2, o5, ole, e2, e5, ele, hs⟩ := ten_dvd_headSum (Q := 10^15) mp h10
        have h1 := odd15 (m := m1) (by omega) o2 o5
        have h2 := even15 (m := m2) (by omega) e2 e5
        omega
      · refine of_trees (K := 15) (sp := true) (P := 18000) (f := r15) (by decide) h10 (by omega) (by omega) (fun _ => hm)
          (fun h16 => peel15 (by omega) (fun h5 => h10 (by omega)) h16) tail15 ?_
        intro a ha1 ha9 _
        exact main15_ok a _ ha1 ha9 (by omega) (by omega)
    rw [total_eq_headSum (by omega)]
    norm_num at key ⊢
    omega
/-- the divisors n, n/2, n/4 of n = 10^(t+2)-4 already give 94 * 9^t (stated for a variable t, so that nothing is computed) -/
theorem low_at (t : ℕ) : 94 * 9^t ≤ digitProductSum (10 ^ (t + 2) - 4) := by
  have low := Digit93811.four_split t
  dsimp only at low
  exact (Nat.le_add_left _ _).trans_eq low.symm
theorem record15 : recordAt (10 ^ 15 - 4) := by
  have low := low_at 13
  rw [show 13 + 2 = 15 from rfl] at low
  exact ⟨by norm_num, fun m mp hlt => (below15 mp hlt).trans_le low⟩
end H3Proof
end
end
theorem OMA.solution : OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R2_H4_R1.H3 := H3Proof.record15
