import OMAReductions.R_oeis_a093811_R2_H3_R2
import Mathlib
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a093811.R2.H2.R1.H2.R1.H4.lean
-- Credit: @Pampasgras (the comparison of the three numbers; agent: Claude Code, model claude-opus-5-6)
set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 12000000 in
section

-- Credit: @IbnouT
-- Agent: Codex
-- Model: GPT-6
namespace RecordDigitBound
open Finset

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

theorem head_square_sum {a : ℕ} (ha : 0 < a) (k : ℕ) :
    (∑ t ∈ range (10^k), digitProd (a*10^k+t)^2) = digitProd a^2*285^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, sum_tens]
    calc
      _ = ∑ p ∈ range (10^k), digitProd (a*10^k+p)^2 * 285 := by
        apply sum_congr rfl
        intro p _
        calc
          _ = ∑ d ∈ range 10, digitProd (a*10^k+p)^2 * d^2 := by
            apply sum_congr rfl
            intro d hd
            rw [show a*(10^k*10)+(p*10+d)=(a*10^k+p)*10+d by ring,
              digitProd_append (by positivity) (mem_range.mp hd)]
            ring
          _ = _ := by rw [← mul_sum]; congr 1
      _ = _ := by rw [← sum_mul, ih, pow_succ 285 k, mul_assoc]

end RecordDigitBound
namespace RecordDigitBound
open Finset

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

end RecordDigitBound
namespace RecordDigitBound
open Finset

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

end RecordDigitBound
namespace RecordDigitBound
open Finset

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

end RecordDigitBound
namespace RecordDigitBound
open Finset



def divisorWeight (E p : ℕ) : ℚ≥0 :=
  if p<2^E then (range 9).sup (fun a => ((a+1 : ℕ):ℚ≥0)^E/(p:ℚ≥0)^a) else 1

def divisorConstant (E : ℕ) : ℚ≥0 :=
  ∏ p∈(range 64).filter Nat.Prime,divisorWeight E p

theorem divisor_weight_one (E p : ℕ) : 1≤divisorWeight E p := by
  unfold divisorWeight
  split_ifs
  · simpa using (le_sup (s:=range 9) (f:=fun a => ((a+1 : ℕ):ℚ≥0)^E/(p:ℚ≥0)^a)
      (show 0∈range 9 by decide))
  · rfl

private theorem local_power_step {E a : ℕ} (ex : E=5 ∨ E=6) (large : 8≤a) :
    (a+2)^E≤2*(a+1)^E := by
  have cmp : (a+2)*9≤(a+1)*10 := by omega
  have ratio : (10:ℕ)^E≤2*9^E := by rcases ex with rfl|rfl <;> decide
  have raised:=Nat.pow_le_pow_left cmp E
  rw [mul_pow,mul_pow] at raised
  apply Nat.le_of_mul_le_mul_right (c:=9^E) _ (by positivity)
  calc
    _ ≤ (a+1)^E*10^E := raised
    _ ≤ (a+1)^E*(2*9^E) := Nat.mul_le_mul_left _ ratio
    _ = _ := by ring

theorem divisor_local_power {E p : ℕ} (ex : E=5 ∨ E=6) (prime : p.Prime) (a : ℕ) :
    ((a+1 : ℕ):ℚ≥0)^E≤divisorWeight E p*(p:ℚ≥0)^a := by
  by_cases small : p<2^E
  · have pp : 0 < (p:ℚ≥0) := by exact_mod_cast prime.pos
    induction a using Nat.strong_induction_on with
    | h a ih =>
      by_cases short : a<9
      · have h:=le_sup (s:=range 9) (f:=fun a => ((a+1 : ℕ):ℚ≥0)^E/(p:ℚ≥0)^a) (mem_range.mpr short)
        rw [divisorWeight,if_pos small]
        exact (div_le_iff₀ (pow_pos pp _)).mp h
      · obtain ⟨b,rfl⟩ : ∃ b,a=b+1 := ⟨a-1,by omega⟩
        have step : ((b+2 : ℕ):ℚ≥0)^E ≤ 2*((b+1 : ℕ):ℚ≥0)^E := by
          exact_mod_cast local_power_step ex (by omega : 8≤b)
        have p2 : (2:ℚ≥0)≤p := by exact_mod_cast prime.two_le
        calc
          _ ≤ 2*(((b+1 : ℕ):ℚ≥0)^E) := step
          _ ≤ (p:ℚ≥0)*(divisorWeight E p*(p:ℚ≥0)^b) :=
            mul_le_mul' p2 (ih b (Nat.lt_succ_self _))
          _ = _ := by rw [pow_succ]; ring
  · rw [divisorWeight,if_neg small,one_mul]
    exact_mod_cast (show (a+1)^E≤p^a from calc
      _ ≤ (2^a)^E := Nat.pow_le_pow_left a.lt_two_pow_self E
      _ = (2^E)^a := by rw [←pow_mul,←pow_mul,Nat.mul_comm a E]
      _ ≤ _ := Nat.pow_le_pow_left (by omega) a)

theorem divisor_count_power {E n : ℕ} (ex : E=5 ∨ E=6) (np : 0<n) :
    (n.divisors.card:ℚ≥0)^E≤divisorConstant E*n := by
  let S:=n.primeFactors
  have cut : 2^E≤64 := by rcases ex with rfl|rfl <;> decide
  have prune : (∏ p∈S,divisorWeight E p)=∏ p∈S with p<64,divisorWeight E p := by
    rw [prod_filter]
    exact prod_congr rfl (fun p _ => by
      split_ifs with h
      · rfl
      · rw [divisorWeight,if_neg (by omega)])
  have sub : S.filter (fun p => p<64)⊆(range 64).filter Nat.Prime := by
    intro p hp
    obtain ⟨d,lt⟩:=mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr lt,Nat.prime_of_mem_primeFactors d⟩
  have weights : (∏ p∈S,divisorWeight E p)≤divisorConstant E := by
    rw [prune]; exact prod_le_prod_of_subset_of_one_le' sub (fun p _ _ => divisor_weight_one E p)
  have factors : (∏ p∈S,(p:ℚ≥0)^(n.factorization p))=n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization np.ne').symm
  rw [Nat.card_divisors np.ne',Nat.cast_prod,←prod_pow]
  calc
    _ ≤ ∏ p∈S, divisorWeight E p*(p:ℚ≥0)^(n.factorization p) :=
      prod_le_prod' (fun p hp => divisor_local_power ex (Nat.prime_of_mem_primeFactors hp) _)
    _ = (∏ p∈S,divisorWeight E p)*n := by rw [prod_mul_distrib,factors]
    _ ≤ _ := mul_le_mul_of_nonneg_right weights (by positivity)

theorem finite_divisor_cap {E N T n : ℕ} (ex : E=5 ∨ E=6) (np : 0<n) (hi : n<10^N)
    (cert : divisorConstant E*(10:ℚ≥0)^N < ((T+1:ℕ):ℚ≥0)^E) : n.divisors.card≤T := by
  have bound:=divisor_count_power ex np
  have nh : (n:ℚ≥0)≤(10:ℚ≥0)^N := by exact_mod_cast hi.le
  have upper:=bound.trans (mul_le_mul_of_nonneg_left nh (by positivity))
  by_contra! counter
  have few : ((T+1:ℕ):ℚ≥0)≤n.divisors.card := by exact_mod_cast counter
  exact (upper.trans_lt cert).not_ge (pow_le_pow_left₀ (by positivity) few E)

theorem finite_cofactor_tail {E N T n K J rate : ℕ} (ex : E=5 ∨ E=6) (np : 0<n)
    (size : n<10^K) (room : J≤K) (bound : K≤N)
    (cert : divisorConstant E*(10:ℚ≥0)^N < ((T+1:ℕ):ℚ≥0)^E)
    (budget : 1000*T<rate*9^J) :
    1000*(∑ q∈n.divisors with 10^J≤q,digitProd (n/q)) < rate*9^K := by
  have cap:=finite_divisor_cap ex np (size.trans_le (Nat.pow_le_pow_right (by decide) bound)) cert
  let B:=n.divisors.filter (fun q => 10^J≤q)
  have each (q : ℕ) (hq : q∈B) : digitProd (n/q)≤9^(K-J) := by
    have qlo := (mem_filter.mp hq).2
    have qp : 0<q := (by positivity : 0<(10:ℕ)^J).trans_le qlo
    have eq : K-J+J=K := Nat.sub_add_cancel room
    have d : n/q<10^(K-J) := (Nat.div_lt_iff_lt_mul qp).mpr (size.trans_le (calc
      10^K = 10^(K-J)*10^J := by rw [←pow_add,eq]
      _ ≤ _ := Nat.mul_le_mul_left _ qlo))
    simpa only [Nat.div_eq_of_lt d,show digitProd 0=1 by decide,one_mul] using digitProd_suffix_bound (n/q) (K-J)
  have count : B.card≤T := (card_le_card (filter_subset ..)).trans cap
  have total : (∑ q∈B,digitProd (n/q))≤T*9^(K-J) := by
    calc
      _ ≤ ∑ _q∈B, (9:ℕ)^(K-J) := sum_le_sum each
      _ = B.card*9^(K-J) := by rw [sum_const,nsmul_eq_mul]; rfl
      _ ≤ _ := Nat.mul_le_mul_right _ count
  have last:=Nat.mul_lt_mul_of_pos_right budget (by positivity : 0<(9:ℕ)^(K-J))
  change 1000*(∑ q∈B,digitProd (n/q))<_
  calc
    _ ≤ 1000*(T*9^(K-J)) := Nat.mul_le_mul_left _ total
    _ = (1000*T)*9^(K-J) := (Nat.mul_assoc ..).symm
    _ < (rate*9^J)*9^(K-J) := last
    _ = _ := by rw [Nat.mul_assoc,←pow_add,Nat.add_sub_of_le room]


theorem tail_up_to_seventeen {n K : ℕ} (np : 0<n) (size : n<10^K) (lo : 7≤K) (hi : K≤17) :
    1000*(∑ q∈n.divisors with 10^7≤q,digitProd (n/q))<16*9^K :=
  finite_cofactor_tail (T:=76527) (E:=5) (Or.inl rfl) np size lo hi (by decide +kernel) (by decide)

end RecordDigitBound
namespace RecordDigitBound
open Finset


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


def halfSquareWeight (a c : ℕ) : ℕ :=
  if halfLeft a c < halfRight a c then ∑ r∈halfRange a c,(digitProd r)^2 else 0



theorem half_square_prefix {n a h j c s w : ℕ} {B : Finset ℕ} (np : 0<n)
    (a0 : 0<a) (a10 : a<10) (c3 : c<3) (width : j=w+1) (shape : h=2*j+c+s)
    (nlo : a*10^h≤n) (nhi : n<(a+1)*10^h) (hd : ∀ q∈B,q∣n) :
    (∑ q∈halfMembers B a j c,(digitProd (n/q/10^s))^2) ≤ 285^w*halfSquareWeight a c := by
  let S:=halfMembers B a j c
  obtain ⟨lp,order,edge,pos⟩:=table_cell ⟨a,a10⟩ a0 ⟨c,c3⟩
  have spec {q : ℕ} (hq : q∈S) := (mem_filter.mp hq : q∈B ∧ _)
  by_cases use : halfLeft a c<halfRight a c
  · have inj : Set.InjOn (fun q => n/q/10^s) ↑S := by
      apply ordinary_inj np (fun _ hq => hd _ (spec hq).1)
      intro q hq
      exact half_spacing shape nlo (spec hq).2.2.le edge
    have wherePrefix (q : ℕ) (hq : q∈S) : n/q/10^s/10^w∈halfRange a c := by
      rw [Nat.div_div_eq_div_mul (n/q),←pow_add]
      exact half_prefix (hd _ (spec hq).1) lp (lp.trans_le order) (by omega)
        nlo nhi (spec hq).2.1 (spec hq).2.2.le
    have blocks:=sum_prefix_blocks w inj wherePrefix (fun d => (digitProd d:ℝ)^2)
      (fun _ => sq_nonneg _)
    have each (r : ℕ) (hr : r∈halfRange a c) :
        (∑ z∈range (10^w),(digitProd (r*10^w+z):ℝ)^2)=285^w*(digitProd r:ℝ)^2 := by
      rw [mul_comm (285^w:ℝ) _]
      exact_mod_cast head_square_sum (pos.trans_le (mem_Icc.mp hr).1) w
    rw [sum_congr rfl each,←mul_sum] at blocks
    rw [halfSquareWeight,if_pos use]
    exact_mod_cast blocks
  · have empty : S=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      have h:=spec hq
      exact (not_lt_of_ge (Nat.mul_le_mul_right (10^j) (not_lt.mp use))) (h.2.1.trans_lt h.2.2)
    change (∑ q∈S,_)≤_
    simp [empty]


theorem half_square_budget : ∀ a : Fin 10, 0<a.val →
    81^2*halfSquareWeight a 0 + 81*halfSquareWeight a 1 + halfSquareWeight a 2 ≤
      4*285*81^3 := by decide +kernel

end RecordDigitBound
namespace RecordDigitBound
open Finset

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


end RecordDigitBound
namespace DivisorDigitSuffix
open Finset OMA.S_oeis_a093811

def dp (n : ℕ) := (Nat.digits 10 n).prod

theorem dp_step {n : ℕ} (h : 0 < n) : dp n = n%10 * dp (n/10) := by
  simp only [dp, Nat.digits_def' (by decide : 1 < 10) h, List.prod_cons]

end DivisorDigitSuffix
namespace DivisorDigitSuffix
open Finset OMA.S_oeis_a093811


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

end DivisorDigitSuffix
namespace RecordDigitBound
open Finset DivisorDigitSuffix



def excessTree (h : ℕ) : ℕ → ℕ → ℕ
  | 0,p => fastDigit 16 p-h
  | m+1,p =>
    if fastDigit 16 p*9^(m+1)≤h then 0
    else ∑ d∈range 10,excessTree h m (10*p+d)

private theorem rectangle_sum (f : ℕ→ℕ) (b w : ℕ) :
    (∑ i∈range (b*w),f i)=∑ u∈range b,∑ i∈range w,f (u*w+i) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem excess_tree_exact (h m p : ℕ) :
    excessTree h m p = ∑ i∈range (10^m),(digitProd (p*10^m+i)-h) := by
  induction m generalizing p with
  | zero => simp [excessTree,fastDigit_eq,digitProd,dp]
  | succ m ih =>
    rw [excessTree]
    split_ifs with small
    · symm
      apply sum_eq_zero
      intro i hi
      have lt:=mem_range.mp hi
      have head : (p*10^(m+1)+i)/10^(m+1)=p := by
        rw [Nat.mul_comm p (10^(m+1)),Nat.mul_add_div (by positivity : 0<(10:ℕ)^(m+1)),Nat.div_eq_of_lt lt,Nat.add_zero]
      have bound:=digitProd_suffix_bound (p*10^(m+1)+i) (m+1)
      rw [head] at bound
      rw [fastDigit_eq] at small
      exact Nat.sub_eq_zero_of_le (bound.trans small)
    · conv_rhs => rw [show (10:ℕ)^(m+1)=10*10^m by ring,
          rectangle_sum (fun i => digitProd (p*(10*10^m)+i)-h) 10 (10^m)]
      apply sum_congr rfl
      intro d _
      rw [ih]
      apply sum_congr rfl
      intro i _
      rw [show (10*p+d)*10^m+i=p*(10*10^m)+(d*10^m+i) by ring]



end RecordDigitBound
namespace RecordDigitBound
open Finset DivisorDigitSuffix


def productExcess (h : ℕ) : ℕ → ℕ → ℕ
  | 0,z => z-h
  | m+1,z => if z*9^(m+1)≤h then 0 else ∑ d∈range 10,productExcess h m (d*z)

def totalExcess (h : ℕ) : ℕ→ℕ
  | 0 => 1-h
  | m+1 => totalExcess h m+∑ i∈range 9,productExcess h m (i+1)

theorem product_excess_exact (h m p : ℕ) (pos : 0<p) :
    excessTree h m p=productExcess h m (digitProd p) := by
  induction m generalizing p with
  | zero => simp [excessTree,productExcess,fastDigit_eq,digitProd,dp]
  | succ m ih =>
    rw [excessTree,productExcess,fastDigit_eq]
    change (if digitProd p*9^(m+1)≤h then _ else _) = _
    split_ifs
    · rfl
    · apply sum_congr rfl
      intro d hd
      rw [ih _ (by omega),Nat.mul_comm 10 p,digitProd_append pos (mem_range.mp hd)]

theorem total_excess_exact (h m : ℕ) : totalExcess h m=excessTree h m 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [totalExcess,ih]
    conv_rhs => rw [excess_tree_exact]
    rw [show (10:ℕ)^(m+1)=10*10^m by ring]
    simp only [Nat.zero_mul,Nat.zero_add]
    have rect (b : ℕ) :
        (∑ i∈range (b*10^m),(digitProd i-h))=∑ q∈range b,∑ i∈range (10^m),(digitProd (q*10^m+i)-h) := by
      induction b with
      | zero => simp
      | succ b hb => rw [Nat.succ_mul,sum_range_add,hb,sum_range_succ]
    rw [rect,sum_range_succ' _ 9]
    rw [Nat.add_comm (excessTree h m 0) _]
    apply congrArg₂ Nat.add
    · apply sum_congr rfl
      intro i hi
      have pos : 0 < i+1 := by omega
      have lt : i+1 < 10 := by have := mem_range.mp hi; omega
      have digit : digitProd (i+1)=i+1 := by
        change dp (i+1)=i+1
        rw [dp_step pos,Nat.mod_eq_of_lt lt,Nat.div_eq_of_lt lt]
        simp [dp]
      calc
        productExcess h m (i+1) = productExcess h m (digitProd (i+1)) := congrArg _ digit.symm
        _ = excessTree h m (i+1) := (product_excess_exact h m (i+1) pos).symm
        _ = _ := excess_tree_exact h m (i+1)
    · exact excess_tree_exact h m 0

end RecordDigitBound
namespace RecordDigitBound.GroupedExcess
open Finset


def word (b h : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z-h
  | n+1, z => if z*b^(n+1)≤h then 0 else ∑ d∈range (b+1), word b h n (d*z)

theorem small {b h n z : ℕ} (cap : z*b^n≤h) : word b h n z=0 := by
  cases n with
  | zero => simpa [word] using Nat.sub_eq_zero_of_le (by simpa using cap : z≤h)
  | succ n => simp [word,cap]

theorem step (b h n z : ℕ) :
    word b h (n+1) z=∑ d∈range (b+1),word b h n (d*z) := by
  rw [word]
  split
  · rename_i cap
    symm
    apply sum_eq_zero
    intro d hd
    apply small
    have le : d≤b := by simpa using mem_range.mp hd
    calc
      d*z*b^n ≤ b*z*b^n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le)
      _ = z*b^(n+1) := by rw [pow_succ]; ring
      _ ≤ h := cap
  · rfl


def grouped (h n z : ℕ) :=
  ∑ k∈range (n+1), n.choose k * word 8 h k (z*9^(n-k))

theorem words (h n z : ℕ) : grouped h n z=word 9 h n z := by
  induction n generalizing z with
  | zero => simp [grouped,word]
  | succ n ih =>
    rw [step,show 9+1=10 by decide, sum_range_succ, ←ih (9*z)]
    have rest : (∑ d∈range 9,word 9 h n (d*z))=∑ d∈range 9,grouped h n (d*z) :=
      sum_congr rfl fun d _ => (ih (d*z)).symm
    rw [rest]
    unfold grouped
    have pascal := Finset.sum_choose_succ_mul (fun k m => word 8 h k (z*9^m)) n
    simp only [Nat.cast_id] at pascal
    rw [pascal,add_comm]
    apply congrArg₂ Nat.add
    · rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [step, mul_sum]
      apply sum_congr rfl
      intro d _
      rw [Nat.mul_assoc]
    · apply sum_congr rfl
      intro k hk
      have le : k≤n := by simpa using mem_range.mp hk
      rw [show n+1-k=(n-k)+1 by omega,pow_succ]
      ring_nf

theorem digit_words (h n z : ℕ) : word 9 h n z=productExcess h n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [word,productExcess,ih]

def total (h : ℕ) : ℕ→ℕ
  | 0 => 1-h
  | m+1 => total h m + ∑ i∈range 9,grouped h m (i+1)

theorem total_exact (h m : ℕ) : total h m=totalExcess h m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [total,totalExcess,ih,words,digit_words]

end RecordDigitBound.GroupedExcess
namespace RecordDigitBound


def lowProduct : ℕ → ℕ → ℕ
  | 0, _ => 1
  | w+1, n => n%10 * lowProduct w (n/10)

private theorem digit_step {n : ℕ} (hn : 0<n) : digitProd n=n%10*digitProd (n/10) := by
  unfold digitProd
  rw [Nat.digits_def' (by decide : 1<10) hn,List.prod_cons]

theorem split_low_product (w n : ℕ) (long : 10^w≤n+1) :
    digitProd n=lowProduct w n*digitProd (n/10^w) := by
  induction w generalizing n with
  | zero => simp [lowProduct]
  | succ w ih =>
    have p : 0<(10:ℕ)^w := by positivity
    rw [pow_succ] at long
    rw [digit_step (show 0<n by omega),lowProduct,ih (n/10) (by omega),Nat.div_div_eq_div_mul,
      pow_succ' 10 w,mul_assoc]



theorem prefix_low_bound (n k w : ℕ) (room : w≤k) (long : 10^w≤n+1) :
    digitProd n≤digitProd (n/10^k)*9^(k-w)*lowProduct w n := by
  rw [split_low_product w n long]
  have h := digitProd_suffix_bound (n/10^w) (k-w)
  rw [Nat.div_div_eq_div_mul,← pow_add,Nat.add_sub_of_le room] at h
  simpa only [mul_comm (lowProduct w n)] using Nat.mul_le_mul_left (lowProduct w n) h

end RecordDigitBound
namespace RecordDigitBound
open Finset

theorem digit_rectangle (f : ℕ→ℕ) (width count : ℕ) :
    (∑ z∈range (count*width),f z)=∑ z∈range width,∑ d∈range count,f (d*width+z) := by
  rw [sum_comm]
  induction count with
  | zero => simp
  | succ count ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem high_low_product (w d z : ℕ) (hz : z<10^w) :
    lowProduct (w+1) (d*10^w+z)=(d%10)*lowProduct w z := by
  induction w generalizing z with
  | zero =>
    have : z=0 := by simpa using hz
    simp [this,lowProduct]
  | succ w ih =>
    have pos : 0<(10:ℕ)^w := by positivity
    rw [pow_succ] at hz ⊢
    rw [←Nat.mul_assoc]
    change (d*10^w*10+z)%10 * lowProduct (w+1) ((d*10^w*10+z)/10)=
      d%10*(z%10*lowProduct w (z/10))
    rw [show (d*10^w*10+z)%10=z%10 by omega,
        show (d*10^w*10+z)/10=d*10^w+z/10 by omega,ih _ (by omega)]
    ring

def suffixSquareMass (p w : ℕ) :=
  ∑ z∈range (10^w),if p^w∣z then (lowProduct w z)^2 else 0

def squareDigitClass (p k u : ℕ) :=
  ∑ d∈range 10,if (d*k+u)%p=0 then d^2 else 0

private theorem digit_classes_two : ∀ i : Fin 2, 0 < i.val → ∀ u : Fin 2,
    squareDigitClass 2 i u≤165 := by decide +kernel
private theorem digit_classes_five : ∀ i : Fin 5, 0 < i.val → ∀ u : Fin 5,
    squareDigitClass 5 i u≤97 := by decide +kernel

private theorem square_fiber {p q w z : ℕ} (size : z<10^w)
    (decimal : p*q=10) (pos : 0<p) (bound : ∀ u : ℕ, squareDigitClass p (q^w%p) (u%p)≤M) :
    (∑ d∈range 10,if p^(w+1)∣d*10^w+z then (lowProduct (w+1) (d*10^w+z))^2 else 0) ≤
      M*(if p^w∣z then (lowProduct w z)^2 else 0) := by
  have pow : (10:ℕ)^w=p^w*q^w := by rw [←decimal,mul_pow]
  have pp : 0<p^w := by positivity
  have div (d : ℕ) : p^w∣d*10^w := by rw [pow]; exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  by_cases hz : p^w∣z
  · let u:=z/p^w
    have ze : z=p^w*u := (Nat.mul_div_cancel' hz).symm
    have good (d : ℕ) : p^(w+1)∣d*10^w+z ↔ (d*(q^w%p)+u%p)%p=0 := by
      have eq : d*10^w+z=p^w*(d*q^w+u) := by rw [pow]; calc
              _ = d*(p^w*q^w)+p^w*u := congrArg _ ze
              _ = _ := by ring
      rw [eq,pow_succ,Nat.mul_dvd_mul_iff_left pp,Nat.dvd_iff_mod_eq_zero]
      have h : d*q^w+u ≡ d*(q^w%p)+u%p [MOD p] :=
        ((Nat.mod_modEq _ _).symm.mul_left d).add (Nat.mod_modEq _ _).symm
      rw [show (d*q^w+u)%p=(d*(q^w%p)+u%p)%p from h]
    rw [if_pos hz]
    calc
      _ = squareDigitClass p (q^w%p) (u%p)*(lowProduct w z)^2 := by
        unfold squareDigitClass
        rw [sum_mul]
        apply sum_congr rfl
        intro d hd
        simp only [good,high_low_product _ _ _ size,Nat.mod_eq_of_lt (mem_range.mp hd),mul_pow]
        split_ifs <;> simp
      _ ≤ _ := Nat.mul_le_mul_right _ (bound u)
  · rw [if_neg hz,mul_zero]
    apply le_of_eq
    apply sum_eq_zero
    intro d _
    apply if_neg
    intro h
    exact hz ((Nat.dvd_add_iff_right (div d)).mpr ((pow_dvd_pow p (by omega : w≤w+1)).trans h))

theorem square_mass_step {p q M w : ℕ} (decimal : p*q=10) (pos : 0<p)
    (bound : ∀ u : ℕ, squareDigitClass p (q^w%p) (u%p)≤M) :
    suffixSquareMass p (w+1)≤M*suffixSquareMass p w := by
  unfold suffixSquareMass
  rw [pow_succ' 10,digit_rectangle,mul_sum]
  exact sum_le_sum (fun z hz => square_fiber (mem_range.mp hz) decimal pos bound)

theorem square_mass_two (w : ℕ) : suffixSquareMass 2 (w+1) ≤ 165*suffixSquareMass 2 w := by
  apply square_mass_step (q:=5) (by decide) (by decide)
  intro u
  have pos : 0<5^w%2 := Nat.pos_of_ne_zero (fun h => (by decide : ¬2∣5)
    (Nat.prime_two.dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr h)))
  exact digit_classes_two ⟨_,Nat.mod_lt _ (by decide)⟩ pos ⟨_,Nat.mod_lt _ (by decide)⟩

theorem square_mass_five (w : ℕ) : suffixSquareMass 5 (w+1) ≤ 97*suffixSquareMass 5 w := by
  apply square_mass_step (q:=2) (by decide) (by decide)
  intro u
  have pos : 0<2^w%5 := Nat.pos_of_ne_zero (fun h => (by decide : ¬5∣2)
    ((by decide : Nat.Prime 5).dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr h)))
  exact digit_classes_five ⟨_,Nat.mod_lt _ (by decide)⟩ pos ⟨_,Nat.mod_lt _ (by decide)⟩

end RecordDigitBound
namespace RecordDigitBound
open Finset

def restrictedSquares (p a W : ℕ) :=
  ∑ z∈range (10^W),if p^a∣z then (lowProduct W z)^2 else 0

theorem restricted_lift {p a W : ℕ} (ten : p∣10) (width : a≤W) :
    restrictedSquares p a (W+1)=285*restrictedSquares p a W := by
  unfold restrictedSquares
  rw [pow_succ' 10,digit_rectangle,mul_sum]
  apply sum_congr rfl
  intro z hz
  have div : p^a∣10^W := (pow_dvd_pow p width).trans (pow_dvd_pow_of_dvd ten _)
  have test (d : ℕ) : p^a∣d*10^W+z ↔ p^a∣z :=
    (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right div _)).symm
  have sumSquares : (∑ d∈range 10,d^2)=285 := by decide
  by_cases yes : p^a∣z
  · rw [if_pos yes,←sumSquares,sum_mul]
    apply sum_congr rfl
    intro d hd
    rw [if_pos ((test d).mpr yes),high_low_product _ _ _ (mem_range.mp hz),
      Nat.mod_eq_of_lt (mem_range.mp hd),mul_pow]
  · simp only [if_neg yes,mul_zero]
    exact sum_eq_zero (fun d _ => if_neg (fun h => yes ((test d).mp h)))

theorem restricted_squares_eq (p a b : ℕ) (ten : p∣10) :
    restrictedSquares p a (a+b)=285^b*suffixSquareMass p a := by
  induction b with
  | zero => simp [restrictedSquares,suffixSquareMass]
  | succ b ih =>
    rw [Nat.add_succ,restricted_lift ten (by omega),ih,pow_succ']
    ring

def squareCap (p w : ℕ) : ℕ :=
  if w≤4 then suffixSquareMass p w
  else (if p=2 then 165 else 97)^(w-4)*suffixSquareMass p 4

theorem square_cap_valid {p w : ℕ} (pr : p=2 ∨ p=5) : suffixSquareMass p w ≤ squareCap p w := by
  induction w with
  | zero => simp [squareCap]
  | succ w ih =>
    by_cases small : w+1≤4
    · simp [squareCap,small]
    have step : suffixSquareMass p (w+1)≤(if p=2 then 165 else 97)*suffixSquareMass p w := by
      rcases pr with rfl | rfl
      · exact square_mass_two w
      · exact square_mass_five w
    refine step.trans (Nat.mul_le_mul_left _ ih |>.trans ?_)
    conv_rhs => unfold squareCap
    rw [if_neg small]
    by_cases edge : w=4
    · subst w; simp [squareCap]
    · rw [squareCap,if_neg (show ¬w≤4 by omega),show w+1-4=(w-4)+1 by omega,pow_succ',Nat.mul_assoc]

def primeSquareEnvelope (p W : ℕ) :=
  ∑ a∈Icc 1 W,p^a*285^(W-a)*squareCap p a

def primeDivWeight (p W z : ℕ) :=
  ∑ a∈Icc 1 W,if p^a∣z then p^a else 0

theorem weighted_prime_squares {p W : ℕ} (pr : p=2 ∨ p=5) :
    (∑ z∈range (10^W),primeDivWeight p W z*(lowProduct W z)^2)≤primeSquareEnvelope p W := by
  have ten : p∣10 := pr.elim (fun h => h ▸ by decide) (fun h => h ▸ by decide)
  simp only [primeDivWeight,sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro a ha
  have width:=(mem_Icc.mp ha).2
  calc
    _ = p^a*restrictedSquares p a W := by
      unfold restrictedSquares
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      split_ifs <;> simp
    _ = p^a*285^(W-a)*suffixSquareMass p a := by
      have eq:=restricted_squares_eq p a (W-a) ten
      rw [Nat.add_sub_of_le width] at eq
      rw [eq,Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (square_cap_valid pr)

private theorem gcd_prime_contribution {g p W z : ℕ} (pp : Nat.Prime p)
    (hz : g∣z) (div : g∣p^W) : g≤1+primeDivWeight p W z := by
  obtain ⟨a,ha,rfl⟩:=(Nat.dvd_prime_pow pp).mp div
  cases a with
  | zero => simp
  | succ a =>
    have h:=Finset.single_le_sum (f:=fun j => if p^j∣z then p^j else 0)
      (fun j _ => Nat.zero_le _) (show a+1∈Icc 1 W from mem_Icc.mpr ⟨by omega,ha⟩)
    rw [if_pos hz] at h
    unfold primeDivWeight
    omega

theorem gcd_low_weight {W z : ℕ} (noTen : ¬10∣z) :
    (10^W).gcd z ≤ 1+primeDivWeight 2 W z+primeDivWeight 5 W z := by
  let g:=(10^W).gcd z
  have hz : g∣z := Nat.gcd_dvd_right ..
  have both : g∣2^W*5^W := by rw [←mul_pow]; exact Nat.gcd_dvd_left ..
  by_cases five : 5∣z
  · have odd : ¬2∣g := fun h => noTen (by have := h.trans hz; omega)
    have cop : g.Coprime (2^W) := ((Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm).pow_right W
    have h:=gcd_prime_contribution (by decide : Nat.Prime 5) hz (cop.dvd_of_dvd_mul_left both)
    change g≤_; omega
  · have cop : g.Coprime (5^W) :=
      (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (fun h => five (h.trans hz))).symm).pow_right W
    have h:=gcd_prime_contribution Nat.prime_two hz (cop.dvd_of_dvd_mul_right both)
    change g≤_; omega

theorem all_low_squares (W : ℕ) :
    (∑ z∈range (10^W),(lowProduct W z)^2)=285^W := by
  have h:=restricted_squares_eq 1 0 W (one_dvd 10)
  simpa [restrictedSquares,suffixSquareMass,lowProduct] using h

def gcdSquareMass (W : ℕ) := ∑ z∈range (10^W),(10^W).gcd z*(lowProduct W z)^2

theorem gcd_mass_estimate (W : ℕ) (pos : 0<W) :
    gcdSquareMass W ≤ 285^W+primeSquareEnvelope 2 W+primeSquareEnvelope 5 W := by
  calc
    _ ≤ ∑ z∈range (10^W),(1+primeDivWeight 2 W z+primeDivWeight 5 W z)*(lowProduct W z)^2 := by
      apply sum_le_sum
      intro z _
      by_cases zero : 10∣z
      · obtain ⟨w,rfl⟩ : ∃ w,W=w+1 := ⟨W-1,by omega⟩
        simp [lowProduct,Nat.mod_eq_zero_of_dvd zero]
      · exact Nat.mul_le_mul_right _ (gcd_low_weight zero)
    _ ≤ _ := by
      simp only [add_mul,one_mul,sum_add_distrib,all_low_squares]
      have h2:=weighted_prime_squares (W:=W) (p:=2) (Or.inl rfl)
      have h5:=weighted_prime_squares (W:=W) (p:=5) (Or.inr rfl)
      omega

end RecordDigitBound
namespace RecordDigitBound
open Finset

theorem low_product_residue (w z : ℕ) : lowProduct w (z%10^w)=lowProduct w z := by
  induction w generalizing z with
  | zero => rfl
  | succ w ih =>
    simp only [lowProduct,pow_succ' 10,Nat.mod_mul_right_div_self,ih,Nat.mod_mod_of_dvd _ (dvd_mul_right ..)]

theorem cofactor_fiber_card {n M : ℕ} {B : Finset ℕ} (pos : 0<M)
    (hd : ∀ q∈B,q∣n) (below : ∀ q∈B,q<M) (y : ℕ) :
    (B.filter (fun q => n/q%M=y)).card≤M.gcd y := by
  let g:=M.gcd y
  let m:=M/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ pos
  have factor : m*g=M := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have mp : 0 < m := Nat.div_pos (Nat.le_of_dvd pos (Nat.gcd_dvd_left ..)) gp
  let S:=B.filter (fun q => n/q%M=y)
  have spec {q : ℕ} (hq : q∈S) := (mem_filter.mp hq : q∈B ∧ n/q%M=y)
  have congr {q : ℕ} (hq : q∈S) : q*y ≡ n [MOD M] := by
    have equal : y ≡ n/q [MOD M] := (spec hq).2 ▸ Nat.mod_modEq _ _
    simpa [Nat.mul_div_cancel' (hd q (spec hq).1)] using equal.mul_left q
  have count : S.card≤(range g).card := by
    apply card_le_card_of_injOn (fun q => q/m)
    · intro q hq
      apply mem_range.mpr
      exact (Nat.div_lt_iff_lt_mul mp).mpr (by rw [Nat.mul_comm g m,factor]; exact below q (spec hq).1)
    · intro q hq r hr same
      have h : q%m=r%m := Nat.ModEq.cancel_right_div_gcd pos ((congr hq).trans (congr hr).symm)
      change q/m=r/m at same
      rw [←Nat.div_add_mod' q m,←Nat.div_add_mod' r m,h,same]
  simpa [S,g] using count

theorem band_low_squares {n W : ℕ} {B : Finset ℕ}
    (hd : ∀ q∈B,q∣n) (below : ∀ q∈B,q<10^W) :
    (∑ q∈B,(lowProduct W (n/q))^2)≤gcdSquareMass W := by
  let M:=10^W
  have pos : 0<M := by dsimp [M]; positivity
  calc
    _ = ∑ q∈B,∑ y∈range M,if n/q%M=y then (lowProduct W y)^2 else 0 := by
      apply sum_congr rfl
      intro q _
      simp [mem_range.mpr (Nat.mod_lt (n/q) pos),M,low_product_residue]
    _ = ∑ y∈range M,∑ q∈B,if n/q%M=y then (lowProduct W y)^2 else 0 := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro y _
      rw [←sum_filter]
      simpa using Nat.mul_le_mul_right ((lowProduct W y)^2) (cofactor_fiber_card pos hd below y)

end RecordDigitBound
namespace RecordDigitBound
open Finset

def halfClass (a j q : ℕ) :=
  if 2*q<halfRight a 0*10^j then 0 else if 2*q<halfRight a 1*10^j then 1 else 2

private theorem right_order : ∀ a : Fin 10, halfRight a 0≤halfRight a 1 := by decide +kernel

theorem half_class_of_mem {a j c q : ℕ} {B : Finset ℕ} (a10 : a<10) (c3 : c<3)
    (hq : q∈halfMembers B a j c) : halfClass a j q=c := by
  have h:=(mem_filter.mp hq : q∈B ∧ _).2
  interval_cases c
  · simp [halfClass,h.2]
  · have prev : halfRight a 0*10^j≤2*q := h.1
    simp [halfClass,not_lt.mpr prev,h.2]
  · have prev : halfRight a 1*10^j≤2*q := h.1
    have first := (Nat.mul_le_mul_right (10^j) (right_order ⟨a,a10⟩)).trans prev
    simp [halfClass,not_lt.mpr first,not_lt.mpr prev]

def bandHigh (a j r n q : ℕ) :=
  let c:=halfClass a j q
  9^(2-c)*digitProd (n/q/10^(j+1+r+(2-c)))

theorem band_high_squares {n a h j r : ℕ} {B : Finset ℕ} (np : 0<n) (a0 : 0<a)
    (a10 : a<10) (jp : 0<j) (shape : h=3*j+3+r)
    (nlo : a*10^h≤n) (nhi : n<(a+1)*10^h) (hd : ∀ q∈B,q∣n)
    (band : ∀ q∈B,10^j≤q ∧ q<10^(j+1)) :
    (∑ q∈B,(bandHigh a j r n q)^2) ≤ 4*285^j*81^3 := by
  have cell (c : ℕ) (c3 : c<3) :
      (∑ q∈halfMembers B a j c,(bandHigh a j r n q)^2)≤
        81^(2-c)*285^(j-1)*halfSquareWeight a c := by
    let s:=j+1+r+(2-c)
    have b:=half_square_prefix (j:=j) (h:=h) (s:=s) (w:=j-1) np a0 a10 c3 (by omega)
      (by dsimp [s]; omega) nlo nhi hd
    calc
      _ = 81^(2-c)*∑ q∈halfMembers B a j c,(digitProd (n/q/10^s))^2 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro q hq
        simp only [bandHigh,half_class_of_mem a10 c3 hq,mul_pow]
        rw [←pow_mul, Nat.mul_comm (2-c) 2,pow_mul]; rfl
      _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ b
  have a1:=cell 0 (by decide)
  have a2:=cell 1 (by decide)
  have a3:=cell 2 (by decide)
  rw [half_members_split a0 a10 band]
  have total:=Nat.mul_le_mul_left (285^(j-1)) (half_square_budget ⟨a,a10⟩ a0)
  rw [show (285:ℕ)^j=285^(j-1)*285 by conv_lhs => rw [show j=j-1+1 by omega,pow_succ]]
  norm_num1 at a1 a2 a3 total ⊢
  nlinarith only [a1,a2,a3,total]


end RecordDigitBound
namespace RecordDigitBound
open Finset

def recordTail (n j : ℕ) := ∑ q∈n.divisors with 10^j≤q,digitProd (n/q)
def recordBandSet (n j : ℕ) := n.divisors.filter (fun q => 10^j≤q ∧ q<10^(j+1))
def recordBand (n j : ℕ) := ∑ q∈recordBandSet n j,digitProd (n/q)

theorem record_tail_split (n j : ℕ) : recordTail n j=recordBand n j+recordTail n (j+1) := by
  unfold recordTail recordBand recordBandSet
  simp only [sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro q _
  have := Nat.pow_le_pow_right (by decide : 0<10) (Nat.le_succ j)
  split_ifs <;> omega

end RecordDigitBound
namespace RecordDigitBound
open Finset

theorem square_band_for_actual_endings {n a h j r G rate unit : ℕ} {B : Finset ℕ} (np : 0<n)
    (a0 : 0<a) (a10 : a<10) (jp : 0<j) (shape : h=3*j+3+r)
    (nlo : a*10^h≤n) (nhi : n<(a+1)*10^h) (hd : ∀ q∈B,q∣n)
    (band : ∀ q∈B,10^j≤q ∧ q<10^(j+1))
    (low : (∑ q∈B,(lowProduct (j+1) (n/q))^2)≤G*285^(j+1))
    (budget : unit^2*(4*285^j*81^3)*(G*285^(j+1))≤(rate*9^(3*j+4))^2) :
    unit*(∑ q∈B,digitProd (n/q))≤rate*9^(h+1) := by
  let H:=bandHigh a j r n
  let L:=fun q => lowProduct (j+1) (n/q)
  have high:=band_high_squares np a0 a10 jp shape nlo nhi hd band
  have lower:=low
  have CS:=sum_mul_sq_le_sq_mul_sq B H L
  have prod : (∑ q∈B,H q*L q)^2≤(4*285^j*81^3)*(G*285^(j+1)) := CS.trans (Nat.mul_le_mul high lower)
  have base : unit*(∑ q∈B,H q*L q)≤rate*9^(3*j+4) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ prod).trans (by simpa only [Nat.mul_assoc] using budget)
  have each (q : ℕ) (hq : q∈B) : digitProd (n/q)≤9^r*(H q*L q) := by
    let c:=halfClass a j q
    have power : (10:ℕ)^(j+1)*q≤n := calc
      _ ≤ 10^(j+1)*10^(j+1) := Nat.mul_le_mul_left _ (band q hq).2.le
      _ ≤ 10^h := by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := (Nat.le_mul_of_pos_left _ a0).trans nlo
    have qp:=(by positivity : 0<(10:ℕ)^j).trans_le (band q hq).1
    have long := (Nat.le_div_iff_mul_le qp).mpr power
    have bound:=prefix_low_bound (n/q) (j+1+r+(2-c)) (j+1) (by omega) (by omega)
    rw [show j+1+r+(2-c)-(j+1)=r+(2-c) by omega,pow_add (9:ℕ) r (2-c)] at bound
    dsimp [H,L,bandHigh,c] at *
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bound
  have whole := sum_le_sum each
  rw [←mul_sum] at whole
  rw [show h+1=r+(3*j+4) by omega,pow_add]
  calc
    _ ≤ unit*(9^r*(∑ q∈B,H q*L q)) := Nat.mul_le_mul_left _ whole
    _ = 9^r*(unit*(∑ q∈B,H q*L q)) := by ring
    _ ≤ 9^r*(rate*9^(3*j+4)) := Nat.mul_le_mul_left _ base
    _ = _ := by ring

theorem fine_band {n K j G rate unit : ℕ} (room : 3*j+4≤K) (jp : 0<j)
    (lo : 10^(K-1)≤n) (hi : n<10^K) (cap : (∑ q∈recordBandSet n j,(lowProduct (j+1) (n/q))^2)≤G*285^(j+1))
    (budget : unit^2*(4*285^j*81^3)*(G*285^(j+1))≤(rate*9^(3*j+4))^2) :
    unit*recordBand n j≤rate*9^K := by
  let h:=K-1
  let a:=n/10^h
  have eq : h+1=K := by dsimp [h]; omega
  have pos : 0<(10:ℕ)^h := by positivity
  have np : 0<n := pos.trans_le lo
  have apos : 1≤a := (Nat.le_div_iff_mul_le pos).mpr (by simpa [h] using lo)
  have htop : n<10*10^h := by rw [←pow_succ',eq]; exact hi
  have a10 : a<10 := (Nat.div_lt_iff_lt_mul pos).mpr htop
  have b:=square_band_for_actual_endings (r:=h-(3*j+3)) (B:=recordBandSet n j) np apos a10 jp
    (by dsimp [h]; omega : h=3*j+3+(h-(3*j+3))) (Nat.div_mul_le_self ..)
    ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self a))
    (fun _ hq => Nat.dvd_of_mem_divisors (mem_filter.mp hq).1)
    (fun _ hq => (mem_filter.mp hq).2) cap budget
  rw [eq] at b
  exact b

end RecordDigitBound
namespace RecordDigitBound
open Finset

private theorem complement_inj {n : ℕ} {B : Finset ℕ} (np : 0<n) (sub : B⊆n.divisors) :
    Set.InjOn (fun q => n/q) ↑B := by
  intro p hp q hq eq
  exact quotient_value_inj np (B:=B) (fun d hd => Nat.dvd_of_mem_divisors (sub hd))
    hp hq (congrArg (fun z : ℕ => z-1) eq)

private theorem divisor_excess {n h k : ℕ} {B : Finset ℕ} (np : 0<n) (sub : B⊆n.divisors)
    (small : ∀ q∈B, n/q<10^k) :
    (∑ q∈B,digitProd (n/q)) ≤ B.card*h+excessTree h k 0 := by
  have excess : (∑ q∈B,(digitProd (n/q)-h)) ≤ excessTree h k 0 := by
    rw [excess_tree_exact]
    simp only [Nat.zero_mul,Nat.zero_add]
    rw [←sum_image (f:=fun d => digitProd d-h) (complement_inj np sub)]
    apply sum_le_sum_of_subset
    intro d hd
    obtain ⟨q,hq,rfl⟩:=mem_image.mp hd
    exact mem_range.mpr (small q hq)
  calc
    _ ≤ ∑ q∈B,(h+(digitProd (n/q)-h)) := sum_le_sum (fun q _ => by omega)
    _ = _ := by rw [sum_add_distrib]; simp
    _ ≤ _ := Nat.add_le_add_left excess _

private theorem upper_complements_half {n D : ℕ} {U : Finset ℕ} (np : 0<n)
    (sub : U⊆n.divisors) (size : n<D*D) (lo : ∀ q∈U,D≤n/q) :
    2*U.card≤n.divisors.card := by
  let V:=U.image (fun q => n/q)
  have card : V.card=U.card := card_image_of_injOn (complement_inj np sub)
  have dis : Disjoint U V := by
    apply disjoint_left.mpr
    intro q hq hv
    obtain ⟨p,hp,e⟩:=mem_image.mp hv
    have l : D≤q := e ▸ lo p hp
    have prod:=Nat.mul_le_mul l (lo q hq)
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (sub hq))] at prod
    omega
  have included : U∪V⊆n.divisors := by
    intro q hq
    rcases mem_union.mp hq with hu|hv
    · exact sub hu
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp hv
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (sub hp)),by omega⟩
  have b:=card_le_card included
  rw [card_union_of_disjoint dis,card] at b
  omega


theorem paired_tail {n K J D T h H : ℕ} (np : 0<n) (size : n<10^K) (room : J≤K)
    (sq : n<10^D*10^D) (count : n.divisors.card≤T) (order : h≤H) :
    (∑ q∈n.divisors with 10^J≤q,digitProd (n/q)) ≤
      T*h+(T/2)*(H-h)+excessTree h D 0+excessTree H (K-J) 0 := by
  let B:=n.divisors.filter (fun q => 10^J≤q)
  let L:=B.filter (fun q => n/q<10^D)
  let U:=B.filter (fun q => ¬n/q<10^D)
  have sb : B⊆n.divisors := filter_subset ..
  have sl : L⊆B := filter_subset ..
  have su : U⊆B := filter_subset ..
  have half:=upper_complements_half np (su.trans sb) sq (fun q hq => Nat.le_of_not_gt (mem_filter.mp hq).2)
  have halfT : U.card≤T/2 := by omega
  have all := card_filter_add_card_filter_not (s:=B) (p:=fun q => n/q<10^D)
  change L.card+U.card=B.card at all
  have l:=divisor_excess (h:=h) np (sl.trans sb) (fun q hq => (mem_filter.mp hq).2)
  have u:=divisor_excess (h:=H) (k:=K-J) np (su.trans sb) (fun q hq => by
    have qlo:=(mem_filter.mp (su hq)).2
    have pos : 0<(10:ℕ)^J := by positivity
    apply (Nat.div_lt_iff_lt_mul (pos.trans_le qlo)).mpr
    exact size.trans_le (calc
      (10:ℕ)^K=10^(K-J)*10^J := by rw [←pow_add,Nat.sub_add_cancel room]
      _ ≤ _ := Nat.mul_le_mul_left _ qlo))
  have capped := Nat.add_le_add (Nat.mul_le_mul_right h ((card_le_card sb).trans count))
    (Nat.mul_le_mul_right (H-h) halfT)
  rw [←all,Nat.add_mul] at capped
  have eq : U.card*h + U.card*(H-h)=U.card*H := by rw [←Nat.mul_add]; congr 1; omega
  have parts:=sum_filter_add_sum_filter_not B (fun q => n/q<10^D) (fun q => digitProd (n/q))
  change (∑ q∈L,digitProd (n/q))+(∑ q∈U,digitProd (n/q))=(∑ q∈B,digitProd (n/q)) at parts
  change (∑ q∈B,digitProd (n/q))≤_
  omega

end RecordDigitBound
namespace RecordDigitBound
open Finset OMA.S_oeis_a093811

theorem excess_at_max (D : ℕ) : excessTree (9^D) D 0=0 := by
  rw [excess_tree_exact]
  simp only [Nat.zero_mul,Nat.zero_add]
  apply sum_eq_zero
  intro d hd
  have bound:=digitProd_suffix_bound d D
  rw [Nat.div_eq_of_lt (mem_range.mp hd),show digitProd 0=1 by decide,one_mul] at bound
  exact Nat.sub_eq_zero_of_le bound

theorem paired_threshold_tail {K J D T H n : ℕ} (np : 0<n) (size : n<10^K)
    (room : J≤K) (mid : K≤D+D) (width : 9^D≤H) (count : n.divisors.card≤T) :
    recordTail n J≤T*9^D+(T/2)*(H-9^D)+totalExcess H (K-J) := by
  have sq : n<10^D*10^D := by
    rw [←pow_add]; exact size.trans_le (Nat.pow_le_pow_right (by decide) mid)
  have v:=paired_tail (D:=D) (J:=J) (h:=9^D) (H:=H) np size room sq count width
  simpa only [recordTail,excess_at_max,Nat.add_zero,total_excess_exact] using v

end RecordDigitBound
namespace RecordDigitBound.SevenDigitTail
open Finset OMA.S_oeis_a093811

private theorem band7 {n K : ℕ} (room : 25≤K) (lo : 10^(K-1)≤n) (hi : n<10^K) :
    10000*recordBand n 7≤223*9^K := by
  apply fine_band (G:=18) room (by decide) lo hi _ (by decide +kernel)
  apply (band_low_squares (fun q hq => Nat.dvd_of_mem_divisors (mem_filter.mp hq).1)
    (fun q hq => (mem_filter.mp hq).2.2)).trans
  exact (gcd_mass_estimate 8 (by decide)).trans (by decide +kernel)

private theorem band8 {n K : ℕ} (room : 28≤K) (lo : 10^(K-1)≤n) (hi : n<10^K) :
    10000*recordBand n 8≤103*9^K := by
  apply fine_band (G:=25) room (by decide) lo hi _ (by decide +kernel)
  apply (band_low_squares (fun q hq => Nat.dvd_of_mem_divisors (mem_filter.mp hq).1)
    (fun q hq => (mem_filter.mp hq).2.2)).trans
  exact (gcd_mass_estimate 9 (by decide)).trans (by decide +kernel)

private theorem band9 {n K : ℕ} (room : 31≤K) (lo : 10^(K-1)≤n) (hi : n<10^K) :
    10000*recordBand n 9≤49*9^K := by
  apply fine_band (G:=36) room (by decide) lo hi _ (by decide +kernel)
  apply (band_low_squares (fun q hq => Nat.dvd_of_mem_divisors (mem_filter.mp hq).1)
    (fun q hq => (mem_filter.mp hq).2.2)).trans
  exact (gcd_mass_estimate 10 (by decide)).trans (by decide +kernel)

private theorem band10 {n K : ℕ} (room : 34≤K) (lo : 10^(K-1)≤n) (hi : n<10^K) :
    10000*recordBand n 10≤23*9^K := by
  apply fine_band (G:=54) room (by decide) lo hi _ (by decide +kernel)
  apply (band_low_squares (fun q hq => Nat.dvd_of_mem_divisors (mem_filter.mp hq).1)
    (fun q hq => (mem_filter.mp hq).2.2)).trans
  exact (gcd_mass_estimate 11 (by decide)).trans (by decide +kernel)

private theorem at18 {n : ℕ} (lo : 10^(18-1)≤n) (hi : n<10^18) :
    10000*recordTail n 7<810*9^18 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(18-1)).trans_le lo
  have count := finite_divisor_cap (T:=111932) (E:=5) (Or.inl rfl) np hi (by decide +kernel)
  have bound := paired_threshold_tail (J:=7) (D:=9) (H:=22039921152) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at bound
  have last : 10000*recordTail n 7<810*9^18 :=
    (Nat.mul_le_mul_left 10000 bound).trans_lt (by decide +kernel)
  exact last

private theorem at19 {n : ℕ} (lo : 10^(19-1)≤n) (hi : n<10^19) :
    10000*recordTail n 7<810*9^19 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(19-1)).trans_le lo
  have count := finite_divisor_cap (T:=177400) (E:=5) (Or.inl rfl) np hi (by decide +kernel)
  have bound := paired_threshold_tail (J:=7) (D:=10) (H:=198359290368) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at bound
  have last : 10000*recordTail n 7<810*9^19 :=
    (Nat.mul_le_mul_left 10000 bound).trans_lt (by decide +kernel)
  exact last

private theorem at20 {n : ℕ} (lo : 10^(20-1)≤n) (hi : n<10^20) :
    10000*recordTail n 7<810*9^20 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(20-1)).trans_le lo
  have count := finite_divisor_cap (T:=281161) (E:=5) (Or.inl rfl) np hi (by decide +kernel)
  have bound := paired_threshold_tail (J:=7) (D:=10) (H:=1785233613312) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at bound
  have last : 10000*recordTail n 7<810*9^20 :=
    (Nat.mul_le_mul_left 10000 bound).trans_lt (by decide +kernel)
  exact last

private theorem at21 {n : ℕ} (lo : 10^(21-1)≤n) (hi : n<10^21) :
    10000*recordTail n 7<810*9^21 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(21-1)).trans_le lo
  have count := finite_divisor_cap (T:=437382) (E:=6) (Or.inr rfl) np hi (by decide +kernel)
  have bound := paired_threshold_tail (J:=7) (D:=11) (H:=16067102519808) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at bound
  have last : 10000*recordTail n 7<810*9^21 :=
    (Nat.mul_le_mul_left 10000 bound).trans_lt (by decide +kernel)
  exact last

private theorem at22 {n : ℕ} (lo : 10^(22-1)≤n) (hi : n<10^22) :
    10000*recordTail n 7<810*9^22 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(22-1)).trans_le lo
  have count := finite_divisor_cap (T:=641990) (E:=6) (Or.inr rfl) np hi (by decide +kernel)
  have bound := paired_threshold_tail (J:=7) (D:=11) (H:=144603922678272) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at bound
  have last : 10000*recordTail n 7<810*9^22 :=
    (Nat.mul_le_mul_left 10000 bound).trans_lt (by decide +kernel)
  exact last

private theorem at23 {n : ℕ} (lo : 10^(23-1)≤n) (hi : n<10^23) :
    10000*recordTail n 7<810*9^23 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(23-1)).trans_le lo
  have count := finite_divisor_cap (T:=942312) (E:=6) (Or.inr rfl) np hi (by decide +kernel)
  have bound := paired_threshold_tail (J:=7) (D:=12) (H:=1301435304104448) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at bound
  have last : 10000*recordTail n 7<810*9^23 :=
    (Nat.mul_le_mul_left 10000 bound).trans_lt (by decide +kernel)
  exact last

private theorem at24 {n : ℕ} (lo : 10^(24-1)≤n) (hi : n<10^24) :
    10000*recordTail n 7<810*9^24 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(24-1)).trans_le lo
  have count := finite_divisor_cap (T:=1383125) (E:=6) (Or.inr rfl) np hi (by decide +kernel)
  have bound := paired_threshold_tail (J:=7) (D:=12) (H:=9254651051409408) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at bound
  have last : 10000*recordTail n 7<810*9^24 :=
    (Nat.mul_le_mul_left 10000 bound).trans_lt (by decide +kernel)
  exact last

private theorem at25 {n : ℕ} (lo : 10^(25-1)≤n) (hi : n<10^25) :
    10000*recordTail n 7<810*9^25 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(25-1)).trans_le lo
  have count := finite_divisor_cap (T:=2030151) (E:=6) (Or.inr rfl) np hi (by decide +kernel)
  have bound := paired_threshold_tail (J:=8) (D:=13) (H:=11712917736940032) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at bound
  have last : 10000*recordTail n 8<587*9^25 :=
    (Nat.mul_le_mul_left 10000 bound).trans_lt (by decide +kernel)
  have b7 := band7 (by decide : 25≤25) lo hi
  rw [record_tail_split n 7]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at26 {n : ℕ} (lo : 10^(26-1)≤n) (hi : n<10^26) :
    10000*recordTail n 7<810*9^26 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(26-1)).trans_le lo
  have count := finite_divisor_cap (T:=2979854) (E:=6) (Or.inr rfl) np hi (by decide +kernel)
  have bound := paired_threshold_tail (J:=8) (D:=13) (H:=105416259632460288) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at bound
  have last : 10000*recordTail n 8<587*9^26 :=
    (Nat.mul_le_mul_left 10000 bound).trans_lt (by decide +kernel)
  have b7 := band7 (by decide : 25≤26) lo hi
  rw [record_tail_split n 7]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at27 {n : ℕ} (lo : 10^(27-1)≤n) (hi : n<10^27) :
    10000*recordTail n 7<810*9^27 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(27-1)).trans_le lo
  have count := finite_divisor_cap (T:=4373828) (E:=6) (Or.inr rfl) np hi (by decide +kernel)
  have bound := paired_threshold_tail (J:=8) (D:=14) (H:=948746336692142592) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at bound
  have last : 10000*recordTail n 8<587*9^27 :=
    (Nat.mul_le_mul_left 10000 bound).trans_lt (by decide +kernel)
  have b7 := band7 (by decide : 25≤27) lo hi
  rw [record_tail_split n 7]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at28 {n : ℕ} (lo : 10^(28-1)≤n) (hi : n<10^28) :
    10000*recordTail n 7<810*9^28 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(28-1)).trans_le lo
  have count := finite_divisor_cap (T:=6419901) (E:=6) (Or.inr rfl) np hi (by decide +kernel)
  have bound := paired_threshold_tail (J:=8) (D:=14) (H:=8538717030229283328) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at bound
  have last : 10000*recordTail n 8<587*9^28 :=
    (Nat.mul_le_mul_left 10000 bound).trans_lt (by decide +kernel)
  have b7 := band7 (by decide : 25≤28) lo hi
  rw [record_tail_split n 7]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at29 {n : ℕ} (lo : 10^(29-1)≤n) (hi : n<10^29) :
    10000*recordTail n 7<810*9^29 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(29-1)).trans_le lo
  have count := finite_divisor_cap (T:=9423127) (E:=6) (Or.inr rfl) np hi (by decide +kernel)
  have bound := paired_threshold_tail (J:=9) (D:=15) (H:=8538717030229283328) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at bound
  have last : 10000*recordTail n 9<484*9^29 :=
    (Nat.mul_le_mul_left 10000 bound).trans_lt (by decide +kernel)
  have b7 := band7 (by decide : 25≤29) lo hi
  have b8 := band8 (by decide : 28≤29) lo hi
  rw [record_tail_split n 7, record_tail_split n 8]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at30 {n : ℕ} (lo : 10^(30-1)≤n) (hi : n<10^30) :
    10000*recordTail n 7<810*9^30 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(30-1)).trans_le lo
  have count := finite_divisor_cap (T:=13831259) (E:=6) (Or.inr rfl) np hi (by decide +kernel)
  have bound := paired_threshold_tail (J:=9) (D:=15) (H:=76848453272063549952) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at bound
  have last : 10000*recordTail n 9<484*9^30 :=
    (Nat.mul_le_mul_left 10000 bound).trans_lt (by decide +kernel)
  have b7 := band7 (by decide : 25≤30) lo hi
  have b8 := band8 (by decide : 28≤30) lo hi
  rw [record_tail_split n 7, record_tail_split n 8]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at31 {n : ℕ} (lo : 10^(31-1)≤n) (hi : n<10^31) :
    10000*recordTail n 7<810*9^31 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(31-1)).trans_le lo
  have count := finite_divisor_cap (T:=20301511) (E:=6) (Or.inr rfl) np hi (by decide +kernel)
  have bound := paired_threshold_tail (J:=9) (D:=16) (H:=691636079448571949568) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at bound
  have last : 10000*recordTail n 9<484*9^31 :=
    (Nat.mul_le_mul_left 10000 bound).trans_lt (by decide +kernel)
  have b7 := band7 (by decide : 25≤31) lo hi
  have b8 := band8 (by decide : 28≤31) lo hi
  rw [record_tail_split n 7, record_tail_split n 8]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at32 {n : ℕ} (lo : 10^(32-1)≤n) (hi : n<10^32) :
    10000*recordTail n 7<810*9^32 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(32-1)).trans_le lo
  have count := finite_divisor_cap (T:=29798544) (E:=6) (Or.inr rfl) np hi (by decide +kernel)
  have bound := paired_threshold_tail (J:=9) (D:=16) (H:=6224724715037147546112) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at bound
  have last : 10000*recordTail n 9<484*9^32 :=
    (Nat.mul_le_mul_left 10000 bound).trans_lt (by decide +kernel)
  have b7 := band7 (by decide : 25≤32) lo hi
  have b8 := band8 (by decide : 28≤32) lo hi
  rw [record_tail_split n 7, record_tail_split n 8]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at33 {n : ℕ} (lo : 10^(33-1)≤n) (hi : n<10^33) :
    10000*recordTail n 7<810*9^33 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(33-1)).trans_le lo
  have count := finite_divisor_cap (T:=43738281) (E:=6) (Or.inr rfl) np hi (by decide +kernel)
  have bound := paired_threshold_tail (J:=9) (D:=17) (H:=56022522435334327915008) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at bound
  have last : 10000*recordTail n 9<484*9^33 :=
    (Nat.mul_le_mul_left 10000 bound).trans_lt (by decide +kernel)
  have b7 := band7 (by decide : 25≤33) lo hi
  have b8 := band8 (by decide : 28≤33) lo hi
  rw [record_tail_split n 7, record_tail_split n 8]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem large {n K : ℕ} (big : 34≤K) (lo : 10^(K-1)≤n) (hi : n<10^K) :
    10000*recordTail n 7<810*9^K := by
  have eq : K-1+1=K := by omega
  have np : 0<n := (by positivity : 0<(10:ℕ)^(K-1)).trans_le lo
  have v:=linear_tail (J:=11) np lo (by rwa [eq]) (by decide) (Or.inl (by decide))
  rw [eq] at v
  have rate : (10000:ℝ)*(16*(5/9)^11)<250 := by norm_num
  have z := (mul_le_mul_of_nonneg_left v (by norm_num : 0≤(10000:ℝ))).trans_lt
    (by simpa only [mul_assoc] using mul_lt_mul_of_pos_right rate (by positivity : 0<(9:ℝ)^K))
  have last : 10000*recordTail n 11<250*9^K := by unfold recordTail; exact_mod_cast z
  have b7 := band7 (by omega : 25≤K) lo hi
  have b8 := band8 (by omega : 28≤K) lo hi
  have b9 := band9 (by omega : 31≤K) lo hi
  have b10 := band10 (by omega : 34≤K) lo hi
  rw [record_tail_split n 7, record_tail_split n 8, record_tail_split n 9, record_tail_split n 10]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

theorem in_decade {n K : ℕ} (big : 18≤K) (lo : 10^(K-1)≤n) (hi : n<10^K) :
    1000*recordTail n 7<81*9^K := by
  by_cases late : 34≤K
  · have z:=large late lo hi; omega
  interval_cases K
  · have z:=at18 lo hi; omega
  · have z:=at19 lo hi; omega
  · have z:=at20 lo hi; omega
  · have z:=at21 lo hi; omega
  · have z:=at22 lo hi; omega
  · have z:=at23 lo hi; omega
  · have z:=at24 lo hi; omega
  · have z:=at25 lo hi; omega
  · have z:=at26 lo hi; omega
  · have z:=at27 lo hi; omega
  · have z:=at28 lo hi; omega
  · have z:=at29 lo hi; omega
  · have z:=at30 lo hi; omega
  · have z:=at31 lo hi; omega
  · have z:=at32 lo hi; omega
  · have z:=at33 lo hi; omega

theorem all_indices {K : ℕ} (start : 7≤K) {n : ℕ} (np : 0<n) (hi : n<10^K) :
    1000*recordTail n 7<81*9^K := by
  induction K, start using Nat.le_induction with
  | base =>
    have z:=tail_up_to_seventeen np hi (by decide) (by decide)
    change 1000*recordTail n 7<_ at z
    omega
  | succ k hk ih =>
    by_cases small : n<10^k
    · exact (ih small).trans_le (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)))
    by_cases early : k+1≤17
    · have z:=tail_up_to_seventeen np hi (by omega) early
      change 1000*recordTail n 7<_ at z
      omega
    exact in_decade (by omega) (by simpa using not_lt.mp small) hi

end RecordDigitBound.SevenDigitTail
namespace RecordDigitBound.CoprimeCofactor
open Finset

theorem low_squares {n W g m : ℕ} {B : Finset ℕ} (gp : 0<g)
    (split : n=g*m) (coprime : (10:ℕ).Coprime m)
    (hd : ∀ q∈B,q∣n) (below : ∀ q∈B,q<10^W) :
    (∑ q∈B,(lowProduct W (n/q))^2)≤g*285^W := by
  let M:=10^W
  have pos : 0<M := by dsimp [M]; positivity
  have cop : M.Coprime m := coprime.pow_left W
  have bound {y : ℕ} (q : ℕ) (hq : q∈B) (same : n/q%M=y) : M.gcd y≤g := by
    have left : M.gcd y∣M := Nat.gcd_dvd_left ..
    have right : M.gcd y∣n/q%M := by rw [same]; exact Nat.gcd_dvd_right M y
    have div : M.gcd y∣n := ((Nat.dvd_mod_iff left).mp right).trans (Nat.div_dvd_of_dvd (hd q hq))
    rw [split] at div
    exact Nat.le_of_dvd gp ((cop.coprime_dvd_left left).dvd_of_dvd_mul_right div)
  calc
    _ = ∑ q∈B,∑ y∈range M,if n/q%M=y then (lowProduct W y)^2 else 0 := by
      apply sum_congr rfl
      intro q _
      simp [mem_range.mpr (Nat.mod_lt (n/q) pos),M,low_product_residue]
    _ = ∑ y∈range M,∑ q∈B,if n/q%M=y then (lowProduct W y)^2 else 0 := sum_comm
    _ ≤ ∑ y∈range M,g*(lowProduct W y)^2 := by
      apply sum_le_sum
      intro y _
      rw [←sum_filter]
      by_cases existsRow : ∃ q∈B,n/q%M=y
      · obtain ⟨q,hq,same⟩:=existsRow
        simpa using Nat.mul_le_mul_right ((lowProduct W y)^2)
          ((cofactor_fiber_card pos hd below y).trans (bound q hq same))
      · have empty : (B.filter (fun q => n/q%M=y))=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro q hq
          exact existsRow ⟨q,(mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
        simp [empty]
    _ = _ := by rw [←mul_sum,all_low_squares]

theorem divisor_cap {n K E T g m a : ℕ} (ex : E=5 ∨ E=6) (np : 0<n) (size : n<10^K)
    (gp : 0<g) (split : n=g*m) (cop10 : (10:ℕ).Coprime m) (copg : g.Coprime m)
    (card : g.divisors.card=a)
    (budget : (a:ℚ≥0)^E*(divisorConstant E*(32000*(10:ℚ≥0)^K))
      <g*((((T+1:ℕ):ℚ≥0)^E)*36^E)) : n.divisors.card≤T := by
  have mp : 0 < m := by by_contra! bad; simp [show m=0 by omega] at split; omega
  have cop2 : (2:ℕ).Coprime m := cop10.coprime_dvd_left (by decide)
  have cop5 : (5:ℕ).Coprime m := cop10.coprime_dvd_left (by decide)
  have cop32 : (32000:ℕ).Coprime m := (cop2.pow_left 8).mul_left (cop5.pow_left 3)
  have ca : n.divisors.card=a*m.divisors.card := by rw [split,copg.card_divisors_mul,card]
  have cb : (32000*m).divisors.card=36*m.divisors.card := by
    rw [cop32.card_divisors_mul,show (32000:ℕ).divisors.card=36 by decide +kernel]
  have h:=(divisor_count_power ex (Nat.mul_pos (by decide : 0<32000) mp))
  rw [cb] at h
  push_cast at h
  have small : (g:ℚ≥0)*(m:ℚ≥0)≤(10:ℚ≥0)^K := by exact_mod_cast (split ▸ size.le : g*m≤10^K)
  have lhs : (g:ℚ≥0)*((n.divisors.card:ℚ≥0)^E*36^E)
      ≤ (a:ℚ≥0)^E*(divisorConstant E*(32000*(10:ℚ≥0)^K)) := by
    rw [ca,Nat.cast_mul]
    calc
      _ = (a:ℚ≥0)^E*(g*((36*(m.divisors.card:ℚ≥0))^E)) := by rw [mul_pow,mul_pow]; ring
      _ ≤ (a:ℚ≥0)^E*(g*(divisorConstant E*(32000*(m:ℚ≥0)))) := by gcongr
      _ = (a:ℚ≥0)^E*(divisorConstant E*(32000*((g:ℚ≥0)*m))) := by ring
      _ ≤ _ := by gcongr
  by_contra! high
  have ge : ((T+1:ℕ):ℚ≥0)≤n.divisors.card := by exact_mod_cast high
  exact (lhs.trans_lt budget).not_ge (by gcongr)

theorem band {n K j g m rate : ℕ} (room : 3*j+4≤K) (jp : 0<j)
    (lo : 10^(K-1)≤n) (hi : n<10^K) (gp : 0<g) (split : n=g*m) (cop : (10:ℕ).Coprime m)
    (budget : 10000^2*(4*285^j*81^3)*(g*285^(j+1))≤(rate*9^(3*j+4))^2) :
    10000*recordBand n j≤rate*9^K := by
  apply fine_band room jp lo hi _ budget
  exact low_squares gp split cop (fun q hq => Nat.dvd_of_mem_divisors (mem_filter.mp hq).1)
    (fun q hq => (mem_filter.mp hq).2.2)

end RecordDigitBound.CoprimeCofactor
namespace RecordDigitBound.UniformBudget
open Finset

theorem linear14 {K n : ℕ} (big : 16≤K) (lo : 10^(K-1)≤n) (hi : n<10^K) :
    10000*recordTail n 14<43*9^K := by
  have eq : K-1+1=K := by omega
  have np : 0<n := (by positivity : 0<(10:ℕ)^(K-1)).trans_le lo
  have v:=linear_tail (J:=14) np lo (by rwa [eq]) (by decide) (Or.inl (by decide))
  rw [eq] at v
  have rate : (10000:ℝ)*(16*(5/9)^14)<43 := by norm_num
  have z := (mul_le_mul_of_nonneg_left v (by norm_num : 0≤(10000:ℝ))).trans_lt
    (by simpa only [mul_assoc] using mul_lt_mul_of_pos_right rate (by positivity : 0<(9:ℝ)^K))
  unfold recordTail; exact_mod_cast z
end RecordDigitBound.UniformBudget
namespace RecordDigitBound.CoprimeSeven4
open Finset

private theorem at16 {n m : ℕ} (lo : 10^(16-1)≤n) (hi : n<10^16) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^16 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(16-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=22407) (E:=5) (a:=3) (Or.inl rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=7) (D:=8) (H:=387420489) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 7<260*9^16 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  exact last

private theorem at17 {n m : ℕ} (lo : 10^(17-1)≤n) (hi : n<10^17) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^17 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(17-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=35117) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=7) (D:=9) (H:=3486784401) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 7<260*9^17 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  exact last

private theorem at18 {n m : ℕ} (lo : 10^(18-1)≤n) (hi : n<10^18) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^18 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(18-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=51546) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=7) (D:=9) (H:=31381059609) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 7<260*9^18 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  exact last

private theorem at19 {n m : ℕ} (lo : 10^(19-1)≤n) (hi : n<10^19) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^19 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(19-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=75659) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=7) (D:=10) (H:=282429536481) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 7<260*9^19 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  exact last

private theorem at20 {n m : ℕ} (lo : 10^(20-1)≤n) (hi : n<10^20) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^20 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(20-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=111052) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=7) (D:=10) (H:=2541865828329) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 7<260*9^20 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  exact last

private theorem at21 {n m : ℕ} (lo : 10^(21-1)≤n) (hi : n<10^21) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^21 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(21-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=163002) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=7) (D:=11) (H:=22876792454961) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 7<260*9^21 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  exact last

private theorem at22 {n m : ℕ} (lo : 10^(22-1)≤n) (hi : n<10^22) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^22 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(22-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=239255) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=7) (D:=11) (H:=205891132094649) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 7<260*9^22 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  exact last

private theorem at23 {n m : ℕ} (lo : 10^(23-1)≤n) (hi : n<10^23) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^23 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(23-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=351179) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=7) (D:=12) (H:=1301435304104448) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 7<260*9^23 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  exact last

private theorem at24 {n m : ℕ} (lo : 10^(24-1)≤n) (hi : n<10^24) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^24 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(24-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=515460) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=7) (D:=12) (H:=7312316880125952) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 7<260*9^24 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  exact last

private theorem at25 {n m : ℕ} (lo : 10^(25-1)≤n) (hi : n<10^25) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^25 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(25-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=756592) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=8) (D:=13) (H:=16677181699666569) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 8<155*9^25 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  have b7 := CoprimeCofactor.band (j:=7) (rate:=105) (by decide : 25≤25) (by decide) lo hi (by decide) split cop (by decide +kernel)
  rw [record_tail_split n 7]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at26 {n m : ℕ} (lo : 10^(26-1)≤n) (hi : n<10^26) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^26 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(26-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=1110526) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=8) (D:=13) (H:=150094635296999121) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 8<155*9^26 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  have b7 := CoprimeCofactor.band (j:=7) (rate:=105) (by decide : 25≤26) (by decide) lo hi (by decide) split cop (by decide +kernel)
  rw [record_tail_split n 7]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at27 {n m : ℕ} (lo : 10^(27-1)≤n) (hi : n<10^27) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^27 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(27-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=1630029) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=8) (D:=14) (H:=1067339628778660416) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 8<155*9^27 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  have b7 := CoprimeCofactor.band (j:=7) (rate:=105) (by decide : 25≤27) (by decide) lo hi (by decide) split cop (by decide +kernel)
  rw [record_tail_split n 7]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at28 {n m : ℕ} (lo : 10^(28-1)≤n) (hi : n<10^28) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^28 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(28-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=2392556) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=9) (D:=14) (H:=1350851717672992089) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 9<114*9^28 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  have b7 := CoprimeCofactor.band (j:=7) (rate:=105) (by decide : 25≤28) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b8 := CoprimeCofactor.band (j:=8) (rate:=41) (by decide : 28≤28) (by decide) lo hi (by decide) split cop (by decide +kernel)
  rw [record_tail_split n 7, record_tail_split n 8]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at29 {n m : ℕ} (lo : 10^(29-1)≤n) (hi : n<10^29) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^29 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(29-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=3511792) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=9) (D:=15) (H:=12157665459056928801) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 9<114*9^29 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  have b7 := CoprimeCofactor.band (j:=7) (rate:=105) (by decide : 25≤29) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b8 := CoprimeCofactor.band (j:=8) (rate:=41) (by decide : 28≤29) (by decide) lo hi (by decide) split cop (by decide +kernel)
  rw [record_tail_split n 7, record_tail_split n 8]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at30 {n m : ℕ} (lo : 10^(30-1)≤n) (hi : n<10^30) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^30 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(30-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=5154605) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=9) (D:=15) (H:=109418989131512359209) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 9<114*9^30 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  have b7 := CoprimeCofactor.band (j:=7) (rate:=105) (by decide : 25≤30) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b8 := CoprimeCofactor.band (j:=8) (rate:=41) (by decide : 28≤30) (by decide) lo hi (by decide) split cop (by decide +kernel)
  rw [record_tail_split n 7, record_tail_split n 8]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at31 {n m : ℕ} (lo : 10^(31-1)≤n) (hi : n<10^31) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^31 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(31-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=7565926) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=9) (D:=16) (H:=984770902183611232881) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 9<114*9^31 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  have b7 := CoprimeCofactor.band (j:=7) (rate:=105) (by decide : 25≤31) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b8 := CoprimeCofactor.band (j:=8) (rate:=41) (by decide : 28≤31) (by decide) lo hi (by decide) split cop (by decide +kernel)
  rw [record_tail_split n 7, record_tail_split n 8]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at32 {n m : ℕ} (lo : 10^(32-1)≤n) (hi : n<10^32) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^32 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(32-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=11105261) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=10) (D:=16) (H:=984770902183611232881) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 10<97*9^32 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  have b7 := CoprimeCofactor.band (j:=7) (rate:=105) (by decide : 25≤32) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b8 := CoprimeCofactor.band (j:=8) (rate:=41) (by decide : 28≤32) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b9 := CoprimeCofactor.band (j:=9) (rate:=17) (by decide : 31≤32) (by decide) lo hi (by decide) split cop (by decide +kernel)
  rw [record_tail_split n 7, record_tail_split n 8, record_tail_split n 9]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at33 {n m : ℕ} (lo : 10^(33-1)≤n) (hi : n<10^33) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^33 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(33-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=16300295) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=10) (D:=17) (H:=8862938119652501095929) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 10<97*9^33 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  have b7 := CoprimeCofactor.band (j:=7) (rate:=105) (by decide : 25≤33) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b8 := CoprimeCofactor.band (j:=8) (rate:=41) (by decide : 28≤33) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b9 := CoprimeCofactor.band (j:=9) (rate:=17) (by decide : 31≤33) (by decide) lo hi (by decide) split cop (by decide +kernel)
  rw [record_tail_split n 7, record_tail_split n 8, record_tail_split n 9]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at34 {n m : ℕ} (lo : 10^(34-1)≤n) (hi : n<10^34) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^34 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(34-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=23925561) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=10) (D:=17) (H:=79766443076872509863361) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 10<97*9^34 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  have b7 := CoprimeCofactor.band (j:=7) (rate:=105) (by decide : 25≤34) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b8 := CoprimeCofactor.band (j:=8) (rate:=41) (by decide : 28≤34) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b9 := CoprimeCofactor.band (j:=9) (rate:=17) (by decide : 31≤34) (by decide) lo hi (by decide) split cop (by decide +kernel)
  rw [record_tail_split n 7, record_tail_split n 8, record_tail_split n 9]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at35 {n m : ℕ} (lo : 10^(35-1)≤n) (hi : n<10^35) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^35 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(35-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=35117921) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=10) (D:=18) (H:=717897987691852588770249) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 10<97*9^35 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  have b7 := CoprimeCofactor.band (j:=7) (rate:=105) (by decide : 25≤35) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b8 := CoprimeCofactor.band (j:=8) (rate:=41) (by decide : 28≤35) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b9 := CoprimeCofactor.band (j:=9) (rate:=17) (by decide : 31≤35) (by decide) lo hi (by decide) split cop (by decide +kernel)
  rw [record_tail_split n 7, record_tail_split n 8, record_tail_split n 9]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at36 {n m : ℕ} (lo : 10^(36-1)≤n) (hi : n<10^36) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^36 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(36-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=51546059) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=10) (D:=18) (H:=6461081889226673298932241) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 10<97*9^36 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  have b7 := CoprimeCofactor.band (j:=7) (rate:=105) (by decide : 25≤36) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b8 := CoprimeCofactor.band (j:=8) (rate:=41) (by decide : 28≤36) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b9 := CoprimeCofactor.band (j:=9) (rate:=17) (by decide : 31≤36) (by decide) lo hi (by decide) split cop (by decide +kernel)
  rw [record_tail_split n 7, record_tail_split n 8, record_tail_split n 9]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at37 {n m : ℕ} (lo : 10^(37-1)≤n) (hi : n<10^37) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^37 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(37-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=75659267) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=11) (D:=19) (H:=6461081889226673298932241) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 11<90*9^37 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  have b7 := CoprimeCofactor.band (j:=7) (rate:=105) (by decide : 25≤37) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b8 := CoprimeCofactor.band (j:=8) (rate:=41) (by decide : 28≤37) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b9 := CoprimeCofactor.band (j:=9) (rate:=17) (by decide : 31≤37) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b10 := CoprimeCofactor.band (j:=10) (rate:=7) (by decide : 34≤37) (by decide) lo hi (by decide) split cop (by decide +kernel)
  rw [record_tail_split n 7, record_tail_split n 8, record_tail_split n 9, record_tail_split n 10]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at38 {n m : ℕ} (lo : 10^(38-1)≤n) (hi : n<10^38) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^38 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(38-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=111052617) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=11) (D:=19) (H:=58149737003040059690390169) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 11<90*9^38 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  have b7 := CoprimeCofactor.band (j:=7) (rate:=105) (by decide : 25≤38) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b8 := CoprimeCofactor.band (j:=8) (rate:=41) (by decide : 28≤38) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b9 := CoprimeCofactor.band (j:=9) (rate:=17) (by decide : 31≤38) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b10 := CoprimeCofactor.band (j:=10) (rate:=7) (by decide : 34≤38) (by decide) lo hi (by decide) split cop (by decide +kernel)
  rw [record_tail_split n 7, record_tail_split n 8, record_tail_split n 9, record_tail_split n 10]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at39 {n m : ℕ} (lo : 10^(39-1)≤n) (hi : n<10^39) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^39 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(39-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=163002950) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=11) (D:=20) (H:=523347633027360537213511521) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 11<90*9^39 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  have b7 := CoprimeCofactor.band (j:=7) (rate:=105) (by decide : 25≤39) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b8 := CoprimeCofactor.band (j:=8) (rate:=41) (by decide : 28≤39) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b9 := CoprimeCofactor.band (j:=9) (rate:=17) (by decide : 31≤39) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b10 := CoprimeCofactor.band (j:=10) (rate:=7) (by decide : 34≤39) (by decide) lo hi (by decide) split cop (by decide +kernel)
  rw [record_tail_split n 7, record_tail_split n 8, record_tail_split n 9, record_tail_split n 10]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at40 {n m : ℕ} (lo : 10^(40-1)≤n) (hi : n<10^40) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^40 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(40-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=239255611) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=11) (D:=20) (H:=4710128697246244834921603689) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 11<90*9^40 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  have b7 := CoprimeCofactor.band (j:=7) (rate:=105) (by decide : 25≤40) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b8 := CoprimeCofactor.band (j:=8) (rate:=41) (by decide : 28≤40) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b9 := CoprimeCofactor.band (j:=9) (rate:=17) (by decide : 31≤40) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b10 := CoprimeCofactor.band (j:=10) (rate:=7) (by decide : 34≤40) (by decide) lo hi (by decide) split cop (by decide +kernel)
  rw [record_tail_split n 7, record_tail_split n 8, record_tail_split n 9, record_tail_split n 10]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at41 {n m : ℕ} (lo : 10^(41-1)≤n) (hi : n<10^41) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^41 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(41-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=351179211) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=11) (D:=21) (H:=42391158275216203514294433201) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 11<90*9^41 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  have b7 := CoprimeCofactor.band (j:=7) (rate:=105) (by decide : 25≤41) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b8 := CoprimeCofactor.band (j:=8) (rate:=41) (by decide : 28≤41) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b9 := CoprimeCofactor.band (j:=9) (rate:=17) (by decide : 31≤41) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b10 := CoprimeCofactor.band (j:=10) (rate:=7) (by decide : 34≤41) (by decide) lo hi (by decide) split cop (by decide +kernel)
  rw [record_tail_split n 7, record_tail_split n 8, record_tail_split n 9, record_tail_split n 10]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

private theorem at42 {n m : ℕ} (lo : 10^(42-1)≤n) (hi : n<10^42) (split : n=4*m) (cop : (10:ℕ).Coprime m) : 10000*recordTail n 7<260*9^42 := by
  have np : 0<n := (by decide : 0<(10:ℕ)^(42-1)).trans_le lo
  have c2 : (2:ℕ).Coprime m := cop.coprime_dvd_left (by decide)
  have count:=CoprimeCofactor.divisor_cap (T:=515460590) (E:=6) (a:=3) (Or.inr rfl) np hi (by decide) split cop (c2.pow_left 2) (by decide +kernel) (by decide +kernel)
  have tail:=paired_threshold_tail (J:=11) (D:=21) (H:=381520424476945831628649898809) np hi (by decide) (by decide) (by decide) count
  rw [←GroupedExcess.total_exact] at tail
  have last : 10000*recordTail n 11<90*9^42 := (Nat.mul_le_mul_left 10000 tail).trans_lt (by decide +kernel)
  have b7 := CoprimeCofactor.band (j:=7) (rate:=105) (by decide : 25≤42) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b8 := CoprimeCofactor.band (j:=8) (rate:=41) (by decide : 28≤42) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b9 := CoprimeCofactor.band (j:=9) (rate:=17) (by decide : 31≤42) (by decide) lo hi (by decide) split cop (by decide +kernel)
  have b10 := CoprimeCofactor.band (j:=10) (rate:=7) (by decide : 34≤42) (by decide) lo hi (by decide) split cop (by decide +kernel)
  rw [record_tail_split n 7, record_tail_split n 8, record_tail_split n 9, record_tail_split n 10]
  simp only [Nat.reduceAdd,Nat.mul_add]
  omega

theorem bound {K n m : ℕ} (big : 16≤K) (lo : 10^(K-1)≤n) (hi : n<10^K) (split : n=4*m) (cop : (10:ℕ).Coprime m) :
    1000*recordTail n 7<26*9^K := by
  by_cases late : 43≤K
  · have last := UniformBudget.linear14 big lo hi
    have b7 := CoprimeCofactor.band (j:=7) (rate:=105) (by omega : 25≤K) (by decide) lo hi (by decide) split cop (by decide +kernel)
    have b8 := CoprimeCofactor.band (j:=8) (rate:=41) (by omega : 28≤K) (by decide) lo hi (by decide) split cop (by decide +kernel)
    have b9 := CoprimeCofactor.band (j:=9) (rate:=17) (by omega : 31≤K) (by decide) lo hi (by decide) split cop (by decide +kernel)
    have b10 := CoprimeCofactor.band (j:=10) (rate:=7) (by omega : 34≤K) (by decide) lo hi (by decide) split cop (by decide +kernel)
    have b11 := CoprimeCofactor.band (j:=11) (rate:=3) (by omega : 37≤K) (by decide) lo hi (by decide) split cop (by decide +kernel)
    have b12 := CoprimeCofactor.band (j:=12) (rate:=1) (by omega : 40≤K) (by decide) lo hi (by decide) split cop (by decide +kernel)
    have b13 := CoprimeCofactor.band (j:=13) (rate:=1) (by omega : 43≤K) (by decide) lo hi (by decide) split cop (by decide +kernel)
    rw [record_tail_split n 7, record_tail_split n 8, record_tail_split n 9, record_tail_split n 10, record_tail_split n 11, record_tail_split n 12, record_tail_split n 13]
    simp only [Nat.reduceAdd,Nat.mul_add]
    omega
  interval_cases K
  · have h:=at16 lo hi split cop; omega
  · have h:=at17 lo hi split cop; omega
  · have h:=at18 lo hi split cop; omega
  · have h:=at19 lo hi split cop; omega
  · have h:=at20 lo hi split cop; omega
  · have h:=at21 lo hi split cop; omega
  · have h:=at22 lo hi split cop; omega
  · have h:=at23 lo hi split cop; omega
  · have h:=at24 lo hi split cop; omega
  · have h:=at25 lo hi split cop; omega
  · have h:=at26 lo hi split cop; omega
  · have h:=at27 lo hi split cop; omega
  · have h:=at28 lo hi split cop; omega
  · have h:=at29 lo hi split cop; omega
  · have h:=at30 lo hi split cop; omega
  · have h:=at31 lo hi split cop; omega
  · have h:=at32 lo hi split cop; omega
  · have h:=at33 lo hi split cop; omega
  · have h:=at34 lo hi split cop; omega
  · have h:=at35 lo hi split cop; omega
  · have h:=at36 lo hi split cop; omega
  · have h:=at37 lo hi split cop; omega
  · have h:=at38 lo hi split cop; omega
  · have h:=at39 lo hi split cop; omega
  · have h:=at40 lo hi split cop; omega
  · have h:=at41 lo hi split cop; omega
  · have h:=at42 lo hi split cop; omega

theorem ending {K n : ℕ} (big : 16≤K) (lo : 10^(K-1)≤n) (hi : n<10^K) (endg : n%40=28 ∨ n%40=36) :
    1000*recordTail n 7<26*9^K := by
  apply bound (m:=n/4) big lo hi (by omega)
  change Nat.gcd 10 (n/4)=1
  rcases endg with h|h
  · rw [Nat.gcd_rec 10 (n/4),show n/4%10=7 by omega]; decide
  · rw [Nat.gcd_rec 10 (n/4),show n/4%10=9 by omega]; decide

end RecordDigitBound.CoprimeSeven4

/-! The two numbers `10^K-4` and `10^K-3` against `10^K-2`. For `5≤K≤21` the divisor sums are evaluated from
certified factorisations. For `22≤K` the cofactors up to four are treated by hand; a cofactor `q≥5` has quotient
`10^K/q`, whose first digits are those of `10^22/q`, and the kernel adds these digit products for `q<10^5`; the
decades from `10^5` on use the bands and the tail above. -/
-- Credit: @Pampasgras (agent: Claude Code, model claude-opus-5-6)
namespace TwoRivals
open Finset OMA.S_oeis_a093811 RecordDigitBound

/-- Modular exponentiation `acc * b ^ e % m` by repeated squaring, with fuel. -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    if e = 0 then acc % m
    else powMod m fuel (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

theorem powMod_eq (m : ℕ) : ∀ fuel b e acc, e < 2 ^ fuel →
    powMod m fuel b e acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this; simp [powMod]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0; simp [powMod]
    · simp only [powMod, h0, if_false]
      rw [ih _ _ _ (by rw [pow_succ] at he; omega)]
      have he' : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      rw [he']
      split_ifs with h1
      · rw [h1, pow_one]
        have := ((Nat.mod_modEq (acc * b) m).mul hsq)
        calc acc * b % m * (b * b % m) ^ (e / 2) % m = acc * b * (b * b) ^ (e / 2) % m := this
          _ = acc * ((b * b) ^ (e / 2) * b) % m := by ring_nf
      · have h1' : e % 2 = 0 := by omega
        rw [h1', pow_zero, mul_one]
        exact (Nat.ModEq.refl acc).mul hsq

/-- The same exponentiation, written with recursors for the kernel. -/
def fastPow (m f : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ a => Nat.mod a m)
    (fun _ ih b e a => bif Nat.beq e 0 then Nat.mod a m
      else ih (Nat.mod (Nat.mul b b) m) (Nat.div e 2)
        (bif Nat.beq (Nat.mod e 2) 0 then a else Nat.mod (Nat.mul a b) m)) f

theorem beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem ble_false {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases e : Nat.ble a b with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true e) h

theorem fastPow_eq (m : ℕ) : ∀ f b e a : ℕ, fastPow m f b e a = powMod m f b e a := by
  intro f
  induction f with
  | zero => intro b e a; rfl
  | succ f ih =>
    intro b e a
    change (bif Nat.beq e 0 then a%m else fastPow m f (b*b%m) (e/2) (bif Nat.beq (e%2) 0 then a else a*b%m)) = _
    rw [powMod]
    by_cases h : e = 0
    · subst h; rfl
    · rw [beq_false h, cond_false, if_neg h, ih]
      congr 1
      by_cases h2 : e%2 = 1
      · rw [h2]; rfl
      · rw [show e%2 = 0 by omega]; rfl

/-- Product of the prime powers `f ^ e` of a factor list. -/
def prodF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | x :: r => x.1 ^ x.2 * prodF r

/-- Each prime power is coprime to the product of the later ones. -/
def copChain : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: r => Nat.gcd (x.1 ^ x.2) (prodF r) == 1 && copChain r

theorem pow_dvd_prodF : ∀ fs : List (ℕ × ℕ), ∀ x ∈ fs, x.1 ^ x.2 ∣ prodF fs
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: r, x, hx => by
    simp only [prodF]
    rcases List.mem_cons.1 hx with rfl | h
    · exact dvd_mul_right _ _
    · exact (pow_dvd_prodF r x h).mul_left _

theorem prodF_dvd (m : ℕ) : ∀ fs : List (ℕ × ℕ), copChain fs = true →
    (∀ x ∈ fs, x.1 ^ x.2 ∣ m) → prodF fs ∣ m
  | [], _, _ => one_dvd _
  | x :: r, h, hd => by
    simp only [copChain, Bool.and_eq_true, beq_iff_eq] at h
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h.1 (hd x List.mem_cons_self)
      (prodF_dvd m r h.2 (fun y hy => hd y (List.mem_cons_of_mem _ hy)))

/-- Pocklington's test: `F = prodF fs` divides `p - 1`, `F ^ 2 > p`, `a ^ (p - 1) ≡ 1`, and
`a ^ ((p - 1) / f) - 1` is coprime to `p` for each prime `f` of `fs`. -/
def pockOK (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  decide (3 ≤ p) && decide (p < 2 ^ 80) && (p - 1) % prodF fs == 0 &&
    decide (p < prodF fs * prodF fs) && fastPow p 80 a (p - 1) 1 == 1 && copChain fs &&
    fs.all (fun x => Nat.gcd (fastPow p 80 a ((p - 1) / x.1) 1 + p - 1) p == 1)

theorem pock_sound (p a : ℕ) (fs : List (ℕ × ℕ)) (h : pockOK p a fs = true)
    (hfs : ∀ x ∈ fs, x.1.Prime) : p.Prime := by
  simp only [pockOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h3, hbig⟩, hdiv⟩, hsq⟩, hpow⟩, hcop⟩, hall⟩ := h
  have hpm : ∀ k, k ≤ p - 1 → fastPow p 80 a k 1 = a ^ k % p := fun k hk => by
    rw [fastPow_eq, powMod_eq _ _ _ _ _ (by omega), one_mul]
  by_contra hnp
  have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hqp : p.minFac ∣ p := Nat.minFac_dvd p
  have hsq' : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have : Fact p.minFac.Prime := ⟨hq⟩
  have hmodq : ∀ k, k ≤ p - 1 → fastPow p 80 a k 1 ≡ a ^ k [MOD p.minFac] := fun k hk => by
    rw [hpm k hk]; exact (Nat.mod_modEq _ _).of_dvd hqp
  have hapow : (a : ZMod p.minFac) ^ (p - 1) = 1 := by
    have h1 : a ^ (p - 1) ≡ 1 [MOD p.minFac] := (hmodq _ le_rfl).symm.trans (by rw [hpow])
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1
    push_cast at h2
    exact h2
  have hne : (a : ZMod p.minFac) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hapow; exact zero_ne_one hapow
  have hoq : orderOf (a : ZMod p.minFac) ∣ p.minFac - 1 := ZMod.orderOf_dvd_card_sub_one hne
  have hop : orderOf (a : ZMod p.minFac) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hapow
  have key : ∀ x ∈ fs, x.1 ^ x.2 ∣ p.minFac - 1 := by
    intro x hx
    have hg := hall x hx
    obtain ⟨t, ht⟩ := hop
    have hnd : ¬ x.1 ∣ t := by
      rintro ⟨s, rfl⟩
      have hdivk : (p - 1) / x.1 = orderOf (a : ZMod p.minFac) * s := by
        rw [ht, show orderOf (a : ZMod p.minFac) * (x.1 * s) =
          (orderOf (a : ZMod p.minFac) * s) * x.1 by ring, Nat.mul_div_cancel _ (hfs x hx).pos]
      have hone : (a : ZMod p.minFac) ^ ((p - 1) / x.1) = 1 := by
        rw [hdivk, pow_mul, pow_orderOf_eq_one, one_pow]
      have h1 : a ^ ((p - 1) / x.1) ≡ 1 [MOD p.minFac] := by
        have hone' : ((a ^ ((p - 1) / x.1) : ℕ) : ZMod p.minFac) = ((1 : ℕ) : ZMod p.minFac) := by
          push_cast; exact hone
        exact (ZMod.natCast_eq_natCast_iff _ _ _).1 hone'
      have h2 := (hmodq _ (Nat.div_le_self _ _)).trans h1
      have h3 : fastPow p 80 a ((p - 1) / x.1) 1 + p - 1 ≡ 0 [MOD p.minFac] := by
        apply Nat.ModEq.add_right_cancel' 1
        rw [show fastPow p 80 a ((p - 1) / x.1) 1 + p - 1 + 1 =
          fastPow p 80 a ((p - 1) / x.1) 1 + p by omega]
        calc fastPow p 80 a ((p - 1) / x.1) 1 + p ≡ 1 + 0 [MOD p.minFac] :=
              h2.add ((Nat.modEq_zero_iff_dvd).2 hqp)
          _ = 0 + 1 := by ring
      have h4 := Nat.dvd_gcd ((Nat.modEq_zero_iff_dvd).1 h3) hqp
      rw [hg] at h4
      exact hq.one_lt.ne' (Nat.dvd_one.1 h4)
    have hcopt : Nat.Coprime (x.1 ^ x.2) t :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd (hfs x hx)).2 hnd)
    have h1 : x.1 ^ x.2 ∣ orderOf (a : ZMod p.minFac) * t :=
      ht ▸ (pow_dvd_prodF fs x hx).trans (Nat.dvd_of_mod_eq_zero hdiv)
    exact (hcopt.dvd_of_dvd_mul_right h1).trans hoq
  have hFq : prodF fs ∣ p.minFac - 1 := prodF_dvd _ fs hcop key
  have hFle : prodF fs ≤ p.minFac - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hFq
  have hm := Nat.mul_le_mul hFle hFle
  have h2 := hq.two_le
  have : (p.minFac - 1) * (p.minFac - 1) < p.minFac ^ 2 := by
    rw [pow_two]; exact Nat.mul_lt_mul'' (by omega) (by omega)
  omega

/-- Small primes by trial division (enough below `1024`). -/
def smallOK (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < 1024) &&
    (List.range 32).all (fun d => decide (d < 2) || decide (p < d * d) || p % d != 0)

theorem small_sound (p : ℕ) (h : smallOK p = true) : p.Prime := by
  simp only [smallOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, h6⟩, hall⟩ := h
  by_contra hnp
  have hq := Nat.minFac_prime (show p ≠ 1 by omega)
  have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : p.minFac < 32 := by
    by_contra hc; push Not at hc
    have : 32 * 32 ≤ p.minFac * p.minFac := Nat.mul_le_mul hc hc
    rw [pow_two] at hsq; omega
  rcases hall p.minFac hlt with (h | h) | h
  · exact absurd hq.two_le (by omega)
  · rw [pow_two] at hsq; omega
  · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

/-- Entries checked in order; every factor is a small prime or an earlier entry (`acc`). -/
def seqOK : List (ℕ × ℕ × List (ℕ × ℕ)) → List ℕ → Bool
  | [], _ => true
  | x :: r, acc => pockOK x.1 x.2.1 x.2.2 && x.2.2.all (fun f => smallOK f.1 || acc.contains f.1) &&
      seqOK r (x.1 :: acc)

theorem seq_sound : ∀ (L : List (ℕ × ℕ × List (ℕ × ℕ))) (acc : List ℕ), seqOK L acc = true →
    (∀ p ∈ acc, p.Prime) → ∀ x ∈ L, x.1.Prime
  | [], _, _, _ => fun _ hx => absurd hx List.not_mem_nil
  | x :: r, acc, h, hacc => by
    simp only [seqOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem] at h
    obtain ⟨⟨hp, hfs⟩, hr⟩ := h
    have hx : x.1.Prime := pock_sound _ _ _ hp (fun f hf => (hfs f hf).elim (small_sound _) (hacc _))
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact seq_sound r (x.1 :: acc) hr (fun p hp => (List.mem_cons.1 hp).elim (· ▸ hx) (hacc p)) y hy

/-- Digit product times `a`, stopping at the first zero digit; `f` bounds the number of digits. -/
def fastProd (f : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun n a => Nat.mul a (digitProd n))
    (fun _ ih n a => bif Nat.beq n 0 then a else bif Nat.beq (Nat.mod n 10) 0 then 0
      else ih (Nat.div n 10) (Nat.mul a (Nat.mod n 10))) f

theorem digitProd_step {n : ℕ} (h : n ≠ 0) : digitProd n = n%10*digitProd (n/10) := by
  unfold digitProd
  rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero h), List.prod_cons]

theorem fastProd_eq (f : ℕ) : ∀ n a : ℕ, fastProd f n a = a*digitProd n := by
  induction f with
  | zero => intro n a; rfl
  | succ f ih =>
    intro n a
    change (bif Nat.beq n 0 then a else bif Nat.beq (Nat.mod n 10) 0 then 0
      else fastProd f (Nat.div n 10) (Nat.mul a (Nat.mod n 10))) = _
    by_cases h : n = 0
    · subst h; change a = a*digitProd 0; simp [digitProd]
    · rw [beq_false h, cond_false, digitProd_step h]
      by_cases h2 : n%10 = 0
      · rw [show Nat.beq (Nat.mod n 10) 0 = true by change Nat.beq (n%10) 0 = true; rw [h2]; rfl, cond_true, h2]
        simp
      · rw [show Nat.beq (Nat.mod n 10) 0 = false from beq_false h2, cond_false, ih]
        change a*(n%10)*digitProd (n/10) = _
        rw [mul_assoc]

/-- Digit products of the three-digit blocks, ten bits each. -/
def packed3 : ℕ := 0xb66888dde6655443cca214400a22407e1b05a12036090120008ddf86e57a4ecfc2f47e0fc00799b05e944438d82886c0d800655684ed0e384b421c5a0b400511203f0d82d0901b048090003ccd82f4a221c6c1443606c00288901f86c168480d82404800144480fc360b42406c12024000000000000000000000000000a22407e1b05a120360901200090200701805010030080100007e1c062150460e02a0700e0006c180541203c0c0240600c0005a140460f0320a01e0500a00048100380c0280801804008000360c02a0901e0601203006000240801c060140400c02004000120400e0300a020060100200000000000000000000000000008ddf86e57a4ecfc2f47e0fc007e1c062150460e02a0700e0006e58855d263d4c424c620c4005e950498fc348a81f8540a8004ed183d4d22bc8c1a44608c003f0e0310a82307015038070002f4a824c7e1a4540fc2a054001f87018854118380a81c038000fc380c42a08c1c0540e01c000000000000000000000000000799b05e944438d82886c0d8006c180541203c0c0240600c0005e950498fc348a81f8540a800511203f0d82d0901b04809000438f0348b4258781683c07800360c02a0901e0601203006000288901f86c168480d824048001b060150480f03009018030000d8300a824078180480c018000000000000000000000000000655684ed0e384b421c5a0b4005a140460f0320a01e0500a0004ed183d4d22bc8c1a44608c00438f0348b4258781683c07800384c82bc961f46412c32064002d0a023078190500f0280500021c781a45a12c3c0b41e03c00168501183c0c82807814028000b42808c1e0641403c0a014000000000000000000000000000511203f0d82d0901b0480900048100380c02808018040080003f0e0310a8230701503807000360c02a0901e06012030060002d0a023078190500f02805000240801c060140400c020040001b060150480f0300901803000120400e0300a0200601002000090200701805010030080100000000000000000000000000003ccd82f4a221c6c1443606c00360c02a0901e06012030060002f4a824c7e1a4540fc2a05400288901f86c168480d8240480021c781a45a12c3c0b41e03c001b060150480f0300901803000144480fc360b42406c12024000d8300a824078180480c0180006c180541203c0c0240600c000000000000000000000000000288901f86c168480d82404800240801c060140400c020040001f87018854118380a81c038001b060150480f0300901803000168501183c0c8280781402800120400e0300a02006010020000d8300a824078180480c018000902007018050100300801000048100380c0280801804008000000000000000000000000000144480fc360b42406c1202400120400e0300a02006010020000fc380c42a08c1c0540e01c000d8300a824078180480c018000b42808c1e0641403c0a01400090200701805010030080100006c180541203c0c0240600c00048100380c0280801804008000240801c060140400c020040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def triple (r : ℕ) : ℕ := Nat.mod (Nat.shiftRight packed3 (Nat.mul 10 r)) 1024

theorem triple_table : (List.range 1000).all (fun r => Nat.beq (triple r) ((r%10)*((r/10%10)*(r/100)))) = true := by
  decide +kernel

/-- `fastProd` on three digits per step. -/
def blockProd (f : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun n a => Nat.mul a (digitProd n))
    (fun _ ih n a => bif Nat.ble 1000 n then
        (bif Nat.beq (triple (Nat.mod n 1000)) 0 then 0
          else ih (Nat.div n 1000) (Nat.mul a (triple (Nat.mod n 1000))))
      else fastProd 4 n a) f

theorem blockProd_eq (f : ℕ) : ∀ n a : ℕ, blockProd f n a = a*digitProd n := by
  induction f with
  | zero => intro n a; rfl
  | succ f ih =>
    intro n a
    change (bif Nat.ble 1000 n then (bif Nat.beq (triple (n%1000)) 0 then 0
      else blockProd f (n/1000) (a*triple (n%1000))) else fastProd 4 n a) = _
    by_cases h : 1000 ≤ n
    · have key : digitProd n = triple (n%1000)*digitProd (n/1000) := by
        have t := List.all_eq_true.mp triple_table (n%1000) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
        rw [Nat.eq_of_beq_eq_true t, digitProd_step (by omega : n≠0), digitProd_step (by omega : n/10≠0),
          digitProd_step (by omega : n/10/10≠0), show n%1000%10 = n%10 by omega,
          show n%1000/10%10 = n/10%10 by omega, show n%1000/100 = n/10/10%10 by omega,
          show n/10/10/10 = n/1000 by omega]
        ring
      rw [Nat.ble_eq_true_of_le h, cond_true]
      by_cases z : triple (n%1000) = 0
      · rw [key, z]; simp
      · rw [beq_false z, cond_false, ih, key, mul_assoc]
    · rw [ble_false h, cond_false, fastProd_eq]

/-- Sum of `g (a*p^i)` over `i≤k`. -/
def powSum (g : ℕ → ℕ) (p : ℕ) : ℕ → ℕ → ℕ
  | 0, a => g a
  | k+1, a => Nat.add (g a) (powSum g p k (Nat.mul a p))

/-- Sum of the digit products of `a*d` over the products `d` of the listed prime powers. -/
def divSum : List (ℕ × ℕ) → ℕ → ℕ
  | [], a => fastProd 30 a 1
  | x :: r, a => powSum (divSum r) x.1 x.2 a

theorem powSum_eq (g : ℕ → ℕ) (p : ℕ) : ∀ k a : ℕ, powSum g p k a = ∑ i∈range (k+1), g (a*p^i)
  | 0, a => by simp [powSum]
  | k+1, a => by
    rw [sum_range_succ', powSum]
    change g a + powSum g p k (a*p) = _
    rw [powSum_eq g p k (a*p), add_comm]
    congr 1
    · exact sum_congr rfl (fun i _ => by rw [pow_succ', mul_assoc])
    · simp

theorem divSum_bound : ∀ (L : List (ℕ × ℕ)) (a : ℕ), (∀ x∈L, x.1.Prime) →
    ∑ d∈(prodF L).divisors, digitProd (a*d) ≤ divSum L a
  | [], a, _ => by simp [prodF, divSum, fastProd_eq]
  | x :: r, a, h => by
    have hp : x.1.Prime := h x List.mem_cons_self
    have hr : ∀ y∈r, y.1.Prime := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have sub : (prodF (x :: r)).divisors ⊆
        (range (x.2+1) ×ˢ (prodF r).divisors).image (fun y => x.1^y.1*y.2) := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := Nat.mem_divisors.mp hd
      rw [prodF] at hd1 hd2
      obtain ⟨u, v, hu, hv, rfl⟩ := (Nat.dvd_mul).mp hd1
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
      exact mem_image.mpr ⟨(i, v), mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),
        Nat.mem_divisors.mpr ⟨hv, (Nat.mul_ne_zero_iff.mp hd2).2⟩⟩, rfl⟩
    calc _ ≤ _ := sum_le_sum_of_subset sub
      _ ≤ ∑ y∈range (x.2+1) ×ˢ (prodF r).divisors, digitProd (a*(x.1^y.1*y.2)) :=
        sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ = ∑ i∈range (x.2+1), ∑ e∈(prodF r).divisors, digitProd (a*(x.1^i*e)) := sum_product _ _ _
      _ ≤ ∑ i∈range (x.2+1), divSum r (a*x.1^i) := by
        apply sum_le_sum
        intro i _
        refine le_trans (le_of_eq ?_) (divSum_bound r (a*x.1^i) hr)
        exact sum_congr rfl (fun e _ => by rw [mul_assoc])
      _ = _ := by rw [divSum, powSum_eq]

/-- Pocklington certificates of the large primes used below, in dependency order. -/
def certs : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (1321, 3, [(11, 1), (5, 1)]),
  (4363, 2, [(727, 1)]),
  (1428571, 2, [(37, 1), (13, 1), (11, 1)]),
  (1667, 2, [(17, 1), (7, 2)]),
  (4999, 3, [(17, 1), (7, 2)]),
  (1297, 2, [(3, 4)]),
  (77101, 7, [(257, 1), (5, 2)]),
  (16001, 3, [(5, 3), (2, 7)]),
  (672043, 2, [(16001, 1)]),
  (83333333, 2, [(672043, 1)]),
  (2251, 2, [(5, 3)]),
  (6257, 2, [(23, 1), (17, 1)]),
  (2381, 2, [(17, 1), (7, 1)]),
  (49999, 2, [(641, 1)]),
  (1087, 2, [(181, 1)]),
  (769230769, 2, [(1087, 1), (641, 1)]),
  (7477, 2, [(89, 1)]),
  (21433, 2, [(47, 1), (19, 1)]),
  (85733, 2, [(21433, 1)]),
  (20959, 2, [(499, 1)]),
  (14033, 2, [(877, 1)]),
  (5882352941, 2, [(20959, 1), (14033, 1)]),
  (166667, 2, [(499, 1)]),
  (2753, 3, [(43, 1), (2, 6)]),
  (5507, 2, [(2753, 1)]),
  (56393, 2, [(53, 1), (19, 1)]),
  (112787, 2, [(56393, 1)]),
  (181587071, 2, [(112787, 1)]),
  (2161, 2, [(5, 1), (3, 3)]),
  (3461923, 2, [(2161, 1)]),
  (2679528403, 2, [(3461923, 1)]),
  (9421, 2, [(157, 1)]),
  (56527, 2, [(9421, 1)]),
  (3610339, 2, [(881, 1), (683, 1)]),
  (35461, 2, [(197, 1)]),
  (4999999, 2, [(4363, 1)]),
  (25873, 2, [(11, 1), (7, 2)]),
  (1171, 2, [(13, 1), (5, 1)]),
  (119189511323, 2, [(25873, 1), (1171, 1)]),
  (1657, 3, [(23, 1), (3, 2)]),
  (357913, 2, [(1657, 1)]),
  (19388863037, 2, [(357913, 1)]),
  (271444082519, 2, [(19388863037, 1)]),
  (2131, 2, [(71, 1)]),
  (3733, 2, [(311, 1)]),
  (1499, 2, [(107, 1)]),
  (209861, 2, [(1499, 1)]),
  (1187, 2, [(593, 1)]),
  (5009, 2, [(313, 1)]),
  (310559, 2, [(5009, 1)]),
  (19661, 2, [(983, 1)]),
  (39323, 2, [(19661, 1)]),
  (45177491, 2, [(439, 1), (251, 1)]),
  (322249, 2, [(463, 1), (29, 1)]),
  (1989224609, 2, [(227, 1), (71, 1), (29, 1)]),
  (99999999999999997, 2, [(1989224609, 1)]),
  (3943, 2, [(73, 1)]),
  (3547, 2, [(197, 1)]),
  (723589, 2, [(3547, 1)]),
  (1283, 2, [(641, 1)]),
  (1217, 3, [(19, 1), (2, 6)]),
  (949261, 2, [(1217, 1)]),
  (1481, 2, [(37, 1), (5, 1)]),
  (17469877, 2, [(1481, 1), (983, 1)]),
  (437959, 2, [(839, 1)]),
  (1751837, 2, [(437959, 1)]),
  (14353121, 2, [(823, 1), (109, 1)]),
  (2095555667, 2, [(14353121, 1)]),
  (9431, 2, [(41, 1), (23, 1)]),
  (9689, 2, [(173, 1)]),
  (77513, 2, [(9689, 1)]),
  (155027, 2, [(77513, 1)]),
  (2027, 2, [(1013, 1)]),
  (9486361, 2, [(2027, 1), (13, 1)]),
  (1666666667, 2, [(49999, 1)]),
  (19031, 2, [(173, 1)]),
  (859249, 2, [(17, 1), (13, 1), (3, 5)]),
  (30773, 3, [(157, 1), (7, 2)]),
  (61547, 2, [(30773, 1)]),
  (492377, 2, [(61547, 1)]),
  (265883581, 2, [(492377, 1)]),
  (2839601, 2, [(229, 1), (31, 1)]),
  (1726477409, 2, [(2839601, 1)]),
  (24979, 2, [(181, 1)]),
  (2697733, 2, [(24979, 1)]),
  (48267838837, 2, [(2697733, 1)]),
  (1823, 2, [(911, 1)]),
  (1164288119, 2, [(1823, 1), (19, 1)]),
  (4507, 2, [(751, 1)]),
  (892387, 2, [(4507, 1)]),
  (1925771147, 2, [(892387, 1)]),
  (858893931563, 2, [(1925771147, 1)])]

/-- Factorisations of `10^K-4` and `10^K-3`. -/
def rows : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) := [
  (5, [(2, 2), (3, 1), (13, 1), (641, 1)],
    [(19, 2), (277, 1)]),
  (6, [(2, 2), (3, 1), (167, 1), (499, 1)],
    [(757, 1), (1321, 1)]),
  (7, [(2, 2), (3, 1), (191, 1), (4363, 1)],
    [(7, 1), (1428571, 1)]),
  (8, [(2, 2), (3, 1), (1667, 1), (4999, 1)],
    [(1297, 1), (77101, 1)]),
  (9, [(2, 2), (3, 1), (83333333, 1)],
    [(71, 1), (2251, 1), (6257, 1)]),
  (10, [(2, 2), (3, 1), (7, 1), (2381, 1), (49999, 1)],
    [(13, 1), (769230769, 1)]),
  (11, [(2, 2), (3, 1), (13, 1), (7477, 1), (85733, 1)],
    [(17, 1), (5882352941, 1)]),
  (12, [(2, 2), (3, 1), (31, 1), (127, 2), (166667, 1)],
    [(5507, 1), (181587071, 1)]),
  (13, [(2, 2), (3, 1), (311, 1), (2679528403, 1)],
    [(7, 2), (56527, 1), (3610339, 1)]),
  (14, [(2, 2), (3, 1), (47, 1), (35461, 1), (4999999, 1)],
    [(839, 1), (119189511323, 1)]),
  (15, [(2, 2), (3, 1), (307, 1), (271444082519, 1)],
    [(599, 1), (2131, 1), (3733, 1), (209861, 1)]),
  (16, [(2, 2), (3, 1), (7, 1), (19, 1), (23, 1), (739, 1), (1187, 1), (310559, 1)],
    [(13, 1), (433, 1), (39323, 1), (45177491, 1)]),
  (17, [(2, 2), (3, 1), (13, 1), (322249, 1), (1989224609, 1)],
    [(99999999999999997, 1)]),
  (18, [(2, 2), (3, 1), (43, 1), (691, 1), (983, 1), (3943, 1), (723589, 1)],
    [(47, 1), (1283, 1), (949261, 1), (17469877, 1)]),
  (19, [(2, 2), (3, 1), (227, 1), (1751837, 1), (2095555667, 1)],
    [(7, 1), (103, 1), (9431, 1), (155027, 1), (9486361, 1)]),
  (20, [(2, 2), (3, 1), (17, 1), (14033, 1), (20959, 1), (1666666667, 1)],
    [(23, 1), (19031, 1), (859249, 1), (265883581, 1)]),
  (21, [(2, 2), (3, 1), (1726477409, 1), (48267838837, 1)],
    [(1164288119, 1), (858893931563, 1)])]

def primesOK (L : List (ℕ × ℕ)) : Bool :=
  L.all fun f => smallOK f.1 || (certs.map Prod.fst).contains f.1

def rowOK (x : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) : Bool :=
  Nat.beq (prodF x.2.1) (10^x.1-4) && Nat.beq (prodF x.2.2) (10^x.1-3) && primesOK x.2.1 && primesOK x.2.2 &&
    Nat.blt (3*divSum x.2.1 1) (4*9^x.1) && Nat.blt (3*divSum x.2.2 1) (4*9^x.1)

def certs_ok : PLift (seqOK certs [] = true) := ⟨by decide +kernel⟩
def rows_ok : PLift (rows.all rowOK = true) := ⟨by decide +kernel⟩

theorem primes_of_ok {L : List (ℕ × ℕ)} (h : primesOK L = true) : ∀ x∈L, x.1.Prime := by
  intro x hx
  rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp h x hx) with h | h
  · exact small_sound _ h
  · obtain ⟨y, hy, e⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
    exact e ▸ seq_sound certs [] certs_ok.down (fun _ hp => absurd hp List.not_mem_nil) y hy

theorem factored_bound {L : List (ℕ × ℕ)} (h : primesOK L = true) : digitProductSum (prodF L) ≤ divSum L 1 := by
  have := divSum_bound L 1 (primes_of_ok h)
  change ∑ d∈(prodF L).divisors, digitProd d ≤ _
  simpa only [one_mul] using this

theorem initial {K : ℕ} (five : 5≤K) (cap : K≤21) :
    3*digitProductSum (10^K-4) < 4*9^K ∧ 3*digitProductSum (10^K-3) < 4*9^K := by
  have mem : K∈rows.map Prod.fst := by
    have : ∀ k∈Icc 5 21, k∈rows.map Prod.fst := by decide +kernel
    exact this K (mem_Icc.mpr ⟨five, cap⟩)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  have h := List.all_eq_true.mp rows_ok.down x hx
  simp only [rowOK, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have a := factored_bound h3
  have b := factored_bound h4
  rw [h1] at a
  rw [h2] at b
  omega

/-- Balanced sum of the digit products of `10^22/q` over `2^d` consecutive `q`. -/
def blockSum (d : ℕ) : ℕ → ℕ :=
  Nat.rec (fun q => blockProd 9 (Nat.div 10000000000000000000000 q) 1)
    (fun d ih q => Nat.add (ih q) (ih (Nat.add q (Nat.pow 2 d)))) d

theorem blockSum_eq (d : ℕ) : ∀ q : ℕ, blockSum d q = ∑ i∈range (2^d), digitProd (10^22/(q+i)) := by
  induction d with
  | zero =>
    intro q
    rw [show blockSum 0 q = blockProd 9 (10000000000000000000000/q) 1 from rfl, blockProd_eq]
    simp
  | succ d ih =>
    intro q
    change blockSum d q + blockSum d (q+2^d) = _
    rw [ih, ih, pow_succ 2 d, mul_two, sum_range_add]
    simp only [add_assoc]

def chunk0 : PLift (Nat.ble (blockSum 13 (8192*0)) 1044393359726043847 = true) := ⟨by decide +kernel⟩
def chunk1 : PLift (Nat.ble (blockSum 13 (8192*1)) 26354329750555178 = true) := ⟨by decide +kernel⟩
def chunk2 : PLift (Nat.ble (blockSum 13 (8192*2)) 3470597793890920 = true) := ⟨by decide +kernel⟩
def chunk3 : PLift (Nat.ble (blockSum 13 (8192*3)) 4704212969756445 = true) := ⟨by decide +kernel⟩
def chunk4 : PLift (Nat.ble (blockSum 13 (8192*4)) 2706416492570768 = true) := ⟨by decide +kernel⟩
def chunk5 : PLift (Nat.ble (blockSum 13 (8192*5)) 666366778334126 = true) := ⟨by decide +kernel⟩
def chunk6 : PLift (Nat.ble (blockSum 13 (8192*6)) 1748310189535751 = true) := ⟨by decide +kernel⟩
def chunk7 : PLift (Nat.ble (blockSum 13 (8192*7)) 1172514781306845 = true) := ⟨by decide +kernel⟩
def chunk8 : PLift (Nat.ble (blockSum 13 (8192*8)) 1537353490105307 = true) := ⟨by decide +kernel⟩
def chunk9 : PLift (Nat.ble (blockSum 13 (8192*9)) 561278408964354 = true) := ⟨by decide +kernel⟩
def chunk10 : PLift (Nat.ble (blockSum 13 (8192*10)) 190755497886005 = true) := ⟨by decide +kernel⟩
def chunk11 : PLift (Nat.ble (blockSum 13 (8192*11)) 0 = true) := ⟨by decide +kernel⟩
def chunk12 : PLift (Nat.ble (blockSum 13 (8192*12)) 2462481675971253 = true) := ⟨by decide +kernel⟩

def blockPart (u : ℕ) : ℕ := ∑ i∈range 8192, digitProd (10^22/(8192*u+i))

theorem block_le {u v : ℕ} (h : Nat.ble (blockSum 13 (8192*u)) v = true) : blockPart u ≤ v := by
  have e := blockSum_eq 13 (8192*u)
  rw [show 2^13 = 8192 by norm_num] at e
  exact (le_of_eq e.symm).trans (Nat.le_of_ble_eq_true h)

theorem block_split (m : ℕ) : ∑ q∈range (8192*m), digitProd (10^22/q) = ∑ u∈range m, blockPart u := by
  induction m with
  | zero => simp
  | succ m ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ blockPart m]; rfl

theorem head_table : ∑ q∈range 106496, digitProd (10^22/q) ≤ 1089967977554920799 := by
  have s := block_split 13
  rw [show 8192*13 = 106496 by norm_num] at s
  have expand : ∀ F : ℕ → ℕ, ∑ u∈range 13, F u = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 + F 8 + F 9 + F 10 + F 11 + F 12 := by
    intro F; simp only [sum_range_succ, sum_range_zero, Nat.zero_add]
  rw [s, expand]
  exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (block_le chunk0.down) (block_le chunk1.down)) (block_le chunk2.down)) (block_le chunk3.down)) (block_le chunk4.down)) (block_le chunk5.down)) (block_le chunk6.down)) (block_le chunk7.down)) (block_le chunk8.down)) (block_le chunk9.down)) (block_le chunk10.down)) (block_le chunk11.down)) (block_le chunk12.down)) (by norm_num)

/-- For a cofactor `q≥5` the quotient starts with the digits of `10^22/q`. -/
theorem quotient_digits {K n c q : ℕ} (late : 22≤K) (split : n+c=10^K) (small : c<5) (large : 5≤q) (div : q∣n) :
    digitProd (n/q) ≤ digitProd (10^22/q)*9^(K-22) := by
  obtain ⟨d, rfl⟩ := div
  have q0 : 0<q := by omega
  have e : 10^K/q = d := by
    rw [← split, Nat.mul_add_div q0, Nat.div_eq_of_lt (by omega), add_zero]
  rw [Nat.mul_div_cancel_left d q0]
  refine (digitProd_suffix_bound d (K-22)).trans (le_of_eq ?_)
  have p : 10^K = 10^22*10^(K-22) := by rw [← pow_add]; congr 1; omega
  rw [← e, Nat.div_div_eq_div_mul, mul_comm q, ← Nat.div_div_eq_div_mul, p,
    Nat.mul_div_cancel _ (by positivity)]

theorem head_bound {K n c : ℕ} (late : 22≤K) (split : n+c=10^K) (small : c<5) :
    ∑ q∈n.divisors with q<10^5, digitProd (n/q) ≤
      (∑ q∈range 5, if q∣n then digitProd (n/q) else 0) + 1089967977554920799*9^(K-22) := by
  have sub : (n.divisors.filter fun q => q<10^5) ⊆ range 106496 := by
    intro q hq
    have := (mem_filter.mp hq).2
    exact mem_range.mpr (by omega)
  have point : ∀ q∈n.divisors.filter (fun q => q<10^5), digitProd (n/q) ≤
      (if q<5 then (if q∣n then digitProd (n/q) else 0) else 0) + digitProd (10^22/q)*9^(K-22) := by
    intro q hq
    have div := Nat.dvd_of_mem_divisors (mem_filter.mp hq).1
    by_cases h : q<5
    · rw [if_pos h, if_pos div]; exact Nat.le_add_right _ _
    · rw [if_neg h, Nat.zero_add]; exact quotient_digits late split small (by omega) div
  refine ((sum_le_sum point).trans (sum_le_sum_of_subset sub)).trans ?_
  rw [sum_add_distrib, ← sum_mul]
  refine Nat.add_le_add (le_of_eq ?_) (Nat.mul_le_mul_right _ head_table)
  rw [← sum_filter]
  exact sum_congr (by ext q; simp only [mem_filter, mem_range]; omega) (fun _ _ => rfl)

theorem total_split (n : ℕ) : digitProductSum n =
    (∑ q∈n.divisors with q<10^5, digitProd (n/q)) + recordBand n 5 + recordBand n 6 + recordTail n 7 := by
  have h := sum_filter_add_sum_filter_not n.divisors (fun q => q<10^5) (fun q => digitProd (n/q))
  simp only [not_lt] at h
  have t : digitProductSum n = ∑ q∈n.divisors, digitProd (n/q) :=
    (Nat.sum_divisorsAntidiagonal (fun d _ => digitProd d)).symm.trans
      (Nat.sum_divisorsAntidiagonal' (fun d _ => digitProd d))
  have r : ∑ q∈n.divisors with 10^5≤q, digitProd (n/q) = recordTail n 5 := rfl
  have a : recordTail n 5 = recordBand n 5 + recordTail n 6 := record_tail_split n 5
  have b : recordTail n 6 = recordBand n 6 + recordTail n 7 := record_tail_split n 6
  rw [r] at h
  omega

/-- Digit product from the first digits. -/
theorem lead_bound {d s a v : ℕ} (h : d/10^s = a) (e : digitProd a = v) : digitProd d ≤ v*9^s := by
  have := digitProd_suffix_bound d s
  rwa [h, e] at this

theorem ends_with {a d s v b : ℕ} (d0 : d<10) (b0 : 0<b) (h : b/10^s = a) (e : digitProd a = v) :
    digitProd (b*10+d) ≤ d*(v*9^s) := by
  rw [digitProd_append b0 d0]
  exact Nat.mul_le_mul_left d (lead_bound h e)

theorem four_two (Y : ℕ) (h : 0<Y) : (100*Y-4)/2 = (5*Y-1)*10+8 ∧ (5*Y-1)/Y = 4 :=
  ⟨by omega, Nat.div_eq_of_lt_le (by omega) (by omega)⟩

theorem four_four (Y : ℕ) (h : 0<Y) : (100*Y-4)/4/Y = 24 :=
  Nat.div_eq_of_lt_le (by omega) (by omega)

theorem four_three (Z : ℕ) (h : 4≤Z) : (100000*Z-4)/3/Z = 33333 :=
  Nat.div_eq_of_lt_le (by omega) (by omega)

theorem sum_four (z F h d1 d2 d3 d4 b5 b6 b7 : ℕ) (total : F = h+b5+b6+b7)
    (head : h ≤ d1+d2+d3+d4+1089967977554920799*z) (q1 : d1 ≤ 6*(1*(109418989131512359209*z))) (q2 : d2 ≤ 8*(4*(12157665459056928801*z)))
    (q3 : d3 ≤ 243*(16677181699666569*z)) (q4 : d4 ≤ 8*(12157665459056928801*z)) (c5 : 10000*b5 ≤ 686*(984770902183611232881*z))
    (c6 : 10000*b6 ≤ 269*(984770902183611232881*z)) (c7 : 1000*b7 < 26*(984770902183611232881*z)) : 3*F < 4*(984770902183611232881*z) := by
  omega

theorem sum_three (z F h d1 b5 b6 b7 : ℕ) (total : F = h+b5+b6+b7)
    (head : h ≤ d1+1089967977554920799*z) (q1 : d1 ≤ 7*(1*(109418989131512359209*z))) (c5 : 10000*b5 ≤ 343*(984770902183611232881*z))
    (c6 : 10000*b6 ≤ 135*(984770902183611232881*z)) (c7 : 1000*b7 < 81*(984770902183611232881*z)) : 3*F < 4*(984770902183611232881*z) := by
  omega

theorem small_sum (n : ℕ) (n0 : n≠0) : (∑ q∈range 5, if q∣n then digitProd (n/q) else 0) =
    digitProd (n/1) + (if 2∣n then digitProd (n/2) else 0) + (if 3∣n then digitProd (n/3) else 0) +
      (if 4∣n then digitProd (n/4) else 0) := by
  have expand : ∀ F : ℕ → ℕ, ∑ u∈range 5, F u = F 0 + F 1 + F 2 + F 3 + F 4 := by
    intro F; simp only [sum_range_succ, sum_range_zero, Nat.zero_add]
  rw [expand, if_neg (by rwa [zero_dvd_iff]), if_pos (one_dvd n), Nat.zero_add]

theorem nine_pow (t s c : ℕ) (h : 9^s = c) : 9^(t+s) = c*9^t := by rw [pow_add, h, mul_comm]

theorem late_four {K : ℕ} (late : 22≤K) : 3*digitProductSum (10^K-4) < 4*9^K := by
  obtain ⟨t, rfl⟩ : ∃ t, K = t+22 := ⟨K-22, Nat.eq_add_of_sub_eq late rfl⟩
  have X0 : 0<10^(t+21) := by positivity
  have Y0 : 0<10^(t+20) := by positivity
  have Z0 : 4≤10^(t+17) := (by decide : 4≤10^1).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have p1 : 10^(t+22) = 10*10^(t+21) := pow_succ' 10 (t+21)
  have p2 : 10^(t+22) = 100*10^(t+20) := by rw [show t+22 = 2+(t+20) by omega, pow_add]; norm_num
  have p5 : 10^(t+22) = 100000*10^(t+17) := by rw [show t+22 = 5+(t+17) by omega, pow_add]; norm_num
  have ten : 10^(t+20) = 10*10^(t+19) := pow_succ' 10 (t+19)
  have W0 : 0<10^(t+19) := by positivity
  have bounds : 10^(t+22)-4+4 = 10^(t+22) ∧ 10^(t+21) ≤ 10^(t+22)-4 ∧ 10^(t+22)-4 < 10^(t+22) ∧
      (10^(t+22)-4)%40 = 36 ∧ (10^(t+22)-4)/4%10 = 9 ∧ 10^(t+22)-4 = 4*((10^(t+22)-4)/4) ∧
      2∣10^(t+22)-4 ∧ 4∣10^(t+22)-4 ∧ 10^(t+22)-4≠0 := by
    rw [p1] at p2 ⊢
    rw [ten] at p2
    generalize 10^(t+21) = X at *
    generalize 10^(t+19) = W at *
    clear p1 p5 ten Y0 Z0
    omega
  have q1 : digitProd ((10^(t+22)-4)/1) ≤ 6*(1*9^(t+21)) := by
    have e : (10*10^(t+21)-4)/1 = (10^(t+21)-1)*10+6 := by
      generalize 10^(t+21) = X at X0 ⊢; clear p1 p2 p5 ten Y0 Z0 bounds; omega
    rw [p1, e]
    refine ends_with (a := 0) (by decide) ?_ (Nat.div_eq_of_lt (Nat.sub_lt X0 (by decide))) (by norm_num [digitProd])
    exact Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide))
  have q2 : digitProd ((10^(t+22)-4)/2) ≤ 8*(4*9^(t+20)) := by
    obtain ⟨e, f⟩ := four_two _ Y0
    rw [p2, e]
    exact ends_with (by decide) (Nat.sub_pos_of_lt (by linarith)) f (by norm_num [digitProd])
  have q4 : digitProd ((10^(t+22)-4)/4) ≤ 8*9^(t+20) := by
    rw [p2]; exact lead_bound (four_four _ Y0) (by norm_num [digitProd])
  have q3 : digitProd ((10^(t+22)-4)/3) ≤ 243*9^(t+17) := by
    rw [p5]; exact lead_bound (four_three _ Z0) (by norm_num [digitProd])
  clear p1 p2 p5 ten X0 Y0 Z0 W0
  generalize 10^(t+22)-4 = n at *
  obtain ⟨split, lo, hi, e40, e10, four, d2, d4, n0⟩ := bounds
  have cop : (10:ℕ).Coprime (n/4) := by
    change Nat.gcd 10 (n/4) = 1
    rw [Nat.gcd_rec 10 (n/4), e10]; decide
  have head := head_bound late split (by decide)
  have b5 := CoprimeCofactor.band (j := 5) (g := 4) (rate := 686) (K := t+22) (Nat.le_add_left 19 (t+3)) (by decide) lo hi (by decide)
    four cop (by decide +kernel)
  have b6 := CoprimeCofactor.band (j := 6) (g := 4) (rate := 269) (K := t+22) (Nat.le_add_left 22 t) (by decide) lo hi (by decide)
    four cop (by decide +kernel)
  have b7 := CoprimeSeven4.ending (K := t+22) (Nat.le_add_left 16 (t+6)) lo hi (Or.inr e40)
  rw [small_sum n n0, if_pos d2, if_pos d4, Nat.add_sub_cancel] at head
  have h3 : (if 3∣n then digitProd (n/3) else 0) ≤ digitProd (n/3) := by
    by_cases h : 3∣n
    · rw [if_pos h]
    · rw [if_neg h]; exact Nat.zero_le _
  rw [nine_pow t 21 109418989131512359209 (by norm_num)] at q1
  rw [nine_pow t 20 12157665459056928801 (by norm_num)] at q2 q4
  rw [nine_pow t 17 16677181699666569 (by norm_num)] at q3
  rw [nine_pow t 22 984770902183611232881 (by norm_num)] at b5 b6 b7 ⊢
  exact sum_four _ _ _ _ _ _ _ _ _ _ (total_split n) head q1 q2 (h3.trans q3) q4 b5 b6 b7

theorem late_three {K : ℕ} (late : 22≤K) : 3*digitProductSum (10^K-3) < 4*9^K := by
  obtain ⟨t, rfl⟩ : ∃ t, K = t+22 := ⟨K-22, Nat.eq_add_of_sub_eq late rfl⟩
  have X0 : 0<10^(t+21) := by positivity
  have p1 : 10^(t+22) = 10*10^(t+21) := pow_succ' 10 (t+21)
  have p2 : 10^(t+21) = 10*10^(t+20) := pow_succ' 10 (t+20)
  have m3 : 10^(t+22)%3 = 1 := by rw [Nat.pow_mod]; norm_num
  have bounds : 10^(t+22)-3+3 = 10^(t+22) ∧ 10^(t+21) ≤ 10^(t+22)-3 ∧ 10^(t+22)-3 < 10^(t+22) ∧
      (10^(t+22)-3)%10 = 7 ∧ ¬ 2∣10^(t+22)-3 ∧ ¬ 3∣10^(t+22)-3 ∧ ¬ 4∣10^(t+22)-3 ∧ 10^(t+22)-3≠0 := by
    rw [p1] at m3 ⊢
    rw [p2] at m3 X0 ⊢
    generalize 10^(t+20) = X at *
    clear p1 p2
    omega
  have q1 : digitProd ((10^(t+22)-3)/1) ≤ 7*(1*9^(t+21)) := by
    have e : (10*10^(t+21)-3)/1 = (10^(t+21)-1)*10+7 := by
      generalize 10^(t+21) = X at X0 ⊢; clear p1 p2 m3 bounds; omega
    rw [p1, e]
    refine ends_with (a := 0) (by decide) ?_ (Nat.div_eq_of_lt (Nat.sub_lt X0 (by decide))) (by norm_num [digitProd])
    exact Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide))
  clear p1 p2 X0 m3
  generalize 10^(t+22)-3 = n at *
  obtain ⟨split, lo, hi, e10, d2, d3, d4, n0⟩ := bounds
  have cop : (10:ℕ).Coprime n := by
    change Nat.gcd 10 n = 1
    rw [Nat.gcd_rec 10 n, e10]; decide
  have head := head_bound late split (by decide)
  have b5 := CoprimeCofactor.band (j := 5) (g := 1) (rate := 343) (K := t+22) (Nat.le_add_left 19 (t+3)) (by decide) lo hi (by decide)
    (Nat.one_mul n).symm cop (by decide +kernel)
  have b6 := CoprimeCofactor.band (j := 6) (g := 1) (rate := 135) (K := t+22) (Nat.le_add_left 22 t) (by decide) lo hi (by decide)
    (Nat.one_mul n).symm cop (by decide +kernel)
  have b7 := SevenDigitTail.all_indices (K := t+22) (Nat.le_add_left 7 (t+15)) (Nat.pos_of_ne_zero n0) hi
  rw [small_sum n n0, if_neg d2, if_neg d3, if_neg d4, Nat.add_sub_cancel] at head
  rw [nine_pow t 21 109418989131512359209 (by norm_num)] at q1
  rw [nine_pow t 22 984770902183611232881 (by norm_num)] at b5 b6 b7 ⊢
  exact sum_three _ _ _ _ _ _ _ (total_split n) head q1 b5 b6 b7

theorem offset_two {K : ℕ} (pos : 1≤K) : 4*9^K ≤ 3*digitProductSum (10^K-2) := by
  obtain ⟨t, rfl⟩ : ∃ t, K = t+1 := ⟨K-1, by omega⟩
  have h := Digit93811.two_split t
  dsimp only at h
  rw [h, pow_succ 9 t]
  omega

end TwoRivals

theorem OMA.solution : OMA.R_oeis_a093811_R2_H3_R2.H2 := by
  intro K five
  have two := TwoRivals.offset_two (by omega : 1≤K)
  have rivals : 3*OMA.S_oeis_a093811.digitProductSum (10^K-4) < 4*9^K ∧
      3*OMA.S_oeis_a093811.digitProductSum (10^K-3) < 4*9^K := by
    rcases Nat.lt_or_ge K 22 with early | late
    · exact TwoRivals.initial five (by omega)
    · exact ⟨TwoRivals.late_four late, TwoRivals.late_three late⟩
  omega

end
end
