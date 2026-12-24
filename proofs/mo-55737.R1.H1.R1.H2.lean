import OMAReductions.R_mo_55737_R1_H1_R1
-- Credit: @longvvy
namespace HeliumH2
noncomputable section
open OMA.S_mo_55737 FreeGroup Classical
open Finset
open Real (sqrt log)
open Equiv (Perm swap)
open Equiv.Perm (SameCycle)
open Relation (ReflTransGen)
alias Zb := Relation.ReflTransGen.single
alias Zd := Relation.EqvGen.rel
alias Ze := Relation.EqvGen.trans
alias Zf := Relation.EqvGen.symm
alias Zg := Quotient.sound
alias Zh := Quotient.exact
alias Zi := Quotient.out_eq
alias Zj := Quotient.exists_rep
alias Zl := Equiv.Perm.SameCycle.symm
alias Zm := Equiv.Perm.SameCycle.refl
alias Zo := Equiv.Perm.mul_apply
alias Zq := Equiv.swap_apply_of_ne_of_ne
alias Zr := Equiv.swap_apply_left
alias Zs := Equiv.swap_apply_right
alias Zu := Equiv.trans_apply
alias Zv := Equiv.apply_symm_apply
alias Zx := Subtype.ext
alias Zz := congrArg
alias Z0 := Classical.choose_spec
alias Z4 := Nat.mod_eq_of_lt
alias Z9 := Relation.ReflTransGen.refl
alias ZC := Fintype.card_congr
alias ZF := List.cons_ne_nil
alias ZG := List.head_eq_getElem
alias ZH := List.head_mem
alias ZP := Nat.mod_lt
alias ZQ := Finset.mem_singleton
alias ZU := pow_succ'
alias ZV := List.length_map
alias ZW := List.length_append
alias ZX := List.length_cons
alias ZY := List.map_cons
alias ZZ := List.map_append
alias Ka := List.map_map
alias Ke := List.mem_map_of_mem
alias Kf := List.mem_cons_of_mem
alias Kg := List.getElem_map
alias Kh := List.sum_append
alias Ki := List.sum_cons
alias Kj := List.length_pos_of_ne_nil
alias Kk := List.getElem_append_left
alias Kl := List.getElem_append_right
alias Km := List.getElem_reverse
alias Ko := List.length_reverse
alias Kp := List.reverse_cons
alias Kq := List.prod_append
alias Ks := List.toFinset_card_of_nodup
def g (K N : ℕ) : ℝ:=
 if N≤K then 0 else 33 / sqrt (K : ℝ)*(N : ℝ)-8*sqrt (N : ℝ)
lemma Qu {K N : ℕ} (h: N ≤ K):g K N=0:=by simp[g,h]
lemma Qr {K N : ℕ} (h:K < N) :
 g K N=33 / sqrt (K : ℝ)*(N : ℝ)-8*sqrt (N : ℝ):=by
 simp[g,not_le.mpr h]
lemma Qv {K : ℕ} (hK:0 < K) (N : ℕ): 0≤g K N:=by
 by_cases h: N≤K
 ·simp[g,h]
 ·push Not at h
  rw[Qr h];have hb:0 < (K : ℝ):=(by exact_mod_cast hK);have ha:0 < sqrt (K : ℝ):=Real.sqrt_pos.mpr hb
  have hle:sqrt (K : ℝ)≤sqrt (N : ℝ):=
   Real.sqrt_le_sqrt (by exact_mod_cast h.le)
  have hsq:sqrt (N : ℝ)*sqrt (N : ℝ)=(N : ℝ):=
   Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hdiv:33*sqrt (N : ℝ)≤33 / sqrt (K : ℝ)*(N : ℝ):=(by rw[div_mul_eq_mul_div,le_div_iff₀ ha];nlinarith [Real.sqrt_nonneg (N : ℝ)]);linarith [Real.sqrt_nonneg (N : ℝ)]
lemma g_le_half_alpha {α : ℝ} (hα : 0 < α) (hα1 : α≤1) {K : ℕ}
 (hK:(64 / α) ^ 4≤(K : ℝ)) (N : ℕ) :
 g K N≤α / 2*(N : ℝ):=by
 by_cases h: N≤K
 ·rw[Qu h];positivity
 ·push Not at h
  rw[Qr h]
  have hsqrtK_ge:(64 / α) ^ 2≤sqrt (K : ℝ):=by
   have:(64 / α) ^ 4=((64 / α) ^ 2) ^ 2:=by ring
   rw[this] at hK;exact (Real.le_sqrt (by positivity) (Nat.cast_nonneg K)).mpr hK
  have hb:66 / α≤sqrt (K : ℝ):=by
   have h1: 1≤64 / α:=(one_le_div hα).mpr (by linarith)
   have h2:66 / α≤2*(64 / α):=by
    rw[show 2*(64 / α)=128 / α by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hα.le
   have h3: 2≤64 / α:=(by rw[le_div_iff₀ hα];linarith);nlinarith
  have hdiv:33 / sqrt (K : ℝ)≤α / 2:=by
   have ha:0 < sqrt (K : ℝ):=lt_of_lt_of_le (by positivity) hb;rw[div_le_div_iff₀ ha (by norm_num:(0 : ℝ) < 2)]
   have hmul: 66≤α * sqrt (K : ℝ):=by
    have:=(div_le_iff₀ hα).mp hb
    linarith
   linarith
  have hN_nonneg: 0≤(N : ℝ):=Nat.cast_nonneg N;nlinarith [Real.sqrt_nonneg (N : ℝ)]
private lemma Qf {K : ℕ} (hK:(64 : ℝ)≤(K : ℝ)) {a b : ℕ}
 (ha: a ≤ K) (hb:K < b) :
 g K a+g K b≤g K (a+b):=by
 have hf:0 < (K : ℝ):=(by linarith);have hc:0 < sqrt (K : ℝ):=Real.sqrt_pos.mpr hf;have hi:K < a+b:=(by omega);rw[Qu ha,zero_add,Qr hb,Qr hi]
 push_cast
 have he:(0 : ℝ) < (b : ℝ):=lt_trans hf (by exact_mod_cast hb)
 have hsb_gt:sqrt (K : ℝ) < sqrt (b : ℝ):=
  Real.sqrt_lt_sqrt (Nat.cast_nonneg K) (by exact_mod_cast hb)
 have hd:0 < sqrt ((a : ℝ)+(b : ℝ))+sqrt (b : ℝ):=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr he)
 have hh:sqrt ((a : ℝ)+(b : ℝ))-sqrt (b : ℝ) =
  (a : ℝ) / (sqrt ((a : ℝ)+(b : ℝ))+sqrt (b : ℝ)):=by
  rw[eq_div_iff hd.ne']
  have h1:=Real.mul_self_sqrt (show (0 : ℝ)≤(a : ℝ)+(b : ℝ) by positivity)
  have h2:=Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) b);nlinarith
 have hbound:8*(sqrt ((a : ℝ)+(b : ℝ))-sqrt (b : ℝ))≤
  33 / sqrt (K : ℝ)*(a : ℝ):=by
  rw[hh,mul_div_assoc',div_le_iff₀ hd]
  have hsab_ge:sqrt (b : ℝ)≤sqrt ((a : ℝ)+(b : ℝ)):=
   Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α:=ℝ) a])
  have hg:(8 : ℝ)≤
   33 / sqrt (K : ℝ)*(sqrt ((a : ℝ)+(b : ℝ))+sqrt (b : ℝ)):=by
   rw[div_mul_eq_mul_div,le_div_iff₀ hc];linarith
  have:=mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α:=ℝ) a)
  linarith
 linarith
lemma Qp {K : ℕ} (hK:(64 : ℝ)≤(K : ℝ)) (a b : ℕ) :
 g K a+g K b≤g K (a+b):=by
 have hc:0 < K:=by
  have:(0 : ℝ) < (K : ℝ):=by linarith
  exact_mod_cast this
 by_cases ha: a≤K <;> by_cases hb: b≤K
 ·rw[Qu ha,Qu hb,add_zero];exact Qv hc (a+b)
 ·push Not at hb;exact Qf hK ha hb
 ·push Not at ha;rw[add_comm (g K a),add_comm a b];exact Qf hK hb ha
 ·push Not at ha hb
  have hd:K < a+b:=(by omega);rw[Qr ha,Qr hb,Qr hd]
  push_cast
  have hsq_le:sqrt ((a : ℝ)+(b : ℝ))≤sqrt (a : ℝ)+sqrt (b : ℝ):=(by apply (Real.sqrt_le_left (by positivity)).mpr;have h1:=Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) a);have h2:=Real.mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) b);nlinarith [Real.sqrt_nonneg (a : ℝ),Real.sqrt_nonneg (b : ℝ)]);linarith
lemma qk {α : ℝ} (hα : 0≤α) (hα1 : α≤1) :
 Real.exp (α / 4)≤1+α / 2:=by
 have h1:1 - α / 4≤Real.exp (-(α / 4)):=by
  have:=Real.add_one_le_exp (-(α / 4))
  linarith
 have ha:0 < 1 - α / 4:=(by linarith);have h2:Real.exp (α / 4)≤(1 - α / 4)⁻¹:=(by rw[Real.exp_neg] at h1;exact (le_inv_comm₀ (Real.exp_pos _) ha).mpr h1);have h3:(1 - α / 4)⁻¹≤1+α / 2:=(by rw[inv_le_iff_one_le_mul₀ ha];nlinarith);exact h2.trans h3
lemma Qj {α : ℝ} (hα : 0 < α) (hα1 : α≤1) {N l : ℕ} (hN: 1 ≤ N)
 (hl:4 / α * log (N : ℝ) < (l : ℝ)) :
 (N : ℝ) < (1+α / 2) ^ l:=by
 have ha:(0 : ℝ) < (N : ℝ):=by exact_mod_cast hN
 have hlog:log (N : ℝ) < (α / 4)*(l : ℝ):=by
  have:=mul_lt_mul_of_pos_left hl (show 0 < α / 4 by positivity)
  field_simp at this;linarith
 have hb:(N : ℝ) < Real.exp (α / 4) ^ l:=by
  rw[← Real.exp_nat_mul]
  calc (N : ℝ)=Real.exp (log (N : ℝ)):=(Real.exp_log ha).symm
   _ < Real.exp ((l : ℝ)*(α / 4)):=Real.exp_lt_exp.mpr (by linarith)
 exact lt_of_lt_of_le hb
  (pow_le_pow_left₀ (Real.exp_pos _).le (qk hα.le hα1) l)
lemma qV {α : ℝ} (hα : 0 < α) (hα1 : α≤1) {K N : ℕ}
 (hK:(64 / α) ^ 4≤(K : ℝ)) (hN:K < N) {a : ℕ}
 (ha:(N : ℝ) / 3-sqrt (N : ℝ)≤(a : ℝ)) :
 sqrt (N : ℝ) < α / 2*(a : ℝ):=by
 have hb:(0 : ℝ)≤(N : ℝ):=Nat.cast_nonneg N;have hsq:sqrt (N : ℝ)*sqrt (N : ℝ)=(N : ℝ):=Real.mul_self_sqrt hb
 have hsqrtN_ge:(64 / α) ^ 2≤sqrt (N : ℝ):=by
  have h1:(64 / α) ^ 4≤(N : ℝ):=le_trans hK (by exact_mod_cast hN.le)
  have:(64 / α) ^ 4=((64 / α) ^ 2) ^ 2:=by ring
  rw[this] at h1;exact (Real.le_sqrt (by positivity) hb).mpr h1
 have hc:64 / α≤sqrt (N : ℝ):=by have h1: 1≤64 / α:=(one_le_div hα).mpr (by linarith);nlinarith
 have hsqrtN_le:sqrt (N : ℝ)≤(N : ℝ) / 64:=by
  have h64':(64 : ℝ)≤sqrt (N : ℝ):=by
   have: 64≤64 / α:=le_div_self (by norm_num) hα hα1
   linarith
  nlinarith [Real.sqrt_nonneg (N : ℝ)]
 have ha_ge:(N : ℝ) / 4≤(a : ℝ):=by linarith
 have hαsqrt: 64≤α * sqrt (N : ℝ):=by
  have:=(div_le_iff₀ hα).mp hc
  linarith
 have hsqrtN_pos:0 < sqrt (N : ℝ):=lt_of_lt_of_le (by positivity) hc;nlinarith
lemma Qq {α : ℝ} (hα : 0 < α) (hα1 : α≤1) {K N a b s : ℕ}
 (hK:(64 / α) ^ 4≤(K : ℝ)) (hN:K < N)
 (hj:a+b+s=N)
 (ha_le:(a : ℝ)≤67 / 100*(N : ℝ))
 (hb_le:(b : ℝ)≤67 / 100*(N : ℝ))
 (hs_le:(s : ℝ)≤sqrt (N : ℝ)) :
 g K a+g K b+2*sqrt (N : ℝ)≤g K N:=by
 have hh:(0 : ℝ) < (K : ℝ):=lt_of_lt_of_le (by positivity) hK;have he:0 < sqrt (K : ℝ):=Real.sqrt_pos.mpr hh
 have hd:sqrt (K : ℝ)≤sqrt (N : ℝ):=
  Real.sqrt_le_sqrt (by exact_mod_cast hN.le)
 have hf:(0 : ℝ)≤(N : ℝ):=Nat.cast_nonneg N;have hsqN:sqrt (N : ℝ)*sqrt (N : ℝ)=(N : ℝ):=Real.mul_self_sqrt hf;have hsqrtN_pos:0 < sqrt (N : ℝ):=lt_of_lt_of_le he hd;have hN_div_sqrtK:sqrt (N : ℝ)≤(N : ℝ) / sqrt (K : ℝ):=by rw[le_div_iff₀ he];nlinarith
 have hc:(64 : ℝ)≤sqrt (K : ℝ):=by
  have h1:(64 : ℝ)≤64 / α:=le_div_self (by norm_num) hα hα1
  have h2:(64 : ℝ) ^ 2≤(K : ℝ):=by
   have:(64 : ℝ) ^ 2≤(64 / α) ^ 4:=calc
    (64 : ℝ) ^ 2≤(64 / α) ^ 2:=by nlinarith
    _≤(64 / α) ^ 4:=by
     have h1':(1 : ℝ)≤64 / α:=(by linarith);have hsq1:(1 : ℝ)≤(64 / α) ^ 2:=(by nlinarith);nlinarith
   linarith
  exact (Real.le_sqrt (by norm_num) hh.le).mpr h2
 rw[Qr hN]
 by_cases ha: a≤K <;> by_cases hb: b≤K
 ·rw[Qu ha,Qu hb]
  have:33*sqrt (N : ℝ)≤33 / sqrt (K : ℝ)*(N : ℝ):=by
   rw[show 33 / sqrt (K : ℝ)*(N : ℝ)=33*((N : ℝ) / sqrt (K : ℝ)) by ring]
   linarith
  linarith
 ·push Not at hb
  rw[Qu ha,zero_add,Qr hb];have ho:33 / 100*(N : ℝ)≤(N : ℝ)-(b : ℝ):=by linarith
  have hi:10*sqrt (N : ℝ)≤33 / sqrt (K : ℝ)*((N : ℝ)-(b : ℝ)):=by
   calc 10*sqrt (N : ℝ)≤(33*33 / 100)*((N : ℝ) / sqrt (K : ℝ)):=by linarith
    _=33 / sqrt (K : ℝ)*(33 / 100*(N : ℝ)):=by ring
    _≤33 / sqrt (K : ℝ)*((N : ℝ)-(b : ℝ)):=
     mul_le_mul_of_nonneg_left ho (by positivity)
  linarith [Real.sqrt_nonneg (b : ℝ)]
 ·push Not at ha
  rw[Qu hb,add_zero,Qr ha];have hm:33 / 100*(N : ℝ)≤(N : ℝ)-(a : ℝ):=by linarith
  have hi:10*sqrt (N : ℝ)≤33 / sqrt (K : ℝ)*((N : ℝ)-(a : ℝ)):=by
   calc 10*sqrt (N : ℝ)≤(33*33 / 100)*((N : ℝ) / sqrt (K : ℝ)):=by linarith
    _=33 / sqrt (K : ℝ)*(33 / 100*(N : ℝ)):=by ring
    _≤33 / sqrt (K : ℝ)*((N : ℝ)-(a : ℝ)):=
     mul_le_mul_of_nonneg_left hm (by positivity)
  linarith [Real.sqrt_nonneg (a : ℝ)]
 ·push Not at ha hb
  rw[Qr ha,Qr hb];have hab_cast:(a : ℝ)+(b : ℝ)+(s : ℝ)=(N : ℝ):=(by exact_mod_cast hj);have hg:(a : ℝ)+(b : ℝ)≤(N : ℝ):=by linarith [Nat.cast_nonneg (α:=ℝ) s]
  have hs_le_frac:(s : ℝ)≤(N : ℝ) / 60:=by
   have:(64 : ℝ)≤sqrt (N : ℝ):=le_trans hc hd
   nlinarith
  have hab_ge:59 / 60*(N : ℝ)≤(a : ℝ)+(b : ℝ):=(by linarith);have ha_ge':31 / 100*(N : ℝ)≤(a : ℝ):=by linarith
  have hab_prod:20 / 100*(N : ℝ) ^ 2≤(a : ℝ)*(b : ℝ):=by
   have hfac: 0≤(67 / 100*(N : ℝ)-(a : ℝ))*((a : ℝ)-31 / 100*(N : ℝ)):=
    mul_nonneg (by linarith) (by linarith)
   have hquad:20 / 100*(N : ℝ) ^ 2≤(a : ℝ)*(59 / 60*(N : ℝ))-(a : ℝ) ^ 2:=by have hk: 0≤(N : ℝ) ^ 2:=sq_nonneg _;nlinarith
   have h3:(a : ℝ)*(59 / 60*(N : ℝ))-(a : ℝ) ^ 2≤(a : ℝ)*(b : ℝ):=by
    have hn:59 / 60*(N : ℝ)-(a : ℝ)≤(b : ℝ):=by linarith
    have:=mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α:=ℝ) a)
    linarith
   linarith
  have hsqrt_prod:73 / 100*(N : ℝ)≤2*(sqrt (a : ℝ)*sqrt (b : ℝ)):=by
   have hl:2*(sqrt (a : ℝ)*sqrt (b : ℝ)) =
    sqrt (4*((a : ℝ)*(b : ℝ))):=by
    rw[show (4 : ℝ)=2 ^ 2 by norm_num,Real.sqrt_mul (by norm_num),
     Real.sqrt_sq (by norm_num),Real.sqrt_mul (Nat.cast_nonneg a)]
   rw[hl];apply (Real.le_sqrt (by positivity) (by positivity)).mpr
   have hnum:(73 / 100 : ℝ) ^ 2≤4*(20 / 100 : ℝ):=(by norm_num);have hk: 0≤(N : ℝ) ^ 2:=sq_nonneg _;nlinarith
  have hsq_sum:(13 / 10*sqrt (N : ℝ)) ^ 2≤
   (sqrt (a : ℝ)+sqrt (b : ℝ)) ^ 2:=by
   have h1:(13 / 10*sqrt (N : ℝ)) ^ 2=169 / 100*(N : ℝ):=by rw[mul_pow,Real.sq_sqrt hf];norm_num
   have h2:(sqrt (a : ℝ)+sqrt (b : ℝ)) ^ 2 =
    (a : ℝ)+(b : ℝ)+2*(sqrt (a : ℝ)*sqrt (b : ℝ)):=by
    have ha2:=Real.sq_sqrt (Nat.cast_nonneg a);have hb2:=Real.sq_sqrt (Nat.cast_nonneg b);linarith
   linarith
  have hsqrt_sum:13 / 10*sqrt (N : ℝ)≤sqrt (a : ℝ)+sqrt (b : ℝ):=by nlinarith [Real.sqrt_nonneg (a : ℝ),Real.sqrt_nonneg (b : ℝ),Real.sqrt_nonneg (N : ℝ)]
  have hcoeff:33 / sqrt (K : ℝ)*((a : ℝ)+(b : ℝ))≤
   33 / sqrt (K : ℝ)*(N : ℝ):=
   mul_le_mul_of_nonneg_left hg (by positivity)
  linarith
def Qt {α : Type*} (σ : Perm α):Setoid α where
 r a b:=σ.SameCycle a b
 iseqv:=⟨fun _=>.rfl,fun h=>h.symm,fun h1 h2=>h1.trans h2⟩
abbrev O {α : Type*} (σ : Perm α):=Quotient (Qt σ)
def mO {α : Type*} (σ : Perm α) (x : α):O σ:=
 Quotient.mk (Qt σ) x
def nO {α : Type*} [Fintype α] (σ : Perm α) : ℕ:=
 Fintype.card (O σ)
lemma qF {α : Type*} [Fintype α] (σ : Perm α) (a : α) :
 ∃ m : ℕ,0 < m∧(σ ^ m) a=a:=by
 have hb:IsOfFinOrder σ:=isOfFinOrder_of_finite σ;obtain ⟨p,ha,hp⟩:=isOfFinOrder_iff_pow_eq_one.mp hb;exact ⟨p,ha,by rw[hp,Equiv.Perm.one_apply]⟩
lemma pNe {α : Type*} [Fintype α] (σ : Perm α)
 {x y : α} (h : σ.SameCycle x y) :
 ∃ k : ℕ,(σ ^ k) x=y:=by
 obtain ⟨m,hm⟩:=h;obtain ⟨p,hp_pos,hp⟩:=isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite σ);set r : ℤ:=m % (p : ℤ);have ha: 0≤r:=Int.emod_nonneg m (by positivity);refine ⟨r.toNat,?_⟩
 have hz:(σ ^ (r.toNat : ℤ)) x=y:=by
  rw[Int.toNat_of_nonneg ha];have hb:m=(p : ℤ)*(m / (p : ℤ))+r:=(Int.mul_ediv_add_emod m p).symm;rw[← hm,hb,zpow_add,zpow_mul,Zo];have hc : σ ^ (p : ℤ)=1:=(by exact_mod_cast hp);rw[hc,one_zpow,Equiv.Perm.one_apply]
 exact_mod_cast hz
lemma Qs {α : Type*} (σ : Perm α) {a : α} {m k : ℕ}
 (hb:(σ ^ m) a=a):(σ ^ (k % m)) a=(σ ^ k) a:=by
 have hd:k=m*(k / m)+k % m:=(Nat.div_add_mod k m).symm
 conv_rhs=>rw[hd]
 rw[pow_add,Zo]
 have ha : ∀ q : ℕ,(σ ^ (m*q)) a=a:=by
  intro q
  induction q with
  | zero=>simp
  | succ q ih=>
   rw[Nat.mul_succ,pow_add,Zo,hb,ih]
 have hc:(σ ^ (m*(k / m))) ((σ ^ (k % m)) a)=(σ ^ (k % m)) ((σ ^ (m*(k / m))) a):=(by change ((σ ^ (m*(k / m)))*(σ ^ (k % m))) a=((σ ^ (k % m))*(σ ^ (m*(k / m)))) a;rw[← pow_add,← pow_add,add_comm]);rw[hc,ha]
lemma qM {α : Type*} [DecidableEq α] (σ : Perm α)
 {a b x : α} (ha : σ x≠a) (hb : σ x≠b) :
 (swap a b * σ) x=σ x:=by
 simp[Zo,Zq ha hb]
private lemma qO {α : Type*} [Fintype α] [DecidableEq α]
 (σ : Perm α) {a b x y : α}
 (ha : ¬ σ.SameCycle x a) (hb : ¬ σ.SameCycle x b) :
 σ.SameCycle x y↔(swap a b * σ).SameCycle x y:=by
 set τ:=swap a b * σ
 have hτ_eq : ∀ z,σ.SameCycle x z→τ z=σ z:=fun z hz=>by
  apply qM
  ·intro hd;exact ha (hz.trans ⟨1,by simpa using hd⟩)
  ·intro hd;exact hb (hz.trans ⟨1,by simpa using hd⟩)
 have hc : ∀ k : ℕ,(τ ^ k) x=(σ ^ k) x:=by
  intro k
  induction k with
  | zero=>simp
  | succ k ih=>
   rw[ZU,Zo,ih,
    hτ_eq _ ⟨k,by exact_mod_cast rfl⟩,← Zo,← ZU]
 constructor
 ·intro h;obtain ⟨k,hk⟩:=pNe σ h;exact ⟨k,by rw[zpow_natCast,hc,hk]⟩
 ·intro h;obtain ⟨k,hk⟩:=pNe τ h;exact ⟨k,by rw[zpow_natCast,← hc,hk]⟩
private lemma qn {α : Type*} [Fintype α] [DecidableEq α]
 (σ : Perm α) {a b : α} (h : ¬ σ.SameCycle a b) :
 (swap a b * σ).SameCycle a b:=by
 set τ:=swap a b * σ;have hg : ∀ k : ℕ,(σ ^ k) a≠b:=fun k hk=>h ⟨k,by exact_mod_cast hk⟩;have hj:=qF σ a;let m:=Nat.find hj;have ha:0 < m:=(Nat.find_spec hj).1;have hd:(σ ^ m) a=a:=(Nat.find_spec hj).2
 have hb : ∀ i : ℕ,0 < i→i < m→(σ ^ i) a≠a:=fun i hi1 hi2 heq=>
  Nat.find_min hj hi2 ⟨hi1,heq⟩
 have hc : ∀ i : ℕ,i < m→(τ ^ i) a=(σ ^ i) a:=by
  intro i hi
  induction i with
  | zero=>simp
  | succ i ih=>
   rw[ZU,Zo,ih (by omega)];have he : σ ((σ ^ i) a)≠a:=(by rw[← Zo,← ZU];exact hb (i+1) (by omega) hi);have hf : σ ((σ ^ i) a)≠b:=(by rw[← Zo,← ZU];exact hg (i+1));rw[qM σ he hf,← Zo,← ZU]
 refine ⟨m,?_⟩
 change (τ ^ m) a=b;have hh:m=(m-1)+1:=(Nat.sub_add_cancel ha).symm;rw[hh,ZU,Zo,hc (m-1) (by omega)];have hσ_eq : σ ((σ ^ (m-1)) a)=a:=(by rw[← Zo,← ZU,← hh,hd]);simp[τ,Zo,hσ_eq]
private lemma qw {α : Type*} [Fintype α] [DecidableEq α]
 (σ : Perm α) {a b z : α} (h : ¬ σ.SameCycle a b) (he : σ.SameCycle z a) :
 (swap a b * σ).SameCycle a z:=by
 set τ:=swap a b * σ;obtain ⟨k,hk⟩:=pNe σ he.symm;have hg:=qF σ a;let m:=Nat.find hg;have ha:0 < m:=(Nat.find_spec hg).1;have hd:(σ ^ m) a=a:=(Nat.find_spec hg).2
 have hb : ∀ i,0 < i→i < m→(σ ^ i) a≠a:=fun i hi1 hi2 hf=>
  Nat.find_min hg hi2 ⟨hi1,hf⟩
 have hc : ∀ i,i < m→(τ ^ i) a=(σ ^ i) a:=by
  intro i hi
  induction i with
  | zero=>simp
  | succ i ih=>
   rw[ZU,Zo,ih (by omega)];have h1 : σ ((σ ^ i) a)≠a:=(by rw[← Zo,← ZU];exact hb (i+1) (by omega) hi);have h2 : σ ((σ ^ i) a)≠b:=(by rw[← Zo,← ZU];intro hf;exact h ⟨i+1,by exact_mod_cast hf⟩);rw[qM σ h1 h2,← Zo,← ZU]
 refine ⟨(k % m : ℕ),?_⟩
 rw[zpow_natCast,hc (k % m) (ZP k ha),Qs σ hd,hk]
lemma qv {α : Type*} [Fintype α] [DecidableEq α]
 (σ : Perm α) {a b : α} (h : ¬ σ.SameCycle a b) :
 nO (swap a b * σ)+1=nO σ:=by
 set τ:=swap a b * σ;have hτ_ab : τ.SameCycle a b:=qn σ h
 have hb : ∀ x y,σ.SameCycle x y→τ.SameCycle x y:=by
  intro x y hi
  by_cases hf : σ.SameCycle x a
  ·exact (qw σ h hf).symm.trans
    (qw σ h (hi.symm.trans hf))
  ·by_cases ho : σ.SameCycle x b
   ·have hj : ¬ σ.SameCycle b a:=fun h'=>h h'.symm;have hd:swap b a * σ=τ:=(by rw[Equiv.swap_comm]);have hm : τ.SameCycle b x:=(by rw[← hd];exact qw σ hj ho);have hh : τ.SameCycle b y:=(by rw[← hd];exact qw σ hj (hi.symm.trans ho));exact hm.symm.trans hh
   ·exact (qO σ hf ho).mp hi
 let φ : O σ→O τ:=Quotient.lift (mO τ) fun x y hi=>Zg (hb x y hi)
 have hφ_surj:Function.Surjective φ:=fun q=>
  Quotient.inductionOn q fun x=>⟨mO σ x,rfl⟩
 let qa:O σ:=mO σ a;let qb:O σ:=mO σ b;have hc:qa≠qb:=fun hl=>h (Zh hl)
 have ha : ∀ x,(σ.SameCycle x a∨σ.SameCycle x b)→
  σ.SameCycle (τ x) a∨σ.SameCycle (τ x) b:=by
  intro x hx
  have hσx : σ.SameCycle (σ x) a∨σ.SameCycle (σ x) b:=by
   rcases hx with hf | ho
   ·left;exact (Zl ⟨1,by simp⟩).trans hf
   ·right;exact (Zl ⟨1,by simp⟩).trans ho
  change σ.SameCycle (swap a b (σ x)) a∨σ.SameCycle (swap a b (σ x)) b
  by_cases h1 : σ x=a
  ·rw[h1,Zr];exact Or.inr .rfl
  ·by_cases h2 : σ x=b
   ·rw[h2,Zs];exact Or.inl .rfl
   ·rw[Zq h1 h2];exact hσx
 have hτ_in_ab : ∀ y,τ.SameCycle a y→σ.SameCycle y a∨σ.SameCycle y b:=by
  intro y hn;obtain ⟨k,hk⟩:=pNe τ hn
  have hp : ∀ t : ℕ,σ.SameCycle ((τ ^ t) a) a∨σ.SameCycle ((τ ^ t) a) b:=by
   intro t;induction t with
   | zero=>exact Or.inl .rfl
   | succ t ih=>
    rw[ZU,Zo];exact ha _ ih
  rw[← hk];exact hp k
 let ψ : {q:O σ // q≠qb}→O τ:=fun q=>φ q.1
 have hψ_bij:Function.Bijective ψ:=by
  constructor
  ·rintro ⟨q₁,h1⟩ ⟨q₂,h2⟩ hl
   apply Zx
   revert h1 h2 hl
   refine Quotient.inductionOn₂ q₁ q₂ fun x y hx hy hl=>?_
   have hi : τ.SameCycle x y:=Zh hl;apply Zg
   by_cases hf : σ.SameCycle x a
   ·have hn : τ.SameCycle a y:=(hb x a hf).symm.trans hi
    rcases hτ_in_ab y hn with hya | hyb
    ·exact hf.trans hya.symm
    ·exact absurd (Zg hyb) hy
   ·have ho : ¬ σ.SameCycle x b:=fun ho=>hx (Zg ho);exact (qO σ hf ho).mpr hi
  ·intro q
   obtain ⟨q₀,hq₀⟩:=hφ_surj q
   by_cases hg:q₀=qb
   ·refine ⟨⟨qa,hc⟩,?_⟩;rw[← hq₀,hg];exact Zg hτ_ab
   ·exact ⟨⟨q₀,hg⟩,hq₀⟩
 have hcard:=Fintype.card_of_bijective hψ_bij
 have he:Fintype.card {q:O σ // q≠qb}+1=nO σ:=by
  rw[Fintype.card_subtype_compl,nO]
  have:Fintype.card {q:O σ // q=qb}=1:=Fintype.card_unique
  rw[this];have hpos:0 < Fintype.card (O σ):=Fintype.card_pos_iff.mpr ⟨qb⟩;omega
 change nO τ+1=nO σ;unfold nO at he ⊢;omega
lemma qz {α : Type*} [Fintype α] [DecidableEq α]
 (σ : Perm α) {a b : α} (hw:a≠b) (h : σ.SameCycle a b) :
 nO (swap a b * σ)=nO σ+1:=by
 set τ:=swap a b * σ
 have hp : ¬ τ.SameCycle a b:=by
  have hs : ∃ k : ℕ,(σ ^ k) a=b:=pNe σ h;let k:=Nat.find hs;have hk:(σ ^ k) a=b:=Nat.find_spec hs
  have he:0 < k:=by
   by_contra h0
   have:k=0:=by omega
   rw[this,pow_zero,Equiv.Perm.one_apply] at hk;exact hw hk
  have hd : ∀ i : ℕ,i < k→(σ ^ i) a≠b:=fun i hi ht=>Nat.find_min hs hi ht;have hq:=qF σ a;let p:=Nat.find hq;have hb:0 < p:=(Nat.find_spec hq).1;have hf:(σ ^ p) a=a:=(Nat.find_spec hq).2
  have hc : ∀ i : ℕ,0 < i→i < p→(σ ^ i) a≠a:=fun i h1 h2 ht=>
   Nat.find_min hq h2 ⟨h1,ht⟩
  have hk_lt_p:k < p:=by
   by_contra hv
   push Not at hv;have ho:(σ ^ (k % p)) a=b:=(Qs σ hf).trans hk;exact hd (k % p) (lt_of_lt_of_le (ZP k hb) hv) ho
  have ha : ∀ i : ℕ,i < k→∃ j : ℕ,j < k∧τ ((σ ^ i) a)=(σ ^ j) a:=by
   intro i hi
   by_cases hn:i+1=k
   ·refine ⟨0,he,?_⟩;have hσ_eq : σ ((σ ^ i) a)=b:=(by rw[← Zo,← ZU,hn,hk]);simp[τ,Zo,hσ_eq]
   ·refine ⟨i+1,by omega,?_⟩;have hl : σ ((σ ^ i) a)≠a:=(by rw[← Zo,← ZU];exact hc (i+1) (by omega) (by omega));have hg : σ ((σ ^ i) a)≠b:=(by rw[← Zo,← ZU];exact hd (i+1) (by omega));rw[qM σ hl hg,← Zo,← ZU]
  intro hτab;obtain ⟨m,hm⟩:=pNe τ hτab
  have hu : ∀ t : ℕ,∃ i : ℕ,i < k∧(τ ^ t) a=(σ ^ i) a:=by
   intro t
   induction t with
   | zero=>exact ⟨0,he,by simp⟩
   | succ t ih=>
    obtain ⟨i,hi,ht⟩:=ih;obtain ⟨j,hj,hh⟩:=ha i hi;exact ⟨j,hj,by rw[ZU,Zo,ht,hh]⟩
  obtain ⟨i,hi,ht⟩:=hu m;exact hd i hi (ht.symm.trans hm)
 have hr:=qv τ hp;rw[← mul_assoc,Equiv.swap_mul_self,one_mul] at hr;exact hr.symm
lemma Qd {α β : Type*} [Fintype α] [Fintype β]
 (e : α ≃ β) (σ : Perm α) :
 nO (e.symm.trans (σ.trans e))=nO σ:=by
 unfold nO;apply ZC
 let τ:=e.symm.trans (σ.trans e)
 have hb : ∀ k : ℤ,∀ x : α,(τ ^ k) (e x)=e ((σ ^ k) x):=by
  intro k x;have ha : τ=e.permCongr σ:=(by ext y;rfl);rw[ha];have hc:(e.permCongr σ) ^ k=e.permCongr (σ ^ k):=(map_zpow e.permCongrHom σ k).symm;rw[hc];change e ((σ ^ k) (e.symm (e x)))=e ((σ ^ k) x);simp
 exact
  { toFun:=Quotient.lift (fun y=>mO σ (e.symm y)) fun x y ⟨k,hk⟩=>by
     apply Zg
     refine ⟨k,e.injective ?_⟩
     have h1:=hb k (e.symm x);rw[e.apply_symm_apply,hk] at h1;rw[e.apply_symm_apply,h1]
    invFun:=Quotient.lift (fun x=>mO τ (e x)) fun x y ⟨k,hk⟩=>by apply Zg;exact ⟨k,by rw[hb,hk]⟩
    left_inv:=fun q=>Quotient.inductionOn q fun y=>by change mO τ (e (e.symm y))=mO τ y;simp
    right_inv:=fun q=>Quotient.inductionOn q fun x=>by change mO σ (e.symm (e x))=mO σ x;simp }
def Qk {α : Type*} (σ : Perm α) (P : α→Prop)
 (ha : ∀ x,P x→P (σ x)) (hb : ∀ x,P x→P (σ.symm x)) :
 Perm {x : α // P x} where
 toFun x:=⟨σ x.1,ha x.1 x.2⟩
 invFun x:=⟨σ.symm x.1,hb x.1 x.2⟩
 left_inv x:=Zx (σ.symm_apply_apply x.1)
 right_inv x:=Zx (σ.apply_symm_apply x.1)
lemma qH {α : Type*} (σ : Perm α) (P : α→Prop)
 (ha : ∀ x,P x→P (σ x)) (hb : ∀ x,P x→P (σ.symm x))
 (k : ℤ) (y : {x : α // P x}) :
 ((Qk σ P ha hb ^ k) y).1=(σ ^ k) y.1:=by
 set σ':=Qk σ P ha hb
 induction k using Int.induction_on generalizing y with
 | zero=>rfl
 | succ n ih=>
  rw[zpow_add_one,Zo,zpow_add_one,Zo];exact ih (σ' y)
 | pred n ih=>
  rw[zpow_sub_one,Zo,zpow_sub_one,Zo];exact ih (σ'⁻¹ y)
lemma qs {α : Type*} [Fintype α] [DecidableEq α]
 (σ : Perm α) {x : α} (hx : σ x=x) :
 nO (Qk σ (fun y=>y≠x)
  (fun y hy h=>hy (σ.injective (h.trans hx.symm)))
  (fun y hy h=>hy (by have:=Zz σ h;simp[hx] at this;exact this)))+1 =
  nO σ:=by
 set hb : ∀ y,y≠x→σ y≠x:=fun y hy h=>hy (σ.injective (h.trans hx.symm))
 set hc : ∀ y,y≠x→σ.symm y≠x:=
  fun y hy h=>hy (by have:=Zz σ h;simp[hx] at this;exact this)
 set σ':=Qk σ (fun y=>y≠x) hb hc;let qx:O σ:=mO σ x
 have ha : ∀ y,σ.SameCycle x y→y=x:=by
  intro y h;obtain ⟨k,hk⟩:=pNe σ h
  have hf : ∀ t : ℕ,(σ ^ t) x=x:=by
   intro t;induction t with
   | zero=>rfl
   | succ t ih=>rw[ZU,Zo,ih,hx]
  rw[← hk,hf]
 have he:=qH σ (fun y=>y≠x) hb hc
 let e:O σ' ≃ {q:O σ // q≠qx}:=
  { toFun:=Quotient.lift (fun y=>⟨mO σ y.1,fun heq=>
     y.2 (ha y.1 (Zh heq).symm)⟩) fun a b ⟨k,hk⟩=>
      Zx (Zg ⟨k,by rw[← he,hk]⟩)
    invFun:=fun q=>
     let y:=q.1.out
     mO σ' ⟨y,fun hy=>q.2 (by
      change q.1=mO σ x;rw[← Zi q.1]
      exact Zz (mO σ) hy)⟩
    left_inv:=fun q=>Quotient.inductionOn q fun y=>by apply Zg;obtain ⟨k,hk⟩:=Zh (Zi (mO σ y.1));refine ⟨k,Zx ?_⟩;rw[he];exact hk
    right_inv:=fun q=>Zx (Zi q.1) }
 have hcard:=ZC e
 have hd:Fintype.card {q:O σ // q≠qx}+1=nO σ:=by
  rw[Fintype.card_subtype_compl,nO]
  have:Fintype.card {q:O σ // q=qx}=1:=Fintype.card_unique
  rw[this];have hpos:0 < Fintype.card (O σ):=Fintype.card_pos_iff.mpr ⟨qx⟩;omega
 unfold nO at hd ⊢;omega
lemma qy {α : Type*} [Fintype α] [DecidableEq α]
 (σ : Perm α) {x y : α} (_hxy:x≠y) (hx : σ x=y) (hy : σ y=x) :
 nO (Qk σ (fun z=>z≠x∧z≠y)
  (fun z hz=>⟨fun h=>hz.2 (σ.injective (h.trans hy.symm)),
   fun h=>hz.1 (σ.injective (h.trans hx.symm))⟩)
  (fun z hz=>⟨fun h=>hz.2 (by have:=Zz σ h;simp[hx] at this;exact this),
   fun h=>hz.1 (by have:=Zz σ h;simp[hy] at this;exact this)⟩))+1 =
  nO σ:=by
 set hb : ∀ z,(z≠x∧z≠y)→(σ z≠x∧σ z≠y):=
  fun z hz=>⟨fun h=>hz.2 (σ.injective (h.trans hy.symm)),
   fun h=>hz.1 (σ.injective (h.trans hx.symm))⟩
 set hc : ∀ z,(z≠x∧z≠y)→(σ.symm z≠x∧σ.symm z≠y):=
  fun z hz=>⟨fun h=>hz.2 (by have:=Zz σ h;simp[hx] at this;exact this),
   fun h=>hz.1 (by have:=Zz σ h;simp[hy] at this;exact this)⟩
 set σ':=Qk σ (fun z=>z≠x∧z≠y) hb hc;let qx:O σ:=mO σ x
 have ha : ∀ z,σ.SameCycle x z→z=x∨z=y:=by
  intro z h;obtain ⟨k,hk⟩:=pNe σ h
  have hf : ∀ t : ℕ,(σ ^ t) x=x∨(σ ^ t) x=y:=by
   intro t;induction t with
   | zero=>exact Or.inl rfl
   | succ t ih=>
    rw[ZU,Zo]
    rcases ih with h1 | h2
    ·rw[h1,hx];exact Or.inr rfl
    ·rw[h2,hy];exact Or.inl rfl
  rw[← hk];exact hf k
 have he:=qH σ (fun z=>z≠x∧z≠y) hb hc
 let e:O σ' ≃ {q:O σ // q≠qx}:=
  { toFun:=Quotient.lift (fun z=>⟨mO σ z.1,fun heq=>by
     rcases ha z.1 (Zh heq).symm with h1 | h2
     ·exact z.2.1 h1
     ·exact z.2.2 h2⟩) fun a b ⟨k,hk⟩=>
      Zx (Zg ⟨k,by rw[← he,hk]⟩)
    invFun:=fun q=>
     let z:=q.1.out
     mO σ' ⟨z,
      ⟨fun hz=>q.2 (by
       change q.1=mO σ x
       rw[← Zi q.1];exact Zz (mO σ) hz),
       fun hz=>q.2 (by
        change q.1=mO σ x;rw[← Zi q.1,show q.1.out=y from hz]
        exact Zg (Zl ⟨1,by simpa using hx⟩))⟩⟩
    left_inv:=fun q=>Quotient.inductionOn q fun z=>by apply Zg;obtain ⟨k,hk⟩:=Zh (Zi (mO σ z.1));refine ⟨k,Zx ?_⟩;rw[he];exact hk
    right_inv:=fun q=>Zx (Zi q.1) }
 have hcard:=ZC e
 have hd:Fintype.card {q:O σ // q≠qx}+1=nO σ:=by
  rw[Fintype.card_subtype_compl,nO]
  have:Fintype.card {q:O σ // q=qx}=1:=Fintype.card_unique
  rw[this];have hpos:0 < Fintype.card (O σ):=Fintype.card_pos_iff.mpr ⟨qx⟩;omega
 unfold nO at hd ⊢;omega
lemma qe {α : Type*} [Fintype α] [DecidableEq α]
 (σ : Perm α) {x y : α} (hc:x≠y) (hx : σ x=x) (hy : σ y=y) :
 nO (Qk σ (fun z=>z≠x∧z≠y)
  (fun z hz=>⟨fun h=>hz.1 (σ.injective (h.trans hx.symm)),
   fun h=>hz.2 (σ.injective (h.trans hy.symm))⟩)
  (fun z hz=>⟨fun h=>hz.1 (by have:=Zz σ h;simp[hx] at this;exact this),
   fun h=>hz.2 (by have:=Zz σ h;simp[hy] at this;exact this)⟩))+2 =
  nO σ:=by
 set σ':=Qk σ (fun z=>z≠x∧z≠y)
  (fun z hz=>⟨fun h=>hz.1 (σ.injective (h.trans hx.symm)),
   fun h=>hz.2 (σ.injective (h.trans hy.symm))⟩)
  (fun z hz=>⟨fun h=>hz.1 (by have:=Zz σ h;simp[hx] at this;exact this),
   fun h=>hz.2 (by have:=Zz σ h;simp[hy] at this;exact this)⟩)
 set σ1:=Qk σ (fun z=>z≠x)
  (fun z hz h=>hz (σ.injective (h.trans hx.symm)))
  (fun z hz h=>hz (by have:=Zz σ h;simp[hx] at this;exact this))
 have h1:nO σ1+1=nO σ:=qs σ hx;let y1 : {z : α // z≠x}:=⟨y,hc.symm⟩;have hb : σ1 y1=y1:=Zx hy;set σ2:=Qk σ1 (fun z=>z≠y1)
  (fun z hz h=>hz (σ1.injective (h.trans hb.symm)))
  (fun z hz h=>hz (by have:=Zz σ1 h;simp[hb] at this;exact this))
 have h2:nO σ2+1=nO σ1:=qs σ1 hb
 let e : {z : {z : α // z≠x} // z≠y1} ≃ {z : α // z≠x∧z≠y}:=
  { toFun:=fun z=>⟨z.1.1,z.1.2,fun h=>z.2 (Zx h)⟩
    invFun:=fun z=>⟨⟨z.1,z.2.1⟩,fun h=>z.2.2 (Zz Subtype.val h)⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl }
 have ha:e.symm.trans (σ2.trans e)=σ':=(by ext z;rfl);have h3:nO σ'=nO σ2:=(by rw[← ha];exact Qd e σ2);omega
structure CMap where
 D:Type
 [fintypeD:Fintype D]
 [decEqD:DecidableEq D]
 rev:Perm D
 face:Perm D
 rev_invol : ∀ d,rev (rev d)=d
 rev_ne : ∀ d,rev d≠d
instance (M : CMap) : Fintype M.D := M.fintypeD
instance (M : CMap) : DecidableEq M.D := M.decEqD
def cS {α : Type*} (rev face:Perm α):Setoid α where
 r:=Relation.EqvGen fun a b=>b=rev a∨b=face a
 iseqv:=Relation.EqvGen.is_equivalence _
abbrev Comp {α : Type*} (rev face:Perm α):=Quotient (cS rev face)
def mC {α : Type*} (rev face:Perm α) (x : α):Comp rev face:=
 Quotient.mk (cS rev face) x
def nC {α : Type*} [Fintype α] (rev face:Perm α) : ℕ:=
 Fintype.card (Comp rev face)
lemma Qh {α : Type*} [Fintype α] [DecidableEq α] {d r : α} (hb:d≠r) :
 Fintype.card {z : α // z≠d∧z≠r}+2=Fintype.card α:=by
 have hc:Fintype.card {z : α // z≠d∧z≠r} =
  Fintype.card {z : α // z∉({d,r} : Finset α)}:=by
  apply ZC
  exact
   { toFun:=fun z=>⟨z.1,by simp[z.2.1,z.2.2]⟩
     invFun:=fun z=>⟨z.1,by simpa using z.2⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl }
 rw[hc,Fintype.card_subtype_compl];have ha:Fintype.card {z : α // z∈({d,r} : Finset α)}=2:=(by rw[Fintype.card_coe,card_pair hb]);rw[ha]
 have: 2≤Fintype.card α:=by
  calc 2=({d,r} : Finset α).card:=(card_pair hb).symm
   _≤(univ:Finset α).card:=Finset.card_le_univ _
   _=Fintype.card α:=card_univ
 omega
lemma eCi {α : Type*} [Fintype α] [DecidableEq α]
 (rev:Perm α) (ha : ∀ d,rev (rev d)=d) (hb : ∀ d,rev d≠d) :
 Even (Fintype.card α):=by
 let S:Setoid α:=
  { r:=fun a b=>a=b∨a=rev b
    iseqv:=
     ⟨fun _=>Or.inl rfl,
      fun h=>by
       rcases h with rfl | rfl
       ·exact Or.inl rfl
       ·exact Or.inr (ha _).symm,
      fun h1 h2=>by
       rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
       ·exact Or.inl rfl
       ·exact Or.inr rfl
       ·exact Or.inr rfl
       ·exact Or.inl (ha _)⟩ }
 have hd : ∀ q:Quotient S,
  (Finset.univ.filter fun d : α=>Quotient.mk S d=q).card=2:=by
  intro q;refine Quotient.inductionOn q fun d=>?_
  have he:(Finset.univ.filter fun x : α=>Quotient.mk S x=Quotient.mk S d) =
   {d,rev d}:=by
   ext x
   simp only [mem_filter,mem_univ,true_and,mem_insert,
    ZQ]
   constructor
   ·intro hx
    rcases Zh hx with rfl | rfl
    ·exact Or.inl rfl
    ·exact Or.inr rfl
   ·rintro (rfl | rfl)
    ·exact Zg (Or.inl rfl)
    ·exact Zg (Or.inr rfl)
  rw[he,card_pair (hb d).symm]
 have hc:=Finset.card_eq_sum_card_fiberwise
  (f:=Quotient.mk S) (s:=univ) (t:=univ) (fun _ _=>mem_univ _)
 simp only [card_univ] at hc;rw[hc]
 have : ∑ q:Quotient S,
  (Finset.univ.filter fun x : α=>Quotient.mk S x=q).card =
  ∑ _q:Quotient S,2:=Finset.sum_congr rfl fun q _=>hd q
 rw[this,Finset.sum_const,card_univ,smul_eq_mul,mul_comm];exact even_two_mul _
lemma q6 {α : Type*} (rev face:Perm α)
 (ha : ∀ d,rev (rev d)=d) (a b : α) :
 Relation.EqvGen (fun x y=>y=rev x∨y=face x) a b↔
 Relation.EqvGen (fun x y=>y=rev x∨y=(rev.trans face) x) a b:=by
 constructor
 ·intro h;induction h with
  | rel x y hxy=>
   rcases hxy with rfl | rfl
   ·exact Zd x (rev x) (Or.inl rfl)
   ·have h1:Relation.EqvGen (fun x y=>y=rev x∨y=(rev.trans face) x) x (rev x):=
     Zd x (rev x) (Or.inl rfl)
    have h2:Relation.EqvGen (fun x y=>y=rev x∨y=(rev.trans face) x)
     (rev x) ((rev.trans face) (rev x)):=
     Zd (rev x) ((rev.trans face) (rev x)) (Or.inr rfl)
    simpa[Zu,ha] using Ze _ _ _ h1 h2
  | refl _=>exact .refl _
  | symm _ _ _ ih=>exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2=>exact .trans _ _ _ ih1 ih2
 ·intro h;induction h with
  | rel x y hxy=>
   rcases hxy with rfl | rfl
   ·exact Zd x (rev x) (Or.inl rfl)
   ·exact .trans _ _ _ (Zd x (rev x) (Or.inl rfl))
     (Zd (rev x) (face (rev x)) (Or.inr rfl))
  | refl _=>exact .refl _
  | symm _ _ _ ih=>exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2=>exact .trans _ _ _ ih1 ih2
lemma q7 {α : Type*} [Fintype α] (rev face:Perm α)
 (ha : ∀ d,rev (rev d)=d) :
 nC rev face=nC rev (rev.trans face):=by
 unfold nC;apply ZC
 exact
  { toFun:=Quotient.lift (mC rev (rev.trans face)) fun a b h=>
     Zg ((q6 rev face ha a b).mp h)
    invFun:=Quotient.lift (mC rev face) fun a b h=>
     Zg ((q6 rev face ha a b).mpr h)
    left_inv:=fun q=>Quotient.inductionOn q fun _=>rfl
    right_inv:=fun q=>Quotient.inductionOn q fun _=>rfl }
abbrev DP {α : Type*} (rev:Perm α) (d : α):={z : α // z≠d∧z≠rev d}
lemma Qa {α : Type*} (rev:Perm α) (hi : ∀ x,rev (rev x)=x) (d z : α)
 (hz:z≠d∧z≠rev d):rev z≠d∧rev z≠rev d:=
 ⟨fun h=>hz.2 (by rw[← hi z,h]),
  fun h=>hz.1 (by have:=Zz rev h;rwa [hi,hi] at this)⟩
lemma q9 {α : Type*} (rev:Perm α) (hi : ∀ x,rev (rev x)=x) (d z : α)
 (hz:z≠d∧z≠rev d):rev.symm z≠d∧rev.symm z≠rev d:=by
 have hs:rev.symm=rev:=(by ext x;apply rev.injective;simp[hi]);rw[hs];exact Qa rev hi d z hz
def rR {α : Type*} (rev:Perm α) (hi : ∀ x,rev (rev x)=x) (d : α) :
 Perm (DP rev d):=
 Qk rev (fun z=>z≠d∧z≠rev d)
  (Qa rev hi d) (q9 rev hi d)
lemma q8 {α : Type*} (rev:Perm α) (hi : ∀ x,rev (rev x)=x) (d : α) :
 ∀ z:DP rev d,rR rev hi d (rR rev hi d z)=z:=
 fun z=>Zx (hi z.1)
lemma Qe {α : Type*} (rev:Perm α) (hi : ∀ x,rev (rev x)=x)
 (hn : ∀ x,rev x≠x) (d : α) :
 ∀ z:DP rev d,rR rev hi d z≠z:=
 fun z h=>hn z.1 (Zz Subtype.val h)
def rF {α : Type*} (σ : Perm α) {d r : α} (hd : σ d=d) (hr : σ r=r) :
 Perm {z : α // z≠d∧z≠r}:=
 Qk σ (fun z=>z≠d∧z≠r)
  (fun z hz=>⟨fun h=>hz.1 (σ.injective (h.trans hd.symm)),
   fun h=>hz.2 (σ.injective (h.trans hr.symm))⟩)
  (fun z hz=>⟨fun h=>hz.1 (by have:=Zz σ h;simp[hd] at this;exact this),
   fun h=>hz.2 (by have:=Zz σ h;simp[hr] at this;exact this)⟩)
def Ql {α : Type*} (σ : Perm α) {d r : α} (hd : σ d=r) (hr : σ r=d) :
 Perm {z : α // z≠d∧z≠r}:=
 Qk σ (fun z=>z≠d∧z≠r)
  (fun z hz=>⟨fun h=>hz.2 (σ.injective (h.trans hr.symm)),
   fun h=>hz.1 (σ.injective (h.trans hd.symm))⟩)
  (fun z hz=>⟨fun h=>hz.2 (by have:=Zz σ h;simp[hd] at this;exact this),
   fun h=>hz.1 (by have:=Zz σ h;simp[hr] at this;exact this)⟩)
lemma qD {α : Type*} [Fintype α] [DecidableEq α]
 (σ : Perm α) {d r : α} (ha:d≠r) (hd : σ d=d) (hr : σ r=r) :
 nO (rF σ hd hr)+2=nO σ:=
 qe σ ha hd hr
lemma qC {α : Type*} [Fintype α] [DecidableEq α]
 (σ : Perm α) {d r : α} (ha:d≠r) (hd : σ d=r) (hr : σ r=d) :
 nO (Ql σ hd hr)+1=nO σ:=
 qy σ ha hd hr
lemma qj {α : Type*} (rev σ : Perm α)
 (hi : ∀ x,rev (rev x)=x) {d : α}
 (hd : σ d=d) (hr : σ (rev d)=rev d) :
 (rR rev hi d).trans (rF σ hd hr) =
 Ql (rev.trans σ) (by simp[Zu,hr])
  (by simp[Zu,hi,hd]):=by
 ext z;rfl
lemma qm {α : Type*} (rev σ : Perm α)
 (hi : ∀ x,rev (rev x)=x) {d : α}
 (hd : σ d=rev d) (hr : σ (rev d)=d) :
 (rR rev hi d).trans (Ql σ hd hr) =
 rF (rev.trans σ) (by simp[Zu,hr])
  (by simp[Zu,hi,hd]):=by
 ext z;rfl
private lemma qB {α : Type*} [Fintype α] [DecidableEq α]
 (rev face:Perm α) (hi : ∀ x,rev (rev x)=x) {d : α}
 (hh:face d=rev d) (hf:face (rev d)=d) :
 nC (rR rev hi d) (Ql face hh hf)+1=nC rev face:=by
 set α':=DP rev d;set hb:=rR rev hi d;set ha:=Ql face hh hf;let qd:Comp rev face:=mC rev face d
 have hk : ∀ a b,(cS rev face).r a b→
  ((a=d∨a=rev d)↔(b=d∨b=rev d)):=by
  intro a b hj;induction hj with
  | rel x y he=>
   rcases he with rfl | rfl
   ·constructor
    ·rintro (rfl | rfl)
     ·exact Or.inr rfl
     ·exact Or.inl (hi d)
    ·rintro (h | h)
     ·exact Or.inr (by rw[← hi x,h])
     ·exact Or.inl (by have:=Zz rev h;rwa [hi,hi] at this)
   ·constructor
    ·rintro (rfl | rfl)
     ·exact Or.inr hh
     ·exact Or.inl hf
    ·rintro (h | h)
     ·exact Or.inr (face.injective (h.trans hf.symm))
     ·exact Or.inl (face.injective (h.trans hh.symm))
  | refl _=>rfl
  | symm _ _ _ ih=>exact ih.symm
  | trans _ _ _ _ _ ih1 ih2=>exact ih1.trans ih2
 have hrel : ∀ a b : α',
  (cS hb ha).r a b↔(cS rev face).r a.1 b.1:=by
  intro a b;constructor
  ·intro h;induction h with
   | rel x y he=>
    rcases he with rfl | rfl
    ·exact Zd _ _ (Or.inl rfl)
    ·exact Zd _ _ (Or.inr rfl)
   | refl _=>exact .refl _
   | symm _ _ _ ih=>exact .symm _ _ ih
   | trans _ _ _ _ _ ih1 ih2=>exact .trans _ _ _ ih1 ih2
  ·intro h
   have hg : ∀ x y : α,(cS rev face).r x y→
    ∀ (hx:x≠d∧x≠rev d) (hy:y≠d∧y≠rev d),
     (cS hb ha).r ⟨x,hx⟩ ⟨y,hy⟩:=by
    intro x y he;induction he with
    | rel u v huv=>
     intro hu hv;rcases huv with rfl | rfl
     ·exact Zd _ _ (Or.inl rfl)
     ·exact Zd _ _ (Or.inr rfl)
    | refl _=>intro _ _;exact .refl _
    | symm _ _ _ ih=>intro hu hv;exact .symm _ _ (ih hv hu)
    | trans u v w h1 _ ih1 ih2=>
     intro hu hw
     have hv:v≠d∧v≠rev d:=
      ⟨fun hv1=>by
       rcases (hk u v h1).mpr (Or.inl hv1) with h' | h' <;> tauto,
       fun hv2=>by
        rcases (hk u v h1).mpr (Or.inr hv2) with h' | h' <;> tauto⟩
     exact .trans _ _ _ (ih1 hu hv) (ih2 hv hw)
   exact hg a.1 b.1 h a.2 b.2
 let e:Comp hb ha ≃ {q:Comp rev face // q≠qd}:=
  { toFun:=Quotient.lift (fun z=>⟨mC rev face z.1,fun heq=>by
     rcases (hk d z.1 (Zh heq).symm).mp (Or.inl rfl) with h1 | h2
     ·exact z.2.1 h1
     ·exact z.2.2 h2⟩) fun a b hj=>Zx (Zg ((hrel a b).mp hj))
    invFun:=fun q=>mC hb ha ⟨q.1.out,
     ⟨fun h=>q.2 (by change q.1=mC rev face d;rw[← Zi q.1];exact Zz _ h),
      fun h=>q.2 (by
       change q.1=mC rev face d;rw[← Zi q.1,h]
       exact Zg (Zf _ _ (Zd d (rev d) (Or.inl rfl))))⟩⟩
    left_inv:=fun q=>Quotient.inductionOn q fun z=>
     Zg ((hrel _ z).mpr (Zh (Zi (mC rev face z.1))))
    right_inv:=fun q=>Zx (Zi q.1) }
 have hc:=ZC e
 have hd:Fintype.card {q:Comp rev face // q≠qd}+1=nC rev face:=by
  rw[Fintype.card_subtype_compl,nC]
  have:Fintype.card {q:Comp rev face // q=qd}=1:=Fintype.card_unique
  rw[this];have hpos:0 < Fintype.card (Comp rev face):=Fintype.card_pos_iff.mpr ⟨qd⟩;omega
 unfold nC at hd ⊢;omega
private lemma ql {α : Type*} [Fintype α] [DecidableEq α]
 (rev face:Perm α) (hi : ∀ x,rev (rev x)=x) {d : α}
 (hb:face d=d) (ha:face (rev d)=rev d) :
 nC (rR rev hi d) (rF face hb ha)+1=nC rev face:=by
 have h1:=q7 rev face hi;have h2:=qB rev (rev.trans face) hi (d:=d)
  (by change face (rev d)=rev d;exact ha)
  (by change face (rev (rev d))=d;rw[hi];exact hb)
 have h3:=q7 (rR rev hi d) (rF face hb ha)
  (q8 rev hi d)
 rw[h1,h3,qj rev face hi hb ha];exact h2
private lemma QQ {α : Type*} [Fintype α] [DecidableEq α]
 (rev vert:Perm α) (hi : ∀ x,rev (rev x)=x) (hn : ∀ x,rev x≠x)
 {d : α} (haz:vert d≠d) (ha0:vert (rev d)≠rev d)
 (hS : ¬ (vert d=rev d∧vert (rev d)=d)) :
 let v1:=swap d (vert d)*vert;let v2:=swap (rev d) (v1 (rev d))*v1
 ∃ (had:v2 d=d) (h3:v2 (rev d)=rev d),
  nC (rR rev hi d) (rF v2 had h3)≤nC rev vert+1∧
  (¬ SameCycle (rev.trans vert) d (rev d)→
   nC (rR rev hi d) (rF v2 had h3)≤nC rev vert):=by
 intro v1 v2;have hax:d≠rev d:=(hn d).symm;have hai:v1 d=d:=by simp[v1,Zo,Zs]
 have hg : ∀ x,vert x≠d→vert x≠vert d→v1 x=vert x:=fun x h1 h2=>
  qM vert h1 h2
 have hb:v1 (rev d)≠d:=by
  intro hav;change swap d (vert d) (vert (rev d))=d at hav
  by_cases h1:vert (rev d)=d
  ·rw[h1,Zr] at hav;exact haz hav
  ·by_cases h2:vert (rev d)=vert d
   ·exact hax (vert.injective h2.symm)
   ·rw[Zq h1 h2] at hav;exact h1 hav
 have hc:v1 (rev d)≠rev d:=by
  intro hav;change swap d (vert d) (vert (rev d))=rev d at hav
  by_cases h1:vert (rev d)=d
  ·rw[h1,Zr] at hav;exact hS ⟨hav,h1⟩
  ·by_cases h2:vert (rev d)=vert d
   ·exact hax (vert.injective h2.symm)
   ·rw[Zq h1 h2] at hav;exact ha0 hav
 have had:v2 d=d:=(by change swap (rev d) (v1 (rev d)) (v1 d)=d;rw[hai,Zq hax hb.symm]);have h3:v2 (rev d)=rev d:=(by simp[v2,Zo,Zs]);refine ⟨had,h3,?_⟩
 set α':=DP rev d;set h4:=rR rev hi d;set hP:=rF v2 had h3;have hz : ∀ x : α,x≠d→x≠rev d→vert x≠d→vert x≠rev d→v2 x=vert x:=by intro x ha2 har h1 h2;have hap:v1 x=vert x:=hg x h1 (fun h=>ha2 (vert.injective h));change swap (rev d) (v1 (rev d)) (v1 x)=vert x;rw[Zq (by rwa [hap]) (fun h=>har (v1.injective h)),hap]
 have hF : ∃ w1 : α',(vert d=rev d→w1.1=v1 (rev d))∧(vert d≠rev d→w1.1=vert d):=by
  by_cases h:vert d=rev d
  ·exact ⟨⟨v1 (rev d),hb,hc⟩,fun _=>rfl,fun h'=>absurd h h'⟩
  ·exact ⟨⟨vert d,haz,h⟩,fun h'=>absurd h' h,fun _=>rfl⟩
 obtain ⟨w1,hp,hL⟩:=hF;let w2 : α':=⟨v1 (rev d),hb,hc⟩
 have hE : ∀ x : α',vert x.1=d→hP x=w1:=fun x hx=>by
  apply Zx
  have hap:v1 x.1=vert d:=(by simp[v1,Zo,hx]);change swap (rev d) (v1 (rev d)) (v1 x.1)=w1.1
  by_cases h:vert d=rev d
  ·rw[hap,h,Zr,hp h]
  ·rw[hap,Zq h (fun hav=>x.2.2 (v1.injective (hap.trans hav))),hL h]
 have hG : ∀ x : α',vert x.1=rev d→hP x=w2:=fun x hx=>by
  apply Zx
  have hap:v1 x.1=rev d:=(by rw[hg x.1 (by rw[hx];exact hax.symm) (fun h=>x.2.1 (vert.injective h)),hx]);change swap (rev d) (v1 (rev d)) (v1 x.1)=v1 (rev d);rw[hap,Zr]
 have ha : ∀ a b : α',(cS h4 hP).r a b→
  (cS rev vert).r a.1 b.1:=by
  have hK : ∀ x,(cS rev vert).r x (v1 x):=fun x=>by
   change (cS rev vert).r x (swap d (vert d) (vert x));have hx:(cS rev vert).r x (vert x):=Zd x (vert x) (Or.inr rfl)
   by_cases h1:vert x=d
   ·rw[h1,Zr];exact .trans _ _ _ (by rwa [← h1]) (Zd d (vert d) (Or.inr rfl))
   ·by_cases h2:vert x=vert d
    ·rw[h2,Zs];exact .trans _ _ _ (by rwa [← h2]) (Zf _ _ (Zd d (vert d) (Or.inr rfl)))
    ·rw[Zq h1 h2];exact hx
  have ho : ∀ x,(cS rev vert).r x (v2 x):=fun x=>by
   change (cS rev vert).r x (swap (rev d) (v1 (rev d)) (v1 x))
   by_cases h1:v1 x=rev d
   ·rw[h1,Zr];exact .trans _ _ _ (by rw[← h1];exact hK x) (hK (rev d))
   ·by_cases h2:v1 x=v1 (rev d)
    ·rw[h2,Zs];exact .trans _ _ _ (by rw[← h2];exact hK x) (Zf _ _ (hK (rev d)))
    ·rw[Zq h1 h2];exact hK x
  intro a b ha4;induction ha4 with
  | rel x y has=>
   rcases has with rfl | rfl
   ·exact Zd _ _ (Or.inl rfl)
   ·exact ho x.1
  | refl _=>exact .refl _
  | symm _ _ _ ih=>exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2=>exact .trans _ _ _ ih1 ih2
 let φ : Comp h4 hP→Comp rev vert:=
  Quotient.lift (fun z=>mC rev vert z.1) fun a b ha4=>
   Zg (ha a b ha4)
 let R':=(cS h4 hP).r;let P (x : α):Prop:=∀ hx:x≠d∧x≠rev d,R' ⟨x,hx⟩ w1∨R' ⟨x,hx⟩ w2
 let Q (x y : α):Prop:=
  (∀ (hx:x≠d∧x≠rev d) (hy:y≠d∧y≠rev d),R' ⟨x,hx⟩ ⟨y,hy⟩∨(P x∧P y))∧
  ((x=d∨x=rev d)→P y)∧
  ((y=d∨y=rev d)→P x)
 have hQ : ∀ x y,(cS rev vert).r x y→Q x y:=by
  intro x y has;induction has with
  | rel u v huv=>
   rcases huv with rfl | rfl
   ·refine ⟨fun hu hv=>Or.inl (Zd (⟨u,hu⟩ : α') ⟨rev u,hv⟩ (Or.inl rfl)),
     fun hu hv=>?_,fun hv hu=>?_⟩
    ·rcases hu with h1 | h2
     ·rw[h1] at hv;exact absurd rfl hv.2
     ·rw[h2,hi] at hv;exact absurd rfl hv.1
    ·rcases hv with h1 | h2
     ·have:u=rev d:=by have:=Zz rev h1;rwa [hi] at this
      exact absurd this hu.2
     ·have:u=d:=by have:=Zz rev h2;rwa [hi,hi] at this
      exact absurd this hu.1
   ·refine ⟨fun hu hv=>Or.inl (by
     have hav:hP ⟨u,hu⟩=⟨vert u,hv⟩:=Zx (hz u hu.1 hu.2 hv.1 hv.2)
     rw[← hav];exact Zd (⟨u,hu⟩ : α') (hP ⟨u,hu⟩) (Or.inr rfl)),
     fun hu hv=>?_,fun hv hu=>?_⟩
    ·rcases hu with h1 | h2
     ·left
      have hT:vert d≠rev d:=by
       have:=hv.2;rw[h1] at this;exact this
      have hM:(⟨vert u,hv⟩ : α')=w1:=Zx (by
       show vert u=w1.1;rw[h1,hL hT])
      rw[hM]
     ·right
      have hae:v1 u=vert u:=
       hg u hv.1 (fun h=>hax (vert.injective (h.symm.trans (Zz vert h2))))
      have hM:(⟨vert u,hv⟩ : α')=w2:=Zx (by
       show vert u=v1 (rev d);rw[← hae,h2])
      rw[hM]
    ·rcases hv with h1 | h2
     ·left;have:=hE ⟨u,hu⟩ h1;rw[← this];exact Zd (⟨u,hu⟩ : α') (hP ⟨u,hu⟩) (Or.inr rfl)
     ·right;have:=hG ⟨u,hu⟩ h2;rw[← this];exact Zd (⟨u,hu⟩ : α') (hP ⟨u,hu⟩) (Or.inr rfl)
  | refl _=>
   exact ⟨fun _ _=>Or.inl (.refl _),
    fun hx hy=>by
     rcases hx with h | h <;> [exact absurd h hy.1;exact absurd h hy.2],
    fun hy hx=>by
     rcases hy with h | h <;> [exact absurd h hx.1;exact absurd h hx.2]⟩
  | symm _ _ _ ih=>
   exact ⟨fun hy hx=>(ih.1 hx hy).elim (fun h=>Or.inl (Zf _ _ h))
    (fun ⟨h1,h2⟩=>Or.inr ⟨h2,h1⟩),
    ih.2.2,ih.2.1⟩
  | trans u v w _ _ ih1 ih2=>
   have hah : ∀ {a b c : α'},R' a b→R' b c→R' a c:=
    fun h1 h2=>(cS h4 hP).trans h1 h2
   have hay : ∀ {a b : α'},R' a b→R' b a:=
    fun h1=>(cS h4 hP).symm h1
   refine ⟨fun hu hw=>?_,fun hu hw=>?_,fun hw hu=>?_⟩
   ·by_cases hv:v≠d∧v≠rev d
    ·rcases ih1.1 hu hv with h1' | ⟨pu,pv⟩
     ·rcases ih2.1 hv hw with h2' | ⟨pv',pw⟩
      ·exact Or.inl (hah h1' h2')
      ·exact Or.inr ⟨fun _=>(pv' hv).elim (fun h=>Or.inl (hah h1' h))
        (fun h=>Or.inr (hah h1' h)),pw⟩
     ·rcases ih2.1 hv hw with h2' | ⟨_,pw⟩
      ·exact Or.inr ⟨pu,fun _=>(pv hv).elim
        (fun h=>Or.inl (hah (hay h2') h))
        (fun h=>Or.inr (hah (hay h2') h))⟩
      ·exact Or.inr ⟨pu,pw⟩
    ·have haj:v=d∨v=rev d:=(not_and_or.mp hv).imp not_not.mp not_not.mp;exact Or.inr ⟨ih1.2.2 haj,ih2.2.1 haj⟩
   ·by_cases hv:v≠d∧v≠rev d
    ·rcases ih2.1 hv hw with h2' | ⟨_,pw⟩
     ·exact (ih1.2.1 hu hv).elim
       (fun h=>Or.inl (hah (hay h2') h))
       (fun h=>Or.inr (hah (hay h2') h))
     ·exact pw hw
    ·exact ih2.2.1 ((not_and_or.mp hv).imp not_not.mp not_not.mp) hw
   ·by_cases hv:v≠d∧v≠rev d
    ·rcases ih1.1 hu hv with h1' | ⟨pu,_⟩
     ·exact (ih2.2.2 hw hv).elim
       (fun h=>Or.inl (hah h1' h))
       (fun h=>Or.inr (hah h1' h))
     ·exact pu hu
    ·exact ih1.2.2 ((not_and_or.mp hv).imp not_not.mp not_not.mp) hu
 let qd:Comp rev vert:=mC rev vert d;let hal:Comp h4 hP:=mC h4 hP w1;let han:Comp h4 hP:=mC h4 hP w2
 have h8 : ∀ q₁ q₂ : Comp h4 hP,φ q₁=φ q₂→q₁≠hal→q₁≠han→q₁=q₂:=by
  intro q₁ q₂ hav h6 h7
  revert hav h6 h7
  refine Quotient.inductionOn₂ q₁ q₂ fun x y hav h6 h7=>?_
  rcases (hQ x.1 y.1 (Zh hav)).1 x.2 y.2 with h' | ⟨hx,_⟩
  ·exact Zg h'
  ·rcases hx x.2 with h1 | h2
   ·exact absurd (Zg h1) h6
   ·exact absurd (Zg h2) h7
 have h9: 1≤nC rev vert:=
  Nat.pos_of_ne_zero fun h0=>by
   have:=Fintype.card_pos_iff.mpr (⟨qd⟩:Nonempty (Comp rev vert))
   unfold nC at h0;omega
 constructor
 ·let S:Finset (Comp h4 hP):=Finset.univ.filter fun q=>q≠hal∧q≠han
  have hB:Set.InjOn φ (S:Set (Comp h4 hP)):=fun q₁ hq₁ q₂ hq₂ hav=>
   h8 q₁ q₂ hav (mem_filter.mp hq₁).2.1 (mem_filter.mp hq₁).2.2
  have he : ∀ q∈S,φ q≠qd:=fun q hq hav=>by
   have h1:=(mem_filter.mp hq).2
   revert hav h1
   refine Quotient.inductionOn q fun x hav h1=>?_
   rcases (hQ x.1 d (Zh hav)).2.2 (Or.inl rfl) x.2 with h' | h'
   ·exact h1.1 (Zg h')
   ·exact h1.2 (Zg h')
  have hl: S.card≤nC rev vert-1:=by
   have hZ:S.image φ⊆Finset.univ.erase qd:=fun q hq=>by obtain ⟨q',hat,rfl⟩:=mem_image.mp hq;exact mem_erase.mpr ⟨he q' hat,mem_univ _⟩
   have haq:=card_le_card hZ
   rw[card_image_of_injOn hB,card_erase_of_mem (mem_univ qd),
    card_univ] at haq
   exact haq
  have haa:Fintype.card (Comp h4 hP)≤S.card+2:=by
   have h5:(univ:Finset (Comp h4 hP))⊆S∪{hal,han}:=fun q _=>by
    by_cases h1:q=hal
    ·simp[h1]
    ·by_cases h2:q=han
     ·simp[h2]
     ·simp[S,h1,h2]
   calc Fintype.card (Comp h4 hP)
    = (univ:Finset (Comp h4 hP)).card:=card_univ.symm
    _≤(S∪{hal,han}).card:=card_le_card h5
    _≤S.card+({hal,han} : Finset _).card:=card_union_le _ _
    _≤S.card+2:=Nat.add_le_add_left Finset.card_le_two _
  unfold nC at hl h9 ⊢;omega
 ·intro hV
  set face:Perm α:=rev.trans vert
  have hac:hal=han:=by
   apply Zg
   have hs:face d=vert (rev d):=rfl
   by_cases hd:face d=d
   ·have hA:vert (rev d)=d:=hd;have hm:v1 (rev d)=vert d:=(by simp[v1,Zo,hA]);have hh:vert d≠rev d:=fun h=>hS ⟨h,hA⟩;have hR:w1=w2:=Zx ((hL hh).trans hm.symm);rw[hR]
   ·have hI : ∀ k : ℕ,(face ^ k) d≠rev d:=fun k hk=>hV ⟨k,by exact_mod_cast hk⟩
    have hau:=qF face d;let m:=Nat.find hau;have hC:0 < m:=(Nat.find_spec hau).1;have hY:(face ^ m) d=d:=(Nat.find_spec hau).2
    have hH : ∀ i,0 < i→i < m→(face ^ i) d≠d:=fun i h1 h2 hav=>
     Nat.find_min hau h2 ⟨h1,hav⟩
    have hr: 2≤m:=by
     by_contra hlt;have ham:m=1:=by omega
     rw[ham,pow_one] at hY;exact hd hY
    have hW : ∀ (i : ℕ) (haw: 1 ≤ i) (haf:i+1 < m),
     R' ⟨(face ^ i) d,hH i (by omega) (by omega),hI i⟩
      ⟨(face ^ (i+1)) d,hH (i+1) (Nat.succ_pos i) haf,hI (i+1)⟩:=by
     intro i haw haf
     have h1:(face ^ i) d≠d∧(face ^ i) d≠rev d:=
      ⟨hH i (by omega) (by omega),hI i⟩
     have h2:(face ^ (i+1)) d≠d∧(face ^ (i+1)) d≠rev d:=
      ⟨hH (i+1) (Nat.succ_pos i) haf,hI (i+1)⟩
     have hag:=Qa rev hi d _ h1;have hN:vert (rev ((face ^ i) d))=(face ^ (i+1)) d:=by rw[ZU,Zo];simp[face,Zu]
     have hO:R' ⟨(face ^ i) d,h1⟩ ⟨rev ((face ^ i) d),hag⟩:=
      Zd _ _ (Or.inl rfl)
     have hU:R' ⟨rev ((face ^ i) d),hag⟩ ⟨(face ^ (i+1)) d,h2⟩:=by
      have:hP ⟨rev ((face ^ i) d),hag⟩=⟨(face ^ (i+1)) d,h2⟩:=Zx (by
       change v2 (rev ((face ^ i) d))=(face ^ (i+1)) d
       rw[hz _ hag.1 hag.2 (by rw[hN];exact h2.1) (by rw[hN];exact h2.2),hN])
      rw[← this];exact Zd _ _ (Or.inr rfl)
     exact (cS h4 hP).trans hO hU
    have hX : ∀ (k : ℕ) (hao: 1 ≤ k) (ha1:k < m),
     R' ⟨(face ^ 1) d,hH 1 Nat.one_pos hr,hI 1⟩
      ⟨(face ^ k) d,hH k (by omega) ha1,hI k⟩:=by
     intro k hao ha1;induction k with
     | zero=>omega
     | succ k ih=>
      by_cases hak:k=0
      ·subst hak;exact (cS h4 hP).refl _
      ·exact (cS h4 hP).trans (ih (by omega) (by omega)) (hW k (by omega) ha1)
    have hJ:(⟨(face ^ 1) d,hH 1 Nat.one_pos hr,hI 1⟩ : α')=w2:=by apply Zx;change (face ^ 1) d=v1 (rev d);rw[pow_one,hs];exact (hg (rev d) hd (fun h=>hax (vert.injective h).symm)).symm
    have hf:(face ^ (m-1)) d≠d∧(face ^ (m-1)) d≠rev d:=
     ⟨hH (m-1) (by omega) (by omega),hI (m-1)⟩
    have ha3:=Qa rev hi d _ hf
    have hj:vert (rev ((face ^ (m-1)) d))=d:=by
     have:face ((face ^ (m-1)) d)=d:=by rw[← Zo,← ZU,Nat.sub_add_cancel hC,hY]
     simpa[face,Zu,hi] using this
    have ht:R' ⟨(face ^ (m-1)) d,hf⟩ w1:=
     .trans _ _ _ (Zd _ _ (Or.inl rfl))
      (by rw[← (hE ⟨rev ((face ^ (m-1)) d),ha3⟩ hj)];exact Zd _ _ (Or.inr rfl))
    have hD:R' w2 w1:=by
     have:=hX (m-1) (by omega) (by omega)
     rw[hJ] at this;exact .trans _ _ _ this ht
    exact Zf _ _ hD
  let S:Finset (Comp h4 hP):=Finset.univ.filter fun q=>q≠hal
  have hB:Set.InjOn φ (S:Set (Comp h4 hP)):=fun q₁ hq₁ q₂ hq₂ hav=>
   h8 q₁ q₂ hav (mem_filter.mp hq₁).2 (by rw[← hac];exact (mem_filter.mp hq₁).2)
  have he : ∀ q∈S,φ q≠qd:=fun q hq hav=>by
   have h1:=(mem_filter.mp hq).2
   revert hav h1
   refine Quotient.inductionOn q fun x hav h1=>?_
   rcases (hQ x.1 d (Zh hav)).2.2 (Or.inl rfl) x.2 with h' | h'
   ·exact h1 (Zg h')
   ·exact h1 (by rw[hac];exact Zg h')
  have hl: S.card≤nC rev vert-1:=by
   have hZ:S.image φ⊆Finset.univ.erase qd:=fun q hq=>by obtain ⟨q',hat,rfl⟩:=mem_image.mp hq;exact mem_erase.mpr ⟨he q' hat,mem_univ _⟩
   have haq:=card_le_card hZ
   rw[card_image_of_injOn hB,card_erase_of_mem (mem_univ qd),
    card_univ] at haq
   exact haq
  have haa:Fintype.card (Comp h4 hP)=S.card+1:=by
   have:S=Finset.univ.erase hal:=by ext q;simp[S]
   rw[this,card_erase_of_mem (mem_univ hal),card_univ]
   have:=Fintype.card_pos_iff.mpr (⟨hal⟩:Nonempty (Comp h4 hP))
   omega
  unfold nC at hl h9 ⊢;omega
private lemma Qb {α : Type} [Fintype α] [DecidableEq α]
 (rev face:Perm α) (hi : ∀ x,rev (rev x)=x) (hn : ∀ x,rev x≠x)
 {d : α} (hH:(rev.trans face) d=d) (hM:(rev.trans face) (rev d)≠rev d) :
 let v1:=swap (rev d) ((rev.trans face) (rev d))*(rev.trans face)
 ∃ (hA:v1 d=d) (hq:v1 (rev d)=rev d),
  let hw:=rR rev hi d;let hk:=rF v1 hA hq;let ho:=hw.trans hk
  Fintype.card (DP rev d)+2=Fintype.card α∧
  nO hk+1=nO (rev.trans face)∧
  nO ho=nO face∧
  nC hw ho=nC rev face:=by
 intro v1;set hs:=rev.trans face;have hD:d≠rev d:=(hn d).symm;have hL:face d=hs (rev d):=(by simp[hs,Zu,hi]);have hJ:face (rev d)=d:=(by simpa[hs,Zu] using hH);have hq:v1 (rev d)=rev d:=by simp[v1,Zo,Zs]
 have hf:hs (rev d)≠d:=fun h=>by
  have:face d=face (rev d):=by rw[hL,h,hJ]
  exact hD (face.injective this)
 have hA:v1 d=d:=(by change swap (rev d) (hs (rev d)) (hs d)=d;rw[hH,Zq hD hf.symm]);refine ⟨hA,hq,?_⟩
 set α':=DP rev d;set hw:=rR rev hi d;set hk:=rF v1 hA hq;set ho:=hw.trans hk;have hj:Fintype.card α'+2=Fintype.card α:=Qh hD
 have hV:nO hk+1=nO hs:=by
  have h1:nO v1=nO hs+1:=
   qz hs hM.symm ⟨1,by simp[hs,Zu,hi]⟩
  have h2:nO hk+2=nO v1:=
   qD v1 hD hA hq
  omega
 have hF:nO ho=nO face:=by
  let f1:Perm α:=rev.trans v1;have hh:f1=swap (rev d) (hs (rev d))*face:=(by ext x;simp[f1,v1,hs,Zu,hi]);have hp:f1 d=rev d:=hq;have hm:f1 (rev d)=d:=(by simp[f1,Zu,hi,hA]);have hl:face.SameCycle (rev d) (hs (rev d)):=(by refine ⟨2,?_⟩;change face (face (rev d))=hs (rev d);rw[hJ,hL]);have h1:nO f1=nO face+1:=by rw[hh];exact qz face hM.symm hl
  have h2:nO ho+1=nO f1:=by
   have hN:ho=Ql f1 hp hm:=(by ext z;rfl);rw[hN];exact qC f1 hD hp hm
  omega
 have hC:nC hw ho=nC rev face:=by
  let R:=(cS rev face).r;let R':=(cS hw ho).r;have hO : ∀ {a b c : α},R a b→R b c→R a c:=fun h1 h2=>(cS rev face).trans h1 h2;have hG : ∀ {a b : α},R a b→R b a:=fun h1=>(cS rev face).symm h1;have hy : ∀ {a b c : α'},R' a b→R' b c→R' a c:=fun h1 h2=>(cS hw ho).trans h1 h2;have ht : ∀ {a b : α'},R' a b→R' b a:=fun h1=>(cS hw ho).symm h1
  have hd : ∀ x : α',(ho x).1=swap (rev d) (hs (rev d)) (face x.1):=fun x=>by change v1 (rev x.1)=swap (rev d) (hs (rev d)) (face x.1);simp[v1,hs,Zo,Zu,hi]
  let w : α':=⟨hs (rev d),hf,hM⟩
  have he:R d w.1:=by
   show Relation.EqvGen (fun a b=>b=rev a∨b=face a) d (hs (rev d))
   rw[← hL];exact Zd d (face d) (Or.inr rfl)
  have hc:R (rev d) w.1:=by
   have h1:R (rev d) d:=
    Zd (rev d) d (Or.inr hJ.symm)
   exact hO h1 he
  have hr : ∀ a b : α',R' a b→R a.1 b.1:=by
   intro a b hP;induction hP with
   | rel x y hxy=>
    rcases hxy with rfl | rfl
    ·exact Zd _ _ (Or.inl rfl)
    ·have hx:R x.1 (face x.1):=Zd x.1 (face x.1) (Or.inr rfl)
     rw[hd]
     by_cases h1:face x.1=rev d
     ·rw[h1,Zr];have hI:R x.1 (rev d):=(by have:=hx;rw[h1] at this;exact this);exact hO hI hc
     ·by_cases h2:face x.1=hs (rev d)
      ·rw[h2,Zs];have hE:R x.1 w.1:=(by have:=hx;rw[h2] at this;exact this);exact hO hE (hG hc)
      ·rw[Zq h1 h2];exact hx
   | refl _=>exact (cS rev face).refl _
   | symm _ _ _ ih=>exact hG ih
   | trans _ _ _ _ _ ih1 ih2=>exact hO ih1 ih2
  have hg : ∀ x : α,¬ (x≠d∧x≠rev d)→x=d∨x=rev d:=fun x hx=>
   (not_and_or.mp hx).imp not_not.mp not_not.mp
  have hQ : ∀ a b : α,R a b→
   (∀ (ha:a≠d∧a≠rev d) (hb:b≠d∧b≠rev d),R' ⟨a,ha⟩ ⟨b,hb⟩)∧
   ((a=d∨a=rev d)→∀ (hb:b≠d∧b≠rev d),R' w ⟨b,hb⟩)∧
   ((b=d∨b=rev d)→∀ (ha:a≠d∧a≠rev d),R' ⟨a,ha⟩ w):=by
   intro a b hP;induction hP with
   | rel u v huv=>
    rcases huv with rfl | rfl
    ·refine ⟨fun hu hv=>Zd (⟨u,hu⟩ : α') ⟨rev u,hv⟩ (Or.inl rfl),
      fun hu hv=>by
       rcases hu with h1 | h2
       ·rw[h1] at hv;exact absurd rfl hv.2
       ·rw[h2,hi] at hv;exact absurd rfl hv.1,
      fun hv hu=>by
       rcases hv with h1 | h2
       ·exact absurd (by have:=Zz rev h1;rwa [hi] at this) hu.2
       ·exact absurd (by have:=Zz rev h2;rwa [hi,hi] at this) hu.1⟩
    ·refine ⟨fun hu hv=>by
      have hN:ho ⟨u,hu⟩=⟨face u,hv⟩:=Zx (by
       rw[hd,Zq hv.2
        (fun h=>hu.1 (face.injective (h.trans hL.symm)))])
      rw[← hN];exact Zd (⟨u,hu⟩ : α') (ho ⟨u,hu⟩) (Or.inr rfl),
      fun hu hv=>by
       rcases hu with h1 | h2
       ·have hN:(⟨face u,hv⟩ : α')=w:=Zx (by show face u=hs (rev d);rw[h1,hL]);rw[hN]
       ·rw[h2,hJ] at hv;exact absurd rfl hv.1,
      fun hv hu=>by
       rcases hv with h1 | h2
       ·exact absurd (face.injective (h1.trans hJ.symm)) hu.2
       ·have:ho ⟨u,hu⟩=w:=Zx (by rw[hd,h2,Zr])
        rw[← this];exact Zd (⟨u,hu⟩ : α') (ho ⟨u,hu⟩) (Or.inr rfl)⟩
   | refl _=>
    exact ⟨fun _ _=>(cS hw ho).refl _,
     fun hx hb=>by
      rcases hx with h | h <;> [exact absurd h hb.1;exact absurd h hb.2],
     fun hx ha=>by
      rcases hx with h | h <;> [exact absurd h ha.1;exact absurd h ha.2]⟩
   | symm _ _ _ ih=>
    exact ⟨fun hv hu=>ht (ih.1 hu hv),
     fun hv hu=>ht (ih.2.2 hv hu),
     fun hu hv=>ht (ih.2.1 hu hv)⟩
   | trans u v w' _ _ ih1 ih2=>
    refine ⟨fun hu hw'=>?_,fun hu hw'=>?_,fun hw' hu=>?_⟩
    ·by_cases hv:v≠d∧v≠rev d
     ·exact hy (ih1.1 hu hv) (ih2.1 hv hw')
     ·exact hy (ih1.2.2 (hg v hv) hu) (ih2.2.1 (hg v hv) hw')
    ·by_cases hv:v≠d∧v≠rev d
     ·exact hy (ih1.2.1 hu hv) (ih2.1 hv hw')
     ·exact ih2.2.1 (hg v hv) hw'
    ·by_cases hv:v≠d∧v≠rev d
     ·exact hy (ih1.1 hu hv) (ih2.2.2 hw' hv)
     ·exact ih1.2.2 (hg v hv) hu
  let e:Comp hw ho ≃ Comp rev face:=
   { toFun:=Quotient.lift (fun z=>mC rev face z.1) fun a b hP=>Zg (hr a b hP)
     invFun:=Quotient.lift (fun z=>
      if hz:z≠d∧z≠rev d then mC hw ho ⟨z,hz⟩ else mC hw ho w) fun a b hP=>by
       by_cases ha:a≠d∧a≠rev d <;> by_cases hb:b≠d∧b≠rev d
       ·simp only [dif_pos ha,dif_pos hb];exact Zg ((hQ a b hP).1 ha hb)
       ·simp only [dif_pos ha,dif_neg hb]
        have hK:R b w.1:=by rcases hg b hb with rfl | rfl <;> [exact he;exact hc]
        exact Zg ((hQ a w.1 (hO hP hK)).1 ha w.2)
       ·simp only [dif_neg ha,dif_pos hb]
        have hB:R w.1 a:=hG (by rcases hg a ha with rfl | rfl <;> [exact he;exact hc])
        exact Zg ((hQ w.1 b (hO hB hP)).1 w.2 hb)
       ·simp only [dif_neg ha,dif_neg hb]
     left_inv:=fun q=>Quotient.inductionOn q fun z=>by change (if hz:z.1≠d∧z.1≠rev d then mC hw ho ⟨z.1,hz⟩ else mC hw ho w)=mC hw ho z;rw[dif_pos z.2]
     right_inv:=fun q=>Quotient.inductionOn q fun z=>by
      by_cases hz:z≠d∧z≠rev d
      ·dsimp only [Quotient.lift_mk];rw[dif_pos hz];rfl
      ·dsimp only [Quotient.lift_mk];rw[dif_neg hz]
       apply Zg
       exact hG (by rcases hg z hz with rfl | rfl <;> [exact he;exact hc]) }
  unfold nC;exact ZC e
 exact ⟨hj,hV,hF,hC⟩
theorem Qg (n : ℕ) : ∀ {α : Type} [Fintype α] [DecidableEq α],
 Fintype.card α≤n→
 ∀ (rev face:Perm α),
  (∀ d,rev (rev d)=d)→(∀ d,rev d≠d)→
  nO face+nO (rev.trans face)≤Fintype.card α / 2+2*nC rev face:=by
 induction n using Nat.strong_induction_on with
 | h n ih=>
  intro α _ _ hcard rev face hi hn
  by_cases hd:IsEmpty α
  ·have h0:Fintype.card α=0:=Fintype.card_eq_zero;have h1:nO face=0:=Fintype.card_eq_zero;have h2:nO (rev.trans face)=0:=Fintype.card_eq_zero;omega
  ·have hne:Nonempty α:=not_isEmpty_iff.mp hd
   obtain ⟨E,hE⟩:=eCi rev hi hn;let d : α:=Classical.arbitrary α;have hA:d≠rev d:=(hn d).symm;set hr:Perm α:=rev.trans face
   by_cases hB:hr d=d
   ·by_cases hI:hr (rev d)=rev d
    ·have hH:face d=rev d:=by simpa[hr,Zu,hi] using hI
     have hG:face (rev d)=d:=(by simpa[hr,Zu] using hB);have hj:Fintype.card (DP rev d)+2=Fintype.card α:=Qh hA;have hF:=qC face hA hH hG;have hV:nO ((rR rev hi d).trans (Ql face hH hG))+2=nO hr:=(by rw[qm rev face hi hH hG];exact qD hr hA hB hI);have hC:=qB rev face hi hH hG;have hM:=ih _ (by omega) le_rfl (rR rev hi d) (Ql face hH hG)
      (q8 rev hi d) (Qe rev hi hn d)
     omega
    ·obtain ⟨hy,hq,hj,hV,hF,hC⟩:=Qb rev face hi hn hB hI
     have hM:=ih _ (by omega) le_rfl (rR rev hi d)
      ((rR rev hi d).trans (rF _ hy hq))
      (q8 rev hi d) (Qe rev hi hn d)
     have hK:(rR rev hi d).trans ((rR rev hi d).trans (rF _ hy hq)) =
      rF _ hy hq:=by
      ext z;simp[Zu,q8]
     rw[hK] at hM;change nO (rF _ hy hq)+1=nO hr at hV;omega
   ·by_cases hI:hr (rev d)=rev d
    ·have hw:hr (rev (rev d))≠rev (rev d):=by rwa [hi]
     obtain ⟨hy,hq,hj,hV,hF,hC⟩:=Qb rev face hi hn hI hw;have hM:=ih _ (by omega) le_rfl (rR rev hi (rev d))
      ((rR rev hi (rev d)).trans (rF _ hy hq))
      (q8 rev hi (rev d)) (Qe rev hi hn (rev d))
     have hK:(rR rev hi (rev d)).trans ((rR rev hi (rev d)).trans (rF _ hy hq)) =
      rF _ hy hq:=by
      ext z;simp[Zu,q8]
     rw[hK] at hM;change nO (rF _ hy hq)+1=nO hr at hV;omega
    ·by_cases ho:hr d=rev d∧hr (rev d)=d
     ·have hH:face d=d:=by simpa[hr,Zu,hi] using ho.2
      have hG:face (rev d)=rev d:=(by simpa[hr,Zu] using ho.1);have hj:Fintype.card (DP rev d)+2=Fintype.card α:=Qh hA;have hF:=qD face hA hH hG;have hV:nO ((rR rev hi d).trans (rF face hH hG))+1=nO hr:=(by rw[qj rev face hi hH hG];exact qC hr hA ho.1 ho.2);have hC:=ql rev face hi hH hG;have hM:=ih _ (by omega) le_rfl (rR rev hi d) (rF face hH hG)
       (q8 rev hi d) (Qe rev hi hn d)
      omega
     ·obtain ⟨hv,hs,hC_le,hb⟩:=
       QQ rev hr hi hn hB hI ho
      set v1:=swap d (hr d)*hr;set v2:=swap (rev d) (v1 (rev d))*v1;set f1:Perm α:=rev.trans v1;set f2:Perm α:=rev.trans v2;set ht:=rR rev hi d;set hl:=rF v2 hv hs;set hp:=ht.trans hl;have hj:Fintype.card (DP rev d)+2=Fintype.card α:=Qh hA
      have hV1:nO v1=nO hr+1:=
       qz hr (Ne.symm hB) ⟨1,by simp⟩
      have hc:rev d≠v1 (rev d):=by
       intro hJ
       have:swap d (hr d) (hr (rev d))=rev d:=hJ.symm
       by_cases h1:hr (rev d)=d
       ·rw[h1,Zr] at this;exact ho ⟨this,h1⟩
       ·by_cases h2:hr (rev d)=hr d
        ·exact hA (hr.injective h2.symm)
        ·rw[Zq h1 h2] at this;exact hI this
      have hV2:nO v2=nO v1+1:=
       qz v1 hc ⟨1,by simp⟩
      have hV:nO hl=nO hr:=(by have hres:=qD v2 hA hv hs;rw[show hl=rF v2 hv hs from rfl];omega);have hh:f1=swap d (hr d)*face:=(by ext x;simp[f1,v1,hr,Zu,hi]);have he:f2=swap (rev d) (v1 (rev d))*f1:=(by ext x;simp[f2,v2,f1,Zu]);have hx:f2 d=rev d:=hs;have hu:f2 (rev d)=d:=(by simp[f2,Zu,hi,hv]);have hF_res:nO hp+1=nO f2:=(by rw[show hp=Ql f2 hx hu from qj rev v2 hi hv hs];exact qC f2 hA hx hu);have hz:v1 d=d:=(by simp[v1,Zo,Zs]);have hm:f1 (rev d)=d:=(by simp[f1,Zu,hi,hz]);have hf:f1.SameCycle (rev d) (v1 (rev d)):=(by refine ⟨2,?_⟩;change f1 (f1 (rev d))=v1 (rev d);rw[hm];rfl);have hF2:nO f2=nO f1+1:=(by rw[he];exact qz f1 hc hf);have ha:ht.trans hp=hl:=(by ext z;simp[hp,ht,Zu,q8]);have hk:nC ht hp=nC ht hl:=by rw[q7 ht hp (q8 rev hi d),ha]
      have hC_orig:nC rev face=nC rev hr:=
       q7 rev face hi
      have hM:=ih _ (by omega) le_rfl ht hp
       (q8 rev hi d) (Qe rev hi hn d)
      rw[ha,hk] at hM;have hg:face (rev d)=hr d:=rfl
      by_cases hD:face.SameCycle d (rev d)
      ·have hL:nO f1=nO face+1:=by
        rw[hh];exact qz face (Ne.symm hB)
         (by rw[← hg];exact hD.trans ⟨1,by simp⟩)
       omega
      ·have hL:nO f1+1=nO face:=by
        rw[hh]
        exact qv face fun h'=>hD (by
         rw[← hg] at h';exact h'.trans (Zl ⟨1,by simp⟩))
       have hC':=hb (by
        have hJ:rev.trans hr=face:=by ext x;simp[hr,Zu,hi]
        rwa [hJ])
       omega
theorem CMap.euler_ineq (M:CMap) :
 nO M.face+nO (M.rev.trans M.face)≤
  Fintype.card M.D / 2+2*nC M.rev M.face:=
 Qg (Fintype.card M.D) le_rfl M.rev M.face M.rev_invol M.rev_ne
abbrev Let:=Fin 2×Bool
def iL (p:Let):Let:=(p.1,!p.2)
@[simp] lemma invLet_invLet (p:Let):iL (iL p)=p:=by
 cases p;simp[iL]
lemma mSil (p:Let) :
 FreeGroup.mk [iL p]=(FreeGroup.mk [p])⁻¹:=by
 cases p with
 | mk a b=>simp[iL,FreeGroup.inv_mk,FreeGroup.invRev]
lemma fGma (l₁ l₂ : List Let) :
 FreeGroup.mk (l₁ ++ l₂)=FreeGroup.mk l₁*FreeGroup.mk l₂:=
 FreeGroup.mul_mk.symm
lemma qt (l:List Let) (k : ℕ) :
 ∃ g:F,FreeGroup.mk (l.rotate k)=g*FreeGroup.mk l*g⁻¹:=by
 by_cases hl:l=[]
 ·subst hl;exact ⟨1,by simp⟩
 ·have hc:l.rotate k=l.rotate (k % l.length):=(List.rotate_mod l k).symm
  rw[hc];set m:=k % l.length;set t:=l.take m;set s:=l.drop m;have ha:l=t ++ s:=(List.take_append_drop _ _).symm
  have hb:l.rotate m=s ++ t:=
   List.rotate_eq_drop_append_take (ZP k (Kj hl)).le
  refine ⟨(FreeGroup.mk t)⁻¹,?_⟩
  rw[hb,ha,fGma,fGma];group
lemma fGnl (l:List Let):(FreeGroup.mk l).norm≤l.length:=by unfold FreeGroup.norm;rw[FreeGroup.toWord_mk];exact FreeGroup.Red.length_le FreeGroup.reduce.red
lemma freeGroup_mk_toWord (w:F):FreeGroup.mk w.toWord=w:=
 FreeGroup.mk_toWord
def iC (l:List Let):Prop:=
 l.IsChain (fun a b=>a≠iL b)∧
 ∀ h:l≠[],l.getLast h≠iL (l.head h)
lemma qS {l:List Let} (h:iC l):FreeGroup.IsReduced l:=
 h.1.imp fun a b hab=>by
  cases a;cases b;simp[iL] at hab ⊢;exact hab
lemma qg {l:List Let} (h:iC l) :
 (FreeGroup.mk l).norm=l.length:=by
 unfold FreeGroup.norm;rw[FreeGroup.toWord_mk,FreeGroup.IsReduced.reduce_eq (qS h)]
lemma exists_cycReduced_conj (w:F) :
 ∃ (g:F) (u:List Let),iC u∧FreeGroup.mk u=g*w*g⁻¹∧u.length≤w.norm:=by
 have hp : ∀ n : ℕ,∀ l:List Let,l.length≤n→FreeGroup.IsReduced l→
  ∃ (g:F) (u:List Let),iC u∧FreeGroup.mk u=g*FreeGroup.mk l*g⁻¹∧u.length≤l.length:=by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih=>
   intro l hlen hi
   by_cases hl:l=[]
   ·subst hl;exact ⟨1,[],⟨List.isChain_nil,fun h=>absurd rfl h⟩,by simp,le_rfl⟩
   ·by_cases hg:l.getLast hl≠iL (l.head hl)
    ·refine ⟨1,l,⟨?_,fun _=>hg⟩,by simp,le_rfl⟩
     exact hi.imp fun a b hab=>by
      cases a;cases b;simp[iL] at hab ⊢;exact hab
    ·push Not at hg
     have hlen_ge2: 2≤l.length:=by
      by_contra hlt
      have h1:l.length=1:=(by have:=Kj hl;omega);obtain ⟨a,ha⟩:=List.length_eq_one_iff.mp h1;subst ha;cases a;simp[iL] at hg
     set a0:=l.head hl;set b0:=l.getLast hl
     have hc:l=[a0] ++ (l.tail.dropLast) ++ [b0]:=by
      have h1:l=a0 :: l.tail:=(List.cons_head_tail hl).symm;have hh:l.tail≠[]:=by intro ht;have:=Zz List.length h1;simp[ht] at this;omega
      have h2:l.tail=l.tail.dropLast ++ [l.tail.getLast hh]:=
       (List.dropLast_append_getLast hh).symm
      have hj:l.tail.getLast hh=b0:=by
       have:(a0 :: l.tail).getLast (ZF _ _)=l.tail.getLast hh:=
        List.getLast_cons hh
       calc l.tail.getLast hh=(a0 :: l.tail).getLast (ZF _ _):=this.symm
        _=b0:=by simp[b0,← h1]
      rw[hj] at h2
      calc l=a0 :: l.tail:=h1
       _=a0 :: (l.tail.dropLast ++ [b0]):=by rw[← h2]
       _=[a0] ++ l.tail.dropLast ++ [b0]:=by simp
     set hk:=l.tail.dropLast
     have hmid_len:hk.length+2=l.length:=by
      have:=Zz List.length hc
      simp[hk] at this ⊢;omega
     have hb:FreeGroup.IsReduced hk:=by
      have h1:l.IsChain (fun a b=>a.1=b.1→a.2=b.2):=hi
      have h2:(hk ++ [b0]).IsChain (fun a b=>a.1=b.1→a.2=b.2):=by
       rw[hc] at h1;have hf:(a0 :: (hk ++ [b0])).IsChain (fun a b=>a.1=b.1→a.2=b.2):=(by simpa using h1);exact hf.tail
      exact (List.isChain_append.mp h2).1
     obtain ⟨g,u,hd,he,hu_le⟩:=ih hk.length (by omega) hk le_rfl hb;refine ⟨g*(FreeGroup.mk [a0])⁻¹,u,hd,?_,by omega⟩
     rw[he,hc,show b0=iL a0 from hg];simp only [fGma,mSil];group
 obtain ⟨g,u,hn,hm,ho⟩:=hp w.toWord.length w.toWord le_rfl FreeGroup.isReduced_toWord;rw[freeGroup_mk_toWord] at hm;exact ⟨g,u,hn,hm,ho⟩
noncomputable def fN {α : Type*} [Fintype α] (σ : Perm α) (d : α) : ℕ:=
 Nat.find (qF σ d)
lemma Qo {α : Type*} [Fintype α] (σ : Perm α) (d : α):0 < fN σ d:=
 (Nat.find_spec (qF σ d)).1
lemma Qn {α : Type*} [Fintype α] (σ : Perm α) (d : α) :
 (σ ^ fN σ d) d=d:=
 (Nat.find_spec (qF σ d)).2
lemma qQ {α : Type*} [Fintype α] (σ : Perm α) (d : α)
 {i : ℕ} (hb:0 < i) (ha:i < fN σ d):(σ ^ i) d≠d:=
 fun heq=>Nat.find_min (qF σ d) ha ⟨hb,heq⟩
lemma q3 {α : Type*} [Fintype α] (σ : Perm α) (d : α) :
 fN σ d=1↔σ d=d:=by
 constructor
 ·intro h;have:=Qn σ d;rwa [h,pow_one] at this
 ·intro h;have hle:fN σ d≤1:=Nat.find_min' _ ⟨Nat.one_pos,by rwa [pow_one]⟩;have hpos:=Qo σ d;omega
lemma q5 {α β : Type*} [Fintype α] [Fintype β]
 (σ : Perm α) (τ : Perm β) (a : α) (b : β)
 (ha : ∀ k : ℕ,(σ ^ k) a=a↔(τ ^ k) b=b) :
 fN σ a=fN τ b:=by
 apply le_antisymm
 ·by_contra hb;push Not at hb;exact qQ σ a (Qo τ b) hb ((ha _).mpr (Qn τ b))
 ·by_contra hb;push Not at hb;exact qQ τ b (Qo σ a) hb ((ha _).mp (Qn σ a))
def fL {α : Type*} [Fintype α] (σ : Perm α) (d : α):List α:=
 (List.range (fN σ d)).map fun i=>(σ ^ i) d
@[simp] lemma fLl {α : Type*} [Fintype α] (σ : Perm α) (d : α) :
 (fL σ d).length=fN σ d:=by simp[fL]
lemma fLe {α : Type*} [Fintype α] (σ : Perm α) (d : α) :
 fL σ d≠[]:=by
 intro h;have:=Zz List.length h;simp[fLl] at this;exact (Qo σ d).ne' this
lemma faceList_head {α : Type*} [Fintype α] (σ : Perm α) (d : α) :
 (fL σ d).head (fLe σ d)=d:=by
 rw[ZG];simp[fL]
lemma QJ {α : Type*} [Fintype α] (σ : Perm α) (d : α) :
 fL σ d=d :: (fL σ d).tail:=by
 have:=(List.cons_head_tail (fLe σ d)).symm
 rwa [faceList_head] at this
lemma qu {α : Type*} [Fintype α] (σ : Perm α) (d : α) :
 (fL σ d).tail=[]↔σ d=d:=by
 rw[← q3];have h:=Zz List.length (QJ σ d);simp only [fLl,ZX] at h;constructor
 ·intro ht;rw[ht] at h;simpa using h
 ·intro hm;exact List.eq_nil_of_length_eq_zero (by omega)
lemma mFL {α : Type*} [Fintype α] (σ : Perm α) (d x : α) :
 x∈fL σ d↔σ.SameCycle d x:=by
 simp only [fL,List.mem_map,List.mem_range];constructor
 ·rintro ⟨i,_,rfl⟩;exact ⟨i,by rw[zpow_natCast]⟩
 ·intro h
  obtain ⟨k,hk⟩:=pNe σ h;refine ⟨k % fN σ d,ZP k (Qo σ d),?_⟩
  rw[Qs σ (Qn σ d),hk]
lemma fLn {α : Type*} [Fintype α] (σ : Perm α) (d : α) :
 (fL σ d).Nodup:=by
 unfold fL;apply List.Nodup.map_on
 ·intro i hi j hj ha
  rw[List.mem_range] at hi hj
  by_contra hb
  rcases lt_or_gt_of_ne hb with hlt | hgt
  ·have:(σ ^ (j-i)) d=d:=by
    apply (σ ^ i).injective
    change ((σ ^ i)*(σ ^ (j-i))) d=(σ ^ i) d;rw[← pow_add,Nat.add_sub_cancel' hlt.le,ha]
   exact qQ σ d (by omega) (by omega) this
  ·have:(σ ^ (i-j)) d=d:=by
    apply (σ ^ j).injective
    change ((σ ^ j)*(σ ^ (i-j))) d=(σ ^ j) d;rw[← pow_add,Nat.add_sub_cancel' hgt.le,ha]
   exact qQ σ d (by omega) (by omega) this
 ·exact List.nodup_range
lemma qI {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (d : α) :
 fN σ d=(Finset.univ.filter fun x : α=>mO σ x=mO σ d).card:=by
 rw[← fLl σ d,← Ks (fLn σ d)];congr 1;ext x;simp only [List.mem_toFinset,mFL,mem_filter,mem_univ,true_and];constructor
 ·intro h;exact Zg h.symm
 ·intro h;exact (Zh h).symm
lemma qA {α : Type*} [Fintype α] [DecidableEq α]
 (σ : Perm α) {a b : α} (h : σ.SameCycle a b) :
 fN σ a=fN σ b:=by
 rw[qI,qI];congr 1;ext x;have ha:mO σ a=mO σ b:=Zg h;simp[ha]
lemma qW {α : Type*} [Fintype α] [DecidableEq α]
 (σ : Perm α) (d : α) (k : ℕ) :
 fL σ ((σ ^ k) d)=(fL σ d).rotate k:=by
 have hb : σ.SameCycle d ((σ ^ k) d):=⟨k,by rw[zpow_natCast]⟩;have ha:fN σ ((σ ^ k) d)=fN σ d:=(qA σ hb).symm;apply List.ext_getElem
 ·simp[fLl,ha]
 ·intro i h1 h2
  simp only [fL,List.getElem_rotate,Kg,List.getElem_range,ZV,List.length_range] at h1 h2 ⊢;rw[ha] at h1
  rw[show (σ ^ i) ((σ ^ k) d)=(σ ^ (i+k)) d by
   change ((σ ^ i)*(σ ^ k)) d=_;rw[← pow_add]]
  exact (Qs σ (Qn σ d)).symm
lemma qf {α : Type*} [Fintype α] [DecidableEq α]
 (σ : Perm α) {a b : α} (h : σ.SameCycle a b) :
 ∃ k : ℕ,fL σ b=(fL σ a).rotate k:=by
 obtain ⟨k,rfl⟩:=pNe σ h;exact ⟨k,qW σ a k⟩
lemma QH {α : Type*} [Fintype α] [DecidableEq α]
 (σ : Perm α) (l:List α) (hm:l≠[]) (hb:l.Nodup)
 (hc:l.IsChain (fun a b=>b=σ a))
 (hd : σ (l.getLast hm)=l.head hm) :
 fL σ (l.head hm)=l:=by
 have hf : ∀ (i : ℕ) (hi:i < l.length),l[i]=(σ ^ i) (l.head hm):=by
  intro i;induction i with
  | zero=>intro hi;simp[ZG]
  | succ i ih=>
   intro hi;have he:=List.isChain_iff_getElem.mp hc i (by omega);rw[he,ih (by omega),ZU,Zo]
 have ha:(σ ^ l.length) (l.head hm)=l.head hm:=by
  have hg:0 < l.length:=Kj hm
  rw[← Nat.sub_add_cancel hg,ZU,Zo,
   ← hf (l.length-1) (by omega),← List.getLast_eq_getElem hm,hd]
 have hh:fN σ (l.head hm)=l.length:=by
  have hn:fN σ (l.head hm)≤l.length:=by unfold fN;convert Nat.find_min' (qF σ (l.head hm)) ⟨Kj hm,ha⟩
  have ho: l.length≤fN σ (l.head hm):=by
   by_contra hlt
   have hk:fN σ (l.head hm) < l.length:=(by omega);have hg:=Qo σ (l.head hm)
   have hl:l[fN σ (l.head hm)]'hk=l[0]'(Kj hm):=by
    rw[hf _ hk,hf 0 (Kj hm),pow_zero,Equiv.Perm.one_apply,
     Qn]
   have hj:=(List.nodup_iff_injective_getElem.mp hb)
    (a₁:=⟨fN σ (l.head hm),hk⟩) (a₂:=⟨0,Kj hm⟩) hl
   have:fN σ (l.head hm)=0:=Zz Fin.val hj
   omega
  exact le_antisymm hn ho
 apply List.ext_getElem
 ·simp[fLl,hh]
 ·intro i h1 h2;simp only [fL,Kg,List.getElem_range];exact (hf i h2).symm
lemma fLc {α : Type*} [Fintype α] (σ : Perm α) (d : α) :
 (fL σ d).IsChain (fun a b=>b=σ a):=by
 rw[List.isChain_iff_getElem];intro i hi;simp only [fL,Kg,List.getElem_range];rw[ZU,Zo]
lemma faceList_getLast_head {α : Type*} [Fintype α] (σ : Perm α) (d : α) :
 σ ((fL σ d).getLast (fLe σ d))=(fL σ d).head (fLe σ d):=by
 have hm:=Qo σ d;have ha:(fL σ d).getLast (fLe σ d)=(σ ^ (fN σ d-1)) d:=(by rw[List.getLast_eq_getElem];simp[fL]);rw[ha,faceList_head,← Zo,← ZU,Nat.sub_add_cancel hm,Qn]
lemma qT {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
 ∑ q:O σ,fN σ q.out=Fintype.card α:=by
 have ha:=Finset.card_eq_sum_card_fiberwise
  (f:=mO σ) (s:=univ) (t:=univ) (fun _ _=>mem_univ _)
 simp only [card_univ] at ha;rw[ha];refine Finset.sum_congr rfl fun q _=>?_
 rw[qI,show mO σ q.out=q from Zi q]
def fW {α : Type*} [Fintype α] (σ : Perm α) (lbl : α→Let) (d : α):F:=
 FreeGroup.mk ((fL σ d).map lbl)
lemma fWc {α : Type*} [Fintype α] [DecidableEq α]
 (σ : Perm α) (lbl : α→Let) {a b : α} (h : σ.SameCycle a b) :
 ∃ g:F,fW σ lbl b=g*fW σ lbl a*g⁻¹:=by
 obtain ⟨k,hk⟩:=qf σ h;unfold fW;rw[hk,List.map_rotate];exact qt _ k
lemma fWh {α : Type*} [Fintype α] (σ : Perm α)
 (lbl : α→Let) (d : α) :
 fW σ lbl d=FreeGroup.mk [lbl d]*FreeGroup.mk (((fL σ d).tail).map lbl):=by
 unfold fW
 conv_lhs=>rw[QJ σ d]
 rw[ZY,← List.singleton_append,fGma]
def iF (T:Finset F) (l:List F):Prop:=
 ∀ x∈l,∃ r∈T,∃ g:F,x=g*r*g⁻¹∨x=g*r⁻¹*g⁻¹
def iM (T:Finset F) (w:F) (m : ℕ):Prop:=
 ∀ l':List F,iF T l'→l'.prod=w→m≤l'.length
lemma isFacT_nil (T:Finset F):iF T []:=by simp[iF]
lemma Qi {T:Finset F} {l₁ l₂ : List F} (h1:iF T l₁) (h2:iF T l₂) :
 iF T (l₁ ++ l₂):=fun x hx=>(List.mem_append.mp hx).elim (h1 x) (h2 x)
lemma iFc {T:Finset F} {l:List F} (h:iF T l) (c:F) :
 iF T (l.map fun x=>c*x*c⁻¹):=fun x hx=>by
 rcases List.mem_map.mp hx with ⟨y,hy,rfl⟩
 rcases h y hy with ⟨r,hr,g,rfl | rfl⟩
 ·exact ⟨r,hr,c*g,Or.inl (by group)⟩
 ·exact ⟨r,hr,c*g,Or.inr (by group)⟩
lemma QP {T:Finset F} {w:F} (h:iF T [w]) (c:F) :
 iF T [c*w*c⁻¹]:=by simpa using iFc h c
lemma QN {T:Finset F} {w:F} (h:iF T [w]) :
 iF T [w⁻¹]:=fun x hx=>by
 rw[List.mem_singleton.mp hx]
 rcases h w (List.mem_singleton_self w) with ⟨r,hr,g,rfl | rfl⟩
 ·exact ⟨r,hr,g,Or.inr (by group)⟩
 ·exact ⟨r,hr,g,Or.inl (by group)⟩
def SP (T:Finset F) (w:F) (k : ℕ) (ws:List F):Prop:=
 ∀ (fs:List (List F)) (ha:fs.length=ws.length),
  (∀ (i : ℕ) (h:i < ws.length),iF T (fs[i]'(ha.symm▸h))∧(fs[i]'(ha.symm▸h)).prod=ws[i])→
  ∃ l:List F,iF T l∧l.prod=w∧l.length=k+(fs.map List.length).sum
lemma SP.one (T:Finset F):SP T 1 0 []:=fun fs hlen _=>by
 have:fs=[]:=List.eq_nil_of_length_eq_zero hlen
 subst this;exact ⟨[],isFacT_nil T,rfl,by simp⟩
lemma SP.fac_one {T:Finset F} {w:F} (h:iF T [w]):SP T w 1 []:=
 fun fs hlen _=>by
  have:fs=[]:=List.eq_nil_of_length_eq_zero hlen
  subst this;exact ⟨[w],h,by simp,by simp⟩
lemma SP.singleton (T:Finset F) (w:F):SP T w 0 [w]:=fun fs hlen hfs=>by obtain ⟨a,rfl⟩:=List.length_eq_one_iff.mp hlen;obtain ⟨hb,ha⟩:=hfs 0 (by simp);exact ⟨a,hb,by simpa using ha,by simp⟩
lemma SP.conj {T:Finset F} {w:F} {k : ℕ} {ws:List F}
 (h:SP T w k ws) (c:F):SP T (c*w*c⁻¹) k ws:=fun fs hlen hfs=>by
 obtain ⟨l,hc,ha,hb⟩:=h fs hlen hfs;refine ⟨l.map fun x=>c*x*c⁻¹,iFc hc c,?_,by simp[hb]⟩
 rw[OMA.R_mo_55737_R1_H1_R1.prod_map_conj,ha]
lemma SP.of_conj_eq {T:Finset F} {w w':F} {k : ℕ} {ws:List F}
 (h:SP T w k ws) (hc : ∃ c:F,w'=c*w*c⁻¹):SP T w' k ws:=by
 obtain ⟨c,rfl⟩:=hc;exact h.conj c
lemma SP.mul {T:Finset F} {w₁ w₂ : F} {k₁ k₂ : ℕ} {ws₁ ws₂ : List F}
 (h1:SP T w₁ k₁ ws₁) (h2:SP T w₂ k₂ ws₂) :
 SP T (w₁*w₂) (k₁+k₂) (ws₁ ++ ws₂):=fun fs hlen hfs=>by
 have ha:fs=fs.take ws₁.length ++ fs.drop ws₁.length:=(List.take_append_drop _ _).symm;have hd:(fs.take ws₁.length).length=ws₁.length:=(by simp[List.length_take];rw[ZW] at hlen;omega);have hb:(fs.drop ws₁.length).length=ws₂.length:=by simp[List.length_drop];rw[ZW] at hlen;omega
 obtain ⟨l1,he,hj,hf⟩:=h1 (fs.take ws₁.length) hd (fun i hi=>by
  have:=hfs i (by rw[ZW];omega)
  simpa[List.getElem_take,Kk hi] using this)
 obtain ⟨l2,hc,hh,hg⟩:=h2 (fs.drop ws₁.length) hb (fun i hi=>by
  have:=hfs (ws₁.length+i) (by rw[ZW];omega)
  simpa[List.getElem_drop,Kl (Nat.le_add_right _ _)] using this)
 refine ⟨l1 ++ l2,Qi he hc,by rw[Kq,hj,hh],?_⟩
 rw[ZW,hf,hg]
 have hs:(fs.map List.length).sum =
  ((fs.take ws₁.length).map List.length).sum+((fs.drop ws₁.length).map List.length).sum:=by
  conv_lhs=>rw[ha]
  rw[ZZ,Kh]
 omega
lemma SP.prefix_fac {T:Finset F} {a w:F} {k : ℕ} {ws:List F}
 (ha:iF T [a]) (h:SP T w k ws):SP T (a*w) (k+1) ws:=by
 have:=(SP.fac_one ha).mul h
 simpa[add_comm] using this
lemma SP.suffix_fac {T:Finset F} {w a:F} {k : ℕ} {ws:List F}
 (h:SP T w k ws) (ha:iF T [a]):SP T (w*a) (k+1) ws:=by
 simpa using h.mul (SP.fac_one ha)
lemma SP.swap_fac_left {T:Finset F} {a w₁ w₂ : F} {k : ℕ} {ws:List F}
 (ha:iF T [a]) (hb:w₂=a*w₁) (h:SP T w₁ k ws) :
 SP T w₂ (k+1) ws:=by
 rw[hb];exact h.prefix_fac ha
lemma SP.of_empty {T:Finset F} {w:F} {k : ℕ} (h:SP T w k []) :
 ∃ l:List F,iF T l∧l.prod=w∧l.length=k:=by
 simpa using h [] rfl (fun _ hi=>absurd hi (by simp))
lemma SP.isMin_all {T:Finset F} {w:F} {k : ℕ} {ws:List F} {ms:List ℕ}
 (ht:SP T w k ws) (ho:iM T w (k+ms.sum))
 (hl:ms.length=ws.length)
 (hh : ∀ (i : ℕ) (h:i < ws.length),∃ l:List F,iF T l∧l.prod=ws[i]∧l.length=ms[i]'(hl.symm▸h))
 (j : ℕ) (hj:j < ws.length) :
 iM T ws[j] (ms[j]'(hl.symm▸hj)):=by
 intro l' hq hf
 classical
 let fs:List (List F):=(List.range ws.length).map fun i=>
  if i=j then l'
  else if hr:i < ws.length then choose (hh i hr)
  else []
 have hk:fs.length=ws.length:=by simp[fs]
 obtain ⟨lall,hc,ha,hlen_all⟩:=ht fs hk (fun i hi=>by
  simp only [fs,Kg,List.getElem_range]
  by_cases hp:i=j
  ·subst hp;simp[hq,hf]
  ·simp only [if_neg hp,dif_pos hi]
   have hs:=Z0 (hh i hi)
   exact ⟨hs.1,hs.2.1⟩)
 have hge:=ho lall hc ha
 have hsum:(fs.map List.length).sum+ms[j]'(hl.symm▸hj)=ms.sum+l'.length:=by
  let f : ℕ→ℕ:=fun i=>if hr:i < ws.length then ms[i]'(hl.symm▸hr) else 0
  have he:(fs.map List.length).sum =
   ∑ i∈Finset.range ws.length,(if i=j then l'.length else f i):=by
   have hn:fs.map List.length=(List.range ws.length).map fun i=>
    if i=j then l'.length else f i:=by
    simp only [fs,Ka];apply List.map_congr_left
    intro i hi;have hr:i < ws.length:=List.mem_range.mp hi;dsimp only [Function.comp_apply,f]
    split_ifs with hp
    ·rfl
    ·exact (Z0 (hh i hr)).2.2
   rw[hn,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  have hd:ms.sum=∑ i∈Finset.range ws.length,f i:=by
   have hg:ms=(List.range ws.length).map f:=by
    apply List.ext_getElem
    ·simp[hl]
    ·intro i h1 h2;simp only [Kg,List.getElem_range,f];have hr:i < ws.length:=(by omega);simp[hr]
   conv_lhs=>rw[hg]
   rw[← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  rw[he,hd];have hm:j∈Finset.range ws.length:=Finset.mem_range.mpr hj;rw[← Finset.add_sum_erase _ _ hm,← Finset.add_sum_erase _ _ hm]
  have hb :
   ∑ x∈(Finset.range ws.length).erase j,(if x=j then l'.length else f x) =
   ∑ x∈(Finset.range ws.length).erase j,f x:=
   Finset.sum_congr rfl fun x hx=>by simp[(mem_erase.mp hx).1]
  rw[hb];simp only [if_true,f,dif_pos hj];omega
 omega
structure VCMap (T : Finset F) (L : ℕ) extends CMap where
 lbl:D→Let
 lbl_rev : ∀ d,lbl (rev d)=iL (lbl d)
 outer:D
 hconn:nC rev face=1
 hgenus:nO face+nO (rev.trans face)=Fintype.card D / 2+2
 hinner : ∀ d,¬ face.SameCycle d outer→
  fN face d=L∧iF T [fW face lbl d]
namespace VCMap
variable {T:Finset F} {L : ℕ}
def innerFaces (M:VCMap T L):Finset (O M.face):=
 Finset.univ.erase (mO M.face M.outer)
def area (M:VCMap T L) : ℕ:=M.innerFaces.card
lemma area_add_one (M:VCMap T L):M.area+1=nO M.face:=by
 unfold area innerFaces nO;rw[card_erase_of_mem (mem_univ _),card_univ]
 have:=Fintype.card_pos_iff.mpr (⟨mO M.face M.outer⟩:Nonempty (O M.face))
 omega
def perim (M:VCMap T L) : ℕ:=fN M.face M.outer
def bdry (M:VCMap T L):F:=fW M.face M.lbl M.outer
lemma card_eq_perim_add_L_area (M:VCMap T L) :
 Fintype.card M.D=M.perim+L*M.area:=by
 rw[← qT M.face]
 rw[← Finset.add_sum_erase univ (fun q:O M.face=>fN M.face q.out)
  (mem_univ (mO M.face M.outer))]
 congr 1
 ·exact qA M.face (Zh (Zi (mO M.face M.outer)))
 ·have ha : ∑ q∈Finset.univ.erase (mO M.face M.outer),fN M.face q.out =
   ∑ _q∈M.innerFaces,L:=
   Finset.sum_congr rfl fun q hq=>by
    have hb:q≠mO M.face M.outer:=(mem_erase.mp hq).1
    exact (M.hinner q.out fun hsc=>hb (by
     rw[← Zi q];exact Zg hsc)).1
  rw[ha,Finset.sum_const,smul_eq_mul,mul_comm,area]
lemma outer_has_non_outer_edge (M:VCMap T L) (harea: 1 ≤ M.area) :
 ∃ d:M.D,M.face.SameCycle d M.outer∧¬ M.face.SameCycle (M.rev d) M.outer:=by
 by_contra ha
 push Not at ha
 have hd : ∀ a b:M.D,(cS M.rev M.face).r a b→
  (M.face.SameCycle a M.outer↔M.face.SameCycle b M.outer):=by
  intro a b hc;induction hc with
  | rel x y hxy=>
   rcases hxy with rfl | rfl
   ·constructor
    ·exact ha x
    ·intro hr;have:=ha (M.rev x) hr;rwa [M.rev_invol] at this
   ·constructor
    ·intro hx;exact (Zl ⟨1,by simp⟩).trans hx
    ·intro hy;exact Equiv.Perm.SameCycle.trans ⟨1,by simp⟩ hy
  | refl _=>rfl
  | symm _ _ _ ih=>exact ih.symm
  | trans _ _ _ _ _ ih1 ih2=>exact ih1.trans ih2
 have h1 : ∀ x:M.D,(cS M.rev M.face).r M.outer x:=fun x=>
  Zh (Fintype.card_le_one_iff.mp M.hconn.le (mC M.rev M.face M.outer) (mC M.rev M.face x))
 have hb : ∀ x:M.D,mO M.face x=mO M.face M.outer:=fun x=>
  Zg ((hd M.outer x (h1 x)).mp .rfl)
 have hF1:nO M.face=1:=by
  unfold nO;have : ∀ q:O M.face,q=mO M.face M.outer:=fun q=>Quotient.inductionOn q hb
  exact le_antisymm (Fintype.card_le_one_iff.mpr fun a b=>by rw[this a,this b])
   (Fintype.card_pos_iff.mpr ⟨mO M.face M.outer⟩)
 have:=M.area_add_one;omega
def rebase (M:VCMap T L) {d:M.D} (hd:M.face.SameCycle d M.outer):VCMap T L where
 toCMap:=M.toCMap
 lbl:=M.lbl
 lbl_rev:=M.lbl_rev
 outer:=d
 hconn:=M.hconn
 hgenus:=M.hgenus
 hinner:=fun x hx=>M.hinner x fun h=>hx (h.trans hd.symm)
@[simp] lemma rebase_area (M:VCMap T L) {d:M.D} (hd:M.face.SameCycle d M.outer) :
 (M.rebase hd).area=M.area:=by
 have h1:=(M.rebase hd).area_add_one;have h2:=M.area_add_one;change (M.rebase hd).area+1=nO M.face at h1;omega
@[simp] lemma rebase_perim (M:VCMap T L) {d:M.D} (hd:M.face.SameCycle d M.outer) :
 (M.rebase hd).perim=M.perim:=
 qA M.face hd
end VCMap
lemma mEd {α : Type} [Fintype α] [DecidableEq α]
 (rev face:Perm α) (hi : ∀ x,rev (rev x)=x) (hn : ∀ x,rev x≠x)
 {d : α} (hv : ¬ face.SameCycle d (rev d))
 (he : ¬(face d=d∧face (rev d)=rev d)) :
 let hB:Perm α:=rev.trans face;let v1:=swap d (hB d)*hB;let v2:=swap (rev d) (v1 (rev d))*v1
 ∃ (hG:v2 d=d) (hC:v2 (rev d)=rev d),
  let hD:=rR rev hi d;let hw:=rF v2 hG hC;let hz:=hD.trans hw
  Fintype.card (DP rev d)+2=Fintype.card α∧
  nO hw=nO hB∧
  nO hz+1=nO face∧
  nC hD hz≤nC rev face∧
  (∀ (x:DP rev d),
   (hz x).1 =
    if face x.1=d then (if face (rev d)=rev d then face d else face (rev d))
    else if face x.1=rev d then (if face d=d then face (rev d) else face d)
    else face x.1):=by
 intro hB v1 v2;have hJ:d≠rev d:=(hn d).symm;have hK:hB d≠d:=fun h=>hv (Zl ⟨1,by simpa[hB,Zu] using h⟩);have hO:hB (rev d)≠rev d:=fun h=>hv ⟨1,by simpa[hB,Zu,hi] using h⟩
 have hA : ¬(hB d=rev d∧hB (rev d)=d):=fun ⟨h1,h2⟩=>
  he ⟨by simpa[hB,Zu,hi] using h2,by simpa[hB,Zu] using h1⟩
 obtain ⟨hG,hC,hC_le,hh⟩:=QQ rev hB hi hn hK hO hA;set f1:Perm α:=rev.trans v1;set f2:Perm α:=rev.trans v2;set hD:=rR rev hi d;set hw:=rF v2 hG hC;set hz:=hD.trans hw;have ht:Fintype.card (DP rev d)+2=Fintype.card α:=Qh hJ
 have hV1:nO v1=nO hB+1:=
  qz hB (Ne.symm hK) ⟨1,by simp⟩
 have hk:rev d≠v1 (rev d):=by
  intro hP
  have:swap d (hB d) (hB (rev d))=rev d:=hP.symm
  by_cases h1:hB (rev d)=d
  ·rw[h1,Zr] at this;exact hA ⟨this,h1⟩
  ·by_cases h2:hB (rev d)=hB d
   ·exact hJ (hB.injective h2.symm)
   ·rw[Zq h1 h2] at this;exact hO this
 have hV2:nO v2=nO v1+1:=
  qz v1 hk ⟨1,by simp⟩
 have hV:nO hw=nO hB:=(by have hres:=qD v2 hJ hG hC;rw[show hw=rF v2 hG hC from rfl];omega);have hs:f1=swap d (hB d)*face:=(by ext x;simp[f1,v1,hB,Zu,hi]);have hp:f2=swap (rev d) (v1 (rev d))*f1:=(by ext x;simp[f2,v2,f1,Zu]);have hH:f2 d=rev d:=hC;have hE:f2 (rev d)=d:=(by change v2 (rev (rev d))=d;rw[hi];exact hG);have hF_res:nO hz+1=nO f2:=(by rw[show hz=Ql f2 hH hE from qj rev v2 hi hG hC];exact qC f2 hJ hH hE);have hI:v1 d=d:=(by simp[v1,Zo,Zs]);have hy:f1 (rev d)=d:=(by simp[f1,Zu,hi,hI]);have hq:f1.SameCycle (rev d) (v1 (rev d)):=⟨2,by change f1 (f1 (rev d))=_;rw[hy];rfl⟩;have hF2:nO f2=nO f1+1:=(by rw[hp];exact qz f1 hk hq);have hr:face (rev d)=hB d:=rfl
 have hF1:nO f1+1=nO face:=by
  rw[hs]
  exact qv face fun h'=>hv (by
   rw[← hr] at h';exact h'.trans (Zl ⟨1,by simp⟩))
 have hF:nO hz+1=nO face:=(by omega);have hd:hD.trans hz=hw:=(by ext z;simp[hz,hD,Zu,q8]);have hu:nC hD hz=nC hD hw:=(by rw[q7 hD hz (q8 rev hi d),hd]);have hj:nC rev face=nC rev hB:=q7 rev face hi
 have hL:nC hD hw≤nC rev hB:=
  hh (by
   have hP:rev.trans hB=face:=by ext x;simp[hB,Zu,hi]
   rwa [hP])
 refine ⟨hG,hC,ht,hV,hF,?_,?_⟩
 ·rw[hu,hj];exact hL
 ·intro x
  have hx:(hz x).1=f2 x.1:=rfl;rw[hx,hp,hs];simp only [Zo];have hm:hB d=face (rev d):=rfl;have hg:v1 (rev d)=swap d (face (rev d)) (face d):=(by simp[v1,hB,Zu,Zo,hi]);rw[hm,hg]
  by_cases h1:face x.1=d
  ·have ho:face d≠d:=fun h=>x.2.1 (face.injective (h1.trans h.symm))
   simp only [h1,if_true,Zr]
   by_cases hM:face (rev d)=rev d
   ·rw[if_pos hM,hM];have hf:face d≠rev d:=fun h=>hv ⟨1,by simpa using h⟩;rw[Zq ho hf,Zr]
   ·have hb:face d≠face (rev d):=fun h=>hJ (face.injective h)
    rw[if_neg hM,Zq ho hb,
     Zq hM (Ne.symm hb)]
  ·by_cases h2:face x.1=rev d
   ·have hl:face (rev d)≠rev d:=fun h=>x.2.2 (face.injective (h2.trans h.symm))
    simp only [h2,if_neg hJ.symm,if_true];rw[Zq hJ.symm (Ne.symm hl)]
    by_cases hN:face d=d
    ·rw[if_pos hN,hN,Zr,Zr]
    ·have hb:face d≠face (rev d):=fun h=>hJ (face.injective h);rw[if_neg hN,Zq hN hb,Zr]
   ·simp only [if_neg h1,if_neg h2]
    have ha:face x.1≠face (rev d):=fun h=>x.2.2 (face.injective h);have hc:face x.1≠face d:=fun h=>x.2.1 (face.injective h);rw[Zq h1 ha]
    by_cases hN:face d=d
    ·rw[hN,Zr,Zq h2 ha]
    ·have hb:face d≠face (rev d):=fun h=>hJ (face.injective h);rw[Zq hN hb,Zq h2 hc]
def CMap.rC (M:CMap) (q:Comp M.rev M.face):CMap where
 D:={x:M.D // mC M.rev M.face x=q}
 rev:=
  { toFun:=fun x=>⟨M.rev x.1,by
     have h:mC M.rev M.face (M.rev x.1)=mC M.rev M.face x.1:=
      Zg (Zf _ _ (Zd x.1 (M.rev x.1) (Or.inl rfl)))
     rw[h,x.2]⟩
    invFun:=fun x=>⟨M.rev x.1,by
     have h:mC M.rev M.face (M.rev x.1)=mC M.rev M.face x.1:=
      Zg (Zf _ _ (Zd x.1 (M.rev x.1) (Or.inl rfl)))
     rw[h,x.2]⟩
    left_inv:=fun x=>Zx (M.rev_invol x.1)
    right_inv:=fun x=>Zx (M.rev_invol x.1) }
 face:=
  { toFun:=fun x=>⟨M.face x.1,by
     have h:mC M.rev M.face (M.face x.1)=mC M.rev M.face x.1:=
      Zg (Zf _ _ (Zd x.1 (M.face x.1) (Or.inr rfl)))
     rw[h,x.2]⟩
    invFun:=fun x=>⟨M.face.symm x.1,by
     have h:mC M.rev M.face (M.face.symm x.1)=mC M.rev M.face x.1:=
      Zg (by
       have hr:(cS M.rev M.face).r (M.face.symm x.1) (M.face (M.face.symm x.1)):=
        Zd (M.face.symm x.1) (M.face (M.face.symm x.1)) (Or.inr rfl)
       rwa [Zv] at hr)
     rw[h,x.2]⟩
    left_inv:=fun x=>Zx (M.face.symm_apply_apply x.1)
    right_inv:=fun x=>Zx (M.face.apply_symm_apply x.1) }
 rev_invol:=fun x=>Zx (M.rev_invol x.1)
 rev_ne:=fun x h=>M.rev_ne x.1 (Zz Subtype.val h)
lemma CMap.restrictComp_hconn (M:CMap) (q:Comp M.rev M.face) :
 nC (M.rC q).rev (M.rC q).face=1:=by
 have hne:Nonempty (M.rC q).D:=Quotient.inductionOn q fun x=>⟨⟨x,rfl⟩⟩
 have hpos:0 < nC (M.rC q).rev (M.rC q).face:=
  Fintype.card_pos_iff.mpr ⟨mC _ _ (Classical.arbitrary _)⟩
 have hle:nC (M.rC q).rev (M.rC q).face≤1:=by
  unfold nC;refine Fintype.card_le_one_iff.mpr fun c₁ c₂=>Quotient.inductionOn₂ c₁ c₂ fun a b=>?_
  apply Zg
  have hrel:(cS M.rev M.face).r a.1 b.1:=Zh (a.2.trans b.2.symm)
  have ha : ∀ x y:M.D,(cS M.rev M.face).r x y→
   ∀ (hx:mC M.rev M.face x=q) (hy:mC M.rev M.face y=q),
   (cS (M.rC q).rev (M.rC q).face).r ⟨x,hx⟩ ⟨y,hy⟩:=by
   intro x y hb;induction hb with
   | rel u v huv=>
    intro hu hv;rcases huv with rfl | rfl
    ·exact Zd _ _ (Or.inl rfl)
    ·exact Zd _ _ (Or.inr rfl)
   | refl _=>intro hx hy;exact Relation.EqvGen.refl _
   | symm _ _ _ ih=>intro hy hx;exact Zf _ _ (ih hx hy)
   | trans u v w huv hvw ih1 ih2=>
    intro hu hw;have hv:mC M.rev M.face v=q:=(Zg huv).symm.trans hu;exact Ze _ _ _ (ih1 hu hv) (ih2 hv hw)
  exact ha a.1 b.1 hrel a.2 b.2
 omega
lemma CMap.restrictComp_sameCycle_iff (M:CMap) (q:Comp M.rev M.face)
 (a b:(M.rC q).D) :
 (M.rC q).face.SameCycle a b↔M.face.SameCycle a.1 b.1:=by
 have ha : ∀ n : ℤ,(((M.rC q).face ^ n) a).1=(M.face ^ n) a.1:=by
  intro n;induction n using Int.induction_on generalizing a with
  | zero=>rfl
  | succ n ih=>
   rw[zpow_add,zpow_one,Zo,zpow_add,zpow_one,Zo];exact ih ((M.rC q).face a)
  | pred n ih=>
   rw[zpow_sub,zpow_one,Zo,zpow_sub,zpow_one,Zo];exact ih ((M.rC q).face⁻¹ a)
 exact ⟨fun ⟨k,hk⟩=>⟨k,by rw[← ha,hk]⟩,fun ⟨k,hk⟩=>⟨k,Zx (by rw[ha,hk])⟩⟩
lemma CMap.restrictComp_faceList_map (M:CMap) (q:Comp M.rev M.face)
 (a:(M.rC q).D) :
 (fL (M.rC q).face a).map Subtype.val=fL M.face a.1:=by
 have hc : ∀ n : ℕ,(((M.rC q).face ^ n) a).1=(M.face ^ n) a.1:=by
  intro n;induction n with
  | zero=>rfl
  | succ n ih=>
   rw[ZU,Zo,ZU,Zo];change M.face (((M.rC q).face ^ n) a).1=M.face ((M.face ^ n) a.1);rw[ih]
 have hb:fN (M.rC q).face a=fN M.face a.1:=
  q5 _ _ a a.1 fun k=>by rw[← hc k];exact Subtype.ext_iff
 have ha:(fL (M.rC q).face a).map Subtype.val =
  (List.range (fN (M.rC q).face a)).map fun i=>(((M.rC q).face ^ i) a).1:=by
  unfold fL;exact Ka
 rw[ha,hb];unfold fL;apply List.map_congr_left
 intro i _;exact hc i
lemma CMap.restrictComp_numOrbits_sum (M:CMap) (σ : Perm M.D)
 (hc : ∀ x,mC M.rev M.face (σ x)=mC M.rev M.face x)
 (σq : ∀ q:Comp M.rev M.face,Perm (M.rC q).D)
 (hσq : ∀ q x,(σq q x).1=σ x.1) :
 ∑ q:Comp M.rev M.face,nO (σq q)=nO σ:=by
 have ha : ∀ x y,σ.SameCycle x y→mC M.rev M.face x=mC M.rev M.face y:=by
  rintro x y ⟨k,hk⟩
  have hb : ∀ z,mC M.rev M.face (σ⁻¹ z)=mC M.rev M.face z:=fun z=>by
   have:=hc (σ⁻¹ z);rw[show σ (σ⁻¹ z)=z from σ.apply_symm_apply z] at this;exact this.symm
  have hp : ∀ n : ℤ,∀ z,mC M.rev M.face ((σ ^ n) z)=mC M.rev M.face z:=by
   intro n;induction n using Int.induction_on with
   | zero=>intro _;rfl
   | succ n ih=>intro z;rw[zpow_add,zpow_one,Zo,ih,hc]
   | pred n ih=>intro z;rw[zpow_sub,zpow_one,Zo,ih,hb]
  rw[← hk,hp k x]
 have hσq_inv : ∀ q (x:(M.rC q).D),((σq q)⁻¹ x).1=σ⁻¹ x.1:=fun q x=>by
  apply σ.injective
  rw[← hσq q,show σq q ((σq q)⁻¹ x)=x from (σq q).apply_symm_apply x,
   show σ (σ⁻¹ x.1)=x.1 from σ.apply_symm_apply x.1]
 have hd : ∀ q (n : ℤ) (a:(M.rC q).D),((σq q ^ n) a).1=(σ ^ n) a.1:=by
  intro q n;induction n using Int.induction_on with
  | zero=>intro _;rfl
  | succ n ih=>
   intro a;rw[zpow_add,zpow_one,Zo,zpow_add,zpow_one,Zo,ih,hσq]
  | pred n ih=>
   intro a;rw[zpow_sub,zpow_one,Zo,zpow_sub,zpow_one,Zo,ih,hσq_inv]
 let e:(Σ q:Comp M.rev M.face,O (σq q)) ≃ O σ:=
  { toFun:=fun ⟨q,o⟩=>Quotient.lift (fun x=>mO σ x.1) (fun a b hg=>by
     obtain ⟨k,hk⟩:=hg;exact Zg ⟨k,by rw[← hd q k a,hk]⟩) o
    invFun:=Quotient.lift (fun x=>⟨mC M.rev M.face x,mO (σq (mC M.rev M.face x)) ⟨x,rfl⟩⟩)
     (fun a b hg=>by
      have hq:mC M.rev M.face a=mC M.rev M.face b:=ha a b hg;obtain ⟨k,hk⟩:=hg;have he : ∀ (q₁ q₂ : Comp M.rev M.face) (hf:q₁=q₂)
       (x:(M.rC q₁).D) (y:(M.rC q₂).D),
       x.1=a→y.1=b→
       (⟨q₁,mO (σq q₁) x⟩ : Σ q,O (σq q))=⟨q₂,mO (σq q₂) y⟩:=by
       intro q₁ q₂ hf x y hx hy;subst hf;refine Sigma.ext rfl (heq_of_eq ?_)
       exact Zg ⟨k,Zx (by rw[hd,hx,hy,hk])⟩
      exact he _ _ hq ⟨a,rfl⟩ ⟨b,rfl⟩ rfl rfl)
    left_inv:=fun ⟨q,o⟩=>Quotient.inductionOn o fun x=>by
     dsimp only [Quotient.lift_mk];have he : ∀ (q₁ q₂ : Comp M.rev M.face) (hf:q₁=q₂)
      (a:(M.rC q₁).D) (b:(M.rC q₂).D),
      a.1=b.1→
      (⟨q₁,mO (σq q₁) a⟩ : Σ q,O (σq q))=⟨q₂,mO (σq q₂) b⟩:=by
      intro q₁ q₂ hf a b hg;subst hf;congr 1;exact Zz _ (Zx hg)
     exact he _ _ x.2 ⟨x.1,rfl⟩ x rfl
    right_inv:=fun o=>Quotient.inductionOn o fun x=>rfl }
 calc ∑ q:Comp M.rev M.face,nO (σq q)
  = Fintype.card (Σ q:Comp M.rev M.face,O (σq q)):=by rw[Fintype.card_sigma];rfl
  _=nO σ:=ZC e
lemma CMap.restrictComp_split_two (M:CMap)
 (hC:nC M.rev M.face=2)
 (hG:nO M.face+nO (M.rev.trans M.face)=Fintype.card M.D / 2+4)
 (q₁ q₂ : Comp M.rev M.face) (hi:q₁≠q₂) :
 let M₁:=M.rC q₁;let M₂:=M.rC q₂
 Fintype.card M₁.D+Fintype.card M₂.D=Fintype.card M.D∧
 nO M₁.face+nO M₂.face=nO M.face∧
 nO (M₁.rev.trans M₁.face)+nO (M₂.rev.trans M₂.face)=nO (M.rev.trans M.face)∧
 nO M₁.face+nO (M₁.rev.trans M₁.face)=Fintype.card M₁.D / 2+2∧
 nO M₂.face+nO (M₂.rev.trans M₂.face)=Fintype.card M₂.D / 2+2:=by
 intro M₁ M₂
 have he:(univ:Finset (Comp M.rev M.face))={q₁,q₂}:=
  (Finset.eq_of_subset_of_card_le (subset_univ _) (by
   rw[card_pair hi,card_univ];exact hC.le)).symm
 have ha:Fintype.card M₁.D+Fintype.card M₂.D=Fintype.card M.D:=by
  have hg:=Finset.card_eq_sum_card_fiberwise
   (f:=mC M.rev M.face) (s:=univ) (t:=univ) (fun _ _=>mem_univ _)
  rw[card_univ,he,Finset.sum_pair hi] at hg
  have h1:Fintype.card M₁.D=(Finset.univ.filter fun x=>mC M.rev M.face x=q₁).card:=
   Fintype.card_subtype (fun x=>mC M.rev M.face x=q₁)
  have h2:Fintype.card M₂.D=(Finset.univ.filter fun x=>mC M.rev M.face x=q₂).card:=
   Fintype.card_subtype (fun x=>mC M.rev M.face x=q₂)
  omega
 have hb:nO M₁.face+nO M₂.face=nO M.face:=by
  have h:=M.restrictComp_numOrbits_sum M.face
   (fun x=>Zg (Zf _ _ (Zd x (M.face x) (Or.inr rfl))))
   (fun q=>(M.rC q).face) (fun _ _=>rfl)
  rw[he,Finset.sum_pair hi] at h;exact h
 have hc:nO (M₁.rev.trans M₁.face)+nO (M₂.rev.trans M₂.face) =
  nO (M.rev.trans M.face):=by
  have h:=M.restrictComp_numOrbits_sum (M.rev.trans M.face)
   (fun x=>by
    have h1:mC M.rev M.face (M.rev x)=mC M.rev M.face x:=
     Zg (Zf _ _ (Zd x (M.rev x) (Or.inl rfl)))
    have h2:mC M.rev M.face (M.face (M.rev x))=mC M.rev M.face (M.rev x):=
     Zg (Zf _ _ (Zd (M.rev x) (M.face (M.rev x)) (Or.inr rfl)))
    exact h2.trans h1)
   (fun q=>(M.rC q).rev.trans (M.rC q).face) (fun _ _=>rfl)
  rw[he,Finset.sum_pair hi] at h;exact h
 have hd:=M₁.euler_ineq;have hf:=M₂.euler_ineq;have hh:nC M₁.rev M₁.face=1:=M.restrictComp_hconn q₁;have hj:nC M₂.rev M₂.face=1:=M.restrictComp_hconn q₂;rw[hh] at hd;rw[hj] at hf;obtain ⟨E₁,hE₁⟩:=eCi M₁.rev M₁.rev_invol M₁.rev_ne;obtain ⟨E₂,hE₂⟩:=eCi M₂.rev M₂.rev_invol M₂.rev_ne;exact ⟨ha,hb,hc,by omega,by omega⟩
lemma QG {α : Type} [Fintype α] [DecidableEq α]
 (rev face:Perm α) (_hi : ∀ x,rev (rev x)=x) (hn : ∀ x,rev x≠x)
 {d : α} (hC : ¬ face.SameCycle d (rev d))
 (hh : ¬(face d=d∧face (rev d)=rev d))
 (face':Perm (DP rev d))
 (hw : ∀ x:DP rev d,(face' x).1 =
  if face x.1=d then (if face (rev d)=rev d then face d else face (rev d))
  else if face x.1=rev d then (if face d=d then face (rev d) else face d)
  else face x.1) :
 let t₁:=(fL face d).tail;let t₂:=(fL face (rev d)).tail
 ∃ (hH:t₁ ++ t₂≠[]) (hL : ∀ x∈t₁ ++ t₂,x≠d∧x≠rev d),
  (fL face' ⟨(t₁ ++ t₂).head hH,hL _ (ZH hH)⟩).map Subtype.val=t₁ ++ t₂∧
  (∀ (x:DP rev d),¬ face.SameCycle x.1 d→¬ face.SameCycle x.1 (rev d)→
   (fL face' x).map Subtype.val=fL face x.1):=by
 intro t₁ t₂
 have hB : ∀ x∈t₁,x≠d∧x≠rev d:=fun x hx=>by
  have hX:d∉t₁:=by
   have:=fLn face d;rw[QJ face d,List.nodup_cons] at this;exact this.1
  refine ⟨fun h=>hX (h▸hx),fun h=>hC ?_⟩
  have hm:rev d∈fL face d:=(by rw[QJ face d];exact Kf d (by rwa [← h]));exact (mFL face d (rev d)).mp hm
 have hF : ∀ x∈t₂,x≠d∧x≠rev d:=fun x hx=>by
  have hX:rev d∉t₂:=by
   have:=fLn face (rev d);rw[QJ face (rev d),List.nodup_cons] at this;exact this.1
  refine ⟨fun h=>hC ?_,fun h=>hX (h▸hx)⟩
  have hm:d∈fL face (rev d):=(by rw[QJ face (rev d)];exact Kf _ (show d∈t₂ from h▸hx));exact ((mFL face (rev d) d).mp hm).symm
 have hL : ∀ x∈t₁ ++ t₂,x≠d∧x≠rev d:=fun x hx=>
  (List.mem_append.mp hx).elim (hB x) (hF x)
 have hH:t₁ ++ t₂≠[]:=by intro h;have ⟨h1,h2⟩:=List.append_eq_nil_iff.mp h;exact hh ⟨(qu face d).mp h1,(qu face (rev d)).mp h2⟩
 have hD : ∀ a∈t₁,∀ b∈t₂,a≠b:=fun a ha b hb hab=>hC <| by subst hab;have s1:=(mFL face d a).mp (by rw[QJ face d];exact Kf _ ha);have s2:=(mFL face (rev d) a).mp (by rw[QJ face (rev d)];exact Kf _ hb);exact s1.trans s2.symm
 have hS:d≠rev d:=(hn d).symm;have hJ:t₁.Nodup:=(by have:=fLn face d;rw[QJ face d,List.nodup_cons] at this;exact this.2);have hQ:t₂.Nodup:=(by have:=fLn face (rev d);rw[QJ face (rev d),List.nodup_cons] at this;exact this.2);have hndL:(t₁ ++ t₂).Nodup:=List.nodup_append.mpr ⟨hJ,hQ,hD⟩;let hK:List (DP rev d):=(t₁ ++ t₂).attach.map fun ⟨x,hx⟩=>⟨x,hL x hx⟩;have hG:hK.map Subtype.val=t₁ ++ t₂:=(by simp[hK]);have hf:hK≠[]:=fun h=>hH (by rw[← hG,h];simp)
 have hl:hK.Nodup:=by
  have:(hK.map Subtype.val).Nodup:=by rwa [hG]
  exact List.Nodup.of_map Subtype.val this
 have he : ∀ (a : α) (t:List α),(a :: t).IsChain (fun u v=>v=face u)→
  t.IsChain (fun u v=>v=face u):=fun _ _ h=>h.tail
 have hstep_in : ∀ (a b:DP rev d),b.1=face a.1→b.1=(face' a).1:=fun a b h=>by rw[hw,← h,if_neg b.2.1,if_neg b.2.2]
 have hq:t₁.IsChain (fun u v=>v=face u):=
  he d t₁ (by rw[← QJ face d];exact fLc face d)
 have ho:t₂.IsChain (fun u v=>v=face u):=
  he (rev d) t₂ (by rw[← QJ face (rev d)];exact fLc face (rev d))
 have hg : ∀ (a : α) (t:List α) (ht:t≠[]),
  (a :: t).IsChain (fun u v=>v=face u)→t.head ht=face a:=by
  intro a t ht hc
  cases t with
  | nil=>exact absurd rfl ht
  | cons b bs=>exact (List.isChain_cons_cons.mp hc).1
 have hk : ∀ (a : α) (t:List α) (ht:t≠[]),
  face ((a :: t).getLast (ZF a t))=a→face (t.getLast ht)=a:=by
  intro a t ht hc;rwa [List.getLast_cons ht] at hc
 have hd:(t₁ ++ t₂).IsChain (fun u v=>
  v=if face u=d then (if face (rev d)=rev d then face d else face (rev d))
   else if face u=rev d then (if face d=d then face (rev d) else face d)
   else face u):=by
  refine List.isChain_append.mpr ⟨?_,?_,?_⟩
  ·refine List.IsChain.imp_of_mem_imp (fun a b _ hb hab=>?_) hq;rw[← hab,if_neg (hB b hb).1,if_neg (hB b hb).2]
  ·refine List.IsChain.imp_of_mem_imp (fun a b _ hb hab=>?_) ho;rw[← hab,if_neg (hF b hb).1,if_neg (hF b hb).2]
  ·intro a ha b hb
   have hR:t₁≠[]:=(by intro h;rw[h] at ha;simp at ha);have hW:t₂≠[]:=(by intro h;rw[h] at hb;simp at hb);have hV:a=t₁.getLast hR:=Option.some.inj (by rw[List.getLast?_eq_some_getLast hR] at ha;exact ha.symm);have h4:b=t₂.head hW:=Option.some.inj (by rw[List.head?_eq_some_head hW] at hb;exact hb.symm);subst hV;subst h4
   have h3:face (t₁.getLast hR)=d:=
    hk d t₁ hR (by
     have h1:=faceList_getLast_head face d;rw[faceList_head] at h1;have h2:(d :: t₁).getLast (ZF d t₁)=(fL face d).getLast (fLe face d):=by congr 1;exact (QJ face d).symm
     rwa [h2])
   have hs:face (rev d)≠rev d:=fun h=>hW ((qu face (rev d)).mpr h)
   have hz:t₂.head hW=face (rev d):=
    hg (rev d) t₂ hW (by rw[← QJ face (rev d)];exact fLc face (rev d))
   rw[h3,if_pos rfl,if_neg hs,hz]
 have hE:hK.length=(t₁ ++ t₂).length:=by rw[← ZV Subtype.val,hG]
 have hA : ∀ (j : ℕ) (hj:j < hK.length),(hK[j]).1=(t₁ ++ t₂)[j]'(hE▸hj):=fun j hj=>by
  have h1:(hK.map Subtype.val)[j]'(by rwa [ZV])=(hK[j]).1:=Kg _;have h2:(hK.map Subtype.val)[j]'(by rwa [ZV])=(t₁ ++ t₂)[j]'(hE▸hj):=(by simp only [hG]);exact h1.symm.trans h2
 have hr:hK.IsChain (fun a b=>b=face' a):=by rw[List.isChain_iff_getElem];intro i hi;have hv:=List.isChain_iff_getElem.mp hd i (by omega);apply Zx;rw[hw,hA (i+1) (by omega),hA i (by omega)];exact hv
 have hp:face' (hK.getLast hf)=hK.head hf:=by
  apply Zx
  rw[hw];have hT:(hK.getLast hf).1=(t₁ ++ t₂).getLast hH:=(by rw[List.getLast_eq_getElem,List.getLast_eq_getElem,hA (hK.length-1) (by have:=Kj hf;omega)];simp only [hE]);have hU:(hK.head hf).1=(t₁ ++ t₂).head hH:=(by rw[ZG,ZG,hA 0 (Kj hf)]);rw[hT,hU]
  by_cases hW:t₂=[]
  ·have hR:t₁≠[]:=by intro h;exact hH (by simp[h,hW])
   have hY:face (rev d)=rev d:=(qu face (rev d)).mp hW;simp only [hW,List.append_nil]
   have h3:face (t₁.getLast hR)=d:=
    hk d t₁ hR (by
     have h1:=faceList_getLast_head face d;rw[faceList_head] at h1;have h2:(d :: t₁).getLast (ZF d t₁)=(fL face d).getLast (fLe face d):=by congr 1;exact (QJ face d).symm
     rwa [h2])
   have hZ:t₁.head hR=face d:=
    hg d t₁ hR (by rw[← QJ face d];exact fLc face d)
   rw[h3,if_pos rfl,if_pos hY,hZ]
  ·have hs:face (rev d)≠rev d:=fun h=>hW ((qu face (rev d)).mpr h)
   rw[List.getLast_append_of_ne_nil _ hW]
   have h3:face (t₂.getLast hW)=rev d:=
    hk (rev d) t₂ hW (by
     have h1:=faceList_getLast_head face (rev d);rw[faceList_head] at h1;have h2:(rev d :: t₂).getLast (ZF _ t₂)=(fL face (rev d)).getLast (fLe face (rev d)):=by congr 1;exact (QJ face (rev d)).symm
     rwa [h2])
   rw[h3,if_neg hS.symm,if_pos rfl]
   by_cases hR:t₁=[]
   ·have h0:face d=d:=(qu face d).mp hR
    simp only [hR,List.nil_append]
    have hZ:t₂.head hW=face (rev d):=
     hg (rev d) t₂ hW (by rw[← QJ face (rev d)];exact fLc face (rev d))
    rw[if_pos h0,hZ]
   ·have hu:face d≠d:=fun h=>hR ((qu face d).mpr h)
    rw[List.head_append_of_ne_nil hR]
    have hZ:t₁.head hR=face d:=
     hg d t₁ hR (by rw[← QJ face d];exact fLc face d)
    rw[if_neg hu,hZ]
 refine ⟨hH,hL,?_,?_⟩
 ·have hI:=QH face' hK hf hl hr hp
  have hy:hK.head hf=⟨(t₁ ++ t₂).head hH,hL _ (ZH hH)⟩:=
   Zx (by
    change (hK.head hf).1=(t₁ ++ t₂).head hH
    rw[ZG,ZG];exact hA 0 (Kj hf))
  rw[hy] at hI;rw[hI,hG]
 ·intro x h5 h6
  have hN : ∀ k : ℕ,((face' ^ k) x).1=(face ^ k) x.1:=by
   intro k;induction k with
   | zero=>rfl
   | succ k ih=>
    rw[ZU,Zo,hw,ih,ZU,Zo]
    have hO:face ((face ^ k) x.1)≠d:=fun h=>h5 ⟨((k+1 : ℕ) : ℤ),by
     rw[zpow_natCast,ZU,Zo,h]⟩
    have hP:face ((face ^ k) x.1)≠rev d:=fun h=>h6 ⟨((k+1 : ℕ) : ℤ),by
     rw[zpow_natCast,ZU,Zo,h]⟩
    rw[if_neg hO,if_neg hP]
  have hM:fN face' x=fN face x.1:=
   q5 face' face x x.1 fun k=>by rw[← hN k];exact Subtype.ext_iff
  apply List.ext_getElem
  ·rw[ZV,fLl,fLl,hM]
  ·intro i h1 h2;simp only [Kg,fL,List.getElem_range];exact hN i
lemma fLd {α : Type} [Fintype α] [DecidableEq α]
 (rev face:Perm α) (hi : ∀ x,rev (rev x)=x) (hn : ∀ x,rev x≠x)
 {d : α} (hh:face d=rev d) (hc:face (rev d)≠d) :
 let hp:Perm α:=rev.trans face;let v1:=swap d (hp d)*hp
 ∃ (hr:v1 d=d) (ho:v1 (rev d)=rev d),
  let hq:=rR rev hi d;let hk:=rF v1 hr ho;let hl:=hq.trans hk
  Fintype.card (DP rev d)+2=Fintype.card α∧
  nO hk+1=nO hp∧
  nO hl=nO face∧
  nC hq hl=nC rev face∧
  (∀ x:DP rev d,(hl x).1=if face x.1=d then face (rev d) else face x.1):=by
 intro hp v1;have hs:d≠rev d:=(hn d).symm;have hw:hp (rev d)=rev d:=(by simp[hp,Zu,hi,hh]);have ht:hp d≠d:=by simpa[hp,Zu] using hc
 obtain ⟨ho,hr,hcard',hV,hF,hC⟩:=by have h:=Qb rev face hi hn hw (by rwa [hi]);simpa only [hi] using h
 refine ⟨hr,ho,?_,?_,?_,?_,?_⟩
 ·have:=Qh hs;exact this
 ·have hres:=qD v1 hs hr ho
  have h1:nO v1=nO hp+1:=
   qz hp (Ne.symm ht) ⟨1,by simp⟩
  omega
 ·have hf:rev.trans v1=swap d (face (rev d))*face:=by
   ext x;simp[v1,hp,Zu,hi]
  have hb:(rR rev hi d).trans (rF v1 hr ho) =
   Ql (rev.trans v1) ho
    (by change v1 (rev (rev d))=d;rw[hi];exact hr):=
   qj rev v1 hi hr ho
  have hF_res:=qC (rev.trans v1) hs
   (by change v1 (rev d)=rev d;exact ho)
   (by change v1 (rev (rev d))=d;rw[hi];exact hr)
  have hu:face.SameCycle d (face (rev d)):=⟨2,by
   change face (face d)=face (rev d);rw[hh]⟩
  have hd:d≠face (rev d):=Ne.symm hc;have hF1:nO (rev.trans v1)=nO face+1:=(by rw[hf];exact qz face hd hu);rw[hb];omega
 ·have ha:(rR rev hi d).trans ((rR rev hi d).trans (rF v1 hr ho)) =
   rF v1 hr ho:=by
   ext z;simp[Zu,q8]
  rw[q7 _ _ (q8 rev hi d),ha];rw[q7 rev face hi];have hj:v1 (rev (rev d))=rev (rev d):=by rw[hi];exact hr
  have hv:nC (rR rev hi (rev d)) (rF v1 ho hj) =
   nC rev hp:=by
   have hA:(rR rev hi (rev d)).trans
    ((rR rev hi (rev d)).trans (rF v1 ho hj)) =
    rF v1 ho hj:=by
    ext z;simp[Zu,q8]
   have h1:=q7 (rR rev hi (rev d))
    ((rR rev hi (rev d)).trans (rF v1 ho hj))
    (q8 rev hi (rev d))
   rw[hA] at h1;rw[← h1,q7 rev face hi |>.symm];simpa only [hi] using hC
  let e:DP rev d ≃ DP rev (rev d):=
   { toFun:=fun x=>⟨x.1,⟨x.2.2,by rw[hi];exact x.2.1⟩⟩
     invFun:=fun x=>⟨x.1,⟨fun he=>x.2.2 (he.trans (hi d).symm),x.2.1⟩⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl }
  have hz:nC (rR rev hi d) (rF v1 hr ho) =
   nC (rR rev hi (rev d)) (rF v1 ho hj):=by
   have hm : ∀ a b:DP rev d,
    (cS (rR rev hi d) (rF v1 hr ho)).r a b↔
    (cS (rR rev hi (rev d)) (rF v1 ho hj)).r (e a) (e b):=by
    intro a b;constructor <;> intro hB
    ·induction hB with
     | rel x y hxy=>rcases hxy with rfl | rfl <;> [exact Zd _ _ (Or.inl rfl);exact Zd _ _ (Or.inr rfl)]
     | refl _=>exact Relation.EqvGen.refl _
     | symm _ _ _ ih=>exact Zf _ _ ih
     | trans _ _ _ _ _ ih1 ih2=>exact Ze _ _ _ ih1 ih2
    ·have hg : ∀ u v:DP rev (rev d),
      (cS (rR rev hi (rev d)) (rF v1 ho hj)).r u v→
      (cS (rR rev hi d) (rF v1 hr ho)).r (e.symm u) (e.symm v):=by
      intro u v hx;induction hx with
      | rel x y hxy=>rcases hxy with rfl | rfl <;> [exact Zd _ _ (Or.inl rfl);exact Zd _ _ (Or.inr rfl)]
      | refl _=>exact Relation.EqvGen.refl _
      | symm _ _ _ ih=>exact Zf _ _ ih
      | trans _ _ _ _ _ ih1 ih2=>exact Ze _ _ _ ih1 ih2
     simpa using hg (e a) (e b) hB
   exact ZC
    { toFun:=Quotient.lift (fun x=>mC _ _ (e x)) (fun a b hB=>Zg ((hm a b).mp hB))
      invFun:=Quotient.lift (fun x=>mC _ _ (e.symm x)) (fun a b hB=>Zg ((hm (e.symm a) (e.symm b)).mpr (by simpa using hB)))
      left_inv:=fun q=>Quotient.inductionOn q fun x=>rfl
      right_inv:=fun q=>Quotient.inductionOn q fun x=>by change mC _ _ (e (e.symm x))=mC _ _ x;simp }
  rw[hz];exact hv
 ·intro x
  change v1 (rev x.1)=_;simp only [v1,Zo,hp,Zu,hi]
  by_cases h1:face x.1=d
  ·rw[if_pos h1,h1,Zr]
  ·have hy:face x.1≠face (rev d):=fun h=>x.2.2 (face.injective h);rw[if_neg h1,Zq h1 hy]
lemma QR {α : Type} [Fintype α] [DecidableEq α]
 (rev face:Perm α) (_hi : ∀ x,rev (rev x)=x) (hn : ∀ x,rev x≠x)
 {d : α} (hw:face d=rev d) (hs:face (rev d)≠d)
 (face':Perm (DP rev d))
 (hu : ∀ x:DP rev d,(face' x).1=if face x.1=d then face (rev d) else face x.1) :
 let hQ:=(fL face (rev d)).tail.dropLast
 ∃ (hG:hQ≠[]) (hK : ∀ x∈hQ,x≠d∧x≠rev d),
  (fL face' ⟨hQ.head hG,hK _ (ZH hG)⟩).map Subtype.val=hQ∧
  fL face (rev d)=rev d :: (hQ ++ [d])∧
  (∀ (x:DP rev d),¬ face.SameCycle x.1 d→
   (fL face' x).map Subtype.val=fL face x.1):=by
 intro hQ;set hI:=(fL face (rev d)).tail;have hh:face (rev d)≠rev d:=fun h=>hn d (face.injective (h.trans hw.symm));have hF:hI≠[]:=fun h=>hh ((qu face (rev d)).mp h);have hC:fL face (rev d)=rev d :: hI:=QJ face (rev d);have hnd:(rev d :: hI).Nodup:=hC▸fLn face (rev d)
 have hr:hI.getLast hF=d:=face.injective (by
  have hR:=faceList_getLast_head face (rev d);rw[faceList_head] at hR;have hO:(fL face (rev d)).getLast (fLe face (rev d))=hI.getLast hF:=(by simp[hC,List.getLast_cons hF]);rw[hO] at hR
  exact hR.trans hw.symm)
 have ha:hI=hQ ++ [d]:=(by change hI=hI.dropLast ++ [d];rw[← hr];exact (List.dropLast_append_getLast hF).symm);have hD:fL face (rev d)=rev d :: (hQ ++ [d]):=(by rw[hC,ha]);have he:hI.head hF=face (rev d):=by have hc:(rev d :: hI).IsChain (fun a b=>b=face a):=hC▸fLc face (rev d);have h:=List.isChain_cons.mp hc;exact h.1 (hI.head hF) (List.head?_eq_some_head hF)
 have hG:hQ≠[]:=by
  intro hm
  have:hI=[d]:=by rw[ha,hm];rfl
  have h1:hI.head hF=d:=(by simp[ZG,this]);exact hs (he.symm.trans h1)
 have ho:(rev d :: (hQ ++ [d])).Nodup:=hD▸fLn face (rev d);have hp:(hQ ++ [d]).Nodup:=(List.nodup_cons.mp ho).2;have hnd_mid:hQ.Nodup:=(List.nodup_append.mp hp).1
 have hK : ∀ x∈hQ,x≠d∧x≠rev d:=fun x hx=>by have hA:=(List.nodup_append.mp hp).2.2;have hT:rev d∉hQ ++ [d]:=(List.nodup_cons.mp ho).1;exact ⟨fun h=>hA x hx d (by simp) h,fun h=>hT (by rw[← h];exact List.mem_append_left [d] hx)⟩
 let hJ:List (DP rev d):=hQ.attach.map fun ⟨x,hx⟩=>⟨x,hK x hx⟩;have hE:hJ.map Subtype.val=hQ:=(by simp[hJ]);have hk:hJ≠[]:=fun h=>hG (by rw[← hE,h];simp);have hl:hJ.Nodup:=List.Nodup.of_map Subtype.val (by rwa [hE])
 have hd:(rev d :: (hQ ++ [d])).IsChain (fun a b=>b=face a):=
  hD▸fLc face (rev d)
 have hb:hQ.IsChain (fun a b=>b=face a):=
  (List.isChain_append.mp hd.tail).1
 have hg:hQ.head hG=face (rev d):=by
  have:hI.head hF=hQ.head hG:=by simp[ha,List.head_append_of_ne_nil hG]
  rw[← this,he]
 have hf:face (hQ.getLast hG)=d:=by
  have:=(List.isChain_append.mp hd.tail).2.2
  have h:=this (hQ.getLast hG) (List.getLast?_eq_some_getLast hG) d rfl;exact h.symm
 have hB:hJ.length=hQ.length:=by rw[← ZV Subtype.val,hE]
 have hy : ∀ (j : ℕ) (hj:j < hJ.length),(hJ[j]).1=hQ[j]'(hB▸hj):=fun j hj=>by
  have h1:(hJ.map Subtype.val)[j]'(by rwa [ZV])=(hJ[j]).1:=Kg _;have h2:(hJ.map Subtype.val)[j]'(by rwa [ZV])=hQ[j]'(hB▸hj):=(by simp only [hE]);exact h1.symm.trans h2
 have ht:hJ.IsChain (fun a b=>b=face' a):=by
  refine List.isChain_iff_getElem.mpr fun i hi=>?_
  have hz:=List.isChain_iff_getElem.mp hb i (by omega);apply Zx
  rw[hu,hy (i+1) (by omega),hy i (by omega),hz,
   if_neg (by rw[← hz];exact (hK _ (List.getElem_mem _)).1)]
 have hq:face' (hJ.getLast hk)=hJ.head hk:=by
  apply Zx
  have hO:(hJ.getLast hk).1=hQ.getLast hG:=(by rw[List.getLast_eq_getElem,List.getLast_eq_getElem,hy (hJ.length-1) (by have:=Kj hk;omega)];simp only [hB]);have hP:(hJ.head hk).1=hQ.head hG:=(by rw[ZG,ZG,hy 0 (Kj hk)]);rw[hu,hO,hP,hf,if_pos rfl,hg]
 refine ⟨hG,hK,?_,hD,?_⟩
 ·have hH:=QH face' hJ hk hl ht hq
  have hv:hJ.head hk=⟨hQ.head hG,hK _ (ZH hG)⟩:=
   Zx (by
    change (hJ.head hk).1=hQ.head hG
    rw[ZG,ZG];exact hy 0 (Kj hk))
  rw[hv] at hH;rw[hH,hE]
 ·intro x hS
  have hM : ∀ k : ℕ,((face' ^ k) x).1=(face ^ k) x.1:=by
   intro k;induction k with
   | zero=>rfl
   | succ k ih=>
    rw[ZU,Zo,hu,ih,ZU,Zo]
    have hN:face ((face ^ k) x.1)≠d:=fun h=>hS ⟨((k+1 : ℕ) : ℤ),by
     rw[zpow_natCast,ZU,Zo,h]⟩
    rw[if_neg hN]
  have hL:fN face' x=fN face x.1:=
   q5 face' face x x.1 fun k=>by rw[← hM k];exact Subtype.ext_iff
  apply List.ext_getElem
  ·rw[ZV,fLl,fLl,hL]
  ·intro i h1 h2;simp only [Kg,fL,List.getElem_range];exact hM i
lemma QM {α : Type} [Fintype α] [DecidableEq α]
 (rev face:Perm α) (_hi : ∀ x,rev (rev x)=x) (_hn : ∀ x,rev x≠x)
 {x₁ x₂ : α} (hj : ¬ face.SameCycle x₁ x₂)
 (hq:SameCycle (rev.trans face) (face x₁) (face x₂)) :
 let hr:=swap (face x₁) (face x₂)*face
 nO (rev.trans hr)=nO (rev.trans face)+1∧
 nO hr+1=nO face∧
 nC rev hr≤nC rev face∧
 fL hr (face x₁)=fL face (face x₁) ++ fL face (face x₂)∧
 (∀ y,¬ face.SameCycle y x₁→¬ face.SameCycle y x₂→fL hr y=fL face y):=by
 intro hr;have hJ:face x₁≠face x₂:=fun h=>hj (by rw[face.injective h])
 have hV:nO (rev.trans hr)=nO (rev.trans face)+1:=by
  have hI:rev.trans hr=swap (face x₁) (face x₂)*(rev.trans face):=(by ext z;simp[hr,Zu]);rw[hI];exact qz _ hJ hq
 have hF:nO hr+1=nO face:=
  qv face fun h=>hj (by
   exact Equiv.Perm.SameCycle.trans ⟨1,by simp⟩ (h.trans (Zl ⟨1,by simp⟩)))
 have hC:nC rev hr≤nC rev face:=by
  let φ : Comp rev face→Comp rev hr:=
   Quotient.lift (fun z=>mC rev hr z) fun a b hQ=>by
    apply Zg
    induction hQ with
    | rel u v huv=>
     rcases huv with rfl | rfl
     ·exact Zd _ _ (Or.inl rfl)
     ·have hd:(cS rev hr).r (face x₁) (face x₂):=by
       have hG:hr.SameCycle (face x₁) (face x₂):=by
        have h1 : ∀ z,hr.SameCycle z (hr z):=fun z=>⟨1,by simp⟩
        have hf : ∀ k : ℕ,k < fN face (face x₁)→
         (hr ^ k) (face x₁)=(face ^ k) (face x₁):=by
         intro k;induction k with
         | zero=>intro _;rfl
         | succ k ih=>
          intro hk;rw[ZU,Zo,ih (by omega),ZU,Zo]
          have hy:face ((face ^ k) (face x₁))≠face x₁:=by
           intro hI
           have:(face ^ (k+1)) (face x₁)=face x₁:=by rwa [ZU,Zo]
           exact qQ face (face x₁) (Nat.succ_pos k) hk this
          have hz:face ((face ^ k) (face x₁))≠face x₂:=fun hI=>hj <| by
           have s1:face.SameCycle x₁ ((face ^ (k+1)) (face x₁)):=(by have h0:face.SameCycle x₁ (face x₁):=⟨1,by simp⟩;exact h0.trans ⟨((k+1 : ℕ) : ℤ),by rw[zpow_natCast]⟩);rw[ZU,Zo,hI] at s1;exact s1.trans (Zl ⟨1,by simp⟩)
          exact Zq hy hz
        refine ⟨(fN face (face x₁) : ℤ),?_⟩
        rw[zpow_natCast];have hm:=Qo face (face x₁)
        rw[← Nat.sub_add_cancel hm,ZU,Zo,
         hf (fN face (face x₁)-1) (by omega)]
        change swap (face x₁) (face x₂) (face ((face ^ (fN face (face x₁)-1)) (face x₁)))=face x₂
        have hh:face ((face ^ (fN face (face x₁)-1)) (face x₁))=face x₁:=by
         have h1:(face*face ^ (fN face (face x₁)-1)) (face x₁)=(face ^ fN face (face x₁)) (face x₁):=(by rw[← ZU,Nat.sub_add_cancel hm]);simpa[Zo,Qn] using h1
        rw[hh,Zr]
       obtain ⟨k,hk⟩:=pNe hr hG
       have ht : ∀ n : ℕ,(cS rev hr).r (face x₁) ((hr ^ n) (face x₁)):=by
        intro n;induction n with
        | zero=>exact Relation.EqvGen.refl _
        | succ n ih=>
         exact Ze _ _ _ ih (by
          rw[ZU,Zo];exact Zd _ _ (Or.inr rfl))
       simpa[hk] using ht k
      by_cases h1:face u=face x₁
      ·have:hr u=face x₂:=by simp[hr,h1]
       rw[h1];exact Ze _ _ _ (by rw[← this];exact Zd _ _ (Or.inr rfl))
        (Zf _ _ hd)
      ·by_cases h2:face u=face x₂
       ·have:hr u=face x₁:=by simp[hr,h2]
        rw[h2];exact Ze _ _ _ (by rw[← this];exact Zd _ _ (Or.inr rfl)) hd
       ·have:hr u=face u:=by simp[hr,Zq h1 h2]
        rw[← this];exact Zd _ _ (Or.inr rfl)
    | refl _=>exact Relation.EqvGen.refl _
    | symm _ _ _ ih=>exact Zf _ _ ih
    | trans _ _ _ _ _ ih1 ih2=>exact Ze _ _ _ ih1 ih2
  have hn:Function.Surjective φ:=fun q=>
   Quotient.inductionOn q fun z=>⟨mC rev face z,rfl⟩
  exact Fintype.card_le_of_surjective φ hn
 have hL:fL hr (face x₁)=fL face (face x₁) ++ fL face (face x₂):=by
  let l₁:=fL face (face x₁);let l₂:=fL face (face x₂);have hy:l₁≠[]:=fLe _ _;have hz:l₂≠[]:=fLe _ _;have hu:l₁ ++ l₂≠[]:=List.append_ne_nil_of_left_ne_nil hy l₂
  have hp : ∀ z∈l₁,∀ w∈l₂,z≠w:=fun z hz1 w hz2 hzw=>hj <| by subst hzw;have s1:=(mFL face (face x₁) z).mp hz1;have s2:=(mFL face (face x₂) z).mp hz2;have hN:face.SameCycle x₁ (face x₁):=⟨1,by simp⟩;have hO:face.SameCycle (face x₂) x₂:=Zl ⟨1,by simp⟩;exact hN.trans (s1.trans (s2.symm.trans hO))
  have hH:(l₁ ++ l₂).Nodup:=List.nodup_append.mpr ⟨fLn _ _,fLn _ _,hp⟩
  have hA:face (l₁.getLast hy)=face x₁:=by
   have:=faceList_getLast_head face (face x₁);rwa [faceList_head] at this
  have hv:face (l₂.getLast hz)=face x₂:=by
   have:=faceList_getLast_head face (face x₂);rwa [faceList_head] at this
  have hc : ∀ (a b : α),¬ face.SameCycle a b→
   (fL face a).IsChain (fun u v=>v=(swap a b*face) u):=by
   intro a b hQ;refine List.isChain_iff_getElem.mpr fun i hi=>?_
   have ho:=List.isChain_iff_getElem.mp (fLc face a) i hi
   have hs:(fL face a)[i+1]≠a:=by
    intro hI;have h0:(fL face a)[0]'(by omega)=a:=by simp[fL]
    have:=Zz Fin.val ((List.nodup_iff_injective_getElem.mp (fLn face a))
     (a₁:=⟨i+1,by omega⟩) (a₂:=⟨0,by omega⟩) (hI.trans h0.symm))
    simp at this
   have hl:(fL face a)[i+1]≠b:=fun hI=>
    hQ ((mFL face a b).mp (by rw[← hI];exact List.getElem_mem _))
   change (fL face a)[i+1]=swap a b (face ((fL face a)[i]));rw[← ho,Zq hs hl]
  have he:(l₁ ++ l₂).IsChain (fun u v=>v=hr u):=by
   refine List.isChain_append.mpr ⟨?_,?_,?_⟩
   ·exact hc (face x₁) (face x₂) (fun h=>hj (by
     have s1:face.SameCycle x₁ (face x₁):=⟨1,by simp⟩;have s2:face.SameCycle (face x₂) x₂:=Zl ⟨1,by simp⟩
     exact s1.trans (h.trans s2)))
   ·have hB:=hc (face x₂) (face x₁) (fun h=>hj (by
     have s1:face.SameCycle x₁ (face x₁):=⟨1,by simp⟩;have s2:face.SameCycle (face x₂) x₂:=Zl ⟨1,by simp⟩
     exact s1.trans (h.symm.trans s2)))
    have hP:swap (face x₂) (face x₁)*face=hr:=(by change swap (face x₂) (face x₁)*face=swap (face x₁) (face x₂)*face;rw[Equiv.swap_comm]);rwa [hP] at hB
   ·intro a ha b hb;have hE:a=l₁.getLast hy:=Option.some.inj (by rw[List.getLast?_eq_some_getLast hy] at ha;exact ha.symm);have hM:b=l₂.head hz:=Option.some.inj (by rw[List.head?_eq_some_head hz] at hb;exact hb.symm);subst hE;subst hM;change l₂.head hz=swap (face x₁) (face x₂) (face (l₁.getLast hy));rw[hA,Zr,faceList_head]
  have hg:hr ((l₁ ++ l₂).getLast hu)=(l₁ ++ l₂).head hu:=by rw[List.getLast_append_of_ne_nil _ hz,List.head_append_of_ne_nil hy];change swap (face x₁) (face x₂) (face (l₂.getLast hz))=l₁.head hy;rw[hv,Zs,faceList_head]
  have:=QH hr (l₁ ++ l₂) hu hH he hg
  rwa [List.head_append_of_ne_nil hy,faceList_head] at this
 refine ⟨hV,hF,hC,hL,?_⟩
 intro y hK hD
 have hx : ∀ k : ℕ,(hr ^ k) y=(face ^ k) y:=by
  intro k;induction k with
  | zero=>rfl
  | succ k ih=>
   rw[ZU,Zo,ih,ZU,Zo];have h1:face ((face ^ k) y)≠face x₁:=fun h=>hK (⟨k,by rw[zpow_natCast,face.injective h]⟩);have h2:face ((face ^ k) y)≠face x₂:=fun h=>hD (⟨k,by rw[zpow_natCast,face.injective h]⟩);exact Zq h1 h2
 have hw:fN hr y=fN face y:=(by unfold fN;congr 1;ext k;simp[hx]);apply List.ext_getElem
 ·simp[fLl,hw]
 ·intro i h1 h2;simp only [fL,Kg,List.getElem_range];exact hx i
lemma sBd {α : Type} [Fintype α] [DecidableEq α]
 (rev face:Perm α) (hi : ∀ x,rev (rev x)=x) (hn : ∀ x,rev x≠x)
 {d : α} (hM:face.SameCycle d (rev d))
 (h5:face d≠rev d) (ham:face (rev d)≠d) :
 let h9:Perm α:=rev.trans face;let v1:=swap d (h9 d)*h9;let v2:=swap (rev d) (v1 (rev d))*v1
 ∃ (haj:v2 d=d) (hY:v2 (rev d)=rev d),
  let hZ:=rR rev hi d;let hN:=rF v2 haj hY;let hL:=hZ.trans hN
  Fintype.card (DP rev d)+2=Fintype.card α∧
  nO hN=nO h9∧
  nO hL=nO face+1∧
  nC hZ hL≤nC rev face+1∧
  (∃ t₁ t₂ : List α,
   ∃ (haq:t₁≠[]) (has:t₂≠[])
    (hav : ∀ x∈t₁,x≠d∧x≠rev d) (hao : ∀ x∈t₂,x≠d∧x≠rev d),
   fL face d=d :: (t₁ ++ rev d :: t₂)∧
   (fL hL ⟨t₁.head haq,hav _ (ZH haq)⟩).map Subtype.val=t₁∧
   (fL hL ⟨t₂.head has,hao _ (ZH has)⟩).map Subtype.val=t₂)∧
  (∀ (x:DP rev d),¬ face.SameCycle x.1 d→
   (fL hL x).map Subtype.val=fL face x.1):=by
 intro h9 v1 v2;have ha0:d≠rev d:=(hn d).symm;have ha2:h9 d≠d:=(by simpa[h9,Zu] using ham);have ha3:h9 (rev d)≠rev d:=by simpa[h9,Zu,hi] using h5
 have hO : ¬(h9 d=rev d∧h9 (rev d)=d):=fun ⟨h1,h2⟩=>
  hM |> fun _=>by
   have hau:face d=d:=by simpa[h9,Zu,hi] using h2
   have:=hM.trans (by exact Equiv.Perm.SameCycle.rfl)
   obtain ⟨k,hk⟩:=pNe face hM
   have hak : ∀ n : ℕ,(face ^ n) d=d:=fun n=>by
    induction n with | zero=>rfl | succ n ih=>rw[ZU,Zo,ih,hau]
   exact ha0 (by rw[← hk,hak])
 obtain ⟨haj,hY,hW,_⟩:=QQ rev h9 hi hn ha2 ha3 hO;set f1:Perm α:=rev.trans v1;set f2:Perm α:=rev.trans v2;set hZ:=rR rev hi d;set hN:=rF v2 haj hY;set hL:=hZ.trans hN;have hD:Fintype.card (DP rev d)+2=Fintype.card α:=Qh ha0
 have hV1:nO v1=nO h9+1:=
  qz h9 (Ne.symm ha2) ⟨1,by simp⟩
 have hp:rev d≠v1 (rev d):=by
  intro hay
  have:swap d (h9 d) (h9 (rev d))=rev d:=hay.symm
  by_cases h1:h9 (rev d)=d
  ·rw[h1,Zr] at this;exact hO ⟨this,h1⟩
  ·by_cases h2:h9 (rev d)=h9 d
   ·exact ha0 (h9.injective h2.symm)
   ·rw[Zq h1 h2] at this;exact ha3 this
 have hV2:nO v2=nO v1+1:=
  qz v1 hp ⟨1,by simp⟩
 have hV:nO hN=nO h9:=(by have hres:=qD v2 ha0 haj hY;rw[show hN=rF v2 haj hY from rfl];omega);have hA:f1=swap d (h9 d)*face:=(by ext x;simp[f1,v1,h9,Zu,hi]);have hG:f2=swap (rev d) (v1 (rev d))*f1:=(by ext x;simp[f2,v2,f1,Zu]);have hag:f2 d=rev d:=hY;have h6:f2 (rev d)=d:=(by change v2 (rev (rev d))=d;rw[hi];exact haj);have hF_res:nO hL+1=nO f2:=(by rw[show hL=Ql f2 hag h6 from qj rev v2 hi haj hY];exact qC f2 ha0 hag h6);have hap:v1 d=d:=(by simp[v1,Zo,Zs]);have hR:f1 (rev d)=d:=(by simp[f1,Zu,hi,hap]);have hJ:f1.SameCycle (rev d) (v1 (rev d)):=⟨2,by change f1 (f1 (rev d))=_;rw[hR];rfl⟩;have hF2:nO f2=nO f1+1:=by rw[hG];exact qz f1 hp hJ
 have hF1:nO f1=nO face+1:=by
  rw[hA]
  exact qz face (Ne.symm ha2) (by
   change face.SameCycle d (face (rev d));exact hM.trans ⟨1,by simp⟩)
 have hF:nO hL=nO face+1:=(by omega);have he:hZ.trans hL=hN:=(by ext z;simp[hL,hZ,Zu,q8]);have hC:nC hZ hL≤nC rev face+1:=by rw[q7 hZ hL (q8 rev hi d),he,q7 rev face hi];exact hW
 have hg:face d≠d:=fun h=>by
  obtain ⟨k,hk⟩:=pNe face hM
  have hak : ∀ n : ℕ,(face ^ n) d=d:=fun n=>by
   induction n with | zero=>rfl | succ n ih=>rw[ZU,Zo,ih,h]
  exact ha0 (by rw[← hk,hak])
 have hf:face (rev d)≠rev d:=fun h=>by
  obtain ⟨k,hk⟩:=pNe face hM.symm
  have hak : ∀ n : ℕ,(face ^ n) (rev d)=rev d:=fun n=>by
   induction n with | zero=>rfl | succ n ih=>rw[ZU,Zo,ih,h]
  exact hn d ((hak k).symm.trans hk)
 have hB : ∀ x:DP rev d,(hL x).1 =
  if face x.1=d then face (rev d) else if face x.1=rev d then face d else face x.1:=by
  intro x;change f2 x.1=_;rw[hG,hA];simp only [Zo];have hz:h9 d=face (rev d):=rfl;have hd:face d≠face (rev d):=fun h=>ha0 (face.injective h);have hu:v1 (rev d)=face d:=(by simp[v1,h9,Zu,Zo,hi];exact Zq hg hd);rw[hz,hu]
  by_cases h1:face x.1=d
  ·simp only [h1,if_true,Zr];exact Zq hf (Ne.symm hd)
  ·by_cases h2:face x.1=face (rev d)
   ·exact absurd (face.injective h2) x.2.2
   ·rw[Zq h1 h2]
    by_cases h3:face x.1=rev d
    ·simp only [h3,if_neg ha0.symm,if_true,Zr]
    ·have h4:face x.1≠face d:=fun h=>x.2.1 (face.injective h);simp only [if_neg h1,if_neg h3,Zq h3 h4]
 have hE : ∃ t₁ t₂ : List α,
  ∃ (haq:t₁≠[]) (has:t₂≠[])
   (hav : ∀ x∈t₁,x≠d∧x≠rev d) (hao : ∀ x∈t₂,x≠d∧x≠rev d),
  fL face d=d :: (t₁ ++ rev d :: t₂)∧
  (fL hL ⟨t₁.head haq,hav _ (ZH haq)⟩).map Subtype.val=t₁∧
  (fL hL ⟨t₂.head has,hao _ (ZH has)⟩).map Subtype.val=t₂:=by
  let tail:=(fL face d).tail;have hT:fL face d=d :: tail:=QJ face d;have hy:rev d∈tail:=(by have hr:=(mFL face d (rev d)).mpr hM;rw[hT] at hr;exact (List.mem_cons.mp hr).resolve_left ha0.symm);obtain ⟨k,hK,hQ⟩:=List.mem_iff_getElem.mp hy;let t₁:=tail.take k;let t₂:=tail.drop (k+1);have ha:tail=t₁ ++ rev d :: t₂:=(by have h1:=(List.take_append_drop k tail).symm;have h2:tail.drop k=tail[k]'hK :: tail.drop (k+1):=List.drop_eq_getElem_cons hK;rw[h1,h2,hQ]);have hU:fL face d=d :: (t₁ ++ rev d :: t₂):=by rw[hT,ha]
  have hl:(d :: (t₁ ++ rev d :: t₂)).IsChain (fun u v=>v=face u):=
   hU▸fLc face d
  have hv:(d :: (t₁ ++ rev d :: t₂)).Nodup:=hU▸fLn face d;have hh:tail≠[]:=fun h=>hg ((qu face d).mp h);have hb:tail.head hh=face d:=by have hc:(d :: tail).IsChain (fun u v=>v=face u):=hT▸fLc face d;exact (List.isChain_cons.mp hc).1 (tail.head hh) (List.head?_eq_some_head hh)
  have haq:t₁≠[]:=by
   intro h0;have hat:k=0:=(by have:=Zz List.length h0;simp[t₁,List.length_take,Nat.min_eq_left hK.le] at this;exact this);have h1:tail.head hh=rev d:=(by rw[ZG];simpa[hat] using hQ);exact h5 (hb.symm.trans h1)
  have has:t₂≠[]:=by
   intro h0
   have haw:tail.getLast hh=rev d:=by
    have h1:(t₁ ++ [rev d]).getLast (List.append_ne_nil_of_right_ne_nil _ (ZF _ _))=rev d:=by rw[List.getLast_append_of_ne_nil _ (ZF _ _)];rfl
    calc tail.getLast hh=(t₁ ++ [rev d]).getLast (List.append_ne_nil_of_right_ne_nil _ (ZF _ _)):=by congr 1;rw[ha,h0]
     _=rev d:=h1
   have han:=faceList_getLast_head face d;rw[faceList_head] at han
   have:(fL face d).getLast (fLe face d)=tail.getLast hh:=by simp[hT,List.getLast_cons hh]
   rw[this,haw] at han;exact ham han
  have hq:(t₁ ++ rev d :: t₂).Nodup:=(List.nodup_cons.mp hv).2;have hX:d∉t₁ ++ rev d :: t₂:=(List.nodup_cons.mp hv).1;have ⟨hnd1,hnd_rt2,hdisj⟩:=List.nodup_append.mp hq;have ⟨hr_not_t2,hnd2⟩:=List.nodup_cons.mp hnd_rt2
  have hav : ∀ x∈t₁,x≠d∧x≠rev d:=fun x hx=>
   ⟨fun h=>hX (by rw[← h];exact List.mem_append_left _ hx),fun h=>hdisj x hx (rev d) (by simp) h⟩
  have hao : ∀ x∈t₂,x≠d∧x≠rev d:=fun x hx=>
   ⟨fun h=>hX (by rw[← h];exact List.mem_append_right _ (Kf _ hx)),fun h=>hr_not_t2 (by rwa [← h])⟩
  have hac:t₁.head haq=face d:=(by rw[← hb];simp[ha,List.head_append_of_ne_nil haq]);have h7:t₂.head has=face (rev d):=(by have hw:(rev d :: t₂).IsChain (fun u v=>v=face u):=(List.isChain_append.mp hl.tail).2.1;exact (List.isChain_cons.mp hw).1 (t₂.head has) (List.head?_eq_some_head has));have hab:face (t₁.getLast haq)=rev d:=by have h:=(List.isChain_append.mp hl.tail).2.2 (t₁.getLast haq) (List.getLast?_eq_some_getLast haq) (rev d) rfl;exact h.symm
  have hai:face (t₂.getLast has)=d:=by
   have han:=faceList_getLast_head face d;rw[faceList_head] at han
   have:(fL face d).getLast (fLe face d)=t₂.getLast has:=by
    simp[hU,List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (ZF _ _)),
     List.getLast_append_of_ne_nil _ (ZF _ _),List.getLast_cons has]
   rwa [this] at han
  have hI : ∀ (t:List α) (ht:t≠[]) (hm : ∀ x∈t,x≠d∧x≠rev d)
   (hax:t.Nodup) (har:t.IsChain (fun u v=>v=face u))
   (ho:(if face (t.getLast ht)=d then face (rev d) else if face (t.getLast ht)=rev d then face d else face (t.getLast ht))=t.head ht),
   (fL hL ⟨t.head ht,hm _ (ZH ht)⟩).map Subtype.val=t:=by
   intro t ht hm hax har ho;let Ls:List (DP rev d):=t.attach.map fun ⟨x,hx⟩=>⟨x,hm x hx⟩;have haz:Ls.map Subtype.val=t:=(by simp[Ls]);have h8:Ls≠[]:=fun h=>ht (by rw[← haz,h];simp);have had:Ls.Nodup:=List.Nodup.of_map Subtype.val (by rwa [haz]);have hS:Ls.length=t.length:=by rw[← ZV Subtype.val,haz]
   have hP : ∀ (j : ℕ) (hj:j < Ls.length),(Ls[j]).1=t[j]'(hS▸hj):=fun j hj=>by
    have h1:(Ls.map Subtype.val)[j]'(by rwa [ZV])=(Ls[j]).1:=Kg _;have h2:(Ls.map Subtype.val)[j]'(by rwa [ZV])=t[j]'(hS▸hj):=(by simp only [haz]);exact h1.symm.trans h2
   have hal:Ls.IsChain (fun a b=>b=hL a):=by
    refine List.isChain_iff_getElem.mpr fun i hi=>?_
    have hs:=List.isChain_iff_getElem.mp har i (by omega);apply Zx
    rw[hB,hP (i+1) (by omega),hP i (by omega),hs,
     if_neg (by rw[← hs];exact (hm _ (List.getElem_mem _)).1),
     if_neg (by rw[← hs];exact (hm _ (List.getElem_mem _)).2)]
   have haa:hL (Ls.getLast h8)=Ls.head h8:=by
    apply Zx
    have haw:(Ls.getLast h8).1=t.getLast ht:=(by rw[List.getLast_eq_getElem,List.getLast_eq_getElem,hP (Ls.length-1) (by have:=Kj h8;omega)];simp only [hS]);have ha1:(Ls.head h8).1=t.head ht:=(by rw[ZG,ZG,hP 0 (Kj h8)]);rw[hB,haw,ha1,ho]
   have hah:=QH hL Ls h8 had hal haa
   have hH:Ls.head h8=⟨t.head ht,hm _ (ZH ht)⟩:=
    Zx (by
     change (Ls.head h8).1=t.head ht
     rw[ZG,ZG];exact hP 0 (Kj h8))
   rw[hH] at hah;rw[hah,haz]
  refine ⟨t₁,t₂,haq,has,hav,hao,hU,?_,?_⟩
  ·exact hI t₁ haq hav hnd1 (List.isChain_append.mp hl.tail).1 (by
    rw[hab,if_neg ha0.symm,if_pos rfl,hac])
  ·exact hI t₂ has hao hnd2 (List.isChain_append.mp hl.tail).2.1.tail (by
    rw[hai,if_pos rfl,h7])
 refine ⟨haj,hY,hD,hV,hF,hC,hE,?_⟩
 intro x ha4
 have haf : ∀ k : ℕ,((hL ^ k) x).1=(face ^ k) x.1:=by
  intro k;induction k with
  | zero=>rfl
  | succ k ih=>
   rw[ZU,Zo,hB,ih,ZU,Zo]
   have h1:face ((face ^ k) x.1)≠d:=fun h=>ha4 ⟨((k+1 : ℕ) : ℤ),by
    rw[zpow_natCast,ZU,Zo,h]⟩
   have h2:face ((face ^ k) x.1)≠rev d:=fun h=>ha4 (
    Equiv.Perm.SameCycle.trans ⟨((k+1 : ℕ) : ℤ),by rw[zpow_natCast,ZU,Zo,h]⟩ hM.symm)
   rw[if_neg h1,if_neg h2]
 have hae:fN hL x=fN face x.1:=
  q5 hL face x x.1 fun k=>by rw[← haf k];exact Subtype.ext_iff
 apply List.ext_getElem
 ·rw[ZV,fLl,fLl,hae]
 ·intro i h1 h2;simp only [Kg,fL,List.getElem_range];exact haf i
namespace VCMap
variable {T:Finset F} {L : ℕ}
def Qx (hL:0 < L) (u:List Let) (hB:u.length=L) (hE:iF T [FreeGroup.mk u]) :
 { M:VCMap T L // M.area=1∧M.bdry=FreeGroup.mk u }:=by
 haveI:NeZero L:=⟨hL.ne'⟩
 let D:=Fin L⊕Fin L;let rev:Perm D:=Equiv.sumComm (Fin L) (Fin L)
 let face:Perm D:=
  { toFun:=fun x=>match x with | Sum.inl i=>Sum.inl (i-1) | Sum.inr i=>Sum.inr (i+1)
    invFun:=fun x=>match x with | Sum.inl i=>Sum.inl (i+1) | Sum.inr i=>Sum.inr (i-1)
    left_inv:=fun x=>by cases x <;> simp
    right_inv:=fun x=>by cases x <;> simp }
 let lbl:D→Let:=fun x=>match x with
  | Sum.inl i=>iL (u[i.1]'(by omega))
  | Sum.inr i=>u[i.1]'(by omega)
 have hb : ∀ x:D,rev (rev x)=x:=fun x=>by cases x <;> rfl
 have hf : ∀ x:D,rev x≠x:=fun x=>by cases x <;> intro h <;> cases h
 have hn : ∀ k : ℕ,(face ^ k) (Sum.inr (0:Fin L))=Sum.inr (Fin.ofNat L k):=by
  intro k;induction k with
  | zero=>rfl
  | succ k ih=>
   rw[ZU,Zo,ih];change Sum.inr (Fin.ofNat L k+1)=Sum.inr (Fin.ofNat L (k+1));congr 1;apply Fin.ext;simp[Fin.val_add,Nat.add_mod]
 have hj : ∀ k : ℕ,(face ^ k) (Sum.inl (0:Fin L))=Sum.inl (-Fin.ofNat L k):=by
  intro k;induction k with
  | zero=>simp
  | succ k ih=>
   rw[ZU,Zo,ih];change Sum.inl (-Fin.ofNat L k-1)=Sum.inl (-Fin.ofNat L (k+1));congr 1;have h1:Fin.ofNat L (k+1)=Fin.ofNat L k+1:=(by apply Fin.ext;simp[Fin.val_add,Nat.add_mod]);rw[h1,sub_eq_add_neg,neg_add]
 have ha : ∀ i:Fin L,Fin.ofNat L i.1=i:=fun i=>Fin.ext (Z4 i.2)
 have hv:fL face (Sum.inr (0:Fin L))=(List.finRange L).map Sum.inr:=by
  let lR:List D:=(List.finRange L).map Sum.inr;have hN:lR.Nodup:=List.Nodup.map (fun _ _ h=>Sum.inr.inj h) (List.nodup_finRange L)
  have hO:lR≠[]:=fun h=>by have:=Zz List.length h;simp[lR] at this;omega
  have hJ:lR.IsChain (fun a b=>b=face a):=by
   refine List.isChain_iff_getElem.mpr fun i hi=>?_
   simp only [lR,ZV,List.length_finRange] at hi;simp only [lR,Kg,List.getElem_finRange];change Sum.inr (⟨i+1,hi⟩:Fin L)=Sum.inr ((⟨i,by omega⟩:Fin L)+1);congr 1;apply Fin.ext;change i+1=(i+1 % L) % L
   by_cases h1:L=1
   ·omega
   ·rw[Z4 (by omega : 1 < L),Z4 hi]
  have hI:face (lR.getLast hO)=lR.head hO:=by
   rw[List.getLast_eq_getElem,ZG];simp only [lR,ZV,List.length_finRange,Kg,List.getElem_finRange];change Sum.inr ((⟨L-1,by omega⟩:Fin L)+1)=Sum.inr (⟨0,hL⟩:Fin L);congr 1;apply Fin.ext;change ((L-1)+1 % L) % L=0
   by_cases h1:L=1
   ·subst h1;simp
   ·rw[Z4 (by omega : 1 < L),Nat.sub_add_cancel hL,Nat.mod_self]
  have hz:=QH face lR hO hN hJ hI;have hH:lR.head hO=Sum.inr (0:Fin L):=(by rw[ZG];simp[lR]);rwa [hH] at hz
 have hw : ∀ i:Fin L,face.SameCycle (Sum.inl (0:Fin L)) (Sum.inl i):=fun i=>
  ⟨(((-i).1 : ℕ) : ℤ),by rw[zpow_natCast,hj,ha,neg_neg]⟩
 have hr : ∀ i:Fin L,face.SameCycle (Sum.inr (0:Fin L)) (Sum.inr i):=fun i=>
  ⟨((i.1 : ℕ) : ℤ),by rw[zpow_natCast,hn,ha]⟩
 have hh : ∀ i j:Fin L,¬ face.SameCycle (Sum.inl i) (Sum.inr j):=fun i j ⟨k,hk⟩=>by
  have hs : ∀ n : ℤ,∀ x:Fin L,∃ y:Fin L,(face ^ n) (Sum.inl x)=Sum.inl y:=by
   intro n;induction n using Int.induction_on with
   | zero=>intro x;exact ⟨x,rfl⟩
   | succ n ih=>
    intro x;rw[zpow_add,zpow_one,Zo];exact ih (x-1)
   | pred n ih=>
    intro x;rw[zpow_sub,zpow_one,Zo];exact ih (x+1)
  obtain ⟨y,hy⟩:=hs k i;rw[hy] at hk;cases hk
 have hF:nO face=2:=by
  let e:O face ≃ Bool:=
   { toFun:=Quotient.lift (fun x=>match x with | Sum.inl _=>false | Sum.inr _=>true)
      (fun a b hab=>by cases a <;> cases b <;> first | rfl | exact absurd hab (hh _ _) | exact absurd hab.symm (hh _ _))
     invFun:=fun b=>if b then mO face (Sum.inr 0) else mO face (Sum.inl 0)
     left_inv:=fun q=>Quotient.inductionOn q fun x=>by
      cases x with
      | inl i=>exact Zg (hw i)
      | inr i=>exact Zg (hr i)
     right_inv:=fun b=>by cases b <;> rfl }
  unfold nO;exact (ZC e).trans (by simp)
 have hV:nO (rev.trans face)=L:=by
  let hP:D→Fin L:=fun x=>match x with | Sum.inr i=>i | Sum.inl i=>i+1
  have hG : ∀ y:D,hP ((rev.trans face) y)=hP y:=fun y=>by
   cases y with | inr i=>change i-1+1=i;simp | inl i=>rfl
  have hM : ∀ y:D,hP ((rev.trans face)⁻¹ y)=hP y:=fun y=>by
   have:=hG ((rev.trans face)⁻¹ y)
   rw[show (rev.trans face) ((rev.trans face)⁻¹ y)=y from (rev.trans face).apply_symm_apply y] at this;exact this.symm
  let e:O (rev.trans face) ≃ Fin L:=
   { toFun:=Quotient.lift hP (fun a b ⟨k,hk⟩=>by
      have hp : ∀ n : ℤ,∀ x:D,hP (((rev.trans face) ^ n) x)=hP x:=by
       intro n;induction n using Int.induction_on with
       | zero=>intro _;rfl
       | succ n ih=>intro x;rw[zpow_add,zpow_one,Zo,ih,hG]
       | pred n ih=>intro x;rw[zpow_sub,zpow_one,Zo,ih,hM]
      have:=hp k a;rw[hk] at this;exact this.symm)
     invFun:=fun i=>mO (rev.trans face) (Sum.inr i)
     left_inv:=fun q=>Quotient.inductionOn q fun x=>by
      cases x with
      | inr i=>rfl
      | inl i=>
       exact Zg ⟨(1 : ℤ),by change Sum.inl (i+1-1)=Sum.inl i;simp⟩
     right_inv:=fun _=>rfl }
  unfold nO;exact (ZC e).trans (Fintype.card_fin L)
 have hC:nC rev face=1:=by
  have hle:nC rev face≤1:=by
   unfold nC;refine Fintype.card_le_one_iff.mpr fun c₁ c₂=>Quotient.inductionOn₂ c₁ c₂ fun a b=>?_
   apply Zg
   have ho : ∀ x:D,(cS rev face).r (Sum.inr 0) x:=by
    have ht : ∀ (x y:D),face.SameCycle x y→(cS rev face).r x y:=by
     intro x y hK;obtain ⟨k,hk⟩:=pNe face hK
     have hR : ∀ n : ℕ,(cS rev face).r x ((face ^ n) x):=fun n=>by
      induction n with
      | zero=>exact Relation.EqvGen.refl _
      | succ n ih=>exact Ze _ _ _ ih (by
       rw[ZU,Zo];exact Zd _ _ (Or.inr rfl))
     exact hk▸hR k
    intro x;cases x with
    | inr i=>exact ht _ _ (hr i)
    | inl i=>exact Ze _ _ _ (ht _ _ (hr i)) (Zd _ _ (Or.inl rfl))
   exact (cS rev face).trans ((cS rev face).symm (ho a)) (ho b)
  have hpos:0 < nC rev face:=Fintype.card_pos_iff.mpr ⟨mC rev face (Sum.inr 0)⟩;omega
 have hc:fW face lbl (Sum.inr 0)=FreeGroup.mk u:=by
  unfold fW;rw[hv];congr 1;apply List.ext_getElem
  ·simp[hB]
  ·intro i h1 h2;simp[lbl]
 have hq:fN face (Sum.inl (0:Fin L))=L:=by
  have hD:=qT face
  have h2:(univ:Finset (O face))={mO face (Sum.inr 0),mO face (Sum.inl 0)}:=by
   ext q;simp only [mem_univ,mem_insert,ZQ,true_iff]
   exact Quotient.inductionOn q fun x=>by
    cases x with
    | inr i=>exact Or.inl (Zg (hr i).symm)
    | inl i=>exact Or.inr (Zg (hw i).symm)
  have hl:mO face (Sum.inr (0:Fin L))≠mO face (Sum.inl (0:Fin L)):=
   fun h=>hh 0 0 (Zh h).symm
  rw[h2,Finset.sum_pair hl] at hD;have hr_len:fN face (mO face (Sum.inr (0:Fin L))).out=L:=by rw[qA face (Zh (Zi (mO face (Sum.inr 0)))),← fLl,hv];simp
  have hl_len:fN face (mO face (Sum.inl (0:Fin L))).out=fN face (Sum.inl 0):=
   qA face (Zh (Zi (mO face (Sum.inl 0))))
  have hd_card:Fintype.card D=L+L:=(by simp[D]);omega
 have hd : ∃ g:F,fW face lbl (Sum.inl (0:Fin L))=g*(FreeGroup.mk u)⁻¹*g⁻¹:=by
  have hu:fL face (Sum.inl 0)=(List.finRange L).map (fun i=>Sum.inl (-i)):=by
   unfold fL;rw[hq];apply List.ext_getElem
   ·simp
   ·intro i h1 h2;simp only [Kg,List.getElem_range,List.getElem_finRange];rw[hj];congr 2;apply Fin.ext;simp[Z4 (by simpa using h2)]
  have hm:(fL face (Sum.inl 0)).map lbl=((u.map iL).reverse).rotate (L-1):=by
   rw[hu,Ka];apply List.ext_getElem
   ·simp[hB]
   ·intro i h1 h2
    have hi:i < L:=by simp at h1;exact h1
    simp only [Kg,List.getElem_finRange,Function.comp_apply,
     List.getElem_rotate,Ko,ZV,hB,Km,lbl]
    congr 1;congr 1
    by_cases hQ:i=0
    ·subst hQ;simp[Z4 (by omega : L-1 < L)]
    ·have hA:(i+(L-1)) % L=i-1:=by
      rw[show i+(L-1)=L+(i-1) by omega,Nat.add_mod_left,Z4 (by omega)]
     rw[hA];change (-(Fin.mk i hi)).1=L-1-(i-1);rw[Fin.val_neg,if_neg (by intro h;exact hQ (Zz Fin.val h))];dsimp;omega
  have he : ∀ s:List Let,FreeGroup.mk (s.map iL).reverse=(FreeGroup.mk s)⁻¹:=by
   intro s;induction s with
   | nil=>simp
   | cons a as ih=>
    simp only [ZY,Kp,fGma,ih,mSil]
    rw[show FreeGroup.mk (a :: as)=FreeGroup.mk [a]*FreeGroup.mk as by
     rw[← fGma];rfl]
    group
  unfold fW;rw[hm];obtain ⟨g,hg⟩:=qt (u.map iL).reverse (L-1);rw[he] at hg;exact ⟨g,hg⟩
 let M:VCMap T L:=
  { D:=D
    rev:=rev
    face:=face
    rev_invol:=hb
    rev_ne:=hf
    lbl:=lbl
    lbl_rev:=fun x=>by cases x with | inl i=>change u[i.1]=iL (iL u[i.1]);simp[invLet_invLet] | inr i=>rfl
    outer:=Sum.inr 0
    hconn:=hC
    hgenus:=by rw[hF,hV];simp[D];omega
    hinner:=fun x hx=>by
     cases x with
     | inr i=>exact absurd (hr i).symm hx
     | inl i=>
      have hK:=hw i;refine ⟨by rw[← qA face hK,hq],?_⟩
      obtain ⟨g₁,hg₁⟩:=hd;obtain ⟨g₂,hg₂⟩:=fWc face lbl hK
      rw[hg₂,hg₁,show g₂*(g₁*(FreeGroup.mk u)⁻¹*g₁⁻¹)*g₂⁻¹ =
       (g₂*g₁)*(FreeGroup.mk u)⁻¹*(g₂*g₁)⁻¹ by group]
      exact QP (QN hE) _ }
 exact ⟨M,⟨by have h1:=M.area_add_one;change M.area+1=nO face at h1;omega,hc⟩⟩
end VCMap
namespace VCMap
variable {T:Finset F} {L : ℕ}
def attachStem (M:VCMap T L) (p:Let) :
 { M':VCMap T L // M'.area=M.area∧M'.bdry=FreeGroup.mk [p]*M.bdry*(FreeGroup.mk [p])⁻¹ }:=by
 let D':=M.D⊕Bool;let hD:=M.face.symm M.outer
 let hH:Perm D':=
  { toFun:=fun x=>match x with | Sum.inl d=>Sum.inl (M.rev d) | Sum.inr b=>Sum.inr (!b)
    invFun:=fun x=>match x with | Sum.inl d=>Sum.inl (M.rev d) | Sum.inr b=>Sum.inr (!b)
    left_inv:=fun x=>by cases x with | inl d=>simp[M.rev_invol] | inr b=>cases b <;> rfl
    right_inv:=fun x=>by cases x with | inl d=>simp[M.rev_invol] | inr b=>cases b <;> rfl }
 let hw:Perm D':=
  { toFun:=fun x=>match x with
     | Sum.inl d=>if d=hD then Sum.inr true else Sum.inl (M.face d)
     | Sum.inr false=>Sum.inl M.outer
     | Sum.inr true=>Sum.inr false
    invFun:=fun x=>match x with
     | Sum.inl d=>if d=M.outer then Sum.inr false else Sum.inl (M.face.symm d)
     | Sum.inr false=>Sum.inr true
     | Sum.inr true=>Sum.inl hD
    left_inv:=fun x=>by
     cases x with
     | inr b=>cases b <;> simp
     | inl d=>
      by_cases h:d=hD
      ·subst h;simp
      ·simp only [if_neg h];have hY:M.face d≠M.outer:=fun he=>h (by simp[hD,← he]);simp[hY]
    right_inv:=fun x=>by
     cases x with
     | inr b=>cases b <;> simp[hD]
     | inl d=>
      by_cases h:d=M.outer
      ·subst h;simp
      ·simp only [if_neg h];have hY:M.face.symm d≠hD:=fun he=>h (by simpa[hD] using Zz M.face he);simp[hY] }
 let hG:D'→Let:=fun x=>match x with
  | Sum.inl d=>M.lbl d | Sum.inr false=>p | Sum.inr true=>iL p
 have ho:fL hw (Sum.inr false) =
  Sum.inr false :: ((fL M.face M.outer).map (Sum.inl:M.D→D') ++ [Sum.inr true]):=by
  let l0:=(fL M.face M.outer).map (Sum.inl:M.D→D');let hK:=Sum.inr false :: (l0 ++ [Sum.inr true]);have hq:l0≠[]:=(by intro h;simp[l0,fLe] at h);have hP:l0.Nodup:=List.Nodup.map (fun _ _ h=>Sum.inl.inj h) (fLn M.face M.outer)
  have hX:hK.Nodup:=by
   refine List.nodup_cons.mpr ⟨by simp[l0],?_⟩
   exact List.nodup_append.mpr ⟨hP,List.nodup_singleton _,fun _ hx _ hy he=>by
    simp[l0] at hx hy;rcases hx with ⟨_,_,rfl⟩;subst hy;cases he⟩
  have hY:hK≠[]:=ZF _ _
  have hh:(fL M.face M.outer).getLast (fLe _ _)=hD:=by
   apply M.face.injective
   have:=faceList_getLast_head M.face M.outer;rw[faceList_head] at this
   simp[hD,this]
  have hI:l0.IsChain (fun a b=>b=hw a):=by
   refine List.isChain_iff_getElem.mpr fun i hi=>?_
   simp only [l0,ZV] at hi;simp only [l0,Kg];have hv:=List.isChain_iff_getElem.mp (fLc M.face M.outer) i hi
   have hf:(fL M.face M.outer)[i]≠hD:=fun he=>by
    have hp:(fL M.face M.outer)[i]=(fL M.face M.outer)[(fL M.face M.outer).length-1]'(by omega):=by rw[he,← hh,List.getLast_eq_getElem]
    have:=(List.nodup_iff_injective_getElem.mp (fLn M.face M.outer))
     (a₁:=⟨i,by omega⟩) (a₂:=⟨(fL M.face M.outer).length-1,by omega⟩) hp
    have:=Zz Fin.val this;dsimp at this;omega
   change Sum.inl (fL M.face M.outer)[i+1] =
    if (fL M.face M.outer)[i]=hD then Sum.inr true else Sum.inl (M.face (fL M.face M.outer)[i])
   rw[if_neg hf,hv]
  have hT:hK.IsChain (fun a b=>b=hw a):=by
   have hu:(l0 ++ [Sum.inr true]).IsChain (fun a b=>b=hw a):=
    List.isChain_append.mpr ⟨hI,List.isChain_singleton _,fun a ha b hb=>by
     have hS:a=l0.getLast hq:=Option.some.inj (by rw[List.getLast?_eq_some_getLast hq] at ha;exact ha.symm);have h0:b=Sum.inr true:=(by simpa using hb.symm);subst hS;subst h0
     have:l0.getLast hq=Sum.inl hD:=by simp[l0,List.getLast_map,hh]
     rw[this];change Sum.inr true=if hD=hD then Sum.inr true else _;simp⟩
   have ht:(l0 ++ [Sum.inr true]).head (List.append_ne_nil_of_left_ne_nil hq _)=Sum.inl M.outer:=by rw[List.head_append_of_ne_nil hq];simp[l0,List.head_map,faceList_head]
   rw[List.isChain_cons];exact ⟨fun y hy=>by
    rw[List.head?_eq_some_head (List.append_ne_nil_of_left_ne_nil hq _)] at hy
    exact (Option.some.inj hy.symm).symm▸ht,hu⟩
  have hQ:hw (hK.getLast hY)=hK.head hY:=by
   change hw ((Sum.inr false :: (l0 ++ [Sum.inr true])).getLast hY)=Sum.inr false
   rw[List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (ZF _ _)),
    List.getLast_append_of_ne_nil _ (ZF _ _)]
   rfl
  have hE:=QH hw hK hY hX hT hQ;simpa[hK] using hE
 have hs : ∀ d:M.D,¬ M.face.SameCycle d M.outer→
  (fL hw (Sum.inl d)).map id=(fL M.face d).map Sum.inl:=by
  intro d hd
  have hN : ∀ k : ℕ,(hw ^ k) (Sum.inl d)=Sum.inl ((M.face ^ k) d):=by
   intro k;induction k with
   | zero=>rfl
   | succ k ih=>
    rw[ZU,Zo,ih,ZU,Zo]
    have hY:(M.face ^ k) d≠hD:=fun he=>hd (by
     refine ⟨((k+1 : ℕ) : ℤ),?_⟩;rw[zpow_natCast,ZU,Zo,he];simp[hD])
    change (if (M.face ^ k) d=hD then Sum.inr true else Sum.inl (M.face ((M.face ^ k) d)))=_;rw[if_neg hY]
  have hM:fN hw (Sum.inl d)=fN M.face d:=
   q5 hw M.face (Sum.inl d) d fun k=>by rw[hN];exact ⟨Sum.inl.inj,Zz Sum.inl⟩
  apply List.ext_getElem
  ·simp[fLl,hM]
  ·intro i h1 h2;simp only [id,Kg,fL,List.getElem_range];exact hN i
 have hj : ∀ x:D',hw.SameCycle x (Sum.inr false)↔
  match x with | Sum.inl d=>M.face.SameCycle d M.outer | Sum.inr _=>True:=by
  intro x
  have hc:hw.SameCycle x (Sum.inr false)↔x∈fL hw (Sum.inr false):=
   ⟨fun h=>(mFL _ _ _).mpr h.symm,fun h=>((mFL _ _ _).mp h).symm⟩
  rw[hc,ho]
  cases x with
  | inr b=>cases b <;> simp
  | inl d=>
   simp only [List.mem_cons,List.mem_append,List.mem_map,reduceCtorEq,false_or,or_false,List.not_mem_nil]
   exact ⟨fun ⟨a,ha,had⟩=>((mFL M.face M.outer d).mp (by rwa [← Sum.inl.inj had])).symm,
    fun h=>⟨d,(mFL M.face M.outer d).mpr h.symm,rfl⟩⟩
 have hF:nO hw=nO M.face:=by
  let e:O hw ≃ O M.face:=
   { toFun:=Quotient.lift (fun x=>match x with | Sum.inl d=>mO M.face d | Sum.inr _=>mO M.face M.outer)
      (fun a b hab=>by
       by_cases ha:hw.SameCycle a (Sum.inr false)
       ·have hb:hw.SameCycle b (Sum.inr false):=hab.symm.trans ha
        rw[hj] at ha hb
        cases a <;> cases b
        ·exact Zg (ha.trans hb.symm)
        ·exact Zg ha
        ·exact Zg hb.symm
        ·rfl
       ·have hb : ¬ hw.SameCycle b (Sum.inr false):=fun h=>ha (hab.trans h)
        cases a with
        | inr _=>exact absurd ((hj _).mpr trivial) ha
        | inl da=>
         cases b with
         | inr _=>exact absurd ((hj _).mpr trivial) hb
         | inl db=>
          have h3 : ¬ M.face.SameCycle da M.outer:=fun h=>ha ((hj _).mpr h);have h4:Sum.inl db∈fL hw (Sum.inl da):=(mFL _ _ _).mpr hab
          have:=hs da h3
          rw[List.map_id] at this;rw[this] at h4
          rcases List.mem_map.mp h4 with ⟨z,hz,hz_eq⟩
          cases Sum.inl.inj hz_eq
          exact Zg ((mFL _ _ _).mp hz))
     invFun:=Quotient.lift (fun d=>if M.face.SameCycle d M.outer then mO hw (Sum.inr false) else mO hw (Sum.inl d))
      (fun a b hab=>by
       by_cases ha:M.face.SameCycle a M.outer
       ·have hb:M.face.SameCycle b M.outer:=hab.symm.trans ha;simp[ha,hb]
       ·have hb : ¬ M.face.SameCycle b M.outer:=fun h=>ha (hab.trans h)
        simp only [if_neg ha,if_neg hb];have h4:b∈fL M.face a:=(mFL _ _ _).mpr hab
        have hJ:Sum.inl b∈fL hw (Sum.inl a):=by
         have:=hs a ha;rw[List.map_id] at this;rw[this];exact Ke h4
        exact Zg ((mFL _ _ _).mp hJ))
     left_inv:=fun q=>Quotient.inductionOn q fun x=>by
      cases x with
      | inr b=>
       change (if M.face.SameCycle M.outer M.outer then mO hw (Sum.inr false) else mO hw (Sum.inl M.outer))=mO hw (Sum.inr b);rw[if_pos (Zm _ _)];exact Zg (Zl ((hj (Sum.inr b)).mpr trivial))
      | inl d=>
       change (if M.face.SameCycle d M.outer then mO hw (Sum.inr false) else mO hw (Sum.inl d))=mO hw (Sum.inl d)
       split_ifs with h
       ·exact Zg ((hj (Sum.inl d)).mpr h).symm
       ·rfl
     right_inv:=fun q=>Quotient.inductionOn q fun d=>by
      dsimp only [Quotient.lift_mk]
      split_ifs with h
      ·exact Zg h.symm
      ·rfl }
  unfold nO;exact ZC e
 have hV:nO (hH.trans hw)=nO (M.rev.trans M.face)+1:=by
  let v':=hH.trans hw;let v:=M.rev.trans M.face;have hv_fix:v' (Sum.inr false)=Sum.inr false:=rfl;have hr:v' (Sum.inr true)=Sum.inl M.outer:=rfl
  have hl : ∀ d:M.D,v' (Sum.inl d) =
   if M.rev d=hD then Sum.inr true else Sum.inl (v d):=fun _=>rfl
  let e:O v' ≃ Option (O v):=
   { toFun:=Quotient.lift (fun x=>match x with
      | Sum.inr false=>none
      | Sum.inr true=>some (mO v M.outer)
      | Sum.inl d=>some (mO v d))
      (fun a b hab=>by
       have hv : ∀ x:D',
        (match v' x with | Sum.inr false=>(none:Option (O v)) | Sum.inr true=>some (mO v M.outer) | Sum.inl d=>some (mO v d)) =
        (match x with | Sum.inr false=>none | Sum.inr true=>some (mO v M.outer) | Sum.inl d=>some (mO v d)):=by
        intro x;cases x with
        | inr b=>cases b <;> rfl
        | inl d=>
         dsimp only;rw[hl]
         by_cases h:M.rev d=hD
         ·rw[if_pos h];have hO:v d=M.outer:=(by change M.face (M.rev d)=M.outer;rw[h];simp[hD]);dsimp only;congr 1;apply Zg;exact Zl ⟨(1 : ℤ),by simpa using hO⟩
         ·rw[if_neg h];dsimp only;congr 1;apply Zg;exact Zl ⟨(1 : ℤ),by simp⟩
       obtain ⟨k,hk⟩:=pNe v' hab
       have hZ : ∀ (n : ℕ) (x:D'),
        (match (v' ^ n) x with | Sum.inr false=>(none:Option (O v)) | Sum.inr true=>some (mO v M.outer) | Sum.inl d=>some (mO v d)) =
        (match x with | Sum.inr false=>none | Sum.inr true=>some (mO v M.outer) | Sum.inl d=>some (mO v d)):=fun n=>by
        induction n with
        | zero=>intro x;simp[Equiv.Perm.one_apply]
        | succ n ih=>intro x;rw[ZU,Zo,hv,ih]
       rw[← hk,hZ k a])
     invFun:=fun o=>match o with
      | none=>mO v' (Sum.inr false)
      | some q=>Quotient.lift (fun d=>mO v' (Sum.inl d))
       (fun a b hab=>by
        apply Zg
        have hv : ∀ d:M.D,SameCycle v' (Sum.inl d) (Sum.inl (v d)):=fun d=>by
         by_cases h:M.rev d=hD
         ·have hO:v d=M.outer:=by change M.face (M.rev d)=M.outer;rw[h];simp[hD]
          refine ⟨(2 : ℤ),?_⟩;rw[show (2 : ℤ)=((2 : ℕ) : ℤ) from rfl,zpow_natCast]
          change v' (v' (Sum.inl d))=Sum.inl (v d);rw[hl,if_pos h,hr,hO]
         ·refine ⟨(1 : ℤ),?_⟩;rw[show (1 : ℤ)=((1 : ℕ) : ℤ) from rfl,zpow_natCast];change v' (Sum.inl d)=_;rw[hl,if_neg h]
        obtain ⟨k,hk⟩:=pNe v hab
        have hZ : ∀ n : ℕ,SameCycle v' (Sum.inl a) (Sum.inl ((v ^ n) a)):=fun n=>by
         induction n with
         | zero=>exact Zm _ _
         | succ n ih=>rw[ZU,Zo];exact ih.trans (hv _)
        exact hk▸hZ k) q
     left_inv:=fun q=>Quotient.inductionOn q fun x=>by
      cases x with
      | inr b=>cases b with
       | false=>rfl
       | true=>apply Zg;exact Zl ⟨(1 : ℤ),by simp[hr]⟩
      | inl d=>rfl
     right_inv:=fun o=>by cases o with | none=>rfl | some q=>exact Quotient.inductionOn q fun _=>rfl }
  unfold nO;exact (ZC e).trans Fintype.card_option
 have hC:nC hH hw=1:=by
  have hpos:0 < nC hH hw:=Fintype.card_pos_iff.mpr ⟨mC hH hw (Sum.inr false)⟩
  have hle:nC hH hw≤1:=by
   unfold nC;refine Fintype.card_le_one_iff.mpr fun c₁ c₂=>Quotient.inductionOn₂ c₁ c₂ fun a b=>?_
   apply Zg
   have hR : ∀ {x y z:D'},(cS hH hw).r x y→(cS hH hw).r y z→(cS hH hw).r x z:=
    fun h1 h2=>Ze _ _ _ h1 h2
   have hU : ∀ {x y:D'},(cS hH hw).r x y→(cS hH hw).r y x:=
    fun h=>Zf _ _ h
   have h5:(cS hH hw).r (Sum.inr false) (Sum.inr true):=
    Zd _ _ (Or.inl rfl)
   have hn:(cS hH hw).r (Sum.inr false) (Sum.inl M.outer):=
    Zd _ _ (Or.inr rfl)
   have hA : ∀ x y:M.D,(cS M.rev M.face).r x y→
    (cS hH hw).r (Sum.inl x) (Sum.inl y):=by
    intro x y hW;induction hW with
    | rel u v huv=>
     rcases huv with rfl | rfl
     ·exact Zd _ _ (Or.inl rfl)
     ·by_cases h:u=hD
      ·subst h
       have h1:(cS hH hw).r (Sum.inl hD) (Sum.inr true):=by
        have:hw (Sum.inl hD)=Sum.inr true:=by simp[hw]
        rw[← this];exact Zd _ _ (Or.inr rfl)
       have h2:M.face hD=M.outer:=(by simp[hD]);rw[h2];exact hR h1 (hR (hU h5) hn)
      ·have:hw (Sum.inl u)=Sum.inl (M.face u):=by simp[hw,h]
       rw[← this];exact Zd _ _ (Or.inr rfl)
    | refl _=>exact Relation.EqvGen.refl _
    | symm _ _ _ ih=>exact hU ih
    | trans _ _ _ _ _ ih1 ih2=>exact hR ih1 ih2
   have hm : ∀ x:D',(cS hH hw).r (Sum.inr false) x:=fun x=>by
    cases x with
    | inr b=>cases b with | false=>exact Relation.EqvGen.refl _ | true=>exact h5
    | inl d=>
     have h1:(cS M.rev M.face).r M.outer d:=
      Zh (Fintype.card_le_one_iff.mp M.hconn.le (mC _ _ M.outer) (mC _ _ d))
     exact hR hn (hA M.outer d h1)
   exact hR (hU (hm a)) (hm b)
  omega
 let M':VCMap T L:=
  { D:=D'
    rev:=hH
    face:=hw
    rev_invol:=fun x=>by cases x with | inl d=>exact Zz Sum.inl (M.rev_invol d) | inr b=>cases b <;> rfl
    rev_ne:=fun x=>by cases x with | inl d=>exact fun h=>M.rev_ne d (Sum.inl.inj h) | inr b=>cases b <;> (intro h;change Sum.inr _=Sum.inr _ at h;cases h)
    lbl:=hG
    lbl_rev:=fun x=>by cases x with | inl d=>exact M.lbl_rev d | inr b=>cases b <;> simp[hG,hH]
    outer:=Sum.inr false
    hconn:=hC
    hgenus:=by
     rw[hF,hV];have hg:=M.hgenus;have hc:Fintype.card D'=Fintype.card M.D+2:=(by simp[D']);omega
    hinner:=fun x hx=>by
     cases x with
     | inr b=>exact absurd ((hj (Sum.inr b)).mpr trivial) hx
     | inl d=>
      have hd : ¬ M.face.SameCycle d M.outer:=fun h=>hx ((hj (Sum.inl d)).mpr h);have hL:=hs d hd;rw[List.map_id] at hL
      have hM:fN hw (Sum.inl d)=fN M.face d:=by
       have:=Zz List.length hL;simpa[fLl] using this
      have hB:fW hw hG (Sum.inl d)=fW M.face M.lbl d:=(by unfold fW;rw[hL,Ka];rfl);rw[hM,hB];exact M.hinner d hd }
 refine ⟨M',?_,?_⟩
 ·have h1:=M'.area_add_one;have h2:=M.area_add_one;change M'.area+1=nO hw at h1;omega
 ·unfold bdry fW;rw[ho];simp only [ZY,ZZ,Ka];change FreeGroup.mk ([p] ++ (fL M.face M.outer).map M.lbl ++ [iL p])=_;simp only [fGma,mSil]
lemma qZ {α β : Type*} [Fintype α] [Fintype β]
 (σ : Perm α) (τ : Perm β) :
 nO (Equiv.Perm.sumCongr σ τ)=nO σ+nO τ:=by
 have hb : ∀ n : ℤ,∀ u : α,((Equiv.Perm.sumCongr σ τ) ^ n) (Sum.inl u)=Sum.inl ((σ ^ n) u):=by
  intro n;induction n using Int.induction_on with
  | zero=>intro _;rfl
  | succ n ih=>
   intro u;rw[zpow_add,zpow_one,Zo,zpow_add,zpow_one,Zo];change ((Equiv.Perm.sumCongr σ τ) ^ (n : ℤ)) (Sum.inl (σ u))=_;exact ih (σ u)
  | pred n ih=>
   intro u;rw[zpow_sub,zpow_one,Zo,zpow_sub,zpow_one,Zo];change ((Equiv.Perm.sumCongr σ τ) ^ (-(n : ℤ))) (Sum.inl (σ⁻¹ u))=_;exact ih (σ⁻¹ u)
 have ha : ∀ n : ℤ,∀ u : β,((Equiv.Perm.sumCongr σ τ) ^ n) (Sum.inr u)=Sum.inr ((τ ^ n) u):=by
  intro n;induction n using Int.induction_on with
  | zero=>intro _;rfl
  | succ n ih=>
   intro u;rw[zpow_add,zpow_one,Zo,zpow_add,zpow_one,Zo];change ((Equiv.Perm.sumCongr σ τ) ^ (n : ℤ)) (Sum.inr (τ u))=_;exact ih (τ u)
  | pred n ih=>
   intro u;rw[zpow_sub,zpow_one,Zo,zpow_sub,zpow_one,Zo];change ((Equiv.Perm.sumCongr σ τ) ^ (-(n : ℤ))) (Sum.inr (τ⁻¹ u))=_;exact ih (τ⁻¹ u)
 let e:O (Equiv.Perm.sumCongr σ τ) ≃ O σ⊕O τ:=
  { toFun:=Quotient.lift (fun x=>match x with | Sum.inl d=>Sum.inl (mO σ d) | Sum.inr d=>Sum.inr (mO τ d))
     (fun a b hab=>by
      obtain ⟨k,hk⟩:=hab
      cases a with
      | inl u=>rw[hb] at hk;cases b with | inr _=>cases hk | inl v=>exact Zz Sum.inl (Zg ⟨k,Sum.inl.inj hk⟩)
      | inr u=>rw[ha] at hk;cases b with | inl _=>cases hk | inr v=>exact Zz Sum.inr (Zg ⟨k,Sum.inr.inj hk⟩))
    invFun:=fun s=>match s with
     | Sum.inl q=>Quotient.lift (fun d=>mO _ (Sum.inl d)) (fun a b hab=>by obtain ⟨k,hk⟩:=hab;exact Zg ⟨k,by rw[hb,hk]⟩) q
     | Sum.inr q=>Quotient.lift (fun d=>mO _ (Sum.inr d)) (fun a b hab=>by obtain ⟨k,hk⟩:=hab;exact Zg ⟨k,by rw[ha,hk]⟩) q
    left_inv:=fun q=>Quotient.inductionOn q fun x=>by cases x <;> rfl
    right_inv:=fun s=>by cases s with | inl q=>exact Quotient.inductionOn q fun _=>rfl | inr q=>exact Quotient.inductionOn q fun _=>rfl }
 unfold nO;exact (ZC e).trans Fintype.card_sum
def QF (M₁ M₂ : VCMap T L) :
 { M:VCMap T L // M.area=M₁.area+M₂.area∧M.bdry=M₁.bdry*M₂.bdry }:=by
 let D:=M₁.D⊕M₂.D;let rev:Perm D:=Equiv.Perm.sumCongr M₁.rev M₂.rev;let hu:Perm D:=Equiv.Perm.sumCongr M₁.face M₂.face;let x₁ : D:=Sum.inl (M₁.face.symm M₁.outer);let x₂ : D:=Sum.inr (M₂.face.symm M₂.outer);have hy:hu x₁=Sum.inl M₁.outer:=(by change Sum.inl (M₁.face (M₁.face.symm M₁.outer))=_;simp);have hz:hu x₂=Sum.inr M₂.outer:=(by change Sum.inr (M₂.face (M₂.face.symm M₂.outer))=_;simp);let face:Perm D:=swap (hu x₁) (hu x₂)*hu
 let lbl:D→Let:=fun x=>match x with | Sum.inl d=>M₁.lbl d | Sum.inr d=>M₂.lbl d
 have hne:hu x₁≠hu x₂:=by rw[hy,hz];simp
 have hf : ¬ hu.SameCycle x₁ x₂:=fun ⟨k,hk⟩=>by
  have ht : ∀ n : ℤ,∀ a:M₁.D,∃ b:M₁.D,(hu ^ n) (Sum.inl a)=Sum.inl b:=by
   intro n;induction n using Int.induction_on with
   | zero=>intro a;exact ⟨a,rfl⟩
   | succ n ih=>intro a;rw[zpow_add,zpow_one,Zo];exact ih (M₁.face a)
   | pred n ih=>intro a;rw[zpow_sub,zpow_one,Zo];exact ih (M₁.face⁻¹ a)
  obtain ⟨b,hb⟩:=ht k (M₁.face.symm M₁.outer);have hP:(hu ^ k) x₁=Sum.inl b:=hb;rw[hP] at hk
  have:Sum.inl b=(Sum.inr (M₂.face.symm M₂.outer):D):=hk
  cases this
 have hF0:nO hu=nO M₁.face+nO M₂.face:=
  qZ M₁.face M₂.face
 have hV0:nO (rev.trans hu)=nO (M₁.rev.trans M₁.face)+nO (M₂.rev.trans M₂.face):=by
  have h4:rev.trans hu=Equiv.Perm.sumCongr (M₁.rev.trans M₁.face) (M₂.rev.trans M₂.face):=(by ext x;cases x <;> rfl);rw[h4];exact qZ _ _
 have hF:nO face+1=nO hu:=
  qv hu fun h=>hf (
   Equiv.Perm.SameCycle.trans ⟨1,by simp⟩ (h.trans (Zl ⟨1,by simp⟩)))
 have hV:nO (rev.trans face)+1=nO (rev.trans hu):=by
  have hZ:rev.trans face=swap (hu x₁) (hu x₂)*(rev.trans hu):=(by ext z;simp[face,Zu]);rw[hZ]
  exact qv (rev.trans hu) fun ⟨k,hk⟩=>by
   have ht : ∀ n : ℤ,∀ a:M₁.D,∃ b:M₁.D,((rev.trans hu) ^ n) (Sum.inl a)=Sum.inl b:=by
    intro n;induction n using Int.induction_on with
    | zero=>intro a;exact ⟨a,rfl⟩
    | succ n ih=>intro a;rw[zpow_add,zpow_one,Zo];exact ih (M₁.face (M₁.rev a))
    | pred n ih=>
     intro a;rw[zpow_sub,zpow_one,Zo,Equiv.Perm.inv_def]
     have hO:(rev.trans hu).symm (Sum.inl a)=Sum.inl (M₁.rev (M₁.face.symm a)):=by
      change rev.symm (hu.symm (Sum.inl a))=_;have h1:hu.symm (Sum.inl a)=Sum.inl (M₁.face.symm a):=rfl;rw[h1];change Sum.inl (M₁.rev.symm (M₁.face.symm a))=_
      have h2:M₁.rev.symm (M₁.face.symm a)=M₁.rev (M₁.face.symm a):=
       M₁.rev.injective (by rw[Zv,M₁.rev_invol])
      rw[h2]
     rw[hO];exact ih (M₁.rev (M₁.face.symm a))
   rw[hy,hz] at hk;obtain ⟨b,hb⟩:=ht k M₁.outer;rw[hb] at hk;cases hk
 have hC:nC rev face=1:=by
  have hpos:0 < nC rev face:=Fintype.card_pos_iff.mpr ⟨mC rev face (Sum.inl M₁.outer)⟩
  have hle:nC rev face≤1:=by
   unfold nC;refine Fintype.card_le_one_iff.mpr fun c₁ c₂=>Quotient.inductionOn₂ c₁ c₂ fun a b=>?_
   apply Zg
   have hR : ∀ {x y z:D},(cS rev face).r x y→(cS rev face).r y z→(cS rev face).r x z:=
    fun h1 h2=>Ze _ _ _ h1 h2
   have hT : ∀ {x y:D},(cS rev face).r x y→(cS rev face).r y x:=
    fun h=>Zf _ _ h
   have hl:(cS rev face).r (Sum.inl M₁.outer) (Sum.inr M₂.outer):=by
    have h1:face x₁=Sum.inr M₂.outer:=(by simp[face,hz]);have h2:face x₂=Sum.inl M₁.outer:=(by simp[face,hy]);have hG:(cS rev face).r x₁ (Sum.inr M₂.outer):=(by rw[← h1];exact Zd _ _ (Or.inr rfl));have hsc2:(cS rev face).r x₂ (Sum.inl M₁.outer):=by rw[← h2];exact Zd _ _ (Or.inr rfl)
    have hq : ∀ (y:M₁.D) (k : ℕ),(∀ j < k,(M₁.face ^ j) M₁.outer≠M₁.face.symm M₁.outer)→
     (cS rev face).r (Sum.inl M₁.outer) (Sum.inl ((M₁.face ^ k) M₁.outer)):=by
     intro _ k;induction k with
     | zero=>intro _;exact Relation.EqvGen.refl _
     | succ k ih=>
      intro h6
      have hs:face (Sum.inl ((M₁.face ^ k) M₁.outer))=Sum.inl ((M₁.face ^ (k+1)) M₁.outer):=by
       have hJ:hu (Sum.inl ((M₁.face ^ k) M₁.outer))≠hu x₁:=fun h=>
        h6 k (Nat.lt_succ_self k) (M₁.face.injective (by simpa[hu,x₁] using Sum.inl.inj h))
       have hK:hu (Sum.inl ((M₁.face ^ k) M₁.outer))≠hu x₂:=(by rw[hz];intro h;change Sum.inl _=Sum.inr _ at h;cases h);change swap (hu x₁) (hu x₂) (hu (Sum.inl ((M₁.face ^ k) M₁.outer)))=_;rw[Zq hJ hK];change Sum.inl (M₁.face ((M₁.face ^ k) M₁.outer))=_;rw[← Zo,← ZU]
      exact hR (ih fun j hj=>h6 j (by omega)) (by rw[← hs];exact Zd _ _ (Or.inr rfl))
    have hM:(cS rev face).r (Sum.inl M₁.outer) x₁:=by
     have hm:=Qo M₁.face M₁.outer;have hZ:(M₁.face ^ (fN M₁.face M₁.outer-1)) M₁.outer=M₁.face.symm M₁.outer:=by apply M₁.face.injective;rw[← Zo,← ZU,Nat.sub_add_cancel hm,Qn,Zv]
     have h:=hq M₁.outer (fN M₁.face M₁.outer-1) fun j hj he=>by
      have:(M₁.face ^ (j+1)) M₁.outer=M₁.outer:=by rw[ZU,Zo,he,Zv]
      exact qQ M₁.face M₁.outer (Nat.succ_pos j) (by omega) this
     rwa [hZ] at h
    exact hR hM hG
   have ho : ∀ u v:M₁.D,(cS M₁.rev M₁.face).r u v→
    (cS rev face).r (Sum.inl u) (Sum.inl v):=by
    intro u v h3;induction h3 with
    | rel a b hab=>
     rcases hab with rfl | rfl
     ·exact Zd _ _ (Or.inl rfl)
     ·by_cases h:a=M₁.face.symm M₁.outer
      ·subst h
       have:M₁.face (M₁.face.symm M₁.outer)=M₁.outer:=Zv _ _
       rw[this];have h1:face x₁=Sum.inr M₂.outer:=(by simp[face,hz]);exact hR (by change (cS rev face).r x₁ _;rw[← h1];exact Zd _ _ (Or.inr rfl))
        (hT hl)
      ·have:face (Sum.inl a)=Sum.inl (M₁.face a):=by
        change swap (hu x₁) (hu x₂) (Sum.inl (M₁.face a))=_;rw[Zq (by rw[hy];intro he;exact h (by simp[← Sum.inl.inj he])) (by rw[hz];simp)]
       rw[← this];exact Zd _ _ (Or.inr rfl)
    | refl _=>exact Relation.EqvGen.refl _
    | symm _ _ _ ih=>exact hT ih
    | trans _ _ _ _ _ ih1 ih2=>exact hR ih1 ih2
   have hp : ∀ u v:M₂.D,(cS M₂.rev M₂.face).r u v→
    (cS rev face).r (Sum.inr u) (Sum.inr v):=by
    intro u v h3;induction h3 with
    | rel a b hab=>
     rcases hab with rfl | rfl
     ·exact Zd _ _ (Or.inl rfl)
     ·by_cases h:a=M₂.face.symm M₂.outer
      ·subst h
       have:M₂.face (M₂.face.symm M₂.outer)=M₂.outer:=Zv _ _
       rw[this];have h2:face x₂=Sum.inl M₁.outer:=(by simp[face,hy]);exact hR (by change (cS rev face).r x₂ _;rw[← h2];exact Zd _ _ (Or.inr rfl))
        hl
      ·have:face (Sum.inr a)=Sum.inr (M₂.face a):=by
        change swap (hu x₁) (hu x₂) (Sum.inr (M₂.face a))=_;rw[Zq (by rw[hy];simp) (by rw[hz];intro he;exact h (by simp[← Sum.inr.inj he]))]
       rw[← this];exact Zd _ _ (Or.inr rfl)
    | refl _=>exact Relation.EqvGen.refl _
    | symm _ _ _ ih=>exact hT ih
    | trans _ _ _ _ _ ih1 ih2=>exact hR ih1 ih2
   have hY : ∀ z:D,(cS rev face).r (Sum.inl M₁.outer) z:=fun z=>by
    cases z with
    | inl u=>exact ho M₁.outer u (Zh (Fintype.card_le_one_iff.mp M₁.hconn.le (mC _ _ M₁.outer) (mC _ _ u)))
    | inr u=>exact hR hl (hp M₂.outer u (Zh (Fintype.card_le_one_iff.mp M₂.hconn.le (mC _ _ M₂.outer) (mC _ _ u))))
   exact hR (hT (hY a)) (hY b)
  omega
 have hn:fL face (Sum.inl M₁.outer) =
  (fL M₁.face M₁.outer).map Sum.inl ++ (fL M₂.face M₂.outer).map Sum.inr:=by
  let l₁ : List D:=(fL M₁.face M₁.outer).map Sum.inl;let l₂ : List D:=(fL M₂.face M₂.outer).map Sum.inr;have hJ:l₁≠[]:=(by simp[l₁,fLe]);have hK:l₂≠[]:=(by simp[l₂,fLe]);have hX:(l₁ ++ l₂).Nodup:=List.nodup_append.mpr
   ⟨List.Nodup.map (fun _ _ h=>Sum.inl.inj h) (fLn _ _),
    List.Nodup.map (fun _ _ h=>Sum.inr.inj h) (fLn _ _),
    fun _ h1 _ h2 he=>by
     rcases List.mem_map.mp h1 with ⟨_,_,rfl⟩;rcases List.mem_map.mp h2 with ⟨_,_,rfl⟩;cases he⟩
  have hL:(fL M₁.face M₁.outer).getLast (fLe _ _)=M₁.face.symm M₁.outer:=(by apply M₁.face.injective;have:=faceList_getLast_head M₁.face M₁.outer;rw[faceList_head] at this;simpa using this);have hD:(fL M₂.face M₂.outer).getLast (fLe _ _)=M₂.face.symm M₂.outer:=by apply M₂.face.injective;have:=faceList_getLast_head M₂.face M₂.outer;rw[faceList_head] at this;simpa using this
  have hN:l₁.IsChain (fun a b=>b=face a):=by
   refine List.isChain_iff_getElem.mpr fun i hi=>?_
   simp only [l₁,ZV] at hi;simp only [l₁,Kg];have hs:=List.isChain_iff_getElem.mp (fLc M₁.face M₁.outer) i hi
   have hv:(fL M₁.face M₁.outer)[i+1]≠M₁.outer:=fun h=>by
    have h0:(fL M₁.face M₁.outer)[0]'(by omega)=M₁.outer:=by simp[fL]
    have:=(List.nodup_iff_injective_getElem.mp (fLn M₁.face M₁.outer))
     (a₁:=⟨i+1,by omega⟩) (a₂:=⟨0,by omega⟩) (h.trans h0.symm)
    have:=Zz Fin.val this;simp at this
   change Sum.inl _=swap (hu x₁) (hu x₂) (Sum.inl (M₁.face _));rw[← hs,Zq (by rw[hy];exact fun h=>hv (Sum.inl.inj h)) (by rw[hz];simp)]
  have hB:l₂.IsChain (fun a b=>b=face a):=by
   refine List.isChain_iff_getElem.mpr fun i hi=>?_
   simp only [l₂,ZV] at hi;simp only [l₂,Kg];have hs:=List.isChain_iff_getElem.mp (fLc M₂.face M₂.outer) i hi
   have hr:(fL M₂.face M₂.outer)[i+1]≠M₂.outer:=fun h=>by
    have h0:(fL M₂.face M₂.outer)[0]'(by omega)=M₂.outer:=by simp[fL]
    have:=(List.nodup_iff_injective_getElem.mp (fLn M₂.face M₂.outer))
     (a₁:=⟨i+1,by omega⟩) (a₂:=⟨0,by omega⟩) (h.trans h0.symm)
    have:=Zz Fin.val this;simp at this
   change Sum.inr _=swap (hu x₁) (hu x₂) (Sum.inr (M₂.face _));rw[← hs,Zq (by rw[hy];simp) (by rw[hz];exact fun h=>hr (Sum.inr.inj h))]
  have hW:(l₁ ++ l₂).IsChain (fun a b=>b=face a):=List.isChain_append.mpr ⟨hN,hB,fun a ha b hb=>by
   have hU:a=x₁:=by
    rw[List.getLast?_eq_some_getLast hJ] at ha
    have:=Option.some.inj ha.symm
    simp[this,l₁,List.getLast_map,hL,x₁]
   have h5:b=Sum.inr M₂.outer:=by
    rw[List.head?_eq_some_head hK] at hb
    have:=Option.some.inj hb.symm
    simp[this,l₂,List.head_map,faceList_head]
   rw[hU,h5];simp[face,hz]⟩
  have hS:face ((l₁ ++ l₂).getLast (List.append_ne_nil_of_left_ne_nil hJ _)) =
   (l₁ ++ l₂).head (List.append_ne_nil_of_left_ne_nil hJ _):=by
   rw[List.getLast_append_of_ne_nil _ hK,List.head_append_of_ne_nil hJ]
   have:l₂.getLast hK=x₂:=by simp[l₂,List.getLast_map,hD,x₂]
   rw[this];simp[face,hy,l₁,List.head_map,faceList_head]
  have hA:=QH face (l₁ ++ l₂) (List.append_ne_nil_of_left_ne_nil hJ _) hX hW hS;have hQ:(l₁ ++ l₂).head (List.append_ne_nil_of_left_ne_nil hJ _)=Sum.inl M₁.outer:=(by rw[List.head_append_of_ne_nil hJ];simp[l₁,List.head_map,faceList_head]);rwa [hQ] at hA
 have hh : ∀ d:M₁.D,¬ M₁.face.SameCycle d M₁.outer→
  fL face (Sum.inl d)=(fL M₁.face d).map Sum.inl:=by
  intro d hd
  have hI : ∀ k : ℕ,(face ^ k) (Sum.inl d)=Sum.inl ((M₁.face ^ k) d):=by
   intro k;induction k with
   | zero=>rfl
   | succ k ih=>
    rw[ZU,Zo,ih,ZU,Zo];change swap (hu x₁) (hu x₂) (Sum.inl (M₁.face ((M₁.face ^ k) d)))=_;have h1:M₁.face ((M₁.face ^ k) d)≠M₁.outer:=fun h=>hd ⟨((k+1 : ℕ) : ℤ),by rw[zpow_natCast,ZU,Zo,h]⟩;exact Zq (by rw[hy];exact fun h=>h1 (Sum.inl.inj h)) (by rw[hz];simp)
  have hH:fN face (Sum.inl d)=fN M₁.face d:=
   q5 face M₁.face (Sum.inl d) d fun k=>by rw[hI];exact ⟨Sum.inl.inj,Zz Sum.inl⟩
  apply List.ext_getElem
  ·simp[fLl,hH]
  ·intro i h1 h2;simp only [fL,Kg,List.getElem_range];exact hI i
 have hg : ∀ d:M₂.D,¬ M₂.face.SameCycle d M₂.outer→
  fL face (Sum.inr d)=(fL M₂.face d).map Sum.inr:=by
  intro d hd
  have hI : ∀ k : ℕ,(face ^ k) (Sum.inr d)=Sum.inr ((M₂.face ^ k) d):=by
   intro k;induction k with
   | zero=>rfl
   | succ k ih=>
    rw[ZU,Zo,ih,ZU,Zo];change swap (hu x₁) (hu x₂) (Sum.inr (M₂.face ((M₂.face ^ k) d)))=_;have h2:M₂.face ((M₂.face ^ k) d)≠M₂.outer:=fun h=>hd ⟨((k+1 : ℕ) : ℤ),by rw[zpow_natCast,ZU,Zo,h]⟩;exact Zq (by rw[hy];simp) (by rw[hz];exact fun h=>h2 (Sum.inr.inj h))
  have hH:fN face (Sum.inr d)=fN M₂.face d:=
   q5 face M₂.face (Sum.inr d) d fun k=>by rw[hI];exact ⟨Sum.inr.inj,Zz Sum.inr⟩
  apply List.ext_getElem
  ·simp[fLl,hH]
  ·intro i h1 h2;simp only [fL,Kg,List.getElem_range];exact hI i
 let M:VCMap T L:=
  { D:=D
    rev:=rev
    face:=face
    rev_invol:=fun x=>by cases x with | inl d=>exact Zz Sum.inl (M₁.rev_invol d) | inr d=>exact Zz Sum.inr (M₂.rev_invol d)
    rev_ne:=fun x=>by cases x with | inl d=>exact fun h=>M₁.rev_ne d (Sum.inl.inj h) | inr d=>exact fun h=>M₂.rev_ne d (Sum.inr.inj h)
    lbl:=lbl
    lbl_rev:=fun x=>by cases x with | inl d=>exact M₁.lbl_rev d | inr d=>exact M₂.lbl_rev d
    outer:=Sum.inl M₁.outer
    hconn:=hC
    hgenus:=by
     have hg1:=M₁.hgenus;have hg2:=M₂.hgenus;obtain ⟨E₁,hE₁⟩:=eCi M₁.rev M₁.rev_invol M₁.rev_ne;obtain ⟨E₂,hE₂⟩:=eCi M₂.rev M₂.rev_invol M₂.rev_ne;have hc:Fintype.card D=Fintype.card M₁.D+Fintype.card M₂.D:=(by simp[D]);omega
    hinner:=fun x hx=>by
     cases x with
     | inl d=>
      have hd : ¬ M₁.face.SameCycle d M₁.outer:=fun h=>hx (by
       have hm:(Sum.inl d:D)∈fL face (Sum.inl M₁.outer):=by rw[hn];exact List.mem_append_left _ (Ke ((mFL _ _ _).mpr h.symm))
       exact ((mFL _ _ _).mp hm).symm)
      have hm:=hh d hd;refine ⟨by have:=Zz List.length hm;rw[fLl,ZV,fLl] at this;rw[this];exact (M₁.hinner d hd).1,?_⟩
      have hw:fW face lbl (Sum.inl d)=fW M₁.face M₁.lbl d:=(by unfold fW;rw[hm,Ka];rfl);rw[hw];exact (M₁.hinner d hd).2
     | inr d=>
      have hd : ¬ M₂.face.SameCycle d M₂.outer:=fun h=>hx (by
       have hm:(Sum.inr d:D)∈fL face (Sum.inl M₁.outer):=by rw[hn];exact List.mem_append_right _ (Ke ((mFL _ _ _).mpr h.symm))
       exact ((mFL _ _ _).mp hm).symm)
      have hm:=hg d hd;refine ⟨by have:=Zz List.length hm;rw[fLl,ZV,fLl] at this;rw[this];exact (M₂.hinner d hd).1,?_⟩
      have hw:fW face lbl (Sum.inr d)=fW M₂.face M₂.lbl d:=(by unfold fW;rw[hm,Ka];rfl);rw[hw];exact (M₂.hinner d hd).2 }
 refine ⟨M,?_,?_⟩
 ·have h0:=M.area_add_one;have h1:=M₁.area_add_one;have h2:=M₂.area_add_one;change M.area+1=nO face at h0;omega
 ·unfold bdry fW;rw[hn,ZZ,fGma];simp only [Ka];rfl
def attachWord (M:VCMap T L):(w:List Let)→
 { M':VCMap T L // M'.area=M.area∧M'.bdry=FreeGroup.mk w*M.bdry*(FreeGroup.mk w)⁻¹ }
 | []=>⟨M,rfl,by change M.bdry=1*M.bdry*1⁻¹;group⟩
 | p :: ps=>
  let ⟨M1,ha1,hb1⟩:=M.attachWord ps;let ⟨M2,ha2,hb2⟩:=M1.attachStem p
  ⟨M2,ha2.trans ha1,by
   rw[hb2,hb1,show FreeGroup.mk (p :: ps)=FreeGroup.mk [p]*FreeGroup.mk ps by
    rw[← fGma];rfl]
   group⟩
noncomputable def ofOne (hL:0 < L) (hTnorm : ∀ r∈T,FreeGroup.norm r=L) (x:F) (hfac:iF T [x]) :
 { M:VCMap T L // M.area=1∧M.bdry=x }:=
 let r:=choose (hfac x (List.mem_singleton_self x));let hr:=(Z0 (hfac x (List.mem_singleton_self x))).1;let g:=choose (Z0 (hfac x (List.mem_singleton_self x))).2;let hcase:=Z0 (Z0 (hfac x (List.mem_singleton_self x))).2;let hrlen:r.toWord.length=L:=hTnorm r hr
 if hpos:x=g*r*g⁻¹ then
  let ⟨M0,ha0,hb0⟩:=Qx hL r.toWord hrlen (by
   rw[freeGroup_mk_toWord];exact fun y hy=>by
    rw[List.mem_singleton.mp hy];exact ⟨r,hr,1,Or.inl (by group)⟩)
  let ⟨M1,ha1,hb1⟩:=M0.attachWord g.toWord
  ⟨M1,ha1.trans ha0,by rw[hb1,hb0,freeGroup_mk_toWord,freeGroup_mk_toWord,hpos]⟩
 else
  let hneg:x=g*r⁻¹*g⁻¹:=hcase.resolve_left hpos;let u:=(r.toWord.map iL).reverse
  let hinv_eq : ∀ s:List Let,FreeGroup.mk (s.map iL).reverse=(FreeGroup.mk s)⁻¹:=fun s=>by
   induction s with
   | nil=>simp
   | cons a as ih=>
    simp only [ZY,Kp,fGma,ih,mSil]
    rw[show FreeGroup.mk (a :: as)=FreeGroup.mk [a]*FreeGroup.mk as by
     rw[← fGma];rfl];group
  let humk:FreeGroup.mk u=r⁻¹:=by rw[hinv_eq,freeGroup_mk_toWord]
  let ⟨M0,ha0,hb0⟩:=Qx hL u (by simp[u,hrlen]) (by
   rw[humk];exact fun y hy=>by
    rw[List.mem_singleton.mp hy];exact ⟨r,hr,1,Or.inr (by group)⟩)
  let ⟨M1,ha1,hb1⟩:=M0.attachWord g.toWord
  ⟨M1,ha1.trans ha0,by rw[hb1,hb0,humk,freeGroup_mk_toWord,hneg]⟩
noncomputable def ofFac (hL:0 < L) (hTnorm : ∀ r∈T,FreeGroup.norm r=L) :
 (l:List F)→1≤l.length→iF T l→
 { M:VCMap T L // M.area=l.length∧M.bdry=l.prod }
 | [],hl,_=>absurd hl (by simp)
 | [x],_,hfac=>by obtain ⟨M,ha,hb⟩:=ofOne hL hTnorm x hfac;exact ⟨M,by simpa using ha,by simpa using hb⟩
 | x :: y :: ys,_,hfac=>
  let ⟨M1,ha1,hb1⟩:=ofOne hL hTnorm x (fun z hz=>hfac z (by
   rw[List.mem_singleton.mp hz];exact List.mem_cons_self))
  let ⟨M2,ha2,hb2⟩:=ofFac hL hTnorm (y :: ys) (by simp) (fun z hz=>hfac z (Kf _ hz));let ⟨M,ha,hb⟩:=QF M1 M2
  ⟨M,by simp[ha,ha1,ha2];omega,by simp[hb,hb1,hb2]⟩
end VCMap
inductive Bary (α : Type) : Type
 | vm (d : α)
 | mv (d : α)
 | mc (d : α)
 | cm (d : α)
 | cv (d : α)
 | vc (d : α)
 deriving DecidableEq
instance instFintypeBary (α : Type) [Fintype α]:Fintype (Bary α):=
 let e:Bary α ≃ α⊕α⊕α⊕α⊕α⊕α:=
  { toFun:=fun x=>match x with
     | .vm d=>Sum.inl d
     | .mv d=>Sum.inr (Sum.inl d)
     | .mc d=>Sum.inr (Sum.inr (Sum.inl d))
     | .cm d=>Sum.inr (Sum.inr (Sum.inr (Sum.inl d)))
     | .cv d=>Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl d))))
     | .vc d=>Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr d))))
    invFun:=fun s=>match s with
     | Sum.inl d=>.vm d
     | Sum.inr (Sum.inl d)=>.mv d
     | Sum.inr (Sum.inr (Sum.inl d))=>.mc d
     | Sum.inr (Sum.inr (Sum.inr (Sum.inl d)))=>.cm d
     | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl d))))=>.cv d
     | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr d))))=>.vc d
    left_inv:=fun x=>by cases x <;> rfl
    right_inv:=fun s=>by
     rcases s with _ | _ | _ | _ | _ | _ <;> rfl }
 Fintype.ofEquiv _ e.symm
lemma card_Bary (α : Type) [Fintype α]:Fintype.card (Bary α)=6*Fintype.card α:=by
 let e:Bary α ≃ α⊕α⊕α⊕α⊕α⊕α:=
  { toFun:=fun x=>match x with
     | .vm d=>Sum.inl d
     | .mv d=>Sum.inr (Sum.inl d)
     | .mc d=>Sum.inr (Sum.inr (Sum.inl d))
     | .cm d=>Sum.inr (Sum.inr (Sum.inr (Sum.inl d)))
     | .cv d=>Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl d))))
     | .vc d=>Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr d))))
    invFun:=fun s=>match s with
     | Sum.inl d=>.vm d
     | Sum.inr (Sum.inl d)=>.mv d
     | Sum.inr (Sum.inr (Sum.inl d))=>.mc d
     | Sum.inr (Sum.inr (Sum.inr (Sum.inl d)))=>.cm d
     | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl d))))=>.cv d
     | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr d))))=>.vc d
    left_inv:=fun x=>by cases x <;> rfl
    right_inv:=fun s=>by
     rcases s with _ | _ | _ | _ | _ | _ <;> rfl }
 rw[ZC e];simp;omega
def bR (M:CMap):Perm (Bary M.D) where
 toFun:=fun x=>match x with
  | .vm d=>.mv (M.rev d)
  | .mv d=>.vm (M.rev d)
  | .mc d=>.cm d
  | .cm d=>.mc d
  | .cv d=>.vc (M.face.symm d)
  | .vc d=>.cv (M.face d)
 invFun:=fun x=>match x with
  | .vm d=>.mv (M.rev d)
  | .mv d=>.vm (M.rev d)
  | .mc d=>.cm d
  | .cm d=>.mc d
  | .cv d=>.vc (M.face.symm d)
  | .vc d=>.cv (M.face d)
 left_inv:=fun x=>by cases x <;> simp[M.rev_invol]
 right_inv:=fun x=>by cases x <;> simp[M.rev_invol]
def Qw (M:CMap):Perm (Bary M.D) where
 toFun:=fun x=>match x with
  | .vm d=>.mc d
  | .mc d=>.cv d
  | .cv d=>.vm d
  | .mv d=>.vc d
  | .vc d=>.cm d
  | .cm d=>.mv d
 invFun:=fun x=>match x with
  | .mc d=>.vm d
  | .cv d=>.mc d
  | .vm d=>.cv d
  | .vc d=>.mv d
  | .cm d=>.vc d
  | .mv d=>.cm d
 left_inv:=fun x=>by cases x <;> rfl
 right_inv:=fun x=>by cases x <;> rfl
def bM (M:CMap):CMap where
 D:=Bary M.D
 rev:=bR M
 face:=Qw M
 rev_invol:=fun x=>by cases x <;> simp[bR,M.rev_invol]
 rev_ne:=fun x=>by cases x <;> simp[bR]
def bV (M:CMap):Bary M.D→
 O (M.rev.trans M.face)⊕O M.rev⊕O M.face
 | .vm d=>Sum.inl (mO (M.rev.trans M.face) d)
 | .vc d=>Sum.inl (mO (M.rev.trans M.face) (M.rev d))
 | .mv d=>Sum.inr (Sum.inl (mO M.rev d))
 | .mc d=>Sum.inr (Sum.inl (mO M.rev d))
 | .cm d=>Sum.inr (Sum.inr (mO M.face d))
 | .cv d=>Sum.inr (Sum.inr (mO M.face d))
lemma bVs (M:CMap) (x:Bary M.D) :
 bV M (((bM M).rev.trans (bM M).face) x)=bV M x:=by
 cases x with
 | vm d=>
  change bV M (.vc (M.rev d))=bV M (.vm d);simp[bV,M.rev_invol]
 | vc d=>
  change bV M (.vm (M.face d))=bV M (.vc d);simp only [bV];congr 1;apply Zg
  exact Zl ⟨(1 : ℤ),by change M.face (M.rev (M.rev d))=M.face d;rw[M.rev_invol]⟩
 | mv d=>
  change bV M (.mc (M.rev d))=bV M (.mv d);simp only [bV];congr 2;exact Zg (Zl ⟨(1 : ℤ),by simp⟩)
 | mc d=>
  change bV M (.mv d)=bV M (.mc d);rfl
 | cm d=>
  change bV M (.cv d)=bV M (.cm d);rfl
 | cv d=>
  change bV M (.cm (M.face.symm d))=bV M (.cv d);simp only [bV];congr 2;exact Zg ⟨(1 : ℤ),by simp⟩
lemma QI (M:CMap) :
 nO (bM M).face=2*Fintype.card M.D:=by
 let ha:Bary M.D→M.D⊕M.D
  | .vm d | .mc d | .cv d=>Sum.inl d
  | .mv d | .vc d | .cm d=>Sum.inr d
 have hs : ∀ x:Bary M.D,ha (Qw M x)=ha x:=fun x=>by cases x <;> rfl
 have hb : ∀ x:Bary M.D,ha ((Qw M)⁻¹ x)=ha x:=fun x=>by cases x <;> rfl
 let e:O (bM M).face ≃ M.D⊕M.D:=
  { toFun:=Quotient.lift ha fun a b ⟨k,hk⟩=>by
     have hp : ∀ n : ℤ,∀ x:Bary M.D,ha ((Qw M ^ n) x)=ha x:=fun n=>by
      induction n using Int.induction_on with
      | zero=>intro _;rfl
      | succ n ih=>intro x;rw[zpow_add,zpow_one,Zo,ih];exact hs x
      | pred n ih=>intro x;rw[zpow_sub,zpow_one,Zo,ih];exact hb x
     have:=hp k a;change ((Qw M) ^ k) a=b at hk;rw[hk] at this;exact this.symm
    invFun:=fun s=>match s with
     | Sum.inl d=>mO (bM M).face (Bary.vm d)
     | Sum.inr d=>mO (bM M).face (Bary.mv d)
    left_inv:=fun q=>Quotient.inductionOn q fun x=>by
     cases x with
     | vm d=>rfl
     | mc d=>exact Zg ⟨(1 : ℤ),rfl⟩
     | cv d=>exact Zg ⟨(2 : ℤ),rfl⟩
     | mv d=>rfl
     | vc d=>exact Zg ⟨(1 : ℤ),rfl⟩
     | cm d=>exact Zg ⟨(2 : ℤ),rfl⟩
    right_inv:=fun s=>by cases s <;> rfl }
 unfold nO;exact (ZC e).trans (by simp;omega)
lemma qY (M:CMap) :
 nO ((bM M).rev.trans (bM M).face) =
  nO (M.rev.trans M.face)+nO M.rev+nO M.face:=by
 let bv:Perm (Bary M.D):=(bM M).rev.trans (bM M).face
 have ha : ∀ x:Bary M.D,bV M (bv⁻¹ x)=bV M x:=fun x=>by
  have:=bVs M (bv⁻¹ x)
  have hb:bv (bv⁻¹ x)=x:=Zv bv x;change bV M (bv (bv⁻¹ x))=bV M (bv⁻¹ x) at this;rw[hb] at this;exact this.symm
 let e:O bv ≃ O (M.rev.trans M.face)⊕O M.rev⊕O M.face:=
  { toFun:=Quotient.lift (bV M) fun a b ⟨k,hk⟩=>by
     have hp : ∀ n : ℤ,∀ x:Bary M.D,bV M ((bv ^ n) x)=bV M x:=by
      intro n;induction n using Int.induction_on with
      | zero=>intro _;rfl
      | succ n ih=>intro x;rw[zpow_add,zpow_one,Zo,ih];exact bVs M x
      | pred n ih=>intro x;rw[zpow_sub,zpow_one,Zo,ih];exact ha x
     have:=hp k a;change (bv ^ k) a=b at hk;rw[hk] at this;exact this.symm
    invFun:=fun s=>match s with
     | Sum.inl q=>Quotient.lift (fun d=>mO bv (Bary.vm d)) (fun a b hab=>by
      apply Zg
      obtain ⟨k,hk⟩:=pNe (M.rev.trans M.face) hab
      have hc : ∀ n : ℕ,bv.SameCycle (Bary.vm a) (Bary.vm (((M.rev.trans M.face) ^ n) a)):=fun n=>by
       induction n with
       | zero=>exact .rfl
       | succ n ih=>
        refine ih.trans ⟨(2 : ℤ),?_⟩
        rw[show ((M.rev.trans M.face) ^ (n+1)) a=(M.rev.trans M.face) (((M.rev.trans M.face) ^ n) a) by rw[ZU,Zo]]
        change Bary.vm (M.face (M.rev (((M.rev.trans M.face) ^ n) a)))=Bary.vm ((M.rev.trans M.face) (((M.rev.trans M.face) ^ n) a));rfl
      exact hk▸hc k) q
     | Sum.inr (Sum.inl q)=>Quotient.lift (fun d=>mO bv (Bary.mv d)) (fun a b hab=>by
      apply Zg
      obtain ⟨k,hk⟩:=pNe M.rev hab
      have hc : ∀ n : ℕ,bv.SameCycle (Bary.mv a) (Bary.mv ((M.rev ^ n) a)):=fun n=>by
       induction n with
       | zero=>exact .rfl
       | succ n ih=>
        refine ih.trans ⟨(2 : ℤ),?_⟩
        rw[show (M.rev ^ (n+1)) a=M.rev ((M.rev ^ n) a) by rw[ZU,Zo]]
        rfl
      exact hk▸hc k) q
     | Sum.inr (Sum.inr q)=>Quotient.lift (fun d=>mO bv (Bary.cm d)) (fun a b hab=>by
      apply Zg
      obtain ⟨k,hk⟩:=pNe M.face hab
      have hc : ∀ n : ℕ,bv.SameCycle (Bary.cm a) (Bary.cm ((M.face ^ n) a)):=fun n=>by
       induction n with
       | zero=>exact .rfl
       | succ n ih=>
        refine ih.trans (Zl ⟨(2 : ℤ),?_⟩)
        rw[show (M.face ^ (n+1)) a=M.face ((M.face ^ n) a) by rw[ZU,Zo]]
        change Bary.cm (M.face.symm (M.face _))=_;simp
      exact hk▸hc k) q
    left_inv:=fun q=>Quotient.inductionOn q fun x=>by
     cases x with
     | vm d=>rfl
     | vc d=>
      apply Zg
      exact ⟨(1 : ℤ),by change Bary.vc (M.rev (M.rev d))=Bary.vc d;rw[M.rev_invol]⟩
     | mv d=>rfl
     | mc d=>
      apply Zg
      exact Zl ⟨(1 : ℤ),rfl⟩
     | cm d=>rfl
     | cv d=>
      apply Zg
      exact ⟨(1 : ℤ),rfl⟩
    right_inv:=fun s=>by
     rcases s with q | q | q <;> exact Quotient.inductionOn q fun _=>rfl }
 unfold nO;exact (ZC e).trans (by simp;omega)
lemma bNc (M:CMap) :
 nC (bM M).rev (bM M).face=nC M.rev M.face:=by
 let R:=cS M.rev M.face;let Rb:=cS (bM M).rev (bM M).face;let ha:Bary M.D→M.D
  | .vm d | .mv d | .mc d | .cm d | .cv d | .vc d=>d
 let e:Comp (bM M).rev (bM M).face ≃ Comp M.rev M.face:=
  { toFun:=Quotient.lift (fun x=>mC M.rev M.face (ha x)) fun a b hab=>by
     apply Zg
     induction hab with
     | rel u v huv=>
      rcases huv with rfl | rfl
      ·cases u with
       | vm d=>exact Zd d (M.rev d) (Or.inl rfl)
       | mv d=>exact Zd d (M.rev d) (Or.inl rfl)
       | mc d=>exact R.refl d
       | cm d=>exact R.refl d
       | cv d=>
        have h:R.r (M.face.symm d) (M.face (M.face.symm d)):=Zd _ _ (Or.inr rfl);rw[Zv] at h;exact R.symm h
       | vc d=>exact Zd d (M.face d) (Or.inr rfl)
      ·cases u <;> exact R.refl _
     | refl _=>exact R.refl _
     | symm _ _ _ ih=>exact R.symm ih
     | trans _ _ _ _ _ ih1 ih2=>exact R.trans ih1 ih2
    invFun:=Quotient.lift (fun d=>mC _ _ (Bary.vm d)) fun a b hab=>by
     apply Zg
     induction hab with
     | rel u v huv=>
      rcases huv with rfl | rfl
      ·have h1:Rb.r (Bary.vm u) (Bary.mv (M.rev u)):=Zd _ _ (Or.inl rfl);have h2:Rb.r (Bary.mv (M.rev u)) (Bary.vc (M.rev u)):=Zd _ _ (Or.inr rfl);have h3:Rb.r (Bary.vc (M.rev u)) (Bary.cm (M.rev u)):=Zd _ _ (Or.inr rfl);have h4:Rb.r (Bary.cm (M.rev u)) (Bary.mc (M.rev u)):=Zd _ _ (Or.inl rfl);have h5:Rb.r (Bary.mc (M.rev u)) (Bary.cv (M.rev u)):=Zd _ _ (Or.inr rfl);have h6:Rb.r (Bary.cv (M.rev u)) (Bary.vm (M.rev u)):=Zd _ _ (Or.inr rfl);exact Ze _ _ _ h1 (Ze _ _ _ h2 (Ze _ _ _ h3 (Ze _ _ _ h4 (Ze _ _ _ h5 h6))))
      ·have h1:Rb.r (Bary.vm u) (Bary.mc u):=Zd _ _ (Or.inr rfl);have h4:Rb.r (Bary.cv (M.face u)) (Bary.vc u):=(by have h:Rb.r (Bary.cv (M.face u)) (Bary.vc (M.face.symm (M.face u))):=Zd _ _ (Or.inl rfl);simpa using h);have h5:Rb.r (Bary.mc u) (Bary.cm u):=Zd _ _ (Or.inl rfl);have h6:Rb.r (Bary.cm u) (Bary.mv u):=Zd _ _ (Or.inr rfl);have h7:Rb.r (Bary.mv u) (Bary.vc u):=Zd _ _ (Or.inr rfl);have h8:Rb.r (Bary.cv (M.face u)) (Bary.vm (M.face u)):=Zd _ _ (Or.inr rfl);exact Ze _ _ _ h1 (Ze _ _ _ h5 (Ze _ _ _ h6 (Ze _ _ _ h7 (Ze _ _ _ (Zf _ _ h4) h8))))
     | refl _=>exact Rb.refl _
     | symm _ _ _ ih=>exact Rb.symm ih
     | trans _ _ _ _ _ ih1 ih2=>exact Rb.trans ih1 ih2
    left_inv:=fun q=>Quotient.inductionOn q fun x=>by
     apply Zg
     cases x with
     | vm d=>exact Rb.refl _
     | mc d=>exact Zd (Bary.vm d) (Bary.mc d) (Or.inr rfl)
     | cv d=>
      have h1:Rb.r (Bary.vm d) (Bary.mc d):=Zd _ _ (Or.inr rfl);have h2:Rb.r (Bary.mc d) (Bary.cv d):=Zd _ _ (Or.inr rfl);exact Ze _ _ _ h1 h2
     | vc d=>
      have h1:Rb.r (Bary.vm d) (Bary.mc d):=Zd _ _ (Or.inr rfl);have h2:Rb.r (Bary.mc d) (Bary.cm d):=Zd _ _ (Or.inl rfl);have h3:Rb.r (Bary.cm d) (Bary.mv d):=Zd _ _ (Or.inr rfl);have h4:Rb.r (Bary.mv d) (Bary.vc d):=Zd _ _ (Or.inr rfl);exact Ze _ _ _ h1 (Ze _ _ _ h2 (Ze _ _ _ h3 h4))
     | cm d=>
      have h1:Rb.r (Bary.vm d) (Bary.mc d):=Zd _ _ (Or.inr rfl);have h2:Rb.r (Bary.mc d) (Bary.cm d):=Zd _ _ (Or.inl rfl);exact Ze _ _ _ h1 h2
     | mv d=>
      have h1:Rb.r (Bary.vm d) (Bary.mc d):=Zd _ _ (Or.inr rfl);have h2:Rb.r (Bary.mc d) (Bary.cm d):=Zd _ _ (Or.inl rfl);have h3:Rb.r (Bary.cm d) (Bary.mv d):=Zd _ _ (Or.inr rfl);exact Ze _ _ _ h1 (Ze _ _ _ h2 h3)
    right_inv:=fun q=>Quotient.inductionOn q fun _=>rfl }
 unfold nC;exact ZC e
lemma bHg (M:CMap)
 (hG:nO M.face+nO (M.rev.trans M.face)=Fintype.card M.D / 2+2) :
 nO (bM M).face+nO ((bM M).rev.trans (bM M).face) =
  Fintype.card (bM M).D / 2+2:=by
 rw[QI,qY];change _=Fintype.card (Bary M.D) / 2+2;rw[card_Bary];obtain ⟨E,hE⟩:=eCi M.rev M.rev_invol M.rev_ne
 have hrev_orb:nO M.rev=E:=by
  classical
  have ha:=qT M.rev
  have h2 : ∀ d:M.D,fN M.rev d=2:=fun d=>by
   have hle:fN M.rev d≤2:=by
    by_contra hb;push Not at hb
    exact qQ M.rev d (by omega) hb (by rw[pow_two];exact M.rev_invol d)
   have hne1:fN M.rev d≠1:=fun h1=>M.rev_ne d ((q3 M.rev d).mp h1);have hpos:=Qo M.rev d;omega
  have hs : ∑ q:O M.rev,fN M.rev q.out=∑ _q:O M.rev,2:=
   Finset.sum_congr rfl fun q _=>h2 q.out
  rw[hs,Finset.sum_const,smul_eq_mul,card_univ] at ha;unfold nO;omega
 omega
theorem cAc (G:CMap)
 (hconn:nC G.rev G.face=1)
 (hgenus:nO G.face+nO (G.rev.trans G.face)=Fintype.card G.D / 2+2)
 {k : ℕ} [NeZero k] (hk: 2 ≤ k) (γ : Fin k→G.D)
 (hγ_inj:Function.Injective γ)
 (hγ_norev : ∀ i j:Fin k,γ i≠G.rev (γ j))
 (hγ_chain : ∀ i:Fin k,SameCycle (G.rev.trans G.face) (γ i) (G.rev (γ (i-1))))
 (hγ_vdist : ∀ i j:Fin k,SameCycle (G.rev.trans G.face) (γ i) (γ j)→i=j) :
 ∃ (L:G.D→Prop),
  (∀ d,L (G.face d)↔L d)∧
  (∀ d,(∀ i:Fin k,d≠γ i∧d≠G.rev (γ i))→(L (G.rev d)↔L d))∧
  (∀ i:Fin k,L (γ i)∧¬ L (G.rev (γ i))):=by
 classical
 have:NeZero k:=⟨by omega⟩
 let D':=G.D⊕(Fin k×Bool)
 let hL:D'→D':=fun x=>match x with
  | Sum.inl d=>
   if h1 : ∃ i:Fin k,d=γ i then Sum.inr (choose h1,false)
   else if h2 : ∃ i:Fin k,d=G.rev (γ i) then Sum.inr (choose h2,true)
   else Sum.inl (G.rev d)
  | Sum.inr (i,false)=>Sum.inl (γ i)
  | Sum.inr (i,true)=>Sum.inl (G.rev (γ i))
 have hTγ : ∀ i:Fin k,hL (Sum.inl (γ i))=Sum.inr (i,false):=fun i=>by have h1 : ∃ j:Fin k,γ i=γ j:=⟨i,rfl⟩;simp only [hL,dif_pos h1];congr 2;exact (hγ_inj (Z0 h1)).symm
 have hJγ : ∀ i:Fin k,hL (Sum.inl (G.rev (γ i)))=Sum.inr (i,true):=fun i=>by have h1 : ¬ ∃ j:Fin k,G.rev (γ i)=γ j:=fun ⟨j,hj⟩=>hγ_norev j i hj.symm;have h2 : ∃ j:Fin k,G.rev (γ i)=G.rev (γ j):=⟨i,rfl⟩;simp only [hL,dif_neg h1,dif_pos h2];congr 2;exact (hγ_inj (G.rev.injective (Z0 h2))).symm
 have ho : ∀ d:G.D,(∀ i:Fin k,d≠γ i∧d≠G.rev (γ i))→
  hL (Sum.inl d)=Sum.inl (G.rev d):=fun d hd=>by
  have h1 : ¬ ∃ i:Fin k,d=γ i:=fun ⟨i,hi⟩=>(hd i).1 hi;have h2 : ¬ ∃ i:Fin k,d=G.rev (γ i):=fun ⟨i,hi⟩=>(hd i).2 hi;simp[hL,h1,h2]
 have hg : ∀ x:D',hL (hL x)=x:=fun x=>by
  cases x with
  | inr p=>
   rcases p with ⟨i,b⟩
   cases b with
   | false=>exact hTγ i
   | true=>exact hJγ i
  | inl d=>
   by_cases h1 : ∃ i:Fin k,d=γ i
   ·rcases h1 with ⟨i,rfl⟩;rw[hTγ]
   ·by_cases h2 : ∃ i:Fin k,d=G.rev (γ i)
    ·rcases h2 with ⟨i,rfl⟩;rw[hJγ]
    ·have hd : ∀ i:Fin k,d≠γ i∧d≠G.rev (γ i):=
      fun i=>⟨fun h=>h1 ⟨i,h⟩,fun h=>h2 ⟨i,h⟩⟩
     have h6 : ∀ i:Fin k,G.rev d≠γ i∧G.rev d≠G.rev (γ i):=fun i=>
      ⟨fun h=>(hd i).2 (by rw[← G.rev_invol d,h]),
       fun h=>(hd i).1 (G.rev.injective h)⟩
     rw[ho d hd,ho (G.rev d) h6,G.rev_invol]
 let hY:Perm D':=
  { toFun:=hL,invFun:=hL,left_inv:=hg,right_inv:=hg }
 have hw : ∀ x:D',hY x≠x:=fun x=>by
  cases x with
  | inr p=>rcases p with ⟨i,b⟩;cases b <;> simp[hY,hL]
  | inl d=>
   by_cases h1 : ∃ i:Fin k,d=γ i
   ·rcases h1 with ⟨i,rfl⟩;change hL (Sum.inl (γ i))≠Sum.inl (γ i);rw[hTγ];simp
   ·by_cases h2 : ∃ i:Fin k,d=G.rev (γ i)
    ·rcases h2 with ⟨i,rfl⟩;change hL (Sum.inl (G.rev (γ i)))≠Sum.inl (G.rev (γ i));rw[hJγ];simp
    ·change hL (Sum.inl d)≠Sum.inl d;rw[ho d (fun i=>⟨fun h=>h1 ⟨i,h⟩,fun h=>h2 ⟨i,h⟩⟩)];exact fun h=>G.rev_ne d (Sum.inl.inj h)
 let hV:Perm D':=
  { toFun:=fun x=>match x with
     | Sum.inl d=>Sum.inl (G.face d)
     | Sum.inr (i,false)=>Sum.inr (i-1,false)
     | Sum.inr (i,true)=>Sum.inr (i+1,true)
    invFun:=fun x=>match x with
     | Sum.inl d=>Sum.inl (G.face.symm d)
     | Sum.inr (i,false)=>Sum.inr (i+1,false)
     | Sum.inr (i,true)=>Sum.inr (i-1,true)
    left_inv:=fun x=>by cases x with | inl d=>simp | inr p=>rcases p with ⟨i,b⟩;cases b <;> simp
    right_inv:=fun x=>by cases x with | inl d=>simp | inr p=>rcases p with ⟨i,b⟩;cases b <;> simp }
 let G':CMap:={ D:=D',rev:=hY,face:=hV,rev_invol:=hg,rev_ne:=hw }
 have hF':nO hV=nO G.face+2:=by
  have hI : ∀ n : ℤ,∀ d:G.D,(hV ^ n) (Sum.inl d)=Sum.inl ((G.face ^ n) d):=by
   intro n;induction n using Int.induction_on with
   | zero=>intro _;rfl
   | succ n ih=>intro d;rw[zpow_add,zpow_one,Zo,zpow_add,zpow_one,Zo];exact ih (G.face d)
   | pred n ih=>intro d;rw[zpow_sub,zpow_one,Zo,zpow_sub,zpow_one,Zo];exact ih (G.face⁻¹ d)
  have hB : ∀ n : ℤ,∀ i:Fin k,∃ j:Fin k,(hV ^ n) (Sum.inr (i,false))=Sum.inr (j,false):=by
   intro n;induction n using Int.induction_on with
   | zero=>intro i;exact ⟨i,rfl⟩
   | succ n ih=>intro i;rw[zpow_add,zpow_one,Zo];exact ih (i-1)
   | pred n ih=>intro i;rw[zpow_sub,zpow_one,Zo];exact ih (i+1)
  have hA : ∀ n : ℤ,∀ i:Fin k,∃ j:Fin k,(hV ^ n) (Sum.inr (i,true))=Sum.inr (j,true):=by
   intro n;induction n using Int.induction_on with
   | zero=>intro i;exact ⟨i,rfl⟩
   | succ n ih=>intro i;rw[zpow_add,zpow_one,Zo];exact ih (i+1)
   | pred n ih=>intro i;rw[zpow_sub,zpow_one,Zo];exact ih (i-1)
  let e:O hV ≃ O G.face⊕Bool:=
   { toFun:=Quotient.lift (fun x=>match x with
      | Sum.inl d=>Sum.inl (mO G.face d)
      | Sum.inr (_,b)=>Sum.inr b)
      (fun a b ham=>by
       obtain ⟨n,hn⟩:=ham
       cases a with
       | inl da=>
        rw[hI] at hn
        cases b with
        | inr _=>cases hn
        | inl db=>exact Zz Sum.inl (Quotient.sound (s:=Qt G.face) ⟨n,Sum.inl.inj hn⟩)
       | inr pa=>
        rcases pa with ⟨ia,ba⟩;cases ba with
        | false=>
         obtain ⟨j,hj⟩:=hB n ia;rw[hj] at hn
         cases b with | inl _=>cases hn | inr pb=>rcases pb with ⟨_,bb⟩;cases hn;rfl
        | true=>
         obtain ⟨j,hj⟩:=hA n ia;rw[hj] at hn
         cases b with | inl _=>cases hn | inr pb=>rcases pb with ⟨_,bb⟩;cases hn;rfl)
     invFun:=fun s=>match s with
      | Sum.inl q=>Quotient.lift (fun d=>mO hV (Sum.inl d))
       (fun a b ham=>by obtain ⟨n,hn⟩:=ham;exact Zg ⟨n,by rw[hI,hn]⟩) q
      | Sum.inr b=>mO hV (Sum.inr (0,b))
     left_inv:=fun q=>Quotient.inductionOn q fun x=>by
      cases x with
      | inl d=>rfl
      | inr p=>
       rcases p with ⟨i,b⟩;apply Zg
       cases b with
       | false=>
        have hp : ∀ m : ℕ,(hV ^ m) (Sum.inr (0,false))=Sum.inr (-Fin.ofNat k m,false):=by
         intro m;induction m with
         | zero=>change Sum.inr (0,false)=Sum.inr (-0,false);simp
         | succ m ih=>rw[ZU,Zo,ih];change Sum.inr (-Fin.ofNat k m-1,false)=_;congr 2;have h1:Fin.ofNat k (m+1)=Fin.ofNat k m+1:=Fin.ext (by simp[Fin.val_add,Nat.add_mod]);rw[h1,sub_eq_add_neg,neg_add]
        exact ⟨(((-i).1 : ℕ) : ℤ),by rw[zpow_natCast,hp];congr 2;apply Fin.ext;simp⟩
       | true=>
        have hp : ∀ m : ℕ,(hV ^ m) (Sum.inr (0,true))=Sum.inr (Fin.ofNat k m,true):=by
         intro m;induction m with
         | zero=>rfl
         | succ m ih=>rw[ZU,Zo,ih];change Sum.inr (Fin.ofNat k m+1,true)=_;congr 2;apply Fin.ext;simp[Fin.val_add,Nat.add_mod]
        exact ⟨((i.1 : ℕ) : ℤ),by rw[zpow_natCast,hp];congr 2;apply Fin.ext;simp⟩
     right_inv:=fun s=>by cases s with | inl q=>exact Quotient.inductionOn q fun _=>rfl | inr b=>cases b <;> rfl }
  unfold nO;exact (ZC e).trans (by simp)
 have hV':nO (hY.trans hV)=nO (G.rev.trans G.face)+k:=by
  let v:Perm G.D:=G.rev.trans G.face;let v':Perm D':=hY.trans hV
  let vs : ℕ→Perm G.D:=fun m=>
   Nat.rec v (fun r σ=>
    if hm:r < k then
     let i:Fin k:=⟨r,hm⟩
     swap (v (γ i)) (v (G.rev (γ (i-1)))) * σ
    else σ) m
  have hu : ∀ m : ℕ,vs (m+1) =
   if hm:m < k then swap (v (γ ⟨m,hm⟩)) (v (G.rev (γ (⟨m,hm⟩-1))))*vs m else vs m:=fun _=>rfl
  have hq : ∀ m : ℕ,∀ x:G.D,
   (∀ i:Fin k,i.1 < m→¬ v.SameCycle x (γ i))→(vs m) x=v x:=by
   intro m;induction m with
   | zero=>intro _ _;rfl
   | succ m ih=>
    intro x hx;rw[hu]
    split_ifs with hm
    ·let i:Fin k:=⟨m,hm⟩
     have h1:v x≠v (γ i):=fun h=>hx i (Nat.lt_succ_self m) (by rw[v.injective h])
     have h2:v x≠v (G.rev (γ (i-1))):=fun h=>
      hx i (Nat.lt_succ_self m) (by rw[v.injective h];exact Zl (hγ_chain i))
     rw[Zo,ih x (fun j hj=>hx j (by omega)),Zq h1 h2]
    ·exact ih x (fun j hj=>hx j (by omega))
  have hD : ∀ m : ℕ,∀ i:Fin k,i.1≥m→
   ∀ x:G.D,v.SameCycle x (γ i)→(vs m).SameCycle x (γ i):=by
   intro m;induction m with
   | zero=>intro _ _ _ h;exact h
   | succ m ih=>
    intro i hi x hag
    have h3 : ∀ y:G.D,v.SameCycle y (γ i)→(vs (m+1)) y=(vs m) y:=fun y hy=>by
     rw[hu]
     split_ifs with hm
     ·let j:Fin k:=⟨m,hm⟩
      have hK:j≠i:=fun h=>by have:=Zz Fin.val h;dsimp[j] at this;omega
      have hh : ¬ v.SameCycle y (γ j):=fun h=>hK (hγ_vdist j i (h.symm.trans hy))
      have haa:(vs m) y=v y:=hq m y (fun l hl h=>by
       have hM:l≠i:=fun he=>by subst he;omega
       exact hM (hγ_vdist l i (h.symm.trans hy)))
      rw[Zo,haa];have h1:v y≠v (γ j):=fun h=>hh (by rw[v.injective h]);have h2:v y≠v (G.rev (γ (j-1))):=fun h=>hh (by rw[v.injective h];exact (hγ_chain j).symm);rw[Zq h1 h2]
     ·rfl
    have haf:(vs m).SameCycle x (γ i):=ih i (by omega) x hag;obtain ⟨n,hn⟩:=pNe (vs m) haf
    have hF : ∀ y:G.D,v.SameCycle y (γ i)→v.SameCycle ((vs m) y) (γ i):=fun y hy=>by
     have:(vs m) y=v y:=hq m y (fun l hl h=>by
      have:l≠i:=fun he=>by subst he;omega
      exact this (hγ_vdist l i (h.symm.trans hy)))
     rw[this];exact (Zl ⟨(1 : ℤ),by simp⟩).trans hy
    have h0 : ∀ r : ℕ,((vs (m+1)) ^ r) x=((vs m) ^ r) x∧v.SameCycle (((vs m) ^ r) x) (γ i):=fun r=>by
     induction r with
     | zero=>exact ⟨rfl,hag⟩
     | succ r ihr=>
      rw[ZU,Zo,ZU,Zo,ihr.1];exact ⟨h3 _ ihr.2,hF _ ihr.2⟩
    exact ⟨(n : ℤ),by rw[zpow_natCast,(h0 n).1,hn]⟩
  have hC : ∀ m : ℕ,m≤k→nO (vs m)=nO v+m:=by
   intro m;induction m with
   | zero=>intro _;simp[vs]
   | succ m ih=>
    intro hm;have haq:m < k:=(by omega);let i:Fin k:=⟨m,haq⟩
    have had:(vs m).SameCycle (v (γ i)) (v (G.rev (γ (i-1)))):=by
     have h1:(vs m).SameCycle (v (γ i)) (γ i):=hD m i (by dsimp[i];omega) _ (Zl ⟨(1 : ℤ),by simp⟩);have h2:(vs m).SameCycle (v (G.rev (γ (i-1)))) (γ i):=hD m i (by dsimp[i];omega) _
      ((Zl ⟨(1 : ℤ),by simp⟩).trans (hγ_chain i).symm)
     exact h1.trans h2.symm
    have haj:v (γ i)≠v (G.rev (γ (i-1))):=fun h=>hγ_norev i (i-1) (v.injective h);have hR:nO (vs (m+1))=nO (vs m)+1:=(by rw[hu,dif_pos haq];exact qz (vs m) haj had);rw[hR,ih (by omega)];omega
  have hG : ∀ x:G.D,
   (vs k) x =
    if h1 : ∃ i:Fin k,v x=v (γ i) then v (G.rev (γ (choose h1-1)))
    else if h2 : ∃ i:Fin k,v x=v (G.rev (γ (i-1))) then v (γ (choose h2))
    else v x:=by
   have h4 : ∀ m : ℕ,m≤k→∀ x:G.D,
    (vs m) x =
     if h1 : ∃ i:Fin k,i.1 < m∧v x=v (γ i) then v (G.rev (γ (choose h1-1)))
     else if h2 : ∃ i:Fin k,i.1 < m∧v x=v (G.rev (γ (i-1))) then v (γ (choose h2))
     else v x:=by
    intro m;induction m with
    | zero=>intro _ x;simp[vs]
    | succ m ih=>
     intro hm x;have haq:m < k:=(by omega);let i0:Fin k:=⟨m,haq⟩;rw[hu,dif_pos haq,Zo,ih (by omega) x]
     have hz : ∀ (i j:Fin k),i≠j→v (γ i)≠v (γ j)∧v (γ i)≠v (G.rev (γ (j-1)))∧
      v (G.rev (γ (i-1)))≠v (G.rev (γ (j-1))):=fun i j hij=>
      ⟨fun h=>hij (hγ_inj (v.injective h)),
       fun h=>hij (hγ_vdist i j (by rw[v.injective h];exact (hγ_chain j).symm)),
       fun h=>hij (by
        have h1:=hγ_chain i;have h2:=hγ_chain j
        rw[v.injective h] at h1;exact hγ_vdist i j (h1.trans h2.symm))⟩
     have hne_pair:v (γ i0)≠v (G.rev (γ (i0-1))):=fun h=>hγ_norev i0 (i0-1) (v.injective h)
     by_cases h1 : ∃ i:Fin k,i.1 < m∧v x=v (γ i)
     ·rcases h1 with ⟨i,hi,hag⟩
      have h8 : ∃ j:Fin k,j.1 < m+1∧v x=v (γ j):=⟨i,by omega,hag⟩
      have hW:choose (⟨i,hi,hag⟩ : ∃ i:Fin k,i.1 < m∧v x=v (γ i))=i:=
       hγ_inj (v.injective ((Z0 (⟨i,hi,hag⟩ : ∃ i:Fin k,i.1 < m∧v x=v (γ i))).2.symm.trans hag))
      have hN:choose h8=i:=
       hγ_inj (v.injective ((Z0 h8).2.symm.trans hag))
      rw[dif_pos ⟨i,hi,hag⟩,dif_pos h8,hW,hN]
      have hd:=hz i0 i (fun h=>by have:=Zz Fin.val h;dsimp[i0] at this;omega)
      rw[Zq hd.2.1.symm hd.2.2.symm]
     ·by_cases h2 : ∃ i:Fin k,i.1 < m∧v x=v (G.rev (γ (i-1)))
      ·rcases h2 with ⟨i,hi,hag⟩
       have h8 : ¬ ∃ j:Fin k,j.1 < m+1∧v x=v (γ j):=fun ⟨j,hj,hxj⟩=>
        hγ_norev j (i-1) (v.injective (hxj.symm.trans hag))
       have hai : ∃ j:Fin k,j.1 < m+1∧v x=v (G.rev (γ (j-1))):=⟨i,by omega,hag⟩
       have hW:choose (⟨i,hi,hag⟩ : ∃ i:Fin k,i.1 < m∧v x=v (G.rev (γ (i-1))))=i:=by
        have:=(Z0 (⟨i,hi,hag⟩ : ∃ i:Fin k,i.1 < m∧v x=v (G.rev (γ (i-1))))).2.symm.trans hag
        have hs:=hγ_inj (G.rev.injective (v.injective this))
        exact by have:=Zz (·+ 1) hs;simp at this ⊢;exact this
       have hN:choose hai=i:=by
        have:=(Z0 hai).2.symm.trans hag
        have hs:=hγ_inj (G.rev.injective (v.injective this))
        exact by have:=Zz (·+ 1) hs;simp at this ⊢;exact this
       rw[dif_neg h1,dif_pos ⟨i,hi,hag⟩,dif_neg h8,dif_pos hai,hW,hN]
       have hae:=hz i0 i (fun h=>by have:=Zz Fin.val h;dsimp[i0] at this;omega)
       have h7:=hz i i0 (fun h=>by have:=Zz Fin.val h;dsimp[i0] at this;omega)
       exact Zq hae.1.symm h7.2.1
      ·rw[dif_neg h1,dif_neg h2]
       by_cases hak:v x=v (γ i0)
       ·have h8 : ∃ j:Fin k,j.1 < m+1∧v x=v (γ j):=⟨i0,by dsimp[i0];omega,hak⟩
        have hN:choose h8=i0:=
         hγ_inj (v.injective ((Z0 h8).2.symm.trans hak))
        have hap:swap (v (γ i0)) (v (G.rev (γ (i0-1)))) (v x)=v (G.rev (γ (i0-1))):=(by rw[hak,Zr]);rw[hap,dif_pos h8,hN]
       ·by_cases hal:v x=v (G.rev (γ (i0-1)))
        ·have h8 : ¬ ∃ j:Fin k,j.1 < m+1∧v x=v (γ j):=fun ⟨j,_,hxj⟩=>
          hγ_norev j (i0-1) (v.injective (hxj.symm.trans hal))
         have hai : ∃ j:Fin k,j.1 < m+1∧v x=v (G.rev (γ (j-1))):=⟨i0,by dsimp[i0];omega,hal⟩
         have hN:choose hai=i0:=by
          have:=(Z0 hai).2.symm.trans hal
          have hs:=hγ_inj (G.rev.injective (v.injective this))
          exact by have:=Zz (·+ 1) hs;simp at this ⊢;exact this
         have hap:swap (v (γ i0)) (v (G.rev (γ (i0-1)))) (v x)=v (γ i0):=(by rw[hal,Zs]);rw[hap,dif_neg h8,dif_pos hai,hN]
        ·have h8 : ¬ ∃ j:Fin k,j.1 < m+1∧v x=v (γ j):=fun ⟨j,hj,hxj⟩=>by
          by_cases h9:j.1 < m
          ·exact h1 ⟨j,h9,hxj⟩
          ·have:j=i0:=Fin.ext (by dsimp[i0];omega);exact hak (this▸hxj)
         have hai : ¬ ∃ j:Fin k,j.1 < m+1∧v x=v (G.rev (γ (j-1))):=fun ⟨j,hj,hxj⟩=>by
          by_cases h9:j.1 < m
          ·exact h2 ⟨j,h9,hxj⟩
          ·have:j=i0:=Fin.ext (by dsimp[i0];omega);exact hal (this▸hxj)
         rw[Zq hak hal,dif_neg h8,dif_neg hai]
   intro x;have h:=h4 k le_rfl x
   have hS:(∃ i:Fin k,i.1 < k∧v x=v (γ i))↔∃ i:Fin k,v x=v (γ i):=
    ⟨fun ⟨i,_,hi⟩=>⟨i,hi⟩,fun ⟨i,hi⟩=>⟨i,i.2,hi⟩⟩
   have hP:(∃ i:Fin k,i.1 < k∧v x=v (G.rev (γ (i-1))))↔∃ i:Fin k,v x=v (G.rev (γ (i-1))):=
    ⟨fun ⟨i,_,hi⟩=>⟨i,hi⟩,fun ⟨i,hi⟩=>⟨i,i.2,hi⟩⟩
   rw[h]
   by_cases p1 : ∃ i:Fin k,v x=v (γ i)
   ·have hah:=hS.mpr p1;rw[dif_pos hah,dif_pos p1];exact Zz (fun j=>v (G.rev (γ (j-1)))) (hγ_inj (v.injective ((Z0 hah).2.symm.trans (Z0 p1))))
   ·have hah : ¬ ∃ i:Fin k,i.1 < k∧v x=v (γ i):=fun h=>p1 (hS.mp h)
    rw[dif_neg hah,dif_neg p1]
    by_cases p2 : ∃ i:Fin k,v x=v (G.rev (γ (i-1)))
    ·have hac:=hP.mpr p2
     rw[dif_pos hac,dif_pos p2];congr 2;have hs:=hγ_inj (G.rev.injective (v.injective ((Z0 hac).2.symm.trans (Z0 p2))))
     exact by have:=Zz (·+ 1) hs;simp at this ⊢
    ·have hac : ¬ ∃ i:Fin k,i.1 < k∧v x=v (G.rev (γ (i-1))):=fun h=>p2 (hP.mp h);rw[dif_neg hac,dif_neg p2]
  let φ : D'→G.D:=fun x=>match x with
   | Sum.inl d=>d
   | Sum.inr (i,false)=>γ (i+1)
   | Sum.inr (i,true)=>G.rev (γ (i-1))
  have ht : ∀ x:D',
   (vs k).SameCycle (φ x) (φ (v' x)):=fun x=>by
   cases x with
   | inr p=>
    rcases p with ⟨i,b⟩
    cases b with
    | false=>
     have h1 : φ (Sum.inr (i,false))=γ (i+1):=rfl;have hv:v' (Sum.inr (i,false))=Sum.inl (v (G.rev (γ i))):=(by change hV (hL (Sum.inr (i,false)))=_;change Sum.inl (G.face (γ i))=Sum.inl (G.face (G.rev (G.rev (γ i))));rw[G.rev_invol]);rw[h1,hv];change (vs k).SameCycle (γ (i+1)) (v (G.rev (γ i)));refine ⟨1,?_⟩;rw[zpow_one,hG (γ (i+1))]
     have hp : ∃ j:Fin k,v (γ (i+1))=v (γ j):=⟨i+1,rfl⟩;rw[dif_pos hp];have hc:choose hp=i+1:=hγ_inj (v.injective (Z0 hp).symm);rw[hc];simp
    | true=>
     have h1 : φ (Sum.inr (i,true))=G.rev (γ (i-1)):=rfl;have hv:v' (Sum.inr (i,true))=Sum.inl (v (γ i)):=rfl;rw[h1,hv];change (vs k).SameCycle (G.rev (γ (i-1))) (v (γ i));refine ⟨1,?_⟩;rw[zpow_one,hG (G.rev (γ (i-1)))]
     have han : ¬ ∃ j:Fin k,v (G.rev (γ (i-1)))=v (γ j):=fun ⟨j,hj⟩=>
      hγ_norev j (i-1) (v.injective hj.symm)
     have har : ∃ j:Fin k,v (G.rev (γ (i-1)))=v (G.rev (γ (j-1))):=⟨i,rfl⟩;rw[dif_neg han,dif_pos har]
     have hc:choose har=i:=by
      have hs:=hγ_inj (G.rev.injective (v.injective (Z0 har).symm))
      exact by have:=Zz (·+ 1) hs;simp at this ⊢;exact this
     rw[hc]
   | inl d=>
    by_cases h1 : ∃ i:Fin k,d=γ i
    ·rcases h1 with ⟨i,rfl⟩;have hv:v' (Sum.inl (γ i))=Sum.inr (i-1,false):=(by change hV (hL (Sum.inl (γ i)))=_;rw[hTγ];rfl);rw[hv];change (vs k).SameCycle (γ i) (γ (i-1+1));simp only [sub_add_cancel];exact Zm _ _
    ·by_cases h2 : ∃ i:Fin k,d=G.rev (γ i)
     ·rcases h2 with ⟨i,rfl⟩;have hv:v' (Sum.inl (G.rev (γ i)))=Sum.inr (i+1,true):=(by change hV (hL (Sum.inl (G.rev (γ i))))=_;rw[hJγ];rfl);rw[hv];change (vs k).SameCycle (G.rev (γ i)) (G.rev (γ (i+1-1)));simp only [add_sub_cancel_right];exact Zm _ _
     ·have hd : ∀ i:Fin k,d≠γ i∧d≠G.rev (γ i):=fun i=>⟨fun h=>h1 ⟨i,h⟩,fun h=>h2 ⟨i,h⟩⟩
      have hv:v' (Sum.inl d)=Sum.inl (v d):=(by change hV (hL (Sum.inl d))=_;rw[ho d hd];rfl);rw[hv];change (vs k).SameCycle d (v d);refine ⟨1,?_⟩;rw[zpow_one,hG d]
      have han : ¬ ∃ i:Fin k,v d=v (γ i):=fun ⟨i,hi⟩=>(hd i).1 (v.injective hi);have har : ¬ ∃ i:Fin k,v d=v (G.rev (γ (i-1))):=fun ⟨i,hi⟩=>(hd (i-1)).2 (v.injective hi);rw[dif_neg han,dif_neg har]
  have hf : ∀ d:G.D,v'.SameCycle (Sum.inl d) (Sum.inl ((vs k) d)):=fun d=>by
   by_cases h1 : ∃ i:Fin k,d=γ i
   ·rcases h1 with ⟨i,rfl⟩
    rw[hG (γ i),dif_pos ⟨i,rfl⟩]
    have hc:choose (⟨i,rfl⟩ : ∃ j:Fin k,v (γ i)=v (γ j))=i:=
     hγ_inj (v.injective (Z0 (⟨i,rfl⟩ : ∃ j:Fin k,v (γ i)=v (γ j))).symm)
    rw[hc];refine ⟨(2 : ℤ),?_⟩;rw[show (2 : ℤ)=((2 : ℕ) : ℤ) from rfl,zpow_natCast]
    change v' (hV (hL (Sum.inl (γ i))))=_;rw[hTγ];change hV (hL (Sum.inr (i-1,false)))=_;change Sum.inl (G.face (γ (i-1)))=Sum.inl (G.face (G.rev (G.rev (γ (i-1)))));rw[G.rev_invol]
   ·by_cases h2 : ∃ i:Fin k,d=G.rev (γ (i-1))
    ·rcases h2 with ⟨i,rfl⟩
     have han : ¬ ∃ j:Fin k,v (G.rev (γ (i-1)))=v (γ j):=fun ⟨j,hj⟩=>
      hγ_norev j (i-1) (v.injective hj.symm)
     rw[hG (G.rev (γ (i-1))),dif_neg han,dif_pos ⟨i,rfl⟩]
     have hc:choose (⟨i,rfl⟩ : ∃ j:Fin k,v (G.rev (γ (i-1)))=v (G.rev (γ (j-1))))=i:=by
      have hs:=hγ_inj (G.rev.injective (v.injective (Z0 (⟨i,rfl⟩ : ∃ j:Fin k,v (G.rev (γ (i-1)))=v (G.rev (γ (j-1))))).symm))
      exact by have:=Zz (·+ 1) hs;simp at this ⊢;exact this
     rw[hc];refine ⟨(2 : ℤ),?_⟩;rw[show (2 : ℤ)=((2 : ℕ) : ℤ) from rfl,zpow_natCast]
     change v' (hV (hL (Sum.inl (G.rev (γ (i-1))))))=_;rw[hJγ];change hV (hL (Sum.inr (i-1+1,true)))=_;simp only [sub_add_cancel];change Sum.inl (G.face (G.rev (γ i)))=_;rfl
    ·have hd : ∀ i:Fin k,d≠γ i∧d≠G.rev (γ i):=fun i=>
      ⟨fun h=>h1 ⟨i,h⟩,fun h=>h2 ⟨i+1,by simpa using h⟩⟩
     rw[hG d];have han : ¬ ∃ i:Fin k,v d=v (γ i):=fun ⟨i,hi⟩=>(hd i).1 (v.injective hi);have har : ¬ ∃ i:Fin k,v d=v (G.rev (γ (i-1))):=fun ⟨i,hi⟩=>(hd (i-1)).2 (v.injective hi);rw[dif_neg han,dif_neg har];refine ⟨1,?_⟩;rw[zpow_one];change hV (hL (Sum.inl d))=_;rw[ho d hd];rfl
  let e:O v' ≃ O (vs k):=
   { toFun:=Quotient.lift (fun x=>mO (vs k) (φ x)) fun a b ham=>by
      apply Zg
      obtain ⟨n,hn⟩:=pNe v' ham
      have hao : ∀ m : ℕ,(vs k).SameCycle (φ a) (φ ((v' ^ m) a)):=fun m=>by
       induction m with
       | zero=>exact Zm _ _
       | succ m ih=>rw[ZU,Zo];exact ih.trans (ht _)
      exact hn▸hao n
     invFun:=Quotient.lift (fun d=>mO v' (Sum.inl d)) fun a b ham=>by
      apply Zg
      obtain ⟨n,hn⟩:=pNe (vs k) ham
      have hao : ∀ m : ℕ,v'.SameCycle (Sum.inl a) (Sum.inl (((vs k) ^ m) a)):=fun m=>by
       induction m with
       | zero=>exact Zm _ _
       | succ m ih=>rw[ZU,Zo];exact ih.trans (hf _)
      exact hn▸hao n
     left_inv:=fun q=>Quotient.inductionOn q fun x=>by
      apply Zg
      cases x with
      | inl d=>exact Zm _ _
      | inr p=>
       rcases p with ⟨i,b⟩
       cases b with
       | false=>
        exact ⟨(1 : ℤ),by
         rw[zpow_one];change hV (hL (Sum.inl (γ (i+1))))=Sum.inr (i,false)
         rw[hTγ];change Sum.inr (i+1-1,false)=_;simp⟩
       | true=>
        exact ⟨(1 : ℤ),by
         rw[zpow_one];change hV (hL (Sum.inl (G.rev (γ (i-1)))))=Sum.inr (i,true)
         rw[hJγ];change Sum.inr (i-1+1,true)=_;simp⟩
     right_inv:=fun q=>Quotient.inductionOn q fun _=>rfl }
  unfold nO
  have:=ZC e
  exact this.trans (hC k le_rfl)
 let qL:Comp hY hV:=mC hY hV (Sum.inr (0,false));let qR:Comp hY hV:=mC hY hV (Sum.inr (0,true))
 have hQ : ∀ i:Fin k,mC hY hV (Sum.inr (i,false))=qL:=fun i=>by
  apply Zg
  have hao : ∀ m : ℕ,(cS hY hV).r (Sum.inr (0,false)) (Sum.inr (-Fin.ofNat k m,false)):=fun m=>by
   induction m with
   | zero=>exact by change (cS hY hV).r (Sum.inr (0,false)) (Sum.inr (-0,false));simp
   | succ m ih=>
    refine Ze _ _ _ ih ?_
    have h:hV (Sum.inr (-Fin.ofNat k m,false))=Sum.inr (-Fin.ofNat k (m+1),false):=(by change Sum.inr (-Fin.ofNat k m-1,false)=_;congr 2;have h1:Fin.ofNat k (m+1)=Fin.ofNat k m+1:=Fin.ext (by simp[Fin.val_add,Nat.add_mod]);rw[h1,sub_eq_add_neg,neg_add]);rw[← h];exact Zd _ _ (Or.inr rfl)
  have h:=hao (-i).1;have hZ : -Fin.ofNat k (-i).1=i:=(by rw[show Fin.ofNat k (-i).1=-i from Fin.ext (Z4 (-i).2),neg_neg]);rw[hZ] at h;exact Zf _ _ h
 have hU : ∀ i:Fin k,mC hY hV (Sum.inr (i,true))=qR:=fun i=>by
  apply Zg
  have hao : ∀ m : ℕ,(cS hY hV).r (Sum.inr (0,true)) (Sum.inr (Fin.ofNat k m,true)):=fun m=>by
   induction m with
   | zero=>exact Relation.EqvGen.refl (Sum.inr (0,true))
   | succ m ih=>
    refine Ze _ _ _ ih ?_
    have h:hV (Sum.inr (Fin.ofNat k m,true))=Sum.inr (Fin.ofNat k (m+1),true):=(by change Sum.inr (Fin.ofNat k m+1,true)=_;congr 2;apply Fin.ext;simp[Fin.val_add,Nat.add_mod]);rw[← h];exact Zd _ _ (Or.inr rfl)
  have h:=hao i.1;have hZ:Fin.ofNat k i.1=i:=Fin.ext (Z4 i.2);rw[hZ] at h;exact Zf _ _ h
 have hE : ∀ x:D',mC hY hV x=qL∨mC hY hV x=qR:=fun x=>by
  cases x with
  | inr p=>rcases p with ⟨i,b⟩;cases b <;> [exact Or.inl (hQ i);exact Or.inr (hU i)]
  | inl d=>
   have hrel:(cS G.rev G.face).r (γ 0) d:=
    Zh (Fintype.card_le_one_iff.mp hconn.le (mC G.rev G.face (γ 0)) (mC G.rev G.face d))
   have h5 : ∀ a b:G.D,(cS G.rev G.face).r a b→
    (mC hY hV (Sum.inl a)=mC hY hV (Sum.inl b))∨
    ((mC hY hV (Sum.inl a)=qL∨mC hY hV (Sum.inl a)=qR)∧
     (mC hY hV (Sum.inl b)=qL∨mC hY hV (Sum.inl b)=qR)):=by
    intro a b ham;induction ham with
    | rel u v huv=>
     rcases huv with rfl | rfl
     ·by_cases h1 : ∃ i:Fin k,u=γ i
      ·rcases h1 with ⟨i,rfl⟩;right
       refine ⟨Or.inl ((Zg (Zd (Sum.inl (γ i)) (Sum.inr (i,false)) (Or.inl (hTγ i).symm))).trans (hQ i)),
        Or.inr ((Zg (Zd (Sum.inl (G.rev (γ i))) (Sum.inr (i,true)) (Or.inl (hJγ i).symm))).trans (hU i))⟩
      ·by_cases h2 : ∃ i:Fin k,u=G.rev (γ i)
       ·rcases h2 with ⟨i,rfl⟩;right;rw[G.rev_invol]
        refine ⟨Or.inr ((Zg (Zd (Sum.inl (G.rev (γ i))) (Sum.inr (i,true)) (Or.inl (hJγ i).symm))).trans (hU i)),
         Or.inl ((Zg (Zd (Sum.inl (γ i)) (Sum.inr (i,false)) (Or.inl (hTγ i).symm))).trans (hQ i))⟩
       ·left;apply Zg
        have:hY (Sum.inl u)=Sum.inl (G.rev u):=ho u (fun i=>⟨fun h=>h1 ⟨i,h⟩,fun h=>h2 ⟨i,h⟩⟩)
        rw[← this];exact Zd _ _ (Or.inl rfl)
     ·left;exact Zg (Zd (Sum.inl u) (hV (Sum.inl u)) (Or.inr rfl))
    | refl _=>left;rfl
    | symm _ _ _ ih=>exact ih.elim (fun h=>Or.inl h.symm) (fun ⟨ha,hb⟩=>Or.inr ⟨hb,ha⟩)
    | trans _ _ _ _ _ ih1 ih2=>
     rcases ih1 with h1 | ⟨ha,hb1⟩
     ·rcases ih2 with h2 | ⟨hb2,hc⟩
      ·exact Or.inl (h1.trans h2)
      ·exact Or.inr ⟨h1.symm▸hb2,hc⟩
     ·rcases ih2 with h2 | ⟨_,hc⟩
      ·exact Or.inr ⟨ha,h2▸hb1⟩
      ·exact Or.inr ⟨ha,hc⟩
   rcases h5 (γ 0) d hrel with h | ⟨_,hd⟩
   ·left;exact h.symm.trans ((Zg (Zd (Sum.inl (γ 0)) (Sum.inr (0,false)) (Or.inl (hTγ 0).symm))).trans (hQ 0))
   ·exact hd
 have hC_le:nC hY hV≤2:=by
  unfold nC
  have hX:(univ:Finset (Comp hY hV))⊆{qL,qR}:=fun q _=>
   Quotient.inductionOn q fun x=>by
    change mC hY hV x∈({qL,qR} : Finset (Comp hY hV))
    rcases hE x with h | h <;> simp[h]
  exact (card_le_card hX).trans Finset.card_le_two
 have hcard':Fintype.card D'=Fintype.card G.D+2*k:=(by simp[D'];omega);have hH:=G'.euler_ineq;change nO hV+nO (hY.trans hV)≤Fintype.card D' / 2+2*nC hY hV at hH;have hC_ge: 2≤nC hY hV:=by omega
 have hO:qL≠qR:=fun heq=>by
  have h1:(univ:Finset (Comp hY hV))⊆{qL}:=fun q _=>
   Quotient.inductionOn q fun x=>by
    change mC hY hV x∈({qL} : Finset (Comp hY hV))
    rcases hE x with h | h <;> simp[h,heq]
  have hle1:nC hY hV≤1:=(by unfold nC;exact (card_le_card h1).trans (by simp));omega
 refine ⟨fun d=>mC hY hV (Sum.inl d)=qL,?_,?_,?_⟩
 ·intro d
  have h:mC hY hV (Sum.inl (G.face d))=mC hY hV (Sum.inl d):=
   Zg (Zf _ _ (Zd (Sum.inl d) (Sum.inl (G.face d)) (Or.inr rfl)))
  exact Iff.of_eq (Zz (·= qL) h)
 ·intro d hd
  have h:mC hY hV (Sum.inl (G.rev d))=mC hY hV (Sum.inl d):=
   Zg (Zf _ _ (Zd (Sum.inl d) (Sum.inl (G.rev d)) (Or.inl (ho d hd).symm)))
  exact Iff.of_eq (Zz (·= qL) h)
 ·intro i
  have hl:mC hY hV (Sum.inl (γ i))=qL:=
   (Zg (Zd (Sum.inl (γ i)) (Sum.inr (i,false)) (Or.inl (hTγ i).symm))).trans (hQ i)
  have hr:mC hY hV (Sum.inl (G.rev (γ i)))=qR:=
   (Zg (Zd (Sum.inl (G.rev (γ i))) (Sum.inr (i,true)) (Or.inl (hJγ i).symm))).trans (hU i)
  refine ⟨hl,?_⟩
  exact fun h=>hO (h.symm.trans hr)
abbrev vO (G:CMap):Perm G.D:=G.rev.trans G.face
structure RootedTree (G : CMap) where
 root:O (vO G)
 depth:O (vO G)→ℕ
 parent : ∀ v:O (vO G),v≠root→G.D
 depth_root:depth root=0
 tail_parent : ∀ v hv,mO (vO G) (parent v hv)=v
 depth_head : ∀ v hv,depth (mO (vO G) (G.rev (parent v hv)))+1=depth v
namespace RootedTree
variable {G:CMap}
def isTreeDart (T:RootedTree G) (d:G.D):Prop:=
 ∃ (v:O (vO G)) (hv:v≠T.root),d=T.parent v hv
def isTreeEdge (T:RootedTree G) (d:G.D):Prop:=
 T.isTreeDart d∨T.isTreeDart (G.rev d)
lemma isTreeEdge_rev (T:RootedTree G) (d:G.D) :
 T.isTreeEdge (G.rev d)↔T.isTreeEdge d:=by
 simp only [isTreeEdge,G.rev_invol];exact or_comm
lemma depth_pos_of_ne_root (T:RootedTree G) {v:O (vO G)} (hv:v≠T.root) :
 0 < T.depth v:=by
 have:=T.depth_head v hv;omega
lemma parent_inj (T:RootedTree G) {v₁ v₂ : O (vO G)} {h₁ : v₁≠T.root} {h₂ : v₂≠T.root}
 (ha:T.parent v₁ h₁=T.parent v₂ h₂):v₁=v₂:=by
 rw[← T.tail_parent v₁ h₁,← T.tail_parent v₂ h₂,ha]
lemma parent_ne_rev_parent (T:RootedTree G) {v₁ v₂ : O (vO G)} {h₁ : v₁≠T.root} {h₂ : v₂≠T.root} :
 T.parent v₁ h₁≠G.rev (T.parent v₂ h₂):=fun heq=>by
 have hd:=T.depth_head v₁ h₁;have ha:=T.depth_head v₂ h₂;have hb:mO (vO G) (G.rev (T.parent v₁ h₁))=v₂:=(by rw[heq,G.rev_invol,T.tail_parent]);have hc:mO (vO G) (G.rev (T.parent v₂ h₂))=v₁:=(by rw[← heq,T.tail_parent]);rw[hb] at hd;rw[hc] at ha;omega
noncomputable def parentV (T:RootedTree G) (v:O (vO G)):O (vO G):=
 if hv:v=T.root then T.root else mO (vO G) (G.rev (T.parent v hv))
lemma depth_parentV (T:RootedTree G) {v:O (vO G)} (hv:v≠T.root) :
 T.depth (T.parentV v)+1=T.depth v:=by
 simp only [parentV,dif_neg hv];exact T.depth_head v hv
noncomputable def ancList (T:RootedTree G) (v:O (vO G)):List (O (vO G)):=
 (List.range (T.depth v+1)).map fun i=>(T.parentV^[i]) v
lemma depth_iter_parentV (T:RootedTree G) (v:O (vO G)) :
 ∀ i : ℕ,i≤T.depth v→T.depth ((T.parentV^[i]) v)=T.depth v-i:=by
 intro i;induction i with
 | zero=>intro _;simp
 | succ i ih=>
  intro hi;rw[Function.iterate_succ_apply'];have ha:T.depth ((T.parentV^[i]) v)=T.depth v-i:=ih (by omega)
  have hb:(T.parentV^[i]) v≠T.root:=fun h=>by rw[h,T.depth_root] at ha;omega
  have:=T.depth_parentV hb;omega
lemma iter_parentV_depth_eq_root (T:RootedTree G) (v:O (vO G)) :
 (T.parentV^[T.depth v]) v=T.root:=by
 have hd:T.depth ((T.parentV^[T.depth v]) v)=0:=by rw[T.depth_iter_parentV v (T.depth v) le_rfl];omega
 by_contra ha
 have:=T.depth_pos_of_ne_root ha;omega
lemma iter_parentV_ne_root (T:RootedTree G) (v:O (vO G)) {i : ℕ} (hi:i < T.depth v) :
 (T.parentV^[i]) v≠T.root:=fun h=>by
 have:=T.depth_iter_parentV v i (by omega)
 rw[h,T.depth_root] at this;omega
lemma ancList_mem_iff (T:RootedTree G) (v u:O (vO G)) :
 u∈T.ancList v↔∃ i≤T.depth v,(T.parentV^[i]) v=u:=by
 simp only [ancList,List.mem_map,List.mem_range,Nat.lt_succ_iff]
lemma root_mem_ancList (T:RootedTree G) (v:O (vO G)) :
 T.root∈T.ancList v:=
 (T.ancList_mem_iff v T.root).mpr ⟨T.depth v,le_rfl,T.iter_parentV_depth_eq_root v⟩
lemma fundCycle_exists (T:RootedTree G) (e:G.D)
 (hN : ¬ T.isTreeEdge e)
 (hC:mO (vO G) e≠mO (vO G) (G.rev e)) :
 ∃ (k : ℕ) (hk: 2 ≤ k) (γ : Fin k→G.D),
  γ ⟨0,by omega⟩=e∧
  (∀ i:Fin k,i.1≠0→T.isTreeEdge (γ i))∧
  Function.Injective γ∧
  (∀ i j:Fin k,γ i≠G.rev (γ j))∧
  (∀ i:Fin k,SameCycle (vO G) (γ i) (G.rev (γ ⟨(i.1+k-1) % k,ZP _ (by omega)⟩)))∧
  (∀ i j:Fin k,SameCycle (vO G) (γ i) (γ j)→i=j)∧
  (∀ i:Fin k,
   mO (vO G) (γ i)∈T.ancList (mO (vO G) e)∨
   mO (vO G) (γ i)∈T.ancList (mO (vO G) (G.rev e))):=by
 classical
 let u0:=mO (vO G) e;let v0:=mO (vO G) (G.rev e);have ho:u0≠v0:=hC
 have hu : ∃ a : ℕ,(T.parentV^[a]) v0∈T.ancList u0:=
  ⟨T.depth v0,by rw[T.iter_parentV_depth_eq_root];exact T.root_mem_ancList u0⟩
 let a:=Nat.find hu;have hs:(T.parentV^[a]) v0∈T.ancList u0:=Nat.find_spec hu;have ha_le: a≤T.depth v0:=Nat.find_min' hu (by rw[T.iter_parentV_depth_eq_root];exact T.root_mem_ancList u0);have hn : ∀ i < a,(T.parentV^[i]) v0∉T.ancList u0:=fun i hi=>Nat.find_min hu hi;let w:=(T.parentV^[a]) v0;obtain ⟨b,hb_le,ht⟩:=(T.ancList_mem_iff u0 w).mp hs
 have hnot_both0 : ¬(a=0∧b=0):=fun ⟨hO,hH⟩=>ho (by
  have hF:w=v0:=(by simp[w,hO]);have hK:u0=w:=by simpa[hH] using ht
  exact hK.trans hF)
 let pv:List G.D:=(List.finRange a).map fun i=>
  T.parent ((T.parentV^[i.1]) v0) (T.iter_parentV_ne_root v0 (by omega))
 let pu:List G.D:=((List.finRange b).map fun j=>
  G.rev (T.parent ((T.parentV^[j.1]) u0) (T.iter_parentV_ne_root u0 (by omega)))).reverse
 let L:List G.D:=e :: (pv ++ pu);have hA:L.length=1+a+b:=(by simp[L,pv,pu];omega);let k:=L.length;have hk: 2≤k:=by omega
 have:NeZero k:=⟨by omega⟩
 let γ : Fin k→G.D:=fun i=>L[i.1]'i.2
 have hl : ∀ j : ℕ,∀ hj:j < b,
  pu[j]'(by simp[pu];omega) =
   G.rev (T.parent ((T.parentV^[b-1-j]) u0) (T.iter_parentV_ne_root u0 (by omega))):=by
  intro j hj;simp only [pu,Km,ZV,List.length_finRange,Kg,List.getElem_finRange];exact rfl
 have hh : ∀ m : ℕ,∀ hm:m < k,m≠0→ L[m]'hm=(pv ++ pu)[m-1]'(by simp[pv,pu];omega):=by
  intro m hm hG;cases m with | zero=>exact absurd rfl hG | succ r=>rfl
 have hd : ∀ i:Fin k,
  mO (vO G) (γ i) =
   if i.1=0 then u0
   else if i.1≤a then (T.parentV^[i.1-1]) v0
   else (T.parentV^[1+a+b-i.1]) u0:=by
  intro i;change mO (vO G) L[i.1]=_
  by_cases h0:i.1=0
  ·simp[h0,L,u0]
  ·rw[if_neg h0]
   have hB:L[i.1]'i.2=(pv ++ pu)[i.1-1]'(by simp[pv,pu];omega):=hh i.1 i.2 h0;rw[hB]
   by_cases h1: i.1≤a
   ·rw[if_pos h1,Kk (by rw[show pv.length=a by simp[pv]];omega)]
    simp only [pv,Kg,List.getElem_finRange];exact T.tail_parent _ _
   ·rw[if_neg h1,Kl (by rw[show pv.length=a by simp[pv]];omega)]
    have hf:pv.length=a:=(by simp[pv]);simp only [hf];rw[hl _ (by omega)];have hz:b-1-(i.1-1-a) < T.depth u0:=by omega
    have hy:mO (vO G) (G.rev (T.parent ((T.parentV^[b-1-(i.1-1-a)]) u0)
     (T.iter_parentV_ne_root u0 hz))) =
     T.parentV ((T.parentV^[b-1-(i.1-1-a)]) u0):=by
     simp only [parentV,dif_neg (T.iter_parentV_ne_root u0 hz)]
    rw[hy,← Function.iterate_succ_apply' T.parentV];congr 2;omega
 have hc : ∀ i:Fin k,
  mO (vO G) (G.rev (γ i)) =
   if i.1=0 then v0
   else if i.1≤a then (T.parentV^[i.1]) v0
   else (T.parentV^[1+a+b-i.1-1]) u0:=by
  intro i;change mO (vO G) (G.rev L[i.1])=_
  by_cases h0:i.1=0
  ·simp[h0,L,v0]
  ·rw[if_neg h0]
   have hB:L[i.1]'i.2=(pv ++ pu)[i.1-1]'(by simp[pv,pu];omega):=hh i.1 i.2 h0;rw[hB]
   by_cases h1: i.1≤a
   ·rw[if_pos h1,Kk (by simp only [pv,ZV,List.length_finRange];omega)]
    simp only [pv,Kg,List.getElem_finRange,Fin.val_cast];have hx:i.1-1 < T.depth v0:=by omega
    have hy:mO (vO G) (G.rev (T.parent ((T.parentV^[i.1-1]) v0)
     (T.iter_parentV_ne_root v0 hx))) =
     T.parentV ((T.parentV^[i.1-1]) v0):=by
     simp only [parentV,dif_neg (T.iter_parentV_ne_root v0 hx)]
    rw[hy,← Function.iterate_succ_apply' T.parentV];congr 2;omega
   ·rw[if_neg h1]
    have hf:pv.length=a:=(by simp[pv]);rw[Kl (by omega)]
    rw[show pu[i.1-1-pv.length]'(by simp[pv,pu];omega)=pu[i.1-1-a]'(by simp[pu];omega) by
     congr 1;rw[hf]]
    rw[hl _ (by omega),G.rev_invol,T.tail_parent];have hlt:i.1 < 1+a+b:=hA▸i.2;have hw:b-1-(i.1-1-a)=1+a+b-i.1-1:=(by omega);rw[hw]
 have hγ_vdist : ∀ i j:Fin k,SameCycle (vO G) (γ i) (γ j)→i=j:=by
  intro i j hI;have hP:mO (vO G) (γ i)=mO (vO G) (γ j):=Zg hI;rw[hd i,hd j] at hP;have hd_eq:=Zz T.depth hP
  have ha : ∀ p q : ℕ,p < a→q < a→(T.parentV^[p]) v0=(T.parentV^[q]) v0→p=q:=by
   intro p q hp hq h
   have:=Zz T.depth h
   rw[T.depth_iter_parentV v0 p (by omega),T.depth_iter_parentV v0 q (by omega)] at this;omega
  have hb : ∀ p q : ℕ,p≤b→q≤b→(T.parentV^[p]) u0=(T.parentV^[q]) u0→p=q:=by
   intro p q hp hq h
   have:=Zz T.depth h
   rw[T.depth_iter_parentV u0 p (by omega),T.depth_iter_parentV u0 q (by omega)] at this;omega
  have he : ∀ p q : ℕ,p < a→q≤b→(T.parentV^[p]) v0≠(T.parentV^[q]) u0:=fun p q hp hq h=>
   hn p hp ((T.ancList_mem_iff u0 _).mpr ⟨q,by omega,h.symm⟩)
  apply Fin.ext
  split_ifs at hP with hS _ _ _ hV _ _ hV
  ·omega
  ·exact absurd hP.symm (he (j.1-1) 0 (by omega) (by omega))
  ·have:=hb 0 (1+a+b-j.1) (by omega) (by omega) hP;omega
  ·exact absurd hP (he (i.1-1) 0 (by omega) (by omega))
  ·have:=ha (i.1-1) (j.1-1) (by omega) (by omega) hP;omega
  ·exact absurd hP (he (i.1-1) (1+a+b-j.1) (by omega) (by omega))
  ·have:=hb (1+a+b-i.1) 0 (by omega) (by omega) hP;omega
  ·exact absurd hP.symm (he (j.1-1) (1+a+b-i.1) (by omega) (by omega))
  ·have:=hb (1+a+b-i.1) (1+a+b-j.1) (by omega) (by omega) hP;omega
 have hγ_tree : ∀ i:Fin k,i.1≠0→T.isTreeEdge (γ i):=by
  intro i hS;change T.isTreeEdge L[i.1];have hB:L[i.1]'i.2=(pv ++ pu)[i.1-1]'(by simp[pv,pu];omega):=hh i.1 i.2 hS;rw[hB]
  by_cases h1: i.1≤a
  ·rw[Kk (by simp[pv];omega)];simp only [pv,Kg,List.getElem_finRange];exact Or.inl ⟨_,_,rfl⟩
  ·have hf:pv.length=a:=by simp[pv]
   rw[Kl (by omega)];simp only [hf];rw[hl _ (by omega)];exact Or.inr (by rw[G.rev_invol];exact ⟨_,_,rfl⟩)
 refine ⟨k,hk,γ,rfl,hγ_tree,?_,?_,?_,hγ_vdist,?_⟩
 ·intro i j hE;exact hγ_vdist i j (by rw[hE])
 ·intro i j hE
  by_cases hS:i.1=0
  ·have hU : γ i=e:=by simp[γ,hS,L]
   by_cases hM:j.1=0
   ·have hT : γ j=e:=by simp[γ,hM,L]
    rw[hU,hT] at hE;exact G.rev_ne e hE.symm
   ·exact hN ((T.isTreeEdge_rev e).mp (by rw[← hU,hE,G.rev_invol];exact hγ_tree j hM))
  ·by_cases hM:j.1=0
   ·have hT : γ j=e:=by simp[γ,hM,L]
    exact hN (by have h:=hγ_tree i hS;rw[hE,hT] at h;exact (T.isTreeEdge_rev e).mp h)
   ·
    have hti:=hγ_tree i hS;have htj:=hγ_tree j hM;have htail_j:mO (vO G) (γ i)=mO (vO G) (G.rev (γ j)):=by rw[hE]
    have hr : ∀ m:Fin k,m.1≠0→
     (m.1≤a→∃ h,γ m=T.parent ((T.parentV^[m.1-1]) v0) h)∧
     (¬ m.1≤a→∃ h,γ m=G.rev (T.parent ((T.parentV^[1+a+b-m.1-1]) u0) h)):=by
     intro m hG;constructor
     ·intro hR
      refine ⟨T.iter_parentV_ne_root v0 (by omega),?_⟩
      change L[m.1]'m.2=_;have hU:L[m.1]'m.2=(pv ++ pu)[m.1-1]'(by simp[pv,pu];omega):=hh m.1 m.2 hG;rw[hU,Kk (by simp[pv];omega)];simp only [pv,Kg,List.getElem_finRange,Fin.val_cast]
     ·intro hR
      refine ⟨T.iter_parentV_ne_root u0 (by omega),?_⟩
      change L[m.1]'m.2=_;have hU:L[m.1]'m.2=(pv ++ pu)[m.1-1]'(by simp[pv,pu];omega):=hh m.1 m.2 hG;rw[hU,Kl (by simp[pv];omega)];have hf:pv.length=a:=(by simp[pv]);simp only [hf];rw[hl _ (by omega)];congr 3;omega
    by_cases hV: i.1≤a <;> by_cases hQ: j.1≤a
    ·obtain ⟨_,hJ⟩:=(hr i hS).1 hV;obtain ⟨_,hL⟩:=(hr j hM).1 hQ;rw[hJ,hL] at hE;exact T.parent_ne_rev_parent hE
    ·obtain ⟨_,hJ⟩:=(hr i hS).1 hV;obtain ⟨_,hL⟩:=(hr j hM).2 hQ;rw[hJ,hL,G.rev_invol] at hE;have hv:=T.parent_inj hE;exact hn (i.1-1) (by omega) ((T.ancList_mem_iff u0 _).mpr ⟨1+a+b-j.1-1,by omega,hv.symm⟩)
    ·obtain ⟨_,hJ⟩:=(hr i hS).2 hV;obtain ⟨_,hL⟩:=(hr j hM).1 hQ;rw[hJ,hL] at hE;have hv:=T.parent_inj (G.rev.injective hE);exact hn (j.1-1) (by omega) ((T.ancList_mem_iff u0 _).mpr ⟨1+a+b-i.1-1,by omega,hv⟩)
    ·obtain ⟨_,hJ⟩:=(hr i hS).2 hV;obtain ⟨_,hL⟩:=(hr j hM).2 hQ;rw[hJ,hL,G.rev_invol] at hE;exact T.parent_ne_rev_parent hE.symm
 ·intro i
  exact Zh (by
   change mO (vO G) (γ i)=mO (vO G) (G.rev (γ ⟨(i.1+k-1) % k,ZP _ (by omega)⟩));rw[hd i,hc ⟨(i.1+k-1) % k,ZP _ (by omega)⟩]
   have hsub:(⟨(i.1+k-1) % k,ZP _ (by omega)⟩:Fin k).1=if i.1=0 then k-1 else i.1-1:=by
    dsimp only
    by_cases h0:i.1=0
    ·rw[h0,if_pos rfl,Nat.zero_add,Z4 (by omega : k-1 < k)]
    ·rw[if_neg h0,show i.1+k-1=k+(i.1-1) by omega,Nat.add_mod_left,
      Z4 (by omega)]
   by_cases h0:i.1=0
   ·have hR:(0+k-1) % k=a+b:=by
     have:(0+k-1) % k=k-1:=by rw[Nat.zero_add,Z4 (by omega : k-1 < k)]
     omega
    simp only [h0,ite_true,hR]
    by_cases hW:a+b=0
    ·omega
    ·rw[if_neg hW]
     by_cases hH:b=0
     ·have: a+b≤a:=by omega
      rw[if_pos this];rw[hH] at ht;simpa[w,hH] using ht
     ·have : ¬ (a+b≤a):=by omega
      rw[if_neg this];simp[show 1+a+b-(a+b)-1=0 by omega]
   ·have hR:(i.1+k-1) % k=i.1-1:=by
     rw[show i.1+k-1=k+(i.1-1) by omega,Nat.add_mod_left,Z4 (by omega)]
    simp only [h0,ite_false,hR]
    by_cases hV:i.1=1
    ·simp only [hV,Nat.sub_self,ite_true]
     by_cases hO:a=0
     ·rw[if_neg (by omega)];simp[ht,w,hO]
     ·rw[if_pos (by omega)];simp
    ·rw[if_neg (by omega : ¬ i.1-1=0)]
     by_cases hX: i.1≤a
     ·rw[if_pos hX,if_pos (by omega : i.1-1≤a)]
     ·rw[if_neg hX]
      by_cases hD:i.1=a+1
      ·rw[hD]
       by_cases hO:a=0
       ·omega
       ·rw[if_pos (by omega)];simp[show 1+a+b-(a+1)=b by omega,ht,w]
      ·rw[if_neg (by omega : ¬ i.1-1≤a)]
       have hg:1+a+b-i.1=1+a+b-(i.1-1)-1:=by omega
       rw[hg])
 ·intro i
  rw[hd i]
  split_ifs with h0 h1
  ·exact Or.inl ((T.ancList_mem_iff u0 u0).mpr ⟨0,by omega,rfl⟩)
  ·exact Or.inr ((T.ancList_mem_iff v0 _).mpr ⟨i.1-1,by omega,rfl⟩)
  ·exact Or.inl ((T.ancList_mem_iff u0 _).mpr ⟨1+a+b-i.1,by omega,rfl⟩)
end RootedTree
inductive DualAdjNonTree {G : CMap} (T : RootedTree G) : O G.face→O G.face→Prop
 | step (d:G.D) : ¬ T.isTreeEdge d→
  DualAdjNonTree T (mO G.face d) (mO G.face (G.rev d))
lemma DualAdjNonTree.symm_rtg {G:CMap} {T:RootedTree G} {p q:O G.face}
 (h:ReflTransGen (DualAdjNonTree T) p q) :
 ReflTransGen (DualAdjNonTree T) q p:=by
 induction h with
 | refl=>exact Z9
 | tail _ hstep ih=>
  rcases hstep with ⟨d,hd⟩
  have ha : ¬ T.isTreeEdge (G.rev d):=(by rwa [T.isTreeEdge_rev]);have hs:=DualAdjNonTree.step (G.rev d) ha;rw[G.rev_invol] at hs;exact Relation.ReflTransGen.trans (Zb hs) ih
theorem dTc (G:CMap) (T:RootedTree G)
 (hconn:nC G.rev G.face=1) :
 ∀ f₁ f₂ : O G.face,ReflTransGen (DualAdjNonTree T) f₁ f₂:=by
 classical
 let hA:CMap:=
  { D:=G.D,rev:=G.rev,face:=vO G,rev_invol:=G.rev_invol,rev_ne:=G.rev_ne }
 have hZ : ∀ (n : ℕ) (H:CMap) (emb:H.D→G.D),
  nO H.face≤n→
  (∀ x,emb (H.rev x)=G.rev (emb x))→
  nC H.rev H.face=1→
  (∀ x,mO G.face (emb ((H.rev.trans H.face) x))=mO G.face (emb x))→
  (∀ f:O G.face,∃ x:H.D,mO G.face (emb x)=f)→
  ∀ (r0:O H.face) (depth:O H.face→ℕ)
   (par : ∀ v:O H.face,v≠r0→H.D),
   depth r0=0→
   (∀ v hv,mO H.face (par v hv)=v)→
   (∀ v hv,depth (mO H.face (H.rev (par v hv)))+1=depth v)→
   (∀ x:H.D,T.isTreeEdge (emb x)→
    ∃ v hv,x=par v hv∨H.rev x=par v hv)→
   ∀ f₁ f₂ : O G.face,ReflTransGen (DualAdjNonTree T) f₁ f₂:=by
  intro n;induction n using Nat.strong_induction_on with
  | h n ih=>
   intro H emb hF_le hg hC hl hm r0 depth par hT hal h7 ha f₁ f₂
   by_cases has:nO H.face≤1
   ·
    obtain ⟨x₁,rfl⟩:=hm f₁;obtain ⟨x₂,rfl⟩:=hm f₂
    have hrel:(cS H.rev H.face).r x₁ x₂:=
     Zh (Fintype.card_le_one_iff.mp hC.le (mC H.rev H.face x₁) (mC H.rev H.face x₂))
    have hag : ∀ x:H.D,¬ T.isTreeEdge (emb x):=fun x hx=>by obtain ⟨v,hv,_⟩:=ha x hx;exact hv (Fintype.card_le_one_iff.mp has v r0)
    have hj : ∀ x:H.D,mO G.face (emb (H.face x))=mO G.face (emb (H.rev x)):=fun x=>by
     have:=hl (H.rev x)
     rwa [show (H.rev.trans H.face) (H.rev x)=H.face x by
      change H.face (H.rev (H.rev x))=_;rw[H.rev_invol]] at this
    have hI : ∀ a b:H.D,(cS H.rev H.face).r a b→
     ReflTransGen (DualAdjNonTree T) (mO G.face (emb a)) (mO G.face (emb b)):=by
     intro a b hav;induction hav with
     | rel u v hac=>
      rcases hac with rfl | rfl
      ·rw[hg];exact Zb (DualAdjNonTree.step (emb u) (hag u))
      ·rw[hj u,hg];exact Zb (DualAdjNonTree.step (emb u) (hag u))
     | refl _=>exact Z9
     | symm _ _ _ ih'=>exact DualAdjNonTree.symm_rtg ih'
     | trans _ _ _ _ _ ih1 ih2=>exact ih1.trans ih2
    exact hI x₁ x₂ hrel
   ·
    let hi:Finset (O H.face):=Finset.univ.erase r0
    have ho:hi.Nonempty:=by
     have hgt:1 < Fintype.card (O H.face):=by unfold nO at has;omega
     have:=card_erase_of_mem (mem_univ r0)
     exact Finset.card_pos.mp (by rw[this,card_univ];omega)
    obtain ⟨v,hp,hs⟩:=Finset.exists_max_image hi depth ho;have hF:v≠r0:=(mem_erase.mp hp).1;let d:=par v hF;let p:=mO H.face (H.rev d);have hdp:depth p+1=depth v:=h7 v hF
    have hN : ¬ H.face.SameCycle d (H.rev d):=fun hsc=>by
     have han:mO H.face d=mO H.face (H.rev d):=Zg hsc
     have:depth (mO H.face d)=depth (mO H.face (H.rev d)):=Zz depth han
     have:depth v=depth p:=by rwa [hal v hF] at this
     omega
    by_cases hB:H.face d=d∧H.face (H.rev d)=H.rev d
    ·
     have h8 : ∀ a b:H.D,(cS H.rev H.face).r a b→
      ((a=d∨a=H.rev d)↔(b=d∨b=H.rev d)):=fun a b hav=>by
      induction hav with
      | rel u w huw=>
       rcases huw with rfl | rfl
       ·constructor
        ·rintro (h | h)
         ·exact Or.inr (by rw[h])
         ·exact Or.inl (by rw[h,H.rev_invol])
        ·rintro (h | h)
         ·exact Or.inr (by rw[← H.rev_invol u,h])
         ·exact Or.inl (H.rev.injective h)
       ·constructor
        ·rintro (rfl | rfl);exact Or.inl hB.1;exact Or.inr hB.2
        ·rintro (hw | hw)
         ·left;exact H.face.injective (hw.trans hB.1.symm)
         ·right;exact H.face.injective (hw.trans hB.2.symm)
      | refl _=>rfl | symm _ _ _ ih'=>exact ih'.symm | trans _ _ _ _ _ ih1 ih2=>exact ih1.trans ih2
     have hP : ∀ x:H.D,x=d∨x=H.rev d:=fun x=>
      (h8 d x (Zh (Fintype.card_le_one_iff.mp hC.le (mC _ _ d) (mC _ _ x)))).mp (Or.inl rfl)
     have hH:mO G.face (emb d)=mO G.face (emb (H.rev d)):=by
      have:=hl (H.rev d)
      rwa [show (H.rev.trans H.face) (H.rev d)=d by
       change H.face (H.rev (H.rev d))=d;rw[H.rev_invol,hB.1]] at this
     obtain ⟨x₁,rfl⟩:=hm f₁;obtain ⟨x₂,rfl⟩:=hm f₂
     have:mO G.face (emb x₁)=mO G.face (emb x₂):=by
      rcases hP x₁ with rfl | rfl <;> rcases hP x₂ with rfl | rfl
      ·rfl
      ·exact hH
      ·exact hH.symm
      ·rfl
     rw[show mO G.face (emb x₁)=mO G.face (emb x₂) from this]
    ·obtain ⟨h4,hQ,_,_,hao,hK,hb⟩:=
      mEd H.rev H.face H.rev_invol H.rev_ne hN hB
     let hX:=H.rev.trans H.face;let v1:=swap d (hX d)*hX;let v2:=swap (H.rev d) (v1 (H.rev d))*v1;let hU:=rR H.rev H.rev_invol d;let hG:=rF v2 h4 hQ;let hE:=hU.trans hG
     let H':CMap:=
      { D:=DP H.rev d,rev:=hU,face:=hE,
        rev_invol:=q8 H.rev H.rev_invol d,
        rev_ne:=Qe H.rev H.rev_invol H.rev_ne d }
     let h6:H'.D→G.D:=fun x=>emb x.1;have hc:hU.trans hE=hG:=by ext z;simp[hE,hU,Zu,q8]
     have hd : ∀ x:H'.D,mO G.face (h6 ((hU.trans hE) x))=mO G.face (h6 x):=by
      have h5 : ∀ x:H.D,mO G.face (emb (v1 x))=mO G.face (emb x):=fun x=>by
       change mO G.face (emb (swap d (hX d) (hX x)))=_
       by_cases h1:hX x=d
       ·rw[h1,Zr,hl d,← h1,hl x]
       ·by_cases h2:hX x=hX d
        ·rw[h2,Zs,← hl d,← h2,hl x]
        ·rw[Zq h1 h2,hl x]
      intro x;rw[hc];change mO G.face (emb (swap (H.rev d) (v1 (H.rev d)) (v1 x.1)))=_
      by_cases h1:v1 x.1=H.rev d
      ·rw[h1,Zr,h5 (H.rev d),← h1,h5 x.1]
      ·by_cases h2:v1 x.1=v1 (H.rev d)
       ·rw[h2,Zs,← h5 (H.rev d),← h2,h5 x.1]
       ·rw[Zq h1 h2,h5 x.1]
     have hf : ∀ f:O G.face,∃ x:H'.D,mO G.face (h6 x)=f:=fun f=>by
      obtain ⟨x,hx⟩:=hm f
      by_cases h1:x=d
      ·subst h1
       by_cases haq:H.face (H.rev d)=H.rev d
       ·have haf:H.face d≠d:=fun h=>hB ⟨h,haq⟩
        have hW:H.face d≠H.rev d:=fun h=>hN ⟨1,by simpa using h⟩;refine ⟨⟨H.face d,haf,hW⟩,?_⟩
        have hap:mO G.face (emb (H.rev d))=mO G.face (emb d):=by
         have:=hl d;change mO G.face (emb (H.face (H.rev d)))=_ at this;rwa [haq] at this
        have har:mO G.face (emb (H.face d))=mO G.face (emb (H.rev d)):=by
         have:=hl (H.rev d)
         rwa [show (H.rev.trans H.face) (H.rev d)=H.face d by
          change H.face (H.rev (H.rev d))=_;rw[H.rev_invol]] at this
        exact har.trans (hap.trans hx)
       ·have hV:H.face (H.rev d)≠d:=fun h=>hN (Zl ⟨1,by simpa using h⟩);refine ⟨⟨H.face (H.rev d),hV,haq⟩,(hl d).trans hx⟩
      ·by_cases h2:x=H.rev d
       ·subst h2
        by_cases haf:H.face d=d
        ·have haq:H.face (H.rev d)≠H.rev d:=fun h=>hB ⟨haf,h⟩
         have hV:H.face (H.rev d)≠d:=fun h=>hN (Zl ⟨1,by simpa using h⟩);refine ⟨⟨H.face (H.rev d),hV,haq⟩,?_⟩
         have har:mO G.face (emb d)=mO G.face (emb (H.rev d)):=by
          have:=hl (H.rev d)
          rwa [show (H.rev.trans H.face) (H.rev d)=d by
           change H.face (H.rev (H.rev d))=d;rw[H.rev_invol,haf]] at this
         exact (hl d).trans (har.trans hx)
        ·have hW:H.face d≠H.rev d:=fun h=>hN ⟨1,by simpa using h⟩
         refine ⟨⟨H.face d,haf,hW⟩,?_⟩
         have har:mO G.face (emb (H.face d))=mO G.face (emb (H.rev d)):=by
          have:=hl (H.rev d)
          rwa [show (H.rev.trans H.face) (H.rev d)=H.face d by
           change H.face (H.rev (H.rev d))=_;rw[H.rev_invol]] at this
         exact har.trans hx
       ·exact ⟨⟨x,h1,h2⟩,hx⟩
     have hak:nC hU hE=1:=by
      have hF'_eq:nO hE+1=nO H.face:=by rw[show hE=hU.trans hG from rfl];exact hao
      have hpos:0 < nC hU hE:=
       Fintype.card_pos_iff.mpr (by obtain ⟨x,_⟩:=hf f₁;exact ⟨mC _ _ x⟩)
      have hle1:nC hU hE≤1:=hK.trans hC.le;omega
     let φ : O hE→O H.face:=
      Quotient.lift (fun x=>if mO H.face x.1=v then p else mO H.face x.1) fun a b hav=>by
       have hah : ∀ z:H'.D,
        (if mO H.face (hE z).1=v then p else mO H.face (hE z).1) =
        (if mO H.face z.1=v then p else mO H.face z.1):=fun z=>by
        have h9:(hE z).1=_:=hb z
        have hH:mO H.face (H.face z.1)=mO H.face z.1:=
         Zg (Zl ⟨1,by simp⟩)
        have hae:mO H.face d=v:=hal v hF;have hat:mO H.face (H.rev d)=p:=rfl;rw[h9]
        have hq:p≠v:=fun he=>by have:=Zz depth he;omega
        by_cases h1:H.face z.1=d
        ·rw[if_pos h1]
         have hz:mO H.face z.1=v:=by rw[← hH,h1,hae]
         by_cases haq:H.face (H.rev d)=H.rev d
         ·rw[if_pos haq]
          have hJ:mO H.face (H.face d)=v:=
           (Zg (Zl ⟨(1 : ℤ),by simp⟩)).trans hae
          rw[if_pos hJ,if_pos hz]
         ·rw[if_neg haq]
          have hai:mO H.face (H.face (H.rev d))=p:=
           Zg (Zl ⟨(1 : ℤ),by simp⟩)
          rw[if_neg (by rw[hai];exact hq),if_pos hz,hai]
        ·rw[if_neg h1]
         by_cases h2:H.face z.1=H.rev d
         ·rw[if_pos h2]
          have hz:mO H.face z.1=p:=by rw[← hH,h2,hat]
          by_cases haf:H.face d=d
          ·rw[if_pos haf]
           have hai:mO H.face (H.face (H.rev d))=p:=
            Zg (Zl ⟨(1 : ℤ),by simp⟩)
           rw[if_neg (by rw[hai];exact hq),if_neg (by rw[hz];exact hq),hai,hz]
          ·rw[if_neg haf]
           have hJ:mO H.face (H.face d)=v:=
            (Zg (Zl ⟨(1 : ℤ),by simp⟩)).trans hae
           rw[if_pos hJ,if_neg (by rw[hz];exact hq),hz]
         ·rw[if_neg h2,hH]
       obtain ⟨k,hk⟩:=pNe hE hav
       have had : ∀ m : ℕ,
        (if mO H.face ((hE ^ m) a).1=v then p else mO H.face ((hE ^ m) a).1) =
        (if mO H.face a.1=v then p else mO H.face a.1):=fun m=>by
        induction m with
        | zero=>rfl
        | succ m ih'=>rw[ZU,Zo,hah,ih']
       rw[← hk,had]
     have hφ_ne_v : ∀ q':O hE,φ q'≠v:=fun q'=>
      Quotient.inductionOn q' fun x=>by
       dsimp only [φ,Quotient.lift_mk]
       split_ifs with h
       ·exact fun he=>by have:=Zz depth he;omega
       ·exact h
     have hφ_surj : ∀ u:O H.face,u≠v→∃ q':O hE,φ q'=u:=fun u hu=>by
      obtain ⟨x,hx⟩:=Zj u
      by_cases hau:x=d
      ·exact absurd (by change mO H.face x=u at hx;rw[← hx,hau,hal v hF]) hu
      ·by_cases haj:x=H.rev d
       ·have haa:u=p:=by change mO H.face x=u at hx;rw[← hx,haj]
        subst haa
        by_cases haq:H.face (H.rev d)=H.rev d
        ·have haf:H.face d≠d:=fun h=>hB ⟨h,haq⟩
         have hW:H.face d≠H.rev d:=fun h=>hN ⟨(1 : ℤ),by simpa using h⟩;refine ⟨mO hE ⟨H.face d,haf,hW⟩,?_⟩
         change (if mO H.face (H.face d)=v then p else mO H.face (H.face d))=p
         have hD:mO H.face (H.face d)=v:=
          (Zg (Zl ⟨(1 : ℤ),by simp;rfl⟩)).trans (hal v hF)
         rw[if_pos hD]
        ·have hV:H.face (H.rev d)≠d:=fun h=>hN (Zl ⟨(1 : ℤ),by simpa using h⟩)
         refine ⟨mO hE ⟨H.face (H.rev d),hV,haq⟩,?_⟩
         change (if mO H.face (H.face (H.rev d))=v then p else mO H.face (H.face (H.rev d)))=p
         have hL:mO H.face (H.face (H.rev d))=p:=
          Zg (Zl ⟨(1 : ℤ),by simp⟩)
         have hq:p≠v:=fun he=>by have:=Zz depth he;omega
         rw[if_neg (by rw[hL];exact hq),hL]
       ·refine ⟨mO hE ⟨x,hau,haj⟩,?_⟩;change (if mO H.face x=v then p else mO H.face x)=u;rw[show mO H.face x=u from hx,if_neg hu]
     have hφ_inj:Function.Injective φ:=by
      have hP:Finset.image φ univ=Finset.univ.erase v:=by ext u;simp only [mem_image,mem_univ,true_and,mem_erase,and_true];exact ⟨fun ⟨q',ham⟩=>ham▸hφ_ne_v q',hφ_surj u⟩
      have hh:(Finset.univ.image φ).card=(univ:Finset (O hE)).card:=by
       rw[hP,card_erase_of_mem (mem_univ v),card_univ,card_univ]
       have:nO hE+1=nO H.face:=hao
       change nO H.face-1=nO hE;omega
      exact (Finset.card_image_iff.mp hh) |> fun h=>fun a b hav=>
       h (mem_univ a) (mem_univ b) hav
     obtain ⟨r0',h3⟩:=hφ_surj r0 (Ne.symm hF);let hn:O hE→ℕ:=fun q'=>depth (φ q')
     let hR : ∀ q':O hE,q'≠r0'→H'.D:=fun q' ham=>
      let u:=φ q';have hS:u≠r0:=fun he=>ham (hφ_inj (he.trans h3.symm));let x:=par u hS
      have hau:x≠d:=fun he=>hφ_ne_v q' (by
       have hM:u=v:=by have h1:=hal u hS;change mO H.face x=u at h1;rw[← h1,he,hal v hF]
       exact hM)
      have haj:x≠H.rev d:=fun he=>by
       have haa:u=p:=(by have h1:=hal u hS;change mO H.face x=u at h1;rw[← h1,he]);have h0:depth (mO H.face (H.rev x))+1=depth u:=h7 u hS;have hy:mO H.face (H.rev x)=v:=(by rw[he,H.rev_invol,hal v hF]);rw[hy,haa] at h0;omega
      ⟨x,hau,haj⟩
     have hr:nO hE < n:=by
      have:nO hE+1=nO H.face:=hao;omega
     exact ih (nO hE) hr H' h6 le_rfl (fun x=>hg x.1) hak
      hd hf r0' hn hR
      (by simp[hn,h3,hT])
      (fun q' ham=>by
       apply hφ_inj
       change (if mO H.face (par (φ q') _ )=v then p else mO H.face (par (φ q') _ ))=φ q'
       rw[hal,if_neg (hφ_ne_v q')])
      (fun q' ham=>by
       change depth (if mO H.face (H.rev (par (φ q') _ ))=v then p else mO H.face (H.rev (par (φ q') _ )))+1=depth (φ q')
       have ht:mO H.face (H.rev (par (φ q') _))≠v:=fun he=>by
        have:=h7 (φ q') (fun h=>ham (hφ_inj (h.trans h3.symm)))
        rw[he] at this;have hmax:=hs (φ q') (mem_erase.mpr ⟨fun h=>ham (hφ_inj (h.trans h3.symm)),mem_univ _⟩);omega
       rw[if_neg ht];exact h7 (φ q') _)
      (fun x hx=>by
       obtain ⟨u,hS,hO⟩:=ha x.1 hx
       have hac:u≠v:=fun he=>by
        subst he
        rcases hO with h1 | h2
        ·exact x.2.1 h1
        ·exact x.2.2 (by rw[← H.rev_invol x.1,h2])
       obtain ⟨q',ham⟩:=hφ_surj u hac;have hY:q'≠r0':=fun he=>hS (by rw[← ham,he,h3]);refine ⟨q',hY,?_⟩
       rcases hO with h1 | h2
       ·left;apply Zx;show x.1=par (φ q') _;subst ham;exact h1
       ·right;apply Zx;show H.rev x.1=par (φ q') _;subst ham;exact h2)
      f₁ f₂
 exact hZ (nO (vO G)) hA id le_rfl (fun _=>rfl)
  (by rw[q7 G.rev G.face G.rev_invol] at hconn;exact hconn)
  (fun x=>by
   change mO G.face (G.face (G.rev (G.rev x)))=mO G.face x
   rw[G.rev_invol];exact Zg (Zl ⟨1,by simp⟩))
  (fun f=>Quotient.inductionOn f fun x=>⟨x,rfl⟩)
  T.root T.depth T.parent T.depth_root T.tail_parent T.depth_head
  (fun x hx=>by
   rcases hx with ⟨v,hv,rfl⟩ | ⟨v,hv,h⟩
   ·exact ⟨v,hv,Or.inl rfl⟩
   ·exact ⟨v,hv,Or.inr h⟩)
lemma QO {V E:Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
 (src dst:E→V)
 (revE:E→E) (_hrev_invol : ∀ e,revE (revE e)=e)
 (hl : ∀ e,src (revE e)=dst e)
 (ht : ∀ v:V,(Finset.univ.filter fun e:E=>src e=v).card≤3)
 (side:E→Finset V)
 (hg : ∀ e,dst e∈side e∧src e∉side e)
 (hf : ∀ e,side (revE e)=(side e)ᶜ)
 (he : ∀ e₁ e₂ : E,e₂≠e₁→e₂≠revE e₁→src e₂=dst e₁→
  side e₂⊆side e₁ \ {dst e₁})
 (hb : ∀ e:E,∀ x∈side e,x=dst e∨
  ∃ e':E,src e'=dst e∧e'≠revE e∧x∈side e')
 (hne:Nonempty E)
 (w:V→ℕ) (hD : ∀ v:V,w v≤1)
 (N : ℕ) (hN : ∑ v:V,w v=N) :
 ∃ e:E,3*(∑ v∈side e,w v)≤2*N+2∧3*(∑ v∈(side e)ᶜ,w v)≤2*N+2:=by
 by_contra hA
 push Not at hA;let hy:Finset E:=Finset.univ.filter fun e:E=>2*N+2 < 3*(∑ v∈side e,w v)
 have hi : ∀ e:E,(∑ v∈side e,w v)+(∑ v∈(side e)ᶜ,w v)=N:=fun e=>by rw[Finset.sum_add_sum_compl,hN]
 have hj:hy.Nonempty:=by
  let e0:E:=Classical.arbitrary E
  by_cases h1:2*N+2 < 3*(∑ v∈side e0,w v)
  ·exact ⟨e0,mem_filter.mpr ⟨mem_univ _,h1⟩⟩
  ·have h2:=hA e0 (by omega)
   refine ⟨revE e0,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
   rw[hf];exact h2
 obtain ⟨e,hq,hr⟩:=Finset.exists_min_image hy (fun x=>(side x).card) hj;have he_heavy:2*N+2 < 3*(∑ v∈side e,w v):=(mem_filter.mp hq).2;let v:=dst e;let hC:Finset E:=Finset.univ.filter fun e':E=>src e'=v∧e'≠revE e
 have hk: hC.card≤2:=by
  have hm:revE e∈Finset.univ.filter fun e':E=>src e'=v:=
   mem_filter.mpr ⟨mem_univ _,hl e⟩
  have hz:hC⊆(Finset.univ.filter fun e':E=>src e'=v).erase (revE e):=fun x hx=>by have ⟨hs,hn⟩:=(mem_filter.mp hx).2;exact mem_erase.mpr ⟨hn,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  have hF:=card_le_card hz;rw[card_erase_of_mem hm] at hF
  have:=ht v;omega
 have hc : ∀ e'∈hC,3*(∑ u∈side e',w u)+3≤N:=fun e' hE=>by
  have ⟨hsrc',hne_re⟩:=(mem_filter.mp hE).2
  have hw:e'≠e:=fun h=>by
   have h1:src e'=src e:=(by rw[h]);exact (hg e).2 (by rw[← h1];rw[hsrc'];exact (hg e).1)
  have hu:=he e e' hw hne_re hsrc'
  have hlt_card:(side e').card < (side e).card:=by
   have hF:=card_le_card hu
   rw[show side e \ {dst e}=(side e).erase (dst e) from by ext z;simp[and_comm],
    card_erase_of_mem (hg e).1] at hF
   have hpos:0 < (side e).card:=Finset.card_pos.mpr ⟨v,(hg e).1⟩;omega
  have hnot_heavy : ¬ (2*N+2 < 3*(∑ u∈side e',w u)):=fun hh=>by
   have:=hr e' (mem_filter.mpr ⟨mem_univ _,hh⟩);omega
  have hcomp_heavy:=hA e' (by omega);have hsum':=hi e';omega
 have hB:side e⊆insert v (hC.biUnion side):=fun x hx=>by
  rcases hb e x hx with rfl | ⟨e',hs',hne',hx'⟩
  ·exact Finset.mem_insert_self _ _
  ·exact Finset.mem_insert_of_mem (mem_biUnion.mpr ⟨e',mem_filter.mpr ⟨mem_univ _,hs',hne'⟩,hx'⟩)
 have hp : ∑ u∈side e,w u≤w v+∑ e'∈hC,∑ u∈side e',w u:=by
  calc ∑ u∈side e,w u
   ≤∑ u∈insert v (hC.biUnion side),w u:=
    Finset.sum_le_sum_of_subset_of_nonneg hB (fun _ _ _=>Nat.zero_le _)
   _≤w v+∑ u∈hC.biUnion side,w u:=by
    by_cases hv:v∈hC.biUnion side
    ·rw[Finset.insert_eq_of_mem hv];omega
    ·rw[Finset.sum_insert hv]
   _≤w v+∑ e'∈hC,∑ u∈side e',w u:=Nat.add_le_add_left (by
    clear hB hc hk
    induction hC using Finset.induction_on with
    | empty=>simp
    | insert a s ha ihs=>
     rw[Finset.biUnion_insert,Finset.sum_insert ha]
     calc ∑ u∈side a∪s.biUnion side,w u
      ≤∑ u∈side a,w u+∑ u∈s.biUnion side,w u:=by have h:=Finset.sum_union_inter (s₁:=side a) (s₂:=s.biUnion side) (f:=w);omega
      _≤∑ u∈side a,w u+∑ e'∈s,∑ u∈side e',w u:=Nat.add_le_add_left ihs _) _
 have h3_out:3 * ∑ e'∈hC,∑ u∈side e',w u≤2*(N-3):=by
  have hd : ∑ e'∈hC,(3 * ∑ u∈side e',w u)≤∑ _e'∈hC,(N-3):=
   sum_le_sum fun e' hE=>by have:=hc e' hE;omega
  rw[← Finset.mul_sum,Finset.sum_const,smul_eq_mul] at hd;exact hd.trans (Nat.mul_le_mul_right (N-3) hk)
 have hN_ge3: 3≤N:=by
  by_cases ho:hC.Nonempty
  ·obtain ⟨e',hE⟩:=ho;have:=hc e' hE;omega
  ·have:hC=∅:=Finset.not_nonempty_iff_eq_empty.mp ho
   rw[this] at hp;simp at hp
   have:=hD v;have:=hi e;omega
 have:=hD v;omega
namespace VCMap
variable {T:Finset F} {L : ℕ}
lemma foldLeaf (M:VCMap T L) {d:M.D} (hd:M.face.SameCycle d M.outer)
 (hq:M.face d=M.rev d) (hi:M.face (M.rev d)≠d) :
 ∃ M':VCMap T L,
  Fintype.card M'.D+2=Fintype.card M.D∧
  M'.area=M.area∧
  M'.perim+2=M.perim∧
  (∃ g:F,M'.bdry=g*M.bdry*g⁻¹)∧
  ∃ (emb:M'.D→M.D),Function.Injective emb∧
   (∀ x:M'.D,M'.lbl x=M.lbl (emb x))∧
   (∀ x y:M'.D,M'.rev x=y→M.rev (emb x)=emb y)∧
   (∀ x:M'.D,M'.face.SameCycle x M'.outer↔M.face.SameCycle (emb x) M.outer)∧
   (∀ x:M'.D,¬ M'.face.SameCycle x M'.outer→
    (fL M'.face x).map emb=fL M.face (emb x))∧
   (∀ x:M'.D,emb x≠d∧emb x≠M.rev d)∧
   (∀ x:M.D,x≠d→x≠M.rev d→∃ y:M'.D,emb y=x):=by
 classical
 have h:=fLd M.rev M.face M.rev_invol M.rev_ne hq hi;let hz:=M.rev.trans M.face;let v1:=swap d (hz d)*hz;obtain ⟨hJ,hv,hp,hV,hF,hC,hm⟩:=h;let hB:=rR M.rev M.rev_invol d;let hs:=rF v1 hJ hv;let ht:=hB.trans hs;have hA:=QR M.rev M.face M.rev_invol M.rev_ne hq hi ht hm;obtain ⟨hw,hD,hk,hh,hb⟩:=hA;let hG:DP M.rev d:=⟨((fL M.face (M.rev d)).tail.dropLast).head hw,hD _ (ZH hw)⟩
 have hout'_sc:M.face.SameCycle hG.1 M.outer:=by
  have h1:M.face.SameCycle (M.rev d) d:=Zl ⟨1,by simpa using hq⟩
  have h2:M.face.SameCycle (M.rev d) hG.1:=(mFL M.face (M.rev d) hG.1).mp (by
   rw[hh];exact Kf _ (List.mem_append_left _ (ZH hw)))
  exact (h2.symm.trans h1).trans hd
 have ha : ∀ x:DP M.rev d,SameCycle ht x hG↔M.face.SameCycle x.1 M.outer:=by
  intro x;constructor
  ·intro hx
   have hK:x∈fL ht hG:=(mFL ht hG x).mpr hx.symm
   have:x.1∈(fL ht hG).map Subtype.val:=Ke hK
   rw[hk] at this
   have hn:M.face.SameCycle (M.rev d) x.1:=(mFL M.face (M.rev d) x.1).mp (by
    rw[hh];exact Kf _ (List.mem_append_left _ this))
   have h1:M.face.SameCycle (M.rev d) d:=Zl ⟨1,by simpa using hq⟩;exact (hn.symm.trans h1).trans hd
  ·intro hx
   by_contra hO
   have hP : ¬ M.face.SameCycle x.1 d:=fun h=>hO (by
    have hK:x.1∈fL M.face (M.rev d):=(mFL M.face (M.rev d) x.1).mpr
     ((Zl ⟨1,by simpa using hq⟩).trans h.symm)
    rw[hh] at hK
    have ho:x.1∈(fL M.face (M.rev d)).tail.dropLast:=by
     rcases List.mem_cons.mp hK with h1 | h2
     ·exact absurd h1 x.2.2
     ·rcases List.mem_append.mp h2 with h3 | h4
      ·exact h3
      ·exact absurd (List.mem_singleton.mp h4) x.2.1
    have hf:x∈fL ht hG:=by rw[← hk] at ho;obtain ⟨y,hy,hN⟩:=List.mem_map.mp ho;rwa [Zx hN] at hy
    exact ((mFL ht hG x).mp hf).symm)
   exact hP (hx.trans hd.symm)
 have hc:hB.trans ht=hs:=by ext z;simp[ht,hB,Zu,q8]
 let M':VCMap T L:=
  { D:=DP M.rev d
    rev:=hB
    face:=ht
    rev_invol:=q8 M.rev M.rev_invol d
    rev_ne:=Qe M.rev M.rev_invol M.rev_ne d
    lbl:=fun x=>M.lbl x.1
    lbl_rev:=fun x=>M.lbl_rev x.1
    outer:=hG
    hconn:=by rw[hC];exact M.hconn
    hgenus:=by rw[hc];have hg:=M.hgenus;obtain ⟨E,hE⟩:=eCi M.rev M.rev_invol M.rev_ne;change nO M.face+nO hz=Fintype.card M.D / 2+2 at hg;change Fintype.card (DP M.rev d)+2=Fintype.card M.D at hp;change nO hs+1=nO hz at hV;change nO ht=nO M.face at hF;omega
    hinner:=fun x hx=>by
     have hM : ¬ M.face.SameCycle x.1 M.outer:=fun h=>hx ((ha x).mpr h);have hP : ¬ M.face.SameCycle x.1 d:=fun h=>hM (h.trans hd);have hH:=hb x hP
     have hI:fN ht x=fN M.face x.1:=by
      have:=Zz List.length hH;simpa[fLl] using this
     have hu:fW ht (fun z=>M.lbl z.1) x=fW M.face M.lbl x.1:=(by unfold fW;rw[← hH,Ka];rfl);rw[hI,hu];exact M.hinner x.1 hM }
 refine ⟨M',hp,?_,?_,?_,Subtype.val,Subtype.val_injective,fun _=>rfl,
  fun x y h=>by exact Zz Subtype.val h,
  ha,
  fun x hx=>hb x (fun h=>hx ((ha x).mpr (h.trans hd))),
  fun x=>x.2,fun x h1 h2=>⟨⟨x,h1,h2⟩,rfl⟩⟩
 ·have h1:=M'.area_add_one;have h2:=M.area_add_one;change M'.area+1=nO ht at h1;change M.area+1=nO M.face at h2;change nO ht=nO M.face at hF;omega
 ·have h1:M'.perim=((fL M.face (M.rev d)).tail.dropLast).length:=by
   unfold perim;have:=Zz List.length hk;simpa[fLl] using this
  have h2:M.perim=(fL M.face (M.rev d)).length:=by
   have hL:M.face.SameCycle M.outer (M.rev d):=
    hd.symm.trans (⟨1,by simpa using hq⟩:M.face.SameCycle d (M.rev d))
   rw[perim,qA M.face hL,fLl]
  rw[h1,h2,hh];simp
 ·have hl:M.face.SameCycle M.outer (M.rev d):=
   hd.symm.trans ⟨1,by simpa using hq⟩
  obtain ⟨g,hg⟩:=fWc M.face M.lbl hl;refine ⟨FreeGroup.mk [M.lbl d]*g,?_⟩
  have hj:M'.bdry=FreeGroup.mk (((fL M.face (M.rev d)).tail.dropLast).map M.lbl):=by unfold bdry fW;rw[← hk,Ka];rfl
  have he:fW M.face M.lbl (M.rev d) =
   (FreeGroup.mk [M.lbl d])⁻¹*FreeGroup.mk (((fL M.face (M.rev d)).tail.dropLast).map M.lbl) *
    FreeGroup.mk [M.lbl d]:=by
   unfold fW
   conv_lhs=>rw[hh]
   simp only [ZY,ZZ,List.map_nil]
   rw[show M.lbl (M.rev d) :: (List.map M.lbl (fL M.face (M.rev d)).tail.dropLast ++ [M.lbl d]) =
    [M.lbl (M.rev d)] ++ List.map M.lbl (fL M.face (M.rev d)).tail.dropLast ++ [M.lbl d] by simp]
   simp only [fGma,M.lbl_rev d,mSil]
  rw[hj]
  have h1:FreeGroup.mk [M.lbl d]*(g*M.bdry*g⁻¹)*(FreeGroup.mk [M.lbl d])⁻¹ =
   FreeGroup.mk [M.lbl d]*fW M.face M.lbl (M.rev d)*(FreeGroup.mk [M.lbl d])⁻¹:=by
   rw[bdry,hg]
  rw[he] at h1
  have hr:FreeGroup.mk [M.lbl d]*((FreeGroup.mk [M.lbl d])⁻¹ *
   FreeGroup.mk (((fL M.face (M.rev d)).tail.dropLast).map M.lbl)*FreeGroup.mk [M.lbl d]) *
   (FreeGroup.mk [M.lbl d])⁻¹ =
   FreeGroup.mk (((fL M.face (M.rev d)).tail.dropLast).map M.lbl):=by group
  rw[← hr,← h1];group
end VCMap
lemma qc {α : Type*} [Fintype α] [DecidableEq α]
 (σ : Perm α) (h:Fintype.card α < 2*nO σ) :
 ∃ x : α,σ x=x:=by
 by_contra ha
 push Not at ha
 have hb : ∀ q:O σ,2≤fN σ q.out:=fun q=>by have hpos:=Qo σ q.out;have hne1:fN σ q.out≠1:=fun h1=>ha q.out ((q3 σ q.out).mp h1);omega
 have hsum:=qT σ
 have hle:2*nO σ≤∑ q:O σ,fN σ q.out:=by
  calc 2*nO σ
   = ∑ _q:O σ,2:=by rw[Finset.sum_const,smul_eq_mul,card_univ,mul_comm];rfl
   _≤∑ q:O σ,fN σ q.out:=sum_le_sum fun q _=>hb q
 omega
namespace VCMap
variable {T:Finset F} {L : ℕ}
lemma mergeEdge (M:VCMap T L) {d:M.D} (hd:M.face.SameCycle d M.outer)
 (hj : ¬ M.face.SameCycle d (M.rev d))
 (he : ¬ (M.face d=d∧M.face (M.rev d)=M.rev d)) (_harea: 1 ≤ M.area) :
 ∃ M':VCMap T L,
  Fintype.card M'.D+2=Fintype.card M.D∧
  M'.area+1=M.area∧
  (∃ c:F,M.bdry=c*(M'.bdry*(fW M.face M.lbl (M.rev d))⁻¹)*c⁻¹):=by
 classical
 obtain ⟨hz,hs,hi,hV,hF,hn,hb⟩:=
  mEd M.rev M.face M.rev_invol M.rev_ne hj he
 let hq:=M.rev.trans M.face;let v1:=swap d (hq d)*hq;let v2:=swap (M.rev d) (v1 (M.rev d))*v1;let ht:=rR M.rev M.rev_invol d;let hk:=rF v2 hz hs;let hl:=ht.trans hk;have hc:ht.trans hl=hk:=(by ext z;simp[hl,ht,Zu,q8]);have hr:=QG M.rev M.face M.rev_invol M.rev_ne hj he hl hb;obtain ⟨hp,hu,hh,ha⟩:=hr;let t₁:=(fL M.face d).tail;let t₂:=(fL M.face (M.rev d)).tail;let hv:DP M.rev d:=⟨(t₁ ++ t₂).head hp,hu _ (ZH hp)⟩;have hC_pos:0 < nC ht hl:=Fintype.card_pos_iff.mpr ⟨mC ht hl hv⟩
 have hC:nC ht hl=1:=by
  have:=M.hconn;change nC ht hl≤nC M.rev M.face at hn;omega
 let M':VCMap T L:=
  { D:=DP M.rev d
    rev:=ht
    face:=hl
    rev_invol:=q8 M.rev M.rev_invol d
    rev_ne:=Qe M.rev M.rev_invol M.rev_ne d
    lbl:=fun x=>M.lbl x.1
    lbl_rev:=fun x=>M.lbl_rev x.1
    outer:=hv
    hconn:=hC
    hgenus:=by rw[hc];have hg:=M.hgenus;obtain ⟨E,hE⟩:=eCi M.rev M.rev_invol M.rev_ne;change nO M.face+nO hq=Fintype.card M.D / 2+2 at hg;change Fintype.card (DP M.rev d)+2=Fintype.card M.D at hi;change nO hk=nO hq at hV;change nO hl+1=nO M.face at hF;omega
    hinner:=fun x hx=>by
     have hI : ¬ M.face.SameCycle x.1 d:=fun h=>hx (by
      have hm:x.1∈t₁:=by
       have:=(mFL M.face d x.1).mpr h.symm
       rw[QJ M.face d] at this;exact (List.mem_cons.mp this).resolve_left x.2.1
      have hA:x.1∈(fL hl hv).map Subtype.val:=(by rw[hh];exact List.mem_append_left _ hm);obtain ⟨y,hy,hD⟩:=List.mem_map.mp hA
      have:y=x:=Zx hD
      exact ((mFL hl hv x).mp (this▸hy)).symm)
     have hJ : ¬ M.face.SameCycle x.1 (M.rev d):=fun h=>hx (by
      have hm:x.1∈t₂:=by
       have:=(mFL M.face (M.rev d) x.1).mpr h.symm
       rw[QJ M.face (M.rev d)] at this;exact (List.mem_cons.mp this).resolve_left x.2.2
      have hA:x.1∈(fL hl hv).map Subtype.val:=(by rw[hh];exact List.mem_append_right _ hm);obtain ⟨y,hy,hD⟩:=List.mem_map.mp hA
      have:y=x:=Zx hD
      exact ((mFL hl hv x).mp (this▸hy)).symm)
     have hm:=ha x hI hJ
     have hw:fN hl x=fN M.face x.1:=by
      have:=Zz List.length hm;simpa[fLl] using this
     have ho:fW hl (fun z=>M.lbl z.1) x=fW M.face M.lbl x.1:=(by unfold fW;rw[← hm,Ka];rfl);rw[hw,ho];exact M.hinner x.1 (fun h=>hI (h.trans hd.symm)) }
 refine ⟨M',hi,?_,?_⟩
 ·have h1:=M'.area_add_one;have h2:=M.area_add_one;change M'.area+1=nO hl at h1;change M.area+1=nO M.face at h2;change nO hl+1=nO M.face at hF;omega
 ·obtain ⟨g,hg⟩:=fWc M.face M.lbl hd
  refine ⟨g*FreeGroup.mk [M.lbl d],?_⟩
  have hB:fW M.face M.lbl d=FreeGroup.mk [M.lbl d]*FreeGroup.mk (t₁.map M.lbl):=
   fWh M.face M.lbl d
  have hH:fW M.face M.lbl (M.rev d)=(FreeGroup.mk [M.lbl d])⁻¹*FreeGroup.mk (t₂.map M.lbl):=by
   have:=fWh M.face M.lbl (M.rev d)
   rwa [M.lbl_rev d,mSil] at this
  have hG:M'.bdry=FreeGroup.mk (t₁.map M.lbl)*FreeGroup.mk (t₂.map M.lbl):=by
   unfold bdry fW;have hf:(fL hl hv).map (fun x=>M.lbl x.1)=(t₁ ++ t₂).map M.lbl:=(by rw[← hh,Ka];rfl);rw[hf,ZZ,fGma]
  rw[bdry,hg,hB,hG,hH];group
lemma toFac (M:VCMap T L) :
 ∃ l:List F,iF T l∧l.prod=M.bdry∧l.length=M.area:=by
 have hA : ∀ n : ℕ,∀ M:VCMap T L,M.area≤n→
  ∃ l:List F,iF T l∧l.prod=M.bdry∧l.length=M.area:=by
  intro n;induction n using Nat.strong_induction_on with
  | h n ih=>
   intro M hle
   by_cases h0:M.area=0
   ·
    have hl : ∀ m : ℕ,∀ M:VCMap T L,Fintype.card M.D≤m→M.area=0→M.bdry=1:=by
     intro m;induction m using Nat.strong_induction_on with
     | h m ihm=>
      intro M hcm ha0;have hy:nO M.face=1:=by have:=M.area_add_one;omega
      have hV:nO (M.rev.trans M.face)=Fintype.card M.D / 2+1:=by
       have:=M.hgenus;omega
      obtain ⟨E,hE⟩:=eCi M.rev M.rev_invol M.rev_ne;obtain ⟨x,hx⟩:=qc (M.rev.trans M.face) (by omega);let d:=M.rev x
      have hf:M.face d=M.rev d:=by
       have:M.face (M.rev x)=x:=hx;rwa [M.rev_invol]
      have ha:M.face.SameCycle d M.outer:=by exact Zh (Fintype.card_le_one_iff.mp hy.le (mO M.face d) (mO M.face M.outer))
      by_cases hq:M.face (M.rev d)=d
      ·have hz:fL M.face d=[d,M.rev d]:=
        QH M.face [d,M.rev d] (by simp) (by simp[(M.rev_ne d).symm]) (by simp[hf]) (by simp[hq])
       obtain ⟨g,hg⟩:=fWc M.face M.lbl ha;rw[bdry,hg,fW,hz];simp only [ZY,List.map_nil,M.lbl_rev d]
       rw[show [M.lbl d,iL (M.lbl d)]=[M.lbl d] ++ [iL (M.lbl d)] from rfl,
        fGma,mSil]
       group
      ·obtain ⟨M',hcard',ht,_,⟨g,hg⟩,_⟩:=M.foldLeaf ha hf hq
       have h1:=ihm (Fintype.card M'.D) (by omega) M' le_rfl (by omega);rw[h1] at hg
       calc M.bdry=g⁻¹*(g*M.bdry*g⁻¹)*g:=by group
        _=g⁻¹*1*g:=by rw[← hg]
        _=1:=by group
    exact ⟨[],isFacT_nil T,(hl (Fintype.card M.D) M le_rfl h0).symm,by simp[h0]⟩
   ·have hr: 1≤M.area:=by omega
    obtain ⟨d,ha,hh⟩:=M.outer_has_non_outer_edge hr
    by_cases hi:M.face d=d∧M.face (M.rev d)=M.rev d
    ·have hm:fL M.face d=[d]:=QH M.face [d] (by simp) (by simp) (by simp) (by simp[hi.1])
     have hn:fL M.face (M.rev d)=[M.rev d]:=QH M.face [M.rev d] (by simp) (by simp) (by simp) (by simp[hi.2]);obtain ⟨g,hg⟩:=fWc M.face M.lbl ha
     have he:iF T [(fW M.face M.lbl (M.rev d))⁻¹]:=
      QN (M.hinner (M.rev d) hh).2
     have hu:fW M.face M.lbl d=(fW M.face M.lbl (M.rev d))⁻¹:=by unfold fW;rw[hm,hn];simp[M.lbl_rev d,mSil]
     have hw:M.area=1:=by
      have hs : ∀ a b:M.D,(cS M.rev M.face).r a b→
       ((a=d∨a=M.rev d)↔(b=d∨b=M.rev d)):=fun a b hab=>by
       induction hab with
       | rel u v huv=>
        rcases huv with rfl | rfl
        ·constructor
         ·rintro (h | h) <;> [exact Or.inr (by rw[h]);exact Or.inl (by rw[h,M.rev_invol])]
         ·rintro (h | h) <;> [exact Or.inr (by have:=Zz M.rev h;rwa [M.rev_invol] at this);exact Or.inl (by have:=Zz M.rev h;rwa [M.rev_invol,M.rev_invol] at this)]
        ·constructor
         ·rintro (h | h) <;> subst h
          ·exact Or.inl hi.1
          ·exact Or.inr hi.2
         ·rintro (hv | hv)
          ·left;exact M.face.injective (hv.trans hi.1.symm)
          ·right;exact M.face.injective (hv.trans hi.2.symm)
       | refl _=>rfl | symm _ _ _ ih=>exact ih.symm | trans _ _ _ _ _ ih1 ih2=>exact ih1.trans ih2
      have hp:(univ:Finset M.D)⊆{d,M.rev d}:=fun x _=>by
       rcases (hs d x (Zh (Fintype.card_le_one_iff.mp M.hconn.le (mC _ _ d) (mC _ _ x)))).mp (Or.inl rfl) with rfl | rfl <;> simp
      have hcard_le:Fintype.card M.D≤2:=(card_le_card hp).trans Finset.card_le_two;have hperim:M.perim=1:=(by rw[perim,qA M.face ha.symm,(q3 _ _).mpr hi.1]);have hsum:=M.card_eq_perim_add_L_area
      have ho:0 < L:=Nat.pos_of_ne_zero fun h0L=>by
       have:=(M.hinner (M.rev d) hh).1
       rw[(q3 _ _).mpr hi.2] at this;omega
      have h1: L*M.area≤1:=(by omega);have h2: 1≤L*M.area:=Nat.mul_pos ho hr;exact Nat.eq_one_of_mul_eq_one_left (le_antisymm h1 h2)
     exact ⟨[g*(fW M.face M.lbl (M.rev d))⁻¹*g⁻¹],QP he g,
      by simp only [List.prod_singleton,bdry,hg,hu],by simp[hw]⟩
    ·have hd : ¬ M.face.SameCycle d (M.rev d):=fun h=>hh (h.symm.trans ha)
     obtain ⟨M',_,ht,c,hc⟩:=M.mergeEdge ha hd hi hr;obtain ⟨l',hj,hb,hk⟩:=ih M'.area (by omega) M' le_rfl
     have he:iF T [(fW M.face M.lbl (M.rev d))⁻¹]:=
      QN (M.hinner (M.rev d) hh).2
     refine ⟨(l' ++ [(fW M.face M.lbl (M.rev d))⁻¹]).map fun x=>c*x*c⁻¹,
      iFc (Qi hj he) c,?_,by simp[hk];omega⟩
     rw[OMA.R_mo_55737_R1_H1_R1.prod_map_conj,Kq,hb];simpa using hc.symm
 exact hA M.area M le_rfl
end VCMap
namespace VCMap
variable {T:Finset F} {L : ℕ}
lemma qG {α : Type*} [Fintype α] [DecidableEq α]
 (v:Perm α) (a b : α) :
 nO (v*swap a b)=nO (swap a b*v):=by
 let s:=swap a b;have ha : ∀ x,s (s x)=x:=fun x=>Equiv.swap_apply_self a b x
 have hc : ∀ (p q:Perm α),(∀ x,p (s x)=s (q x))→
  ∀ (n : ℤ) (x : α),(p ^ n) (s x)=s ((q ^ n) x):=fun p q hcomm n=>by
  have hb : ∀ x,p⁻¹ (s x)=s (q⁻¹ x):=fun x=>by apply p.injective;simp[hcomm]
  induction n using Int.induction_on with
  | zero=>intro x;rfl
  | succ n ih=>
   intro x;rw[zpow_add_one];change (p ^ (n : ℤ)) (p (s x))=s ((q ^ (n : ℤ)) (q x));rw[hcomm,ih]
  | pred n ih=>
   intro x;rw[show (-(n : ℤ)-1)=-(n : ℤ)+(-1) by ring,zpow_add,zpow_add,zpow_neg_one,zpow_neg_one]
   change (p ^ (-(n : ℤ))) (p⁻¹ (s x))=s ((q ^ (-(n : ℤ))) (q⁻¹ x));rw[hb,ih]
 have h1 : ∀ x,(s*v) (s x)=s ((v*s) x):=fun x=>by simp[Zo]
 have h2 : ∀ x,(v*s) (s x)=s ((s*v) x):=fun x=>by simp[Zo,ha]
 let e:O (v*s) ≃ O (s*v):=
  { toFun:=Quotient.lift (fun x=>mO (s*v) (s x)) fun x y ⟨k,hk⟩=>
     Zg ⟨k,by rw[hc _ _ h1,hk]⟩
    invFun:=Quotient.lift (fun x=>mO (v*s) (s x)) fun x y ⟨k,hk⟩=>
     Zg ⟨k,by rw[hc _ _ h2,hk]⟩
    left_inv:=fun q=>Quotient.inductionOn q fun x=>by simp[mO,ha]
    right_inv:=fun q=>Quotient.inductionOn q fun x=>by simp[mO,ha] }
 exact ZC e
lemma q4 {α : Type} [Fintype α] [DecidableEq α]
 (rev face:Perm α)
 (hb8 : ∀ x,rev (rev x)=x) (hdp : ∀ x,rev x≠x)
 (hconn:nC rev face=1)
 (hgenus:nO face+nO (rev.trans face)=Fintype.card α / 2+2)
 (d : α) (hv:face d≠rev d) (hL:face (rev d)≠d)
 (hlen3: 3 ≤ fN face d) :
 let f:=face d;let _p:=face.symm d;let _g:=face f;let S:={ x : α // x≠d∧x≠f }
 ∃ (hby hbe:Perm S) (gS:S),
  Fintype.card S+2=Fintype.card α∧
  nO hbe=nO face∧
  (nC hby hbe=1∧nO (hby.trans hbe)+1=nO (rev.trans face)∨
   nC hby hbe=2∧nO (hby.trans hbe)=nO (rev.trans face)+1)∧
  (∀ x:S,hby (hby x)=x)∧
  (∀ x:S,hby x≠x)∧
  (∀ x:S,(hby x).1=if x.1=rev d then rev f else if x.1=rev f then rev d else rev x.1)∧
  fL face d=d :: f :: (fL hbe gS).map Subtype.val∧
  (∀ x:S,¬ face.SameCycle x.1 d→(fL hbe x).map Subtype.val=fL face x.1)∧
  (∀ x:S,hbe.SameCycle x gS↔face.SameCycle x.1 d):=by
 intro f p g S;have hZ:f≠d:=fun h=>qQ face d (i:=1) (by omega) (by omega) (by simpa[f] using h);have haa:g≠d:=fun h=>qQ face d (i:=2) (by omega) (by omega) (by simpa[pow_two,g,f] using h);have hS:g≠f:=fun h=>hZ (face.injective h);have hY:p≠d:=fun h=>hZ (by have:=Zz face h;simpa[p,f] using this.symm);have hR:p≠f:=fun h=>haa (by have:=Zz face h;simpa[p,g,f] using this.symm);have hN:rev d≠d:=hdp d;have hI:rev d≠f:=hv.symm;have hw:rev f≠d:=fun h=>hv (by have:=Zz rev h;rwa [hb8] at this);have hz:rev f≠f:=hdp f;have hq:rev f≠rev d:=fun h=>hZ (rev.injective h)
 let hbs:S→S:=fun x=>
  if h1:x.1=rev d then ⟨rev f,hw,hz⟩
  else if h2:x.1=rev f then ⟨rev d,hN,hI⟩
  else ⟨rev x.1,fun h=>h1 (by have:=Zz rev h;rwa [hb8] at this),
   fun h=>h2 (by have:=Zz rev h;rwa [hb8] at this)⟩
 have hg : ∀ x:S,(hbs x).1=if x.1=rev d then rev f else if x.1=rev f then rev d else rev x.1:=fun x=>by
  dsimp only [hbs];by_cases h1:x.1=rev d
  ·rw[dif_pos h1,if_pos h1]
  ·by_cases h2:x.1=rev f
   ·rw[dif_neg h1,dif_pos h2,if_neg h1,if_pos h2]
   ·rw[dif_neg h1,dif_neg h2,if_neg h1,if_neg h2]
 have hd : ∀ x:S,hbs (hbs x)=x:=fun x=>by
  apply Zx;rw[hg,hg]
  by_cases h1:x.1=rev d
  ·rw[if_pos h1,if_neg hq,if_pos rfl,h1]
  ·by_cases h2:x.1=rev f
   ·rw[if_neg h1,if_pos h2,if_pos rfl,h2]
   ·have hc9:rev x.1≠rev d:=fun h=>x.2.1 (by rw[← hb8 x.1,h,hb8]);have hcu:rev x.1≠rev f:=fun h=>x.2.2 (by rw[← hb8 x.1,h,hb8]);rw[if_neg h1,if_neg h2,if_neg hc9,if_neg hcu,hb8]
 let hby:Perm S:={ toFun:=hbs,invFun:=hbs,left_inv:=hd,right_inv:=hd }
 let ha0:S→S:=fun x=>
  if h:x.1=p then ⟨g,haa,hS⟩
  else ⟨face x.1,fun h1=>h (by have:=Zz face.symm h1;simpa[p] using this),
   fun h1=>x.2.1 (face.injective h1)⟩
 let h7:S→S:=fun x=>
  if h:x.1=g then ⟨p,hY,hR⟩
  else ⟨face.symm x.1,fun h1=>x.2.2 (by have:=Zz face h1;simpa[f] using this),
   fun h1=>h (by have:=Zz face h1;simpa[g] using this)⟩
 have he : ∀ x:S,(ha0 x).1=if x.1=p then g else face x.1:=fun x=>by
  dsimp only [ha0];by_cases h:x.1=p
  ·rw[dif_pos h,if_pos h]
  ·rw[dif_neg h,if_neg h]
 have hc : ∀ x:S,(h7 x).1=if x.1=g then p else face.symm x.1:=fun x=>by
  dsimp only [h7];by_cases h:x.1=g
  ·rw[dif_pos h,if_pos h]
  ·rw[dif_neg h,if_neg h]
 let hbe:Perm S:=
  { toFun:=ha0,invFun:=h7
    left_inv:=fun x=>by
     apply Zx;rw[hc,he]
     by_cases h:x.1=p
     ·rw[if_pos h,if_pos rfl,h]
     ·have h2:face x.1≠g:=fun h1=>h (by have h':x.1=f:=face.injective h1;exact absurd h' x.2.2);rw[if_neg h,if_neg h2,Equiv.symm_apply_apply]
    right_inv:=fun x=>by
     apply Zx;rw[he,hc]
     by_cases h:x.1=g
     ·rw[if_pos h,if_pos rfl,h]
     ·have h2:face.symm x.1≠p:=fun h1=>x.2.1 (by have:=Zz face h1;simpa[p] using this);rw[if_neg h,if_neg h2,Zv] }
 let gS:S:=⟨g,fun h1=>qQ face d (i:=2) (by omega) (by omega) (by simpa[pow_two,g,f] using h1),
  fun h1=>qQ face d (i:=1) (by omega) (by omega) (by simpa using face.injective h1)⟩
 have hk : ∀ x:S,(hby x).1=if x.1=rev d then rev f else if x.1=rev f then rev d else rev x.1:=hg;have hf : ∀ x:S,(hbe x).1=if x.1=p then g else face x.1:=he
 have haq:Fintype.card S+2=Fintype.card α:=by
  have h1:Fintype.card S=(Finset.univ.filter fun x : α=>x≠d∧x≠f).card:=(by simp[S,Fintype.card_subtype]);have h2:Finset.univ.filter (fun x : α=>x≠d∧x≠f)=(Finset.univ.erase d).erase f:=by ext x;simp[and_comm]
  rw[h1,h2,card_erase_of_mem (mem_erase.mpr ⟨hZ,mem_univ _⟩),
   card_erase_of_mem (mem_univ d),card_univ]
  have: 2≤Fintype.card α:=by
   have:=card_le_card (subset_univ ({d,f} : Finset α))
   rw[card_pair hZ.symm] at this;exact this
  omega
 have hbu:fL face d=d :: f :: (fL face d).drop 2:=by
  have hU:(fL face d).length=fN face d:=fLl face d
  cases h1:fL face d with
  | nil=>simp[h1] at hU;omega
  | cons a l1=>
   have ha:a=d:=by
    have:=QJ face d;rw[h1] at this;exact (List.cons.inj this).1
   cases l1 with
   | nil=>simp[h1] at hU;omega
   | cons b l2=>
    have hb:b=f:=by
     have hct:=fLc face d;rw[h1] at hct
     have:=(List.isChain_cons_cons.mp hct).1;rwa [ha] at this
    simp[ha,hb]
 set hbf:=(fL face d).drop 2
 have hap:hbf≠[]:=fun h=>by
  have:=Zz List.length hbu;rw[fLl,h] at this;simp at this;omega
 have ha4:hbf.Nodup:=by have hc8:=fLn face d;rw[hbu] at hc8;exact (List.nodup_cons.mp (List.nodup_cons.mp hc8).2).2
 have h5 : ∀ x∈hbf,x≠d∧x≠f:=fun x hx=>by
  have hc8:=fLn face d;rw[hbu] at hc8
  exact ⟨fun h=>(List.nodup_cons.mp hc8).1 (h▸Kf f hx),
   fun h=>(List.nodup_cons.mp (List.nodup_cons.mp hc8).2).1 (h▸hx)⟩
 have hav:hbf.head hap=g:=by have hct:=fLc face d;rw[hbu] at hct;have hb5:=(List.isChain_cons_cons.mp hct).2;have hb6:hbf.head hap=hbf[0]'(Kj hap):=List.head_eq_getElem_zero hap;rw[hb6];have h0:=(List.isChain_iff_getElem.mp hb5) 0 (by simp[Kj hap]);simpa using h0
 have hP:hbf.getLast hap=p:=by
  have hci:=faceList_getLast_head face d;have hbw:(fL face d).getLast (fLe face d)=hbf.getLast hap:=(by simp[hbu,List.getLast_cons (ZF f hbf),List.getLast_cons hap]);rw[hbw,faceList_head] at hci;exact face.injective (hci.trans (Zv face d).symm)
 let haj:List S:=hbf.attach.map fun ⟨x,hx⟩=>⟨x,h5 x hx⟩;have hF:haj.map Subtype.val=hbf:=(by simp[haj,Ka,Function.comp_def]);have hX:haj≠[]:=fun h=>hap (by rw[← hF,h];rfl)
 have hae:haj.Nodup:=by
  have:(haj.map Subtype.val).Nodup:=by rw[hF];exact ha4
  exact List.Nodup.of_map _ this
 have h6:haj.head hX=gS:=Zx (by
  have h1:=Zz (fun l=>l.head?) hF;rw[List.head?_map,List.head?_eq_some_head hX,List.head?_eq_some_head hap,Option.map_some] at h1
  simpa[gS,hav] using Option.some.inj h1)
 have hag:haj.IsChain (fun a b=>b=hbe a):=by
  have hct:=fLc face d;rw[hbu] at hct
  have has:hbf.IsChain (fun a b=>b=face a):=
   (List.isChain_cons.mp (List.isChain_cons.mp hct).2).2
  refine List.isChain_iff_getElem.mpr fun i hi=>?_
  have hcm:i+1 < hbf.length:=by
   have:haj.length=hbf.length:=by simp[haj]
   omega
  have hb6:=(List.isChain_iff_getElem.mp has) i hcm
  have hcd:hbf[i]'(by omega)≠p:=fun hp=>by
   have hidx:i=hbf.length-1:=by
    have hJ:hbf[hbf.length-1]'(by omega)=hbf[i]'(by omega):=(by rw[← List.getLast_eq_getElem hap,hP,hp]);exact (List.Nodup.getElem_inj_iff ha4).mp hJ |>.symm
   omega
  apply Zx
  have h1:(haj[i]' (by omega)).1=hbf[i]'(by omega):=(by simp[haj]);have h2:(haj[i+1]'hi).1=hbf[i+1]'hcm:=(by simp[haj]);rw[hf,h1,h2,if_neg hcd];exact hb6
 have hT:hbe (haj.getLast hX)=haj.head hX:=Zx (by
  have h1:(haj.getLast hX).1=p:=by
   have hb1:haj.map Subtype.val≠[]:=(by rwa [hF]);have hc4:(haj.map Subtype.val).getLast hb1=hbf.getLast hap:=(by simp[hF]);have hcz:(haj.map Subtype.val).getLast hb1=(haj.getLast hX).1:=List.getLast_map hb1;exact hcz.symm.trans (hc4.trans hP)
  rw[h6];rw[hf]
  rw[if_pos h1])
 have haw:fL hbe gS=haj:=by
  have:=QH hbe haj hX hae hag hT
  rwa [h6] at this
 have hC:fL face d=d :: f :: (fL hbe gS).map Subtype.val:=by rw[haw,hF];exact hbu
 have hj : ∀ x:S,hbe.SameCycle x gS↔face.SameCycle x.1 d:=fun x=>by
  constructor
  ·intro hx
   have hm:x.1∈hbf:=by
    have:=(mFL hbe gS x).mpr hx.symm
    rw[haw] at this
    have:=List.mem_map_of_mem (f:=Subtype.val) this
    rwa [hF] at this
   exact ((mFL face d x.1).mp (by rw[hbu];exact Kf _ (Kf _ hm))).symm
  ·intro hx
   have hm:=(mFL face d x.1).mpr hx.symm;rw[hbu] at hm;have ht2x:x.1∈hbf:=((List.mem_cons.mp hm).resolve_left x.2.1 |> List.mem_cons.mp).resolve_left x.2.2
   have hdl:x∈haj:=by
    have:x.1∈haj.map Subtype.val:=by rwa [hF]
    obtain ⟨y,hy,hdm⟩:=List.mem_map.mp this;rwa [Zx hdm] at hy
   rw[← haw] at hdl;exact ((mFL hbe gS x).mp hdl).symm
 have hs : ∀ x:S,¬ face.SameCycle x.1 d→(fL hbe x).map Subtype.val=fL face x.1:=fun x hx=>by
  have ha6 : ∀ y∈fL face x.1,y≠d∧y≠f:=fun y hy=>by have hdj:=(mFL face x.1 y).mp hy;refine ⟨fun h=>hx (h▸hdj),fun h=>hx (hdj.trans (h▸Zl ⟨(1 : ℤ),by simp[f]⟩))⟩
  let lS:List S:=(fL face x.1).attach.map fun ⟨y,hy⟩=>⟨y,ha6 y hy⟩;have hW:lS.map Subtype.val=fL face x.1:=(by simp[lS,Ka,Function.comp_def]);have ha3:lS≠[]:=fun h=>fLe face x.1 (by rw[← hW,h];rfl);have ham:lS.Nodup:=List.Nodup.of_map _ (by rw[hW];exact fLn face x.1)
  have ha1:lS.head ha3=x:=Zx (by
   have h1:=Zz (fun l=>l.head?) hW;rw[List.head?_map,List.head?_eq_some_head ha3,List.head?_eq_some_head (fLe face x.1),Option.map_some] at h1
   simpa[faceList_head] using Option.some.inj h1)
  have hbg : ∀ y∈fL face x.1,y≠p:=fun y hy hp=>hx (by
   have hdj:=(mFL face x.1 y).mp hy
   exact hdj.trans (hp▸⟨(1 : ℤ),by simp[p]⟩))
  have hak:lS.IsChain (fun a b=>b=hbe a):=by
   refine List.isChain_iff_getElem.mpr fun i hi=>?_
   have hcm:i+1 < (fL face x.1).length:=by
    have:lS.length=(fL face x.1).length:=by simp[lS]
    omega
   apply Zx
   have h1:(lS[i]'(by omega)).1=(fL face x.1)[i]'(by omega):=(by simp[lS]);have h2:(lS[i+1]'hi).1=(fL face x.1)[i+1]'hcm:=(by simp[lS]);rw[hf];rw[h1,h2,if_neg (hbg _ (List.getElem_mem _))];exact (List.isChain_iff_getElem.mp (fLc face x.1)) i hcm
  have hal:hbe (lS.getLast ha3)=lS.head ha3:=Zx (by
   have hbw:(lS.getLast ha3).1=(fL face x.1).getLast (fLe face x.1):=by
    have hb1:lS.map Subtype.val≠[]:=(by rw[hW];exact fLe face x.1);have hc4:(lS.map Subtype.val).getLast hb1=(fL face x.1).getLast (fLe face x.1):=(by simp[hW]);have hcz:(lS.map Subtype.val).getLast hb1=(lS.getLast ha3).1:=List.getLast_map hb1;exact hcz.symm.trans hc4
   rw[ha1];rw[hf]
   rw[hbw,if_neg (hbg _ (List.getLast_mem _)),faceList_getLast_head,faceList_head])
  have hdb:=QH hbe lS ha3 ham hak hal;rw[ha1] at hdb;rw[hdb,hW]
 have hbr:nO hbe=nO face:=by
  let e:O hbe ≃ O face:=
   { toFun:=Quotient.lift (fun x:S=>mO face x.1) fun a b hdt=>by
      by_cases ha:face.SameCycle a.1 d
      ·have hb:=(hj b).mp (hdt.symm.trans ((hj a).mpr ha));exact Zg (ha.trans hb.symm)
      ·have hcr:b∈fL hbe a:=(mFL hbe a b).mpr hdt;have hcb:b.1∈fL face a.1:=(by rw[← hs a ha];exact Ke hcr);exact Zg ((mFL face a.1 b.1).mp hcb)
     invFun:=Quotient.lift (fun x : α=>
      if h:x≠d∧x≠f then mO hbe ⟨x,h⟩ else mO hbe gS) fun a b hdt=>by
      by_cases ha:face.SameCycle a d
      ·have hb:face.SameCycle b d:=hdt.symm.trans ha
       by_cases hdd:a≠d∧a≠f <;> by_cases hc7:b≠d∧b≠f
       ·simp only [dif_pos hdd,dif_pos hc7];exact Zg (((hj ⟨a,hdd⟩).mpr ha).trans ((hj ⟨b,hc7⟩).mpr hb).symm)
       ·simp only [dif_pos hdd,dif_neg hc7];exact Zg ((hj ⟨a,hdd⟩).mpr ha)
       ·simp only [dif_neg hdd,dif_pos hc7];exact Zg ((hj ⟨b,hc7⟩).mpr hb).symm
       ·simp only [dif_neg hdd,dif_neg hc7]
      ·have hdd:a≠d∧a≠f:=⟨fun h=>ha (h▸Zm _ _),
        fun h=>ha (h▸Zl ⟨(1 : ℤ),by simp[f]⟩)⟩
       have hb : ¬ face.SameCycle b d:=fun h=>ha (hdt.trans h)
       have hc7:b≠d∧b≠f:=⟨fun h=>hb (h▸Zm _ _),
        fun h=>hb (h▸Zl ⟨(1 : ℤ),by simp[f]⟩)⟩
       simp only [dif_pos hdd,dif_pos hc7];have hcr:b∈fL face a:=(mFL face a b).mpr hdt;rw[← hs ⟨a,hdd⟩ ha] at hcr;obtain ⟨y,hy,hdo⟩:=List.mem_map.mp hcr
       have:y=⟨b,hc7⟩:=Zx hdo
       exact Zg ((mFL hbe ⟨a,hdd⟩ ⟨b,hc7⟩).mp (this▸hy))
     left_inv:=fun q=>Quotient.inductionOn q fun x=>by change (if h:x.1≠d∧x.1≠f then mO hbe ⟨x.1,h⟩ else mO hbe gS)=mO hbe x;rw[dif_pos x.2]
     right_inv:=fun q=>Quotient.inductionOn q fun x=>by
      change (Quotient.lift (fun z:S=>mO face z.1) _ (if h:x≠d∧x≠f then mO hbe ⟨x,h⟩ else mO hbe gS))=mO face x
      by_cases hx:x≠d∧x≠f
      ·rw[dif_pos hx];rfl
      ·rw[dif_neg hx]
       have hdr:face.SameCycle x d:=by
        by_cases h1:x=d
        ·subst h1;exact Zm _ _
        ·have h2:x=f:=by by_contra h;exact hx ⟨h1,h⟩
         subst h2;exact Zl ⟨(1 : ℤ),by simp[f]⟩
       have hc3:face.SameCycle d g:=⟨(2 : ℤ),by simp[pow_two,g,f]⟩;exact Zg (hc3.symm.trans hdr.symm) }
  unfold nO;exact ZC e
 let hb0:=rev.trans face;have hQ:hb0 d≠d:=hL;let v1:=swap d (hb0 d)*hb0;have hca:v1 d=d:=(by simp[v1,Zo,Zs]);have hdq:nO v1=nO hb0+1:=qz hb0 hQ.symm ⟨1,by simp⟩
 have hr:v1 f≠f:=by
  have hcw:hb0 f=face (rev f):=rfl
  by_cases h1:hb0 f=d
  ·have:v1 f=hb0 d:=by simp[v1,Zo,h1]
   rw[this];exact fun h=>hdp d (face.injective h)
  ·by_cases h2:hb0 f=hb0 d
   ·have:f=d:=hb0.injective h2
    exact absurd this hZ
   ·have:v1 f=hb0 f:=by simp[v1,Zo,Zq h1 h2]
    rw[this,hcw];intro h;exact hw (face.injective h)
 let v2:=swap f (v1 f)*v1
 have hce:v2 d=d:=by
  have hc6:d≠f:=hZ.symm
  have hbi:d≠v1 f:=fun h=>by
   have:=v1.injective (hca.trans h);exact hc6 this
  simp[v2,Zo,hca,Zq hc6 hbi]
 have hb2:v2 f=f:=(by simp[v2,Zo,Zs]);have hcn:nO v2=nO v1+1:=qz v1 hr.symm ⟨1,by simp⟩;have had:hb0 (rev d)=f:=(by simp[hb0,Zu,hb8,f]);have haf:hb0 (rev f)=g:=(by simp[hb0,Zu,hb8,g]);have h4:hb0 (rev p)=d:=(by simp[hb0,Zu,hb8,p]);have ha2:v1 (rev p)=hb0 d:=(by simp[v1,Zo,h4]);have hah:v1 (rev d)=f:=by have hH:f≠hb0 d:=fun h=>hdp d (hb0.injective (had.trans h));simp[v1,Zo,had,Zq hZ hH]
 have hat:v1 (rev f)=g:=by
  have hc5:g≠d:=haa
  have hc0:g≠hb0 d:=fun h=>by
   have:rev f=d:=hb0.injective (haf.trans h)
   exact hw this
  simp[v1,Zo,haf,Zq hc5 hc0]
 have hai:v2 (rev d)=v1 f:=by simp[v2,Zo,hah]
 have hay:v2 (rev f)=g:=by
  have hdc:g≠f:=hS
  have hbk:g≠v1 f:=fun h=>by
   have:rev f=f:=v1.injective (hat.trans h)
   exact hz this
  simp[v2,Zo,hat,Zq hdc hbk]
 have ha5:rev p≠f→v2 (rev p)=hb0 d:=fun hcs=>by have hbn:hb0 d≠f:=fun h=>hdp d (hb0.injective (h.trans had.symm)).symm;have h8:hb0 d≠v1 f:=fun h=>hcs (v1.injective (ha2.trans h));simp[v2,Zo,ha2,Zq hbn h8]
 have ho : ∃ a b : α,a≠b∧a≠d∧a≠f∧b≠d∧b≠f∧
  (rev p≠f→a=rev p∧b=rev f)∧
  (let v3:=v2*swap a b
   v3 d=d∧v3 f=f∧
   ∀ x:S,(hby.trans hbe x).1=v3 x.1):=by
  by_cases hcs:rev p=f
  ·
   have h9:v1 f=hb0 d:=(by rw[← hcs,ha2]);have hbq:rev f=p:=(by rw[← hcs,hb8]);refine ⟨rev d,rev f,hq.symm,hN,hI,hw,hz,fun h=>absurd hcs h,?_,?_,?_⟩
   ·simp[Zo,Zq hN.symm hw.symm,hce]
   ·simp[Zo,Zq hI.symm hz.symm,hb2]
   ·intro x
    change (hbe (hby x)).1=v2 (swap (rev d) (rev f) x.1);rw[hf]
    by_cases h1:x.1=rev d
    ·rw[h1,Zr,hay];rw[hk,if_pos h1,if_pos hbq]
    ·by_cases h2:x.1=rev f
     ·rw[h2,Zs,hai,h9];rw[hk,if_neg h1,if_pos h2,if_neg (by rw[← hbq];exact hq.symm)];rfl
     ·rw[Zq h1 h2];have hbv:rev x.1≠p:=fun h=>x.2.2 (rev.injective (h.trans hbq.symm));have hrx_d:rev x.1≠d:=fun h=>h1 (by have:=Zz rev h;rwa [hb8] at this);have hrx_f:rev x.1≠f:=fun h=>h2 (by have:=Zz rev h;rwa [hb8] at this);rw[hk,if_neg h1,if_neg h2,if_neg hbv];have hO:hb0 x.1≠d:=fun h=>hbv (by have ht:x.1=rev p:=hb0.injective (h.trans h4.symm);rw[ht,hb8]);have hA:hb0 x.1≠hb0 d:=fun h=>x.2.1 (hb0.injective h);have hbz:v1 x.1=hb0 x.1:=(by simp[v1,Zo,Zq hO hA]);have hB:v1 x.1≠f:=fun h=>h1 (v1.injective (h.trans hah.symm));have hK:v1 x.1≠v1 f:=fun h=>x.2.2 (v1.injective h);change face (rev x.1)=swap f (v1 f) (v1 x.1);rw[Zq hB hK,hbz];rfl
  ·
   have hbb:rev p≠d:=fun h=>hL (by have h':=Zz rev h;rw[hb8] at h';have hcg:=Zz face h';simpa[p] using hcg.symm);have h9:v1 f=face (rev f):=(by have h1:hb0 f≠d:=fun h=>hcs (hb0.injective (h.trans h4.symm)).symm;have h2:hb0 f≠hb0 d:=fun h=>hZ (hb0.injective h);change swap d (hb0 d) (hb0 f)=face (rev f);rw[Zq h1 h2];rfl);have hbq:rev f≠p:=fun h=>hcs (by have h':=Zz rev h;rw[hb8] at h';exact h'.symm);have hl:rev p≠rev f:=fun h=>hR (rev.injective h);refine ⟨rev p,rev f,hl,hbb,hcs,hw,hz,fun _=>⟨rfl,rfl⟩,?_,?_,?_⟩
   ·simp[Zo,Zq hbb.symm hw.symm,hce]
   ·simp[Zo,Zq (Ne.symm hcs) hz.symm,hb2]
   ·intro x
    change (hbe (hby x)).1=v2 (swap (rev p) (rev f) x.1);rw[hf]
    by_cases h1:x.1=rev d
    ·have hbh:rev d≠rev p:=fun h=>hY (rev.injective h.symm);have ha7:rev d≠rev f:=hq.symm;rw[h1,Zq hbh ha7,hai,h9];rw[hk,if_pos h1,if_neg hbq]
    ·by_cases h2:x.1=rev f
     ·rw[h2,Zs,ha5 hcs];rw[hk,if_neg h1,if_pos h2,if_neg (fun h=>hL (by have:=Zz face h;simpa[p] using this))];rfl
     ·by_cases h3:x.1=rev p
      ·rw[h3,Zr,hay];rw[hk,if_neg h1,if_neg h2,if_pos (by rw[h3,hb8])]
      ·rw[Zq h3 h2];have hbv:rev x.1≠p:=fun h=>h3 (by have h':=Zz rev h;rw[hb8] at h';exact h');rw[hk,if_neg h1,if_neg h2,if_neg hbv];have hO:hb0 x.1≠d:=fun h=>h3 (hb0.injective (h.trans h4.symm));have hA:hb0 x.1≠hb0 d:=fun h=>x.2.1 (hb0.injective h);have hbz:v1 x.1=hb0 x.1:=(by simp[v1,Zo,Zq hO hA]);have hB:v1 x.1≠f:=fun h=>h1 (v1.injective (h.trans hah.symm));have hK:v1 x.1≠v1 f:=fun h=>x.2.2 (v1.injective h);change face (rev x.1)=swap f (v1 f) (v1 x.1);rw[Zq hB hK,hbz];rfl
 obtain ⟨a,b,hdt,ha_d,ha_f,hb_d,hb_f,han,hcc,hb7,hax⟩:=ho;let v3:=v2*swap a b
 have hu:nO v3=nO v2+1∨nO v3+1=nO v2:=by
  have hbd:nO v3=nO (swap a b*v2):=
   qG v2 a b
  rw[hbd]
  by_cases hdi:v2.SameCycle a b
  ·exact Or.inl (qz v2 hdt hdi)
  ·exact Or.inr (qv v2 hdi)
 have hao:nO (hby.trans hbe)+2=nO v3:=by
  have hG:hby.trans hbe=rF v3 hcc hb7:=(by ext x;exact hax x);rw[hG];exact qD v3 hZ.symm hcc hb7
 let hda:S:=⟨rev d,hN,hI⟩;let hcy:S:=⟨rev f,hw,hz⟩;let pS:S:=⟨p,hY,hR⟩;let q1:=mC hby hbe gS;let q2:=mC hby hbe hda
 have hbl:mC hby hbe hcy=q2:=
  Zg (Zf _ _ (Zd hda hcy (Or.inl (Zx (by rw[hk];simp[hda,hcy])))))
 have hb4:mC hby hbe pS=q1:=
  Zg ((hj pS).mpr ⟨(1 : ℤ),by simp[pS,p]⟩ |> fun h=>by
   obtain ⟨n,hn⟩:=pNe hbe h.symm
   have hco : ∀ m : ℕ,(cS hby hbe).r gS ((hbe ^ m) gS):=fun m=>by
    induction m with
    | zero=>exact Relation.EqvGen.refl _
    | succ m ih=>
     rw[ZU,Zo];exact Ze _ _ _ ih (Zd _ _ (Or.inr rfl))
   exact Zf _ _ (hn▸hco n))
 have hac : ∀ x:S,mC hby hbe x=q1∨mC hby hbe x=q2:=fun x=>by
  by_cases hba:q1=q2
  ·left
   have hb9 : ∀ y : α,(hy:y≠d∧y≠f)→mC hby hbe ⟨y,hy⟩=q1:=by
    intro y hy
    let P : α→Prop:=fun z=>
     if h:z≠d∧z≠f then mC hby hbe ⟨z,h⟩=q1 else True
    have hV : ∀ u v : α,(cS rev face).r u v→(P u↔P v):=by
     intro u v hck;induction hck with
     | rel a' b' hab'=>
      rcases hab' with rfl | rfl
      ·dsimp only [P]
       by_cases hdh:a'≠d∧a'≠f <;> by_cases hcp:rev a'≠d∧rev a'≠f
       ·simp only [dif_pos hdh,dif_pos hcp]
        by_cases h1:a'=rev d
        ·subst h1;exact absurd (hb8 d) (fun h=>hcp.1 h)
        ·by_cases h2:a'=rev f
         ·subst h2;exact absurd (hb8 f) (fun h=>hcp.2 h)
         ·have:mC hby hbe ⟨a',hdh⟩=mC hby hbe ⟨rev a',hcp⟩:=
           Zg (Zd _ _ (Or.inl (Zx (by rw[hk];simp[h1,h2]))))
          rw[this]
       ·simp only [dif_pos hdh,dif_neg hcp,iff_true]
        by_cases h1:rev a'=d
        ·have hbo:a'=rev d:=by rw[← h1,hb8]
         have:(⟨a',hdh⟩:S)=hda:=Zx hbo
         rw[this];exact hba.symm
        ·have h2:rev a'=f:=by by_contra h;exact hcp ⟨h1,h⟩
         have hbo:a'=rev f:=by rw[← h2,hb8]
         have:(⟨a',hdh⟩:S)=hcy:=Zx hbo
         rw[this,hbl];exact hba.symm
       ·simp only [dif_neg hdh,dif_pos hcp,true_iff]
        by_cases h1:a'=d
        ·have hbj:rev a'=rev d:=by rw[h1]
         have:(⟨rev a',hcp⟩:S)=hda:=Zx hbj
         rw[this];exact hba.symm
        ·have h2:a'=f:=by by_contra h;exact hdh ⟨h1,h⟩
         have hbj:rev a'=rev f:=by rw[h2]
         have:(⟨rev a',hcp⟩:S)=hcy:=Zx hbj
         rw[this,hbl];exact hba.symm
       ·simp only [dif_neg hdh,dif_neg hcp]
      ·dsimp only [P]
       by_cases hdh:a'≠d∧a'≠f <;> by_cases hcp:face a'≠d∧face a'≠f
       ·simp only [dif_pos hdh,dif_pos hcp]
        have h1:a'≠p:=fun h=>hcp.1 (by rw[h];exact Zv face d)
        have:mC hby hbe ⟨a',hdh⟩=mC hby hbe ⟨face a',hcp⟩:=
         Zg (Zd _ _ (Or.inr (Zx (by rw[hf];simp[h1]))))
        rw[this]
       ·simp only [dif_pos hdh,dif_neg hcp,iff_true]
        have h1:face a'=d:=by
         by_contra h
         have h2:face a'=f:=(by by_contra h2;exact hcp ⟨h,h2⟩);exact hdh.1 (face.injective h2)
        have:(⟨a',hdh⟩:S)=pS:=Zx (face.injective (h1.trans (Zv face d).symm))
        rw[this];exact hb4
       ·simp only [dif_neg hdh,dif_pos hcp,true_iff]
        have h1:a'=f:=by
         by_contra h
         have h2:a'=d:=(by by_contra h2;exact hdh ⟨h2,h⟩);exact hcp.2 (by rw[h2])
        have:(⟨face a',hcp⟩:S)=gS:=Zx (by change face a'=g;rw[h1])
        rw[this]
       ·simp only [dif_neg hdh,dif_neg hcp]
     | refl _=>rfl | symm _ _ _ ih=>exact ih.symm | trans _ _ _ _ _ ih1 ih2=>exact ih1.trans ih2
    have hcx:P g:=by dsimp[P];rw[dif_pos gS.2]
    have:=(hV g y (Zh (Fintype.card_le_one_iff.mp hconn.le (mC rev face g) (mC rev face y)))).mp hcx
    dsimp[P] at this;rwa [dif_pos hy] at this
   exact hb9 x.1 x.2
  ·
   let P : α→Prop:=fun z=>
    if h:z≠d∧z≠f then mC hby hbe ⟨z,h⟩=q1∨mC hby hbe ⟨z,h⟩=q2 else True
   have hV : ∀ u v : α,(cS rev face).r u v→(P u↔P v):=by
    intro u v hck;induction hck with
    | rel a' b' hab'=>
     rcases hab' with rfl | rfl
     ·dsimp only [P]
      by_cases hdh:a'≠d∧a'≠f <;> by_cases hcp:rev a'≠d∧rev a'≠f
      ·simp only [dif_pos hdh,dif_pos hcp]
       by_cases h1:a'=rev d
       ·subst h1;exact absurd (hb8 d) (fun h=>hcp.1 h)
       ·by_cases h2:a'=rev f
        ·subst h2;exact absurd (hb8 f) (fun h=>hcp.2 h)
        ·have:mC hby hbe ⟨a',hdh⟩=mC hby hbe ⟨rev a',hcp⟩:=
          Zg (Zd _ _ (Or.inl (Zx (by rw[hk];simp[h1,h2]))))
         rw[this]
      ·simp only [dif_pos hdh,dif_neg hcp,iff_true]
       by_cases h1:rev a'=d
       ·right;have:(⟨a',hdh⟩:S)=hda:=Zx (by change a'=rev d;rw[← h1,hb8]);rw[this]
       ·have h2:rev a'=f:=by by_contra h;exact hcp ⟨h1,h⟩
        right;have:(⟨a',hdh⟩:S)=hcy:=Zx (by change a'=rev f;rw[← h2,hb8]);rw[this,hbl]
      ·simp only [dif_neg hdh,dif_pos hcp,true_iff]
       by_cases h1:a'=d
       ·right;have:(⟨rev a',hcp⟩:S)=hda:=Zx (by change rev a'=rev d;rw[h1]);rw[this]
       ·have h2:a'=f:=by by_contra h;exact hdh ⟨h1,h⟩
        right;have:(⟨rev a',hcp⟩:S)=hcy:=Zx (by change rev a'=rev f;rw[h2]);rw[this,hbl]
      ·simp only [dif_neg hdh,dif_neg hcp]
     ·dsimp only [P]
      by_cases hdh:a'≠d∧a'≠f <;> by_cases hcp:face a'≠d∧face a'≠f
      ·simp only [dif_pos hdh,dif_pos hcp]
       have h1:a'≠p:=fun h=>hcp.1 (by rw[h];exact Zv face d)
       have:mC hby hbe ⟨a',hdh⟩=mC hby hbe ⟨face a',hcp⟩:=
        Zg (Zd _ _ (Or.inr (Zx (by rw[hf];simp[h1]))))
       rw[this]
      ·simp only [dif_pos hdh,dif_neg hcp,iff_true]
       have h1:face a'=d:=by
        by_contra h
        have h2:face a'=f:=(by by_contra h2;exact hcp ⟨h,h2⟩);exact hdh.1 (face.injective h2)
       left;have:(⟨a',hdh⟩:S)=pS:=Zx (face.injective (h1.trans (Zv face d).symm));rw[this];exact hb4
      ·simp only [dif_neg hdh,dif_pos hcp,true_iff]
       have h1:a'=f:=by
        by_contra h
        have h2:a'=d:=(by by_contra h2;exact hdh ⟨h2,h⟩);exact hcp.2 (by rw[h2])
       left;have:(⟨face a',hcp⟩:S)=gS:=Zx (by change face a'=g;rw[h1]);rw[this]
      ·simp only [dif_neg hdh,dif_neg hcp]
    | refl _=>rfl | symm _ _ _ ih=>exact ih.symm | trans _ _ _ _ _ ih1 ih2=>exact ih1.trans ih2
   have hcx:P g:=by dsimp[P];rw[dif_pos gS.2];exact Or.inl rfl
   have:=(hV g x.1 (Zh (Fintype.card_le_one_iff.mp hconn.le (mC rev face g) (mC rev face x.1)))).mp hcx
   dsimp[P] at this;rwa [dif_pos x.2] at this
 have hC_le:nC hby hbe≤2:=by
  unfold nC
  have hbx:(univ:Finset (Comp hby hbe))⊆{q1,q2}:=fun q _=>
   Quotient.inductionOn q fun x=>by
    rcases hac x with h | h
    ·exact mem_insert.mpr (Or.inl h)
    ·exact mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))
  exact (card_le_card hbx).trans Finset.card_le_two
 have hC_pos:0 < nC hby hbe:=Fintype.card_pos_iff.mpr ⟨q1⟩
 have hb3:nC hby hbe=1∧nO (hby.trans hbe)+1=nO (rev.trans face)∨
  nC hby hbe=2∧nO (hby.trans hbe)=nO (rev.trans face)+1:=by
  have ha9:Fintype.card S / 2+1=Fintype.card α / 2:=by obtain ⟨E,hE⟩:=eCi rev hb8 hdp;omega
  by_cases hdu:nC hby hbe=1
  ·left;refine ⟨hdu,?_⟩
   let G':CMap:=
    { D:=S
      rev:=hby
      face:=hbe
      rev_invol:=fun x=>by
       apply Zx;rw[hk,hk]
       by_cases h1:x.1=rev d
       ·rw[if_pos h1,if_neg hq,if_pos rfl,h1]
       ·by_cases h2:x.1=rev f
        ·rw[if_neg h1,if_pos h2,if_pos rfl,h2]
        ·have hc9:rev x.1≠rev d:=fun h=>x.2.1 (by rw[← hb8 x.1,h,hb8]);have hcu:rev x.1≠rev f:=fun h=>x.2.2 (by rw[← hb8 x.1,h,hb8]);rw[if_neg h1,if_neg h2,if_neg hc9,if_neg hcu,hb8]
      rev_ne:=fun x hx=>by
       have h:=Zz Subtype.val hx;rw[hk] at h
       by_cases h1:x.1=rev d
       ·rw[if_pos h1,h1] at h;exact hq h
       ·by_cases h2:x.1=rev f
        ·rw[if_neg h1,if_pos h2,h2] at h;exact hq h.symm
        ·rw[if_neg h1,if_neg h2] at h;exact hdp x.1 h }
   have hcq:=G'.euler_ineq;change nO hbe+nO (hby.trans hbe)≤Fintype.card S / 2+2*nC hby hbe at hcq;rw[hdu] at hcq;have hV_le:nO (hby.trans hbe)+1≤nO hb0:=(by have hF':nO hbe=nO face:=hbr;have hg':nO face+nO hb0=Fintype.card α / 2+2:=hgenus;have hE':Fintype.card S / 2+1=Fintype.card α / 2:=ha9;omega);have hV1':nO v1=nO hb0+1:=hdq;have hV2':nO v2=nO v1+1:=hcn;have hVe:nO (hby.trans hbe)+2=nO v3:=hao;change nO (hby.trans hbe)+1=nO hb0
   rcases hu with hup | hdn <;> omega
  ·right
   have hcv:nC hby hbe=2:=by omega
   have hbm:q1≠q2:=fun hdb=>by
    have hbx:(univ:Finset (Comp hby hbe))⊆{q1}:=fun q _=>
     Quotient.inductionOn q fun x=>by
      rcases hac x with h | h
      ·exact Finset.mem_singleton.mpr h
      ·exact Finset.mem_singleton.mpr (h.trans hdb.symm)
    have:nC hby hbe≤1:=(card_le_card hbx).trans (by simp)
    omega
   have hh : ∀ (aS bS:S),aS.1=a→bS.1=b→mC hby hbe aS≠mC hby hbe bS→
    v2.SameCycle a b:=fun aS bS hdd hc7 hsep=>by
    by_contra hcj
    have hD : ∀ x y:S,SameCycle (hby.trans hbe) x y→mC hby hbe x=mC hby hbe y:=
     fun x y hxy=>by
      obtain ⟨n,hn⟩:=pNe (hby.trans hbe) hxy
      have hco : ∀ m : ℕ,mC hby hbe ((hby.trans hbe ^ m) x)=mC hby hbe x:=fun m=>by
       induction m with
       | zero=>rfl
       | succ m ih=>
        rw[ZU,Zo]
        have hdk:mC hby hbe (hby ((hby.trans hbe ^ m) x))=mC hby hbe ((hby.trans hbe ^ m) x):=
         Zg (Zf _ _ (Zd _ _ (Or.inl rfl)))
        have hds:mC hby hbe (hbe (hby ((hby.trans hbe ^ m) x)))=mC hby hbe (hby ((hby.trans hbe ^ m) x)):=
         Zg (Zf _ _ (Zd _ _ (Or.inr rfl)))
        change mC hby hbe (hbe (hby ((hby.trans hbe ^ m) x)))=_;rw[hds,hdk,ih]
      exact (hn▸hco n).symm
    have hM : ∀ x : α,x≠a→x≠b→v2 x=v3 x:=fun x h1 h2=>by change v2 x=v2 (swap a b x);rw[Zq h1 h2]
    have har : ∀ m : ℕ,1≤m→
     ∃ y:S,y.1=(v2 ^ m) a∧mC hby hbe y=mC hby hbe bS:=by
     intro m hm;induction m with
     | zero=>omega
     | succ m ih=>
      by_cases hcf:m=0
      ·subst hcf
       refine ⟨hby.trans hbe bS,?_,(hD bS _ ⟨(1 : ℤ),by simp⟩).symm⟩
       rw[hax bS,hc7];change v2 (swap a b b)=v2 a;simp
      ·obtain ⟨y,hc2,hde⟩:=ih (by omega)
       have hc1:y.1≠a:=fun h=>hsep (by rw[← hde,show y=aS from Zx (h.trans hdd.symm)]);have hdo:y.1≠b:=fun h=>hcj ⟨(m : ℤ),by rw[zpow_natCast,← hc2,h]⟩;refine ⟨hby.trans hbe y,?_,(hD y _ ⟨(1 : ℤ),by simp⟩).symm.trans hde⟩
       rw[ZU,Zo,← hc2,hM y.1 hc1 hdo,hax y]
    obtain ⟨k,haz,hbp⟩:=qF v2 a;obtain ⟨y,hc2,hde⟩:=har k haz
    have:y=aS:=Zx (hc2.trans (hbp.trans hdd.symm))
    exact hsep (by rw[← this,hde])
   have hau:nO (hby.trans hbe)=nO (rev.trans face)+1:=by
    by_cases hcs:rev p=f
    ·exfalso
     have:hcy=pS:=Zx (by change rev f=p;rw[← hcs,hb8])
     exact hbm (by rw[← hbl,this,hb4])
    ·
     have hbt:mC hby hbe ⟨rev p,fun h=>hL (by have h':=Zz rev h;rw[hb8] at h';have hcg:=Zz face h';simpa[p] using hcg.symm),hcs⟩=q1:=by
      have h1:hby pS=⟨rev p,fun h=>hL (by have h':=Zz rev h;rw[hb8] at h';have hcg:=Zz face h';simpa[p] using hcg.symm),hcs⟩:=
       Zx (by
        rw[hk];have hbc:p≠rev d:=fun h=>hL (by have h1:=Zz face h;simpa[p] using h1.symm);have ha8:p≠rev f:=fun h=>hcs (by have h1:=Zz rev h;rwa [hb8] at h1)
        rw[if_neg hbc,if_neg ha8])
      rw[← h1,← hb4];exact Zg (Zf _ _ (Zd _ _ (Or.inl rfl)))
     obtain ⟨hbo,hbj⟩:=han hcs
     have hdi:v2.SameCycle a b:=
      hh ⟨rev p,fun h=>hL (by have h':=Zz rev h;rw[hb8] at h';have hcg:=Zz face h';simpa[p] using hcg.symm),hcs⟩ hcy
       hbo.symm hbj.symm (by rw[hbt,hbl];exact hbm)
     have hV3_up:nO v3=nO v2+1:=by
      have hbd:nO v3=nO (swap a b*v2):=
       qG v2 a b
      rw[hbd];exact qz v2 hdt hdi
     change nO (hby.trans hbe)=nO hb0+1;omega
   exact ⟨hcv,hau⟩
 refine ⟨hby,hbe,gS,haq,hbr,hb3,?_,?_,hk,hC,hs,hj⟩
 ·intro x;apply Zx;rw[hk,hk]
  by_cases h1:x.1=rev d
  ·rw[if_pos h1,if_neg hq,if_pos rfl,h1]
  ·by_cases h2:x.1=rev f
   ·rw[if_neg h1,if_pos h2,if_pos rfl,h2]
   ·have hc9:rev x.1≠rev d:=fun h=>x.2.1 (by rw[← hb8 x.1,h,hb8]);have hcu:rev x.1≠rev f:=fun h=>x.2.2 (by rw[← hb8 x.1,h,hb8]);rw[if_neg h1,if_neg h2,if_neg hc9,if_neg hcu,hb8]
 ·intro x hx
  have h:=Zz Subtype.val hx;rw[hk] at h
  by_cases h1:x.1=rev d
  ·rw[if_pos h1,h1] at h;exact hq h
  ·by_cases h2:x.1=rev f
   ·rw[if_neg h1,if_pos h2,h2] at h;exact hq h.symm
   ·rw[if_neg h1,if_neg h2] at h;exact hdp x.1 h
lemma foldInvPair (M:VCMap T L) {d:M.D} (hd:M.face.SameCycle d M.outer)
 (hq:M.lbl (M.face d)=iL (M.lbl d))
 (harea: 1 ≤ M.area) (hQ:iM T M.bdry M.area) :
 ∃ M':VCMap T L,
  Fintype.card M'.D+2=Fintype.card M.D∧
  M'.area=M.area∧
  M'.perim+2=M.perim∧
  (∃ g:F,M'.bdry=g*M.bdry*g⁻¹):=by
 classical
 have hD: 3≤fN M.face d:=by
  have hpos:=Qo M.face d
  by_contra h9;push Not at h9
  by_cases h1:fN M.face d=1
  ·have hf:M.face d=d:=(q3 M.face d).mp h1
   rw[hf] at hq
   cases h:M.lbl d with | mk i b=>simp[h,iL] at hq
  ·have h2:fN M.face d=2:=by omega
   have h6:fL M.face d=[d,M.face d]:=by
    have hr:(fL M.face d).length=2:=(by rw[fLl,h2]);have hZ:=fLc M.face d
    cases h:fL M.face d with
    | nil=>simp[h] at hr
    | cons a l1=>
     have ha:a=d:=by
      have:=QJ M.face d;rw[h] at this;exact (List.cons.inj this).1
     cases l1 with
     | nil=>simp[h] at hr
     | cons b l2=>
      cases l2 with
      | cons _ _=>simp[h] at hr
      | nil=>
       rw[h] at hZ;have hb:b=M.face d:=(by rw[← ha];exact (List.isChain_cons_cons.mp hZ).1);simp[ha,hb]
   obtain ⟨g,hg⟩:=fWc M.face M.lbl hd
   have h0:fW M.face M.lbl d=1:=by
    unfold fW;rw[h6];simp only [ZY,List.map_nil,hq]
    rw[show [M.lbl d,iL (M.lbl d)]=[M.lbl d] ++ [iL (M.lbl d)] from rfl,
     fGma,mSil];group
   have hV:M.bdry=1:=by rw[bdry,hg,h0];group
   have:=hQ [] (isFacT_nil T) (by simp[hV]);simp at this;omega
 by_cases h1:M.face d=M.rev d
 ·have hT:M.face (M.rev d)≠d:=fun h=>by
   have:(M.face ^ 2) d=d:=by simpa[pow_two,h1] using h
   exact qQ M.face d (by omega) (by omega) this
  obtain ⟨M',hc,ha,hp,hg,_⟩:=M.foldLeaf hd h1 hT;exact ⟨M',hc,ha,hp,hg⟩
 ·by_cases h2:M.face (M.rev d)=d
  ·have hR:M.face.SameCycle (M.rev d) M.outer:=
    Equiv.Perm.SameCycle.trans (⟨(1 : ℤ),by simp[h2]⟩:M.face.SameCycle (M.rev d) d) hd
   have hC:M.face (M.rev d)=M.rev (M.rev d):=(by rwa [M.rev_invol]);have hT:M.face (M.rev (M.rev d))≠M.rev d:=(by rwa [M.rev_invol]);obtain ⟨M',hc,ha,hp,hg,_⟩:=M.foldLeaf hR hC hT;exact ⟨M',hc,ha,hp,hg⟩
  ·set f:=M.face d
   set S:={ x:M.D // x≠d∧x≠f }
   obtain ⟨rev',face',gS,hB,hF_eq,hW,hk,ho,hl,hI,hi,hu⟩:=
    q4 M.rev M.face M.rev_invol M.rev_ne M.hconn M.hgenus d h1 h2 hD
   have hj : ∀ x:S,M.lbl (rev' x).1=iL (M.lbl x.1):=fun x=>by
    rw[hl x]
    by_cases h3:x.1=M.rev d
    ·rw[if_pos h3,h3,M.lbl_rev f,M.lbl_rev d,hq,invLet_invLet]
    ·by_cases hY:x.1=M.rev f
     ·rw[if_neg h3,if_pos hY,hY,M.lbl_rev d,M.lbl_rev f,hq,invLet_invLet]
     ·rw[if_neg h3,if_neg hY,M.lbl_rev x.1]
   have hh : ∃ c:F,fW face' (fun x=>M.lbl x.1) gS=c*M.bdry*c⁻¹:=by
    obtain ⟨c,hc⟩:=fWc M.face M.lbl hd.symm;refine ⟨c,?_⟩
    have h1:M.bdry=c⁻¹*fW M.face M.lbl d*c:=(by rw[bdry,hc];group);rw[h1];unfold fW;rw[hI]
    have hX:List.map M.lbl (d :: f :: List.map Subtype.val (fL face' gS)) =
     [M.lbl d] ++ [iL (M.lbl d)] ++ List.map (fun x:S=>M.lbl x.1) (fL face' gS):=by
     simp only [ZY,Ka,hq,List.cons_append,List.nil_append];rfl
    rw[hX];simp only [fGma,mSil];group;rfl
   rcases hW with ⟨hC1,hV_down⟩ | ⟨hC2,hV_up⟩
   ·let M':VCMap T L:=
     { D:=S,rev:=rev',face:=face',rev_invol:=hk,rev_ne:=ho,
       lbl:=fun x=>M.lbl x.1,lbl_rev:=hj,outer:=gS,
       hconn:=hC1,
       hgenus:=by have hg:=M.hgenus;obtain ⟨E,hE⟩:=eCi M.rev M.rev_invol M.rev_ne;change nO face'+nO (rev'.trans face')=Fintype.card S / 2+2;have hU:nO M.face+nO (M.rev.trans M.face)=Fintype.card M.D / 2+2:=hg;have h7:Fintype.card S+2=Fintype.card M.D:=hB;rw[← h7] at hU hE;omega
       hinner:=fun x hx=>by
        have h8 : ¬ M.face.SameCycle x.1 d:=fun h=>hx ((hu x).mpr h);have hm:=hi x h8
        have hP:fN face' x=fN M.face x.1:=by
         have:=Zz List.length hm;rw[fLl,ZV,fLl] at this;exact this
        have hw:fW face' (fun z=>M.lbl z.1) x=fW M.face M.lbl x.1:=(by unfold fW;rw[← hm,Ka];rfl);rw[hP,hw];exact M.hinner x.1 (fun h=>h8 (h.trans hd.symm)) }
    refine ⟨M',hB,?_,?_,hh⟩
    ·have hU:=M'.area_add_one;have h5:=M.area_add_one;change M'.area+1=nO face' at hU;omega
    ·have hU:M'.perim=(fL face' gS).length:=(fLl face' gS).symm;have h5:M.perim=(fL M.face d).length:=(by rw[perim,qA M.face hd.symm,fLl]);rw[hU,h5,hI];simp
   ·
    exfalso;let G':CMap:={ D:=S,rev:=rev',face:=face',rev_invol:=hk,rev_ne:=ho };let q1:=mC rev' face' gS
    have he : ∃ y:S,mC rev' face' y≠q1:=by
     by_contra hN;push Not at hN
     have hL:(univ:Finset (Comp rev' face'))⊆{q1}:=fun q _=>
      Quotient.inductionOn q fun y=>Finset.mem_singleton.mpr (hN y)
     have:nC rev' face'≤1:=(card_le_card hL).trans (by simp)
     omega
    obtain ⟨y,hy⟩:=he;have ht:nO G'.face+nO (G'.rev.trans G'.face)=Fintype.card G'.D / 2+4:=(by have hS:=M.hgenus;obtain ⟨E,hE⟩:=eCi M.rev M.rev_invol M.rev_ne;have hU:nO M.face+nO (M.rev.trans M.face)=Fintype.card M.D / 2+2:=hS;have h7:Fintype.card S+2=Fintype.card M.D:=hB;change nO face'+nO (rev'.trans face')=Fintype.card S / 2+4;rw[← h7] at hU hE;omega);obtain ⟨hD_s,hO,hV_s,hK,hgen2⟩:=G'.restrictComp_split_two hC2 ht q1 (mC rev' face' y) hy.symm;have hG1:=(G'.rC q1).euler_ineq;have hG2:=(G'.rC (mC rev' face' y)).euler_ineq;have hE_eq:Fintype.card S / 2+1=Fintype.card M.D / 2:=(by obtain ⟨E,hE⟩:=eCi M.rev M.rev_invol M.rev_ne;have h7:Fintype.card S+2=Fintype.card M.D:=hB;rw[← h7] at hE;omega);have hS:=M.hgenus
    have hA:nC (G'.rC q1).rev (G'.rC q1).face=1:=
     G'.restrictComp_hconn q1
    have hC2_eq:nC (G'.rC (mC rev' face' y)).rev (G'.rC (mC rev' face' y)).face=1:=
     G'.restrictComp_hconn (mC rev' face' y)
    have hF2_pos: 1≤nO (G'.rC (mC rev' face' y)).face:=
     Fintype.card_pos_iff.mpr ⟨mO _ ⟨y,rfl⟩⟩
    let M1:VCMap T L:=
     { D:=(G'.rC q1).D
       rev:=(G'.rC q1).rev
       face:=(G'.rC q1).face
       rev_invol:=(G'.rC q1).rev_invol
       rev_ne:=(G'.rC q1).rev_ne
       lbl:=fun z=>M.lbl z.1.1
       lbl_rev:=fun z=>hj z.1
       outer:=⟨gS,rfl⟩
       hconn:=hA
       hgenus:=hK
       hinner:=fun z hz=>by
        have hM : ¬ face'.SameCycle z.1 gS:=fun h=>hz ((G'.restrictComp_sameCycle_iff q1 z ⟨gS,rfl⟩).mpr h);have h8 : ¬ M.face.SameCycle z.1.1 d:=fun h=>hM ((hu z.1).mpr h);have hF:=G'.restrictComp_faceList_map q1 z;have hJ:=hi z.1 h8
        have hP:fN (G'.rC q1).face z=fN M.face z.1.1:=by
         have e1:=Zz List.length hF;have e2:=Zz List.length hJ
         have:(fL (G'.rC q1).face z).length=(fL M.face z.1.1).length:=by
          calc (fL (G'.rC q1).face z).length=((fL (G'.rC q1).face z).map Subtype.val).length:=(ZV _).symm
           _=(fL face' z.1).length:=e1
           _=((fL face' z.1).map Subtype.val).length:=(ZV _).symm
           _=(fL M.face z.1.1).length:=e2
         simpa[fLl] using this
        have hw:fW (G'.rC q1).face (fun w=>M.lbl w.1.1) z=fW M.face M.lbl z.1.1:=by
         unfold fW;congr 1;rw[← hJ,← hF]
         induction (fL (G'.rC q1).face z) with | nil=>rfl | cons a as ih'=>simp only [ZY,ih'];rfl
        rw[hP,hw];exact M.hinner z.1.1 (fun h=>h8 (h.trans hd.symm)) }
    obtain ⟨l1,hH,hv,hG⟩:=M1.toFac;obtain ⟨c,hc⟩:=hh
    have hn:M1.bdry=c*M.bdry*c⁻¹:=by
     have hF:=G'.restrictComp_faceList_map q1 ⟨gS,rfl⟩
     have hw:M1.bdry=fW face' (fun z=>M.lbl z.1) gS:=by
      unfold bdry fW;congr 1;rw[← hF]
      induction (fL M1.face M1.outer) with | nil=>rfl | cons a as ih'=>simp only [ZY,ih'];rfl
     rw[hw,hc]
    have hlt_area:M1.area < M.area:=by have h4:=M1.area_add_one;have ha:=M.area_add_one;have hM1_F:M1.area+1=nO (G'.rC q1).face:=h4;have hM_F:M.area+1=nO M.face:=ha;have hF_s':nO (G'.rC q1).face+nO (G'.rC (mC rev' face' y)).face=nO face':=hO;omega
    have hs:=hQ (l1.map fun x=>c⁻¹*x*c⁻¹⁻¹) (iFc hH c⁻¹) (by
     rw[OMA.R_mo_55737_R1_H1_R1.prod_map_conj,hv,hn];group)
    rw[ZV,hG] at hs;omega
lemma fold_reduced (M:VCMap T L) (hj: 1 ≤ M.area) (hp:iM T M.bdry M.area) :
 ∃ (M':VCMap T L),
  M'.area=M.area∧
  M'.perim≤M.perim∧
  iC ((fL M'.face M'.outer).map M'.lbl)∧
  (∃ c:F,M'.bdry=c*M.bdry*c⁻¹):=by
 have hD : ∀ n : ℕ,∀ M:VCMap T L,Fintype.card M.D≤n→M.area≥1→iM T M.bdry M.area→
  ∃ (M':VCMap T L),
   M'.area=M.area∧M'.perim≤M.perim∧
   iC ((fL M'.face M'.outer).map M'.lbl)∧
   (∃ c:F,M'.bdry=c*M.bdry*c⁻¹):=by
  intro n;induction n using Nat.strong_induction_on with
  | h n ih=>
   intro M hcard ha hv;let fl:=fL M.face M.outer;let w:=fl.map M.lbl
   by_cases hB:iC w
   ·exact ⟨M,rfl,le_rfl,hB,⟨1,by group⟩⟩
   ·have hx : ∃ d∈fl,M.lbl (M.face d)=iL (M.lbl d):=by
     unfold iC at hB
     by_cases hq:FreeGroup.IsReduced w
     ·have hd : ¬ (∀ hA:w≠[],w.getLast hA≠iL (w.head hA)):=fun h=>hB ⟨hq.imp (fun a b hab he=>by
       have:=hab (by rw[he];rfl);rw[he] at this;simp[iL] at this),h⟩
      push Not at hd;obtain ⟨ho,hz⟩:=hd;have hl:fl≠[]:=fLe M.face M.outer;refine ⟨fl.getLast hl,List.getLast_mem hl,?_⟩
      rw[faceList_getLast_head,faceList_head];have hs:w.head ho=M.lbl (fl.head hl):=(by simp[w]);have hr:w.getLast ho=M.lbl (fl.getLast hl):=(by simp[w]);rw[hr,hs] at hz
      rw[faceList_head] at *
      rw[hz,invLet_invLet]
     ·unfold FreeGroup.IsReduced at hq
      have hf : ∃ i : ℕ,∃ hi:i+1 < fl.length,M.lbl (fl[i+1]'hi)=iL (M.lbl (fl[i]'(by omega))):=by
       by_contra hn;push Not at hn
       refine hq (List.isChain_iff_getElem.mpr fun i hi=>?_)
       have hC:i+1 < fl.length:=(by simpa[w] using hi);have hA:=hn i hC;simp only [w,Kg];intro heq_i
       cases h1:M.lbl (fl[i]'(by omega)) with
       | mk a1 b1=>
        cases h2:M.lbl (fl[i+1]'hC) with
        | mk a2 b2=>
         by_contra hb_eq
         apply hA;simp[h1,h2,iL]
         cases b1 <;> cases b2 <;> simp_all
      obtain ⟨i,hi,hz⟩:=hf
      have hk:fl[i+1]'hi=M.face (fl[i]'(by omega)):=
       (List.isChain_iff_getElem.mp (fLc M.face M.outer)) i hi
      rw[hk] at hz;exact ⟨fl[i]'(by omega),List.getElem_mem _,hz⟩
    obtain ⟨d,hc,hb⟩:=hx;have hh:M.face.SameCycle d M.outer:=((mFL M.face M.outer d).mp hc).symm;obtain ⟨M1,hc1,hy,hp1,g1,ht⟩:=M.foldInvPair hh hb ha hv
    have hg:iM T M1.bdry M1.area:=fun l hfac hprod=>by
     rw[hy]
     have:=hv (l.map fun x=>g1⁻¹*x*g1⁻¹⁻¹) (iFc hfac g1⁻¹) (by
      rw[OMA.R_mo_55737_R1_H1_R1.prod_map_conj,hprod,ht];group)
     simpa using this
    obtain ⟨M',hu,hp',hm,g2,hw⟩:=ih (Fintype.card M1.D) (by omega) M1 le_rfl (by omega) hg;exact ⟨M',hu.trans hy,by omega,hm,⟨g2*g1,by rw[hw,ht];group⟩⟩
 exact hD (Fintype.card M.D) M le_rfl hj hp
end VCMap
lemma qq {l₁ l₂ : List Let}
 (h1:FreeGroup.IsReduced l₁) (h2:FreeGroup.IsReduced l₂)
 (hd : ∀ (he:l₁≠[]) (hc:l₂≠[]),l₁.getLast he≠iL (l₂.head hc)) :
 FreeGroup.IsReduced (l₁ ++ l₂):=by
 unfold FreeGroup.IsReduced at h1 h2 ⊢;refine List.isChain_append.mpr ⟨h1,h2,fun a ha b hb=>?_⟩
 have he:l₁≠[]:=(by intro h;rw[h] at ha;simp at ha);have hc:l₂≠[]:=(by intro h;rw[h] at hb;simp at hb);have hf:a=l₁.getLast he:=Option.some.inj (by rw[List.getLast?_eq_some_getLast he] at ha;exact ha.symm);have hg:b=l₂.head hc:=Option.some.inj (by rw[List.head?_eq_some_head hc] at hb;exact hb.symm);have h:=hd he hc;rw[hf,hg]
 rcases h1l:l₁.getLast he with ⟨a1,a2⟩
 rcases h2h:l₂.head hc with ⟨b1,b2⟩
 simp[iL,h1l,h2h] at h ⊢;exact h
lemma qU {u:List Let} (h:iC u) :
 iC (u.rotate 1):=by
 by_cases hu:u=[]
 ·subst hu;simpa using h
 ·cases u with
  | nil=>exact absurd rfl hu
  | cons a as=>
   cases as with
   | nil=>simpa using h
   | cons b bs=>
    have hc:(a :: b :: bs).rotate 1=(b :: bs) ++ [a]:=(by simp[List.rotate_cons_succ]);rw[hc]
    have hb:(b :: bs).getLast (ZF b bs)≠iL a:=by
     have:=h.2 (ZF a (b :: bs))
     simpa[List.getLast_cons (ZF b bs)] using this
    have ha:b≠iL a:=by
     have:=List.isChain_cons_cons.mp h.1
     exact fun he=>this.1 (by rw[he,invLet_invLet])
    refine ⟨List.isChain_append.mpr ⟨(List.isChain_cons_cons.mp h.1).2,List.isChain_singleton a,
     fun x hx y hy=>?_⟩,fun hne=>?_⟩
    ·have hf:x=(b :: bs).getLast (ZF b bs):=
      Option.some.inj (by rw[List.getLast?_eq_some_getLast (ZF b bs)] at hx;exact hx.symm)
     have hd:y=a:=Option.some.inj (by simpa using hy.symm);subst hf;subst hd;exact hb
    ·rw[List.getLast_append_of_ne_nil _ (ZF a []),
      List.head_append_of_ne_nil (ZF b bs)]
     simpa using fun he=>ha (by rw[he,invLet_invLet])
lemma qr {u:List Let} (h:iC u) :
 iC (u.rotate (u.length-1)):=by
 by_cases hu:u=[]
 ·subst hu;simpa using h
 ·have ha : ∀ k : ℕ,iC (u.rotate k):=fun k=>by
   induction k with
   | zero=>simpa using h
   | succ k ih=>
    rw[show k+1=k+1 from rfl,← List.rotate_rotate];exact qU ih
  exact ha (u.length-1)
lemma cycReduced_len_le_norm_conj {u:List Let} (hu:iC u) (c:F) :
 u.length≤(c*FreeGroup.mk u*c⁻¹).norm:=by
 have hE : ∀ n : ℕ,∀ (l u:List Let),l.length≤n→FreeGroup.IsReduced l→iC u→
  u.length≤(FreeGroup.mk l*FreeGroup.mk u*(FreeGroup.mk l)⁻¹).norm:=by
  intro n;induction n with
  | zero=>
   intro l u hl _ hA
   have:l=[]:=List.eq_nil_of_length_eq_zero (by omega)
   subst this;simp[qg hA]
  | succ n ih=>
   intro l u hl hw hA
   by_cases hz:l=[]
   ·subst hz;simp[qg hA]
   ·by_cases hy:u=[]
    ·subst hy;simp
    ·set p:=l.getLast hz
     set l':=l.dropLast;have hk:l=l' ++ [p]:=(List.dropLast_append_getLast hz).symm;have hg: l'.length≤n:=(by have hpos: 1≤l.length:=Kj hz;simp only [l',List.length_dropLast];omega);have hh:FreeGroup.IsReduced l':=(List.isChain_append.mp (hk▸hw)).1;have hn:FreeGroup.mk l=FreeGroup.mk l'*FreeGroup.mk [p]:=by rw[hk,fGma]
     have hq:FreeGroup.mk l*FreeGroup.mk u*(FreeGroup.mk l)⁻¹ =
      FreeGroup.mk l'*(FreeGroup.mk [p]*FreeGroup.mk u*(FreeGroup.mk [p])⁻¹)*(FreeGroup.mk l')⁻¹:=by
      rw[hn];group
     rw[hq]
     by_cases ho:p=iL (u.head hy)
     ·have hi:FreeGroup.mk [p]*FreeGroup.mk u*(FreeGroup.mk [p])⁻¹ =
       FreeGroup.mk (u.rotate 1):=by
       cases u with
       | nil=>exact absurd rfl hy
       | cons a as=>
        have hr:(a :: as).rotate 1=as ++ [a]:=by
         cases as with | nil=>simp | cons b bs=>simp[List.rotate_cons_succ]
        rw[hr,fGma]
        rw[show FreeGroup.mk (a :: as)=FreeGroup.mk [a]*FreeGroup.mk as by
         rw[← fGma];rfl]
        have hp:p=iL a:=ho;rw[hp,mSil];group
      rw[hi];have h:=ih l' (u.rotate 1) hg hh (qU hA);simpa using h
     ·by_cases hj:p=u.getLast hy
      ·have hi:FreeGroup.mk [p]*FreeGroup.mk u*(FreeGroup.mk [p])⁻¹ =
        FreeGroup.mk (u.rotate (u.length-1)):=by
        have hB:u=u.dropLast ++ [u.getLast hy]:=(List.dropLast_append_getLast hy).symm
        have hr:u.rotate (u.length-1)=[u.getLast hy] ++ u.dropLast:=by
         have hC: u.length-1≤u.length:=Nat.sub_le _ _;rw[List.rotate_eq_drop_append_take hC]
         have hd:u.drop (u.length-1)=[u.getLast hy]:=by
          have hlen_dl:u.dropLast.length=u.length-1:=by simp
          conv_lhs=>rw[hB]
          rw[show (u.dropLast ++ [u.getLast hy]).length-1=u.dropLast.length by simp,List.drop_left]
         have ht:u.take (u.length-1)=u.dropLast:=by
          conv_lhs=>rw[hB]
          rw[show (u.dropLast ++ [u.getLast hy]).length-1=u.dropLast.length by simp,List.take_left]
         rw[hd,ht]
        rw[hr,fGma]
        conv_lhs=>rw[hB]
        rw[fGma,hj];group
       rw[hi];have h:=ih l' (u.rotate (u.length-1)) hg hh (qr hA);simpa using h
      ·
       have hf : ∀ ws:List Let,(FreeGroup.mk ws)⁻¹=FreeGroup.mk ((ws.map iL).reverse):=by
        intro ws;induction ws with
        | nil=>simp
        | cons a as ih'=>
         simp only [ZY,Kp,fGma,mSil]
         rw[← ih',show FreeGroup.mk (a :: as)=FreeGroup.mk [a]*FreeGroup.mk as by
          rw[← fGma];rfl];group
       have hb : ∀ ws:List Let,FreeGroup.IsReduced ws→FreeGroup.IsReduced ((ws.map iL).reverse):=by
        intro ws;induction ws with
        | nil=>intro _;simp[FreeGroup.IsReduced]
        | cons a as ih'=>
         intro hD;simp only [ZY,Kp]
         refine qq (ih' (by
          cases as with | nil=>simp | cons b bs=>exact (List.isChain_cons_cons.mp hD).2)) (by simp[FreeGroup.IsReduced]) ?_
         intro hs _;simp only [List.head_cons]
         have hc:((as.map iL).reverse).getLast hs=iL (as.head (by
          intro h;simp[h] at hs)):=by
          cases as with
          | nil=>simp at hs
          | cons b bs=>simp[List.getLast_append_of_ne_nil]
         rw[hc,invLet_invLet]
         have hm:a≠iL (as.head (by intro h;simp[h] at hs)):=by
          cases as with
          | nil=>simp at hs
          | cons b bs=>
           have h1:=(List.isChain_cons_cons.mp hD).1
           rcases a with ⟨a1,a2⟩;rcases b with ⟨b1,b2⟩
           simp only [iL,List.head_cons] at h1 ⊢;intro he;cases he;exact absurd (h1 rfl) (by cases b2 <;> simp)
         exact fun h=>hm (by rw[← h])
       have ha:FreeGroup.IsReduced (l ++ u ++ (l.map iL).reverse):=by
        refine qq ?_ (hb l hw) ?_
        ·refine qq hw (qS hA) ?_;intro _ _;exact ho
        ·intro _ hv
         rw[List.getLast_append_of_ne_nil _ hy]
         have hx:((l.map iL).reverse).head hv=iL p:=by
          have:(l.map iL).reverse=iL p :: (l'.map iL).reverse:=by
           conv_lhs=>rw[hk]
           simp[ZZ,List.reverse_append]
          simp[this]
         rw[hx,invLet_invLet];exact fun h=>hj h.symm
       rw[← hq,hf l,← fGma,← fGma];unfold FreeGroup.norm;rw[FreeGroup.toWord_mk,FreeGroup.IsReduced.reduce_eq ha]
       simp;omega
 have h:=hE c.toWord.length c.toWord u le_rfl FreeGroup.isReduced_toWord hu;rwa [freeGroup_mk_toWord] at h
lemma Qc {K : ℕ} (hK:(64 : ℝ)≤(K : ℝ)) (as:List ℕ) :
 (as.map fun a=>g K a).sum≤g K as.sum:=by
 induction as with
 | nil=>
  simp only [List.map_nil,List.sum_nil]
  have ha:0 < K:=by exact_mod_cast (show (0 : ℝ) < (K : ℝ) by linarith)
  exact Qv ha 0
 | cons a as ih=>
  simp only [ZY,Ki];exact (add_le_add_right ih _).trans (Qp hK a as.sum)
lemma Qm {G:CMap} (hconn:nC G.rev G.face=1) (q₁ q₂ : O G.face) :
 ReflTransGen (fun a b:O G.face=>∃ d:G.D,mO G.face d=a∧mO G.face (G.rev d)=b) q₁ q₂:=by
 obtain ⟨x₁,rfl⟩:=Zj q₁;obtain ⟨x₂,rfl⟩:=Zj q₂
 have hrel:(cS G.rev G.face).r x₁ x₂:=
  Zh (Fintype.card_le_one_iff.mp hconn.le (mC G.rev G.face x₁) (mC G.rev G.face x₂))
 have ha : ∀ a b:O G.face,
  ReflTransGen (fun u v:O G.face=>∃ d:G.D,mO G.face d=u∧mO G.face (G.rev d)=v) a b→
  ReflTransGen (fun u v:O G.face=>∃ d:G.D,mO G.face d=u∧mO G.face (G.rev d)=v) b a:=by
  intro a b h;induction h with
  | refl=>exact Z9
  | tail _ hstep ih=>
   obtain ⟨d,h1,h2⟩:=hstep;exact (Zb ⟨G.rev d,h2,by rwa [G.rev_invol]⟩).trans ih
 induction hrel with
 | rel u v huv=>
  rcases huv with rfl | rfl
  ·exact Zb ⟨u,rfl,rfl⟩
  ·have hb:mO G.face (G.face u)=mO G.face u:=
    Zg (Zl ⟨(1 : ℤ),by simp⟩)
   exact (Zz (ReflTransGen _ (mO G.face u)) hb).mpr Z9
 | refl _=>exact Z9
 | symm _ _ _ ih=>exact ha _ _ ih
 | trans _ _ _ _ _ ih1 ih2=>exact ih1.trans ih2
def Qy {α : Type*} (R : α→α→Prop) : ℕ→α→α→Prop
 | 0,a,b=>a=b
 | n+1,a,b=>∃ c,Qy R n a c∧R c b
lemma qK {α : Type*} {R : α→α→Prop} {a b : α}
 (h:ReflTransGen R a b) : ∃ n,Qy R n a b:=by
 induction h with
 | refl=>exact ⟨0,rfl⟩
 | tail _ hs ih=>obtain ⟨n,hn⟩:=ih;exact ⟨n+1,_,hn,hs⟩
noncomputable def dD (G:CMap) (hconn:nC G.rev G.face=1) (r0:O G.face) (q:O G.face) : ℕ:=by
 classical
 let adj:=fun a b:O G.face=>∃ d:G.D,mO G.face d=a∧mO G.face (G.rev d)=b;exact Nat.find (qK (Qm hconn r0 q))
lemma dualDist_spec (G:CMap) (hconn:nC G.rev G.face=1) (r0 q:O G.face) :
 Qy (fun a b:O G.face=>∃ d:G.D,mO G.face d=a∧mO G.face (G.rev d)=b)
  (dD G hconn r0 q) r0 q:=by
 classical
 exact Nat.find_spec (qK (Qm hconn r0 q))
lemma dualDist_min (G:CMap) (hconn:nC G.rev G.face=1) (r0 q:O G.face) {n : ℕ}
 (hn:Qy (fun a b:O G.face=>∃ d:G.D,mO G.face d=a∧mO G.face (G.rev d)=b) n r0 q) :
 dD G hconn r0 q≤n:=by
 classical
 exact Nat.find_min' (qK (Qm hconn r0 q)) hn
lemma dualDist_root (G:CMap) (hconn:nC G.rev G.face=1) (r0:O G.face) :
 dD G hconn r0 r0=0:=
 Nat.eq_zero_of_le_zero (dualDist_min G hconn r0 r0 (n:=0) rfl)
lemma qN (G:CMap) (hconn:nC G.rev G.face=1) (r0 q:O G.face) :
 dD G hconn r0 q=0↔q=r0:=by
 constructor
 ·intro h;have hs:=dualDist_spec G hconn r0 q;rw[h] at hs;exact hs.symm
 ·rintro rfl;exact dualDist_root G hconn q
lemma dualDist_step_le (G:CMap) (hconn:nC G.rev G.face=1) (r0:O G.face) (d:G.D) :
 dD G hconn r0 (mO G.face (G.rev d))≤dD G hconn r0 (mO G.face d)+1:=
 dualDist_min G hconn r0 _ ⟨mO G.face d,dualDist_spec G hconn r0 _,d,rfl,rfl⟩
lemma qE (G:CMap) (hconn:nC G.rev G.face=1) (r0 q:O G.face) (hq:q≠r0) :
 ∃ d:G.D,mO G.face d=q∧
  dD G hconn r0 (mO G.face (G.rev d))+1=dD G hconn r0 q:=by
 have hpos:0 < dD G hconn r0 q:=Nat.pos_of_ne_zero fun h=>hq ((qN G hconn r0 q).mp h);have hs:=dualDist_spec G hconn r0 q
 cases hd:dD G hconn r0 q with
 | zero=>omega
 | succ k=>
  rw[hd] at hs;obtain ⟨p,ha,d',h1,h2⟩:=hs;have hdp_le:dD G hconn r0 p≤k:=dualDist_min G hconn r0 p ha
  have hdp_ge: k≤dD G hconn r0 p:=by
   have:=dualDist_step_le G hconn r0 d'
   rw[h1,h2,hd] at this;omega
  refine ⟨G.rev d',h2,?_⟩
  rw[G.rev_invol,h1];omega
lemma qP (G:CMap) (a b:Bary G.D)
 (h:bV G a=bV G b) :
 SameCycle (vO (bM G)) a b:=by
 let bv:=vO (bM G)
 have he : ∀ u w:G.D,SameCycle (G.rev.trans G.face) u w→bv.SameCycle (Bary.vm u) (Bary.vm w):=by
  intro u w hg;obtain ⟨k,hk⟩:=pNe (G.rev.trans G.face) hg
  have hi : ∀ n : ℕ,bv.SameCycle (Bary.vm u) (Bary.vm (((G.rev.trans G.face) ^ n) u)):=fun n=>by
   induction n with
   | zero=>exact Zm _ _
   | succ n ih=>
    refine ih.trans ⟨(2 : ℤ),?_⟩
    rw[show (2 : ℤ)=((2 : ℕ) : ℤ) from rfl,zpow_natCast,pow_two];change bv (bv (Bary.vm _))=_;rw[ZU];rfl
  exact hk▸hi k
 have hf : ∀ u w:G.D,G.rev.SameCycle u w→bv.SameCycle (Bary.mv u) (Bary.mv w):=by
  intro u w hg;obtain ⟨k,hk⟩:=pNe G.rev hg
  have hi : ∀ n : ℕ,bv.SameCycle (Bary.mv u) (Bary.mv ((G.rev ^ n) u)):=fun n=>by
   induction n with
   | zero=>exact Zm _ _
   | succ n ih=>
    refine ih.trans ⟨(2 : ℤ),?_⟩
    rw[show (2 : ℤ)=((2 : ℕ) : ℤ) from rfl,zpow_natCast,pow_two];change bv (bv (Bary.mv _))=_;rw[ZU];rfl
  exact hk▸hi k
 have hd : ∀ u w:G.D,G.face.SameCycle u w→bv.SameCycle (Bary.cm u) (Bary.cm w):=by
  intro u w hg;obtain ⟨k,hk⟩:=pNe G.face hg
  have hi : ∀ n : ℕ,bv.SameCycle (Bary.cm u) (Bary.cm ((G.face ^ n) u)):=fun n=>by
   induction n with
   | zero=>exact Zm _ _
   | succ n ih=>
    refine ih.trans (Zl ⟨(2 : ℤ),?_⟩)
    rw[show (2 : ℤ)=((2 : ℕ) : ℤ) from rfl,zpow_natCast,pow_two];rw[ZU,Zo];change bv (bv (Bary.cm (G.face ((G.face ^ n) u))))=Bary.cm ((G.face ^ n) u);change Qw G (bR G (Qw G (bR G (Bary.cm (G.face ((G.face ^ n) u))))))=Bary.cm ((G.face ^ n) u);simp[Qw,bR]
  exact hk▸hi k
 have ha : ∀ d:G.D,bv.SameCycle (Bary.vc d) (Bary.vm (G.rev d)):=fun d=>
  Zl ⟨(1 : ℤ),by change Bary.vc (G.rev (G.rev d))=Bary.vc d;rw[G.rev_invol]⟩
 have hc : ∀ d:G.D,bv.SameCycle (Bary.mc d) (Bary.mv d):=fun d=>
  ⟨(1 : ℤ),rfl⟩
 have hb : ∀ d:G.D,bv.SameCycle (Bary.cv d) (Bary.cm d):=fun d=>
  Zl ⟨(1 : ℤ),rfl⟩
 cases a <;> cases b <;> simp only [bV,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at h
 ·exact he _ _ (Zh h)
 ·exact (he _ _ (Zh h)).trans (ha _).symm
 ·exact hf _ _ (Zh h)
 ·exact (hf _ _ (Zh h)).trans (hc _).symm
 ·exact (hc _).trans (hf _ _ (Zh h))
 ·exact (hc _).trans ((hf _ _ (Zh h)).trans (hc _).symm)
 ·exact hd _ _ (Zh h)
 ·exact (hd _ _ (Zh h)).trans (hb _).symm
 ·exact (hb _).trans (hd _ _ (Zh h))
 ·exact (hb _).trans ((hd _ _ (Zh h)).trans (hb _).symm)
 ·exact (ha _).trans (he _ _ (Zh h))
 ·exact (ha _).trans ((he _ _ (Zh h)).trans (ha _).symm)
noncomputable def baryTree (G:CMap) (hconn:nC G.rev G.face=1) (r0:O G.face) :
 { T:RootedTree (bM G) //
   T.root=mO (vO (bM G)) (Bary.cm r0.out)∧
   (∀ (v:O (vO (bM G))),
    ((T.ancList v).filter fun u=>
     match bV G u.out with
     | Sum.inr (Sum.inr q)=>q≠r0
     | _=>False).length≤
     Finset.univ.sup (fun q:O G.face=>dD G hconn r0 q))∧
   (∀ (v:O (vO (bM G))) (_hv:v≠T.root) (e:O G.rev),
    bV G v.out=Sum.inr (Sum.inl e)→
    ∃ x:G.D,mO G.rev x=e∧
     bV G (T.parentV v).out=Sum.inr (Sum.inr (mO G.face x))) }:=by
 classical
 let B:=bM G;let dist:=dD G hconn r0;let R:=Finset.univ.sup dist;have hdist_le : ∀ q:O G.face,dist q≤R:=fun q=>Finset.le_sup (mem_univ q)
 let tag:O (vO B)→O (G.rev.trans G.face)⊕O G.rev⊕O G.face:=
  Quotient.lift (bV G) fun a b ⟨k,hk⟩=>by
   have hss : ∀ x:Bary G.D,bV G ((vO B)⁻¹ x)=bV G x:=fun x=>by
    have:=bVs G ((vO B)⁻¹ x)
    have hi:(vO B) ((vO B)⁻¹ x)=x:=Zv _ x;change bV G ((vO B) ((vO B)⁻¹ x))=_ at this;rw[hi] at this;exact this.symm
   have hp : ∀ n : ℤ,∀ x:Bary G.D,bV G (((vO B) ^ n) x)=bV G x:=fun n=>by
    induction n using Int.induction_on with
    | zero=>intro _;rfl
    | succ n ih=>intro x;rw[zpow_add_one];change bV G (((vO B) ^ (n : ℤ)) ((vO B) x))=_;rw[ih ((vO B) x)];exact bVs G x
    | pred n ih=>intro x;rw[zpow_sub_one];change bV G (((vO B) ^ (-(n : ℤ))) ((vO B)⁻¹ x))=_;rw[ih ((vO B)⁻¹ x)];exact hss x
   have:=hp k a;rw[hk] at this;exact this.symm
 have htag_inj:Function.Injective tag:=fun q1 q2 h=>
  Quotient.inductionOn₂ q1 q2 (fun a b hab=>Zg (qP G a b hab)) h
 have htag_eq_out : ∀ v:O (vO B),tag v=bV G v.out:=fun v=>by
  have:=Zz tag (Zi v);exact this.symm
 let rootB:O (vO B):=mO (vO B) (Bary.cm r0.out);have htag_root:tag rootB=Sum.inr (Sum.inr r0):=by change bV G (Bary.cm r0.out)=_;simp[bV,mO,Zi]
 let parF:(q:O G.face)→q≠r0→G.D:=fun q hq=>
  choose (qE G hconn r0 q hq)
 have hparF_spec : ∀ q (hq:q≠r0),
  mO G.face (parF q hq)=q∧dist (mO G.face (G.rev (parF q hq)))+1=dist q:=
  fun q hq=>Z0 (qE G hconn r0 q hq)
 let isTreeMid:O G.rev→Prop:=fun e=>
  ∃ (q:O G.face) (hq:q≠r0),mO G.rev (parF q hq)=e
 have hmid_uniq : ∀ {q1 q2:O G.face} (h1:q1≠r0) (h2:q2≠r0),
  mO G.rev (parF q1 h1)=mO G.rev (parF q2 h2)→q1=q2:=fun {q1 q2} h1 h2 heq=>by
  have hsc:G.rev.SameCycle (parF q1 h1) (parF q2 h2):=Zh heq
  have hor:parF q1 h1=parF q2 h2∨parF q1 h1=G.rev (parF q2 h2):=by
   obtain ⟨k,hk⟩:=pNe G.rev hsc
   have heven : ∀ m : ℕ,(G.rev ^ m) (parF q1 h1)=parF q1 h1∨(G.rev ^ m) (parF q1 h1)=G.rev (parF q1 h1):=fun m=>by
    induction m with
    | zero=>exact Or.inl rfl
    | succ m ih=>
     rw[ZU,Zo]
     rcases ih with h | h
     ·exact Or.inr (by rw[h])
     ·exact Or.inl (by rw[h,G.rev_invol])
   rcases heven k with h | h
   ·exact Or.inl (h.symm.trans hk)
   ·exact Or.inr (by rw[← hk,h,G.rev_invol])
  rcases hor with he | hr
  ·rw[← (hparF_spec q1 h1).1,← (hparF_spec q2 h2).1,he]
  ·have hs1:=(hparF_spec q1 h1).2;have hs2:=(hparF_spec q2 h2).2;rw[hr,G.rev_invol,(hparF_spec q2 h2).1] at hs1;rw[← hr,(hparF_spec q1 h1).1] at hs2;omega
 let depthOf:O (G.rev.trans G.face)⊕O G.rev⊕O G.face→ℕ
  | Sum.inr (Sum.inr q)=>2*dist q
  | Sum.inr (Sum.inl e)=>
   if h:isTreeMid e then 2*dist (choose h)-1
   else 2*dist (mO G.face e.out)+1
  | Sum.inl u=>2*dist (mO G.face (G.rev u.out))+1
 let parOf:(t:O (G.rev.trans G.face)⊕O G.rev⊕O G.face)→
  t≠Sum.inr (Sum.inr r0)→Bary G.D
  | Sum.inr (Sum.inr q),hne=>Bary.cm (parF q (fun h=>hne (by simp[h])))
  | Sum.inr (Sum.inl e),_=>
   if h:isTreeMid e then
    Bary.mc (G.rev (parF (choose h) (Z0 h).1))
   else Bary.mc e.out
  | Sum.inl u,_=>Bary.vc (G.rev u.out)
 have hrev_eq_orb : ∀ x y:G.D,mO G.rev x=mO G.rev y→x=y∨x=G.rev y:=fun x y h=>by
  obtain ⟨k,hk⟩:=pNe G.rev (Zh h)
  have heven : ∀ m : ℕ,(G.rev ^ m) x=x∨(G.rev ^ m) x=G.rev x:=fun m=>by
   induction m with
   | zero=>exact Or.inl rfl
   | succ m ih=>
    rw[ZU,Zo]
    rcases ih with h' | h'
    ·exact Or.inr (by rw[h'])
    ·exact Or.inl (by rw[h',G.rev_invol])
  rcases heven k with h' | h'
  ·exact Or.inl (h'.symm.trans hk)
  ·exact Or.inr (by rw[← hk,h',G.rev_invol])
 let T:RootedTree B:=
  { root:=rootB
    depth:=fun v=>depthOf (tag v)
    parent:=fun v hv=>parOf (tag v) (fun he=>hv (htag_inj (he.trans htag_root.symm)))
    depth_root:=by rw[htag_root];simp[depthOf,dist,dualDist_root]
    tail_parent:=fun v hv=>by
     apply htag_inj
     have hne:tag v≠Sum.inr (Sum.inr r0):=fun he=>hv (htag_inj (he.trans htag_root.symm));change bV G (parOf (tag v) hne)=tag v
     generalize tag v=tv at hne ⊢
     cases tv with
     | inl u=>simp[parOf,bV,G.rev_invol,mO,Zi]
     | inr s=>
      cases s with
      | inl e=>
       dsimp only [parOf];split_ifs with hm
       ·have hspec:=(Z0 hm).2
        simp only [bV]
        have:mO G.rev (G.rev (parF (choose hm) (Z0 hm).1))=mO G.rev (parF (choose hm) (Z0 hm).1):=
         Zg (Zl ⟨(1 : ℤ),by simp⟩)
        rw[this,hspec]
       ·simp[bV,mO,Zi]
      | inr q=>
       have hq:q≠r0:=fun h=>hne (by simp[h]);simp[parOf,bV,(hparF_spec q hq).1]
    depth_head:=fun v hv=>by
     have hne:tag v≠Sum.inr (Sum.inr r0):=fun he=>hv (htag_inj (he.trans htag_root.symm));change depthOf (bV G (B.rev (parOf (tag v) hne)))+1=depthOf (tag v)
     generalize tag v=tv at hne ⊢
     cases tv with
     | inl u=>
      have hf:mO G.face (G.face (G.rev u.out))=mO G.face (G.rev u.out):=
       Zg (Zl ⟨(1 : ℤ),by simp⟩)
      change depthOf (Sum.inr (Sum.inr (mO G.face (G.face (G.rev u.out)))))+1=2*dist (mO G.face (G.rev u.out))+1;rw[hf]
     | inr s=>
      cases s with
      | inl e=>
       dsimp only [parOf,depthOf];split_ifs with hm
       ·have hspec:=(hparF_spec (choose hm) (Z0 hm).1).2;have hq:=(Z0 hm).1;have hpos:0 < dist (choose hm):=Nat.pos_of_ne_zero fun h=>hq ((qN G hconn r0 _).mp h);change depthOf (Sum.inr (Sum.inr (mO G.face (G.rev (parF (choose hm) (Z0 hm).1)))))+1=2*dist (choose hm)-1;dsimp only [depthOf];omega
       ·change depthOf (Sum.inr (Sum.inr (mO G.face e.out)))+1=2*dist (mO G.face e.out)+1;rfl
      | inr q=>
       have hq:q≠r0:=fun h=>hne (by simp[h]);have hm:isTreeMid (mO G.rev (parF q hq)):=⟨q,hq,rfl⟩;change depthOf (Sum.inr (Sum.inl (mO G.rev (parF q hq))))+1=2*dist q;dsimp only [depthOf];rw[dif_pos hm];have hch:choose hm=q:=hmid_uniq (Z0 hm).1 hq (Z0 hm).2;rw[hch];have hpos:0 < dist q:=Nat.pos_of_ne_zero fun h=>hq ((qN G hconn r0 _).mp h)
       omega }
 refine ⟨T,rfl,?_⟩
 have hparentV_tag : ∀ (v:O (vO B)) (hv:v≠rootB),
  tag (T.parentV v)=bV G (B.rev (parOf (tag v) (fun he=>hv (htag_inj (he.trans htag_root.symm))))):=fun v hv=>by
  simp only [RootedTree.parentV,dif_neg hv,T,tag];rfl
 have hpar_eq : ∀ {t₁ t₂} (h:t₁=t₂) h₁ h₂,parOf t₁ h₁=parOf t₂ h₂:=by rintro _ _ rfl _ _;rfl
 have hbound : ∀ d : ℕ,∀ v:O (vO B),T.depth v≤d→
  ((T.ancList v).filter (fun u=>
   match bV G u.out with | Sum.inr (Sum.inr q)=>q≠r0 | _=>False)).length≤
  (match tag v with
   | Sum.inr (Sum.inr q)=>dist q
   | Sum.inr (Sum.inl e)=>
    if h:isTreeMid e then dist (choose h)-1
    else dist (mO G.face e.out)
   | Sum.inl u=>dist (mO G.face (G.rev u.out))):=by
  have hanc_eq : ∀ v:O (vO B),
   T.ancList v=v :: if hv:v=rootB then [] else T.ancList (T.parentV v):=by
   intro v;unfold RootedTree.ancList
   by_cases hv:v=rootB
   ·subst hv;rw[show T.depth rootB=0 from T.depth_root];simp
   ·have hd:T.depth (T.parentV v)+1=T.depth v:=by
     have:=T.depth_parentV hv;omega
    rw[dif_neg hv,← hd,List.range_succ_eq_map,ZY,Ka];simp only [Function.iterate_zero,id_eq,Function.comp_def,Function.iterate_succ_apply]
  intro d;induction d with
  | zero=>
   intro v hv;have hvr:v=rootB:=(by by_contra hne;have:=T.depth_parentV hne;omega);subst hvr;rw[hanc_eq,dif_pos rfl];simp[← htag_eq_out,htag_root,dist,dualDist_root]
  | succ d ih=>
   intro v hv
   by_cases hvr:v=rootB
   ·subst hvr;rw[hanc_eq,dif_pos rfl];simp[← htag_eq_out,htag_root]
   ·rw[hanc_eq,dif_neg hvr,List.filter_cons]
    have hpd:T.depth (T.parentV v)≤d:=(by have:=T.depth_parentV hvr;omega);have ih':=ih (T.parentV v) hpd;have hne:tag v≠Sum.inr (Sum.inr r0):=fun he=>hvr (htag_inj (he.trans htag_root.symm));rw[← htag_eq_out v]
    rcases ht:tag v with u | e | q
    ·have hptag:tag (T.parentV v)=Sum.inr (Sum.inr (mO G.face (G.rev u.out))):=by
      rw[hparentV_tag v hvr];rw[hpar_eq ht _ (by simp)];change bV G (Bary.cv (G.face (G.rev u.out)))=_;dsimp only [bV];congr 2;exact Zg (Zl ⟨(1 : ℤ),by simp⟩)
     rw[hptag] at ih';simpa[ht] using ih'
    ·dsimp only
     by_cases hm:isTreeMid e
     ·have hptag:tag (T.parentV v)=Sum.inr (Sum.inr (mO G.face (G.rev (parF (choose hm) (Z0 hm).1)))):=by
       rw[hparentV_tag v hvr];rw[hpar_eq ht _ (by simp)];dsimp only [parOf];rw[dif_pos hm];rfl
      rw[hptag] at ih';have hs:=(hparF_spec (choose hm) (Z0 hm).1).2;rw[dif_pos hm] at *;simp only [decide_false,Bool.false_eq_true,↓reduceIte] at *;omega
     ·have hptag:tag (T.parentV v)=Sum.inr (Sum.inr (mO G.face e.out)):=by
       rw[hparentV_tag v hvr];rw[hpar_eq ht _ (by simp)];dsimp only [parOf];rw[dif_neg hm];rfl
      rw[hptag] at ih';rw[dif_neg hm];simpa[ht] using ih'
    ·have hq:q≠r0:=fun h=>hne (by simp[ht,h]);have hpos:0 < dist q:=Nat.pos_of_ne_zero fun h=>hq ((qN G hconn r0 _).mp h);have hmid:isTreeMid (mO G.rev (parF q hq)):=⟨q,hq,rfl⟩;have hptag:tag (T.parentV v)=Sum.inr (Sum.inl (mO G.rev (parF q hq))):=(by rw[hparentV_tag v hvr];rw[hpar_eq ht _ (by simp[hq])];rfl);rw[hptag] at ih';dsimp only at ih';rw[dif_pos hmid] at ih';have hch:choose hmid=q:=hmid_uniq (Z0 hmid).1 hq (Z0 hmid).2;rw[hch] at ih';simp only [hq,ne_eq,not_false_eq_true,decide_true,↓reduceIte,ZX] at *;omega
 refine ⟨fun v=>(hbound (T.depth v) v le_rfl).trans ?_,?_⟩
 ·rcases tag v with u | e | q
  ·exact hdist_le _
  ·dsimp only;split_ifs with hm
   ·exact (Nat.sub_le _ _).trans (hdist_le _)
   ·exact hdist_le _
  ·exact hdist_le _
 ·intro v hv e he
  have ht:tag v=Sum.inr (Sum.inl e):=(htag_eq_out v).trans he
  by_cases hm:isTreeMid e
  ·let x:=G.rev (parF (choose hm) (Z0 hm).1)
   refine ⟨x,?_,?_⟩
   ·have h1:mO G.rev x=mO G.rev (parF (choose hm) (Z0 hm).1):=
     Zg (Zl ⟨(1 : ℤ),by simp[x]⟩)
    exact h1.trans (Z0 hm).2
   ·rw[← htag_eq_out,hparentV_tag v hv,hpar_eq ht _ (by simp)];dsimp only [parOf];rw[dif_pos hm];rfl
  ·refine ⟨e.out,Zi e,?_⟩;rw[← htag_eq_out,hparentV_tag v hv,hpar_eq ht _ (by simp)];dsimp only [parOf];rw[dif_neg hm];rfl
lemma qp {α : Type*} [Fintype α] [DecidableEq α]
 (σ : Perm α) (a b : α) {x y : α} (h : σ.SameCycle x y) :
 let τ:=swap a b * σ
 τ.SameCycle x y∨
  ((τ.SameCycle x a∨τ.SameCycle x b)∧(τ.SameCycle y a∨τ.SameCycle y b)):=by
 intro τ;obtain ⟨k,hk⟩:=pNe σ h
 have hi : ∀ n : ℕ,τ.SameCycle x ((σ ^ n) x)∨
  ((τ.SameCycle x a∨τ.SameCycle x b)∧(τ.SameCycle ((σ ^ n) x) a∨τ.SameCycle ((σ ^ n) x) b)):=by
  intro n;induction n with
  | zero=>exact Or.inl (Zm _ _)
  | succ n ih=>
   set z:=(σ ^ n) x;have hh:(σ ^ (n+1)) x=σ z:=(by rw[ZU,Zo]);rw[hh]
   by_cases ha : σ z=a
   ·have hg : τ.SameCycle z b:=⟨(1 : ℤ),by simp[τ,ha]⟩
    have he : τ.SameCycle (σ z) a:=ha▸Zm _ _
    rcases ih with hxz | ⟨hxab,_⟩
    ·exact Or.inr ⟨Or.inr (hxz.trans hg),Or.inl he⟩
    ·exact Or.inr ⟨hxab,Or.inl he⟩
   ·by_cases hb : σ z=b
    ·have hf : τ.SameCycle z a:=⟨(1 : ℤ),by simp[τ,hb]⟩
     have hc : τ.SameCycle (σ z) b:=hb▸Zm _ _
     rcases ih with hxz | ⟨hxab,_⟩
     ·exact Or.inr ⟨Or.inl (hxz.trans hf),Or.inr hc⟩
     ·exact Or.inr ⟨hxab,Or.inr hc⟩
    ·have hd : τ.SameCycle z (σ z):=
      ⟨(1 : ℤ),by simp[τ,Zq ha hb]⟩
     rcases ih with hxz | ⟨hxab,hzab⟩
     ·exact Or.inl (hxz.trans hd)
     ·refine Or.inr ⟨hxab,?_⟩
      rcases hzab with h' | h'
      ·exact Or.inl (hd.symm.trans h')
      ·exact Or.inr (hd.symm.trans h')
 exact hk▸hi k
lemma qh {α : Type*} [Fintype α] [DecidableEq α]
 (rev face:Perm α) (hi : ∀ x,rev (rev x)=x) (hn : ∀ x,rev x≠x)
 (d : α) (ht:face d≠rev d) (hu:face (rev d)≠d)
 (hc : ¬ (face d=d∧face (rev d)=rev d))
 (hp : ¬ ((rev.trans face) d=rev d∧(rev.trans face) (rev d)=d))
 {x y : α} (h:SameCycle (rev.trans face) x y) :
 let hr:=rev.trans face;let v1:=swap d (hr d)*hr;let v2:=swap (rev d) (v1 (rev d))*v1
 ∃ (u₁ u₂ : DP rev d),
  (u₁.1=face d∨u₁.1=face (rev d))∧
  (u₂.1=face d∨u₂.1=face (rev d))∧
  (v2.SameCycle x y∨
   ((x=d∨x=rev d∨v2.SameCycle x u₁.1∨v2.SameCycle x u₂.1)∧
    (y=d∨y=rev d∨v2.SameCycle y u₁.1∨v2.SameCycle y u₂.1))):=by
 intro hr v1 v2;have hy:d≠rev d:=(hn d).symm;have hA:hr d=face (rev d):=rfl;have hB:hr (rev d)=face d:=(by simp[hr,Zu,hi]);have hd:hr d≠d:=(by rwa [hA]);have hg:hr (rev d)≠rev d:=(by rwa [hB]);obtain ⟨hv2d,hs,_,_⟩:=QQ rev hr hi hn hd hg hp;have hv:v1 d=d:=(by simp[v1]);have hq:face d≠d→face d≠d∧face d≠rev d:=fun h1=>⟨h1,ht⟩;have ho:face (rev d)≠rev d→face (rev d)≠d∧face (rev d)≠rev d:=fun h1=>⟨hu,h1⟩
 let u₁ : DP rev d:=
  if h1:face d≠d then ⟨face d,hq h1⟩
  else ⟨face (rev d),ho (fun h2=>hc ⟨not_not.mp h1,h2⟩)⟩
 let u₂ : DP rev d:=
  if h2:face (rev d)≠rev d then ⟨face (rev d),ho h2⟩
  else ⟨face d,hq (fun h1=>hc ⟨h1,not_not.mp h2⟩)⟩
 have hh:v1 (rev d)=u₁.1:=by
  dsimp[u₁];by_cases hw:face d≠d
  ·rw[dif_pos hw];change swap d (hr d) (hr (rev d))=face d;rw[hB];exact Zq hw (fun h=>hy (hr.injective (hB.trans h)).symm)
  ·rw[dif_neg hw];push Not at hw;change swap d (hr d) (hr (rev d))=face (rev d);rw[hB,hw,Zr,hA]
 have hl : ∀ z,v1.SameCycle z d→z=d:=fun z hz=>by
  obtain ⟨k,hk⟩:=pNe v1 hz.symm
  have hf : ∀ n : ℕ,(v1 ^ n) d=d:=fun n=>by
   induction n with | zero=>rfl | succ n ih=>rw[ZU,Zo,ih,hv]
  rw[← hk,hf]
 have hj : ∀ z,v2.SameCycle z (rev d)→z=rev d:=fun z hz=>by
  obtain ⟨k,hk⟩:=pNe v2 hz.symm
  have hf : ∀ n : ℕ,(v2 ^ n) (rev d)=rev d:=fun n=>by
   induction n with | zero=>rfl | succ n ih=>rw[ZU,Zo,ih,hs]
  rw[← hk,hf]
 have hm : ∀ z,v1.SameCycle z d∨v1.SameCycle z (hr d)→
  z=d∨z=rev d∨v2.SameCycle z u₁.1∨v2.SameCycle z u₂.1:=fun z hz=>by
  rcases hz with hzd | hzv
  ·exact Or.inl (hl z hzd)
  ·have hx:hr d=u₂.1∨hr d=rev d:=by
    dsimp[u₂];by_cases h2:face (rev d)≠rev d
    ·left;simp[h2,hA]
    ·right;rw[hA];exact not_not.mp h2
   rcases hx with he | he
   ·rw[he] at hzv
    rcases qp v1 (rev d) (v1 (rev d)) hzv with h' | ⟨h1,_⟩
    ·exact Or.inr (Or.inr (Or.inr h'))
    ·rcases h1 with h1a | h1b
     ·exact Or.inr (Or.inl (hj z h1a))
     ·exact Or.inr (Or.inr (Or.inl (hh▸h1b)))
   ·rw[he] at hzv
    rcases qp v1 (rev d) (v1 (rev d)) hzv with h' | ⟨h1,_⟩
    ·exact Or.inr (Or.inl (hj z h'))
    ·rcases h1 with h1a | h1b
     ·exact Or.inr (Or.inl (hj z h1a))
     ·exact Or.inr (Or.inr (Or.inl (hh▸h1b)))
 refine ⟨u₁,u₂,by dsimp[u₁];split_ifs <;> simp,by dsimp[u₂];split_ifs <;> simp,?_⟩
 rcases qp hr d (hr d) h with h1 | ⟨hx1,hy1⟩
 ·rcases qp v1 (rev d) (v1 (rev d)) h1 with h2 | ⟨hx2,hy2⟩
  ·exact Or.inl h2
  ·refine Or.inr ⟨?_,?_⟩
   ·rcases hx2 with ha | hb;exact Or.inr (Or.inl (hj x ha));exact Or.inr (Or.inr (Or.inl (hh▸hb)))
   ·rcases hy2 with ha | hb;exact Or.inr (Or.inl (hj y ha));exact Or.inr (Or.inr (Or.inl (hh▸hb)))
 ·exact Or.inr ⟨hm x hx1,hm y hy1⟩
lemma QL {T:Finset F} {l:List F} (h:iF T l) :
 iF T (l.reverse.map (·⁻¹)):=fun x hx=>by
 rcases List.mem_map.mp hx with ⟨y,hy,rfl⟩
 rcases h y (List.mem_reverse.mp hy) with ⟨r,hr,g,rfl | rfl⟩
 ·exact ⟨r,hr,g,Or.inr (by group)⟩
 ·exact ⟨r,hr,g,Or.inl (by group)⟩
lemma QK (l:List F) :
 (l.reverse.map (·⁻¹)).prod=l.prod⁻¹:=by
 induction l with
 | nil=>simp
 | cons a as ih=>rw[Kp,ZZ,List.map_singleton,Kq,List.prod_singleton,List.prod_cons,ih,mul_inv_rev]
lemma SP.inv {T:Finset F} {w:F} {k : ℕ} {ws:List F}
 (h:SP T w k ws):SP T w⁻¹ k (ws.reverse.map (·⁻¹)):=fun fs hlen hfs=>by
 let gs:=fs.reverse.map fun l=>l.reverse.map (·⁻¹);have ha:gs.length=ws.length:=by simpa[gs] using hlen
 obtain ⟨l,he,hd,hc⟩:=h gs ha fun i hi=>by
  have hg:ws.length-1-i < (ws.reverse.map (·⁻¹)).length:=(by simp;omega);obtain ⟨hf,hp⟩:=hfs (ws.length-1-i) hg
  have hb:gs[i]'(by omega)=(fs[ws.length-1-i]'(by omega)).reverse.map (·⁻¹):=by
   simp only [gs,Kg,Km]
   congr 1;simp only [show fs.length=ws.length by simpa using hlen]
  rw[hb];refine ⟨QL hf,?_⟩
  rw[QK,hp];simp only [Kg,Km,inv_inv];congr 1;omega
 refine ⟨l.reverse.map (·⁻¹),QL he,by rw[QK,hd],?_⟩
 rw[ZV,Ko,hc];congr 1;simp only [gs,Ka,Function.comp_def,ZV,Ko];rw[List.map_reverse,List.sum_reverse]
lemma SP.subst_head {T:Finset F} {w u:F} {k₁ k₂ : ℕ} {ws₁ ws₂ : List F}
 (h1:SP T w k₁ (u :: ws₁)) (h2:SP T u k₂ ws₂) :
 SP T w (k₁+k₂) (ws₂ ++ ws₁):=fun fs hlen hfs=>by
 have hb:(fs.take ws₂.length).length=ws₂.length:=(by simp[List.length_take];rw[ZW] at hlen;omega);have ha:(fs.drop ws₂.length).length=ws₁.length:=by simp[List.length_drop];rw[ZW] at hlen;omega
 obtain ⟨lu,hd,he,hk⟩:=h2 (fs.take ws₂.length) hb fun i hi=>by
  have:=hfs i (by rw[ZW];omega)
  simpa[List.getElem_take,Kk hi] using this
 obtain ⟨l,hf,hl,hh⟩:=h1 (lu :: fs.drop ws₂.length) (by simp[ha]) fun i hi=>by
  cases i with
  | zero=>exact ⟨hd,he⟩
  | succ j=>
   have hj:j < (fs.drop ws₂.length).length:=(by rw[ZX] at hi;omega);have hg:j < ws₁.length:=ha▸hj;have hc:=hfs (ws₂.length+j) (by rw[ZW];omega);refine ⟨by simpa[List.getElem_cons_succ,List.getElem_drop] using hc.1,?_⟩
   have hm:=hc.2;simp only [List.getElem_cons_succ,List.getElem_drop];have hr:(ws₂ ++ ws₁)[ws₂.length+j]'(by rw[ZW];omega)=ws₁[j]'hg:=(by rw[Kl (Nat.le_add_right _ _)];congr 1;omega);exact hm.trans hr
 refine ⟨l,hf,hl,?_⟩
 rw[hh];simp only [ZY,Ki,hk]
 have hsplit:(fs.map List.length).sum =
  ((fs.take ws₂.length).map List.length).sum+((fs.drop ws₂.length).map List.length).sum:=by
  rw[← Kh,← ZZ,List.take_append_drop]
 omega
lemma SP.append_comm {T:Finset F} {w:F} {k : ℕ} {ws₁ ws₂ : List F}
 (h:SP T w k (ws₁ ++ ws₂)):SP T w k (ws₂ ++ ws₁):=fun fs hlen hfs=>by
 let f2:=fs.take ws₂.length;let f1:=fs.drop ws₂.length;have hf:f2.length=ws₂.length:=(by simp[f2,List.length_take];rw[ZW] at hlen;omega);have hh:f1.length=ws₁.length:=by simp[f1,List.length_drop];rw[ZW] at hlen;omega
 obtain ⟨l,hc,he,hd⟩:=h (f1 ++ f2) (by simp[hh,hf]) fun i hi=>by
  by_cases h1:i < ws₁.length
  ·have:=hfs (ws₂.length+i) (by rw[ZW];omega)
   have hb:(ws₁ ++ ws₂)[i]'hi=ws₁[i]'h1:=Kk h1;have ha:(ws₂ ++ ws₁)[ws₂.length+i]'(by rw[ZW];omega)=ws₁[i]'h1:=by rw[Kl (Nat.le_add_right _ _)];congr 1;omega
   have hg:(f1 ++ f2)[i]'(by rw[ZW,hh,hf];rw[ZW] at hi;omega)=fs[ws₂.length+i]'(by rw[ZW] at hlen;omega):=by
    rw[Kk (show i < f1.length by omega)];simp[f1,List.getElem_drop]
   exact ⟨by rw[hg];exact this.1,by rw[hg,hb,← ha];exact this.2⟩
  ·have h2:i-ws₁.length < ws₂.length:=by rw[ZW] at hi;omega
   have:=hfs (i-ws₁.length) (by rw[ZW];omega)
   have hb:(ws₁ ++ ws₂)[i]'hi=ws₂[i-ws₁.length]'h2:=Kl (by omega : ws₁.length≤ i);have ha:(ws₂ ++ ws₁)[i-ws₁.length]'(by rw[ZW];omega)=ws₂[i-ws₁.length]'h2:=Kk h2;have hg:(f1 ++ f2)[i]'(by rw[ZW,hh,hf];rw[ZW] at hi;omega)=fs[i-ws₁.length]'(by rw[ZW] at hlen;omega):=(by rw[Kl (by omega : f1.length≤ i)];simp only [f2,List.getElem_take,hh]);exact ⟨by rw[hg];exact this.1,by rw[hg,hb,← ha];exact this.2⟩
 refine ⟨l,hc,he,?_⟩
 rw[hd,ZZ,Kh];have hsp:(fs.map List.length).sum=(f2.map List.length).sum+(f1.map List.length).sum:=(by rw[← Kh,← ZZ,List.take_append_drop]);omega
lemma SP.conj_head {T:Finset F} {w u u':F} {k : ℕ} {ws:List F}
 (h:SP T w k (u :: ws)) (hc : ∃ g:F,u'=g*u*g⁻¹) :
 SP T w k (u' :: ws):=by
 obtain ⟨g,rfl⟩:=hc
 have:=h.subst_head ((SP.singleton T (g*u*g⁻¹)).conj g⁻¹ |>.of_conj_eq ⟨1,by group⟩)
 simpa using this
structure SDMap (T : Finset F) (L : ℕ) extends CMap where
 lbl:D→Let
 lbl_rev : ∀ x,lbl (rev x)=iL (lbl x)
 root:D
 bdryF:O face
 hconn:nC rev face=1
 hgenus:nO face+nO (rev.trans face)=Fintype.card D / 2+2
 hrel : ∀ x:D,¬ face.SameCycle x root→mO face x≠bdryF→
  fN face x=L∧iF T [fW face lbl x]
lemma qo {α : Type*} [Fintype α] [DecidableEq α]
 (σ : Perm α) {d r : α} (hd : σ d=d) (hr : σ r=r)
 (a b : { x : α // x≠d∧x≠r }) :
 (rF σ hd hr).SameCycle a b↔σ.SameCycle a.1 b.1:=by
 have ha : ∀ x : { x : α // x≠d∧x≠r },(rF σ hd hr x).1=σ x.1:=fun _=>rfl;constructor
 ·intro he
  obtain ⟨n,hn⟩:=pNe (rF σ hd hr) he
  have hp : ∀ m : ℕ,(((rF σ hd hr) ^ m) a).1=(σ ^ m) a.1:=fun m=>by
   induction m with
   | zero=>rfl
   | succ m ih=>rw[ZU,Zo,ha,ih,ZU,Zo]
  exact ⟨(n : ℤ),by rw[zpow_natCast,← hp,hn]⟩
 ·intro he
  obtain ⟨n,hn⟩:=pNe σ he
  have hi : ∀ m : ℕ,∃ y : { x : α // x≠d∧x≠r },y.1=(σ ^ m) a.1∧(rF σ hd hr).SameCycle a y:=fun m=>by
   induction m with
   | zero=>exact ⟨a,rfl,Zm _ _⟩
   | succ m ih=>
    obtain ⟨y,hb,hc⟩:=ih
    exact ⟨rF σ hd hr y,by rw[ha,hb,ZU,Zo],
     hc.trans ⟨(1 : ℤ),by simp⟩⟩
  obtain ⟨y,hb,hc⟩:=hi n;exact (Zx (hb.trans hn):y=b)▸hc
namespace SDMap
variable {T:Finset F} {L : ℕ}
def fS (G:CMap) (A:Finset (O G.face)):Finset G.D:=
 Finset.univ.filter fun d=>mO G.face d∉A∧mO G.face (G.rev d)∈A
def OA (G:CMap) (A:Finset (O G.face)) (q₁ q₂ : O G.face):Prop:=
 q₁∉A∧q₂∉A∧
 ∃ d₁ d₂ : G.D,mO G.face d₁=q₁∧mO G.face d₂=q₂∧
  (d₂=G.rev d₁∨SameCycle (G.rev.trans G.face) d₁ d₂)
def OC (G:CMap) (A:Finset (O G.face)) (r:G.D):Prop:=
 ∀ q:O G.face,q∉A→ReflTransGen (OA G A) (mO G.face r) q
lemma qX {G:CMap} {A:Finset (O G.face)} {r:G.D}
 (hconn:OC G A r) {q:O G.face} (hh:q∉A) (hd:q≠mO G.face r) :
 ∃ d₁ d₂ : G.D,G.face.SameCycle d₁ r∧mO G.face d₂∉A∧mO G.face d₂≠mO G.face r∧
  (d₂=G.rev d₁∨SameCycle (G.rev.trans G.face) d₁ d₂):=by
 have hg : ∀ a b:O G.face,ReflTransGen (OA G A) a b→
  a=mO G.face r→b≠mO G.face r→
  ∃ d₁ d₂ : G.D,G.face.SameCycle d₁ r∧mO G.face d₂∉A∧mO G.face d₂≠mO G.face r∧
   (d₂=G.rev d₁∨SameCycle (G.rev.trans G.face) d₁ d₂):=by
  intro a b h;induction h with
  | refl=>intro ha hb;exact absurd ha hb
  | @tail m c _ hstep ih=>
   intro ha hc
   by_cases hm:m=mO G.face r
   ·obtain ⟨_,hcA,d₁,d₂,hf,he,hrel⟩:=hstep;exact ⟨d₁,d₂,Zh (hf.trans hm:mO G.face d₁=mO G.face r),by rwa [he],by rwa [he],hrel⟩
   ·exact ih ha hm
 exact hg (mO G.face r) q (hconn q hh) rfl hd
def ofVCMap (M:VCMap T L):SDMap T L where
 toCMap:=M.toCMap;lbl:=M.lbl;lbl_rev:=M.lbl_rev
 root:=M.outer;bdryF:=mO M.face M.outer
 hconn:=M.hconn;hgenus:=M.hgenus
 hrel:=fun x hx _=>M.hinner x hx
def toVCMap (S:SDMap T L) (A:Finset (O S.face))
 (hl:S.bdryF=mO S.face S.root)
 (hb:mO S.face S.root∉A)
 (hf : ∀ q:O S.face,q∉A→q=mO S.face S.root)
 (ha : ∀ d:S.D,S.face.SameCycle d S.root→¬ S.face.SameCycle (S.rev d) S.root) :
 { M:VCMap T L //
   M.area=A.card∧
   M.bdry=fW S.face S.lbl S.root∧
   M.perim≤(fS S.toCMap A).card }:=by
 let M:VCMap T L:=
  { D:=S.D,rev:=S.rev,face:=S.face,rev_invol:=S.rev_invol,rev_ne:=S.rev_ne,
    lbl:=S.lbl,lbl_rev:=S.lbl_rev,outer:=S.root,
    hconn:=S.hconn,hgenus:=S.hgenus,
    hinner:=fun x hx=>S.hrel x hx (by rw[hl];exact fun h=>hx (Zh h)) }
 have hg:A=Finset.univ.erase (mO S.face S.root):=by
  ext q;simp only [mem_erase,mem_univ,and_true]
  exact ⟨fun hq heq=>hb (heq▸hq),fun hne=>by by_contra hk;exact hne (hf q hk)⟩
 have he:M.area=A.card:=by
  have h1:=M.area_add_one
  have h2:A.card+1=nO S.face:=by
   rw[hg,card_erase_of_mem (mem_univ _),card_univ]
   have:0 < Fintype.card (O S.face):=Fintype.card_pos_iff.mpr ⟨mO S.face S.root⟩
   unfold nO;omega
  change M.area+1=nO S.face at h1;omega
 have hc: M.perim≤(fS S.toCMap A).card:=by
  have hi:(fL S.face S.root).toFinset⊆fS S.toCMap A:=fun d hd=>by
   have hj:S.face.SameCycle d S.root:=((mFL S.face S.root d).mp (List.mem_toFinset.mp hd)).symm;refine mem_filter.mpr ⟨mem_univ d,by rw[show mO S.face d=mO S.face S.root from Zg hj];exact hb,?_⟩
   by_contra hk;exact ha d hj (Zh (hf _ hk))
  have hh:=card_le_card hi;rw[Ks (fLn S.face S.root),fLl] at hh;exact hh
 exact ⟨M,he,rfl,hc⟩
lemma Qz {F' C' F0 C0 : ℕ} (ha:0 < F0)
 (h:(F' < F0∧C'≤C0)∨(F'=F0∧C' < C0)) :
 F'*(C'+1)+C' < F0*(C0+1)+C0:=by
 rcases h with ⟨hF,hC⟩ | ⟨hF,hC⟩
 ·have h1:=Nat.mul_le_mul_left F' (Nat.add_le_add_right hC 1);have h2:(F'+1)*(C0+1)≤F0*(C0+1):=Nat.mul_le_mul_right _ hF;rw[add_mul,one_mul] at h2;omega
 ·rw[hF]
  have:=Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right hC 1) ha;omega
private lemma QE (a b c:F):b*c=a⁻¹*(a*b)*a*(a⁻¹*c):=by group
private lemma QA (w0 w2 ld g1 g2:F) :
 g2*w2*g2⁻¹=g2*((ld⁻¹*g1)*w0⁻¹*(ld⁻¹*g1)⁻¹*(ld⁻¹*(g1*w0*g1⁻¹)*ld*w2))*g2⁻¹:=by group
private lemma QD (g x:F):x=g⁻¹*(g*x*g⁻¹)*g⁻¹⁻¹:=by group
private lemma QB (g1 g0 ld w0 w2:F) :
 g1*w0*g1⁻¹=(g1*g0⁻¹*ld)*((ld⁻¹*(g0*w0*g0⁻¹)*ld*w2)*w2⁻¹)*(g1*g0⁻¹*ld)⁻¹:=by group
private lemma QC (g0 ld w0 w2:F) :
 w2⁻¹*((ld⁻¹*g0)*w0⁻¹*(ld⁻¹*g0)⁻¹)=(ld⁻¹*(g0*w0*g0⁻¹)*ld*w2)⁻¹:=by group
private lemma mEs {T:Finset F} {α : Type} [Fintype α] [DecidableEq α]
 (A:Finset α) (q0 q2 qb : α) (F0 F' : ℕ) (hf:F0=Fintype.card α) (hF':F'+1=F0)
 (ht:q0∉A) (hu:q2∉A) (hs:qb∉A) (ho:q2≠q0)
 (w0 w1 w2 w3 wb wb' ld:F) (tail:List F)
 (hb:w3=ld⁻¹*w1*ld*w2)
 (ha : ∃ g1:F,w1=g1*w0*g1⁻¹)
 (p p':Prop) [Decidable p] [Decidable p'] (hi:p↔q0=qb)
 (hr:SP T wb' (F'-1-A.card-if p' then 0 else 1)
  ((if p' then [] else [w3⁻¹]) ++ tail))
 (hd:q2=qb→p'∧¬ p∧(∃ g2,wb=g2*w2*g2⁻¹)∧(∃ g3,wb'=g3*w3*g3⁻¹))
 (hg:q2≠qb→(p'↔p)∧iF T [w2]∧
  (p→∃ g1 g3,wb=g1*w0*g1⁻¹∧wb'=g3*w3*g3⁻¹)∧
  (¬ p→∃ c,wb'=c*wb*c⁻¹)) :
 SP T wb (F0-1-A.card-if p then 0 else 1)
  ((if p then [] else [w0⁻¹]) ++ tail):=by
 subst hf;obtain ⟨g0,hy⟩:=ha
 by_cases hw:q2=qb
 ·obtain ⟨hC,hE,⟨g2,hD⟩,⟨g3,hF⟩⟩:=hd hw
  simp only [if_pos hC,List.nil_append,Nat.sub_zero] at hr;simp only [if_neg hE,List.singleton_append]
  have hx:SP T w3 (Fintype.card α - 1-A.card-1) tail:=by
   have hh:=hr.of_conj_eq (w':=w3) ⟨g3⁻¹,by rw[hF];exact QD _ _⟩
   rwa [show F'-1-A.card=Fintype.card α - 1-A.card-1 by omega] at hh
  have hG:=((SP.singleton T w0⁻¹).conj (ld⁻¹*g0)).mul hx;rw[Nat.zero_add,List.singleton_append] at hG;exact hG.of_conj_eq (w':=wb) ⟨g2,by rw[hD,hb,hy];exact QA _ _ _ _ _⟩
 ·obtain ⟨hj,hn,hI,hA⟩:=hg hw
  rw[show (if p' then ([]:List F) else [w3⁻¹])=if p then [] else [w3⁻¹] by by_cases h:p <;> simp[h,hj]] at hr
  rw[show (if p' then (0 : ℕ) else 1)=if p then 0 else 1 by by_cases h:p <;> simp[h,hj]] at hr
  by_cases hp:p
  ·simp only [if_pos hp,List.nil_append,Nat.sub_zero] at hr ⊢
   have hl: A.card+2≤Fintype.card α:=(by have h1:=card_le_card (show insert q0 (insert q2 A)⊆univ from subset_univ _);rw[card_insert_of_notMem (by simp[ho.symm,ht]),card_insert_of_notMem hu,card_univ] at h1;exact h1);obtain ⟨g1,g3,hB,hF⟩:=hI hp;have hx:=(hr.of_conj_eq (w':=w3) ⟨g3⁻¹,by rw[hF];exact QD _ _⟩).mul (SP.fac_one (QN hn))
   rw[List.append_nil,show F'-1-A.card+1=Fintype.card α - 1-A.card by omega] at hx
   exact hx.of_conj_eq (w':=wb) ⟨g1*g0⁻¹*ld,by rw[hB,hb,hy];exact QB _ _ _ _ _⟩
  ·simp only [if_neg hp,List.singleton_append] at hr ⊢
   have he:qb≠q0:=fun h=>hp (hi.mpr h.symm)
   have hl: A.card+3≤Fintype.card α:=by
    have hk:({q0,q2,qb} : Finset α)⊆univ \ A:=by
     intro z hz;simp only [mem_sdiff,mem_univ,true_and]
     rcases mem_insert.mp hz with rfl | hz';exact ht
     rcases mem_insert.mp hz' with rfl | hz'';exact hu;exact (Finset.mem_singleton.mp hz'')▸hs
    have hH:=card_le_card hk;have hv:({q0,q2,qb} : Finset α).card=3:=(by rw[card_insert_of_notMem (by simp[ho.symm,he.symm]),card_insert_of_notMem (by simp[hw]),card_singleton]);rw[hv,card_sdiff_of_subset (subset_univ A),card_univ] at hH;omega
   have hm:SP T w3⁻¹ 1 [w0⁻¹]:=by
    have hx:=(SP.singleton T w0⁻¹).conj (ld⁻¹*g0);have h3:w2⁻¹*((ld⁻¹*g0)*w0⁻¹*(ld⁻¹*g0)⁻¹)=w3⁻¹:=(by rw[hb,hy];exact QC _ _ _ _);have hJ:=(SP.fac_one (QN hn)).mul hx;rwa [List.nil_append,Nat.add_zero,h3] at hJ
   have hq:=hr.subst_head hm
   rw[show F'-1-A.card-1+1=Fintype.card α - 1-A.card-1 by omega] at hq
   obtain ⟨c,hc⟩:=hA hp;exact hq.of_conj_eq (w':=wb) ⟨c⁻¹,by rw[hc];exact QD _ _⟩
lemma mEo (G:CMap) (A:Finset (O G.face)) (root d₁ : G.D)
 (h5:G.face.SameCycle d₁ root)
 (hP:G.face d₁≠G.rev d₁) (hW:G.face (G.rev d₁)≠d₁)
 (hF : ¬ (G.face d₁=d₁∧G.face (G.rev d₁)=G.rev d₁))
 (hI : ¬ ((G.rev.trans G.face) d₁=G.rev d₁∧(G.rev.trans G.face) (G.rev d₁)=d₁))
 (hB:mO G.face root∉A) (hS:mO G.face (G.rev d₁)∉A)
 (hD:OC G A root)
 (rev':Perm (DP G.rev d₁)) (face':Perm (DP G.rev d₁))
 (hl : ∀ x:DP G.rev d₁,(rev' x).1=G.rev x.1)
 (hb : ∀ x,rev' (rev' x)=x) (hh : ∀ x,rev' x≠x)
 (v2:Perm G.D)
 (ho:v2=swap (G.rev d₁) ((swap d₁ ((G.rev.trans G.face) d₁)*(G.rev.trans G.face)) (G.rev d₁))*(swap d₁ ((G.rev.trans G.face) d₁)*(G.rev.trans G.face)))
 (hU:v2 d₁=d₁) (hM:v2 (G.rev d₁)=G.rev d₁)
 (hg:rev'.trans face'=rF v2 hU hM)
 (out':DP G.rev d₁)
 (hc : ∀ x:DP G.rev d₁,SameCycle face' x out'↔G.face.SameCycle x.1 d₁∨G.face.SameCycle x.1 (G.rev d₁))
 (eQ:O G.face→O face')
 (hC : ∀ (u:G.D) (h:u≠d₁∧u≠G.rev d₁),eQ (mO G.face u)=mO face' ⟨u,h⟩)
 (hp : ∀ y:G.D,y=d₁∨y=G.rev d₁→eQ (mO G.face y)=mO face' out')
 (hd : ∀ a b:O G.face,a≠mO G.face d₁→a≠mO G.face (G.rev d₁)→eQ a=eQ b→a=b)
 (hj:Function.Surjective eQ)
 (A':Finset (O face')) (hn:A'=A.image eQ)
 (hm:mO face' out'∉A') :
 let G':CMap:={ D:=DP G.rev d₁,rev:=rev',face:=face',rev_invol:=hb,rev_ne:=hh }
 OC G' A' out':=by
 intro G';subst ho hn;have hE:mO G.face d₁=mO G.face root:=Zg h5
 have hA : ∀ z,(swap (G.rev d₁) ((swap d₁ ((G.rev.trans G.face) d₁)*(G.rev.trans G.face)) (G.rev d₁))*(swap d₁ ((G.rev.trans G.face) d₁)*(G.rev.trans G.face))).SameCycle z d₁∨
  (swap (G.rev d₁) ((swap d₁ ((G.rev.trans G.face) d₁)*(G.rev.trans G.face)) (G.rev d₁))*(swap d₁ ((G.rev.trans G.face) d₁)*(G.rev.trans G.face))).SameCycle z (G.rev d₁)→z=d₁∨z=G.rev d₁:=fun z hz=>by
  rcases hz with h1 | h2
  ·left;obtain ⟨k,hk⟩:=pNe _ h1.symm
   have hf : ∀ n : ℕ,((swap (G.rev d₁) ((swap d₁ ((G.rev.trans G.face) d₁)*(G.rev.trans G.face)) (G.rev d₁))*(swap d₁ ((G.rev.trans G.face) d₁)*(G.rev.trans G.face))) ^ n) d₁=d₁:=fun n=>by
    induction n with | zero=>rfl | succ n ih'=>rw[ZU,Zo,ih',hU]
   rw[← hk,hf]
  ·right;obtain ⟨k,hk⟩:=pNe _ h2.symm
   have hf : ∀ n : ℕ,((swap (G.rev d₁) ((swap d₁ ((G.rev.trans G.face) d₁)*(G.rev.trans G.face)) (G.rev d₁))*(swap d₁ ((G.rev.trans G.face) d₁)*(G.rev.trans G.face))) ^ n) (G.rev d₁)=G.rev d₁:=fun n=>by
    induction n with | zero=>rfl | succ n ih'=>rw[ZU,Zo,ih',hM]
   rw[← hk,hf]
 have hq : ∀ u:DP G.rev d₁,(u.1=G.face d₁∨u.1=G.face (G.rev d₁))→mO face' u=mO face' out':=fun u hu=>
  Zg ((hc u).mpr (hu.imp
   (fun h=>by rw[h];exact Zl ⟨(1 : ℤ),by simp⟩)
   (fun h=>by rw[h];exact Zl ⟨(1 : ℤ),by simp⟩)))
 have ht : ∀ a b:DP G.rev d₁,
  (swap (G.rev d₁) ((swap d₁ ((G.rev.trans G.face) d₁)*(G.rev.trans G.face)) (G.rev d₁))*(swap d₁ ((G.rev.trans G.face) d₁)*(G.rev.trans G.face))).SameCycle a.1 b.1→
  SameCycle (rev'.trans face') a b:=fun a b h=>by
  rw[hg];exact (qo _ hU hM a b).mpr h
 have hi : ∀ a:O G.face,a∉A→eQ a∉A.image eQ:=fun a ha h=>ha (by
  obtain ⟨c,hab,haa⟩:=mem_image.mp h
  rwa [← hd c a (fun he=>hB (hE▸he▸hab)) (fun he=>hS (he▸hab)) haa])
 have hG : ∀ a b:O G.face,OA G A a b→
  ReflTransGen (OA G' (A.image eQ)) (eQ a) (eQ b):=fun a b hadj=>by
  obtain ⟨h6,h9,x,y,hx,hy,hr⟩:=hadj;have hV:eQ a∉A.image eQ:=hi a h6;have hQ:eQ b∉A.image eQ:=hi b h9
  rcases hr with rfl | hsc
  ·by_cases h7:x≠d₁∧x≠G.rev d₁
   ·have hN:G.rev x≠d₁∧G.rev x≠G.rev d₁:=⟨fun h=>h7.2 (by rw[← h,G.rev_invol]),fun h=>h7.1 (G.rev.injective h)⟩;have hw:G'.rev ⟨x,h7⟩=⟨G.rev x,hN⟩:=Zx (hl ⟨x,h7⟩);exact Zb ⟨hV,hQ,⟨x,h7⟩,⟨G.rev x,hN⟩,(hC x h7).symm.trans (Zz eQ hx),(hC (G.rev x) hN).symm.trans (Zz eQ hy),Or.inl hw.symm⟩
   ·have hZ:x=d₁∨x=G.rev d₁:=by by_contra h;push Not at h;exact h7 h
    have hH:G.rev x=d₁∨G.rev x=G.rev d₁:=hZ.elim (fun h=>Or.inr (by rw[h])) (fun h=>Or.inl (by rw[h,G.rev_invol]));rw[← hx,← hy,hp x hZ,hp (G.rev x) hH]
  ·obtain ⟨u₁,u₂,hac,h0,hK⟩:=qh G.rev G.face G.rev_invol G.rev_ne d₁ hP hW hF hI hsc
   have hX:=hq u₁ hac;have hT:=hq u₂ h0
   by_cases hY:x≠d₁∧x≠G.rev d₁ <;> by_cases hN:y≠d₁∧y≠G.rev d₁
   ·rcases hK with hv | ⟨hx1,hy1⟩
    ·exact Zb ⟨hV,hQ,⟨x,hY⟩,⟨y,hN⟩,(hC x hY).symm.trans (Zz eQ hx),(hC y hN).symm.trans (Zz eQ hy),Or.inr (ht _ _ hv)⟩
    ·have s1:OA G' (A.image eQ) (eQ a) (mO face' out'):=by
      rcases hx1 with h1 | h2 | h3 | h4
      ·exact absurd h1 hY.1
      ·exact absurd h2 hY.2
      ·exact ⟨hV,hm,⟨x,hY⟩,u₁,(hC x hY).symm.trans (Zz eQ hx),hX,Or.inr (ht _ _ h3)⟩
      ·exact ⟨hV,hm,⟨x,hY⟩,u₂,(hC x hY).symm.trans (Zz eQ hx),hT,Or.inr (ht _ _ h4)⟩
     have s2:OA G' (A.image eQ) (mO face' out') (eQ b):=by
      rcases hy1 with h1 | h2 | h3 | h4
      ·exact absurd h1 hN.1
      ·exact absurd h2 hN.2
      ·exact ⟨hm,hQ,u₁,⟨y,hN⟩,hX,(hC y hN).symm.trans (Zz eQ hy),Or.inr (ht _ _ h3.symm)⟩
      ·exact ⟨hm,hQ,u₂,⟨y,hN⟩,hT,(hC y hN).symm.trans (Zz eQ hy),Or.inr (ht _ _ h4.symm)⟩
     exact (Zb s1).tail s2
   ·have hO:y=d₁∨y=G.rev d₁:=by by_contra h;push Not at h;exact hN h
    rw[← hy,hp y hO]
    rcases hK with hv | ⟨hx1,_⟩
    ·exfalso;rcases hA x (hO.elim (fun h=>Or.inl (h▸hv)) (fun h=>Or.inr (h▸hv))) with h1 | h2
     ·exact hY.1 h1
     ·exact hY.2 h2
    ·rcases hx1 with h1 | h2 | h3 | h4
     ·exact absurd h1 hY.1
     ·exact absurd h2 hY.2
     ·exact Zb ⟨hV,hm,⟨x,hY⟩,u₁,(hC x hY).symm.trans (Zz eQ hx),hX,Or.inr (ht _ _ h3)⟩
     ·exact Zb ⟨hV,hm,⟨x,hY⟩,u₂,(hC x hY).symm.trans (Zz eQ hx),hT,Or.inr (ht _ _ h4)⟩
   ·have hZ:x=d₁∨x=G.rev d₁:=by by_contra h;push Not at h;exact hY h
    rw[← hx,hp x hZ]
    rcases hK with hv | ⟨_,hy1⟩
    ·exfalso;rcases hA y (hZ.elim (fun h=>Or.inl (h▸hv.symm)) (fun h=>Or.inr (h▸hv.symm))) with h1 | h2
     ·exact hN.1 h1
     ·exact hN.2 h2
    ·rcases hy1 with h1 | h2 | h3 | h4
     ·exact absurd h1 hN.1
     ·exact absurd h2 hN.2
     ·exact Zb ⟨hm,hQ,u₁,⟨y,hN⟩,hX,(hC y hN).symm.trans (Zz eQ hy),Or.inr (ht _ _ h3.symm)⟩
     ·exact Zb ⟨hm,hQ,u₂,⟨y,hN⟩,hT,(hC y hN).symm.trans (Zz eQ hy),Or.inr (ht _ _ h4.symm)⟩
   ·have hZ:x=d₁∨x=G.rev d₁:=by by_contra h;push Not at h;exact hY h
    have hO:y=d₁∨y=G.rev d₁:=(by by_contra h;push Not at h;exact hN h);rw[← hx,← hy,hp x hZ,hp y hO]
 intro q' h8;obtain ⟨q0,rfl⟩:=hj q';have hR:q0∉A:=fun h=>h8 (mem_image.mpr ⟨q0,h,rfl⟩)
 have hJ : ∀ a b,ReflTransGen (OA G A) a b→
  ReflTransGen (OA G' (A.image eQ)) (eQ a) (eQ b):=fun a b h=>by
  induction h with | refl=>exact Z9 | tail _ hs ih'=>exact ih'.trans (hG _ _ hs)
 have hL:eQ (mO G.face root)=mO face' out':=(by rw[← hE];exact hp d₁ (Or.inl rfl));simpa[hL] using hJ _ _ (hD q0 hR)
private lemma sC4 {m : ℕ} (S:SDMap T L) (A:Finset (O S.face))
 (hm:nO S.face*(Fintype.card S.D+1)+Fintype.card S.D≤m)
 (hG:mO S.face S.root∉A) (hI:S.bdryF∉A) (hQ:OC S.toCMap A S.root)
 (hT:0 < nO S.face)
 (hp : ∀ d:S.D,S.face.SameCycle d S.root→S.face d≠S.rev d)
 (d₁ : S.D) (hbf:S.face.SameCycle d₁ S.root)
 (h8:mO S.face (S.rev d₁)∉A) (h0:mO S.face (S.rev d₁)≠mO S.face S.root)
 (hZ : ¬ S.face.SameCycle d₁ (S.rev d₁))
 (ih : ∀ y,y < m→∀ (S':SDMap T L) (A':Finset (O S'.face)),
  nO S'.face*(Fintype.card S'.D+1)+Fintype.card S'.D≤y→
  mO S'.face S'.root∉A'→S'.bdryF∉A'→OC S'.toCMap A' S'.root→
  ∃ (Ms:List (VCMap T L)),
   (∀ M'∈Ms,1≤M'.area)∧
   (Ms.map VCMap.area).sum=A'.card∧
   (Ms.map VCMap.perim).sum≤(fS S'.toCMap A').card∧
   SP T (fW S'.face S'.lbl S'.bdryF.out)
    (nO S'.face-1-A'.card-if mO S'.face S'.root=S'.bdryF then 0 else 1)
    ((if mO S'.face S'.root=S'.bdryF then [] else [(fW S'.face S'.lbl S'.root)⁻¹]) ++
     Ms.map VCMap.bdry)) :
 ∃ (Ms:List (VCMap T L)),
  (∀ M'∈Ms,1≤M'.area)∧
  (Ms.map VCMap.area).sum=A.card∧
  (Ms.map VCMap.perim).sum≤(fS S.toCMap A).card∧
  SP T (fW S.face S.lbl S.bdryF.out)
   (nO S.face-1-A.card-if mO S.face S.root=S.bdryF then 0 else 1)
   ((if mO S.face S.root=S.bdryF then [] else [(fW S.face S.lbl S.root)⁻¹]) ++
    Ms.map VCMap.bdry):=by
 classical
 by_cases hN:S.face d₁=d₁∧S.face (S.rev d₁)=S.rev d₁
 ·
  have hav : ∀ a b:S.D,(cS S.rev S.face).r a b→
   ((a=d₁∨a=S.rev d₁)↔(b=d₁∨b=S.rev d₁)):=fun a b hab=>by
   induction hab with
   | rel u v huv=>
    rcases huv with rfl | rfl
    ·constructor <;> rintro (h | h) <;> [exact Or.inr (h▸rfl);exact Or.inl (h▸S.rev_invol d₁);exact Or.inr (by rw[← h,S.rev_invol]);exact Or.inl (S.rev.injective h)]
    ·constructor
     ·rintro (rfl | rfl);exact Or.inl hN.1;exact Or.inr hN.2
     ·rintro (hv | hv)
      ·left;exact S.face.injective (hv.trans hN.1.symm)
      ·right;exact S.face.injective (hv.trans hN.2.symm)
   | refl _=>rfl | symm _ _ _ ih'=>exact ih'.symm | trans _ _ _ _ _ ih1 ih2=>exact ih1.trans ih2
  have haa : ∀ x:S.D,x=d₁∨x=S.rev d₁:=fun x=>
   (hav d₁ x (Zh (Fintype.card_le_one_iff.mp S.hconn.le (mC _ _ d₁) (mC _ _ x)))).mp (Or.inl rfl)
  have hax:nO S.face=2:=by
   have hM:mO S.face d₁≠mO S.face (S.rev d₁):=fun h=>hZ (Zh h)
   have hO:(univ:Finset (O S.face))={mO S.face d₁,mO S.face (S.rev d₁)}:=by
    ext z;simp only [mem_univ,mem_insert,ZQ,true_iff];obtain ⟨x,rfl⟩:=Zj z
    rcases haa x with rfl | rfl
    ·left;rfl
    ·right;rfl
   unfold nO;rw[← card_univ,hO,card_pair hM]
  have ha4:A=∅:=Finset.eq_empty_iff_forall_notMem.mpr fun z hz=>by
   obtain ⟨x,rfl⟩:=Zj z
   rcases haa x with rfl | rfl
   ·exact hG ((show mO S.face x=mO S.face S.root from Zg hbf)▸hz)
   ·exact h8 hz
  have hap:fL S.face d₁=[d₁]:=QH S.face [d₁] (by simp) (by simp) (by simp) (by simp[hN.1]);have har:fL S.face (S.rev d₁)=[S.rev d₁]:=QH S.face [S.rev d₁] (by simp) (by simp) (by simp) (by simp[hN.2]);have hD:fW S.face S.lbl (S.rev d₁)=(fW S.face S.lbl d₁)⁻¹:=by unfold fW;rw[hap,har];simp[S.lbl_rev d₁,mSil]
  by_cases hl:mO S.face S.root=S.bdryF
  ·have hE:iF T [fW S.face S.lbl (S.rev d₁)]:=
    (S.hrel (S.rev d₁) (fun h=>h0 (Zg h)) (fun h=>h0 (h.trans hl.symm))).2
   have hB:iF T [fW S.face S.lbl d₁]:=(by simpa[hD] using QN hE);refine ⟨[],by simp,by simp[ha4],by simp,?_⟩
   rw[hax,ha4,if_pos hl];obtain ⟨g,hg⟩:=fWc S.face S.lbl (hbf.trans (Zh (hl.trans (Zi S.bdryF).symm)))
   rw[show 2-1-(∅ : Finset (O S.face)).card-0=1 by simp,if_pos hl,List.nil_append,hg]
   exact SP.fac_one (QP hB g)
  ·have hL:S.bdryF=mO S.face (S.rev d₁):=by
    obtain ⟨x,hx⟩:=Zj S.bdryF;rw[← hx] at hl ⊢
    rcases haa x with rfl | rfl
    ·exact absurd (Zg hbf.symm) hl
    ·rfl
   refine ⟨[],by simp,by simp[ha4],by simp,?_⟩
   rw[hax,ha4,if_neg hl];obtain ⟨g1,hbd⟩:=fWc S.face S.lbl hbf.symm;obtain ⟨g2,hbg⟩:=fWc S.face S.lbl (Zh (hL.symm.trans (Zi S.bdryF).symm))
   simp only [show 2-1-(∅ : Finset (O S.face)).card-1=0 by simp,if_neg hl,List.map_nil,List.append_nil]
   refine (SP.singleton T (fW S.face S.lbl S.root)⁻¹).of_conj_eq ⟨g2*g1,?_⟩
   rw[hbg,hD,hbd];group
 ·
  have h5:S.face d₁≠S.rev d₁:=hp d₁ hbf;have hau:S.face (S.rev d₁)≠d₁:=fun h=>hZ (Zl ⟨(1 : ℤ),by simpa using h⟩)
  have hV : ¬ ((S.rev.trans S.face) d₁=S.rev d₁∧(S.rev.trans S.face) (S.rev d₁)=d₁):=
   fun ⟨h1,h2⟩=>hN ⟨by simpa[Zu,S.rev_invol] using h2,h1⟩
  obtain ⟨hat,h4,hF,hbl,hbb,hY,hf⟩:=
   mEd S.rev S.face S.rev_invol S.rev_ne hZ hN
  let hah:=S.rev.trans S.face;let v1:=swap d₁ (hah d₁)*hah;let v2:=swap (S.rev d₁) (v1 (S.rev d₁))*v1;let h6:=rR S.rev S.rev_invol d₁;let hS:=rF v2 hat h4;let hP:=h6.trans hS;have hj:h6.trans hP=hS:=by ext z;simp[hP,h6,Zu,q8]
  obtain ⟨hag,hal,hA,hu⟩:=
   QG S.rev S.face S.rev_invol S.rev_ne hZ hN hP hf
  let t₁:=(fL S.face d₁).tail;let t₂:=(fL S.face (S.rev d₁)).tail;let ham:DP S.rev d₁:=⟨(t₁ ++ t₂).head hag,hal _ (ZH hag)⟩
  have ha8:nC h6 hP=1:=
   le_antisymm (hY.trans S.hconn.le) (Fintype.card_pos_iff.mpr ⟨mC _ _ ham⟩)
  have hd : ∀ x:DP S.rev d₁,SameCycle hP x ham↔S.face.SameCycle x.1 d₁∨S.face.SameCycle x.1 (S.rev d₁):=fun x=>by
   constructor
   ·intro hx
    have hm:x.1∈t₁ ++ t₂:=by rw[← hA];exact Ke ((mFL hP ham x).mpr hx.symm)
    rcases List.mem_append.mp hm with h1 | h2
    ·exact Or.inl ((mFL S.face d₁ x.1).mp (by rw[QJ];exact Kf _ h1)).symm
    ·exact Or.inr ((mFL S.face (S.rev d₁) x.1).mp (by rw[QJ];exact Kf _ h2)).symm
   ·intro hx
    have hm:x.1∈t₁ ++ t₂:=List.mem_append.mpr (hx.imp
     (fun h=>(List.mem_cons.mp (by rw[← QJ];exact (mFL S.face d₁ x.1).mpr h.symm)).resolve_left x.2.1)
     (fun h=>(List.mem_cons.mp (by rw[← QJ];exact (mFL S.face (S.rev d₁) x.1).mpr h.symm)).resolve_left x.2.2))
    rw[← hA] at hm;obtain ⟨y,hy,hbi⟩:=List.mem_map.mp hm;exact ((mFL hP ham x).mp (Zx hbi▸hy)).symm
  let eQ:O S.face→O hP:=Quotient.lift (fun x=>
   if hx:x≠d₁∧x≠S.rev d₁ then mO hP ⟨x,hx⟩ else mO hP ham) fun a b hab=>by
   by_cases ha:a≠d₁∧a≠S.rev d₁
   ·by_cases hb:b≠d₁∧b≠S.rev d₁
    ·simp only [dif_pos ha,dif_pos hb]
     by_cases h1:S.face.SameCycle a d₁
     ·exact Zg (((hd ⟨a,ha⟩).mpr (Or.inl h1)).trans ((hd ⟨b,hb⟩).mpr (Or.inl (hab.symm.trans h1))).symm)
     ·by_cases h2:S.face.SameCycle a (S.rev d₁)
      ·exact Zg (((hd ⟨a,ha⟩).mpr (Or.inr h2)).trans ((hd ⟨b,hb⟩).mpr (Or.inr (hab.symm.trans h2))).symm)
      ·have ha0:b∈(fL hP ⟨a,ha⟩).map Subtype.val:=by rw[hu ⟨a,ha⟩ h1 h2];exact (mFL S.face a b).mpr hab
       obtain ⟨y,hy,hbk⟩:=List.mem_map.mp ha0;exact Zg ((mFL hP ⟨a,ha⟩ ⟨b,hb⟩).mp ((Zx hbk:y=⟨b,hb⟩)▸hy))
    ·simp only [dif_pos ha,dif_neg hb]
     have h1:S.face.SameCycle a d₁∨S.face.SameCycle a (S.rev d₁):=by
      by_cases h:b=d₁;exact Or.inl (h▸hab)
      ·have h':b=S.rev d₁:=by by_contra hn;exact hb ⟨h,hn⟩
       exact Or.inr (h'▸hab)
     exact Zg ((hd ⟨a,ha⟩).mpr h1)
   ·by_cases hb:b≠d₁∧b≠S.rev d₁
    ·simp only [dif_neg ha,dif_pos hb]
     have h1:S.face.SameCycle b d₁∨S.face.SameCycle b (S.rev d₁):=by
      by_cases h:a=d₁;exact Or.inl (h▸hab.symm)
      ·have h':a=S.rev d₁:=by by_contra hn;exact ha ⟨h,hn⟩
       exact Or.inr (h'▸hab.symm)
     exact Zg ((hd ⟨b,hb⟩).mpr h1).symm
    ·simp only [dif_neg ha,dif_neg hb]
  have hR:mO S.face d₁=mO S.face S.root:=Zg hbf;let A':Finset (O hP):=A.image eQ
  have hc : ∀ a b:O S.face,a≠mO S.face d₁→a≠mO S.face (S.rev d₁)→
   eQ a=eQ b→a=b:=fun a b hbj hbh heq=>
   Quotient.inductionOn₂ a b (fun x y hx1 hx2 hxy=>by
    have hbc:x≠d₁∧x≠S.rev d₁:=⟨fun h=>hx1 (Zz (mO S.face) h),fun h=>hx2 (Zz (mO S.face) h)⟩;have h1 : ¬ S.face.SameCycle x d₁:=fun h=>hx1 (Zg h);have h2 : ¬ S.face.SameCycle x (S.rev d₁):=fun h=>hx2 (Zg h)
    by_cases haw:y≠d₁∧y≠S.rev d₁
    ·simp only [eQ,Quotient.lift_mk,dif_pos hbc,dif_pos haw] at hxy;have ha9:y∈fL S.face x:=(by rw[← hu ⟨x,hbc⟩ h1 h2];exact Ke ((mFL hP ⟨x,hbc⟩ ⟨y,haw⟩).mpr (Zh hxy)));exact Zg ((mFL S.face x y).mp ha9)
    ·simp only [eQ,Quotient.lift_mk,dif_pos hbc,dif_neg haw] at hxy
     have ha6:S.face.SameCycle x d₁∨S.face.SameCycle x (S.rev d₁):=(hd ⟨x,hbc⟩).mp (Zh hxy)
     exact ha6.elim (fun hh=>absurd hh h1) (fun hh=>absurd hh h2)) hbj hbh heq
  have hk:Function.Surjective eQ:=fun q'=>Quotient.inductionOn q' fun x=>
   ⟨mO S.face x.1,dif_pos x.2⟩
  have ht : ∀ x:DP S.rev d₁,mO hP x∈A'↔mO S.face x.1∈A:=fun x=>by
   constructor
   ·intro hx;rcases mem_image.mp hx with ⟨a,hay,hae⟩
    have hbj:a≠mO S.face d₁:=fun h=>hG (hR▸h▸hay);have hbh:a≠mO S.face (S.rev d₁):=fun h=>h8 (h▸hay)
    have:eQ (mO S.face x.1)=mO hP x:=dif_pos x.2
    rwa [← hc a (mO S.face x.1) hbj hbh (hae.trans this.symm)]
   ·intro hx;exact mem_image.mpr ⟨mO S.face x.1,hx,dif_pos x.2⟩
  have ho:A'.card=A.card:=card_image_of_injOn fun a ha b hb hab=>
   hc a b (fun h=>hG (hR▸h▸ha)) (fun h=>h8 (h▸ha)) hab
  let S':SDMap T L:=
   { D:=DP S.rev d₁,rev:=h6,face:=hP,
     rev_invol:=q8 S.rev S.rev_invol d₁,
     rev_ne:=Qe S.rev S.rev_invol S.rev_ne d₁,
     lbl:=fun x=>S.lbl x.1,lbl_rev:=fun x=>S.lbl_rev x.1,
     root:=ham,bdryF:=eQ S.bdryF,
     hconn:=ha8,
     hgenus:=by rw[hj];have hg:=S.hgenus;obtain ⟨E0,hE0⟩:=eCi S.rev S.rev_invol S.rev_ne;change nO S.face+nO hah=Fintype.card S.D / 2+2 at hg;change Fintype.card (DP S.rev d₁)+2=Fintype.card S.D at hF;change nO hS=nO hah at hbl;change nO hP+1=nO S.face at hbb;omega
     hrel:=fun x hx hnb=>by
      have ha6:=mt (hd x).mpr hx;push Not at ha6;have h9:=hu x ha6.1 ha6.2;have han:fN hP x=fN S.face x.1:=(by rw[← fLl hP x,← fLl S.face x.1,← h9,ZV]);have hw:fW hP (fun z=>S.lbl z.1) x=fW S.face S.lbl x.1:=(by unfold fW;rw[← h9,Ka];rfl);rw[han,hw];exact S.hrel x.1 (fun h=>ha6.1 (h.trans hbf.symm)) (fun h=>hnb (by have h':mO hP x=eQ (mO S.face x.1):=(show eQ (mO S.face x.1)=mO hP x from dif_pos x.2).symm;rw[h',h])) }
  have hi:(fS S'.toCMap A').card=(fS S.toCMap A).card:=
   card_bij (fun x _=>x.1)
    (fun x hx=>by
     obtain ⟨_,h1,h2⟩:=mem_filter.mp hx;have ha7:mO S.face x.1∉A:=fun h=>h1 ((ht x).mpr h);have ha3:mO S.face (h6 x).1∈A:=(ht (h6 x)).mp h2
     exact mem_filter.mpr ⟨mem_univ x.1,ha7,ha3⟩)
    (fun _ _ _ _ h=>Zx h)
    (fun x hx=>by
     obtain ⟨_,h1,h2⟩:=mem_filter.mp hx;have hac:x≠d₁:=fun h=>h8 (by rwa [h] at h2);have had:x≠S.rev d₁:=fun h=>hG (by rw[h,S.rev_invol] at h2;rwa [← hR]);let xS:DP S.rev d₁:=⟨x,hac,had⟩;have ha7:mO hP xS∉A':=fun h=>h1 ((ht xS).mp h);have ha3:mO hP (h6 xS)∈A':=(ht (h6 xS)).mpr h2
     exact ⟨xS,mem_filter.mpr ⟨mem_univ xS,ha7,ha3⟩,rfl⟩)
  have hs:mO hP ham∉A':=fun h=>by
   have hh:=(ht ham).mp h
   rcases (hd ham).mp (Zm _ _) with h1 | h2
   ·exact hG (hR▸(show mO S.face ham.1=mO S.face d₁ from Zg h1)▸hh)
   ·exact h8 ((show mO S.face ham.1=mO S.face (S.rev d₁) from Zg h2)▸hh)
  have hq:eQ S.bdryF∉A':=fun h=>hI (by
   obtain ⟨a,hay,hae⟩:=mem_image.mp h;have hbj:a≠mO S.face d₁:=fun he=>hG (hR▸he▸hay);have hbh:a≠mO S.face (S.rev d₁):=fun he=>h8 (he▸hay)
   rwa [← hc a S.bdryF hbj hbh hae])
  have hJ:OC S'.toCMap A' ham:=
   mEo S.toCMap A S.root d₁ hbf h5 hau hN hV hG h8 hQ
    h6 hP (fun _=>rfl) (q8 S.rev S.rev_invol d₁) (Qe S.rev S.rev_invol S.rev_ne d₁)
    v2 rfl hat h4 hj ham hd eQ (fun _ h=>dif_pos h)
    (fun y hy=>by
     change (if h:y≠d₁∧y≠S.rev d₁ then mO hP ⟨y,h⟩ else mO hP ham)=mO hP ham
     exact dif_neg (fun hh=>hy.elim (fun h=>hh.1 h) (fun h=>hh.2 h)))
    hc hk A' rfl hs
  have hH:nO S'.face < nO S.face:=(by have h1:nO hP+1=nO S.face:=hbb;change nO hP < nO S.face;omega);have hC:Fintype.card S'.D≤Fintype.card S.D:=(by have h1:Fintype.card (DP S.rev d₁)+2=Fintype.card S.D:=hF;change Fintype.card (DP S.rev d₁)≤Fintype.card S.D;omega);have hbm:nO S'.face*(Fintype.card S'.D+1)+Fintype.card S'.D < m:=lt_of_lt_of_le (Qz hT (Or.inl ⟨hH,hC⟩)) hm;obtain ⟨Ms,haj,haq,has,h3⟩:=ih _ hbm S' A' le_rfl hs hq hJ;refine ⟨Ms,haj,by rwa [ho] at haq,by rwa [hi] at has,?_⟩
  have haf:=fWh S.face S.lbl d₁
  have hai:fW S.face S.lbl (S.rev d₁)=(FreeGroup.mk [S.lbl d₁])⁻¹*FreeGroup.mk (t₂.map S.lbl):=by
   have:=fWh S.face S.lbl (S.rev d₁)
   rwa [S.lbl_rev d₁,mSil] at this
  have haz:fW hP S'.lbl ham=FreeGroup.mk (t₁.map S.lbl)*FreeGroup.mk (t₂.map S.lbl):=by
   unfold fW;have ha5:(fL hP ham).map (fun x=>S.lbl x.1)=(t₁ ++ t₂).map S.lbl:=(by rw[← hA,Ka];rfl);rw[ha5,ZZ,fGma]
  have hK:fW hP S'.lbl ham=(FreeGroup.mk [S.lbl d₁])⁻¹*fW S.face S.lbl d₁ *
   FreeGroup.mk [S.lbl d₁]*fW S.face S.lbl (S.rev d₁):=by
   rw[haf,hai,haz];exact QE _ _ _
  rw[ho] at h3;refine mEs A (mO S.face S.root) (mO S.face (S.rev d₁)) S.bdryF
   (nO S.face) (nO S'.face) rfl hbb hG h8 hI h0
   (fW S.face S.lbl S.root) (fW S.face S.lbl d₁) (fW S.face S.lbl (S.rev d₁))
   (fW hP S'.lbl ham) (fW S.face S.lbl S.bdryF.out) (fW S'.face S'.lbl S'.bdryF.out)
   (FreeGroup.mk [S.lbl d₁]) (Ms.map VCMap.bdry) hK
   (fWc S.face S.lbl hbf.symm)
   (mO S.face S.root=S.bdryF) (mO hP ham=S'.bdryF) Iff.rfl h3 ?_ ?_
  ·intro hak
   have h7:mO hP ham=S'.bdryF:=by change mO hP ham=eQ S.bdryF;rw[← hak];exact (show eQ (mO S.face (S.rev d₁))=mO hP ham from dif_neg (fun hh=>hh.2 rfl)).symm
   exact ⟨h7,fun h=>h0 (hak.trans h.symm),
    fWc S.face S.lbl (Zh (hak.trans (Zi S.bdryF).symm)),
    fWc hP S'.lbl (Zh (h7.trans (Zi S'.bdryF).symm))⟩
  ·intro hak
   have hr:mO hP ham=S'.bdryF↔mO S.face S.root=S.bdryF:=by
    constructor <;> intro h
    ·obtain ⟨x,hx⟩:=Zj S.bdryF;change mO hP ham=eQ S.bdryF at h;rw[← hx] at h ⊢
     by_cases hbe:x≠d₁∧x≠S.rev d₁
     ·simp only [eQ,Quotient.lift_mk,dif_pos hbe] at h
      rcases (hd ⟨x,hbe⟩).mp (Zh h.symm) with h1 | h2
      ·exact Zg (hbf.symm.trans h1.symm)
      ·exact absurd ((Zg h2.symm).trans hx) hak
     ·rcases (by tauto : x=d₁∨x=S.rev d₁) with rfl | rfl
      ·exact Zg hbf.symm
      ·exact absurd hx hak
    ·change mO hP ham=eQ S.bdryF;rw[← h,← hR]
     change mO hP ham=(if h:d₁≠d₁∧d₁≠S.rev d₁ then mO hP ⟨d₁,h⟩ else mO hP ham)
     split_ifs with hh;exact absurd rfl hh.1;rfl
   have hX:iF T [fW S.face S.lbl (S.rev d₁)]:=
    (S.hrel (S.rev d₁) (fun h=>h0 (Zg h)) hak).2
   refine ⟨hr,hX,fun hbr=>?_,fun hbr=>?_⟩
   ·obtain ⟨g1,hbd⟩:=fWc S.face S.lbl (Zh (hbr.trans (Zi S.bdryF).symm));obtain ⟨g3,hba⟩:=fWc hP S'.lbl (Zh ((hr.mpr hbr).trans (Zi S'.bdryF).symm));exact ⟨g1,g3,hbd,hba⟩
   ·have hW:S.face.SameCycle S'.bdryF.out.1 S.bdryF.out:=by
     have ha7:eQ (mO S.face S'.bdryF.out.1)=eQ S.bdryF:=(by change (if h:S'.bdryF.out.1≠d₁∧S'.bdryF.out.1≠S.rev d₁ then mO hP ⟨S'.bdryF.out.1,h⟩ else mO hP ham)=S'.bdryF;exact (dif_pos S'.bdryF.out.2).trans (Zi S'.bdryF));exact Zh ((hc S.bdryF _ (fun h=>hbr (hR.symm.trans h.symm)) (Ne.symm hak) ha7.symm).symm.trans (Zi S.bdryF).symm)
    have hao : ¬ S.face.SameCycle S'.bdryF.out.1 d₁∧¬ S.face.SameCycle S'.bdryF.out.1 (S.rev d₁):=
     ⟨fun h=>hbr (hR.symm.trans ((Zg h.symm).trans ((Zg hW).trans (Zi S.bdryF)))),
      fun h=>hak ((Zg h.symm).trans ((Zg hW).trans (Zi S.bdryF)))⟩
    have h9:=hu S'.bdryF.out hao.1 hao.2;have hU:fW hP S'.lbl S'.bdryF.out=fW S.face S.lbl S'.bdryF.out.1:=(by unfold fW;rw[← h9,Ka];rfl);obtain ⟨g,hg⟩:=fWc S.face S.lbl hW;exact ⟨g⁻¹,by rw[hU,hg];exact QD _ _⟩
private lemma swt {α : Type*} [DecidableEq α] (r f : Equiv.Perm α) (a b : α) :
 r.trans (Equiv.swap a b * f)=Equiv.swap a b * (r.trans f):=by ext z;rfl
private lemma sC5 {m : ℕ} (S:SDMap T L) (A:Finset (O S.face))
 (hm:nO S.face*(Fintype.card S.D+1)+Fintype.card S.D≤m)
 (hcq:mO S.face S.root∉A) (hbe:S.bdryF∉A) (hdu:OC S.toCMap A S.root)
 (hda:0 < nO S.face)
 (d₁ d₂ : S.D) (hjg:S.face.SameCycle d₁ S.root)
 (hf1:mO S.face d₂∉A) (hew:mO S.face d₂≠mO S.face S.root)
 (hef : ¬ S.face.SameCycle d₁ d₂)
 (hsc_v:SameCycle (S.rev.trans S.face) d₁ d₂)
 (ih : ∀ y,y < m→∀ (S':SDMap T L) (A':Finset (O S'.face)),
  nO S'.face*(Fintype.card S'.D+1)+Fintype.card S'.D≤y→
  mO S'.face S'.root∉A'→S'.bdryF∉A'→OC S'.toCMap A' S'.root→
  ∃ (Ms:List (VCMap T L)),
   (∀ M'∈Ms,1≤M'.area)∧
   (Ms.map VCMap.area).sum=A'.card∧
   (Ms.map VCMap.perim).sum≤(fS S'.toCMap A').card∧
   SP T (fW S'.face S'.lbl S'.bdryF.out)
    (nO S'.face-1-A'.card-if mO S'.face S'.root=S'.bdryF then 0 else 1)
    ((if mO S'.face S'.root=S'.bdryF then [] else [(fW S'.face S'.lbl S'.root)⁻¹]) ++
     Ms.map VCMap.bdry)) :
 ∃ (Ms:List (VCMap T L)),
  (∀ M'∈Ms,1≤M'.area)∧
  (Ms.map VCMap.area).sum=A.card∧
  (Ms.map VCMap.perim).sum≤(fS S.toCMap A).card∧
  SP T (fW S.face S.lbl S.bdryF.out)
   (nO S.face-1-A.card-if mO S.face S.root=S.bdryF then 0 else 1)
   ((if mO S.face S.root=S.bdryF then [] else [(fW S.face S.lbl S.root)⁻¹]) ++
    Ms.map VCMap.bdry):=by
 classical
 let x₁:=S.face.symm d₁;let x₂:=S.face.symm d₂;have hfv:S.face x₁=d₁:=Zv _ _;have hf8:S.face x₂=d₂:=Zv _ _
 have haz : ¬ S.face.SameCycle x₁ x₂:=fun h=>hef (by
  have h1:S.face.SameCycle d₁ x₁:=Zl ⟨(1 : ℤ),by simpa using hfv⟩;have h2:S.face.SameCycle x₂ d₂:=⟨(1 : ℤ),by simpa using hf8⟩
  exact (h1.trans h).trans h2)
 obtain ⟨hi0,hjd,hed,hej,hag⟩:=
  QM S.rev S.face S.rev_invol S.rev_ne haz (by rwa [hfv,hf8])
 let hel:=swap d₁ d₂*S.face;have hI:hel=swap (S.face x₁) (S.face x₂)*S.face:=(by rw[hfv,hf8]);rw[← hI] at hi0 hjd hed hej hag;rw[hfv,hf8] at hej
 have his:nC S.rev hel=1:=
  le_antisymm (hed.trans S.hconn.le) (Fintype.card_pos_iff.mpr ⟨mC _ _ d₁⟩)
 have hM : ∀ x:S.D,SameCycle hel x d₁↔S.face.SameCycle x d₁∨S.face.SameCycle x d₂:=fun x=>by
  constructor
  ·intro hx
   have hia:x∈fL hel d₁:=(mFL hel d₁ x).mpr hx.symm;rw[hej] at hia;exact (List.mem_append.mp hia).imp
    (fun h=>((mFL S.face d₁ x).mp h).symm)
    (fun h=>((mFL S.face d₂ x).mp h).symm)
  ·intro hx
   have hia:x∈fL hel d₁:=by
    rw[hej];exact List.mem_append.mpr (hx.imp
     (fun h=>(mFL S.face d₁ x).mpr h.symm)
     (fun h=>(mFL S.face d₂ x).mpr h.symm))
   exact ((mFL hel d₁ x).mp hia).symm
 let eQ:O S.face→O hel:=Quotient.lift (fun x=>mO hel x) fun a b hab=>by
  by_cases ha:S.face.SameCycle a d₁
  ·exact Zg (((hM a).mpr (Or.inl ha)).trans ((hM b).mpr (Or.inl (hab.symm.trans ha))).symm)
  ·by_cases hji:S.face.SameCycle a d₂
   ·exact Zg (((hM a).mpr (Or.inr hji)).trans ((hM b).mpr (Or.inr (hab.symm.trans hji))).symm)
   ·have hgv : ¬ S.face.SameCycle a x₁:=fun h=>ha (h.trans ⟨(1 : ℤ),by simpa using hfv⟩);have hgu : ¬ S.face.SameCycle a x₂:=fun h=>hji (h.trans ⟨(1 : ℤ),by simpa using hf8⟩);have hie:b∈fL hel a:=(by rw[hag a hgv hgu];exact (mFL S.face a b).mpr hab);exact Zg ((mFL hel a b).mp hie)
 have hX:Function.Surjective eQ:=fun q'=>Quotient.inductionOn q' fun x=>⟨mO S.face x,rfl⟩
 have hB : ∀ a b:O S.face,a≠mO S.face d₁→a≠mO S.face d₂→
  eQ a=eQ b→a=b:=fun a b hjk hji heq=>
  Quotient.inductionOn₂ a b (fun x y hx1 hx2 hxy=>by
   have he2 : ¬ S.face.SameCycle x d₁:=fun h=>hx1 (Zg h);have hhd : ¬ S.face.SameCycle x d₂:=fun h=>hx2 (Zg h);have hfe : ¬ S.face.SameCycle x x₁:=fun h=>he2 (h.trans ⟨(1 : ℤ),by simpa using hfv⟩);have hfa : ¬ S.face.SameCycle x x₂:=fun h=>hhd (h.trans ⟨(1 : ℤ),by simpa using hf8⟩);have hjc:y∈fL S.face x:=by rw[← hag x hfe hfa];exact (mFL hel x y).mpr (Zh hxy)
   exact Zg ((mFL S.face x y).mp hjc)) hjk hji heq
 let A':Finset (O hel):=A.image eQ;have hd7:mO S.face d₁=mO S.face S.root:=Zg hjg
 have haw : ∀ x:S.D,mO hel x∈A'↔mO S.face x∈A:=fun x=>by
  constructor
  ·intro hx
   rcases mem_image.mp hx with ⟨a,hib,haeq⟩
   have hjk:a≠mO S.face d₁:=fun h=>hcq (hd7▸h▸hib);have hji:a≠mO S.face d₂:=fun h=>hf1 (h▸hib);rwa [← hB a (mO S.face x) hjk hji haeq]
  ·intro hx;exact mem_image.mpr ⟨mO S.face x,hx,rfl⟩
 have hV:A'.card=A.card:=card_image_of_injOn fun a ha b hb hab=>by have hjk:a≠mO S.face d₁:=fun h=>hcq (hd7▸h▸ha);have hji:a≠mO S.face d₂:=fun h=>hf1 (h▸ha);exact hB a b hjk hji hab
 let S':SDMap T L:=
  { D:=S.D,rev:=S.rev,face:=hel,rev_invol:=S.rev_invol,rev_ne:=S.rev_ne,
    lbl:=S.lbl,lbl_rev:=S.lbl_rev,root:=d₁,bdryF:=eQ S.bdryF,
    hconn:=his,hgenus:=by have:=S.hgenus;change nO hel+nO (S.rev.trans hel)=Fintype.card S.D / 2+2;omega,
    hrel:=fun x hx hh4=>by
     have he2 : ¬ S.face.SameCycle x d₁:=fun h=>hx ((hM x).mpr (Or.inl h));have hhd : ¬ S.face.SameCycle x d₂:=fun h=>hx ((hM x).mpr (Or.inr h));have hfe : ¬ S.face.SameCycle x x₁:=fun h=>he2 (h.trans ⟨(1 : ℤ),by simpa using hfv⟩);have hfa : ¬ S.face.SameCycle x x₂:=fun h=>hhd (h.trans ⟨(1 : ℤ),by simpa using hf8⟩);have hez:=hag x hfe hfa;have hgh:fN hel x=fN S.face x:=(by have:=Zz List.length hez;simpa[fLl] using this);have hi8:fW hel S.lbl x=fW S.face S.lbl x:=(by unfold fW;rw[hez]);rw[hgh,hi8];exact S.hrel x (fun h=>he2 (h.trans hjg.symm)) (fun h=>hh4 (by change eQ (mO S.face x)=eQ S.bdryF;rw[h])) }
 have hJ:(fS S'.toCMap A').card=(fS S.toCMap A).card:=(by congr 1;ext x;simp only [fS,mem_filter,mem_univ,true_and];exact and_congr (not_congr (haw x)) (haw (S.rev x)));have haq:mO hel d₁∉A':=fun h=>hcq (hd7▸(haw d₁).mp h)
 have ha3:eQ S.bdryF∉A':=fun h=>hbe (by
  obtain ⟨x,hx⟩:=Zj S.bdryF;rw[← hx] at h ⊢
  exact (haw x).mp h)
 have hcs:OC S'.toCMap A' d₁:=by
  have heg : ∀ a b:O S.face,OA S.toCMap A a b→
   ReflTransGen (OA S'.toCMap A') (eQ a) (eQ b):=fun a b ⟨hib,hi3,u₁,u₂,hhx,hhl,hr⟩=>by
   have he5:eQ a∉A':=fun h=>hib (by obtain ⟨x,rfl⟩:=Zj a;exact (haw x).mp h);have he8:eQ b∉A':=fun h=>hi3 (by obtain ⟨x,rfl⟩:=Zj b;exact (haw x).mp h);have hf9:mO hel u₁=eQ a:=(by rw[← hhx];rfl);have hgd:mO hel u₂=eQ b:=by rw[← hhl];rfl
   rcases hr with rfl | hjf
   ·exact Zb ⟨he5,he8,u₁,S.rev u₁,hf9,hgd,Or.inl rfl⟩
   ·have he4:S.rev.trans hel=swap d₁ d₂*(S.rev.trans S.face):=swt S.rev S.face d₁ d₂
    rcases qp (S.rev.trans S.face) d₁ d₂ hjf with h1 | ⟨hu1h,hu2h⟩
    ·exact Zb ⟨he5,he8,u₁,u₂,hf9,hgd,Or.inr (by rwa [he4])⟩
    ·have hek:mO hel d₂=mO hel d₁:=Zg ((hM d₂).mpr (Or.inr (Zm _ _)))
     have hh8:OA S'.toCMap A' (eQ a) (mO hel d₁):=by
      rcases hu1h with h' | h'
      ·exact ⟨he5,haq,u₁,d₁,hf9,rfl,Or.inr (by rwa [he4])⟩
      ·exact ⟨he5,haq,u₁,d₂,hf9,hek,Or.inr (by rwa [he4])⟩
     have hjo:OA S'.toCMap A' (mO hel d₁) (eQ b):=by
      rcases hu2h with h' | h'
      ·exact ⟨haq,he8,d₁,u₂,rfl,hgd,Or.inr (by rw[he4];exact h'.symm)⟩
      ·exact ⟨haq,he8,d₂,u₂,hek,hgd,Or.inr (by rw[he4];exact h'.symm)⟩
     exact (Zb hh8).tail hjo
  intro q' hiu;obtain ⟨q0,rfl⟩:=hX q';have hg0:q0∉A:=fun h=>hiu (mem_image.mpr ⟨q0,h,rfl⟩)
  have hdy : ∀ a b,ReflTransGen (OA S.toCMap A) a b→
   ReflTransGen (OA S'.toCMap A') (eQ a) (eQ b):=fun a b h=>by
   induction h with | refl=>exact Z9 | tail _ hs ih'=>exact ih'.trans (heg _ _ hs)
  have hfk:eQ (mO S.face S.root)=mO hel d₁:=(by rw[← hd7];rfl);simpa[hfk] using hdy _ _ (hdu q0 hg0)
 obtain ⟨Ms,he3,he7,hgl,hgo⟩:=ih _ (lt_of_lt_of_le (Qz hda (Or.inl ⟨by change nO hel < nO S.face;omega,le_rfl⟩)) hm) S' A' le_rfl haq ha3 hcs;refine ⟨Ms,he3,by rwa [hV] at he7,by rwa [hJ] at hgl,?_⟩
 have hi4:fW hel S.lbl d₁=fW S.face S.lbl d₁*fW S.face S.lbl d₂:=(by unfold fW;rw[hej,ZZ,fGma]);rw[hV] at hgo;refine mEs A (mO S.face S.root) (mO S.face d₂) S.bdryF
  (nO S.face) (nO S'.face) rfl hjd hcq hf1 hbe hew
  (fW S.face S.lbl S.root) (fW S.face S.lbl d₁) (fW S.face S.lbl d₂)
  (fW hel S.lbl d₁) (fW S.face S.lbl S.bdryF.out) (fW S'.face S'.lbl S'.bdryF.out)
  1 (Ms.map VCMap.bdry) (by rw[hi4];simp)
  (fWc S.face S.lbl hjg.symm)
  (mO S.face S.root=S.bdryF) (mO hel d₁=S'.bdryF) Iff.rfl hgo ?_ ?_
 ·intro hfp
  have hgr:mO hel d₁=S'.bdryF:=by change mO hel d₁=eQ S.bdryF;rw[← hfp];exact Zg ((hM d₂).mpr (Or.inr (Zm _ _))).symm
  exact ⟨hgr,fun h=>hew (hfp.trans h.symm),
   fWc S.face S.lbl (Zh (hfp.trans (Zi S.bdryF).symm)),
   fWc hel S.lbl (Zh (hgr.trans (Zi S'.bdryF).symm))⟩
 ·intro hfp
  have ha4:mO hel d₁=S'.bdryF↔mO S.face S.root=S.bdryF:=by
   constructor <;> intro h
   ·obtain ⟨x,hx⟩:=Zj S.bdryF
    change mO hel d₁=eQ S.bdryF at h;rw[← hx] at h ⊢
    rcases (hM x).mp (Zh h).symm with h1 | h2
    ·exact Zg (hjg.symm.trans h1.symm)
    ·exact absurd ((Zg h2.symm).trans hx) hfp
   ·change mO hel d₁=eQ S.bdryF;rw[← h,← hd7];rfl
  have hdj:iF T [fW S.face S.lbl d₂]:=
   (S.hrel d₂ (fun h=>hew (Zg h)) hfp).2
  refine ⟨ha4,hdj,fun hh6=>?_,fun hh6=>?_⟩
  ·obtain ⟨g1,hje⟩:=fWc S.face S.lbl (Zh (hh6.trans (Zi S.bdryF).symm));obtain ⟨g3,hho⟩:=fWc hel S.lbl (Zh ((ha4.mpr hh6).trans (Zi S'.bdryF).symm));exact ⟨g1,g3,hje,hho⟩
  ·have hec:S.face.SameCycle S'.bdryF.out S.bdryF.out:=by
    have h1:eQ (mO S.face S'.bdryF.out)=eQ S.bdryF:=Zi S'.bdryF;have hf5:S.bdryF≠mO S.face d₁:=fun h=>hh6 (hd7.symm.trans h.symm);have hgk:S.bdryF≠mO S.face d₂:=hfp.symm;exact Zh ((hB S.bdryF (mO S.face S'.bdryF.out) hf5 hgk h1.symm).symm.trans (Zi S.bdryF).symm)
   have he2 : ¬ S.face.SameCycle S'.bdryF.out d₁:=fun h=>hh6 (hd7.symm.trans ((Zg h.symm).trans ((Zg hec).trans (Zi S.bdryF))));have hhd : ¬ S.face.SameCycle S'.bdryF.out d₂:=fun h=>hfp ((Zg h.symm).trans ((Zg hec).trans (Zi S.bdryF)));have hfe : ¬ S.face.SameCycle S'.bdryF.out x₁:=fun h=>he2 (h.trans ⟨(1 : ℤ),by simpa using hfv⟩);have hfa : ¬ S.face.SameCycle S'.bdryF.out x₂:=fun h=>hhd (h.trans ⟨(1 : ℤ),by simpa using hf8⟩);have hez:=hag S'.bdryF.out hfe hfa;obtain ⟨g,hg⟩:=fWc S.face S.lbl hec
   exact ⟨g⁻¹,by rw[show fW hel S.lbl S'.bdryF.out=fW S.face S.lbl S'.bdryF.out by unfold fW;rw[hez],hg];exact QD _ _⟩
lemma subdiagram_decomp_gen :
 ∀ (m : ℕ) (S:SDMap T L) (A:Finset (O S.face)),
  nO S.face*(Fintype.card S.D+1)+Fintype.card S.D≤m→
  mO S.face S.root∉A→
  S.bdryF∉A→
  OC S.toCMap A S.root→
  ∃ (Ms:List (VCMap T L)),
   (∀ M'∈Ms,1≤M'.area)∧
   (Ms.map VCMap.area).sum=A.card∧
   (Ms.map VCMap.perim).sum≤(fS S.toCMap A).card∧
   SP T (fW S.face S.lbl S.bdryF.out)
    (nO S.face-1-A.card-if mO S.face S.root=S.bdryF then 0 else 1)
    ((if mO S.face S.root=S.bdryF then [] else [(fW S.face S.lbl S.root)⁻¹]) ++
     Ms.map VCMap.bdry):=by
 classical
 intro m;induction m using Nat.strong_induction_on with
 | h m ih=>
  intro S A hm hcq hbe hdu;have hda:0 < nO S.face:=Fintype.card_pos_iff.mpr ⟨mO S.face S.root⟩
  by_cases haa : ∃ d:S.D,S.face.SameCycle d S.root∧S.face d=S.rev d
  ·obtain ⟨d,hd,hdk⟩:=haa
   by_cases hf6:S.face (S.rev d)=d
   ·
    have hhw : ∀ a b:S.D,(cS S.rev S.face).r a b→
     ((a=d∨a=S.rev d)↔(b=d∨b=S.rev d)):=fun a b hab=>by
     induction hab with
     | rel u v huv=>
      rcases huv with rfl | rfl
      ·constructor
       ·rintro (rfl | rfl);exact Or.inr rfl;exact Or.inl (S.rev_invol d)
       ·rintro (h | h)
        ·right;rw[← h,S.rev_invol]
        ·left;exact S.rev.injective h
      ·constructor
       ·rintro (rfl | rfl);exact Or.inr hdk;exact Or.inl hf6
       ·rintro (hv | hv)
        ·right;exact S.face.injective (hv.trans hf6.symm)
        ·left;exact S.face.injective (hv.trans hdk.symm)
     | refl _=>rfl | symm _ _ _ ih'=>exact ih'.symm | trans _ _ _ _ _ ih1 ih2=>exact ih1.trans ih2
    have hjm:nO S.face=1:=
     le_antisymm (Fintype.card_le_one_iff.mpr fun q₁ q₂=>Quotient.inductionOn₂ q₁ q₂ fun a b=>by
      have hf2 : ∀ x:S.D,x=d∨x=S.rev d:=fun x=>
       (hhw d x (Zh (Fintype.card_le_one_iff.mp S.hconn.le (mC _ _ d) (mC _ _ x)))).mp (Or.inl rfl)
      rcases hf2 a with rfl | rfl <;> rcases hf2 b with rfl | rfl
      ·rfl
      ·exact Zg ⟨(1 : ℤ),by simpa using hdk⟩
      ·exact Zg (Zl ⟨(1 : ℤ),by simpa using hdk⟩)
      ·rfl) hda
    have hil:A=∅:=Finset.eq_empty_iff_forall_notMem.mpr fun q hq=>
     hcq (by rwa [← Fintype.card_le_one_iff.mp hjm.le q (mO S.face S.root)])
    have hh6:mO S.face S.root=S.bdryF:=Fintype.card_le_one_iff.mp hjm.le _ _
    have hi6:fL S.face d=[d,S.rev d]:=
     QH S.face [d,S.rev d] (by simp) (by simp[(S.rev_ne d).symm]) (by simp[hdk]) (by simp[hf6])
    have hf4:fW S.face S.lbl d=1:=by
     unfold fW;rw[hi6];simp only [ZY,List.map_nil,S.lbl_rev d]
     rw[show [S.lbl d,iL (S.lbl d)]=[S.lbl d] ++ [iL (S.lbl d)] from rfl,
      fGma,mSil];group
    have hgi:fW S.face S.lbl S.bdryF.out=1:=by
     obtain ⟨g,hg⟩:=fWc S.face S.lbl
      (Zh ((Zg hd).trans (hh6.trans (Zi S.bdryF).symm)))
     rw[hg,hf4];group
    refine ⟨[],by simp,by simp[hil],by simp,?_⟩
    rw[hjm,hil,if_pos hh6,if_pos hh6,hgi];simpa using SP.one T
   ·
    obtain ⟨hg5,hfy,hcn,hi0,hjd,his,hcg⟩:=
     fLd S.rev S.face S.rev_invol S.rev_ne hdk hf6
    let hfm:=S.rev.trans S.face;let v1:=swap d (hfm d)*hfm;let hfh:=rR S.rev S.rev_invol d;let hd8:=rF v1 hg5 hfy;let hel:=hfh.trans hd8
    obtain ⟨hfg,hfs,hay,hS,hK⟩:=
     QR S.rev S.face S.rev_invol S.rev_ne hdk hf6 hel hcg
    let hgg:DP S.rev d:=⟨((fL S.face (S.rev d)).tail.dropLast).head hfg,hfs _ (ZH hfg)⟩
    have hQ:hgg.1=hfm d:=by
     change ((fL S.face (S.rev d)).tail.dropLast).head hfg=S.face (S.rev d)
     have hlen_fl: 3≤(fL S.face (S.rev d)).length:=by
      have:=Zz List.length hS;simp only [ZX,ZW] at this
      have: 1≤((fL S.face (S.rev d)).tail.dropLast).length:=Kj hfg
      omega
     have h1:=fLc S.face (S.rev d);rw[hS] at h1
     match hms:(fL S.face (S.rev d)).tail.dropLast,hfg with
     | [],h=>exact absurd rfl h
     | a :: as,_=>
      rw[hms] at h1;simpa using (List.isChain_cons_cons.mp h1).1
    have ho : ∀ x:DP S.rev d,SameCycle hel x hgg↔S.face.SameCycle x.1 S.root:=fun x=>by
     constructor
     ·intro hx
      have hix:x.1∈(fL hel hgg).map Subtype.val:=Ke ((mFL hel hgg x).mpr hx.symm);rw[hay] at hix
      have hbx:S.face.SameCycle (S.rev d) x.1:=(mFL S.face (S.rev d) x.1).mp (by
       rw[hS];exact Kf _ (List.mem_append_left _ hix))
      exact (hbx.symm.trans (Zl ⟨(1 : ℤ),by simpa using hdk⟩)).trans hd
     ·intro hx
      have hix:x.1∈fL S.face (S.rev d):=(mFL S.face (S.rev d) x.1).mpr
       ((Zl ⟨(1 : ℤ),by simpa using hdk⟩).trans (hx.trans hd.symm).symm)
      rw[hS] at hix
      have hb5:x.1∈(fL S.face (S.rev d)).tail.dropLast:=by
       rcases List.mem_cons.mp hix with h1 | h2
       ·exact absurd h1 x.2.2
       ·rcases List.mem_append.mp h2 with h3 | h4
        ·exact h3
        ·exact absurd (List.mem_singleton.mp h4) x.2.1
      rw[← hay] at hb5;obtain ⟨y,hy,hiz⟩:=List.mem_map.mp hb5;exact ((mFL hel hgg x).mp (Zx hiz▸hy)).symm
    let hb3:O hel→O S.face:=Quotient.lift (fun x=>mO S.face x.1) fun a b hab=>by
     by_cases ha:SameCycle hel a hgg
     ·exact Zg (((ho a).mp ha).trans ((ho b).mp (hab.symm.trans ha)).symm)
     ·have hjn : ¬ S.face.SameCycle a.1 d:=fun h=>ha ((ho a).mpr (h.trans hd));have hie:b.1∈fL S.face a.1:=(by rw[← hK a hjn];exact Ke ((mFL hel a b).mpr hab));exact Zg ((mFL S.face a.1 b.1).mp hie)
    have hZ:Function.Injective hb3:=fun q1 q2 h=>
     Quotient.inductionOn₂ q1 q2 (fun a b hab=>by
      have hjf:S.face.SameCycle a.1 b.1:=Zh hab
      by_cases ha:S.face.SameCycle a.1 S.root
      ·exact Zg (((ho a).mpr ha).trans ((ho b).mpr (hjf.symm.trans ha)).symm)
      ·have hjn : ¬ S.face.SameCycle a.1 d:=fun h=>ha (h.trans hd)
       have hie:b.1∈fL S.face a.1:=(mFL S.face a.1 b.1).mpr hjf;rw[← hK a hjn] at hie;obtain ⟨y,hy,hhu⟩:=List.mem_map.mp hie
       exact Zg ((mFL hel a b).mp (Zx hhu▸hy))) h
    have hG:Function.Surjective hb3:=fun q=>
     Quotient.inductionOn q fun x=>
      if hx:x≠d∧x≠S.rev d then ⟨mO hel ⟨x,hx⟩,rfl⟩
      else ⟨mO hel hgg,by
       have hfi:S.face.SameCycle x S.root:=by
        by_cases h1:x=d;exact h1▸hd
        ·have h2:x=S.rev d:=by by_contra h;exact hx ⟨h1,h⟩
         exact h2▸(Zl ⟨(1 : ℤ),by simpa using hdk⟩).trans hd
       exact Zg (((ho hgg).mp (Zm _ _)).trans hfi.symm)⟩
    let hgc:O hel ≃ O S.face:=Equiv.ofBijective hb3 ⟨hZ,hG⟩;let A':Finset (O hel):=A.preimage hb3 (Set.injOn_of_injective hZ);have hV:A'.card=A.card:=card_bij (fun q _=>hb3 q)
     (fun _ hq=>mem_preimage.mp hq) (fun _ _ _ _ h=>hZ h)
     (fun q hq=>let ⟨q',hiu⟩:=hG q;⟨q',mem_preimage.mpr (hiu.symm▸hq),hiu⟩)
    have hO:hfh.trans hel=hd8:=by ext z;simp[hel,hfh,Zu,q8]
    let S':SDMap T L:=
     { D:=DP S.rev d,rev:=hfh,face:=hel,
       rev_invol:=q8 S.rev S.rev_invol d,
       rev_ne:=Qe S.rev S.rev_invol S.rev_ne d,
       lbl:=fun x=>S.lbl x.1,lbl_rev:=fun x=>S.lbl_rev x.1,
       root:=hgg,bdryF:=hgc.symm S.bdryF,
       hconn:=by rw[his];exact S.hconn,
       hgenus:=by
        rw[hO];have hg:=S.hgenus;obtain ⟨E0,hir⟩:=eCi S.rev S.rev_invol S.rev_ne;change nO S.face+nO hfm=Fintype.card S.D / 2+2 at hg;change Fintype.card (DP S.rev d)+2=Fintype.card S.D at hcn;change nO hd8+1=nO hfm at hi0;change nO hel=nO S.face at hjd
        omega,
       hrel:=fun x hx hh4=>by
        have hhj : ¬ S.face.SameCycle x.1 S.root:=fun h=>hx ((ho x).mpr h);have hjn : ¬ S.face.SameCycle x.1 d:=fun h=>hhj (h.trans hd);have hgy:mO S.face x.1≠S.bdryF:=fun h=>hh4 (hgc.injective (by rw[Zv];exact h));have he0:=hK x hjn;have hgh:fN hel x=fN S.face x.1:=(by have:=Zz List.length he0;simpa[fLl] using this);have hw:fW hel (fun z=>S.lbl z.1) x=fW S.face S.lbl x.1:=(by unfold fW;rw[← he0,Ka];rfl);rw[hgh,hw];exact S.hrel x.1 hhj hgy }
    have hJ:(fS S'.toCMap A').card=(fS S.toCMap A).card:=
     card_bij (fun x _=>x.1)
      (fun x hx=>by
       rcases mem_filter.mp hx with ⟨_,h1,h2⟩
       have hjb:mO S.face x.1∉A:=fun h=>h1 (mem_preimage.mpr h);have hh2:mO S.face (hfh x).1∈A:=(mem_preimage (f:=hb3)).mp h2;have hiw:(hfh x).1=S.rev x.1:=rfl;rw[hiw] at hh2
       exact mem_filter.mpr ⟨mem_univ _,hjb,hh2⟩)
      (fun _ _ _ _ h=>Zx h)
      (fun x hx=>by
       rcases mem_filter.mp hx with ⟨_,h1,h2⟩
       have hf3:x≠d:=fun h=>by
        have hgs:S.face.SameCycle (S.rev x) d:=(by rw[h,← hdk];exact Zl ⟨(1 : ℤ),by simp⟩);exact hcq ((show mO S.face (S.rev x)=mO S.face S.root from Zg (hgs.trans hd))▸h2)
       have hfj:x≠S.rev d:=fun h=>by
        have hga:S.face.SameCycle (S.rev x) S.root:=(by rw[h,S.rev_invol];exact hd);exact hcq ((show mO S.face (S.rev x)=mO S.face S.root from Zg hga)▸h2)
       let xs:DP S.rev d:=⟨x,hf3,hfj⟩;have hjb:mO hel xs∉A':=fun h=>h1 (show hb3 (mO hel xs)∈A from mem_preimage.mp h);have hh2:mO hel (hfh xs)∈A':=mem_preimage.mpr (show hb3 (mO hel (hfh xs))∈A from h2)
       exact ⟨xs,mem_filter.mpr ⟨mem_univ _,hjb,hh2⟩,rfl⟩)
    have haq:mO hel hgg∉A':=fun h=>hcq (by
     have h1:mO S.face hgg.1∈A:=(mem_preimage (f:=hb3)).mp h;have h2:mO S.face hgg.1=mO S.face S.root:=Zg ((ho hgg).mp (Zm _ _))
     rwa [h2] at h1)
    have ha3:hgc.symm S.bdryF∉A':=fun h=>hbe (by have:=mem_preimage.mp h;rwa [show hb3 (hgc.symm S.bdryF)=S.bdryF from hgc.apply_symm_apply _] at this)
    have hcs:OC S'.toCMap A' hgg:=by
     have hbd : ∀ z,v1.SameCycle z d→z=d:=fun z hz=>by
      obtain ⟨k,hk⟩:=pNe v1 hz.symm
      have hf : ∀ n : ℕ,(v1 ^ n) d=d:=fun n=>by induction n with | zero=>rfl | succ n ih'=>rw[ZU,Zo,ih',hg5]
      rw[← hk,hf]
     have hdo : ∀ y:S.D,y=d∨y=S.rev d→hgc.symm (mO S.face y)=mO hel hgg:=fun y hy=>
      hgc.injective (by
       rw[Zv];change mO S.face y=mO S.face hgg.1;symm
       rcases hy with rfl | rfl
       ·exact Zg (((ho hgg).mp (Zm _ _)).trans hd.symm)
       ·exact Zg (((ho hgg).mp (Zm _ _)).trans ((Zl ⟨(1 : ℤ),by simpa using hdk⟩).trans hd).symm))
     have heg : ∀ a b:O S.face,OA S.toCMap A a b→
      ReflTransGen (OA S'.toCMap A') (hgc.symm a) (hgc.symm b):=by
      intro a b ⟨hib,hi3,d₁,d₂,hjg,hhv,hrel⟩;have he5:hgc.symm a∉A':=fun h=>hib (by have:=mem_preimage.mp h;rwa [show hb3 (hgc.symm a)=a from hgc.apply_symm_apply _] at this);have he8:hgc.symm b∉A':=fun h=>hi3 (by have:=mem_preimage.mp h;rwa [show hb3 (hgc.symm b)=b from hgc.apply_symm_apply _] at this)
      have h7 : ∀ x y:S.D,(hx:x≠d∧x≠S.rev d)→(hy:y≠d∧y≠S.rev d)→
       mO S.face x=a→mO S.face y=b→SameCycle hfm x y→
       ReflTransGen (OA S'.toCMap A') (hgc.symm a) (hgc.symm b):=by
       intro x y hx hy hiy hhu hjf
       rcases qp hfm d (hfm d) hjf with h1 | ⟨hx1,hhk⟩
       ·exact Zb ⟨he5,he8,⟨x,hx⟩,⟨y,hy⟩,
         hgc.injective (by rw[Zv];exact hiy),
         hgc.injective (by rw[Zv];exact hhu),
         Or.inr (by rw[hO];exact (qo v1 hg5 hfy _ _).mpr h1)⟩
       ·have hi2:v1.SameCycle x (hfm d):=hx1.elim (fun h=>absurd (hbd x h) hx.1) id
        have hhq:v1.SameCycle y (hfm d):=hhk.elim (fun h=>absurd (hbd y h) hy.1) id
        have hh8:OA S'.toCMap A' (hgc.symm a) (mO hel hgg):=
         ⟨he5,haq,⟨x,hx⟩,hgg,hgc.injective (by rw[Zv];exact hiy),rfl,
          Or.inr (by rw[hO];exact (qo v1 hg5 hfy _ _).mpr (hQ.symm▸hi2))⟩
        have hjo:OA S'.toCMap A' (mO hel hgg) (hgc.symm b):=
         ⟨haq,he8,hgg,⟨y,hy⟩,rfl,hgc.injective (by rw[Zv];exact hhu),
          Or.inr (by rw[hO];exact (qo v1 hg5 hfy _ _).mpr (hQ.symm▸hhq.symm))⟩
        exact (Zb hh8).tail hjo
      by_cases hba:d₁≠d∧d₁≠S.rev d
      ·rcases hrel with rfl | hjf
       ·have hbu:S.rev d₁≠d∧S.rev d₁≠S.rev d:=
         ⟨fun h=>hba.2 (by rw[← h,S.rev_invol]),fun h=>hba.1 (S.rev.injective h)⟩
        exact Zb ⟨he5,he8,⟨d₁,hba⟩,⟨S.rev d₁,hbu⟩,
         hgc.injective (by rw[Zv];exact hjg),hgc.injective (by rw[Zv];exact hhv),Or.inl rfl⟩
       ·by_cases hbu:d₂≠d∧d₂≠S.rev d
        ·exact h7 d₁ d₂ hba hbu hjg hhv hjf
        ·have heb:hgc.symm b=mO hel hgg:=by rw[← hhv];exact hdo d₂ (by tauto)
         have hfb:v1.SameCycle d₁ (hfm d):=by
          by_cases he:d₂=d
          ·rw[he] at hjf
           rcases qp hfm d (hfm d) hjf with h1 | ⟨hx1,_⟩
           ·exact absurd (hbd d₁ h1) hba.1
           ·exact hx1.elim (fun h=>absurd (hbd d₁ h) hba.1) id
          ·have hi9:d₂=S.rev d:=by by_contra h;exact hbu ⟨he,h⟩
           rw[hi9] at hjf
           have haf : ∀ z,SameCycle hfm z (S.rev d)→z=S.rev d:=fun z hz=>by
            obtain ⟨k,hk⟩:=pNe hfm hz.symm
            have hf : ∀ n : ℕ,(hfm ^ n) (S.rev d)=S.rev d:=fun n=>by
             induction n with | zero=>rfl | succ n ih'=>rw[ZU,Zo,ih'];change S.face (S.rev (S.rev d))=S.rev d;rw[S.rev_invol,hdk]
            rw[← hk,hf]
           exact absurd (haf d₁ hjf) hba.2
         rw[heb]
         exact Zb ⟨he5,haq,⟨d₁,hba⟩,hgg,
          hgc.injective (by rw[Zv];exact hjg),rfl,
          Or.inr (by rw[hO];exact (qo v1 hg5 hfy _ _).mpr (hQ.symm▸hfb))⟩
      ·have hdh:hgc.symm a=mO hel hgg:=by rw[← hjg];exact hdo d₁ (by tauto)
       by_cases hbu:d₂≠d∧d₂≠S.rev d
       ·rcases hrel with rfl | hjf
        ·rcases (by by_contra h;push Not at h;exact hba h:d₁=d∨d₁=S.rev d) with rfl | rfl
         ·exact absurd rfl hbu.2
         ·exact absurd (S.rev_invol d) hbu.1
        ·by_cases he:d₁=d
         ·rw[he] at hjf
          have hgb:v1.SameCycle d₂ (hfm d):=by
           rcases qp hfm d (hfm d) hjf.symm with h1 | ⟨hx1,_⟩
           ·exact absurd (hbd d₂ h1) hbu.1
           ·exact hx1.elim (fun h=>absurd (hbd d₂ h) hbu.1) id
          rw[hdh]
          exact Zb ⟨haq,he8,hgg,⟨d₂,hbu⟩,rfl,
           hgc.injective (by rw[Zv];exact hhv),
           Or.inr (by rw[hO];exact (qo v1 hg5 hfy _ _).mpr (hQ.symm▸hgb.symm))⟩
         ·have hi9:d₁=S.rev d:=by by_contra h;exact hba ⟨he,h⟩
          rw[hi9] at hjf;obtain ⟨k,hk⟩:=pNe hfm hjf
          have hf : ∀ n : ℕ,(hfm ^ n) (S.rev d)=S.rev d:=fun n=>by
           induction n with | zero=>rfl | succ n ih'=>rw[ZU,Zo,ih'];change S.face (S.rev (S.rev d))=S.rev d;rw[S.rev_invol,hdk]
          exact absurd (by rw[← hk,hf]) hbu.2
       ·have heb:hgc.symm b=mO hel hgg:=by rw[← hhv];exact hdo d₂ (by tauto)
        rw[hdh,heb]
     intro q hq
     have hdy : ∀ a b,ReflTransGen (OA S.toCMap A) a b→
      ReflTransGen (OA S'.toCMap A') (hgc.symm a) (hgc.symm b):=fun a b h=>by
      induction h with | refl=>exact Z9 | tail _ hs ih'=>exact ih'.trans (heg _ _ hs)
     have hdw:hgc.symm (mO S.face S.root)=mO hel hgg:=
      hgc.injective (by rw[Zv];exact Zg (((ho hgg).mp (Zm _ _)).symm))
     have hiu:hgc.symm (hb3 q)=q:=hgc.symm_apply_apply q
     have:=hdy _ _ (hdu (hb3 q) fun h=>hq (mem_preimage.mpr h))
     rwa [hdw,hiu] at this
    have hca:nO S'.face=nO S.face:=hjd;have hbc:Fintype.card S'.D < Fintype.card S.D:=(by change Fintype.card (DP S.rev d) < Fintype.card S.D;omega);obtain ⟨Ms,he3,he7,hgl,hgo⟩:=ih _ (lt_of_lt_of_le (Qz hda (Or.inr ⟨hca,hbc⟩)) hm) S' A' le_rfl haq ha3 hcs;refine ⟨Ms,he3,by rwa [hV] at he7,by rwa [hJ] at hgl,?_⟩
    have hD : ∃ c:F,fW hel S'.lbl hgg=c*fW S.face S.lbl S.root*c⁻¹:=by
     obtain ⟨g,hg⟩:=fWc S.face S.lbl (hd.symm.trans ⟨(1 : ℤ),by simpa using hdk⟩);refine ⟨FreeGroup.mk [S.lbl d]*g,?_⟩
     have hi8:fW hel S'.lbl hgg=FreeGroup.mk (((fL S.face (S.rev d)).tail.dropLast).map S.lbl):=by unfold fW;rw[← hay,Ka];rfl
     have hjj:fW S.face S.lbl (S.rev d) =
      (FreeGroup.mk [S.lbl d])⁻¹*FreeGroup.mk (((fL S.face (S.rev d)).tail.dropLast).map S.lbl)*FreeGroup.mk [S.lbl d]:=by
      unfold fW;rw[hS];simp only [ZY,ZZ];simp only [List.map_nil]
      rw[show S.lbl (S.rev d) :: (((fL S.face (S.rev d)).tail.dropLast).map S.lbl ++ S.lbl d :: []) =
       [S.lbl (S.rev d)] ++ ((fL S.face (S.rev d)).tail.dropLast).map S.lbl ++ [S.lbl d] by simp]
      simp only [fGma,S.lbl_rev d,mSil];simp
     rw[hi8]
     have h1:FreeGroup.mk [S.lbl d]*(g*fW S.face S.lbl S.root*g⁻¹)*(FreeGroup.mk [S.lbl d])⁻¹ =
      FreeGroup.mk [S.lbl d]*fW S.face S.lbl (S.rev d)*(FreeGroup.mk [S.lbl d])⁻¹:=by rw[hg]
     rw[hjj] at h1
     calc FreeGroup.mk (((fL S.face (S.rev d)).tail.dropLast).map S.lbl)
      = FreeGroup.mk [S.lbl d]*((FreeGroup.mk [S.lbl d])⁻¹*FreeGroup.mk (((fL S.face (S.rev d)).tail.dropLast).map S.lbl)*FreeGroup.mk [S.lbl d])*(FreeGroup.mk [S.lbl d])⁻¹:=by group
      _=FreeGroup.mk [S.lbl d]*g*fW S.face S.lbl S.root*(FreeGroup.mk [S.lbl d]*g)⁻¹:=by rw[← h1];group
    have ha5:mO hel hgg=S'.bdryF↔mO S.face S.root=S.bdryF:=by
     constructor <;> intro h
     ·have h1:=Zz hgc h;have h2:hgc (mO hel hgg)=mO S.face S.root:=Zg ((ho hgg).mp (Zm _ _));exact h2.symm.trans (h1.trans (hgc.apply_symm_apply _))
     ·exact hgc.injective ((Zg ((ho hgg).mp (Zm _ _))).trans (h.trans (hgc.apply_symm_apply _).symm))
    rw[hjd,hV] at hgo
    by_cases hh6:mO S.face S.root=S.bdryF
    ·have hgr:mO hel hgg=S'.bdryF:=ha5.mpr hh6;change SP T (fW hel S'.lbl S'.bdryF.out) (nO S.face-1-A.card-if mO hel hgg=S'.bdryF then 0 else 1) ((if mO hel hgg=S'.bdryF then [] else [(fW hel S'.lbl hgg)⁻¹]) ++ Ms.map VCMap.bdry) at hgo;have hev:SP T (fW hel S'.lbl S'.bdryF.out) (nO S.face-1-A.card) (Ms.map VCMap.bdry):=(by simpa[hgr] using hgo);simp only [if_pos hh6,List.nil_append,Nat.sub_zero];obtain ⟨c,hc⟩:=hD;obtain ⟨c1,hic⟩:=fWc S.face S.lbl (Zh (hh6.trans (Zi S.bdryF).symm));obtain ⟨c2,him⟩:=fWc hel S'.lbl (Zh (hgr.trans (Zi S'.bdryF).symm));have hen:fW S.face S.lbl S.bdryF.out=(c1*c⁻¹*c2⁻¹)*fW hel S'.lbl S'.bdryF.out*(c1*c⁻¹*c2⁻¹)⁻¹:=(by rw[hic,him,hc];group);exact hev.of_conj_eq ⟨c1*c⁻¹*c2⁻¹,hen⟩
    ·have hgr:mO hel hgg≠S'.bdryF:=fun h=>hh6 (ha5.mp h)
     change SP T (fW hel S'.lbl S'.bdryF.out) (nO S.face-1-A.card-if mO hel hgg=S'.bdryF then 0 else 1) ((if mO hel hgg=S'.bdryF then [] else [(fW hel S'.lbl hgg)⁻¹]) ++ Ms.map VCMap.bdry) at hgo;have hev:SP T (fW hel S'.lbl S'.bdryF.out) (nO S.face-1-A.card-1) ((fW hel S'.lbl hgg)⁻¹ :: Ms.map VCMap.bdry):=(by simpa[hgr] using hgo);simp only [if_neg hh6,List.cons_append,List.nil_append]
     have hen:hgc (mO hel S'.bdryF.out)=S.bdryF:=
      (Zz hgc (Zi S'.bdryF)).trans (hgc.apply_symm_apply S.bdryF)
     have hh4 : ¬ S.face.SameCycle S'.bdryF.out.1 S.root:=fun h=>
      hh6 ((Zg h.symm).trans hen)
     have hjn : ¬ S.face.SameCycle S'.bdryF.out.1 d:=fun h=>hh4 (h.trans hd);have he0:=hK S'.bdryF.out hjn;have h1:fW hel S'.lbl S'.bdryF.out=fW S.face S.lbl S'.bdryF.out.1:=(by unfold fW;rw[← he0,Ka];rfl);have hec:S.face.SameCycle S'.bdryF.out.1 S.bdryF.out:=Zh (hen.trans (Zi S.bdryF).symm);obtain ⟨g,hg⟩:=fWc S.face S.lbl hec;obtain ⟨c,hc⟩:=hD;have hem:fW S.face S.lbl S.bdryF.out=g*fW hel S'.lbl S'.bdryF.out*g⁻¹:=(by rw[h1,hg]);have hd5:(fW S.face S.lbl S.root)⁻¹=c⁻¹*(fW hel S'.lbl hgg)⁻¹*c⁻¹⁻¹:=(by rw[hc];group);exact (hev.of_conj_eq ⟨g,hem⟩).conj_head ⟨c⁻¹,hd5⟩
  ·
   push Not at haa
   by_cases hci : ∃ d:S.D,S.face.SameCycle d S.root∧S.face.SameCycle (S.rev d) S.root
   ·obtain ⟨d,hd,hiq⟩:=hci
    have hgq:S.face d≠S.rev d:=haa d hd;have hfc:S.face (S.rev d)≠d:=fun h=>haa (S.rev d) hiq (by rwa [S.rev_invol])
    obtain ⟨hgm,hgp,hcn,hi0,hjd,hed,⟨t₁,t₂,hif,hhz,hij,hid,hdn,hfu,he9⟩,hag⟩:=
     sBd S.rev S.face S.rev_invol S.rev_ne (hd.trans hiq.symm) hgq hfc
    let hfm:=S.rev.trans S.face;let v1:=swap d (hfm d)*hfm;let v2:=swap (S.rev d) (v1 (S.rev d))*v1;let hfh:=rR S.rev S.rev_invol d;let hd8:=rF v2 hgm hgp;let hel:=hfh.trans hd8;have hO:hfh.trans hel=hd8:=(by ext z;simp[hel,hfh,Zu,q8]);let G':CMap:={ D:=DP S.rev d,rev:=hfh,face:=hel,rev_invol:=q8 S.rev S.rev_invol d,rev_ne:=Qe S.rev S.rev_invol S.rev_ne d };let r₁ : G'.D:=⟨t₁.head hif,hij _ (ZH hif)⟩;let r₂ : G'.D:=⟨t₂.head hhz,hid _ (ZH hhz)⟩
    have hak:r₁.1=S.face d:=by
     have hhg:=fLc S.face d;rw[hdn] at hhg
     cases ht:t₁ with
     | nil=>exact absurd ht hif
     | cons a as=>rw[ht] at hhg;exact (List.isChain_cons_cons.mp hhg).1.symm |> fun h=>by simpa[r₁,ht] using h.symm
    have hat:r₂.1=S.face (S.rev d):=by
     have hhg:=fLc S.face d;rw[hdn] at hhg;have hgx:=(List.isChain_append.mp (List.isChain_cons.mp hhg).2).2.1
     cases ht:t₂ with
     | nil=>exact absurd ht hhz
     | cons a as=>rw[ht] at hgx;exact (List.isChain_cons_cons.mp hgx).1.symm |> fun h=>by simpa[r₂,ht] using h.symm
    have hig:nC hfh hel=2:=by
     have h1:nC hfh hel≤2:=by change nC hfh hel≤nC S.rev S.face+1 at hed;have:=S.hconn;omega
     by_contra hfj
     have hjp:nC hfh hel=1:=(by have he3:0 < nC hfh hel:=Fintype.card_pos_iff.mpr ⟨mC hfh hel r₁⟩;omega);have hgt:=G'.euler_ineq;rw[hjp] at hgt;have hg:=S.hgenus;rw[hO] at hgt;obtain ⟨E0,hir⟩:=eCi S.rev S.rev_invol S.rev_ne;change nO S.face+nO hfm=Fintype.card S.D / 2+2 at hg;change Fintype.card G'.D+2=Fintype.card S.D at hcn;change nO hd8=nO hfm at hi0;change nO hel=nO S.face+1 at hjd;change nO G'.face+nO hd8≤Fintype.card G'.D / 2+2*1 at hgt;change nO hel+nO hd8≤Fintype.card G'.D / 2+2 at hgt;omega
    let q₁:=mC hfh hel r₁;let q₂:=mC hfh hel r₂
    have hh : ∀ a b:G'.D,SameCycle hel a b→mC hfh hel a=mC hfh hel b:=fun a b hab=>by
     obtain ⟨n,hn⟩:=pNe hel hab
     have hi : ∀ m : ℕ,mC hfh hel ((hel ^ m) a)=mC hfh hel a:=fun m=>by
      induction m with | zero=>rfl | succ m ih'=>
       rw[ZU,Zo];exact (Zg (Zd ((hel ^ m) a) (hel ((hel ^ m) a)) (Or.inr rfl))).symm.trans ih'
     rw[← hn,hi]
    have hax : ∀ x:G'.D,x.1∈t₁→mC hfh hel x=q₁:=fun x hx=>
     (hh r₁ x ((mFL hel r₁ x).mp (by
      have hm:x.1∈(fL hel r₁).map Subtype.val:=by rwa [hfu]
      obtain ⟨y,hy,hiz⟩:=List.mem_map.mp hm;exact Zx hiz▸hy))).symm
    have ha0 : ∀ x:G'.D,x.1∈t₂→mC hfh hel x=q₂:=fun x hx=>
     (hh r₂ x ((mFL hel r₂ x).mp (by
      have hm:x.1∈(fL hel r₂).map Subtype.val:=by rwa [he9]
      obtain ⟨y,hy,hiz⟩:=List.mem_map.mp hm;exact Zx hiz▸hy))).symm
    have hdz:q₁≠q₂:=fun hqeq=>by
     let c:S.D→Comp hfh hel:=fun x=>
      if hx:x≠d∧x≠S.rev d then mC hfh hel ⟨x,hx⟩ else q₁
     have hbf : ∀ x:S.D,c (S.rev x)=c x:=fun x=>by
      by_cases hx:x≠d∧x≠S.rev d
      ·have hr:S.rev x≠d∧S.rev x≠S.rev d:=
        ⟨fun h=>hx.2 (by rw[← h,S.rev_invol]),fun h=>hx.1 (S.rev.injective h)⟩
       simp only [c,dif_pos hr,dif_pos hx];exact (Zg (Zd (⟨x,hx⟩:G'.D) ⟨S.rev x,hr⟩ (Or.inl (Zx rfl)))).symm
      ·have hr : ¬ (S.rev x≠d∧S.rev x≠S.rev d):=fun h=>hx
        ⟨fun he=>h.2 (by rw[he]),fun he=>h.1 (by rw[he,S.rev_invol])⟩
       simp only [c,dif_neg hr,dif_neg hx]
     have hao : ∀ x:S.D,c (S.face x)=c x:=fun x=>by
      by_cases hx:x≠d∧x≠S.rev d
      ·by_cases hh3:S.face x≠d∧S.face x≠S.rev d
       ·simp only [c,dif_pos hh3,dif_pos hx]
        by_cases hjf:S.face.SameCycle x d
        ·have hm:x∈t₁∨x∈t₂:=by
          have:=(mFL S.face d x).mpr hjf.symm;rw[hdn] at this
          rcases List.mem_cons.mp this with h1 | h2;exact absurd h1 hx.1
          rcases List.mem_append.mp h2 with h3 | h4;exact Or.inl h3
          rcases List.mem_cons.mp h4 with h5 | h6;exact absurd h5 hx.2;exact Or.inr h6
         have hio:S.face x∈t₁∨S.face x∈t₂:=by
          have:=(mFL S.face d (S.face x)).mpr (hjf.symm.trans ⟨(1 : ℤ),by simp⟩);rw[hdn] at this
          rcases List.mem_cons.mp this with h1 | h2;exact absurd h1 hh3.1
          rcases List.mem_append.mp h2 with h3 | h4;exact Or.inl h3
          rcases List.mem_cons.mp h4 with h5 | h6;exact absurd h5 hh3.2;exact Or.inr h6
         rcases hm with h1 | h1 <;> rcases hio with h2 | h2
         ·rw[hax _ h2,hax _ h1]
         ·exfalso;have hhn:=fLn S.face d;rw[hdn] at hhn
          have hhg:=fLc S.face d;rw[hdn] at hhg;have hh5:=(List.isChain_append.mp (List.isChain_cons.mp hhg).2).2.2;have hhr:=List.idxOf_lt_length_iff.mpr h1
          have hei:t₁.idxOf x+1 < t₁.length:=by
           by_contra hhh
           have hl:x=t₁.getLast hif:=by
            have:t₁.idxOf x=t₁.length-1:=by omega
            rw[← List.getElem_idxOf hhr,List.getLast_eq_getElem];congr 1
           have hih:S.face x=S.rev d:=(by rw[hl];exact (hh5 _ (List.getLast?_eq_some_getLast hif) _ (by simp)).symm);exact hh3.2 hih
          have hh1:S.face x=t₁[t₁.idxOf x+1]'hei:=by
           have hhc:=(List.isChain_append.mp (List.isChain_cons.mp hhg).2).1
           have:=(List.isChain_iff_getElem.mp hhc) (t₁.idxOf x) hei
           simpa[List.getElem_idxOf hhr] using this.symm
          exact (List.nodup_append.mp hhn.of_cons).2.2 _ (hh1▸List.getElem_mem hei) _ (Kf _ h2) rfl
         ·exfalso;have hhn:=fLn S.face d;rw[hdn] at hhn
          have hhg:=fLc S.face d;rw[hdn] at hhg;have hgx:=(List.isChain_append.mp (List.isChain_cons.mp hhg).2).2.1.tail;have hhr:=List.idxOf_lt_length_iff.mpr h1
          have hdi:t₂.idxOf x+1 < t₂.length:=by
           by_contra hhh
           have hl:x=t₂.getLast hhz:=(by rw[← List.getElem_idxOf hhr,List.getLast_eq_getElem];congr 1;omega);have hhw:=faceList_getLast_head S.face d
           rw[show (fL S.face d).getLast (fLe S.face d)=t₂.getLast hhz by
            simp[hdn,List.getLast_cons,List.getLast_append_of_ne_nil _ (ZF _ _),List.getLast_cons hhz],
            faceList_head] at hhw
           exact hh3.1 (hl▸hhw)
          have hh1:S.face x=t₂[t₂.idxOf x+1]'hdi:=by
           have:=(List.isChain_iff_getElem.mp hgx) (t₂.idxOf x) hdi
           simpa[List.getElem_idxOf hhr] using this.symm
          exact (List.nodup_append.mp hhn.of_cons).2.2 _ h2 _ (Kf _ (hh1▸List.getElem_mem hdi)) rfl
         ·rw[ha0 _ h2,ha0 _ h1]
        ·have hez:=hag ⟨x,hx⟩ hjf
         have hc0:SameCycle hel ⟨x,hx⟩ ⟨S.face x,hh3⟩:=(mFL hel ⟨x,hx⟩ ⟨S.face x,hh3⟩).mp (by
          have hm:S.face x∈(fL hel ⟨x,hx⟩).map Subtype.val:=by rw[hez];exact (mFL S.face x (S.face x)).mpr ⟨(1 : ℤ),by simp⟩
          obtain ⟨y,hy,hiz⟩:=List.mem_map.mp hm;exact (Zx hiz:y=⟨S.face x,hh3⟩)▸hy)
         exact (hh _ _ hc0).symm
       ·simp only [c,dif_neg hh3,dif_pos hx]
        by_cases h1:S.face x=d
        ·have hjf:S.face.SameCycle x d:=⟨(1 : ℤ),by simpa using h1⟩
         have hm:x∈t₁∨x∈t₂:=by
          have:=(mFL S.face d x).mpr hjf.symm;rw[hdn] at this
          rcases List.mem_cons.mp this with ha | hb;exact absurd ha hx.1
          rcases List.mem_append.mp hb with hc | hd';exact Or.inl hc
          rcases List.mem_cons.mp hd' with he | hf;exact absurd he hx.2;exact Or.inr hf
         rcases hm with ht | ht
         ·exact (hax _ ht).symm
         ·exact hqeq.trans (ha0 _ ht).symm
        ·have h2:S.face x=S.rev d:=by by_contra h;exact hh3 ⟨h1,h⟩
         have hjf:S.face.SameCycle x d:=Equiv.Perm.SameCycle.trans (⟨(1 : ℤ),by simpa using h2⟩:S.face.SameCycle x (S.rev d)) (hd.trans hiq.symm).symm
         have hm:x∈t₁∨x∈t₂:=by
          have:=(mFL S.face d x).mpr hjf.symm;rw[hdn] at this
          rcases List.mem_cons.mp this with ha | hb;exact absurd ha hx.1
          rcases List.mem_append.mp hb with hc | hd';exact Or.inl hc
          rcases List.mem_cons.mp hd' with he | hf;exact absurd he hx.2;exact Or.inr hf
         rcases hm with ht | ht
         ·exact (hax _ ht).symm
         ·exact hqeq.trans (ha0 _ ht).symm
      ·by_cases h1:x=d
       ·have hdx:S.face x=r₁.1:=by rw[h1,hak]
        simp only [c,dif_neg hx,dif_pos (hdx.symm▸r₁.2)];change mC hfh hel ⟨S.face x,hdx.symm▸r₁.2⟩=mC hfh hel r₁;exact Zz (mC hfh hel) (Zx hdx)
       ·have h2:x=S.rev d:=by by_contra h;exact hx ⟨h1,h⟩
        have hdx:S.face x=r₂.1:=(by rw[h2,hat]);simp only [c,dif_neg hx,dif_pos (hdx.symm▸r₂.2)];change mC hfh hel ⟨S.face x,hdx.symm▸r₂.2⟩=q₁;exact (Zz (mC hfh hel) (Zx hdx)).trans hqeq.symm
     have hbs : ∀ a b:S.D,(cS S.rev S.face).r a b→c a=c b:=fun a b hab=>by
      induction hab with
      | rel u v huv=>rcases huv with rfl | rfl;exact (hbf u).symm;exact (hao u).symm
      | refl _=>rfl | symm _ _ _ ih'=>exact ih'.symm | trans _ _ _ _ _ ih1 ih2=>exact ih1.trans ih2
     have hha : ∀ x:G'.D,mC hfh hel x=q₁:=fun x=>by
      have:=hbs d x.1 (Zh (Fintype.card_le_one_iff.mp S.hconn.le (mC _ _ d) (mC _ _ x.1)))
      simp only [c,dif_neg (by simp : ¬ (d≠d∧d≠S.rev d)),dif_pos x.2] at this;exact this.symm
     have:nC hfh hel≤1:=Fintype.card_le_one_iff.mpr fun a b=>
      Quotient.inductionOn₂ a b fun x y=>(hha x).trans (hha y).symm
     omega
    have hhf:=S.hgenus;change nO S.face+nO hfm=Fintype.card S.D / 2+2 at hhf;have hav:nO G'.face+nO (G'.rev.trans G'.face)=Fintype.card G'.D / 2+4:=(by rw[hO];obtain ⟨E0,hir⟩:=eCi S.rev S.rev_invol S.rev_ne;change Fintype.card G'.D+2=Fintype.card S.D at hcn;change nO hd8=nO hfm at hi0;change nO hel=nO S.face+1 at hjd;change nO hel+nO hd8=Fintype.card G'.D / 2+4;omega);obtain ⟨hau,hfq,hV_s,hal,han⟩:=G'.restrictComp_split_two hig hav q₁ q₂ hdz;let G₁:=G'.rC q₁;let G₂:=G'.rC q₂;let hhp:G₁.D:=⟨r₁,rfl⟩;let hhy:G₂.D:=⟨r₂,rfl⟩;have hF : ∀ (qi:Comp hfh hel)
     (ri:(G'.rC qi).D) (hU:S.face.SameCycle ri.1.1 S.root)
     (hbj : ∀ x:(G'.rC qi).D,(G'.rC qi).face.SameCycle x ri↔x.1.1∈(if qi=q₁ then t₁ else t₂))
     (hT : ∀ x:G'.D,mC hfh hel x=q₁∨mC hfh hel x=q₂),
     ∃ (Ai:Finset (O (G'.rC qi).face)) (hbn:O (G'.rC qi).face),
      (nO (G'.rC qi).face+nO ((G'.rC qi).rev.trans (G'.rC qi).face)=Fintype.card (G'.rC qi).D / 2+2)∧
      (∀ x:(G'.rC qi).D,¬ (G'.rC qi).face.SameCycle x ri→mO (G'.rC qi).face x≠hbn→
       fN (G'.rC qi).face x=L∧iF T [fW (G'.rC qi).face (fun z=>S.lbl z.1.1) x])∧
      (∀ x:(G'.rC qi).D,mO (G'.rC qi).face x∈Ai↔mO S.face x.1.1∈A)∧
      (∀ x:(G'.rC qi).D,mO (G'.rC qi).face x=hbn↔
       (if mO S.face S.root=S.bdryF∨¬ (∃ y:(G'.rC qi).D,mO S.face y.1.1=S.bdryF)
        then (G'.rC qi).face.SameCycle x ri else mO S.face x.1.1=S.bdryF))∧
      mO (G'.rC qi).face ri∉Ai∧hbn∉Ai∧
      OC (G'.rC qi) Ai ri:=fun qi ri hU hbj hT=>by
     let Ai:Finset (O (G'.rC qi).face):=
      Finset.univ.filter fun q=>mO S.face q.out.1.1∈A
     let hbn:O (G'.rC qi).face:=
      if h:mO S.face S.root≠S.bdryF∧∃ y:(G'.rC qi).D,mO S.face y.1.1=S.bdryF
      then mO (G'.rC qi).face (choose h.2)
      else mO (G'.rC qi).face ri
     let Si:SDMap T L:=
      { toCMap:=G'.rC qi
        lbl:=fun x=>S.lbl x.1.1,lbl_rev:=fun x=>S.lbl_rev x.1.1
        root:=ri,bdryF:=hbn
        hconn:=G'.restrictComp_hconn qi
        hgenus:=by
         by_cases h1:qi=q₁
         ·subst h1;exact hal
         ·have h2:qi=q₂:=ri.2.symm.trans ((hT ri.1).resolve_left (fun h=>h1 (ri.2.symm.trans h)));subst h2;exact han
        hrel:=fun x hx hh4=>by
         have hhj : ¬ S.face.SameCycle x.1.1 S.root:=fun h=>hx (by
          rw[hbj];have hjf:=h.trans hd.symm;have hm:=(mFL S.face d x.1.1).mpr hjf.symm;rw[hdn] at hm
          rcases List.mem_cons.mp hm with h1 | h2;exact absurd h1 x.1.2.1
          rcases List.mem_append.mp h2 with h3 | h4
          ·have he6:mC hfh hel x.1=q₁:=hax x.1 h3;rw[if_pos (x.2.symm.trans he6)];exact h3
          ·rcases List.mem_cons.mp h4 with h5 | h6;exact absurd h5 x.1.2.2
           have hft:mC hfh hel x.1=q₂:=ha0 x.1 h6
           rw[if_neg (fun he=>hdz (hft.symm.trans (x.2.trans he)).symm)];exact h6)
         have he0:(fL (G'.rC qi).face x).map (fun z=>z.1.1)=fL S.face x.1.1:=by have hc7 : ∀ l:List (G'.rC qi).D,l.map (fun z=>z.1.1)=(l.map Subtype.val).map Subtype.val:=fun _=>(Ka).symm;rw[hc7,G'.restrictComp_faceList_map qi x];exact hag x.1 (fun h=>hhj (h.trans hd))
         have hgh:fN (G'.rC qi).face x=fN S.face x.1.1:=by
          have:=Zz List.length he0;simpa[fLl] using this
         have hds:fW (G'.rC qi).face (fun z=>S.lbl z.1.1) x=fW S.face S.lbl x.1.1:=(by unfold fW;rw[← he0,Ka];rfl);rw[hgh,hds];refine S.hrel x.1.1 hhj fun hxb=>hh4 ?_
         have hcr:mO S.face S.root≠S.bdryF:=fun heq=>hhj (Zh (hxb.trans heq.symm))
         have hiv:mO S.face S.root≠S.bdryF∧∃ y:(G'.rC qi).D,mO S.face y.1.1=S.bdryF:=
          ⟨hcr,x,hxb⟩
         simp only [hbn,dif_pos hiv]
         have hb8:S.face.SameCycle x.1.1 (choose hiv.2).1.1:=
          Zh (hxb.trans (Z0 hiv.2).symm)
         have hdg:(choose hiv.2).1.1∈(fL (G'.rC qi).face x).map (fun z=>z.1.1):=(by rw[he0];exact (mFL S.face x.1.1 _).mpr hb8);obtain ⟨z,hz,hja⟩:=List.mem_map.mp hdg;have hep:z=choose hiv.2:=Zx (Zx hja);exact Zg ((mFL _ x _).mp (hep▸hz)) }
     have hae : ∀ x:(G'.rC qi).D,mO (G'.rC qi).face x∈Ai↔mO S.face x.1.1∈A:=fun x=>by
      simp only [Ai,mem_filter,mem_univ,true_and];have hdq:=(G'.restrictComp_sameCycle_iff qi (Quotient.out (mO (G'.rC qi).face x)) x).mp
       (Zh (Zi (mO (G'.rC qi).face x)))
      have hde:S.face.SameCycle (Quotient.out (mO (G'.rC qi).face x)).1.1 x.1.1:=by
       by_cases hhj:(G'.rC qi).face.SameCycle x ri
       ·have h1:=(hbj _).mp ((Zh (Zi (mO (G'.rC qi).face x))).trans hhj)
        have h2:=(hbj _).mp hhj
        by_cases hh0:qi=q₁
        ·rw[if_pos hh0] at h1 h2
         exact (((mFL S.face d _).mp (by rw[hdn];exact Kf _ (List.mem_append_left _ h1))).symm.trans
          ((mFL S.face d _).mp (by rw[hdn];exact Kf _ (List.mem_append_left _ h2))))
        ·rw[if_neg hh0] at h1 h2
         exact (((mFL S.face d _).mp (by rw[hdn];exact Kf _ (List.mem_append_right _ (Kf _ h1)))).symm.trans
          ((mFL S.face d _).mp (by rw[hdn];exact Kf _ (List.mem_append_right _ (Kf _ h2)))))
       ·have hjn : ¬ S.face.SameCycle x.1.1 d:=fun h=>hhj ((hbj x).mpr (by
         have hm:=(mFL S.face d x.1.1).mpr h.symm;rw[hdn] at hm
         rcases List.mem_cons.mp hm with h1 | h2;exact absurd h1 x.1.2.1
         rcases List.mem_append.mp h2 with h3 | h4;rw[if_pos (x.2.symm.trans (hax x.1 h3))];exact h3
         rcases List.mem_cons.mp h4 with h5 | h6;exact absurd h5 x.1.2.2
         rw[if_neg (fun he=>hdz ((ha0 x.1 h6).symm.trans (x.2.trans he)).symm)];exact h6))
        have he0:(fL (G'.rC qi).face x).map (fun z=>z.1.1)=fL S.face x.1.1:=(by have hc7 : ∀ l:List (G'.rC qi).D,l.map (fun z=>z.1.1)=(l.map Subtype.val).map Subtype.val:=fun _=>(Ka).symm;rw[hc7,G'.restrictComp_faceList_map qi x,hag x.1 hjn]);have hfs:(Quotient.out (mO (G'.rC qi).face x)).1.1∈fL S.face x.1.1:=(by rw[← he0];exact Ke ((mFL _ x _).mpr (Zh (Zi (mO (G'.rC qi).face x))).symm));exact ((mFL S.face x.1.1 _).mp hfs).symm
      rw[show mO S.face (Quotient.out (mO (G'.rC qi).face x)).1.1=mO S.face x.1.1 from Zg hde]
     have h9:mO (G'.rC qi).face ri∉Ai:=fun h=>
      hcq ((show mO S.face ri.1.1=mO S.face S.root from Zg hU)▸(hae ri).mp h)
     have hP:hbn∉Ai:=by
      dsimp only [hbn];split_ifs with hiv
      ·intro h;exact hbe ((Z0 hiv.2)▸(hae _).mp h)
      ·exact h9
     have hai : ∀ x:(G'.rC qi).D,mO (G'.rC qi).face x=hbn↔
      (if mO S.face S.root=S.bdryF∨¬ (∃ y:(G'.rC qi).D,mO S.face y.1.1=S.bdryF)
       then (G'.rC qi).face.SameCycle x ri else mO S.face x.1.1=S.bdryF):=fun x=>by
      dsimp only [hbn]
      by_cases hiv:mO S.face S.root≠S.bdryF∧∃ y:(G'.rC qi).D,mO S.face y.1.1=S.bdryF
      ·rw[dif_pos hiv,if_neg (by rintro (h | h);exact hiv.1 h;exact h hiv.2)]
       set y0:=choose hiv.2;have hit:mO S.face y0.1.1=S.bdryF:=Z0 hiv.2
       have hgj : ¬ S.face.SameCycle y0.1.1 d:=fun h=>
        hiv.1 ((Zg (h.trans hd)).symm.trans hit)
       have he0:(fL (G'.rC qi).face y0).map (fun z=>z.1.1)=fL S.face y0.1.1:=(by have hc7 : ∀ l:List (G'.rC qi).D,l.map (fun z=>z.1.1)=(l.map Subtype.val).map Subtype.val:=fun _=>(Ka).symm;rw[hc7,G'.restrictComp_faceList_map qi y0,hag y0.1 hgj]);constructor
       ·intro h;have hjf:(G'.rC qi).face.SameCycle y0 x:=(Zh h).symm;have hm:x.1.1∈fL S.face y0.1.1:=(by rw[← he0];exact Ke ((mFL _ y0 x).mpr hjf));exact (Zg ((mFL S.face y0.1.1 x.1.1).mp hm).symm).trans hit
       ·intro hx;have hde:S.face.SameCycle y0.1.1 x.1.1:=Zh (hit.trans hx.symm);have hm:x.1.1∈(fL (G'.rC qi).face y0).map (fun z=>z.1.1):=(by rw[he0];exact (mFL S.face y0.1.1 x.1.1).mpr hde);obtain ⟨z,hz,hja⟩:=List.mem_map.mp hm;have hep:z=x:=Zx (Zx hja);exact Zg ((mFL _ y0 x).mp (hep▸hz)).symm
      ·rw[dif_neg hiv,if_pos (by by_contra h;push Not at h;exact hiv ⟨h.1,h.2⟩)];exact ⟨fun h=>Zh h,fun h=>Zg h⟩
     have hcp:OC (G'.rC qi) Ai ri:=by
      let Gi:=G'.rC qi
      have hY : ¬ (S.face d=d∧S.face (S.rev d)=S.rev d):=fun ⟨h1,_⟩=>by
       obtain ⟨k,hk⟩:=pNe S.face (hd.trans hiq.symm)
       have hf : ∀ n : ℕ,(S.face ^ n) d=d:=fun n=>by
        induction n with | zero=>rfl | succ n ih'=>rw[ZU,Zo,ih',h1]
       exact S.rev_ne d (by rw[← hk,hf])
      have hd9 : ¬ (hfm d=S.rev d∧hfm (S.rev d)=d):=fun ⟨_,h2⟩=>by
       have hih:S.face d=d:=(by simpa[hfm,Zu,S.rev_invol] using h2);obtain ⟨k,hk⟩:=pNe S.face (hd.trans hiq.symm)
       have hf : ∀ n : ℕ,(S.face ^ n) d=d:=fun n=>by
        induction n with | zero=>rfl | succ n ih'=>rw[ZU,Zo,ih',hih]
       exact S.rev_ne d (by rw[← hk,hf])
      have hC : ∀ (z:Gi.D),(z.1.1=S.face d∨z.1.1=S.face (S.rev d))→mO Gi.face z=mO Gi.face ri:=fun z hz=>by
       have hcy:mC hfh hel z.1=qi:=z.2
       rcases hz with h1 | h2
       ·have hdl:z.1=r₁:=Zx (h1.trans hak.symm);have hh0:qi=q₁:=(by rw[← hcy,hdl]);have hii:z.1.1∈t₁:=(by rw[hdl];exact ZH hif);exact Zg ((hbj z).mpr (by rw[if_pos hh0];exact hii))
       ·have hc9:z.1=r₂:=Zx (h2.trans hat.symm);have hhe:qi=q₂:=(by rw[← hcy,hc9]);have hii:z.1.1∈t₂:=(by rw[hc9];exact ZH hhz);exact Zg ((hbj z).mpr (by rw[if_neg (fun he=>hdz (hhe.symm.trans he).symm)];exact hii))
      have had : ∀ x:Gi.D,((Gi.rev.trans Gi.face) x).1.1=v2 x.1.1:=fun x=>by change (rF v2 hgm hgp (hfh (hfh x.1))).1=v2 x.1.1;rw[q8];rfl
      have hH : ∀ (aG:Gi.D) (w:S.D),v2.SameCycle aG.1.1 w→
       ∃ wG:Gi.D,wG.1.1=w∧SameCycle (Gi.rev.trans Gi.face) aG wG:=fun aG w hjf=>by
       obtain ⟨n,hn⟩:=pNe v2 hjf
       have hhw : ∀ m : ℕ,∃ y:Gi.D,y.1.1=(v2 ^ m) aG.1.1∧SameCycle (Gi.rev.trans Gi.face) aG y:=fun m=>by
        induction m with
        | zero=>exact ⟨aG,rfl,Zm _ _⟩
        | succ m ih'=>
         obtain ⟨y,hhk,hh7⟩:=ih'
         exact ⟨(Gi.rev.trans Gi.face) y,by rw[had,hhk,ZU];rfl,
          hh7.trans ⟨(1 : ℤ),by rw[zpow_one]⟩⟩
       obtain ⟨y,hhk,hh7⟩:=hhw n;exact ⟨y,hhk.trans hn,hh7⟩
      have hA : ∀ z:Gi.D,S.face.SameCycle z.1.1 S.root→mO Gi.face z=mO Gi.face ri:=fun z hz=>
       Zg ((hbj z).mpr (by
        have hm:=(mFL S.face d z.1.1).mpr (hz.trans hd.symm).symm;rw[hdn] at hm
        rcases List.mem_cons.mp hm with h1 | h2;exact absurd h1 z.1.2.1
        rcases List.mem_append.mp h2 with h3 | h4;rw[if_pos (z.2.symm.trans (hax z.1 h3))];exact h3
        rcases List.mem_cons.mp h4 with h5 | h6;exact absurd h5 z.1.2.2
        rw[if_neg (fun he=>hdz ((ha0 z.1 h6).symm.trans (z.2.trans he)).symm)];exact h6))
      have hL : ∀ p:O S.face,
       ReflTransGen (OA S.toCMap A) (mO S.face S.root) p→
       ∀ z:Gi.D,mO S.face z.1.1=p→
        ReflTransGen (OA Gi Ai) (mO Gi.face ri) (mO Gi.face z):=by
       intro p hhb
       induction hhb with
       | refl=>
        intro z hz;rw[hA z (Zh hz)]
       | @tail p q _ hadj ih'=>
        obtain ⟨hi7,hh9,x,y,hx,hy,hr⟩:=hadj;intro z hz
        by_cases hik:S.face.SameCycle z.1.1 S.root
        ·rw[hA z hik]
        ·have hcj : ∀ u:S.D,mO S.face u=q→u≠d∧u≠S.rev d:=fun u hu=>
          ⟨fun h=>hik (Zh (hz.trans (hu.symm.trans (by rw[h];exact Zg hd)))),
           fun h=>hik (Zh (hz.trans (hu.symm.trans (by rw[h];exact Zg hiq))))⟩
         have hc5:=hcj y hy;have hbh:S.face.SameCycle z.1.1 y:=Zh (hz.trans hy.symm);have hco:y∈(fL Gi.face z).map (fun w=>w.1.1):=(by have hc7 : ∀ l:List (G'.rC qi).D,l.map (fun z=>z.1.1)=(l.map Subtype.val).map Subtype.val:=fun _=>(Ka).symm;rw[hc7,G'.restrictComp_faceList_map qi z,hag z.1 (fun h=>hik (h.trans hd))];exact (mFL S.face z.1.1 y).mpr hbh);obtain ⟨yG,hap,hbl⟩:=List.mem_map.mp hco
         have hjl:mO Gi.face yG=mO Gi.face z:=
          Zg ((mFL Gi.face z yG).mp hap).symm
         rw[← hjl];have hW:mO Gi.face yG∉Ai:=fun h=>hh9 (hy▸hbl▸(hae yG).mp h)
         rcases hr with rfl | hjf
         ·have hee:x≠d∧x≠S.rev d:=
           ⟨fun h=>hc5.2 (by rw[h]),fun h=>hc5.1 (by rw[h,S.rev_invol])⟩
          let xG:Gi.D:=⟨⟨x,hee⟩,by
           have h1:hfh ⟨x,hee⟩=⟨S.rev x,hc5⟩:=Zx rfl
           have h2:mC hfh hel ⟨x,hee⟩=mC hfh hel ⟨S.rev x,hc5⟩:=
            Zg (Zd (⟨x,hee⟩:G'.D) ⟨S.rev x,hc5⟩ (Or.inl h1))
           exact h2.trans (by rw[show (⟨S.rev x,hc5⟩:G'.D)=yG.1 from Zx hbl.symm];exact yG.2)⟩
          have hdp:=ih' xG hx
          have hN:OA Gi Ai (mO Gi.face xG) (mO Gi.face yG):=
           ⟨fun h=>hi7 (hx▸(hae xG).mp h),hW,xG,yG,rfl,rfl,
            Or.inl (Zx (Zx hbl))⟩
          exact hdp.tail hN
         ·obtain ⟨u₁,u₂,hhx,hhl,hg8⟩:=
           qh S.rev S.face S.rev_invol S.rev_ne d hgq hfc hY hd9 hjf
          rcases hg8 with hv2 | ⟨_,hy_hit⟩
          ·obtain ⟨xG,hcu,hce⟩:=hH yG x (by rw[hbl];exact hv2.symm)
           have hd6:mO S.face xG.1.1=p:=(by rwa [hcu]);have hdp:=ih' xG hd6
           have hN:OA Gi Ai (mO Gi.face xG) (mO Gi.face yG):=
            ⟨fun h=>hi7 (hd6▸(hae xG).mp h),hW,xG,yG,rfl,rfl,Or.inr hce.symm⟩
           exact hdp.tail hN
          ·have hfn:v2.SameCycle yG.1.1 u₁.1∨v2.SameCycle yG.1.1 u₂.1:=by
            rw[hbl]
            rcases hy_hit with h1 | h2 | h3 | h4
            ·exact absurd h1 hc5.1
            ·exact absurd h2 hc5.2
            ·exact Or.inl h3
            ·exact Or.inr h4
           rcases hfn with hu | hu
           ·obtain ⟨uG,hcv,hb7⟩:=hH yG u₁.1 hu;exact Zb ⟨h9,hW,uG,yG,hC uG (hcv▸hhx),rfl,Or.inr hb7.symm⟩
           ·obtain ⟨uG,hcv,hb7⟩:=hH yG u₂.1 hu;exact Zb ⟨h9,hW,uG,yG,hC uG (hcv▸hhl),rfl,Or.inr hb7.symm⟩
      intro q hq;obtain ⟨z,rfl⟩:=Zj q;have hg7:mO S.face z.1.1∉A:=fun h=>hq ((hae z).mpr h);exact hL (mO S.face z.1.1) (hdu (mO S.face z.1.1) hg7) z rfl
     exact ⟨Ai,hbn,Si.hgenus,Si.hrel,hae,hai,h9,hP,hcp⟩
    have ha7 : ∀ x:G'.D,mC hfh hel x=q₁∨mC hfh hel x=q₂:=fun x=>by
     by_contra hn;push Not at hn
     have hcard3: 3≤Fintype.card (Comp hfh hel):=by
      have hgo:({q₁,q₂,mC hfh hel x} : Finset (Comp hfh hel)).card=3:=by
       rw[card_insert_of_notMem,card_insert_of_notMem,card_singleton]
       ·simp[hn.2.symm]
       ·simp[hdz,hn.1.symm]
      have:=Finset.card_le_univ ({q₁,q₂,mC hfh hel x} : Finset (Comp hfh hel))
      omega
     exact absurd hig (by unfold nC;omega)
    obtain ⟨A₁,bF₁,hb4,ha9,har,has,hbz,ha8,hdt⟩:=
     hF q₁ hhp (by
      have hm:r₁.1∈fL S.face d:=by rw[hdn];exact Kf _ (List.mem_append_left _ (ZH hif))
      exact ((mFL S.face d r₁.1).mp hm).symm.trans hd)
      (fun x=>by
       rw[if_pos rfl];constructor
       ·intro hx
        have hjf:=(G'.restrictComp_sameCycle_iff q₁ hhp x).mp hx.symm
        have hm:x.1.1∈(fL hel r₁).map Subtype.val:=
         Ke ((mFL hel r₁ x.1).mpr hjf)
        rwa [hfu] at hm
       ·intro hx
        rw[← hfu] at hx;obtain ⟨y,hy,hiz⟩:=List.mem_map.mp hx;have heh:y=x.1:=Zx hiz
        exact ((G'.restrictComp_sameCycle_iff q₁ hhp x).mpr ((mFL hel r₁ x.1).mp (heh▸hy))).symm)
      ha7
    obtain ⟨A₂,bF₂,hbv,hcd,ham,haj,hbk,hcf,hd4⟩:=
     hF q₂ hhy (by
      have hm:r₂.1∈fL S.face d:=by rw[hdn];exact Kf _ (List.mem_append_right _ (Kf _ (ZH hhz)))
      exact ((mFL S.face d r₂.1).mp hm).symm.trans hd)
      (fun x=>by
       rw[if_neg hdz.symm];constructor
       ·intro hx
        have hjf:=(G'.restrictComp_sameCycle_iff q₂ hhy x).mp hx.symm
        have hm:x.1.1∈(fL hel r₂).map Subtype.val:=
         Ke ((mFL hel r₂ x.1).mpr hjf)
        rwa [he9] at hm
       ·intro hx
        rw[← he9] at hx;obtain ⟨y,hy,hiz⟩:=List.mem_map.mp hx;have heh:y=x.1:=Zx hiz
        exact ((G'.restrictComp_sameCycle_iff q₂ hhy x).mpr ((mFL hel r₂ x.1).mp (heh▸hy))).symm)
      ha7
    let S₁ : SDMap T L:={ toCMap:=G₁,lbl:=fun x=>S.lbl x.1.1,lbl_rev:=fun x=>S.lbl_rev x.1.1,root:=hhp,bdryF:=bF₁,hconn:=G'.restrictComp_hconn q₁,hgenus:=hb4,hrel:=ha9 };let S₂ : SDMap T L:={ toCMap:=G₂,lbl:=fun x=>S.lbl x.1.1,lbl_rev:=fun x=>S.lbl_rev x.1.1,root:=hhy,bdryF:=bF₂,hconn:=G'.restrictComp_hconn q₂,hgenus:=hbv,hrel:=hcd };have hS1_C:S₁.toCMap=G₁:=rfl;have hS2_C:S₂.toCMap=G₂:=rfl;have hS1_r:S₁.root=hhp:=rfl;have hS2_r:S₂.root=hhy:=rfl;have hS1_l:S₁.lbl=fun x=>S.lbl x.1.1:=rfl;have hS2_l:S₂.lbl=fun x=>S.lbl x.1.1:=rfl;have hF1_pos:0 < nO G₁.face:=Fintype.card_pos_iff.mpr ⟨mO G₁.face hhp⟩;have hF2_pos:0 < nO G₂.face:=Fintype.card_pos_iff.mpr ⟨mO G₂.face hhy⟩;have hF_sum:nO G₁.face+nO G₂.face=nO S.face+1:=(by have h1:nO G'.face=nO S.face+1:=hjd;have h2:nO G₁.face+nO G₂.face=nO G'.face:=hfq;omega);have hD1_pos:0 < Fintype.card G₁.D:=Fintype.card_pos_iff.mpr ⟨hhp⟩;have hD2_pos:0 < Fintype.card G₂.D:=Fintype.card_pos_iff.mpr ⟨hhy⟩;have hD_sum:Fintype.card G₁.D+Fintype.card G₂.D=Fintype.card G'.D:=hau;have hbc:Fintype.card G'.D+2=Fintype.card S.D:=hcn
    have he1:nO S₁.face*(Fintype.card S₁.D+1)+Fintype.card S₁.D < m:=by
     have:nO S₁.face=nO G₁.face:=rfl
     have:Fintype.card S₁.D=Fintype.card G₁.D:=rfl
     exact lt_of_lt_of_le (Qz hda (by
      by_cases hip:nO S₁.face < nO S.face
      ·exact Or.inl ⟨hip,by omega⟩
      ·exact Or.inr ⟨by omega,by omega⟩)) hm
    have hg9:nO S₂.face*(Fintype.card S₂.D+1)+Fintype.card S₂.D < m:=by
     have:nO S₂.face=nO G₂.face:=rfl
     have:Fintype.card S₂.D=Fintype.card G₂.D:=rfl
     exact lt_of_lt_of_le (Qz hda (by
      by_cases hip:nO S₂.face < nO S.face
      ·exact Or.inl ⟨hip,by omega⟩
      ·exact Or.inr ⟨by omega,by omega⟩)) hm
    have hby:A₁.card+A₂.card=A.card:=by
     let f1:O G₁.face→O S.face:=fun q=>mO S.face q.out.1.1;let f2:O G₂.face→O S.face:=fun q=>mO S.face q.out.1.1
     have hdv : ∀ q∈A₁,f1 q∈A:=fun q hq=>
      (har q.out).mp (by rwa [show mO G₁.face q.out=q from Zi q])
     have her : ∀ q∈A₂,f2 q∈A:=fun q hq=>
      (ham q.out).mp (by rwa [show mO G₂.face q.out=q from Zi q])
     have hcx:Set.InjOn f1 A₁:=fun a ha b hb hab=>by
      have hde:S.face.SameCycle a.out.1.1 b.out.1.1:=Zh hab
      have hhn : ¬ S.face.SameCycle a.out.1.1 d:=fun h=>hcq (by
       have:mO S.face a.out.1.1=mO S.face S.root:=Zg (h.trans hd)
       exact this▸hdv a ha)
      have he0:(fL G₁.face a.out).map (fun z=>z.1.1)=fL S.face a.out.1.1:=(by rw[show (fL G₁.face a.out).map (fun z=>z.1.1)=((fL G₁.face a.out).map Subtype.val).map Subtype.val from (Ka).symm,G'.restrictComp_faceList_map q₁ a.out,hag a.out.1 hhn]);have hia:b.out.1.1∈(fL G₁.face a.out).map (fun z=>z.1.1):=(by rw[he0];exact (mFL S.face a.out.1.1 b.out.1.1).mpr hde);obtain ⟨z,hz,hja⟩:=List.mem_map.mp hia;have hep:z=b.out:=Zx (Zx hja);have h1:mO G₁.face a.out=mO G₁.face b.out:=Zg ((mFL G₁.face a.out b.out).mp (hep▸hz));exact (Zi a).symm.trans (h1.trans (Zi b))
     have hc6:Set.InjOn f2 A₂:=fun a ha b hb hab=>by
      have hde:S.face.SameCycle a.out.1.1 b.out.1.1:=Zh hab
      have hhn : ¬ S.face.SameCycle a.out.1.1 d:=fun h=>hcq (by
       have:mO S.face a.out.1.1=mO S.face S.root:=Zg (h.trans hd)
       exact this▸her a ha)
      have he0:(fL G₂.face a.out).map (fun z=>z.1.1)=fL S.face a.out.1.1:=(by rw[show (fL G₂.face a.out).map (fun z=>z.1.1)=((fL G₂.face a.out).map Subtype.val).map Subtype.val from (Ka).symm,G'.restrictComp_faceList_map q₂ a.out,hag a.out.1 hhn]);have hia:b.out.1.1∈(fL G₂.face a.out).map (fun z=>z.1.1):=(by rw[he0];exact (mFL S.face a.out.1.1 b.out.1.1).mpr hde);obtain ⟨z,hz,hja⟩:=List.mem_map.mp hia;have hep:z=b.out:=Zx (Zx hja);have h1:mO G₂.face a.out=mO G₂.face b.out:=Zg ((mFL G₂.face a.out b.out).mp (hep▸hz));exact (Zi a).symm.trans (h1.trans (Zi b))
     have hd0:Disjoint (A₁.image f1) (A₂.image f2):=disjoint_left.mpr fun q h1 h2=>by
      rcases mem_image.mp h1 with ⟨a,ha,rfl⟩
      rcases mem_image.mp h2 with ⟨b,hb,hab⟩
      have hde:S.face.SameCycle b.out.1.1 a.out.1.1:=Zh hab
      have hhn : ¬ S.face.SameCycle a.out.1.1 d:=fun h=>hcq (by
       have:mO S.face a.out.1.1=mO S.face S.root:=Zg (h.trans hd)
       exact this▸hdv a ha)
      have he0:(fL G₁.face a.out).map (fun z=>z.1.1)=fL S.face a.out.1.1:=(by rw[show (fL G₁.face a.out).map (fun z=>z.1.1)=((fL G₁.face a.out).map Subtype.val).map Subtype.val from (Ka).symm,G'.restrictComp_faceList_map q₁ a.out,hag a.out.1 hhn]);have hia:b.out.1.1∈(fL G₁.face a.out).map (fun z=>z.1.1):=(by rw[he0];exact (mFL S.face a.out.1.1 b.out.1.1).mpr hde.symm);obtain ⟨z,_,hja⟩:=List.mem_map.mp hia
      have:z.1=b.out.1:=Zx hja
      exact hdz (z.2.symm.trans (by rw[this];exact b.out.2))
     have hb9:A₁.image f1∪A₂.image f2=A:=by
      ext q;constructor
      ·intro hq;rcases mem_union.mp hq with h1 | h2
       ·rcases mem_image.mp h1 with ⟨a,ha,rfl⟩;exact hdv a ha
       ·rcases mem_image.mp h2 with ⟨b,hb,rfl⟩;exact her b hb
      ·intro hq
       have het:q.out≠d∧q.out≠S.rev d:=
        ⟨fun h=>hcq (by have h1:mO S.face S.root=q:=(Zg hd.symm).trans (by rw[← h];exact Zi q);rwa [h1]),
         fun h=>hcq (by have h1:mO S.face S.root=q:=(Zg hiq.symm).trans (by rw[← h];exact Zi q);rwa [h1])⟩
       have hhn : ¬ S.face.SameCycle q.out d:=fun h=>hcq (by
        have h1:mO S.face S.root=q:=(Zg (h.trans hd).symm).trans (Zi q)
        rwa [h1])
       rcases ha7 ⟨q.out,het⟩ with hh0 | hhe
       ·apply mem_union_left
        let x:G₁.D:=⟨⟨q.out,het⟩,hh0⟩;refine mem_image.mpr ⟨mO G₁.face x,(har x).mpr (by change mO S.face q.out∈A;rwa [show mO S.face q.out=q from Zi q]),?_⟩
        have hdq:G₁.face.SameCycle (mO G₁.face x).out x:=Zh (Zi (mO G₁.face x));have he0:(fL G₁.face x).map (fun z=>z.1.1)=fL S.face x.1.1:=(by rw[show (fL G₁.face x).map (fun z=>z.1.1)=((fL G₁.face x).map Subtype.val).map Subtype.val from (Ka).symm,G'.restrictComp_faceList_map q₁ x,hag x.1 hhn]);have hia:(mO G₁.face x).out.1.1∈fL S.face x.1.1:=(by rw[← he0];exact Ke ((mFL G₁.face x _).mpr hdq.symm));exact (Zg ((mFL S.face x.1.1 _).mp hia).symm).trans (Zi q)
       ·apply mem_union_right
        let x:G₂.D:=⟨⟨q.out,het⟩,hhe⟩;refine mem_image.mpr ⟨mO G₂.face x,(ham x).mpr (by change mO S.face q.out∈A;rwa [show mO S.face q.out=q from Zi q]),?_⟩
        have hdq:G₂.face.SameCycle (mO G₂.face x).out x:=Zh (Zi (mO G₂.face x));have he0:(fL G₂.face x).map (fun z=>z.1.1)=fL S.face x.1.1:=(by rw[show (fL G₂.face x).map (fun z=>z.1.1)=((fL G₂.face x).map Subtype.val).map Subtype.val from (Ka).symm,G'.restrictComp_faceList_map q₂ x,hag x.1 hhn]);have hia:(mO G₂.face x).out.1.1∈fL S.face x.1.1:=(by rw[← he0];exact Ke ((mFL G₂.face x _).mpr hdq.symm));exact (Zg ((mFL S.face x.1.1 _).mp hia).symm).trans (Zi q)
     rw[← hb9,card_union_of_disjoint hd0,card_image_of_injOn hcx,card_image_of_injOn hc6]
    have hfront_le:(fS G₁ A₁).card+(fS G₂ A₂).card≤(fS S.toCMap A).card:=by
     let hg4:G₁.D→S.D:=fun x=>x.1.1;let hfz:G₂.D→S.D:=fun x=>x.1.1
     have hev:(fS G₁ A₁).image hg4⊆fS S.toCMap A:=fun z hz=>by
      rcases mem_image.mp hz with ⟨x,hx,rfl⟩
      obtain ⟨_,h1,h2⟩:=mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_univ _,fun h=>h1 ((har x).mpr h),(by
       have h':=(har (G₁.rev x)).mp h2;have he:(G₁.rev x).1.1=S.rev x.1.1:=rfl
       rwa [he] at h')⟩
     have hdr:(fS G₂ A₂).image hfz⊆fS S.toCMap A:=fun z hz=>by
      rcases mem_image.mp hz with ⟨x,hx,rfl⟩
      obtain ⟨_,h1,h2⟩:=mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_univ _,fun h=>h1 ((ham x).mpr h),(by
       have h':=(ham (G₂.rev x)).mp h2;have he:(G₂.rev x).1.1=S.rev x.1.1:=rfl
       rwa [he] at h')⟩
     have hd0:Disjoint ((fS G₁ A₁).image hg4) ((fS G₂ A₂).image hfz):=
      disjoint_left.mpr fun z h1 h2=>by
       rcases mem_image.mp h1 with ⟨x1,_,rfl⟩
       rcases mem_image.mp h2 with ⟨x2,_,hx⟩
       have:x1.1=x2.1:=Zx hx.symm
       exact hdz (x1.2.symm.trans (by rw[this];exact x2.2))
     have hhi:=card_le_card (Finset.union_subset hev hdr)
     rw[card_union_of_disjoint hd0,
      card_image_of_injective (fS G₁ A₁) (fun a b h=>Zx (Zx h)),
      card_image_of_injective (fS G₂ A₂) (fun a b h=>Zx (Zx h))] at hhi
     exact hhi
    have hbb:(fL S₁.face hhp).map S₁.lbl=t₁.map S.lbl:=by
     have:(fL G₁.face hhp).map (fun z=>z.1.1)=t₁:=by rw[show (fL G₁.face hhp).map (fun z=>z.1.1)=((fL G₁.face hhp).map Subtype.val).map Subtype.val from (Ka).symm,G'.restrictComp_faceList_map q₁ hhp,hfu]
     change (fL G₁.face hhp).map (fun z=>S.lbl z.1.1)=t₁.map S.lbl;rw[← this,Ka];rfl
    have hb6:(fL S₂.face hhy).map S₂.lbl=t₂.map S.lbl:=by
     have:(fL G₂.face hhy).map (fun z=>z.1.1)=t₂:=by rw[show (fL G₂.face hhy).map (fun z=>z.1.1)=((fL G₂.face hhy).map Subtype.val).map Subtype.val from (Ka).symm,G'.restrictComp_faceList_map q₂ hhy,he9]
     change (fL G₂.face hhy).map (fun z=>S.lbl z.1.1)=t₂.map S.lbl;rw[← this,Ka];rfl
    set w₁:=fW S₁.face S₁.lbl hhp;set w₂:=fW S₂.face S₂.lbl hhy;set c:=FreeGroup.mk [S.lbl d]
    have heu:fW S.face S.lbl d=c*w₁*c⁻¹*w₂:=by
     unfold fW;rw[hdn];simp only [ZY,ZZ]
     rw[show S.lbl d :: (t₁.map S.lbl ++ S.lbl (S.rev d) :: t₂.map S.lbl) =
      [S.lbl d] ++ t₁.map S.lbl ++ [S.lbl (S.rev d)] ++ t₂.map S.lbl by simp]
     simp only [fGma,S.lbl_rev d,mSil,← hbb,← hb6];rfl
    obtain ⟨g_rd,hc3⟩:=fWc S.face S.lbl hd
    have hj : ∃ g:F,fW S.face S.lbl S.root=g*(c*w₁*c⁻¹*w₂)*g⁻¹:=
     ⟨g_rd,by rw[hc3,heu]⟩
    obtain ⟨Ms₁,hR,hbp,hbo,hfw⟩:=ih _ he1 S₁ A₁ le_rfl hbz ha8 hdt;obtain ⟨Ms₂,hac,hcw,hcm,hg6⟩:=ih _ hg9 S₂ A₂ le_rfl hbk hcf hd4
    have h8 : ∀ MsA MsB:List (VCMap T L),(∀ M'∈MsA,1≤M'.area)→(∀ M'∈MsB,1≤M'.area)→
     ∀ M'∈MsA ++ MsB,1≤M'.area:=fun _ _ ha hb M' hia=>
     (List.mem_append.mp hia).elim (ha M') (hb M')
    have hS1_F:nO S₁.face=nO G₁.face:=rfl;have hS2_F:nO S₂.face=nO G₂.face:=rfl;have hE : ∀ (qi:Comp hfh hel)
     (bFi:O (G'.rC qi).face)
     (ri:(G'.rC qi).D) (hU:S.face.SameCycle ri.1.1 S.root)
     (hhs : ∀ x:(G'.rC qi).D,mO (G'.rC qi).face x=bFi↔
      (if mO S.face S.root=S.bdryF∨¬ (∃ y:(G'.rC qi).D,mO S.face y.1.1=S.bdryF)
       then (G'.rC qi).face.SameCycle x ri else mO S.face x.1.1=S.bdryF)),
     mO S.face S.root≠S.bdryF→(∃ y:(G'.rC qi).D,mO S.face y.1.1=S.bdryF)→
     ∃ g:F,fW S.face S.lbl S.bdryF.out=g*fW (G'.rC qi).face (fun x=>S.lbl x.1.1) bFi.out*g⁻¹:=
     fun qi bFi ri _ hhs hne hiv=>by
      let bG:(G'.rC qi).D:=bFi.out;have hin:mO S.face bG.1.1=S.bdryF:=by have h1:=(hhs bG).mp (Zi bFi);rwa [if_neg (by rintro (h | h);exact hne h;exact h hiv)] at h1
      have hea : ¬ S.face.SameCycle bG.1.1 d:=fun h=>
       hne ((Zg (h.trans hd)).symm.trans hin)
      have he0:(fL (G'.rC qi).face bG).map (fun z=>z.1.1)=fL S.face bG.1.1:=by rw[show (fL (G'.rC qi).face bG).map (fun z=>z.1.1)=((fL (G'.rC qi).face bG).map Subtype.val).map Subtype.val from (Ka).symm,G'.restrictComp_faceList_map qi bG,hag bG.1 hea]
      have hdc:fW (G'.rC qi).face (fun z=>S.lbl z.1.1) bG=fW S.face S.lbl bG.1.1:=by
       unfold fW;congr 1;rw[← he0];induction (fL (G'.rC qi).face bG) with | nil=>rfl | cons a as ih'=>simp only [ZY,ih']
      obtain ⟨g,hg⟩:=fWc S.face S.lbl (Zh (hin.trans (Zi S.bdryF).symm));exact ⟨g,by rw[hdc,hg]⟩
    by_cases hh6:mO S.face S.root=S.bdryF
    ·have hhm:mO S₁.face S₁.root=S₁.bdryF:=(has hhp).mpr (by rw[if_pos (Or.inl hh6)])
     have hht:mO S₂.face S₂.root=S₂.bdryF:=(haj hhy).mpr (by rw[if_pos (Or.inl hh6)]);simp only [if_pos hhm,List.nil_append,Nat.sub_zero] at hfw;simp only [if_pos hht,List.nil_append,Nat.sub_zero] at hg6;obtain ⟨g1,hje⟩:=fWc S₁.face S₁.lbl (Zh (hhm.trans (Zi S₁.bdryF).symm));obtain ⟨g2,hjh⟩:=fWc S₂.face S₂.lbl (Zh (hht.trans (Zi S₂.bdryF).symm));have hbq:w₁=g1⁻¹*fW S₁.face S₁.lbl S₁.bdryF.out*g1⁻¹⁻¹:=(by rw[hje];change w₁=g1⁻¹*(g1*w₁*g1⁻¹)*g1⁻¹⁻¹;group);have hcb:w₂=g2⁻¹*fW S₂.face S₂.lbl S₂.bdryF.out*g2⁻¹⁻¹:=(by rw[hjh];change w₂=g2⁻¹*(g2*w₂*g2⁻¹)*g2⁻¹⁻¹;group);have hdm:=(hfw.of_conj_eq ⟨g1⁻¹,hbq⟩).conj c;have hd3:=hg6.of_conj_eq ⟨g2⁻¹,hcb⟩;have hff:=hdm.mul hd3
     have hk:(nO S₁.face-1-A₁.card)+(nO S₂.face-1-A₂.card) =
      nO S.face-1-A.card:=by
      have h1:A₁.card < nO G₁.face:=by
       have:=Finset.card_lt_card (show A₁⊂univ from Finset.ssubset_univ_iff.mpr (fun he=>hbz (by rw[he];exact mem_univ _)))
       rw[card_univ] at this;exact this
      have h2:A₂.card < nO G₂.face:=by
       have:=Finset.card_lt_card (show A₂⊂univ from Finset.ssubset_univ_iff.mpr (fun he=>hbk (by rw[he];exact mem_univ _)))
       rw[card_univ] at this;exact this
      omega
     obtain ⟨g_b,hgz⟩:=fWc S.face S.lbl (Zh (hh6.trans (Zi S.bdryF).symm));obtain ⟨g_r,hf0⟩:=hj
     refine ⟨Ms₁ ++ Ms₂,h8 Ms₁ Ms₂ hR hac,
      by simp[Kh,hbp,hcw,hby],
      by simp[Kh];change (Ms₁.map VCMap.perim).sum≤(fS G₁ A₁).card at hbo;change (Ms₂.map VCMap.perim).sum≤(fS G₂ A₂).card at hcm;omega,?_⟩
     simp only [if_pos hh6,List.nil_append,ZZ,Nat.sub_zero];have hck:fW S.face S.lbl S.bdryF.out=(g_b*g_r)*(c*w₁*c⁻¹*w₂)*(g_b*g_r)⁻¹:=(by rw[hgz,hf0];group);have hdf:SP T (c*w₁*c⁻¹*w₂) (nO S.face-1-A.card) (Ms₁.map VCMap.bdry ++ Ms₂.map VCMap.bdry):=hk▸hff;exact hdf.of_conj_eq ⟨g_b*g_r,hck⟩
    ·have hct:S.bdryF.out≠d∧S.bdryF.out≠S.rev d:=
      ⟨fun h=>hh6 (by rw[← Zi S.bdryF,h];exact Zg hd.symm),
       fun h=>hh6 (by rw[← Zi S.bdryF,h];exact Zg hiq.symm)⟩
     rcases ha7 ⟨S.bdryF.out,hct⟩ with hb_in1 | hb_in2
     ·have hgn : ∃ y:G₁.D,mO S.face y.1.1=S.bdryF:=⟨⟨⟨S.bdryF.out,hct⟩,hb_in1⟩,Zi _⟩
      have hdd : ¬ ∃ y:G₂.D,mO S.face y.1.1=S.bdryF:=by
       rintro ⟨y,hy⟩;have hde:S.face.SameCycle S.bdryF.out y.1.1:=Zh ((Zi S.bdryF).trans hy.symm);have hhn : ¬ S.face.SameCycle S.bdryF.out d:=fun h=>hh6 ((Zg (h.trans hd)).symm.trans (Zi S.bdryF));let b1:G₁.D:=⟨⟨S.bdryF.out,hct⟩,hb_in1⟩;have he0:(fL G₁.face b1).map (fun z=>z.1.1)=fL S.face b1.1.1:=(by rw[show (fL G₁.face b1).map (fun z=>z.1.1)=((fL G₁.face b1).map Subtype.val).map Subtype.val from (Ka).symm,G'.restrictComp_faceList_map q₁ b1,hag b1.1 hhn]);have hia:y.1.1∈(fL G₁.face b1).map (fun z=>z.1.1):=(by rw[he0];exact (mFL S.face b1.1.1 y.1.1).mpr hde);obtain ⟨z,_,hja⟩:=List.mem_map.mp hia;exact hdz (z.2.symm.trans (by rw[show z.1=y.1 from Zx hja];exact y.2))
      have hf5:mO S₁.face S₁.root≠S₁.bdryF:=fun heq=>by
       have:mO G₁.face hhp=bF₁:=heq
       have h1:=(has hhp).mp this;rw[if_neg (by rintro (h | h);exact hh6 h;exact h hgn)] at h1
       exact hh6 ((Zg (by
        have hm:r₁.1∈fL S.face d:=by rw[hdn];exact Kf _ (List.mem_append_left _ (ZH hif))
        exact ((mFL S.face d r₁.1).mp hm).symm.trans hd)).symm.trans h1)
      have hht:mO S₂.face S₂.root=S₂.bdryF:=(by exact (haj hhy).mpr (by rw[if_pos (Or.inr hdd)]));simp only [if_neg hf5,List.cons_append,List.nil_append] at hfw;simp only [if_pos hht,List.nil_append,Nat.sub_zero] at hg6
      obtain ⟨gb1,hfo⟩:=hE q₁ bF₁ hhp (by
       have hm:r₁.1∈fL S.face d:=by rw[hdn];exact Kf _ (List.mem_append_left _ (ZH hif))
       exact ((mFL S.face d r₁.1).mp hm).symm.trans hd) has hh6 hgn
      obtain ⟨g2,hjh⟩:=fWc S₂.face S₂.lbl (Zh (hht.trans (Zi S₂.bdryF).symm));have hdm:=hfw.of_conj_eq ⟨gb1,hfo⟩;have hcb:w₂=g2⁻¹*fW S₂.face S₂.lbl S₂.bdryF.out*g2⁻¹⁻¹:=(by rw[hjh];change w₂=g2⁻¹*(g2*w₂*g2⁻¹)*g2⁻¹⁻¹;group);have hd3:=hg6.of_conj_eq ⟨g2⁻¹,hcb⟩;have hbq:w₁⁻¹=c⁻¹*(w₂*(fW S.face S.lbl d)⁻¹)*c⁻¹⁻¹:=(by rw[heu];group);have hah:SP T w₁⁻¹ (nO S₂.face-1-A₂.card)
       ((fW S.face S.lbl d)⁻¹ :: Ms₂.map VCMap.bdry):=by
       have h':=((hd3.mul (SP.singleton T (fW S.face S.lbl d)⁻¹)).append_comm).of_conj_eq ⟨c⁻¹,hbq⟩;simpa[Nat.add_zero] using h'
      have hc8:=hdm.subst_head hah
      have hk:(nO S₁.face-1-A₁.card-1)+(nO S₂.face-1-A₂.card) =
       nO S.face-1-A.card-1:=by
       have hcc:A₁.card+1 < nO G₁.face:=by
        have hb0:mO G₁.face hhp≠bF₁:=hf5
        have hgo:A₁⊆(Finset.univ.erase (mO G₁.face hhp)).erase bF₁:=fun q hq=>
         mem_erase.mpr ⟨fun he=>ha8 (he▸hq),mem_erase.mpr ⟨fun he=>hbz (he▸hq),mem_univ _⟩⟩
        have hc:=card_le_card hgo
        rw[card_erase_of_mem (mem_erase.mpr ⟨hb0.symm,mem_univ _⟩),
         card_erase_of_mem (mem_univ _),card_univ] at hc
        have:1 < nO G₁.face:=by
         have:=Finset.card_le_univ ({mO G₁.face hhp,bF₁} : Finset (O G₁.face))
         rw[card_pair hb0] at this;exact this
        change 1 < Fintype.card (O G₁.face) at this;change A₁.card+1 < Fintype.card (O G₁.face);omega
       have hbg:A₂.card < nO G₂.face:=by
        have:=Finset.card_lt_card (show A₂⊂univ from Finset.ssubset_univ_iff.mpr (fun he=>hbk (by rw[he];exact mem_univ _)))
        rw[card_univ] at this;exact this
       omega
      refine ⟨Ms₂ ++ Ms₁,h8 Ms₂ Ms₁ hac hR,
       by simp[Kh,hbp,hcw];omega,
       by simp[Kh];change (Ms₁.map VCMap.perim).sum≤(fS G₁ A₁).card at hbo;change (Ms₂.map VCMap.perim).sum≤(fS G₂ A₂).card at hcm;omega,?_⟩
      simp only [if_neg hh6,List.cons_append,ZZ];have hbw:(fW S.face S.lbl S.root)⁻¹=g_rd*(fW S.face S.lbl d)⁻¹*g_rd⁻¹:=(by rw[hc3];group);exact (hk▸hc8).conj_head ⟨g_rd,hbw⟩
     ·have hf7 : ∃ y:G₂.D,mO S.face y.1.1=S.bdryF:=⟨⟨⟨S.bdryF.out,hct⟩,hb_in2⟩,Zi _⟩
      have hey : ¬ ∃ y:G₁.D,mO S.face y.1.1=S.bdryF:=by
       rintro ⟨y,hy⟩;have hde:S.face.SameCycle S.bdryF.out y.1.1:=Zh ((Zi S.bdryF).trans hy.symm);have hhn : ¬ S.face.SameCycle S.bdryF.out d:=fun h=>hh6 ((Zg (h.trans hd)).symm.trans (Zi S.bdryF));let b2:G₂.D:=⟨⟨S.bdryF.out,hct⟩,hb_in2⟩;have he0:(fL G₂.face b2).map (fun z=>z.1.1)=fL S.face b2.1.1:=(by rw[show (fL G₂.face b2).map (fun z=>z.1.1)=((fL G₂.face b2).map Subtype.val).map Subtype.val from (Ka).symm,G'.restrictComp_faceList_map q₂ b2,hag b2.1 hhn]);have hia:y.1.1∈(fL G₂.face b2).map (fun z=>z.1.1):=(by rw[he0];exact (mFL S.face b2.1.1 y.1.1).mpr hde);obtain ⟨z,_,hja⟩:=List.mem_map.mp hia;exact hdz (y.2.symm.trans (by rw[← show z.1=y.1 from Zx hja];exact z.2))
      have hgk:mO S₂.face S₂.root≠S₂.bdryF:=fun heq=>by
       have:mO G₂.face hhy=bF₂:=heq
       have h1:=(haj hhy).mp this;rw[if_neg (by rintro (h | h);exact hh6 h;exact h hf7)] at h1
       exact hh6 ((Zg (by
        have hm:r₂.1∈fL S.face d:=by rw[hdn];exact Kf _ (List.mem_append_right _ (Kf _ (ZH hhz)))
        exact ((mFL S.face d r₂.1).mp hm).symm.trans hd)).symm.trans h1)
      have hhm:mO S₁.face S₁.root=S₁.bdryF:=(by exact (has hhp).mpr (by rw[if_pos (Or.inr hey)]));simp only [if_pos hhm,List.nil_append,Nat.sub_zero] at hfw;simp only [if_neg hgk,List.cons_append,List.nil_append] at hg6
      obtain ⟨gb2,hgf⟩:=hE q₂ bF₂ hhy (by
       have hm:r₂.1∈fL S.face d:=by rw[hdn];exact Kf _ (List.mem_append_right _ (Kf _ (ZH hhz)))
       exact ((mFL S.face d r₂.1).mp hm).symm.trans hd) haj hh6 hf7
      obtain ⟨g1,hje⟩:=fWc S₁.face S₁.lbl (Zh (hhm.trans (Zi S₁.bdryF).symm));have hd3:=hg6.of_conj_eq ⟨gb2,hgf⟩;have hbq:w₁=g1⁻¹*fW S₁.face S₁.lbl S₁.bdryF.out*g1⁻¹⁻¹:=(by rw[hje];change w₁=g1⁻¹*(g1*w₁*g1⁻¹)*g1⁻¹⁻¹;group);have hdm:=(hfw.of_conj_eq ⟨g1⁻¹,hbq⟩).conj c;have hcb:w₂⁻¹=1*((fW S.face S.lbl d)⁻¹*(c*w₁*c⁻¹))*1⁻¹:=(by rw[heu];group);have ha6:SP T w₂⁻¹ (nO S₁.face-1-A₁.card)
       ((fW S.face S.lbl d)⁻¹ :: Ms₁.map VCMap.bdry):=by
       have h':=((SP.singleton T (fW S.face S.lbl d)⁻¹).mul hdm).of_conj_eq ⟨1,hcb⟩;simpa[Nat.zero_add] using h'
      have hc8:=hd3.subst_head ha6
      have hk:(nO S₂.face-1-A₂.card-1)+(nO S₁.face-1-A₁.card) =
       nO S.face-1-A.card-1:=by
       have hbg:A₂.card+1 < nO G₂.face:=by
        have hb0:mO G₂.face hhy≠bF₂:=hgk
        have hgo:A₂⊆(Finset.univ.erase (mO G₂.face hhy)).erase bF₂:=fun q hq=>
         mem_erase.mpr ⟨fun he=>hcf (he▸hq),mem_erase.mpr ⟨fun he=>hbk (he▸hq),mem_univ _⟩⟩
        have hc:=card_le_card hgo
        rw[card_erase_of_mem (mem_erase.mpr ⟨hb0.symm,mem_univ _⟩),
         card_erase_of_mem (mem_univ _),card_univ] at hc
        have:1 < nO G₂.face:=by
         have:=Finset.card_le_univ ({mO G₂.face hhy,bF₂} : Finset (O G₂.face))
         rw[card_pair hb0] at this;exact this
        change 1 < Fintype.card (O G₂.face) at this;change A₂.card+1 < Fintype.card (O G₂.face);omega
       have hcc:A₁.card < nO G₁.face:=by
        have:=Finset.card_lt_card (show A₁⊂univ from Finset.ssubset_univ_iff.mpr (fun he=>hbz (by rw[he];exact mem_univ _)))
        rw[card_univ] at this;exact this
       omega
      refine ⟨Ms₁ ++ Ms₂,h8 Ms₁ Ms₂ hR hac,
       by simp[Kh,hbp,hcw,hby],
       by simp[Kh];change (Ms₁.map VCMap.perim).sum≤(fS G₁ A₁).card at hbo;change (Ms₂.map VCMap.perim).sum≤(fS G₂ A₂).card at hcm;omega,?_⟩
      simp only [if_neg hh6,List.cons_append,ZZ];have hbw:(fW S.face S.lbl S.root)⁻¹=g_rd*(fW S.face S.lbl d)⁻¹*g_rd⁻¹:=(by rw[hc3];group);exact (hk▸hc8).conj_head ⟨g_rd,hbw⟩
   ·push Not at hci
    by_cases hc4 : ∀ q:O S.face,q∉A→q=mO S.face S.root
    ·have hh6:S.bdryF=mO S.face S.root:=hc4 S.bdryF hbe
     obtain ⟨M,hcz,heo,hbt⟩:=toVCMap S A hh6 hcq hc4 hci;simp only [if_pos hh6.symm,List.nil_append,Nat.sub_zero]
     by_cases h0:M.area=0
     ·refine ⟨[],by simp,by simp[hcz.symm.trans h0],by simp,?_⟩
      have hi5:M.bdry=1:=by
       obtain ⟨l,_,hp,hl⟩:=M.toFac
       have:l=[]:=List.eq_nil_of_length_eq_zero (hl.trans h0)
       rw[← hp,this];rfl
      have hjf:S.face.SameCycle S.root S.bdryF.out:=Zh (hh6.symm.trans (Zi S.bdryF).symm);obtain ⟨g,hg⟩:=fWc S.face S.lbl hjf
      have hdb:A=Finset.univ.erase (mO S.face S.root):=by
       ext q;simp only [mem_erase,mem_univ,and_true]
       exact ⟨fun hq he=>hcq (he▸hq),fun hn=>by by_contra ha;exact hn (hc4 q ha)⟩
      have hes:nO S.face-1-A.card=0:=(by rw[hdb,card_erase_of_mem (mem_univ _),card_univ];unfold nO;omega);rw[hes,hg,← heo,hi5];simpa using (SP.one T)
     ·refine ⟨[M],by simp;omega,by simp[hcz],by simpa using hbt,?_⟩
      have hdb:A=Finset.univ.erase (mO S.face S.root):=by
       ext q;simp only [mem_erase,mem_univ,and_true]
       exact ⟨fun hq he=>hcq (he▸hq),fun hn=>by by_contra ha;exact hn (hc4 q ha)⟩
      have hes:nO S.face-1-A.card=0:=(by rw[hdb,card_erase_of_mem (mem_univ _),card_univ];unfold nO;omega);rw[hes];have hjf:S.face.SameCycle S.root S.bdryF.out:=Zh (hh6.symm.trans (Zi S.bdryF).symm);obtain ⟨g,hg⟩:=fWc S.face S.lbl hjf;exact (SP.singleton T M.bdry).of_conj_eq ⟨g,by rw[hg,heo]⟩
    ·push Not at hc4
     obtain ⟨q,hh9,hgw⟩:=hc4;obtain ⟨d₁,d₂,hjg,hf1,hew,hrel⟩:=qX hdu hh9 hgw;have hef : ¬ S.face.SameCycle d₁ d₂:=fun h=>hew (Zg (h.symm.trans hjg))
     rcases hrel with rfl | hsc_v
     ·
      exact sC4 S A hm hcq hbe hdu hda haa d₁ hjg hf1 hew hef ih
     ·
      exact sC5 S A hm hcq hbe hdu hda d₁ d₂ hjg hf1 hew hef hsc_v ih
end SDMap
open SDMap
lemma qJ {T:Finset F} {L : ℕ} (M:VCMap T L)
 (harea: 1 ≤ M.area) (R : ℕ)
 (hR : ∀ q:O M.face,dD M.toCMap M.hconn (mO M.face M.outer) q≤R) :
 ∃ (het hek C:Finset (O M.face)),
  Disjoint het hek∧Disjoint het C∧Disjoint hek C∧
  het∪hek∪C=M.innerFaces∧
  3*het.card≤2*M.area+2∧
  3*hek.card≤2*M.area+2∧
  C.card≤2*R∧
  ((SDMap.OC M.toCMap het M.outer∧
   (SDMap.fS M.toCMap het).card≤L*C.card+2∧
   hek.card≤2*M.area / 3+1)∨
   (SDMap.OC M.toCMap hek M.outer∧
    (SDMap.fS M.toCMap hek).card≤L*C.card+2∧
    het.card≤2*M.area / 3+1)∨
   (SDMap.OC M.toCMap het M.outer∧
    SDMap.OC M.toCMap hek M.outer∧
    (SDMap.fS M.toCMap het).card+(SDMap.fS M.toCMap hek).card≤
     M.perim+L*C.card+2)):=by
 classical
 let G:=M.toCMap;let r0:O G.face:=mO G.face M.outer;let B:=bM G;have haz:nC B.rev B.face=1:=by exact (bNc G).trans M.hconn
 have hah:nO B.face+nO (B.rev.trans B.face)=Fintype.card B.D / 2+2:=
  bHg G M.hgenus
 obtain ⟨BT,haf,hX,hN⟩:=baryTree G M.hconn r0;let E:={ e:B.D // ¬ BT.isTreeEdge e };let hdd:E→E:=fun e=>⟨B.rev e.1,fun h=>e.2 ((BT.isTreeEdge_rev e.1).mp h)⟩;let hfb:E→O B.face:=fun e=>mO B.face e.1;let hd6:E→O B.face:=fun e=>mO B.face (B.rev e.1)
 let hbz:E→O B.face→O B.face→Prop:=fun e p q=>
  ∃ d:B.D,¬ BT.isTreeEdge d∧d≠e.1∧d≠B.rev e.1∧mO B.face d=p∧mO B.face (B.rev d)=q
 let hc1:E→Finset (O B.face):=fun e=>
  Finset.univ.filter fun t=>ReflTransGen (hbz e) (hd6 e) t
 have hbf : ∀ d:B.D,fN B.face d=3:=fun d=>by
  have h3:(B.face ^ 3) d=d:=(by cases d <;> rfl);have h1:B.face d≠d:=(by cases d <;> intro h <;> cases h);have h2:(B.face ^ 2) d≠d:=by cases d <;> intro h <;> cases h
  have hew:fN B.face d≤3:=by
   classical
   unfold fN;convert Nat.find_min' (qF B.face d) (show 0 < 3∧(B.face ^ 3) d=d from ⟨by decide,h3⟩)
  have hdh:=Qo B.face d;have hcx:fN B.face d≠1:=fun h=>h1 ((q3 B.face d).mp h);have hcy:fN B.face d≠2:=fun h=>h2 (by rw[← h];exact Qn B.face d);omega
 have hbx : ∀ t:O B.face,(Finset.univ.filter fun e:E=>hfb e=t).card≤3:=fun t=>by
  have hcq:(Finset.univ.filter fun e:E=>hfb e=t).image Subtype.val⊆(fL B.face t.out).toFinset:=by
   intro d hd;rcases mem_image.mp hd with ⟨e,he,rfl⟩
   rw[List.mem_toFinset,mFL];exact Zh ((Zi t).trans (mem_filter.mp he).2.symm)
  have h1:=card_le_card hcq
  rw[card_image_of_injective _ Subtype.val_injective,
   Ks (fLn B.face t.out),fLl,hbf] at h1
  exact h1
 have hP : ∀ p q:O B.face,
  ReflTransGen (fun a b=>∃ d:B.D,¬ BT.isTreeEdge d∧mO B.face d=a∧mO B.face (B.rev d)=b) p q:=
  fun p q=>by
   have h:=dTc B BT haz p q
   induction h with
   | refl=>exact Z9
   | tail _ hs ih=>cases hs with | step d hen=>exact ih.tail ⟨d,hen,rfl,rfl⟩
 have hc5 : ∀ d:B.D,mO (vO B) d≠mO (vO B) (B.rev d):=fun d h=>by
  let hc3:O (vO B)→O (G.rev.trans G.face)⊕O G.rev⊕O G.face:=
   Quotient.lift (bV G) fun a b ⟨k,hk⟩=>by
    have hfk : ∀ x:Bary G.D,bV G ((vO B)⁻¹ x)=bV G x:=fun x=>by
     have:=bVs G ((vO B)⁻¹ x)
     have hi:(vO B) ((vO B)⁻¹ x)=x:=Zv _ x;change bV G ((vO B) ((vO B)⁻¹ x))=_ at this;rw[hi] at this;exact this.symm
    have hp : ∀ n : ℤ,∀ x:Bary G.D,bV G (((vO B) ^ n) x)=bV G x:=fun n=>by
     induction n using Int.induction_on with
     | zero=>intro _;rfl
     | succ n ih=>intro x;rw[zpow_add_one];change bV G ((vO B ^ (n : ℤ)) (vO B x))=_;rw[ih (vO B x)];exact bVs G x
     | pred n ih=>intro x;rw[zpow_sub_one];change bV G ((vO B ^ (-(n : ℤ))) ((vO B)⁻¹ x))=_;rw[ih ((vO B)⁻¹ x)];exact hfk x
    have:=hp k a;rw[hk] at this;exact this.symm
  have hfh:bV G d=bV G (B.rev d):=Zz hc3 h
  cases d <;> simp only [bV,B,bM,bR] at hfh <;> cases hfh
 have hak : ∀ e:E,∃ (Lside:B.D→Prop) (k : ℕ) (hk: 2 ≤ k) (γ : Fin k→B.D),
  γ ⟨0,by omega⟩=e.1∧
  (∀ i:Fin k,i.1≠0→BT.isTreeEdge (γ i))∧
  (∀ i:Fin k,mO (vO B) (γ i)∈BT.ancList (mO (vO B) e.1)∨
   mO (vO B) (γ i)∈BT.ancList (mO (vO B) (B.rev e.1)))∧
  (∀ d:B.D,Lside (B.face d)↔Lside d)∧
  (∀ d:B.D,¬ BT.isTreeEdge d→d≠e.1→d≠B.rev e.1→(Lside (B.rev d)↔Lside d))∧
  (∀ d:B.D,(∀ i:Fin k,d≠γ i∧d≠B.rev (γ i))→(Lside (B.rev d)↔Lside d))∧
  (∀ i:Fin k,SameCycle (B.rev.trans B.face) (γ i) (B.rev (γ ⟨(i.1+k-1) % k,ZP _ (by omega)⟩)))∧
  (∀ i j:Fin k,SameCycle (B.rev.trans B.face) (γ i) (γ j)→i=j)∧
  (∀ i:Fin k,Lside (γ i)∧¬ Lside (B.rev (γ i))):=fun e=>by
  obtain ⟨k,hk,γ,hγ0,hγtree,hγinj,hγnr,hγch,hγvd,hγanc⟩:=RootedTree.fundCycle_exists BT e.1 e.2 (hc5 e.1)
  have:NeZero k:=⟨by omega⟩
  have hγch' : ∀ i:Fin k,SameCycle (B.rev.trans B.face) (γ i) (B.rev (γ (i-1))):=fun i=>by
   have hfh:(i-1:Fin k)=⟨(i.1+k-1) % k,ZP _ (by omega)⟩:=by
    apply Fin.ext;simp only [Fin.val_sub];rw[Fin.val_one' (n:=k)];by_cases h0:i.1=0
    ·simp[h0,Z4 (show k-1 < k by omega),Z4 (show 1 < k by omega)]
    ·have hi1: 1≤ i.1:=by omega
     rw[Z4 (show 1 < k by omega)]
     have hc6:i.1+k-1=k+(i.1-1):=by omega
     rw[hc6,Nat.add_mod_left,Z4 (show i.1-1 < k by omega)]
     have hdv:k-1+i.1=k+(i.1-1):=by omega
     rw[hdv,Nat.add_mod_left,Z4 (show i.1-1 < k by omega)]
   rw[hfh];exact hγch i
  obtain ⟨Lside,heh,hd8,hLγ⟩:=cAc B haz hah hk γ hγinj hγnr hγch' hγvd
  have hbh : ∀ d:B.D,¬ BT.isTreeEdge d→d≠e.1→d≠B.rev e.1→(Lside (B.rev d)↔Lside d):=
   fun d hen hcx hcy=>hd8 d fun i=>by
    by_cases hfj:i.1=0
    ·have : γ i=e.1:=by rw[show i=⟨0,by omega⟩ from Fin.ext hfj,hγ0]
     rw[this];exact ⟨hcx,hcy⟩
    ·exact ⟨fun h=>hen (h▸hγtree i hfj),fun h=>hen ((BT.isTreeEdge_rev d).mp (by change BT.isTreeEdge (B.rev d);rw[h,B.rev_invol];exact hγtree i hfj))⟩
  exact ⟨Lside,k,hk,γ,hγ0,hγtree,hγanc,heh,hbh,hd8,hγch,hγvd,hLγ⟩
 have hbk : ∀ (Lside:B.D→Prop),(∀ d,Lside (B.face d)↔Lside d)→
  ∀ x y:B.D,B.face.SameCycle x y→(Lside x↔Lside y):=fun Lside heh x y hxy=>by
  obtain ⟨n,hn⟩:=pNe B.face hxy
  have hi : ∀ m : ℕ,Lside ((B.face ^ m) x)↔Lside x:=fun m=>by
   induction m with | zero=>rfl | succ m ih=>rw[ZU,Zo,heh,ih]
  exact (hi n).symm.trans (by rw[hn])
 have haa : ∀ x y:B.D,(vO B).SameCycle x y→bV G x=bV G y:=fun x y ⟨k,hk⟩=>by
  have hfk : ∀ z:Bary G.D,bV G ((vO B)⁻¹ z)=bV G z:=fun z=>by
   have:=bVs G ((vO B)⁻¹ z)
   have hi:(vO B) ((vO B)⁻¹ z)=z:=Zv _ z;change bV G ((vO B) ((vO B)⁻¹ z))=_ at this;rw[hi] at this;exact this.symm
  have hp : ∀ n : ℤ,∀ z:Bary G.D,bV G (((vO B) ^ n) z)=bV G z:=fun n=>by
   induction n using Int.induction_on with
   | zero=>intro _;rfl
   | succ n ih=>intro z;rw[zpow_add_one];change bV G ((vO B ^ (n : ℤ)) (vO B z))=_;rw[ih (vO B z)];exact bVs G z
   | pred n ih=>intro z;rw[zpow_sub_one];change bV G ((vO B ^ (-(n : ℤ))) ((vO B)⁻¹ z))=_;rw[ih ((vO B)⁻¹ z)];exact hfk z
  have:=hp k x;rw[hk] at this;exact this.symm
 have hE : ∀ (e:E) a b,ReflTransGen (hbz e) a b→ReflTransGen (hbz e) b a:=
  fun e a b h=>by
   induction h with
   | refl=>exact Z9
   | tail _ hs ih=>
    obtain ⟨d,hen,h1,h2,ha,hb⟩:=hs
    exact (Zb ⟨B.rev d,fun h'=>hen ((BT.isTreeEdge_rev d).mp h'),
     by intro he;exact h2 (by rw[← he,B.rev_invol]),
     by intro he;exact h1 (B.rev.injective he),
     hb,by rwa [B.rev_invol]⟩).trans ih
 have hB : ∀ (e:E) (Lside:B.D→Prop),
  (∀ d,Lside (B.face d)↔Lside d)→
  (∀ d,¬ BT.isTreeEdge d→d≠e.1→d≠B.rev e.1→(Lside (B.rev d)↔Lside d))→
  (Lside e.1∧¬ Lside (B.rev e.1))→
  ∀ t:O B.face,t∈hc1 e↔¬ Lside t.out:=fun e Lside heh hd8 ⟨hfi,hreL⟩ t=>by
  constructor
  ·intro ht
   have hdr:=(mem_filter.mp ht).2
   have hb0 : ∀ a b,ReflTransGen (hbz e) a b→(Lside a.out↔Lside b.out):=fun a b h=>by
    induction h with
    | refl=>rfl
    | tail _ hs ih=>
     obtain ⟨d,hen,h1,h2,ha,hb⟩:=hs;have hey:=hbk Lside heh _ _ (Zh (ha.trans (Zi _).symm));have hf2:=hbk Lside heh _ _ (Zh (hb.trans (Zi _).symm));exact ih.trans (hey.symm.trans ((hd8 d hen h1 h2).symm.trans hf2))
   rw[← hb0 _ _ hdr];exact fun h=>hreL ((hbk Lside heh _ _ (Zh (Zi (hd6 e)))).mp h)
  ·intro hfp
   have hd4 : ∀ b,ReflTransGen (fun a c=>∃ d:B.D,¬ BT.isTreeEdge d∧mO B.face d=a∧mO B.face (B.rev d)=c) (hd6 e) b→
    ¬ Lside b.out→ReflTransGen (hbz e) (hd6 e) b:=fun b h=>by
    induction h with
    | refl=>intro _;exact Z9
    | @tail m c _ hs ih=>
     intro hf1;obtain ⟨d,hen,h1,h2⟩:=hs
     by_cases hef:d=e.1
     ·have hfz:c=hd6 e:=by rw[← h2,hef]
      rw[hfz]
     ·by_cases hdi:d=B.rev e.1
      ·exfalso;apply hf1
       have hfz:c=hfb e:=(by rw[← h2,hdi,B.rev_invol]);rw[hfz];exact (hbk Lside heh _ _ (Zh (Zi (hfb e)).symm)).mp hfi
      ·have hfr : ¬ Lside m.out:=fun hm=>hf1 (by
        have heo:=hbk Lside heh d m.out (Zh (h1.trans (Zi m).symm));have hfl:=hbk Lside heh (B.rev d) c.out (Zh (h2.trans (Zi c).symm))
        exact hfl.mp ((hd8 d hen hef hdi).mpr (heo.mpr hm)))
       exact (ih hfr).tail ⟨d,hen,hef,hdi,h1,h2⟩
   exact mem_filter.mpr ⟨mem_univ _,hd4 t (hP (hd6 e) t) hfp⟩
 have hU : ∀ e:E,hd6 e∈hc1 e∧hfb e∉hc1 e:=fun e=>by
  obtain ⟨Lside,k,hk,γ,hγ0,_,_,heh,hd8,_,_,_,hLγ⟩:=hak e;have hff:Lside e.1∧¬ Lside (B.rev e.1):=(by rw[← hγ0];exact hLγ ⟨0,by omega⟩);have hcs:=hB e Lside heh hd8 hff;refine ⟨mem_filter.mpr ⟨mem_univ _,Z9⟩,?_⟩
  rw[hcs];intro h;apply h;exact (hbk Lside heh e.1 (hfb e).out (Zh (Zi (hfb e)).symm)).mp hff.1
 have hI : ∀ e:E,hc1 (hdd e)=(hc1 e)ᶜ:=fun e=>by
  ext t;simp only [mem_compl];obtain ⟨Lside,k,hk,γ,hγ0,_,_,heh,hd8,_,_,_,hLγ⟩:=hak e;have hff:Lside e.1∧¬ Lside (B.rev e.1):=(by rw[← hγ0];exact hLγ ⟨0,by omega⟩);have hcs:=hB e Lside heh hd8 hff
  have hdj : ∀ d,¬ BT.isTreeEdge d→d≠(hdd e).1→d≠B.rev (hdd e).1→
   ((¬ Lside (B.rev d))↔¬ Lside d):=fun d hen h1 h2=>
   not_congr (hd8 d hen (by simpa[hdd,B.rev_invol] using h2) h1)
  have hcn:=hB (hdd e) (fun d=>¬ Lside d) (fun d=>not_congr (heh d)) hdj
   ⟨hff.2,by simpa[hdd,B.rev_invol] using hff.1⟩
  rw[hcs,hcn]
 have hF : ∀ e₁ e₂ : E,e₂≠e₁→e₂≠hdd e₁→hfb e₂=hd6 e₁→
  hc1 e₂⊆hc1 e₁ \ {hd6 e₁}:=fun e₁ e₂ hcx hcy hsd x hx=>by
  have hca:x≠hd6 e₁:=fun h=>(hU e₂).2 (hsd▸h▸hx);refine mem_sdiff.mpr ⟨?_,by simp[hca]⟩
  have hT:hfb e₁∉hc1 e₂:=by
   intro hs
   have hcj:hbz e₂ (hfb e₁) (hd6 e₁):=
    ⟨e₁.1,e₁.2,fun h=>hcx (Zx h.symm),fun h=>hcy (Zx (by change e₂.1=B.rev e₁.1;rw[h,B.rev_invol])),rfl,rfl⟩
   have hbn:hd6 e₁∈hc1 e₂:=mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2.tail hcj⟩;exact (hU e₂).2 (hsd▸hbn)
  have hck : ∀ b,ReflTransGen (hbz e₂) (hd6 e₂) b→ReflTransGen (hbz e₁) (hd6 e₁) b:=fun b h=>by
   induction h with
   | refl=>exact Zb ⟨e₂.1,e₂.2,fun h=>hcx (Zx h),fun h=>hcy (Zx h),hsd,rfl⟩
   | tail hpre hs ih=>
    rename_i m c;obtain ⟨d,hen,h1,h2,hm,hc⟩:=hs
    have hds:d≠e₁.1:=fun he=>by
     have:hfb e₁∈hc1 e₂:=by
      have:m=hfb e₁:=by rw[← hm,he]
      rw[← this];exact mem_filter.mpr ⟨mem_univ _,hpre⟩
     exact hT this
    have hbv:d≠B.rev e₁.1:=fun he=>by
     have:hd6 e₁∈hc1 e₂:=by
      have:m=hd6 e₁:=by rw[← hm,he]
      rw[← this];exact mem_filter.mpr ⟨mem_univ _,hpre⟩
     exact (hU e₂).2 (hsd▸this)
    exact ih.tail ⟨d,hen,hds,hbv,hm,hc⟩
  exact mem_filter.mpr ⟨mem_univ _,hck x (mem_filter.mp hx).2⟩
 have hz : ∀ e:E,∀ x∈hc1 e,x=hd6 e∨
  ∃ e':E,hfb e'=hd6 e∧e'≠hdd e∧x∈hc1 e':=fun e x hx=>by
  have hck : ∀ b,ReflTransGen (hbz e) (hd6 e) b→
   b=hd6 e∨∃ e':E,hfb e'=hd6 e∧e'≠hdd e∧b∈hc1 e':=fun b h=>by
   induction h with
   | refl=>exact Or.inl rfl
   | tail _ hs ih=>
    rename_i m c;obtain ⟨d,hen,h1,h2,hm,hc⟩:=hs
    rcases ih with rfl | ⟨e',hse',hne',hms⟩
    ·exact Or.inr ⟨⟨d,hen⟩,hm,fun he=>h2 (Zz Subtype.val he),
      mem_filter.mpr ⟨mem_univ _,by rw[← hc]⟩⟩
    ·by_cases hef:d=e'.1
     ·exact Or.inr ⟨e',hse',hne',mem_filter.mpr ⟨mem_univ _,by rw[← hc,hef]⟩⟩
     ·by_cases hdi:d=B.rev e'.1
      ·exact Or.inl (by rw[← hc,hdi,B.rev_invol,← hse'])
      ·exact Or.inr ⟨e',hse',hne',mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp hms).2.tail ⟨d,hen,hef,hdi,hm,hc⟩⟩⟩
  exact hck x (mem_filter.mp hx).2
 have hbw:Nonempty E:=by
  by_contra hec
  have hdw : ∀ d:B.D,BT.isTreeEdge d:=fun d=>by
   by_contra hen;exact hec ⟨⟨d,hen⟩⟩
  let hav:=Finset.univ.erase BT.root
  let hV:Finset B.D:=hav.biUnion fun v=>
   if hv:v=BT.root then ∅ else {BT.parent v hv,B.rev (BT.parent v hv)}
  have hcv:(univ:Finset B.D)⊆hV:=fun d _=>by
   rcases hdw d with ⟨v,hv,rfl⟩ | ⟨v,hv,hd⟩
   ·exact mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨hv,mem_univ _⟩,by simp[hv]⟩
   ·exact mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨hv,mem_univ _⟩,by
     simp only [dif_neg hv,mem_insert,ZQ];right;rw[← hd,B.rev_invol]⟩
  have hcard_le:Fintype.card B.D≤2*(nO (vO B)-1):=by
   have h1:=card_le_card hcv;rw[card_univ] at h1
   calc Fintype.card B.D≤hV.card:=h1
    _≤∑ v∈hav,(if hv:v=BT.root then (∅ : Finset B.D) else {BT.parent v hv,B.rev (BT.parent v hv)}).card:=
     card_biUnion_le
    _≤∑ _v∈hav,2:=sum_le_sum fun v _=>by split_ifs;simp;exact Finset.card_le_two
    _=2*hav.card:=by simp[mul_comm]
    _=2*(nO (vO B)-1):=by rw[card_erase_of_mem (mem_univ _),card_univ];rfl
  have hB_card:=card_Bary G.D;have hFB_eq:nO B.face=2*Fintype.card G.D:=QI G;have hVB_ge: 1≤nO (vO B):=Fintype.card_pos_iff.mpr ⟨BT.root⟩;have hGD_ge: 2≤Fintype.card G.D:=(by obtain ⟨E0,hE0⟩:=eCi M.rev M.rev_invol M.rev_ne;have h1:=M.area_add_one;have h2:=M.hgenus;have hdh:0 < nO (M.rev.trans M.face):=Fintype.card_pos_iff.mpr ⟨mO _ M.outer⟩;change M.area+1=nO M.face at h1;change nO M.face+nO (M.rev.trans M.face)=Fintype.card G.D / 2+2 at h2;omega);have hfh:=hah;change nO B.face+nO (vO B)=Fintype.card B.D / 2+2 at hfh;omega
 let hai:B.D→O G.face:=fun x=>match x with
  | .vm d | .mv d | .mc d | .cm d | .cv d | .vc d=>mO G.face d
 have hl : ∀ x:B.D,hai (B.face x)=hai x:=fun x=>by cases x <;> rfl
 let hbg:O B.face→O G.face:=Quotient.lift hai fun a b hab=>by
  obtain ⟨n,hn⟩:=pNe B.face hab
  have hi : ∀ m : ℕ,hai ((B.face ^ m) a)=hai a:=fun m=>by
   induction m with | zero=>rfl | succ m ih=>rw[ZU,Zo,hl,ih]
  rw[← hn,hi]
 let he4:O G.face→O B.face:=fun q=>mO B.face (Bary.cm q.out)
 have hu : ∀ q:O G.face,hbg (he4 q)=q:=fun q=>by change mO G.face q.out=q;exact Zi q
 have h8:Function.Injective he4:=fun q1 q2 h=>by
  have:=Zz hbg h;rwa [hu,hu] at this
 let w:O B.face→ℕ:=fun t=>if ∃ q∈M.innerFaces,he4 q=t then 1 else 0
 have he3 : ∀ t,w t≤1:=fun t=>by dsimp[w];split_ifs <;> omega
 have hbb : ∑ t:O B.face,w t=M.area:=by
  have : ∑ t:O B.face,w t=(Finset.univ.filter fun t=>∃ q∈M.innerFaces,he4 q=t).card:=(by simp[w]);rw[this];exact card_bij (fun t ht=>choose (mem_filter.mp ht).2)
   (fun t ht=>(Z0 (mem_filter.mp ht).2).1)
   (fun t1 ht1 t2 ht2 h=>by
    rw[← (Z0 (mem_filter.mp ht1).2).2,
     ← (Z0 (mem_filter.mp ht2).2).2,h])
   (fun q hq=>⟨he4 q,mem_filter.mpr ⟨mem_univ _,q,hq,rfl⟩,
    h8 (Z0 (show ∃ q'∈M.innerFaces,he4 q'=he4 q from ⟨q,hq,rfl⟩)).2⟩)
 obtain ⟨e,hfi,heR⟩:=QO hfb hd6 hdd (fun x=>Zx (B.rev_invol x.1))
  (fun _=>rfl) hbx hc1 hU hI hF hz hbw w he3 M.area hbb
 obtain ⟨Lside,k,hk,γ,hγ0,hγtree,hγanc,heh,hbh,hd8,hγch',hγvd,hLγ⟩:=hak e
 let hb6:Finset (O G.face):=Finset.univ.filter fun q=>
  ∃ i:Fin k,bV G (γ i)=Sum.inr (Sum.inr q)
 let C:Finset (O G.face):=hb6.erase r0;let het:Finset (O G.face):=M.innerFaces.filter fun q=>q∉C∧he4 q∈(hc1 e)ᶜ;let hek:Finset (O G.face):=M.innerFaces.filter fun q=>q∉C∧he4 q∈hc1 e
 have hao: C.card≤2*R:=by
  let F1:=(BT.ancList (mO (vO B) e.1)).filter fun u=>
   match bV G u.out with | Sum.inr (Sum.inr q)=>q≠r0 | _=>False
  let F2:=(BT.ancList (mO (vO B) (B.rev e.1))).filter fun u=>
   match bV G u.out with | Sum.inr (Sum.inr q)=>q≠r0 | _=>False
  have h1: F1.length≤R:=(hX _).trans (Finset.sup_le fun q _=>hR q);have h2: F2.length≤R:=(hX _).trans (Finset.sup_le fun q _=>hR q)
  have hcq:C⊆(F1 ++ F2).toFinset.image fun u=>match bV G u.out with
   | Sum.inr (Sum.inr q)=>q | _=>r0:=fun q hq=>by
   rcases mem_erase.mp hq with ⟨hqne,hqall⟩
   obtain ⟨i,hi⟩:=(mem_filter.mp hqall).2;let u:=mO (vO B) (γ i)
   have hbm:bV G u.out=Sum.inr (Sum.inr q):=by
    have hfs:=Zh (Zi u);obtain ⟨n,hn⟩:=hfs
    have hfk : ∀ x:Bary G.D,bV G ((vO B)⁻¹ x)=bV G x:=fun x=>by
     have:=bVs G ((vO B)⁻¹ x)
     have hee:(vO B) ((vO B)⁻¹ x)=x:=Zv _ x;change bV G ((vO B) ((vO B)⁻¹ x))=_ at this;rw[hee] at this;exact this.symm
    have hp : ∀ m : ℤ,∀ x:Bary G.D,bV G (((vO B) ^ m) x)=bV G x:=fun m=>by
     induction m using Int.induction_on with
     | zero=>intro _;rfl
     | succ m ih=>intro x;rw[zpow_add_one];change bV G ((vO B ^ (m : ℤ)) (vO B x))=_;rw[ih (vO B x)];exact bVs G x
     | pred m ih=>intro x;rw[zpow_sub_one];change bV G ((vO B ^ (-(m : ℤ))) ((vO B)⁻¹ x))=_;rw[ih ((vO B)⁻¹ x)];exact hfk x
    have h1:=hp n u.out;change bV G ((vO B ^ n) u.out)=bV G u.out at h1;rw[hn] at h1;exact h1.symm.trans hi
   refine mem_image.mpr ⟨u,?_,by simp[hbm]⟩
   rw[List.mem_toFinset,List.mem_append]
   rcases hγanc i with h' | h'
   ·left;exact List.mem_filter.mpr ⟨h',by simp[hbm,hqne]⟩
   ·right;exact List.mem_filter.mpr ⟨h',by simp[hbm,hqne]⟩
  calc C.card≤((F1 ++ F2).toFinset.image _).card:=card_le_card hcq
   _≤(F1 ++ F2).toFinset.card:=Finset.card_image_le
   _≤(F1 ++ F2).length:=List.toFinset_card_le _
   _=F1.length+F2.length:=ZW
   _≤2*R:=by omega
 have h5: 3*het.card≤2*M.area+2:=by
  have hew: het.card≤∑ t∈(hc1 e)ᶜ,w t:=by
   have h1:(het.image he4).card=het.card:=card_image_of_injective _ h8;rw[← h1]
   calc (het.image he4).card=∑ _t∈het.image he4,1:=by simp
    _≤∑ t∈het.image he4,w t:=sum_le_sum fun t ht=>by
     rcases mem_image.mp ht with ⟨q,hq,rfl⟩
     exact le_of_eq (if_pos ⟨q,(mem_filter.mp hq).1,rfl⟩).symm
    _≤∑ t∈(hc1 e)ᶜ,w t:=Finset.sum_le_sum_of_subset fun t ht=>by
     rcases mem_image.mp ht with ⟨q,hq,rfl⟩
     exact (mem_filter.mp hq).2.2
  omega
 have hae: 3*hek.card≤2*M.area+2:=by
  have hew: hek.card≤∑ t∈hc1 e,w t:=by
   have h1:(hek.image he4).card=hek.card:=card_image_of_injective _ h8;rw[← h1]
   calc (hek.image he4).card=∑ _t∈hek.image he4,1:=by simp
    _≤∑ t∈hek.image he4,w t:=sum_le_sum fun t ht=>by
     rcases mem_image.mp ht with ⟨q,hq,rfl⟩
     exact le_of_eq (if_pos ⟨q,(mem_filter.mp hq).1,rfl⟩).symm
    _≤∑ t∈hc1 e,w t:=Finset.sum_le_sum_of_subset fun t ht=>by
     rcases mem_image.mp ht with ⟨q,hq,rfl⟩
     exact (mem_filter.mp hq).2.2
  omega
 refine ⟨het,hek,C,?_,?_,?_,?_,h5,hae,hao,?_⟩
 ·exact disjoint_left.mpr fun q h1 h2=>(mem_filter.mp h2).2.2 |> fun hs=>(mem_compl.mp (mem_filter.mp h1).2.2) hs
 ·exact disjoint_left.mpr fun q h1 h2=>(mem_filter.mp h1).2.1 h2
 ·exact disjoint_left.mpr fun q h1 h2=>(mem_filter.mp h1).2.1 h2
 ·ext q;simp only [mem_union,mem_filter,het,hek,C,mem_erase]
  constructor
  ·rintro ((⟨hq,_,_⟩ | ⟨hq,_,_⟩) | ⟨hfx,hed⟩)
   ·exact hq
   ·exact hq
   ·exact mem_erase.mpr ⟨hfx,mem_univ _⟩
  ·intro hq;by_cases hC:q∈C
   ·exact Or.inr (mem_erase.mp hC)
   ·by_cases hs:he4 q∈hc1 e
    ·exact Or.inl (Or.inr ⟨hq,fun h1=>hC (mem_erase.mpr h1),hs⟩)
    ·exact Or.inl (Or.inl ⟨hq,fun h1=>hC (mem_erase.mpr h1),mem_compl.mpr hs⟩)
 ·
  have ha2:=hB e Lside heh hbh (hγ0▸hLγ ⟨0,by omega⟩)
  have hD : ∀ q:O G.face,q∉hb6→∀ x:B.D,hai x=q→(Lside x↔Lside (Bary.cm q.out)):=by
   intro q hq x hx
   have hctγ_q : ∀ y:B.D,bV G y=Sum.inr (Sum.inr q)→∀ i:Fin k,y≠γ i∧y≠B.rev (γ i):=fun y hy i=>by
    refine ⟨fun he=>hq (mem_filter.mpr ⟨mem_univ _,i,he▸hy⟩),fun he=>?_⟩
    have:NeZero k:=⟨by omega⟩
    let j:Fin k:=⟨(i.1+1) % k,ZP _ (by omega)⟩;have hj1:j=⟨(i.1+1) % k,ZP _ (by omega)⟩:=rfl
    have hdu:(j.1+k-1) % k=i.1:=by
     simp only [j];by_cases hex:i.1+1 < k
     ·rw[Z4 hex,show i.1+1+k-1=k+i.1 by omega,Nat.add_mod_left,Z4 i.2]
     ·have hb1:i.1+1=k:=by omega
      rw[hb1,Nat.mod_self,show 0+k-1=k-1 by omega,Z4 (by omega)];omega
    have har:bV G (γ j)=bV G (B.rev (γ i)):=
     haa _ _ (by have:=hγch' j;rwa [show (⟨(j.1+k-1) % k,ZP _ (by omega)⟩:Fin k)=i from Fin.ext hdu] at this)
    exact hq (mem_filter.mpr ⟨mem_univ _,j,har.trans (he▸hy)⟩)
   have hH : ∀ d:G.D,mO G.face d=q→(Lside (Bary.cm d)↔Lside (Bary.cm (G.face d))):=fun d hd=>by
    have h1:Lside (Bary.cm d)↔Lside (Bary.mc d):=
     (hd8 (Bary.cm d) (hctγ_q _ (by simp[bV,hd]))).symm
    have h2:Lside (Bary.mc d)↔Lside (Bary.cv d):=(heh (Bary.mc d)).symm
    have h3:Lside (Bary.cv d)↔Lside (Bary.vc (G.face.symm d)):=
     (hd8 (Bary.cv d) (hctγ_q _ (by simp[bV,hd]))).symm
    have h4:Lside (Bary.vc (G.face.symm d))↔Lside (Bary.cm (G.face.symm d)):=(heh (Bary.vc (G.face.symm d))).symm
    have hb:Lside (Bary.cm (G.face d))↔Lside (Bary.cm d):=by
     have hem:mO G.face (G.face d)=q:=(Zg (Zl ⟨(1 : ℤ),by simp⟩)).trans hd;have s1:=(hd8 (Bary.cm (G.face d)) (hctγ_q _ (by simp[bV,hem]))).symm;have s2:=(heh (Bary.mc (G.face d))).symm;have s3:=(hd8 (Bary.cv (G.face d)) (hctγ_q _ (by simp[bV,hem]))).symm;have s4:Lside (B.rev (Bary.cv (G.face d)))↔Lside (Bary.cm d):=(by change Lside (Bary.vc (G.face.symm (G.face d)))↔Lside (Bary.cm d);rw[Equiv.symm_apply_apply];exact (heh (Bary.vc d)).symm);exact s1.trans (s2.trans (s3.trans s4))
    exact hb.symm
   have hS : ∀ d:G.D,mO G.face d=q→(Lside (Bary.cm d)↔Lside (Bary.cm q.out)):=fun d hd=>by
    obtain ⟨n,hn⟩:=pNe G.face (Zh (hd.trans (Zi q).symm))
    have hi : ∀ m : ℕ,Lside (Bary.cm ((G.face ^ m) d))↔Lside (Bary.cm d):=fun m=>by
     induction m with
     | zero=>rfl
     | succ m ih=>
      rw[ZU,Zo]
      have hdt:mO G.face ((G.face ^ m) d)=q:=
       (Zg (Zl ⟨(m : ℤ),by rw[zpow_natCast]⟩)).trans hd
      exact (hH _ hdt).symm.trans ih
    exact (hi n).symm.trans (by rw[hn])
   cases x with
   | cm d=>exact hS d hx
   | mv d=>exact (heh (Bary.cm d)).trans (hS d hx)
   | vc d=>exact (heh (Bary.mv d)).trans ((heh (Bary.cm d)).trans (hS d hx))
   | mc d=>exact (hd8 (Bary.cm d) (hctγ_q _ (Zz (Sum.inr ∘ Sum.inr) hx))).trans (hS d hx)
   | cv d=>exact (heh (Bary.mc d)).trans ((hd8 (Bary.cm d) (hctγ_q _ (Zz (Sum.inr ∘ Sum.inr) hx))).trans (hS d hx))
   | vm d=>exact (heh (Bary.cv d)).trans ((heh (Bary.mc d)).trans ((hd8 (Bary.cm d) (hctγ_q _ (Zz (Sum.inr ∘ Sum.inr) hx))).trans (hS d hx)))
  have hg : ∀ x y:G.D,mO G.rev x=mO G.rev y→x=y∨x=G.rev y:=fun x y h=>by
   obtain ⟨n,hn⟩:=pNe G.rev (Zh h)
   have hfn : ∀ m : ℕ,(G.rev ^ m) x=x∨(G.rev ^ m) x=G.rev x:=fun m=>by
    induction m with | zero=>exact Or.inl rfl | succ m ih=>
     rw[ZU,Zo];rcases ih with h' | h'
     ·exact Or.inr (by rw[h'])
     ·exact Or.inl (by rw[h',G.rev_invol])
   rcases hfn n with h' | h'
   ·exact Or.inl (h'.symm.trans hn)
   ·exact Or.inr (by rw[← hn,h',G.rev_invol])
  let u0:=mO (vO B) e.1;let v0:=mO (vO B) (B.rev e.1)
  let hby:=Nat.find (show ∃ a : ℕ,(BT.parentV^[a]) v0∈BT.ancList u0 from
   ⟨BT.depth v0,by rw[BT.iter_parentV_depth_eq_root];exact BT.root_mem_ancList u0⟩)
  let hb5:=(BT.parentV^[hby]) v0
  have haj:hb5∈BT.ancList u0:=Nat.find_spec (show ∃ a : ℕ,(BT.parentV^[a]) v0∈BT.ancList u0 from
   ⟨BT.depth v0,by rw[BT.iter_parentV_depth_eq_root];exact BT.root_mem_ancList u0⟩)
  have hW: hby≤BT.depth v0:=Nat.find_min' _ (by rw[BT.iter_parentV_depth_eq_root];exact BT.root_mem_ancList u0);have ha_lca_min : ∀ j < hby,(BT.parentV^[j]) v0∉BT.ancList u0:=fun j hj=>Nat.find_min _ hj
  let hc2:Finset G.D:=Finset.univ.filter fun d=>
   ∃ e_w:O G.rev,bV G hb5.out=Sum.inr (Sum.inl e_w)∧mO G.rev d=e_w
  have hY: hc2.card≤2:=by
   rcases hvid_w:bV G hb5.out with u | e_w | q
   ·have:hc2=∅:=Finset.eq_empty_iff_forall_notMem.mpr fun d hd=>by
     obtain ⟨e',heu,_⟩:=(mem_filter.mp hd).2;rw[hvid_w] at heu;cases heu
    rw[this];simp
   ·have hcq:hc2⊆{e_w.out,G.rev e_w.out}:=fun d hd=>by
     obtain ⟨e',heu,hef⟩:=(mem_filter.mp hd).2;rw[hvid_w] at heu;have h1:mO G.rev d=mO G.rev e_w.out:=by rw[hef,(Sum.inl.inj (Sum.inr.inj heu)).symm];exact (Zi e_w).symm
     rcases hg d e_w.out h1 with rfl | rfl <;> simp
    exact (card_le_card hcq).trans Finset.card_le_two
   ·have:hc2=∅:=Finset.eq_empty_iff_forall_notMem.mpr fun d hd=>by
     obtain ⟨e',heu,_⟩:=(mem_filter.mp hd).2;rw[hvid_w] at heu;cases heu
    rw[this];simp
  have hQ : ∀ d:G.D,d∉hc2→mO G.face d∉hb6→mO G.face (G.rev d)∉hb6→
   (Lside (Bary.cm (mO G.face d).out)↔Lside (Bary.cm (mO G.face (G.rev d)).out)):=fun d hd_ex hq1 hq2=>by
   have hw : ∀ (v:O (vO B)),
    v≠hb5→
    (∀ j:Fin k,mO (vO B) (γ j)=v→
     ∃ r:Fin k,mO (vO B) (γ r)=BT.parentV v):=fun v hvw j hj=>by
    by_cases hfw:v=BT.root
    ·exact ⟨j,by rw[hj,hfw];simp[RootedTree.parentV]⟩
    ·have:NeZero k:=⟨by omega⟩
     let jp:Fin k:=⟨(j.1+1) % k,ZP _ (by omega)⟩;let jm:Fin k:=j-1
     have hat:(jp.1+k-1) % k=j.1:=by
      simp only [jp];by_cases hex:j.1+1 < k
      ·rw[Z4 hex,show j.1+1+k-1=k+j.1 by omega,Nat.add_mod_left,Z4 j.2]
      ·have:j.1+1=k:=by omega
       rw[this,Nat.mod_self,show 0+k-1=k-1 by omega,Z4 (by omega)];omega
     have h6:mO (vO B) (B.rev (γ jm))=v:=
      (Zg (by have:=hγch' j;rwa [show (⟨(j.1+k-1) % k,ZP _ (by omega)⟩:Fin k)=jm from by apply Fin.ext;simp[jm,Fin.val_sub];by_cases h0:j.1=0;simp[h0,Z4 (show 1 < k by omega),Z4 (show k-1 < k by omega)];rw[Z4 (show 1 < k by omega),show j.1+k-1=k+(j.1-1) by omega,Nat.add_mod_left,Z4 (show j.1-1 < k by omega),show k-1+j.1=k+(j.1-1) by omega,Nat.add_mod_left,Z4 (show j.1-1 < k by omega)]] at this)).symm.trans hj
     have hax:mO (vO B) (B.rev (γ j))=mO (vO B) (γ jp):=
      Zg (show (vO B).SameCycle (γ jp) (B.rev (γ j)) from by have:=hγch' jp;rwa [show (⟨(jp.1+k-1) % k,ZP _ (by omega)⟩:Fin k)=j from Fin.ext hat] at this).symm
     by_cases hft : γ j=BT.parent v hfw
     ·exact ⟨jp,by rw[← hax,hft];unfold RootedTree.parentV;rw[dif_neg hfw]⟩
     ·by_cases hd5:B.rev (γ jm)=BT.parent v hfw
      ·have : γ jm=B.rev (BT.parent v hfw):=by rw[← hd5,B.rev_invol]
       exact ⟨jm,by
        have hfa:mO (vO B) (B.rev (BT.parent v hfw))=BT.parentV v:=by unfold RootedTree.parentV;rw[dif_neg hfw]
        rw[this,hfa]⟩
      ·
       exfalso;apply hvw
       have hf : ∀ (x y z:O (vO B)),x∈BT.ancList z→y∈BT.ancList z→
        BT.depth x=BT.depth y→x=y:=fun x y z hx hy hd=>by
        obtain ⟨i1,h1,hd9⟩:=(BT.ancList_mem_iff z x).mp hx;obtain ⟨i2,h2,hd7⟩:=(BT.ancList_mem_iff z y).mp hy;have hcr:=BT.depth_iter_parentV z i1 h1;rw[hd9] at hcr;have hdq:=BT.depth_iter_parentV z i2 h2;rw[hd7] at hdq
        rw[← hd9,← hd7,show i1=i2 by omega]
       have hh : ∀ (d':B.D),BT.isTreeEdge d'→mO (vO B) d'=v→d'≠BT.parent v hfw→
        ∃ c:O (vO B),c=mO (vO B) (B.rev d')∧BT.parentV c=v∧BT.depth c=BT.depth v+1:=fun d' hei hd' hne'=>by
        rcases hei with ⟨c,hc,rfl⟩ | ⟨c,hc,hd3⟩
        ·exact absurd (by have:c=v:=(BT.tail_parent c hc).symm.trans hd';subst this;rfl) hne'
        ·have hcm:B.rev d'=BT.parent c hc:=hd3
         have h2:mO (vO B) (B.rev (BT.parent c hc))=v:=(by rw[← hd3,B.rev_invol];exact hd');have he8:BT.parentV c=v:=(by unfold RootedTree.parentV;rw[dif_neg hc];exact h2);refine ⟨c,by rw[hcm];exact (BT.tail_parent c hc).symm,he8,?_⟩
         have:=BT.depth_parentV hc;rw[he8] at this;omega
       have hne_d1d2 : ∀ i j:Fin k,i≠j→mO (vO B) (γ i)≠mO (vO B) (γ j):=
        fun i j hij hfh=>hij (hγvd i j (Zh hfh))
       by_cases heb:j.1=0
       ·have hb4:v=u0:=by rw[← hj,show j=⟨0,by omega⟩ from Fin.ext heb,hγ0]
        have hal:jm.1≠0:=fun h=>by
         have hbq:jm=⟨0,by omega⟩:=Fin.ext h
         have:v0=u0:=by rw[← hb4,← h6,hbq,hγ0]
         exact hc5 e.1 this.symm
        obtain ⟨c,hcl,her,he0⟩:=hh (B.rev (γ jm)) ((BT.isTreeEdge_rev _).mpr (hγtree jm hal)) h6 hd5
        have ha6:c∈BT.ancList v0:=by
         rw[B.rev_invol] at hcl
         rcases hcl▸hγanc jm with h | h
         ·exfalso;obtain ⟨i,hi,hfe⟩:=(BT.ancList_mem_iff u0 c).mp h
          have hdl:=BT.depth_iter_parentV u0 i hi;rw[hfe,he0,hb4] at hdl;omega
         ·exact h
        obtain ⟨i,hi,hfe⟩:=(BT.ancList_mem_iff v0 c).mp ha6;have hbj:(BT.parentV^[i+1]) v0=u0:=(by rw[Function.iterate_succ_apply',hfe,her,hb4]);have ha9: hby≤ i+1:=Nat.find_min' _ (by rw[hbj];exact (BT.ancList_mem_iff u0 u0).mpr ⟨0,Nat.zero_le _,rfl⟩)
        have ha_ge': i+1≤hby:=by
         by_contra hex;push Not at hex
         have hd_w:BT.depth hb5≤BT.depth u0:=by
          obtain ⟨t,ht,hei⟩:=(BT.ancList_mem_iff u0 hb5).mp haj
          have:=BT.depth_iter_parentV u0 t ht;rw[hei] at this;omega
         have hb3: i+1≤BT.depth v0:=(by have hel:=BT.depth_iter_parentV v0 i hi;rw[hfe,he0,hb4] at hel;have h_r:BT.depth v0-i=BT.depth u0+1:=hel.symm;have h_pos:0 < BT.depth u0+1:=Nat.succ_pos _;omega);have h1:=BT.depth_iter_parentV v0 (i+1) hb3;have h2:=BT.depth_iter_parentV v0 hby hW;rw[hbj] at h1;change BT.depth hb5=BT.depth v0-hby at h2;omega
        rw[hb4,← hbj,show i+1=hby by omega]
       ·by_cases hdf:jm.1=0
        ·have hcf:v=v0:=by rw[← h6,show jm=⟨0,by omega⟩ from Fin.ext hdf,hγ0]
         obtain ⟨c,hcl,her,he0⟩:=hh (γ j) (hγtree j heb) hj hft
         have ha6:c∈BT.ancList u0:=by
          rcases (show c=mO (vO B) (γ jp) by rw[hcl,hax])▸hγanc jp with h | h
          ·exact h
          ·exfalso;obtain ⟨i,hi,hfe⟩:=(BT.ancList_mem_iff v0 c).mp h
           have hdl:=BT.depth_iter_parentV v0 i hi;rw[hfe,he0,hcf] at hdl;omega
         have has:(BT.parentV^[0]) v0∈BT.ancList u0:=by
          simp only [Function.iterate_zero,id_eq,← hcf];obtain ⟨i,hi,hfe⟩:=(BT.ancList_mem_iff u0 c).mp ha6
          exact (BT.ancList_mem_iff u0 v).mpr ⟨i+1,by
           have:=BT.depth_iter_parentV u0 i hi;rw[hfe,he0] at this;omega,
           by rw[Function.iterate_succ_apply',hfe,her]⟩
         have hfg:hby=0:=Nat.eq_zero_of_le_zero (Nat.find_min' _ has);simp[hb5,hfg,hcf]
        ·obtain ⟨c1,hbi,hc8,hco⟩:=hh (γ j) (hγtree j heb) hj hft
         obtain ⟨c2,ha3,hdk,hcz⟩:=hh (B.rev (γ jm)) ((BT.isTreeEdge_rev _).mpr (hγtree jm hdf)) h6 hd5
         have hch:c1≠c2:=fun h=>by
          have he5:mO (vO B) (γ jp)=mO (vO B) (γ jm):=(by rw[← hax,← hbi,h,ha3,B.rev_invol]);have hbl:jp=jm:=hγvd jp jm (Zh he5);have hv:=Zz Fin.val hbl;have hk2: 2≤k:=hk;have hcb:jp.1=(j.1+1) % k:=rfl
          have hjm_v:jm.1=j.1-1:=by
           change (j-1:Fin k).1=j.1-1
           rw[Fin.val_sub,Fin.val_one' (n:=k),Z4 (show 1 < k by omega)]
           rw[show k-1+j.1=k+(j.1-1) by omega,Nat.add_mod_left,Z4 (by omega)]
          by_cases h2:k=2
          ·have:jm.1=0:=by omega
           exact absurd this hdf
          ·by_cases hex:j.1+1 < k
           ·have:jp.1=j.1+1:=Z4 hex;omega
           ·have:jp.1=0:=by rw[hcb,show j.1+1=k by omega,Nat.mod_self]
            omega
         have hba:c1∈BT.ancList u0∨c1∈BT.ancList v0:=(by rw[hbi,hax];exact hγanc jp);have hbe:c2∈BT.ancList u0∨c2∈BT.ancList v0:=by rw[ha3,B.rev_invol];exact hγanc jm
         have hK:(c1∈BT.ancList u0∧c2∈BT.ancList v0)∨(c1∈BT.ancList v0∧c2∈BT.ancList u0):=by
          rcases hba with h1 | h1 <;> rcases hbe with h2 | h2
          ·exact absurd (hf c1 c2 u0 h1 h2 (by omega)) hch
          ·exact Or.inl ⟨h1,h2⟩
          ·exact Or.inr ⟨h1,h2⟩
          ·exact absurd (hf c1 c2 v0 h1 h2 (by omega)) hch
         have hbc : ∀ ca cb:O (vO B),
          ca∈BT.ancList u0→cb∈BT.ancList v0→
          BT.parentV ca=v→BT.parentV cb=v→
          BT.depth ca=BT.depth v+1→BT.depth cb=BT.depth v+1→
          ca≠cb→v=hb5:=fun ca cb ha hb hap hbp had hbd hne_ab=>by
          obtain ⟨iu,hfv,hdg⟩:=(BT.ancList_mem_iff u0 ca).mp ha;obtain ⟨iv,hfy,hc0⟩:=(BT.ancList_mem_iff v0 cb).mp hb
          have hdp:v∈BT.ancList u0:=(BT.ancList_mem_iff u0 v).mpr ⟨iu+1,by
           have:=BT.depth_iter_parentV u0 iu hfv;rw[hdg,had] at this;omega,
           by rw[Function.iterate_succ_apply',hdg,hap]⟩
          have hdx:(BT.parentV^[iv+1]) v0=v:=(by rw[Function.iterate_succ_apply',hc0,hbp]);have ha9: hby≤ iv+1:=Nat.find_min' _ (by rw[hdx];exact hdp)
          have hb7:hby=iv+1:=by
           by_contra hne_a
           have hex: hby≤ iv:=by omega
           have h7:(BT.parentV^[iv-hby]) hb5=cb:=by
            change (BT.parentV^[iv-hby]) ((BT.parentV^[hby]) v0)=cb
            rw[← Function.iterate_add_apply,show iv-hby+hby=iv by omega,hc0]
           have hd_w_v:BT.depth hb5=BT.depth v0-hby:=BT.depth_iter_parentV v0 hby hW;have hd_cb_v:BT.depth cb=BT.depth v0-iv:=(by have:=BT.depth_iter_parentV v0 iv hfy;rwa [hc0] at this);obtain ⟨s,hs,he6⟩:=(BT.ancList_mem_iff u0 hb5).mp haj;have hd_w_u:BT.depth hb5=BT.depth u0-s:=(by have:=BT.depth_iter_parentV u0 s hs;rwa [he6] at this);have hd_ca_u:BT.depth ca=BT.depth u0-iu:=(by have:=BT.depth_iter_parentV u0 iu hfv;rwa [hdg] at this);have hag:iu-s=iv-hby:=by omega
           have hZ:(BT.parentV^[iu-s]) hb5=ca:=by
            rw[← he6,← Function.iterate_add_apply,show iu-s+s=iu by omega,hdg]
           exact hne_ab (by rw[← hZ,hag,h7])
          rw[← hdx,← hb7]
         rcases hK with ⟨h1,h2⟩ | ⟨h1,h2⟩
         ·exact hbc c1 c2 h1 h2 hc8 hdk hco hcz hch
         ·exact hbc c2 c1 h2 h1 hdk hc8 hcz hco hch.symm
   have hctγ_m : ∀ i:Fin k,Bary.vm d≠γ i∧Bary.vm d≠B.rev (γ i):=by
    have hau : ∀ (j:Fin k),mO (vO B) (γ j)=mO (vO B) (Bary.mv (G.rev d))→False:=fun j hj=>by
     let m:=mO (vO B) (Bary.mv (G.rev d))
     have ha8:bV G m.out=Sum.inr (Sum.inl (mO G.rev d)):=
      (haa m.out (Bary.mv (G.rev d)) (Zh (Zi m))).trans (Zz (Sum.inr ∘ Sum.inl) (Zg (Zl ⟨(1 : ℤ),by simp⟩)))
     have haw:m≠hb5:=fun hm=>hd_ex (mem_filter.mpr
      ⟨mem_univ _,mO G.rev d,by rw[← hm];exact ha8,rfl⟩)
     have hO:m≠BT.root:=fun hm=>by
      have:bV G m.out=Sum.inr (Sum.inr r0):=by rw[hm,haf];have hv:=haa (mO (vO B) (Bary.cm r0.out)).out (Bary.cm r0.out) (Zh (Zi (mO (vO B) (Bary.cm r0.out))));exact hv.trans (Zz (Sum.inr ∘ Sum.inr) (Zi r0))
      rw[ha8] at this;cases this
     obtain ⟨r,hr⟩:=hw m haw j hj;obtain ⟨x,hez,hfq⟩:=hN m hO (mO G.rev d) ha8
     have hbs:bV G (γ r)=Sum.inr (Sum.inr (mO G.face x)):=by
      have:=haa (γ r) (BT.parentV m).out (Zh (hr.trans (Zi _).symm))
      exact this.trans hfq
     rcases hg x d hez with rfl | rfl
     ·exact hq1 (mem_filter.mpr ⟨mem_univ _,r,hbs⟩)
     ·exact hq2 (mem_filter.mpr ⟨mem_univ _,r,hbs⟩)
    intro i;constructor
    ·intro he
     have hd3:B.rev (γ i)=Bary.mv (G.rev d):=by rw[← he];rfl
     have:NeZero k:=⟨by omega⟩
     let j:Fin k:=⟨(i.1+1) % k,ZP _ (by omega)⟩
     have ha5:(j.1+k-1) % k=i.1:=by
      simp only [j];by_cases hex:i.1+1 < k
      ·rw[Z4 hex,show i.1+1+k-1=k+i.1 by omega,Nat.add_mod_left,Z4 i.2]
      ·have:i.1+1=k:=by omega
       rw[this,Nat.mod_self,show 0+k-1=k-1 by omega,Z4 (by omega)];omega
     exact hau j ((Zg (by have:=hγch' j;rwa [show (⟨(j.1+k-1) % k,ZP _ (by omega)⟩:Fin k)=i from Fin.ext ha5] at this)).trans (Zz (mO (vO B)) hd3))
    ·intro he;have hd3 : γ i=Bary.mv (G.rev d):=(by have:=Zz B.rev he;rw[B.rev_invol] at this;exact this.symm);exact hau i (Zz (mO (vO B)) hd3)
   have h1:=hD _ hq1 (Bary.vm d) rfl;have h2:=hD _ hq2 (Bary.mv (G.rev d)) rfl;have h3:Lside (Bary.vm d)↔Lside (Bary.mv (G.rev d)):=(hd8 (Bary.vm d) hctγ_m).symm;exact h1.symm.trans (h3.trans h2)
  have hA : ∀ q∈hb6,(∃ t∈(hc1 e)ᶜ,hbg t=q)∧(∃ t∈hc1 e,hbg t=q):=fun q hq=>by
   obtain ⟨i,hi⟩:=(mem_filter.mp hq).2
   have hcg:hai (γ i)=q:=by
    cases hy : γ i <;> simp[bV,hy] at hi ⊢ <;> exact hi
   have hci:hai (B.face (B.rev (γ i)))=q:=by
    cases hy : γ i <;> simp[bV,hy] at hi ⊢
    ·exact hi
    ·change mO G.face (G.face.symm _)=q;exact (Zg (⟨(1 : ℤ),by simp⟩:G.face.SameCycle _ _)).trans hi
   have hfp:mO B.face (γ i)∈(hc1 e)ᶜ:=(by rw[mem_compl,ha2];push Not;exact (hbk Lside heh (γ i) (mO B.face (γ i)).out (Zh (Zi (mO B.face (γ i))).symm)).mp (hLγ i).1);have heg:mO B.face (B.face (B.rev (γ i)))∈hc1 e:=(by rw[ha2];intro h;apply (hLγ i).2;have h1:=(hbk Lside heh (B.face (B.rev (γ i))) (mO B.face (B.face (B.rev (γ i)))).out (Zh (Zi (mO B.face (B.face (B.rev (γ i))))).symm)).mpr h;exact (heh (B.rev (γ i))).mp h1);exact ⟨⟨_,hfp,hcg⟩,⟨_,heg,hci⟩⟩
  have hJ : ∀ t₁ t₂ : O B.face,t₁∈hc1 e→t₂∈hc1 e→
   ReflTransGen (hbz e) t₁ t₂:=fun t₁ t₂ h1 h2=>
   (hE e _ _ (mem_filter.mp h1).2).trans (mem_filter.mp h2).2
  have hG : ∀ t₁ t₂ : O B.face,t₁∈(hc1 e)ᶜ→t₂∈(hc1 e)ᶜ→
   ReflTransGen (hbz e) t₁ t₂:=fun t₁ t₂ h1 h2=>by
   have he5:t₁∈hc1 (hdd e):=(by rwa [hI]);have hep:t₂∈hc1 (hdd e):=(by rwa [hI]);have hdr:=(hE (hdd e) _ _ (mem_filter.mp he5).2).trans (mem_filter.mp hep).2
   have hbt : ∀ a b,ReflTransGen (hbz (hdd e)) a b→ReflTransGen (hbz e) a b:=fun a b h=>by
    induction h with
    | refl=>exact Z9
    | tail _ hs ih=>
     obtain ⟨d,hen,hfc,hej,ha,hb⟩:=hs;exact ih.tail ⟨d,hen,by simpa[hdd,B.rev_invol] using hej,hfc,ha,hb⟩
   exact hbt _ _ hdr
  have hM : ∀ (S:Finset (O B.face)) (A_opp:Finset (O G.face)),
   (S=hc1 e∧A_opp=het∨S=(hc1 e)ᶜ∧A_opp=hek)→
   (∃ t∈S,hbg t=r0)→
   (∀ q:O G.face,q∉A_opp→∃ t∈S,hbg t=q)→
   SDMap.OC G A_opp M.outer:=fun S A_opp hSA ⟨t0,ht0S,ht0f⟩ hcv q hq=>by
   obtain ⟨tq,hdy,hd0⟩:=hcv q hq
   have h9 : ∀ t∈S,hbg t∉A_opp:=fun t htS hfA=>by
    rcases hSA with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    ·have hay:hbg t∉hb6:=fun hc=>(mem_filter.mp hfA).2.1
      (mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hfA).1).1,hc⟩)
     have h1 : ¬ Lside t.out:=(ha2 t).mp htS
     have h2:Lside (Bary.cm (hbg t).out):=by
      by_contra hn
      exact (mem_compl.mp (mem_filter.mp hfA).2.2)
       ((ha2 (he4 (hbg t))).mpr fun hp=>hn ((hbk Lside heh (Bary.cm (hbg t).out) (he4 (hbg t)).out (Zh (Zi (he4 (hbg t))).symm)).mpr hp))
     have ha4:hai t.out=hbg t:=by
      have:=Zz hbg (Zi t);exact this
     exact h1 ((hD _ hay t.out ha4).mpr h2)
    ·have hay:hbg t∉hb6:=fun hc=>(mem_filter.mp hfA).2.1
      (mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hfA).1).1,hc⟩)
     have h1:Lside t.out:=not_not.mp fun hn=>(mem_compl.mp htS) ((ha2 t).mpr hn)
     have h2 : ¬ Lside (Bary.cm (hbg t).out):=by
      have:=(ha2 (he4 (hbg t))).mp (mem_filter.mp hfA).2.2
      exact fun hp=>this ((hbk Lside heh (Bary.cm (hbg t).out) (he4 (hbg t)).out (Zh (Zi (he4 (hbg t))).symm)).mp hp)
     have ha4:hai t.out=hbg t:=Zz hbg (Zi t);exact h2 ((hD _ hay t.out ha4).mp h1)
   have han : ∀ a b,hbz e a b→a∈S→b∈S:=fun a b ⟨d,hen,h1,h2,ha,hb⟩ haS=>by
    rcases hSA with ⟨rfl,_⟩ | ⟨rfl,_⟩
    ·exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp haS).2.tail ⟨d,hen,h1,h2,ha,hb⟩⟩
    ·rw[mem_compl] at haS ⊢;intro he7
     exact haS (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he7).2.tail
      ⟨B.rev d,fun h'=>hen ((BT.isTreeEdge_rev d).mp h'),
       fun he=>h2 (by rw[← he,B.rev_invol]),fun he=>h1 (B.rev.injective he),hb,by rwa [B.rev_invol]⟩⟩)
   have hbo:ReflTransGen (hbz e) t0 tq:=by
    rcases hSA with ⟨rfl,_⟩ | ⟨rfl,_⟩
    ·exact hJ _ _ ht0S hdy
    ·exact hG _ _ ht0S hdy
   have hb2 : ∀ a b,ReflTransGen (hbz e) a b→a∈S→
    ReflTransGen (SDMap.OA G A_opp) (hbg a) (hbg b)∧b∈S:=fun a b h=>by
    induction h with
    | refl=>intro ha;exact ⟨Z9,ha⟩
    | tail _ hs ih=>
     intro ha;obtain ⟨hp,hes⟩:=ih ha;have he7:=han _ _ hs hes;obtain ⟨d,hen,h1,h2,hey,hf2⟩:=hs
     have ham:hai d∉A_opp:=by
      have:hai d=hbg _:=Zz hbg hey
      rw[this];exact h9 _ hes
     have haq:hai (B.rev d)∉A_opp:=by
      have:hai (B.rev d)=hbg _:=Zz hbg hf2
      rw[this];exact h9 _ he7
     have hcj:ReflTransGen (SDMap.OA G A_opp) (hai d) (hai (B.rev d)):=by
      cases d with
      | vm x=>exact Zb ⟨ham,haq,x,G.rev x,rfl,rfl,Or.inl rfl⟩
      | mv x=>exact Zb ⟨ham,haq,x,G.rev x,rfl,rfl,Or.inl rfl⟩
      | mc x | cm x | cv x | vc x=>
       change ReflTransGen _ (mO G.face x) (mO G.face _);have hc7:mO G.face (G.face.symm x)=mO G.face x:=Zg ⟨(1 : ℤ),by simp⟩;have hcu:mO G.face (G.face x)=mO G.face x:=Zg (Zl ⟨(1 : ℤ),by simp⟩)
       try rw[hc7]
       try rw[hcu]
       try exact Z9
     have ha7:ReflTransGen (SDMap.OA G A_opp) (hbg (mO B.face d)) (hbg (mO B.face (B.rev d))):=hcj;rw[hey,hf2] at ha7;exact ⟨hp.trans ha7,he7⟩
   simpa[ht0f,hd0] using (hb2 t0 tq hbo ht0S).1
  have hfront_sub_C : ∀ d:G.D,mO G.face d∉C→mO G.face d≠r0→d∉hc2→
   d∉SDMap.fS G het→d∉SDMap.fS G hek→True:=fun _ _ _ _ _ _=>trivial
  have ho : ∀ d:G.D,d∉hc2→mO G.face d∉hb6→mO G.face (G.rev d)∉hb6→
   (he4 (mO G.face d)∈hc1 e↔he4 (mO G.face (G.rev d))∈hc1 e):=fun d hd_ex h1 h2=>by
   rw[ha2,ha2];have he9:=hbk Lside heh (he4 (mO G.face d)).out (Bary.cm (mO G.face d).out) (Zh (Zi (he4 (mO G.face d))));have hfm:=hbk Lside heh (Bary.cm (mO G.face (G.rev d)).out) (he4 (mO G.face (G.rev d))).out (Zh (Zi (he4 (mO G.face (G.rev d)))).symm);exact not_congr (he9.trans ((hQ d hd_ex h1 h2).trans hfm))
  by_cases hdn:r0∈hb6
  ·
   right;right
   have hb9 : ∀ q:O G.face,q∉hek→∃ t∈(hc1 e)ᶜ,hbg t=q:=fun q hq=>by
    by_cases hed:q∈hb6;exact (hA q hed).1
    ·have ha1:q≠r0:=fun h=>hed (h▸hdn)
     have hbu:q∉C:=fun h=>hed (mem_erase.mp h).2;refine ⟨he4 q,?_,hu q⟩
     rw[mem_compl];intro hs;exact hq (mem_filter.mpr ⟨mem_erase.mpr ⟨ha1,mem_univ _⟩,hbu,hs⟩)
   have hb8 : ∀ q:O G.face,q∉het→∃ t∈hc1 e,hbg t=q:=fun q hq=>by
    by_cases hed:q∈hb6;exact (hA q hed).2
    ·have ha1:q≠r0:=fun h=>hed (h▸hdn)
     have hbu:q∉C:=fun h=>hed (mem_erase.mp h).2;refine ⟨he4 q,?_,hu q⟩
     by_contra hs
     exact hq (mem_filter.mpr ⟨mem_erase.mpr ⟨ha1,mem_univ _⟩,hbu,mem_compl.mpr hs⟩)
   have hcc:(SDMap.fS G het).card+(SDMap.fS G hek).card≤M.perim+L*C.card+2:=by
    have hbr:Disjoint (SDMap.fS G het) (SDMap.fS G hek):=
     disjoint_left.mpr fun d h1 h2=>
      (mem_compl.mp (mem_filter.mp (mem_filter.mp h1).2.2).2.2)
       (mem_filter.mp (mem_filter.mp h2).2.2).2.2
    have hcq:SDMap.fS G het∪SDMap.fS G hek⊆
     ((fL G.face M.outer).toFinset∪C.biUnion fun q=>(fL G.face q.out).toFinset)∪hc2:=by
     intro d hd
     by_cases hc9:d∈hc2
     ·exact mem_union_right _ hc9
     ·refine mem_union_left _ ?_
      rcases mem_union.mp hd with hL | hR'
      ·rcases mem_filter.mp hL with ⟨_,hdnotL,hrL⟩
       by_cases hfo:mO G.face d=r0
       ·exact mem_union_left _ (List.mem_toFinset.mpr ((mFL G.face M.outer d).mpr (Zh hfo.symm)))
       ·by_cases hf0:mO G.face d∈C
        ·exact mem_union_right _ (mem_biUnion.mpr ⟨mO G.face d,hf0,
          List.mem_toFinset.mpr ((mFL G.face (mO G.face d).out d).mpr (Zh (Zi (mO G.face d))))⟩)
        ·exfalso
         have hfu:he4 (mO G.face d)∈hc1 e:=by
          by_contra hn;exact hdnotL (mem_filter.mpr ⟨mem_erase.mpr ⟨hfo,mem_univ _⟩,hf0,mem_compl.mpr hn⟩)
         have hf3:he4 (mO G.face (G.rev d))∉hc1 e:=mem_compl.mp (mem_filter.mp hrL).2.2
         exact hf3 ((ho d hc9 (fun h=>hf0 (mem_erase.mpr ⟨hfo,h⟩))
          (fun h=>(mem_filter.mp hrL).2.1 (mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hrL).1).1,h⟩))).mp hfu)
      ·rcases mem_filter.mp hR' with ⟨_,hdnotR,hrR⟩
       by_cases hfo:mO G.face d=r0
       ·exact mem_union_left _ (List.mem_toFinset.mpr ((mFL G.face M.outer d).mpr (Zh hfo.symm)))
       ·by_cases hf0:mO G.face d∈C
        ·exact mem_union_right _ (mem_biUnion.mpr ⟨mO G.face d,hf0,
          List.mem_toFinset.mpr ((mFL G.face (mO G.face d).out d).mpr (Zh (Zi (mO G.face d))))⟩)
        ·exfalso
         have hfu:he4 (mO G.face d)∉hc1 e:=fun hs=>
          hdnotR (mem_filter.mpr ⟨mem_erase.mpr ⟨hfo,mem_univ _⟩,hf0,hs⟩)
         have hf3:he4 (mO G.face (G.rev d))∈hc1 e:=(mem_filter.mp hrR).2.2
         exact hfu ((ho d hc9 (fun h=>hf0 (mem_erase.mpr ⟨hfo,h⟩))
          (fun h=>(mem_filter.mp hrR).2.1 (mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hrR).1).1,h⟩))).mpr hf3)
    rw[← card_union_of_disjoint hbr]
    calc (SDMap.fS G het∪SDMap.fS G hek).card
     ≤(((fL G.face M.outer).toFinset∪C.biUnion fun q=>(fL G.face q.out).toFinset)∪hc2).card:=card_le_card hcq
     _≤((fL G.face M.outer).toFinset∪C.biUnion fun q=>(fL G.face q.out).toFinset).card+hc2.card:=card_union_le _ _
     _≤(fL G.face M.outer).toFinset.card+(C.biUnion fun q=>(fL G.face q.out).toFinset).card+2:=
      Nat.add_le_add (card_union_le _ _) hY
     _≤M.perim+(∑ q∈C,(fL G.face q.out).toFinset.card)+2:=by rw[Ks (fLn G.face M.outer),fLl];exact Nat.add_le_add_right (Nat.add_le_add_left card_biUnion_le _) _
     _≤M.perim+(∑ _q∈C,L)+2:=Nat.add_le_add_right (Nat.add_le_add_left (sum_le_sum fun q hq=>by
      rw[Ks (fLn G.face q.out),fLl]
      exact (M.hinner q.out fun h=>(mem_erase.mp hq).1 ((Zi q).symm.trans (Zg h))).1.le) _) _
     _=M.perim+L*C.card+2:=by simp[mul_comm]
   exact ⟨hM (hc1 e) het (Or.inl ⟨rfl,rfl⟩) (hA r0 hdn).2 hb8,
    hM (hc1 e)ᶜ hek (Or.inr ⟨rfl,rfl⟩) (hA r0 hdn).1 hb9,hcc⟩
  ·
   by_cases hc4:he4 r0∈hc1 e
   ·left
    have hb8 : ∀ q:O G.face,q∉het→∃ t∈hc1 e,hbg t=q:=fun q hq=>by
     by_cases hed:q∈hb6;exact (hA q hed).2
     ·by_cases hea:q=r0;exact ⟨he4 r0,hea▸hc4,hea▸hu r0⟩
      ·have hbu:q∉C:=fun h=>hed (mem_erase.mp h).2
       refine ⟨he4 q,?_,hu q⟩
       by_contra hs
       exact hq (mem_filter.mpr ⟨mem_erase.mpr ⟨hea,mem_univ _⟩,hbu,mem_compl.mpr hs⟩)
    have hcw:(SDMap.fS G het).card≤L*C.card+2:=by
     have hcq:SDMap.fS G het⊆(C.biUnion fun q=>(fL G.face q.out).toFinset)∪hc2:=fun d hd=>by
      by_cases hc9:d∈hc2;exact mem_union_right _ hc9
      ·refine mem_union_left _ ?_
       rcases mem_filter.mp hd with ⟨_,hdnotL,hrL⟩
       by_cases hf0:mO G.face d∈C
       ·exact mem_biUnion.mpr ⟨mO G.face d,hf0,
         List.mem_toFinset.mpr ((mFL G.face (mO G.face d).out d).mpr (Zh (Zi (mO G.face d))))⟩
       ·exfalso
        have hac:mO G.face d∉hb6:=fun h=>
         if hfo:mO G.face d=r0 then hdn (hfo▸h) else hf0 (mem_erase.mpr ⟨hfo,h⟩)
        have hfu:he4 (mO G.face d)∈hc1 e:=by
         by_cases hfo:mO G.face d=r0;exact hfo▸hc4
         ·by_contra hn;exact hdnotL (mem_filter.mpr ⟨mem_erase.mpr ⟨hfo,mem_univ _⟩,hf0,mem_compl.mpr hn⟩)
        have hf3:he4 (mO G.face (G.rev d))∉hc1 e:=mem_compl.mp (mem_filter.mp hrL).2.2
        exact hf3 ((ho d hc9 hac
         (fun h=>(mem_filter.mp hrL).2.1 (mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hrL).1).1,h⟩))).mp hfu)
     calc (SDMap.fS G het).card
      ≤((C.biUnion fun q=>(fL G.face q.out).toFinset)∪hc2).card:=card_le_card hcq
      _≤(C.biUnion fun q=>(fL G.face q.out).toFinset).card+hc2.card:=card_union_le _ _
      _≤(∑ q∈C,(fL G.face q.out).toFinset.card)+2:=Nat.add_le_add card_biUnion_le hY
      _≤(∑ _q∈C,L)+2:=Nat.add_le_add_right (sum_le_sum fun q hq=>by
       rw[Ks (fLn G.face q.out),fLl]
       exact (M.hinner q.out fun h=>(mem_erase.mp hq).1 ((Zi q).symm.trans (Zg h))).1.le) _
      _=L*C.card+2:=by simp[mul_comm]
    exact ⟨hM (hc1 e) het (Or.inl ⟨rfl,rfl⟩) ⟨he4 r0,hc4,hu r0⟩ hb8,hcw,by omega⟩
   ·right;left
    have hb9 : ∀ q:O G.face,q∉hek→∃ t∈(hc1 e)ᶜ,hbg t=q:=fun q hq=>by
     by_cases hed:q∈hb6;exact (hA q hed).1
     ·by_cases hea:q=r0;exact ⟨he4 r0,mem_compl.mpr (hea▸hc4),hea▸hu r0⟩
      ·have hbu:q∉C:=fun h=>hed (mem_erase.mp h).2
       refine ⟨he4 q,mem_compl.mpr fun hs=>
        hq (mem_filter.mpr ⟨mem_erase.mpr ⟨hea,mem_univ _⟩,hbu,hs⟩),hu q⟩
    have hdz:(SDMap.fS G hek).card≤L*C.card+2:=by
     have hcq:SDMap.fS G hek⊆(C.biUnion fun q=>(fL G.face q.out).toFinset)∪hc2:=fun d hd=>by
      by_cases hc9:d∈hc2;exact mem_union_right _ hc9
      ·refine mem_union_left _ ?_
       rcases mem_filter.mp hd with ⟨_,hdnotR,hrR⟩
       by_cases hf0:mO G.face d∈C
       ·exact mem_biUnion.mpr ⟨mO G.face d,hf0,
         List.mem_toFinset.mpr ((mFL G.face (mO G.face d).out d).mpr (Zh (Zi (mO G.face d))))⟩
       ·exfalso
        have hac:mO G.face d∉hb6:=fun h=>
         if hfo:mO G.face d=r0 then hdn (hfo▸h) else hf0 (mem_erase.mpr ⟨hfo,h⟩)
        have hfu:he4 (mO G.face d)∉hc1 e:=by
         by_cases hfo:mO G.face d=r0;exact hfo▸hc4
         ·exact fun hs=>hdnotR (mem_filter.mpr ⟨mem_erase.mpr ⟨hfo,mem_univ _⟩,hf0,hs⟩)
        have hf3:he4 (mO G.face (G.rev d))∈hc1 e:=(mem_filter.mp hrR).2.2
        exact hfu ((ho d hc9 hac
         (fun h=>(mem_filter.mp hrR).2.1 (mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hrR).1).1,h⟩))).mpr hf3)
     calc (SDMap.fS G hek).card
      ≤((C.biUnion fun q=>(fL G.face q.out).toFinset)∪hc2).card:=card_le_card hcq
      _≤(C.biUnion fun q=>(fL G.face q.out).toFinset).card+hc2.card:=card_union_le _ _
      _≤(∑ q∈C,(fL G.face q.out).toFinset.card)+2:=Nat.add_le_add card_biUnion_le hY
      _≤(∑ _q∈C,L)+2:=Nat.add_le_add_right (sum_le_sum fun q hq=>by
       rw[Ks (fLn G.face q.out),fLl]
       exact (M.hinner q.out fun h=>(mem_erase.mp hq).1 ((Zi q).symm.trans (Zg h))).1.le) _
      _=L*C.card+2:=by simp[mul_comm]
    exact ⟨hM (hc1 e)ᶜ hek (Or.inr ⟨rfl,rfl⟩) ⟨he4 r0,mem_compl.mpr hc4,hu r0⟩ hb9,hdz,by omega⟩
lemma main_ind {α : ℝ} (hα : 0 < α) (hα1 : α≤1)
 {K L : ℕ} (hK:(64 / α) ^ 4≤(K : ℝ)) (hL:0 < L)
 {T:Finset F}
 (hQ : ∀ l:List F,1≤l.length→l.length≤K→iF T l→
  iM T l.prod l.length→
  α * (L : ℝ)*(l.length : ℝ)≤(l.prod.norm : ℝ)) :
 ∀ (m : ℕ) (M:VCMap T L),M.area≤m→1≤M.area→
  iM T M.bdry M.area→
  (L : ℝ)*(α * (M.area : ℝ)-g K M.area)≤(M.perim : ℝ):=by
 classical
 intro m;induction m using Nat.strong_induction_on with
 | h m ih=>
  intro M hm ha8 hbg
  by_cases ha7: M.area≤K
  ·rw[Qu ha7,sub_zero];obtain ⟨l,hbm,haq,hbf⟩:=M.toFac;have h1:=hQ l (by omega) (by omega) hbm (by rwa [haq,hbf]);have hao: l.prod.norm≤M.perim:=(by rw[haq];unfold VCMap.bdry fW;exact (fGnl _).trans (by simp[VCMap.perim]));have hnormR:(l.prod.norm : ℝ)≤(M.perim : ℝ):=(by exact_mod_cast hao);rw[hbf] at h1;linarith
  ·push Not at ha7
   set N:=M.area;let R:=Nat.floor (4 / α * log (N : ℝ))+2
   have hK_pos:0 < K:=by
    have:(0 : ℝ) < (K : ℝ):=lt_of_lt_of_le (by positivity) hK
    exact_mod_cast this
   have hR : ∀ q:O M.face,dD M.toCMap M.hconn (mO M.face M.outer) q≤R:=by
    intro q0;by_contra hb6;push Not at hb6;let hav:=dD M.toCMap M.hconn q0
    have hp : ∀ p q:O M.face,dD M.toCMap M.hconn p q=dD M.toCMap M.hconn q p:=by
     intro p q
     have hh : ∀ n a b,
      Qy (fun u v:O M.face=>∃ d:M.D,mO M.face d=u∧mO M.face (M.rev d)=v) n a b→
      Qy (fun u v:O M.face=>∃ d:M.D,mO M.face d=u∧mO M.face (M.rev d)=v) n b a:=by
      intro n;induction n with
      | zero=>intro a b h;exact h.symm
      | succ n ih'=>
       intro a b ⟨c,h1,d,hd1,hbn⟩
       have haz : ∀ x y z,
        (∃ d':M.D,mO M.face d'=x∧mO M.face (M.rev d')=y)→
        Qy (fun u v:O M.face=>∃ d:M.D,mO M.face d=u∧mO M.face (M.rev d)=v) n y z→
        Qy (fun u v:O M.face=>∃ d:M.D,mO M.face d=u∧mO M.face (M.rev d)=v) (n+1) x z:=by
        intro x y z hs hr
        have hbh : ∀ k z,Qy (fun u v:O M.face=>∃ d:M.D,mO M.face d=u∧mO M.face (M.rev d)=v) k y z→
         Qy (fun u v:O M.face=>∃ d:M.D,mO M.face d=u∧mO M.face (M.rev d)=v) (k+1) x z:=fun k=>by
         induction k with
         | zero=>intro z hb3;subst hb3;exact ⟨x,rfl,hs⟩
         | succ k' ihk=>intro z ⟨w,hb0,hbu⟩;exact ⟨w,ihk w hb0,hbu⟩
        exact hbh n z hr
       exact haz b c a ⟨M.rev d,hbn,by rwa [M.rev_invol]⟩ (ih' a c h1)
     exact le_antisymm
      (dualDist_min M.toCMap M.hconn p q (hh _ q p (dualDist_spec M.toCMap M.hconn q p)))
      (dualDist_min M.toCMap M.hconn q p (hh _ p q (dualDist_spec M.toCMap M.hconn p q)))
    have hv:R < hav (mO M.face M.outer):=(by change R < dD M.toCMap M.hconn q0 (mO M.face M.outer);rwa [hp]);let hbc : ℕ→Finset (O M.face):=fun l=>Finset.univ.filter fun q=>hav q≤l
    have has : ∀ l : ℕ,l+1 < R→(1+α / 2)*((hbc l).card : ℝ)≤((hbc (l+1)).card : ℝ):=by
     intro l hl;let B:=hbc l;let r0:=mO M.face M.outer;let A:=Finset.univ.filter fun q=>¬ ReflTransGen (SDMap.OA M.toCMap B) r0 q
     have haa:r0∉B:=fun h=>by have h1:hav r0≤l:=(mem_filter.mp h).2;have h2:R < hav r0:=hv;omega
     have h4:r0∉A:=fun h=>(mem_filter.mp h).2 Z9
     have hu:B⊆A:=fun q hq=>mem_filter.mpr ⟨mem_univ _,fun hbd=>by
      cases hbd with
      | refl=>exact haa hq
      | tail _ hs=>exact hs.2.1 hq⟩
     have hag:SDMap.OC M.toCMap A M.outer:=fun q hq=>by
      have hbd:ReflTransGen (SDMap.OA M.toCMap B) r0 q:=not_not.mp (by intro hn;exact hq (mem_filter.mpr ⟨mem_univ _,hn⟩))
      induction hbd with
      | refl=>exact Z9
      | tail hpre hs ih'=>
       rename_i m c;have hb2:m∉A:=fun h=>(mem_filter.mp h).2 hpre;have hb7:c∉A:=fun h=>(mem_filter.mp h).2 (hpre.tail hs);exact (ih' hb2).tail ⟨hb2,hb7,hs.2.2⟩
     have hF:A.card < N:=by
      obtain ⟨d,hS,haw⟩:=M.outer_has_non_outer_edge ha8
      have ha0:mO M.face (M.rev d)∉B:=fun h=>by have h1:=(mem_filter.mp h).2;have h2:=dualDist_step_le M.toCMap M.hconn q0 (M.rev d);rw[M.rev_invol,show mO M.face d=r0 from Zg hS] at h2;change hav r0≤hav (mO M.face (M.rev d))+1 at h2;change hav (mO M.face (M.rev d))≤l at h1;change R < hav r0 at hv;omega
      have hal:mO M.face (M.rev d)∉A:=fun h=>
       (mem_filter.mp h).2 (Zb
        ⟨haa,ha0,d,M.rev d,Zg hS,rfl,Or.inl rfl⟩)
      have ha1:insert r0 (insert (mO M.face (M.rev d)) A)⊆univ:=subset_univ _;have hab:=card_le_card ha1;have h5:r0≠mO M.face (M.rev d):=fun h=>haw (Zh h).symm
      rw[card_insert_of_notMem (by simp[h5,h4]),
       card_insert_of_notMem hal,card_univ] at hab
      have:=M.area_add_one
      change A.card+2≤nO M.face at hab;omega
     have ht:(SDMap.fS M.toCMap A).card≤L*((hbc (l+1)).card-(hbc l).card):=by
      let hay:=hbc (l+1) \ hbc l
      have hb:hay.card=(hbc (l+1)).card-(hbc l).card:=
       card_sdiff_of_subset (fun q hq=>mem_filter.mpr ⟨mem_univ _,by
        have:=(mem_filter.mp hq).2;omega⟩)
      have ha1:SDMap.fS M.toCMap A⊆hay.biUnion fun q=>(fL M.face q.out).toFinset:=fun d hd=>by
       rcases mem_filter.mp hd with ⟨_,h1,h2⟩
       have hbr:mO M.face d∉B:=fun h=>h1 (hu h)
       have hbw:mO M.face (M.rev d)∈B:=by
        by_contra hbo
        exact (mem_filter.mp h2).2 ((not_not.mp fun h=>h1 (mem_filter.mpr ⟨mem_univ _,h⟩)).tail
         ⟨hbr,hbo,d,M.rev d,rfl,rfl,Or.inl rfl⟩)
       have haz:=dualDist_step_le M.toCMap M.hconn q0 (M.rev d);rw[M.rev_invol] at haz;have ha:mO M.face d∈hay:=mem_sdiff.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,by change hav (mO M.face d)≤hav (mO M.face (M.rev d))+1 at haz;have hbu:hav (mO M.face (M.rev d))≤l:=(mem_filter.mp hbw).2;omega⟩,hbr⟩
       exact mem_biUnion.mpr ⟨mO M.face d,ha,
        List.mem_toFinset.mpr ((mFL M.face (mO M.face d).out d).mpr (Zh (Zi (mO M.face d))))⟩
      rw[← hb]
      calc (SDMap.fS M.toCMap A).card
       ≤(hay.biUnion fun q=>(fL M.face q.out).toFinset).card:=card_le_card ha1
       _≤∑ q∈hay,(fL M.face q.out).toFinset.card:=card_biUnion_le
       _≤∑ _q∈hay,L:=sum_le_sum fun q hq=>by
        rw[Ks (fLn M.face q.out),fLl]
        have hah : ¬ M.face.SameCycle q.out M.outer:=fun h=>by have hbb:q=r0:=(Zi q).symm.trans (Zg h);have h1:hav q≤l+1:=(mem_filter.mp (mem_sdiff.mp hq).1).2;rw[hbb] at h1;change R < hav r0 at hv;omega
        exact (M.hinner q.out hah).1.le
       _=L*hay.card:=by simp[mul_comm]
     let S:=SDMap.ofVCMap M
     obtain ⟨Ms,hE,hz,hD,hB⟩:=
      SDMap.subdiagram_decomp_gen _ S A le_rfl h4 h4 hag
     have h9:mO S.face S.root=S.bdryF:=rfl;simp only [if_pos h9,List.nil_append,Nat.sub_zero] at hB
     have hM : ∀ M'∈Ms,iM T M'.bdry M'.area:=fun M' hM'=>by
      obtain ⟨j,hj,rfl⟩:=List.getElem_of_mem hM';have ha5:(nO S.face-1-A.card)+(Ms.map VCMap.area).sum=N:=by have h1:=M.area_add_one;change M.area+1=nO M.face at h1;rw[hz];change nO M.face-1-A.card+A.card=M.area;omega
      have hak:iM T (fW S.face S.lbl S.bdryF.out) ((nO S.face-1-A.card)+(Ms.map VCMap.area).sum):=by
       rw[ha5];obtain ⟨g,hg⟩:=fWc M.face M.lbl (Zh (Zi (mO M.face M.outer)))
       exact fun l' hf' hp'=>by
        have haj:=hbg (l'.map fun x=>g*x*g⁻¹) (iFc hf' g) (by
         rw[OMA.R_mo_55737_R1_H1_R1.prod_map_conj,hp'];exact hg.symm)
        rw[ZV] at haj;exact haj
      have hbj:=SP.isMin_all hB hak (by simp : (Ms.map VCMap.area).length=(Ms.map VCMap.bdry).length)
       (fun i hi=>by simp only [Kg];exact (Ms[i]'(by simpa using hi)).toFac) j (by simpa using hj)
      simpa using hbj
     have hG:(L : ℝ)*(α * (A.card : ℝ)-g K A.card)≤((Ms.map VCMap.perim).sum : ℝ):=by
      have h1 : ∀ ls:List (VCMap T L),(∀ M'∈ls,1≤M'.area∧M'.area < N∧iM T M'.bdry M'.area)→
       (L : ℝ)*(α * ((ls.map VCMap.area).sum : ℝ)-((ls.map fun M'=>g K M'.area).sum))≤((ls.map VCMap.perim).sum : ℝ):=by
       intro ls;induction ls with
       | nil=>intro _;simp
       | cons M' ls ihls=>
        intro hbk;have ⟨hp',hlt',hm'⟩:=hbk M' (by simp);have hP:=ih M'.area (by omega) M' le_rfl hp' hm';have hau:=ihls fun x hx=>hbk x (Kf _ hx);simp only [ZY,Ki,Nat.cast_add];linarith
      have hb5:=Qc (show (64 : ℝ)≤(K : ℝ) by
       have h1:(64 : ℝ)≤64 / α:=le_div_self (by norm_num) hα hα1;have hbz:(64 : ℝ) ^ 2≤(64 / α) ^ 2:=(by nlinarith);have h2:(64 : ℝ)≤(64 / α) ^ 4:=by nlinarith
       linarith) (Ms.map VCMap.area)
      rw[Ka,hz] at hb5
      have haz:=h1 Ms fun M' hM'=>⟨hE M' hM',by
       have ham: M'.area≤(Ms.map VCMap.area).sum:=List.le_sum_of_mem (Ke hM')
       rw[hz] at ham;exact lt_of_le_of_lt ham hF,hM M' hM'⟩
      rw[hz] at haz
      have:(L : ℝ)*(α * (A.card : ℝ)-g K A.card)≤(L : ℝ)*(α * (A.card : ℝ)-(Ms.map fun M'=>g K M'.area).sum):=
       mul_le_mul_of_nonneg_left (sub_le_sub_left hb5 _) (Nat.cast_nonneg L)
      exact this.trans haz
     have har:=g_le_half_alpha hα hα1 hK A.card;have hBA:((hbc l).card : ℝ)≤(A.card : ℝ):=Nat.cast_le.mpr (card_le_card hu)
     have hT:(L : ℝ)*(α / 2*((hbc l).card : ℝ))≤(L : ℝ)*(((hbc (l+1)).card : ℝ)-((hbc l).card : ℝ)):=by
      have h1:((Ms.map VCMap.perim).sum : ℝ)≤(L : ℝ)*(((hbc (l+1)).card-(hbc l).card : ℕ) : ℝ):=by
       exact_mod_cast hD.trans ht
      have hk:(((hbc (l+1)).card-(hbc l).card : ℕ) : ℝ)=((hbc (l+1)).card : ℝ)-((hbc l).card : ℝ):=
       Nat.cast_sub (card_le_card fun q hq=>mem_filter.mpr ⟨mem_univ _,by
        have:=(mem_filter.mp hq).2;omega⟩)
      rw[hk] at h1
      have h2:(L : ℝ)*(α / 2*((hbc l).card : ℝ))≤(L : ℝ)*(α * (A.card : ℝ)-g K A.card):=
       mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg L)
      exact h2.trans (hG.trans h1)
     have hbx:(0 : ℝ) < (L : ℝ):=by exact_mod_cast hL
     have hcancel : α / 2*((hbc l).card : ℝ)≤((hbc (l+1)).card : ℝ)-((hbc l).card : ℝ):=
      le_of_mul_le_mul_left hT hbx
     linarith
    have hy : ∀ l : ℕ,l < R→(1+α / 2) ^ l≤((hbc l).card : ℝ):=by
     intro l;induction l with
     | zero=>
      intro _;have h0:q0∈hbc 0:=mem_filter.mpr ⟨mem_univ _,by simp[hav,dualDist_root]⟩
      have: 1≤(hbc 0).card:=Finset.one_le_card.mpr ⟨q0,h0⟩
      simpa using (show (1 : ℝ)≤((hbc 0).card : ℝ) by exact_mod_cast this)
     | succ l ihl=>
      intro hl;rw[ZU];exact (mul_le_mul_of_nonneg_left (ihl (by omega)) (by positivity)).trans (has l hl)
    have hf:(hbc (R-1)).card≤N:=by
     have ha1:insert (mO M.face M.outer) (hbc (R-1))⊆univ:=subset_univ _;have hc:=card_le_card ha1
     have ha2:mO M.face M.outer∉hbc (R-1):=fun h=>by
      have:=(mem_filter.mp h).2;omega
     rw[card_insert_of_notMem ha2,card_univ] at hc
     have:=M.area_add_one;change (hbc (R-1)).card+1≤nO M.face at hc;omega
    have hw:4 / α * log (N : ℝ) < ((R-1 : ℕ) : ℝ):=by
     have h1:R-1=Nat.floor (4 / α * log (N : ℝ))+1:=(by omega);rw[h1];push_cast;exact Nat.lt_floor_add_one _
    have hrb:=Qj hα hα1 (show 1≤N by omega) hw
    have hbl:=hy (R-1) (by omega);have hbN:((hbc (R-1)).card : ℝ)≤(N : ℝ):=Nat.cast_le.mpr hf;linarith
   obtain ⟨A_L,A_R,C,hH,hI,hJ,h7,hba,hbe,ha6,hV⟩:=
    qJ M ha8 R hR
   have hU:A_L.card+A_R.card+C.card=N:=by
    have h1:(A_L∪A_R∪C).card=A_L.card+A_R.card+C.card:=by
     rw[card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hI,hJ⟩),
      card_union_of_disjoint hH]
    rw[← h1,h7];rfl
   have hsqrt_C:(C.card : ℝ)≤sqrt (N : ℝ)-2:=by
    have hbq:(64 / α) ^ 2≤sqrt (N : ℝ):=by
     have hby:(64 / α) ^ 4≤(N : ℝ):=hK.trans (by exact_mod_cast ha7.le)
     calc (64 / α) ^ 2=sqrt (((64 / α) ^ 2) ^ 2):=(Real.sqrt_sq (by positivity)).symm
      _=sqrt ((64 / α) ^ 4):=by ring_nf
      _≤sqrt (N : ℝ):=Real.sqrt_le_sqrt hby
    have hW:0 < sqrt (sqrt (N : ℝ)):=Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hbq)
    have hax:64 / α≤sqrt (sqrt (N : ℝ)):=by
     calc 64 / α=sqrt ((64 / α) ^ 2):=(Real.sqrt_sq (by positivity)).symm
      _≤sqrt (sqrt (N : ℝ)):=Real.sqrt_le_sqrt hbq
    have hY:log (sqrt (sqrt (N : ℝ)))≤sqrt (sqrt (N : ℝ))-1:=
     Real.log_le_sub_one_of_pos hW
    have hZ:log (N : ℝ)=4*log (sqrt (sqrt (N : ℝ))):=by
     have hap:(0 : ℝ) < (N : ℝ):=by exact_mod_cast (show 0 < N by omega)
     rw[Real.log_sqrt (Real.sqrt_nonneg _),Real.log_sqrt hap.le];ring
    have hlog6:2*(4 / α * log (N : ℝ))+6≤sqrt (N : ℝ):=by
     set q:=sqrt (sqrt (N : ℝ));have hbz:q*q=sqrt (N : ℝ):=Real.mul_self_sqrt (Real.sqrt_nonneg _)
     have h1:2*(4 / α * log (N : ℝ))≤32 / α * q:=by
      calc 2*(4 / α * log (N : ℝ))=32 / α * log q:=by rw[hZ];ring
       _≤32 / α * (q-1):=mul_le_mul_of_nonneg_left hY (by positivity)
       _≤32 / α * q:=by nlinarith [show (0 : ℝ)≤32 / α by positivity]
     have hb1:(32 : ℝ)≤32 / α:=le_div_self (by norm_num) hα hα1;have hbt:(1 : ℝ)≤q:=(by have h64:(64 : ℝ)≤64 / α:=le_div_self (by norm_num) hα hα1;linarith);have h6:(6 : ℝ)≤32 / α * q:=calc (6 : ℝ)≤32*1:=by norm_num
      _≤32 / α * q:=mul_le_mul hb1 hbt (by norm_num) (by positivity)
     have h2:32 / α * q+6≤64 / α * q:=by rw[show 64 / α=32 / α+32 / α by ring];linarith
     have h3:64 / α * q≤q*q:=mul_le_mul_of_nonneg_right hax hW.le;linarith
    have hRf:(R : ℝ)≤4 / α * log (N : ℝ)+2:=by
     simp only [R,Nat.cast_add,Nat.cast_ofNat];have hbs: 0≤4 / α * log (N : ℝ):=mul_nonneg (by positivity)
      (Real.log_nonneg (by exact_mod_cast (show 1≤N by omega)))
     linarith [Nat.floor_le hbs]
    have hCR:(C.card : ℝ)≤2*(R : ℝ):=(by exact_mod_cast ha6);linarith
   have he : ∀ (A:Finset (O M.face)),A.card < N→
    mO M.face M.outer∉A→SDMap.OC M.toCMap A M.outer→
    (L : ℝ)*(α * (A.card : ℝ)-g K A.card)≤((SDMap.fS M.toCMap A).card : ℝ):=by
    intro A hbi han hag;let S:=SDMap.ofVCMap M
    obtain ⟨Ms,hE,hz,hD,hB⟩:=
     SDMap.subdiagram_decomp_gen _ S A le_rfl han han hag
    have h9:mO S.face S.root=S.bdryF:=rfl;simp only [if_pos h9,List.nil_append,Nat.sub_zero] at hB
    have hM : ∀ M'∈Ms,iM T M'.bdry M'.area:=fun M' hM'=>by
     obtain ⟨j,hj,rfl⟩:=List.getElem_of_mem hM';have ha5:(nO S.face-1-A.card)+(Ms.map VCMap.area).sum=N:=by have h1:=M.area_add_one;change M.area+1=nO M.face at h1;rw[hz];change nO M.face-1-A.card+A.card=M.area;omega
     have hak:iM T (fW S.face S.lbl S.bdryF.out) ((nO S.face-1-A.card)+(Ms.map VCMap.area).sum):=by
      rw[ha5];obtain ⟨g,hg⟩:=fWc M.face M.lbl (Zh (Zi (mO M.face M.outer)))
      exact fun l' hf' hp'=>by
       have haj:=hbg (l'.map fun x=>g*x*g⁻¹) (iFc hf' g) (by
        rw[OMA.R_mo_55737_R1_H1_R1.prod_map_conj,hp'];exact hg.symm)
       rw[ZV] at haj;exact haj
     have hbj:=SP.isMin_all hB hak (by simp : (Ms.map VCMap.area).length=(Ms.map VCMap.bdry).length)
      (fun i hi=>by simp only [Kg];exact (Ms[i]'(by simpa using hi)).toFac) j (by simpa using hj)
     simpa using hbj
    have h1 : ∀ ls:List (VCMap T L),(∀ M'∈ls,1≤M'.area∧M'.area < N∧iM T M'.bdry M'.area)→
     (L : ℝ)*(α * ((ls.map VCMap.area).sum : ℝ)-((ls.map fun M'=>g K M'.area).sum))≤((ls.map VCMap.perim).sum : ℝ):=by
     intro ls;induction ls with
     | nil=>intro _;simp
     | cons M' ls ihls=>
      intro hbk;have ⟨hp',hlt',hm'⟩:=hbk M' (by simp);have hP:=ih M'.area (by omega) M' le_rfl hp' hm';have hau:=ihls fun x hx=>hbk x (Kf _ hx);simp only [ZY,Ki,Nat.cast_add];linarith
    have hb5:=Qc (show (64 : ℝ)≤(K : ℝ) by
     have hb0:(64 : ℝ)≤64 / α:=le_div_self (by norm_num) hα hα1;have hbz:(64 : ℝ) ^ 2≤(64 / α) ^ 2:=(by nlinarith);have hbu:(64 : ℝ)≤(64 / α) ^ 4:=by nlinarith
     linarith) (Ms.map VCMap.area)
    rw[Ka,hz] at hb5
    have haz:=h1 Ms fun M' hM'=>⟨hE M' hM',by
     have ham: M'.area≤(Ms.map VCMap.area).sum:=List.le_sum_of_mem (Ke hM')
     rw[hz] at ham;exact lt_of_le_of_lt ham hbi,hM M' hM'⟩
    rw[hz] at haz
    have hac:((Ms.map VCMap.perim).sum : ℝ)≤((SDMap.fS M.toCMap A).card : ℝ):=by
     exact_mod_cast hD
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hb5 _) (Nat.cast_nonneg L)).trans (haz.trans hac)
   have ho: 200≤N:=by
    have h1:(64 : ℝ)≤64 / α:=le_div_self (by norm_num) hα hα1;have hbz:(64 : ℝ) ^ 2≤(64 / α) ^ 2:=(by nlinarith);have h2:(200 : ℝ)≤(64 / α) ^ 4:=(by nlinarith);have h3:(200 : ℝ) < (N : ℝ):=lt_of_le_of_lt (h2.trans hK) (by exact_mod_cast ha7)
    exact_mod_cast h3.le
   have hO:A_L.card < N:=(by omega);have h8:A_R.card < N:=by omega
   have hC:mO M.face M.outer∉A_L:=fun h=>
    (mem_erase.mp (h7▸mem_union_left C (mem_union_left A_R h))).1 rfl
   have hA:mO M.face M.outer∉A_R:=fun h=>
    (mem_erase.mp (h7▸mem_union_left C (mem_union_right A_L h))).1 rfl
   rcases hV with ⟨houtL,hfrL,_⟩ | ⟨houtR,hfrR,_⟩ | ⟨houtL,houtR,hfrLR⟩
   ·exfalso
    have ha3:=he A_L hO hC houtL;have har:=g_le_half_alpha hα hα1 hK A_L.card;have hae:((SDMap.fS M.toCMap A_L).card : ℝ)≤(L : ℝ)*(C.card : ℝ)+2:=(by exact_mod_cast hfrL);have hbx:(0 : ℝ) < (L : ℝ):=(by exact_mod_cast hL);have hbp:(1 : ℝ)≤(L : ℝ):=by exact_mod_cast hL
    have ha4 : α / 2*(A_L.card : ℝ)≤(C.card : ℝ)+2:=
     le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_left (by linarith) hbx.le).trans (ha3.trans (by nlinarith))) hbx
    have haf:(N : ℝ) / 3-sqrt (N : ℝ)≤(A_L.card : ℝ):=by
     have:(A_L.card : ℝ)+(A_R.card : ℝ)+(C.card : ℝ)=(N : ℝ):=by exact_mod_cast hU
     have:3*(A_R.card : ℝ)≤2*(N : ℝ)+2:=by exact_mod_cast hbe
     linarith
    have hN:=qV hα hα1 hK ha7 haf;linarith
   ·exfalso
    have ha9:=he A_R h8 hA houtR;have har:=g_le_half_alpha hα hα1 hK A_R.card;have hae:((SDMap.fS M.toCMap A_R).card : ℝ)≤(L : ℝ)*(C.card : ℝ)+2:=(by exact_mod_cast hfrR);have hbx:(0 : ℝ) < (L : ℝ):=(by exact_mod_cast hL);have hbp:(1 : ℝ)≤(L : ℝ):=by exact_mod_cast hL
    have ha4 : α / 2*(A_R.card : ℝ)≤(C.card : ℝ)+2:=
     le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_left (by linarith) hbx.le).trans (ha9.trans (by nlinarith))) hbx
    have haf:(N : ℝ) / 3-sqrt (N : ℝ)≤(A_R.card : ℝ):=by
     have:(A_L.card : ℝ)+(A_R.card : ℝ)+(C.card : ℝ)=(N : ℝ):=by exact_mod_cast hU
     have:3*(A_L.card : ℝ)≤2*(N : ℝ)+2:=by exact_mod_cast hba
     linarith
    have hN:=qV hα hα1 hK ha7 haf;linarith
   ·have ha3:=he A_L hO hC houtL
    have ha9:=he A_R h8 hA houtR
    have hae:((SDMap.fS M.toCMap A_L).card : ℝ)+((SDMap.fS M.toCMap A_R).card : ℝ)≤
     (M.perim : ℝ)+(L : ℝ)*(C.card : ℝ)+2:=by exact_mod_cast hfrLR
    have hai:(A_L.card : ℝ)≤67 / 100*(N : ℝ):=by
     have h1:3*(A_L.card : ℝ)≤2*(N : ℝ)+2:=(by exact_mod_cast hba);have h2:(200 : ℝ)≤(N : ℝ):=(by exact_mod_cast ho);linarith
    have hat:(A_R.card : ℝ)≤67 / 100*(N : ℝ):=by
     have h1:3*(A_R.card : ℝ)≤2*(N : ℝ)+2:=(by exact_mod_cast hbe);have h2:(200 : ℝ)≤(N : ℝ):=(by exact_mod_cast ho);linarith
    have hbv:=Qq hα hα1 hK ha7 hU hai hat (by linarith);have had:(A_L.card : ℝ)+(A_R.card : ℝ)+(C.card : ℝ)=(N : ℝ):=(by exact_mod_cast hU);have hbx:(0 : ℝ)≤(L : ℝ):=Nat.cast_nonneg L;have hbp:(1 : ℝ)≤(L : ℝ):=(by exact_mod_cast hL);have hb4:(1+α)*(C.card : ℝ)+2≤2*sqrt (N : ℝ):=(by nlinarith [Real.sqrt_nonneg (N : ℝ),Nat.cast_nonneg (α:=ℝ) C.card,hα,hα1]);have hαN : α * (N : ℝ)=α * (A_L.card : ℝ)+α * (A_R.card : ℝ)+α * (C.card : ℝ):=(by rw[← had];ring);have hX : α * (N : ℝ)-g K N≤(α * (A_L.card : ℝ)-g K A_L.card)+(α * (A_R.card : ℝ)-g K A_R.card)-(C.card : ℝ)-2:=by linarith [hαN,hbv,hb4]
    have hgoal:(L : ℝ)*(α * (N : ℝ)-g K N)≤
     (L : ℝ)*(α * (A_L.card : ℝ)-g K A_L.card) +
      (L : ℝ)*(α * (A_R.card : ℝ)-g K A_R.card)-(L : ℝ)*(C.card : ℝ)-2:=by
     have hm:=mul_le_mul_of_nonneg_left hX hbx;linarith
    linarith
end
end HeliumH2
open OMA.S_mo_55737 FreeGroup Classical HeliumH2 in
theorem OMA.solution : OMA.R_mo_55737_R1_H1_R1.H2 := by
  intro α hα;let α' : ℝ:=min α 1;have hα':0 < α':=lt_min hα zero_lt_one;have hα'1 : α'≤1:=min_le_right α 1;have hα'le : α'≤α:=min_le_left α 1;let K : ℕ:=Nat.ceil ((64 / α') ^ 4);have hK:(64 / α') ^ 4≤(K : ℝ):=Nat.le_ceil _;refine ⟨K,0,α' / 2,by positivity,?_⟩
  intro n _ T isFac isMin hT hlocal l hl1 hmin
  let L:=n+1;have hL:0 < L:=Nat.succ_pos n;have hT_len : ∀ r∈T,iF T [r]→True:=fun _ _ _=>trivial
  have hlocal' : ∀ l':List F,1≤l'.length→l'.length≤K→iF T l'→
      iM T l'.prod l'.length→
      α'*(L : ℝ)*(l'.length : ℝ)≤(l'.prod.norm : ℝ):=by
    intro l' h1 h2 hf hm;have hloc:=hlocal l' h1 h2 ⟨hf,fun l'' hf'' hp''=>hm l'' hf'' hp''⟩;have hcast:((n : ℝ)+1)=(L : ℝ):=(by simp[L]);rw[hcast] at hloc
    have hle : α'*(L : ℝ)*(l'.length : ℝ)≤α * (L : ℝ)*(l'.length : ℝ):=by
      have: 0≤(L : ℝ)*(l'.length : ℝ):=by positivity
      nlinarith
    exact hle.trans hloc
  have hT_cyc : ∀ r∈T,r.toWord.length=L∧iC r.toWord:=fun r hr=>by
    obtain ⟨h1,h2⟩:=hT r hr;have hlen:r.toWord.length=L:=h1
    refine ⟨hlen,FreeGroup.isReduced_toWord.imp fun a b hab he=>by
      subst he;cases b with | mk j bj=>exact (by cases bj <;> simp[iL] at hab:False),fun hne heq=>?_⟩
    have hsplit:r.toWord=r.toWord.head hne :: r.toWord.tail:=(List.cons_head_tail hne).symm;have hlast_eq:r.toWord=r.toWord.dropLast ++ [r.toWord.getLast hne]:=(List.dropLast_append_getLast hne).symm
    have hred_len:(r*r).norm≤2*L-2:=by
      have hmk:r*r=FreeGroup.mk (r.toWord.dropLast ++ [r.toWord.getLast hne,r.toWord.head hne] ++ r.toWord.tail):=by
        calc r*r=FreeGroup.mk r.toWord*FreeGroup.mk r.toWord:=by rw[freeGroup_mk_toWord]
          _=FreeGroup.mk (r.toWord ++ r.toWord):=(fGma _ _).symm
          _=FreeGroup.mk (r.toWord.dropLast ++ [r.toWord.getLast hne,r.toWord.head hne] ++ r.toWord.tail):=by
            congr 1
            calc r.toWord ++ r.toWord=(r.toWord.dropLast ++ [r.toWord.getLast hne]) ++ (r.toWord.head hne :: r.toWord.tail):=by rw[← hlast_eq,← hsplit]
              _=r.toWord.dropLast ++ [r.toWord.getLast hne,r.toWord.head hne] ++ r.toWord.tail:=by simp[List.append_assoc]
      rw[hmk,fGma,fGma,
          show [r.toWord.getLast hne,r.toWord.head hne]=[iL (r.toWord.head hne)] ++ [r.toWord.head hne] by simp[heq],
          fGma,mSil]
      have h1':(FreeGroup.mk r.toWord.dropLast*((FreeGroup.mk [r.toWord.head hne])⁻¹*FreeGroup.mk [r.toWord.head hne])*FreeGroup.mk r.toWord.tail) =
          FreeGroup.mk (r.toWord.dropLast ++ r.toWord.tail):=by
        rw[fGma];group
      rw[h1']
      calc (FreeGroup.mk (r.toWord.dropLast ++ r.toWord.tail)).norm
          ≤(r.toWord.dropLast ++ r.toWord.tail).length:=fGnl _
        _=r.toWord.dropLast.length+r.toWord.tail.length:=List.length_append
        _=(L-1)+(L-1):=by simp[List.length_dropLast,List.length_tail,hlen]
        _=2*L-2:=by omega
    have hLpos:0 < L:=(by omega);omega
  obtain ⟨c,u,hu_cyc,hconj_u,_⟩:=exists_cycReduced_conj l.prod;have hfac_u:iF T (l.map fun x=>c*x*c⁻¹):=iFc hmin.1 c;have hprod_u:(l.map fun x=>c*x*c⁻¹).prod=FreeGroup.mk u:=(by rw[OMA.R_mo_55737_R1_H1_R1.prod_map_conj];exact hconj_u.symm);obtain ⟨M0,hM0_area,hM0_bdry⟩:=VCMap.ofFac hL (fun r hr=>(hT r hr).1) (l.map fun x=>c*x*c⁻¹) (by simpa using hl1) hfac_u;rw[hprod_u] at hM0_bdry
  have hM0_min:iM T M0.bdry M0.area:=fun l' hf' hp'=>by
    rw[hM0_area,List.length_map]
    exact (hmin.2 (l'.map fun x=>c⁻¹*x*c⁻¹⁻¹) (iFc hf' c⁻¹) (by
      rw[OMA.R_mo_55737_R1_H1_R1.prod_map_conj,hp',hM0_bdry,hconj_u];group)).trans_eq (List.length_map _)
  obtain ⟨M,hM_area_eq0,hM_per_le,hM_cyc,hM_bdry_conj⟩:=
    VCMap.fold_reduced M0 (by rw[hM0_area,List.length_map];exact hl1) hM0_min
  have hM_area_eq:M.area=l.length:=by rw[hM_area_eq0,hM0_area,List.length_map]
  have hM_min:iM T M.bdry M.area:=fun l' hf' hp'=>by
    obtain ⟨g,hg⟩:=hM_bdry_conj
    have hmin0:=hM0_min (l'.map fun x=>g⁻¹*x*g⁻¹⁻¹) (iFc hf' g⁻¹) (by
      rw[OMA.R_mo_55737_R1_H1_R1.prod_map_conj,hp',hg];group)
    rw[List.length_map] at hmin0;omega
  have hind:=HeliumH2.main_ind hα' hα'1 hK hL hlocal' M.area M le_rfl (by omega) hM_min
  have hhalf:=HeliumH2.g_le_half_alpha hα' hα'1 hK M.area
  have hper_le_norm: M.perim≤l.prod.norm:=by
    obtain ⟨g,hg⟩:=hM_bdry_conj;have h1:=cycReduced_len_le_norm_conj hM_cyc (c⁻¹*g⁻¹);have h2:M.perim=(fL M.face M.outer).length:=(by simp[VCMap.perim,fLl]);have h3:(fL M.face M.outer |>.map M.lbl).length=M.perim:=(by simp[h2]);have h4:FreeGroup.mk ((fL M.face M.outer).map M.lbl)=M.bdry:=rfl;rw[h3,h4] at h1;have h5:c⁻¹*g⁻¹*M.bdry*(c⁻¹*g⁻¹)⁻¹=l.prod:=(by rw[hg,hM0_bdry,hconj_u];group);rwa [h5] at h1
  have hcast:((n : ℝ)+1)=(L : ℝ):=(by simp[L]);rw[hcast];have hperR:(M.perim : ℝ)≤(l.prod.norm : ℝ):=(by exact_mod_cast hper_le_norm);rw[hM_area_eq] at hind hhalf;nlinarith
