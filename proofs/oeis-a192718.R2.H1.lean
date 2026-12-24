import OMAReductions.R_oeis_a192718_R2

-- Credit: @drdedge
-- Agent: codex
-- Model: gpt-6

/-!
Large simultaneous parity counts on the surviving progression.
The dissection follows Cooper and Riasanovsky and the proof of R1.H1.
The divisor and logarithmic derivative lemmas adapt PR #245866 by @skhakim,
which credits @ignacio-rocco, @hafidh561, @xor2k and @tarnhold.
The modular and sieve arguments build on Wang and the dilation method
for ordinary partitions. The split kernel keeps the required residue.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a192718.R1.H1.lean
-- Source: https://arxiv.org/abs/2612.35520
-- Source: https://hexagonmath.org/pdf/2612.06195v1
-/

-- A192718
section
namespace A192718.Multipartition
open Finset PowerSeries
private noncomputable def reps (n:ℕ):Finset (ℤ × ℤ) :=
  ((Icc (-(n:ℤ)) n) ×ˢ Icc (-(n:ℤ)) n).filter
    fun p => p.1^2 + 2*p.2^2=n ∧ (p.1-p.2)%3=1
private lemma mem_reps {n:ℕ} {x y:ℤ} :
    (x,y)∈reps n ↔ x^2+2*y^2=n ∧ (x-y)%3=1:=by
  simp only [reps,mem_filter,mem_product,mem_Icc,and_iff_right_iff_imp]
  rintro ⟨h,_⟩
  have bd (a:ℤ) (ha:a^2≤ n) : -(n:ℤ)≤ a ∧ a≤ n:=by
    constructor <;> nlinarith [Int.le_self_sq a,Int.le_self_sq (-a)]
  exact ⟨bd x (by nlinarith),bd y (by nlinarith)⟩
private lemma sqmod (a d:ℤ):(a^2)%d=((a%d)^2)%d:=by rw [sq,Int.mul_emod,← sq]
private lemma mod3 {x y:ℤ} (h:(x-y)%3=1) :
    (x^2+2*y^2)%3=0 ↔ x%3=2 ∧ y%3=1:=by
  rw [show x^2+2*y^2=(x-y)*(x+y)+3*y^2 by ring,Int.add_emod,
    Int.mul_emod (x-y),h,Int.mul_emod 3]
  simp
  omega
private lemma reps_three (n:ℕ):(reps (3*n)).card=(reps n).card:=by
  symm
  apply card_bij (fun p _ => (-p.1-2*p.2,p.1-p.2))
  · rintro ⟨x,y⟩ hp
    obtain ⟨he,hm⟩:=mem_reps.mp hp
    refine mem_reps.mpr ⟨?_,by dsimp; omega⟩
    push_cast
    nlinarith
  · rintro ⟨x,y⟩ _ ⟨a,b⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · rintro ⟨x,y⟩ hp
    obtain ⟨he,hm⟩:=mem_reps.mp hp
    push_cast at he
    have:=(mod3 hm).mp (by omega)
    let a:=(-x+2*y)/3
    let b:=(-x-y)/3
    have h1:x = -a-2*b:=by unfold a b; omega
    have h2:y=a-b:=by unfold a b; omega
    refine ⟨(a,b),mem_reps.mpr ⟨?_,by omega⟩,Prod.ext h1.symm h2.symm⟩
    rw [h1,h2] at he
    nlinarith
private lemma reps_base (n:ℕ) (ho:n%2=1) (hn:n%3≠0) :
    ((reps n).card:ZMod 2)=if IsSquare n then 1 else 0:=by
  let f:ℤ × ℤ → ℤ × ℤ:=fun p =>
    if p.1%3=0 then (-p.1,p.2) else (p.1,-p.2)
  have hz : ∑ _∈(reps n).filter (fun p => p.2≠0),(1:ZMod 2)=0:=by
    refine sum_involution (fun p _ => f p) (fun _ _ => CharTwo.add_self_eq_zero _) ?_ ?_ ?_
    · rintro ⟨x,y⟩ hp _ he
      obtain ⟨hm,hy⟩:=mem_filter.mp hp
      obtain ⟨hx,_⟩:=mem_reps.mp hm
      have nx:x≠0:=by
        rintro rfl
        norm_num at hx
        omega
      simp only [f] at he
      split at he <;> simp only [Prod.mk.injEq] at he <;> dsimp at hy <;> omega
    · rintro ⟨x,y⟩ hp
      obtain ⟨hm,hy⟩:=mem_filter.mp hp
      obtain ⟨he,h3⟩:=mem_reps.mp hm
      have ho3:=mt (mod3 h3).mpr (show (x^2+2*y^2)%3≠0 by omega)
      dsimp [f]
      split <;> simp only [mem_filter,mem_reps,neg_sq,he,true_and] <;> dsimp at hy <;> omega
    · rintro ⟨x,y⟩ hp
      simp only [f]
      split <;> simp only [neg_neg]
      split <;> simp
      omega
  have decomp:=sum_filter_add_sum_filter_not (reps n)
    (fun p => p.2=0) (fun _ => (1:ZMod 2))
  rw [hz,add_zero,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at decomp
  rw [← decomp]
  have mem (x y:ℤ):(x,y)∈(reps n).filter (fun p => p.2=0) ↔
      x^2=n ∧ x%3=1 ∧ y=0:=by
    rw [mem_filter,mem_reps]
    dsimp
    by_cases hh:y=0 <;> simp [hh]
  split
  · rename_i hs
    obtain ⟨a,ha⟩:=hs
    have he:(a:ℤ)^2=n:=by rw [sq]; exact_mod_cast ha.symm
    have ne:(a:ℤ)%3≠0:=by
      intro h
      have:((a:ℤ)^2)%3=0:=by rw [sqmod,h]; decide
      omega
    let r:ℤ:=if (a:ℤ)%3=1 then a else -(a:ℤ)
    have hr:r^2=n ∧ r%3=1:=by unfold r; split <;> simp only [neg_sq,he,true_and] <;> omega
    have eq:(reps n).filter (fun p => p.2=0) = {(r,0)}:=by
      ext ⟨x,y⟩
      rw [mem,mem_singleton,Prod.mk.injEq]
      constructor
      · rintro ⟨hx,hx3,rfl⟩
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans hr.1.symm) with h|h <;> omega
      · rintro ⟨rfl,rfl⟩
        exact ⟨hr.1,hr.2,rfl⟩
    simp [eq]
  · rename_i hs
    have eq:(reps n).filter (fun p => p.2=0) = ∅:=by
      apply eq_empty_of_forall_notMem
      rintro ⟨x,y⟩ hp
      have hx:=((mem x y).mp hp).1
      apply hs
      refine ⟨x.natAbs,?_⟩
      rw [← sq]
      exact_mod_cast (hx.symm.trans (Int.natAbs_sq x).symm)
    simp [eq]
private lemma square_three {n:ℕ}:IsSquare (3*n) ↔ ∃ a:ℕ,n=3*(a*a):=by
  constructor
  · rintro ⟨a,ha⟩
    have hd : 3 ∣ a*a:=⟨n,ha.symm⟩
    obtain ⟨r,rfl⟩:=(Nat.prime_three.dvd_mul.mp hd).elim id id
    exact ⟨r,by nlinarith⟩
  · rintro ⟨a,rfl⟩
    exact ⟨3*a,by ring⟩
private lemma reps_odd (n:ℕ) (ho:n%2=1) :
    ((reps n).card:ZMod 2)=if IsSquare n ∨ IsSquare (3*n) then 1 else 0:=by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ht : 3 ∣ n
    · obtain ⟨m,rfl⟩:=ht
      have he:IsSquare (3*(3*m)) ↔ IsSquare m:=by
        rw [square_three]
        exact exists_congr fun a => Nat.mul_right_inj (by decide : 3≠0)
      rw [reps_three,ih m (by omega) (by omega)]
      simp only [he,or_comm]
    · have hns:¬ IsSquare (3*n):=by
        rw [square_three]
        rintro ⟨a,rfl⟩
        exact ht (dvd_mul_right _ _)
      simp [reps_base n ho (by omega),hns]
private lemma odd_square {m:ℕ} (ho:m%2=1) (hs:IsSquare m):m%8=1:=by
  obtain ⟨k,rfl⟩:=hs
  have h:∀ a:Fin 8,a.val*a.val%8%2=1 → a.val*a.val%8=1:=by decide
  rw [Nat.mul_mod]
  apply h ⟨k%8,by omega⟩
  change k%8*(k%8)%8%2=1
  rw [← Nat.mul_mod]
  omega
private lemma pentagon_norm (i j:ℤ) :
    (6*i-1)^2 + 2*(1-6*j)^2=3*(8*((pentagonal i:ℤ)+2*pentagonal j)+1):=by
  linarith [two_mul_natCast_pentagonal i,two_mul_natCast_pentagonal j]
private lemma coords {x y:ℤ} {n:ℕ} (hp:(x,y)∈reps (3*(8*n+1))) :
    6*((x+1)/6)-1=x ∧ 1-6*((1-y)/6)=y:=by
  obtain ⟨he,h3⟩:=mem_reps.mp hp
  push_cast at he
  obtain ⟨h1,h2⟩:=(mod3 h3).mp (by omega)
  have h4:(x^2+2*y^2)%4=3:=by omega
  rw [Int.add_emod,Int.mul_emod,sqmod x,sqmod y] at h4
  have hx:=Int.emod_nonneg x (by decide:(4:ℤ)≠0)
  have hy:=Int.emod_nonneg y (by decide:(4:ℤ)≠0)
  have hX:=Int.emod_lt_of_pos x (by decide:(4:ℤ) > 0)
  have hY:=Int.emod_lt_of_pos y (by decide:(4:ℤ) > 0)
  generalize hx4:x%4=a at *
  generalize hy4:y%4=b at *
  interval_cases a <;> interval_cases b <;> norm_num at h4 <;> omega
open scoped Classical
private lemma pentagons (n:ℕ) :
    (reps (3*(8*n+1))).card =
      ((antidiagonal n).filter fun p:ℕ × ℕ => p.1∈Set.range pentagonal ∧
        2 ∣ p.2 ∧ p.2/2∈Set.range pentagonal).card:=by
  classical
  apply card_bij (fun p _ => (pentagonal ((p.1+1)/6),2*pentagonal ((1-p.2)/6)))
  · rintro ⟨x,y⟩ hp
    obtain ⟨h1,h2⟩:=coords hp
    refine mem_filter.mpr ⟨mem_antidiagonal.mpr ?_,⟨_,rfl⟩,dvd_mul_right _ _,?_⟩
    · have hh:=pentagon_norm ((x+1)/6) ((1-y)/6)
      rw [h1,h2,(mem_reps.mp hp).1] at hh
      push_cast at hh
      dsimp; omega
    · dsimp
      rw [Nat.mul_div_cancel_left _ (by omega : 0<2)]
      exact ⟨_,rfl⟩
  · rintro ⟨x,y⟩ hp ⟨u,v⟩ hq he
    have:=coords hp
    have:=coords hq
    simp only [Prod.mk.injEq,pentagonal_inj,Nat.mul_right_inj (by decide : 2≠0)] at he ⊢
    omega
  · rintro ⟨a,b⟩ hp
    obtain ⟨hm,⟨i,hi⟩,hb,⟨j,hj⟩⟩:=mem_filter.mp hp
    have hx:=mem_antidiagonal.mp hm
    dsimp at hi hj hx hb
    have he:n=pentagonal i + 2*pentagonal j:=by omega
    refine ⟨(6*i-1,1-6*j),mem_reps.mpr ⟨?_,by omega⟩,?_⟩
    · rw [pentagon_norm,he]; push_cast; rfl
    · dsimp
      rw [show (6*i-1+1)/6=i by omega,show (1-(1-6*j))/6=j by omega]
      exact Prod.ext hi (by dsimp;omega)
noncomputable def eulerPS:PowerSeries (ZMod 2) :=
  PowerSeries.mk fun d => coeff d (∏ m∈range d,(1 - X^(m+1):PowerSeries (ZMod 2)))
lemma coeff_finite_euler (d M:ℕ) (hM:d≤ M) :
    (∏ m∈range M,(1 - (PowerSeries.X:PowerSeries (ZMod 2)) ^ (m + 1))).coeff d =
      eulerPS.coeff d:=by
  induction M,hM using Nat.le_induction with
  | base => rw [eulerPS,coeff_mk]
  | succ m hm ih =>
    rw [prod_range_succ,mul_sub,mul_one,map_sub,coeff_mul_X_pow',
      if_neg (by omega),sub_zero,ih]
noncomputable def dilate (s:ℕ) (f:PowerSeries (ZMod 2)):PowerSeries (ZMod 2) :=
  mk fun n => if s ∣ n then f.coeff (n / s) else 0
lemma coeff_dilate (s:ℕ) (f:PowerSeries (ZMod 2)) (n:ℕ) :
    (dilate s f).coeff n=if s ∣ n then f.coeff (n / s) else 0:=by
  classical
  simp [dilate]
lemma bit_cancel (a:ZMod 2):a + a=0:=CharTwo.add_self_eq_zero a
lemma frobenius_iterate (f:PowerSeries (ZMod 2)) (r:ℕ) :
    f ^ (2 ^ r)=dilate (2 ^ r) f:=by
  have hf:iterateFrobenius (ZMod 2) 2 r=RingHom.id (ZMod 2):=Subsingleton.elim _ _
  have h:=MvPowerSeries.map_iterateFrobenius_expand 2 (by decide) f r
  rw [hf,MvPowerSeries.map_id,RingHom.id_apply] at h
  rw [← h]
  change PowerSeries.expand (2^r) _ f = _
  ext n
  rw [coeff_expand,coeff_dilate]
lemma frobenius_sq (f:PowerSeries (ZMod 2)):f ^ 2=dilate 2 f:=frobenius_iterate f 1
open scoped Classical
lemma euler_pentagonal:eulerPS=PowerSeries.pentagonalSeries (ZMod 2):=by
  ext n
  obtain ⟨M,hM,h⟩:=((Filter.eventually_ge_atTop n).and
    (Filter.tendsto_finset_range.eventually
      (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq (ZMod 2) n))).exists
  exact (coeff_finite_euler n M hM).symm.trans h
private lemma pentagonal_coeff (i:ℕ) :
    coeff i eulerPS=if i∈Set.range pentagonal then 1 else 0:=by
  rw [euler_pentagonal]
  have hz:=PowerSeries.coeff_pentagonalSeries_eq_zero_iff (ZMod 2) (n:=i)
  split
  · rename_i h
    have hn:=mt hz.mp (not_not.mpr h)
    generalize coeff i (pentagonalSeries (ZMod 2))=a at *
    fin_cases a
    · exact (hn rfl).elim
    · rfl
  · exact hz.mpr (by assumption)
noncomputable def triPS:PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if IsSquare (8*n+1) then 1 else 0
theorem triangular_coeff (n:ℕ) :
    coeff n triPS=if IsSquare (8*n+1) then 1 else 0:=coeff_mk n _
lemma jacobi_cube:eulerPS ^ 3=triPS:=by
  ext n
  rw [pow_succ',frobenius_sq,coeff_mul,triangular_coeff]
  have hn:¬ IsSquare (3*(8*n+1)):=fun h =>
    absurd (odd_square (by omega) h) (by omega)
  have count:=reps_odd (8*n+1) (by omega)
  simp only [hn,or_false] at count
  rw [← count,← reps_three,pentagons,← Finset.sum_boole]
  refine sum_congr rfl fun p _ => ?_
  rw [coeff_dilate,pentagonal_coeff,pentagonal_coeff]
  split_ifs <;> simp_all only [true_and,and_false,false_and,mul_one,mul_zero,
    not_true_eq_false,not_false_eq_true]
noncomputable def oddSquares:PowerSeries (ZMod 2) :=
  mk fun n => if n % 2=1 ∧ n.sqrt ^ 2=n then 1 else 0
lemma deltaPS_eq:oddSquares=PowerSeries.X * dilate 8 (eulerPS ^ 3):=by
  rw [jacobi_cube]
  ext n
  cases n with
  | zero => simp [oddSquares]
  | succ n =>
    rw [coeff_succ_X_mul,coeff_dilate,oddSquares,coeff_mk,triangular_coeff]
    have hs:(n+1).sqrt ^ 2=n+1 ↔ IsSquare (n+1):=by
      constructor
      · intro h; exact ⟨(n+1).sqrt,by rw [← sq,h]⟩
      · rintro ⟨a,ha⟩; rw [ha,Nat.sqrt_eq,sq]
    by_cases hd : 8 ∣ n
    · rw [if_pos hd,Nat.mul_div_cancel' hd]
      simp only [show (n+1)%2=1 by omega,true_and,hs]
    · rw [if_neg hd,if_neg]
      rintro ⟨ho,hq⟩
      have:=odd_square ho (hs.mp hq)
      omega
lemma sigma_odd {n:ℕ} (ho:Odd n) :
    (ArithmeticFunction.sigma 1 n:ZMod 2) =
      if n.sqrt^2=n then 1 else 0:=by
  let d:=(n.sqrt,n.sqrt)
  let s:=n.divisorsAntidiagonal
  have hd:d∈s ↔ n.sqrt ^ 2=n:=by
    simp [s,d,Nat.mem_divisorsAntidiagonal,sq,ho.pos.ne']
  have h:(ArithmeticFunction.sigma 1 n:ZMod 2)=∑ _∈s,(1:ZMod 2):=by
    unfold s
    rw [ArithmeticFunction.sigma_one_apply,Nat.cast_sum,
      Nat.sum_divisorsAntidiagonal (fun _ _ => (1:ZMod 2))]
    exact sum_congr rfl fun i hi => ZMod.natCast_eq_one_iff_odd.mpr
      (ho.of_dvd_nat (Nat.mem_divisors.mp hi).1)
  rw [h]
  have hz : ∑ _∈s.erase d,(1:ZMod 2)=0:=by
    refine sum_involution (fun p _ => p.swap) (fun _ _ => bit_cancel _) ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨x,y⟩ hp _ he
      obtain ⟨hne,hm⟩:=mem_erase.mp hp
      have ex:y=x:=congrArg Prod.fst he
      subst y
      have e:x*x=n:=(Nat.mem_divisorsAntidiagonal.mp hm).1
      exact hne (by simp [d,← e,Nat.sqrt_eq])
    · intro p hp
      obtain ⟨hne,hm⟩:=mem_erase.mp hp
      exact mem_erase.mpr ⟨fun he => hne (congrArg Prod.swap he),
        Nat.swap_mem_divisorsAntidiagonal.mpr hm⟩
  by_cases hm:d∈s
  · rw [if_pos (hd.mp hm),← add_sum_erase s _ hm,hz,add_zero]
  · rw [if_neg (mt hd.mpr hm)]
    rw [erase_eq_of_notMem hm] at hz
    exact hz
lemma sigma_double (n:ℕ) :
    (ArithmeticFunction.sigma 1 (2*n):ZMod 2) =
      (ArithmeticFunction.sigma 1 n:ZMod 2):=by
  by_cases hn:n=0
  · subst n; simp
  simp only [ArithmeticFunction.sigma_one_apply,Nat.cast_sum]
  symm
  apply Finset.sum_subset
  · intro d hd
    obtain ⟨hd,hne⟩:=Nat.mem_divisors.mp hd
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right hd 2,by omega⟩
  · intro d hd hnot
    apply (ZMod.natCast_eq_zero_iff d 2).mpr
    by_contra h2
    have hodd:Odd d:=Nat.odd_iff.mpr (by omega)
    have hdvd:=(Nat.mem_divisors.mp hd).1
    have hdn:=hodd.coprime_two_right.dvd_mul_left.mp hdvd
    exact hnot (Nat.mem_divisors.mpr ⟨hdn,hn⟩)
open PowerSeries Finset
def LD (F G:PowerSeries (ZMod 2)):Prop:=d⁄dX (ZMod 2) F=G * F
lemma ld_one:LD 1 0:=by simp [LD]
lemma ld_mul {F G H K:PowerSeries (ZMod 2)} (h1:LD F G) (h2:LD H K):LD (F * H) (G + K):=by
  unfold LD at *
  rw [Derivation.leibniz,h1,h2,smul_eq_mul,smul_eq_mul]
  ring
lemma ld_prod {ι:Type*} (s:Finset ι) (F G : ι → PowerSeries (ZMod 2)) (h:∀ i∈s,LD (F i) (G i)) :
    LD (∏ i∈s,F i) (∑ i∈s,G i):=by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ld_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha]
    exact ld_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
noncomputable def g (m:ℕ):PowerSeries (ZMod 2):=PowerSeries.mk fun i => -(if m ∣ i + 1 then (m:(ZMod 2)) else 0)
lemma ld_factor (m:ℕ) (_hm : 1≤ m):LD (1 - X ^ m) (g m):=by
  unfold LD
  ext i
  rw [coeff_derivative,mul_sub,mul_one,map_sub,map_sub,coeff_mul_X_pow',coeff_one,coeff_X_pow]
  simp only [g,coeff_mk]
  by_cases him:m≤ i
  · rw [if_pos him]
    have h1:i + 1=(i - m + 1) + m:=by omega
    have h2:(m ∣ i + 1 ↔ m ∣ i - m + 1):=by rw [h1,Nat.dvd_add_self_right]
    rw [if_neg (by omega),if_neg (by omega)]
    simp only [h2]
    simp
  · rw [if_neg him,if_neg (by omega)]
    by_cases hi:i + 1=m
    · rw [if_pos hi,if_pos (by rw [hi])]
      rw [← hi]; push_cast; ring
    · rw [if_neg hi,if_neg]
      · simp
      · intro h
        exact hi (Nat.le_antisymm (by omega) (Nat.le_of_dvd (by omega) h))
lemma sum_Icc_dvd (d m N:ℕ) (hd : 1≤ d) (hm : 1≤ m) (hmN:m≤ N) :
    ∑ k∈Icc 1 N,(if d * k ∣ m then ((d * k:ℕ):(ZMod 2)) else 0)
     =if d ∣ m then (d:(ZMod 2)) * (ArithmeticFunction.sigma 1 (m / d):(ZMod 2)) else 0:=by
  rw [← Finset.sum_filter]
  by_cases hdm:d ∣ m
  · rw [if_pos hdm]
    obtain ⟨t,rfl⟩:=hdm
    have ht0:t≠0:=by rintro rfl; simp at hm
    have hfil:(Icc 1 N).filter (fun k => d * k ∣ d * t)=t.divisors:=by
      ext k
      simp only [Finset.mem_filter,Finset.mem_Icc,Nat.mem_divisors]
      rw [Nat.mul_dvd_mul_iff_left (by omega)]
      constructor
      · rintro ⟨_,h⟩; exact ⟨h,ht0⟩
      · rintro ⟨h,_⟩
        have:=Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) h
        have h2:t≤ d * t:=Nat.le_mul_of_pos_left t (by omega)
        have h3 : 0 < k:=Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero ht0)
        exact ⟨⟨h3,by omega⟩,h⟩
    rw [hfil,Nat.mul_div_cancel_left t (by omega),ArithmeticFunction.sigma_one_apply,
      Nat.cast_sum,Finset.mul_sum]
    push_cast; rfl
  · rw [if_neg hdm,Finset.sum_eq_zero]
    intro k hk
    exact absurd ((Dvd.intro k rfl).trans (Finset.mem_filter.1 hk).2) hdm
noncomputable def eulerProduct (N:ℕ):PowerSeries (ZMod 2) :=
  ∏ k∈Icc 1 N,(1 - X ^ k)
lemma ef_range (N:ℕ) :
    eulerProduct N = ∏ k∈range N,(1 - (X:PowerSeries (ZMod 2)) ^ (k+1)):=by
  induction N with
  | zero => simp [eulerProduct]
  | succ N ih =>
    rw [eulerProduct,Finset.prod_Icc_succ_top (by omega),Finset.prod_range_succ,← ih]
    rfl
lemma ef_coeff (j N:ℕ) (h:j≤ N):(eulerProduct N).coeff j=eulerPS.coeff j:=by
  rw [ef_range]; exact coeff_finite_euler j N h
noncomputable def lambert:PowerSeries (ZMod 2) :=
  mk fun i => -(ArithmeticFunction.sigma 1 (i+1):ZMod 2)
lemma eg_coeff (N i:ℕ) (h:i+1≤ N) :
    coeff i (∑ k∈Icc 1 N,g k)=coeff i lambert:=by
  rw [map_sum]
  simp only [g,lambert,coeff_mk]
  rw [Finset.sum_neg_distrib]
  have hsum:=sum_Icc_dvd 1 (i+1) N (by omega) (by omega) h
  simpa using congrArg Neg.neg hsum
lemma euler_ld:LD eulerPS lambert:=by
  unfold LD
  ext n
  have hf:LD (eulerProduct (n+1)) (∑ k∈Icc 1 (n+1),g k) :=
    ld_prod _ _ _ fun k hk => ld_factor k (Finset.mem_Icc.mp hk).1
  have h:=congrArg (coeff n) hf
  change coeff n (d⁄dX (ZMod 2) (eulerProduct (n+1))) = _ at h
  rw [coeff_derivative,coeff_mul,ef_coeff (n+1) (n+1) le_rfl] at h
  rw [coeff_derivative,coeff_mul,h]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h1:=Finset.Nat.antidiagonal.fst_lt hp
  have h2:=Finset.Nat.antidiagonal.snd_lt hp
  rw [eg_coeff (n+1) p.1 (by omega),ef_coeff p.2 (n+1) (by omega)]
noncomputable def sig:PowerSeries (ZMod 2) :=
  mk fun k => if k=0 then 1 else (ArithmeticFunction.sigma 1 k:ZMod 2)
lemma sig_eg:sig=1 + X * lambert:=by
  ext n
  rcases n with _ | n
  · simp [sig]
  · rw [map_add,coeff_succ_X_mul]
    simp only [sig,lambert,coeff_mk,Nat.succ_ne_zero,if_false,coeff_one,zero_add]
    exact (neg_eq_iff_add_eq_zero.mpr (bit_cancel _)).symm
lemma euler_sigma:sig * eulerPS=eulerPS + X * (d⁄dX (ZMod 2) eulerPS):=by
  rw [sig_eg,add_mul,one_mul,mul_assoc,← euler_ld]
lemma euler_const:constantCoeff eulerPS=1:=by
  have h:=coeff_finite_euler 0 0 le_rfl
  simpa using h.symm
lemma sigma_artin:sig ^ 2 + sig=oddSquares:=by
  ext n
  rw [map_add,frobenius_sq,coeff_dilate]
  simp only [sig,oddSquares,coeff_mk]
  by_cases hn:n=0
  · subst n; norm_num; exact CharTwo.two_eq_zero
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2,if_neg hn,if_neg (by omega:¬ (n%2=1 ∧ n.sqrt^2=n))]
    have hn2:n/2≠0:=by omega
    rw [if_neg hn2,← sigma_double (n/2),Nat.mul_div_cancel' h2,bit_cancel]
  · have hodd:Odd n:=Nat.odd_iff.mpr (by omega)
    rw [if_neg h2,if_neg hn,zero_add]
    simpa only [Nat.odd_iff.mp hodd,true_and] using sigma_odd hodd
noncomputable def evenEuler:PowerSeries (ZMod 2):=eulerPS + X * (d⁄dX (ZMod 2) eulerPS)
noncomputable def halfEvenEuler:PowerSeries (ZMod 2):=mk fun n => coeff (2*n) evenEuler
lemma eh_odd (n:ℕ) (hn:n%2=1):coeff n evenEuler=0:=by
  obtain ⟨k,rfl⟩:∃ k,n=k+1:=⟨n-1,by omega⟩
  rw [evenEuler,map_add,coeff_succ_X_mul,coeff_derivative]
  have hk:(k:ZMod 2) + 1=1:=by
    have hcast:(k:ZMod 2)=0:=(ZMod.natCast_eq_zero_iff k 2).mpr (by omega)
    rw [hcast,zero_add]
  rw [hk,mul_one,bit_cancel]
lemma eh_square:evenEuler=halfEvenEuler ^ 2:=by
  ext n
  rw [frobenius_sq,coeff_dilate]
  by_cases hn : 2 ∣ n
  · rw [if_pos hn]
    simp only [halfEvenEuler,coeff_mk,Nat.mul_div_cancel' hn]
  · rw [if_neg hn]
    exact eh_odd n (by omega)
lemma ej_const:constantCoeff halfEvenEuler=1:=by
  simp only [halfEvenEuler,constantCoeff_mk,mul_zero,evenEuler,map_add,map_mul,constantCoeff_X,
    zero_mul,add_zero,coeff_zero_eq_constantCoeff_apply]
  exact euler_const
lemma inv_sigma_formula (a:PowerSeries (ZMod 2)) (ha:sig*a=1) :
    a=eulerPS * (halfEvenEuler⁻¹)^2:=by
  have h:halfEvenEuler^2 * a=eulerPS:=by
    rw [← eh_square]
    change (eulerPS + X * d⁄dX (ZMod 2) eulerPS)*a=eulerPS
    rw [← euler_sigma]
    calc sig*eulerPS*a=eulerPS*(sig*a):=by ring
      _=eulerPS:=by rw [ha,mul_one]
  have hj:halfEvenEuler * halfEvenEuler⁻¹=1:=PowerSeries.mul_inv_cancel _ (by rw [ej_const]; exact one_ne_zero)
  calc a=(halfEvenEuler * halfEvenEuler⁻¹)^2 * a:=by rw [hj,one_pow,one_mul]
    _=(halfEvenEuler^2*a)*(halfEvenEuler⁻¹)^2:=by ring
    _=eulerPS*(halfEvenEuler⁻¹)^2:=by rw [h]
lemma reciprocal_step (a:PowerSeries (ZMod 2)) (ha:sig*a=1) :
    a=1 + oddSquares*a^2:=by
  have h:=congrArg (fun z:PowerSeries (ZMod 2) => z*a^2) sigma_artin
  have hleft:(sig^2+sig)*a^2=1+a:=by
    calc (sig^2+sig)*a^2=(sig*a)^2+(sig*a)*a:=by ring
      _=1+a:=by rw [ha]; ring
  rw [hleft] at h
  have hone:(1:PowerSeries (ZMod 2))+1=0:=by
    ext n; simp only [map_add,coeff_one]
    exact bit_cancel _
  calc a=1+(1+a):=by rw [← add_assoc,hone,zero_add]
    _=1+oddSquares*a^2:=by rw [h]
lemma ps_add_self (f:PowerSeries (ZMod 2)):f+f=0:=by
  ext n; simp only [map_add,map_zero]; exact bit_cancel _
lemma ps_add_sq (f h:PowerSeries (ZMod 2)):(f+h)^2=f^2+h^2:=by
  rw [add_sq,two_mul,ps_add_self,zero_mul,add_zero]
lemma reciprocal_dissection (a:PowerSeries (ZMod 2)) (ha:sig*a=1) :
    a=1 + oddSquares + oddSquares^3 + oddSquares^7*a^8:=by
  have h:=reciprocal_step a ha
  have h2:a^2=1+oddSquares^2*a^4:=by
    calc a^2=(1+oddSquares*a^2)^2:=congrArg (fun z => z^2) h
      _=1+oddSquares^2*a^4:=by rw [ps_add_sq,mul_pow]; ring
  have h4:a^4=1+oddSquares^4*a^8:=by
    calc a^4=(a^2)^2:=by ring
      _=(1+oddSquares^2*a^4)^2:=congrArg (fun z => z^2) h2
      _=1+oddSquares^4*a^8:=by rw [ps_add_sq,mul_pow]; ring
  calc a=1+oddSquares*a^2:=h
    _=1+oddSquares+oddSquares^3+oddSquares^7*a^8:=by rw [h2,h4]; ring
lemma delta_euler:oddSquares=X*eulerPS^24:=by
  have h:=frobenius_iterate (eulerPS^3) 3
  change (eulerPS^3)^8=dilate 8 (eulerPS^3) at h
  calc oddSquares=X*dilate 8 (eulerPS^3):=deltaPS_eq
    _=X*((eulerPS^3)^8):=congrArg (fun f => X*f) h.symm
    _=X*eulerPS^24:=congrArg (fun f => X*f) (pow_mul eulerPS 3 8).symm
lemma reciprocal_residual (a:PowerSeries (ZMod 2)) (ha:sig*a=1) :
    oddSquares^7*a^8=X^7*(eulerPS^11*halfEvenEuler⁻¹)^16:=by
  rw [delta_euler,inv_sigma_formula a ha]
  ring
lemma power_coeff_zero (f:PowerSeries (ZMod 2)) (r n:ℕ) (hn:¬2^r ∣ n) :
    coeff n (f^(2^r))=0:=by
  rw [frobenius_iterate,coeff_dilate,if_neg hn]
end A192718.Multipartition
namespace A192718.Multipartition
open PowerSeries
open scoped Classical
noncomputable def A:PowerSeries (ZMod 2):=eulerPS * halfEvenEuler
noncomputable def U:PowerSeries (ZMod 2):=eulerPS^11 * halfEvenEuler⁻¹
theorem A_square:A^2=sig * triPS:=by
  have h:halfEvenEuler^2=sig * eulerPS:=eh_square.symm.trans euler_sigma.symm
  rw [A,mul_pow,h,← jacobi_cube]
  ring
private lemma comp (a:PowerSeries (ZMod 2)) (ha:sig*a=1) :
    1 + sig=X * U^2 * triPS:=by
  calc 1 + sig=(sig^2 + sig)*a:=by
        rw [add_mul,sq,mul_assoc,ha,mul_one,add_comm]
       _=X * U^2 * triPS:=by
        rw [sigma_artin,delta_euler,inv_sigma_formula a ha,U,← jacobi_cube]
        ring
lemma section_eight (a:PowerSeries (ZMod 2)) (ha:sig*a=1)
    (k:ℕ) (hk:k%8=7):coeff k a=coeff k (X^7 * U^16):=by
  rw [reciprocal_dissection a ha,reciprocal_residual a ha]
  have h1:coeff k oddSquares=0:=by
    rw [deltaPS_eq,show k=(k-1)+1 by omega,coeff_succ_X_mul,coeff_dilate,if_neg (by omega)]
  have h3:coeff k (oddSquares^3)=0:=by
    rw [delta_euler,mul_pow,coeff_X_pow_mul',if_pos (by omega),
      show (eulerPS^24)^3=(eulerPS^9)^8 by ring]
    exact power_coeff_zero (eulerPS^9) 3 _ (by norm_num; omega)
  simp only [map_add,coeff_one,show k≠0 by omega,if_false,h1,h3,zero_add,U]
theorem surviving (a:PowerSeries (ZMod 2)) (ha:sig*a=1) (m:ℕ) :
    coeff (16*m+7) a=coeff m U:=by
  have h16:U^16=dilate 16 U:=frobenius_iterate U 4
  rw [section_eight a ha _ (by omega),coeff_X_pow_mul',if_pos (by omega),
    show 16*m+7 - 7=16*m by omega,h16,coeff_dilate,if_pos (dvd_mul_right 16 m),
    Nat.mul_div_cancel_left _ (by omega)]
theorem odd_triple_partition (a p:PowerSeries (ZMod 2)) (ha:sig*a=1)
    (hp:triPS*p=1) (m:ℕ) :
    coeff (16*m+7) a=coeff (2*m+1) p:=by
  have h:p + (A*p)^2=X * U^2:=by
    rw [mul_pow,A_square,sq p,mul_assoc sig,← mul_assoc triPS,hp,one_mul,
      ← one_add_mul,comp a ha,mul_assoc,hp,mul_one]
  have hc:=congrArg (coeff (2*m+1)) h
  rw [map_add,coeff_succ_X_mul,frobenius_sq,coeff_dilate,if_neg (by omega),add_zero,frobenius_sq,coeff_dilate,
    if_pos (dvd_mul_right 2 m),Nat.mul_div_cancel_left _ (by omega)] at hc
  exact (surviving a ha m).trans hc.symm
end A192718.Multipartition
namespace A192718.Multipartition
open Finset Filter PowerSeries PowerSeries.WithPiTopology
noncomputable def partitionPS:PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => (Fintype.card (Nat.Partition n):ZMod 2)
theorem partition_inverse_aux (E:PowerSeries (ZMod 2))
    (he:∀ j N:ℕ,j≤ N →
      coeff j (∏ k∈range N,(1 - (X:PowerSeries (ZMod 2)) ^ (k+1)))=coeff j E) :
    E * partitionPS=1:=by
  let _:TopologicalSpace (ZMod 2):=⊥
  let _:DiscreteTopology (ZMod 2):=⟨rfl⟩
  have euler:E = ∏' k:ℕ,(1 - (X:PowerSeries (ZMod 2)) ^ (k+1)):=by
    apply tendsto_nhds_unique _ (multipliable_one_sub_X_pow (ZMod 2)).hasProd.tendsto_prod_nat
    rw [tendsto_iff_coeff_tendsto]
    exact fun j => tendsto_atTop_of_eventually_const (fun N (h:j≤ N) => he j N h)
  have part:partitionPS =
      ∏' k:ℕ,∑' j:ℕ,(X:PowerSeries (ZMod 2)) ^ ((k+1)*j):=by
    simpa [partitionPS,Nat.Partition.restricted] using
      Nat.Partition.powerSeriesMk_card_restricted_eq_tprod (ZMod 2) (fun _ => True)
  have hmul:Multipliable (fun k:ℕ =>
      ∑' j:ℕ,(X:PowerSeries (ZMod 2)) ^ ((k+1)*j)):=by
    simpa using
      Nat.Partition.multipliable_powerSeriesMk_card_restricted (ZMod 2) (fun _ => True)
  rw [euler,part,← (multipliable_one_sub_X_pow (ZMod 2)).tprod_mul hmul]
  calc
    _ = ∏' _k:ℕ,(1:PowerSeries (ZMod 2)):=by
      apply tprod_congr
      intro k
      simp_rw [pow_mul]
      exact one_sub_mul_tsum_pow_of_constantCoeff_eq_zero (by simp)
    _=1:=tprod_one
theorem partition_inverse:eulerPS * partitionPS=1:=by
  apply partition_inverse_aux
  intro j N hj
  rw [← ef_range,ef_coeff j N hj]
theorem triple_inverse:triPS * partitionPS ^ 3=1:=by
  rw [← jacobi_cube,← mul_pow,partition_inverse,one_pow]
end A192718.Multipartition
namespace A192718
open PowerSeries
variable {R:Type} [CommRing R] [IsDomain R]
end A192718
namespace A192718
open PowerSeries
open Finset
open Filter
private lemma linear_pow_bound {r:ℝ} (hr : 1 < r) :
    ∃ C:ℝ,1≤ C ∧ ∀ e:ℕ,(e:ℝ) + 1≤ C * r^e:=by
  have hr' : 0 < r - 1:=by linarith
  let C:=1 + (r - 1)⁻¹
  have hc : 1≤ C:=le_add_of_nonneg_right (inv_nonneg.mpr hr'.le)
  have hcr : 1≤ C * (r - 1):=by
    dsimp [C]
    rw [add_mul,inv_mul_cancel₀ hr'.ne']
    linarith
  refine ⟨C,hc,?_⟩
  intro e
  have h:=Real.mul_add_one_le_add_one_pow hr'.le e
  rw [sub_add_cancel] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by linarith : 0≤ C))
  linarith [mul_le_mul_of_nonneg_right hcr (Nat.cast_nonneg (α:=ℝ) e)]
theorem divisor_uniform (ε:ℝ) (hε : 0 < ε) :
    ∃ C:ℝ,0 < C ∧ ∀ X n:ℕ,1≤ X → n≤ X →
      (n.divisors.card:ℝ)≤ C * (X:ℝ)^ε:=by
  obtain ⟨C,hc,hpow⟩:=linear_pow_bound (Real.one_lt_rpow (show (1:ℝ) < 2 by norm_num) hε)
  obtain ⟨N,hN⟩:=eventually_atTop.1
    (((tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 2))
  have hc0 : 0 < C:=by linarith
  refine ⟨C^N,by positivity,?_⟩
  intro X n _ hn
  by_cases hn0:n=0
  · subst n
    simp only [Nat.divisors_zero,Finset.card_empty,Nat.cast_zero]
    positivity
  let c:ℕ → ℝ:=fun p => if p < N then C else 1
  have hb (p:ℕ) (hp:p∈n.primeFactors) :
      (n.factorization p:ℝ) + 1≤ c p * ((p:ℝ) ^ n.factorization p)^ε:=by
    rw [← Real.rpow_natCast_mul (x:=(p:ℝ)) (by positivity),mul_comm (n.factorization p:ℝ),
      Real.rpow_mul_natCast (x:=(p:ℝ)) (by positivity)]
    unfold c
    split
    · refine (hpow _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) ?_ hε.le) _) hc0.le)
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    · rename_i h
      rw [one_mul]
      have h2:(2:ℝ)≤(p:ℝ)^ε:=hN p (by omega)
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h2 _)
      exact_mod_cast (show n.factorization p + 1≤2 ^ n.factorization p from Nat.lt_two_pow_self)
  have hcprod : ∏ p∈n.primeFactors,c p≤ C^N:=by
    unfold c
    rw [← Finset.prod_filter,Finset.prod_const]
    refine pow_le_pow_right₀ hc ?_
    calc
      _≤(Finset.range N).card:=Finset.card_le_card (by
        intro p h
        exact Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
      _=N:=Finset.card_range N
  have hp:(∏ p∈n.primeFactors,((p:ℝ) ^ n.factorization p)^ε)=(n:ℝ)^ε:=by
    rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn0).symm
  rw [Nat.card_divisors hn0,Nat.cast_prod]
  simp only [Nat.cast_add,Nat.cast_one]
  refine (Finset.prod_le_prod (fun i _ => show 0≤(n.factorization i:ℝ) + 1 by positivity) hb).trans ?_
  rw [Finset.prod_mul_distrib,hp]
  exact mul_le_mul hcprod (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) hε.le)
    (by positivity) (by positivity)
end A192718
namespace A192718
open PowerSeries Filter Multipartition
noncomputable def Sigma:PowerSeries (ZMod 2) :=
  PowerSeries.mk fun k => if k=0 then 1 else ((ArithmeticFunction.sigma 1 k:ℕ):ZMod 2)
private lemma final_vanish (a:PowerSeries (ZMod 2)) (ha:sig*a=1) (m:ℕ) :
    coeff (16*m+15) a=0:=by
  rw [section_eight a ha _ (by omega),coeff_X_pow_mul',if_pos (by omega)]
  exact power_coeff_zero _ 4 _ (by norm_num; omega)
end A192718
end

-- Wang
section
namespace A192718
open HahnSeries Finset Multipartition
noncomputable section
def jCoeff (n:ℤ):ZMod 2 :=
  if n = -1 then 1 else if 0 < n ∧ n % 8=7 then
    PowerSeries.coeff ((n.toNat + 1)/8) (partitionPS ^ 3) else 0
def binaryJ:LaurentSeries (ZMod 2) :=
  HahnSeries.ofSuppBddBelow jCoeff (by
    refine ⟨-1,?_⟩
    intro i hi
    change jCoeff i≠0 at hi
    by_contra! h
    exact hi (by unfold jCoeff; split_ifs <;> first | omega | rfl))
lemma binaryJ_order:binaryJ.order = -1:=by
  have hn:binaryJ.coeff (-1)≠0:=by change jCoeff (-1)≠0; simp [jCoeff]
  have hz:binaryJ≠0:=by intro h; rw [h,coeff_zero] at hn; contradiction
  apply le_antisymm (order_le_of_coeff_ne_zero hn)
  by_contra! h
  have hc:binaryJ.coeff binaryJ.order≠0:=coeff_order_eq_zero.not.mpr hz
  change jCoeff binaryJ.order≠0 at hc
  exact hc (by unfold jCoeff; split_ifs <;> first | omega | rfl)
def residuePart (B b:ℕ) (f:LaurentSeries (ZMod 2)):LaurentSeries (ZMod 2) :=
  ⟨fun n => if n % (B:ℤ)=b then f.coeff n else 0,by
    apply f.isPWO_support'.mono
    intro n hn
    simp only [Function.mem_support] at hn ⊢
    split at hn <;> simp_all⟩
def bit7 (f:PowerSeries (ZMod 2)) (m:ℕ):Bool :=
  decide (PowerSeries.coeff (16*m+7) f≠0)
lemma j_index (f:PowerSeries (ZMod 2)) (hf:Sigma*f=1)
    (n:ℕ) (h:n%16=7) :
    jCoeff (n:ℤ)=PowerSeries.coeff (16*(n/16)+7) f:=by
  rw [jCoeff,if_neg (by omega),if_pos (by omega),Int.toNat_natCast,
    show (n+1)/8=2*(n/16)+1 by omega]
  exact (odd_triple_partition f _ hf triple_inverse _).symm
end
end A192718
namespace A192718
def Conjugate (J:LaurentSeries (ZMod 2)) (S:Finset ℕ)
    (F:ℕ → LaurentSeries (ZMod 2)):Prop :=
  ∃ (L:IntermediateField (ZMod 2) (LaurentSeries (ZMod 2)))
    (σ:L ≃ₐ[ZMod 2] L) (G:ℕ → L) (e:Equiv.Perm ↥S),
    (∀ x:L,σ x=x → (x:LaurentSeries (ZMod 2))∈IntermediateField.adjoin (ZMod 2) {J}) ∧
    (∀ i∈S,(G i:LaurentSeries (ZMod 2))=F i) ∧
    (∀ i:↥S,σ (G i)=G (e i)) ∧
    (∀ i j:↥S,∃ n:ℕ,(σ ^ n) (G i)=G j)
theorem conjugate_product (J:LaurentSeries (ZMod 2)) (S:Finset ℕ)
    (F:ℕ → LaurentSeries (ZMod 2)) (h:Conjugate J S F) (hne:∃ i∈S,F i≠0) :
    (∀ i∈S,F i≠0) ∧ (∏ i∈S,F i)∈IntermediateField.adjoin (ZMod 2) {J}:=by
  obtain ⟨L,σ,G,e,hfix,hG,hσ,horbit⟩:=h
  constructor
  · obtain ⟨j,hj,hj0⟩:=hne
    intro i hi hi0
    obtain ⟨n,hn⟩:=horbit ⟨i,hi⟩ ⟨j,hj⟩
    have hz:G i=0:=Subtype.ext ((hG i hi).trans hi0)
    change (σ ^ n) (G i)=G j at hn
    apply hj0
    rw [← hG j hj,← hn,hz,map_zero]
    rfl
  · have he : σ (∏ i:↥S,G i) = ∏ i:↥S,G i:=by
      rw [map_prod]
      exact Fintype.prod_equiv e _ _ hσ
    have hv:=hfix _ he
    have ha:(∏ i:↥S,(G i:LaurentSeries (ZMod 2))) = ∏ i∈S,F i:=by
      rw [Finset.univ_eq_attach,← Finset.prod_attach S F]
      exact Finset.prod_congr rfl (fun i _ => hG i i.property)
    rwa [IntermediateField.coe_prod,ha] at hv
end A192718
namespace A192718
open scoped IntermediateField.algebraAdjoinAdjoin
theorem norm_descent {k L:Type*} [Field k] [Field L] [Algebra k L] (J f:L)
    (hi:IsIntegral (Algebra.adjoin k {J}) f)
    (hf:f∈IntermediateField.adjoin k {J}) :
    ∃ P:Polynomial k,f=Polynomial.eval₂ (algebraMap k L) J P:=by
  suffices h:f∈Algebra.adjoin k {J} by
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h
    obtain ⟨P,hP⟩:=h
    exact ⟨P,hP.symm⟩
  by_cases ha:IsAlgebraic k J
  · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ha]
    exact hf
  let:IsIntegrallyClosed (Algebra.adjoin k {J}) :=
    IsIntegrallyClosed.of_equiv (Polynomial.algEquivOfTranscendental k J ha).toRingEquiv
  let g:IntermediateField.adjoin k {J}:=⟨f,hf⟩
  have hg:IsIntegral (Algebra.adjoin k {J}) g :=
    (isIntegral_algebraMap_iff (algebraMap (IntermediateField.adjoin k {J}) L).injective).mp hi
  obtain ⟨a,ha'⟩:=IsIntegrallyClosed.isIntegral_iff.mp hg
  have hval:(a:L)=f:=congrArg Subtype.val ha'
  exact hval ▸ a.property
end A192718
namespace A192718
open Finset
private lemma pole_coeff (J:LaurentSeries (ZMod 2)) (hJ:J.order = -1)
    (P:Polynomial (ZMod 2)) (hp:P≠0) :
    (Polynomial.eval₂ (algebraMap _ _) J P).coeff (-(P.natDegree:ℤ))≠0:=by
  have hj:J≠0:=by
    intro he
    simp [he] at hJ
  have hpow (n:ℕ):(J^n).order = -(n:ℤ):=by
    rw [HahnSeries.order_pow,hJ,nsmul_eq_mul,mul_neg_one]
  have bin:∀ a:ZMod 2,a=0 ∨ a=1:=by decide
  have hm:P.coeff P.natDegree=1 :=
    (bin _).resolve_left (show P.coeff P.natDegree≠0 from Polynomial.leadingCoeff_ne_zero.mpr hp)
  rw [Polynomial.eval₂_eq_sum_range,HahnSeries.coeff_sum,sum_eq_single P.natDegree]
  · rw [hm,map_one,one_mul,← hpow P.natDegree,← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr (pow_ne_zero _ hj)
  · intro i hi hne
    have hlt:=mem_range.mp hi
    rcases bin (P.coeff i) with h|h
    · simp [h]
    · rw [h,map_one,one_mul]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hpow]; omega)
  · simp
private lemma polynomial_order_bound (J:LaurentSeries (ZMod 2)) (hJ:J.order = -1)
    (P:Polynomial (ZMod 2)) :
    (Polynomial.eval₂ (algebraMap _ _) J P).order≤0:=by
  by_cases hp:P=0
  · simp [hp]
  exact (HahnSeries.order_le_of_coeff_ne_zero (pole_coeff J hJ P hp)).trans (by omega)
private lemma order_finprod {ι:Type} (S:Finset ι) (G : ι → LaurentSeries (ZMod 2))
    (hG:∀ i∈S,G i≠0) :
    (∏ i∈S,G i).order=∑ i∈S,(G i).order:=by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hn:∀ j∈S,G j≠0:=fun j hj => hG _ (mem_insert_of_mem hj)
    rw [prod_insert hi,sum_insert hi,HahnSeries.order_mul (hG i (mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr hn),ih hn]
theorem norm_orders {ι:Type} (S:Finset ι)
    (F : ι → LaurentSeries (ZMod 2)) (J:LaurentSeries (ZMod 2))
    (hJ:J.order = -1) (H:ℕ) (hF:∀ i∈S,F i≠0)
    (hpoly:∃ P:Polynomial (ZMod 2),∏ i∈S,(J^H * F i) =
      Polynomial.eval₂ (algebraMap _ _) J P) :
    (∑ i∈S,(F i).order)≤(S.card:ℤ)*H:=by
  have hj:J≠0:=by
    intro he
    simp [he] at hJ
  obtain ⟨P,hP⟩:=hpoly
  have h:=polynomial_order_bound J hJ P
  rw [← hP,prod_mul_distrib,prod_const,
    HahnSeries.order_mul (pow_ne_zero _ (pow_ne_zero _ hj)) (prod_ne_zero_iff.mpr hF),
    order_finprod S F hF,HahnSeries.order_pow,HahnSeries.order_pow,hJ,
    nsmul_eq_mul,nsmul_eq_mul,mul_neg_one,mul_neg] at h
  omega
end A192718
namespace A192718
open Finset
private lemma theta_residue (p:ℕ) (ho:p % 2=1) :
    ∃ a:ℕ,a < 16 ∧ ∀ j:ℕ,(p*(16*j+a))%16=7:=by
  have h:∀ n:Fin 16,n.val % 2=1 → (n.val * ((7*n.val^3)%16)) % 16=7:=by decide
  have x:=h ⟨p%16,Nat.mod_lt p (by decide)⟩ (by change p%16%2=1; omega)
  change ((p%16)*((7*(p%16)^3)%16))%16=7 at x
  refine ⟨(7*(p%16)^3)%16,Nat.mod_lt _ (by decide),?_⟩
  intro j
  have he : 16*j + ((7*(p%16)^3)%16) ≡ ((7*(p%16)^3)%16) [MOD 16]:=by
    unfold Nat.ModEq
    omega
  exact Eq.trans ((he.mul_left p).trans ((show p ≡ p%16 [MOD 16] by
    unfold Nat.ModEq; omega).mul_right _)) x
private lemma theta_coverage (E:Finset ℤ) (B p:ℕ) (ho:p%2=1) (hd : 16 ∣ B)
    (hc:∀ b:ℕ,b < B → (p*b) % 16=7 → ∃ e∈E,e % (B:ℤ)=(b:ℤ)) :
    B/16≤(E.filter fun e => 0 < e ∧ (p * e.toNat)%16=7).card +
      (E.filter fun e => ¬ 0 < e).card:=by
  obtain ⟨a,ha,he⟩:=theta_residue p ho
  let S:=E.filter fun e => 0 < e ∧ (p * e.toNat)%16=7
  let N:=E.filter fun e => ¬ 0 < e
  have sub:(range (B/16)).card≤(S ∪ N).card:=by
    apply card_le_card_of_surjOn (fun e:ℤ => (e % (B:ℤ)).toNat / 16)
    intro j hj
    have hj':=mem_range.mp hj
    let b:=16*j+a
    have hb:b < B:=by unfold b; omega
    obtain ⟨e,hem,her⟩:=hc b hb (he j)
    refine ⟨e,?_,?_⟩
    · apply mem_union.mpr
      by_cases hp : 0 < e
      · left
        refine mem_filter.mpr ⟨hem,hp,?_⟩
        have hmod:e.toNat ≡ b [MOD B]:=by
          unfold Nat.ModEq
          rw [Nat.mod_eq_of_lt hb]
          apply Int.natCast_inj.mp
          rw [Int.natCast_mod,Int.toNat_of_nonneg hp.le,her]
        exact Eq.trans ((hmod.of_dvd hd).mul_left p) (he j)
      · exact Or.inr (mem_filter.mpr ⟨hem,hp⟩)
    · dsimp only
      rw [her]
      unfold b
      omega
  rw [card_range] at sub
  exact sub.trans (card_union_le _ _)
private lemma theta_trim (E:Finset ℤ) (B p r:ℕ) (hB : 2308 < B)
    (hpr:p < r) (hry:r≤ B^3)
    (hs:(∑ e∈E,e)≤(B:ℤ)^3)
    (hne:∀ e∈E,¬ 0 < e → e = -(p:ℤ) ∨ e = -(r:ℤ))
    (hcount:B/16≤(E.filter fun e => 0 < e ∧ (p * e.toNat)%16=7).card +
      (E.filter fun e => ¬ 0 < e).card) :
    B/32≤((E.filter fun e => 0 < e ∧ (p * e.toNat)%16=7).filter
      fun e => e.toNat≤384*B^2).card:=by
  let N:=E.filter fun e => ¬ 0 < e
  let S:=E.filter fun e => 0 < e ∧ (p * e.toNat)%16=7
  let H:=S.filter fun e => ¬ e.toNat≤384*B^2
  have nc:N.card≤2:=by
    have sn:N ⊆ {-(p:ℤ),-(r:ℤ)}:=by
      intro e he
      obtain ⟨hem,hn⟩:=mem_filter.mp he
      simpa using hne e hem hn
    exact (card_le_card sn).trans ((card_insert_le _ _).trans (by simp))
  have nr : ∑ e∈N,e≥-2 * (B:ℤ)^3:=by
    calc
      _≥∑ _e∈N,-(r:ℤ):=by
        apply sum_le_sum
        intro e he
        obtain ⟨hem,hn⟩:=mem_filter.mp he
        rcases hne e hem hn with h|h <;> omega
      _=(N.card:ℤ)*(-(r:ℤ)):=by simp
      _≥-2 * (B:ℤ)^3:=by
        have hry':(r:ℤ)≤(B:ℤ)^3:=by exact_mod_cast hry
        have nc':(N.card:ℤ)≤2:=by omega
        nlinarith
  have spl:=sum_filter_add_sum_filter_not E (fun e => 0 < e) (fun e => e)
  have pos:(∑ e∈E with 0 < e,e)≤3 * (B:ℤ)^3:=by
    change (∑ e∈E with 0 < e,e) + (∑ e∈N,e) = _ at spl
    linarith
  have hi:(H.card:ℤ) * (384*(B:ℤ)^2)≤3 * (B:ℤ)^3:=by
    calc
      _=∑ _e∈H,384*(B:ℤ)^2:=by simp
      _≤∑ e∈H,e:=by
        apply sum_le_sum
        intro e he
        have:=(mem_filter.mp he).2
        have hh:(384:ℤ)*(B:ℤ)^2≤ e.toNat:=by
          exact_mod_cast (show 384*B^2≤ e.toNat by omega)
        omega
      _≤∑ e∈E with 0 < e,e:=by
        apply sum_le_sum_of_subset_of_nonneg
        · intro e he
          obtain ⟨hem,hpe,_⟩:=mem_filter.mp (mem_filter.mp he).1
          exact mem_filter.mpr ⟨hem,hpe⟩
        · exact fun _ he _ => (mem_filter.mp he).2.le
      _≤_:=pos
  have hsmall : 128 * (H.card:ℤ)≤(B:ℤ):=by
    apply le_of_mul_le_mul_right _ (by positivity:(0:ℤ) < 3*(B:ℤ)^2)
    linarith
  have eq:=card_filter_add_card_filter_not (s:=S) (fun e:ℤ => e.toNat≤384*B^2)
  change _ + H.card=S.card at eq
  change B/16≤ S.card + N.card at hcount
  change B/32≤(S.filter _).card
  omega
end A192718
namespace A192718
open Finset
end A192718
namespace A192718
open Finset
end A192718
namespace A192718
open Filter Finset
end A192718
namespace A192718
open Filter
end A192718
namespace A192718
open Finset HahnSeries Filter
noncomputable section
def orbit8 (B p:ℕ):=(range B).filter fun b => (p+b)%8=0
def ThetaDescent:Prop :=
  ∀ B p:ℕ,2308 < B → (∃ j:ℕ,B=2^j) → p%2=1 →
    ∀ f∈Algebra.adjoin (ZMod 2) {binaryJ},
    let G:=fun b => binaryJ^(B^2) * residuePart B b f
    Conjugate binaryJ (orbit8 B p) G ∧
    ∀ b∈orbit8 B p,IsIntegral (Algebra.adjoin (ZMod 2) {binaryJ}) (G b)
private lemma scaled_integral (S:Finset ℕ) (G:ℕ → LaurentSeries (ZMod 2))
    (h:∀ b∈S,IsIntegral (Algebra.adjoin (ZMod 2) {binaryJ}) (G b)) :
    IsIntegral (Algebra.adjoin (ZMod 2) {binaryJ}) (∏ b∈S,G b):=by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty]; exact isIntegral_one
  | @insert b S hb ih =>
    rw [prod_insert hb]
    exact (h b (mem_insert_self _ _)).mul (ih (fun _ hx => h _ (mem_insert_of_mem hx)))
private lemma part_first {B b:ℕ} {f:LaurentSeries (ZMod 2)}
    (h:residuePart B b f≠0) :
    (residuePart B b f).order % (B:ℤ)=b ∧ f.coeff (residuePart B b f).order≠0:=by
  let a:=(residuePart B b f).order
  have hn:=HahnSeries.coeff_order_eq_zero.not.mpr h
  change (if a % (B:ℤ)=b then f.coeff a else 0)≠0 at hn
  split at hn
  · exact ⟨by assumption,hn⟩
  · contradiction
private lemma polar_member (B p:ℕ) (hB : 2308 < B) (hd:∃ j:ℕ,B=2^j) :
    ∃ b∈orbit8 B p,-(p:ℤ) % (B:ℤ)=b:=by
  have h8 : 8 ∣ B:=by
    obtain ⟨j,hj⟩:=hd
    have hj3 : 3≤ j:=by
      by_contra! h
      have:=Nat.pow_lt_pow_right (by decide : 1 < 2) h
      omega
    rw [hj]
    exact pow_dvd_pow 2 hj3
  let b:=(-(p:ℤ) % (B:ℤ)).toNat
  have hn:=Int.emod_nonneg (-(p:ℤ)) (by omega:(B:ℤ)≠0)
  have hl:=Int.emod_lt_of_pos (-(p:ℤ)) (by omega : 0 < (B:ℤ))
  have he : -(p:ℤ) % (B:ℤ)=b:=by unfold b; omega
  refine ⟨b,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,he⟩
  have hm : -(p:ℤ) ≡ b [ZMOD (B:ℤ)]:=by
    show -(p:ℤ) % (B:ℤ)=(b:ℤ) % (B:ℤ)
    rw [he,Int.emod_eq_of_lt (by omega) (by omega)]
  have hm8 : -(p:ℤ) % 8=(b:ℤ) % 8:=hm.of_dvd (by exact_mod_cast h8)
  omega
private lemma target_member (B p b:ℕ) (hb:b < B) (he:(p*b)%16=7) :
    b∈orbit8 B p:=by
  have aux:∀ x y:Fin 8,x.val*y.val%8=7 → (x.val+y.val)%8=0:=by decide
  have h:=aux ⟨p%8,by omega⟩ ⟨b%8,by omega⟩
  change p%8*(b%8)%8=7 → (p%8+b%8)%8=0 at h
  rw [← Nat.mul_mod,← Nat.add_mod] at h
  exact mem_filter.mpr ⟨mem_range.mpr hb,h (by omega)⟩
end
end A192718
end

-- Hecke
section
namespace A192718
noncomputable section
open UpperHalfPlane MatrixGroups SlashInvariantForm ModularForm Complex
open Filter
def LevelInvariant (J:ℂ → ℂ):Prop :=
  ∀ (a b c d:ℤ),a*d-b*c=1 → ∀ z:ℂ,0 < z.im →
    J ((a*z+b)/(c*z+d))=J z
def heckeTrace (p:ℕ) [NeZero p] (J:ℂ → ℂ) (z:ℂ):ℂ :=
  J ((p:ℂ)*z) + ∑ b:ZMod p,J ((z+(b.val:ℂ))/p)
variable {J:ℂ → ℂ}
lemma LevelInvariant.translate (h:LevelInvariant J) (z:ℂ) (hz : 0 < z.im) (n:ℕ) :
    J (z+n)=J z:=by
  simpa using h 1 n 0 1 (by simp) z hz
lemma LevelInvariant.invert (h:LevelInvariant J) (z:ℂ) (hz : 0 < z.im) :
    J (-1/z)=J z:=by
  simpa using h 0 (-1) 1 0 (by simp) z hz
variable (p:ℕ) [Fact p.Prime]
private lemma hecke_pos (z:ℂ) (hz : 0 < z.im) (b:ℕ) :
    0 < ((z+b)/p).im:=by
  have hp : 0 < (p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).pos
  rw [← Complex.ofReal_natCast p,Complex.div_ofReal_im]
  simpa using div_pos hz hp
private lemma hecke_pos_mul (z:ℂ) (hz : 0 < z.im) : 0 < ((p:ℂ)*z).im:=by
  have hp : 0 < (p:ℝ):=by exact_mod_cast (Fact.out:p.Prime).pos
  simpa [Complex.mul_im] using mul_pos hp hz
lemma heckeTrace_T (h:LevelInvariant J) (z:ℂ) (hz : 0 < z.im) :
    heckeTrace p J (z+1)=heckeTrace p J z:=by
  have:Fact (1 < p):=⟨(Fact.out:p.Prime).one_lt⟩
  have hpn:(p:ℂ)≠0:=by exact_mod_cast (Fact.out:p.Prime).ne_zero
  unfold heckeTrace
  rw [mul_add,mul_one,h.translate _ (hecke_pos_mul p z hz) p]
  congr 1
  refine (Finset.sum_congr rfl ?_).trans (Equiv.sum_comp (Equiv.addRight (1:ZMod p))
    (fun b:ZMod p => J ((z+(b.val:ℂ))/p)))
  intro b _
  change J ((z + 1 + b.val) / p)=J ((z + (b+1).val)/p)
  have hv:b.val < p:=ZMod.val_lt b
  rcases lt_or_eq_of_le (show b.val+1≤ p by omega) with hl|he
  · rw [ZMod.val_add,ZMod.val_one,Nat.mod_eq_of_lt hl,Nat.cast_add,Nat.cast_one]
    congr 2
    ring
  · rw [ZMod.val_add,ZMod.val_one,he,Nat.mod_self,Nat.cast_zero,add_zero]
    have hb:(b.val:ℂ)+1=p:=by exact_mod_cast he
    rw [show (z + 1 + b.val)/p=z/p + 1 by field_simp; linear_combination hb]
    simpa using h.translate _ (by simpa using hecke_pos p z hz 0 : 0 < (z/p).im) 1
private lemma hecke_S_term (h:LevelInvariant J) (z:ℂ) (hz : 0 < z.im)
    (b:ZMod p) (hb:b≠0) :
    J ((-1/z+b.val)/p)=J ((z+(-b⁻¹).val)/p):=by
  let c:=-b⁻¹
  have hdiv:p ∣ b.val*c.val + 1:=by
    rw [← ZMod.natCast_eq_zero_iff]
    simp [c,mul_inv_cancel₀ hb]
  obtain ⟨k,hk⟩:=hdiv
  have hdet:(b.val:ℤ)*(-(c.val:ℤ)) - (-(k:ℤ))*(p:ℤ)=1:=by
    have he:(b.val:ℤ)*(c.val:ℤ)+1=p*(k:ℤ):=by exact_mod_cast hk
    linear_combination -he
  have he:=h b.val (-k) p (-c.val) hdet _ (hecke_pos p z hz c.val)
  push_cast at he
  change _=J ((z+c.val)/p)
  rw [← he]
  have hpn:(p:ℂ)≠0:=by exact_mod_cast (Fact.out:p.Prime).ne_zero
  have hzn:z≠0:=by intro h; simp [h] at hz
  have eq:(b.val:ℂ)*c.val + 1=(p:ℂ)*k:=by exact_mod_cast hk
  congr 1
  rw [show (p:ℂ)*((z+c.val)/p) + -c.val=z by field_simp; ring]
  field_simp
  linear_combination -eq
lemma heckeTrace_S (h:LevelInvariant J) (z:ℂ) (hz : 0 < z.im) :
    heckeTrace p J (-1/z)=heckeTrace p J z:=by
  have hpn:(p:ℂ)≠0:=by exact_mod_cast (Fact.out:p.Prime).ne_zero
  have hzn:z≠0:=by intro h; simp [h] at hz
  have hperm:(∑ b∈Finset.univ.erase (0:ZMod p),J ((-1/z+b.val)/p)) =
      ∑ b∈Finset.univ.erase (0:ZMod p),J ((z+b.val)/p):=by
    refine Finset.sum_bij (fun b _ => -b⁻¹) ?_ ?_ ?_ ?_
    · intro b hb
      simpa using hb
    · intro a _ b _ hab
      simpa using hab
    · intro b hb
      exact ⟨-b⁻¹,by simpa using hb,by simp⟩
    · intro b hb
      exact hecke_S_term p h z hz b (Finset.mem_erase.mp hb).1
  unfold heckeTrace
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0:ZMod p)),hperm]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0:ZMod p))]
  simp only [ZMod.val_zero,Nat.cast_zero,add_zero]
  rw [show (p:ℂ)*(-1/z) = -1/(z/p) by field_simp,
      show (-1/z)/p = -1/((p:ℂ)*z) by field_simp,
      h.invert _ (by simpa using hecke_pos p z hz 0 : 0 < (z/p).im),
      h.invert _ (hecke_pos_mul p z hz),add_left_comm]
private lemma vanish_ST (R:ℂ → ℂ) (hR:∀ z:ℂ,0 < z.im → DifferentiableAt ℂ R z)
    (hS:∀ z:ℂ,0 < z.im → R (-1/z)=R z)
    (hT:∀ z:ℂ,0 < z.im → R (z+1)=R z)
    (h0:IsZeroAtImInfty (fun z : ℍ => R z)) :
    ∀ z:ℂ,0 < z.im → R z=0:=by
  let F : ℍ → ℂ:=fun z => R z
  have hs:F ∣[(0:ℤ)] ModularGroup.S=F:=by
    funext z
    rw [SL_slash_apply,modular_S_smul]
    simpa [F,neg_div] using hS z z.im_pos
  have ht:F ∣[(0:ℤ)] ModularGroup.T=F:=by
    funext z
    rw [SL_slash_apply,modular_T_smul]
    simpa [F,add_comm] using hT z z.im_pos
  have hinv:=slash_action_generators_SL2Z hs ht
  let r:CuspForm 𝒮ℒ 0:={
    toFun:=F
    slash_action_eq':=by
      rintro _ ⟨A,rfl⟩
      exact hinv A
    holo':=by
      rw [UpperHalfPlane.mdifferentiable_iff]
      refine DifferentiableOn.congr (f:=R) (fun z hz => (hR z hz).differentiableWithinAt) ?_
      intro z hz
      change 0 < z.im at hz
      simp [F,ofComplex_apply_of_im_pos hz]
    zero_at_cusps':=by
      intro c hc
      rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
      intro γ _
      rw [hinv]
      exact h0 }
  have hr:r=0:=rank_zero_iff_forall_zero.mp
    (CuspForm.rank_eq_zero_of_weight_lt_twelve (by decide:(0:ℤ)<12)) r
  intro z hz
  exact congrArg (fun f:CuspForm 𝒮ℒ 0 => f ⟨z,hz⟩) hr
def classicalJ (z:ℂ):ℂ :=
  (ModularForm.E₄ (UpperHalfPlane.ofComplex z)) ^ 3 /
    ModularForm.discriminant (UpperHalfPlane.ofComplex z) - 744
theorem classicalJ_holo (z:ℂ) (hz : 0 < z.im):DifferentiableAt ℂ classicalJ z:=by
  have e:DifferentiableAt ℂ (⇑E₄ ∘ ofComplex) z :=
    UpperHalfPlane.mdifferentiableAt_iff.mp (E₄.holo' ⟨z,hz⟩)
  have d:DifferentiableAt ℂ (ModularForm.discriminant ∘ ofComplex) z :=
    UpperHalfPlane.mdifferentiableAt_iff.mp (CuspForm.discriminant.holo' ⟨z,hz⟩)
  exact ((e.pow 3).div d (discriminant_ne_zero _)).sub_const _
lemma classicalJ_sl (A:SL(2,ℤ)) (z : ℍ) :
    classicalJ (A • z : ℍ)=classicalJ z:=by
  have hA:(A:GL (Fin 2) ℝ)∈𝒮ℒ:=⟨A,rfl⟩
  have e:E₄ (A • z)=denom A z ^ (4:ℤ) * E₄ z :=
    slash_action_eqn'' E₄ hA z
  have d:ModularForm.discriminant (A • z) =
      denom A z ^ (12:ℤ) * ModularForm.discriminant z :=
    slash_action_eqn'' CuspForm.discriminant hA z
  simp only [classicalJ,ofComplex_apply,e,d]
  have he:(denom A z ^ (4:ℤ)) ^ 3=denom A z ^ (12:ℤ):=by
    norm_num
    ring
  rw [mul_pow,he,mul_div_mul_left _ _ (zpow_ne_zero _ (denom_ne_zero A z))]
theorem classicalJ_invariant:LevelInvariant classicalJ:=by
  intro a b c d h z hz
  let A:SL(2,ℤ):=⟨!![a,b;c,d],by simpa [Matrix.det_fin_two] using h⟩
  have he:=classicalJ_sl A ⟨z,hz⟩
  rw [specialLinearGroup_apply] at he
  simpa [A] using he
end
end A192718
namespace A192718
open Finset
noncomputable section
def qTerm (z:ℂ):=Complex.exp (2 * Real.pi * Complex.I * z)
def heckeCoeffInt (p:ℕ) (c:ℕ → ℤ) (n:ℕ):ℤ :=
  (if p ∣ n then c (n/p) else 0) + p * c (p*n)
end
end A192718
namespace A192718
open UpperHalfPlane Filter
open scoped Topology
private theorem shift_q (a:ℕ → ℤ) (F:ℂ → ℂ)
    (ha:∀ z:ℂ,0 < z.im → HasSum (fun n:ℕ => (a n:ℂ) * qTerm z ^ n) (F z))
    (z:ℂ) (hz : 0 < z.im) :
    HasSum (fun n:ℕ => (a (n+1):ℂ) * qTerm z ^ n) ((F z - a 0) / qTerm z):=by
  have ht:HasSum (fun n:ℕ => (a (n+1):ℂ) * qTerm z ^ (n+1)) (F z - a 0):=by
    apply (hasSum_nat_add_iff 1 (f:=fun n:ℕ => (a n:ℂ) * qTerm z ^ n)).mpr
    simpa using ha z hz
  have hn:qTerm z≠0:=Complex.exp_ne_zero _
  simpa only [pow_succ,← mul_assoc,mul_div_cancel_right₀ _ hn] using ht.div_const (qTerm z)
private theorem limit_q (a:ℕ → ℤ) (F:ℂ → ℂ)
    (ha:∀ z:ℂ,0 < z.im → HasSum (fun n:ℕ => (a n:ℂ) * qTerm z ^ n) (F z)) :
    Tendsto (fun z : ℍ => F z) atImInfty (𝓝 (a 0:ℂ)):=by
  have eq (z:ℂ):Function.Periodic.qParam 1 z=qTerm z:=by
    simp [Function.Periodic.qParam,qTerm]
  have hq:ZeroAtFilter atImInfty (fun z : ℍ => qTerm z):=by
    simpa only [ZeroAtFilter,eq] using qParam_tendsto_atImInfty (show (0:ℝ) < 1 by norm_num)
  have hb:IsBoundedAtImInfty (fun z : ℍ => (F z - a 0) / qTerm z):=by
    refine isBoundedAtImInfty_of_hasSum_qExpansion (c:=fun n => (a (n+1):ℂ))
      (show (0:ℝ) < 1 by norm_num) ?_
    intro z
    simpa only [eq,smul_eq_mul] using shift_q a F ha z z.im_pos
  have hm:=ZeroAtFilter.mul_boundedAtFilter hq hb
  have hn (z : ℍ):qTerm z≠0:=Complex.exp_ne_zero _
  unfold ZeroAtFilter at hm
  simpa only [Pi.mul_def,mul_div_cancel₀ _ (hn _),sub_add_cancel,zero_add] using
    hm.add_const (a 0:ℂ)
theorem isZeroAtImInfty_q (a:ℕ → ℤ) (F:ℂ → ℂ)
    (ha:∀ z:ℂ,0 < z.im → HasSum (fun n:ℕ => (a n:ℂ) * qTerm z ^ n) (F z))
    (h0:a 0=0):IsZeroAtImInfty (fun z : ℍ => F z):=by
  simpa only [IsZeroAtImInfty,ZeroAtFilter,h0,Int.cast_zero] using limit_q a F ha
theorem unique_q (a b:ℕ → ℤ) (F:ℂ → ℂ)
    (ha:∀ z:ℂ,0 < z.im → HasSum (fun n:ℕ => (a n:ℂ) * qTerm z ^ n) (F z))
    (hb:∀ z:ℂ,0 < z.im → HasSum (fun n:ℕ => (b n:ℂ) * qTerm z ^ n) (F z)) :
    ∀ n,a n=b n:=by
  intro n
  induction n generalizing a b F with
  | zero =>
    exact_mod_cast tendsto_nhds_unique (limit_q a F ha) (limit_q b F hb)
  | succ n ih =>
    have he:a 0=b 0:=by
      exact_mod_cast tendsto_nhds_unique (limit_q a F ha) (limit_q b F hb)
    apply ih (fun k => a (k+1)) (fun k => b (k+1))
      (fun z => (F z - a 0) / qTerm z) (shift_q a F ha)
    rw [he]
    exact shift_q b F hb
end A192718
namespace A192718
open HahnSeries
noncomputable section
private def qcoeff (q:ℂ) (f:LaurentSeries ℤ) (i:ℤ):ℂ :=
  (f.coeff i:ℂ) * q^i
private lemma pole_iff (f:LaurentSeries ℤ) (p:ℕ) (hp : 0 < p)
    (h:∀ i:ℤ,i < 0 → f.coeff i=if i = -(p:ℤ) then 1 else 0)
    (q z:ℂ) :
    HasSum (qcoeff q f) z ↔
      HasSum (fun n:ℕ => (f.coeff n:ℂ)*q^n) (z - (q^p)⁻¹):=by
  let spike (i:ℤ):ℂ:=if i = -(p:ℤ) then (q^p)⁻¹ else 0
  have hs:HasSum spike (q^p)⁻¹:=hasSum_ite_eq _ _
  have hneg (i:ℤ) (hi:i ∉ Set.range (fun n:ℕ => (n:ℤ))) :
      (qcoeff q f - spike) i=0:=by
    have hi':i < 0:=by
      by_contra! hn
      exact hi ⟨i.toNat,Int.toNat_of_nonneg hn⟩
    simp only [Pi.sub_apply,qcoeff,h i hi',spike]
    by_cases he:i = -(p:ℤ)
    · simp [he,zpow_neg]
    · simp [he]
  have hpos:(qcoeff q f - spike) ∘ (fun n:ℕ => (n:ℤ)) =
      (fun n:ℕ => (f.coeff n:ℂ)*q^n):=by
    funext n
    simp [qcoeff,spike,show (n:ℤ)≠-(p:ℤ) by omega]
  have hinj:Function.Injective (fun n:ℕ => (n:ℤ)):=Int.ofNat_injective
  rw [← hpos,hinj.hasSum_iff hneg]
  constructor
  · intro hsum
    exact hsum.sub hs
  · intro hsum
    have h':=hsum.add hs
    change HasSum (qcoeff q f - spike + spike) _ at h'
    simpa using h'
private lemma qcoeff_mul (q:ℂ) (hq:q≠0) (f g:LaurentSeries ℤ) (a b:ℂ)
    (hf:HasSum (qcoeff q f) a) (hg:HasSum (qcoeff q g) b) :
    HasSum (qcoeff q (f*g)) (a*b):=by
  classical
  let e:ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun:=fun x => (x.2,x.1 - x.2)
      invFun:=fun y => (y.1+y.2,y.1)
      left_inv:=by rintro ⟨i,j⟩; simp
      right_inv:=by rintro ⟨i,j⟩; simp }
  have hm:=hf.mul hg (summable_mul_of_summable_norm
    (summable_norm_iff.mpr hf.summable) (summable_norm_iff.mpr hg.summable))
  have hh:=e.hasSum_iff.mpr hm
  refine hh.prod_fiberwise ?_
  intro n
  change HasSum (fun i:ℤ => qcoeff q f i * qcoeff q g (n-i)) (qcoeff q (f*g) n)
  let D:=Finset.antidiagonal f.isPWO_support g.isPWO_support n
  have hd (x:ℤ × ℤ) (hx:x∈D):x.1 + x.2=n :=
    (Finset.mem_antidiagonal.mp hx).2.2
  have hinj:Set.InjOn Prod.fst (D:Set (ℤ × ℤ)):=by
    intro x hx y hy he
    exact Prod.ext he (by have:=hd x hx; have:=hd y hy; omega)
  have heq:qcoeff q (f*g) n =
      ∑ i∈D.image Prod.fst,qcoeff q f i * qcoeff q g (n-i):=by
    rw [Finset.sum_image hinj]
    unfold qcoeff
    rw [coeff_mul,Int.cast_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro x hx
    have he:=hd x hx
    rw [show n - x.1=x.2 by omega,Int.cast_mul,← he,zpow_add₀ hq]
    exact mul_mul_mul_comm _ _ _ _
  rw [heq]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  by_cases hf0:f.coeff i=0
  · simp [qcoeff,hf0]
  by_cases hg0:g.coeff (n-i)=0
  · simp [qcoeff,hg0]
  exact False.elim (hi (Finset.mem_image.mpr ⟨(i,n-i),
    Finset.mem_antidiagonal.mpr ⟨(mem_support _ _).mpr hf0,(mem_support _ _).mpr hg0,
      show i + (n-i)=n by omega⟩,rfl⟩))
private lemma qcoeff_poly (q z:ℂ) (hq:q≠0) (J:LaurentSeries ℤ)
    (hJ:HasSum (qcoeff q J) z) (P:Polynomial ℤ) :
    HasSum (qcoeff q (Polynomial.aeval J P)) (Polynomial.aeval z P):=by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C,Polynomial.aeval_C,eq_intCast,eq_intCast]
    refine (hasSum_ite_eq (0:ℤ) (a:ℂ)).congr_fun ?_
    intro n
    unfold qcoeff
    rw [← single_zero_intCast,coeff_single]
    by_cases hn:n=0 <;> simp [hn]
  | add P Q hP hQ =>
    rw [map_add,map_add]
    refine (hP.add hQ).congr_fun ?_
    intro n
    simp [qcoeff,coeff_add,add_mul]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul (Polynomial.aeval J) _ Polynomial.X,
      map_mul (Polynomial.aeval z) _ Polynomial.X,Polynomial.aeval_X,Polynomial.aeval_X]
    exact qcoeff_mul _ hq _ _ _ _ ih hJ
theorem faber_eval (J:LaurentSeries ℤ) (ho:J.order = -1) (hc:J.coeff (-1)=1)
    (p:ℕ) (hp : 0 < p) (P:Polynomial ℤ)
    (hneg:∀ n:ℤ,n≤0 → (Polynomial.aeval J P).coeff n=if n = -(p:ℤ) then 1 else 0)
    (q z:ℂ) (hq:q≠0) (hs:HasSum (fun n:ℕ => (J.coeff n:ℂ)*q^n) (z - q⁻¹)) :
    HasSum (fun n:ℕ => ((Polynomial.aeval J P).coeff n:ℂ)*q^n)
      ((P.map (Int.castRingHom ℂ)).eval z - (q ^ p)⁻¹):=by
  have hj:∀ n:ℤ,n < 0 → J.coeff n=if n = -((1:ℕ):ℤ) then 1 else 0:=by
    intro n hn
    split
    · subst n; exact hc
    · exact coeff_eq_zero_of_lt_order (by omega)
  have hsum:=(pole_iff J 1 (by decide) hj q z).mpr (by simpa using hs)
  rw [Polynomial.eval_map]
  change HasSum _ (Polynomial.aeval z P - (q ^ p)⁻¹)
  exact (pole_iff _ p hp (fun n hn => hneg n hn.le) q _).mp (qcoeff_poly _ _ hq _ hsum P)
end
end A192718
namespace A192718
open HahnSeries
open Polynomial (aeval aeval_X)
private theorem match_principal_part (J:LaurentSeries ℤ)
    (ho:J.order = -1) (hc:J.coeff (-1)=1) (p:ℕ)
    (f:ℤ → ℤ) (hf:∀ n,n < -(p:ℤ) → f n=0) :
    ∃ P:Polynomial ℤ,∀ n:ℤ,n≤0 → (aeval J P).coeff n=f n:=by
  have ord (k:ℕ):(J^k).order = -(k:ℤ):=by simp [order_pow,ho]
  have lead (k:ℕ):(J^k).leadingCoeff=1:=by
    induction k with
    | zero => rw [pow_zero,leadingCoeff_one]
    | succ k ih =>
      rw [pow_succ,leadingCoeff_mul,ih,one_mul,leadingCoeff_eq,ho,hc]
  induction p generalizing f with
  | zero =>
    refine ⟨f 0 • (1:Polynomial ℤ),?_⟩
    intro n hn
    rw [map_zsmul,map_one,HahnSeries.coeff_smul,coeff_one]
    rcases eq_or_lt_of_le hn with h|h
    · simp [h]
    · rw [if_neg h.ne,smul_zero,hf n (by omega)]
  | succ p ih =>
    let d:ℤ:=-((p+1:ℕ):ℤ)
    let g:=fun n => f n - f d * (J^(p+1)).coeff n
    have hg:∀ n,n < -(p:ℤ) → g n=0:=by
      intro n hn
      unfold g
      have hd:n≤ d:=by unfold d; omega
      rcases eq_or_lt_of_le hd with h|h
      · have e:=lead (p+1)
        rw [leadingCoeff_eq,ord] at e
        rw [h,show (J^(p+1)).coeff d=1 from e,mul_one,sub_self]
      · rw [hf n h,coeff_eq_zero_of_lt_order (by rw [ord]; exact h),mul_zero,sub_zero]
    obtain ⟨Q,hQ⟩:=ih g hg
    refine ⟨Q + f d • (Polynomial.X^(p+1):Polynomial ℤ),?_⟩
    intro n hn
    rw [map_add,map_zsmul,map_pow,aeval_X,coeff_add,hQ n hn,HahnSeries.coeff_smul]
    simp [g]
theorem faber_exists (J:LaurentSeries ℤ) (ho:J.order = -1)
    (hc:J.coeff (-1)=1) (p:ℕ) :
    ∃ P:Polynomial ℤ,∀ n:ℤ,n≤0 →
      (aeval J P).coeff n=if n = -(p:ℤ) then 1 else 0 :=
  match_principal_part J ho hc p (fun n => if n = -(p:ℤ) then 1 else 0)
    (fun _ hn => if_neg hn.ne)
end A192718
namespace A192718
noncomputable section
open PowerSeries
def sigmaThree:PowerSeries ℤ:=PowerSeries.mk fun n => (ArithmeticFunction.sigma 3 n:ℤ)
def qJ:PowerSeries ℤ :=
  (1 + 240 * sigmaThree)^3 * (PowerSeries.mk fun n => (Fintype.card (Nat.Partition n):ℤ))^24 -
    744 * PowerSeries.X
theorem qJ_coeff_zero:PowerSeries.coeff 0 qJ=1:=by
  simp [PowerSeries.coeff_zero_eq_constantCoeff,qJ,sigmaThree]
end
end A192718
namespace A192718
open Multipartition PowerSeries
theorem qJ_reduction (S:PowerSeries ℤ) (n:ℕ) :
    ((coeff (n+1) (((1+240*S)^3) *
      (PowerSeries.mk fun i => (Fintype.card (Nat.Partition i):ℤ))^24 - 744 * X):ℤ) :
      ZMod 2)=jCoeff n:=by
  let R:ℤ →+* ZMod 2:=Int.castRingHom _
  have part:PowerSeries.map R (PowerSeries.mk fun i => (Fintype.card (Nat.Partition i):ℤ)) =
      partitionPS:=by
    ext i
    rw [coeff_map,coeff_mk,partitionPS,coeff_mk]
    simp [R]
  have m240:PowerSeries.map R (240:PowerSeries ℤ)=0:=by
    rw [map_ofNat]
    change (240:PowerSeries (ZMod 2))=0
    have h:(240:ZMod 2)=0:=by decide
    simpa only [map_ofNat,map_zero] using congrArg (PowerSeries.C (R:=ZMod 2)) h
  have m744:PowerSeries.map R (744:PowerSeries ℤ)=0:=by
    rw [map_ofNat]
    change (744:PowerSeries (ZMod 2))=0
    have h:(744:ZMod 2)=0:=by decide
    simpa only [map_ofNat,map_zero] using congrArg (PowerSeries.C (R:=ZMod 2)) h
  change R (coeff (n+1) _) = _
  rw [← coeff_map,map_sub,map_mul,map_mul,map_pow,map_pow,map_add,map_mul,map_one,
    m240,m744,part,zero_mul,add_zero,one_pow,one_mul,zero_mul,sub_zero]
  have he:partitionPS^24=dilate 8 (partitionPS^3):=by
    rw [show 24=3*(2^3) by decide,pow_mul,frobenius_iterate,show (2:ℕ)^3=8 by decide]
  rw [he,coeff_dilate,jCoeff,if_neg (show (n:ℤ)≠-1 by omega),Int.toNat_natCast]
  split_ifs <;> first | rfl | omega
end A192718
namespace A192718
noncomputable section
open HahnSeries
def integralJ:LaurentSeries ℤ :=
  (qJ:LaurentSeries ℤ) * HahnSeries.single (-1) 1
lemma integralJ_pole:integralJ.coeff (-1)=1:=by
  rw [integralJ,coeff_mul_single,sub_self,mul_one,PowerSeries.coeff_coe]
  exact qJ_coeff_zero
lemma integralJ_order:integralJ.order = -1:=by
  have hn:integralJ.coeff (-1)≠0:=by rw [integralJ_pole]; decide
  have hz:integralJ≠0:=by intro h; rw [h,coeff_zero] at hn; contradiction
  apply le_antisymm (order_le_of_coeff_ne_zero hn)
  by_contra! h
  have hc:integralJ.coeff integralJ.order≠0:=coeff_order_eq_zero.not.mpr hz
  apply hc
  conv_lhs => lhs; unfold integralJ
  rw [coeff_mul_single,mul_one,PowerSeries.coeff_coe,if_pos (by omega)]
lemma integralJ_regular (n:ℕ):integralJ.coeff n=PowerSeries.coeff (n+1) qJ:=by
  rw [integralJ,coeff_mul_single,mul_one,PowerSeries.coeff_coe,if_neg (by omega),
    sub_neg_eq_add,← Int.natCast_succ,Int.natAbs_natCast]
open PowerSeries in
lemma integralJ_zero:integralJ.coeff 0=0:=by
  rw [← Int.natCast_zero,integralJ_regular,qJ]
  rw [show (240:PowerSeries ℤ)=PowerSeries.C 240 by simp,
    show (744:PowerSeries ℤ)=PowerSeries.C 744 by simp]
  norm_num [map_sub,coeff_C_mul,coeff_one_mul,coeff_one_pow,sigmaThree,
    constantCoeff_mk,coeff_mk,coeff_C,PowerSeries.coeff_one,Fintype.card_unique,map_ofNat]
end
end A192718
namespace A192718
noncomputable section
open HahnSeries
def reduceLaurent:LaurentSeries ℤ →+* LaurentSeries (ZMod 2) where
  toFun f:=f.map (Int.castRingHom (ZMod 2))
  map_zero':=HahnSeries.map_zero (Int.castRingHom (ZMod 2)).toZeroHom
  map_one':=HahnSeries.map_one (Int.castRingHom (ZMod 2)).toMonoidWithZeroHom
  map_add' _ _:=HahnSeries.map_add (Int.castRingHom (ZMod 2)).toAddMonoidHom
  map_mul' _ _:=HahnSeries.map_mul (Int.castRingHom (ZMod 2)).toNonUnitalRingHom
lemma reduceLaurent_coeff (f:LaurentSeries ℤ) (n:ℤ) :
    (reduceLaurent f).coeff n=(f.coeff n:ZMod 2):=rfl
lemma reduceLaurent_adjoin (f:LaurentSeries ℤ) (P:Polynomial ℤ) :
    reduceLaurent (Polynomial.aeval f P)∈Algebra.adjoin (ZMod 2) {reduceLaurent f}:=by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,map_add]
    exact add_mem hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_C,
      Polynomial.aeval_X,map_mul,map_pow]
    have h:=map_intCast (algebraMap ℤ (LaurentSeries ℤ)) a
    rw [Int.cast_id] at h
    rw [h,map_intCast]
    exact mul_mem (Subalgebra.intCast_mem _ _) (pow_mem (Algebra.subset_adjoin (by simp)) _)
lemma integralJ_mod (n:ℕ):(integralJ.coeff n:ZMod 2)=jCoeff n:=by
  rw [integralJ_regular]
  exact qJ_reduction sigmaThree n
lemma integralJ_reduce:reduceLaurent integralJ=binaryJ:=by
  ext n
  rw [reduceLaurent_coeff]
  by_cases hn : 0≤ n
  · rw [← Int.toNat_of_nonneg hn]
    exact integralJ_mod n.toNat
  by_cases h:n = -1
  · subst n
    rw [integralJ_pole,Int.cast_one]
    change 1=jCoeff (-1)
    simp [jCoeff]
  rw [coeff_eq_zero_of_lt_order (x:=integralJ) (by rw [integralJ_order]; omega),
    coeff_eq_zero_of_lt_order (x:=binaryJ) (by rw [binaryJ_order]; omega),Int.cast_zero]
end
end A192718
namespace A192718
open Finset PowerSeries Filter Topology
open scoped PowerSeries.WithPiTopology
private noncomputable def partFactor (k:ℕ):PowerSeries ℕ :=
  ∑' j:ℕ,X ^ ((k+1)*j)
private lemma partFactor_coeff (k n:ℕ) :
    coeff n (partFactor k)=if k+1 ∣ n then 1 else 0:=by
  have hs:Summable (fun j:ℕ => (X:PowerSeries ℕ)^((k+1)*j)):=by
    apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
    refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun d => eventually_atTop.mpr ⟨d+1,?_⟩
    intro j hj
    simp only [order_X_pow]
    exact_mod_cast (show d < (k+1)*j from lt_of_lt_of_le hj (Nat.le_mul_of_pos_left _ (by omega)))
  rw [partFactor,hs.map_tsum _ (WithPiTopology.continuous_coeff ℕ n)]
  simp only [coeff_X_pow]
  split
  · rename_i h
    obtain ⟨m,rfl⟩:=h
    rw [tsum_eq_single m]
    · simp
    · intro i hi
      rw [if_neg (fun h => hi ((Nat.eq_of_mul_eq_mul_left (by omega) h).symm))]
  · rename_i h
    have hz (j:ℕ):n≠(k + 1)*j:=fun e => h ⟨j,e⟩
    simp [hz]
private noncomputable def partTrunc (N:ℕ):PowerSeries ℕ :=
  ∏ k∈range N,partFactor k
private lemma partTrunc_limit (n:ℕ):Tendsto (fun N => coeff n (partTrunc N))
    atTop (𝓝 (Fintype.card (Nat.Partition n))):=by
  have hp:HasProd partFactor (PowerSeries.mk fun i => Fintype.card (Nat.Partition i)):=by
    unfold partFactor
    simpa [Nat.Partition.restricted] using
      Nat.Partition.hasProd_powerSeriesMk_card_restricted ℕ (fun _ => True)
  simpa only [coeff_mk,Function.comp_def,partTrunc] using
    ((WithPiTopology.continuous_coeff ℕ n).tendsto _).comp hp.tendsto_prod_nat
section
variable {K:Type*} [NormedField K] [CompleteSpace K] {q:K}
omit [CompleteSpace K] in
private lemma partFactor_eval (hq : ‖q‖ < 1) (k:ℕ) :
    HasSum (fun n => ((coeff n (partFactor k):ℕ):K) * q^n) (1-q^(k+1))⁻¹:=by
  have hi:Function.Injective (fun j:ℕ => (k+1)*j) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h
  have hn : ‖q^(k+1)‖ < 1:=by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  rw [← hi.hasSum_iff]
  · simpa [Function.comp_def,partFactor_coeff,pow_mul] using hasSum_geometric_of_norm_lt_one hn
  · intro n hn'
    rw [partFactor_coeff,if_neg (fun hd => hn' (by obtain ⟨m,hm⟩:=hd; exact ⟨m,hm.symm⟩))]
    simp
private lemma partTrunc_eval [NormedSpace ℝ K] [FiniteDimensional ℝ K] (hq : ‖q‖ < 1) (N:ℕ) :
    HasSum (fun n => ((coeff n (partTrunc N):ℕ):K)*q^n)
      (∏ k∈range N,(1-q^(k+1)))⁻¹:=by
  induction N with
  | zero =>
    rw [show partTrunc 0=1 by simp [partTrunc],prod_range_zero,inv_one]
    refine (hasSum_ite_eq (0:ℕ) (1:K)).congr_fun (fun n => ?_)
    by_cases h:n=0
    · subst n; simp
    · simp [coeff_one,h]
  | succ N ih =>
    have h:=partFactor_eval hq N
    have sm:=summable_sum_mul_antidiagonal_of_summable_mul
      (summable_mul_of_summable_norm ih.summable.norm h.summable.norm)
    rw [prod_range_succ,mul_inv,← ih.tsum_eq,← h.tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ih.summable.norm h.summable.norm]
    refine sm.hasSum.congr_fun fun n => ?_
    rw [show partTrunc (N+1)=partTrunc N * partFactor N by simp [partTrunc,prod_range_succ],
      coeff_mul,Nat.cast_sum,sum_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [Nat.cast_mul,← Finset.HasAntidiagonal.mem_antidiagonal.mp hij,pow_add]
    ring
private lemma partInv_limit (hq : ‖q‖ < 1) :
    Tendsto (fun N => (∏ k∈range N,(1-q^(k+1)))⁻¹)
      atTop (𝓝 (∏' k:ℕ,(1-q^(k+1)))⁻¹):=by
  have hs:Summable (fun k:ℕ => ‖-(q^(k+1))‖):=by
    simp only [norm_neg,norm_pow]
    exact (summable_nat_add_iff (f:=fun n:ℕ => ‖q‖^n) 1).mpr
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
  have hn (k:ℕ) : 1 + -(q^(k+1))≠0:=by
    rw [← sub_eq_add_neg,sub_ne_zero]
    intro he
    have hb : ‖q^(k+1)‖ < 1:=by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    rw [← he,norm_one] at hb
    exact lt_irrefl _ hb
  simpa only [sub_eq_add_neg] using
    (multipliable_one_add_of_summable hs).hasProd.tendsto_prod_nat.inv₀
      (tprod_one_add_ne_zero_of_summable hn hs)
end
end A192718
namespace A192718
open Finset PowerSeries Filter Topology
theorem partition_hasSum (q:ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n:ℕ => (Fintype.card (Nat.Partition n):ℂ) * q ^ n)
      (∏' k:ℕ,(1-q^(k+1)))⁻¹:=by
  obtain ⟨r,hr,hr1⟩:=exists_between hq
  have hr0:=lt_of_le_of_lt (norm_nonneg q) hr
  have hr' : ‖r‖ < 1:=by rwa [Real.norm_of_nonneg hr0.le]
  obtain ⟨C,hC⟩:=(partInv_limit hr').bddAbove_range
  let f:=fun N n:ℕ => ((coeff n (partTrunc N):ℕ):ℂ)*q^n
  let g:=fun n:ℕ => (Fintype.card (Nat.Partition n):ℂ)*q^n
  let bound:=fun n:ℕ => C*(‖q‖/r)^n
  have hsum:Summable bound :=
    (hasSum_geometric_of_lt_one (by positivity) ((div_lt_one hr0).mpr hr)).summable.mul_left _
  have hbd (N n:ℕ) : ‖f N n‖≤ bound n:=by
    have he:=partTrunc_eval hr' N
    have hc:((coeff n (partTrunc N):ℕ):ℝ)*r^n≤ C:=by
      have hle:=he.summable.le_tsum n (fun _ _ => by positivity)
      rw [he.tsum_eq] at hle
      exact hle.trans (hC ⟨N,rfl⟩)
    calc ‖f N n‖=((coeff n (partTrunc N):ℕ):ℝ)*r^n*(‖q‖/r)^n:=by
            dsimp [f]
            rw [norm_mul,Complex.norm_natCast,norm_pow,mul_assoc,← mul_pow,
              mul_div_cancel₀ _ hr0.ne']
         _≤_:=mul_le_mul_of_nonneg_right hc (by positivity)
  have hlim (n:ℕ):Tendsto (fun N => f N n) atTop (𝓝 (g n)):=by
    have hcast:Continuous fun u:ℕ => (u:ℂ):=continuous_of_discreteTopology
    exact ((hcast.tendsto _).comp (partTrunc_limit n)).mul_const _
  have hg:Summable g:=hsum.of_norm_bounded fun n =>
    le_of_tendsto (hlim n).norm (Eventually.of_forall fun N => hbd N n)
  have hts:=tendsto_tsum_of_dominated_convergence hsum hlim (Eventually.of_forall hbd)
  have hp:Tendsto (fun N => ∑' n,f N n) atTop (𝓝 (∏' k:ℕ,(1-q^(k+1)))⁻¹) :=
    (partInv_limit hq).congr' (Eventually.of_forall fun N => (partTrunc_eval hq N).tsum_eq.symm)
  rw [← tendsto_nhds_unique hts hp]
  exact hg.hasSum
end A192718
namespace A192718
noncomputable section
open UpperHalfPlane ModularForm EisensteinSeries MatrixGroups PowerSeries
private def evaluates (q:ℂ) (P:PowerSeries ℤ) (w:ℂ):Prop :=
  HasSum (fun n:ℕ => ((coeff n P:ℤ):ℂ) * q ^ n) w
private lemma cauchy {f g:ℕ → ℂ} {a b:ℂ} (h:HasSum f a) (k:HasSum g b) :
    HasSum (fun n:ℕ => ∑ ij∈Finset.HasAntidiagonal.antidiagonal n,f ij.1 * g ij.2) (a*b):=by
  have hm:=summable_mul_of_summable_norm h.summable.norm k.summable.norm
  rw [← h.tsum_eq,← k.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.summable.norm k.summable.norm]
  exact (summable_sum_mul_antidiagonal_of_summable_mul hm).hasSum
private lemma coeff_convolution (q:ℂ) (P Q:PowerSeries ℤ) (n:ℕ) :
    ((coeff n (P*Q):ℤ):ℂ) * q^n =
      ∑ ij∈Finset.HasAntidiagonal.antidiagonal n,(((coeff ij.1 P:ℤ):ℂ) * q^ij.1) *
        (((coeff ij.2 Q:ℤ):ℂ) * q^ij.2):=by
  rw [coeff_mul,Int.cast_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [Int.cast_mul,← Finset.HasAntidiagonal.mem_antidiagonal.mp hij,pow_add]
  exact mul_mul_mul_comm _ _ _ _
private lemma evaluates_mul {q a b:ℂ} {P Q:PowerSeries ℤ}
    (h:evaluates q P a) (k:evaluates q Q b):evaluates q (P*Q) (a*b):=by
  unfold evaluates at *
  exact (cauchy h k).congr_fun (coeff_convolution q P Q)
private lemma evaluates_pow {q w:ℂ} {P:PowerSeries ℤ}
    (h:evaluates q P w) (n:ℕ):evaluates q (P^n) (w^n):=by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    unfold evaluates
    refine (hasSum_ite_eq (0:ℕ) (1:ℂ)).congr_fun ?_
    intro n
    by_cases hn:n=0 <;> simp [coeff_one,hn]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact evaluates_mul ih h
private lemma eval_e4 (z : ℍ) :
    evaluates (qTerm z) (1+240*sigmaThree) (E₄ z):=by
  have h:=ModularForm.hasSum_qExpansion E₄ one_pos one_mem_strictPeriods_SL z
  unfold evaluates
  refine h.congr_fun ?_
  intro n
  rw [show (240:PowerSeries ℤ)=C (240:ℤ) by simp,map_add,coeff_C_mul]
  by_cases hn:n=0
  · subst n
    simp [E_qExpansion_coeff _ ⟨2,rfl⟩,sigmaThree]
  · norm_num [E_qExpansion_coeff _ ⟨2,rfl⟩,show bernoulli 4 = -1 / 30 by decide +kernel,
      hn,coeff_one,sigmaThree,qTerm,Function.Periodic.qParam]
private lemma eval_qJ (z : ℍ) :
    evaluates (qTerm z) qJ (qTerm z * classicalJ z):=by
  have hq : ‖qTerm z‖ < 1:=by
    simpa [qTerm,Function.Periodic.qParam] using norm_qParam_lt_one 1 z
  have hp:evaluates (qTerm z) (PowerSeries.mk fun n => (Fintype.card (Nat.Partition n):ℤ))
      (∏' k:ℕ,(1-qTerm z^(k+1)))⁻¹:=by
    simpa [evaluates] using partition_hasSum _ hq
  have hx:evaluates (qTerm z) (744 * PowerSeries.X) (744 * qTerm z):=by
    unfold evaluates
    rw [show (744:PowerSeries ℤ)=C (744:ℤ) by simp]
    refine (hasSum_ite_eq (1:ℕ) ((744:ℂ)*qTerm z)).congr_fun ?_
    intro n
    rw [coeff_C_mul,coeff_X]
    by_cases hn:n=1 <;> simp [hn]
  have h:=evaluates_mul (evaluates_pow (eval_e4 z) 3) (evaluates_pow hp 24)
  unfold evaluates at *
  have he:=h.sub hx
  have hm:Multipliable (fun n:ℕ => 1 - qTerm z ^ (n+1)):=by
    simpa [qTerm,eta_q_eq_pow] using multipliableLocallyUniformlyOn_eta.multipliable z.2
  have hd:ModularForm.discriminant z=qTerm z * (∏' k:ℕ,(1-qTerm z^(k+1)))^24:=by
    rw [discriminant_eq_q_prod,← hm.tprod_pow]
    simp [qTerm,eta_q_eq_pow,Function.Periodic.qParam]
  have hz:qTerm z≠0:=Complex.exp_ne_zero _
  rw [classicalJ,ofComplex_apply,hd,mul_sub,div_eq_mul_inv,mul_inv,
      mul_left_comm _ _ (_ * _),← mul_assoc (qTerm z) (qTerm z)⁻¹,mul_inv_cancel₀ hz,one_mul,← inv_pow]
  simpa only [qJ,map_sub,Int.cast_sub,sub_mul,mul_comm (qTerm z) 744] using he
theorem classicalJ_hasSum (z:ℂ) (hz : 0 < z.im) :
    HasSum (fun n:ℕ => ((PowerSeries.coeff (n+1) qJ:ℤ):ℂ) * qTerm z ^ n)
      (classicalJ z - (qTerm z)⁻¹):=by
  have h:=eval_qJ ⟨z,hz⟩
  change HasSum (fun n:ℕ => ((PowerSeries.coeff n qJ:ℤ):ℂ) * qTerm z ^ n)
      (qTerm z * classicalJ z) at h
  rw [← hasSum_nat_add_iff' 1] at h
  have hn:qTerm z≠0:=Complex.exp_ne_zero _
  have h':=h.mul_right (qTerm z)⁻¹
  simp only [Finset.range_one,Finset.sum_singleton,qJ_coeff_zero,Int.cast_one,pow_zero,one_mul,sub_mul,
    mul_right_comm (qTerm z) (classicalJ z),pow_succ,mul_assoc,mul_inv_cancel₀ hn,mul_one] at h'
  exact h'
end
end A192718
namespace A192718
open UpperHalfPlane
end A192718
end

-- Theta
section
namespace A192718
open HahnSeries Finset
theorem residue_add (B b:ℕ) (x y:LaurentSeries (ZMod 2)) :
    residuePart B b (x+y)=residuePart B b x + residuePart B b y:=by
  ext n
  rw [coeff_add]
  change (if n % (B:ℤ)=b then (x+y).coeff n else 0) =
    (if n % (B:ℤ)=b then x.coeff n else 0) +
    (if n % (B:ℤ)=b then y.coeff n else 0)
  rw [coeff_add]
  split <;> simp
theorem residue_decomp {B:ℕ} (hB : 0 < B) (x:LaurentSeries (ZMod 2)) :
    ∑ i∈range B,residuePart B i x=x:=by
  ext n
  rw [coeff_sum,sum_eq_single (n % (B:ℤ)).toNat]
  · have h:=Int.emod_nonneg n (show (B:ℤ)≠0 by omega)
    change (if n % (B:ℤ)=((n % (B:ℤ)).toNat:ℤ) then x.coeff n else 0) = _
    rw [if_pos (by omega)]
  · intro i _ hi
    change (if n % (B:ℤ)=i then x.coeff n else 0)=0
    rw [if_neg (by omega)]
  · intro hn
    rw [mem_range] at hn
    have h:=Int.emod_lt_of_pos n (show (0:ℤ) < B by omega)
    omega
private theorem section_residue_iff {B b i:ℕ} (hb:b < B) (hi:i < B)
    {m n:ℤ} (hm:m % (B:ℤ)=i) :
    (m+n) % (B:ℤ)=b ↔ n % (B:ℤ)=(((b+B-i)%B:ℕ):ℤ):=by
  have hmi:m ≡ i [ZMOD (B:ℤ)]:=by
    unfold Int.ModEq
    rw [hm,Int.emod_eq_of_lt (by omega:(0:ℤ)≤ i) (by omega)]
  have he:m+n ≡ (b:ℤ) [ZMOD (B:ℤ)] ↔ n ≡ ((b+B-i:ℕ):ℤ) [ZMOD (B:ℤ)]:=by
    have hi':(i:ℤ) + ((b+B-i:ℕ):ℤ)=b + (B:ℤ):=by omega
    rw [← Int.modEq_add_modulus_iff,← hi']
    exact ⟨fun h => hmi.add_left_cancel h,fun h => hmi.add h⟩
  unfold Int.ModEq at he
  rw [Int.emod_eq_of_lt (by omega:(0:ℤ)≤ b) (by omega)] at he
  rw [Int.natCast_emod]
  exact he
private theorem section_partial {B b i:ℕ} (hb:b < B) (hi:i < B)
    (x y:LaurentSeries (ZMod 2)) :
    residuePart B b (residuePart B i x * y) =
      residuePart B i x * residuePart B ((b+B-i)%B) y:=by
  have hs:(residuePart B ((b+B-i)%B) y).support ⊆ y.support:=by
    intro n hn
    rw [mem_support] at hn ⊢
    change (if n % (B:ℤ)=(((b+B-i)%B:ℕ):ℤ) then y.coeff n else 0)≠0 at hn
    split at hn <;> simp_all
  ext a
  rw [coeff_mul_right' y.isPWO_support hs]
  change (if a % (B:ℤ)=b then (residuePart B i x * y).coeff a else 0) = _
  rw [coeff_mul,Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun mn hmn => ?_
  have hm:=(Finset.mem_antidiagonal.mp hmn)
  have hn:=(mem_support _ _).mp hm.1
  change (if mn.1 % (B:ℤ)=i then x.coeff mn.1 else 0)≠0 at hn
  have hm':mn.1 % (B:ℤ)=i:=by
    by_contra h
    exact hn (if_neg h)
  have hiff:=section_residue_iff hb hi (n:=mn.2) hm'
  rw [hm.2.2] at hiff
  change (if a % (B:ℤ)=b then (residuePart B i x).coeff mn.1 * y.coeff mn.2 else 0) =
    (residuePart B i x).coeff mn.1 *
      (if mn.2 % (B:ℤ)=(((b+B-i)%B:ℕ):ℤ) then y.coeff mn.2 else 0)
  by_cases h:a % (B:ℤ)=b
  · rw [if_pos h,if_pos (hiff.mp h)]
  · rw [if_neg h,if_neg (mt hiff.mpr h),mul_zero]
theorem residue_mul {B b:ℕ} (hB : 0 < B) (hb:b < B)
    (x y:LaurentSeries (ZMod 2)) :
    residuePart B b (x*y)=∑ i∈range B,
      residuePart B i x * residuePart B ((b+B-i)%B) y:=by
  conv_lhs => rw [← residue_decomp hB x,Finset.sum_mul]
  have hsum (s:Finset ℕ) (F:ℕ → LaurentSeries (ZMod 2)) :
      residuePart B b (∑ i∈s,F i)=∑ i∈s,residuePart B b (F i):=by
    induction s using Finset.induction_on with
    | empty => ext n; simp [residuePart]
    | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,residue_add,ih]
  rw [hsum]
  exact sum_congr rfl fun i hi => section_partial hb (mem_range.mp hi) x y
end A192718
namespace A192718
open HahnSeries
private lemma binary_laurent_square (x:LaurentSeries (ZMod 2)) (n:ℤ) :
    (x^2).coeff n=if n%2=0 then x.coeff (n/2) else 0:=by
  let s:=Finset.antidiagonal x.isPWO_support x.isPWO_support n
  let f:ℤ × ℤ → ZMod 2:=fun z => x.coeff z.1 * x.coeff z.2
  let d:=(n/2,n/2)
  have hoff : ∑ z∈s.erase d,f z=0:=by
    refine Finset.sum_involution (fun z _ => z.swap) ?_ ?_ ?_ ?_
    · intro z _
      change x.coeff z.1 * x.coeff z.2 + x.coeff z.2 * x.coeff z.1=0
      exact (show ∀ a b:ZMod 2,a*b + b*a=0 by decide) _ _
    · intro z hz _ h
      obtain ⟨hd,hm⟩:=Finset.mem_erase.mp hz
      have hadd:z.1 + z.2=n:=(Finset.mem_antidiagonal.mp hm).2.2
      have he:z.2=z.1:=congrArg Prod.fst h
      exact hd (Prod.ext (show z.1=n/2 by omega) (show z.2=n/2 by omega))
    · intro z hz
      obtain ⟨hd,hm⟩:=Finset.mem_erase.mp hz
      exact Finset.mem_erase.mpr ⟨fun h => hd (congrArg Prod.swap h),
        Finset.swap_mem_antidiagonal.mpr hm⟩
    · intro z _
      rfl
  rw [sq,coeff_mul]
  change ∑ z∈s,f z = _
  have hd:d∈s ↔ x.coeff (n/2)≠0 ∧ n%2=0:=by
    unfold s d
    rw [Finset.mem_antidiagonal]
    change (x.coeff (n/2)≠0 ∧ x.coeff (n/2)≠0 ∧ n/2 + n/2=n) ↔ _
    rw [and_self_left,show n/2+n/2=n ↔ n%2=0 by omega]
  by_cases hm:d∈s
  · rw [← Finset.add_sum_erase _ _ hm,hoff,add_zero,if_pos (hd.mp hm).2]
    exact (show ∀ a:ZMod 2,a*a=a by decide) (x.coeff (n/2))
  · rw [Finset.erase_eq_of_notMem hm] at hoff
    rw [hoff]
    split
    · rename_i he
      by_contra h
      exact hm (hd.mpr ⟨Ne.symm h,he⟩)
    · rfl
theorem residue_sq (B b:ℕ) (_hB : 0 < B) (_hb:b < 2*B) (x:LaurentSeries (ZMod 2)) :
    residuePart (2*B) b (x^2) =
      if b%2=0 then (residuePart B (b/2) x)^2 else 0:=by
  apply HahnSeries.ext
  funext n
  change (if n % ((2*B:ℕ):ℤ)=b then (x^2).coeff n else 0) = _
  rw [binary_laurent_square,Nat.cast_mul,Nat.cast_ofNat]
  by_cases hn:n % 2=0
  · rw [if_pos hn]
    have h:n % (2*(B:ℤ))=2 * ((n/2) % (B:ℤ)):=by
      conv_lhs => lhs; rw [show n=2 * (n/2) by omega]
      exact Int.mul_emod_mul_of_pos _ _ (by decide)
    rw [h]
    by_cases hb':b%2=0
    · rw [if_pos hb',binary_laurent_square,if_pos hn]
      change _=if (n/2) % (B:ℤ)=((b/2:ℕ):ℤ) then x.coeff (n/2) else 0
      split_ifs <;> first | rfl | omega
    · rw [if_neg hb',coeff_zero,if_neg (by omega)]
  · rw [if_neg hn,ite_self]
    by_cases hb':b%2=0
    · rw [if_pos hb',binary_laurent_square,if_neg hn]
    · rw [if_neg hb',coeff_zero]
end A192718
namespace A192718
open HahnSeries Multipartition
lemma binaryJ_support (n:ℤ) (hn:binaryJ.coeff n≠0):n % 8=7:=by
  change jCoeff n≠0 at hn
  unfold jCoeff at hn
  split_ifs at hn <;> first | omega | contradiction
lemma binaryJ_pow_support (n:ℕ) (k:ℤ) (hk:(binaryJ^n).coeff k≠0) :
    k % 8=(-(n:ℤ)) % 8:=by
  induction n generalizing k with
  | zero =>
    rw [pow_zero,coeff_one] at hk
    by_cases h:k=0
    · simp [h]
    · exact False.elim (hk (if_neg h))
  | succ n ih =>
    rw [pow_succ] at hk
    obtain ⟨a,ha,b,hb,rfl⟩:=support_mul_subset ((mem_support _ _).2 hk)
    have h1:=ih a ((mem_support _ _).1 ha)
    change (a+b) % 8=(-(↑(n+1:ℕ):ℤ)) % 8
    have h2:=binaryJ_support b ((mem_support _ _).1 hb)
    omega
lemma small_J_section (n B b:ℕ) (_hB : 0 < B) (hd:B ∣ 8) (_hb:b < B) :
    residuePart B b (binaryJ^n) =
      if (-(n:ℤ))%(B:ℤ)=b then binaryJ^n else 0:=by
  ext k
  change (if k % (B:ℤ)=b then (binaryJ^n).coeff k else 0) = _
  by_cases hc:(binaryJ^n).coeff k=0
  · split_ifs <;> simp [hc]
  have he:k % (B:ℤ)=(-(n:ℤ)) % (B:ℤ) :=
    Int.ModEq.of_dvd (show (B:ℤ) ∣ 8 by exact_mod_cast hd)
      (show k ≡ -(n:ℤ) [ZMOD 8] from binaryJ_pow_support n k hc)
  rw [he]
  split_ifs <;> simp
lemma binaryJ_mul_X:binaryJ * ((PowerSeries.X:PowerSeries (ZMod 2)) :
    LaurentSeries (ZMod 2)) =
    (dilate 8 (partitionPS^3):LaurentSeries (ZMod 2)):=by
  have hp:PowerSeries.constantCoeff partitionPS=1:=by
    have hc:=congrArg PowerSeries.constantCoeff partition_inverse
    rwa [map_mul,euler_const,one_mul,map_one] at hc
  ext k
  rw [PowerSeries.coe_X,coeff_mul_single,mul_one,PowerSeries.coeff_coe]
  change jCoeff (k-1) = _
  by_cases hneg:k < 0
  · rw [if_pos hneg]
    unfold jCoeff
    rw [if_neg (by omega),if_neg (by omega)]
  rw [if_neg hneg,coeff_dilate]
  by_cases h0:k=0
  · subst k
    simp [jCoeff,hp]
  unfold jCoeff
  rw [if_neg (by omega)]
  by_cases hd : 8 ∣ k.natAbs
  · rw [if_pos hd,if_pos (by omega),show (k-1).toNat + 1=k.natAbs by omega]
  · rw [if_neg hd,if_neg (by omega)]
theorem binaryJ_mul_oddSquares :
    binaryJ * (Multipartition.oddSquares:LaurentSeries (ZMod 2))=1:=by
  have he:dilate 8 (partitionPS^3) * dilate 8 (eulerPS^3)=1:=by
    have hd (a:PowerSeries (ZMod 2)):dilate 8 a=a^8 :=
      (frobenius_iterate a 3).symm
    rw [hd,hd,← mul_pow,← mul_pow,mul_comm partitionPS,partition_inverse,one_pow,one_pow]
  rw [deltaPS_eq,PowerSeries.coe_mul,← mul_assoc,binaryJ_mul_X,
    ← PowerSeries.coe_mul,he,PowerSeries.coe_one]
end A192718
namespace A192718
namespace Closure
open Finset
noncomputable section
abbrev R:=LaurentSeries (ZMod 2)
abbrev K:=IntermediateField (ZMod 2) R
abbrev base:=Algebra.adjoin (ZMod 2) ({binaryJ}:Set R)
abbrev D:R:=Multipartition.oddSquares
variable {L:K} {σ:L ≃ₐ[ZMod 2] L}
def Good {L:K} (σ:L ≃ₐ[ZMod 2] L) (n:ℕ) (x y:R):Prop :=
  (∃ z:L,(z:R)=x ∧ (σ z:R)=y) ∧ IsIntegral base (binaryJ^n * x)
def Family {L:K} (σ:L ≃ₐ[ZMod 2] L) (B n:ℕ) (x:R):Prop :=
  ∀ b < B,Good σ n (residuePart B b x) (residuePart B (9*b%B) x)
variable {x y x' y':R} {m n B:ℕ}
lemma jint:IsIntegral base binaryJ:=by
  let j:base:=⟨binaryJ,Algebra.subset_adjoin (Set.mem_singleton binaryJ)⟩
  exact isIntegral_algebraMap (R:=↥base) (A:=R) (x:=j)
lemma Good.zero:Good σ n 0 0 :=
  ⟨⟨0,rfl,by simp⟩,by rw [mul_zero]; exact isIntegral_zero⟩
lemma Good.add (h:Good σ n x y) (k:Good σ n x' y') :
    Good σ n (x+x') (y+y'):=by
  obtain ⟨⟨a,rfl,rfl⟩,ha⟩:=h
  obtain ⟨⟨b,rfl,rfl⟩,hb⟩:=k
  exact ⟨⟨a+b,rfl,by rw [map_add]; rfl⟩,by rw [mul_add]; exact ha.add hb⟩
lemma Good.mul (h:Good σ m x y) (k:Good σ n x' y') :
    Good σ (m+n) (x*x') (y*y'):=by
  obtain ⟨⟨a,rfl,rfl⟩,ha⟩:=h
  obtain ⟨⟨b,rfl,rfl⟩,hb⟩:=k
  exact ⟨⟨a*b,rfl,by rw [map_mul]; rfl⟩,by rw [pow_add,mul_mul_mul_comm]; exact ha.mul hb⟩
lemma Good.weaken (h:Good σ m x y) (hle:m≤ n):Good σ n x y:=by
  refine ⟨h.1,?_⟩
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hle
  rw [add_comm,pow_add,mul_assoc]
  exact (jint.pow _).mul h.2
lemma Good.sum (s:Finset ℕ) (u v:ℕ → R)
    (h:∀ i∈s,Good σ n (u i) (v i)) :
    Good σ n (∑ i∈s,u i) (∑ i∈s,v i):=by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Good.zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))
lemma fixedPow (hj:∃ z:L,(z:R)=binaryJ ∧ σ z=z) (n:ℕ) :
    Good σ 0 (binaryJ^n) (binaryJ^n):=by
  obtain ⟨z,hz,he⟩:=hj
  refine ⟨⟨z^n,?_,?_⟩,by rw [pow_zero,one_mul];exact jint.pow n⟩
  · rw [← hz]; simp
  · rw [map_pow,he,← hz]; simp
private lemma reindex (B:ℕ) (hB : 0 < B) (hc:B.Coprime 9) (v:ℕ → R) :
    (∑ i∈range B,v i)=∑ i∈range B,v (9*i%B):=by
  have hi:Set.InjOn (fun i => 9*i%B) (range B:Set ℕ):=by
    intro a ha b hb e
    exact (Nat.ModEq.cancel_left_of_coprime hc (show 9*a ≡ 9*b [MOD B] from e)).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  have sub:(range B).image (fun i => 9*i%B) ⊆ range B:=by
    intro i hi'
    obtain ⟨j,_,rfl⟩:=mem_image.mp hi'
    exact mem_range.mpr (Nat.mod_lt _ hB)
  have eq:=Finset.eq_of_subset_of_card_le sub (card_image_of_injOn hi).ge
  exact (congrArg (fun s:Finset ℕ => ∑ i∈s,v i) eq.symm).trans (sum_image hi)
private lemma label (B b i:ℕ) (hB : 0 < B) (hi:i < B) :
    9*((b+B-i)%B)%B=(9*b%B+B-9*i%B)%B:=by
  have h : 9*b+9*B ≡ 9*b%B+B [MOD B]:=by
    show (9*b+9*B)%B=(9*b%B+B)%B
    simp
  have hi':=Nat.mod_lt (9*i) hB
  rw [Nat.mul_mod_mod,Nat.mul_sub,mul_add]
  exact Nat.ModEq.sub (by omega) (by omega) h (Nat.mod_mod (9*i) B).symm
lemma Family.sumFamily (hx:Family σ B n x) (hy:Family σ B n y) :
    Family σ B n (x+y):=by
  intro b hb
  rw [residue_add,residue_add]
  exact (hx b hb).add (hy b hb)
lemma Family.product (hx:Family σ B n x) (hy:Family σ B m y)
    (hB : 0 < B) (h9:B.Coprime 9) :
    Family σ B (n+m) (x*y):=by
  intro b hb
  rw [residue_mul hB hb,residue_mul hB (Nat.mod_lt _ hB)]
  have eq:=reindex B hB h9 (fun i => residuePart B i x *
    residuePart B ((9*b%B+B-i)%B) y)
  rw [eq]
  apply Good.sum
  intro i hi
  have hh:=(hx i (mem_range.mp hi)).mul (hy ((b+B-i)%B) (Nat.mod_lt _ hB))
  rw [label B b i hB (mem_range.mp hi)] at hh
  exact hh
lemma Family.square (hx:Family σ B n x) (hB : 0 < B) :
    Family σ (2*B) (n+n) (x^2):=by
  intro b hb
  have h2 : 0 < 2*B:=by omega
  rw [residue_sq B b hB hb,residue_sq B _ hB (Nat.mod_lt _ h2)]
  by_cases h:b%2=0
  · obtain ⟨i,hi⟩:∃ i,b=2*i:=⟨b/2,by omega⟩
    rw [hi,show 9*(2*i)=2*(9*i) by ring,Nat.mul_mod_mul_left,
      if_pos (by omega),if_pos (by omega),
      Nat.mul_div_cancel_left _ (by decide : 0<2),Nat.mul_div_cancel_left _ (by decide : 0<2),
      sq,sq]
    exact (hx i (by omega)).mul (hx i (by omega))
  · have hh : 9*b%(2*B)%2≠0:=by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 B)]
      omega
    rw [if_neg h,if_neg hh]
    exact Good.zero
lemma poly_power (hj:∃ z:L,(z:R)=binaryJ ∧ σ z=z)
    (hInv:binaryJ*D=1)
    (hD:∀ k:ℕ,3≤ k → 2^k≤ B → Family σ (2^k) ((2^k)^2/16) D)
    (r:ℕ) (hle : 2^r≤ B) (n:ℕ) :
    Family σ (2^r) ((2^r)^2) (binaryJ^n):=by
  induction r generalizing n with
  | zero =>
    intro b hb
    have e:b=0:=by simp at hb; exact hb
    have eq:residuePart 1 0 (binaryJ^n)=binaryJ^n:=by
      rw [small_J_section n 1 0 (by decide) (by decide) (by decide)]
      simp
    rw [pow_zero,e,Nat.mod_one,eq]
    exact (fixedPow hj n).weaken (Nat.zero_le _)
  | succ r ih =>
    by_cases hr:r+1≤3
    · intro b hb
      have hd : 2^(r+1) ∣ 8:=pow_dvd_pow 2 hr
      have hp : 0 < 2^(r+1):=by positivity
      have he : 9*b%(2^(r+1))=b:=by
        rw [show 9*b=b+8*b by ring,Nat.add_mod,Nat.mod_eq_zero_of_dvd (hd.trans (dvd_mul_right 8 b)),
          add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hb]
      rw [he,small_J_section n _ b hp hd hb]
      split
      · exact (fixedPow hj n).weaken (Nat.zero_le _)
      · exact Good.zero
    have hp : 0 < 2^r:=by positivity
    rw [pow_succ',Nat.mul_comm 2 (2^r)] at hle
    have le : 2^r≤ B:=by omega
    have hs:=(ih le ((n+1)/2)).square hp
    rw [pow_succ']
    by_cases hn:n%2=0
    · rw [show binaryJ ^ n=(binaryJ ^ ((n+1)/2))^2 by
            rw [←pow_mul,show (n+1)/2*2=n by omega]]
      exact fun b hb => (hs b hb).weaken (by nlinarith [sq_nonneg (2^r:ℕ)])
    have eq:binaryJ^n=D * (binaryJ^((n+1)/2))^2:=by
      rw [←pow_mul,show (n+1)/2*2=n+1 by omega,pow_succ',←mul_assoc,
        mul_comm D binaryJ,hInv,one_mul]
    rw [eq]
    have hd:=hD (r+1) (by omega) (by rw [pow_succ]; exact hle)
    rw [pow_succ'] at hd
    have hc:(2*2^r).Coprime 9:=by
      rw [←pow_succ']
      exact Nat.Coprime.pow_left _ (by decide:Nat.Coprime 2 9)
    refine fun b hb => ((hd.product hs (by omega) hc) b hb).weaken ?_
    rw [mul_pow]
    norm_num
    omega
lemma poly_all (hj:∃ z:L,(z:R)=binaryJ ∧ σ z=z)
    (hInv:binaryJ*D=1)
    (hD:∀ k:ℕ,3≤ k → 2^k≤ B → Family σ (2^k) ((2^k)^2/16) D)
    (hB:∃ r:ℕ,B=2^r) (f:R) (hf:f∈base) :
    Family σ B (B^2) f:=by
  change f∈Algebra.adjoin (ZMod 2) ({binaryJ}:Set R) at hf
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hf
  obtain ⟨p,rfl⟩:=hf
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.sumFamily hq
  | monomial n c =>
    change Family σ B (B^2) (Polynomial.aeval binaryJ (Polynomial.monomial n c))
    rw [Polynomial.aeval_monomial]
    rcases (show ∀ a:ZMod 2,a=0 ∨ a=1 by decide) c with rfl|rfl
    · rw [map_zero,zero_mul]
      have eq (b:ℕ):residuePart B b 0=0:=by
        ext i
        change (if i%(B:ℤ)=b then (0:R).coeff i else 0) = _
        simp
      intro b _
      rw [eq,eq]
      exact Good.zero
    · rw [map_one,one_mul]
      obtain ⟨r,rfl⟩:=hB
      exact poly_power hj hInv hD r le_rfl n
end
end Closure
end A192718
namespace A192718
open Finset
private lemma nine_lift (k:ℕ) :
    ∃ d:ℕ,9^(2^k)=1 + 8*2^k*(2*d+1):=by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨d,hd⟩:=ih
    refine ⟨d + 2*2^k*(2*d+1)^2,?_⟩
    rw [pow_succ (2:ℕ) k,pow_mul,hd]
    ring
private lemma nine_orbit (k i j:ℕ) (hi:i%2=1) (he:i%8=j%8) :
    ∃ n:ℕ,Nat.ModEq (8*2^k) (9^n*i) j:=by
  induction k with
  | zero =>
    refine ⟨0,?_⟩
    simpa only [pow_zero,mul_one,one_mul] using (show Nat.ModEq 8 i j from he)
  | succ k ih =>
    obtain ⟨n,hn⟩:=ih
    let D:=8*2^k
    let x:=9^n*i
    have hx:x%2=1:=by
      have h:Nat.ModEq 2 9 1:=by decide
      have:=(h.pow n).mul_right i
      simpa only [Nat.ModEq,show (1:ℕ)%2=1 by decide] using
        (show Nat.ModEq 2 x 1 from this.trans (by simpa using (show Nat.ModEq 2 i 1 from hi)))
    have hxx:x%D + D*(x/D)=x:=Nat.mod_add_div _ _
    have hj:x%D + D*(j/D)=j:=by
      rw [show x%D=j%D from hn,Nat.mod_add_div]
    rw [pow_succ (2:ℕ) k,← mul_assoc]
    change ∃ m:ℕ,Nat.ModEq (D*2) (9^m*i) j
    by_cases h:x/D%2=j/D%2
    · refine ⟨n,?_⟩
      have h':=((show Nat.ModEq 2 (x/D) (j/D) from h).mul_left' D).add_left (x%D)
      rw [hxx,hj] at h'
      exact h'
    · obtain ⟨d,hd⟩:=nine_lift k
      have hh:Nat.ModEq 2 (x/D+(2*d+1)*x) (j/D):=by
        unfold Nat.ModEq
        rw [Nat.add_mod,Nat.mul_mod,hx]
        omega
      have h':=(hh.mul_left' D).add_left (x%D)
      rw [mul_add,← add_assoc,hxx,hj] at h'
      refine ⟨2^k+n,?_⟩
      rw [pow_add,mul_assoc (9^(2^k)) (9^n) i,hd,add_mul,one_mul,mul_assoc (8*2^k) (2*d+1) (9^n*i)]
      exact h'
theorem orbit8_perm (B p:ℕ) (hB : 16≤ B) (hd:∃ j:ℕ,B=2^j) (hp:p%2=1) :
    ∃ e:Equiv.Perm ↥(orbit8 B p),(∀ i,(e i).val=9*i.val%B) ∧
      (∀ i j,∃ n:ℕ,(e^n) i=j):=by
  classical
  obtain ⟨s,hs⟩:=hd
  have hs3 : 3≤ s:=by
    by_contra! h
    have:=Nat.pow_lt_pow_right (by decide : 1 < 2) h
    omega
  have hpow:B=8*2^(s-3):=by
    calc B=2^(3+(s-3)):=by rw [Nat.add_sub_of_le hs3,hs]
      _ = _:=by rw [pow_add]; rfl
  have hd8 : 8 ∣ B:=⟨_,hpow⟩
  have hi (i:↥(orbit8 B p)):i.val < B ∧ (p+i.val)%8=0 :=
    ⟨mem_range.mp (mem_filter.mp i.property).1,(mem_filter.mp i.property).2⟩
  have him (i:↥(orbit8 B p)) : 9*i.val%B∈orbit8 B p:=by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩
    rw [Nat.add_mod,Nat.mod_mod_of_dvd _ hd8]
    have:=hi i
    omega
  let f:=fun i:↥(orbit8 B p) => (⟨9*i.val%B,him i⟩:↥(orbit8 B p))
  have hinj:Function.Injective f:=by
    intro i j he
    have hm:Nat.ModEq B (9*i.val) (9*j.val):=congrArg Subtype.val he
    have hcop:Nat.Coprime B 9:=by
      rw [hs]
      exact (by decide:Nat.Coprime 2 9).pow_left _
    have e:i.val % B=j.val % B:=Nat.ModEq.cancel_left_of_coprime hcop hm
    rw [Nat.mod_eq_of_lt (hi i).1,Nat.mod_eq_of_lt (hi j).1] at e
    exact Subtype.ext e
  let e:Equiv.Perm ↥(orbit8 B p):=Equiv.ofBijective f hinj.bijective_of_finite
  have gen (i:↥(orbit8 B p)):(e i).val=9*i.val%B:=rfl
  refine ⟨e,gen,?_⟩
  intro i j
  have hpow_apply (n:ℕ):((e^n) i).val=9^n*i.val%B:=by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_mul,Nat.mod_eq_of_lt (hi i).1]; rfl
    | succ n ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,gen,ih,Nat.mul_mod_mod,pow_succ',mul_assoc]
  have hii:=hi i
  have hjj:=hi j
  obtain ⟨n,hn⟩:=nine_orbit (s-3) i.val j.val (by omega) (by omega)
  rw [← hpow] at hn
  refine ⟨n,Subtype.ext ?_⟩
  rw [hpow_apply]
  exact (show 9^n*i.val%B=j.val%B from hn).trans (Nat.mod_eq_of_lt hjj.1)
theorem orbit8_conjugate (B p:ℕ) (hB : 16≤ B)
    (hd:∃ j:ℕ,B=2^j) (hp:p%2=1)
    (J:LaurentSeries (ZMod 2)) (F:ℕ → LaurentSeries (ZMod 2))
    (L:IntermediateField (ZMod 2) (LaurentSeries (ZMod 2))) (σ:L ≃ₐ[ZMod 2] L)
    (hfix:∀ x:L,σ x=x →
      (x:LaurentSeries (ZMod 2))∈IntermediateField.adjoin (ZMod 2) {J})
    (hF:∀ b:ℕ,b < B → ∃ x:L,(x:LaurentSeries (ZMod 2))=F b ∧
      (σ x:LaurentSeries (ZMod 2))=F (9*b%B)) :
    Conjugate J (orbit8 B p) F:=by
  classical
  obtain ⟨e,hgen,htrans⟩:=orbit8_perm B p hB hd hp
  let G (b:ℕ):L:=if h:b < B then Classical.choose (hF b h) else 0
  have hG (b:ℕ) (hb:b∈orbit8 B p) :
      (G b:LaurentSeries (ZMod 2))=F b ∧
      (σ (G b):LaurentSeries (ZMod 2))=F (9*b%B):=by
    have hl:=mem_range.mp (mem_filter.mp hb).1
    unfold G
    rw [dif_pos hl]
    exact Classical.choose_spec (hF b hl)
  have step (i:↥(orbit8 B p)) : σ (G i)=G (e i):=by
    apply Subtype.ext
    exact (hG i i.property).2.trans ((congrArg F (hgen i).symm).trans
      (hG (e i) (e i).property).1.symm)
  refine ⟨L,σ,G,e,hfix,fun b hb => (hG b hb).1,step,?_⟩
  intro i j
  obtain ⟨n,hn⟩:=htrans i j
  refine ⟨n,?_⟩
  have iterate (m:ℕ):(σ^m) (G i)=G ((e^m) i):=by
    induction m with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ m ih =>
      rw [pow_succ',pow_succ',Equiv.Perm.mul_apply]
      change σ ((σ^m) (G i)) = _
      rw [ih,step]
  rw [iterate,hn]
end A192718
namespace A192718
variable {E:Type*} [Field E] [Algebra (ZMod 2) E] [CharP E 2]
structure ThetaRules (θ:ℤ → ℕ → E):Prop where
  period:∀ {a b:ℤ} {m:ℕ},a ≡ b [ZMOD (m:ℤ)] → θ a m = θ b m
  neg:∀ (a:ℤ) (m:ℕ),θ (-a) m = θ a m
  double:∀ (a:ℤ) (m:ℕ),θ (2*a) (2*m) = θ a m ^ 4
  zero_two : θ 0 2=1
  one_two : θ 1 2=0
  odd_ne:∀ (a:ℤ) (m:ℕ),a % 2=1 → 4 ∣ m → θ a m≠0
  split:∀ (a:ℤ) (m:ℕ),0 < m → θ a (2*m) + θ (a+m) (2*m) = θ a m
  pair:∀ (a:ℤ) (m:ℕ),4 ∣ m → (∃ r:ℕ,m=2^r) → Odd a →
    θ a (2*m) * θ (a+m) (2*m) = θ 1 4 ^ (m^2/2) * θ (a+(m:ℤ)/2) m ^ 2
  cross:∀ (a b:ℤ) (m:ℕ),0 < m → Odd a → Odd b →
    θ a (2*m) * θ b (2*m) + θ (a+m) (2*m) * θ (b+m) (2*m) =
      θ ((a+b)/2) m ^ 2 * θ ((a-b)/2) m ^ 2
end A192718
namespace A192718
variable {E:Type*} [Field E] [Algebra (ZMod 2) E]
def Acts (K:IntermediateField (ZMod 2) E) (σ:K ≃ₐ[ZMod 2] K) (x y:E):Prop :=
  ∃ hx:x∈K,(σ ⟨x,hx⟩:E)=y
private lemma quad_zero {K:IntermediateField (ZMod 2) E} {x:E}
    (hx:x ∉ K) (u v:K) (h:(u:E) + v*x=0):u=0 ∧ v=0:=by
  by_cases hv:(v:E)=0
  · exact ⟨Subtype.ext (by simpa [hv] using h),Subtype.ext hv⟩
  · have he:x = -(u:E) / v:=by
      rw [eq_div_iff hv]
      linear_combination h
    exact False.elim (hx (he.symm ▸ K.div_mem (K.neg_mem u.property) v.property))
private lemma quad_inv {K:IntermediateField (ZMod 2) E} {x:E}
    (hx:x ∉ K) (a b:K) (h:x^2=(a:E)*x + (b:E)) (u v:K) :
    ∃ c d:K,((u:E) + v*x)⁻¹=(c:E) + d*x:=by
  by_cases hz:(u:E) + v*x=0
  · exact ⟨0,0,by simp [hz]⟩
  let D:=u*(u+v*a) - v^2*b
  have hm:((u:E)+v*x) * (↑(u+v*a:K) + ↑(-v)*x)=(D:E):=by
    unfold D
    push_cast
    linear_combination - (v:E)^2 * h
  have hd:(D:E)≠0:=by
    intro hd
    have hn:=(mul_eq_zero.mp (hm.trans hd)).resolve_left hz
    obtain ⟨h1,h2⟩:=quad_zero hx (u+v*a) (-v) hn
    have hv:=neg_eq_zero.mp h2
    have hu:u=0:=by simpa [hv] using h1
    exact hz (by simp [hu,hv])
  refine ⟨(u+v*a)/D,(-v)/D,?_⟩
  apply inv_eq_of_mul_eq_one_right
  rw [IntermediateField.coe_div,IntermediateField.coe_div,div_mul_eq_mul_div,← add_div]
  rw [← mul_div_assoc,hm,div_self hd]
private lemma quad_mul {K:IntermediateField (ZMod 2) E} {x:E}
    (a b:K) (h:x^2=(a:E)*x + (b:E)) (u v r s:K) :
    ((u:E)+v*x)*((r:E)+s*x) =
      ↑(u*r+v*s*b:K) + ↑(u*s+v*r+v*s*a:K)*x:=by
  push_cast
  linear_combination (v:E)*s*h
private lemma quad_field (K:IntermediateField (ZMod 2) E) (a b:K)
    (x:E) (hx:x ∉ K) (hxq:x^2=(a:E)*x+(b:E)) :
    ∃ L:IntermediateField (ZMod 2) E,
      ∀ z:E,z∈L ↔ ∃ c d:K,z=(c:E)+(d:E)*x:=by
  let L:IntermediateField (ZMod 2) E :=
    { carrier:={z | ∃ c d:K,z=(c:E)+(d:E)*x}
      zero_mem':=⟨0,0,by simp⟩
      one_mem':=⟨1,0,by simp⟩
      add_mem':=by
        rintro _ _ ⟨u,v,rfl⟩ ⟨r,s,rfl⟩
        exact ⟨u+r,v+s,by push_cast; ring⟩
      mul_mem':=by
        rintro _ _ ⟨u,v,rfl⟩ ⟨r,s,rfl⟩
        exact ⟨_,_,quad_mul a b hxq u v r s⟩
      inv_mem':=by
        rintro _ ⟨u,v,rfl⟩
        exact quad_inv hx a b hxq u v
      algebraMap_mem':=fun k => ⟨algebraMap (ZMod 2) K k,0,by simp⟩ }
  exact ⟨L,fun _ => Iff.rfl⟩
private lemma quad_map (K L:IntermediateField (ZMod 2) E)
    (σ:K ≃ₐ[ZMod 2] K) (a b:K) (x y:E)
    (hx:x ∉ K) (hxq:x^2=(a:E)*x+(b:E))
    (hyq:y^2=(σ a:E)*y+(σ b:E)) (hKL:K≤ L) (hyL:y∈L)
    (hdec:∀ z:L,∃ c d:K,(z:E)=(c:E)+(d:E)*x) :
    ∃ f:L →ₐ[ZMod 2] L,∀ (z:L) (u v:K),(z:E)=(u:E)+v*x →
      (f z:E)=(σ u:E)+(σ v:E)*y:=by
  choose r s hrs using hdec
  let f:L → L:=fun z =>
    ⟨(σ (r z):E)+(σ (s z):E)*y,
      L.add_mem (hKL (σ (r z)).property) (L.mul_mem (hKL (σ (s z)).property) hyL)⟩
  have hf (z:L) (u v:K) (hz:(z:E)=(u:E)+v*x) :
      (f z:E)=(σ u:E)+(σ v:E)*y:=by
    obtain ⟨hu,hv⟩:=quad_zero hx (r z - u) (s z - v) (by
      push_cast
      linear_combination hz - hrs z)
    dsimp [f]
    rw [sub_eq_zero.mp hu,sub_eq_zero.mp hv]
  have f0:f 0=0:=by
    apply Subtype.ext
    rw [hf 0 0 0 (by simp)]; simp
  have f1:f 1=1:=by
    apply Subtype.ext
    rw [hf 1 1 0 (by simp)]; simp
  have fadd (z w:L):f (z+w)=f z+f w:=by
    apply Subtype.ext
    rw [IntermediateField.coe_add,hf z _ _ (hrs z),hf w _ _ (hrs w)]
    rw [hf (z+w) (r z+r w) (s z+s w) (by
      rw [IntermediateField.coe_add,hrs z,hrs w]
      push_cast
      ring)]
    simp only [map_add,IntermediateField.coe_add]
    ring
  have fmul (z w:L):f (z*w)=f z*f w:=by
    apply Subtype.ext
    rw [IntermediateField.coe_mul,hf z _ _ (hrs z),hf w _ _ (hrs w)]
    rw [hf (z*w) (r z*r w+s z*s w*b) (r z*s w+s z*r w+s z*s w*a) (by
      rw [IntermediateField.coe_mul,hrs z,hrs w]
      exact quad_mul a b hxq _ _ _ _)]
    rw [quad_mul _ _ hyq]
    simp only [map_add,map_mul]
  have fc (k:ZMod 2):f (algebraMap (ZMod 2) L k)=algebraMap (ZMod 2) L k:=by
    apply Subtype.ext
    rw [hf _ (algebraMap (ZMod 2) K k) 0 (by simp)]
    simp
  exact ⟨{ toFun:=f,map_zero':=f0,map_one':=f1,map_mul':=fmul,
           map_add':=fadd,commutes':=fc },hf⟩
theorem quadLift (K:IntermediateField (ZMod 2) E) (σ:K ≃ₐ[ZMod 2] K)
    (a b:K) (x y:E) (hx:x∉K) (hy:y∉K) (hxq:x^2=(a:E)*x+(b:E))
    (hyq:y^2=(σ a:E)*y+(σ b:E)) (hxy:∃ c d:K,y=(c:E)+(d:E)*x) :
    ∃ (L:IntermediateField (ZMod 2) E) (τ:L ≃ₐ[ZMod 2] L),
      K≤ L ∧ (∀ z:K,Acts L τ z (σ z)) ∧ Acts L τ x y ∧
      ∀ z:L,∃ c d:K,(z:E)=(c:E)+(d:E)*x:=by
  obtain ⟨L,hL⟩:=quad_field K a b x hx hxq
  have hKL:K≤ L:=fun z hz => (hL z).mpr ⟨⟨z,hz⟩,0,by simp⟩
  have hdec (z:L):=(hL z).mp z.property
  obtain ⟨f,hf⟩:=quad_map K L σ a b x y hx hxq hyq hKL ((hL y).mpr hxy) hdec
  obtain ⟨c,d,he⟩:=hxy
  have hd:(d:E)≠0:=by
    intro h
    apply hy
    rw [he,h,zero_mul,add_zero]
    exact c.property
  have surj:Function.Surjective f:=by
    intro w
    obtain ⟨u,v,hw⟩:=hdec w
    let r:=σ.symm (u-(v/d)*c)
    let s:=σ.symm (v/d)
    let z:L:=⟨(r:E)+s*x,(hL _).mpr ⟨r,s,rfl⟩⟩
    refine ⟨z,Subtype.ext ?_⟩
    rw [hf z r s rfl,hw,he]
    simp only [r,s,AlgEquiv.apply_symm_apply]
    push_cast
    field_simp
    ring
  refine ⟨L,AlgEquiv.ofBijective f ⟨f.injective,surj⟩,hKL,?_,?_,hdec⟩
  · intro z
    refine ⟨hKL z.property,?_⟩
    change (f ⟨(z:E),hKL z.property⟩:E)=(σ z:E)
    rw [hf _ z 0 (by simp)]
    simp
  · have hxL:x∈L:=(hL x).mpr ⟨0,1,by simp⟩
    refine ⟨hxL,?_⟩
    change (f ⟨x,hxL⟩:E)=y
    rw [hf _ 0 1 (by simp)]
    simp
end A192718
namespace A192718
theorem pow_cong_lift (n:ℕ) (hn : 1≤ n) (u:ℤ) (hu:u % 8=3) :
    u^(2^n:ℕ) ≡ (1 + 4*2^n) [ZMOD (8*2^n:ℤ)]:=by
  have aux:∃ t:ℤ,u^(2^n:ℕ)=1 + 4*2^n + 8*2^n*t:=by
    induction n,hn using Nat.le_induction with
    | base =>
      obtain ⟨k,hk⟩:∃ k:ℤ,u=3 + 8*k:=⟨u/8,by omega⟩
      refine ⟨3*k + 4*k^2,?_⟩
      rw [hk]
      ring
    | succ n _ ih =>
      obtain ⟨t,ht⟩:=ih
      refine ⟨t + 2^n*(1 + 2*t)^2,?_⟩
      rw [pow_succ,pow_mul,ht,pow_succ]
      ring
  obtain ⟨t,ht⟩:=aux
  rw [Int.modEq_iff_dvd]
  exact ⟨-t,by rw [ht]; ring⟩
end A192718
namespace A192718
variable {E:Type*} [Field E] [Algebra (ZMod 2) E]
def TowerAt (θ:ℤ → ℕ → E) (n:ℕ):Prop :=
  ∃ (K:IntermediateField (ZMod 2) E) (σ:K ≃ₐ[ZMod 2] K),
    IntermediateField.adjoin (ZMod 2) {θ 1 4}≤ K ∧
    (∀ z:K,σ z=z → (z:E)∈IntermediateField.adjoin (ZMod 2) {θ 1 4}) ∧
    (∀ i:ℕ,i≤ n → ∀ a:ℤ,Acts K σ (θ a (4*2^i)) (θ (3*a) (4*2^i))) ∧
    Acts K σ (θ 1 4) (θ 1 4) ∧ σ^(2^n)=1
namespace Acts
variable {K:IntermediateField (ZMod 2) E} {σ τ:K ≃ₐ[ZMod 2] K} {x y z w:E}
lemma mem (h:Acts K σ x y):x∈K:=h.choose
lemma unique (h:Acts K σ x y) (g:Acts K σ x z):y=z :=
  h.choose_spec.symm.trans g.choose_spec
lemma add (h:Acts K σ x y) (g:Acts K σ z w):Acts K σ (x+z) (y+w):=by
  obtain ⟨hx,rfl⟩:=h
  obtain ⟨hz,rfl⟩:=g
  refine ⟨add_mem hx hz,?_⟩
  change (σ (⟨x,hx⟩ + ⟨z,hz⟩):E) = _
  rw [map_add]; rfl
lemma mul (h:Acts K σ x y) (g:Acts K σ z w):Acts K σ (x*z) (y*w):=by
  obtain ⟨hx,rfl⟩:=h
  obtain ⟨hz,rfl⟩:=g
  refine ⟨mul_mem hx hz,?_⟩
  change (σ (⟨x,hx⟩ * ⟨z,hz⟩):E) = _
  rw [map_mul]; rfl
lemma pow (h:Acts K σ x y) (d:ℕ):Acts K σ (x^d) (y^d):=by
  obtain ⟨hx,rfl⟩:=h
  refine ⟨pow_mem hx d,?_⟩
  change (σ ((⟨x,hx⟩:K)^d):E) = _
  rw [map_pow,IntermediateField.coe_pow]
lemma div (h:Acts K σ x y) (g:Acts K σ z w):Acts K σ (x/z) (y/w):=by
  obtain ⟨hx,rfl⟩:=h
  obtain ⟨hz,rfl⟩:=g
  refine ⟨div_mem hx hz,?_⟩
  change (σ ((⟨x,hx⟩:K) / ⟨z,hz⟩):E) = _
  rw [map_div₀]; rfl
lemma comp (h:Acts K σ x y) (g:Acts K τ y z):Acts K (τ*σ) x z:=by
  obtain ⟨hx,rfl⟩:=h
  exact ⟨hx,g.choose_spec⟩
lemma id (hx:x∈K):Acts K 1 x x:=⟨hx,rfl⟩
lemma fixed (h:Acts K σ x x) (d:ℕ):Acts K (σ^d) x x:=by
  induction d with
  | zero => rw [pow_zero]; exact id h.mem
  | succ d ih => rw [pow_succ']; exact ih.comp h
lemma extend {L:IntermediateField (ZMod 2) E} {s:L ≃ₐ[ZMod 2] L}
    (h:Acts K σ x y) (hl:∀ z:K,Acts L s z (σ z)):Acts L s x y:=by
  obtain ⟨hx,rfl⟩:=h
  exact hl ⟨x,hx⟩
lemma iter {L:IntermediateField (ZMod 2) E} {s:L ≃ₐ[ZMod 2] L}
    (hl:∀ z:K,Acts L s z (σ z)) (d:ℕ) (z:K):Acts L (s^d) z ((σ^d) z):=by
  induction d with
  | zero => simp only [pow_zero,AlgEquiv.one_apply]; exact id (hl z).mem
  | succ d ih => rw [pow_succ',pow_succ',AlgEquiv.mul_apply]; exact ih.comp (hl _)
end Acts
namespace ThetaRules
variable [CharP E 2]
variable {θ:ℤ → ℕ → E} (H:ThetaRules θ)
  {m:ℕ} {K:IntermediateField (ZMod 2) E} {σ:K ≃ₐ[ZMod 2] K}
include H
omit [Algebra (ZMod 2) E] in
lemma quad (hm : 0 < m) (hm4 : 4 ∣ m) (hpow:∃ r:ℕ,m=2^r)
    (a:ℤ) (ha:Odd a) :
    θ a (2*m)^2 = θ a m * θ a (2*m) + θ 1 4 ^ (m^2/2) * θ (a+(m:ℤ)/2) m ^ 2:=by
  rw [← H.pair a m hm4 hpow ha,← H.split a m hm,add_mul,mul_comm (θ (a + m) (2*m)),
      add_assoc,CharTwo.add_self_eq_zero,add_zero,sq]
omit [Algebra (ZMod 2) E] in
lemma linear (hm : 0 < m) (hm4 : 4 ∣ m) (a b:ℤ) (ha:Odd a) (hb:Odd b) :
    θ b (2*m) =
      (θ a m * θ b m + θ ((a+b)/2) m ^ 2 * θ ((a-b)/2) m ^ 2 +
       θ b m * θ a (2*m)) / θ a m:=by
  apply (eq_div_iff (H.odd_ne a m (Int.odd_iff.mp ha) hm4)).mpr
  rw [← H.cross a b m hm ha hb]
  have e (c:ℤ) : θ (c+m) (2*m) = θ c m - θ c (2*m):=by
    rw [← H.split c m hm,add_sub_cancel_left]
  rw [e a,e b]
  have two:(2:E)=0:=by rw [← one_add_one_eq_two]; exact CharTwo.add_self_eq_zero 1
  linear_combination (-(θ a m * θ b m + θ a (2*m) * θ b (2*m) - θ a m * θ b (2*m))) * two
lemma image (hm : 0 < m) (hm4 : 4 ∣ m) {u:ℤ} (hu:Odd u)
    (hs:∀ a,Acts K σ (θ a m) (θ (u*a) m))
    (h1:Acts K σ (θ 1 (2*m)) (θ u (2*m))) :
    ∀ b:ℤ,Acts K σ (θ b (2*m)) (θ (u*b) (2*m)):=by
  intro b
  by_cases hb:Odd b
  · rw [H.linear hm hm4 1 b (by decide) hb,H.linear hm hm4 u (u*b) hu (hu.mul hb)]
    have h0:=hs 1
    rw [mul_one] at h0
    have hsum:=hs ((1+b)/2)
    have hsub:=hs ((1-b)/2)
    rw [← Int.mul_ediv_assoc _ (by have:=Int.odd_iff.mp hb; omega),mul_add,mul_one] at hsum
    rw [← Int.mul_ediv_assoc _ (by have:=Int.odd_iff.mp hb; omega),mul_sub,mul_one] at hsub
    exact (((h0.mul (hs b)).add ((hsum.pow 2).mul (hsub.pow 2))).add ((hs b).mul h1)).div h0
  · have hd : 2 ∣ b:=by rw [Int.odd_iff] at hb; omega
    obtain ⟨c,rfl⟩:=hd
    rw [mul_left_comm u,H.double,H.double]
    exact (hs c).pow 4
omit H [CharP E 2] in
lemma iterate {u:ℤ} (hs:∀ a,Acts K σ (θ a m) (θ (u*a) m)) (d:ℕ) :
    ∀ b:ℤ,Acts K (σ^d) (θ b m) (θ (u^d*b) m):=by
  intro b
  induction d with
  | zero => rw [pow_zero,pow_zero,one_mul]; exact Acts.id (hs _).mem
  | succ d ih => rw [pow_succ',pow_succ',mul_assoc]; exact ih.comp (hs _)
omit [CharP E 2] in
lemma jump {n:ℕ} (he:m=4*2^n) (u:ℤ) (hu:u % 8=3)
    (hs:∀ a,Acts K σ (θ a (2*m)) (θ (u*a) (2*m))) :
    Acts K (σ^(2^n)) (θ 1 (2*m)) (θ (1+m) (2*m)):=by
  have hi:=iterate hs (2^n) 1
  rw [mul_one] at hi
  have hj : θ (u^(2^n:ℕ)) (2*m) = θ (1+m) (2*m):=by
    by_cases hn:n=0
    · subst n m
      norm_num
      rw [← H.neg (u) 8]
      apply H.period
      change (-u)%8=5%8
      omega
    · apply H.period
      rw [he]
      push_cast
      rw [show (2:ℤ)*(4*2^n)=8*2^n by ring]
      exact pow_cong_lift n (by omega) u hu
  rwa [hj] at hi
lemma linear_mem (hm : 0 < m) (hm4 : 4 ∣ m) (a b:ℤ) (ha:Odd a) (hb:Odd b)
    (hs:∀ d,θ d m∈K) :
    ∃ c d:K,θ b (2*m)=(c:E) + (d:E)*θ a (2*m):=by
  refine ⟨⟨(θ a m * θ b m + θ ((a+b)/2) m ^ 2 * θ ((a-b)/2) m ^ 2) / θ a m,
      div_mem (add_mem (mul_mem (hs _) (hs _)) (mul_mem (pow_mem (hs _) _) (pow_mem (hs _) _))) (hs _)⟩,
    ⟨θ b m / θ a m,div_mem (hs _) (hs _)⟩,?_⟩
  rw [H.linear hm hm4 a b ha hb,add_div,div_mul_eq_mul_div]
lemma outside (hm : 0 < m) (hm4 : 4 ∣ m) (hpow:∃ r:ℕ,m=2^r)
    {n:ℕ} (he:m=4*2^n) (hs:∀ a,Acts K σ (θ a m) (θ (3*a) m))
    (hsord : σ^(2^n)=1)
    (hq:Acts K σ (θ 1 4 ^ (m^2/2) * θ (1+(m:ℤ)/2) m ^ 2)
      (θ 1 4 ^ (m^2/2) * θ (3+(m:ℤ)/2) m ^ 2))
    (hout:n=0 → θ 1 8 ∉ K) :
    θ 1 (2*m) ∉ K:=by
  intro hx
  have hn : 1≤ n:=by
    by_contra! hn
    have em : 2*m=8:=by rw [he,show n=0 by omega]; rfl
    rw [em] at hx; specialize hout (by omega)
    contradiction
  let y:E:=σ ⟨_,hx⟩
  have hy:Acts K σ (θ 1 (2*m)) y:=⟨hx,rfl⟩
  have h1:=hs 1
  rw [mul_one] at h1
  have qe:=hy.pow 2
  rw [H.quad hm hm4 hpow 1 (by decide)] at qe
  have eq:=qe.unique ((h1.mul hy).add hq)
  have roots:(y+θ 3 (2*m)) * (y+θ (3+m) (2*m))=0:=by
    rw [← H.pair 3 m hm4 hpow (by decide),← H.split 3 m hm] at eq
    apply CharTwo.add_eq_zero.mpr at eq
    linear_combination eq
  have hm8 : 8 ∣ m:=by
    obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
    rw [he,hk,pow_succ]
    exact ⟨2^k,by ring⟩
  obtain ⟨u,hu,hum,hyu⟩:∃ u:ℤ,u%8=3 ∧ u ≡ 3 [ZMOD (m:ℤ)] ∧ y = θ u (2*m):=by
    rcases mul_eq_zero.mp roots with h|h
    · exact ⟨3,rfl,Int.ModEq.refl _,CharTwo.add_eq_zero.mp h⟩
    · exact ⟨3+m,by omega,by rw [Int.modEq_iff_dvd]; exact ⟨-1,by ring⟩,CharTwo.add_eq_zero.mp h⟩
  have huodd:Odd u:=Int.odd_iff.mpr (by omega)
  have hsu:∀ a,Acts K σ (θ a m) (θ (u*a) m):=by
    intro a
    rw [H.period (hum.mul_right a)]
    exact hs a
  rw [hyu] at hy
  have jump':=H.jump he u hu (H.image hm hm4 huodd hsu hy)
  rw [hsord] at jump'
  have z:=(Acts.id hx).unique jump'
  have ht:=H.split 1 m hm
  rw [← z,CharTwo.add_self_eq_zero] at ht
  exact H.odd_ne 1 m rfl hm4 ht.symm
omit [CharP E 2] in
lemma tower_base:TowerAt θ 0:=by
  let K:=IntermediateField.adjoin (ZMod 2) {θ 1 4}
  have h1 : θ 1 4∈K:=IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  refine ⟨K,1,le_rfl,fun z _ => z.property,?_,Acts.id h1,one_pow _⟩
  intro i hi a
  obtain rfl:i=0:=by omega
  rw [pow_zero,mul_one,H.period (a:=3*a) (b:=-a) (by
    change (3*a)%4=(-a)%4
    omega),H.neg]
  apply Acts.id
  have h : θ a 4 = θ (a%4) 4:=H.period (by
    change a % 4=(a%4)%4
    omega)
  rw [h]
  rcases (show a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 by omega) with h|h|h|h
  · rw [h,show (0:ℤ)=2*0 by rfl,show (4:ℕ)=2*2 by rfl,H.double,H.zero_two,one_pow]
    exact one_mem K
  · rwa [h]
  · rw [h,show (2:ℤ)=2*1 by rfl,show (4:ℕ)=2*2 by rfl,H.double,H.one_two,zero_pow (by decide : 4≠0)]
    exact zero_mem K
  · rwa [h,H.period (a:=3) (b:= -1) (by decide),H.neg]
lemma step {n:ℕ} (hout : θ 1 8 ∉ IntermediateField.adjoin (ZMod 2) {θ 1 4})
    (ih:TowerAt θ n):TowerAt θ (n+1):=by
  obtain ⟨K,σ,hK,hfix,hold,hD,ho⟩:=ih
  let m:ℕ:=4*2^n
  have hm : 0 < m:=by unfold m; positivity
  have h4 : 4 ∣ m:=dvd_mul_right _ _
  have hp:∃ r:ℕ,m=2^r:=⟨2+n,by rw [pow_add]; rfl⟩
  have hs:∀ a,Acts K σ (θ a m) (θ (3*a) m):=hold n le_rfl
  have hq:=(hD.pow (m^2/2)).mul ((hs (1+(m:ℤ)/2)).pow 2)
  rw [H.period (a:=3*(1+(m:ℤ)/2)) (b:=3+(m:ℤ)/2) (by
    rw [Int.modEq_iff_dvd]
    exact ⟨-1,by omega⟩)] at hq
  have hx:=H.outside hm h4 hp (n:=n) rfl hs ho hq (by
    intro hn hz
    rw [hn,pow_zero,pow_one] at ho
    exact hout (hfix ⟨_,hz⟩ (by rw [ho]; rfl)))
  have hy : θ 3 (2*m) ∉ K:=by
    intro hh
    apply hx
    obtain ⟨c,d,he⟩:=H.linear_mem hm h4 3 1 (by decide) (by decide) (fun a => (hs a).mem)
    rw [he]
    exact add_mem c.property (mul_mem d.property hh)
  have hxy:=H.linear_mem hm h4 1 3 (by decide) (by decide) (fun a => (hs a).mem)
  have ha:=hs 1
  rw [mul_one] at ha
  obtain ⟨L,τ,hKL,hτ,hβ,hdec⟩:=quadLift K σ ⟨_,ha.mem⟩ ⟨_,hq.mem⟩ _ _ hx hy
    (H.quad hm h4 hp 1 (by decide)) (by
      rw [ha.choose_spec,hq.choose_spec]
      exact H.quad hm h4 hp 3 (by decide)) hxy
  have hs':=H.image hm h4 (u:=3) (by decide) (fun a => (hs a).extend hτ) hβ
  have hj:=H.jump (n:=n) rfl 3 rfl hs'
  have he (z:K):Acts L (τ^(2^n)) z z:=by
    have hh:=Acts.iter hτ (2^n) z
    rwa [ho,AlgEquiv.one_apply] at hh
  have hb:Acts L (τ^(2^(n+1))) (θ 1 (2*m)) (θ 1 (2*m)):=by
    have h1:Acts L (τ^(2^n)) (θ 1 m) (θ 1 m):=he ⟨_,ha.mem⟩
    have hh:=h1.add hj
    have hx' : θ 1 m + θ 1 (2*m) = θ (1+m) (2*m):=by
      rw [← H.split 1 m hm,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
    have hy' : θ 1 m + θ (1+m) (2*m) = θ 1 (2*m):=by
      rw [← H.split 1 m hm,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    change Acts L (τ^(2^n)) (θ 1 m + θ 1 (2*m)) (θ 1 m + θ (1+m) (2*m)) at hh
    rw [hx',hy'] at hh
    rw [pow_succ,pow_mul,sq]
    exact hj.comp hh
  have ne : θ 1 (2*m)≠θ (1+m) (2*m):=by
    intro h
    have hz:=H.split 1 m hm
    rw [h,CharTwo.add_self_eq_zero] at hz
    exact H.odd_ne 1 m rfl h4 hz.symm
  refine ⟨L,τ,hK.trans hKL,?_,?_,hD.extend hτ,?_⟩
  · intro z hz
    obtain ⟨c,d,hcd⟩:=hdec z
    have eq:=(he c).add ((he d).mul hj)
    have ht:Acts L τ (z:E) z:=⟨z.property,congrArg Subtype.val hz⟩
    have hw:=ht.fixed (2^n)
    rw [hcd] at hw
    have hd:=add_left_cancel (hw.unique eq)
    have dz:(d:E)=0:=by
      by_contra hd0
      exact ne (mul_left_cancel₀ hd0 hd)
    rw [dz,zero_mul,add_zero] at hcd
    rw [hcd] at ht ⊢
    exact hfix c (Subtype.ext ((hτ c).unique ht))
  · intro i hi a
    rcases Nat.eq_or_lt_of_le hi with hh|hh
    · rw [hh,pow_succ,show 4*(2^n*2)=2*m by unfold m; ring]
      exact hs' a
    · exact (hold i (by omega) a).extend hτ
  · ext z
    obtain ⟨c,d,hcd⟩:=hdec z
    have hi (v:K):Acts L (τ^(2^(n+1))) v v:=by
      rw [pow_succ,pow_mul,sq]
      exact (he v).comp (he v)
    have h:=(hi c).add ((hi d).mul hb)
    rw [← hcd] at h
    exact h.choose_spec
end ThetaRules
theorem tower [CharP E 2] (θ:ℤ → ℕ → E) (H:ThetaRules θ)
    (hout : θ 1 8 ∉ IntermediateField.adjoin (ZMod 2) {θ 1 4}) (n:ℕ) :
    TowerAt θ n:=by
  induction n with
  | zero => exact H.tower_base
  | succ n ih => exact H.step hout ih
end A192718
open Finset PowerSeries
namespace A192718
noncomputable def theta (a:ℤ) (m:ℕ):PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => (((Finset.Icc (-(n:ℤ)) n).filter fun x =>
    x ≡ a [ZMOD (m:ℤ)] ∧ x^2=(n:ℤ)).card:ZMod 2)
lemma theta_coeff (a:ℤ) (m n:ℕ) :
    coeff n (theta a m)=(((Finset.Icc (-(n:ℤ)) n).filter fun x =>
      x ≡ a [ZMOD (m:ℤ)] ∧ x^2=(n:ℤ)).card:ZMod 2) :=
  coeff_mk n _
end A192718
namespace A192718
open Finset PowerSeries
lemma theta_period {a b:ℤ} {m:ℕ} (h:a ≡ b [ZMOD (m:ℤ)]) :
    theta a m=theta b m:=by
  ext n
  rw [theta_coeff,theta_coeff]
  have e:∀ x:ℤ,(x ≡ a [ZMOD (m:ℤ)]) ↔ (x ≡ b [ZMOD (m:ℤ)]) :=
    fun _ => ⟨fun hx => hx.trans h,fun hx => hx.trans h.symm⟩
  simp only [e]
lemma theta_neg (a:ℤ) (m:ℕ):theta (-a) m=theta a m:=by
  ext n
  rw [theta_coeff,theta_coeff]
  congr 1
  refine card_bij' (fun x _ => -x) (fun x _ => -x) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx,hc,hs⟩:=mem_filter.mp hx
    exact mem_filter.mpr ⟨by rw [mem_Icc] at hx ⊢; omega,by simpa using hc.neg,by simpa using hs⟩
  · intro x hx
    obtain ⟨hx,hc,hs⟩:=mem_filter.mp hx
    exact mem_filter.mpr ⟨by rw [mem_Icc] at hx ⊢; omega,hc.neg,by simpa using hs⟩
  · intro x _; exact neg_neg x
  · intro x _; exact neg_neg x
private lemma tb_interval {x:ℤ} {n:ℕ} (hs:x^2=(n:ℤ)) :
    x∈Finset.Icc (-(n:ℤ)) (n:ℤ):=by
  rw [mem_Icc]
  rcases lt_trichotomy x 0 with h|h|h
  · have hh:x≤-1:=by omega
    constructor <;> nlinarith
  · subst x; omega
  · have hh : 1≤ x:=by omega
    constructor <;> nlinarith
lemma theta_odd_coeff (a:ℤ) (m n:ℕ) (ha:a%2=1) (hm : 4 ∣ m) :
    coeff n (theta a m)≠0 ↔ ∃ x:ℤ,x ≡ a [ZMOD (m:ℤ)] ∧ x^2=(n:ℤ):=by
  rw [theta_coeff]
  constructor
  · intro hn
    by_contra h
    have e:((Finset.Icc (-(n:ℤ)) n).filter fun x =>
        x ≡ a [ZMOD (m:ℤ)] ∧ x^2=(n:ℤ)) = ∅:=by
      apply eq_empty_of_forall_notMem
      exact fun x hx => h ⟨x,(mem_filter.mp hx).2⟩
    simp [e] at hn
  · rintro ⟨x,hx,hs⟩
    have e:((Finset.Icc (-(n:ℤ)) n).filter fun y =>
        y ≡ a [ZMOD (m:ℤ)] ∧ y^2=(n:ℤ)) = {x}:=by
      ext y
      rw [mem_singleton,mem_filter]
      refine ⟨?_,fun eq => eq.symm ▸ ⟨tb_interval hs,hx,hs⟩⟩
      rintro ⟨_,hy,hy'⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hy'.trans hs.symm) with h|h
      · exact h
      have hd:(4:ℤ) ∣ (m:ℤ):=by exact_mod_cast hm
      have hy4:=hy.of_dvd hd
      have hx4:=hx.of_dvd hd
      unfold Int.ModEq at hy4 hx4
      omega
    simp [e]
lemma theta_odd_ne (a:ℤ) (m:ℕ) (ha:a%2=1) (hm : 4 ∣ m):theta a m≠0:=by
  have nz:=(theta_odd_coeff a m (a^2).toNat ha hm).2
    ⟨a,Int.ModEq.rfl,(Int.toNat_of_nonneg (sq_nonneg a)).symm⟩
  intro e
  simp [e] at nz
private lemma tb_even_coeff (a:ℤ) (n:ℕ) (hn:n≠0) :
    coeff n (theta a 2)=0:=by
  rw [theta_coeff]
  let S:=(Finset.Icc (-(n:ℤ)) n).filter fun x =>
    x ≡ a [ZMOD ((2:ℕ):ℤ)] ∧ x^2=(n:ℤ)
  change (S.card:ZMod 2)=0
  by_cases h:S.Nonempty
  · obtain ⟨x,hx⟩:=h
    obtain ⟨_,hc,hs⟩:=mem_filter.mp hx
    have hneg : -x∈S:=by
      have hs':(-x)^2=(n:ℤ):=by simpa using hs
      refine mem_filter.mpr ⟨tb_interval hs',?_,hs'⟩
      apply Int.ModEq.trans _ hc
      change -x%2=x%2
      omega
    have e:S = {x,-x}:=by
      ext y
      rw [mem_insert,mem_singleton]
      refine ⟨fun hy => sq_eq_sq_iff_eq_or_eq_neg.mp ((mem_filter.mp hy).2.2.trans hs.symm),?_⟩
      rintro (rfl|rfl) <;> assumption
    have ne:x≠-x:=by
      intro he
      have hx0:x=0:=by omega
      simp [hx0] at hs; omega
    rw [e,card_pair ne]
    exact (by decide:((2:ℕ):ZMod 2)=0)
  · simp [not_nonempty_iff_eq_empty.mp h]
lemma theta_zero_two:theta 0 2=1:=by
  ext n
  rw [coeff_one]
  by_cases hn:n=0
  · subst n
    rw [theta_coeff]
    simp [Finset.filter_singleton,Int.ModEq]
  · rw [if_neg hn,tb_even_coeff _ _ hn]
lemma theta_one_two:theta 1 2=0:=by
  ext n
  rw [map_zero]
  by_cases hn:n=0
  · subst n
    rw [theta_coeff]
    simp [Finset.filter_singleton,Int.ModEq]
  · exact tb_even_coeff _ _ hn
end A192718
namespace A192718
open Finset PowerSeries
private lemma tb_half {a x:ℤ} {m:ℕ}
    (h:x ≡ 2*a [ZMOD ((2*m:ℕ):ℤ)]) :
    ∃ y:ℤ,x=2*y ∧ y ≡ a [ZMOD (m:ℤ)]:=by
  push_cast at h
  have hr:=h.of_dvd (dvd_mul_right (2:ℤ) (m:ℤ))
  unfold Int.ModEq at hr
  have e:x=2*(x/2):=by omega
  rw [e] at h
  exact ⟨x/2,e,Int.ModEq.mul_left_cancel' (by decide:(2:ℤ)≠0) h⟩
lemma theta_double (a:ℤ) (m:ℕ):theta (2*a) (2*m)=theta a m ^ 4:=by
  have e:theta a m ^ 4=Multipartition.dilate 4 (theta a m):=Multipartition.frobenius_iterate _ 2
  rw [e]
  ext n
  rw [Multipartition.coeff_dilate]
  by_cases hd : 4 ∣ n
  · obtain ⟨k,rfl⟩:=hd
    rw [if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (by decide : 0 < 4),
      theta_coeff,theta_coeff]
    symm
    congr 1
    refine card_bij (fun x _ => 2*x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨_,hc,hs⟩:=mem_filter.mp hx
      have hsq:(2*x)^2=((4*k:ℕ):ℤ):=by push_cast; nlinarith
      exact mem_filter.mpr ⟨tb_interval hsq,by push_cast; exact hc.mul_left',hsq⟩
    · intro _ _ _ _ h
      omega
    · intro x hx
      obtain ⟨_,hc,hs⟩:=mem_filter.mp hx
      obtain ⟨y,rfl,hy⟩:=tb_half hc
      push_cast at hs
      have hsq:y^2=(k:ℤ):=by nlinarith
      exact ⟨y,mem_filter.mpr ⟨tb_interval hsq,hy,hsq⟩,rfl⟩
  · rw [if_neg hd,theta_coeff]
    have he:((Finset.Icc (-(n:ℤ)) n).filter fun x =>
        x ≡ 2*a [ZMOD ((2*m:ℕ):ℤ)] ∧ x^2=(n:ℤ)) = ∅:=by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨_,hc,hs⟩:=mem_filter.mp hx
      obtain ⟨y,rfl,_⟩:=tb_half hc
      have hsq:(n:ℤ)=4*y^2:=by nlinarith
      omega
    rw [he,card_empty,Nat.cast_zero]
end A192718
namespace A192718
open Multipartition PowerSeries
lemma oddSquares_coeff_iff (n:ℕ) :
    coeff n oddSquares≠0 ↔ ∃ x:ℤ,x%2=1 ∧ x^2=(n:ℤ):=by
  rw [oddSquares,coeff_mk]
  have eq:n%2=1 ∧ n.sqrt^2=n ↔ ∃ x:ℤ,x%2=1 ∧ x^2=(n:ℤ):=by
    constructor
    · rintro ⟨hn,hs⟩
      have hr:n.sqrt%2=1:=by
        have he:=congrArg (fun k:ℕ => k%2) hs
        change n.sqrt ^ 2 % 2=n%2 at he
        rw [sq,Nat.mul_mod,hn] at he
        by_contra h
        rw [show n.sqrt%2=0 by omega] at he
        contradiction
      exact ⟨n.sqrt,by omega,by exact_mod_cast hs⟩
    · rintro ⟨x,hx,hs⟩
      have hsq:x.natAbs^2=n:=by
        apply Int.natCast_inj.mp
        rw [Nat.cast_pow,Int.natAbs_sq,hs]
      have hpar:(n:ℤ)%2=1:=by rw [← hs,sq,Int.mul_emod,hx]; decide
      exact ⟨by omega,by rw [← hsq,Nat.sqrt_eq']⟩
  rw [← eq]
  split <;> simp_all
lemma theta_four (a:ℤ) (ha:Odd a):theta a 4=oddSquares:=by
  rw [Int.odd_iff] at ha
  ext n
  have h:coeff n (theta a 4)≠0 ↔ coeff n oddSquares≠0:=by
    rw [theta_odd_coeff _ _ _ ha (by decide),oddSquares_coeff_iff]
    constructor
    · rintro ⟨x,hx,hs⟩
      change x % 4=a % 4 at hx
      exact ⟨x,by omega,hs⟩
    · rintro ⟨x,hx,hs⟩
      by_cases hc:x % 4=a % 4
      · exact ⟨x,hc,hs⟩
      · exact ⟨-x,show -x%4=a%4 by omega,by rw [neg_sq]; exact hs⟩
  exact (show ∀ x y:ZMod 2,(x≠0 ↔ y≠0) → x=y by decide) _ _ h
noncomputable def thetaL (a:ℤ) (m:ℕ):LaurentSeries (ZMod 2) :=
  (theta a m:LaurentSeries (ZMod 2))
lemma thetaL_four (a:ℤ) (ha:Odd a) :
    thetaL a 4=(oddSquares:LaurentSeries (ZMod 2)):=by
  rw [thetaL,theta_four a ha]
lemma binaryJ_mul_thetaL:binaryJ * thetaL 1 4=1:=by
  rw [thetaL_four 1 (by decide),binaryJ_mul_oddSquares]
lemma laurent_char2:CharP (LaurentSeries (ZMod 2)) 2 :=
  charP_of_injective_algebraMap
    (algebraMap (ZMod 2) (LaurentSeries (ZMod 2))).injective 2
end A192718
namespace A192718
open PowerSeries Finset
private noncomputable def tRoots (a:ℤ) (m s n:ℕ) :=
  (Icc (-(n:ℤ)) n).filter fun x => x ≡ a [ZMOD (m:ℤ)] ∧ (s:ℤ)*x^2=n
private lemma sq_bounds (x:ℤ) (n s:ℕ) (hs : 0 < s) (h:(s:ℤ)*x^2≤ n) :
    x∈Icc (-(n:ℤ)) n:=by
  have hs':(1:ℤ)≤ s:=by omega
  have h1:x^2≤ n:=le_trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs' (sq_nonneg x)) h
  rw [mem_Icc]
  rcases le_or_gt x 0 with hx|hx
  · by_cases he:x=0
    · omega
    have:x≤-1:=by omega
    constructor <;> nlinarith
  · have : 1≤ x:=by omega
    constructor <;> nlinarith
private lemma tRoots_iff {x a:ℤ} {m s n:ℕ} (hs : 0 < s) :
    x∈tRoots a m s n ↔ x ≡ a [ZMOD (m:ℤ)] ∧ (s:ℤ)*x^2=n:=by
  rw [tRoots,mem_filter]
  exact ⟨And.right,fun h => ⟨sq_bounds _ _ _ hs h.2.le,h⟩⟩
private lemma tCoeff (a:ℤ) (m s n:ℕ) (hs:∃ r:ℕ,s=2^r) :
    coeff n (theta a m ^ s)=((tRoots a m s n).card:ZMod 2):=by
  have hp : 0 < s:=by obtain ⟨r,rfl⟩:=hs; positivity
  have hex:theta a m ^ s=PowerSeries.expand s hp.ne' (theta a m):=by
    obtain ⟨r,rfl⟩:=hs
    have hf:iterateFrobenius (ZMod 2) 2 r=RingHom.id (ZMod 2):=Subsingleton.elim _ _
    have h:=MvPowerSeries.map_iterateFrobenius_expand 2 (by decide) (theta a m) r
    rw [hf,MvPowerSeries.map_id,RingHom.id_apply] at h
    exact h.symm
  rw [hex,coeff_expand]
  split
  next h =>
    rw [theta_coeff]
    have hn:(s:ℤ)*((n/s:ℕ):ℤ)=n:=by exact_mod_cast Nat.mul_div_cancel' h
    congr 2
    ext x
    rw [tRoots_iff hp,mem_filter]
    constructor
    · exact fun hx => ⟨hx.2.1,by rw [hx.2.2,hn]⟩
    · intro hx
      have e:x^2=((n/s:ℕ):ℤ) :=
        mul_left_cancel₀ (show (s:ℤ)≠0 by omega) (hx.2.trans hn.symm)
      exact ⟨sq_bounds _ _ 1 (by decide) (by simpa using e.le),hx.1,e⟩
  next h =>
    have he:tRoots a m s n = ∅:=by
      apply eq_empty_of_forall_notMem
      intro x hx
      have he:=((tRoots_iff hp).mp hx).2
      exact h (Int.natCast_dvd.mp ⟨x^2,he.symm⟩)
    simp [he]
private noncomputable def tPairs (a b:ℤ) (m l s t n:ℕ) :=
  ((Icc (-(n:ℤ)) n) ×ˢ (Icc (-(n:ℤ)) n)).filter fun p =>
    p.1 ≡ a [ZMOD (m:ℤ)] ∧ p.2 ≡ b [ZMOD (l:ℤ)] ∧ (s:ℤ)*p.1^2+(t:ℤ)*p.2^2=n
private lemma tPairs_iff {p:ℤ × ℤ} {a b:ℤ} {m l s t n:ℕ}
    (hs : 0 < s) (ht : 0 < t) :
    p∈tPairs a b m l s t n ↔
      p.1 ≡ a [ZMOD (m:ℤ)] ∧ p.2 ≡ b [ZMOD (l:ℤ)] ∧ (s:ℤ)*p.1^2+(t:ℤ)*p.2^2=n:=by
  rw [tPairs,mem_filter,mem_product]
  refine ⟨And.right,fun h => ⟨⟨sq_bounds _ _ _ hs ?_,sq_bounds _ _ _ ht ?_⟩,h⟩⟩
  · rw [← h.2.2]
    exact le_add_of_nonneg_right (by positivity)
  · rw [← h.2.2]
    exact le_add_of_nonneg_left (by positivity)
private lemma tConvolution (a b:ℤ) (m l s t n:ℕ)
    (hs:∃ r:ℕ,s=2^r) (ht:∃ r:ℕ,t=2^r) :
    coeff n (theta a m ^ s * theta b l ^ t) =
    ((tPairs a b m l s t n).card:ZMod 2):=by
  have hs' : 0 < s:=by obtain ⟨r,rfl⟩:=hs; positivity
  have ht' : 0 < t:=by obtain ⟨r,rfl⟩:=ht; positivity
  let F:=fun p:ℕ × ℕ => tRoots a m s p.1 ×ˢ tRoots b l t p.2
  have he:((antidiagonal n).sigma F).card=(tPairs a b m l s t n).card:=by
    apply card_bij (fun p _ => p.2)
    · rintro ⟨⟨i,j⟩,⟨x,y⟩⟩ hp
      simp only [F,mem_sigma,HasAntidiagonal.mem_antidiagonal,mem_product,tRoots_iff hs',tRoots_iff ht'] at hp
      rw [tPairs_iff hs' ht']
      exact ⟨hp.2.1.1,hp.2.2.1,by rw [hp.2.1.2,hp.2.2.2,← Int.natCast_add,hp.1]⟩
    · rintro ⟨⟨i,j⟩,z⟩ hp ⟨⟨u,v⟩,w⟩ hq he
      change z=w at he
      subst w
      simp only [F,mem_sigma,HasAntidiagonal.mem_antidiagonal,mem_product,tRoots_iff hs',tRoots_iff ht'] at hp hq
      have hi:i=u:=by omega
      have hj:j=v:=by omega
      subst u v
      rfl
    · intro z hz
      rw [tPairs_iff hs' ht'] at hz
      let i:=(s:ℤ) * z.1^2
      let j:=(t:ℤ) * z.2^2
      have hi : 0≤ i:=by unfold i; positivity
      have hj : 0≤ j:=by unfold j; positivity
      have he:i+j=n:=hz.2.2
      refine ⟨⟨(i.toNat,j.toNat),z⟩,?_,rfl⟩
      simp only [F,mem_sigma,HasAntidiagonal.mem_antidiagonal,mem_product,tRoots_iff hs',tRoots_iff ht']
      exact ⟨by omega,⟨hz.1,(Int.toNat_of_nonneg hi).symm⟩,hz.2.1,(Int.toNat_of_nonneg hj).symm⟩
  rw [coeff_mul,← he,card_sigma,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [tCoeff _ _ _ _ hs,tCoeff _ _ _ _ ht]
  simp [F]
private lemma tm_repr {x a m:ℤ} :
    x ≡ a [ZMOD m] ↔ ∃ i:ℤ,x=a+m*i:=by
  rw [show x ≡ a [ZMOD m] ↔ a ≡ x [ZMOD m] from ⟨Int.ModEq.symm,Int.ModEq.symm⟩,Int.modEq_iff_dvd]
  exact ⟨fun ⟨i,hi⟩ => ⟨i,by omega⟩,fun ⟨i,hi⟩ => ⟨i,by omega⟩⟩
private lemma tm_split {x a m:ℤ} :
    x ≡ a [ZMOD m] ↔ x ≡ a [ZMOD 2*m] ∨ x ≡ a+m [ZMOD 2*m]:=by
  simp only [tm_repr]
  constructor
  · rintro ⟨i,rfl⟩
    by_cases h:i % 2=0
    · exact Or.inl ⟨i/2,by have eq:i=2*(i/2):=(by omega); linear_combination m * eq⟩
    · exact Or.inr ⟨i/2,by have eq:i=1+2*(i/2):=(by omega); linear_combination m * eq⟩
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact ⟨2*i,by ring⟩
    · exact ⟨2*i+1,by ring⟩
private lemma tm_incompat {x a m:ℤ} (hm : 0 < m)
    (hx:x ≡ a [ZMOD 2*m]) (hy:x ≡ a+m [ZMOD 2*m]):False:=by
  obtain ⟨i,hi⟩:=tm_repr.mp hx
  obtain ⟨j,hj⟩:=tm_repr.mp hy
  have e:m*(2*i)=m*(1+2*j):=by linear_combination hj-hi
  have:=mul_left_cancel₀ hm.ne' e
  omega
lemma theta_split (a:ℤ) (m:ℕ) (hm : 0 < m) :
    theta a (2*m) + theta (a+m) (2*m)=theta a m:=by
  ext n
  rw [map_add,theta_coeff,theta_coeff,theta_coeff,← Nat.cast_add]
  push_cast
  rw [← Nat.cast_add,← card_union_of_disjoint]
  · congr 2
    ext x
    simp only [mem_union,mem_filter]
    rw [tm_split (m:=(m:ℤ))]
    tauto
  · rw [disjoint_left]
    exact fun _ hx hy => tm_incompat (by omega : 0 < (m:ℤ))
      (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1
private lemma tm_rotate {a b u v m:ℤ} (ha:Odd a) (hb:Odd b)
    (hu:u ≡ (a+b)/2 [ZMOD m]) (hv:v ≡ (a-b)/2 [ZMOD m]) :
    (u+v ≡ a [ZMOD 2*m] ∧ u-v ≡ b [ZMOD 2*m]) ∨
    (u+v ≡ a+m [ZMOD 2*m] ∧ u-v ≡ b+m [ZMOD 2*m]):=by
  obtain ⟨i,hi⟩:=tm_repr.mp hu
  obtain ⟨j,hj⟩:=tm_repr.mp hv
  obtain ⟨s,hs⟩:=ha
  obtain ⟨t,ht⟩:=hb
  have hx:u+v=a+m*(i+j):=by
    rw [hi,hj,show (a+b)/2=s+t+1 by omega,show (a-b)/2=s-t by omega,hs]; ring
  have hy:u-v=b+m*(i-j):=by
    rw [hi,hj,show (a+b)/2=s+t+1 by omega,show (a-b)/2=s-t by omega,ht]; ring
  simp only [tm_repr]
  by_cases h:(i+j)%2=0
  · exact Or.inl ⟨⟨(i+j)/2,by have eq:i+j=2*((i+j)/2):=(by omega); linear_combination hx+m*eq⟩,
      ⟨(i-j)/2,by have eq:i-j=2*((i-j)/2):=(by omega); linear_combination hy+m*eq⟩⟩
  · exact Or.inr ⟨⟨(i+j)/2,by have eq:i+j=1+2*((i+j)/2):=(by omega); linear_combination hx+m*eq⟩,
      ⟨(i-j)/2,by have eq:i-j=1+2*((i-j)/2):=(by omega); linear_combination hy+m*eq⟩⟩
private lemma tm_unrotate {a b x y m:ℤ} (ha:Odd a) (hb:Odd b)
    (h:(x ≡ a [ZMOD 2*m] ∧ y ≡ b [ZMOD 2*m]) ∨
      (x ≡ a+m [ZMOD 2*m] ∧ y ≡ b+m [ZMOD 2*m])) :
    ∃ u v:ℤ,u ≡ (a+b)/2 [ZMOD m] ∧ v ≡ (a-b)/2 [ZMOD m] ∧ u+v=x ∧ u-v=y:=by
  obtain ⟨s,hs⟩:=ha
  obtain ⟨t,ht⟩:=hb
  simp only [tm_repr] at h ⊢
  rw [show (a+b)/2=s+t+1 by omega,show (a-b)/2=s-t by omega]
  rcases h with ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩|⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
  · exact ⟨_,_,⟨i+j,rfl⟩,⟨i-j,rfl⟩,by rw [hs]; ring,by rw [ht]; ring⟩
  · exact ⟨_,_,⟨i+j+1,rfl⟩,⟨i-j,rfl⟩,by rw [hs]; ring,by rw [ht]; ring⟩
private lemma tSimple (a b:ℤ) (m n:ℕ) :
    coeff n (theta a m * theta b m)=((tPairs a b m m 1 1 n).card:ZMod 2):=by
  simpa only [pow_one] using tConvolution a b m m 1 1 n ⟨0,rfl⟩ ⟨0,rfl⟩
theorem theta_cross (a b:ℤ) (m:ℕ) (hm : 0 < m) (ha:Odd a) (hb:Odd b) :
    theta a (2*m) * theta b (2*m) + theta (a+m) (2*m) * theta (b+m) (2*m) =
    theta ((a+b)/2) m ^ 2 * theta ((a-b)/2) m ^ 2:=by
  ext n
  rw [map_add,tSimple,tSimple,tConvolution _ _ _ _ 2 2 n ⟨1,rfl⟩ ⟨1,rfl⟩,← Nat.cast_add,
    ← card_union_of_disjoint]
  · congr 1
    symm
    apply card_bij (fun z _ => (z.1 + z.2,z.1 - z.2))
    · rintro ⟨u,v⟩ huv
      simp only [tPairs_iff (by decide : 0 < 2) (by decide : 0 < 2),Nat.cast_ofNat] at huv
      simp only [mem_union,tPairs_iff (by decide : 0 < 1) (by decide : 0 < 1),
        Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,one_mul]
      have he:(u+v)^2+(u-v)^2=(n:ℤ):=by linear_combination huv.2.2
      rcases tm_rotate ha hb huv.1 huv.2.1 with h|h
      · exact Or.inl ⟨h.1,h.2,he⟩
      · exact Or.inr ⟨h.1,h.2,he⟩
    · rintro ⟨u,v⟩ _ ⟨u',v'⟩ _ he
      simp only [Prod.mk.injEq] at he ⊢
      omega
    · rintro ⟨x,y⟩ hxy
      simp only [mem_union,tPairs_iff (by decide : 0 < 1) (by decide : 0 < 1),
        Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,one_mul] at hxy
      have hc:(x ≡ a [ZMOD 2*(m:ℤ)] ∧ y ≡ b [ZMOD 2*(m:ℤ)]) ∨
          (x ≡ a+m [ZMOD 2*(m:ℤ)] ∧ y ≡ b+m [ZMOD 2*(m:ℤ)]):=by
        exact hxy.imp (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩)
      have he:x^2+y^2=(n:ℤ):=hxy.elim (fun h => h.2.2) (fun h => h.2.2)
      obtain ⟨u,v,hu,hv,rfl,rfl⟩:=tm_unrotate ha hb hc
      refine ⟨(u,v),?_,rfl⟩
      simp only [tPairs_iff (by decide : 0 < 2) (by decide : 0 < 2),Nat.cast_ofNat]
      exact ⟨hu,hv,by linear_combination he⟩
  · rw [disjoint_left]
    intro z hz hz'
    simp only [tPairs_iff (by decide : 0 < 1) (by decide : 0 < 1),
      Nat.cast_mul,Nat.cast_ofNat] at hz hz'
    exact tm_incompat (by omega : 0 < (m:ℤ)) hz.1 hz'.1
private def tm_map (a m:ℤ) (z:ℤ × ℤ):ℤ × ℤ :=
  let u:=z.2
  let v:=(m/2)*z.1
  if u+v ≡ a [ZMOD 2*m] then (u+v,u-v) else (u-v,u+v)
private lemma tm_map_inj {a m w u r y:ℤ} (hm : 0 < m / 2)
    (hw:w ≡ 1 [ZMOD 4]) (hr:r ≡ 1 [ZMOD 4])
    (h:tm_map a m (w,u)=tm_map a m (r,y)):(w,u)=(r,y):=by
  have hx:u=y ∧ (m/2*w=m/2*r ∨ m/2*w= -(m/2*r)):=by
    simp only [tm_map] at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
  have he:w=r ∨ w = -r:=hx.2.imp
    (fun e => mul_left_cancel₀ hm.ne' e)
    (fun e => mul_left_cancel₀ hm.ne' (e.trans (mul_neg _ _).symm))
  change w%4=1%4 at hw
  change r%4=1%4 at hr
  exact Prod.ext (show w=r by omega) hx.1
private lemma tm_orient {a m u w:ℤ} (hm : 0 < m) (he : 2*(m/2)=m) (ha:Odd a)
    (hw:w ≡ 1 [ZMOD 4]) (hu:u ≡ a+m/2 [ZMOD m]) :
    let z:=tm_map a m (w,u)
    z.1 ≡ a [ZMOD 2*m] ∧ z.2 ≡ a+m [ZMOD 2*m] ∧
      z.1^2+z.2^2=2*(m/2)^2*w^2+2*u^2:=by
  have hb:Odd (a+m):=by obtain ⟨r,hr⟩:=ha; exact ⟨r+m/2,by omega⟩
  have huo:u ≡ (a+(a+m))/2 [ZMOD m]:=by rwa [show (a+(a+m))/2=a+m/2 by omega]
  have hv:m/2*w ≡ (a-(a+m))/2 [ZMOD m]:=by
    obtain ⟨i,rfl⟩:=tm_repr.mp hw
    rw [show (a-(a+m))/2 = -(m/2) by omega]
    apply tm_repr.mpr
    exact ⟨1+2*i,by linear_combination (1+2*i) * he⟩
  have h:=tm_rotate ha hb huo hv
  simp only [tm_map]
  split
  next hp =>
    rcases h with g|g
    · exact ⟨g.1,g.2,by ring⟩
    · exact False.elim (tm_incompat hm hp g.1)
  next hp =>
    obtain ⟨gx,gy⟩:=h.resolve_left (fun g => hp g.1)
    rw [show a+m+m=a+2*m by ring] at gy
    have gy':u-m/2*w ≡ a [ZMOD 2*m]:=by
      obtain ⟨i,hi⟩:=tm_repr.mp gy
      exact tm_repr.mpr ⟨i+1,by rw [hi]; ring⟩
    exact ⟨gy',gx,by ring⟩
private lemma tm_inverse {a m x y:ℤ} (hm : 0 < m) (he : 2*(m/2)=m) (ha:Odd a)
    (hx:x ≡ a [ZMOD 2*m]) (hy:y ≡ a+m [ZMOD 2*m]) :
    ∃ w u:ℤ,w ≡ 1 [ZMOD 4] ∧ u ≡ a+m/2 [ZMOD m] ∧ tm_map a m (w,u)=(x,y):=by
  have hb:Odd (a+m):=by obtain ⟨r,hr⟩:=ha; exact ⟨r+m/2,by omega⟩
  obtain ⟨u,v,hu,hv,rfl,rfl⟩:=tm_unrotate ha hb (Or.inl ⟨hx,hy⟩)
  rw [show (a+(a+m))/2=a+m/2 by omega] at hu
  rw [show (a-(a+m))/2 = -(m/2) by omega] at hv
  obtain ⟨j,hj⟩:=tm_repr.mp hv
  have hv':m/2*(2*j-1)=v:=by linear_combination j*he - hj
  by_cases ht:(2*j-1)%4=1
  · refine ⟨2*j-1,u,ht,hu,?_⟩
    simp only [tm_map,hv',if_pos hx]
  · have hw : -(2*j-1) ≡ 1 [ZMOD 4]:=by change -(2*j-1)%4=1%4; omega
    refine ⟨-(2*j-1),u,hw,hu,?_⟩
    have hn:¬ u-v ≡ a [ZMOD 2*m]:=fun h => tm_incompat hm h hy
    simp only [tm_map,mul_neg,hv',← sub_eq_add_neg,sub_neg_eq_add,if_neg hn]
theorem theta_pair (a:ℤ) (m:ℕ) (hm : 4 ∣ m) (hpow:∃ r:ℕ,m=2^r) (ha:Odd a) :
    theta a (2*m) * theta (a+m) (2*m)=theta 1 4 ^ (m^2/2) * theta (a+(m:ℤ)/2) m ^ 2:=by
  have hm0 : 0 < m:=by obtain ⟨r,rfl⟩:=hpow; positivity
  have he : 2*((m:ℤ)/2)=m:=by omega
  have hs:∃ r:ℕ,m^2/2=2^r:=by
    obtain ⟨r,hr⟩:=hpow
    cases r with
    | zero => simp at hr; omega
    | succ r =>
      refine ⟨2*r+1,?_⟩
      rw [hr,← pow_mul,show (r+1)*2=2*r+1+1 by omega,pow_succ,Nat.mul_div_cancel _ (by decide)]
  have hs0 : 0 < m^2/2:=by obtain ⟨r,er⟩:=hs; rw [er]; positivity
  have hq:((m^2/2:ℕ):ℤ)=2*((m:ℤ)/2)^2:=by
    have hd : 2 ∣ m^2:=dvd_pow (by omega : 2 ∣ m) (by decide : 2≠0)
    have hc : 2*((m^2/2:ℕ):ℤ)=(m:ℤ)^2:=by exact_mod_cast Nat.mul_div_cancel' hd
    have hv:=congrArg (fun z:ℤ => z^2) he
    linarith
  ext n
  rw [tSimple,tConvolution _ _ _ _ (m^2/2) 2 n hs ⟨1,rfl⟩]
  congr 1
  symm
  apply card_bij (fun z _ => tm_map a m z)
  · rintro ⟨w,u⟩ hw
    simp only [tPairs_iff hs0 (by decide : 0 < 2),Nat.cast_ofNat,hq] at hw
    simp only [tPairs_iff (by decide : 0 < 1) (by decide : 0 < 1),
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,one_mul]
    obtain ⟨hx,hy,hxy⟩:=tm_orient (by omega : 0 < (m:ℤ)) he ha hw.1 hw.2.1
    exact ⟨hx,hy,hxy.trans hw.2.2⟩
  · rintro ⟨w,u⟩ hw ⟨r,y⟩ hr h
    simp only [tPairs_iff hs0 (by decide : 0 < 2),Nat.cast_ofNat] at hw hr
    exact tm_map_inj (by omega : 0 < (m:ℤ)/2) hw.1 hr.1 h
  · rintro ⟨x,y⟩ hxy
    simp only [tPairs_iff (by decide : 0 < 1) (by decide : 0 < 1),
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,one_mul] at hxy
    obtain ⟨w,u,hw,hu,eq⟩:=tm_inverse (by omega : 0 < (m:ℤ)) he ha hxy.1 hxy.2.1
    refine ⟨(w,u),?_,eq⟩
    simp only [tPairs_iff hs0 (by decide : 0 < 2),Nat.cast_ofNat,hq]
    have hn:=(tm_orient (by omega : 0 < (m:ℤ)) he ha hw hu).2.2
    rw [eq] at hn
    exact ⟨hw,hu,hn.symm.trans hxy.2.2⟩
end A192718
namespace A192718
open Polynomial
variable {L:Type*} [Field L] [Algebra (ZMod 2) L]
theorem artin_no_root (D x:L) (hD:Transcendental (ZMod 2) D)
    (hx:x∈IntermediateField.adjoin (ZMod 2) {D}):x^2+x≠D:=by
  intro h
  have inj:=transcendental_iff_injective.mp hD
  obtain ⟨p,q,rfl⟩:=(IntermediateField.mem_adjoin_simple_iff _ _).mp hx
  have hq:aeval D q≠0:=by
    intro hz
    apply (Polynomial.X_ne_zero (R:=ZMod 2))
    apply inj
    simpa [hz] using h.symm
  have hqn:q≠0:=fun e => hq (by rw [e,map_zero])
  have he:p^2 + p*q=Polynomial.X*q^2:=by
    apply inj
    rw [map_add,map_mul,map_pow,map_mul,map_pow,aeval_X]
    field_simp at h
    rw [mul_comm D]
    simpa only [mul_add,sq] using h
  have he':=congrArg natDegree he
  rw [natDegree_mul X_ne_zero (pow_ne_zero _ hqn),natDegree_X,natDegree_pow] at he'
  have lp:(p*q).natDegree≤ p.natDegree + q.natDegree:=natDegree_mul_le
  by_cases hl:(p*q).natDegree < (p^2).natDegree
  · rw [natDegree_add_eq_left_of_natDegree_lt hl,natDegree_pow] at he'
    omega
  · have hm:=natDegree_add_le (p^2) (p*q)
    rw [he',natDegree_pow] at hm
    rw [natDegree_pow] at hl
    omega
theorem theta8_outside [CharP L 2] (D a b:L) (hD:Transcendental (ZMod 2) D)
    (hadd:a+b=D) (hmul:a*b=D^10):a ∉ IntermediateField.adjoin (ZMod 2) {D}:=by
  intro ha
  have hd:D≠0:=by
    intro hz
    apply (Polynomial.X_ne_zero (R:=ZMod 2))
    apply transcendental_iff_injective.mp hD
    simp [hz]
  let K:=IntermediateField.adjoin (ZMod 2) {D}
  have hmem:D∈K:=IntermediateField.mem_adjoin_simple_self _ _
  let x:=a / D
  have hrec:x^2+x=D^8:=by
    unfold x
    field_simp
    calc a*(a+D)=a^2 + a^2 + a*b:=by rw [← hadd]; ring
         _=D^10:=by rw [CharTwo.add_self_eq_zero,zero_add,hmul]
  apply artin_no_root D (x + D^(4:ℕ) + D^(2:ℕ) + D) hD
    (K.add_mem (K.add_mem (K.add_mem (K.div_mem ha hmem) (K.toSubalgebra.pow_mem hmem 4))
      (K.toSubalgebra.pow_mem hmem 2)) hmem)
  have step (z y:L) (hz:z^2 + z=y^2):(z+y)^2 + (z+y)=y:=by
    rw [CharTwo.add_sq,add_add_add_comm,hz,← add_assoc,
      CharTwo.add_self_eq_zero,zero_add]
  have h4:=step x (D^4) (hrec.trans (pow_mul D 4 2))
  have h2:=step _ (D^2) (h4.trans (pow_mul D 2 2))
  exact step _ D h2
end A192718
namespace A192718
open Finset PowerSeries
private lemma concrete_pole_coeff (J:LaurentSeries (ZMod 2)) (hJ:J.order = -1)
    (P:Polynomial (ZMod 2)) (hp:P≠0) :
    (Polynomial.eval₂ (algebraMap _ _) J P).coeff (-(P.natDegree:ℤ))≠0:=by
  have hj:J≠0:=by
    intro he
    simp [he] at hJ
  have hpow (n:ℕ):(J^n).order = -(n:ℤ):=by
    rw [HahnSeries.order_pow,hJ,nsmul_eq_mul,mul_neg_one]
  have bin:∀ a:ZMod 2,a=0 ∨ a=1:=by decide
  have hm:P.coeff P.natDegree=1 :=
    (bin _).resolve_left (show P.coeff P.natDegree≠0 from Polynomial.leadingCoeff_ne_zero.mpr hp)
  rw [Polynomial.eval₂_eq_sum_range,HahnSeries.coeff_sum,sum_eq_single P.natDegree]
  · rw [hm,map_one,one_mul,← hpow P.natDegree,← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr (pow_ne_zero _ hj)
  · intro i hi hne
    have hlt:=mem_range.mp hi
    rcases bin (P.coeff i) with h|h
    · simp [h]
    · rw [h,map_one,one_mul]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hpow]; omega)
  · simp
theorem order_transcendental (J:LaurentSeries (ZMod 2)) (hJ:J.order = -1) :
    Transcendental (ZMod 2) J:=by
  rintro ⟨P,hp,h⟩
  rw [Polynomial.aeval_def] at h
  apply concrete_pole_coeff J hJ P hp
  rw [h]
  rfl
theorem thetaL_transcendental :
    Transcendental (ZMod 2) (thetaL 1 4):=by
  intro h
  apply order_transcendental binaryJ binaryJ_order
  rw [eq_inv_of_mul_eq_one_left binaryJ_mul_thetaL]
  exact h.inv
theorem thetaL_rules:ThetaRules thetaL:=by
  constructor
  · intro a b m h
    rw [thetaL,thetaL,theta_period h]
  · intro a m
    rw [thetaL,thetaL,theta_neg]
  · intro a m
    rw [thetaL,thetaL,theta_double,PowerSeries.coe_pow]
  · rw [thetaL,theta_zero_two,PowerSeries.coe_one]
  · rw [thetaL,theta_one_two,PowerSeries.coe_zero]
  · intro a m ha hm he
    apply theta_odd_ne a m ha hm
    apply HahnSeries.ofPowerSeries_injective (Γ:=ℤ)
    rw [map_zero]
    exact he
  · intro a m hm
    simp only [thetaL,← PowerSeries.coe_add,theta_split a m hm]
  · intro a m hm hp ha
    simp only [thetaL,← PowerSeries.coe_pow,← PowerSeries.coe_mul,
      theta_pair a m hm hp ha]
  · intro a b m hm ha hb
    simp only [thetaL,← PowerSeries.coe_pow,← PowerSeries.coe_mul,
      ← PowerSeries.coe_add,theta_cross a b m hm ha hb]
theorem thetaL_outside :
    thetaL 1 8 ∉ IntermediateField.adjoin (ZMod 2) {thetaL 1 4}:=by
  let _:CharP (LaurentSeries (ZMod 2)) 2:=laurent_char2
  apply theta8_outside (thetaL 1 4) (thetaL 1 8) (thetaL 5 8) thetaL_transcendental
  · exact thetaL_rules.split 1 4 (by decide)
  · have h:=thetaL_rules.pair 1 4 (by decide) ⟨2,rfl⟩ (by decide)
    change thetaL 1 8 * thetaL 5 8=thetaL 1 4 ^ 8 * thetaL 3 4 ^ 2 at h
    rw [h,thetaL_four 3 (by decide),thetaL_four 1 (by decide),← pow_add]
end A192718
namespace A192718
open Polynomial in
private lemma integral_quadratic {A L:Type*} [CommRing A] [Field L] [Algebra A L]
    {a b x:L} (ha:IsIntegral A a) (hb:IsIntegral A b)
    (hx:x^2 + a*x + b=0):IsIntegral A x:=by
  let a':integralClosure A L:=⟨a,ha⟩
  let b':integralClosure A L:=⟨b,hb⟩
  apply isIntegral_trans (A:=integralClosure A L)
  refine ⟨Polynomial.X^2 + (Polynomial.C a'*Polynomial.X + Polynomial.C b'),monic_X_pow_add ?_,?_⟩
  · apply lt_of_le_of_lt (degree_add_le _ _)
    exact max_lt (lt_of_le_of_lt (degree_C_mul_X_le a') (by norm_num))
      (lt_of_le_of_lt degree_C_le (by norm_num))
  · change Polynomial.aeval x (Polynomial.X^2 + (Polynomial.C a'*Polynomial.X + Polynomial.C b'))=0
    rw [map_add,map_add,map_pow,aeval_X,map_mul,aeval_X,aeval_C,aeval_C,← add_assoc]
    exact hx
private lemma scale_theta {A L:Type*} [CommRing A] [Field L] [Algebra A L]
    {J D a b x:L} (n:ℕ) (h:J*D=1) (hj:IsIntegral A J)
    (ha:IsIntegral A (J^n*a)) (hb:IsIntegral A (J^n*b))
    (hx:x^2 + a*x + D^(2*n)*b^2=0):IsIntegral A (J^(4*n)*x):=by
  apply integral_quadratic ((hj.pow (3*n)).mul ha) ((hj.pow (4*n)).mul (hb.pow 2))
  have he:J^(2*n)*D^(2*n)=1:=by rw [← mul_pow,h,one_pow]
  calc
    _=J^(4*n)*J^(4*n)*(x^2 + a*x) + J^(4*n)*(J^n*b)^2 * 1:=by
      simp only [pow_mul]; ring
    _=J^(8*n)*(x^2+a*x+D^(2*n)*b^2):=by
      rw [← he]
      simp only [pow_mul]; ring
    _=0:=by rw [hx,mul_zero]
theorem theta_integral {k L:Type*} [Field k] [Field L] [Algebra k L]
    (J D:L) (h:J*D=1) (θ:ℤ → ℕ → L)
    (h4:∀ a:ℤ,Odd a → θ a 4=D)
    (hq:∀ m:ℕ,4 ∣ m → (∃ r:ℕ,m=2^r) → ∀ a:ℤ,Odd a →
      (θ a (2*m))^2 + θ a m * θ a (2*m) + D^(m^2/2) * (θ (a+(m:ℤ)/2) m)^2=0)
    (m:ℕ) (hm : 4 ∣ m) (hp:∃ r:ℕ,m=2^r) (a:ℤ) (ha:Odd a) :
    IsIntegral (Algebra.adjoin k {J}) (J^(m^2/4) * θ a m):=by
  have hj:IsIntegral (Algebra.adjoin k {J}) J:=by
    let j:Algebra.adjoin k {J}:=⟨J,Algebra.subset_adjoin (Set.mem_singleton J)⟩
    exact isIntegral_algebraMap (x:=j)
  obtain ⟨r,rfl⟩:=hp
  induction r generalizing a with
  | zero => contradiction
  | succ r ih =>
    by_cases hr:r≤1
    · have hr':r=1:=by
        by_contra hne
        have:r=0:=by omega
        subst r
        contradiction
      subst r
      change IsIntegral _ (J^4 * θ a 4)
      rw [h4 a ha,pow_succ,mul_assoc,h,mul_one]
      exact hj.pow _
    have hd : 4 ∣ 2^r:=pow_dvd_pow 2 (by omega : 2≤ r)
    have he:Even ((↑(2^r:ℕ):ℤ)/2):=by
      refine ⟨↑((2^r:ℕ)/4),?_⟩
      omega
    have hn : 4 ∣ (2^r)^2:=dvd_pow hd (by decide : 2≠0)
    rw [pow_succ' (2:ℕ) r]
    have hjj:=hq (2^r) hd ⟨r,rfl⟩ a ha
    rw [show (2^r)^2/2=2*((2^r)^2/4) by omega] at hjj
    rw [show (2*2^r)^2/4=4*((2^r)^2/4) by rw [mul_pow]; omega]
    apply scale_theta _ h hj _ _ hjj
    · apply ih <;> assumption
    · apply ih <;> first | exact hd | exact ha.add_even he
end A192718
namespace A192718
private lemma odd_sq_dvd {a x m:ℤ} (hm:∃ r:ℕ,m=2^r)
    (h:x^2 ≡ a^2 [ZMOD 2*m]) (hs:(a+x)%4=2):x ≡ a [ZMOD m]:=by
  obtain ⟨r,rfl⟩:=hm
  let d:=(a+x)/2
  have hd:a+x=2*d:=by unfold d; omega
  have hcop:IsCoprime 2 d :=
    ⟨-(d/2),1,by rw [one_mul]; unfold d; omega⟩
  apply Int.modEq_of_dvd
  apply hcop.pow_left.dvd_of_dvd_mul_right
  obtain ⟨k,hk⟩:=h.dvd
  refine ⟨k,mul_left_cancel₀ (show (2:ℤ)≠0 by decide) ?_⟩
  rw [show 2*((a-x)*d)=(a^2-x^2) by rw [show 2*((a-x)*d)=(a-x)*(2*d) by ring,← hd]; ring]
  rw [hk,mul_assoc]
private lemma odd_sq_congr {a x m:ℤ} (ha:a%2=1) (hm : 4 ∣ m)
    (hp:∃ r:ℕ,m=2^r) :
    (x%2=1 ∧ x^2 ≡ a^2 [ZMOD 2*m]) ↔
      (x ≡ a [ZMOD m] ∨ -x ≡ a [ZMOD m]):=by
  constructor
  · rintro ⟨hx,h⟩
    rcases (show (a+x)%4=2 ∨ (a+ -x)%4=2 by omega) with h1|h1
    · exact Or.inl (odd_sq_dvd hp h h1)
    · exact Or.inr (odd_sq_dvd hp (by rwa [neg_sq]) h1)
  · have aux (y:ℤ) (hy:y ≡ a [ZMOD m]):y%2=1 ∧ y^2 ≡ a^2 [ZMOD 2*m]:=by
      have hmod:y%2=a%2:=hy.of_dvd (by omega)
      refine ⟨by omega,Int.modEq_of_dvd ?_⟩
      rw [sq_sub_sq]
      exact mul_dvd_mul (by omega:(2:ℤ) ∣ a+y) hy.dvd
    rintro (h|h)
    · exact aux x h
    · obtain ⟨hx,he⟩:=aux (-x) h
      rw [neg_sq] at he
      exact ⟨by omega,he⟩
open Multipartition in
theorem theta_sections (θ:ℤ → ℕ → PowerSeries (ZMod 2))
    (hθ:∀ (a:ℤ) (m n:ℕ),a%2=1 → 4 ∣ m →
      (PowerSeries.coeff n (θ a m)≠0 ↔ ∃ x:ℤ,x ≡ a [ZMOD (m:ℤ)] ∧ x^2=(n:ℤ)))
    (hD:∀ n:ℕ,PowerSeries.coeff n oddSquares≠0 ↔ ∃ x:ℤ,x%2=1 ∧ x^2=(n:ℤ))
    (B b:ℕ) (hB : 8≤ B) (hpow:∃ j:ℕ,B=2^j) (hb:b<B) :
    let D:=(oddSquares:LaurentSeries (ZMod 2))
    (residuePart B b D=0 ∧ residuePart B (9*b%B) D=0) ∨
      ∃ a:ℤ,Odd a ∧ residuePart B b D=(θ a (B/2):LaurentSeries (ZMod 2)) ∧
        residuePart B (9*b%B) D=(θ (3*a) (B/2):LaurentSeries (ZMod 2)):=by
  let D:=(oddSquares:LaurentSeries (ZMod 2))
  have h8 : 8 ∣ B:=by
    obtain ⟨j,hj⟩:=hpow
    rw [hj]
    have h3 : 3≤ j:=by
      by_contra! h
      have:=Nat.pow_lt_pow_right (by decide : 1 < 2) h
      omega
    exact pow_dvd_pow 2 h3
  have h4 : 4 ∣ B/2:=by omega
  have hhalf:∃ r:ℕ,(↑(B/2:ℕ):ℤ)=2^r:=by
    obtain ⟨j,hj⟩:=hpow
    cases j with
    | zero => simp at hj; omega
    | succ j =>
      rw [hj,pow_succ,Nat.mul_div_cancel _ (by decide : 0<2)]
      exact ⟨j,by push_cast; rfl⟩
  have char (c:ℕ) (hc:c < B) (n:ℕ) :
      (residuePart B c D).coeff (n:ℤ)≠0 ↔
        ∃ x:ℤ,x%2=1 ∧ x^2=(n:ℤ) ∧ x^2 ≡ c [ZMOD (B:ℤ)]:=by
    change (if (n:ℤ)%(B:ℤ)=c then D.coeff (n:ℤ) else 0)≠0 ↔ _
    have eq:(n:ℤ)%(B:ℤ)=c ↔ (n:ℤ) ≡ c [ZMOD (B:ℤ)]:=by
      unfold Int.ModEq
      rw [Int.emod_eq_of_lt (by omega : 0≤(c:ℤ)) (by omega:(c:ℤ)<B)]
    rw [show D.coeff (n:ℤ)=PowerSeries.coeff n oddSquares from LaurentSeries.coeff_coe_powerSeries _ _]
    split_ifs with h
    · have hcq:=eq.mp h
      rw [hD]
      exact ⟨fun ⟨x,hx,he⟩ => ⟨x,hx,he,he.symm ▸ hcq⟩,fun ⟨x,hx,he,_⟩ => ⟨x,hx,he⟩⟩
    · exact ⟨fun he => False.elim (he rfl),fun ⟨x,_,he,hx⟩ => False.elim (h (eq.mpr (he ▸ hx)))⟩
  have neg (c:ℕ) (i:ℤ) (hi:i < 0):(residuePart B c D).coeff i=0:=by
    change (if i%(B:ℤ)=c then (oddSquares:LaurentSeries (ZMod 2)).coeff i else 0)=0
    simp [PowerSeries.coeff_coe,hi]
  have sectionEq (c:ℕ) (hc:c<B) (a:ℤ) (ha:a%2=1)
      (hs:a^2 ≡ c [ZMOD (B:ℤ)]) :
      residuePart B c D=(θ a (B/2):LaurentSeries (ZMod 2)):=by
    ext i
    by_cases hi:i < 0
    · rw [neg c i hi,PowerSeries.coeff_coe,if_pos hi]
    lift i to ℕ using le_of_not_gt hi
    rw [LaurentSeries.coeff_coe_powerSeries]
    have bin:∀ u v:ZMod 2,(u≠0 ↔ v≠0) → u=v:=by decide
    apply bin
    rw [char c hc i,hθ a _ i ha h4]
    have he:(B:ℤ)=2*↑(B/2:ℕ):=by omega
    constructor
    · rintro ⟨x,hx,hn,hc'⟩
      have hxx:=hc'.trans hs.symm
      rw [he] at hxx
      rcases (odd_sq_congr (x:=x) ha (by exact_mod_cast h4) hhalf).mp ⟨hx,hxx⟩ with hh|hh
      · exact ⟨x,hh,hn⟩
      · exact ⟨-x,hh,by rwa [neg_sq]⟩
    · rintro ⟨x,hx,hn⟩
      have hxx:=(odd_sq_congr (x:=x) ha (by exact_mod_cast h4) hhalf).mpr (Or.inl hx)
      rw [← he] at hxx
      exact ⟨x,hxx.1,hn,hxx.2.trans hs⟩
  have nine:(9:ℤ)*b ≡ ↑(9*b%B) [ZMOD (B:ℤ)]:=by
    unfold Int.ModEq
    rw [Int.natCast_mod]
    norm_num
  by_cases hex:∃ a:ℤ,a%2=1 ∧ a^2 ≡ b [ZMOD (B:ℤ)]
  · obtain ⟨a,ha,hs⟩:=hex
    refine Or.inr ⟨a,⟨a/2,by omega⟩,sectionEq b hb a ha hs,
      sectionEq _ (Nat.mod_lt _ (by omega)) _ (by omega) ?_⟩
    rw [mul_pow]
    exact (hs.mul_left 9).trans nine
  left
  have none (c:ℕ) (hc:c<B) (h:¬∃ a:ℤ,a%2=1 ∧ a^2 ≡ c [ZMOD (B:ℤ)]) :
      residuePart B c D=0:=by
    ext i
    rw [HahnSeries.coeff_zero]
    by_cases hi:i < 0
    · exact neg c i hi
    lift i to ℕ using le_of_not_gt hi
    by_contra hne
    obtain ⟨x,hx,_,hh⟩:=(char c hc i).mp hne
    exact h ⟨x,hx,hh⟩
  refine ⟨none b hb hex,none _ (Nat.mod_lt _ (by omega)) ?_⟩
  rintro ⟨x,hx,hs⟩
  have co:Nat.Coprime 3 B:=by
    obtain ⟨j,hj⟩:=hpow
    rw [hj]
    exact Nat.Coprime.pow_right _ (by decide)
  obtain ⟨y,hy⟩:=Int.mod_coprime co
  have hy2:(3*y)%2=1%2:=hy.of_dvd (by omega)
  have hyo:Odd y:=⟨y/2,by omega⟩
  have hxo:Odd x:=⟨x/2,by omega⟩
  refine hex ⟨y*x,Int.odd_iff.mp (hyo.mul hxo),?_⟩
  calc
    (y*x)^2=y^2*x^2:=by ring
    _ ≡ y^2*(9*b) [ZMOD (B:ℤ)]:=(hs.trans nine.symm).mul_left _
    _=((3:ℤ)*y)^2*b:=by ring
    _ ≡ 1^2*b [ZMOD (B:ℤ)]:=(hy.pow 2).mul_right _
    _=b:=by ring
end A192718
namespace A192718
lemma thetaL_integral (rules:ThetaRules thetaL) (m:ℕ) (hm : 4 ∣ m)
    (hp:∃ r:ℕ,m=2^r) (a:ℤ) (ha:Odd a) :
    IsIntegral (Algebra.adjoin (ZMod 2) {binaryJ}) (binaryJ^(m^2/4) * thetaL a m):=by
  let:=laurent_char2
  refine theta_integral binaryJ (thetaL 1 4) binaryJ_mul_thetaL thetaL ?_ ?_ m hm hp a ha
  · intro x hx
    rw [thetaL_four x hx,thetaL_four 1 (by decide)]
  · intro n hn hd x hx
    have hpos : 0 < n:=by obtain ⟨j,rfl⟩:=hd; positivity
    have aux:thetaL x (2*n)^2=thetaL x n * thetaL x (2*n) +
        thetaL 1 4 ^ (n^2/2) * thetaL (x+(n:ℤ)/2) n ^ 2:=by
      rw [← rules.pair x n hn hd hx,← rules.split x n hpos,add_mul,
        mul_comm (thetaL (x+n) (2*n)),add_assoc,CharTwo.add_self_eq_zero,add_zero,sq]
    rw [add_assoc,← aux,CharTwo.add_self_eq_zero]
open Multipartition in
lemma oddSquares_sections (B b:ℕ) (hB : 8≤ B) (hpow:∃ j:ℕ,B=2^j) (hb:b<B) :
    let D:=(oddSquares:LaurentSeries (ZMod 2))
    (residuePart B b D=0 ∧ residuePart B (9*b%B) D=0) ∨
      ∃ a:ℤ,Odd a ∧ residuePart B b D=thetaL a (B/2) ∧
        residuePart B (9*b%B) D=thetaL (3*a) (B/2) :=
  theta_sections theta theta_odd_coeff oddSquares_coeff_iff B b hB hpow hb
end A192718
namespace A192718
open Closure
private lemma dual_base:IntermediateField.adjoin (ZMod 2) {thetaL 1 4} ≤
    IntermediateField.adjoin (ZMod 2) {binaryJ}:=by
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  obtain rfl:=Set.mem_singleton_iff.mp hx
  have h:thetaL 1 4=binaryJ⁻¹:=(inv_eq_of_mul_eq_one_right binaryJ_mul_thetaL).symm
  rw [h]
  exact inv_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton binaryJ))
private lemma tower_D {L:K} {σ:L ≃ₐ[ZMod 2] L} (n:ℕ)
    (h:∀ i:ℕ,i≤ n → ∀ a:ℤ,
      Acts L σ (thetaL a (4*2^i)) (thetaL (3*a) (4*2^i))) :
    ∀ k:ℕ,3≤ k → 2^k≤2^n → Family σ (2^k) ((2^k)^2/16) D:=by
  intro k h3 hle b hb
  have h8 : 8≤2^k:=Nat.pow_le_pow_right (by decide : 0 < 2) h3
  rcases oddSquares_sections (2^k) b h8 ⟨k,rfl⟩ hb with ⟨h1,h2⟩|⟨a,ha,h1,h2⟩
  · unfold D
    rw [h1,h2]
    exact Good.zero
  · have hi:k-3≤ n:=by
      have:k≤ n:=(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
      omega
    have he : 2^k=8 * 2^(k-3):=by
      calc 2^k=2^(3+(k-3)):=by rw [Nat.add_sub_of_le h3]
           _ = _:=by rw [pow_add]; rfl
    have he' : 2^k / 2=4*2^(k-3):=by omega
    unfold D
    rw [h1,h2,he']
    obtain ⟨hx,hs⟩:=h (k-3) hi a
    refine ⟨⟨⟨_,hx⟩,rfl,hs⟩,?_⟩
    have he2:(2^k)^2 / 16=(4*2^(k-3))^2 / 4:=by
      rw [he,mul_pow,mul_pow]
      norm_num
      omega
    rw [he2]
    exact thetaL_integral thetaL_rules _ (dvd_mul_right _ _)
      ⟨2+(k-3),by rw [pow_add]; rfl⟩ a ha
theorem theta_descent:ThetaDescent:=by
  let:=laurent_char2
  intro B p hb hd hp f hf
  obtain ⟨n,rfl⟩:=hd
  obtain ⟨L,σ,_,hfix,hact,hD,_⟩:=tower thetaL thetaL_rules thetaL_outside n
  have hj:∃ z:L,(z:R)=binaryJ ∧ σ z=z:=by
    obtain ⟨hm,he⟩:=hD
    let d:L:=⟨thetaL 1 4,hm⟩
    have ed : σ d=d:=Subtype.ext he
    refine ⟨d⁻¹,?_,by rw [map_inv₀,ed]⟩
    change (thetaL 1 4)⁻¹=binaryJ
    exact inv_eq_of_mul_eq_one_left binaryJ_mul_thetaL
  have hu:=poly_all hj binaryJ_mul_oddSquares (tower_D n hact) ⟨n,rfl⟩ f hf
  constructor
  · apply orbit8_conjugate _ _ (by omega) ⟨n,rfl⟩ hp _ _ L σ
    · exact fun x h => dual_base (hfix x h)
    · intro b h
      exact (((fixedPow hj ((2^n)^2)).mul (hu b h))).1
  · intro b h
    exact (hu b (Finset.mem_range.mp (Finset.mem_filter.mp h).1)).2
end A192718
end

-- Kernel
section
namespace A192718.Split
open PowerSeries Finset A192718.Multipartition
noncomputable section
private def A (d j:ℕ):ZMod 2:=coeff d (oddSquares ^ j)
private lemma a_zero (d:ℕ):A d 0=if d=0 then 1 else 0:=by
  rw [A,pow_zero,coeff_one]
private lemma a_one (d:ℕ) :
    A d 1=if d % 2=1 ∧ d.sqrt ^ 2=d then 1 else 0:=by
  rw [A,pow_one,oddSquares,coeff_mk]
private lemma step (d j:ℕ):A d (j+1) =
    ∑ t∈range (d+1),A t j * A (d-t) 1:=by
  unfold A
  rw [pow_succ,pow_one,coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y => coeff x (oddSquares^j) * coeff y oddSquares) d
private lemma vanishes (d j:ℕ) (h:d < j):A d j=0:=by
  induction j generalizing d with
  | zero => omega
  | succ j ih =>
    rw [step]
    apply sum_eq_zero
    intro t ht
    have:=mem_range.mp ht
    by_cases he:d=t
    · rw [he,Nat.sub_self,a_one,if_neg (by decide),mul_zero]
    · rw [ih t (by omega),zero_mul]
private lemma a_even (d j:ℕ) :
    A d (2*j)=if 2 ∣ d then A (d/2) j else 0:=by
  rw [A,mul_comm 2 j,pow_mul,frobenius_sq,coeff_dilate]
  rfl
private lemma a_odd (d j:ℕ):A (2*d) (2*j+1)=0:=by
  rw [step]
  apply sum_eq_zero
  intro t ht
  have:=mem_range.mp ht
  rw [a_even,a_one]
  split_ifs <;> first | omega | exact mul_zero _ | exact zero_mul _
private def block (n d s:ℕ):ZMod 2 :=
  ∑ j∈range n,A d (j+1) * A s (n-(j+1))
def k (d s:ℕ):ZMod 2:=∑ i∈range (d+s),block (2^i) d s
private lemma stable (N d s:ℕ) (h:d+s≤ N) :
    k d s=∑ i∈range N,block (2^i) d s:=by
  unfold k
  apply sum_subset (range_mono h)
  intro i _ hi
  have:=Nat.lt_two_pow_self (n:=i)
  rw [mem_range] at hi
  apply sum_eq_zero
  intro j _
  by_cases he:d < j+1
  · rw [vanishes d _ he,zero_mul]
  · rw [vanishes s _ (by omega),mul_zero]
theorem k_symm (d s:ℕ) (hd : 0 < d) (hs : 0 < s):k d s=k s d:=by
  unfold k
  rw [Nat.add_comm s d]
  apply sum_congr rfl
  intro i _
  have ext (a b:ℕ) (ha : 0 < a):block (2^i) a b =
      ∑ j∈range (2^i+1),A a j * A b (2^i-j):=by
    rw [sum_range_succ',a_zero,if_neg ha.ne',zero_mul,add_zero]
    rfl
  rw [ext _ _ hd,ext _ _ hs,← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have:=mem_range.mp hj
  rw [Nat.add_sub_cancel,show 2^i-(2^i-j)=j by omega,mul_comm]
private lemma pair_sum (n:ℕ) (F:ℕ → ZMod 2) :
    ∑ j∈range (2*n),F j=∑ j∈range n,(F (2*j) + F (2*j+1)):=by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,
      sum_range_succ _ n,add_assoc]
private lemma block_double (n d s:ℕ) :
    block (2*n) (2*d) s=if 2 ∣ s then block n d (s/2) else 0:=by
  unfold block
  rw [pair_sum]
  by_cases he : 2 ∣ s
  · rw [if_pos he]
    apply sum_congr rfl
    intro j _
    rw [a_odd,zero_mul,zero_add,show 2*j+1+1=2*(j+1) by omega,
        show 2*n-2*(j+1)=2*(n-(j+1)) by omega,a_even,a_even,
        if_pos he,if_pos (by omega),show 2*d/2=d by omega]
  · rw [if_neg he]
    apply sum_eq_zero
    intro j _
    rw [a_odd,zero_mul,zero_add,show 2*j+1+1=2*(j+1) by omega,
        show 2*n-2*(j+1)=2*(n-(j+1)) by omega,a_even s,if_neg he,mul_zero]
theorem k_double (d s:ℕ):k (2*d) s=if 2 ∣ s then k d (s/2) else 0:=by
  let N:=2*d+s
  have h:block 1 (2*d) s=0:=by
    rw [block,sum_range_one]
    exact mul_eq_zero_of_left (a_odd d 0) _
  rw [stable (N+1) _ _ (by unfold N; omega),sum_range_succ',pow_zero,h,add_zero,
    stable N d (s/2) (by unfold N; omega)]
  simp only [pow_succ',block_double]
  split <;> simp_all
private lemma axis (n d:ℕ) (hn : 0 < n):block n d 0=A d n:=by
  rw [block,sum_eq_single (n-1)]
  · rw [Nat.sub_add_cancel hn,Nat.sub_self,a_zero,if_pos rfl,mul_one]
  · intro j hj he
    have:=mem_range.mp hj
    rw [vanishes 0 _ (by omega),mul_zero]
  · intro hj; rw [mem_range] at hj; omega
private lemma prime_axis (ℓ:ℕ) (hl : ℓ.Prime) (ho : ℓ%2=1):k ℓ 0=0:=by
  apply sum_eq_zero
  intro i _
  rw [axis _ _ (by positivity)]
  cases i with
  | zero =>
    rw [pow_zero,a_one,if_neg]
    rintro ⟨_,he⟩
    rw [sq] at he
    have hh:=(Nat.dvd_prime hl).mp (show ℓ.sqrt ∣ ℓ from ⟨ℓ.sqrt,he.symm⟩)
    have hp:=hl.two_le
    rcases hh with h|h
    · rw [h,one_mul] at he; omega
    · rw [h] at he; nlinarith
  | succ i => rw [pow_succ',a_even,if_neg (by omega)]
private lemma block_balance (n d s:ℕ) (hd : 2 ∣ d) (hs : 0 < s) :
    ∑ t∈range (s+1),block n d t * A (s-t) 1 =
    ∑ t∈range (d+1),block n t s * A (d-t) 1:=by
  let F:=fun j => A d (j+1) * A s (n-j)
  have eq0:F 0=0:=by
    unfold F
    rw [a_one,if_neg (by omega),zero_mul]
  have eqn:F n=0:=by
    unfold F
    rw [Nat.sub_self,a_zero,if_neg hs.ne',mul_zero]
  calc
    _=∑ j∈range n,F j:=by
      simp only [block,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      have:=mem_range.mp hj
      unfold F
      rw [show n-j=n-(j+1)+1 by omega,step s (n-(j+1)),mul_sum]
      apply sum_congr rfl
      intro t _
      rw [mul_assoc]
    _=∑ j∈range n,F (j+1):=by
      have he:=(sum_range_succ F n).symm.trans (sum_range_succ' F n)
      rwa [eq0,eqn,add_zero,add_zero] at he
    _ = _:=by
      symm
      simp only [block,sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      unfold F
      rw [step,sum_mul]
      apply sum_congr rfl
      intro t _
      rw [mul_right_comm]
theorem balance (d s:ℕ) (hd : 2 ∣ d) (hs : 0 < s) :
    ∑ t∈range (s+1),k d t * A (s-t) 1 =
    ∑ t∈range (d+1),k t s * A (d-t) 1:=by
  let N:=d+s
  calc
    _=∑ t∈range (s+1),(∑ i∈range N,block (2^i) d t) * A (s-t) 1:=by
      apply sum_congr rfl
      intro t ht
      have:=mem_range.mp ht
      rw [stable N d t (by unfold N; omega)]
    _=∑ t∈range (d+1),(∑ i∈range N,block (2^i) t s) * A (d-t) 1:=by
      simp only [sum_mul]
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun i _ => block_balance _ _ _ hd hs
    _ = _:=by
      apply sum_congr rfl
      intro t ht
      have:=mem_range.mp ht
      rw [stable N t s (by unfold N; omega)]
theorem k_scale (j d s:ℕ):k (2^j*d) (2^j*s)=k d s:=by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc,mul_assoc,k_double,if_pos (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (by omega),ih]
theorem k_divides (j d s:ℕ) (h:k (2^j*d) s≠0) : 2^j ∣ s:=by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc,k_double] at h
    by_cases hs : 2 ∣ s
    · rw [if_pos hs] at h
      rw [pow_succ']
      obtain ⟨u,hu⟩:=ih _ h
      exact ⟨u,by rw [mul_assoc,← hu,Nat.mul_div_cancel' hs]⟩
    · rw [if_neg hs] at h; contradiction
def oddSq (n:ℕ):Prop:=n%2=1 ∧ n.sqrt^2=n
instance (n:ℕ):Decidable (oddSq n):=by unfold oddSq; infer_instance
theorem dilation (j ℓ d:ℕ) (hj : 0 < j) (hl : ℓ.Prime) (ho : ℓ%2=1) (hd : 0 < d) :
    ∑ t∈(range (d+1)).filter (fun t => 0 < t ∧ oddSq (d-2^j*t)),k ℓ t =
    ∑ s∈(range (2^j*ℓ+1)).filter (fun s => 0 < s ∧ oddSq (2^j*ℓ-s)),k d s:=by
  let B:=2^j
  have hb : 0 < B:=by unfold B; positivity
  have evenB : 2 ∣ 2^j*ℓ:=dvd_mul_of_dvd_left (dvd_pow_self _ hj.ne') _
  have hz (n:ℕ) (h:oddSq n) : 0 < n:=by unfold oddSq at h; omega
  have h0:k 0 d=0:=by
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro r _
    rw [vanishes 0 _ (by omega),zero_mul]
  calc
    _=∑ u∈range (d+1),k (2^j*ℓ) u * A (d-u) 1:=by
      let S:=(range (d+1)).filter (fun u => B ∣ u)
      trans ∑ u∈S,k (2^j*ℓ) u * A (d-u) 1
      · trans ∑ u∈S.filter (fun u => 0 < u ∧ oddSq (d-u)),k (2^j*ℓ) u
        · apply sum_bij' (fun t _ => B*t) (fun u _ => u/B)
          · intro t ht
            obtain ⟨_,hpos,hq⟩:=mem_filter.mp ht
            have h : 0 < d-B*t:=hz _ hq
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),dvd_mul_right _ _⟩,
              by positivity,hq⟩
          · intro u hu
            obtain ⟨hu,up,hq⟩:=mem_filter.mp hu
            obtain ⟨hr,hdv⟩:=mem_filter.mp hu
            have:=mem_range.mp hr
            have le:=Nat.div_le_self u B
            have eq:=Nat.mul_div_cancel' hdv
            have pos : 0 < u/B:=Nat.div_pos (Nat.le_of_dvd up hdv) hb
            exact mem_filter.mpr ⟨mem_range.mpr (by omega),pos,by change oddSq (d-B*(u/B)); rwa [eq]⟩
          · exact fun t _ => Nat.mul_div_cancel_left t hb
          · exact fun u hu => Nat.mul_div_cancel' (mem_filter.mp (mem_filter.mp hu).1).2
          · exact fun t _ => (k_scale j ℓ t).symm
        · rw [sum_filter]
          apply sum_congr rfl
          intro u hu
          rw [a_one]
          unfold oddSq
          by_cases h : 0 < u
          · simp [h]
          · have he:u=2^j*0:=by simp; omega
            have hh:k (2^j*ℓ) u=0:=by rw [he,k_scale,prime_axis ℓ hl ho]
            simp [hh]
      · apply sum_subset (filter_subset _ _)
        intro u hu hn
        have h:k (2^j*ℓ) u=0:=by
          by_contra! h
          exact hn (mem_filter.mpr ⟨hu,k_divides j ℓ u h⟩)
        rw [h,zero_mul]
    _ = _:=balance _ _ evenB hd
    _ = _:=by
      rw [sum_filter]
      apply sum_congr rfl
      intro s _
      rw [a_one]
      unfold oddSq
      by_cases h : 0 < s
      · rw [k_symm s d h hd]
        simp [h]
      · have he:s=0:=by omega
        simp [he,h0]
end
end A192718.Split
namespace A192718.Split
open PowerSeries A192718.Multipartition Finset
lemma subcoeff (p j r:ℕ) (_hr:r < 8) :
    coeff (8*p+r) (oddSquares^(8*j+r))=coeff p (triPS^r * oddSquares^j):=by
  have h:oddSquares=X * triPS^8:=by
    rw [deltaPS_eq,jacobi_cube,show triPS^8=dilate 8 triPS from frobenius_iterate _ 3]
  have e:oddSquares^(8*j+r)=X^r * (triPS^r * oddSquares^j)^8:=by
    calc
      oddSquares^(8*j+r)=oddSquares^r * (oddSquares^j)^8:=by
        rw [← pow_mul,← pow_add,Nat.mul_comm j,Nat.add_comm r]
      _=(X * triPS^8)^r * (oddSquares^j)^8:=by rw [← h]
      _=X^r * (triPS^r * oddSquares^j)^8:=by
        rw [mul_pow,mul_pow,← pow_mul,← pow_mul triPS r,Nat.mul_comm 8,mul_assoc]
  have he:(triPS^r * oddSquares^j)^8=dilate 8 (triPS^r * oddSquares^j) :=
    frobenius_iterate _ 3
  rw [e,he,coeff_X_pow_mul',if_pos (by omega),Nat.add_sub_cancel,
    coeff_dilate,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
end A192718.Split
namespace A192718.Split
open PowerSeries A192718.Multipartition Finset
noncomputable section
def left (p j:ℕ):=coeff p (triPS * oddSquares^j)
def right (q j:ℕ):=coeff (q+j+1) ((partitionPS^3)^(8*j+1))
def tail (q j N:ℕ):=coeff q (triPS^7 * oddSquares^(N-(j+1)))
private lemma dyadic_sum (M:ℕ) :
    (∑ i∈range M,oddSquares^(2^i)) + (X*lambert)^(2^M)=X*lambert:=by
  have h:(X*lambert)^2 + X*lambert=oddSquares:=by
    have he:=sigma_artin
    rw [sig_eg,ps_add_sq,one_pow,add_add_add_comm,ps_add_self,zero_add] at he
    exact he
  have aux (i:ℕ):oddSquares^(2^i) + (X*lambert)^(2^(i+1)) =
      (X*lambert)^(2^i):=by
    have he (a b:PowerSeries (ZMod 2)) (n:ℕ) :
        (a+b)^(2^n)=a^(2^n)+b^(2^n):=by
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ,pow_mul,ih,ps_add_sq,← pow_mul,← pow_mul]
    rw [← h,he,pow_succ' (2:ℕ) i,pow_mul (X*lambert) 2 (2^i),add_right_comm,ps_add_self,zero_add]
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ,add_assoc,aux,ih]
private lemma dyadic_coeff (f:PowerSeries (ZMod 2)) (p M:ℕ) (h:p≤ M) :
    coeff p (X*lambert*f)=∑ i∈range M,coeff p (f*oddSquares^(2^i)):=by
  have hzero:coeff p ((X*lambert)^(2^M)*f)=0:=by
    rw [mul_pow,mul_assoc,coeff_X_pow_mul',if_neg]
    have:=Nat.lt_two_pow_self (n:=M)
    omega
  conv_lhs => rw [← dyadic_sum M,add_mul,map_add,hzero,add_zero,mul_comm,mul_sum,map_sum]
private lemma ld_tri:LD triPS lambert:=by
  have h:=ld_mul (ld_mul euler_ld euler_ld) euler_ld
  rw [ps_add_self,zero_add,← sq,← pow_succ,jacobi_cube] at h
  exact h
private lemma ld_inv_tri:LD (partitionPS^3) lambert:=by
  have h:=congrArg (d⁄dX (ZMod 2)) triple_inverse
  have htri:=ld_tri
  unfold LD at *
  change d⁄dX (ZMod 2) (triPS * partitionPS ^ 3)=d⁄dX (ZMod 2) 1 at h
  rw [derivative_one,Derivation.leibniz,htri,smul_eq_mul,smul_eq_mul] at h
  have e:=congrArg (fun a => a * (partitionPS^3)) h
  change (_ + _) * partitionPS^3=0 * partitionPS^3 at e
  rw [add_mul,zero_mul] at e
  have he (a:PowerSeries (ZMod 2)) :
      triPS * a * partitionPS^3=a:=by rw [mul_right_comm,triple_inverse,one_mul]
  rw [he,show partitionPS^3*(lambert*triPS)*partitionPS^3 =
    triPS*(lambert*partitionPS^3)*partitionPS^3 by ring,he] at e
  exact add_right_cancel (e.trans (ps_add_self _).symm)
private lemma deriv_coeff (f:PowerSeries (ZMod 2)) (p:ℕ) :
    coeff p (X * d⁄dX (ZMod 2) f)=(p:ZMod 2) * coeff p f:=by
  cases p with
  | zero => simp
  | succ p => rw [coeff_succ_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]
private lemma LD_sq_mul (a b:PowerSeries (ZMod 2)) (ha:LD a lambert) :
    LD (a*b^2) lambert:=by
  unfold LD at *
  rw [Derivation.leibniz,derivative_pow,ha,smul_eq_mul,smul_eq_mul]
  have h2:((2:ℕ):PowerSeries (ZMod 2))=0:=by
    change ((↑((1:ℕ)+1)):PowerSeries (ZMod 2))=0
    rw [Nat.cast_add,Nat.cast_one,ps_add_self]
  rw [h2,zero_mul,zero_mul,mul_zero,zero_add]
  ring
private lemma delta_tri:oddSquares=X * triPS^8:=by
  rw [delta_euler,← jacobi_cube,← pow_mul]
theorem left_deriv (p j M:ℕ) (h:p≤ M) :
    ((p+j:ℕ):ZMod 2)*left p j=∑ i∈range M,left p (j+2^i):=by
  let f:=triPS * oddSquares^j
  let a:=triPS * (triPS^(4*j))^2
  have hf:f=a * X^j:=by
    unfold f a
    rw [delta_tri,mul_pow,← pow_mul,← pow_mul,show 4*j*2=8*j by omega]
    ring
  have ha:LD a lambert:=LD_sq_mul _ _ ld_tri
  have he:X*d⁄dX (ZMod 2) f=X*lambert*f + (j:PowerSeries (ZMod 2))*f:=by
    unfold LD at ha
    have hx:X * d⁄dX (ZMod 2) (X^j)=(j:PowerSeries (ZMod 2))*X^j:=by
      cases j with
      | zero => simp
      | succ j => rw [derivative_pow,derivative_X,Nat.add_sub_cancel,mul_one,pow_succ]; ring
    rw [hf,Derivation.leibniz,ha,smul_eq_mul,smul_eq_mul,mul_add,← mul_assoc,
      mul_right_comm X a,hx]
    ring
  have hc:=congrArg (coeff p) he
  rw [deriv_coeff,map_add,dyadic_coeff f p M h] at hc
  have hj:coeff p ((j:PowerSeries (ZMod 2))*f)=(j:ZMod 2)*coeff p f:=by
    rw [← map_natCast (C (R:=ZMod 2)) j,coeff_C_mul]
  rw [hj] at hc
  rw [Nat.cast_add,add_mul]
  change (p:ZMod 2)*coeff p f + (j:ZMod 2)*coeff p f = _
  rw [hc,add_assoc,bit_cancel,add_zero]
  apply sum_congr rfl
  intro i _
  rw [left,pow_add,← mul_assoc]
private lemma right_shift (q j N:ℕ) :
    coeff (q+j+1) ((partitionPS^3)^(8*j+1) * oddSquares^N) =
    if N≤ j then right q (j-N) else tail q j N:=by
  let R:=partitionPS^3
  have e:R * triPS=1:=(mul_comm _ _).trans triple_inverse
  have eN (n:ℕ):R^n * triPS^n=1:=by rw [← mul_pow,e,one_pow]
  by_cases hj:N≤ j
  · rw [if_pos hj]
    have hf:R^(8*j+1)*oddSquares^N=X^N * R^(8*(j-N)+1):=by
      rw [delta_tri,mul_pow,← pow_mul triPS 8 N,show 8*j+1=8*(j-N)+1+8*N by omega,pow_add R _ (8*N)]
      calc _=X^N * R^(8*(j-N)+1) * (R^(8*N)*triPS^(8*N)):=by ring
           _ = _:=by rw [eN,mul_one]
    rw [hf,coeff_X_pow_mul',if_pos (by omega),show q+j+1-N=q+(j-N)+1 by omega]
    rfl
  · rw [if_neg hj]
    have hf:R^(8*j+1)*oddSquares^N=X^(j+1) * (triPS^7 * oddSquares^(N-(j+1))):=by
      have hs:oddSquares^N=oddSquares^(j+1) * oddSquares^(N-(j+1)):=by
        rw [← pow_add,Nat.add_sub_of_le (by omega)]
      have he:oddSquares^(j+1)=X^(j+1) * (triPS^(8*j+1)*triPS^7):=by
        rw [delta_tri,mul_pow,← pow_mul,← pow_add,show 8*(j+1)=8*j+1+7 by omega]
      rw [hs,he]
      calc _=X^(j+1) * (triPS^7 * oddSquares^(N-(j+1))) *
            (R^(8*j+1) * triPS^(8*j+1)):=by ring
           _ = _:=by rw [eN,mul_one]
    rw [hf,coeff_X_pow_mul',if_pos (by omega),show q+j+1-(j+1)=q by omega]
    rfl
theorem right_deriv (q j M:ℕ) (h:q+j+1≤ M) :
    ((q+j+1:ℕ):ZMod 2)*right q j =
      ∑ i∈range M,(if 2^i≤ j then right q (j-2^i) else tail q j (2^i)):=by
  have he:LD ((partitionPS^3)^(8*j+1)) lambert:=by
    rw [show 8*j+1=1+4*j*2 by omega,pow_add,pow_one,pow_mul (partitionPS^3) (4*j)]
    exact LD_sq_mul _ _ ld_inv_tri
  unfold LD at he
  rw [right,← deriv_coeff,he,← mul_assoc,dyadic_coeff _ _ M h]
  exact sum_congr rfl fun i _ => right_shift q j (2^i)
end
end A192718.Split
namespace A192718.Split
open PowerSeries Finset A192718.Multipartition
noncomputable section
private def rEntry (f:PowerSeries (ZMod 2)) (i j:ℕ):ZMod 2 :=
  if j≤ i then coeff (i-j) (f^(8*j+1)) else 0
private def rDual (f:PowerSeries (ZMod 2)) (i j:ℕ):ZMod 2 :=
  if j≤ i then coeff (i-j) (f^(8*i+1)) else 0
private lemma rDiagonal (f:PowerSeries (ZMod 2)) (n:ℕ) :
    coeff n (f^(8*n))=if n=0 then 1 else 0:=by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz:n=0
    · subst n; simp [coeff_one]
    rw [if_neg hz]
    by_cases h : 2 ∣ n
    · have hd:n/2 < n:=by omega
      rw [show 8*n=(8*(n/2))*2 by omega,pow_mul,frobenius_sq,coeff_dilate,
        if_pos h,ih _ hd,if_neg (by omega)]
    · rw [show 8*n=(4*n)*2 by omega,pow_mul,frobenius_sq,coeff_dilate,if_neg h]
private lemma rProduct (f g:PowerSeries (ZMod 2)) (h:f*g=1)
    (N p q:ℕ) (hp:p<N) :
    ∑ j∈range N,rDual g p j * rEntry f j q=if p=q then 1 else 0:=by
  by_cases hq:q≤ p
  · have hmul:f^(8*q+1) * g^(8*p+1)=g^(8*(p-q)):=by
      rw [show 8*p+1=(8*q+1)+8*(p-q) by omega,pow_add g (8*q+1),← mul_assoc,
        ← mul_pow,h,one_pow,one_mul]
    calc
      _=∑ j∈range (p+1),rDual g p j * rEntry f j q:=by
        symm
        apply sum_subset (range_mono hp)
        intro j _ hn
        rw [rDual,if_neg (by rw [mem_range] at hn; omega),zero_mul]
      _=∑ j∈range (p-q+1),rDual g p (q+j) * rEntry f (q+j) q:=by
        rw [show p+1=q+(p-q+1) by omega,sum_range_add]
        have hzero : ∑ j∈range q,rDual g p j * rEntry f j q=0:=by
          apply sum_eq_zero
          intro j hj
          rw [rEntry,if_neg (not_le_of_gt (mem_range.mp hj)),mul_zero]
        rw [hzero,zero_add]
      _=coeff (p-q) (f^(8*q+1) * g^(8*p+1)):=by
        rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i (f^(8*q+1)) * coeff j (g^(8*p+1))) (p-q)]
        apply sum_congr rfl
        intro j hj
        have hj':=mem_range.mp hj
        rw [rDual,rEntry,if_pos (by omega),if_pos (by omega),
          show p-(q+j)=p-q-j by omega,show q+j-q=j by omega,mul_comm]
      _ = _:=by
        rw [hmul,rDiagonal]
        split_ifs <;> first | rfl | omega
  · rw [if_neg (by omega)]
    apply sum_eq_zero
    intro j _
    by_cases hj:j≤ p
    · rw [rEntry,if_neg (by omega),mul_zero]
    · rw [rDual,if_neg hj,zero_mul]
private lemma rLeft (p j:ℕ) :
    coeff p (triPS * oddSquares^j)=rEntry triPS p j:=by
  have h:oddSquares=X*triPS^8:=by
    rw [delta_euler,← jacobi_cube,← pow_mul]
  have he:triPS * oddSquares^j=X^j * triPS^(8*j+1):=by
    rw [h,mul_pow,pow_succ triPS (8*j),pow_mul triPS 8 j]
    ring
  rw [he,coeff_X_pow_mul']
  rfl
theorem riordan (p q:ℕ) :
    ∑ j∈range (p+1),(coeff p (triPS * oddSquares^j)) *
      (if q≤ j then coeff (j-q) ((partitionPS^3)^(8*j+1)) else 0) =
        if p=q then 1 else 0:=by
  by_cases hq:q≤ p
  · let F:Matrix (Fin (p+1)) (Fin (p+1)) (ZMod 2) :=
      Matrix.of fun i j => rEntry triPS i.val j.val
    let G:Matrix (Fin (p+1)) (Fin (p+1)) (ZMod 2) :=
      Matrix.of fun i j => rDual (partitionPS^3) i.val j.val
    have hGF:G*F=1:=by
      apply Matrix.ext
      intro i j
      rw [Matrix.mul_apply,Matrix.one_apply]
      change ∑ t:Fin (p+1),rDual (partitionPS^3) i.val t.val *
        rEntry triPS t.val j.val = _
      rw [Fin.sum_univ_eq_sum_range (fun t => rDual (partitionPS^3) i.val t *
        rEntry triPS t j.val),rProduct triPS _ triple_inverse _ _ _ i.isLt]
      simp only [Fin.val_inj]
    have hFG:F*G=1:=mul_eq_one_comm.mp hGF
    let i:Fin (p+1):=⟨p,by omega⟩
    let j:Fin (p+1):=⟨q,by omega⟩
    have hij:=congrArg (fun M:Matrix (Fin (p+1)) (Fin (p+1)) (ZMod 2) => M i j) hFG
    change (F*G) i j=(1:Matrix (Fin (p+1)) (Fin (p+1)) (ZMod 2)) i j at hij
    rw [Matrix.mul_apply,Matrix.one_apply] at hij
    change ∑ t:Fin (p+1),rEntry triPS p t.val * rDual (partitionPS^3) t.val q =
      if i=j then 1 else 0 at hij
    rw [Fin.sum_univ_eq_sum_range (fun t => rEntry triPS p t *
        rDual (partitionPS^3) t q)] at hij
    simp only [i,j,Fin.mk.injEq] at hij
    simp only [rLeft]
    exact hij
  · rw [if_neg (by omega:p≠q)]
    apply sum_eq_zero
    intro j hj
    have:=mem_range.mp hj
    rw [if_neg (by omega),mul_zero]
end
end A192718.Split
namespace A192718.Split
open PowerSeries Finset A192718.Multipartition
noncomputable section
private lemma a_mod (d j:ℕ) (h:A d j≠0):d%8=j%8:=by
  induction j generalizing d with
  | zero =>
    rw [a_zero] at h
    split at h
    · omega
    · contradiction
  | succ j ih =>
    rw [step] at h
    obtain ⟨t,ht,hn⟩:=exists_ne_zero_of_sum_ne_zero h
    have h₁:=ih _ (left_ne_zero_of_mul hn)
    have h₂:=right_ne_zero_of_mul hn
    have h₃:=mem_range.mp ht
    rw [a_one] at h₂
    split at h₂
    · rename_i hq
      have hh:∀ r:Fin 8,(r.val*r.val)%2=1 → (r.val*r.val)%8=1:=by decide
      have e:=hh ⟨(d-t).sqrt%8,by omega⟩
      change ((d-t).sqrt%8*((d-t).sqrt%8))%2=1 →
        ((d-t).sqrt%8*((d-t).sqrt%8))%8=1 at e
      have eq:=Nat.mul_mod (d-t).sqrt (d-t).sqrt 8
      rw [← sq,hq.2] at eq
      omega
    · contradiction
theorem k_support (d s:ℕ) (hd:d%8=1) (hns:¬ IsSquare d) (h:k d s≠0) :
    s%8=7:=by
  obtain ⟨i,_,hi⟩:=exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j,hj,hh⟩:=exists_ne_zero_of_sum_ne_zero hi
  have hi₁:=left_ne_zero_of_mul hh
  have e₁:=a_mod _ _ hi₁
  have e₂:=a_mod _ _ (right_ne_zero_of_mul hh)
  have hj':=mem_range.mp hj
  by_cases hm : 3≤ i
  · have : 8 ∣ 2^i:=pow_dvd_pow 2 hm
    omega
  · have:=Nat.pow_lt_pow_right (by decide : 1 < 2) (show i<3 by omega)
    have:j=0:=by omega
    subst j
    rw [a_one] at hi₁
    split at hi₁
    · rename_i hq
      exact False.elim (hns ⟨_,by rw [←sq]; exact hq.2.symm⟩)
    · contradiction
private lemma left_zero (p j:ℕ) (h:p < j):left p j=0:=by
  have e:=subcoeff p j 1 (by decide)
  rw [pow_one] at e
  exact e.symm.trans (vanishes _ _ (by omega : 8*p+1 < 8*j+1))
private lemma block_eval (p q N:ℕ) :
    block (8*N) (8*p+1) (8*q+7) =
      ∑ j∈range N,left p j * tail q j N:=by
  symm
  trans ∑ i∈(range (8*N)).filter (fun i => i%8=0),
    A (8*p+1) (i+1) * A (8*q+7) (8*N-(i+1))
  · refine sum_bij' (fun j _ => 8*j) (fun i _ => i/8) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      rw [mem_filter,mem_range]; rw [mem_range] at hj; omega
    · intro i hi
      simp only [mem_filter,mem_range] at hi ⊢
      omega
    · intro j _; omega
    · intro i hi
      simp only [mem_filter] at hi
      omega
    · intro j hj
      rw [mem_range] at hj
      rw [show 8*N-(8*j+1)=8*(N-(j+1))+7 by omega,A,A,
        subcoeff p j 1 (by decide),subcoeff q (N-(j+1)) 7 (by decide),pow_one]
      rfl
  · apply sum_subset (filter_subset _ _)
    intro i hi hn
    by_contra! hc
    have:=a_mod _ _ (left_ne_zero_of_mul hc)
    exact hn (mem_filter.mpr ⟨hi,by omega⟩)
private lemma section_sum (p q M:ℕ) (hM : 8*p+8*q+8≤ M) :
    k (8*p+1) (8*q+7) =
      ∑ i∈range M,∑ j∈range (2^i),left p j * tail q j (2^i):=by
  rw [stable (3+M) _ _ (by omega),sum_range_add]
  have h : ∑ i∈range 3,block (2^i) (8*p+1) (8*q+7)=0:=by
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    by_contra! hn
    have:=Nat.pow_lt_pow_right (by decide : 1 < 2) (mem_range.mp hi)
    have e:=a_mod _ _ (right_ne_zero_of_mul hn)
    have:=mem_range.mp hj
    omega
  rw [h,zero_add]
  apply sum_congr rfl
  intro i _
  rw [pow_add]
  exact block_eval p q _
private lemma cancel_shift (p q N:ℕ) :
    ∑ j∈range (p+1),(left p (j+N)*right q j +
      left p j * (if N≤ j then right q (j-N) else tail q j N)) =
      ∑ j∈range N,left p j * tail q j N:=by
  let F:=fun j => left p j * (if N≤ j then right q (j-N) else tail q j N)
  have ext : ∑ j∈range (p+1),F j=∑ j∈range (N+(p+1)),F j:=by
    apply sum_subset (range_mono (by omega))
    intro j _ hn
    rw [mem_range] at hn
    unfold F
    rw [left_zero p j (by omega),zero_mul]
  have head : ∑ j∈range N,F j=∑ j∈range N,left p j * tail q j N:=by
    apply sum_congr rfl
    intro j hj
    unfold F
    rw [if_neg (not_le.mpr (mem_range.mp hj))]
  have rest : ∑ j∈range (p+1),F (N+j) =
      ∑ j∈range (p+1),left p (j+N) * right q j:=by
    apply sum_congr rfl
    intro j _
    unfold F
    rw [if_pos (by omega),Nat.add_sub_cancel_left,Nat.add_comm N j]
  rw [sum_range_add F N (p+1),head,rest] at ext
  change ∑ j∈range (p+1),(left p (j+N)*right q j + F j) = _
  rw [sum_add_distrib,ext,add_comm,add_assoc,bit_cancel,add_zero]
def faber (p q:ℕ):ZMod 2:=∑ j∈range (p+1),left p j * right q j
theorem projected (p q:ℕ) :
    k (8*p+1) (8*q+7)=((p+q+1:ℕ):ZMod 2) * faber p q:=by
  let M:=8*p+8*q+8
  rw [section_sum p q M le_rfl,faber,mul_sum]
  simp_rw [← cancel_shift p q]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hj':=mem_range.mp hj
  rw [sum_add_distrib,← sum_mul,← mul_sum,← left_deriv p j M (by unfold M; omega),
    ← right_deriv q j M (by unfold M; omega)]
  push_cast
  ring_nf
  simp only [CharTwo.two_eq_zero,mul_zero,add_zero]
end
end A192718.Split
namespace A192718.Split
open PowerSeries Finset A192718.Multipartition
noncomputable section
private lemma j_laurent:binaryJ =
    HahnSeries.single (-1:ℤ) 1 *
      (( (partitionPS ^ 3)^8:PowerSeries (ZMod 2)):LaurentSeries (ZMod 2)):=by
  ext n
  rw [HahnSeries.coeff_single_mul,one_mul,PowerSeries.coeff_coe]
  have h:(partitionPS^3)^8=dilate 8 (partitionPS^3):=frobenius_iterate _ 3
  rw [h,coeff_dilate]
  change jCoeff n = _
  have h0:coeff 0 (partitionPS^3)=1:=by
    have he:=congrArg (coeff 0) triple_inverse
    have ht:constantCoeff triPS=1:=by
      rw [← coeff_zero_eq_constantCoeff,triangular_coeff,if_pos]
      exact ⟨1,rfl⟩
    rw [coeff_zero_eq_constantCoeff,map_mul,ht,one_mul,map_one] at he
    rwa [coeff_zero_eq_constantCoeff]
  unfold jCoeff
  split_ifs <;> first | omega | rfl | (rw [show (n - -1).natAbs / 8=0 by omega,h0]) |
    (rw [show (n - -1).natAbs/8=(n.toNat+1)/8 by omega])
lemma j_coeff_pow (h:ℕ) (n:ℤ):(binaryJ ^ h).coeff n =
    if n+h < 0 then 0 else if 8 ∣ (n+h).natAbs then
      coeff ((n+h).natAbs/8) ((partitionPS^3)^h) else 0:=by
  rw [j_laurent,mul_pow,HahnSeries.single_pow,one_pow,HahnSeries.coeff_single_mul,
    one_mul,nsmul_eq_mul,mul_neg_one,sub_neg_eq_add]
  change (((HahnSeries.ofPowerSeries ℤ (ZMod 2)) ((partitionPS^3)^8))^h).coeff (n+h) = _
  rw [← map_pow,← pow_mul,mul_comm 8 h,pow_mul,
    show ((partitionPS^3)^h)^8=dilate 8 ((partitionPS^3)^h) from frobenius_iterate _ 3]
  rw [PowerSeries.coeff_coe,coeff_dilate]
def faberSeries (p:ℕ):LaurentSeries (ZMod 2) :=
  ∑ j∈range (p+1),left p j • binaryJ^(8*j+1)
theorem faber_mem (p:ℕ) :
    faberSeries p∈Algebra.adjoin (ZMod 2) {binaryJ}:=by
  apply Subalgebra.sum_mem
  intro j _
  have h:∀ a:ZMod 2,a=0 ∨ a=1:=by decide
  rcases h (left p j) with h0|h1
  · rw [h0,zero_smul]
    exact zero_mem _
  rw [h1,one_smul]
  exact (Algebra.adjoin (ZMod 2) {binaryJ}).pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _
theorem faber_positive (p q:ℕ) :
    (faberSeries p).coeff (8*(q:ℤ)+7)=faber p q:=by
  rw [faberSeries,HahnSeries.coeff_sum,faber]
  apply sum_congr rfl
  intro j _
  rw [HahnSeries.coeff_smul,smul_eq_mul,j_coeff_pow,if_neg (by omega),
      if_pos (by omega),right]
  rw [show (8*(q:ℤ)+7+((8*j+1:ℕ):ℤ)).natAbs/8=q+j+1 by omega]
theorem faber_negative (p:ℕ) (n:ℤ) (hn:n≤0) :
    (faberSeries p).coeff n=if n = -(8*(p:ℤ)+1) then 1 else 0:=by
  rw [faberSeries,HahnSeries.coeff_sum]
  by_cases h:n%8=7
  · let q:=(-n-1).toNat / 8
    have he:n = -(8*(q:ℤ)+1):=by unfold q; omega
    have heq:(n = -(8*(p:ℤ)+1)) ↔ p=q:=by omega
    rw [if_congr heq rfl rfl,← riordan p q]
    apply sum_congr rfl
    intro j _
    rw [HahnSeries.coeff_smul,smul_eq_mul,j_coeff_pow,left]
    by_cases hq:q≤ j
    · rw [if_neg (by omega),if_pos (by omega),if_pos hq]
      rw [show (n+((8*j+1:ℕ):ℤ)).natAbs/8=j-q by omega]
    · rw [if_pos (by omega),if_neg hq]
  · rw [if_neg (by omega)]
    apply sum_eq_zero
    intro j _
    rw [HahnSeries.coeff_smul,smul_eq_mul,j_coeff_pow,if_neg (by omega:¬8 ∣ (n + ((8*j+1:ℕ):ℤ)).natAbs),
      ite_self,mul_zero]
theorem kernel_faber (d s:ℕ) (hd:d%8=1) (hns:¬ IsSquare d) :
    k d s=if d*s%16=7 then (faberSeries (d/8)).coeff (s:ℤ) else 0:=by
  obtain ⟨p,rfl⟩:∃ p,d=8*p+1:=⟨d/8,by omega⟩
  by_cases hs:s%8=7
  · obtain ⟨q,rfl⟩:∃ q,s=8*q+7:=⟨s/8,by omega⟩
    rw [projected,show (8*p+1)/8=p by omega,
      show ((8*q+7:ℕ):ℤ)=8*(q:ℤ)+7 by push_cast; rfl,faber_positive,
      show (8*p+1)*(8*q+7)=16*(4*p*q+3*p)+8*(p+q)+7 by ring]
    split
    · have hc:((p+q+1:ℕ):ZMod 2)=1:=by
        apply ZMod.val_injective 2
        rw [ZMod.val_natCast,ZMod.val_one]
        omega
      rw [hc,one_mul]
    · have hc:((p+q+1:ℕ):ZMod 2)=0:=by
        apply ZMod.val_injective 2
        rw [ZMod.val_natCast,ZMod.val_zero]
        omega
      rw [hc,zero_mul]
  · rw [if_neg]
    · by_contra h
      exact hs (k_support _ _ hd hns h)
    · rw [add_mul,one_mul,mul_assoc]
      omega
end
end A192718.Split
namespace A192718.Split
open Finset
noncomputable section
theorem unique_principal {F G:LaurentSeries (ZMod 2)}
    (hf:F∈Algebra.adjoin (ZMod 2) {binaryJ})
    (hg:G∈Algebra.adjoin (ZMod 2) {binaryJ})
    (he:∀ n:ℤ,n≤0 → F.coeff n=G.coeff n):F=G:=by
  by_contra h
  have hn:=sub_ne_zero.mpr h
  have hm:=(Algebra.adjoin (ZMod 2) {binaryJ}).sub_mem hf hg
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hm
  obtain ⟨P,hP⟩:=hm
  have ho:(F-G).order≤0:=by
    have hb:=norm_orders ({0}:Finset ℕ) (fun _ => F-G) binaryJ binaryJ_order 0
      (fun _ _ => hn) ⟨P,by simp only [prod_singleton,pow_zero,one_mul]; exact hP.symm⟩
    simpa using hb
  apply hn
  apply HahnSeries.coeff_order_eq_zero.mp
  rw [HahnSeries.coeff_sub,he _ ho,sub_self]
end
end A192718.Split
end

-- Limsup
section
namespace A192718
open Filter
noncomputable section
def countExponent (N:ℕ → ℕ) (X:ℕ):ℝ :=
  Real.log (N X) / Real.log X
lemma exp_upper {m:ℕ → ℕ} (hm:∀ n,m n≤ n) :
    IsBoundedUnder (·≤·) atTop (countExponent m):=by
  apply isBoundedUnder_of_eventually_le (a:=1)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hpos : 0 < Real.log (n:ℝ):=Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [countExponent,div_le_iff₀ hpos,one_mul]
  by_cases h:m n=0
  · simpa [h] using hpos.le
  exact Real.log_le_log (by positivity) (by exact_mod_cast hm n)
lemma exp_lower (m:ℕ → ℕ) :
    IsBoundedUnder (·≥·) atTop (countExponent m) :=
  isBoundedUnder_of_eventually_ge (a:=0) (Eventually.of_forall fun n =>
    div_nonneg (Real.log_natCast_nonneg (m n)) (Real.log_natCast_nonneg n))
lemma tie_exponent {a b:ℕ → ℕ} (hs:∀ n,a n + b n=n)
    (q:ℝ) (hq:q < 1) :
    ∀ᶠ n:ℕ in atTop,a n=b n → q < countExponent (fun k => min (a k) (b k)) n:=by
  have hlim:Tendsto (fun n:ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hlim.eventually (eventually_gt_atTop
    (Real.log 2 / (1-q)))] with n hn h ht
  have hn1:(1:ℝ) < n:=by exact_mod_cast (by omega : 1 < n)
  have hpos:=Real.log_pos hn1
  have hna:n=2*a n:=by have:=hs n; omega
  have he:Real.log (n:ℝ)=Real.log 2 + Real.log (a n):=by
    have ht':(n:ℝ)=2 * (a n:ℝ):=by exact_mod_cast hna
    have hap : 0 < a n:=by omega
    rw [ht',Real.log_mul (by norm_num) (by positivity)]
  rw [countExponent,min_eq_left ht.le,lt_div_iff₀ hpos]
  linarith [(div_lt_iff₀ (sub_pos.mpr hq)).mp h]
lemma no_cross {a b:ℕ → ℕ} (_ha:Monotone a) (hb:Monotone b)
    (hs:∀ n,a n + b n=n) {z x:ℕ} (hz:a z≤ b z) (hx:z≤ x)
    (hnt:∀ n≥z,a n≠b n):a x≤ b x:=by
  induction x,hx using Nat.le_induction with
  | base => exact hz
  | succ n hn ih =>
    have:b n≤ b (n+1):=hb (Nat.le_succ n)
    have:=hnt n hn
    have:=hs n
    have:=hs (n+1)
    omega
private lemma dilation_gain {q ρ v e ε:ℝ} {ones:Bool}
    (hq : 4/5≤ q) (hq1:q < 1)
    (hε : 0 < ε) (hgap : 4*ε < 1/2+ρ-2*ρ*q)
    (hv0 : 0≤ v) (hv:v≤2*ρ+ε)
    (h:if ones then ∃ h:ℝ,v≤4*h-1+2*(ρ-1/2)+ε ∧ v/2+h-ε≤ e*v
         else 1+(ρ-1/2)-ε≤ e*v):q < e:=by
  by_contra! hle
  have he:=mul_le_mul_of_nonneg_right hle hv0
  have he':=mul_le_mul_of_nonneg_right hq1.le hε.le
  split at h
  · obtain ⟨r,hr,hr'⟩:=h
    have hcmp:=mul_le_mul_of_nonneg_left hv (show 0≤ q-3/4 by linarith)
    linarith
  · have hcmp:=mul_le_mul_of_nonneg_left hv (show 0≤ q by linarith)
    linarith
lemma lower_at_later {a b:ℕ → ℕ} (ha:Monotone a) (hb:Monotone b)
    (hs:∀ n,a n + b n=n) {q ρ ε:ℝ} (hq : 4/5≤ q) (hq1:q < 1)
    (hε : 0 < ε) (hgap : 4*ε < 1/2+ρ-2*ρ*q) {z:ℕ}
    (hz:a z≤ b z)
    (hnt:∀ n≥z,a n≠b n)
    (hsmall:∀ n≥z,countExponent (fun k => min (a k) (b k)) n < q)
    {ones:Bool}
    (h:∃ X:ℕ,z≤ X ∧
      let v:=Real.log X / Real.log z
      v≤2*ρ+ε ∧
      if ones then
        ∃ h:ℝ,v≤4*h-1+2*(ρ-1/2)+ε ∧ v/2+h-ε≤ countExponent a X * v
      else 1+(ρ-1/2)-ε≤ countExponent a X * v):False:=by
  obtain ⟨n,hn,hv,h⟩:=h
  have hlt:=hsmall n hn
  rw [countExponent,min_eq_left (no_cross ha hb hs hz hn hnt)] at hlt
  have hpos : 0≤ Real.log n / Real.log z :=
    div_nonneg (Real.log_natCast_nonneg n) (Real.log_natCast_nonneg z)
  exact (dilation_gain (ones:=ones) hq hq1 hε hgap hpos hv h).not_ge hlt.le
lemma parameters {l u:ℝ} (hl : 4/5≤ l) (hlu:l≤ u)
    (h:u < 1/2+1/(4*l)) :
    ∃ ρ q δ ε:ℝ,4/5 < ρ ∧ ρ < 81/100 ∧ 0 < δ ∧ l < ρ-δ ∧
      u < q ∧ q < 1 ∧ 0 < ε ∧ 4*ε < 1/2+ρ-2*ρ*q:=by
  have hl0 : 0 < l:=by linarith
  have hu0 : 0 < 4*(u-1/2):=by linarith
  have hab:=(lt_div_iff₀ (show 0 < 4*l by positivity)).mp
    (show u-1/2 < 1/(4*l) by linarith)
  have hlo:l < 81/100:=by
    by_contra! he
    nlinarith [mul_le_mul_of_nonneg_right hlu hl0.le]
  have hli:l < 1/(4*(u-1/2)):=(lt_div_iff₀ hu0).mpr (by linarith)
  obtain ⟨ρ,hr,r⟩:=exists_between (lt_min hlo hli)
  obtain ⟨hr1,hr2⟩:=lt_min_iff.mp r
  have hr0 : 0 < ρ:=by linarith
  have hu:u < 1/2+1/(4*ρ):=by
    have h':=(lt_div_iff₀ hu0).mp hr2
    rw [← sub_lt_iff_lt_add',lt_div_iff₀ (by positivity : 0 < 4*ρ)]
    linarith
  obtain ⟨q,hq,hq'⟩:=exists_between hu
  have hmul:=(lt_div_iff₀ (by positivity : 0 < 4*ρ)).mp
    (show q-1/2 < 1/(4*ρ) by linarith)
  have hq1:q < 1:=by
    by_contra! hn
    nlinarith
  refine ⟨ρ,q,(ρ-l)/2,(1/2+ρ-2*ρ*q)/8,?_,hr1,?_,?_,hq,hq1,?_,?_⟩ <;> linarith
end
end A192718
namespace A192718
open Filter
noncomputable section
end
end A192718
namespace A192718
open Filter Finset
noncomputable section
def parityCount (f:PowerSeries (ZMod 2)) (b:Bool) (n:ℕ):ℕ :=
  ((range n).filter fun m => bit7 f m=b).card
lemma parityCount_mono (f:PowerSeries (ZMod 2)) (b:Bool) :
    Monotone (parityCount f b):=by
  intro i j h
  exact card_le_card (filter_subset_filter _ (range_mono h))
lemma parityCount_add (f:PowerSeries (ZMod 2)) (n:ℕ) :
    parityCount f false n + parityCount f true n=n:=by
  have h (b:Bool):b=true ↔ ¬ b=false:=by cases b <;> decide
  unfold parityCount
  simp_rw [h]
  rw [card_filter_add_card_filter_not,card_range]
end
end A192718
namespace A192718
open Finset Filter
noncomputable section
private lemma root_half {B u v s:ℕ} (hB:∃ j:ℕ,B=2^j)
    (hu:Odd u) (hv:Odd v) (heu:B ∣ u^2+s) (hev:B ∣ v^2+s)
    (hc:u%4=v%4) (hf : 2*u/B=2*v/B) (hle:u≤ v):u=v:=by
  obtain ⟨j,hj⟩:=hB
  have hb : 0 < B:=by rw [hj]; positivity
  have hodd:Odd ((v+u)/2):=by
    obtain ⟨a,ha⟩:=hu
    obtain ⟨b,hb'⟩:=hv
    exact ⟨(v+u)/4,by omega⟩
  have hco:B.Coprime ((v+u)/2):=by
    rw [hj]
    exact hodd.coprime_two_left.pow_left _
  have he:(v^2+s)-(u^2+s)=((v+u)/2) * (2*(v-u)):=by
    have hsum:(v+u)/2*2=v+u:=by
      obtain ⟨a,ha⟩:=hu
      obtain ⟨b,hb'⟩:=hv
      omega
    rw [← mul_assoc,hsum,Nat.add_sub_add_right,← Nat.sq_sub_sq]
  have hd:B ∣ 2*(v-u):=hco.dvd_of_dvd_mul_left (he ▸ Nat.dvd_sub hev heu)
  have hsub : 2*(v-u) < B:=by
    have h1:=Nat.div_add_mod (2*u) B
    have h2:=Nat.div_add_mod (2*v) B
    rw [hf] at h1
    have:=Nat.mod_lt (2*v) hb
    omega
  by_contra hne
  exact (not_le.mpr hsub) (Nat.le_of_dvd (by omega) hd)
private lemma pair_cover (S:Finset (ℕ × ℕ)) (U:Finset ℕ) (R:ℕ × ℕ → ℕ → Prop) (d:ℕ)
    (h:∀ k∈S,∃ u∈U,R k u)
    (hf:∀ u∈U,∀ F:Finset (ℕ × ℕ),(∀ k∈F,R k u) → F.card≤ d) :
    S.card≤ U.card * d:=by
  classical
  let F:=fun u => S.filter fun k => R k u
  have sub:S ⊆ U.biUnion F:=by
    intro k hk
    obtain ⟨u,hu,hr⟩:=h k hk
    exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hk,hr⟩⟩
  calc S.card≤(U.biUnion F).card:=card_le_card sub
    _≤∑ u∈U,(F u).card:=card_biUnion_le
    _≤∑ _u∈U,d:=sum_le_sum fun u hu => hf u hu _ fun _ hk => (mem_filter.mp hk).2
    _ = _:=by simp
def PairWitness (B L:ℕ) (p:ℕ × ℕ) (m:ℕ):Prop :=
  ∃ v:ℕ,Odd v ∧ 2*v < B*L ∧ ∃ s:ℕ,p.1*s=16*m+7 ∧ v^2+s=B*p.2
private lemma pair_fibre {B L m:ℕ} (hB:∃ j:ℕ,B=2^j) (S:Finset (ℕ × ℕ))
    (hs:∀ p∈S,PairWitness B L p m) :
    S.card≤(16*m+7).divisors.card * (4*L):=by
  have hb : 0 < B:=by obtain ⟨j,hj⟩:=hB; rw [hj]; positivity
  unfold PairWitness at hs
  choose! v hv using hs
  apply pair_cover S _ (fun p d => p.1=d ∧ Odd (v p) ∧ 2*v p < B*L ∧
    ∃ s:ℕ,p.1*s=16*m+7 ∧ (v p)^2+s=B*p.2)
  · intro p hp
    obtain ⟨s,he,_⟩:=(hv p hp).2.2
    exact ⟨p.1,Nat.mem_divisors.mpr ⟨⟨s,he.symm⟩,by omega⟩,rfl,hv p hp⟩
  intro d hd F hF
  have hdpos:=Nat.pos_of_mem_divisors hd
  rw [← card_range 4,← card_range L,← card_product]
  apply card_le_card_of_injOn (fun p:ℕ × ℕ => ((v p)%4,2*(v p)/B))
  · intro p hp
    have h:=(hF p hp).2.2.1
    rw [mul_comm B] at h
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hb).mpr h)⟩
  · intro p hp q hq he
    obtain ⟨hpd,hpo,_,s,hps,hpB⟩:=hF p hp
    obtain ⟨hqd,hqo,_,t,hqt,hqB⟩:=hF q hq
    rw [hpd] at hps
    rw [hqd] at hqt
    have hst:=Nat.eq_of_mul_eq_mul_left hdpos (hps.trans hqt.symm)
    subst t
    have hc:(v p)%4=(v q)%4:=congrArg Prod.fst he
    have hf : 2*(v p)/B=2*(v q)/B:=congrArg Prod.snd he
    apply Prod.ext (hpd.trans hqd.symm)
    apply Nat.eq_of_mul_eq_mul_left hb
    rw [← hpB,← hqB]
    congr 2
    have h1:B ∣ (v p)^2+s:=⟨_,hpB⟩
    have h2:B ∣ (v q)^2+s:=⟨_,hqB⟩
    rcases le_total (v p) (v q) with h|h
    · exact root_half hB hpo hqo h1 h2 hc hf h
    · exact (root_half hB hqo hpo h2 h1 hc.symm hf.symm h).symm
theorem count_pairs {B L X D:ℕ} (hB:∃ j:ℕ,B=2^j)
    (hD:∀ m < X,(16*m+7).divisors.card≤ D)
    (f:PowerSeries (ZMod 2)) (b:Bool) (S:Finset (ℕ × ℕ))
    (h:∀ p∈S,∃ m < X,bit7 f m=b ∧ PairWitness B L p m) :
    S.card≤ parityCount f b X * (D * (4*L)):=by
  unfold parityCount
  apply pair_cover S _ (PairWitness B L)
  · intro p hp
    obtain ⟨m,hx,hb,hw⟩:=h p hp
    exact ⟨m,mem_filter.mpr ⟨mem_range.mpr hx,hb⟩,hw⟩
  intro m hm F hF
  exact (pair_fibre hB F hF).trans (Nat.mul_le_mul_right _ (hD _ (mem_range.mp (mem_filter.mp hm).1)))
end
end A192718
namespace A192718
open Finset Filter
noncomputable section
lemma small_divisors {η:ℝ} (hη : 0 < η) :
    ∀ᶠ Z:ℕ in atTop,∃ D:ℕ,(D:ℝ)≤(Z:ℝ)^η ∧
      ∀ B≤ Z,∀ m < Z*B^2,(16*m+7).divisors.card≤ D:=by
  obtain ⟨C,hC,h⟩:=divisor_uniform (η/8) (by positivity)
  have lim:Tendsto (fun Z:ℕ => (Z:ℝ)^(η/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < η/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (eventually_ge_atTop C),eventually_ge_atTop 16] with Z hZ h16
  let S:=range (Z^4+1)
  let D:=S.sup (fun n => n.divisors.card)
  refine ⟨D,?_,?_⟩
  · obtain ⟨d,hd,he⟩:=exists_mem_eq_sup (s:=S) ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
      (fun n => n.divisors.card)
    have hp : 0 < Z:=by omega
    have hr : 0 < (Z:ℝ):=by positivity
    have heq:((Z^4:ℕ):ℝ)^(η/8)=(Z:ℝ)^(η/2):=by
      rw [Nat.cast_pow,← Real.rpow_natCast_mul hr.le]
      congr 1
      norm_num
      ring
    have hu:=h (Z^4) d (Nat.one_le_iff_ne_zero.mpr (by positivity)) (Nat.le_of_lt_succ (mem_range.mp hd))
    rw [heq] at hu
    change C≤(Z:ℝ)^(η/2) at hZ
    unfold D
    rw [he]
    exact hu.trans ((mul_le_mul_of_nonneg_right hZ (by positivity)).trans_eq
      (by rw [← Real.rpow_add hr,show η/2+η/2=η by ring]))
  · intro B hB m hm
    apply le_sup (f:=fun n:ℕ => n.divisors.card)
    apply mem_range.mpr
    have hh:Z*B^2≤ Z^3:=by
      rw [show Z^3=Z*Z^2 by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB _)
    have h4 : 16*Z^3≤ Z^4:=by
      rw [show Z^4=Z*Z^3 by ring]
      exact Nat.mul_le_mul_right _ h16
    omega
end
end A192718
end

-- Composite
section
namespace A192718
open UpperHalfPlane
theorem classicalJ_poly_trace_eq (p:ℕ) [Fact p.Prime] (P Q:Polynomial ℂ)
    (h0:IsZeroAtImInfty (fun z : ℍ =>
      heckeTrace p (fun w => P.eval (classicalJ w)) z - Q.eval (classicalJ z))) :
    ∀ z:ℂ,0 < z.im →
      heckeTrace p (fun w => P.eval (classicalJ w)) z=Q.eval (classicalJ z):=by
  let J:=fun w => P.eval (classicalJ w)
  have h:LevelInvariant J:=fun a b c d hd z hz =>
    congrArg P.eval (classicalJ_invariant a b c d hd z hz)
  have hJ (z:ℂ) (hz : 0 < z.im):DifferentiableAt ℂ J z :=
    P.differentiableAt.comp z (classicalJ_holo z hz)
  let R:=fun z => heckeTrace p J z - Q.eval (classicalJ z)
  have hR (z:ℂ) (hz : 0 < z.im):DifferentiableAt ℂ R z:=by
    apply DifferentiableAt.sub
    · unfold heckeTrace
      apply DifferentiableAt.add
      · exact (hJ _ (hecke_pos_mul p z hz)).comp z (by fun_prop)
      · apply DifferentiableAt.fun_sum
        intro b _
        exact (hJ _ (hecke_pos p z hz b.val)).comp z (by fun_prop:DifferentiableAt ℂ (fun x:ℂ => (x+b.val)/p) z)
    · exact Q.differentiableAt.comp z (classicalJ_holo z hz)
  intro z hz
  apply sub_eq_zero.mp
  exact vanish_ST R hR
    (fun w hw => by simp only [R,heckeTrace_S p h w hw,classicalJ_invariant.invert w hw])
    (fun w hw => by
      have ht:classicalJ (w+1)=classicalJ w:=by
        simpa using classicalJ_invariant.translate w hw 1
      simp only [R,heckeTrace_T p h w hw,ht])
    h0 z hz
end A192718
namespace A192718
open Finset
noncomputable section
private lemma traceRootsSum {p:ℕ} [NeZero p] {x:ℂ} (hx:x^p=1) (hne:x≠1) :
    ∑ b:ZMod p,x^b.val=0:=by
  have hval:∀ i:Fin p,((ZMod.finEquiv p) i).val=i.val:=by
    cases p with
    | zero => exact fun i => Fin.elim0 i
    | succ p => exact fun _ => rfl
  rw [← (ZMod.finEquiv p).toEquiv.sum_comp (fun b => x^b.val)]
  simp only [RingEquiv.toEquiv_eq_coe,RingEquiv.coe_toEquiv,hval]
  rw [Fin.sum_univ_eq_sum_range (fun n => x^n)]
  have h:=geom_sum_mul x p
  rw [hx,sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
private lemma traceQMul (p:ℕ) (z:ℂ):qTerm (p*z)=qTerm z ^ p:=by
  unfold qTerm
  rw [← Complex.exp_nat_mul]
  congr 1
  ring
private lemma traceQShift (p:ℕ) (b:ℕ) (z:ℂ) :
    qTerm ((z+b)/p) =
      qTerm (z/p) * Complex.exp (2*Real.pi*Complex.I/p)^b:=by
  unfold qTerm
  rw [← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  ring
private lemma traceQSum (p:ℕ) [NeZero p] (z:ℂ) (n:ℕ) :
    ∑ b:ZMod p,qTerm ((z+b.val)/p)^n =
      if p ∣ n then (p:ℂ) * qTerm z ^ (n/p) else 0:=by
  let ζ:=Complex.exp (2*Real.pi*Complex.I/p)
  have hr:=Complex.isPrimitiveRoot_exp p (NeZero.ne p)
  have he (b:ZMod p) :
      qTerm ((z+b.val)/p)^n=qTerm (z/p)^n * (ζ^n)^b.val:=by
    rw [traceQShift,mul_pow,← pow_mul,← pow_mul,mul_comm b.val]
  simp_rw [he]
  rw [← Finset.mul_sum]
  split
  next h =>
    have hz : ζ^n=1:=(hr.pow_eq_one_iff_dvd n).mpr h
    have he':qTerm (z/p)^n=qTerm z ^ (n/p):=by
      have hc:(p:ℂ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne p)
      calc
        _=(qTerm (z/p)^p)^(n/p):=by rw [← pow_mul,Nat.mul_div_cancel' h]
        _ = _:=by rw [← traceQMul,mul_div_cancel₀ _ hc]
    rw [hz,he']
    simp [ZMod.card,mul_comm]
  next h =>
    have hz:(ζ^n)^p=1:=by
      rw [← pow_mul,mul_comm,pow_mul,show ζ^p=1 from hr.pow_eq_one,one_pow]
    rw [traceRootsSum hz ((hr.pow_eq_one_iff_dvd n).not.mpr h),mul_zero]
private lemma q_polar_sum (p:ℕ) [NeZero p] (z:ℂ) (m:ℕ) :
    ∑ b:ZMod p,(qTerm ((z+b.val)/p)^m)⁻¹ =
      if p ∣ m then (p:ℂ) * (qTerm z ^ (m/p))⁻¹ else 0:=by
  let ζ:=Complex.exp (2*Real.pi*Complex.I/p)
  have hr:=(Complex.isPrimitiveRoot_exp p (NeZero.ne p)).inv
  have he (b:ZMod p) :
      (qTerm ((z+b.val)/p)^m)⁻¹=(qTerm (z/p)^m)⁻¹ * (ζ⁻¹^m)^b.val:=by
    rw [traceQShift,mul_pow,mul_inv]
    congr 1
    rw [← pow_mul,mul_comm b.val,← inv_pow,← pow_mul]
  simp_rw [he]
  rw [← Finset.mul_sum]
  split
  next h =>
    have hz : ζ⁻¹^m=1:=(hr.pow_eq_one_iff_dvd m).mpr h
    have he':qTerm (z/p)^m=qTerm z ^ (m/p):=by
      have hc:(p:ℂ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne p)
      calc
        _=(qTerm (z/p)^p)^(m/p):=by rw [← pow_mul,Nat.mul_div_cancel' h]
        _ = _:=by rw [← traceQMul,mul_div_cancel₀ _ hc]
    rw [hz,he']
    simp [ZMod.card,mul_comm]
  next h =>
    have hz:(ζ⁻¹^m)^p=1:=by
      rw [← pow_mul,mul_comm,pow_mul,show ζ⁻¹^p=1 from hr.pow_eq_one,one_pow]
    rw [traceRootsSum hz ((hr.pow_eq_one_iff_dvd m).not.mpr h),mul_zero]
theorem hecke_fourier_pole (p:ℕ) [NeZero p] (m:ℕ)
    (J:ℂ → ℂ) (c:ℕ → ℤ)
    (h:∀ z:ℂ,0 < z.im →
      HasSum (fun n:ℕ => (c n:ℂ) * qTerm z ^ n) (J z - (qTerm z ^ m)⁻¹))
    (z:ℂ) (hz : 0 < z.im) :
    HasSum (fun n:ℕ => (heckeCoeffInt p c n:ℂ) * qTerm z ^ n)
      (heckeTrace p J z - (qTerm z ^ (p*m))⁻¹ -
        (if p ∣ m then (p:ℂ) * (qTerm z ^ (m/p))⁻¹ else 0)):=by
  have hp0 : 0 < p:=Nat.pos_of_ne_zero (NeZero.ne p)
  have hi:Function.Injective (fun n:ℕ => p*n) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left hp0 he
  have h1:HasSum (fun n:ℕ => (if p ∣ n then (c (n/p):ℂ) else 0) * qTerm z ^ n)
      (J (p*z) - (qTerm z ^ (p*m))⁻¹):=by
    rw [pow_mul,← traceQMul]
    apply hi.hasSum_iff _ |>.mp
    · apply (h (p*z) (by simp; positivity)).congr_fun
      intro n
      simp [traceQMul,pow_mul,Nat.mul_div_cancel_left _ hp0]
    · intro n hn
      have hnd:¬p ∣ n:=fun ⟨k,e⟩ => hn ⟨k,e.symm⟩
      rw [if_neg hnd,zero_mul]
  have hraw:HasSum (fun n:ℕ => ∑ b:ZMod p,(c n:ℂ) * qTerm ((z+b.val)/p) ^ n)
      (∑ b:ZMod p,(J ((z+b.val)/p) - (qTerm ((z+b.val)/p)^m)⁻¹)):=by
    refine hasSum_sum (fun (b:ZMod p) _ => h ((z+b.val)/p) ?_)
    rw [Complex.div_natCast_im,Complex.add_im,Complex.natCast_im,add_zero]
    exact div_pos hz (by exact_mod_cast hp0)
  rw [sum_sub_distrib,q_polar_sum] at hraw
  have h2:HasSum (fun n:ℕ => (p:ℂ) * (c (p*n):ℂ) * qTerm z ^ n)
      ((∑ b:ZMod p,J ((z+b.val)/p)) - (if p ∣ m then (p:ℂ) * (qTerm z ^ (m/p))⁻¹ else 0)):=by
    have hl:=hi.hasSum_iff (f:=fun n:ℕ => ∑ b:ZMod p,(c n:ℂ) * qTerm ((z+b.val)/p) ^ n)
      (a:=(∑ b:ZMod p,J ((z+b.val)/p)) - (if p ∣ m then (p:ℂ) * (qTerm z ^ (m/p))⁻¹ else 0))
      (fun n hn => by
        have hnd:¬p ∣ n:=fun ⟨k,e⟩ => hn ⟨k,e.symm⟩
        rw [← Finset.mul_sum,traceQSum,if_neg hnd,mul_zero])
    apply (hl.mpr hraw).congr_fun
    intro n
    simp only [Function.comp_apply,← Finset.mul_sum,traceQSum,if_pos (dvd_mul_right p n),
      Nat.mul_div_cancel_left _ hp0]
    ring
  rw [heckeTrace,add_sub_right_comm,add_sub_assoc]
  apply (h1.add h2).congr_fun
  intro n
  simp [heckeCoeffInt,add_mul]
end
end A192718
namespace A192718.Split
noncomputable section
private def P (m:ℕ):Polynomial ℤ :=
  if m=1 then Polynomial.X else
    (faber_exists integralJ integralJ_order integralJ_pole m).choose
private lemma principal (m:ℕ) (n:ℤ) (hn:n≤0) :
    (Polynomial.aeval integralJ (P m)).coeff n=if n = -(m:ℤ) then 1 else 0:=by
  rw [P]
  split
  next h =>
    subst m
    rw [Polynomial.aeval_X,Nat.cast_one]
    by_cases he:n = -1
    · rw [if_pos he,he,integralJ_pole]
    rw [if_neg he]
    by_cases hz:n=0
    · subst n; exact integralJ_zero
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [integralJ_order]; omega)
  exact (faber_exists integralJ integralJ_order integralJ_pole m).choose_spec n hn
private def C (m n:ℕ):ℤ:=(Polynomial.aeval integralJ (P m)).coeff n
private def TraceRec:Prop :=
  ∀ p m n:ℕ,p.Prime → 0 < m →
    C (p*m) n + (if p ∣ m then (p:ℤ) * C (m/p) n else 0) =
      (if p ∣ n then C m (n/p) else 0) + (p:ℤ) * C m (p*n)
private def Q (m:ℕ):=(P m).map (Int.castRingHom ℂ)
private lemma faber_sum (m:ℕ) (hm : 0 < m) (z:ℂ) (hz : 0 < z.im) :
    HasSum (fun n:ℕ => (C m n:ℂ) * qTerm z ^ n)
      ((Q m).eval (classicalJ z) - (qTerm z ^ m)⁻¹):=by
  apply faber_eval integralJ integralJ_order integralJ_pole m hm (P m) (principal m)
    (qTerm z) (classicalJ z) (Complex.exp_ne_zero _)
  simpa only [integralJ_regular] using classicalJ_hasSum z hz
private lemma c_zero (m:ℕ) (hm : 0 < m):C m 0=0:=by
  rw [C,Nat.cast_zero,principal m 0 le_rfl,if_neg (by omega)]
private theorem recurrence:TraceRec:=by
  intro p m n hp hm
  have:Fact p.Prime:=⟨hp⟩
  have hp0:=hp.pos
  have hpm : 0 < p*m:=by positivity
  let J:=fun z => (Q m).eval (classicalJ z)
  let U:=Q (p*m) + (if p ∣ m then Polynomial.C (p:ℂ) * Q (m/p) else 0)
  let a:=fun n => C (p*m) n + (if p ∣ m then (p:ℤ) * C (m/p) n else 0)
  let b:=heckeCoeffInt p (C m)
  let poles:=fun z => (qTerm z ^ (p*m))⁻¹ +
      (if p ∣ m then (p:ℂ) * (qTerm z ^ (m/p))⁻¹ else 0)
  let H:=fun z => U.eval (classicalJ z) - poles z
  let T:=fun z => heckeTrace p J z - poles z
  have hb (z:ℂ) (hz : 0 < z.im) :
      HasSum (fun n:ℕ => (b n:ℂ) * qTerm z ^ n) (T z):=by
    unfold T poles
    rw [← sub_sub]
    exact hecke_fourier_pole p m J (C m) (faber_sum m hm) z hz
  have ha (z:ℂ) (hz : 0 < z.im) :
      HasSum (fun n:ℕ => (a n:ℂ) * qTerm z ^ n) (H z):=by
    have h:=faber_sum _ hpm z hz
    by_cases hd:p ∣ m
    · have hmp:=Nat.div_pos (Nat.le_of_dvd hm hd) hp0
      have h':=h.add ((faber_sum _ hmp z hz).mul_left (p:ℂ))
      simp only [H,U,a,poles,if_pos hd,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
        Int.cast_add,Int.cast_mul,Int.cast_natCast,add_mul,mul_assoc]
      rw [show ∀ x y u v:ℂ,x+p*y-(u+p*v)=(x-u)+p*(y-v) by intros; ring]
      exact h'
    · simpa only [H,U,a,poles,if_neg hd,add_zero] using h
  have ha0:a 0=0:=by
    unfold a
    rw [c_zero _ hpm,zero_add]
    split
    next hd => rw [c_zero _ (Nat.div_pos (Nat.le_of_dvd hm hd) hp0),mul_zero]
    rfl
  have hb0:b 0=0:=by simp [b,heckeCoeffInt,c_zero m hm]
  let R:=fun z => heckeTrace p J z - U.eval (classicalJ z)
  have hR (z:ℂ) (hz : 0 < z.im) :
      HasSum (fun n:ℕ => ((b n - a n:ℤ):ℂ) * qTerm z ^ n) (R z):=by
    simpa only [T,H,R,Int.cast_sub,sub_mul,sub_sub_sub_cancel_right]
      using (hb z hz).sub (ha z hz)
  have h0:=isZeroAtImInfty_q (fun n => b n - a n) R hR (by simp [ha0,hb0])
  have he:=classicalJ_poly_trace_eq p (Q m) U h0
  apply unique_q a b T _ hb n
  intro z hz
  unfold T J
  rw [he z hz]
  exact ha z hz
private lemma step_power (h:TraceRec) (p a:ℕ) (hp:p.Prime) (ha : 0 < a)
    (hna:¬p ∣ a) (i n:ℕ) :
    C (p^(i+1)*a) n=(p:ℤ)^(i+1) * C a (p^(i+1)*n) +
      (if p ∣ n then C (p^i*a) (n/p) else 0):=by
  induction i generalizing n with
  | zero =>
    have e:=h p a n hp ha
    rw [if_neg hna,add_zero] at e
    simpa only [zero_add,pow_zero,one_mul,pow_one,add_comm] using e
  | succ i ih =>
    have hp0:=hp.pos
    have e:=h p (p^(i+1)*a) n hp (by positivity)
    have he:p^(i+1)*a=p*(p^i*a):=by ring
    rw [if_pos (show p ∣ p^(i+1)*a by rw [he]; exact dvd_mul_right _ _),
      show p^(i+1)*a/p=p^i*a by rw [he,Nat.mul_div_cancel_left _ hp0],
      ih (p*n),if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hp0] at e
    rw [show p^(i+1+1)*a=p*(p^(i+1)*a) by ring,
      show p^(i+1+1)*n=p^(i+1)*(p*n) by ring]
    linear_combination e
private lemma coprime_int (h:TraceRec) (d s:ℕ) (hd : 0 < d) (hc:Nat.Coprime d s) :
    C d s=d * integralJ.coeff ((d*s:ℕ):ℤ):=by
  induction d using Nat.recOnPrimePow generalizing s with
  | zero => omega
  | one => simp [C,P]
  | prime_pow_mul a p i hp hna hi ih =>
    obtain ⟨j,rfl⟩:∃ j,i=j+1:=⟨i-1,by omega⟩
    have ha:=Nat.pos_of_mul_pos_left hd
    obtain ⟨hs,has⟩:=Nat.coprime_mul_iff_left.mp hc
    have hps:¬p ∣ s:=by
      have ht:=hs.of_dvd_left (dvd_pow_self p (show j+1≠0 by omega))
      exact hp.coprime_iff_not_dvd.mp ht
    have ht:=(hp.coprime_iff_not_dvd.mpr hna).symm
    have he:=ih (p^(j+1)*s) ha ((ht.pow_right _).mul_right has)
    rw [step_power h p a hp ha hna,if_neg hps,add_zero,he,
      show a*(p^(j+1)*s)=p^(j+1)*a*s by ring]
    simp only [Nat.cast_mul,Nat.cast_pow,mul_assoc]
theorem kernel_coprime (d s:ℕ) (hd:d%8=1)
    (hns:¬ IsSquare d) (hc:Nat.Coprime d s) :
    k d s=if d*s%16=7 then jCoeff ((d*s:ℕ):ℤ) else 0:=by
  have he:faberSeries (d/8)=reduceLaurent (Polynomial.aeval integralJ (P d)):=by
    apply unique_principal (faber_mem _)
    · rw [← integralJ_reduce]
      exact reduceLaurent_adjoin _ _
    intro n hn
    rw [faber_negative _ n hn,show 8*((d/8:ℕ):ℤ)+1=(d:ℤ) by omega,
      reduceLaurent_coeff,principal d n hn,Int.cast_ite,Int.cast_one,Int.cast_zero]
  rw [kernel_faber d s hd hns,he,reduceLaurent_coeff]
  have hc':(d:ZMod 2)=1:=by
    apply ZMod.val_injective 2
    rw [ZMod.val_natCast,ZMod.val_one]
    omega
  have hh:=coprime_int recurrence d s (by omega) hc
  unfold C at hh
  rw [hh,Int.cast_mul,Int.cast_natCast,hc',one_mul,integralJ_mod]
end
end A192718.Split
end

-- Column
section
namespace A192718.Split
open Finset
theorem column_witness (f:PowerSeries (ZMod 2)) (hf:Sigma*f=1) (b:Bool)
    (j ℓ d L Z:ℕ) (hj : 0 < j) (hl : ℓ.Prime) (ho : ℓ%2=1) (hd : 0 < d)
    (hx:d*(2^j*ℓ)≤ Z*(2^j)^2) (hL : 4*(2^j*ℓ)≤(2^j*L)^2)
    (hrd:d%8=1) (hns:¬ IsSquare d)
    (hc:∀ s∈(range (2^j*ℓ+1)).filter (fun s => 0 < s ∧ oddSq (2^j*ℓ-s)),
      Nat.Coprime d s)
    (hm:(∑ t∈(range (d+1)).filter (fun t => 0 < t ∧ oddSq (d-2^j*t)),k ℓ t) ≠
      ∑ s∈(range (2^j*ℓ+1)).filter (fun s => 0 < s ∧ oddSq (2^j*ℓ-s)),
        (if d*s%16=7 ∧ b=false then (1:ZMod 2) else 0)) :
    ∃ m:ℕ,m < Z*(2^j)^2 ∧ bit7 f m=b ∧ PairWitness (2^j) L (d,ℓ) m:=by
  by_contra h
  apply hm
  rw [dilation j ℓ d hj hl ho hd]
  apply sum_congr rfl
  intro s hs
  rw [kernel_coprime d s hrd hns (hc s hs)]
  by_cases he:d*s%16=7
  · rw [if_pos he,j_index f hf _ he]
    obtain ⟨hr,hp,hu,hq⟩:=mem_filter.mp hs
    have hs':=mem_range.mp hr
    let v:=(2^j*ℓ-s).sqrt
    have hv:v^2+s=2^j*ℓ:=by unfold v; omega
    have hv':Odd v:=by
      rw [Nat.odd_iff]
      have hm:v^2%2=1:=by unfold v; rw [hq]; exact hu
      rw [pow_two,Nat.mul_mod] at hm
      by_contra h0
      rw [show v%2=0 by omega] at hm
      norm_num at hm
    have hlt : 2*v < 2^j*L:=by
      by_contra! hn
      have hh:=hL.trans (Nat.pow_le_pow_left hn 2)
      rw [mul_pow] at hh
      norm_num at hh
      omega
    have hds:=(Nat.mul_le_mul_left d (show s≤2^j*ℓ by omega)).trans hx
    have hne:bit7 f (d*s/16)≠b:=by
      intro heq
      apply h
      exact ⟨d*s/16,by omega,heq,v,hv',hlt,s,by change d*s = _; omega,hv⟩
    unfold bit7 at hne
    cases b <;> simp [he] at hne ⊢
    · exact (show ∀ x:ZMod 2,x≠0 → x=1 by decide) _ hne
    · exact hne
  · simp [he]
end A192718.Split
namespace A192718.Split
open Finset Filter
def discrepancy (b:Bool) (B L Z:ℕ) (p:ℕ × ℕ):Prop :=
  let d:=p.1
  let ℓ:=p.2
  1 < B ∧ ℓ.Prime ∧ ℓ%2=1 ∧ 0 < d ∧ d*(B*ℓ)≤ Z*B^2 ∧
  4*(B*ℓ)≤(B*L)^2 ∧ d%8=1 ∧ ¬ IsSquare d ∧
  (∀ s∈(range (B*ℓ+1)).filter (fun s => 0 < s ∧ oddSq (B*ℓ-s)),Nat.Coprime d s) ∧
  (∑ t∈(range (d+1)).filter (fun t => 0 < t ∧ oddSq (d-B*t)),k ℓ t) ≠
      ∑ s∈(range (B*ℓ+1)).filter (fun s => 0 < s ∧ oddSq (B*ℓ-s)),
        (if d*s%16=7 ∧ b=false then (1:ZMod 2) else 0)
end A192718.Split
end

-- Baseline
section
namespace A192718.Split
open Finset
noncomputable section
theorem sparse_inputs (f:PowerSeries (ZMod 2)) (hf:Sigma*f=1)
    (c:Bool) (U Z D:ℕ) (hu:U≤ Z)
    (hD:∀ n:ℕ,0 < n → n≤16*Z → n.divisors.card≤ D) :
    ∃ E:Finset (ℕ × ℕ),E.card≤(parityCount f c Z + U)*D ∧
      ∀ ℓ t:ℕ,ℓ.Prime → ℓ%8=1 → 0 < t → t≤ U → ℓ*t≤ Z →
        (ℓ,t) ∉ E → k ℓ t=if ℓ*t%16=7 ∧ c=false then 1 else 0:=by
  let M:=(range Z).filter fun m => bit7 f m=c
  let F:=fun m:ℕ => (16*m+7).divisors.image fun r => (r,(16*m+7)/r)
  let G:=fun t:ℕ => t.divisors.image fun r => (r,t)
  refine ⟨M.biUnion F ∪ (Ioc 0 U).biUnion G,?_,?_⟩
  · have hF:(M.biUnion F).card≤ M.card*D:=calc
      _≤∑ m∈M,(F m).card:=card_biUnion_le
      _≤∑ _m∈M,D:=by
        apply sum_le_sum
        intro m hm
        have hm':=mem_range.mp (mem_filter.mp hm).1
        exact card_image_le.trans (hD _ (by omega) (by omega))
      _ = _:=by simp
    have hG:((Ioc 0 U).biUnion G).card≤ U*D:=calc
      _≤∑ t∈Ioc 0 U,(G t).card:=card_biUnion_le
      _≤∑ _t∈Ioc 0 U,D:=by
        apply sum_le_sum
        intro t ht
        obtain ⟨ht',htu⟩:=mem_Ioc.mp ht
        exact card_image_le.trans (hD t ht' (by omega))
      _ = _:=by simp
    rw [add_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add hF hG)
  · intro ℓ t hl hr ht htu hlt hn
    have hco : ℓ.Coprime t:=by
      apply hl.coprime_iff_not_dvd.mpr
      intro he
      apply hn
      exact mem_union_right _ (mem_biUnion.mpr ⟨t,mem_Ioc.mpr ⟨ht,htu⟩,
        mem_image.mpr ⟨ℓ,Nat.mem_divisors.mpr ⟨he,ht.ne'⟩,rfl⟩⟩)
    rw [kernel_coprime ℓ t hr hl.not_isSquare hco]
    by_cases he : ℓ*t%16=7
    · rw [if_pos he,j_index f hf _ he]
      have hne:bit7 f (ℓ*t/16)≠c:=by
        intro hc
        apply hn
        apply mem_union_left
        refine mem_biUnion.mpr ⟨ℓ*t/16,mem_filter.mpr ⟨mem_range.mpr (by omega),hc⟩,?_⟩
        unfold F
        rw [show 16*(ℓ*t/16)+7 = ℓ*t by omega]
        exact mem_image.mpr ⟨ℓ,Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,by omega⟩,
          by rw [Nat.mul_div_cancel_left t hl.pos]⟩
      unfold bit7 at hne
      simp only [he,true_and]
      exact (show ∀ x:ZMod 2,∀ b:Bool,decide (x≠0)≠b →
        x=if b=false then 1 else 0 by decide) _ _ hne
    · simp [he]
def baselinePair (c b:Bool) (B L Z U:ℕ) (p:ℕ × ℕ):Prop :=
  let d:=p.1
  let ℓ:=p.2
  1 < B ∧ ℓ.Prime ∧ ℓ%8=1 ∧ 0 < d ∧ d≤ B*U ∧ ℓ*U≤ Z ∧
  4*(B*ℓ)≤(B*L)^2 ∧ d%8=1 ∧ ¬ IsSquare d ∧
  (∀ s∈(range (B*ℓ+1)).filter (fun s => 0 < s ∧ oddSq (B*ℓ-s)),Nat.Coprime d s) ∧
  (∑ t∈(range (d+1)).filter (fun t => 0 < t ∧ oddSq (d-B*t)),
    (if ℓ*t%16=7 ∧ c=false then (1:ZMod 2) else 0)) ≠
      ∑ s∈(range (B*ℓ+1)).filter (fun s => 0 < s ∧ oddSq (B*ℓ-s)),
        (if d*s%16=7 ∧ b=false then (1:ZMod 2) else 0)
theorem baseline_transfer (f:PowerSeries (ZMod 2)) (hf:Sigma*f=1)
    (c b:Bool) (B L Z U D:ℕ) (hu:U≤ Z)
    (hD:∀ n:ℕ,0 < n → n≤16*Z → n.divisors.card≤ D)
    (S:Finset (ℕ × ℕ)) (hS:∀ p∈S,baselinePair c b B L Z U p) :
    ∃ T ⊆ S,S.card≤ T.card + (parityCount f c Z + U)*D*(B*U).sqrt ∧
      ∀ p∈T,discrepancy b B L Z p:=by
  obtain ⟨E,hE,hk⟩:=sparse_inputs f hf c U Z D hu hD
  let W:=(B*U).sqrt
  let A:=(E ×ˢ Ioc 0 W).image fun p => (B*p.1.2+p.2^2,p.1.1)
  refine ⟨S \ A,sdiff_subset,?_,?_⟩
  · have ha:A.card≤ E.card*W:=by
      apply card_image_le.trans
      simp
    rw [← card_sdiff_add_card_inter S A]
    exact Nat.add_le_add_left ((card_le_card inter_subset_right).trans
      (ha.trans (Nat.mul_le_mul_right W hE))) _
  · rintro ⟨d,ℓ⟩ hp
    obtain ⟨hs,hn⟩:=mem_sdiff.mp hp
    obtain ⟨hb,hl,ho,hd,hdu,hlu,hL,hrd,hns,hcop,hm⟩:=hS (d,ℓ) hs
    have hx:d*(B*ℓ)≤ Z*B^2:=calc
      _≤ B*U*(B*ℓ):=Nat.mul_le_mul_right _ hdu
      _ = ℓ*U*B^2:=by ring
      _≤ Z*B^2:=Nat.mul_le_mul_right _ hlu
    refine ⟨hb,hl,by omega,hd,hx,hL,hrd,hns,hcop,?_⟩
    intro he
    apply hm
    refine Eq.trans (sum_congr rfl ?_) he
    intro t ht
    obtain ⟨_,ht',hu1,hu2⟩:=mem_filter.mp ht
    change (d-B*t).sqrt^2=d-B*t at hu2
    have htu:t≤ U:=Nat.le_of_mul_le_mul_left (by omega:B*t≤ B*U) (by omega)
    apply (hk ℓ t hl ho ht' htu ((Nat.mul_le_mul_left ℓ htu).trans hlu) _).symm
    intro htE
    apply hn
    have hh:(d-B*t).sqrt∈Ioc 0 W :=
      mem_Ioc.mpr ⟨Nat.sqrt_pos.mpr (by omega),Nat.sqrt_le_sqrt (by omega:d-B*t≤ B*U)⟩
    refine mem_image.mpr ⟨((ℓ,t),(d-B*t).sqrt),mem_product.mpr ⟨htE,hh⟩,?_⟩
    exact Prod.ext (by change B*t+(d-B*t).sqrt^2=d; omega) rfl
open Filter
lemma baseline_divisors {ε:ℝ} (hε : 0 < ε) :
    ∀ᶠ Z:ℕ in atTop,∃ D:ℕ,(D:ℝ)≤(Z:ℝ)^ε ∧
      ∀ n:ℕ,0 < n → n≤16*Z → n.divisors.card≤ D:=by
  obtain ⟨C,hC,h⟩:=divisor_uniform (ε/2) (by positivity)
  have lim:Tendsto (fun Z:ℕ => (Z:ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ε/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (eventually_ge_atTop (C*16^(ε/2))),eventually_ge_atTop 1]
    with Z hZ hz
  let R:=range (16*Z+1)
  refine ⟨R.sup (fun n => n.divisors.card),?_,?_⟩
  · obtain ⟨d,hd,he⟩:=exists_mem_eq_sup (s:=R) ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
      (fun n => n.divisors.card)
    rw [he]
    have ht:=h (16*Z) d (by omega) (Nat.le_of_lt_succ (mem_range.mp hd))
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity),← mul_assoc] at ht
    refine ht.trans ((mul_le_mul_of_nonneg_right hZ (by positivity)).trans_eq ?_)
    rw [← Real.rpow_add (by positivity : 0 < (Z:ℝ)),show ε/2+ε/2=ε by ring]
  · exact fun n _ hn => le_sup (f:=fun n:ℕ => n.divisors.card)
      (mem_range.mpr (Nat.lt_succ_of_le hn))
end
end A192718.Split
end

-- Supply
section
namespace A192718.Split
open Finset
theorem short_faber (B d:ℕ) (hB : 2308 < B) (hd:∃ j:ℕ,B=2^j)
    (ho:d%2=1) (hl:d < B^3) :
    ∃ L:Finset ℕ,B/32≤ L.card ∧ ∀ m∈L,
      0 < m ∧ m≤384*B^2 ∧ (d*m)%16=7 ∧
      (Nat.Coprime d m → jCoeff ((d*m:ℕ):ℤ)≠0):=by
  let S:=orbit8 B d
  let u:=reduceLaurent (Polynomial.aeval integralJ (P d))
  let F:=fun b => residuePart B b u
  let G:=fun b => binaryJ^(B^2)*F b
  have hu:u∈Algebra.adjoin (ZMod 2) {binaryJ}:=by
    rw [← integralJ_reduce]
    exact reduceLaurent_adjoin _ _
  have hp (n:ℤ) (hn:n≤0):u.coeff n=if n = -(d:ℤ) then 1 else 0:=by
    unfold u
    rw [reduceLaurent_coeff,principal d n hn,Int.cast_ite,
      Int.cast_one,Int.cast_zero]
  obtain ⟨hconj,hint⟩:=theta_descent B d hB hd ho u hu
  have hj:binaryJ≠0:=by
    intro he
    have:=binaryJ_order
    simp [he] at this
  have hn:∃ b∈S,G b≠0:=by
    obtain ⟨b,hb,hmod⟩:=polar_member B d hB hd
    refine ⟨b,hb,mul_ne_zero (pow_ne_zero _ hj) ?_⟩
    have hm:(F b).coeff (-(d:ℤ))≠0:=by
      change (if -(d:ℤ) % (B:ℤ)=b then u.coeff (-(d:ℤ)) else 0)≠0
      rw [if_pos hmod,hp _ (by omega),if_pos rfl]
      exact one_ne_zero
    intro h
    rw [h,HahnSeries.coeff_zero] at hm
    contradiction
  obtain ⟨hg,hk⟩:=conjugate_product binaryJ S G hconj hn
  have hnz:∀ b∈S,F b≠0:=fun b hb => right_ne_zero_of_mul (hg b hb)
  have poly:=norm_descent (k:=ZMod 2) binaryJ _ (scaled_integral S G hint) hk
  have val:=norm_orders S F binaryJ binaryJ_order (B^2) hnz poly
  let w:=fun b => (F b).order
  have modw (b:ℕ) (hb:b∈S):w b % (B:ℤ)=b:=(part_first (hnz b hb)).1
  let E:=S.image w
  have hs:(∑ e∈E,e)≤(B:ℤ)^3:=by
    have hinj:Set.InjOn w S:=by
      intro a ha b hb e
      have z:=modw a ha
      rw [e,modw b hb] at z
      omega
    unfold E
    rw [Finset.sum_image hinj]
    have le:S.card≤ B:=(card_filter_le _ _).trans (card_range B).le
    apply val.trans
    push_cast
    calc (S.card:ℤ) * (B:ℤ)^2≤ B * (B:ℤ)^2:=by gcongr
         _ = _:=by ring
  have hne (e:ℤ) (he:e∈E):u.coeff e≠0:=by
    obtain ⟨b,hb,rfl⟩:=mem_image.mp he
    exact (part_first (hnz b hb)).2
  have h16 : 16 ∣ B:=by
    obtain ⟨j,hj⟩:=hd
    rw [hj]
    have hj4 : 4≤ j:=by
      by_contra! h
      have:=Nat.pow_le_pow_right (by decide : 0 < 2) h.le
      omega
    exact Nat.pow_dvd_pow 2 hj4
  have hcov:=theta_coverage E B d ho h16 (by
    intro b hb he
    have hz:=target_member B d b hb he
    exact ⟨w b,mem_image_of_mem _ hz,modw b hz⟩)
  have hc:=theta_trim E B d (B^3) hB hl le_rfl hs (by
    intro e he hn
    have h:=hne e he
    rw [hp e (by omega)] at h
    left
    exact of_not_not fun hz => h (if_neg hz)) hcov
  let T:=(E.filter fun e => 0 < e ∧ (d * e.toNat)%16=7).filter fun e => e.toNat≤384*B^2
  refine ⟨T.image Int.toNat,?_,?_⟩
  · refine hc.trans (le_of_eq (card_image_of_injOn ?_).symm)
    intro e he f hf hef
    have hp1:=(mem_filter.mp (mem_filter.mp he).1).2.1
    have hp2:=(mem_filter.mp (mem_filter.mp hf).1).2.1
    omega
  · intro m hm
    obtain ⟨e,he,rfl⟩:=mem_image.mp hm
    obtain ⟨hem,hb⟩:=mem_filter.mp he
    obtain ⟨he,hpos,hmod⟩:=mem_filter.mp hem
    refine ⟨by omega,hb,hmod,?_⟩
    intro hco
    have h:=hne e he
    have hh:=coprime_int recurrence d e.toNat (by omega) hco
    unfold C at hh
    have hc':(d:ZMod 2)=1:=by
      apply ZMod.val_injective 2
      rw [ZMod.val_natCast,ZMod.val_one]
      omega
    rw [Int.toNat_of_nonneg hpos.le] at hh
    unfold u at h
    rw [reduceLaurent_coeff,hh,Int.cast_mul,Int.cast_natCast,hc',one_mul,integralJ_mod] at h
    exact h
private lemma discard (B p:ℕ) (hp : 98304*B < p) (L:Finset ℕ)
    (hL:∀ m∈L,m≤384*B^2) :
    (L.filter fun m => p ∣ m).card≤ B/256 + 1:=by
  rw [← card_range (B/256+1)]
  apply card_le_card_of_injOn (fun m:ℕ => m/p)
  · intro m hm
    have hm':=hL _ (mem_filter.mp hm).1
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have aux:=Nat.mul_le_mul (show B≤256*(B/256+1) by omega)
      (show 98304*B≤ p by omega)
    nlinarith [Nat.mul_lt_mul_of_pos_left hp (show 0 < B/256+1 by omega),
      Nat.mul_le_mul_right (98304*B) (show B≤256*(B/256+1) by omega)]
  · intro m hm n hn he
    change m/p=n/p at he
    rw [← Nat.mul_div_cancel' (mem_filter.mp hm).2,he,
      Nat.mul_div_cancel' (mem_filter.mp hn).2]
private lemma auxiliary (B ℓ r:ℕ) (hB : 2308 < B) (hd:∃ j:ℕ,B=2^j)
    (hl : ℓ.Prime) (ho : ℓ%8=1) (hr:r.Prime) (hne : ℓ≠r)
    (hlb : 98304*B < ℓ) (hrb : 98304*B < r) (hu : ℓ*r < B^3) :
    ∃ D:Finset ℕ,B/64≤ D.card ∧ ∀ t∈D,k ℓ t=1 ∧
      ∃ m:ℕ,0 < m ∧ m≤384*B^2 ∧ t=r*m:=by
  have hodd:(ℓ*r)%2=1:=by
    rw [Nat.mul_mod,show ℓ%2=1 by omega,show r%2=1 from hr.eq_two_or_odd.resolve_left (by omega)]
  obtain ⟨L,hcard,hL⟩:=short_faber B (ℓ*r) hB hd hodd hu
  let T:=L \ ((L.filter fun m => ℓ ∣ m) ∪ (L.filter fun m => r ∣ m))
  refine ⟨T.image (fun m => r*m),?_,?_⟩
  · rw [card_image_of_injOn (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hr.pos h)]
    have hf:∀ m∈L,m≤384*B^2:=fun m hm => (hL m hm).2.1
    have ht:L.card - ((L.filter fun m => ℓ ∣ m) ∪ (L.filter fun m => r ∣ m)).card≤ T.card :=
      le_card_sdiff _ _
    have he:=(card_union_le _ _).trans
      (Nat.add_le_add (discard B ℓ hlb L hf) (discard B r hrb L hf))
    omega
  · intro t ht
    obtain ⟨m,hm,rfl⟩:=mem_image.mp ht
    obtain ⟨hm,hno⟩:=mem_sdiff.mp hm
    have hlm:=hl.coprime_iff_not_dvd.mpr
      (show ¬ℓ ∣ m from fun h => hno (mem_union_left _ (mem_filter.mpr ⟨hm,h⟩)))
    have hrm:=hr.coprime_iff_not_dvd.mpr
      (show ¬r ∣ m from fun h => hno (mem_union_right _ (mem_filter.mpr ⟨hm,h⟩)))
    obtain ⟨hm0,hmb,hmod,hc⟩:=hL _ hm
    refine ⟨?_,m,hm0,hmb,rfl⟩
    rw [kernel_coprime ℓ _ ho hl.not_isSquare
      (((Nat.coprime_primes hl hr).mpr hne).mul_right hlm),← mul_assoc,if_pos hmod]
    exact (show ∀ x:ZMod 2,x≠0 → x=1 by decide) _ (hc (hlm.mul_left hrm))
private lemma overlaps (B t:ℕ) (R:Finset ℕ)
    (hR:∀ r∈R,Nat.Prime r ∧ 98304*B < r ∧
      ∃ m:ℕ,0 < m ∧ m≤384*B^2 ∧ t=r*m):R.card≤2:=by
  by_cases hn:R.Nonempty
  · obtain ⟨r,hr⟩:=hn
    obtain ⟨hp,_,m,hm,hb,rfl⟩:=hR _ hr
    have hf:∀ p∈R.erase r,Nat.Prime p ∧ 98304*B < p ∧ p ∣ m:=by
      intro p h
      obtain ⟨hne,hpr⟩:=mem_erase.mp h
      obtain ⟨pp,hl,a,_,_,ha⟩:=hR _ hpr
      refine ⟨pp,hl,(pp.dvd_mul.mp (show p ∣ r*m from ⟨a,ha⟩)).resolve_left ?_⟩
      exact fun hd => hne ((Nat.prime_dvd_prime_iff_eq pp hp).mp hd)
    have h1:(R.erase r).card≤1:=by
      apply card_le_one.mpr
      intro p hp q hq
      obtain ⟨pp,hp',hpd⟩:=hf _ hp
      obtain ⟨qp,hq',hqd⟩:=hf _ hq
      by_contra hne
      have hh:=Nat.le_of_dvd hm
        (((Nat.coprime_primes pp qp).mpr hne).mul_dvd_of_dvd_of_dvd hpd hqd)
      nlinarith [Nat.mul_lt_mul_of_lt_of_lt hp' hq']
    rw [card_erase_of_mem hr] at h1
    omega
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
  decide
theorem row_supply (B ℓ U:ℕ) (R:Finset ℕ) (hB : 2308 < B)
    (hd:∃ j:ℕ,B=2^j) (hl : ℓ.Prime) (ho : ℓ%8=1) (hlb : 98304*B < ℓ)
    (hR:∀ r∈R,Nat.Prime r ∧ ℓ≠r ∧ 98304*B < r ∧ ℓ*r < B^3 ∧ r*(384*B^2)≤ U) :
    R.card * (B/64)≤2 * ((Ioc 0 U).filter fun t => k ℓ t=1).card:=by
  classical
  have aux (r:ℕ) (hr:r∈R):=auxiliary B ℓ r hB hd hl ho (hR _ hr).1
    (hR _ hr).2.1 hlb (hR _ hr).2.2.1 (hR _ hr).2.2.2.1
  choose! D hD using aux
  let S:=(Ioc 0 U).filter fun t => k ℓ t=1
  have hsub (r:ℕ) (hr:r∈R):D r ⊆ S:=by
    intro t ht
    obtain ⟨he,m,hm,hb,rfl⟩:=(hD r hr).2 t ht
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos (hR _ hr).1.pos hm,
      (Nat.mul_le_mul_left r hb).trans (hR _ hr).2.2.2.2⟩,he⟩
  calc
    _=∑ _r∈R,B/64:=by simp
    _≤∑ r∈R,(D r).card:=sum_le_sum fun r hr => (hD r hr).1
    _=∑ r∈R,∑ t∈S,if t∈D r then 1 else (0:ℕ):=by
      apply sum_congr rfl
      intro r hr
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hsub r hr)]
      simp
    _=∑ t∈S,(R.filter fun r => t∈D r).card:=by
      rw [sum_comm]
      simp
    _≤∑ _t∈S,2:=by
      apply sum_le_sum
      intro t _
      apply overlaps B t
      intro r hr
      obtain ⟨hr,ht⟩:=mem_filter.mp hr
      exact ⟨(hR _ hr).1,(hR _ hr).2.2.1,((hD r hr).2 t ht).2⟩
    _ = _:=by simp [S,mul_comm]
theorem row_supply_chebyshev (B ℓ U N:ℕ) (hB : 2308 < B)
    (hd:∃ j:ℕ,B=2^j) (hl : ℓ.Prime) (ho : ℓ%8=1) (hlb : 98304*B < ℓ)
    (hn : ℓ*N < B^3) (hu:N*(384*B^2)≤ U) :
    ((N*Real.log 2 - Real.log ((N:ℝ)+1)) / Real.log N - (98304*B+2:ℝ)) *
      ((B/64:ℕ):ℝ) ≤
      2 * (((Ioc 0 U).filter fun t => k ℓ t=1).card:ℝ):=by
  let R:=((Ioc (98304*B) N).filter Nat.Prime).erase ℓ
  have hR:∀ r∈R,Nat.Prime r ∧ ℓ≠r ∧ 98304*B < r ∧ ℓ*r < B^3 ∧ r*(384*B^2)≤ U:=by
    intro r hr
    obtain ⟨hne,hr⟩:=mem_erase.mp hr
    obtain ⟨hr,hrp⟩:=mem_filter.mp hr
    obtain ⟨hrb,hru⟩:=mem_Ioc.mp hr
    exact ⟨hrp,Ne.symm hne,hrb,(Nat.mul_le_mul_left ℓ hru).trans_lt hn,
      (Nat.mul_le_mul_right _ hru).trans hu⟩
  have sub:Nat.primesLE N ⊆ insert ℓ (R ∪ range (98304*B+1)):=by
    intro r hr
    obtain ⟨hru,hp⟩:=Nat.mem_primesLE.mp hr
    by_cases he:r = ℓ
    · exact mem_insert.mpr (Or.inl he)
    apply mem_insert_of_mem
    by_cases he' : 98304*B < r
    · exact mem_union_left _ (mem_erase.mpr ⟨he,mem_filter.mpr ⟨mem_Ioc.mpr ⟨he',hru⟩,hp⟩⟩)
    exact mem_union_right _ (mem_range.mpr (by omega))
  have le:Nat.primeCounting N≤ R.card + (98304*B+2):=by
    rw [← Nat.primesLE_card_eq_primeCounting]
    have h:=(card_le_card sub).trans (card_insert_le _ _)
    have h':=card_union_le R (range (98304*B+1))
    rw [card_range] at h'
    omega
  have le':(Nat.primeCounting N:ℝ)≤ R.card + (98304*B+2:ℝ):=by exact_mod_cast le
  have h:=(Chebyshev.pi_ge N).trans le'
  have hs:=row_supply B ℓ U R hB hd hl ho hlb hR
  refine (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr h) (by positivity :
    0≤((B/64:ℕ):ℝ))).trans ?_
  exact_mod_cast hs
end A192718.Split
end

-- Isolation
section
namespace A192718.Split
open Finset
def squareShift (x d:ℕ):Prop:=x≤ d ∧ (d-x).sqrt ^ 2=d-x
private lemma shift_factor {x y d:ℕ} (hxy:x < y)
    (hx:squareShift x d) (hy:squareShift y d) :
    ((d-x).sqrt + (d-y).sqrt) * ((d-x).sqrt - (d-y).sqrt)=y-x:=by
  let u:=(d-x).sqrt
  let v:=(d-y).sqrt
  have hu:u^2=d-x:=hx.2
  have hv:v^2=d-y:=hy.2
  have h:=hy.1
  change (u+v)*(u-v) = _
  rw [Nat.mul_sub_left_distrib,add_mul,add_mul,mul_comm v u,← pow_two,← pow_two,hu,hv]
  omega
theorem shift_collision {x y:ℕ} (hxy:x < y) (S:Finset ℕ)
    (hs:∀ d∈S,squareShift x d ∧ squareShift y d) :
    S.card≤(y-x).divisors.card:=by
  apply card_le_card_of_injOn (fun d:ℕ => (d-x).sqrt + (d-y).sqrt)
  · intro d hd
    obtain ⟨hx,hy⟩:=hs d hd
    exact Nat.mem_divisors.mpr ⟨⟨_,(shift_factor hxy hx hy).symm⟩,by omega⟩
  · intro d hd e he h
    obtain ⟨hx,hy⟩:=hs d hd
    obtain ⟨hx',hy'⟩:=hs e he
    change (d-x).sqrt + (d-y).sqrt=(e-x).sqrt + (e-y).sqrt at h
    have a:=shift_factor hxy hx hy
    have b:=shift_factor hxy hx' hy'
    rw [h] at a
    have hpos : 0 < (e-x).sqrt + (e-y).sqrt:=by
      by_contra! hz
      rw [show (e-x).sqrt + (e-y).sqrt=0 by omega,zero_mul] at b
      omega
    have heq:=Nat.eq_of_mul_eq_mul_left hpos (a.trans b.symm)
    have hle (f:ℕ) (hf:squareShift x f) (hg:squareShift y f) :
        (f-y).sqrt≤(f-x).sqrt:=by
      have hp:=hf.2
      have hq:=hg.2
      by_contra! hh
      have:=Nat.pow_lt_pow_left hh (show 2≠0 by decide)
      omega
    have h₁:=hle d hx hy
    have h₂:=hle e hx' hy'
    have hu:(d-x).sqrt=(e-x).sqrt:=by omega
    have hsq:=hx.2
    rw [hu,hx'.2] at hsq
    have:=hx.1
    have:=hx'.1
    omega
theorem remove_competitors {B U D t:ℕ} (hB : 0 < B) (ht:t≤ U)
    (hD:∀ n≤ B*U,n.divisors.card≤ D)
    (A S:Finset ℕ) (hA:∀ r∈A,r≤ U) (hS:∀ d∈S,squareShift (B*t) d) :
    ∃ F ⊆ S,S.card≤ F.card + A.card*D ∧
      ∀ d∈F,∀ r∈A,r≠t → ¬ squareShift (B*r) d:=by
  classical
  let C:=fun r => S.filter (fun d => r≠t ∧ squareShift (B*r) d)
  let E:=A.biUnion C
  have hc (r:ℕ) (hr:r∈A):(C r).card≤ D:=by
    rcases lt_trichotomy r t with h|h|h
    · apply le_trans _ (hD (B*t-B*r) ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ ht)))
      apply shift_collision (Nat.mul_lt_mul_of_pos_left h hB)
      intro d hd
      obtain ⟨hs,_,hu⟩:=mem_filter.mp hd
      exact ⟨hu,hS d hs⟩
    · simp [C,h]
    · apply le_trans _ (hD (B*r-B*t) ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (hA r hr))))
      apply shift_collision (Nat.mul_lt_mul_of_pos_left h hB)
      intro d hd
      obtain ⟨hs,_,hu⟩:=mem_filter.mp hd
      exact ⟨hS d hs,hu⟩
  have he:E.card≤ A.card*D:=calc
    _≤∑ r∈A,(C r).card:=card_biUnion_le
    _≤∑ _r∈A,D:=sum_le_sum hc
    _ = _:=by simp
  refine ⟨S \ E,sdiff_subset,?_,?_⟩
  · have:=le_card_sdiff E S
    omega
  · intro d hd r hr hne hs
    exact (mem_sdiff.mp hd).2 (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨(mem_sdiff.mp hd).1,hne,hs⟩⟩)
def admissibleColumn (B U ℓ t d:ℕ):Prop :=
  d≤ B*U ∧ d%8=1 ∧ oddSq (d-B*t) ∧
  ∀ s∈(range (B*ℓ+1)).filter (fun s => 0 < s ∧ oddSq (B*ℓ-s)),Nat.Coprime d s
private lemma shift_of_odd {x d:ℕ} (h:oddSq (d-x)):squareShift x d:=by
  obtain ⟨ho,hs⟩:=h
  exact ⟨by omega,hs⟩
theorem isolate_row {B U L ℓ Z M D:ℕ} (hB : 1 < B) (hl : ℓ.Prime)
    (ho : ℓ%2=1) (hZ:(B*U)*(B*ℓ)≤ Z*B^2) (hL : 4*(B*ℓ)≤(B*L)^2)
    (hD:∀ n≤ B*U,n.divisors.card≤ D)
    (A T:Finset ℕ) (h0 : 0∈A) (hA:∀ r∈A,r≤ U)
    (ha:∀ r≤ U,k ℓ r≠0 → r∈A)
    (hT:∀ t∈T,0 < t ∧ t≤ U ∧ k ℓ t≠0)
    (hsieve:∀ t∈T,∃ S:Finset ℕ,M + A.card*D≤ S.card ∧
      ∀ d∈S,admissibleColumn B U ℓ t d) :
    ∃ F:Finset ℕ,T.card*M≤ F.card ∧ ∀ d∈F,discrepancy true B L Z (d,ℓ):=by
  classical
  have hb : 0 < B:=by omega
  have isolated (t:ℕ) (ht:t∈T) :
      ∃ F:Finset ℕ,M≤ F.card ∧ ∀ d∈F,admissibleColumn B U ℓ t d ∧
        ∀ r∈A,r≠t → ¬ squareShift (B*r) d:=by
    obtain ⟨S,hn,hs⟩:=hsieve t ht
    obtain ⟨F,hf,hc,he⟩:=remove_competitors hb (hT t ht).2.1 hD A S hA
      (fun d hd => shift_of_odd (hs d hd).2.2.1)
    exact ⟨F,by omega,fun d hd => ⟨hs d (hf hd),he d hd⟩⟩
  choose! F hF using isolated
  have disj:(↑T:Set ℕ).PairwiseDisjoint F:=by
    intro t ht r hr hne
    apply disjoint_left.mpr
    intro d hd hd'
    have hr':=hT r hr
    exact (hF t ht).2 d hd |>.2 r (ha r hr'.2.1 hr'.2.2) (Ne.symm hne)
      (shift_of_odd ((hF r hr).2 d hd').1.2.2.1)
  refine ⟨T.biUnion F,?_,?_⟩
  · rw [card_biUnion disj]
    calc
      _=∑ _t∈T,M:=by simp
      _≤_:=sum_le_sum (fun t ht => (hF t ht).1)
  intro d hd
  obtain ⟨t,ht,hd⟩:=mem_biUnion.mp hd
  obtain ⟨⟨hu,hr,hodd,hcop⟩,he⟩:=(hF t ht).2 d hd
  obtain ⟨ht0,_,hk⟩:=hT t ht
  have hns:¬ IsSquare d:=by
    rintro ⟨v,hv⟩
    apply he 0 h0 (by omega)
    simp [squareShift,hv,Nat.sqrt_eq,pow_two]
  refine ⟨hB,hl,ho,by omega,(Nat.mul_le_mul_right _ hu).trans hZ,hL,hr,hns,hcop,?_⟩
  have ht':t < d+1:=by
    have htd:=(shift_of_odd hodd).1
    have htm:=Nat.mul_le_mul_right t (show 1≤ B by omega)
    omega
  have hs:(∑ r∈(range (d+1)).filter (fun r => 0 < r ∧ oddSq (d-B*r)),k ℓ r)=k ℓ t:=by
    apply sum_eq_single
    · intro r hr' hne
      have hs:=shift_of_odd (mem_filter.mp hr').2.2
      have hrU:=Nat.le_of_mul_le_mul_left (hs.1.trans hu) hb
      by_contra h
      exact he r (ha r hrU h) hne hs
    · exact fun h => False.elim (h (mem_filter.mpr ⟨mem_range.mpr ht',ht0,hodd⟩))
  simpa only [hs,Bool.true_eq_false,and_false,if_false,sum_const_zero] using hk
end A192718.Split
end

-- Least
section
namespace A192718.Split.Selberg
open Finset
noncomputable section
def hit (d:ℕ → ℕ) (p x:ℕ):ℝ:=if p ∣ d x then 1 else 0
def clean (P:Finset ℕ) (d:ℕ → ℕ) (x:ℕ):Prop:=∀ p∈P,¬ p ∣ d x
open scoped Classical in
theorem least_hit (S P:Finset ℕ) (d:ℕ → ℕ) (Y:ℕ → Finset ℕ)
    (hy:∀ p∈P,∀ q∈Y p,q∈P ∧ q < p) :
    (S.card:ℝ)≤((S.filter (clean P d)).card:ℝ) +
      ∑ p∈P,∑ x∈S,if ∀ q∈Y p,hit d q x=0 then hit d p x else 0:=by
  rw [sum_comm,← sum_boole,← sum_add_distrib]
  have he:(S.card:ℝ)=∑ _x∈S,(1:ℝ):=by simp
  rw [he]
  apply sum_le_sum
  intro x hx
  have hn (p:ℕ) (_:p∈P) :
      0≤ if ∀ q∈Y p,hit d q x=0 then hit d p x else (0:ℝ):=by
    unfold hit
    split
    · split <;> norm_num
    · exact le_rfl
  by_cases hc:clean P d x
  · rw [if_pos hc]
    exact le_add_of_nonneg_right (sum_nonneg hn)
  rw [if_neg hc,zero_add]
  unfold clean at hc
  push Not at hc
  obtain ⟨p,hp,hd⟩:=hc
  let T:=P.filter (fun q => q ∣ d x)
  have ht:T.Nonempty:=⟨p,mem_filter.mpr ⟨hp,hd⟩⟩
  obtain ⟨ha,hb⟩:=mem_filter.mp (min'_mem T ht)
  apply le_trans _ (single_le_sum hn ha)
  have hz:∀ q∈Y (T.min' ht),hit d q x=0:=by
    intro q hq
    obtain ⟨hm,hl⟩:=hy _ ha q hq
    exact if_neg (fun hd => (not_lt_of_ge (min'_le T q (mem_filter.mpr ⟨hm,hd⟩))) hl)
  rw [if_pos hz,hit,if_pos hb]
theorem telescope (A:Finset ℕ) (g:ℕ → ℝ) :
    (∑ p∈A,g p * ∏ q∈A.filter (· < p),(1-g q)) +
      ∏ p∈A,(1-g p)=1:=by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert a A h ih =>
    have ha:a ∉ A:=fun hh => lt_irrefl _ (h _ hh)
    have he:(insert a A).filter (· < a)=A:=by
      rw [filter_insert,if_neg (lt_irrefl a),filter_true_of_mem h]
    rw [sum_insert ha,prod_insert ha,he]
    have hh (p:ℕ) (hp:p∈A) :
        (insert a A).filter (· < p)=A.filter (· < p):=by
      rw [filter_insert,if_neg (not_lt.mpr (h p hp).le)]
    rw [sum_congr (s₂:=A) rfl (fun p hp => congrArg
      (fun T:Finset ℕ => g p * ∏ q∈T,(1-g q)) (hh p hp))]
    linarith
theorem large_unique {s z p q:ℕ} (hs : 0 < s) (hz:s≤ z^2)
    (hp:p.Prime) (hq:q.Prime) (h1:z < p) (h2:z < q)
    (hp':p ∣ s) (hq':q ∣ s):p=q:=by
  by_contra h
  have hle:=Nat.le_of_dvd hs (((Nat.coprime_primes hp hq).mpr h).mul_dvd_of_dvd_of_dvd hp' hq')
  nlinarith
def diffs (N:ℕ):=(range (N+1)).filter (fun s => 0 < s ∧ oddSq (N-s))
lemma diffs_card (N:ℕ):(diffs N).card≤ N.sqrt+1:=by
  apply card_le_card_of_injOn (t:=range (N.sqrt+1)) (fun s => (N-s).sqrt) _ _ |>.trans
    (card_range _).le
  · intro s _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.sqrt_le_sqrt (Nat.sub_le _ _)))
  · intro s hs t ht he
    obtain ⟨hr,_,_,he1⟩:=mem_filter.mp hs
    obtain ⟨hu,_,_,he2⟩:=mem_filter.mp ht
    have he':(N-s).sqrt=(N-t).sqrt:=he
    rw [he'] at he1
    have:=mem_range.mp hr
    have:=mem_range.mp hu
    omega
open scoped Classical in
theorem remove_large (S P:Finset ℕ) (d:ℕ → ℕ) (N z L:ℕ) (hz:N≤ z^2)
    (hP:∀ s∈diffs N,∀ p:ℕ,p.Prime → p ∣ s → p≤ z →
      ∀ x∈S,p ∣ d x → p∈P)
    (hL:∀ p:ℕ,p.Prime → z < p → (S.filter fun x => p ∣ d x).card≤ L) :
    (S.filter (clean P d)).card ≤
      (S.filter fun x => ∀ s∈diffs N,Nat.Coprime (d x) s).card + (N.sqrt+1)*L:=by
  let F:=fun s => S.filter (fun x => clean P d x ∧ ¬ Nat.Coprime (d x) s)
  have bound (s:ℕ) (hs:s∈diffs N):(F s).card≤ L:=by
    have hpos:=(mem_filter.mp hs).2.1
    have hsz:s≤ z^2:=by have:=mem_range.mp (mem_filter.mp hs).1; omega
    have get (x:ℕ) (hx:x∈F s):∃ p:ℕ,p.Prime ∧ z < p ∧ p ∣ s ∧ p ∣ d x:=by
      obtain ⟨hx,hc,hn⟩:=mem_filter.mp hx
      obtain ⟨p,hp,hd,hs'⟩:=Nat.Prime.not_coprime_iff_dvd.mp hn
      exact ⟨p,hp,lt_of_not_ge (fun h => hc p (hP s hs p hp hs' h x hx hd) hd),hs',hd⟩
    rcases (F s).eq_empty_or_nonempty with he|⟨x,hx⟩
    · simp [he]
    obtain ⟨p,hp,hz',hps,_⟩:=get x hx
    apply le_trans _ (hL p hp hz')
    apply card_le_card
    intro y hy
    obtain ⟨q,hq,hzq,hqs,hd⟩:=get y hy
    rw [large_unique hpos hsz hq hp hzq hz' hqs hps] at hd
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,hd⟩
  have hsub:S.filter (clean P d) ⊆
      (S.filter fun x => ∀ s∈diffs N,Nat.Coprime (d x) s) ∪ (diffs N).biUnion F:=by
    intro x hx
    obtain ⟨hm,hc⟩:=mem_filter.mp hx
    by_cases h:∀ s∈diffs N,Nat.Coprime (d x) s
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,h⟩)
    push Not at h
    obtain ⟨s,hs,hn⟩:=h
    exact mem_union_right _ (mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨hm,hc,hn⟩⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  exact card_biUnion_le.trans ((sum_le_card_nsmul _ _ L bound).trans
    (by simpa using Nat.mul_le_mul_right L (diffs_card N)))
end
end A192718.Split.Selberg
end

-- Large
section
namespace A192718.Split.Selberg
open Finset
noncomputable section
lemma residue_bound {S:Finset ℕ} {W z p:ℕ} (hS:∀ x∈S,x≤ W)
    (hz : 0 < z) (hp:z < p) (a:ZMod p) :
    (S.filter (fun x:ℕ => (x:ZMod p)=a)).card≤ W/z+1:=by
  apply le_trans _ (card_range (W/z+1)).le
  apply card_le_card_of_injOn (fun x => x / p)
  · intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div
      (hS x (mem_filter.mp hx).1) hp.le hz.ne'))
  · intro x hx y hy he
    have hxy:(x:ZMod p)=y:=(mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hrem:x%p=y%p:=(ZMod.natCast_eq_natCast_iff x y p).mp hxy
    change x/p=y/p at he
    calc x=p * (x/p) + x%p:=(Nat.div_add_mod x p).symm
         _=y:=by rw [he,hrem,Nat.div_add_mod]
theorem quadratic_large {S:Finset ℕ} {W z p:ℕ} (hS:∀ x∈S,x≤ W)
    (hz : 0 < z) (hp:p.Prime) (hpz:z < p) (A:ℕ) :
    (S.filter fun x => p ∣ A+x^2).card≤2*(W/z+1):=by
  let:Fact p.Prime:=⟨hp⟩
  rcases (S.filter fun x => p ∣ A+x^2).eq_empty_or_nonempty with he|⟨y,hy⟩
  · simp [he]
  rw [two_mul]
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans
    (Nat.add_le_add (residue_bound hS hz hpz (y:ZMod p))
      (residue_bound hS hz hpz (-(y:ZMod p)))))
  intro x hx
  have he:=((ZMod.natCast_eq_zero_iff _ p).mpr (mem_filter.mp hx).2).trans
    ((ZMod.natCast_eq_zero_iff _ p).mpr (mem_filter.mp hy).2).symm
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_pow,Nat.cast_pow] at he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (add_left_cancel he) with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hx).1,h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hx).1,h⟩)
theorem linear_large {S:Finset ℕ} {W z p C:ℕ} (hS:∀ x∈S,x≤ W)
    (hz : 0 < z) (hp:p.Prime) (hpz:z < p) (A:ℕ) (hc:¬ p ∣ C) :
    (S.filter fun x => p ∣ A+C*x).card≤ W/z+1:=by
  let:Fact p.Prime:=⟨hp⟩
  rcases (S.filter fun x => p ∣ A+C*x).eq_empty_or_nonempty with he|⟨y,hy⟩
  · simp [he]
  apply le_trans _ (residue_bound hS hz hpz (y:ZMod p))
  apply card_le_card
  intro x hx
  have he:=((ZMod.natCast_eq_zero_iff _ p).mpr (mem_filter.mp hx).2).trans
    ((ZMod.natCast_eq_zero_iff _ p).mpr (mem_filter.mp hy).2).symm
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at he
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,
    mul_left_cancel₀ (mt (ZMod.natCast_eq_zero_iff C p).mp hc) (add_left_cancel he)⟩
end
end A192718.Split.Selberg
end

-- Selberg
section
namespace A192718.Split.Selberg
open Finset
noncomputable section
variable {α Ω:Type*} [DecidableEq α]
def G (g : α → ℝ) (D:Finset (Finset α)):ℝ :=
  ∑ d∈D,∏ q∈d,g q / (1-g q)
def centred (g : α → ℝ) (I : α → Ω → ℝ) (d:Finset α) (x : Ω):ℝ :=
  ∏ q∈d,(g q - I q x) / (1-g q)
omit [DecidableEq α] in
theorem G_ge_one (y:Finset α) (D:Finset (Finset α)) (g : α → ℝ)
    (hg:∀ q∈y,0≤ g q ∧ g q≤2/3) (hD:∀ d∈D,d ⊆ y)
    (h0 : ∅∈D) : 1≤ G g D:=by
  unfold G
  have hn (d:Finset α) (hd:d∈D) : 0≤∏ q∈d,g q / (1-g q):=by
    apply prod_nonneg
    intro q hq
    obtain ⟨ha,hb⟩:=hg q (hD d hd hq)
    exact div_nonneg ha (by linarith)
  simpa using single_le_sum hn h0
private lemma affine (S:Finset Ω) (y:Finset α)
    (g a b : α → ℝ) (I : α → Ω → ℝ) (w : Ω → ℝ) (M E:ℝ)
    (hE : 0≤ E) (ha:∀ q∈y,|a q|≤4) (hb:∀ q∈y,|b q|≤9)
    (hM:∀ s ⊆ y,|(∑ x∈S,w x * ∏ q∈s,I q x) - M * ∏ q∈s,g q|≤ E * 2^s.card) :
    |(∑ x∈S,w x * ∏ q∈y,(a q+b q*I q x)) -
        M * ∏ q∈y,(a q+b q*g q)|≤ E * 22^y.card:=by
  induction y using Finset.induction_on generalizing w M E with
  | empty => simpa using hM ∅ (Subset.refl _)
  | @insert q y hq ih =>
    let W:=fun x => w x * (a q + b q*I q x)
    let N:=M * (a q+b q*g q)
    have hW (s:Finset α) (hs:s ⊆ y) :
        |(∑ x∈S,W x * ∏ r∈s,I r x) - N * ∏ r∈s,g r|≤ E*22 * 2^s.card:=by
      have hs':q ∉ s:=fun h => hq (hs h)
      have hu:=hM s (hs.trans (subset_insert _ _))
      have hv:=hM (insert q s) (insert_subset_insert q hs)
      rw [card_insert_of_notMem hs',pow_succ] at hv
      have hrep :
          (∑ x∈S,W x * ∏ r∈s,I r x) - N * ∏ r∈s,g r =
          a q*((∑ x∈S,w x * ∏ r∈s,I r x) - M * ∏ r∈s,g r) +
          b q*((∑ x∈S,w x * ∏ r∈insert q s,I r x) - M * ∏ r∈insert q s,g r):=by
        simp only [prod_insert hs',mul_sub,mul_sum,W,N]
        rw [sub_add_sub_comm,← sum_add_distrib]
        congr 1
        · apply sum_congr rfl
          intros
          ring
        · ring
      rw [hrep]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      apply (add_le_add
        (mul_le_mul (ha q (mem_insert_self _ _)) hu (abs_nonneg _) (by norm_num))
        (mul_le_mul (hb q (mem_insert_self _ _)) hv (abs_nonneg _) (by norm_num))).trans
      exact le_of_eq (by ring)
    have H:=ih W N (E*22) (by positivity)
      (fun r hr => ha r (mem_insert_of_mem hr)) (fun r hr => hb r (mem_insert_of_mem hr)) hW
    simpa only [W,N,prod_insert hq,card_insert_of_notMem hq,pow_succ,mul_assoc,
      mul_left_comm (22:ℝ),mul_comm (22:ℝ)] using H
theorem orthogonal (S:Finset Ω) (y d e:Finset α)
    (g : α → ℝ) (I : α → Ω → ℝ) (w : Ω → ℝ) (M E:ℝ)
    (hE : 0≤ E) (hg:∀ q∈y,0≤ g q ∧ g q≤2/3)
    (hI:∀ q∈y,∀ x∈S,I q x=0 ∨ I q x=1) (hd:d ⊆ y) (he:e ⊆ y)
    (hM:∀ s ⊆ y,|(∑ x∈S,w x * ∏ q∈s,I q x) - M * ∏ q∈s,g q|≤ E * 2^s.card) :
    |(∑ x∈S,w x * (centred g I d x * centred g I e x)) -
      M * (if d=e then ∏ q∈d,g q / (1-g q) else 0)|≤ E * 22^(d ∪ e).card:=by
  let r:=fun q => g q / (1-g q)
  let a:=fun q => if q∈d ∧ q∈e then (r q)^2 else r q
  let b:=fun q => (if q∈d ∧ q∈e then 1 else -1) - a q
  have hy:d ∪ e ⊆ y:=union_subset hd he
  have hpos (q) (hq:q∈d ∪ e) : 0 < 1-g q:=by linarith [(hg q (hy hq)).2]
  have ha (q) (hq:q∈d ∪ e) : |a q|≤4:=by
    have hr : 0≤ r q:=div_nonneg (hg q (hy hq)).1 (hpos q hq).le
    have hr':r q≤2:=(div_le_iff₀ (hpos q hq)).mpr (by linarith [(hg q (hy hq)).2])
    unfold a
    split
    · rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith
    · rw [abs_of_nonneg hr]
      linarith
  have hb (q) (hq:q∈d ∪ e) : |b q|≤9:=by
    obtain ⟨hl,hu⟩:=abs_le.mp (ha q hq)
    unfold b
    apply abs_le.mpr
    split <;> constructor <;> linarith
  have hact (x : Ω) (hx:x∈S) :
      centred g I d x * centred g I e x = ∏ q∈d ∪ e,(a q + b q * I q x):=by
    let z:=fun q => (g q - I q x)/(1-g q)
    have h1:=prod_ite_mem (d ∪ e) d z
    have h2:=prod_ite_mem (d ∪ e) e z
    rw [inter_eq_right.mpr subset_union_left] at h1
    rw [inter_eq_right.mpr subset_union_right] at h2
    change (∏ q∈d,z q) * (∏ q∈e,z q) = _
    rw [← h1,← h2,← prod_mul_distrib]
    apply prod_congr rfl
    intro q hq
    have hv:=mem_union.mp hq
    rcases hI q (hy hq) x hx with hi|hi
    · have hz:z q=r q:=by simp [z,hi,r]
      simp only [hi,mul_zero,add_zero,hz,a]
      by_cases h:q∈d
      · by_cases h':q∈e <;> simp [h,h',sq]
      · simp [h,hv.resolve_left h]
    · have hz:z q = -1:=by
        unfold z
        rw [hi]
        apply (div_eq_iff (hpos q hq).ne').mpr
        ring
      simp only [hi,hz,b,mul_one,add_sub_cancel]
      by_cases h:q∈d
      · by_cases h':q∈e <;> simp [h,h']
      · simp [h,hv.resolve_left h]
  have hdiag:(∏ q∈d ∪ e,(a q + b q * g q)) =
      if d=e then ∏ q∈d,g q / (1-g q) else 0:=by
    by_cases heq:d=e
    · rw [if_pos heq,← heq,union_idempotent]
      apply prod_congr rfl
      intro q hq
      have hn:=(hpos q (mem_union_left _ hq)).ne'
      simp only [a,b,r,← heq,hq,and_self,if_true]
      field_simp
      ring
    · rw [if_neg heq]
      have hx:∃ q∈d ∪ e,¬(q∈d ∧ q∈e):=by
        by_contra! h
        exact heq (Finset.ext fun q => ⟨fun hd' => (h q (mem_union_left _ hd')).2,
          fun he' => (h q (mem_union_right _ he')).1⟩)
      obtain ⟨q,hq,hne⟩:=hx
      apply prod_eq_zero hq
      have hn:=(hpos q hq).ne'
      simp only [a,b,r,if_neg hne]
      field_simp
      ring
  have hh:=affine S (d ∪ e) g a b I w M E hE ha hb (fun s hs => hM s (hs.trans hy))
  rw [hdiag] at hh
  rw [sum_congr (s₂:=S) rfl (fun x hx => congrArg (w x * ·) (hact x hx))]
  exact hh
theorem square (S:Finset Ω) (y:Finset α) (D:Finset (Finset α))
    (g : α → ℝ) (I : α → Ω → ℝ) (w : Ω → ℝ) (M E:ℝ)
    (hE : 0≤ E) (hg:∀ q∈y,0≤ g q ∧ g q≤2/3)
    (hI:∀ q∈y,∀ x∈S,I q x=0 ∨ I q x=1) (hD:∀ d∈D,d ⊆ y)
    (hM:∀ s ⊆ y,|(∑ x∈S,w x * ∏ q∈s,I q x) - M * ∏ q∈s,g q|≤ E * 2^s.card) :
    |(∑ x∈S,w x * (∑ d∈D,centred g I d x)^2) - M * G g D| ≤
      E * (∑ d∈D,(22:ℝ)^d.card)^2:=by
  have hh (d:Finset α) (hd:d∈D) :
      |(∑ x∈S,∑ e∈D,w x * (centred g I d x * centred g I e x)) -
        M * (∏ q∈d,g q / (1-g q))| ≤
        ∑ e∈D,E * (22^d.card * 22^e.card):=by
    have hm:M * (∏ q∈d,g q / (1-g q)) =
        ∑ e∈D,M * (if d=e then ∏ q∈d,g q / (1-g q) else 0):=by
      simp [hd]
    rw [sum_comm,hm,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro e he
    apply (orthogonal S y d e g I w M E hE hg hI (hD _ hd) (hD _ he) hM).trans
    rw [← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (card_union_le d e)) hE
  simp only [sq,sum_mul_sum]
  simp only [G,mul_sum]
  rw [sum_comm,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hh)
theorem upper (S:Finset Ω) (y:Finset α) (D:Finset (Finset α))
    (g : α → ℝ) (I : α → Ω → ℝ) (w : Ω → ℝ) (M E:ℝ)
    (hE : 0≤ E) (hw:∀ x∈S,0≤ w x)
    (hg:∀ q∈y,0≤ g q ∧ g q≤2/3)
    (hI:∀ q∈y,∀ x∈S,I q x=0 ∨ I q x=1)
    (hD:∀ d∈D,d ⊆ y) (h0 : ∅∈D)
    (hM:∀ s ⊆ y,|(∑ x∈S,w x * ∏ q∈s,I q x) - M * ∏ q∈s,g q|≤ E * 2^s.card) :
    (∑ x∈S,if ∀ q∈y,I q x=0 then w x else 0) ≤
      M / G g D + E * (∑ d∈D,(22:ℝ)^d.card)^2 / (G g D)^2:=by
  have hG:=G_ge_one y D g hg hD h0
  have hn : 0 < G g D:=lt_of_lt_of_le zero_lt_one hG
  have hh:=(abs_le.mp (square S y D g I w M E hE hg hI hD hM)).2
  rw [← mul_div_mul_right M _ hn.ne',← sq,← add_div]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [sum_mul]
  apply le_trans _ (sub_le_iff_le_add'.mp hh)
  apply sum_le_sum
  intro x hx
  split
  next h =>
    have he:(∑ d∈D,centred g I d x)=G g D:=by
      apply sum_congr rfl
      intro d hd
      apply prod_congr rfl
      intro q hq
      rw [h q (hD _ hd hq),sub_zero]
    rw [he]
  next => rw [zero_mul]; exact mul_nonneg (hw x hx) (sq_nonneg _)
end
end A192718.Split.Selberg
end

-- Survivors
section
namespace A192718.Split.Selberg
open Finset
noncomputable section
def cost (g:ℕ → ℝ) (D:ℕ → Finset (Finset ℕ)) (n:ℕ) (p:ℕ):ℝ :=
  n * g p / G g (D p) + 2 * (∑ d∈D p,(22:ℝ)^d.card)^2 / (G g (D p))^2
structure LocalData (S P:Finset ℕ) (d:ℕ → ℕ) (Y:ℕ → Finset ℕ)
    (D:ℕ → Finset (Finset ℕ)) (g:ℕ → ℝ):Prop where
  smaller:∀ p∈P,∀ q∈Y p,q∈P ∧ q < p
  prob:∀ p∈P,0≤ g p ∧ g p≤2/3
  support:∀ p∈P,∀ a∈D p,a ⊆ Y p
  empty:∀ p∈P,∅∈D p
  joint:∀ p∈P,∀ a ⊆ Y p,
    |(∑ x∈S,hit d p x * ∏ q∈a,hit d q x) -
      (S.card:ℝ) * g p * ∏ q∈a,g q|≤2 * 2^a.card
theorem survivors {S P:Finset ℕ} {d:ℕ → ℕ} {Y:ℕ → Finset ℕ}
    {D:ℕ → Finset (Finset ℕ)} {g:ℕ → ℝ} (data:LocalData S P d Y D g)
    (N z L:ℕ) (hz:N≤ z^2)
    (hP:∀ s∈diffs N,∀ p:ℕ,p.Prime → p ∣ s → p≤ z →
      ∀ x∈S,p ∣ d x → p∈P)
    (hL:∀ p:ℕ,p.Prime → z < p → (S.filter fun x => p ∣ d x).card≤ L) :
    (S.card:ℝ) - (∑ p∈P,cost g D S.card p) - ((N.sqrt+1:ℕ):ℝ)*L ≤
      ((S.filter fun x => ∀ s∈diffs N,Nat.Coprime (d x) s).card:ℝ):=by
  classical
  have h1:=least_hit S P d Y data.smaller
  have h2:=remove_large S P d N z L hz hP hL
  have h3:=Nat.cast_le (α:=ℝ) |>.mpr h2
  rw [Nat.cast_add,Nat.cast_mul] at h3
  have hup:(∑ p∈P,∑ x∈S,if ∀ q∈Y p,hit d q x=0 then hit d p x else 0)
     ≤∑ p∈P,cost g D S.card p:=by
    refine sum_le_sum fun p hp => upper S (Y p) (D p) g (hit d) (hit d p)
      (S.card*g p) 2 (by norm_num) ?_ ?_ ?_ (data.support p hp) (data.empty p hp)
      (data.joint p hp)
    · intro x _
      unfold hit
      split <;> norm_num
    · exact fun q hq => data.prob q (data.smaller p hp q hq).1
    · intro q _ x _
      unfold hit
      split <;> simp
  linarith
theorem subtract_main (A P:Finset ℕ) (ha:A ⊆ P) (g:ℕ → ℝ)
    (n:ℕ) (w:ℕ → ℝ) :
    (n:ℝ) - ∑ p∈P,w p =
    n * (∏ p∈A,(1-g p)) -
      (∑ p∈A,(w p - n * (g p * ∏ q∈A.filter (· < p),(1-g q)))) -
      ∑ p∈(P \ A),w p:=by
  rw [sum_sub_distrib,← mul_sum]
  have h:=congrArg (fun x:ℝ => (n:ℝ)*x) (telescope A g)
  rw [mul_add,mul_one] at h
  linarith [sum_sdiff ha (f:=w)]
end
end A192718.Split.Selberg
end

-- Moment
section
namespace A192718.Split
open Finset Filter
noncomputable section
variable {Ω ι:Type*}
theorem cantelli_odds (S:Finset Ω) (w T : Ω → ℝ) (μ V D:ℝ)
    (hw:∀ a∈S,0≤ w a) (h1 : ∑ a∈S,w a=1)
    (hm : ∑ a∈S,w a * (T a - μ)=0)
    (hv : ∑ a∈S,w a * (T a - μ)^2≤ V)
    (hd : 0 < D) :
    let P:=∑ a∈S with μ + D < T a,w a
    P < 1 ∧ P / (1-P)≤ V / D^2:=by
  intro P
  have hV : 0≤ V:=le_trans (sum_nonneg fun a ha =>
    mul_nonneg (hw a ha) (sq_nonneg _)) hv
  have hb:P * (D^2+V)^2 ≤
      ∑ a∈S,w a * (D * (T a - μ) + V)^2:=by
    unfold P
    rw [sum_mul,sum_filter]
    apply sum_le_sum
    intro a ha
    split
    next h =>
      apply mul_le_mul_of_nonneg_left _ (hw a ha)
      apply pow_le_pow_left₀ (by positivity)
      rw [sq D]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) hd.le) _
    exact mul_nonneg (hw a ha) (sq_nonneg _)
  have hsum:(∑ a∈S,w a * (D * (T a - μ) + V)^2)≤ V * (D^2+V):=calc
    _=∑ a∈S,(D^2 * (w a * (T a - μ)^2)
        + 2*D*V * (w a * (T a - μ)) + V^2 * w a):=by
      apply sum_congr rfl
      intros
      ring
    _≤_:=by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,hm,h1]
      linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg D)]
  have hPV:P * (D^2+V)≤ V:=by
    apply le_of_mul_le_mul_right _ (show 0 < D^2+V by positivity)
    simpa only [mul_assoc,sq (D^2+V)] using hb.trans hsum
  have hp:P < 1:=by
    by_contra! h
    have hc:=mul_le_mul_of_nonneg_right h (show 0≤ D^2+V by positivity)
    linarith [sq_pos_of_pos hd]
  refine ⟨hp,?_⟩
  rw [div_le_div_iff₀ (sub_pos.mpr hp) (sq_pos_of_pos hd)]
  linarith
theorem orthogonal_odds [DecidableEq ι] (S:Finset Ω) (Q:Finset ι)
    (w : Ω → ℝ) (X : ι → Ω → ℝ) (c v : ι → ℝ) (D:ℝ)
    (hw:∀ a∈S,0≤ w a) (h1 : ∑ a∈S,w a=1)
    (hm:∀ i∈Q,∑ a∈S,w a * X i a=0)
    (hc:∀ i∈Q,∀ j∈Q,
      ∑ a∈S,w a * (X i a * X j a)=if i=j then v i else 0)
    (hd : 0 < D) :
    let P:=∑ a∈S with D < ∑ i∈Q,c i * X i a,w a
    P < 1 ∧ P / (1-P)≤(∑ i∈Q,(c i)^2 * v i) / D^2:=by
  let T:=fun a => ∑ i∈Q,c i * X i a
  have hmean : ∑ a∈S,w a * (T a - 0)=0:=by
    simp only [T,sub_zero,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro i hi
    simp_rw [mul_left_comm (w _) (c i),← mul_sum,hm i hi,mul_zero]
  have hvar : ∑ a∈S,w a * (T a - 0)^2≤∑ i∈Q,(c i)^2 * v i:=by
    simp only [T,sub_zero,sq,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro i hi
    rw [sum_comm]
    have hx (j : ι) (hj:j∈Q) :
        ∑ a∈S,w a * (c j * X j a * (c i * X i a)) =
        if i=j then (c i * c i) * v i else 0:=by
      calc
        _=c i * c j * ∑ a∈S,w a * (X i a * X j a):=by
          rw [mul_sum]
          apply sum_congr rfl
          intros
          ring
        _ = _:=by rw [hc i hi j hj]; split <;> simp_all
    exact le_of_eq ((sum_congr rfl hx).trans (by simp [hi]))
  simpa only [zero_add,T] using cantelli_odds S w T 0 _ D hw h1 hmean hvar hd
private lemma few_values [DecidableEq ι] (Q:Finset ι) (h:ℕ) (hh : 0 < h) :
    ((Fintype.piFinset fun _:Fin (2*h) => Q).filter fun f =>
      (univ.image f).card≤ h).card≤ Q.card^h * h^(2*h):=by
  classical
  let A:=Fintype.piFinset fun _:Fin h => Q
  let B:=Fintype.piFinset fun _:Fin (2*h) => (univ:Finset (Fin h))
  let F:(Fin h → ι) × (Fin (2*h) → Fin h) → Fin (2*h) → ι :=
    fun z i => z.1 (z.2 i)
  have ht:(A ×ˢ B).card=Q.card^h * h^(2*h):=by
    simp only [A,B,card_product,Fintype.card_piFinset_const,card_univ,Fintype.card_fin]
  rw [← ht]
  apply le_trans _ (card_image_le (f:=F) (s:=A ×ˢ B))
  apply card_le_card
  intro f hf
  obtain ⟨hf,hcard⟩:=mem_filter.mp hf
  let U:=univ.image f
  let x:Fin (2*h) → U:=fun i => ⟨f i,mem_image_of_mem f (mem_univ i)⟩
  have hsub:U ⊆ Q:=by
    intro y hy
    obtain ⟨i,_,rfl⟩:=mem_image.mp hy
    exact Fintype.mem_piFinset.mp hf i
  have hu:Fintype.card U≤ Fintype.card (Fin h):=by
    simpa only [Fintype.card_coe,Fintype.card_fin,U] using hcard
  obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le hu
  let:Nonempty U:=⟨x ⟨0,by omega⟩⟩
  let a:=fun i => ((Function.invFun e i:U) : ι)
  let b:=fun i => e (x i)
  refine mem_image.mpr ⟨(a,b),mem_product.mpr ⟨?_,?_⟩,?_⟩
  · exact Fintype.mem_piFinset.mpr fun i => hsub (Function.invFun e i).property
  · exact Fintype.mem_piFinset.mpr fun _ => mem_univ _
  · funext i
    change ((Function.invFun e (e (x i)):U) : ι)=f i
    rw [Function.leftInverse_invFun e.injective]
theorem block_moment [DecidableEq ι] (S:Finset Ω) (Q:Finset ι)
    (h:ℕ) (hh : 0 < h) (w : ι → ℝ) (χ : ι → Ω → ℝ)
    (M C:ℝ) (hM : 0≤ M) (hC : 0≤ C)
    (hw:∀ i∈Q,|w i|≤ M)
    (hχ:∀ i∈Q,∀ n∈S,|χ i n|≤1)
    (hcancel:∀ f:Fin (2*h) → ι,(∀ j,f j∈Q) → h < (univ.image f).card →
      |∑ n∈S,∏ j,χ (f j) n|≤ C) :
    ∑ n∈S,(∑ i∈Q,w i * χ i n)^(2*h) ≤
      (Q.card:ℝ)^h * (h:ℝ)^(2*h) * (M^(2*h) * S.card) +
        (Q.card:ℝ)^(2*h) * (M^(2*h) * C):=by
  let A:=Fintype.piFinset fun _:Fin (2*h) => Q
  have key (f:Fin (2*h) → ι) (hf:f∈A) :
      (∑ n∈S,∏ j,w (f j) * χ (f j) n) ≤
      (if (univ.image f).card≤ h then M^(2*h) * S.card else 0) + M^(2*h) * C:=by
    have H:=Fintype.mem_piFinset.mp hf
    simp_rw [prod_mul_distrib,← mul_sum]
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    have hp : |∏ j,w (f j)|≤ M^(2*h):=by
      rw [abs_prod]
      simpa using prod_le_prod (s:=(univ:Finset (Fin (2*h))))
        (f:=fun j => |w (f j)|) (g:=fun _ => M)
        (fun _ _ => abs_nonneg _) (fun j _ => hw _ (H j))
    split
    next =>
      apply le_add_of_le_of_nonneg _ (by positivity)
      apply mul_le_mul hp _ (abs_nonneg _) (by positivity)
      apply le_trans (abs_sum_le_sum_abs _ _)
      calc
        _≤∑ _n∈S,(1:ℝ):=by
          apply sum_le_sum
          intro n hn
          rw [abs_prod]
          exact prod_le_one (fun _ _ => abs_nonneg _) (fun j _ => hχ _ (H j) _ hn)
        _ = _:=by simp
    next hgt =>
      rw [zero_add]
      exact mul_le_mul hp (hcancel f H (lt_of_not_ge hgt)) (abs_nonneg _) (by positivity)
  simp_rw [sum_pow']
  rw [sum_comm]
  apply le_trans (sum_le_sum key)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast few_values Q h hh
  · simp [A]
private lemma exceptional_markov (S:Finset Ω) (f : Ω → ℝ) (h:ℕ)
    {L:ℝ} (hL : 0 < L) :
    ((S.filter fun n => 1/L < |f n|).card:ℝ)≤(∑ n∈S,(f n)^(2*h))*L^(2*h):=by
  rw [sum_mul]
  calc
    _=∑ _n∈S.filter (fun n => 1/L < |f n|),(1:ℝ):=by simp
    _≤_:=by
      rw [sum_filter]
      apply sum_le_sum
      intro n hn
      rw [← mul_pow,pow_mul,← sq_abs,← pow_mul,abs_mul,abs_of_pos hL]
      split
      next h' => exact one_le_pow₀ (le_of_lt ((div_lt_iff₀ hL).mp h'))
      exact pow_nonneg (by positivity) _
private lemma absorb_log (C:ℝ) (hC : 0≤ C) (k:ℕ)
    (e d:ℝ) (hed:e < d) :
    ∀ᶠ Z:ℕ in atTop,C*(Real.log Z)^k * (Z:ℝ)^e≤(Z:ℝ)^d / 2:=by
  have hlim:=isLittleO_log_rpow_rpow_atTop (k:ℝ) (sub_pos.mpr hed)
  have hε : 0 < 1 / (2*C + 2):=by positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hlim.bound hε),eventually_ge_atTop 2]
    with Z hz hz2
  have hZ:(1:ℝ) < Z:=by exact_mod_cast (show 1 < Z by omega)
  have hZ':(0:ℝ) < Z:=by linarith
  have hl:=Real.log_pos hZ
  change ‖Real.log (Z:ℝ) ^ (k:ℝ)‖≤1 / (2*C + 2) * ‖(Z:ℝ)^(d-e)‖ at hz
  rw [Real.rpow_natCast,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,one_mul,
    le_div_iff₀ (by positivity),Real.rpow_sub hZ',le_div_iff₀ (by positivity)] at hz
  linarith [show 0≤(Real.log Z)^k * (Z:ℝ)^e by positivity]
theorem exceptional_block [DecidableEq ι] (h r:ℕ) (hh : 0 < h)
    (α β γ δ K:ℝ) (hK : 0≤ K)
    (hdiag : γ + h*(β-2*α) < δ) (hoff:(h:ℝ)*(3*β-2*α) < δ) :
    ∀ᶠ Z:ℕ in atTop,∀ (S:Finset Ω) (Q:Finset ι)
      (w : ι → ℝ) (χ : ι → Ω → ℝ),
      (Q.card:ℝ)≤(Z:ℝ)^β → (S.card:ℝ)≤(Z:ℝ)^γ →
      (∀ i∈Q,|w i|≤(Z:ℝ)^(-α)) →
      (∀ i∈Q,∀ n∈S,|χ i n|≤1) →
      (∀ f:Fin (2*h) → ι,(∀ j,f j∈Q) → h < (univ.image f).card →
        |∑ n∈S,∏ j,χ (f j) n|≤ K * (Real.log Z)^r * (Z:ℝ)^((h:ℝ)*β)) →
      ((S.filter fun n => 1/Real.log Z < |∑ i∈Q,w i * χ i n|).card:ℝ)≤(Z:ℝ)^δ:=by
  filter_upwards [absorb_log ((h:ℝ)^(2*h)) (by positivity) (2*h) _ _ hdiag,
    absorb_log K hK (r+2*h) _ _ hoff,eventually_ge_atTop 2] with Z ha hb hZ
  have h1:(1:ℝ) < Z:=by exact_mod_cast (show 1 < Z by omega)
  have h0:(0:ℝ) < Z:=by linarith
  have hl:=Real.log_pos h1
  intro S Q w χ hQ hS hw hχ hc
  apply le_trans (exceptional_markov S (fun n => ∑ i∈Q,w i * χ i n) h hl)
  have hbound:=block_moment S Q h hh w χ ((Z:ℝ)^(-α))
    (K * (Real.log Z)^r * (Z:ℝ)^((h:ℝ)*β)) (by positivity) (by positivity) hw hχ hc
  apply le_trans (mul_le_mul_of_nonneg_right hbound (by positivity : 0≤(Real.log Z)^(2*h)))
  rw [add_mul]
  have hd:(Q.card:ℝ)^h * (h:ℝ)^(2*h) *
      (((Z:ℝ)^(-α))^(2*h) * S.card) * (Real.log Z)^(2*h)≤(Z:ℝ)^δ/2:=by
    apply le_trans _ ha
    calc
      _≤((Z:ℝ)^β)^h * (h:ℝ)^(2*h) *
          (((Z:ℝ)^(-α))^(2*h) * (Z:ℝ)^γ) * (Real.log Z)^(2*h):=by gcongr
      _ = _:=by
        rw [← Real.rpow_mul_natCast h0.le,← Real.rpow_mul_natCast h0.le,
          show γ + h*(β-2*α) = β*h + (-α)*((2*h:ℕ):ℝ) + γ by push_cast; ring,
          Real.rpow_add h0,Real.rpow_add h0]
        ring
  have ho:(Q.card:ℝ)^(2*h) * (((Z:ℝ)^(-α))^(2*h) *
      (K * (Real.log Z)^r * (Z:ℝ)^((h:ℝ)*β))) * (Real.log Z)^(2*h)≤(Z:ℝ)^δ/2:=by
    apply le_trans _ hb
    calc
      _≤((Z:ℝ)^β)^(2*h) * (((Z:ℝ)^(-α))^(2*h) *
          (K * (Real.log Z)^r * (Z:ℝ)^((h:ℝ)*β))) * (Real.log Z)^(2*h):=by gcongr
      _ = _:=by
        rw [← Real.rpow_mul_natCast h0.le,← Real.rpow_mul_natCast h0.le,
          show (h:ℝ)*(3*β-2*α) = β*((2*h:ℕ):ℝ) + (-α)*((2*h:ℕ):ℝ) + h*β by push_cast; ring,
          Real.rpow_add h0,Real.rpow_add h0,pow_add]
        ring
  exact (add_le_add hd ho).trans_eq (add_halves _)
theorem bernoulli_odds [DecidableEq ι] (S:Finset Ω) (Q:Finset ι)
    (w : Ω → ℝ) (I : ι → Ω → ℝ) (c g : ι → ℝ) (R:ℝ)
    (hw:∀ a∈S,0≤ w a)
    (hi:∀ i∈Q,∀ a∈S,I i a * I i a=I i a)
    (hm:∀ A ⊆ Q,∑ a∈S,w a * ∏ i∈A,I i a = ∏ i∈A,g i)
    (hd:(∑ i∈Q,c i * g i) < R) :
    let P:=∑ a∈S with R < ∑ i∈Q,c i * I i a,w a
    P < 1 ∧ P / (1-P)≤(∑ i∈Q,(c i)^2 * (g i * (1-g i))) /
      (R - ∑ i∈Q,c i * g i)^2:=by
  classical
  let X:=fun i a => I i a - g i
  have h1 : ∑ a∈S,w a=1:=by simpa using hm ∅ (empty_subset _)
  have he (i : ι) (h:i∈Q) : ∑ a∈S,w a * I i a=g i:=by
    simpa using hm {i} (singleton_subset_iff.mpr h)
  have hm' (i : ι) (h:i∈Q) : ∑ a∈S,w a * X i a=0:=by
    simp only [X,mul_sub,sum_sub_distrib,← sum_mul,he i h,h1,one_mul,sub_self]
  have hc (i : ι) (h:i∈Q) (j : ι) (hj:j∈Q) :
      ∑ a∈S,w a * (X i a * X j a)=if i=j then g i * (1-g i) else 0:=by
    have e:(∑ a∈S,w a * (I i a * I j a)) =
        if i=j then g i else g i * g j:=by
      split
      next hij =>
        subst j
        apply Eq.trans _ (he i h)
        exact sum_congr rfl fun a ha => by rw [hi i h a ha]
      next hij =>
        simpa [hij] using hm {i,j} (insert_subset h (singleton_subset_iff.mpr hj))
    calc
      _=∑ a∈S,(w a * (I i a * I j a) - w a * I i a * g j -
          w a * I j a * g i + w a * (g i * g j)):=by
        apply sum_congr rfl
        intros
        unfold X
        ring
      _ = _:=by
        rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,← sum_mul,
          h1,e,he i h,he j hj]
        split <;> first | (subst j; ring) | ring
  have ht:(S.filter fun a => R - (∑ i∈Q,c i * g i) < ∑ i∈Q,c i * X i a) =
      (S.filter fun a => R < ∑ i∈Q,c i * I i a):=by
    ext a
    simp only [mem_filter,X,mul_sub,sum_sub_distrib,sub_lt_sub_iff_right]
  have hb:=orthogonal_odds S Q w X c (fun i => g i * (1-g i)) _ hw h1 hm' hc (sub_pos.mpr hd)
  simpa only [ht] using hb
theorem input_block (t x:ℝ) (ht : 0 < t) (ht':t≤314/1000) (hx:x≤35/100) :
    ∃ (h:ℕ) (α β:ℝ),0 < h ∧ 0 < α ∧ α < t ∧ t < β ∧
      1-x + h*(β-2*α) < 795/1000-x ∧ (h:ℝ)*(3*β-2*α) < 795/1000-x:=by
  let h:=⌊(21/100:ℝ) / t⌋₊ + 1
  have hh : 0 < h:=by unfold h; omega
  have hh':(0:ℝ) < h:=by positivity
  have hlow : 21/100 < (h:ℝ)*t:=by
    rw [← div_lt_iff₀ ht]
    simpa [h] using Nat.lt_floor_add_one ((21/100:ℝ)/t)
  have hhigh:(h:ℝ)*t≤42/100:=by
    by_cases h1:h=1
    · rw [h1,Nat.cast_one,one_mul]
      linarith
    have he:((h:ℝ)-1)*t≤21/100:=by
      rw [← le_div_iff₀ ht]
      simpa [h] using Nat.floor_le (show 0≤(21/100:ℝ)/t by positivity)
    have:(1:ℝ)≤(h:ℝ)-1:=by
      have:(2:ℝ)≤ h:=by exact_mod_cast (show 2≤ h by omega)
      linarith
    nlinarith
  let r:=1 / (1000 * (h:ℝ))
  have hr : 0 < r:=by unfold r; positivity
  have he:(h:ℝ)*r=1/1000:=by unfold r; field_simp
  have hrt:r < t:=lt_of_mul_lt_mul_left (by linarith:(h:ℝ)*r < h*t) hh'.le
  exact ⟨h,t-r,t+r,hh,by linarith,by linarith,by linarith,by linarith,by linarith⟩
end
end A192718.Split
end

-- Odds
section
namespace A192718.Split.Selberg
open Finset
noncomputable section
variable {α:Type*} [DecidableEq α]
def weight (y:Finset α) (g : α → ℝ) (d:Finset α):ℝ :=
  (∏ i∈d,g i) * ∏ i∈y \ d,(1-g i)
def flag (i : α) (d:Finset α):ℝ:=if i∈d then 1 else 0
theorem weight_nonneg (y:Finset α) (g : α → ℝ) (hg:∀ i∈y,0≤ g i ∧ g i≤2/3) :
    ∀ d∈y.powerset,0≤ weight y g d:=by
  intro d hd
  apply mul_nonneg
  · exact prod_nonneg fun i hi => (hg i (mem_powerset.mp hd hi)).1
  · exact prod_nonneg fun i hi => by linarith [(hg i (mem_sdiff.mp hi).1).2]
theorem weight_moments (y:Finset α) (g : α → ℝ) (A:Finset α) (hA:A ⊆ y) :
    ∑ d∈y.powerset,weight y g d * ∏ i∈A,flag i d = ∏ i∈A,g i:=by
  let h:=fun i => if i∈A then 0 else 1-g i
  have hm:(∏ i∈y,(g i + h i)) = ∏ i∈A,g i:=by
    have he (i : α):g i + h i=if i∈A then g i else 1:=by
      unfold h
      split <;> ring
    simp only [he,prod_ite_mem,inter_eq_right.mpr hA]
  rw [← hm,prod_add]
  apply sum_congr rfl
  intro d hd
  by_cases hs:A ⊆ d
  · have h1:(∏ i∈A,flag i d)=1:=prod_eq_one fun i hi => if_pos (hs hi)
    rw [h1,mul_one,weight]
    congr 1
    apply prod_congr rfl
    intro i hi
    exact (if_neg (fun h => (mem_sdiff.mp hi).2 (hs h))).symm
  · obtain ⟨i,hi,hid⟩:=Finset.not_subset.mp hs
    rw [prod_eq_zero hi (show flag i d=0 from if_neg hid),mul_zero]
    rw [prod_eq_zero (mem_sdiff.mpr ⟨hA hi,hid⟩) (show h i=0 from if_pos hi),mul_zero]
theorem weight_sum (y:Finset α) (g : α → ℝ) :
    ∑ d∈y.powerset,weight y g d=1:=by
  simpa using weight_moments y g ∅ (empty_subset _)
theorem weight_trunc (y:Finset α) (g : α → ℝ) (D:Finset (Finset α))
    (hg:∀ i∈y,0≤ g i ∧ g i≤2/3) (hD:D ⊆ y.powerset) :
    ∑ d∈D,weight y g d=(∏ i∈y,(1-g i)) * G g D:=by
  rw [G,mul_sum]
  apply sum_congr rfl
  intro d hd
  have hs:=mem_powerset.mp (hD hd)
  have hp : 0 < (∏ i∈d,(1-g i)):=prod_pos fun i hi => by linarith [(hg i (hs hi)).2]
  rw [weight,prod_div_distrib,← prod_sdiff hs (f:=fun i => 1-g i)]
  field_simp
def truncation (y:Finset α) (c : α → ℝ) (R:ℝ):Finset (Finset α) :=
  y.powerset.filter (fun d => (∑ i∈d,c i)≤ R)
def tail (y:Finset α) (g c : α → ℝ) (R:ℝ):ℝ :=
  ∑ d∈y.powerset with R < ∑ i∈d,c i,weight y g d
theorem inverse_eq (y:Finset α) (g c : α → ℝ) (R:ℝ)
    (hg:∀ i∈y,0≤ g i ∧ g i≤2/3) (hp:tail y g c R < 1) :
    1/G g (truncation y c R) =
      (∏ i∈y,(1-g i)) * (1 + tail y g c R / (1-tail y g c R)):=by
  have h:=sum_filter_add_sum_filter_not y.powerset (fun d => R < ∑ i∈d,c i) (weight y g)
  simp only [not_lt,weight_sum] at h
  change tail y g c R + (∑ d∈truncation y c R,weight y g d)=1 at h
  rw [weight_trunc y g (truncation y c R) hg (filter_subset _ _)] at h
  have h1 : 0 < 1-tail y g c R:=by linarith
  have h2:G g (truncation y c R)≠0:=by
    intro hz
    rw [hz,mul_zero] at h
    linarith
  field_simp
  linarith
theorem inverse_le (y:Finset α) (g c : α → ℝ) (R:ℝ)
    (hg:∀ i∈y,0≤ g i ∧ g i≤2/3)
    (hd:(∑ i∈y,c i * g i) < R) :
    1/G g (truncation y c R)≤(∏ i∈y,(1-g i)) *
      (1 + (∑ i∈y,(c i)^2 * (g i * (1-g i))) / (R - ∑ i∈y,c i * g i)^2):=by
  have hi (i : α) (_:i∈y) (d:Finset α) (_:d∈y.powerset) :
      flag i d * flag i d=flag i d:=by
    unfold flag
    split <;> simp
  have hp:(∑ d∈y.powerset with R < ∑ i∈y,c i * flag i d,weight y g d) =
      tail y g c R:=by
    unfold tail
    congr 1
    apply filter_congr
    intro d hd
    have h (i : α):c i * flag i d=if i∈d then c i else 0:=by
      simp [flag]
    simp only [h,sum_ite_mem,inter_eq_right.mpr (mem_powerset.mp hd)]
  have ho:=bernoulli_odds y.powerset y (weight y g) flag c g R
    (weight_nonneg y g hg) hi (weight_moments y g) hd
  dsimp only at ho
  rw [hp] at ho
  rw [inverse_eq y g c R hg ho.1]
  exact mul_le_mul_of_nonneg_left (add_le_add_right ho.2 _) (prod_nonneg fun i hi => by
    linarith [(hg i hi).2])
end
end A192718.Split.Selberg
end

-- ExpTail
section
namespace A192718.Split.Selberg
open Finset
noncomputable section
variable {α:Type*} [DecidableEq α]
theorem exp_moment (y:Finset α) (g c : α → ℝ) (u:ℝ) :
    (∑ d∈y.powerset,weight y g d * Real.exp (u * ∑ i∈d,c i)) =
      ∏ i∈y,(g i * Real.exp (u*c i) + (1-g i)):=by
  rw [prod_add]
  apply sum_congr rfl
  intro d _
  rw [weight,mul_sum,Real.exp_sum,prod_mul_distrib]
  ring
theorem exp_tail (y:Finset α) (g c : α → ℝ) (R u:ℝ)
    (hg:∀ i∈y,0≤ g i ∧ g i≤2/3) (hu : 0≤ u) :
    tail y g c R≤ Real.exp ((∑ i∈y,g i * (Real.exp (u*c i)-1)) - u*R):=by
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),tail,sum_mul]
  refine le_trans ?_ ((exp_moment y g c u).le.trans ?_)
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun d => R < ∑ i∈d,c i) y.powerset)
      (fun d hd _ => mul_nonneg (weight_nonneg y g hg d hd) (Real.exp_pos _).le))
    apply sum_le_sum
    intro d hd
    obtain ⟨hy,h⟩:=mem_filter.mp hd
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le hu))
      (weight_nonneg y g hg d hy)
  · rw [Real.exp_sum]
    apply prod_le_prod
    · intro i hi
      exact add_nonneg (mul_nonneg (hg i hi).1 (Real.exp_pos _).le) (by linarith [(hg i hi).2])
    · intro i _
      linarith [Real.add_one_le_exp (g i * (Real.exp (u*c i)-1))]
theorem inverse_exp (y:Finset α) (g c : α → ℝ) (R u b:ℝ)
    (hg:∀ i∈y,0≤ g i ∧ g i≤2/3) (hu : 0≤ u)
    (hm:(∑ i∈y,g i * (Real.exp (u*c i)-1))≤ b)
    (hb:Real.exp (b-u*R)≤1/2) :
    1/G g (truncation y c R) ≤
      (∏ i∈y,(1-g i)) * (1 + 2 * Real.exp (b-u*R)):=by
  have h:=(exp_tail y g c R u hg hu).trans (Real.exp_le_exp.mpr (sub_le_sub_right hm (u*R)))
  have h1:tail y g c R < 1:=by linarith
  rw [inverse_eq y g c R hg h1]
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (prod_nonneg fun i hi => by linarith [(hg i hi).2])
  rw [div_le_iff₀ (by linarith : 0 < 1-tail y g c R)]
  nlinarith [mul_nonneg (Real.exp_pos (b-u*R)).le (show 0≤1/2-tail y g c R by linarith)]
end
end A192718.Split.Selberg
end

-- SelbergError
section
namespace A192718.Split.Selberg
open Finset
noncomputable section
private lemma prod_inj {d e:Finset ℕ}
    (hd:∀ q∈d,q.Prime) (he:∀ q∈e,q.Prime)
    (h:(∏ q∈d,q) = ∏ q∈e,q):d=e:=by
  have sub (a b:Finset ℕ) (ha:∀ q∈a,q.Prime) (hb:∀ q∈b,q.Prime)
      (heq:(∏ q∈a,q) = ∏ q∈b,q):a ⊆ b:=by
    intro q hq
    have hv:q ∣ ∏ p∈b,p:=heq ▸ dvd_prod_of_mem (fun p => p) hq
    obtain ⟨r,hr,hqr⟩:=((ha q hq).prime.dvd_finsetProd_iff (fun p => p)).mp hv
    exact (Nat.prime_dvd_prime_iff_eq (ha q hq) (hb r hr)).mp hqr ▸ hr
  exact Subset.antisymm (sub _ _ hd he h) (sub _ _ he hd h.symm)
private lemma large_divisor_count (d:Finset ℕ) (hd:∀ q∈d,q.Prime) :
    2^d.card≤(∏ q∈d,q).divisors.card:=by
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun a:Finset ℕ => ∏ q∈a,q)
  · intro a ha
    exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset a d (fun q => q) (mem_powerset.mp ha),
      (prod_pos fun q hq => (hd q hq).pos).ne'⟩
  · intro a ha b hb he
    exact prod_inj (fun q hq => hd q (mem_powerset.mp ha hq))
      (fun q hq => hd q (mem_powerset.mp hb hq)) he
private lemma square_sum (X:ℕ) (Y C:ℝ) (p:ℕ) (D:Finset (Finset ℕ))
    (hp : 1≤ p) (h0 : ∅∈D) (hc : 0≤ C)
    (hdiv:∀ n≤ X,(n.divisors.card:ℝ)≤ C)
    (hcut:∀ d∈D,(∀ q∈d,q.Prime) ∧ (∏ q∈d,q)≤ X ∧
      (p:ℝ)*((∏ q∈d,q:ℕ):ℝ)^2≤ Y) :
    2*(∑ d∈D,(22:ℝ)^d.card)^2≤2*C^10*Y*(p:ℝ)⁻¹:=by
  obtain ⟨d,hd,hmax⟩:=exists_max_image D (fun e => ∏ q∈e,q) ⟨∅,h0⟩
  let R:=∏ q∈d,q
  have hsize:D.card≤ R:=by
    have hcard:(Icc 1 R).card=R:=by simp [Nat.card_Icc]
    rw [← hcard]
    apply card_le_card_of_injOn (fun e:Finset ℕ => ∏ q∈e,q)
    · intro e he
      exact mem_Icc.mpr ⟨prod_pos (fun q hq => ((hcut e he).1 q hq).pos),hmax e he⟩
    · intro e he f hf h
      exact prod_inj (hcut e he).1 (hcut f hf).1 h
  have hwt (e:Finset ℕ) (he:e∈D):(22:ℝ)^e.card≤ C^5:=by
    have hl:(2:ℝ)^e.card≤((∏ q∈e,q).divisors.card:ℝ):=by
      exact_mod_cast large_divisor_count e (hcut e he).1
    have h:=hl.trans (hdiv _ (hcut e he).2.1)
    calc
      _≤((2:ℝ)^5)^e.card:=pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _=((2:ℝ)^e.card)^5:=by rw [← pow_mul,Nat.mul_comm,pow_mul]
      _≤_:=pow_le_pow_left₀ (by positivity) h _
  have hsum:(∑ e∈D,(22:ℝ)^e.card)≤(R:ℝ)*C^5:=by
    apply (sum_le_card_nsmul D _ _ hwt).trans
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by positivity)
  have hp' : 0 < (p:ℝ):=by exact_mod_cast hp
  rw [← div_eq_mul_inv,le_div_iff₀ hp']
  calc
    _≤2*((R:ℝ)*C^5)^2*p:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum _) (by norm_num)) hp'.le
    _=2*C^10*((p:ℝ)*(R:ℝ)^2):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (hcut d hd).2.2 (by positivity)
theorem aggregate_error (ε:ℝ) (hε : 0 < ε) :
    ∃ C:ℝ,0 < C ∧ ∀ (X:ℕ) (Y:ℝ),1≤ X → 0≤ Y →
      ∀ P ⊆ Icc 1 X,∀ D:ℕ → Finset (Finset ℕ),
        (∀ p∈P,∅∈D p) →
        (∀ p∈P,∀ d∈D p,(∀ q∈d,q.Prime) ∧ (∏ q∈d,q)≤ X ∧
          (p:ℝ)*((∏ q∈d,q:ℕ):ℝ)^2≤ Y) →
        (∑ p∈P,2*(∑ d∈D p,(22:ℝ)^d.card)^2) ≤
          C*(X:ℝ)^ε*Y*(1+Real.log X):=by
  obtain ⟨c,hc,hdiv⟩:=divisor_uniform (ε/10) (by positivity)
  refine ⟨2*c^10,by positivity,?_⟩
  intro X Y hX hY P hP D h0 hcut
  let K:=c*(X:ℝ)^(ε/10)
  have hK : 0≤ K:=by unfold K; positivity
  have he : 2*K^10=2*c^10*(X:ℝ)^ε:=by
    unfold K
    rw [mul_pow,← Real.rpow_mul_natCast (by positivity : 0≤(X:ℝ)),
      show ε/10*((10:ℕ):ℝ)=ε by norm_num,mul_assoc]
  have hrec : ∑ p∈P,(p:ℝ)⁻¹≤1+Real.log X:=by
    apply (sum_le_sum_of_subset_of_nonneg hP (fun p _ _ => by positivity)).trans
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
      harmonic_le_one_add_log X
  calc
    _≤∑ p∈P,2*K^10*Y*(p:ℝ)⁻¹:=sum_le_sum fun p hp =>
      square_sum X Y K p (D p) (mem_Icc.mp (hP hp)).1 (h0 p hp) hK
        (fun n hn => hdiv X n hX hn) (hcut p hp)
    _≤_:=by
      rw [← mul_sum,← he]
      exact mul_le_mul_of_nonneg_left hrec (by positivity)
end
end A192718.Split.Selberg
end

-- SelbergCost
section
namespace A192718.Split.Selberg
open Finset
noncomputable section
def cutoff (Q:ℕ → Finset ℕ) (Y:ℝ) (p:ℕ):Finset (Finset ℕ) :=
  truncation (Q p) (fun q => Real.log q) ((Real.log Y - Real.log p)/2)
theorem cutoff_empty (Q:ℕ → Finset ℕ) {Y:ℝ} {p:ℕ}
    (hp : 0 < p) (hy:(p:ℝ)≤ Y) : ∅∈cutoff Q Y p:=by
  have h:=Real.log_le_log (show 0 < (p:ℝ) by positivity) hy
  rw [cutoff,truncation,mem_filter,sum_empty]
  exact ⟨mem_powerset.mpr (empty_subset _),by linarith⟩
theorem cutoff_subset (Q:ℕ → Finset ℕ) {Y:ℝ} {p:ℕ} {d:Finset ℕ}
    (hd:d∈cutoff Q Y p):d ⊆ Q p :=
  mem_powerset.mp (mem_filter.mp hd).1
theorem cutoff_bound (Q:ℕ → Finset ℕ) {Y:ℝ} {p:ℕ} {d:Finset ℕ}
    (hY : 0 < Y) (hp : 0 < p) (hq:∀ q∈Q p,q.Prime)
    (hd:d∈cutoff Q Y p) :
    (p:ℝ)*((∏ q∈d,q:ℕ):ℝ)^2≤ Y:=by
  have hpos (q:ℕ) (h:q∈d) : 0 < (q:ℝ):=by
    exact_mod_cast (hq _ (cutoff_subset Q hd h)).pos
  have hp' : 0 < (p:ℝ):=by positivity
  have hd':=prod_pos hpos
  have hh:(∑ q∈d,Real.log q)≤(Real.log Y - Real.log p)/2:=(mem_filter.mp hd).2
  rw [Nat.cast_prod,← Real.log_le_log_iff (by positivity) hY,
    Real.log_mul hp'.ne' (pow_ne_zero 2 hd'.ne'),Real.log_pow,
    Real.log_prod (fun q h => (hpos q h).ne')]
  norm_num
  linarith
theorem cost_sum (ε:ℝ) (hε : 0 < ε) :
    ∃ C:ℝ,0 < C ∧ ∀ (X:ℕ) (Y:ℝ),1≤ X → 0 < Y → Y≤ X →
      ∀ (P:Finset ℕ) (Q:ℕ → Finset ℕ) (g:ℕ → ℝ) (n:ℕ),
        (∀ p∈P,p.Prime ∧ (p:ℝ)≤ Y) → (∀ p∈P,Q p ⊆ P) →
        (∀ p∈P,0≤ g p ∧ g p≤2/3) →
        (∑ p∈P,cost g (cutoff Q Y) n p) ≤
          n * (∑ p∈P,g p / G g (cutoff Q Y p)) + C*(X:ℝ)^ε*Y*(1+Real.log X):=by
  obtain ⟨C,hC,h⟩:=aggregate_error ε hε
  refine ⟨C,hC,?_⟩
  intro X Y hX hy hyx P Q g n hp hq hg
  have h0 (p:ℕ) (h:p∈P) : ∅∈cutoff Q Y p :=
    cutoff_empty Q (hp p h).1.pos (hp p h).2
  have hP:P ⊆ Icc 1 X:=by
    intro p h
    exact mem_Icc.mpr ⟨(hp p h).1.pos,by exact_mod_cast (hp p h).2.trans hyx⟩
  have herr:=h X Y hX hy.le P hP (cutoff Q Y) h0
  simp only [cost,sum_add_distrib,mul_sum,mul_div_assoc]
  apply add_le_add le_rfl
  refine le_trans (b:=∑ p∈P,2*(∑ d∈cutoff Q Y p,(22:ℝ)^d.card)^2) ?_ (herr ?_)
  · apply sum_le_sum
    intro p h
    have hG:=G_ge_one (Q p) (cutoff Q Y p) g
      (fun q h' => hg q (hq p h h')) (fun _ h' => cutoff_subset Q h') (h0 p h)
    rw [← mul_div_assoc]
    exact div_le_self (by positivity) (one_le_pow₀ hG)
  · intro p h d hd
    have ht (q:ℕ) (hq':q∈Q p):q.Prime:=(hp q (hq p h hq')).1
    have hm:=cutoff_bound Q hy (hp p h).1.pos ht hd
    have ha:(1:ℝ)≤ p:=by exact_mod_cast (hp p h).1.pos
    have hb:(1:ℝ)≤((∏ q∈d,q:ℕ):ℝ):=by
      exact_mod_cast (show 0 < ∏ q∈d,q from prod_pos (fun q hq' =>
        (ht q (cutoff_subset Q hd hq')).pos))
    refine ⟨fun q hq' => ht q (cutoff_subset Q hd hq'),?_,hm⟩
    have hh:=(le_mul_of_one_le_left (sq_nonneg _) ha).trans (hm.trans hyx)
    exact_mod_cast (show ((∏ q∈d,q:ℕ):ℝ)≤ X by nlinarith)
end
end A192718.Split.Selberg
end

-- MainCost
section
namespace A192718.Split.Selberg
open Finset
noncomputable section
def boundAt (A:Finset ℕ) (g:ℕ → ℝ) (r b:ℝ):Prop :=
  let c:=fun i:ℕ => Real.log i
  let m:=∑ i∈A,c i * g i
  let v:=∑ i∈A,(c i)^2 * (g i * (1-g i))
  (m < r ∧ v / (r-m)^2≤ b) ∨
    ∃ u:ℝ,0≤ u ∧
      let t:=Real.exp ((∑ i∈A,g i * (Real.exp (u*c i)-1)) - u*r)
      t≤1/2 ∧ 2*t≤ b
def hazard (A:Finset ℕ) (g:ℕ → ℝ) (b:ℝ) :=
  (∏ i∈A,(1-g i)) * (1+b)
theorem boundAt.le {A:Finset ℕ} {g:ℕ → ℝ} {r b:ℝ}
    (h:boundAt A g r b) (hg:∀ i∈A,0≤ g i ∧ g i≤2/3) :
    1/G g (truncation A (fun i => Real.log i) r)≤ hazard A g b:=by
  have hm : 0≤∏ i∈A,(1-g i):=prod_nonneg fun i hi => by linarith [(hg i hi).2]
  unfold hazard
  rcases h with ⟨hl,hb⟩|⟨u,hu,ht,hb⟩
  · exact (inverse_le A g (fun i => Real.log i) r hg hl).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hb _) hm)
  · exact (inverse_exp A g (fun i => Real.log i) r u _ hg hu le_rfl ht).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hb _) hm)
theorem main_cost (ε:ℝ) (hε : 0 < ε) :
    ∃ C:ℝ,0 < C ∧ ∀ (X:ℕ) (Y:ℝ),1≤ X → 0 < Y → Y≤ X →
      ∀ (P:Finset ℕ) (Q:ℕ → Finset ℕ) (g b:ℕ → ℝ) (n:ℕ),
        (∀ p∈P,p.Prime ∧ (p:ℝ)≤ Y) → (∀ p∈P,Q p ⊆ P) →
        (∀ p∈P,0≤ g p ∧ g p≤2/3) →
        (∀ p∈P,boundAt (Q p) g ((Real.log Y - Real.log p)/2) (b p)) →
        (∑ p∈P,cost g (cutoff Q Y) n p) ≤
          n * (∑ p∈P,g p * hazard (Q p) g (b p)) + C*(X:ℝ)^ε*Y*(1+Real.log X):=by
  obtain ⟨C,hC,h⟩:=cost_sum ε hε
  refine ⟨C,hC,?_⟩
  intro X Y hx hy hxy P Q g b n hp hq hg hb
  apply (h X Y hx hy hxy P Q g n hp hq hg).trans
  refine add_le_add_left (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)) _
  intro p hpm
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left ((hb p hpm).le (fun i hi => hg i (hq p hpm hi))) (hg p hpm).1
end
end A192718.Split.Selberg
end

-- Budget
section
namespace A192718.Split.Selberg
open Finset
noncomputable section
theorem two_ranges (A P:Finset ℕ) (hA:A ⊆ P) (Q:ℕ → Finset ℕ)
    (g b:ℕ → ℝ) (ha:∀ p∈A,Q p=A.filter (· < p))
    (hg:∀ p∈P,0≤ g p ∧ g p≤2/3)
    (hsmall:(∑ p∈A,g p * (∏ i∈Q p,(1-g i)) * b p) ≤
      84/1000 * ∏ i∈A,(1-g i))
    (hlarge:(∑ p∈P \ A,g p * hazard (Q p) g (b p)) ≤
      882/1000 * ∏ i∈A,(1-g i)) :
    (∑ p∈P,g p * hazard (Q p) g (b p))≤1 - (∏ i∈A,(1-g i))/30:=by
  let w:=fun p => g p * hazard (Q p) g (b p)
  have h:=subtract_main A P hA g 1 w
  simp only [Nat.cast_one,one_mul] at h
  have he:(∑ p∈A,(w p - g p * ∏ q∈A.filter (· < p),(1-g q))) =
      ∑ p∈A,g p * (∏ i∈Q p,(1-g i)) * b p:=by
    apply sum_congr rfl
    intro p hp
    unfold w hazard
    rw [ha p hp]
    ring
  rw [he] at h
  have hn : 0≤∏ i∈A,(1-g i):=prod_nonneg fun i hi => by linarith [(hg i (hA hi)).2]
  unfold w at h
  linarith
theorem budget (ε:ℝ) (hε : 0 < ε) :
    ∃ C:ℝ,0 < C ∧ ∀ (X:ℕ) (Y:ℝ),1≤ X → 0 < Y → Y≤ X →
    ∀ (P A:Finset ℕ) (Q:ℕ → Finset ℕ) (g b:ℕ → ℝ) (n:ℕ) (target:ℝ),
      (∀ p∈P,p.Prime ∧ (p:ℝ)≤ Y) →
      (∀ p∈P,∀ q∈Q p,q∈P ∧ q < p) →
      (∀ p∈P,0≤ g p ∧ g p≤2/3) →
      (∀ p∈P,boundAt (Q p) g ((Real.log Y - Real.log p)/2) (b p)) →
      A ⊆ P → (∀ p∈A,Q p=A.filter (· < p)) →
      (∑ p∈A,g p * (∏ i∈Q p,(1-g i)) * b p)≤84/1000 * ∏ i∈A,(1-g i) →
      (∑ p∈P \ A,g p * hazard (Q p) g (b p))≤882/1000 * ∏ i∈A,(1-g i) →
      target + C*(X:ℝ)^ε*Y*(1+Real.log X)≤(n:ℝ) * (∏ i∈A,(1-g i))/30 →
      ∃ D:ℕ → Finset (Finset ℕ),(∀ p∈P,∀ a∈D p,a ⊆ Q p) ∧
        (∀ p∈P,∅∈D p) ∧ target≤(n:ℝ) - ∑ p∈P,cost g D n p:=by
  obtain ⟨C,hC,hh⟩:=main_cost ε hε
  refine ⟨C,hC,?_⟩
  intro X Y hx hy hxy P A Q g b n t hp hq hg hb hA ha hs hl ht
  refine ⟨cutoff Q Y,fun _ _ _ h => cutoff_subset Q h,
    fun p h => cutoff_empty Q (hp p h).1.pos (hp p h).2,?_⟩
  have h:=hh X Y hx hy hxy P Q g b n hp (fun p h q h' => (hq p h q h').1) hg hb
  have hh':=mul_le_mul_of_nonneg_left (two_ranges A P hA Q g b ha hg hs hl)
    (Nat.cast_nonneg (α:=ℝ) n)
  linarith
end
end A192718.Split.Selberg
end

-- TrueScale
section
namespace A192718.Split
open Finset Filter
noncomputable section
def inputs (ℓ U:ℕ):Finset ℕ :=
  (Ioc 0 U).filter fun t => k ℓ t=1
lemma rectangle (R:Finset ℕ) (F:ℕ → Finset ℕ) (n:ℕ)
    (h:∀ ℓ∈R,n≤(F ℓ).card) :
    ∃ S:Finset (ℕ × ℕ),R.card * n≤ S.card ∧ ∀ p∈S,p.2∈R ∧ p.1∈F p.2:=by
  let G (ℓ:ℕ):=F ℓ ×ˢ {ℓ}
  have hdis:(↑R:Set ℕ).PairwiseDisjoint G:=by
    intro r hr s hs hne
    apply disjoint_left.mpr
    intro p hp hq
    exact hne ((mem_singleton.mp (mem_product.mp hp).2).symm.trans
      (mem_singleton.mp (mem_product.mp hq).2))
  refine ⟨R.biUnion G,?_,?_⟩
  · rw [card_biUnion hdis]
    calc
      _=∑ _r∈R,n:=by simp
      _≤_:=sum_le_sum fun r hr => by simpa [G] using h r hr
  · intro p hp
    obtain ⟨r,hr,hp⟩:=mem_biUnion.mp hp
    obtain ⟨ht,he⟩:=mem_product.mp hp
    rw [mem_singleton.mp he]
    exact ⟨hr,ht⟩
lemma large_rows (f:PowerSeries (ZMod 2)) (hf:Sigma*f=1)
    (R:Finset ℕ) (Z U D C:ℕ) (hu:U≤ Z)
    (hD:∀ n:ℕ,0 < n → n≤16*Z → n.divisors.card≤ D)
    (hR:∀ ℓ∈R,ℓ.Prime ∧ ℓ%8=1 ∧ ℓ*U≤ Z) :
    ((R.filter fun ℓ => C≤(inputs ℓ U).card).card * C) ≤
      (parityCount f true Z + U)*D:=by
  obtain ⟨E,hE,hk⟩:=sparse_inputs f hf true U Z D hu hD
  obtain ⟨S,hs,hS⟩:=rectangle (R.filter fun ℓ => C≤(inputs ℓ U).card)
    (fun ℓ => inputs ℓ U) C (fun _ hr => (mem_filter.mp hr).2)
  apply hs.trans
  refine le_trans (card_le_card_of_injOn Prod.swap ?_ (Prod.swap_injective.injOn)) hE
  rintro ⟨t,ℓ⟩ hp
  obtain ⟨hr,ht⟩:=hS (t,ℓ) hp
  obtain ⟨hl,ho,hz⟩:=hR ℓ (mem_filter.mp hr).1
  obtain ⟨ht',he⟩:=mem_filter.mp ht
  obtain ⟨ht0,htu⟩:=mem_Ioc.mp ht'
  by_contra hh
  have hn:=hk ℓ t hl ho ht0 htu ((Nat.mul_le_mul_left ℓ htu).trans hz) hh
  change k ℓ t=1 at he
  simp [he] at hn
lemma crossing {a C:ℕ → ℕ} {K:ℕ}
    (hs:C 0≤ a 0) (he:a K < C K) :
    ∃ i∈range K,C i≤ a i ∧ a (i+1) < C (i+1):=by
  induction K with
  | zero => omega
  | succ i ih =>
    by_cases hi:C i≤ a i
    · exact ⟨i,mem_range.mpr (lt_add_one i),hi,he⟩
    obtain ⟨j,hj,h⟩:=ih (by omega)
    exact ⟨j,range_mono (Nat.le_succ i) hj,h⟩
lemma row_choice (R:Finset ℕ) (a:ℕ → ℕ → ℕ) (C:ℕ → ℕ) (K n:ℕ)
    (hs:∀ ℓ∈R,C 0≤ a ℓ 0)
    (he:(R.filter fun ℓ => C K≤ a ℓ K).card + K*n < R.card) :
    ∃ i∈range K,∃ F ⊆ R,n≤ F.card ∧
      ∀ ℓ∈F,C i≤ a ℓ i ∧ a ℓ (i+1) < C (i+1):=by
  let H:=R.filter fun ℓ => C K≤ a ℓ K
  let G (i:ℕ):=R.filter fun ℓ => C i≤ a ℓ i ∧ a ℓ (i+1) < C (i+1)
  have hsub:R ⊆ H ∪ (range K).biUnion G:=by
    intro ℓ hℓ
    by_cases h:C K≤ a ℓ K
    · exact mem_union_left _ (mem_filter.mpr ⟨hℓ,h⟩)
    obtain ⟨i,hi,hg⟩:=crossing (a:=a ℓ) (C:=C) (K:=K) (hs ℓ hℓ) (by omega)
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hℓ,hg⟩⟩)
  by_contra h
  have hc (i:ℕ) (hi:i∈range K):(G i).card≤ n:=by
    by_contra! hn
    exact h ⟨i,hi,G i,filter_subset _ _,hn.le,fun _ hr => (mem_filter.mp hr).2⟩
  apply (not_le.mpr he)
  apply (card_le_card hsub).trans
  apply (card_union_le _ _).trans
  exact Nat.add_le_add_left (card_biUnion_le.trans ((sum_le_sum hc).trans_eq (by simp))) _
def certifiedInputs (ℓ U C:ℕ):Prop :=
  ∃ B N:ℕ,2308 < B ∧ (∃ j:ℕ,B=2^j) ∧ 98304*B < ℓ ∧
    ℓ*N < B^3 ∧ N*(384*B^2)≤ U ∧
    2*(C:ℝ)≤((N*Real.log 2 - Real.log ((N:ℝ)+1)) / Real.log N - (98304*B+2:ℝ)) *
      ((B/64:ℕ):ℝ)
lemma certifiedInputs.bound {ℓ U C:ℕ}
    (h:certifiedInputs ℓ U C) (hl : ℓ.Prime) (ho : ℓ%8=1) :
    C≤(inputs ℓ U).card:=by
  obtain ⟨B,N,hb,hd,hℓ,hn,hu,hc⟩:=h
  have hh:=hc.trans (row_supply_chebyshev B ℓ U N hb hd hl ho hℓ hn hu)
  change 2*(C:ℝ)≤2*((inputs ℓ U).card:ℝ) at hh
  exact_mod_cast (le_of_mul_le_mul_left hh (by norm_num:(0:ℝ) < 2))
def sievedShifts (B U₀ U ℓ M C₁ D E:ℕ):Prop :=
  ∃ X:Finset ℕ,X.card≤ E ∧ ∀ t∈Ioc 0 U₀,t ∉ X →
    ∃ S:Finset ℕ,M + C₁*D≤ S.card ∧ ∀ d∈S,admissibleColumn B U ℓ t d
lemma selected_row {B L U₀ U ℓ Z M C₀ C₁ D E:ℕ}
    (hl : ℓ.Prime) (ho : ℓ%8=1) (hb : 1 < B) (hu:U₀≤ U)
    (hz : ℓ*U≤ Z) (hL : 4*(B*ℓ)≤(B*L)^2) (hD:∀ n≤ B*U,n.divisors.card≤ D)
    (ha:C₀≤(inputs ℓ U₀).card) (hc:(inputs ℓ U).card < C₁)
    (hs:sievedShifts B U₀ U ℓ M C₁ D E) :
    ∃ F:Finset ℕ,(C₀-E)*M≤ F.card ∧ ∀ d∈F,discrepancy true B L Z (d,ℓ):=by
  obtain ⟨X,hX,hS⟩:=hs
  let A:=insert 0 (inputs ℓ U)
  let T:=inputs ℓ U₀ \ X
  have hA:A.card≤ C₁:=(card_insert_le _ _).trans hc
  have hT:C₀-E≤ T.card:=by
    have:=le_card_sdiff X (inputs ℓ U₀)
    unfold T
    omega
  have hZ:B*U*(B*ℓ)≤ Z*B^2:=by
    rw [show B*U*(B*ℓ) = ℓ*U*B^2 by ring]
    exact Nat.mul_le_mul_right _ hz
  have h₁ (r:ℕ) (hr:r∈A):r≤ U:=by
    rcases mem_insert.mp hr with rfl | h
    · exact Nat.zero_le _
    exact (mem_Ioc.mp (mem_filter.mp h).1).2
  have h₂ (r:ℕ) (hr:r≤ U) (hk:k ℓ r≠0):r∈A:=by
    by_cases h:r=0
    · exact mem_insert.mpr (.inl h)
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hr⟩,
      (show ∀ z:ZMod 2,z≠0 → z=1 by decide) _ hk⟩))
  have h₃ (t:ℕ) (ht:t∈T) : 0 < t ∧ t≤ U ∧ k ℓ t≠0:=by
    obtain ⟨hr,he⟩:=mem_filter.mp (mem_sdiff.mp ht).1
    obtain ⟨hp,hu'⟩:=mem_Ioc.mp hr
    exact ⟨hp,hu'.trans hu,by rw [he]; exact one_ne_zero⟩
  have hs' (t:ℕ) (ht:t∈T) :
      ∃ S:Finset ℕ,M + A.card*D≤ S.card ∧ ∀ d∈S,admissibleColumn B U ℓ t d:=by
    obtain ⟨ht',hn⟩:=mem_sdiff.mp ht
    obtain ⟨S,hn',hs'⟩:=hS t (mem_filter.mp ht').1 hn
    exact ⟨S,(Nat.add_le_add_left (Nat.mul_le_mul_right _ hA) _).trans hn',hs'⟩
  obtain ⟨F,hn,hF⟩:=isolate_row hb hl (by omega) hZ hL hD A T (mem_insert_self _ _) h₁ h₂ h₃ hs'
  exact ⟨F,(Nat.mul_le_mul_right M hT).trans hn,hF⟩
end
end A192718.Split
end

-- Alternating
section
namespace A192718.Split
open Finset
noncomputable section
private lemma root_unique_le {B R u v:ℕ} (hB:∃ j:ℕ,B=2^j)
    (hR : 8*B ∣ R) (hu:R < u) (hv:v < R+3*B) (hle:u≤ v)
    (hou:Odd u) (hov:Odd v) (he:u^2 ≡ v^2 [MOD B*16]):u=v:=by
  have hd:B*16 ∣ (v+u)*(v-u):=by rw [← Nat.sq_sub_sq]; exact he.dvd'
  have co (t:ℕ) (ht:Odd t):(B*16).Coprime t:=by
    obtain ⟨j,rfl⟩:=hB
    rw [show 16=2^4 by decide,← pow_add]
    exact ht.coprime_two_left.pow_left _
  obtain ⟨a,ha⟩:=hou
  obtain ⟨b,hb⟩:=hov
  by_cases hm:v%4=u%4
  · have hh:Odd ((v+u)/2):=⟨(v+u)/4,by omega⟩
    have hr:v+u=(v+u)/2*2:=by omega
    rw [hr,mul_assoc] at hd
    have ht:=(co _ hh).dvd_of_dvd_mul_left hd
    by_contra hn
    have:=Nat.le_of_dvd (by omega : 0 < 2*(v-u)) ht
    omega
  · have hh:Odd ((v-u)/2):=⟨(v-u)/4,by omega⟩
    have hr:v-u=(v-u)/2*2:=by omega
    rw [hr,mul_left_comm] at hd
    have ht:=(co _ hh).dvd_of_dvd_mul_left hd
    have hr':B*16 ∣ R*4:=by obtain ⟨i,rfl⟩:=hR; exact ⟨2*i,by ring⟩
    have:=Nat.le_of_dvd (by omega : 0 < (v+u)*2-R*4) (Nat.dvd_sub ht hr')
    omega
private lemma root_unique {B R u v:ℕ} (hB:∃ j:ℕ,B=2^j)
    (hR : 8*B ∣ R) (hu:R < u ∧ u < R+3*B) (hv:R < v ∧ v < R+3*B)
    (hou:Odd u) (hov:Odd v) (he:u^2 ≡ v^2 [MOD B*16]):u=v:=by
  rcases le_total u v with h|h
  · exact root_unique_le hB hR hu.1 hv.2 h hou hov he
  · exact (root_unique_le hB hR hv.1 hu.2 h hov hou he.symm).symm
private def rootsBelow (B d:ℕ):Finset ℕ :=
  (range (d+1)).filter fun u => Odd u ∧ u^2 < d ∧ u^2+B*7 ≡ d [MOD B*16]
private lemma root_mem {B d u:ℕ}:u∈rootsBelow B d ↔
    Odd u ∧ u^2 < d ∧ u^2+B*7 ≡ d [MOD B*16]:=by
  rw [rootsBelow,mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨by nlinarith [h.2.1],h⟩⟩
private lemma left_count {B ℓ d:ℕ} (hb : 0 < B) (hl : ℓ%16=1) :
    (∑ t∈(range (d+1)).filter (fun t => 0 < t ∧ oddSq (d-B*t)),
      (if ℓ*t%16=7 ∧ false=false then (1:ZMod 2) else 0)) =
    ((rootsBelow B d).card:ZMod 2):=by
  have hm (t:ℕ) : ℓ*t%16=t%16:=by rw [Nat.mul_mod,hl,one_mul,Nat.mod_mod]
  simp only [hm,and_true,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 1
  apply card_bij (fun t _ => (d-B*t).sqrt)
  · intro t ht
    obtain ⟨ht,ht7⟩:=mem_filter.mp ht
    obtain ⟨_,hp,ho,hq⟩:=mem_filter.mp ht
    have a:=Nat.mul_pos hb hp
    have h7 : 7 ≡ t [MOD 16]:=ht7.symm
    refine root_mem.mpr ⟨?_,by omega,?_⟩
    · rw [Nat.odd_iff]
      rw [← hq,pow_two,Nat.mul_mod] at ho
      by_contra hn
      rw [show (d-B*t).sqrt%2=0 by omega] at ho
      norm_num at ho
    · rw [hq]
      exact ((h7.mul_left' B).add_left (d-B*t)).trans (by rw [Nat.sub_add_cancel (by omega:B*t≤ d)])
  · intro t ht s hs he
    obtain ⟨_,_,ho,hq⟩:=mem_filter.mp (mem_filter.mp ht).1
    obtain ⟨_,_,ho',hq'⟩:=mem_filter.mp (mem_filter.mp hs).1
    change (d-B*t).sqrt=(d-B*s).sqrt at he
    rw [he] at hq
    exact Nat.eq_of_mul_eq_mul_left hb (by omega)
  · intro u hu
    obtain ⟨ho,hlt,he⟩:=root_mem.mp hu
    have hd:u^2 ≡ d [MOD B]:=by
      have hv:B*7 ≡ 0 [MOD B]:=(dvd_mul_right B 7).modEq_zero_nat
      exact ((hv.add_left _).symm.trans (he.of_dvd (dvd_mul_right B 16)))
    obtain ⟨t,ht⟩:=hd.dvd'
    have hs:d=u^2+B*t:=by omega
    rw [hs] at he
    have ht7 : 7 ≡ t [MOD 16]:=by
      have he':=Nat.ModEq.add_left_cancel' _ he
      rw [Nat.ModEq,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at he'
      exact Nat.eq_of_mul_eq_mul_left hb he'
    have ht':t≤ B*t:=Nat.le_mul_of_pos_left _ hb
    have hs':d-B*t=u^2:=by omega
    have hm':u%2=1:=Nat.odd_iff.mp ho
    refine ⟨t,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),?_,?_⟩,ht7.symm⟩,?_⟩
    · by_contra! h; rw [show t=0 by omega,mul_zero] at hs; omega
    · rw [hs']
      unfold oddSq
      simp [pow_two,Nat.sqrt_eq,Nat.mul_mod,hm']
    · rw [hs',pow_two,Nat.sqrt_eq]
private def rightCount (B ℓ d:ℕ):ZMod 2 :=
  ∑ s∈(range (B*ℓ+1)).filter (fun s => 0 < s ∧ oddSq (B*ℓ-s)),
    if d*s%16=7 ∧ false=false then 1 else 0
private def differs (B ℓ d:ℕ):Prop :=
  ((rootsBelow B d).card:ZMod 2)≠rightCount B ℓ d
private lemma alternates {B R r ℓ d e:ℕ} (hB:∃ j:ℕ,B=2^j)
    (hR : 8*B ∣ R) (hr:R+B < r ∧ r < R+2*B) (ho:Odd r)
    (hd:R^2 < d ∧ d < (R+B)^2) (he:(R+2*B)^2 < e ∧ e < (R+3*B)^2)
    (hd':r^2+B*7 ≡ d [MOD B*16]) (he':r^2+B*7 ≡ e [MOD B*16]) :
    differs B ℓ d ∨ differs B ℓ e:=by
  have de:=hd'.symm.trans he'
  have hdr:d < r^2:=hd.2.trans_le (Nat.pow_le_pow_left hr.1.le 2)
  have hre:r^2 < e:=(Nat.pow_le_pow_left hr.2.le 2).trans_lt he.1
  have hs:rootsBelow B e=insert r (rootsBelow B d):=by
    ext u
    rw [mem_insert,root_mem,root_mem]
    constructor
    · rintro ⟨hu,hue,hc⟩
      by_cases hu':u^2 < d
      · exact Or.inr ⟨hu,hu',hc.trans de.symm⟩
      · apply Or.inl
        apply root_unique hB hR _ ⟨by omega,by omega⟩ hu ho
          (Nat.ModEq.add_right_cancel' _ (hc.trans he'.symm))
        constructor
        · by_contra! h
          exact hu' ((Nat.pow_le_pow_left h 2).trans_lt hd.1)
        · by_contra! h
          exact not_lt_of_ge (Nat.pow_le_pow_left h 2) (hue.trans he.2)
    · rintro (rfl|⟨hu,hud,hc⟩)
      · exact ⟨ho,hre,he'⟩
      · exact ⟨hu,hud.trans (hdr.trans hre),hc.trans de⟩
  have hh:rightCount B ℓ d=rightCount B ℓ e:=by
    apply sum_congr rfl
    intro s _
    rw [show d*s%16=e*s%16 from (de.of_dvd (dvd_mul_left 16 B)).mul_right s]
  have hn:r ∉ rootsBelow B d:=fun h => not_lt_of_ge hdr.le (root_mem.mp h).2.1
  unfold differs
  rw [hs,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,hh]
  by_cases h:((rootsBelow B d).card:ZMod 2)=rightCount B ℓ e
  · right; rw [h]; simp
  · exact Or.inl h
def linearColumn (B ℓ U r d:ℕ):Prop :=
  r^2+B*7 ≡ d [MOD B*16] ∧ d≤ B*U ∧
  ∀ s∈(range (B*ℓ+1)).filter (fun s => 0 < s ∧ oddSq (B*ℓ-s)),Nat.Coprime d s
private lemma odd_class {B r d:ℕ} (hb : 8 ∣ B) (hr:Odd r)
    (he:r^2+B*7 ≡ d [MOD B*16]):d%8=1:=by
  have hm:B*7 ≡ 0 [MOD 8]:=(dvd_mul_of_dvd_left hb 7).modEq_zero_nat
  have hm':r^2 ≡ d [MOD 8]:=(hm.add_left _).symm.trans (he.of_dvd (by exact dvd_mul_of_dvd_left hb 16))
  rw [← show r^2%8=d%8 from hm',pow_two,Nat.mul_mod]
  have h:=Nat.odd_iff.mp hr
  have hr':r%8=1 ∨ r%8=3 ∨ r%8=5 ∨ r%8=7:=by omega
  rcases hr' with e|e|e|e <;> rw [e]
theorem alternating_row {B ℓ U L Z M:ℕ} (hB:∃ j:ℕ,B=2^j)
    (hb : 8 ∣ B) (hl : ℓ.Prime) (ho : ℓ%16=1) (hZ : ℓ*U≤ Z)
    (hL : 4*(B*ℓ)≤(B*L)^2) (T:Finset ℕ) (R:ℕ → ℕ)
    (hT:∀ r∈T,8*B ∣ R r ∧ R r+B < r ∧ r < R r+2*B ∧ Odd r)
    (hs:∀ r∈T,∃ A C:Finset ℕ,M≤ A.card ∧ M≤ C.card ∧
      (∀ d∈A,linearColumn B ℓ U r d ∧ (R r)^2 < d ∧ d < (R r+B)^2) ∧
      (∀ e∈C,linearColumn B ℓ U r e ∧ (R r+2*B)^2 < e ∧ e < (R r+3*B)^2)) :
    ∃ F:Finset ℕ,T.card*M≤ F.card + (B*U).sqrt ∧
      ∀ d∈F,baselinePair false false B L Z U (d,ℓ):=by
  classical
  have hp : 0 < B:=by obtain ⟨j,rfl⟩:=hB; positivity
  have hb':=Nat.le_of_dvd hp hb
  have good (r:ℕ) (hr:r∈T) :
      ∃ A:Finset ℕ,M≤ A.card ∧ ∀ d∈A,linearColumn B ℓ U r d ∧
        (R r)^2 < d ∧ d < (R r+3*B)^2 ∧ differs B ℓ d:=by
    obtain ⟨A,C,ha,hc,hA,hC⟩:=hs r hr
    obtain ⟨hR,h1,h2,hor⟩:=hT r hr
    by_cases h:∀ d∈A,differs B ℓ d
    · refine ⟨A,ha,fun d hd => ?_⟩
      obtain ⟨hc',hd',he'⟩:=hA d hd
      exact ⟨hc',hd',he'.trans_le (Nat.pow_le_pow_left (by omega) 2),h d hd⟩
    push Not at h
    obtain ⟨d,hd,hn⟩:=h
    obtain ⟨hc',hd'⟩:=hA d hd
    refine ⟨C,hc,fun e he => ?_⟩
    obtain ⟨he',ha'⟩:=hC e he
    exact ⟨he',(Nat.pow_le_pow_left (by omega) 2).trans_lt ha'.1,ha'.2,
      (alternates hB hR ⟨h1,h2⟩ hor hd' ha' hc'.1 he'.1).resolve_left hn⟩
  choose! A hA using good
  have disj:(↑T:Set ℕ).PairwiseDisjoint A:=by
    intro r hr t ht hn
    apply disjoint_left.mpr
    intro d hd he
    obtain ⟨hR,h1,h2,hor⟩:=hT r hr
    obtain ⟨hQ,h3,h4,hot⟩:=hT t ht
    obtain ⟨hd',hrd,hdr,_⟩:=(hA r hr).2 d hd
    obtain ⟨he',htd,hdt,_⟩:=(hA t ht).2 d he
    have heq:R r=R t:=by
      rcases lt_trichotomy (R r) (R t) with h|h|h
      · have:=Nat.le_of_dvd (show 0 < R t-R r by omega) (Nat.dvd_sub hQ hR)
        exact False.elim (not_lt_of_ge (Nat.pow_le_pow_left (by omega) 2) (htd.trans hdr))
      · exact h
      · have:=Nat.le_of_dvd (show 0 < R r-R t by omega) (Nat.dvd_sub hR hQ)
        exact False.elim (not_lt_of_ge (Nat.pow_le_pow_left (by omega) 2) (hrd.trans hdt))
    exact hn (root_unique hB hR ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hor hot
      (Nat.ModEq.add_right_cancel' _ (hd'.1.trans he'.1.symm)))
  let F:=T.biUnion A
  let Q:=(Ioc 0 (B*U).sqrt).image fun v => v*v
  refine ⟨F \ Q,?_,?_⟩
  · have hh:T.card*M≤ F.card:=by
      unfold F
      rw [card_biUnion disj]
      simpa using sum_le_sum (s:=T) (f:=fun _ => M) (g:=fun r => (A r).card)
        (fun r hr => (hA r hr).1)
    have hq:Q.card≤(B*U).sqrt:=card_image_le.trans (by simp)
    rw [← card_sdiff_add_card_inter F Q] at hh
    exact hh.trans (Nat.add_le_add_left (card_le_card inter_subset_right |>.trans hq) _)
  intro d hd
  obtain ⟨hd,hq⟩:=mem_sdiff.mp hd
  obtain ⟨r,hr,hd⟩:=mem_biUnion.mp hd
  obtain ⟨⟨hc,hdu,hcop⟩,hpos,_,hne⟩:=(hA r hr).2 d hd
  refine ⟨by omega,hl,by omega,by omega,hdu,hZ,hL,odd_class hb (hT r hr).2.2.2 hc,?_,hcop,?_⟩
  · rintro ⟨v,hv⟩
    apply hq
    refine mem_image.mpr ⟨v,mem_Ioc.mpr ⟨?_,?_⟩,hv.symm⟩
    · by_contra! hn; rw [show v=0 by omega,mul_zero] at hv; omega
    · change d=v*v at hv
      rw [hv] at hdu
      simpa only [Nat.sqrt_eq] using Nat.sqrt_le_sqrt hdu
  · rw [left_count hp ho]
    exact hne
def linearSupply (B ℓ U M:ℕ):Prop :=
  ∀ a x:ℕ,(B*U).sqrt≤8*a → a+B≤(B*U).sqrt → x%8=1 →
  ∃ A:Finset ℕ,M≤ A.card ∧ ∀ d∈A,a^2 < d ∧ d < (a+B)^2 ∧
    x ≡ d [MOD B*16] ∧
    ∀ s∈(range (B*ℓ+1)).filter (fun s => 0 < s ∧ oddSq (B*ℓ-s)),Nat.Coprime d s
private lemma root_blocks {W B:ℕ} (hb : 0 < B) (hb8 : 8 ∣ B) (hw : 64*B≤ W) :
    ∃ (T:Finset ℕ) (R:ℕ → ℕ),W≤128*T.card ∧
      ∀ r∈T,W≤8*R r ∧ R r+3*B≤ W ∧
        8*B ∣ R r ∧ R r+B < r ∧ r < R r+2*B ∧ Odd r:=by
  let K:=W/(32*B)
  let I:=Ico K (2*K)
  let A:=fun i:ℕ => (range (B/2)).image fun j => 8*B*i+B+2*j+1
  have hk : 32*B*K≤ W ∧ W≤64*B*K:=by
    have h:=Nat.div_add_mod W (32*B)
    have h':=Nat.mod_lt W (show 0 < 32*B by omega)
    unfold K
    rw [show 64*B*(W/(32*B))=2*(32*B*(W/(32*B))) by ring]
    omega
  have hh (i r:ℕ) (hr:r∈A i) : 8*B*i+B < r ∧ r < 8*B*i+2*B ∧ Odd r:=by
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hr
    have hj':=mem_range.mp hj
    have he : 2 ∣ B:=dvd_trans (by decide : 2 ∣ 8) hb8
    exact ⟨by omega,by omega,⟨4*B*i+B/2+j,by rw [show 8*B*i=2*(4*B*i) by ring]; omega⟩⟩
  have disj:(↑I:Set ℕ).PairwiseDisjoint A:=by
    intro i _ j _ hn
    apply disjoint_left.mpr
    intro r hi hj
    have h₁:=hh i r hi
    have h₂:=hh j r hj
    rcases lt_or_gt_of_ne hn with h|h
    · have he:=Nat.mul_le_mul_left (8*B) (show i+1≤ j by omega)
      rw [mul_add,mul_one] at he
      omega
    · have he:=Nat.mul_le_mul_left (8*B) (show j+1≤ i by omega)
      rw [mul_add,mul_one] at he
      omega
  have hsize (i:ℕ):(A i).card=B/2:=by
    unfold A
    rw [card_image_of_injective _ (by intro x y h; dsimp at h; omega),card_range]
  have hR (r:ℕ) (hr:r∈I.biUnion A) :
      ∃ x:ℕ,W≤8*x ∧ x+3*B≤ W ∧ 8*B ∣ x ∧ x+B < r ∧ r < x+2*B ∧ Odd r:=by
    obtain ⟨i,hi,hr⟩:=mem_biUnion.mp hr
    obtain ⟨hki,hik⟩:=mem_Ico.mp hi
    refine ⟨8*B*i,?_,?_,dvd_mul_right _ _,hh i r hr⟩
    · rw [show 8*(8*B*i)=64*B*i by ring]
      exact hk.2.trans (Nat.mul_le_mul_left _ hki)
    · have he:=Nat.mul_le_mul_left (8*B) (show i+1≤2*K by omega)
      rw [mul_add,mul_one,show 8*B*(2*K)=16*B*K by ring] at he
      have hk':=hk.1
      rw [show 32*B*K=2*(16*B*K) by ring] at hk'
      omega
  choose! R hR' using hR
  refine ⟨I.biUnion A,R,?_,hR'⟩
  rw [card_biUnion disj]
  simp only [hsize,sum_const,smul_eq_mul,I,Nat.card_Ico]
  have he : 2 ∣ B:=dvd_trans (by decide : 2 ∣ 8) hb8
  rw [show 2*K-K=K by omega,show 128*(K*(B/2))=64*(2*(B/2))*K by ring,
    Nat.mul_div_cancel' he]
  exact hk.2
theorem linearSupply.row {B ℓ U L Z M:ℕ} (hs:linearSupply B ℓ U M)
    (hB:∃ j:ℕ,B=2^j) (hb : 8 ∣ B) (hw : 64*B≤(B*U).sqrt)
    (hl : ℓ.Prime) (ho : ℓ%16=1) (hZ : ℓ*U≤ Z) (hL : 4*(B*ℓ)≤(B*L)^2) :
    ∃ F:Finset ℕ,(B*U).sqrt*M≤128*(F.card + (B*U).sqrt) ∧
      ∀ d∈F,baselinePair false false B L Z U (d,ℓ):=by
  have hp : 0 < B:=by obtain ⟨j,rfl⟩:=hB; positivity
  obtain ⟨T,R,ht,hR⟩:=root_blocks hp hb hw
  have hs' (r a:ℕ) (hr:Odd r) (ha:(B*U).sqrt≤8*a) (ha':a+B≤(B*U).sqrt) :
      ∃ A:Finset ℕ,M≤ A.card ∧
        ∀ d∈A,linearColumn B ℓ U r d ∧ a^2 < d ∧ d < (a+B)^2:=by
    obtain ⟨A,hA,hA'⟩:=hs a (r^2+B*7) ha ha' (odd_class hb hr Nat.ModEq.rfl)
    refine ⟨A,hA,fun d hd => ?_⟩
    obtain ⟨h1,h2,h3,h4⟩:=hA' d hd
    have hdu:=h2.le.trans ((Nat.pow_le_pow_left ha' 2).trans (Nat.sqrt_le' _))
    exact ⟨⟨h3,hdu,h4⟩,h1,h2⟩
  have hA:=alternating_row (M:=M) hB hb hl ho hZ hL T R
    (fun r hr => (hR r hr).2.2) (by
      intro r hr
      obtain ⟨ha,ha',_,_,_,hor⟩:=hR r hr
      obtain ⟨A,hA,hA'⟩:=hs' r (R r) hor ha (by omega)
      obtain ⟨C,hC,hC'⟩:=hs' r (R r+2*B) hor (by omega) (by omega)
      rw [show R r+2*B+B=R r+3*B by omega] at hC'
      exact ⟨A,C,hA,hC,hA',hC'⟩)
  obtain ⟨F,hF,hF'⟩:=hA
  refine ⟨F,(Nat.mul_le_mul_right M ht).trans ?_,hF'⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ hF
theorem linearSupply.aggregate {B U L Z M:ℕ} (hB:∃ j:ℕ,B=2^j)
    (hb : 8 ∣ B) (hw : 64*B≤(B*U).sqrt) (hm : 256≤ M) (R:Finset ℕ)
    (hr:∀ ℓ∈R,ℓ.Prime ∧ ℓ%16=1 ∧ ℓ*U≤ Z ∧ 4*(B*ℓ)≤(B*L)^2 ∧
      linearSupply B ℓ U M) :
    ∃ S:Finset (ℕ × ℕ),R.card*((B*U).sqrt*M)≤256*S.card ∧
      ∀ p∈S,baselinePair false false B L Z U p:=by
  classical
  have rows (ℓ:ℕ) (hℓ : ℓ∈R) :
      ∃ S:Finset (ℕ × ℕ),(B*U).sqrt*M≤256*S.card ∧
        ∀ p∈S,p.2=ℓ ∧ baselinePair false false B L Z U p:=by
    obtain ⟨hl,ho,hZ,hL,hs⟩:=hr ℓ hℓ
    obtain ⟨F,hF,hF'⟩:=hs.row hB hb hw hl ho hZ hL
    refine ⟨F.image (fun d => (d,ℓ)),?_,?_⟩
    · rw [card_image_of_injective _ (by intro a b h; exact congrArg Prod.fst h)]
      have:=Nat.mul_le_mul_left (B*U).sqrt hm
      omega
    · intro p hp
      obtain ⟨d,hd,rfl⟩:=mem_image.mp hp
      exact ⟨rfl,hF' d hd⟩
  choose! F hF using rows
  have disj:(↑R:Set ℕ).PairwiseDisjoint F:=by
    intro i hi j hj hn
    apply disjoint_left.mpr
    intro p hp hq
    exact hn (((hF i hi).2 p hp).1.symm.trans ((hF j hj).2 p hq).1)
  refine ⟨R.biUnion F,?_,?_⟩
  · rw [card_biUnion disj,mul_sum]
    calc
      _=∑ _i∈R,(B*U).sqrt*M:=by simp
      _≤_:=sum_le_sum fun i hi => (hF i hi).1
  · intro p hp
    obtain ⟨i,hi,hp⟩:=mem_biUnion.mp hp
    exact ((hF i hi).2 p hp).2
open Filter
end
end A192718.Split
end

-- CRTJoint
section
namespace A192718.Split.Selberg
open Finset
noncomputable section
def roots (d:ℕ → ℕ) (p:ℕ):Finset ℕ:=(range p).filter fun x => p ∣ d x
lemma joint_mod {x y:ℕ} (T:Finset ℕ) (hp:∀ p∈T,p.Prime)
    (h:∀ p∈T,x % p=y % p):x ≡ y [MOD ∏ p∈T,p]:=by
  induction T using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert p T hn ih =>
    have hh (q:ℕ) (hq:q∈T):=hp q (mem_insert_of_mem hq)
    have hc:p.Coprime (∏ q∈T,q):=by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply (Nat.coprime_primes (hp p (mem_insert_self _ _)) (hh _ hq)).mpr
      rintro rfl
      contradiction
    rw [prod_insert hn,← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨h _ (mem_insert_self _ _),ih hh (fun q hq => h _ (mem_insert_of_mem hq))⟩
theorem crt_block (d:ℕ → ℕ) (T:Finset ℕ) (hp:∀ p∈T,p.Prime)
    (hperiod:∀ p∈T,∀ x:ℕ,p ∣ d x ↔ p ∣ d (x % p)) :
    (∑ x∈range (∏ p∈T,p),∏ p∈T,hit d p x) =
      ∏ p∈T,((roots d p).card:ℝ):=by
  classical
  simp only [hit,prod_boole,sum_boole,← Nat.cast_prod]
  congr 1
  rw [← Finset.card_pi (α:=fun _:ℕ => ℕ) T (roots d)]
  apply card_bij (fun x _ p _ => x % p)
  · intro x hx
    exact mem_pi.mpr fun p hpt => mem_filter.mpr
      ⟨mem_range.mpr (Nat.mod_lt x (hp p hpt).pos),
       (hperiod p hpt x).mp ((mem_filter.mp hx).2 p hpt)⟩
  · intro x hx y hy h
    have hh:=joint_mod T hp (x:=x) (y:=y) (fun p hpt => congrFun (congrFun h p) hpt)
    unfold Nat.ModEq at hh
    rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hx).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1)] at hh
  · intro b hb
    let a (p:ℕ):=if hh:p∈T then b p hh else 0
    have hn (p:ℕ) (hh:p∈T):=(hp p hh).ne_zero
    have hc:(↑T:Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
      fun p hp' q hq' hne => (Nat.coprime_primes (hp p hp') (hp q hq')).mpr hne
    let x:=Nat.chineseRemainderOfFinset a id T hn hc
    have he (p:ℕ) (hpt:p∈T):x.val % p=b p hpt:=by
      have h:x.val % p=a p % p:=x.property p hpt
      rw [h,show a p=b p hpt from dif_pos hpt]
      exact Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp (mem_pi.mp hb p hpt)).1)
    refine ⟨x.val,mem_filter.mpr ⟨mem_range.mpr
      (Nat.chineseRemainderOfFinset_lt_prod a id hn hc),?_⟩,funext fun p => funext (he p)⟩
    intro p hpt
    rw [hperiod p hpt x.val,he p hpt]
    exact (mem_filter.mp (mem_pi.mp hb p hpt)).2
private lemma periodic_error (f:ℕ → ℝ) (m n:ℕ) (hm : 0 < m)
    (hf:∀ x,0≤ f x) (hper:∀ i x,f (m*i + x)=f x) :
    |(∑ x∈range n,f x) - n * ((∑ x∈range m,f x) / m)|≤∑ x∈range m,f x:=by
  let F (k:ℕ):=∑ x∈range k,f x
  have hm':(0:ℝ) < m:=by exact_mod_cast hm
  have hF : 0≤ F m / m:=div_nonneg (sum_nonneg fun x _ => hf x) hm'.le
  have hmul (i:ℕ):F (m*i)=i * F m:=by
    induction i with
    | zero => simp [F]
    | succ i ih =>
      rw [Nat.mul_succ,Nat.cast_succ,add_mul,one_mul]
      unfold F at *
      rw [sum_range_add,ih]
      simp only [hper]
  have hmono:Monotone F:=fun _ _ h =>
    sum_le_sum_of_subset_of_nonneg (range_mono h) (fun x _ _ => hf x)
  let i:=n/m
  have hlow:m*i≤ n:=Nat.mul_div_le _ _
  have hhigh:n≤ m*(i+1):=by
    have h:m*i + n%m=n:=Nat.div_add_mod n m
    rw [Nat.mul_succ]
    have:=Nat.mod_lt n hm
    omega
  have hhl:=hmono hlow
  have hhu:=hmono hhigh
  rw [hmul] at hhl
  rw [hmul,Nat.cast_add,Nat.cast_one] at hhu
  have haux (j:ℕ):((m*j:ℕ):ℝ) * (F m / m)=j * F m:=by
    rw [Nat.cast_mul]
    field_simp
  have hb:=mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hlow) hF
  have ht:=mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hhigh) hF
  rw [haux] at hb
  rw [haux,Nat.cast_add,Nat.cast_one] at ht
  change |F n - n * (F m / m)|≤ F m
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem crt_joint (n:ℕ) (d:ℕ → ℕ) (P:Finset ℕ) (Y:ℕ → Finset ℕ)
    (hP:∀ p∈P,p.Prime) (hy:∀ p∈P,∀ q∈Y p,q∈P ∧ q < p)
    (hperiod:∀ p∈P,∀ x:ℕ,p ∣ d x ↔ p ∣ d (x % p))
    (hroots:∀ p∈P,(roots d p).card≤2) :
    ∀ p∈P,∀ a ⊆ Y p,
      |(∑ x∈range n,hit d p x * ∏ q∈a,hit d q x) -
        n * (((roots d p).card:ℝ)/p) * ∏ q∈a,((roots d q).card:ℝ)/q|≤2 * 2^a.card:=by
  intro p hp a ha
  have hn:p ∉ a:=fun h => (lt_irrefl p) (hy p hp p (ha h)).2
  let T:=insert p a
  have hT:T ⊆ P:=by
    intro q hq
    rcases mem_insert.mp hq with h|h
    · exact h ▸ hp
    · exact (hy p hp q (ha h)).1
  let m:=∏ q∈T,q
  let f (x:ℕ):=∏ q∈T,hit d q x
  have hm : 0 < m:=prod_pos fun q hq => (hP q (hT hq)).pos
  have hf (x:ℕ) : 0≤ f x:=by
    apply prod_nonneg
    intro q _
    unfold hit
    split <;> norm_num
  have hper (i x:ℕ):f (m*i+x)=f x:=by
    refine prod_congr rfl fun q hq => ?_
    have hqm:q ∣ m:=dvd_prod_of_mem (fun q => q) hq
    have he:(m*i+x)%q=x%q:=by
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hqm i),zero_add,Nat.mod_mod]
    unfold hit
    have hh:q ∣ d (m*i+x) ↔ q ∣ d x:=by
      rw [hperiod q (hT hq) (m*i+x),he,← hperiod q (hT hq) x]
    simp only [hh]
  have hh:=periodic_error f m n hm hf hper
  have hblock:(∑ x∈range m,f x) = ∏ q∈T,((roots d q).card:ℝ) :=
    crt_block d T (fun q hq => hP q (hT hq)) (fun q hq => hperiod q (hT hq))
  rw [hblock] at hh
  have hu:(∏ q∈T,((roots d q).card:ℝ))≤2 * 2^a.card:=by
    calc
      _≤∏ _q∈T,(2:ℝ):=prod_le_prod (fun _ _ => by positivity)
        (fun q hq => by exact_mod_cast hroots q (hT hq))
      _ = _:=by rw [prod_const,show T.card=a.card+1 from card_insert_of_notMem hn,pow_succ,mul_comm]
  have he:(∏ q∈T,((roots d q).card:ℝ)) / m =
      ∏ q∈T,((roots d q).card:ℝ)/q:=by rw [prod_div_distrib]; simp [m]
  rw [he] at hh
  have ht:=hh.trans hu
  simpa only [f,T,prod_insert hn,mul_assoc] using ht
theorem linear_roots (A C p:ℕ) (hp:p.Prime) (hc:¬ p ∣ C) :
    (roots (fun x => A+C*x) p).card=1:=by
  let:Fact p.Prime:=⟨hp⟩
  let y:ZMod p:=-(A:ZMod p)/C
  have hc':(C:ZMod p)≠0:=mt (ZMod.natCast_eq_zero_iff C p).mp hc
  have hy:A + (C:ZMod p)*y=0:=by
    rw [show y = -(A:ZMod p)/C from rfl,mul_div_cancel₀ _ hc',add_neg_cancel]
  have hr:roots (fun x => A+C*x) p = {y.val}:=by
    ext x
    simp only [roots,mem_filter,mem_range,mem_singleton]
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul]
    constructor
    · rintro ⟨hx,he⟩
      have heq:=mul_left_cancel₀ hc' (add_left_cancel (he.trans hy.symm))
      simpa [ZMod.val_natCast,Nat.mod_eq_of_lt hx] using congrArg ZMod.val heq
    · rintro rfl
      exact ⟨ZMod.val_lt y,by rw [ZMod.natCast_zmod_val]; exact hy⟩
  rw [hr,card_singleton]
theorem linear_joint (n A C:ℕ) (P:Finset ℕ) (Y:ℕ → Finset ℕ)
    (hP:∀ p∈P,p.Prime) (hy:∀ p∈P,∀ q∈Y p,q∈P ∧ q < p)
    (hC:∀ p∈P,¬ p ∣ C) :
    ∀ p∈P,∀ a ⊆ Y p,
      |(∑ x∈range n,hit (fun x => A+C*x) p x * ∏ q∈a,hit (fun x => A+C*x) q x) -
        n * (1/(p:ℝ)) * ∏ q∈a,(1/(q:ℝ))|≤2 * 2^a.card:=by
  let d (x:ℕ):=A+C*x
  have hp (p:ℕ) (_:p∈P) (x:ℕ):p ∣ d x ↔ p ∣ d (x%p):=by
    unfold d
    rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff,
      Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,ZMod.natCast_mod]
  have hr (p:ℕ) (h:p∈P):(roots d p).card=1:=linear_roots A C p (hP p h) (hC p h)
  intro p h a ha
  have hh:=crt_joint n d P Y hP hy hp (fun q hq => by rw [hr q hq]; decide) p h a ha
  have he:(∏ q∈a,((roots d q).card:ℝ)/q) = ∏ q∈a,1/(q:ℝ) :=
    prod_congr rfl fun q hq => by rw [hr q (hy p h q (ha hq)).1,Nat.cast_one]
  rw [hr p h,Nat.cast_one,he] at hh
  exact hh
theorem quadratic_roots (A a C p:ℕ) (hp:p.Prime) (hc:¬ p ∣ C) :
    (roots (fun x => A+(a+C*x)^2) p).card≤2:=by
  let:Fact p.Prime:=⟨hp⟩
  let R:=roots (fun x => A+(a+C*x)^2) p
  let v (x:ℕ):=(a:ZMod p)+C*x
  have hc':(C:ZMod p)≠0:=mt (ZMod.natCast_eq_zero_iff C p).mp hc
  rcases R.eq_empty_or_nonempty with he|⟨y,hy⟩
  · change R.card≤2
    simp [he]
  have hcard:({v y,-v y}:Finset (ZMod p)).card≤2 :=
    (card_insert_le _ _).trans (by simp)
  apply le_trans _ hcard
  apply card_le_card_of_injOn v
  · intro x hx
    have he:=((ZMod.natCast_eq_zero_iff _ p).mpr (mem_filter.mp hx).2).trans
      ((ZMod.natCast_eq_zero_iff _ p).mpr (mem_filter.mp hy).2).symm
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at he
    simp only [mem_coe,mem_insert,mem_singleton]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (add_left_cancel he)
  · intro x hx y hy h
    unfold v at h
    have hx':=mem_range.mp (mem_filter.mp hx).1
    have hy':=mem_range.mp (mem_filter.mp hy).1
    have he:=mul_left_cancel₀ hc' (add_left_cancel h)
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt hx',Nat.mod_eq_of_lt hy'] using
      congrArg ZMod.val he
theorem quadratic_joint (n A a C:ℕ) (P:Finset ℕ) (Y:ℕ → Finset ℕ)
    (hP:∀ p∈P,p.Prime) (hy:∀ p∈P,∀ q∈Y p,q∈P ∧ q < p)
    (hC:∀ p∈P,¬ p ∣ C) :
    let d:=fun x:ℕ => A+(a+C*x)^2
    ∀ p∈P,∀ s ⊆ Y p,
      |(∑ x∈range n,hit d p x * ∏ q∈s,hit d q x) -
        n * (((roots d p).card:ℝ)/p) * ∏ q∈s,((roots d q).card:ℝ)/q|≤2 * 2^s.card:=by
  intro d
  apply crt_joint n d P Y hP hy _ (fun p hp => quadratic_roots A a C p (hP p hp) (hC p hp))
  intro p _ x
  unfold d
  rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_mod]
end
end A192718.Split.Selberg
end

-- LinearBridge
section
namespace A192718.Split.Selberg
open Finset
noncomputable section
private lemma odd_prime_step {B p:ℕ} (hB:∃ j:ℕ,B=2^j) (hp:p.Prime)
    (ho:p≠2):¬ p ∣ B*16:=by
  obtain ⟨j,rfl⟩:=hB
  rw [show 16=2^4 by decide,← pow_add]
  exact fun h => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
private lemma diff_square {N s p:ℕ} (hs:s∈diffs N) (hd:p ∣ s) :
    IsSquare (N:ZMod p):=by
  obtain ⟨hr,_,_,hq⟩:=mem_filter.mp hs
  have hs':=mem_range.mp hr
  have he:N=s + (N-s).sqrt * (N-s).sqrt:=by rw [← pow_two,hq]; omega
  refine ⟨((N-s).sqrt:ZMod p),?_⟩
  conv_lhs => rw [he]
  rw [Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff s p).mpr hd,zero_add]
private lemma window_start {a x B n:ℕ} (hb : 0 < B) (hn : 0 < n)
    (ha : 128*n≤8*a) :
    ∃ A:ℕ,x ≡ A [MOD B*16] ∧ a^2 < A ∧
      ∀ k < n,A+B*16*k < (a+B)^2:=by
  let C:=B*16
  have hc : 0 < C:=by unfold C; positivity
  let q:=a^2/C
  have hq:C*q≤ a^2 ∧ a^2 < C*(q+1):=by
    have:=Nat.div_add_mod (a^2) C
    have:=Nat.mod_lt (a^2) hc
    dsimp [q]
    rw [mul_add,mul_one]
    omega
  refine ⟨C*(q+1)+x%C,?_,by omega,?_⟩
  · change x%C=(C*(q+1)+x%C)%C
    simp
  intro k hk
  have he:=Nat.mod_lt x hc
  have hk':C*(k+2)≤2*B*a:=calc
    _≤ C*(2*n):=Nat.mul_le_mul_left _ (by omega)
    _=2*B*(16*n):=by unfold C; ring
    _≤_:=Nat.mul_le_mul_left _ (by omega)
  change C*(q+1)+x%C+C*k < (a+B)^2
  rw [mul_add,mul_one,show (a+B)^2=a^2+2*B*a+B^2 by ring]
  rw [mul_add] at hk'
  omega
theorem linear_window {B ℓ U M n z:ℕ} {P:Finset ℕ}
    {Y:ℕ → Finset ℕ} {D:ℕ → Finset (Finset ℕ)} {g:ℕ → ℝ}
    (hB:∃ j:ℕ,B=2^j) (hn : 0 < n) (hnw : 128*n≤(B*U).sqrt)
    (hz : 2≤ z) (hnz:B*ℓ≤ z^2)
    (hP:∀ p:ℕ,p.Prime → p≠2 → p≤ z → IsSquare ((B*ℓ:ℕ):ZMod p) → p∈P)
    (hdata:∀ A:ℕ,LocalData (range n) P (fun k => A+B*16*k) Y D g)
    (hcost:(M:ℝ)≤ n - (∑ p∈P,cost g D n p) -
      (((B*ℓ).sqrt+1:ℕ):ℝ)*(n/z+1:ℕ)):linearSupply B ℓ U M:=by
  classical
  intro a x ha _ hx
  have hb : 0 < B:=by obtain ⟨j,rfl⟩:=hB; positivity
  obtain ⟨A,he,hA,hk⟩:=window_start (x:=x) hb hn (hnw.trans ha)
  let d:=fun k => A+B*16*k
  have hclass (k:ℕ):x ≡ d k [MOD B*16]:=by
    apply he.trans
    unfold d
    exact (show B*16*k ≡ 0 [MOD B*16] from (dvd_mul_right _ _).modEq_zero_nat).symm.add_left A
  let T:=(range n).filter fun k => ∀ s∈diffs (B*ℓ),Nat.Coprime (d k) s
  have hT:(M:ℝ)≤ T.card:=by
    apply hcost.trans
    have hsmall:∀ s∈diffs (B*ℓ),∀ p:ℕ,p.Prime → p ∣ s → p≤ z →
        ∀ k∈range n,p ∣ d k → p∈P:=by
      intro s hs p hp hd hpz k _ hk'
      apply hP p hp _ hpz (diff_square hs hd)
      rintro rfl
      have he':x%8=d k%8:=(hclass k).of_dvd (dvd_mul_of_dvd_right (by decide : 8 ∣ 16) _)
      omega
    have hlarge:∀ p:ℕ,p.Prime → z < p →
        ((range n).filter fun k => p ∣ d k).card≤ n/z+1 :=
      fun p hp hpz => linear_large (fun _ h => (mem_range.mp h).le) (by omega) hp hpz A
        (odd_prime_step hB hp (by omega))
    simpa only [card_range] using
      survivors (hdata A) (B*ℓ) z (n/z+1) hnz hsmall hlarge
  refine ⟨T.image d,?_,?_⟩
  · rw [card_image_of_injective _ (by
      intro i j hij
      exact Nat.eq_of_mul_eq_mul_left (show 0 < B*16 by positivity) (Nat.add_left_cancel hij))]
    exact_mod_cast hT
  intro e he'
  obtain ⟨k,ht,rfl⟩:=mem_image.mp he'
  obtain ⟨hr,hcop⟩:=mem_filter.mp ht
  exact ⟨hA.trans_le (Nat.le_add_right _ _),hk k (mem_range.mp hr),hclass k,hcop⟩
def LinearCost (B ℓ U M:ℕ):Prop :=
  ∃ (n z:ℕ) (P:Finset ℕ) (Y:ℕ → Finset ℕ) (D:ℕ → Finset (Finset ℕ)),
    0 < n ∧ 128*n≤(B*U).sqrt ∧ 2≤ z ∧ B*ℓ≤ z^2 ∧
    (∀ p∈P,Nat.Prime p ∧ p≠2) ∧
    (∀ p:ℕ,p.Prime → p≠2 → p≤ z → IsSquare ((B*ℓ:ℕ):ZMod p) → p∈P) ∧
    (∀ p∈P,∀ q∈Y p,q∈P ∧ q < p) ∧
    (∀ p∈P,∀ a∈D p,a ⊆ Y p) ∧ (∀ p∈P,∅∈D p) ∧
    (M:ℝ)≤ n - (∑ p∈P,cost (fun q => 1/q) D n p) -
      (((B*ℓ).sqrt+1:ℕ):ℝ)*(n/z+1:ℕ)
open Filter
section
theorem LinearCost.supply {B ℓ U M:ℕ} (hc:LinearCost B ℓ U M)
    (hB:∃ j:ℕ,B=2^j):linearSupply B ℓ U M:=by
  obtain ⟨n,z,P,Y,D,hn,hnw,hz,hnz,hpr,hP,hs,hd,he,hcost⟩:=hc
  refine linear_window (Y:=Y) hB hn hnw hz hnz hP ?_ hcost
  intro A
  refine ⟨hs,?_,hd,he,?_⟩
  · intro p hp
    have hp2:(2:ℝ)≤ p:=by exact_mod_cast (hpr p hp).1.two_le
    constructor
    · positivity
    · rw [div_le_iff₀ (by linarith : 0 < (p:ℝ))]
      linarith
  · simpa only [card_range] using linear_joint n A (B*16) P Y
      (fun p hp => (hpr p hp).1) hs
      (fun p hp => odd_prime_step hB (hpr p hp).1 (hpr p hp).2)
end
end
end A192718.Split.Selberg
end

-- QuadBridge
section
namespace A192718.Split.Selberg
open Finset
noncomputable section
def quad (A x:ℕ):=A+(1+2*x)^2
lemma quad_inj (A:ℕ):Function.Injective (quad A):=by
  intro x y h
  unfold quad at h
  nlinarith
lemma quad_tail {n z p:ℕ} (hz : 0 < z) (hp:p.Prime) (hpz:z < p) (A:ℕ) :
    ((range n).filter fun x => p ∣ quad A x).card≤2*((2*n)/z+1):=by
  apply le_trans _ (quadratic_large (S:=range (2*n)) (W:=2*n)
    (fun x hx => (mem_range.mp hx).le) hz hp hpz A)
  apply card_le_card_of_injOn (fun x => 1+2*x)
  · intro x hx
    obtain ⟨hx,hd⟩:=mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (by change 1+2*x < 2*n; have:=mem_range.mp hx; omega),hd⟩
  · intro x _ y _ h
    change 1+2*x=1+2*y at h
    omega
def QuadCost (B U ℓ t H:ℕ):Prop :=
  let n:=(B*U).sqrt/4
  let N:=B*ℓ
  ∃ (z:ℕ) (P:Finset ℕ) (Y:ℕ → Finset ℕ) (D:ℕ → Finset (Finset ℕ)) (g:ℕ → ℝ),
    0 < z ∧ N≤ z^2 ∧ LocalData (range n) P (quad (B*t)) Y D g ∧
    (∀ s∈diffs N,∀ p:ℕ,p.Prime → p ∣ s → p≤ z →
      ∀ x∈range n,p ∣ quad (B*t) x → p∈P) ∧
    (H:ℝ)≤ n - (∑ p∈P,cost g D n p) - ((N.sqrt+1:ℕ):ℝ)*(2*((2*n)/z+1):ℕ)
theorem quad_columns {B U ℓ t H:ℕ} (hb : 8 ∣ B) (ht : 4*t≤ U)
    (h:QuadCost B U ℓ t H) :
    ∃ S:Finset ℕ,H≤ S.card ∧ ∀ d∈S,admissibleColumn B U ℓ t d:=by
  let n:=(B*U).sqrt/4
  obtain ⟨z,P,Y,D,g,hz,hN,hd,hP,hcost⟩:=h
  have hsurv:=survivors hd (B*ℓ) z _ hN hP (fun p hp h => quad_tail hz hp h (B*t))
  rw [card_range] at hsurv
  let S:=(range n).filter fun x => ∀ s∈diffs (B*ℓ),Nat.Coprime (quad (B*t) x) s
  have hcard:H≤ S.card:=by exact_mod_cast hcost.trans hsurv
  refine ⟨S.image (quad (B*t)),by rw [card_image_of_injective _ (quad_inj _)]; exact hcard,?_⟩
  intro d hd
  obtain ⟨x,hx,rfl⟩:=mem_image.mp hd
  obtain ⟨hx,hcop⟩:=mem_filter.mp hx
  have hw : 2*(1+2*x)≤(B*U).sqrt:=by
    have hx':x < (B*U).sqrt/4:=mem_range.mp hx
    omega
  have hsq:=Nat.mul_self_le_mul_self hw
  have hu:=hsq.trans (Nat.sqrt_le (B*U))
  have hmod:(1+2*x)^2%8=1:=by
    rw [Nat.pow_mod]
    have hm:(1+2*x)%8=1 ∨ (1+2*x)%8=3 ∨ (1+2*x)%8=5 ∨ (1+2*x)%8=7:=by omega
    rcases hm with h|h|h|h <;> rw [h]
  refine ⟨?_,?_,?_,hcop⟩
  · unfold quad
    nlinarith only [Nat.mul_le_mul_left B ht,hu]
  · rw [quad,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hb t),hmod]
  · rw [quad,Nat.add_sub_cancel_left]
    exact ⟨by omega,by simp only [sq,Nat.sqrt_eq]⟩
theorem quad_shifts {B U₀ U ℓ M C D E:ℕ} (hb : 8 ∣ B) (hu : 4*U₀≤ U)
    (h:∃ X:Finset ℕ,X.card≤ E ∧ ∀ t∈Ioc 0 U₀,t ∉ X →
      QuadCost B U ℓ t (M+C*D)):sievedShifts B U₀ U ℓ M C D E:=by
  obtain ⟨X,hX,hh⟩:=h
  exact ⟨X,hX,fun t ht he => quad_columns hb
    ((Nat.mul_le_mul_left 4 (mem_Ioc.mp ht).2).trans hu) (hh t ht he)⟩
end
end A192718.Split.Selberg
end

-- Costs
section
namespace A192718.Split.Selberg
open Finset Filter
noncomputable section
def localQuadratic (B U ℓ t H:ℕ):Prop :=
  let n:=(B*U).sqrt/4
  let N:=B*ℓ
  let g:=fun p => ((roots (quad (B*t)) p).card:ℝ)/p
  ∃ (z:ℕ) (P:Finset ℕ) (Y:ℕ → Finset ℕ) (D:ℕ → Finset (Finset ℕ)),
    0 < z ∧ N≤ z^2 ∧
    (∀ p∈P,Nat.Prime p ∧ p≠2) ∧
    (∀ p:ℕ,p.Prime → p≠2 → p≤ z → IsSquare (N:ZMod p) → p∈P) ∧
    (∀ p∈P,∀ q∈Y p,q∈P ∧ q < p) ∧
    (∀ p∈P,∀ a∈D p,a ⊆ Y p) ∧ (∀ p∈P,∅∈D p) ∧
    (H:ℝ)≤ n - (∑ p∈P,cost g D n p) - ((N.sqrt+1:ℕ):ℝ)*(2*((2*n)/z+1):ℕ)
theorem localQuadratic.bound {B U ℓ t H:ℕ} (hb : 8 ∣ B)
    (h:localQuadratic B U ℓ t H):QuadCost B U ℓ t H:=by
  obtain ⟨z,P,Y,D,hz,hN,hpr,hP,hy,hd,h0,hc⟩:=h
  have he (p:ℕ) (hp:p∈P):¬ p ∣ 2 :=
    fun h => (hpr p hp).2 ((Nat.prime_dvd_prime_iff_eq (hpr p hp).1 Nat.prime_two).mp h)
  refine ⟨z,P,Y,D,fun p => ((roots (quad (B*t)) p).card:ℝ)/p,hz,hN,
    ⟨hy,?_,hd,h0,by rw [card_range]; exact quadratic_joint ((B*U).sqrt/4) (B*t) 1 2 P Y (fun p hp => (hpr p hp).1) hy he⟩,?_,hc⟩
  · intro p hp
    have h3:(3:ℝ)≤ p:=by
      exact_mod_cast (show 3≤ p by have:=(hpr p hp).1.two_le; have:=(hpr p hp).2; omega)
    have hr:((roots (quad (B*t)) p).card:ℝ)≤2:=by
      exact_mod_cast quadratic_roots (B*t) 1 2 p (hpr p hp).1 (he p hp)
    refine ⟨by positivity,?_⟩
    rw [div_le_div_iff₀ (by linarith:(0:ℝ) < p) (by norm_num:(0:ℝ) < 3)]
    linarith
  · intro s hs p hp hps hpz x _ hdx
    have hne:p≠2:=by
      rintro rfl
      have h2 : 2 ∣ B*t:=dvd_mul_of_dvd_left ((by decide : 2 ∣ 8).trans hb) _
      have hsq:=(Nat.dvd_add_right h2).mp hdx
      have:=Nat.prime_two.dvd_of_dvd_pow hsq
      omega
    apply hP p hp hne hpz
    obtain ⟨hr,_,_,hq⟩:=mem_filter.mp hs
    have hs':=mem_range.mp hr
    have hn:B*ℓ=s + (B*ℓ-s).sqrt * (B*ℓ-s).sqrt:=by rw [← pow_two,hq]; omega
    refine ⟨((B*ℓ-s).sqrt:ZMod p),?_⟩
    conv_lhs => rw [hn]
    rw [Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff s p).mpr hps,zero_add]
def localShifts (B U₀ U ℓ M C D E:ℕ):Prop :=
  8 ∣ B ∧ 4*U₀≤ U ∧ ∃ X:Finset ℕ,X.card≤ E ∧
    ∀ t∈Ioc 0 U₀,t ∉ X → localQuadratic B U ℓ t (M+C*D)
end
end A192718.Split.Selberg
end

-- Shift
section
namespace A192718.Split.Shift
open Finset
noncomputable section
def block (f:ℕ → ℝ) (a n:ℕ):=∑ i∈range n,f (a+i)
lemma join (f:ℕ → ℝ) (a m n:ℕ) :
    block f a (m+n)=block f a m + block f (a+m) n:=by
  simp only [block,sum_range_add,Nat.add_assoc]
lemma exchange (f:ℕ → ℝ) (a m n:ℕ) :
    block f (a+m) n - block f a n=block f (a+n) m - block f a m:=by
  have h:=join f a m n
  rw [add_comm m n,join] at h
  linarith
def smoothed (f:ℕ → ℝ) (a n h:ℕ):=∑ i∈range h,block f (a+i) n
lemma swap (f:ℕ → ℝ) (a n h:ℕ) :
    smoothed f a n h=smoothed f a h n:=by
  unfold smoothed block
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Nat.add_right_comm]
lemma doubling (f:ℕ → ℝ) (a n h:ℕ) :
    smoothed f a n (h+h) - 2*smoothed f a n h =
    smoothed f (a+n) h h - smoothed f a h h:=by
  unfold smoothed
  rw [sum_range_add]
  have e (i:ℕ):block f (a+(h+i)) n =
      block f (a+i) n + (block f (a+n+i) h - block f (a+i) h):=by
    rw [add_comm h i,← add_assoc,Nat.add_right_comm a n i,← exchange]
    ring
  simp_rw [e]
  rw [sum_add_distrib,sum_sub_distrib]
  ring
def Energy (f:ℕ → ℝ) (L:ℝ):Prop :=
  ∀ a h:ℕ,(∑ i∈range h,(block f (a+i) h)^2)≤ h * L^2
lemma smooth_bound {f:ℕ → ℝ} {L:ℝ} (hl : 0≤ L) (he:Energy f L)
    (a n h:ℕ) (hn:n≤ h) : |smoothed f a h n|≤ h * L:=by
  have hc:=sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) (fun i => block f (a+i) h)
  simp only [one_pow,one_mul,sum_const,card_range,nsmul_eq_mul,mul_one] at hc
  have hb:(∑ i∈range n,(block f (a+i) h)^2)≤ h * L^2 :=
    (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => sq_nonneg _)).trans (he a h)
  have hsq:(smoothed f a h n)^2≤(h*L)^2:=by
    apply hc.trans
    have hnh:(n:ℝ)≤ h:=by exact_mod_cast hn
    rw [show ((h:ℝ)*L)^2=h*(h*L^2) by ring]
    exact mul_le_mul hnh hb (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (smoothed f a h n),show 0≤(h:ℝ)*L by positivity]
lemma dyadic_error {f:ℕ → ℝ} {L:ℝ} (hl : 0≤ L) (he:Energy f L)
    (a n j:ℕ) :
    |smoothed f a n (2^j) - (2:ℝ)^j * block f a n|≤(2:ℝ)^j * j * L:=by
  induction j with
  | zero => simp [smoothed]
  | succ j ih =>
    let h:=2^j
    have ht : |smoothed f a n (h+h) - 2*smoothed f a n h|≤2*(2:ℝ)^j*L:=by
      rw [doubling]
      apply (abs_sub _ _).trans
      apply (add_le_add (smooth_bound hl he (a+n) h h le_rfl)
        (smooth_bound hl he a h h le_rfl)).trans
      unfold h
      push_cast
      exact le_of_eq (by ring)
    rw [pow_succ (2:ℕ),mul_two,pow_succ,Nat.cast_succ]
    change |smoothed f a n (h+h) - _|≤_
    change |smoothed f a n h - _|≤_ at ih
    rw [abs_le] at ih ht ⊢
    constructor <;> linarith
theorem incomplete {f:ℕ → ℝ} {L:ℝ} (hl : 0≤ L) (he:Energy f L)
    (a n:ℕ) :
    |∑ i∈range n,f (a+i)|≤((Nat.log 2 n:ℝ)+2)*L:=by
  let j:=Nat.log 2 n + 1
  have hs:=smooth_bound hl he a n (2^j) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  rw [← swap] at hs
  push_cast at hs
  have hh:=dyadic_error hl he a n j
  change |block f a n|≤_
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^j by positivity)
  rw [← abs_of_pos (show (0:ℝ) < 2^j by positivity),← abs_mul,abs_le]
  rw [abs_le] at hh hs
  have hj:(j:ℝ)=(Nat.log 2 n:ℝ)+1:=by unfold j; push_cast; rfl
  rw [hj] at hh
  rw [abs_of_pos (show (0:ℝ) < 2^j by positivity)]
  constructor <;> linarith
end
end A192718.Split.Shift
end

-- Period
section
namespace A192718.Split.Shift
open Finset
noncomputable section
variable {f:ℕ → ℝ} {m:ℕ}
lemma period (hf:∀ a,f (a+m)=f a) (a n:ℕ):block f (a+m) n=block f a n:=by
  unfold block
  apply sum_congr rfl
  intro i _
  rw [Nat.add_right_comm,hf]
lemma times_period (hf:∀ a,f (a+m)=f a) (a k n:ℕ) :
    block f a (k*m+n)=k*block f a m + block f a n:=by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_right_comm,Nat.add_comm _ m,join,period hf,ih,Nat.cast_succ]
    ring
lemma short_period (hf:∀ a,f (a+m)=f a) (hz:block f 0 m=0) (a n:ℕ) :
    block f a n=block f a (n%m):=by
  have he:=exchange f 0 a m
  rw [period hf,zero_add,hz] at he
  have h:block f a m=0:=by linarith
  have e:=times_period hf a (n/m) (n%m)
  rw [Nat.div_add_mod' n m,h,mul_zero,zero_add] at e
  exact e
theorem energy_of_period {L:ℝ} (hm : 0 < m) (hf:∀ a,f (a+m)=f a)
    (hz:block f 0 m=0)
    (h:∀ r < m,(∑ i∈range m,(block f i r)^2)≤ r * L^2) :
    Energy f (2*L):=by
  intro a n
  let r:=n%m
  let g:=fun x => (block f x r)^2
  have hg (x:ℕ):g (x+m)=g x:=by unfold g; rw [period hf]
  have eg:block g a m=block g 0 m:=by
    have e:=exchange g 0 a m
    rw [period hg,zero_add] at e
    linarith
  have hsum:block g 0 m≤ r * L^2:=by
    simpa only [block,g,zero_add] using h r (Nat.mod_lt n hm)
  have hcard:(n/m+1)*r≤2*n:=by
    have h1:=(Nat.mul_le_mul_left (n/m) (Nat.mod_lt n hm).le).trans (Nat.div_mul_le_self n m)
    have h2:=Nat.mod_le n m
    unfold r
    rw [Nat.succ_mul]
    omega
  have hn:n≤(n/m+1)*m:=by
    rw [Nat.succ_mul]
    have:=Nat.div_add_mod' n m
    have:=Nat.mod_lt n hm
    omega
  calc
    _=block g a n:=sum_congr rfl fun i _ => congrArg (fun x:ℝ => x^2) (short_period hf hz _ _)
    _≤ block g a ((n/m+1)*m):=sum_le_sum_of_subset_of_nonneg (range_mono hn)
      (fun _ _ _ => sq_nonneg _)
    _=((n/m+1:ℕ):ℝ) * block g 0 m:=by
      have e:=times_period hg a (n/m+1) 0
      rw [eg] at e
      simpa only [Nat.add_zero,block,sum_range_zero,add_zero] using e
    _≤((n/m+1:ℕ):ℝ) * (r * L^2):=mul_le_mul_of_nonneg_left hsum (by positivity)
    _≤_:=by
      have h':((n/m+1:ℕ):ℝ) * r≤2*(n:ℝ):=by exact_mod_cast hcard
      nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg L),mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg L)]
end
end A192718.Split.Shift
end

-- Corr
section
namespace A192718.Split.Shift
open Finset
noncomputable section
lemma fibre_bound {m r d:ℕ} (i:ℕ) (hr:r≤ m) (hd:d≤ m) (_hd0 : 0 < d) :
    ((∑ j∈range r,if j%d=i%d then (d:ℝ) else 0))≤2*(m:ℝ):=by
  let S:=(range r).filter (fun j => j%d=i%d)
  have hc:S.card≤ r/d+1:=by
    apply le_trans _ (card_range (r/d+1)).le
    apply card_le_card_of_injOn (fun j => j/d)
    · intro j hj
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hj).1).le))
    · intro x hx y hy he
      have hm:=(mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      change x/d=y/d at he
      have h:=Nat.div_add_mod x d
      rw [he,hm,Nat.div_add_mod] at h
      exact h.symm
  have hu:S.card*d≤2*m:=by
    apply (Nat.mul_le_mul_right d hc).trans
    rw [Nat.succ_mul]
    have:=Nat.div_mul_le_self r d
    omega
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact_mod_cast hu
def CorrBound (f:ℕ → ℝ) (m:ℕ) (D:Finset ℕ) (E:ℝ):Prop :=
  ∀ i j:ℕ,(∑ x∈range m,f (x+i)*f (x+j)) ≤
    E * ∑ d∈D,if j%d=i%d then (d:ℝ) else 0
theorem complete {f:ℕ → ℝ} {m:ℕ} {D:Finset ℕ} {E:ℝ}
    (hd:∀ d∈D,0 < d ∧ d≤ m) (he : 0≤ E) (hc:CorrBound f m D E)
    (r:ℕ) (hr:r < m) :
    (∑ i∈range m,(block f i r)^2)≤(r:ℝ)*(E*(D.card*(2*(m:ℝ)))):=by
  have hi (i:ℕ):(∑ j∈range r,∑ x∈range m,f (x+i)*f (x+j)) ≤
      E*(D.card*(2*(m:ℝ))):=by
    apply (sum_le_sum (s:=range r) (fun j _ => hc i j)).trans
    rw [← mul_sum,sum_comm]
    apply mul_le_mul_of_nonneg_left _ he
    simpa using sum_le_sum (s:=D) (fun d h => fibre_bound i hr.le (hd d h).2 (hd d h).1)
  have h:=sum_le_sum (s:=range r) (fun i _ => hi i)
  simp only [sum_const,card_range,nsmul_eq_mul] at h
  refine le_trans (le_of_eq ?_) h
  unfold block
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
theorem incomplete_corr {f:ℕ → ℝ} {m:ℕ} {D:Finset ℕ} {E:ℝ}
    (hm : 0 < m) (hf:∀ a,f (a+m)=f a) (hz:block f 0 m=0)
    (hd:∀ d∈D,0 < d ∧ d≤ m) (he : 0≤ E) (hc:CorrBound f m D E)
    (a n:ℕ) :
    |∑ i∈range n,f (a+i)|≤((Nat.log 2 n:ℝ)+2) * (2*Real.sqrt (E*(D.card*(2*(m:ℝ))))):=by
  apply incomplete (by positivity)
  apply energy_of_period hm hf hz
  rw [Real.sq_sqrt (by positivity)]
  exact complete hd he hc
end
end A192718.Split.Shift
end

-- TupleChar
section
namespace A192718.Split.Shift
open Finset
variable {h:ℕ} (f:Fin (2*h) → ℕ)
private lemma tuple_pos (p:ℕ) (hp:p∈univ.image f) :
    0 < (univ.filter fun j => f j=p).card:=by
  obtain ⟨i,hi,he⟩:=mem_image.mp hp
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
theorem tuple_singleton (hh:h < (univ.image f).card) :
    ∃ p∈univ.image f,(univ.filter fun j => f j=p).card=1:=by
  by_contra! hn
  have hle:(∑ _p∈univ.image f,2) ≤
      ∑ p∈univ.image f,(univ.filter fun j => f j=p).card:=by
    apply sum_le_sum
    intro p hp
    have:=tuple_pos f p hp
    have:=hn p hp
    omega
  rw [← card_eq_sum_card_image,card_univ,Fintype.card_fin,sum_const,smul_eq_mul] at hle
  omega
theorem tuple_prod (χ:ℕ → ℕ → ℝ) (n:ℕ) :
    (∏ j,χ (f j) n) = ∏ p∈univ.image f,χ p n ^ (univ.filter fun j => f j=p).card :=
  Finset.prod_comp (s:=univ) (fun p => χ p n) f
theorem tuple_bound {Z:ℕ} {β:ℝ} (hp:∀ p∈univ.image f,p.Prime)
    (hB:∀ p∈univ.image f,(p:ℝ)≤(Z:ℝ)^β) :
    (∏ p∈(univ.image f).filter (fun p => (univ.filter fun j => f j=p).card≠1),(p:ℝ)) *
      (∏ p∈univ.image f,(p:ℝ))≤(Z:ℝ)^(((2*h:ℕ):ℝ)*β):=by
  let T:=univ.image f
  let e:=fun p => (univ.filter fun j => f j=p).card
  rw [prod_filter,← prod_mul_distrib]
  calc
    _≤∏ p∈T,(p:ℝ)^e p:=by
      apply prod_le_prod
      · intro p _
        split <;> positivity
      intro p hmem
      have h1 : 1≤(p:ℝ):=by exact_mod_cast (hp p hmem).one_le
      have he : 0 < e p:=tuple_pos f p hmem
      by_cases hne:e p≠1
      · rw [if_pos hne,← sq]
        exact pow_le_pow_right₀ h1 (by omega)
      · have h1':e p=1:=not_not.mp hne
        rw [if_neg (not_not.mpr h1'),one_mul,h1',pow_one]
    _ = ∏ j,(f j:ℝ):=(Finset.prod_comp (s:=univ) (fun p:ℕ => (p:ℝ)) f).symm
    _≤∏ _j:Fin (2*h),(Z:ℝ)^β:=prod_le_prod (fun _ _ => by positivity)
      (fun j hj => hB (f j) (mem_image_of_mem f hj))
    _ = _:=by
      rw [prod_const,card_univ,Fintype.card_fin,← Real.rpow_mul_natCast (by positivity),mul_comm β]
end A192718.Split.Shift
end

-- PrimeChar
section
namespace A192718.Split.Shift
open Finset
noncomputable section
def chi (p n:ℕ):ℝ :=
  if h:p.Prime then by
    let _:Fact p.Prime:=⟨h⟩
    exact ↑(quadraticChar (ZMod p) (n:ZMod p):ℤ)
  else 0
lemma chi_prime (p n:ℕ) [Fact p.Prime] :
    chi p n=↑(quadraticChar (ZMod p) (n:ZMod p):ℤ):=by
  rw [chi,dif_pos (Fact.out:p.Prime)]
lemma chi_mod (p n:ℕ):chi p n=chi p (n % p):=by
  by_cases h:p.Prime
  · let _:Fact p.Prime:=⟨h⟩
    rw [chi_prime,chi_prime,ZMod.natCast_mod]
  · simp [chi,h]
lemma chi_abs (p n:ℕ) : |chi p n|≤1:=by
  by_cases h:p.Prime
  · let _:Fact p.Prime:=⟨h⟩
    rw [chi_prime]
    by_cases hn:(n:ZMod p)=0
    · simp [hn]
    rcases quadraticChar_dichotomy hn with hq | hq <;> simp [hq]
  · simp [chi,h]
private lemma mod_sum (p:ℕ) [NeZero p] (f:ZMod p → ℤ) :
    ∑ x∈range p,f x=∑ x:ZMod p,f x:=by
  apply sum_bij' (fun (x:ℕ) _ => (x:ZMod p)) (fun x _ => x.val)
  · exact fun _ _ => mem_univ _
  · exact fun x _ => mem_range.mpr x.val_lt
  · intro x hx
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hx)]
  · exact fun x _ => ZMod.natCast_zmod_val x
  · exact fun _ _ => rfl
lemma chi_zero (p:ℕ) (hp:p.Prime) (ho:p≠2) :
    ∑ x∈range p,chi p x=0:=by
  let _:Fact p.Prime:=⟨hp⟩
  have h:ringChar (ZMod p)≠2:=by rwa [ZMod.ringChar_zmod_n]
  simp only [chi_prime,← Int.cast_sum]
  rw [mod_sum p (quadraticChar (ZMod p)),quadraticChar_sum_zero h,Int.cast_zero]
private lemma field_corr {F:Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF:ringChar F≠2) {a b:F} (hab:a≠b) :
    ∑ x:F,quadraticChar F (x + a) * quadraticChar F (x + b) = -1:=by
  let e:=((Equiv.addRight b).trans (Equiv.inv F)).trans
    ((Equiv.mulLeft₀ (a - b) (sub_ne_zero.mpr hab)).trans (Equiv.addLeft 1))
  have h (x:F):quadraticChar F (e x) =
      quadraticChar F (x + a) * quadraticChar F (x + b) + if x = -b then 1 else 0:=by
    change quadraticChar F (1 + (a - b) * (x + b)⁻¹) = _
    by_cases hx:x = -b
    · simp [hx]
    rw [if_neg hx,add_zero]
    have hn:x + b≠0:=fun hz => hx (eq_neg_of_add_eq_zero_left hz)
    have he:(1 + (a - b) * (x + b)⁻¹) * (x + b)^2=(x + a) * (x + b):=by
      field_simp
      ring
    simpa only [map_mul,quadraticChar_sq_one' hn,mul_one] using congrArg (quadraticChar F) he
  have hs:=e.sum_comp (quadraticChar F)
  simp only [h,sum_add_distrib,Fintype.sum_ite_eq',quadraticChar_sum_zero hF] at hs
  exact eq_neg_of_add_eq_zero_left hs
lemma chi_corr (p i j:ℕ) (hp:p.Prime) (ho:p≠2) (hne:j % p≠i % p) :
    |∑ x∈range p,chi p (x+i) * chi p (x+j)|≤1:=by
  let _:Fact p.Prime:=⟨hp⟩
  have h:ringChar (ZMod p)≠2:=by rwa [ZMod.ringChar_zmod_n]
  have hij:(i:ZMod p)≠j:=fun he => hne (by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val he.symm)
  simp only [chi_prime,Nat.cast_add,← Int.cast_mul,← Int.cast_sum]
  rw [mod_sum p (fun x => quadraticChar (ZMod p) (x+i) * quadraticChar (ZMod p) (x+j)),
    field_corr h hij]
  simp
end
end A192718.Split.Shift
end

-- ProductCorr
section
namespace A192718.Split.Shift
open Finset
noncomputable section
def modulus (T:Finset ℕ):=∏ p∈T,p
def divisorsOf (T:Finset ℕ):=T.powerset.image modulus
def repeated (T:Finset ℕ) (e:ℕ → ℕ):=∏ p∈T with e p≠1,(p:ℝ)
theorem complete_product (T:Finset ℕ) (hp:∀ p∈T,p.Prime)
    (F:ℕ → ℕ → ℝ) (hF:∀ p∈T,∀ x,F p x=F p (x%p)) :
    (∑ x∈range (modulus T),∏ p∈T,F p x) = ∏ p∈T,∑ x∈range p,F p x:=by
  classical
  rw [prod_sum T range F]
  apply sum_bij (fun x _ p _ => x % p)
  · intro x hx
    exact mem_pi.mpr fun p hpt => mem_range.mpr (Nat.mod_lt x (hp p hpt).pos)
  · intro x hx y hy h
    have hh:=Selberg.joint_mod T hp (x:=x) (y:=y) (fun p hpt => congrFun (congrFun h p) hpt)
    change x % modulus T=y % modulus T at hh
    rwa [Nat.mod_eq_of_lt (mem_range.mp hx),Nat.mod_eq_of_lt (mem_range.mp hy)] at hh
  · intro b hb
    let a (p:ℕ):=if hh:p∈T then b p hh else 0
    have hn (p:ℕ) (hh:p∈T):=(hp p hh).ne_zero
    have hc:(↑T:Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
      fun p hp' q hq' hne => (Nat.coprime_primes (hp p hp') (hp q hq')).mpr hne
    let x:=Nat.chineseRemainderOfFinset a id T hn hc
    have he (p:ℕ) (hpt:p∈T):x.val % p=b p hpt:=by
      have h:x.val % p=a p % p:=x.property p hpt
      rw [h,show a p=b p hpt from dif_pos hpt]
      exact Nat.mod_eq_of_lt (mem_range.mp (mem_pi.mp hb p hpt))
    exact ⟨x.val,mem_range.mpr (Nat.chineseRemainderOfFinset_lt_prod a id hn hc),
      funext fun p => funext (he p)⟩
  · intro x _
    rw [← prod_attach T (fun p => F p x)]
    exact prod_congr rfl fun p _ => hF p.val p.property x
lemma corr_product (T:Finset ℕ) (e:ℕ → ℕ) (hp:∀ p∈T,p.Prime)
    (F:ℕ → ℕ → ℝ) (hF:∀ p∈T,∀ x,F p x=F p (x%p))
    (habs:∀ p∈T,∀ x,|F p x|≤1)
    (hc:∀ p∈T,∀ i j:ℕ,j%p≠i%p →
      |∑ x∈range p,F p (x+i)*F p (x+j)|≤1) :
    CorrBound (fun x => ∏ p∈T,(F p x)^e p) (modulus T) (divisorsOf T) (repeated T e):=by
  intro i j
  let U:=T.filter fun p => j%p=i%p
  have hu:U ⊆ T:=filter_subset _ _
  have hd:modulus U∈divisorsOf T:=mem_image.mpr ⟨U,mem_powerset.mpr hu,rfl⟩
  have hm:j % modulus U=i % modulus U :=
    Selberg.joint_mod U (fun p h => hp p (hu h)) (fun _ h => (mem_filter.mp h).2)
  have ha (p:ℕ) (h:p∈T) (x r:ℕ):F p (x+r)=F p (x%p+r):=by
    calc _=F p ((x+r)%p):=hF p h _
         _=F p ((x%p+r)%p):=by rw [Nat.mod_add_mod]
         _ = _:=(hF p h _).symm
  let G (p x:ℕ):=(F p (x+i))^e p * (F p (x+j))^e p
  simp only [← prod_mul_distrib]
  change (∑ x∈range (modulus T),∏ p∈T,G p x)≤_
  rw [complete_product T hp G (by intro p h x; unfold G; rw [ha p h x i,ha p h x j])]
  apply le_trans (le_abs_self _)
  rw [Finset.abs_prod]
  have hrep : 0≤ repeated T e:=prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hs:(modulus U:ℝ)≤∑ d∈divisorsOf T,if j%d=i%d then (d:ℝ) else 0:=by
    apply le_trans _ (single_le_sum (f:=fun d => if j%d=i%d then (d:ℝ) else 0)
      (fun d _ => by split <;> positivity) hd)
    rw [if_pos hm]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs hrep)
  unfold repeated modulus U
  rw [Nat.cast_prod,prod_filter,prod_filter,← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro p h
  have hb : |∑ x∈range p,G p x|≤(p:ℝ):=by
    have hle (x:ℕ) (_:x∈range p) : |G p x|≤(1:ℝ):=by
      unfold G
      rw [abs_mul,abs_pow,abs_pow]
      exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (habs p h _))
        (by positivity) (pow_le_one₀ (abs_nonneg _) (habs p h _))
    exact (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_sum hle)
  have hp1:(1:ℝ)≤ p:=by exact_mod_cast (hp p h).pos
  by_cases he:e p=1
  · rw [if_neg (not_not.mpr he),one_mul]
    split
    · exact hb
    · simpa only [G,he,pow_one] using hc p h i j (by assumption)
  rw [if_pos he]
  apply hb.trans
  split
  · exact le_mul_of_one_le_right (by positivity) hp1
  · simp
end
end A192718.Split.Shift
end

-- CharacterSum
section
namespace A192718.Split.Shift
open Finset Filter
theorem character_sum {h Z:ℕ} {β:ℝ} (hZ : 0 < (Z:ℝ))
    (f:Fin (2*h) → ℕ) (hh:h < (univ.image f).card)
    (hp:∀ p∈univ.image f,p.Prime ∧ p≠2 ∧ (p:ℝ)≤(Z:ℝ)^β) (a n:ℕ) :
    |∑ i∈range n,∏ j,chi (f j) (a+i)| ≤
      ((Nat.log 2 n:ℝ)+2)*(2*((2:ℝ)^(h+1)*(Z:ℝ)^((h:ℝ)*β))):=by
  let T:=univ.image f
  let e:=fun p => (univ.filter fun j => f j=p).card
  let H:=fun x => ∏ p∈T,chi p x ^ e p
  have pr (p:ℕ) (h:p∈T):=(hp p h).1
  have hm : 0 < modulus T:=prod_pos fun p h => (pr p h).pos
  have hf (a:ℕ):H (a+modulus T)=H a:=by
    apply prod_congr rfl
    intro p h
    have hd:p ∣ modulus T:=dvd_prod_of_mem id h
    rw [chi_mod p (a+modulus T),Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,add_zero,
      Nat.mod_mod,← chi_mod]
  have hz:block H 0 (modulus T)=0:=by
    simp only [block,H,zero_add]
    rw [complete_product T pr (fun p x => chi p x ^ e p)
      (fun p _ x => congrArg (fun v => v ^ e p) (chi_mod p x))]
    obtain ⟨p,hp',he⟩:=tuple_singleton f hh
    apply prod_eq_zero hp'
    change e p=1 at he
    simpa only [he,pow_one] using chi_zero p (pr p hp') (hp p hp').2.1
  have hd:∀ d∈divisorsOf T,0 < d ∧ d≤ modulus T:=by
    intro d hd
    obtain ⟨S,hs,rfl⟩:=mem_image.mp hd
    have hst:=mem_powerset.mp hs
    exact ⟨prod_pos fun p h => (pr p (hst h)).pos,
      Nat.le_of_dvd hm (prod_dvd_prod_of_subset S T id hst)⟩
  have he : 0≤ repeated T e:=prod_nonneg fun _ _ => Nat.cast_nonneg _
  have hc:=corr_product T e pr chi (fun p _ => chi_mod p) (fun p _ => chi_abs p)
    (fun p h i j => chi_corr p i j (pr p h) (hp p h).2.1)
  simp only [tuple_prod f chi]
  apply (incomplete_corr hm hf hz hd he hc a n).trans
  gcongr
  have hb:repeated T e * (modulus T:ℝ)≤((Z:ℝ)^((h:ℝ)*β))^2:=by
    rw [sq,← Real.rpow_add hZ,show (h:ℝ)*β+h*β=((2*h:ℕ):ℝ)*β by push_cast; ring]
    simpa only [repeated,T,e,modulus,Nat.cast_prod] using tuple_bound f pr (fun p h => (hp p h).2.2)
  have hD:((divisorsOf T).card:ℝ)≤(2:ℝ)^(2*h):=by
    have ht:T.card≤2*h:=by simpa using card_image_le (f:=f) (s:=univ)
    exact_mod_cast (show (divisorsOf T).card≤2^(2*h) from
      card_image_le.trans (by rw [card_powerset]; gcongr; norm_num))
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _=(divisorsOf T).card * 2 * (repeated T e * (modulus T:ℝ)):=by ring
    _≤(2:ℝ)^(2*h)*4 * ((Z:ℝ)^((h:ℝ)*β))^2:=by gcongr; norm_num
    _ = _:=by rw [mul_comm 2 h,pow_mul,pow_succ]; ring
end A192718.Split.Shift
end

-- LogFactor
section
namespace A192718.Split.Shift
open Filter
theorem log_factor:∀ᶠ Z:ℕ in atTop,∀ n:ℕ,(n:ℝ)≤(Z:ℝ)^2 →
    (Nat.log 2 n:ℝ)+2≤(2/Real.log 2 + 2)*Real.log Z:=by
  have ht:Tendsto (fun Z:ℕ => Real.log Z) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with Z hZ
  intro n hn
  rw [add_mul,div_mul_eq_mul_div]
  refine add_le_add ?_ (by linarith)
  have h2 : 0 < Real.log 2:=Real.log_pos (by norm_num)
  rw [le_div_iff₀ h2]
  by_cases h:n=0
  · simp [h]
    linarith
  have hpow:(2:ℝ)^(Nat.log 2 n)≤ n:=by exact_mod_cast Nat.pow_log_le_self 2 h
  have hh:=Real.log_le_log (by positivity) (hpow.trans hn)
  rw [Real.log_pow,Real.log_pow] at hh
  norm_num at hh
  exact hh
end A192718.Split.Shift
end

-- Exceptional
section
namespace A192718.Split.Shift
open Finset Filter
theorem exceptional_character (h:ℕ) (hh : 0 < h) (α β γ δ:ℝ) (hg : γ≤2)
    (hd : γ+h*(β-2*α) < δ) (ho:(h:ℝ)*(3*β-2*α) < δ) :
    ∀ᶠ Z:ℕ in atTop,∀ (a n:ℕ) (Q:Finset ℕ) (w:ℕ → ℝ),
      (n:ℝ)≤(Z:ℝ)^γ →
      (∀ p∈Q,p.Prime ∧ p≠2 ∧ (p:ℝ)≤(Z:ℝ)^β ∧ |w p|≤(Z:ℝ)^(-α)) →
      ((range n |>.filter fun i => 1/Real.log Z < |∑ p∈Q,w p * chi p (a+i)|).card:ℝ)
       ≤(Z:ℝ)^δ:=by
  let K:=(2/Real.log 2 + 2)*(2*(2:ℝ)^(h+1))
  have hK : 0≤ K:=by
    have:=Real.log_pos (by norm_num:(1:ℝ) < 2)
    unfold K
    positivity
  filter_upwards [exceptional_block (Ω:=ℕ) (ι:=ℕ) h 1 hh α β γ δ K hK hd ho,
    log_factor,eventually_ge_atTop 1] with Z hb hl hz
  intro a n Q w hn hp
  have hZ:(1:ℝ)≤ Z:=by exact_mod_cast hz
  have hq:Q ⊆ Icc 1 ⌊(Z:ℝ)^β⌋₊:=fun p h =>
    mem_Icc.mpr ⟨(hp p h).1.pos,Nat.le_floor (hp p h).2.2.1⟩
  have hQ:(Q.card:ℝ)≤(Z:ℝ)^β:=by
    have ht:=card_le_card hq
    rw [Nat.card_Icc,Nat.add_sub_cancel] at ht
    exact (Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))
  refine hb (range n) Q w (fun p i => chi p (a+i)) hQ (by simpa using hn)
    (fun p h => (hp p h).2.2.2) (fun p _ i _ => chi_abs p _) ?_
  intro f hf hc
  have ht (p:ℕ) (h:p∈univ.image f):p.Prime ∧ p≠2 ∧ (p:ℝ)≤(Z:ℝ)^β:=by
    obtain ⟨j,_,rfl⟩:=mem_image.mp h
    exact ⟨(hp _ (hf j)).1,(hp _ (hf j)).2.1,(hp _ (hf j)).2.2.1⟩
  apply (character_sum (by linarith : 0 < (Z:ℝ)) f hc ht a n).trans
  have hn':(n:ℝ)≤(Z:ℝ)^2:=hn.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hZ hg)
  apply le_trans (mul_le_mul_of_nonneg_right (hl n hn') (by positivity))
  unfold K
  exact le_of_eq (by ring)
theorem input_character (t x:ℝ) (ht : 0 < t) (hu:t≤314/1000)
    (hx : 0≤ x) (hx':x≤35/100) :
    ∃ α β:ℝ,0 < α ∧ α < t ∧ t < β ∧
    ∀ᶠ Z:ℕ in atTop,∀ (a n:ℕ) (Q:Finset ℕ) (w:ℕ → ℝ),
      (n:ℝ)≤(Z:ℝ)^(1-x) →
      (∀ p∈Q,p.Prime ∧ p≠2 ∧ (p:ℝ)≤(Z:ℝ)^β ∧ |w p|≤(Z:ℝ)^(-α)) →
      ((range n |>.filter fun i => 1/Real.log Z < |∑ p∈Q,w p * chi p (a+i)|).card:ℝ)
       ≤(Z:ℝ)^(795/1000-x):=by
  obtain ⟨h,α,β,hh,ha,hat,hbt,hd,ho⟩:=input_block t x ht hu hx'
  exact ⟨α,β,ha,hat,hbt,exceptional_character h hh _ _ _ _ (by linarith) hd ho⟩
end A192718.Split.Shift
end

-- LinearClose
section
namespace A192718.Split.Selberg
open Finset Filter
noncomputable section
def LinearPrimeRow (Z ℓ:ℕ) (η:ℝ):Prop :=
  let g:=fun p:ℕ => 1/(p:ℝ)
  ∃ (z:ℕ) (Y:ℝ) (P A:Finset ℕ) (Q:ℕ → Finset ℕ) (b:ℕ → ℝ),
    (Z:ℝ)^(313/1000:ℝ)≤ z ∧ 0 < Y ∧ Y≤(Z:ℝ)^(45/100:ℝ) ∧
    (∀ p∈P,p.Prime ∧ p≠2 ∧ (p:ℝ)≤ Y) ∧
    (∀ p:ℕ,p.Prime → p≠2 → p≤ z → IsSquare (ℓ:ZMod p) → p∈P) ∧
    (∀ p∈P,∀ q∈Q p,q∈P ∧ q < p) ∧
    (∀ p∈P,boundAt (Q p) g ((Real.log Y - Real.log p)/2) (b p)) ∧
    A ⊆ P ∧ (∀ p∈A,Q p=A.filter (· < p)) ∧
    (Z:ℝ)^(-η)≤(∏ i∈A,(1-g i)) ∧
    (∑ p∈A,g p * (∏ i∈Q p,(1-g i)) * b p)≤84/1000 * ∏ i∈A,(1-g i) ∧
    (∑ p∈P \ A,g p * hazard (Q p) g (b p))≤882/1000 * ∏ i∈A,(1-g i)
structure Room (Z:ℕ) (η C:ℝ):Prop where
  big : 1≤(Z:ℝ)
  pos : 0 < η
  small : η≤1/10000
  slack : 4096+2*C≤(Z:ℝ)^η
  log:Real.log Z≤(Z:ℝ)^(1/1000:ℝ)
  cpos : 0 < C
lemma eventRoom {η C:ℝ} (he : 0 < η) (he' : η≤1/10000) (hc : 0 < C) :
    ∀ᶠ Z:ℕ in atTop,Room Z η C:=by
  have ht:=(tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  have hl:=(isLittleO_log_rpow_atTop (by norm_num:(0:ℝ) < 1/1000)).bound
    (by norm_num:(0:ℝ) < 1)
  filter_upwards [ht.eventually (eventually_ge_atTop (4096+2*C)),
    tendsto_natCast_atTop_atTop.eventually hl,eventually_ge_atTop 1] with Z hs hlog hz
  refine ⟨by exact_mod_cast hz,he,he',hs,?_,hc⟩
  have hz0:(0:ℝ)≤ Z:=by positivity
  simp only [Real.norm_eq_abs,one_mul,abs_of_nonneg (Real.rpow_nonneg hz0 _)] at hlog
  exact (le_abs_self _).trans hlog
namespace Room
variable {Z:ℕ} {η C:ℝ}
lemma reserve (h:Room Z η C) {a b K:ℝ}
    (hk:K≤4096+2*C) (hab:a+η≤ b) :
    K*(Z:ℝ)^a≤(Z:ℝ)^b:=by
  have hz : 0 < (Z:ℝ):=by linarith [h.big]
  calc
    _≤(Z:ℝ)^η * (Z:ℝ)^a:=mul_le_mul_of_nonneg_right (hk.trans h.slack) (by positivity)
    _≤_:=by
      rw [← Real.rpow_add hz]
      exact Real.rpow_le_rpow_of_exponent_le h.big (by linarith)
lemma const (h:Room Z η C) {a K:ℝ} (hk:K≤4096) (ha : η≤ a) :
    K≤(Z:ℝ)^a:=by
  exact (hk.trans (by linarith [h.cpos,h.slack]:(4096:ℝ)≤(Z:ℝ)^η)).trans
    (Real.rpow_le_rpow_of_exponent_le h.big ha)
lemma rounded (h:Room Z η C) (a:ℝ) (ha : 2*η≤ a) :
    (Z:ℝ)^(a-η)≤(⌊(Z:ℝ)^a⌋₊:ℝ) ∧ (⌊(Z:ℝ)^a⌋₊:ℝ)≤(Z:ℝ)^a:=by
  have hlo:=h.const (K:=1) (a:=a-η) (by norm_num) (by linarith)
  have hgap:=h.reserve (K:=2) (a:=a-η) (b:=a) (by linarith [h.cpos]) (by linarith)
  exact ⟨by linarith [Nat.lt_floor_add_one ((Z:ℝ)^a)],Nat.floor_le (by positivity)⟩
lemma dyadic (h:Room Z η C) (x:ℝ) (hx : 30/100 < x) :
    ∃ B:ℕ,(∃ j:ℕ,B=4^j) ∧ 8 ∣ B ∧ (Z:ℝ)^x≤4*(B:ℝ) ∧ (Z:ℝ)^(x-η)≤ B ∧ (B:ℝ)≤(Z:ℝ)^x:=by
  let N:=⌊(Z:ℝ)^x⌋₊
  have hn : 0 < N:=Nat.floor_pos.mpr (h.const (by norm_num) (by linarith [h.small]))
  let j:=Nat.log 4 N
  let B:=4^j
  have hu:B≤ N:=Nat.pow_log_le_self _ hn.ne'
  have hl:N < B*4:=by
    simpa [B,j,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 4) N
  have hrange:(Z:ℝ)^x≤4*(B:ℝ):=by
    have h1:(N:ℝ)+1≤(B:ℝ)*4:=by exact_mod_cast hl
    have h2:(Z:ℝ)^x < (N:ℝ)+1:=Nat.lt_floor_add_one _
    linarith
  have hbl:(Z:ℝ)^(x-η)≤ B:=by
    have hgap:=h.reserve (K:=4) (a:=x-η) (b:=x) (by linarith [h.cpos]) (by linarith)
    linarith
  have h16 : 16≤ B:=by
    have hh:=(h.const (K:=16) (by norm_num) (show η≤ x-η by linarith [h.small])).trans hbl
    exact_mod_cast hh
  have hj : 2≤ j:=by
    by_contra! he
    unfold B at h16
    interval_cases j <;> norm_num at h16
  exact ⟨B,⟨j,rfl⟩,dvd_trans (by decide : 8 ∣ 4^2) (pow_dvd_pow 4 hj),hrange,hbl,
    (Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity))⟩
end Room
lemma cancel_square {B p ℓ:ℕ} (hb:∃ j:ℕ,B=4^j)
    (hp:p.Prime) (hne:p≠2) (hs:IsSquare ((B*ℓ:ℕ):ZMod p)) :
    IsSquare (ℓ:ZMod p):=by
  let:Fact p.Prime:=⟨hp⟩
  have h2:(2:ZMod p)≠0:=by
    have h:=mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (show ¬ p ∣ 2 from fun h => hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    simpa using h
  obtain ⟨j,rfl⟩:=hb
  obtain ⟨r,hr⟩:=hs
  rw [Nat.cast_mul,show (4:ℕ)^j=(2^j)^2 by rw [← pow_mul,mul_comm,pow_mul]; rfl,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at hr
  refine ⟨r/2^j,?_⟩
  have hn:=pow_ne_zero j h2
  rw [div_mul_div_comm,← hr,← sq]
  field_simp
def linConstant:=(budget (1/1000) (by norm_num)).choose
lemma row_cost {Z ℓ B U n M:ℕ} {x η:ℝ}
    (h:Room Z η linConstant) (hx0 : 30/100 < x) (hx:x < 31/100)
    (hb:∃ j:ℕ,B=4^j) (hB:(B:ℝ)≤(Z:ℝ)^x)
    (hℓ:(ℓ:ℝ)≤2*(Z:ℝ)^x) (hloc:LinearPrimeRow Z ℓ η)
    (hn : 0 < n) (hnw : 128*n≤(B*U).sqrt)
    (hnl:(Z:ℝ)^(1/2-4*η)≤ n) (hnu:(n:ℝ)≤(Z:ℝ)^(1/2:ℝ))
    (hm:(M:ℝ)≤(Z:ℝ)^(1/2-7*η)):LinearCost B ℓ U M:=by
  have hz:(0:ℝ) < Z:=by linarith [h.big]
  have hz1 : 1≤ Z:=by exact_mod_cast h.big
  obtain ⟨z,Y,P,A,Q,b,hz',hy,hyu,hp,hP,hq,ht,ha,hq',hh,hs,hl⟩:=hloc
  have hz2 : 2≤ z:=by
    exact_mod_cast (h.const (K:=2) (by norm_num) (by linarith [h.small])).trans hz'
  have hzp:(0:ℝ) < z:=by positivity
  have hbℓ:(B:ℝ)*ℓ≤(Z:ℝ)^(2*x+η):=by
    apply (mul_le_mul hB hℓ (by positivity) (by positivity)).trans
    rw [mul_left_comm,← Real.rpow_add hz]
    exact h.reserve (by linarith [h.cpos]) (by linarith)
  have hbn:B*ℓ≤ z^2:=by
    have h':=pow_le_pow_left₀ (by positivity) hz' 2
    rw [sq,← Real.rpow_add hz] at h'
    exact_mod_cast hbℓ.trans ((Real.rpow_le_rpow_of_exponent_le h.big
      (by linarith [h.small])).trans h')
  have hroot:(((B*ℓ).sqrt+1:ℕ):ℝ)≤(Z:ℝ)^(x+2*η):=by
    have h1:((B*ℓ).sqrt:ℝ)^2≤(B:ℝ)*ℓ:=by exact_mod_cast Nat.sqrt_le' (B*ℓ)
    have h2:((B*ℓ).sqrt:ℝ)≤(Z:ℝ)^(x+η):=by
      have h3:((B*ℓ).sqrt:ℝ)^2≤((Z:ℝ)^(x+η))^2:=by
        rw [sq ((Z:ℝ)^(x+η)),← Real.rpow_add hz]
        exact h1.trans (hbℓ.trans (Real.rpow_le_rpow_of_exponent_le h.big (by linarith [h.pos])))
      nlinarith [Real.rpow_pos_of_pos hz (x+η)]
    have h1':=h.const (K:=1) (a:=x+η) (by norm_num) (by linarith)
    rw [Nat.cast_add,Nat.cast_one]
    apply le_trans _ (h.reserve (K:=2) (a:=x+η) (by linarith [h.cpos]) (by linarith))
    linarith
  have hdiv:((n/z+1:ℕ):ℝ)≤(Z:ℝ)^(187/1000+η):=by
    have h':((n/z:ℕ):ℝ)*z≤(n:ℝ):=by exact_mod_cast Nat.div_mul_le_self n z
    have hh':=(mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg (α:=ℝ) (n/z))).trans (h'.trans hnu)
    have h'':((n/z:ℕ):ℝ)≤(Z:ℝ)^(187/1000:ℝ):=by
      apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hz (313/1000:ℝ))
      rw [← Real.rpow_add hz]
      convert hh' using 1
      norm_num
    rw [Nat.cast_add,Nat.cast_one]
    exact (show ((n/z:ℕ):ℝ)+1≤2*(Z:ℝ)^(187/1000:ℝ) by
      linarith [h.const (K:=1) (a:=187/1000) (by norm_num) (by linarith [h.small])]).trans
      (h.reserve (by linarith [h.cpos]) le_rfl)
  have hlarge:(((B*ℓ).sqrt+1:ℕ):ℝ)*((n/z+1:ℕ):ℝ)≤(Z:ℝ)^(1/2-7*η):=by
    apply (mul_le_mul hroot hdiv (by positivity) (by positivity)).trans
    rw [← Real.rpow_add hz]
    exact Real.rpow_le_rpow_of_exponent_le h.big (by linarith [h.small])
  have herr:linConstant*(Z:ℝ)^(1/1000:ℝ)*Y*(1+Real.log Z)≤(Z:ℝ)^(1/2-7*η):=by
    have hc:=h.cpos
    have hlog : 1+Real.log Z≤2*(Z:ℝ)^(1/1000:ℝ):=by
      linarith [h.log,h.const (K:=1) (a:=1/1000) (by norm_num) (by linarith [h.small])]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hyu (by positivity :
      0≤ linConstant*(Z:ℝ)^(1/1000:ℝ))) hlog (by linarith [Real.log_nonneg h.big]) (by positivity)).trans
    apply le_trans _ (h.reserve (K:=2*linConstant) (a:=1/1000+45/100+1/1000)
      (by linarith) (by linarith [h.small]))
    rw [Real.rpow_add hz,Real.rpow_add hz]
    exact le_of_eq (by ring)
  let g:=fun p:ℕ => 1/(p:ℝ)
  have hg (p:ℕ) (hp':p∈P) : 0≤ g p ∧ g p≤2/3:=by
    have h2:(2:ℝ)≤ p:=by exact_mod_cast (hp p hp').1.two_le
    unfold g
    rw [div_le_iff₀ (by linarith:(0:ℝ) < p)]
    exact ⟨by positivity,by linarith⟩
  have hsmall : 90*(Z:ℝ)^(1/2-7*η)≤ n*(∏ i∈A,(1-g i)):=by
    apply le_trans _ (mul_le_mul hnl hh (by positivity) (by positivity))
    rw [← Real.rpow_add hz]
    exact h.reserve (by linarith [h.cpos]) (by linarith [h.pos])
  let t:=(M:ℝ) + (((B*ℓ).sqrt+1:ℕ):ℝ)*((n/z+1:ℕ):ℝ)
  have hyp:t + linConstant*(Z:ℝ)^(1/1000:ℝ)*Y*(1+Real.log Z) ≤
      n*(∏ i∈A,(1-g i))/30:=by
    unfold t
    linarith
  have hyz:Y≤ Z:=hyu.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le h.big (show (45:ℝ)/100≤1 by norm_num))
  obtain ⟨D,hd,h0,hcost⟩:=(budget (1/1000) (by norm_num)).choose_spec.2
    Z Y hz1 hy hyz P A Q g b n t (fun p h' => ⟨(hp p h').1,(hp p h').2.2⟩) hq hg ht ha hq' hs hl hyp
  refine ⟨n,z,P,Q,D,hn,hnw,hz2,hbn,fun p h' => ⟨(hp p h').1,(hp p h').2.1⟩,
    fun p h' hn' hz'' hsq => hP p h' hn' hz'' (cancel_square hb h' hn' hsq),hq,hd,h0,?_⟩
  exact le_sub_iff_add_le.mpr hcost
end
end A192718.Split.Selberg
end

-- PrimeProduct
section
namespace A192718.Split.Selberg
open Finset Filter Real
noncomputable section
private lemma log_factors_le (A:Finset ℕ) (ha:∀ p∈A,Nat.Prime p)
    {n:ℕ} (hn : 1≤ n) :
    (∑ p∈A.filter (· ∣ n),log p)≤ log n:=by
  let S:=A.filter (· ∣ n)
  have hs:S ⊆ n.primeFactors:=by
    intro p hp
    obtain ⟨hp,hd⟩:=mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨ha p hp,hd,by omega⟩
  have hd:(∏ p∈S,p) ∣ n :=
    dvd_trans (Finset.prod_dvd_prod_of_subset S n.primeFactors id hs) (Nat.prod_primeFactors_dvd n)
  have hp (p:ℕ) (h:p∈S):(0:ℝ) < p:=by
    exact_mod_cast (ha p (mem_filter.mp h).1).pos
  have hpos:(0:ℝ) < (∏ p∈S,(p:ℝ)):=prod_pos hp
  have hle:(∏ p∈S,(p:ℝ))≤ n:=by rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd hn hd
  have h:=Real.log_le_log hpos hle
  rw [Real.log_prod (fun p h => (hp p h).ne')] at h
  exact h
theorem weighted_primes_le (N:ℕ) (hN : 1≤ N) (A:Finset ℕ)
    (ha:∀ p∈A,Nat.Prime p ∧ p≤ N) :
    (∑ p∈A,log p / p)≤2*log N:=by
  have count (p:ℕ) (hp:p∈A) :
      (N:ℝ) * (log p / p)≤2 * ∑ x∈range N,if p ∣ x+1 then log p else 0:=by
    obtain ⟨hpr,hle⟩:=ha p hp
    have hp0:=hpr.pos
    have hlo : 1≤ N/p:=by rw [Nat.le_div_iff_mul_le hp0]; simpa
    have hnn:N≤2 * ((N/p)*p):=by
      have h1:=Nat.mod_lt N hp0
      have h2:=Nat.div_add_mod N p
      have h3:=Nat.mul_le_mul_left p hlo
      rw [mul_comm p (N/p)] at h2 h3
      omega
    have hnn':(N:ℝ)≤2*(((N/p:ℕ):ℝ)*p):=by exact_mod_cast hnn
    rw [← sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul]
    have hl : 0≤ log p:=log_nonneg (by exact_mod_cast hp0)
    rw [← mul_div_assoc,div_le_iff₀ (by positivity:(0:ℝ) < p)]
    nlinarith [mul_le_mul_of_nonneg_right hnn' hl]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<N by exact_mod_cast hN)
  rw [mul_sum]
  apply (sum_le_sum count).trans
  rw [← mul_sum,sum_comm,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans (b:=∑ _x∈range N,log N) _ (by simp)
  apply sum_le_sum
  intro x hx
  rw [← sum_filter]
  exact (log_factors_le A (fun p hp => (ha p hp).1) (n:=x+1) (by omega)).trans
    (log_le_log (by positivity) (by exact_mod_cast mem_range.mp hx))
theorem eventual_product {η:ℝ} (he : 0 < η) :
    ∀ᶠ Z:ℕ in atTop,∀ (A:Finset ℕ) (g:ℕ → ℝ),
      (∀ p∈A,p.Prime ∧ 3≤ p ∧ p≤ Z ∧ g p≤2/p) →
      (Z:ℝ)^(-η)≤∏ p∈A,(1-g p):=by
  obtain ⟨Q,hQ⟩:=exists_nat_gt (Real.exp (24/η))
  have hT:=tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hT.eventually (eventually_ge_atTop (12*(Q:ℝ)/η)),
    eventually_ge_atTop 1] with Z hlog hz
  have hz':(0:ℝ) < Z:=by exact_mod_cast hz
  have hzlog : 12*(Q:ℝ)≤ log Z * η:=(div_le_iff₀ he).mp hlog
  intro A g ha
  have h0 (p:ℕ) (hp:p∈A) : 0 < 1-g p:=by
    obtain ⟨_,h3,_,hg⟩:=ha p hp
    have h3':(3:ℝ)≤ p:=by exact_mod_cast h3
    apply sub_pos.mpr
    exact hg.trans_lt ((div_lt_iff₀ (by linarith:(0:ℝ) < p)).mpr (by linarith))
  have hbound (p:ℕ) (hp:p∈A) :
      -log (1-g p)≤(η/4)*(log p / p) + (if p < Q then 6 else 0):=by
    obtain ⟨hpr,h3,_,hg⟩:=ha p hp
    have h3':(3:ℝ)≤ p:=by exact_mod_cast h3
    have hp':(0:ℝ) < p:=by linarith
    have h1 : -log (1-g p)≤6 / (p:ℝ):=by
      rw [← Real.log_inv]
      apply (Real.log_le_sub_one_of_pos (inv_pos.mpr (h0 p hp))).trans
      rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ (h0 p hp)]
      have hh : 1≤(1-2/(p:ℝ))*(6/p+1):=by
        field_simp
        nlinarith
      rw [mul_comm (6 / (p:ℝ) + 1)]
      exact hh.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hg 1) (by positivity : 0≤6/(p:ℝ)+1))
    apply h1.trans
    split
    next h =>
      have hl:=log_nonneg (show (1:ℝ)≤ p by linarith)
      apply le_add_of_nonneg_of_le (by positivity)
      rw [div_le_iff₀ hp']
      linarith
    next h =>
      rw [add_zero,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hp'.le
      have hh:=Real.log_le_log (Real.exp_pos _) (hQ.le.trans
        (by exact_mod_cast (Nat.le_of_not_gt h):(Q:ℝ)≤ p))
      rw [Real.log_exp] at hh
      linarith [(div_le_iff₀ he).mp hh]
  have hsum:=sum_le_sum hbound
  rw [sum_neg_distrib,sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at hsum
  have hcnt:(A.filter (· < Q)).card≤ Q:=by
    apply le_trans _ (card_range Q).le
    exact card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have hcnt':((A.filter (· < Q)).card:ℝ)≤ Q:=by exact_mod_cast hcnt
  have hwt:=mul_le_mul_of_nonneg_left
    (weighted_primes_le Z hz A fun p hp => ⟨(ha p hp).1,(ha p hp).2.2.1⟩)
    (show 0≤η/4 by positivity)
  rw [← log_le_log_iff (Real.rpow_pos_of_pos hz' _) (prod_pos h0),Real.log_rpow hz',
    Real.log_prod (fun p hp => (h0 p hp).ne')]
  linarith
def ScalarRow (Z ℓ:ℕ):Prop :=
  let g:=fun p:ℕ => 1/(p:ℝ)
  ∃ (z:ℕ) (Y:ℝ) (P A:Finset ℕ) (Q:ℕ → Finset ℕ) (b:ℕ → ℝ),
    (Z:ℝ)^(313/1000:ℝ)≤ z ∧ 0 < Y ∧ Y≤(Z:ℝ)^(45/100:ℝ) ∧
    (∀ p∈P,p.Prime ∧ p≠2 ∧ (p:ℝ)≤ Y) ∧
    (∀ p:ℕ,p.Prime → p≠2 → p≤ z → IsSquare (ℓ:ZMod p) → p∈P) ∧
    (∀ p∈P,∀ q∈Q p,q∈P ∧ q < p) ∧
    (∀ p∈P,boundAt (Q p) g ((Real.log Y - Real.log p)/2) (b p)) ∧
    A ⊆ P ∧ (∀ p∈A,Q p=A.filter (· < p)) ∧
    (∑ p∈A,g p * (∏ i∈Q p,(1-g i)) * b p)≤84/1000 * ∏ i∈A,(1-g i) ∧
    (∑ p∈P \ A,g p * hazard (Q p) g (b p))≤882/1000 * ∏ i∈A,(1-g i)
end
end A192718.Split.Selberg
end

-- QuadraticClose
section
namespace A192718.Split.Selberg
open Finset Filter
noncomputable section
namespace Ladder
def p (Z:ℕ) (a:ℝ):ℝ:=(Z:ℝ)^a
structure Big (Z:ℕ) (s:ℝ):Prop where
  z : 1≤(Z:ℝ)
  s0 : 0 < s
  s1:s < 1/100000
  room : 1000000≤ p Z s
  log:Real.log (Z:ℝ)≤ p Z s
variable {Z:ℕ} {s:ℝ}
theorem Big.pos (h:Big Z s) : 0 < (Z:ℝ):=lt_of_lt_of_le zero_lt_one h.z
theorem Big.pp (h:Big Z s) (a:ℝ) : 0 < p Z a:=Real.rpow_pos_of_pos h.pos _
theorem Big.one (_h:Big Z s):p Z 1=Z:=Real.rpow_one _
theorem Big.mono (h:Big Z s) {a b:ℝ} (hab:a≤ b) :
    p Z a≤ p Z b:=Real.rpow_le_rpow_of_exponent_le h.z hab
theorem Big.mul (h:Big Z s) (a b:ℝ) :
    p Z a * p Z b=p Z (a+b):=(Real.rpow_add h.pos _ _).symm
theorem Big.pow (h:Big Z s) (a:ℝ) (i:ℕ) :
    (p Z a)^i=p Z (a*i):=(Real.rpow_mul_natCast h.pos.le _ _).symm
theorem Big.slack (h:Big Z s) {a b:ℝ} (hab:a+s≤ b) :
    1000000 * p Z a≤ p Z b:=by
  apply le_trans (mul_le_mul_of_nonneg_right h.room (h.pp a).le)
  rw [h.mul]
  exact h.mono (by linarith)
theorem Big.large (h:Big Z s) {a:ℝ} (ha:s≤ a) :
    1000000≤ p Z a:=h.room.trans (h.mono ha)
theorem Big.eventual (hs : 0 < s) (hs':s < 1/100000) :
    ∀ᶠ Z:ℕ in atTop,Big Z s:=by
  have hl:=(isLittleO_log_rpow_atTop hs).bound (show (0:ℝ) < 1 by norm_num)
  have hp:=(tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  filter_upwards [hp.eventually (eventually_ge_atTop 1000000),
    tendsto_natCast_atTop_atTop.eventually hl,
    eventually_ge_atTop 1] with Z h1 h2 h3
  refine ⟨by exact_mod_cast h3,hs,hs',h1,?_⟩
  rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,abs_of_nonneg (by positivity : 0≤(Z:ℝ)^s)] at h2
  exact (le_abs_self _).trans h2
theorem Big.lower (h:Big Z s) {a:ℝ} (ha : 2*s≤ a) :
    p Z (a-s)≤(⌊p Z a⌋₊:ℝ):=by
  linarith [Nat.lt_floor_add_one (p Z a),h.slack (a:=a-s) (b:=a) (by linarith),
    h.large (a:=a-s) (by linarith)]
theorem Big.upper (h:Big Z s) (a:ℝ) :
    (⌊p Z a⌋₊:ℝ)≤ p Z a:=Nat.floor_le (h.pp a).le
def dyad (Z:ℕ) (a:ℝ):=4 ^ Nat.log 4 ⌊p Z a⌋₊
theorem dyad_spec (h:Big Z s) {a:ℝ} (ha : 2*s≤ a) :
    p Z (a-s)≤ dyad Z a ∧ (dyad Z a:ℝ)≤ p Z a ∧
    (∃ j:ℕ,dyad Z a=2^j) ∧ 8 ∣ dyad Z a:=by
  have hbig:=h.large (a:=a-s) (by linarith)
  have hu:=h.large (a:=a) (by linarith [h.s0])
  have hn : 0 < ⌊p Z a⌋₊:=Nat.floor_pos.mpr (by linarith)
  have hl:p Z (a-s)≤(dyad Z a:ℝ):=by
    have ht:=Nat.lt_pow_succ_log_self (b:=4) (by decide) ⌊p Z a⌋₊
    rw [pow_succ] at ht
    have ht':(⌊p Z a⌋₊:ℝ) < (dyad Z a:ℝ)*4:=by unfold dyad; exact_mod_cast ht
    linarith [Nat.lt_floor_add_one (p Z a),h.slack (a:=a-s) (b:=a) (by linarith)]
  have hd:dyad Z a=2^(2*Nat.log 4 ⌊p Z a⌋₊):=by rw [pow_mul]; rfl
  have h8 : 8≤ dyad Z a:=by exact_mod_cast (show (8:ℝ)≤(dyad Z a:ℝ) by linarith)
  refine ⟨hl,le_trans ?_ (h.upper a),⟨_,hd⟩,?_⟩
  · exact_mod_cast Nat.pow_log_le_self 4 hn.ne'
  · rw [hd] at h8 ⊢
    exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (show 2^3≤_ from h8))
lemma log_input (h:Big Z s) {J N:ℕ} {q:ℝ}
    (hq : 1000000≤ q) (hj : 1000000 * (J:ℝ)≤ q)
    (hn : 1000000 * (q * p Z s)≤(N:ℝ)) (hnz:(N:ℝ)≤ Z) :
    q≤((N:ℝ)*Real.log 2 - Real.log ((N:ℝ)+1)) / Real.log N - (98304*J+2:ℝ):=by
  have hh:q * p Z s≥1000000 * p Z s :=
    mul_le_mul_of_nonneg_right hq (h.pp s).le
  have hnn : 1 < (N:ℝ):=by linarith [h.room]
  have hlog:=(Real.log_le_log (show 0 < (N:ℝ) by positivity) hnz).trans h.log
  have htwo : 1/2≤ Real.log 2:=by
    have:=Real.one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ) < 2)
    norm_num at this
    linarith
  have hl:Real.log ((N:ℝ)+1)≤2 * p Z s:=by
    have hl:(N:ℝ)+1≤(Z:ℝ)^2:=by nlinarith [h.room]
    obtain h1:=Real.log_le_log (by positivity) hl
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith [h.log]
  rw [le_sub_iff_add_le,le_div_iff₀ (Real.log_pos hnn)]
  have h1:(q + (98304*J + 2:ℝ))*Real.log N≤(2*q) * p Z s :=
    mul_le_mul (by linarith) hlog (Real.log_pos hnn).le (by linarith)
  linarith [mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α:=ℝ) N)]
set_option maxHeartbeats 800000 in
theorem certify (h:Big Z s) {x:ℝ} (hx : 3/10 < x) (hx':x < 31/100)
    {ℓ U C:ℕ} (hl:p Z x≤ℓ) (hu:(ℓ:ℝ)≤2*p Z x)
    (hU:p Z (1-x-4*s)≤ U) (hc:(C:ℝ)≤ p Z (4/5-x-30*s)) :
    certifiedInputs ℓ U C:=by
  have hs:=h.s0
  have hs':=h.s1
  let J:=dyad Z (1/5-2*s)
  let N:=⌊p Z (3/5-x-11*s)⌋₊
  obtain ⟨hJ,hJ',hj,_⟩:=dyad_spec (a:=1/5-2*s) h (by linarith)
  change p Z (1/5-2*s-s)≤(J:ℝ) at hJ
  change (J:ℝ)≤_ at hJ'
  have hN:p Z (3/5-x-11*s-s)≤ N:=h.lower (by linarith)
  have hN':(N:ℝ)≤ p Z (3/5-x-11*s):=h.upper _
  have hj0:=h.large (a:=1/5-2*s-s) (by linarith)
  refine ⟨J,N,?_,hj,?_,?_,?_,?_⟩
  · exact_mod_cast (show (2308:ℝ) < J by linarith)
  · have hle:=h.slack (a:=1/5-2*s) (b:=x) (by linarith)
    exact_mod_cast (show 98304 * (J:ℝ) < ℓ by linarith)
  · have hmul:=mul_le_mul hu hN' (Nat.cast_nonneg _) (by have:=h.pp x; positivity)
    rw [mul_assoc,h.mul] at hmul
    have hb:=pow_le_pow_left₀ (h.pp _).le hJ 3
    rw [h.pow] at hb
    norm_num at hb
    have hea:=h.slack (a:=x+(3/5-x-11*s)) (b:=(1/5-2*s-s)*3) (by linarith)
    exact_mod_cast (show (ℓ:ℝ) * N < (J:ℝ)^3 by linarith [h.pp (x+(3/5-x-11*s))])
  · have hb:=pow_le_pow_left₀ (Nat.cast_nonneg _) hJ' 2
    rw [h.pow] at hb
    norm_num at hb
    have hmul:=mul_le_mul hN' hb (by positivity) (h.pp _).le
    rw [h.mul] at hmul
    have hea:=h.slack (a:=(3/5-x-11*s)+(1/5-2*s)*2) (b:=1-x-4*s) (by linarith)
    exact_mod_cast (show (N:ℝ) * (384 * (J:ℝ)^2)≤ U by
      linarith [h.pp ((3/5-x-11*s)+(1/5-2*s)*2)])
  · have hq : 1000000≤ p Z (3/5-x-14*s):=h.large (by linarith)
    have hj1 : 1000000 * (J:ℝ)≤ p Z (3/5-x-14*s) :=
      (mul_le_mul_of_nonneg_left hJ' (by norm_num)).trans (h.slack (by linarith))
    have hn : 1000000 * (p Z (3/5-x-14*s) * p Z s)≤(N:ℝ):=by
      rw [h.mul]
      exact (h.slack (b:=3/5-x-11*s-s) (by linarith)).trans hN
    have hnz:=hN'.trans ((h.mono (b:=1) (by linarith)).trans (h.one.le))
    have hh:=log_input h hq hj1 hn hnz
    have hj2:p Z (1/5-4*s)≤((J/64:ℕ):ℝ):=by
      have ht:(J:ℝ) < ((J/64:ℕ):ℝ)*64+64:=by
        exact_mod_cast (Nat.lt_div_mul_add (a:=J) (b:=64) (by decide))
      linarith [h.slack (a:=1/5-4*s) (b:=1/5-2*s-s) (by linarith),
        h.large (a:=1/5-4*s) (by linarith)]
    apply le_trans _ (mul_le_mul hh hj2 (h.pp _).le (by linarith))
    rw [h.mul]
    linarith [h.slack (a:=4/5-x-30*s) (b:=(3/5-x-14*s)+(1/5-4*s)) (by linarith)]
theorem divisor_eventual (hs : 0 < s) :
    ∀ᶠ Z:ℕ in atTop,∀ d≤16*Z,d.divisors.card≤⌊p Z (2*s)⌋₊:=by
  obtain ⟨C,hC,hc⟩:=divisor_uniform (s/2) (by positivity)
  have hp:=(tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 16,hp.eventually (eventually_ge_atTop C)] with Z hz hu
  change C≤ p Z s at hu
  intro d hd
  apply Nat.le_floor
  have hz' : 0 < (Z:ℝ):=by exact_mod_cast (show 0 < Z by omega)
  have he:((Z^2:ℕ):ℝ)^(s/2)=p Z s:=by
    rw [Nat.cast_pow,← Real.rpow_natCast_mul hz'.le]
    norm_num [p]
    ring_nf
  have hh:=hc (Z^2) d (by nlinarith) (by nlinarith)
  rw [he] at hh
  apply hh.trans
  apply le_trans (mul_le_mul_of_nonneg_right hu (by linarith : 0≤ p Z s))
  unfold p
  rw [← Real.rpow_add hz',two_mul]
theorem discard_bound (h:Big Z s) {x δ:ℝ}
    (hx : 3/10 < x) (hd : 50*s≤δ)
    {K R U:ℕ} (hk:(K:ℝ)≤ p Z s) (hr:p Z (x-s)≤ R)
    (hu:(U:ℝ)≤ p Z (1-x)) :
    let D:=⌊p Z (2*s)⌋₊
    let n:=⌊p Z (x-6*s)⌋₊
    let C:=⌊p Z (1/2-30*s)⌋₊
    (p Z (x+1/2-δ) + U)*D + (K:ℝ)*n*C < (R:ℝ)*C:=by
  have hs:=h.s0
  have ht:=h.s1
  dsimp only
  have hb:=mul_le_mul hr (h.lower (a:=1/2-30*s) (by linarith)) (h.pp _).le (by positivity)
  rw [h.mul] at hb
  have hh:=mul_le_mul (mul_le_mul hk (h.upper (x-6*s)) (by positivity) (h.pp _).le)
    (h.upper (1/2-30*s)) (by positivity) (mul_nonneg (h.pp _).le (h.pp _).le)
  rw [h.mul,h.mul] at hh
  have hu':=mul_le_mul hu (h.upper (2*s)) (by positivity) (h.pp _).le
  rw [h.mul] at hu'
  have hδ:=mul_le_mul_of_nonneg_left (h.upper (2*s)) (h.pp (x+1/2-δ)).le
  rw [h.mul] at hδ
  let e:=x-s+(1/2-30*s-s)
  have he1:=h.slack (a:=s+(x-6*s)+(1/2-30*s)) (b:=e) (by unfold e; linarith)
  have he2:=h.slack (a:=1-x+2*s) (b:=e) (by unfold e; linarith)
  have he3:=h.slack (a:=x+1/2-δ+2*s) (b:=e) (by unfold e; linarith)
  rw [add_mul]
  linarith only [hb,hh,hu',hδ,he1,he2,he3,h.pp e]
lemma root_length (h:Big Z s) {x η:ℝ} (he:s≤η)
    {B:ℕ} (hb : 0 < B) (hb':(B:ℝ)≤ p Z x) :
    ∃ L:ℕ,4*(L:ℝ)≤ p Z η * Real.sqrt (p Z x/B) ∧
      ∀ ℓ:ℕ,(ℓ:ℝ)≤2*p Z x → 4*(B*ℓ)≤(B*L)^2:=by
  let y:=Real.sqrt (p Z x/B)
  have hy : 1≤ y:=by
    apply Real.le_sqrt_of_sq_le
    rw [one_pow,le_div_iff₀ (by positivity:(0:ℝ) < B),one_mul]
    exact hb'
  refine ⟨⌈3*y⌉₊,?_,?_⟩
  · have h1:=Nat.ceil_lt_add_one (show 0≤3*y by linarith)
    have h2:=mul_le_mul_of_nonneg_right (h.large he) (show 0≤ y by linarith)
    change 4 * _≤ p Z η * y
    linarith
  · intro ℓ hℓ
    have h1:=pow_le_pow_left₀ (show 0≤3*y by linarith) (Nat.le_ceil (3*y)) 2
    have h2:=mul_le_mul_of_nonneg_left h1 (sq_nonneg (B:ℝ))
    have h3:(B:ℝ)^2 * (3*y)^2=9 * B * p Z x:=by
      have h0:(B:ℝ)≠0:=by positivity
      unfold y
      rw [mul_pow,Real.sq_sqrt (div_nonneg (h.pp x).le (by positivity))]
      field_simp
      ring
    rw [h3,← mul_pow] at h2
    exact_mod_cast (show 4*((B:ℝ)*ℓ)≤((B:ℝ)*⌈3*y⌉₊)^2 by
      nlinarith [mul_le_mul_of_nonneg_left hℓ (Nat.cast_nonneg (α:=ℝ) B)])
lemma survivors_needed (h:Big Z s) {u v:ℝ} (hv:v≤ u+s)
    (_hu : 2*s≤ u) :
    ⌊p Z (u+4*s)⌋₊ + ⌊p Z v⌋₊ * ⌊p Z (2*s)⌋₊≤⌊p Z (u+5*s)⌋₊:=by
  have hs:=h.s0
  apply Nat.le_floor
  rw [Nat.cast_add,Nat.cast_mul]
  have hh:=mul_le_mul (h.upper v) (h.upper (2*s)) (by positivity) (h.pp _).le
  rw [h.mul] at hh
  linarith only [hh,h.upper (u+4*s),h.slack (a:=u+4*s) (b:=u+5*s) (by linarith),
    h.slack (a:=v+2*s) (b:=u+5*s) (by linarith),h.pp (u+5*s)]
lemma remaining_inputs (h:Big Z s) {x u:ℝ} (hx:x < 31/100)
    (hu : 4/5-x-30*s≤ u) :
    p Z (u-2*s)≤((⌊p Z u⌋₊ - ⌊p Z (796/1000-x)⌋₊:ℕ):ℝ):=by
  have hs:=h.s0
  have ht:=h.s1
  have hm:=h.mono (a:=796/1000-x) (b:=u-2*s) (by linarith)
  have hle:=h.slack (a:=u-2*s) (b:=u-s) (by linarith)
  have hc:=h.lower (a:=u) (by linarith)
  have h0:=h.pp (u-2*s)
  have hE:=h.upper (796/1000-x)
  have he : ⌊p Z (796/1000-x)⌋₊≤⌊p Z u⌋₊:=by
    exact_mod_cast (show (⌊p Z (796/1000-x)⌋₊:ℝ)≤⌊p Z u⌋₊ by linarith)
  rw [Nat.cast_sub he]
  linarith
lemma size_result (h:Big Z s) {x u η:ℝ} (hx : 3/10 < x)
    (hx':x < 31/100) (hu : 4/5-x-30*s≤ u) (he : 20*s≤η)
    {B V:ℕ} (hb:(B:ℝ)≤ p Z (2*u-1+x+20*s)) (hv:(V:ℝ)≤ p Z (1-x)) :
    p Z x * p Z (u-η) * Real.sqrt ((B:ℝ)*V) ≤
      (⌊p Z (x-6*s)⌋₊:ℝ) *
        (((⌊p Z u⌋₊ - ⌊p Z (796/1000-x)⌋₊)*⌊p Z (u+4*s)⌋₊:ℕ):ℝ):=by
  have hs:=h.s0
  have ht:=h.s1
  have hw:Real.sqrt ((B:ℝ)*V)≤ p Z (u+10*s):=by
    refine Real.sqrt_le_iff.mpr ⟨(h.pp _).le,?_⟩
    apply le_trans (mul_le_mul hb hv (by positivity) (h.pp _).le)
    rw [h.mul,h.pow]
    apply h.mono
    norm_num
    linarith
  rw [Nat.cast_mul]
  have hn:=h.lower (a:=x-6*s) (by linarith)
  have hc:=remaining_inputs h hx' hu
  have hm:=h.lower (a:=u+4*s) (by linarith)
  apply le_trans (mul_le_mul_of_nonneg_left hw (mul_nonneg (h.pp _).le (h.pp _).le))
  apply le_trans _ (mul_le_mul hn (mul_le_mul hc hm (h.pp _).le (by positivity))
    (mul_nonneg (h.pp _).le (h.pp _).le) (by positivity))
  rw [h.mul,h.mul,h.mul,h.mul]
  exact h.mono (by linarith)
lemma shrinks {B U ℓ M C D E H:ℕ}
    (he:∃ X:Finset ℕ,X.card≤ E ∧ ∀ t∈Ioc 0 U,t ∉ X →
      localQuadratic B M ℓ t H)
    (hb : 8 ∣ B) (hu : 4*U≤ M) {W:ℕ} (hW:W+C*D≤ H) :
    localShifts B U M ℓ W C D E:=by
  obtain ⟨X,hx,h⟩:=he
  refine ⟨hb,hu,X,hx,?_⟩
  intro t ht htx
  obtain ⟨z,P,Y,A,h1,h2,h3,h4,h5,h6,h7,h8⟩:=h t ht htx
  exact ⟨z,P,Y,A,h1,h2,h3,h4,h5,h6,h7,(Nat.cast_le.mpr hW).trans h8⟩
def U (Z:ℕ) (x s:ℝ) (i:ℕ):=4^i * ⌊p Z (1-x-3*s)⌋₊
def grade (x s:ℝ) (K i:ℕ):=4/5-x-30*s+i*((x-3/10)/K)
def B (Z:ℕ) (x s u:ℝ):=dyad Z (2*u-1+x+20*s)
theorem grid {x:ℝ} (hx : 3/10 < x) (hs : 0 < s) :
    let K:=⌈(x-3/10)/s⌉₊
    grade x s K 0=4/5-x-30*s ∧ grade x s K K=1/2-30*s ∧
    ∀ i∈range K,4/5-x-30*s≤ grade x s K i ∧ grade x s K i≤1/2-30*s ∧
      grade x s K (i+1)≤ grade x s K i+s:=by
  let K:=⌈(x-3/10)/s⌉₊
  have hq : 0 < x-3/10:=by linarith
  have hk:(x-3/10)/s≤(K:ℝ):=Nat.le_ceil _
  have hk0 : 0 < (K:ℝ):=lt_of_lt_of_le (by positivity) hk
  have hk':(x-3/10)/K≤ s:=(div_le_iff₀ hk0).mpr (by linarith [(div_le_iff₀ hs).mp hk])
  have he:(K:ℝ)*((x-3/10)/K)=x-3/10:=by field_simp
  refine ⟨by simp [grade],by unfold grade; linarith,?_⟩
  intro i hi
  have hi':(i:ℝ)≤ K:=by exact_mod_cast (mem_range.mp hi).le
  have h:=mul_le_mul_of_nonneg_right hi' (show 0≤(x-3/10)/K by positivity)
  change 4/5-x-30*s≤ grade x s K i ∧ grade x s K i≤1/2-30*s ∧
      grade x s K (i+1)≤ grade x s K i+s
  unfold grade
  rw [Nat.cast_add,Nat.cast_one]
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith,by linarith⟩
lemma cutoff_bounds (h:Big Z s) {x:ℝ} (hx:x < 31/100) {K:ℕ}
    (hk:(4:ℝ)^K≤ p Z s) {i:ℕ} (hi:i≤ K) :
    p Z (1-x-4*s)≤ U Z x s i ∧ (U Z x s i:ℝ)≤ p Z (1-x-2*s) ∧
    ∀ ℓ:ℕ,(ℓ:ℝ)≤2*p Z x → ℓ * U Z x s i≤ Z:=by
  have hs:=h.s0
  have ht:=h.s1
  have hr:(U Z x s i:ℝ)≤ p Z (1-x-2*s):=by
    unfold U
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have h4:=(pow_le_pow_right₀ (by norm_num:(1:ℝ)≤4) hi).trans hk
    apply le_trans (mul_le_mul h4 (h.upper _) (by positivity) (h.pp _).le)
    rw [h.mul]
    exact h.mono (by linarith)
  refine ⟨?_,hr,?_⟩
  · unfold U
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num:(1:ℝ)≤4)))
    rw [show 1-x-4*s=1-x-3*s-s by ring]
    exact h.lower (by linarith)
  · intro ℓ hl
    have he:=mul_le_mul hl hr (Nat.cast_nonneg _) (by have:=h.pp x; positivity)
    rw [mul_assoc,h.mul] at he
    have hh:=h.slack (a:=x+(1-x-2*s)) (b:=1) (by linarith)
    rw [h.one] at hh
    exact_mod_cast (show (ℓ:ℝ) * U Z x s i≤ Z by linarith [h.pp (x+(1-x-2*s))])
theorem cutoff_growth (Z:ℕ) (x s:ℝ) (i:ℕ) :
    4 * U Z x s i≤ U Z x s (i+1):=by unfold U; rw [pow_succ]; exact le_of_eq (by ring)
def PrimeMass (Z:ℕ) (B ℓ t:ℕ):Prop :=
  let g:=fun q => ((roots (quad (B*t)) q).card:ℝ)/q
  ∃ (z:ℕ) (Y:ℝ) (P A:Finset ℕ) (Q:ℕ→Finset ℕ) (b:ℕ→ℝ),
    p Z (313/1000)≤ z ∧ 0 < Y ∧ Y≤ p Z (45/100) ∧
    (∀ q∈P,q.Prime ∧ q≠2 ∧ (q:ℝ)≤ Y) ∧
    (∀ q:ℕ,q.Prime → q≠2 → q≤ z → IsSquare ((B*ℓ:ℕ):ZMod q) → q∈P) ∧
    (∀ q∈P,∀ a∈Q q,a∈P ∧ a < q) ∧
    (∀ q∈P,boundAt (Q q) g ((Real.log Y - Real.log q)/2) (b q)) ∧
    A ⊆ P ∧ (∀ q∈A,Q q=A.filter (· < q)) ∧
    (∑ q∈A,g q * (∏ i∈Q q,(1-g i))*b q)≤84/1000 * ∏ i∈A,(1-g i) ∧
    (∑ q∈P \ A,g q*hazard (Q q) g (b q))≤882/1000 * ∏ i∈A,(1-g i)
set_option maxHeartbeats 1200000 in
lemma scalar (h:Big Z s) {u C Y W:ℝ} {n z H R:ℕ}
    (hu : 48/100≤ u) (_hc : 0 < C) (hc':C≤ p Z s)
    (hy : 0 < Y) (hy':Y≤ p Z (45/100)) (hw:p Z (-s)≤ W)
    (hn:p Z (u+15/2*s)≤4*(n:ℝ)+4)
    (hz:p Z (313/1000)≤ z) (hr:(R:ℝ)≤ p Z (312/1000))
    (hh:(H:ℝ)≤ p Z (u+5*s)) :
    (H:ℝ) + R*(2*((2*n)/z+1):ℕ) + C*(Z:ℝ)^s*Y*(1+Real.log Z)≤(n:ℝ)*W/30:=by
  have hs:=h.s0
  have ht:=h.s1
  have hp:=h.pp s
  have hn' : 1000000≤4*(n:ℝ)+4:=(h.large (a:=u+15/2*s) (by linarith)).trans hn
  have bound {a d v b:ℝ} (ha:a≤ p Z v) (hd:p Z b≤ d) (ha':s+v+s≤ b) :
      1000000*(p Z s * a)≤ d:=by
    apply le_trans _ ((h.slack ha').trans hd)
    rw [← h.mul]
    gcongr
  have h1:=bound hh hn (by linarith)
  have h2:=bound hr hn (by linarith)
  have h3:=mul_le_mul_of_nonneg_right (bound hr hz (by linarith))
    (Nat.cast_nonneg (α:=ℝ) (2*n/z))
  have h4:((2*n/z:ℕ):ℝ)*z≤2*n:=by exact_mod_cast Nat.div_mul_le_self (2*n) z
  have hl:=Real.log_nonneg h.z
  have h5:p Z s * (C*(Z:ℝ)^s*Y*(1+Real.log Z))≤2*p Z (s+s+s+45/100+s):=by
    calc
      _≤ p Z s * (p Z s*p Z s*p Z (45/100)*(2*p Z s)):=by
        change p Z s * (C*p Z s*Y*(1+Real.log Z))≤_
        have hpp:=h.pp (45/100)
        gcongr
        linarith [h.room,h.log]
      _ = _:=by simp only [← h.mul]; ring
  have h6:=(h.slack (b:=u+15/2*s) (a:=s+s+s+45/100+s) (by linarith)).trans hn
  have h7:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hp.le)
    (Nat.cast_nonneg (α:=ℝ) n)
  rw [h.mul,add_neg_cancel,show p Z 0=1 by simp [p]] at h7
  apply le_of_mul_le_mul_left _ hp
  push_cast
  linarith only [h1,h2,h3,h4,h5,h6,h7,hn']
end Ladder
end
end A192718.Split.Selberg
end

-- EarlyLoss
section
namespace A192718.Split.Selberg
open Finset
noncomputable section
theorem early_poly {x H h:ℝ} (hx : 0 < x) (hx':x≤1) (hh : 0≤ h)
    (hs:H * Real.sqrt x≤104/100 * h) :
    H * (265/1000 * x^2 / (2-x)^2)≤ h * (35/1000 * x + 245/1000 * x^2):=by
  have he:Real.sqrt x≤(1+x)/2:=by
    nlinarith [Real.sq_sqrt hx.le,sq_nonneg (Real.sqrt x-1)]
  have hs':H*x≤104/100 * h * ((1+x)/2):=by
    calc
      _=H * Real.sqrt x * Real.sqrt x:=by rw [mul_assoc,Real.mul_self_sqrt hx.le]
      _≤_:=mul_le_mul hs he (by positivity) (by positivity)
  have hp : 4*(1+x)≤(1+7*x)*(2-x)^2:=by
    linarith [mul_nonneg (mul_nonneg hx.le (sub_nonneg.mpr hx'))
      (show 0≤20-7*x by linarith)]
  rw [← mul_div_assoc,div_le_iff₀ (pow_pos (show 0 < 2-x by linarith) 2)]
  linarith only [mul_le_mul_of_nonneg_right hs' hx.le,
    mul_le_mul_of_nonneg_left hp (mul_nonneg hh hx.le),
    mul_nonneg (mul_nonneg hh hx.le) (show 0≤1+x by linarith)]
theorem early_variance (Q:Finset ℕ) (g:ℕ → ℝ) (R L x:ℝ)
    (hl : 0 < L) (hx : 0 < x) (hu:x≤1) (hr:(2-x/2)*L≤ R)
    (hm:(∑ i∈Q,Real.log i * g i)≤51/100*x*L)
    (hv:(∑ i∈Q,(Real.log i)^2 * (g i*(1-g i)))≤255/1000*x^2*L^2) :
    boundAt Q g R (265/1000*x^2/(2-x)^2):=by
  let m:=∑ i∈Q,Real.log i * g i
  have h : 99/100*(2-x)*L≤ R-m:=by
    unfold m
    linarith [mul_nonneg (sub_nonneg.mpr hu) hl.le]
  have ht : 0 < 2-x:=by linarith
  have hpos : 0 < R-m:=lt_of_lt_of_le (by positivity) h
  left
  refine ⟨sub_pos.mp hpos,?_⟩
  apply (div_le_div_of_nonneg_right hv (sq_nonneg _)).trans
  apply le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) h 2))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [show 0≤ x^2 * L^2 * (2-x)^2 by positivity]
def earlyLocal (Q:Finset ℕ) (g:ℕ → ℝ) (R L x H h:ℝ):Prop :=
  (H * Real.sqrt x≤104/100*h ∧
    (∑ i∈Q,Real.log i * g i)≤51/100*x*L ∧
    (∑ i∈Q,(Real.log i)^2 * (g i*(1-g i)))≤255/1000*x^2*L^2) ∨
  ∃ C u:ℝ,1≤ C ∧ 0≤ u ∧ H*x^2≤ C*h ∧
    Real.exp ((∑ i∈Q,g i * (Real.exp (u*Real.log i)-1)) - u*R)≤ x^3/(60*C)
theorem early_point (Q:Finset ℕ) (g:ℕ → ℝ) (R L x H h:ℝ)
    (hl : 0 < L) (hx : 0 < x) (hu:x≤1) (hr:(2-x/2)*L≤ R)
    (_hH : 0≤ H) (hh : 0≤ h) (hp:earlyLocal Q g R L x H h) :
    ∃ b,boundAt Q g R b ∧ H*b≤ h*(35/1000*x+245/1000*x^2):=by
  rcases hp with ⟨hs,hm,hv⟩ | ⟨C,u,hC,hum,hb,ht⟩
  · exact ⟨_,early_variance Q g R L x hl hx hu hr hm hv,early_poly hx hu hh hs⟩
  have hc : 0 < C:=by linarith
  refine ⟨2*(x^3/(60*C)),Or.inr ⟨u,hum,ht.trans ?_,mul_le_mul_of_nonneg_left ht (by norm_num)⟩,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith [pow_le_one₀ hx.le hu (n:=3)]
  · rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hb hx.le,
      show 0≤ h*x*C by positivity,show 0≤ h*x^2*C by positivity]
theorem early_loss (A:Finset ℕ) (Q:ℕ → Finset ℕ) (g R x:ℕ → ℝ) (L:ℝ)
    (hl : 0 < L) (hg:∀ p∈A,0≤ g p ∧ g p≤1)
    (hq:∀ p∈A,Q p ⊆ A)
    (hx:∀ p∈A,0 < x p ∧ x p≤1 ∧ (2-x p/2)*L≤ R p)
    (hm:(∑ p∈A,g p*x p)≤51/100)
    (hv:(∑ p∈A,g p*(x p)^2)≤26/100)
    (hp:∀ p∈A,earlyLocal (Q p) g (R p) L (x p)
      (∏ i∈Q p,(1-g i)) (∏ i∈A,(1-g i))) :
    ∃ b:ℕ → ℝ,(∀ p∈A,boundAt (Q p) g (R p) (b p)) ∧
      (∑ p∈A,g p * (∏ i∈Q p,(1-g i)) * b p)≤84/1000 * ∏ i∈A,(1-g i):=by
  let h:=∏ i∈A,(1-g i)
  have hh : 0≤ h:=prod_nonneg fun i hi => sub_nonneg.mpr (hg i hi).2
  have H (p:ℕ) (hpa:p∈A):=early_point (Q p) g (R p) L (x p) _ h hl
    (hx p hpa).1 (hx p hpa).2.1 (hx p hpa).2.2
    (prod_nonneg fun i hi => sub_nonneg.mpr (hg i (hq p hpa hi)).2) hh (hp p hpa)
  choose! b hb he using H
  refine ⟨b,hb,?_⟩
  calc
    _≤∑ p∈A,h*(35/1000*(g p*x p)+245/1000*(g p*x p^2)):=by
      apply sum_le_sum
      intro p hpa
      rw [mul_assoc]
      apply (mul_le_mul_of_nonneg_left (he p hpa) (hg p hpa).1).trans
      exact le_of_eq (by ring)
    _≤_:=by
      rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
      rw [mul_comm (84/1000:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) hh
end
end A192718.Split.Selberg
namespace A192718.Split.Selberg
open Finset Real
theorem early_small (Q:Finset ℕ) (g:ℕ → ℝ) (p:ℕ) (R L x H h C:ℝ)
    (hp : 1≤ p) (hl : 0 < L) (hx : 0 < x) (hc : 1≤ C)
    (hx':x * (8*Real.exp 1 + 15360*C)≤1)
    (hlog:Real.log p=x*L) (hr:(2-x/2)*L≤ R)
    (hg:∀ q∈Q,q.Prime ∧ q≤ p ∧ 0≤ g q ∧ g q≤2/q)
    (hb:H*x^2≤ C*h):earlyLocal Q g R L x H h:=by
  have hc' : 0 < C:=by linarith
  let u:=1/(x*L)
  have hu : 0 < u:=by unfold u; positivity
  refine Or.inr ⟨C,u,hc,hu.le,hb,?_⟩
  have hw:=weighted_primes_le p hp Q (fun i hi => ⟨(hg i hi).1,(hg i hi).2.1⟩)
  rw [hlog] at hw
  have hsum:(∑ i∈Q,g i * (Real.exp (u*Real.log i)-1))≤4*Real.exp 1:=by
    calc
      _≤∑ i∈Q,2*Real.exp 1*u*(Real.log i/i):=by
        apply sum_le_sum
        intro i hi
        obtain ⟨hpr,hle,hn,hu'⟩:=hg i hi
        have hne:(1:ℝ)≤ i:=by exact_mod_cast hpr.pos
        have h0:=Real.log_nonneg hne
        have hi':Real.log i≤ x*L:=hlog ▸ Real.log_le_log (by linarith) (Nat.cast_le.mpr hle)
        have h1:u*Real.log i≤1:=by
          unfold u
          rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
          exact hi'
        have h2:Real.exp (u*Real.log i)-1≤ Real.exp 1*(u*Real.log i):=by
          have h3:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(u*Real.log i)))
            (Real.exp_pos (u*Real.log i)).le
          rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h3
          linarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1)
            (mul_nonneg hu.le h0)]
        apply (mul_le_mul_of_nonneg_left h2 hn).trans
        apply (mul_le_mul_of_nonneg_right hu' (by positivity)).trans
        exact le_of_eq (by ring)
      _≤_:=by
        rw [← mul_sum]
        apply (mul_le_mul_of_nonneg_left hw (by positivity)).trans
        unfold u
        exact le_of_eq (by field_simp; ring)
  have h1:x * 15360 * C≤1:=by linarith [show 0≤ x*Real.exp 1 by positivity]
  have h2:x * (4*Real.exp 1)≤1/2:=by linarith [show 0≤ x*C by positivity]
  have hx1:x≤1:=by linarith [mul_le_mul_of_nonneg_left hc hx.le]
  have hr' : 4*Real.exp 1 - u*R≤-(1/x):=by
    unfold u
    field_simp
    linarith [mul_le_mul_of_nonneg_right h2 hl.le,mul_le_mul_of_nonneg_right hx1 hl.le]
  apply (Real.exp_le_exp.mpr ((sub_le_sub_right hsum (u*R)).trans hr')).trans
  have h3:Real.exp (-(1/x)/4)≤4*x:=by
    rw [neg_div,Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
    have h4:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp (1/x/4))
      (show 0≤4*x by positivity)
    have h5:(1/x/4 + 1)*(4*x)=1 + 4*x:=by field_simp
    linarith
  have h4:=pow_le_pow_left₀ (Real.exp_pos _).le h3 4
  rw [← Real.exp_nat_mul] at h4
  push_cast at h4
  rw [show (4:ℝ)*(-(1/x)/4) = -(1/x) by ring] at h4
  apply h4.trans
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right h1 (pow_nonneg hx.le 3)]
end A192718.Split.Selberg
end

-- LateLoss
section
namespace A192718.Split.Selberg.Late
open Finset Real
noncomputable section
def F (t:ℝ):=log (1+t) - log (1-t)
def L (t:ℝ):=-log (1+t) - log (1-t)
lemma support {x y:ℝ} (hx : 0 < x) (hxy:x≤ y) (hy:y < 1) :
    (L y - L x)/y≤ F y - F x:=by
  rw [div_le_iff₀ (by linarith : 0 < y)]
  have h₁ : 0 < 1-x:=by linarith
  have h₂ : 0 < 1-y:=by linarith
  have h₃ : 0 < 1+x:=by linarith
  have h₄ : 0 < 1+y:=by linarith
  have h:=log_le_sub_one_of_pos (div_pos h₁ h₂)
  have k:=log_le_sub_one_of_pos (div_pos h₃ h₄)
  rw [log_div h₁.ne' h₂.ne',le_sub_iff_add_le,le_div_iff₀ h₂] at h
  rw [log_div h₃.ne' h₄.ne',le_sub_iff_add_le,le_div_iff₀ h₄] at k
  unfold L F
  linarith
def cap (a k δ t:ℝ):=k*(L t - L a)+δ
private lemma abel (S:Finset ℕ) (g t:ℕ → ℝ) {a b k δ:ℝ}
    (ha : 0 < a) (hab:a≤ b) (hb:b < 1) (hk : 0≤ k) (hd : 0≤δ)
    (ht:∀ p∈S,0≤ g p ∧ a≤ t p ∧ t p≤ b)
    (hs:∀ u∈Set.Icc a b,(∑ p∈S with t p≤ u,g p)≤ cap a k δ u) :
    (∑ p∈S,g p / t p) + (cap a k δ b - ∑ p∈S,g p)/b ≤
      k * (F b - F a) + δ/a:=by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    have hb':=ha.trans_le hab
    by_cases hn:S.Nonempty
    · obtain ⟨p,hp,hm⟩:=S.exists_max_image t hn
      have hpa:=(ht p hp).2.1
      have hpb:=(ht p hp).2.2
      have hsub:=erase_subset p S
      have hr:=ih (S.erase p) (erase_ssubset hp) hpa (by linarith)
        (fun q hq => ⟨(ht q (hsub hq)).1,(ht q (hsub hq)).2.1,hm q (hsub hq)⟩)
        (by
          intro u hu
          apply le_trans _ (hs u ⟨hu.1,hu.2.trans hpb⟩)
          exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub)
            (fun q hq _ => (ht q (mem_filter.mp hq).1).1))
      have hw:=hs (t p) ⟨hpa,hpb⟩
      rw [filter_true_of_mem hm] at hw
      have he:=div_le_div_of_nonneg_left (sub_nonneg.mpr hw) (ha.trans_le hpa) hpb
      have hdif:(cap a k δ b - cap a k δ (t p))/b≤ k*(F b - F (t p)):=by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (support (ha.trans_le hpa) hpb hb) hk)
        unfold cap
        ring
      rw [← add_sum_erase S g hp] at he ⊢
      rw [← add_sum_erase S _ hp]
      simp only [sub_div,add_div] at he hdif hr ⊢
      linarith
    · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,sum_empty,zero_add,sub_zero]
      unfold cap
      rw [add_div,mul_div_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left (support ha hab hb) hk)
        (div_le_div_of_nonneg_left hd ha hab)
theorem weighted (S:Finset ℕ) (g t:ℕ → ℝ) {a b k δ:ℝ}
    (ha : 0 < a) (hab:a≤ b) (hb:b < 1) (hk : 0≤ k) (hd : 0≤δ)
    (ht:∀ p∈S,0≤ g p ∧ a≤ t p ∧ t p≤ b)
    (hs:∀ u∈Set.Icc a b,(∑ p∈S with t p≤ u,g p)≤ cap a k δ u) :
    (∑ p∈S,g p / t p)≤ k * (F b - F a) + δ/a:=by
  have hw:=hs b ⟨hab,le_rfl⟩
  rw [filter_true_of_mem (fun p h => (ht p h).2.2)] at hw
  exact le_trans (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hw) (ha.trans_le hab).le))
    (abel S g t ha hab hb hk hd ht hs)
def lo:ℝ:=5345/10000
def mid:ℝ:=59762/100000
def hi:ℝ:=86603/100000
lemma margin:F hi + F mid - 2*F lo≤1628/1000:=by
  have he:=Real.sum_le_exp_of_nonneg (by norm_num:(0:ℝ)≤1628/1000) 9
  norm_num [sum_range_succ,Nat.factorial] at he
  unfold F hi lo mid
  rw [← log_div (by norm_num) (by norm_num),← log_div (by norm_num) (by norm_num),
      ← log_div (by norm_num) (by norm_num),← log_mul (by norm_num) (by norm_num),
      show (2:ℝ)=((2:ℕ):ℝ) by norm_num,← log_pow,← log_div (by norm_num) (by norm_num)]
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  rw [show (1628:ℝ)/1000=407/250 by norm_num]
  refine le_trans ?_ he
  norm_num
def density (S:Finset ℕ) (g t:ℕ → ℝ) (a b k:ℝ):Prop :=
  (∀ p∈S,0≤ g p ∧ a≤ t p ∧ t p≤ b) ∧
  (∀ u∈Set.Icc a b,(∑ p∈S with t p≤ u,g p)≤ cap a k (1/20000) u)
theorem local_hazard (A Q:Finset ℕ) (g:ℕ → ℝ) (b t:ℝ) (ht : 0 < t)
    (hq:Q ⊆ A) (hg:∀ i∈A,g i < 1) (hb:b≤2501/10000)
    (hs:(∑ i∈A \ Q,g i / (1-g i))≤ log ((8662/10000)/t)) :
    hazard Q g b≤(1083/1000) * (∏ i∈A,(1-g i)) / t:=by
  have hp (i:ℕ) (hi:i∈A) : 0 < 1-g i:=sub_pos.mpr (hg i hi)
  have hw : 0 < ∏ i∈Q,(1-g i):=prod_pos (fun i h => hp i (hq h))
  have ha : 0 < ∏ i∈A,(1-g i):=prod_pos hp
  have hdiff : 0 < ∏ i∈A \ Q,(1-g i) :=
    prod_pos (fun i h => hp i (mem_sdiff.mp h).1)
  have hratio:(∏ i∈Q,(1-g i))≤((8662/10000)/t) * ∏ i∈A,(1-g i):=by
    rw [← div_le_iff₀ ha,← Real.log_le_log_iff (div_pos hw ha) (by positivity)]
    rw [Real.log_div hw.ne' ha.ne',← prod_sdiff hq,Real.log_mul hdiff.ne' hw.ne',
      show ∀ x y:ℝ,x - (y + x) = -y by intros; ring,Real.log_prod (fun i h => (hp i (mem_sdiff.mp h).1).ne'),
      ← sum_neg_distrib]
    apply le_trans _ hs
    apply sum_le_sum
    intro i hi
    have h:=hp i (mem_sdiff.mp hi).1
    have hn:=Real.log_le_sub_one_of_pos (inv_pos.mpr h)
    rw [Real.log_inv] at hn
    refine hn.trans (le_of_eq ?_)
    field_simp
    ring
  unfold hazard
  calc
    _≤(∏ i∈Q,(1-g i)) * (1+2501/10000):=by gcongr
    _≤(((8662/10000)/t) * ∏ i∈A,(1-g i)) * (1+2501/10000):=by gcongr
    _=(8662/10000*(1+2501/10000)) * (∏ i∈A,(1-g i)) / t:=by ring
    _≤_:=by gcongr; norm_num
theorem late_loss (P A U V:Finset ℕ) (Q:ℕ → Finset ℕ) (b g t:ℕ → ℝ)
    (hs:P \ A=U ∪ V) (hd:Disjoint U V)
    (hU:density U g t lo mid 1) (hV:density V g t mid hi (1/2))
    (hA : 0≤∏ i∈A,(1-g i))
    (hh:∀ p∈P \ A,hazard (Q p) g (b p) ≤
      (1083/1000) * (∏ i∈A,(1-g i)) / t p) :
    (∑ p∈P \ A,g p * hazard (Q p) g (b p))≤882/1000 * ∏ i∈A,(1-g i):=by
  have hu:=weighted U g t (by unfold lo; norm_num) (by unfold lo mid; norm_num)
    (by unfold mid; norm_num) (by norm_num) (by norm_num) hU.1 hU.2
  have hv:=weighted V g t (by unfold mid; norm_num) (by unfold mid hi; norm_num)
    (by unfold hi; norm_num) (by norm_num) (by norm_num) hV.1 hV.2
  have hm:=margin
  have hsum:(∑ p∈P \ A,g p / t p) * (1083/1000)≤882/1000:=by
    rw [hs,sum_union hd]
    unfold lo mid at hu hv hm
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum hA)
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro p hp
  have hgp : 0≤ g p:=by
    rw [hs,mem_union] at hp
    exact hp.elim (fun h => (hU.1 p h).1) (fun h => (hV.1 p h).1)
  apply le_trans (mul_le_mul_of_nonneg_left (hh p hp) hgp)
  exact le_of_eq (by ring)
end
end A192718.Split.Selberg.Late
end

-- Harmonic
section
namespace A192718.Split.Selberg
open Finset Real Filter
noncomputable section
private lemma factorial_value (n:ℕ) :
    (∑ p∈Nat.primesLE n,((n.factorial.factorization p:ℕ):ℝ) * log p) =
    log n.factorial:=by
  have hs:n.factorial.primeFactors=Nat.primesLE n:=by
    ext p
    rw [Nat.mem_primeFactors,Nat.mem_primesLE]
    constructor
    · rintro ⟨hp,hd,_⟩
      exact ⟨hp.dvd_factorial.mp hd,hp⟩
    · rintro ⟨hle,hp⟩
      exact ⟨hp,hp.dvd_factorial.mpr hle,n.factorial_ne_zero⟩
  have hx:=Nat.prod_primeFactors_pow_factorization n.factorial_ne_zero
  rw [hs] at hx
  have he:(∏ p∈Nat.primesLE n,(p:ℝ)^n.factorial.factorization p)=n.factorial:=by
    exact_mod_cast hx.symm
  have hp (p:ℕ) (h:p∈Nat.primesLE n) : 0 < (p:ℝ):=by
    exact_mod_cast (Nat.prime_of_mem_primesLE h).pos
  apply_fun Real.log at he
  rw [Real.log_prod (fun p h => pow_ne_zero _ (hp p h).ne')] at he
  simpa only [Real.log_pow] using he
private lemma factorial_error (p n:ℕ) (hp:p.Prime) :
    (n.factorial.factorization p:ℝ) * log p ≤
    (n:ℝ) * (log p / p + 4 * (p:ℝ)^(-(3/2:ℝ))):=by
  have h2:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
  have hp':(0:ℝ) < p:=by linarith
  have hlog : 0≤ log p:=log_nonneg (by linarith)
  have hlog':=Real.log_le_rpow_div hp'.le (show (0:ℝ) < 1/2 by norm_num)
  have h:(n.factorial.factorization p:ℝ) * ((p:ℝ)-1)≤ n:=by
    rw [← Nat.cast_one,← Nat.cast_sub hp.one_le,← Nat.cast_mul]
    exact Nat.cast_le.mpr ((Nat.mul_le_mul_right _ (Nat.factorization_factorial_le_div_pred hp n)).trans
      (Nat.div_mul_le_self _ _))
  have hx:log p / ((p:ℝ)-1)≤ log p / p + 4 * (p:ℝ)^(-(3/2:ℝ)):=by
    rw [← sub_le_iff_le_add']
    calc
      _=log p / ((p:ℝ)*(p-1)):=by
        have:(0:ℝ) < p-1:=by linarith
        field_simp
        ring
      _≤(2*(p:ℝ)^(1/2:ℝ)) / ((p:ℝ)*(p/2)):=by
        apply div_le_div₀ (by positivity) (by linarith) (by positivity)
        gcongr; linarith
      _ = _:=by
        rw [show -(3/2:ℝ)=1/2 - (2:ℕ) by norm_num,
          Real.rpow_sub hp',Real.rpow_natCast]
        ring
  apply le_trans _ (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
  rw [← mul_div_assoc,le_div_iff₀ (by linarith:(0:ℝ)<p-1)]
  nlinarith [mul_le_mul_of_nonneg_right h hlog]
theorem mertens_weighted :
    ∃ C:ℝ,∀ n:ℕ,1≤ n →
      |(∑ p∈Nat.primesLE n,log p / p) - log n|≤ C:=by
  let f:ℕ → ℝ:=fun p => 4 * (p:ℝ)^(-(3/2:ℝ))
  have hf:Summable f:=(Real.summable_nat_rpow.mpr (by norm_num :
    -(3/2:ℝ) < -1)).mul_left 4
  refine ⟨max (1+∑' i,f i) (log 4),fun n hn => ?_⟩
  have hn':(1:ℝ)≤ n:=by exact_mod_cast hn
  have hn0:(0:ℝ) < n:=by linarith
  rw [abs_le]
  constructor
  · have hs:=Stirling.le_log_factorial_stirling (show n≠0 by omega)
    have hl:=log_nonneg hn'
    have hl' : 0≤ log (2 * Real.pi):=log_nonneg (by linarith [Real.pi_gt_three])
    have hu:=sum_le_sum (s:=Nat.primesLE n)
      (fun p h => factorial_error p n (Nat.prime_of_mem_primesLE h))
    rw [factorial_value,← mul_sum,sum_add_distrib] at hu
    have he:(∑ p∈Nat.primesLE n,f p)≤∑' i,f i :=
      hf.sum_le_tsum _ (fun p _ => by unfold f; positivity)
    apply le_trans (neg_le_neg (le_max_left _ _))
    apply le_of_mul_le_mul_left _ hn0
    unfold f at *
    nlinarith [mul_le_mul_of_nonneg_left he hn0.le]
  · have hu:log n.factorial≤ n * log n:=by
      have hf':(0:ℝ) < n.factorial:=by exact_mod_cast n.factorial_pos
      simpa only [Real.log_pow] using
        Real.log_le_log hf' (show (n.factorial:ℝ)≤(n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
    have hv:=Chebyshev.theta_le_log4_mul_x hn0.le
    rw [Chebyshev.theta_eq_sum_primesLE_log] at hv
    have ha (p:ℕ) (hp:p∈Nat.primesLE n) :
        (n:ℝ) * (log p / p)≤(n.factorial.factorization p:ℝ) * log p + log p:=by
      have hpr:=Nat.prime_of_mem_primesLE hp
      have hp0:=hpr.pos
      have h1:n / p≤ n.factorial.factorization p:=by
        rw [Nat.factorization_factorial hpr (show Nat.log p n < Nat.log p n + 2 by omega)]
        simpa only [pow_one] using single_le_sum (f:=fun i => n / p^i)
          (fun i _ => Nat.zero_le _) (mem_Ico.mpr (show 1≤1 ∧ 1 < Nat.log p n + 2 by omega))
      have h2:(n:ℝ)≤((n.factorial.factorization p:ℝ)+1)*p:=by
        exact_mod_cast (show n≤(n.factorial.factorization p+1)*p from by
          rw [add_mul,one_mul]
          have:=Nat.mul_le_mul_right p h1
          have:=Nat.div_add_mod n p
          rw [mul_comm p] at this
          have:=Nat.mod_lt n hp0
          omega)
      have hl : 0≤ log p:=log_nonneg (by exact_mod_cast hp0)
      rw [← mul_div_assoc,div_le_iff₀ (by positivity:(0:ℝ) < p)]
      nlinarith [mul_le_mul_of_nonneg_right h2 hl]
    have hh:=sum_le_sum ha
    rw [← mul_sum,sum_add_distrib,factorial_value] at hh
    apply le_trans _ (le_max_right _ _)
    apply le_of_mul_le_mul_left _ hn0
    nlinarith
def primeError (n:ℕ):=(∑ p∈Nat.primesLE n,log p / p) - log n
def primeRemainder (n:ℕ):=(∑ p∈Nat.primesLE n,1 / (p:ℝ)) - log (log n)
private lemma log_step {x y:ℝ} (hx : 0 < x) (hy:x≤ y) (hd:y-x≤1) :
    (y-x)/y≤ log y - log x ∧ log y - log x≤(y-x)/y + (1/x - 1/y):=by
  have hy':=hx.trans_le hy
  constructor
  · have ht:=Real.log_le_sub_one_of_pos (div_pos hx hy')
    rw [Real.log_div hx.ne' hy'.ne'] at ht
    rw [sub_div,div_self hy'.ne']
    linarith
  · have ht:=Real.log_le_sub_one_of_pos (div_pos hy' hx)
    rw [Real.log_div hy'.ne' hx.ne'] at ht
    have h : 0≤1/x - 1/y:=sub_nonneg.mpr (one_div_le_one_div_of_le hx hy)
    calc
      _≤ y/x-1:=ht
      _=(y-x)/y + (y-x)*(1/x - 1/y):=by field_simp; ring
      _≤_:=by nlinarith
private lemma prime_step (n:ℕ) (hn : 2≤ n) (C:ℝ) (hc : |primeError n|≤ C) :
    primeRemainder (n+1) - (primeError (n+1)-C)/log (n+1:ℕ) ≤
      primeRemainder n - (primeError n-C)/log n ∧
    primeRemainder n - (primeError n+C+1)/log n ≤
      primeRemainder (n+1) - (primeError (n+1)+C+1)/log (n+1:ℕ):=by
  have h1:(1:ℝ) < n:=by exact_mod_cast (show 1 < n by omega)
  have h0:(0:ℝ) < n:=by linarith
  have hx:=log_pos h1
  have hy:=log_le_log h0 (show (n:ℝ)≤(n+1:ℕ) by simp)
  have hy':=hx.trans_le hy
  have hdiff:log (n+1:ℕ) - log n≤1:=by
    have h:=Real.log_le_sub_one_of_pos (show (0:ℝ) < (n+1:ℕ) / (n:ℝ) by positivity)
    rw [Real.log_div (by positivity) h0.ne'] at h
    apply h.trans
    rw [sub_le_iff_le_add,div_le_iff₀ h0]
    push_cast
    linarith
  have h:=log_step hx hy hdiff
  have he:primeRemainder (n+1) - primeRemainder n =
      (primeError (n+1) - primeError n)/log (n+1:ℕ) +
      (log (n+1:ℕ)-log n)/log (n+1:ℕ) - (log (log (n+1:ℕ))-log (log n)):=by
    unfold primeRemainder primeError
    rw [Nat.primesLE_succ]
    split
    · have hne:n+1 ∉ Nat.primesLE n:=by simp [Nat.mem_primesLE]
      rw [sum_insert hne,sum_insert hne,← add_div]
      field_simp
      ring
    · ring
  have hh:=sub_nonneg.mpr (one_div_le_one_div_of_le hx hy)
  simp only [div_eq_mul_inv] at he h hh ⊢
  rw [abs_le] at hc
  constructor
  · linarith only [he,h.1,mul_nonneg (sub_nonneg.mpr hc.2) hh]
  · linarith only [he,h.2,mul_nonneg (neg_le_iff_add_nonneg.mp hc.1) hh]
theorem mertens_interval :
    ∃ K:ℝ,∀ m n:ℕ,2≤ m → m≤ n →
      |primeRemainder n - primeRemainder m|≤ K / log m:=by
  obtain ⟨C,hC⟩:=mertens_weighted
  have hc (n:ℕ) (hn : 2≤ n) : |primeError n|≤ C:=hC n (by omega)
  refine ⟨2*C+1,fun m n hm hmn => ?_⟩
  have hcomp :
      primeRemainder n - (primeError n-C)/log n ≤
        primeRemainder m - (primeError m-C)/log m ∧
      primeRemainder m - (primeError m+C+1)/log m ≤
        primeRemainder n - (primeError n+C+1)/log n:=by
    induction n,hmn using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ n hmn ih =>
      have hn:=hm.trans hmn
      have h:=prime_step n hn C (hc n hn)
      exact ⟨h.1.trans ih.1,ih.2.trans h.2⟩
  have hx:=log_pos (show (1:ℝ) < m by exact_mod_cast (show 1 < m by omega))
  have hy:=log_pos (show (1:ℝ) < n by exact_mod_cast (show 1 < n by omega))
  have h1:=abs_le.mp (hc m hm)
  have h2:=abs_le.mp (hc n (hm.trans hmn))
  rw [abs_le]
  constructor
  · have ha : 0≤(primeError n+C+1)/log n:=div_nonneg (by linarith) hy.le
    have hb:(primeError m+C+1)/log m≤(2*C+1)/log m :=
      div_le_div_of_nonneg_right (by linarith) hx.le
    linarith
  · have ha:(primeError n-C)/log n≤0:=div_nonpos_of_nonpos_of_nonneg (by linarith) hy.le
    have hb : -(primeError m-C)/log m≤(2*C+1)/log m :=
      div_le_div_of_nonneg_right (by linarith) hx.le
    rw [neg_div] at hb
    linarith
end
end A192718.Split.Selberg
end

-- PowerInterval
section
namespace A192718.Split.Selberg
open Finset Filter Real
open scoped Topology
private lemma scaled_log {a:ℝ} (ha : 0 < a) :
    Tendsto (fun x:ℝ => log (⌊x^a⌋₊:ℝ) / log x) atTop (𝓝 a):=by
  have ht:=tendsto_rpow_atTop ha
  have hu:Tendsto (fun x:ℝ => log ((⌊x^a⌋₊:ℝ) / x^a)) atTop (𝓝 0):=by
    simpa only [log_one,Function.comp_def] using
      ((tendsto_nat_floor_div_atTop.comp ht).log (one_ne_zero:(1:ℝ)≠0))
  have hv:=(hu.div_atTop tendsto_log_atTop).add_const a
  rw [zero_add] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop 1,ht.eventually (eventually_ge_atTop 1)] with x hx hy
  have hx0:=zero_lt_one.trans hx
  have hf : 0 < ⌊x^a⌋₊:=Nat.floor_pos.mpr hy
  rw [log_div (by positivity) (by positivity),log_rpow hx0,sub_div,mul_div_cancel_right₀ _ (log_pos hx).ne']
  ring
theorem power_interval {a b:ℝ} (ha : 0 < a) (hab:a≤ b) :
    Tendsto (fun x:ℝ => (∑ p∈Nat.primesLE ⌊x^b⌋₊,1/(p:ℝ)) -
      (∑ p∈Nat.primesLE ⌊x^a⌋₊,1/(p:ℝ))) atTop (𝓝 (log b - log a)):=by
  have hb:=ha.trans_le hab
  have hm:Tendsto (fun x:ℝ => ⌊x^a⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop ha)
  have hl:Tendsto (fun x:ℝ => log (⌊x^a⌋₊:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  obtain ⟨K,hK⟩:=mertens_interval
  have he:Tendsto (fun x:ℝ => primeRemainder ⌊x^b⌋₊ - primeRemainder ⌊x^a⌋₊)
      atTop (𝓝 0):=by
    refine squeeze_zero_norm' (a:=fun x:ℝ => K / log (⌊x^a⌋₊:ℝ)) ?_
      (tendsto_const_nhds.div_atTop hl)
    filter_upwards [hm.eventually (eventually_ge_atTop 2),eventually_ge_atTop 1] with x hx hx1
    rw [Real.norm_eq_abs]
    exact hK _ _ hx (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 hab))
  have hv:=he.add (((scaled_log hb).log hb.ne').sub ((scaled_log ha).log ha.ne'))
  rw [zero_add] at hv
  apply hv.congr'
  filter_upwards [hm.eventually (eventually_ge_atTop 2),eventually_gt_atTop 1] with x hx hx1
  have h' : 2≤⌊x^b⌋₊:=hx.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1.le hab))
  have h1 : 1 < (⌊x^a⌋₊:ℝ):=by exact_mod_cast (show 1 < ⌊x^a⌋₊ from hx)
  have h2 : 1 < (⌊x^b⌋₊:ℝ):=by exact_mod_cast (show 1 < ⌊x^b⌋₊ from h')
  rw [log_div (log_pos h2).ne' (log_pos hx1).ne',log_div (log_pos h1).ne' (log_pos hx1).ne']
  unfold primeRemainder
  ring
end A192718.Split.Selberg
end

-- APWindow
section
namespace A192718.Split.AP
open Finset Filter ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
def dyadic (k:ℕ):=(range (2^(k+1))).filter
    fun p => p.Prime ∧ p%16=1 ∧ 2^k≤ p
private def term (n:ℕ):ℝ :=
  (if n.Prime then residueClass (1:ZMod 16) n else 0) / n
private lemma pos (n:ℕ) : 0≤ term n:=by
  unfold term
  exact div_nonneg (by split; exact residueClass_nonneg _ _; exact le_rfl) (by positivity)
private lemma block (s:Finset ℕ) (k:ℕ) :
    ∑ n∈s with Nat.log 2 n=k,term n ≤
    (dyadic k).card * (((k:ℝ)+1) * Real.log 2 / 2^k):=by
  have hlog : 0 < Real.log 2:=Real.log_pos (by norm_num)
  have h:∀ n∈s.filter (fun n => Nat.log 2 n=k),
      term n≤ if n∈dyadic k then (((k:ℝ)+1) * Real.log 2 / 2^k) else 0:=by
    intro n hn
    have he:=(mem_filter.mp hn).2
    by_cases hp:n.Prime
    · have hlo : 2^k≤ n:=he ▸ Nat.pow_log_le_self 2 hp.ne_zero
      have hhi:n < 2^(k+1):=by rw [← he]; exact Nat.lt_pow_succ_log_self (by decide) _
      by_cases ha:n%16=1
      · have hh:n∈dyadic k:=mem_filter.mpr ⟨mem_range.mpr hhi,hp,ha,hlo⟩
        rw [if_pos hh,term,if_pos hp]
        apply div_le_div₀ (by positivity) _ (by positivity) (by exact_mod_cast hlo)
        apply (residueClass_le _ n).trans
        rw [vonMangoldt_apply_prime hp]
        have hu:(n:ℝ)≤2^(k+1):=by exact_mod_cast hhi.le
        simpa [Real.log_pow] using Real.log_le_log (by exact_mod_cast hp.pos:(0:ℝ)<n) hu
      have hn':(n:ZMod 16)≠1:=by
        rw [ne_eq,← Nat.cast_one,ZMod.natCast_eq_natCast_iff']
        exact ha
      simp [term,hp,residueClass,Set.indicator,hn']
      split <;> positivity
    · rw [term,if_neg hp,zero_div]
      split <;> positivity
  apply (sum_le_sum h).trans
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (fun n hn => (mem_filter.mp hn).2))) (by positivity)
theorem frequent_dyadic (a:ℝ) (ha:a < 1) :
    ∃ᶠ k:ℕ in atTop,((2:ℝ)^k)^a < (dyadic k).card:=by
  by_contra he
  rw [not_frequently] at he
  let r:=(2:ℝ)^a / 2
  have hr : 0 < r:=by unfold r; positivity
  have hr':r < 1:=by
    unfold r
    rw [div_lt_one (by norm_num)]
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num:(1:ℝ)<2) ha
  have hs:Summable (fun k:ℕ => ((k:ℝ)+1)*r^k*Real.log 2):=by
    have hh:=summable_pow_mul_geometric_of_norm_lt_one 1 (r:=r) (by rwa [Real.norm_of_nonneg hr.le])
    have ht:=summable_geometric_of_lt_one hr.le hr'
    simpa only [pow_one,add_mul,one_mul] using (hh.add ht).mul_right (Real.log 2)
  let g:=fun k:ℕ => (dyadic k).card * (((k:ℝ)+1) * Real.log 2 / 2^k)
  have hlog : 0 < Real.log 2:=Real.log_pos (by norm_num)
  have hg:∀ k,0≤ g k:=by intro k; unfold g; positivity
  have hg':Summable g:=by
    apply Summable.of_norm_bounded_eventually_nat hs
    filter_upwards [he] with k hk
    rw [Real.norm_of_nonneg (hg k)]
    apply le_trans (mul_le_mul_of_nonneg_right (le_of_not_gt hk) (by positivity))
    unfold r
    rw [div_pow,← Real.rpow_natCast_mul (by norm_num:(0:ℝ)≤2),mul_comm (k:ℝ) a,
        Real.rpow_mul_natCast (by norm_num:(0:ℝ)≤2)]
    exact le_of_eq (by ring)
  apply not_summable_residueClass_prime_div (isUnit_one:IsUnit (1:ZMod 16))
  change Summable term
  apply summable_of_sum_le (c:=∑' k,g k) pos
  intro s
  rw [← sum_fiberwise_of_maps_to (s:=s) (g:=Nat.log 2) (t:=s.image (Nat.log 2))
    (fun n hn => mem_image_of_mem _ hn) term]
  exact (sum_le_sum (fun k _ => block s k)).trans (hg'.sum_le_tsum _ (fun k _ => hg k))
def window (x:ℝ) (Z:ℕ):Finset ℕ :=
  (Icc ⌈(Z:ℝ)^x⌉₊ ⌊2*(Z:ℝ)^x⌋₊).filter fun p => p.Prime ∧ p%16=1
lemma mem_window {x:ℝ} {Z p:ℕ} :
    p∈window x Z ↔ p.Prime ∧ p%16=1 ∧ (Z:ℝ)^x≤ p ∧ (p:ℝ)≤2*(Z:ℝ)^x:=by
  simp only [window,mem_filter,mem_Icc,Nat.ceil_le,Nat.le_floor_iff (by positivity :
    0≤2*(Z:ℝ)^x)]
  tauto
lemma slack {a b:ℝ} (hab:a < b) :
    ∀ᶠ Z:ℕ in atTop,2*(Z:ℝ)^a≤(Z:ℝ)^b:=by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2),
    eventually_ge_atTop 1] with Z h hz
  change 2≤(Z:ℝ)^(b-a) at h
  rw [Real.rpow_sub (by exact_mod_cast hz : 0 < (Z:ℝ))] at h
  exact (le_div_iff₀ (by positivity)).mp h
private def sample (x:ℝ) (k:ℕ):=⌈((2:ℝ)^k)^x⁻¹⌉₊
private theorem sample_bounds {x:ℝ} (hx : 0 < x) (hx':x≤1) (k:ℕ) :
    (2:ℝ)^k≤(sample x k:ℝ)^x ∧ (sample x k:ℝ)^x≤2^k + 1:=by
  have he:=Real.rpow_inv_rpow (by positivity:(0:ℝ)≤2^k) hx.ne'
  constructor
  · exact he.ge.trans (Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hx.le)
  · apply (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.ceil_lt_add_one (by positivity :
      (0:ℝ)≤((2:ℝ)^k)^x⁻¹)).le hx.le).trans
    simpa only [Real.one_rpow,he] using
      Real.rpow_add_le_add_rpow (by positivity:(0:ℝ)≤((2:ℝ)^k)^x⁻¹)
        (by norm_num:(0:ℝ)≤1) hx.le hx'
private theorem sample_sub {x:ℝ} (hx : 0 < x) (hx':x≤1) {k:ℕ} (hk : 4≤ k) :
    dyadic k ⊆ window x (sample x k):=by
  intro p hp
  obtain ⟨h,pr,hm,hl⟩:=mem_filter.mp hp
  have hlt : 2^k < p:=by
    refine lt_of_le_of_ne hl ?_
    rintro rfl
    have hd : 16 ∣ 2^k:=pow_dvd_pow 2 hk
    rw [Nat.mod_eq_zero_of_dvd hd] at hm
    contradiction
  have hu:(p:ℝ)≤2^k*2:=by
    rw [← pow_succ]
    exact_mod_cast (mem_range.mp h).le
  obtain ⟨h1,h2⟩:=sample_bounds hx hx' k
  exact mem_window.mpr ⟨pr,hm,h2.trans (by exact_mod_cast hlt),hu.trans (by linarith)⟩
theorem frequent_survivors {x:ℝ} (hx : 0 < x) (hx':x≤1) {η δ:ℝ}
    (he : 0 < η) (hd : δ < x) :
    ∃ᶠ Z:ℕ in atTop,∀ E:Finset ℕ,(E.card:ℝ)≤(Z:ℝ)^δ →
      (Z:ℝ)^(x-η)≤((window x Z \ E).card:ℝ):=by
  obtain ⟨b,hb,hb'⟩:=exists_between (max_lt (max_lt (sub_lt_self x he) hd) hx)
  obtain ⟨h0,hb0⟩:=max_lt_iff.mp hb
  obtain ⟨h1,h2⟩:=max_lt_iff.mp h0
  obtain ⟨a,ha,ha'⟩:=exists_between ((div_lt_one hx).mpr hb')
  have ht:Tendsto (fun k:ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hs:Tendsto (sample x) atTop atTop:=by
    apply tendsto_atTop_mono (f:=fun k:ℕ => (2:ℕ)^k) _ ht
    intro k
    have h:(2:ℝ)^k≤(sample x k:ℝ):=by
      have h:(2:ℝ)^k≤((2:ℝ)^k)^x⁻¹:=Real.self_le_rpow_of_one_le
        (one_le_pow₀ (by norm_num)) ((one_le_inv₀ hx).mpr hx')
      exact h.trans (Nat.le_ceil _)
    exact_mod_cast h
  rw [frequently_atTop]
  intro N
  obtain ⟨k,hk,hN,h4,hbnd,hlo,hhi⟩:=((frequent_dyadic a ha').and_eventually
    ((hs.eventually (eventually_ge_atTop N)).and ((eventually_ge_atTop 4).and
      ((ht.eventually (slack ha)).and ((hs.eventually (slack h1)).and
        (hs.eventually (slack h2))))))).exists
  refine ⟨sample x k,hN,?_⟩
  simp only [Nat.cast_pow,Nat.cast_ofNat] at hbnd
  have hle:(sample x k:ℝ)^b≤(window x (sample x k)).card:=by
    apply le_trans _ (Nat.cast_le.mpr (card_le_card (sample_sub hx hx' h4)))
    apply le_trans _ (hbnd.trans hk.le)
    have hpos:=div_pos hb0 hx
    have h1:(1:ℝ)≤((2:ℝ)^k)^(b/x):=Real.one_le_rpow (one_le_pow₀ (by norm_num)) hpos.le
    calc
      _=((sample x k:ℝ)^x)^(b/x):=by
        rw [← Real.rpow_mul (by positivity),show x * (b/x)=b by field_simp]
      _≤((2:ℝ)^k + 1)^(b/x) :=
        Real.rpow_le_rpow (by positivity) (sample_bounds hx hx' k).2 hpos.le
      _≤((2:ℝ)^k)^(b/x) + (1:ℝ)^(b/x) :=
        Real.rpow_add_le_add_rpow (by positivity) (by norm_num) hpos.le (ha.trans ha').le
      _≤_:=by rw [Real.one_rpow]; linarith
  intro E hE
  have hcard:((window x (sample x k)).card:ℝ) ≤
      ((window x (sample x k) \ E).card:ℝ) + (E.card:ℝ):=by
    exact_mod_cast (card_le_card_sdiff_add_card (s:=window x (sample x k)) (t:=E))
  linarith only [hcard,hE,hle,hlo,hhi]
end
end A192718.Split.AP
end

-- Frequent
section
namespace A192718
open Filter
noncomputable section
def FrequentDilation (N:ℕ → ℕ) (ones:Bool):Prop :=
  ∀ ρ:ℝ,4/5 < ρ → ρ < 81/100 → ∀ δ ε:ℝ,0 < δ → 0 < ε →
    ∃ᶠ Z:ℕ in atTop,countExponent N Z < ρ-δ →
    ∃ X:ℕ,Z≤ X ∧
      let v:=Real.log X / Real.log Z
      v≤2*ρ+ε ∧
      if ones then
        ∃ h:ℝ,v≤4*h-1+2*(ρ-1/2)+ε ∧ v/2+h-ε≤ countExponent N X * v
      else
        1+(ρ-1/2)-ε≤ countExponent N X * v
def FrequentRows (N:ℕ → ℕ) (ones:Bool):Prop :=
  ∀ ρ:ℝ,4/5 < ρ → ρ < 81/100 → ∀ δ η:ℝ,0 < δ → 0 < η →
    ∃ᶠ Z:ℕ in atTop,(N Z:ℝ) < (Z:ℝ)^(ρ-δ) →
    ∃ B:ℕ,∃ U:ℝ,
      let x:=ρ - 1/2
      let P:=(Z:ℝ)^x
      let W:=Real.sqrt (B*U)
      let X:=Z * B^2
      1≤ B ∧ (B:ℝ)≤(Z:ℝ)^(x+η) ∧ (Z:ℝ)^(1-x-η)≤ U ∧
      if ones then
        ∃ h:ℝ,(B:ℝ)≤(Z:ℝ)^(2*h-1+x+η) ∧
          P*(Z:ℝ)^(h-η)*W/Real.sqrt (P/B)≤(N X:ℝ)
      else
        (Z:ℝ)^(x-η)≤ B ∧ P*W^2*(Z:ℝ)^(-η)≤(N X:ℝ)
theorem FrequentRows.dilation {N:ℕ → ℕ} {ones:Bool} (hrow:FrequentRows N ones) :
    FrequentDilation N ones:=by
  intro ρ hr hr' δ ε hd he
  let η:=ε/8
  let x:=ρ-1/2
  have hp : 0 < η:=by unfold η; positivity
  apply ((hrow ρ hr hr' δ η hd hp).and_eventually (eventually_ge_atTop 2)).mono
  rintro Z ⟨hZ,hz⟩
  intro hs
  have hz1:(1:ℝ) < Z:=by exact_mod_cast (show 1 < Z by omega)
  have hz0:(0:ℝ) < Z:=by linarith
  have hl:=Real.log_pos hz1
  have low:(N Z:ℝ) < (Z:ℝ)^(ρ-δ):=by
    by_cases hn:N Z=0
    · rw [hn,Nat.cast_zero]
      positivity
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_rpow hz0]
    exact (div_lt_iff₀ hl).mp hs
  obtain ⟨B,U,hb,hbu,hu,hc⟩:=hZ low
  have hb0:(0:ℝ) < B:=by exact_mod_cast (show 0 < B by omega)
  have hu0 : 0 < U:=lt_of_lt_of_le (Real.rpow_pos_of_pos hz0 _) hu
  let X:=Z*B^2
  have hxz:Z≤ X:=Nat.le_mul_of_pos_right Z (by positivity)
  have hx1:(1:ℝ) < X:=by exact_mod_cast (show 1 < X by omega)
  have hxl:=Real.log_pos hx1
  have hx:Real.log X=Real.log Z + 2 * Real.log B:=by
    unfold X
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    norm_num
  have hlu:=Real.log_le_log (Real.rpow_pos_of_pos hz0 _) hu
  have hlb:=Real.log_le_log hb0 hbu
  rw [Real.log_rpow hz0] at hlu hlb
  change (1-x-η)*Real.log Z≤ Real.log U at hlu
  change Real.log B≤(x+η)*Real.log Z at hlb
  have hη : η*Real.log Z = ε*Real.log Z / 8:=by unfold η; ring
  have hε:=mul_pos he hl
  have heq:countExponent N X * (Real.log X / Real.log Z)=Real.log (N X) / Real.log Z:=by
    rw [countExponent]
    field_simp
  refine ⟨X,hxz,?_,?_⟩
  · rw [div_le_iff₀ hl]
    unfold x at hlb
    linarith
  cases ones
  · simp only [Bool.false_eq_true,if_false] at hc ⊢
    obtain ⟨hbl,hc⟩:=hc
    have hlb':=Real.log_le_log (Real.rpow_pos_of_pos hz0 _) hbl
    rw [Real.log_rpow hz0] at hlb'
    have h:=Real.log_le_log (by positivity) hc
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hz0,Real.log_pow,Real.log_sqrt (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_rpow hz0] at h
    norm_num only [Nat.cast_ofNat] at h
    rw [heq,le_div_iff₀ hl]
    unfold x at hlu
    unfold X at *
    linarith
  · simp only [if_true] at hc ⊢
    obtain ⟨r,hbl,hc⟩:=hc
    have hlb':=Real.log_le_log hb0 hbl
    rw [Real.log_rpow hz0] at hlb'
    have h:=Real.log_le_log (by positivity) hc
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_rpow hz0,Real.log_rpow hz0,
      Real.log_sqrt (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (by positivity),Real.log_div (by positivity) (by positivity),
      Real.log_rpow hz0] at h
    refine ⟨r,?_,?_⟩
    · rw [div_le_iff₀ hl]
      linarith
    rw [heq,le_div_iff₀ hl]
    field_simp
    unfold x at hlu
    unfold X at *
    linarith
theorem sparse_limsup (a b:ℕ → ℕ) (ha:Monotone a) (hb:Monotone b)
    (hs:∀ n,a n + b n=n)
    (hzero:FrequentDilation a false) (hone:FrequentDilation b true) :
    (1+Real.sqrt 5)/4≤ limsup (countExponent (fun n => min (a n) (b n))) atTop:=by
  let m:=fun n => min (a n) (b n)
  let E:=countExponent m
  let u:=limsup E atTop
  let l:=max (4/5) u
  have hupper:=exp_upper (m:=m) (by intro n; unfold m; have:=hs n; omega)
  have hl : 4/5≤ l:=le_max_left _ _
  have hu:u≤ l:=le_max_right _ _
  have hg : 1/2+1/(4*l)≤ l:=by
    by_contra! h
    obtain ⟨ρ,q,δ,ε,hr,hr1,hd,hlr,hq,hq1,he,hgap⟩:=parameters hl le_rfl h
    have hsmall:=eventually_lt_of_limsup_lt (hu.trans_lt (lt_min hq hlr)) hupper
    have ht:=tie_exponent hs q hq1
    obtain ⟨k,hk⟩:=eventually_atTop.mp (hsmall.and ht)
    have hnt (n:ℕ) (hn:k≤ n):a n≠b n:=by
      obtain ⟨h1,h2⟩:=hk n hn
      exact fun e => (h2 e).not_ge (lt_min_iff.mp h1).1.le
    have hq0 : 4/5≤ q:=by linarith
    rcases le_total (a k) (b k) with hle|hle
    · obtain ⟨z,hkz,hz0⟩:=frequently_atTop.mp (hzero ρ hr hr1 δ ε hd he) k
      have hle':=no_cross ha hb hs hle hkz hnt
      have hz:=(lt_min_iff.mp (hk z hkz).1).2
      change Real.log ((min (a z) (b z):ℕ):ℝ) / Real.log z < ρ-δ at hz
      rw [min_eq_left hle'] at hz
      exact lower_at_later (ones:=false) ha hb hs hq0 hq1 he hgap hle'
        (fun n hn => hnt n (hkz.trans hn))
        (fun n hn => (lt_min_iff.mp (hk n (hkz.trans hn)).1).1) (hz0 hz)
    · obtain ⟨z,hkz,hz1⟩:=frequently_atTop.mp (hone ρ hr hr1 δ ε hd he) k
      have hs' (n:ℕ):b n + a n=n:=by rw [add_comm,hs]
      have hle':=no_cross hb ha hs' hle hkz (fun n hn => (hnt n hn).symm)
      have hz:=(lt_min_iff.mp (hk z hkz).1).2
      change Real.log ((min (a z) (b z):ℕ):ℝ) / Real.log z < ρ-δ at hz
      rw [min_eq_right hle'] at hz
      apply lower_at_later (ones:=true) hb ha hs' hq0 hq1 he hgap hle'
        (fun n hn => (hnt n (hkz.trans hn)).symm) _ (hz1 hz)
      intro n hn
      simpa only [countExponent,m,E,min_comm (b n)] using
        (lt_min_iff.mp (hk n (hkz.trans hn)).1).1
  have hl0 : 0 < l:=by linarith
  have hmul:=(div_le_iff₀ (show 0 < 4*l by positivity)).mp
    (show 1/(4*l)≤ l-1/2 by linarith)
  have hsq : 5≤(4*l-1)^2:=by nlinarith
  have hru:Real.sqrt 5≤4*l-1:=Real.sqrt_le_iff.mpr ⟨by linarith,hsq⟩
  have hl4 : 4/5 < l:=by by_contra! hn; nlinarith [mul_nonneg (sub_nonneg.mpr hn) hl0.le]
  have hl':l=u:=max_eq_right (le_of_not_gt fun h => hl4.ne (max_eq_left h.le).symm)
  change (1+Real.sqrt 5)/4≤ u
  linarith
theorem sparse_both (a b:ℕ → ℕ) (ha:Monotone a) (hb:Monotone b)
    (hs:∀ n,a n+b n=n)
    (hzero:FrequentDilation a false) (hone:FrequentDilation b true)
    {α:ℝ} (hα : 0 < α) (hα' : α < (1+Real.sqrt 5)/4) :
    ∃ᶠ X:ℕ in atTop,(X:ℝ)^α < a X ∧ (X:ℝ)^α < b X:=by
  let m:=fun n => min (a n) (b n)
  have h:=hα'.trans_le (sparse_limsup a b ha hb hs hzero hone)
  have hfreq:=frequently_lt_of_lt_limsup (exp_lower m).isCoboundedUnder_flip h
  apply (hfreq.and_eventually (eventually_ge_atTop 2)).mono
  rintro n ⟨hn,hn2⟩
  have hn1:(1:ℝ) < n:=by exact_mod_cast (by omega : 1 < n)
  have hn0:(0:ℝ) < n:=by linarith
  have hpos:=Real.log_pos hn1
  have hsmall:=(lt_div_iff₀ hpos).mp hn
  have hp : 0 < m n:=by
    by_contra! hm
    rw [show m n=0 by omega,Nat.cast_zero,Real.log_zero] at hsmall
    exact (mul_pos hα hpos).not_ge hsmall.le
  have hc:(n:ℝ)^α < (m n:ℝ):=by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity),Real.log_rpow hn0]
    exact hsmall
  simpa only [m,Nat.cast_min,lt_min_iff] using hc
open Finset Split
def FrequentScale (f:PowerSeries (ZMod 2)) (b:Bool)
    (test:ℕ → ℕ → ℕ → ℕ × ℕ → Prop):Prop :=
  ∀ ρ:ℝ,4/5 < ρ → ρ < 81/100 → ∀ δ η:ℝ,0 < δ → 0 < η →
    ∃ᶠ Z:ℕ in atTop,(parityCount f b Z:ℝ) < (Z:ℝ)^(ρ-δ) →
    ∃ (B:ℕ) (U:ℝ) (L:ℕ) (S:Finset (ℕ × ℕ)),
      let x:=ρ - 1/2
      let P:=(Z:ℝ)^x
      let W:=Real.sqrt (B*U)
      (∃ j:ℕ,B=2^j) ∧ B≤ Z ∧ (B:ℝ)≤(Z:ℝ)^(x+η) ∧
      (Z:ℝ)^(1-x-η)≤ U ∧
      (∀ p∈S,test B L Z p) ∧
      if b then
        4*(L:ℝ)≤(Z:ℝ)^η * Real.sqrt (P/B) ∧
        ∃ h:ℝ,(B:ℝ)≤(Z:ℝ)^(2*h-1+x+η) ∧
          P*(Z:ℝ)^(h-η)*W≤(S.card:ℝ)
      else
        4*(L:ℝ)≤(Z:ℝ)^η ∧
        (Z:ℝ)^(x-η)≤ B ∧ P*W^2*(Z:ℝ)^(-η)≤(S.card:ℝ)
def FrequentPairScale (f:PowerSeries (ZMod 2)) (b:Bool):Prop :=
  FrequentScale f b fun B L Z p => ∃ m < Z*B^2,bit7 f m=b ∧ PairWitness B L p m
theorem FrequentPairScale.propagation {f:PowerSeries (ZMod 2)} {b:Bool} (h:FrequentPairScale f b) :
    FrequentRows (parityCount f b) b:=by
  intro ρ hr hr' δ ε hd he
  let η:=ε/3
  have hη : 0 < η:=by unfold η; positivity
  have heη : η≤ε:=by unfold η; linarith
  apply ((h ρ hr hr' δ η hd hη).and_eventually
    ((small_divisors hη).and (eventually_ge_atTop 2))).mono
  rintro Z ⟨hw,hdiv,hz⟩
  intro hlow
  obtain ⟨D,hD,hdiv⟩:=hdiv
  obtain ⟨B,U,L,S,hB,hbz,hbu,hu,hs,hc⟩:=hw hlow
  have hb : 0 < B:=by obtain ⟨j,hj⟩:=hB; rw [hj]; positivity
  have hz1:(1:ℝ)≤ Z:=by exact_mod_cast (show 1≤ Z by omega)
  have hz0:(0:ℝ) < Z:=by linarith
  have hbound:=count_pairs hB (hdiv B hbz) f b S hs
  have hl:(S.card:ℝ)≤(parityCount f b (Z*B^2):ℝ) * ((D:ℝ) * (4*(L:ℝ))):=by
    exact_mod_cast hbound
  have hp (r:ℝ):(Z:ℝ)^(r-ε)*(Z:ℝ)^η*(Z:ℝ)^η=(Z:ℝ)^(r-η):=by
    rw [← Real.rpow_add hz0,← Real.rpow_add hz0]
    congr 1
    unfold η
    ring
  have hw0:(Z:ℝ)^(-ε)*(Z:ℝ)^η*(Z:ℝ)^η=(Z:ℝ)^(-η):=by simpa using hp 0
  refine ⟨B,U,hb,?_,?_,?_⟩
  · exact hbu.trans (Real.rpow_le_rpow_of_exponent_le hz1 (by linarith))
  · exact (Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)).trans hu
  cases b
  · simp only [Bool.false_eq_true,if_false] at hc ⊢
    obtain ⟨hL,hbl,hc⟩:=hc
    have hh:=(hc.trans hl).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hD hL (by positivity) (by positivity)) (by positivity))
    refine ⟨(Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)).trans hbl,?_⟩
    apply le_of_mul_le_mul_right _ (show 0 < (Z:ℝ)^η*(Z:ℝ)^η by positivity)
    rw [← hw0] at hh
    exact le_trans (by ring_nf; exact le_rfl) hh
  · simp only [if_true] at hc ⊢
    obtain ⟨hL,r,hbl,hc⟩:=hc
    have hh:=(hc.trans hl).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hD hL (by positivity) (by positivity)) (by positivity))
    refine ⟨r,hbl.trans (Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)),?_⟩
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < (Z:ℝ)^η*(Z:ℝ)^η by positivity)
    rw [← hp r] at hh
    convert hh using 1 <;> ring
theorem frequentPairScale_of_sieve (f:PowerSeries (ZMod 2)) (hf:Sigma*f=1) (b:Bool)
    (h:FrequentScale f b (discrepancy b)):FrequentPairScale f b:=by
  intro ρ hρ hu δ η hd he
  apply (h ρ hρ hu δ η hd he).mono
  intro Z hw hz
  obtain ⟨B,U,L,S,hB,hbz,hbu,hu',hs,hc⟩:=hw hz
  refine ⟨B,U,L,S,hB,hbz,hbu,hu',?_,hc⟩
  obtain ⟨j,rfl⟩:=hB
  rintro ⟨d,ℓ⟩ hp
  obtain ⟨hb,hl,ho,hd',hx,hL,hrd,hns,hcop,hm⟩:=hs (d,ℓ) hp
  have hj : 0 < j:=Nat.pos_of_ne_zero (by rintro rfl; simp at hb)
  exact column_witness f hf b j ℓ d L Z hj hl ho hd' hx hL hrd hns hcop hm
end
end A192718
end

-- SparseTransfer
section
namespace A192718.Split
open Finset Filter
noncomputable section
def FrequentBaselineSieve:Prop :=
  ∀ ρ:ℝ,4/5 < ρ → ρ < 81/100 → ∀ ε:ℝ,0 < ε →
    ∃ᶠ Z:ℕ in atTop,
      ∃ (B U L:ℕ) (S:Finset (ℕ × ℕ)),
        let x:=ρ - 1/2
        (∃ j:ℕ,B=2^j) ∧ (B:ℝ)≤(Z:ℝ)^x ∧ (Z:ℝ)^(x-ε)≤ B ∧
        (U:ℝ)≤(Z:ℝ)^(1-x) ∧ (Z:ℝ)^(1-x-ε)≤ U ∧
        4*(L:ℝ)≤(Z:ℝ)^ε ∧ (∀ p∈S,baselinePair false false B L Z U p) ∧
        3*(Z:ℝ)^(1+x-ε)≤(S.card:ℝ)
theorem FrequentBaselineSieve.scale (h:FrequentBaselineSieve) (f:PowerSeries (ZMod 2)) (hf:Sigma*f=1) :
    FrequentScale f false (discrepancy false):=by
  intro ρ hr hr' δ η hd he
  let ε:=min δ (min η (1/100)) / 2
  have hε : 0 < ε:=by unfold ε; positivity
  have hδ : 2*ε≤δ:=by unfold ε; linarith [min_le_left δ (min η (1/100))]
  have hη : ε≤η:=by
    unfold ε
    linarith [min_le_right δ (min η (1/100)),min_le_left η (1/100)]
  have hsmall : 2*ε≤1/100:=by
    unfold ε
    linarith [min_le_right δ (min η (1/100)),min_le_right η (1/100)]
  apply ((h ρ hr hr' ε hε).and_eventually ((baseline_divisors hε).and (eventually_ge_atTop 1))).mono
  rintro Z ⟨hs,hdiv,hz⟩
  intro hlow
  obtain ⟨D,hD,hdiv⟩:=hdiv
  obtain ⟨B,U,L,S,hB,hbu,hbl,huu,hul,hL,hS,hcard⟩:=hs
  let x:=ρ - 1/2
  have hz1:(1:ℝ)≤ Z:=by exact_mod_cast hz
  have hz0:(0:ℝ) < Z:=by linarith
  have hzpow (a:ℝ) (ha:a≤1):(Z:ℝ)^a≤ Z :=
    (Real.rpow_le_rpow_of_exponent_le hz1 ha).trans_eq (Real.rpow_one _)
  have hb:B≤ Z:=by exact_mod_cast hbu.trans (hzpow _ (by linarith))
  have hu:U≤ Z:=by exact_mod_cast huu.trans (hzpow _ (by linarith))
  obtain ⟨T,_,ht,hT⟩:=baseline_transfer f hf false false B L Z U D hu hdiv S hS
  refine ⟨B,(U:ℝ),L,T,hB,hb,hbu.trans (Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)),
    (Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)).trans hul,hT,?_⟩
  simp only [Bool.false_eq_true,if_false]
  refine ⟨hL.trans (Real.rpow_le_rpow_of_exponent_le hz1 hη),
    (Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)).trans hbl,?_⟩
  have hprod:(B:ℝ)*U≤ Z:=by
    refine (mul_le_mul hbu huu (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hz0,show ρ-1/2+(1-(ρ-1/2))=1 by ring,Real.rpow_one]
  have hw:((B*U).sqrt:ℝ)≤(Z:ℝ)^(1/2:ℝ):=by
    rw [← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    have hsq:=Nat.sqrt_le' (B*U)
    exact le_trans (by exact_mod_cast hsq:((B*U).sqrt:ℝ)^2≤(B:ℝ)*U) hprod
  have hc:(parityCount f false Z:ℝ)+(U:ℝ)≤2*(Z:ℝ)^(ρ-2*ε):=by
    rw [two_mul]
    exact add_le_add (hlow.le.trans (Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)))
      (huu.trans (Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)))
  have hloss:((parityCount f false Z:ℝ)+(U:ℝ))*D*(B*U).sqrt≤2*(Z:ℝ)^(1+x-ε):=by
    refine (mul_le_mul (mul_le_mul hc hD (by positivity) (by positivity)) hw
      (by positivity) (by positivity)).trans_eq ?_
    rw [mul_assoc (2:ℝ),← Real.rpow_add hz0,mul_assoc (2:ℝ),← Real.rpow_add hz0]
    congr 2
    unfold x
    ring
  have ht':(S.card:ℝ)≤ T.card + ((parityCount f false Z:ℝ)+(U:ℝ))*D*(B*U).sqrt:=by
    exact_mod_cast ht
  rw [Real.sq_sqrt (by positivity)]
  have htarget:(Z:ℝ)^x * ((B:ℝ)*U) * (Z:ℝ)^(-η)≤(Z:ℝ)^(1+x-ε):=by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod
      (show 0≤(Z:ℝ)^x by positivity)) (by positivity : 0≤(Z:ℝ)^(-η))).trans ?_
    rw [← Real.rpow_add_one hz0.ne',← Real.rpow_add hz0]
    exact Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
  exact htarget.trans (by unfold x at *; linarith)
def FrequentQuadraticSieve:Prop :=
  ∀ ρ:ℝ,4/5 < ρ → ρ < 81/100 → ∀ δ η:ℝ,0 < δ → 0 < η →
    ∃ᶠ Z:ℕ in atTop,∃ (R:Finset ℕ) (K n D:ℕ) (C U:ℕ → ℕ),
      U K≤ Z ∧
      (∀ d≤16*Z,d.divisors.card≤ D) ∧
      (∀ ℓ∈R,ℓ.Prime ∧ ℓ%8=1 ∧ ℓ*U K≤ Z ∧ certifiedInputs ℓ (U 0) (C 0)) ∧
      ((Z:ℝ)^(ρ-δ) + U K)*D + (K:ℝ)*n*C K < (R.card:ℝ)*C K ∧
      ∀ i∈range K,∃ (B L M E:ℕ) (h:ℝ),
        let x:=ρ - 1/2
        let P:=(Z:ℝ)^x
        let V:=U (i+1)
        1 < B ∧ (∃ j:ℕ,B=2^j) ∧ B≤ Z ∧ B*V≤16*Z ∧ U i≤ V ∧
        (B:ℝ)≤(Z:ℝ)^(x+η) ∧ (Z:ℝ)^(1-x-η)≤ V ∧
        4*(L:ℝ)≤(Z:ℝ)^η * Real.sqrt (P/B) ∧
        (B:ℝ)≤(Z:ℝ)^(2*h-1+x+η) ∧
        P*(Z:ℝ)^(h-η)*Real.sqrt (B*(V:ℝ))≤(n:ℝ)*((C i-E:ℕ)*M:ℕ) ∧
        ∀ ℓ∈R,ℓ*V≤ Z ∧ 4*(B*ℓ)≤(B*L)^2 ∧
          sievedShifts B (U i) V ℓ M (C (i+1)) D E
theorem FrequentQuadraticSieve.scale (h:FrequentQuadraticSieve) (f:PowerSeries (ZMod 2)) (hf:Sigma*f=1) :
    FrequentScale f true (discrepancy true):=by
  intro ρ hr hr' δ η hd he
  apply (h ρ hr hr' δ η hd he).mono
  intro Z hs hlow
  obtain ⟨R,K,n,D,C,U,hu,hD,hR,hsize,hsc⟩:=hs
  let H:=R.filter fun ℓ => C K≤(inputs ℓ (U K)).card
  have hb:H.card*C K≤(parityCount f true Z + U K)*D:=by
    apply large_rows f hf _ _ _ _ _ hu (fun d _ => hD d)
    intro ℓ hℓ
    obtain ⟨hl,ho,hz,_⟩:=hR ℓ hℓ
    exact ⟨hl,ho,hz⟩
  have he':H.card + K*n < R.card:=by
    have he'':(parityCount f true Z + U K)*D + K*n*C K < R.card*C K:=by
      have hc:((parityCount f true Z:ℝ)+U K)*D + (K:ℝ)*n*C K < (R.card:ℝ)*C K :=
        lt_of_le_of_lt (add_le_add_left
          (mul_le_mul_of_nonneg_right (add_le_add_left hlow.le _) (by positivity)) _) hsize
      exact_mod_cast hc
    apply Nat.lt_of_mul_lt_mul_right
    rw [add_mul]
    exact lt_of_le_of_lt (Nat.add_le_add_right hb _) he''
  obtain ⟨i,hi,G,hG,hgn,hcross⟩:=row_choice R (fun ℓ i => (inputs ℓ (U i)).card) C K n
    (fun ℓ hℓ => (hR ℓ hℓ).2.2.2.bound (hR ℓ hℓ).1 (hR ℓ hℓ).2.1) he'
  obtain ⟨B,L,M,E,h',hb,hpow,hbz,hbu,hu',hbx,hux,hL,hB,hcard,hsieve⟩:=hsc i hi
  have hrow (ℓ:ℕ) (hℓ : ℓ∈G) :
      ∃ F:Finset ℕ,(C i-E)*M≤ F.card ∧ ∀ d∈F,discrepancy true B L Z (d,ℓ):=by
    obtain ⟨hl,ho,_⟩:=hR ℓ (hG hℓ)
    obtain ⟨hz,hl',hsv⟩:=hsieve ℓ (hG hℓ)
    obtain ⟨ha,hc⟩:=hcross ℓ hℓ
    exact selected_row hl ho hb hu' hz hl' (fun d hd => hD d (hd.trans hbu)) ha hc hsv
  choose! F hF using hrow
  obtain ⟨S,hn,hS⟩:=rectangle G F ((C i-E)*M) (fun ℓ hℓ => (hF ℓ hℓ).1)
  refine ⟨B,(U (i+1):ℝ),L,S,hpow,hbz,hbx,hux,?_,?_⟩
  · rintro ⟨d,ℓ⟩ hp
    obtain ⟨hℓ,hd'⟩:=hS (d,ℓ) hp
    exact (hF ℓ hℓ).2 d hd'
  simp only [if_true]
  refine ⟨hL,h',hB,hcard.trans ?_⟩
  exact_mod_cast (Nat.mul_le_mul_right _ hgn).trans hn
def FrequentLinearSieve:Prop :=
  ∀ ρ:ℝ,4/5 < ρ → ρ < 81/100 → ∀ ε:ℝ,0 < ε →
    ∃ᶠ Z:ℕ in atTop,∃ (B U L M:ℕ) (R:Finset ℕ),
      let x:=ρ - 1/2
      (∃ j:ℕ,B=2^j) ∧ (B:ℝ)≤(Z:ℝ)^x ∧ (Z:ℝ)^(x-ε)≤ B ∧
      (U:ℝ)≤(Z:ℝ)^(1-x) ∧ (Z:ℝ)^(1-x-ε)≤ U ∧ 4*(L:ℝ)≤(Z:ℝ)^ε ∧
      8 ∣ B ∧ 64*B≤(B*U).sqrt ∧ 256≤ M ∧
      (∀ ℓ∈R,ℓ.Prime ∧ ℓ%16=1 ∧ ℓ*U≤ Z ∧ 4*(B*ℓ)≤(B*L)^2 ∧
        linearSupply B ℓ U M) ∧
      768*(Z:ℝ)^(1+x-ε)≤(R.card:ℝ)*((B*U).sqrt*(M:ℝ))
theorem FrequentLinearSieve.baseline (h:FrequentLinearSieve):FrequentBaselineSieve:=by
  intro ρ hρ hu ε he
  apply (h ρ hρ hu ε he).mono
  intro Z hw
  obtain ⟨B,U,L,M,R,hB,hbu,hbl,huu,hul,hL,hb,hW,hm,hr,hc⟩:=hw
  obtain ⟨S,hS,hS'⟩:=linearSupply.aggregate hB hb hW hm R hr
  refine ⟨B,U,L,S,hB,hbu,hbl,huu,hul,hL,hS',?_⟩
  have hx:(R.card:ℝ)*((B*U).sqrt*(M:ℝ))≤256*(S.card:ℝ):=by exact_mod_cast hS
  linarith
namespace Selberg
def FrequentLinearCostSieve:Prop :=
  ∀ ρ:ℝ,4/5 < ρ → ρ < 81/100 → ∀ ε:ℝ,0 < ε →
    ∃ᶠ Z:ℕ in atTop,∃ (B U L M:ℕ) (R:Finset ℕ),
      let x:=ρ - 1/2
      (∃ j:ℕ,B=2^j) ∧ (B:ℝ)≤(Z:ℝ)^x ∧ (Z:ℝ)^(x-ε)≤ B ∧
      (U:ℝ)≤(Z:ℝ)^(1-x) ∧ (Z:ℝ)^(1-x-ε)≤ U ∧ 4*(L:ℝ)≤(Z:ℝ)^ε ∧
      8 ∣ B ∧ 64*B≤(B*U).sqrt ∧ 256≤ M ∧
      (∀ ℓ∈R,ℓ.Prime ∧ ℓ%16=1 ∧ ℓ*U≤ Z ∧ 4*(B*ℓ)≤(B*L)^2 ∧
        LinearCost B ℓ U M) ∧
      768*(Z:ℝ)^(1+x-ε)≤(R.card:ℝ)*((B*U).sqrt*(M:ℝ))
theorem FrequentLinearCostSieve.linear (h:FrequentLinearCostSieve):FrequentLinearSieve:=by
  intro ρ hρ hu ε he
  apply (h ρ hρ hu ε he).mono
  intro Z hz
  obtain ⟨B,U,L,M,R,hB,hbu,hbl,huu,hul,hL,hb,hW,hm,hr,hc⟩:=hz
  refine ⟨B,U,L,M,R,hB,hbu,hbl,huu,hul,hL,hb,hW,hm,?_,hc⟩
  intro ℓ hℓ
  obtain ⟨hp,ho,hz',hl,hc'⟩:=hr ℓ hℓ
  exact ⟨hp,ho,hz',hl,hc'.supply hB⟩
def FrequentQuadraticCostSieve:Prop :=
  ∀ ρ:ℝ,4/5 < ρ → ρ < 81/100 → ∀ δ η:ℝ,0 < δ → 0 < η →
    ∃ᶠ Z:ℕ in atTop,∃ (R:Finset ℕ) (K n D:ℕ) (C U:ℕ → ℕ),
      U K≤ Z ∧
      (∀ d≤16*Z,d.divisors.card≤ D) ∧
      (∀ ℓ∈R,ℓ.Prime ∧ ℓ%8=1 ∧ ℓ*U K≤ Z ∧ certifiedInputs ℓ (U 0) (C 0)) ∧
      ((Z:ℝ)^(ρ-δ) + U K)*D + (K:ℝ)*n*C K < (R.card:ℝ)*C K ∧
      ∀ i∈range K,∃ (B L M E:ℕ) (h:ℝ),
        let x:=ρ - 1/2
        let P:=(Z:ℝ)^x
        let V:=U (i+1)
        1 < B ∧ (∃ j:ℕ,B=2^j) ∧ B≤ Z ∧ B*V≤16*Z ∧ U i≤ V ∧
        (B:ℝ)≤(Z:ℝ)^(x+η) ∧ (Z:ℝ)^(1-x-η)≤ V ∧
        4*(L:ℝ)≤(Z:ℝ)^η * Real.sqrt (P/B) ∧
        (B:ℝ)≤(Z:ℝ)^(2*h-1+x+η) ∧
        P*(Z:ℝ)^(h-η)*Real.sqrt (B*(V:ℝ))≤(n:ℝ)*((C i-E:ℕ)*M:ℕ) ∧
        ∀ ℓ∈R,ℓ*V≤ Z ∧ 4*(B*ℓ)≤(B*L)^2 ∧
          localShifts B (U i) V ℓ M (C (i+1)) D E
theorem FrequentQuadraticCostSieve.quadratic (h:FrequentQuadraticCostSieve):FrequentQuadraticSieve:=by
  intro ρ hr hu δ η hd he
  apply (h ρ hr hu δ η hd he).mono
  intro Z hz
  obtain ⟨R,K,n,D,C,U,h1,h2,h3,h4,h5⟩:=hz
  refine ⟨R,K,n,D,C,U,h1,h2,h3,h4,?_⟩
  intro i hi
  obtain ⟨B,L,M,E,h',hb,hpow,hbz,hbu,hu',hbx,hux,hL,hB,hcard,hsieve⟩:=h5 i hi
  refine ⟨B,L,M,E,h',hb,hpow,hbz,hbu,hu',hbx,hux,hL,hB,hcard,?_⟩
  intro ℓ hℓ
  obtain ⟨hz',hl,h8,hu4,X,hX,hq⟩:=hsieve ℓ hℓ
  exact ⟨hz',hl,quad_shifts h8 hu4 ⟨X,hX,fun t ht he => (hq t ht he).bound h8⟩⟩
def FrequentLinearPrimeEstimate:Prop :=
  ∀ x:ℝ,30/100 < x → x < 31/100 → ∀ η:ℝ,0 < η → η≤1/10000 →
    ∃ᶠ Z:ℕ in atTop,∃ R:Finset ℕ,(Z:ℝ)^(x-η)≤ R.card ∧
      ∀ ℓ∈R,ℓ.Prime ∧ ℓ%16=1 ∧ (Z:ℝ)^x≤ℓ ∧ (ℓ:ℝ)≤2*(Z:ℝ)^x ∧
        LinearPrimeRow Z ℓ η
theorem FrequentLinearPrimeEstimate.linearCost (h:FrequentLinearPrimeEstimate):FrequentLinearCostSieve:=by
  intro ρ hr hu ε he
  let x:=ρ-1/2
  have hx : 30/100 < x:=by unfold x; linarith
  have hx':x < 31/100:=by unfold x; linarith
  let η:=min (ε/16) (1/10000)
  have hη : 0 < η:=by unfold η; positivity
  have hη' : η≤1/10000:=min_le_right _ _
  have heη : 16*η≤ε:=by linarith [show η≤ε/16 from min_le_left _ _]
  have hc : 0 < linConstant:=(budget (1/1000) (by norm_num)).choose_spec.1
  apply ((h x hx hx' η hη hη').and_eventually (eventRoom hη hη' hc)).mono
  rintro Z ⟨hrows,room⟩
  have hz : 0 < (Z:ℝ):=by linarith [room.big]
  obtain ⟨R,hrc,hR⟩:=hrows
  obtain ⟨B,hpow,hb,hrange,hbl,hbu⟩:=room.dyadic x hx
  let U:=⌊(Z:ℝ)^(1-x-η)⌋₊
  let n:=⌊(Z:ℝ)^(1/2-3*η)⌋₊
  let M:=⌊(Z:ℝ)^(1/2-7*η)⌋₊
  have hul:(Z:ℝ)^(1-x-2*η)≤ U:=by
    rw [show 1-x-2*η=1-x-η-η by ring]
    exact (room.rounded _ (by linarith)).1
  have huu:(U:ℝ)≤(Z:ℝ)^(1-x-η):=Nat.floor_le (by positivity)
  have hnl:(Z:ℝ)^(1/2-4*η)≤ n:=by
    rw [show 1/2-4*η=1/2-3*η-η by ring]
    exact (room.rounded _ (by linarith)).1
  have hnu:(n:ℝ)≤(Z:ℝ)^(1/2-3*η):=Nat.floor_le (by positivity)
  have hml:(Z:ℝ)^(1/2-8*η)≤ M:=by
    rw [show 1/2-8*η=1/2-7*η-η by ring]
    exact (room.rounded _ (by linarith)).1
  have hmu:(M:ℝ)≤(Z:ℝ)^(1/2-7*η):=Nat.floor_le (by positivity)
  have hn : 0 < n:=by exact_mod_cast (Real.rpow_pos_of_pos hz _).trans_le hnl
  have hM : 256≤ M:=by
    exact_mod_cast (room.const (K:=256) (by norm_num) (by linarith)).trans hml
  have hW:(Z:ℝ)^(1/2-2*η)≤(B*U).sqrt:=by
    have hlow : 4*((Z:ℝ)^(1/2-2*η))^2≤(B:ℝ)*U:=by
      refine le_trans ?_ (mul_le_mul hbl hul (by positivity) (by positivity))
      rw [sq,← Real.rpow_add hz,← Real.rpow_add hz]
      exact room.reserve (by linarith) (by linarith)
    have hhigh:(B:ℝ)*U < (((B*U).sqrt:ℝ)+1)^2:=by
      rw [sq]
      exact_mod_cast Nat.lt_succ_sqrt (B*U)
    have h1:=room.const (a:=1/2-2*η) (K:=1) (by norm_num) (by linarith)
    nlinarith [show (0:ℝ)≤(B*U).sqrt by positivity]
  have hB : 64*B≤(B*U).sqrt:=by
    exact_mod_cast (mul_le_mul_of_nonneg_left hbu (by norm_num:(0:ℝ)≤64)).trans
      ((room.reserve (by linarith) (by linarith)).trans hW)
  have hN : 128*n≤(B*U).sqrt:=by
    exact_mod_cast (mul_le_mul_of_nonneg_left hnu (by norm_num:(0:ℝ)≤128)).trans
      ((room.reserve (by linarith) (by linarith)).trans hW)
  have hp:∃ j:ℕ,B=2^j:=by
    obtain ⟨j,hj⟩:=hpow
    exact ⟨2*j,by rw [hj,pow_mul]; rfl⟩
  refine ⟨B,U,8,M,R,hp,hbu,?_,?_,?_,?_,hb,hB,hM,?_,?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_le room.big (show x-ε≤ x-η by linarith)).trans hbl
  · exact huu.trans (Real.rpow_le_rpow_of_exponent_le room.big (show 1-x-η≤1-x by linarith))
  · exact (Real.rpow_le_rpow_of_exponent_le room.big (show 1-x-ε≤1-x-2*η by linarith)).trans hul
  · exact room.const (by norm_num) (by linarith)
  · intro ℓ hℓ
    obtain ⟨hprime,hclass,_,hℓu,hloc⟩:=hR ℓ hℓ
    refine ⟨hprime,hclass,?_,?_,row_cost room hx hx' hpow hbu hℓu hloc hn hN hnl
      (hnu.trans (Real.rpow_le_rpow_of_exponent_le room.big (by linarith))) hmu⟩
    · have h1:=mul_le_mul hℓu huu (by positivity) (by positivity)
      rw [mul_assoc,← Real.rpow_add hz] at h1
      have hh:=h1.trans (room.reserve (b:=1) (by linarith) (by linarith))
      rw [Real.rpow_one] at hh
      exact_mod_cast hh
    · have h2 : ℓ≤8*B:=by exact_mod_cast (show (ℓ:ℝ)≤8*B by linarith)
      nlinarith [Nat.mul_le_mul_left B h2]
  · refine le_trans ?_ (mul_le_mul hrc (mul_le_mul hW hml (by positivity) (by positivity))
      (by positivity) (by positivity))
    rw [← Real.rpow_add hz,← Real.rpow_add hz]
    exact room.reserve (by linarith) (by unfold x at *; linarith)
def FrequentScalarRows:Prop :=
  ∀ x:ℝ,30/100 < x → x < 31/100 → ∀ η:ℝ,0 < η → η≤1/10000 →
    ∃ᶠ Z:ℕ in atTop,∃ R:Finset ℕ,(Z:ℝ)^(x-η)≤ R.card ∧
      ∀ ℓ∈R,ℓ.Prime ∧ ℓ%16=1 ∧ (Z:ℝ)^x≤ℓ ∧ (ℓ:ℝ)≤2*(Z:ℝ)^x ∧
        ScalarRow Z ℓ
theorem FrequentScalarRows.linearCost (h:FrequentScalarRows):FrequentLinearCostSieve:=by
  apply FrequentLinearPrimeEstimate.linearCost
  intro x hx hx' η he he'
  apply ((h x hx hx' η he he').and_eventually ((eventual_product he).and (eventually_ge_atTop 1))).mono
  rintro Z ⟨hrows,hprod,hz⟩
  obtain ⟨R,hr,hR⟩:=hrows
  refine ⟨R,hr,?_⟩
  intro ℓ hℓ
  obtain ⟨hp,h16,hlo,hhi,z,Y,P,A,Q,b,hz',hY,hyu,hpr,hP,hq,ht,ha,hq',hs,hl⟩:=hR ℓ hℓ
  refine ⟨hp,h16,hlo,hhi,z,Y,P,A,Q,b,hz',hY,hyu,hpr,hP,hq,ht,ha,hq',?_,hs,hl⟩
  apply hprod
  intro p hap
  obtain ⟨hprime,hne,hpy⟩:=hpr p (ha hap)
  have hp2:=hprime.two_le
  have hyz:Y≤ Z:=hyu.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hz:(1:ℝ)≤ Z) (show (45:ℝ)/100≤1 by norm_num))
  exact ⟨hprime,by omega,by exact_mod_cast hpy.trans hyz,
    div_le_div_of_nonneg_right (by norm_num) (by positivity)⟩
namespace Ladder
def FrequentRowEstimate:Prop :=
  ∀ x:ℝ,3/10 < x → x < 31/100 → ∀ s:ℝ,0 < s → s < 1/100000 →
    let K:=⌈(x-3/10)/s⌉₊
    ∃ᶠ Z:ℕ in atTop,∃ R:Finset ℕ,p Z (x-s)≤ R.card ∧
      ∀ ℓ∈R,ℓ.Prime ∧ ℓ%8=1 ∧ p Z x≤ℓ ∧ (ℓ:ℝ)≤2*p Z x ∧
        ∀ i∈range K,let u:=grade x s K i;
          ∃ X:Finset ℕ,X.card≤⌊p Z (796/1000-x)⌋₊ ∧
            ∀ t∈Ioc 0 (U Z x s i),t ∉ X →
              localQuadratic (B Z x s u) (U Z x s (i+1)) ℓ t ⌊p Z (u+5*s)⌋₊
set_option maxHeartbeats 1200000 in
theorem FrequentRowEstimate.quadraticCost (H:FrequentRowEstimate):FrequentQuadraticCostSieve:=by
  intro ρ hr hr' δ η hd he
  let x:=ρ - 1/2
  have hx : 3/10 < x:=by unfold x; linarith
  have hx':x < 31/100:=by unfold x; linarith
  let s:=min (δ/60) (min (η/30) (1/200000))
  have hs : 0 < s:=by unfold s; positivity
  have ht:s < 1/100000:=by
    have h1:s≤1/200000:=(min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hd' : 50*s≤δ:=by linarith [show s≤δ/60 from min_le_left _ _]
  have he' : 20*s≤η:=by
    linarith [show s≤η/30 from (min_le_right _ _).trans (min_le_left _ _)]
  let K:=⌈(x-3/10)/s⌉₊
  let u:=grade x s K
  have hp:=(tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  apply ((H x hx hx' s hs ht).and_eventually ((Big.eventual hs ht).and ((divisor_eventual hs).and ((hp.eventually (eventually_ge_atTop (K:ℝ))).and (hp.eventually (eventually_ge_atTop ((4:ℝ)^K))))))).mono
  rintro Z ⟨hrow,h,hdiv,hk,hk4⟩
  change (K:ℝ)≤ p Z s at hk
  change (4:ℝ)^K≤ p Z s at hk4
  obtain ⟨R,hR,hrows⟩:=hrow
  obtain ⟨hg0,hgK,hg⟩:=grid hx hs
  change u 0 = _ at hg0
  change u K = _ at hgK
  let C:=fun i => ⌊p Z (u i)⌋₊
  have huK:=cutoff_bounds h hx' hk4 (le_refl K)
  have hu:(U Z x s K:ℝ)≤ p Z (1-x):=huK.2.1.trans (h.mono (by linarith))
  refine ⟨R,K,⌊p Z (x-6*s)⌋₊,⌊p Z (2*s)⌋₊,C,U Z x s,?_,hdiv,?_,?_,?_⟩
  · exact_mod_cast hu.trans ((h.mono (b:=1) (by linarith)).trans h.one.le)
  · intro ℓ hl
    obtain ⟨hpr,h8,hll,hlu,_⟩:=hrows ℓ hl
    refine ⟨hpr,h8,huK.2.2 ℓ hlu,certify h hx hx' hll hlu
      (cutoff_bounds h hx' hk4 (Nat.zero_le K)).1 ?_⟩
    unfold C
    rw [hg0]
    exact h.upper _
  · unfold C
    rw [hgK]
    have hd0:=discard_bound h hx hd' hk hR hu
    rw [show x+1/2-δ = ρ-δ by unfold x; ring] at hd0
    exact hd0
  intro i hi
  have hi':i < K:=mem_range.mp hi
  obtain ⟨hlo,hhi,hnext⟩:=hg i hi
  change 4/5-x-30*s≤ u i at hlo
  change u i≤1/2-30*s at hhi
  change u (i+1)≤ u i+s at hnext
  let b:=2*u i-1+x+20*s
  let A:=B Z x s (u i)
  have hbl : 2*s≤ b:=by unfold b; linarith
  have hbu:b≤ x:=by unfold b; linarith
  obtain ⟨hAl,hAu,hpow,h8⟩:=dyad_spec h hbl
  change p Z (b-s)≤(A:ℝ) at hAl
  change (A:ℝ)≤ p Z b at hAu
  have ha : 1 < A:=by
    exact_mod_cast (show (1:ℝ) < A by linarith only [hAl,h.large (a:=b-s) (by linarith)])
  have hax:=hAu.trans (h.mono hbu)
  have haz:A≤ Z:=by
    exact_mod_cast hax.trans ((h.mono (b:=1) (by linarith)).trans h.one.le)
  obtain ⟨L,hL,hl⟩:=root_length h (by linarith:s≤η) (by omega : 0 < A) hax
  obtain ⟨hvl,hvu,hvz⟩:=cutoff_bounds h hx' hk4 (Nat.succ_le_of_lt hi')
  have hv:=hvu.trans (h.mono (b:=1-x) (by linarith))
  have hprod:=mul_le_mul hax hv (Nat.cast_nonneg _) (h.pp _).le
  rw [h.mul,show x+(1-x)=1 by ring,h.one] at hprod
  have hprod':A * U Z x s (i+1)≤ Z:=by exact_mod_cast hprod
  have h4:=cutoff_growth Z x s i
  refine ⟨A,L,⌊p Z (u i+4*s)⌋₊,⌊p Z (796/1000-x)⌋₊,u i,ha,hpow,haz,
    by omega,by omega,hax.trans (h.mono (b:=x+η) (by linarith)),?_,hL,?_,?_,?_⟩
  · exact (h.mono (a:=1-x-η) (by linarith)).trans hvl
  · exact hAu.trans (h.mono (b:=2*u i-1+x+η) (by unfold b; linarith))
  · exact size_result h hx hx' hlo he' hAu hv
  · intro ℓ hℓ
    obtain ⟨_,_,_,hlu,hh⟩:=hrows ℓ hℓ
    exact ⟨hvz ℓ hlu,hl ℓ hlu,shrinks (hh i hi) h8 h4
      (survivors_needed h hnext (by linarith))⟩
def FrequentQuadraticPrimeEstimate:Prop :=
  ∀ x:ℝ,3/10 < x → x < 31/100 → ∀ s:ℝ,0 < s → s < 1/100000 →
    let K:=⌈(x-3/10)/s⌉₊
    ∃ᶠ Z:ℕ in atTop,∃ R:Finset ℕ,p Z (x-s)≤ R.card ∧
      ∀ ℓ∈R,ℓ.Prime ∧ ℓ%8=1 ∧ p Z x≤ℓ ∧ (ℓ:ℝ)≤2*p Z x ∧
        ∀ i∈range K,let u:=grade x s K i;
          ∃ X:Finset ℕ,X.card≤⌊p Z (796/1000-x)⌋₊ ∧
            ∀ t∈Ioc 0 (U Z x s i),t ∉ X →
              PrimeMass Z (B Z x s u) ℓ t
set_option maxHeartbeats 2000000 in
theorem FrequentQuadraticPrimeEstimate.quadraticCost (H:FrequentQuadraticPrimeEstimate) :
    FrequentQuadraticCostSieve:=by
  apply FrequentRowEstimate.quadraticCost
  intro x hx hx' s hs ht
  let K:=⌈(x-3/10)/s⌉₊
  obtain ⟨C,hc,hbudget⟩:=budget s hs
  have hp:=(tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  apply ((H x hx hx' s hs ht).and_eventually ((Big.eventual hs ht).and ((eventual_product hs).and ((hp.eventually (eventually_ge_atTop C)).and (hp.eventually (eventually_ge_atTop ((4:ℝ)^K))))))).mono
  rintro Z ⟨hh,h,hprod,hc',hk⟩
  obtain ⟨R,hr,hrows⟩:=hh
  refine ⟨R,hr,?_⟩
  intro ℓ hℓ
  obtain ⟨hl,hl',hl'',hlu,hrow⟩:=hrows ℓ hℓ
  refine ⟨hl,hl',hl'',hlu,?_⟩
  intro i hi
  obtain ⟨X,hx1,hx2⟩:=hrow i hi
  refine ⟨X,hx1,?_⟩
  intro t htt htx
  obtain ⟨z,Y,P,A,Q,b,hz,hy,hy',hpr,hP,hq,hb,ha,ha',hsmall,hbig⟩:=hx2 t htt htx
  let u:=grade x s K i
  let D:=B Z x s u
  let V:=U Z x s (i+1)
  let n:=(D*V).sqrt/4
  let N:=D*ℓ
  let g:=fun q => ((roots (quad (D*t)) q).card:ℝ)/q
  obtain ⟨hlo,hhi,_⟩:=(grid hx hs).2.2 i hi
  change 4/5-x-30*s≤ u at hlo
  change u≤1/2-30*s at hhi
  obtain ⟨hdl,hdu,_,_⟩:=dyad_spec h (a:=2*u-1+x+20*s) (by linarith)
  change p Z (2*u-1+x+20*s-s)≤(D:ℝ) at hdl
  change (D:ℝ)≤ p Z (2*u-1+x+20*s) at hdu
  have hv:p Z (1-x-4*s)≤(V:ℝ) :=
    (cutoff_bounds h hx' (K:=K) hk (Nat.succ_le_of_lt (mem_range.mp hi))).1
  have hn:p Z (u+15/2*s)≤4*(n:ℝ)+4:=by
    have h1:p Z (u+15/2*s)^2≤((D*V:ℕ):ℝ):=by
      rw [Nat.cast_mul,h.pow]
      apply le_trans _ (mul_le_mul hdl hv (h.pp _).le (by positivity))
      rw [h.mul]
      apply h.mono
      norm_num
      linarith
    have h2:((D*V:ℕ):ℝ) < (((D*V).sqrt:ℝ)+1)^2:=by
      exact_mod_cast (show D*V < ((D*V).sqrt+1)^2 by rw [sq]; exact Nat.lt_succ_sqrt _)
    have h3:((D*V).sqrt:ℝ)+1≤4*(n:ℝ)+4:=by
      exact_mod_cast (show (D*V).sqrt+1≤4*n+4 by unfold n; omega)
    apply le_trans _ h3
    nlinarith only [h1,h2,Nat.cast_nonneg (α:=ℝ) (D*V).sqrt]
  have hR:((N.sqrt+1:ℕ):ℝ)≤ p Z (312/1000):=by
    have h1:(N:ℝ)≤ p Z x * (2*p Z x):=by
      unfold N
      rw [Nat.cast_mul]
      exact mul_le_mul (hdu.trans (h.mono (by linarith))) hlu (by positivity) (h.pp _).le
    have h2:(N.sqrt:ℝ)*(N.sqrt:ℝ)≤ N:=by exact_mod_cast Nat.sqrt_le N
    have h3:(N.sqrt:ℝ)≤2*p Z x:=by nlinarith only [h1,h2,h.pp x]
    push_cast
    linarith only [h3,h.slack (a:=x) (b:=312/1000) (by linarith),h.large (a:=x) (by linarith)]
  have hyz:=hy'.trans ((h.mono (b:=1) (by norm_num)).trans h.one.le)
  have hg (q:ℕ) (hq':q∈P) : 3≤ q ∧ g q≤2/q:=by
    obtain ⟨hpq,hne,_⟩:=hpr q hq'
    refine ⟨by have:=hpq.two_le; omega,div_le_div_of_nonneg_right ?_ (by positivity)⟩
    exact_mod_cast quadratic_roots (D*t) 1 2 q hpq
      (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hpq Nat.prime_two).mp hd))
  have hw:=hprod A g (by
    intro q hqa
    have hpq:=hpr q (ha hqa)
    exact ⟨hpq.1,(hg q (ha hqa)).1,by exact_mod_cast hpq.2.2.trans hyz,(hg q (ha hqa)).2⟩)
  have hg' (q:ℕ) (hqp:q∈P) : 0≤ g q ∧ g q≤2/3:=by
    refine ⟨by unfold g; positivity,(hg q hqp).2.trans ?_⟩
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast (hg q hqp).1)
  have hsc:=scalar h (u:=u) (by linarith) hc hc' hy hy' hw hn hz hR (h.upper _)
  obtain ⟨F,hf,hf',hbound⟩:=hbudget Z Y (by exact_mod_cast h.z) hy hyz P A Q g b n _
    (fun q hqp => ⟨(hpr q hqp).1,(hpr q hqp).2.2⟩) hq hg' hb ha ha' hsmall hbig hsc
  have hz':N.sqrt+1≤ z:=by
    exact_mod_cast hR.trans ((h.mono (b:=313/1000) (by norm_num)).trans hz)
  have hN:N≤ z^2:=by
    rw [sq]
    exact (Nat.lt_succ_sqrt N).le.trans (Nat.mul_le_mul hz' hz')
  exact ⟨z,P,Q,F,by omega,hN,fun q hqp => ⟨(hpr q hqp).1,(hpr q hqp).2.1⟩,
    hP,hq,hf,hf',le_sub_iff_add_le.mpr hbound⟩
end Ladder
end Selberg
end
end A192718.Split
end

-- Mass
section
namespace A192718.Split.Selberg
open Finset Filter Ladder
noncomputable section
def OutsideSmallSet (x:ℝ) (good:ℕ → ℕ → Prop):Prop :=
  ∃ δ:ℝ,δ < x ∧ ∀ᶠ Z:ℕ in atTop,∃ E:Finset ℕ,(E.card:ℝ)≤(Z:ℝ)^δ ∧
    ∀ ℓ∈AP.window x Z,ℓ ∉ E → good Z ℓ
theorem OutsideSmallSet.supply {x η:ℝ} {good:ℕ → ℕ → Prop}
    (h:OutsideSmallSet x good) (hx : 0 < x) (hu:x≤1) (he : 0 < η) :
    ∃ᶠ Z:ℕ in atTop,∃ R:Finset ℕ,(Z:ℝ)^(x-η)≤ R.card ∧
      ∀ ℓ∈R,ℓ.Prime ∧ ℓ%16=1 ∧ (Z:ℝ)^x≤ℓ ∧ (ℓ:ℝ)≤2*(Z:ℝ)^x ∧ good Z ℓ:=by
  obtain ⟨δ,hd,hg⟩:=h
  apply ((AP.frequent_survivors hx hu he hd).and_eventually hg).mono
  rintro Z ⟨hz,E,hE,hg⟩
  refine ⟨_,hz E hE,?_⟩
  intro ℓ hℓ
  obtain ⟨hm,hn⟩:=mem_sdiff.mp hℓ
  obtain ⟨hp,h16,hl,hu⟩:=AP.mem_window.mp hm
  exact ⟨hp,h16,hl,hu,hg ℓ hm hn⟩
def LinearMass:Prop :=
  ∀ x:ℝ,3/10 < x → x < 31/100 → OutsideSmallSet x ScalarRow
def QuadraticMass:Prop :=
  ∀ x:ℝ,3/10 < x → x < 31/100 → ∀ s:ℝ,0 < s → s < 1/100000 →
    let K:=⌈(x-3/10)/s⌉₊
    OutsideSmallSet x fun Z ℓ =>
      ∀ i∈range K,let u:=grade x s K i;
        ∃ X:Finset ℕ,X.card≤⌊p Z (796/1000-x)⌋₊ ∧
          ∀ t∈Ioc 0 (U Z x s i),t ∉ X →
            PrimeMass Z (B Z x s u) ℓ t
theorem LinearMass.rows (h:LinearMass):FrequentScalarRows:=by
  intro x hx hu η he _
  exact (h x (by linarith) hu).supply (by linarith) (by linarith) he
theorem QuadraticMass.rows (h:QuadraticMass):FrequentQuadraticPrimeEstimate:=by
  intro x hx hu s hs ht
  apply ((h x hx hu s hs ht).supply (by linarith) (by linarith) hs).mono
  rintro Z ⟨R,hR,hp⟩
  refine ⟨R,hR,?_⟩
  intro ℓ hℓ
  obtain ⟨h1,h2,h3,h4,h5⟩:=hp ℓ hℓ
  exact ⟨h1,by omega,h3,h4,h5⟩
end
end A192718.Split.Selberg
end

-- LocalLoss
section
namespace A192718.Split.Selberg
open Finset
noncomputable section
def localMoments (P A:Finset ℕ) (Q:ℕ → Finset ℕ) (g R:ℕ → ℝ):Prop :=
  ∃ (L:ℝ) (x t:ℕ → ℝ) (U V:Finset ℕ),
    0 < L ∧ (∀ p∈A,0≤ g p ∧ g p < 1) ∧
    (∀ p∈A,Q p=A.filter (· < p)) ∧
    (∀ p∈A,0 < x p ∧ x p≤1 ∧ (2-x p/2)*L≤ R p) ∧
    (∑ p∈A,g p*x p)≤51/100 ∧ (∑ p∈A,g p*(x p)^2)≤26/100 ∧
    (∀ p∈A,earlyLocal (Q p) g (R p) L (x p)
      (∏ i∈Q p,(1-g i)) (∏ i∈A,(1-g i))) ∧
    P \ A=U ∪ V ∧ Disjoint U V ∧
    Late.density U g t Late.lo Late.mid 1 ∧ Late.density V g t Late.mid Late.hi (1/2) ∧
    ∀ p∈P \ A,Q p ⊆ A ∧ 0 < t p ∧ 0 < R p ∧
      (∑ i∈Q p,Real.log i * g i)≤33335/100000*R p ∧
      (∑ i∈Q p,(Real.log i)^2 * (g i*(1-g i)))≤11113/100000*(R p)^2 ∧
      (∑ i∈A \ Q p,g i / (1-g i))≤ Real.log ((8662/10000)/t p)
theorem localMoments.losses {P A:Finset ℕ} {Q:ℕ → Finset ℕ} {g R:ℕ → ℝ}
    (h:localMoments P A Q g R) :
    ∃ b:ℕ → ℝ,(∀ p∈P,boundAt (Q p) g (R p) (b p)) ∧
      (∀ p∈A,Q p=A.filter (· < p)) ∧
      (∑ p∈A,g p * (∏ i∈Q p,(1-g i)) * b p)≤84/1000 * ∏ i∈A,(1-g i) ∧
      (∑ p∈P \ A,g p * hazard (Q p) g (b p))≤882/1000 * ∏ i∈A,(1-g i):=by
  obtain ⟨L,x,t,U,V,hL,hg,hQ,hx,hm,hv,he,hs,hd,hu,hw,hl⟩:=h
  obtain ⟨b,hb,hb'⟩:=early_loss A Q g R x L hL
    (fun p hp => ⟨(hg p hp).1,(hg p hp).2.le⟩)
    (fun p hp => by rw [hQ p hp]; exact filter_subset _ _) hx hm hv he
  let c:=fun p => if p∈A then b p else (2501:ℝ)/10000
  refine ⟨c,?_,hQ,?_,?_⟩
  · intro p hp
    by_cases ha:p∈A
    · simpa only [c,if_pos ha] using hb p ha
    obtain ⟨_,_,hr,h1,h2,_⟩:=hl p (mem_sdiff.mpr ⟨hp,ha⟩)
    simp only [c,if_neg ha]
    left
    let m:=∑ i∈Q p,Real.log i * g i
    have h3 : 66665/100000*R p≤ R p-m:=by unfold m; linarith
    have h4 : 0 < R p-m:=lt_of_lt_of_le (by positivity) h3
    refine ⟨sub_pos.mp h4,(div_le_iff₀ (pow_pos h4 2)).mpr ?_⟩
    apply h2.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 2)
      (by norm_num:(0:ℝ)≤2501/10000))
    nlinarith [sq_nonneg (R p)]
  · apply le_trans _ hb'
    exact le_of_eq (sum_congr rfl fun p hp => by simp only [c,if_pos hp])
  · apply Late.late_loss P A U V Q c g t hs hd hu hw
      (prod_nonneg fun i hi => sub_nonneg.mpr (hg i hi).2.le)
    intro p hp
    obtain ⟨hq,ht,_,_,_,hs'⟩:=hl p hp
    apply Late.local_hazard A (Q p) g (c p) (t p) ht hq (fun i hi => (hg i hi).2) _ hs'
    simp only [c,if_neg (mem_sdiff.mp hp).2,le_refl]
end
end A192718.Split.Selberg
end

-- Moments809
section
namespace A192718.Split.Selberg
open Finset Filter Ladder
noncomputable section
def primeData (Z N:ℕ) (g:ℕ → ℝ):Prop :=
  ∃ (z:ℕ) (Y:ℝ) (P A:Finset ℕ) (Q:ℕ → Finset ℕ),
    p Z (313/1000)≤ z ∧ 0 < Y ∧ Y≤ p Z (45/100) ∧
    (∀ q∈P,q.Prime ∧ q≠2 ∧ (q:ℝ)≤ Y) ∧
    (∀ q:ℕ,q.Prime → q≠2 → q≤ z → IsSquare (N:ZMod q) → q∈P) ∧
    (∀ q∈P,∀ a∈Q q,a∈P ∧ a < q) ∧ A ⊆ P ∧
    localMoments P A Q g (fun q => (Real.log Y - Real.log q)/2)
def LinearData:Prop :=
  ∀ x:ℝ,3/10 < x → x < 31/100 →
    OutsideSmallSet x fun Z ℓ => primeData Z ℓ (fun q => 1/(q:ℝ))
def QuadraticData:Prop :=
  ∀ x:ℝ,3/10 < x → x < 31/100 → ∀ s:ℝ,0 < s → s < 1/100000 →
    let K:=⌈(x-3/10)/s⌉₊
    OutsideSmallSet x fun Z ℓ =>
      ∀ i∈range K,let u:=grade x s K i; let d:=B Z x s u;
        ∃ X:Finset ℕ,X.card≤⌊p Z (796/1000-x)⌋₊ ∧
          ∀ t∈Ioc 0 (U Z x s i),t ∉ X →
            primeData Z (d*ℓ) (fun q => ((roots (quad (d*t)) q).card:ℝ)/q)
theorem OutsideSmallSet.mono {x:ℝ} {f g:ℕ → ℕ → Prop} (h:OutsideSmallSet x f)
    (hfg:∀ Z ℓ,f Z ℓ → g Z ℓ):OutsideSmallSet x g:=by
  obtain ⟨δ,hd,h⟩:=h
  refine ⟨δ,hd,?_⟩
  filter_upwards [h] with Z hz
  obtain ⟨E,he,hr⟩:=hz
  exact ⟨E,he,fun ℓ hl hn => hfg Z ℓ (hr ℓ hl hn)⟩
theorem LinearData.mass (h:LinearData):LinearMass:=by
  intro x hx hu
  apply (h x hx hu).mono
  rintro Z ℓ ⟨z,Y,P,A,Q,hz,hy,hy',hp,hs,hq,ha,hm⟩
  obtain ⟨b,hb,he,h1,h2⟩:=hm.losses
  exact ⟨z,Y,P,A,Q,b,hz,hy,hy',hp,hs,hq,hb,ha,he,h1,h2⟩
theorem QuadraticData.mass (h:QuadraticData):QuadraticMass:=by
  intro x hx hu s hs ht
  apply (h x hx hu s hs ht).mono
  intro Z ℓ hrow i hi
  obtain ⟨X,hX,hg⟩:=hrow i hi
  refine ⟨X,hX,?_⟩
  intro t h₀ h₁
  obtain ⟨z,Y,P,A,Q,hz,hy,hy',hp,hc,hq,ha,hm⟩:=hg t h₀ h₁
  obtain ⟨b,hb,he,h1,h2⟩:=hm.losses
  exact ⟨z,Y,P,A,Q,b,hz,hy,hy',hp,hc,hq,hb,ha,he,h1,h2⟩
end
end A192718.Split.Selberg
end

-- ShapeDefs
section
namespace A192718.Split.Selberg.Shape
open Finset Filter
noncomputable section
def r (Z p:ℕ):ℝ:=Real.log p / Real.log Z
def upper (Z:ℕ) (P:Finset ℕ) (g:ℕ → ℝ) (δ ε k c:ℝ):Prop :=
  ∀ a b:ℝ,δ≤ a → a≤ b → b≤ c →
    (∑ p∈P with a≤ r Z p ∧ r Z p≤ b,g p)≤ k * Real.log (b/a) + ε
def good (Z:ℕ) (P:Finset ℕ) (g:ℕ → ℝ) (δ ε:ℝ):Prop :=
  upper Z P g δ ε (1/2) (2925/10000) ∧ upper Z P g δ ε 1 (314/1000)
def target:Prop :=
  ∃ δ ε:ℝ,0 < δ ∧ δ < 1/100 ∧ 0 < ε ∧
    ∀ᶠ Z:ℕ in atTop,∀ (N:ℕ) (P:Finset ℕ) (g:ℕ → ℝ),
      (∀ q∈P,q.Prime ∧ 3≤ q ∧ 0≤ g q ∧ g q≤2/q ∧ (q:ℝ)≤(Z:ℝ)^(314/1000:ℝ)) →
      (∀ q:ℕ,q.Prime → q≠2 → (q:ℝ)≤(Z:ℝ)^(314/1000:ℝ) → IsSquare (N:ZMod q) → q∈P) →
      good Z P g δ ε → primeData Z N g
end
end A192718.Split.Selberg.Shape
end

-- SelectedFilter
section
namespace A192718.Split.Selberg
open Finset Filter
noncomputable section
variable {ι:Type}
def powerFilter (l:Filter ι) (Z : ι → ℕ) (D : ι → Finset ℕ) (d:ℝ)
    (hZ:Tendsto Z l atTop):Filter (ι × ℕ) where
  sets:={S | ∃ δ:ℝ,δ < d ∧ ∀ᶠ i in l,∃ E:Finset ℕ,
    (E.card:ℝ)≤(Z i:ℝ)^δ ∧ ∀ a∈D i,a ∉ E → (i,a)∈S}
  univ_sets:=by
    refine ⟨d-1,by linarith,Eventually.of_forall fun i => ⟨∅,?_,fun _ _ _ => trivial⟩⟩
    simp only [card_empty,Nat.cast_zero]
    positivity
  sets_of_superset:=by
    rintro S T ⟨δ,hd,h⟩ hst
    refine ⟨δ,hd,?_⟩
    filter_upwards [h] with i hi
    obtain ⟨E,he,hE⟩:=hi
    exact ⟨E,he,fun a ha hn => hst (hE a ha hn)⟩
  inter_sets:=by
    rintro S T ⟨a,ha,h⟩ ⟨b,hb,g⟩
    obtain ⟨c,hc,hc'⟩:=exists_between (max_lt ha hb)
    refine ⟨c,hc',?_⟩
    filter_upwards [h,g,hZ.eventually (AP.slack ((le_max_left _ _).trans_lt hc)),
      hZ.eventually (AP.slack ((le_max_right _ _).trans_lt hc))] with i hs ht h1 h2
    obtain ⟨E,he,hE⟩:=hs
    obtain ⟨F,hf,hF⟩:=ht
    refine ⟨E ∪ F,?_,?_⟩
    · have hm:((E ∪ F).card:ℝ)≤ E.card + (F.card:ℝ):=by
        exact_mod_cast card_union_le E F
      linarith
    · intro n hn hne
      rw [mem_union,not_or] at hne
      exact ⟨hE n hn hne.1,hF n hn hne.2⟩
variable {l:Filter ι} {Z : ι → ℕ} {D : ι → Finset ℕ} {d:ℝ}
    {hZ:Tendsto Z l atTop}
theorem eventually_powerFilter {P : ι × ℕ → Prop} :
    (∀ᶠ i in powerFilter l Z D d hZ,P i) ↔
    ∃ δ:ℝ,δ < d ∧ ∀ᶠ i in l,∃ E:Finset ℕ,(E.card:ℝ)≤(Z i:ℝ)^δ ∧
      ∀ a∈D i,a ∉ E → P (i,a):=Iff.rfl
theorem tendsto_fst_powerFilter :
    Tendsto Prod.fst (powerFilter l Z D d hZ) l:=by
  apply tendsto_def.mpr
  intro S hS
  refine ⟨d-1,by linarith,?_⟩
  filter_upwards [hS] with i hi
  refine ⟨∅,?_,fun _ _ _ => hi⟩
  simp only [card_empty,Nat.cast_zero]
  positivity
theorem mem_powerFilter :
    ∀ᶠ i in powerFilter l Z D d hZ,i.2∈D i.1:=by
  refine eventually_powerFilter.mpr ⟨d-1,by linarith,Eventually.of_forall fun i => ?_⟩
  refine ⟨∅,?_,fun _ h _ => h⟩
  simp only [card_empty,Nat.cast_zero]
  positivity
def rowFilter (x:ℝ):=powerFilter atTop id (AP.window x) x tendsto_id
theorem tendsto_rowFilter {x:ℝ}:Tendsto Prod.fst (rowFilter x) atTop :=
  tendsto_fst_powerFilter
theorem mem_rowFilter {x:ℝ}:∀ᶠ i in rowFilter x,i.2∈AP.window x i.1 :=
  mem_powerFilter
open scoped Classical in
def selectedPrimes (Z ℓ:ℕ):Finset ℕ :=
  (Nat.primesLE ⌊(Z:ℝ)^(314/1000:ℝ)⌋₊).filter fun p:ℕ =>
    p≠2 ∧ ((Z:ℝ)^(2925/10000:ℝ) < (p:ℝ) ∨ IsSquare (ℓ:ZMod p))
theorem mem_selectedPrimes {Z ℓ p:ℕ} :
    p∈selectedPrimes Z ℓ ↔ (p:ℝ)≤(Z:ℝ)^(314/1000:ℝ) ∧ p.Prime ∧
      p≠2 ∧ ((Z:ℝ)^(2925/10000:ℝ) < (p:ℝ) ∨ IsSquare (ℓ:ZMod p)):=by
  simp only [selectedPrimes,mem_filter,Nat.mem_primesLE,
    Nat.le_floor_iff (by positivity : 0≤(Z:ℝ)^(314/1000:ℝ))]
  tauto
end
end A192718.Split.Selberg
end

-- InputMassFilter
section
namespace A192718.Split.Selberg
open Finset Filter
noncomputable section
def inputFilter (x:ℝ):Filter ((ℕ × ℕ) × ℕ) :=
  powerFilter (rowFilter x) Prod.fst (fun i => Ioc 0 ⌊(i.1:ℝ)^(1-x)⌋₊)
    (796/1000-x) tendsto_rowFilter
theorem tendsto_inputFilter {x:ℝ}:Tendsto Prod.fst (inputFilter x) (rowFilter x) :=
  tendsto_fst_powerFilter
theorem tendsto_inputFilter_Z {x:ℝ} :
    Tendsto (fun i => i.1.1) (inputFilter x) atTop :=
  tendsto_rowFilter.comp tendsto_inputFilter
theorem input_exceptions {x:ℝ} {P:(ℕ × ℕ) × ℕ → Prop}
    (h:∀ᶠ i in inputFilter x,P i) :
    ∀ᶠ i in rowFilter x,∃ X:Finset ℕ,X.card≤⌊(i.1:ℝ)^(796/1000-x)⌋₊ ∧
      ∀ t∈Ioc 0 ⌊(i.1:ℝ)^(1-x)⌋₊,t ∉ X → P (i,t):=by
  obtain ⟨δ,hd,he⟩:=eventually_powerFilter.mp h
  filter_upwards [he,tendsto_rowFilter.eventually (eventually_ge_atTop 1)] with i hi hz
  obtain ⟨X,hX,hp⟩:=hi
  exact ⟨X,Nat.le_floor (hX.trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hz:(1:ℝ)≤ i.1) hd.le)),hp⟩
end
end A192718.Split.Selberg
end

-- RootWeight
section
namespace A192718.Split.Selberg
open Finset Shift
noncomputable section
def minusWeight (q:ℕ):ℝ:=chi q (q-1) / q
lemma minusWeight_abs (q:ℕ) : |minusWeight q|≤1/(q:ℝ):=by
  rw [minusWeight,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (chi_abs _ _) (Nat.cast_nonneg _)
lemma root_card (A q:ℕ) [Fact q.Prime] (ho:q≠2) :
    ((roots (quad A) q).card:ℤ)=quadraticChar (ZMod q) (-(A:ZMod q)) + 1:=by
  have hp:=(Fact.out:q.Prime)
  have hc:ringChar (ZMod q)≠2:=by rwa [ZMod.ringChar_zmod_n]
  have h2:(2:ZMod q)≠0:=by
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 q).mp
      (show ¬ q ∣ 2 from fun hd => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)))
  let e:=(Equiv.mulLeft₀ (2:ZMod q) h2).trans (Equiv.addLeft 1)
  have he (x:ℕ):q ∣ quad A x ↔ (e x)^2 = -(A:ZMod q):=by
    rw [← ZMod.natCast_eq_zero_iff]
    simp only [quad,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    exact add_eq_zero_iff_eq_neg'
  rw [← quadraticChar_card_sqrts hc]
  congr 1
  apply card_bij (fun (x:ℕ) _ => e x)
  · intro x hx
    exact Set.mem_toFinset.mpr ((he x).mp (mem_filter.mp hx).2)
  · intro x hx y hy h
    have hh:=congrArg ZMod.val (e.injective h)
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hx).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1)] using hh
  · intro y hy
    have h:e ((e.symm y).val:ZMod q)=y:=by rw [ZMod.natCast_zmod_val,e.apply_symm_apply]
    refine ⟨(e.symm y).val,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),(he _).mpr ?_⟩,h⟩
    rw [h]
    simpa using hy
lemma four_unit (B q:ℕ) (hp:q.Prime) (ho:q≠2) (hb:∃ k:ℕ,B=4^k) :
    ∃ y:ZMod q,y≠0 ∧ (B:ZMod q)=y^2:=by
  let _:Fact q.Prime:=⟨hp⟩
  obtain ⟨k,rfl⟩:=hb
  have h2:(2:ZMod q)≠0:=by
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 q).mp
      (show ¬ q ∣ 2 from fun hd => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)))
  refine ⟨(2:ZMod q)^k,pow_ne_zero _ h2,?_⟩
  rw [Nat.cast_pow,show (↑(4:ℕ):ZMod q)=2^2 by norm_num,← pow_mul,mul_comm,pow_mul]
theorem root_weight (B t q:ℕ) (hp:q.Prime) (ho:q≠2) (hb:∃ k:ℕ,B=4^k) :
    ((roots (quad (B*t)) q).card:ℝ)/q=1/(q:ℝ) + minusWeight q * Shift.chi q t:=by
  let _:Fact q.Prime:=⟨hp⟩
  obtain ⟨y,hy,hb'⟩:=four_unit B q hp ho hb
  have h1:((q-1:ℕ):ZMod q) = -1:=by
    rw [Nat.cast_sub hp.one_lt.le,ZMod.natCast_self,Nat.cast_one,zero_sub]
  have h:=root_card (B*t) q ho
  rw [Nat.cast_mul,hb',← neg_one_mul (y^2 * (t:ZMod q)),map_mul,map_mul,
    quadraticChar_sq_one' hy,one_mul] at h
  have h':=congrArg Int.cast (α:=ℤ) (β:=ℝ) h
  simp only [Int.cast_natCast,Int.cast_add,Int.cast_mul,Int.cast_one] at h'
  rw [h',minusWeight,chi_prime,chi_prime,h1]
  ring
lemma square_remove_four (B ℓ q:ℕ) (hp:q.Prime) (ho:q≠2) (hb:∃ k:ℕ,B=4^k)
    (hs:IsSquare ((B*ℓ:ℕ):ZMod q)):IsSquare (ℓ:ZMod q):=by
  let _:Fact q.Prime:=⟨hp⟩
  obtain ⟨y,hy,hb'⟩:=four_unit B q hp ho hb
  obtain ⟨a,ha⟩:=hs
  rw [Nat.cast_mul,hb'] at ha
  refine ⟨a/y,?_⟩
  rw [div_mul_div_comm,← ha,← sq]
  field_simp
end
end A192718.Split.Selberg
end

-- UniformUpper
section
namespace A192718.Split.Selberg.Shape
open Finset Filter
noncomputable section
theorem uniform_upper {ι:Type*} {l:Filter ι} {Z : ι → ℕ} {P : ι → Finset ℕ}
    {g : ι → ℕ → ℕ → ℝ} {G:ℕ → Prop} {δ ε k c:ℝ}
    (hd : 0 < δ) (he : 0 < ε) (hk : 0≤ k) (hk':k≤1)
    (hg:∀ i B,G B → ∀ p∈P i,0≤ g i B p)
    (h:∀ a b:ℝ,0 < a → a≤ b → b≤ c → ∀ η:ℝ,0 < η →
      ∀ᶠ i in l,∀ B,G B →
      (∑ p∈P i with a≤ r (Z i) p ∧ r (Z i) p≤ b,g i B p) ≤
        k * (Real.log b - Real.log a) + η) :
    ∀ᶠ i in l,∀ B,G B → upper (Z i) (P i) (g i B) δ ε k c:=by
  classical
  let u:=1 + ε/8
  have hu : 1 < u:=by unfold u; linarith
  have hup : 0 < u:=by linarith
  have hlog:Real.log u≤ε/8:=(Real.log_le_sub_one_of_pos hup).trans (by unfold u; linarith)
  let S:=Set.Icc δ c
  let I (t:S):=Set.Ioo (t.val/u) (t.val*u)
  have ht (t:S) : 0 < t.val:=hd.trans_le t.property.1
  obtain ⟨s,hs⟩:=(isCompact_Icc (a:=δ) (b:=c)).elim_finite_subcover I
    (fun _ => isOpen_Ioo) (by
      intro t ht'
      have pt : 0 < t:=hd.trans_le ht'.1
      exact Set.mem_iUnion.mpr ⟨⟨t,ht'⟩,div_lt_self pt hu,lt_mul_of_one_lt_right pt hu⟩)
  let a₀ (t:S):=t.val/u
  let b₀ (t:S):=min c (t.val*u)
  have bound (x y:S) :
      ∀ᶠ i in l,a₀ x≤ b₀ y → ∀ B,G B →
        (∑ p∈P i with a₀ x≤ r (Z i) p ∧ r (Z i) p≤ b₀ y,g i B p) ≤
          k * (Real.log (b₀ y) - Real.log (a₀ x)) + ε/2:=by
    by_cases hxy:a₀ x≤ b₀ y
    · exact (h _ _ (div_pos (ht x) hup) hxy (min_le_left _ _) _ (half_pos he)).mono
        fun _ hi _ => hi
    exact Eventually.of_forall fun _ h' => (hxy h').elim
  filter_upwards [(eventually_all_finset s).mpr fun x _ =>
    (eventually_all_finset s).mpr fun y _ => bound x y] with i hi
  intro B hB a b ha hab hb
  have pa:=hd.trans_le ha
  have pb:=pa.trans_le hab
  obtain ⟨x,hx,hax,hxa⟩:=Set.mem_iUnion₂.mp (hs (show a∈S from ⟨ha,hab.trans hb⟩))
  obtain ⟨y,hy,hby,hyb⟩:=Set.mem_iUnion₂.mp (hs (show b∈S from ⟨ha.trans hab,hb⟩))
  have lo:a₀ x≤ a:=hax.le
  have up:b≤ b₀ y:=le_min hb hyb.le
  apply le_trans _ ((hi x hx y hy (lo.trans (hab.trans up)) B hB).trans ?_)
  · apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hp,h1,h2⟩:=mem_filter.mp hp
      exact mem_filter.mpr ⟨hp,lo.trans h1,h2.trans up⟩
    · exact fun p hp _ => hg i B hB p (mem_filter.mp hp).1
  have h1:=Real.log_le_log pa hxa.le
  have h2:=Real.log_le_log (div_pos (ht y) hup) hby.le
  have h3:=Real.log_le_log (pb.trans_le up) (min_le_right c (y.val*u))
  change Real.log a≤ Real.log (x.val*u) at h1
  change Real.log (y.val/u)≤ Real.log b at h2
  change Real.log (b₀ y)≤ Real.log (y.val*u) at h3
  rw [Real.log_mul (ht x).ne' hup.ne'] at h1
  rw [Real.log_div (ht y).ne' hup.ne'] at h2
  rw [Real.log_mul (ht y).ne' hup.ne'] at h3
  unfold a₀
  rw [Real.log_div (ht x).ne' hup.ne',Real.log_div pb.ne' pa.ne']
  have h4:Real.log (b₀ y) - (Real.log x.val - Real.log u) ≤
      Real.log b - Real.log a + ε/2:=by linarith
  linarith [mul_le_mul_of_nonneg_left h4 hk,mul_le_mul_of_nonneg_right hk' he.le]
end
end A192718.Split.Selberg.Shape
end

-- InputMassCover
section
namespace A192718.Split.Selberg
theorem interval_patch {a b:ℝ} (hab:a≤ b) (M:ℝ → ℝ → Prop)
    (hjoin:∀ u v w,a≤ u → u≤ v → v≤ w → w≤ b → M u v → M v w → M u w)
    (hnear:∀ t∈Set.Icc a b,∃ l r,l < t ∧ t < r ∧
      ∀ u v,a≤ u → l≤ u → u≤ v → v≤ r → v≤ b → M u v):M a b:=by
  let S:={v | a≤ v ∧ v≤ b ∧ M a v}
  have ha:a∈S:=by
    obtain ⟨_,_,hl,hr,hn⟩:=hnear a ⟨le_rfl,hab⟩
    exact ⟨le_rfl,hab,hn a a le_rfl hl.le le_rfl hr.le hab⟩
  have hne:S.Nonempty:=⟨a,ha⟩
  have hb (v:ℝ) (hv:v∈S):v≤ b:=hv.2.1
  have hd:BddAbove S:=⟨b,hb⟩
  have hs:sSup S∈Set.Icc a b:=⟨le_csSup hd ha,csSup_le hne hb⟩
  obtain ⟨l,r,hl,hr,hn⟩:=hnear (sSup S) hs
  obtain ⟨u,hu,hlu⟩:=exists_lt_of_lt_csSup hne hl
  have hw:min b r∈S:=by
    have hle:u≤ min b r:=le_min (hb u hu) ((le_csSup hd hu).trans hr.le)
    exact ⟨hu.1.trans hle,min_le_left _ _,hjoin a u _ le_rfl hu.1 hle (min_le_left _ _)
      hu.2.2 (hn u _ hu.1 hlu.le hle (min_le_right _ _) (min_le_left _ _))⟩
  have hbr:b≤ r:=by
    by_contra! h
    rw [min_eq_right h.le] at hw
    exact hr.not_ge (le_csSup hd hw)
  rw [min_eq_left hbr] at hw
  exact hw.2.2
end A192718.Split.Selberg
end

-- InputMassUpgrade
section
namespace A192718.Split.Selberg
open Finset Filter Shift
noncomputable section
def inputBand (i:ℕ × ℕ) (u v:ℝ) :=
  (selectedPrimes i.1 i.2).filter (fun q:ℕ =>
    u≤ Real.log q / Real.log i.1 ∧ Real.log q / Real.log i.1≤ v)
private theorem inputBand_bounds {i:ℕ × ℕ} (hi : 1 < i.1)
    {w:ℕ → ℝ} (hw:∀ q:ℕ,|w q|≤1/(q:ℝ))
    {l u v r:ℝ} (hl:l≤ u) (hr:v≤ r)
    (p:ℕ) (hp:p∈inputBand i u v) :
    p.Prime ∧ p≠2 ∧ (p:ℝ)≤(i.1:ℝ)^r ∧ |w p|≤(i.1:ℝ)^(-l):=by
  obtain ⟨hp,hu,hv⟩:=mem_filter.mp hp
  obtain ⟨_,hpr,ho,_⟩:=mem_selectedPrimes.mp hp
  have hi':(1:ℝ) < i.1:=by exact_mod_cast hi
  have hz:=zero_lt_one.trans hi'
  have hg:=Real.log_pos hi'
  have hp':(0:ℝ) < p:=by exact_mod_cast hpr.pos
  refine ⟨hpr,ho,?_,(hw p).trans ?_⟩
  · rw [← Real.log_le_log_iff hp' (by positivity),Real.log_rpow hz]
    exact (div_le_iff₀ hg).mp (hv.trans hr)
  · rw [one_div,Real.rpow_neg hz.le,inv_le_inv₀ hp' (by positivity),
      ← Real.log_le_log_iff (by positivity) hp',Real.log_rpow hz]
    exact (le_div_iff₀ hg).mp (hl.trans hu)
private theorem inputBand_short {x t:ℝ} (hx : 0≤ x) (hx':x≤35/100)
    (ht : 0 < t) (ht':t≤314/1000)
    {w:ℕ → ℝ} (hw:∀ q:ℕ,|w q|≤1/(q:ℝ)) :
    ∃ l r,l < t ∧ t < r ∧ ∀ u v,l≤ u → v≤ r →
      ∀ᶠ i in inputFilter x,
        |∑ p∈inputBand i.1 u v,w p * chi p i.2|≤1/Real.log i.1.1:=by
  obtain ⟨l,r,_,hl,hr,hb⟩:=input_character t x ht ht' hx hx'
  refine ⟨l,r,hl,hr,?_⟩
  intro u v hu hv
  apply eventually_powerFilter.mpr
  refine ⟨795/1000-x,by linarith,?_⟩
  filter_upwards [tendsto_rowFilter.eventually hb,
    tendsto_rowFilter.eventually (eventually_gt_atTop 1)] with i h hi
  let n:=⌊(i.1:ℝ)^(1-x)⌋₊
  let F (t:ℕ):=|∑ p∈inputBand i u v,w p * chi p t|
  let E:=(range n).filter (fun j => 1/Real.log i.1 < F (1+j))
  have hn:(n:ℝ)≤(i.1:ℝ)^(1-x):=Nat.floor_le (by positivity)
  have he:(E.card:ℝ)≤(i.1:ℝ)^(795/1000-x) :=
    h 1 n (inputBand i u v) w hn (inputBand_bounds hi hw hu hv)
  refine ⟨E.image (1+·),(Nat.cast_le.mpr card_image_le).trans he,?_⟩
  intro j hj hne
  change F j≤1/Real.log i.1
  change j∈Ioc 0 n at hj
  obtain ⟨h₀,h₁⟩:=mem_Ioc.mp hj
  by_contra! hbad
  have hj' : 1+(j-1)=j:=by omega
  exact hne (mem_image.mpr ⟨j-1,mem_filter.mpr ⟨mem_range.mpr (by omega),
    by rwa [hj']⟩,hj'⟩)
private theorem inputBand_subadd (i:ℕ × ℕ) (u v z:ℝ)
    (f:ℕ → ℝ) (hf:∀ q,0≤ f q) :
    (∑ p∈inputBand i u z,f p) ≤
      (∑ p∈inputBand i u v,f p) + ∑ p∈inputBand i v z,f p:=by
  have hs:inputBand i u z ⊆ inputBand i u v ∪ inputBand i v z:=by
    intro p hp
    obtain ⟨hp,hu,hz⟩:=mem_filter.mp hp
    rcases le_total (Real.log p/Real.log i.1) v with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hu,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h,hz⟩)
  rw [← sum_union_inter]
  exact (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => hf p)).trans
    (le_add_of_nonneg_right (sum_nonneg (fun p _ => hf p)))
theorem inputMassUpgrade {x:ℝ} (hx : 0≤ x) (hu:x≤35/100) (c k:ℝ)
    (hc:c≤314/1000)
    (w:ℕ → ℝ) (hw:∀ q:ℕ,|w q|≤1/(q:ℝ))
    (hlinear:∀ a b:ℝ,0 < a → a≤ b → b≤ c → ∀ ε:ℝ,0 < ε →
      ∀ᶠ i in rowFilter x,
        (∑ q∈inputBand i a b,1/(q:ℝ))≤ k*(Real.log b - Real.log a)+ε)
    (a b:ℝ) (ha : 0 < a) (hab:a≤ b) (hb:b≤ c) (ε:ℝ) (he : 0 < ε) :
    ∀ᶠ i in inputFilter x,
      (∑ q∈inputBand i.1 a b,(1/(q:ℝ) + w q * chi q i.2)) ≤
      k * (Real.log b - Real.log a) + ε:=by
  let F (t q:ℕ):=1/(q:ℝ) + w q * chi q t
  have hF (t q:ℕ) : 0≤ F t q:=by
    have h : |w q * chi q t|≤1/(q:ℝ):=by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (chi_abs q t)).trans (hw q)
    unfold F
    linarith only [(abs_le.mp h).1]
  let M:=fun (u v:ℝ) => ∀ η:ℝ,0 < η → ∀ᶠ i in inputFilter x,
    (∑ q∈inputBand i.1 u v,F i.2 q)≤ k*(Real.log v - Real.log u)+η
  suffices h:M a b from h ε he
  apply interval_patch hab M
  · intro u v z _ _ _ _ h₁ h₂ η hη
    filter_upwards [h₁ (η/2) (half_pos hη),h₂ (η/2) (half_pos hη)] with i h₁' h₂'
    apply (inputBand_subadd i.1 u v z _ (hF i.2)).trans
    linarith only [h₁',h₂']
  intro t ht
  obtain ⟨l,r,hl,hr,hshort⟩:=inputBand_short hx hu (ha.trans_le ht.1)
    (ht.2.trans (hb.trans hc)) hw
  refine ⟨l,r,hl,hr,?_⟩
  intro u v hua hul huv hvr hvb η hη
  have htend:Tendsto (fun i => Real.log i.1.1) (inputFilter x) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_inputFilter_Z)
  have he':∀ᶠ i in inputFilter x,1/Real.log i.1.1≤η/2 :=
    (tendsto_const_nhds.div_atTop htend).eventually (ge_mem_nhds (half_pos hη))
  filter_upwards [hshort u v hul hvr,he',tendsto_inputFilter.eventually
    (hlinear u v (ha.trans_le hua) huv (hvb.trans hb) (η/2) (half_pos hη))] with i hs hs' hl'
  unfold F
  rw [sum_add_distrib]
  have h1:=(le_abs_self _).trans (hs.trans hs')
  linarith only [hl',h1]
end
end A192718.Split.Selberg
end

-- SelectedBand
section
namespace A192718.Split.Selberg
open Filter Finset Shift
open scoped Topology
noncomputable section
def primeBand (Z:ℕ) (a b:ℝ):Finset ℕ :=
  (Nat.primesLE ⌊(Z:ℝ)^b⌋₊).filter fun p:ℕ => (Z:ℝ)^a < p
lemma mem_primeBand {Z p:ℕ} {a b:ℝ} :
    p∈primeBand Z a b ↔ p.Prime ∧ (Z:ℝ)^a < p ∧ (p:ℝ)≤(Z:ℝ)^b:=by
  simp only [primeBand,mem_filter,Nat.mem_primesLE,Nat.le_floor_iff (by positivity : 0≤(Z:ℝ)^b)]
  tauto
lemma sum_primeBand {Z:ℕ} (hz : 1≤ Z) (f:ℕ → ℝ) {a b:ℝ} (hab:a≤ b) :
    ∑ p∈primeBand Z a b,f p=(∑ p∈Nat.primesLE ⌊(Z:ℝ)^b⌋₊,f p) -
      ∑ p∈Nat.primesLE ⌊(Z:ℝ)^a⌋₊,f p:=by
  have h:Nat.primesLE ⌊(Z:ℝ)^a⌋₊ ⊆ Nat.primesLE ⌊(Z:ℝ)^b⌋₊:=by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hz) hab)),hp.2⟩
  rw [← sum_sdiff_eq_sub h]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext p
  apply Iff.trans _ Finset.mem_sdiff.symm
  simp only [mem_primeBand,Nat.mem_primesLE,
    Nat.le_floor_iff (by positivity : 0≤(Z:ℝ)^a),
    Nat.le_floor_iff (by positivity : 0≤(Z:ℝ)^b),not_and]
  exact ⟨fun h => ⟨⟨h.2.2,h.1⟩,fun hle => (h.2.1.not_ge hle).elim⟩,
    fun h => ⟨h.1.2,lt_of_not_ge (fun he => h.2 he h.1.2),h.1.1⟩⟩
lemma primeBand_limit {a b x:ℝ} (ha : 0 < a) (hab:a≤ b) :
    Tendsto (fun i:ℕ × ℕ => ∑ p∈primeBand i.1 a b,1/(p:ℝ)) (rowFilter x)
      (𝓝 (Real.log b - Real.log a)):=by
  apply ((power_interval ha hab).comp
    (tendsto_natCast_atTop_atTop.comp tendsto_rowFilter)).congr'
  filter_upwards [tendsto_rowFilter.eventually (eventually_ge_atTop 1)] with i hi
  exact (sum_primeBand hi (fun p => 1/(p:ℝ)) hab).symm
private lemma row_block {a b α β γ δ x:ℝ} (ha : 0 < α) (ha' : α≤ a) (hb:b≤β)
    (hγ:x < γ) (hδ : δ < x) (hg : γ≤2) (hd : γ+β-2*α < δ) (ho : 3*β-2*α < δ) :
    Tendsto (fun i:ℕ × ℕ => ∑ p∈primeBand i.1 a b,(1/(p:ℝ))*chi p i.2)
      (rowFilter x) (𝓝 0):=by
  have hc:=exceptional_character 1 (by decide) α β γ δ hg (by norm_num; linarith)
    (by norm_num; linarith)
  have hl:Tendsto (fun Z:ℕ => 1/Real.log Z) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  rw [Metric.tendsto_nhds]
  intro ε he
  refine eventually_powerFilter.mpr ⟨δ,hδ,?_⟩
  filter_upwards [hc,hl.eventually (gt_mem_nhds he),AP.slack hγ,eventually_ge_atTop 1,
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 2)] with Z hc hl hr hz hp
  have hz':(1:ℝ)≤ Z:=by exact_mod_cast hz
  let n:=⌊2*(Z:ℝ)^x⌋₊
  let Q:=primeBand Z a b
  let w:=fun p:ℕ => 1/(p:ℝ)
  have hn:(n:ℝ)≤(Z:ℝ)^γ:=(Nat.floor_le (by positivity)).trans hr
  have hw (p:ℕ) (h:p∈Q):p.Prime ∧ p≠2 ∧ (p:ℝ)≤(Z:ℝ)^β ∧ |w p|≤(Z:ℝ)^(-α):=by
    obtain ⟨h1,h2,h3⟩:=mem_primeBand.mp h
    have h4:=(Real.rpow_le_rpow_of_exponent_le hz' ha').trans_lt h2
    have h5:(2:ℝ) < p:=lt_of_le_of_lt hp h4
    refine ⟨h1,by exact_mod_cast (ne_of_gt h5),
      h3.trans (Real.rpow_le_rpow_of_exponent_le hz' hb),?_⟩
    unfold w
    rw [abs_of_nonneg (by positivity),Real.rpow_neg (by positivity),← one_div]
    exact one_div_le_one_div_of_le (by positivity) h4.le
  let E:=(range n).filter fun i => 1/Real.log Z < |∑ p∈Q,w p * chi p (1+i)|
  refine ⟨E.image (1+·),?_,?_⟩
  · exact (Nat.cast_le.mpr card_image_le).trans (hc 1 n Q w hn hw)
  intro ℓ hℓ hE
  obtain ⟨h₁,_,_,h₂⟩:=AP.mem_window.mp hℓ
  rw [Real.dist_eq,sub_zero]
  apply lt_of_le_of_lt _ hl
  by_contra! hh
  apply hE
  have hle : ℓ≤ n:=Nat.le_floor h₂
  have hpos:=h₁.pos
  refine mem_image.mpr ⟨ℓ-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
  rw [show 1+(ℓ-1) = ℓ by omega]
  exact hh
lemma row_primeBand {a b x:ℝ} (ha : 0 < a) (hab:a≤ b) (hb:b < x) (hx:x≤1) :
    Tendsto (fun i:ℕ × ℕ => ∑ p∈primeBand i.1 a b,(1/(p:ℝ))*chi p i.2)
      (rowFilter x) (𝓝 0):=by
  apply interval_patch hab (fun u v =>
    Tendsto (fun i:ℕ × ℕ => ∑ p∈primeBand i.1 u v,(1/(p:ℝ))*chi p i.2)
      (rowFilter x) (𝓝 0))
  · intro u v w _ huv hvw _ h₁ h₂
    have h:=h₁.add h₂
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [tendsto_rowFilter.eventually (eventually_ge_atTop 1)] with i hi
    rw [sum_primeBand hi _ huv,sum_primeBand hi _ hvw,sum_primeBand hi _ (huv.trans hvw)]
    ring
  · intro t ht
    have ht':=ha.trans_le ht.1
    have ht'':=ht.2.trans_lt hb
    let r:=min t (x-t)/16
    have hr : 0 < r:=by unfold r; positivity
    have h1 : 16*r≤ t:=by unfold r; linarith [min_le_left t (x-t)]
    have h2 : 16*r≤ x-t:=by unfold r; linarith [min_le_right t (x-t)]
    refine ⟨t-r,t+r,by linarith,by linarith,?_⟩
    intro u v _ hu _ hv _
    exact row_block (γ:=x+r) (δ:=x-r) (by linarith) hu hv
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
lemma lower_log_cast {Z p:ℕ} (hz : 1 < (Z:ℝ)) (hp : 0 < (p:ℝ)) {a:ℝ} :
    a≤ Real.log p / Real.log Z ↔ (Z:ℝ)^a≤ p:=by
  have h0 : 0 < (Z:ℝ):=zero_lt_one.trans hz
  rw [le_div_iff₀ (Real.log_pos hz),← Real.log_le_log_iff (Real.rpow_pos_of_pos h0 a) hp,
    Real.log_rpow h0]
lemma upper_log_cast {Z p:ℕ} (hz : 1 < (Z:ℝ)) (hp : 0 < (p:ℝ)) {a:ℝ} :
    Real.log p / Real.log Z≤ a ↔ (p:ℝ)≤(Z:ℝ)^a:=by
  have h0 : 0 < (Z:ℝ):=zero_lt_one.trans hz
  rw [div_le_iff₀ (Real.log_pos hz),← Real.log_le_log_iff hp (Real.rpow_pos_of_pos h0 a),
    Real.log_rpow h0]
end
end A192718.Split.Selberg
end

-- SelectedMass
section
namespace A192718.Split.Selberg
open Filter Finset Shift
open scoped Topology
noncomputable section
lemma selected_chi {x b:ℝ} (hx : 3/10 < x) (hb:b≤2925/10000)
    {Z ℓ p:ℕ} (hz : 1 < (Z:ℝ)) (hℓ : ℓ∈AP.window x Z)
    (hp:p∈selectedPrimes Z ℓ) (hu:(p:ℝ)≤(Z:ℝ)^b) :
    chi p ℓ=1:=by
  obtain ⟨_,hp',_,hs⟩:=mem_selectedPrimes.mp hp
  obtain ⟨hl,_,hl',_⟩:=AP.mem_window.mp hℓ
  have h1:=hu.trans (Real.rpow_le_rpow_of_exponent_le hz.le hb)
  have h2:(p:ℝ) < ℓ :=
    h1.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt hz (by linarith:(2925:ℝ)/10000 < x)).trans_le hl')
  have h3:¬ p ∣ ℓ:=by
    rw [Nat.dvd_prime hl]
    exact not_or.mpr ⟨hp'.ne_one,(show p < ℓ by exact_mod_cast h2).ne⟩
  have hn:(ℓ:ZMod p)≠0:=mt (ZMod.natCast_eq_zero_iff ℓ p).mp h3
  let _:Fact p.Prime:=⟨hp'⟩
  rw [chi_prime,(quadraticChar_one_iff_isSquare hn).mpr (hs.resolve_left h1.not_gt)]
  norm_num
theorem linearMassBound {x:ℝ} (hx : 3/10 < x) (hu:x < 31/100)
    (c k:ℝ) (hck:(c=314/1000 ∧ k=1) ∨ (c=2925/10000 ∧ k=1/2))
    (a b:ℝ) (ha : 0 < a) (hab:a≤ b) (hb:b≤ c)
    (ε:ℝ) (he : 0 < ε) :
    ∀ᶠ i:ℕ × ℕ in rowFilter x,
      (∑ q∈(selectedPrimes i.1 i.2).filter
        (fun q:ℕ => a≤ Real.log q / Real.log i.1 ∧ Real.log q / Real.log i.1≤ b),
        1/(q:ℝ))≤ k * (Real.log b - Real.log a) + ε:=by
  let a':=Real.exp (Real.log a - ε/2)
  have ha' : 0 < a':=Real.exp_pos _
  have ha'':a' < a:=(Real.lt_log_iff_exp_lt ha).mp (by linarith)
  have hlog:Real.log a'=Real.log a - ε/2:=Real.log_exp _
  let S:=fun i:ℕ × ℕ => (selectedPrimes i.1 i.2).filter
      (fun q:ℕ => a≤ Real.log q / Real.log i.1 ∧ Real.log q / Real.log i.1≤ b)
  have hsub (i:ℕ × ℕ) (hz : 1 < (i.1:ℝ)):S i ⊆ primeBand i.1 a' b:=by
    intro q hq
    obtain ⟨hp,h1,h2⟩:=mem_filter.mp hq
    have hprime:=(mem_selectedPrimes.mp hp).2.1
    have hq0 : 0 < (q:ℝ):=by exact_mod_cast hprime.pos
    exact mem_primeBand.mpr ⟨hprime,
      (Real.rpow_lt_rpow_of_exponent_lt hz ha'').trans_le ((lower_log_cast hz hq0).mp h1),
      (upper_log_cast hz hq0).mp h2⟩
  have hfull:=(primeBand_limit (x:=x) ha' (ha''.le.trans hab)).eventually
    (gt_mem_nhds (show Real.log b - Real.log a' < Real.log b - Real.log a + ε by linarith))
  have hz':∀ᶠ i:ℕ × ℕ in rowFilter x,1 < (i.1:ℝ) :=
    (tendsto_natCast_atTop_atTop.comp tendsto_rowFilter).eventually (eventually_gt_atTop 1)
  rcases hck with ⟨_,rfl⟩ | ⟨rfl,rfl⟩
  · filter_upwards [hfull,hz'] with i h hz
    rw [one_mul]
    exact (sum_le_sum_of_subset_of_nonneg (hsub i hz) (fun _ _ _ => by positivity)).trans
      (le_of_lt h)
  · have hc:=(row_primeBand ha' (ha''.le.trans hab) (by linarith:b < x)
      (by linarith:x≤1)).eventually (gt_mem_nhds he)
    filter_upwards [hfull,hz',hc,mem_rowFilter] with i h hz hc hℓ
    let F:=fun p:ℕ => 1/(p:ℝ) + (1/(p:ℝ))*chi p i.2
    have hbound:(∑ p∈S i,F p)≤∑ p∈primeBand i.1 a' b,F p:=by
      apply sum_le_sum_of_subset_of_nonneg (hsub i hz)
      intro p _ _
      unfold F
      have h1:=(abs_le.mp (chi_abs p i.2)).1
      nlinarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0≤1/(p:ℝ))]
    have hsum:(∑ p∈S i,F p)=2*∑ p∈S i,1/(p:ℝ):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      have hh:=selected_chi hx hb hz hℓ (mem_filter.mp hp).1
        (mem_primeBand.mp (hsub i hz hp)).2.2
      unfold F
      rw [hh]
      ring
    rw [hsum] at hbound
    unfold F at hbound
    rw [sum_add_distrib] at hbound
    change (∑ p∈primeBand i.1 a' b,1/(p:ℝ)) < Real.log b - Real.log a + ε at h
    change (∑ p∈primeBand i.1 a' b,(1/(p:ℝ))*chi p i.2) < ε at hc
    change (∑ p∈S i,1/(p:ℝ))≤_
    linarith only [hbound,h,hc]
end
end A192718.Split.Selberg
end

-- InputMass
section
namespace A192718.Split.Selberg
open Finset Filter
theorem quadraticMassBound {x:ℝ} (hx : 3/10 < x) (hu:x < 31/100)
    (c k:ℝ) (hck:(c=314/1000 ∧ k=1) ∨ (c=2925/10000 ∧ k=1/2))
    (a b:ℝ) (ha : 0 < a) (hab:a≤ b) (hb:b≤ c) (ε:ℝ) (he : 0 < ε) :
    ∀ᶠ i in inputFilter x,∀ B:ℕ,(∃ j:ℕ,B=4^j) →
      (∑ q∈(selectedPrimes i.1.1 i.1.2).filter (fun q:ℕ =>
        a≤ Real.log q/Real.log i.1.1 ∧ Real.log q/Real.log i.1.1≤ b),
        ((roots (quad (B*i.2)) q).card:ℝ)/q)≤ k*(Real.log b - Real.log a)+ε:=by
  have hc:c≤314/1000:=by rcases hck with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  filter_upwards [inputMassUpgrade (x:=x) (by linarith) (by linarith) c k hc
    minusWeight minusWeight_abs (linearMassBound hx hu c k hck) a b ha hab hb ε he] with i hi
  intro B hB
  apply le_trans _ hi
  apply le_of_eq
  apply sum_congr rfl
  intro q hq
  obtain ⟨_,hp,ho,_⟩:=mem_selectedPrimes.mp (mem_filter.mp hq).1
  exact root_weight B i.2 q hp ho hB
end A192718.Split.Selberg
end

-- FromFixed
section
namespace A192718.Split.Selberg.Shape
open Filter Finset
noncomputable section
def fixed {ι:Type} (l:Filter ι) (Z : ι → ℕ) (P : ι → Finset ℕ)
    (G:ℕ → Prop) (g : ι → ℕ → ℕ → ℝ):Prop :=
  ∀ c k:ℝ,(c=314/1000 ∧ k=1) ∨ (c=2925/10000 ∧ k=1/2) →
    ∀ a b:ℝ,0 < a → a≤ b → b≤ c → ∀ η:ℝ,0 < η →
      ∀ᶠ i in l,∀ B,G B →
        (∑ p∈P i with a≤ r (Z i) p ∧ r (Z i) p≤ b,g i B p) ≤
          k * (Real.log b - Real.log a) + η
lemma fixed.good {ι:Type} {l:Filter ι} {Z : ι → ℕ} {P : ι → Finset ℕ}
    {G:ℕ → Prop} {g : ι → ℕ → ℕ → ℝ} (h:fixed l Z P G g)
    (hg:∀ i B,G B → ∀ p∈P i,0≤ g i B p) {δ ε:ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ i in l,∀ B,G B → Shape.good (Z i) (P i) (g i B) δ ε:=by
  filter_upwards [uniform_upper hd he (by norm_num:(0:ℝ)≤1/2) (by norm_num) hg
    (h (2925/10000) _ (Or.inr ⟨rfl,rfl⟩)),
    uniform_upper hd he (by norm_num:(0:ℝ)≤1) le_rfl hg
    (h (314/1000) _ (Or.inl ⟨rfl,rfl⟩))] with i h₁ h₂ B hB
  exact ⟨h₁ B hB,h₂ B hB⟩
def linearFixed (x:ℝ):=fixed (rowFilter x) Prod.fst
  (fun i => selectedPrimes i.1 i.2) (fun _ => True) (fun _ _ q => 1/(q:ℝ))
def quadFixed (x:ℝ):=fixed (inputFilter x) (fun i => i.1.1)
  (fun i => selectedPrimes i.1.1 i.1.2) (fun B => ∃ j:ℕ,B=4^j)
  (fun i B q => ((roots (quad (B*i.2)) q).card:ℝ)/q)
theorem linear_of_fixed (shape:target)
    (hl:∀ x:ℝ,3/10 < x → x < 31/100 → linearFixed x):LinearData:=by
  obtain ⟨δ,ε,hd,_,he,hshape⟩:=shape
  intro x hx hu
  change ∀ᶠ i in rowFilter x,primeData i.1 i.2 (fun q => 1/(q:ℝ))
  have h:=fixed.good (hl x hx hu) (by intros; positivity) hd he
  filter_upwards [h,tendsto_rowFilter.eventually hshape] with i hi hz
  apply hz _ _ _ _ _ (hi 0 trivial)
  · intro q hq
    obtain ⟨hq,hp,ho,_⟩:=mem_selectedPrimes.mp hq
    have:=hp.two_le
    exact ⟨hp,by omega,by positivity,div_le_div_of_nonneg_right (by norm_num) (by positivity),hq⟩
  · exact fun _ hp ho hq hs => mem_selectedPrimes.mpr ⟨hq,hp,ho,Or.inr hs⟩
theorem quad_of_fixed (shape:target)
    (hq:∀ x:ℝ,3/10 < x → x < 31/100 → quadFixed x):QuadraticData:=by
  obtain ⟨δ,ε,hd,_,he,hshape⟩:=shape
  intro x hx hu s hs ht
  let K:=⌈(x-3/10)/s⌉₊
  have h:=fixed.good (hq x hx hu) (by intros; positivity) hd he
  have hm:∀ᶠ i in inputFilter x,∀ d:ℕ,(∃ j:ℕ,d=4^j) →
      primeData i.1.1 (d*i.1.2) (fun q => ((roots (quad (d*i.2)) q).card:ℝ)/q):=by
    filter_upwards [h,tendsto_inputFilter_Z.eventually hshape] with i hi hz d hd'
    apply hz _ _ _ _ _ (hi d hd')
    · intro q hmem
      obtain ⟨hbound,hp,ho,_⟩:=mem_selectedPrimes.mp hmem
      have:=hp.two_le
      refine ⟨hp,by omega,by positivity,?_,hbound⟩
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast quadratic_roots (d*i.2) 1 2 q hp
        (fun hdiv => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdiv))
    · intro q hp ho hbound hsq
      exact mem_selectedPrimes.mpr ⟨hbound,hp,ho,Or.inr (square_remove_four d _ q hp ho hd' hsq)⟩
  have hpow:=(tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  suffices ht':∀ᶠ i in rowFilter x,∀ j∈range K,let d:=Ladder.B i.1 x s (Ladder.grade x s K j)
      ∃ X:Finset ℕ,X.card≤⌊Ladder.p i.1 (796/1000-x)⌋₊ ∧
      ∀ t∈Ioc 0 (Ladder.U i.1 x s j),t ∉ X →
        primeData i.1 (d*i.2) (fun q => ((roots (quad (d*t)) q).card:ℝ)/q) from ht'
  filter_upwards [input_exceptions hm,tendsto_rowFilter.eventually (Ladder.Big.eventual hs ht),
    tendsto_rowFilter.eventually (hpow.eventually (eventually_ge_atTop ((4:ℝ)^K)))]
    with i hi hz hk j hj
  obtain ⟨X,hX,hgood⟩:=hi
  refine ⟨X,hX,?_⟩
  intro t hmem hne
  have hle:=(Ladder.cutoff_bounds hz hu (K:=K) hk (mem_range.mp hj).le).2.1
  have hle':=Nat.le_floor (hle.trans (hz.mono (b:=1-x) (by linarith)))
  obtain ⟨hl,hr⟩:=mem_Ioc.mp hmem
  exact hgood t (mem_Ioc.mpr ⟨hl,hr.trans hle'⟩) hne _ ⟨_,rfl⟩
end
end A192718.Split.Selberg.Shape
end

-- SelectedData
section
namespace A192718.Split.Selberg.Shape
open Filter
theorem selected_linear:∀ x:ℝ,3/10 < x → x < 31/100 → linearFixed x:=by
  intro x hx hu c k hc a b ha hab hb ε he
  filter_upwards [linearMassBound hx hu c k hc a b ha hab hb ε he] with i hi _ _
  exact hi
theorem selected_quad:∀ x:ℝ,3/10 < x → x < 31/100 → quadFixed x:=by
  intro x hx hu c k hc a b ha hab hb ε he
  exact quadraticMassBound hx hu c k hc a b ha hab hb ε he
theorem target.linear (h:target):LinearData:=linear_of_fixed h selected_linear
theorem target.quadratic (h:target):QuadraticData:=quad_of_fixed h selected_quad
end A192718.Split.Selberg.Shape
end

-- SmallPrime
section
namespace A192718.Split.Selberg
open Finset Real
noncomputable section
private lemma odds_one {y:ℝ} {m q:ℕ}
    (hm : 0 < m) (hmq:m < q) (hq : 3≤ q) (hy : 0≤ y) (hy':y≤2/q) :
    y / (1-y)≤ y + (12/m - 12/q):=by
  have hm':(0:ℝ) < m:=by exact_mod_cast hm
  have hq':(3:ℝ)≤ q:=by exact_mod_cast hq
  have hmq':(m:ℝ)+1≤ q:=by exact_mod_cast hmq
  have h0:(0:ℝ) < q:=by linarith
  have h1 : 1/3≤1-y:=by
    have:y≤2/(3:ℝ):=hy'.trans (by gcongr)
    linarith
  have h2 : 0 < 1-y:=by linarith
  calc
    _=y + y^2/(1-y):=by field_simp; ring
    _≤ y + (2/(q:ℝ))^2/(1/3):=by gcongr
    _≤_:=by
      gcongr
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hmq' h0.le]
theorem odds_sum_le {S:Finset ℕ} {g:ℕ → ℝ} {m:ℕ} (hm : 0 < m)
    (hg:∀ q∈S,m < q ∧ 3≤ q ∧ 0≤ g q ∧ g q≤2/q) :
    (∑ q∈S,g q / (1-g q))≤(∑ q∈S,g q) + 12/m:=by
  induction S using Finset.induction_on_min generalizing m with
  | empty => simp only [sum_empty,zero_add]; positivity
  | insert q S hq ih =>
    have hn:q ∉ S:=fun h => lt_irrefl q (hq q h)
    obtain ⟨hmq,h3,h0,hb⟩:=hg q (mem_insert_self q S)
    have h:=ih (m:=q) (by omega)
      (fun r hr => ⟨hq r hr,(hg r (mem_insert_of_mem hr)).2⟩)
    rw [sum_insert hn,sum_insert hn]
    linarith [odds_one hm hmq h3 h0 hb]
theorem log_initial_le {A Q:Finset ℕ} {g:ℕ → ℝ}
    (hq:Q ⊆ A) (hg:∀ i∈A,g i < 1) :
    log (∏ i∈Q,(1-g i)) - log (∏ i∈A,(1-g i)) ≤
    ∑ i∈A \ Q,g i / (1-g i):=by
  have hp (i:ℕ) (hi:i∈A) : 0 < 1-g i:=sub_pos.mpr (hg i hi)
  have hw : 0 < ∏ i∈Q,(1-g i):=prod_pos (fun i h => hp i (hq h))
  have hdiff : 0 < ∏ i∈A \ Q,(1-g i):=prod_pos (fun i h => hp i (mem_sdiff.mp h).1)
  rw [← prod_sdiff hq,Real.log_mul hdiff.ne' hw.ne',
    show ∀ x y:ℝ,x - (y + x) = -y by intros; ring,
    Real.log_prod (fun i h => (hp i (mem_sdiff.mp h).1).ne'),← sum_neg_distrib]
  apply sum_le_sum
  intro i hi
  have h:=hp i (mem_sdiff.mp hi).1
  have hn:=Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hn
  refine hn.trans (le_of_eq ?_)
  field_simp
  ring
theorem early_product {A Q:Finset ℕ} {g:ℕ → ℝ} {x:ℝ} (hq:Q ⊆ A)
    (hg:∀ i∈A,g i < 1) (hx : 0 < x)
    (hs:(∑ i∈A \ Q,g i / (1-g i))≤(1/2)*Real.log (1/x)+1/10000) :
    (∏ i∈Q,(1-g i)) * Real.sqrt x≤104/100*(∏ i∈A,(1-g i)):=by
  have hw : 0 < ∏ i∈Q,(1-g i):=prod_pos (fun i h => sub_pos.mpr (hg i (hq h)))
  have ha : 0 < ∏ i∈A,(1-g i):=prod_pos (fun i h => sub_pos.mpr (hg i h))
  have hh:=(log_initial_le hq hg).trans hs
  rw [one_div x,log_inv] at hh
  have ht:=log_le_sub_one_of_pos (by norm_num:(0:ℝ) < (104/100:ℝ)⁻¹)
  rw [log_inv] at ht
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul hw.ne' (by positivity),
    log_mul (by norm_num) ha.ne',Real.log_sqrt hx.le]
  linarith
private lemma interval_estimate {B:Finset ℕ} {g:ℕ → ℝ} {p n:ℕ}
    (hp:p.Prime) (hpn:p≤ n)
    (hg:∀ q∈B,q.Prime ∧ p≤ q ∧ q≤ n ∧ g q≤2/q) :
    (∑ q∈B,g q)≤2/p + 2 * ((∑ q∈Nat.primesLE n,1/(q:ℝ)) -
      (∑ q∈Nat.primesLE p,1/(q:ℝ))):=by
  let D:=Nat.primesLE n \ Nat.primesLE p
  have hh:Nat.primesLE p ⊆ Nat.primesLE n:=by
    intro q hq
    obtain ⟨hle,hpr⟩:=Nat.mem_primesLE.mp hq
    exact Nat.mem_primesLE.mpr ⟨hle.trans hpn,hpr⟩
  have hb:B ⊆ insert p D:=by
    intro q hq
    obtain ⟨hpr,hlo,hhi,_⟩:=hg q hq
    rcases hlo.eq_or_lt with h|h
    · exact mem_insert.mpr (Or.inl h.symm)
    exact mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hhi,hpr⟩,
      fun ht => (not_le_of_gt h) (Nat.mem_primesLE.mp ht).1⟩))
  have hn:p ∉ D:=fun h => (mem_sdiff.mp h).2 (Nat.mem_primesLE.mpr ⟨le_rfl,hp⟩)
  calc
    _≤∑ q∈B,2/(q:ℝ):=sum_le_sum (fun q hq => (hg q hq).2.2.2)
    _≤∑ q∈insert p D,2/(q:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hb (by intros; positivity)
    _ = _:=by
      rw [sum_insert hn,← sum_sdiff_eq_sub hh,mul_sum]
      apply congrArg (2/(p:ℝ) + ·)
      exact sum_congr rfl (fun q hq => by ring)
theorem small_product:∃ C:ℝ,1≤ C ∧ ∀ (A:Finset ℕ) (g:ℕ → ℝ) (p:ℕ) (L x:ℝ),
    (∀ q∈A,q.Prime ∧ 3≤ q ∧ 0≤ g q ∧ g q≤2/q ∧ Real.log q≤ L) →
    p∈A → 0 < L → 0 < x → Real.log p=x*L →
    (∏ i∈A.filter (· < p),(1-g i)) * x^2≤ C * ∏ i∈A,(1-g i):=by
  obtain ⟨K,hK⟩:=mertens_interval
  let c:=14 + 2 * (|K| / Real.log 2)
  have hl2 : 0 < Real.log 2:=Real.log_pos (by norm_num)
  have hc : 0≤ c:=by unfold c; positivity
  refine ⟨Real.exp c,Real.one_le_exp_iff.mpr hc,?_⟩
  intro A g p L x hg hpa hL hx hpx
  let Q:=A.filter (· < p)
  have hQ:Q ⊆ A:=filter_subset _ _
  let D:=A \ Q
  let n:=A.max' ⟨p,hpa⟩
  have hn:n∈A:=max'_mem _ _
  have hm (q:ℕ) (hq:q∈A):q≤ n:=le_max' _ _ hq
  have hpn:=hm p hpa
  have hp:=(hg p hpa).1
  have hp2:=hp.two_le
  have hgt (q:ℕ) (hq:q∈A):g q < 1:=by
    obtain ⟨_,h3,_,hle,_⟩:=hg q hq
    have h:(3:ℝ)≤ q:=by exact_mod_cast h3
    exact hle.trans_lt (by rw [div_lt_iff₀ (by linarith:(0:ℝ)<q)]; linarith)
  have hd (q:ℕ) (hq:q∈D):q∈A ∧ p≤ q:=by
    obtain ⟨ha,hb⟩:=mem_sdiff.mp hq
    exact ⟨ha,le_of_not_gt fun h => hb (mem_filter.mpr ⟨ha,h⟩)⟩
  have h₁:=log_initial_le hQ hgt
  have h₂:=odds_sum_le (S:=D) (g:=g) (m:=1) (by decide) (by
    intro q hq
    obtain ⟨_,h3,h0,hg',_⟩:=hg q (hd q hq).1
    exact ⟨by omega,h3,h0,hg'⟩)
  have h₃:=interval_estimate (B:=D) (g:=g) hp hpn (by
    intro q hq
    obtain ⟨ha,hle⟩:=hd q hq
    obtain ⟨hpr,_,_,hu,_⟩:=hg q ha
    exact ⟨hpr,hle,hm q ha,hu⟩)
  have hp':(2:ℝ)≤ p:=by exact_mod_cast hp2
  have hn':(2:ℝ)≤ n:=by exact_mod_cast hp2.trans hpn
  have hp₀:(0:ℝ) < p:=by linarith
  have ht:K / log p≤|K| / log 2:=by
    have hu:=log_le_log (by norm_num) hp'
    exact (div_le_div_of_nonneg_right (le_abs_self K) (hl2.le.trans hu)).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hl2 hu)
  have h₄:=((abs_le.mp (hK _ _ hp2 hpn)).2).trans ht
  unfold primeRemainder at h₄
  have h₅:log (log n)≤ log L :=
    log_le_log (log_pos (by linarith:(1:ℝ)<n)) (hg n hn).2.2.2.2
  have h₆:log (log p)=log x + log L:=by rw [hpx,log_mul hx.ne' hL.ne']
  have h₇:(2:ℝ)/p≤2:=by rw [div_le_iff₀ hp₀]; linarith
  have hw : 0 < ∏ i∈Q,(1-g i):=prod_pos (fun i h => sub_pos.mpr (hgt i (hQ h)))
  have ha : 0 < ∏ i∈A,(1-g i):=prod_pos (fun i h => sub_pos.mpr (hgt i h))
  change (∏ i∈Q,(1-g i)) * x^2≤_
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul hw.ne' (by positivity),
    log_mul (by positivity) ha.ne',Real.log_pow,Real.log_exp]
  have h:=(h₁.trans h₂).trans (add_le_add_left h₃ _)
  unfold c
  norm_num at h h₄ ⊢
  linarith only [h,h₄,h₅,h₆,h₇]
theorem early_cutoff:∃ ε:ℝ,0 < ε ∧ ∀ (A:Finset ℕ) (g:ℕ → ℝ) (p:ℕ) (R L x:ℝ),
    (∀ q∈A,q.Prime ∧ 3≤ q ∧ 0≤ g q ∧ g q≤2/q ∧ Real.log q≤ L) →
    p∈A → 0 < L → 0 < x → x≤ε → Real.log p=x*L → (2-x/2)*L≤ R →
    earlyLocal (A.filter (· < p)) g R L x (∏ i∈A.filter (· < p),(1-g i))
      (∏ i∈A,(1-g i)):=by
  obtain ⟨C,hc,h⟩:=small_product
  have hC : 0 < C:=by linarith
  refine ⟨1/(8*Real.exp 1 + 15360*C),by positivity,?_⟩
  intro A g p R L x hg hp hL hx hx' hlog hr
  refine early_small _ _ p R L x _ _ C (hg p hp).1.pos hL hx hc
    ((le_div_iff₀ (by positivity)).mp hx') hlog hr ?_ (h A g p L x hg hp hL hx hlog)
  intro q hq
  obtain ⟨ha,hq'⟩:=mem_filter.mp hq
  obtain ⟨hpr,_,h0,hg',_⟩:=hg q ha
  exact ⟨hpr,hq'.le,h0,hg'⟩
end
end A192718.Split.Selberg
end

-- SmallPrimeFinish
section
namespace A192718.Split.Selberg.Shape
open Finset Filter
theorem finish:∀ᶠ Z:ℕ in atTop,∀ (N:ℕ) (P A:Finset ℕ)
    (Q:ℕ → Finset ℕ) (g:ℕ → ℝ),
    (∀ q∈P,q.Prime ∧ 3≤ q ∧ 0≤ g q ∧ g q≤2/q ∧ (q:ℝ)≤(Z:ℝ)^(314/1000:ℝ)) →
    (∀ q:ℕ,q.Prime → q≠2 → (q:ℝ)≤(Z:ℝ)^(314/1000:ℝ) → IsSquare (N:ZMod q) → q∈P) →
    (∀ q∈P,∀ a∈Q q,a∈P ∧ a < q) →
    A ⊆ P → localMoments P A Q g (fun q => (45/100 * Real.log Z - Real.log q)/2) →
    primeData Z N g:=by
  filter_upwards [AP.slack (show (313:ℝ)/1000 < 314/1000 by norm_num),
    eventually_ge_atTop 1] with Z hs hz
  intro N P A Q g hP hN hQ hA hm
  have hz1:(1:ℝ)≤ Z:=by exact_mod_cast hz
  have hz0:(0:ℝ) < Z:=by linarith
  have hlo : 1≤(Z:ℝ)^(313/1000:ℝ):=Real.one_le_rpow hz1 (by norm_num)
  let z:=⌊(Z:ℝ)^(314/1000:ℝ)⌋₊
  have hu:(z:ℝ)≤(Z:ℝ)^(314/1000:ℝ):=Nat.floor_le (by positivity)
  have hl:(Z:ℝ)^(313/1000:ℝ)≤ z:=by
    have h:(Z:ℝ)^(314/1000:ℝ) < (z:ℝ)+1:=Nat.lt_floor_add_one _
    linarith
  refine ⟨z,(Z:ℝ)^(45/100:ℝ),P,A,Q,hl,by positivity,le_rfl,?_,?_,hQ,hA,?_⟩
  · intro q hq
    obtain ⟨hp,hq3,_,_,hle⟩:=hP q hq
    exact ⟨hp,by omega,hle.trans (Real.rpow_le_rpow_of_exponent_le hz1 (by norm_num))⟩
  · intro q hp hq2 hqz
    exact hN q hp hq2 ((Nat.cast_le.mpr hqz).trans hu)
  · simpa only [Real.log_rpow hz0] using hm
end A192718.Split.Selberg.Shape
end

-- ShapeAbel
section
namespace A192718.Split.Selberg.Shape
open Finset Real
noncomputable section
private lemma log_support {a b:ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * log (b/a)≤ b-a:=by
  have h:=log_le_sub_one_of_pos (div_pos hb ha)
  rw [le_sub_iff_add_le,le_div_iff₀ ha] at h
  linarith
private lemma smooth (S:Finset ℕ) (g y:ℕ → ℝ) {a b k ε:ℝ}
    (ha : 0 < a) (hab:a≤ b) (hk : 0≤ k) (he : 0≤ε)
    (hy:∀ q∈S,0≤ g q ∧ a≤ y q ∧ y q≤ b)
    (hu:∀ q∈S,(∑ p∈S with y q≤ y p,g p)≤ k * log (b/y q) + ε) :
    (∑ q∈S,g q * y q) + (k * log (b/a) + ε - ∑ q∈S,g q) * a ≤
      k*(b-a) + ε*b:=by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    have hb:=ha.trans_le hab
    by_cases hn:S.Nonempty
    · obtain ⟨q,hq,hm⟩:=S.exists_min_image y hn
      have hay:=(hy q hq).2.1
      have hyq:=ha.trans_le hay
      have hs:=erase_subset q S
      have hi:=ih (S.erase q) (erase_ssubset hq) hyq (hy q hq).2.2
        (fun p hp => ⟨(hy p (hs hp)).1,hm p (hs hp),(hy p (hs hp)).2.2⟩)
        (fun p hp => le_trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs)
            (fun i hi _ => (hy i (mem_filter.mp hi).1).1)) (hu p (hs hp)))
      have hw:=hu q hq
      rw [filter_true_of_mem hm] at hw
      have hh:=mul_le_mul_of_nonneg_left hay (sub_nonneg.mpr hw)
      have hd:=mul_le_mul_of_nonneg_left (log_support ha hyq) hk
      rw [← add_sum_erase S g hq] at hh ⊢
      rw [← add_sum_erase S _ hq]
      rw [log_div hb.ne' ha.ne']
      rw [log_div hb.ne' hyq.ne'] at hh hi
      rw [log_div hyq.ne' ha.ne'] at hd
      linarith only [hd,hh,hi]
    · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,sum_empty]
      linarith only [mul_le_mul_of_nonneg_left (log_support ha hb) hk,
        mul_le_mul_of_nonneg_left hab he]
theorem weighted (S:Finset ℕ) (g y:ℕ → ℝ) {a b k ε:ℝ}
    (ha : 0 < a) (hab:a≤ b) (hk : 0≤ k) (he : 0≤ε)
    (hy:∀ q∈S,0≤ g q ∧ a≤ y q ∧ y q≤ b)
    (hu:∀ q∈S,(∑ p∈S with y q≤ y p,g p)≤ k * log (b/y q) + ε) :
    (∑ q∈S,g q * y q)≤(k+ε)*b:=by
  by_cases hn:S.Nonempty
  · obtain ⟨q,hq,hm⟩:=S.exists_min_image y hn
    have hyq:=ha.trans_le (hy q hq).2.1
    have hh:=smooth S g y hyq (hy q hq).2.2 hk he
      (fun p hp => ⟨(hy p hp).1,hm p hp,(hy p hp).2.2⟩) hu
    have hw:=hu q hq
    rw [filter_true_of_mem hm] at hw
    linarith only [hh,mul_nonneg (sub_nonneg.mpr hw) hyq.le,mul_nonneg hk hyq.le]
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    exact mul_nonneg (add_nonneg hk he) (ha.le.trans hab)
end
end A192718.Split.Selberg.Shape
end

-- ShapeMom
section
namespace A192718.Split.Selberg.Shape
open Finset Real
noncomputable section
structure Regular (Z:ℕ) (P:Finset ℕ) (g:ℕ → ℝ) (δ:ℝ):Prop where
  hZ : 1 < (Z:ℝ)
  hd : 0 < δ
  small : 1000000*δ≤1/100
  big:log 1000000 < δ * log Z
  hp:∀ q∈P,q.Prime ∧ 3≤ q ∧ 0≤ g q ∧ g q≤2/q ∧ (q:ℝ)≤(Z:ℝ)^(314/1000:ℝ)
  huv:good Z P g δ (1/1000000)
namespace Regular
variable {Z:ℕ} {P:Finset ℕ} {g:ℕ → ℝ} {δ:ℝ} (h:Regular Z P g δ)
include h
lemma lz : 0 < log Z:=log_pos h.hZ
lemma mul (p:ℕ):r Z p * log Z=log p :=
  div_mul_cancel₀ _ h.lz.ne'
lemma rpos {p:ℕ} (hp:p∈P) : 0 < r Z p:=by
  have ht:=(h.hp p hp).1.one_lt
  exact div_pos (log_pos (by exact_mod_cast ht)) h.lz
lemma rle {p:ℕ} (hp:p∈P):r Z p≤314/1000:=by
  have hz:(0:ℝ) < Z:=by linarith [h.hZ]
  have ht:(0:ℝ) < p:=by exact_mod_cast (h.hp p hp).1.pos
  have hl:=log_le_log ht (h.hp p hp).2.2.2.2
  rw [log_rpow hz] at hl
  exact (div_le_iff₀ h.lz).mpr hl
lemma glt {p:ℕ} (hp:p∈P):g p < 1:=by
  have hp3:(3:ℝ)≤ p:=by exact_mod_cast (h.hp p hp).2.1
  apply lt_of_le_of_lt (h.hp p hp).2.2.2.1
  rw [div_lt_iff₀ (by linarith:(0:ℝ) < p)]
  linarith
lemma bound {S:Finset ℕ} {a b k c:ℝ} (hh:upper Z P g δ (1/1000000) k c)
    (ha : δ≤ a) (hab:a≤ b) (hb:b≤ c)
    (hs:∀ p∈S,p∈P ∧ a≤ r Z p ∧ r Z p≤ b) :
    ∑ p∈S,g p≤ k * log (b/a) + 1/1000000:=by
  apply le_trans _ (hh a b ha hab hb)
  exact sum_le_sum_of_subset_of_nonneg (fun p hp => mem_filter.mpr (hs p hp))
    (fun i hi _ => (h.hp i (mem_filter.mp hi).1).2.2.1)
lemma low {S:Finset ℕ} (hs:∀ p∈S,p∈P ∧ r Z p≤δ) :
    (∑ p∈S,g p * r Z p)≤4*δ:=by
  by_cases hn:S.Nonempty
  · obtain ⟨q,hq,hm⟩:=S.exists_max_image id hn
    have hq':=(h.hp q (hs q hq).1).1.pos
    have ht:=weighted_primes_le q hq' S
      (fun i hi => ⟨(h.hp i (hs i hi).1).1,hm i hi⟩)
    apply le_of_mul_le_mul_right _ h.lz
    rw [sum_mul]
    calc
      _≤∑ i∈S,2*(log i/i):=by
        apply sum_le_sum
        intro i hi
        have hp:=hs i hi
        rw [mul_assoc,h.mul]
        have h1:(1:ℝ) < i:=by exact_mod_cast (h.hp i hp.1).1.one_lt
        apply (mul_le_mul_of_nonneg_right (h.hp i hp.1).2.2.2.1 (log_pos h1).le).trans
        exact le_of_eq (by ring)
      _≤_:=by
        rw [← mul_sum,← h.mul q] at *
        linarith only [ht,mul_le_mul_of_nonneg_right (hs q hq).2 h.lz.le]
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    linarith [h.hd]
lemma high {S:Finset ℕ} {b:ℝ} (hb : δ≤ b) (hb':b≤2925/10000)
    (hs:∀ p∈S,p∈P ∧ δ≤ r Z p ∧ r Z p≤ b) :
    (∑ p∈S,g p * r Z p)≤(1/2 + 1/1000000)*b ∧
    (∑ p∈S,g p * (r Z p)^2)≤(1/4 + 1/1000000)*b^2:=by
  constructor
  · apply weighted S g (r Z) h.hd hb (by norm_num) (by norm_num)
      (fun p hp => ⟨(h.hp p (hs p hp).1).2.2.1,(hs p hp).2⟩)
    intro q hq
    apply h.bound h.huv.1 (hs q hq).2.1 (hs q hq).2.2 hb'
    intro p hp
    obtain ⟨ht,hle⟩:=mem_filter.mp hp
    exact ⟨(hs p ht).1,hle,(hs p ht).2.2⟩
  · apply weighted S g (fun p => (r Z p)^2) (pow_pos h.hd 2)
      (pow_le_pow_left₀ h.hd.le hb 2) (by norm_num) (by norm_num)
    · intro p hp
      obtain ⟨hm,hl,hu⟩:=hs p hp
      exact ⟨(h.hp p hm).2.2.1,pow_le_pow_left₀ h.hd.le hl 2,
        pow_le_pow_left₀ (h.rpos hm).le hu 2⟩
    intro q hq
    rw [← div_pow,log_pow]
    push_cast
    rw [show (1:ℝ)/4*(2*log (b/r Z q))=1/2*log (b/r Z q) by ring]
    apply h.bound h.huv.1 (hs q hq).2.1 (hs q hq).2.2 hb'
    intro p hp
    obtain ⟨ht,hle⟩:=mem_filter.mp hp
    have hpos:=h.rpos (hs p ht).1
    exact ⟨(hs p ht).1,by nlinarith only [hle,hpos],(hs p ht).2.2⟩
end Regular
end
end A192718.Split.Selberg.Shape
end

-- ShapePrefix
section
namespace A192718.Split.Selberg.Shape.Regular
open Finset Real
variable {Z:ℕ} {P:Finset ℕ} {g:ℕ → ℝ} {δ:ℝ} (h:Regular Z P g δ)
include h
lemma moments {S:Finset ℕ} {b:ℝ} (hb : 1000000*δ≤ b)
    (hu:b≤2925/10000) (hs:∀ p∈S,p∈P ∧ r Z p≤ b) :
    (∑ p∈S,g p * r Z p)≤50001/100000*b ∧
    (∑ p∈S,g p * (r Z p)^2)≤25001/100000*b^2:=by
  have hb' : δ≤ b:=by linarith [h.hd]
  have hb0:=h.hd.trans_le hb'
  obtain ⟨h1,h2⟩:=h.high (S:=S.filter (fun p => δ≤ r Z p)) hb' hu (by
    intro p hp
    obtain ⟨hm,hl⟩:=mem_filter.mp hp
    exact ⟨(hs p hm).1,hl,(hs p hm).2⟩)
  let T:=S.filter fun p => ¬ δ≤ r Z p
  have h3:=h.low (S:=T) (by
    intro p hp
    obtain ⟨hm,hl⟩:=mem_filter.mp hp
    exact ⟨(hs p hm).1,le_of_not_ge hl⟩)
  have h4:(∑ p∈T,g p * (r Z p)^2)≤4*δ*b:=by
    apply le_trans _ (mul_le_mul_of_nonneg_right h3 hb0.le)
    rw [sum_mul]
    apply sum_le_sum
    intro p hp
    obtain ⟨hm,hu⟩:=hs p (mem_filter.mp hp).1
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hu (mul_nonneg (h.hp p hm).2.2.1 (h.rpos hm).le)
  constructor
  · rw [← sum_filter_add_sum_filter_not S (fun p => δ≤ r Z p)]
    linarith only [h1,h3,hb,hb0]
  · rw [← sum_filter_add_sum_filter_not S (fun p => δ≤ r Z p)]
    linarith only [h2,h4,mul_le_mul_of_nonneg_right hb hb0.le,sq_nonneg b]
lemma prefixMoments {S:Finset ℕ} {b:ℝ} (hb : 1000000*δ≤ b)
    (hu:b≤2925/10000) (hs:∀ p∈S,p∈P ∧ r Z p≤ b) :
    (∑ p∈S,log p * g p)≤50001/100000*(b*log Z) ∧
    (∑ p∈S,(log p)^2*(g p*(1-g p)))≤25001/100000*(b*log Z)^2:=by
  obtain ⟨h1,h2⟩:=h.moments hb hu hs
  constructor
  · rw [← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right h1 h.lz.le)
    rw [sum_mul]
    exact le_of_eq (sum_congr rfl fun i _ => by rw [mul_assoc,h.mul,mul_comm])
  · rw [mul_pow,← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
    rw [sum_mul]
    apply sum_le_sum
    intro p hp
    have hg:=(h.hp p (hs p hp).1).2.2.1
    rw [mul_assoc (g p),← mul_pow,h.mul,mul_comm (g p) ((log p)^2)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (g p)]:g p*(1-g p)≤ g p) (sq_nonneg (log p))
end A192718.Split.Selberg.Shape.Regular
end

-- ShapeLate
section
namespace A192718.Split.Selberg.Shape
open Finset Real
noncomputable section
def a:ℝ:=1125/10000
def s:ℝ:=45/100
def L (Z:ℕ):=a * log Z
def x (Z p:ℕ):=r Z p / a
def t (Z p:ℕ):=sqrt (1 - r Z p / s)
def u (Z p:ℕ):=(s - r Z p) / 3
def R (Z p:ℕ):=(s * log Z - log p)/2
def inverse (v:ℝ):=s*(1-v^2)
def A (Z:ℕ) (P:Finset ℕ):=P.filter fun q => r Z q≤ a
def Q (Z:ℕ) (P:Finset ℕ) (q:ℕ) :=
  if q∈A Z P then (A Z P).filter (· < q)
  else (A Z P).filter fun p => r Z p < u Z q
private lemma inv_log (v:ℝ) (h : 0≤ v) (h':v < 1) :
    log (inverse v)=log s - Late.L v:=by
  have h₀ : 0 < s:=by unfold s; norm_num
  rw [show inverse v=s*((1+v)*(1-v)) by unfold inverse; ring,
    log_mul h₀.ne' (by positivity),log_mul (by linarith) (by linarith)]
  unfold Late.L
  ring
namespace Regular
variable {Z:ℕ} {P:Finset ℕ} {g:ℕ → ℝ} {δ:ℝ} (h:Regular Z P g δ)
include h
lemma t_sq {p:ℕ} (hp:p∈P):(t Z p)^2=1-r Z p/s:=by
  have hr:=h.rle hp
  unfold t s
  apply sq_sqrt
  linarith
lemma t_eq {p:ℕ} (hp:p∈P):inverse (t Z p)=r Z p:=by
  unfold inverse
  rw [h.t_sq hp]
  unfold s
  ring
lemma late {p:ℕ} (hp:p∈P \ A Z P) :
    a < r Z p ∧ Late.lo≤ t Z p ∧ t Z p≤ Late.hi ∧
    1000000*δ≤ u Z p ∧ u Z p≤ a:=by
  obtain ⟨hm,hn⟩:=mem_sdiff.mp hp
  have hl:a < r Z p:=lt_of_not_ge (fun hle => hn (mem_filter.mpr ⟨hm,hle⟩))
  have hu:=h.rle hm
  have he:=h.t_sq hm
  have ht : 0≤ t Z p:=sqrt_nonneg _
  unfold u a s Late.lo Late.hi at *
  refine ⟨hl,?_,?_,?_,?_⟩
  · nlinarith only [he,hu,ht]
  · nlinarith only [he,hl,ht]
  · linarith only [hu,h.small]
  · linarith only [hl]
private lemma dens (S:Finset ℕ) {l b k c:ℝ}
    (hl : 0≤ l) (_hlb:l≤ b) (hb:b≤ Late.hi) (hk : 0≤ k)
    (hu:upper Z P g δ (1/1000000) k c)
    (hs:∀ p∈S,p∈P ∧ l≤ t Z p ∧ t Z p≤ b ∧ r Z p≤ c) :
    Late.density S g (t Z) l b k:=by
  refine ⟨fun p hp => ⟨(h.hp p (hs p hp).1).2.2.1,(hs p hp).2.1,(hs p hp).2.2.1⟩,?_⟩
  intro v hv
  have hv0:=hl.trans hv.1
  have hv1:=hv.2.trans hb
  have hv':v < 1:=by unfold Late.hi at hv1; linarith
  have hl':=lt_of_le_of_lt hv.1 hv'
  have hvδ : δ≤ inverse v:=by
    unfold inverse s
    unfold Late.hi at hv1
    nlinarith only [hv0,hv1,h.small]
  have hvℓ:inverse v≤ inverse l:=by
    unfold inverse s
    nlinarith only [hl,hv.1]
  have av:=h.hd.trans_le hvδ
  have al:=av.trans_le hvℓ
  unfold Late.cap
  rw [show Late.L v - Late.L l=log (inverse l / inverse v) by
    rw [log_div al.ne' av.ne',inv_log l hl hl',inv_log v hv0 hv']; ring]
  let T:=S.filter fun p => t Z p≤ v
  have he (p:ℕ) (hp:p∈T) :
      p∈P ∧ inverse v≤ r Z p ∧ r Z p≤ min c (inverse l):=by
    obtain ⟨hm,ht⟩:=mem_filter.mp hp
    obtain ⟨hpp,h1,_,h2⟩:=hs p hm
    refine ⟨hpp,?_,le_min h2 ?_⟩
    · rw [← h.t_eq hpp]
      unfold inverse s
      nlinarith only [hl,h1,ht]
    · rw [← h.t_eq hpp]
      unfold inverse s
      nlinarith only [hl,h1]
  by_cases hn:T.Nonempty
  · obtain ⟨p,hp⟩:=hn
    have hm:=((he p hp).2.1.trans (he p hp).2.2)
    apply (h.bound hu hvδ hm (min_le_left _ _) he).trans
    have hle:=log_le_log (div_pos (av.trans_le hm) av)
      (div_le_div_of_nonneg_right (min_le_right c (inverse l)) av.le)
    exact add_le_add (mul_le_mul_of_nonneg_left hle hk) (by norm_num)
  · change (∑ p∈T,g p)≤_
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    exact add_nonneg (mul_nonneg hk (log_nonneg ((one_le_div av).mpr hvℓ))) (by norm_num)
theorem densities :
    ∃ U V:Finset ℕ,P \ A Z P=U ∪ V ∧ Disjoint U V ∧
      Late.density U g (t Z) Late.lo Late.mid 1 ∧ Late.density V g (t Z) Late.mid Late.hi (1/2):=by
  let S:=P \ A Z P
  let f:=fun p => t Z p≤ Late.mid
  refine ⟨S.filter f,S.filter (fun p => ¬ f p),(filter_union_filter_not_eq f S).symm,
    disjoint_left.mpr (fun _ h₁ h₂ => (mem_filter.mp h₂).2 (mem_filter.mp h₁).2),?_,?_⟩
  · apply h.dens _ (by unfold Late.lo; norm_num) (by unfold Late.lo Late.mid; norm_num)
      (by unfold Late.mid Late.hi; norm_num) (by norm_num) h.huv.2
    intro p hp
    obtain ⟨hm,ht⟩:=mem_filter.mp hp
    have hp':=(mem_sdiff.mp hm).1
    exact ⟨hp',(h.late hm).2.1,ht,h.rle hp'⟩
  · apply h.dens _ (by unfold Late.mid; norm_num) (by unfold Late.mid Late.hi; norm_num)
      le_rfl (by norm_num) h.huv.1
    intro p hp
    obtain ⟨hm,ht⟩:=mem_filter.mp hp
    have hp':=(mem_sdiff.mp hm).1
    have ht':Late.mid≤ t Z p:=le_of_not_ge ht
    refine ⟨hp',ht',(h.late hm).2.2.1,?_⟩
    have he:=h.t_sq hp'
    unfold s at he
    unfold Late.mid at ht'
    nlinarith only [he,ht']
end Regular
end
end A192718.Split.Selberg.Shape
end

-- ShapeOdds
section
namespace A192718.Split.Selberg.Shape.Regular
open Finset Real
theorem odds {Z:ℕ} {P:Finset ℕ} {g:ℕ → ℝ} {δ:ℝ} (h:Regular Z P g δ)
    {S:Finset ℕ} {w b:ℝ}
    (hw : 1000000*δ≤ w) (hw':w≤ b) (hb:b≤2925/10000)
    (hs:∀ q∈S,q∈P ∧ w≤ r Z q ∧ r Z q≤ b) :
    (∑ i∈S,g i / (1-g i))≤1/2 * log (b/w) + 1/10000:=by
  have hd : δ≤ w:=by linarith [h.hd]
  have ht:=h.bound h.huv.1 hd hw' hb hs
  apply le_trans (odds_sum_le (m:=1000000) (by norm_num) ?_)
  · push_cast
    linarith
  intro q hq
  obtain ⟨hm,hl,_⟩:=hs q hq
  obtain ⟨_,h3,hg,hg',_⟩:=h.hp q hm
  refine ⟨?_,h3,hg,hg'⟩
  have hlog:log (1000000:ℝ) < log q:=by
    rw [← h.mul]
    exact h.big.trans_le (mul_le_mul_of_nonneg_right (hd.trans hl) h.lz.le)
  have hq' : 0 < (q:ℝ):=by exact_mod_cast (h.hp q hm).1.pos
  exact_mod_cast (log_lt_log_iff (by norm_num) hq').mp hlog
end A192718.Split.Selberg.Shape.Regular
end

-- ShapeBounds
section
namespace A192718.Split.Selberg.Shape
open Finset Real
noncomputable section
lemma apos : 0 < a:=by unfold a; norm_num
lemma ale:a≤2925/10000:=by unfold a; norm_num
private lemma margin {v:ℝ} (hv : 0 < v) :
    1/2 * log ((3/4)/(v^2)) + 1/10000≤ log ((8662/10000)/v):=by
  have hh:=log_le_sub_one_of_pos (show (0:ℝ) < (3/4)/(8662/10000)^2 by norm_num)
  rw [log_div (by norm_num) (by norm_num),log_pow] at hh
  rw [log_div (by norm_num) (by positivity),log_pow,log_div (by norm_num) hv.ne']
  push_cast at hh ⊢
  linarith
namespace Regular
variable {Z:ℕ} {P:Finset ℕ} {g:ℕ → ℝ} {δ:ℝ} (h:Regular Z P g δ)
include h
lemma lp : 0 < L Z:=mul_pos apos h.lz
lemma xp {p:ℕ} (hp:p∈A Z P) : 0 < x Z p ∧ x Z p≤1:=by
  obtain ⟨hm,hl⟩:=mem_filter.mp hp
  exact ⟨div_pos (h.rpos hm) apos,(div_le_one apos).mpr hl⟩
lemma xL (p:ℕ):log p=x Z p * L Z:=by
  unfold x L
  rw [← mul_assoc,div_mul_cancel₀ _ apos.ne',h.mul]
lemma threshold (p:ℕ):(2-x Z p/2)*L Z≤ R Z p:=by
  unfold R
  rw [h.xL p]
  unfold L s a
  exact le_of_eq (by ring)
lemma rmono {p q:ℕ} (hp:p∈P) (hle:p≤ q):r Z p≤ r Z q :=
  div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast (h.hp p hp).1.pos)
    (Nat.cast_le.mpr hle)) h.lz.le
lemma qvalid:∀ p∈P,∀ q∈Q Z P p,q∈P ∧ q < p:=by
  intro p hp q hq
  unfold Q at hq
  split at hq
  · obtain ⟨hq,hle⟩:=mem_filter.mp hq
    exact ⟨(mem_filter.mp hq).1,hle⟩
  · next hn =>
      have hl:=(h.late (mem_sdiff.mpr ⟨hp,hn⟩)).1
      obtain ⟨hq,_⟩:=mem_filter.mp hq
      obtain ⟨hm,ha⟩:=mem_filter.mp hq
      exact ⟨hm,lt_of_not_ge fun he => (not_le.mpr hl) ((h.rmono hp he).trans ha)⟩
lemma late_tail {p:ℕ} (hp:p∈P \ A Z P) :
    (∑ i∈A Z P \ Q Z P p,g i / (1-g i))≤ log ((8662/10000)/t Z p):=by
  obtain ⟨hm,hn⟩:=mem_sdiff.mp hp
  obtain ⟨_,hl,_,hu,ha⟩:=h.late hp
  apply le_trans (h.odds hu ha ale ?_)
  · have ht : 0 < t Z p:=lt_of_lt_of_le (by unfold Late.lo; norm_num) hl
    have he:u Z p=(s/3)*(t Z p)^2:=by
      rw [h.t_sq hm]
      unfold u s
      ring
    rw [show a / u Z p=(3/4) / (t Z p)^2 by
      rw [he]
      unfold a s
      field_simp
      ring]
    exact margin ht
  intro q hq
  obtain ⟨hq,hne⟩:=mem_sdiff.mp hq
  have hw:u Z p≤ r Z q:=le_of_not_gt fun hle =>
    hne (by rw [Q,if_neg hn]; exact mem_filter.mpr ⟨hq,hle⟩)
  exact ⟨(mem_filter.mp hq).1,hw,(mem_filter.mp hq).2⟩
lemma upper_product {p:ℕ} (hp:p∈A Z P) (hw : 1000000*δ≤ r Z p) :
    (∏ i∈Q Z P p,(1-g i)) * sqrt (x Z p)≤104/100 * (∏ i∈A Z P,(1-g i)):=by
  rw [Q,if_pos hp]
  apply early_product (filter_subset _ _) (fun i hi => h.glt (mem_filter.mp hi).1) (h.xp hp).1
  rw [x,one_div (r Z p / a),inv_div]
  apply h.odds hw (mem_filter.mp hp).2 ale
  intro q hq
  obtain ⟨hq,hne⟩:=mem_sdiff.mp hq
  have hw:p≤ q:=le_of_not_gt fun hle => hne (mem_filter.mpr ⟨hq,hle⟩)
  exact ⟨(mem_filter.mp hq).1,h.rmono (mem_filter.mp hp).1 hw,(mem_filter.mp hq).2⟩
end Regular
end
end A192718.Split.Selberg.Shape
end

-- ShapeData
section
namespace A192718.Split.Selberg.Shape
open Finset Filter Real
noncomputable section
namespace Regular
variable {Z:ℕ} {P:Finset ℕ} {g:ℕ → ℝ} {δ:ℝ} (h:Regular Z P g δ)
include h
lemma initial :
    (∑ p∈A Z P,g p*x Z p)≤51/100 ∧ (∑ p∈A Z P,g p*(x Z p)^2)≤26/100:=by
  have ha : 1000000 * δ≤ a:=h.small.trans (by unfold a; norm_num)
  obtain ⟨hm,hv⟩:=h.moments (S:=A Z P) ha ale (fun _ hp => mem_filter.mp hp)
  unfold x
  simp only [div_pow,← mul_div_assoc,← sum_div]
  rw [div_le_iff₀ apos,div_le_iff₀ (pow_pos apos 2)]
  constructor
  · exact hm.trans (mul_le_mul_of_nonneg_right (by norm_num) apos.le)
  · exact hv.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
lemma early {p:ℕ} (hp:p∈A Z P) (hw : 1000000*δ≤ r Z p) :
    earlyLocal (Q Z P p) g (R Z p) (L Z) (x Z p)
      (∏ i∈Q Z P p,(1-g i)) (∏ i∈A Z P,(1-g i)):=by
  obtain ⟨hm,hv⟩:=h.prefixMoments (S:=Q Z P p) hw ((mem_filter.mp hp).2.trans ale)
    (fun q hq => by
      obtain ⟨ht,hle⟩:=h.qvalid p (mem_filter.mp hp).1 q hq
      exact ⟨ht,h.rmono ht hle.le⟩)
  rw [h.mul p,h.xL p] at hm hv
  refine Or.inl ⟨h.upper_product hp hw,?_,?_⟩
  · rw [mul_assoc]
    exact hm.trans (mul_le_mul_of_nonneg_right (by norm_num)
      (mul_nonneg (h.xp hp).1.le h.lp.le))
  · rw [mul_assoc,← mul_pow]
    exact hv.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
lemma last {p:ℕ} (hp:p∈P \ A Z P) :
    Q Z P p ⊆ A Z P ∧ 0 < t Z p ∧ 0 < R Z p ∧
    (∑ i∈Q Z P p,log i * g i)≤33335/100000*R Z p ∧
    (∑ i∈Q Z P p,(log i)^2 * (g i*(1-g i)))≤11113/100000*(R Z p)^2 ∧
    (∑ i∈A Z P \ Q Z P p,g i / (1-g i))≤ log ((8662/10000)/t Z p):=by
  obtain ⟨_,hl,_,hu,ha⟩:=h.late hp
  have hQ:=show Q Z P p=(A Z P).filter (fun q => r Z q < u Z p) from
    if_neg (mem_sdiff.mp hp).2
  obtain ⟨hm,hv⟩:=h.prefixMoments (S:=Q Z P p) hu (ha.trans ale)
    (fun q hq => by
      rw [hQ] at hq
      obtain ⟨ht,hle⟩:=mem_filter.mp hq
      exact ⟨(mem_filter.mp ht).1,hle.le⟩)
  have he:u Z p * log Z=2/3 * R Z p:=by
    unfold u R
    rw [← h.mul p]
    ring
  have hr : 0 < R Z p:=by
    have ht:=mul_pos (lt_of_lt_of_le (by linarith [h.hd] : 0 < 1000000*δ) hu) h.lz
    linarith
  refine ⟨by rw [hQ]; exact filter_subset _ _,
    lt_of_lt_of_le (by unfold Late.lo; norm_num) hl,hr,?_,?_,h.late_tail hp⟩
  · rw [he] at hm
    linarith
  · rw [he] at hv
    linarith [sq_nonneg (R Z p)]
end Regular
theorem shape_data:target:=by
  obtain ⟨η,hη,hsmall⟩:=early_cutoff
  let δ:=min (1/100) (η*a) / 1000000
  have hd : 0 < δ:=by have:=apos; unfold δ; positivity
  have hd₁ : 1000000*δ≤1/100:=by
    unfold δ
    linarith [min_le_left (1/100) (η*a)]
  have hd₂ : 1000000*δ≤η*a:=by
    unfold δ
    linarith [min_le_right (1/100) (η*a)]
  refine ⟨δ,1/1000000,hd,by linarith,by norm_num,?_⟩
  have ht:Tendsto (fun Z:ℕ => log Z) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [finish,eventually_ge_atTop 2,
    ht.eventually (eventually_gt_atTop (log 1000000/δ))] with Z hf hz hbig
  intro N P g hp hn hgood
  have h:Regular Z P g δ :=
    ⟨by exact_mod_cast (show 1 < Z by omega),hd,hd₁,
      (div_lt_iff₀' hd).mp hbig,hp,hgood⟩
  apply hf N P (A Z P) (Q Z P) g hp hn h.qvalid (filter_subset _ _)
  obtain ⟨U,V,hs,hds,hu,hv⟩:=h.densities
  change localMoments P (A Z P) (Q Z P) g (R Z)
  refine ⟨L Z,x Z,t Z,U,V,h.lp,
    fun i hi => ⟨(hp i (mem_filter.mp hi).1).2.2.1,h.glt (mem_filter.mp hi).1⟩,
    fun p hpa => if_pos hpa,
    fun p hpa => ⟨(h.xp hpa).1,(h.xp hpa).2,h.threshold p⟩,
    h.initial.1,h.initial.2,?_,hs,hds,hu,hv,fun _ ht => h.last ht⟩
  intro p hpa
  by_cases hw : 1000000*δ≤ r Z p
  · exact h.early hpa hw
  have hx:x Z p≤η:=(div_le_iff₀ apos).mpr ((le_of_not_ge hw).trans hd₂)
  rw [Q,if_pos hpa]
  apply hsmall (A Z P) g p (R Z p) (L Z) (x Z p) _ hpa h.lp (h.xp hpa).1 hx
    (h.xL p) (h.threshold p)
  intro q hq
  obtain ⟨hm,hle⟩:=mem_filter.mp hq
  obtain ⟨h1,h2,h3,h4,_⟩:=hp q hm
  refine ⟨h1,h2,h3,h4,?_⟩
  rw [← h.mul]
  exact mul_le_mul_of_nonneg_right hle h.lz.le
end
end A192718.Split.Selberg.Shape
end

-- Golden
section
namespace A192718
open Filter Split.Selberg
theorem linear_data:LinearData:=Shape.shape_data.linear
theorem quadratic_data:QuadraticData:=Shape.shape_data.quadratic
theorem golden_bound (f:PowerSeries (ZMod 2)) (hf:Sigma*f=1)
    {α:ℝ} (ha : 0 < α) (hu : α < (1 + Real.sqrt 5)/4) :
    ∃ᶠ n:ℕ in atTop,
      (n:ℝ)^α < parityCount f false n ∧ (n:ℝ)^α < parityCount f true n :=
  sparse_both _ _ (parityCount_mono f false) (parityCount_mono f true) (parityCount_add f)
    (frequentPairScale_of_sieve f hf false
      (linear_data.mass.rows.linearCost.linear.baseline.scale f hf)).propagation.dilation
    (frequentPairScale_of_sieve f hf true
      (quadratic_data.mass.rows.quadraticCost.quadratic.scale f hf)).propagation.dilation ha hu
end A192718
end

theorem OMA.solution : OMA.R_oeis_a192718_R2.H1 := by
  intro g hg
  refine ⟨A192718.final_vanish g hg,?_⟩
  have h : (223605:ℝ)/100000 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  apply (A192718.golden_bound g hg (by norm_num : (0:ℝ)<80901/100000) (by linarith)).mono
  rintro r ⟨a,b⟩ (_|_)
  · exact a
  · exact b
