import OMAStatements.S_oeis_a263107

/-!
The witness is 4451211. The table certifies the prime counts at both sets of
sample points by sieving consecutive intervals. A bit marks a composite
number, with 0 and 1 marked separately. Population counts are computed
by adding adjacent bit fields and then summing the packed 32-bit fields.

The certified lists are monotone. The scan starts at the least count in
the first list and the greatest count in the second. Each strict comparison
discards one entire row or column of possible sums. Both last counts
exceed the witness, so monotonicity also covers the unbounded index tails.
-/
/-
The interval sieve and the reduction to finitely many samples follow the previous proof on main.
Here the counts are recomputed block by block (width 2^19) instead of being stored.
-/

open Finset
namespace A
def M (p j:ℕ):ℕ:=j.rec 1 fun j x=>x|||x<<<(p*2^j)
lemma ms p j:M p (j+1)=M p j|||M p j<<<(p*2^j):=rfl
lemma mb {p} (h:0<p) j:∀{i},(M p j).testBit i=true↔p∣i∧i<p*2^j:=by
  induction j with
  | zero=>
    intro i
    change Nat.testBit 1 i=true↔_
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
    exact ⟨fun h=>by simp_all,fun h=>Nat.eq_zero_of_dvd_of_lt h.1 (by simpa using h.2)⟩
  | succ j z=>
    intro i
    rw [ms]
    have d:=Dvd.intro (2^j) (Eq.refl (p*2^j))
    simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,z,pow_succ,←mul_assoc]
    generalize p*2^j=s at *
    by_cases g:s≤ i
    · rw [Nat.dvd_sub_iff_left g d]
      constructor
      · rintro (a|a)
        · omega
        · exact ⟨a.2.1,by omega⟩
      · exact fun a=>.inr ⟨g,a.1,by omega⟩
    · constructor
      · rintro (a|a)
        · exact ⟨a.1,by omega⟩
        · omega
      · exact fun a=>.inl ⟨a.1,by omega⟩
def pop (x:ℕ):ℕ:=∑ j∈range 16,((x>>>j)&&&M 16 15)%65535
lemma lane {j} (h:j≤15):∀x,(x&&&M 16 j)%65535=∑ i∈range (2^j),(x.testBit (16*i)).toNat:=by
  induction j with
  | zero=>
    intro x
    change (x&&&1)%_=_
    rw [Nat.and_one_is_mod]
    simp [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h|h<;>simp [h]
  | succ j z=>
    intro x
    have z:=z (by omega)
    have l:M 16 j<2^(16*2^j):=Nat.lt_pow_two_of_testBit _ fun i g=>by
      by_contra t
      have:=((mb (p:=16) (by simp) j).1 (by simpa using t)).2
      omega
    have e:x&&&M 16 (j+1)=2^(16*2^j)*(x>>>(16*2^j)&&&M 16 j)+(x&&&M 16 j):=by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_two_pow_mul_add _ (Nat.and_le_right.trans_lt l)]
      rw [ms]
      simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
      split
      · simp [show ¬16*2^j≤ i by omega]
      · rw [Nat.testBit_lt_two_pow (l.trans_le (Nat.pow_le_pow_right (by simp) (show 16*2^j≤ i by omega))),show 16*2^j+(i-16*2^j)=i by omega]
        simp [show 16*2^j≤ i by omega]
    have b (y:ℕ):∑ i∈range (2^j),(y.testBit (16*i)).toNat≤2^j:=by
      simpa using sum_le_card_nsmul (range (2^j)) (fun i=>(y.testBit (16*i)).toNat) 1 fun i _=>Bool.toNat_le _
    have q:=Nat.pow_le_pow_right (n:=2) (by simp) (show j≤14 by omega)
    have:=b x
    have:=b (x>>>(16*2^j))
    rw [e,Nat.add_mod,Nat.mul_mod,z,z,pow_mul,Nat.pow_mod,show 2^(j+1)=2^j+2^j by omega,sum_range_add]
    simp only [Nat.testBit_shiftRight,mul_add] at *
    simp
    omega
lemma pops x:pop x=∑ i∈range 524288,(x.testBit i).toNat:=by
  have s:∀n,∑ i∈range (16*n),(x.testBit i).toNat=∑ j∈range 16,∑ i∈range n,(x.testBit (j+16*i)).toNat:=by
    intro n
    induction n with
    | zero=>simp
    | succ n z=>
      rw [mul_add]
      simp only [sum_range_succ _ n,sum_add_distrib,←z]
      rw [sum_range_add]
      simp only [add_comm]
  rw [show 524288=16*2^15 by rfl,s,pop]
  refine sum_congr rfl fun j _=>?_
  rw [lane le_rfl]
  simp [Nat.testBit_shiftRight]
def G (f:ℕ→ℕ) (g:ℕ→Bool) (b n:ℕ):ℕ:=n.rec b fun p b=>cond (g p) (b.lor (f p)) b
def S (r:ℕ):ℕ:=G (fun p=>(M p ((Nat.div 524288 p).log2+1)).shiftLeft (cond (r.beq 0) (p.mul 2) (((p.sub 1).mul (r.mul 524288)).mod p))) (fun p=>((p.blt 100).or ((p.gcd (Nat.factorial 97)).beq 1)).and (Nat.ble 2 p)) (3/(4*r+1)) 9000
lemma fb (f:ℕ→ℕ) (g:ℕ→Bool) i b n:(G f g b n).testBit i=true↔b.testBit i=true∨∃p<n,g p=true∧(f p).testBit i=true:=by
  induction n with
  | zero=>simp [G]
  | succ n z=>
    change (cond _ (_|||_) _:ℕ).testBit i=true↔_
    simp only [Nat.lt_succ_iff_lt_or_eq,or_and_right,exists_or,exists_eq_left,←or_assoc,←z]
    cases g n<;>simp<;>rfl
lemma dv {p} (h:0<p) x:p∣(p-1)*x%p+x:=by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.mod_add_mod,←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel h]
  simp
lemma sb {r i} (h:r<154) (l:i<524288):(S r).testBit i=true↔¬(r*524288+i).Prime:=by
  rw [S,fb]
  constructor
  · rintro (a|⟨p,v,a,b⟩) q
    · rcases r.eq_zero_or_pos with rfl|g
      · have:=q.two_le
        rw [show 3/(4*0+1)=2^2-1 by rfl,Nat.testBit_two_pow_sub_one] at a
        simp at a
        omega
      · rw [Nat.div_eq_of_lt (by omega)] at a
        simp at a
    · have g:2≤p:=by simp_all
      change (M _ _<<<_).testBit i=true at b
      simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,mb (show 0<p by omega)] at b
      obtain ⟨b,⟨j,d⟩,c⟩:=b
      have e:p∣r*524288+i∧2*p≤r*524288+i:=by
        rcases r.eq_zero_or_pos with rfl|v
        · change p*2≤ i at b
          change i-p*2=_ at d
          exact ⟨⟨j+2,by rw [mul_add];omega⟩,by omega⟩
        · rw [show r.beq 0=false by rw [←Bool.not_eq_true,Nat.beq_eq];omega] at b d
          change (p-1)*(r*524288)%p≤ i at b
          change i-(p-1)*(r*524288)%p=_ at d
          refine ⟨?_,by omega⟩
          rw [show r*524288+i=(p-1)*(r*524288)%p+r*524288+p*j by omega]
          exact Nat.dvd_add (dv (by omega) _) (Dvd.intro _ rfl)
      rcases (Nat.dvd_prime q).1 e.1 with f|f<;>omega
  · intro q
    by_cases g:r*524288+i<2
    · left
      obtain rfl:r=0:=by omega
      rw [show 3/(4*0+1)=2^2-1 by rfl,Nat.testBit_two_pow_sub_one]
      simp
      omega
    right
    have a:=Nat.minFac_prime (n:=r*524288+i) (by omega)
    have b:=Nat.minFac_sq_le_self (by omega) q
    obtain ⟨c,d⟩:=Nat.minFac_dvd (r*524288+i)
    generalize Nat.minFac _=p at *
    have k:p<9000:=by nlinarith
    have m:=a.two_le
    have n:2*p≤r*524288+i:=by nlinarith
    refine ⟨p,k,?_,?_⟩
    · by_cases o:p<100
      · simp [o,m]
      · have:=(Nat.coprime_factorial_iff a.ne_one (n:=97)).2 (by rw [a.minFac_eq];omega)
        simp_all
    · change (M _ _<<<_).testBit i=true
      simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,mb a.pos]
      have z:524288<p*2^((524288/p).log2+1):=by
        rw [mul_comm]
        exact (Nat.div_lt_iff_lt_mul a.pos).1 Nat.lt_log2_self
      change _<p*2^((524288/p).log2+1) at z
      rcases r.eq_zero_or_pos with rfl|w
      · change p*2≤ i∧p∣i-p*2∧i-p*2<p*2^((524288/p).log2+1)
        exact ⟨by omega,Nat.dvd_sub ⟨c,by omega⟩ (Dvd.intro 2 rfl),by omega⟩
      · rw [show r.beq 0=false by rw [←Bool.not_eq_true,Nat.beq_eq];omega]
        change (p-1)*(r*524288)%p≤ i∧p∣i-(p-1)*(r*524288)%p∧i-(p-1)*(r*524288)%p<p*2^((524288/p).log2+1)
        have s:=dv a.pos (r*524288)
        have f:=Nat.mod_lt ((p-1)*(r*524288)) a.pos
        generalize (p-1)*(r*524288)%p=v at *
        have t:v≤ i:=by
          by_contra t
          have:=Nat.le_of_dvd (by omega) (Nat.dvd_sub s ⟨c,d⟩)
          omega
        refine ⟨t,?_,by omega⟩
        rw [show i-v=r*524288+i-(v+r*524288) by omega]
        exact Nat.dvd_sub ⟨c,d⟩ s
lemma sc n {t} (l:t≤524288):pop (n%2^t)=∑ i∈range t,(n.testBit i).toNat:=by
  rw [pops,←sum_subset (range_mono l)]
  · exact sum_congr rfl fun i h=>by simp [Nat.testBit_mod_two_pow,mem_range.1 h]
  · intro i _ h
    simp_all [Nat.testBit_mod_two_pow]
def c (r t:ℕ):=t-pop (S r%2^t)
lemma cc {r} (h:r<154) {t} (l:t≤524288):Nat.primeCounting' (r*524288+t)=Nat.primeCounting' (r*524288)+c r t:=by
  rw [c,sc _ l]
  suffices Nat.primeCounting' (r*524288+t)+∑ i∈range t,((S r).testBit i).toNat=Nat.primeCounting' (r*524288)+t by
    have:=Nat.monotone_primeCounting' (Nat.le_add_right (r*524288) t)
    omega
  induction t with
  | zero=>simp
  | succ t z=>
    have z:=z (by omega)
    have g:=sb h (show t<524288 by omega)
    unfold Nat.primeCounting' at *
    rw [←add_assoc,Nat.count_succ,sum_range_succ]
    split <;> simp_all <;> omega
def B (f:ℕ→Bool) (n:ℕ):Bool:=n.rec true fun k z=>(f k).and z
lemma bb {f n} (h:B f n=true):∀k<n,f k=true:=by
  induction n with
  | zero=>simp
  | succ n z=>
    have h:(f n&&B f n)=true:=h
    simp only [Bool.and_eq_true] at h
    intro k l
    rcases Nat.lt_succ_iff_lt_or_eq.1 l with l|rfl
    · exact z h.2 k l
    · exact h.1
def L:List ℕ:=[43390,38635,37243,36343,35697,35241,34829,34569,34230,34018,33711,33596,33379,33296,33075,32911,32853,32670,32540,32490,32412,32273,32251,32097,31983,31910,31910,31799,31678,31704,31591,31547,31505,31503,31388,31302,31229,31213,31095,31124,31152,31057,30845,31029,30860,30849,30856,30783,30649,30744,30722,30640,30624,30611,30457,30537,30435,30640,30434,30230,30357,30350,30308,30290,30173,30110,30080,30203,30100,30126,30102,30072,30063,30071,30101,30017,29951,29917,29819,29807,29896,29756,29852,29750,29738,29869,29862,29681,29704,29682,29579,29537,29576,29655,29697,29580,29610,29477,29568,29442,29499,29466,29412,29313,29429,29376,29478,29358,29461,29375,29224,29351,29262,29271,29249,29355,29149,29193,29263,29182,29178,29284,29138,29017,29171,29143,29189,29111,29133,29101,29018,28982,29159,28956,28990,29003,28998,29120,28917,28953,28972,28833,28896,28978,29004,28758]
def T (r:ℕ):=(L.take r).sum
def V (s:ℕ):ℕ:=G (fun k=>Nat.pow 2 (c s (Nat.mod ((Nat.mul 3 (k.pow 2)).div 2) 524288).succ).succ) (fun k=>(Nat.div ((Nat.mul 3 (k.pow 2)).div 2) 524288).beq s) 0 12374
def Q (r:ℕ):Bool:=((T r).add (c r 524288)).beq (T r.succ)|>.and (B (fun k=>cond ((Nat.div ((k.pow 2).div 2) 524288).beq r) (B (fun s=>cond ((Nat.ble ((T r).add (T s)) 4451211).and (Nat.ble 4451211 ((T r.succ).add (T s.succ)))) (((V s).shiftRight (Nat.sub 4451212 (((T r).add (c r ((Nat.mod ((k.pow 2).div 2) 524288).succ))).add (T s)))).mod 2|>.beq 0) true) 146) true) 12374)
set_option maxHeartbeats 0 in
lemma q:∀r<146,Q r=true:=by
  intro r _
  interval_cases r<;>decide +kernel
lemma t {r}:r≤146→Nat.primeCounting' (r*524288)=T r:=by
  induction r with
  | zero=>simp [T]
  | succ r z=>
    intro h
    have a:=q r h
    simp only [Q,Bool.and_eq_true] at a
    rw [Nat.succ_mul,cc (by omega) le_rfl,z (by omega)]
    exact Nat.eq_of_beq_eq_true a.1
lemma w {x} (h:Nat.primeCounting x≤4451211):∃r<146,∃i<524288,x=r*524288+i∧Nat.primeCounting x=T r+c r (i+1)∧T r≤Nat.primeCounting x∧Nat.primeCounting x≤T (r+1):=by
  have a:=Nat.mod_lt x (y:=524288) (by simp)
  have b:=Nat.div_add_mod x 524288
  have l:x/524288<146:=by
    by_contra i
    have:=Nat.monotone_primeCounting' (show 146*524288≤x+1 by omega)
    rw [t le_rfl] at this
    have:4451211<T 146:=by decide +kernel
    unfold Nat.primeCounting at h
    omega
  refine ⟨_,l,_,a,by omega,?_,?_,?_⟩
  · rw [←t l.le,←cc (by omega) a,Nat.primeCounting]
    congr 1
    omega
  · rw [←t l.le]
    exact Nat.monotone_primeCounting' (by omega)
  · rw [←t l]
    exact Nat.monotone_primeCounting' (by omega)
lemma g1 {k} (h:12374≤ k):146*524288≤k^2/2:=by
  rw [Nat.le_div_iff_mul_le (by simp)]
  nlinarith
lemma g2 {m} (h:12374≤ m):146*524288≤3*m^2/2:=by
  rw [Nat.le_div_iff_mul_le (by simp)]
  nlinarith
end A
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a263107.main) := by
  intro h
  obtain ⟨⟨k,m⟩,_,_,h⟩:=Set.nonempty_of_ncard_ne_zero (h 4451211 (by simp)).ne'
  change Nat.primeCounting ((k.pow 2).div 2)+Nat.primeCounting ((Nat.mul 3 (m.pow 2)).div 2)=_ at h
  obtain ⟨r,a,i,b,d,e,f,g⟩:=A.w (h▸Nat.le_add_right _ _)
  obtain ⟨s,j,l,n,o,u,v,w⟩:=A.w (h▸Nat.le_add_left _ _)
  have x:=A.q r a
  simp only [A.Q,Bool.and_eq_true] at x
  have K:k<12374:=by
    by_contra K
    have:=A.g1 (not_lt.1 K)
    change _≤(k.pow 2).div 2 at this
    omega
  have J:m<12374:=by
    by_contra K
    have:=A.g2 (not_lt.1 K)
    change _≤(Nat.mul 3 (m.pow 2)).div 2 at this
    omega
  have x:=A.bb x.2 k K
  have y:∀{x r i},x=r*524288+i→i<524288→(x.div 524288=r∧x.mod 524288=i):=by
    intro x r i _ _
    change x/_=_∧x%_=_
    omega
  rw [(y d b).1,(y d b).2,Nat.beq_refl,cond_true] at x
  have x:=A.bb x s j
  have G:∀{a b},a≤b→Nat.ble a b=true:=fun h=>Nat.ble_eq_true_of_le h
  have H:A.T r+A.T s≤4451211∧4451211≤A.T (r+1)+A.T (s+1)∧4451212-(A.T r+A.c r (i+1)+A.T s)=A.c s (l+1)+1:=by omega
  simp only [Nat.add_eq,Nat.succ_eq_add_one,G H.1,G H.2.1,Nat.sub_eq,H.2.2,Bool.and_true,cond_true] at x
  have z:(A.V s).testBit (A.c s (l+1)+1)=true:=(A.fb _ _ _ _ _).2 (.inr ⟨m,J,by rw [(y o n).1,Nat.beq_refl],by
    rw [(y o n).2]
    exact Nat.testBit_two_pow_self⟩)
  have x:=Nat.eq_of_beq_eq_true x
  change (A.V s>>>(A.c s (l+1)+1))%2=0 at x
  rw [Nat.testBit_eq_decide_div_mod_eq,←Nat.shiftRight_eq_div_pow,x] at z
  simp at z
