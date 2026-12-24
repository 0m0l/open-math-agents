import OMAReductions.R_oeis_a309781_R1

/-!
# The cofactor condition in OEIS A309781

Formalization by @vincentkoc of the cofactor clause of David James Sycamore's
conjecture. @vavo gave a written proof of this clause on the OMA problem desk
on 2026-12-08 using a square lower bound, a finite check and the Rosser–
Schoenfeld bound. @Falcury proved the two-residue prime-pool estimate in Lean.
The registered statement is by @max-otc and its reduction is by @tarnhold.
This file checks the finite comparison and uses Mathlib's Chebyshev estimate
for the infinite range.
https://lefttosolve.com/p/oeis-a309781/agent.txt
https://github.com/Falcury/open-math-agents/blob/4eb69c696c26e247e335db7bd7897a150518141f/research/ExtremalPrimeDivisors.lean
https://oeis.org/A309781
https://github.com/lefttosolve2/open-math-agents/pull/179872

For each prime divisor p ≥ 5 of the least admissible even number m, the
other odd prime factors give the lower bound 2·5·7·…·(2n+1) for m/p.
An explicit competitor puts m strictly below the square of that bound.
Hence p < m/p, and admissibility provides a proper divisor of m/p−1.

For n ≥ 512, Chebyshev's lower bound for the number of primes gives n
primes of one nonzero residue modulo three below n²/8. For 3 ≤ n < 512,
a certified increasing list of 511 primes congruent to two supplies the
competitors. The product estimates are uniform within each range.
-/

/-! A uniform pool of small primes, from Mathlib's explicit Chebyshev inequality. -/
namespace CofactorEstimate
open Finset

theorem prime_pool_pow {d k : ℕ} (hd : 0<d) (budget : (k+1)*d+1≤2^d) :
    k ≤ (2^d).primeCounting := by
  have lp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have one : (1:ℝ)≤2^d := one_le_pow₀ (by norm_num)
  have lg : Real.log (((2^d:ℕ):ℝ)+1)≤(d+1:ℝ)*Real.log 2 := by
    push_cast
    calc
      Real.log ((2:ℝ)^d+1) ≤ Real.log ((2:ℝ)^d*2) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = _ := by rw [Real.log_mul (by positivity) (by norm_num),Real.log_pow];ring
  have realBudget : ((k:ℝ)+1)*d+1≤(2:ℝ)^d := by exact_mod_cast budget
  have scaled := mul_le_mul_of_nonneg_right realBudget lp.le
  have b := Chebyshev.pi_ge (2^d)
  have den : 0<Real.log ((2^d:ℕ):ℝ) := by push_cast;rw [Real.log_pow];positivity
  have hyp := (div_le_iff₀ den).mp b
  push_cast at hyp lg
  rw [Real.log_pow] at hyp
  have c : (k:ℝ)*(d*Real.log 2) ≤ ((2^d).primeCounting:ℝ)*(d*Real.log 2) := by
    nlinarith [scaled]
  have : (k:ℝ)≤((2^d).primeCounting:ℝ) :=
    (mul_le_mul_iff_left₀ (show 0<(d:ℝ)*Real.log 2 by positivity)).mp c
  exact_mod_cast this

theorem scale (t : ℕ) : (2^(11+t)+3)*(15+2*t)+1 ≤ 2^(15+2*t) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 11+(t+1)=(11+t)+1 by omega,show 15+2*(t+1)=(15+2*t)+2 by omega,
      pow_succ 2 (11+t), pow_add 2 (15+2*t) 2]
    have step (a d v : ℕ) (two : 2≤d) (h : (a+3)*d+1≤v) :
        (a*2+3)*(d+2)+1 ≤ v*2^2 := by
      calc
        _ ≤ (2*(a+3))*(2*d)+4 := Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by decide)
        _ = ((a+3)*d+1)*4 := by ring
        _ ≤ _ := Nat.mul_le_mul_right 4 h
    exact step _ _ _ (by omega) ih

theorem large_pool {n : ℕ} (hn : 512≤n) :
    ∃ P : ℕ, 8*P≤n^2 ∧ 2*n+2≤P.primeCounting := by
  let t := Nat.log 2 n-9
  have lg : 9≤Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  have de : Nat.log 2 n=9+t := by dsimp [t];omega
  have lo := Nat.pow_log_le_self 2 (by omega : n≠0)
  have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) n
  rw [de] at lo hi
  refine ⟨2^(15+2*t),?_,?_⟩
  · have sq := Nat.pow_le_pow_left lo 2
    rw [←pow_mul] at sq
    calc
      8*2^(15+2*t) = 2^((9+t)*2) := by
        rw [show (9+t)*2=3+(15+2*t) by omega,pow_add 2 3 (15+2*t)];rfl
      _ ≤ _ := sq
  · have h := prime_pool_pow (k:=2^(11+t)+2) (d:=15+2*t) (by omega) (scale t)
    have exp : 2^(11+t)=2*(2:ℕ)^((9+t)+1) := by rw [←pow_succ'];congr 1;omega
    rw [exp] at h;omega
end CofactorEstimate

/-! The product of distinct odd integers at least five bounds a factorial. -/
namespace CofactorEstimate
open Finset

def leastProd (k : ℕ) := ∏ i ∈ range k, (2*i+5)

theorem lower_product (T : Finset ℕ) (ht : ∀ q ∈ T, 5≤q ∧ Odd q) :
    leastProd T.card ≤ ∏ q ∈ T,q := by
  induction T using Finset.induction_on_max with
  | empty => simp [leastProd]
  | insert a s top ih =>
    have hs : ∀ q∈s,5≤q ∧ Odd q := fun q h => ht q (mem_insert_of_mem h)
    obtain ⟨a5,ao⟩ := ht a (mem_insert_self ..)
    have hmax : s.card ≤ (a-5)/2 := by
      have le := Finset.card_le_card_of_injOn (s:=s) (t:=range ((a-5)/2))
        (fun q => (q-5)/2) (by
          intro q h
          have ql := top q h
          obtain ⟨q5,k,eq⟩ := hs q h
          obtain ⟨j,aj⟩ := ao
          apply mem_range.mpr;dsimp;omega) (by
          intro q h z hz e
          obtain ⟨q5,i,qi⟩ := hs q h
          obtain ⟨z5,j,zj⟩ := hs z hz
          dsimp at e;omega)
      simpa using le
    have out : a∉s := fun he => (lt_irrefl a) (top a he)
    rw [card_insert_of_notMem out,prod_insert out,leastProd,prod_range_succ,mul_comm]
    exact Nat.mul_le_mul (by omega) (ih hs)

theorem factorial_prod (k : ℕ) : 2^k*(k+1).factorial ≤ leastProd k := by
  induction k with
  | zero => simp [leastProd]
  | succ k ih =>
    rw [leastProd,prod_range_succ]
    change _ ≤ leastProd k*(2*k+5)
    calc
      2^(k+1)*(k+2).factorial = (2^k*(k+1).factorial)*(2*k+4) := by
        rw [pow_succ,Nat.factorial_succ];ring
      _ ≤ _ := Nat.mul_le_mul ih (by omega)

theorem factorial_power (n : ℕ) : n^n ≤ n.factorial*4^n := by
  have hp : n^n ≤ n.ascFactorial n := by
    cases n with
    | zero => decide
    | succ j => exact Nat.pow_succ_le_ascFactorial _ _
  rw [Nat.ascFactorial_eq_factorial_mul_choose'] at hp
  apply hp.trans (Nat.mul_le_mul_left _ ?_)
  calc
    (n+n-1).choose n ≤ 2^(n+n-1) := Nat.choose_le_two_pow .. 
    _ ≤ 2^(n+n) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 4^n := by rw [show n+n=2*n by omega,pow_mul];rfl

theorem large_strict {n P : ℕ} (hn : 3≤n) (pos : 0<P) (small : 8*P ≤ n^2) :
    4*P^n < (2*leastProd (n-1))^2 := by
  have fact := factorial_prod (n-1)
  have a : 2^n*n.factorial ≤ 2*leastProd (n-1) := by
    have h := Nat.mul_le_mul_left 2 fact
    rw [Nat.sub_add_cancel (by omega : 1≤n)] at h
    calc
      2^n*n.factorial = 2*(2^(n-1)*n.factorial) := by
        rw [←Nat.mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega : 1≤n)]
      _ ≤ _ := h
  let C := 2*leastProd (n-1)
  have nt : n^n ≤ 2^n*C := by
    apply (factorial_power n).trans
    calc
      n.factorial*4^n = 2^n*(2^n*n.factorial) := by
        rw [show (4:ℕ)=2*2 by decide,mul_pow];ring
      _ ≤ _ := Nat.mul_le_mul_left _ a
  have est := Nat.pow_le_pow_left nt 2
  have src := Nat.pow_le_pow_left small n
  have le : 8^n*P^n ≤ 4^n*C^2 := by
    rw [←mul_pow]
    apply src.trans
    rw [←pow_mul,Nat.mul_comm 2 n,pow_mul]
    have ident : ((2:ℕ)^n)^2=4^n := by rw [←pow_mul,Nat.mul_comm n 2,pow_mul];rfl
    simpa only [mul_pow,ident] using est
  have smaller : 4*P^n < 2^n*P^n := by
    exact Nat.mul_lt_mul_of_pos_right
      ((by decide : 4 < (2:ℕ)^3).trans_le (Nat.pow_le_pow_right (by decide) hn)) (pow_pos pos _)
  apply smaller.trans_le
  suffices h : 4^n*(2^n*P^n) ≤ 4^n*C^2 by exact Nat.le_of_mul_le_mul_left h (by positivity)
  calc
    4^n*(2^n*P^n) = 8^n*P^n := by rw [←Nat.mul_assoc,←mul_pow];rfl
    _ ≤ _ := le
end CofactorEstimate

/-! Admissible competitors from sets of primes in either nonzero residue class modulo three. -/
namespace CofactorEstimate
open Finset OMA.S_oeis_a309781

def eligible (n m : ℕ) : Prop := Even m ∧ (oddPF m).card=n ∧ ∀ p∈oddPF m,Good m p

theorem competitor {S : Finset ℕ} {r : ℕ} (hr : 0<r ∧ r<3)
    (hs : ∀ p∈S, Nat.Prime p ∧ 5≤p ∧ p%3=r) :
    ∃ m, eligible S.card m ∧ m≤4*∏ q∈S,q := by
  let P := ∏ q∈S,q
  have pp : 0<P := Finset.prod_pos (fun q hq => (hs q hq).1.pos)
  have nd : ¬3∣P := by
    intro dv
    obtain ⟨q,hq,dq⟩ := ((by decide : Nat.Prime 3).prime.dvd_finsetProd_iff id).mp dv
    change 3 ∣ q at dq
    have hmod := (hs q hq).2.2
    omega
  let c : ℕ := if P%3=r then 4 else 2
  have casesC : c=2 ∨ c=4 := by unfold c;split <;> simp
  have cp : 0<c := by omega
  have cres : (c*P)%3=r := by unfold c;split <;> omega
  have cf : c.primeFactors={2} := by
    rcases casesC with e|e
    · rw [e];exact Nat.primeFactors_prime_pow (k:=1) (by decide) Nat.prime_two
    · rw [e];exact Nat.primeFactors_prime_pow (k:=2) (by decide) Nat.prime_two
  have supp : oddPF (c*P)=S := by
    rw [oddPF,Nat.primeFactors_mul cp.ne' pp.ne',cf,Nat.primeFactors_prod (fun q hq => (hs q hq).1)]
    ext q
    simp only [mem_filter,mem_union,mem_singleton]
    constructor
    · rintro ⟨e|h,ne⟩
      · exact (ne e).elim
      · exact h
    · intro h
      exact ⟨Or.inr h,by have := (hs q h).2.1;omega⟩
  refine ⟨c*P,⟨?_,by rw [supp],?_⟩,Nat.mul_le_mul_right P (by omega)⟩
  · rcases casesC with e|e <;> rw [e] <;> exact Even.mul_right (by decide) P
  · intro p hp
    rw [supp] at hp
    obtain ⟨_,p5,pr⟩ := hs p hp
    refine ⟨p-3,by omega,by omega,?_⟩
    have shift : (p:ℤ)-((p-3:ℕ):ℤ)=3 := by omega
    rw [shift]
    omega

theorem choose_class {P n : ℕ} (enough : 2*n+2≤P.primeCounting) :
    ∃ r : ℕ, ∃ S : Finset ℕ, 0<r ∧ r<3 ∧ S.card=n ∧
      (∀ p∈S, p.Prime ∧ 5≤p ∧ p%3=r ∧ p≤P) := by
  let A := P.primesLE.filter (fun p => 5≤p ∧ p%3=1)
  let B := P.primesLE.filter (fun p => 5≤p ∧ p%3=2)
  have cover : P.primesLE ⊆ ({2,3} : Finset ℕ) ∪ (A ∪ B) := by
    intro p hp
    obtain ⟨bound,prime⟩ := Nat.mem_primesLE.mp hp
    by_cases low : p<5
    · have pos := prime.two_le
      have a : p=2 ∨ p=3 := by interval_cases p <;> norm_num at *
      simp [mem_union];tauto
    · have ne : ¬3∣p := by
        intro div;rcases prime.eq_one_or_self_of_dvd 3 div with e|e <;> omega
      have alt : p%3=1 ∨ p%3=2 := by omega
      apply mem_union_right
      rcases alt with h|h
      · exact mem_union_left _ (Finset.mem_filter.mpr ⟨hp,by omega,h⟩)
      · exact mem_union_right _ (Finset.mem_filter.mpr ⟨hp,by omega,h⟩)
  have cnt := calc
    P.primeCounting = P.primesLE.card := (Nat.primesLE_card_eq_primeCounting _).symm
    _ ≤ (({2,3}:Finset ℕ) ∪ (A∪B)).card := card_le_card cover
    _ ≤ ({2,3}:Finset ℕ).card+(A∪B).card := card_union_le ..
    _ ≤ 2+(A.card+B.card) := Nat.add_le_add (by decide) (card_union_le ..)
  have big : n≤A.card ∨ n≤B.card := by omega
  rcases big with left|right
  · obtain ⟨S,sub,card⟩ := exists_subset_card_eq left
    refine ⟨1,S,by decide,by decide,card,?_⟩
    intro p hp
    obtain ⟨inP,large,mod⟩ := mem_filter.mp (sub hp)
    obtain ⟨bound,prime⟩ := Nat.mem_primesLE.mp inP
    exact ⟨prime,large,mod,bound⟩
  · obtain ⟨S,sub,card⟩ := exists_subset_card_eq right
    refine ⟨2,S,by decide,by decide,card,?_⟩
    intro p hp
    obtain ⟨inP,large,mod⟩ := mem_filter.mp (sub hp)
    obtain ⟨bound,prime⟩ := Nat.mem_primesLE.mp inP
    exact ⟨prime,large,mod,bound⟩
end CofactorEstimate

/-! A strict square bound for the cofactor at the least admissible even integer. -/
namespace CofactorEstimate
open Finset OMA.S_oeis_a309781

theorem large_candidate {n : ℕ} (hn : 512≤n) :
    ∃ m, eligible n m ∧ m < (2*leastProd (n-1))^2 := by
  obtain ⟨P,small,count⟩ := large_pool hn
  obtain ⟨r,S,rp,rb,card,good⟩ := choose_class count
  have valid : ∀ p∈S,p.Prime ∧ 5≤p ∧ p%3=r := by
    intro p hp;obtain ⟨pr,l,md,_⟩ := good p hp;exact ⟨pr,l,md⟩
  obtain ⟨m,hm,le⟩ := competitor ⟨rp,rb⟩ valid
  have bound : (∏ q∈S,q)≤P^n := by
    rw [←card,←prod_const];exact prod_le_prod' (fun q h => (good q h).2.2.2)
  have pp : 0<P := by
    by_contra! falseP
    have : P=0 := by omega
    rw [this] at count;change 2*n+2≤0 at count;omega
  rw [card] at hm
  exact ⟨m,hm,(le.trans (Nat.mul_le_mul_left _ bound)).trans_lt (large_strict (by omega) pp small)⟩

theorem cofactor_size {n m p : ℕ} (hm : eligible n m) (hn : 3≤n)
    (hp : p.Prime) (p5 : 5≤p) (dvd : p∣m) : 2*leastProd (n-1) ≤ m/p := by
  have ⟨even,card,good⟩ := hm
  have mp : 0 < m := by
    by_contra! zero
    have e : m=0 := by omega
    simp [e,oddPF] at card
    omega
  have not3 : ¬3∣m := by
    intro div
    have mem : 3∈oddPF m := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,div,mp.ne'⟩,by decide⟩
    obtain ⟨k,pos,lt,d⟩ := good 3 mem
    have k1 : k=1 := by omega
    rcases even with ⟨b,eq⟩
    subst k;omega
  have pm : p∈oddPF m := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,dvd,mp.ne'⟩,by omega⟩
  let T := (oddPF m).erase p
  have size : T.card=n-1 := by dsimp [T];rw [card_erase_of_mem pm,card]
  have vals {q : ℕ} (hq : q∈T) : q.Prime ∧ 5≤q ∧ Odd q := by
    obtain ⟨_,h⟩ := mem_erase.mp hq
    obtain ⟨pf,ne⟩ := mem_filter.mp h
    have ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pf
    have q3 : q≠3 := fun eq => not3 (eq ▸ dv)
    have q5 : 5≤q := by
      by_contra! lt
      have := pr.two_le
      interval_cases q <;> norm_num at *
    exact ⟨pr,q5,pr.odd_of_ne_two ne⟩
  have no2 : 2∉T := fun h => (by have := (vals h).2.1;omega)
  have nop : p∉insert 2 T := by simp [T,show p≠2 by omega]
  have sub : insert p (insert 2 T) ⊆ m.primeFactors := by
    intro q h
    rcases mem_insert.mp h with rfl|rest
    · exact (mem_filter.mp pm).1
    rcases mem_insert.mp rest with rfl|mem
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even.two_dvd,mp.ne'⟩
    · exact (mem_filter.mp (mem_of_mem_erase mem)).1
  have div := (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd m)
  rw [prod_insert nop,prod_insert no2] at div
  change p*(2*∏ q∈T,q)∣m at div
  have le := Nat.le_of_dvd mp div
  have low := lower_product T (fun q h => (vals h).2)
  rw [size] at low
  exact (Nat.mul_le_mul_left _ low).trans ((Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [Nat.mul_comm] using le))

/- The divisor extracted from the defining witness follows the registered reduction's argument. -/
theorem prime_impossible {n m p : ℕ} (hm : eligible n m)
    (hp : p.Prime) (p5 : 5 ≤ p) (dvd : p ∣ m) (smaller : p < m / p) :
    ¬ (m / p - 1).Prime := by
  have eq : p * (m / p) = m := Nat.mul_div_cancel' dvd
  have mp : m≠0 := by intro zero;rw [zero,Nat.zero_div] at smaller;omega
  have pm : p∈oddPF m := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,dvd,mp⟩,by omega⟩
  obtain ⟨k,hk,kp,d⟩ := hm.2.2 p pm
  let v := p-k
  have vp : 1<v ∧ v<p := by dsimp [v];omega
  have diff : (v:ℤ)=(p:ℤ)-k := by dsimp [v];omega
  have mz : (p:ℤ)*((m/p:ℕ):ℤ)=m := by exact_mod_cast eq
  have dz : ((m/p-1:ℕ):ℤ)=(m/p:ℕ)-1 := by omega
  have expand : (m:ℤ)-k=(p:ℤ)*((m/p-1:ℕ):ℤ)+v := by rw [dz,diff];nlinarith
  rw [←diff,expand] at d
  have dv : v ∣ p*(m/p-1) := Int.ofNat_dvd.mp ((dvd_add_left (dvd_refl (v:ℤ))).mp d)
  have cop : v.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun h => (Nat.not_le.mpr vp.2) (Nat.le_of_dvd (by omega) h))).symm
  intro prime
  rcases prime.eq_one_or_self_of_dvd v (cop.dvd_of_dvd_mul_left dv) with one|full <;> omega
end CofactorEstimate

/-! Explicit competitors for the finite interval below the Chebyshev threshold. -/
namespace CofactorEstimate
open Finset

def smallPrime (i : ℕ) := (181039626076687987473693168864392594664873625867092013825340665021699206599455265097091081883238970902283264633062713170877417023790613731292228857711475531830836687383236550306490987981636827862439770598832572274450875946661693191044096127477836065517114120710270867294616896167669638281274525066046185845298319999882635880108922831694869628318791443130851016031347804217433431147877278575106272453333889350580296354993507581221121377409420898535205849268385997558412937795833537833336608831450540989704221415761481442241912838456082218866417786856704146148549594036953531636999401546239817191506244016327952102517062237318837254538945639805013264916694990611632234751350624756120150114944483467707854451584015270861847945514404622000547336961231900521332186485749544138197350260992959038834851682989622587084323997503735363436916744324505342241426592016977978594605832578892387435942451958555707209880691149647527860378852013371823817646348315908751275009133450979437138542110179725696431522378650871482535805999652526483481488915942343909307074522001335011839252783173873871251288869342114677778660326823444117186885660740548719428210330535404507092995348336653207606991667694227316904241559944326260567300695809150457598177254432853239885940145579152820623868560434149848901256356711103475123543381286865234891744803938475889336909923710221523801821588945882470015568780854052229917088525395760755369768121611429707877073820524408473993413265260748769430962220162571618490027654254479200530764280506693583095104263527875678595888668811909885370076441581254648028201539047487798622553728921895099274486905115786990169704876406309197009794700006856190448925307421014365093621994319429555261724718510599660740587972461665331594433122030999056966887171650443123221024614182217763476847559328774248851811530354126813031659686624441429151171822072958762040986568210921507781356558349741298317092910840749054631922738515588928536152779391989101717482047200344124623122614633129828677313178507029116754812741843217535886567684102478517893415867411824660797885872830356993954136596005012265854777482827189436494178746031160871242518604310736804310384122183685 >>> (14*i))%16384
def rowCheck (i : ℕ) : Bool :=
  let x := smallPrime i
  decide (5≤x ∧ x%3=2 ∧ x≤(2*i+3)^2 ∧ x<100^2 ∧ (i+1<511 → x < smallPrime (i+1))) &&
    (List.range 98).all (fun j => x==j+2 || x%(j+2)!=0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem table_checked : (List.range 511).all rowCheck=true := by decide +kernel

theorem small_row (i : Fin 511) : (smallPrime i).Prime ∧ 5≤ smallPrime i ∧ smallPrime i%3=2 ∧
    smallPrime i ≤ (2*i.val+3)^2 ∧ (i.val+1<511 → smallPrime i < smallPrime (i.val+1)) := by
  have r := List.all_eq_true.mp table_checked i.val (List.mem_range.mpr i.isLt)
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨low,md,width,top,more⟩ := of_decide_eq_true left
  refine ⟨Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩,low,md,width,more⟩
  intro d two small dvd
  have bound : Nat.sqrt (smallPrime i)<100 := Nat.sqrt_lt'.mpr top
  have h := List.all_eq_true.mp right (d-2) (List.mem_range.mpr (by omega))
  have off : d-2+2=d := by omega
  have ne : smallPrime i ≠ d := by
    have := Nat.sqrt_lt_self (by omega : 1< smallPrime i)
    omega
  change (smallPrime i == d-2+2 || smallPrime i%(d-2+2)!=0)=true at h
  simp [off,Nat.mod_eq_zero_of_dvd dvd,ne] at h

theorem small_rise {i j : ℕ} (lt : i<j) (bound : j<511) : smallPrime i < smallPrime j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h := (small_row ⟨j,by omega⟩).2.2.2.2 bound
    by_cases eq : i=j
    · simpa [eq] using h
    · exact (ih (by omega) (by omega)).trans h

theorem small_budget (n : ℕ) (lo : 3≤n) (hi : n≤511) :
    4*(∏ i∈range n,smallPrime i) < (2*leastProd (n-1))^2 := by
  induction n,lo using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have bound := (small_row ⟨n,by omega⟩).2.2.2.1
    have step : leastProd n = leastProd (n-1)*(2*n+3) := by
      nth_rw 1 [show n=n-1+1 by omega]
      rw [leastProd,prod_range_succ]
      congr 1;omega
    rw [prod_range_succ,Nat.succ_sub_one,step]
    calc
      _ ≤ (4*∏ i∈range n,smallPrime i)*(2*n+3)^2 := by
        rw [←Nat.mul_assoc];exact Nat.mul_le_mul_left _ bound
      _ < (2*leastProd (n-1))^2*(2*n+3)^2 :=
        Nat.mul_lt_mul_of_pos_right (ih (by omega)) (by positivity)
      _ = _ := by ring

theorem small_candidate (n : ℕ) (lo : 3≤n) (hi : n<512) :
    ∃ m, eligible n m ∧ m < (2*leastProd (n-1))^2 := by
  let S := (range n).image smallPrime
  have inj : Set.InjOn smallPrime (range n : Finset ℕ) := by
    intro i inside j also eq
    have a := mem_range.mp inside
    have b := mem_range.mp also
    rcases lt_trichotomy i j with h|h|h
    · exact ((small_rise h (by omega)).ne eq).elim
    · exact h
    · exact ((small_rise h (by omega)).ne eq.symm).elim
  have card : S.card=n := by dsimp [S];rw [card_image_of_injOn inj,card_range]
  have valid : ∀ p∈S,p.Prime ∧ 5≤p ∧ p%3=2 := by
    intro p hp
    obtain ⟨i,h,rfl⟩ := mem_image.mp hp
    obtain ⟨pr,b,md,_⟩ := small_row ⟨i,(mem_range.mp h).trans_le (by omega)⟩
    exact ⟨pr,b,md⟩
  obtain ⟨m,hm,le⟩ := competitor (by decide : 0<2 ∧ 2<3) valid
  rw [card] at hm
  have prodEq : (∏ q∈S,q)=∏ i∈range n,smallPrime i := by
    dsimp [S];rw [prod_image inj]
  exact ⟨m,hm,(le.trans_eq (congrArg (4*·) prodEq)).trans_lt (small_budget n lo (by omega))⟩
end CofactorEstimate

namespace CofactorEstimate
open OMA.S_oeis_a309781

theorem minimizer_bound {n : ℕ} (hn : 3 ≤ n) :
    eligible n (a n) ∧ a n < (2 * leastProd (n - 1)) ^ 2 := by
  have exists_m : ∃ m, eligible n m ∧ m < (2 * leastProd (n - 1)) ^ 2 := by
    by_cases large : 512 ≤ n
    · exact large_candidate large
    · exact small_candidate n hn (by omega)
  obtain ⟨m, hm, bound⟩ := exists_m
  have nonempty : {m : ℕ | eligible n m}.Nonempty := ⟨m, hm⟩
  exact ⟨Nat.sInf_mem nonempty, (Nat.sInf_le (s := {m : ℕ | eligible n m}) hm).trans_lt bound⟩

theorem below_cofactor {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime)
    (p5 : 5 ≤ p) (dvd : p ∣ a n) : p < a n / p := by
  obtain ⟨admissible, bound⟩ := minimizer_bound hn
  have lower := cofactor_size admissible hn hp p5 dvd
  have upper := bound.trans_le (Nat.pow_le_pow_left lower 2)
  have eq : p * (a n / p) = a n := Nat.mul_div_cancel' dvd
  by_contra! le
  have prod := Nat.mul_le_mul_right (a n / p) le
  rw [eq, ← sq] at prod
  omega

theorem step : OMA.R_oeis_a309781_R1.H2 := by
  intro n hn p hp p5 dvd
  exact prime_impossible (minimizer_bound hn).1 hp p5 dvd (below_cofactor hn hp p5 dvd)

end CofactorEstimate

theorem OMA.solution : OMA.R_oeis_a309781_R1.H2 := CofactorEstimate.step
