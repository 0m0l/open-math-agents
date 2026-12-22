import OMAStatements.S_oeis_a182749
import Mathlib
section
namespace OMA.ca
open OMA.S_oeis_a182749
noncomputable section
theorem aZ (k t c s:ℕ) (ht:2≤t) (hc:0<c) (hs:s≤c):
    k+s≤c*t^k:=by
  induction k with
  | zero=>simpa using hs
  | succ k ih=>
    rw [pow_succ,←Nat.mul_assoc]
    have hp:0<c*t^k:=Nat.mul_pos hc (pow_pos (by omega) _)
    have hh:=Nat.mul_le_mul_left (c*t^k) ht
    omega
theorem unchanged (t e:ℕ) (ht:2≤t):e+1≤t^e:=by
  simpa using aZ e t 1 1 ht (by decide) (by decide)
theorem ch (p a:ℕ) (hp:3≤p):
    a+3≤p^(a+1)∧p*p^(a+1)=p^(a+2):=by
  constructor
  · simpa [pow_succ,Nat.mul_comm] using aZ a p p 3 (by omega) (by omega) hp
  · ring
theorem fM (a:ℕ):
    a+4≤2^(a+2)∧2*2^(a+2)=(2:ℕ)^(a+3):=by
  constructor
  · simpa [pow_add,Nat.mul_comm] using aZ a 2 4 4 (by decide) (by decide) (by decide)
  · ring
theorem fS (p P a c:ℕ) (hp:2≤p) (hP:3≤P):
    let dp:=P*p^a
    let dP:=p*P^c
    a+3≤dp∧c+2≤dP∧P∣dp∧p*dp*dP=p^(a+2)*P^(c+1):=by
  dsimp only
  refine ⟨aZ a p P 3 hp (by omega) hP,aZ c P p 2 (by omega) (by omega) hp, ?_, ?_⟩
  · exact dvd_mul_right P _
  · ring
theorem fR (p P a c:ℕ) (hp:2≤p) (hP:3≤P):
    let dp:=P*p^a
    let dP:=P^(c+1)
    a+2≤dp∧c+3≤dP∧P∣dp∧p*dp*dP=p^(a+1)*P^(c+2):=by
  dsimp only
  refine ⟨aZ a p P 2 hp (by omega) (by omega),(ch P c hP).1, ?_, ?_⟩
  · exact dvd_mul_right P _
  · ring
theorem fw (p r P a b c:ℕ) (hp:2≤p) (hr:3≤r) (hP:3≤P):
    let dp:=P*p^a
    let dr:=r^(b+1)
    let dP:=r*P^c
    a+2≤dp∧b+3≤dr∧c+2≤dP∧P∣dp∧
      p*dp*dr*dP=p^(a+1)*r^(b+2)*P^(c+1):=by
  dsimp only
  refine ⟨aZ a p P 2 hp (by omega) (by omega),(ch r b hr).1,
    aZ c P r 2 (by omega) (by omega) (by omega), ?_, ?_⟩
  · exact dvd_mul_right P _
  · ring
theorem fK (n q:ℕ) (d:ℕ→ℕ) (hq:q.Prime)
    (b0:∀t∈n.primeFactors,t<q): (∏t∈n.primeFactors,t^(d t-1)).Coprime q:=by
  apply Nat.Coprime.prod_left
  intro t ht
  exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ht) hq).2 (b0 t ht).ne).pow_left _
private theorem d1 (s k:Finset ℕ) (e f:ℕ→ℕ) (p P:ℕ)
    (hk:k⊆s) (hp:p∈k) (ht:∀t∈s,2≤t)
    (hl:∀t∈k,e t+1≤f t) (ha:P∣f p)
    (hm:p* (∏t∈k,f t)=∏t∈k,t^e t):
    ∃d:ℕ→ℕ,P∣d p∧ (∀t∈s,e t+1≤d t)∧
      p* (∏t∈s,d t)=∏t∈s,t^e t:=by
  classical
  let d (t:ℕ):=if t∈k then f t else t^e t
  refine ⟨d,by simpa [d,hp] using ha, ?_, ?_⟩
  · intro t h
    by_cases hh:t∈k
    · simpa [d,hh] using hl t hh
    · simpa [d,hh] using unchanged t (e t) (ht t h)
  · have bt: (∏t∈s\k,d t)=∏t∈s\k,t^e t:=
      Finset.prod_congr rfl fun t h=>by simp [d,(Finset.mem_sdiff.mp h).2]
    have b0: (∏t∈k,d t)=∏t∈k,f t:=
      Finset.prod_congr rfl fun t h=>by simp [d,h]
    rw [←Finset.prod_sdiff (f:=d) hk,←Finset.prod_sdiff (f:=fun t=>t^e t) hk,
      bt,b0,mul_left_comm,hm]
theorem fb (n:ℕ) (hn:n≠0) (hs:¬Squarefree n) (h4:n≠4):
    ∃ (p P:ℕ) (d:ℕ→ℕ),p∈n.primeFactors∧P∈n.primeFactors∧
      (∀t∈n.primeFactors,p≤t∧t≤P)∧P∣d p∧
      (∀t∈n.primeFactors,n.factorization t+1≤d t)∧
      p* (∏t∈n.primeFactors,d t)=n:=by
  classical
  rw [Nat.squarefree_iff_factorization_le_one hn] at hs
  push Not at hs
  obtain ⟨r,hr⟩:=hs
  have e3:r∈n.primeFactors:=by
    change r∈n.factorization.support
    exact Finsupp.mem_support_iff.mpr (by omega)
  let s:=n.primeFactors
  have ho:s.Nonempty:=⟨r,e3⟩
  let p:=s.min' ho
  let P:=s.max' ho
  have hp:p∈s:=Finset.min'_mem _ _
  have hP:P∈s:=Finset.max'_mem _ _
  have hb (t:ℕ) (h:t∈s):p≤t∧t≤P:=
    ⟨Finset.min'_le _ _ h,Finset.le_max' _ _ h⟩
  have ht (t:ℕ) (h:t∈s):2≤t:=(Nat.prime_of_mem_primeFactors h).two_le
  have he (t:ℕ) (h:t∈s):0<n.factorization t:=by
    change t∈n.factorization.support at h
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
  have dP:=Nat.prod_primeFactors_pow_factorization hn
  suffices hall:∃d:ℕ→ℕ,P∣d p∧ (∀t∈s,n.factorization t+1≤d t)∧
      p* (∏t∈s,d t)=∏t∈s,t^n.factorization t by
    obtain ⟨d,h1,h2,h3⟩:=hall
    exact ⟨p,P,d,hp,hP,hb,h1,h2,h3.trans dP.symm⟩
  have e6:=ht p hp
  have hJ:=hb r e3
  have hN:=he P hP
  have hQ:=he p hp
  by_cases hh:p=P
  · have hH:r=p:=by omega
    have e4:s={p}:=by
      ext t
      simp only [Finset.mem_singleton]
      exact ⟨fun h=>by have :=hb t h;omega,fun h=>by simpa [h] using hp⟩
    have h0:n=p^n.factorization p:=by
      change n=∏t∈s,t^n.factorization t at dP
      simpa [e4] using dP
    have hM:2≤n.factorization p:=by rw [hH] at hr;omega
    obtain ⟨a,ha⟩:∃a,n.factorization p=a+2:=⟨n.factorization p-2,by omega⟩
    have hA:a+3≤p^(a+1):=by
      by_cases h6:p=2
      · have hB:a≠0:=by
          intro h
          rw [ha,h,h6] at h0
          norm_num at h0
          omega
        obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hB
        simpa [h6,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          (fM b).1
      · exact (ch p a (by omega)).1
    refine ⟨fun _=>p^(a+1), ?_, ?_, ?_⟩
    · rw [←hh,pow_succ]
      exact dvd_mul_left _ _
    · intro t h
      have hv:t=p:=by simpa [e4] using h
      simpa [hv,ha,Nat.add_assoc] using hA
    · simp [e4,ha,pow_succ,Nat.mul_comm]
  · have er:p≠P:=hh
    have b0:P≠p:=Ne.symm er
    have e5:3≤P:=by have :=hb P hP;omega
    have es (f:ℕ→ℕ)
        (hF:n.factorization p+1≤f p)
        (hE:n.factorization P+1≤f P) (hu:P∣f p)
        (hm:p*f p*f P=p^(n.factorization p)*P^(n.factorization P)):
        ∃d:ℕ→ℕ,P∣d p∧ (∀t∈s,n.factorization t+1≤d t)∧
          p* (∏t∈s,d t)=∏t∈s,t^n.factorization t:=by
      apply d1 s {p,P} _ f _ _ (by
        intro t h
        simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact hp
        · exact hP) (by simp) ht
      · intro t h
        simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl | rfl
        · exact hF
        · exact hE
      · exact hu
      · simpa [er,Nat.mul_assoc] using hm
    by_cases dr:r=p
    · obtain ⟨a,ha⟩:∃a,n.factorization p=a+2:=
        ⟨n.factorization p-2,by simpa [dr] using (show n.factorization r=n.factorization r-2+2 by omega)⟩
      obtain ⟨c,hc⟩:∃c,n.factorization P=c+1:=⟨n.factorization P-1,by omega⟩
      obtain ⟨h1,h2,h3,bt⟩:=fS p P a c e6 e5
      apply es (fun t=>if t=p then P*p^a else p*P^c)
      · simpa [ha,hc,b0,Nat.add_assoc] using h1
      · simpa [ha,hc,b0,Nat.add_assoc] using h2
      · simp
      · simpa [ha,hc,b0,Nat.add_assoc] using bt
    · by_cases c2:r=P
      · obtain ⟨a,ha⟩:∃a,n.factorization p=a+1:=⟨n.factorization p-1,by omega⟩
        obtain ⟨c,hc⟩:∃c,n.factorization P=c+2:=
          ⟨n.factorization P-2,by simpa [c2] using (show n.factorization r=n.factorization r-2+2 by omega)⟩
        obtain ⟨h1,h2,h3,bt⟩:=fR p P a c e6 e5
        apply es (fun t=>if t=p then P*p^a else P^(c+1))
        · simpa [ha,hc,b0,Nat.add_assoc] using h1
        · simpa [ha,hc,b0,Nat.add_assoc] using h2
        · simp
        · simpa [ha,hc,b0,Nat.add_assoc] using bt
      · have hC:3≤r:=by omega
        obtain ⟨a,ha⟩:∃a,n.factorization p=a+1:=⟨n.factorization p-1,by omega⟩
        obtain ⟨b,hl⟩:∃b,n.factorization r=b+2:=⟨n.factorization r-2,by omega⟩
        obtain ⟨c,hc⟩:∃c,n.factorization P=c+1:=⟨n.factorization P-1,by omega⟩
        obtain ⟨h1,h2,h3,bt,h5⟩:=fw p r P a b c e6 hC e5
        let f (t:ℕ):=if t=p then P*p^a else if t=r then r^(b+1) else r*P^c
        apply d1 s {p,r,P} _ f _ _
          (by
            intro t h
            simp only [Finset.mem_insert,Finset.mem_singleton] at h
            rcases h with rfl | rfl | rfl
            · exact hp
            · exact e3
            · exact hP) (by simp) ht
        · intro t h
          simp only [Finset.mem_insert,Finset.mem_singleton] at h
          rcases h with rfl | rfl | rfl
          · simpa [f,ha,Nat.add_assoc] using h1
          · simpa [f,dr,hl,Nat.add_assoc] using h2
          · simpa [f,b0,Ne.symm c2,hc,Nat.add_assoc] using h3
        · simp [f]
        · simpa [f,er,Ne.symm dr,dr,c2,b0,Ne.symm c2,ha,hl,hc,Nat.mul_assoc] using h5
theorem fk (n:ℕ) (hn:n≠0) (d:ℕ→ℕ)
    (hd:∀r∈n.primeFactors,n.factorization r+1≤d r):
    n∣ (∏r∈n.primeFactors,r^(d r-1))∧
      (∏r∈n.primeFactors,r^(d r-1)).divisors.card=∏r∈n.primeFactors,d r:=by
  constructor
  · calc
      n=∏r∈n.primeFactors,r^n.factorization r:=Nat.prod_primeFactors_pow_factorization hn
      _∣ _:=by
        apply Finset.prod_dvd_prod_of_dvd
        intro r hr
        have :=hd r hr
        exact pow_dvd_pow r (by omega)
  · rw [←ArithmeticFunction.sigma_zero_apply]
    calc
      _=∏r∈n.primeFactors,ArithmeticFunction.sigma 0 (r^(d r-1)):=by
        apply ArithmeticFunction.IsMultiplicative.map_prod _ ArithmeticFunction.isMultiplicative_sigma
        intro x hx y hy b0
        exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hx)
          (Nat.prime_of_mem_primeFactors hy) b0
      _=_:=by
        apply Finset.prod_congr rfl
        intro r hr
        rw [ArithmeticFunction.sigma_zero_apply_prime_pow (Nat.prime_of_mem_primeFactors hr)]
        have :=hd r hr
        omega
theorem fe (p:ℕ) (hp:2≤p):
    16*p*3^ (p-1)≤10^p:=by
  have aux (k:ℕ):16* (k+2)*3^ (k+1)≤10^ (k+2):=by
    induction k with
    | zero=>decide
    | succ k ih=>
      calc
        16* (k+1+2)*3^ (k+1+1)
            =(16* (k+1+2)*3)*3^ (k+1):=by rw [pow_succ 3 (k+1)];ring
        _≤ (10* (16* (k+2)))*3^ (k+1):=Nat.mul_le_mul_right _ (by omega)
        _=10* (16* (k+2)*3^ (k+1)):=by ring
        _≤10*10^ (k+2):=Nat.mul_le_mul_left _ ih
        _=10^ (k+1+2):=by rw [show k+1+2=(k+2)+1 by omega,pow_succ 10 (k+2)];ring
  simpa only [show p-2+2=p by omega,show p-2+1=p-1 by omega] using aux (p-2)
theorem d0 (p m B:ℕ) (hp:2≤p) (hm:3≤ m) (hB:B≤ (4*p)^m):
    B*3^ ((p-1)*m)<10^ (p*m-1):=by
  have b0:4^m* (B*3^((p-1)*m))≤10^(p*m):=calc
    4^m* (B*3^((p-1)*m))≤4^m* ((4*p)^m* (3^(p-1))^m):=by rw [pow_mul];gcongr
    _=(16*p*3^(p-1))^m:=by
      simp only [show 16*p*3^(p-1)=4*((4*p)*3^(p-1)) by ring,mul_pow]
    _≤ (10^p)^m:=Nat.pow_le_pow_left (fe p hp) _
    _=10^(p*m):=(pow_mul _ _ _).symm
  have h4:10<4^m:=lt_of_lt_of_le (by decide :10<4^3)
    (Nat.pow_le_pow_right (by decide) hm)
  have dr:0<p*m:=Nat.mul_pos (by omega) (by omega)
  have bt:10^(p*m)=10*10^(p*m-1):=by
    conv_lhs=>rw [show p*m=(p*m-1)+1 by omega,pow_succ]
    exact Nat.mul_comm _ _
  by_contra! h
  have hle:=Nat.mul_le_mul_left (4^m) h
  have c2:=Nat.mul_lt_mul_of_pos_right h4 (show 0<10^(p*m-1) by positivity)
  omega
theorem ff (w:List ℕ):
    1+w.sum≤ (w.map (fun a=>a+1)).prod:=by
  induction w with
  | nil=>decide
  | cons a t ih=>
    simp only [List.sum_cons,List.map_cons,List.prod_cons]
    calc
      1+ (a+t.sum)≤ (a+1)* (1+t.sum):=by nlinarith [Nat.zero_le (a*t.sum)]
      _≤_:=Nat.mul_le_mul_left _ ih
theorem fI (a:ℕ) (t:List (ℕ×ℕ)) (hb:∀z∈t,z.1≤a):
    (t.map (fun z=>z.1^z.2)).prod≤2^(a*(t.map Prod.snd).sum):=by
  induction t with
  | nil=>simp
  | cons z t ih=>
    have hz:z.1≤2^a:=(hb z (by simp)).trans (Nat.lt_two_pow_self (n:=a)).le
    have ht:=ih (fun w hw=>hb w (List.mem_cons_of_mem _ hw))
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    calc
      z.1^z.2* (t.map (fun w=>w.1^w.2)).prod
          ≤ (2^a)^z.2*2^(a*(t.map Prod.snd).sum):=
        Nat.mul_le_mul (Nat.pow_le_pow_left hz _) ht
      _=2^(a*(z.2+(t.map Prod.snd).sum)):=by
        rw [←pow_mul,←pow_add,Nat.mul_add]
theorem fj (p a:ℕ) (t:List (ℕ×ℕ)) (hp:0<p)
    (hb:∀z∈t,z.1≤a):
    p^(a-1)* (t.map (fun z=>z.1^z.2)).prod≤
      (2*p)^(a*(t.map (fun z=>z.2+1)).prod):=by
  let T:=(t.map (fun z=>z.2+1)).prod
  let S:=(t.map Prod.snd).sum
  have hs:1+S≤T:=by
    simpa only [S,T,List.map_map,Function.comp_def] using ff (t.map Prod.snd)
  have b0:a≤a*T:=calc
    a=a*1:=by simp
    _≤a*T:=Nat.mul_le_mul_left a (by omega)
  change p^(a-1)*_≤ (2*p)^(a*T)
  calc
    _≤p^(a*T)*2^(a*S):=
      Nat.mul_le_mul (Nat.pow_le_pow_right hp (by omega)) (fI a t hb)
    _≤p^(a*T)*2^(a*T):=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left a (by omega)))
    _=_:=by rw [mul_pow];exact Nat.mul_comm _ _
theorem f9 (s:Finset ℕ) (p:ℕ) (d:ℕ→ℕ)
    (bt:0<p) (hp:p∈s) (hd:∀r∈s,0<d r) (hr:∀r∈s,r≤d p):
    (∏r∈s,r^(d r-1))≤ (2*p)^(∏r∈s,d r):=by
  let t:=(s.erase p).toList.map (fun r=> (r,d r-1))
  have ht:∀z∈t,z.1≤d p:=by
    intro z hz
    obtain ⟨r,b0,rfl⟩:=List.mem_map.mp hz
    exact hr r (Finset.mem_of_mem_erase (Finset.mem_toList.mp b0))
  have hb:=fj p (d p) t bt ht
  simp only [t,List.map_map,Function.comp_def,Finset.prod_map_toList] at hb
  have he: (∏r∈s.erase p,(d r-1+1))=∏r∈s.erase p,d r:=by
    apply Finset.prod_congr rfl
    intro r h
    have :=hd r (Finset.mem_of_mem_erase h)
    omega
  rw [he] at hb
  simpa only [Finset.mul_prod_erase s (fun r=>r^(d r-1)) hp,Finset.mul_prod_erase s d hp] using hb
theorem bL {n b p m q:ℕ} (hp:0<p)
    (hn:n=p*m) (hd:n∣b) (hc:b.divisors.card=m)
    (hq:q.Prime) (b0:Nat.Coprime b q)
    (hl:10^ (n-1)≤b*q^ (p-1)) (hu:b*q^ (p-1)<10^n):
    Candidate n (b*q^ (p-1)):=by
  refine ⟨dvd_mul_of_dvd_left hd _,hl,hu, ?_⟩
  have hmul:Nat.Coprime b (q^ (p-1)):=b0.pow_right _
  rw [hmul.card_divisors_mul,hc,←ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_zero_apply_prime_pow hq,hn]
  rw [show p-1+1=p by omega,Nat.mul_comm]
theorem fh {n b p R:ℕ} (hn:0<n) (hb:0<b) (hR:0<R)
    (hp:p=2∨p=3) (dr:b*R^ (p-1)≤10^ (n-1)):
    ∃q:ℕ,q.Prime∧R<q∧10^ (n-1)≤b*q^ (p-1)∧
      b*q^ (p-1)<10^n:=by
  let L:ℕ:=10^ (n-1)
  have b0:R^ (p-1)≤L/b:=(Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using dr)
  have dP:∃s:ℕ,R≤ s∧s^ (p-1)≤L/b∧
      ∀q:ℕ,s<q→L/b<q^ (p-1):=by
    rcases hp with rfl | rfl
    · exact ⟨L/b,by simpa using b0,by simp,by simp⟩
    · refine ⟨(L/b).sqrt,Nat.le_sqrt'.mpr b0,Nat.sqrt_le' _, ?_⟩
      intro q hq
      exact Nat.sqrt_lt'.mp hq
  obtain ⟨s,e4,hs,e5⟩:=dP
  obtain ⟨q,hq,bt,e3⟩:=Nat.exists_prime_lt_and_le_two_mul s (by omega)
  refine ⟨q,hq,lt_of_le_of_lt e4 bt, ?_, ?_⟩
  · simpa [Nat.mul_comm] using ((Nat.div_lt_iff_lt_mul hb).mp (e5 q bt)).le
  · have h4:2^ (p-1)≤4:=by rcases hp with rfl | rfl<;>decide
    have c2:s^ (p-1)*b≤L:=(Nat.le_div_iff_mul_le hb).mp hs
    have hL:0<L:=by dsimp [L];positivity
    calc
      b*q^ (p-1)≤b* ((2*s)^ (p-1)):=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e3 _)
      _=2^ (p-1)* (s^ (p-1)*b):=by rw [mul_pow];ring
      _≤4*L:=Nat.mul_le_mul h4 c2
      _<10*L:=by omega
      _=10^n:=by
        change 10*10^ (n-1)=10^n
        conv_rhs=>rw [show n=(n-1)+1 by omega,pow_succ]
        exact Nat.mul_comm _ _
theorem fc (m p:ℕ) (x:ℝ) (hp:p≤ m) (hm:0< m)
    (hx: (3:ℝ)^m<x): (p:ℝ)<Real.log x:=by
  have h3: (1:ℝ)<Real.log 3:=(Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  have hl:=Real.log_lt_log (by positivity :0< (3:ℝ)^m) hx
  rw [Real.log_pow] at hl
  have b0: (0:ℝ)< m:=by exact_mod_cast hm
  have bt: (p:ℝ)≤ m:=by exact_mod_cast hp
  nlinarith [mul_pos b0 (sub_pos.mpr h3)]
theorem fv:¬∃m:ℕ,Candidate 4 m:=by
  rintro ⟨m,hdiv,bt,_,c2⟩
  rcases hdiv with ⟨k,rfl⟩
  norm_num at bt
  have hk:250≤k:=by omega
  let s:Finset ℕ:={1,2,4,2*k,4*k}
  have b0:s⊆ (4*k).divisors:=by
    intro d hd
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_,by omega⟩
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact ⟨2*k,by omega⟩
    · exact ⟨k,rfl⟩
    · exact ⟨2,by omega⟩
    · exact dvd_refl _
  have dr:s.card=5:=by
    simp [s,Finset.card_insert_of_notMem,show 1≠2*k by omega,
      show 1≠4*k by omega,show 2≠2*k by omega,show 2≠4*k by omega,
      show 4≠2*k by omega,show 4≠4*k by omega,show 2*k≠4*k by omega]
  have hle:=Finset.card_le_card b0
  omega
theorem cZ:∀n:ℕ,0<n→¬Squarefree n→n≠4→
  ∃p m B:ℕ,p.Prime∧n=p*m∧3≤ m∧p≤ m∧0<B∧
    n∣B∧B.divisors.card=m∧B≤(2*p)^m∧ (∀t∈n.primeFactors,p≤t)∧
    ∀q:ℕ,q.Prime→m<q→B.Coprime q:=by
  intro n hn hs h4
  obtain ⟨p,P,d,hp,hP,hext,c2,hd,e5⟩:=
    fb n hn.ne' hs h4
  let m:=∏t∈n.primeFactors,d t
  let B:=∏t∈n.primeFactors,t^(d t-1)
  have b0:=Nat.prime_of_mem_primeFactors hp
  have h6:=b0.two_le
  have bt (t:ℕ) (ht:t∈n.primeFactors):0<d t:=by have :=hd t ht;omega
  have e6:P≤d p:=Nat.le_of_dvd (bt p hp) c2
  have hm:0< m:=Finset.prod_pos (fun i hi=>bt i hi)
  have h3:=(hext p hp).2
  have dP:P≤ m:=Nat.le_of_dvd hm (c2.trans (Finset.dvd_prod_of_mem d hp))
  have h5:p≤ m:=h3.trans dP
  have dr:p*m=n:=e5
  have h0:3≤ m:=by
    by_contra! h
    have he:p=2:=by omega
    have es:m=2:=by omega
    rw [he,es] at dr
    omega
  obtain ⟨hdiv,e4⟩:=fk n hn.ne' d hd
  have hB:0<B:=Finset.prod_pos (fun t ht=>pow_pos (Nat.prime_of_mem_primeFactors ht).pos _)
  have e3:B≤ (2*p)^m:=f9 _ p d b0.pos hp bt
    (fun t ht=> (hext t ht).2.trans e6)
  refine ⟨p,m,B,b0,dr.symm,h0,h5,hB,hdiv,e4,e3,(fun t ht=> (hext t ht).1),?_⟩
  intro q hq er
  exact fK n q d hq (fun t ht=>lt_of_le_of_lt ((hext t ht).2.trans dP) er)
theorem fi (n:ℕ) (hn:0<n) (hs:¬Squarefree n)
    (h4:n≠4) (e4:2∣n∨3∣n):∃W,Candidate n W:=by
  obtain ⟨p,m,B,hp,b0,er,h5,hB,hdiv,dP,e3,bt,dr⟩:=
    cZ n hn hs h4
  have e6:=hp.two_le
  have e5:p=2∨p=3:=by
    rcases e4 with h | h
    · have ht:=bt 2 (Nat.mem_primeFactors.mpr ⟨by decide,h,hn.ne'⟩)
      omega
    · have ht:=bt 3 (Nat.mem_primeFactors.mpr ⟨by decide,h,hn.ne'⟩)
      omega
  have c2:=d0 p m B e6 er
    (e3.trans (Nat.pow_le_pow_left (by omega :2*p≤4*p) m))
  have hb:B*(3^m)^(p-1)≤10^(p*m-1):=by
    rw [←pow_mul,Nat.mul_comm m]
    exact c2.le
  obtain ⟨q,hq,h3,hl,hu⟩:=
    fh (n:=p*m) (by omega) hB (by positivity) e5 hb
  have h0:=unchanged 3 m (by decide)
  have es:m<q:=by omega
  exact ⟨_,bL hp.pos b0 hdiv dP hq (dr q hq es)
    (b0.symm▸hl) (b0.symm▸hu)⟩
end
end OMA.ca
namespace OMA.cY
theorem fl {x y:ℝ} (hx:0≤x) (c2:x≤y)
    (bt:Chebyshev.theta x<Chebyshev.theta y):
    ∃q:ℕ,q.Prime∧x<q∧ (q:ℝ)≤y:=by
  classical
  by_contra dr
  have heq:Nat.primesLE ⌊x⌋₊=Nat.primesLE ⌊y⌋₊:=by
    ext p
    constructor
    · exact fun hp=>Nat.primesLE_mono (Nat.floor_le_floor c2) hp
    · intro hp
      obtain ⟨dP,b0⟩:=Nat.mem_primesLE.mp hp
      have e4:=(Nat.le_floor_iff (hx.trans c2)).mp dP
      have e3: (p:ℝ)≤x:=le_of_not_gt fun h=>dr ⟨p,b0,h,e4⟩
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hx).mpr e3,b0⟩
  rw [Chebyshev.theta_eq_sum_primesLE x,Chebyshev.theta_eq_sum_primesLE y,heq] at bt
  exact (lt_irrefl _ bt)
end OMA.cY
namespace cm
open OMA.S_oeis_a182749
open OMA.ca
theorem f7 {x y:ℝ} (hx:1≤x) (b0:x≤y)
    (h:2*Real.sqrt y*Real.log y<Chebyshev.psi y-Chebyshev.psi x):
    ∃q:ℕ,q.Prime∧x<q∧ (q:ℝ)≤y:=by
  have hpow:=Chebyshev.psi_sub_theta_le (hx.trans b0)
  have bt:=Chebyshev.theta_le_psi x
  apply OMA.cY.fl (by linarith) b0
  linarith only [h,hpow,bt]
theorem f8 (es: (∀x:ℝ,(2:ℝ)^626≤x→1<Real.log x→
      ∃q:ℕ,q.Prime∧x<q∧ (q:ℝ)≤x* (1+2/Real.log x)))
    (finite:∀p m:ℕ,p.Prime→5≤p→p≤ m→m<396→
      (∀q∈ (p*m).primeFactors,p≤q)→¬Squarefree (p*m)→
      ∃W,Candidate (p*m) W):
    type_of%@OMA.S_oeis_a182749.main:=by
  intro n hn hs
  constructor
  · rintro hw rfl
    exact fv hw
  · intro h4
    by_cases b0:2∣n∨3∣n
    · exact fi n hn hs h4 b0
    obtain ⟨p,m,B,hp,rfl,hE,e4,hB,hdiv,h0,hh,ht,e6⟩:=
      cZ n hn hs h4
    have e3:5≤p:=by
      have hS:=hp.two_le
      have hJ:p≠2:=fun h=>b0 (Or.inl ⟨m,by rw [h]⟩)
      have hM:p≠3:=fun h=>b0 (Or.inr ⟨m,by rw [h]⟩)
      have hN:p≠4:=fun h=> (by decide :¬Nat.Prime 4) (h▸hp)
      omega
    by_cases hm:m<396
    · exact finite p m hp e3 e4 hm ht hs
    let k:=p-1
    let L:ℝ:=10^ (p*m-1)
    let x:ℝ:=(L/ (B:ℝ))^ (1/ (k:ℝ))
    have hk:0<k:=by dsimp [k];omega
    have hC: (0:ℝ)<k:=by exact_mod_cast hk
    have dr: (0:ℝ)<B:=by exact_mod_cast hB
    have ha:0<L/ (B:ℝ):=by dsimp [L];positivity
    have hx:0<x:=Real.rpow_pos_of_pos ha _
    have bt: (B:ℝ)*x^k=L:=by
      rw [←Real.rpow_natCast]
      dsimp only [x]
      rw [←Real.rpow_mul ha.le,one_div_mul_cancel hC.ne',Real.rpow_one]
      field_simp
    have e5:=d0 p m B hp.two_le hE
      (hh.trans (Nat.pow_le_pow_left (by omega :2*p≤4*p) m))
    have c2: (3:ℝ)^m<x:=by
      by_contra! h
      have H:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le h k) dr.le
      rw [bt,←pow_mul,Nat.mul_comm m k] at H
      have H': (B:ℝ)*3^ (k*m)<L:=by
        dsimp only [L,k]
        exact_mod_cast e5
      linarith
    have hH: (2:ℝ)^626≤x:=calc
      (2:ℝ)^626≤ (3:ℝ)^396:=by
        change (2:ℝ)^ (200+200+226:ℕ)≤ (3:ℝ)^ (198+198:ℕ)
        simp only [pow_add]
        norm_num
      _≤3^m:=pow_le_pow_right₀ (by norm_num) (by omega)
      _≤x:=c2.le
    have hQ:=fc m p x e4 (by omega) c2
    have hT: (5:ℝ)≤p:=by exact_mod_cast e3
    obtain ⟨q,hq,dP,hA⟩:=es x hH (by linarith)
    have hF:m<q:=by
      have hV:3^m<q:=by exact_mod_cast c2.trans dP
      have :=unchanged 3 m (by decide)
      omega
    have hl:10^ (p*m-1)≤B*q^ (p-1):=by
      have H:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le dP.le k) dr.le
      rw [bt] at H
      dsimp only [L,k] at H
      exact_mod_cast H
    have hu:B*q^ (p-1)<10^ (p*m):=by
      have h5:0<Real.log x:=by linarith
      have er: (q:ℝ)/x≤1+2/Real.log x:=
        (div_le_iff₀ hx).mpr (by simpa only [mul_comm x] using hA)
      have h3: (k:ℝ)* (2/Real.log x)<2:=by
        have hcast: (k:ℝ)=(p:ℝ)-1:=by
          dsimp [k]
          rw [Nat.cast_sub (by omega :1≤p)]
          norm_num
        rw [hcast,←mul_div_assoc,div_lt_iff₀ h5]
        linarith
      have ho:Real.exp 2< (10:ℝ):=calc
        Real.exp 2=Real.exp (1+1):=by norm_num
        _=Real.exp 1*Real.exp 1:=Real.exp_add _ _
        _<3*Real.exp 1:=mul_lt_mul_of_pos_right Real.exp_one_lt_three (Real.exp_pos _)
        _<3*3:=mul_lt_mul_of_pos_left Real.exp_one_lt_three (by norm_num)
        _<10:=by norm_num
      have h6: ((q:ℝ)/x)^k<10:=calc
        _≤ (Real.exp (2/Real.log x))^k:=
          pow_le_pow_left₀ (by positivity)
            (er.trans (by simpa only [add_comm] using Real.add_one_le_exp (2/Real.log x))) _
        _=Real.exp ((k:ℝ)* (2/Real.log x)):=(Real.exp_nat_mul _ _).symm
        _<Real.exp 2:=Real.exp_lt_exp.mpr h3
        _<10:=ho
      have H:=mul_lt_mul_of_pos_right h6 (show 0< (B:ℝ)*x^k by positivity)
      rw [div_pow] at H
      have he: ((q:ℝ)^k/x^k)* ((B:ℝ)*x^k)=(B:ℝ)*q^k:=by
        field_simp
      rw [he,bt] at H
      have hv:10*L=(10:ℝ)^ (p*m):=by
        dsimp [L]
        conv_rhs=>rw [show p*m=(p*m-1)+1 by
          have :=Nat.mul_pos hp.pos (by omega :0< m)
          omega,pow_succ]
        ring
      rw [hv] at H
      exact_mod_cast H
    exact ⟨_,bL hp.pos rfl hdiv h0 hq
      (e6 q hq hF) hl hu⟩
end cm
namespace OMA.bf
def H1:Prop:=∀x:ℝ,(2:ℝ)^626≤x→1<Real.log x→
  ∃q:ℕ,q.Prime∧x<q∧ (q:ℝ)≤x* (1+2/Real.log x)
def H2:Prop:=∀p m:ℕ,p.Prime→5≤p→p≤ m→m<396→
  (∀q∈ (p*m).primeFactors,p≤q)→¬Squarefree (p*m)→
  ∃W,OMA.S_oeis_a182749.Candidate (p*m) W
theorem main:H1→H2→type_of%@OMA.S_oeis_a182749.main:=
  cm.f8
end OMA.bf
end
section
namespace cb
open MeasureTheory
def H1:Prop:=∀t:ℝ,(2:ℝ)^626≤t→
  ∃S:Finset ℂ,(∀z∈S,riemannZeta z=0∧2≤ |z.im|)∧
    |(∫u in (0:ℝ)..t,Chebyshev.psi u)-t^2/2| ≤
      4*t+t^2*∑z∈S,(analyticOrderNatAt riemannZeta z:ℝ)*
        Real.exp (-(1-z.re)*Real.log t-2*Real.log |z.im|)
theorem fY (f:ℝ→ℝ) (hf:Monotone f) (x h:ℝ) (hh:0≤h):
    (∫u in (0:ℝ)..(x+2*h),f u)+ (∫u in (0:ℝ)..x,f u)-
      2* (∫u in (0:ℝ)..(x+h),f u)≤h* (f (x+2*h)-f x):=by
  have left :=intervalIntegral.integral_mono_on
    (μ:=volume) (f:=fun _=>f x) (g:=f)
    (show x≤x+h by linarith) intervalIntegrable_const hf.intervalIntegrable
    (fun _ ht=>hf ht.1)
  have right :=intervalIntegral.integral_mono_on
    (μ:=volume) (f:=f) (g:=fun _=>f (x+2*h))
    (show x+h≤x+2*h by linarith) hf.intervalIntegrable intervalIntegrable_const
    (fun _ ht=>hf ht.2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at left right
  have split (a b:ℝ): (∫u in (0:ℝ)..a,f u)+ (∫u in a..b,f u)=
      (∫u in (0:ℝ)..b,f u):=
    intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable
  linarith only [left,right,split x (x+h),split (x+h) (x+2*h)]
theorem gj {x:ℝ} (hx: (2:ℝ)^626≤x):400≤Real.log x:=by
  have he:=Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at he
  norm_num only [Nat.cast_ofNat] at he
  linarith only [he,Real.log_two_gt_d9]
theorem d9 {x:ℝ} (hx:0<x) (hl:400≤Real.log x):
    800* (Real.log x)^2<Real.sqrt x:=by
  have ht:=Real.pow_div_factorial_le_exp (Real.log x/2) (by linarith) 5
  rw [Real.exp_half,Real.exp_log hx] at ht
  norm_num [Nat.factorial] at ht
  have h3:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤400) hl 3
  have b0: (0:ℝ)< (Real.log x)^2:=pow_pos (by linarith) _
  have hh:=mul_le_mul_of_nonneg_right h3 b0.le
  linarith only [ht,hh,b0]
theorem g6 {x h:ℝ} (hx:1≤x) (hl:400≤Real.log x)
    (hw:x/Real.log x≤h) (hy:x+2*h≤81/80*x):
    2*Real.sqrt (x+2*h)*Real.log (x+2*h)<h/100:=by
  have b0:0<x:=by linarith
  have bt:0<Real.log x:=by linarith
  have hh:0<h:=lt_of_lt_of_le (by positivity) hw
  have hs:=d9 b0 hl
  have h1:Real.sqrt (x+2*h)≤2*Real.sqrt x:=by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow,Real.sq_sqrt b0.le]
    linarith
  have h2:Real.log (x+2*h)≤2*Real.log x:=by
    have ha:=Real.log_le_log (by positivity :0<x+2*h) hy
    rw [Real.log_mul (by norm_num) b0.ne'] at ha
    linarith only [ha,hl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<81/80)]
  have h3:=mul_lt_mul_of_pos_left hs (Real.sqrt_pos.mpr b0)
  rw [←sq,Real.sq_sqrt b0.le] at h3
  calc
    _≤2* (2*Real.sqrt x)* (2*Real.log x):=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
        (Real.log_nonneg (by linarith)) (by positivity)
    _< (x/Real.log x)/100:=by
      rw [lt_div_iff₀ (by norm_num),lt_div_iff₀ bt]
      linarith only [h3]
    _≤_:=by linarith only [hw]
theorem fP {x t d:ℝ} (hx:0<x) (hl:400≤Real.log x)
    (ht:x≤t) (dr:t≤81/80*x):
    (6/25)* (d* (t/Real.log t))^2≤ (247/1000)* (d* (x/Real.log x))^2:=by
  have b0:0<Real.log x:=by linarith
  have c2:=hx.trans_le ht
  have bt:=Real.log_le_log hx ht
  have hb:t/Real.log t≤81/80* (x/Real.log x):=calc
    _≤t/Real.log x:=div_le_div_of_nonneg_left c2.le b0 bt
    _≤_:=by rw [←mul_div_assoc];exact div_le_div_of_nonneg_right dr b0.le
  have dP:=b0.trans_le bt
  rw [mul_pow d,mul_pow d,mul_left_comm (6/25:ℝ),mul_left_comm (247/1000:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg d)
  have hs:=pow_le_pow_left₀ (by positivity) hb 2
  linarith only [hs,sq_nonneg (x/Real.log x)]
theorem fL {x d:ℝ} (hx:1≤x) (hl:400≤Real.log x)
    (hd:1≤d) (bt:d≤5/2)
    (lo:∀t:ℝ,x≤t→
      t^2/2- (6/25)*(d*(t/Real.log t))^2≤∫u in (0:ℝ)..t,Chebyshev.psi u)
    (hi:∀t:ℝ,x≤t→
      (∫u in (0:ℝ)..t,Chebyshev.psi u)≤t^2/2+ (6/25)*(d*(t/Real.log t))^2):
    ∃q:ℕ,q.Prime∧x<q∧ (q:ℝ)≤x* (1+ (2*d)/Real.log x):=by
  let h:=d* (x/Real.log x)
  have b0:0<x:=by linarith
  have c2:0<Real.log x:=by linarith
  have dP:0<d:=by linarith
  have hh:0<h:=by unfold h;positivity
  have hw:x/Real.log x≤h:=le_mul_of_one_le_left (by positivity) hd
  have hy:x+2*h≤81/80*x:=by
    have e3:h≤x/160:=by
      unfold h
      rw [←mul_div_assoc,div_le_div_iff₀ c2 (by norm_num)]
      linarith only [mul_le_mul_of_nonneg_right bt b0.le,
        mul_le_mul_of_nonneg_left hl b0.le]
    linarith
  have ha:x≤x+h:=by linarith
  have hb:x≤x+2*h:=by linarith
  have er (t:ℝ) (ht:x≤t) (dr:t≤x+2*h):
      (6/25)*(d*(t/Real.log t))^2≤ (247/1000)*h^2:=
    fP b0 hl ht (dr.trans hy)
  have aD:h/100<Chebyshev.psi (x+2*h)-Chebyshev.psi x:=by
    apply (mul_lt_mul_iff_right₀ hh).mp
    have sec:=fY Chebyshev.psi Chebyshev.psi_mono x h hh.le
    linarith only [sec,lo x le_rfl,lo (x+2*h) hb,hi (x+h) ha,
      er x le_rfl hb,er (x+2*h) hb le_rfl,er (x+h) ha (by linarith),sq_pos_of_pos hh]
  rw [show x* (1+2*d/Real.log x)=x+2*h by unfold h;ring]
  exact cm.f7 hx hb ((g6 hx hl hw hy).trans aD)
theorem fJ {x I Z c:ℝ} (hx:0<x) (hl:400≤Real.log x)
    (he: |I-x^2/2| ≤4*x+x^2*Z) (hz: (Real.log x)^2*Z≤c):
    |I-x^2/2| ≤ (c+1/1000)*(x/Real.log x)^2:=by
  have b0:0<Real.log x:=by linarith
  have hs:=d9 hx hl
  have hk:4000* (Real.log x)^2≤x:=by
    have hb:5≤Real.sqrt x:=by nlinarith only [hs,hl]
    have ha:=mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg x)
    rw [←sq,Real.sq_sqrt hx.le] at ha
    linarith only [hs,ha]
  apply he.trans
  rw [div_pow,←mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hk hx.le,
    mul_le_mul_of_nonneg_left hz (sq_nonneg x)]
end cb
theorem Complex.c9 {s:ℂ} (hs:∀m:ℕ,s≠-(m:ℂ)) (n:ℕ):
    Complex.digamma (s+n)=Complex.digamma s+∑k∈Finset.range n,(s+k)⁻¹:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    have b0 (m:ℕ):s+ (n:ℂ)≠-(m:ℂ):=fun h=>
      hs (m+n) (by push_cast at h⊢;linear_combination h)
    rw [show s+ ((n+1:ℕ):ℂ)=(s+ (n:ℂ))+1 by push_cast;ring,
      Complex.digamma_apply_add_one _ b0,ih,Finset.sum_range_succ]
    ring
section
namespace a1
end a1
end
section
namespace a1
open ArithmeticFunction Real
end a1
end
section
open scoped BigOperators
namespace Real
lemma jU {r:ℝ} (hr:0≤r) (bt:r≤1/2) (m:ℕ):
    r^ (m+1)/ (1-r)≤2*r^ (m+1):=by
  have hpow:0≤r^ (m+1):=pow_nonneg hr _
  have b0: (1/2:ℝ)≤1-r:=by linarith
  calc
    r^ (m+1)/ (1-r)≤r^ (m+1)/ (1/2:ℝ):=by
      exact div_le_div_of_nonneg_left hpow (by positivity) b0
    _=2*r^ (m+1):=by ring
end Real
namespace Complex
open scoped BigOperators in
lemma jK {z:ℂ} (hz: ‖z‖ <1):
    -log (1-z)=∑' n:ℕ,z^ (n+1)/ (n+1):=by
  have h:=hasSum_taylorSeries_neg_log hz
  rw [←h.tsum_eq,h.summable.tsum_eq_zero_add]
  simp only [pow_zero,Nat.cast_zero,div_zero,zero_add,Nat.cast_add,Nat.cast_one]
noncomputable
def ak (m:ℕ) (z:ℂ):ℂ:=
  -logTaylor (m+1) (-z)
@[simp]
lemma kV (z:ℂ):ak 0 z=0:=by
  simp [ak,logTaylor_succ,logTaylor_zero]
@[simp]
lemma kz (m:ℕ):ak m 0=0:=by
  simp [ak,logTaylor_at_zero]
lemma kW (n:ℕ) (z:ℂ):
    logTaylor (n+1) (-z)=logTaylor n (-z)-z^n/n:=by
  rw [logTaylor_succ,Pi.add_apply]
  have b0: (-1:ℂ)^ (n+1)* (-z)^n=-z^n:=by
    have bt: (-z)^n=(((-1:ℂ)*z)^n):=by simp
    rw [bt,mul_pow,←mul_assoc,←pow_add]
    have hpow: (-1:ℂ)^ (n+1+n)=(-1:ℂ):=by
      rw [show n+1+n=2*n+1 by omega,pow_add,pow_mul]
      norm_num
    rw [hpow]
    ring
  rw [show (-1:ℂ)^ (n+1)* (-z)^n/n=-(z^n/n) by
    rw [b0]
    ring]
  abel
lemma k8 (m:ℕ) (z:ℂ):
    logTaylor (m+1) (-z)=-∑k∈Finset.range m,z^ (k+1)/ (k+1):=by
  induction m with
  | zero=>
      simp [logTaylor_succ,logTaylor_zero]
  | succ m hm=>
      rw [kW,hm,Finset.sum_range_succ]
      have hcast: ((m+1:ℕ):ℂ)=(1+ (m:ℂ)):=by
        simp [Nat.cast_add,Nat.cast_one,add_comm]
      rw [hcast]
      ring_nf
lemma cI (m:ℕ) (z:ℂ):
    ak m z=∑k∈Finset.range m,z^ (k+1)/ (k+1):=by
  simpa [ak] using congrArg Neg.neg (k8 m z)
lemma jy (m:ℕ) (z:ℂ):
    HasDerivAt (ak m) (∑j∈Finset.range m,z^j) z:=by
  cases m with
  | zero=>
      have hzero:ak 0=fun _:ℂ↦ (0:ℂ):=by
        funext w
        exact kV w
      simpa [hzero] using (hasDerivAt_const z (c:=(0:ℂ)))
  | succ m=>
      have hsum:
          (∑j∈Finset.range (m+1),z^j)=
            ∑j∈Finset.range (m+1),(-1)^j* (-z)^j:=by
        refine Finset.sum_congr rfl ?_
        intro j hj
        symm
        calc
          (-1:ℂ)^j* (-z)^j=(-1:ℂ)^j* (((-1:ℂ)*z)^j):=by simp
          _=((-1:ℂ)^j* (-1:ℂ)^j)*z^j:=by rw [mul_pow];ring
          _=z^j:=by
                rw [←pow_add,show j+j=2*j by omega,pow_mul]
                norm_num
      rw [hsum]
      simpa [ak] using!
        (((hasDerivAt_logTaylor (m+1) (-z)).comp z (hasDerivAt_neg z)).neg)
lemma dX (m:ℕ):
    Differentiable ℂ (fun z:ℂ=>ak m z):=by
  intro z
  exact (jy m z).differentiableAt
noncomputable
def aj (m:ℕ) (z:ℂ):ℂ:=
  ∑' k,z^ (m+1+k)/ (m+1+k)
lemma kI {z:ℂ} (hz: ‖z‖ <1) (m:ℕ):
    Summable (fun k=>z^ (m+1+k)/ ((m+1+k):ℂ)):=by
  have b0:Summable (fun k:ℕ=> ‖z‖ ^k):=
    summable_geometric_of_lt_one (norm_nonneg z) hz
  refine Summable.of_norm_bounded (g:=fun k=> ‖z‖ ^k) b0 ?_
  intro k
  rw [norm_div,norm_pow]
  have h1: (1:ℝ)≤ (m+1+k:ℝ):=by
    have : (0:ℝ)≤ (m+k:ℝ):=by positivity
    nlinarith
  have bt: ‖(↑m+1+↑k:ℂ)‖ =(m+1+k:ℝ):=by
    simpa [Nat.cast_add,Nat.cast_one,add_assoc,add_comm,add_left_comm] using
      (Complex.norm_natCast (m+1+k))
  rw [bt]
  calc
    ‖z‖ ^ (m+1+k)/ (m+1+k:ℝ)≤ ‖z‖ ^ (m+1+k):=by
      exact div_le_self (pow_nonneg (norm_nonneg z) _) h1
    _= ‖z‖ ^ (m+1)* ‖z‖ ^k:=by rw [pow_add]
    _≤1* ‖z‖ ^k:=by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg z) k)
          exact pow_le_one₀ (norm_nonneg z) (le_of_lt hz)
    _= ‖z‖ ^k:=one_mul _
lemma kQ {z:ℂ} (hz: ‖z‖ <1) (m:ℕ):
    ‖aj m z‖ ≤ ‖z‖ ^ (m+1)/ (1- ‖z‖):=by
  dsimp only [aj]
  have c2:Summable (fun k=> ‖z‖ ^ (m+1+k)):=by
    simpa [pow_add] using
      (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (‖z‖ ^ (m+1))
  have bt:Summable (fun k=> ‖z^ (m+1+k)/ ((m+1+k):ℂ)‖):=by
    refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) ?_ c2
    intro k
    rw [norm_div,norm_pow]
    have b0: ‖(↑m+1+↑k:ℂ)‖ =(m+1+k:ℝ):=by
      simpa [Nat.cast_add,Nat.cast_one,add_assoc,add_comm,add_left_comm] using
        (Complex.norm_natCast (m+1+k))
    rw [b0]
    have hm:1≤ (m+1+k:ℝ):=by
      have : (0:ℝ)≤ (m+k:ℝ):=by positivity
      nlinarith
    exact div_le_self (pow_nonneg (norm_nonneg z) _) hm
  calc
    ‖∑' k,z^ (m+1+k)/ ((m+1+k):ℂ)‖
        ≤∑' k, ‖z^ (m+1+k)/ ((m+1+k):ℂ)‖ :=
          norm_tsum_le_tsum_norm bt
    _≤∑' k, ‖z‖ ^ (m+1+k):=by
          refine bt.tsum_le_tsum ?_ c2
          intro k
          rw [norm_div,norm_pow]
          have hm:1≤ (m+1+k:ℝ):=by
            have : (0:ℝ)≤ (m+k:ℝ):=by positivity
            nlinarith
          have b0: ‖(↑m+1+↑k:ℂ)‖ =(m+1+k:ℝ):=by
            simpa [Nat.cast_add,Nat.cast_one,add_assoc,add_comm,add_left_comm] using
              (Complex.norm_natCast (m+1+k))
          rw [b0]
          exact div_le_self (pow_nonneg (norm_nonneg z) _) hm
    _= ‖z‖ ^ (m+1)/ (1- ‖z‖):=by
          have h_eq:
              (fun k=> ‖z‖ ^ (m+1+k))=fun k=> ‖z‖ ^ (m+1)* ‖z‖ ^k:=by
            ext k
            rw [pow_add]
          rw [h_eq,tsum_mul_left]
          have dr:=hasSum_geometric_of_lt_one (norm_nonneg z) hz
          rw [dr.tsum_eq,div_eq_mul_inv]
lemma e9 {z:ℂ} (hz: ‖z‖ <1) (b0: ‖z‖ ≤1/2) (m:ℕ):
    ‖aj m z‖ ≤2* ‖z‖ ^ (m+1):=
  (kQ hz m).trans (Real.jU (norm_nonneg z) b0 m)
lemma iA (m:ℕ) (z:ℂ):
    ‖ak m z‖ ≤ (m:ℝ)*max 1 (‖z‖ ^m):=by
  have hsum:
      ‖ak m z‖ ≤∑k∈Finset.range m, ‖z^ (k+1)/ (k+1)‖ :=by
    rw [cI]
    exact norm_sum_le _ _
  have e5:∀k∈Finset.range m, ‖z^ (k+1)/ (k+1)‖ ≤ max 1 (‖z‖ ^m):=by
    intro k hk
    rw [norm_div,norm_pow]
    have er: (1:ℝ)≤ (k:ℝ)+1:=by
      have bt: (1:ℕ)≤k+1:=Nat.succ_le_succ (Nat.zero_le k)
      exact_mod_cast bt
    have dP: ‖((k:ℂ)+1)‖ =(k:ℝ)+1:=by
      simpa [Nat.cast_add,Nat.cast_one,add_assoc,add_comm,add_left_comm] using
        (Complex.norm_natCast (k+1))
    have e4:k+1≤ m:=Nat.succ_le_iff.2 (Finset.mem_range.1 hk)
    have c2: ‖z‖ ^ (k+1)≤ max 1 (‖z‖ ^m):=by
      have es:0≤ ‖z‖ :=norm_nonneg z
      by_cases b0: ‖z‖ ≤ (1:ℝ)
      · have : ‖z‖ ^ (k+1)≤1:=by exact pow_le_one₀ es b0
        exact this.trans (le_max_left _ _)
      · have e6: (1:ℝ)≤ ‖z‖ :=le_of_lt (lt_of_not_ge b0)
        have : ‖z‖ ^ (k+1)≤ ‖z‖ ^m:=pow_le_pow_right₀ e6 e4
        exact this.trans (le_max_right _ _)
    calc
      ‖z‖ ^ (k+1)/ ‖((k:ℂ)+1)‖ = ‖z‖ ^ (k+1)/ ((k:ℝ)+1):=by simp [dP]
      _≤ ‖z‖ ^ (k+1):=by
            exact div_le_self (pow_nonneg (norm_nonneg z) _) er
      _≤ max 1 (‖z‖ ^m):=c2
  have dr:
      (∑k∈Finset.range m, ‖z^ (k+1)/ (k+1)‖)≤
        ∑_k∈Finset.range m,max 1 (‖z‖ ^m):=
    Finset.sum_le_sum (fun k hk=>e5 k hk)
  have e3:∑_k∈Finset.range m,max 1 (‖z‖ ^m)=(m:ℝ)*max 1 (‖z‖ ^m):=by
    simp [Finset.sum_const]
  exact hsum.trans (dr.trans_eq e3)
lemma hO {z:ℂ} (hz: ‖z‖ <1) (m:ℕ):
    -log (1-z)=ak m z+aj m z:=by
  let f:ℕ→ℂ:=fun k↦z^ (k+1)/ ((k:ℂ)+1)
  have b0:Summable f:=by
    simpa [f,Nat.cast_add,Nat.cast_one,add_assoc,add_comm,add_left_comm] using
      (kI hz 0)
  have bt:=b0.sum_add_tsum_nat_add m
  rw [jK hz,cI,←bt]
  congr 1
  dsimp only [aj]
  refine tsum_congr fun k↦ ?_
  simp only [f,Nat.cast_add]
  ring_nf
end Complex
end
section
noncomputable section
namespace Complex
variable {z:ℂ}
theorem eQ (z:ℂ):-‖z‖ ≤z.re:=
  neg_le_of_abs_le (abs_re_le_norm z)
lemma jm (u:ℂ) (n:ℕ) (hu: (1:ℝ)≤ ‖u‖):
    ‖(u^n)⁻¹‖ ≤1:=by
  have bt: (1:ℝ)≤ ‖u^n‖ :=by
    rw [Complex.norm_pow]
    exact one_le_pow₀ hu
  calc ‖(u^n)⁻¹‖ = ‖(1:ℂ)/u^n‖ :=by rw [inv_eq_one_div]
    _=1/ ‖u^n‖ :=by
        have b0: ‖(1:ℂ)‖ =(1:ℝ):=by simpa using Complex.norm_natCast 1
        rw [Complex.norm_div,b0]
    _≤1:=by simpa [one_div] using inv_le_one_of_one_le₀ bt
end Complex
end
end
section
noncomputable section
open scoped BigOperators
open Set
namespace Complex
def a4 (m:ℕ) (z:ℂ):ℂ:=
  (1-z)*exp (ak m z)
lemma eo (m:ℕ) (z:ℂ):
    a4 m z=(1-z)*exp (ak m z):=by
  simp [a4]
@[simp]
lemma lU (m:ℕ):a4 m 0=1:=by
  simp [a4,kz]
lemma bY (m:ℕ) (z:ℂ):
    a4 m z=0↔z=1:=by
  constructor
  · intro hz
    rw [a4] at hz
    rcases mul_eq_zero.mp hz with h1 | h2
    · exact (sub_eq_zero.mp h1).symm
    · exact absurd h2 (exp_ne_zero _)
  · rintro rfl
    simp [a4]
lemma dW (m:ℕ) (z:ℂ):
    a4 m z≠0↔z≠1:=by
  simpa [ne_eq] using (not_congr (bY (m:=m) (z:=z)))
lemma iS (m:ℕ) {z:ℂ} (hz:z≠1):
    a4 m z≠0:=
  (dW (m:=m) (z:=z)).2 hz
lemma bl (m:ℕ):
    Differentiable ℂ (fun z:ℂ=>a4 m z):=by
  simpa [a4] using!
    ((differentiable_const (c:=(1:ℂ))).sub differentiable_id).mul
      (differentiable_exp.comp (dX m))
theorem i9 (m:ℕ) {a:ℂ} (ha:a≠0):
    analyticOrderAt (fun z:ℂ=>a4 m (z/a)) a=(1:ℕ∞):=by
  set F:ℂ→ℂ:=fun z=>a4 m (z/a)
  have hF:AnalyticAt ℂ F a:=by
    have hdiv:Differentiable ℂ (fun z:ℂ=>z/a):=by
      simp [div_eq_mul_inv]
    have bt:Differentiable ℂ F:=(bl m).comp hdiv
    exact Differentiable.analyticAt (f:=F) bt a
  let g:ℂ→ℂ:=fun z=> (-a⁻¹)*Complex.exp (ak m (z/a))
  have hg:AnalyticAt ℂ g a:=by
    have hdiv:Differentiable ℂ (fun z:ℂ=>z/a):=by
      simp [div_eq_mul_inv]
    have e3:Differentiable ℂ (fun z:ℂ=>ak m (z/a)):=
      (dX m).comp hdiv
    have dr:Differentiable ℂ (fun z:ℂ=>Complex.exp (ak m (z/a))):=
      (Complex.differentiable_exp).comp e3
    have b0:Differentiable ℂ g:=by
      simpa [g] using dr.const_mul (-a⁻¹:ℂ)
    exact Differentiable.analyticAt (f:=g) b0 a
  have e4:g a≠0:=by
    have hconst: (-a⁻¹:ℂ)≠0:=by simp [ha]
    have c2:Complex.exp (ak m (a/a))≠0:=
      Complex.exp_ne_zero (ak m (a/a))
    simpa [g] using mul_ne_zero hconst c2
  refine (hF.analyticOrderAt_eq_natCast (n:=1)).2 ?_
  refine ⟨g,hg,e4, ?_⟩
  refine Filter.Eventually.of_forall ?_
  intro z
  have dP: (1-z/a)=(z-a)* (-a⁻¹):=by
    have h1: (1:ℂ)=a*a⁻¹:=by simp [ha]
    simp [div_eq_mul_inv,h1]
    ring
  simp only [F,g,pow_one,smul_eq_mul]
  rw [eo]
  simp [dP,mul_assoc]
lemma e7 (m:ℕ) {z:ℂ} (hz: ‖z‖ <1) (c2:z≠1):
    a4 m z=exp (-aj m z):=by
  unfold a4
  have bt:1-z≠0:=sub_ne_zero.mpr c2.symm
  rw [←exp_log bt,←Complex.exp_add]
  have hsum:log (1-z)+ak m z=-aj m z:=by
    have b0:=hO hz m
    calc
      log (1-z)+ak m z
          =log (1-z)+ (ak m z+aj m z)-aj m z:=by ring
      _=log (1-z)+ (-log (1-z))-aj m z:=by rw [b0]
      _=-aj m z:=by ring
  simp [hsum]
theorem cB {m:ℕ} {z:ℂ} (hz: ‖z‖ ≤1/2):
    ‖a4 m z-1‖ ≤4* ‖z‖ ^ (m+1):=by
  by_cases hm:m=0
  · subst hm
    have e4: ‖(1-z)-1‖ ≤4* ‖z‖ ^1:=by
      have h: (1-z)-1=-z:=by ring
      calc
        ‖(1-z)-1‖ =‖-z‖ :=by simp [h]
        _= ‖z‖ :=norm_neg z
        _= ‖z‖ ^1:=by simp
        _≤4* ‖z‖ ^1:=by nlinarith [pow_nonneg (norm_nonneg z) 1]
    simpa [a4] using e4
  · have bt: ‖z‖ <1:=lt_of_le_of_lt hz (by norm_num)
    by_cases c2:z=1
    · exfalso;rw [c2] at hz;norm_num at hz
    have h_eq:a4 m z=exp (-aj m z):=
      e7 m bt c2
    rw [h_eq]
    have dr:=e9 bt hz m
    have dP:‖-aj m z‖ ≤1:=by
      simp only [norm_neg]
      have : ‖aj m z‖ ≤1:=by
        have e3:0< m:=Nat.pos_of_ne_zero hm
        have h2:2≤ m+1:=by
          exact Nat.succ_le_succ (Nat.succ_le_iff.2 e3)
        have hpow: (‖z‖ ^ (m+1))≤ (‖z‖ ^2):=by
          have e6: ‖z‖ ≤1:=by nlinarith [hz]
          have e5:0≤ ‖z‖ :=norm_nonneg z
          exact pow_le_pow_of_le_one e5 e6 h2
        have hmul:2* ‖z‖ ^ (m+1)≤2* ‖z‖ ^2:=by gcongr
        have er:2* ‖z‖ ^2≤1:=by
          have es:0≤ ‖z‖ :=norm_nonneg z
          have h0: ‖z‖ ^2≤ (1/2:ℝ)^2:=pow_le_pow_left₀ es hz 2
          nlinarith
        exact (dr.trans hmul).trans er
      linarith
    have b0: ‖exp (-aj m z)-1‖ ≤2*‖-aj m z‖ :=
      Complex.norm_exp_sub_one_le dP
    simp only [norm_neg] at b0
    calc
      ‖exp (-aj m z)-1‖ ≤2* ‖aj m z‖ :=b0
      _≤2* (2* ‖z‖ ^ (m+1)):=by gcongr
      _=4* ‖z‖ ^ (m+1):=by ring
lemma ip (m:ℕ) (z:ℂ):
    Real.log ‖1-z‖ - ‖ak m z‖ ≤Real.log ‖a4 m z‖ :=by
  by_cases b0:z=(1:ℂ)
  · subst b0
    simp [a4]
  set S:ℂ:=ak m z
  have hS:a4 m z=(1-z)*Complex.exp S:=by
    simp [a4,S]
  have bt:0< ‖(1:ℂ)-z‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm b0))
  have c2:
      Real.log ‖a4 m z‖ =Real.log ‖1-z‖ +S.re:=by
    have dr: ‖(1:ℂ)-z‖ ≠0:=ne_of_gt bt
    calc
      Real.log ‖a4 m z‖
          =Real.log (‖(1:ℂ)-z‖ * ‖Complex.exp S‖):=by
              simp [hS]
      _=Real.log ‖(1:ℂ)-z‖ +Real.log ‖Complex.exp S‖ :=by
            simpa using (Real.log_mul dr (ne_of_gt (by simp)))
      _=Real.log ‖(1:ℂ)-z‖ +S.re:=by
            simp [Complex.norm_exp,Real.log_exp]
      _=Real.log ‖1-z‖ +S.re:=by simp [sub_eq_add_neg,add_comm]
  have dP:S.re≥-‖S‖ :=Complex.eQ S
  have :Real.log ‖a4 m z‖ ≥Real.log ‖1-z‖ - ‖S‖ :=by
    linarith [c2,dP]
  simpa [S] using this
lemma ib {m:ℕ} {z:ℂ} (hz: ‖z‖ ≤ (1/2:ℝ)):
    (-2:ℝ)* ‖z‖ ^ (m+1)≤Real.log ‖a4 m z‖ :=by
  have b0: ‖z‖ < (1:ℝ):=lt_of_le_of_lt hz (by norm_num)
  have e3:z≠ (1:ℂ):=by
    intro h
    have : (1:ℝ)≤ (1/2:ℝ):=by
      simpa [h] using hz
    norm_num at this
  have dr:a4 m z=Complex.exp (-aj m z):=
    e7 m b0 e3
  have c2:
      Real.log ‖a4 m z‖ =(-aj m z).re:=by
    simp [dr,Complex.norm_exp,Real.log_exp]
  have dP: (-aj m z).re≥-‖aj m z‖ :=by
    simpa [norm_neg] using Complex.eQ (-aj m z)
  have bt:=e9 b0 hz m
  have : (-aj m z).re≥ (-2:ℝ)* ‖z‖ ^ (m+1):=by
    calc
      (-aj m z).re≥-‖aj m z‖ :=dP
      _≥ (-2:ℝ)* ‖z‖ ^ (m+1):=by
            nlinarith [bt]
  simpa [c2,mul_assoc,mul_left_comm,mul_comm] using this
end Complex
end
end
section
noncomputable section
open Filter Topology
namespace Complex
theorem dM {a z:ℂ} (ha:a≠0) (hz:z≠a):
    logDeriv (fun w:ℂ=>a4 1 (w/a)) z=
      1/ (z-a)+1/a:=by
  have hE:
      (fun w:ℂ=>a4 1 (w/a))=
        fun w:ℂ=> (1-w/a)*exp (w/a):=by
    ext w
    simp [eo,cI]
  have hf: (1-z/a)≠0:=by
    intro hzero
    have hdiv:z/a=1:=by
      exact (sub_eq_zero.mp hzero).symm
    exact hz ((div_eq_one_iff_eq ha).1 hdiv)
  rw [hE,
    logDeriv_mul z hf (exp_ne_zero (z/a)) (by fun_prop) (by fun_prop)]
  have c2:logDeriv (fun w:ℂ=>1-w/a) z=1/ (z-a):=by
    rw [logDeriv_apply]
    have b0:deriv (fun w:ℂ=>1-w/a) z=-(1/a):=by
      simp [one_div]
    rw [b0]
    have dP:-z+a≠0:=by
      simpa [sub_eq_add_neg,add_comm] using sub_ne_zero.mpr (Ne.symm hz)
    field_simp [ha,sub_ne_zero.mpr hz,dP]
    have dr:a-z≠0:=sub_ne_zero.mpr (Ne.symm hz)
    have e3:z-a=-(a-z):=by ring
    rw [e3]
    field_simp [dr]
  have bt:logDeriv (fun w:ℂ=>exp (w/a)) z=1/a:=by
    rw [logDeriv_apply]
    have b0:deriv (fun w:ℂ=>exp (w/a)) z=
        exp (z/a)* (1/a):=by
      simp [one_div]
    rw [b0]
    field_simp [exp_ne_zero (z/a)]
  rw [c2,bt]
end Complex
end
end
section
open Filter Topology Set
namespace MeromorphicOn
variable {𝕜:Type*} [NontriviallyNormedField 𝕜] {U K:Set 𝕜} {z:𝕜}
  {E:Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
lemma iJ (f:𝕜→E) {U K:Set 𝕜}
    (hK:IsCompact K) (e6:K⊆U):
    (K∩ (MeromorphicOn.divisor f U).support).Finite:=by
  classical
  set D:Function.locallyFinsuppWithin U ℤ:=MeromorphicOn.divisor f U
  have e4:
      ∀x∈K,∃V:Set 𝕜,V∈𝓝 x∧Set.Finite (V∩D.support):=by
    intro x er
    rcases D.supportLocallyFiniteWithinDomain x (e6 er) with ⟨V,hV,e3⟩
    exact ⟨V,hV,e3⟩
  choose V b0 c2 using e4
  rcases hK.elim_nhds_subcover' (U:=fun x hx=>V x hx) (hU:=fun x hx=>b0 x hx) with
    ⟨t,ht⟩
  have e5:
      K∩D.support⊆⋃x∈t,(V (x:𝕜) x.2∩D.support):=by
    intro y hy
    rcases hy with ⟨h0,h3⟩
    have dP:y∈⋃x∈t,V (x:𝕜) x.2:=ht h0
    rcases Set.mem_iUnion.1 dP with ⟨x,bt⟩
    rcases Set.mem_iUnion.1 bt with ⟨es,h4⟩
    refine Set.mem_iUnion.2 ⟨x,Set.mem_iUnion.2 ?_⟩
    exact ⟨es,⟨h4,h3⟩⟩
  have dr:Set.Finite (⋃x∈t,(V (x:𝕜) x.2∩D.support)):=by
    classical
    refine (t.finite_toSet).biUnion ?_
    intro x hx
    simpa using (c2 (x:𝕜) x.2)
  exact dr.subset e5
end MeromorphicOn
end
section
open Set
namespace Complex.ab
def kH (f:ℂ→ℂ) (U:Set ℂ):Type:=
  Σ z:ℂ,Fin (Int.toNat (MeromorphicOn.divisor f U z))
abbrev a0 (f:ℂ→ℂ) (U:Set ℂ):Type:=
  {p:kH f U//p.1≠0}
abbrev o {f:ℂ→ℂ} {U:Set ℂ} (p:a0 f U):ℂ:=
  p.1.1
@[simp]
lemma aN {f:ℂ→ℂ} {U:Set ℂ} (p:a0 f U):
    o p≠0:=p.2
@[simp]
lemma dR {f:ℂ→ℂ} {U:Set ℂ}
    (p:a0 f U):
    MeromorphicOn.divisor f U (o p)≠0:=by
  have hn:
      Int.toNat (MeromorphicOn.divisor f U (o p))≠0:=by
    intro h0
    have q0:Fin 0:=by
      simpa [o,h0] using p.1.2
    exact Fin.elim0 q0
  intro hdiv
  have :Int.toNat (MeromorphicOn.divisor f U (o p))=0:=by
    simp [hdiv]
  exact hn this
noncomputable def a3 (m:ℕ) (f:ℂ→ℂ) (U:Set ℂ) (z:ℂ):ℂ:=
  ∏' p:a0 f U,a4 m (z/o p)
@[simp]
lemma b8 (m:ℕ) (f:ℂ→ℂ) (U:Set ℂ):
    a3 m f U 0=1:=by
  simp [a3]
end Complex.ab
end
section
namespace Complex
section UniformMul
theorem _root_.TendstoUniformlyOn.vhF {ι:Type*} {p:Filter ι} {K:Set ℂ}
    {F:ι→ℂ→ℂ} {f:ℂ→ℂ} {h:ℂ→ℂ}
    (hF:TendstoUniformlyOn F f p K) (hh:∃C,∀z∈K, ‖h z‖ ≤C):
    TendstoUniformlyOn (fun n z=>h z*F n z) (fun z=>h z*f z) p K:=by
  intro u hu
  rcases Metric.mem_uniformity_dist.1 hu with ⟨ε,c2,e4⟩
  rcases hh with ⟨C,hC⟩
  set C':ℝ:=max C 1
  have b0:0<C':=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_right _ _)
  have e5:∀z∈K, ‖h z‖ ≤C':=fun z hz=>le_trans (hC z hz) (le_max_left _ _)
  have hv: {p:ℂ× ℂ | dist p.1 p.2<ε/C'}∈uniformity ℂ:=
    Metric.mem_uniformity_dist.2 ⟨ε/C',div_pos c2 b0,fun _ _ hab=>hab⟩
  have e6:∀ᶠ n in p,∀z:ℂ,z∈K→dist (f z) (F n z)<ε/C':=hF _ hv
  filter_upwards [e6] with n hn z bt
  have es: ‖f z-F n z‖ <ε/C':=by simpa [dist_eq_norm] using hn z bt
  have hle: ‖h z‖ * ‖f z-F n z‖ ≤C'* ‖f z-F n z‖ :=
    mul_le_mul_of_nonneg_right (e5 z bt) (norm_nonneg _)
  have er:C'* ‖f z-F n z‖ <C'* (ε/C'):=mul_lt_mul_of_pos_left es b0
  have dP:
      ‖h z*f z-h z*F n z‖ = ‖h z‖ * ‖f z-F n z‖ :=by
    calc
      ‖h z*f z-h z*F n z‖ = ‖h z* (f z-F n z)‖ :=by simp [mul_sub]
      _= ‖h z‖ * ‖f z-F n z‖ :=by simp
  have dr:dist (h z*f z) (h z*F n z)<ε:=by
    rw [dist_eq_norm,dP]
    have e3: ‖h z‖ * ‖f z-F n z‖ <ε:=by
      calc
        ‖h z‖ * ‖f z-F n z‖ ≤C'* ‖f z-F n z‖ :=hle
        _<C'* (ε/C'):=er
        _=ε:=by field_simp [b0.ne']
    exact e3
  exact e4 dr
end UniformMul
end Complex
end
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.ab
lemma cx {f:ℂ→ℂ} {U:Set ℂ} (B:ℝ)
    (e5:Metric.closedBall (0:ℂ) B⊆U):
    Finite {p:a0 f U// ‖o p‖ ≤B}:=by
  set D:Function.locallyFinsuppWithin U ℤ:=MeromorphicOn.divisor f U
  have hK:IsCompact (Metric.closedBall (0:ℂ) B):=isCompact_closedBall _ _
  have e3: ((Metric.closedBall (0:ℂ) B)∩D.support).Finite:=
    MeromorphicOn.iJ (f:=f) (U:=U)
      (K:=Metric.closedBall (0:ℂ) B) hK e5
  set b0:Set ℂ:=((Metric.closedBall (0:ℂ) B)∩D.support)\ {0}
  have e4:b0.Finite:=e3.sdiff
  let :Fintype b0:=e4.fintype
  let T:Type:=Σ z:b0,Fin (Int.toNat (D z.1))
  have :Finite T:=by infer_instance
  let F:
      {p:a0 f U// ‖o p‖ ≤B}→T:=fun p=>
    ⟨⟨o p.1,by
        have dr:o p.1∈Metric.closedBall (0:ℂ) B:=by
          simpa [Metric.mem_closedBall,dist_zero_right] using p.2
        have c2:o p.1∈D.support:=by
          have bt:
              Int.toNat (MeromorphicOn.divisor f U (o p.1))≠0:=by
            intro h0
            have dP:
                Fin (Int.toNat (MeromorphicOn.divisor f U (o p.1))):=by
              simpa [D] using p.1.1.2
            have :Fin 0:=by simpa [h0] using dP
            exact Fin.elim0 this
          have er:D (o p.1)≠0:=by
            intro e6
            apply bt
            simp [D,e6]
          simp [D,Function.locallyFinsuppWithin.support,Function.support]
        have es:o p.1≠0:=aN p.1
        exact ⟨⟨dr,c2⟩,by simp [Set.mem_singleton_iff]⟩⟩,
      p.1.1.2⟩
  refine Finite.of_injective F ?_
  intro p q hpq
  apply Subtype.ext
  apply Subtype.ext
  have h':=(Sigma.mk.inj_iff.1 hpq)
  have hz:o p.1=o q.1:=congrArg Subtype.val h'.1
  apply (Sigma.mk.inj_iff).2
  refine ⟨hz, ?_⟩
  exact h'.2
lemma bb {f:ℂ→ℂ} {U:Set ℂ} (B:ℝ)
    (b0:Metric.closedBall (0:ℂ) B⊆U):
    ({p:a0 f U | ‖o p‖ ≤B}:Set _).Finite:=by
  let s:Set (a0 f U):={p | ‖o p‖ ≤B}
  have :Finite (↥s):=
    cx (f:=f) (U:=U) B b0
  exact Set.toFinite s
lemma dT {z a:ℂ} {R:ℝ}
    (hR:0<R) (hz: ‖z‖ ≤R) (ha: (2*R:ℝ)< ‖a‖):
    ‖z/a‖ ≤ (1/2:ℝ):=by
  have b0:0< (2*R:ℝ):=by nlinarith [hR]
  have hinv: ‖a‖⁻¹< (2*R)⁻¹:=by
    simpa [one_div] using one_div_lt_one_div_of_lt b0 ha
  have bt: ‖z‖ * ‖a‖⁻¹≤R* ‖a‖⁻¹:=
    mul_le_mul_of_nonneg_right hz (inv_nonneg.2 (norm_nonneg a))
  have c2:R* ‖a‖⁻¹<R* (2*R)⁻¹:=
    mul_lt_mul_of_pos_left hinv hR
  have dr:R* (2*R)⁻¹=(1/2:ℝ):=by
    have e3: (R:ℝ)≠0:=hR.ne'
    rw [show R* (2*R)⁻¹=R/ (2*R) by simp [div_eq_mul_inv]]
    field_simp [e3]
  have dP: ‖z/a‖ = ‖z‖ * ‖a‖⁻¹:=by
    simp [div_eq_mul_inv]
  exact le_of_lt<| by
    calc
      ‖z/a‖ = ‖z‖ * ‖a‖⁻¹:=dP
      _≤R* ‖a‖⁻¹:=bt
      _<R* (2*R)⁻¹:=c2
      _=(1/2:ℝ):=dr
theorem dy
    {f:ℂ→ℂ} {z:ℂ}
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (2:ℕ)))
    (hz:∀p:a0 f (Set.univ:Set ℂ),z≠o p):
    Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      1/ (z-o p)+1/o p):=by
  let R:ℝ:=max ‖z‖ 1
  have hRpos:0<R:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_right _ _)
  have h4: ‖z‖ ≤R:=le_max_left _ _
  let u:a0 f (Set.univ:Set ℂ)→ℝ:=
    fun p=> (2*R)* (‖o p‖⁻¹^ (2:ℕ))
  have hu:Summable u:=h_sum.mul_left (2*R)
  refine hu.of_norm_bounded_eventually ?_
  have e5:
      ∀ᶠ p:a0 f (Set.univ:Set ℂ) in Filter.cofinite,
        (2*R:ℝ)< ‖o p‖ :=by
    have es:
        ({p:a0 f (Set.univ:Set ℂ) | ‖o p‖ ≤
          2*R}:Set _).Finite:=by
      have :Metric.closedBall (0:ℂ) (2*R)⊆ (Set.univ:Set ℂ):=by simp
      exact bb
        (f:=f) (U:=(Set.univ:Set ℂ)) (B:=2*R) this
    have :=es.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have :¬ ‖o p‖ ≤2*R:=by simpa using hp
    exact lt_of_not_ge this
  filter_upwards [e5] with p hp
  let a:ℂ:=o p
  have c2:a≠0:=aN p
  have bt:z-a≠0:=sub_ne_zero.mpr (hz p)
  have er:1/ (z-a)+1/a=z/ (a* (z-a)):=by
    field_simp [c2,bt]
    ring
  have h3: ‖a‖ ≤ ‖z‖ + ‖z-a‖ :=by
    have h0: ‖a‖ ≤ ‖z‖ + ‖a-z‖ :=by
      have h:=norm_add_le z (a-z)
      simpa [a,sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using h
    simpa [norm_sub_rev] using h0
  have e4: ‖a‖ /2≤ ‖z-a‖ :=by
    nlinarith [h3,h4,hp]
  have e6: ‖1/ (z-a)+1/a‖ ≤ (2*R)* (‖a‖⁻¹^ (2:ℕ)):=by
    rw [er,norm_div,norm_mul]
    have b0:0< ‖a‖ :=norm_pos_iff.mpr c2
    have dr:0< ‖z-a‖ :=norm_pos_iff.mpr bt
    rw [div_eq_mul_inv]
    calc
      ‖z‖ * (‖a‖ * ‖z-a‖)⁻¹
          = ‖z‖ * ‖a‖⁻¹* ‖z-a‖⁻¹:=by
              field_simp [b0.ne',dr.ne']
      _≤R* ‖a‖⁻¹* ‖z-a‖⁻¹:=by
              gcongr
      _≤R* ‖a‖⁻¹* (2* ‖a‖⁻¹):=by
              gcongr
              have e3:0< ‖a‖ /2:=by positivity
              have hinv: ‖z-a‖⁻¹≤ (‖a‖ /2)⁻¹:=by
                simpa [one_div] using one_div_le_one_div_of_le e3 e4
              have dP: (‖a‖ /2)⁻¹=2* ‖a‖⁻¹:=by field_simp [b0.ne']
              simpa [dP] using hinv
      _=(2*R)* (‖a‖⁻¹^ (2:ℕ)):=by ring
  simpa [u,a] using e6
theorem iw
    (m:ℕ) (f:ℂ→ℂ) {K:Set ℂ} (hK:IsCompact K)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1))):
    HasProdUniformlyOn
      (fun (p:a0 f (Set.univ:Set ℂ)) (z:ℂ)=>
        a4 m (z/o p))
      (a3 m f (Set.univ:Set ℂ)) K:=by
  rcases (isBounded_iff_forall_norm_le.1 hK.isBounded) with ⟨R0,h3⟩
  set R:ℝ:=max R0 1
  have hRpos:0<R:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_right _ _)
  have dP:∀z∈K, ‖z‖ ≤R:=fun z b0=>le_trans (h3 z b0) (le_max_left _ _)
  let g:a0 f (Set.univ:Set ℂ)→ℂ→ℂ:=
    fun p z=>a4 m (z/o p)-1
  let u:a0 f (Set.univ:Set ℂ)→ℝ:=
    fun p=> (4*R^ (m+1))* (‖o p‖⁻¹^ (m+1))
  have hu:Summable u:=h_sum.mul_left (4*R^ (m+1))
  have e5:
      ∀ᶠ p:a0 f (Set.univ:Set ℂ) in Filter.cofinite,
        (2*R:ℝ)< ‖o p‖ :=by
    have h0:
        ({p:a0 f (Set.univ:Set ℂ) | ‖o p‖ ≤2*R}:
            Set _).Finite:=by
      have :Metric.closedBall (0:ℂ) (2*R)⊆ (Set.univ:Set ℂ):=by simp
      exact bb (f:=f) (U:=(Set.univ:Set ℂ)) (B:=2*R) this
    have :=h0.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have :¬ ‖o p‖ ≤2*R:=by simpa using hp
    exact lt_of_not_ge this
  have c2:
      ∀ᶠ p in Filter.cofinite,∀z∈K, ‖g p z‖ ≤u p:=by
    filter_upwards [e5] with p hp z b0
    have bt: ‖z‖ ≤R:=dP z b0
    have e3: ‖z/o p‖ ≤ (1/2:ℝ):=by
      exact dT hRpos bt hp
    have hE:
        ‖a4 m (z/o p)-1‖ ≤
          4* ‖z/o p‖ ^ (m+1):=
      cB (m:=m) (z:=z/o p) e3
    have e4:
        ‖z/o p‖ ^ (m+1)≤
          (R^ (m+1))* (‖o p‖⁻¹^ (m+1)):=by
      have : ‖z/o p‖ = ‖z‖ * ‖o p‖⁻¹:=by
        simp [div_eq_mul_inv]
      rw [this]
      have : (‖z‖ * ‖o p‖⁻¹)^ (m+1)=
          ‖z‖ ^ (m+1)* (‖o p‖⁻¹^ (m+1)):=by
        simp [mul_pow]
      rw [this]
      have h4: ‖z‖ ^ (m+1)≤R^ (m+1):=
        pow_le_pow_left₀ (norm_nonneg z) bt (m+1)
      gcongr
    dsimp [g,u]
    nlinarith [hE,e4]
  have es:∀p,ContinuousOn (g p) K:=by
    intro p
    have dr:Continuous (fun z:ℂ=>a4 m z):=
      (bl m).continuous
    have hdiv:Continuous fun z:ℂ=>z/o p:=by
      simpa [div_eq_mul_inv] using! (continuous_id.mul continuous_const)
    have e6:Continuous fun z:ℂ=>a4 m (z/o p):=
      dr.comp hdiv
    simpa only [g] using e6.continuousOn.fun_sub continuous_const.continuousOn
  have er:
      HasProdUniformlyOn (fun p z↦1+g p z) (fun z↦∏' p,(1+g p z)) K:=by
    simpa using
      Summable.hasProdUniformlyOn_one_add (f:=g) (u:=u) (K:=K) hK hu c2 es
  simpa [g,a3,sub_eq_add_neg,add_assoc,add_left_comm,add_comm]
    using! er
theorem bW
    (m:ℕ) (f:ℂ→ℂ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1))):
    HasProdLocallyUniformlyOn
      (fun (p:a0 f (Set.univ:Set ℂ)) (z:ℂ)=>
        a4 m (z/o p))
      (a3 m f (Set.univ:Set ℂ))
      (Set.univ:Set ℂ):=by
  refine hasProdLocallyUniformlyOn_of_forall_compact
      (f:=fun p z=>a4 m (z/o p))
      (g:=a3 m f (Set.univ:Set ℂ))
      (s:=(Set.univ:Set ℂ)) isOpen_univ ?_
  intro K b0 hK
  simpa using
    (iw (m:=m) (f:=f) (K:=K) hK h_sum)
theorem bG
    (m:ℕ) (f:ℂ→ℂ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1))):
    DifferentiableOn ℂ (a3 m f (Set.univ:Set ℂ)) (Set.univ:Set ℂ):=by
  have bt:
      TendstoLocallyUniformlyOn
        (fun (s:Finset (a0 f (Set.univ:Set ℂ))) (z:ℂ)=>
          ∏p∈s,a4 m (z/o p))
        (a3 m f (Set.univ:Set ℂ))
        Filter.atTop (Set.univ:Set ℂ):=by
    simpa [HasProdLocallyUniformlyOn] using
      (bW (m:=m) (f:=f) h_sum)
  have hF:
      ∀ᶠ s:Finset (a0 f (Set.univ:Set ℂ)) in Filter.atTop,
        DifferentiableOn ℂ
          (fun z:ℂ=>∏p∈s,a4 m (z/o p))
          (Set.univ:Set ℂ):=by
    refine Filter.Eventually.of_forall ?_
    intro s
    have b0:
        Differentiable ℂ
          (fun z:ℂ=>∏p∈s,a4 m (z/o p)):=by
      let F:a0 f (Set.univ:Set ℂ)→ℂ→ℂ:=
        fun p z=>a4 m (z/o p)
      have c2:∀p∈s,Differentiable ℂ (F p):=by
        intro p hp
        have hdiv:Differentiable ℂ (fun z:ℂ=>z/o p):=by
          have :Differentiable ℂ (fun z:ℂ=>z* ((o p)⁻¹)):=
            (differentiable_id:Differentiable ℂ (fun z:ℂ=>z)).mul_const
              ((o p)⁻¹)
          simp [div_eq_mul_inv]
        exact (bl m).comp hdiv
      simpa [F] using (Differentiable.fun_finsetProd (𝕜:=ℂ) (f:=F) (u:=s) c2)
    simpa using b0.differentiableOn
  have : (Filter.atTop:Filter (Finset (a0 f (Set.univ:Set ℂ)))).NeBot:=
    Filter.atTop_neBot
  exact bt.differentiableOn hF isOpen_univ
theorem iC
    (m:ℕ) (f:ℂ→ℂ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1))) (z:ℂ):
    DifferentiableAt ℂ (a3 m f (Set.univ:Set ℂ)) z:=
  ((bG m f h_sum) z (by simp)).differentiableAt
    (by simp)
theorem h9
    {f:ℂ→ℂ} {z:ℂ}
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (2:ℕ)))
    (hz:∀p:a0 f (Set.univ:Set ℂ),z≠o p)
    (bt:a3 1 f (Set.univ:Set ℂ) z≠0):
    logDeriv (a3 1 f (Set.univ:Set ℂ)) z=
      ∑' p:a0 f (Set.univ:Set ℂ),
        (1/ (z-o p)+1/o p):=by
  let Φ:a0 f (Set.univ:Set ℂ)→ℂ→ℂ:=
    fun p w=>a4 1 (w/o p)
  have hf:∀p,Φ p z≠0:=by
    intro p
    have b0:o p≠0:=aN p
    refine iS 1 ?_
    intro h
    exact hz p ((div_eq_one_iff_eq b0).1 h)
  have hd:∀p,DifferentiableOn ℂ (Φ p) (Set.univ:Set ℂ):=by
    intro p
    have hdiv:Differentiable ℂ (fun w:ℂ=>w/o p):=by
      have :Differentiable ℂ (fun w:ℂ=>w* ((o p)⁻¹)):=
        (differentiable_id:Differentiable ℂ (fun w:ℂ=>w)).mul_const
          ((o p)⁻¹)
      simp [div_eq_mul_inv]
    exact ((bl 1).comp hdiv).differentiableOn
  have e4:Summable fun p=>logDeriv (Φ p) z:=by
    have hm:
        Summable (fun p:a0 f (Set.univ:Set ℂ)=>
          1/ (z-o p)+1/o p):=
      dy h_sum hz
    refine hm.congr ?_
    intro p
    have b0:o p≠0:=aN p
    simpa [Φ] using
      (Complex.dM
        (a:=o p) (z:=z) b0 (hz p)).symm
  have dr:MultipliableLocallyUniformlyOn Φ (Set.univ:Set ℂ):=by
    have c2:=bW
      (m:=1) (f:=f) h_sum
    simpa [Φ,a3] using c2.multipliableLocallyUniformlyOn
  have e3: (∏' p,Φ p z)≠0:=by
    simpa [Φ,a3] using bt
  have dP:logDeriv (∏' p,Φ p ·) z=∑' p,logDeriv (Φ p) z:=
    logDeriv_tprod_eq_tsum (s:=(Set.univ:Set ℂ)) isOpen_univ (by simp)
      hf hd e4 dr e3
  calc
    logDeriv (a3 1 f (Set.univ:Set ℂ)) z
        =∑' p,logDeriv (Φ p) z:=by
          simpa [Φ,a3] using! dP
    _=∑' p:a0 f (Set.univ:Set ℂ),
          (1/ (z-o p)+1/o p):=by
          refine tsum_congr fun p=> ?_
          have b0:o p≠0:=aN p
          simpa [Φ] using
            Complex.dM
              (a:=o p) (z:=z) b0 (hz p)
end Complex.ab
end
section
open Set
namespace Complex.ab
end Complex.ab
end
section
noncomputable section
open Set
open scoped Topology BigOperators
namespace Complex.ab
lemma bn {f:ℂ→ℂ} (hf:Differentiable ℂ f) (z:ℂ):
    MeromorphicOn.divisor f (Set.univ:Set ℂ) z=(analyticOrderNatAt f z:ℤ):=by
  have bt:MeromorphicOn f (Set.univ:Set ℂ):=by
    intro w hw
    exact (Differentiable.analyticAt (f:=f) hf w).meromorphicAt
  simp only
    [MeromorphicOn.divisor_apply bt (by simp :z∈ (Set.univ:Set ℂ)),analyticOrderNatAt]
  have b0:AnalyticAt ℂ f z:=Differentiable.analyticAt (f:=f) hf z
  cases h:analyticOrderAt f z with
  | top=>
      simp [b0.meromorphicOrderAt_eq,h]
  | coe n=>
      simp [b0.meromorphicOrderAt_eq,h]
theorem e8 (f:ℂ→ℂ) (z₀:ℂ):
    ({p:a0 f (Set.univ:Set ℂ) | o p=z₀}:
      Set _).Finite:=by
  have bt:
      ({p:a0 f (Set.univ:Set ℂ) | o p=z₀}:Set _)
        ⊆ ({p:a0 f (Set.univ:Set ℂ) | ‖o p‖ ≤ ‖z₀‖}:
          Set _):=by
    intro p hp
    have :o p=z₀:=hp
    simp [this]
  have b0:
      ({p:a0 f (Set.univ:Set ℂ) | ‖o p‖ ≤ ‖z₀‖}:
        Set _).Finite:=by
    have :Metric.closedBall (0:ℂ) ‖z₀‖ ⊆ (Set.univ:Set ℂ):=by simp
    simpa using (bb (f:=f) (U:=(Set.univ:Set ℂ))
      (B:= ‖z₀‖) this)
  exact b0.subset bt
def a8 (f:ℂ→ℂ) (z₀:ℂ):
    Finset (a0 f (Set.univ:Set ℂ)):=
  (e8 (f:=f) z₀).toFinset
@[simp]
lemma aA (f:ℂ→ℂ) (z₀:ℂ)
    (p:a0 f (Set.univ:Set ℂ)):
    p∈a8 (f:=f) z₀↔o p=z₀:=by
  simp [a8]
theorem iP
    (f:ℂ→ℂ) (z₀:ℂ):
    ∀ᶠ s:Finset (a0 f (Set.univ:Set ℂ)) in (Filter.atTop:Filter _),
      a8 (f:=f) z₀⊆s:=by
  refine (Filter.eventually_atTop.2 ?_)
  refine ⟨a8 (f:=f) z₀, ?_⟩
  intro s hs
  exact hs
lemma gL (f:ℂ→ℂ) {z₀:ℂ} (dP:z₀≠0):
    (a8 (f:=f) z₀).card=
      Int.toNat (MeromorphicOn.divisor f (Set.univ:Set ℂ) z₀):=by
  let S:Set (a0 f (Set.univ:Set ℂ)):={p | o p=z₀}
  have hS:S.Finite:=e8 (f:=f) z₀
  set n:ℕ:=Int.toNat (MeromorphicOn.divisor f (Set.univ:Set ℂ) z₀)
  have dr:Nat.card S=n:=by
    classical
    have :Fintype S:=hS.fintype
    let e:S≃Fin n:=
      { toFun:=by
          intro x
          rcases x with ⟨p,hp⟩
          rcases p with ⟨⟨z,q⟩,hz⟩
          have b0:z=z₀:=by simpa [o] using! hp
          subst b0
          simpa [n] using q
        invFun:=by
          intro q
          refine ⟨⟨⟨z₀, ?_⟩,dP⟩, ?_⟩
          · simpa [n] using q
          · simp [S,o]
        left_inv:=by
          rintro ⟨p,hp⟩
          rcases p with ⟨⟨z,q⟩,hz⟩
          have b0:z=z₀:=by simpa [o] using! hp
          subst b0
          (ext;rfl)
        right_inv:=by
          intro q
          rfl}
    have h:=Nat.card_congr (α:=S) (β:=Fin n) e
    simpa using (h.trans (by simp))
  have c2:S.ncard=n:=by
    simpa [Nat.card_coe_set_eq] using dr
  have e3:hS.toFinset=a8 (f:=f) z₀:=by
    rfl
  have bt:S.ncard=(a8 (f:=f) z₀).card:=by
    have h':S.ncard=hS.toFinset.card:=Set.ncard_eq_toFinset_card S hS
    simpa [e3] using h'
  exact bt.symm.trans c2
lemma cu
    {f:ℂ→ℂ} (hf:Differentiable ℂ f) {z₀:ℂ} (bt:z₀≠0):
    (a8 (f:=f) z₀).card=analyticOrderNatAt f z₀:=by
  have hdiv:
      MeromorphicOn.divisor f (Set.univ:Set ℂ) z₀=(analyticOrderNatAt f z₀:ℤ):=
    bn (f:=f) hf z₀
  have b0:Int.toNat (MeromorphicOn.divisor f (Set.univ:Set ℂ) z₀)=
    analyticOrderNatAt f z₀:=by
    simp [hdiv]
  exact (gL (f:=f) (z₀:=z₀) bt).trans b0
lemma iq
    {f:ℂ→ℂ} (z₀:ℂ) (p:a0 f (Set.univ:Set ℂ)):
    p∉a8 (f:=f) z₀↔o p≠z₀:=by
  simp [aA]
end Complex.ab
end
end
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.ab
noncomputable def ar
    (m:ℕ) (f:ℂ→ℂ) (z₀:ℂ)
    (p:a0 f (Set.univ:Set ℂ)) (z:ℂ):ℂ:=by
  classical
  exact if p∈a8 (f:=f) z₀ then (1:ℂ)
    else a4 m (z/o p)
@[simp]
theorem dI
    (m:ℕ) (f:ℂ→ℂ) (z₀:ℂ)
    (p:a0 f (Set.univ:Set ℂ)) (z:ℂ)
    (hp:p∈a8 (f:=f) z₀):
    ar m f z₀ p z=1:=by
  classical
  simp [ar,hp]
@[simp]
theorem dC
    (m:ℕ) (f:ℂ→ℂ) (z₀:ℂ)
    (p:a0 f (Set.univ:Set ℂ)) (z:ℂ)
    (hp:p∉a8 (f:=f) z₀):
    ar m f z₀ p z=
      a4 m (z/o p):=by
  classical
  simp [ar,hp]
lemma jN
    (m:ℕ) (f:ℂ→ℂ) (z₀:ℂ)
    (p:a0 f (Set.univ:Set ℂ)) (z:ℂ):
    ar m f z₀ p z=
      if o p=z₀ then (1:ℂ)
      else a4 m (z/o p):=by
  classical
  by_cases h:o p=z₀
  · have hp:p∈a8 (f:=f) z₀:=by
      simpa [aA] using h
    simp [dI,hp,h]
  · have hp:p∉a8 (f:=f) z₀:=by
      intro b0
      exact h ((aA f z₀ p).1 b0)
    simp [dC,hp,h]
noncomputable def ag (m:ℕ) (f:ℂ→ℂ)
    (s:Finset (a0 f (Set.univ:Set ℂ))) (z:ℂ):ℂ:=
  ∏p∈s,a4 m (z/o p)
theorem bX (m:ℕ) {f:ℂ→ℂ}
    (p:a0 f (Set.univ:Set ℂ)):
    Differentiable ℂ (fun z:ℂ=>a4 m (z/o p)):=by
  have hdiv:Differentiable ℂ (fun z:ℂ=>z/o p):=by
    simp [div_eq_mul_inv]
  exact (bl m).comp hdiv
theorem dK (m:ℕ) (f:ℂ→ℂ)
    (s:Finset (a0 f (Set.univ:Set ℂ))):
    Differentiable ℂ (ag m f s):=by
  let Φ:a0 f (Set.univ:Set ℂ)→ℂ→ℂ:=
    fun p z=>a4 m (z/o p)
  have b0:∀p∈s,Differentiable ℂ (Φ p):=by
    intro p _hp
    exact bX m p
  simpa [ag,Φ] using!
    (Differentiable.fun_finsetProd (𝕜:=ℂ) (f:=Φ) (u:=s) b0)
theorem cC (m:ℕ) (f:ℂ→ℂ)
    (s:Finset (a0 f (Set.univ:Set ℂ))) (z₀:ℂ):
    AnalyticAt ℂ (ag m f s) z₀:=
  (dK m f s).analyticAt z₀
noncomputable def aq
    (m:ℕ) (f:ℂ→ℂ) (z₀:ℂ)
    (s:Finset (a0 f (Set.univ:Set ℂ))) (z:ℂ):ℂ:=
  ∏p∈s,ar m f z₀ p z
@[simp]
lemma iN
    (m:ℕ) (f:ℂ→ℂ) (z₀:ℂ)
    (s:Finset (a0 f (Set.univ:Set ℂ))) (z:ℂ):
    aq m f z₀ s z=
      ∏p∈s,if o p=z₀ then (1:ℂ)
        else a4 m (z/o p):=by
  simp [aq,ar,
    aA]
theorem iy
    (m:ℕ) (f:ℂ→ℂ) (z₀:ℂ)
    (s:Finset (a0 f (Set.univ:Set ℂ))):
    Differentiable ℂ (aq m f z₀ s):=by
  let Φ:a0 f (Set.univ:Set ℂ)→ℂ→ℂ:=
    fun p z=>ar m f z₀ p z
  have dr:∀p∈s,Differentiable ℂ (Φ p):=by
    intro p _hp
    by_cases bt:p∈a8 (f:=f) z₀
    · have b0:Φ p=fun _=> (1:ℂ):=by
        ext z
        simp only [Φ,dI m f z₀ p z bt]
      rw [b0]
      exact differentiable_const (1:ℂ)
    · have b0:Φ p=fun z=>a4 m (z/o p):=by
        ext z
        simp only [Φ,dC m f z₀ p z bt]
      rw [b0]
      exact bX m p
  have c2: (fun z:ℂ=>∏p∈s,Φ p z)=
      aq m f z₀ s:=by
    ext z
    simp [Φ,aq]
  have :Differentiable ℂ (fun z:ℂ=>∏p∈s,Φ p z):=by
    simpa using (Differentiable.fun_finsetProd (𝕜:=ℂ) (f:=Φ) (u:=s) dr)
  simpa [c2] using this
noncomputable def ai
    (m:ℕ) (f:ℂ→ℂ) (z₀:ℂ) (z:ℂ):ℂ:=
  ∏' p:a0 f (Set.univ:Set ℂ),ar m f z₀ p z
theorem h7
    (m:ℕ) (f:ℂ→ℂ) (z₀:ℂ) {K:Set ℂ} (hK:IsCompact K)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1))):
    HasProdUniformlyOn (fun (p:a0 f (Set.univ:Set ℂ)) (z:ℂ)=>
        ar m f z₀ p z) (ai m f z₀)
      K:=by
  rcases (isBounded_iff_forall_norm_le.1 hK.isBounded) with ⟨R0,hB⟩
  set R:ℝ:=max R0 1
  have hRpos:0<R:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_right _ _)
  have es:∀z∈K, ‖z‖ ≤R:=fun z c2=>le_trans (hB z c2) (le_max_left _ _)
  let term:a0 f (Set.univ:Set ℂ)→ℂ→ℂ:=fun p z=>
    ar m f z₀ p z
  let g:a0 f (Set.univ:Set ℂ)→ℂ→ℂ:=fun p z=>term p z-1
  let u:a0 f (Set.univ:Set ℂ)→ℝ:=
    fun p=> (4*R^ (m+1))* (‖o p‖⁻¹^ (m+1))
  have hu:Summable u:=h_sum.mul_left (4*R^ (m+1))
  have h5:
      ∀ᶠ p:a0 f (Set.univ:Set ℂ) in Filter.cofinite,
        (2*R:ℝ)< ‖o p‖ :=by
    have hv:
        ({p:a0 f (Set.univ:Set ℂ) | ‖o p‖ ≤2*R}:
          Set _).Finite:=by
      have :Metric.closedBall (0:ℂ) (2*R)⊆ (Set.univ:Set ℂ):=by simp
      exact bb (f:=f) (U:=(Set.univ:Set ℂ)) (B:=2*R) this
    have :=hv.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have :¬ ‖o p‖ ≤2*R:=by simpa using hp
    exact lt_of_not_ge this
  have e5:
      ∀ᶠ p in Filter.cofinite,∀z∈K, ‖g p z‖ ≤u p:=by
    filter_upwards [h5] with p hp z c2
    by_cases b0:p∈a8 (f:=f) z₀
    · have bt:o p=z₀:=
        (aA (f:=f) (z₀:=z₀) p).1 b0
      have hF:0≤u p:=by
        dsimp [u]
        refine mul_nonneg ?_ ?_
        · nlinarith [pow_nonneg (show 0≤R from le_of_lt hRpos) (m+1)]
        · exact pow_nonneg (inv_nonneg.2 (norm_nonneg _)) (m+1)
      simp [g,term,ar,bt,hF,sub_eq_add_neg]
    · have dr: ‖z‖ ≤R:=es z c2
      have h3: ‖z/o p‖ ≤ (1/2:ℝ):=by
        have dP:0< (2*R:ℝ):=by nlinarith [hRpos]
        have hinv: ‖o p‖⁻¹< (2*R)⁻¹:=by
          simpa [one_div] using (one_div_lt_one_div_of_lt dP hp)
        have e3: ‖z‖ * ‖o p‖⁻¹≤R* ‖o p‖⁻¹:=by
          refine mul_le_mul_of_nonneg_right dr ?_
          exact inv_nonneg.2 (norm_nonneg _)
        have e4:R* ‖o p‖⁻¹<R* (2*R)⁻¹:=
          mul_lt_mul_of_pos_left hinv hRpos
        have hC: ‖z‖ * ‖o p‖⁻¹<R* (2*R)⁻¹:=
          lt_of_le_of_lt e3 e4
        have e6:R* (2*R)⁻¹=(1/2:ℝ):=by
          have ho: (R:ℝ)≠0:=hRpos.ne'
          have :R* (2*R)⁻¹=R/ (2*R):=by simp [div_eq_mul_inv]
          rw [this]
          field_simp [ho]
        have hh: ‖z/o p‖ = ‖z‖ * ‖o p‖⁻¹:=by
          simp [div_eq_mul_inv]
        have hA: ‖z/o p‖ < (1/2:ℝ):=by
          calc
            ‖z/o p‖ = ‖z‖ * ‖o p‖⁻¹:=hh
            _<R* (2*R)⁻¹:=hC
            _=(1/2:ℝ):=e6
        exact le_of_lt hA
      have hE: ‖a4 m (z/o p)-1‖ ≤
            4* ‖z/o p‖ ^ (m+1):=
        cB (m:=m) (z:=z/o p) h3
      have h4: ‖z/o p‖ ^ (m+1)≤
            (R^ (m+1))* (‖o p‖⁻¹^ (m+1)):=by
        have : ‖z/o p‖ = ‖z‖ * ‖o p‖⁻¹:=by
          simp [div_eq_mul_inv]
        rw [this]
        have : (‖z‖ * ‖o p‖⁻¹)^ (m+1)=
            ‖z‖ ^ (m+1)* (‖o p‖⁻¹^ (m+1)):=by
          simp [mul_pow]
        rw [this]
        have hH: ‖z‖ ^ (m+1)≤R^ (m+1):=
          pow_le_pow_left₀ (norm_nonneg z) dr (m+1)
        gcongr
      dsimp [g,term,u]
      simp [ar,b0] at *
      nlinarith [hE,h4]
  have ht:∀p,ContinuousOn (g p) K:=by
    intro p
    by_cases b0:p∈a8 (f:=f) z₀
    · have bt:o p=z₀:=
        (aA (f:=f) (z₀:=z₀) p).1 b0
      simpa [g,term,ar,bt,sub_eq_add_neg,add_assoc,add_left_comm,
        add_comm] using
        (continuousOn_const:ContinuousOn (fun _:ℂ=> (0:ℂ)) K)
    · have h0:o p≠z₀:=
        (iq (f:=f) z₀ p).1 b0
      have er:Continuous (fun z:ℂ=>a4 m z):=
        (bl m).continuous
      have hdiv:Continuous fun z:ℂ=>z/o p:=by
        simpa [div_eq_mul_inv] using! (continuous_id.mul continuous_const)
      have h6:Continuous fun z:ℂ=>a4 m (z/o p):=
        er.comp hdiv
      have :ContinuousOn (fun z:ℂ=>a4 m (z/o p)-1) K:=
        (h6.continuousOn.sub continuous_const.continuousOn)
      simpa [g,term,ar,aA,h0] using this
  have hl:
      HasProdUniformlyOn (fun p z↦1+g p z) (fun z↦∏' p,(1+g p z)) K:=by
    simpa using
      Summable.hasProdUniformlyOn_one_add (f:=g) (u:=u) (K:=K) hK hu e5 ht
  have hn:
      HasProdUniformlyOn (fun p z↦term p z) (fun z↦∏' p,term p z) K:=by
    simpa [g,sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using hl
  refine hn.congr_right ?_
  intro z hz
  simp [term,ai,ar]
theorem gV
    (m:ℕ) (f:ℂ→ℂ) (z₀:ℂ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1))):
    HasProdLocallyUniformlyOn
      (fun (p:a0 f (Set.univ:Set ℂ)) (z:ℂ)=>
        ar m f z₀ p z)
      (ai m f z₀)
      (Set.univ:Set ℂ):=by
  refine hasProdLocallyUniformlyOn_of_forall_compact
      (f:=fun p z=>ar m f z₀ p z)
      (g:=ai m f z₀) (s:=(Set.univ:Set ℂ))
      isOpen_univ ?_
  intro K b0 hK
  simpa using
    (h7 (m:=m) (f:=f) (z₀:=z₀)
      (K:=K) hK h_sum)
theorem dx
    (m:ℕ) (f:ℂ→ℂ) (z₀:ℂ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1))):
    TendstoLocallyUniformlyOn
      (fun s:Finset (a0 f (Set.univ:Set ℂ))=>
        aq m f z₀ s)
      (ai m f z₀)
      Filter.atTop
      (Set.univ:Set ℂ):=by
  have b0:
      HasProdLocallyUniformlyOn
        (fun (p:a0 f (Set.univ:Set ℂ)) (z:ℂ)=>
          ar m f z₀ p z)
        (ai m f z₀)
        (Set.univ:Set ℂ):=
    gV (m:=m) (f:=f)
      (z₀:=z₀) h_sum
  have h:
      TendstoLocallyUniformlyOn
        (fun (s:Finset (a0 f (Set.univ:Set ℂ))) (z:ℂ)=>
          ∏p∈s,
            if o p=z₀ then (1:ℂ)
            else a4 m (z/o p))
        (ai m f z₀)
        Filter.atTop
        (Set.univ:Set ℂ):=by
    simpa [HasProdLocallyUniformlyOn,ar,aA]
      using b0
  refine h.congr (G:=fun s z=>aq m f z₀ s z) ?_
  intro s z hz
  simp [iN]
theorem dD
    (m:ℕ) (f:ℂ→ℂ) (z₀:ℂ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1))):
    DifferentiableOn ℂ (ai m f z₀) (Set.univ:Set ℂ):=by
  have b0:
      TendstoLocallyUniformlyOn
        (fun s:Finset (a0 f (Set.univ:Set ℂ))=>
          aq m f z₀ s)
        (ai m f z₀)
        Filter.atTop
        (Set.univ:Set ℂ):=
    dx (m:=m) (f:=f)
      (z₀:=z₀) h_sum
  have hF:
      ∀ᶠ s:Finset (a0 f (Set.univ:Set ℂ)) in Filter.atTop,
        DifferentiableOn ℂ (aq m f z₀ s) (Set.univ:Set ℂ):=by
    refine Filter.Eventually.of_forall ?_
    intro s
    exact (iy m f z₀ s).differentiableOn
  have : (Filter.atTop:Filter (Finset (a0 f (Set.univ:Set ℂ)))).NeBot:=
    Filter.atTop_neBot
  exact b0.differentiableOn hF isOpen_univ
lemma gH
    (m:ℕ) (f:ℂ→ℂ) (z₀ z:ℂ)
    (s:Finset (a0 f (Set.univ:Set ℂ)))
    (hs:a8 (f:=f) z₀⊆s):
    ag m f s z=
      ag m f (a8 (f:=f) z₀) z*
        aq m f z₀ s z:=by
  classical
  let fiber:Finset (a0 f (Set.univ:Set ℂ)):=
    a8 (f:=f) z₀
  let P:a0 f (Set.univ:Set ℂ)→Prop:=fun p=>p∈fiber
  let term:a0 f (Set.univ:Set ℂ)→ℂ:=
    fun p=>a4 m (z/o p)
  have e4:s.filter P=fiber:=by
    ext p
    constructor
    · intro hp
      exact (Finset.mem_filter.mp hp).2
    · intro hp
      exact Finset.mem_filter.mpr ⟨hs hp,hp⟩
  have bt:
      (∏p∈s with P p,term p)* (∏p∈s with ¬P p,term p)=∏p∈s,term p:=by
    simpa [term] using
      (Finset.prod_filter_mul_prod_filter_not (s:=s) (p:=P) (f:=term))
  have hP: (∏p∈s with P p,term p)=ag m f fiber z:=by
    have hg:∀x∈s\fiber,(if x∈fiber then term x else (1:ℂ))=1:=by
      intro x hx
      have dr:x∉fiber:=(Finset.mem_sdiff.mp hx).2
      simp [dr]
    have e3:
        ∀x∈fiber,term x=(if x∈fiber then term x else (1:ℂ)):=by
      intro x hx
      simp [hx]
    have dP:=(Finset.prod_subset_one_on_sdiff (s₁:=fiber) (s₂:=s)
        (f:=term) (g:=fun x=>if x∈fiber then term x else (1:ℂ)) hs hg e3)
    simpa [ag,term,P,fiber,Finset.prod_filter] using dP.symm
  have c2: (∏p∈s with ¬P p,term p)=aq m f z₀ s z:=by
    simp [aq,ar,term,P,fiber,
      Finset.prod_filter,aA]
  have b0:∏p∈s,term p=(∏p∈s with P p,term p)* (∏p∈s with ¬P p,term p):=
    bt.symm
  calc
    ag m f s z
        =∏p∈s,term p:=by simp [ag,term]
    _=(∏p∈s with P p,term p)* (∏p∈s with ¬P p,term p):=b0
    _=ag m f fiber z*aq m f z₀ s z:=by
      simp [hP,c2,fiber]
end Complex.ab
end
section
noncomputable section
open Complex Filter Function Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.ab
theorem gT
    (m:ℕ) (f:ℂ→ℂ)
    (s:Finset (a0 f (Set.univ:Set ℂ))) (z₀:ℂ):
    analyticOrderAt (fun z:ℂ=>∏p∈s,a4 m (z/o p))
        z₀=((s.filter (fun p=>o p=z₀)).card:ℕ∞):=by
  classical
  refine Finset.induction_on s ?base ?step
  · simp [analyticOrderAt_eq_zero]
  · intro p s hp hs
    by_cases c2:o p=z₀
    · have e4:o p≠0:=p.property
      have bt:
          AnalyticAt ℂ (fun z:ℂ=>a4 m (z/o p)) z₀:=by
        exact (bX m p).analyticAt z₀
      have dr:AnalyticAt ℂ (fun z:ℂ=>∏q∈s,a4 m
          (z/o q)) z₀:=by
        simpa [ag] using! cC m f s z₀
      let fac:ℂ→ℂ:=fun z:ℂ=>a4 m (z/o p)
      let b0:ℂ→ℂ:=fun z:ℂ=>∏q∈s,a4 m (z/o q)
      have hmul:
          analyticOrderAt (fac*b0) z₀=
            analyticOrderAt fac z₀+analyticOrderAt b0 z₀:=by
        simpa [fac,b0] using (analyticOrderAt_mul (z₀:=z₀) bt dr)
      have e3:
          (Finset.filter (fun q=>o q=z₀) (insert p s)).card=
            (Finset.filter (fun q=>o q=z₀) s).card+1:=by
        simp [c2,hp,Finset.filter_insert]
      have es:analyticOrderAt fac z₀=(1:ℕ∞):=by
        simpa [fac,c2] using
          (i9 (m:=m) (a:=o p) e4)
      have er:analyticOrderAt b0 z₀=((s.filter
          (fun q=>o q=z₀)).card:ℕ∞):=by
        simpa [b0] using hs
      have dP:
          (fun z:ℂ=>∏q∈insert p s,a4 m (z/o q))
            =ᶠ[𝓝 z₀] (fac*b0):=by
        refine Filter.Eventually.of_forall ?_
        intro z
        simp [fac,b0,Finset.prod_insert,hp,Pi.mul_apply]
      calc
        analyticOrderAt (fun z:ℂ=>∏q∈insert p s,a4 m
            (z/o q)) z₀=analyticOrderAt (fac*b0) z₀:=by
              simpa using (analyticOrderAt_congr dP)
        _=analyticOrderAt fac z₀+analyticOrderAt b0 z₀:=hmul
        _=(1:ℕ∞)+ ((s.filter (fun q=>o q=z₀)).card:ℕ∞):=by
              simp [es,er]
        _=(((insert p s).filter (fun q=>o q=z₀)).card:ℕ∞):=by
              simp [e3,Nat.add_comm]
    · have bt:
          AnalyticAt ℂ (fun z:ℂ=>a4 m (z/o p)) z₀:=by
        exact (bX m p).analyticAt z₀
      have e6:analyticOrderAt (fun z:ℂ=>a4 m
          (z/o p)) z₀=0:=by
        have e4:o p≠0:=p.property
        have h0:a4 m (z₀/o p)≠0:=by
          have : (z₀/o p)≠1:=by
            intro h1
            have :z₀=o p:=by
              have :z₀=(z₀/o p)* (o p):=by
                simp [div_eq_mul_inv]
              simpa [h1,div_eq_mul_inv,e4] using this
            exact c2 (this.symm)
          exact (dW m (z₀/o p)).2 this
        simpa using (bt.analyticOrderAt_eq_zero).2 (by simpa using h0)
      have e3:
          (Finset.filter (fun q=>o q=z₀) (insert p s)).card=
            (Finset.filter (fun q=>o q=z₀) s).card:=by
        simp [c2,Finset.filter_insert]
      have dr:AnalyticAt ℂ (fun z:ℂ=>∏q∈s,a4 m
          (z/o q)) z₀:=by
        simpa [ag] using! cC m f s z₀
      let fac:ℂ→ℂ:=fun z:ℂ=>a4 m (z/o p)
      let b0:ℂ→ℂ:=fun z:ℂ=>∏q∈s,a4 m (z/o q)
      have hmul:
          analyticOrderAt (fac*b0) z₀=
            analyticOrderAt fac z₀+analyticOrderAt b0 z₀:=by
        simpa [fac,b0] using (analyticOrderAt_mul (z₀:=z₀) bt dr)
      have dP:
          (fun z:ℂ=>∏q∈insert p s,a4 m (z/o q))
            =ᶠ[𝓝 z₀] (fac*b0):=by
        refine Filter.Eventually.of_forall ?_
        intro z
        simp [fac,b0,Finset.prod_insert,hp,Pi.mul_apply]
      calc
        analyticOrderAt (fun z:ℂ=>∏q∈insert p s,a4 m
        (z/o q)) z₀
            =analyticOrderAt (fac*b0) z₀:=by
              simpa using (analyticOrderAt_congr dP)
        _=analyticOrderAt b0 z₀:=by
              calc
                analyticOrderAt (fac*b0) z₀=analyticOrderAt fac z₀+
                    analyticOrderAt b0 z₀:=hmul
                _=analyticOrderAt b0 z₀:=by
                      have e5:analyticOrderAt fac z₀=0:=by
                        simpa [fac] using e6
                      simp [e5]
        _=((s.filter (fun q=>o q=z₀)).card:ℕ∞):=by
              simpa [b0] using hs
        _=(((insert p s).filter (fun q=>o q=z₀)).card:ℕ∞):=by
              simpa using congrArg (fun n:ℕ=> (n:ℕ∞)) e3.symm
theorem gK
    (m:ℕ) (f:ℂ→ℂ) (z₀:ℂ)
    (s:Finset (a0 f (Set.univ:Set ℂ)))
    (hs:a8 (f:=f) z₀⊆s):
    analyticOrderAt
        (fun z:ℂ=>∏p∈s,a4 m (z/o p))
        z₀=((a8 (f:=f) z₀).card:ℕ∞):=by
  have h:=
    gT
      (m:=m) (f:=f) (s:=s) (z₀:=z₀)
  have c2:
      s.filter (fun p=>o p=z₀)=
        a8 (f:=f) z₀:=by
    ext p
    constructor
    · intro dr
      have b0:o p=z₀:=(Finset.mem_filter.mp dr).2
      simpa [aA] using b0
    · intro bt
      have b0:o p=z₀:=
        (aA (f:=f) (z₀:=z₀) p).1 bt
      have dP:p∈s:=hs (by simpa [aA] using b0)
      exact Finset.mem_filter.2 ⟨dP,b0⟩
  simpa [c2] using h
theorem gX
    (m:ℕ) (f:ℂ→ℂ) (z₀:ℂ)
    (s:Finset (a0 f (Set.univ:Set ℂ)))
    (hs:a8 (f:=f) z₀⊆s):
    ∃g:ℂ→ℂ,
      AnalyticAt ℂ g z₀∧g z₀≠0∧
        (fun z:ℂ=>∏p∈s,a4 m (z/o p))
          =ᶠ[𝓝 z₀]
          fun z:ℂ=> (z-z₀)^ (a8 (f:=f) z₀).card•g z:=by
  let F:ℂ→ℂ:=fun z:ℂ=>∏p∈s,a4 m (z/o p)
  have b0:AnalyticAt ℂ F z₀:=by
    simpa [F,ag] using! cC m f s z₀
  have bt:
      analyticOrderAt F z₀=
        ((a8 (f:=f) z₀).card:ℕ∞):=by
    simpa [F] using
      (gK (m:=m)
      (f:=f) (z₀:=z₀) (s:=s) hs)
  refine (b0.analyticOrderAt_eq_natCast (n:=(a8
    (f:=f) z₀).card)).1 ?_
  simp [bt]
end Complex.ab
end
end
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.ab
theorem gO
    (m:ℕ) (f:ℂ→ℂ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1))):
    TendstoLocallyUniformlyOn
      (fun s:Finset (a0 f (Set.univ:Set ℂ))=>ag m f s)
      (a3 m f (Set.univ:Set ℂ))
      Filter.atTop
      (Set.univ:Set ℂ):=by
  have b0:
      HasProdLocallyUniformlyOn
        (fun (p:a0 f (Set.univ:Set ℂ)) (z:ℂ)=>
          a4 m (z/o p))
        (a3 m f (Set.univ:Set ℂ))
        (Set.univ:Set ℂ):=
    bW (m:=m) (f:=f) h_sum
  simpa [HasProdLocallyUniformlyOn,ag] using! b0
theorem gM
    (m:ℕ) (f:ℂ→ℂ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1)))
    (z₀:ℂ) (k:ℕ) {K:Set ℂ} (hK:IsCompact K) (e3:∀z∈K,z≠z₀):
    TendstoUniformlyOn
      (fun s z=> (ag m f s z)/ (z-z₀)^k)
      (fun z=> (a3 m f (Set.univ:Set ℂ) z)/ (z-z₀)^k)
      (Filter.atTop:Filter (Finset (a0 f (Set.univ:Set ℂ))))
      K:=by
  have dP:
      TendstoLocallyUniformlyOn
        (fun s:Finset (a0 f (Set.univ:Set ℂ))=>ag m f s)
        (a3 m f (Set.univ:Set ℂ))
        Filter.atTop
        K:=
    (gO (m:=m) (f:=f) h_sum).mono
      (by intro z hz;simp)
  have dr:
      TendstoUniformlyOn
        (fun s:Finset (a0 f (Set.univ:Set ℂ))=>ag m f s)
        (a3 m f (Set.univ:Set ℂ))
        Filter.atTop
        K:=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 dP
  let h:ℂ→ℂ:=fun z=> ((z-z₀)^k)⁻¹
  have hh:∃C,∀z∈K, ‖h z‖ ≤C:=by
    have c2:ContinuousOn h K:=by
      have hpow:ContinuousOn (fun z:ℂ=> (z-z₀)^k) K:=by
        fun_prop
      refine hpow.inv₀ ?_
      intro z hz
      have e4:z-z₀≠0:=sub_ne_zero.mpr (e3 z hz)
      exact pow_ne_zero k e4
    have bt:IsCompact (h '' K):=hK.image_of_continuousOn c2
    rcases (isBounded_iff_forall_norm_le.1 bt.isBounded) with ⟨C,hC⟩
    refine ⟨C, ?_⟩
    intro z hz
    exact hC (h z) ⟨z,hz,rfl⟩
  have b0:=
    (TendstoUniformlyOn.vhF (p:=(Filter.atTop:Filter (Finset (a0 f
    (Set.univ:Set ℂ)))))
        (K:=K)
        (F:=fun s z=>ag m f s z)
        (f:=fun z=>a3 m f (Set.univ:Set ℂ) z)
        (h:=h)
        dr hh)
  simpa [h,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using b0
theorem dz
    (m:ℕ) (f:ℂ→ℂ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1)))
    (z₀:ℂ) (k:ℕ):
    TendstoLocallyUniformlyOn
      (fun s z=> (ag m f s z)/ (z-z₀)^k)
      (fun z=> (a3 m f (Set.univ:Set ℂ) z)/ (z-z₀)^k)
      (Filter.atTop:Filter (Finset (a0 f (Set.univ:Set ℂ))))
      ((Set.univ:Set ℂ)\ {z₀}):=by
  have bt:IsOpen ((Set.univ:Set ℂ)\ {z₀}):=by
    have c2: ((Set.univ:Set ℂ)\ {z₀})=({z₀}:Set ℂ)ᶜ:=by
      ext z
      simp
    simp [c2]
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact bt).2 ?_
  intro K b0 hK
  have dr:∀z∈K,z≠z₀:=by
    intro z dP
    have :z∈ (Set.univ:Set ℂ)\ {z₀}:=b0 dP
    exact by simpa [Set.mem_sdiff,Set.mem_singleton_iff] using this.2
  exact gM
    (m:=m) (f:=f) h_sum (z₀:=z₀) (k:=k) (hK:=hK) dr
open Filter
theorem dN
    (m:ℕ) (f:ℂ→ℂ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1)))
    (z₀:ℂ):
    ∃ε>0,∃u:ℂ→ℂ,AnalyticAt ℂ u z₀∧
      u z₀≠0∧
        ∀z:ℂ,z∈Metric.ball z₀ ε→z≠z₀→
          (a3 m f (Set.univ:Set ℂ) z)/
              (z-z₀)^ (a8 (f:=f) z₀).card=
            (ai m f z₀ z)*u z:=by
  let fiber:Finset (a0 f (Set.univ:Set ℂ)):=
    a8 (f:=f) z₀
  have e5:∃u:ℂ→ℂ,AnalyticAt ℂ u z₀∧u z₀≠0∧
          (fun z:ℂ=>ag m f fiber z)=ᶠ[𝓝 z₀]
            fun z:ℂ=> (z-z₀)^fiber.card•u z:=by
    simpa [fiber,ag] using
      (gX (m:=m) (f:=f) (z₀:=z₀)
        (s:=fiber) (by rfl:fiber⊆fiber))
  rcases e5 with ⟨u,h5,h4,es⟩
  have e6: {z:ℂ | ag m f fiber z=
      (z-z₀)^fiber.card•u z}∈𝓝 z₀:=es
  rcases Metric.mem_nhds_iff.1 e6 with ⟨ε,hε,dr⟩
  refine ⟨ε,hε,u,h5,h4, ?_⟩
  have hq:
      TendstoLocallyUniformlyOn (fun s z=> (ag m f s z)/ (z-z₀)^fiber.card)
        (fun z=> (a3 m f (Set.univ:Set ℂ) z)/ (z-z₀)^fiber.card)
        (Filter.atTop:Filter (Finset (a0 f (Set.univ:Set ℂ))))
        ((Set.univ:Set ℂ)\ {z₀}):=
    dz
      (m:=m) (f:=f) (h_sum:=h_sum) (z₀:=z₀) (k:=fiber.card)
  have hcomp:
      TendstoLocallyUniformlyOn
        (fun s:Finset (a0 f (Set.univ:Set ℂ))=>
          aq m f z₀ s)
        (ai m f z₀)
        Filter.atTop
        (Set.univ:Set ℂ):=
    dx (m:=m) (f:=f)
    (z₀:=z₀) h_sum
  intro z hz b0
  have h6:z∈ ((Set.univ:Set ℂ)\ {z₀}):=by
    refine ⟨by simp, ?_⟩
    simpa [Set.mem_singleton_iff] using b0
  have hF:Tendsto (fun s:Finset (a0 f (Set.univ:Set ℂ))=>
          (ag m f s z)/ (z-z₀)^fiber.card) (Filter.atTop:Filter _)
        (𝓝 ((a3 m f (Set.univ:Set ℂ) z)/ (z-z₀)^fiber.card)):=
    hq.tendsto_at h6
  have h3:Tendsto (fun s:Finset (a0 f (Set.univ:Set ℂ))=>
          aq m f z₀ s z) (Filter.atTop:Filter _)
        (𝓝 (ai m f z₀ z)):=
    hcomp.tendsto_at (by simp :z∈ (Set.univ:Set ℂ))
  have hG:Tendsto (fun s:Finset (a0 f (Set.univ:Set ℂ))=>
          (aq m f z₀ s z)*u z) (Filter.atTop:Filter _)
        (𝓝 ((ai m f z₀ z)*u z)):=
    (h3.mul tendsto_const_nhds)
  have er:∀ᶠ s:Finset (a0 f (Set.univ:Set ℂ)) in (Filter.atTop:Filter _),
      fiber⊆s:=iP (f:=f) z₀
  have bt:
      ∀ᶠ s:Finset (a0 f (Set.univ:Set ℂ)) in (Filter.atTop:Filter _),
        (ag m f s z)/ (z-z₀)^fiber.card
          =(aq m f z₀ s z)*u z:=by
    filter_upwards [er] with s hs
    have c2:
        ag m f s z=
          ag m f fiber z*aq m f z₀ s z:=by
      simpa [fiber] using
        (gH (m:=m) (f:=f) (z₀:=z₀)
          (z:=z) (s:=s) hs)
    have dP:
        ag m f fiber z=(z-z₀)^fiber.card•u z:=by
      exact dr hz
    have e3: (z-z₀)^fiber.card≠0:=
      pow_ne_zero _ (sub_ne_zero.mpr b0)
    set a:ℂ:=(z-z₀)^fiber.card
    have ha:a≠0:=by simpa [a] using e3
    set c:ℂ:=aq m f z₀ s z with hc
    rw [c2,dP,smul_eq_mul]
    calc
      ((a*u z)*c)/a
          =(a* (u z*c))/a:=by simp [mul_assoc]
      _=u z*c:=by
            simpa [mul_assoc] using (mul_div_cancel_left₀ (u z*c) ha)
      _=c*u z:=by ac_rfl
      _=(aq m f z₀ s z)*u z:=by
            simp [c]
  have h0:
      Tendsto
        (fun s:Finset (a0 f (Set.univ:Set ℂ))=>
          (ag m f s z)/ (z-z₀)^fiber.card)
        (Filter.atTop:Filter _)
        (𝓝 ((ai m f z₀ z)*u z)):=by
    have e4:
        ∀ᶠ s:Finset (a0 f (Set.univ:Set ℂ)) in (Filter.atTop:Filter _),
          (aq m f z₀ s z)*u z
            =(ag m f s z)/ (z-z₀)^fiber.card:=by
      filter_upwards [bt] with s hs
      exact hs.symm
    exact (hG.congr' e4)
  exact tendsto_nhds_unique hF h0
theorem gY
    (m:ℕ) (f:ℂ→ℂ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1)))
    (z₀:ℂ):∃r>0,BddAbove (norm∘ (fun z:ℂ=>
      (a3 m f (Set.univ:Set ℂ) z)/
        (z-z₀)^ (a8 (f:=f) z₀).card) ''
      ((Metric.ball z₀ r)\ {z₀})):=by
  rcases dN (m:=m) (f:=f) (h_sum:=h_sum)
    (z₀:=z₀) with ⟨ε,hε,u,huA,hu0,hEq⟩
  have hh:ContinuousAt u z₀:=huA.continuousAt
  have h4: {z:ℂ | ‖u z-u z₀‖ <1}∈𝓝 z₀:=by
    have :u⁻¹' Metric.ball (u z₀) (1:ℝ)∈𝓝 z₀:=
      hh.preimage_mem_nhds (Metric.ball_mem_nhds (u z₀) (by norm_num))
    simpa [Metric.ball,dist_eq_norm,Set.preimage] using this
  rcases Metric.mem_nhds_iff.1 h4 with ⟨r0,e6,er⟩
  set r:ℝ:=min (ε/2) r0
  have hrpos:0<r:=lt_min (by nlinarith [hε]) e6
  have dr:r<ε:=lt_of_le_of_lt (min_le_left _ _) (by nlinarith [hε])
  have e3:∀z∈Metric.ball z₀ r, ‖u z‖ ≤ ‖u z₀‖ +1:=by
    intro z hz
    have hn:z∈Metric.ball z₀ r0:=by
      have :r≤r0:=min_le_right _ _
      exact Metric.ball_subset_ball this hz
    have es: ‖u z-u z₀‖ <1:=er hn
    have h5: ‖u z‖ ≤ ‖u z-u z₀‖ + ‖u z₀‖ :=by
      simpa [sub_eq_add_neg,add_assoc] using
        (norm_add_le (u z-u z₀) (u z₀))
    have : ‖u z‖ ≤1+ ‖u z₀‖ :=le_trans h5 (by nlinarith [le_of_lt es])
    nlinarith [this]
  have e5:
      DifferentiableOn ℂ (ai m f z₀) (Set.univ:Set ℂ):=
    dD (m:=m) (f:=f) (z₀:=z₀) h_sum
  have e4:ContinuousOn (ai m f z₀) (Metric.closedBall z₀ r):=
    (e5.continuousOn).mono (by intro z hz;simp)
  have hK:IsCompact (Metric.closedBall z₀ r):=isCompact_closedBall _ _
  rcases (isBounded_iff_forall_norm_le.1 (hK.image_of_continuousOn e4).isBounded) with ⟨C,hC⟩
  refine ⟨r,hrpos,⟨C* (‖u z₀‖ +1), ?_⟩⟩
  rintro _ ⟨z,h3,rfl⟩
  rcases h3 with ⟨b0,h6⟩
  have dP:z∈Metric.ball z₀ ε:=Metric.ball_subset_ball dr.le b0
  have h0:z≠z₀:=by simpa [Set.mem_singleton_iff] using h6
  have hq:
      (a3 m f (Set.univ:Set ℂ) z)/
          (z-z₀)^ (a8 (f:=f) z₀).card
        =ai m f z₀ z*u z:=
    hEq z dP h0
  have bt: ‖ai m f z₀ z‖ ≤C:=by
    have ho:z∈Metric.closedBall z₀ r:=Metric.mem_closedBall.2 (le_of_lt b0)
    exact hC _ ⟨z,ho,rfl⟩
  have hl: ‖u z‖ ≤ ‖u z₀‖ +1:=e3 z b0
  have c2:0≤C:=le_trans (norm_nonneg _) bt
  have hmul: ‖ai m f z₀ z*u z‖ ≤C* (‖u z₀‖ +1):=by
    calc
      ‖ai m f z₀ z*u z‖
          = ‖ai m f z₀ z‖ * ‖u z‖ :=by simp
      _≤C* (‖u z₀‖ +1):=by
            exact mul_le_mul bt hl (norm_nonneg _) c2
  simpa [Function.comp,hq] using hmul
theorem i2
    (m:ℕ) (f:ℂ→ℂ) (z₀:ℂ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1))):
    ai m f z₀ z₀≠0:=by
  let Φ:a0 f (Set.univ:Set ℂ)→ℂ:=
    fun p=>if o p=z₀ then (1:ℂ)
      else a4 m (z₀/o p)
  let a:a0 f (Set.univ:Set ℂ)→ℂ:=fun p=>Φ p-1
  have h3:∀p,Φ p≠0:=by
    intro p
    by_cases hp:o p=z₀
    · simp [Φ,hp]
    · have hn:o p≠z₀:=hp
      have hz:z₀/o p≠ (1:ℂ):=by
        intro h
        by_cases c2:o p=0
        · have :z₀/o p=(0:ℂ):=by simp [c2]
          have bt:=h
          rw [this] at bt
          exact (show False from (by simpa using (show (0:ℂ)≠ (1:ℂ) from by simp) bt))
        · have :z₀=o p:=(div_eq_one_iff_eq c2).1 h
          exact hn this.symm
      have hE:a4 m (z₀/o p)≠0:=by
        intro h0
        have :z₀/o p=(1:ℂ):=
          (bY (m:=m) (z:=z₀/o p)).1 h0
        exact hz this
      simp [Φ,hp,hE]
  have b0: ‖z₀‖ ≤ max ‖z₀‖ 1:=le_max_left _ _
  set R:ℝ:=max ‖z₀‖ 1
  have hRpos:0<R:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_right _ _)
  let u:a0 f (Set.univ:Set ℂ)→ℝ:=
    fun p=> (4*R^ (m+1))* (‖o p‖⁻¹^ (m+1))
  have hu:Summable u:=h_sum.mul_left (4*R^ (m+1))
  have h4:
      ∀ᶠ p:a0 f (Set.univ:Set ℂ) in Filter.cofinite,
        (2*R:ℝ)< ‖o p‖ :=by
    have hl: ({p:a0 f (Set.univ:Set ℂ) | ‖o p‖ ≤
        2*R}:Set _).Finite:=by
      have :Metric.closedBall (0:ℂ) (2*R)⊆ (Set.univ:Set ℂ):=by simp
      exact bb (f:=f) (U:=(Set.univ:Set ℂ)) (B:=2*R) this
    have :=hl.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have :¬ ‖o p‖ ≤2*R:=by simpa using hp
    exact lt_of_not_ge this
  have e6:
      ∀ᶠ p in Filter.cofinite, ‖a p‖ ≤u p:=by
    filter_upwards [h4] with p hp
    have hA:0< ‖o p‖ :=lt_trans (by nlinarith [hRpos]) hp
    have es: ‖z₀/o p‖ ≤ (1/2:ℝ):=by
      have e3:0< (2*R:ℝ):=by nlinarith [hRpos]
      have hinv: ‖o p‖⁻¹< (2*R)⁻¹:=by
        simpa [one_div] using (one_div_lt_one_div_of_lt e3 hp)
      have e4: ‖z₀‖ * ‖o p‖⁻¹≤R* ‖o p‖⁻¹:=by
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (norm_nonneg _))
        exact b0
      have e5:R* ‖o p‖⁻¹<R* (2*R)⁻¹:=
        mul_lt_mul_of_pos_left hinv hRpos
      have ht: ‖z₀‖ * ‖o p‖⁻¹<R* (2*R)⁻¹:=
        lt_of_le_of_lt e4 e5
      have er:R* (2*R)⁻¹=(1/2:ℝ):=by
        have hh: (R:ℝ)≠0:=hRpos.ne'
        have :R* (2*R)⁻¹=R/ (2*R):=by simp [div_eq_mul_inv]
        rw [this]
        field_simp [hh]
      have h5: ‖z₀/o p‖ = ‖z₀‖ * ‖o p‖⁻¹:=by
        simp [div_eq_mul_inv]
      have ho: ‖z₀/o p‖ < (1/2:ℝ):=by
        calc
          ‖z₀/o p‖ = ‖z₀‖ * ‖o p‖⁻¹:=h5
          _<R* (2*R)⁻¹:=ht
          _=(1/2:ℝ):=er
      exact le_of_lt ho
    have hE:
        ‖a4 m (z₀/o p)-1‖ ≤
          4* ‖z₀/o p‖ ^ (m+1):=
      cB (m:=m) (z:=z₀/o p) es
    have hB:
        ‖z₀/o p‖ ^ (m+1)≤
          (R^ (m+1))* (‖o p‖⁻¹^ (m+1)):=by
      have : ‖z₀/o p‖ = ‖z₀‖ * ‖o p‖⁻¹:=by
        simp [div_eq_mul_inv]
      rw [this]
      have : (‖z₀‖ * ‖o p‖⁻¹)^ (m+1)=
          ‖z₀‖ ^ (m+1)* (‖o p‖⁻¹^ (m+1)):=by
        simp [mul_pow]
      rw [this]
      have hv: ‖z₀‖ ^ (m+1)≤R^ (m+1):=
        pow_le_pow_left₀ (norm_nonneg z₀) b0 (m+1)
      gcongr
    have h6:o p≠z₀:=by
      intro h
      have : ‖o p‖ ≤R:=by
        simp [h,R]
      exact (not_lt_of_ge this) (lt_trans (by nlinarith [hRpos]) hp)
    have ha: ‖a p‖ = ‖a4 m (z₀/o p)-1‖ :=by
      simp [a,Φ,h6,sub_eq_add_neg]
    calc
      ‖a p‖ = ‖a4 m (z₀/o p)-1‖ :=ha
      _≤4* ‖z₀/o p‖ ^ (m+1):=by
            simpa [sub_eq_add_neg,add_comm] using hE
      _≤4* (R^ (m+1)* (‖o p‖⁻¹^ (m+1))):=by
            gcongr
      _=u p:=by
            simp [u,mul_assoc,mul_comm]
  have dr:Summable (fun p=> ‖a p‖):=by
    refine (Summable.of_norm_bounded_eventually (E:=ℝ) (f:=fun p=> ‖a p‖) (g:=u) hu ?_)
    filter_upwards [e6] with p hp
    simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg (a p))] using hp
  have dP:
      (∏' p:a0 f (Set.univ:Set ℂ),(1+a p))≠0:=
    tprod_one_add_ne_zero_of_summable (R:=ℂ) (f:=a) (hf:=fun p=>by
      simpa [a,Φ,add_sub_cancel] using h3 p) dr
  have : (∏' p:a0 f (Set.univ:Set ℂ),(1+a p))=
      ai m f z₀ z₀:=by
    simp [a,Φ,ai,jN]
  exact by
    intro h0
    exact dP (by simpa [this] using h0)
end Complex.ab
end
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.ab
theorem ir
    (m:ℕ) (f:ℂ→ℂ) (z₀:ℂ) (k:ℕ)
    (s:Finset (a0 f (Set.univ:Set ℂ))):
    DifferentiableOn ℂ (fun z:ℂ=> (ag m f s z)/ (z-z₀)^k)
      ((Set.univ:Set ℂ)\ {z₀}):=by
  have b0:DifferentiableOn ℂ (ag m f s) (Set.univ:Set ℂ):=by
    exact (dK m f s).differentiableOn
  have bt:DifferentiableOn ℂ (fun z:ℂ=> (z-z₀)^k) ((Set.univ:Set ℂ)\ {z₀}):=by
    have :Differentiable ℂ (fun z:ℂ=> (z-z₀)^k):=by
      fun_prop
    exact this.differentiableOn
  by_cases hk:k=0
  · subst hk
    simpa [pow_zero] using! (b0.mono (by intro z hz;exact hz.1))
  · have dr:∀z∈ ((Set.univ:Set ℂ)\ {z₀}),(fun z:ℂ=> (z-z₀)^k) z≠0:=by
      intro z hz
      have dP:z≠z₀:=by
        simpa [Set.mem_sdiff,Set.mem_singleton_iff] using hz.2
      exact pow_ne_zero _ (sub_ne_zero.mpr dP)
    have c2:
        DifferentiableOn ℂ (fun z:ℂ=> ((z-z₀)^k)⁻¹) ((Set.univ:Set ℂ)\ {z₀}):=
      bt.inv dr
    simpa [div_eq_mul_inv] using! (b0.mono (by intro z hz;exact hz.1)).mul c2
theorem gP
    (m:ℕ) (f:ℂ→ℂ) (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1)))
    (z₀:ℂ) (k:ℕ):DifferentiableOn ℂ
      (fun z:ℂ=> (a3 m f (Set.univ:Set ℂ) z)/ (z-z₀)^k)
      ((Set.univ:Set ℂ)\ {z₀}):=by
  have bt:IsOpen ((Set.univ:Set ℂ)\ {z₀}):=by
    have c2: ((Set.univ:Set ℂ)\ {z₀})=({z₀}:Set ℂ)ᶜ:=by
      ext z;simp
    simp [c2]
  have b0:=
    dz
      (m:=m) (f:=f) h_sum (z₀:=z₀) (k:=k)
  refine b0.differentiableOn ?_ bt
  refine Filter.Eventually.of_forall ?_
  intro s
  exact ir (m:=m) (f:=f) (z₀:=z₀) (k:=k) s
theorem gW
    (m:ℕ) (f:ℂ→ℂ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1)))
    (z₀:ℂ):∃r>0,DifferentiableOn ℂ (Function.update
          (fun z:ℂ=> (a3 m f (Set.univ:Set ℂ) z)/
            (z-z₀)^ (a8 (f:=f) z₀).card) z₀
          (limUnder (𝓝[≠] z₀) (fun z:ℂ=> (a3 m f (Set.univ:Set ℂ) z)/
                (z-z₀)^ (a8 (f:=f) z₀).card)))
        (Metric.ball z₀ r):=by
  rcases gY (m:=m) (f:=f)
      (h_sum:=h_sum) (z₀:=z₀) with ⟨r,hrpos,hbdd⟩
  refine ⟨r,hrpos, ?_⟩
  have c2:Metric.ball z₀ r∈𝓝 z₀:=Metric.ball_mem_nhds z₀ hrpos
  have b0:DifferentiableOn ℂ (fun z:ℂ=>
        (a3 m f (Set.univ:Set ℂ) z)/
          (z-z₀)^ (a8 (f:=f) z₀).card)
      ((Metric.ball z₀ r)\ {z₀}):=by
    have bt:=
      gP
        (m:=m) (f:=f) h_sum (z₀:=z₀)
        (k:=(a8 (f:=f) z₀).card)
    refine bt.mono ?_
    intro z hz
    exact ⟨by simp,hz.2⟩
  have hb:BddAbove (norm∘ (fun z:ℂ=> (a3 m f (Set.univ:Set ℂ) z)/
      (z-z₀)^ (a8 (f:=f) z₀).card) ''
    ((Metric.ball z₀ r)\ {z₀})):=hbdd
  simpa using
    (Complex.differentiableOn_update_limUnder_of_bddAbove (f:=fun z:ℂ=>
        (a3 m f (Set.univ:Set ℂ) z)/
          (z-z₀)^ (a8 (f:=f) z₀).card)
      (s:=Metric.ball z₀ r) (c:=z₀) c2 b0 hb)
theorem gZ
    (m:ℕ) (f:ℂ→ℂ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1)))
    (z₀:ℂ):AnalyticAt ℂ (Function.update (fun z:ℂ=>
          (a3 m f (Set.univ:Set ℂ) z)/
        (z-z₀)^ (a8 (f:=f) z₀).card) z₀
        (limUnder (𝓝[≠] z₀) (fun z:ℂ=> (a3 m f (Set.univ:Set ℂ) z)/
              (z-z₀)^ (a8 (f:=f) z₀).card)))
      z₀:=by
  rcases
      gW
        (m:=m) (f:=f) h_sum (z₀:=z₀) with ⟨r,hrpos,hdiff⟩
  let g:ℂ→ℂ:=
    Function.update
      (fun z:ℂ=>
        (a3 m f (Set.univ:Set ℂ) z)/
          (z-z₀)^ (a8 (f:=f) z₀).card)
      z₀
      (limUnder (𝓝[≠] z₀) fun z:ℂ=>
        (a3 m f (Set.univ:Set ℂ) z)/
          (z-z₀)^ (a8 (f:=f) z₀).card)
  have bt:ContinuousAt g z₀:=
    (hdiff.differentiableAt (Metric.ball_mem_nhds z₀ hrpos)).continuousAt
  have hd:
      ∀ᶠ z in 𝓝[≠] z₀,DifferentiableAt ℂ g z:=by
    have b0:Metric.ball z₀ r∈𝓝[≠] z₀:=by
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ?_
      refine ⟨Metric.ball z₀ r,Metric.ball_mem_nhds z₀ hrpos, ?_⟩
      intro z hz
      exact hz.1
    filter_upwards [b0] with z hz
    exact (hdiff z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  simpa [g] using Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd bt
theorem il
    (m:ℕ) (f:ℂ→ℂ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1)))
    (z₀:ℂ):
    ∃q:ℂ→ℂ,
      AnalyticAt ℂ q z₀∧
        q z₀=
          limUnder (𝓝[≠] z₀) (fun z:ℂ=>
            (a3 m f (Set.univ:Set ℂ) z)/
              (z-z₀)^ (a8 (f:=f) z₀).card)∧
        ∀z:ℂ,z≠z₀→
          q z=
            (a3 m f (Set.univ:Set ℂ) z)/
              (z-z₀)^ (a8 (f:=f) z₀).card:=by
  let q:ℂ→ℂ:=
    Function.update
      (fun z:ℂ=>
        (a3 m f (Set.univ:Set ℂ) z)/
          (z-z₀)^ (a8 (f:=f) z₀).card)
      z₀
      (limUnder (𝓝[≠] z₀) fun z:ℂ=>
        (a3 m f (Set.univ:Set ℂ) z)/
          (z-z₀)^ (a8 (f:=f) z₀).card)
  refine ⟨q, ?_, ?_, ?_⟩
  · simpa [q] using
      gZ
        (m:=m) (f:=f) (h_sum:=h_sum) (z₀:=z₀)
  · simp [q]
  · intro z hz
    simp [q,Function.update_of_ne hz]
theorem dB
    (m:ℕ) (f:ℂ→ℂ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1)))
    (z₀:ℂ):
    analyticOrderNatAt (a3 m f (Set.univ:Set ℂ)) z₀=
      (a8 (f:=f) z₀).card:=by
  set k:ℕ:=(a8 (f:=f) z₀).card
  let F:ℂ→ℂ:=a3 m f (Set.univ:Set ℂ)
  let q0:ℂ→ℂ:=fun z=>F z/ (z-z₀)^k
  rcases il
      (m:=m) (f:=f) (h_sum:=h_sum) (z₀:=z₀) with
    ⟨q,hqA,hq_self,hq_ne⟩
  have c2:DifferentiableOn ℂ F (Set.univ:Set ℂ):=
    bG (m:=m) (f:=f) h_sum
  have hA:AnalyticAt ℂ F z₀:=by
    refine (Complex.analyticAt_iff_eventually_differentiableAt).2 ?_
    refine Filter.Eventually.of_forall ?_
    intro z
    have :DifferentiableWithinAt ℂ F (Set.univ:Set ℂ) z:=c2 z (by simp)
    exact this.differentiableAt (by simp)
  rcases
      dN (m:=m) (f:=f) (h_sum:=h_sum)
      (z₀:=z₀)
    with ⟨ε,hε,u,huA,hu0,hEq⟩
  let g:ℂ→ℂ:=fun z=> (ai m f z₀ z)*u z
  have e3:DifferentiableOn ℂ (ai m f z₀)
      (Set.univ:Set ℂ):=
    dD (m:=m) (f:=f) (z₀:=z₀) h_sum
  have dP:ContinuousAt (ai m f z₀) z₀:=
    (e3 z₀ (by simp)).differentiableAt (by simp) |>.continuousAt
  have h6:ContinuousAt g z₀:=(dP.mul huA.continuousAt)
  have hB:g z₀≠0:=by
    have h3:ai m f z₀ z₀≠0:=
      i2 (m:=m) (f:=f) (z₀:=z₀) h_sum
    exact mul_ne_zero h3 hu0
  have es:∀ᶠ z in 𝓝[≠] z₀,z∈ (({z₀}:Set ℂ)ᶜ):=
    Filter.eventually_of_mem
      (self_mem_nhdsWithin: (({z₀}:Set ℂ)ᶜ)∈𝓝[≠] z₀) (fun _ hz=>hz)
  have dr:∀ᶠ z in 𝓝[≠] z₀,z≠z₀:=by
    filter_upwards [es] with z hz
    simpa [Set.mem_compl_singleton_iff] using hz
  have hn:Tendsto q0 (𝓝[≠] z₀) (𝓝 (g z₀)):=by
    have hh:∀ᶠ z in 𝓝[≠] z₀,z∈Metric.ball z₀ ε:=
      Filter.eventually_of_mem
        (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z₀ hε)) (fun _ hz=>hz)
    have heq:q0=ᶠ[𝓝[≠] z₀] g:=by
      filter_upwards [hh,dr] with z hz hv
      have hq:=hEq z hz hv
      simpa [q0,F,k,g,smul_eq_mul] using hq
    exact (h6.continuousWithinAt.tendsto.congr' heq.symm)
  have ht:limUnder (𝓝[≠] z₀) q0=g z₀:=hn.limUnder_eq
  have hE:q z₀≠0:=by
    have e5:q z₀=limUnder (𝓝[≠] z₀) q0:=by
      simpa [q0,F,k] using hq_self
    have :q z₀=g z₀:=e5.trans ht
    exact this.symm▸hB
  have e4: (fun z:ℂ=>F z)=ᶠ[𝓝[≠] z₀] fun z:ℂ=> (z-z₀)^k•q z:=by
    filter_upwards [dr] with z hz
    have b0: (z-z₀)^k≠0:=pow_ne_zero _ (sub_ne_zero.mpr hz)
    have hq:q z=q0 z:=by simpa [q0,F,k] using hq_ne z hz
    have hmul: (z-z₀)^k*q0 z=F z:=by
      calc
        (z-z₀)^k*q0 z
            =(((z-z₀)^k)*F z)/ ((z-z₀)^k):=by
                simp [q0,div_eq_mul_inv,mul_assoc]
        _=F z:=by
              simpa [mul_assoc] using (mul_div_cancel_left₀ (F z) b0)
    have :F z=(z-z₀)^k*q z:=by
      calc
        F z=(z-z₀)^k*q0 z:=hmul.symm
        _=(z-z₀)^k*q z:=by simp [hq]
    simpa [smul_eq_mul] using this
  have h4:ContinuousAt F z₀:=
    (c2 z₀ (by simp)).differentiableAt (by simp) |>.continuousAt
  have h5:ContinuousAt q z₀:=hqA.continuousAt
  have e6:F z₀=(z₀-z₀)^k•q z₀:=by
    have hF:Tendsto F (𝓝[≠] z₀) (𝓝 (F z₀)):=h4.continuousWithinAt.tendsto
    have hpow:
        Tendsto (fun z:ℂ=> (z-z₀)^k) (𝓝[≠] z₀) (𝓝 ((z₀-z₀)^k)):=
      ((continuousAt_id.sub continuousAt_const).pow k).continuousWithinAt.tendsto
    have hH:
        Tendsto (fun z:ℂ=> (z-z₀)^k•q z) (𝓝[≠] z₀)
          (𝓝 ((z₀-z₀)^k•q z₀)):=
      hpow.mul (h5.continuousWithinAt.tendsto)
    have hu:Tendsto F (𝓝[≠] z₀) (𝓝 ((z₀-z₀)^k•q z₀)):=
      hH.congr' e4.symm
    exact tendsto_nhds_unique hF hu
  have ho:∀ᶠ z in 𝓝 z₀,F z=(z-z₀)^k•q z:=by
    have h0:Metric.ball z₀ 1∈𝓝 z₀:=Metric.ball_mem_nhds z₀ (by norm_num)
    have er:∀ᶠ z in 𝓝 z₀,z∈Metric.ball z₀ 1:=
      Filter.eventually_of_mem h0 (fun _ hz=>hz)
    filter_upwards [er] with z _hz
    by_cases bt:z=z₀
    · subst bt
      simpa using e6
    · have b0: (z-z₀)^k≠0:=pow_ne_zero _ (sub_ne_zero.mpr bt)
      have hq:q z=q0 z:=by simpa [q0,F,k] using hq_ne z bt
      have hmul: (z-z₀)^k*q0 z=F z:=by
        calc
          (z-z₀)^k*q0 z
              =(((z-z₀)^k)*F z)/ ((z-z₀)^k):=by
                  simp [q0,div_eq_mul_inv,mul_assoc]
          _=F z:=by
                simpa [mul_assoc] using (mul_div_cancel_left₀ (F z) b0)
      have :F z=(z-z₀)^k*q z:=by
        calc
          F z=(z-z₀)^k*q0 z:=hmul.symm
          _=(z-z₀)^k*q z:=by simp [hq]
      simpa [smul_eq_mul] using this
  have hC:analyticOrderAt F z₀=k:=
    (hA.analyticOrderAt_eq_natCast (n:=k)).2 ⟨q,hqA,hE,ho⟩
  have hl:analyticOrderNatAt F z₀=k:=by
    simp [analyticOrderNatAt,hC]
  simpa [F,k] using hl
theorem dw
    (m:ℕ) {f:ℂ→ℂ} (hf:Differentiable ℂ f)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1)))
    {z₀:ℂ} (b0:z₀≠0):
    analyticOrderNatAt (a3 m f (Set.univ:Set ℂ)) z₀=
      analyticOrderNatAt f z₀:=by
  have c2:
      analyticOrderNatAt (a3 m f (Set.univ:Set ℂ)) z₀=
        (a8 (f:=f) z₀).card:=
    dB (m:=m) (f:=f) (h_sum:=h_sum)
      (z₀:=z₀)
  have bt:
      (a8 (f:=f) z₀).card=analyticOrderNatAt f z₀:=
    cu (hf:=hf) (z₀:=z₀) b0
  simpa [bt] using c2
end Complex.ab
end
section
namespace Complex.ab
open scoped Topology
open Set
lemma aF {f:ℂ→ℂ} (hf:Differentiable ℂ f)
    (hnot:∃z:ℂ,f z≠0):
    ∀z:ℂ,analyticOrderAt f z≠ ⊤ :=by
  rcases hnot with ⟨z1,c2⟩
  have bt:AnalyticOnNhd ℂ f (Set.univ:Set ℂ):=by
    intro z hz
    exact (Differentiable.analyticAt (f:=f) hf z)
  have b0:analyticOrderAt f z1≠ ⊤ :=by
    have :analyticOrderAt f z1=0:=
      (hf.analyticAt z1).analyticOrderAt_eq_zero.2 c2
    simp [this]
  intro z
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (hf:=bt)
    (U:=(Set.univ:Set ℂ)) (x:=z1) (y:=z) (by simpa using isPreconnected_univ)
    (by simp) (by simp) b0
lemma iX
    {f:ℂ→ℂ} (hf:Differentiable ℂ f) (hnot:∃z:ℂ,f z≠0)
    {B r:ℝ} (hrpos:0<r) (er:r≤B) (e3:∀p:a0 f (Set.univ:Set ℂ),
      ‖o p‖ ≤B→ r≠ ‖o p‖):
    ∀u:ℂ, ‖u‖ =r→f u≠0:=by
  intro u hur
  have b0:u≠0:=by
    intro b0
    subst b0
    have : (0:ℝ)=r:=by simpa using hur
    exact (ne_of_gt hrpos) this.symm
  intro e6
  have dP:analyticOrderAt f u≠ ⊤ :=
    aF (f:=f) hf hnot u
  have dr:analyticOrderNatAt f u≠0:=by
    intro h0
    have es: (analyticOrderNatAt f u:ENat)=0:=by simp [h0]
    have e5:analyticOrderAt f u=0:=by
      have hcast: (analyticOrderNatAt f u:ENat)=analyticOrderAt f u:=
        Nat.cast_analyticOrderNatAt (f:=f) (z₀:=u) dP
      simpa [hcast] using es
    have h3:AnalyticAt ℂ f u:=Differentiable.analyticAt (f:=f) hf u
    exact ((h3.analyticOrderAt_eq_zero).1 e5) e6
  have c2:0< (a8 (f:=f) u).card:=by
    have e4:=
      cu (hf:=hf) (z₀:=u) b0
    have :0<analyticOrderNatAt f u:=Nat.pos_of_ne_zero dr
    simpa [e4] using this
  rcases Finset.card_pos.mp c2 with ⟨p,hp⟩
  have bt:o p=u:=
    (aA (f:=f) (z₀:=u) p).1 hp
  have h4: ‖o p‖ ≤B:=by
    have : ‖o p‖ =r:=by simp [bt,hur]
    simpa [this] using er
  have :r≠ ‖o p‖ :=e3 p h4
  exact this (by simp [bt,hur])
theorem gJ
    (m:ℕ) (f:ℂ→ℂ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1)))
    (z₀:ℂ):
    analyticOrderAt (a3 m f (Set.univ:Set ℂ)) z₀=
      ((a8 (f:=f) z₀).card:ℕ∞):=by
  let F:ℂ→ℂ:=a3 m f (Set.univ:Set ℂ)
  have dP:
      analyticOrderNatAt F z₀=(a8 (f:=f) z₀).card:=by
    simpa [F] using
      (dB
        (m:=m) (f:=f) (h_sum:=h_sum) (z₀:=z₀))
  have bt:DifferentiableOn ℂ F (Set.univ:Set ℂ):=by
    simpa [F] using bG (m:=m) (f:=f) h_sum
  have dr:Differentiable ℂ F:=by
    intro z
    exact (bt z (by simp)).differentiableAt (by simp)
  have c2:analyticOrderAt F z₀≠ ⊤ :=
    aF (hf:=dr)
      ⟨0,by simp [F,b8]⟩ z₀
  have hcast: (analyticOrderNatAt F z₀:ℕ∞)=analyticOrderAt F z₀:=
    Nat.cast_analyticOrderNatAt (f:=F) (z₀:=z₀) c2
  have b0:
      (analyticOrderNatAt F z₀:ℕ∞)=
        ((a8 (f:=f) z₀).card:ℕ∞):=by
    simp [dP]
  simpa [F,hcast] using b0
theorem dQ
    (m:ℕ) (f:ℂ→ℂ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1)))
    {z:ℂ} (hz:∀p:a0 f (Set.univ:Set ℂ),z≠o p):
    a3 m f (Set.univ:Set ℂ) z≠0:=by
  let F:ℂ→ℂ:=a3 m f (Set.univ:Set ℂ)
  have b0:a8 (f:=f) z= ∅ :=by
    ext p
    constructor
    · intro hp
      exact False.elim (hz p ((aA (f:=f) (z₀:=z) p).1 hp).symm)
    · intro hp
      simp at hp
  have bt:
      analyticOrderAt F z=(0:ℕ∞):=by
    have h:=
      gJ
        (m:=m) (f:=f) (h_sum:=h_sum) (z₀:=z)
    simpa [F,b0] using h
  have c2:AnalyticAt ℂ F z:=by
    refine (Complex.analyticAt_iff_eventually_differentiableAt).2 ?_
    refine Filter.Eventually.of_forall ?_
    intro w
    exact (((bG m f h_sum) w
      (by simp)).differentiableAt (by simp))
  exact (c2.analyticOrderAt_eq_zero).1 bt
theorem gG
    {f:ℂ→ℂ} {z:ℂ}
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (2:ℕ)))
    (hz:∀p:a0 f (Set.univ:Set ℂ),z≠o p):
    logDeriv (a3 1 f (Set.univ:Set ℂ)) z=
      ∑' p:a0 f (Set.univ:Set ℂ),
        (1/ (z-o p)+1/o p):=
  h9 h_sum hz
    (dQ 1 f h_sum hz)
end ab
end Complex
end
section
open Set
open scoped ENNReal
namespace Metric
variable {X:Type*} [PseudoMetricSpace X]
variable {x:X} {r R:ℝ}
open scoped Function
variable {ι:Type*} [LinearOrder ι] [SuccOrder ι]
end Metric
namespace Metric
variable {X:Type*} [PseudoEMetricSpace X]
open scoped Function
variable {ι:Type*} [LinearOrder ι] [SuccOrder ι]
end Metric
namespace Metric
variable {X:Type*} [PseudoMetricSpace X]
variable {x:X} {r R:ℝ}
end Metric
end
section
namespace Complex.ab
open Filter Topology Set Complex
open scoped BigOperators Topology
noncomputable def aa (m:ℕ) (f:ℂ→ℂ) (z:ℂ):ℂ:=
  z^ (analyticOrderNatAt f 0)*a3 m f (Set.univ:Set ℂ) z
theorem bm (m:ℕ) (f:ℂ→ℂ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1))):
    Differentiable ℂ (a3 m f (Set.univ:Set ℂ)):=by
  intro z
  have b0:
      DifferentiableOn ℂ (a3 m f (Set.univ:Set ℂ)) (Set.univ:Set ℂ):=
    bG (m:=m) (f:=f) h_sum
  exact (b0 z (by simp)).differentiableAt (by simp)
theorem cy (m:ℕ) (f:ℂ→ℂ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1))) (z:ℂ):
    AnalyticAt ℂ (a3 m f (Set.univ:Set ℂ)) z:=
  (bm m f h_sum).analyticAt z
theorem cz (m:ℕ) (f:ℂ→ℂ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1))):
    Differentiable ℂ (aa m f):=by
  have b0:Differentiable ℂ (a3 m f (Set.univ:Set ℂ)):=by
    exact bm m f h_sum
  simpa [aa] using! (differentiable_id.pow (analyticOrderNatAt f 0)).mul b0
theorem eb {m:ℕ} {f:ℂ→ℂ} (hf:Differentiable ℂ f)
    (hnot:∃z:ℂ,f z≠0) (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1))) {z:ℂ} (hz:f z≠0):aa m f z≠0:=by
  have e4:∀w:ℂ,analyticOrderAt f w≠ ⊤ :=
    aF (hf:=hf) hnot
  have er:AnalyticAt ℂ f z:=hf.analyticAt z
  have bt:analyticOrderNatAt f z=0:=by
    have :analyticOrderAt f z=0:=(er.analyticOrderAt_eq_zero).2 hz
    have hcast: (analyticOrderNatAt f z:ℕ∞)=analyticOrderAt f z:=
      Nat.cast_analyticOrderNatAt (f:=f) (z₀:=z) (e4 z)
    have : (analyticOrderNatAt f z:ℕ∞)=0:=by simp [hcast,this]
    exact_mod_cast this
  have e5:AnalyticAt ℂ (a3 m f (Set.univ:Set ℂ)) z:=by
    exact cy m f h_sum z
  by_cases b0:z=0
  · subst b0
    have es:analyticOrderNatAt f 0=0:=by simpa using bt
    simp [aa,es,b8]
  · have hp:z^ (analyticOrderNatAt f 0)≠0:=pow_ne_zero _ b0
    have dP:
        analyticOrderNatAt (a3 m f (Set.univ:Set ℂ)) z=0:=by
      simpa [bt] using
        (dw (m:=m) (hf:=hf)
          (h_sum:=h_sum) (z₀:=z) b0)
    have e6:a3 m f (Set.univ:Set ℂ) z≠0:=by
      have dr:
          Differentiable ℂ (a3 m f (Set.univ:Set ℂ)):=by
        exact bm m f h_sum
      have c2:
          analyticOrderAt (a3 m f (Set.univ:Set ℂ)) z≠ ⊤ :=
        aF (hf:=dr)
          ⟨0,by simp [b8]⟩ z
      have e3:
          (analyticOrderNatAt (a3 m f (Set.univ:Set ℂ)) z:ℕ∞)=
            analyticOrderAt (a3 m f (Set.univ:Set ℂ)) z:=
        Nat.cast_analyticOrderNatAt
          (f:=a3 m f (Set.univ:Set ℂ)) (z₀:=z) c2
      have :analyticOrderAt (a3 m f (Set.univ:Set ℂ)) z=0:=by
        have :
            (analyticOrderNatAt
              (a3 m f (Set.univ:Set ℂ)) z:ℕ∞)=0:=by
          exact_mod_cast dP
        simp [e3] at this
        simpa using this
      exact (e5.analyticOrderAt_eq_zero).1 this
    exact mul_ne_zero hp e6
lemma ix
    (m:ℕ) (f:ℂ→ℂ) (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1))):
    analyticOrderNatAt (a3 m f (Set.univ:Set ℂ)) 0=0:=by
  have b0:
      Differentiable ℂ (a3 m f (Set.univ:Set ℂ)):=by
    exact bm m f h_sum
  have bt:
      analyticOrderAt (a3 m f (Set.univ:Set ℂ)) 0≠ ⊤ :=
    aF (hf:=b0)
      ⟨0,by simp [b8]⟩ 0
  have dr:AnalyticAt ℂ (a3 m f (Set.univ:Set ℂ)) 0:=
    b0.analyticAt 0
  have c2:a3 m f (Set.univ:Set ℂ) 0≠0:=by
    simp [b8]
  have :analyticOrderAt (a3 m f (Set.univ:Set ℂ)) 0=0:=
    (dr.analyticOrderAt_eq_zero).2 c2
  have hcast:
      (analyticOrderNatAt (a3 m f (Set.univ:Set ℂ)) 0:ℕ∞)=
        analyticOrderAt (a3 m f (Set.univ:Set ℂ)) 0:=
    Nat.cast_analyticOrderNatAt
      (f:=a3 m f (Set.univ:Set ℂ)) (z₀:=(0:ℂ)) bt
  have :
      (analyticOrderNatAt (a3 m f (Set.univ:Set ℂ)) 0:ℕ∞)=
        0:=by
    simp [hcast,this]
  exact_mod_cast this
theorem iR
    (m:ℕ) {f:ℂ→ℂ} (hf:Differentiable ℂ f)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1))) (z:ℂ):
    analyticOrderNatAt (aa m f) z=analyticOrderNatAt f z:=by
  by_cases dP:z=0
  · subst dP
    have bt:AnalyticAt ℂ (fun z:ℂ=>z^analyticOrderNatAt f 0) 0:=by
      simpa using! (analyticAt_id.pow (analyticOrderNatAt f 0))
    have b0:
        analyticOrderAt (fun z:ℂ=>z^analyticOrderNatAt f 0) 0≠ ⊤ :=
      aF
        (hf:=(differentiable_id.pow (analyticOrderNatAt f 0)))
        ⟨1,by simp⟩ 0
    have c2:AnalyticAt ℂ (a3 m f (Set.univ:Set ℂ)) 0:=by
      exact cy m f h_sum 0
    have er:
        analyticOrderNatAt (a3 m f (Set.univ:Set ℂ)) 0=0:=
      ix (m:=m) (f:=f) h_sum
    have h0:analyticOrderNatAt (fun z:ℂ=>z) 0=1:=by
      have e5:Differentiable ℂ (fun z:ℂ=>z):=differentiable_id
      have hdiv:
          (MeromorphicOn.divisor (fun z:ℂ=>z) (Set.univ:Set ℂ)) 0=
            (analyticOrderNatAt (fun z:ℂ=>z) 0:ℤ):=by
        simpa using
          (bn
            (f:=fun z:ℂ=>z) e5 0)
      have es: (MeromorphicOn.divisor (fun z:ℂ=>z) (Set.univ:Set ℂ)) 0=1:=by
        simpa using
          (MeromorphicOn.divisor_sub_const_self (z₀:=(0:ℂ))
            (U:=(Set.univ:Set ℂ)) (by simp))
      have : (analyticOrderNatAt (fun z:ℂ=>z) 0:ℤ)=1:=by
        simpa [hdiv] using es
      exact_mod_cast this
    have dr:
        analyticOrderNatAt (fun z:ℂ=>z^analyticOrderNatAt f 0) 0=
          analyticOrderNatAt f 0:=by
      have h3:AnalyticAt ℂ (fun z:ℂ=>z) 0:=by
        simpa [id] using! (analyticAt_id:AnalyticAt ℂ (id:ℂ→ℂ) 0)
      simpa [h0] using! (analyticOrderNatAt_pow (hf:=h3) (n:=analyticOrderNatAt f 0))
    have hmul:
        analyticOrderNatAt (aa m f) 0=
          analyticOrderNatAt (fun z:ℂ=>z^analyticOrderNatAt f 0) 0+
            analyticOrderNatAt (a3 m f (Set.univ:Set ℂ)) 0:=by
      have e3:
          analyticOrderAt (a3 m f (Set.univ:Set ℂ)) 0≠ ⊤ :=
        aF
          (hf:=bm m f h_sum)
          ⟨0,by simp [b8]⟩ 0
      simpa [aa] using!
        analyticOrderNatAt_mul (hf:=bt) (hg:=c2)
          (hf':=b0) (hg':=e3)
    simp [hmul,dr,er]
  · have bt:AnalyticAt ℂ (fun z:ℂ=>z^analyticOrderNatAt f 0) z:=by
      simpa using! (analyticAt_id.pow (analyticOrderNatAt f 0))
    have b0:
        analyticOrderAt (fun z:ℂ=>z^analyticOrderNatAt f 0) z≠ ⊤ :=
      aF
        (hf:=(differentiable_id.pow (analyticOrderNatAt f 0)))
        ⟨1,by simp⟩ z
    have dr:analyticOrderNatAt (fun z:ℂ=>z^analyticOrderNatAt f 0) z=0:=by
      have h4: (fun z:ℂ=>z^analyticOrderNatAt f 0) z≠0:=by
        simp [dP]
      have :analyticOrderAt (fun z:ℂ=>z^analyticOrderNatAt f 0) z=0:=
        ((bt).analyticOrderAt_eq_zero).2 h4
      have hcast: (analyticOrderNatAt (fun z:ℂ=>z^analyticOrderNatAt f 0) z:ℕ∞)=
          analyticOrderAt (fun z:ℂ=>z^analyticOrderNatAt f 0) z:=
        Nat.cast_analyticOrderNatAt
          (f:=fun z:ℂ=>z^analyticOrderNatAt f 0) (z₀:=z) b0
      have : (analyticOrderNatAt (fun z:ℂ=>z^analyticOrderNatAt f 0) z:ℕ∞)=0:=by
        simp [hcast,this]
      exact_mod_cast this
    have e6:
        analyticOrderNatAt (a3 m f (Set.univ:Set ℂ)) z=
          analyticOrderNatAt f z:=
      dw
        (m:=m) (hf:=hf) (h_sum:=h_sum) (z₀:=z) dP
    have c2:AnalyticAt ℂ (a3 m f (Set.univ:Set ℂ)) z:=by
      exact cy m f h_sum z
    have e4:
        analyticOrderAt (a3 m f (Set.univ:Set ℂ)) z≠ ⊤ :=
      aF
        (hf:=bm m f h_sum)
        ⟨0,by simp [b8]⟩ z
    have hmul:
        analyticOrderNatAt (aa m f) z=
          analyticOrderNatAt (fun z:ℂ=>z^analyticOrderNatAt f 0) z+
            analyticOrderNatAt (a3 m f (Set.univ:Set ℂ)) z:=by
      simpa [aa] using!
        analyticOrderNatAt_mul (hf:=bt) (hg:=c2)
          (hf':=b0) (hg':=e4)
    simp [hmul,dr,e6]
theorem jB
    (m:ℕ) {f:ℂ→ℂ} (hf:Differentiable ℂ f)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1))):
    MeromorphicOn.divisor (aa m f) (Set.univ:Set ℂ)=
      MeromorphicOn.divisor f (Set.univ:Set ℂ):=by
  ext z
  have b0:Differentiable ℂ (aa m f):=
    cz (m:=m) f h_sum
  have bt:Differentiable ℂ f:=hf
  have c2:
      (MeromorphicOn.divisor (aa m f) (Set.univ:Set ℂ)) z=
        (analyticOrderNatAt (aa m f) z:ℤ):=by
    simpa using (bn (f:=aa m f) b0 z)
  have dr:
      (MeromorphicOn.divisor f (Set.univ:Set ℂ)) z=
        (analyticOrderNatAt f z:ℤ):=by
    simpa using (bn (f:=f) bt z)
  simp [c2,dr,iR (m:=m) (hf:=hf) (h_sum:=h_sum) z]
theorem jq
    (m:ℕ) {f:ℂ→ℂ} (hf:Differentiable ℂ f) (hnot:∃z:ℂ,f z≠0)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1))):
    MeromorphicOn.divisor (fun z:ℂ=>f z/aa m f z) (Set.univ:Set ℂ)=0:=by
  have e4:MeromorphicOn f (Set.univ:Set ℂ):=by
    intro z hz
    exact (hf.analyticAt z).meromorphicAt
  have e3:Differentiable ℂ (aa m f):=
    cz (m:=m) f h_sum
  have dP:MeromorphicOn (aa m f) (Set.univ:Set ℂ):=by
    intro z hz
    exact (e3.analyticAt z).meromorphicAt
  rcases hnot with ⟨z1,e6⟩
  have e5:aa m f z1≠0:=
    eb (m:=m) (f:=f) hf ⟨z1,e6⟩ h_sum e6
  have h3:∀z∈ (Set.univ:Set ℂ),meromorphicOrderAt f z≠ ⊤ :=by
    intro z es
    have bt:meromorphicOrderAt f z1≠ ⊤ :=by
      have hn:MeromorphicAt f z1:=e4 z1 (by simp)
      have dr:ContinuousAt f z1:=(hf.differentiableAt).continuousAt
      have c2:∀ᶠ w in 𝓝 z1,f w≠0:=
        (dr.ne_iff_eventually_ne continuousAt_const).1 e6
      have b0:∀ᶠ w in 𝓝[≠] z1,f w≠0:=
        eventually_nhdsWithin_of_eventually_nhds c2
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf:=hn)).2 b0
    exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (hf:=e4)
      (x:=z1) (hU:=isPreconnected_univ) (h₁x:=by simp) (hy:=by simp) bt
  have ho:
      ∀z∈ (Set.univ:Set ℂ),meromorphicOrderAt (aa m f) z≠ ⊤ :=by
    intro z es
    have bt:meromorphicOrderAt (aa m f) z1≠ ⊤ :=by
      have h6:MeromorphicAt (aa m f) z1:=dP z1 (by simp)
      have dr:ContinuousAt (aa m f) z1:=
        (e3.differentiableAt).continuousAt
      have c2:∀ᶠ w in 𝓝 z1,aa m f w≠0:=
        (dr.ne_iff_eventually_ne continuousAt_const).1 e5
      have b0:∀ᶠ w in 𝓝[≠] z1,aa m f w≠0:=
        eventually_nhdsWithin_of_eventually_nhds c2
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf:=h6)).2 b0
    exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (hf:=dP)
      (x:=z1) (hU:=isPreconnected_univ) (h₁x:=by simp) (hy:=by simp) bt
  have h0:
      ∀z∈ (Set.univ:Set ℂ),
        meromorphicOrderAt (fun z:ℂ=> (aa m f z)⁻¹) z≠ ⊤ :=by
    intro z es
    have er:
        MeromorphicOn (fun z:ℂ=> (aa m f z)⁻¹) (Set.univ:Set ℂ):=
      dP.inv
    have bt:
        meromorphicOrderAt (fun z:ℂ=> (aa m f z)⁻¹) z1≠ ⊤ :=by
      have hh:MeromorphicAt (fun z:ℂ=> (aa m f z)⁻¹) z1:=
        er z1 (by simp)
      have h4:ContinuousAt (aa m f) z1:=
        (e3.differentiableAt).continuousAt
      have dr:ContinuousAt (fun z:ℂ=> (aa m f z)⁻¹) z1:=
        h4.inv₀ e5
      have hl: (fun z:ℂ=> (aa m f z)⁻¹) z1≠0:=by
        simpa using inv_ne_zero e5
      have c2:
          ∀ᶠ w in 𝓝 z1,(fun z:ℂ=> (aa m f z)⁻¹) w≠0:=
        (dr.ne_iff_eventually_ne continuousAt_const).1 hl
      have b0:
          ∀ᶠ w in 𝓝[≠] z1,(fun z:ℂ=> (aa m f z)⁻¹) w≠0:=
        eventually_nhdsWithin_of_eventually_nhds c2
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf:=hh)).2 b0
    exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (hf:=er)
      (x:=z1) (hU:=isPreconnected_univ) (h₁x:=by simp) (hy:=by simp) bt
  have h5:MeromorphicOn.divisor (aa m f) (Set.univ:Set ℂ)=
      MeromorphicOn.divisor f (Set.univ:Set ℂ):=
    jB (m:=m) (hf:=hf) (h_sum:=h_sum)
  calc
    MeromorphicOn.divisor (fun z:ℂ=>f z/aa m f z) (Set.univ:Set ℂ)
        =MeromorphicOn.divisor
            (fun z:ℂ=>f z* (aa m f z)⁻¹) (Set.univ:Set ℂ):=by
            simp [div_eq_mul_inv]
    _=MeromorphicOn.divisor f (Set.univ:Set ℂ)+
          MeromorphicOn.divisor (fun z:ℂ=> (aa m f z)⁻¹) (Set.univ:Set ℂ):=by
          simpa using (MeromorphicOn.divisor_fun_mul (U:=(Set.univ:Set ℂ))
            (f₁:=f) (f₂:=fun z=> (aa m f z)⁻¹) e4 (dP.inv)
            h3 h0)
    _=MeromorphicOn.divisor f (Set.univ:Set ℂ)-
          MeromorphicOn.divisor (aa m f) (Set.univ:Set ℂ):=by
          simp [sub_eq_add_neg]
    _=0:=by
          simp [h5]
theorem j5
    (m:ℕ) {f:ℂ→ℂ} (hf:Differentiable ℂ f) (hnot:∃z:ℂ,f z≠0)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1))):
    ∃H:ℂ→ℂ,Differentiable ℂ H∧ (∀z,H z≠0)∧∀z:ℂ,f z=
      H z*z^ (analyticOrderNatAt f 0)*a3 m f (Set.univ:Set ℂ) z:=by
  let denom:ℂ→ℂ:=aa m f
  let q:ℂ→ℂ:=fun z=>f z/denom z
  have b0:Differentiable ℂ denom:=
    cz (m:=m) f h_sum
  have c2:MeromorphicOn q (Set.univ:Set ℂ):=by
    intro z e5
    have hF:MeromorphicAt f z:=(hf.analyticAt z).meromorphicAt
    have h6:MeromorphicAt denom z:=(b0.analyticAt z).meromorphicAt
    simpa [q,denom,div_eq_mul_inv] using! (hF.mul h6.inv)
  let H:ℂ→ℂ:=toMeromorphicNFOn q (Set.univ:Set ℂ)
  have hQ:MeromorphicNFOn H (Set.univ:Set ℂ):=
    meromorphicNFOn_toMeromorphicNFOn q (Set.univ:Set ℂ)
  have dP:MeromorphicOn.divisor H (Set.univ:Set ℂ)=0:=by
    have hu:MeromorphicOn.divisor q (Set.univ:Set ℂ)=0:=
      jq (m:=m) (f:=f) (hf:=hf)
        (hnot:=hnot) (h_sum:=h_sum)
    simpa [H,hu] using
      (MeromorphicOn.divisor_of_toMeromorphicNFOn
        (f:=q) (U:=(Set.univ:Set ℂ)) c2)
  have hA:AnalyticOnNhd ℂ H (Set.univ:Set ℂ):=by
    have :
        (0:Function.locallyFinsuppWithin (Set.univ:Set ℂ) ℤ)≤
          MeromorphicOn.divisor H (Set.univ:Set ℂ):=by
      simp [dP]
    exact (MeromorphicNFOn.divisor_nonneg_iff_analyticOnNhd (h₁f:=hQ)).1 (by simp [dP])
  have bt:Differentiable ℂ H:=by
    intro z
    exact (hA z (by simp)).differentiableAt
  rcases hnot with ⟨z1,e3⟩
  have dr:denom z1≠0:=
    eb (m:=m) (f:=f) hf ⟨z1,e3⟩ h_sum e3
  have hJ:AnalyticAt ℂ q z1:=by
    have h5:AnalyticAt ℂ denom z1:=b0.analyticAt z1
    exact (hf.analyticAt z1).div h5 dr
  have hB:MeromorphicNFAt q z1:=hJ.meromorphicNFAt
  have e4:toMeromorphicNFAt q z1=q:=(toMeromorphicNFAt_eq_self (f:=q) (x:=z1)).2 hB
  have hM:H z1=q z1:=by
    have hx:z1∈ (Set.univ:Set ℂ):=by simp
    have :toMeromorphicNFOn q (Set.univ:Set ℂ) z1=toMeromorphicNFAt q z1 z1:=
      (toMeromorphicNFOn_eq_toMeromorphicNFAt (f:=q) (U:=(Set.univ:Set ℂ)) c2 hx)
    simpa [H,e4] using this
  have h4:H z1≠0:=by
    have :q z1≠0:=div_ne_zero e3 dr
    simpa [hM] using this
  have er:∀z:ℂ,analyticOrderAt H z≠ ⊤ :=by
    exact aF (hf:=bt) ⟨z1,h4⟩
  have e6:∀z:ℂ,analyticOrderNatAt H z=0:=by
    intro z
    have hE:
        (MeromorphicOn.divisor H (Set.univ:Set ℂ)) z=(analyticOrderNatAt H z:ℤ):=by
      simpa using (bn (f:=H) bt z)
    have : (MeromorphicOn.divisor H (Set.univ:Set ℂ)) z=0:=by
      simp [dP]
    have : (analyticOrderNatAt H z:ℤ)=0:=by simpa [hE] using this
    exact_mod_cast this
  have ho:∀z:ℂ,H z≠0:=by
    intro z
    have hcast: (analyticOrderNatAt H z:ℕ∞)=analyticOrderAt H z:=
      Nat.cast_analyticOrderNatAt (f:=H) (z₀:=z) (er z)
    have :analyticOrderAt H z=0:=by
      have : (analyticOrderNatAt H z:ℕ∞)=0:=by exact_mod_cast (e6 z)
      simpa [hcast] using this
    exact ((hA z (by simp)).analyticOrderAt_eq_zero).1 this
  have hS:AnalyticOnNhd ℂ f (Set.univ:Set ℂ):=fun z e5=>hf.analyticAt z
  have ht:AnalyticOnNhd ℂ denom (Set.univ:Set ℂ):=fun z e5=>b0.analyticAt z
  have hn:AnalyticOnNhd ℂ (fun z=>H z*denom z) (Set.univ:Set ℂ):=
    (hA.mul ht)
  have hl:f=ᶠ[𝓝 z1] fun z=>H z*denom z:=by
    have h3:∀ᶠ z in 𝓝 z1,denom z≠0:=
      (b0.differentiableAt.continuousAt.ne_iff_eventually_ne continuousAt_const).1 dr
    have es:H=ᶠ[𝓝 z1] q:=by
      have hx:z1∈ (Set.univ:Set ℂ):=by simp
      have hH:
          toMeromorphicNFOn q (Set.univ:Set ℂ)=ᶠ[𝓝 z1] toMeromorphicNFAt q z1:=by
        simpa [H] using (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds (f:=q)
          (U:=(Set.univ:Set ℂ)) c2 hx)
      simpa [H,e4] using hH
    filter_upwards [h3,es] with z hC hN
    have h0:q z*denom z=f z:=by
      dsimp [q]
      field_simp [hC]
    calc
      f z=q z*denom z:=h0.symm
      _=H z*denom z:=by simp [hN]
  have hv:f=fun z=>H z*denom z:=
    AnalyticOnNhd.eq_of_eventuallyEq (hf:=hS) (hg:=hn) hl
  refine ⟨H,bt,ho, ?_⟩
  intro z
  have hh:f z=H z*denom z:=congrArg (fun g=>g z) hv
  simpa [denom,aa,mul_assoc,mul_left_comm,mul_comm] using hh
end Complex.ab
end
section
open Filter Function MeromorphicOn Metric Real Set
namespace Function.locallyFinsuppWithin
variable {E:Type*} [NormedAddCommGroup E]
lemma bH {D:locallyFinsupp E ℤ} {r:ℝ} {z:E}
    (hz:z∈ (toClosedBall r D).support): ‖z‖ ≤ |r| :=by
  have b0:z∈closedBall (0:E) |r| :=(toClosedBall r D).supportWithinDomain hz
  simpa [mem_closedBall,dist_zero_right] using b0
lemma bV {D:locallyFinsupp E ℤ} {r:ℝ} {z:E}
    (hz: ‖z‖ ≤ |r|):toClosedBall r D z=D z:=by
  have b0:z∈closedBall (0:E) |r| :=by
    simpa [mem_closedBall,dist_zero_right] using hz
  simpa using toClosedBall_eval_within (f:=D) b0
lemma dE
    {D:locallyFinsupp E ℤ} {r:ℝ} {z:E} (b0:z∈D.support) (bt: ‖z‖ ≤ |r|):
    z∈ (toClosedBall r D).support:=by
  rw [Function.mem_support]
  rw [bV bt]
  rwa [Function.mem_support] at b0
lemma iZ {D:locallyFinsupp E ℤ} {r:ℝ} {z:E}
    (hz:z∈ (toClosedBall r D).support):z∈D.support:=by
  have b0: ‖z‖ ≤ |r| :=bH hz
  rw [Function.mem_support] at hz⊢
  rw [bV b0] at hz
  exact hz
noncomputable def bc {E:Type*} [NormedAddCommGroup E] [ProperSpace E]
    (D:locallyFinsupp E ℤ) (R:ℝ):ℝ:=by
  classical
  exact
    (((finiteSupport (toClosedBall R D) (isCompact_closedBall (0:E) |R|)).toFinset).filter
      (fun z=>z≠ (0:E))).sum fun z=> (D z:ℝ)
end Function.locallyFinsuppWithin
namespace Function.locallyFinsuppWithin
theorem gU
    {R:ℝ} {f:ℂ→ℂ} (hf:Differentiable ℂ f) (hR:R≠0):
    logCounting (divisor f ⊤) R=
      circleAverage (log ‖f ·‖) 0 R-log ‖meromorphicTrailingCoeffAt f 0‖ :=by
  have b0:Meromorphic f:=fun z=> (hf.analyticAt z).meromorphicAt
  simpa [top_eq_univ] using
    logCounting_divisor_eq_circleAverage_sub_const (f:=f) b0 hR
end Function.locallyFinsuppWithin
end
section
namespace Real
theorem j7 {x:ℝ} (hx:0≤x):
    log (1+exp x)≤x+log 2:=by
  have c2: (1:ℝ)≤exp x:=by
    simpa using (one_le_exp_iff.2 hx)
  have b0:1+exp x≤2*exp x:=by linarith
  have bt:log (1+exp x)≤log (2*exp x):=
    log_le_log (by positivity) b0
  calc
    log (1+exp x)≤log (2*exp x):=bt
    _=log 2+x:=by simp [log_mul,add_comm]
    _=x+log 2:=by ring
theorem iM {x y:ℝ} (hy:0≤y) (hx:0≤x)
    (bt:y≤exp x):
    log (1+y)≤x+log 2:=by
  have b0:0< (1:ℝ)+y:=by linarith
  have hle: (1:ℝ)+y≤1+exp x:=by linarith
  exact (log_le_log b0 hle).trans (j7 hx)
theorem jA {x y:ℝ} (hy:0≤y) (bt:log (1+y)≤x):
    y≤exp x:=by
  have b0:0< (1:ℝ)+y:=by linarith
  have c2:1+y≤exp x:=(log_le_iff_le_exp b0).1 bt
  linarith
theorem kA (x:ℝ):-log⁺ x⁻¹≤log x:=by
  linarith [posLog_sub_posLog_inv (x:=x),posLog_nonneg (x:=x)]
end Real
end
section
namespace Real
end Real
end
section
namespace Real
variable {α E:Type*} [SeminormedAddCommGroup E]
theorem jg (w:E):
    Real.log ‖w‖ ≤Real.log (1+ ‖w‖):=by
  by_cases h0: ‖w‖ =0
  · simp [h0]
  · have b0:0< ‖w‖ :=lt_of_le_of_ne (norm_nonneg w) (Ne.symm h0)
    exact Real.log_le_log b0 (by linarith [norm_nonneg w])
variable {F:Type*} [NormedAddCommGroup F]
theorem jk {z:F} {r:ℝ} (hz: ‖z‖ ≤r):
    0≤Real.log (r* ‖z‖⁻¹):=by
  by_cases b0:z=0
  · simp [b0]
  · have bt:0< ‖z‖ :=norm_pos_iff.2 b0
    have : (1:ℝ)≤r* ‖z‖⁻¹:=by
      have : (1:ℝ)≤r/ ‖z‖ :=(one_le_div bt).2 hz
      simpa [div_eq_mul_inv] using this
    exact Real.log_nonneg this
theorem iz {z:F} {R:ℝ} (c2:z≠0)
    (hz: ‖z‖ ≤R):
    Real.log 2≤Real.log ((2*R)* ‖z‖⁻¹):=by
  have b0:0< ‖z‖ :=norm_pos_iff.2 c2
  have dr: (1:ℝ)≤R/ ‖z‖ :=(one_le_div b0).2 hz
  have bt: (2:ℝ)≤ (2*R)* ‖z‖⁻¹:=by
    have : (2:ℝ)≤2* (R/ ‖z‖):=by nlinarith
    simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using this
  exact Real.log_le_log (by norm_num) bt
theorem iQ
    {f:α→E} {r:α→ℝ} {C ρ τ:ℝ} (hC:0≤C) (hr:∀x,1≤r x) (b0:ρ≤τ)
    (hbound:∀x, ‖f x‖ ≤Real.exp (C* (r x)^ρ)):∀x, ‖f x‖ ≤Real.exp (C* (r x)^τ):=by
  intro x
  refine (hbound x).trans (Real.exp_le_exp.2 ?_)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hr x) b0) hC
theorem jl
    {f:α→E} {r:α→ℝ} {C ρ τ:ℝ} (hC:0≤C) (hr:∀x,1≤r x) (bt:ρ≤τ)
    (c2:∀x,Real.log (1+ ‖f x‖)≤C* (r x)^ρ):∀x, ‖f x‖ ≤Real.exp (C* (r x)^τ):=by
  intro x
  have hpow: (r x)^ρ≤ (r x)^τ:=
    Real.rpow_le_rpow_of_exponent_le (hr x) bt
  have b0:Real.log (1+ ‖f x‖)≤C* (r x)^τ:=
    (c2 x).trans (mul_le_mul_of_nonneg_left hpow hC)
  exact Real.jA (norm_nonneg (f x)) b0
theorem dZ
    {f:α→E} {r:α→ℝ} {C τ:ℝ} (hC:0<C) (c2:0≤τ)
    (hr:∀x,1≤r x) (hbound:∀x, ‖f x‖ ≤Real.exp (C* (r x)^τ)):
    ∃C'>0,∀x,Real.log (1+ ‖f x‖)≤C'* (r x)^τ:=by
  refine ⟨C+Real.log 2,by
    have dr:0≤Real.log 2:=Real.log_nonneg (by norm_num)
    linarith, ?_⟩
  intro x
  have hX: (1:ℝ)≤ (r x)^τ:=Real.one_le_rpow (hr x) c2
  have hB:0≤C* (r x)^τ:=
    mul_nonneg hC.le (Real.rpow_nonneg (le_trans zero_le_one (hr x)) _)
  have bt:
      Real.log (1+ ‖f x‖)≤C* (r x)^τ+Real.log 2:=
    Real.iM (norm_nonneg _) hB (hbound x)
  have b0:0≤Real.log 2:=Real.log_nonneg (by norm_num)
  nlinarith [bt,hX,b0]
theorem iU
    {f:α→E} {r:α→ℝ} {τ:ℝ} {n:ℕ} (hr:∀x,1≤r x) (c2:τ< (n:ℝ))
    (hbound:∃C>0,∀x, ‖f x‖ ≤Real.exp (C* (r x)^τ)):
    ∃C>0,∀x, ‖f x‖ ≤Real.exp (C* (r x)^n):=by
  rcases hbound with ⟨C,b0,hC⟩
  have bt:
      ∀x, ‖f x‖ ≤Real.exp (C* (r x)^ (n:ℝ)):=
    iQ
      (f:=f) (r:=r) b0.le hr (le_of_lt c2) hC
  refine ⟨C,b0, ?_⟩
  intro x
  have hpow: (r x)^ (n:ℝ)=(r x)^n:=Real.rpow_natCast (r x) n
  simpa [hpow] using bt x
theorem iB {x r:ℝ} (hx:0≤x)
    (hr:r≤2*max x 1):1+r≤3* (1+x):=by
  have b0:max x 1≤1+x:=max_le_iff.2 ⟨by linarith,by linarith⟩
  nlinarith
theorem j6
    {A B x y τ:ℝ} (hA:0≤A) (hB:0≤B) (hx:0≤x) (hy:0≤y)
    (c2:0≤τ) (bt:x≤B*y):Real.exp (A*x^τ)≤Real.exp ((A*B^τ)*y^τ):=by
  refine Real.exp_le_exp.2 ?_
  have hpow:x^τ≤ (B*y)^τ:=Real.rpow_le_rpow hx bt c2
  have b0: (B*y)^τ=B^τ*y^τ:=by
    simpa using (Real.mul_rpow (x:=B) (y:=y) (z:=τ) hB hy)
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hpow.trans_eq b0) hA
theorem cw {ρ:ℝ} (c2:0≤ρ):
    ∃τ:ℝ,ρ<τ∧τ< (Nat.floor ρ+1:ℝ)∧0≤τ∧Nat.floor τ=Nat.floor ρ:=by
  set m:ℕ:=Nat.floor ρ
  set τ:ℝ:=(ρ+ (m+1:ℝ))/2
  have hm:ρ< (m+1:ℝ):=by simpa [m] using Nat.lt_floor_add_one (a:=ρ)
  have b0:ρ<τ:=by dsimp [τ];linarith
  have bt:τ< (m+1:ℝ):=by dsimp [τ];linarith
  have hτ_nonneg:0≤τ:=le_trans c2 (le_of_lt b0)
  have dP:Nat.floor τ=m:=by
    have e3: (m:ℝ)≤τ:=le_trans (Nat.floor_le c2) (le_of_lt b0)
    have dr:τ< (m:ℝ)+1:=by simpa [add_assoc,add_comm,add_left_comm] using bt
    exact (Nat.floor_eq_iff hτ_nonneg).2 ⟨e3,dr⟩
  exact ⟨τ,b0,by simpa [m] using bt,hτ_nonneg,by simpa [m] using dP⟩
open Metric Complex
theorem i4 {f:ℂ→ℂ} {C ρ R:ℝ}
    (hC:∀z:ℂ,log (1+ ‖f z‖)≤C* (1+ ‖z‖)^ρ) {z:ℂ}
    (hz:z∈sphere (0:ℂ) |R|):log ‖f z‖ ≤C* (1+ |R|)^ρ:=by
  have b0: ‖z‖ = |R| :=by
    simpa [mem_sphere,dist_zero_right] using hz
  simpa [b0] using le_trans (jg (f z)) (hC z)
end Real
end
section
open Filter Function MeromorphicOn Metric Real Set
namespace Function.locallyFinsuppWithin
theorem iK {f:ℂ→ℂ} {ρ C:ℝ} (hf:Differentiable ℂ f)
    (hC:∀z:ℂ,log (1+ ‖f z‖)≤C* (1+ ‖z‖)^ρ) {R:ℝ} (e3:0<R):
    logCounting (divisor f (Set.univ:Set ℂ)) R
      ≤C* (1+ |R|)^ρ+ |log ‖meromorphicTrailingCoeffAt f 0‖| :=by
  have hR:R≠0:=ne_of_gt e3
  have dP:=
    gU (f:=f) hf hR
  have c2:MeromorphicOn f (sphere (0:ℂ) |R|):=by
    intro z hz
    exact (hf.analyticAt z).meromorphicAt
  have dr:CircleIntegrable (fun z:ℂ=>log ‖f z‖) 0 R:=
    MeromorphicOn.circleIntegrable_log_norm c2
  have bt:∀z∈sphere (0:ℂ) |R|,
      log ‖f z‖ ≤C* (1+ |R|)^ρ:=by
    intro z hz
    exact i4 hC hz
  have b0:
      circleAverage (fun z:ℂ=>log ‖f z‖) 0 R≤C* (1+ |R|)^ρ:=
    circleAverage_mono_on_of_le_circle (c:=(0:ℂ)) (R:=R)
      (f:=fun z=>log ‖f z‖) dr bt
  calc
    logCounting (divisor f (Set.univ:Set ℂ)) R
        =circleAverage (fun z:ℂ=>log ‖f z‖) 0 R
            -log ‖meromorphicTrailingCoeffAt f 0‖ :=by
            simpa [top_eq_univ] using dP
    _≤circleAverage (fun z:ℂ=>log ‖f z‖) 0 R
          + |log ‖meromorphicTrailingCoeffAt f 0‖| :=by
          have :
              -log ‖meromorphicTrailingCoeffAt f 0‖
                ≤ |log ‖meromorphicTrailingCoeffAt f 0‖| :=
            neg_le_abs (log ‖meromorphicTrailingCoeffAt f 0‖)
          linarith
    _≤C* (1+ |R|)^ρ+ |log ‖meromorphicTrailingCoeffAt f 0‖| :=by
          nlinarith [b0]
variable {E:Type*} [NormedAddCommGroup E] [ProperSpace E]
theorem i1 {D:locallyFinsupp E ℤ} (dP:0≤D)
    {R:ℝ} (hR:1≤R):
    (log 2)*bc D R≤logCounting D (2*R):=by
  classical
  have er:0<R:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hR
  set r:ℝ:=2*R
  have hrpos:0<r:=by dsimp [r];nlinarith
  let Dr:=toClosedBall r D
  have bt:Set.Finite Dr.support:=Dr.finiteSupport (isCompact_closedBall (0:E) |r|)
  let F:Finset E:=bt.toFinset
  let SR:Finset E:=
    (finiteSupport (toClosedBall R D) (isCompact_closedBall (0:E) |R|)).toFinset
  let S:Finset E:=SR.filter fun z=>z≠ (0:E)
  have hv:S⊆F:=by
    intro z c2
    have dr:z∈SR:=(Finset.mem_filter.1 c2).1
    have es:z∈ (toClosedBall R D).support:=by
      exact (finiteSupport (toClosedBall R D) (isCompact_closedBall (0:E) |R|)).mem_toFinset.1
        dr
    have b0: ‖z‖ ≤R:=by
      have :=bH es
      simpa [abs_of_pos er] using this
    have h6: ‖z‖ ≤ |r| :=by
      have : ‖z‖ ≤r:=le_trans b0 (by dsimp [r];nlinarith)
      simpa [abs_of_pos hrpos] using this
    have hS:z∈D.support:=iZ es
    have :z∈Dr.support:=by
      simpa [Dr] using
        dE (D:=D) (r:=r) hS h6
    exact bt.mem_toFinset.2 this
  have h4:
      logCounting D r
        =(F.sum fun z=> (Dr z:ℝ)*log (r* ‖z‖⁻¹))+ (D 0:ℝ)*log r:=by
    have hE:Function.support (fun z=> (Dr z:ℝ)*log (r* ‖z‖⁻¹))⊆F:=by
      intro z hz
      have :Dr z≠0:=by
        by_contra h0
        simp [Function.mem_support,h0] at hz
      have :z∈Dr.support:=by simpa [Function.mem_support] using this
      exact bt.mem_toFinset.2 this
    simp [logCounting,Dr,r,
      finsum_eq_sum_of_support_subset (f:=fun z=> (Dr z:ℝ)*log (r* ‖z‖⁻¹)) (s:=F) hE]
  have hu:
      (log 2)* (S.sum fun z=> (D z:ℝ))
        ≤F.sum (fun z=> (Dr z:ℝ)*log (r* ‖z‖⁻¹)):=by
    have h5:∀z∈F,0≤ (Dr z:ℝ)*log (r* ‖z‖⁻¹):=by
      intro z e5
      have e6:z∈Dr.support:=bt.mem_toFinset.1 e5
      have hN:0≤Dr z:=by
        have hF:0≤D z:=dP z
        have e4:Dr z=D z:=
          bV (bH e6)
        simpa [e4] using hF
      have hH:0≤log (r* ‖z‖⁻¹):=by
        have hJ: ‖z‖ ≤r:=by
          have e3:=bH e6
          simpa [abs_of_pos hrpos] using e3
        exact jk hJ
      exact mul_nonneg (by exact_mod_cast hN) hH
    have hA:
        S.sum (fun z=> (Dr z:ℝ)*log (r* ‖z‖⁻¹))
          ≤F.sum (fun z=> (Dr z:ℝ)*log (r* ‖z‖⁻¹)):=
      Finset.sum_le_sum_of_subset_of_nonneg hv (by
        intro z e5 _;exact h5 z e5)
    have ho:∀z∈S,(log 2)* (D z:ℝ)≤ (Dr z:ℝ)*log (r* ‖z‖⁻¹):=by
      intro z c2
      have hQ:z≠ (0:E):=(Finset.mem_filter.1 c2).2
      have b0: ‖z‖ ≤R:=by
        have dr:z∈SR:=(Finset.mem_filter.1 c2).1
        have hB:z∈ (toClosedBall R D).support:=by
          exact (finiteSupport (toClosedBall R D) (isCompact_closedBall (0:E) |R|)).mem_toFinset.1
            dr
        have e3:=bH hB
        simpa [abs_of_pos er] using e3
      have ht:log 2≤log (r* ‖z‖⁻¹):=by
        simpa [r] using iz hQ b0
      have hl:0≤D z:=dP z
      have hh:z∈closedBall (0:E) |r| :=by
        have : ‖z‖ ≤r:=le_trans b0 (by dsimp [r];nlinarith)
        simpa [mem_closedBall,dist_zero_right,abs_of_pos hrpos] using this
      have e4:Dr z=D z:=by
        have hn: ‖z‖ ≤ |r| :=by
          simpa [mem_closedBall,dist_zero_right] using hh
        simpa [Dr] using bV (D:=D) (r:=r) (z:=z) hn
      have : (log 2)* (D z:ℝ)≤ (log (r* ‖z‖⁻¹))* (D z:ℝ):=
        mul_le_mul_of_nonneg_right ht (by exact_mod_cast hl)
      simpa [e4,mul_assoc,mul_left_comm,mul_comm] using this
    calc
      (log 2)* (S.sum fun z=> (D z:ℝ))
          =S.sum (fun z=> (log 2)* (D z:ℝ)):=by simp [Finset.mul_sum]
      _≤S.sum (fun z=> (Dr z:ℝ)*log (r* ‖z‖⁻¹)):=
        Finset.sum_le_sum fun z hz=>ho z hz
      _≤F.sum (fun z=> (Dr z:ℝ)*log (r* ‖z‖⁻¹)):=hA
  have h3:0≤ (D 0:ℝ)*log r:=by
    have hM:0≤D 0:=dP 0
    have hC:0≤log r:=log_nonneg (by nlinarith [hR])
    exact mul_nonneg (by exact_mod_cast hM) hC
  have : (log 2)* (S.sum fun z=> (D z:ℝ))≤logCounting D r:=by
    rw [h4]
    nlinarith [hu,h3]
  simpa [bc,r,S,SR] using this
theorem i8 {f:ℂ→ℂ} {ρ C:ℝ}
    (hf:Differentiable ℂ f)
    (hC:∀z:ℂ,log (1+ ‖f z‖)≤C* (1+ ‖z‖)^ρ) {R:ℝ} (hR:1≤R):
    bc (divisor f (Set.univ:Set ℂ)) R
      ≤ (C* (1+ |2*R|)^ρ+ |log ‖meromorphicTrailingCoeffAt f 0‖|)/log 2:=by
  have e3:0<R:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hR
  have b0:0<log 2:=log_pos (by norm_num : (1:ℝ)<2)
  have dr:
      (log 2)*bc (divisor f (Set.univ:Set ℂ)) R
        ≤logCounting (divisor f (Set.univ:Set ℂ)) (2*R):=
    i1
      (D:=divisor f (Set.univ:Set ℂ))
      (MeromorphicOn.AnalyticOnNhd.divisor_nonneg
        (hf.differentiableOn.analyticOnNhd isOpen_univ)) hR
  have dP:
      logCounting (divisor f (Set.univ:Set ℂ)) (2*R)
        ≤C* (1+ |2*R|)^ρ+ |log ‖meromorphicTrailingCoeffAt f 0‖| :=by
    have c2:0<2*R:=by nlinarith [e3]
    simpa using iK (f:=f) (ρ:=ρ) (C:=C) hf hC
      (R:=2*R) c2
  have hmul:
      (log 2)*bc (divisor f (Set.univ:Set ℂ)) R
        ≤C* (1+ |2*R|)^ρ+ |log ‖meromorphicTrailingCoeffAt f 0‖| :=
    dr.trans dP
  have bt:
      bc (divisor f (Set.univ:Set ℂ)) R*log 2
        ≤C* (1+ |2*R|)^ρ+ |log ‖meromorphicTrailingCoeffAt f 0‖| :=by
    simpa [mul_assoc,mul_left_comm,mul_comm] using hmul
  exact (le_div_iff₀ b0).2 bt
end Function.locallyFinsuppWithin
end
section
open Set
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem Differentiable.divisor_nonneg {f:ℂ→E} (hf:Differentiable ℂ f):
    0≤MeromorphicOn.divisor f (univ:Set ℂ):=
  MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hf.differentiableOn.analyticOnNhd isOpen_univ)
end
section
noncomputable section
open scoped BigOperators
open Filter
namespace Real
lemma kx {x:ℝ} (hx:1≤x):
    (2:ℝ)^ (⌊Real.logb 2 x⌋₊:ℝ)≤x:=by
  have c2:0<x:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hx
  have b0:0≤Real.logb 2 x:=
    Real.logb_nonneg (b:=(2:ℝ)) (by norm_num : (1:ℝ)<2) hx
  have bt: (⌊Real.logb 2 x⌋₊:ℝ)≤Real.logb 2 x:=by
    simpa using (Nat.floor_le b0)
  exact (Real.le_logb_iff_rpow_le (b:=(2:ℝ))
    (x:=(⌊Real.logb 2 x⌋₊:ℝ)) (y:=x)
    (by norm_num : (1:ℝ)<2) c2).1 bt
lemma jc {x:ℝ} (hx:1≤x):
    x< (2:ℝ)^ ((⌊Real.logb 2 x⌋₊:ℝ)+1):=by
  have bt:0<x:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hx
  have b0:Real.logb 2 x< (⌊Real.logb 2 x⌋₊:ℝ)+1:=by
    simpa using (Nat.lt_floor_add_one (Real.logb 2 x))
  exact (Real.logb_lt_iff_lt_rpow (b:=(2:ℝ)) (x:=x)
    (y:=(⌊Real.logb 2 x⌋₊:ℝ)+1)
    (by norm_num : (1:ℝ)<2) bt).1 b0
lemma jF {r0 x:ℝ} {k:ℕ} (b0:0<r0) (hx:r0≤x)
    (hk: ⌊Real.logb 2 (x/r0)⌋₊=k):
    r0* (2:ℝ)^ (k:ℝ)≤x:=by
  have bt:r0≠0:=ne_of_gt b0
  have dr: (1:ℝ)≤x/r0:=by
    have :r0/r0≤x/r0:=div_le_div_of_nonneg_right hx b0.le
    simpa [bt] using this
  have hle: (2:ℝ)^ (k:ℝ)≤x/r0:=by
    have :=Real.kx (x:=x/r0) dr
    simpa [hk] using this
  have :=mul_le_mul_of_nonneg_left hle b0.le
  have c2:r0* (x/r0)=x:=by
    field_simp [bt]
  simpa [mul_assoc,c2] using this
lemma jJ {r0 x:ℝ} {k:ℕ} (b0:0<r0) (hx:r0≤x)
    (hk: ⌊Real.logb 2 (x/r0)⌋₊=k):
    x≤r0* (2:ℝ)^ ((k:ℝ)+1):=by
  have bt:r0≠0:=ne_of_gt b0
  have dP: (1:ℝ)≤x/r0:=by
    have :r0/r0≤x/r0:=div_le_div_of_nonneg_right hx b0.le
    simpa [bt] using this
  have dr:x/r0< (2:ℝ)^ ((k:ℝ)+1):=by
    have :=Real.jc (x:=x/r0) dP
    simpa [hk] using this
  have :=mul_lt_mul_of_pos_left dr b0
  have c2:r0* (x/r0)=x:=by
    field_simp [bt]
  exact le_of_lt (by simpa [mul_assoc,c2] using this)
lemma kC (A:ℝ):
    ∃k0:ℕ,∀n≥k0,A≤ (2:ℝ)^n:=by
  have b0:Tendsto (fun n:ℕ=> (2:ℝ)^n) atTop atTop:=
    tendsto_pow_atTop_atTop_of_one_lt (r:=(2:ℝ)) (by norm_num : (1:ℝ)<2)
  exact eventually_atTop.1 ((tendsto_atTop.1 b0) A)
lemma i7
    {r0:ℝ} {k0 kk:ℕ} (b0:0<r0)
    (dP:∀n≥k0,(1/r0:ℝ)≤ (2:ℝ)^n) (e3:k0≤kk+1):
    (1:ℝ)≤r0* (2:ℝ)^ ((kk:ℝ)+1):=by
  have dr:r0≠0:=ne_of_gt b0
  have c2: (1/r0:ℝ)≤ (2:ℝ)^ (kk+1):=dP (kk+1) e3
  have bt: (1/r0:ℝ)≤ (2:ℝ)^ ((kk:ℝ)+1):=by
    have hcast: (2:ℝ)^ ((kk:ℝ)+1)=(2:ℝ)^ (kk+1):=by
      calc
        (2:ℝ)^ ((kk:ℝ)+1)=(2:ℝ)^ ((kk+1:ℕ):ℝ):=by
          simp [Nat.cast_add,Nat.cast_one]
        _=(2:ℝ)^ (kk+1):=by
          simpa using (Real.rpow_natCast (2:ℝ) (kk+1))
    simpa [hcast] using c2
  have : (r0* (1/r0):ℝ)≤r0* (2:ℝ)^ ((kk:ℝ)+1):=
    mul_le_mul_of_nonneg_left bt b0.le
  simpa [one_div,dr,mul_assoc] using this
lemma ik {r0 ρ:ℝ} (k:ℕ)
    (b0:0<r0) (er:0≤ρ):
    (1+ |2* (r0* (2:ℝ)^ ((k:ℝ)+1))|)^ρ
      ≤ (1+4*r0)^ρ* ((2:ℝ)^ρ)^k:=by
  let Rk:ℝ:=r0* (2:ℝ)^ ((k:ℝ)+1)
  have e4: |2*Rk| =4*r0* (2:ℝ)^ (k:ℝ):=by
    have dr:0≤ (2:ℝ)*Rk:=by
      have :0≤Rk:=by
        dsimp [Rk]
        exact mul_nonneg b0.le (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
      nlinarith
    have hmul: (2:ℝ)*Rk=4*r0* (2:ℝ)^ (k:ℝ):=by
      dsimp [Rk]
      calc
        (2:ℝ)* (r0* (2:ℝ)^ ((k:ℝ)+1))
            =(2*r0)* (2:ℝ)^ ((k:ℝ)+1):=by ring
        _=(2*r0)* ((2:ℝ)^ (k:ℝ)* (2:ℝ)^ (1:ℝ)):=by
              simp [Real.rpow_add,mul_assoc]
        _=(2*r0)* ((2:ℝ)^ (k:ℝ)*2):=by simp [Real.rpow_one]
        _=4*r0* (2:ℝ)^ (k:ℝ):=by ring
    calc
      |2*Rk| =2*Rk:=abs_of_nonneg dr
      _=4*r0* (2:ℝ)^ (k:ℝ):=hmul
  have e3:
      (1+ |2*Rk|)≤ (1+4*r0)* (2:ℝ)^ (k:ℝ):=by
    have h1: (1:ℝ)≤ (2:ℝ)^ (k:ℝ):=by
      have : (1:ℝ)≤ (2:ℝ)^ (k:ℕ):=by
        simpa using (one_le_pow₀ (by norm_num : (1:ℝ)≤ (2:ℝ)))
      simpa [Real.rpow_natCast] using this
    have e5:
        1+ |2*Rk| ≤ (2:ℝ)^ (k:ℝ)+ (4*r0)* (2:ℝ)^ (k:ℝ):=by
      rw [e4]
      simpa [add_assoc,add_left_comm,add_comm,mul_assoc,mul_left_comm,mul_comm] using
        (add_le_add_right h1 ((4*r0)* (2:ℝ)^ (k:ℝ)))
    have e6:
        (2:ℝ)^ (k:ℝ)+ (4*r0)* (2:ℝ)^ (k:ℝ)
          =(1+4*r0)* (2:ℝ)^ (k:ℝ):=by
      ring
    exact e5.trans (le_of_eq e6)
  have c2:0≤ (1+ |2*Rk|):=by linarith [abs_nonneg (2*Rk)]
  have :
      (1+ |2*Rk|)^ρ≤ ((1+4*r0)* (2:ℝ)^ (k:ℝ))^ρ:=
    Real.rpow_le_rpow c2 e3 er
  have dP:
      ((1+4*r0)* (2:ℝ)^ (k:ℝ))^ρ
        =(1+4*r0)^ρ* ((2:ℝ)^ (k:ℝ))^ρ:=by
    have h1:0≤ (1+4*r0):=by nlinarith [b0.le]
    have h2:0≤ (2:ℝ)^ (k:ℝ):=
      le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
    simpa using (Real.mul_rpow h1 h2 (z:=ρ))
  have hpow: ((2:ℝ)^ (k:ℝ))^ρ=((2:ℝ)^ρ)^k:=by
    have bt: (0:ℝ)≤2:=by norm_num
    calc
      ((2:ℝ)^ (k:ℝ))^ρ=(2:ℝ)^ ((k:ℝ)*ρ):=by
        simp [Real.rpow_mul]
      _=((2:ℝ)^ρ)^ (k:ℝ):=by
        simpa [mul_comm] using
          (Real.rpow_mul (x:=(2:ℝ)) (y:=ρ) (z:=(k:ℝ)) bt)
      _=((2:ℝ)^ρ)^k:=by
        simp [Real.rpow_natCast]
  calc
    (1+ |2* (r0* (2:ℝ)^ ((k:ℝ)+1))|)^ρ
        =(1+ |2*Rk|)^ρ:=by rfl
    _≤ ((1+4*r0)* (2:ℝ)^ (k:ℝ))^ρ:=this
    _=(1+4*r0)^ρ* ((2:ℝ)^ (k:ℝ))^ρ:=dP
    _=(1+4*r0)^ρ* ((2:ℝ)^ρ)^k:=by
      simpa [mul_assoc] using congrArg (fun t=> (1+4*r0)^ρ*t) hpow
lemma iW {α:Type*} [Fintype α] {a:α→ℝ}
    {R τ:ℝ} (hR:0<R) (dr:0<τ) (b0:∀x,0≤a x)
    (bt:∀x,R≤a x):
    (∑' x:α,(a x)⁻¹^τ)≤ (Fintype.card α:ℝ)* (R⁻¹^τ):=by
  have c2:
      (∑x:α,(a x)⁻¹^τ)≤∑_x:α,R⁻¹^τ:=by
    refine Finset.sum_le_sum ?_
    intro x _hx
    have hinv: (a x)⁻¹≤R⁻¹:=by
      simpa using (inv_anti₀ hR (bt x))
    exact Real.rpow_le_rpow (inv_nonneg.2 (b0 x)) hinv dr.le
  simpa [tsum_fintype,Finset.sum_const,nsmul_eq_mul,mul_comm] using c2
lemma ee (r0 τ:ℝ) (k:ℕ) (dP:0≤r0):
    (r0* (2:ℝ)^ (k:ℝ))⁻¹^τ=
      (r0⁻¹:ℝ)^τ* ((2:ℝ)^ (-τ))^k:=by
  have bt:0≤ (2:ℝ)^ (k:ℝ):=
    le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _)
  calc
    (r0* (2:ℝ)^ (k:ℝ))⁻¹^τ=
        (r0* (2:ℝ)^ (k:ℝ))^ (-τ):=by
      simpa using (Real.rpow_neg_eq_inv_rpow (r0* (2:ℝ)^ (k:ℝ)) τ).symm
    _=r0^ (-τ)* (((2:ℝ)^ (k:ℝ))^ (-τ)):=by
      simpa using (Real.mul_rpow dP bt (z:=-τ))
    _=(r0⁻¹:ℝ)^τ* ((2:ℝ)^ (-τ))^k:=by
      have c2:r0^ (-τ)=(r0⁻¹:ℝ)^τ:=by
        simp [Real.rpow_neg_eq_inv_rpow]
      have dr: ((2:ℝ)^ (k:ℝ))^ (-τ)=((2:ℝ)^ (-τ))^k:=by
        have b0: (0:ℝ)≤ (2:ℝ):=by norm_num
        calc
          ((2:ℝ)^ (k:ℝ))^ (-τ)=(2:ℝ)^ ((k:ℝ)* (-τ)):=by
            exact (Real.rpow_mul (x:=(2:ℝ)) (y:=(k:ℝ)) (z:=-τ)
              b0).symm
          _=(2:ℝ)^ ((-τ)* (k:ℝ)):=by ring_nf
          _=((2:ℝ)^ (-τ))^ (k:ℝ):=by
            exact Real.rpow_mul (x:=(2:ℝ)) (y:=-τ) (z:=(k:ℝ)) b0
          _=((2:ℝ)^ (-τ))^k:=by
            simp [Real.rpow_natCast]
      calc
        r0^ (-τ)* (((2:ℝ)^ (k:ℝ))^ (-τ))
            =(r0⁻¹:ℝ)^τ* (((2:ℝ)^ (k:ℝ))^ (-τ)):=by
              rw [c2]
        _=(r0⁻¹:ℝ)^τ* ((2:ℝ)^ (-τ))^k:=by
              rw [dr]
lemma jH (ρ τ:ℝ):
    (2:ℝ)^ (ρ-τ)=(2:ℝ)^ρ* (2:ℝ)^ (-τ):=by
  have b0: (0:ℝ)< (2:ℝ):=by norm_num
  calc
    (2:ℝ)^ (ρ-τ)=(2:ℝ)^ (ρ+ (-τ)):=by ring_nf
    _=(2:ℝ)^ρ* (2:ℝ)^ (-τ):=by
      simp [Real.rpow_add b0]
lemma jh (ρ τ:ℝ) (k:ℕ):
    ((2:ℝ)^ (ρ-τ))^k=
      ((2:ℝ)^ρ)^k* (((2:ℝ)^ (-τ))^k):=by
  simp [jH,mul_pow]
lemma k6 (C L M r0 ρ τ:ℝ) (k:ℕ) (bt:0≤r0):
    ((C/L)* (M* ((2:ℝ)^ρ)^k))*
        ((r0* (2:ℝ)^ (k:ℝ))⁻¹^τ)
      =(((C/L)*M)* (r0⁻¹:ℝ)^τ)* ((2:ℝ)^ (ρ-τ))^k:=by
  have b0:
      (r0* (2:ℝ)^ (k:ℝ))⁻¹^τ=
        (r0⁻¹:ℝ)^τ* (((2:ℝ)^ (-τ))^k):=
    ee r0 τ k bt
  rw [b0,jh]
  ac_rfl
lemma jQ (C L r0 τ:ℝ) (k:ℕ) (b0:0≤r0):
    (C/L)* ((r0* (2:ℝ)^ (k:ℝ))⁻¹^τ)
      ≤ (((C/L)+1)* (r0⁻¹:ℝ)^τ)* ((2:ℝ)^ (-τ))^k:=by
  rw [ee r0 τ k b0]
  have dr:C/L≤C/L+1:=by linarith
  have bt:0≤ (r0⁻¹:ℝ)^τ:=
    Real.rpow_nonneg (inv_nonneg.2 b0) _
  have hmul:
      (C/L)* ((r0⁻¹:ℝ)^τ)
        ≤ ((C/L)+1)* ((r0⁻¹:ℝ)^τ):=
    mul_le_mul_of_nonneg_right dr bt
  have c2:0≤ ((2:ℝ)^ (-τ))^k:=
    pow_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _)) _
  have :=mul_le_mul_of_nonneg_right hmul c2
  simpa [mul_assoc,mul_left_comm,mul_comm] using this
lemma j0 {C L M X T Ctrail r0 ρ τ:ℝ} {k:ℕ}
    (hL:0<L) (hC:0≤C) (b0:0≤r0)
    (hX:X≤M* ((2:ℝ)^ρ)^k)
    (hT:T≤ ((C*X+Ctrail)/L)* ((r0* (2:ℝ)^ (k:ℝ))⁻¹^τ)):
    T≤ (((C/L)*M)* (r0⁻¹:ℝ)^τ)* ((2:ℝ)^ (ρ-τ))^k
        + (((Ctrail/L)+1)* (r0⁻¹:ℝ)^τ)* ((2:ℝ)^ (-τ))^k:=by
  have hmul:C*X≤C* (M* ((2:ℝ)^ρ)^k):=
    mul_le_mul_of_nonneg_left hX hC
  have e4:C*X+Ctrail≤C* (M* ((2:ℝ)^ρ)^k)+Ctrail:=
    add_le_add hmul le_rfl
  have hdiv:
      (C*X+Ctrail)/L≤ (C* (M* ((2:ℝ)^ρ)^k)+Ctrail)/L:=
    div_le_div_of_nonneg_right e4 hL.le
  have c2:0≤ (2:ℝ)^ (k:ℝ):=
    le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (k:ℝ))
  have dr:0≤r0* (2:ℝ)^ (k:ℝ):=
    mul_nonneg b0 c2
  have bt:0≤ ((r0* (2:ℝ)^ (k:ℝ))⁻¹^τ):=
    Real.rpow_nonneg (inv_nonneg.2 dr) τ
  have e3:=
    mul_le_mul_of_nonneg_right hdiv bt
  have dP:
      ((C* (M* ((2:ℝ)^ρ)^k)+Ctrail)/L)*
          ((r0* (2:ℝ)^ (k:ℝ))⁻¹^τ)
        =
        ((C/L)* (M* ((2:ℝ)^ρ)^k))*
            ((r0* (2:ℝ)^ (k:ℝ))⁻¹^τ)
          + ((Ctrail/L)* ((r0* (2:ℝ)^ (k:ℝ))⁻¹^τ)):=by
    let Y:ℝ:=(r0* (2:ℝ)^ (k:ℝ))⁻¹^τ
    have :
        ((C* (M* ((2:ℝ)^ρ)^k)+Ctrail)/L)*Y
          =((C/L)* (M* ((2:ℝ)^ρ)^k))*Y
            + ((Ctrail/L)*Y):=by
      ring
    simpa [Y]
  have e5:
      T≤ ((C/L)* (M* ((2:ℝ)^ρ)^k))*
            ((r0* (2:ℝ)^ (k:ℝ))⁻¹^τ)
          + ((Ctrail/L)* ((r0* (2:ℝ)^ (k:ℝ))⁻¹^τ)):=
    hT.trans (e3.trans_eq dP)
  have hA:=le_of_eq (k6 C L M r0 ρ τ k b0)
  have hB:=jQ Ctrail L r0 τ k b0
  exact e5.trans (by
    simpa [mul_assoc,mul_left_comm,mul_comm] using add_le_add hA hB)
lemma jL (A B q b0:ℝ) (k k0:ℕ):
    A*q^ (k+k0)+B*b0^ (k+k0)
      =(A*q^k0)*q^k+ (B*b0^k0)*b0^k:=by
  rw [pow_add,pow_add]
  ac_rfl
end Real
end
end
section
noncomputable section
open Filter Topology Set Complex
open scoped BigOperators Topology
namespace Complex.ab
open scoped Real
noncomputable def aU (f:ℂ→ℂ) (R:ℝ):ℝ:=
  Function.locallyFinsuppWithin.bc (MeromorphicOn.divisor f (Set.univ:Set ℂ)) R
lemma iH {f:ℂ→ℂ} {ρ C:ℝ}
    (hf:Differentiable ℂ f)
    (hC:∀z:ℂ,Real.log (1+ ‖f z‖)≤C* (1+ ‖z‖)^ρ)
    {R:ℝ} (hR:1≤R):
    aU f R
      ≤ (C* (1+ |2*R|)^ρ+ |Real.log ‖meromorphicTrailingCoeffAt f 0‖|)/
          Real.log 2:=by
  simpa [aU] using
    (Function.locallyFinsuppWithin.i8
      (f:=f) (ρ:=ρ) (C:=C) hf hC hR)
lemma ie {f:ℂ→ℂ}
    (hf:Differentiable ℂ f) (hnot:∃z:ℂ,f z≠0):
    ∃r0:ℝ,0<r0∧
      ∀p:a0 f (Set.univ:Set ℂ),r0≤ ‖o p‖ :=by
  classical
  set U:Set ℂ:=(Set.univ:Set ℂ)
  set D:Function.locallyFinsuppWithin U ℤ:=MeromorphicOn.divisor f U
  have e5:0≤D:=by
    simpa [D,U] using (Differentiable.divisor_nonneg (f:=f) hf)
  have hzero:∀p:a0 f U,f (o p)=0:=by
    intro p
    set z:ℂ:=o p
    have h4:meromorphicOrderAt f z≠ ⊤ :=by
      have hh:AnalyticAt ℂ f z:=hf.analyticAt z
      have hQ:analyticOrderAt f z≠ ⊤ :=
        aF (f:=f) (hf:=hf) hnot (z:=z)
      intro dP
      have hm:meromorphicOrderAt f z=(analyticOrderAt f z).map (↑):=
        hh.meromorphicOrderAt_eq (𝕜:=ℂ)
      cases h:analyticOrderAt f z with
      | top=>
          exact hQ (by simp [h])
      | coe n=>
          have : (analyticOrderAt f z).map (↑)≠ (⊤ :WithTop ℤ):=by
            simp [h]
          exact this (by simpa [hm] using dP)
    have dr:MeromorphicOn f U:=by
      intro w hw;exact (hf.analyticAt w).meromorphicAt
    have hdiv:MeromorphicOn.divisor f U z=(meromorphicOrderAt f z).untop₀:=by
      simpa [U] using (MeromorphicOn.divisor_apply (f:=f) (U:=U) (z:=z) dr (by aesop))
    have hM:MeromorphicOn.divisor f U z≠0:=by
      have hB:z∈ (MeromorphicOn.divisor f U).support:=by
        simp [z]
      simpa [Function.mem_support] using hB
    have hA: (0:ℤ)< (meromorphicOrderAt f z).untop₀:=by
      have hC:0≤ (meromorphicOrderAt f z).untop₀:=by
        have :0≤MeromorphicOn.divisor f U z:=by
          simpa [D,U,z] using e5 z
        simpa [hdiv] using this
      have hE: (meromorphicOrderAt f z).untop₀≠0:=by
        simpa [hdiv] using hM
      exact lt_of_le_of_ne hC (by simpa [eq_comm] using hE)
    have hF: (0:WithTop ℤ)< meromorphicOrderAt f z:=by
      have : (0:WithTop ℤ)< ((meromorphicOrderAt f z).untop₀:WithTop ℤ):=
        WithTop.coe_lt_coe.2 hA
      simpa [WithTop.coe_untop₀_of_ne_top h4] using this
    have c2:Tendsto f (𝓝[≠] z) (𝓝 (0:ℂ)):=
      tendsto_zero_of_meromorphicOrderAt_pos (f:=f) (x:=z) hF
    have es:ContinuousAt f z:=(hf z).continuousAt
    have h6:Tendsto f (𝓝[≠] z) (𝓝 (f z)):=
      (es.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[≠] z≤𝓝 z))
    exact tendsto_nhds_unique h6 c2
  by_cases h0:f 0=0
  · have hJ:D 0≠0:=by
      have h3:MeromorphicAt f (0:ℂ):=(hf.analyticAt 0).meromorphicAt
      have er:meromorphicOrderAt f (0:ℂ)≠ ⊤ :=by
        have hH:analyticOrderAt f (0:ℂ)≠ ⊤ :=
          aF (f:=f) (hf:=hf) hnot (z:=0)
        intro dP
        have hm:meromorphicOrderAt f (0:ℂ)=(analyticOrderAt f (0:ℂ)).map (↑):=
          (hf.analyticAt 0).meromorphicOrderAt_eq (𝕜:=ℂ)
        cases h:analyticOrderAt f (0:ℂ) with
        | top=>exact absurd h hH
        | coe n=>
            have : (analyticOrderAt f (0:ℂ)).map (↑)≠ (⊤ :WithTop ℤ):=by
              simp [h]
            exact this (by simpa [hm] using dP)
      have c2:Tendsto f (𝓝[≠] (0:ℂ)) (𝓝 (0:ℂ)):=by
        have b0:ContinuousAt f (0:ℂ):=(hf 0).continuousAt
        have :Tendsto f (𝓝 (0:ℂ)) (𝓝 (0:ℂ)):=by simpa [h0] using b0.tendsto
        exact this.mono_left (nhdsWithin_le_nhds:𝓝[≠] (0:ℂ)≤𝓝 (0:ℂ))
      have hv: (0:WithTop ℤ)< meromorphicOrderAt f (0:ℂ):=
        (tendsto_zero_iff_meromorphicOrderAt_pos h3).1 c2
      have h5: (0:ℤ)< (meromorphicOrderAt f (0:ℂ)).untop₀:=by
        have : (0:WithTop ℤ)< ((meromorphicOrderAt f (0:ℂ)).untop₀:WithTop ℤ):=by
          simpa [WithTop.coe_untop₀_of_ne_top er] using hv
        simpa using (WithTop.coe_lt_coe.1 this)
      have ht:D 0=(meromorphicOrderAt f (0:ℂ)).untop₀:=by
        have dr:MeromorphicOn f U:=by
          intro w hw;exact (hf.analyticAt w).meromorphicAt
        simpa [D,U] using
          (MeromorphicOn.divisor_apply (f:=f) (U:=U) (z:=(0:ℂ))
            dr (by aesop))
      exact by
        have : (meromorphicOrderAt f (0:ℂ)).untop₀≠0:=ne_of_gt h5
        simpa [ht] using this
    have hu: (0:ℂ)∈D.support:=by
      simp [Function.mem_support,hJ]
    have ho:IsDiscrete D.support:=by
      simpa [D] using (D.discreteSupport)
    rcases Metric.exists_ball_inter_eq_singleton_of_mem_discrete ho hu with ⟨r0,bt,e4⟩
    refine ⟨r0,bt, ?_⟩
    intro p
    have hp:o p∈D.support:=by
      simp [D,dR (f:=f) (U:=U) p]
    have e6:o p∉Metric.ball (0:ℂ) r0:=by
      intro hn
      have :o p∈Metric.ball (0:ℂ) r0∩D.support:=⟨hn,hp⟩
      have :o p∈ ({(0:ℂ)}:Set ℂ):=by simp [e4] at this
      have :o p=0:=by simp [Set.mem_singleton_iff] at this
      exact (aN p) this
    have :r0≤ ‖o p‖ :=by
      have :¬ ‖o p‖ <r0:=by
        intro e3
        exact e6 (by simpa [Metric.mem_ball,dist_zero_right] using e3)
      exact le_of_not_gt this
    exact this
  · have b0:ContinuousAt f (0:ℂ):=(hf 0).continuousAt
    have hN:∀ᶠ z in 𝓝 (0:ℂ),f z≠0:=b0.eventually_ne h0
    rcases Metric.mem_nhds_iff.1 hN with ⟨r0,bt,e4⟩
    refine ⟨r0,bt, ?_⟩
    intro p
    have :¬ ‖o p‖ <r0:=by
      intro e3
      have hl:o p∈Metric.ball (0:ℂ) r0:=by
        simpa [Metric.mem_ball,dist_zero_right] using e3
      have :f (o p)≠0:=e4 hl
      exact this (hzero p)
    exact le_of_not_gt this
open scoped BigOperators
lemma iE
    {f:ℂ→ℂ} (hf:Differentiable ℂ f) {R:ℝ} (hR:0<R):
    (Nat.card {p:a0 f (Set.univ:Set ℂ)// ‖o p‖ ≤R}:ℝ)
      ≤aU f R:=by
  set U:Set ℂ:=(Set.univ:Set ℂ)
  set D:Function.locallyFinsuppWithin U ℤ:=MeromorphicOn.divisor f U
  have :
      Fintype {p:a0 f U// ‖o p‖ ≤R}:=by
    have :Finite {p:a0 f U// ‖o p‖ ≤R}:=by
      have :Metric.closedBall (0:ℂ) R⊆U:=by simp [U]
      simpa using (cx (f:=f) (U:=U) (B:=R) this)
    exact Fintype.ofFinite _
  have e3:0≤D:=by
    simpa [D,U] using (Differentiable.divisor_nonneg (f:=f) hf)
  let SR:Finset ℂ:=
    (Function.locallyFinsuppWithin.finiteSupport (Function.locallyFinsuppWithin.toClosedBall R D)
          (isCompact_closedBall (0:ℂ) |R|)).toFinset
  let S:Finset ℂ:=SR.filter fun z:ℂ=>z≠0
  let T:Type:=
    Σ z:S,Fin (Int.toNat (D z.1))
  let φ:
      {p:a0 f U// ‖o p‖ ≤R}→T:=fun p=>
    let z0:ℂ:=o p.1
    have dr:z0∈SR:=by
      have e6: ‖z0‖ ≤ |R| :=by
        have : ‖z0‖ ≤R:=p.2
        simpa [abs_of_pos hR] using this
      have b0:z0∈ (Function.locallyFinsuppWithin.toClosedBall R D).support:=by
        have dP:z0∈D.support:=by
          simp [z0,D]
        exact Function.locallyFinsuppWithin.dE
          dP e6
      exact (Set.Finite.mem_toFinset
        (Function.locallyFinsuppWithin.finiteSupport
          (Function.locallyFinsuppWithin.toClosedBall R D)
            (isCompact_closedBall (0:ℂ) |R|))).2 b0
    have es:z0≠0:=aN p.1
    have e5:z0∈S:=Finset.mem_filter.2 ⟨dr,es⟩
    ⟨⟨z0,e5⟩,by
        simpa [z0,o,D] using p.1.1.2⟩
  have h0:Function.Injective φ:=by
    intro p q hpq
    have hσ:=(Sigma.mk.inj_iff).1 hpq
    have hh: (φ p).1=(φ q).1:=hσ.1
    have hz:o p.1=o q.1:=by
      simpa [φ] using congrArg Subtype.val hh
    apply Subtype.ext
    apply Subtype.ext
    apply Sigma.ext
    · exact hz
    · simpa [φ] using hσ.2
  have e4:
      Fintype.card {p:a0 f U// ‖o p‖ ≤R}≤Fintype.card T:=
    Fintype.card_le_of_injective φ h0
  have er:
      (Fintype.card T:ℝ)=
        (S.sum fun z:ℂ=> (Int.toNat (D z):ℝ)):=by
    have h5:
        Fintype.card T=∑z:S,Int.toNat (D z.1):=by
      have h1:
          Fintype.card T=∑z:S,Fintype.card (Fin (Int.toNat (D z.1))):=by
        change Fintype.card (Sigma (fun z:S=>Fin (Int.toNat (D z.1))))
            =∑z:S,Fintype.card (Fin (Int.toNat (D z.1)))
        exact (Fintype.card_sigma (ι:=S) (α:=fun z:S=>Fin (Int.toNat (D z.1))))
      simpa using h1
    have hR:
        (Fintype.card T:ℝ)=∑z:S,(Int.toNat (D z.1):ℝ):=by
      exact_mod_cast h5
    have h6:
        (Fintype.card T:ℝ)=S.attach.sum (fun z:S=> (Int.toNat (D z.1):ℝ)):=by
      simpa [Finset.univ_eq_attach] using hR
    calc
      (Fintype.card T:ℝ)=S.attach.sum (fun z:S=> (Int.toNat (D z.1):ℝ)):=h6
      _=S.sum (fun z:ℂ=> (Int.toNat (D z):ℝ)):=by
            simpa using (Finset.sum_attach (s:=S) (f:=fun z:ℂ=> (Int.toNat (D z):ℝ)))
  have c2:∀z∈S,(Int.toNat (D z):ℝ)≤ (D z:ℝ):=by
    intro z hz
    have bt:0≤D z:=by simpa [D] using e3 z
    have h4: ((Int.toNat (D z):ℕ):ℤ)=D z:=by
      simpa using (Int.toNat_of_nonneg bt)
    have h3: (Int.toNat (D z):ℝ)=(D z:ℝ):=by
      exact_mod_cast h4
    exact le_of_eq h3
  calc
    (Nat.card {p:a0 f U// ‖o p‖ ≤R}:ℝ)
        =(Fintype.card {p:a0 f U// ‖o p‖ ≤R}:ℝ):=by
          simp [Nat.card_eq_fintype_card]
    _≤ (Fintype.card T:ℝ):=by exact_mod_cast e4
    _=S.sum (fun z:ℂ=> (Int.toNat (D z):ℝ)):=er
    _≤S.sum (fun z:ℂ=> (D z:ℝ)):=by
      refine Finset.sum_le_sum ?_
      intro z hz
      exact c2 z hz
    _=aU f R:=by
      rfl
lemma gR
    {f:ℂ→ℂ} (hf:Differentiable ℂ f)
    {s:Set (a0 f (Set.univ:Set ℂ))} [Fintype s]
    {R:ℝ} (hR:0<R) (hs:∀p:s, ‖o p.1‖ ≤R):
    (Fintype.card s:ℝ)≤aU f R:=by
  let b0:Type:=
    {p:a0 f (Set.univ:Set ℂ)// ‖o p‖ ≤R}
  have :Fintype b0:=by
    have :Finite b0:=by
      have :Metric.closedBall (0:ℂ) R⊆ (Set.univ:Set ℂ):=by simp
      simpa [b0] using
        (cx (f:=f) (U:=(Set.univ:Set ℂ))
          (B:=R) this)
    exact Fintype.ofFinite _
  have hinj:Function.Injective (fun p:s=> (⟨p.1,hs p⟩:b0)):=by
    intro p q hpq
    apply Subtype.ext
    exact congrArg (fun x:b0=>x.1) hpq
  have bt:Fintype.card s≤Fintype.card b0:=
    Fintype.card_le_of_injective _ hinj
  have c2: (Nat.card b0:ℝ)≤aU f R:=by
    simpa [b0] using iE (f:=f) hf hR
  calc
    (Fintype.card s:ℝ)≤ (Fintype.card b0:ℝ):=by exact_mod_cast bt
    _=(Nat.card b0:ℝ):=by simp [Nat.card_eq_fintype_card]
    _≤aU f R:=c2
lemma dS
    {f:ℂ→ℂ} {r0:ℝ}
    (b0:0<r0)
    (bt:∀p:a0 f (Set.univ:Set ℂ),r0≤ ‖o p‖)
    {k:ℕ} {p:a0 f (Set.univ:Set ℂ)}
    (hp: ⌊Real.logb 2 (‖o p‖ /r0)⌋₊=k):
    ‖o p‖ ≤r0* (2:ℝ)^ ((k:ℝ)+1):=by
  exact Real.jJ (r0:=r0) (x:= ‖o p‖)
    b0 (bt p) hp
lemma i5
    {f:ℂ→ℂ} {r0:ℝ}
    (b0:0<r0)
    (bt:∀p:a0 f (Set.univ:Set ℂ),r0≤ ‖o p‖)
    {k:ℕ} {p:a0 f (Set.univ:Set ℂ)}
    (hp: ⌊Real.logb 2 (‖o p‖ /r0)⌋₊=k):
    r0* (2:ℝ)^ (k:ℝ)≤ ‖o p‖ :=by
  exact Real.jF (r0:=r0) (x:= ‖o p‖)
    b0 (bt p) hp
lemma dG
    {f:ℂ→ℂ} {r0:ℝ}
    (b0:0<r0)
    (dr:∀p:a0 f (Set.univ:Set ℂ),r0≤ ‖o p‖)
    (k:ℕ):
    ({p:a0 f (Set.univ:Set ℂ) |
      ⌊Real.logb 2 (‖o p‖ /r0)⌋₊=k}:Set _).Finite:=by
  have c2:
      {p:a0 f (Set.univ:Set ℂ) |
        ⌊Real.logb 2 (‖o p‖ /r0)⌋₊=k}⊆
        {p:a0 f (Set.univ:Set ℂ) |
          ‖o p‖ ≤r0* (2:ℝ)^ ((k:ℝ)+1)}:=by
    intro p hp
    exact dS b0 dr hp
  have bt:
      ({p:a0 f (Set.univ:Set ℂ) |
        ‖o p‖ ≤r0* (2:ℝ)^ ((k:ℝ)+1)}:Set _).Finite:=by
    have :
        Metric.closedBall (0:ℂ) (r0* (2:ℝ)^ ((k:ℝ)+1))⊆
          (Set.univ:Set ℂ):=by
      simp
    simpa using
      (bb (f:=f) (U:=(Set.univ:Set ℂ))
        (B:=r0* (2:ℝ)^ ((k:ℝ)+1)) this)
  exact bt.subset c2
lemma gS
    {f:ℂ→ℂ} {ρ τ r0 b0:ℝ}
    (hv:0≤ρ) (ht:0<τ) (hf:Differentiable ℂ f)
    (h0:0<b0)
    (hn:∀z:ℂ,Real.log (1+ ‖f z‖)≤b0* (1+ ‖z‖)^ρ)
    (c2:0<r0)
    (dP:∀p:a0 f (Set.univ:Set ℂ),
      r0≤ ‖o p‖)
    (k:ℕ) (e4:1≤r0* (2:ℝ)^ ((k:ℝ)+1)):
    let bt:a0 f (Set.univ:Set ℂ)→ℕ:=
      fun p=> ⌊Real.logb 2 (‖o p‖ /r0)⌋₊
    let S:Set (a0 f (Set.univ:Set ℂ)):={p | bt p=k}
    let Ctrail:ℝ:= |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    let A:ℝ:=((b0/Real.log 2)* (1+4*r0)^ρ)* (r0⁻¹)^τ
    let B:ℝ:=((Ctrail/Real.log 2)+1)* (r0⁻¹)^τ
    let q:ℝ:=(2:ℝ)^ (ρ-τ)
    let e3:ℝ:=(2:ℝ)^ (-τ)
    (∑' p:S, ‖o p.1‖⁻¹^τ)≤A*q^k+B*e3^k:=by
  classical
  intro bt S Ctrail A B q e3
  let rk:ℝ:=r0* (2:ℝ)^ (k:ℝ)
  let Rk:ℝ:=r0* (2:ℝ)^ ((k:ℝ)+1)
  have e5:0<rk:=mul_pos c2 (Real.rpow_pos_of_pos (by norm_num) _)
  have hu:0≤rk:=le_of_lt e5
  have :Finite S:=by
    simpa [S,bt] using (dG
      (f:=f) c2 dP k).to_subtype
  have :Fintype S:=Fintype.ofFinite S
  have h5:∀p:S, ‖o p.1‖ ≤Rk:=by
    intro p
    have dr:bt p.1=k:=p.2
    simpa [Rk,bt] using
      dS (f:=f) c2 dP dr
  have h4:∀p:S,rk≤ ‖o p.1‖ :=by
    intro p
    have dr:bt p.1=k:=p.2
    simpa [rk,bt] using
      i5 (f:=f) c2 dP dr
  have hh:
      (∑' p:S, ‖o p.1‖⁻¹^τ)
        ≤ (Fintype.card S:ℝ)* (rk⁻¹^τ):=by
    exact Real.iW
      (a:=fun p:S=> ‖o p.1‖)
      e5 ht (fun _=>norm_nonneg _) h4
  have er:
      aU f Rk
        ≤ (b0* (1+ |2*Rk|)^ρ+Ctrail)/ (Real.log 2):=by
    simpa [Ctrail,Rk] using
      (iH (f:=f) (ρ:=ρ) (C:=b0) hf hn
        (R:=Rk) e4)
  have es:
      (Fintype.card S:ℝ)≤aU f Rk:=by
    have hl:0<Rk:=lt_of_lt_of_le (by norm_num) e4
    exact gR (f:=f) hf hl h5
  have ho:
      (∑' p:S, ‖o p.1‖⁻¹^τ)
        ≤ ((b0* (1+ |2*Rk|)^ρ+Ctrail)/ (Real.log 2))* (rk⁻¹^τ):=by
    have e6:
        (Fintype.card S:ℝ)≤
          (b0* (1+ |2*Rk|)^ρ+Ctrail)/ (Real.log 2):=
      le_trans es er
    exact le_trans hh<|
      mul_le_mul_of_nonneg_right e6 (Real.rpow_nonneg (inv_nonneg.2 hu) τ)
  have h3:
      (1+ |2*Rk|)^ρ≤ (1+4*r0)^ρ* ((2:ℝ)^ρ)^k:=by
    simpa [Rk] using
      Real.ik (r0:=r0) (ρ:=ρ) k c2 hv
  have h6:0<Real.log 2:=Real.log_pos (by norm_num : (1:ℝ)<2)
  simpa [A,B,q,e3,rk,Ctrail,mul_assoc,mul_left_comm,mul_comm] using
    Real.j0
      (C:=b0) (L:=Real.log 2) (M:=(1+4*r0)^ρ)
      (X:=(1+ |2*Rk|)^ρ)
      (T:=∑' p:S, ‖o p.1‖⁻¹^τ)
      (Ctrail:=Ctrail) (r0:=r0) (ρ:=ρ) (τ:=τ) (k:=k)
      h6 h0.le c2.le h3
      (by simpa [rk] using ho)
theorem cv {f:ℂ→ℂ} {ρ τ:ℝ}
    (e3:0≤ρ) (e4:ρ<τ) (hf:Differentiable ℂ f) (hnot:∃z:ℂ,f z≠0)
    (hn:∃C>0,∀z:ℂ,Real.log (1+ ‖f z‖)≤C* (1+ ‖z‖)^ρ):
    Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^τ):=by
  rcases hn with ⟨hv,h3,ht⟩
  have dr:0<τ:=lt_of_le_of_lt e3 e4
  rcases ie (f:=f) hf hnot with ⟨r0,bt,dP⟩
  have hF: (r0:ℝ)≠0:=ne_of_gt bt
  let c2:a0 f (Set.univ:Set ℂ)→ℕ:=
    fun p=> ⌊Real.logb 2 (‖o p‖ /r0)⌋₊
  let S:ℕ→Set (a0 f (Set.univ:Set ℂ)):=
    fun k=> {p | c2 p=k}
  have hS:∀p:a0 f (Set.univ:Set ℂ), ∃! k:ℕ,p∈S k:=by
    intro p
    refine ⟨c2 p, ?_, ?_⟩
    · simp [S]
    · intro k hk
      simpa [S] using hk.symm
  have ho:0≤fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^τ:=by
    intro p
    exact Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _
  have er:∀k:ℕ,Summable fun p:S k=> ‖o p.1‖⁻¹^τ:=by
    intro k
    have :Finite (S k):=by
      simpa [S,c2] using (dG
        (f:=f) bt dP k).to_subtype
    exact Summable.of_finite
  have e6:
      Summable fun k:ℕ=>∑' p:S k, ‖o p.1‖⁻¹^τ:=by
    let q:ℝ:=(2:ℝ)^ (ρ-τ)
    let b0:ℝ:=(2:ℝ)^ (-τ)
    have hh:0≤q:=le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _)
    have h6:q<1:=
      Real.rpow_lt_one_of_one_lt_of_neg (x:=(2:ℝ)) (by norm_num : (1:ℝ)<2)
        (sub_neg.2 e4)
    have h0:0≤b0:=le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _)
    have es:b0<1:=
      Real.rpow_lt_one_of_one_lt_of_neg (x:=(2:ℝ)) (by norm_num : (1:ℝ)<2)
        (by simpa using (neg_neg_of_pos dr))
    have hl:Summable (fun k:ℕ=>q^k):=
      summable_geometric_of_lt_one hh h6
    have h5:Summable (fun k:ℕ=>b0^k):=
      summable_geometric_of_lt_one h0 es
    let Ctrail:ℝ:= |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    let A:ℝ:=((hv/Real.log 2)* (1+4*r0)^ρ)* (r0⁻¹)^τ
    let B:ℝ:=((Ctrail/Real.log 2)+1)* (r0⁻¹)^τ
    rcases Real.kC (1/r0) with ⟨k0,hC⟩
    let A0:ℝ:=A*q^k0
    let B0:ℝ:=B*b0^k0
    have hu:Summable (fun k:ℕ=>A0*q^k+B0*b0^k):=
      (hl.mul_left A0).add (h5.mul_left B0)
    have e5:
        Summable fun k:ℕ=>∑' p:S (k+k0), ‖o p.1‖⁻¹^τ:=by
      refine hu.of_nonneg_of_le
        (fun k=>by
          have :∀p:S (k+k0),0≤ ‖o p.1‖⁻¹^τ:=by
            intro p;exact Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _
          exact tsum_nonneg this)
        (fun k=>by
          let kk:ℕ:=k+k0
          let Rk:ℝ:=r0* (2:ℝ)^ ((kk:ℝ)+1)
          have h4: (1:ℝ)≤Rk:=by
            have hE:k0≤kk+1:=by
              simp [kk,Nat.add_assoc,Nat.add_comm]
            simpa [Rk] using
              Real.i7 bt hC hE
          have hA:
              (∑' p:S kk, ‖o p.1‖⁻¹^τ)≤A*q^kk+B*b0^kk:=by
            simpa [S,c2,Ctrail,A,B,q,b0] using
              gS
                (f:=f) (ρ:=ρ) (τ:=τ) e3 dr hf h3 ht bt dP kk h4
          have :A*q^kk+B*b0^kk=A0*q^k+B0*b0^k:=by
            simpa [A0,B0,kk] using Real.jL A B q b0 k k0
          simpa [kk] using (hA.trans_eq this)
        )
    exact (summable_nat_add_iff k0).1 e5
  have hB:=
    (summable_partition (f:=fun p:a0 f (Set.univ:Set ℂ)=>
        ‖o p‖⁻¹^τ) ho (s:=S) hS)
  exact (hB.2 ⟨er,e6⟩)
theorem dF {f:ℂ→ℂ} {ρ:ℝ}
    (bt:0≤ρ) (hf:Differentiable ℂ f) (hnot:∃z:ℂ,f z≠0)
    (b0:∃C>0,∀z:ℂ,Real.log (1+ ‖f z‖)≤C* (1+ ‖z‖)^ρ):
    Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (Nat.floor ρ+1)):=by
  have c2:ρ< (Nat.floor ρ+1:ℝ):=by
    simpa [Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (a:=ρ))
  have hs:=
    cv (f:=f) (ρ:=ρ)
      (τ:=(Nat.floor ρ+1:ℝ)) bt c2 hf hnot b0
  exact hs.congr fun p=>by
    have hcast: ((Nat.floor ρ:ℝ)+1)=((Nat.floor ρ+1:ℕ):ℝ):=by
      norm_num
    rw [hcast,Real.rpow_natCast]
end Complex.ab
end
end
section
namespace Complex
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
theorem i0 {f:ℂ→F} {r C:ℝ} {z:ℂ}
    (hd:Differentiable ℂ f) (hrpos:0<r)
    (hz:z∈Metric.ball (0:ℂ) r) (bt:∀u:ℂ, ‖u‖ =r→ ‖f u‖ ≤C):
    ‖f z‖ ≤C:=by
  let U:Set ℂ:=Metric.ball (0:ℂ) r
  have c2:∀u∈frontier U, ‖f u‖ ≤C:=by
    intro u hu
    have hur: ‖u‖ =r:=by
      have b0:frontier (Metric.ball (0:ℂ) r)=Metric.sphere (0:ℂ) r:=by
        simpa using (frontier_ball (x:=(0:ℂ)) (r:=r) (ne_of_gt hrpos))
      have :u∈Metric.sphere (0:ℂ) r:=by simpa [U,b0] using hu
      simpa [Metric.mem_sphere,dist_zero_right] using this
    exact bt u hur
  exact norm_le_of_forall_mem_frontier_norm_le (f:=f) (U:=U) Metric.isBounded_ball
    hd.diffContOnCl c2 (subset_closure hz)
end Complex
end
section
namespace Complex
namespace a9
open Real MeasureTheory intervalIntegral
open scoped Topology ENNReal
private lemma jE {x:ℝ} (hx:0<x) (h5:x≤1):
    -Real.log x≤Real.sqrt (2/x):=by
  have hh:0≤x:=le_of_lt hx
  have ht:0≤-Real.log x:=by
    have :Real.log x≤0:=Real.log_nonpos hh h5
    linarith
  have b0:∀ {t:ℝ},0≤t→t^2/2≤Real.exp t:=by
    intro t ht
    let g:ℝ→ℝ:=fun u=>Real.exp u-u^2/2
    have dr:ContinuousOn g (Set.Ici (0:ℝ)):=by
      have :Continuous g:=by fun_prop
      simpa using this.continuousOn
    have dP:DifferentiableOn ℝ g (interior (Set.Ici (0:ℝ))):=by
      intro u hu
      have :DifferentiableAt ℝ g u:=by fun_prop
      exact this.differentiableWithinAt
    have bt:∀u∈interior (Set.Ici (0:ℝ)),0≤deriv g u:=by
      intro u hu
      have hl:0<u:=by simpa [interior_Ici] using hu
      have e4:deriv g u=Real.exp u-u:=by
        have es:HasDerivAt Real.exp (Real.exp u) u:=Real.hasDerivAt_exp u
        have e6:HasDerivAt (fun z:ℝ=>z^2) (2*u) u:=by
          simpa using! ((hasDerivAt_id u).pow 2)
        have c2:HasDerivAt (fun z:ℝ=>z^2/2) u u:=by
          simpa using (e6.div_const (2:ℝ))
        have hG:HasDerivAt g (Real.exp u-u) u:=by
          simpa [g] using! es.sub c2
        exact hG.deriv
      have er:u≤Real.exp u:=by
        have h1:u+1≤Real.exp u:=Real.add_one_le_exp u
        exact (le_trans (le_add_of_nonneg_right (by norm_num)) h1)
      have :0≤Real.exp u-u:=sub_nonneg.2 er
      simpa [e4] using this
    have e3:MonotoneOn g (Set.Ici (0:ℝ)):=
      monotoneOn_of_deriv_nonneg (D:=Set.Ici (0:ℝ)) (hD:=convex_Ici 0)
        dr dP bt
    have h6:g 0=1:=by simp [g]
    have hle:g 0≤g t:=e3 (by simp) (by simpa [Set.mem_Ici] using ht) ht
    have : (1:ℝ)≤Real.exp t-t^2/2:=by simpa [g,h6] using hle
    linarith
  have e5: (-Real.log x)^2/2≤Real.exp (-Real.log x):=b0 ht
  have h0:Real.exp (-Real.log x)=x⁻¹:=by simp [Real.exp_neg,Real.exp_log hx]
  have h4: (-Real.log x)^2≤2*Real.exp (-Real.log x):=by nlinarith [e5]
  have h3: (-Real.log x)^2≤2/x:=by simpa [h0,div_eq_mul_inv,mul_assoc] using h4
  have hy:0≤2/x:=div_nonneg (by norm_num) (le_of_lt hx)
  exact (Real.le_sqrt ht hy).2 h3
lemma j3 {t:ℝ}:
    Real.posLog (1/ |1-t|)≤Real.sqrt (2/ |1-t|):=by
  by_cases ht: |1-t| ≤1
  · by_cases h0: |1-t| =0
    · have :t=1:=by
        have :1-t=0:=by simpa [abs_eq_zero] using h0
        linarith
      subst this
      simp
    · have b0:0< |1-t| :=lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
      have hle:-Real.log |1-t| ≤Real.sqrt (2/ |1-t|):=
        jE (x:= |1-t|) b0 ht
      have e3:Real.log (1/ |1-t|)=-Real.log |1-t| :=by simp [Real.log_inv]
      have dr:0≤Real.log (1/ |1-t|):=by
        exact Real.log_nonneg ((one_le_div b0).2 ht)
      have bt:Real.posLog (1/ |1-t|)=Real.log (1/ |1-t|):=
        max_eq_right dr
      calc
        Real.posLog (1/ |1-t|)=Real.log (1/ |1-t|):=bt
        _=-Real.log |1-t| :=e3
        _≤Real.sqrt (2/ |1-t|):=hle
  · have c2:1< |1-t| :=lt_of_not_ge ht
    have dP:Real.log (1/ |1-t|)≤0:=by
      have b0:0< |1-t| :=lt_trans (by norm_num) c2
      have : (1/ |1-t| :ℝ)≤1:=(div_le_one b0).2 (le_of_lt c2)
      exact le_trans (Real.log_le_log (by positivity) this) (by simp)
    have bt:Real.posLog (1/ |1-t|)=0:=max_eq_left dP
    have e4:0≤Real.sqrt (2/ |1-t|):=by
      exact Real.sqrt_nonneg _
    rw [bt]
    exact e4
noncomputable def φ (t:ℝ):ℝ:=
  log⁺ (1/ |1-t|)
lemma eO:Measurable φ:=by
  unfold φ
  simpa [Real.posLog_def,Real.posLog] using
    (by fun_prop :Measurable fun t:ℝ=>max 0 (Real.log (1/ |1-t|)))
lemma jW {t:ℝ} (ht:t≤ (1/2:ℝ)):φ t≤Real.log 2:=by
  have c2:0≤ (1-t:ℝ):=by linarith
  have e4: (1/2:ℝ)≤ |1-t| :=by
    have : (1/2:ℝ)≤ (1-t:ℝ):=by linarith
    simpa [abs_of_nonneg c2] using this
  have dP: (1/ |1-t| :ℝ)≤2:=by
    have b0: (0:ℝ)< (1/2:ℝ):=by norm_num
    have :=one_div_le_one_div_of_le b0 e4
    simpa [one_div,div_eq_mul_inv] using this
  have dr:log⁺ (1/ |1-t|)≤log⁺ (2:ℝ):=
    Real.posLog_le_posLog (by positivity) dP
  have e3: (1:ℝ)≤ |(2:ℝ)| :=by
    simp
  have bt: (log⁺ (2:ℝ))=Real.log 2:=by
    simpa using (Real.posLog_eq_log e3)
  simpa [φ,bt] using dr
lemma jo {t:ℝ} (ht: (1:ℝ)≤ |1-t|):φ t=0:=by
  have dr:0< |1-t| :=lt_of_lt_of_le (by norm_num) ht
  have bt: (1/ |1-t| :ℝ)≤1:=(div_le_one dr).2 ht
  have c2: |(1/ |1-t| :ℝ)| ≤1:=by
    have b0:0≤ (1/ |1-t| :ℝ):=by positivity
    simpa [abs_of_nonneg b0] using bt
  have :log⁺ (1/ |1-t|)=0:=(Real.posLog_eq_zero_iff _).2 c2
  simpa [φ] using this
lemma f4 (t:ℝ):0≤φ t:=by
  simpa [φ] using (Real.posLog_nonneg (x:=(1/ |1-t|)))
lemma eU (t:ℝ):φ t≤Real.sqrt (2/ |1-t|):=by
  simpa [φ,Real.posLog] using
    j3 (t:=t)
lemma dH {A B:ℝ} (dr:A≤B) {g:ℝ→ℝ}
    (hg:∀t,0≤g t) (h:∀t∈Set.Icc A B,φ t≤g t):
    (fun t:ℝ=> ‖φ t‖)≤ᶠ[ae (volume.restrict (Set.uIoc A B))] fun t=> ‖g t‖ :=by
  refine
    MeasureTheory.ae_restrict_of_forall_mem (μ:=(volume:MeasureTheory.Measure ℝ))
    (s:=Set.uIoc A B)
      (by simpa using (measurableSet_uIoc:MeasurableSet (Set.uIoc A B))) ?_
  intro t ht
  have b0:t∈Set.Ioc A B:=by
    simpa [Set.uIoc_of_le dr] using ht
  have bt:t∈Set.Icc A B:=⟨le_of_lt b0.1,b0.2⟩
  have hle:φ t≤g t:=h t bt
  have c2:0≤φ t:=f4 t
  have dP:0≤g t:=hg t
  simpa [Real.norm_eq_abs,abs_of_nonneg c2,abs_of_nonneg dP] using hle
lemma ju {u a:ℂ} {r:ℝ}
    (hur: ‖u‖ =r) (ha:a≠0) (hr:r≠ ‖a‖):
    Real.log ‖(1:ℂ)-u/a‖ ≥-φ (r/ ‖a‖):=by
  have b0:0< ‖a‖ :=norm_pos_iff.2 ha
  have c2: ‖(1:ℂ)-u/a‖ = ‖a-u‖ / ‖a‖ :=by
    have : (1:ℂ)-u/a=(a-u)/a:=by
      field_simp [ha]
    calc
      ‖(1:ℂ)-u/a‖ = ‖(a-u)/a‖ :=by simp [this]
      _= ‖a-u‖ / ‖a‖ :=by simp
  have e4:|‖a‖ - ‖u‖| ≤ ‖a-u‖ :=by
    simpa using (abs_norm_sub_norm_le a u)
  have hdiv:|‖a‖ - ‖u‖| / ‖a‖ ≤ ‖a-u‖ / ‖a‖ :=
    div_le_div_of_nonneg_right e4 (le_of_lt b0)
  have e3: |1- (r/ ‖a‖)| =|‖a‖ - ‖u‖| / ‖a‖ :=by
    have hu: ‖u‖ =r:=hur
    have e5: (‖a‖ :ℝ)≠0:=b0.ne'
    have h1: (1:ℝ)- (r/ ‖a‖)=(‖a‖ -r)/ ‖a‖ :=by
      field_simp [e5]
    calc
      |1- (r/ ‖a‖)| = |(‖a‖ -r)/ ‖a‖| :=by simp [h1]
      _=|‖a‖ -r| / ‖a‖ :=by simp [abs_div,abs_of_pos b0]
      _=|‖a‖ - ‖u‖| / ‖a‖ :=by simp [hu]
  have dr: |1- (r/ ‖a‖)| ≤ ‖(1:ℂ)-u/a‖ :=by
    have : |1- (r/ ‖a‖)| ≤ ‖a-u‖ / ‖a‖ :=by
      rw [e3]
      exact hdiv
    rwa [c2]
  have e6:0< |1- (r/ ‖a‖)| :=by
    have : (1- (r/ ‖a‖):ℝ)≠0:=by
      intro h0
      have :r= ‖a‖ :=by
        have :r/ ‖a‖ =(1:ℝ):=by linarith
        simpa using (div_eq_iff b0.ne').1 this
      exact hr this
    have : |1- (r/ ‖a‖)| ≠0:=by
      simpa [abs_eq_zero] using this
    exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm this)
  have dP:
      Real.log |1- (r/ ‖a‖)| ≥-φ (r/ ‖a‖):=by
    have :=Real.kA (x:= |1- (r/ ‖a‖)|)
    simpa [φ,one_div,inv_inv,abs_sub_comm,sub_eq_add_neg] using this
  have bt:
      Real.log |1- (r/ ‖a‖)| ≤Real.log ‖(1:ℂ)-u/a‖ :=
    Real.log_le_log (by positivity) dr
  linarith [bt,dP]
noncomputable def K:ℝ:=
  ∫ (t:ℝ) in (1/4:ℝ)..(4:ℝ),Real.sqrt (2/ |1-t|)∂volume
lemma cV:0≤K:=by
  have hle: (1/4:ℝ)≤ (4:ℝ):=by norm_num
  have b0:∀t∈Set.Icc (1/4:ℝ) (4:ℝ),0≤Real.sqrt (2/ |1-t|):=by
    intro _t _ht
    exact Real.sqrt_nonneg _
  simpa [K] using (intervalIntegral.integral_nonneg
    (μ:=(volume:MeasureTheory.Measure ℝ)) hle b0)
noncomputable def Cφ:ℝ:=
  Real.log 2+4*K+1
lemma cX:0<Cφ:=by
  have b0:0<Real.log 2:=by
    simpa using Real.log_pos (by norm_num : (1:ℝ)<2)
  have hK:0≤K:=cV
  have :0<Real.log 2+4*K:=by nlinarith
  have :0<Real.log 2+4*K+1:=by linarith
  simpa [Cφ] using this
lemma dO:
    IntervalIntegrable
      (fun t:ℝ=>Real.sqrt (2/ |1-t|))
      volume (1/4:ℝ) (4:ℝ):=by
  let f:ℝ→ℝ:=fun u=>Real.sqrt (2/ |u|)
  have dP:IntervalIntegrable f volume (0:ℝ) (3:ℝ):=by
    have hpow:
        IntervalIntegrable (fun u:ℝ=>u^ (- (2⁻¹:ℝ))) volume (0:ℝ) (3:ℝ):=by
      simpa using
        (intervalIntegral.intervalIntegrable_rpow' (a:=(0:ℝ)) (b:=(3:ℝ))
          (r:=(- (2⁻¹:ℝ))) (by linarith : (-1:ℝ)< - (2⁻¹:ℝ)))
    have er:
        IntervalIntegrable (fun u:ℝ=>Real.sqrt 2*u^ (- (2⁻¹:ℝ))) volume (0:ℝ) (3:ℝ):=
      hpow.const_mul (Real.sqrt 2)
    have h4:
        Set.EqOn f (fun u:ℝ=>Real.sqrt 2*u^ (- (2⁻¹:ℝ))) (Set.uIoc (0:ℝ) (3:ℝ)):=by
      intro u hu
      have h5:u∈Set.Ioc (0:ℝ) (3:ℝ):=by
        simpa [Set.uIoc_of_le (show (0:ℝ)≤3 by norm_num)] using hu
      have h6:0<u:=h5.1
      have dr:0≤u:=le_of_lt h6
      have es: |u| =u:=abs_of_nonneg dr
      have :f u=Real.sqrt (2/u):=by simp [f,es]
      calc
        f u=Real.sqrt (2/u):=this
        _=Real.sqrt 2/Real.sqrt u:=by simp
        _=Real.sqrt 2* (Real.sqrt u)⁻¹:=by simp [div_eq_mul_inv]
        _=Real.sqrt 2* (u^ (2⁻¹:ℝ))⁻¹:=by simp [Real.sqrt_eq_rpow]
        _=Real.sqrt 2*u^ (- (2⁻¹:ℝ)):=by
              have h: (u^ (2⁻¹:ℝ))⁻¹=u^ (- (2⁻¹:ℝ)):=by
                simpa using (Real.rpow_neg dr (2⁻¹:ℝ)).symm
              simp [h]
    exact
      (IntervalIntegrable.congr (a:=(0:ℝ)) (b:=(3:ℝ))
          (μ:=(volume:MeasureTheory.Measure ℝ))
          (f:=fun u:ℝ=>Real.sqrt 2*u^ (- (2⁻¹:ℝ))) (g:=f) h4.symm)
        er
  have h3:IntervalIntegrable f volume (0:ℝ) (3/4:ℝ):=
    dP.mono_set (by
      intro u hu
      have b0:Set.uIcc (0:ℝ) (3/4:ℝ)⊆Set.uIcc (0:ℝ) (3:ℝ):=by
        refine Set.uIcc_subset_uIcc ?_ ?_
        · simp
        · have h0: (0:ℝ)≤ (3/4:ℝ):=by nlinarith
          have h1: (3/4:ℝ)≤ (3:ℝ):=by nlinarith
          exact (Set.mem_uIcc).2 (Or.inl ⟨h0,h1⟩)
      exact b0 hu)
  have e6:
      IntervalIntegrable (fun t:ℝ=>Real.sqrt (2/ |1-t|)) volume (1/4:ℝ) (1:ℝ):=by
    have c2:
        IntervalIntegrable (fun t:ℝ=>f (1-t)) volume (1:ℝ) ((1:ℝ)- (3/4:ℝ)):=by
      simpa using (h3.comp_sub_left (c:=(1:ℝ)))
    have bt:
        IntervalIntegrable (fun t:ℝ=>f (1-t)) volume ((1:ℝ)- (3/4:ℝ)) (1:ℝ):=
      c2.symm
    have b0: ((1:ℝ)- (3/4:ℝ))=(1/4:ℝ):=by norm_num
    have e5:IntervalIntegrable (fun t:ℝ=>f (1-t)) volume (1/4:ℝ) (1:ℝ):=by
      simpa [b0] using bt
    simpa [f] using e5
  have e4:
      IntervalIntegrable (fun t:ℝ=>Real.sqrt (2/ |1-t|)) volume (1:ℝ) (4:ℝ):=by
    have c2:
        IntervalIntegrable (fun t:ℝ=>f (t-1)) volume (1:ℝ) ((3:ℝ)+ (1:ℝ)):=by
      simpa using (dP.comp_sub_right (c:=(1:ℝ)))
    have b0: ((3:ℝ)+ (1:ℝ))=(4:ℝ):=by norm_num
    have bt:IntervalIntegrable (fun t:ℝ=>f (t-1)) volume (1:ℝ) (4:ℝ):=by
      simpa [b0] using c2
    have e3:
        Set.EqOn (fun t:ℝ=>f (t-1)) (fun t:ℝ=>Real.sqrt (2/ |1-t|))
          (Set.uIoc (1:ℝ) (4:ℝ)):=by
      intro t _ht
      simp [f,abs_sub_comm]
    exact
      (IntervalIntegrable.congr (a:=(1:ℝ)) (b:=(4:ℝ))
          (μ:=(volume:MeasureTheory.Measure ℝ))
          (f:=fun t:ℝ=>f (t-1)) (g:=fun t:ℝ=>Real.sqrt (2/ |1-t|)) e3)
        bt
  exact e6.trans e4
lemma dV {A t:ℝ} (hA:A≤ (1/4:ℝ))
    (ht:t∈Set.Icc A (2*A)):
    φ t≤Real.log 2:=by
  have b0:t≤ (1/2:ℝ):=by
    exact ht.2.trans (by nlinarith [hA])
  exact jW b0
lemma et {t:ℝ} (ht: (2:ℝ)≤t):φ t=0:=by
  have b0: (1:ℝ)≤ |1-t| :=by
    have : (1:ℝ)≤t-1:=by linarith
    have : (1:ℝ)≤ |t-1| :=by
      simpa [abs_of_nonneg (by linarith :0≤t-1)] using this
    simpa [abs_sub_comm] using this
  exact jo b0
lemma dL {A:ℝ} (dr:0≤A)
    (hA:A≤ (1/4:ℝ)):
    IntervalIntegrable φ volume A (2*A):=by
  have b0:A≤2*A:=by nlinarith
  have hconst:IntervalIntegrable (fun _:ℝ=> (Real.log 2:ℝ)) volume A (2*A):=
    intervalIntegrable_const
  have bt:
      AEStronglyMeasurable (fun t:ℝ=>φ t) (volume.restrict (Set.uIoc A (2*A))):=
    (eO.aestronglyMeasurable:_)
  have c2:
      (fun t:ℝ=> ‖φ t‖)≤ᶠ[ae (volume.restrict (Set.uIoc A (2*A)))]
        fun _=> ‖(Real.log 2:ℝ)‖ :=by
    refine dH (A:=A) (B:=2*A) b0
      (g:=fun _=> (Real.log 2:ℝ)) (hg:=fun _=> ?_) ?_
    · simpa using (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
    · intro t ht
      exact dV hA ht
  exact IntervalIntegrable.mono_fun hconst bt c2
lemma iO {A:ℝ} (hA: (2:ℝ)≤A):
    IntervalIntegrable φ volume A (2*A):=by
  have b0:A≤2*A:=by nlinarith
  have c2:Set.EqOn (fun t:ℝ=>φ t) (fun _=> (0:ℝ)) (Set.uIoc A (2*A)):=by
    intro t ht
    have bt:t∈Set.Ioc A (2*A):=by
      simpa [Set.uIoc_of_le b0] using ht
    exact et (le_trans hA (le_of_lt bt.1))
  have hz:IntervalIntegrable (fun _:ℝ=> (0:ℝ)) volume A (2*A):=
    intervalIntegrable_const
  exact (IntervalIntegrable.congr (a:=A) (b:=(2*A))
    (μ:=(volume:MeasureTheory.Measure ℝ))
    (f:=fun _=> (0:ℝ)) (g:=fun t=>φ t) (by
      intro t ht
      simpa using (c2 (x:=t) ht).symm)) hz
lemma dA {A:ℝ}
    (b0: (1/4:ℝ)≤A) (bt:A≤ (2:ℝ)):
    IntervalIntegrable (fun t:ℝ=>Real.sqrt (2/ |1-t|)) volume A (2*A):=by
  have c2:
      IntervalIntegrable (fun t:ℝ=>Real.sqrt (2/ |1-t|))
        (volume:MeasureTheory.Measure ℝ) (1/4:ℝ) (4:ℝ):=
    dO
  refine c2.mono_set ?_
  refine Set.uIcc_subset_uIcc ?_ ?_
  · exact (Set.mem_uIcc).2 (Or.inl ⟨b0,by nlinarith [bt]⟩)
  · exact (Set.mem_uIcc).2 (Or.inl ⟨by nlinarith [b0],by nlinarith [bt]⟩)
lemma dJ {A:ℝ}
    (b0: (1/4:ℝ)≤A) (bt:A≤ (2:ℝ)):
    IntervalIntegrable φ volume A (2*A):=by
  have c2:A≤2*A:=by nlinarith [b0]
  have dP:
      IntervalIntegrable (fun t:ℝ=>Real.sqrt (2/ |1-t|)) volume A (2*A):=
    dA b0 bt
  have dr:
      AEStronglyMeasurable (fun t:ℝ=>φ t) (volume.restrict (Set.uIoc A (2*A))):=
    (eO.aestronglyMeasurable:_)
  have e3:
      (fun t:ℝ=> ‖φ t‖)≤ᶠ[ae (volume.restrict (Set.uIoc A (2*A)))]
        fun t=> ‖Real.sqrt (2/ |1-t|)‖ :=by
    refine dH (A:=A) (B:=2*A) c2
      (g:=fun t=>Real.sqrt (2/ |1-t|)) (hg:=fun _=>Real.sqrt_nonneg _) ?_
    intro t _ht
    exact eU t
  exact IntervalIntegrable.mono_fun dP dr e3
lemma jd {A:ℝ} (hA:0≤A):
    IntervalIntegrable φ volume A (2*A):=by
  by_cases b0:A=0
  · subst b0
    simp
  cases le_total A (1/4:ℝ) with
  | inl hsmall=>
      exact dL hA hsmall
  | inr hge_quarter=>
      cases le_total (2:ℝ) A with
      | inl hbig=>
          exact iO hbig
      | inr hA_le_two=>
          exact dJ hge_quarter hA_le_two
lemma eg {a R:ℝ} (ha:0<a) (hR:0≤R):
    IntervalIntegrable (fun r:ℝ=>φ (r/a)) volume R (2*R):=by
  have b0:a≠0:=ne_of_gt ha
  have bt:0≤R/a:=by
    exact div_nonneg hR (le_of_lt ha)
  have dr:IntervalIntegrable φ volume (R/a) (2* (R/a)):=
    jd (A:=(R/a)) bt
  have :=(dr.comp_mul_right (c:=(a⁻¹:ℝ)))
  have c2:a* (R* (a⁻¹*2))=(2*R):=by
    field_simp [b0]
  simpa [div_eq_mul_inv,b0,c2,mul_assoc,mul_left_comm,mul_comm] using this
lemma lC:Real.log 2≤Cφ:=by
  dsimp [Cφ]
  have hK:0≤K:=cV
  linarith [hK]
lemma jX: (4*K+1:ℝ)≤Cφ:=by
  dsimp [Cφ]
  have b0:0≤Real.log 2:=Real.log_nonneg (by norm_num)
  linarith [b0]
lemma ja {A:ℝ} (b0:0≤A) (hA:A≤ (1/4:ℝ)):
    (∫ (t:ℝ) in A..(2*A),φ t∂volume)≤Cφ*A:=by
  have dr:A≤2*A:=by nlinarith
  have c2:IntervalIntegrable φ volume A (2*A):=
    dL b0 hA
  have hconst:IntervalIntegrable (fun _:ℝ=> (Real.log 2:ℝ)) volume A (2*A):=
    intervalIntegrable_const
  have bt:
      (∫ (t:ℝ) in A..(2*A),φ t∂volume)
        ≤∫ (t:ℝ) in A..(2*A),(Real.log 2:ℝ)∂volume:=by
    refine intervalIntegral.integral_mono_on (μ:=(volume:MeasureTheory.Measure ℝ))
      dr c2 hconst ?_
    intro t ht
    exact dV hA ht
  have e3:
      (∫ (t:ℝ) in A..(2*A),(Real.log 2:ℝ)∂volume)=A*Real.log 2:=by
    simp [intervalIntegral.integral_const,sub_eq_add_neg,add_assoc,two_mul]
  have dP:A*Real.log 2≤Cφ*A:=by
    have :=mul_le_mul_of_nonneg_left lC b0
    simpa [mul_assoc,mul_left_comm,mul_comm] using this
  exact le_trans (by simpa [e3] using bt) dP
lemma j9 {A:ℝ} (hA: (2:ℝ)≤A):
    (∫ (t:ℝ) in A..(2*A),φ t∂volume)≤Cφ*A:=by
  have bt:A≤2*A:=by nlinarith
  have c2:Set.EqOn (fun t:ℝ=>φ t) (fun _=> (0:ℝ)) (Set.uIcc A (2*A)):=by
    intro t ht
    have dr:t∈Set.Icc A (2*A):=by
      simpa [Set.uIcc_of_le bt] using ht
    exact et (le_trans hA dr.1)
  have hzero: (∫ (t:ℝ) in A..(2*A),φ t∂volume)=0:=by
    simpa using intervalIntegral.integral_congr (μ:=(volume:MeasureTheory.Measure ℝ)) c2
  have b0: (0:ℝ)≤Cφ*A:=mul_nonneg (le_of_lt cX) (by linarith)
  simpa [hzero] using b0
lemma gN {A:ℝ}
    (b0: (1/4:ℝ)≤A) (dr:A≤ (2:ℝ)):
    (∫ (t:ℝ) in A..(2*A),Real.sqrt (2/ |1-t|)∂volume)≤K:=by
  let s (t:ℝ):ℝ:=Real.sqrt (2/ |1-t|)
  have dP:A≤2*A:=by nlinarith [b0]
  have bt: (2*A:ℝ)≤4:=by nlinarith [dr]
  have c2:IntervalIntegrable s volume (1/4:ℝ) (4:ℝ):=by
    simpa [s] using dO
  have e3:
      (∫ (t:ℝ) in A..(2*A),s t∂volume)
        ≤∫ (t:ℝ) in (1/4:ℝ)..(4:ℝ),s t∂volume:=by
    refine intervalIntegral.integral_mono_interval (μ:=(volume:MeasureTheory.Measure ℝ))
      (c:=(1/4:ℝ)) (d:=(4:ℝ)) (a:=A) (b:=(2*A))
      b0 dP bt ?_ c2
    exact Filter.Eventually.of_forall (fun _t=>Real.sqrt_nonneg _)
  simpa [K,s] using e3
lemma ia {A:ℝ} (hA: (1/4:ℝ)≤A):
    K≤ (4*K+1)*A:=by
  have b0:1≤4*A:=by nlinarith [hA]
  have hK:0≤K:=cV
  nlinarith [hK,b0]
lemma j8 {A:ℝ}
    (b0: (1/4:ℝ)≤A) (bt:A≤ (2:ℝ)):
    (∫ (t:ℝ) in A..(2*A),φ t∂volume)≤Cφ*A:=by
  let s (t:ℝ):ℝ:=Real.sqrt (2/ |1-t|)
  have e3:A≤2*A:=by nlinarith [b0]
  have dP:IntervalIntegrable φ volume A (2*A):=
    dJ b0 bt
  have e5:IntervalIntegrable s volume A (2*A):=by
    simpa [s] using
      dA b0 bt
  have dr:
      (∫ (t:ℝ) in A..(2*A),φ t∂volume)
        ≤∫ (t:ℝ) in A..(2*A),s t∂volume:=by
    refine intervalIntegral.integral_mono_on
      (μ:=(volume:MeasureTheory.Measure ℝ)) e3 dP e5 ?_
    intro t _ht
    exact eU t
  have c2: (∫ (t:ℝ) in A..(2*A),s t∂volume)≤ (4*K+1)*A:=by
    have hK: (∫ (t:ℝ) in A..(2*A),s t∂volume)≤K:=by
      simpa [s] using gN b0 bt
    exact le_trans hK (ia b0)
  have e4: (4*K+1:ℝ)*A≤Cφ*A:=
    mul_le_mul_of_nonneg_right jX (by nlinarith [b0])
  exact le_trans dr (le_trans c2 e4)
lemma jG {A:ℝ} (hA:0≤A):
    (∫ (t:ℝ) in A..(2*A),φ t∂volume)≤Cφ*A:=by
  by_cases b0:A=0
  · subst b0
    simp [Cφ,φ,K]
  cases le_total A (1/4:ℝ) with
  | inl hsmall=>
      exact ja hA hsmall
  | inr hge_quarter=>
      cases le_total (2:ℝ) A with
      | inl hbig=>
          exact j9 hbig
      | inr hA_le_two=>
          exact j8 hge_quarter hA_le_two
open scoped BigOperators
lemma jS {R:ℝ} (hR:0<R):
    (volume:MeasureTheory.Measure ℝ) (Set.Ioc R (2*R))≠0:=by
  have b0: (0:ℝ)<2*R-R:=by nlinarith [hR]
  simp [Real.volume_Ioc,ENNReal.ofReal_eq_zero,not_le_of_gt b0]
lemma j2 (bad:Finset ℝ) {R:ℝ} (hR:0<R):
    (volume:MeasureTheory.Measure ℝ) (Set.Ioc R (2*R)\ (bad:Set ℝ))≠0:=by
  have b0: (volume:MeasureTheory.Measure ℝ) (bad:Set ℝ)=0:=by
    simpa using (bad.measure_zero (μ:=(volume:MeasureTheory.Measure ℝ)))
  have bt:
      (volume:MeasureTheory.Measure ℝ) (Set.Ioc R (2*R)\ (bad:Set ℝ))
        =(volume:MeasureTheory.Measure ℝ) (Set.Ioc R (2*R)):=by
    simpa [Set.sdiff_eq,Set.inter_assoc,Set.inter_left_comm,Set.inter_comm] using
      (MeasureTheory.measure_sdiff_null (s:=Set.Ioc R (2*R)) (t:=(bad:Set ℝ))
        b0)
  simpa [bt] using jS hR
lemma iv (bad:Finset ℝ) {R:ℝ} (hR:0<R):
    (volume.restrict (Set.Ioc R (2*R))) (Set.Ioc R (2*R)\ (bad:Set ℝ))≠0:=by
  have b0:Set.Ioc R (2*R)\ (bad:Set ℝ)⊆Set.Ioc R (2*R):=by
    intro r hr
    exact hr.1
  have bt:
      (Set.Ioc R (2*R)\ (bad:Set ℝ))∩Set.Ioc R (2*R)
        =(Set.Ioc R (2*R)\ (bad:Set ℝ)):=by
    exact Set.inter_eq_left.mpr b0
  simpa [MeasureTheory.Measure.restrict_apply,measurableSet_Ioc,bt] using
    j2 bad hR
lemma jO {a R:ℝ} (ha:0<a) (hR:0≤R):
    (∫ (r:ℝ) in R..(2*R),φ (r/a)∂volume)≤Cφ*R:=by
  have b0:a≠0:=ne_of_gt ha
  have dP:
      (∫ (r:ℝ) in R..(2*R),φ (r/a)∂volume)
        =a* (∫ (t:ℝ) in (R/a)..(2*R/a),φ t∂volume):=by
    simp [smul_eq_mul,mul_left_comm,mul_comm,div_eq_mul_inv,b0]
  rw [dP]
  have hA:0≤R/a:=by
    exact div_nonneg hR ha.le
  have hle: (∫ (t:ℝ) in (R/a)..(2* (R/a)),φ t∂volume)≤Cφ* (R/a):=
    jG (A:=R/a) hA
  have e3: (2*R/a)=2* (R/a):=by ring
  have dr:
      (∫ (t:ℝ) in (R/a)..(2*R/a),φ t∂volume)≤Cφ* (R/a):=by
    simpa [e3] using hle
  have bt:0≤a:=ha.le
  have :=mul_le_mul_of_nonneg_left dr bt
  have c2:a* (Cφ* (R/a))=Cφ*R:=by
    field_simp [b0]
  simpa [c2,mul_assoc,mul_left_comm,mul_comm] using this
lemma jj
    {ι:Type} (s:Finset ι) (w:ι→ℝ) (a:ι→ℝ)
    (ha:∀i∈s,0<a i) {R:ℝ} (hR:0≤R):
    IntervalIntegrable (∑i∈s,fun r:ℝ=>w i*φ (r/a i))
      volume R (2*R):=by
  refine IntervalIntegrable.sum (μ:=volume) (a:=R) (b:=2*R)
    (s:=s) (f:=fun i:ι=>fun r:ℝ=>w i*φ (r/a i)) ?_
  intro i hi
  have b0:IntervalIntegrable (fun r:ℝ=>φ (r/a i)) volume R (2*R):=
    eg (a:=a i) (R:=R) (ha i hi) hR
  simpa [mul_assoc] using b0.const_mul (w i)
lemma iY
    {ι:Type} (s:Finset ι) (w:ι→ℝ) (a:ι→ℝ)
    (hw:∀i∈s,0≤w i) (ha:∀i∈s,0<a i) {R:ℝ} (hR:0≤R):
    (∫r in R..(2*R),(∑i∈s,fun r:ℝ=>w i*φ (r/a i)) r∂volume)
      ≤Cφ* (∑i∈s,w i)*R:=by
  have hint:∀i∈s,IntervalIntegrable (fun r:ℝ=>w i*φ (r/a i))
      volume R (2*R):=by
    intro i hi
    have dr:IntervalIntegrable (fun r:ℝ=>φ (r/a i)) volume R (2*R):=
      eg (a:=a i) (R:=R) (ha i hi) hR
    simpa [mul_assoc] using dr.const_mul (w i)
  have b0:
      (∫r in R..(2*R),(∑i∈s,fun r:ℝ=>w i*φ (r/a i)) r∂volume)
        =∑i∈s,∫r in R..(2*R),(fun r:ℝ=>w i*φ (r/a i)) r
            ∂volume:=by
    simpa using
      (intervalIntegral.integral_finsetSum (μ:=volume) (a:=R) (b:=2*R)
        (s:=s) (f:=fun i:ι=>fun r:ℝ=>w i*φ (r/a i)) hint)
  rw [b0]
  have bt:
      (∑i∈s,∫r in R..(2*R),(fun r:ℝ=>w i*φ (r/a i)) r∂volume)
        ≤∑i∈s,w i* (Cφ*R):=by
    refine Finset.sum_le_sum ?_
    intro i hi
    have c2:
        (∫r in R..(2*R),φ (r/a i)∂volume)≤Cφ*R:=
      jO (a:=a i) (R:=R) (ha i hi) hR
    have :=mul_le_mul_of_nonneg_left c2 (hw i hi)
    simpa [mul_assoc,mul_left_comm,mul_comm] using this
  refine le_trans bt ?_
  have : (∑i∈s,w i* (Cφ*R))=Cφ* (∑i∈s,w i)*R:=by
    calc
      (∑i∈s,w i* (Cφ*R))=(∑i∈s,w i)* (Cφ*R):=by
        simp [Finset.sum_mul]
      _=Cφ* (∑i∈s,w i)*R:=by
        ac_rfl
  exact le_of_eq this
lemma gI
    {ι:Type} (s:Finset ι) (w:ι→ℝ) (a:ι→ℝ)
    (hw:∀i∈s,0≤w i) (ha:∀i∈s,0<a i)
    (bad:Finset ℝ) {R:ℝ} (hR:0<R):
    ∃r∈Set.Ioc R (2*R),r∉bad∧
      (∑i∈s,w i*φ (r/a i))≤Cφ* (∑i∈s,w i):=by
  by_contra h5
  have c2:
      ∀r∈Set.Ioc R (2*R),r∉bad→
        Cφ* (∑i∈s,w i)< (∑i∈s,w i*φ (r/a i)):=by
    intro r hr bt
    have :¬(∑i∈s,w i*φ (r/a i))≤Cφ* (∑i∈s,w i):=by
      intro hle
      exact h5 ⟨r,hr,bt,hle⟩
    exact lt_of_not_ge this
  let g:ℝ→ℝ:=∑i∈s,fun r:ℝ=>w i*φ (r/a i)
  have hg_int:IntervalIntegrable g volume R (2*R):=by
    simpa [g] using jj s w a ha hR.le
  have dP:
      IntervalIntegrable (fun _r:ℝ=>Cφ* (∑i∈s,w i)) volume R (2*R):=
    intervalIntegrable_const
  have e4:
      (volume.restrict (Set.Ioc R (2*R)))
        {r | Cφ* (∑i∈s,w i)<g r}≠0:=by
    have h4:Set.Ioc R (2*R)\ (bad:Set ℝ)⊆ {r | Cφ* (∑i∈s,w i)<g r}:=by
      intro r hr
      have b0:r∈Set.Ioc R (2*R):=hr.1
      have bt:r∉bad:=by simpa using hr.2
      simpa [g] using c2 r b0 bt
    have hle:
        (volume.restrict (Set.Ioc R (2*R))) (Set.Ioc R (2*R)\ (bad:Set ℝ))
          ≤ (volume.restrict (Set.Ioc R (2*R))) {r | Cφ* (∑i∈s,w i)<g r}:=
      MeasureTheory.measure_mono h4
    have h3:
        (volume.restrict (Set.Ioc R (2*R))) (Set.Ioc R (2*R)\ (bad:Set ℝ))≠0:=by
      exact iv bad hR
    intro hzero
    have : (volume.restrict (Set.Ioc R (2*R))) (Set.Ioc R (2*R)\ (bad:Set ℝ))=0:=
      le_antisymm (le_trans hle (le_of_eq hzero)) (by positivity)
    exact h3 this
  have er:
      (∫r in R..(2*R),(Cφ* (∑i∈s,w i))∂volume)
        <∫r in R..(2*R),g r∂volume:=by
    have hab:R≤2*R:=by nlinarith [hR.le]
    refine intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero (μ:=volume)
      (a:=R) (b:=2*R) (f:=fun _=> (Cφ* (∑i∈s,w i))) (g:=g)
      hab dP hg_int ?_ e4
    have h6:∀ᵐ r∂ (volume.restrict (Set.Ioc R (2*R))),r∈Set.Ioc R (2*R):=
      MeasureTheory.ae_restrict_mem (by simp)
    have es:
        ∀ᵐ r∂ (volume.restrict (Set.Ioc R (2*R))),r∉ (bad:Set ℝ):=by
      simpa using
        (bad.finite_toSet.countable.ae_notMem (μ:=(volume.restrict (Set.Ioc R (2*R)))))
    filter_upwards [h6,es] with r b0 e5
    have e3:r∉bad:=by simpa using e5
    exact le_of_lt (by simpa [g] using c2 r b0 e3)
  have dr:
      (∫r in R..(2*R),(Cφ* (∑i∈s,w i))∂volume)=Cφ* (∑i∈s,w i)*R:=by
    simp [intervalIntegral.integral_const,sub_eq_add_neg,mul_comm]
    ring
  have h0:
      (∫r in R..(2*R),g r∂volume)≤Cφ* (∑i∈s,w i)*R:=by
    simpa [g] using iY s w a hw ha hR.le
  have :¬(Cφ* (∑i∈s,w i)*R<Cφ* (∑i∈s,w i)*R):=lt_irrefl _
  have e6:Cφ* (∑i∈s,w i)*R<Cφ* (∑i∈s,w i)*R:=by
    have :=er
    simpa [dr] using (this.trans_le h0)
  exact this e6
end a9
end Complex
end
section
noncomputable section
namespace Complex.ab
open Complex Real
lemma iL
    {m:ℕ} {τ r:ℝ} {u a:ℂ}
    (hur: ‖u‖ =r)
    (e5: (m:ℝ)≤τ):
    max 1 (‖u/a‖ ^m)≤1+ (r/ ‖a‖)^τ:=by
  by_cases hx: ‖u/a‖ ≤1
  · have bt: ‖u/a‖ ^m≤1:=pow_le_one₀ (norm_nonneg (u/a)) hx
    have e6:0≤r:=by simpa [hur] using (norm_nonneg u)
    have dP:0≤r/ ‖a‖ :=div_nonneg e6 (norm_nonneg a)
    have dr:0≤ (r/ ‖a‖)^τ:=Real.rpow_nonneg dP τ
    have b0: (1:ℝ)≤1+ (r/ ‖a‖)^τ:=le_add_of_nonneg_right dr
    have e4: ‖u/a‖ ^m≤1+ (r/ ‖a‖)^τ:=bt.trans b0
    exact (max_le_iff).2 ⟨b0,e4⟩
  · have er:1< ‖u/a‖ :=lt_of_not_ge hx
    have hpow:
        (‖u/a‖ :ℝ)^ (m:ℝ)≤ (‖u/a‖ :ℝ)^τ:=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt er) e5
    have e3: ‖u/a‖ ^m≤ (‖u/a‖ :ℝ)^τ:=by
      simpa [Real.rpow_natCast] using hpow
    have c2:max 1 (‖u/a‖ ^m)≤1+ ‖u/a‖ ^m:=by
      refine max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
    have :max 1 (‖u/a‖ ^m)≤1+ (‖u/a‖ :ℝ)^τ:=
      c2.trans (by nlinarith [e3])
    simpa [norm_div,hur] using this
lemma j4
    {m:ℕ} {τ r:ℝ} {u a:ℂ}
    (hur: ‖u‖ =r) (ha:a≠0) (hr:r≠ ‖a‖)
    (e3: (m:ℝ)≤τ):
    ‖(a4 m (u/a))⁻¹‖
      ≤Real.exp (a9.φ (r/ ‖a‖)+ (m:ℝ)* (1+ (r/ ‖a‖)^τ)):=by
  have b0:
      Real.log ‖(1:ℂ)-u/a‖ ≥-a9.φ (r/ ‖a‖):=
    a9.ju (hur:=hur) (ha:=ha) (hr:=hr)
  have c2:=
    ip (m:=m) (z:=(u/a))
  have dr:
      Real.log ‖a4 m (u/a)‖
        ≥-a9.φ (r/ ‖a‖)- (m:ℝ)*max 1 (‖u/a‖ ^m):=by
    have e4:=
      iA m (u/a)
    linarith [c2,b0,e4]
  have dP:
      max 1 (‖u/a‖ ^m)≤1+ (r/ ‖a‖)^τ:=
    iL (m:=m) (τ:=τ) (r:=r) (u:=u) (a:=a) hur e3
  have bt:
      -Real.log ‖a4 m (u/a)‖
        ≤a9.φ (r/ ‖a‖)+ (m:ℝ)* (1+ (r/ ‖a‖)^τ):=by
    have :-Real.log ‖a4 m (u/a)‖
        ≤a9.φ (r/ ‖a‖)+ (m:ℝ)*max 1 (‖u/a‖ ^m):=by
      linarith [dr]
    have er:0≤ (m:ℝ):=by exact_mod_cast (Nat.zero_le m)
    exact this.trans (by nlinarith [mul_le_mul_of_nonneg_left dP er])
  have e5:0< ‖a4 m (u/a)‖ :=by
    have :a4 m (u/a)≠0:=by
      intro h0
      have :u/a=(1:ℂ):=(bY m (u/a)).1 h0
      have :u=a:=(div_eq_one_iff_eq ha).1 this
      have :r= ‖a‖ :=by simpa [this] using hur.symm
      exact (hr this).elim
    exact norm_pos_iff.2 this
  have e6:
      ‖(a4 m (u/a))⁻¹‖ =
        Real.exp (-Real.log ‖a4 m (u/a)‖):=by
    simp [norm_inv,Real.exp_neg,Real.exp_log e5]
  have :=Real.exp_le_exp.2 bt
  simpa [e6] using this
lemma iF
    {m:ℕ} {τ r:ℝ} {u a:ℂ}
    (hur: ‖u‖ =r) (ha:a≠0)
    (hz: ‖u/a‖ ≤ (1/2:ℝ)) (dr:τ≤ (m+1:ℝ)):
    ‖(a4 m (u/a))⁻¹‖ ≤Real.exp ((2:ℝ)* (r/ ‖a‖)^τ):=by
  by_cases hu:u=0
  · subst hu
    have h4:r=0:=by simpa [hur] using (norm_zero: ‖(0:ℂ)‖ =0)
    subst h4
    have h0:0≤ ((0:ℝ)/ ‖a‖)^τ:=by
      exact Real.rpow_nonneg (by positivity : (0:ℝ)≤0/ ‖a‖) τ
    have e6:0≤ (2:ℝ)* ((0:ℝ)/ ‖a‖)^τ:=mul_nonneg (by norm_num) h0
    have e4: (1:ℝ)≤Real.exp ((2:ℝ)* ((0:ℝ)/ ‖a‖)^τ):=
      (Real.one_le_exp_iff).2 e6
    simpa using e4
  have dP:=
    ib (m:=m) (z:=(u/a)) hz
  have bt:-Real.log ‖a4 m (u/a)‖ ≤ (2:ℝ)* (r/ ‖a‖)^τ:=by
    have h1:-Real.log ‖a4 m (u/a)‖ ≤ (2:ℝ)* ‖u/a‖ ^ (m+1):=by
      linarith [dP]
    set x:ℝ:= ‖u/a‖
    have h5:x≤1:=le_trans (by simpa [x] using hz) (by norm_num)
    have e3:0<x:=by
      simpa [x] using (norm_pos_iff.2 (div_ne_zero hu ha))
    have c2:τ≤ ((m+1:ℕ):ℝ):=by
      simpa [Nat.cast_add,Nat.cast_one] using dr
    have b0:x^ ((m+1:ℕ):ℝ)≤x^τ:=
      Real.rpow_le_rpow_of_exponent_ge e3 h5 c2
    have hpow:x^ (m+1)≤x^τ:=by
      simpa [←Real.rpow_natCast] using b0
    have er: (2:ℝ)*x^ (m+1)≤ (2:ℝ)*x^τ:=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    have h2: (2:ℝ)* ‖u/a‖ ^ (m+1)≤ (2:ℝ)* (‖u/a‖ :ℝ)^τ:=by
      simpa [x] using er
    have h3: (‖u‖ / ‖a‖)^τ=(r/ ‖a‖)^τ:=by
      simp [hur]
    exact (h1.trans h2).trans_eq (by simp [h3])
  have e5:0< ‖a4 m (u/a)‖ :=by
    have :a4 m (u/a)≠0:=by
      intro h0
      have :u/a=(1:ℂ):=(bY m (u/a)).1 h0
      have :u=a:=(div_eq_one_iff_eq ha).1 this
      have : (‖u/a‖ :ℝ)=1:=by simpa [this] using (by simp [ha])
      linarith [hz,this]
    exact norm_pos_iff.2 this
  have es:
      ‖(a4 m (u/a))⁻¹‖ =
        Real.exp (-Real.log ‖a4 m (u/a)‖):=by
    simp [norm_inv,Real.exp_neg,Real.exp_log e5]
  have :=Real.exp_le_exp.2 bt
  simpa [es] using this
end Complex.ab
end
end
section
noncomputable section
namespace Complex.ab
open scoped BigOperators
open Filter Finset Real Topology
section CartanFiniteSum
variable {α:Type*}
private lemma b9 [DecidableEq α] (s:Finset α) (u:α→ℝ):
    Summable (fun a=>if a∈s then u a else 0):=
  summable_of_ne_finset_zero (s:=s) fun a ha=>by simp [ha]
private lemma cL [DecidableEq α] (s:Finset α) (u:α→ℝ):
    (∑' a,if a∈s then u a else 0)=∑a∈s,u a:=by
  classical
  simpa [Finset.sum_ite] using
    (hasSum_sum_of_ne_finset_zero (s:=s) (f:=fun a=>if a∈s then u a else 0)
      fun a ha=>by simp [ha]).tsum_eq
private lemma l9 (u₁ u₂ u₃ u₄:α→ℝ)
    (h₁:Summable u₁) (h₂:Summable u₂) (h₃:Summable u₃) (b0:Summable u₄):
    tsum (fun a=> ((u₁ a+u₂ a)+u₃ a)+u₄ a)
      =tsum u₁+tsum u₂+tsum u₃+tsum u₄:=by
  calc
    tsum (fun a=> ((u₁ a+u₂ a)+u₃ a)+u₄ a)
        =tsum (fun a=> (u₁ a+u₂ a)+ (u₃ a+u₄ a)):=by
          simp [add_comm,add_left_comm]
    _=tsum (fun a=>u₁ a+u₂ a)+tsum (fun a=>u₃ a+u₄ a):=
        Summable.tsum_add (h₁.add h₂) (h₃.add b0)
    _=tsum u₁+tsum u₂+tsum u₃+tsum u₄:=by
        rw [Summable.tsum_add h₁ h₂,Summable.tsum_add h₃ b0]
        ring
end CartanFiniteSum
noncomputable def ba (m:ℕ) (τ b0:ℝ):ℝ:=
  ((a9.Cφ+ (2:ℝ)*m)* (4:ℝ)^τ+3)* (b0+1)
lemma jf {m:ℕ} {τ b0:ℝ} (dP:0≤b0):
    0≤ba m τ b0:=by
  have hS:0≤b0+1:=by linarith
  have hA:0≤ (a9.Cφ+ (2:ℝ)*m)* (4:ℝ)^τ+3:=by
    have c2:0≤a9.Cφ:=le_of_lt a9.cX
    have dr:0≤ (m:ℝ):=by exact_mod_cast (Nat.zero_le m)
    have bt:0≤ (4:ℝ)^τ:=by positivity
    nlinarith [c2,dr,bt]
  simpa [ba] using mul_nonneg hA hS
lemma bF
    {f:ℂ→ℂ} {r τ:ℝ} (hr:0≤r)
    (p:a0 f (Set.univ:Set ℂ)):
    (r/ ‖o p‖)^τ=
      (r^τ)* ((‖o p‖⁻¹:ℝ)^τ):=by
  have hp:0≤ (‖o p‖⁻¹:ℝ):=by positivity
  simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using
    (Real.mul_rpow (x:=r) (y:=(‖o p‖⁻¹:ℝ)) (z:=τ) hr hp)
lemma ij
    {f:ℂ→ℂ} {r τ:ℝ} (hr:0≤r):
    (∑' p:a0 f (Set.univ:Set ℂ),
        (r/ ‖o p‖)^τ)
      =(r^τ)*∑' p:a0 f (Set.univ:Set ℂ),
          ‖o p‖⁻¹^τ:=by
  calc
    (∑' p:a0 f (Set.univ:Set ℂ),
        (r/ ‖o p‖)^τ)
        =∑' p:a0 f (Set.univ:Set ℂ),
            (r^τ)* (‖o p‖⁻¹:ℝ)^τ:=by
            refine tsum_congr ?_
            intro p
            exact bF (f:=f) (τ:=τ) hr p
    _=(r^τ)*∑' p:a0 f (Set.univ:Set ℂ),
          ‖o p‖⁻¹^τ:=by
        simp [tsum_mul_left]
lemma iu
    {f:ℂ→ℂ} {r τ:ℝ} (hr:0≤r) (hτ_nonneg:0≤τ):
    (∑' p:a0 f (Set.univ:Set ℂ),
        (2:ℝ)* (r/ ‖o p‖)^τ)
      ≤ (2:ℝ)* ((∑' p:a0 f (Set.univ:Set ℂ),
          ‖o p‖⁻¹^τ)+1)* (1+r)^τ:=by
  set b0:ℝ:=
    ∑' p:a0 f (Set.univ:Set ℂ), ‖o p‖⁻¹^τ
  have bt:
      (∑' p:a0 f (Set.univ:Set ℂ),
          (2:ℝ)* (r/ ‖o p‖)^τ)
        =(2:ℝ)* (r^τ)*b0:=by
    calc
      (∑' p:a0 f (Set.univ:Set ℂ),
          (2:ℝ)* (r/ ‖o p‖)^τ)
          =(2:ℝ)*∑' p:a0 f (Set.univ:Set ℂ),
              (r/ ‖o p‖)^τ:=by
              simp [tsum_mul_left]
      _=(2:ℝ)* ((r^τ)*b0):=by
              rw [ij (f:=f) (τ:=τ) hr]
      _=(2:ℝ)* (r^τ)*b0:=by ring
  have dr:0≤b0:=
    tsum_nonneg (fun _=>Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _)
  have c2:r^τ≤ (1+r)^τ:=
    Real.rpow_le_rpow (by positivity) (by linarith) hτ_nonneg
  have hS:b0≤b0+1:=by linarith
  have hle: (r^τ)*b0≤ (1+r)^τ* (b0+1):=
    mul_le_mul c2 hS (by linarith) (by positivity)
  rw [bt]
  have : (2:ℝ)* (r^τ)*b0≤ (2:ℝ)* (b0+1)* (1+r)^τ:=by
    nlinarith [hle]
  simpa [b0,mul_assoc,mul_left_comm,mul_comm] using this
lemma iV
    {f:ℂ→ℂ} {r τ:ℝ} (small:Finset (a0 f (Set.univ:Set ℂ)))
    (hr:0≤r) (hτ_nonneg:0≤τ)
    (hsumτ:
      Summable (fun p:a0 f (Set.univ:Set ℂ)=>
        ‖o p‖⁻¹^τ)):
    (∑p∈small,(r/ ‖o p‖)^τ)
      ≤ ((∑' p:a0 f (Set.univ:Set ℂ),
          ‖o p‖⁻¹^τ)+1)* (1+r)^τ:=by
  set b0:ℝ:=
    ∑' p:a0 f (Set.univ:Set ℂ), ‖o p‖⁻¹^τ
  have bt:
      (∑p∈small,(‖o p‖⁻¹:ℝ)^τ)≤b0:=by
    have dP:∀p:a0 f (Set.univ:Set ℂ),
        0≤ (‖o p‖⁻¹:ℝ)^τ:=by
      intro p
      positivity
    simpa [b0] using
      (Summable.sum_le_tsum (s:=small)
        (f:=fun p:a0 f (Set.univ:Set ℂ)=>
          (‖o p‖⁻¹:ℝ)^τ)
        (fun p _=>dP p) hsumτ)
  have c2:
      ∑p∈small,(r/ ‖o p‖)^τ=
        (r^τ)*∑p∈small,(‖o p‖⁻¹:ℝ)^τ:=by
    simp [bF (f:=f) (τ:=τ) hr,Finset.mul_sum]
  have dr:r^τ≤ (1+r)^τ:=
    Real.rpow_le_rpow (by positivity) (by linarith) hτ_nonneg
  have hS: (∑p∈small,(‖o p‖⁻¹:ℝ)^τ)≤b0+1:=by
    linarith [bt]
  have hle:
      (r^τ)* (∑p∈small,(‖o p‖⁻¹:ℝ)^τ)
        ≤ (1+r)^τ* (b0+1):=
    mul_le_mul dr hS (by positivity) (by positivity)
  simpa [b0,c2,mul_assoc,mul_left_comm,mul_comm] using hle
lemma jb {x₁ b0 bt c2 A B C:ℝ}
    (h₁:x₁≤A) (h₂:b0≤B) (h₃:bt≤B) (dr:c2≤C):
    x₁+b0+bt+c2≤A+2*B+C:=by
  nlinarith
lemma jv
    {b0 x0 xm xt Cφ m q Y T:ℝ}
    (c2:b0≤Cφ*q*Y*T)
    (h0:x0≤ m*q*Y*T)
    (hm:xm≤ m*q*Y*T)
    (ht:xt≤ (2:ℝ)*Y*T):
    b0+x0+xm+xt≤ (Cφ+ (2:ℝ)*m)*q*Y*T+ (2:ℝ)*Y*T:=by
  have h:=
    jb c2 h0 hm ht
  have bt:
      Cφ* (q* (Y*T))+2* (m* (q* (Y*T)))+2* (Y*T)
        =(Cφ+ (2:ℝ)*m)* (q* (Y*T))+ (2:ℝ)* (Y*T):=by
    ring
  simpa [mul_assoc,bt] using h
lemma jw (A Y T:ℝ):
    A*Y*T+ (2:ℝ)*Y*T=((A+2)*Y)*T:=by
  ring
lemma js {A S T:ℝ} (hS:0≤S+1) (hT:0≤T):
    ((A+2)* (S+1))*T≤ ((A+3)* (S+1))*T:=by
  have h: (A+2)* (S+1)≤ (A+3)* (S+1):=by
    nlinarith
  exact mul_le_mul_of_nonneg_right h hT
lemma ku
    {f:ℂ→ℂ} {m:ℕ} {τ r:ℝ} (hr:0≤r)
    (small:Finset (a0 f (Set.univ:Set ℂ))):
    letI:DecidableEq (a0 f (Set.univ:Set ℂ)):=Classical.decEq _
    let ap:a0 f (Set.univ:Set ℂ)→ℝ:=fun p=> ‖o p‖
    let b:a0 f (Set.univ:Set ℂ)→ℝ:=
      fun p=>
        if p∈small then
          a9.φ (r/ap p)+ (m:ℝ)* (1+ (r/ap p)^τ)
        else
          (2:ℝ)* (r/ap p)^τ
    ∀p,0≤b p:=by
  classical
  dsimp
  intro p
  let ap:a0 f (Set.univ:Set ℂ)→ℝ:=fun q=> ‖o q‖
  have b0:ap p= ‖o p‖ :=rfl
  by_cases hp:p∈small
  · have dr:0≤a9.φ (r/ap p):=a9.f4 (t:=r/ap p)
    have c2:0≤ (m:ℝ):=by exact_mod_cast (Nat.zero_le m)
    have h1:0≤ (1+ (r/ap p)^τ):=by positivity
    have :0≤a9.φ (r/ap p)+ (m:ℝ)* (1+ (r/ap p)^τ):=by
      nlinarith [dr,c2,h1]
    simpa [b0,hp,ap] using this
  · have bt:0≤r/ap p:=div_nonneg hr (by positivity)
    have hpow:0≤ (r/ap p)^τ:=Real.rpow_nonneg bt τ
    have :0≤ (2:ℝ)* (r/ap p)^τ:=mul_nonneg (by norm_num) hpow
    simpa [b0,hp,ap] using this
lemma jD
    {f:ℂ→ℂ} {m:ℕ} {τ r:ℝ} (hr:0≤r)
    (small:Finset (a0 f (Set.univ:Set ℂ)))
    (hsumτ:
      Summable (fun p:a0 f (Set.univ:Set ℂ)=>
        ‖o p‖⁻¹^τ)):
    letI:DecidableEq (a0 f (Set.univ:Set ℂ)):=Classical.decEq _
    let ap:a0 f (Set.univ:Set ℂ)→ℝ:=fun p=> ‖o p‖
    let b:a0 f (Set.univ:Set ℂ)→ℝ:=
      fun p=>
        if p∈small then
          a9.φ (r/ap p)+ (m:ℝ)* (1+ (r/ap p)^τ)
        else
          (2:ℝ)* (r/ap p)^τ
    Summable b:=by
  classical
  dsimp
  let ap:a0 f (Set.univ:Set ℂ)→ℝ:=fun q=> ‖o q‖
  let b:a0 f (Set.univ:Set ℂ)→ℝ:=
    fun p=>
      if p∈small then
        a9.φ (r/ap p)+ (m:ℝ)* (1+ (r/ap p)^τ)
      else
        (2:ℝ)* (r/ap p)^τ
  have hb:Summable b:=by
    let b0:a0 f (Set.univ:Set ℂ)→ℝ:=
      fun p=>
        if p∈small then
          a9.φ (r/ap p)+ (m:ℝ)* (1+ (r/ap p)^τ)
        else 0
    let b₂:a0 f (Set.univ:Set ℂ)→ℝ:=
      fun p=>if p∈small then 0 else (2:ℝ)* (r/ap p)^τ
    have bt:b=fun p=>b0 p+b₂ p:=by
      funext p
      by_cases hp:p∈small<;>simp [b,b0,b₂,hp]
    have c2:Summable b0:=by
      simpa [b0] using
        b9 small
          (fun p=>a9.φ (r/ap p)+ (m:ℝ)* (1+ (r/ap p)^τ))
    have dr:Summable b₂:=by
      have hconst:
          Summable (fun p=>
            (2:ℝ)* (r^τ)* (‖o p‖⁻¹^τ)):=
        hsumτ.mul_left ((2:ℝ)* (r^τ))
      refine Summable.of_nonneg_of_le
        (fun p=>by
          by_cases hp:p∈small
          · simp [b₂,hp]
          · have :0≤ (2:ℝ)* (r/ap p)^τ:=by positivity
            simpa [b₂,hp] using this)
        (fun p=> ?_) hconst
      by_cases hp:p∈small
      · have :0≤ (2:ℝ)* (r^τ)* (‖o p‖⁻¹^τ):=by positivity
        simpa [b₂,hp] using this
      · have dP: (r/ap p)^τ=(r^τ)* (‖o p‖⁻¹^τ):=by
          simpa [ap] using bF (f:=f) (τ:=τ) hr p
        simp [b₂,hp,dP,mul_assoc,mul_left_comm,mul_comm]
    simpa [bt] using c2.add dr
  refine hb.congr ?_
  intro p
  by_cases hp:p∈small<;>simp [b,ap,hp]
lemma kE
    {f:ℂ→ℂ} {τ R:ℝ} (hRpos:0<R) (hτ_nonneg:0≤τ)
    (small:Finset (a0 f (Set.univ:Set ℂ)))
    (e3:∀p∈small, ‖o p‖ ≤4*R)
    (hsumτ:
      Summable
        (fun p:a0 f (Set.univ:Set ℂ)=>
          ‖o p‖⁻¹^τ)):
    (small.card:ℝ)
      ≤ (4*R)^τ
          * ((∑' p:a0 f (Set.univ:Set ℂ),
                ‖o p‖⁻¹^τ)+1):=by
  classical
  set b0:ℝ:=
    ∑' p:a0 f (Set.univ:Set ℂ), ‖o p‖⁻¹^τ
  have dP: (∑p∈small, ‖o p‖⁻¹^τ)≤b0:=by
    have h0:
        ∀p:a0 f (Set.univ:Set ℂ),
          0≤ ‖o p‖⁻¹^τ:=by
      intro p
      exact Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _
    simpa [b0] using
      (Summable.sum_le_tsum (s:=small)
        (f:=fun p:a0 f (Set.univ:Set ℂ)=>
          ‖o p‖⁻¹^τ)
        (fun p _=>h0 p) hsumτ)
  have bt:
      (small.card:ℝ)≤∑p∈small,(4*R)^τ* ‖o p‖⁻¹^τ:=by
    have dr: (small.card:ℝ)=∑p∈small,(1:ℝ):=by simp
    rw [dr]
    refine Finset.sum_le_sum (fun p hp=> ?_)
    have er: ‖o p‖ ≤4*R:=e3 p hp
    have es:0< ‖o p‖ :=
      norm_pos_iff.2 (aN p)
    have e5: (1:ℝ)≤ (4*R)/ ‖o p‖ :=by
      exact (le_div_iff₀ es).2 (by simpa [mul_one] using er)
    have : (1:ℝ)≤ ((4*R)/ ‖o p‖)^τ:=
      Real.one_le_rpow e5 hτ_nonneg
    have hdiv:
        ((4*R)/ ‖o p‖)^τ=
          (4*R)^τ* (‖o p‖)⁻¹^τ:=by
      have h4:0≤ (4*R:ℝ):=by nlinarith [le_of_lt hRpos]
      have ha:0≤ (‖o p‖ :ℝ)⁻¹:=by positivity
      simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using
        (Real.mul_rpow (x:=(4*R:ℝ))
          (y:=(‖o p‖ :ℝ)⁻¹) (z:=τ) h4 ha)
    have : (1:ℝ)≤ (4*R)^τ* ‖o p‖⁻¹^τ:=by
      simpa [hdiv] using this
    exact this
  have e6:
      (small.card:ℝ)≤ (4*R)^τ* (∑p∈small, ‖o p‖⁻¹^τ):=by
    simpa [Finset.mul_sum] using bt
  have c2: (small.card:ℝ)≤ (4*R)^τ*b0:=by
    exact e6.trans (mul_le_mul_of_nonneg_left dP (by positivity))
  have e4: (4*R)^τ*b0≤ (4*R)^τ* (b0+1):=by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have : (small.card:ℝ)≤ (4*R)^τ* (b0+1):=c2.trans e4
  simpa [b0,add_comm,add_left_comm,add_assoc,mul_assoc] using this
lemma kp
    {τ R r:ℝ} (hRpos:0<R) (hrpos:0<r) (hR_le_r:R≤r) (hτ_nonneg:0≤τ):
    (4*R)^τ≤ (4:ℝ)^τ* (1+r)^τ:=by
  have b0:R≤1+r:=by linarith [hR_le_r,le_of_lt hrpos]
  have bt:0≤ (4*R:ℝ):=by nlinarith [le_of_lt hRpos]
  have : (4*R)^τ≤ (4* (1+r))^τ:=by
    refine Real.rpow_le_rpow bt ?_ hτ_nonneg
    nlinarith [b0]
  have hmul: (4* (1+r))^τ=(4:ℝ)^τ* (1+r)^τ:=by
    have h4:0≤ (4:ℝ):=by norm_num
    have h1:0≤ (1+r:ℝ):=by positivity
    simpa [mul_assoc] using
      (Real.mul_rpow (x:=(4:ℝ)) (y:=(1+r:ℝ)) (z:=τ) h4 h1)
  simpa [hmul] using this
open scoped Classical in
theorem kt
    {f:ℂ→ℂ} {m:ℕ} {τ R r:ℝ}
    (hRpos:0<R)
    (hrpos:0<r)
    (hR_le_r:R≤r)
    (hτ_nonneg:0≤τ)
    (smallSet:Set (a0 f (Set.univ:Set ℂ)))
    (hsmall_fin:smallSet.Finite)
    (hsmallSet:
      smallSet={p:a0 f (Set.univ:Set ℂ) | ‖o p‖ ≤4*R})
    (hsumτ:
      Summable (fun p:a0 f (Set.univ:Set ℂ)=> ‖o p‖⁻¹^τ))
    (hr_phi:
      let small:Finset (a0 f (Set.univ:Set ℂ)):=hsmall_fin.toFinset
      let a:a0 f (Set.univ:Set ℂ)→ℝ:=fun p=> ‖o p‖
      (∑p∈small,a9.φ (r/a p))≤a9.Cφ* (small.card:ℝ)):
    let small:Finset (a0 f (Set.univ:Set ℂ)):=hsmall_fin.toFinset
    letI:DecidableEq (a0 f (Set.univ:Set ℂ)):=Classical.decEq _
    let ap:a0 f (Set.univ:Set ℂ)→ℝ:=fun p=> ‖o p‖
    let b:a0 f (Set.univ:Set ℂ)→ℝ:=
      fun p=>
        if p∈small then
          a9.φ (r/ap p)+ (m:ℝ)* (1+ (r/ap p)^τ)
        else
          (2:ℝ)* (r/ap p)^τ
    let c2:ℝ:=∑' p:a0 f (Set.univ:Set ℂ), ‖o p‖⁻¹^τ
    let e3:ℝ:=ba m τ c2
    ∀s:Finset (a0 f (Set.univ:Set ℂ)),
      (∑p∈s,b p)≤e3* (1+r)^τ:=by
  classical
  intro small ap b c2 e3 s
  have hr:0≤r:=le_of_lt hrpos
  have h3:0≤c2:=
    tsum_nonneg (fun _=>Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _)
  have hv:∀p,p∈small↔p∈smallSet:=by
    intro p
    simp [small,hsmall_fin.mem_toFinset]
  have hN:
      (∑p∈small,a9.φ (r/ap p))≤a9.Cφ* (small.card:ℝ):=by
    simpa [small,ap] using hr_phi
  have hB:∀p,0≤b p:=by
    simpa [ap,b] using (ku (f:=f) (m:=m) (τ:=τ) (r:=r) hr small)
  have h4:Summable b:=by
    simpa [ap,b] using
      (jD (f:=f) (m:=m) (τ:=τ) (r:=r) hr small hsumτ)
  have ho:∀p∈small, ‖o p‖ ≤4*R:=by
    intro p hp
    have :p∈smallSet:=(hv p).1 hp
    simpa [hsmallSet] using this
  have hM: (small.card:ℝ)≤ (4*R)^τ* (c2+1):=by
    simpa [c2,mul_assoc,add_assoc,add_left_comm,add_comm] using
      (kE (f:=f) (τ:=τ) (R:=R) hRpos hτ_nonneg small ho hsumτ)
  have lZ: (4*R)^τ≤ (4:ℝ)^τ* (1+r)^τ:=
    kp (τ:=τ) (R:=R) (r:=r) hRpos hrpos hR_le_r hτ_nonneg
  have hE: (small.card:ℝ)≤ (4:ℝ)^τ* (1+r)^τ* (c2+1):=by
    have : (4*R)^τ* (c2+1)≤ (4:ℝ)^τ* (1+r)^τ* (c2+1):=by
      exact mul_le_mul_of_nonneg_right lZ (by linarith [h3])
    exact le_trans hM this
  have hu:
      (∑' p:a0 f (Set.univ:Set ℂ),b p)≤e3* (1+r)^τ:=by
    let dP:a0 f (Set.univ:Set ℂ)→ℝ:=
      fun p=>if p∈small then a9.φ (r/ap p) else 0
    let b0:a0 f (Set.univ:Set ℂ)→ℝ:=
      fun p=>if p∈small then (m:ℝ) else 0
    let dr:a0 f (Set.univ:Set ℂ)→ℝ:=
      fun p=>if p∈small then (m:ℝ)* (r/ap p)^τ else 0
    let bt:a0 f (Set.univ:Set ℂ)→ℝ:=
      fun p=> (2:ℝ)* (r/ap p)^τ
    have hn:∀p,b p≤dP p+b0 p+dr p+bt p:=by
      intro p
      by_cases hp:p∈small
      · have lX:0≤r/ap p:=div_nonneg hr (by positivity)
        have hx:0≤ (r/ap p)^τ:=Real.rpow_nonneg lX τ
        have m2:0≤ (2:ℝ)* (r/ap p)^τ:=mul_nonneg (by norm_num) hx
        simp [b,dP,b0,dr,bt,hp]
        nlinarith
      · simp [b,dP,b0,dr,bt,hp]
    have hF:Summable (fun p=>dP p+b0 p+dr p+bt p):=by
      have e5:Summable dP:=by
        simpa [dP] using b9 small (fun p=>a9.φ (r/ap p))
      have e6:Summable b0:=by
        simpa [b0] using b9 small (fun _=> (m:ℝ))
      have e4:Summable dr:=by
        simpa [dr] using b9 small (fun p=> (m:ℝ)* (r/ap p)^τ)
      have er:Summable bt:=by
        have hconst:Summable (fun p=>
            (2:ℝ)* (r^τ)* (‖o p‖⁻¹^τ)):=
          hsumτ.mul_left ((2:ℝ)* (r^τ))
        refine hconst.congr ?_
        intro p
        simp [bt,ap,bF (f:=f) (τ:=τ) hr p,
          mul_assoc,mul_left_comm,mul_comm]
      have h':Summable (fun p=>dP p+b0 p+ (dr p+bt p)):=
        (e5.add e6).add (e4.add er)
      simpa [add_assoc] using h'
    have hX:
        (∑' p:a0 f (Set.univ:Set ℂ),b p)
          ≤∑' p:a0 f (Set.univ:Set ℂ),(dP p+b0 p+dr p+bt p):=
      (hasSum_le hn h4.hasSum hF.hasSum)
    have hH:
        (∑' p:a0 f (Set.univ:Set ℂ),dP p)
          =∑p∈small,a9.φ (r/ap p):=by
      classical
      simpa [dP] using cL small (fun p=>a9.φ (r/ap p))
    have hQ:
        (∑' p:a0 f (Set.univ:Set ℂ),b0 p)
          =(m:ℝ)* (small.card:ℝ):=by
      classical
      have : (∑' p:a0 f (Set.univ:Set ℂ),b0 p)=∑p∈small,(m:ℝ):=by
        simpa [b0] using cL small (fun _=> (m:ℝ))
      simp [this,Finset.sum_const,nsmul_eq_mul,mul_comm]
    have hA:
        (∑' p:a0 f (Set.univ:Set ℂ),dr p)
          =(m:ℝ)*∑p∈small,(r/ap p)^τ:=by
      classical
      have :
          (∑' p:a0 f (Set.univ:Set ℂ),dr p)
            =∑p∈small,(m:ℝ)* (r/ap p)^τ:=by
        simpa [dr] using cL small (fun p=> (m:ℝ)* (r/ap p)^τ)
      simp [this,Finset.mul_sum]
    have hV:
        (∑' p:a0 f (Set.univ:Set ℂ),bt p)
          ≤ (2:ℝ)* (c2+1)* (1+r)^τ:=by
      simpa [bt,ap,c2] using
        iu (f:=f) (τ:=τ) hr hτ_nonneg
    have h6:
        (∑p∈small,(r/ap p)^τ)≤ (c2+1)* (1+r)^τ:=by
      simpa [ap,c2] using
        iV (f:=f) (τ:=τ) small hr hτ_nonneg hsumτ
    have es:0≤ (m:ℝ):=by exact_mod_cast (Nat.zero_le m)
    have m1:0≤a9.Cφ:=le_of_lt a9.cX
    have hS:0≤c2+1:=by linarith [h3]
    have hl:
        (∑' p:a0 f (Set.univ:Set ℂ),(dP p+b0 p+dr p+bt p))
          ≤ (((a9.Cφ+ (2:ℝ)*m)* (4:ℝ)^τ+2)* (c2+1))
              * (1+r)^τ:=by
      have lb:
          (∑' p:a0 f (Set.univ:Set ℂ),dP p)
            ≤a9.Cφ* (small.card:ℝ):=by
        simpa [hH] using hN
      have l1:
          (∑' p:a0 f (Set.univ:Set ℂ),b0 p)
            ≤ (m:ℝ)* (small.card:ℝ):=by
        simp [hQ]
      have hJ:
          (∑' p:a0 f (Set.univ:Set ℂ),dr p)≤
            (m:ℝ)* (4:ℝ)^τ* (c2+1)* (1+r)^τ:=by
        have h0:
            (∑' p:a0 f (Set.univ:Set ℂ),dr p)
              ≤ (m:ℝ)* ((c2+1)* (1+r)^τ):=by
          have hmul:=mul_le_mul_of_nonneg_left h6 es
          simpa [hA,mul_assoc,mul_left_comm,mul_comm] using hmul
        have h1: (1:ℝ)≤ (4:ℝ)^τ:=
          Real.one_le_rpow (by norm_num) hτ_nonneg
        have l3:
            (m:ℝ)* ((c2+1)* (1+r)^τ)
              ≤ (m:ℝ)* (4:ℝ)^τ* (c2+1)* (1+r)^τ:=by
          have k2:0≤ (m:ℝ)* ((c2+1)* (1+r)^τ):=by
            have :0≤ (c2+1)* (1+r)^τ:=by positivity
            exact mul_nonneg es this
          simpa [mul_assoc,mul_left_comm,mul_comm] using (mul_le_mul_of_nonneg_right h1 k2)
        exact h0.trans l3
      have l2:
          (∑' p:a0 f (Set.univ:Set ℂ),bt p)
            ≤ (2:ℝ)* (c2+1)* (1+r)^τ:=by
        simpa [mul_assoc,mul_left_comm,mul_comm] using hV
      have l5:
          (∑' p:a0 f (Set.univ:Set ℂ),(dP p+b0 p+dr p+bt p))
            =(∑' p,dP p)+ (∑' p,b0 p)+ (∑' p,dr p)+ (∑' p,bt p):=by
        classical
        have e5:Summable dP:=by
          simpa [dP] using b9 small (fun p=>a9.φ (r/ap p))
        have e6:Summable b0:=by
          simpa [b0] using b9 small (fun _=> (m:ℝ))
        have e4:Summable dr:=by
          simpa [dr] using b9 small (fun p=> (m:ℝ)* (r/ap p)^τ)
        have er:Summable bt:=by
          have hconst:
              Summable
                (fun p:a0 f (Set.univ:Set ℂ)=>
                  (2:ℝ)* (r^τ)* ((‖o p‖⁻¹:ℝ)^τ)):=
            hsumτ.mul_left ((2:ℝ)* (r^τ))
          refine hconst.congr ?_
          intro p
          simp [bt,ap,bF (f:=f) (τ:=τ) hr p,
            mul_assoc,mul_left_comm,mul_comm]
        exact l9 dP b0 dr bt e5 e6 e4 er
      have h5:
          (small.card:ℝ)≤ (4:ℝ)^τ* (c2+1)* (1+r)^τ:=by
        simpa [mul_assoc,mul_left_comm,mul_comm] using hE
      have k3:
          (∑' p:a0 f (Set.univ:Set ℂ),dP p)≤
            a9.Cφ* (4:ℝ)^τ* (c2+1)* (1+r)^τ:=by
        have :a9.Cφ* (small.card:ℝ)≤
            a9.Cφ* ((4:ℝ)^τ* (c2+1)* (1+r)^τ):=
          mul_le_mul_of_nonneg_left h5 m1
        exact lb.trans (by simpa [mul_assoc,mul_left_comm,mul_comm] using this)
      have ih:
          (∑' p:a0 f (Set.univ:Set ℂ),b0 p)≤
            (m:ℝ)* (4:ℝ)^τ* (c2+1)* (1+r)^τ:=by
        have : (m:ℝ)* (small.card:ℝ)≤ (m:ℝ)* ((4:ℝ)^τ* (c2+1)* (1+r)^τ):=
          mul_le_mul_of_nonneg_left h5 es
        exact l1.trans (by simpa [mul_assoc,mul_left_comm,mul_comm] using this)
      have hh:
          (∑' p:a0 f (Set.univ:Set ℂ),(dP p+b0 p+dr p+bt p))
            ≤ (a9.Cφ+ (2:ℝ)*m)* (4:ℝ)^τ* (c2+1)* (1+r)^τ
              + (2:ℝ)* (c2+1)* (1+r)^τ:=by
        rw [l5]
        set Y:ℝ:=c2+1 with hY
        set T:ℝ:=(1+r)^τ with hT
        have kk:
            (∑' p:a0 f (Set.univ:Set ℂ),dP p)
              ≤a9.Cφ* (4:ℝ)^τ*Y*T:=by
          simpa [hY,hT,mul_assoc] using k3
        have k0:
            (∑' p:a0 f (Set.univ:Set ℂ),b0 p)
              ≤ (m:ℝ)* (4:ℝ)^τ*Y*T:=by
          simpa [hY,hT,mul_assoc] using ih
        have hC:
            (∑' p:a0 f (Set.univ:Set ℂ),dr p)
              ≤ (m:ℝ)* (4:ℝ)^τ*Y*T:=by
          simpa [hY,hT,mul_assoc] using hJ
        have k1:
            (∑' p:a0 f (Set.univ:Set ℂ),bt p)≤ (2:ℝ)*Y*T:=by
          simpa [hY,hT,mul_assoc] using l2
        have lY:=
          jv
            (q:=(4:ℝ)^τ) kk k0 hC k1
        simpa [Y,T,add_assoc] using lY
      have m0:
          (a9.Cφ+ (2:ℝ)*m)* (4:ℝ)^τ* (c2+1)* (1+r)^τ
              + (2:ℝ)* (c2+1)* (1+r)^τ
            =(((a9.Cφ+ (2:ℝ)*m)* (4:ℝ)^τ+2)* (c2+1))* (1+r)^τ:=by
        exact jw
          ((a9.Cφ+ (2:ℝ)*m)* (4:ℝ)^τ) (c2+1) ((1+r)^τ)
      rw [←m0]
      exact hh
    have hZ:
        (((a9.Cφ+ (2:ℝ)*m)* (4:ℝ)^τ+2)* (c2+1))* (1+r)^τ
          ≤e3* (1+r)^τ:=by
      simpa [e3,ba,mul_assoc,mul_left_comm,mul_comm] using
        js
          (A:=(a9.Cφ+ (2:ℝ)*m)* (4:ℝ)^τ)
          (S:=c2) (T:=(1+r)^τ) hS (by positivity)
    exact (le_trans (le_trans hX hl) hZ)
  have ht:
      (∑p∈s,b p)≤ (∑' p:a0 f (Set.univ:Set ℂ),b p):=by
    simpa using
      (Summable.sum_le_tsum (s:=s) (f:=b) (fun p _=>hB p) h4)
  exact ht.trans hu
end Complex.ab
end
end
section
noncomputable section
open scoped BigOperators
open Filter Finset Real Topology
lemma Finset.kR {α:Type} (s:Finset α) (a:α→ℝ) (b:α→ℝ)
    (ha:∀x∈s,0≤a x) (hab:∀x∈s,a x≤Real.exp (b x)):
    (∏x∈s,a x)≤Real.exp (∑x∈s,b x):=by
  calc
    (∏x∈s,a x)≤∏x∈s,Real.exp (b x):=Finset.prod_le_prod ha hab
    _=Real.exp (∑x∈s,b x):=by
      simpa using (Real.exp_sum (s:=s) (f:=b)).symm
lemma k4 {α:Type} {f:α→ℝ} {a:ℝ}
    (hf:HasProd f a (SummationFilter.unconditional α))
    {B:ℝ} (hB:∀s:Finset α,(∏x∈s,f x)≤Real.exp B):
    a≤Real.exp B:=
  hasProd_le_of_prod_le (L:=(SummationFilter.unconditional α)) hf hB
lemma jY {α:Type} {fac:α→ℂ} {F:ℂ}
    (bt:HasProd fac F (SummationFilter.unconditional α)) (hF:F≠0):
    HasProd (fun x=> (fac x)⁻¹) (F⁻¹) (SummationFilter.unconditional α):=by
  change
    Tendsto (fun s:Finset α=>∏x∈s,(fac x)⁻¹)
      (SummationFilter.unconditional α).filter (𝓝 (F⁻¹))
  have b0:
      Tendsto (fun s:Finset α=>∏x∈s,fac x)
        (SummationFilter.unconditional α).filter (𝓝 F):=by
    simpa [HasProd] using bt
  have hinv:
      Tendsto (fun s:Finset α=> (∏x∈s,fac x)⁻¹)
        (SummationFilter.unconditional α).filter (𝓝 (F⁻¹)):=
    b0.inv₀ hF
  refine hinv.congr' (Filter.Eventually.of_forall ?_)
  intro s
  simp [Finset.prod_inv_distrib]
lemma jx {α:Type} {fac:α→ℂ} {F:ℂ}
    (bt:HasProd fac F (SummationFilter.unconditional α)) (hF:F≠0):
    HasProd (fun x=> ‖(fac x)⁻¹‖) ‖F⁻¹‖ (SummationFilter.unconditional α):=by
  change
    Tendsto (fun s:Finset α=>∏x∈s, ‖(fac x)⁻¹‖)
      (SummationFilter.unconditional α).filter (𝓝 ‖F⁻¹‖)
  have b0:=(jY bt hF).norm
  refine b0.congr' (Filter.Eventually.of_forall ?_)
  intro s
  simp [norm_inv,Finset.prod_inv_distrib]
lemma i3 {α:Type} {fac:α→ℂ} {F:ℂ}
    (dr:HasProd fac F (SummationFilter.unconditional α))
    (b:α→ℝ) (B:ℝ)
    (c2:∀x, ‖(fac x)⁻¹‖ ≤Real.exp (b x))
    (hsum:∀s:Finset α,(∑x∈s,b x)≤B):
    ‖F⁻¹‖ ≤Real.exp B:=by
  by_cases hF:F=0
  · subst hF
    simpa using exp_nonneg B
  have b0:
      HasProd (fun x=> ‖(fac x)⁻¹‖) ‖F⁻¹‖ (SummationFilter.unconditional α):=
    jx dr hF
  have bt:∀s:Finset α,(∏x∈s, ‖(fac x)⁻¹‖)≤Real.exp B:=by
    intro s
    have h0:∀x∈s,0≤ ‖(fac x)⁻¹‖ :=by intro _ _;positivity
    have h1: (∏x∈s, ‖(fac x)⁻¹‖)≤Real.exp (∑x∈s,b x):=by
      refine Finset.kR s (a:=fun x=> ‖(fac x)⁻¹‖) (b:=b) h0 ?_
      intro x hx
      simpa using c2 x
    have h2:Real.exp (∑x∈s,b x)≤Real.exp B:=
      Real.exp_le_exp.2 (hsum s)
    exact h1.trans h2
  exact k4 b0 bt
end
end
section
open Metric
namespace Complex
theorem jn {f:ℂ→ℂ} {M r R:ℝ}
    (hf:AnalyticOnNhd ℂ f (Metric.closedBall (0:ℂ) R))
    (hr:0<r) (bt:r<R) (hM:0<M) (h0:f 0=0)
    (e3:∀w, ‖w‖ ≤R→ (f w).re≤M) {z:ℂ} (hz: ‖z‖ ≤r):
    ‖f z‖ ≤2*M*r/ (R-r):=by
  have hR:0<R:=lt_trans hr bt
  have b0:z∈Metric.ball (0:ℂ) R:=by
    rw [Metric.mem_ball,dist_zero_right]
    exact hz.trans_lt bt
  have dr:DifferentiableOn ℂ f (Metric.ball (0:ℂ) R):=by
    intro w hw
    have c2:w∈Metric.closedBall (0:ℂ) R:=ball_subset_closedBall hw
    exact (hf w c2).differentiableAt.differentiableWithinAt
  have dP:Set.MapsTo f (Metric.ball (0:ℂ) R) {w | w.re≤M}:=by
    intro w hw
    simp only [Set.mem_ofPred_eq]
    have c2: ‖w‖ <R:=by simpa [Metric.mem_ball,dist_zero_right] using hw
    exact e3 w c2.le
  have es:=
    borelCaratheodory_zero hM dr dP hR b0 h0
  have h3: ‖z‖ <R:=by
    rw [Metric.mem_ball,dist_zero_right] at b0
    exact b0
  have e4: ‖z‖ / (R- ‖z‖)≤r/ (R-r):=by
    have e5:0<R-r:=sub_pos.mpr bt
    have e6:0<R- ‖z‖ :=sub_pos.mpr h3
    rw [div_le_div_iff₀ e6 e5]
    nlinarith [hz,norm_nonneg z]
  have er:0≤2*M:=mul_nonneg (by norm_num) (le_of_lt hM)
  calc ‖f z‖
      ≤2*M* ‖z‖ / (R- ‖z‖):=es
    _≤2*M* (r/ (R-r)):=by
        simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left e4 er
    _=2*M*r/ (R-r):=by ring
end Complex
end
section
noncomputable section
namespace Complex
namespace ab
open Complex Real BigOperators Finset Set Filter Topology Metric
open scoped Topology
theorem j1 {H:ℂ→ℂ} {n:ℕ}
    (hH:Differentiable ℂ H)
    (b0:∀z,H z≠0)
    (hV:∃C>0,∀z, ‖H z‖ ≤Real.exp (C* (1+ ‖z‖)^n)):
    ∃P:Polynomial ℂ,P.natDegree≤n∧∀z,H z=Complex.exp (Polynomial.eval z P):=by
  classical
  rcases hV with ⟨C,h3,hC⟩
  let L:ℂ→ℂ:=fun z=>deriv H z/H z
  have hY:Differentiable ℂ (deriv H):=by
    intro z
    exact ((hH.analyticAt z).deriv).differentiableAt
  have hL:Differentiable ℂ L:=by
    simpa [L] using! (hY.div hH b0)
  let h:ℂ→ℂ:=fun z=>Complex.wedgeIntegral (0:ℂ) z L
  have dr:∀z,HasDerivAt h (L z) z:=by
    intro z
    let r:ℝ:= ‖z‖ +1
    have hrpos:0<r:=by
      dsimp [r];linarith [norm_nonneg z]
    have l1:z∈Metric.ball (0:ℂ) r:=by
      have :dist z (0:ℂ)<r:=by simp [r,dist_zero_right]
      simpa [Metric.mem_ball] using this
    have hJ:Complex.IsConservativeOn L (Metric.ball (0:ℂ) r):=
      (hL.differentiableOn).isConservativeOn
    have m4:ContinuousOn L (Metric.ball (0:ℂ) r):=
      hL.continuous.continuousOn
    simpa [h,r] using hJ.hasDerivAt_wedgeIntegral (f_cont:=m4) (hz:=l1)
  have hh:Differentiable ℂ h:=fun z=> (dr z).differentiableAt
  have mI:∀z,deriv h z=L z:=fun z=> (dr z).deriv
  let k:ℂ→ℂ:=fun z=>h z+Complex.log (H 0)
  have hk:Differentiable ℂ k:=hh.add_const (Complex.log (H 0))
  have h0:∀z,H z=Complex.exp (k z):=by
    let F:ℂ→ℂ:=fun z=>Complex.exp (k z)/H z
    have hF:∀z,deriv F z=0:=by
      intro z
      have l2:HasDerivAt H (deriv H z) z:=(hH z).hasDerivAt
      have l5:HasDerivAt k (L z) z:=by
        have l3:HasDerivAt h (L z) z:=dr z
        simpa [k,L] using l3.add_const (Complex.log (H 0))
      have mg:HasDerivAt (fun w=>Complex.exp (k w)) (Complex.exp (k z)*L z) z:=
        (HasDerivAt.cexp l5)
      have hDiv:=(HasDerivAt.div mg l2 (b0 z))
      have :
          deriv F z=
            ((Complex.exp (k z)*L z)*H z-Complex.exp (k z)*deriv H z)/ (H z)^2:=by
        simpa [F] using! hDiv.deriv
      rw [this]
      have mw:
          (Complex.exp (k z)*L z)*H z-Complex.exp (k z)*deriv H z=0:=by
        dsimp [L]
        field_simp [b0 z]
        ring
      simp [mw]
    have hS:Differentiable ℂ F:=(hk.cexp).div hH b0
    have hE:∀z,F z=F 0:=by
      intro z
      exact is_const_of_deriv_eq_zero hS hF z 0
    have mA:F 0=1:=by
      have mC:h 0=0:=by simp [h,Complex.wedgeIntegral]
      have mD:k 0=Complex.log (H 0):=by simp [k,mC]
      have h4:H 0≠0:=b0 0
      simp [F,mD,Complex.exp_log h4,h4]
    intro z
    have :F z=1:=by simpa [mA] using (hE z)
    have e5:H z≠0:=b0 z
    have :Complex.exp (k z)/H z=1:=by simpa [F] using this
    have :Complex.exp (k z)=H z:=by
      field_simp [e5] at this
      simpa using this
    exact this.symm
  have hA:∀z,(k z).re≤C* (1+ ‖z‖)^n:=by
    intro z
    have e5:H z≠0:=b0 z
    have mx:0< ‖H z‖ :=norm_pos_iff.mpr e5
    have k3:Real.log ‖H z‖ ≤C* (1+ ‖z‖)^n:=by
      have :=Real.log_le_log mx (hC z)
      simpa [Real.log_exp] using this
    have k2:Real.log ‖H z‖ =(k z).re:=by
      have : ‖H z‖ =Real.exp (k z).re:=by
        simpa [h0 z] using (Complex.norm_exp (k z))
      calc
        Real.log ‖H z‖ =Real.log (Real.exp (k z).re):=by simp [this]
        _=(k z).re:=by simp
    simpa [k2] using k3
  have h5:∀m:ℕ,n< m→iteratedDeriv m k 0=0:=by
    intro m hm
    have er:0< (m-n:ℕ):=Nat.sub_pos_of_lt hm
    have mJ:m-n≠0:=(Nat.pos_iff_ne_zero.1 er)
    let f:ℂ→ℂ:=fun z=>k z-k 0
    have hf:Differentiable ℂ f:=hk.sub_const (k 0)
    have mB:f 0=0:=by simp [f]
    have hv:∀R:ℝ,0<R→
        ∀z, ‖z‖ ≤R→ (f z).re≤C* (1+R)^n+ ‖k 0‖ :=by
      intro R hRpos z mK
      have mE: (k z).re≤C* (1+ ‖z‖)^n:=hA z
      have mn: (k z).re≤C* (1+R)^n:=by
        have h1: (1+ ‖z‖ :ℝ)≤1+R:=by linarith
        have hpow: (1+ ‖z‖ :ℝ)^n≤ (1+R)^n:=
          pow_le_pow_left₀ (by linarith [norm_nonneg z]) h1 n
        exact mE.trans (mul_le_mul_of_nonneg_left hpow (le_of_lt h3))
      have mh:-(k 0).re≤ ‖k 0‖ :=by
        have mi: |(k 0).re| ≤ ‖k 0‖ :=Complex.abs_re_le_norm (k 0)
        have mv:-(k 0).re≤ |(k 0).re| :=by simpa using (neg_le_abs (k 0).re)
        exact mv.trans mi
      have : (f z).re≤C* (1+R)^n+ ‖k 0‖ :=by
        have : (f z).re=(k z).re- (k 0).re:=by simp [f,sub_eq_add_neg]
        nlinarith [this,mn,mh]
      exact this
    have h6:∀R:ℝ,0<R→
        ∀z, ‖z‖ ≤R/2→ ‖f z‖ ≤2* (C* (1+R)^n+ ‖k 0‖ +1):=by
      intro R hRpos z hz
      have dP:0<R/2:=by nlinarith
      have e6:R/2<R:=by nlinarith
      have m0:0< (C* (1+R)^n+ ‖k 0‖ +1):=by
        have :0≤C* (1+R)^n:=by
          refine mul_nonneg (le_of_lt h3) ?_
          exact pow_nonneg (by linarith) _
        nlinarith [this,norm_nonneg (k 0)]
      have hZ:AnalyticOnNhd ℂ f (Metric.closedBall 0 R):=by
        intro w _hw
        exact (hf.analyticAt w)
      have m7:∀w, ‖w‖ ≤R→ (f w).re≤ (C* (1+R)^n+ ‖k 0‖ +1):=by
        intro w hw
        have :=hv R hRpos w hw
        linarith
      have m5:=
        jn (f:=f) (r:=R/2) (R:=R)
          (M:=(C* (1+R)^n+ ‖k 0‖ +1))
          hZ dP e6 m0 mB m7 (z:=z) hz
      have hconst:
          2* (C* (1+R)^n+ ‖k 0‖ +1)* (R/2)/ (R-R/2)
            =2* (C* (1+R)^n+ ‖k 0‖ +1):=by
        field_simp [hRpos.ne'];ring
      simpa [hconst] using m5
    have hQ:∀R:ℝ,0<R→
        ‖iteratedDeriv m f 0‖ ≤
          (m.factorial:ℝ)* (2* (C* (1+R)^n+ ‖k 0‖ +1))/ (R/2)^m:=by
      intro R hRpos
      have dP:0<R/2:=by nlinarith
      have hu:DiffContOnCl ℂ f (Metric.ball (0:ℂ) (R/2)):=hf.diffContOnCl
      have ho:
          ∀z∈Metric.sphere (0:ℂ) (R/2),
            ‖f z‖ ≤2* (C* (1+R)^n+ ‖k 0‖ +1):=by
        intro z hz
        have mH: ‖z‖ ≤R/2:=by
          simpa [Metric.mem_sphere,dist_zero_right] using (le_of_eq hz)
        exact h6 R hRpos z mH
      simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using
        (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n:=m) (c:=(0:ℂ))
          (R:=R/2) (C:=2* (C* (1+R)^n+ ‖k 0‖ +1))
          (hR:=dP) hu ho)
    have hB:iteratedDeriv m f 0=0:=by
      by_contra mG
      have ha:0< ‖iteratedDeriv m f 0‖ :=norm_pos_iff.2 mG
      let bt:ℝ→ℝ:=fun R=>
        (m.factorial:ℝ)* (2* (C* (1+R)^n+ ‖k 0‖ +1))/ (R/2)^m
      have k1:∀R:ℝ,0<R→ ‖iteratedDeriv m f 0‖ ≤bt R:=by
        intro R hRpos
        simpa [bt] using hQ R hRpos
      have ht:Tendsto bt atTop (𝓝 0):=by
        let K:ℝ:= ‖k 0‖ +1
        have e4:0< m:=lt_of_le_of_lt (Nat.zero_le n) hm
        have es:m≠0:=ne_of_gt e4
        have lX:Tendsto (fun R:ℝ=>R^n/ (R/2)^m) atTop (𝓝 0):=by
          have e3:
              (fun R:ℝ=>R^n/ (R/2)^m)=fun R:ℝ=> (2:ℝ)^m* (R^n/R^m):=by
            funext R
            simp [div_eq_mul_inv,mul_pow,mul_assoc,mul_comm]
          have mc:Tendsto (fun R:ℝ=>R^n/R^m) atTop (𝓝 0):=by
            have hp:m-n≠0:=(Nat.pos_iff_ne_zero.1 (Nat.sub_pos_of_lt hm))
            have lb:Tendsto (fun R:ℝ=> (R^ (m-n))⁻¹) atTop (𝓝 0):=by
              simpa using (tendsto_pow_neg_atTop (𝕜:=ℝ) (n:=m-n) hp)
            have c2: (fun R:ℝ=> (R^ (m-n))⁻¹)=ᶠ[atTop] fun R:ℝ=>R^n/R^m:=by
              have mf: (fun R:ℝ=>R^n/R^m)=ᶠ[atTop] fun R:ℝ=> (R^ (m-n))⁻¹:=by
                filter_upwards [eventually_ne_atTop (0:ℝ)] with R hR
                have hle:n≤ m:=le_of_lt hm
                have ma:n+ (m-n)=m:=Nat.add_sub_of_le hle
                have mF:R^n≠0:=pow_ne_zero n hR
                calc
                  R^n/R^m=R^n/R^ (n+ (m-n)):=by simp [ma]
                  _=R^n* ((R^ (m-n))⁻¹* (R^n)⁻¹):=by
                        simp [pow_add,div_eq_mul_inv,mul_comm]
                  _=(R^ (m-n))⁻¹:=by
                        ring_nf
                        simp [mF]
              exact mf.symm
            exact Filter.Tendsto.congr' c2 lb
          have :Tendsto (fun R:ℝ=> (2:ℝ)^m* (R^n/R^m)) atTop (𝓝 ((2:ℝ)^m*0)):=
            tendsto_const_nhds.mul mc
          simpa [e3] using this
        have hinv:Tendsto (fun R:ℝ=> ((R/2)^m)⁻¹) atTop (𝓝 0):=by
          have hdiv:Tendsto (fun R:ℝ=>R/2) atTop atTop:=
            (tendsto_id.atTop_div_const (r:=(2:ℝ)) (by norm_num : (0:ℝ)<2))
          have hpow:Tendsto (fun R:ℝ=> (R/2)^m) atTop atTop:=
            (Filter.tendsto_pow_atTop (α:=ℝ) (n:=m) es).comp hdiv
          simpa using! hpow.inv_tendsto_atTop
        have hdiv:Tendsto (fun R:ℝ=> (1+R)/R) atTop (𝓝 (1:ℝ)):=by
          have m9:Tendsto (fun R:ℝ=> (R:ℝ)⁻¹) atTop (𝓝 (0:ℝ)):=tendsto_inv_atTop_zero
          have mj:Tendsto (fun R:ℝ=> (1:ℝ)+ (R:ℝ)⁻¹) atTop (𝓝 (1:ℝ)):=by
            simpa using (tendsto_const_nhds.add m9)
          have c2: (fun R:ℝ=> (1+R)/R)=ᶠ[atTop] fun R:ℝ=> (1:ℝ)+ (R:ℝ)⁻¹:=by
            filter_upwards [eventually_ne_atTop (0:ℝ)] with R hR
            field_simp [hR];ring
          exact Filter.Tendsto.congr' c2.symm mj
        have hM:Tendsto (fun R:ℝ=> ((1+R)/R)^n) atTop (𝓝 (1:ℝ)):=by
          simpa using (hdiv.pow n)
        have hn:
            Tendsto (fun R:ℝ=> (1+R)^n/ (R/2)^m) atTop (𝓝 (0:ℝ)):=by
          have c2:
              (fun R:ℝ=> (1+R)^n/ (R/2)^m)
                =ᶠ[atTop] fun R:ℝ=> ((1+R)/R)^n* (R^n/ (R/2)^m):=by
            filter_upwards [eventually_ne_atTop (0:ℝ)] with R hR
            have m2: (R^n:ℝ)≠0:=pow_ne_zero n hR
            have e3:
                ((1+R)/R)^n* (R^n/ (R/2)^m)=(1+R)^n/ (R/2)^m:=by
              calc
                ((1+R)/R)^n* (R^n/ (R/2)^m)
                    =((1+R)^n/R^n)* (R^n/ (R/2)^m):=by
                        simp [div_pow]
                _=((1+R)^n*R^n)/ (R^n* (R/2)^m):=by
                        simp [div_mul_div_comm,mul_comm]
                _=((1+R)^n*R^n)/ ((R/2)^m*R^n):=by
                        simp [mul_comm]
                _=(1+R)^n/ (R/2)^m:=by
                        simpa [mul_assoc,mul_comm,mul_left_comm] using
                          (mul_div_mul_right (a:=(1+R)^n) (b:=(R/2)^m) m2)
            exact e3.symm
          have hmul:
              Tendsto
                (fun R:ℝ=> ((1+R)/R)^n* (R^n/ (R/2)^m))
                atTop (𝓝 (0:ℝ)):=by
            simpa [mul_zero] using (hM.mul lX)
          exact Filter.Tendsto.congr' c2.symm hmul
        have h1:Tendsto (fun R:ℝ=>C* ((1+R)^n/ (R/2)^m)) atTop (𝓝 0):=by
          simpa using (tendsto_const_nhds.mul hn)
        have h2:Tendsto (fun R:ℝ=>K* ((R/2)^m)⁻¹) atTop (𝓝 0):=by
          simpa using (tendsto_const_nhds.mul hinv)
        have hsum:
            Tendsto
              (fun R:ℝ=>C* ((1+R)^n/ (R/2)^m)+K* ((R/2)^m)⁻¹)
              atTop (𝓝 0):=by
          simpa using (h1.add h2)
        have my:
            (fun R:ℝ=> (C* (1+R)^n+K)/ (R/2)^m)
              =fun R:ℝ=>C* ((1+R)^n/ (R/2)^m)+K* ((R/2)^m)⁻¹:=by
          funext R
          simp [div_eq_mul_inv,mul_add,mul_assoc,mul_comm]
        have m3:Tendsto (fun R:ℝ=> (C* (1+R)^n+K)/ (R/2)^m) atTop (𝓝 0):=by
          simpa [my] using hsum
        have hconst:
            Tendsto (fun _:ℝ=> (m.factorial:ℝ)* (2:ℝ)) atTop
              (𝓝 ((m.factorial:ℝ)* (2:ℝ))):=tendsto_const_nhds
        have hmul:Tendsto (fun R:ℝ=> ((m.factorial:ℝ)* (2:ℝ))*
              ((C* (1+R)^n+K)/ (R/2)^m)) atTop (𝓝 0):=by
          simpa [mul_assoc,mul_left_comm,mul_comm] using (hconst.mul m3)
        have hT:bt=fun R:ℝ=> ((m.factorial:ℝ)* (2:ℝ))*
              ((C* (1+R)^n+K)/ (R/2)^m):=by
          funext R
          dsimp [bt,K]
          ring_nf
        simpa [hT] using hmul
      have lY:∀ᶠ R in atTop,bt R< ‖iteratedDeriv m f 0‖ /2:=
        (tendsto_order.1 ht).2 _ (half_pos ha)
      have hl:∀ᶠ R in atTop, ‖iteratedDeriv m f 0‖ ≤bt R:=by
        filter_upwards [eventually_gt_atTop (0:ℝ)] with R hRpos
        exact k1 R hRpos
      rcases (hl.and lY).exists with ⟨R,hle,e6⟩
      have : ‖iteratedDeriv m f 0‖ < ‖iteratedDeriv m f 0‖ :=
        (lt_of_le_of_lt hle e6).trans (half_lt_self ha)
      exact lt_irrefl _ this
    have e4:0< m:=lt_of_le_of_lt (Nat.zero_le n) hm
    have es:m≠0:=ne_of_gt e4
    have mm:ContDiffAt ℂ (↑m) k (0:ℂ):=(hk.analyticAt 0).contDiffAt
    have ml:ContDiffAt ℂ (↑m) (fun _:ℂ=>k 0) (0:ℂ):=contDiffAt_const
    have mz:
        iteratedDeriv m f 0=
          iteratedDeriv m k 0-iteratedDeriv m (fun _:ℂ=>k 0) 0:=by
      simpa [f] using! (iteratedDeriv_sub (n:=m) (x:=(0:ℂ)) mm ml)
    have hX:iteratedDeriv m (fun _:ℂ=>k 0) 0=0:=by
      simp [iteratedDeriv_const,es]
    have m6:iteratedDeriv m f 0=iteratedDeriv m k 0:=by
      simp [mz,hX]
    simpa [m6] using hB
  let P:Polynomial ℂ:=
    ∑m∈Finset.range (n+1),Polynomial.monomial m ((m.factorial:ℂ)⁻¹*iteratedDeriv m k 0)
  have m1:P.natDegree≤n:=by
    have mr:
        P.natDegree≤
          Finset.fold max 0
            (fun m:ℕ=>
              (Polynomial.monomial m ((m.factorial:ℂ)⁻¹*iteratedDeriv m k 0)).natDegree)
            (Finset.range (n+1)):=by
      simpa [P,Function.comp] using
        (Polynomial.natDegree_sum_le (s:=Finset.range (n+1))
          (f:=fun m:ℕ=>
            Polynomial.monomial m ((m.factorial:ℂ)⁻¹*iteratedDeriv m k 0)))
    have m8:
        Finset.fold max 0
            (fun m:ℕ=>
              (Polynomial.monomial m ((m.factorial:ℂ)⁻¹*iteratedDeriv m k 0)).natDegree)
            (Finset.range (n+1))≤n:=by
      refine (Finset.fold_max_le (f:=fun m:ℕ=>
        (Polynomial.monomial m ((m.factorial:ℂ)⁻¹*iteratedDeriv m k 0)).natDegree)
        (b:=0) (s:=Finset.range (n+1)) (c:=n)).2 ?_
      refine ⟨Nat.zero_le n, ?_⟩
      intro m hm
      have mq:
          (Polynomial.monomial m ((m.factorial:ℂ)⁻¹*iteratedDeriv m k 0)).natDegree≤ m:=
        Polynomial.natDegree_monomial_le _
      have mb:m≤n:=Nat.le_of_lt_succ (Finset.mem_range.1 hm)
      exact mq.trans mb
    exact mr.trans m8
  have k0:∀z,k z=Polynomial.eval z P:=by
    intro z
    have kk:=Complex.taylorSeries_eq_of_entire' (c:=(0:ℂ)) (z:=z) hk
    have md:∀m:ℕ,m∉Finset.range (n+1)→
        ((m.factorial:ℂ)⁻¹*iteratedDeriv m k 0* (z-0)^m)=0:=by
      intro m er
      have mo:n< m:=by
        have :n+1≤ m:=Nat.le_of_not_lt (by simpa [Finset.mem_range] using er)
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) this
      have hz:iteratedDeriv m k 0=0:=h5 m mo
      simp [hz]
    have me:
        (∑' m:ℕ,(m.factorial:ℂ)⁻¹*iteratedDeriv m k 0* (z-0)^m)
          =∑m∈Finset.range (n+1),(m.factorial:ℂ)⁻¹*iteratedDeriv m k 0*z^m:=by
      simpa [sub_zero] using (tsum_eq_sum (s:=Finset.range (n+1)) md)
    have ih:
        k z=∑m∈Finset.range (n+1),(m.factorial:ℂ)⁻¹*iteratedDeriv m k 0*z^m:=by
      calc
        k z=∑' m:ℕ,(m.factorial:ℂ)⁻¹*iteratedDeriv m k 0* (z-0)^m:=by
          simpa using kk.symm
        _=_:=me
    have lZ:
        Polynomial.eval z P=
          ∑m∈Finset.range (n+1),z^m* ((m.factorial:ℂ)⁻¹*iteratedDeriv m k 0):=by
      classical
      change Polynomial.eval₂ (RingHom.id ℂ) z P=_
      let φ:Polynomial ℂ→+*ℂ:=Polynomial.eval₂RingHom (RingHom.id ℂ) z
      change φ P=_
      simp [P,φ,Polynomial.eval₂_monomial,mul_comm]
    have hN:
        k z=∑m∈Finset.range (n+1),z^m* ((m.factorial:ℂ)⁻¹*iteratedDeriv m k 0):=by
      simpa [mul_comm,mul_left_comm,mul_assoc] using ih
    simpa [lZ] using hN
  refine ⟨P,m1, ?_⟩
  intro z
  have :H z=Complex.exp (k z):=by simp [h0 z]
  simp [this,k0 z]
end ab
end Complex
end
end
section
noncomputable section
namespace Complex
namespace ab
open Complex Real BigOperators Finset Set Filter Topology Metric
open scoped Topology
open Polynomial
private lemma ky {n:ℕ} (hn:0<n) (w:ℂ):∃z:ℂ,z^n=w:=by
  classical
  by_cases hw:w=0
  · subst hw
    refine ⟨0, ?_⟩
    have b0:n≠0:=Nat.ne_of_gt hn
    simp [b0]
  · refine ⟨Complex.exp (Complex.log w/n), ?_⟩
    have b0: (n:ℂ)≠0:=by
      exact_mod_cast (Nat.ne_of_gt hn)
    calc
      (Complex.exp (Complex.log w/n))^n
          =Complex.exp ((n:ℂ)* (Complex.log w/n)):=by
              simpa using (Complex.exp_nat_mul (Complex.log w/n) n).symm
      _=Complex.exp (Complex.log w):=by
            have : (n:ℂ)* (Complex.log w/n)=Complex.log w:=by
              field_simp [b0]
            simp [this]
      _=w:=by simpa using (Complex.exp_log hw)
private lemma l4 (a:ℂ) (ha:a≠0):
    a* ((starRingEnd ℂ) a/ (‖a‖ :ℂ))=(‖a‖ :ℂ):=by
  have b0:0< ‖a‖ :=norm_pos_iff.mpr ha
  have bt: (‖a‖ :ℂ)≠0:=by
    exact_mod_cast (ne_of_gt b0)
  have hmul:a* (starRingEnd ℂ) a=(Complex.normSq a:ℂ):=
    Complex.mul_conj a
  have hcast: (Complex.normSq a:ℂ)=((‖a‖ ^2:ℝ):ℂ):=by
    exact_mod_cast (Complex.normSq_eq_norm_sq a)
  have hdiv: ((‖a‖ ^2:ℝ):ℂ)/ (‖a‖ :ℂ)=(‖a‖ :ℂ):=by
    have : ((‖a‖ ^2:ℝ):ℂ)=(‖a‖ :ℂ)* (‖a‖ :ℂ):=by
      simp [pow_two]
    calc
      ((‖a‖ ^2:ℝ):ℂ)/ (‖a‖ :ℂ)
          =((‖a‖ :ℂ)* (‖a‖ :ℂ))/ (‖a‖ :ℂ):=by simp [this]
      _=(‖a‖ :ℂ):=by
            field_simp [bt]
  calc
    a* ((starRingEnd ℂ) a/ (‖a‖ :ℂ))
        =(a* (starRingEnd ℂ) a)/ (‖a‖ :ℂ):=by
            simp [div_eq_mul_inv,mul_assoc]
    _=(Complex.normSq a:ℂ)/ (‖a‖ :ℂ):=by simp [hmul]
    _=((‖a‖ ^2:ℝ):ℂ)/ (‖a‖ :ℂ):=by simp [hcast]
    _=(‖a‖ :ℂ):=hdiv
private lemma jR
    (P:Polynomial ℂ) (hn:0<P.natDegree):
    ∃R0:ℝ,0<R0∧
      ∀R:ℝ,R0≤R→
        ∃z:ℂ, ‖z‖ =R∧
          (‖P.leadingCoeff‖ /2)*R^P.natDegree≤ (P.eval z).re:=by
  classical
  set n:ℕ:=P.natDegree
  have bt:0<n:=hn
  have l2:P≠0:=by
    intro h0
    simp [n,h0] at bt
  have l1:P.leadingCoeff≠0:=Polynomial.leadingCoeff_ne_zero.mpr l2
  set a:ℂ:=P.leadingCoeff
  have ha:a≠0:=l1
  have dP:0< ‖a‖ :=norm_pos_iff.mpr ha
  set b0:ℂ:=(starRingEnd ℂ) a/ (‖a‖ :ℂ)
  have e5: ‖b0‖ =(1:ℝ):=by
    calc
      ‖b0‖ = ‖(starRingEnd ℂ) a‖ / ‖(‖a‖ :ℂ)‖ :=by
        simp [b0]
      _= ‖a‖ / ‖a‖ :=by simp
      _=(1:ℝ):=by
        field_simp [dP.ne']
  rcases ky (n:=n) bt (w:=b0) with ⟨w,hw⟩
  have hB: ‖w‖ =(1:ℝ):=by
    have hpow: (‖w‖ :ℝ)^n=1:=by
      have :=congrArg (fun z:ℂ=> ‖z‖) hw
      simpa [norm_pow,e5] using this
    have k1:n≠0:=Nat.ne_of_gt bt
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) k1).1 hpow
  set S:ℝ:=∑i∈Finset.range n, ‖P.coeff i‖
  set R0:ℝ:=max 1 (2*S/ ‖a‖)
  refine ⟨R0, ?_, ?_⟩
  · have : (0:ℝ)< (1:ℝ):=by norm_num
    exact lt_of_lt_of_le this (le_max_left _ _)
  · intro R hR
    have dr: (1:ℝ)≤R:=by
      exact le_trans (le_max_left _ _) hR
    have e3:0≤R:=le_trans (by norm_num) dr
    set z:ℂ:=(R:ℂ)*w
    have c2: ‖z‖ =R:=by
      have : ‖z‖ = |R| * ‖w‖ :=by
        simp [z]
      simp [this,hB,abs_of_nonneg e3]
    have hC:P.eval z=
        (∑i∈Finset.range n,P.coeff i*z^i)+P.coeff n*z^n:=by
      have hsum:P.eval z=∑i∈Finset.range (n+1),P.coeff i*z^i:=by
        have :P.natDegree+1=n+1:=by simp [n]
        simpa [this] using (Polynomial.eval_eq_sum_range (p:=P) z)
      have hH:
          (∑i∈Finset.range (n+1),P.coeff i*z^i)
            =(∑i∈Finset.range n,P.coeff i*z^i)+P.coeff n*z^n:=by
        simpa using (Finset.sum_range_succ (f:=fun i=>P.coeff i*z^i) n)
      exact hsum.trans hH
    have e6:
        ‖∑i∈Finset.range n,P.coeff i*z^i‖ ≤S*R^ (n-1):=by
      have h1:
          ‖∑i∈Finset.range n,P.coeff i*z^i‖
            ≤∑i∈Finset.range n, ‖P.coeff i*z^i‖ :=by
        simpa using (norm_sum_le (Finset.range n) (fun i=>P.coeff i*z^i))
      have hY:∀i∈Finset.range n, ‖P.coeff i*z^i‖ ≤ ‖P.coeff i‖ *R^ (n-1):=by
        intro i hi
        have hT:i<n:=Finset.mem_range.mp hi
        have hS:i≤n-1:=Nat.le_pred_of_lt hT
        have hZ: ‖z‖ ^i≤R^ (n-1):=by
          have hX: ‖z‖ ^i≤ ‖z‖ ^ (n-1):=
            pow_le_pow_right₀ (by simpa [c2] using dr) hS
          simpa [c2] using hX
        calc
          ‖P.coeff i*z^i‖ = ‖P.coeff i‖ * ‖z‖ ^i:=by
            simp [norm_pow]
          _≤ ‖P.coeff i‖ *R^ (n-1):=by
            exact mul_le_mul_of_nonneg_left hZ (norm_nonneg _)
      have h2:
          ∑i∈Finset.range n, ‖P.coeff i*z^i‖
            ≤∑i∈Finset.range n, ‖P.coeff i‖ *R^ (n-1):=by
        exact Finset.sum_le_sum (fun i hi=>hY i hi)
      have h3:
          (∑i∈Finset.range n, ‖P.coeff i‖ *R^ (n-1))
            =(∑i∈Finset.range n, ‖P.coeff i‖)*R^ (n-1):=by
        simp [Finset.sum_mul]
      have hA: (∑i∈Finset.range n, ‖P.coeff i‖)≤S:=by
        simp [S]
      calc
        ‖∑i∈Finset.range n,P.coeff i*z^i‖
            ≤∑i∈Finset.range n, ‖P.coeff i*z^i‖ :=h1
        _≤∑i∈Finset.range n, ‖P.coeff i‖ *R^ (n-1):=h2
        _=(∑i∈Finset.range n, ‖P.coeff i‖)*R^ (n-1):=h3
        _≤S*R^ (n-1):=by
              exact mul_le_mul_of_nonneg_right hA (pow_nonneg e3 _)
    have h4: (P.coeff n*z^n).re= ‖a‖ *R^n:=by
      have hJ:w^n=b0:=hw
      have hE:a*w^n=(‖a‖ :ℂ):=by
        have :a*w^n=a*b0:=by simp [hJ]
        simpa [b0,a] using (this.trans (l4 a ha))
      have hM:z^n=((R:ℂ)^n)* (w^n):=by
        simp [z,mul_pow,mul_comm]
      have hu:P.coeff n=a:=by simp [a,n,Polynomial.coeff_natDegree]
      have k2:∀m:ℕ,(((R:ℂ)^m).re)=R^m:=by
        intro m
        induction m with
        | zero=>simp
        | succ m ih=>
            simp [pow_succ,ih,mul_re]
      calc
        (P.coeff n*z^n).re
            =(a*z^n).re:=by simp [hu]
        _=(a* (((R:ℂ)^n)* (w^n))).re:=by simp [hM]
        _=(((R:ℂ)^n)* (a* (w^n))).re:=by
              ring_nf
        _=(((R:ℂ)^n)* (‖a‖ :ℂ)).re:=by simp [hE]
        _=(((R:ℂ)^n).re)* ‖a‖ :=by
              simp [mul_re]
        _=(R^n)* ‖a‖ :=by simp [k2 n]
        _= ‖a‖ *R^n:=by ring
    refine ⟨z,c2, ?_⟩
    have hh: (∑i∈Finset.range n,P.coeff i*z^i).re
        ≥-‖∑i∈Finset.range n,P.coeff i*z^i‖ :=by
      have k0: |(∑i∈Finset.range n,P.coeff i*z^i).re|
          ≤‖∑i∈Finset.range n,P.coeff i*z^i‖ :=
        Complex.abs_re_le_norm _
      have :=neg_le_of_abs_le k0
      simpa using this
    have ht:
        (P.eval z).re≥ (P.coeff n*z^n).re-‖∑i∈Finset.range n,P.coeff i*z^i‖ :=by
      have : (P.eval z).re=
          (∑i∈Finset.range n,P.coeff i*z^i).re+ (P.coeff n*z^n).re:=by
        simp [hC,add_comm]
      linarith [this,hh]
    have ho:R0≤R:=hR
    have hN:2*S/ ‖a‖ ≤R:=le_trans (le_max_right _ _) ho
    have hRpos:0<R:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) dr
    have es:0≤R:=le_of_lt hRpos
    have hF:1≤n:=Nat.succ_le_of_lt bt
    have h6:S*R^ (n-1)≤ (‖a‖ /2)*R^n:=by
      have e4:0< ‖a‖ :=dP
      have hQ:S≤ (‖a‖ /2)*R:=by
        have :2*S≤ ‖a‖ *R:=by
          have :=(mul_le_mul_of_nonneg_left hN (by linarith [e4.le]: (0:ℝ)≤ ‖a‖))
          have l5: (‖a‖ :ℝ)≠0:=ne_of_gt e4
          simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm,l5] using this
        have :S≤ (‖a‖ *R)/2:=by linarith
        simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using this
      have :S*R^ (n-1)≤ (‖a‖ /2)*R*R^ (n-1):=by
        have er:0≤R^ (n-1):=pow_nonneg es _
        exact mul_le_mul_of_nonneg_right hQ er
      have l3:R*R^ (n-1)=R^n:=by
        have :n=(n-1)+1:=by
          exact (Nat.sub_add_cancel hF).symm
        rw [this,pow_succ]
        ring_nf;grind
      simpa [mul_assoc,l3] using this
    have h5:
        (‖a‖ /2)*R^n≤ (P.eval z).re:=by
      have hv:‖∑i∈Finset.range n,P.coeff i*z^i‖ ≤ (‖a‖ /2)*R^n:=by
        exact e6.trans h6
      have hV: (P.coeff n*z^n).re= ‖a‖ *R^n:=by simpa [a] using h4
      have hl:
          (‖a‖ *R^n)-‖∑i∈Finset.range n,P.coeff i*z^i‖ ≤ (P.eval z).re:=by
        simpa [hV] using ht
      have kk:
          (‖a‖ *R^n)- (‖a‖ /2)*R^n≤
            (‖a‖ *R^n)-‖∑i∈Finset.range n,P.coeff i*z^i‖ :=
        sub_le_sub_left hv (‖a‖ *R^n)
      have k3: (‖a‖ *R^n)- (‖a‖ /2)*R^n=(‖a‖ /2)*R^n:=by ring
      have : (‖a‖ *R^n)- (‖a‖ /2)*R^n≤ (P.eval z).re:=
        kk.trans hl
      simpa [k3] using this
    simpa [a,n] using h5
theorem iG
    {ρ:ℝ} (dP:0≤ρ) (P:Polynomial ℂ)
    (hh:
      ∃C>0,∀z:ℂ,
        Real.log (1+ ‖Complex.exp (Polynomial.eval z P)‖)≤C* (1+ ‖z‖)^ρ):
    P.natDegree≤Nat.floor ρ:=by
  classical
  by_cases bt:P.natDegree=0
  · simp [bt]
  · have hQ:0<P.natDegree:=Nat.pos_of_ne_zero bt
    rcases jR (P:=P) hQ with ⟨R0,l1,k0⟩
    rcases hh with ⟨C,hF,hC⟩
    have hv:0< ‖P.leadingCoeff‖ :=by
      have k2:P≠0:=by
        intro h0
        simp [h0] at bt
      have :P.leadingCoeff≠0:=(Polynomial.leadingCoeff_ne_zero).2 k2
      exact norm_pos_iff.2 this
    let c:ℝ:= ‖P.leadingCoeff‖ /2
    have hJ:0<c:=by
      have : (0:ℝ)< (2:ℝ):=by norm_num
      exact (div_pos hv this)
    have e5: (P.natDegree:ℝ)≤ρ:=by
      by_contra hZ
      have hN:ρ< (P.natDegree:ℝ):=lt_of_not_ge hZ
      let δ:ℝ:=(P.natDegree:ℝ)-ρ
      have kk:0<δ:=sub_pos.2 hN
      let K0:ℝ:=(C* (2:ℝ)^ρ)/c
      have k1:∃R1,∀R≥R1,K0+1≤R^δ:=by
        have h:∀ᶠ R in (atTop:Filter ℝ),K0+1≤R^δ:=
          (tendsto_atTop.mp (tendsto_rpow_atTop kk)) (K0+1)
        rcases (eventually_atTop.1 h) with ⟨R1,c2⟩
        exact ⟨R1,c2⟩
      rcases k1 with ⟨R1,c2⟩
      set R:ℝ:=max (max R0 1) R1
      have er:R0≤R:=le_trans (le_max_left _ _) (le_max_left _ _)
      have hA: (1:ℝ)≤R:=le_trans (le_max_right _ _) (le_max_left _ _)
      have es:R1≤R:=le_max_right _ _
      have b0:0<R:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hA
      have hY:K0+1≤R^δ:=c2 R es
      rcases k0 R er with ⟨z,ho,hT⟩
      have e3:
          (P.eval z).re≤Real.log (1+ ‖Complex.exp (Polynomial.eval z P)‖):=by
        have ih:0< ‖Complex.exp (Polynomial.eval z P)‖ :=by
          simp
        have hle:
            ‖Complex.exp (Polynomial.eval z P)‖ ≤
              1+ ‖Complex.exp (Polynomial.eval z P)‖ :=by
          linarith [norm_nonneg (Complex.exp (Polynomial.eval z P))]
        have hn:Real.log ‖Complex.exp (Polynomial.eval z P)‖
            ≤Real.log (1+ ‖Complex.exp (Polynomial.eval z P)‖):=
          Real.log_le_log ih hle
        have hl:Real.log ‖Complex.exp (Polynomial.eval z P)‖ =(P.eval z).re:=by
          simp [Complex.norm_exp]
        simpa [hl] using hn
      have e4:
          Real.log (1+ ‖Complex.exp (Polynomial.eval z P)‖)≤C* (1+ ‖z‖)^ρ:=
        hC z
      have hM:c*R^ (P.natDegree:ℝ)≤C* (1+R)^ρ:=by
        have hE:c*R^P.natDegree≤ (P.eval z).re:=by
          simpa [c] using hT
        have ht:c*R^ (P.natDegree:ℝ)≤ (P.eval z).re:=by
          simpa [Real.rpow_natCast,c] using hE
        have :c*R^ (P.natDegree:ℝ)≤Real.log (1+ ‖Complex.exp (Polynomial.eval z P)‖):=
          ht.trans e3
        have :c*R^ (P.natDegree:ℝ)≤C* (1+ ‖z‖)^ρ:=
          this.trans e4
        simpa [ho] using this
      have hu: (1+R:ℝ)≤R*2:=by linarith
      have hS: (1+R:ℝ)^ρ≤ (R*2)^ρ:=
        Real.rpow_le_rpow (by linarith [b0.le]) hu dP
      have k3: (R*2)^ρ=R^ρ* (2:ℝ)^ρ:=by
        have h3:0≤R:=le_of_lt b0
        have e6:0≤ (2:ℝ):=by norm_num
        simpa [mul_assoc] using (Real.mul_rpow h3 e6 (z:=ρ))
      have hB:c*R^ (P.natDegree:ℝ)≤C* (R^ρ* (2:ℝ)^ρ):=by
        have :=le_trans hM (mul_le_mul_of_nonneg_left hS (le_of_lt hF))
        simpa [k3,mul_assoc,mul_left_comm,mul_comm] using this
      have dr:0<R^ρ:=Real.rpow_pos_of_pos b0 _
      have h6: (R^ρ:ℝ)≠0:=ne_of_gt dr
      have hdiv:
          (c*R^ (P.natDegree:ℝ))/ (R^ρ)≤C* (2:ℝ)^ρ:=by
        have h:=
            div_le_div_of_nonneg_right hB (le_of_lt dr)
        have hX: (C* (R^ρ* (2:ℝ)^ρ))/ (R^ρ)=C* (2:ℝ)^ρ:=by
          field_simp [h6]
        simpa [hX,mul_assoc,mul_left_comm,mul_comm] using h
      have hH:R^δ=R^ (P.natDegree:ℝ)/R^ρ:=by
        simpa [δ] using (Real.rpow_sub b0 (P.natDegree:ℝ) ρ)
      have h5:c* (R^δ)≤C* (2:ℝ)^ρ:=by
        have hV:c* (R^δ)=(c*R^ (P.natDegree:ℝ))/ (R^ρ):=by
          simp [hH,div_eq_mul_inv,mul_left_comm,mul_comm]
        simpa [hV] using hdiv
      have h4:R^δ≤K0:=by
        have :R^δ≤ (C* (2:ℝ)^ρ)/c:=by
          refine (le_div_iff₀ hJ).2 ?_
          simpa [mul_assoc,mul_left_comm,mul_comm] using h5
        simpa [K0] using this
      have :K0+1≤K0:=le_trans hY (le_trans h4 (le_rfl))
      exact (not_lt_of_ge this) (lt_add_of_pos_right _ (by norm_num : (0:ℝ)<1))
    exact (Nat.le_floor_iff dP).2 e5
theorem ic {τ:ℝ} (b0:0≤τ) (P:Polynomial ℂ)
    (hbound:
      ∃C>0,∀z:ℂ,
        ‖Complex.exp (Polynomial.eval z P)‖ ≤Real.exp (C* (1+ ‖z‖)^τ)):
    P.natDegree≤Nat.floor τ:=by
  rcases hbound with ⟨C,c2,hC⟩
  have bt:
      ∃C>0,∀z:ℂ,
        Real.log (1+ ‖Complex.exp (Polynomial.eval z P)‖)≤C* (1+ ‖z‖)^τ:=
    Real.dZ
      (f:=fun z:ℂ=>Complex.exp (Polynomial.eval z P))
      (r:=fun z:ℂ=>1+ ‖z‖) c2 b0
      (fun z=>by linarith [norm_nonneg z]) hC
  exact iG (ρ:=τ) b0 P bt
end ab
end Complex
end
end
section
noncomputable section
open Set Filter Asymptotics
open scoped Topology BigOperators
namespace Complex.ab
lemma iI
    {f:ℂ→ℂ} (dr:Differentiable ℂ f) (hnot:∃z:ℂ,f z≠0)
    {B r:ℝ} (hrpos:0<r) (dP:r≤B)
    (smallSet:Set (a0 f (Set.univ:Set ℂ))) (hsmall_fin:smallSet.Finite)
    (hsmallSet:
      smallSet={p:a0 f (Set.univ:Set ℂ) | ‖o p‖ ≤B})
    (bt:
      let small:Finset (a0 f (Set.univ:Set ℂ)):=hsmall_fin.toFinset
      let a:a0 f (Set.univ:Set ℂ)→ℝ:=fun p=> ‖o p‖
      r∉small.image a):
    ∀u:ℂ, ‖u‖ =r→f u≠0:=by
  classical
  let small:Finset (a0 f (Set.univ:Set ℂ)):=hsmall_fin.toFinset
  let a:a0 f (Set.univ:Set ℂ)→ℝ:=fun p=> ‖o p‖
  let bad:Finset ℝ:=small.image a
  have b0:r∉bad:=by
    simpa [bad,small,a] using bt
  have e4:
      ∀p:a0 f (Set.univ:Set ℂ),
        ‖o p‖ ≤B→ r≠ ‖o p‖ :=by
    intro p e6 e5
    have c2:p∈small:=by
      have e3:p∈smallSet:=by
        simpa [hsmallSet] using e6
      simpa [small] using (hsmall_fin.mem_toFinset.2 e3)
    have :r∈bad:=Finset.mem_image.2 ⟨p,c2,by simpa [a] using e5.symm⟩
    exact (b0 this).elim
  exact iX (f:=f) dr hnot
    (B:=B) (r:=r) hrpos dP e4
theorem gQ
    {f:ℂ→ℂ} {ρ τ:ℝ} {m:ℕ}
    (ho: (m:ℝ)≤ρ) (hB:ρ<τ) (es:τ< (m+1:ℝ))
    (hτ_nonneg:0≤τ)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1)))
    (hsumτ:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^τ)):
    let bt:ℝ:=
      ∑' p:a0 f (Set.univ:Set ℂ), ‖o p‖⁻¹^τ
    let b0:ℝ:=ba m τ bt
    ∀ {R r:ℝ},0<R→1≤R→R≤r→ r≤2*R→
      ∀ (smallSet:Set (a0 f (Set.univ:Set ℂ)))
        (hsmall_fin:smallSet.Finite),
        smallSet=
            {p:a0 f (Set.univ:Set ℂ) |
              ‖o p‖ ≤4*R}→
        (let small:Finset (a0 f (Set.univ:Set ℂ)):=hsmall_fin.toFinset
         let a:a0 f (Set.univ:Set ℂ)→ℝ:=
          fun p=> ‖o p‖
         r∉small.image a)→
        (let small:Finset (a0 f (Set.univ:Set ℂ)):=hsmall_fin.toFinset
         let a:a0 f (Set.univ:Set ℂ)→ℝ:=
          fun p=> ‖o p‖
         (∑p∈small,(1:ℝ)*a9.φ (r/a p))≤
          a9.Cφ* (small.card:ℝ))→
        ∀u:ℂ, ‖u‖ =r→
          ‖(u^analyticOrderNatAt f 0*
              a3 m f (Set.univ:Set ℂ) u)⁻¹‖
            ≤Real.exp (b0* (1+r)^τ):=by
  classical
  intro bt b0 R r hRpos hh hR_le_r e3 smallSet hsmall_fin
    hsmallSet hr_not_bad hr_phi u hur
  let small:Finset (a0 f (Set.univ:Set ℂ)):=hsmall_fin.toFinset
  let a:a0 f (Set.univ:Set ℂ)→ℝ:=fun p=> ‖o p‖
  let bad:Finset ℝ:=small.image a
  have dr:r∉bad:=by
    simpa [bad,small,a] using hr_not_bad
  have hv: (1:ℝ)≤r:=le_trans hh hR_le_r
  have c2: ‖(u^analyticOrderNatAt f 0)⁻¹‖ ≤1:=
    Complex.jm u (analyticOrderNatAt f 0) (by simpa [hur] using hv)
  let fac:a0 f (Set.univ:Set ℂ)→ℂ:=
    fun p=>a4 m (u/o p)
  have hn:
      HasProdLocallyUniformlyOn
        (fun (p:a0 f (Set.univ:Set ℂ)) (w:ℂ)=>
          a4 m (w/o p))
        (a3 m f (Set.univ:Set ℂ))
        (Set.univ:Set ℂ):=
    bW (m:=m) (f:=f) h_sum
  have h4:
      HasProd fac (a3 m f (Set.univ:Set ℂ) u):=
    hn.hasProd (by simp :u∈ (Set.univ:Set ℂ))
  let ap:a0 f (Set.univ:Set ℂ)→ℝ:=fun p=> ‖o p‖
  have :DecidablePred (fun p:a0 f (Set.univ:Set ℂ)=>p∈small):=
    Classical.decPred _
  let b:a0 f (Set.univ:Set ℂ)→ℝ:=
    fun p=>
      if hp:p∈small then
        a9.φ (r/ap p)+ (m:ℝ)* (1+ (r/ap p)^τ)
      else
        (2:ℝ)* (r/ap p)^τ
  have h5:∀p, ‖(fac p)⁻¹‖ ≤Real.exp (b p):=by
    intro p
    by_cases hp:p∈small
    · have e4:r≠ap p:=by
        intro hu
        have :r∈bad:=by
          refine Finset.mem_image.2 ⟨p,hp, ?_⟩
          simp [ap,a,hu]
        exact (dr this).elim
      have h6:o p≠0:=aN p
      have ht: (m:ℝ)≤τ:=le_trans ho (le_of_lt hB)
      have h3:
          ‖(a4 m (u/o p))⁻¹‖
            ≤Real.exp (a9.φ (r/ap p)+ (m:ℝ)* (1+ (r/ap p)^τ)):=by
        simpa [ap] using
          (j4 (m:=m) (τ:=τ) (r:=r)
              (u:=u) (a:=o p)
              (hur:=hur) (ha:=h6) (hr:=by simpa [ap] using e4) ht)
      simpa [fac,b,hp] using h3
    · have e5: (4*R:ℝ)<ap p:=by
        have :¬ap p≤4*R:=by
          intro hle
          have :p∈small:=by
            have e6:p∈smallSet:=by
              simpa [hsmallSet,ap] using hle
            simpa [small] using (hsmall_fin.mem_toFinset.2 e6)
          exact hp this
        exact lt_of_not_ge this
      have hA: ‖u/o p‖ ≤ (1/2:ℝ):=
        dT (z:=u) (a:=o p)
          (R:=2*R) (by nlinarith [hRpos]) (by rw [hur];exact e3)
          (by nlinarith [e5])
      have er:τ≤ (m+1:ℝ):=le_of_lt es
      have hl:
          ‖(a4 m (u/o p))⁻¹‖ ≤
            Real.exp ((2:ℝ)* (r/ap p)^τ):=by
        simpa [ap] using
          (iF (m:=m) (τ:=τ) (r:=r)
              (u:=u) (a:=o p)
              (hur:=hur) (ha:=aN p) (hz:=hA) er)
      simpa [fac,b,hp] using hl
  have h0:
      ∀s:Finset (a0 f (Set.univ:Set ℂ)),
        (∑p∈s,b p)≤b0* (1+r)^τ:=by
    intro s
    simpa [small,ap,b,bt,b0,a,hsmallSet] using
      (Complex.ab.kt (f:=f) (m:=m) (τ:=τ) (R:=R) (r:=r)
        (hRpos:=hRpos) (hrpos:=lt_of_lt_of_le hRpos hR_le_r)
        (hR_le_r:=hR_le_r) (hτ_nonneg:=hτ_nonneg)
        (smallSet:=smallSet) (hsmall_fin:=hsmall_fin) (hsmallSet:=hsmallSet)
        (hsumτ:=hsumτ)
        (hr_phi:=by
          simpa [small,a,one_mul] using hr_phi)
        s)
  have dP:
      ‖(a3 m f (Set.univ:Set ℂ) u)⁻¹‖ ≤
        Real.exp (b0* (1+r)^τ):=by
    refine i3
      (α:=a0 f (Set.univ:Set ℂ)) (fac:=fac)
      (F:=a3 m f (Set.univ:Set ℂ) u)
      h4 (b:=b) (B:=b0* (1+r)^τ) ?_ ?_
    · exact h5
    · intro s
      exact h0 s
  have hmul:
      ‖(u^analyticOrderNatAt f 0*
          a3 m f (Set.univ:Set ℂ) u)⁻¹‖
        =
      ‖(u^analyticOrderNatAt f 0)⁻¹‖ *
        ‖(a3 m f (Set.univ:Set ℂ) u)⁻¹‖ :=by
    simp [mul_inv_rev,mul_comm]
  rw [hmul]
  have :
      ‖(u^analyticOrderNatAt f 0)⁻¹‖ *
          ‖(a3 m f (Set.univ:Set ℂ) u)⁻¹‖
        ≤1*Real.exp (b0* (1+r)^τ):=
    mul_le_mul c2 dP (by positivity) (by positivity)
  simpa using this
theorem h8
    {f H:ℂ→ℂ} {ρ τ:ℝ} {m:ℕ} {Cf:ℝ}
    (hl: (m:ℝ)≤ρ) (ho:ρ<τ) (h3:τ< (m+1:ℝ))
    (hτ_nonneg:0≤τ) (e6:Differentiable ℂ f)
    (hnot:∃z:ℂ,f z≠0)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1)))
    (hsumτ:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^τ))
    (dP:∀z:ℂ, ‖f z‖ ≤Real.exp (Cf* (1+ ‖z‖)^τ))
    (er:∀z:ℂ,
      f z=
        H z*z^analyticOrderNatAt f 0*
          a3 m f (Set.univ:Set ℂ) z):
    let bt:ℝ:=
      ∑' p:a0 f (Set.univ:Set ℂ), ‖o p‖⁻¹^τ
    let b0:ℝ:=ba m τ bt
    ∀ {R r:ℝ},0<R→1≤R→R≤r→ r≤2*R→0<r→
      ∀ (smallSet:Set (a0 f (Set.univ:Set ℂ)))
        (hsmall_fin:smallSet.Finite),
        smallSet=
            {p:a0 f (Set.univ:Set ℂ) |
              ‖o p‖ ≤4*R}→
        (let small:Finset (a0 f (Set.univ:Set ℂ)):=hsmall_fin.toFinset
         let a:a0 f (Set.univ:Set ℂ)→ℝ:=
          fun p=> ‖o p‖
         r∉small.image a)→
        (let small:Finset (a0 f (Set.univ:Set ℂ)):=hsmall_fin.toFinset
         let a:a0 f (Set.univ:Set ℂ)→ℝ:=
          fun p=> ‖o p‖
         (∑p∈small,(1:ℝ)*a9.φ (r/a p))≤
          a9.Cφ* (small.card:ℝ))→
        ∀u:ℂ, ‖u‖ =r→ ‖H u‖ ≤Real.exp ((Cf+b0+10)* (1+r)^τ):=by
  classical
  intro bt b0 R r hRpos h5 hR_le_r c2 hrpos smallSet hsmall_fin
    hsmallSet hr_not_bad hr_phi u hur
  let small:Finset (a0 f (Set.univ:Set ℂ)):=hsmall_fin.toFinset
  let a:a0 f (Set.univ:Set ℂ)→ℝ:=fun p=> ‖o p‖
  let bad:Finset ℝ:=small.image a
  have ht:r∉bad:=by
    simpa [bad,small,a] using hr_not_bad
  have dr:
      f u=
        H u* (u^analyticOrderNatAt f 0*
          a3 m f (Set.univ:Set ℂ) u):=by
    simpa [mul_assoc,mul_left_comm,mul_comm] using (er u)
  have es:f u≠0:=by
    have e4:r≤4*R:=by nlinarith [c2,hRpos]
    exact iI (f:=f) e6 hnot
      (B:=4*R) (r:=r) hrpos e4 smallSet hsmall_fin hsmallSet
      (by simpa [small,a] using hr_not_bad) u hur
  have e5:
      (u^analyticOrderNatAt f 0*
        a3 m f (Set.univ:Set ℂ) u)≠0:=by
    intro h4
    have :f u=0:=by simpa [h4] using dr
    exact es this
  have hn:
      H u=
        f u/ (u^analyticOrderNatAt f 0*
          a3 m f (Set.univ:Set ℂ) u):=by
    exact eq_div_of_mul_eq e5 (Eq.symm dr)
  have hh: ‖f u‖ ≤Real.exp (Cf* (1+r)^τ):=by
    simpa [hur] using dP u
  have e3:
      ‖(u^analyticOrderNatAt f 0*
          a3 m f (Set.univ:Set ℂ) u)⁻¹‖
        ≤Real.exp (b0* (1+r)^τ):=by
    simpa [bt,b0] using
      (gQ
        (f:=f) (ρ:=ρ) (τ:=τ) (m:=m)
        hl ho h3 hτ_nonneg h_sum hsumτ
        (R:=R) (r:=r) hRpos h5 hR_le_r c2
        smallSet hsmall_fin hsmallSet
        (by simpa [small,a] using hr_not_bad)
        (by simpa [small,a,one_mul] using hr_phi)
        u hur)
  have :
      ‖H u‖ ≤
        ‖f u‖ *
          ‖(u^analyticOrderNatAt f 0*
            a3 m f (Set.univ:Set ℂ) u)⁻¹‖ :=by
    have :
        ‖H u‖ =
          ‖f u/
            (u^analyticOrderNatAt f 0*
              a3 m f (Set.univ:Set ℂ) u)‖ :=by
      simp [hn]
    simp [div_eq_mul_inv,norm_inv,this]
  have hmul:
      ‖f u‖ *
          ‖(u^analyticOrderNatAt f 0*
            a3 m f (Set.univ:Set ℂ) u)⁻¹‖
        ≤Real.exp (Cf* (1+r)^τ)*Real.exp (b0* (1+r)^τ):=
    mul_le_mul hh e3 (by positivity) (by positivity)
  have h6:
      Real.exp (Cf* (1+r)^τ)*Real.exp (b0* (1+r)^τ)
        =Real.exp ((Cf+b0)* (1+r)^τ):=by
    simp [Real.exp_add,add_mul,add_comm]
  have : ‖H u‖ ≤Real.exp ((Cf+b0)* (1+r)^τ):=
    (this.trans hmul).trans_eq h6
  have h0:
      Real.exp ((Cf+b0)* (1+r)^τ)≤
        Real.exp ((Cf+b0+10)* (1+r)^τ):=by
    refine Real.exp_le_exp.2 ?_
    have hu:0≤ (1+r)^τ:=by positivity
    nlinarith
  exact this.trans h0
theorem i6 {f H:ℂ→ℂ} {ρ τ:ℝ} {m:ℕ}
    (hB:0≤ρ) (hv: (m:ℝ)≤ρ) (dr:ρ<τ) (hl:τ< (m+1:ℝ))
    (hτ_nonneg:0≤τ) (e4:Differentiable ℂ f) (es:Differentiable ℂ H)
    (hnot:∃z:ℂ,f z≠0)
    (h_sum:Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (m+1)))
    (h4:∃C>0,∀z:ℂ,Real.log (1+ ‖f z‖)≤C* (1+ ‖z‖)^ρ)
    (h3:∀z:ℂ,
      f z=
        H z*z^analyticOrderNatAt f 0*
          a3 m f (Set.univ:Set ℂ) z):
    ∃C>0,∀z:ℂ, ‖H z‖ ≤Real.exp (C* (1+ ‖z‖)^τ):=by
  rcases h4 with ⟨Cf,bt,e5⟩
  have hsumτ:
      Summable (fun p:a0 f (Set.univ:Set ℂ)=>
        ‖o p‖⁻¹^τ):=
    cv (f:=f) (ρ:=ρ) (τ:=τ)
      hB dr e4 hnot ⟨Cf,bt,e5⟩
  let c2:ℝ:=∑' p:a0 f (Set.univ:Set ℂ), ‖o p‖⁻¹^τ
  have e6:0≤c2:=tsum_nonneg fun _=>
    Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _
  let b0:ℝ:=ba m τ c2
  have dP:0≤b0:=by
    simpa [b0] using jf (m:=m) (τ:=τ) e6
  have er:∀z:ℂ, ‖f z‖ ≤Real.exp (Cf* (1+ ‖z‖)^τ):=
    Real.jl
      (f:=f) (r:=fun z:ℂ=>1+ ‖z‖) (C:=Cf) (ρ:=ρ) (τ:=τ)
      bt.le (fun z=>by linarith [norm_nonneg z]) (le_of_lt dr) e5
  refine ⟨(Cf+b0+10)* (3:ℝ)^τ,by
    have ht:0< (3:ℝ)^τ:=by positivity
    nlinarith [bt,dP,ht], ?_⟩
  intro z
  let R:ℝ:=max ‖z‖ 1
  have hRpos:0<R:=lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hu: (1:ℝ)≤R:=le_max_right _ _
  let smallSet:Set (a0 f (Set.univ:Set ℂ)):=
    {p | ‖o p‖ ≤4*R}
  have hsmall_fin:smallSet.Finite:=by
    have :Metric.closedBall (0:ℂ) (4*R)⊆ (Set.univ:Set ℂ):=by simp
    simpa [smallSet] using
      (bb (f:=f) (U:=(Set.univ:Set ℂ))
        (B:=4*R) this)
  let small:Finset (a0 f (Set.univ:Set ℂ)):=hsmall_fin.toFinset
  let a:a0 f (Set.univ:Set ℂ)→ℝ:=fun p=> ‖o p‖
  have hh:∀p∈small,0<a p:=by
    intro p hp
    exact norm_pos_iff.2 (aN p)
  let bad:Finset ℝ:=small.image a
  rcases a9.gI
      (s:=small) (w:=fun _=> (1:ℝ)) (a:=a)
      (hw:=by intro _ _;norm_num) (ha:=hh) (bad:=bad) (R:=R) hRpos with
    ⟨r,hr_mem,hr_not_bad,hr_phi⟩
  have hR_le_r:R≤r:=le_of_lt hr_mem.1
  have e3:r≤2*R:=hr_mem.2
  have hrpos:0<r:=lt_of_lt_of_le hRpos hR_le_r
  have h0:
      ∀u:ℂ, ‖u‖ =r→ ‖H u‖ ≤Real.exp ((Cf+b0+10)* (1+r)^τ):=by
    simpa [c2,b0] using
      (h8
        (f:=f) (H:=H) (ρ:=ρ) (τ:=τ) (m:=m) (Cf:=Cf)
        hv dr hl hτ_nonneg e4 hnot h_sum hsumτ er h3
        (R:=R) (r:=r) hRpos hu hR_le_r e3 hrpos
        smallSet hsmall_fin (by rfl)
        (by simpa [small,a,bad] using hr_not_bad)
        (by simpa [small,a,one_mul,Finset.sum_const,nsmul_eq_mul] using hr_phi))
  have h6:z∈Metric.ball (0:ℂ) r:=by
    rw [Metric.mem_ball,dist_zero_right]
    exact lt_of_le_of_lt (le_max_left _ _) hr_mem.1
  have hn:
      ‖H z‖ ≤Real.exp ((Cf+b0+10)* (1+r)^τ):=by
    exact Complex.i0 es hrpos h6 h0
  have h5:1+r≤3* (1+ ‖z‖):=by
    exact Real.iB (norm_nonneg z)
      (by simpa [R] using e3)
  have ho:
      Real.exp ((Cf+b0+10)* (1+r)^τ)
        ≤Real.exp (((Cf+b0+10)* (3:ℝ)^τ)* (1+ ‖z‖)^τ):=by
    have hA:0≤ (Cf+b0+10):=by nlinarith [le_of_lt bt,dP]
    exact Real.j6 hA (by norm_num)
      (by linarith [le_of_lt hrpos]) (by positivity) hτ_nonneg h5
  simpa [mul_assoc] using hn.trans ho
theorem jr {f:ℂ→ℂ} {ρ:ℝ} (b0:0≤ρ)
    (bt:Differentiable ℂ f)
    (hnot:∃z:ℂ,f z≠0)
    (dr:∃C>0,∀z:ℂ,Real.log (1+ ‖f z‖)≤C* (1+ ‖z‖)^ρ):
    ∃ (P:Polynomial ℂ),
      P.degree≤Nat.floor ρ∧
      ∀z:ℂ,
        f z=
          Complex.exp (Polynomial.eval z P)*
            z^ (analyticOrderNatAt f 0)*
            a3 (Nat.floor ρ) f (Set.univ:Set ℂ) z:=by
  set m:ℕ:=Nat.floor ρ
  have h_sum:
      Summable (fun p:a0 f (Set.univ:Set ℂ)=>
        ‖o p‖⁻¹^ (m+1)):=by
    simpa [m] using
      (dF (f:=f) (ρ:=ρ)
        b0 bt hnot dr)
  rcases j5 (m:=m) (f:=f) bt hnot h_sum with
    ⟨H,hH_entire,hH_ne,hfactor⟩
  rcases Real.cw b0 with
    ⟨τ,hτ,hτ_lt,hτ_nonneg,hfloorτ'⟩
  have e4:Nat.floor τ=m:=by
    simpa [m] using hfloorτ'
  have e5:τ< (m+1:ℝ):=by
    simpa [m] using hτ_lt
  have e3:τ< ((m+1:ℕ):ℝ):=by
    simpa [Nat.cast_add,Nat.cast_one] using e5
  have es: (m:ℝ)≤ρ:=by
    have :=Nat.floor_le b0
    simpa [m] using this
  have c2:
      ∃C>0,∀z:ℂ, ‖H z‖ ≤Real.exp (C* (1+ ‖z‖)^τ):=
    i6 (f:=f) (H:=H) (ρ:=ρ) (τ:=τ)
      (m:=m) b0 es hτ hτ_lt hτ_nonneg bt hH_entire hnot h_sum dr hfactor
  have dP:
      ∃C>0,∀z:ℂ, ‖H z‖ ≤Real.exp (C* (1+ ‖z‖)^ (m+1)):=by
    exact Real.iU
      (f:=H) (r:=fun z:ℂ=>1+ ‖z‖)
      (fun z=>by linarith [norm_nonneg z]) e3 c2
  rcases j1 (H:=H) (n:=m+1)
      hH_entire hH_ne dP with
    ⟨P,hPn,hHP⟩
  have er:P.natDegree≤ m:=by
    have hbound:
        ∃C>0,∀z:ℂ,
          ‖Complex.exp (Polynomial.eval z P)‖ ≤Real.exp (C* (1+ ‖z‖)^τ):=by
      rcases c2 with ⟨C,e6,hC⟩
      exact ⟨C,e6,fun z=>by simpa [hHP z] using (hC z)⟩
    have :=ic hτ_nonneg P hbound
    simpa [e4] using this
  refine ⟨P, ?_, ?_⟩
  · have :P.degree≤ m:=Polynomial.degree_le_of_natDegree_le er
    simpa [m] using this
  · intro z
    have h0:H z=Complex.exp (Polynomial.eval z P):=by simpa using (hHP z)
    simpa [h0,mul_assoc,mul_left_comm,mul_comm,m] using (hfactor z)
end Complex.ab
end
end
section
noncomputable section
open Set Filter Asymptotics
open scoped Topology BigOperators
namespace Complex.ab
def b1 (ρ:ℝ) (f:ℂ→ℂ):Prop:=
    Differentiable ℂ f∧∀ε:ℝ,0<ε→
  ∃C>0,∀z:ℂ, ‖f z‖ ≤Real.exp (C* (1+ ‖z‖)^ (ρ+ε))
namespace b1
theorem differentiable {ρ:ℝ} {f:ℂ→ℂ} (h:b1 ρ f):
    Differentiable ℂ f:=
  h.1
theorem exists_bound {ρ ε:ℝ} {f:ℂ→ℂ} (h:b1 ρ f)
    (hε:0<ε):
    ∃C>0,∀z:ℂ, ‖f z‖ ≤Real.exp (C* (1+ ‖z‖)^ (ρ+ε)):=
  h.2 ε hε
theorem cH {ρ τ:ℝ} {f:ℂ→ℂ} (h:b1 ρ f)
    (c2:ρ<τ) (hτ_nonneg:0≤τ):
    ∃C'>0,∀z:ℂ,Real.log (1+ ‖f z‖)≤C'* (1+ ‖z‖)^τ:=by
  rcases h.exists_bound (sub_pos.2 c2) with ⟨C,b0,hC⟩
  have bt:∀z:ℂ, ‖f z‖ ≤Real.exp (C* (1+ ‖z‖)^τ):=by
    intro z
    simpa [sub_add_cancel] using (hC z)
  exact Real.dZ (f:=f)
    (r:=fun z:ℂ=>1+ ‖z‖) b0 hτ_nonneg
    (fun z=>by linarith [norm_nonneg z]) bt
theorem ig {ρ:ℝ} {f:ℂ→ℂ}
    (h:b1 ρ f) (c2:0≤ρ) (hnot:∃z:ℂ,f z≠0):
    Summable (fun p:a0 f (Set.univ:Set ℂ)=>
      ‖o p‖⁻¹^ (Nat.floor ρ+1)):=by
  rcases Real.cw c2 with
    ⟨τ,hτ,_hτ_lt,hτ_nonneg,hfloorτ⟩
  have b0:
      ∃C'>0,∀z:ℂ,Real.log (1+ ‖f z‖)≤C'* (1+ ‖z‖)^τ:=
    h.cH hτ hτ_nonneg
  have bt:=
    dF
      (f:=f) (ρ:=τ) hτ_nonneg h.differentiable hnot b0
  simpa [hfloorτ] using bt
end b1
theorem jt {f:ℂ→ℂ} {ρ:ℝ} (dP:0≤ρ)
    (hnot:∃z:ℂ,f z≠0)
    (bt:b1 ρ f):
    ∃ (P:Polynomial ℂ),
      P.degree≤Nat.floor ρ∧
      ∀z:ℂ,
        f z=
          Complex.exp (Polynomial.eval z P)*
            z^ (analyticOrderNatAt f 0)*
            a3 (Nat.floor ρ) f (Set.univ:Set ℂ) z:=by
  classical
  let dr:Differentiable ℂ f:=bt.differentiable
  set m:ℕ:=Nat.floor ρ
  rcases Real.cw dP with
    ⟨τ,hτ,hτ_lt,hτ_nonneg,hfloorτ'⟩
  have b0:Nat.floor τ=m:=by
    simpa [m] using hfloorτ'
  have c2:
      ∃C'>0,∀z:ℂ,Real.log (1+ ‖f z‖)≤C'* (1+ ‖z‖)^τ:=
    bt.cH hτ hτ_nonneg
  rcases jr (f:=f) (ρ:=τ) hτ_nonneg
      dr hnot c2 with
    ⟨P,hdeg,hfac⟩
  refine ⟨P, ?_, ?_⟩
  · simpa [m,b0] using hdeg
  · intro z
    simpa [m,b0] using hfac z
end Complex.ab
end
end
section
namespace Polynomial
theorem kY (P:ℂ[X]) (z:ℂ):
    logDeriv (fun w:ℂ=>Complex.exp (Polynomial.eval w P)) z=
      Polynomial.eval z P.derivative:=by
  have b0:
      deriv (fun w:ℂ=>Complex.exp (Polynomial.eval w P)) z=
        Complex.exp (Polynomial.eval z P)*Polynomial.eval z P.derivative:=by
    simpa [Function.comp_def,mul_comm] using
      ((Complex.hasDerivAt_exp (Polynomial.eval z P)).comp z (P.hasDerivAt z)).deriv
  rw [logDeriv_apply,b0]
  field_simp [Complex.exp_ne_zero (Polynomial.eval z P)]
end Polynomial
end
section
namespace a1.a2.d6
open Complex.ab
variable {f:ℂ→ℂ}
lemma eV (hf:Differentiable ℂ f) (p:a0 f Set.univ):
    f (o p)=0:=by
  have h:=dR p
  rw [bn hf] at h
  exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (by exact_mod_cast h)
noncomputable def eY (hf:Differentiable ℂ f) (p:a0 f Set.univ):
    {ρ:ℂ//f ρ=0}:=
  ⟨o p,eV hf p⟩
lemma eC {E:Type*} [NormedAddCommGroup E]
    (hf:Differentiable ℂ f) (dr:f 0≠0) (g:ℂ→E) {a:E}
    (h:HasSum (fun p:a0 f Set.univ=>g (o p)) a):
    HasSum (fun ρ: {ρ:ℂ//f ρ=0}=>analyticOrderNatAt f ρ•g ρ) a:=by
  classical
  set π:=eY hf
  have h':=(Equiv.sigmaFiberEquiv π).hasSum_iff.mpr h
  refine h'.sigma fun ρ=> ?_
  have b0:∀p,π p=ρ↔p∈a8 f (ρ:ℂ):=by
    intro p
    rw [aA]
    simp [π,eY,Subtype.ext_iff]
  let _:Fintype {p//π p=ρ}:=
    Fintype.subtype (a8 f (ρ:ℂ)) (fun p=> (b0 p).symm)
  have c2: (ρ:ℂ)≠0:=fun h0=>dr (by simpa [h0] using ρ.2)
  have bt:Fintype.card {p//π p=ρ}=analyticOrderNatAt f ρ:=by
    rw [←cu hf c2]
    exact Fintype.card_of_subtype _ (fun p=> (b0 p).symm)
  have hc:∀c: {p//π p=ρ},
      g (o ((Equiv.sigmaFiberEquiv π) ⟨ρ,c⟩))=g ρ:=by
    intro c
    have :o c.1=ρ:=congrArg Subtype.val c.2
    simp [Equiv.sigmaFiberEquiv_apply,this]
  simp only [Function.comp_def,hc]
  rw [←bt]
  convert hasSum_fintype (fun _: {p//π p=ρ}=>g ρ) using 1
  simp
lemma jI (hf:Differentiable ℂ f) (c2:f 0≠0)
    (b0:∃C:ℝ,∀z:ℂ, ‖f z‖ ≤C*Real.exp (C* ‖z‖ *Real.log (‖z‖ +2))):
    b1 1 f:=by
  obtain ⟨C,hC⟩:=b0
  have bt:0<C:=by
    have h0:=hC 0
    simp only [norm_zero,mul_zero,zero_mul,Real.exp_zero,mul_one] at h0
    exact lt_of_lt_of_le (norm_pos_iff.2 c2) h0
  refine ⟨hf,fun ε hε=> ?_⟩
  refine ⟨|Real.log C| +C* (1+1/ε)+1,by positivity,fun z=> ?_⟩
  set r:= ‖z‖
  have hr:0≤r:=norm_nonneg z
  have h1:1≤1+r:=by linarith
  set Y:=(1+r)^ ((1:ℝ)+ε)
  have hA:1+r≤Y:=Real.self_le_rpow_of_one_le h1 (by linarith)
  have hB:1≤Y:=le_trans h1 hA
  have dr:Real.log (r+2)≤1+ (1+r)^ε/ε:=by
    have h4:Real.log (r+2)≤Real.log 2+Real.log (1+r):=by
      rw [←Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) (by nlinarith)
    have h2:Real.log 2≤1:=by have :=Real.log_two_lt_d9;linarith
    have h3:=Real.log_le_rpow_div (by linarith : (0:ℝ)≤1+r) hε
    linarith
  have hmul: (1+r)* (1+r)^ε=Y:=by
    simp only [Y]
    rw [Real.rpow_add (by linarith),Real.rpow_one]
  have e1:Real.log C≤ |Real.log C| *Y:=
    le_trans (le_abs_self _) (le_mul_of_one_le_right (abs_nonneg _) hB)
  have e2:C*r*Real.log (r+2)≤C* (1+1/ε)*Y:=by
    calc C*r*Real.log (r+2)≤C* (1+r)* (1+ (1+r)^ε/ε):=by
          gcongr
          · exact Real.log_nonneg (by linarith)
          · linarith
      _=C* ((1+r)+ ((1+r)* (1+r)^ε)/ε):=by ring
      _=C* ((1+r)+Y/ε):=by rw [hmul]
      _≤C* (Y+Y/ε):=by gcongr
      _=C* (1+1/ε)*Y:=by ring
  calc ‖f z‖ ≤C*Real.exp (C*r*Real.log (r+2)):=hC z
    _=Real.exp (Real.log C+C*r*Real.log (r+2)):=by
      rw [Real.exp_add,Real.exp_log bt]
    _≤Real.exp ((|Real.log C| +C* (1+1/ε)+1)*Y):=by
      gcongr
      have : (|Real.log C| +C* (1+1/ε)+1)*Y
          = |Real.log C| *Y+C* (1+1/ε)*Y+Y:=by ring
      rw [this]
      linarith
end a1.a2.d6
end
section
namespace a1.a2
open Complex.ab d6
theorem c0 {f:ℂ→ℂ} (hf:Differentiable ℂ f) (b0:f 0≠0)
    (e3:∃C:ℝ,∀z:ℂ, ‖f z‖ ≤C*Real.exp (C* ‖z‖ *Real.log (‖z‖ +2))):
    (∀ε:ℝ,0<ε→Summable fun ρ: {ρ:ℂ//f ρ=0}=>
        (analyticOrderNatAt f ρ:ℝ)/ ‖(ρ:ℂ)‖ ^ (1+ε))∧
    ∃b:ℂ,∀z:ℂ,f z≠0→
      Summable (fun ρ: {ρ:ℂ//f ρ=0}=>
        (analyticOrderNatAt f ρ:ℂ)* (1/ (z-ρ)+1/ρ))∧
      deriv f z/f z=b+∑' ρ: {ρ:ℂ//f ρ=0},
        (analyticOrderNatAt f ρ:ℂ)* (1/ (z-ρ)+1/ρ):=by
  have c2:=jI hf b0 e3
  have hnot:∃z,f z≠0:=⟨0,b0⟩
  have bt:Summable (fun p:a0 f Set.univ=>
      ‖o p‖⁻¹^ (2:ℕ)):=by
    simpa [Nat.floor_one] using c2.ig (by norm_num) hnot
  constructor
  · intro ε hε
    obtain ⟨C',h3,es⟩:=
      c2.cH (τ:=1+ε/2) (by linarith) (by linarith)
    have hs:=cv (τ:=1+ε)
      (by linarith) (by linarith) hf hnot ⟨C',h3,es⟩
    have hW:=eC hf b0 (fun x:ℂ=> ‖x‖⁻¹^ (1+ε)) hs.hasSum
    refine hW.summable.congr fun ρ=> ?_
    simp [nsmul_eq_mul,Real.inv_rpow (norm_nonneg _),div_eq_mul_inv]
  · obtain ⟨P,e5,e6⟩:=
      jt (by norm_num : (0:ℝ)≤1) hnot c2
    refine ⟨P.coeff 1,fun z hz=> ?_⟩
    have dr:∀p:a0 f Set.univ,z≠o p:=
      fun p h=>hz (h▸eV hf p)
    have hS:=dy bt dr
    have hW:=eC hf b0 (fun x:ℂ=>1/ (z-x)+1/x) hS.hasSum
    simp only [nsmul_eq_mul] at hW
    refine ⟨hW.summable, ?_⟩
    rw [hW.tsum_eq]
    have h0:analyticOrderNatAt f 0=0:=by
      by_contra h
      exact b0 (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
    set G:ℂ→ℂ:=a3 1 f Set.univ with hG
    have er:f=fun w=>Complex.exp (Polynomial.eval w P)*G w:=by
      funext w
      simpa [h0,G,Nat.floor_one] using e6 w
    have dP:DifferentiableAt ℂ (fun w:ℂ=>Complex.exp (Polynomial.eval w P)) z:=
      (P.differentiable.differentiableAt (x:=z)).cexp
    have h4:G z≠0:=dQ 1 f bt dr
    have h5:DifferentiableAt ℂ G z:=iC 1 f bt z
    have h6:Polynomial.eval z P.derivative=P.coeff 1:=by
      have e4:P.degree≤1:=by simpa [Nat.floor_one] using e5
      rw [Polynomial.eq_X_add_C_of_degree_le_one e4]
      simp
    have hL:logDeriv f z=logDeriv (fun w:ℂ=>Complex.exp (Polynomial.eval w P)*G w) z:=by
      conv_lhs=>rw [er]
    rw [←logDeriv_apply,hL,logDeriv_mul (f:=fun w:ℂ=>Complex.exp (Polynomial.eval w P)) (g:=G) z
        (Complex.exp_ne_zero _) h4 dP h5,
      Polynomial.kY,h6,
      gG bt dr]
end a1.a2
end
section
open Complex MeasureTheory Set
namespace a1.a2.aK
noncomputable def cesaro (t:ℝ):ℂ:=((max 0 (1-t):ℝ):ℂ)
lemma l0:Continuous cesaro:=by
  unfold cesaro;fun_prop
lemma eA {t:ℝ} (ht:t∈Ioi (0:ℝ)):
    cesaro t=indicator (Ioc 0 1) (fun _=>1:ℝ→ℂ) t
      -indicator (Ioc 0 1) (fun t=> (t:ℂ)^ (1:ℂ):ℝ→ℂ) t:=by
  simp only [mem_Ioi] at ht
  unfold cesaro
  by_cases h1:t≤1
  · have hm:t∈Ioc (0:ℝ) 1:=⟨ht,h1⟩
    rw [indicator_of_mem hm,indicator_of_mem hm,cpow_one,max_eq_right (by linarith)]
    push_cast;ring
  · have hm:t∉Ioc (0:ℝ) 1:=fun h=>h1 h.2
    rw [indicator_of_notMem hm,indicator_of_notMem hm,max_eq_left (by linarith)]
    simp
lemma ew {s:ℂ} (hs:0<s.re):HasMellin cesaro s (1/ (s* (s+1))):=by
  have h1:=hasMellin_one_Ioc hs
  have h2:=hasMellin_cpow_Ioc (1:ℂ) (s:=s) (by simp;linarith)
  have h:=hasMellin_sub h1.1 h2.1
  rw [h1.2,h2.2] at h
  have bt:s≠0:=by rintro rfl;simp at hs
  have c2:s+1≠0:=by
    intro h;have :=congrArg Complex.re h;simp at this;linarith
  have b0:1/s-1/ (s+1)=1/ (s* (s+1)):=by field_simp;ring
  rw [b0] at h
  refine ⟨?_, ?_⟩
  · have :=h.1
    unfold MellinConvergent at this⊢
    refine this.congr_fun (fun t ht=> ?_) measurableSet_Ioi
    simp only [eA ht]
  · rw [←h.2]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht=> ?_)
    simp only [eA ht]
lemma denom_ne_zero (c:ℝ) (hc:0<c) (t:ℝ):
    ((c:ℂ)+t*I)* ((c:ℂ)+t*I+1)≠0:=by
  have h0: ((c:ℂ)+t*I)≠0:=by
    intro h;have :=congrArg Complex.re h;simp at this;linarith
  have h1: ((c:ℂ)+t*I+1)≠0:=by
    intro h;have :=congrArg Complex.re h;simp at this;linarith
  exact mul_ne_zero h0 h1
lemma l7 (c:ℝ) (hc:0<c) (t:ℝ):
    min (c^2) 1* (1+t^2)≤ ‖((c:ℂ)+t*I)* ((c:ℂ)+t*I+1)‖ :=by
  have hs: ‖(c:ℂ)+t*I‖ ^2=c^2+t^2:=by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply];simp;ring
  have bt: ‖(c:ℂ)+t*I‖ ^2≤ ‖(c:ℂ)+t*I+1‖ ^2:=by
    rw [hs,←Complex.normSq_eq_norm_sq,Complex.normSq_apply];simp;nlinarith
  have b0: ‖(c:ℂ)+t*I‖ ≤ ‖(c:ℂ)+t*I+1‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 bt
  rw [norm_mul]
  calc min (c^2) 1* (1+t^2)≤c^2+t^2:=by
        rcases le_total (c^2) 1 with h | h
        · rw [min_eq_left h];nlinarith [sq_nonneg t]
        · rw [min_eq_right h];linarith
    _= ‖(c:ℂ)+t*I‖ * ‖(c:ℂ)+t*I‖ :=by rw [←hs];ring
    _≤_:=mul_le_mul_of_nonneg_left b0 (norm_nonneg _)
lemma ke (c:ℝ) (hc:0<c):
    Continuous fun t:ℝ=>1/ (((c:ℂ)+t*I)* ((c:ℂ)+t*I+1)):=
  by
  have h1:Continuous fun t:ℝ=> ((c:ℂ)+t*I)* ((c:ℂ)+t*I+1):=by
    have h0:Continuous fun t:ℝ=> (c:ℂ)+t*I:=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    exact h0.mul (h0.add continuous_const)
  exact Continuous.div (f:=fun _=> (1:ℂ)) continuous_const h1 (denom_ne_zero c hc)
lemma cJ (c:ℝ) (hc:0<c):
    Integrable fun t:ℝ=>1/ (((c:ℂ)+t*I)* ((c:ℂ)+t*I+1)):=by
  have hm:0< min (c^2) 1:=lt_min (by positivity) one_pos
  refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul (min (c^2) 1)⁻¹)
    (ke c hc).aestronglyMeasurable (Filter.Eventually.of_forall fun t=> ?_)
  rw [norm_div,norm_one]
  have h:=l7 c hc t
  have b0:0< min (c^2) 1* (1+t^2):=by positivity
  calc 1/ ‖((c:ℂ)+t*I)* ((c:ℂ)+t*I+1)‖ ≤1/ (min (c^2) 1* (1+t^2)):=
        one_div_le_one_div_of_le b0 h
    _=(min (c^2) 1)⁻¹* (1+t^2)⁻¹:=by rw [one_div,mul_inv]
theorem eE (y c:ℝ) (hy:0<y) (hc:0<c):
    (1/ (2*Real.pi):ℂ)*∫t:ℝ,
      (y:ℂ)^ ((c:ℂ)+t*I)/ (((c:ℂ)+t*I)* ((c:ℂ)+t*I+1))
      =(max 0 (1-1/y):ℝ):=by
  have b0:∀t:ℝ,mellin cesaro ((c:ℂ)+t*I)
      =1/ (((c:ℂ)+t*I)* ((c:ℂ)+t*I+1)):=fun t=>
    (ew (s:=(c:ℂ)+t*I) (by simpa using hc)).2
  have bt:MellinConvergent cesaro (c:ℂ):=(ew (by simpa using hc)).1
  have c2:VerticalIntegrable (mellin cesaro) c:=by
    unfold VerticalIntegrable
    simp_rw [b0]
    exact cJ c hc
  have hinv:=mellinInv_mellin_eq (E:=ℂ) c cesaro (x:=1/y) (by positivity) bt c2
    l0.continuousAt
  have hint: (∫t:ℝ,
      (y:ℂ)^ ((c:ℂ)+t*I)/ (((c:ℂ)+t*I)* ((c:ℂ)+t*I+1)))
      =∫t:ℝ,(((1/y:ℝ)):ℂ)^ (-((c:ℂ)+t*I))•mellin cesaro ((c:ℂ)+t*I):=by
    congr 1
    funext t
    rw [b0 t,smul_eq_mul,ofReal_div,ofReal_one,one_div (y:ℂ),
      inv_cpow_ofReal_nonneg hy.le,cpow_neg,inv_inv]
    ring
  rw [hint]
  unfold mellinInv at hinv
  rw [Complex.real_smul] at hinv
  have h2: ((1/ (2*Real.pi):ℝ):ℂ)=1/ (2* (Real.pi:ℂ)):=by push_cast;ring
  rw [h2] at hinv
  exact hinv
end a1.a2.aK
end
section
open Complex MeasureTheory Set Filter
namespace a1.a2.aK
theorem eL (y c:ℝ) (hy:0<y) (hc:0<c):
    ∫t:ℝ,(y:ℂ)^ ((c:ℂ)+t*I)/ (((c:ℂ)+t*I)* ((c:ℂ)+t*I+1))
      =2*Real.pi* (if 1≤y then 1-1/y else 0):=by
  have h:=eE y c hy hc
  have b0: (2* (Real.pi:ℂ))≠0:=by
    have :=Real.pi_pos;exact mul_ne_zero two_ne_zero (ofReal_ne_zero.2 this.ne')
  have h': (∫t:ℝ,(y:ℂ)^ ((c:ℂ)+t*I)/ (((c:ℂ)+t*I)* ((c:ℂ)+t*I+1)))
      =2*Real.pi* ((max 0 (1-1/y):ℝ):ℂ):=by
    rw [←h,←mul_assoc,mul_one_div_cancel b0,one_mul]
  rw [h']
  congr 1
  split_ifs with h1
  · rw [max_eq_right (by rw [sub_nonneg,div_le_one hy];exact h1)]
  · rw [max_eq_left (by
      rw [sub_nonpos,le_div_iff₀ hy];linarith)]
noncomputable def K (c y t:ℝ):ℂ:=
  (y:ℂ)^ ((c:ℂ)+t*I)/ (((c:ℂ)+t*I)* ((c:ℂ)+t*I+1))
lemma f5 (c y t:ℝ) (hy:0<y):
    ‖K c y t‖ =y^c* ‖1/ (((c:ℂ)+t*I)* ((c:ℂ)+t*I+1))‖ :=by
  unfold K
  rw [div_eq_mul_one_div,norm_mul,norm_cpow_eq_rpow_re_of_pos hy]
  simp
lemma eW (c y:ℝ) (hc:0<c) (hy:0<y):Integrable (K c y):=by
  have b0:Continuous (K c y):=by
    unfold K
    have h0:Continuous fun t:ℝ=> (c:ℂ)+t*I:=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    have h1:Continuous fun t:ℝ=> ((c:ℂ)+t*I)* ((c:ℂ)+t*I+1):=
      h0.mul (h0.add continuous_const)
    exact (h0.const_cpow (Or.inl (ofReal_ne_zero.2 hy.ne'))).div h1 (denom_ne_zero c hc)
  refine Integrable.mono' ((cJ c hc).norm.const_mul (y^c))
    b0.aestronglyMeasurable (Eventually.of_forall fun t=> ?_)
  rw [f5 c y t hy]
lemma lv (c y:ℝ) (hy:0<y):
    ∫t:ℝ, ‖K c y t‖ =y^c*∫t:ℝ, ‖1/ (((c:ℂ)+t*I)* ((c:ℂ)+t*I+1))‖ :=by
  simp_rw [f5 c y _ hy]
  rw [integral_const_mul]
lemma lh (a:ℕ→ℂ) (c t:ℝ) (N n:ℕ) (hN:1≤N):
    LSeries.term a ((c:ℂ)+t*I) n* ((N:ℂ)^ ((c:ℂ)+t*I)
        / (((c:ℂ)+t*I)* ((c:ℂ)+t*I+1)))
      =if n=0 then 0 else a n*K c ((N:ℝ)/n) t:=by
  rw [LSeries.term_def]
  split_ifs with hn
  · simp
  · unfold K
    have b0: (0:ℝ)<n:=Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have bt: (n:ℂ)^ ((c:ℂ)+t*I)≠0:=by
      rw [cpow_ne_zero_iff];left;exact_mod_cast hn
    rw [ofReal_div,div_eq_mul_inv ((N:ℝ):ℂ),←ofReal_inv,mul_cpow_ofReal_nonneg
      (by positivity) (by positivity),ofReal_inv,inv_cpow_ofReal_nonneg b0.le,ofReal_natCast,
      ofReal_natCast]
    field_simp
theorem kN (a:ℕ→ℂ) (c:ℝ) (hc:0<c)
    (ha:Summable fun n:ℕ=> ‖a n‖ / (n:ℝ)^c) (N:ℕ) (hN:1≤N):
    ∑n∈Finset.Ioo 0 N,a n* (1- (n:ℂ)/N)
      =(1/ (2*Real.pi))*∫t:ℝ,LSeries a ((c:ℂ)+t*I)* (N:ℂ)^ ((c:ℂ)+t*I)
          / (((c:ℂ)+t*I)* ((c:ℂ)+t*I+1)):=by
  set C:=∫t:ℝ, ‖1/ (((c:ℂ)+t*I)* ((c:ℂ)+t*I+1))‖ with hC
  have es:0≤C:=integral_nonneg fun _=>norm_nonneg _
  have c2: (0:ℝ)<N:=by exact_mod_cast hN
  have bt:∀n:ℕ,n≠0→ (0:ℝ)< (N:ℝ)/n:=fun n hn=>
    div_pos c2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  let G:ℕ→ℝ→ℂ:=fun n t=>if n=0 then 0 else a n*K c ((N:ℝ)/n) t
  have dP:∀n,Integrable (G n):=by
    intro n
    by_cases hn:n=0
    · simp only [G,hn,↓reduceIte];exact integrable_zero _ _ _
    · simp only [G,hn,↓reduceIte];exact (eW c _ hc (bt n hn)).const_mul _
  have dr:∀n,∫t, ‖G n t‖ =if n=0 then 0 else ‖a n‖ * (((N:ℝ)/n)^c*C):=by
    intro n
    by_cases hn:n=0
    · simp [G,hn]
    · simp only [G,hn,↓reduceIte,norm_mul]
      rw [integral_const_mul,lv c _ (bt n hn)]
  have hsum:Summable fun n=>∫t, ‖G n t‖ :=by
    refine Summable.of_nonneg_of_le (fun n=>integral_nonneg fun _=>norm_nonneg _)
      (fun n=> ?_) (ha.mul_left ((N:ℝ)^c*C))
    rw [dr]
    split_ifs with hn
    · have :0≤ ‖a n‖ / (n:ℝ)^c:=div_nonneg (norm_nonneg _) (by positivity)
      positivity
    · rw [Real.div_rpow c2.le (Nat.cast_nonneg n)]
      apply le_of_eq
      ring
  have e4: (fun t:ℝ=>LSeries a ((c:ℂ)+t*I)* (N:ℂ)^ ((c:ℂ)+t*I)
        / (((c:ℂ)+t*I)* ((c:ℂ)+t*I+1)))=fun t=>∑' n,G n t:=by
    funext t
    rw [mul_div_assoc,LSeries,←tsum_mul_right]
    congr 1
    funext n
    exact lh a c t N n hN
  have e3:∀n,∫t,G n t=if n=0 then 0 else
      a n* (2*Real.pi* ((if 1≤ (N:ℝ)/n then 1-1/ ((N:ℝ)/n) else 0:ℝ):ℂ)):=by
    intro n
    by_cases hn:n=0
    · simp [G,hn]
    · simp only [G,hn,↓reduceIte]
      rw [integral_const_mul]
      unfold K
      rw [eL _ c (bt n hn) hc]
  rw [e4,←integral_tsum_of_summable_integral_norm dP hsum]
  simp_rw [e3]
  rw [tsum_eq_sum (s:=Finset.Ioo 0 N),Finset.mul_sum]
  · refine Finset.sum_congr rfl fun n hn=> ?_
    rw [Finset.mem_Ioo] at hn
    have b0:n≠0:=by omega
    have hle:1≤ (N:ℝ)/n:=by
      rw [one_le_div (Nat.cast_pos.2 (by omega))];exact_mod_cast hn.2.le
    simp only [b0,hle,↓reduceIte]
    have h3: (Real.pi:ℂ)≠0:=ofReal_ne_zero.2 Real.pi_pos.ne'
    have h0: (n:ℂ)≠0:=by exact_mod_cast b0
    have e5: (N:ℂ)≠0:=by exact_mod_cast (show N≠0 by omega)
    push_cast
    field_simp
  · intro n hn
    rw [Finset.mem_Ioo] at hn
    by_cases b0:n=0
    · simp [b0]
    · simp only [b0,↓reduceIte]
      have er:N≤n:=by omega
      rcases eq_or_lt_of_le er with h | h
      · subst h
        have e5: ((N:ℝ):ℂ)≠0:=by exact_mod_cast b0
        simp [div_self (show (N:ℝ)≠0 by exact_mod_cast b0)]
      · have e6:¬1≤ (N:ℝ)/n:=by
          rw [not_le,div_lt_one (Nat.cast_pos.2 (by omega))];exact_mod_cast h
        simp [e6]
end a1.a2.aK
end
section
open Complex MeasureTheory Set Filter Topology
namespace a1.a2.aK
noncomputable def b3 (w:ℂ) (t:ℝ):ℂ:=
  (t:ℂ)^ (-w)/ (w* (w+1))-1/w+ (t:ℂ)/ (1+w)
noncomputable def aJ (w:ℂ) (t:ℝ):ℂ:=if t≤1 then b3 w t else 0
lemma ll (w:ℂ) (bt:w≠0) (b0:w≠-1):b3 w 1=0:=by
  have h1:w+1≠0:=fun h=>b0 (eq_neg_of_add_eq_zero_left h)
  have h2:1+w≠0:=by rwa [add_comm]
  unfold b3
  simp only [ofReal_one,one_cpow]
  field_simp
  ring
lemma ez (w:ℂ) {t:ℝ} (ht:t∈Ioi (0:ℝ)):
    aJ w t=(1/ (w* (w+1)))•indicator (Ioc 0 1) (fun t=> (t:ℂ)^ (-w):ℝ→ℂ) t
      - (1/w)•indicator (Ioc 0 1) (fun _=>1:ℝ→ℂ) t
      + (1/ (1+w))•indicator (Ioc 0 1) (fun t=> (t:ℂ)^ (1:ℂ):ℝ→ℂ) t:=by
  simp only [mem_Ioi] at ht
  unfold aJ b3
  by_cases h1:t≤1
  · have hm:t∈Ioc (0:ℝ) 1:=⟨ht,h1⟩
    simp only [h1,↓reduceIte]
    rw [indicator_of_mem hm,indicator_of_mem hm,indicator_of_mem hm,cpow_one]
    simp only [smul_eq_mul]
    ring
  · have hm:t∉Ioc (0:ℝ) 1:=fun h=>h1 h.2
    simp only [h1,↓reduceIte]
    rw [indicator_of_notMem hm,indicator_of_notMem hm,indicator_of_notMem hm]
    simp
lemma ey {s w:ℂ} (hs:0<s.re) (es:w.re<s.re) (h0:w≠0)
    (e3:w≠-1):HasMellin (aJ w) s (1/ ((s-w)*s* (s+1))):=by
  have hA:=hasMellin_cpow_Ioc (-w) (s:=s) (by simp;linarith)
  have hB:=hasMellin_one_Ioc hs
  have hC:=hasMellin_cpow_Ioc (1:ℂ) (s:=s) (by simp;linarith)
  have b0:=hasMellin_const_smul hA.1 (1/ (w* (w+1)))
  have c2:=hasMellin_const_smul hB.1 (1/w)
  have dr:=hasMellin_const_smul hC.1 (1/ (1+w))
  have bt:=hasMellin_sub b0.1 c2.1
  have h:=hasMellin_add bt.1 dr.1
  rw [bt.2,b0.2,c2.2,dr.2,hA.2,hB.2,hC.2] at h
  have e6:s≠0:=by rintro rfl;simp at hs
  have er:s+1≠0:=by
    intro h;have :=congrArg Complex.re h;simp at this;linarith
  have e5:s-w≠0:=by
    intro h;have :=congrArg Complex.re h;simp at this;linarith
  have e4:s+-w≠0:=by rwa [←sub_eq_add_neg]
  have h1:w+1≠0:=fun h=>e3 (eq_neg_of_add_eq_zero_left h)
  have h2:1+w≠0:=by rwa [add_comm]
  have dP: (1/ (w* (w+1)))• (1/ (s+-w))- (1/w)• (1/s)
      + (1/ (1+w))• (1/ (s+1))=1/ ((s-w)*s* (s+1)):=by
    simp only [smul_eq_mul,←sub_eq_add_neg]
    field_simp
    ring
  rw [dP] at h
  refine ⟨?_, ?_⟩
  · have :=h.1
    unfold MellinConvergent at this⊢
    refine this.congr_fun (fun t ht=> ?_) measurableSet_Ioi
    simp only [ez w ht]
  · rw [←h.2]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht=> ?_)
    simp only [ez w ht]
lemma kn (w:ℂ) (dP:w≠0) (e3:w≠-1) {x₀:ℝ} (e4:0<x₀):
    ContinuousAt (aJ w) x₀:=by
  set a:=min (x₀/2) (1/2) with ha
  have b0:0<a:=lt_min (by positivity) (by norm_num)
  have bt:a≤1:=(min_le_right _ _).trans (by norm_num)
  have c2:a<x₀:=(min_le_left _ _).trans_lt (by linarith)
  let g:ℝ→ℂ:=fun t=>if t≤1 then b3 w (max t a) else 0
  have hE:Continuous fun t:ℝ=>b3 w (max t a):=by
    have hm:Continuous fun t:ℝ=>max t a:=continuous_id.max continuous_const
    have hpow:Continuous fun t:ℝ=> ((max t a:ℝ):ℂ)^ (-w):=by
      refine continuous_iff_continuousAt.2 fun t=> ?_
      refine ContinuousAt.cpow (continuous_ofReal.comp hm).continuousAt continuousAt_const ?_
      exact ofReal_mem_slitPlane.2 (lt_of_lt_of_le b0 (le_max_right _ _))
    unfold b3
    exact ((hpow.div_const _).sub continuous_const).add
      ((continuous_ofReal.comp hm).div_const _)
  have hg:Continuous g:=by
    refine continuous_if_le continuous_id continuous_const hE.continuousOn
      continuous_const.continuousOn (fun t ht=> ?_)
    rw [ht,max_eq_left bt]
    exact ll w dP e3
  have dr:g=ᶠ[𝓝 x₀] aJ w:=by
    filter_upwards [Ioi_mem_nhds c2] with t ht
    simp only [g,aJ,max_eq_left (le_of_lt (mem_Ioi.1 ht))]
  exact hg.continuousAt.congr dr
lemma k7 (c:ℝ) (hc:0<c) (w:ℂ) (hw:w.re<c):
    Integrable fun t:ℝ=>
      1/ (((c:ℂ)+t*I-w)* ((c:ℂ)+t*I)* ((c:ℂ)+t*I+1)):=by
  have dr:0<c-w.re:=by linarith
  have c2:∀t:ℝ,((c:ℂ)+t*I-w)≠0:=by
    intro t h;have :=congrArg Complex.re h;simp at this;linarith
  have b0:Continuous fun t:ℝ=>
      1/ (((c:ℂ)+t*I-w)* ((c:ℂ)+t*I)* ((c:ℂ)+t*I+1)):=by
    have h0:Continuous fun t:ℝ=> (c:ℂ)+t*I:=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    have h1:Continuous fun t:ℝ=>
        ((c:ℂ)+t*I-w)* ((c:ℂ)+t*I)* ((c:ℂ)+t*I+1):=
      ((h0.sub continuous_const).mul h0).mul (h0.add continuous_const)
    refine Continuous.div (f:=fun _=> (1:ℂ)) continuous_const h1 (fun t=> ?_)
    rw [mul_assoc]
    exact mul_ne_zero (c2 t) (denom_ne_zero c hc t)
  refine Integrable.mono' ((cJ c hc).norm.const_mul (c-w.re)⁻¹)
    b0.aestronglyMeasurable (Eventually.of_forall fun t=> ?_)
  have bt:c-w.re≤ ‖(c:ℂ)+t*I-w‖ :=by
    have :=re_le_norm ((c:ℂ)+t*I-w);simpa using this
  rw [mul_assoc,norm_div,norm_div,norm_one,norm_mul]
  rw [←one_div_mul_one_div,←one_div (c-w.re)]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le dr bt)
    (one_div_nonneg.2 (norm_nonneg _))
theorem kq (x c:ℝ) (hx:1≤x) (hc:0<c) (w:ℂ) (hw:w.re<c)
    (b0:w≠0) (bt:w≠-1):
    (1/ (2*Real.pi):ℂ)*∫t:ℝ,
      (x:ℂ)^ ((c:ℂ)+t*I)/
        (((c:ℂ)+t*I-w)* ((c:ℂ)+t*I)* ((c:ℂ)+t*I+1))
      =(x:ℂ)^w/ (w* (w+1))-1/w+ (x:ℂ)^ (-1:ℂ)/ (1+w):=by
  have c2:0<x:=by linarith
  have dr:∀t:ℝ,mellin (aJ w) ((c:ℂ)+t*I)
      =1/ (((c:ℂ)+t*I-w)* ((c:ℂ)+t*I)* ((c:ℂ)+t*I+1)):=fun t=>
    (ey (s:=(c:ℂ)+t*I) (by simpa using hc) (by simpa using hw) b0 bt).2
  have dP:MellinConvergent (aJ w) (c:ℂ):=
    (ey (by simpa using hc) (by simpa using hw) b0 bt).1
  have e3:VerticalIntegrable (mellin (aJ w)) c:=by
    unfold VerticalIntegrable
    simp_rw [dr]
    exact k7 c hc w hw
  have hinv:=mellinInv_mellin_eq (E:=ℂ) c (aJ w) (x:=1/x) (by positivity) dP e3
    (kn w b0 bt (by positivity))
  have hint: (∫t:ℝ,(x:ℂ)^ ((c:ℂ)+t*I)/
        (((c:ℂ)+t*I-w)* ((c:ℂ)+t*I)* ((c:ℂ)+t*I+1)))
      =∫t:ℝ,(((1/x:ℝ)):ℂ)^ (-((c:ℂ)+t*I))•mellin (aJ w) ((c:ℂ)+t*I):=by
    congr 1
    funext t
    rw [dr t,smul_eq_mul,ofReal_div,ofReal_one,one_div (x:ℂ),
      inv_cpow_ofReal_nonneg c2.le,cpow_neg,inv_inv]
    ring
  rw [hint]
  unfold mellinInv at hinv
  rw [Complex.real_smul] at hinv
  have h2: ((1/ (2*Real.pi):ℝ):ℂ)=1/ (2* (Real.pi:ℂ)):=by push_cast;ring
  rw [h2] at hinv
  rw [hinv]
  have hle:1/x≤1:=by rw [div_le_one c2];exact hx
  unfold aJ b3
  simp only [hle,↓reduceIte]
  rw [ofReal_div,ofReal_one,one_div (x:ℂ),inv_cpow_ofReal_nonneg c2.le,cpow_neg,inv_inv,
    cpow_neg_one]
end a1.a2.aK
end
section
open Complex MeasureTheory Set Filter Topology
namespace a1.a2.aY
lemma ki {y:ℝ} (hy:0<y) (s:ℂ):
    ((y⁻¹:ℝ):ℂ)^ (-s)=(y:ℂ)^s:=by
  rw [ofReal_inv,inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hy.le];exact Real.pi_ne_zero.symm),
    cpow_neg,inv_inv]
theorem kK {f:ℝ→ℂ} {F:ℂ→ℂ} {y c:ℝ} (hy:0<y)
    (hf:MellinConvergent f c) (hF:∀t:ℝ,mellin f (c+t*I)=F (c+t*I))
    (b0:Integrable fun t:ℝ=>F (c+t*I)) (bt:ContinuousAt f y⁻¹):
    (1/ (2*Real.pi):ℂ)*∫t:ℝ,(y:ℂ)^ ((c:ℂ)+t*I)*F (c+t*I)
      =f y⁻¹:=by
  have hV:VerticalIntegrable (mellin f) c:=by
    unfold VerticalIntegrable
    simp_rw [hF];exact b0
  have :=mellinInv_mellin_eq c f (inv_pos.2 hy) hf hV bt
  rw [←this,mellinInv]
  simp_rw [hF,ki hy,smul_eq_mul]
  rw [Complex.real_smul]
  push_cast;ring
lemma jV {h:ℝ→ℂ} {t:ℝ} (ht:0<t) (hh:ContinuousAt h t)
    (h1:t=1→h 1=0):ContinuousAt (indicator (Ioc 0 1) h) t:=by
  rcases lt_trichotomy t 1 with h' | rfl | h'
  · refine hh.congr ?_
    filter_upwards [Ioo_mem_nhds ht h'] with u hu
    rw [indicator_of_mem (show u∈Ioc (0:ℝ) 1 from ⟨hu.1,hu.2.le⟩)]
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · refine (hh.continuousWithinAt).congr_of_eventuallyEq ?_ (by simp)
      filter_upwards [Ioc_mem_nhdsLE (show (0:ℝ)<1 by norm_num)] with u hu
      rw [indicator_of_mem hu]
    · have :ContinuousWithinAt (fun _:ℝ=> (0:ℂ)) (Ici 1) 1:=continuousWithinAt_const
      refine this.congr_of_eventuallyEq ?_ (by simp [h1 rfl])
      filter_upwards [self_mem_nhdsWithin] with u hu
      rcases eq_or_lt_of_le (show (1:ℝ)≤u from hu) with rfl | b0
      · simp [h1 rfl]
      · rw [indicator_of_notMem (fun hm:u∈Ioc (0:ℝ) 1=>absurd hm.2 (not_le.2 b0))]
  · refine continuousAt_const.congr (f:=fun _=> (0:ℂ)) ?_
    filter_upwards [Ioi_mem_nhds h'] with u hu
    rw [indicator_of_notMem (fun hm:u∈Ioc (0:ℝ) 1=>absurd hm.2 (not_le.2 (show 1<u from hu)))]
noncomputable def P (a:ℂ):ℝ→ℂ:=indicator (Ioc 0 1) (fun t:ℝ=> (t:ℂ)^a)
lemma bI (a:ℂ) {s:ℂ} (hs:0<s.re+a.re):HasMellin (P a) s (1/ (s+a)):=
  hasMellin_cpow_Ioc a hs
lemma kS (α β γ a b d:ℂ) {s:ℂ} (ha:0<s.re+a.re) (hb:0<s.re+b.re)
    (hd:0<s.re+d.re):
    HasMellin (indicator (Ioc 0 1) (fun t:ℝ=>α* (t:ℂ)^a+β* (t:ℂ)^b+
      γ* (t:ℂ)^d)) s (α* (1/ (s+a))+β* (1/ (s+b))+γ* (1/ (s+d))):=by
  have e:indicator (Ioc 0 1) (fun t:ℝ=>α* (t:ℂ)^a+β* (t:ℂ)^b+
      γ* (t:ℂ)^d)=fun t=> (α•P a t+β•P b t)+γ•P d t:=by
    funext t
    by_cases ht:t∈Ioc (0:ℝ) 1<;>simp [P,ht]
  rw [e]
  have h1:=bI a ha
  have h2:=bI b hb
  have h3:=bI d hd
  have k1:=hasMellin_const_smul h1.1 α
  have k2:=hasMellin_const_smul h2.1 β
  have k3:=hasMellin_const_smul h3.1 γ
  have b0:=hasMellin_add k1.1 k2.1
  have k:=hasMellin_add b0.1 k3.1
  refine ⟨k.1, ?_⟩
  rw [k.2,b0.2,k1.2,k2.2,k3.2,h1.2,h2.2,h3.2]
  simp [smul_eq_mul]
lemma lD (a:ℂ) (ha:-1<a.re):IntegrableOn (P a) (Ioi 0):=by
  have :=(bI a (s:=1) (by simp;linarith)).1
  unfold MellinConvergent at this
  refine this.congr_fun (fun t _=> ?_) measurableSet_Ioi
  simp
lemma lu (a:ℂ) {s:ℂ} (ha:-1<a.re) (hs:0<s.re+a.re):
    HasMellin (fun t:ℝ=> (Real.log t:ℂ)*P a t) s (-1/ (s+a)^2):=by
  have dP:LocallyIntegrableOn (P a) (Ioi 0):=(lD a ha).locallyIntegrableOn
  have e3:P a=O[atTop] (· ^ (-(s.re+1))):=by
    refine EventuallyEq.trans_isBigO ?_ (Asymptotics.isBigO_zero _ _)
    filter_upwards [eventually_gt_atTop 1] with t ht
    simp [P,indicator_of_notMem (fun hm:t∈Ioc (0:ℝ) 1=>absurd hm.2 (not_le.2 ht))]
  have c2:P a=O[𝓝[>] 0] (· ^ (-(-a.re))):=by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    rw [P,indicator_of_mem (show t∈Ioc (0:ℝ) 1 from ⟨ht.1,ht.2.le⟩),
      norm_cpow_eq_rpow_re_of_pos ht.1,neg_neg,one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  obtain ⟨b0,dr⟩:=mellin_hasDerivAt_of_isBigO_rpow dP e3 (by linarith) c2
    (by linarith)
  have e5:s+a≠0:=by
    intro h;have :=congrArg re h;simp at this;linarith
  have e4:mellin (P a)=ᶠ[𝓝 s] fun z=> (z+a)⁻¹:=by
    have bt:IsOpen {z:ℂ | 0<z.re+a.re}:=
      isOpen_lt continuous_const (continuous_re.add continuous_const)
    filter_upwards [bt.mem_nhds hs] with z hz
    rw [(bI a hz).2,one_div]
  have h2:HasDerivAt (fun z=> (z+a)⁻¹) (-1/ (s+a)^2) s:=by
    have :=((hasDerivAt_id s).add_const a).inv e5
    simp only [id] at this
    convert this using 1
    all_goals try with_reducible_and_instances rfl
  have h3:=(h2.congr_of_eventuallyEq e4).unique dr
  refine ⟨?_, ?_⟩
  · refine (b0).congr_fun (fun t _=> ?_) measurableSet_Ioi
    simp [Complex.real_smul]
  · rw [h3];unfold mellin;congr 1
noncomputable def b6 (κ b0 α β γ a b d:ℂ):ℝ→ℂ:=
  indicator (Ioc 0 1) (fun t:ℝ=>κ* ((Real.log t:ℂ)* (t:ℂ)^b0)+
    (α* (t:ℂ)^a+β* (t:ℂ)^b+γ* (t:ℂ)^d))
lemma eN (κ b0 α β γ a b d:ℂ) {s:ℂ} (c2:-1<b0.re) (bt:0<s.re+b0.re)
    (ha:0<s.re+a.re) (hb:0<s.re+b.re) (hd:0<s.re+d.re):
    HasMellin (b6 κ b0 α β γ a b d) s (κ* (-1/ (s+b0)^2)+
      (α* (1/ (s+a))+β* (1/ (s+b))+γ* (1/ (s+d)))):=by
  have e:b6 κ b0 α β γ a b d=fun t=>κ• ((Real.log t:ℂ)*P b0 t)+
      indicator (Ioc 0 1) (fun t:ℝ=>α* (t:ℂ)^a+β* (t:ℂ)^b+
      γ* (t:ℂ)^d) t:=by
    funext t
    by_cases ht:t∈Ioc (0:ℝ) 1<;>simp [b6,P,ht]
  rw [e]
  have h1:=lu b0 c2 bt
  have k1:=hasMellin_const_smul h1.1 κ
  have h2:=kS α β γ a b d ha hb hd
  have k:=hasMellin_add k1.1 h2.1
  refine ⟨k.1, ?_⟩
  rw [k.2,k1.2,h1.2,h2.2,smul_eq_mul]
lemma l6 (κ b0 α β γ a b d:ℂ) {t:ℝ} (ht:0<t)
    (h1:t=1→α+β+γ=0):ContinuousAt (b6 κ b0 α β γ a b d) t:=by
  refine jV ht ?_ (fun h=>by simp [h1 h])
  have hc:∀e:ℂ,ContinuousAt (fun u:ℝ=> (u:ℂ)^e) t:=
    fun e=>continuousAt_ofReal_cpow_const t e (Or.inr ht.ne')
  have hl:ContinuousAt (fun u:ℝ=> (Real.log u:ℂ)) t:=
    continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht.ne')
  exact (continuousAt_const.mul (hl.mul (hc b0))).add
    (((continuousAt_const.mul (hc a)).add (continuousAt_const.mul (hc b))).add
      (continuousAt_const.mul (hc d)))
theorem eR {y c:ℝ} (hy:0<y) (κ b0 α β γ a b d:ℂ)
    (dr:-1<b0.re) (c2:0<c+b0.re) (ha:0<c+a.re) (hb:0<c+b.re)
    (hd:0<c+d.re) (h1:y⁻¹=1→α+β+γ=0) {F:ℂ→ℂ}
    (hF:∀t:ℝ,κ* (-1/ ((c:ℂ)+t*I+b0)^2)+
      (α* (1/ ((c:ℂ)+t*I+a))+β* (1/ ((c:ℂ)+t*I+b))+
        γ* (1/ ((c:ℂ)+t*I+d)))=F (c+t*I))
    (dP:Integrable fun t:ℝ=>F (c+t*I)):
    (1/ (2*Real.pi):ℂ)*∫t:ℝ,(y:ℂ)^ ((c:ℂ)+t*I)*F (c+t*I)
      =b6 κ b0 α β γ a b d y⁻¹:=by
  have bt:∀t:ℝ,((c:ℂ)+t*I).re=c:=by intro t;simp
  refine kK hy ?_ ?_ dP (l6 _ _ _ _ _ _ _ _ (inv_pos.2 hy) h1)
  · exact (eN κ b0 α β γ a b d (s:=(c:ℂ)) dr (by simpa using c2)
      (by simpa using ha) (by simpa using hb) (by simpa using hd)).1
  · intro t
    rw [(eN κ b0 α β γ a b d (s:=(c:ℂ)+t*I) dr (by rw [bt];exact c2)
      (by rw [bt];exact ha) (by rw [bt];exact hb) (by rw [bt];exact hd)).2,hF]
end a1.a2.aY
end
section
open Complex MeasureTheory Set Filter Topology
namespace a1.a2.aY
lemma cR (c t:ℝ): ‖(c:ℂ)+t*I‖ ^2=c^2+t^2:=by
  rw [Complex.sq_norm,normSq_add_mul_I]
lemma cQ (c t:ℝ): (c:ℂ)+t*I+1=((c+1:ℝ):ℂ)+t*I:=by
  push_cast;ring
lemma ko (c t:ℝ): |t| ≤ ‖(c:ℂ)+t*I‖ :=by
  simpa using abs_im_le_norm ((c:ℂ)+t*I)
lemma eP (c t:ℝ) (w:ℂ):c-w.re≤ ‖(c:ℂ)+t*I-w‖ :=by
  have :=re_le_norm ((c:ℂ)+t*I-w)
  simpa using this
lemma kv (c t:ℝ) (w:ℂ): |t-w.im| ≤ ‖(c:ℂ)+t*I-w‖ :=by
  have :=abs_im_le_norm ((c:ℂ)+t*I-w)
  simpa using this
lemma lF {c:ℝ} (_hc:0≤c) (t:ℝ):c≤ ‖(c:ℂ)+t*I‖ :=by
  have :=re_le_norm ((c:ℂ)+t*I)
  simpa using this
lemma ka {c:ℝ} (hc:0≤c) (t:ℝ):
    ‖(c:ℂ)+t*I‖ ≤ ‖(c:ℂ)+t*I+1‖ :=by
  rw [cQ]
  have h1:=cR c t
  have h2:=cR (c+1) t
  have :=norm_nonneg ((c:ℂ)+t*I)
  have :=norm_nonneg (((c+1:ℝ):ℂ)+t*I)
  nlinarith
lemma ea {c:ℝ} (hc:0≤c) (t:ℝ):1≤ ‖(c:ℂ)+t*I+1‖ :=by
  rw [cQ];have :=lF (c:=c+1) (by linarith) t;linarith
lemma jM (c t:ℝ):
    min (c^2) 1* (1+t^2)≤ ‖(c:ℂ)+t*I‖ ^2:=by
  rw [cR]
  have h1:min (c^2) 1≤c^2:=min_le_left _ _
  have h2:min (c^2) 1≤1:=min_le_right _ _
  nlinarith [sq_nonneg t]
lemma c3 {c:ℝ} (hc:0<c) (t:ℝ): (c:ℂ)+t*I≠0:=by
  intro h;have :=congrArg re h;simp at this;linarith
lemma bq {c:ℝ} (hc:0<c) (t:ℝ): (c:ℂ)+t*I+1≠0:=by
  intro h;have :=congrArg re h;simp at this;linarith
lemma cP {c:ℝ} (t:ℝ) {w:ℂ} (hw:w.re<c): (c:ℂ)+t*I-w≠0:=by
  intro h;have :=congrArg re h;simp at this;linarith
lemma ef {c:ℝ} (hc:0<c) {G:ℝ→ℂ} (hG:Continuous G) {B:ℝ}
    (hB:∀t, ‖G t‖ ≤B):
    Integrable fun t:ℝ=>G t/ (((c:ℂ)+t*I)* ((c:ℂ)+t*I+1)):=by
  have hm:0< min (c^2) 1:=lt_min (by positivity) one_pos
  have c2:0≤B:=(norm_nonneg _).trans (hB 0)
  refine (integrable_inv_one_add_sq.const_mul (B/min (c^2) 1)).mono' ?_ (ae_of_all _ ?_)
  · refine (hG.div (by fun_prop) fun t=> ?_).aestronglyMeasurable
    exact mul_ne_zero (c3 hc t) (bq hc t)
  · intro t
    rw [norm_div,norm_mul]
    have hs:=jM c t
    have h1:=ka hc.le t
    have bt:0< ‖(c:ℂ)+t*I‖ :=norm_pos_iff.2 (c3 hc t)
    have b0:0< ‖(c:ℂ)+t*I+1‖ :=norm_pos_iff.2 (bq hc t)
    have key:min (c^2) 1* (1+t^2)≤ ‖(c:ℂ)+t*I‖ * ‖(c:ℂ)+t*I+1‖ :=by
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    calc ‖G t‖ ≤B:=hB t
      _=B/min (c^2) 1* (1+t^2)⁻¹* (min (c^2) 1* (1+t^2)):=by
          field_simp
      _≤B/min (c^2) 1* (1+t^2)⁻¹*
          (‖(c:ℂ)+t*I‖ * ‖(c:ℂ)+t*I+1‖):=by
          gcongr
lemma cE {c:ℝ} (hc:0<c) {G:ℝ→ℂ} (hG:Continuous G) {B:ℝ}
    (hB:∀t, ‖G t‖ ≤B) {w:ℂ} (hw:w.re<c):
    Integrable fun t:ℝ=>
      G t/ (((c:ℂ)+t*I-w)* ((c:ℂ)+t*I)* ((c:ℂ)+t*I+1)):=by
  have c2:0<c-w.re:=by linarith
  have b0:0≤B:=(norm_nonneg _).trans (hB 0)
  have bt:Continuous fun t:ℝ=>G t/ ((c:ℂ)+t*I-w):=
    hG.div (by fun_prop) fun t=>cP t hw
  have :=ef hc bt (B:=B/ (c-w.re)) fun t=>by
    rw [norm_div]
    exact div_le_div₀ b0 (hB t) c2 (eP c t w)
  refine this.congr (ae_of_all _ fun t=> ?_)
  simp only
  rw [div_div,mul_assoc]
lemma cO {x:ℝ} (hx:0<x) (c t:ℝ):
    ‖(x:ℂ)^ ((c:ℂ)+t*I)‖ =x^c:=by
  rw [norm_cpow_eq_rpow_re_of_pos hx];simp
lemma cK {x:ℝ} (hx:0<x) (c:ℝ):
    Continuous fun t:ℝ=> (x:ℂ)^ ((c:ℂ)+t*I):=
  Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.2 hx.ne'))
lemma cF {x c:ℝ} (hx:0<x) (hc:0<c) {w:ℂ} (hw:w.re<c):
    Integrable fun t:ℝ=> (x:ℂ)^ ((c:ℂ)+t*I)/
        (((c:ℂ)+t*I-w)* ((c:ℂ)+t*I)* ((c:ℂ)+t*I+1)):=
  cE hc (cK hx c) (B:=x^c)
    (fun t=> (cO hx c t).le) hw
lemma ec {x c:ℝ} (hx:0<x) (hc:0<c):
    Integrable fun t:ℝ=> (x:ℂ)^ ((c:ℂ)+t*I)/
        (((c:ℂ)+t*I)* ((c:ℂ)+t*I+1)):=
  ef hc (cK hx c) (B:=x^c)
    (fun t=> (cO hx c t).le)
lemma kl {a b D θ:ℝ} (ha:0<a) (hb:0<b) (hD:0<D)
    (hab:D≤a+b) (dP:0≤θ) (e3:θ≤1):
    1/ (a*b)≤ (D/2)^ (-θ)* (a^ (-(2-θ))+b^ (-(2-θ))):=by
  have key:∀a b:ℝ,0<a→0<b→a≤b→D≤a+b→
      1/ (a*b)≤ (D/2)^ (-θ)*a^ (-(2-θ)):=by
    intro a b ha hb hle hab
    have bt:D/2≤b:=by linarith
    have h1:b^ (-θ)≤ (D/2)^ (-θ):=
      Real.rpow_le_rpow_of_nonpos (by positivity) bt (by linarith)
    have hp: (0:ℝ)≤1-θ:=by linarith
    have b0:a^ (1-θ)≤b^ (1-θ):=Real.rpow_le_rpow ha.le hle hp
    have hA:a^ (-(2-θ))=(a*a^ (1-θ))⁻¹:=by
      rw [Real.rpow_neg ha.le,show 2-θ=1+ (1-θ) by ring,Real.rpow_add ha,Real.rpow_one]
    have hB:b^ (-θ)=b^ (1-θ)/b:=by
      rw [Real.rpow_neg hb.le,show θ=1- (1-θ) by ring,Real.rpow_sub hb,Real.rpow_one]
      field_simp
      rw [show 1- (1- (1-θ))=1-θ by ring]
    have c2:0<a^ (1-θ):=Real.rpow_pos_of_pos ha _
    have dr:0<b^ (1-θ):=Real.rpow_pos_of_pos hb _
    calc 1/ (a*b)≤b^ (-θ)*a^ (-(2-θ)):=by
          rw [hA,hB,div_le_iff₀ (by positivity)]
          field_simp
          exact b0
      _≤ (D/2)^ (-θ)*a^ (-(2-θ)):=by
          gcongr
  have e4:0≤a^ (-(2-θ)):=Real.rpow_nonneg ha.le _
  have e5:0≤b^ (-(2-θ)):=Real.rpow_nonneg hb.le _
  have e6:0≤ (D/2)^ (-θ):=Real.rpow_nonneg (by positivity) _
  rcases le_total a b with h | h
  · calc 1/ (a*b)≤ (D/2)^ (-θ)*a^ (-(2-θ)):=key a b ha hb h hab
      _≤_:=by gcongr;linarith
  · calc 1/ (a*b)=1/ (b*a):=by rw [mul_comm]
      _≤ (D/2)^ (-θ)*b^ (-(2-θ)):=key b a hb ha h (by linarith)
      _≤_:=by gcongr;linarith
lemma lg {c δ:ℝ} (t:ℝ) {w:ℂ} (hw:w.re≤c-δ):
    min δ 1/2* (1+ |t-w.im|)≤ ‖(c:ℂ)+t*I-w‖ :=by
  have h1:=eP c t w
  have h2:=kv c t w
  have h3:min δ 1≤δ:=min_le_left _ _
  have h4:min δ 1≤1:=min_le_right _ _
  have h5:=abs_nonneg (t-w.im)
  nlinarith
lemma kM {c:ℝ} (hc:0≤c) (t:ℝ):
    1/2* (1+ |t|)≤ ‖(c:ℂ)+t*I+1‖ :=by
  have h1:=ea hc t
  have h2: |t| ≤ ‖(c:ℂ)+t*I+1‖ :=by
    rw [cQ];exact ko _ t
  linarith
lemma bZ {r:ℝ} (hr:1<r) (v:ℝ):
    Integrable fun t:ℝ=> (1+ |t-v|)^ (-r):=by
  have h:=integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=r) (by simpa using hr)
  simpa [Real.norm_eq_abs] using h.comp_sub_right v
lemma ei (r v:ℝ):
    ∫t:ℝ,(1+ |t-v|)^ (-r)=∫t:ℝ,(1+ |t|)^ (-r):=
  integral_sub_right_eq_self (fun t:ℝ=> (1+ |t|)^ (-r)) v
theorem ji {δ θ:ℝ} (er:0<δ) (e3:0≤θ) (e4:θ<1):
    ∃K:ℝ,0≤K∧∀x c:ℝ,0<x→0<c→∀w:ℂ,w.re≤c-δ→
      Integrable (fun t:ℝ=> (x:ℂ)^ ((c:ℂ)+t*I)/
        (((c:ℂ)+t*I-w)* ((c:ℂ)+t*I+1)))∧
      ∫t:ℝ, ‖(x:ℂ)^ ((c:ℂ)+t*I)/
        (((c:ℂ)+t*I-w)* ((c:ℂ)+t*I+1))‖
        ≤K*x^c* (1+ ‖w‖)^ (-θ):=by
  set r:ℝ:=2-θ with b0
  have hr:1<r:=by rw [b0];linarith
  set m:ℝ:=min δ 1/2 with dr
  have hm:0< m:=by rw [dr];exact half_pos (lt_min er one_pos)
  set J:ℝ:=∫t:ℝ,(1+ |t|)^ (-r) with hJ
  have h5:0≤J:=integral_nonneg fun t=>Real.rpow_nonneg (by positivity) _
  set A:ℝ:=m^ (-r)+ (1/2:ℝ)^ (-r) with hA
  have h3:0≤A:=by positivity
  refine ⟨(6⁻¹:ℝ)^ (-θ)*A*J,by positivity, ?_⟩
  intro x c hx hc w hw
  have c2:w.re<c:=by linarith
  set D:ℝ:=max 1 ‖w+1‖ with es
  have hD:0<D:=lt_of_lt_of_le one_pos (le_max_left _ _)
  set C:ℝ:=x^c* (D/2)^ (-θ) with hC
  have h4:0≤C:=by positivity
  set h:ℝ→ℝ:=fun t=>C* (m^ (-r)* (1+ |t-w.im|)^ (-r)+
    (1/2:ℝ)^ (-r)* (1+ |t-0|)^ (-r)) with hh
  have hint:Integrable h:=
    (((bZ hr w.im).const_mul _).add
      ((bZ hr 0).const_mul _)).const_mul _
  have bt:∀t:ℝ, ‖(x:ℂ)^ ((c:ℂ)+t*I)/
      (((c:ℂ)+t*I-w)* ((c:ℂ)+t*I+1))‖ ≤h t:=by
    intro t
    set a:= ‖(c:ℂ)+t*I-w‖
    set b:= ‖(c:ℂ)+t*I+1‖
    have ha:0<a:=norm_pos_iff.2 (cP t c2)
    have hb:0<b:=norm_pos_iff.2 (bq hc t)
    have dP:D≤a+b:=by
      refine max_le (by have :=ea hc.le t;linarith) ?_
      have :w+1=((c:ℂ)+t*I+1)- ((c:ℂ)+t*I-w):=by ring
      rw [this]
      exact (norm_sub_le _ _).trans (by linarith)
    have hab:=kl ha hb hD dP e3 e4.le
    have e5:a^ (-r)≤ m^ (-r)* (1+ |t-w.im|)^ (-r):=by
      rw [←Real.mul_rpow hm.le (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (lg t hw) (by linarith)
    have e6:b^ (-r)≤ (1/2:ℝ)^ (-r)* (1+ |t-0|)^ (-r):=by
      rw [←Real.mul_rpow (by norm_num) (by positivity),sub_zero]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (kM hc.le t) (by linarith)
    rw [norm_div,cO hx,norm_mul,div_eq_mul_one_div]
    simp only [hh,hC]
    rw [mul_assoc]
    gcongr
    refine hab.trans ?_
    rw [b0] at e5 e6
    gcongr
  refine ⟨?_, ?_⟩
  · refine hint.mono' ?_ (ae_of_all _ bt)
    exact ((cK hx c).div (by fun_prop) fun t=>
      mul_ne_zero (cP t c2) (bq hc t)).aestronglyMeasurable
  · calc _≤∫t,h t:=integral_mono_of_nonneg (ae_of_all _ fun t=>norm_nonneg _) hint
          (ae_of_all _ bt)
      _=C*A*J:=by
          simp only [hh]
          rw [integral_const_mul,integral_add ((bZ hr w.im).const_mul _)
            ((bZ hr 0).const_mul _),integral_const_mul,
            integral_const_mul,ei,ei]
          rw [hA];ring
      _≤_:=by
          rw [hC]
          have h6: (1+ ‖w‖)/6≤D/2:=by
            have : ‖w‖ ≤ ‖w+1‖ +1:=by
              have :=norm_sub_le (w+1) 1;simpa using this
            have h1: ‖w+1‖ ≤D:=le_max_right _ _
            have h2: (1:ℝ)≤D:=le_max_left _ _
            linarith
          have h0: (D/2)^ (-θ)≤ (6⁻¹:ℝ)^ (-θ)* (1+ ‖w‖)^ (-θ):=by
            rw [←Real.mul_rpow (by norm_num) (by positivity)]
            exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
          calc x^c* (D/2)^ (-θ)*A*J
              ≤x^c* ((6⁻¹:ℝ)^ (-θ)* (1+ ‖w‖)^ (-θ))*A*J:=by gcongr
            _=_:=by ring
end a1.a2.aY
end
section
open Complex MeasureTheory Set
namespace a1.a2
open aY
theorem lf (y c:ℝ) (hy:0<y) (hc:0<c):
    (1/ (2*Real.pi):ℂ)*∫t:ℝ,
      (y:ℂ)^ ((c:ℂ)+t*I)/ (((c:ℂ)+t*I)* ((c:ℂ)+t*I+1))
      =(max 0 (1-1/y):ℝ):=
  aK.eE y c hy hc
theorem cN (x c:ℝ) (hx:1≤x) (hc:0<c) (w:ℂ) (hw:w.re<c)
    (b0:w≠0) (bt:w≠-1):
    (1/ (2*Real.pi):ℂ)*∫t:ℝ,
      (x:ℂ)^ ((c:ℂ)+t*I)/
        (((c:ℂ)+t*I-w)* ((c:ℂ)+t*I)* ((c:ℂ)+t*I+1))
      =(x:ℂ)^w/ (w* (w+1))-1/w+ (x:ℂ)^ (-1:ℂ)/ (1+w):=
  aK.kq x c hx hc w hw b0 bt
theorem ej (x c:ℝ) (hx:1≤x) (hc:0<c) (w:ℂ) (hw:w=0):
    (1/ (2*Real.pi):ℂ)*∫t:ℝ,
      (x:ℂ)^ ((c:ℂ)+t*I)/
        (((c:ℂ)+t*I-w)* ((c:ℂ)+t*I)* ((c:ℂ)+t*I+1))
      =(Real.log x:ℂ)-1+ (x:ℂ)^ (-1:ℂ):=by
  subst hw
  have b0:0<x:=by linarith
  have key:=eR (c:=c) b0 (-1) 0 (-1) 0 1 0 0 1
    (by simp) (by simpa using hc) (by simpa using hc)
    (by simpa using hc) (by simpa using (show 0<c+1 by linarith))
    (fun _=>by ring) (F:=fun s=>1/ ((s-0)*s* (s+1)))
    (fun t=>by
      have h0:=c3 hc t
      have h1:=bq hc t
      simp only [add_zero,sub_zero]
      field_simp
      ring)
    (cE hc (G:=fun _=> (1:ℂ)) continuous_const (B:=1)
      (fun _=>by simp) (w:=0) (by simpa using hc))
  simp only [mul_one_div] at key
  rw [key,b6,indicator_of_mem (show x⁻¹∈Ioc (0:ℝ) 1 from
    ⟨inv_pos.2 b0,inv_le_one_of_one_le₀ hx⟩),cpow_neg_one,Real.log_inv]
  push_cast
  simp only [cpow_one,cpow_zero]
  ring
theorem ks (x c:ℝ) (hx:1≤x) (hc:0<c) (w:ℂ) (hw:w=-1):
    (1/ (2*Real.pi):ℂ)*∫t:ℝ,
      (x:ℂ)^ ((c:ℂ)+t*I)/
        (((c:ℂ)+t*I-w)* ((c:ℂ)+t*I)* ((c:ℂ)+t*I+1))
      =1- (x:ℂ)^ (-1:ℂ)- (x:ℂ)^ (-1:ℂ)* (Real.log x:ℂ):=by
  subst hw
  have b0:0<x:=by linarith
  have key:=eR (c:=c) b0 1 1 1 (-1) 0 0 1 0
    (by simp) (by simpa using (show 0<c+1 by linarith)) (by simpa using hc)
    (by simpa using (show 0<c+1 by linarith)) (by simpa using hc)
    (fun _=>by ring) (F:=fun s=>1/ ((s- -1)*s* (s+1)))
    (fun t=>by
      have h0:=c3 hc t
      have h1:=bq hc t
      simp only [add_zero,sub_neg_eq_add]
      field_simp
      ring)
    (cE hc (G:=fun _=> (1:ℂ)) continuous_const (B:=1)
      (fun _=>by simp) (w:=-1) (by simp;linarith))
  simp only [mul_one_div] at key
  rw [key,b6,indicator_of_mem (show x⁻¹∈Ioc (0:ℝ) 1 from
    ⟨inv_pos.2 b0,inv_le_one_of_one_le₀ hx⟩),cpow_neg_one,Real.log_inv]
  push_cast
  simp only [cpow_one,cpow_zero]
  ring
theorem eh (x c:ℝ) (hx:0<x) (hc:0<c) (w:ℂ) (hw:w.re<c):
    Integrable fun t:ℝ=> (x:ℂ)^ ((c:ℂ)+t*I)/
        (((c:ℂ)+t*I-w)* ((c:ℂ)+t*I)* ((c:ℂ)+t*I+1)):=
  cF hx hc hw
theorem dY {δ θ:ℝ} (c2:0<δ) (b0:0≤θ) (bt:θ<1):
    ∃K:ℝ,0≤K∧∀x c:ℝ,0<x→0<c→∀w:ℂ,w.re≤c-δ→
      Integrable (fun t:ℝ=> (x:ℂ)^ ((c:ℂ)+t*I)/
        (((c:ℂ)+t*I-w)* ((c:ℂ)+t*I+1)))∧
      ∫t:ℝ, ‖(x:ℂ)^ ((c:ℂ)+t*I)/
        (((c:ℂ)+t*I-w)* ((c:ℂ)+t*I+1))‖
        ≤K*x^c* (1+ ‖w‖)^ (-θ):=
  ji c2 b0 bt
end a1.a2
end
section
open Real Filter Topology
namespace a1.a2.da
lemma kU {a:ℝ} (ha:0<a):
    log (1+a⁻¹)≤1/ (2*a)+1/ (2* (a+1)):=by
  set y:ℝ:=1/ (2*a+1) with hy
  have c2:0<y:=by positivity
  have dr:y<1:=by rw [hy,div_lt_one (by linarith)];linarith
  have b0:y^2<1:=by nlinarith
  have hg:HasSum (fun k:ℕ=>2*y* (y^2)^k) (2*y* (1-y^2)⁻¹):=
    (hasSum_geometric_of_lt_one (by positivity) b0).mul_left (2*y)
  have hle:=hasSum_le (fun k:ℕ=> ?_) (hasSum_log_one_add_inv ha) hg
  · refine hle.trans (le_of_eq ?_)
    have bt: (2*a+1)≠0:=by positivity
    have e1:1-y^2=4*a* (a+1)/ (2*a+1)^2:=by
      rw [hy];field_simp;ring
    rw [e1,hy]
    field_simp
    ring
  · rw [←hy,pow_succ,←pow_mul]
    have h1: (1:ℝ)/ (2*k+1)≤1:=by
      rw [div_le_one (by positivity)];linarith [k.cast_nonneg (α:=ℝ)]
    have h2:0≤y^ (2*k)*y:=by positivity
    nlinarith
end a1.a2.da
end
section
namespace a1.a2
open Complex
end a1.a2
end
section
open Real ArithmeticFunction
namespace a1.a2.d4
lemma bd (m:ℝ) (hm:0< m):
    Real.log (m+1)≤Real.log m+ (1/ (2*m)+1/ (2* (m+1))):=by
  have h:=a1.a2.da.kU hm
  have e:Real.log (m+1)=Real.log m+Real.log (1+m⁻¹):=by
    rw [←Real.log_mul hm.ne' (by positivity)]
    congr 1
    field_simp
  linarith
lemma ld:
    Real.log 2≤0.6931471808∧Real.log 3≤1.098749∧Real.log 5≤1.609512∧
    Real.log 7≤1.945980∧Real.log 11≤2.398001∧Real.log 13≤2.565052∧
    Real.log 17≤2.833350∧Real.log 19≤2.944613:=by
  have p2:=Real.log_two_lt_d9.le
  have p3:2*Real.log 3≤3*Real.log 2+ (1/ (2*8)+1/ (2* (8+1))):=by
    have h:=bd 8 (by norm_num)
    have e1:Real.log (8+1)=2*Real.log 3:=by
      rw [show (8:ℝ)+1=3^2 by norm_num,Real.log_pow];norm_num
    have e2:Real.log 8=3*Real.log 2:=by
      rw [show (8:ℝ)=2^3 by norm_num];simp [Real.log_mul,Real.log_pow]
    rw [e1,e2] at h;exact h
  have p5:2*Real.log 5≤3*Real.log 2+Real.log 3+ (1/ (2*24)+1/ (2* (24+1))):=by
    have h:=bd 24 (by norm_num)
    have e1:Real.log (24+1)=2*Real.log 5:=by
      rw [show (24:ℝ)+1=5^2 by norm_num,Real.log_pow];norm_num
    have e2:Real.log 24=3*Real.log 2+Real.log 3:=by
      rw [show (24:ℝ)=2^3*3 by norm_num];simp [Real.log_mul,Real.log_pow]
    rw [e1,e2] at h;exact h
  have p7:2*Real.log 7≤4*Real.log 2+Real.log 3+ (1/ (2*48)+1/ (2* (48+1))):=by
    have h:=bd 48 (by norm_num)
    have e1:Real.log (48+1)=2*Real.log 7:=by
      rw [show (48:ℝ)+1=7^2 by norm_num,Real.log_pow];norm_num
    have e2:Real.log 48=4*Real.log 2+Real.log 3:=by
      rw [show (48:ℝ)=2^4*3 by norm_num];simp [Real.log_mul,Real.log_pow]
    rw [e1,e2] at h;exact h
  have b0:2*Real.log 11≤3*Real.log 2+Real.log 3+Real.log 5+ (1/ (2*120)+1/ (2* (120+1))):=by
    have h:=bd 120 (by norm_num)
    have e1:Real.log (120+1)=2*Real.log 11:=by
      rw [show (120:ℝ)+1=11^2 by norm_num,Real.log_pow];norm_num
    have e2:Real.log 120=3*Real.log 2+Real.log 3+Real.log 5:=by
      rw [show (120:ℝ)=2^3*3*5 by norm_num];simp [Real.log_mul,Real.log_pow]
    rw [e1,e2] at h;exact h
  have bt:2*Real.log 13≤3*Real.log 2+Real.log 3+Real.log 7+ (1/ (2*168)+1/ (2* (168+1))):=by
    have h:=bd 168 (by norm_num)
    have e1:Real.log (168+1)=2*Real.log 13:=by
      rw [show (168:ℝ)+1=13^2 by norm_num,Real.log_pow];norm_num
    have e2:Real.log 168=3*Real.log 2+Real.log 3+Real.log 7:=by
      rw [show (168:ℝ)=2^3*3*7 by norm_num];simp [Real.log_mul,Real.log_pow]
    rw [e1,e2] at h;exact h
  have c2:2*Real.log 17≤5*Real.log 2+2*Real.log 3+ (1/ (2*288)+1/ (2* (288+1))):=by
    have h:=bd 288 (by norm_num)
    have e1:Real.log (288+1)=2*Real.log 17:=by
      rw [show (288:ℝ)+1=17^2 by norm_num,Real.log_pow];norm_num
    have e2:Real.log 288=5*Real.log 2+2*Real.log 3:=by
      rw [show (288:ℝ)=2^5*3^2 by norm_num];simp [Real.log_mul,Real.log_pow]
    rw [e1,e2] at h;exact h
  have dr:2*Real.log 19≤3*Real.log 2+2*Real.log 3+Real.log 5+ (1/ (2*360)+1/ (2* (360+1))):=by
    have h:=bd 360 (by norm_num)
    have e1:Real.log (360+1)=2*Real.log 19:=by
      rw [show (360:ℝ)+1=19^2 by norm_num,Real.log_pow];norm_num
    have e2:Real.log 360=3*Real.log 2+2*Real.log 3+Real.log 5:=by
      rw [show (360:ℝ)=2^3*3^2*5 by norm_num];simp [Real.log_mul,Real.log_pow]
    rw [e1,e2] at h;exact h
  norm_num at *
  refine ⟨p2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩<;>linarith
end a1.a2.d4
end
section
open Complex ArithmeticFunction
namespace a1.a2
end a1.a2
end
section
namespace a1.a2
open Complex ArithmeticFunction MeasureTheory
open scoped Classical
variable {N:ℕ} [NeZero N]
noncomputable def aw (χ:DirichletCharacter ℂ N):ℕ:=if χ.Even then 0 else 1
noncomputable def aE (χ:DirichletCharacter ℂ N) (s:ℂ):ℂ:=
  -(1/2)* (Real.log Real.pi:ℂ)+ (1/2)*digamma ((s+aw χ)/2)
noncomputable def aG (χ:DirichletCharacter ℂ N) (x:ℕ):ℂ:=
  (1/ (2*Real.pi):ℂ)*∫t:ℝ,
    (aE χ (2+t*I)-aE χ 2)* (x:ℂ)^ ((2:ℂ)+t*I)
      / (((2:ℂ)+t*I)* ((2:ℂ)+t*I+1))
noncomputable def aH (x:ℕ) (ρ:ℂ):ℂ:=
  (1-1/ (x:ℂ))/ (2-ρ)
    - ((x:ℂ)^ρ/ (ρ* (ρ+1))-1/ρ+ (x:ℂ)^ (-1:ℂ)/ (1+ρ))
end a1.a2
end
section
namespace a1.a2.dj
open Complex
theorem k9 {w:ℂ} (hw:0<w.re):
    HasDerivAt Gamma (Gamma w*digamma w) w:=by
  have hd:DifferentiableAt ℂ Gamma w:=differentiableAt_Gamma w fun m h=>by
    rw [h] at hw;simp at hw;linarith [(Nat.cast_nonneg m: (0:ℝ)≤ m)]
  convert hd.hasDerivAt using 1
  all_goals try with_reducible_and_instances rfl
  rw [digamma_def,logDeriv_apply,mul_div_cancel₀ _ (Gamma_ne_zero_of_re_pos hw)]
theorem hasDerivAt_Gammaℝ {w:ℂ} (hw:0<w.re):
    HasDerivAt Gammaℝ (Gammaℝ w* (-(1/2)* (Real.log Real.pi:ℂ)
      + (1/2)*digamma (w/2))) w:=by
  have h1:HasDerivAt (fun z:ℂ=>-z/2) (-1/2) w:=by
    simpa using ((hasDerivAt_id w).neg.div_const 2)
  have h2:=h1.const_cpow (c:=(Real.pi:ℂ)) (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have h3:HasDerivAt (fun z:ℂ=>z/2) (1/2) w:=by
    simpa using (hasDerivAt_id w).div_const 2
  have bt:0< (w/2).re:=by simp;linarith
  have h4:=(k9 bt).comp w h3
  have h5:=h2.mul h4
  have b0:Complex.log (Real.pi:ℂ)=(Real.log Real.pi:ℂ):=
    (ofReal_log Real.pi_pos.le).symm
  convert h5 using 1
  all_goals try with_reducible_and_instances rfl
  · rfl
  · rw [b0,Gammaℝ_def];simp only [Function.comp_apply];ring
variable {N:ℕ}
end a1.a2.dj
end
section
namespace a1.a2
open Complex ArithmeticFunction MeasureTheory
open scoped Classical
variable {N:ℕ} [NeZero N]
end a1.a2
end
section
namespace a1.a2.aX
open Real
def af (F:ℂ→ℂ):Prop:=
  ∃K a b:ℝ,0≤a∧3≤b∧∀s, ‖F s‖ ≤K*exp (a* ((‖s‖ +b)*log (‖s‖ +b)))
lemma cD {u:ℝ} (hu:3≤u):1≤log u:=by
  have h3:exp 1<3:=lt_of_lt_of_le exp_one_lt_d9 (by norm_num)
  rw [le_log_iff_exp_le (by linarith)]
  linarith
lemma eT {u v:ℝ} (hu:1≤u) (b0:u≤v):u*log u≤v*log v:=
  mul_le_mul b0 (log_le_log (by linarith) b0) (log_nonneg hu) (by linarith)
lemma f3 {a a' b b' y y':ℝ} (ha:0≤a) (b0:a≤a') (hb:3≤b) (hy:0≤y)
    (hle:y+b≤y'+b'):
    a* ((y+b)*log (y+b))≤a'* ((y'+b')*log (y'+b')):=by
  have h1:1≤log (y+b):=cD (by linarith)
  have h2: (y+b)*log (y+b)≤ (y'+b')*log (y'+b'):=
    eT (by linarith) hle
  have h3:0≤ (y'+b')*log (y'+b'):=by nlinarith
  exact mul_le_mul b0 h2 (by nlinarith) (ha.trans b0)
lemma af.c8 {F:ℂ→ℂ} {K a b:ℝ}
    (h:∀s, ‖F s‖ ≤K*exp (a* ((‖s‖ +b)*log (‖s‖ +b)))):0≤K:=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 0)) (exp_pos _)
lemma af.mono {F:ℂ→ℂ} {K a b:ℝ} (ha:0≤a) (hb:3≤b)
    (h:∀s, ‖F s‖ ≤K*exp (a* ((‖s‖ +b)*log (‖s‖ +b)))) {a' b':ℝ} (b0:a≤a')
    (bt:b≤b'):∀s, ‖F s‖ ≤K*exp (a'* ((‖s‖ +b')*log (‖s‖ +b'))):=by
  intro s
  refine (h s).trans (mul_le_mul_of_nonneg_left ?_ (af.c8 h))
  exact exp_le_exp.2 (f3 ha b0 hb (norm_nonneg _) (by linarith))
lemma af.congr {F G:ℂ→ℂ} (hF:af F) (h:∀s,F s=G s):af G:=by
  obtain ⟨K,a,b,ha,hb,hK⟩:=hF
  exact ⟨K,a,b,ha,hb,fun s=>h s▸hK s⟩
lemma af.const (c:ℂ):af (fun _=>c):=
  ⟨‖c‖,0,3,le_rfl,le_rfl,fun s=>by simp⟩
lemma af.add {F G:ℂ→ℂ} (hF:af F) (hG:af G):
    af (fun s=>F s+G s):=by
  obtain ⟨K,a,b,ha,hb,hK⟩:=hF
  obtain ⟨K',a',b',bt,c2,b0⟩:=hG
  refine ⟨K+K',max a a',max b b',le_max_of_le_left ha,le_max_of_le_left hb,fun s=> ?_⟩
  have h1:=af.mono ha hb hK (le_max_left a a') (le_max_left b b') s
  have h2:=af.mono bt c2 b0 (le_max_right a a') (le_max_right b b') s
  calc ‖F s+G s‖ ≤ ‖F s‖ + ‖G s‖ :=norm_add_le _ _
    _≤_:=by rw [add_mul];exact add_le_add h1 h2
lemma af.mul {F G:ℂ→ℂ} (hF:af F) (hG:af G):
    af (fun s=>F s*G s):=by
  obtain ⟨K,a,b,ha,hb,hK⟩:=hF
  obtain ⟨K',a',b',b0,c2,bt⟩:=hG
  refine ⟨K*K',a+a',max b b',add_nonneg ha b0,le_max_of_le_left hb,fun s=> ?_⟩
  have h1:=af.mono ha hb hK le_rfl (le_max_left b b') s
  have h2:=af.mono b0 c2 bt le_rfl (le_max_right b b') s
  rw [norm_mul]
  calc ‖F s‖ * ‖G s‖ ≤_:=mul_le_mul h1 h2 (norm_nonneg _)
        (mul_nonneg (af.c8 hK) (exp_pos _).le)
    _=_:=by rw [add_mul a a',exp_add];ring
lemma af.comp {F:ℂ→ℂ} (hF:af F) {g:ℂ→ℂ} {d:ℝ} (hd:0≤d)
    (hg:∀s, ‖g s‖ ≤ ‖s‖ +d):af (fun s=>F (g s)):=by
  obtain ⟨K,a,b,ha,hb,hK⟩:=hF
  refine ⟨K,a,b+d,ha,by linarith,fun s=> (hK (g s)).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (af.c8 hK)
  exact f3 ha le_rfl hb (norm_nonneg _) (by linarith [hg s])
end a1.a2.aX
end
section
namespace a1.a2.aX
open Real Set MeasureTheory
open scoped Nat
lemma ed {y:ℝ} (hy:0<y) (m:ℕ):exp (-y)≤ m ! *y⁻¹^m:=by
  have h:=pow_div_factorial_le_exp (x:=y) (hx:=hy.le) (n:=m)
  have b0:0<y^m/m ! :=by positivity
  rw [exp_neg]
  calc (exp y)⁻¹≤ (y^m/m !)⁻¹:=inv_anti₀ b0 h
    _=m ! *y⁻¹^m:=by rw [inv_div,inv_pow,div_eq_mul_inv]
noncomputable def aR:ℝ→ℝ:=
  (Ioc 0 1).indicator (fun _=> (1:ℝ))+ (Ioi 1).indicator (fun t=>t^ (-2:ℝ))
lemma kh:IntegrableOn aR (Ioi 0):=by
  have h1:Integrable ((Ioc (0:ℝ) 1).indicator (fun _=> (1:ℝ))):=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  have h2:Integrable ((Ioi (1:ℝ)).indicator (fun t:ℝ=>t^ (-2:ℝ))):=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).integrable_indicator measurableSet_Ioi
  exact (h1.add h2).integrableOn
lemma lr (P:WeakFEPair ℂ) {p C:ℝ} (hp:0<p) (hC:0≤C)
    (hf:∀t:ℝ,1<t→ ‖P.f t-P.f₀‖ ≤C*exp (-p*t))
    (hg:∀t:ℝ,1<t→ ‖P.g t-P.g₀‖ ≤C*exp (-p*t))
    (s:ℂ) (m:ℕ) (hm: ‖s‖ +P.k+1≤ m) (t:ℝ) (ht:0<t):
    ‖(t:ℂ)^ (s-1)•P.f_modif t‖ ≤ (C*max 1 ‖P.ε‖ *m ! *p⁻¹^m)*aR t:=by
  have e5: |s.re| ≤ ‖s‖ :=Complex.abs_re_le_norm s
  have hk:=P.hk
  have hA:0≤C*max 1 ‖P.ε‖ *m ! *p⁻¹^m:=by positivity
  rw [norm_smul,Complex.norm_cpow_eq_rpow_re_of_pos ht,Complex.sub_re,Complex.one_re]
  rcases lt_trichotomy t 1 with h1 | rfl | h1
  ·
    have b0:aR t=1:=by
      simp [aR,indicator,ht,h1.le,not_lt.2 h1.le]
    rw [b0,mul_one]
    have bt:P.f_modif t=(P.ε* ((1/t)^P.k:ℝ))• (P.g (1/t)-P.g₀):=by
      have dr:=P.h_feq (1/t) (by simpa using ht)
      rw [one_div_one_div] at dr
      simp only [WeakFEPair.f_modif,Pi.add_apply,indicator,mem_Ioi,mem_Ioo,ht,h1,
        and_self,ite_true,not_lt.2 h1.le,ite_false,zero_add,dr,smul_sub]
      congr 2
      rw [one_div,inv_rpow ht.le,rpow_neg ht.le]
    have e4:1<1/t:=by rw [lt_one_div one_pos ht,div_one];exact h1
    rw [bt,norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have dP:=hg (1/t) e4
    have he:=ed (show 0<p* (1/t) by positivity) m
    rw [neg_mul] at dP
    have e3:t^ (s.re-1)* (1/t)^P.k* ((1/t)⁻¹^m)≤1:=by
      rw [one_div,inv_inv,inv_rpow ht.le,←rpow_neg ht.le,←rpow_natCast,
        ←rpow_add ht,←rpow_add ht]
      apply rpow_le_one ht.le h1.le
      have :=neg_abs_le s.re
      linarith
    calc t^ (s.re-1)* (‖P.ε‖ * (1/t)^P.k* ‖P.g (1/t)-P.g₀‖)
        ≤t^ (s.re-1)* (‖P.ε‖ * (1/t)^P.k* (C* (m ! * (p* (1/t))⁻¹^m))):=by
          gcongr
          exact dP.trans (mul_le_mul_of_nonneg_left he hC)
      _=C* ‖P.ε‖ *m ! *p⁻¹^m* (t^ (s.re-1)* (1/t)^P.k* ((1/t)⁻¹^m)):=by
          rw [mul_inv,mul_pow];ring
      _≤C* ‖P.ε‖ *m ! *p⁻¹^m*1:=by gcongr
      _≤C*max 1 ‖P.ε‖ *m ! *p⁻¹^m:=by
          rw [mul_one];gcongr;exact le_max_right _ _
  · have h0:P.f_modif 1=0:=by simp [WeakFEPair.f_modif]
    rw [h0,norm_zero,mul_zero]
    exact mul_nonneg hA (by simp [aR])
  ·
    have b0:aR t=t^ (-2:ℝ):=by
      simp [aR,indicator,h1,not_le.2 h1]
    rw [b0]
    have bt:P.f_modif t=P.f t-P.f₀:=by
      simp [WeakFEPair.f_modif,indicator,h1,not_lt.2 h1.le]
    rw [bt]
    have he:=ed (show 0<p*t by positivity) m
    have c2:=hf t h1
    rw [neg_mul] at c2
    have e6:0<t:=ht
    have e3:t^ (s.re-1)*t⁻¹^m≤t^ (-2:ℝ):=by
      rw [inv_pow,←rpow_natCast,←rpow_neg ht.le,←rpow_add ht]
      apply rpow_le_rpow_of_exponent_le h1.le
      have :=le_abs_self s.re
      linarith
    calc t^ (s.re-1)* ‖P.f t-P.f₀‖
        ≤t^ (s.re-1)* (C* (m ! * (p*t)⁻¹^m)):=by
          gcongr
          exact c2.trans (mul_le_mul_of_nonneg_left he hC)
      _=C*1*m ! *p⁻¹^m* (t^ (s.re-1)*t⁻¹^m):=by
          rw [mul_inv,mul_pow];ring
      _≤C*max 1 ‖P.ε‖ *m ! *p⁻¹^m*t^ (-2:ℝ):=by
          gcongr
          exact le_max_left _ _
lemma lj (P:WeakFEPair ℂ) {p C:ℝ} (hp:0<p) (hC:0≤C)
    (hf:∀t:ℝ,1<t→ ‖P.f t-P.f₀‖ ≤C*exp (-p*t))
    (hg:∀t:ℝ,1<t→ ‖P.g t-P.g₀‖ ≤C*exp (-p*t))
    (s:ℂ) (m:ℕ) (hm: ‖s‖ +P.k+1≤ m):
    ‖P.Λ₀ s‖ ≤ (C*max 1 ‖P.ε‖ *m ! *p⁻¹^m)*∫t in Ioi 0,aR t:=by
  rw [←integral_const_mul]
  refine norm_integral_le_of_norm_le (kh.const_mul _) ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioi
    (fun t ht=>lr P hp hC hf hg s m hm t ht)
theorem kP (P:WeakFEPair ℂ) {p C:ℝ} (hp:0<p) (hC:0≤C)
    (hf:∀t:ℝ,1<t→ ‖P.f t-P.f₀‖ ≤C*exp (-p*t))
    (hg:∀t:ℝ,1<t→ ‖P.g t-P.g₀‖ ≤C*exp (-p*t)):af P.Λ₀:=by
  set I0:=∫t in Ioi 0,aR t
  set Q:=max 1 p⁻¹
  have hQ:1≤Q:=le_max_left _ _
  have hk:=P.hk
  set b:=P.k+5
  refine ⟨C*max 1 ‖P.ε‖ *I0,1+log Q,b,by linarith [log_nonneg hQ],by linarith,
    fun s=> ?_⟩
  set m:=⌈‖s‖ +P.k+1⌉₊
  have hm: ‖s‖ +P.k+1≤ m:=Nat.le_ceil _
  have bt: (m:ℝ)≤ ‖s‖ +b:=by
    have :=Nat.ceil_lt_add_one (show 0≤ ‖s‖ +P.k+1 by positivity)
    linarith
  have c2: (1:ℝ)≤ m:=by linarith [norm_nonneg s]
  have dP:0≤I0:=setIntegral_nonneg measurableSet_Ioi (fun t _=>by
    simp only [aR,Pi.add_apply]
    exact add_nonneg (indicator_nonneg (fun _ _=>zero_le_one) _)
      (indicator_nonneg (fun t ht=>rpow_nonneg (le_of_lt (lt_trans zero_lt_one ht)) _) _))
  refine (lj P hp hC hf hg s m hm).trans ?_
  have dr: (m ! :ℝ)*p⁻¹^m≤exp ((1+log Q)* ((‖s‖ +b)*log (‖s‖ +b))):=by
    have h1: (m ! :ℝ)*p⁻¹^m≤ ((m:ℝ)*Q)^m:=by
      rw [mul_pow]
      gcongr
      · exact_mod_cast Nat.factorial_le_pow m
      · exact le_max_right _ _
    have h2: ((m:ℝ)*Q)^m=exp (m*log (m*Q)):=by
      rw [←log_pow,exp_log (by positivity)]
    have hL:1≤log (‖s‖ +b):=cD (by linarith [norm_nonneg s])
    have b0:0≤log Q:=log_nonneg hQ
    have h3: (m:ℝ)*log (m*Q)≤ (1+log Q)* ((‖s‖ +b)*log (‖s‖ +b)):=by
      rw [log_mul (by positivity) (by positivity)]
      have e1: (m:ℝ)*log m≤ (‖s‖ +b)*log (‖s‖ +b):=eT c2 bt
      have e2: (m:ℝ)*log Q≤ (‖s‖ +b)*log (‖s‖ +b)*log Q:=by
        have : (m:ℝ)≤ (‖s‖ +b)*log (‖s‖ +b):=by nlinarith
        exact mul_le_mul_of_nonneg_right this b0
      nlinarith
    rw [h2] at h1
    exact h1.trans (exp_le_exp.2 h3)
  have hE:0≤C*max 1 ‖P.ε‖ :=by positivity
  calc C*max 1 ‖P.ε‖ *m ! *p⁻¹^m*I0=C*max 1 ‖P.ε‖ *I0* (m ! *p⁻¹^m):=by ring
    _≤_:=by gcongr
end a1.a2.aX
end
section
namespace a1.a2.aX
open Real Set Filter Asymptotics HurwitzZeta
lemma ek {F:ℝ→ℝ} (hc:ContinuousOn F (Ioi 0)) {p:ℝ} (hp:0≤p)
    (h:F=O[atTop] fun x=>exp (-p*x)):
    ∃C,0≤C∧∀t,1<t→ |F t| ≤C*exp (-p*t):=by
  obtain ⟨c,hc'⟩:=h.bound
  obtain ⟨T,hT⟩:=eventually_atTop.1 hc'
  set T':=max T 1
  obtain ⟨M,hM⟩:=(isCompact_Icc (a:=(1:ℝ)) (b:=T')).exists_bound_of_continuousOn
    (hc.mono (fun x hx=>lt_of_lt_of_le zero_lt_one hx.1))
  refine ⟨max (max c 0) (max M 0*exp (p*T')),by positivity,fun t ht=> ?_⟩
  rcases le_total T' t with h1 | h1
  · have :=hT t ((le_max_left _ _).trans h1)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    exact (le_max_left _ _).trans (le_max_left _ _)
  · have h2:=hM t ⟨ht.le,h1⟩
    rw [Real.norm_eq_abs] at h2
    calc |F t| ≤ max M 0:=h2.trans (le_max_left _ _)
      _≤ max M 0* (exp (p*T')*exp (-p*t)):=by
          refine le_mul_of_one_le_right (le_max_right _ _) ?_
          rw [←exp_add,one_le_exp_iff]
          nlinarith
      _=(max M 0*exp (p*T'))*exp (-p*t):=by ring
      _≤_:=mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le
lemma lE {f g:ℝ→ℝ} {p₁ p₂ bt c2:ℝ} (hp₁:0<p₁) (hp₂:0<p₂)
    (b0:0≤bt) (_hC₂:0≤c2)
    (hf:∀t,1<t→f t≤bt*exp (-p₁*t)) (hg:∀t,1<t→ g t≤c2*exp (-p₂*t)):
    ∃p C,0<p∧0≤C∧ (∀t,1<t→f t≤C*exp (-p*t))∧
      (∀t,1<t→ g t≤C*exp (-p*t)):=by
  refine ⟨min p₁ p₂,max bt c2,lt_min hp₁ hp₂,le_max_of_le_left b0,fun t ht=> ?_,
    fun t ht=> ?_⟩
  · refine (hf t ht).trans (mul_le_mul (le_max_left _ _) (exp_le_exp.2 ?_) (exp_pos _).le
      (le_max_of_le_left b0))
    nlinarith [min_le_left p₁ p₂]
  · refine (hg t ht).trans (mul_le_mul (le_max_right _ _) (exp_le_exp.2 ?_) (exp_pos _).le
      (le_max_of_le_left b0))
    nlinarith [min_le_right p₁ p₂]
lemma lx (a:UnitAddCircle):af (hurwitzEvenFEPair a).Λ₀:=by
  obtain ⟨p₁,hp₁,h₁⟩:=isBigO_atTop_evenKernel_sub a
  obtain ⟨p₂,hp₂,h₂⟩:=isBigO_atTop_cosKernel_sub a
  obtain ⟨dP,b0,c2⟩:=ek
    ((continuousOn_evenKernel a).sub continuousOn_const) hp₁.le h₁
  obtain ⟨e3,bt,dr⟩:=ek
    ((continuousOn_cosKernel a).sub continuousOn_const) hp₂.le h₂
  obtain ⟨p,C,hp,hC,hf,hg⟩:=lE hp₁ hp₂ b0 bt c2 dr
  refine kP _ hp hC (fun t ht=> ?_) (fun t ht=> ?_)
  · have : (hurwitzEvenFEPair a).f t- (hurwitzEvenFEPair a).f₀=
        ((evenKernel a t-if a=0 then 1 else 0:ℝ):ℂ):=by
      simp only [hurwitzEvenFEPair,Function.comp_apply]
      split_ifs <;>simp
    rw [this,Complex.norm_real,Real.norm_eq_abs]
    exact hf t ht
  · have : (hurwitzEvenFEPair a).g t- (hurwitzEvenFEPair a).g₀=
        ((cosKernel a t-1:ℝ):ℂ):=by
      simp [hurwitzEvenFEPair]
    rw [this,Complex.norm_real,Real.norm_eq_abs]
    exact hg t ht
lemma iD (a:UnitAddCircle):
    af (completedHurwitzZetaEven₀ a):=by
  refine (((lx a).comp (g:=fun s=>s/2) le_rfl (fun s=> ?_)).mul
    (af.const (1/2))).congr (fun s=> ?_)
  · rw [norm_div,Complex.norm_two,add_zero]
    linarith [norm_nonneg s]
  · simp only [completedHurwitzZetaEven₀];ring
end a1.a2.aX
end
section
open Complex
namespace a1.a2
noncomputable def a6 (s:ℂ):ℂ:=s* (s-1)*completedRiemannZeta₀ s+1
theorem br:Differentiable ℂ a6:=by
  unfold a6
  have :=differentiable_completedZeta₀
  fun_prop
theorem cT {s:ℂ} (bt:s≠0) (b0:s≠1):
    a6 s=s* (s-1)*completedRiemannZeta s:=by
  have h1: (1:ℂ)-s≠0:=sub_ne_zero.mpr (Ne.symm b0)
  have h2:s-1≠0:=sub_ne_zero.mpr b0
  rw [a6,completedRiemannZeta_eq]
  field_simp
  ring
theorem b2:a6 0=1:=by simp [a6]
open aX in
theorem km {F:ℂ→ℂ} (hF:af F):
    ∃C:ℝ,∀s:ℂ, ‖F s‖ ≤C*Real.exp (C* ‖s‖ *Real.log (‖s‖ +2)):=by
  obtain ⟨K,a,b,ha,hb,h⟩:=hF
  have hK:0≤K:=af.c8 h
  set lb:=Real.log b
  have bt:0≤lb:=Real.log_nonneg (by linarith)
  set b0:=a* (2*lb+1+2*b)
  set D:=a* (b* (lb+1))
  refine ⟨max (K*Real.exp D) b0,fun s=> (h s).trans ?_⟩
  set u:= ‖s‖
  have hu:0≤u:=norm_nonneg s
  set ℓ:=Real.log (u+2)
  have hℓ2: (1/2:ℝ)≤ℓ:=by
    have :=Real.log_two_gt_d9
    have :Real.log 2≤ℓ:=Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hℓu:ℓ≤u+1:=by
    have :=Real.log_le_sub_one_of_pos (show 0<u+2 by linarith);linarith
  have hL:0≤u*ℓ:=by positivity
  have h1:Real.log (u+b)≤lb+ℓ:=by
    rw [←Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have h2:u≤2* (u*ℓ):=by nlinarith
  have key:a* ((u+b)*Real.log (u+b))≤b0* (u*ℓ)+D:=by
    have e: (u+b)*Real.log (u+b)≤ (2*lb+1+2*b)* (u*ℓ)+b* (lb+1):=by
      calc (u+b)*Real.log (u+b)≤ (u+b)* (lb+ℓ):=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _=lb*u+u*ℓ+b*lb+b*ℓ:=by ring
        _≤lb* (2* (u*ℓ))+u*ℓ+b*lb+b* (2* (u*ℓ)+1):=by
            gcongr;linarith
        _=_:=by ring
    have :=mul_le_mul_of_nonneg_left e ha
    simp only [b0,D];nlinarith
  calc K*Real.exp (a* ((u+b)*Real.log (u+b)))
      ≤K*Real.exp (b0* (u*ℓ)+D):=by gcongr
    _=K*Real.exp D*Real.exp (b0* (u*ℓ)):=by
        rw [Real.exp_add];ring
    _≤ max (K*Real.exp D) b0*Real.exp (max (K*Real.exp D) b0* (u*ℓ)):=
        mul_le_mul (le_max_left _ _)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hL))
          (Real.exp_pos _).le (le_max_of_le_left (by positivity))
    _=_:=by ring_nf
theorem c6:
    ∃C:ℝ,∀s:ℂ, ‖a6 s‖ ≤C*Real.exp (C* ‖s‖ *Real.log (‖s‖ +2)):=by
  open aX in
  have b0:af (fun s:ℂ=>s):=by
    refine ⟨1,1,3,zero_le_one,le_rfl,fun s=> ?_⟩
    have h3:1≤Real.log (‖s‖ +3):=cD (by linarith [norm_nonneg s])
    have :=Real.add_one_le_exp ‖s‖
    have : ‖s‖ ≤ (‖s‖ +3)*Real.log (‖s‖ +3):=by nlinarith [norm_nonneg s]
    have :Real.exp ‖s‖ ≤Real.exp (1* ((‖s‖ +3)*Real.log (‖s‖ +3))):=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  open aX in
  have h:af a6:=
    (((b0.mul (b0.add (af.const (-1)))).mul
      (iD 0)).add (af.const 1)).congr fun s=>by
        simp only [a6,completedRiemannZeta₀];ring
  exact km h
end a1.a2
end
section
namespace a1.a2.bu
open Complex MeasureTheory
theorem kc {ι:Type*} [Countable ι] {F:ι→ℝ→ℂ} {f:ℝ→ℂ}
    (hf:AEStronglyMeasurable f) (b0:∀i,Integrable (F i))
    (bt:Summable fun i=>∫t, ‖F i t‖) (hsum:∀t,HasSum (fun i=>F i t) (f t)):
    Integrable f:=by
  refine ⟨hf, ?_⟩
  have h1:∀t, ‖f t‖ₑ≤∑' i, ‖F i t‖ₑ:=fun t=>by
    rw [← (hsum t).tsum_eq];exact enorm_tsum_le_tsum_enorm
  unfold HasFiniteIntegral
  calc ∫⁻ t, ‖f t‖ₑ≤∫⁻ t,∑' i, ‖F i t‖ₑ:=lintegral_mono h1
    _=∑' i,∫⁻ t, ‖F i t‖ₑ:=lintegral_tsum fun i=> (b0 i).1.enorm
    _=∑' i,ENNReal.ofReal (∫t, ‖F i t‖):=by
        congr 1;funext i;rw [ofReal_integral_norm_eq_lintegral_enorm (b0 i)]
    _=ENNReal.ofReal (∑' i,∫t, ‖F i t‖):=
        (ENNReal.ofReal_tsum_of_nonneg (fun i=>integral_nonneg fun _=>norm_nonneg _)
          bt).symm
    _< ⊤ :=ENNReal.ofReal_lt_top
variable {N:ℕ} [NeZero N]
end a1.a2.bu
end
section
namespace a1.a2.bu
open Complex MeasureTheory
noncomputable def ao (x t:ℝ):ℂ:=
  (x:ℂ)^ ((2:ℂ)+t*I)/ (((2:ℂ)+t*I)* ((2:ℂ)+t*I+1))
noncomputable def aI (x:ℝ) (ρ:ℂ) (t:ℝ):ℂ:=
  (x:ℂ)^ ((2:ℂ)+t*I)/ (((2:ℂ)+t*I-ρ)* ((2:ℂ)+t*I)* ((2:ℂ)+t*I+1))
noncomputable def aC (x:ℝ) (ρ:ℂ) (t:ℝ):ℂ:=
  (1/ ((2:ℂ)+t*I-ρ)-1/ (2-ρ))*ao x t
lemma eM (t:ℝ): (2:ℂ)+t*I≠0:=fun h=>by
  have :=congrArg re h;simp at this
lemma ep (t:ℝ): (2:ℂ)+t*I+1≠0:=fun h=>by
  have :=congrArg re h;simp at this;norm_num at this
lemma eD {ρ:ℂ} (b0:ρ.re<2) (t:ℝ): (2:ℂ)+t*I-ρ≠0:=fun h=>by
  have :=congrArg re h;simp at this;linarith
lemma kG {ρ:ℂ} (b0:ρ.re<2): (2:ℂ)-ρ≠0:=fun h=>by
  have :=congrArg re h;simp at this;linarith
lemma eX (x:ℝ) (ρ:ℂ) (t:ℝ):
    aC x ρ t=aI x ρ t- (1/ (2-ρ))*ao x t:=by
  unfold aC aI ao
  simp only [div_eq_mul_inv,mul_inv]
  ring
lemma bo {x:ℝ} (hx:0<x):Integrable (ao x):=by
  have :=aK.eW 2 x two_pos hx
  unfold aK.K at this
  simp only [ofReal_ofNat] at this
  exact this
lemma cG {x:ℝ} (hx:0<x) {ρ:ℂ} (b0:ρ.re<2):
    Integrable (aI x ρ):=by
  have :=eh x 2 hx two_pos ρ (by simpa using b0)
  simp only [ofReal_ofNat] at this
  exact this
lemma el {x:ℝ} (hx:0<x) {ρ:ℂ} (b0:ρ.re<2):
    Integrable (aC x ρ):=by
  have :aC x ρ=fun t=>aI x ρ t- (1/ (2-ρ))*ao x t:=
    funext (eX x ρ)
  rw [this]
  exact (cG hx b0).sub ((bo hx).const_mul _)
lemma eJ {x:ℝ} (hx:1≤x):
    ∫t,ao x t=2*Real.pi* (1-1/ (x:ℂ)):=by
  have h:=aK.eL x 2 (by linarith) two_pos
  simp only [ofReal_ofNat] at h
  rw [show (∫t,ao x t)=_ from h,ite_eq_left_iff.2 (fun h=>absurd hx h)]
  push_cast
  ring
lemma kZ (x:ℕ) (hx:1≤x) {ρ:ℂ} (c2:ρ.re<2) (dr:ρ≠0)
    (dP:ρ≠-1):
    ∫t,aC (x:ℝ) ρ t=-(2*Real.pi)*aH x ρ:=by
  have b0: (1:ℝ)≤x:=by exact_mod_cast hx
  have bt: (0:ℝ)<x:=by linarith
  have h:=cN (x:ℝ) 2 b0 two_pos ρ (by simpa using c2) dr dP
  simp only [ofReal_ofNat,ofReal_natCast] at h
  have e3: (2* (Real.pi:ℂ))≠0:=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_pos.ne')
  have hR:∫t,aI (x:ℝ) ρ t=2*Real.pi* ((x:ℂ)^ρ/ (ρ* (ρ+1))-1/ρ
      + (x:ℂ)^ (-1:ℂ)/ (1+ρ)):=by
    rw [←h,←mul_assoc,mul_one_div_cancel e3,one_mul]
    simp [aI]
  have hK:=eJ b0
  simp_rw [eX]
  rw [integral_sub (cG bt c2) ((bo bt).const_mul _),
    integral_const_mul,hR,hK]
  simp only [ofReal_natCast]
  unfold aH
  ring
lemma kJ {x:ℝ} {ρ:ℂ} (b0:ρ.re<2) (t:ℝ):
    ‖aC x ρ t‖ ≤
      ‖(x:ℂ)^ ((2:ℂ)+t*I)/ (((2:ℂ)+t*I-ρ)* ((2:ℂ)+t*I+1))‖
        / ‖(2:ℂ)-ρ‖ :=by
  have h0:=eM t
  have h1:=ep t
  have h2:=eD b0 t
  have h3:=kG b0
  have heq:aC x ρ t=((2- ((2:ℂ)+t*I))/ ((2:ℂ)+t*I))*
      ((x:ℂ)^ ((2:ℂ)+t*I)/ (((2:ℂ)+t*I-ρ)* ((2:ℂ)+t*I+1)))
        / (2-ρ):=by
    unfold aC ao
    field_simp
    ring
  rw [heq,norm_div,norm_mul]
  gcongr
  calc ‖(2- ((2:ℂ)+t*I))/ ((2:ℂ)+t*I)‖ *_≤1*_:=by
        gcongr
        rw [norm_div,div_le_one (norm_pos_iff.2 h0)]
        have e: (2:ℂ)- ((2:ℂ)+t*I)=-(t*I):=by ring
        rw [e,norm_neg,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
        have :=abs_im_le_norm ((2:ℂ)+t*I)
        simpa using this
    _=_:=one_mul _
theorem k5:
    ∃C:ℝ,0≤C∧∀x:ℝ,0<x→∀ρ:ℂ,ρ.re<1→ρ≠0→
      ∫t, ‖aC x ρ t‖ ≤C*x^ (2:ℝ)/ ‖ρ‖ ^ (1+1/2:ℝ):=by
  obtain ⟨K,dP,hK⟩:=dY (δ:=1) (θ:=1/2) one_pos
    (by norm_num) (by norm_num)
  refine ⟨3*K,by positivity,fun x hx ρ dr bt=> ?_⟩
  obtain ⟨hint,c2⟩:=hK x 2 hx two_pos ρ (by norm_num;exact dr.le)
  simp only [ofReal_ofNat] at hint c2
  have b0:ρ.re<2:=by linarith
  have ha:1< ‖(2:ℂ)-ρ‖ :=by
    have :=re_le_norm ((2:ℂ)-ρ);simp at this;linarith
  have hr:0< ‖ρ‖ :=norm_pos_iff.2 bt
  calc ∫t, ‖aC x ρ t‖
      ≤∫t:ℝ, ‖(x:ℂ)^ ((2:ℂ)+t*I)/ (((2:ℂ)+t*I-ρ)* ((2:ℂ)+t*I+1))‖
          / ‖(2:ℂ)-ρ‖ :=
        integral_mono (el hx b0).norm (hint.norm.div_const _)
          (kJ b0)
    _=(∫t:ℝ, ‖(x:ℂ)^ ((2:ℂ)+t*I)/ (((2:ℂ)+t*I-ρ)* ((2:ℂ)+t*I+1))‖)
          / ‖(2:ℂ)-ρ‖ :=integral_div _ _
    _≤K*x^ (2:ℝ)* (1+ ‖ρ‖)^ (-(1/2:ℝ))/ ‖(2:ℂ)-ρ‖ :=by gcongr
    _≤3*K*x^ (2:ℝ)/ ‖ρ‖ ^ (1+1/2:ℝ):=by
        have hle: ‖ρ‖ ≤3* ‖(2:ℂ)-ρ‖ :=by
          have :=norm_sub_le (2:ℂ) ((2:ℂ)-ρ)
          simp at this
          linarith
        have e5: ‖ρ‖ ^ (1/2:ℝ)≤ (1+ ‖ρ‖)^ (1/2:ℝ):=
          Real.rpow_le_rpow hr.le (by linarith) (by norm_num)
        rw [Real.rpow_neg (by positivity),Real.rpow_add hr,Real.rpow_one]
        have e3:0< (1+ ‖ρ‖)^ (1/2:ℝ):=by positivity
        have e4:0< ‖ρ‖ ^ (1/2:ℝ):=by positivity
        have e6:0≤K*x^ (2:ℝ):=by positivity
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc K*x^ (2:ℝ)* ((1+ ‖ρ‖)^ (1/2:ℝ))⁻¹* (‖ρ‖ * ‖ρ‖ ^ (1/2:ℝ))
            ≤K*x^ (2:ℝ)* ((1+ ‖ρ‖)^ (1/2:ℝ))⁻¹
                * (3* ‖(2:ℂ)-ρ‖ * (1+ ‖ρ‖)^ (1/2:ℝ)):=by
              gcongr
          _=3*K*x^ (2:ℝ)* ‖(2:ℂ)-ρ‖ :=by
              field_simp
end a1.a2.bu
end
section
namespace a1.a2
open Complex ArithmeticFunction MeasureTheory bu
open scoped Classical
variable {N:ℕ} [NeZero N]
end a1.a2
end
section
namespace a1.a2.an
open Complex
lemma lV (x:ℕ) (hx:1≤x) {ρ:ℂ} (b0:ρ.re=1/2):
    aH x ρ=2/ (ρ* (2-ρ))- (3/ (x:ℂ))/ ((2-ρ)* (1+ρ))
      - (x:ℂ)^ρ/ (ρ* (ρ+1)):=by
  have h0:ρ≠0:=fun h=>by rw [h] at b0;norm_num at b0
  have h2: (2:ℂ)-ρ≠0:=fun h=>by
    have :=congrArg Complex.re h;simp [b0] at this;norm_num at this
  have h1: (1:ℂ)+ρ≠0:=fun h=>by
    have :=congrArg Complex.re h;simp [b0] at this;norm_num at this
  have bt:ρ+1≠0:=by rwa [add_comm]
  have c2: (x:ℂ)≠0:=by exact_mod_cast (show x≠0 by omega)
  unfold aH
  rw [cpow_neg_one]
  field_simp
  ring
lemma lW {ρ:ℂ} (b0:ρ.re=1/2): ‖(2:ℂ)-ρ‖ = ‖ρ+1‖ :=by
  rw [←Complex.norm_conj (ρ+1)]
  congr 1
  apply Complex.ext <;>norm_num [b0]
lemma lT {ρ:ℂ} (b0:ρ.re=1/2): ‖ρ‖ ≤ ‖ρ+1‖ :=by
  rw [Complex.norm_def,Complex.norm_def]
  apply Real.sqrt_le_sqrt
  simp [Complex.normSq_apply,b0]
  norm_num
end a1.a2.an
namespace a1.a2
open Complex an
end a1.a2
end
section
open Real ArithmeticFunction
namespace a1.a2.an
lemma eZ (f:ℕ→ℝ) (n:ℕ):
    LSeries.term (fun n=> (f n:ℂ)) 2 n=((f n/ (n:ℝ)^2:ℝ):ℂ):=by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn,Complex.cpow_ofNat]
    push_cast
    rfl
lemma c5 (f:ℕ→ℝ):
    LSeries (fun n=> (f n:ℂ)) 2=((∑' n:ℕ,f n/ (n:ℝ)^2:ℝ):ℂ):=by
  rw [LSeries,Complex.ofReal_tsum]
  exact tsum_congr (eZ f)
lemma kF (f:ℕ→ℝ) (h:LSeriesSummable (fun n=> (f n:ℂ)) 2):
    Summable fun n:ℕ=>f n/ (n:ℝ)^2:=by
  have :LSeries.term (fun n=> (f n:ℂ)) 2=
      fun n=> ((f n/ (n:ℝ)^2:ℝ):ℂ):=funext (eZ f)
  rw [LSeriesSummable,this] at h
  exact Complex.summable_ofReal.mp h
lemma bE:1< (2:ℂ).re:=by norm_num
lemma l8:Summable fun n:ℕ=>Real.log n/ (n:ℝ)^2:=by
  refine kF (fun n=>Real.log n) ?_
  have :=(LSeriesSummable_vonMangoldt bE).convolution (LSeriesSummable_one_iff.mpr bE)
  rw [convolution_vonMangoldt_const_one] at this
  convert this using 2 with n
  simp [Complex.natCast_log]
lemma lQ:
    (∑' n:ℕ,(Λ n:ℝ)/ (n:ℝ)^2)* (∑' n:ℕ,(1:ℝ)/ (n:ℝ)^2)=
      ∑' n:ℕ,Real.log n/ (n:ℝ)^2:=by
  have h:=LSeries_convolution' (LSeriesSummable_vonMangoldt bE)
    (LSeriesSummable_one_iff.mpr bE)
  rw [convolution_vonMangoldt_const_one] at h
  have e1:=c5 (fun n=> (Λ n:ℝ))
  have e2:=c5 (fun _=> (1:ℝ))
  have e3:=c5 (fun n:ℕ=>Real.log n)
  have h1: (1:ℕ→ℂ)=fun _=> ((1:ℝ):ℂ):=by ext;simp
  have h3: (fun n:ℕ=>Complex.log n)=fun n:ℕ=> ((Real.log n:ℝ):ℂ):=by
    ext n;simp [Complex.natCast_log]
  rw [h1,h3,e1,e2,e3] at h
  exact_mod_cast h.symm
lemma lO {c y:ℝ} (hc:2≤c) (dP:c≤y):
    Real.log y/y^2≤Real.log c/c^2:=by
  have bt:0<c:=by linarith
  have c2:0<y:=by linarith
  have hL:2/3≤Real.log c:=by
    have :=Real.log_le_log (by norm_num) hc
    linarith [Real.log_two_gt_d9]
  have b0:Real.log y-Real.log c≤y/c-1:=by
    rw [←Real.log_div c2.ne' bt.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have dr: (Real.log y-Real.log c)*c≤y-c:=by
    have :y/c-1=(y-c)/c:=by field_simp
    rw [this,le_div_iff₀ bt] at b0;exact b0
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1:0≤y-c:=by linarith
  have : (y-c)*c≤Real.log c* (y-c)* (y+c):=by
    have :c≤Real.log c* (y+c):=by nlinarith
    nlinarith
  nlinarith
noncomputable def G2 (x:ℝ):ℝ:=(Real.log x+1)/x
lemma eI {t:ℝ} (ht:0<t):
    HasDerivAt G2 (-(Real.log t/t^2)) t:=by
  have h1:HasDerivAt (fun x=>Real.log x+1) (t⁻¹) t:=
    (Real.hasDerivAt_log ht.ne').add_const 1
  have :=h1.div (hasDerivAt_id' t) ht.ne'
  unfold G2
  convert this using 1
  all_goals try with_reducible_and_instances rfl
  field_simp
  ring
lemma lP {x:ℝ} (hx:2≤x):
    Real.log (x+1)/ (x+1)^2≤G2 x-G2 (x+1):=by
  obtain ⟨c,hc,b0⟩:=exists_hasDerivAt_eq_slope G2 (fun t=>-(Real.log t/t^2))
    (by linarith :x<x+1)
    (fun t ht=> (eI (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (fun t ht=>eI (by linarith [ht.1]))
  have :G2 x-G2 (x+1)=Real.log c/c^2:=by
    rw [show x+1-x=1 by ring,div_one] at b0
    linarith
  rw [this]
  exact lO (by linarith [hc.1]) hc.2.le
lemma lJ {x:ℝ} (hx:1≤x):0≤G2 x:=by
  unfold G2
  have :=Real.log_nonneg hx
  have :0<x:=by linarith
  positivity
lemma lM (K:ℕ) (hK:3≤K):
    ∑' i:ℕ,Real.log ((i+K:ℕ):ℝ)/ (((i+K:ℕ):ℝ))^2≤G2 ((K:ℝ)-1):=by
  have bt: (3:ℝ)≤K:=by exact_mod_cast hK
  refine Real.tsum_le_of_sum_range_le (fun i=> ?_) (fun M=> ?_)
  · have : (1:ℝ)≤ ((i+K:ℕ):ℝ):=by push_cast;linarith [(i.cast_nonneg: (0:ℝ)≤ i)]
    have :=Real.log_nonneg this
    positivity
  · have b0:=Finset.sum_range_sub' (fun i:ℕ=>G2 ((K:ℝ)-1+i)) M
    simp only [Nat.cast_zero,add_zero] at b0
    have hG:0≤G2 ((K:ℝ)-1+M):=
      lJ (by linarith [(M.cast_nonneg: (0:ℝ)≤M)])
    refine le_trans (Finset.sum_le_sum (fun i _=> ?_)) (le_of_eq_of_le b0 (by linarith))
    have hx: (2:ℝ)≤ (K:ℝ)-1+i:=by linarith [(i.cast_nonneg: (0:ℝ)≤ i)]
    have :=lP hx
    push_cast
    rw [show (K:ℝ)-1+ ((i:ℝ)+1)=(K:ℝ)-1+i+1 by ring,
      show (i:ℝ)+K=(K:ℝ)-1+i+1 by ring]
    exact this
lemma lS:∑' n:ℕ,Real.log n/ (n:ℝ)^2≤0.962:=by
  obtain ⟨l2,l3,l5,-,-,-,-,-⟩:=d4.ld
  have hD:=(l8.sum_add_tsum_nat_add 7).symm
  have b0:=lM 7 (by norm_num)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at hD
  norm_num at hD b0
  unfold G2 at b0
  have e4:Real.log 4=2*Real.log 2:=by
    rw [show (4:ℝ)=2^2 by norm_num];simp [Real.log_mul,Real.log_pow]
  have e6:Real.log 6=Real.log 2+Real.log 3:=by
    rw [show (6:ℝ)=2*3 by norm_num];simp [Real.log_mul,Real.log_pow]
  rw [hD]
  norm_num [e4,e6] at b0⊢
  linarith
lemma lR:∑' n:ℕ,(Λ n:ℝ)/ (n:ℝ)^2≤0.6:=by
  have hmul:=lQ
  have hZ:∑' n:ℕ,(1:ℝ)/ (n:ℝ)^2=π^2/6:=hasSum_zeta_two.tsum_eq
  have hD:=lS
  have hS:0≤∑' n:ℕ,(Λ n:ℝ)/ (n:ℝ)^2:=
    tsum_nonneg fun n=>div_nonneg vonMangoldt_nonneg (by positivity)
  rw [hZ] at hmul
  have b0: (1.643:ℝ)≤π^2/6:=by
    nlinarith [Real.pi_gt_d2,mul_self_le_mul_self (by norm_num : (0:ℝ)≤3.14) Real.pi_gt_d2.le]
  set S:=∑' n:ℕ,(Λ n:ℝ)/ (n:ℝ)^2
  by_contra h
  have h':=(not_le.mp h).le
  nlinarith [mul_le_mul h' b0 (by norm_num) hS]
end a1.a2.an
namespace a1.a2
open Complex an
variable {N:ℕ} [NeZero N]
end a1.a2
end
section
open Complex Filter Topology Set
namespace a1.a2.an
noncomputable def rD (x:ℝ):ℝ:=deriv (Real.log∘Real.Gamma) x
lemma c4 {x:ℝ} (hx:0<x):digamma (x:ℂ)=(rD x:ℂ):=by
  have bt:∀m:ℕ,(x:ℂ)≠-m:=fun m h=>by
    have :=congrArg Complex.re h
    simp at this
    linarith [m.cast_nonneg (α:=ℝ)]
  have b0:∀m:ℕ,x≠-m:=fun m h=>by linarith [m.cast_nonneg (α:=ℝ)]
  have h1:=((Complex.differentiableAt_Gamma _ bt).hasDerivAt).comp_ofReal
  have h2:=((Real.differentiableAt_Gamma b0).hasDerivAt).ofReal_comp
  have heq: (fun t:ℝ=>Complex.Gamma (t:ℂ))=fun t=> ((Real.Gamma t:ℝ):ℂ):=
    funext Complex.Gamma_ofReal
  rw [heq] at h1
  have hd:=h1.unique h2
  rw [digamma_def,logDeriv_apply,hd,Complex.Gamma_ofReal,rD,Function.comp_def,
    deriv.log (Real.differentiableAt_Gamma b0) (Real.Gamma_pos_of_pos hx).ne']
  push_cast
  rfl
lemma bs {x:ℝ} (hx:1<x):Real.log (x-1)≤rD x∧rD x≤Real.log x:=by
  let f:=Real.log∘Real.Gamma
  have hc:ConvexOn ℝ (Ioi 0) f:=Real.convexOn_log_Gamma
  have h_rec (y:ℝ) (hy:0<y):f (y+1)=f y+Real.log y:=by
    simp only [f,Function.comp_apply,Real.Gamma_add_one hy.ne',
      Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne',add_comm]
  have b0 {y:ℝ} (hy:0<y):DifferentiableAt ℝ f y:=by
    refine ((Real.differentiableAt_Gamma ?_).log (Real.Gamma_ne_zero ?_))<;>
    exact fun m↦ne_of_gt (by linarith [m.cast_nonneg (α:=ℝ)])
  constructor
  · refine (le_of_eq ?_).trans (hc.slope_le_deriv (mem_Ioi.mpr (by linarith : (0:ℝ)<x-1))
      (mem_Ioi.mpr (by linarith : (0:ℝ)<x)) (by linarith) (b0 (by linarith)))
    rw [slope_def_field,show x- (x-1)=(1:ℝ) by ring,div_one]
    have :=h_rec (x-1) (by linarith)
    rw [show x-1+1=x by ring] at this
    linarith
  · refine (hc.deriv_le_slope (mem_Ioi.mpr (by linarith : (0:ℝ)<x))
      (mem_Ioi.mpr (by linarith : (0:ℝ)<x+1)) (by linarith) (b0 (by linarith))).trans
      (le_of_eq ?_)
    rw [slope_def_field,show x+1-x=(1:ℝ) by ring,div_one,h_rec x (by linarith)]
    ring
lemma bK {a b:ℝ} (ha:0<a) (hb:0<b):Real.log a-Real.log b≤a/b-1:=by
  rw [←Real.log_div ha.ne' hb.ne']
  exact Real.log_le_sub_one_of_pos (by positivity)
lemma lB {x:ℝ} (hx:0<x):
    Tendsto (fun n:ℕ=>rD (x+n)-rD (1+n)) atTop (𝓝 0):=by
  have hC:=tendsto_const_div_atTop_nhds_zero_nat (x+4)
  have b0:=hC.neg
  rw [neg_zero] at b0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' b0 hC ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have bt: (2:ℝ)≤n:=by exact_mod_cast hn
    obtain ⟨l1,-⟩:=bs (x:=x+n) (by linarith)
    obtain ⟨-,u2⟩:=bs (x:=1+n) (by linarith)
    have :=bK (a:=1+n) (b:=x+n-1) (by linarith) (by linarith)
    have hq: (1+n)/ (x+n-1)-1≤ (x+4)/n:=by
      rw [div_sub_one (by linarith),div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have bt: (2:ℝ)≤n:=by exact_mod_cast hn
    obtain ⟨-,u1⟩:=bs (x:=x+n) (by linarith)
    obtain ⟨l2,-⟩:=bs (x:=1+n) (by linarith)
    rw [show 1+ (n:ℝ)-1=n by ring] at l2
    have :=bK (a:=x+n) (b:=n) (by linarith) (by linarith)
    have hq: (x+n)/n-1≤ (x+4)/n:=by
      rw [div_sub_one (by linarith)]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith
lemma norm_term_le {w:ℂ} (hw:1/2<w.re) (k:ℕ):
    ‖1/ ((k:ℂ)+1)-1/ ((k:ℂ)+w)‖ ≤2* (‖w‖ +1)/ ((k:ℝ)+1)^2:=by
  have bt: ((k:ℂ)+1)≠0:=by exact_mod_cast (Nat.succ_ne_zero k)
  have b0: ((k:ℝ)+1)/2≤ ‖(k:ℂ)+w‖ :=by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp
    linarith [k.cast_nonneg (α:=ℝ)]
  have c2: ((k:ℂ)+w)≠0:=by
    intro h;rw [h,norm_zero] at b0;linarith [k.cast_nonneg (α:=ℝ)]
  rw [div_sub_div _ _ bt c2,norm_div,norm_mul]
  have e1: ‖(k:ℂ)+1‖ =(k:ℝ)+1:=by exact_mod_cast Complex.norm_natCast (k+1)
  rw [e1]
  have dr: ‖1* ((k:ℂ)+w)- (k+1)*1‖ ≤ ‖w‖ +1:=by
    rw [show 1* ((k:ℂ)+w)- (k+1)*1=w-1 by ring]
    exact (norm_sub_le _ _).trans (by simp)
  have dP: (0:ℝ)<k+1:=by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have :0≤ ‖w‖ +1:=by positivity
  calc ‖1* ((k:ℂ)+w)- (k+1)*1‖ * ((k:ℝ)+1)^2
      ≤ (‖w‖ +1)* ((k:ℝ)+1)^2:=by gcongr
    _≤2* (‖w‖ +1)* (((k:ℝ)+1)* ‖(k:ℂ)+w‖):=by
      nlinarith [mul_le_mul_of_nonneg_left b0 (by positivity :0≤2* (‖w‖ +1)* ((k:ℝ)+1))]
lemma eu:Summable fun k:ℕ=>1/ ((k:ℝ)+1)^2:=by
  have :=(summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa using this
lemma eK {w:ℂ} (hw:1/2<w.re):
    Summable fun k:ℕ=>1/ ((k:ℂ)+1)-1/ ((k:ℂ)+w):=by
  refine Summable.of_norm_bounded ?_ (norm_term_le hw)
  exact (eu.mul_left (2* (‖w‖ +1))).congr (fun k=>by ring)
lemma kj {x:ℝ} (hx:1/2<x):
    HasSum (fun k:ℕ=>1/ ((k:ℂ)+1)-1/ ((k:ℂ)+x)) (digamma x-digamma 1):=by
  have dr:0<x:=by linarith
  have c2:∀m:ℕ,(x:ℂ)≠-m:=fun m h=>by
    have :=congrArg Complex.re h
    simp at this
    linarith [m.cast_nonneg (α:=ℝ)]
  have bt:∀m:ℕ,(1:ℂ)≠-m:=fun m h=>by
    have :=congrArg Complex.re h
    simp at this
    linarith [m.cast_nonneg (α:=ℝ)]
  have b0:∀n:ℕ,∑k∈Finset.range n,(1/ ((k:ℂ)+1)-1/ ((k:ℂ)+x))=
      (digamma x-digamma 1)- (digamma ((x+n:ℝ):ℂ)-digamma ((1+n:ℝ):ℂ)):=by
    intro n
    push_cast
    rw [c9 c2 n,c9 bt n,Finset.sum_sub_distrib]
    simp only [one_div,add_comm (1:ℂ),add_comm (x:ℂ)]
    ring
  have hs:=eK (w:=(x:ℂ)) (by simpa using hx)
  rw [hs.hasSum_iff_tendsto_nat]
  simp_rw [b0]
  rw [show nhds (digamma (x:ℂ)-digamma 1)=nhds (digamma (x:ℂ)-digamma 1-0) by simp]
  refine tendsto_const_nhds.sub ?_
  have : (fun n:ℕ=>digamma ((x+n:ℝ):ℂ)-digamma ((1+n:ℝ):ℂ))=
      fun n:ℕ=> ((rD (x+n)-rD (1+n):ℝ):ℂ):=by
    funext n
    rw [c4 (by positivity),c4 (by positivity)]
    push_cast;ring
  rw [this,show (0:ℂ)=((0:ℝ):ℂ) by simp]
  exact (Complex.continuous_ofReal.tendsto _).comp (lB dr)
lemma jz:
    DifferentiableOn ℂ digamma {z:ℂ | 0<z.re}:=by
  have ho:IsOpen {z:ℂ | 0<z.re}:=isOpen_lt continuous_const continuous_re
  have b0:∀z∈ {z:ℂ | 0<z.re},∀m:ℕ,z≠-m:=fun z hz m h=>by
    rw [h] at hz;simp at hz;linarith [m.cast_nonneg (α:=ℝ)]
  have hG:DifferentiableOn ℂ Gamma {z:ℂ | 0<z.re}:=fun z hz=>
    (Complex.differentiableAt_Gamma z (b0 z hz)).differentiableWithinAt
  have :digamma=fun z=>deriv Gamma z/Gamma z:=by
    funext z;rw [digamma_def,logDeriv_apply]
  rw [this]
  exact (hG.deriv ho).div hG (fun z hz=>Complex.Gamma_ne_zero_of_re_pos hz)
lemma jT (R:ℝ):
    DifferentiableOn ℂ (fun z=>∑' k:ℕ,(1/ ((k:ℂ)+1)-1/ ((k:ℂ)+z)))
      ({z:ℂ | 1/2<z.re}∩Metric.ball 0 R):=by
  refine differentiableOn_tsum_of_summable_norm (u:=fun k:ℕ=>2* (R+1)/ ((k:ℝ)+1)^2)
    (F:=fun (k:ℕ) (z:ℂ)=>1/ ((k:ℂ)+1)-1/ ((k:ℂ)+z))
    ?_ (fun k=> ?_) ((isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball)
    (fun k z hz=> ?_)
  · exact (eu.mul_left (2* (R+1))).congr (fun k=>by ring)
  · intro z hz
    have b0: (k:ℂ)+z≠0:=by
      intro h
      have h1:=congrArg Complex.re h
      have h2:1/2<z.re:=hz.1
      simp only [add_re,natCast_re,zero_re] at h1
      linarith [k.cast_nonneg (α:=ℝ)]
    have :DifferentiableAt ℂ (fun z:ℂ=>1/ ((k:ℂ)+1)-1/ ((k:ℂ)+z)) z:=by
      fun_prop (disch:=exact b0)
    exact this.differentiableWithinAt
  · refine (norm_term_le hz.1 k).trans ?_
    have bt: ‖z‖ <R:=by simpa using hz.2
    gcongr
lemma kX:
    ∃ᶠ z in 𝓝[≠] (1:ℂ),(digamma z-digamma 1)=
      ∑' k:ℕ,(1/ ((k:ℂ)+1)-1/ ((k:ℂ)+z)):=by
  let u:ℕ→ℂ:=fun n=> ((1+1/ ((n:ℝ)+1):ℝ):ℂ)
  have hu:Tendsto u atTop (𝓝[≠] (1:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall (fun n=> ?_)⟩
    · have :=(tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1:ℝ))
      rw [add_zero] at this
      have :=(Complex.continuous_ofReal.tendsto _).comp this
      simpa [u,Function.comp_def] using this
    · simp only [mem_compl_iff,mem_singleton_iff,u]
      intro h
      have h1:=congrArg Complex.re h
      simp only [ofReal_re,one_re] at h1
      have : (0:ℝ)<1/ ((n:ℝ)+1):=by positivity
      linarith
  refine hu.frequently (Frequently.of_forall (fun n=> ?_))
  have hx:1/2< (1+1/ ((n:ℝ)+1)):=by
    have :0<1/ ((n:ℝ)+1):=by positivity
    linarith
  exact (kj hx).tsum_eq.symm
theorem cU {w:ℂ} (hw:1/2<w.re):
    HasSum (fun k:ℕ=>1/ ((k:ℂ)+1)-1/ ((k:ℂ)+w)) (digamma w-digamma 1):=by
  have b0:IsOpen ({z:ℂ | 1/2<z.re}∩Metric.ball 0 (‖w‖ +2)):=
    (isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball
  have c2:IsPreconnected ({z:ℂ | 1/2<z.re}∩Metric.ball 0 (‖w‖ +2)):=
    ((convex_halfSpace_re_gt _).inter (convex_ball _ _)).isPreconnected
  have hF:DifferentiableOn ℂ (fun z=>digamma z-digamma 1)
      ({z:ℂ | 1/2<z.re}∩Metric.ball 0 (‖w‖ +2)):=by
    refine (jz.mono (fun z hz=> ?_)).sub_const _
    have h:1/2<z.re:=hz.1
    show 0<z.re
    linarith
  have bt: (1:ℂ)∈ ({z:ℂ | 1/2<z.re}∩Metric.ball 0 (‖w‖ +2)):=
    ⟨by norm_num,by rw [Metric.mem_ball,dist_zero_right,norm_one];linarith [norm_nonneg w]⟩
  have heq:=(hF.analyticOnNhd b0).eqOn_of_preconnected_of_frequently_eq
    ((jT _).analyticOnNhd b0) c2 bt kX
  have dr:w∈ ({z:ℂ | 1/2<z.re}∩Metric.ball 0 (‖w‖ +2)):=⟨hw,by simp⟩
  have :=heq dr
  simp only at this
  rw [this]
  exact (eK hw).hasSum
end a1.a2.an
end
section
open Filter Topology
namespace a1.a2.an
noncomputable def tau (x:ℝ) (m:ℕ):ℝ:=
  if m=0 then (1-1/x)/2- (Real.log x-1+1/x)
  else if m=1 then (1-1/x)/3- (1-1/x-1/x*Real.log x)
  else (1-1/x)/ (2+m)- ((1/x)^m/ (m* (m-1))+1/m- (1/x)/ (m-1))
lemma lN (y p M K:ℝ) (b0:0≤p) (hp:p≤y) (hK:0≤K) (hM:2* (K+1)≤M):
    -(1/2)* (1/ ((K+1)* (K+2)))≤
      (1-y)/ (2+M)- (p/ (M* (M-1))+1/M-y/ (M-1)):=by
  have h1:M-1≠0:=by intro h;linarith
  have h2:M≠0:=by intro h;linarith
  have h3:2+M≠0:=by intro h;linarith
  have h4:K+1≠0:=by intro h;linarith
  have h5:K+2≠0:=by intro h;linarith
  have e: (1-y)/ (2+M)- (p/ (M* (M-1))+1/M-y/ (M-1))
      - -(1/2)* (1/ ((K+1)* (K+2)))=
      ((M-1)* (M^2+2*M-8-4*K^2-12*K)+ (K+1)* (K+2)* (4*M-4)*y
        +2* (K+1)* (K+2)* (M+2)* (y-p))/ (2*M* (K+1)* (K+2)* (M-1)* (2+M)):=by
    field_simp
    ring
  rw [←sub_nonneg,e]
  have hy:0≤y:=b0.trans hp
  apply div_nonneg
  · have :0≤M^2+2*M-8-4*K^2-12*K:=by nlinarith
    have :0≤ (M-1)* (M^2+2*M-8-4*K^2-12*K):=mul_nonneg (by linarith) this
    have :0≤ (K+1)* (K+2)* (4*M-4)*y:=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) hy
    have :0≤2* (K+1)* (K+2)* (M+2)* (y-p):=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    linarith
  · have :0≤M-1:=by linarith
    have :0≤M:=by linarith
    positivity
lemma lK (y p K:ℝ) (bt:0≤p) (hy:0≤y) (hK:0≤K):
    (1-y)/ (2+2* (K+1))- (p/ (2* (K+1)* (2* (K+1)-1))+1/ (2* (K+1))
      -y/ (2* (K+1)-1))≤ (3*y-1)/2* (1/ ((K+1)* (K+2))):=by
  have h1:2*K+1≠0:=by intro h;linarith
  have b0:2* (K+1)-1≠0:=by intro h;linarith
  have h4:K+1≠0:=by intro h;linarith
  have h5:K+2≠0:=by intro h;linarith
  have e: (3*y-1)/2* (1/ ((K+1)* (K+2)))- ((1-y)/ (2+2* (K+1))-
      (p/ (2* (K+1)* (2* (K+1)-1))+1/ (2* (K+1))-y/ (2* (K+1)-1)))=
      (K*p+3*K*y+2*p)/ (2* (K+1)* (K+2)* (2*K+1)):=by
    field_simp
    ring
  rw [←sub_nonneg,e]
  positivity
lemma lL (y p K:ℝ) (b0:0≤p) (hy:0≤y) (hK:0≤K):
    (1-y)/ (2+ (2* (K+1)+1))- (p/ ((2* (K+1)+1)* (2* (K+1)+1-1))
      +1/ (2* (K+1)+1)-y/ (2* (K+1)+1-1))
      ≤3*y/4* (1/ ((K+1)* (K+2))):=by
  have h1:2*K+3≠0:=by intro h;linarith
  have h2:2*K+5≠0:=by intro h;linarith
  have h4:K+1≠0:=by intro h;linarith
  have h5:K+2≠0:=by intro h;linarith
  have e:3*y/4* (1/ ((K+1)* (K+2)))- ((1-y)/ (2+ (2* (K+1)+1))-
      (p/ ((2* (K+1)+1)* (2* (K+1)+1-1))+1/ (2* (K+1)+1)
        -y/ (2* (K+1)+1-1)))=
      (4*K^2*p+8*K^2+18*K*p+6*K*y+24*K+20*p+9*y+16)/
        (4* (K+1)* (K+2)* (2*K+3)* (2*K+5)):=by
    field_simp
    ring
  rw [←sub_nonneg,e]
  positivity
lemma f6 (x:ℝ) (hx:1≤x) (k:ℕ) (m:ℕ) (hm:2* (k+1)≤ m):
    -(1/2)* (1/ (((k:ℝ)+1)* ((k:ℝ)+2)))≤tau x m:=by
  have b0:m≠0:=by omega
  have bt:m≠1:=by omega
  simp only [tau,b0,bt,ite_false]
  have c2:0<1/x:=by positivity
  have dr:1/x≤1:=by rw [div_le_one (by linarith)];exact hx
  exact lN _ _ _ _ (by positivity) (pow_le_of_le_one c2.le dr b0) (Nat.cast_nonneg k)
    (by exact_mod_cast hm)
lemma eS (x:ℝ) (hx:1≤x) (k:ℕ):
    tau x (2* (k+1))≤ (3* (1/x)-1)/2* (1/ (((k:ℝ)+1)* ((k:ℝ)+2))):=by
  have b0:2* (k+1)≠0:=by omega
  have bt:2* (k+1)≠1:=by omega
  simp only [tau,b0,bt,ite_false]
  have c2:0<1/x:=by positivity
  have :=lK (1/x) ((1/x)^ (2* (k+1))) k (by positivity) c2.le (Nat.cast_nonneg k)
  push_cast
  exact this
lemma lG (x:ℝ) (hx:1≤x) (k:ℕ):
    tau x (2* (k+1)+1)≤3* (1/x)/4* (1/ (((k:ℝ)+1)* ((k:ℝ)+2))):=by
  have b0:2* (k+1)+1≠0:=by omega
  have bt:2* (k+1)+1≠1:=by omega
  simp only [tau,b0,bt,ite_false]
  have c2:0<1/x:=by positivity
  have :=lL (1/x) ((1/x)^ (2* (k+1)+1)) k (by positivity) c2.le
    (Nat.cast_nonneg k)
  push_cast
  exact this
lemma aV:HasSum (fun k:ℕ=>1/ (((k:ℝ)+1)* ((k:ℝ)+2))) 1:=by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k=>by positivity)]
  have b0:∀n:ℕ,∑i∈Finset.range n,1/ (((i:ℝ)+1)* ((i:ℝ)+2))=
      1-1/ ((n:ℝ)+1):=by
    intro n
    have :=Finset.sum_range_sub' (fun i:ℕ=>1/ ((i:ℝ)+1)) n
    simp only [Nat.cast_zero,zero_add,div_one,Nat.cast_add,Nat.cast_one] at this
    rw [←this]
    refine Finset.sum_congr rfl (fun i _=> ?_)
    field_simp
    ring
  simp_rw [b0]
  have :=tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1:ℝ)
  simpa using this
theorem ly (x:ℝ) (hx:1≤x) (a:ℕ) (ha:a≤1):
    Summable (fun k:ℕ=>tau x (2*k+a))∧
      |∑' k:ℕ,tau x (2*k+a)| ≤Real.log x+1:=by
  set y:=1/x with hy
  have e3:0<y:=by positivity
  have e5:y≤1:=by rw [hy,div_le_one (by linarith)];exact hx
  have hL:0≤Real.log x:=Real.log_nonneg hx
  have e4:1-y≤Real.log x:=by
    have :=Real.one_sub_inv_le_log_of_pos (by linarith :0<x)
    rwa [hy,one_div]
  set u:ℕ→ℝ:=fun k=>1/ (((k:ℝ)+1)* ((k:ℝ)+2)) with hu
  have c2:∀k,0≤u k:=fun k=>by positivity
  set B:ℝ:=if a=0 then (3*y-1)/2 else 3*y/4 with hB
  have dr:∀k:ℕ,tau x (2* (k+1)+a)≤B*u k:=by
    intro k
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
    · simp only [hB,↓reduceIte];exact eS x hx k
    · simp only [hB,one_ne_zero,ite_false];exact lG x hx k
  have bt:∀k:ℕ,-(1/2)*u k≤tau x (2* (k+1)+a):=
    fun k=>f6 x hx k _ (by omega)
  have dP: |B| ≤1:=by
    rw [hB];split_ifs <;>rw [abs_le]<;>constructor <;>linarith
  have hg:Summable (fun k:ℕ=>tau x (2* (k+1)+a)):=by
    refine Summable.of_norm_bounded aV.summable (fun k=> ?_)
    rw [Real.norm_eq_abs,abs_le]
    have h1:=dr k
    have h2:=bt k
    have h3:B*u k≤u k:=by
      have :=(abs_le.mp dP).2
      nlinarith [c2 k]
    constructor <;>nlinarith [c2 k]
  have hS:Summable (fun k:ℕ=>tau x (2*k+a)):=by
    exact (summable_nat_add_iff 1).mp hg
  refine ⟨hS, ?_⟩
  rw [hS.tsum_eq_zero_add]
  have e1: (fun k:ℕ=>tau x (2* (k+1)+a))=fun k:ℕ=>tau x (2* (k+1)+a):=rfl
  have hle:∑' k:ℕ,tau x (2* (k+1)+a)≤B:=by
    have :=Summable.tsum_le_tsum dr hg (aV.summable.mul_left B)
    rwa [tsum_mul_left,aV.tsum_eq,mul_one] at this
  have b0:-(1/2)≤∑' k:ℕ,tau x (2* (k+1)+a):=by
    have :=Summable.tsum_le_tsum bt (aV.summable.mul_left _) hg
    rwa [tsum_mul_left,aV.tsum_eq,mul_one] at this
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
  · simp only [hB,ite_true] at hle
    simp only [mul_zero,add_zero,tau,ite_true] at hle b0⊢
    rw [←hy] at *
    rw [abs_le];constructor <;>linarith
  · simp only [hB,one_ne_zero,ite_false] at hle
    simp only [mul_zero,zero_add,tau,ite_true,one_ne_zero,ite_false] at hle b0⊢
    rw [←hy] at *
    have e6:y*Real.log x≤Real.log x:=by nlinarith
    rw [abs_le];constructor <;>nlinarith [mul_nonneg e3.le hL]
end a1.a2.an
end
section
open Complex MeasureTheory Filter Topology
namespace a1.a2.an
lemma kd {N:ℕ} (χ:DirichletCharacter ℂ N) {s:ℂ} (hs:1<s.re):
    HasSum (fun k:ℕ=>1/ (2+ ((2*k+aw χ:ℕ):ℂ))
        -1/ (s+ ((2*k+aw χ:ℕ):ℂ)))
      (aE χ s-aE χ 2):=by
  have bt: (0:ℝ)≤ (aw χ:ℝ):=Nat.cast_nonneg _
  have hw:1/2< ((s+ (aw χ:ℂ))/2).re:=by
    simp only [div_re,add_re,natCast_re,re_ofNat]
    norm_num
    linarith
  have b0:1/2< ((2+ (aw χ:ℂ))/2).re:=by
    simp only [div_re,add_re,natCast_re,re_ofNat]
    norm_num
    linarith
  have h:=((cU hw).sub (cU b0)).mul_left (1/2)
  unfold aE
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  · funext k
    have hh (u z:ℂ):1/2* (1/ (u+z/2))=1/ (2*u+z):=by
      rw [one_div_mul_one_div];congr 1;ring
    rw [show (1/2:ℂ)* (1/ ((k:ℂ)+1)-1/ ((k:ℂ)+ (s+ (aw χ:ℂ))/2)
        - (1/ ((k:ℂ)+1)-1/ ((k:ℂ)+ (2+ (aw χ:ℂ))/2)))
        =1/2* (1/ ((k:ℂ)+ (2+ (aw χ:ℂ))/2))
          -1/2* (1/ ((k:ℂ)+ (s+ (aw χ:ℂ))/2)) by ring,hh,hh]
    push_cast
    congr 1<;>congr 1<;>ring
  · ring
noncomputable def aB (x:ℕ) (m:ℕ) (t:ℝ):ℂ:=
  (1/ (2+ (m:ℂ))-1/ (((2:ℂ)+t*I)+ (m:ℂ)))* (x:ℂ)^ ((2:ℂ)+t*I)
    / (((2:ℂ)+t*I)* ((2:ℂ)+t*I+1))
lemma f0 (x m:ℕ) (t:ℝ):aB x m t=
    1/ (2+ (m:ℂ))* ((x:ℂ)^ ((2:ℂ)+t*I)/
      (((2:ℂ)+t*I)* ((2:ℂ)+t*I+1)))
    - (x:ℂ)^ ((2:ℂ)+t*I)/
      (((2:ℂ)+t*I- -(m:ℂ))* ((2:ℂ)+t*I)* ((2:ℂ)+t*I+1)):=by
  have hm: (0:ℝ)≤ m:=m.cast_nonneg
  have h0: (2:ℂ)+t*I≠0:=by
    intro h;have :=congrArg Complex.re h;simp at this
  have h1: (2:ℂ)+t*I+1≠0:=by
    intro h;have :=congrArg Complex.re h;simp at this;linarith
  have h2: (2:ℂ)+t*I+m≠0:=by
    intro h;have :=congrArg Complex.re h;simp at this;linarith
  have h3: (2:ℂ)+m≠0:=by
    intro h;have :=congrArg Complex.re h;simp at this;linarith
  unfold aB
  rw [sub_neg_eq_add]
  field_simp
lemma ct (m:ℕ): (-(m:ℂ)).re<2:=by
  simp only [neg_re,natCast_re];linarith [(m.cast_nonneg: (0:ℝ)≤ m)]
lemma eB (x:ℕ) (hx:1≤x) (m:ℕ):Integrable (aB x m):=by
  have b0: (0:ℝ)<x:=by exact_mod_cast hx
  have hK:=aY.ec (x:=(x:ℝ)) (c:=2) b0 two_pos
  have hP:=aY.cF (x:=(x:ℝ)) (c:=2) b0 two_pos (ct m)
  simp only [ofReal_natCast,ofReal_ofNat] at hK hP
  rw [show aB x m=_ from funext (f0 x m)]
  exact (hK.const_mul _).sub hP
lemma lA (x:ℕ) (hx:1≤x) (m:ℕ):
    (1/ (2*Real.pi):ℂ)*∫t:ℝ,aB x m t=(tau x m:ℂ):=by
  have b0: (0:ℝ)<x:=by exact_mod_cast hx
  have bt: (1:ℝ)≤x:=by exact_mod_cast hx
  have dP: (x:ℂ)≠0:=by exact_mod_cast (show x≠0 by omega)
  have hK:=aY.ec (x:=(x:ℝ)) (c:=2) b0 two_pos
  have hP:=aY.cF (x:=(x:ℝ)) (c:=2) b0 two_pos (ct m)
  have hC:=lf (x:ℝ) 2 b0 two_pos
  simp only [ofReal_natCast,ofReal_ofNat] at hK hP hC
  rw [show aB x m=_ from funext (f0 x m),integral_sub (hK.const_mul _) hP,
    integral_const_mul,mul_sub,mul_left_comm,hC,
    max_eq_right (show (0:ℝ)≤1-1/ (x:ℝ) by
      rw [sub_nonneg,div_le_one b0];exact bt)]
  rcases m with _ | _ | m
  · have hR:=ej (x:ℝ) 2 bt two_pos (-((0:ℕ):ℂ)) (by simp)
    simp only [ofReal_natCast,ofReal_ofNat] at hR
    rw [hR]
    simp only [tau,↓reduceIte]
    push_cast
    rw [cpow_neg_one]
    ring
  · have hR:=ks (x:ℝ) 2 bt two_pos (-((0+1:ℕ):ℂ)) (by simp)
    simp only [ofReal_natCast,ofReal_ofNat] at hR
    rw [hR]
    simp only [tau,↓reduceIte,zero_add,one_ne_zero]
    push_cast
    rw [cpow_neg_one]
    ring
  · have hM: (2:ℝ)≤ ((m+1+1:ℕ):ℝ):=by push_cast;linarith [(m.cast_nonneg: (0:ℝ)≤ m)]
    have c2:-((m+1+1:ℕ):ℂ)≠0:=by
      intro h;have :=congrArg Complex.re h;simp at this;linarith
    have dr:-((m+1+1:ℕ):ℂ)≠-1:=by
      intro h;have :=congrArg Complex.re h;simp at this;linarith
    have hR:=cN (x:ℝ) 2 bt two_pos _ (ct (m+1+1)) c2 dr
    simp only [ofReal_natCast,ofReal_ofNat] at hR
    rw [hR]
    have h0:m+1+1≠0:=by omega
    have h1:m+1+1≠1:=by omega
    simp only [tau,h0,h1,↓reduceIte]
    rw [cpow_neg,cpow_natCast,cpow_neg_one]
    push_cast
    have e1: (m:ℂ)+1+1≠0:=by
      intro h;have :=congrArg Complex.re h;simp at this;linarith [(m.cast_nonneg: (0:ℝ)≤ m)]
    have e2: (m:ℂ)+1+1-1≠0:=by
      intro h;have :=congrArg Complex.re h;simp at this;linarith [(m.cast_nonneg: (0:ℝ)≤ m)]
    have e3: (2:ℂ)+ ((m:ℂ)+1+1)≠0:=by
      intro h;have :=congrArg Complex.re h;simp at this;linarith [(m.cast_nonneg: (0:ℝ)≤ m)]
    have e4:-((m:ℂ)+1+1)+1≠0:=by
      intro h;have :=congrArg Complex.re h;simp at this;linarith [(m.cast_nonneg: (0:ℝ)≤ m)]
    have e5:1+-((m:ℂ)+1+1)≠0:=by
      intro h;have :=congrArg Complex.re h;simp at this;linarith [(m.cast_nonneg: (0:ℝ)≤ m)]
    have e6: (x:ℂ)^ (m+1+1)≠0:=pow_ne_zero _ dP
    simp only [one_div,inv_pow]
    field_simp
    ring
lemma la (x m:ℕ) (t:ℝ):
    ‖aB x m t‖ ≤1/ (2+m)* ‖(x:ℂ)^ ((2:ℂ)+t*I)/
      (((2:ℂ)+t*I- -(m:ℂ))* ((2:ℂ)+t*I+1))‖ :=by
  have hm: (0:ℝ)≤ m:=m.cast_nonneg
  have h0: (2:ℂ)+t*I≠0:=by
    intro h;have :=congrArg Complex.re h;simp at this
  have h1: (2:ℂ)+t*I+1≠0:=by
    intro h;have :=congrArg Complex.re h;simp at this;linarith
  have h2: (2:ℂ)+t*I+m≠0:=by
    intro h;have :=congrArg Complex.re h;simp at this;linarith
  have h3: (2:ℂ)+m≠0:=by
    intro h;have :=congrArg Complex.re h;simp at this;linarith
  have e:aB x m t=(((2:ℂ)+t*I-2)/ ((2:ℂ)+t*I))* (1/ (2+ (m:ℂ)))*
      ((x:ℂ)^ ((2:ℂ)+t*I)/ (((2:ℂ)+t*I- -(m:ℂ))* ((2:ℂ)+t*I+1))):=by
    unfold aB
    rw [sub_neg_eq_add]
    field_simp
    ring
  rw [e,norm_mul,norm_mul]
  have hq: ‖((2:ℂ)+t*I-2)/ ((2:ℂ)+t*I)‖ ≤1:=by
    rw [norm_div,div_le_one (norm_pos_iff.mpr h0)]
    have : (2:ℂ)+t*I-2=t*I:=by ring
    rw [this,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    have :=Complex.abs_im_le_norm ((2:ℂ)+t*I)
    simpa using this
  have hn: ‖1/ (2+ (m:ℂ))‖ =1/ (2+m):=by
    rw [norm_div,norm_one]
    congr 1
    exact_mod_cast Complex.norm_natCast (2+m)
  rw [hn]
  have :=norm_nonneg ((x:ℂ)^ ((2:ℂ)+t*I)/
      (((2:ℂ)+t*I- -(m:ℂ))* ((2:ℂ)+t*I+1)))
  have :0≤1/ (2+ (m:ℝ)):=by positivity
  calc _≤1* (1/ (2+ (m:ℝ)))* ‖(x:ℂ)^ ((2:ℂ)+t*I)/
      (((2:ℂ)+t*I- -(m:ℂ))* ((2:ℂ)+t*I+1))‖ :=by gcongr
    _=_:=by ring
lemma lq (k m:ℕ) (b0:k≤ m):
    (1+ (m:ℝ))^ (-(1/2:ℝ))/ (2+m)≤ ((k:ℝ)+1)^ (-(3/2:ℝ)):=by
  have hk: (0:ℝ)< (k:ℝ)+1:=by positivity
  have bt: (k:ℝ)≤ m:=by exact_mod_cast b0
  have e: ((k:ℝ)+1)^ (-(3/2:ℝ))=((k:ℝ)+1)^ (-(1/2:ℝ))/ ((k:ℝ)+1):=by
    rw [show (-(3/2:ℝ))=-(1/2)+ (-1) by norm_num,Real.rpow_add hk,Real.rpow_neg_one]
    ring
  rw [e]
  apply div_le_div₀ (by positivity) _ hk (by linarith)
  exact Real.rpow_le_rpow_of_nonpos hk (by linarith) (by norm_num)
lemma kO:Summable fun k:ℕ=> ((k:ℝ)+1)^ (-(3/2:ℝ)):=by
  have :=(summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num :-(3/2:ℝ)< -1))
  simpa using this
end a1.a2.an
namespace a1.a2
open an
end a1.a2
end
section
namespace a1.a2
open Complex ArithmeticFunction MeasureTheory
open scoped Classical
variable {N:ℕ} [NeZero N]
end a1.a2
end
section
namespace a1.a2.cd
open Complex ArithmeticFunction
open scoped Classical
variable {N:ℕ} [NeZero N]
end a1.a2.cd
end
section
namespace a1.a2.cd
open Complex
variable {N:ℕ} [NeZero N]
end a1.a2.cd
end
section
namespace a1.a2
open Complex ArithmeticFunction MeasureTheory
open scoped Classical
variable {N:ℕ} [NeZero N]
end a1.a2
end
section
namespace a1.a2
open Complex ArithmeticFunction MeasureTheory
open scoped Classical
variable {N:ℕ} [NeZero N]
end a1.a2
end
section
namespace a1.a2.al
open Complex
theorem dU {s:ℂ} (hs:1≤ s.re):
    completedRiemannZeta s≠0:=by
  have b0:s≠0:=fun h=>by rw [h] at hs;simp at hs;linarith
  intro h
  apply riemannZeta_ne_zero_of_one_le_re hs
  rw [riemannZeta_def_of_ne_zero b0,h,zero_div]
theorem eH:a6 1=1:=by simp [a6]
theorem av {ρ:ℂ} (b0:a6 ρ=0):0<ρ.re∧ρ.re<1:=by
  have bt:ρ≠0:=fun h=>by rw [h,b2] at b0;exact one_ne_zero b0
  have c2:ρ≠1:=fun h=>by rw [h,eH] at b0;exact one_ne_zero b0
  have dr:completedRiemannZeta ρ=0:=by
    rw [cT bt c2] at b0
    rcases mul_eq_zero.mp b0 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h bt
      · exact absurd (sub_eq_zero.mp h) c2
    · exact h
  constructor
  · by_contra h
    push Not at h
    apply dU (s:=1-ρ) (by simp;linarith)
    rw [completedRiemannZeta_one_sub,dr]
  · by_contra h
    push Not at h
    exact dU h dr
theorem cM {ρ:ℂ} (c2:a6 ρ=0):analyticOrderNatAt a6 ρ≠0:=by
  have b0:AnalyticOnNhd ℂ a6 Set.univ:=
    br.differentiableOn.analyticOnNhd isOpen_univ
  have h0:analyticOrderAt a6 0≠ ⊤ :=by
    rw [(analyticOrderAt_eq_zero.2 (Or.inr (by rw [b2];exact one_ne_zero)))]
    exact ENat.zero_ne_top
  have bt:=b0.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 0) (Set.mem_univ ρ) h0
  intro hm
  have :=Nat.cast_analyticOrderNatAt bt
  rw [hm,Nat.cast_zero,eq_comm,analyticOrderAt_eq_zero] at this
  rcases this with h | h
  · exact h (b0 ρ (Set.mem_univ _))
  · exact h c2
theorem en:Countable {ρ:ℂ//a6 ρ=0}:=by
  have hs:=(c0 br (by rw [b2];exact one_ne_zero)
    c6).1 1 one_pos
  rw [←Set.countable_univ_iff]
  convert hs.countable_support
  symm
  rw [Function.support_eq_univ]
  intro ρ
  have hm:=cM ρ.2
  have b0: (ρ:ℂ)≠0:=fun h=> (av ρ.2).1.ne' (by simp [h])
  have :0< ‖(ρ:ℂ)‖ :=norm_pos_iff.2 b0
  positivity
theorem cS (s:ℂ):
    aE (1:DirichletCharacter ℂ 1) s
      =-(1/2)* (Real.log Real.pi:ℂ)+ (1/2)*digamma (s/2):=by
  simp [aE,aw,DirichletCharacter.Even,MulChar.one_apply (isUnit_of_subsingleton _)]
theorem c1 {s:ℂ} (hs:1<s.re):
    deriv riemannZeta s/riemannZeta s
      =deriv a6 s/a6 s-1/s-1/ (s-1)
          -aE (1:DirichletCharacter ℂ 1) s:=by
  have c2:0<s.re:=by linarith
  have e4:s≠0:=fun h=>by rw [h] at hs;simp at hs;linarith
  have b0:s≠1:=fun h=>by rw [h] at hs;simp at hs
  have e3:s-1≠0:=sub_ne_zero.mpr b0
  have e6:riemannZeta s≠0:=riemannZeta_ne_zero_of_one_le_re hs.le
  have e5:Gammaℝ s≠0:=Gammaℝ_ne_zero_of_re_pos c2
  have bt:a6=ᶠ[nhds s] fun w=>w* (w-1)* (Gammaℝ w*riemannZeta w):=by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show s∈ {w:ℂ | 1<w.re} from hs)] with w hw
    have dr:w≠0:=fun h=>by rw [h] at hw;simp at hw;linarith
    have dP:w≠1:=fun h=>by rw [h] at hw;simp at hw
    rw [cT dr dP,riemannZeta_def_of_ne_zero dr,
      mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by linarith))]
  have hp:HasDerivAt (fun w:ℂ=>w* (w-1)) (1* (s-1)+s*1) s:=
    (hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)
  have hd:=hp.fun_mul ((dj.hasDerivAt_Gammaℝ c2).fun_mul
    (differentiableAt_riemannZeta b0).hasDerivAt)
  rw [bt.deriv_eq,hd.deriv,bt.eq_of_nhds,cS]
  field_simp
  ring
end a1.a2.al
end
section
namespace a1.a2
open Complex ArithmeticFunction MeasureTheory bu
theorem av {ρ:ℂ} (b0:a6 ρ=0):0<ρ.re∧ρ.re<1:=
  al.av b0
theorem kB (x:ℕ) (hx:1≤x):
    (((∑n∈Finset.range x,(Λ n:ℝ)* (1- (n:ℝ)/x):ℝ)):ℂ)
      =(∑' ρ: {ρ:ℂ//a6 ρ=0},(analyticOrderNatAt a6 ρ:ℂ)*aH x ρ)
        +aG (1:DirichletCharacter ℂ 1) x
        + ((x:ℂ)/2+ (Real.log x:ℂ)-7/2+3/ (x:ℂ))
        - (1-1/ (x:ℂ))* (deriv riemannZeta 2/riemannZeta 2):=by
  classical
  set G:=aE (1:DirichletCharacter ℂ 1) with hG
  set D:ℂ→ℂ:=fun z=>deriv a6 z/a6 z with hD
  set m: {ρ:ℂ//a6 ρ=0}→ℂ:=fun ρ=> (analyticOrderNatAt a6 ρ:ℂ) with hm
  set c2:ℂ:=deriv riemannZeta 2/riemannZeta 2 with l2
  have :=al.en
  have b0: (0:ℝ)<x:=by exact_mod_cast hx
  have h3: (1:ℝ)≤x:=by exact_mod_cast hx
  have ho: (2* (Real.pi:ℂ))≠0:=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_pos.ne')
  have e3:∀t:ℝ,((2:ℂ)+t*I).re=2:=fun t=>by simp
  have e5:Continuous fun t:ℝ=> (2:ℂ)+t*I:=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have er:Differentiable ℂ a6:=br
  have e6:∀z:ℂ,1≤z.re→a6 z≠0:=fun z hz h=>by
    linarith [(av h).2]
  obtain ⟨hB,b,hb⟩:=c0 er (by rw [b2];exact one_ne_zero)
    c6
  have bt:∀ρ: {ρ:ℂ//a6 ρ=0},0< (ρ:ℂ).re∧ (ρ:ℂ).re<1:=
    fun ρ=>av ρ.2
  let F: {ρ:ℂ//a6 ρ=0}→ℝ→ℂ:=fun ρ t=>m ρ*aC x ρ t
  have h6:∀ρ,Integrable (F ρ):=fun ρ=>
    (el b0 (by linarith [bt ρ])).const_mul _
  obtain ⟨C,l1,hC⟩:=k5
  have hh:Summable fun ρ=>∫t, ‖F ρ t‖ :=by
    refine Summable.of_nonneg_of_le (fun _=>integral_nonneg fun _=>norm_nonneg _)
      (fun ρ=> ?_) ((hB (1/2) (by norm_num)).mul_left (C* (x:ℝ)^ (2:ℝ)))
    have es: (ρ:ℂ)≠0:=fun h=> (bt ρ).1.ne' (by simp [h])
    simp only [F,m,norm_mul,Complex.norm_natCast,integral_const_mul]
    calc (analyticOrderNatAt a6 ρ:ℝ)*∫t, ‖aC x ρ t‖
        ≤ (analyticOrderNatAt a6 ρ:ℝ)*
            (C* (x:ℝ)^ (2:ℝ)/ ‖(ρ:ℂ)‖ ^ (1+1/2:ℝ)):=
          mul_le_mul_of_nonneg_left (hC x b0 ρ (bt ρ).2 es) (Nat.cast_nonneg _)
      _=_:=by ring
  have h4:∀t:ℝ,HasSum (fun ρ=>F ρ t) ((D ((2:ℂ)+t*I)-D 2)*ao x t):=by
    intro t
    obtain ⟨hX,hV⟩:=hb ((2:ℂ)+t*I) (e6 _ (by rw [e3];norm_num))
    obtain ⟨hZ,hY⟩:=hb 2 (e6 _ (by norm_num))
    have :=(hX.hasSum.sub hZ.hasSum).mul_right (ao x t)
    convert this using 1
    all_goals try with_reducible_and_instances rfl
    · funext ρ
      simp only [F,m,aC]
      ring
    · simp only [hD]
      rw [hV,hY]
      ring
  have hA:Continuous fun t:ℝ=>D ((2:ℂ)+t*I):=by
    have k2:Continuous (deriv a6):=(er.contDiff (n:=1)).continuous_deriv le_rfl
    exact (k2.comp e5).div (er.continuous.comp e5)
      (fun t=>e6 _ (by simp))
  have dr:Integrable fun t:ℝ=> (D ((2:ℂ)+t*I)-D 2)*ao x t:=
    kc
      ((hA.sub continuous_const).aestronglyMeasurable.mul (bo b0).1)
      h6 hh h4
  have ht:∫t:ℝ,(D ((2:ℂ)+t*I)-D 2)*ao x t
      =∑' ρ: {ρ:ℂ//a6 ρ=0},m ρ* (-(2*Real.pi)*aH x ρ):=by
    rw [show (fun t:ℝ=> (D ((2:ℂ)+t*I)-D 2)*ao x t)
        =fun t=>∑' ρ,F ρ t from funext fun t=> (h4 t).tsum_eq.symm,
      ←integral_tsum_of_summable_integral_norm h6 hh]
    refine tsum_congr fun ρ=> ?_
    have es: (ρ:ℂ)≠0:=fun h=> (bt ρ).1.ne' (by simp [h])
    have hT: (ρ:ℂ)≠-1:=fun h=>by
      have :=(bt ρ).1;rw [h] at this;norm_num at this
    simp only [F]
    rw [integral_const_mul,kZ x hx (by linarith [bt ρ]) es hT]
  set a:ℕ→ℂ:=fun n=> ((Λ n:ℝ):ℂ) with ha
  have hE:Summable fun n:ℕ=> ‖a n‖ / (n:ℝ)^ (2:ℝ):=by
    have hs:=(LSeriesSummable_vonMangoldt (s:=2) (by norm_num)).norm
    refine hs.congr fun n=> ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn,a]
  have hP:=aK.kN a 2 two_pos hE x hx
  simp only [ofReal_ofNat] at hP
  have k0:∀z:ℂ,1<z.re→LSeries a z=-(D z-1/z-1/ (z-1)-G z):=fun z hz=>by
    have h1:=LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz
    change LSeries a z=_ at h1
    rw [h1,neg_div,al.c1 hz]
  have hS:c2=D 2-1/2-1/ (2-1)-G 2:=
    al.c1 (by norm_num)
  set H:ℝ→ℂ:=fun t=>LSeries a ((2:ℂ)+t*I)* (x:ℂ)^ ((2:ℂ)+t*I)
    / (((2:ℂ)+t*I)* ((2:ℂ)+t*I+1)) with hH
  have hl:∀t:ℝ,H t=LSeries a ((2:ℂ)+t*I)*ao x t:=fun t=>by
    simp only [hH,ao,ofReal_natCast]
    ring
  have dP:Integrable H:=by
    have hab:LSeries.abscissaOfAbsConv a< ((2:ℝ):EReal):=by
      refine lt_of_le_of_lt (LSeriesSummable.abscissaOfAbsConv_le
        (LSeriesSummable_vonMangoldt (s:=(3/2:ℂ)) (by norm_num))) ?_
      have : (3/2:ℂ).re=3/2:=by norm_num
      rw [this]
      exact EReal.coe_lt_coe_iff.2 (by norm_num)
    have hN:Continuous fun t:ℝ=>LSeries a ((2:ℂ)+t*I):=
      (LSeries_differentiableOn a).continuousOn.comp_continuous e5
        (fun t=>by simp only [Set.mem_ofPred_eq,e3];exact_mod_cast hab)
    set B:=∑' n, ‖LSeries.term a 2 n‖
    have k1:∀t:ℝ, ‖LSeries a ((2:ℂ)+t*I)‖ ≤B:=fun t=>by
      have kk:=(LSeriesSummable_vonMangoldt (s:=2) (by norm_num)).norm
      have heq: (fun n=> ‖LSeries.term a ((2:ℂ)+t*I) n‖)
          =fun n=> ‖LSeries.term a 2 n‖ :=by
        funext n;rw [LSeries.norm_term_eq,LSeries.norm_term_eq,e3];simp
      calc ‖LSeries a ((2:ℂ)+t*I)‖ ≤∑' n, ‖LSeries.term a ((2:ℂ)+t*I) n‖ :=
            norm_tsum_le_tsum_norm (by rw [heq];exact kk)
        _=B:=by rw [heq]
    have :H=fun t:ℝ=>LSeries a ((2:ℂ)+t*I)*ao x t:=funext hl
    rw [this]
    refine Integrable.mono' ((bo b0).norm.const_mul B)
      (hN.aestronglyMeasurable.mul (bo b0).1)
      (Filter.Eventually.of_forall fun t=> ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (k1 t) (norm_nonneg _)
  set P0:ℝ→ℂ:=fun t=> ((x:ℝ):ℂ)^ ((2:ℂ)+t*I)/
    (((2:ℂ)+t*I-0)* ((2:ℂ)+t*I)* ((2:ℂ)+t*I+1)) with hP0
  have e4:Integrable P0:=by
    have :=eh (x:ℝ) 2 b0 two_pos 0 (by simp)
    simp only [ofReal_ofNat] at this
    exact this
  have hu:∫t,P0 t=2*Real.pi* ((Real.log x:ℂ)-1+ (x:ℂ)^ (-1:ℂ)):=by
    have h:=ej (x:ℝ) 2 h3 two_pos 0 rfl
    simp only [ofReal_ofNat,ofReal_natCast] at h
    rw [←h,←mul_assoc,mul_one_div_cancel ho,one_mul]
    simp [hP0]
  have h5:Integrable (aI x 1):=cG b0 (by norm_num)
  have hv:∫t,aI x 1 t
      =2*Real.pi* ((x:ℂ)^ (1:ℂ)/ (1* (1+1))-1/1+ (x:ℂ)^ (-1:ℂ)/ (1+1)):=by
    have h:=cN (x:ℝ) 2 h3 two_pos 1 (by norm_num) one_ne_zero (by norm_num)
    simp only [ofReal_ofNat,ofReal_natCast] at h
    rw [←h,←mul_assoc,mul_one_div_cancel ho,one_mul]
    simp [aI]
  have ih: (fun t:ℝ=> (G ((2:ℂ)+t*I)-G 2)* (x:ℂ)^ ((2:ℂ)+t*I)
      / (((2:ℂ)+t*I)* ((2:ℂ)+t*I+1)))
      =fun t:ℝ=>H t+ (D ((2:ℂ)+t*I)-D 2)*ao x t-P0 t-aI x 1 t
          + (c2+3/2)*ao x t:=by
    funext t
    have hz:1< ((2:ℂ)+t*I).re:=by rw [e3];norm_num
    have h0:=eM t
    have h1:=ep t
    have h2:=eD (ρ:=1) (by norm_num) t
    rw [hl,k0 _ hz,hS]
    simp only [ao,aI,hP0,ofReal_natCast,sub_zero]
    field_simp
    ring
  have hJ:aG (1:DirichletCharacter ℂ 1) x=(1/ (2*Real.pi):ℂ)*
      ((∫t,H t)+ (∫t:ℝ,(D ((2:ℂ)+t*I)-D 2)*ao x t)
        - (∫t,P0 t)- (∫t,aI x 1 t)+ (c2+3/2)*∫t,ao x t):=by
    unfold aG
    rw [←hG,ih,integral_add _ ((bo b0).const_mul _),
      integral_sub _ h5,integral_sub _ e4,integral_add dP dr,
      integral_const_mul]
    · exact dP.add dr
    · exact (dP.add dr).sub e4
    · exact ((dP.add dr).sub e4).sub h5
  have hM: (((∑n∈Finset.range x,(Λ n:ℝ)* (1- (n:ℝ)/x):ℝ)):ℂ)
      =∑n∈Finset.Ioo 0 x,a n* (1- (n:ℂ)/x):=by
    push_cast
    symm
    refine Finset.sum_subset (fun n hn=> ?_) fun n hn k3=> ?_
    · rw [Finset.mem_Ioo] at hn;rw [Finset.mem_range];omega
    · have :n=0:=by rw [Finset.mem_Ioo] at k3;rw [Finset.mem_range] at hn;omega
      subst this
      simp [a]
  have hF: (((∑n∈Finset.range x,(Λ n:ℝ)* (1- (n:ℝ)/x):ℝ)):ℂ)
      =(1/ (2*Real.pi):ℂ)*∫t,H t:=by
    rw [hM,hP]
  have hK:=eJ h3
  have hQ:∑' ρ: {ρ:ℂ//a6 ρ=0},m ρ* (-(2*Real.pi)*aH x ρ)
      =-(2*Real.pi)*∑' ρ: {ρ:ℂ//a6 ρ=0},m ρ*aH x ρ:=by
    rw [←tsum_mul_left]
    exact tsum_congr fun ρ=>by ring
  rw [hJ,hF,ht,hQ,hK,hu,hv]
  simp only [ofReal_natCast,cpow_one,cpow_neg_one]
  have l3: (x:ℂ)≠0:=by exact_mod_cast b0.ne'
  field_simp
  ring
end a1.a2
end
section
open Complex MeasureTheory Filter Topology ArithmeticFunction
namespace a1.a2.al
open an
theorem kg (x:ℝ) (hx:1≤x):
    Summable (fun k:ℕ=>tau x (2*k))∧
      1-3/ (2*x)≤∑' k:ℕ,tau x (2*k)+Real.log x∧
      ∑' k:ℕ,tau x (2*k)+Real.log x≤1:=by
  have bt:∀k:ℕ,tau x (2* (k+1))≤
      (3* (1/x)-1)/2* (1/ (((k:ℝ)+1)* ((k:ℝ)+2))):=fun k=>
    eS x hx k
  have b0:∀k:ℕ,-(1/2)* (1/ (((k:ℝ)+1)* ((k:ℝ)+2)))≤tau x (2* (k+1)):=
    fun k=>f6 x hx k (2* (k+1)) le_rfl
  have hS:Summable (fun k:ℕ=>tau x (2*k)):=by
    simpa using (ly x hx 0 (by norm_num)).1
  have hg:Summable (fun k:ℕ=>tau x (2* (k+1))):=
    (summable_nat_add_iff (f:=fun k:ℕ=>tau x (2*k)) 1).mpr hS
  refine ⟨hS, ?_⟩
  rw [hS.tsum_eq_zero_add]
  have hle:∑' k:ℕ,tau x (2* (k+1))≤ (3* (1/x)-1)/2:=by
    have :=Summable.tsum_le_tsum bt hg (aV.summable.mul_left _)
    rwa [tsum_mul_left,aV.tsum_eq,mul_one] at this
  have c2:-(1/2)≤∑' k:ℕ,tau x (2* (k+1)):=by
    have :=Summable.tsum_le_tsum b0 (aV.summable.mul_left _) hg
    rwa [tsum_mul_left,aV.tsum_eq,mul_one] at this
  have h0:tau x (2*0)=(1-1/x)/2- (Real.log x-1+1/x):=by simp [tau]
  rw [h0]
  have e:3/ (2*x)=3/2* (1/x):=by field_simp
  rw [e]
  constructor <;>linarith
theorem kD {N:ℕ} [NeZero N] (χ:DirichletCharacter ℂ N) (x:ℕ)
    (hx:1≤x):
    aG χ x=((∑' k:ℕ,tau x (2*k+aw χ):ℝ):ℂ):=by
  obtain ⟨C,e4,hC⟩:=dY (δ:=1) (θ:=1/2) one_pos
    (by norm_num) (by norm_num)
  have e3: (0:ℝ)<x:=by exact_mod_cast hx
  have hsum:∀t:ℝ,(aE χ (2+t*I)-aE χ 2)*
      (x:ℂ)^ ((2:ℂ)+t*I)/ (((2:ℂ)+t*I)* ((2:ℂ)+t*I+1))=
      ∑' k:ℕ,aB x (2*k+aw χ) t:=by
    intro t
    have hs:1< ((2:ℂ)+t*I).re:=by simp
    exact (((kd χ hs).mul_right _).div_const _).tsum_eq.symm
  have bt:∀m:ℕ,∫t, ‖aB x m t‖ ≤
      C* (x:ℝ)^ (2:ℝ)* ((1+ (m:ℝ))^ (-(1/2:ℝ))/ (2+m)):=by
    intro m
    obtain ⟨b0,dr⟩:=hC x 2 e3 two_pos (-(m:ℂ)) (by
      simp only [neg_re,natCast_re];norm_num;linarith [(m.cast_nonneg: (0:ℝ)≤ m)])
    simp only [ofReal_natCast,ofReal_ofNat,norm_neg,Complex.norm_natCast] at b0 dr
    calc ∫t:ℝ, ‖aB x m t‖ ≤∫t:ℝ,1/ (2+ (m:ℝ))* ‖(x:ℂ)^ ((2:ℂ)+t*I)/
          (((2:ℂ)+t*I- -(m:ℂ))* ((2:ℂ)+t*I+1))‖ :=
          integral_mono (eB x hx m).norm (b0.norm.const_mul _)
            (fun t=>la x m t)
      _=1/ (2+ (m:ℝ))*∫t:ℝ, ‖(x:ℂ)^ ((2:ℂ)+t*I)/
          (((2:ℂ)+t*I- -(m:ℂ))* ((2:ℂ)+t*I+1))‖ :=integral_const_mul _ _
      _≤1/ (2+ (m:ℝ))* (C* (x:ℝ)^ (2:ℝ)* (1+ (m:ℝ))^ (-(1/2:ℝ))):=by
          gcongr
      _=_:=by ring
  have c2:Summable (fun k:ℕ=>∫t, ‖aB x (2*k+aw χ) t‖):=by
    refine Summable.of_nonneg_of_le (fun k=>integral_nonneg (fun t=>norm_nonneg _))
      (fun k=> (bt _).trans ?_) (kO.mul_left (C* (x:ℝ)^ (2:ℝ)))
    gcongr
    exact lq k _ (by omega)
  have dP:aG χ x=(1/ (2*Real.pi):ℂ)*
      ∫t:ℝ,∑' k:ℕ,aB x (2*k+aw χ) t:=by
    unfold aG
    congr 1
    congr 1
    funext t
    exact hsum t
  rw [dP,←integral_tsum_of_summable_integral_norm (fun k=>eB x hx _) c2,
    ←tsum_mul_left]
  simp_rw [lA x hx]
  rw [←Complex.ofReal_tsum]
lemma ln:aw (1:DirichletCharacter ℂ 1)=0:=by
  simp [aw,DirichletCharacter.Even,MulChar.one_apply (isUnit_of_subsingleton _)]
theorem kb (x:ℕ) (hx:1≤x):
    (aG (1:DirichletCharacter ℂ 1) x).im=0∧
    1-3/ (2* (x:ℝ))≤ (aG (1:DirichletCharacter ℂ 1) x).re+Real.log x∧
    (aG (1:DirichletCharacter ℂ 1) x).re+Real.log x≤1:=by
  rw [kD _ x hx,ln]
  simp only [add_zero,Complex.ofReal_im,Complex.ofReal_re,true_and]
  have b0: (1:ℝ)≤x:=by exact_mod_cast hx
  exact (kg x b0).2
theorem jC:
    (deriv riemannZeta 2/riemannZeta 2).im=0∧
    -0.6≤ (deriv riemannZeta 2/riemannZeta 2).re∧
      (deriv riemannZeta 2/riemannZeta 2).re≤0:=by
  have key:=LSeries_vonMangoldt_eq_deriv_riemannZeta_div bE
  have e:deriv riemannZeta 2/riemannZeta 2
      =-((∑' n:ℕ,(Λ n:ℝ)/ (n:ℝ)^2:ℝ):ℂ):=by
    rw [←c5 (fun n=> (Λ n:ℝ)),key];ring
  rw [e]
  simp only [Complex.neg_im,Complex.ofReal_im,neg_zero,Complex.neg_re,Complex.ofReal_re,
    true_and]
  have hS:=lR
  have h0:0≤∑' n:ℕ,(Λ n:ℝ)/ (n:ℝ)^2:=
    tsum_nonneg fun n=>div_nonneg vonMangoldt_nonneg (by positivity)
  constructor <;>linarith
end a1.a2.al
end
section
open Real Filter Topology
namespace a1.a2.al
lemma kT {a:ℝ} (ha:0<a):
    2* (1/ (2*a+1))+2/3* (1/ (2*a+1))^3≤log (1+a⁻¹):=by
  have h:=hasSum_log_one_add_inv ha
  have hle:=sum_le_hasSum (Finset.range 2) (fun k _=>by positivity) h
  simp only [Finset.sum_range_succ,Finset.sum_range_zero] at hle
  norm_num at hle
  simpa [one_div,inv_pow] using hle
lemma lH {a:ℝ} (ha:0<a):
    1/ (2*a)+1/ (2* (a+1))+1/ (8* (a+1)^2)-1/ (8*a^2)
      ≤log (1+a⁻¹):=by
  refine le_trans ?_ (kT ha)
  rw [←sub_nonneg]
  have e:2* (1/ (2*a+1))+2/3* (1/ (2*a+1))^3-
      (1/ (2*a)+1/ (2* (a+1))+1/ (8* (a+1)^2)-1/ (8*a^2))
      =(4*a^2+2*a+1)* (4*a^2+6*a+3)/
        (24*a^2* (a+1)^2* (2*a+1)^3):=by
    field_simp
    ring
  rw [e]
  positivity
noncomputable def bJ (m:ℕ):ℝ:=
  (harmonic (m+1):ℝ)-log ((m+1:ℕ):ℝ)- (1/2)/ ((m+1:ℕ):ℝ)
    + (1/8)/ ((m+1:ℕ):ℝ)^2
lemma lk:Antitone bJ:=by
  refine antitone_nat_of_succ_le (fun m=> ?_)
  have ha: (0:ℝ)< (m+1:ℕ):=by positivity
  have key:=lH ha
  have b0:log (((m+1+1:ℕ):ℝ))=
      log ((m+1:ℕ):ℝ)+log (1+ ((m+1:ℕ):ℝ)⁻¹):=by
    rw [←log_mul ha.ne' (by positivity)]
    congr 1
    field_simp
    push_cast
    ring
  simp only [bJ]
  rw [b0,harmonic_succ (m+1)]
  push_cast at key⊢
  have : (1:ℝ)/ (2* (m+1))+1/ (2* (m+1+1))+1/ (8* (m+1+1)^2)
      -1/ (8* (m+1)^2)=
      ((m:ℝ)+1+1)⁻¹+1/2/ (m+1)-1/2/ (m+1+1)
        +1/8/ (m+1+1)^2-1/8/ (m+1)^2:=by
    field_simp;ring
  linarith
lemma lz:Tendsto bJ atTop (𝓝 eulerMascheroniConstant):=by
  have h1:Tendsto (fun n:ℕ=> (harmonic n:ℝ)-log n- (1/2)/n+ (1/8)/ (n:ℝ)^2)
      atTop (𝓝 (eulerMascheroniConstant-0+0)):=by
    refine (tendsto_harmonic_sub_log.sub (tendsto_const_div_atTop_nhds_zero_nat _)).add ?_
    have :=(tendsto_const_div_atTop_nhds_zero_nat (1/8:ℝ)).comp
      (tendsto_pow_atTop (α:=ℕ) (n:=2) (by norm_num))
    refine this.congr (fun n=> ?_)
    simp
  rw [sub_zero,add_zero] at h1
  exact (tendsto_add_atTop_iff_nat 1).mpr h1
lemma lI (m:ℕ):eulerMascheroniConstant≤bJ m:=
  lk.le_of_tendsto lz m
lemma jP:eulerMascheroniConstant<0.5774:=by
  refine lt_of_le_of_lt (lI 15) ?_
  have hH: (harmonic 16:ℝ)=2436559/720720:=by
    norm_num [harmonic,Finset.sum_range_succ]
  have hl:log ((16:ℕ):ℝ)=4*log 2:=by
    rw [show ((16:ℕ):ℝ)=2^4 by norm_num,log_pow];norm_num
  simp only [bJ]
  norm_num only [Nat.reduceAdd] at hH hl⊢
  rw [hH,hl]
  linarith [log_two_gt_d9]
lemma cW: (1.144:ℝ)<Real.log Real.pi:=by
  rw [Real.lt_log_iff_exp_lt Real.pi_pos]
  have h1:Real.exp 1.144=Real.exp 1*Real.exp 0.144:=by
    rw [←Real.exp_add];norm_num
  have h2:=Real.exp_bound' (x:=0.144) (by norm_num) (by norm_num) (n:=4) (by norm_num)
  simp [Finset.sum_range_succ,Nat.factorial] at h2
  rw [h1]
  have h3:=Real.exp_one_lt_d9
  have h4:=Real.pi_gt_d4
  have h5:0<Real.exp 0.144:=Real.exp_pos _
  nlinarith
lemma c7:2+eulerMascheroniConstant-Real.log (4*Real.pi)<1/20:=by
  rw [Real.log_mul (by norm_num) Real.pi_pos.ne',show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  have :=jP
  have :=cW
  have :=log_two_gt_d9
  push_cast
  linarith
end a1.a2.al
end
section
open Complex
namespace a1.a2.al
theorem f2 (s:ℂ):a6 (1-s)=a6 s:=by
  simp only [a6,completedRiemannZeta₀_one_sub]
  ring
theorem eF (s:ℂ):
    HasDerivAt a6 ((1* (s-1)+s*1)*completedRiemannZeta₀ s
      +s* (s-1)*deriv completedRiemannZeta₀ s) s:=by
  have h:=(((hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)).mul
    (differentiable_completedZeta₀ s).hasDerivAt).add_const 1
  exact h
theorem eG:deriv a6 0=-completedRiemannZeta₀ 0:=by
  rw [(eF 0).deriv];ring
theorem kL:deriv a6 1=completedRiemannZeta₀ 1:=by
  rw [(eF 1).deriv];ring
theorem cA:
    (2*completedRiemannZeta₀ 1).re=2+Real.eulerMascheroniConstant-Real.log (4*Real.pi):=by
  rw [completedRiemannZeta₀_one]
  have e:Complex.log (4* (Real.pi:ℂ))=((Real.log (4*Real.pi):ℝ):ℂ):=by
    rw [Complex.ofReal_log (by positivity)];push_cast;rfl
  rw [e]
  simp
  ring
end a1.a2.al
end
section
namespace a1.a2
open Complex ArithmeticFunction
theorem je (x:ℕ) (hx:1≤x):
    (aG (1:DirichletCharacter ℂ 1) x).im=0∧
    1-3/ (2* (x:ℝ))≤ (aG (1:DirichletCharacter ℂ 1) x).re+Real.log x∧
    (aG (1:DirichletCharacter ℂ 1) x).re+Real.log x≤1:=by
  exact al.kb x hx
theorem iT:
    (deriv riemannZeta 2/riemannZeta 2).im=0∧
    -0.6≤ (deriv riemannZeta 2/riemannZeta 2).re∧ (deriv riemannZeta 2/riemannZeta 2).re≤0:=by
  exact al.jC
end a1.a2
end
section
namespace a1.a2
open Complex ArithmeticFunction
end a1.a2
end
section
namespace aL
open Complex a1.a2 a1.a2.al ArithmeticFunction
abbrev a7:={ρ:ℂ//a6 ρ=0}
instance :Countable a7:=en
noncomputable def mult (ρ:a7):ℝ:=(analyticOrderNatAt a6 (ρ:ℂ):ℝ)
lemma ay (ρ:a7):0≤ mult ρ:=Nat.cast_nonneg _
lemma one_le_mult (ρ:a7):1≤ mult ρ:=by
  unfold mult
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (cM ρ.2)
theorem jZ {s:ℝ} (hs:1<s):
    (deriv riemannZeta (s:ℂ)/riemannZeta (s:ℂ)).im=0∧
      (deriv riemannZeta (s:ℂ)/riemannZeta (s:ℂ)).re≤0:=by
  have bt:1< (s:ℂ).re:=by simpa using hs
  have key:=LSeries_vonMangoldt_eq_deriv_riemannZeta_div bt
  have b0:∀n:ℕ,LSeries.term (fun n=> (Λ n:ℂ)) (s:ℂ) n
      =(((Λ n:ℝ)/ (n:ℝ)^s:ℝ):ℂ):=by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn,Complex.ofReal_div,Complex.ofReal_cpow (Nat.cast_nonneg n)]
      push_cast;rfl
  have hL:LSeries (fun n=> (Λ n:ℂ)) (s:ℂ)
      =((∑' n:ℕ,(Λ n:ℝ)/ (n:ℝ)^s:ℝ):ℂ):=by
    rw [LSeries,Complex.ofReal_tsum];exact tsum_congr b0
  have e:deriv riemannZeta (s:ℂ)/riemannZeta (s:ℂ)
      =-((∑' n:ℕ,(Λ n:ℝ)/ (n:ℝ)^s:ℝ):ℂ):=by
    rw [←hL,key];ring
  rw [e]
  simp only [Complex.neg_im,Complex.ofReal_im,neg_zero,Complex.neg_re,Complex.ofReal_re,
    true_and,neg_nonpos]
  exact tsum_nonneg fun n=>div_nonneg vonMangoldt_nonneg (by positivity)
theorem f1 {a:ℝ} (ha:2≤a):
    (deriv a6 ((a+1/2:ℝ):ℂ)/a6 ((a+1/2:ℝ):ℂ)).re
      ≤Real.log a/2-Real.log (2*Real.pi)/2+12/5/a:=by
  set s:ℝ:=a+1/2 with bt
  have c2:1<s:=by linarith
  have dr:1< (s:ℂ).re:=by simpa using c2
  have e:=c1 dr
  have hD:deriv a6 (s:ℂ)/a6 (s:ℂ)=deriv riemannZeta (s:ℂ)/riemannZeta (s:ℂ)
      +1/ (s:ℂ)+1/ ((s:ℂ)-1)+aE (1:DirichletCharacter ℂ 1) (s:ℂ):=by
    rw [e];ring
  rw [hD,cS]
  have dP:digamma ((s:ℂ)/2)=((an.rD (s/2):ℝ):ℂ):=by
    rw [show (s:ℂ)/2=((s/2:ℝ):ℂ) by push_cast;ring]
    exact an.c4 (by linarith)
  have es:=(an.bs (x:=s/2) (by linarith)).2
  obtain ⟨-,hz⟩:=jZ c2
  rw [dP]
  have e1: (1/ (s:ℂ)).re=1/s:=by
    rw [show (1/ (s:ℂ))=((1/s:ℝ):ℂ) by push_cast;ring,ofReal_re]
  have e2: (1/ ((s:ℂ)-1)).re=1/ (s-1):=by
    rw [show (1/ ((s:ℂ)-1))=((1/ (s-1):ℝ):ℂ) by push_cast;ring,ofReal_re]
  have e3: (-(1/2)* ((Real.log Real.pi:ℝ):ℂ)+1/2* ((an.rD (s/2):ℝ):ℂ)).re
      =-(1/2)*Real.log Real.pi+1/2*an.rD (s/2):=by
    rw [show (-(1/2)* ((Real.log Real.pi:ℝ):ℂ)+1/2* ((an.rD (s/2):ℝ):ℂ))
      =(((-(1/2)*Real.log Real.pi+1/2*an.rD (s/2)):ℝ):ℂ) by push_cast;ring,
      ofReal_re]
  rw [add_re,add_re,add_re,e1,e2,e3]
  have b0:0<a:=by linarith
  have e4:Real.log (s/2)=Real.log s-Real.log 2:=
    Real.log_div (by linarith) (by norm_num)
  have e6:Real.log s≤Real.log a+1/ (2*a):=by
    have h:=Real.log_le_sub_one_of_pos (show 0<s/a by positivity)
    rw [Real.log_div (by linarith) b0.ne'] at h
    have :s/a-1=1/ (2*a):=by rw [bt];field_simp;ring
    linarith
  have er:Real.log (2*Real.pi)=Real.log 2+Real.log Real.pi:=
    Real.log_mul (by norm_num) Real.pi_pos.ne'
  have e5:1/s+1/ (s-1)+1/ (4*a)≤12/5/a:=by
    rw [bt,div_add_div _ _ (by linarith) (by linarith),div_add_div _ _ (by positivity)
      (by positivity),div_le_div_iff₀ (by positivity) b0]
    nlinarith [mul_pos b0 b0,mul_pos (mul_pos b0 b0) b0]
  have :1/ (2*a)/2=1/ (4*a):=by field_simp;ring
  nlinarith
end aL
end
namespace ZM
open Finset Real
theorem single (s z:ℝ) (hs:0<s) (hz:0<z):
    1/ (z^5+5/6*s^5)-1/ (z^5+5/6*(7/5*s)^5)≤
      s^3/ (s^8+z^8):=by
  have poly:0≤z^5+5*s^5-11/3*s^2*z^3:=by
    have he:z^5+5*s^5-11/3*s^2*z^3=
        5*(s-2/3*z)^2*(s^3+4/3*s^2*z+4/3*s*z^2+4/9*z^3)+
        1/81*z^5+1/27*s^2*z^3:=by ring
    rw [he]
    positivity
  field_simp
  linarith only [mul_nonneg (by positivity :0≤ s^3*z^5) poly,
    show 0≤ s^13 by positivity,show 0≤ s^5*z^8 by positivity,
    show 0≤ s^8*z^5 by positivity,show 0≤ s^3*z^10 by positivity,
    mul_nonneg (by positivity :0≤z^5) poly,show 0≤ s^10 by positivity,
    show 0≤ s^2*z^8 by positivity,show 0≤ s^5*z^5 by positivity]
theorem initial (z:ℝ) (hz:0<z):
    1/z^5≤1/(z^5+5/6*(2:ℝ)^5)+8/z^8:=by
  have h:5/6*(2:ℝ)^5*z^3≤8*(z^5+5/6*(2:ℝ)^5):=by
    rcases le_total z 2 with h|h
    · linarith only [pow_le_pow_left₀ hz.le h 3,show 0≤z^5 by positivity]
    · have hh:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) h 2)
        (by positivity :0≤z^3)
      linarith only [hh,show 0≤z^3 by positivity]
  field_simp
  linarith only [h,mul_le_mul_of_nonneg_left h (show 0≤z^5 by positivity)]
noncomputable def bound (s:ℝ):=(147/40)*(2*log s+43/40)/s
theorem g5 {s:ℝ} (hs:2≤ s):
    (21/20)*(2*log s-27/40)/s+bound (7/5*s)≤bound s:=by
  have h0:0<s:=by linarith
  have hr:log (7/5)≤7/20:=by
    apply (log_le_iff_le_exp (by norm_num)).mpr
    have h:=sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤7/20) 3
    norm_num [sum_range_succ,Nat.factorial] at h
    linarith
  unfold bound
  rw [log_mul (by norm_num) h0.ne']
  field_simp
  linarith
theorem at_two:bound 2+8*(1/19)≤5:=by
  unfold bound
  linarith only [log_two_lt_d9]
variable {ι:Type*}
noncomputable def moment (T:Finset ι) (m z:ι→ℝ) (s:ℝ):=
    ∑i∈T,m i* (1/ (z i^5+5/6*s^5))
theorem gx (T:Finset ι) (m z:ι→ℝ)
    (hm:∀i,0≤ m i) (hz:∀i,0<z i)
    (h2:∑i∈T,m i/z i^8≤1/19)
    (hk:∀s:ℝ,2≤ s→
      ∑i∈T,m i* (s^3/ (s^8+z i^8))≤ (21/20)*(2*log s-27/40)/s):
    ∑i∈T,m i/z i^5≤5:=by
  have step (s:ℝ) (hs:2≤ s) (hh:moment T m z (7/5*s)≤bound (7/5*s)):
      moment T m z s≤bound s:=by
    have h:moment T m z s-moment T m z (7/5*s)≤ (21/20)*(2*log s-27/40)/s:=by
      unfold moment
      rw [←sum_sub_distrib]
      apply le_trans _ (hk s hs)
      apply sum_le_sum
      intro i _
      rw [←mul_sub]
      exact mul_le_mul_of_nonneg_left (single s _ (by linarith) (hz i)) (hm i)
    linarith only [h,hh,g5 hs]
  have go (n:ℕ) (s:ℝ) (hs:2≤ s) (ht:∑i∈T,m i≤ s+n*(4/5:ℝ)):
      moment T m z s≤bound s:=by
    induction n generalizing s with
    | zero=>
      simp only [Nat.cast_zero,zero_mul,add_zero] at ht
      have h0:0<s:=by linarith
      have h5:s^2≤5/6*s^5:=by
        have h:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hs 3)
          (sq_nonneg s)
        linarith only [h,sq_nonneg s]
      calc
        _≤ (∑i∈T,m i)* (1/s^2):=by
          rw [sum_mul]
          apply sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left _ (hm i)
          have hi:=hz i
          exact one_div_le_one_div_of_le (by positivity) (by linarith [show 0≤z i^5 by positivity])
        _≤ s*(1/s^2):=mul_le_mul_of_nonneg_right ht (by positivity)
        _≤_:=by
          unfold bound
          field_simp
          linarith only [log_nonneg (by linarith :1≤ s)]
    | succ n ih=>
      apply step _ hs
      apply ih _ (by linarith)
      rw [Nat.cast_succ] at ht
      linarith
  obtain ⟨n,hn⟩:=exists_nat_gt ((∑i∈T,m i)*2)
  have ha:=go n 2 le_rfl (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  apply le_trans _ at_two
  apply le_trans _ (add_le_add ha (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤8)))
  unfold moment
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h:=mul_le_mul_of_nonneg_left (initial _ (hz i)) (hm i)
  convert h using 1<;>ring
end ZM
namespace ZM
open Finset Real
theorem gq (b y:ℝ) (h:0<b∧b<1):
    1/(1+y^2)≤ (1-b)/((1-b)^2+y^2)+b/(b^2+y^2):=by
  have b0:=h.1
  have bt:=sub_pos.mpr h.2
  rw [show 1/(1+y^2)=(1-b)/(1+y^2)+b/(1+y^2) by ring]
  exact add_le_add (div_le_div_of_nonneg_left bt.le (by positivity) (by nlinarith))
    (div_le_div_of_nonneg_left b0.le (by positivity) (by nlinarith))
theorem dk {a b:ℝ} (ha:16≤a) (h:0<b∧b<1) (y:ℝ):
    a/(a^2+y^2)≤21/20* ((a+1/2-b)/((a+1/2-b)^2+y^2)+b/(b^2+y^2)):=by
  have hb:=h.1
  have ht:0<a+1/2-b:=by linarith [h.2]
  have b0:0<a:=by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity :0≤b/(b^2+y^2))) (by norm_num : (0:ℝ)≤21/20))
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have u:a+1/2-b≤21/20*a:=by linarith
  have v:a≤21/20*(a+1/2-b):=by linarith [h.2]
  linarith only [mul_le_mul_of_nonneg_right u (mul_nonneg b0.le ht.le),
    mul_le_mul_of_nonneg_right v (sq_nonneg y)]
theorem dm:17/10≤log (2*π):=by
  have h:=one_sub_inv_le_log_of_pos (show 0<π/2 by positivity)
  have he: (π/2)⁻¹≤2/3:=by
    rw [←one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [pi_gt_three]
  rw [log_div pi_ne_zero (by norm_num)] at h
  rw [log_mul (by norm_num) pi_ne_zero]
  linarith only [h,he,log_two_gt_d9]
theorem gg {a:ℝ} (ha:16≤a):
    log a/2-log (2*π)/2+12/5/a+ (1:ℝ)/40≤log a/2-27/40:=by
  have h:12/5/a≤3/20:=by rw [div_le_iff₀ (by linarith)];linarith
  linarith only [h,dm]
noncomputable def b4 (t:ℝ):=exp (log |t|/4)
theorem dq (y:ℝ) (hy:0< |y|):b4 y^8=y^2:=by
  unfold b4
  rw [←Real.exp_nat_mul,show (↑(8:ℕ):ℝ)*(log |y|/4)=2*log |y| by norm_num;ring,
    two_mul,Real.exp_add,exp_log hy,←pow_two,sq_abs]
theorem fC {s y:ℝ} (hs:2≤ s) (hy:0< |y|):
    (s^3/ (s^8+b4 y^8))=(s^4/ ((s^4)^2+y^2))/s:=by
  have hp:0<s:=by linarith
  rw [dq y hy,←pow_mul]
  norm_num
  field_simp
theorem fO (y:ℝ):exp (-(5/4)*Real.log |y|)=1/(b4 y^5):=by
  unfold b4
  rw [←Real.exp_nat_mul,one_div,←Real.exp_neg]
  congr 1
  norm_num
  ring
end ZM
namespace ZM
open Complex a1.a2 a1.a2.al aL Finset
open scoped Topology
noncomputable def pair (u:ℝ) (p:a7):ℝ:=
  mult p* ((u-(p:ℂ).re)/((u-(p:ℂ).re)^2+(p:ℂ).im^2)
          + (p:ℂ).re/((p:ℂ).re^2+(p:ℂ).im^2))
theorem cq (u:ℝ) (hu:1≤u):
    HasSum (pair u) ((deriv a6 (u:ℂ)/a6 (u:ℂ)).re+
      (2+Real.eulerMascheroniConstant-Real.log (4*Real.pi))/2):=by
  have bt:a6 0≠0:=by rw [b2];norm_num
  have dr:a6 (u:ℂ)≠0:=by
    intro h
    have h':=(a1.a2.av h).2
    simp only [ofReal_re] at h'
    exact h'.not_ge hu
  obtain ⟨-,b,H⟩:=c0 br bt c6
  obtain ⟨-,e0⟩:=H 0 bt
  obtain ⟨ss,es⟩:=H (u:ℂ) dr
  have hz:∀ρ:a7,(analyticOrderNatAt a6 ρ:ℂ)* (1/ (0- (ρ:ℂ))+1/ρ)=0:=by
    intro ρ;simp
  simp only [hz,tsum_zero,add_zero,eG,b2,div_one] at e0
  have hb:b.re=-((2+Real.eulerMascheroniConstant-Real.log (4*Real.pi))/2):=by
    have c2:completedRiemannZeta₀ 0=completedRiemannZeta₀ 1:=by
      rw [←completedRiemannZeta₀_one_sub];norm_num
    have :=cA
    rw [←e0,c2,neg_re]
    rw [show (2*completedRiemannZeta₀ 1).re=2* (completedRiemannZeta₀ 1).re by
      simp [mul_re]] at this
    linarith
  have b0:=Complex.reCLM.hasSum ss.hasSum
  simp only [Complex.reCLM_apply] at b0
  rw [es,add_re,hb,neg_add_eq_sub,sub_add_cancel]
  refine b0.congr_fun fun p=> ?_
  simp only [pair,mult,mul_re,natCast_re,natCast_im,zero_mul,sub_zero,add_re,one_div,
    inv_re,normSq_apply,sub_re,sub_im,ofReal_re,ofReal_im,zero_sub]
  ring
theorem cn {u:ℝ} (hu:1≤u) (p:a7):0≤pair u p:=by
  obtain ⟨h0,h1⟩:=a1.a2.av p.2
  have hp:=ay p
  have ht:0<u-(p:ℂ).re:=by linarith
  unfold pair
  positivity
theorem mass:HasSum (pair 1) (2+Real.eulerMascheroniConstant-Real.log (4*Real.pi)):=by
  have h:=cq 1 le_rfl
  rw [ofReal_one,eH,div_one,kL] at h
  have ht:=cA
  rw [show (2*completedRiemannZeta₀ 1).re=2* (completedRiemannZeta₀ 1).re by
    simp [mul_re]] at ht
  convert h using 1
  linarith only [ht]
theorem primary (p:a7):
    mult p/ (1+(p:ℂ).im^2)≤pair 1 p:=by
  unfold pair
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (gq _ _ (a1.a2.av p.2)) (ay p)
theorem bA (p:a7):19< (p:ℂ).im^2:=by
  have h:=mass.summable
  have he:=h.le_tsum p (fun q _=>cn le_rfl q)
  rw [mass.tsum_eq] at he
  have ha:=(primary p).trans_lt (he.trans_lt c7)
  rw [div_lt_iff₀ (by positivity)] at ha
  linarith only [ha,one_le_mult p]
theorem ax (p:a7):2≤ |(p:ℂ).im| :=by
  have h:=bA p
  nlinarith only [h,sq_abs (p:ℂ).im,abs_nonneg (p:ℂ).im]
theorem bR:HasSum (pair 1)
    (2+Real.eulerMascheroniConstant-Real.log (4*Real.pi))∧
    Summable (fun p:a7=>mult p/ (p:ℂ).im^2)∧
    (∑' p:a7,mult p/ (p:ℂ).im^2)≤1/19:=by
  have major:=mass.mul_left (20/19)
  have hp (p:a7):mult p/ (p:ℂ).im^2≤20/19*pair 1 p:=by
    apply le_trans _ (mul_le_mul_of_nonneg_left (primary p) (by norm_num : (0:ℝ)≤20/19))
    have h:=bA p
    have hm:=ay p
    rw [←mul_div_assoc,div_le_div_iff₀ (by linarith) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h.le hm]
  have hq:=Summable.of_nonneg_of_le (fun p=>div_nonneg (ay p) (sq_nonneg _)) hp major.summable
  refine ⟨mass,hq,(hq.tsum_le_tsum hp major.summable).trans ?_⟩
  rw [major.tsum_eq]
  linarith only [c7]
theorem gE (S:Finset a7) (s:ℝ) (hs:2≤ s):
    ∑p∈S,mult p* (s^3/(s^8+b4 (p:ℂ).im^8))≤
      21/20*(2*Real.log s-27/40)/s:=by
  have ha:16≤ s^4:=by
    exact (by norm_num : (16:ℝ)≤2^4).trans (pow_le_pow_left₀ (by norm_num) hs 4)
  have hu:1≤ s^4+1/2:=by linarith
  have b0:0<s:=by linarith
  have sum:=cq _ hu
  have hsum:=sum.summable.sum_le_tsum S (fun p _=>cn hu p)
  rw [sum.tsum_eq] at hsum
  have h1: (∑p∈S,pair (s^4+1/2) p)≤2*Real.log s-27/40:=by
    apply hsum.trans
    have hr:=gg ha
    rw [Real.log_pow] at hr
    norm_num only [Nat.cast_ofNat] at hr
    have hv:=f1 (show 2≤ s^4 by linarith)
    rw [Real.log_pow] at hv
    norm_num only [Nat.cast_ofNat] at hv
    linarith only [hv,c7,hr]
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤21/20)) b0.le)
  rw [mul_sum,Finset.sum_div]
  apply sum_le_sum
  intro p _
  rw [fC hs (by linarith only [ax p]),←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ b0.le
  unfold pair
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (dk ha (a1.a2.av p.2) _) (ay p)
theorem fQ (S:Finset a7):
    ∑p∈S,mult p*Real.exp (-(5/4)*Real.log |(p:ℂ).im|)≤5:=by
  let z (p:a7):=b4 (p:ℂ).im
  have h2:∑p∈S,mult p/z p^8≤1/19:=by
    have h:=bR.2
    apply le_trans _ ((h.1.sum_le_tsum S (fun p _=>div_nonneg (ay p) (sq_nonneg _))).trans h.2)
    exact le_of_eq (sum_congr rfl fun p _=>by
      unfold z
      rw [dq _ (by linarith only [ax p])])
  apply le_trans _ (gx S mult z ay (fun _=>Real.exp_pos _) h2 (gE S))
  apply sum_le_sum
  intro p _
  rw [fO]
  unfold z
  exact le_of_eq (by ring)
end ZM
namespace ZM
open Complex a1.a2 a1.a2.al aL Finset
open scoped Topology
theorem aM {z:ℂ} (hz:2≤ |z.im|):
    (riemannZeta z=0↔a6 z=0)∧
    analyticOrderNatAt riemannZeta z=analyticOrderNatAt a6 z:=by
  have hi:z.im≠0:=by intro h;rw [h,abs_zero] at hz;norm_num at hz
  have h0:z≠0:=fun h=>hi (by simp [h])
  have h1:z≠1:=fun h=>hi (by simp [h])
  have hg:Gammaℝ z≠0:=by
    intro h
    obtain ⟨n,he⟩:=Gammaℝ_eq_zero_iff.mp h
    apply hi
    rw [he]
    simp
  let g:ℂ→ℂ:=fun u=> (Gammaℝ u)⁻¹/(u*(u-1))
  have b0:g z≠0:=div_ne_zero (inv_ne_zero hg) (mul_ne_zero h0 (sub_ne_zero.mpr h1))
  have ha:AnalyticAt ℂ g z:=by
    have dr:AnalyticAt ℂ (fun u=> (Gammaℝ u)⁻¹) z:=
      differentiable_Gammaℝ_inv.differentiableOn.analyticOnNhd isOpen_univ z (Set.mem_univ _)
    exact dr.div (analyticAt_id.mul (analyticAt_id.sub analyticAt_const))
      (mul_ne_zero h0 (sub_ne_zero.mpr h1))
  have he:riemannZeta=ᶠ[𝓝 z] g*a6:=by
    filter_upwards [eventually_ne_nhds h0,eventually_ne_nhds h1] with u hu bt
    rw [Pi.mul_apply,cT hu bt,riemannZeta_def_of_ne_zero hu]
    unfold g
    have h:u-1≠0:=sub_ne_zero.mpr bt
    field_simp
  constructor
  · rw [he.self_of_nhds,Pi.mul_apply,mul_eq_zero,or_iff_right b0]
  · have c2:AnalyticAt ℂ a6 z:=
      br.differentiableOn.analyticOnNhd isOpen_univ z (Set.mem_univ _)
    unfold analyticOrderNatAt
    rw [analyticOrderAt_congr he,analyticOrderAt_mul ha c2,
      ha.analyticOrderAt_eq_zero.mpr b0,zero_add]
end ZM
namespace ZM
open a1.a2 a1.a2.al aL Finset
open scoped Topology
theorem g2 {ι:Type} (f:ι→ℂ):∃S:Finset ι,
    |(∑' p,f p).re| ≤1/10+∑p∈S, ‖f p‖ :=by
  by_cases hs:Summable f
  · obtain ⟨S,hS⟩:=(Metric.tendsto_nhds.mp hs.hasSum (1/10) (by norm_num)).exists
    rw [dist_comm,dist_eq_norm] at hS
    refine ⟨S,(Complex.abs_re_le_norm _).trans ?_⟩
    have h:=norm_add_le ((∑' p,f p)- (∑p∈S,f p)) (∑p∈S,f p)
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add hS.le (norm_sum_le _ _))
  · exact ⟨∅,by rw [tsum_eq_zero_of_not_summable hs];norm_num⟩
theorem coeff (n:ℕ) (hn:8≤ (n:ℝ)) (z:ℂ) (hy:2≤ |z.im|):
    ‖aH n z‖ ≤3/z.im^2+Real.exp (Real.log n*z.re)/z.im^2:=by
  have b0:0< (n:ℝ):=by linarith
  have c2: (n:ℂ)≠0:=by exact_mod_cast (show n≠0 by exact_mod_cast b0.ne')
  have hi:0< |z.im| :=by linarith
  have dr:=hi.trans_le (Complex.abs_im_le_norm z)
  have ha: |z.im| ≤ ‖2-z‖ :=by simpa using Complex.abs_im_le_norm (2-z)
  have hb: |z.im| ≤ ‖1+z‖ :=by simpa using Complex.abs_im_le_norm (1+z)
  have h0:=norm_pos_iff.mp dr
  have h2:=norm_pos_iff.mp (hi.trans_le ha)
  have h1:=norm_pos_iff.mp (hi.trans_le hb)
  have bt:0<z.im^2:=by rw [←sq_abs];positivity
  have hmul {a b:ℂ} (h: |z.im| ≤ ‖a‖) (h': |z.im| ≤ ‖b‖):
      z.im^2≤ ‖a*b‖ :=by
    rw [norm_mul,←sq_abs,pow_two]
    exact mul_le_mul h h' hi.le (norm_nonneg _)
  have hc:aH n z=2/ (z*(2-z))- (3/(n:ℂ))/ ((2-z)*(1+z))-
      (n:ℂ)^z/ (z*(1+z)):=by
    rw [aH,Complex.cpow_neg_one,add_comm z 1]
    field_simp
    ring
  have dP: ‖(n:ℂ)^z‖ =Real.exp (Real.log n*z.re):=by
    rw [Complex.cpow_def_of_ne_zero c2,Complex.norm_exp,←Complex.ofReal_natCast,
      ←Complex.ofReal_log b0.le,Complex.re_ofReal_mul]
  rw [hc]
  apply le_trans (norm_sub_le _ _)
  apply add_le_add
  · apply le_trans (norm_sub_le _ _)
    rw [norm_div,norm_div,norm_div,Complex.norm_natCast]
    norm_num
    rw [←norm_mul,←norm_mul]
    have h3:3/ (n:ℝ)≤1:=by rw [div_le_iff₀ b0];linarith
    apply le_trans (add_le_add (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) bt
      (hmul (Complex.abs_im_le_norm _) ha)) (div_le_div₀ (by norm_num) h3 bt (hmul ha hb)))
    exact le_of_eq (by ring)
  · rw [norm_div,dP]
    exact div_le_div_of_nonneg_left (by positivity) bt (hmul (Complex.abs_im_le_norm _) hb)
theorem gh {t y b:ℝ} (ht:0<t) (hy:0< |y|):
    t*Real.exp (Real.log t*b)/y^2=
      t^2*Real.exp (-(1-b)*Real.log t-2*Real.log |y|):=by
  rw [Real.exp_sub,two_mul,Real.exp_add,Real.exp_log hy,←pow_two,sq_abs,
    show -(1-b)*Real.log t=Real.log t*b-Real.log t by ring,
    Real.exp_sub,Real.exp_log ht]
  field_simp
end ZM
namespace ZM
open Chebyshev Real Finset MeasureTheory
open scoped ArithmeticFunction
theorem part (n:ℕ) (t:ℝ) (hl:n≤t) (hu:t≤ (n:ℝ)+1):
    (∫u in (0:ℝ)..t,Chebyshev.psi u)=(∫u in (0:ℝ)..(n:ℝ),Chebyshev.psi u)+
      (t-n)*Chebyshev.psi n:=by
  have h: (∫u in (n:ℝ)..t,Chebyshev.psi u)=
           (∫_ in (n:ℝ)..t,Chebyshev.psi n):=by
    apply intervalIntegral.integral_congr_Ioo_of_le hl
    intro u b0
    have he: ⌊u⌋₊=n:=Nat.floor_eq_iff (by linarith [b0.1]:0≤u) |>.mpr
      ⟨b0.1.le,b0.2.trans_le hu⟩
    rw [psi_eq_psi_coe_floor u,he]
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  rw [←h]
  exact (intervalIntegral.integral_add_adjacent_intervals psi_mono.intervalIntegrable
    psi_mono.intervalIntegrable).symm
theorem fy (n:ℕ):
    (∫u in (0:ℝ)..(n:ℝ),Chebyshev.psi u)=
    ∑k∈range n,(Λ k:ℝ)*((n:ℝ)-k):=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Nat.cast_succ,part n _ (by linarith) le_rfl,ih,add_sub_cancel_left,one_mul]
    have he:Chebyshev.psi n=∑k∈range (n+1),(Λ k:ℝ):=by
      unfold Chebyshev.psi
      rw [Nat.floor_natCast,show range (n+1)=Icc 0 n by ext;simp,
          ←add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
      simp
    rw [he,sum_range_succ,sum_range_succ,add_sub_cancel_left,mul_one,←add_assoc,←sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intros
    ring
theorem fB (n:ℕ) (hn:1≤n):
    (∫u in (0:ℝ)..(n:ℝ),Chebyshev.psi u)=
    n*∑k∈range n,(Λ k:ℝ)*(1-(k:ℝ)/n):=by
  rw [fy,mul_sum]
  apply sum_congr rfl
  have hp:0< (n:ℝ):=by exact_mod_cast hn
  intros
  field_simp
theorem gv {n u psi E d W M:ℝ}
    (hn:8≤n) (hu:0≤u) (bt:u≤1)
    (hp:0≤psi) (e3:psi≤6*n)
    (he:1-3/(2*n)≤E) (dr:E≤1)
    (hd:-0.6≤d) (c2:d≤0)
    (hw: |n*W| ≤n*(1/10+3/19)+M):
    |n*W+n*E-7*n/2+3-(n-1)*d+u*psi-u*n-u^2/2| ≤4*(n+u)+M:=by
  have b0:0<n:=by linarith
  have dP:n-3/2≤n*E:=by
    apply le_trans _ (mul_le_mul_of_nonneg_left he b0.le)
    exact le_of_eq (by field_simp)
  have ha:=mul_le_mul_of_nonneg_left dr b0.le
  have hb:=mul_le_mul_of_nonneg_left hd (by linarith :0≤n-1)
  have hc:=mul_le_mul_of_nonneg_left c2 (by linarith :0≤n-1)
  have e4:=mul_le_mul_of_nonneg_right bt b0.le
  have e5:=mul_le_mul_of_nonneg_left e3 hu
  have e6:=mul_nonneg hu hp
  have er:=pow_le_pow_left₀ hu bt 2
  obtain ⟨es,h0⟩:=abs_le.mp hw
  apply abs_le.mpr
  constructor <;>linarith only [hn,hu,dP,ha,hb,hc,e4,e5,e6,er,es,h0,sq_nonneg u]
end ZM
namespace ZM
open a1.a2 a1.a2.al aL Finset Chebyshev
open scoped ArithmeticFunction
noncomputable def weight (t:ℝ) (z:ℂ):ℝ:=
  (analyticOrderNatAt riemannZeta z:ℝ)*Real.exp (-(1-z.re)*Real.log t-2*Real.log |z.im|)
noncomputable def principal (n:ℕ) (p:a7):ℂ:=
  (analyticOrderNatAt a6 p:ℂ)*aH n p
theorem fN (n:ℕ) (t:ℝ) (hn:8≤ (n:ℝ)) (ht: (n:ℝ)≤t) (p:a7):
    n* ‖principal n p‖ ≤3*n* (mult p/ (p:ℂ).im^2)+t^2*weight t p:=by
  have b0:0< (n:ℝ):=by linarith
  have bt:=b0.trans_le ht
  have hm:=ay p
  have hi:0< |(p:ℂ).im| :=by linarith only [ax p]
  have hr:=(a1.a2.av p.2).1
  have hpow:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (Real.log_le_log b0 ht) hr.le)
  have h:=mul_le_mul ht hpow (Real.exp_pos _).le bt.le
  have hq:=mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h
    (sq_nonneg (p:ℂ).im)) hm
  rw [gh (b:=(p:ℂ).re) bt hi] at hq
  unfold weight principal
  rw [norm_mul,Complex.norm_natCast,(aM (ax p)).2]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (coeff n hn p (ax p)) hm) b0.le)
  change (n:ℝ)* (mult p*_)≤_+t^2* (mult p*_)
  linear_combination hq
theorem zeros (n:ℕ) (t:ℝ) (hn:8≤ (n:ℝ)) (ht: (n:ℝ)≤t):
    ∃S:Finset ℂ,(∀z∈S,riemannZeta z=0∧2≤ |z.im|)∧
    |(n:ℝ)*(∑' p,principal n p).re| ≤
      n*(1/10+3/19)+t^2*∑z∈S,weight t z:=by
  obtain ⟨S,hS⟩:=g2 (principal n)
  let e:a7↪ℂ:=⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨S.map e,?_,?_⟩
  · intro z hz
    obtain ⟨p,_,rfl⟩:=mem_map.mp hz
    exact ⟨(aM (ax p)).1.mpr p.2,ax p⟩
  · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n),sum_map]
    apply le_trans (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg n))
    have h2:=bR.2
    have hq:=(h2.1.sum_le_tsum S (fun p _=>div_nonneg (ay p) (sq_nonneg _))).trans h2.2
    have hw:=sum_le_sum (s:=S) (fun p _=>fN n t hn ht p)
    rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum] at hw
    change _≤_+t^2*∑p∈S,weight t p
    linarith only [hw,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg n)]
theorem fu:cb.H1:=by
  intro t ht
  let n:=⌊t⌋₊
  have c2: (8:ℝ)≤t:=by
    exact ((by norm_num : (8:ℝ)≤2^3).trans (pow_le_pow_right₀ (by norm_num) (by decide :3≤626))).trans ht
  have dr:8≤n:=Nat.le_floor (by norm_num;exact c2)
  have hn:8≤ (n:ℝ):=by exact_mod_cast dr
  have hx:1≤n:=by omega
  have bt:0< (n:ℝ):=by linarith
  have hl: (n:ℝ)≤t:=Nat.floor_le (by linarith only [c2])
  have hu:t≤ (n:ℝ)+1:=(Nat.lt_floor_add_one _).le
  obtain ⟨S,hS,hW⟩:=zeros n t hn hl
  refine ⟨S,hS,?_⟩
  have hE:=(je n hx).2
  have hd:=iT.2
  have dP:Chebyshev.psi n≤6*(n:ℝ):=by
    apply le_trans (psi_le_const_mul_self bt.le)
    apply mul_le_mul_of_nonneg_right _ bt.le
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9]
  have h:=gv hn (show 0≤t-n by linarith) (by linarith)
    (psi_nonneg _) dP hE.1 hE.2 hd.1 hd.2 hW
  rw [add_sub_cancel] at h
  have b0:=congrArg Complex.re (kB n hx)
  have e1: (1-1/ (n:ℂ))=((1-1/n:ℝ):ℂ):=by push_cast;rfl
  have e2: ((n:ℂ)/2+ (Real.log n:ℂ)-7/2+3/ (n:ℂ))
      =(((n:ℝ)/2+Real.log n-7/2+3/n:ℝ):ℂ):=by push_cast;rfl
  rw [e1,e2] at b0
  simp only [Complex.ofReal_re,Complex.sub_re,Complex.add_re,Complex.re_ofReal_mul] at b0
  rw [part n t hl hu,fB n hx,b0]
  apply le_trans _ h
  apply le_of_eq
  congr 1
  unfold principal
  field_simp
  ring
end ZM
namespace aO
noncomputable section
def kernel (s β T:ℝ):ℝ:=
  (s-β)/ ((s-β)^2+T^2)+ (s-1+β)/ ((s-1+β)^2+T^2)
def u (s β:ℝ):=s*(s-1)+β*(1-β)
theorem positive {s β:ℝ} (hs:1<s) (h0:0≤β) (h1:β≤1):
    0<u s β:=by
  unfold u
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith))
    (mul_nonneg h0 (by linarith))
theorem ck {s β:ℝ} (hs:1<s) (h0:0≤β) (h1:β≤1) (T:ℝ):
    kernel s β T=
      (2*s-1)*((u s β+T^2)/((u s β+T^2)^2+ (2*β-1)^2*T^2)):=by
  have h:0<s-β:=by linarith
  have h':0<s-1+β:=by linarith
  have e: (u s β+T^2)^2+ (2*β-1)^2*T^2=
      ((s-β)^2+T^2)*((s-1+β)^2+T^2):=by unfold u;ring
  rw [e]
  unfold kernel
  field_simp
  unfold u
  ring
theorem fX {x y c t:ℝ} (hx:0<x) (hy:x≤y)
    (bt:1≤y) (hc:0≤c) (hc':c≤1) (ht:0≤t):
    (y+t)/((y+t)^2+c*t)≤ (x+t)/((x+t)^2+c*t):=by
  have h:0<y:=hx.trans_le hy
  have hk:c*t≤ (x+t)*(y+t):=by
    have b0:c*t≤t:=mul_le_of_le_one_left ht hc'
    exact b0.trans ((show t≤x+t by linarith).trans
      (le_mul_of_one_le_right (by positivity) (by linarith)))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hk)]
theorem fW {s b k β:ℝ} (hs:1<s) (hb:s≤b)
    (bt:1≤b*(b-1)) (hk:k*(2*b-1)≤2*s-1)
    (h0:0≤β) (h1:β≤1) (T:ℝ):
    k*kernel b β T≤kernel s β T:=by
  have b0:=hs.trans_le hb
  rw [ck b0 h0 h1,ck hs h0 h1,←mul_assoc]
  have hu:=positive b0 h0 h1
  have dr:u s β≤u b β:=by
    unfold u
    linarith only [mul_nonneg (sub_nonneg.mpr hb) (show 0≤b+s-1 by linarith)]
  have c2:1≤u b β:=
    bt.trans (le_add_of_nonneg_right (mul_nonneg h0 (by linarith)))
  have hh: (2*β-1)^2≤1:=by nlinarith
  exact mul_le_mul hk (fX (positive hs h0 h1) dr c2 (sq_nonneg _) hh (sq_nonneg T))
    (by positivity) (by linarith)
theorem gu {s b k β:ℝ} (hs:1<s) (hb:s≤b)
    (hk:0≤k) (hj:k*(2*b-1)*s≤b*(b-1))
    (h0:0≤β) (h1:β≤1):
    1/(s-β)+k*kernel b β 0≤kernel s β 0:=by
  have hp:=hs.trans_le hb
  have b0:=positive hp h0 h1
  have hx:0<s-β:=by linarith
  have hy:0<s-1+β:=by linarith
  have eq:kernel b β 0=(2*b-1)/u b β:=by
    rw [ck hp h0 h1]
    ring_nf
    field_simp
    <;>ring
  have eq':kernel s β 0=1/(s-β)+1/(s-1+β):=by
    unfold kernel
    simp only [zero_pow (by decide :2≠0),add_zero]
    field_simp
  rw [eq,eq',add_le_add_iff_left,←mul_div_assoc,div_le_div_iff₀ b0 hy,one_mul]
  exact (mul_le_mul_of_nonneg_left (by linarith :s-1+β≤ s)
    (mul_nonneg hk (by linarith))).trans (hj.trans
      (le_add_of_nonneg_right (mul_nonneg h0 (by linarith))))
theorem df {r β:ℝ} (hr:0<r) (bt:r≤13/120)
    (h0:0≤β) (h1:β≤1):
    let s:=1+r
    let b:=1.619+0.93*r
    (∀T,0.4465*kernel b β T≤kernel s β T)∧
    1/(s-β)+0.4465*kernel b β 0≤kernel s β 0:=by
  intro s b
  have hs:1<s:=by unfold s;linarith
  have hb:s≤b:=by unfold s b;linarith
  have b0:1≤b*(b-1):=by unfold b;nlinarith
  have hj:0.4465*(2*b-1)*s≤b*(b-1):=by unfold s b;nlinarith
  have hk:0.4465*(2*b-1)≤2*s-1:=by unfold s b;linarith
  exact ⟨fW hs hb b0 hk h0 h1,gu hs hb (by norm_num) hj h0 h1⟩
theorem poly (x:ℝ):
    0≤11.01814792+18.798816*x+11.5352*(2*x^2-1)+
      4.72*(4*x^3-3*x)+(8*x^4-8*x^2+1):=by
  have h:0≤8*((x+0.91)*(x+0.27))^2:=by positivity
  linarith only [h]
theorem finish {Q β:ℝ} (hQ:30≤Q) (hb:β<1)
    (h:18.798816/(1+3.25/Q-β)≤11.01814792/(3.25/Q)+9.977948928*(Q/9.67)):
    1≤ (1-β)*Q:=by
  have hq:0<Q:=by linarith
  by_contra! he
  have hx:0<1+3.25/Q-β:=by
    linarith only [hb,show 0<3.25/Q by positivity]
  have h1:1+3.25/Q-β<4.25/Q:=by
    field_simp
    linarith
  have hl:=lt_of_lt_of_le (div_lt_div_of_pos_left (by norm_num) hx h1) h
  field_simp at hl
  <;>linarith
end
end aO
namespace ah
def D:Nat:=10^14
def step (n:Nat):Nat:=n^2/D
def bB (a:Nat):Nat→Nat
  | 0=>a
  | i+1=>step (bB a i)
def lower (p q:Nat):Nat:=bB (D+D*p/(q*65536)) 16
def scale (a w s:Nat):Nat:=(D*w*a*s)/(a^2*D+s)
def bD (s:Nat):Nat:=
  scale 2500 300 s+scale 10000 400 s+scale 40000 200 s+
  scale 200000 110 s+scale 2000000 20 s+scale 50000000 4 s
def q (i:Nat):Nat:=max 300000 (967*(i+1-232))
def row (i:Nat):Bool:=
  decide (430^2*10000*D^2≤bD (lower (2*i) 100)*lower 4300000 (q i))
def block (i:Nat):Nat→Bool
 | 0=>true
 | n+1=>row (i+n)&&block i n
set_option maxRecDepth 6000 in
theorem checked:block 540 1860=true:=by decide +kernel
theorem g1 (i k j:Nat) (h:block i k=true) (l:i≤j) (r:j< i+k):
    row j=true:=by
  induction k with
  | zero=>omega
  | succ k ih=>
    simp only [block,Bool.and_eq_true] at h
    by_cases he:j=i+k
    · exact he.symm▸h.1
    · exact ih h.2 (by omega)
theorem gb (i:Nat) (hl:540≤ i) (hu:i<2400):
     430^2*10000*D^2≤bD (lower (2*i) 100)*lower 4300000 (q i):=
  of_decide_eq_true (g1 540 1860 i checked hl hu)
end ah
namespace ah
open Real
theorem bU: (0:ℝ)<D:=by norm_num [D]
theorem gm {a:ℕ} {z:ℝ} (ha: (a:ℝ)≤D*exp z) (k:ℕ):
    (bB a k:ℝ)≤D*exp (2^k*z):=by
  have hd:=bU
  induction k with
  | zero=>simpa [bB] using ha
  | succ k ih=>
    rw [bB,step]
    apply le_trans Nat.cast_div_le
    rw [Nat.cast_pow,div_le_iff₀ hd]
    apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ih 2)
    rw [show (2:ℝ)^(k+1)*z=2^k*z+2^k*z by ring,exp_add]
    exact le_of_eq (by ring)
theorem de (p b:ℕ) (hb:0<b):
    (lower p b:ℝ)≤D*exp (p/(b:ℝ)):=by
  have hd:=bU
  have b0: (0:ℝ)<b:=by exact_mod_cast hb
  let z:=(p:ℝ)/(b*65536)
  have base: ((D+D*p/(b*65536):ℕ):ℝ)≤D*exp z:=by
    rw [Nat.cast_add]
    apply le_trans (add_le_add_right (Nat.cast_div_le (m:=D*p) (n:=b*65536)) (D:ℝ))
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) hd.le)
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    unfold z
    exact le_of_eq (by ring)
  unfold lower
  have h:=gm base 16
  rw [show (2:ℝ)^16*z=p/(b:ℝ) by unfold z;field_simp;ring] at h
  exact h
noncomputable def value (a w:ℕ) (y:ℝ):ℝ:=w* (a:ℝ)*y/ ((a:ℝ)^2+y)
noncomputable def total (y:ℝ):ℝ:=
  value 2500 300 y+value 10000 400 y+value 40000 200 y+
  value 200000 110 y+value 2000000 20 y+value 50000000 4 y
theorem bh {y:ℝ} {s:ℕ} (hs: (s:ℝ)≤D*y) (hy:0<y)
    (a w:ℕ) (ha:0<a): (scale a w s:ℝ)≤D*value a w y:=by
  have hd:=bU
  have b0: (0:ℝ)<a:=by exact_mod_cast ha
  unfold scale value
  apply le_trans Nat.cast_div_le
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs
    (show 0≤ (D:ℝ)*w*(a:ℝ)^3 by positivity)]
theorem gl {y:ℝ} {s:ℕ} (hs: (s:ℝ)≤D*y) (hy:0<y):
    (bD s:ℝ)≤D*total y:=by
  unfold bD total
  simp only [Nat.cast_add,mul_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (bh hs hy 2500 300 (by decide)) (bh hs hy 10000 400 (by decide)))
    (bh hs hy 40000 200 (by decide))) (bh hs hy 200000 110 (by decide)))
    (bh hs hy 2000000 20 (by decide))) (bh hs hy 50000000 4 (by decide))
noncomputable def Q (u:ℝ):ℝ:=max 30 (9.67*(u-2.32))
theorem gC {i:ℕ} {u:ℝ} (hi:540≤ i) (hx:100*u< (i:ℝ)+1):
    10000*Q u≤ (q i:ℝ):=by
  have hn:232≤ i+1:=by omega
  have h₁: (300000:ℝ)≤ (q i:ℝ):=by
    exact_mod_cast (show 300000≤q i from le_max_left _ _)
  have h₂: ((967*(i+1-232):ℕ):ℝ)≤ (q i:ℝ):=by
    exact_mod_cast (show 967*(i+1-232)≤q i from le_max_right _ _)
  rw [Nat.cast_mul,Nat.cast_sub hn,Nat.cast_add] at h₂
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h₂
  unfold Q
  rcases le_total (9.67*(u-2.32)) 30 with h|h
  · rw [max_eq_left h];linarith only [h₁]
  · rw [max_eq_right h];linarith only [h₂,hx]
set_option maxRecDepth 6000 in
theorem gn {u:ℝ} (hu:5.4≤u) (bt:u<24):
    430^2*exp (-(430/Q u))≤total (exp (2*u))/10000:=by
  let i:=⌊100*u⌋₊
  have hi:540≤ i:=Nat.le_floor (by norm_num;linarith)
  have hj:i<2400:=(Nat.floor_lt (by linarith :0≤100*u)).mpr (by norm_num;linarith)
  have hl: (i:ℝ)≤100*u:=Nat.floor_le (by linarith)
  have hr:100*u< (i:ℝ)+1:=Nat.lt_floor_add_one _
  have hq:0<Q u:=lt_of_lt_of_le (by norm_num : (0:ℝ)<30) (le_max_left _ _)
  have hd:=bU
  have b0:0<q i:=lt_of_lt_of_le (by decide :0<300000) (le_max_left _ _)
  have hs: (lower (2*i) 100:ℝ)≤D*exp (2*u):=by
    apply le_trans (de (2*i) 100 (by decide))
    apply mul_le_mul_of_nonneg_left _ hd.le
    apply Real.exp_le_exp.mpr
    norm_num only [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hl]
  have he: (lower 4300000 (q i):ℝ)≤D*exp (430/Q u):=by
    apply le_trans (de _ _ b0)
    apply mul_le_mul_of_nonneg_left _ hd.le
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff₀ (show (0:ℝ)<q i by exact_mod_cast b0) hq]
    norm_num only [Nat.cast_ofNat]
    linarith only [gC hi hr]
  have cert: (430:ℝ)^2*10000* (D:ℝ)^2≤
      (bD (lower (2*i) 100):ℝ)* (lower 4300000 (q i):ℝ):=by
    exact_mod_cast gb i hi hj
  have hc:=gl hs (Real.exp_pos _)
  have h:=cert.trans (mul_le_mul hc he (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans hc))
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hd)).mp
  linarith only [h]
end ah
namespace ah
open Real
theorem cj {a L d:ℝ} (ha:0<a) (hl:a≤L) (hc:2≤d*a):
    L^2*exp (-(d*L))≤a^2*exp (-(d*a)):=by
  have hs:L≤a*exp ((d*(L-a))/2):=by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) ha.le)
    linarith only [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hl)]
  have h:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha.le.trans hl) hs 2)
    (exp_pos (-(d*L))).le
  rw [mul_pow,sq (exp _),mul_assoc,←exp_add,←exp_add,
    show d*(L-a)/2+d*(L-a)/2+-(d*L)=-(d*a) by ring] at h
  exact h
theorem cp (n:ℕ): (2.718:ℝ)^n≤exp n:=by
  have h:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.718)
    (show (2.718:ℝ)≤exp 1 by linarith [exp_one_gt_d9]) n
  rw [←exp_nat_mul,mul_one] at h
  exact h
theorem small {L d:ℝ} (hl:430≤L) (hd:1/30≤d):
    L^2*exp (-(d*L))≤0.13:=by
  apply (cj (by norm_num) hl (by linarith)).trans
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have h: (2.718:ℝ)^14* (4/3)≤exp (d*430):=by
    have he: (4/3:ℝ)≤exp (1/3):=by linarith [Real.add_one_le_exp (1/3)]
    apply le_trans (mul_le_mul (cp 14) he (by norm_num) (by positivity))
    rw [←exp_add,exp_le_exp]
    norm_num
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤0.13))
  norm_num
theorem gB {L d u:ℝ} (hl:430≤L) (hu:24≤u)
    (hd:1≤d*Q u):L^2*exp (-(d*L)-2*u)≤0.001*exp (-(5/4)*u):=by
  have c2:0<u:=by linarith
  have hq:0<Q u:=lt_of_lt_of_le (by norm_num : (0:ℝ)<30) (le_max_left _ _)
  have b0:0<d:=by
    by_contra! h
    linarith only [hd,mul_nonpos_of_nonpos_of_nonneg h hq.le]
  have bt:Q u≤10*u:=max_le (by linarith) (by linarith)
  have h1:L≤ (10*u)*exp (d*L/2):=by
    have h:d*L≤exp (d*L/2):=by
      rw [show d*L/2=(d*L/2-1)+1 by ring,exp_add]
      apply le_trans _ (mul_le_mul (show d*L/2≤exp (d*L/2-1) by
        linarith only [add_one_le_exp (d*L/2-1)]) (show 2≤exp 1 by
        linarith [exp_one_gt_d9]) (by norm_num) (by positivity))
      linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left h (show 0≤10*u by positivity))
    linarith only [mul_le_mul_of_nonneg_right
      (hd.trans (mul_le_mul_of_nonneg_left bt b0.le)) (show 0≤L by linarith)]
  have h2: (10*u)^2*exp (-(3/4*u))≤0.001:=by
    have he:=cj (by norm_num) hu (d:=3/4) (by norm_num)
    have hm: (24:ℝ)^2*exp (-(3/4*24))≤0.00001:=by
      rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
      rw [show (3/4*24:ℝ)=(18:ℕ) by norm_num]
      apply le_trans _ (mul_le_mul_of_nonneg_left (cp 18) (by norm_num))
      norm_num
    linarith only [he,hm]
  have h3:=pow_le_pow_left₀ (show 0≤L by linarith) h1 2
  apply le_trans (mul_le_mul_of_nonneg_right h3 (exp_pos _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)
  rw [mul_pow,sq (exp _),mul_assoc,←exp_add,←exp_add,
    show d*L/2+d*L/2+(-(d*L)-2*u)=-(3/4*u)+(-(5/4)*u) by ring,exp_add,mul_assoc]
theorem medium {L d u:ℝ} (hl:430≤L) (hu:5.4≤u) (bt:u<24)
    (hd:1≤d*Q u):
    L^2*exp (-(d*L))≤total (exp (2*u))/10000:=by
  have hq:0<Q u:=lt_of_lt_of_le (by norm_num : (0:ℝ)<30) (le_max_left _ _)
  have c2:Q u≤215:=max_le (by norm_num) (by linarith)
  have b0:1/Q u≤d:=(div_le_iff₀ hq).mpr hd
  have hs:2≤ (1/Q u)*430:=by
    rw [div_mul_eq_mul_div,le_div_iff₀ hq];linarith
  apply le_trans _ (gn hu bt)
  apply le_trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right b0 (by linarith :0≤L))))
    (sq_nonneg L))
  simpa only [div_mul_eq_mul_div,one_mul] using cj (by norm_num) hl hs
end ah
namespace ah
open Real Finset ZM a1.a2 a1.a2.al aL
noncomputable def reflect:a7↪a7:={
  toFun:=fun p=> ⟨1-p.val,(f2 p.val).trans p.property⟩
  inj':=by
    intro p q h
    have hh:1-p.val=1-q.val:=congrArg (fun x:a7=>x.val) h
    exact Subtype.ext (by linear_combination-hh)
}
theorem d5 (p:a7):mult (reflect p)=mult p:=by
  let g:ℂ→ℂ:=fun z=>1-z
  have h:a6∘g=a6:=funext f2
  have hg:AnalyticAt ℂ g p.val:=analyticAt_const.sub analyticAt_id
  have hg':deriv g p.val≠0:=by
    have ha:HasDerivAt g (-1) p.val:=(hasDerivAt_id' p.val).const_sub 1
    rw [ha.deriv];norm_num
  have he:analyticOrderAt (a6∘g) p.val=analyticOrderAt a6 (g p.val):=
    analyticOrderAt_comp_of_deriv_ne_zero hg hg'
  rw [h] at he
  change (analyticOrderNatAt a6 (g p.val):ℝ)=analyticOrderNatAt a6 p.val
  unfold analyticOrderNatAt
  rw [he]
noncomputable def k (a:ℝ) (p:a7):=mult p* (a/(a^2+p.val.im^2))
theorem gd (a:ℝ) (p:a7):k a (reflect p)=k a p:=by
  unfold k
  rw [d5]
  change mult p* (a/(a^2+(1-p.val).im^2))=_
  simp [Complex.sub_im]
theorem gD (S:Finset a7) {a b:ℝ} (ha:2500≤a) (hb:a≤exp b):
    ∑p∈S,k a p≤21/20*((b-17/10)/2+0.026):=by
  have hh:1≤a+1/2:=by linarith
  have hf:=cq _ hh
  have hs:=hf.summable.sum_le_tsum S (fun p _=>cn hh p)
  rw [hf.tsum_eq] at hs
  have bt:∑p∈S,pair (a+1/2) p≤ (b-17/10)/2+0.026:=by
    apply hs.trans
    have b0:=Real.log_le_iff_le_exp (show 0<a by linarith) |>.mpr hb
    have hdiv:12/5/a≤0.001:=(div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith only [f1 (show 2≤a by linarith),c7,ZM.dm,b0,hdiv]
  apply le_trans _ (mul_le_mul_of_nonneg_left bt (by norm_num : (0:ℝ)≤21/20))
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  unfold k pair
  rw [mul_left_comm (21/20:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (dk (by linarith) (a1.a2.av p.property) p.val.im) (ay p)
theorem bk (S:Finset a7) (hr:∀p∈S,1/2<p.val.re)
    {a b:ℝ} (ha:2500≤a) (hb:a≤exp b):
    ∑p∈S,k a p≤21/40*((b-17/10)/2+0.026):=by
  classical
  have hd:Disjoint S (S.map reflect):=by
    rw [disjoint_left]
    intro p hp hi
    obtain ⟨q,hq,rfl⟩:=mem_map.mp hi
    have h:1/2< (1-q.val).re:=hr (reflect q) hp
    rw [Complex.sub_re,Complex.one_re] at h
    linarith only [h,hr q hq]
  have hw:=gD (S∪S.map reflect) ha hb
  rw [sum_union hd,sum_map] at hw
  simp only [gd] at hw
  linarith only [hw]
theorem bg {a b:ℝ} (n:ℕ) (hn:0≤b-n+1) (ha:a≤ (2.718:ℝ)^n*(b-n+1)):
    a≤exp b:=by
  apply ha.trans
  apply le_trans (mul_le_mul (cp n) (add_one_le_exp _) hn (by positivity))
  rw [←exp_add]
  exact Real.exp_le_exp.mpr (by linarith)
noncomputable def aW (p:a7):ℝ:=
  (300*k 2500 p+400*k 10000 p+200*k 40000 p+110*k 200000 p+
    20*k 2000000 p+4*k 50000000 p)/10000
theorem gs (S:Finset a7) (h:∀p∈S,1/2<p.val.re):
    ∑p∈S,aW p≤0.222:=by
  have h1:=bk S h (a:=2500) (b:=8) le_rfl (bg 8 (by norm_num) (by norm_num))
  have h2:=bk S h (a:=10000) (b:=9.5) (by norm_num) (bg 9 (by norm_num) (by norm_num))
  have h3:=bk S h (a:=40000) (b:=11) (by norm_num) (bg 11 (by norm_num) (by norm_num))
  have h4:=bk S h (a:=200000) (b:=12.5) (by norm_num) (bg 12 (by norm_num) (by norm_num))
  have h5:=bk S h (a:=2000000) (b:=15) (by norm_num) (bg 15 (by norm_num) (by norm_num))
  have h6:=bk S h (a:=50000000) (b:=18) (by norm_num) (bg 18 (by norm_num) (by norm_num))
  unfold aW
  rw [←sum_div]
  simp only [sum_add_distrib,←mul_sum]
  linarith only [h1,h2,h3,h4,h5,h6]
theorem fU (p:a7):
    aW p=mult p* (total (p.val.im^2)/10000/p.val.im^2):=by
  have h:=bA p
  have hy:p.val.im≠0:=by intro he;rw [he] at h;norm_num at h
  have hs (a w:ℕ):mult p*value a w (p.val.im^2)/p.val.im^2=
      w*k a p:=by
    unfold k value
    rw [←mul_div_assoc,div_right_comm]
    field_simp
  unfold aW total
  rw [←mul_div_assoc,←mul_div_assoc,div_right_comm _ 10000]
  simp only [mul_add,add_div,hs,Nat.cast_ofNat]
end ah
namespace ah
open Real
theorem gy:log 3≤1.1:=by
  have h: (1.025:ℝ)^4≤exp 0.1:=by
    have hh:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1.025)
      (show (1.025:ℝ)≤exp 0.025 by linarith [add_one_le_exp 0.025]) 4
    rw [←Real.exp_nat_mul] at hh
    norm_num at hh⊢
    exact hh
  apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<3)).mpr
  rw [show (1.1:ℝ)=1+0.1 by norm_num,exp_add]
  apply le_trans _ (mul_le_mul (show (2.718:ℝ)≤exp 1 by linarith [exp_one_gt_d9]) h
    (by norm_num) (by positivity))
  norm_num
theorem fZ {T:ℝ} (ht:4≤T):
    log T-2.39+8/T≤Q (log T)/9.67:=by
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<9.67)).mpr
  have b0:0<T:=by linarith
  have h2:log 2≤0.7:=by linarith [log_two_lt_d9]
  have hq:30≤Q (log T):=le_max_left _ _
  rcases le_total T 16 with h|h
  · have hb:=Real.log_le_log b0 (show T≤ (2:ℝ)^4 by norm_num;exact h)
    rw [log_pow] at hb
    norm_num only [Nat.cast_ofNat] at hb
    have he:8/T≤2:=(div_le_iff₀ b0).mpr (by linarith)
    linarith only [hb,hq,h2,he]
  rcases le_total T 128 with h'|h'
  · have hb:=Real.log_le_log b0 (show T≤ (2:ℝ)^7 by norm_num;exact h')
    rw [log_pow] at hb
    norm_num only [Nat.cast_ofNat] at hb
    have he:8/T≤0.5:=(div_le_iff₀ b0).mpr (by linarith)
    linarith only [hb,hq,h2,he]
  · have hh:9.67* (log T-2.32)≤Q (log T):=le_max_right _ _
    have he:8/T≤1/16:=(div_le_iff₀ b0).mpr (by linarith)
    linarith only [he,hh]
noncomputable def aQ (Y:ℝ):=(1-0.4465)/2*(log Y-1.83)+3/Y
theorem fm {T β a b c d e:ℝ} (ht:4≤T) (hb:β<1)
    (ha:a≤1/(3.25/Q (log T))-0.88)
    (h1:b≤aQ T-1/(1+3.25/Q (log T)-β))
    (h2:c≤aQ (2*T)) (h3:d≤aQ (3*T)) (h4:e≤aQ (4*T))
    (h0:0≤11.01814792*a+18.798816*b+11.5352*c+4.72*d+e):
    1≤ (1-β)*Q (log T):=by
  have hq:30≤Q (log T):=le_max_left _ _
  have c2:0<T:=by linarith
  have b0:log 2≤0.7:=by linarith [log_two_lt_d9]
  have bt:log 4≤1.4:=by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith only [b0]
  unfold aQ at h1 h2 h3 h4
  rw [Real.log_mul (by norm_num) c2.ne',←div_div] at h2 h3 h4
  apply aO.finish hq hb
  have hp:0<1/T:=by positivity
  have he:=fZ ht
  simp only [div_eq_mul_inv,one_mul] at h1 h2 h3 h4 ha hp he⊢
  linarith only [ha,h0,h1,h2,h3,h4,b0,gy,bt,hp,he]
end ah
namespace ah
open Real Finset ZM a1.a2 aL
open cb
def bT:Prop:=
  ∀z:ℂ,riemannZeta z=0→2≤ |z.im| →1≤ (1-z.re)*Q (log |z.im|)
noncomputable def bz (L:ℝ) (p:a7):=
  mult p*exp (-(1-p.val.re)*L-2*log |p.val.im|)
theorem gF {L:ℝ} (hl:430≤L) (p:a7)
    (hr:1≤ (1-p.val.re)*Q (log |p.val.im|)):
    L^2*bz L p≤0.13*(mult p/p.val.im^2)+
      0.001* (mult p*exp (-(5/4)*log |p.val.im|))+
      (if 1/2<p.val.re then aW p else 0):=by
  let u:=log |p.val.im|
  let d:=1-p.val.re
  have hm:=ay p
  have hy:0< |p.val.im| :=by linarith only [ax p]
  have hk:0≤aW p:=by unfold aW k;positivity
  have hi:0≤ (if 1/2<p.val.re then aW p else 0):=by split<;>positivity
  have eq:L^2*bz L p=(L^2*exp (-(d*L)))* (mult p/p.val.im^2):=by
    unfold bz d
    rw [exp_sub,two_mul,exp_add,exp_log hy,←pow_two,sq_abs,neg_mul]
    ring
  by_cases hb:1/30≤d
  · rw [eq]
    apply le_trans (mul_le_mul_of_nonneg_right (small hl hb) (by positivity))
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right hi)
  have b0:1/2<p.val.re:=by unfold d at hb;linarith
  have hu:5.4≤u:=by
    by_contra! hu'
    have hq:Q u=30:=max_eq_left (by linarith)
    change 1≤d*Q u at hr
    rw [hq] at hr
    linarith
  by_cases ht:u<24
  · rw [eq,if_pos b0]
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [fU]
    have h:=medium hl hu ht hr
    unfold u at h
    rw [two_mul,exp_add,exp_log hy,←pow_two,sq_abs] at h
    apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
    exact le_of_eq (by ring)
  · have h:=gB hl (le_of_not_gt ht) hr
    apply le_trans _ (le_add_of_nonneg_right hi)
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    unfold bz
    rw [neg_mul (1-p.val.re)]
    linarith only [mul_le_mul_of_nonneg_left h hm]
theorem g9 (region:bT) {L:ℝ} (hl:430≤L) (S:Finset a7):
    L^2*∑p∈S,bz L p≤0.239:=by
  have hh:=bR.2
  have hq:=(hh.1.sum_le_tsum S (fun p _=>div_nonneg (ay p) (sq_nonneg _))).trans hh.2
  have hi:=fQ S
  have hs:=gs (S.filter (fun p=>1/2<p.val.re))
    (fun _ h=> (mem_filter.mp h).2)
  rw [sum_filter] at hs
  have ht (p:a7):1≤ (1-p.val.re)*Q (log |p.val.im|):=
    region p ((aM (ax p)).1.mpr p.property) (ax p)
  have hf:=sum_le_sum (s:=S) (fun p _=>gF hl p (ht p))
  simp only [sum_add_distrib,←mul_sum] at hf
  linarith only [hf,hq,hi,hs]
theorem result (region:bT) (t:ℝ) (hx: (2:ℝ)^626≤t):
    |(∫u in (0:ℝ)..t,Chebyshev.psi u)-t^2/2| ≤
      6/25*(t/log t)^2:=by
  have ht:0<t:=lt_of_lt_of_le (by positivity) hx
  have hl:430≤log t:=by
    have h:=Real.log_le_log (by positivity) hx
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,Real.log_two_gt_d9]
  obtain ⟨S,hS,he⟩:=fu t hx
  let e:↥S↪a7:={
    toFun:=fun p=> ⟨p.val,(aM (hS p p.property).2).1.mp (hS p p.property).1⟩
    inj':=by
      intro p q h
      exact Subtype.ext (congrArg (fun t:a7=> (t:ℂ)) h)
  }
  have h:=g9 region hl (S.attach.map e)
  rw [sum_map] at h
  rw [show (6/25:ℝ)=0.239+1/1000 by norm_num]
  apply fJ ht (by linarith) he
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [←sum_attach]
  exact le_of_eq (sum_congr rfl fun p _=>by
    rw [(aM (hS p p.property).2).2]
    rfl)
theorem g0 (region:bT):OMA.bf.H1:=by
  intro x hx _
  have b0:1≤x:=le_trans (one_le_pow₀ (by norm_num)) hx
  have h:=fL (d:=1) b0 (gj hx) le_rfl (by norm_num)
    (fun t ht=>by
      rw [one_mul]
      linarith only [(abs_le.mp (result region t (hx.trans ht))).1])
    (fun t ht=>by
      rw [one_mul]
      linarith only [(abs_le.mp (result region t (hx.trans ht))).2])
  simpa only [mul_one] using h
end ah
namespace ah
open Real
open ArithmeticFunction hiding log
noncomputable def aS (σ t:ℝ):=
  let z:ℂ:=⟨σ,t⟩
  (-deriv riemannZeta z/riemannZeta z).re
noncomputable def aT (σ:ℝ) (n:ℕ):=(Λ n:ℝ)*exp (-(log n*σ))
theorem ds (σ t:ℝ) (hs:1<σ):
    HasSum (fun n=>aT σ n*cos (t*log n)) (aS σ t):=by
  let s:ℂ:=⟨σ,t⟩
  have b0:1<s.re:=hs
  have hsum:HasSum (LSeries.term (fun n=> (Λ n:ℂ)) s)
      (-deriv riemannZeta s/riemannZeta s):=by
    rw [←LSeries_vonMangoldt_eq_deriv_riemannZeta_div b0]
    exact (LSeriesSummable_vonMangoldt b0).hasSum
  have h:=Complex.reCLM.hasSum hsum
  refine h.congr_fun ?_
  intro n
  symm
  change (LSeries.term (fun n=> (Λ n:ℂ)) s n).re=_
  rcases eq_or_ne n 0 with rfl|hn
  · simp [aT]
  · rw [LSeries.term_of_ne_zero hn,Complex.cpow_def_of_ne_zero (by exact_mod_cast hn: (n:ℂ)≠0)]
    rw [show Complex.log (n:ℂ)=(log (n:ℝ):ℂ) by
          simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Nat.cast_nonneg n)).symm,
        div_eq_mul_inv,←Complex.exp_neg]
    simp only [aT,Complex.re_ofReal_mul,Complex.exp_re,Complex.neg_re,Complex.neg_im,
      Complex.im_ofReal_mul,cos_neg,s]
    ring_nf
noncomputable def diff (σ b T:ℝ):=aS σ T-0.4465*aS b T
theorem nonnegative {σ b:ℝ} (hs:1<σ) (hb:σ≤b) (T:ℝ):
    0≤11.01814792*diff σ b 0+18.798816*diff σ b T+
      11.5352*diff σ b (2*T)+4.72*diff σ b (3*T)+diff σ b (4*T):=by
  have h (u:ℝ):HasSum (fun n=> (aT σ n-0.4465*aT b n)*cos (u*log n))
      (diff σ b u):=by
    have he:=(ds σ u hs).sub ((ds b u (hs.trans_le hb)).mul_left 0.4465)
    exact he.congr_fun (by intro n;ring)
  have he:=(((((h 0).mul_left 11.01814792).add ((h T).mul_left 18.798816)).add
    ((h (2*T)).mul_left 11.5352)).add ((h (3*T)).mul_left 4.72)).add (h (4*T))
  rw [←he.tsum_eq]
  apply tsum_nonneg
  intro n
  have hn:0≤log (n:ℝ):=by
    rcases eq_or_ne n 0 with rfl|hn
    · simp
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  have hm:0≤ (Λ n:ℝ):=vonMangoldt_nonneg
  have ha:0≤aT σ n-0.4465*aT b n:=by
    apply sub_nonneg.mpr
    apply le_trans (mul_le_of_le_one_left (show 0≤aT b n by unfold aT;positivity) (by norm_num))
    apply mul_le_mul_of_nonneg_left _ hm
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hb hn))
  have h4:cos (4*T*log n)=8*cos (T*log n)^4-8*cos (T*log n)^2+1:=by
    rw [show 4*T*log n=2*(2*(T*log n)) by ring,cos_two_mul,cos_two_mul]
    ring
  simp only [zero_mul,cos_zero,mul_one,h4,show 2*T*log n=2*(T*log n) by ring,
    show 3*T*log n=3*(T*log n) by ring,cos_two_mul,cos_three_mul]
  linarith only [mul_nonneg ha (aO.poly (cos (T*log n)))]
end ah
namespace ah
open Complex ZM a1.a2 a1.a2.al aL Filter Topology
open scoped ComplexConjugate
theorem gk (n:ℕ):conj∘iteratedDeriv n riemannZeta∘conj=
    iteratedDeriv n riemannZeta:=by
  induction n with
  | zero=>
    ext z;simp [riemannZeta_conj]
  | succ n ih=>
    rw [iteratedDeriv_succ,←deriv_conj_conj,ih]
def b5 (p:a7):a7:=⟨conj p.val,by
  have hh:2≤ |(conj p.val).im| :=by simpa using ax p
  apply (aM hh).1.mp
  rw [riemannZeta_conj,(aM (ax p)).1.mpr p.property,map_zero]⟩
theorem g8 (p:a7):mult (b5 p)=mult p:=by
  have ha (z:a7):AnalyticAt ℂ riemannZeta z.val:=by
    have hz:z.val≠1:=by
      intro h
      have he:=ax z
      rw [h] at he
      norm_num at he
    exact analyticOn_riemannZeta z.val hz
  have ht:analyticOrderAt riemannZeta p.val≠ ⊤ :=by
    intro h
    have he:=(aM (ax p)).2
    unfold analyticOrderNatAt at he
    rw [h] at he
    exact cM p.property he.symm
  have hn:=Nat.cast_analyticOrderNatAt ht
  have hm:=(analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (ha p)).mp hn.symm
  have hz (k:ℕ):iteratedDeriv k riemannZeta (b5 p).val=0↔
      iteratedDeriv k riemannZeta p.val=0:=by
    have h:=congrFun (gk k) p.val
    change conj (iteratedDeriv k riemannZeta (b5 p).val)=_ at h
    rw [←h,map_eq_zero]
  have ho:=(analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (ha (b5 p))
    (n:=analyticOrderNatAt riemannZeta p.val)).mpr
    ⟨fun k hk=> (hz k).mpr (hm.1 k hk),fun h=>hm.2 ((hz _).mp h)⟩
  unfold mult
  rw [← (aM (ax p)).2,← (aM (ax (b5 p))).2]
  exact congrArg (fun t:ℕ=> (t:ℝ)) (by
    unfold analyticOrderNatAt at *
    rw [ho,ENat.toNat_natCast])
noncomputable def aP (p:a7):=reflect (b5 p)
theorem bC (p:a7): (aP p).val.re=1-p.val.re:=by
  change (1-conj p.val).re=_
  simp
theorem bS (p:a7): (aP p).val.im=p.val.im:=by
  change (1-conj p.val).im=_
  simp
theorem dh (p:a7):mult (aP p)=mult p:=by
  rw [aP,d5,g8]
noncomputable def mirror:a7≃a7:=
  Function.Involutive.toPerm aP (by
    intro p
    apply Subtype.ext
    apply Complex.ext
    · rw [bC,bC];ring
    · rw [bS,bS])
noncomputable def hc (s t:ℝ):=
  (deriv a6 (⟨s,t⟩:ℂ)/a6 (⟨s,t⟩:ℂ)).re
noncomputable def bj (s t:ℝ) (p:a7):=
  mult p* ((s-p.val.re)/((s-p.val.re)^2+(t-p.val.im)^2)
          +p.val.re/(p.val.re^2+p.val.im^2))
theorem gw (s t:ℝ) (hs:1≤ s):
    HasSum (bj s t) (hc s t+ (2+Real.eulerMascheroniConstant-Real.log (4*Real.pi))/2):=by
  have bt:a6 0≠0:=by rw [b2];norm_num
  have dr:a6 (⟨s,t⟩:ℂ)≠0:=by
    intro h
    have h':=(a1.a2.av h).2
    change s<1 at h'
    exact h'.not_ge hs
  obtain ⟨-,b,H⟩:=c0 br bt c6
  obtain ⟨-,e0⟩:=H 0 bt
  obtain ⟨ss,es⟩:=H (⟨s,t⟩:ℂ) dr
  have hz:∀ρ:a7,(analyticOrderNatAt a6 ρ:ℂ)* (1/ (0- (ρ:ℂ))+1/ρ)=0:=by
    intro ρ;simp
  simp only [hz,tsum_zero,add_zero,eG,b2,div_one] at e0
  have hb:b.re=-((2+Real.eulerMascheroniConstant-Real.log (4*Real.pi))/2):=by
    have c2:completedRiemannZeta₀ 0=completedRiemannZeta₀ 1:=by
      rw [←completedRiemannZeta₀_one_sub];norm_num
    have :=cA
    rw [←e0,c2,neg_re]
    rw [show (2*completedRiemannZeta₀ 1).re=2* (completedRiemannZeta₀ 1).re by
      simp [mul_re]] at this
    linarith
  have b0:=Complex.reCLM.hasSum ss.hasSum
  simp only [Complex.reCLM_apply] at b0
  unfold hc
  rw [es,add_re,hb,neg_add_eq_sub,sub_add_cancel]
  refine b0.congr_fun fun p=> ?_
  simp only [bj,mult,mul_re,natCast_re,natCast_im,zero_mul,sub_zero,add_re,one_div,
    inv_re,normSq_apply,sub_re,sub_im]
  ring
noncomputable def kr (s t:ℝ) (p:a7):=
    mult p*aO.kernel s p.val.re (t-p.val.im)
theorem cf {s:ℝ} (hs:1≤ s) (t:ℝ):HasSum (kr s t) (2*hc s t):=by
  have h:=gw s t hs
  have h':=(mirror.hasSum_iff (f:=bj s t)).mpr h
  have he:=(h.add h').sub mass
  rw [show hc s t+ (2+Real.eulerMascheroniConstant-Real.log (4*Real.pi))/2+
      (hc s t+ (2+Real.eulerMascheroniConstant-Real.log (4*Real.pi))/2)-
       (2+Real.eulerMascheroniConstant-Real.log (4*Real.pi))=2*hc s t by ring] at he
  refine he.congr_fun fun p=> ?_
  change kr s t p=bj s t p+bj s t (aP p)-pair 1 p
  unfold kr bj pair aO.kernel
  rw [dh,bS,bC,show s-(1-p.val.re)=s-1+p.val.re by ring]
  ring
theorem du {r:ℝ} (hr:0<r) (hu:r≤13/120) (t:ℝ):
    let s:=1+r
    let b:=1.619+0.93*r
    0≤hc s t-0.4465*hc b t∧
    ∀p:a7,p.val.im=t→1/2<p.val.re→
      1/(s-p.val.re)≤hc s t-0.4465*hc b t:=by
  classical
  intro s b
  have hs:1≤ s:=by unfold s;linarith
  have hb:1≤b:=by unfold b;linarith
  have h:=(cf hs t).sub ((cf hb t).mul_left 0.4465)
  let f (p:a7):=kr s t p-0.4465*kr b t p
  have hn (p:a7):0≤f p:=by
    obtain ⟨h0,h1⟩:=a1.a2.av p.property
    have hp:=(aO.df hr hu h0.le h1.le).1 (t-p.val.im)
    unfold f kr s b
    linarith only [mul_le_mul_of_nonneg_left hp (ay p)]
  constructor
  · have hh:0≤∑' i,f i:=tsum_nonneg hn
    change HasSum f _ at h
    rw [h.tsum_eq] at hh
    linarith
  intro p hi hp
  have c2:p≠aP p:=by
    intro hh
    have hq:=congrArg (fun q:a7=>q.val.re) hh
    change p.val.re=(aP p).val.re at hq
    rw [bC] at hq
    linarith
  have he:f (aP p)=f p:=by
    unfold f kr aO.kernel
    rw [dh,bS,bC,show s-(1-p.val.re)=s-1+p.val.re by ring,
      show b-(1-p.val.re)=b-1+p.val.re by ring,
      show s-1+(1-p.val.re)=s-p.val.re by ring,show b-1+(1-p.val.re)=b-p.val.re by ring]
    ring
  change HasSum f _ at h
  have b0:=h.summable.sum_le_tsum {p,aP p} (fun i _=>hn i)
  rw [Finset.sum_pair c2,he,h.tsum_eq] at b0
  have hf:1/(s-p.val.re)≤f p:=by
    obtain ⟨h0,h1⟩:=a1.a2.av p.property
    have dP:0<s-p.val.re:=by linarith
    have bt:=(aO.df hr hu h0.le h1.le).2
    have dr:=mul_le_mul_of_nonneg_right (one_le_mult p)
      (show 0≤1/(s-p.val.re) by positivity)
    unfold f kr
    rw [hi,sub_self]
    unfold s b at *
    linarith only [dr,mul_le_mul_of_nonneg_left bt (ay p)]
  linarith only [b0,hf]
end ah
namespace ah
open Real Filter Topology Finset a1.a2.an
noncomputable def au (x y:ℝ):=(log (x^2+y^2))/2
noncomputable def rat (x y:ℝ):=x/(x^2+y^2)
theorem gp {x y:ℝ} (hx:1≤x) (hy:0< |y|):
    let e:=au (x+1) y-au x y-rat x y
    let b:=1/(x+|y|-1)-1/(x+|y|)
    (-3*b≤e∧e≤b):=by
  have dr:0<x:=by linarith
  have hp:0<x+|y|-1:=by linarith
  have hq:0<x+|y| :=by linarith
  have hd:0<x^2+y^2:=by positivity
  have he:0< (x+1)^2+y^2:=by positivity
  have hu:0< ((x+1)^2+y^2)/(x^2+y^2):=by positivity
  have hb:1/(2*(x^2+y^2))≤1/(x+|y|-1)-1/(x+|y|):=by
    field_simp
    linarith only [sq_nonneg (x-|y|),sq_abs y,hq]
  have c2:-3*(1/(2*(x^2+y^2)))≤
      (1-(((x+1)^2+y^2)/(x^2+y^2))⁻¹)/2-rat x y:=by
    unfold rat
    rw [inv_div]
    field_simp
    linarith only [hx,sq_nonneg y]
  have bt:=log_le_sub_one_of_pos hu
  have b0:=one_sub_inv_le_log_of_pos hu
  rw [Real.log_div he.ne' hd.ne'] at bt b0
  have heq: (((x+1)^2+y^2)/(x^2+y^2)-1)/2-rat x y=1/(2*(x^2+y^2)):=by
    unfold rat
    field_simp
    ring
  dsimp only [au]
  constructor <;>linarith only [hb,c2,heq,bt,b0]
theorem db {x y:ℝ} (hx:1≤x) (hy:0< |y|) (n:ℕ):
    let e:=au (x+n) y-au x y-∑k∈range n,rat (x+k) y
    (-3/|y| ≤e∧e≤1/|y|):=by
  have step (k:ℕ):=gp (show 1≤x+k by exact hx.trans (le_add_of_nonneg_right
    (Nat.cast_nonneg k))) hy
  let a (k:ℕ):=1/(x+k+|y|-1)
  let f (k:ℕ):=au (x+k) y
  have ha (k:ℕ):a (k+1)=1/(x+k+|y|):=by
    unfold a
    push_cast
    ring
  have hf (k:ℕ):f (k+1)=au (x+k+1) y:=by
    unfold f
    push_cast
    rw [add_assoc]
  have h0:a 0-a n≤1/|y| :=by
    have h:a 0≤1/|y| :=by
      unfold a
      apply one_div_le_one_div_of_le hy
      norm_num
      linarith
    have h':0≤a n:=one_div_nonneg.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    linarith
  have bt:-3*∑k∈range n,(a k-a (k+1))≤
      (∑k∈range n,(f (k+1)-f k))-∑k∈range n,rat (x+k) y:=by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_le_sum
    intro k _
    rw [ha,hf]
    exact (step k).1
  have b0: (∑k∈range n,(f (k+1)-f k))-∑k∈range n,rat (x+k) y≤
      ∑k∈range n,(a k-a (k+1)):=by
    rw [←sum_sub_distrib]
    apply sum_le_sum
    intro k _
    rw [ha,hf]
    exact (step k).2
  rw [sum_range_sub,sum_range_sub'] at bt b0
  simp only [f,Nat.cast_zero,add_zero] at bt b0
  dsimp
  simp only [div_eq_mul_inv,one_mul] at h0⊢
  constructor <;>linarith only [h0,bt,b0]
end ah
namespace ah
open Real Filter Topology Finset a1.a2.an
theorem gf (x y:ℝ) (hx:1≤x):
    Tendsto (fun n:ℕ=>au (x+n) y-log n) atTop (𝓝 0):=by
  have h1:=(tendsto_const_div_atTop_nhds_zero_nat x).add_const 1
  have h2:=tendsto_const_div_atTop_nhds_zero_nat y
  have h3:=(h1.pow 2).add (h2.pow 2)
  norm_num at h3
  have h:=(h3.log (by norm_num)).div_const 2
  rw [Real.log_one,zero_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have b0:0< (n:ℝ):=by positivity
  change log ((x/n+1)^2+(y/n)^2)/2=_
  rw [show (x/n+1)^2+(y/n)^2=((x+n)^2+y^2)/(n:ℝ)^2 by field_simp]
  unfold au
  have bt:0<x:=by linarith
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow]
  push_cast
  ring
theorem expansion {w:ℂ} (hw:1≤w.re):
    Tendsto (fun n:ℕ=>log n-∑k∈range n,rat (w.re+k) w.im)
      atTop (𝓝 (Complex.digamma w).re):=by
  have hh:=Complex.reCLM.hasSum (cU (w:=w) (by linarith))
  rw [Complex.digamma_one] at hh
  simp only [Complex.reCLM_apply,Complex.sub_re,Complex.neg_re,Complex.ofReal_re] at hh
  have he:HasSum (fun k:ℕ=>1/ ((k:ℝ)+1)-rat (w.re+k) w.im)
      ((Complex.digamma w).re- -Real.eulerMascheroniConstant):=by
    refine hh.congr_fun fun k=> ?_
    rw [show (k:ℂ)+1=(((k:ℝ)+1:ℝ):ℂ) by push_cast;rfl,
      ←Complex.ofReal_one,←Complex.ofReal_div,Complex.ofReal_re]
    simp only [rat,one_div,Complex.ofReal_one,Complex.inv_re,Complex.normSq_apply,
      Complex.add_re,Complex.add_im,Complex.natCast_re,Complex.natCast_im,zero_add]
    ring
  have ha:∀n,∑k∈range n,1/((k:ℝ)+1)=(harmonic n:ℝ):=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih=>rw [sum_range_succ,ih,harmonic_succ];push_cast;ring
  have ht:=he.tendsto_sum_nat.sub tendsto_harmonic_sub_log
  simp only [sum_sub_distrib,ha] at ht
  rw [show (Complex.digamma w).re- -Real.eulerMascheroniConstant-
      Real.eulerMascheroniConstant=(Complex.digamma w).re by ring] at ht
  exact ht.congr (fun n=>by ring)
theorem fD {w:ℂ} (hw:1≤w.re) (hy:0< |w.im|):
    -3/|w.im| ≤ (Complex.digamma w).re-au w.re w.im∧
    (Complex.digamma w).re-au w.re w.im≤1/|w.im| :=by
  have h:=((gf w.re w.im hw).add (expansion hw)).sub_const (au w.re w.im)
  rw [zero_add] at h
  constructor
  · apply ge_of_tendsto h
    exact Eventually.of_forall fun n=>by linarith only [(db hw hy n).1]
  · apply le_of_tendsto h
    exact Eventually.of_forall fun n=>by linarith only [(db hw hy n).2]
end ah
namespace ah
open ZM a1.a2 a1.a2.al aL Real Finset
noncomputable def dg (s t:ℝ):=
  (Complex.digamma (⟨s/2+1,t/2⟩:ℂ)).re
theorem decomp {s:ℝ} (hs:1<s) (t:ℝ):
    aS s t=(s-1)/((s-1)^2+t^2)+dg s t/2-log π/2-hc s t:=by
  let z:ℂ:=⟨s,t⟩
  have hz:1<z.re:=hs
  have hw:∀m:ℕ,z/2≠-(m:ℂ):=by
    intro m h
    have he:=congrArg Complex.re h
    simp at he
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have heq: (⟨s/2+1,t/2⟩:ℂ)=z/2+1:=by
    apply Complex.ext <;>simp [z]
  have h:-deriv riemannZeta z/riemannZeta z=
      1/(z-1)+Complex.digamma (z/2+1)/2- (log π:ℂ)/2-deriv a6 z/a6 z:=by
    rw [neg_div,c1 hz,cS,Complex.digamma_apply_add_one _ hw,inv_div]
    ring
  unfold dg aS hc
  rw [heq]
  have hh:=congrArg Complex.re h
  simp only [Complex.sub_re,Complex.add_re,one_div,Complex.inv_re,
    Complex.normSq_apply,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero,
    Complex.div_ofNat_re,Complex.ofReal_re] at hh
  change (-deriv riemannZeta z/riemannZeta z).re=_
  rw [hh]
  simp only [z,pow_two]
theorem dc {s:ℝ} (hs:1<s):
    0≤hc s 0∧hc s 0≤ s/19:=by
  have h:=cf hs.le 0
  have hq:=bR.2
  have bt (p:a7):0≤kr s 0 p:=by
    obtain ⟨h0,h1⟩:=a1.a2.av p.property
    have hp:=ay p
    have ha:0<s-p.val.re:=by linarith
    have hb:0<s-1+p.val.re:=by linarith
    unfold kr aO.kernel
    positivity
  have b0 (p:a7):kr s 0 p≤2*s*(mult p/p.val.im^2):=by
    obtain ⟨h0,h1⟩:=a1.a2.av p.property
    have hh:=bA p
    have ha:0<s-p.val.re:=by linarith
    have hb:0<s-1+p.val.re:=by linarith
    have hi {a:ℝ} (ha:0<a) (hb:a≤ s):
        a/(a^2+(0-p.val.im)^2)≤ s/p.val.im^2:=by
      rw [zero_sub,neg_sq]
      exact div_le_div₀ (by linarith) hb (by linarith) (le_add_of_nonneg_left (sq_nonneg _))
    unfold kr aO.kernel
    apply le_trans (mul_le_mul_of_nonneg_left
      (add_le_add (hi ha (by linarith)) (hi hb (by linarith))) (ay p))
    exact le_of_eq (by ring)
  have hl:0≤∑' p,kr s 0 p:=tsum_nonneg bt
  have hu:=h.summable.tsum_le_tsum b0 (hq.1.mul_left (2*s))
  rw [h.tsum_eq] at hl hu
  rw [tsum_mul_left] at hu
  constructor <;>linarith only [hl,hu,mul_le_mul_of_nonneg_left hq.2 (by linarith :0≤ s)]
end ah
namespace ah
open Real a1.a2.an a1.a2.al Finset
noncomputable def aD (x:ℝ):=∑k∈range 15,1/(x+k)
theorem di {a b:ℝ} (ha:0<a) (hb:a≤b):aD b≤aD a:=by
  apply sum_le_sum
  intro k _
  exact one_div_le_one_div_of_le (by positivity) (by linarith)
theorem dn {s:ℝ} (hs:1<s):
    let x:=s/2+1
    log (x+14)-aD x≤dg s 0∧dg s 0≤log (x+15)-aD x:=by
  intro x
  have hx:0<x:=by unfold x;linarith
  have hn:∀m:ℕ,(x:ℂ)≠-(m:ℂ):=by
    intro m he
    have h:=congrArg Complex.re he
    simp at h
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hd:dg s 0+aD x=rD (x+15):=by
    have h:=Complex.c9 hn 15
    have he: (x:ℂ)+ (↑(15:ℕ):ℂ)=((x+15:ℝ):ℂ):=by push_cast;rfl
    rw [he,c4 (by positivity)] at h
    have ha: (⟨s/2+1,(0:ℝ)/2⟩:ℂ)=(x:ℂ):=by apply Complex.ext <;>simp [x]
    have hh (k:ℕ): ((x:ℂ)+k)⁻¹=((1/(x+k):ℝ):ℂ):=by push_cast;rw [one_div]
    simp only [hh,←Complex.ofReal_sum] at h
    unfold dg aD
    rw [ha]
    simpa only [Complex.add_re,Complex.ofReal_re] using (congrArg Complex.re h.symm)
  have he:=bs (show 1<x+15 by linarith)
  rw [show x+15-1=x+14 by ring] at he
  constructor <;>linarith only [hd,he.1,he.2]
theorem dt:2.772≤log 16∧log 16≤2.773:=by
  rw [show (16:ℝ)=2^4 by norm_num,log_pow]
  norm_num only [Nat.cast_ofNat]
  constructor <;>linarith only [log_two_lt_d9,log_two_gt_d9]
theorem g4 {s:ℝ} (hs:1<s) (hu:s≤1.11):dg s 0≤0.12:=by
  have hb:=di (show 0<s/2+1 by linarith) (show s/2+1≤1.555 by linarith)
  have hh:=bK (show 0<s/2+1+15 by linarith) (show (0:ℝ)<16 by norm_num)
  have he:2.773+0.555/16-aD 1.555≤0.12:=by norm_num [aD,sum_range_succ]
  linarith only [(dn hs).2,hb,hh,dt.2,he,hu]
theorem g3 {b:ℝ} (hb:1.619≤b):0.25≤dg b 0:=by
  have h:=di (show (0:ℝ)<1.8 by norm_num) (show 1.8≤b/2+1 by linarith)
  have hl:=Real.log_le_log (show (0:ℝ)<15.8 by norm_num)
    (show 15.8≤b/2+1+14 by linarith)
  have hh:=bK (show (0:ℝ)<16 by norm_num) (show (0:ℝ)<15.8 by norm_num)
  have he:0.25≤2.772- (16/15.8-1)-aD 1.8:=by norm_num [aD,sum_range_succ]
  linarith only [(dn (show 1<b by linarith)).1,h,hl,hh,dt.1,he]
theorem g7 {r:ℝ} (hr:0<r) (hu:r≤13/120):
    diff (1+r) (1.619+0.93*r) 0≤1/r-0.88:=by
  let s:=1+r
  let b:=1.619+0.93*r
  have hs:1<s:=by unfold s;linarith
  have hb:1<b:=by unfold b;linarith
  have b0:b≤1.72:=by unfold b;linarith
  have h (x:ℝ) (hx:1<x):
      aS x 0=1/(x-1)+dg x 0/2-log π/2-hc x 0:=by
    rw [decomp hx,show (x-1)/((x-1)^2+(0:ℝ)^2)=1/(x-1) by
      have hp:0<x-1:=by linarith
      rw [sq (0:ℝ),zero_mul,add_zero];field_simp]
  have hn:=one_div_le_one_div_of_le (show 0<b-1 by linarith)
    (show b-1≤0.72 by linarith)
  change aS s 0-0.4465*aS b 0≤_
  rw [h s hs,h b hb,show s-1=r by unfold s;ring]
  linarith only [hn,b0,(dc hs).1,(dc hb).2,cW,
    g3 (show 1.619≤b by unfold b;linarith),
    g4 hs (by unfold s;linarith)]
end ah
namespace ah
open ZM a1.a2 a1.a2.al aL Real
theorem gr {s t:ℝ} (hs:1<s) (ht:0<t):
    log t-log 2≤au (s/2+1) (t/2)∧
    au (s/2+1) (t/2)≤log t-log 2+ (s+2)^2/(2*t^2):=by
  have ha:0< (t/2)^2:=by positivity
  have hb:0< (s/2+1)^2+(t/2)^2:=by positivity
  have he:log ((t/2)^2)=2*(log t-log 2):=by
    rw [log_pow,log_div ht.ne' (by norm_num)]
    norm_num
  have h:=an.bK hb ha
  have hq: ((s/2+1)^2+(t/2)^2)/(t/2)^2-1=2*((s+2)^2/(2*t^2)):=by
    field_simp
    ring
  unfold au
  constructor
  · linarith only [he,log_le_log ha (le_add_of_nonneg_left (sq_nonneg (s/2+1)))]
  · linarith only [he,h,hq]
theorem d3 {s t:ℝ} (hs:1<s) (ht:0<t):
    let l:=log t-log 2
    let a:=aS s t+hc s t+log π/2
    l/2-3/t≤a∧
      a≤l/2+1/t+((s-1)+(s+2)^2/4)/t^2:=by
  have hh:=fD (w:=⟨s/2+1,t/2⟩) (by change 1≤ s/2+1;linarith)
    (by change 0< |t/2|;rw [abs_of_pos (by positivity)];positivity)
  change -3/|t/2| ≤dg s t-au (s/2+1) (t/2)∧
    dg s t-au (s/2+1) (t/2)≤1/|t/2| at hh
  rw [abs_of_pos (by positivity :0<t/2)] at hh
  have hp:0<s-1:=by linarith
  have c2:0≤ (s-1)/((s-1)^2+t^2):=by positivity
  have bt: (s-1)/((s-1)^2+t^2)≤ (s-1)/t^2:=
    div_le_div₀ hp.le le_rfl (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
  have b0:=gr hs ht
  rw [decomp hs]
  dsimp only
  have h1:=hh.1
  have h2:=hh.2
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul] at h1 h2 b0 c2 bt⊢
  constructor <;>linarith only [h1,h2,b0.1,b0.2,c2,bt]
theorem dd {r t:ℝ} (hr:0<r) (hu:r≤13/120) (ht:4≤t):
    let s:=1+r
    let b:=1.619+0.93*r
    diff s b t+ (hc s t-0.4465*hc b t)≤aQ t:=by
  intro s b
  have hs:1<s:=by unfold s;linarith
  have hb:1<b:=by unfold b;linarith
  have b0:0<t:=by linarith
  have ha:s≤1.11:=by unfold s;linarith
  have he: ((s-1)+(s+2)^2/4)/t^2≤0.65/t:=by
    field_simp
    linarith only [ha,ht,pow_le_pow_left₀ (show 0≤ s+2 by linarith)
      (show s+2≤3.11 by linarith) 2]
  have h1:=(d3 hs b0).2
  have h2:=(d3 hb b0).1
  have hp:0<1/t:=by positivity
  unfold aQ diff
  simp only [div_eq_mul_inv,one_mul] at h1 h2 he hp⊢
  linarith only [h1,h2,he,hp,log_two_gt_d9,cW]
end ah
namespace ah
open ZM a1.a2 a1.a2.al aL Real
theorem strip:bT:=by
  intro z hz hy
  let p:a7:=⟨z,(aM hy).1.mp hz⟩
  let T:= |z.im|
  have ht:4≤T:=by
    have he:19<z.im^2:=bA p
    unfold T
    nlinarith [sq_abs z.im,abs_nonneg z.im]
  have hq:30≤Q (log T):=le_max_left _ _
  have bt:0<Q (log T):=by linarith
  have dr:z.re<1:=(a1.a2.av p.property).2
  change 1≤ (1-z.re)*Q (log T)
  by_cases hl:1/2<z.re
  swap
  · nlinarith
  obtain ⟨a,hi,he⟩:∃a:a7,a.val.im=T∧a.val.re=z.re:=by
    rcases le_total 0 z.im with h|h
    · exact ⟨p,(abs_of_nonneg h).symm,rfl⟩
    · exact ⟨b5 p,(abs_of_nonpos h).symm,rfl⟩
  let r:=3.25/Q (log T)
  let s:=1+r
  let b:=1.619+0.93*r
  have hr:0<r:=by unfold r;positivity
  have hu:r≤13/120:=(div_le_iff₀ bt).mpr (by linarith)
  have hb:s≤b:=by unfold s b;linarith
  have hs:1<s:=by unfold s;linarith
  have hk (u:ℝ) (c2:4≤u):diff s b u≤aQ u:=by
    have hm:diff s b u+ (hc s u-0.4465*hc b u)≤aQ u:=dd hr hu c2
    exact le_trans (le_add_of_nonneg_right (du hr hu u).1) hm
  have hm:diff s b T≤aQ T-1/(s-z.re):=by
    have b0:=(du hr hu T).2 a hi (by rw [he];exact hl)
    rw [he] at b0
    exact le_sub_iff_add_le.mpr
      (le_trans (add_le_add le_rfl b0) (dd hr hu ht))
  exact fm ht dr (g7 hr hu) hm (hk (2*T) (by linarith))
    (hk (3*T) (by linarith)) (hk (4*T) (by linarith)) (nonnegative hs hb T)
theorem fF:OMA.bf.H1:=g0 strip
end ah
theorem gz:OMA.bf.H1:=ah.fF
end
section
namespace d2
open OMA.S_oeis_a182749
open OMA.ca (bL)
private def bw (q a:ℕ):ℕ→ℕ→ℕ
  | 0,_=>1%q
  | fuel+1,n=>
    let b:=bw q a fuel (n/2)
    if n%2=0 then b^2%q else (b^2*a)%q
private theorem fE (q a fuel n:ℕ) (hn:n<2^fuel):
    bw q a fuel n=a^n%q:=by
  induction fuel generalizing n with
  | zero=>
    have :n=0:=by simpa using hn
    simp [bw,this]
  | succ fuel ih=>
    have b0:n/2<2^fuel:=
      (Nat.div_lt_iff_lt_mul (by decide :0<2)).mpr (by simpa [pow_succ] using hn)
    rw [bw,ih _ b0]
    split
    · rename_i h
      have he:n=(n/2)*2:=by omega
      rw [←Nat.pow_mod,←pow_mul,←he]
    · rename_i h
      have he:n=(n/2)*2+1:=by omega
      calc
        _=((a^ (n/2)%q)^2%q* (a%q))%q:=Nat.mul_mod _ _ _
        _=((a^ (n/2))^2%q* (a%q))%q:=by rw [←Nat.pow_mod]
        _=((a^ (n/2))^2*a)%q:=(Nat.mul_mod _ _ _).symm
        _=_:=by rw [←pow_mul,←pow_succ,←he]
private def cr (q a n:ℕ):ℕ:=bw q a (n.log2+1) n
private theorem d8 (q a n:ℕ):cr q a n=a^n%q:=by
  apply fE
  by_cases hn:n=0
  · subst n
    decide
  · exact (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
private def power (a n:ℕ):ℕ:=cr 0 a n
private theorem bQ (a n:ℕ):power a n=a^n:=by
  simp [power,d8]
private theorem fG {k s a:ℕ} (hk:0<k) (hbound:k<2^ (s+1))
    (e4:a^ (k*2^s)% (k*2^ (s+1)+1)=k*2^ (s+1)+1-1):
    (k*2^ (s+1)+1).Prime:=by
  let n:=k*2^ (s+1)+1
  change n.Prime
  change _%n=n-1 at e4
  have hn:1<n:=by
    have :0<k*2^ (s+1):=by positivity
    dsimp [n]
    omega
  by_contra e5
  let r:=n.minFac
  have c2:r.Prime:=Nat.minFac_prime (by omega :n≠1)
  have bt:r∣n:=Nat.minFac_dvd n
  have hr:2<r:=by
    have :=c2.two_le
    by_contra! h
    have he:r=2:=by omega
    rw [he] at bt
    have h6:n=(k*2^s)*2+1:=by
      dsimp [n]
      rw [pow_succ,Nat.mul_assoc]
    omega
  let :Fact r.Prime:=⟨c2⟩
  let :Fact (2<r):=⟨hr⟩
  let u:=(a:ZMod r)^k
  have hcast: ((a^ (k*2^s):ℕ):ZMod r)=((n-1:ℕ):ZMod r):=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [←e4,Nat.mod_mod_of_dvd _ bt])
  have e6: ((n-1:ℕ):ZMod r)=-1:=by
    apply eq_neg_of_add_eq_zero_left
    rw [← (Nat.cast_one: ((1:ℕ):ZMod r)=1),←Nat.cast_add,
      Nat.sub_add_cancel (by omega :1≤n)]
    exact (ZMod.natCast_eq_zero_iff n r).mpr bt
  have dP:u^ (2^s)=-1:=by
    simpa only [u,←pow_mul,Nat.cast_pow] using hcast.trans e6
  have b0:u^ (2^ (s+1))=1:=by
    rw [pow_succ 2 s,pow_mul,dP]
    simp
  have h4:u^ (2^s)≠1:=dP.symm▸ZMod.neg_one_ne_one
  have hu:u≠0:=by
    intro he
    rw [he,zero_pow (by positivity : (2:ℕ)^ (s+1)≠0)] at b0
    exact zero_ne_one b0
  obtain ⟨i,hi,dr⟩:=
    (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one b0)
  have h0:i=s+1:=by
    by_contra h
    apply h4
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [dr]
    exact Nat.pow_dvd_pow _ (by omega)
  have e3:=ZMod.orderOf_dvd_card_sub_one hu
  rw [dr,h0] at e3
  have hle:2^ (s+1)≤r-1:=Nat.le_of_dvd (by omega) e3
  have es:2^ (s+1)+1≤r:=by omega
  have h5:=Nat.minFac_sq_le_self (by omega :0<n) e5
  have h3:n< (2^ (s+1)+1)^2:=by
    have er:0< (2:ℕ)^ (s+1):=by positivity
    have hmul:=Nat.mul_lt_mul_of_pos_right hbound er
    dsimp only [n]
    nlinarith
  exact (not_lt_of_ge ((Nat.pow_le_pow_left es 2).trans h5)) h3
private def base (factors:List (ℕ×ℕ)):ℕ:=
  (factors.map fun r=>power r.1 r.2).prod
private def bO (factors:List (ℕ×ℕ)):ℕ:=
  (factors.map fun r=>r.2+1).prod
private def bP:List (ℕ×ℕ)→Bool
  | []=>true
  | (r,e)::tail=>
    decide (r.Prime∧ (power r e).Coprime (base tail))&&bP tail
private theorem ga {factors:List (ℕ×ℕ)} (h:bP factors=true):
    (base factors).divisors.card=bO factors:=by
  induction factors with
  | nil=>simp [base,bO]
  | cons head tail ih=>
    obtain ⟨r,e⟩:=head
    simp only [bP,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hp,bt⟩,b0⟩:=h
    change (power r e*base tail).divisors.card=(e+1)*bO tail
    rw [bt.card_divisors_mul,ih b0,bQ,←ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_zero_apply_prime_pow hp]
private structure b7 where
  p:ℕ
  m:ℕ
  factors:List (ℕ×ℕ)
  coefficient:ℕ
  shift:ℕ
  witness:ℕ
private def bx (row:b7):Bool:=
  let n:=row.p*row.m
  let b:=base row.factors
  let q:=row.coefficient*power 2 (row.shift+1)+1
  let W:=b*power q (row.p-1)
  bP row.factors&&
    decide (0<row.p∧n∣b∧bO row.factors=row.m∧b.Coprime q∧
      0<row.coefficient∧row.coefficient<power 2 (row.shift+1)∧
      cr q row.witness (row.coefficient*power 2 row.shift)=q-1∧
      power 10 (n-1)≤W∧W<power 10 n)
private theorem fp {row:b7} (h:bx row=true):
    ∃W,Candidate (row.p*row.m) W:=by
  simp only [bx,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hf,hp,hd,hc,bt,hk,hbound,b0,dr,c2⟩:=h
  have hq: (row.coefficient*power 2 (row.shift+1)+1).Prime:=by
    simp only [bQ,d8] at hbound b0⊢
    exact fG hk hbound b0
  exact ⟨_,bL hp rfl hd ((ga hf).trans hc) hq bt
    (by simpa only [bQ] using dr) (by simpa only [bQ] using c2)⟩
private def a5 (p b0 shift witness:ℕ):b7:=
  ⟨p,p,[(p,p-1)],b0,shift,witness⟩
private def diagonal:List b7:=[
  a5 5 61 11 3,
  a5 7 455 14 3,
  a5 11 43421 20 3,
  a5 13 57339 26 5,
  a5 17 107025 38 7,
  a5 19 74809 45 3,
  a5 23 75441 58 11,
  a5 29 114159 77 5,
  a5 31 83481 84 5,
  a5 37 66935 104 3,
  a5 41 73513 117 3,
  a5 43 109473 123 11,
  a5 47 122615 136 3,
  a5 53 103391 156 3,
  a5 59 88545 176 7,
  a5 61 66901 183 3,
  a5 67 116159 202 3,
  a5 71 67689 216 7,
  a5 73 101625 222 7,
  a5 79 89751 242 7,
  a5 83 104181 255 5,
  a5 89 92641 275 3,
  a5 97 126979 301 3,
  a5 101 74493 315 7,
  a5 103 113719 321 3,
  a5 107 67615 335 3,
  a5 109 102463 341 3,
  a5 113 121137 354 5,
  a5 127 76297 401 3,
  a5 131 90329 414 3,
  a5 137 82371 434 7,
  a5 139 126815 440 3,
  a5 149 68885 474 3,
  a5 151 107403 480 5,
  a5 157 97491 500 5,
  a5 163 89601 520 5,
  a5 167 106797 533 7,
  a5 173 98083 553 3,
  a5 179 90805 573 3,
  a5 181 139713 579 13,
  a5 191 77433 613 5,
  a5 193 119661 619 5,
  a5 197 71397 633 13,
  a5 199 110415 639 13,
  a5 211 94497 679 5,
  a5 223 162647 718 3,
  a5 227 97643 732 3,
  a5 229 75697 739 3,
  a5 233 90891 752 5,
  a5 239 84249 772 7,
  a5 241 131099 778 3,
  a5 251 73295 812 3,
  a5 257 136575 831 11,
  a5 263 126807 851 5,
  a5 269 118101 871 5,
  a5 271 183169 877 3,
  a5 277 171655 897 3,
  a5 281 102811 911 3,
  a5 283 79821 918 23,
  a5 293 90283 951 3,
  a5 307 244281 996 5,
  a5 311 293289 1009 5,
  a5 313 114489 1017 5,
  a5 317 68773 1031 3,
  a5 331 187301 1076 3,
  a5 337 87397 1097 3,
  a5 347 98877 1130 5,
  a5 349 77103 1137 5,
  a5 353 185439 1149 5,
  a5 359 173713 1169 3,
  a5 367 126929 1196 3,
  a5 373 238275 1215 7,
  a5 379 223291 1235 3,
  a5 383 134805 1249 13,
  a5 389 126627 1269 11
]
private def d7:List b7:=[
  ⟨5,25,[(5,24)],67799,72,3⟩,
  ⟨5,35,[(5,6),(7,4)],38001,122,7⟩,
  ⟨5,49,[(5,6),(7,6)],63329,178,3⟩,
  ⟨5,55,[(5,10),(11,4)],40149,202,5⟩,
  ⟨5,65,[(5,12),(13,4)],43731,242,7⟩,
  ⟨5,85,[(5,16),(17,4)],55377,322,5⟩,
  ⟨5,95,[(5,18),(19,4)],63477,362,5⟩,
  ⟨5,115,[(5,22),(23,4)],43527,443,5⟩,
  ⟨5,121,[(5,10),(11,10)],73605,470,13⟩,
  ⟨5,125,[(5,124)],39105,430,7⟩,
  ⟨5,145,[(5,28),(29,4)],73417,563,3⟩,
  ⟨5,155,[(5,30),(31,4)],44285,604,3⟩,
  ⟨5,169,[(5,12),(13,12)],59775,666,7⟩,
  ⟨5,175,[(5,34),(7,4)],40501,687,3⟩,
  ⟨5,185,[(5,36),(37,4)],39735,725,11⟩,
  ⟨5,205,[(5,40),(41,4)],59737,805,3⟩,
  ⟨5,215,[(5,42),(43,4)],72963,845,5⟩,
  ⟨5,235,[(5,46),(47,4)],54885,926,7⟩,
  ⟨5,245,[(5,6),(7,34)],73571,972,3⟩,
  ⟨5,265,[(5,52),(53,4)],51343,1047,3⟩,
  ⟨5,275,[(5,54),(11,4)],40767,1090,5⟩,
  ⟨5,289,[(5,16),(17,16)],49213,1157,3⟩,
  ⟨5,295,[(5,58),(59,4)],48989,1168,3⟩,
  ⟨5,305,[(5,60),(61,4)],61611,1208,5⟩,
  ⟨5,325,[(5,64),(13,4)],59361,1291,5⟩,
  ⟨5,335,[(5,66),(67,4)],59787,1329,17⟩,
  ⟨5,343,[(5,6),(7,48)],39789,1370,5⟩,
  ⟨5,355,[(5,70),(71,4)],46487,1410,3⟩,
  ⟨5,361,[(5,18),(19,18)],52431,1452,5⟩,
  ⟨5,365,[(5,72),(73,4)],58857,1450,5⟩,
  ⟨5,385,[(5,10),(7,6),(11,4)],43083,1568,5⟩,
  ⟨5,395,[(5,78),(79,4)],58353,1571,19⟩,
  ⟨7,49,[(7,48)],61101,150,17⟩,
  ⟨7,77,[(7,10),(11,6)],54339,273,5⟩,
  ⟨7,91,[(7,12),(13,6)],57557,326,3⟩,
  ⟨7,119,[(7,16),(17,6)],68861,432,3⟩,
  ⟨7,121,[(7,10),(11,10)],63463,441,3⟩,
  ⟨7,133,[(7,18),(19,6)],77575,485,3⟩,
  ⟨7,161,[(7,22),(23,6)],50133,592,5⟩,
  ⟨7,169,[(7,12),(13,12)],87441,624,5⟩,
  ⟨7,203,[(7,28),(29,6)],77011,751,3⟩,
  ⟨7,217,[(7,30),(31,6)],46207,805,3⟩,
  ⟨7,259,[(7,36),(37,6)],73919,964,3⟩,
  ⟨7,287,[(7,40),(41,6)],52981,1071,3⟩,
  ⟨7,289,[(7,16),(17,16)],70823,1084,3⟩,
  ⟨7,301,[(7,42),(43,6)],62763,1124,5⟩,
  ⟨7,329,[(7,46),(47,6)],88935,1230,17⟩,
  ⟨7,343,[(7,342)],55941,1152,5⟩,
  ⟨7,361,[(7,18),(19,18)],85605,1360,11⟩,
  ⟨7,371,[(7,52),(53,6)],78161,1390,3⟩,
  ⟨11,121,[(11,120)],81117,383,5⟩,
  ⟨11,143,[(11,12),(13,10)],83917,497,3⟩,
  ⟨11,169,[(11,12),(13,12)],101317,591,3⟩,
  ⟨11,187,[(11,16),(17,10)],84555,656,7⟩,
  ⟨11,209,[(11,18),(19,10)],61491,736,5⟩,
  ⟨11,253,[(11,22),(23,10)],67143,895,17⟩,
  ⟨11,289,[(11,16),(17,16)],102285,1026,7⟩,
  ⟨11,319,[(11,28),(29,10)],57005,1134,3⟩,
  ⟨11,341,[(11,30),(31,10)],86269,1213,3⟩,
  ⟨11,361,[(11,18),(19,18)],62919,1288,7⟩,
  ⟨13,169,[(13,168)],70791,539,5⟩,
  ⟨13,221,[(13,16),(17,12)],67497,769,7⟩,
  ⟨13,247,[(13,18),(19,12)],57879,862,5⟩,
  ⟨13,289,[(13,16),(17,16)],86405,1012,3⟩,
  ⟨13,299,[(13,22),(23,12)],91377,1047,5⟩,
  ⟨13,361,[(13,18),(19,18)],63531,1270,11⟩,
  ⟨13,377,[(13,28),(29,12)],63971,1326,3⟩,
  ⟨17,289,[(17,288)],79539,929,5⟩,
  ⟨17,323,[(17,18),(19,16)],65447,1114,3⟩,
  ⟨17,361,[(17,18),(19,18)],98557,1247,3⟩,
  ⟨17,391,[(17,22),(23,16)],106755,1352,7⟩,
  ⟨19,361,[(19,360)],108271,1163,3⟩
]
private def dv:List b7:=diagonal++d7
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem fA:diagonal.all bx=true:=by rfl
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem fo:d7.all bx=true:=by rfl
private theorem fT {row:b7} (h:row∈dv):bx row=true:=by
  rcases List.mem_append.mp h with h | h
  · exact List.all_eq_true.mp fA row h
  · exact List.all_eq_true.mp fo row h
private def covered (p m:ℕ):Bool:=
  dv.any fun row=>decide (row.p=p∧row.m=m)
private theorem fq {p m:ℕ} (h:covered p m=true):
    ∃W,Candidate (p*m) W:=by
  obtain ⟨row,bt,b0⟩:=List.any_eq_true.mp h
  obtain ⟨hp,hm⟩:=of_decide_eq_true b0
  simpa only [hp,hm] using fp (fT bt)
private def admissible (p m:ℕ):Bool:=
  decide (5≤p∧p≤ m∧p.Prime)&&
    ((List.range p).all (fun d=>decide (2≤d→¬d∣m))&&
      (decide (p∣m) || (List.range 20).any (fun r=>decide (2≤r∧r*r∣m))))
private theorem fa {p m:ℕ} (hp:p.Prime) (dP:5≤p)
    (e3:p≤ m) (hm:m<396) (bt:p≤ m.minFac)
    (b0:p∣m∨¬Squarefree m):admissible p m=true:=by
  simp only [admissible,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,List.any_eq_true,
    decide_eq_true_eq]
  refine ⟨⟨dP,e3,hp⟩, ?_, ?_⟩
  · intro d hd dr hdiv
    exact (not_lt_of_ge (bt.trans (Nat.minFac_le_of_dvd dr hdiv))) (List.mem_range.mp hd)
  · rcases b0 with hd | hs
    · exact Or.inl hd
    · right
      rw [Nat.squarefree_iff_prime_squarefree] at hs
      push Not at hs
      obtain ⟨r,hr,hdiv⟩:=hs
      have c2:r<20:=by
        by_contra! h
        have hle:r*r≤ m:=Nat.le_of_dvd (by omega) hdiv
        have e4:400≤r*r:=Nat.mul_le_mul h h
        omega
      exact ⟨r,List.mem_range.mpr c2,hr.two_le,hdiv⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem ft:
    ((List.range 396).all fun p=> !decide (5≤p∧p.Prime) || covered p p)=true:=by
  rfl
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem fH:
    ((List.range 20).all fun p=>
      (List.range 396).all fun m=> !admissible p m || covered p m)=true:=by
  rfl
private theorem fx {p m:ℕ} (hp:p.Prime) (dr:5≤p) (e6:p≤ m)
    (hm:m<396) (e3:∀q∈ (p*m).primeFactors,p≤q)
    (e5:¬Squarefree (p*m)):∃W,Candidate (p*m) W:=by
  apply fq
  by_cases he:p=m
  · subst m
    have hc:=List.all_eq_true.mp ft p (List.mem_range.mpr hm)
    simpa [dr,hp] using hc
  have c2:p≤ m.minFac:=
    e3 _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),
      dvd_mul_of_dvd_right (Nat.minFac_dvd m) p,Nat.mul_ne_zero hp.ne_zero (by omega)⟩)
  have b0:p∣m∨¬Squarefree m:=by
    by_cases hd:p∣m
    · exact Or.inl hd
    · exact Or.inr fun hs=>
        e5 ((Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hd)).mpr ⟨hp.prime.squarefree,hs⟩)
  have e4:p<20:=by
    have dP:¬m.Prime:=by
      intro bt
      rcases b0 with hd | hs
      · exact he ((Nat.prime_dvd_prime_iff_eq hp bt).mp hd)
      · exact hs bt.prime.squarefree
    have es:=Nat.minFac_sq_le_self (by omega :0< m) dP
    by_contra! h
    have er:400≤ m.minFac^2:=Nat.pow_le_pow_left (h.trans c2) 2
    omega
  have hc:=List.all_eq_true.mp (List.all_eq_true.mp fH p (List.mem_range.mpr e4))
    m (List.mem_range.mpr hm)
  simpa [fa hp dr e6 hm c2 b0] using hc
end d2
theorem gA:OMA.bf.H2:=by
  intro p m hp c2 dr hm b0 bt
  exact d2.fx hp c2 dr hm b0 bt
end
theorem OMA.solution:type_of%@OMA.S_oeis_a182749.main:=
  OMA.bf.main gz gA
