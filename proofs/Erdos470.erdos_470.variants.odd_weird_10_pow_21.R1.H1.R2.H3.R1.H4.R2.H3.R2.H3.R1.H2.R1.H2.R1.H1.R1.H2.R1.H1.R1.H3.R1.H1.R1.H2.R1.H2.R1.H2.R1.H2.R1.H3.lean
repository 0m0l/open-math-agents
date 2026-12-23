import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
section
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
def H1:Prop :=
 let closes:=fun (slots:List (ℕ × ℕ × Bool)) (next remaining bound:ℕ) =>
   ∀ xs ys:List (ℕ × ℕ),
     List.Forall₂ (fun s x =>
       x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
     (ys.foldr (fun x rest cutoff =>
       cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
       (fun _:ℕ => True) next) ∧ ys.length = remaining →
     ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
     let n:=((xs ++ ys).map fun (p, e) => p ^ e).prod
     n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
 closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (43, 1, false), (61, 1, false)] 63 2 (10 ^ 21)
def H2:Prop :=
 let closes:=fun (slots:List (ℕ × ℕ × Bool)) (next remaining bound:ℕ) =>
   ∀ xs ys:List (ℕ × ℕ),
     List.Forall₂ (fun s x =>
       x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
     (ys.foldr (fun x rest cutoff =>
       cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
       (fun _:ℕ => True) next) ∧ ys.length = remaining →
     ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
     let n:=((xs ++ ys).map fun (p, e) => p ^ e).prod
     n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
 closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (43, 1, false), (67, 1, false)] 69 2 (10 ^ 21)
def H3:Prop :=
 let closes:=fun (slots:List (ℕ × ℕ × Bool)) (next remaining bound:ℕ) =>
   ∀ xs ys:List (ℕ × ℕ),
     List.Forall₂ (fun s x =>
       x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
     (ys.foldr (fun x rest cutoff =>
       cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
       (fun _:ℕ => True) next) ∧ ys.length = remaining →
     ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
     let n:=((xs ++ ys).map fun (p, e) => p ^ e).prod
     n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
 closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (43, 1, false), (71, 1, false)] 73 2 (10 ^ 21)
theorem main:H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3:=by
 intro h1 h2 h3
 exact ⟨h1, h2, h3⟩
end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
end
section
open Finset
private def wt (s:Finset ℕ):=∑ x ∈ s, x
private def hits (s:Finset ℕ) (i:ℕ):=∃ t ⊆ s, wt t = i
private def band (s:Finset ℕ) (a:ℕ) :=
 ∀ i, a ≤ i → i + a ≤ wt s → hits s i
private lemma add_hit {s:Finset ℕ} {d i:ℕ} (hd:d ∉ s) (h:hits s i) :
   hits (insert d s) (d+i):=by
 obtain ⟨t,ht,rfl⟩:=h
 exact ⟨insert d t, insert_subset_insert d ht, sum_insert (fun h => hd (ht h))⟩
private lemma old_hit {s:Finset ℕ} {d i:ℕ} (h:hits s i) :
   hits (insert d s) i:=by
 obtain ⟨t,ht,rfl⟩:=h
 exact ⟨t,ht.trans (subset_insert _ _), rfl⟩
private lemma add_band {s:Finset ℕ} {d a:ℕ} (hd:d ∉ s) (h:band s a)
   (hb:d + 2*a ≤ wt s + 1):band (insert d s) a:=by
 intro i hi hu
 rw [show wt (insert d s) = d + wt s from sum_insert hd] at hu
 by_cases lo:i+a ≤ wt s
 · exact old_hit (h _ hi lo)
 · rw [show i=d+(i-d) by omega]
   exact add_hit hd (h _ (by omega) (by omega))
private def sig (n:ℕ):=∑ d ∈ n.divisors, d
private lemma sig_mul {a b:ℕ} (h:a.Coprime b) :
   sig (a*b) = sig a * sig b:=h.sum_divisors_mul
private lemma sig_prime {p:ℕ} (h:p.Prime):sig p = 1+p:=by
 simpa [sig, Finset.sum_range_succ] using
   (Nat.sum_divisors_prime_pow (k:=1) (f:=fun i => i) h)
private def geomSum (x:ℕ):ℕ → ℕ
 | 0 => 1
 | e+1 => geomSum x e + x^(e+1)
private lemma geomEq (x e:ℕ):x*geomSum x e+1 = geomSum x e+x*x^e:=by
 induction e with
 | zero => simp [geomSum,add_comm]
 | succ e ih =>
   rw [geomSum,pow_succ]
   nlinarith only [ih]
private lemma geomBig (x e:ℕ):x^e ≤ geomSum x e:=by
 cases e with
 | zero => simp [geomSum]
 | succ e => rw [geomSum]; omega
private lemma sigSum {x:ℕ} (X:x.Prime) (e:ℕ):sig (x^e) = geomSum x e:=by
 unfold sig
 rw [Nat.sum_divisors_prime_pow (f:=fun i => i) X]
 induction e with
 | zero => simp [geomSum]
 | succ e ih => rw [Finset.sum_range_succ,ih,geomSum]
private lemma geomRate {x u:ℕ} (h:u+1 ≤ x) (e:ℕ) :
   u*geomSum x e ≤ (u+1)*x^e:=by
 have aux:=Nat.mul_le_mul_left (x-(u+1)) (geomBig x e)
 have t:=Nat.sub_add_cancel h
 nlinarith only [geomEq x e,aux,congrArg (fun i => i*geomSum x e) t,congrArg (fun i => i*x^e) t]
private lemma singlePower {x a:ℕ} (b:0<a) (h:1<x) :
   x^a < geomSum x a ∧ geomSum x a-x^a ∣ x^a-1:=by
 have low:1 ≤ x^a:=Nat.one_le_pow _ _ (by omega)
 have eq:(geomSum x a-x^a)*(x-1) = x^a-1:=by
   have lt:=geomBig x a
   have ht:1 ≤ x:=by omega
   have e:=Nat.sub_add_cancel ht
   have l:=Nat.sub_add_cancel lt
   have f:=Nat.sub_add_cancel low
   nlinarith only [geomEq x a,f,congrArg (fun i => i*x) l,l,congrArg (fun i => (geomSum x a-x^a)*i) e]
 have pos:0 < geomSum x a - x^a:=Nat.pos_of_mul_pos_right
   (show 0 < (geomSum x a-x^a)*(x-1) by rw [eq]; have:=Nat.le_self_pow b.ne' x;omega)
 exact ⟨by omega, x-1,eq.symm⟩
private def period (M:ℕ):=if 5 ∣ M then M/5 else M
private lemma progression {A M x m v:ℕ}
   (eq:A*m+5=M*v) (inv:A*x%M=5):period M ∣ m+x:=by
 have splitA:A*x = 5+M*(A*x/M):=by rw [← inv,Nat.mod_add_div]
 have d:M ∣ 5*(m+x):=by
   have witness:x*(A*m+5) = M*((A*x/M)*m)+5*(m+x):=by
     calc
       _ = (A*x)*m+5*x:=by ring
       _ = _:=by nth_rw 1 [splitA]; ring
   rw [eq] at witness
   exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
     (witness ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
 unfold period
 split
 next h =>
   have e:=Nat.mul_div_cancel' h
   exact Nat.dvd_of_mul_dvd_mul_left (by decide:0<5) (by rw [e]; exact d)
 next h =>
   exact ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_left d
private def progress (A M:ℕ):ℕ → ℕ → Bool
 | n,0 => decide (10^21 ≤ 3*A*n)
 | n,k+1 =>
   let v:=(A*n+5)/M
   decide (¬ (n < v ∧ v-n ∣ n-1)) && progress A M (n+period M) k
private lemma progress_sound {A M m v:ℕ} (pos:0 < M) (top:3*A*m < 10^21)
   (eq:A*m+5=M*v) (ad:m < v ∧ v-m ∣ m-1)
   (n k:ℕ) (h:progress A M n k = true)
   (j:ℕ) (hj:m=n+period M*j):False:=by
 induction k generalizing n j with
 | zero =>
   have big:10^21 ≤ 3*A*n:=of_decide_eq_true h
   exact top.not_ge (big.trans (Nat.mul_le_mul_left _ (by omega)))
 | succ k ih =>
   obtain ⟨cmp,nxt⟩:=Bool.and_eq_true_iff.mp h
   cases j with
   | zero =>
     simp only [mul_zero,add_zero] at hj
     subst n
     have c:=of_decide_eq_true cmp
     rw [eq,Nat.mul_div_cancel_left _ pos] at c
     exact c ad
   | succ j =>
     apply ih (n+period M) nxt j
     rw [mul_add,mul_one] at hj
     omega
private def checkP (N D a p x k:ℕ):Bool :=
 let A:=N*p^a
 let M:=D*geomSum p a
 decide (1 < x ∧ x < p ∧ x ∣ p) ||
 decide (A ≤ M) ||
 decide (¬ x ∣ 5 ∧ x ∣ A ∧ x ∣ M) ||
 (decide (0 < x ∧ x < period M ∧ A*x%M = 5 ∧ 0 < M) && progress A M (period M-x) k)
private def suspect (N D a p:ℕ):Prop :=
 p.Prime ∧ D*geomSum p a < N*p^a ∧ ∃ m v:ℕ, 3*(N*p^a)*m < 10^21 ∧
   N*p^a*m+5=D*geomSum p a*v ∧ (m<v ∧ v-m ∣ m-1)
private lemma checkP_sound {N D a p x k:ℕ}
   (h:checkP N D a p x k = true):¬ suspect N D a p:=by
 rintro ⟨P,defic,m,v,top,eq,ad⟩
 let A:=N*p^a
 let M:=D*geomSum p a
 change A*m+5=M*v at eq
 unfold checkP at h
 rcases Bool.or_eq_true_iff.mp h with small|big
 · rcases Bool.or_eq_true_iff.mp small with comp|gcd
   · rcases Bool.or_eq_true_iff.mp comp with d|l
     · obtain ⟨lo,hi,d⟩:=of_decide_eq_true d
       rcases (Nat.dvd_prime P).mp d with e|e <;> omega
     · exact defic.not_ge (of_decide_eq_true l)
   · obtain ⟨lo,da,dm⟩:=of_decide_eq_true gcd
     have d:x ∣ A*m+5:=eq ▸ dvd_mul_of_dvd_left dm _
     exact lo ((Nat.dvd_add_right (dvd_mul_of_dvd_left da m)).mp d)
 obtain ⟨a1,run⟩:=Bool.and_eq_true_iff.mp big
 obtain ⟨lo,hi,inv,mp⟩:=of_decide_eq_true a1
 change A*x%M=5 at inv
 change x<period M at hi
 obtain ⟨j,hj⟩:=progression eq inv
 cases j with
 | zero => rw [mul_zero] at hj; omega
 | succ j =>
   apply progress_sound (A:=A) (M:=M) mp top eq ad (period M-x) k run j
   rw [mul_add,mul_one] at hj
   omega
private def scan (N D a:ℕ):ℕ → List (ℕ × ℕ) → Bool
 | _,[] => true
 | p,(x,rs)::xs => checkP N D a p x rs && scan N D a (p+2) xs
private def safe (N D a p n:ℕ):=∀ i:ℕ, i < n → ¬ suspect N D a (p+2*i)
private lemma scan_sound (N D a p:ℕ) (xs:List (ℕ × ℕ))
   (h:scan N D a p xs = true):safe N D a p xs.length:=by
 induction xs generalizing p with
 | nil => intro i hi; simp at hi
 | cons z xs ih =>
   obtain ⟨x,rs⟩:=z
   obtain ⟨ha,hb⟩:=Bool.and_eq_true_iff.mp h
   intro i hi
   cases i with
   | zero => simpa using (checkP_sound (N:=N) (D:=D) (a:=a) (p:=p) (x:=x) (k:=rs) ha)
   | succ i =>
     rw [show p+2*(i+1)=p+2+2*i by omega]
     exact ih (p+2) hb i (Nat.lt_of_succ_lt_succ hi)
private lemma join {N D a p b c:ℕ} (hb:safe N D a p b) (hc:safe N D a (p+2*b) c) :
   safe N D a p (b+c):=by
 intro i hi
 by_cases h:i < b
 · exact hb i h
 · rw [show p+2*i=p+2*b+2*(i-b) by omega]
   exact hc (i-b) (by omega)
private def limit (N D:ℕ):=max 63 (D/(N-D)+1)
private def withinRange (N D:ℕ):Prop :=
 10^21 ≤ 3*N*63*(3000000*63) ∨ N≤D ∨
 let u:=limit N D
 D*(u+1)*(3000000*63+1) ≤ N*u*(3000000*63) ∧
 (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*63+1) ≤ N*u^2*(3000000*63))
private instance (N D:ℕ):Decidable (withinRange N D):=by unfold withinRange; infer_instance
set_option maxRecDepth 4500 in
private lemma boundQ {N D p q a b:ℕ} (ok:withinRange N D) (lo:63 ≤ p) (pl:p<q)
   (aa:0<a) (bb:0<b) (dt:D<N) (defic:D*geomSum p a < N*p^a)
   (top:3*N*(p^a*q^b)<10^21) (ab:N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
   (B:ℕ) (low:B ≤ 3*N) (sz:10^21 ≤ B*63^3*(3000000*63)) :
   q ≤ 3000000*p:=by
 by_contra! h
 have tq:3000000*63 ≤ q:=by omega
 have pp:63 ≤ p^a:=lo.trans (Nat.le_self_pow aa.ne' p)
 have qq:3000000*63 ≤ q^b:=tq.trans (Nat.le_self_pow bb.ne' q)
 rcases ok with size|opp|checks
 · rw [mul_assoc] at size
   exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
 · exact dt.not_ge opp
 have sm:a+b ≤ 3:=by
   by_contra! bad
   obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero bb.ne'
   have le:63^3 ≤ p^a*q^k:=by
     refine (Nat.pow_le_pow_right (by decide:0<63) (show 3≤a+k by omega)).trans ?_
     rw [pow_add]
     exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
   rw [pow_succ,← mul_assoc (p^a)]
     at top
   rw [← mul_assoc] at top
   exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
 have one:b=1:=by
   by_contra! hb
   have le:63^3 ≤ p^a*q^(b-1):=by
     have l:63^2 ≤ q^(b-1) :=
       le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
     rw [show 63^3=63*63^2 by decide]; exact Nat.mul_le_mul pp l
   conv_rhs at sz => rw [mul_assoc]
   have eq:q^b = q^(b-1)*q:=by rw [← pow_succ,Nat.sub_add_cancel bb]
   rw [eq,← mul_assoc (p^a)] at top
   exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
 subst b
 norm_num [geomSum] at ab
 let u:=limit N D
 have ul:63 ≤ u:=le_max_left _ _
 have pu:u ≤ p:=by
   apply max_le lo
   apply Nat.succ_le_of_lt
   apply (Nat.div_lt_iff_lt_mul (by omega:0<N-D)).mpr
   have e:=Nat.sub_add_cancel dt.le
   rcases show a=1 ∨ a=2 by omega with rfl|rfl
   · norm_num [geomSum] at defic
     nlinarith only [defic,congrArg (fun x => p*x) e]
   · norm_num [geomSum] at defic
     by_contra! nh
     nlinarith only [defic,Nat.mul_le_mul_left p nh,congrArg (fun x => p^2*x) e,Nat.zero_le D]
 have upper:D*geomSum p a*(3000000*63+1) ≤ N*p^a*(3000000*63):=by
   have t:D*(u+1)*(3000000*63+1) ≤ N*u*(3000000*63):=checks.1
   rcases pu.eq_or_lt with eu|lu
   · rw [← eu] at defic ⊢
     rcases show a=1 ∨ a=2 by omega with rfl|rfl
     · simpa [geomSum,add_comm] using t
     · norm_num [geomSum] at defic ⊢
       exact checks.2.resolve_left defic.not_ge
   have rate:=geomRate lu a
   have z:=Nat.mul_le_mul_left (D*(3000000*63+1)) rate
   have w:=Nat.mul_le_mul_right (p^a) t
   apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
   nlinarith only [z,w]
 have z:=Nat.mul_le_mul defic.le (show q-3000000*63 ≤ q-3000000*63 from le_rfl)
 have e:=Nat.sub_add_cancel tq
 nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]
private def barrier (N D a:ℕ):=∀ p m v:ℕ,
   63 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
   (∀ u:ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
   3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False
private lemma block {N D a n:ℕ} (s:safe N D a 63 n)
   (cap:10^21 ≤ 3*(N*(63+2*n)^a)*(63+2*n) ∨
     D*(63+2*n)^2 ≤ N*(62+2*n)^2):barrier N D a:=by
 intro p m v hp P pm df rt top eq ad
 have le:p < 63+2*n:=by
   by_contra! h
   rcases cap with size|ratio
   · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
       (Nat.pow_le_pow_left h _))) (h.trans pm)))
   · have b:=rt (62+2*n) (by omega)
     rw [show 62+2*n+1 = 63+2*n by omega] at b
     have z:=Nat.mul_le_mul_left D b
     have w:=Nat.mul_le_mul_right (p^a*m) ratio
     have e:=congrArg (fun x => (62+2*n)^2*x) eq
     have pos:0 < (62+2*n)^2:=by positivity
     nlinarith only [z,w,e,pos]
 obtain ⟨k,hk⟩:=P.odd_of_ne_two (by omega)
 have bad:=s (k-31) (by omega)
 rw [show 63+2*(k-31)=p by omega] at bad
 exact bad ⟨P,df,m,v,top,eq,ad⟩
private def shield (N D:ℕ):=D<N → withinRange N D ∧ ∀ a:ℕ, 0<a → a≤6 → barrier N D a
private lemma quick {N D:ℕ} (x:ℕ) (h:withinRange N D ∧
   (N≤D ∨ D*63^2≤N*62^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
   (0<x ∧ x<period D ∧ N*x%D=5 ∧ 10^21 ≤ 3*N*(period D-x)))):shield N D:=by
 intro dt
 refine ⟨h.1,?_⟩
 intro a _ _
 rcases h.2 with opp|low|⟨lo,hn,hd⟩|⟨lo,hi,inv,cap⟩
 · exact False.elim (dt.not_ge opp)
 · exact block (n:=0) (by intro i hi; omega) (Or.inr low)
 · intro p m v _ _ _ _ _ _ eq _
   have dn:x ∣ N*p^a*m:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
   have dz:x ∣ N*p^a*m+5:=eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
   exact lo ((Nat.dvd_add_right dn).mp dz)
 · intro p m v _ _ _ _ _ top eq _
   rw [mul_assoc N,mul_assoc D] at eq
   obtain ⟨k,hk⟩:=progression eq inv
   have le:1 ≤ k:=by
     by_contra! h
     rw [show k=0 by omega,mul_zero] at hk
     omega
   have l:=Nat.mul_le_mul_left (period D) le
   rw [mul_one,← hk] at l
   rw [mul_assoc 3,mul_assoc N,← mul_assoc 3] at top
   exact top.not_ge (cap.trans (Nat.mul_le_mul_left _ (by omega)))
private def certified (N D:ℕ):List ℕ → Prop
 | [] => 3*N*63^2 < 10^21 → shield N D
 | x::xs => ∀ e:ℕ, 1≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs
private def above (N D x k:ℕ) (xs:List ℕ) :=
 ∀ e:ℕ, k≤e → 0<x → certified (N*x^e) (D*geomSum x e) xs
private lemma vacant {N D:ℕ} (xs:List ℕ) (size:10^21 ≤ 3*N*63^2):certified N D xs:=by
 induction xs generalizing N D with
 | nil => exact fun h => False.elim (size.not_gt h)
 | cons x xs ih =>
   intro e h hx
   apply ih
   exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))
private lemma capEnd {N D x k:ℕ} {xs:List ℕ} (size:10^21 ≤ 3*(N*x^k)*63^2) :
   above N D x k xs:=by
 intro e h hx
 apply vacant
 exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
   (Nat.mul_le_mul_left N (Nat.pow_le_pow_right hx h))))
private lemma takeCase {N D x k:ℕ} {xs:List ℕ}
   (here:certified (N*x^k) (D*geomSum x k) xs) (rest:above N D x (k+1) xs) :
   above N D x k xs:=by
 intro e he hx
 rcases he.eq_or_lt with rfl|lt
 · exact here
 · exact rest _ lt hx
private lemma branch {N D x:ℕ} {xs:List ℕ}
   (h:above N D x 1 xs):certified N D (x::xs):=h
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_63:safe 74506315 73328640 1 63 32 :=
 scan_sound 74506315 73328640 1 63 [(3,0),(5,0),(12743141,66),(3,0),(177272857,59),(321484151,56),(3,0),(7,0),(478625633,48),(3,0),(158004085,43),(5,0),(3,0),(378708103,38),(7,0),(3,0),(5,0),(196583759,32),(3,0),(847739587,30),(65,0),(3,0),(9075853,26),(656354123,25),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_11:barrier 74506315 73328640 1:=block (n:=32) z_1_1_1_1_11_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_63:safe 74506315 73328640 2 63 32 :=
 scan_sound 74506315 73328640 2 63 [(3,0),(5,0),(5635550903,0),(3,0),(38618184863,0),(53508394943,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(36418104287,0),(7,0),(3,0),(5,0),(6474450863,0),(3,0),(95487219719,0),(59943698015,0),(3,0),(65,0),(165429782423,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_12:barrier 74506315 73328640 2:=block (n:=32) z_1_1_1_1_12_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_63:safe 74506315 73328640 3 63 32 :=
 scan_sound 74506315 73328640 3 63 [(3,0),(5,0),(3588075262589,0),(3,0),(830246325481,0),(65,0),(3,0),(7,0),(6263735748353,0),(3,0),(65,0),(5,0),(3,0),(9911214860023,0),(7,0),(3,0),(5,0),(13347131861519,0),(3,0),(511130374651,0),(65,0),(3,0),(8127381302389,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_13:barrier 74506315 73328640 3:=block (n:=32) z_1_1_1_1_13_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_63:safe 74506315 73328640 4 63 32 :=
 scan_sound 74506315 73328640 4 63 [(3,0),(5,0),(84836969881151,0),(3,0),(68361947308367,0),(316399431645071,0),(3,0),(7,0),(368705989449647,0),(3,0),(41522140235519,0),(5,0),(3,0),(901326795706319,0),(7,0),(3,0),(5,0),(901310080993391,0),(3,0),(404787617073887,0),(642024116317391,0),(3,0),(1370573386301087,0),(287052026691071,0),(3,0),(2047899408306863,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_14:barrier 74506315 73328640 4:=block (n:=32) z_1_1_1_1_14_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_63:safe 74506315 73328640 5 63 32 :=
 scan_sound 74506315 73328640 5 63 [(3,0),(5,0),(12623745882898517,0),(3,0),(20216578923442873,0),(18669578844649751,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(25857685075706983,0),(7,0),(3,0),(5,0),(67972496121311951,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(305,0),(3,0),(1235,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_1_1_15:barrier 74506315 73328640 5:=block (n:=32) z_1_1_1_1_15_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_16_63:safe 74506315 73328640 6 63 1 :=
 scan_sound 74506315 73328640 6 63 [(3,0)] (by decide)
private lemma b_1_1_1_1_16:barrier 74506315 73328640 6:=block (n:=1) z_1_1_1_1_16_63 (by decide)
private lemma row_1_1_1_1_1:certified 74506315 73328640 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_1_1_1_11
 · exact b_1_1_1_1_12
 · exact b_1_1_1_1_13
 · exact b_1_1_1_1_14
 · exact b_1_1_1_1_15
 · exact b_1_1_1_1_16
private lemma row_1_1_1_1:certified 1221415 1182720 [61]:=branch (takeCase row_1_1_1_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 43276108727 (by decide)) (takeCase (fun _ => quick 2447656903427 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 11316061090805291 (by decide)) (capEnd (by decide))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_63:safe 3203771545 3154798080 1 63 34 :=
 scan_sound 3203771545 3154798080 1 63 [(3,0),(5,0),(16623914543,0),(3,0),(188854987,0),(18507439589,0),(3,0),(7,0),(17996336291,0),(3,0),(49148343007,0),(5,0),(3,0),(30649404181,0),(7,0),(3,0),(5,0),(14825933165,0),(3,0),(3168862153,0),(65,0),(3,0),(60414390823,0),(50727134561,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(9366278963,0),(3,0)] (by decide)
private lemma b_1_1_1_2_11:barrier 3203771545 3154798080 1:=block (n:=34) z_1_1_1_2_11_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_63:safe 3203771545 3154798080 2 63 34 :=
 scan_sound 3203771545 3154798080 2 63 [(3,0),(5,0),(1696851439013,0),(3,0),(902194930013,0),(289302176957,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(722722241309,0),(7,0),(3,0),(5,0),(273846213773,0),(3,0),(5652854798741,0),(2053092885149,0),(3,0),(65,0),(1438306579013,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(7977196811597,0),(3,0)] (by decide)
private lemma b_1_1_1_2_12:barrier 3203771545 3154798080 2:=block (n:=34) z_1_1_1_2_12_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_63:safe 3203771545 3154798080 3 63 34 :=
 scan_sound 3203771545 3154798080 3 63 [(3,0),(5,0),(108434340027383,0),(3,0),(167722848201019,0),(65,0),(3,0),(7,0),(187660766073731,0),(3,0),(65,0),(5,0),(3,0),(262297430243941,0),(7,0),(3,0),(5,0),(334804422916013,0),(3,0),(422187755349361,0),(65,0),(3,0),(127397290272223,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(731777284408883,0),(3,0)] (by decide)
private lemma b_1_1_1_2_13:barrier 3203771545 3154798080 3:=block (n:=34) z_1_1_1_2_13_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_63:safe 3203771545 3154798080 4 63 34 :=
 scan_sound 3203771545 3154798080 4 63 [(3,0),(5,0),(9185217157107773,0),(3,0),(3823793868686189,0),(6627237666607661,0),(3,0),(7,0),(3765816881839757,0),(3,0),(27195288158115965,0),(5,0),(3,0),(14205492469757165,0),(7,0),(3,0),(5,0),(49127363199823565,0),(3,0),(51561823366748189,0),(23470271743905773,0),(3,0),(27625728390839645,0),(1112090506757501,0),(3,0),(51787565543846285,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(93490134022605389,0),(3,0)] (by decide)
private lemma b_1_1_1_2_14:barrier 3203771545 3154798080 4:=block (n:=34) z_1_1_1_2_14_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_15_63:safe 3203771545 3154798080 5 63 3 :=
 scan_sound 3203771545 3154798080 5 63 [(3,0),(5,0),(11268150115080575,0)] (by decide)
private lemma b_1_1_1_2_15:barrier 3203771545 3154798080 5:=block (n:=3) z_1_1_1_2_15_63 (by decide)
private lemma b_1_1_1_2_16:barrier 3203771545 3154798080 6:=block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1:certified 3203771545 3154798080 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_1_1_2_11
 · exact b_1_1_1_2_12
 · exact b_1_1_1_2_13
 · exact b_1_1_1_2_14
 · exact b_1_1_1_2_15
 · exact b_1_1_1_2_16
private lemma row_1_1_1_2:certified 52520845 50883840 [61]:=branch (takeCase row_1_1_1_2_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 927811659941 (by decide)) (takeCase (fun _ => quick 5260955388809 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))
private lemma row_1_1_1_3:certified 2258396335 2188032000 [61]:=branch (takeCase (fun _ => quick 7720472423 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 45032160215663 (by decide)) (takeCase (fun _ => quick 5181130672249883 (by decide)) (capEnd (by decide))))))
private lemma row_1_1_1_4:certified 97111042405 94085402880 [61]:=branch (takeCase (fun _ => quick 1144221229493 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1299397882200269 (by decide)) (capEnd (by decide)))))
private lemma row_1_1_1_5:certified 4175774823415 4045672350720 [61]:=branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_1_1_1_6:certified 179558317406845 173963911107840 [61]:=branch (takeCase (fun _ => quick 2125461409174109 (by decide)) (capEnd (by decide)))
private lemma row_1_1_1:certified 28405 26880 [43, 61]:=branch (takeCase row_1_1_1_1 (takeCase row_1_1_1_2 (takeCase row_1_1_1_3 (takeCase row_1_1_1_4 (takeCase row_1_1_1_5 (takeCase row_1_1_1_6 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_63:safe 1713645245 1689614080 1 63 40 :=
 scan_sound 1713645245 1689614080 1 63 [(3,0),(5,0),(0,0),(3,0),(20531437391,0),(21996469153,0),(3,0),(7,0),(395,0),(3,0),(15120221267,0),(5,0),(3,0),(18497674001,0),(7,0),(3,0),(5,0),(28545078153,0),(3,0),(2207545397,0),(65,0),(3,0),(9644386043,0),(24218220781,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(11456918679,0),(3,0),(17597270819,0),(7,0),(3,0),(115,0),(22710848731,0),(3,0)] (by decide)
private lemma b_1_1_2_1_11:barrier 1713645245 1689614080 1:=block (n:=40) z_1_1_2_1_11_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_63:safe 1713645245 1689614080 2 63 40 :=
 scan_sound 1713645245 1689614080 2 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(1301730038425,0),(3,0),(7,0),(16985,0),(3,0),(95,0),(5,0),(3,0),(447268333945,0),(7,0),(3,0),(5,0),(1507963050793,0),(3,0),(1842273330833,0),(597476072185,0),(3,0),(65,0),(1618894175617,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4426911031273,0),(3,0),(1022363746529,0),(7,0),(3,0),(436874225177,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_2_1_12:barrier 1713645245 1689614080 2:=block (n:=40) z_1_1_2_1_12_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_63:safe 1713645245 1689614080 3 63 40 :=
 scan_sound 1713645245 1689614080 3 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(65,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(45135695879201,0),(7,0),(3,0),(5,0),(14423261514953,0),(3,0),(12048724183997,0),(65,0),(3,0),(7745608661843,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(205897139063703,0),(3,0),(177036054175691,0),(7,0),(3,0),(115,0),(504810286462451,0),(3,0)] (by decide)
private lemma b_1_1_2_1_13:barrier 1713645245 1689614080 3:=block (n:=40) z_1_1_2_1_13_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_63:safe 1713645245 1689614080 4 63 40 :=
 scan_sound 1713645245 1689614080 4 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(3148617622538569,0),(3,0),(7,0),(395,0),(3,0),(1580546199747161,0),(5,0),(3,0),(20391377544032521,0),(7,0),(3,0),(5,0),(30148048114789993,0),(3,0),(15219207615792249,0),(34227989002455561,0),(3,0),(28576700316119737,0),(14596333971715929,0),(3,0),(41932940129615657,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(28842844315911657,0),(3,0),(305,0),(7,0),(3,0),(15571957838848585,0),(102753605941893945,0),(3,0)] (by decide)
private lemma b_1_1_2_1_14:barrier 1713645245 1689614080 4:=block (n:=40) z_1_1_2_1_14_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_63:safe 1713645245 1689614080 5 63 7 :=
 scan_sound 1713645245 1689614080 5 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(500662956102158593,0),(3,0)] (by decide)
private lemma b_1_1_2_1_15:barrier 1713645245 1689614080 5:=block (n:=7) z_1_1_2_1_15_63 (by decide)
private lemma b_1_1_2_1_16:barrier 1713645245 1689614080 6:=block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1:certified 1713645245 1689614080 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_1_2_1_11
 · exact b_1_1_2_1_12
 · exact b_1_1_2_1_13
 · exact b_1_1_2_1_14
 · exact b_1_1_2_1_15
 · exact b_1_1_2_1_16
private lemma row_1_1_2_1:certified 28092545 27251840 [61]:=branch (takeCase row_1_1_2_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 977010128737 (by decide)) (takeCase (fun _ => quick 61175716697589 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))))
private lemma row_1_1_2_2:certified 1207979435 1172448480 [61]:=branch (takeCase (fun _ => quick 660714043 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 2184559876771 (by decide)) (takeCase (fun _ => quick 1468845274883263 (by decide)) (capEnd (by decide))))))
private lemma row_1_1_2_3:certified 51943115705 50415904000 [61]:=branch (takeCase (fun _ => quick 267228010801 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1572146296159081 (by decide)) (capEnd (by decide)))))
private lemma row_1_1_2_4:certified 2233553975315 2167884491360 [61]:=branch (takeCase (fun _ => quick 24401641771923 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_1_1_2_5:certified 96042820938545 93219033747840 [61]:=branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))
private lemma row_1_1_2:certified 653315 619360 [43, 61]:=branch (takeCase row_1_1_2_1 (takeCase row_1_1_2_2 (takeCase row_1_1_2_3 (takeCase row_1_1_2_4 (takeCase row_1_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_63:safe 39413840635 38864179200 1 63 40 :=
 scan_sound 39413840635 38864179200 1 63 [(3,0),(5,0),(0,0),(3,0),(471886351753,0),(93528196871,0),(3,0),(7,0),(85637666897,0),(3,0),(281169418021,0),(5,0),(3,0),(305707122967,0),(7,0),(3,0),(5,0),(444765437279,0),(3,0),(83760929683,0),(65,0),(3,0),(705394808509,0),(822949854107,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(880741072769,0),(3,0),(132576517333,0),(7,0),(3,0),(115,0),(670498634717,0),(3,0)] (by decide)
private lemma b_1_1_3_1_11:barrier 39413840635 38864179200 1:=block (n:=40) z_1_1_3_1_11_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_63:safe 39413840635 38864179200 2 63 40 :=
 scan_sound 39413840635 38864179200 2 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(7181784366287,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(52425099185903,0),(7,0),(3,0),(5,0),(12739535345087,0),(3,0),(58738764501143,0),(5020037478767,0),(3,0),(65,0),(60731724687143,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(36142175551487,0),(3,0),(118737843637703,0),(7,0),(3,0),(45779043459407,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_3_1_12:barrier 39413840635 38864179200 2:=block (n:=40) z_1_1_3_1_12_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_63:safe 39413840635 38864179200 3 63 40 :=
 scan_sound 39413840635 38864179200 3 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(65,0),(3,0),(7,0),(3561007993144817,0),(3,0),(65,0),(5,0),(3,0),(5433062005461127,0),(7,0),(3,0),(5,0),(407854878476831,0),(3,0),(4628072666015563,0),(65,0),(3,0),(6081591144751141,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(694627970220161,0),(3,0),(15932168822014573,0),(7,0),(3,0),(115,0),(14107077864339077,0),(3,0)] (by decide)
private lemma b_1_1_3_1_13:barrier 39413840635 38864179200 3:=block (n:=40) z_1_1_3_1_13_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_63:safe 39413840635 38864179200 4 63 17 :=
 scan_sound 39413840635 38864179200 4 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(129180264710799263,0),(3,0),(7,0),(36075610288342463,0),(3,0),(175107308104030223,0),(5,0),(3,0),(400485433991023583,0),(7,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_3_1_14:barrier 39413840635 38864179200 4:=block (n:=17) z_1_1_3_1_14_63 (by decide)
private lemma b_1_1_3_1_15:barrier 39413840635 38864179200 5:=block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_3_1_16:barrier 39413840635 38864179200 6:=block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1:certified 39413840635 38864179200 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_1_3_1_11
 · exact b_1_1_3_1_12
 · exact b_1_1_3_1_13
 · exact b_1_1_3_1_14
 · exact b_1_1_3_1_15
 · exact b_1_1_3_1_16
private lemma row_1_1_3_1:certified 646128535 626841600 [61]:=branch (takeCase row_1_1_3_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 16961419022663 (by decide)) (takeCase (fun _ => quick 619795098272723 (by decide)) (capEnd (by decide))))))
private lemma row_1_1_3_2:certified 27783527005 26968435200 [61]:=branch (takeCase (fun _ => quick 271638552701 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 259545629829461 (by decide)) (capEnd (by decide)))))
private lemma row_1_1_3_3:certified 1194691661215 1159656960000 [61]:=branch (takeCase (fun _ => quick 3247651344887 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_1_1_3_4:certified 51371741432245 49865263526400 [61]:=branch (takeCase (fun _ => quick 396156773085029 (by decide)) (capEnd (by decide)))
private lemma row_1_1_3:certified 15026245 14246400 [43, 61]:=branch (takeCase row_1_1_3_1 (takeCase row_1_1_3_2 (takeCase row_1_1_3_3 (takeCase row_1_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))
private lemma row_1_1_4_1:certified 14860956305 14417406080 [61]:=branch (takeCase (fun _ => quick 60966422873 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 625670854399057 (by decide)) (capEnd (by decide)))))
private lemma row_1_1_4_2:certified 639021121115 620276129760 [61]:=branch (takeCase (fun _ => quick 4210870620235 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_1_1_4_3:certified 27477908207945 26672201248000 [61]:=branch (takeCase (fun _ => quick 23328297390369 (by decide)) (capEnd (by decide)))
private lemma row_1_1_4_4:certified 1181550052941635 1146904981332320 [61]:=branch (takeCase (fun _ => quick 1819479869506403 (by decide)) (capEnd (by decide)))
private lemma row_1_1_4:certified 345603635 327668320 [43, 61]:=branch (takeCase row_1_1_4_1 (takeCase row_1_1_4_2 (takeCase row_1_1_4_3 (takeCase row_1_1_4_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))
private lemma row_1_1_5_1:certified 341801995015 331600389120 [61]:=branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))))
private lemma row_1_1_5_2:certified 14697485785645 14266353104640 [61]:=branch (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_1_1_5_3:certified 631991888782735 613460719872000 [61]:=branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))
private lemma row_1_1_5:certified 7948883605 7536372480 [43, 61]:=branch (takeCase row_1_1_5_1 (takeCase row_1_1_5_2 (takeCase row_1_1_5_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))
private lemma row_1_1_6_1:certified 7861445885345 7626808999040 [61]:=branch (takeCase (fun _ => quick 33335958082761 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_1_1_6_2:certified 338042173069835 328126123526880 [61]:=branch (takeCase (fun _ => quick 1777657283429851 (by decide)) (capEnd (by decide)))
private lemma row_1_1_6:certified 182824322915 173336568160 [43, 61]:=branch (takeCase row_1_1_6_1 (takeCase row_1_1_6_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_1_1_7_1:certified 180813255362935 175416607027200 [61]:=branch (takeCase (fun _ => quick 1997781350851103 (by decide)) (capEnd (by decide)))
private lemma row_1_1_7:certified 4204959427045 3986741068800 [43, 61]:=branch (takeCase row_1_1_7_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_1_1_8:certified 96714066822035 91695044583520 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_1_1_9:certified 2224423536906805 2108986025422080 [43, 61]:=branch (capEnd (by decide))
private lemma row_1_1_10:certified 51161741348856515 48506678584708960 [43, 61]:=branch (capEnd (by decide))
private lemma row_1_1:certified 1235 1120 [23, 43, 61]:=branch (takeCase row_1_1_1 (takeCase row_1_1_2 (takeCase row_1_1_3 (takeCase row_1_1_4 (takeCase row_1_1_5 (takeCase row_1_1_6 (takeCase row_1_1_7 (takeCase row_1_1_8 (takeCase row_1_1_9 (takeCase row_1_1_10 (capEnd (by decide))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_63:safe 1415619985 1396910592 1 63 44 :=
 scan_sound 1415619985 1396910592 1 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(707533115,0),(3,0),(66580686679,0),(5,0),(3,0),(23198343229,1),(7,0),(3,0),(5,0),(58180798805,0),(3,0),(102514059409,0),(13,0),(3,0),(96138955999,0),(28066540265,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(25933627879,0),(7,0),(3,0),(23,0),(6271157567,0),(3,0),(11,0),(5,0),(3,0),(26569552417,0)] (by decide)
private lemma b_1_2_1_1_11:barrier 1415619985 1396910592 1:=block (n:=44) z_1_2_1_1_11_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_63:safe 1415619985 1396910592 2 63 44 :=
 scan_sound 1415619985 1396910592 2 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(43,0),(3,0),(19,0),(5,0),(3,0),(2510885684357,0),(7,0),(3,0),(5,0),(11222385819509,0),(3,0),(7665448485053,0),(12005833342469,0),(3,0),(13,0),(12133566579437,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(20877144061901,0),(7,0),(3,0),(21870057236645,0),(13,0),(3,0),(11,0),(5,0),(3,0),(21413842669661,0)] (by decide)
private lemma b_1_2_1_1_12:barrier 1415619985 1396910592 2:=block (n:=44) z_1_2_1_1_12_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_63:safe 1415619985 1396910592 3 63 44 :=
 scan_sound 1415619985 1396910592 3 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(71964847884059,0),(3,0),(65,0),(5,0),(3,0),(192230945548813,0),(7,0),(3,0),(5,0),(103096735604117,0),(3,0),(170309934576505,0),(65,0),(3,0),(233327545107031,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(305307149887855,0),(7,0),(3,0),(115,0),(388992718196855,0),(3,0),(11,0),(5,0),(3,0),(369131331030697,0)] (by decide)
private lemma b_1_2_1_1_13:barrier 1415619985 1396910592 3:=block (n:=44) z_1_2_1_1_13_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_63:safe 1415619985 1396910592 4 63 44 :=
 scan_sound 1415619985 1396910592 4 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(52485188274298229,0),(3,0),(36367299199784165,0),(5,0),(3,0),(46749718270162133,0),(7,0),(3,0),(5,0),(15876194216652725,0),(3,0),(16643900709078917,0),(120395982685925333,0),(3,0),(115736948135894213,0),(189486670553556965,0),(3,0),(184446286420791413,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(305,0),(7,0),(3,0),(341109879811357973,0),(148789598106825029,0),(3,0),(11,0),(5,0),(3,0),(583716190640623301,0)] (by decide)
private lemma b_1_2_1_1_14:barrier 1415619985 1396910592 4:=block (n:=44) z_1_2_1_1_14_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_63:safe 1415619985 1396910592 5 63 8 :=
 scan_sound 1415619985 1396910592 5 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0)] (by decide)
private lemma b_1_2_1_1_15:barrier 1415619985 1396910592 5:=block (n:=8) z_1_2_1_1_15_63 (by decide)
private lemma b_1_2_1_1_16:barrier 1415619985 1396910592 6:=block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1:certified 1415619985 1396910592 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_2_1_1_11
 · exact b_1_2_1_1_12
 · exact b_1_2_1_1_13
 · exact b_1_2_1_1_14
 · exact b_1_2_1_1_15
 · exact b_1_2_1_1_16
private lemma row_1_2_1_1:certified 23206885 22530816 [61]:=branch (takeCase row_1_2_1_1_1 (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 2868034269773 (by decide)) (takeCase (fun _ => quick 59792443808849 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))))))
private lemma row_1_2_1_2:certified 997896055 969337152 [61]:=branch (takeCase (fun _ => quick 28301902367 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 38025444665447 (by decide)) (takeCase (fun _ => quick 2697228397806323 (by decide)) (capEnd (by decide))))))
private lemma row_1_2_1_3:certified 42909530365 41682009600 [61]:=branch (takeCase (fun _ => quick 362398961117 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1652923803778997 (by decide)) (capEnd (by decide)))))
private lemma row_1_2_1_4:certified 1845109805695 1792326924864 [61]:=branch (takeCase (fun _ => quick 74296576160279 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))
private lemma row_1_2_1_5:certified 79339721644885 77070058281216 [61]:=branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))
private lemma row_1_2_1:certified 539695 512064 [43, 61]:=branch (takeCase row_1_2_1_1 (takeCase row_1_2_1_2 (takeCase row_1_2_1_3 (takeCase row_1_2_1_4 (takeCase row_1_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))
private lemma row_1_2_2_1:certified 533758355 519147552 [61]:=branch (takeCase (fun _ => quick 12975379027 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 49103621710651 (by decide)) (takeCase (fun _ => quick 870186029642263 (by decide)) (capEnd (by decide))))))
private lemma row_1_2_2_2:certified 22951609265 22335143544 [61]:=branch (takeCase (fun _ => quick 211032305353 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 944223142039153 (by decide)) (capEnd (by decide)))))
private lemma row_1_2_2_3:certified 986919198395 960422971200 [61]:=branch (takeCase (fun _ => quick 4016715924139 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_1_2_2_4:certified 42437525530985 41298199560408 [61]:=branch (takeCase (fun _ => quick 816933721932001 (by decide)) (capEnd (by decide)))
private lemma row_1_2_2:certified 12412985 11798808 [43, 61]:=branch (takeCase row_1_2_2_1 (takeCase row_1_2_2_2 (takeCase row_1_2_2_3 (takeCase row_1_2_2_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))
private lemma row_1_2_3_1:certified 12276442165 11941332480 [61]:=branch (takeCase (fun _ => quick 124380531941 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 415969176582269 (by decide)) (capEnd (by decide)))))
private lemma row_1_2_3_2:certified 527887013095 513748690560 [61]:=branch (takeCase (fun _ => quick 6299418334511 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_1_2_3_3:certified 22699141563085 22091465088000 [61]:=branch (takeCase (fun _ => quick 224154398421773 (by decide)) (capEnd (by decide)))
private lemma row_1_2_3_4:certified 976063087212655 949933270177920 [61]:=branch (takeCase (fun _ => quick 7458700574324903 (by decide)) (capEnd (by decide)))
private lemma row_1_2_3:certified 285498655 271393920 [43, 61]:=branch (takeCase row_1_2_3_1 (takeCase row_1_2_3_2 (takeCase row_1_2_3_3 (takeCase row_1_2_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))
private lemma row_1_2_4_1:certified 282358169795 274651585824 [61]:=branch (takeCase (fun _ => quick 9207811968163 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13586151948143755 (by decide)) (capEnd (by decide)))))
private lemma row_1_2_4_2:certified 12141401301185 11816260271928 [61]:=branch (takeCase (fun _ => quick 577685643131209 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))
private lemma row_1_2_4_3:certified 522080255950955 508105433774400 [61]:=branch (takeCase (fun _ => quick 5483600505647611 (by decide)) (capEnd (by decide)))
private lemma row_1_2_4:certified 6566469065 6242081496 [43, 61]:=branch (takeCase row_1_2_4_1 (takeCase row_1_2_4_2 (takeCase row_1_2_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))
private lemma row_1_2_5_1:certified 6494237905285 6316987412736 [61]:=branch (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))
private lemma row_1_2_5_2:certified 279252229927255 271774026643392 [61]:=branch (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide)))
private lemma row_1_2_5:certified 151028788495 143567895744 [43, 61]:=branch (takeCase row_1_2_5_1 (takeCase row_1_2_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_1_2_6_1:certified 149367471821555 145290711431712 [61]:=branch (takeCase (fun _ => quick 1325768566342963 (by decide)) (capEnd (by decide)))
private lemma row_1_2_6:certified 3473662135385 3302061623448 [43, 61]:=branch (takeCase row_1_2_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_1_2_7:certified 79894229113855 75947417360640 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_1_2_8:certified 1837567269618665 1746790599316056 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_1_2_9:certified 42264047201229295 40176183784290624 [43, 61]:=branch (capEnd (by decide))
private lemma row_1_2:certified 23465 21336 [23, 43, 61]:=branch (takeCase row_1_2_1 (takeCase row_1_2_2 (takeCase row_1_2_3 (takeCase row_1_2_4 (takeCase row_1_2_5 (takeCase row_1_2_6 (takeCase row_1_2_7 (takeCase row_1_2_8 (takeCase row_1_2_9 (capEnd (by decide)))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_63:safe 26896779715 26544967680 1 63 45 :=
 scan_sound 26896779715 26544967680 1 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(362515371833,0),(3,0),(149827302445,0),(5,0),(3,0),(240657114223,0),(7,0),(3,0),(5,0),(31655685623,0),(3,0),(24094280011,0),(65,0),(3,0),(182310705541,0),(214521199763,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(360609303017,0),(3,0),(568118126941,0),(7,0),(3,0),(115,0),(72354223013,0),(3,0),(11,0),(5,0),(3,0),(156575307643,0),(95,0)] (by decide)
private lemma b_1_3_1_1_11:barrier 26896779715 26544967680 1:=block (n:=45) z_1_3_1_1_11_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_63:safe 26896779715 26544967680 2 63 45 :=
 scan_sound 26896779715 26544967680 2 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(5912210334215,0),(7,0),(3,0),(5,0),(20677323677015,0),(3,0),(23404594892783,0),(18373357912199,0),(3,0),(65,0),(58541755781375,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(12483112759703,0),(3,0),(44820590717087,0),(7,0),(3,0),(62241301547879,0),(65,0),(3,0),(11,0),(5,0),(3,0),(13841988928463,0),(110456085231911,0)] (by decide)
private lemma b_1_3_1_1_12:barrier 26896779715 26544967680 2:=block (n:=45) z_1_3_1_1_12_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_63:safe 26896779715 26544967680 3 63 45 :=
 scan_sound 26896779715 26544967680 3 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(266604119854553,0),(3,0),(65,0),(5,0),(3,0),(1404309357033823,0),(7,0),(3,0),(5,0),(1429656558135479,0),(3,0),(1802558080010179,0),(65,0),(3,0),(2658174712194349,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(9838016341603049,0),(3,0),(5185383971595445,0),(7,0),(3,0),(115,0),(9075182282773133,0),(3,0),(11,0),(5,0),(3,0),(11252406856549843,0),(1235,0)] (by decide)
private lemma b_1_3_1_1_13:barrier 26896779715 26544967680 3:=block (n:=45) z_1_3_1_1_13_63 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_63:safe 26896779715 26544967680 4 63 21 :=
 scan_sound 26896779715 26544967680 4 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(41860500780338519,0),(3,0),(102462727478792231,0),(5,0),(3,0),(167449111634534519,0),(7,0),(3,0),(5,0),(133213709383471127,0),(3,0),(412660453203063047,0),(442517985143192951,0)] (by decide)
private lemma b_1_3_1_1_14:barrier 26896779715 26544967680 4:=block (n:=21) z_1_3_1_1_14_63 (by decide)
private lemma b_1_3_1_1_15:barrier 26896779715 26544967680 5:=block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16:barrier 26896779715 26544967680 6:=block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1:certified 26896779715 26544967680 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_3_1_1_11
 · exact b_1_3_1_1_12
 · exact b_1_3_1_1_13
 · exact b_1_3_1_1_14
 · exact b_1_3_1_1_15
 · exact b_1_3_1_1_16
private lemma row_1_3_1_1:certified 440930815 428144640 [61]:=branch (takeCase row_1_3_1_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 11144249976863 (by decide)) (takeCase (fun _ => quick 869307809291147 (by decide)) (capEnd (by decide))))))
private lemma row_1_3_1_2:certified 18960025045 18419950080 [61]:=branch (takeCase (fun _ => quick 187157742917 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 205233381693917 (by decide)) (capEnd (by decide)))))
private lemma row_1_3_1_3:certified 815281076935 792067584000 [61]:=branch (takeCase (fun _ => quick 5905916145743 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_1_3_1_4:certified 35057086308205 34058915842560 [61]:=branch (takeCase (fun _ => quick 192663490998893 (by decide)) (capEnd (by decide)))
private lemma row_1_3_1:certified 10254205 9730560 [43, 61]:=branch (takeCase row_1_3_1_1 (takeCase row_1_3_1_2 (takeCase row_1_3_1_3 (takeCase row_1_3_1_4 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))
private lemma row_1_3_2_1:certified 10141408745 9865166080 [61]:=branch (takeCase (fun _ => quick 59245827969 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 385734379986233 (by decide)) (capEnd (by decide)))))
private lemma row_1_3_2_2:certified 436080576035 424426349760 [61]:=branch (takeCase (fun _ => quick 3947750833795 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_1_3_2_3:certified 18751464769505 18250557248000 [61]:=branch (takeCase (fun _ => quick 66499457276041 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_1_3_2_4:certified 806312985088715 784774185872320 [61]:=branch (takeCase (fun _ => quick 4953163605264027 (by decide)) (capEnd (by decide)))
private lemma row_1_3_2:certified 235846715 224208320 [43, 61]:=branch (takeCase row_1_3_2_1 (takeCase row_1_3_2_2 (takeCase row_1_3_2_3 (takeCase row_1_3_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))
private lemma row_1_3_3_1:certified 233252401135 226916659200 [61]:=branch (takeCase (fun _ => quick 2700304423463 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 5831745572902703 (by decide)) (capEnd (by decide)))))
private lemma row_1_3_3_2:certified 10029853248805 9762573542400 [61]:=branch (takeCase (fun _ => quick 79535344387061 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_1_3_3_3:certified 431283689698615 419795819520000 [61]:=branch (takeCase (fun _ => quick 2626603099548767 (by decide)) (capEnd (by decide)))
private lemma row_1_3_3:certified 5424474445 5157196800 [43, 61]:=branch (takeCase row_1_3_3_1 (takeCase row_1_3_3_2 (takeCase row_1_3_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))
private lemma row_1_3_4_1:certified 5364805226105 5219101000960 [61]:=branch (takeCase (fun _ => quick 37211294287473 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_1_3_4_2:certified 230686624722515 224539958973120 [61]:=branch (takeCase (fun _ => quick 1324790205893971 (by decide)) (capEnd (by decide)))
private lemma row_1_3_4:certified 124762912235 118615931840 [43, 61]:=branch (takeCase row_1_3_4_1 (takeCase row_1_3_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_1_3_5_1:certified 123390520200415 120039340861440 [61]:=branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))
private lemma row_1_3_5:certified 2869546981405 2728166837760 [43, 61]:=branch (takeCase row_1_3_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_1_3_6:certified 65999580572315 62747837673920 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_1_3_7:certified 1517990353163245 1443200266905600 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_1_3_8:certified 34913778122754635 33193606139234240 [43, 61]:=branch (capEnd (by decide))
private lemma row_1_3:certified 445835 405440 [23, 43, 61]:=branch (takeCase row_1_3_1 (takeCase row_1_3_2 (takeCase row_1_3_3 (takeCase row_1_3_4 (takeCase row_1_3_5 (takeCase row_1_3_6 (takeCase row_1_3_7 (takeCase row_1_3_8 (capEnd (by decide))))))))))
private lemma row_1_4_1_1:certified 8377685485 8134807296 [61]:=branch (takeCase (fun _ => quick 391928530925 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 1112204897975621 (by decide)) (capEnd (by decide)))))
private lemma row_1_4_1_2:certified 360240475855 349981595712 [61]:=branch (takeCase (fun _ => quick 2121713752775 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 43296198568779599 (by decide)) (capEnd (by decide)))))
private lemma row_1_4_1_3:certified 15490340461765 15049393497600 [61]:=branch (takeCase (fun _ => quick 158782710456917 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_1_4_1_4:certified 666084639855895 647124105278784 [61]:=branch (takeCase (fun _ => quick 23439492711241727 (by decide)) (capEnd (by decide)))
private lemma row_1_4_1:certified 194829895 184881984 [43, 61]:=branch (takeCase row_1_4_1_1 (takeCase row_1_4_1_2 (takeCase row_1_4_1_3 (takeCase row_1_4_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))
private lemma row_1_4_2_1:certified 192686766155 187439518112 [61]:=branch (takeCase (fun _ => quick 8248492714459 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 41595467125682051 (by decide)) (capEnd (by decide)))))
private lemma row_1_4_2_2:certified 8285530944665 8064159267864 [61]:=branch (takeCase (fun _ => quick 497829479989489 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))
private lemma row_1_4_2_3:certified 356277830620595 346763108507200 [61]:=branch (takeCase (fun _ => quick 2342940249092979 (by decide)) (capEnd (by decide)))
private lemma row_1_4_2:certified 4481087585 4259989048 [43, 61]:=branch (takeCase row_1_4_2_1 (takeCase row_1_4_2_2 (takeCase row_1_4_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))
private lemma row_1_4_3_1:certified 4431795621565 4311447866880 [61]:=branch (takeCase (fun _ => quick 12646875491357 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_1_4_3_2:certified 190567211727295 185490245727360 [61]:=branch (takeCase (fun _ => quick 1961884396360919 (by decide)) (capEnd (by decide)))
private lemma row_1_4_3:certified 103065014455 97987451520 [43, 61]:=branch (takeCase row_1_4_3_1 (takeCase row_1_4_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_1_4_4_1:certified 101931299295995 99163639888544 [61]:=branch (takeCase (fun _ => quick 1087562988022827 (by decide)) (capEnd (by decide)))
private lemma row_1_4_4:certified 2370495332465 2253719088376 [43, 61]:=branch (takeCase row_1_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_1_4_5:certified 54521392646695 51835546736064 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_1_4_6:certified 1253992030873985 1192217582632888 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_1_4_7:certified 28841816710101655 27421004408259840 [43, 61]:=branch (capEnd (by decide))
private lemma row_1_4:certified 8470865 7703416 [23, 43, 61]:=branch (takeCase row_1_4_1 (takeCase row_1_4_2 (takeCase row_1_4_3 (takeCase row_1_4_4 (takeCase row_1_4_5 (takeCase row_1_4_6 (takeCase row_1_4_7 (capEnd (by decide)))))))))
private lemma row_1_5_1_1:certified 159176024215 154561397760 [61]:=branch (takeCase (fun _ => quick 1392228836351 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 657353097532487 (by decide)) (capEnd (by decide)))))
private lemma row_1_5_1_2:certified 6844569041245 6649652862720 [61]:=branch (takeCase (fun _ => quick 56866727364989 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_1_5_1_3:certified 294316468773535 285938585856000 [61]:=branch (takeCase (fun _ => quick 2138784728483063 (by decide)) (capEnd (by decide)))
private lemma row_1_5_1:certified 3701768005 3512759040 [43, 61]:=branch (takeCase row_1_5_1_1 (takeCase row_1_5_1_2 (takeCase row_1_5_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))
private lemma row_1_5_2_1:certified 3661048556945 3561352206720 [61]:=branch (takeCase (fun _ => quick 13955601347161 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_1_5_2_2:certified 157425087948635 153219084711840 [61]:=branch (takeCase (fun _ => quick 604757546564491 (by decide)) (capEnd (by decide)))
private lemma row_1_5_2:certified 85140664115 80939822880 [43, 61]:=branch (takeCase row_1_5_2_1 (takeCase row_1_5_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_1_5_3_1:certified 84204116809735 81917540812800 [61]:=branch (takeCase (fun _ => quick 320235031801103 (by decide)) (capEnd (by decide)))
private lemma row_1_5_3:certified 1958235274645 1861762291200 [43, 61]:=branch (takeCase row_1_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_1_5_4:certified 45039411316835 42820679062560 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_1_5_5:certified 1035906460287205 984875764803840 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_1_5_6:certified 23825848586605715 22652142736853280 [43, 61]:=branch (capEnd (by decide))
private lemma row_1_5:certified 160946435 146364960 [23, 43, 61]:=branch (takeCase row_1_5_1 (takeCase row_1_5_2 (takeCase row_1_5_3 (takeCase row_1_5_4 (takeCase row_1_5_5 (takeCase row_1_5_6 (capEnd (by decide))))))))
private lemma row_1_6_1_1:certified 3024344460085 2936666616576 [61]:=branch (takeCase (fun _ => quick 2100514730981 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))
private lemma row_1_6_1_2:certified 130046811783655 126343406935872 [61]:=branch (takeCase (fun _ => quick 1181889530219183 (by decide)) (capEnd (by decide)))
private lemma row_1_6_1:certified 70333592095 66742423104 [43, 61]:=branch (takeCase row_1_6_1_1 (takeCase row_1_6_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_1_6_2_1:certified 69559922581955 67665693290272 [61]:=branch (takeCase (fun _ => quick 834264247281571 (by decide)) (capEnd (by decide)))
private lemma row_1_6_2:certified 1617672618185 1537856665688 [43, 61]:=branch (takeCase row_1_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_1_6_3:certified 37206470218255 35373484245120 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_1_6_4:certified 855748815019865 813592918572056 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_1_6_5:certified 19682222745456895 18712639908091584 [43, 61]:=branch (capEnd (by decide))
private lemma row_1_6:certified 3057982265 2780934296 [23, 43, 61]:=branch (takeCase row_1_6_1 (takeCase row_1_6_2 (takeCase row_1_6_3 (takeCase row_1_6_4 (takeCase row_1_6_5 (capEnd (by decide)))))))
private lemma row_1_7_1_1:certified 57462544741615 55796665774080 [61]:=branch (takeCase (fun _ => quick 117680377105703 (by decide)) (capEnd (by decide)))
private lemma row_1_7_1:certified 1336338249805 1268106040320 [43, 61]:=branch (takeCase row_1_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_1_7_2_1:certified 1321638529057145 1285648173877760 [61]:=branch (takeCase (fun _ => quick 3167453219430769 (by decide)) (capEnd (by decide)))
private lemma row_1_7_2:certified 30735779745515 29219276679040 [43, 61]:=branch (takeCase row_1_7_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_1_7_3:certified 706922934146845 672096201369600 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_1_7_4:certified 16259227485377435 15458265469252480 [43, 61]:=branch (capEnd (by decide))
private lemma row_1_7:certified 58101663035 52837751680 [23, 43, 61]:=branch (takeCase row_1_7_1 (takeCase row_1_7_2 (takeCase row_1_7_3 (takeCase row_1_7_4 (capEnd (by decide))))))
private lemma row_1_8_1_1:certified 1091788350090685 1060136649766656 [61]:=branch (takeCase (fun _ => quick 44736154382208797 (by decide)) (capEnd (by decide)))
private lemma row_1_8_1:certified 25390426746295 24094014767424 [43, 61]:=branch (takeCase row_1_8_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_1_8_2:certified 583979815164785 555166256932728 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_1_8_3:certified 13431535748790055 12769827826734720 [43, 61]:=branch (capEnd (by decide))
private lemma row_1_8:certified 1103931597665 1003917281976 [23, 43, 61]:=branch (takeCase row_1_8_1 (takeCase row_1_8_2 (takeCase row_1_8_3 (capEnd (by decide)))))
private lemma row_1_9_1:certified 482418108179605 457786280582400 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_1_9_2:certified 11095616488130915 10548158881752800 [43, 61]:=branch (capEnd (by decide))
private lemma row_1_9:certified 20974700355635 19074428357600 [23, 43, 61]:=branch (takeCase row_1_9_1 (takeCase row_1_9_2 (capEnd (by decide))))
private lemma row_1_10_1:certified 9165944055412495 8697939331066944 [43, 61]:=branch (capEnd (by decide))
private lemma row_1_10:certified 398519306757065 362414138794456 [23, 43, 61]:=branch (takeCase row_1_10_1 (capEnd (by decide)))
private lemma row_1_11:certified 7571866828384235 6885868637094720 [23, 43, 61]:=branch (capEnd (by decide))
private lemma row_1:certified 65 56 [19, 23, 43, 61]:=branch (takeCase row_1_1 (takeCase row_1_2 (takeCase row_1_3 (takeCase row_1_4 (takeCase row_1_5 (takeCase row_1_6 (takeCase row_1_7 (takeCase row_1_8 (takeCase row_1_9 (takeCase row_1_10 (takeCase row_1_11 (capEnd (by decide)))))))))))))
private lemma row_2_1_1_1:certified 15878395 15459840 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide)))))))
private lemma row_2_1_1_2:certified 682770985 665124480 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide))))))
private lemma row_2_1_1_3:certified 29359152355 28600704000 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))
private lemma row_2_1_1_4:certified 1262443551265 1229830623360 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))
private lemma row_2_1_1_5:certified 54285072704395 52882717155840 [61]:=branch (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide)))
private lemma row_2_1_1:certified 369265 351360 [43, 61]:=branch (takeCase row_2_1_1_1 (takeCase row_2_1_1_2 (takeCase row_2_1_1_3 (takeCase row_2_1_1_4 (takeCase row_2_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))
private lemma row_2_1_2_1:certified 365203085 356220480 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide))))))
private lemma row_2_1_2_2:certified 15703732655 15325576560 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))
private lemma row_2_1_2_3:certified 675260504165 659007888000 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))
private lemma row_2_1_2_4:certified 29036201679095 28337347279920 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_2_1_2_5:certified 1248556672201085 1218505941132480 [61]:=branch (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide)))
private lemma row_2_1_2:certified 8493095 8095920 [43, 61]:=branch (takeCase row_2_1_2_1 (takeCase row_2_1_2_2 (takeCase row_2_1_2_3 (takeCase row_2_1_2_4 (takeCase row_2_1_2_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))
private lemma row_2_1_3_1:certified 8399670955 8193715200 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))
private lemma row_2_1_3_2:certified 361185851065 352515974400 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))
private lemma row_2_1_3_3:certified 15530991595795 15158373120000 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))
private lemma row_2_1_3_4:certified 667832638619185 651810230380800 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_2_1_3:certified 195341185 186220800 [43, 61]:=branch (takeCase row_2_1_3_1 (takeCase row_2_1_3_2 (takeCase row_2_1_3_3 (takeCase row_2_1_3_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))
private lemma row_2_1_4_1:certified 193192431965 188456093760 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))
private lemma row_2_1_4_2:certified 8307274574495 8107895124720 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))
private lemma row_2_1_4_3:certified 357212806703285 348643773456000 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_2_1_4:certified 4492847255 4283093040 [43, 61]:=branch (takeCase row_2_1_4_1 (takeCase row_2_1_4_2 (takeCase row_2_1_4_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))
private lemma row_2_1_5_1:certified 4443425935195 4334490800640 [61]:=branch (takeCase (fun _ => quick 51545 (by decide)) (takeCase (fun _ => quick 51545 (by decide)) (capEnd (by decide))))
private lemma row_2_1_5_2:certified 191067315213385 186481615582080 [61]:=branch (takeCase (fun _ => quick 51545 (by decide)) (capEnd (by decide)))
private lemma row_2_1_5:certified 103335486865 98511154560 [43, 61]:=branch (takeCase row_2_1_5_1 (takeCase row_2_1_5_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_2_1_6_1:certified 102198796509485 99693289058880 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_2_1_6:certified 2376716197895 2265756569520 [43, 61]:=branch (takeCase row_2_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_2_1_7:certified 54664472551585 52112401113600 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_2_1_8:certified 1257282868686455 1198585225627440 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_2_1_9:certified 28917505979788465 27567460189445760 [43, 61]:=branch (capEnd (by decide))
private lemma row_2_1:certified 16055 14640 [23, 43, 61]:=branch (takeCase row_2_1_1 (takeCase row_2_1_2 (takeCase row_2_1_3 (takeCase row_2_1_4 (takeCase row_2_1_5 (takeCase row_2_1_6 (takeCase row_2_1_7 (takeCase row_2_1_8 (takeCase row_2_1_9 (capEnd (by decide)))))))))))
private lemma row_2_2_1_1:certified 301689505 294509952 [61]:=branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide))))))
private lemma row_2_2_1_2:certified 12972648715 12670621344 [61]:=branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))))
private lemma row_2_2_1_3:certified 557823894745 544843411200 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))
private lemma row_2_2_1_4:certified 23986427474035 23428273375008 [61]:=branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))
private lemma row_2_2_1_5:certified 1031416381383505 1007415761818752 [61]:=branch (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide)))
private lemma row_2_2_1:certified 7016035 6693408 [43, 61]:=branch (takeCase row_2_2_1_1 (takeCase row_2_2_1_2 (takeCase row_2_2_1_3 (takeCase row_2_2_1_4 (takeCase row_2_2_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))
private lemma row_2_2_2_1:certified 6938858615 6786000144 [61]:=branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))))
private lemma row_2_2_2_2:certified 298370920445 291952233468 [61]:=branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))))
private lemma row_2_2_2_3:certified 12829949579135 12554100266400 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))
private lemma row_2_2_2_4:certified 551687831902805 539826465682476 [61]:=branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))
private lemma row_2_2_2:certified 161368805 154227276 [43, 61]:=branch (takeCase row_2_2_2_1 (takeCase row_2_2_2_2 (takeCase row_2_2_2_3 (takeCase row_2_2_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))
private lemma row_2_2_3_1:certified 159593748145 156090274560 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))
private lemma row_2_2_3_2:certified 6862531170235 6715429312320 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))
private lemma row_2_2_3_3:certified 295088840320105 288767007936000 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_2_2_3:certified 3711482515 3547506240 [43, 61]:=branch (takeCase row_2_2_3_1 (takeCase row_2_2_3_2 (takeCase row_2_2_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))
private lemma row_2_2_4_1:certified 3670656207335 3590088586128 [61]:=branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))
private lemma row_2_2_4_2:certified 157838216915405 154455402125916 [61]:=branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))
private lemma row_2_2_4:certified 85364097845 81592922412 [43, 61]:=branch (takeCase row_2_2_4_1 (takeCase row_2_2_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_2_2_5_1:certified 84425092768705 82572049752192 [61]:=branch (takeCase (fun _ => quick 10309 (by decide)) (capEnd (by decide)))
private lemma row_2_2_5:certified 1963374250435 1876637494368 [43, 61]:=branch (takeCase row_2_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_2_2_6:certified 45157607760005 43162662649356 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_2_2_7:certified 1038624978480115 992741241214080 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_2_2_8:certified 23888374505042645 22833048548202732 [43, 61]:=branch (capEnd (by decide))
private lemma row_2_2:certified 305045 278892 [23, 43, 61]:=branch (takeCase row_2_2_1 (takeCase row_2_2_2 (takeCase row_2_2_3 (takeCase row_2_2_4 (takeCase row_2_2_5 (takeCase row_2_2_6 (takeCase row_2_2_7 (takeCase row_2_2_8 (capEnd (by decide))))))))))
private lemma row_2_3_1_1:certified 5732100595 5596462080 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide))))))
private lemma row_2_3_1_2:certified 246480325585 240775061760 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))
private lemma row_2_3_1_3:certified 10598654000155 10353454848000 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))
private lemma row_2_3_1_4:certified 455742122006665 445198685656320 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_2_3_1:certified 133304665 127192320 [43, 61]:=branch (takeCase row_2_3_1_1 (takeCase row_2_3_1_2 (takeCase row_2_3_1_3 (takeCase row_2_3_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))
private lemma row_2_3_2_1:certified 131838313685 128951813760 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))
private lemma row_2_3_2_2:certified 5669047488455 5547858714720 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))
private lemma row_2_3_2_3:certified 243769042003565 238560855456000 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_2_3_2:certified 3066007295 2930723040 [43, 61]:=branch (takeCase row_2_3_2_1 (takeCase row_2_3_2_2 (takeCase row_2_3_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))
private lemma row_2_3_3_1:certified 3032281214755 2966124902400 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))
private lemma row_2_3_3_2:certified 130388092234465 127610782732800 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_2_3_3:certified 70518167785 67411929600 [43, 61]:=branch (takeCase row_2_3_3_1 (takeCase row_2_3_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_2_3_4_1:certified 69742467939365 68221105941120 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_2_3_4:certified 1621917859055 1550479680480 [43, 61]:=branch (takeCase row_2_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_2_3_5:certified 37304110758265 35661037950720 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_2_3_6:certified 857994547440095 820203878166240 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_2_3_7:certified 19733874591122185 18864689203123200 [43, 61]:=branch (capEnd (by decide))
private lemma row_2_3:certified 5795855 5299680 [23, 43, 61]:=branch (takeCase row_2_3_1 (takeCase row_2_3_2 (takeCase row_2_3_3 (takeCase row_2_3_4 (takeCase row_2_3_5 (takeCase row_2_3_6 (takeCase row_2_3_7 (capEnd (by decide)))))))))
private lemma row_2_4_1_1:certified 108909911305 106333552512 [61]:=branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))))
private lemma row_2_4_1_2:certified 4683126186115 4574759429664 [61]:=branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))
private lemma row_2_4_1_3:certified 201374426002945 196717072147200 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_2_4_1:certified 2532788635 2416671648 [43, 61]:=branch (takeCase row_2_4_1_1 (takeCase row_2_4_1_2 (takeCase row_2_4_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))
private lemma row_2_4_2_1:certified 2504927960015 2450102272464 [61]:=branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))
private lemma row_2_4_2_2:certified 107711902280645 105410081858508 [61]:=branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))
private lemma row_2_4_2:certified 58254138605 55684142556 [43, 61]:=branch (takeCase row_2_4_2_1 (takeCase row_2_4_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_2_4_3_1:certified 57613343080345 56356782831360 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_2_4_3:certified 1339845187915 1280835973440 [43, 61]:=branch (takeCase row_2_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_2_4_4_1:certified 1325106890847935 1296210435685968 [61]:=branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))
private lemma row_2_4_4:certified 30816439322045 29459328083772 [43, 61]:=branch (takeCase row_2_4_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_2_4_5:certified 708778104407035 677564646621408 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_2_4_6:certified 16301896401361805 15583986972987036 [43, 61]:=branch (capEnd (by decide))
private lemma row_2_4:certified 110121245 100694652 [23, 43, 61]:=branch (takeCase row_2_4_1 (takeCase row_2_4_2 (takeCase row_2_4_3 (takeCase row_2_4_4 (takeCase row_2_4_5 (takeCase row_2_4_6 (capEnd (by decide))))))))
private lemma row_2_5_1_1:certified 2069288314795 2020338270720 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))
private lemma row_2_5_1_2:certified 88979397536185 86920462419840 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_2_5_1:certified 48122984065 45916778880 [43, 61]:=branch (takeCase row_2_5_1_1 (takeCase row_2_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_2_5_2_1:certified 47593631240285 46551960987840 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_2_5_2:certified 1106828633495 1057999113360 [43, 61]:=branch (takeCase row_2_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_2_5_3_1:certified 1094653518526555 1070779283481600 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_2_5_3:certified 25457058570385 24335892806400 [43, 61]:=branch (takeCase row_2_5_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_2_5_4:certified 585512347118855 559727447746320 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_2_5_5:certified 13466783983733665 12873733211364480 [43, 61]:=branch (capEnd (by decide))
private lemma row_2_5:certified 2092303655 1913199120 [23, 43, 61]:=branch (takeCase row_2_5_1 (takeCase row_2_5_2 (takeCase row_2_5_3 (takeCase row_2_5_4 (takeCase row_2_5_5 (capEnd (by decide)))))))
private lemma row_2_6_1_1:certified 39316477981105 38386427916672 [61]:=branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))
private lemma row_2_6_1:certified 914336697235 872418816288 [43, 61]:=branch (takeCase row_2_6_1_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_2_6_2_1:certified 904278993565415 884487276579984 [61]:=branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))
private lemma row_2_6_2:certified 21029744036405 20101983558636 [43, 61]:=branch (takeCase row_2_6_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_2_6_3:certified 483684112837315 462381972632640 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_2_6_4:certified 11124734595258245 10634821721334732 [43, 61]:=branch (capEnd (by decide))
private lemma row_2_6:certified 39753769445 36350784012 [23, 43, 61]:=branch (takeCase row_2_6_1 (takeCase row_2_6_2 (takeCase row_2_6_3 (takeCase row_2_6_4 (capEnd (by decide))))))
private lemma row_2_7_1_1:certified 747013081640995 729342131189760 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_2_7_1:certified 17372397247465 16575957527040 [43, 61]:=branch (takeCase row_2_7_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_2_7_2:certified 399565136691695 381937688018880 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_2_7_3:certified 9189998143908985 8785257489331200 [43, 61]:=branch (capEnd (by decide))
private lemma row_2_7:certified 755321619455 690664896960 [23, 43, 61]:=branch (takeCase row_2_7_1 (takeCase row_2_7_2 (takeCase row_2_7_3 (capEnd (by decide)))))
private lemma row_2_8_1:certified 330075547701835 314943193031328 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_2_8_2:certified 7591737597142205 7256816072763516 [43, 61]:=branch (capEnd (by decide))
private lemma row_2_8:certified 14351110769645 13122633042972 [23, 43, 61]:=branch (takeCase row_2_8_1 (takeCase row_2_8_2 (capEnd (by decide))))
private lemma row_2_9_1:certified 6271435406334865 5983920667612800 [43, 61]:=branch (capEnd (by decide))
private lemma row_2_9:certified 272671104623255 249330027817200 [23, 43, 61]:=branch (takeCase row_2_9_1 (capEnd (by decide)))
private lemma row_2_10:certified 5180750987841845 4737270528527532 [23, 43, 61]:=branch (capEnd (by decide))
private lemma row_2:certified 845 732 [19, 23, 43, 61]:=branch (takeCase row_2_1 (takeCase row_2_2 (takeCase row_2_3 (takeCase row_2_4 (takeCase row_2_5 (takeCase row_2_6 (takeCase row_2_7 (takeCase row_2_8 (takeCase row_2_9 (takeCase row_2_10 (capEnd (by decide))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_63:safe 12591567235 12465868800 1 63 48 :=
 scan_sound 12591567235 12465868800 1 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(185355519883,0),(65,0),(3,0),(25511130949,0),(112509976787,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(276621867689,0),(3,0),(97802180893,0),(7,0),(3,0),(115,0),(285887498597,0),(3,0),(11,0),(5,0),(3,0),(282261838267,0),(95,0),(3,0),(5,0),(64645707779,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_159:safe 12591567235 12465868800 1 159 21 :=
 scan_sound 12591567235 12465868800 1 159 [(3,0),(7,0),(131830247741,0),(3,0),(207857029969,0),(13,0),(3,0),(217422995731,0),(5,0),(3,0),(235373235277,0),(65,0),(3,0),(5,0),(11,0),(3,0),(118769915113,0),(402587699351,0),(3,0),(490191700459,0),(273357909617,0)] (by decide)
private lemma b_3_1_1_1_11:barrier 12591567235 12465868800 1:=block (n:=69) (join z_3_1_1_1_11_63 z_3_1_1_1_11_159) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_63:safe 12591567235 12465868800 2 63 48 :=
 scan_sound 12591567235 12465868800 2 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(4454915072303,0),(7764944405447,0),(3,0),(65,0),(102954974783,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(14772289155287,0),(3,0),(16355205172703,0),(7,0),(3,0),(42768443696807,0),(65,0),(3,0),(11,0),(5,0),(3,0),(18721513065743,0),(27226782377063,0),(3,0),(5,0),(19629057607967,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_159:safe 12591567235 12465868800 2 159 21 :=
 scan_sound 12591567235 12465868800 2 159 [(3,0),(7,0),(95,0),(3,0),(36443726635847,0),(13,0),(3,0),(12264227352767,0),(5,0),(3,0),(52109997567743,0),(26077096029263,0),(3,0),(5,0),(11,0),(3,0),(845,0),(29006648948567,0),(3,0),(95,0),(49360726617863,0)] (by decide)
private lemma b_3_1_1_1_12:barrier 12591567235 12465868800 2:=block (n:=69) (join z_3_1_1_1_12_63 z_3_1_1_1_12_159) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_63:safe 12591567235 12465868800 3 63 48 :=
 scan_sound 12591567235 12465868800 3 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(329880061112323,0),(65,0),(3,0),(616445202387181,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2066807852377001,0),(3,0),(3833353697691253,0),(7,0),(3,0),(115,0),(6542059871700557,0),(3,0),(11,0),(5,0),(3,0),(773887880206867,0),(1235,0),(3,0),(5,0),(2704245582474731,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_159:safe 12591567235 12465868800 3 159 21 :=
 scan_sound 12591567235 12465868800 3 159 [(3,0),(7,0),(1945746698821589,0),(3,0),(6069887291526241,0),(13,0),(3,0),(10222957373855899,0),(5,0),(3,0),(4758804577457797,0),(65,0),(3,0),(5,0),(11,0),(3,0),(116053640585833,0),(15871484080068119,0),(3,0),(9213779019278371,0),(9578111583764417,0)] (by decide)
private lemma b_3_1_1_1_13:barrier 12591567235 12465868800 3:=block (n:=69) (join z_3_1_1_1_13_63 z_3_1_1_1_13_159) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_63:safe 12591567235 12465868800 4 63 30 :=
 scan_sound 12591567235 12465868800 4 63 [(3,0),(5,0),(0,0),(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(45158525396800583,0),(124394190608430263,0),(3,0),(126198893442013703,0),(259465046767198823,0),(3,0),(367863021989746583,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_3_1_1_1_14:barrier 12591567235 12465868800 4:=block (n:=30) z_3_1_1_1_14_63 (by decide)
private lemma b_3_1_1_1_15:barrier 12591567235 12465868800 5:=block (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16:barrier 12591567235 12465868800 6:=block (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1:certified 12591567235 12465868800 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_3_1_1_1_11
 · exact b_3_1_1_1_12
 · exact b_3_1_1_1_13
 · exact b_3_1_1_1_14
 · exact b_3_1_1_1_15
 · exact b_3_1_1_1_16
private lemma row_3_1_1_1:certified 206419135 201062400 [61]:=branch (takeCase row_3_1_1_1_1 (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 8945550912863 (by decide)) (takeCase (fun _ => quick 180234005879243 (by decide)) (capEnd (by decide))))))
private lemma row_3_1_1_2:certified 8876022805 8650252800 [61]:=branch (takeCase (fun _ => quick 84911675141 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 5480531939741 (by decide)) (capEnd (by decide)))))
private lemma row_3_1_1_3:certified 381668980615 371965440000 [61]:=branch (takeCase (fun _ => quick 4524279585167 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_3_1_1_4:certified 16411766166445 15994518489600 [61]:=branch (takeCase (fun _ => quick 66133554681389 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_3_1_1_5:certified 705705945157135 687764299622400 [61]:=branch (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide)))
private lemma row_3_1_1:certified 4800445 4569600 [43, 61]:=branch (takeCase row_3_1_1_1 (takeCase row_3_1_1_2 (takeCase row_3_1_1_3 (takeCase row_3_1_1_4 (takeCase row_3_1_1_5 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))))
private lemma row_3_1_2_1:certified 4747640105 4632812800 [61]:=branch (takeCase (fun _ => quick 27017432641 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 96614279049721 (by decide)) (takeCase (fun _ => quick 3730264458988141 (by decide)) (capEnd (by decide))))))
private lemma row_3_1_2_2:certified 204148524515 199316241600 [61]:=branch (takeCase (fun _ => quick 94632295747 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 803044552194667 (by decide)) (capEnd (by decide)))))
private lemma row_3_1_2_3:certified 8778386554145 8570703680000 [61]:=branch (takeCase (fun _ => quick 18186627635529 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_3_1_2_4:certified 377470621828235 368540363531200 [61]:=branch (takeCase (fun _ => quick 1431081560986843 (by decide)) (capEnd (by decide)))
private lemma row_3_1_2:certified 110410235 105291200 [43, 61]:=branch (takeCase row_3_1_2_1 (takeCase row_3_1_2_2 (takeCase row_3_1_2_3 (takeCase row_3_1_2_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))
private lemma row_3_1_3_1:certified 109195722415 106563072000 [61]:=branch (takeCase (fun _ => quick 1204117460327 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 4216933992114287 (by decide)) (capEnd (by decide)))))
private lemma row_3_1_3_2:certified 4695416063845 4584633984000 [61]:=branch (takeCase (fun _ => quick 43480661118389 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_3_1_3_3:certified 201902890745335 197141683200000 [61]:=branch (takeCase (fun _ => quick 1580770263237023 (by decide)) (capEnd (by decide)))
private lemma row_3_1_3:certified 2539435405 2421888000 [43, 61]:=branch (takeCase row_3_1_3_1 (takeCase row_3_1_3_2 (takeCase row_3_1_3_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))
private lemma row_3_1_4_1:certified 2511501615545 2450959033600 [61]:=branch (takeCase (fun _ => quick 14655747869489 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_3_1_4_2:certified 107994569468435 105446942059200 [61]:=branch (takeCase (fun _ => quick 1225783039678483 (by decide)) (capEnd (by decide)))
private lemma row_3_1_4:certified 58407014315 55703614400 [43, 61]:=branch (takeCase row_3_1_4_1 (takeCase row_3_1_4_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_3_1_5_1:certified 57764537157535 56372066150400 [61]:=branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))
private lemma row_3_1_5:certified 1343361329245 1281183321600 [43, 61]:=branch (takeCase row_3_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_3_1_6_1:certified 1328584354623305 1296557529836800 [61]:=branch (takeCase (fun _ => quick 15645499279870241 (by decide)) (capEnd (by decide)))
private lemma row_3_1_6:certified 30897310572635 29467216587200 [43, 61]:=branch (takeCase row_3_1_6_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_3_1_7:certified 710638143170605 677745981696000 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_3_1_8:certified 16344677292923915 15588157579198400 [43, 61]:=branch (capEnd (by decide))
private lemma row_3_1:certified 208715 190400 [23, 43, 61]:=branch (takeCase row_3_1_1 (takeCase row_3_1_2 (takeCase row_3_1_3 (takeCase row_3_1_4 (takeCase row_3_1_5 (takeCase row_3_1_6 (takeCase row_3_1_7 (takeCase row_3_1_8 (capEnd (by decide))))))))))
private lemma row_3_2_1_1:certified 3921963565 3830238720 [61]:=branch (takeCase (fun _ => quick 38501942189 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 17491545143045 (by decide)) (takeCase (fun _ => quick 645553287498857 (by decide)) (capEnd (by decide))))))
private lemma row_3_2_1_2:certified 168644433295 164787315840 [61]:=branch (takeCase (fun _ => quick 768295463303 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 2532268616683919 (by decide)) (capEnd (by decide)))))
private lemma row_3_2_1_3:certified 7251710631685 7085941632000 [61]:=branch (takeCase (fun _ => quick 62116724406293 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_3_2_1_4:certified 311823557162455 304695577226880 [61]:=branch (takeCase (fun _ => quick 1627193721462719 (by decide)) (capEnd (by decide)))
private lemma row_3_2_1:certified 91208455 87050880 [43, 61]:=branch (takeCase row_3_2_1_1 (takeCase row_3_2_1_2 (takeCase row_3_2_1_3 (takeCase row_3_2_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))
private lemma row_3_2_2_1:certified 90205161995 88255083840 [61]:=branch (takeCase (fun _ => quick 458124655963 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 506430222036547 (by decide)) (capEnd (by decide)))))
private lemma row_3_2_2_2:certified 3878821965785 3796974402480 [61]:=branch (takeCase (fun _ => quick 27770572328305 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_3_2_2_3:certified 166789344528755 163271905104000 [61]:=branch (takeCase (fun _ => quick 38993071680691 (by decide)) (capEnd (by decide)))
private lemma row_3_2_2:certified 2097794465 2005797360 [43, 61]:=branch (takeCase row_3_2_2_1 (takeCase row_3_2_2_2 (takeCase row_3_2_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))
private lemma row_3_2_3_1:certified 2074718725885 2030026521600 [61]:=branch (takeCase (fun _ => quick 22617280534493 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_3_2_3_2:certified 89212905213055 87337277395200 [61]:=branch (takeCase (fun _ => quick 921005672867351 (by decide)) (capEnd (by decide)))
private lemma row_3_2_3:certified 48249272695 46136966400 [43, 61]:=branch (takeCase row_3_2_3_1 (takeCase row_3_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_3_2_4_1:certified 47718530695355 46690769590080 [61]:=branch (takeCase (fun _ => quick 468486577554475 (by decide)) (capEnd (by decide)))
private lemma row_3_2_4:certified 1109733271985 1061153854320 [43, 61]:=branch (takeCase row_3_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_3_2_5_1:certified 1097526205993165 1073887860165120 [61]:=branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))
private lemma row_3_2_5:certified 25523865255655 24406542276480 [43, 61]:=branch (takeCase row_3_2_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_3_2_6:certified 587048900880065 561350475986160 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_3_2_7:certified 13502124720241495 12911060951308800 [43, 61]:=branch (capEnd (by decide))
private lemma row_3_2:certified 3965585 3627120 [23, 43, 61]:=branch (takeCase row_3_2_1 (takeCase row_3_2_2 (takeCase row_3_2_3 (takeCase row_3_2_4 (takeCase row_3_2_5 (takeCase row_3_2_6 (takeCase row_3_2_7 (capEnd (by decide)))))))))
private lemma row_3_3_1_1:certified 74517307735 72784588800 [61]:=branch (takeCase (fun _ => quick 24012273983 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 2398401070577543 (by decide)) (capEnd (by decide)))))
private lemma row_3_3_1_2:certified 3204244232605 3131391513600 [61]:=branch (takeCase (fun _ => quick 2198683782461 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_3_3_1_3:certified 137782502002015 134651489280000 [61]:=branch (takeCase (fun _ => quick 327810322312247 (by decide)) (capEnd (by decide)))
private lemma row_3_3_1:certified 1732960645 1654195200 [43, 61]:=branch (takeCase row_3_3_1_1 (takeCase row_3_3_1_2 (takeCase row_3_3_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))
private lemma row_3_3_2_1:certified 1713898077905 1677078233600 [61]:=branch (takeCase (fun _ => quick 16311964877081 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_3_3_2_2:certified 73697617349915 72152479459200 [61]:=branch (takeCase (fun _ => quick 820504287640267 (by decide)) (capEnd (by decide)))
private lemma row_3_3_2:certified 39858094835 38115414400 [43, 61]:=branch (takeCase row_3_3_2_1 (takeCase row_3_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_3_3_3_1:certified 39419655791815 38575832064000 [61]:=branch (takeCase (fun _ => quick 277380104509007 (by decide)) (capEnd (by decide)))
private lemma row_3_3_3:certified 916736181205 876723456000 [43, 61]:=branch (takeCase row_3_3_3_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_3_3_4_1:certified 906652083211745 887247170163200 [61]:=branch (takeCase (fun _ => quick 7933587234980489 (by decide)) (capEnd (by decide)))
private lemma row_3_3_4:certified 21084932167715 20164708412800 [43, 61]:=branch (takeCase row_3_3_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_3_3_5:certified 484953439857445 463788362419200 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_3_3_6:certified 11153929116721235 10667132404566400 [43, 61]:=branch (capEnd (by decide))
private lemma row_3_3:certified 75346115 68924800 [23, 43, 61]:=branch (takeCase row_3_3_1 (takeCase row_3_3_2 (takeCase row_3_3_3 (takeCase row_3_3_4 (takeCase row_3_3_5 (takeCase row_3_3_6 (capEnd (by decide))))))))
private lemma row_3_4_1_1:certified 1415828846965 1382917240320 [61]:=branch (takeCase (fun _ => quick 16368588684197 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_3_4_1_2:certified 60880640419495 59496871271040 [61]:=branch (takeCase (fun _ => quick 613871989810031 (by decide)) (capEnd (by decide)))
private lemma row_3_4_1:certified 32926252255 31429937280 [43, 61]:=branch (takeCase row_3_4_1_1 (takeCase row_3_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_3_4_2_1:certified 32564063480195 31864718079040 [61]:=branch (takeCase (fun _ => quick 28173608242595 (by decide)) (capEnd (by decide)))
private lemma row_3_4_2:certified 757303801865 724198138160 [43, 61]:=branch (takeCase row_3_4_2_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_3_4_3_1:certified 748973460044485 732946137369600 [61]:=branch (takeCase (fun _ => quick 1346113959927893 (by decide)) (capEnd (by decide)))
private lemma row_3_4_3:certified 17417987442895 16657866758400 [43, 61]:=branch (takeCase row_3_4_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_3_4_4:certified 400613711186585 383132245023920 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_3_4_5:certified 9214115357291455 8812042945130880 [43, 61]:=branch (capEnd (by decide))
private lemma row_3_4:certified 1431576185 1309580720 [23, 43, 61]:=branch (takeCase row_3_4_1 (takeCase row_3_4_2 (takeCase row_3_4_3 (takeCase row_3_4_4 (takeCase row_3_4_5 (capEnd (by decide)))))))
private lemma row_3_5_1_1:certified 26900748092335 26275437619200 [61]:=branch (takeCase (fun _ => quick 276480715663463 (by decide)) (capEnd (by decide)))
private lemma row_3_5_1_2:certified 1156732167970405 1130440986662400 [61]:=branch (takeCase (fun _ => quick 1488442236659381 (by decide)) (capEnd (by decide)))
private lemma row_3_5_1:certified 625598792845 597169036800 [43, 61]:=branch (takeCase row_3_5_1_1 (takeCase row_3_5_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_3_5_2_1:certified 618717206123705 605429875142400 [61]:=branch (takeCase (fun _ => quick 2256723920420401 (by decide)) (capEnd (by decide)))
private lemma row_3_5_2:certified 14388772235435 13759769889600 [43, 61]:=branch (takeCase row_3_5_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_3_5_3:certified 330941761415005 316499589504000 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_3_5_4:certified 7611660512545115 7279515440635200 [43, 61]:=branch (capEnd (by decide))
private lemma row_3_5:certified 27199947515 24882043200 [23, 43, 61]:=branch (takeCase row_3_5_1 (takeCase row_3_5_2 (takeCase row_3_5_3 (takeCase row_3_5_4 (capEnd (by decide))))))
private lemma row_3_6_1_1:certified 511114213754365 499233324817920 [61]:=branch (takeCase (fun _ => quick 4967705480442077 (by decide)) (capEnd (by decide)))
private lemma row_3_6_1:certified 11886377064055 11346211927680 [43, 61]:=branch (takeCase row_3_6_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_3_6_2:certified 273386672473265 261435633166960 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_3_6_3:certified 6287893466885095 6013492321670400 [43, 61]:=branch (capEnd (by decide))
private lemma row_3_6:certified 516799002785 472758830320 [23, 43, 61]:=branch (takeCase row_3_6_1 (takeCase row_3_6_2 (takeCase row_3_6_3 (capEnd (by decide)))))
private lemma row_3_7_1:certified 225841164217045 215578026854400 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_3_7_2:certified 5194346776992035 4967277035436800 [43, 61]:=branch (capEnd (by decide))
private lemma row_3_7:certified 9819181052915 8982417785600 [23, 43, 61]:=branch (takeCase row_3_7_1 (takeCase row_3_7_2 (capEnd (by decide))))
private lemma row_3_8_1:certified 4290982120123855 4095982510462080 [43, 61]:=branch (capEnd (by decide))
private lemma row_3_8:certified 186564440005385 170665937935920 [23, 43, 61]:=branch (takeCase row_3_8_1 (capEnd (by decide)))
private lemma row_3_9_1:certified 81528660282353245 77823667699008000 [43, 61]:=branch (capEnd (by decide))
private lemma row_3_9:certified 3544724360102315 3242652820792000 [23, 43, 61]:=branch (takeCase row_3_9_1 (capEnd (by decide)))
private lemma row_3_10:certified 67349762841943985 61610403595057520 [23, 43, 61]:=branch (capEnd (by decide))
private lemma row_3:certified 10985 9520 [19, 23, 43, 61]:=branch (takeCase row_3_1 (takeCase row_3_2 (takeCase row_3_3 (takeCase row_3_4 (takeCase row_3_5 (takeCase row_3_6 (takeCase row_3_7 (takeCase row_3_8 (takeCase row_3_9 (takeCase row_3_10 (capEnd (by decide))))))))))))
private lemma row_4_1_1_1:certified 2683448755 2613895680 [61]:=branch (takeCase (fun _ => quick 8622232691 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 99471393440795 (by decide)) (takeCase (fun _ => quick 6737388749122871 (by decide)) (capEnd (by decide))))))
private lemma row_4_1_1_2:certified 115388296465 112456920960 [61]:=branch (takeCase (fun _ => quick 1005136197593 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 3019872463616465 (by decide)) (capEnd (by decide)))))
private lemma row_4_1_1_3:certified 4961696747995 4835707008000 [61]:=branch (takeCase (fun _ => quick 59500865518859 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_4_1_1_4:certified 213352960163785 207935460750720 [61]:=branch (takeCase (fun _ => quick 81336695162273 (by decide)) (capEnd (by decide)))
private lemma row_4_1_1:certified 62405785 59406720 [43, 61]:=branch (takeCase row_4_1_1_1 (takeCase row_4_1_1_2 (takeCase row_4_1_1_3 (takeCase row_4_1_1_4 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))))
private lemma row_4_1_2_1:certified 61719321365 60228512960 [61]:=branch (takeCase (fun _ => quick 150927694341 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (takeCase (fun _ => quick 1958801365657501 (by decide)) (capEnd (by decide)))))
private lemma row_4_1_2_2:certified 2653930818695 2591194887120 [61]:=branch (takeCase (fun _ => quick 2761899440143 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_4_1_2_3:certified 114119025203885 111422748976000 [61]:=branch (takeCase (fun _ => quick 1060408414559533 (by decide)) (capEnd (by decide)))
private lemma row_4_1_2:certified 1435333055 1368829840 [43, 61]:=branch (takeCase row_4_1_2_1 (takeCase row_4_1_2_2 (takeCase row_4_1_2_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))
private lemma row_4_1_3_1:certified 1419544391395 1385364710400 [61]:=branch (takeCase (fun _ => quick 174025656899 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_4_1_3_2:certified 61040408829985 59602168108800 [61]:=branch (takeCase (fun _ => quick 290522641991753 (by decide)) (capEnd (by decide)))
private lemma row_4_1_3:certified 33012660265 31485561600 [43, 61]:=branch (takeCase row_4_1_3_1 (takeCase row_4_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_4_1_4_1:certified 32649521002085 31863497251520 [61]:=branch (takeCase (fun _ => quick 93739141662645 (by decide)) (capEnd (by decide)))
private lemma row_4_1_4:certified 759291186095 724170392080 [43, 61]:=branch (takeCase row_4_1_4_1 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_4_1_5_1:certified 750938983047955 732860545697280 [61]:=branch (takeCase (fun _ => quick 845 (by decide)) (capEnd (by decide)))
private lemma row_4_1_5:certified 17463697280185 16655921493120 [43, 61]:=branch (takeCase row_4_1_5_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_4_1_6:certified 401665037444255 383086196817040 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_4_1_7:certified 9238295861217865 8810982529267200 [43, 61]:=branch (capEnd (by decide))
private lemma row_4_1:certified 2713295 2475280 [23, 43, 61]:=branch (takeCase row_4_1_1 (takeCase row_4_1_2 (takeCase row_4_1_3 (takeCase row_4_1_4 (takeCase row_4_1_5 (takeCase row_4_1_6 (takeCase row_4_1_7 (capEnd (by decide)))))))))
private lemma row_4_2_1_1:certified 50985526345 49794712704 [61]:=branch (takeCase (fun _ => quick 552315966497 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (takeCase (fun _ => quick 3152950504952537 (by decide)) (capEnd (by decide)))))
private lemma row_4_2_1_2:certified 2192377632835 2142304344288 [61]:=branch (takeCase (fun _ => quick 122178750553571 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))
private lemma row_4_2_1_3:certified 94272238211905 92120218502400 [61]:=branch (takeCase (fun _ => quick 545163477918761 (by decide)) (capEnd (by decide)))
private lemma row_4_2_1:certified 1185709915 1131698016 [43, 61]:=branch (takeCase row_4_2_1_1 (takeCase row_4_2_1_2 (takeCase row_4_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))
private lemma row_4_2_2_1:certified 1172667105935 1147353171888 [61]:=branch (takeCase (fun _ => quick 31718889620647 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))
private lemma row_4_2_2_2:certified 50424685555205 49362262599636 [61]:=branch (takeCase (fun _ => quick 1732250042225533 (by decide)) (capEnd (by decide)))
private lemma row_4_2_2:certified 27271328045 26076208452 [43, 61]:=branch (takeCase row_4_2_2_1 (takeCase row_4_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_4_2_3_1:certified 26971343436505 26391197733120 [61]:=branch (takeCase (fun _ => quick 47973402076433 (by decide)) (capEnd (by decide)))
private lemma row_4_2_3_2:certified 1159767767769715 1135421302472640 [61]:=branch (takeCase (fun _ => quick 12838101112295219 (by decide)) (capEnd (by decide)))
private lemma row_4_2_3:certified 627240545035 599799948480 [43, 61]:=branch (takeCase row_4_2_3_1 (takeCase row_4_2_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_4_2_4_1:certified 620340899039615 606999622641456 [61]:=branch (takeCase (fun _ => quick 5863959973120951 (by decide)) (capEnd (by decide)))
private lemma row_4_2_4:certified 14426532535805 13795445969124 [43, 61]:=branch (takeCase row_4_2_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_4_2_5:certified 331810248323515 317295304443936 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_4_2_6:certified 7631635711440845 7297792049364612 [43, 61]:=branch (capEnd (by decide))
private lemma row_4_2:certified 51552605 47154084 [23, 43, 61]:=branch (takeCase row_4_2_1 (takeCase row_4_2_2 (takeCase row_4_2_3 (takeCase row_4_2_4 (takeCase row_4_2_5 (takeCase row_4_2_6 (capEnd (by decide))))))))
private lemma row_4_3_1_1:certified 968725000555 946230236160 [61]:=branch (takeCase (fun _ => quick 7517165002619 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_4_3_1_2:certified 41655175023865 40709405387520 [61]:=branch (takeCase (fun _ => quick 102208244501489 (by decide)) (capEnd (by decide)))
private lemma row_4_3_1:certified 22528488385 21505232640 [43, 61]:=branch (takeCase row_4_3_1_1 (takeCase row_4_3_1_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))
private lemma row_4_3_2_1:certified 22280675012765 21802721691520 [61]:=branch (takeCase (fun _ => quick 241432468501309 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_4_3_2_2:certified 958069025548895 938012549137440 [61]:=branch (takeCase (fun _ => quick 8978301262152055 (by decide)) (capEnd (by decide)))
private lemma row_4_3_2:certified 518155232855 495516402080 [43, 61]:=branch (takeCase row_4_3_2_1 (takeCase row_4_3_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_4_3_3_1:certified 512455525293595 501502025164800 [61]:=branch (takeCase (fun _ => quick 3452740728462539 (by decide)) (capEnd (by decide)))
private lemma row_4_3_3:certified 11917570355665 11397773299200 [43, 61]:=branch (takeCase row_4_3_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_4_3_4:certified 274104118180295 262149681932960 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_4_3_5:certified 6304394718146785 6029443580509440 [43, 61]:=branch (capEnd (by decide))
private lemma row_4_3:certified 979499495 896051360 [23, 43, 61]:=branch (takeCase row_4_3_1 (takeCase row_4_3_2 (takeCase row_4_3_3 (takeCase row_4_3_4 (takeCase row_4_3_5 (capEnd (by decide)))))))
private lemma row_4_4_1_1:certified 18405775010545 17978505181824 [61]:=branch (takeCase (fun _ => quick 1110300911357177 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))
private lemma row_4_4_1_2:certified 791448325453435 773484325208928 [61]:=branch (takeCase (fun _ => quick 30564877645672043 (by decide)) (capEnd (by decide)))
private lemma row_4_4_1:certified 428041279315 408602390496 [43, 61]:=branch (takeCase row_4_4_1_1 (takeCase row_4_4_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_4_4_2_1:certified 423332825242535 414254723564528 [61]:=branch (takeCase (fun _ => quick 4593774206627343 (by decide)) (capEnd (by decide)))
private lemma row_4_4_2:certified 9844949424245 9414880081012 [43, 61]:=branch (takeCase row_4_4_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_4_4_3:certified 226433836757635 216559266962880 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_4_4_4:certified 5207978245425605 4980880165245844 [43, 61]:=branch (capEnd (by decide))
private lemma row_4_4:certified 18610490405 17025099604 [23, 43, 61]:=branch (takeCase row_4_4_1 (takeCase row_4_4_2 (takeCase row_4_4_3 (takeCase row_4_4_4 (capEnd (by decide))))))
private lemma row_4_5_1_1:certified 349709725200355 341591729149440 [61]:=branch (takeCase (fun _ => quick 3892700577337667 (by decide)) (capEnd (by decide)))
private lemma row_4_5_1:certified 8132784306985 7763448389760 [43, 61]:=branch (takeCase row_4_5_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_4_5_2:certified 187054039060655 178882789980720 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_4_5_3:certified 4302242898395065 4114627646572800 [43, 61]:=branch (capEnd (by decide))
private lemma row_4_5:certified 353599317695 323477016240 [23, 43, 61]:=branch (takeCase row_4_5_1 (takeCase row_4_5_2 (takeCase row_4_5_3 (capEnd (by decide)))))
private lemma row_4_6_1:certified 154522901832715 147505522375776 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_4_6_2:certified 3554026742152445 3398773078075172 [43, 61]:=branch (capEnd (by decide))
private lemma row_4_6_3:certified 81742615069506235 78177926859161280 [43, 61]:=branch (capEnd (by decide))
private lemma row_4_6:certified 6718387036205 6146063432324 [23, 43, 61]:=branch (takeCase row_4_6_1 (takeCase row_4_6_2 (takeCase row_4_6_3 (capEnd (by decide)))))
private lemma row_4_7_1:certified 2935935134821585 2802604928110080 [43, 61]:=branch (capEnd (by decide))
private lemma row_4_7_2:certified 67526508100896455 64576688551869760 [43, 61]:=branch (capEnd (by decide))
private lemma row_4_7:certified 127649353687895 116775205337920 [23, 43, 61]:=branch (takeCase row_4_7_1 (takeCase row_4_7_2 (capEnd (by decide))))
private lemma row_4_8_1:certified 55782767561610115 53249493637061856 [43, 61]:=branch (capEnd (by decide))
private lemma row_4_8:certified 2425337720070005 2218728901544244 [23, 43, 61]:=branch (takeCase row_4_8_1 (capEnd (by decide)))
private lemma row_4_9:certified 46081416681330095 42155849129464400 [23, 43, 61]:=branch (capEnd (by decide))
private lemma row_4:certified 142805 123764 [19, 23, 43, 61]:=branch (takeCase row_4_1 (takeCase row_4_2 (takeCase row_4_3 (takeCase row_4_4 (takeCase row_4_5 (takeCase row_4_6 (takeCase row_4_7 (takeCase row_4_8 (takeCase row_4_9 (capEnd (by decide)))))))))))
private lemma row_5_1_1_1:certified 34884833815 33980728320 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))))
private lemma row_5_1_1_2:certified 1500047854045 1461943607040 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))
private lemma row_5_1_1_3:certified 64502057723935 62864347392000 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_5_1_1:certified 811275205 772289280 [43, 61]:=branch (takeCase row_5_1_1_1 (takeCase row_5_1_1_2 (takeCase row_5_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))
private lemma row_5_1_2_1:certified 802351177745 782972615040 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))
private lemma row_5_1_2_2:certified 34501100643035 33685617278880 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_5_1_2:certified 18659329715 17794832160 [43, 61]:=branch (takeCase row_5_1_2_1 (takeCase row_5_1_2_2 (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))
private lemma row_5_1_3_1:certified 18454077088135 18009786009600 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))
private lemma row_5_1_3_2:certified 793525314789805 774830111731200 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_5_1_3:certified 429164583445 409313318400 [43, 61]:=branch (takeCase row_5_1_3_1 (takeCase row_5_1_3_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_5_1_4_1:certified 424443773027105 414226494084480 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_5_1_4:certified 9870785419235 9414238501920 [43, 61]:=branch (takeCase row_5_1_4_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_5_1_5:certified 227028064642405 216527517722880 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_5_1_6:certified 5221645486775315 4980132939804960 [43, 61]:=branch (capEnd (by decide))
private lemma row_5_1:certified 35272835 32178720 [23, 43, 61]:=branch (takeCase row_5_1_1 (takeCase row_5_1_2 (takeCase row_5_1_3 (takeCase row_5_1_4 (takeCase row_5_1_5 (takeCase row_5_1_6 (capEnd (by decide))))))))
private lemma row_5_2_1_1:certified 662811842485 647332874496 [61]:=branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))
private lemma row_5_2_1_2:certified 28500909226855 27850025714112 [61]:=branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))
private lemma row_5_2_1_3:certified 1225539096754765 1197565817817600 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_5_2_1:certified 15414228895 14712110784 [43, 61]:=branch (takeCase row_5_2_1_1 (takeCase row_5_2_1_2 (takeCase row_5_2_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))
private lemma row_5_2_2_1:certified 15244672377155 14915628316512 [61]:=branch (takeCase (fun _ => quick 61 (by decide)) (takeCase (fun _ => quick 793 (by decide)) (capEnd (by decide))))
private lemma row_5_2_2_2:certified 655520912217665 641711009162664 [61]:=branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))
private lemma row_5_2_2:certified 354527264585 338991552648 [43, 61]:=branch (takeCase row_5_2_2_1 (takeCase row_5_2_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_5_2_3_1:certified 350627464674565 343086423482880 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_5_2_3:certified 8154127085455 7797418715520 [43, 61]:=branch (takeCase row_5_2_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_5_2_4:certified 187544922965465 179341243461576 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_5_2_5:certified 4313533228205695 4124849212620864 [43, 61]:=branch (capEnd (by decide))
private lemma row_5_2:certified 670183865 613004616 [23, 43, 61]:=branch (takeCase row_5_2_1 (takeCase row_5_2_2 (takeCase row_5_2_3 (takeCase row_5_2_4 (takeCase row_5_2_5 (capEnd (by decide)))))))
private lemma row_5_3_1_1:certified 12593425007215 12301023651840 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (takeCase (fun _ => quick 3965 (by decide)) (capEnd (by decide))))
private lemma row_5_3_1_2:certified 541517275310245 529223585748480 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_5_3_1:certified 292870349005 279568719360 [43, 61]:=branch (takeCase row_5_3_1_1 (takeCase row_5_3_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_5_3_2_1:certified 289648775165945 283436086644480 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_5_3_2:certified 6736018027115 6441729241920 [43, 61]:=branch (takeCase row_5_3_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_5_3_3:certified 154928414623645 148171421260800 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_5_3_4:certified 3563353536343835 3407954337695040 [43, 61]:=branch (capEnd (by decide))
private lemma row_5_3_5:certified 81957131335908205 78382961415682560 [43, 61]:=branch (capEnd (by decide))
private lemma row_5_3:certified 12733493435 11648696640 [23, 43, 61]:=branch (takeCase row_5_3_1 (takeCase row_5_3_2 (takeCase row_5_3_3 (takeCase row_5_3_4 (takeCase row_5_3_5 (capEnd (by decide)))))))
private lemma row_5_4_1_1:certified 239275075137085 233721148421376 [61]:=branch (takeCase (fun _ => quick 61 (by decide)) (capEnd (by decide)))
private lemma row_5_4_1:certified 5564536631095 5311844282304 [43, 61]:=branch (takeCase row_5_4_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_5_4_2:certified 127984342515185 122393745338088 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_5_4_3:certified 2943639877849255 2815277469621120 [43, 61]:=branch (capEnd (by decide))
private lemma row_5_4_4:certified 67703717190532865 64751603128130856 [43, 61]:=branch (capEnd (by decide))
private lemma row_5_4:certified 241936375265 221326845096 [23, 43, 61]:=branch (takeCase row_5_4_1 (takeCase row_5_4_2 (takeCase row_5_4_3 (takeCase row_5_4_4 (capEnd (by decide))))))
private lemma row_5_5_1:certified 105726195990805 100925079978240 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_5_5_2:certified 2431702507788515 2325482051165280 [43, 61]:=branch (capEnd (by decide))
private lemma row_5_5_3:certified 55929157679135845 53490292388467200 [43, 61]:=branch (capEnd (by decide))
private lemma row_5_5:certified 4596791130035 4205211665760 [23, 43, 61]:=branch (takeCase row_5_5_1 (takeCase row_5_5_2 (takeCase row_5_5_3 (capEnd (by decide)))))
private lemma row_5_6_1:certified 2008797723825295 1917576558201024 [43, 61]:=branch (capEnd (by decide))
private lemma row_5_6_2:certified 46202347647981785 44184159861881928 [43, 61]:=branch (capEnd (by decide))
private lemma row_5_6:certified 87339031470665 79899023258376 [23, 43, 61]:=branch (takeCase row_5_6_1 (takeCase row_5_6_2 (capEnd (by decide))))
private lemma row_5_7_1:certified 38167156752680605 36433954644433920 [43, 61]:=branch (capEnd (by decide))
private lemma row_5_7:certified 1659441597942635 1518081443518080 [23, 43, 61]:=branch (takeCase row_5_7_1 (capEnd (by decide)))
private lemma row_5_8:certified 31529390360910065 28843547428452456 [23, 43, 61]:=branch (capEnd (by decide))
private lemma row_5:certified 1856465 1608936 [19, 23, 43, 61]:=branch (takeCase row_5_1 (takeCase row_5_2 (takeCase row_5_3 (takeCase row_5_4 (takeCase row_5_5 (takeCase row_5_6 (takeCase row_5_7 (takeCase row_5_8 (capEnd (by decide))))))))))
private lemma row_6_1_1_1:certified 453502839595 441749552640 [61]:=branch (takeCase (fun _ => quick 1435998760379 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_6_1_1_2:certified 19500622102585 19005270526080 [61]:=branch (takeCase (fun _ => quick 121932363204785 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_6_1_1_3:certified 838526750411155 817236672384000 [61]:=branch (takeCase (fun _ => quick 3349822754469011 (by decide)) (capEnd (by decide)))
private lemma row_6_1_1:certified 10546577665 10039762560 [43, 61]:=branch (takeCase row_6_1_1_1 (takeCase row_6_1_1_2 (takeCase row_6_1_1_3 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))))
private lemma row_6_1_2_1:certified 10430565310685 10178645942080 [61]:=branch (takeCase (fun _ => quick 44519085359613 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_6_1_2_2:certified 448514308359455 437913108371760 [61]:=branch (takeCase (fun _ => quick 1153316150417239 (by decide)) (capEnd (by decide)))
private lemma row_6_1_2:certified 242571286295 231332862320 [43, 61]:=branch (takeCase row_6_1_2_1 (takeCase row_6_1_2_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_6_1_3_1:certified 239903002145755 234127262899200 [61]:=branch (takeCase (fun _ => quick 333375820235531 (by decide)) (capEnd (by decide)))
private lemma row_6_1_3:certified 5579139584785 5321074156800 [43, 61]:=branch (takeCase row_6_1_3_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_6_1_4:certified 128320210450055 122385123929840 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_6_1_5:certified 2951364840351265 2814858268709760 [43, 61]:=branch (capEnd (by decide))
private lemma row_6_1_6:certified 67881391328079095 64741740598647920 [43, 61]:=branch (capEnd (by decide))
private lemma row_6_1:certified 458546855 418323440 [23, 43, 61]:=branch (takeCase row_6_1_1 (takeCase row_6_1_2 (takeCase row_6_1_3 (takeCase row_6_1_4 (takeCase row_6_1_5 (takeCase row_6_1_6 (capEnd (by decide))))))))
private lemma row_6_2_1_1:certified 8616553952305 8415328977792 [61]:=branch (takeCase (fun _ => quick 403190645647289 (by decide)) (takeCase (fun _ => quick 13 (by decide)) (capEnd (by decide))))
private lemma row_6_2_1_2:certified 370511819949115 362050403521824 [61]:=branch (takeCase (fun _ => quick 16958818718844779 (by decide)) (capEnd (by decide)))
private lemma row_6_2_1:certified 200384975635 191257476768 [43, 61]:=branch (takeCase row_6_2_1_1 (takeCase row_6_2_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_6_2_2_1:certified 198180740903015 193903205196624 [61]:=branch (takeCase (fun _ => quick 2564844011584783 (by decide)) (capEnd (by decide)))
private lemma row_6_2_2:certified 4608854439605 4406891027196 [43, 61]:=branch (takeCase row_6_2_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_6_2_3:certified 106003652110915 101366462687040 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_6_2_4:certified 2438083998551045 2331436610863452 [43, 61]:=branch (capEnd (by decide))
private lemma row_6_2_5:certified 56075931966674035 53623050018920928 [43, 61]:=branch (capEnd (by decide))
private lemma row_6_2:certified 8712390245 7969061532 [23, 43, 61]:=branch (takeCase row_6_2_1 (takeCase row_6_2_2 (takeCase row_6_2_3 (takeCase row_6_2_4 (takeCase row_6_2_5 (capEnd (by decide)))))))
private lemma row_6_3_1_1:certified 163714525093795 159913338055680 [61]:=branch (takeCase (fun _ => quick 720707726926211 (by decide)) (capEnd (by decide)))
private lemma row_6_3_1:certified 3807314537065 3634394046720 [43, 61]:=branch (takeCase row_6_3_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_6_3_2:certified 87568234352495 83742496159840 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_6_3_3:certified 2014069390107385 1926228844761600 [43, 61]:=branch (capEnd (by decide))
private lemma row_6_3_4:certified 46323595972469855 44303414862602080 [43, 61]:=branch (capEnd (by decide))
private lemma row_6_3:certified 165535414655 151433085280 [23, 43, 61]:=branch (takeCase row_6_3_1 (takeCase row_6_3_2 (takeCase row_6_3_3 (takeCase row_6_3_4 (capEnd (by decide))))))
private lemma row_6_4_1:certified 72338976204235 69053988875808 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_6_4_2:certified 1663796452697405 1591118993680076 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_6_4_3:certified 38267318412040315 36598614104178240 [43, 61]:=branch (capEnd (by decide))
private lemma row_6_4:certified 3145172878445 2877249536492 [23, 43, 61]:=branch (takeCase row_6_4_1 (takeCase row_6_4_2 (takeCase row_6_4_3 (capEnd (by decide)))))
private lemma row_6_5_1:certified 1374440547880465 1312026290628480 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_6_5_2:certified 31612132601250695 30231272446564560 [43, 61]:=branch (capEnd (by decide))
private lemma row_6_5:certified 59758284690455 54667762109520 [23, 43, 61]:=branch (takeCase row_6_5_1 (takeCase row_6_5_2 (capEnd (by decide))))
private lemma row_6_6_1:certified 26114370409728835 24928500023929248 [43, 61]:=branch (capEnd (by decide))
private lemma row_6_6:certified 1135407409118645 1038687500997052 [23, 43, 61]:=branch (takeCase row_6_6_1 (capEnd (by decide)))
private lemma row_6_7:certified 21572740773254255 19735062539860160 [23, 43, 61]:=branch (capEnd (by decide))
private lemma row_6:certified 24134045 20916172 [19, 23, 43, 61]:=branch (takeCase row_6_1 (takeCase row_6_2 (takeCase row_6_3 (takeCase row_6_4 (takeCase row_6_5 (takeCase row_6_6 (takeCase row_6_7 (capEnd (by decide)))))))))
private lemma row_7_1_1_1:certified 5895536914735 5742744268800 [61]:=branch (takeCase (fun _ => quick 50240788025063 (by decide)) (takeCase (fun _ => quick 65 (by decide)) (capEnd (by decide))))
private lemma row_7_1_1_2:certified 253508087333605 247068520473600 [61]:=branch (takeCase (fun _ => quick 917301220366901 (by decide)) (capEnd (by decide)))
private lemma row_7_1_1:certified 137105509645 130516915200 [43, 61]:=branch (takeCase row_7_1_1_1 (takeCase row_7_1_1_2 (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))))
private lemma row_7_1_2_1:certified 135597349038905 132322399193600 [61]:=branch (takeCase (fun _ => quick 1531522956367281 (by decide)) (capEnd (by decide)))
private lemma row_7_1_2:certified 3153426721835 3007327254400 [43, 61]:=branch (takeCase row_7_1_2_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_7_1_3:certified 72528814602205 69173965056000 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_7_1_4:certified 1668162735850715 1591006634492800 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_7_1_5:certified 38367742924566445 36593158031539200 [43, 61]:=branch (capEnd (by decide))
private lemma row_7_1:certified 5961109115 5438204800 [23, 43, 61]:=branch (takeCase row_7_1_1 (takeCase row_7_1_2 (takeCase row_7_1_3 (takeCase row_7_1_4 (takeCase row_7_1_5 (capEnd (by decide)))))))
private lemma row_7_2_1_1:certified 112015201379965 109399278320640 [61]:=branch (takeCase (fun _ => quick 1021135060557917 (by decide)) (capEnd (by decide)))
private lemma row_7_2_1:certified 2605004683255 2486347234560 [43, 61]:=branch (takeCase row_7_2_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_7_2_2:certified 59915107714865 57289584196320 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_7_2_3:certified 1378047477441895 1317764034316800 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_7_2_4:certified 31695091981163585 30308676387087840 [43, 61]:=branch (capEnd (by decide))
private lemma row_7_2:certified 113261073185 103597801440 [23, 43, 61]:=branch (takeCase row_7_2_1 (takeCase row_7_2_2 (takeCase row_7_2_3 (takeCase row_7_2_4 (capEnd (by decide))))))
private lemma row_7_3_1:certified 49495088981845 47247123302400 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_7_3_2:certified 1138387046582435 1088652466092800 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_7_3_3:certified 26182902071396005 25040975350272000 [43, 61]:=branch (capEnd (by decide))
private lemma row_7_3:certified 2151960390515 1968630137600 [23, 43, 61]:=branch (takeCase row_7_3_1 (takeCase row_7_3_2 (takeCase row_7_3_3 (capEnd (by decide)))))
private lemma row_7_4_1:certified 940406690655055 897701868591360 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_7_4_2:certified 21629353885066265 20684547222125920 [43, 61]:=branch (capEnd (by decide))
private lemma row_7_4:certified 40887247419785 37404244524640 [23, 43, 61]:=branch (takeCase row_7_4_1 (takeCase row_7_4_2 (capEnd (by decide))))
private lemma row_7_5_1:certified 17867727122446045 17056342029081600 [43, 61]:=branch (capEnd (by decide))
private lemma row_7_5:certified 776857700975915 710680917878400 [23, 43, 61]:=branch (takeCase row_7_5_1 (capEnd (by decide)))
private lemma row_7_6:certified 14760296318542385 13502937711599840 [23, 43, 61]:=branch (capEnd (by decide))
private lemma row_7:certified 313742585 271910240 [19, 23, 43, 61]:=branch (takeCase row_7_1 (takeCase row_7_2 (takeCase row_7_3 (takeCase row_7_4 (takeCase row_7_5 (takeCase row_7_6 (capEnd (by decide))))))))
private lemma row_8_1_1_1:certified 76641979891555 74655675578880 [61]:=branch (takeCase (fun _ => quick 305 (by decide)) (capEnd (by decide)))
private lemma row_8_1_1:certified 1782371625385 1696719899520 [43, 61]:=branch (takeCase row_8_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_8_1_2:certified 40994547383855 39095254351440 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_8_1_3:certified 942874589828665 899261546745600 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_8_1_4:certified 21686115566059295 20683086271811280 [43, 61]:=branch (capEnd (by decide))
private lemma row_8_1:certified 77494418495 70696662480 [23, 43, 61]:=branch (takeCase row_8_1_1 (takeCase row_8_1_2 (takeCase row_8_1_3 (takeCase row_8_1_4 (capEnd (by decide))))))
private lemma row_8_2_1:certified 33865060882315 32322514085856 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_8_2_2:certified 778896400293245 744764595394932 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_8_2_3:certified 17914617206744635 17130932465503680 [43, 61]:=branch (capEnd (by decide))
private lemma row_8_2:certified 1472393951405 1346771420244 [23, 43, 61]:=branch (takeCase row_8_2_1 (takeCase row_8_2_2 (takeCase row_8_2_3 (capEnd (by decide)))))
private lemma row_8_3_1:certified 643436156763985 614212603626240 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_8_3_2:certified 14799031605571655 14152482075221280 [43, 61]:=branch (capEnd (by decide))
private lemma row_8_3:certified 27975485076695 25592191817760 [23, 43, 61]:=branch (takeCase row_8_3_1 (takeCase row_8_3_2 (capEnd (by decide))))
private lemma row_8_4_1:certified 12225286978515715 11670124304893536 [43, 61]:=branch (capEnd (by decide))
private lemma row_8_4:certified 531534216457205 486255179370564 [23, 43, 61]:=branch (takeCase row_8_4_1 (capEnd (by decide)))
private lemma row_8_5:certified 10099150112686895 9238851942873840 [23, 43, 61]:=branch (capEnd (by decide))
private lemma row_8:certified 4078653605 3534833124 [19, 23, 43, 61]:=branch (takeCase row_8_1 (takeCase row_8_2 (takeCase row_8_3 (takeCase row_8_4 (takeCase row_8_5 (capEnd (by decide)))))))
private lemma row_9_1_1_1:certified 996345738590215 970523782609920 [61]:=branch (takeCase (fun _ => quick 6004085836647695 (by decide)) (capEnd (by decide)))
private lemma row_9_1_1:certified 23170831130005 22057358695680 [43, 61]:=branch (takeCase row_9_1_1_1 (takeCase (branch (capEnd (by decide))) (capEnd (by decide))))
private lemma row_9_1_2:certified 532929115990115 508238306612960 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_9_1_3:certified 12257369667772645 11690400108710400 [43, 61]:=branch (capEnd (by decide))
private lemma row_9_1:certified 1007427440435 919056612320 [23, 43, 61]:=branch (takeCase row_9_1_1 (takeCase row_9_1_2 (takeCase row_9_1_3 (capEnd (by decide)))))
private lemma row_9_2_1:certified 440245791470095 420192683152704 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_9_2_2:certified 10125653203812185 9681939740976888 [43, 61]:=branch (capEnd (by decide))
private lemma row_9_2:certified 19141121368265 17508028464696 [23, 43, 61]:=branch (takeCase row_9_2_1 (takeCase row_9_2_2 (capEnd (by decide))))
private lemma row_9_3_1:certified 8364670037931805 7984763847836160 [43, 61]:=branch (capEnd (by decide))
private lemma row_9_3:certified 363681305997035 332698493659840 [23, 43, 61]:=branch (takeCase row_9_3_1 (capEnd (by decide)))
private lemma row_9_4:certified 6909944813943665 6321317332367576 [23, 43, 61]:=branch (capEnd (by decide))
private lemma row_9:certified 53022496865 45952830616 [19, 23, 43, 61]:=branch (takeCase row_9_1 (takeCase row_9_2 (takeCase row_9_3 (takeCase row_9_4 (capEnd (by decide))))))
private lemma row_10_1_1:certified 301220804690065 286745663045760 [43, 61]:=branch (takeCase (branch (capEnd (by decide))) (capEnd (by decide)))
private lemma row_10_1_2:certified 6928078507871495 6607097986012720 [43, 61]:=branch (capEnd (by decide))
private lemma row_10_1:certified 13096556725655 11947735960240 [23, 43, 61]:=branch (takeCase row_10_1_1 (takeCase row_10_1_2 (capEnd (by decide))))
private lemma row_10_2_1:certified 5723195289111235 5462504881021728 [43, 61]:=branch (capEnd (by decide))
private lemma row_10_2:certified 248834577787445 227604370042572 [23, 43, 61]:=branch (takeCase row_10_2_1 (capEnd (by decide)))
private lemma row_10_3:certified 4727856977961455 4325080417606880 [23, 43, 61]:=branch (capEnd (by decide))
private lemma row_10:certified 689292459245 597386798012 [19, 23, 43, 61]:=branch (takeCase row_10_1 (takeCase row_10_2 (takeCase row_10_3 (capEnd (by decide)))))
private lemma row_11_1_1:certified 3915870460970845 3727693619596800 [43, 61]:=branch (capEnd (by decide))
private lemma row_11_1:certified 170255237433515 155320567483200 [23, 43, 61]:=branch (takeCase row_11_1_1 (capEnd (by decide)))
private lemma row_11_2_1:certified 74401538758446055 71012563453319040 [43, 61]:=branch (capEnd (by decide))
private lemma row_11_2:certified 3234849511236785 2958856810554960 [23, 43, 61]:=branch (takeCase row_11_2_1 (capEnd (by decide)))
private lemma row_11_3:certified 61462140713498915 56226045428918400 [23, 43, 61]:=branch (capEnd (by decide))
private lemma row_11:certified 8960801970185 7766028374160 [19, 23, 43, 61]:=branch (takeCase row_11_1 (takeCase row_11_2 (takeCase row_11_3 (capEnd (by decide)))))
private lemma row_12_1_1:certified 50906315992620985 48460017054760320 [43, 61]:=branch (capEnd (by decide))
private lemma row_12_1:certified 2213318086635695 2019167377281680 [23, 43, 61]:=branch (takeCase row_12_1_1 (capEnd (by decide)))
private lemma row_12_2:certified 42053043646078205 38465138537216004 [23, 43, 61]:=branch (capEnd (by decide))
private lemma row_12:certified 116490425612405 100958368864084 [19, 23, 43, 61]:=branch (takeCase row_12_1 (takeCase row_12_2 (capEnd (by decide))))
private lemma row_13_1:certified 28773135126264035 26249175904661920 [23, 43, 61]:=branch (capEnd (by decide))
private lemma row_13:certified 1514375532961265 1312458795233096 [19, 23, 43, 61]:=branch (takeCase row_13_1 (capEnd (by decide)))
private lemma row_14:certified 19686881928496445 17061964338030252 [19, 23, 43, 61]:=branch (capEnd (by decide))
private lemma row:certified 5 4 [13, 19, 23, 43, 61]:=branch (takeCase row_1 (takeCase row_2 (takeCase row_3 (takeCase row_4 (takeCase row_5 (takeCase row_6 (takeCase row_7 (takeCase row_8 (takeCase row_9 (takeCase row_10 (takeCase row_11 (takeCase row_12 (takeCase row_13 (takeCase row_14 (capEnd (by decide))))))))))))))))
private lemma sig_def {n d z:ℕ} (hn:0 < n) (hz:1 < z)
   (hd:d*z ∣ n) (h:∀ k ∈ n.properDivisors, k.Deficient):sig d < 2*d:=by
 have hp:0 < d:=Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_right d z) hd) hn
 have hlt:d < n:=lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_left hz hp)
   (Nat.le_of_dvd hn hd)
 have hh:=h d (Nat.mem_properDivisors.mpr ⟨dvd_trans (dvd_mul_right d z) hd, hlt⟩)
 unfold Nat.Deficient at hh
 unfold sig
 rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
 omega
private def testChain (B K L S:ℕ):ℕ → ℕ → List ℕ → Bool
 | _,u,[] => decide (S ≤ u)
 | p,u,d::ds => decide (p < d ∧ d ∣ B ∧ (d ≤ K ∨ d+2*L ≤ u)) && testChain B K L S d (u+d) ds
private lemma chain {B K L S M v:ℕ} {z:Finset ℕ}
   (includeCoin:∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
   (dvd:v ∣ M) (pos:0 < v) (init:K*v+2*L ≤ wt z)
   (ds:List ℕ) (cert:testChain B K L S 0 0 ds):S*v ≤ wt z:=by
 suffices ∀ ds p u, testChain B K L S p u ds →
     ∀ t ⊆ z, wt t = u*v → (∀ a ∈ t, a ≤ p*v) → S*v ≤ wt z by
   exact this ds 0 0 cert ∅ (empty_subset _) (by simp [wt]) (by simp)
 intro xs
 induction xs with
 | nil =>
   intro p u h t sub e _
   have le:S ≤ u:=by simpa [testChain] using h
   exact (Nat.mul_le_mul_right _ le).trans (e ▸ (show wt t ≤ wt z from sum_le_sum_of_subset sub))
 | cons d ds ih =>
   intro p u h t sub e small
   simp only [testChain, Bool.and_eq_true, decide_eq_true_eq] at h
   obtain ⟨⟨lt,div,grow⟩,rest⟩:=h
   have w:wt t ≤ wt z:=sum_le_sum_of_subset sub
   have bound:d*v+2*L ≤ wt z:=by
     rcases grow with a|a
     · have:=Nat.mul_le_mul_right v a; omega
     · have a1:=Nat.mul_le_mul_right v a
       rw [add_mul] at a1
       have a2:=Nat.mul_le_mul_left (2*L) (show 1 ≤ v from pos)
       rw [mul_one] at a2
       omega
   have mem:=includeCoin _ (Nat.mul_dvd_mul div dvd) bound
   have no:d*v ∉ t:=fun h => (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_right lt pos)) (small _ h)
   refine ih _ _ rest (insert (d*v) t) (insert_subset mem sub) ?_ ?_
   · rw [show wt (insert (d*v) t) = d*v+wt t from sum_insert no,e,add_mul,add_comm]
   · intro a ha
     rcases mem_insert.mp ha with rfl | hh
     · exact le_rfl
     · exact (small _ hh).trans (Nat.mul_le_mul_right _ lt.le)
private def bounded (W v:ℕ):=∀ p:ℕ, p.Prime → p ∣ v → p ≤ W
private lemma bound_prod {W x y:ℕ} (hx:bounded W x) (hy:bounded W y) :
   bounded W (x*y):=by
 intro p hp hd
 exact (hp.dvd_mul.mp hd).elim (hx p hp) (hy p hp)
private lemma bound_pwr {W x:ℕ} (hx:x.Prime) (hl:x ≤ W) (e:ℕ) :
   bounded W (x^e):=by
 intro p hp hd
 rw [(Nat.prime_dvd_prime_iff_eq hp hx).mp (hp.dvd_of_dvd_pow hd)]
 exact hl
private lemma extendChain {B K L S M W p:ℕ} {z:Finset ℕ}
   (includeCoin:∀ x, x ∣ B*M → x+2*L ≤ wt z → x ∈ z)
   (init:K+2*L ≤ wt z) (step:K*W+2*L ≤ S)
   (ds:List ℕ) (cert:testChain B K L S 0 0 ds)
   (mx:bounded (W*p) M) (small:M < W*W)
   (dp:p ∣ M) (pp:0 < p) (pw:p ≤ W) (hp:0 < M):S*M ≤ wt z:=by
 have first:S*1 ≤ wt z:=chain includeCoin (one_dvd _) (by decide) (by simpa using init) ds cert
 have second:S*p ≤ wt z:=by
   apply chain includeCoin dp pp _ ds cert
   have h:=Nat.mul_le_mul_left K pw
   omega
 suffices ∀ v, v ∣ M → S*v ≤ wt z from this M (dvd_refl _)
 intro v
 induction v using Nat.strong_induction_on with
 | h v ih =>
   intro hv
   have vp:=Nat.pos_of_dvd_of_pos hv hp
   refine chain includeCoin hv vp ?_ ds cert
   by_cases little:v ≤ W*p
   · have b:=Nat.mul_le_mul_right p step
     rw [add_mul,mul_assoc] at b
     have l:=Nat.mul_le_mul_left K little
     have a:=Nat.mul_le_mul_left (2*L) (show 1 ≤ p from pp)
     rw [mul_one] at a
     omega
   have pick:∃ x, x.Prime ∧ x ∣ v ∧ x ≤ W:=by
     have wp:1 ≤ W*p:=Nat.mul_pos (by omega) pp
     obtain ⟨x,X,d⟩:=Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
     by_cases ok:x ≤ W
     · exact ⟨x,X,d,ok⟩
     have ux:=mx x X (dvd_trans d hv)
     obtain ⟨u,rfl⟩:=d
     have un:u ≠ 1:=by intro e; rw [e,mul_one] at little; exact little ux
     have us:u < W:=by
       by_contra! high
       exact small.not_ge (le_trans (Nat.mul_le_mul (by omega:W ≤ x) high) (Nat.le_of_dvd hp hv))
     obtain ⟨y,Y,dy⟩:=Nat.exists_prime_and_dvd un
     exact ⟨y,Y,dvd_mul_of_dvd_right dy _,(Nat.le_of_dvd (Nat.pos_of_mul_pos_left vp) dy).trans us.le⟩
   obtain ⟨x,X,dx,lim⟩:=pick
   obtain ⟨u,rfl⟩:=dx
   have up:=Nat.pos_of_mul_pos_left vp
   have ul:u < x*u:=by simpa using Nat.mul_lt_mul_of_pos_right X.one_lt up
   have sm:=ih u ul (dvd_trans (dvd_mul_left _ _) hv)
   have t:=Nat.mul_le_mul_right u ((Nat.add_le_add_right (Nat.mul_le_mul_left K lim) (2*L)).trans step)
   rw [add_mul,mul_assoc] at t
   have extra:=Nat.mul_le_mul_left (2*L) (show 1 ≤ u from up)
   rw [mul_one] at extra
   omega
private lemma concludeBand {B K L S M W A p:ℕ}
   (rel:B*M = A*5) (cop:A.Coprime 5) (d3:3 ∣ A)
   (mx:bounded (W*p) M) (smallM:M < W*W) (dp:p ∣ M) (pp:0 < p) (pw:p ≤ W) (step:K*W+2*L ≤ S)
   (ds:List ℕ) (cert:testChain B K L S 0 0 ds)
   (b:Finset ℕ) (sb:∀ d ∈ b, d ∣ B) (hb:band b L) (wi:K+2*L ≤ wt b)
   (cap:2*B+5*L ≤ 5*S)
   (small:∀ E:ℕ, 0 < E → 6 ∣ E → E < L → 2*A*5+E = sig (A*5) → hits b E)
   (hw:(B*M).Weird) (defi:∀ d ∈ (B*M).properDivisors, d.Deficient):False:=by
 have np:=hw.1.pos
 have mp:=Nat.pos_of_mul_pos_left np
 have sub:b ⊆ (B*M).divisors:=by
   intro d hd
   exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (sb _ hd) M,np.ne'⟩
 classical
 let family:=(B*M).divisors.powerset.filter (fun u => band u L)
 have hmc:b ∈ family:=mem_filter.mpr ⟨mem_powerset.mpr sub,hb⟩
 obtain ⟨z,hz,maxz⟩:=exists_max_image family wt ⟨b,hmc⟩
 obtain ⟨hz',bz⟩:=mem_filter.mp hz
 have hsub:=mem_powerset.mp hz'
 have closed (x) (hx:x ∣ B*M) (bound:x + 2*L ≤ wt z):x ∈ z:=by
   by_contra hnz
   have hxi:x ∈ (B*M).divisors:=Nat.mem_divisors.mpr ⟨hx,np.ne'⟩
   have hh:=maxz (insert x z) (mem_filter.mpr ⟨mem_powerset.mpr
     (insert_subset hxi hsub),add_band hnz bz (by omega)⟩)
   have pos:=Nat.pos_of_dvd_of_pos hx np
   rw [show wt (insert x z) = x + wt z from sum_insert hnz] at hh
   omega
 have full:=extendChain closed (wi.trans (maxz b hmc)) step ds cert mx smallM dp pp pw mp
 have abundant:B*M < wt (B*M).properDivisors:=hw.1
 obtain ⟨E,hE⟩:=Nat.exists_eq_add_of_le abundant.le
 have he:2*A*5+E = sig (A*5):=by
   unfold sig; rw [mul_assoc,Nat.sum_divisors_eq_sum_properDivisors_add_self,← rel]
   unfold wt at hE
   omega
 have val:=he
 rw [sig_mul cop,show sig 5 = 6 by decide] at val
 have defA:=sig_def np (by decide:1 < 5) (show A*5 ∣ B*M by rw [rel]) defi
 have h6:6 ∣ E:=by omega
 have hcap:=Nat.mul_le_mul_right M cap
 rw [add_mul,mul_assoc,mul_assoc,mul_assoc] at hcap
 have lm:=Nat.mul_le_mul_left L (show 1 ≤ M from mp)
 rw [mul_one] at lm
 have rep:∃ w ⊆ (B*M).divisors, wt w = E:=by
   by_cases big:L ≤ E
   · obtain ⟨w,hw',e⟩:=bz E big (by omega)
     exact ⟨w,hw'.trans hsub,e⟩
   · obtain ⟨w,hw',e⟩:=small E (by omega) h6 (by omega) he
     exact ⟨w,hw'.trans sub,e⟩
 obtain ⟨w,hw',e⟩:=rep
 have sp:w ⊆ (B*M).properDivisors:=by
   intro x hx
   apply Nat.mem_properDivisors.mpr
   have le:x ≤ wt w:=single_le_sum (f:=fun i => i) (fun i _ => Nat.zero_le _) hx
   exact ⟨(Nat.mem_divisors.mp (hw' hx)).1,by omega⟩
 apply hw.2
 refine ⟨np,(B*M).properDivisors \ w,sdiff_subset,?_⟩
 have eq:=sum_sdiff (f:=fun i => i) sp
 unfold wt at e hE
 omega
private def start:Finset ℕ:={1,3,5,13,15,19,23,39,43}
private lemma initial:band start 31:=by
 intro i lo hi
 change i+31 ≤ 161 at hi
 have u:i ≤ 130:=by omega
 interval_cases i
 · exact ⟨{3,5,23},by decide,by decide⟩
 · exact ⟨{13,19},by decide,by decide⟩
 · exact ⟨{1,13,19},by decide,by decide⟩
 · exact ⟨{15,19},by decide,by decide⟩
 · exact ⟨{1,15,19},by decide,by decide⟩
 · exact ⟨{13,23},by decide,by decide⟩
 · exact ⟨{1,13,23},by decide,by decide⟩
 · exact ⟨{15,23},by decide,by decide⟩
 · exact ⟨{39},by decide,by decide⟩
 · exact ⟨{1,39},by decide,by decide⟩
 · exact ⟨{3,15,23},by decide,by decide⟩
 · exact ⟨{3,39},by decide,by decide⟩
 · exact ⟨{43},by decide,by decide⟩
 · exact ⟨{1,43},by decide,by decide⟩
 · exact ⟨{1,5,39},by decide,by decide⟩
 · exact ⟨{3,43},by decide,by decide⟩
 · exact ⟨{1,3,43},by decide,by decide⟩
 · exact ⟨{5,43},by decide,by decide⟩
 · exact ⟨{1,5,43},by decide,by decide⟩
 · exact ⟨{3,5,19,23},by decide,by decide⟩
 · exact ⟨{3,5,43},by decide,by decide⟩
 · exact ⟨{13,39},by decide,by decide⟩
 · exact ⟨{1,13,39},by decide,by decide⟩
 · exact ⟨{15,39},by decide,by decide⟩
 · exact ⟨{1,15,39},by decide,by decide⟩
 · exact ⟨{13,43},by decide,by decide⟩
 · exact ⟨{1,13,43},by decide,by decide⟩
 · exact ⟨{15,43},by decide,by decide⟩
 · exact ⟨{1,15,43},by decide,by decide⟩
 · exact ⟨{1,3,13,43},by decide,by decide⟩
 · exact ⟨{3,15,43},by decide,by decide⟩
 · exact ⟨{19,43},by decide,by decide⟩
 · exact ⟨{1,19,43},by decide,by decide⟩
 · exact ⟨{1,5,15,43},by decide,by decide⟩
 · exact ⟨{3,19,43},by decide,by decide⟩
 · exact ⟨{23,43},by decide,by decide⟩
 · exact ⟨{1,23,43},by decide,by decide⟩
 · exact ⟨{1,5,19,43},by decide,by decide⟩
 · exact ⟨{3,23,43},by decide,by decide⟩
 · exact ⟨{1,3,23,43},by decide,by decide⟩
 · exact ⟨{5,23,43},by decide,by decide⟩
 · exact ⟨{1,5,23,43},by decide,by decide⟩
 · exact ⟨{15,19,39},by decide,by decide⟩
 · exact ⟨{1,15,19,39},by decide,by decide⟩
 · exact ⟨{13,19,43},by decide,by decide⟩
 · exact ⟨{1,13,19,43},by decide,by decide⟩
 · exact ⟨{15,19,43},by decide,by decide⟩
 · exact ⟨{1,15,19,43},by decide,by decide⟩
 · exact ⟨{13,23,43},by decide,by decide⟩
 · exact ⟨{1,13,23,43},by decide,by decide⟩
 · exact ⟨{15,23,43},by decide,by decide⟩
 · exact ⟨{39,43},by decide,by decide⟩
 · exact ⟨{1,39,43},by decide,by decide⟩
 · exact ⟨{3,15,23,43},by decide,by decide⟩
 · exact ⟨{3,39,43},by decide,by decide⟩
 · exact ⟨{1,3,39,43},by decide,by decide⟩
 · exact ⟨{5,39,43},by decide,by decide⟩
 · exact ⟨{1,5,39,43},by decide,by decide⟩
 · exact ⟨{1,3,19,23,43},by decide,by decide⟩
 · exact ⟨{3,5,39,43},by decide,by decide⟩
 · exact ⟨{1,3,5,39,43},by decide,by decide⟩
 · exact ⟨{1,5,13,15,19,39},by decide,by decide⟩
 · exact ⟨{3,5,19,23,43},by decide,by decide⟩
 · exact ⟨{13,15,23,43},by decide,by decide⟩
 · exact ⟨{13,39,43},by decide,by decide⟩
 · exact ⟨{1,13,39,43},by decide,by decide⟩
 · exact ⟨{15,39,43},by decide,by decide⟩
 · exact ⟨{1,15,39,43},by decide,by decide⟩
 · exact ⟨{1,3,13,39,43},by decide,by decide⟩
 · exact ⟨{3,15,39,43},by decide,by decide⟩
 · exact ⟨{19,39,43},by decide,by decide⟩
 · exact ⟨{1,19,39,43},by decide,by decide⟩
 · exact ⟨{1,5,15,39,43},by decide,by decide⟩
 · exact ⟨{3,19,39,43},by decide,by decide⟩
 · exact ⟨{23,39,43},by decide,by decide⟩
 · exact ⟨{1,23,39,43},by decide,by decide⟩
 · exact ⟨{1,5,19,39,43},by decide,by decide⟩
 · exact ⟨{3,23,39,43},by decide,by decide⟩
 · exact ⟨{1,3,23,39,43},by decide,by decide⟩
 · exact ⟨{5,23,39,43},by decide,by decide⟩
 · exact ⟨{1,5,23,39,43},by decide,by decide⟩
 · exact ⟨{3,13,15,19,23,39},by decide,by decide⟩
 · exact ⟨{3,5,23,39,43},by decide,by decide⟩
 · exact ⟨{13,19,39,43},by decide,by decide⟩
 · exact ⟨{1,13,19,39,43},by decide,by decide⟩
 · exact ⟨{15,19,39,43},by decide,by decide⟩
 · exact ⟨{1,15,19,39,43},by decide,by decide⟩
 · exact ⟨{13,23,39,43},by decide,by decide⟩
 · exact ⟨{1,13,23,39,43},by decide,by decide⟩
 · exact ⟨{15,23,39,43},by decide,by decide⟩
 · exact ⟨{1,15,23,39,43},by decide,by decide⟩
 · exact ⟨{1,3,13,23,39,43},by decide,by decide⟩
 · exact ⟨{3,15,23,39,43},by decide,by decide⟩
 · exact ⟨{19,23,39,43},by decide,by decide⟩
 · exact ⟨{1,19,23,39,43},by decide,by decide⟩
 · exact ⟨{1,5,15,23,39,43},by decide,by decide⟩
 · exact ⟨{3,19,23,39,43},by decide,by decide⟩
 · exact ⟨{1,3,19,23,39,43},by decide,by decide⟩
 · exact ⟨{5,19,23,39,43},by decide,by decide⟩
 · exact ⟨{1,5,19,23,39,43},by decide,by decide⟩
private def coinsK:List ℕ:=[1, 3, 5, 13, 15, 19, 23, 39, 43, 57, 61, 65, 69, 95, 115, 129, 183, 195, 215, 247, 285, 299, 305, 345, 437, 559, 645, 741, 793, 817, 897, 915, 989, 1159, 1235, 1311, 1403, 1495, 1677, 2185, 2379, 2451, 2623, 2795, 2967, 3477, 3705, 3965, 4085, 4209, 4485, 4945, 5681, 5795, 6555, 7015, 7869, 8385, 10621, 11895, 12255, 12857, 13115, 14835, 15067, 17043, 17385, 18239, 18791, 21045, 26657, 28405, 31863, 34099, 38571, 39345, 45201, 49837, 53105, 54717, 56373, 60329, 64285, 75335, 79971, 85215, 91195, 93955, 102297, 133285, 149511, 159315, 170495, 180987, 192855, 226005, 244283, 249185, 273585, 281865, 301645, 346541, 399855, 511485, 647881, 732849, 747555, 784277, 904935, 1039623, 1146251, 1221415, 1732705, 1943643, 2352831, 3239405, 3438753, 3664245, 3921385, 5198115, 5731255, 9718215, 11764155, 14901263, 17193765, 44703789, 74506315]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certK:testChain 223518945 39 31 216452895 0 0 coinsK:=by decide
private lemma smallB {A E:ℕ} (hE:0 < E) (h6:6 ∣ E) (lo:E < 50)
   (he:2*A*5+E = sig (A*5)) (ho:Odd A) (mult:12 ∣ sig (A*5))
   (ne:sig (A*5) ≠ 2*(A*5)+30):E=6 ∨ E=18 ∨ E=42:=by
 obtain ⟨v,hv⟩:=ho
 omega
set_option maxHeartbeats 1300000 in
private lemma boxK (p q:ℕ) (P:p.Prime) (Q:q.Prime)
   (hp:63 ≤ p) (hq:p+2 ≤ q)
   (d e f g h a b:ℕ) (hd:0 < d) (he:0 < e) (hf:0 < f) (hg:0 < g) (hh:0 < h)
   (ha:0 < a) (hb:0 < b) :
   let n:=15*13^d*19^e*23^f*43^g*61^h*p^a*q^b
   n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False:=by
 intro n top hw defi
 let N:=5*13^d*19^e*23^f*43^g*61^h
 let D:=4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 43 g*geomSum 61 h
 let m:=p^a*q^b
 have em:n = 3*N*m:=by unfold n N m; ring
 rw [em] at top hw defi
 have vl:223518945 ≤ 3*N:=Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
   (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
     (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 43)) (Nat.le_self_pow hh.ne' 61))
 have pm:p ≤ q^b:=(show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
 have ml:63^2 ≤ m:=by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
 have ah:a ≤ 6:=by
   by_contra! high
   have low:63^8 ≤ m:=by
     rw [show 63^8=63^7*63 by decide]
     exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
   exact (by decide:(10:ℕ)^21 ≤ 223518945*63^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
 have cop {x:ℕ} (X:x.Prime) (lo:63 ≤ x):(3*N).Coprime x:=by
   have sm {i:ℕ} (l:0 < i) (u:i < 63):i.Coprime x :=
     (X.coprime_iff_not_dvd.mpr (fun h => by have:=Nat.le_of_dvd l h; omega)).symm
   exact (sm (i:=3) (by decide) (by decide)).mul_left
     ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
       ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
       ((sm (i:=43) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=61) (by decide) (by decide)).pow_left _))
 have sv:sig (3*N) = 6*D:=by
   have base:sig 15 = 24:=by decide
   rw [show 3*N = 15*13^d*19^e*23^f*43^g*61^h by unfold N;ring]
   unfold D
   rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*43^g) (61^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
     sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (43^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
     sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
     sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
     sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
     base,
     sigSum (by norm_num:Nat.Prime 13),
     sigSum (by norm_num:Nat.Prime 19),
     sigSum (by norm_num:Nat.Prime 23),
     sigSum (by norm_num:Nat.Prime 43),
     sigSum (by norm_num:Nat.Prime 61)]
   ring
 have sys:sig (3*N*m) = 6*D*(geomSum p a*geomSum q b):=by
   have cm:(3*N).Coprime m:=((cop P hp).pow_right _).mul_right ((cop Q (by omega)).pow_right _)
   rw [sig_mul cm,sv]
   unfold m
   rw [sig_mul ((((Nat.coprime_primes P Q).mpr (by omega)).pow_left a).pow_right b),sigSum P,sigSum Q]
 have dt:D<N:=by
   have lo:1 < p^a:=lt_of_lt_of_le (by omega) (Nat.le_self_pow ha.ne' _)
   have s:=sig_def hw.1.pos lo (show 3*N*p^a ∣ 3*N*m from Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)) defi
   rw [sv] at s
   clear * - s; omega
 have df:D*geomSum p a < N*p^a:=by
   have lo:1<q^b:=by omega
   have ss:=sig_def hw.1.pos lo (show 3*N*p^a*q^b ∣ 3*N*m by rw [mul_assoc]) defi
   rw [sig_mul ((cop P hp).pow_right _),sv,sigSum P] at ss
   nlinarith only [ss]
 have cert:certified N D []:=row d hd (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
 have lim:3*N*63^2 < 10^21:=lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
 obtain ⟨ctrl,bar⟩:=cert lim dt
 have ab:N*(p^a*q^b) < D*(geomSum p a*geomSum q b):=by
   have huge:2*(3*N*m) < sig (3*N*m):=by
     have up:3*N*m < wt (3*N*m).properDivisors:=hw.1
     unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
     unfold wt at up; clear * - up; omega
   rw [sys] at huge
   unfold m at huge
   nlinarith only [huge]
 have le:=boundQ ctrl hp (by omega:p<q) ha hb dt df top ab 223518945 vl (by decide)
 have mult:12 ∣ sig (3*N*m):=by
   rw [sys]
   have x:2 ∣ D:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
     (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _) _
   exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl 6) x) _
 have ne:sig (3*N*m) ≠ 2*(3*N*m)+30:=by
   intro eq
   rw [sys] at eq
   unfold m at eq top
   refine bar a ha ah p (q^b) (geomSum q b) hp P pm df ?_ ?_ ?_ (singlePower hb Q.one_lt)
   · intro u lu
     have t:=Nat.mul_le_mul (geomRate lu a) (geomRate (show u+1≤q by omega) b)
     convert t using 1 <;> ring
   · convert top using 1 <;> ring
   · nlinarith only [eq]
 let M:=13^(d-1)*19^(e-1)*23^(f-1)*43^(g-1)*61^(h-1)*m
 have en:3*N*m = 223518945*M:=by
   unfold N M
   conv_lhs => rw [← Nat.sub_add_cancel hd,← Nat.sub_add_cancel he,← Nat.sub_add_cancel hf,← Nat.sub_add_cancel hg,← Nat.sub_add_cancel hh,pow_succ,pow_succ,pow_succ,pow_succ,pow_succ]
   ring
 rw [en] at hw defi top mult ne
 have small:M < 3000000*3000000:=by clear * - top; omega
 have dm:m ≤ M:=Nat.le_mul_of_pos_left _ (by positivity)
 have pw:p ≤ 3000000:=by
   have lc:p*p ≤ m:=Nat.mul_le_mul (Nat.le_self_pow ha.ne' _) pm
   by_contra! high
   exact small.not_ge ((Nat.mul_le_mul high.le high.le).trans (lc.trans dm))
 have bound:bounded (3000000*p) M:=bound_prod
   (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num:Nat.Prime 13) (by omega) _)
     (bound_pwr (by norm_num:Nat.Prime 19) (by omega) _)) (bound_pwr (by norm_num:Nat.Prime 23) (by omega) _))
     (bound_pwr (by norm_num:Nat.Prime 43) (by omega) _)) (bound_pwr (by norm_num:Nat.Prime 61) (by omega) _))
   (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
 have dp:p ∣ M:=dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
 have cp {x:ℕ} (X:x.Prime) (lo:5 < x):x.Coprime 5 :=
   X.coprime_iff_not_dvd.mpr (fun h => by have:=Nat.le_of_dvd (by decide:0 < 5) h; omega)
 have co:(44703789*M).Coprime 5:=Nat.Coprime.mul_left (by decide)
   (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
     (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
     (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
     (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
 have rel:223518945*M = 44703789*M*5:=by ring
 rw [rel] at ne mult
 refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
   coinsK certK start (by decide) initial (by decide) (by decide) ?_ hw defi
 intro E pos h6 lo hE
 have oddN:Odd (44703789*M):=(show Odd 44703789 by decide).mul
   (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
     (show Odd 43 by decide).pow).mul (show Odd 61 by decide).pow).mul
     ((P.odd_of_ne_two (by omega)).pow.mul (Q.odd_of_ne_two (by omega)).pow))
 have tight:E < 50:=by omega
 rcases smallB pos h6 tight hE oddN mult ne with rfl|rfl|rfl
 · exact ⟨{1,5},by decide,by decide⟩
 · exact ⟨{5,13},by decide,by decide⟩
 · exact ⟨{3,39},by decide,by decide⟩
private lemma caseK :
 let closes:=fun (slots:List (ℕ × ℕ × Bool)) (next remaining bound:ℕ) =>
   ∀ xs ys:List (ℕ × ℕ),
     List.Forall₂ (fun s x =>
       x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
     (ys.foldr (fun x rest cutoff =>
       cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
       (fun _:ℕ => True) next) ∧ ys.length = remaining →
     ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
     let n:=((xs ++ ys).map fun (p, e) => p ^ e).prod
     n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
 closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (43, 1, false), (61, 1, false)] 63 2 (10 ^ 21):=by
 intro closes xs ys h _
 rcases h with ⟨hs0, ht, hl0⟩
 obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩:=List.forall₂_cons_left_iff.mp hs0
 obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩:=List.forall₂_cons_left_iff.mp hs1
 obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩:=List.forall₂_cons_left_iff.mp hs2
 obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩:=List.forall₂_cons_left_iff.mp hs3
 obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩:=List.forall₂_cons_left_iff.mp hs4
 obtain ⟨⟨p5,e5⟩, _, ⟨_, rfl, he5, g5⟩, hs6, rfl⟩:=List.forall₂_cons_left_iff.mp hs5
 obtain ⟨⟨p6,e6⟩, _, ⟨_, rfl, he6, g6⟩, hs7, rfl⟩:=List.forall₂_cons_left_iff.mp hs6
 obtain rfl:=List.forall₂_nil_left_iff.mp hs7
 obtain ⟨⟨p,a⟩, _, rfl, hl1⟩:=List.length_eq_succ_iff.mp hl0
 obtain ⟨⟨q,b⟩, _, rfl, hl2⟩:=List.length_eq_succ_iff.mp hl1
 obtain rfl:=List.length_eq_zero_iff.mp hl2
 simp only [List.foldr_cons, List.foldr_nil] at ht
 rcases ht with ⟨hp,_,P,_,ha,hq,_,Q,_,hb,_⟩
 have eq0:1 = e0:=g0 rfl
 have eq1:1 = e1:=g1 rfl
 subst e0 e1
 intro n top hw hd
 have en:n = 15*13^e2*19^e3*23^e4*43^e5*61^e6*p^a*q^b:=by simp [n]; ring
 rw [en] at top hw hd
 exact boxK p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd
theorem sub_H1:OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1:=caseK
end
section
open Finset
private def limitHH2 (N D:ℕ):=max 69 (D/(N-D)+1)
private def withinRangeHH2 (N D:ℕ):Prop :=
 10^21 ≤ 3*N*69*(3000000*69) ∨ N≤D ∨
 let u:=limitHH2 N D
 D*(u+1)*(3000000*69+1) ≤ N*u*(3000000*69) ∧
 (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*69+1) ≤ N*u^2*(3000000*69))
private instance (N D:ℕ):Decidable (withinRangeHH2 N D):=by unfold withinRangeHH2; infer_instance
set_option maxRecDepth 4500 in
private lemma boundQHH2 {N D p q a b:ℕ} (ok:withinRangeHH2 N D) (lo:69 ≤ p) (pl:p<q)
   (aa:0<a) (bb:0<b) (dt:D<N) (defic:D*geomSum p a < N*p^a)
   (top:3*N*(p^a*q^b)<10^21) (ab:N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
   (B:ℕ) (low:B ≤ 3*N) (sz:10^21 ≤ B*69^3*(3000000*69)) :
   q ≤ 3000000*p:=by
 by_contra! h
 have tq:3000000*69 ≤ q:=by omega
 have pp:69 ≤ p^a:=lo.trans (Nat.le_self_pow aa.ne' p)
 have qq:3000000*69 ≤ q^b:=tq.trans (Nat.le_self_pow bb.ne' q)
 rcases ok with size|opp|checks
 · rw [mul_assoc] at size
   exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
 · exact dt.not_ge opp
 have sm:a+b ≤ 3:=by
   by_contra! bad
   obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero bb.ne'
   have le:69^3 ≤ p^a*q^k:=by
     refine (Nat.pow_le_pow_right (by decide:0<69) (show 3≤a+k by omega)).trans ?_
     rw [pow_add]
     exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
   rw [pow_succ,← mul_assoc (p^a)]
     at top
   rw [← mul_assoc] at top
   exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
 have one:b=1:=by
   by_contra! hb
   have le:69^3 ≤ p^a*q^(b-1):=by
     have l:69^2 ≤ q^(b-1) :=
       le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
     rw [show 69^3=69*69^2 by decide]; exact Nat.mul_le_mul pp l
   conv_rhs at sz => rw [mul_assoc]
   have eq:q^b = q^(b-1)*q:=by rw [← pow_succ,Nat.sub_add_cancel bb]
   rw [eq,← mul_assoc (p^a)] at top
   exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
 subst b
 norm_num [geomSum] at ab
 let u:=limitHH2 N D
 have ul:69 ≤ u:=le_max_left _ _
 have pu:u ≤ p:=by
   apply max_le lo
   apply Nat.succ_le_of_lt
   apply (Nat.div_lt_iff_lt_mul (by omega:0<N-D)).mpr
   have e:=Nat.sub_add_cancel dt.le
   rcases show a=1 ∨ a=2 by omega with rfl|rfl
   · norm_num [geomSum] at defic
     nlinarith only [defic,congrArg (fun x => p*x) e]
   · norm_num [geomSum] at defic
     by_contra! nh
     nlinarith only [defic,Nat.mul_le_mul_left p nh,congrArg (fun x => p^2*x) e,Nat.zero_le D]
 have upper:D*geomSum p a*(3000000*69+1) ≤ N*p^a*(3000000*69):=by
   have t:D*(u+1)*(3000000*69+1) ≤ N*u*(3000000*69):=checks.1
   rcases pu.eq_or_lt with eu|lu
   · rw [← eu] at defic ⊢
     rcases show a=1 ∨ a=2 by omega with rfl|rfl
     · simpa [geomSum,add_comm] using t
     · norm_num [geomSum] at defic ⊢
       exact checks.2.resolve_left defic.not_ge
   have rate:=geomRate lu a
   have z:=Nat.mul_le_mul_left (D*(3000000*69+1)) rate
   have w:=Nat.mul_le_mul_right (p^a) t
   apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
   nlinarith only [z,w]
 have z:=Nat.mul_le_mul defic.le (show q-3000000*69 ≤ q-3000000*69 from le_rfl)
 have e:=Nat.sub_add_cancel tq
 nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]
private def barrierHH2 (N D a:ℕ):=∀ p m v:ℕ,
   69 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
   (∀ u:ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
   3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False
private lemma blockHH2 {N D a n:ℕ} (s:safe N D a 69 n)
   (cap:10^21 ≤ 3*(N*(69+2*n)^a)*(69+2*n) ∨
     D*(69+2*n)^2 ≤ N*(68+2*n)^2):barrierHH2 N D a:=by
 intro p m v hp P pm df rt top eq ad
 have le:p < 69+2*n:=by
   by_contra! h
   rcases cap with size|ratio
   · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
       (Nat.pow_le_pow_left h _))) (h.trans pm)))
   · have b:=rt (68+2*n) (by omega)
     rw [show 68+2*n+1 = 69+2*n by omega] at b
     have z:=Nat.mul_le_mul_left D b
     have w:=Nat.mul_le_mul_right (p^a*m) ratio
     have e:=congrArg (fun x => (68+2*n)^2*x) eq
     have pos:0 < (68+2*n)^2:=by positivity
     nlinarith only [z,w,e,pos]
 obtain ⟨k,hk⟩:=P.odd_of_ne_two (by omega)
 have bad:=s (k-34) (by omega)
 rw [show 69+2*(k-34)=p by omega] at bad
 exact bad ⟨P,df,m,v,top,eq,ad⟩
private def shieldHH2 (N D:ℕ):=D<N → withinRangeHH2 N D ∧ ∀ a:ℕ, 0<a → a≤6 → barrierHH2 N D a
private lemma quickHH2 {N D:ℕ} (x:ℕ) (h:withinRangeHH2 N D ∧
   (N≤D ∨ D*69^2≤N*68^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
   (0<x ∧ x<period D ∧ N*x%D=5 ∧ 10^21 ≤ 3*N*(period D-x)))):shieldHH2 N D:=by
 intro dt
 refine ⟨h.1,?_⟩
 intro a _ _
 rcases h.2 with opp|low|⟨lo,hn,hd⟩|⟨lo,hi,inv,cap⟩
 · exact False.elim (dt.not_ge opp)
 · exact blockHH2 (n:=0) (by intro i hi; omega) (Or.inr low)
 · intro p m v _ _ _ _ _ _ eq _
   have dn:x ∣ N*p^a*m:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
   have dz:x ∣ N*p^a*m+5:=eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
   exact lo ((Nat.dvd_add_right dn).mp dz)
 · intro p m v _ _ _ _ _ top eq _
   rw [mul_assoc N,mul_assoc D] at eq
   obtain ⟨k,hk⟩:=progression eq inv
   have le:1 ≤ k:=by
     by_contra! h
     rw [show k=0 by omega,mul_zero] at hk
     omega
   have l:=Nat.mul_le_mul_left (period D) le
   rw [mul_one,← hk] at l
   rw [mul_assoc 3,mul_assoc N,← mul_assoc 3] at top
   exact top.not_ge (cap.trans (Nat.mul_le_mul_left _ (by omega)))
private def certifiedHH2 (N D:ℕ):List ℕ → Prop
 | [] => 3*N*69^2 < 10^21 → shieldHH2 N D
 | x::xs => ∀ e:ℕ, 1≤e → 0<x → certifiedHH2 (N*x^e) (D*geomSum x e) xs
private def aboveHH2 (N D x k:ℕ) (xs:List ℕ) :=
 ∀ e:ℕ, k≤e → 0<x → certifiedHH2 (N*x^e) (D*geomSum x e) xs
private lemma vacantHH2 {N D:ℕ} (xs:List ℕ) (size:10^21 ≤ 3*N*69^2):certifiedHH2 N D xs:=by
 induction xs generalizing N D with
 | nil => exact fun h => False.elim (size.not_gt h)
 | cons x xs ih =>
   intro e h hx
   apply ih
   exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))
private lemma capEndHH2 {N D x k:ℕ} {xs:List ℕ} (size:10^21 ≤ 3*(N*x^k)*69^2) :
   aboveHH2 N D x k xs:=by
 intro e h hx
 apply vacantHH2
 exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
   (Nat.mul_le_mul_left N (Nat.pow_le_pow_right hx h))))
private lemma takeCaseHH2 {N D x k:ℕ} {xs:List ℕ}
   (here:certifiedHH2 (N*x^k) (D*geomSum x k) xs) (rest:aboveHH2 N D x (k+1) xs) :
   aboveHH2 N D x k xs:=by
 intro e he hx
 rcases he.eq_or_lt with rfl|lt
 · exact here
 · exact rest _ lt hx
private lemma branchHH2 {N D x:ℕ} {xs:List ℕ}
   (h:aboveHH2 N D x 1 xs):certifiedHH2 N D (x::xs):=h
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_69:safe 81834805 80424960 1 69 24 :=
 scan_sound 81834805 80424960 1 69 [(3,0),(1048543591,50),(965171465,47),(3,0),(7,0),(380405279,40),(3,0),(271376395,36),(5,0),(3,0),(1226855929,32),(7,0),(3,0),(5,0),(527044913,26),(3,0),(319522237,24),(65,0),(3,0),(273644275,22),(269803829,21),(3,0),(95,0),(5,0)] (by decide)
private lemma b_1_1_1_1_11HH2:barrierHH2 81834805 80424960 1:=blockHH2 (n:=24) z_1_1_1_1_11_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_69:safe 81834805 80424960 2 69 24 :=
 scan_sound 81834805 80424960 2 69 [(3,0),(46460069345,0),(23575311041,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(120720625313,0),(7,0),(3,0),(5,0),(85039821521,0),(3,0),(151537802873,0),(122958371873,0),(3,0),(65,0),(16838739689,0),(3,0),(65,0),(5,0)] (by decide)
private lemma b_1_1_1_1_12HH2:barrierHH2 81834805 80424960 2:=blockHH2 (n:=24) z_1_1_1_1_12_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_69:safe 81834805 80424960 3 69 24 :=
 scan_sound 81834805 80424960 3 69 [(3,0),(3229497664663,0),(65,0),(3,0),(7,0),(7828975201919,0),(3,0),(65,0),(5,0),(3,0),(4935741093769,0),(7,0),(3,0),(5,0),(7815189510257,0),(3,0),(1280954466949,0),(65,0),(3,0),(12673473349387,0),(65,0),(3,0),(95,0),(5,0)] (by decide)
private lemma b_1_1_1_1_13HH2:barrierHH2 81834805 80424960 3:=blockHH2 (n:=24) z_1_1_1_1_13_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_69:safe 81834805 80424960 4 69 24 :=
 scan_sound 81834805 80424960 4 69 [(3,0),(131398301024561,0),(138838983932657,0),(3,0),(7,0),(510897437311697,0),(3,0),(685657682310017,0),(5,0),(3,0),(459924061883057,0),(7,0),(3,0),(5,0),(1225462948262417,0),(3,0),(1427542884345761,0),(632680310748593,0),(3,0),(769480696003553,0),(1238122130121857,0),(3,0),(740116189855697,0),(5,0)] (by decide)
private lemma b_1_1_1_1_14HH2:barrierHH2 81834805 80424960 4:=blockHH2 (n:=24) z_1_1_1_1_14_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_69:safe 81834805 80424960 5 69 24 :=
 scan_sound 81834805 80424960 5 69 [(3,0),(27412554129028807,0),(26763248285087081,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(62422327228568089,0),(7,0),(3,0),(5,0),(335,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(239187779289522149,0),(3,0),(1235,0),(5,0)] (by decide)
private lemma b_1_1_1_1_15HH2:barrierHH2 81834805 80424960 5:=blockHH2 (n:=24) z_1_1_1_1_15_69 (by decide)
private lemma b_1_1_1_1_16HH2:barrierHH2 81834805 80424960 6:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_1HH2:certifiedHH2 81834805 80424960 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_1_1_1_11HH2
 · exact b_1_1_1_1_12HH2
 · exact b_1_1_1_1_13HH2
 · exact b_1_1_1_1_14HH2
 · exact b_1_1_1_1_15HH2
 · exact b_1_1_1_1_16HH2
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_69:safe 5482931935 5389655040 1 69 25 :=
 scan_sound 5482931935 5389655040 1 69 [(3,0),(51815311885,0),(79337423555,1),(3,0),(7,0),(82808505077,0),(3,0),(36531669145,0),(5,0),(3,0),(21061018387,0),(7,0),(3,0),(5,0),(17101489019,0),(3,0),(70043265535,0),(65,0),(3,0),(2104637329,0),(22536820007,0),(3,0),(95,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_21:barrierHH2 5482931935 5389655040 1:=blockHH2 (n:=25) z_1_1_1_1_21_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_69:safe 5482931935 5389655040 2 69 25 :=
 scan_sound 5482931935 5389655040 2 69 [(3,0),(470844351755,0),(1619961993899,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(8283966874955,0),(7,0),(3,0),(5,0),(2283489770843,0),(3,0),(6207260152979,0),(2322121460171,0),(3,0),(65,0),(1168763086691,0),(3,0),(65,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_22:barrierHH2 5482931935 5389655040 2:=blockHH2 (n:=25) z_1_1_1_1_22_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_69:safe 5482931935 5389655040 3 69 25 :=
 scan_sound 5482931935 5389655040 3 69 [(3,0),(146281641664285,0),(65,0),(3,0),(7,0),(454250054034197,0),(3,0),(65,0),(5,0),(3,0),(731136089633347,0),(7,0),(3,0),(5,0),(178174343430971,0),(3,0),(1033108603505047,0),(65,0),(3,0),(307927466161561,0),(65,0),(3,0),(95,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_23:barrierHH2 5482931935 5389655040 3:=blockHH2 (n:=25) z_1_1_1_1_23_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_69:safe 5482931935 5389655040 4 69 25 :=
 scan_sound 5482931935 5389655040 4 69 [(3,0),(19116865591904123,0),(7674920014353083,0),(3,0),(7,0),(31722287590232411,0),(3,0),(39590208903991019,0),(5,0),(3,0),(30956040967263227,0),(7,0),(3,0),(5,0),(43565832098302235,0),(3,0),(42839390690075723,0),(2151756400244987,0),(3,0),(9016139713217291,0),(80503434524661227,0),(3,0),(119581943751055451,0),(5,0),(3,0)] (by decide)
private lemma b_1_1_1_1_24:barrierHH2 5482931935 5389655040 4:=blockHH2 (n:=25) z_1_1_1_1_24_69 (by decide)
private lemma b_1_1_1_1_25:barrierHH2 5482931935 5389655040 5:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_1_26:barrierHH2 5482931935 5389655040 6:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2:certifiedHH2 5482931935 5389655040 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_1_1_1_21
 · exact b_1_1_1_1_22
 · exact b_1_1_1_1_23
 · exact b_1_1_1_1_24
 · exact b_1_1_1_1_25
 · exact b_1_1_1_1_26
private lemma row_1_1_1_1HH2:certifiedHH2 1221415 1182720 [67]:=branchHH2 (takeCaseHH2 row_1_1_1_1_1HH2 (takeCaseHH2 row_1_1_1_1_2 (takeCaseHH2 (fun _ => quickHH2 41100355529 (by decide)) (takeCaseHH2 (fun _ => quickHH2 2326244632835 (by decide)) (takeCaseHH2 (fun _ => quickHH2 66749842793537 (by decide)) (capEndHH2 (by decide)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_69:safe 3518896615 3460101120 1 69 26 :=
 scan_sound 3518896615 3460101120 1 69 [(3,0),(39039297973,0),(20716621211,0),(3,0),(7,0),(53446386653,0),(3,0),(36096442273,0),(5,0),(3,0),(48218725483,0),(7,0),(3,0),(5,0),(53659105811,0),(3,0),(24730199479,0),(65,0),(3,0),(49885992025,0),(48957955103,0),(3,0),(95,0),(5,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_2_11HH2:barrierHH2 3518896615 3460101120 1:=blockHH2 (n:=26) z_1_1_1_2_11_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_69:safe 3518896615 3460101120 2 69 26 :=
 scan_sound 3518896615 3460101120 2 69 [(3,0),(313489191971,0),(1044675023555,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(2261752855139,0),(7,0),(3,0),(5,0),(1127297661683,0),(3,0),(3024565079531,0),(2041719102179,0),(3,0),(65,0),(242199119675,0),(3,0),(65,0),(5,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_2_12HH2:barrierHH2 3518896615 3460101120 2:=blockHH2 (n:=26) z_1_1_1_2_12_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_69:safe 3518896615 3460101120 3 69 26 :=
 scan_sound 3518896615 3460101120 3 69 [(3,0),(66352926460741,0),(65,0),(3,0),(7,0),(126256218803453,0),(3,0),(65,0),(5,0),(3,0),(152821083556123,0),(7,0),(3,0),(5,0),(453858353352659,0),(3,0),(666041898741775,0),(65,0),(3,0),(289918899381409,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_2_13HH2:barrierHH2 3518896615 3460101120 3:=blockHH2 (n:=26) z_1_1_1_2_13_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_69:safe 3518896615 3460101120 4 69 26 :=
 scan_sound 3518896615 3460101120 4 69 [(3,0),(3175996670622227,0),(2473825157432147,0),(3,0),(7,0),(10487222515566323,0),(3,0),(26934231668774147,0),(5,0),(3,0),(33366648554736275,0),(7,0),(3,0),(5,0),(48586596368551091,0),(3,0),(51510052971415907,0),(41877124789724051,0),(3,0),(33914414776364579,0),(4604629055243267,0),(3,0),(18065329963356659,0),(5,0),(3,0),(7,0)] (by decide)
private lemma b_1_1_1_2_14HH2:barrierHH2 3518896615 3460101120 4:=blockHH2 (n:=26) z_1_1_1_2_14_69 (by decide)
private lemma b_1_1_1_2_15HH2:barrierHH2 3518896615 3460101120 5:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_2_16HH2:barrierHH2 3518896615 3460101120 6:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1HH2:certifiedHH2 3518896615 3460101120 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_1_1_2_11HH2
 · exact b_1_1_1_2_12HH2
 · exact b_1_1_1_2_13HH2
 · exact b_1_1_1_2_14HH2
 · exact b_1_1_1_2_15HH2
 · exact b_1_1_1_2_16HH2
private lemma row_1_1_1_2HH2:certifiedHH2 52520845 50883840 [67]:=branchHH2 (takeCaseHH2 row_1_1_1_2_1HH2 (takeCaseHH2 (fun _ => quickHH2 44126387537 (by decide)) (takeCaseHH2 (fun _ => quickHH2 2435267013083 (by decide)) (takeCaseHH2 (fun _ => quickHH2 84644431780745 (by decide)) (capEndHH2 (by decide))))))
private lemma row_1_1_1_3HH2:certifiedHH2 2258396335 2188032000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 18537482009 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1489281440627 (by decide)) (takeCaseHH2 (fun _ => quickHH2 18366263825681 (by decide)) (takeCaseHH2 (fun _ => quickHH2 2340111776969243 (by decide)) (capEndHH2 (by decide))))))
private lemma row_1_1_1_4HH2:certifiedHH2 97111042405 94085402880 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 400849509323 (by decide)) (takeCaseHH2 (fun _ => quickHH2 51681337165529 (by decide)) (takeCaseHH2 (fun _ => quickHH2 4975320784520627 (by decide)) (capEndHH2 (by decide)))))
private lemma row_1_1_1_5HH2:certifiedHH2 4175774823415 4045672350720 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 65 (by decide)) (takeCaseHH2 (fun _ => quickHH2 65 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_1_1_6HH2:certifiedHH2 179558317406845 173963911107840 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 928727373346595 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_1_1HH2:certifiedHH2 28405 26880 [43, 67]:=branchHH2 (takeCaseHH2 row_1_1_1_1HH2 (takeCaseHH2 row_1_1_1_2HH2 (takeCaseHH2 row_1_1_1_3HH2 (takeCaseHH2 row_1_1_1_4HH2 (takeCaseHH2 row_1_1_1_5HH2 (takeCaseHH2 row_1_1_1_6HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_69:safe 1882200515 1853125120 1 69 30 :=
 scan_sound 1882200515 1853125120 1 69 [(3,0),(19758795569,0),(15054273503,0),(3,0),(7,0),(395,0),(3,0),(26011440173,0),(5,0),(3,0),(1070892143,0),(7,0),(3,0),(5,0),(7493344759,0),(3,0),(12348633419,0),(65,0),(3,0),(25455907205,0),(9646990483,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(35046414825,0)] (by decide)
private lemma b_1_1_2_1_11HH2:barrierHH2 1882200515 1853125120 1:=blockHH2 (n:=30) z_1_1_2_1_11_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_69:safe 1882200515 1853125120 2 69 30 :=
 scan_sound 1882200515 1853125120 2 69 [(3,0),(1602323229383,0),(1552602136807,0),(3,0),(7,0),(16985,0),(3,0),(95,0),(5,0),(3,0),(1298719595527,0),(7,0),(3,0),(5,0),(2503607258455,0),(3,0),(2956289837551,0),(2583256038535,0),(3,0),(65,0),(2978067372799,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4495986680215,0)] (by decide)
private lemma b_1_1_2_1_12HH2:barrierHH2 1882200515 1853125120 2:=blockHH2 (n:=30) z_1_1_2_1_12_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_69:safe 1882200515 1853125120 3 69 30 :=
 scan_sound 1882200515 1853125120 3 69 [(3,0),(121738315788161,0),(65,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(108373751724383,0),(7,0),(3,0),(5,0),(120107599835319,0),(3,0),(365322427557827,0),(65,0),(3,0),(19324671444269,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(90044145763049,0)] (by decide)
private lemma b_1_1_2_1_13HH2:barrierHH2 1882200515 1853125120 3:=blockHH2 (n:=30) z_1_1_2_1_13_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_69:safe 1882200515 1853125120 4 69 30 :=
 scan_sound 1882200515 1853125120 4 69 [(3,0),(8558800830854647,0),(252703394631223,0),(3,0),(7,0),(395,0),(3,0),(3760212851156519,0),(5,0),(3,0),(1778445181600375,0),(7,0),(3,0),(5,0),(18294050182431767,0),(3,0),(27775429969534727,0),(12486603331115383,0),(3,0),(41689628858769095,0),(29212991374796583,0),(3,0),(21905082368504407,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(34066830933208215,0)] (by decide)
private lemma b_1_1_2_1_14HH2:barrierHH2 1882200515 1853125120 4:=blockHH2 (n:=30) z_1_1_2_1_14_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_69:safe 1882200515 1853125120 5 69 3 :=
 scan_sound 1882200515 1853125120 5 69 [(3,0),(594969771717749969,0),(443858581571753599,0)] (by decide)
private lemma b_1_1_2_1_15HH2:barrierHH2 1882200515 1853125120 5:=blockHH2 (n:=3) z_1_1_2_1_15_69 (by decide)
private lemma b_1_1_2_1_16HH2:barrierHH2 1882200515 1853125120 6:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1HH2:certifiedHH2 1882200515 1853125120 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_1_2_1_11HH2
 · exact b_1_1_2_1_12HH2
 · exact b_1_1_2_1_13HH2
 · exact b_1_1_2_1_14HH2
 · exact b_1_1_2_1_15HH2
 · exact b_1_1_2_1_16HH2
private lemma row_1_1_2_1HH2:certifiedHH2 28092545 27251840 [67]:=branchHH2 (takeCaseHH2 row_1_1_2_1_1HH2 (takeCaseHH2 (fun _ => quickHH2 1425456925 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1496198703903 (by decide)) (takeCaseHH2 (fun _ => quickHH2 77987314722165 (by decide)) (takeCaseHH2 (fun _ => quickHH2 6421178714160487 (by decide)) (capEndHH2 (by decide)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_69:safe 80934622145 79726496640 1 69 33 :=
 scan_sound 80934622145 79726496640 1 69 [(3,0),(516289616915,0),(1083165191965,0),(3,0),(7,0),(395,0),(3,0),(1142470057223,0),(5,0),(3,0),(1382563983821,0),(7,0),(3,0),(5,0),(874015218277,0),(3,0),(776882550881,0),(65,0),(3,0),(1683778100495,0),(388669540921,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(412179034171,0),(3,0),(208249822871,0),(7,0)] (by decide)
private lemma b_1_1_2_2_11:barrierHH2 80934622145 79726496640 1:=blockHH2 (n:=33) z_1_1_2_2_11_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_69:safe 80934622145 79726496640 2 69 33 :=
 scan_sound 80934622145 79726496640 2 69 [(3,0),(62856904185301,0),(72935312851381,0),(3,0),(7,0),(16985,0),(3,0),(95,0),(5,0),(3,0),(79569141023509,0),(7,0),(3,0),(5,0),(131486715805573,0),(3,0),(157596032410573,0),(70612103867029,0),(3,0),(65,0),(117550703262973,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(142099215474757,0),(3,0),(252268883925853,0),(7,0)] (by decide)
private lemma b_1_1_2_2_12:barrierHH2 80934622145 79726496640 2:=blockHH2 (n:=33) z_1_1_2_2_12_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_69:safe 80934622145 79726496640 3 69 33 :=
 scan_sound 80934622145 79726496640 3 69 [(3,0),(1686786747256067,0),(65,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(5813886380011421,0),(7,0),(3,0),(5,0),(13440898085732773,0),(3,0),(11406056013535433,0),(65,0),(3,0),(19586386674635783,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(23693185517644603,0),(3,0),(33197768112191135,0),(7,0)] (by decide)
private lemma b_1_1_2_2_13:barrierHH2 80934622145 79726496640 3:=blockHH2 (n:=33) z_1_1_2_2_13_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_14_69:safe 80934622145 79726496640 4 69 8 :=
 scan_sound 80934622145 79726496640 4 69 [(3,0),(20268906504729829,0),(358181885243400229,0),(3,0),(7,0),(395,0),(3,0),(577015334200529653,0)] (by decide)
private lemma b_1_1_2_2_14:barrierHH2 80934622145 79726496640 4:=blockHH2 (n:=8) z_1_1_2_2_14_69 (by decide)
private lemma b_1_1_2_2_15:barrierHH2 80934622145 79726496640 5:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_2_16:barrierHH2 80934622145 79726496640 6:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_2_1:certifiedHH2 80934622145 79726496640 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_1_2_2_11
 · exact b_1_1_2_2_12
 · exact b_1_1_2_2_13
 · exact b_1_1_2_2_14
 · exact b_1_1_2_2_15
 · exact b_1_1_2_2_16
private lemma row_1_1_2_2HH2:certifiedHH2 1207979435 1172448480 [67]:=branchHH2 (takeCaseHH2 row_1_1_2_2_1 (takeCaseHH2 (fun _ => quickHH2 996808117015 (by decide)) (takeCaseHH2 (fun _ => quickHH2 17200949538781 (by decide)) (takeCaseHH2 (fun _ => quickHH2 4567810367100703 (by decide)) (capEndHH2 (by decide))))))
private lemma row_1_1_2_3HH2:certifiedHH2 51943115705 50415904000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 635788719183 (by decide)) (takeCaseHH2 (fun _ => quickHH2 15963940818949 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1329152887252247 (by decide)) (capEndHH2 (by decide)))))
private lemma row_1_1_2_4HH2:certifiedHH2 2233553975315 2167884491360 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 5209851633261 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1187360146279087 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_1_2_5HH2:certifiedHH2 96042820938545 93219033747840 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 65 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_1_2HH2:certifiedHH2 653315 619360 [43, 67]:=branchHH2 (takeCaseHH2 row_1_1_2_1HH2 (takeCaseHH2 row_1_1_2_2HH2 (takeCaseHH2 row_1_1_2_3HH2 (takeCaseHH2 row_1_1_2_4HH2 (takeCaseHH2 row_1_1_2_5HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_69:safe 43290611845 42625228800 1 69 31 :=
 scan_sound 43290611845 42625228800 1 69 [(3,0),(76111664119,0),(488366993273,0),(3,0),(7,0),(669258011951,0),(3,0),(30596539483,0),(5,0),(3,0),(105546624361,0),(7,0),(3,0),(5,0),(371928276257,0),(3,0),(569058491629,0),(65,0),(3,0),(526631790787,0),(650866788581,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(806179911167,0),(3,0)] (by decide)
private lemma b_1_1_3_1_11HH2:barrierHH2 43290611845 42625228800 1:=blockHH2 (n:=31) z_1_1_3_1_11_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_69:safe 43290611845 42625228800 2 69 31 :=
 scan_sound 43290611845 42625228800 2 69 [(3,0),(18493937456849,0),(18286373352881,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(55195301565329,0),(7,0),(3,0),(5,0),(22627987453121,0),(3,0),(25061841014249,0),(9140931811601,0),(3,0),(65,0),(49145273552729,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(125867841178241,0),(3,0)] (by decide)
private lemma b_1_1_3_1_12HH2:barrierHH2 43290611845 42625228800 2:=blockHH2 (n:=31) z_1_1_3_1_12_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_69:safe 43290611845 42625228800 3 69 31 :=
 scan_sound 43290611845 42625228800 3 69 [(3,0),(688473253811239,0),(65,0),(3,0),(7,0),(3503740095207311,0),(3,0),(65,0),(5,0),(3,0),(5538862221813241,0),(7,0),(3,0),(5,0),(7014715721445473,0),(3,0),(163554926495029,0),(65,0),(3,0),(4458699453242203,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(16325107564049663,0),(3,0)] (by decide)
private lemma b_1_1_3_1_13HH2:barrierHH2 43290611845 42625228800 3:=blockHH2 (n:=31) z_1_1_3_1_13_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_69:safe 43290611845 42625228800 4 69 13 :=
 scan_sound 43290611845 42625228800 4 69 [(3,0),(99755577882680609,0),(225902508933384929,0),(3,0),(7,0),(285002359349994689,0),(3,0),(276816512666835569,0),(5,0),(3,0),(328762964014161569,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_3_1_14HH2:barrierHH2 43290611845 42625228800 4:=blockHH2 (n:=13) z_1_1_3_1_14_69 (by decide)
private lemma b_1_1_3_1_15HH2:barrierHH2 43290611845 42625228800 5:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_3_1_16HH2:barrierHH2 43290611845 42625228800 6:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1HH2:certifiedHH2 43290611845 42625228800 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_1_3_1_11HH2
 · exact b_1_1_3_1_12HH2
 · exact b_1_1_3_1_13HH2
 · exact b_1_1_3_1_14HH2
 · exact b_1_1_3_1_15HH2
 · exact b_1_1_3_1_16HH2
private lemma row_1_1_3_1HH2:certifiedHH2 646128535 626841600 [67]:=branchHH2 (takeCaseHH2 row_1_1_3_1_1HH2 (takeCaseHH2 (fun _ => quickHH2 73150385387 (by decide)) (takeCaseHH2 (fun _ => quickHH2 16104268911161 (by decide)) (takeCaseHH2 (fun _ => quickHH2 562216378485203 (by decide)) (capEndHH2 (by decide))))))
private lemma row_1_1_3_2HH2:certifiedHH2 27783527005 26968435200 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 250371818243 (by decide)) (takeCaseHH2 (fun _ => quickHH2 24002182600769 (by decide)) (takeCaseHH2 (fun _ => quickHH2 667782011670827 (by decide)) (capEndHH2 (by decide)))))
private lemma row_1_1_3_3HH2:certifiedHH2 1194691661215 1159656960000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 6875418922121 (by decide)) (takeCaseHH2 (fun _ => quickHH2 256587582781763 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_1_3_4HH2:certifiedHH2 51371741432245 49865263526400 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 25168691947547 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_1_3HH2:certifiedHH2 15026245 14246400 [43, 67]:=branchHH2 (takeCaseHH2 row_1_1_3_1HH2 (takeCaseHH2 row_1_1_3_2HH2 (takeCaseHH2 row_1_1_3_3HH2 (takeCaseHH2 row_1_1_3_4HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))))
private lemma row_1_1_4_1HH2:certifiedHH2 14860956305 14417406080 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 128325403175 (by decide)) (takeCaseHH2 (fun _ => quickHH2 12524874225613 (by decide)) (takeCaseHH2 (fun _ => quickHH2 678829348605487 (by decide)) (capEndHH2 (by decide)))))
private lemma row_1_1_4_2HH2:certifiedHH2 639021121115 620276129760 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 6111209488885 (by decide)) (takeCaseHH2 (fun _ => quickHH2 320436985330183 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_1_4_3HH2:certifiedHH2 27477908207945 26672201248000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 91940434066527 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_1_4HH2:certifiedHH2 345603635 327668320 [43, 67]:=branchHH2 (takeCaseHH2 row_1_1_4_1HH2 (takeCaseHH2 row_1_1_4_2HH2 (takeCaseHH2 row_1_1_4_3HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))))
private lemma row_1_1_5_1HH2:certifiedHH2 341801995015 331600389120 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 65 (by decide)) (takeCaseHH2 (fun _ => quickHH2 65 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_1_5_2HH2:certifiedHH2 14697485785645 14266353104640 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 65 (by decide)) (takeCaseHH2 (fun _ => quickHH2 65 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_1_5_3HH2:certifiedHH2 631991888782735 613460719872000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 65 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_1_5HH2:certifiedHH2 7948883605 7536372480 [43, 67]:=branchHH2 (takeCaseHH2 row_1_1_5_1HH2 (takeCaseHH2 row_1_1_5_2HH2 (takeCaseHH2 row_1_1_5_3HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))
private lemma row_1_1_6_1HH2:certifiedHH2 7861445885345 7626808999040 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 92548983285431 (by decide)) (takeCaseHH2 (fun _ => quickHH2 5838599437063549 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_1_6_2HH2:certifiedHH2 338042173069835 328126123526880 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 4274816472988069 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_1_6HH2:certifiedHH2 182824322915 173336568160 [43, 67]:=branchHH2 (takeCaseHH2 row_1_1_6_1HH2 (takeCaseHH2 row_1_1_6_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_1_1_7_1HH2:certifiedHH2 180813255362935 175416607027200 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 771612232702049 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_1_7HH2:certifiedHH2 4204959427045 3986741068800 [43, 67]:=branchHH2 (takeCaseHH2 row_1_1_7_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_1_1_8HH2:certifiedHH2 96714066822035 91695044583520 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_1_1_9HH2:certifiedHH2 2224423536906805 2108986025422080 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_1_1_10HH2:certifiedHH2 51161741348856515 48506678584708960 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_1_1HH2:certifiedHH2 1235 1120 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_1_1_1HH2 (takeCaseHH2 row_1_1_2HH2 (takeCaseHH2 row_1_1_3HH2 (takeCaseHH2 row_1_1_4HH2 (takeCaseHH2 row_1_1_5HH2 (takeCaseHH2 row_1_1_6HH2 (takeCaseHH2 row_1_1_7HH2 (takeCaseHH2 row_1_1_8HH2 (takeCaseHH2 row_1_1_9HH2 (takeCaseHH2 row_1_1_10HH2 (capEndHH2 (by decide))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_69:safe 1554861295 1532095488 1 69 34 :=
 scan_sound 1554861295 1532095488 1 69 [(3,0),(30044384221,0),(95164319219,0),(3,0),(7,0),(20175362885,0),(3,0),(117847854889,0),(5,0),(3,0),(8784753475,0),(7,0),(3,0),(5,0),(105040302635,0),(3,0),(21302340847,0),(13,0),(3,0),(129731397025,0),(2337634967,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(9406710937,0),(7,0),(3,0)] (by decide)
private lemma b_1_2_1_1_11HH2:barrierHH2 1554861295 1532095488 1:=blockHH2 (n:=34) z_1_2_1_1_11_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_69:safe 1554861295 1532095488 2 69 34 :=
 scan_sound 1554861295 1532095488 2 69 [(3,0),(464518620347,0),(6841753185371,0),(3,0),(7,0),(43,0),(3,0),(19,0),(5,0),(3,0),(1450907059451,0),(7,0),(3,0),(5,0),(7205801409035,0),(3,0),(4255735070915,0),(2904143436155,0),(3,0),(13,0),(15466427006099,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(25241555488691,0),(7,0),(3,0)] (by decide)
private lemma b_1_2_1_1_12HH2:barrierHH2 1554861295 1532095488 2:=blockHH2 (n:=34) z_1_2_1_1_12_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_69:safe 1554861295 1532095488 3 69 34 :=
 scan_sound 1554861295 1532095488 3 69 [(3,0),(182876661547501,0),(65,0),(3,0),(7,0),(95276579757413,0),(3,0),(65,0),(5,0),(3,0),(166097105823091,0),(7,0),(3,0),(5,0),(135667217083883,0),(3,0),(1136276551435783,0),(65,0),(3,0),(48090643868713,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(1339922694707473,0),(7,0),(3,0)] (by decide)
private lemma b_1_2_1_1_13HH2:barrierHH2 1554861295 1532095488 3:=blockHH2 (n:=34) z_1_2_1_1_13_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_69:safe 1554861295 1532095488 4 69 34 :=
 scan_sound 1554861295 1532095488 4 69 [(3,0),(2715907406935595,0),(19562350438581611,0),(3,0),(7,0),(54046617108475403,0),(3,0),(12724241553782939,0),(5,0),(3,0),(33088760344265387,0),(7,0),(3,0),(5,0),(13070728125590987,0),(3,0),(29205959371786235,0),(66808110425355179,0),(3,0),(60165116210190011,0),(200304534863988635,0),(3,0),(227562864075555083,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(26584751659852763,0),(7,0),(3,0)] (by decide)
private lemma b_1_2_1_1_14HH2:barrierHH2 1554861295 1532095488 4:=blockHH2 (n:=34) z_1_2_1_1_14_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_69:safe 1554861295 1532095488 5 69 5 :=
 scan_sound 1554861295 1532095488 5 69 [(3,0),(889933131507698941,0),(1732313271544480787,0),(3,0),(7,0)] (by decide)
private lemma b_1_2_1_1_15HH2:barrierHH2 1554861295 1532095488 5:=blockHH2 (n:=5) z_1_2_1_1_15_69 (by decide)
private lemma b_1_2_1_1_16HH2:barrierHH2 1554861295 1532095488 6:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1HH2:certifiedHH2 1554861295 1532095488 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_2_1_1_11HH2
 · exact b_1_2_1_1_12HH2
 · exact b_1_2_1_1_13HH2
 · exact b_1_2_1_1_14HH2
 · exact b_1_2_1_1_15HH2
 · exact b_1_2_1_1_16HH2
private lemma row_1_2_1_1HH2:certifiedHH2 23206885 22530816 [67]:=branchHH2 (takeCaseHH2 row_1_2_1_1_1HH2 (takeCaseHH2 (fun _ => quickHH2 63422920025 (by decide)) (takeCaseHH2 (fun _ => quickHH2 878705503283 (by decide)) (takeCaseHH2 (fun _ => quickHH2 348328510108241 (by decide)) (takeCaseHH2 (fun _ => quickHH2 23563674921390299 (by decide)) (capEndHH2 (by decide)))))))
private lemma row_1_2_1_2HH2:certifiedHH2 997896055 969337152 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 22931730785 (by decide)) (takeCaseHH2 (fun _ => quickHH2 2154513238475 (by decide)) (takeCaseHH2 (fun _ => quickHH2 11158628308505 (by decide)) (takeCaseHH2 (fun _ => quickHH2 16483581446971763 (by decide)) (capEndHH2 (by decide))))))
private lemma row_1_2_1_3HH2:certifiedHH2 42909530365 41682009600 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 62682765731 (by decide)) (takeCaseHH2 (fun _ => quickHH2 16761209411873 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1128213001437899 (by decide)) (capEndHH2 (by decide)))))
private lemma row_1_2_1_4HH2:certifiedHH2 1845109805695 1792326924864 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 116865263992937 (by decide)) (takeCaseHH2 (fun _ => quickHH2 8154557918211491 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_2_1_5HH2:certifiedHH2 79339721644885 77070058281216 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 13 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_2_1HH2:certifiedHH2 539695 512064 [43, 67]:=branchHH2 (takeCaseHH2 row_1_2_1_1HH2 (takeCaseHH2 row_1_2_1_2HH2 (takeCaseHH2 row_1_2_1_3HH2 (takeCaseHH2 row_1_2_1_4HH2 (takeCaseHH2 row_1_2_1_5HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_69:safe 35761809785 35302033536 1 69 44 :=
 scan_sound 35761809785 35302033536 1 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(694067193023,0),(5,0),(3,0),(197472707765,0),(7,0),(3,0),(5,0),(1404019625485,0),(3,0),(1488923971817,0),(13,0),(3,0),(609652488455,0),(296617623937,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(1076805987023,0),(7,0),(3,0),(23,0),(485555010151,0),(3,0),(11,0),(5,0),(3,0),(761919450617,0),(19,0),(3,0),(5,0)] (by decide)
private lemma b_1_2_2_1_11:barrierHH2 35761809785 35302033536 1:=blockHH2 (n:=44) z_1_2_2_1_11_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_69:safe 35761809785 35302033536 2 69 44 :=
 scan_sound 35761809785 35302033536 2 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(3397,0),(3,0),(19,0),(5,0),(3,0),(179853783446461,0),(7,0),(3,0),(5,0),(32399904905773,0),(3,0),(54117729653557,0),(44281717033405,0),(3,0),(13,0),(8460311205349,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(344470372191685,0),(7,0),(3,0),(94829947646941,0),(13,0),(3,0),(11,0),(5,0),(3,0),(555832788460885,0),(598356606747805,0),(3,0),(5,0)] (by decide)
private lemma b_1_2_2_1_12:barrierHH2 35761809785 35302033536 2:=blockHH2 (n:=44) z_1_2_2_1_12_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_69:safe 35761809785 35302033536 3 69 44 :=
 scan_sound 35761809785 35302033536 3 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(1625962763235077,0),(7,0),(3,0),(5,0),(3973702361078605,0),(3,0),(33821513432537489,0),(65,0),(3,0),(3323800146889151,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(9030738724619543,0),(7,0),(3,0),(115,0),(11022295016425183,0),(3,0),(11,0),(5,0),(3,0),(2197271555849537,0),(247,0),(3,0),(5,0)] (by decide)
private lemma b_1_2_2_1_13:barrierHH2 35761809785 35302033536 3:=blockHH2 (n:=44) z_1_2_2_1_13_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_14_69:safe 35761809785 35302033536 4 69 15 :=
 scan_sound 35761809785 35302033536 4 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(79,0),(3,0),(264677212689842077,0),(5,0),(3,0),(348223265625434125,0),(7,0),(3,0),(5,0),(3028786859441217517,0)] (by decide)
private lemma b_1_2_2_1_14:barrierHH2 35761809785 35302033536 4:=blockHH2 (n:=15) z_1_2_2_1_14_69 (by decide)
private lemma b_1_2_2_1_15:barrierHH2 35761809785 35302033536 5:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_2_1_16:barrierHH2 35761809785 35302033536 6:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_2_1_1:certifiedHH2 35761809785 35302033536 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_2_2_1_11
 · exact b_1_2_2_1_12
 · exact b_1_2_2_1_13
 · exact b_1_2_2_1_14
 · exact b_1_2_2_1_15
 · exact b_1_2_2_1_16
private lemma row_1_2_2_1HH2:certifiedHH2 533758355 519147552 [67]:=branchHH2 (takeCaseHH2 row_1_2_2_1_1 (takeCaseHH2 (fun _ => quickHH2 334398517423 (by decide)) (takeCaseHH2 (fun _ => quickHH2 15997238380357 (by decide)) (takeCaseHH2 (fun _ => quickHH2 8316360051134743 (by decide)) (capEndHH2 (by decide))))))
private lemma row_1_2_2_2HH2:certifiedHH2 22951609265 22335143544 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 990198571207 (by decide)) (takeCaseHH2 (fun _ => quickHH2 3862757619397 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1024328334486607 (by decide)) (capEndHH2 (by decide)))))
private lemma row_1_2_2_3HH2:certifiedHH2 986919198395 960422971200 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 5520517278037 (by decide)) (takeCaseHH2 (fun _ => quickHH2 619701425850631 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_2_2_4HH2:certifiedHH2 42437525530985 41298199560408 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1384822157920543 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_2_2HH2:certifiedHH2 12412985 11798808 [43, 67]:=branchHH2 (takeCaseHH2 row_1_2_2_1HH2 (takeCaseHH2 row_1_2_2_2HH2 (takeCaseHH2 row_1_2_2_3HH2 (takeCaseHH2 row_1_2_2_4HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))))
private lemma row_1_2_3_1HH2:certifiedHH2 12276442165 11941332480 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 65547938459 (by decide)) (takeCaseHH2 (fun _ => quickHH2 6252105474761 (by decide)) (takeCaseHH2 (fun _ => quickHH2 120917927077379 (by decide)) (capEndHH2 (by decide)))))
private lemma row_1_2_3_2HH2:certifiedHH2 527887013095 513748690560 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 6606363726161 (by decide)) (takeCaseHH2 (fun _ => quickHH2 43500398537819 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_2_3_3HH2:certifiedHH2 22699141563085 22091465088000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 73906087865459 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_2_3_4HH2:certifiedHH2 976063087212655 949933270177920 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 12138739769327321 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_2_3HH2:certifiedHH2 285498655 271393920 [43, 67]:=branchHH2 (takeCaseHH2 row_1_2_3_1HH2 (takeCaseHH2 row_1_2_3_2HH2 (takeCaseHH2 row_1_2_3_3HH2 (takeCaseHH2 row_1_2_3_4HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))))
private lemma row_1_2_4_1HH2:certifiedHH2 282358169795 274651585824 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 12129971335837 (by decide)) (takeCaseHH2 (fun _ => quickHH2 272623119653503 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_2_4_2HH2:certifiedHH2 12141401301185 11816260271928 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 677624000968087 (by decide)) (takeCaseHH2 (fun _ => quickHH2 51371693589164413 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_2_4_3HH2:certifiedHH2 522080255950955 508105433774400 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 948922590387973 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_2_4HH2:certifiedHH2 6566469065 6242081496 [43, 67]:=branchHH2 (takeCaseHH2 row_1_2_4_1HH2 (takeCaseHH2 row_1_2_4_2HH2 (takeCaseHH2 row_1_2_4_3HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))
private lemma row_1_2_5_1HH2:certifiedHH2 6494237905285 6316987412736 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 13 (by decide)) (takeCaseHH2 (fun _ => quickHH2 13 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_2_5_2HH2:certifiedHH2 279252229927255 271774026643392 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 13 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_2_5HH2:certifiedHH2 151028788495 143567895744 [43, 67]:=branchHH2 (takeCaseHH2 row_1_2_5_1HH2 (takeCaseHH2 row_1_2_5_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_1_2_6_1HH2:certifiedHH2 149367471821555 145290711431712 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1918316953679437 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_2_6HH2:certifiedHH2 3473662135385 3302061623448 [43, 67]:=branchHH2 (takeCaseHH2 row_1_2_6_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_1_2_7HH2:certifiedHH2 79894229113855 75947417360640 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_1_2_8HH2:certifiedHH2 1837567269618665 1746790599316056 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_1_2_9HH2:certifiedHH2 42264047201229295 40176183784290624 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_1_2HH2:certifiedHH2 23465 21336 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_1_2_1HH2 (takeCaseHH2 row_1_2_2HH2 (takeCaseHH2 row_1_2_3HH2 (takeCaseHH2 row_1_2_4HH2 (takeCaseHH2 row_1_2_5HH2 (takeCaseHH2 row_1_2_6HH2 (takeCaseHH2 row_1_2_7HH2 (takeCaseHH2 row_1_2_8HH2 (takeCaseHH2 row_1_2_9HH2 (capEndHH2 (by decide)))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_69:safe 29542364605 29113835520 1 69 35 :=
 scan_sound 29542364605 29113835520 1 69 [(3,0),(276665123407,0),(401014802081,0),(3,0),(7,0),(435566596679,0),(3,0),(469856645971,0),(5,0),(3,0),(240730230289,0),(7,0),(3,0),(5,0),(482720624777,0),(3,0),(324894286645,0),(65,0),(3,0),(209049334267,0),(471137737709,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(214457575319,0),(3,0),(256091538979,0),(7,0),(3,0),(115,0)] (by decide)
private lemma b_1_3_1_1_11HH2:barrierHH2 29542364605 29113835520 1:=blockHH2 (n:=35) z_1_3_1_1_11_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_69:safe 29542364605 29113835520 2 69 35 :=
 scan_sound 29542364605 29113835520 2 69 [(3,0),(8818992011705,0),(27536892208025,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(17648371557497,0),(7,0),(3,0),(5,0),(18606916542761,0),(3,0),(26312381039249,0),(56296944059897,0),(3,0),(65,0),(63168524671361,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(52213111655657,0),(3,0),(4472417677793,0),(7,0),(3,0),(5681472170777,0)] (by decide)
private lemma b_1_3_1_1_12HH2:barrierHH2 29542364605 29113835520 2:=blockHH2 (n:=35) z_1_3_1_1_12_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_69:safe 29542364605 29113835520 3 69 35 :=
 scan_sound 29542364605 29113835520 3 69 [(3,0),(1227720895411711,0),(65,0),(3,0),(7,0),(2495588900850599,0),(3,0),(65,0),(5,0),(3,0),(1750562062049569,0),(7,0),(3,0),(5,0),(219685351921097,0),(3,0),(3944586524293309,0),(65,0),(3,0),(2413807500214867,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(10070531415195287,0),(3,0),(10227805277433547,0),(7,0),(3,0),(115,0)] (by decide)
private lemma b_1_3_1_1_13HH2:barrierHH2 29542364605 29113835520 3:=blockHH2 (n:=35) z_1_3_1_1_13_69 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_69:safe 29542364605 29113835520 4 69 17 :=
 scan_sound 29542364605 29113835520 4 69 [(3,0),(130631679957110921,0),(137463957159384137,0),(3,0),(7,0),(108596316435157289,0),(3,0),(115879764721030745,0),(5,0),(3,0),(295024911836065289,0),(7,0),(3,0),(5,0),(230805438983433833,0),(3,0),(502775984629945721,0)] (by decide)
private lemma b_1_3_1_1_14HH2:barrierHH2 29542364605 29113835520 4:=blockHH2 (n:=17) z_1_3_1_1_14_69 (by decide)
private lemma b_1_3_1_1_15HH2:barrierHH2 29542364605 29113835520 5:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16HH2:barrierHH2 29542364605 29113835520 6:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1HH2:certifiedHH2 29542364605 29113835520 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_3_1_1_11HH2
 · exact b_1_3_1_1_12HH2
 · exact b_1_3_1_1_13HH2
 · exact b_1_3_1_1_14HH2
 · exact b_1_3_1_1_15HH2
 · exact b_1_3_1_1_16HH2
private lemma row_1_3_1_1HH2:certifiedHH2 440930815 428144640 [67]:=branchHH2 (takeCaseHH2 row_1_3_1_1_1HH2 (takeCaseHH2 (fun _ => quickHH2 89969661539 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1386528769889 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1457062774751627 (by decide)) (capEndHH2 (by decide))))))
private lemma row_1_3_1_2HH2:certifiedHH2 18960025045 18419950080 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 250015520315 (by decide)) (takeCaseHH2 (fun _ => quickHH2 4228003469993 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1106159552742563 (by decide)) (capEndHH2 (by decide)))))
private lemma row_1_3_1_3HH2:certifiedHH2 815281076935 792067584000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1281920504369 (by decide)) (takeCaseHH2 (fun _ => quickHH2 3081006339707 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_3_1_4HH2:certifiedHH2 35057086308205 34058915842560 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 372240077092115 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_3_1HH2:certifiedHH2 10254205 9730560 [43, 67]:=branchHH2 (takeCaseHH2 row_1_3_1_1HH2 (takeCaseHH2 row_1_3_1_2HH2 (takeCaseHH2 row_1_3_1_3HH2 (takeCaseHH2 row_1_3_1_4HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))))
private lemma row_1_3_2_1HH2:certifiedHH2 10141408745 9865166080 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 73317184511 (by decide)) (takeCaseHH2 (fun _ => quickHH2 8756090527381 (by decide)) (takeCaseHH2 (fun _ => quickHH2 113541373380423 (by decide)) (capEndHH2 (by decide)))))
private lemma row_1_3_2_2HH2:certifiedHH2 436080576035 424426349760 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 4554564708733 (by decide)) (takeCaseHH2 (fun _ => quickHH2 243091972561663 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_3_2_3HH2:certifiedHH2 18751464769505 18250557248000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 226270237664503 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_3_2_4HH2:certifiedHH2 806312985088715 784774185872320 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 10108433444299621 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_3_2HH2:certifiedHH2 235846715 224208320 [43, 67]:=branchHH2 (takeCaseHH2 row_1_3_2_1HH2 (takeCaseHH2 row_1_3_2_2HH2 (takeCaseHH2 row_1_3_2_3HH2 (takeCaseHH2 row_1_3_2_4HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))))
private lemma row_1_3_3_1HH2:certifiedHH2 233252401135 226916659200 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 2430036864089 (by decide)) (takeCaseHH2 (fun _ => quickHH2 130369747256627 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_3_3_2HH2:certifiedHH2 10029853248805 9762573542400 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 7018104504203 (by decide)) (takeCaseHH2 (fun _ => quickHH2 2639554929566489 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_3_3_3HH2:certifiedHH2 431283689698615 419795819520000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 2306172625776161 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_3_3HH2:certifiedHH2 5424474445 5157196800 [43, 67]:=branchHH2 (takeCaseHH2 row_1_3_3_1HH2 (takeCaseHH2 row_1_3_3_2HH2 (takeCaseHH2 row_1_3_3_3HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))
private lemma row_1_3_4_1HH2:certifiedHH2 5364805226105 5219101000960 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 49551821984015 (by decide)) (takeCaseHH2 (fun _ => quickHH2 312592548794437 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_3_4_2HH2:certifiedHH2 230686624722515 224539958973120 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 247668273033133 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_3_4HH2:certifiedHH2 124762912235 118615931840 [43, 67]:=branchHH2 (takeCaseHH2 row_1_3_4_1HH2 (takeCaseHH2 row_1_3_4_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_1_3_5_1HH2:certifiedHH2 123390520200415 120039340861440 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 65 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_3_5HH2:certifiedHH2 2869546981405 2728166837760 [43, 67]:=branchHH2 (takeCaseHH2 row_1_3_5_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_1_3_6HH2:certifiedHH2 65999580572315 62747837673920 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_1_3_7HH2:certifiedHH2 1517990353163245 1443200266905600 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_1_3_8HH2:certifiedHH2 34913778122754635 33193606139234240 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_1_3HH2:certifiedHH2 445835 405440 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_1_3_1HH2 (takeCaseHH2 row_1_3_2HH2 (takeCaseHH2 row_1_3_3HH2 (takeCaseHH2 row_1_3_4HH2 (takeCaseHH2 row_1_3_5HH2 (takeCaseHH2 row_1_3_6HH2 (takeCaseHH2 row_1_3_7HH2 (takeCaseHH2 row_1_3_8HH2 (capEndHH2 (by decide))))))))))
private lemma row_1_4_1_1HH2:certifiedHH2 8377685485 8134807296 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 267468988307 (by decide)) (takeCaseHH2 (fun _ => quickHH2 15321227137649 (by decide)) (takeCaseHH2 (fun _ => quickHH2 154671512582459 (by decide)) (capEndHH2 (by decide)))))
private lemma row_1_4_1_2HH2:certifiedHH2 360240475855 349981595712 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 17905496397113 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1166640985393043 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_4_1_3HH2:certifiedHH2 15490340461765 15049393497600 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 160286610189611 (by decide)) (takeCaseHH2 (fun _ => quickHH2 5480641111967993 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_4_1_4HH2:certifiedHH2 666084639855895 647124105278784 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 14135141385787649 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_4_1HH2:certifiedHH2 194829895 184881984 [43, 67]:=branchHH2 (takeCaseHH2 row_1_4_1_1HH2 (takeCaseHH2 row_1_4_1_2HH2 (takeCaseHH2 row_1_4_1_3HH2 (takeCaseHH2 row_1_4_1_4HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))))
private lemma row_1_4_2_1HH2:certifiedHH2 192686766155 187439518112 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 10671115090277 (by decide)) (takeCaseHH2 (fun _ => quickHH2 811713634099735 (by decide)) (takeCaseHH2 (fun _ => quickHH2 4445023363354237 (by decide)) (capEndHH2 (by decide)))))
private lemma row_1_4_2_2HH2:certifiedHH2 8285530944665 8064159267864 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 26689818418639 (by decide)) (takeCaseHH2 (fun _ => quickHH2 30312730519296949 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_4_2_3HH2:certifiedHH2 356277830620595 346763108507200 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 4633959540676877 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_4_2HH2:certifiedHH2 4481087585 4259989048 [43, 67]:=branchHH2 (takeCaseHH2 row_1_4_2_1HH2 (takeCaseHH2 row_1_4_2_2HH2 (takeCaseHH2 row_1_4_2_3HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))
private lemma row_1_4_3_1HH2:certifiedHH2 4431795621565 4311447866880 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 30845049913187 (by decide)) (takeCaseHH2 (fun _ => quickHH2 909197754274913 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_4_3_2HH2:certifiedHH2 190567211727295 185490245727360 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1595719690626473 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_4_3HH2:certifiedHH2 103065014455 97987451520 [43, 67]:=branchHH2 (takeCaseHH2 row_1_4_3_1HH2 (takeCaseHH2 row_1_4_3_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_1_4_4_1HH2:certifiedHH2 101931299295995 99163639888544 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 4509738476482837 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_4_4HH2:certifiedHH2 2370495332465 2253719088376 [43, 67]:=branchHH2 (takeCaseHH2 row_1_4_4_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_1_4_5HH2:certifiedHH2 54521392646695 51835546736064 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_1_4_6HH2:certifiedHH2 1253992030873985 1192217582632888 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_1_4_7HH2:certifiedHH2 28841816710101655 27421004408259840 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_1_4HH2:certifiedHH2 8470865 7703416 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_1_4_1HH2 (takeCaseHH2 row_1_4_2HH2 (takeCaseHH2 row_1_4_3HH2 (takeCaseHH2 row_1_4_4HH2 (takeCaseHH2 row_1_4_5HH2 (takeCaseHH2 row_1_4_6HH2 (takeCaseHH2 row_1_4_7HH2 (capEndHH2 (by decide)))))))))
private lemma row_1_5_1_1HH2:certifiedHH2 159176024215 154561397760 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 282972454529 (by decide)) (takeCaseHH2 (fun _ => quickHH2 44528056325099 (by decide)) (takeCaseHH2 (fun _ => quickHH2 4399852002705209 (by decide)) (capEndHH2 (by decide)))))
private lemma row_1_5_1_2HH2:certifiedHH2 6844569041245 6649652862720 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 244337357315 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1772523204086849 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_5_1_3HH2:certifiedHH2 294316468773535 285938585856000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 3410233069685129 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_5_1HH2:certifiedHH2 3701768005 3512759040 [43, 67]:=branchHH2 (takeCaseHH2 row_1_5_1_1HH2 (takeCaseHH2 row_1_5_1_2HH2 (takeCaseHH2 row_1_5_1_3HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))
private lemma row_1_5_2_1HH2:certifiedHH2 3661048556945 3561352206720 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 5476832568103 (by decide)) (takeCaseHH2 (fun _ => quickHH2 2710823579993293 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_5_2_2HH2:certifiedHH2 157425087948635 153219084711840 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 192021759068917 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_5_2HH2:certifiedHH2 85140664115 80939822880 [43, 67]:=branchHH2 (takeCaseHH2 row_1_5_2_1HH2 (takeCaseHH2 row_1_5_2_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_1_5_3_1HH2:certifiedHH2 84204116809735 81917540812800 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 453436109604209 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_5_3HH2:certifiedHH2 1958235274645 1861762291200 [43, 67]:=branchHH2 (takeCaseHH2 row_1_5_3_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_1_5_4HH2:certifiedHH2 45039411316835 42820679062560 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_1_5_5HH2:certifiedHH2 1035906460287205 984875764803840 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_1_5_6HH2:certifiedHH2 23825848586605715 22652142736853280 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_1_5HH2:certifiedHH2 160946435 146364960 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_1_5_1HH2 (takeCaseHH2 row_1_5_2HH2 (takeCaseHH2 row_1_5_3HH2 (takeCaseHH2 row_1_5_4HH2 (takeCaseHH2 row_1_5_5HH2 (takeCaseHH2 row_1_5_6HH2 (capEndHH2 (by decide))))))))
private lemma row_1_6_1_1HH2:certifiedHH2 3024344460085 2936666616576 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 43551711706523 (by decide)) (takeCaseHH2 (fun _ => quickHH2 5158313221155785 (by decide)) (capEndHH2 (by decide))))
private lemma row_1_6_1_2HH2:certifiedHH2 130046811783655 126343406935872 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 4383605926998353 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_6_1HH2:certifiedHH2 70333592095 66742423104 [43, 67]:=branchHH2 (takeCaseHH2 row_1_6_1_1HH2 (takeCaseHH2 row_1_6_1_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_1_6_2_1HH2:certifiedHH2 69559922581955 67665693290272 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 2482504355781789 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_6_2HH2:certifiedHH2 1617672618185 1537856665688 [43, 67]:=branchHH2 (takeCaseHH2 row_1_6_2_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_1_6_3HH2:certifiedHH2 37206470218255 35373484245120 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_1_6_4HH2:certifiedHH2 855748815019865 813592918572056 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_1_6_5HH2:certifiedHH2 19682222745456895 18712639908091584 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_1_6HH2:certifiedHH2 3057982265 2780934296 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_1_6_1HH2 (takeCaseHH2 row_1_6_2HH2 (takeCaseHH2 row_1_6_3HH2 (takeCaseHH2 row_1_6_4HH2 (takeCaseHH2 row_1_6_5HH2 (capEndHH2 (by decide)))))))
private lemma row_1_7_1_1HH2:certifiedHH2 57462544741615 55796665774080 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 83823826295129 (by decide)) (capEndHH2 (by decide)))
private lemma row_1_7_1HH2:certifiedHH2 1336338249805 1268106040320 [43, 67]:=branchHH2 (takeCaseHH2 row_1_7_1_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_1_7_2HH2:certifiedHH2 30735779745515 29219276679040 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_1_7_3HH2:certifiedHH2 706922934146845 672096201369600 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_1_7_4HH2:certifiedHH2 16259227485377435 15458265469252480 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_1_7HH2:certifiedHH2 58101663035 52837751680 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_1_7_1HH2 (takeCaseHH2 row_1_7_2HH2 (takeCaseHH2 row_1_7_3HH2 (takeCaseHH2 row_1_7_4HH2 (capEndHH2 (by decide))))))
private lemma row_1_8_1HH2:certifiedHH2 25390426746295 24094014767424 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_1_8_2HH2:certifiedHH2 583979815164785 555166256932728 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_1_8_3HH2:certifiedHH2 13431535748790055 12769827826734720 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_1_8HH2:certifiedHH2 1103931597665 1003917281976 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_1_8_1HH2 (takeCaseHH2 row_1_8_2HH2 (takeCaseHH2 row_1_8_3HH2 (capEndHH2 (by decide)))))
private lemma row_1_9_1HH2:certifiedHH2 482418108179605 457786280582400 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_1_9_2HH2:certifiedHH2 11095616488130915 10548158881752800 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_1_9HH2:certifiedHH2 20974700355635 19074428357600 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_1_9_1HH2 (takeCaseHH2 row_1_9_2HH2 (capEndHH2 (by decide))))
private lemma row_1_10_1HH2:certifiedHH2 9165944055412495 8697939331066944 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_1_10HH2:certifiedHH2 398519306757065 362414138794456 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_1_10_1HH2 (capEndHH2 (by decide)))
private lemma row_1_11HH2:certifiedHH2 7571866828384235 6885868637094720 [23, 43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_1HH2:certifiedHH2 65 56 [19, 23, 43, 67]:=branchHH2 (takeCaseHH2 row_1_1HH2 (takeCaseHH2 row_1_2HH2 (takeCaseHH2 row_1_3HH2 (takeCaseHH2 row_1_4HH2 (takeCaseHH2 row_1_5HH2 (takeCaseHH2 row_1_6HH2 (takeCaseHH2 row_1_7HH2 (takeCaseHH2 row_1_8HH2 (takeCaseHH2 row_1_9HH2 (takeCaseHH2 row_1_10HH2 (takeCaseHH2 row_1_11HH2 (capEndHH2 (by decide)))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_69:safe 1063852465 1051269120 1 69 48 :=
 scan_sound 1063852465 1051269120 1 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(16225322653,1),(7,0),(3,0),(5,0),(1192474805,0),(3,0),(9201508465,0),(65,0),(3,0),(15264319231,0),(7905051593,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(4867533035,0),(3,0),(23985218311,0),(7,0),(3,0),(115,0),(556862303,0),(3,0),(11,0),(5,0),(3,0),(20994542593,0),(95,0),(3,0),(5,0),(25075306073,0),(3,0),(7,0),(4984363367,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_165:safe 1063852465 1051269120 1 165 2 :=
 scan_sound 1063852465 1051269120 1 165 [(3,0),(33212732515,0)] (by decide)
private lemma b_2_1_1_1_11:barrierHH2 1063852465 1051269120 1:=blockHH2 (n:=50) (join z_2_1_1_1_11_69 z_2_1_1_1_11_165) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_69:safe 1063852465 1051269120 2 69 48 :=
 scan_sound 1063852465 1051269120 2 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(438337101797,0),(7,0),(3,0),(5,0),(412367728853,0),(3,0),(1002356511005,0),(256574454629,0),(3,0),(65,0),(496200177485,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2864889055637,0),(3,0),(296181957677,0),(7,0),(3,0),(1235746917893,0),(65,0),(3,0),(11,0),(5,0),(3,0),(2521774280381,0),(2524353260357,0),(3,0),(5,0),(5154935308781,0),(3,0),(7,0),(6365,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_165:safe 1063852465 1051269120 2 165 2 :=
 scan_sound 1063852465 1051269120 2 165 [(3,0),(5021037533669,0)] (by decide)
private lemma b_2_1_1_1_12:barrierHH2 1063852465 1051269120 2:=blockHH2 (n:=50) (join z_2_1_1_1_12_69 z_2_1_1_1_12_165) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_69:safe 1063852465 1051269120 3 69 48 :=
 scan_sound 1063852465 1051269120 3 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(114306298182253,0),(7,0),(3,0),(5,0),(166864059423989,0),(3,0),(103102270436953,0),(65,0),(3,0),(111138765620599,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(201535698621419,0),(3,0),(125502794156431,0),(7,0),(3,0),(115,0),(523599804243863,0),(3,0),(11,0),(5,0),(3,0),(267678084467593,0),(1235,0),(3,0),(5,0),(594496176872849,0),(3,0),(7,0),(322506373271471,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_165:safe 1063852465 1051269120 3 165 2 :=
 scan_sound 1063852465 1051269120 3 165 [(3,0),(418069467653779,0)] (by decide)
private lemma b_2_1_1_1_13:barrierHH2 1063852465 1051269120 3:=blockHH2 (n:=50) (join z_2_1_1_1_13_69 z_2_1_1_1_13_165) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_69:safe 1063852465 1051269120 4 69 48 :=
 scan_sound 1063852465 1051269120 4 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(8251265575858229,0),(7,0),(3,0),(5,0),(9272711579204885,0),(3,0),(8655442412244197,0),(2238404463480629,0),(3,0),(7543340394832421,0),(27190945605723461,0),(3,0),(32274548842203605,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(26372657602389653,0),(3,0),(34149361878189317,0),(7,0),(3,0),(3386026185792629,0),(34728201059254949,0),(3,0),(11,0),(5,0),(3,0),(60361899292182053,0),(96693049470623477,0),(3,0),(5,0),(31785660634823813,0),(3,0),(7,0),(10202681303310725,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_165:safe 1063852465 1051269120 4 165 2 :=
 scan_sound 1063852465 1051269120 4 165 [(3,0),(64083999392117813,0)] (by decide)
private lemma b_2_1_1_1_14:barrierHH2 1063852465 1051269120 4:=blockHH2 (n:=50) (join z_2_1_1_1_14_69 z_2_1_1_1_14_165) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_69:safe 1063852465 1051269120 5 69 7 :=
 scan_sound 1063852465 1051269120 5 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0)] (by decide)
private lemma b_2_1_1_1_15:barrierHH2 1063852465 1051269120 5:=blockHH2 (n:=7) z_2_1_1_1_15_69 (by decide)
private lemma b_2_1_1_1_16:barrierHH2 1063852465 1051269120 6:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1:certifiedHH2 1063852465 1051269120 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_2_1_1_1_11
 · exact b_2_1_1_1_12
 · exact b_2_1_1_1_13
 · exact b_2_1_1_1_14
 · exact b_2_1_1_1_15
 · exact b_2_1_1_1_16
private lemma row_2_1_1_1HH2:certifiedHH2 15878395 15459840 [67]:=branchHH2 (takeCaseHH2 row_2_1_1_1_1 (takeCaseHH2 (fun _ => quickHH2 4867350599 (by decide)) (takeCaseHH2 (fun _ => quickHH2 94033816493 (by decide)) (takeCaseHH2 (fun _ => quickHH2 22272804552527 (by decide)) (takeCaseHH2 (fun _ => quickHH2 753295007192069 (by decide)) (capEndHH2 (by decide)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_69:safe 45745655995 45228464640 1 69 48 :=
 scan_sound 45745655995 45228464640 1 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(495461745751,0),(7,0),(3,0),(5,0),(841418862239,0),(3,0),(57750636499,0),(65,0),(3,0),(325375835773,0),(521564425691,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(738243697217,0),(3,0),(169645876885,0),(7,0),(3,0),(115,0),(1264107391901,0),(3,0),(11,0),(5,0),(3,0),(758552184451,0),(95,0),(3,0),(5,0),(549241611659,0),(3,0),(7,0),(327910072757,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_165:safe 45745655995 45228464640 1 165 6 :=
 scan_sound 45745655995 45228464640 1 165 [(3,0),(1129510041769,0),(13,0),(3,0),(785710809115,0),(5,0)] (by decide)
private lemma b_2_1_1_2_11:barrierHH2 45745655995 45228464640 1:=blockHH2 (n:=54) (join z_2_1_1_2_11_69 z_2_1_1_2_11_165) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_69:safe 45745655995 45228464640 2 69 48 :=
 scan_sound 45745655995 45228464640 2 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(36056210598959,0),(7,0),(3,0),(5,0),(44007204586751,0),(3,0),(48222265174487,0),(7163326620335,0),(3,0),(65,0),(97634284862567,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(123080157628223,0),(3,0),(143308617408263,0),(7,0),(3,0),(131267245395599,0),(65,0),(3,0),(11,0),(5,0),(3,0),(87349937610935,0),(171354637513295,0),(3,0),(5,0),(119859217729607,0),(3,0),(7,0),(6365,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_165:safe 45745655995 45228464640 2 165 6 :=
 scan_sound 45745655995 45228464640 2 165 [(3,0),(101960281032239,0),(13,0),(3,0),(208704938862311,0),(5,0)] (by decide)
private lemma b_2_1_1_2_12:barrierHH2 45745655995 45228464640 2:=blockHH2 (n:=54) (join z_2_1_1_2_12_69 z_2_1_1_2_12_165) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_69:safe 45745655995 45228464640 3 69 48 :=
 scan_sound 45745655995 45228464640 3 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(3961639072641991,0),(7,0),(3,0),(5,0),(1647862272661343,0),(3,0),(9385084278367627,0),(65,0),(3,0),(6313490770501093,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(17829109016156993,0),(3,0),(10895515294107181,0),(7,0),(3,0),(115,0),(3333011288763461,0),(3,0),(11,0),(5,0),(3,0),(19343373169517851,0),(1235,0),(3,0),(5,0),(28044299756494643,0),(3,0),(7,0),(10537238643808397,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_165:safe 45745655995 45228464640 3 165 6 :=
 scan_sound 45745655995 45228464640 3 165 [(3,0),(26030764306061113,0),(13,0),(3,0),(10257133813524067,0),(5,0)] (by decide)
private lemma b_2_1_1_2_13:barrierHH2 45745655995 45228464640 3:=blockHH2 (n:=54) (join z_2_1_1_2_13_69 z_2_1_1_2_13_165) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_69:safe 45745655995 45228464640 4 69 13 :=
 scan_sound 45745655995 45228464640 4 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(120309525549210911,0),(7,0),(3,0)] (by decide)
private lemma b_2_1_1_2_14:barrierHH2 45745655995 45228464640 4:=blockHH2 (n:=13) z_2_1_1_2_14_69 (by decide)
private lemma b_2_1_1_2_15:barrierHH2 45745655995 45228464640 5:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16:barrierHH2 45745655995 45228464640 6:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1:certifiedHH2 45745655995 45228464640 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_2_1_1_2_11
 · exact b_2_1_1_2_12
 · exact b_2_1_1_2_13
 · exact b_2_1_1_2_14
 · exact b_2_1_1_2_15
 · exact b_2_1_1_2_16
private lemma row_2_1_1_2HH2:certifiedHH2 682770985 665124480 [67]:=branchHH2 (takeCaseHH2 row_2_1_1_2_1 (takeCaseHH2 (fun _ => quickHH2 202401427157 (by decide)) (takeCaseHH2 (fun _ => quickHH2 24805681538951 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1288765445941229 (by decide)) (capEndHH2 (by decide))))))
private lemma row_2_1_1_3HH2:certifiedHH2 29359152355 28600704000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 315184940093 (by decide)) (takeCaseHH2 (fun _ => quickHH2 16111766993279 (by decide)) (takeCaseHH2 (fun _ => quickHH2 309009405756437 (by decide)) (capEndHH2 (by decide)))))
private lemma row_2_1_1_4HH2:certifiedHH2 1262443551265 1229830623360 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 6393489185591 (by decide)) (takeCaseHH2 (fun _ => quickHH2 998574717068669 (by decide)) (capEndHH2 (by decide))))
private lemma row_2_1_1_5HH2:certifiedHH2 54285072704395 52882717155840 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 65 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_1_1HH2:certifiedHH2 369265 351360 [43, 67]:=branchHH2 (takeCaseHH2 row_2_1_1_1HH2 (takeCaseHH2 row_2_1_1_2HH2 (takeCaseHH2 row_2_1_1_3HH2 (takeCaseHH2 row_2_1_1_4HH2 (takeCaseHH2 row_2_1_1_5HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_69:safe 24468606695 24222992640 1 69 48 :=
 scan_sound 24468606695 24222992640 1 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(306703321271,0),(65,0),(3,0),(196597376345,0),(524911752991,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(250322267725,0),(3,0),(252885780113,0),(7,0),(3,0),(115,0),(56815597561,0),(3,0),(11,0),(5,0),(3,0),(191512468391,0),(95,0),(3,0),(5,0),(564508012303,0),(3,0),(7,0),(397380090673,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_165:safe 24468606695 24222992640 1 165 17 :=
 scan_sound 24468606695 24222992640 1 165 [(3,0),(727157959061,0),(13,0),(3,0),(415799256671,0),(5,0),(3,0),(149672080001,0),(65,0),(3,0),(5,0),(11,0),(3,0),(575521534349,0),(751644200947,0),(3,0),(200623894679,0)] (by decide)
private lemma b_2_1_2_1_11:barrierHH2 24468606695 24222992640 1:=blockHH2 (n:=65) (join z_2_1_2_1_11_69 z_2_1_2_1_11_165) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_69:safe 24468606695 24222992640 2 69 48 :=
 scan_sound 24468606695 24222992640 2 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(19802718985195,0),(39881954857699,0),(3,0),(65,0),(16906908834619,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(29809984708915,0),(3,0),(27519397991515,0),(7,0),(3,0),(47000791422787,0),(65,0),(3,0),(11,0),(5,0),(3,0),(103215131816779,0),(80078993141251,0),(3,0),(5,0),(74756676598939,0),(3,0),(7,0),(6365,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_165:safe 24468606695 24222992640 2 165 17 :=
 scan_sound 24468606695 24222992640 2 165 [(3,0),(58119171855715,0),(13,0),(3,0),(11672705276347,0),(5,0),(3,0),(98091127635451,0),(27932392812427,0),(3,0),(5,0),(11,0),(3,0),(845,0),(24853145660083,0),(3,0),(95,0)] (by decide)
private lemma b_2_1_2_1_12:barrierHH2 24468606695 24222992640 2:=blockHH2 (n:=65) (join z_2_1_2_1_12_69 z_2_1_2_1_12_165) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_69:safe 24468606695 24222992640 3 69 48 :=
 scan_sound 24468606695 24222992640 3 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(1450009280913167,0),(65,0),(3,0),(1696244374993313,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(545094208699213,0),(3,0),(3642464450854217,0),(7,0),(3,0),(115,0),(9224824524915841,0),(3,0),(11,0),(5,0),(3,0),(11180721819146591,0),(1235,0),(3,0),(5,0),(18788779160359063,0),(3,0),(7,0),(11842993553939497,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_165:safe 24468606695 24222992640 3 165 17 :=
 scan_sound 24468606695 24222992640 3 165 [(3,0),(13431901764304613,0),(13,0),(3,0),(7846063173184007,0),(5,0),(3,0),(20994770959885721,0),(65,0),(3,0),(5,0),(11,0),(3,0),(6274088133621005,0),(1094841390934387,0),(3,0),(10250528971648943,0)] (by decide)
private lemma b_2_1_2_1_13:barrierHH2 24468606695 24222992640 3:=blockHH2 (n:=65) (join z_2_1_2_1_13_69 z_2_1_2_1_13_165) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_69:safe 24468606695 24222992640 4 69 19 :=
 scan_sound 24468606695 24222992640 4 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(188768827033254499,0),(321744385593512083,0),(3,0)] (by decide)
private lemma b_2_1_2_1_14:barrierHH2 24468606695 24222992640 4:=blockHH2 (n:=19) z_2_1_2_1_14_69 (by decide)
private lemma b_2_1_2_1_15:barrierHH2 24468606695 24222992640 5:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16:barrierHH2 24468606695 24222992640 6:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1:certifiedHH2 24468606695 24222992640 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_2_1_2_1_11
 · exact b_2_1_2_1_12
 · exact b_2_1_2_1_13
 · exact b_2_1_2_1_14
 · exact b_2_1_2_1_15
 · exact b_2_1_2_1_16
private lemma row_2_1_2_1HH2:certifiedHH2 365203085 356220480 [67]:=branchHH2 (takeCaseHH2 row_2_1_2_1_1 (takeCaseHH2 (fun _ => quickHH2 146677173457 (by decide)) (takeCaseHH2 (fun _ => quickHH2 2519817329371 (by decide)) (takeCaseHH2 (fun _ => quickHH2 512015389886089 (by decide)) (capEndHH2 (by decide))))))
private lemma row_2_1_2_2HH2:certifiedHH2 15703732655 15325576560 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 139873974553 (by decide)) (takeCaseHH2 (fun _ => quickHH2 12928868389699 (by decide)) (takeCaseHH2 (fun _ => quickHH2 544968493283857 (by decide)) (capEndHH2 (by decide)))))
private lemma row_2_1_2_3HH2:certifiedHH2 675260504165 659007888000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 2181222553291 (by decide)) (takeCaseHH2 (fun _ => quickHH2 443550765747673 (by decide)) (capEndHH2 (by decide))))
private lemma row_2_1_2_4HH2:certifiedHH2 29036201679095 28337347279920 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 256678056765793 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_1_2HH2:certifiedHH2 8493095 8095920 [43, 67]:=branchHH2 (takeCaseHH2 row_2_1_2_1HH2 (takeCaseHH2 row_2_1_2_2HH2 (takeCaseHH2 row_2_1_2_3HH2 (takeCaseHH2 row_2_1_2_4HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))))
private lemma row_2_1_3_1HH2:certifiedHH2 8399670955 8193715200 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 6203539013 (by decide)) (takeCaseHH2 (fun _ => quickHH2 215941953239 (by decide)) (takeCaseHH2 (fun _ => quickHH2 468980883039197 (by decide)) (capEndHH2 (by decide)))))
private lemma row_2_1_3_2HH2:certifiedHH2 361185851065 352515974400 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 3144871374671 (by decide)) (takeCaseHH2 (fun _ => quickHH2 308408971627013 (by decide)) (capEndHH2 (by decide))))
private lemma row_2_1_3_3HH2:certifiedHH2 15530991595795 15158373120000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 76352602686317 (by decide)) (takeCaseHH2 (fun _ => quickHH2 8887339905028751 (by decide)) (capEndHH2 (by decide))))
private lemma row_2_1_3_4HH2:certifiedHH2 667832638619185 651810230380800 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 7402160348516039 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_1_3HH2:certifiedHH2 195341185 186220800 [43, 67]:=branchHH2 (takeCaseHH2 row_2_1_3_1HH2 (takeCaseHH2 row_2_1_3_2HH2 (takeCaseHH2 row_2_1_3_3HH2 (takeCaseHH2 row_2_1_3_4HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))))
private lemma row_2_1_4_1HH2:certifiedHH2 193192431965 188456093760 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 677824855555 (by decide)) (takeCaseHH2 (fun _ => quickHH2 9338412152257 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1982291320567339 (by decide)) (capEndHH2 (by decide)))))
private lemma row_2_1_4_2HH2:certifiedHH2 8307274574495 8107895124720 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 85291149726985 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1866597137032627 (by decide)) (capEndHH2 (by decide))))
private lemma row_2_1_4_3HH2:certifiedHH2 357212806703285 348643773456000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 2295136866602779 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_1_4HH2:certifiedHH2 4492847255 4283093040 [43, 67]:=branchHH2 (takeCaseHH2 row_2_1_4_1HH2 (takeCaseHH2 row_2_1_4_2HH2 (takeCaseHH2 row_2_1_4_3HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))
private lemma row_2_1_5_1HH2:certifiedHH2 4443425935195 4334490800640 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 845 (by decide)) (takeCaseHH2 (fun _ => quickHH2 845 (by decide)) (capEndHH2 (by decide))))
private lemma row_2_1_5_2HH2:certifiedHH2 191067315213385 186481615582080 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 845 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_1_5HH2:certifiedHH2 103335486865 98511154560 [43, 67]:=branchHH2 (takeCaseHH2 row_2_1_5_1HH2 (takeCaseHH2 row_2_1_5_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_2_1_6_1HH2:certifiedHH2 102198796509485 99693289058880 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 18517460515027 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_1_6HH2:certifiedHH2 2376716197895 2265756569520 [43, 67]:=branchHH2 (takeCaseHH2 row_2_1_6_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_2_1_7HH2:certifiedHH2 54664472551585 52112401113600 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_2_1_8HH2:certifiedHH2 1257282868686455 1198585225627440 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_2_1_9HH2:certifiedHH2 28917505979788465 27567460189445760 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_2_1HH2:certifiedHH2 16055 14640 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_2_1_1HH2 (takeCaseHH2 row_2_1_2HH2 (takeCaseHH2 row_2_1_3HH2 (takeCaseHH2 row_2_1_4HH2 (takeCaseHH2 row_2_1_5HH2 (takeCaseHH2 row_2_1_6HH2 (takeCaseHH2 row_2_1_7HH2 (takeCaseHH2 row_2_1_8HH2 (takeCaseHH2 row_2_1_9HH2 (capEndHH2 (by decide)))))))))))
private lemma row_2_2_1_1HH2:certifiedHH2 301689505 294509952 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1880054711 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1203105610109 (by decide)) (takeCaseHH2 (fun _ => quickHH2 11489937025343 (by decide)) (takeCaseHH2 (fun _ => quickHH2 3878604219187925 (by decide)) (capEndHH2 (by decide))))))
private lemma row_2_2_1_2HH2:certifiedHH2 12972648715 12670621344 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 73111454501 (by decide)) (takeCaseHH2 (fun _ => quickHH2 19727924852087 (by decide)) (takeCaseHH2 (fun _ => quickHH2 745631833034045 (by decide)) (capEndHH2 (by decide)))))
private lemma row_2_2_1_3HH2:certifiedHH2 557823894745 544843411200 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 4181633939567 (by decide)) (takeCaseHH2 (fun _ => quickHH2 437327711904101 (by decide)) (capEndHH2 (by decide))))
private lemma row_2_2_1_4HH2:certifiedHH2 23986427474035 23428273375008 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 363240098006093 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_2_1_5HH2:certifiedHH2 1031416381383505 1007415761818752 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 13 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_2_1HH2:certifiedHH2 7016035 6693408 [43, 67]:=branchHH2 (takeCaseHH2 row_2_2_1_1HH2 (takeCaseHH2 row_2_2_1_2HH2 (takeCaseHH2 row_2_2_1_3HH2 (takeCaseHH2 row_2_2_1_4HH2 (takeCaseHH2 row_2_2_1_5HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))))
private lemma row_2_2_2_1HH2:certifiedHH2 6938858615 6786000144 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 320798810977 (by decide)) (takeCaseHH2 (fun _ => quickHH2 10268663901547 (by decide)) (takeCaseHH2 (fun _ => quickHH2 53311142559385 (by decide)) (capEndHH2 (by decide)))))
private lemma row_2_2_2_2HH2:certifiedHH2 298370920445 291952233468 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 4924613357875 (by decide)) (takeCaseHH2 (fun _ => quickHH2 444891053104549 (by decide)) (capEndHH2 (by decide))))
private lemma row_2_2_2_3HH2:certifiedHH2 12829949579135 12554100266400 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 21955016287849 (by decide)) (takeCaseHH2 (fun _ => quickHH2 10436195226469987 (by decide)) (capEndHH2 (by decide))))
private lemma row_2_2_2_4HH2:certifiedHH2 551687831902805 539826465682476 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 24455217120004987 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_2_2HH2:certifiedHH2 161368805 154227276 [43, 67]:=branchHH2 (takeCaseHH2 row_2_2_2_1HH2 (takeCaseHH2 row_2_2_2_2HH2 (takeCaseHH2 row_2_2_2_3HH2 (takeCaseHH2 row_2_2_2_4HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))))
private lemma row_2_2_3_1HH2:certifiedHH2 159593748145 156090274560 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 960716173127 (by decide)) (takeCaseHH2 (fun _ => quickHH2 114995094699437 (by decide)) (takeCaseHH2 (fun _ => quickHH2 5586368703015503 (by decide)) (capEndHH2 (by decide)))))
private lemma row_2_2_3_2HH2:certifiedHH2 6862531170235 6715429312320 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 24540329363285 (by decide)) (takeCaseHH2 (fun _ => quickHH2 5838219274147079 (by decide)) (capEndHH2 (by decide))))
private lemma row_2_2_3_3HH2:certifiedHH2 295088840320105 288767007936000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 3891646621666943 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_2_3HH2:certifiedHH2 3711482515 3547506240 [43, 67]:=branchHH2 (takeCaseHH2 row_2_2_3_1HH2 (takeCaseHH2 row_2_2_3_2HH2 (takeCaseHH2 row_2_2_3_3HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))
private lemma row_2_2_4_1HH2:certifiedHH2 3670656207335 3590088586128 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 186156896938129 (by decide)) (takeCaseHH2 (fun _ => quickHH2 9153432016483003 (by decide)) (capEndHH2 (by decide))))
private lemma row_2_2_4_2HH2:certifiedHH2 157838216915405 154455402125916 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 6144640658963059 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_2_4HH2:certifiedHH2 85364097845 81592922412 [43, 67]:=branchHH2 (takeCaseHH2 row_2_2_4_1HH2 (takeCaseHH2 row_2_2_4_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_2_2_5_1HH2:certifiedHH2 84425092768705 82572049752192 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 169 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_2_5HH2:certifiedHH2 1963374250435 1876637494368 [43, 67]:=branchHH2 (takeCaseHH2 row_2_2_5_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_2_2_6HH2:certifiedHH2 45157607760005 43162662649356 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_2_2_7HH2:certifiedHH2 1038624978480115 992741241214080 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_2_2_8HH2:certifiedHH2 23888374505042645 22833048548202732 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_2_2HH2:certifiedHH2 305045 278892 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_2_2_1HH2 (takeCaseHH2 row_2_2_2HH2 (takeCaseHH2 row_2_2_3HH2 (takeCaseHH2 row_2_2_4HH2 (takeCaseHH2 row_2_2_5HH2 (takeCaseHH2 row_2_2_6HH2 (takeCaseHH2 row_2_2_7HH2 (takeCaseHH2 row_2_2_8HH2 (capEndHH2 (by decide))))))))))
private lemma row_2_3_1_1HH2:certifiedHH2 5732100595 5596462080 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 40896491597 (by decide)) (takeCaseHH2 (fun _ => quickHH2 2290298443823 (by decide)) (takeCaseHH2 (fun _ => quickHH2 89600346921893 (by decide)) (capEndHH2 (by decide)))))
private lemma row_2_3_1_2HH2:certifiedHH2 246480325585 240775061760 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1037794477415 (by decide)) (takeCaseHH2 (fun _ => quickHH2 183885701260301 (by decide)) (capEndHH2 (by decide))))
private lemma row_2_3_1_3HH2:certifiedHH2 10598654000155 10353454848000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 24898158284213 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1138602625040039 (by decide)) (capEndHH2 (by decide))))
private lemma row_2_3_1_4HH2:certifiedHH2 455742122006665 445198685656320 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 906680187981215 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_3_1HH2:certifiedHH2 133304665 127192320 [43, 67]:=branchHH2 (takeCaseHH2 row_2_3_1_1HH2 (takeCaseHH2 row_2_3_1_2HH2 (takeCaseHH2 row_2_3_1_3HH2 (takeCaseHH2 row_2_3_1_4HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))))
private lemma row_2_3_2_1HH2:certifiedHH2 131838313685 128951813760 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1061277599035 (by decide)) (takeCaseHH2 (fun _ => quickHH2 45727910684329 (by decide)) (takeCaseHH2 (fun _ => quickHH2 3527185111711651 (by decide)) (capEndHH2 (by decide)))))
private lemma row_2_3_2_2HH2:certifiedHH2 5669047488455 5547858714720 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 7359449136049 (by decide)) (takeCaseHH2 (fun _ => quickHH2 4652063898292411 (by decide)) (capEndHH2 (by decide))))
private lemma row_2_3_2_3HH2:certifiedHH2 243769042003565 238560855456000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 332438098778131 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_3_2HH2:certifiedHH2 3066007295 2930723040 [43, 67]:=branchHH2 (takeCaseHH2 row_2_3_2_1HH2 (takeCaseHH2 row_2_3_2_2HH2 (takeCaseHH2 row_2_3_2_3HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))
private lemma row_2_3_3_1HH2:certifiedHH2 3032281214755 2966124902400 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 38423629782653 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1581571184615999 (by decide)) (capEndHH2 (by decide))))
private lemma row_2_3_3_2HH2:certifiedHH2 130388092234465 127610782732800 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1129093355694071 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_3_3HH2:certifiedHH2 70518167785 67411929600 [43, 67]:=branchHH2 (takeCaseHH2 row_2_3_3_1HH2 (takeCaseHH2 row_2_3_3_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_2_3_4_1HH2:certifiedHH2 69742467939365 68221105941120 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 160981177328779 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_3_4HH2:certifiedHH2 1621917859055 1550479680480 [43, 67]:=branchHH2 (takeCaseHH2 row_2_3_4_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_2_3_5HH2:certifiedHH2 37304110758265 35661037950720 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_2_3_6HH2:certifiedHH2 857994547440095 820203878166240 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_2_3_7HH2:certifiedHH2 19733874591122185 18864689203123200 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_2_3HH2:certifiedHH2 5795855 5299680 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_2_3_1HH2 (takeCaseHH2 row_2_3_2HH2 (takeCaseHH2 row_2_3_3HH2 (takeCaseHH2 row_2_3_4HH2 (takeCaseHH2 row_2_3_5HH2 (takeCaseHH2 row_2_3_6HH2 (takeCaseHH2 row_2_3_7HH2 (capEndHH2 (by decide)))))))))
private lemma row_2_4_1_1HH2:certifiedHH2 108909911305 106333552512 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 6202670508575 (by decide)) (takeCaseHH2 (fun _ => quickHH2 107297429987189 (by decide)) (takeCaseHH2 (fun _ => quickHH2 3770229197338727 (by decide)) (capEndHH2 (by decide)))))
private lemma row_2_4_1_2HH2:certifiedHH2 4683126186115 4574759429664 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 76173412617437 (by decide)) (takeCaseHH2 (fun _ => quickHH2 5549091064941887 (by decide)) (capEndHH2 (by decide))))
private lemma row_2_4_1_3HH2:certifiedHH2 201374426002945 196717072147200 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 227122621384727 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_4_1HH2:certifiedHH2 2532788635 2416671648 [43, 67]:=branchHH2 (takeCaseHH2 row_2_4_1_1HH2 (takeCaseHH2 row_2_4_1_2HH2 (takeCaseHH2 row_2_4_1_3HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))
private lemma row_2_4_2_1HH2:certifiedHH2 2504927960015 2450102272464 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 154471825260601 (by decide)) (takeCaseHH2 (fun _ => quickHH2 5051308096747651 (by decide)) (capEndHH2 (by decide))))
private lemma row_2_4_2_2HH2:certifiedHH2 107711902280645 105410081858508 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 595610631923995 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_4_2HH2:certifiedHH2 58254138605 55684142556 [43, 67]:=branchHH2 (takeCaseHH2 row_2_4_2_1HH2 (takeCaseHH2 row_2_4_2_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_2_4_3_1HH2:certifiedHH2 57613343080345 56356782831360 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 97414063410479 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_4_3HH2:certifiedHH2 1339845187915 1280835973440 [43, 67]:=branchHH2 (takeCaseHH2 row_2_4_3_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_2_4_4HH2:certifiedHH2 30816439322045 29459328083772 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_2_4_5HH2:certifiedHH2 708778104407035 677564646621408 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_2_4_6HH2:certifiedHH2 16301896401361805 15583986972987036 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_2_4HH2:certifiedHH2 110121245 100694652 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_2_4_1HH2 (takeCaseHH2 row_2_4_2HH2 (takeCaseHH2 row_2_4_3HH2 (takeCaseHH2 row_2_4_4HH2 (takeCaseHH2 row_2_4_5HH2 (takeCaseHH2 row_2_4_6HH2 (capEndHH2 (by decide))))))))
private lemma row_2_5_1_1HH2:certifiedHH2 2069288314795 2020338270720 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 16734100401989 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1248010678689239 (by decide)) (capEndHH2 (by decide))))
private lemma row_2_5_1_2HH2:certifiedHH2 88979397536185 86920462419840 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1051950034198607 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_5_1HH2:certifiedHH2 48122984065 45916778880 [43, 67]:=branchHH2 (takeCaseHH2 row_2_5_1_1HH2 (takeCaseHH2 row_2_5_1_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_2_5_2_1HH2:certifiedHH2 47593631240285 46551960987840 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 194158854858499 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_5_2HH2:certifiedHH2 1106828633495 1057999113360 [43, 67]:=branchHH2 (takeCaseHH2 row_2_5_2_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_2_5_3HH2:certifiedHH2 25457058570385 24335892806400 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_2_5_4HH2:certifiedHH2 585512347118855 559727447746320 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_2_5_5HH2:certifiedHH2 13466783983733665 12873733211364480 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_2_5HH2:certifiedHH2 2092303655 1913199120 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_2_5_1HH2 (takeCaseHH2 row_2_5_2HH2 (takeCaseHH2 row_2_5_3HH2 (takeCaseHH2 row_2_5_4HH2 (takeCaseHH2 row_2_5_5HH2 (capEndHH2 (by decide)))))))
private lemma row_2_6_1_1HH2:certifiedHH2 39316477981105 38386427916672 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1794006804423239 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_6_1HH2:certifiedHH2 914336697235 872418816288 [43, 67]:=branchHH2 (takeCaseHH2 row_2_6_1_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_2_6_2_1HH2:certifiedHH2 904278993565415 884487276579984 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 59906307991710289 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_6_2HH2:certifiedHH2 21029744036405 20101983558636 [43, 67]:=branchHH2 (takeCaseHH2 row_2_6_2_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_2_6_3HH2:certifiedHH2 483684112837315 462381972632640 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_2_6_4HH2:certifiedHH2 11124734595258245 10634821721334732 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_2_6HH2:certifiedHH2 39753769445 36350784012 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_2_6_1HH2 (takeCaseHH2 row_2_6_2HH2 (takeCaseHH2 row_2_6_3HH2 (takeCaseHH2 row_2_6_4HH2 (capEndHH2 (by decide))))))
private lemma row_2_7_1_1HH2:certifiedHH2 747013081640995 729342131189760 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 5247410408292221 (by decide)) (capEndHH2 (by decide)))
private lemma row_2_7_1HH2:certifiedHH2 17372397247465 16575957527040 [43, 67]:=branchHH2 (takeCaseHH2 row_2_7_1_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_2_7_2HH2:certifiedHH2 399565136691695 381937688018880 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_2_7_3HH2:certifiedHH2 9189998143908985 8785257489331200 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_2_7HH2:certifiedHH2 755321619455 690664896960 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_2_7_1HH2 (takeCaseHH2 row_2_7_2HH2 (takeCaseHH2 row_2_7_3HH2 (capEndHH2 (by decide)))))
private lemma row_2_8_1HH2:certifiedHH2 330075547701835 314943193031328 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_2_8_2HH2:certifiedHH2 7591737597142205 7256816072763516 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_2_8HH2:certifiedHH2 14351110769645 13122633042972 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_2_8_1HH2 (takeCaseHH2 row_2_8_2HH2 (capEndHH2 (by decide))))
private lemma row_2_9_1HH2:certifiedHH2 6271435406334865 5983920667612800 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_2_9HH2:certifiedHH2 272671104623255 249330027817200 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_2_9_1HH2 (capEndHH2 (by decide)))
private lemma row_2_10HH2:certifiedHH2 5180750987841845 4737270528527532 [23, 43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_2HH2:certifiedHH2 845 732 [19, 23, 43, 67]:=branchHH2 (takeCaseHH2 row_2_1HH2 (takeCaseHH2 row_2_2HH2 (takeCaseHH2 row_2_3HH2 (takeCaseHH2 row_2_4HH2 (takeCaseHH2 row_2_5HH2 (takeCaseHH2 row_2_6HH2 (takeCaseHH2 row_2_7HH2 (takeCaseHH2 row_2_8HH2 (takeCaseHH2 row_2_9HH2 (takeCaseHH2 row_2_10HH2 (capEndHH2 (by decide))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_69:safe 13830082045 13672243200 1 69 48 :=
 scan_sound 13830082045 13672243200 1 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(77512174801,0),(7,0),(3,0),(5,0),(137535510857,0),(3,0),(131168052469,0),(65,0),(3,0),(53432726587,0),(187468847021,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(3247806167,0),(3,0),(99501422179,0),(7,0),(3,0),(115,0),(125171700251,0),(3,0),(11,0),(5,0),(3,0),(371680254661,0),(95,0),(3,0),(5,0),(405932255357,0),(3,0),(7,0),(214911602243,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_165:safe 13830082045 13672243200 1 165 5 :=
 scan_sound 13830082045 13672243200 1 165 [(3,0),(427406481967,0),(13,0),(3,0),(124849592173,0)] (by decide)
private lemma b_3_1_1_1_11HH2:barrierHH2 13830082045 13672243200 1:=blockHH2 (n:=53) (join z_3_1_1_1_11_69 z_3_1_1_1_11_165) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_69:safe 13830082045 13672243200 2 69 48 :=
 scan_sound 13830082045 13672243200 2 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(9542222504249,0),(7,0),(3,0),(5,0),(7824760021481,0),(3,0),(24524077760849,0),(1990037807801,0),(3,0),(65,0),(32105250745409,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(30466003516841,0),(3,0),(15886945963169,0),(7,0),(3,0),(38711479377881,0),(65,0),(3,0),(11,0),(5,0),(3,0),(36791491220849,0),(32833791107609,0),(3,0),(5,0),(30020509299041,0),(3,0),(7,0),(6365,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_165:safe 13830082045 13672243200 2 165 5 :=
 scan_sound 13830082045 13672243200 2 165 [(3,0),(13612696150841,0),(13,0),(3,0),(60056342342081,0)] (by decide)
private lemma b_3_1_1_1_12HH2:barrierHH2 13830082045 13672243200 2:=blockHH2 (n:=53) (join z_3_1_1_1_12_69 z_3_1_1_1_12_165) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_69:safe 13830082045 13672243200 3 69 48 :=
 scan_sound 13830082045 13672243200 3 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(1611831155059681,0),(7,0),(3,0),(5,0),(67278643539593,0),(3,0),(848698934718589,0),(65,0),(3,0),(2909531389605523,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(3995742175604183,0),(3,0),(604885962714379,0),(7,0),(3,0),(115,0),(6595883201204531,0),(3,0),(11,0),(5,0),(3,0),(7916256080420461,0),(1235,0),(3,0),(5,0),(157254512193173,0),(3,0),(7,0),(5558454636290987,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_165:safe 13830082045 13672243200 3 165 5 :=
 scan_sound 13830082045 13672243200 3 165 [(3,0),(9558988249020703,0),(13,0),(3,0),(9326222626130917,0)] (by decide)
private lemma b_3_1_1_1_13HH2:barrierHH2 13830082045 13672243200 3:=blockHH2 (n:=53) (join z_3_1_1_1_13_69 z_3_1_1_1_13_165) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_69:safe 13830082045 13672243200 4 69 26 :=
 scan_sound 13830082045 13672243200 4 69 [(3,0),(0,0),(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(139889787942860489,0),(7,0),(3,0),(5,0),(1812169125904169,0),(3,0),(160840660030034489,0),(234674910196099529,0),(3,0),(282779471755046009,0),(84713367292232729,0),(3,0),(182674509120063209,0),(5,0),(3,0),(7,0)] (by decide)
private lemma b_3_1_1_1_14HH2:barrierHH2 13830082045 13672243200 4:=blockHH2 (n:=26) z_3_1_1_1_14_69 (by decide)
private lemma b_3_1_1_1_15HH2:barrierHH2 13830082045 13672243200 5:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16HH2:barrierHH2 13830082045 13672243200 6:=blockHH2 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1HH2:certifiedHH2 13830082045 13672243200 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_3_1_1_1_11HH2
 · exact b_3_1_1_1_12HH2
 · exact b_3_1_1_1_13HH2
 · exact b_3_1_1_1_14HH2
 · exact b_3_1_1_1_15HH2
 · exact b_3_1_1_1_16HH2
private lemma row_3_1_1_1HH2:certifiedHH2 206419135 201062400 [67]:=branchHH2 (takeCaseHH2 row_3_1_1_1_1HH2 (takeCaseHH2 (fun _ => quickHH2 169591811747 (by decide)) (takeCaseHH2 (fun _ => quickHH2 7225823380001 (by decide)) (takeCaseHH2 (fun _ => quickHH2 103462044030923 (by decide)) (capEndHH2 (by decide))))))
private lemma row_3_1_1_2HH2:certifiedHH2 8876022805 8650252800 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 93162137723 (by decide)) (takeCaseHH2 (fun _ => quickHH2 3375247288169 (by decide)) (takeCaseHH2 (fun _ => quickHH2 460574342907107 (by decide)) (capEndHH2 (by decide)))))
private lemma row_3_1_1_3HH2:certifiedHH2 381668980615 371965440000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 3364085893361 (by decide)) (takeCaseHH2 (fun _ => quickHH2 258838225463483 (by decide)) (capEndHH2 (by decide))))
private lemma row_3_1_1_4HH2:certifiedHH2 16411766166445 15994518489600 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 182055956308307 (by decide)) (capEndHH2 (by decide)))
private lemma row_3_1_1_5HH2:certifiedHH2 705705945157135 687764299622400 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 65 (by decide)) (capEndHH2 (by decide)))
private lemma row_3_1_1HH2:certifiedHH2 4800445 4569600 [43, 67]:=branchHH2 (takeCaseHH2 row_3_1_1_1HH2 (takeCaseHH2 row_3_1_1_2HH2 (takeCaseHH2 row_3_1_1_3HH2 (takeCaseHH2 row_3_1_1_4HH2 (takeCaseHH2 row_3_1_1_5HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))))
private lemma row_3_1_2_1HH2:certifiedHH2 4747640105 4632812800 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 53833084223 (by decide)) (takeCaseHH2 (fun _ => quickHH2 604922267989 (by decide)) (takeCaseHH2 (fun _ => quickHH2 65194557911687 (by decide)) (capEndHH2 (by decide)))))
private lemma row_3_1_2_2HH2:certifiedHH2 204148524515 199316241600 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1295144636221 (by decide)) (takeCaseHH2 (fun _ => quickHH2 45821607862783 (by decide)) (takeCaseHH2 (fun _ => quickHH2 9314574801465109 (by decide)) (capEndHH2 (by decide)))))
private lemma row_3_1_2_3HH2:certifiedHH2 8778386554145 8570703680000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 85686456036407 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1017227090785021 (by decide)) (capEndHH2 (by decide))))
private lemma row_3_1_2_4HH2:certifiedHH2 377470621828235 368540363531200 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 992691025627429 (by decide)) (capEndHH2 (by decide)))
private lemma row_3_1_2HH2:certifiedHH2 110410235 105291200 [43, 67]:=branchHH2 (takeCaseHH2 row_3_1_2_1HH2 (takeCaseHH2 row_3_1_2_2HH2 (takeCaseHH2 row_3_1_2_3HH2 (takeCaseHH2 row_3_1_2_4HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))))
private lemma row_3_1_3_1HH2:certifiedHH2 109195722415 106563072000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 82823516441 (by decide)) (takeCaseHH2 (fun _ => quickHH2 85746655383923 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1069146118647569 (by decide)) (capEndHH2 (by decide)))))
private lemma row_3_1_3_2HH2:certifiedHH2 4695416063845 4584633984000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 60470904778187 (by decide)) (takeCaseHH2 (fun _ => quickHH2 3792148517043161 (by decide)) (capEndHH2 (by decide))))
private lemma row_3_1_3_3HH2:certifiedHH2 201902890745335 197141683200000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 649465049053409 (by decide)) (capEndHH2 (by decide)))
private lemma row_3_1_3HH2:certifiedHH2 2539435405 2421888000 [43, 67]:=branchHH2 (takeCaseHH2 row_3_1_3_1HH2 (takeCaseHH2 row_3_1_3_2HH2 (takeCaseHH2 row_3_1_3_3HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))
private lemma row_3_1_4_1HH2:certifiedHH2 2511501615545 2450959033600 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 3012683417167 (by decide)) (takeCaseHH2 (fun _ => quickHH2 280990717335301 (by decide)) (capEndHH2 (by decide))))
private lemma row_3_1_4_2HH2:certifiedHH2 107994569468435 105446942059200 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 40767382172269 (by decide)) (capEndHH2 (by decide)))
private lemma row_3_1_4HH2:certifiedHH2 58407014315 55703614400 [43, 67]:=branchHH2 (takeCaseHH2 row_3_1_4_1HH2 (takeCaseHH2 row_3_1_4_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_3_1_5_1HH2:certifiedHH2 57764537157535 56372066150400 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 845 (by decide)) (capEndHH2 (by decide)))
private lemma row_3_1_5HH2:certifiedHH2 1343361329245 1281183321600 [43, 67]:=branchHH2 (takeCaseHH2 row_3_1_5_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_3_1_6HH2:certifiedHH2 30897310572635 29467216587200 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_3_1_7HH2:certifiedHH2 710638143170605 677745981696000 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_3_1_8HH2:certifiedHH2 16344677292923915 15588157579198400 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_3_1HH2:certifiedHH2 208715 190400 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_3_1_1HH2 (takeCaseHH2 row_3_1_2HH2 (takeCaseHH2 row_3_1_3HH2 (takeCaseHH2 row_3_1_4HH2 (takeCaseHH2 row_3_1_5HH2 (takeCaseHH2 row_3_1_6HH2 (takeCaseHH2 row_3_1_7HH2 (takeCaseHH2 row_3_1_8HH2 (capEndHH2 (by decide))))))))))
private lemma row_3_2_1_1HH2:certifiedHH2 3921963565 3830238720 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 9648662483 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1559302706993 (by decide)) (takeCaseHH2 (fun _ => quickHH2 52205016302459 (by decide)) (capEndHH2 (by decide)))))
private lemma row_3_2_1_2HH2:certifiedHH2 168644433295 164787315840 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1354706928377 (by decide)) (takeCaseHH2 (fun _ => quickHH2 98891625205523 (by decide)) (takeCaseHH2 (fun _ => quickHH2 3320049535620593 (by decide)) (capEndHH2 (by decide)))))
private lemma row_3_2_1_3HH2:certifiedHH2 7251710631685 7085941632000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 74660199943019 (by decide)) (takeCaseHH2 (fun _ => quickHH2 732679636668857 (by decide)) (capEndHH2 (by decide))))
private lemma row_3_2_1_4HH2:certifiedHH2 311823557162455 304695577226880 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 2716628892299201 (by decide)) (capEndHH2 (by decide)))
private lemma row_3_2_1HH2:certifiedHH2 91208455 87050880 [43, 67]:=branchHH2 (takeCaseHH2 row_3_2_1_1HH2 (takeCaseHH2 row_3_2_1_2HH2 (takeCaseHH2 row_3_2_1_3HH2 (takeCaseHH2 row_3_2_1_4HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))))
private lemma row_3_2_2_1HH2:certifiedHH2 90205161995 88255083840 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 101487849637 (by decide)) (takeCaseHH2 (fun _ => quickHH2 31232749606903 (by decide)) (takeCaseHH2 (fun _ => quickHH2 3694506778578493 (by decide)) (capEndHH2 (by decide)))))
private lemma row_3_2_2_2HH2:certifiedHH2 3878821965785 3796974402480 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 42262364821039 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1668873988738885 (by decide)) (capEndHH2 (by decide))))
private lemma row_3_2_2_3HH2:certifiedHH2 166789344528755 163271905104000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1055097648776653 (by decide)) (capEndHH2 (by decide)))
private lemma row_3_2_2HH2:certifiedHH2 2097794465 2005797360 [43, 67]:=branchHH2 (takeCaseHH2 row_3_2_2_1HH2 (takeCaseHH2 row_3_2_2_2HH2 (takeCaseHH2 row_3_2_2_3HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))
private lemma row_3_2_3_1HH2:certifiedHH2 2074718725885 2030026521600 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 26651633088419 (by decide)) (takeCaseHH2 (fun _ => quickHH2 229681706457377 (by decide)) (capEndHH2 (by decide))))
private lemma row_3_2_3_2HH2:certifiedHH2 89212905213055 87337277395200 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 313461055374953 (by decide)) (capEndHH2 (by decide)))
private lemma row_3_2_3HH2:certifiedHH2 48249272695 46136966400 [43, 67]:=branchHH2 (takeCaseHH2 row_3_2_3_1HH2 (takeCaseHH2 row_3_2_3_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_3_2_4_1HH2:certifiedHH2 47718530695355 46690769590080 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 575943018372181 (by decide)) (capEndHH2 (by decide)))
private lemma row_3_2_4HH2:certifiedHH2 1109733271985 1061153854320 [43, 67]:=branchHH2 (takeCaseHH2 row_3_2_4_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_3_2_5HH2:certifiedHH2 25523865255655 24406542276480 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_3_2_6HH2:certifiedHH2 587048900880065 561350475986160 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_3_2_7HH2:certifiedHH2 13502124720241495 12911060951308800 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_3_2HH2:certifiedHH2 3965585 3627120 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_3_2_1HH2 (takeCaseHH2 row_3_2_2HH2 (takeCaseHH2 row_3_2_3HH2 (takeCaseHH2 row_3_2_4HH2 (takeCaseHH2 row_3_2_5HH2 (takeCaseHH2 row_3_2_6HH2 (takeCaseHH2 row_3_2_7HH2 (capEndHH2 (by decide)))))))))
private lemma row_3_3_1_1HH2:certifiedHH2 74517307735 72784588800 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 400341782849 (by decide)) (takeCaseHH2 (fun _ => quickHH2 6001469960747 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1840004676430841 (by decide)) (capEndHH2 (by decide)))))
private lemma row_3_3_1_2HH2:certifiedHH2 3204244232605 3131391513600 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 24473026126403 (by decide)) (takeCaseHH2 (fun _ => quickHH2 427571198437889 (by decide)) (capEndHH2 (by decide))))
private lemma row_3_3_1_3HH2:certifiedHH2 137782502002015 134651489280000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1320197713597001 (by decide)) (capEndHH2 (by decide)))
private lemma row_3_3_1HH2:certifiedHH2 1732960645 1654195200 [43, 67]:=branchHH2 (takeCaseHH2 row_3_3_1_1HH2 (takeCaseHH2 row_3_3_1_2HH2 (takeCaseHH2 row_3_3_1_3HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))
private lemma row_3_3_2_1HH2:certifiedHH2 1713898077905 1677078233600 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 9084045260903 (by decide)) (takeCaseHH2 (fun _ => quickHH2 678641386450189 (by decide)) (capEndHH2 (by decide))))
private lemma row_3_3_2_2HH2:certifiedHH2 73697617349915 72152479459200 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 507092374963381 (by decide)) (capEndHH2 (by decide)))
private lemma row_3_3_2HH2:certifiedHH2 39858094835 38115414400 [43, 67]:=branchHH2 (takeCaseHH2 row_3_3_2_1HH2 (takeCaseHH2 row_3_3_2_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_3_3_3_1HH2:certifiedHH2 39419655791815 38575832064000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 239412797074481 (by decide)) (capEndHH2 (by decide)))
private lemma row_3_3_3HH2:certifiedHH2 916736181205 876723456000 [43, 67]:=branchHH2 (takeCaseHH2 row_3_3_3_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_3_3_4_1HH2:certifiedHH2 906652083211745 887247170163200 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 988550054044407 (by decide)) (capEndHH2 (by decide)))
private lemma row_3_3_4HH2:certifiedHH2 21084932167715 20164708412800 [43, 67]:=branchHH2 (takeCaseHH2 row_3_3_4_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_3_3_5HH2:certifiedHH2 484953439857445 463788362419200 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_3_3_6HH2:certifiedHH2 11153929116721235 10667132404566400 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_3_3HH2:certifiedHH2 75346115 68924800 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_3_3_1HH2 (takeCaseHH2 row_3_3_2HH2 (takeCaseHH2 row_3_3_3HH2 (takeCaseHH2 row_3_3_4HH2 (takeCaseHH2 row_3_3_5HH2 (takeCaseHH2 row_3_3_6HH2 (capEndHH2 (by decide))))))))
private lemma row_3_4_1_1HH2:certifiedHH2 1415828846965 1382917240320 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 5680544578523 (by decide)) (takeCaseHH2 (fun _ => quickHH2 704646029245577 (by decide)) (capEndHH2 (by decide))))
private lemma row_3_4_1_2HH2:certifiedHH2 60880640419495 59496871271040 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 668301580880657 (by decide)) (capEndHH2 (by decide)))
private lemma row_3_4_1HH2:certifiedHH2 32926252255 31429937280 [43, 67]:=branchHH2 (takeCaseHH2 row_3_4_1_1HH2 (takeCaseHH2 row_3_4_1_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_3_4_2_1HH2:certifiedHH2 32564063480195 31864718079040 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 227301948780765 (by decide)) (capEndHH2 (by decide)))
private lemma row_3_4_2HH2:certifiedHH2 757303801865 724198138160 [43, 67]:=branchHH2 (takeCaseHH2 row_3_4_2_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_3_4_3_1HH2:certifiedHH2 748973460044485 732946137369600 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 490432404841259 (by decide)) (capEndHH2 (by decide)))
private lemma row_3_4_3HH2:certifiedHH2 17417987442895 16657866758400 [43, 67]:=branchHH2 (takeCaseHH2 row_3_4_3_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_3_4_4HH2:certifiedHH2 400613711186585 383132245023920 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_3_4_5HH2:certifiedHH2 9214115357291455 8812042945130880 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_3_4HH2:certifiedHH2 1431576185 1309580720 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_3_4_1HH2 (takeCaseHH2 row_3_4_2HH2 (takeCaseHH2 row_3_4_3HH2 (takeCaseHH2 row_3_4_4HH2 (takeCaseHH2 row_3_4_5HH2 (capEndHH2 (by decide)))))))
private lemma row_3_5_1_1HH2:certifiedHH2 26900748092335 26275437619200 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 138462347329049 (by decide)) (capEndHH2 (by decide)))
private lemma row_3_5_1HH2:certifiedHH2 625598792845 597169036800 [43, 67]:=branchHH2 (takeCaseHH2 row_3_5_1_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_3_5_2_1HH2:certifiedHH2 618717206123705 605429875142400 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 4653459570695503 (by decide)) (capEndHH2 (by decide)))
private lemma row_3_5_2HH2:certifiedHH2 14388772235435 13759769889600 [43, 67]:=branchHH2 (takeCaseHH2 row_3_5_2_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_3_5_3HH2:certifiedHH2 330941761415005 316499589504000 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_3_5_4HH2:certifiedHH2 7611660512545115 7279515440635200 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_3_5HH2:certifiedHH2 27199947515 24882043200 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_3_5_1HH2 (takeCaseHH2 row_3_5_2HH2 (takeCaseHH2 row_3_5_3HH2 (takeCaseHH2 row_3_5_4HH2 (capEndHH2 (by decide))))))
private lemma row_3_6_1_1HH2:certifiedHH2 511114213754365 499233324817920 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 2865679744290467 (by decide)) (capEndHH2 (by decide)))
private lemma row_3_6_1HH2:certifiedHH2 11886377064055 11346211927680 [43, 67]:=branchHH2 (takeCaseHH2 row_3_6_1_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_3_6_2HH2:certifiedHH2 273386672473265 261435633166960 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_3_6_3HH2:certifiedHH2 6287893466885095 6013492321670400 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_3_6HH2:certifiedHH2 516799002785 472758830320 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_3_6_1HH2 (takeCaseHH2 row_3_6_2HH2 (takeCaseHH2 row_3_6_3HH2 (capEndHH2 (by decide)))))
private lemma row_3_7_1HH2:certifiedHH2 225841164217045 215578026854400 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_3_7_2HH2:certifiedHH2 5194346776992035 4967277035436800 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_3_7HH2:certifiedHH2 9819181052915 8982417785600 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_3_7_1HH2 (takeCaseHH2 row_3_7_2HH2 (capEndHH2 (by decide))))
private lemma row_3_8_1HH2:certifiedHH2 4290982120123855 4095982510462080 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_3_8HH2:certifiedHH2 186564440005385 170665937935920 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_3_8_1HH2 (capEndHH2 (by decide)))
private lemma row_3_9HH2:certifiedHH2 3544724360102315 3242652820792000 [23, 43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_3_10HH2:certifiedHH2 67349762841943985 61610403595057520 [23, 43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_3HH2:certifiedHH2 10985 9520 [19, 23, 43, 67]:=branchHH2 (takeCaseHH2 row_3_1HH2 (takeCaseHH2 row_3_2HH2 (takeCaseHH2 row_3_3HH2 (takeCaseHH2 row_3_4HH2 (takeCaseHH2 row_3_5HH2 (takeCaseHH2 row_3_6HH2 (takeCaseHH2 row_3_7HH2 (takeCaseHH2 row_3_8HH2 (takeCaseHH2 row_3_9HH2 (takeCaseHH2 row_3_10HH2 (capEndHH2 (by decide))))))))))))
private lemma row_4_1_1_1HH2:certifiedHH2 2683448755 2613895680 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 25078395917 (by decide)) (takeCaseHH2 (fun _ => quickHH2 2053320168815 (by decide)) (takeCaseHH2 (fun _ => quickHH2 44976887091557 (by decide)) (takeCaseHH2 (fun _ => quickHH2 3623588667562295 (by decide)) (capEndHH2 (by decide))))))
private lemma row_4_1_1_2HH2:certifiedHH2 115388296465 112456920960 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 982933845671 (by decide)) (takeCaseHH2 (fun _ => quickHH2 100011364772045 (by decide)) (takeCaseHH2 (fun _ => quickHH2 249157758890159 (by decide)) (capEndHH2 (by decide)))))
private lemma row_4_1_1_3HH2:certifiedHH2 4961696747995 4835707008000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 9597315649397 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1239368947785191 (by decide)) (capEndHH2 (by decide))))
private lemma row_4_1_1_4HH2:certifiedHH2 213352960163785 207935460750720 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 2347066714309343 (by decide)) (capEndHH2 (by decide)))
private lemma row_4_1_1HH2:certifiedHH2 62405785 59406720 [43, 67]:=branchHH2 (takeCaseHH2 row_4_1_1_1HH2 (takeCaseHH2 row_4_1_1_2HH2 (takeCaseHH2 row_4_1_1_3HH2 (takeCaseHH2 row_4_1_1_4HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))))
private lemma row_4_1_2_1HH2:certifiedHH2 61719321365 60228512960 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 392708761723 (by decide)) (takeCaseHH2 (fun _ => quickHH2 50661456669673 (by decide)) (takeCaseHH2 (fun _ => quickHH2 2580951029948899 (by decide)) (capEndHH2 (by decide)))))
private lemma row_4_1_2_2HH2:certifiedHH2 2653930818695 2591194887120 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 8424036486577 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1881905603285179 (by decide)) (capEndHH2 (by decide))))
private lemma row_4_1_2_3HH2:certifiedHH2 114119025203885 111422748976000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 192471933792339 (by decide)) (capEndHH2 (by decide)))
private lemma row_4_1_2HH2:certifiedHH2 1435333055 1368829840 [43, 67]:=branchHH2 (takeCaseHH2 row_4_1_2_1HH2 (takeCaseHH2 row_4_1_2_2HH2 (takeCaseHH2 row_4_1_2_3HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))
private lemma row_4_1_3_1HH2:certifiedHH2 1419544391395 1385364710400 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 8611233711677 (by decide)) (takeCaseHH2 (fun _ => quickHH2 333265316848511 (by decide)) (capEndHH2 (by decide))))
private lemma row_4_1_3_2HH2:certifiedHH2 61040408829985 59602168108800 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 698978806952759 (by decide)) (capEndHH2 (by decide)))
private lemma row_4_1_3HH2:certifiedHH2 33012660265 31485561600 [43, 67]:=branchHH2 (takeCaseHH2 row_4_1_3_1HH2 (takeCaseHH2 row_4_1_3_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_4_1_4_1HH2:certifiedHH2 32649521002085 31863497251520 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 65941148560587 (by decide)) (capEndHH2 (by decide)))
private lemma row_4_1_4HH2:certifiedHH2 759291186095 724170392080 [43, 67]:=branchHH2 (takeCaseHH2 row_4_1_4_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_4_1_5_1HH2:certifiedHH2 750938983047955 732860545697280 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 845 (by decide)) (capEndHH2 (by decide)))
private lemma row_4_1_5HH2:certifiedHH2 17463697280185 16655921493120 [43, 67]:=branchHH2 (takeCaseHH2 row_4_1_5_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_4_1_6HH2:certifiedHH2 401665037444255 383086196817040 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_4_1_7HH2:certifiedHH2 9238295861217865 8810982529267200 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_4_1HH2:certifiedHH2 2713295 2475280 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_4_1_1HH2 (takeCaseHH2 row_4_1_2HH2 (takeCaseHH2 row_4_1_3HH2 (takeCaseHH2 row_4_1_4HH2 (takeCaseHH2 row_4_1_5HH2 (takeCaseHH2 row_4_1_6HH2 (takeCaseHH2 row_4_1_7HH2 (capEndHH2 (by decide)))))))))
private lemma row_4_2_1_1HH2:certifiedHH2 50985526345 49794712704 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 2833544671583 (by decide)) (takeCaseHH2 (fun _ => quickHH2 43240319789237 (by decide)) (takeCaseHH2 (fun _ => quickHH2 301435170826151 (by decide)) (capEndHH2 (by decide)))))
private lemma row_4_2_1_2HH2:certifiedHH2 2192377632835 2142304344288 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 139630896141725 (by decide)) (takeCaseHH2 (fun _ => quickHH2 8049634325198015 (by decide)) (capEndHH2 (by decide))))
private lemma row_4_2_1_3HH2:certifiedHH2 94272238211905 92120218502400 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 620086445048663 (by decide)) (capEndHH2 (by decide)))
private lemma row_4_2_1HH2:certifiedHH2 1185709915 1131698016 [43, 67]:=branchHH2 (takeCaseHH2 row_4_2_1_1HH2 (takeCaseHH2 row_4_2_1_2HH2 (takeCaseHH2 row_4_2_1_3HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))
private lemma row_4_2_2_1HH2:certifiedHH2 1172667105935 1147353171888 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 34940526712057 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1634266793796163 (by decide)) (capEndHH2 (by decide))))
private lemma row_4_2_2_2HH2:certifiedHH2 50424685555205 49362262599636 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 2221042837131931 (by decide)) (capEndHH2 (by decide)))
private lemma row_4_2_2HH2:certifiedHH2 27271328045 26076208452 [43, 67]:=branchHH2 (takeCaseHH2 row_4_2_2_1HH2 (takeCaseHH2 row_4_2_2_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_4_2_3_1HH2:certifiedHH2 26971343436505 26391197733120 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 35011510097519 (by decide)) (capEndHH2 (by decide)))
private lemma row_4_2_3HH2:certifiedHH2 627240545035 599799948480 [43, 67]:=branchHH2 (takeCaseHH2 row_4_2_3_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_4_2_4_1HH2:certifiedHH2 620340899039615 606999622641456 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 34311736590563497 (by decide)) (capEndHH2 (by decide)))
private lemma row_4_2_4HH2:certifiedHH2 14426532535805 13795445969124 [43, 67]:=branchHH2 (takeCaseHH2 row_4_2_4_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_4_2_5HH2:certifiedHH2 331810248323515 317295304443936 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_4_2_6HH2:certifiedHH2 7631635711440845 7297792049364612 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_4_2HH2:certifiedHH2 51552605 47154084 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_4_2_1HH2 (takeCaseHH2 row_4_2_2HH2 (takeCaseHH2 row_4_2_3HH2 (takeCaseHH2 row_4_2_4HH2 (takeCaseHH2 row_4_2_5HH2 (takeCaseHH2 row_4_2_6HH2 (capEndHH2 (by decide))))))))
private lemma row_4_3_1_1HH2:certifiedHH2 968725000555 946230236160 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 3488399418629 (by decide)) (takeCaseHH2 (fun _ => quickHH2 852382367581463 (by decide)) (capEndHH2 (by decide))))
private lemma row_4_3_1_2HH2:certifiedHH2 41655175023865 40709405387520 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 360643657421711 (by decide)) (capEndHH2 (by decide)))
private lemma row_4_3_1HH2:certifiedHH2 22528488385 21505232640 [43, 67]:=branchHH2 (takeCaseHH2 row_4_3_1_1HH2 (takeCaseHH2 row_4_3_1_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_4_3_2_1HH2:certifiedHH2 22280675012765 21802721691520 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 232698035187523 (by decide)) (capEndHH2 (by decide)))
private lemma row_4_3_2_2HH2:certifiedHH2 958069025548895 938012549137440 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 3554212474267465 (by decide)) (capEndHH2 (by decide)))
private lemma row_4_3_2HH2:certifiedHH2 518155232855 495516402080 [43, 67]:=branchHH2 (takeCaseHH2 row_4_3_2_1HH2 (takeCaseHH2 row_4_3_2_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_4_3_3_1HH2:certifiedHH2 512455525293595 501502025164800 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 6496867040448437 (by decide)) (capEndHH2 (by decide)))
private lemma row_4_3_3HH2:certifiedHH2 11917570355665 11397773299200 [43, 67]:=branchHH2 (takeCaseHH2 row_4_3_3_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_4_3_4HH2:certifiedHH2 274104118180295 262149681932960 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_4_3_5HH2:certifiedHH2 6304394718146785 6029443580509440 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_4_3HH2:certifiedHH2 979499495 896051360 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_4_3_1HH2 (takeCaseHH2 row_4_3_2HH2 (takeCaseHH2 row_4_3_3HH2 (takeCaseHH2 row_4_3_4HH2 (takeCaseHH2 row_4_3_5HH2 (capEndHH2 (by decide)))))))
private lemma row_4_4_1_1HH2:certifiedHH2 18405775010545 17978505181824 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1391329832327 (by decide)) (capEndHH2 (by decide)))
private lemma row_4_4_1_2HH2:certifiedHH2 791448325453435 773484325208928 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 9356456955995669 (by decide)) (capEndHH2 (by decide)))
private lemma row_4_4_1HH2:certifiedHH2 428041279315 408602390496 [43, 67]:=branchHH2 (takeCaseHH2 row_4_4_1_1HH2 (takeCaseHH2 row_4_4_1_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_4_4_2_1HH2:certifiedHH2 423332825242535 414254723564528 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 6272213778642961 (by decide)) (capEndHH2 (by decide)))
private lemma row_4_4_2HH2:certifiedHH2 9844949424245 9414880081012 [43, 67]:=branchHH2 (takeCaseHH2 row_4_4_2_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_4_4_3HH2:certifiedHH2 226433836757635 216559266962880 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_4_4_4HH2:certifiedHH2 5207978245425605 4980880165245844 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_4_4HH2:certifiedHH2 18610490405 17025099604 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_4_4_1HH2 (takeCaseHH2 row_4_4_2HH2 (takeCaseHH2 row_4_4_3HH2 (takeCaseHH2 row_4_4_4HH2 (capEndHH2 (by decide))))))
private lemma row_4_5_1_1HH2:certifiedHH2 349709725200355 341591729149440 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 554408137975613 (by decide)) (capEndHH2 (by decide)))
private lemma row_4_5_1HH2:certifiedHH2 8132784306985 7763448389760 [43, 67]:=branchHH2 (takeCaseHH2 row_4_5_1_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_4_5_2HH2:certifiedHH2 187054039060655 178882789980720 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_4_5_3HH2:certifiedHH2 4302242898395065 4114627646572800 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_4_5HH2:certifiedHH2 353599317695 323477016240 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_4_5_1HH2 (takeCaseHH2 row_4_5_2HH2 (takeCaseHH2 row_4_5_3HH2 (capEndHH2 (by decide)))))
private lemma row_4_6_1HH2:certifiedHH2 154522901832715 147505522375776 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_4_6_2HH2:certifiedHH2 3554026742152445 3398773078075172 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_4_6HH2:certifiedHH2 6718387036205 6146063432324 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_4_6_1HH2 (takeCaseHH2 row_4_6_2HH2 (capEndHH2 (by decide))))
private lemma row_4_7_1HH2:certifiedHH2 2935935134821585 2802604928110080 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_4_7_2HH2:certifiedHH2 67526508100896455 64576688551869760 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_4_7HH2:certifiedHH2 127649353687895 116775205337920 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_4_7_1HH2 (takeCaseHH2 row_4_7_2HH2 (capEndHH2 (by decide))))
private lemma row_4_8_1HH2:certifiedHH2 55782767561610115 53249493637061856 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_4_8HH2:certifiedHH2 2425337720070005 2218728901544244 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_4_8_1HH2 (capEndHH2 (by decide)))
private lemma row_4_9HH2:certifiedHH2 46081416681330095 42155849129464400 [23, 43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_4HH2:certifiedHH2 142805 123764 [19, 23, 43, 67]:=branchHH2 (takeCaseHH2 row_4_1HH2 (takeCaseHH2 row_4_2HH2 (takeCaseHH2 row_4_3HH2 (takeCaseHH2 row_4_4HH2 (takeCaseHH2 row_4_5HH2 (takeCaseHH2 row_4_6HH2 (takeCaseHH2 row_4_7HH2 (takeCaseHH2 row_4_8HH2 (takeCaseHH2 row_4_9HH2 (capEndHH2 (by decide)))))))))))
private lemma row_5_1_1_1HH2:certifiedHH2 34884833815 33980728320 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 233448174593 (by decide)) (takeCaseHH2 (fun _ => quickHH2 5069250131051 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1053566791133369 (by decide)) (capEndHH2 (by decide)))))
private lemma row_5_1_1_2HH2:certifiedHH2 1500047854045 1461943607040 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 15892762941059 (by decide)) (takeCaseHH2 (fun _ => quickHH2 999949155997121 (by decide)) (capEndHH2 (by decide))))
private lemma row_5_1_1_3HH2:certifiedHH2 64502057723935 62864347392000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 734258026760969 (by decide)) (capEndHH2 (by decide)))
private lemma row_5_1_1HH2:certifiedHH2 811275205 772289280 [43, 67]:=branchHH2 (takeCaseHH2 row_5_1_1_1HH2 (takeCaseHH2 row_5_1_1_2HH2 (takeCaseHH2 row_5_1_1_3HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))
private lemma row_5_1_2_1HH2:certifiedHH2 802351177745 782972615040 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 6455801608615 (by decide)) (takeCaseHH2 (fun _ => quickHH2 712980066467533 (by decide)) (capEndHH2 (by decide))))
private lemma row_5_1_2_2HH2:certifiedHH2 34501100643035 33685617278880 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 335198518295797 (by decide)) (capEndHH2 (by decide)))
private lemma row_5_1_2HH2:certifiedHH2 18659329715 17794832160 [43, 67]:=branchHH2 (takeCaseHH2 row_5_1_2_1HH2 (takeCaseHH2 row_5_1_2_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))
private lemma row_5_1_3_1HH2:certifiedHH2 18454077088135 18009786009600 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 95235794027249 (by decide)) (capEndHH2 (by decide)))
private lemma row_5_1_3_2HH2:certifiedHH2 793525314789805 774830111731200 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 3556204274476883 (by decide)) (capEndHH2 (by decide)))
private lemma row_5_1_3HH2:certifiedHH2 429164583445 409313318400 [43, 67]:=branchHH2 (takeCaseHH2 row_5_1_3_1HH2 (takeCaseHH2 row_5_1_3_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_5_1_4_1HH2:certifiedHH2 424443773027105 414226494084480 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 3953839967364151 (by decide)) (capEndHH2 (by decide)))
private lemma row_5_1_4HH2:certifiedHH2 9870785419235 9414238501920 [43, 67]:=branchHH2 (takeCaseHH2 row_5_1_4_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_5_1_5HH2:certifiedHH2 227028064642405 216527517722880 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_5_1_6HH2:certifiedHH2 5221645486775315 4980132939804960 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_5_1HH2:certifiedHH2 35272835 32178720 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_5_1_1HH2 (takeCaseHH2 row_5_1_2HH2 (takeCaseHH2 row_5_1_3HH2 (takeCaseHH2 row_5_1_4HH2 (takeCaseHH2 row_5_1_5HH2 (takeCaseHH2 row_5_1_6HH2 (capEndHH2 (by decide))))))))
private lemma row_5_2_1_1HH2:certifiedHH2 662811842485 647332874496 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 18509964475931 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1015757976201545 (by decide)) (capEndHH2 (by decide))))
private lemma row_5_2_1_2HH2:certifiedHH2 28500909226855 27850025714112 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1058529577580753 (by decide)) (capEndHH2 (by decide)))
private lemma row_5_2_1HH2:certifiedHH2 15414228895 14712110784 [43, 67]:=branchHH2 (takeCaseHH2 row_5_2_1_1HH2 (takeCaseHH2 row_5_2_1_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))
private lemma row_5_2_2_1HH2:certifiedHH2 15244672377155 14915628316512 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 951272382723613 (by decide)) (takeCaseHH2 (fun _ => quickHH2 61970601423601183 (by decide)) (capEndHH2 (by decide))))
private lemma row_5_2_2_2HH2:certifiedHH2 655520912217665 641711009162664 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 6485635130268727 (by decide)) (capEndHH2 (by decide)))
private lemma row_5_2_2HH2:certifiedHH2 354527264585 338991552648 [43, 67]:=branchHH2 (takeCaseHH2 row_5_2_2_1HH2 (takeCaseHH2 row_5_2_2_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_5_2_3_1HH2:certifiedHH2 350627464674565 343086423482880 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 4599441524947307 (by decide)) (capEndHH2 (by decide)))
private lemma row_5_2_3HH2:certifiedHH2 8154127085455 7797418715520 [43, 67]:=branchHH2 (takeCaseHH2 row_5_2_3_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_5_2_4HH2:certifiedHH2 187544922965465 179341243461576 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_5_2_5HH2:certifiedHH2 4313533228205695 4124849212620864 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_5_2HH2:certifiedHH2 670183865 613004616 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_5_2_1HH2 (takeCaseHH2 row_5_2_2HH2 (takeCaseHH2 row_5_2_3HH2 (takeCaseHH2 row_5_2_4HH2 (takeCaseHH2 row_5_2_5HH2 (capEndHH2 (by decide)))))))
private lemma row_5_3_1_1HH2:certifiedHH2 12593425007215 12301023651840 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 37422295544537 (by decide)) (takeCaseHH2 (fun _ => quickHH2 1331382422959283 (by decide)) (capEndHH2 (by decide))))
private lemma row_5_3_1_2HH2:certifiedHH2 541517275310245 529223585748480 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 7172315062180619 (by decide)) (capEndHH2 (by decide)))
private lemma row_5_3_1HH2:certifiedHH2 292870349005 279568719360 [43, 67]:=branchHH2 (takeCaseHH2 row_5_3_1_1HH2 (takeCaseHH2 row_5_3_1_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_5_3_2_1HH2:certifiedHH2 289648775165945 283436086644480 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1300276430122639 (by decide)) (capEndHH2 (by decide)))
private lemma row_5_3_2HH2:certifiedHH2 6736018027115 6441729241920 [43, 67]:=branchHH2 (takeCaseHH2 row_5_3_2_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_5_3_3HH2:certifiedHH2 154928414623645 148171421260800 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_5_3_4HH2:certifiedHH2 3563353536343835 3407954337695040 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_5_3HH2:certifiedHH2 12733493435 11648696640 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_5_3_1HH2 (takeCaseHH2 row_5_3_2HH2 (takeCaseHH2 row_5_3_3HH2 (takeCaseHH2 row_5_3_4HH2 (capEndHH2 (by decide))))))
private lemma row_5_4_1_1HH2:certifiedHH2 239275075137085 233721148421376 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 10116611663230691 (by decide)) (capEndHH2 (by decide)))
private lemma row_5_4_1HH2:certifiedHH2 5564536631095 5311844282304 [43, 67]:=branchHH2 (takeCaseHH2 row_5_4_1_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_5_4_2HH2:certifiedHH2 127984342515185 122393745338088 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_5_4_3HH2:certifiedHH2 2943639877849255 2815277469621120 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_5_4_4HH2:certifiedHH2 67703717190532865 64751603128130856 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_5_4HH2:certifiedHH2 241936375265 221326845096 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_5_4_1HH2 (takeCaseHH2 row_5_4_2HH2 (takeCaseHH2 row_5_4_3HH2 (takeCaseHH2 row_5_4_4HH2 (capEndHH2 (by decide))))))
private lemma row_5_5_1HH2:certifiedHH2 105726195990805 100925079978240 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_5_5_2HH2:certifiedHH2 2431702507788515 2325482051165280 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_5_5_3HH2:certifiedHH2 55929157679135845 53490292388467200 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_5_5HH2:certifiedHH2 4596791130035 4205211665760 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_5_5_1HH2 (takeCaseHH2 row_5_5_2HH2 (takeCaseHH2 row_5_5_3HH2 (capEndHH2 (by decide)))))
private lemma row_5_6_1HH2:certifiedHH2 2008797723825295 1917576558201024 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_5_6_2HH2:certifiedHH2 46202347647981785 44184159861881928 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_5_6HH2:certifiedHH2 87339031470665 79899023258376 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_5_6_1HH2 (takeCaseHH2 row_5_6_2HH2 (capEndHH2 (by decide))))
private lemma row_5_7_1HH2:certifiedHH2 38167156752680605 36433954644433920 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_5_7HH2:certifiedHH2 1659441597942635 1518081443518080 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_5_7_1HH2 (capEndHH2 (by decide)))
private lemma row_5_8HH2:certifiedHH2 31529390360910065 28843547428452456 [23, 43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_5HH2:certifiedHH2 1856465 1608936 [19, 23, 43, 67]:=branchHH2 (takeCaseHH2 row_5_1HH2 (takeCaseHH2 row_5_2HH2 (takeCaseHH2 row_5_3HH2 (takeCaseHH2 row_5_4HH2 (takeCaseHH2 row_5_5HH2 (takeCaseHH2 row_5_6HH2 (takeCaseHH2 row_5_7HH2 (takeCaseHH2 row_5_8HH2 (capEndHH2 (by decide))))))))))
private lemma row_6_1_1_1HH2:certifiedHH2 453502839595 441749552640 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 3651971123909 (by decide)) (takeCaseHH2 (fun _ => quickHH2 387545346709079 (by decide)) (capEndHH2 (by decide))))
private lemma row_6_1_1_2HH2:certifiedHH2 19500622102585 19005270526080 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 58365611132111 (by decide)) (capEndHH2 (by decide)))
private lemma row_6_1_1_3HH2:certifiedHH2 838526750411155 817236672384000 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 2801008356805613 (by decide)) (capEndHH2 (by decide)))
private lemma row_6_1_1HH2:certifiedHH2 10546577665 10039762560 [43, 67]:=branchHH2 (takeCaseHH2 row_6_1_1_1HH2 (takeCaseHH2 row_6_1_1_2HH2 (takeCaseHH2 row_6_1_1_3HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))))
private lemma row_6_1_2_1HH2:certifiedHH2 10430565310685 10178645942080 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 2977655672451 (by decide)) (takeCaseHH2 (fun _ => quickHH2 4125373682902657 (by decide)) (capEndHH2 (by decide))))
private lemma row_6_1_2_2HH2:certifiedHH2 448514308359455 437913108371760 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1690563728296777 (by decide)) (capEndHH2 (by decide)))
private lemma row_6_1_2HH2:certifiedHH2 242571286295 231332862320 [43, 67]:=branchHH2 (takeCaseHH2 row_6_1_2_1HH2 (takeCaseHH2 row_6_1_2_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_6_1_3_1HH2:certifiedHH2 239903002145755 234127262899200 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1657964957225333 (by decide)) (capEndHH2 (by decide)))
private lemma row_6_1_3HH2:certifiedHH2 5579139584785 5321074156800 [43, 67]:=branchHH2 (takeCaseHH2 row_6_1_3_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_6_1_4HH2:certifiedHH2 128320210450055 122385123929840 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_6_1_5HH2:certifiedHH2 2951364840351265 2814858268709760 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_6_1_6HH2:certifiedHH2 67881391328079095 64741740598647920 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_6_1HH2:certifiedHH2 458546855 418323440 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_6_1_1HH2 (takeCaseHH2 row_6_1_2HH2 (takeCaseHH2 row_6_1_3HH2 (takeCaseHH2 row_6_1_4HH2 (takeCaseHH2 row_6_1_5HH2 (takeCaseHH2 row_6_1_6HH2 (capEndHH2 (by decide))))))))
private lemma row_6_2_1_1HH2:certifiedHH2 8616553952305 8415328977792 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 349750955008199 (by decide)) (takeCaseHH2 (fun _ => quickHH2 8856639025044269 (by decide)) (capEndHH2 (by decide))))
private lemma row_6_2_1_2HH2:certifiedHH2 370511819949115 362050403521824 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 10695637127721941 (by decide)) (capEndHH2 (by decide)))
private lemma row_6_2_1HH2:certifiedHH2 200384975635 191257476768 [43, 67]:=branchHH2 (takeCaseHH2 row_6_2_1_1HH2 (takeCaseHH2 row_6_2_1_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_6_2_2_1HH2:certifiedHH2 198180740903015 193903205196624 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 4876156699541905 (by decide)) (capEndHH2 (by decide)))
private lemma row_6_2_2HH2:certifiedHH2 4608854439605 4406891027196 [43, 67]:=branchHH2 (takeCaseHH2 row_6_2_2_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_6_2_3HH2:certifiedHH2 106003652110915 101366462687040 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_6_2_4HH2:certifiedHH2 2438083998551045 2331436610863452 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_6_2_5HH2:certifiedHH2 56075931966674035 53623050018920928 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_6_2HH2:certifiedHH2 8712390245 7969061532 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_6_2_1HH2 (takeCaseHH2 row_6_2_2HH2 (takeCaseHH2 row_6_2_3HH2 (takeCaseHH2 row_6_2_4HH2 (takeCaseHH2 row_6_2_5HH2 (capEndHH2 (by decide)))))))
private lemma row_6_3_1_1HH2:certifiedHH2 163714525093795 159913338055680 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1227081220976381 (by decide)) (capEndHH2 (by decide)))
private lemma row_6_3_1HH2:certifiedHH2 3807314537065 3634394046720 [43, 67]:=branchHH2 (takeCaseHH2 row_6_3_1_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_6_3_2HH2:certifiedHH2 87568234352495 83742496159840 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_6_3_3HH2:certifiedHH2 2014069390107385 1926228844761600 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_6_3_4HH2:certifiedHH2 46323595972469855 44303414862602080 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_6_3HH2:certifiedHH2 165535414655 151433085280 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_6_3_1HH2 (takeCaseHH2 row_6_3_2HH2 (takeCaseHH2 row_6_3_3HH2 (takeCaseHH2 row_6_3_4HH2 (capEndHH2 (by decide))))))
private lemma row_6_4_1HH2:certifiedHH2 72338976204235 69053988875808 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_6_4_2HH2:certifiedHH2 1663796452697405 1591118993680076 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_6_4_3HH2:certifiedHH2 38267318412040315 36598614104178240 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_6_4HH2:certifiedHH2 3145172878445 2877249536492 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_6_4_1HH2 (takeCaseHH2 row_6_4_2HH2 (takeCaseHH2 row_6_4_3HH2 (capEndHH2 (by decide)))))
private lemma row_6_5_1HH2:certifiedHH2 1374440547880465 1312026290628480 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_6_5_2HH2:certifiedHH2 31612132601250695 30231272446564560 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_6_5HH2:certifiedHH2 59758284690455 54667762109520 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_6_5_1HH2 (takeCaseHH2 row_6_5_2HH2 (capEndHH2 (by decide))))
private lemma row_6_6_1HH2:certifiedHH2 26114370409728835 24928500023929248 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_6_6HH2:certifiedHH2 1135407409118645 1038687500997052 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_6_6_1HH2 (capEndHH2 (by decide)))
private lemma row_6_7HH2:certifiedHH2 21572740773254255 19735062539860160 [23, 43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_6HH2:certifiedHH2 24134045 20916172 [19, 23, 43, 67]:=branchHH2 (takeCaseHH2 row_6_1HH2 (takeCaseHH2 row_6_2HH2 (takeCaseHH2 row_6_3HH2 (takeCaseHH2 row_6_4HH2 (takeCaseHH2 row_6_5HH2 (takeCaseHH2 row_6_6HH2 (takeCaseHH2 row_6_7HH2 (capEndHH2 (by decide)))))))))
private lemma row_7_1_1_1HH2:certifiedHH2 5895536914735 5742744268800 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 12965114345369 (by decide)) (takeCaseHH2 (fun _ => quickHH2 3255095248124147 (by decide)) (capEndHH2 (by decide))))
private lemma row_7_1_1_2HH2:certifiedHH2 253508087333605 247068520473600 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 411819526746443 (by decide)) (capEndHH2 (by decide)))
private lemma row_7_1_1HH2:certifiedHH2 137105509645 130516915200 [43, 67]:=branchHH2 (takeCaseHH2 row_7_1_1_1HH2 (takeCaseHH2 row_7_1_1_2HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))))
private lemma row_7_1_2_1HH2:certifiedHH2 135597349038905 132322399193600 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1483639892267983 (by decide)) (capEndHH2 (by decide)))
private lemma row_7_1_2HH2:certifiedHH2 3153426721835 3007327254400 [43, 67]:=branchHH2 (takeCaseHH2 row_7_1_2_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_7_1_3HH2:certifiedHH2 72528814602205 69173965056000 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_7_1_4HH2:certifiedHH2 1668162735850715 1591006634492800 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_7_1_5HH2:certifiedHH2 38367742924566445 36593158031539200 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_7_1HH2:certifiedHH2 5961109115 5438204800 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_7_1_1HH2 (takeCaseHH2 row_7_1_2HH2 (takeCaseHH2 row_7_1_3HH2 (takeCaseHH2 row_7_1_4HH2 (takeCaseHH2 row_7_1_5HH2 (capEndHH2 (by decide)))))))
private lemma row_7_2_1_1HH2:certifiedHH2 112015201379965 109399278320640 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 1131507305887523 (by decide)) (capEndHH2 (by decide)))
private lemma row_7_2_1HH2:certifiedHH2 2605004683255 2486347234560 [43, 67]:=branchHH2 (takeCaseHH2 row_7_2_1_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_7_2_2HH2:certifiedHH2 59915107714865 57289584196320 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_7_2_3HH2:certifiedHH2 1378047477441895 1317764034316800 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_7_2_4HH2:certifiedHH2 31695091981163585 30308676387087840 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_7_2HH2:certifiedHH2 113261073185 103597801440 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_7_2_1HH2 (takeCaseHH2 row_7_2_2HH2 (takeCaseHH2 row_7_2_3HH2 (takeCaseHH2 row_7_2_4HH2 (capEndHH2 (by decide))))))
private lemma row_7_3_1HH2:certifiedHH2 49495088981845 47247123302400 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_7_3_2HH2:certifiedHH2 1138387046582435 1088652466092800 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_7_3_3HH2:certifiedHH2 26182902071396005 25040975350272000 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_7_3HH2:certifiedHH2 2151960390515 1968630137600 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_7_3_1HH2 (takeCaseHH2 row_7_3_2HH2 (takeCaseHH2 row_7_3_3HH2 (capEndHH2 (by decide)))))
private lemma row_7_4_1HH2:certifiedHH2 940406690655055 897701868591360 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_7_4_2HH2:certifiedHH2 21629353885066265 20684547222125920 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_7_4HH2:certifiedHH2 40887247419785 37404244524640 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_7_4_1HH2 (takeCaseHH2 row_7_4_2HH2 (capEndHH2 (by decide))))
private lemma row_7_5_1HH2:certifiedHH2 17867727122446045 17056342029081600 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_7_5HH2:certifiedHH2 776857700975915 710680917878400 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_7_5_1HH2 (capEndHH2 (by decide)))
private lemma row_7_6HH2:certifiedHH2 14760296318542385 13502937711599840 [23, 43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_7HH2:certifiedHH2 313742585 271910240 [19, 23, 43, 67]:=branchHH2 (takeCaseHH2 row_7_1HH2 (takeCaseHH2 row_7_2HH2 (takeCaseHH2 row_7_3HH2 (takeCaseHH2 row_7_4HH2 (takeCaseHH2 row_7_5HH2 (takeCaseHH2 row_7_6HH2 (capEndHH2 (by decide))))))))
private lemma row_8_1_1_1HH2:certifiedHH2 76641979891555 74655675578880 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 735451956330173 (by decide)) (capEndHH2 (by decide)))
private lemma row_8_1_1HH2:certifiedHH2 1782371625385 1696719899520 [43, 67]:=branchHH2 (takeCaseHH2 row_8_1_1_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_8_1_2HH2:certifiedHH2 40994547383855 39095254351440 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_8_1_3HH2:certifiedHH2 942874589828665 899261546745600 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_8_1_4HH2:certifiedHH2 21686115566059295 20683086271811280 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_8_1HH2:certifiedHH2 77494418495 70696662480 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_8_1_1HH2 (takeCaseHH2 row_8_1_2HH2 (takeCaseHH2 row_8_1_3HH2 (takeCaseHH2 row_8_1_4HH2 (capEndHH2 (by decide))))))
private lemma row_8_2_1HH2:certifiedHH2 33865060882315 32322514085856 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_8_2_2HH2:certifiedHH2 778896400293245 744764595394932 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_8_2_3HH2:certifiedHH2 17914617206744635 17130932465503680 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_8_2HH2:certifiedHH2 1472393951405 1346771420244 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_8_2_1HH2 (takeCaseHH2 row_8_2_2HH2 (takeCaseHH2 row_8_2_3HH2 (capEndHH2 (by decide)))))
private lemma row_8_3_1HH2:certifiedHH2 643436156763985 614212603626240 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_8_3_2HH2:certifiedHH2 14799031605571655 14152482075221280 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_8_3HH2:certifiedHH2 27975485076695 25592191817760 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_8_3_1HH2 (takeCaseHH2 row_8_3_2HH2 (capEndHH2 (by decide))))
private lemma row_8_4_1HH2:certifiedHH2 12225286978515715 11670124304893536 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_8_4HH2:certifiedHH2 531534216457205 486255179370564 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_8_4_1HH2 (capEndHH2 (by decide)))
private lemma row_8_5HH2:certifiedHH2 10099150112686895 9238851942873840 [23, 43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_8HH2:certifiedHH2 4078653605 3534833124 [19, 23, 43, 67]:=branchHH2 (takeCaseHH2 row_8_1HH2 (takeCaseHH2 row_8_2HH2 (takeCaseHH2 row_8_3HH2 (takeCaseHH2 row_8_4HH2 (takeCaseHH2 row_8_5HH2 (capEndHH2 (by decide)))))))
private lemma row_9_1_1_1HH2:certifiedHH2 996345738590215 970523782609920 [67]:=branchHH2 (takeCaseHH2 (fun _ => quickHH2 2337553716295025 (by decide)) (capEndHH2 (by decide)))
private lemma row_9_1_1HH2:certifiedHH2 23170831130005 22057358695680 [43, 67]:=branchHH2 (takeCaseHH2 row_9_1_1_1HH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide))))
private lemma row_9_1_2HH2:certifiedHH2 532929115990115 508238306612960 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_9_1_3HH2:certifiedHH2 12257369667772645 11690400108710400 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_9_1HH2:certifiedHH2 1007427440435 919056612320 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_9_1_1HH2 (takeCaseHH2 row_9_1_2HH2 (takeCaseHH2 row_9_1_3HH2 (capEndHH2 (by decide)))))
private lemma row_9_2_1HH2:certifiedHH2 440245791470095 420192683152704 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_9_2_2HH2:certifiedHH2 10125653203812185 9681939740976888 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_9_2HH2:certifiedHH2 19141121368265 17508028464696 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_9_2_1HH2 (takeCaseHH2 row_9_2_2HH2 (capEndHH2 (by decide))))
private lemma row_9_3_1HH2:certifiedHH2 8364670037931805 7984763847836160 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_9_3HH2:certifiedHH2 363681305997035 332698493659840 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_9_3_1HH2 (capEndHH2 (by decide)))
private lemma row_9_4HH2:certifiedHH2 6909944813943665 6321317332367576 [23, 43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_9HH2:certifiedHH2 53022496865 45952830616 [19, 23, 43, 67]:=branchHH2 (takeCaseHH2 row_9_1HH2 (takeCaseHH2 row_9_2HH2 (takeCaseHH2 row_9_3HH2 (takeCaseHH2 row_9_4HH2 (capEndHH2 (by decide))))))
private lemma row_10_1_1HH2:certifiedHH2 301220804690065 286745663045760 [43, 67]:=branchHH2 (takeCaseHH2 (branchHH2 (capEndHH2 (by decide))) (capEndHH2 (by decide)))
private lemma row_10_1_2HH2:certifiedHH2 6928078507871495 6607097986012720 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_10_1HH2:certifiedHH2 13096556725655 11947735960240 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_10_1_1HH2 (takeCaseHH2 row_10_1_2HH2 (capEndHH2 (by decide))))
private lemma row_10_2_1HH2:certifiedHH2 5723195289111235 5462504881021728 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_10_2HH2:certifiedHH2 248834577787445 227604370042572 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_10_2_1HH2 (capEndHH2 (by decide)))
private lemma row_10_3HH2:certifiedHH2 4727856977961455 4325080417606880 [23, 43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_10HH2:certifiedHH2 689292459245 597386798012 [19, 23, 43, 67]:=branchHH2 (takeCaseHH2 row_10_1HH2 (takeCaseHH2 row_10_2HH2 (takeCaseHH2 row_10_3HH2 (capEndHH2 (by decide)))))
private lemma row_11_1_1HH2:certifiedHH2 3915870460970845 3727693619596800 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_11_1HH2:certifiedHH2 170255237433515 155320567483200 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_11_1_1HH2 (capEndHH2 (by decide)))
private lemma row_11_2HH2:certifiedHH2 3234849511236785 2958856810554960 [23, 43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_11_3HH2:certifiedHH2 61462140713498915 56226045428918400 [23, 43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_11HH2:certifiedHH2 8960801970185 7766028374160 [19, 23, 43, 67]:=branchHH2 (takeCaseHH2 row_11_1HH2 (takeCaseHH2 row_11_2HH2 (takeCaseHH2 row_11_3HH2 (capEndHH2 (by decide)))))
private lemma row_12_1_1HH2:certifiedHH2 50906315992620985 48460017054760320 [43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_12_1HH2:certifiedHH2 2213318086635695 2019167377281680 [23, 43, 67]:=branchHH2 (takeCaseHH2 row_12_1_1HH2 (capEndHH2 (by decide)))
private lemma row_12_2HH2:certifiedHH2 42053043646078205 38465138537216004 [23, 43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_12HH2:certifiedHH2 116490425612405 100958368864084 [19, 23, 43, 67]:=branchHH2 (takeCaseHH2 row_12_1HH2 (takeCaseHH2 row_12_2HH2 (capEndHH2 (by decide))))
private lemma row_13_1HH2:certifiedHH2 28773135126264035 26249175904661920 [23, 43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma row_13HH2:certifiedHH2 1514375532961265 1312458795233096 [19, 23, 43, 67]:=branchHH2 (takeCaseHH2 row_13_1HH2 (capEndHH2 (by decide)))
private lemma row_14HH2:certifiedHH2 19686881928496445 17061964338030252 [19, 23, 43, 67]:=branchHH2 (capEndHH2 (by decide))
private lemma rowHH2:certifiedHH2 5 4 [13, 19, 23, 43, 67]:=branchHH2 (takeCaseHH2 row_1HH2 (takeCaseHH2 row_2HH2 (takeCaseHH2 row_3HH2 (takeCaseHH2 row_4HH2 (takeCaseHH2 row_5HH2 (takeCaseHH2 row_6HH2 (takeCaseHH2 row_7HH2 (takeCaseHH2 row_8HH2 (takeCaseHH2 row_9HH2 (takeCaseHH2 row_10HH2 (takeCaseHH2 row_11HH2 (takeCaseHH2 row_12HH2 (takeCaseHH2 row_13HH2 (takeCaseHH2 row_14HH2 (capEndHH2 (by decide))))))))))))))))
private def coinsKHH2:List ℕ:=[1, 3, 5, 13, 15, 19, 23, 39, 43, 57, 65, 67, 69, 95, 115, 129, 195, 201, 215, 247, 285, 299, 335, 345, 437, 559, 645, 741, 817, 871, 897, 989, 1005, 1235, 1273, 1311, 1495, 1541, 1677, 2185, 2451, 2613, 2795, 2881, 2967, 3705, 3819, 4085, 4355, 4485, 4623, 4945, 5681, 6365, 6555, 7705, 8385, 8643, 10621, 12255, 12857, 13065, 14405, 14835, 16549, 17043, 18791, 19095, 20033, 23115, 28405, 29279, 31863, 37453, 38571, 43215, 49647, 53105, 54739, 56373, 60099, 64285, 66263, 82745, 85215, 87837, 93955, 100165, 112359, 146395, 159315, 164217, 187265, 192855, 198789, 244283, 248235, 273695, 281865, 300495, 331315, 380627, 439185, 561795, 711607, 732849, 821085, 861419, 993945, 1141881, 1221415, 1258997, 1903135, 2134821, 2584257, 3558035, 3664245, 3776991, 4307095, 5709405, 6294985, 10674105, 12921285, 16366961, 18884955, 49100883, 81834805]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certKHH2:testChain 245504415 39 31 237045345 0 0 coinsKHH2:=by decide
set_option maxHeartbeats 1300000 in
private lemma boxKHH2 (p q:ℕ) (P:p.Prime) (Q:q.Prime)
   (hp:69 ≤ p) (hq:p+2 ≤ q)
   (d e f g h a b:ℕ) (hd:0 < d) (he:0 < e) (hf:0 < f) (hg:0 < g) (hh:0 < h)
   (ha:0 < a) (hb:0 < b) :
   let n:=15*13^d*19^e*23^f*43^g*67^h*p^a*q^b
   n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False:=by
 intro n top hw defi
 let N:=5*13^d*19^e*23^f*43^g*67^h
 let D:=4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 43 g*geomSum 67 h
 let m:=p^a*q^b
 have em:n = 3*N*m:=by unfold n N m; ring
 rw [em] at top hw defi
 have vl:245504415 ≤ 3*N:=Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
   (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
     (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 43)) (Nat.le_self_pow hh.ne' 67))
 have pm:p ≤ q^b:=(show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
 have ml:69^2 ≤ m:=by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
 have ah:a ≤ 6:=by
   by_contra! high
   have low:69^8 ≤ m:=by
     rw [show 69^8=69^7*69 by decide]
     exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
   exact (by decide:(10:ℕ)^21 ≤ 245504415*69^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
 have cop {x:ℕ} (X:x.Prime) (lo:69 ≤ x):(3*N).Coprime x:=by
   have sm {i:ℕ} (l:0 < i) (u:i < 69):i.Coprime x :=
     (X.coprime_iff_not_dvd.mpr (fun h => by have:=Nat.le_of_dvd l h; omega)).symm
   exact (sm (i:=3) (by decide) (by decide)).mul_left
     ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
       ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
       ((sm (i:=43) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=67) (by decide) (by decide)).pow_left _))
 have sv:sig (3*N) = 6*D:=by
   have base:sig 15 = 24:=by decide
   rw [show 3*N = 15*13^d*19^e*23^f*43^g*67^h by unfold N;ring]
   unfold D
   rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*43^g) (67^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
     sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (43^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
     sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
     sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
     sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
     base,
     sigSum (by norm_num:Nat.Prime 13),
     sigSum (by norm_num:Nat.Prime 19),
     sigSum (by norm_num:Nat.Prime 23),
     sigSum (by norm_num:Nat.Prime 43),
     sigSum (by norm_num:Nat.Prime 67)]
   ring
 have sys:sig (3*N*m) = 6*D*(geomSum p a*geomSum q b):=by
   have cm:(3*N).Coprime m:=((cop P hp).pow_right _).mul_right ((cop Q (by omega)).pow_right _)
   rw [sig_mul cm,sv]
   unfold m
   rw [sig_mul ((((Nat.coprime_primes P Q).mpr (by omega)).pow_left a).pow_right b),sigSum P,sigSum Q]
 have dt:D<N:=by
   have lo:1 < p^a:=lt_of_lt_of_le (by omega) (Nat.le_self_pow ha.ne' _)
   have s:=sig_def hw.1.pos lo (show 3*N*p^a ∣ 3*N*m from Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)) defi
   rw [sv] at s
   clear * - s; omega
 have df:D*geomSum p a < N*p^a:=by
   have lo:1<q^b:=by omega
   have ss:=sig_def hw.1.pos lo (show 3*N*p^a*q^b ∣ 3*N*m by rw [mul_assoc]) defi
   rw [sig_mul ((cop P hp).pow_right _),sv,sigSum P] at ss
   nlinarith only [ss]
 have cert:certifiedHH2 N D []:=rowHH2 d hd (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
 have lim:3*N*69^2 < 10^21:=lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
 obtain ⟨ctrl,bar⟩:=cert lim dt
 have ab:N*(p^a*q^b) < D*(geomSum p a*geomSum q b):=by
   have huge:2*(3*N*m) < sig (3*N*m):=by
     have up:3*N*m < wt (3*N*m).properDivisors:=hw.1
     unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
     unfold wt at up; clear * - up; omega
   rw [sys] at huge
   unfold m at huge
   nlinarith only [huge]
 have le:=boundQHH2 ctrl hp (by omega:p<q) ha hb dt df top ab 245504415 vl (by decide)
 have mult:12 ∣ sig (3*N*m):=by
   rw [sys]
   have x:2 ∣ D:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
     (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _) _
   exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl 6) x) _
 have ne:sig (3*N*m) ≠ 2*(3*N*m)+30:=by
   intro eq
   rw [sys] at eq
   unfold m at eq top
   refine bar a ha ah p (q^b) (geomSum q b) hp P pm df ?_ ?_ ?_ (singlePower hb Q.one_lt)
   · intro u lu
     have t:=Nat.mul_le_mul (geomRate lu a) (geomRate (show u+1≤q by omega) b)
     convert t using 1 <;> ring
   · convert top using 1 <;> ring
   · nlinarith only [eq]
 let M:=13^(d-1)*19^(e-1)*23^(f-1)*43^(g-1)*67^(h-1)*m
 have en:3*N*m = 245504415*M:=by
   unfold N M
   conv_lhs => rw [← Nat.sub_add_cancel hd,← Nat.sub_add_cancel he,← Nat.sub_add_cancel hf,← Nat.sub_add_cancel hg,← Nat.sub_add_cancel hh,pow_succ,pow_succ,pow_succ,pow_succ,pow_succ]
   ring
 rw [en] at hw defi top mult ne
 have small:M < 3000000*3000000:=by clear * - top; omega
 have dm:m ≤ M:=Nat.le_mul_of_pos_left _ (by positivity)
 have pw:p ≤ 3000000:=by
   have lc:p*p ≤ m:=Nat.mul_le_mul (Nat.le_self_pow ha.ne' _) pm
   by_contra! high
   exact small.not_ge ((Nat.mul_le_mul high.le high.le).trans (lc.trans dm))
 have bound:bounded (3000000*p) M:=bound_prod
   (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num:Nat.Prime 13) (by omega) _)
     (bound_pwr (by norm_num:Nat.Prime 19) (by omega) _)) (bound_pwr (by norm_num:Nat.Prime 23) (by omega) _))
     (bound_pwr (by norm_num:Nat.Prime 43) (by omega) _)) (bound_pwr (by norm_num:Nat.Prime 67) (by omega) _))
   (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
 have dp:p ∣ M:=dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
 have cp {x:ℕ} (X:x.Prime) (lo:5 < x):x.Coprime 5 :=
   X.coprime_iff_not_dvd.mpr (fun h => by have:=Nat.le_of_dvd (by decide:0 < 5) h; omega)
 have co:(49100883*M).Coprime 5:=Nat.Coprime.mul_left (by decide)
   (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
     (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
     (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
     (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
 have rel:245504415*M = 49100883*M*5:=by ring
 rw [rel] at ne mult
 refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
   coinsKHH2 certKHH2 start (by decide) initial (by decide) (by decide) ?_ hw defi
 intro E pos h6 lo hE
 have oddN:Odd (49100883*M):=(show Odd 49100883 by decide).mul
   (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
     (show Odd 43 by decide).pow).mul (show Odd 67 by decide).pow).mul
     ((P.odd_of_ne_two (by omega)).pow.mul (Q.odd_of_ne_two (by omega)).pow))
 have tight:E < 50:=by omega
 rcases smallB pos h6 tight hE oddN mult ne with rfl|rfl|rfl
 · exact ⟨{1,5},by decide,by decide⟩
 · exact ⟨{5,13},by decide,by decide⟩
 · exact ⟨{3,39},by decide,by decide⟩
private lemma caseKHH2 :
 let closes:=fun (slots:List (ℕ × ℕ × Bool)) (next remaining bound:ℕ) =>
   ∀ xs ys:List (ℕ × ℕ),
     List.Forall₂ (fun s x =>
       x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
     (ys.foldr (fun x rest cutoff =>
       cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
       (fun _:ℕ => True) next) ∧ ys.length = remaining →
     ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
     let n:=((xs ++ ys).map fun (p, e) => p ^ e).prod
     n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
 closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (43, 1, false), (67, 1, false)] 69 2 (10 ^ 21):=by
 intro closes xs ys h _
 rcases h with ⟨hs0, ht, hl0⟩
 obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩:=List.forall₂_cons_left_iff.mp hs0
 obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩:=List.forall₂_cons_left_iff.mp hs1
 obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩:=List.forall₂_cons_left_iff.mp hs2
 obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩:=List.forall₂_cons_left_iff.mp hs3
 obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩:=List.forall₂_cons_left_iff.mp hs4
 obtain ⟨⟨p5,e5⟩, _, ⟨_, rfl, he5, g5⟩, hs6, rfl⟩:=List.forall₂_cons_left_iff.mp hs5
 obtain ⟨⟨p6,e6⟩, _, ⟨_, rfl, he6, g6⟩, hs7, rfl⟩:=List.forall₂_cons_left_iff.mp hs6
 obtain rfl:=List.forall₂_nil_left_iff.mp hs7
 obtain ⟨⟨p,a⟩, _, rfl, hl1⟩:=List.length_eq_succ_iff.mp hl0
 obtain ⟨⟨q,b⟩, _, rfl, hl2⟩:=List.length_eq_succ_iff.mp hl1
 obtain rfl:=List.length_eq_zero_iff.mp hl2
 simp only [List.foldr_cons, List.foldr_nil] at ht
 rcases ht with ⟨hp,_,P,_,ha,hq,_,Q,_,hb,_⟩
 have eq0:1 = e0:=g0 rfl
 have eq1:1 = e1:=g1 rfl
 subst e0 e1
 intro n top hw hd
 have en:n = 15*13^e2*19^e3*23^e4*43^e5*67^e6*p^a*q^b:=by simp [n]; ring
 rw [en] at top hw hd
 exact boxKHH2 p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd
theorem sub_H2:OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2:=caseKHH2
end
section
open Finset
private def limitHH3 (N D:ℕ):=max 73 (D/(N-D)+1)
private def withinRangeHH3 (N D:ℕ):Prop :=
 10^21 ≤ 3*N*73*(3000000*73) ∨ N≤D ∨
 let u:=limitHH3 N D
 D*(u+1)*(3000000*73+1) ≤ N*u*(3000000*73) ∧
 (N*u^2 ≤ D*(1+u+u^2) ∨ D*(1+u+u^2)*(3000000*73+1) ≤ N*u^2*(3000000*73))
private instance (N D:ℕ):Decidable (withinRangeHH3 N D):=by unfold withinRangeHH3; infer_instance
set_option maxRecDepth 4500 in
private lemma boundQHH3 {N D p q a b:ℕ} (ok:withinRangeHH3 N D) (lo:73 ≤ p) (pl:p<q)
   (aa:0<a) (bb:0<b) (dt:D<N) (defic:D*geomSum p a < N*p^a)
   (top:3*N*(p^a*q^b)<10^21) (ab:N*(p^a*q^b)<D*(geomSum p a*geomSum q b))
   (B:ℕ) (low:B ≤ 3*N) (sz:10^21 ≤ B*73^3*(3000000*73)) :
   q ≤ 3000000*p:=by
 by_contra! h
 have tq:3000000*73 ≤ q:=by omega
 have pp:73 ≤ p^a:=lo.trans (Nat.le_self_pow aa.ne' p)
 have qq:3000000*73 ≤ q^b:=tq.trans (Nat.le_self_pow bb.ne' q)
 rcases ok with size|opp|checks
 · rw [mul_assoc] at size
   exact top.not_ge (size.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul pp qq)))
 · exact dt.not_ge opp
 have sm:a+b ≤ 3:=by
   by_contra! bad
   obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero bb.ne'
   have le:73^3 ≤ p^a*q^k:=by
     refine (Nat.pow_le_pow_right (by decide:0<73) (show 3≤a+k by omega)).trans ?_
     rw [pow_add]
     exact Nat.mul_le_mul (Nat.pow_le_pow_left lo _) (Nat.pow_le_pow_left (by omega) _)
   rw [pow_succ,← mul_assoc (p^a)]
     at top
   rw [← mul_assoc] at top
   exact top.not_ge (sz.trans (Nat.mul_le_mul (Nat.mul_le_mul low le) tq))
 have one:b=1:=by
   by_contra! hb
   have le:73^3 ≤ p^a*q^(b-1):=by
     have l:73^2 ≤ q^(b-1) :=
       le_trans (by rw [sq]; omega) (Nat.le_self_pow (by omega) q)
     rw [show 73^3=73*73^2 by decide]; exact Nat.mul_le_mul pp l
   conv_rhs at sz => rw [mul_assoc]
   have eq:q^b = q^(b-1)*q:=by rw [← pow_succ,Nat.sub_add_cancel bb]
   rw [eq,← mul_assoc (p^a)] at top
   exact top.not_ge (sz.trans (Nat.mul_le_mul low (Nat.mul_le_mul le tq)))
 subst b
 norm_num [geomSum] at ab
 let u:=limitHH3 N D
 have ul:73 ≤ u:=le_max_left _ _
 have pu:u ≤ p:=by
   apply max_le lo
   apply Nat.succ_le_of_lt
   apply (Nat.div_lt_iff_lt_mul (by omega:0<N-D)).mpr
   have e:=Nat.sub_add_cancel dt.le
   rcases show a=1 ∨ a=2 by omega with rfl|rfl
   · norm_num [geomSum] at defic
     nlinarith only [defic,congrArg (fun x => p*x) e]
   · norm_num [geomSum] at defic
     by_contra! nh
     nlinarith only [defic,Nat.mul_le_mul_left p nh,congrArg (fun x => p^2*x) e,Nat.zero_le D]
 have upper:D*geomSum p a*(3000000*73+1) ≤ N*p^a*(3000000*73):=by
   have t:D*(u+1)*(3000000*73+1) ≤ N*u*(3000000*73):=checks.1
   rcases pu.eq_or_lt with eu|lu
   · rw [← eu] at defic ⊢
     rcases show a=1 ∨ a=2 by omega with rfl|rfl
     · simpa [geomSum,add_comm] using t
     · norm_num [geomSum] at defic ⊢
       exact checks.2.resolve_left defic.not_ge
   have rate:=geomRate lu a
   have z:=Nat.mul_le_mul_left (D*(3000000*73+1)) rate
   have w:=Nat.mul_le_mul_right (p^a) t
   apply Nat.le_of_mul_le_mul_left _ (show 0<u by omega)
   nlinarith only [z,w]
 have z:=Nat.mul_le_mul defic.le (show q-3000000*73 ≤ q-3000000*73 from le_rfl)
 have e:=Nat.sub_add_cancel tq
 nlinarith only [ab,upper,z,congrArg (fun x => D*geomSum p a*x) e,congrArg (fun x => N*p^a*x) e]
private def barrierHH3 (N D a:ℕ):=∀ p m v:ℕ,
   73 ≤ p → p.Prime → p ≤ m → D*geomSum p a < N*p^a →
   (∀ u:ℕ, u+1 ≤ p → u^2*(geomSum p a*v) ≤ (u+1)^2*(p^a*m)) →
   3*(N*p^a)*m < 10^21 → N*p^a*m+5 = D*geomSum p a*v → m < v ∧ v-m ∣ m-1 → False
private lemma blockHH3 {N D a n:ℕ} (s:safe N D a 73 n)
   (cap:10^21 ≤ 3*(N*(73+2*n)^a)*(73+2*n) ∨
     D*(73+2*n)^2 ≤ N*(72+2*n)^2):barrierHH3 N D a:=by
 intro p m v hp P pm df rt top eq ad
 have le:p < 73+2*n:=by
   by_contra! h
   rcases cap with size|ratio
   · exact top.not_ge (size.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left N
       (Nat.pow_le_pow_left h _))) (h.trans pm)))
   · have b:=rt (72+2*n) (by omega)
     rw [show 72+2*n+1 = 73+2*n by omega] at b
     have z:=Nat.mul_le_mul_left D b
     have w:=Nat.mul_le_mul_right (p^a*m) ratio
     have e:=congrArg (fun x => (72+2*n)^2*x) eq
     have pos:0 < (72+2*n)^2:=by positivity
     nlinarith only [z,w,e,pos]
 obtain ⟨k,hk⟩:=P.odd_of_ne_two (by omega)
 have bad:=s (k-36) (by omega)
 rw [show 73+2*(k-36)=p by omega] at bad
 exact bad ⟨P,df,m,v,top,eq,ad⟩
private def shieldHH3 (N D:ℕ):=D<N → withinRangeHH3 N D ∧ ∀ a:ℕ, 0<a → a≤6 → barrierHH3 N D a
private lemma quickHH3 {N D:ℕ} (x:ℕ) (h:withinRangeHH3 N D ∧
   (N≤D ∨ D*73^2≤N*72^2 ∨ (¬ x ∣ 5 ∧ x ∣ N ∧ x ∣ D) ∨
   (0<x ∧ x<period D ∧ N*x%D=5 ∧ 10^21 ≤ 3*N*(period D-x)))):shieldHH3 N D:=by
 intro dt
 refine ⟨h.1,?_⟩
 intro a _ _
 rcases h.2 with opp|low|⟨lo,hn,hd⟩|⟨lo,hi,inv,cap⟩
 · exact False.elim (dt.not_ge opp)
 · exact blockHH3 (n:=0) (by intro i hi; omega) (Or.inr low)
 · intro p m v _ _ _ _ _ _ eq _
   have dn:x ∣ N*p^a*m:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hn _) _
   have dz:x ∣ N*p^a*m+5:=eq ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
   exact lo ((Nat.dvd_add_right dn).mp dz)
 · intro p m v _ _ _ _ _ top eq _
   rw [mul_assoc N,mul_assoc D] at eq
   obtain ⟨k,hk⟩:=progression eq inv
   have le:1 ≤ k:=by
     by_contra! h
     rw [show k=0 by omega,mul_zero] at hk
     omega
   have l:=Nat.mul_le_mul_left (period D) le
   rw [mul_one,← hk] at l
   rw [mul_assoc 3,mul_assoc N,← mul_assoc 3] at top
   exact top.not_ge (cap.trans (Nat.mul_le_mul_left _ (by omega)))
private def certifiedHH3 (N D:ℕ):List ℕ → Prop
 | [] => 3*N*73^2 < 10^21 → shieldHH3 N D
 | x::xs => ∀ e:ℕ, 1≤e → 0<x → certifiedHH3 (N*x^e) (D*geomSum x e) xs
private def aboveHH3 (N D x k:ℕ) (xs:List ℕ) :=
 ∀ e:ℕ, k≤e → 0<x → certifiedHH3 (N*x^e) (D*geomSum x e) xs
private lemma vacantHH3 {N D:ℕ} (xs:List ℕ) (size:10^21 ≤ 3*N*73^2):certifiedHH3 N D xs:=by
 induction xs generalizing N D with
 | nil => exact fun h => False.elim (size.not_gt h)
 | cons x xs ih =>
   intro e h hx
   apply ih
   exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pow_pos hx e))))
private lemma capEndHH3 {N D x k:ℕ} {xs:List ℕ} (size:10^21 ≤ 3*(N*x^k)*73^2) :
   aboveHH3 N D x k xs:=by
 intro e h hx
 apply vacantHH3
 exact size.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
   (Nat.mul_le_mul_left N (Nat.pow_le_pow_right hx h))))
private lemma takeCaseHH3 {N D x k:ℕ} {xs:List ℕ}
   (here:certifiedHH3 (N*x^k) (D*geomSum x k) xs) (rest:aboveHH3 N D x (k+1) xs) :
   aboveHH3 N D x k xs:=by
 intro e he hx
 rcases he.eq_or_lt with rfl|lt
 · exact here
 · exact rest _ lt hx
private lemma branchHH3 {N D x:ℕ} {xs:List ℕ}
   (h:aboveHH3 N D x 1 xs):certifiedHH3 N D (x::xs):=h
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_11_73:safe 86720465 85155840 1 73 19 :=
 scan_sound 86720465 85155840 1 73 [(332908621,42),(3,0),(7,0),(557271163,36),(3,0),(496762775,32),(5,0),(3,0),(812316413,28),(7,0),(3,0),(5,0),(459478549,24),(3,0),(987965009,22),(65,0),(3,0),(1300247327,20),(621080233,19)] (by decide)
private lemma b_1_1_1_1_11HH3:barrierHH3 86720465 85155840 1:=blockHH3 (n:=19) z_1_1_1_1_11_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_12_73:safe 86720465 85155840 2 73 19 :=
 scan_sound 86720465 85155840 2 73 [(81001295845,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(72283854661,0),(7,0),(3,0),(5,0),(72267104821,0),(3,0),(167165636989,0),(127595182789,0),(3,0),(65,0),(180640922029,0)] (by decide)
private lemma b_1_1_1_1_12HH3:barrierHH3 86720465 85155840 2:=blockHH3 (n:=19) z_1_1_1_1_12_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_13_73:safe 86720465 85155840 3 73 19 :=
 scan_sound 86720465 85155840 3 73 [(65,0),(3,0),(7,0),(2416858455643,0),(3,0),(65,0),(5,0),(3,0),(7584124776653,0),(7,0),(3,0),(5,0),(14379832533589,0),(3,0),(16782022631225,0),(65,0),(3,0),(19375229198999,0),(65,0)] (by decide)
private lemma b_1_1_1_1_13HH3:barrierHH3 86720465 85155840 3:=blockHH3 (n:=19) z_1_1_1_1_13_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_14_73:safe 86720465 85155840 4 73 19 :=
 scan_sound 86720465 85155840 4 73 [(206222889959125,0),(3,0),(7,0),(167208251290165,0),(3,0),(141940916304805,0),(5,0),(3,0),(782412855018901,0),(7,0),(3,0),(5,0),(348200701433461,0),(3,0),(1081000056828997,0),(1363426734906517,0),(3,0),(1579567646622085,0),(315919282524325,0)] (by decide)
private lemma b_1_1_1_1_14HH3:barrierHH3 86720465 85155840 4:=blockHH3 (n:=19) z_1_1_1_1_14_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_15_73:safe 86720465 85155840 5 73 19 :=
 scan_sound 86720465 85155840 5 73 [(1474688494076461,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(66883260076009373,0),(7,0),(3,0),(5,0),(25097294425292437,0),(3,0),(65,0),(1235,0),(3,0),(1235,0),(216813901973995033,0)] (by decide)
private lemma b_1_1_1_1_15HH3:barrierHH3 86720465 85155840 5:=blockHH3 (n:=19) z_1_1_1_1_15_73 (by decide)
private lemma b_1_1_1_1_16HH3:barrierHH3 86720465 85155840 6:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_1HH3:certifiedHH3 86720465 85155840 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_1_1_1_11HH3
 · exact b_1_1_1_1_12HH3
 · exact b_1_1_1_1_13HH3
 · exact b_1_1_1_1_14HH3
 · exact b_1_1_1_1_15HH3
 · exact b_1_1_1_1_16HH3
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_21_73:safe 6157153015 6047247360 1 73 20 :=
 scan_sound 6157153015 6047247360 1 73 [(54040080587,0),(3,0),(7,0),(88638153773,0),(3,0),(45139471921,0),(5,0),(3,0),(1491473563,0),(7,0),(3,0),(5,0),(114907093187,0),(3,0),(16977238183,0),(65,0),(3,0),(80182581865,0),(119277830543,0),(3,0)] (by decide)
private lemma b_1_1_1_1_21HH3:barrierHH3 6157153015 6047247360 1:=blockHH3 (n:=20) z_1_1_1_1_21_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_22_73:safe 6157153015 6047247360 2 73 20 :=
 scan_sound 6157153015 6047247360 2 73 [(4421924239475,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(3156516808211,0),(7,0),(3,0),(5,0),(4504588421027,0),(3,0),(7377366805019,0),(1858932474515,0),(3,0),(65,0),(10855526043755,0),(3,0)] (by decide)
private lemma b_1_1_1_1_22HH3:barrierHH3 6157153015 6047247360 2:=blockHH3 (n:=20) z_1_1_1_1_22_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_23_73:safe 6157153015 6047247360 3 73 20 :=
 scan_sound 6157153015 6047247360 3 73 [(65,0),(3,0),(7,0),(10914445913933,0),(3,0),(65,0),(5,0),(3,0),(823777613575243,0),(7,0),(3,0),(5,0),(289444917662339,0),(3,0),(941980233458815,0),(65,0),(3,0),(1149418184344369,0),(65,0),(3,0)] (by decide)
private lemma b_1_1_1_1_23HH3:barrierHH3 6157153015 6047247360 3:=blockHH3 (n:=20) z_1_1_1_1_23_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_1_24_73:safe 6157153015 6047247360 4 73 20 :=
 scan_sound 6157153015 6047247360 4 73 [(9338786289402371,0),(3,0),(7,0),(15204466529263523,0),(3,0),(29276787533130419,0),(5,0),(3,0),(40012964251846979,0),(7,0),(3,0),(5,0),(39856034344837475,0),(3,0),(62605449545183507,0),(43386145303866947,0),(3,0),(54812877309423059,0),(157224898233623987,0),(3,0)] (by decide)
private lemma b_1_1_1_1_24HH3:barrierHH3 6157153015 6047247360 4:=blockHH3 (n:=20) z_1_1_1_1_24_73 (by decide)
private lemma b_1_1_1_1_25HH3:barrierHH3 6157153015 6047247360 5:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_1_26HH3:barrierHH3 6157153015 6047247360 6:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_1_2HH3:certifiedHH3 6157153015 6047247360 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_1_1_1_21HH3
 · exact b_1_1_1_1_22HH3
 · exact b_1_1_1_1_23HH3
 · exact b_1_1_1_1_24HH3
 · exact b_1_1_1_1_25HH3
 · exact b_1_1_1_1_26HH3
private lemma row_1_1_1_1HH3:certifiedHH3 1221415 1182720 [71]:=branchHH3 (takeCaseHH3 row_1_1_1_1_1HH3 (takeCaseHH3 row_1_1_1_1_2HH3 (takeCaseHH3 (fun _ => quickHH3 66919060357 (by decide)) (takeCaseHH3 (fun _ => quickHH3 5928993078227 (by decide)) (takeCaseHH3 (fun _ => quickHH3 379100934837781 (by decide)) (capEndHH3 (by decide)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_11_73:safe 3728979995 3663636480 1 73 21 :=
 scan_sound 3728979995 3663636480 1 73 [(46108845415,0),(3,0),(7,0),(42087506161,0),(3,0),(11668216901,0),(5,0),(3,0),(4015364471,0),(7,0),(3,0),(5,0),(22991942335,0),(3,0),(1231288691,0),(65,0),(3,0),(12338047709,0),(18134814331,0),(3,0),(95,0)] (by decide)
private lemma b_1_1_1_2_11HH3:barrierHH3 3728979995 3663636480 1:=blockHH3 (n:=21) z_1_1_1_2_11_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_12_73:safe 3728979995 3663636480 2 73 21 :=
 scan_sound 3728979995 3663636480 2 73 [(3913194641455,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(5285141239375,0),(7,0),(3,0),(5,0),(5527939305247,0),(3,0),(715792447735,0),(3093707094223,0),(3,0),(65,0),(3996003932551,0),(3,0),(65,0)] (by decide)
private lemma b_1_1_1_2_12HH3:barrierHH3 3728979995 3663636480 2:=blockHH3 (n:=21) z_1_1_1_2_12_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_13_73:safe 3728979995 3663636480 3 73 21 :=
 scan_sound 3728979995 3663636480 3 73 [(65,0),(3,0),(7,0),(251128683680401,0),(3,0),(65,0),(5,0),(3,0),(308131932454631,0),(7,0),(3,0),(5,0),(178203458209663,0),(3,0),(722187578902571,0),(65,0),(3,0),(790439922746693,0),(65,0),(3,0),(95,0)] (by decide)
private lemma b_1_1_1_2_13HH3:barrierHH3 3728979995 3663636480 3:=blockHH3 (n:=21) z_1_1_1_2_13_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_1_2_14_73:safe 3728979995 3663636480 4 73 21 :=
 scan_sound 3728979995 3663636480 4 73 [(19915428592006399,0),(3,0),(7,0),(24643266955755295,0),(3,0),(14868402639254383,0),(5,0),(3,0),(235252878840127,0),(7,0),(3,0),(5,0),(16924010886157279,0),(3,0),(42642485711013199,0),(64605397080477247,0),(3,0),(81086485960867087,0),(69036446873600623,0),(3,0),(27705281178874399,0)] (by decide)
private lemma b_1_1_1_2_14HH3:barrierHH3 3728979995 3663636480 4:=blockHH3 (n:=21) z_1_1_1_2_14_73 (by decide)
private lemma b_1_1_1_2_15HH3:barrierHH3 3728979995 3663636480 5:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_1_2_16HH3:barrierHH3 3728979995 3663636480 6:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_1_2_1HH3:certifiedHH3 3728979995 3663636480 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_1_1_2_11HH3
 · exact b_1_1_1_2_12HH3
 · exact b_1_1_1_2_13HH3
 · exact b_1_1_1_2_14HH3
 · exact b_1_1_1_2_15HH3
 · exact b_1_1_1_2_16HH3
private lemma row_1_1_1_2HH3:certifiedHH3 52520845 50883840 [71]:=branchHH3 (takeCaseHH3 row_1_1_1_2_1HH3 (takeCaseHH3 (fun _ => quickHH3 34148504105 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1269608071951 (by decide)) (takeCaseHH3 (fun _ => quickHH3 63887365349369 (by decide)) (capEndHH3 (by decide))))))
private lemma row_1_1_1_3HH3:certifiedHH3 2258396335 2188032000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 27231400093 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1088661349883 (by decide)) (takeCaseHH3 (fun _ => quickHH3 67382416294573 (by decide)) (takeCaseHH3 (fun _ => quickHH3 9471401506726763 (by decide)) (capEndHH3 (by decide))))))
private lemma row_1_1_1_4HH3:certifiedHH3 97111042405 94085402880 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 943308914263 (by decide)) (takeCaseHH3 (fun _ => quickHH3 84099663343985 (by decide)) (takeCaseHH3 (fun _ => quickHH3 4850130962941063 (by decide)) (capEndHH3 (by decide)))))
private lemma row_1_1_1_5HH3:certifiedHH3 4175774823415 4045672350720 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 65 (by decide)) (takeCaseHH3 (fun _ => quickHH3 65 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_1_1_6HH3:certifiedHH3 179558317406845 173963911107840 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1987813578770959 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_1_1HH3:certifiedHH3 28405 26880 [43, 71]:=branchHH3 (takeCaseHH3 row_1_1_1_1HH3 (takeCaseHH3 row_1_1_1_2HH3 (takeCaseHH3 row_1_1_1_3HH3 (takeCaseHH3 row_1_1_1_4HH3 (takeCaseHH3 row_1_1_1_5HH3 (takeCaseHH3 row_1_1_1_6HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_11_73:safe 1994570695 1962132480 1 73 25 :=
 scan_sound 1994570695 1962132480 1 73 [(20295818555,0),(3,0),(7,0),(395,0),(3,0),(4375653505,0),(5,0),(3,0),(28922585611,0),(7,0),(3,0),(5,0),(12126669491,0),(3,0),(26185612759,0),(65,0),(3,0),(38646567481,0),(32004255551,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_1_1_2_1_11HH3:barrierHH3 1994570695 1962132480 1:=blockHH3 (n:=25) z_1_1_2_1_11_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_12_73:safe 1994570695 1962132480 2 73 25 :=
 scan_sound 1994570695 1962132480 2 73 [(763348658531,0),(3,0),(7,0),(16985,0),(3,0),(95,0),(5,0),(3,0),(125985228035,0),(7,0),(3,0),(5,0),(1977218251667,0),(3,0),(1337613793163,0),(1700857755011,0),(3,0),(65,0),(4573963223771,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_1_1_2_1_12HH3:barrierHH3 1994570695 1962132480 2:=blockHH3 (n:=25) z_1_1_2_1_12_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_13_73:safe 1994570695 1962132480 3 73 25 :=
 scan_sound 1994570695 1962132480 3 73 [(65,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(180207185547451,0),(7,0),(3,0),(5,0),(264835503720563,0),(3,0),(155578547277103,0),(65,0),(3,0),(430985171632513,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_1_1_2_1_13HH3:barrierHH3 1994570695 1962132480 3:=blockHH3 (n:=25) z_1_1_2_1_13_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_14_73:safe 1994570695 1962132480 4 73 25 :=
 scan_sound 1994570695 1962132480 4 73 [(4747458417813491,0),(3,0),(7,0),(395,0),(3,0),(4772653864328099,0),(5,0),(3,0),(21611149960590131,0),(7,0),(3,0),(5,0),(13582790284900691,0),(3,0),(21724721663399939,0),(25184362225599539,0),(3,0),(46004140247072963,0),(8756501981076131,0),(3,0),(39613302846459539,0),(5,0),(3,0),(7,0),(11,0)] (by decide)
private lemma b_1_1_2_1_14HH3:barrierHH3 1994570695 1962132480 4:=blockHH3 (n:=25) z_1_1_2_1_14_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_1_15_73:safe 1994570695 1962132480 5 73 1 :=
 scan_sound 1994570695 1962132480 5 73 [(362056849483744859,0)] (by decide)
private lemma b_1_1_2_1_15HH3:barrierHH3 1994570695 1962132480 5:=blockHH3 (n:=1) z_1_1_2_1_15_73 (by decide)
private lemma b_1_1_2_1_16HH3:barrierHH3 1994570695 1962132480 6:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_1_1HH3:certifiedHH3 1994570695 1962132480 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_1_2_1_11HH3
 · exact b_1_1_2_1_12HH3
 · exact b_1_1_2_1_13HH3
 · exact b_1_1_2_1_14HH3
 · exact b_1_1_2_1_15HH3
 · exact b_1_1_2_1_16HH3
private lemma row_1_1_2_1HH3:certifiedHH3 28092545 27251840 [71]:=branchHH3 (takeCaseHH3 row_1_1_2_1_1HH3 (takeCaseHH3 (fun _ => quickHH3 9154307093 (by decide)) (takeCaseHH3 (fun _ => quickHH3 618630553283 (by decide)) (takeCaseHH3 (fun _ => quickHH3 134134486844709 (by decide)) (takeCaseHH3 (fun _ => quickHH3 6089300505586355 (by decide)) (capEndHH3 (by decide)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_11_73:safe 85766539885 84416290560 1 73 27 :=
 scan_sound 85766539885 84416290560 1 73 [(416035476785,0),(3,0),(7,0),(395,0),(3,0),(1133590432771,0),(5,0),(3,0),(1239280154017,0),(7,0),(3,0),(5,0),(704372722073,0),(3,0),(626662803205,0),(65,0),(3,0),(1280738453803,0),(1812682368317,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_2_2_11HH3:barrierHH3 85766539885 84416290560 1:=blockHH3 (n:=27) z_1_1_2_2_11_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_12_73:safe 85766539885 84416290560 2 73 27 :=
 scan_sound 85766539885 84416290560 2 73 [(62616452353193,0),(3,0),(7,0),(16985,0),(3,0),(95,0),(5,0),(3,0),(69477339354761,0),(7,0),(3,0),(5,0),(158742958126649,0),(3,0),(94137389317409,0),(162447120700937,0),(3,0),(65,0),(178252101755921,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_2_2_12HH3:barrierHH3 85766539885 84416290560 2:=blockHH3 (n:=27) z_1_1_2_2_12_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_13_73:safe 85766539885 84416290560 3 73 27 :=
 scan_sound 85766539885 84416290560 3 73 [(65,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(11373190790084017,0),(7,0),(3,0),(5,0),(3047202930755801,0),(3,0),(4865958052241677,0),(65,0),(3,0),(20214579851039491,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0)] (by decide)
private lemma b_1_1_2_2_13HH3:barrierHH3 85766539885 84416290560 3:=blockHH3 (n:=27) z_1_1_2_2_13_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_2_2_14_73:safe 85766539885 84416290560 4 73 5 :=
 scan_sound 85766539885 84416290560 4 73 [(394297507713536345,0),(3,0),(7,0),(395,0),(3,0)] (by decide)
private lemma b_1_1_2_2_14HH3:barrierHH3 85766539885 84416290560 4:=blockHH3 (n:=5) z_1_1_2_2_14_73 (by decide)
private lemma b_1_1_2_2_15HH3:barrierHH3 85766539885 84416290560 5:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_2_2_16HH3:barrierHH3 85766539885 84416290560 6:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_2_2_1HH3:certifiedHH3 85766539885 84416290560 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_1_2_2_11HH3
 · exact b_1_1_2_2_12HH3
 · exact b_1_1_2_2_13HH3
 · exact b_1_1_2_2_14HH3
 · exact b_1_1_2_2_15HH3
 · exact b_1_1_2_2_16HH3
private lemma row_1_1_2_2HH3:certifiedHH3 1207979435 1172448480 [71]:=branchHH3 (takeCaseHH3 row_1_1_2_2_1HH3 (takeCaseHH3 (fun _ => quickHH3 714875859391 (by decide)) (takeCaseHH3 (fun _ => quickHH3 53322985422281 (by decide)) (takeCaseHH3 (fun _ => quickHH3 4182522070410223 (by decide)) (capEndHH3 (by decide))))))
private lemma row_1_1_2_3HH3:certifiedHH3 51943115705 50415904000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 248336458091 (by decide)) (takeCaseHH3 (fun _ => quickHH3 16860871794621 (by decide)) (takeCaseHH3 (fun _ => quickHH3 2462982527052251 (by decide)) (capEndHH3 (by decide)))))
private lemma row_1_1_2_4HH3:certifiedHH3 2233553975315 2167884491360 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 10729933332161 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1711589064204951 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_1_2_5HH3:certifiedHH3 96042820938545 93219033747840 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 65 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_1_2HH3:certifiedHH3 653315 619360 [43, 71]:=branchHH3 (takeCaseHH3 row_1_1_2_1HH3 (takeCaseHH3 row_1_1_2_2HH3 (takeCaseHH3 row_1_1_2_3HH3 (takeCaseHH3 row_1_1_2_4HH3 (takeCaseHH3 row_1_1_2_5HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_11_73:safe 45875125985 45132595200 1 73 26 :=
 scan_sound 45875125985 45132595200 1 73 [(350048953981,0),(3,0),(7,0),(460346119627,0),(3,0),(661322415911,0),(5,0),(3,0),(709843876397,0),(7,0),(3,0),(5,0),(117711802309,0),(3,0),(375623344193,0),(65,0),(3,0),(27074867759,0),(435504237337,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_3_1_11HH3:barrierHH3 45875125985 45132595200 1:=blockHH3 (n:=26) z_1_1_3_1_11_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_12_73:safe 45875125985 45132595200 2 73 26 :=
 scan_sound 45875125985 45132595200 2 73 [(39733225806997,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(60516384075253,0),(7,0),(3,0),(5,0),(1947405474277,0),(3,0),(63673477606573,0),(31628401957237,0),(3,0),(65,0),(76357663769053,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_3_1_12HH3:barrierHH3 45875125985 45132595200 2:=blockHH3 (n:=26) z_1_1_3_1_12_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_13_73:safe 45875125985 45132595200 3 73 26 :=
 scan_sound 45875125985 45132595200 3 73 [(65,0),(3,0),(7,0),(3271076470533547,0),(3,0),(65,0),(5,0),(3,0),(5866357776008957,0),(7,0),(3,0),(5,0),(7974299552700421,0),(3,0),(1580199854662313,0),(65,0),(3,0),(285889423995431,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0)] (by decide)
private lemma b_1_1_3_1_13HH3:barrierHH3 45875125985 45132595200 3:=blockHH3 (n:=26) z_1_1_3_1_13_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_1_3_1_14_73:safe 45875125985 45132595200 4 73 11 :=
 scan_sound 45875125985 45132595200 4 73 [(169859356566850693,0),(3,0),(7,0),(307954306430855653,0),(3,0),(116346054661844053,0),(5,0),(3,0),(83459761945118533,0),(7,0),(3,0)] (by decide)
private lemma b_1_1_3_1_14HH3:barrierHH3 45875125985 45132595200 4:=blockHH3 (n:=11) z_1_1_3_1_14_73 (by decide)
private lemma b_1_1_3_1_15HH3:barrierHH3 45875125985 45132595200 5:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_1_3_1_16HH3:barrierHH3 45875125985 45132595200 6:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_1_3_1_1HH3:certifiedHH3 45875125985 45132595200 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_1_3_1_11HH3
 · exact b_1_1_3_1_12HH3
 · exact b_1_1_3_1_13HH3
 · exact b_1_1_3_1_14HH3
 · exact b_1_1_3_1_15HH3
 · exact b_1_1_3_1_16HH3
private lemma row_1_1_3_1HH3:certifiedHH3 646128535 626841600 [71]:=branchHH3 (takeCaseHH3 row_1_1_3_1_1HH3 (takeCaseHH3 (fun _ => quickHH3 24920039603 (by decide)) (takeCaseHH3 (fun _ => quickHH3 24346788677173 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1230249872900003 (by decide)) (capEndHH3 (by decide))))))
private lemma row_1_1_3_2HH3:certifiedHH3 27783527005 26968435200 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 166072464751 (by decide)) (takeCaseHH3 (fun _ => quickHH3 25541978955161 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1836934796747551 (by decide)) (capEndHH3 (by decide)))))
private lemma row_1_1_3_3HH3:certifiedHH3 1194691661215 1159656960000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 908651411917 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1183274493662027 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_1_3_4HH3:certifiedHH3 51371741432245 49865263526400 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 627190658906599 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_1_3HH3:certifiedHH3 15026245 14246400 [43, 71]:=branchHH3 (takeCaseHH3 row_1_1_3_1HH3 (takeCaseHH3 row_1_1_3_2HH3 (takeCaseHH3 row_1_1_3_3HH3 (takeCaseHH3 row_1_1_3_4HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))))
private lemma row_1_1_4_1HH3:certifiedHH3 14860956305 14417406080 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 12254540195 (by decide)) (takeCaseHH3 (fun _ => quickHH3 3504617586885 (by decide)) (takeCaseHH3 (fun _ => quickHH3 312773782812563 (by decide)) (capEndHH3 (by decide)))))
private lemma row_1_1_4_2HH3:certifiedHH3 639021121115 620276129760 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 5892718479209 (by decide)) (takeCaseHH3 (fun _ => quickHH3 454340035593775 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_1_4_3HH3:certifiedHH3 27477908207945 26672201248000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 291122345934779 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_1_4HH3:certifiedHH3 345603635 327668320 [43, 71]:=branchHH3 (takeCaseHH3 row_1_1_4_1HH3 (takeCaseHH3 row_1_1_4_2HH3 (takeCaseHH3 row_1_1_4_3HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))))
private lemma row_1_1_5_1HH3:certifiedHH3 341801995015 331600389120 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 65 (by decide)) (takeCaseHH3 (fun _ => quickHH3 65 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_1_5_2HH3:certifiedHH3 14697485785645 14266353104640 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 65 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_1_5_3HH3:certifiedHH3 631991888782735 613460719872000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 65 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_1_5HH3:certifiedHH3 7948883605 7536372480 [43, 71]:=branchHH3 (takeCaseHH3 row_1_1_5_1HH3 (takeCaseHH3 row_1_1_5_2HH3 (takeCaseHH3 row_1_1_5_3HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))
private lemma row_1_1_6_1HH3:certifiedHH3 7861445885345 7626808999040 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 13000423278707 (by decide)) (takeCaseHH3 (fun _ => quickHH3 3279302778729205 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_1_6_2HH3:certifiedHH3 338042173069835 328126123526880 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 3627290208730073 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_1_6HH3:certifiedHH3 182824322915 173336568160 [43, 71]:=branchHH3 (takeCaseHH3 row_1_1_6_1HH3 (takeCaseHH3 row_1_1_6_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_1_1_7_1HH3:certifiedHH3 180813255362935 175416607027200 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 243892459347973 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_1_7HH3:certifiedHH3 4204959427045 3986741068800 [43, 71]:=branchHH3 (takeCaseHH3 row_1_1_7_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_1_1_8HH3:certifiedHH3 96714066822035 91695044583520 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_1_1_9HH3:certifiedHH3 2224423536906805 2108986025422080 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_1_1_10HH3:certifiedHH3 51161741348856515 48506678584708960 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_1_1HH3:certifiedHH3 1235 1120 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_1_1_1HH3 (takeCaseHH3 row_1_1_2HH3 (takeCaseHH3 row_1_1_3HH3 (takeCaseHH3 row_1_1_4HH3 (takeCaseHH3 row_1_1_5HH3 (takeCaseHH3 row_1_1_6HH3 (takeCaseHH3 row_1_1_7HH3 (takeCaseHH3 row_1_1_8HH3 (takeCaseHH3 row_1_1_9HH3 (takeCaseHH3 row_1_1_10HH3 (capEndHH3 (by decide))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_11_73:safe 1647688835 1622218752 1 73 28 :=
 scan_sound 1647688835 1622218752 1 73 [(75619324447,0),(3,0),(7,0),(19566768889,0),(3,0),(70691150573,0),(5,0),(3,0),(10369019567,0),(7,0),(3,0),(5,0),(156717651511,0),(3,0),(103482729611,0),(13,0),(3,0),(93222648389,0),(7930668499,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0)] (by decide)
private lemma b_1_2_1_1_11HH3:barrierHH3 1647688835 1622218752 1:=blockHH3 (n:=28) z_1_2_1_1_11_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_12_73:safe 1647688835 1622218752 2 73 28 :=
 scan_sound 1647688835 1622218752 2 73 [(2039587075879,0),(3,0),(7,0),(43,0),(3,0),(19,0),(5,0),(3,0),(10988752924231,0),(7,0),(3,0),(5,0),(13304294405527,0),(3,0),(12804410173999,0),(1271896243399,0),(3,0),(13,0),(10059317294911,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0)] (by decide)
private lemma b_1_2_1_1_12HH3:barrierHH3 1647688835 1622218752 2:=blockHH3 (n:=28) z_1_2_1_1_12_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_13_73:safe 1647688835 1622218752 3 73 28 :=
 scan_sound 1647688835 1622218752 3 73 [(65,0),(3,0),(7,0),(84077386973593,0),(3,0),(65,0),(5,0),(3,0),(68591034279839,0),(7,0),(3,0),(5,0),(182572162830583,0),(3,0),(1282281224774915,0),(65,0),(3,0),(279575777971181,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0)] (by decide)
private lemma b_1_2_1_1_13HH3:barrierHH3 1647688835 1622218752 3:=blockHH3 (n:=28) z_1_2_1_1_13_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_14_73:safe 1647688835 1622218752 4 73 28 :=
 scan_sound 1647688835 1622218752 4 73 [(34504698165707383,0),(3,0),(7,0),(4932900721747351,0),(3,0),(57007281426404455,0),(5,0),(3,0),(51844473260032183,0),(7,0),(3,0),(5,0),(128490345702897751,0),(3,0),(25159189531614535,0),(113537434227846583,0),(3,0),(173839803130706695,0),(43084311994424167,0),(3,0),(237920409206145175,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0)] (by decide)
private lemma b_1_2_1_1_14HH3:barrierHH3 1647688835 1622218752 4:=blockHH3 (n:=28) z_1_2_1_1_14_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_1_15_73:safe 1647688835 1622218752 5 73 2 :=
 scan_sound 1647688835 1622218752 5 73 [(1018413843713825983,0),(3,0)] (by decide)
private lemma b_1_2_1_1_15HH3:barrierHH3 1647688835 1622218752 5:=blockHH3 (n:=2) z_1_2_1_1_15_73 (by decide)
private lemma b_1_2_1_1_16HH3:barrierHH3 1647688835 1622218752 6:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_1_1HH3:certifiedHH3 1647688835 1622218752 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_2_1_1_11HH3
 · exact b_1_2_1_1_12HH3
 · exact b_1_2_1_1_13HH3
 · exact b_1_2_1_1_14HH3
 · exact b_1_2_1_1_15HH3
 · exact b_1_2_1_1_16HH3
private lemma row_1_2_1_1HH3:certifiedHH3 23206885 22530816 [71]:=branchHH3 (takeCaseHH3 row_1_2_1_1_1HH3 (takeCaseHH3 (fun _ => quickHH3 18730767089 (by decide)) (takeCaseHH3 (fun _ => quickHH3 254356201735 (by decide)) (takeCaseHH3 (fun _ => quickHH3 82683729218369 (by decide)) (takeCaseHH3 (fun _ => quickHH3 4792985440728631 (by decide)) (capEndHH3 (by decide)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_11_73:safe 70850619905 69792274944 1 73 31 :=
 scan_sound 70850619905 69792274944 1 73 [(4943746842589,0),(3,0),(7,0),(719979365227,0),(3,0),(5155350644039,0),(5,0),(3,0),(831991792013,0),(7,0),(3,0),(5,0),(5468956161061,0),(3,0),(1338468340001,0),(13,0),(3,0),(2864070514511,0),(1317067663609,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(709093005527,0),(7,0)] (by decide)
private lemma b_1_2_1_2_11:barrierHH3 70850619905 69792274944 1:=blockHH3 (n:=31) z_1_2_1_2_11_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_12_73:safe 70850619905 69792274944 2 73 31 :=
 scan_sound 70850619905 69792274944 2 73 [(127985489829109,0),(3,0),(7,0),(43,0),(3,0),(19,0),(5,0),(3,0),(289215204481621,0),(7,0),(3,0),(5,0),(313029405111877,0),(3,0),(683943686994445,0),(719753778085333,0),(3,0),(13,0),(772927592501053,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(455841136732189,0),(7,0)] (by decide)
private lemma b_1_2_1_2_12:barrierHH3 70850619905 69792274944 2:=blockHH3 (n:=31) z_1_2_1_2_12_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_13_73:safe 70850619905 69792274944 3 73 31 :=
 scan_sound 70850619905 69792274944 3 73 [(65,0),(3,0),(7,0),(5890641678737227,0),(3,0),(65,0),(5,0),(3,0),(6237138737094749,0),(7,0),(3,0),(5,0),(11816460392431717,0),(3,0),(48324999491326601,0),(65,0),(3,0),(9388641709080647,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(83798567155367135,0),(7,0)] (by decide)
private lemma b_1_2_1_2_13:barrierHH3 70850619905 69792274944 3:=blockHH3 (n:=31) z_1_2_1_2_13_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_1_2_14_73:safe 70850619905 69792274944 4 73 7 :=
 scan_sound 70850619905 69792274944 4 73 [(1919780149320305893,0),(3,0),(7,0),(534911121581830213,0),(3,0),(1355445512920805557,0),(5,0)] (by decide)
private lemma b_1_2_1_2_14:barrierHH3 70850619905 69792274944 4:=blockHH3 (n:=7) z_1_2_1_2_14_73 (by decide)
private lemma b_1_2_1_2_15:barrierHH3 70850619905 69792274944 5:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_1_2_16:barrierHH3 70850619905 69792274944 6:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_1_2_1:certifiedHH3 70850619905 69792274944 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_2_1_2_11
 · exact b_1_2_1_2_12
 · exact b_1_2_1_2_13
 · exact b_1_2_1_2_14
 · exact b_1_2_1_2_15
 · exact b_1_2_1_2_16
private lemma row_1_2_1_2HH3:certifiedHH3 997896055 969337152 [71]:=branchHH3 (takeCaseHH3 row_1_2_1_2_1 (takeCaseHH3 (fun _ => quickHH3 2509690231187 (by decide)) (takeCaseHH3 (fun _ => quickHH3 301841869531285 (by decide)) (takeCaseHH3 (fun _ => quickHH3 405790812781955 (by decide)) (capEndHH3 (by decide))))))
private lemma row_1_2_1_3HH3:certifiedHH3 42909530365 41682009600 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 281768497807 (by decide)) (takeCaseHH3 (fun _ => quickHH3 30239746091897 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1827528740760127 (by decide)) (capEndHH3 (by decide)))))
private lemma row_1_2_1_4HH3:certifiedHH3 1845109805695 1792326924864 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 117955493981485 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1665344635918571 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_2_1_5HH3:certifiedHH3 79339721644885 77070058281216 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 13 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_2_1HH3:certifiedHH3 539695 512064 [43, 71]:=branchHH3 (takeCaseHH3 row_1_2_1_1HH3 (takeCaseHH3 row_1_2_1_2HH3 (takeCaseHH3 row_1_2_1_3HH3 (takeCaseHH3 row_1_2_1_4HH3 (takeCaseHH3 row_1_2_1_5HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_11_73:safe 37896843205 37378623744 1 73 37 :=
 scan_sound 37896843205 37378623744 1 73 [(230327890745,0),(3,0),(7,0),(395,0),(3,0),(1207747279771,0),(5,0),(3,0),(541707640105,0),(7,0),(3,0),(5,0),(1367914119905,0),(3,0),(295264327597,0),(13,0),(3,0),(2814864537091,0),(792093359525,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(583742133739,0),(7,0),(3,0),(23,0),(871762974947,0),(3,0),(11,0),(5,0)] (by decide)
private lemma b_1_2_2_1_11HH3:barrierHH3 37896843205 37378623744 1:=blockHH3 (n:=37) z_1_2_2_1_11_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_12_73:safe 37896843205 37378623744 2 73 37 :=
 scan_sound 37896843205 37378623744 2 73 [(0,0),(3,0),(7,0),(3397,0),(3,0),(19,0),(5,0),(3,0),(90057910954577,0),(7,0),(3,0),(5,0),(273041442512513,0),(3,0),(216805602661289,0),(281485294062545,0),(3,0),(13,0),(16400708270105,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(172317628842617,0),(7,0),(3,0),(200084854998257,0),(13,0),(3,0),(11,0),(5,0)] (by decide)
private lemma b_1_2_2_1_12HH3:barrierHH3 37896843205 37378623744 2:=blockHH3 (n:=37) z_1_2_2_1_12_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_13_73:safe 37896843205 37378623744 3 73 37 :=
 scan_sound 37896843205 37378623744 3 73 [(0,0),(3,0),(7,0),(395,0),(3,0),(65,0),(5,0),(3,0),(3919949333976505,0),(7,0),(3,0),(5,0),(2687147237275169,0),(3,0),(6563450309872117,0),(65,0),(3,0),(1118382406533787,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(4215234781480531,0),(7,0),(3,0),(115,0),(17553542827373627,0),(3,0),(11,0),(5,0)] (by decide)
private lemma b_1_2_2_1_13HH3:barrierHH3 37896843205 37378623744 3:=blockHH3 (n:=37) z_1_2_2_1_13_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_2_2_1_14_73:safe 37896843205 37378623744 4 73 13 :=
 scan_sound 37896843205 37378623744 4 73 [(0,0),(3,0),(7,0),(79,0),(3,0),(416958024806398001,0),(5,0),(3,0),(1729826467339245665,0),(7,0),(3,0),(5,0),(3033439992377781185,0)] (by decide)
private lemma b_1_2_2_1_14HH3:barrierHH3 37896843205 37378623744 4:=blockHH3 (n:=13) z_1_2_2_1_14_73 (by decide)
private lemma b_1_2_2_1_15HH3:barrierHH3 37896843205 37378623744 5:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_2_2_1_16HH3:barrierHH3 37896843205 37378623744 6:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_2_2_1_1HH3:certifiedHH3 37896843205 37378623744 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_2_2_1_11HH3
 · exact b_1_2_2_1_12HH3
 · exact b_1_2_2_1_13HH3
 · exact b_1_2_2_1_14HH3
 · exact b_1_2_2_1_15HH3
 · exact b_1_2_2_1_16HH3
private lemma row_1_2_2_1HH3:certifiedHH3 533758355 519147552 [71]:=branchHH3 (takeCaseHH3 row_1_2_2_1_1HH3 (takeCaseHH3 (fun _ => quickHH3 1365267291895 (by decide)) (takeCaseHH3 (fun _ => quickHH3 139472805397649 (by decide)) (takeCaseHH3 (fun _ => quickHH3 114269372805031 (by decide)) (capEndHH3 (by decide))))))
private lemma row_1_2_2_2HH3:certifiedHH3 22951609265 22335143544 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1019978356547 (by decide)) (takeCaseHH3 (fun _ => quickHH3 111902424765757 (by decide)) (takeCaseHH3 (fun _ => quickHH3 5584119702097331 (by decide)) (capEndHH3 (by decide)))))
private lemma row_1_2_2_3HH3:certifiedHH3 986919198395 960422971200 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 4917317203529 (by decide)) (takeCaseHH3 (fun _ => quickHH3 185401131845359 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_2_2_4HH3:certifiedHH3 42437525530985 41298199560408 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 2374740548923739 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_2_2HH3:certifiedHH3 12412985 11798808 [43, 71]:=branchHH3 (takeCaseHH3 row_1_2_2_1HH3 (takeCaseHH3 row_1_2_2_2HH3 (takeCaseHH3 row_1_2_2_3HH3 (takeCaseHH3 row_1_2_2_4HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))))
private lemma row_1_2_3_1HH3:certifiedHH3 12276442165 11941332480 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 124824602215 (by decide)) (takeCaseHH3 (fun _ => quickHH3 10098877912289 (by decide)) (takeCaseHH3 (fun _ => quickHH3 196023617386903 (by decide)) (capEndHH3 (by decide)))))
private lemma row_1_2_3_2HH3:certifiedHH3 527887013095 513748690560 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1261665767605 (by decide)) (takeCaseHH3 (fun _ => quickHH3 340335032823203 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_2_3_3HH3:certifiedHH3 22699141563085 22091465088000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 100110350416543 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_2_3HH3:certifiedHH3 285498655 271393920 [43, 71]:=branchHH3 (takeCaseHH3 row_1_2_3_1HH3 (takeCaseHH3 row_1_2_3_2HH3 (takeCaseHH3 row_1_2_3_3HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))))
private lemma row_1_2_4_1HH3:certifiedHH3 282358169795 274651585824 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 568842537521 (by decide)) (takeCaseHH3 (fun _ => quickHH3 45190131900871 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_2_4_2HH3:certifiedHH3 12141401301185 11816260271928 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 148157855522963 (by decide)) (takeCaseHH3 (fun _ => quickHH3 8461696954054861 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_2_4_3HH3:certifiedHH3 522080255950955 508105433774400 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 6076706304347321 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_2_4HH3:certifiedHH3 6566469065 6242081496 [43, 71]:=branchHH3 (takeCaseHH3 row_1_2_4_1HH3 (takeCaseHH3 row_1_2_4_2HH3 (takeCaseHH3 row_1_2_4_3HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))
private lemma row_1_2_5_1HH3:certifiedHH3 6494237905285 6316987412736 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 13 (by decide)) (takeCaseHH3 (fun _ => quickHH3 13 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_2_5_2HH3:certifiedHH3 279252229927255 271774026643392 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 13 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_2_5HH3:certifiedHH3 151028788495 143567895744 [43, 71]:=branchHH3 (takeCaseHH3 row_1_2_5_1HH3 (takeCaseHH3 row_1_2_5_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_1_2_6_1HH3:certifiedHH3 149367471821555 145290711431712 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 7228972391094305 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_2_6HH3:certifiedHH3 3473662135385 3302061623448 [43, 71]:=branchHH3 (takeCaseHH3 row_1_2_6_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_1_2_7HH3:certifiedHH3 79894229113855 75947417360640 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_1_2_8HH3:certifiedHH3 1837567269618665 1746790599316056 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_1_2_9HH3:certifiedHH3 42264047201229295 40176183784290624 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_1_2HH3:certifiedHH3 23465 21336 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_1_2_1HH3 (takeCaseHH3 row_1_2_2HH3 (takeCaseHH3 row_1_2_3HH3 (takeCaseHH3 row_1_2_4HH3 (takeCaseHH3 row_1_2_5HH3 (takeCaseHH3 row_1_2_6HH3 (takeCaseHH3 row_1_2_7HH3 (takeCaseHH3 row_1_2_8HH3 (takeCaseHH3 row_1_2_9HH3 (capEndHH3 (by decide)))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_11_73:safe 31306087865 30826414080 1 73 29 :=
 scan_sound 31306087865 30826414080 1 73 [(438039449413,0),(3,0),(7,0),(461584882243,0),(3,0),(306823387391,0),(5,0),(3,0),(449899659893,0),(7,0),(3,0),(5,0),(427159006669,0),(3,0),(193907538089,0),(65,0),(3,0),(220717348679,0),(440880159553,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(262272290515,0),(3,0)] (by decide)
private lemma b_1_3_1_1_11HH3:barrierHH3 31306087865 30826414080 1:=blockHH3 (n:=29) z_1_3_1_1_11_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_12_73:safe 31306087865 30826414080 2 73 29 :=
 scan_sound 31306087865 30826414080 2 73 [(16836715892509,0),(3,0),(7,0),(215,0),(3,0),(95,0),(5,0),(3,0),(27591024193405,0),(7,0),(3,0),(5,0),(23383283258605,0),(3,0),(3209026746613,0),(40876822071037,0),(3,0),(65,0),(37396654737829,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(68093875832749,0),(3,0)] (by decide)
private lemma b_1_3_1_1_12HH3:barrierHH3 31306087865 30826414080 2:=blockHH3 (n:=29) z_1_3_1_1_12_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_13_73:safe 31306087865 30826414080 3 73 29 :=
 scan_sound 31306087865 30826414080 3 73 [(65,0),(3,0),(7,0),(2217679627298083,0),(3,0),(65,0),(5,0),(3,0),(2872973108995013,0),(7,0),(3,0),(5,0),(554311090753549,0),(3,0),(3426173621822801,0),(65,0),(3,0),(2069023661736959,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(11774094910595539,0),(3,0)] (by decide)
private lemma b_1_3_1_1_13HH3:barrierHH3 31306087865 30826414080 3:=blockHH3 (n:=29) z_1_3_1_1_13_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_1_3_1_1_14_73:safe 31306087865 30826414080 4 73 15 :=
 scan_sound 31306087865 30826414080 4 73 [(134719928533227661,0),(3,0),(7,0),(104761941431280877,0),(3,0),(29169701491868893,0),(5,0),(3,0),(256057142934483277,0),(7,0),(3,0),(5,0),(154799139538411309,0),(3,0),(468366282021020797,0)] (by decide)
private lemma b_1_3_1_1_14HH3:barrierHH3 31306087865 30826414080 4:=blockHH3 (n:=15) z_1_3_1_1_14_73 (by decide)
private lemma b_1_3_1_1_15HH3:barrierHH3 31306087865 30826414080 5:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma b_1_3_1_1_16HH3:barrierHH3 31306087865 30826414080 6:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_1_3_1_1_1HH3:certifiedHH3 31306087865 30826414080 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_1_3_1_1_11HH3
 · exact b_1_3_1_1_12HH3
 · exact b_1_3_1_1_13HH3
 · exact b_1_3_1_1_14HH3
 · exact b_1_3_1_1_15HH3
 · exact b_1_3_1_1_16HH3
private lemma row_1_3_1_1HH3:certifiedHH3 440930815 428144640 [71]:=branchHH3 (takeCaseHH3 row_1_3_1_1_1HH3 (takeCaseHH3 (fun _ => quickHH3 252328526699 (by decide)) (takeCaseHH3 (fun _ => quickHH3 5448126996925 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1328235014790107 (by decide)) (capEndHH3 (by decide))))))
private lemma row_1_3_1_2HH3:certifiedHH3 18960025045 18419950080 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 172212677767 (by decide)) (takeCaseHH3 (fun _ => quickHH3 8555405055425 (by decide)) (takeCaseHH3 (fun _ => quickHH3 439577026111927 (by decide)) (capEndHH3 (by decide)))))
private lemma row_1_3_1_3HH3:certifiedHH3 815281076935 792067584000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1548838427413 (by decide)) (takeCaseHH3 (fun _ => quickHH3 478917031793603 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_3_1_4HH3:certifiedHH3 35057086308205 34058915842560 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 156701252104639 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_3_1HH3:certifiedHH3 10254205 9730560 [43, 71]:=branchHH3 (takeCaseHH3 row_1_3_1_1HH3 (takeCaseHH3 row_1_3_1_2HH3 (takeCaseHH3 row_1_3_1_3HH3 (takeCaseHH3 row_1_3_1_4HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))))
private lemma row_1_3_2_1HH3:certifiedHH3 10141408745 9865166080 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 57626331611 (by decide)) (takeCaseHH3 (fun _ => quickHH3 5760540223181 (by decide)) (takeCaseHH3 (fun _ => quickHH3 601445679816011 (by decide)) (capEndHH3 (by decide)))))
private lemma row_1_3_2_2HH3:certifiedHH3 436080576035 424426349760 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 4881406298897 (by decide)) (takeCaseHH3 (fun _ => quickHH3 106837683860455 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_3_2_3HH3:certifiedHH3 18751464769505 18250557248000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 77800164740531 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_3_2_4HH3:certifiedHH3 806312985088715 784774185872320 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 8875754783320217 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_3_2HH3:certifiedHH3 235846715 224208320 [43, 71]:=branchHH3 (takeCaseHH3 row_1_3_2_1HH3 (takeCaseHH3 row_1_3_2_2HH3 (takeCaseHH3 row_1_3_2_3HH3 (takeCaseHH3 row_1_3_2_4HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))))
private lemma row_1_3_3_1HH3:certifiedHH3 233252401135 226916659200 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1561886454493 (by decide)) (takeCaseHH3 (fun _ => quickHH3 43995250944443 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_3_3_2HH3:certifiedHH3 10029853248805 9762573542400 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 83403296730391 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1925941693774001 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_3_3_3HH3:certifiedHH3 431283689698615 419795819520000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 3547974592332997 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_3_3HH3:certifiedHH3 5424474445 5157196800 [43, 71]:=branchHH3 (takeCaseHH3 row_1_3_3_1HH3 (takeCaseHH3 row_1_3_3_2HH3 (takeCaseHH3 row_1_3_3_3HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))
private lemma row_1_3_4_1HH3:certifiedHH3 5364805226105 5219101000960 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 55287151958315 (by decide)) (takeCaseHH3 (fun _ => quickHH3 365527694629885 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_3_4_2HH3:certifiedHH3 230686624722515 224539958973120 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 2194486603613441 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_3_4HH3:certifiedHH3 124762912235 118615931840 [43, 71]:=branchHH3 (takeCaseHH3 row_1_3_4_1HH3 (takeCaseHH3 row_1_3_4_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_1_3_5_1HH3:certifiedHH3 123390520200415 120039340861440 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 65 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_3_5HH3:certifiedHH3 2869546981405 2728166837760 [43, 71]:=branchHH3 (takeCaseHH3 row_1_3_5_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_1_3_6HH3:certifiedHH3 65999580572315 62747837673920 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_1_3_7HH3:certifiedHH3 1517990353163245 1443200266905600 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_1_3_8HH3:certifiedHH3 34913778122754635 33193606139234240 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_1_3HH3:certifiedHH3 445835 405440 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_1_3_1HH3 (takeCaseHH3 row_1_3_2HH3 (takeCaseHH3 row_1_3_3HH3 (takeCaseHH3 row_1_3_4HH3 (takeCaseHH3 row_1_3_5HH3 (takeCaseHH3 row_1_3_6HH3 (takeCaseHH3 row_1_3_7HH3 (takeCaseHH3 row_1_3_8HH3 (capEndHH3 (by decide))))))))))
private lemma row_1_4_1_1HH3:certifiedHH3 8377685485 8134807296 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 242776033855 (by decide)) (takeCaseHH3 (fun _ => quickHH3 28777378534217 (by decide)) (takeCaseHH3 (fun _ => quickHH3 2048512508014831 (by decide)) (capEndHH3 (by decide)))))
private lemma row_1_4_1_2HH3:certifiedHH3 360240475855 349981595712 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 14274338727997 (by decide)) (takeCaseHH3 (fun _ => quickHH3 849044437536923 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_4_1_3HH3:certifiedHH3 15490340461765 15049393497600 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 155156503141687 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_4_1_4HH3:certifiedHH3 666084639855895 647124105278784 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 3276471276337957 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_4_1HH3:certifiedHH3 194829895 184881984 [43, 71]:=branchHH3 (takeCaseHH3 row_1_4_1_1HH3 (takeCaseHH3 row_1_4_1_2HH3 (takeCaseHH3 row_1_4_1_3HH3 (takeCaseHH3 row_1_4_1_4HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))))
private lemma row_1_4_2_1HH3:certifiedHH3 192686766155 187439518112 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 9953765806361 (by decide)) (takeCaseHH3 (fun _ => quickHH3 752567299470783 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_4_2_2HH3:certifiedHH3 8285530944665 8064159267864 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 169205236418315 (by decide)) (takeCaseHH3 (fun _ => quickHH3 33741576172298917 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_4_2_3HH3:certifiedHH3 356277830620595 346763108507200 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 3415629858562529 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_4_2HH3:certifiedHH3 4481087585 4259989048 [43, 71]:=branchHH3 (takeCaseHH3 row_1_4_2_1HH3 (takeCaseHH3 row_1_4_2_2HH3 (takeCaseHH3 row_1_4_2_3HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))
private lemma row_1_4_3_1HH3:certifiedHH3 4431795621565 4311447866880 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 4671714402127 (by decide)) (takeCaseHH3 (fun _ => quickHH3 3446005687552697 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_4_3_2HH3:certifiedHH3 190567211727295 185490245727360 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 2475594344872813 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_4_3HH3:certifiedHH3 103065014455 97987451520 [43, 71]:=branchHH3 (takeCaseHH3 row_1_4_3_1HH3 (takeCaseHH3 row_1_4_3_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_1_4_4_1HH3:certifiedHH3 101931299295995 99163639888544 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 2395302952011401 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_4_4HH3:certifiedHH3 2370495332465 2253719088376 [43, 71]:=branchHH3 (takeCaseHH3 row_1_4_4_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_1_4_5HH3:certifiedHH3 54521392646695 51835546736064 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_1_4_6HH3:certifiedHH3 1253992030873985 1192217582632888 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_1_4_7HH3:certifiedHH3 28841816710101655 27421004408259840 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_1_4HH3:certifiedHH3 8470865 7703416 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_1_4_1HH3 (takeCaseHH3 row_1_4_2HH3 (takeCaseHH3 row_1_4_3HH3 (takeCaseHH3 row_1_4_4HH3 (takeCaseHH3 row_1_4_5HH3 (takeCaseHH3 row_1_4_6HH3 (takeCaseHH3 row_1_4_7HH3 (capEndHH3 (by decide)))))))))
private lemma row_1_5_1_1HH3:certifiedHH3 159176024215 154561397760 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 744211448485 (by decide)) (takeCaseHH3 (fun _ => quickHH3 36928886705075 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1532283224604469 (by decide)) (capEndHH3 (by decide)))))
private lemma row_1_5_1_2HH3:certifiedHH3 6844569041245 6649652862720 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 39042066890863 (by decide)) (takeCaseHH3 (fun _ => quickHH3 5260013211514265 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_5_1_3HH3:certifiedHH3 294316468773535 285938585856000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 3047349572233933 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_5_1HH3:certifiedHH3 3701768005 3512759040 [43, 71]:=branchHH3 (takeCaseHH3 row_1_5_1_1HH3 (takeCaseHH3 row_1_5_1_2HH3 (takeCaseHH3 row_1_5_1_3HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))
private lemma row_1_5_2_1HH3:certifiedHH3 3661048556945 3561352206720 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 45336318721187 (by decide)) (takeCaseHH3 (fun _ => quickHH3 2801346106933189 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_5_2_2HH3:certifiedHH3 157425087948635 153219084711840 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 788900733978473 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_5_2HH3:certifiedHH3 85140664115 80939822880 [43, 71]:=branchHH3 (takeCaseHH3 row_1_5_2_1HH3 (takeCaseHH3 row_1_5_2_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_1_5_3_1HH3:certifiedHH3 84204116809735 81917540812800 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1096152943412053 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_5_3HH3:certifiedHH3 1958235274645 1861762291200 [43, 71]:=branchHH3 (takeCaseHH3 row_1_5_3_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_1_5_4HH3:certifiedHH3 45039411316835 42820679062560 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_1_5_5HH3:certifiedHH3 1035906460287205 984875764803840 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_1_5_6HH3:certifiedHH3 23825848586605715 22652142736853280 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_1_5HH3:certifiedHH3 160946435 146364960 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_1_5_1HH3 (takeCaseHH3 row_1_5_2HH3 (takeCaseHH3 row_1_5_3HH3 (takeCaseHH3 row_1_5_4HH3 (takeCaseHH3 row_1_5_5HH3 (takeCaseHH3 row_1_5_6HH3 (capEndHH3 (by decide))))))))
private lemma row_1_6_1_1HH3:certifiedHH3 3024344460085 2936666616576 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 186525133918567 (by decide)) (takeCaseHH3 (fun _ => quickHH3 13000479005534177 (by decide)) (capEndHH3 (by decide))))
private lemma row_1_6_1_2HH3:certifiedHH3 130046811783655 126343406935872 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 3987165506003893 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_6_1HH3:certifiedHH3 70333592095 66742423104 [43, 71]:=branchHH3 (takeCaseHH3 row_1_6_1_1HH3 (takeCaseHH3 row_1_6_1_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_1_6_2_1HH3:certifiedHH3 69559922581955 67665693290272 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 242149349656625 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_6_2HH3:certifiedHH3 1617672618185 1537856665688 [43, 71]:=branchHH3 (takeCaseHH3 row_1_6_2_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_1_6_3HH3:certifiedHH3 37206470218255 35373484245120 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_1_6_4HH3:certifiedHH3 855748815019865 813592918572056 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_1_6_5HH3:certifiedHH3 19682222745456895 18712639908091584 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_1_6HH3:certifiedHH3 3057982265 2780934296 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_1_6_1HH3 (takeCaseHH3 row_1_6_2HH3 (takeCaseHH3 row_1_6_3HH3 (takeCaseHH3 row_1_6_4HH3 (takeCaseHH3 row_1_6_5HH3 (capEndHH3 (by decide)))))))
private lemma row_1_7_1_1HH3:certifiedHH3 57462544741615 55796665774080 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 599660672824285 (by decide)) (capEndHH3 (by decide)))
private lemma row_1_7_1HH3:certifiedHH3 1336338249805 1268106040320 [43, 71]:=branchHH3 (takeCaseHH3 row_1_7_1_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_1_7_2HH3:certifiedHH3 30735779745515 29219276679040 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_1_7_3HH3:certifiedHH3 706922934146845 672096201369600 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_1_7_4HH3:certifiedHH3 16259227485377435 15458265469252480 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_1_7HH3:certifiedHH3 58101663035 52837751680 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_1_7_1HH3 (takeCaseHH3 row_1_7_2HH3 (takeCaseHH3 row_1_7_3HH3 (takeCaseHH3 row_1_7_4HH3 (capEndHH3 (by decide))))))
private lemma row_1_8_1HH3:certifiedHH3 25390426746295 24094014767424 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_1_8_2HH3:certifiedHH3 583979815164785 555166256932728 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_1_8_3HH3:certifiedHH3 13431535748790055 12769827826734720 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_1_8HH3:certifiedHH3 1103931597665 1003917281976 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_1_8_1HH3 (takeCaseHH3 row_1_8_2HH3 (takeCaseHH3 row_1_8_3HH3 (capEndHH3 (by decide)))))
private lemma row_1_9_1HH3:certifiedHH3 482418108179605 457786280582400 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_1_9_2HH3:certifiedHH3 11095616488130915 10548158881752800 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_1_9HH3:certifiedHH3 20974700355635 19074428357600 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_1_9_1HH3 (takeCaseHH3 row_1_9_2HH3 (capEndHH3 (by decide))))
private lemma row_1_10_1HH3:certifiedHH3 9165944055412495 8697939331066944 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_1_10HH3:certifiedHH3 398519306757065 362414138794456 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_1_10_1HH3 (capEndHH3 (by decide)))
private lemma row_1_11HH3:certifiedHH3 7571866828384235 6885868637094720 [23, 43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_1HH3:certifiedHH3 65 56 [19, 23, 43, 71]:=branchHH3 (takeCaseHH3 row_1_1HH3 (takeCaseHH3 row_1_2HH3 (takeCaseHH3 row_1_3HH3 (takeCaseHH3 row_1_4HH3 (takeCaseHH3 row_1_5HH3 (takeCaseHH3 row_1_6HH3 (takeCaseHH3 row_1_7HH3 (takeCaseHH3 row_1_8HH3 (takeCaseHH3 row_1_9HH3 (takeCaseHH3 row_1_10HH3 (takeCaseHH3 row_1_11HH3 (capEndHH3 (by decide)))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_11_73:safe 1127366045 1113108480 1 73 43 :=
 scan_sound 1127366045 1113108480 1 73 [(0,0),(3,0),(7,0),(8157937831,0),(3,0),(15146168627,1),(5,0),(3,0),(14245144241,0),(7,0),(3,0),(5,0),(18486649897,0),(3,0),(20196731477,1),(65,0),(3,0),(463849691,0),(19780535821,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1204160503,0),(3,0),(14103242243,0),(7,0),(3,0),(115,0),(14694542011,0),(3,0),(11,0),(5,0),(3,0),(14246209061,0),(95,0),(3,0),(5,0),(32745159901,0)] (by decide)
private lemma b_2_1_1_1_11HH3:barrierHH3 1127366045 1113108480 1:=blockHH3 (n:=43) z_2_1_1_1_11_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_12_73:safe 1127366045 1113108480 2 73 43 :=
 scan_sound 1127366045 1113108480 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(95,0),(5,0),(3,0),(1303957777945,0),(7,0),(3,0),(5,0),(1251951069385,0),(3,0),(113128680241,0),(359687327641,0),(3,0),(65,0),(2563288373281,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(1811440151689,0),(3,0),(2514667297921,0),(7,0),(3,0),(1627219060921,0),(65,0),(3,0),(11,0),(5,0),(3,0),(2656136797009,0),(1342576468729,0),(3,0),(5,0),(3740987570497,0)] (by decide)
private lemma b_2_1_1_1_12HH3:barrierHH3 1127366045 1113108480 2:=blockHH3 (n:=43) z_2_1_1_1_12_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_13_73:safe 1127366045 1113108480 3 73 43 :=
 scan_sound 1127366045 1113108480 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(65,0),(5,0),(3,0),(43283639174081,0),(7,0),(3,0),(5,0),(161961173225833,0),(3,0),(48713758074077,0),(65,0),(3,0),(139773847887923,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(284769721990903,0),(3,0),(475562795968427,0),(7,0),(3,0),(115,0),(375826901460691,0),(3,0),(11,0),(5,0),(3,0),(41432902522061,0),(1235,0),(3,0),(5,0),(105092596137973,0)] (by decide)
private lemma b_2_1_1_1_13HH3:barrierHH3 1127366045 1113108480 3:=blockHH3 (n:=43) z_2_1_1_1_13_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_14_73:safe 1127366045 1113108480 4 73 43 :=
 scan_sound 1127366045 1113108480 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(2627128758963193,0),(5,0),(3,0),(10671396801536425,0),(7,0),(3,0),(5,0),(8204934198754825,0),(3,0),(9888774150000409,0),(14941438538142889,0),(3,0),(24773798619357529,0),(2877260628309241,0),(3,0),(27991875300842953,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(36671190593127817,0),(3,0),(30829685247452089,0),(7,0),(3,0),(27798012963155689,0),(58709100267111385,0),(3,0),(11,0),(5,0),(3,0),(81423270226926937,0),(58972997015997289,0),(3,0),(5,0),(110094111616254265,0)] (by decide)
private lemma b_2_1_1_1_14HH3:barrierHH3 1127366045 1113108480 4:=blockHH3 (n:=43) z_2_1_1_1_14_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_1_15_73:safe 1127366045 1113108480 5 73 5 :=
 scan_sound 1127366045 1113108480 5 73 [(0,0),(3,0),(7,0),(0,0),(3,0)] (by decide)
private lemma b_2_1_1_1_15HH3:barrierHH3 1127366045 1113108480 5:=blockHH3 (n:=5) z_2_1_1_1_15_73 (by decide)
private lemma b_2_1_1_1_16HH3:barrierHH3 1127366045 1113108480 6:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_1_1HH3:certifiedHH3 1127366045 1113108480 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_2_1_1_1_11HH3
 · exact b_2_1_1_1_12HH3
 · exact b_2_1_1_1_13HH3
 · exact b_2_1_1_1_14HH3
 · exact b_2_1_1_1_15HH3
 · exact b_2_1_1_1_16HH3
private lemma row_2_1_1_1HH3:certifiedHH3 15878395 15459840 [71]:=branchHH3 (takeCaseHH3 row_2_1_1_1_1HH3 (takeCaseHH3 (fun _ => quickHH3 4588911023 (by decide)) (takeCaseHH3 (fun _ => quickHH3 308055739225 (by decide)) (takeCaseHH3 (fun _ => quickHH3 30638842815839 (by decide)) (takeCaseHH3 (fun _ => quickHH3 2409982247195689 (by decide)) (capEndHH3 (by decide)))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_11_73:safe 48476739935 47888962560 1 73 46 :=
 scan_sound 48476739935 47888962560 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(243712108313,0),(5,0),(3,0),(586933568147,0),(7,0),(3,0),(5,0),(746275907323,0),(3,0),(747065907071,0),(65,0),(3,0),(973173527057,0),(368523568807,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(92307285349,0),(3,0),(707146689929,0),(7,0),(3,0),(115,0),(346177243057,0),(3,0),(11,0),(5,0),(3,0),(175098751727,0),(95,0),(3,0),(5,0),(1084302492439,0),(3,0),(7,0),(815815205161,0)] (by decide)
private lemma b_2_1_1_2_11HH3:barrierHH3 48476739935 47888962560 1:=blockHH3 (n:=46) z_2_1_1_2_11_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_12_73:safe 48476739935 47888962560 2 73 46 :=
 scan_sound 48476739935 47888962560 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(95,0),(5,0),(3,0),(46752786772171,0),(7,0),(3,0),(5,0),(48154071642331,0),(3,0),(60407895991315,0),(100213922722123,0),(3,0),(65,0),(80541192920803,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(105059004983323,0),(3,0),(151694089096195,0),(7,0),(3,0),(29219065858219,0),(65,0),(3,0),(11,0),(5,0),(3,0),(1355693574259,0),(189567779678059,0),(3,0),(5,0),(160142472761923,0),(3,0),(7,0),(95,0)] (by decide)
private lemma b_2_1_1_2_12HH3:barrierHH3 48476739935 47888962560 2:=blockHH3 (n:=46) z_2_1_1_2_12_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_13_73:safe 48476739935 47888962560 3 73 46 :=
 scan_sound 48476739935 47888962560 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(65,0),(5,0),(3,0),(6020049636407747,0),(7,0),(3,0),(5,0),(863910039873211,0),(3,0),(5292358901170967,0),(65,0),(3,0),(8867804311745561,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(13776440412899941,0),(3,0),(9500713662551681,0),(7,0),(3,0),(115,0),(23195078981187577,0),(3,0),(11,0),(5,0),(3,0),(5724454613674727,0),(1235,0),(3,0),(5,0),(37205628163567711,0),(3,0),(7,0),(14025657056988769,0)] (by decide)
private lemma b_2_1_1_2_13HH3:barrierHH3 48476739935 47888962560 3:=blockHH3 (n:=46) z_2_1_1_2_13_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_1_2_14_73:safe 48476739935 47888962560 4 73 10 :=
 scan_sound 48476739935 47888962560 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(36535199795337835,0),(5,0),(3,0),(46002530716362619,0),(7,0)] (by decide)
private lemma b_2_1_1_2_14HH3:barrierHH3 48476739935 47888962560 4:=blockHH3 (n:=10) z_2_1_1_2_14_73 (by decide)
private lemma b_2_1_1_2_15HH3:barrierHH3 48476739935 47888962560 5:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_1_2_16HH3:barrierHH3 48476739935 47888962560 6:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_1_2_1HH3:certifiedHH3 48476739935 47888962560 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_2_1_1_2_11HH3
 · exact b_2_1_1_2_12HH3
 · exact b_2_1_1_2_13HH3
 · exact b_2_1_1_2_14HH3
 · exact b_2_1_1_2_15HH3
 · exact b_2_1_1_2_16HH3
private lemma row_2_1_1_2HH3:certifiedHH3 682770985 665124480 [71]:=branchHH3 (takeCaseHH3 row_2_1_1_2_1HH3 (takeCaseHH3 (fun _ => quickHH3 390307318157 (by decide)) (takeCaseHH3 (fun _ => quickHH3 13413781023883 (by decide)) (takeCaseHH3 (fun _ => quickHH3 875415119336093 (by decide)) (capEndHH3 (by decide))))))
private lemma row_2_1_1_3HH3:certifiedHH3 29359152355 28600704000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 174001905361 (by decide)) (takeCaseHH3 (fun _ => quickHH3 15709232279591 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1763135538988321 (by decide)) (capEndHH3 (by decide)))))
private lemma row_2_1_1_4HH3:certifiedHH3 1262443551265 1229830623360 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 2804554186483 (by decide)) (takeCaseHH3 (fun _ => quickHH3 126469553156213 (by decide)) (capEndHH3 (by decide))))
private lemma row_2_1_1_5HH3:certifiedHH3 54285072704395 52882717155840 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 65 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_1_1HH3:certifiedHH3 369265 351360 [43, 71]:=branchHH3 (takeCaseHH3 row_2_1_1_1HH3 (takeCaseHH3 row_2_1_1_2HH3 (takeCaseHH3 row_2_1_1_3HH3 (takeCaseHH3 row_2_1_1_4HH3 (takeCaseHH3 row_2_1_1_5HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_73:safe 25929419035 25647874560 1 73 48 :=
 scan_sound 25929419035 25647874560 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(120954955199,0),(3,0),(481024721011,0),(65,0),(3,0),(66313036765,0),(358470320507,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(418090730273,0),(3,0),(140622872821,0),(7,0),(3,0),(115,0),(621721160957,0),(3,0),(11,0),(5,0),(3,0),(296319087907,0),(95,0),(3,0),(5,0),(181373013803,0),(3,0),(7,0),(317066012693,0),(3,0),(608645627017,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_11_169:safe 25929419035 25647874560 1 169 8 :=
 scan_sound 25929419035 25647874560 1 169 [(13,0),(3,0),(270155201467,0),(5,0),(3,0),(410000676517,0),(65,0),(3,0)] (by decide)
private lemma b_2_1_2_1_11HH3:barrierHH3 25929419035 25647874560 1:=blockHH3 (n:=56) (join z_2_1_2_1_11_73 z_2_1_2_1_11_169) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_73:safe 25929419035 25647874560 2 73 48 :=
 scan_sound 25929419035 25647874560 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(32970822913055,0),(3,0),(16164498017783,0),(16092422853071,0),(3,0),(65,0),(2911475331719,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(71196581475935,0),(3,0),(33048810133799,0),(7,0),(3,0),(81462094902191,0),(65,0),(3,0),(11,0),(5,0),(3,0),(98207597128919,0),(92979625866095,0),(3,0),(5,0),(72536415708263,0),(3,0),(7,0),(95,0),(3,0),(36601410768719,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_12_169:safe 25929419035 25647874560 2 169 8 :=
 scan_sound 25929419035 25647874560 2 169 [(13,0),(3,0),(96197399087879,0),(5,0),(3,0),(65406176015687,0),(1103756450327,0),(3,0)] (by decide)
private lemma b_2_1_2_1_12HH3:barrierHH3 25929419035 25647874560 2:=blockHH3 (n:=56) (join z_2_1_2_1_12_73 z_2_1_2_1_12_169) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_73:safe 25929419035 25647874560 3 73 48 :=
 scan_sound 25929419035 25647874560 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(4062778729644671,0),(3,0),(2800935727451947,0),(65,0),(3,0),(6112416987346501,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(6050069077173281,0),(3,0),(2973528031436173,0),(7,0),(3,0),(115,0),(594548694321317,0),(3,0),(11,0),(5,0),(3,0),(13959406465490107,0),(1235,0),(3,0),(5,0),(14447460900893651,0),(3,0),(7,0),(15915530258039789,0),(3,0),(6280959891691801,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_13_169:safe 25929419035 25647874560 3 169 8 :=
 scan_sound 25929419035 25647874560 3 169 [(13,0),(3,0),(22224185668992259,0),(5,0),(3,0),(2449800835705117,0),(65,0),(3,0)] (by decide)
private lemma b_2_1_2_1_13HH3:barrierHH3 25929419035 25647874560 3:=blockHH3 (n:=56) (join z_2_1_2_1_13_73 z_2_1_2_1_13_169) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_1_2_1_14_73:safe 25929419035 25647874560 4 73 17 :=
 scan_sound 25929419035 25647874560 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(39426816599167199,0),(3,0),(402557821557328463,0),(119321122186549055,0),(3,0)] (by decide)
private lemma b_2_1_2_1_14HH3:barrierHH3 25929419035 25647874560 4:=blockHH3 (n:=17) z_2_1_2_1_14_73 (by decide)
private lemma b_2_1_2_1_15HH3:barrierHH3 25929419035 25647874560 5:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_1_2_1_16HH3:barrierHH3 25929419035 25647874560 6:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_1_2_1_1HH3:certifiedHH3 25929419035 25647874560 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_2_1_2_1_11HH3
 · exact b_2_1_2_1_12HH3
 · exact b_2_1_2_1_13HH3
 · exact b_2_1_2_1_14HH3
 · exact b_2_1_2_1_15HH3
 · exact b_2_1_2_1_16HH3
private lemma row_2_1_2_1HH3:certifiedHH3 365203085 356220480 [71]:=branchHH3 (takeCaseHH3 row_2_1_2_1_1HH3 (takeCaseHH3 (fun _ => quickHH3 24743923945 (by decide)) (takeCaseHH3 (fun _ => quickHH3 25508657888783 (by decide)) (takeCaseHH3 (fun _ => quickHH3 963586222980793 (by decide)) (capEndHH3 (by decide))))))
private lemma row_2_1_2_2HH3:certifiedHH3 15703732655 15325576560 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 69482666525 (by decide)) (takeCaseHH3 (fun _ => quickHH3 10575410602315 (by decide)) (takeCaseHH3 (fun _ => quickHH3 714103625660333 (by decide)) (capEndHH3 (by decide)))))
private lemma row_2_1_2_3HH3:certifiedHH3 675260504165 659007888000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 9468926885207 (by decide)) (takeCaseHH3 (fun _ => quickHH3 89960781202417 (by decide)) (capEndHH3 (by decide))))
private lemma row_2_1_2_4HH3:certifiedHH3 29036201679095 28337347279920 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 155369338523909 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_1_2HH3:certifiedHH3 8493095 8095920 [43, 71]:=branchHH3 (takeCaseHH3 row_2_1_2_1HH3 (takeCaseHH3 row_2_1_2_2HH3 (takeCaseHH3 row_2_1_2_3HH3 (takeCaseHH3 row_2_1_2_4HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))))
private lemma row_2_1_3_1HH3:certifiedHH3 8399670955 8193715200 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 115719070201 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1379027992511 (by decide)) (takeCaseHH3 (fun _ => quickHH3 404726473845961 (by decide)) (capEndHH3 (by decide)))))
private lemma row_2_1_3_2HH3:certifiedHH3 361185851065 352515974400 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 381916375147 (by decide)) (takeCaseHH3 (fun _ => quickHH3 187888449437117 (by decide)) (capEndHH3 (by decide))))
private lemma row_2_1_3_3HH3:certifiedHH3 15530991595795 15158373120000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 152838771388609 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_1_3_4HH3:certifiedHH3 667832638619185 651810230380800 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 580872206153923 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_1_3HH3:certifiedHH3 195341185 186220800 [43, 71]:=branchHH3 (takeCaseHH3 row_2_1_3_1HH3 (takeCaseHH3 row_2_1_3_2HH3 (takeCaseHH3 row_2_1_3_3HH3 (takeCaseHH3 row_2_1_3_4HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))))
private lemma row_2_1_4_1HH3:certifiedHH3 193192431965 188456093760 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1450795036271 (by decide)) (takeCaseHH3 (fun _ => quickHH3 120483692313241 (by decide)) (capEndHH3 (by decide))))
private lemma row_2_1_4_2HH3:certifiedHH3 8307274574495 8107895124720 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 109354689003341 (by decide)) (takeCaseHH3 (fun _ => quickHH3 5649499950767323 (by decide)) (capEndHH3 (by decide))))
private lemma row_2_1_4_3HH3:certifiedHH3 357212806703285 348643773456000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 256640435812583 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_1_4HH3:certifiedHH3 4492847255 4283093040 [43, 71]:=branchHH3 (takeCaseHH3 row_2_1_4_1HH3 (takeCaseHH3 row_2_1_4_2HH3 (takeCaseHH3 row_2_1_4_3HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))
private lemma row_2_1_5_1HH3:certifiedHH3 4443425935195 4334490800640 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 845 (by decide)) (takeCaseHH3 (fun _ => quickHH3 845 (by decide)) (capEndHH3 (by decide))))
private lemma row_2_1_5_2HH3:certifiedHH3 191067315213385 186481615582080 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 845 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_1_5HH3:certifiedHH3 103335486865 98511154560 [43, 71]:=branchHH3 (takeCaseHH3 row_2_1_5_1HH3 (takeCaseHH3 row_2_1_5_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_2_1_6_1HH3:certifiedHH3 102198796509485 99693289058880 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 749868865177727 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_1_6HH3:certifiedHH3 2376716197895 2265756569520 [43, 71]:=branchHH3 (takeCaseHH3 row_2_1_6_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_2_1_7HH3:certifiedHH3 54664472551585 52112401113600 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_2_1_8HH3:certifiedHH3 1257282868686455 1198585225627440 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_2_1_9HH3:certifiedHH3 28917505979788465 27567460189445760 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_2_1HH3:certifiedHH3 16055 14640 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_2_1_1HH3 (takeCaseHH3 row_2_1_2HH3 (takeCaseHH3 row_2_1_3HH3 (takeCaseHH3 row_2_1_4HH3 (takeCaseHH3 row_2_1_5HH3 (takeCaseHH3 row_2_1_6HH3 (takeCaseHH3 row_2_1_7HH3 (takeCaseHH3 row_2_1_8HH3 (takeCaseHH3 row_2_1_9HH3 (capEndHH3 (by decide)))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_73:safe 21419954855 21204716544 1 73 48 :=
 scan_sound 21419954855 21204716544 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(1511703513335,0),(13,0),(3,0),(532769848601,0),(31200462175,0),(3,0),(19,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(1956075499601,0),(7,0),(3,0),(23,0),(200816566201,0),(3,0),(11,0),(5,0),(3,0),(362099963879,0),(19,0),(3,0),(5,0),(3303935489359,0),(3,0),(7,0),(536021643505,0),(3,0),(895979494997,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_11_169:safe 21419954855 21204716544 1 169 15 :=
 scan_sound 21419954855 21204716544 1 169 [(13,0),(3,0),(2643894980255,0),(5,0),(3,0),(15682225217,0),(13,0),(3,0),(5,0),(11,0),(3,0),(1380236292173,0),(3984331277107,0),(3,0),(3922160188631,0)] (by decide)
private lemma b_2_2_1_1_11:barrierHH3 21419954855 21204716544 1:=blockHH3 (n:=63) (join z_2_2_1_1_11_73 z_2_2_1_1_11_169) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_73:safe 21419954855 21204716544 2 73 48 :=
 scan_sound 21419954855 21204716544 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(21463853067307,0),(74674024061731,0),(3,0),(13,0),(149870359308667,0),(3,0),(13,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(127,0),(3,0),(274633007265691,0),(7,0),(3,0),(189938585433475,0),(13,0),(3,0),(11,0),(5,0),(3,0),(110720794089355,0),(131985106874947,0),(3,0),(5,0),(431829840020443,0),(3,0),(7,0),(19,0),(3,0),(563116547945635,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_12_169:safe 21419954855 21204716544 2 169 15 :=
 scan_sound 21419954855 21204716544 2 169 [(13,0),(3,0),(484624932831739,0),(5,0),(3,0),(648257058651451,0),(467194940497867,0),(3,0),(5,0),(11,0),(3,0),(169,0),(312169013914867,0),(3,0),(19,0)] (by decide)
private lemma b_2_2_1_1_12:barrierHH3 21419954855 21204716544 2:=blockHH3 (n:=63) (join z_2_2_1_1_12_73 z_2_2_1_1_12_169) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_73:safe 21419954855 21204716544 3 73 48 :=
 scan_sound 21419954855 21204716544 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(20105254346954063,0),(65,0),(3,0),(4981484229763937,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(635,0),(3,0),(21664494771715337,0),(7,0),(3,0),(115,0),(34043219752513,0),(3,0),(11,0),(5,0),(3,0),(4606646470357919,0),(247,0),(3,0),(5,0),(3918640909770967,0),(3,0),(7,0),(3479136602489833,0),(3,0),(18522860582492069,0)] (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_13_169:safe 21419954855 21204716544 3 169 15 :=
 scan_sound 21419954855 21204716544 3 169 [(13,0),(3,0),(4387212044008007,0),(5,0),(3,0),(20705927161162073,0),(13,0),(3,0),(5,0),(11,0),(3,0),(33495491121959885,0),(28424464338159283,0),(3,0),(7387705538254319,0)] (by decide)
private lemma b_2_2_1_1_13:barrierHH3 21419954855 21204716544 3:=blockHH3 (n:=63) (join z_2_2_1_1_13_73 z_2_2_1_1_13_169) (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_2_2_1_1_14_73:safe 21419954855 21204716544 4 73 19 :=
 scan_sound 21419954855 21204716544 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(0,0),(5,0),(3,0),(0,0),(7,0),(3,0),(5,0),(0,0),(3,0),(76316902494215587,0),(815108637438042067,0),(3,0),(1302426599932977763,0),(2503616243332893763,0)] (by decide)
private lemma b_2_2_1_1_14:barrierHH3 21419954855 21204716544 4:=blockHH3 (n:=19) z_2_2_1_1_14_73 (by decide)
private lemma b_2_2_1_1_15:barrierHH3 21419954855 21204716544 5:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma b_2_2_1_1_16:barrierHH3 21419954855 21204716544 6:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_2_2_1_1_1:certifiedHH3 21419954855 21204716544 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_2_2_1_1_11
 · exact b_2_2_1_1_12
 · exact b_2_2_1_1_13
 · exact b_2_2_1_1_14
 · exact b_2_2_1_1_15
 · exact b_2_2_1_1_16
private lemma row_2_2_1_1HH3:certifiedHH3 301689505 294509952 [71]:=branchHH3 (takeCaseHH3 row_2_2_1_1_1 (takeCaseHH3 (fun _ => quickHH3 713529124853 (by decide)) (takeCaseHH3 (fun _ => quickHH3 3974356913251 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1187593502668421 (by decide)) (capEndHH3 (by decide))))))
private lemma row_2_2_1_2HH3:certifiedHH3 12972648715 12670621344 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 333826331353 (by decide)) (takeCaseHH3 (fun _ => quickHH3 57815928566687 (by decide)) (takeCaseHH3 (fun _ => quickHH3 2935033612508329 (by decide)) (capEndHH3 (by decide)))))
private lemma row_2_2_1_3HH3:certifiedHH3 557823894745 544843411200 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 4210029398539 (by decide)) (takeCaseHH3 (fun _ => quickHH3 442149844346909 (by decide)) (capEndHH3 (by decide))))
private lemma row_2_2_1_4HH3:certifiedHH3 23986427474035 23428273375008 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 367854018914209 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_2_1HH3:certifiedHH3 7016035 6693408 [43, 71]:=branchHH3 (takeCaseHH3 row_2_2_1_1HH3 (takeCaseHH3 row_2_2_1_2HH3 (takeCaseHH3 row_2_2_1_3HH3 (takeCaseHH3 row_2_2_1_4HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))))
private lemma row_2_2_2_1HH3:certifiedHH3 6938858615 6786000144 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 441886430213 (by decide)) (takeCaseHH3 (fun _ => quickHH3 26080234587523 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1904678486446229 (by decide)) (capEndHH3 (by decide)))))
private lemma row_2_2_2_2HH3:certifiedHH3 298370920445 291952233468 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 19499726229071 (by decide)) (takeCaseHH3 (fun _ => quickHH3 461641412976601 (by decide)) (capEndHH3 (by decide))))
private lemma row_2_2_2_3HH3:certifiedHH3 12829949579135 12554100266400 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 40804674388013 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_2_2_4HH3:certifiedHH3 551687831902805 539826465682476 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 26666163927358631 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_2_2HH3:certifiedHH3 161368805 154227276 [43, 71]:=branchHH3 (takeCaseHH3 row_2_2_2_1HH3 (takeCaseHH3 row_2_2_2_2HH3 (takeCaseHH3 row_2_2_2_3HH3 (takeCaseHH3 row_2_2_2_4HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))))
private lemma row_2_2_3_1HH3:certifiedHH3 159593748145 156090274560 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 289265274691 (by decide)) (takeCaseHH3 (fun _ => quickHH3 66596582195237 (by decide)) (takeCaseHH3 (fun _ => quickHH3 4678766087373619 (by decide)) (capEndHH3 (by decide)))))
private lemma row_2_2_3_2HH3:certifiedHH3 6862531170235 6715429312320 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 24973779016009 (by decide)) (takeCaseHH3 (fun _ => quickHH3 2101637950244783 (by decide)) (capEndHH3 (by decide))))
private lemma row_2_2_3_3HH3:certifiedHH3 295088840320105 288767007936000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1173547520786011 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_2_3HH3:certifiedHH3 3711482515 3547506240 [43, 71]:=branchHH3 (takeCaseHH3 row_2_2_3_1HH3 (takeCaseHH3 row_2_2_3_2HH3 (takeCaseHH3 row_2_2_3_3HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))
private lemma row_2_2_4_1HH3:certifiedHH3 3670656207335 3590088586128 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 164544966280373 (by decide)) (takeCaseHH3 (fun _ => quickHH3 6685444414011523 (by decide)) (capEndHH3 (by decide))))
private lemma row_2_2_4_2HH3:certifiedHH3 157838216915405 154455402125916 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 10949877695559071 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_2_4HH3:certifiedHH3 85364097845 81592922412 [43, 71]:=branchHH3 (takeCaseHH3 row_2_2_4_1HH3 (takeCaseHH3 row_2_2_4_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_2_2_5_1HH3:certifiedHH3 84425092768705 82572049752192 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 169 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_2_5HH3:certifiedHH3 1963374250435 1876637494368 [43, 71]:=branchHH3 (takeCaseHH3 row_2_2_5_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_2_2_6HH3:certifiedHH3 45157607760005 43162662649356 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_2_2_7HH3:certifiedHH3 1038624978480115 992741241214080 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_2_2_8HH3:certifiedHH3 23888374505042645 22833048548202732 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_2_2HH3:certifiedHH3 305045 278892 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_2_2_1HH3 (takeCaseHH3 row_2_2_2HH3 (takeCaseHH3 row_2_2_3HH3 (takeCaseHH3 row_2_2_4HH3 (takeCaseHH3 row_2_2_5HH3 (takeCaseHH3 row_2_2_6HH3 (takeCaseHH3 row_2_2_7HH3 (takeCaseHH3 row_2_2_8HH3 (capEndHH3 (by decide))))))))))
private lemma row_2_3_1_1HH3:certifiedHH3 5732100595 5596462080 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 66275245345 (by decide)) (takeCaseHH3 (fun _ => quickHH3 5564336996183 (by decide)) (takeCaseHH3 (fun _ => quickHH3 330743693413489 (by decide)) (capEndHH3 (by decide)))))
private lemma row_2_3_1_2HH3:certifiedHH3 246480325585 240775061760 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 2211010315747 (by decide)) (takeCaseHH3 (fun _ => quickHH3 175462563947141 (by decide)) (capEndHH3 (by decide))))
private lemma row_2_3_1_3HH3:certifiedHH3 10598654000155 10353454848000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 61409505148201 (by decide)) (takeCaseHH3 (fun _ => quickHH3 5764472830850831 (by decide)) (capEndHH3 (by decide))))
private lemma row_2_3_1_4HH3:certifiedHH3 455742122006665 445198685656320 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 820485351479803 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_3_1HH3:certifiedHH3 133304665 127192320 [43, 71]:=branchHH3 (takeCaseHH3 row_2_3_1_1HH3 (takeCaseHH3 row_2_3_1_2HH3 (takeCaseHH3 row_2_3_1_3HH3 (takeCaseHH3 row_2_3_1_4HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))))
private lemma row_2_3_2_1HH3:certifiedHH3 131838313685 128951813760 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1823872963463 (by decide)) (takeCaseHH3 (fun _ => quickHH3 106479224678209 (by decide)) (takeCaseHH3 (fun _ => quickHH3 7098655552775351 (by decide)) (capEndHH3 (by decide)))))
private lemma row_2_3_2_2HH3:certifiedHH3 5669047488455 5547858714720 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 53265545608469 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1596439407473923 (by decide)) (capEndHH3 (by decide))))
private lemma row_2_3_2_3HH3:certifiedHH3 243769042003565 238560855456000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1305584748573887 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_3_2HH3:certifiedHH3 3066007295 2930723040 [43, 71]:=branchHH3 (takeCaseHH3 row_2_3_2_1HH3 (takeCaseHH3 row_2_3_2_2HH3 (takeCaseHH3 row_2_3_2_3HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))
private lemma row_2_3_3_1HH3:certifiedHH3 3032281214755 2966124902400 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 30677590260241 (by decide)) (takeCaseHH3 (fun _ => quickHH3 2285584835233511 (by decide)) (capEndHH3 (by decide))))
private lemma row_2_3_3_2HH3:certifiedHH3 130388092234465 127610782732800 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1834741828748467 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_3_3HH3:certifiedHH3 70518167785 67411929600 [43, 71]:=branchHH3 (takeCaseHH3 row_2_3_3_1HH3 (takeCaseHH3 row_2_3_3_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_2_3_4_1HH3:certifiedHH3 69742467939365 68221105941120 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 704598859413527 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_3_4HH3:certifiedHH3 1621917859055 1550479680480 [43, 71]:=branchHH3 (takeCaseHH3 row_2_3_4_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_2_3_5HH3:certifiedHH3 37304110758265 35661037950720 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_2_3_6HH3:certifiedHH3 857994547440095 820203878166240 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_2_3_7HH3:certifiedHH3 19733874591122185 18864689203123200 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_2_3HH3:certifiedHH3 5795855 5299680 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_2_3_1HH3 (takeCaseHH3 row_2_3_2HH3 (takeCaseHH3 row_2_3_3HH3 (takeCaseHH3 row_2_3_4HH3 (takeCaseHH3 row_2_3_5HH3 (takeCaseHH3 row_2_3_6HH3 (takeCaseHH3 row_2_3_7HH3 (capEndHH3 (by decide)))))))))
private lemma row_2_4_1_1HH3:certifiedHH3 108909911305 106333552512 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 6632005230715 (by decide)) (takeCaseHH3 (fun _ => quickHH3 129507332554157 (by decide)) (takeCaseHH3 (fun _ => quickHH3 25178055344876011 (by decide)) (capEndHH3 (by decide)))))
private lemma row_2_4_1_2HH3:certifiedHH3 4683126186115 4574759429664 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 57448908917233 (by decide)) (takeCaseHH3 (fun _ => quickHH3 18677618893938215 (by decide)) (capEndHH3 (by decide))))
private lemma row_2_4_1_3HH3:certifiedHH3 201374426002945 196717072147200 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 517991644226899 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_4_1HH3:certifiedHH3 2532788635 2416671648 [43, 71]:=branchHH3 (takeCaseHH3 row_2_4_1_1HH3 (takeCaseHH3 row_2_4_1_2HH3 (takeCaseHH3 row_2_4_1_3HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))
private lemma row_2_4_2_1HH3:certifiedHH3 2504927960015 2450102272464 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 30648888894653 (by decide)) (takeCaseHH3 (fun _ => quickHH3 9194078112844171 (by decide)) (capEndHH3 (by decide))))
private lemma row_2_4_2_2HH3:certifiedHH3 107711902280645 105410081858508 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 4511221550458295 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_4_2HH3:certifiedHH3 58254138605 55684142556 [43, 71]:=branchHH3 (takeCaseHH3 row_2_4_2_1HH3 (takeCaseHH3 row_2_4_2_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_2_4_3_1HH3:certifiedHH3 57613343080345 56356782831360 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 799957641325003 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_4_3HH3:certifiedHH3 1339845187915 1280835973440 [43, 71]:=branchHH3 (takeCaseHH3 row_2_4_3_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_2_4_4HH3:certifiedHH3 30816439322045 29459328083772 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_2_4_5HH3:certifiedHH3 708778104407035 677564646621408 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_2_4_6HH3:certifiedHH3 16301896401361805 15583986972987036 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_2_4HH3:certifiedHH3 110121245 100694652 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_2_4_1HH3 (takeCaseHH3 row_2_4_2HH3 (takeCaseHH3 row_2_4_3HH3 (takeCaseHH3 row_2_4_4HH3 (takeCaseHH3 row_2_4_5HH3 (takeCaseHH3 row_2_4_6HH3 (capEndHH3 (by decide))))))))
private lemma row_2_5_1_1HH3:certifiedHH3 2069288314795 2020338270720 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 17043374800633 (by decide)) (takeCaseHH3 (fun _ => quickHH3 763586448241343 (by decide)) (capEndHH3 (by decide))))
private lemma row_2_5_1_2HH3:certifiedHH3 88979397536185 86920462419840 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 45619472722795 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_5_1HH3:certifiedHH3 48122984065 45916778880 [43, 71]:=branchHH3 (takeCaseHH3 row_2_5_1_1HH3 (takeCaseHH3 row_2_5_1_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_2_5_2_1HH3:certifiedHH3 47593631240285 46551960987840 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 527311442280815 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_5_2HH3:certifiedHH3 1106828633495 1057999113360 [43, 71]:=branchHH3 (takeCaseHH3 row_2_5_2_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_2_5_3HH3:certifiedHH3 25457058570385 24335892806400 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_2_5_4HH3:certifiedHH3 585512347118855 559727447746320 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_2_5_5HH3:certifiedHH3 13466783983733665 12873733211364480 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_2_5HH3:certifiedHH3 2092303655 1913199120 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_2_5_1HH3 (takeCaseHH3 row_2_5_2HH3 (takeCaseHH3 row_2_5_3HH3 (takeCaseHH3 row_2_5_4HH3 (takeCaseHH3 row_2_5_5HH3 (capEndHH3 (by decide)))))))
private lemma row_2_6_1_1HH3:certifiedHH3 39316477981105 38386427916672 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1191209166051907 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_6_1HH3:certifiedHH3 914336697235 872418816288 [43, 71]:=branchHH3 (takeCaseHH3 row_2_6_1_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_2_6_2HH3:certifiedHH3 21029744036405 20101983558636 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_2_6_3HH3:certifiedHH3 483684112837315 462381972632640 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_2_6_4HH3:certifiedHH3 11124734595258245 10634821721334732 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_2_6HH3:certifiedHH3 39753769445 36350784012 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_2_6_1HH3 (takeCaseHH3 row_2_6_2HH3 (takeCaseHH3 row_2_6_3HH3 (takeCaseHH3 row_2_6_4HH3 (capEndHH3 (by decide))))))
private lemma row_2_7_1_1HH3:certifiedHH3 747013081640995 729342131189760 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1048260387372817 (by decide)) (capEndHH3 (by decide)))
private lemma row_2_7_1HH3:certifiedHH3 17372397247465 16575957527040 [43, 71]:=branchHH3 (takeCaseHH3 row_2_7_1_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_2_7_2HH3:certifiedHH3 399565136691695 381937688018880 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_2_7_3HH3:certifiedHH3 9189998143908985 8785257489331200 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_2_7HH3:certifiedHH3 755321619455 690664896960 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_2_7_1HH3 (takeCaseHH3 row_2_7_2HH3 (takeCaseHH3 row_2_7_3HH3 (capEndHH3 (by decide)))))
private lemma row_2_8_1HH3:certifiedHH3 330075547701835 314943193031328 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_2_8_2HH3:certifiedHH3 7591737597142205 7256816072763516 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_2_8HH3:certifiedHH3 14351110769645 13122633042972 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_2_8_1HH3 (takeCaseHH3 row_2_8_2HH3 (capEndHH3 (by decide))))
private lemma row_2_9_1HH3:certifiedHH3 6271435406334865 5983920667612800 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_2_9HH3:certifiedHH3 272671104623255 249330027817200 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_2_9_1HH3 (capEndHH3 (by decide)))
private lemma row_2_10HH3:certifiedHH3 5180750987841845 4737270528527532 [23, 43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_2HH3:certifiedHH3 845 732 [19, 23, 43, 71]:=branchHH3 (takeCaseHH3 row_2_1HH3 (takeCaseHH3 row_2_2HH3 (takeCaseHH3 row_2_3HH3 (takeCaseHH3 row_2_4HH3 (takeCaseHH3 row_2_5HH3 (takeCaseHH3 row_2_6HH3 (takeCaseHH3 row_2_7HH3 (takeCaseHH3 row_2_8HH3 (takeCaseHH3 row_2_9HH3 (takeCaseHH3 row_2_10HH3 (capEndHH3 (by decide))))))))))))
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_11_73:safe 14655758585 14476492800 1 73 46 :=
 scan_sound 14655758585 14476492800 1 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(153282242111,0),(5,0),(3,0),(11977012277,0),(7,0),(3,0),(5,0),(280759406989,0),(3,0),(71785265513,0),(65,0),(3,0),(95197612679,0),(84950908417,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(70630859539,0),(3,0),(258370415183,0),(7,0),(3,0),(115,0),(233252068327,0),(3,0),(11,0),(5,0),(3,0),(43879653497,0),(95,0),(3,0),(5,0),(449641106449,0),(3,0),(7,0),(293831368111,0)] (by decide)
private lemma b_3_1_1_1_11HH3:barrierHH3 14655758585 14476492800 1:=blockHH3 (n:=46) z_3_1_1_1_11_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_12_73:safe 14655758585 14476492800 2 73 46 :=
 scan_sound 14655758585 14476492800 2 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(95,0),(5,0),(3,0),(12471063820093,0),(7,0),(3,0),(5,0),(6910091792557,0),(3,0),(9301011712693,0),(20784419696317,0),(3,0),(65,0),(22744491736933,0),(3,0),(65,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(21457249014637,0),(3,0),(49781216161093,0),(7,0),(3,0),(1107119064157,0),(65,0),(3,0),(11,0),(5,0),(3,0),(14008603915093,0),(5140082562973,0),(3,0),(5,0),(59520243997957,0),(3,0),(7,0),(95,0)] (by decide)
private lemma b_3_1_1_1_12HH3:barrierHH3 14655758585 14476492800 2:=blockHH3 (n:=46) z_3_1_1_1_12_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_13_73:safe 14655758585 14476492800 3 73 46 :=
 scan_sound 14655758585 14476492800 3 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(65,0),(5,0),(3,0),(769932346012037,0),(7,0),(3,0),(5,0),(1584419532301261,0),(3,0),(1418544633885713,0),(65,0),(3,0),(383943560139071,0),(65,0),(3,0),(95,0),(5,0),(3,0),(7,0),(11,0),(3,0),(5,0),(2479660625475091,0),(3,0),(5513125095350423,0),(7,0),(3,0),(115,0),(2351175389768287,0),(3,0),(11,0),(5,0),(3,0),(5116302379612097,0),(1235,0),(3,0),(5,0),(10710018110922121,0),(3,0),(7,0),(10240450946319799,0)] (by decide)
private lemma b_3_1_1_1_13HH3:barrierHH3 14655758585 14476492800 3:=blockHH3 (n:=46) z_3_1_1_1_13_73 (by decide)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
private lemma z_3_1_1_1_14_73:safe 14655758585 14476492800 4 73 23 :=
 scan_sound 14655758585 14476492800 4 73 [(0,0),(3,0),(7,0),(0,0),(3,0),(66946914060604573,0),(5,0),(3,0),(154003537704940813,0),(7,0),(3,0),(5,0),(79122968781769453,0),(3,0),(278927534443195453,0),(242309906293232653,0),(3,0),(265948950092273533,0),(61866575809126813,0),(3,0),(306920655960132013,0),(5,0),(3,0)] (by decide)
private lemma b_3_1_1_1_14HH3:barrierHH3 14655758585 14476492800 4:=blockHH3 (n:=23) z_3_1_1_1_14_73 (by decide)
private lemma b_3_1_1_1_15HH3:barrierHH3 14655758585 14476492800 5:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma b_3_1_1_1_16HH3:barrierHH3 14655758585 14476492800 6:=blockHH3 (n:=0) (by intro i hi; omega) (by decide)
private lemma row_3_1_1_1_1HH3:certifiedHH3 14655758585 14476492800 []:=by
 intro _ _
 refine ⟨by decide,?_⟩
 intro a lo hi
 interval_cases a
 · exact b_3_1_1_1_11HH3
 · exact b_3_1_1_1_12HH3
 · exact b_3_1_1_1_13HH3
 · exact b_3_1_1_1_14HH3
 · exact b_3_1_1_1_15HH3
 · exact b_3_1_1_1_16HH3
private lemma row_3_1_1_1HH3:certifiedHH3 206419135 201062400 [71]:=branchHH3 (takeCaseHH3 row_3_1_1_1_1HH3 (takeCaseHH3 (fun _ => quickHH3 65623392683 (by decide)) (takeCaseHH3 (fun _ => quickHH3 11628569024893 (by decide)) (takeCaseHH3 (fun _ => quickHH3 873905151581723 (by decide)) (capEndHH3 (by decide))))))
private lemma row_3_1_1_2HH3:certifiedHH3 8876022805 8650252800 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 71051665351 (by decide)) (takeCaseHH3 (fun _ => quickHH3 7682425214081 (by decide)) (takeCaseHH3 (fun _ => quickHH3 99887772709111 (by decide)) (capEndHH3 (by decide)))))
private lemma row_3_1_1_3HH3:certifiedHH3 381668980615 371965440000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 873613149397 (by decide)) (takeCaseHH3 (fun _ => quickHH3 49879772539907 (by decide)) (capEndHH3 (by decide))))
private lemma row_3_1_1_4HH3:certifiedHH3 16411766166445 15994518489600 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 221179542613759 (by decide)) (capEndHH3 (by decide)))
private lemma row_3_1_1_5HH3:certifiedHH3 705705945157135 687764299622400 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 65 (by decide)) (capEndHH3 (by decide)))
private lemma row_3_1_1HH3:certifiedHH3 4800445 4569600 [43, 71]:=branchHH3 (takeCaseHH3 row_3_1_1_1HH3 (takeCaseHH3 row_3_1_1_2HH3 (takeCaseHH3 row_3_1_1_3HH3 (takeCaseHH3 row_3_1_1_4HH3 (takeCaseHH3 row_3_1_1_5HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))))
private lemma row_3_1_2_1HH3:certifiedHH3 4747640105 4632812800 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 11701904411 (by decide)) (takeCaseHH3 (fun _ => quickHH3 2810572611981 (by decide)) (takeCaseHH3 (fun _ => quickHH3 324519836515211 (by decide)) (capEndHH3 (by decide)))))
private lemma row_3_1_2_2HH3:certifiedHH3 204148524515 199316241600 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 768523746257 (by decide)) (takeCaseHH3 (fun _ => quickHH3 70266711444007 (by decide)) (capEndHH3 (by decide))))
private lemma row_3_1_2_3HH3:certifiedHH3 8778386554145 8570703680000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 93220177623539 (by decide)) (takeCaseHH3 (fun _ => quickHH3 6714491653105909 (by decide)) (capEndHH3 (by decide))))
private lemma row_3_1_2_4HH3:certifiedHH3 377470621828235 368540363531200 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 2942454861767513 (by decide)) (capEndHH3 (by decide)))
private lemma row_3_1_2HH3:certifiedHH3 110410235 105291200 [43, 71]:=branchHH3 (takeCaseHH3 row_3_1_2_1HH3 (takeCaseHH3 row_3_1_2_2HH3 (takeCaseHH3 row_3_1_2_3HH3 (takeCaseHH3 row_3_1_2_4HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))))
private lemma row_3_1_3_1HH3:certifiedHH3 109195722415 106563072000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1266860966557 (by decide)) (takeCaseHH3 (fun _ => quickHH3 72585794255867 (by decide)) (takeCaseHH3 (fun _ => quickHH3 868098135471277 (by decide)) (capEndHH3 (by decide)))))
private lemma row_3_1_3_2HH3:certifiedHH3 4695416063845 4584633984000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 21936756800599 (by decide)) (takeCaseHH3 (fun _ => quickHH3 4657393083814769 (by decide)) (capEndHH3 (by decide))))
private lemma row_3_1_3_3HH3:certifiedHH3 201902890745335 197141683200000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 777252759605893 (by decide)) (capEndHH3 (by decide)))
private lemma row_3_1_3HH3:certifiedHH3 2539435405 2421888000 [43, 71]:=branchHH3 (takeCaseHH3 row_3_1_3_1HH3 (takeCaseHH3 row_3_1_3_2HH3 (takeCaseHH3 row_3_1_3_3HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))
private lemma row_3_1_4_1HH3:certifiedHH3 2511501615545 2450959033600 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 4499941162859 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1225018183896509 (by decide)) (capEndHH3 (by decide))))
private lemma row_3_1_4_2HH3:certifiedHH3 107994569468435 105446942059200 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 52728242948033 (by decide)) (capEndHH3 (by decide)))
private lemma row_3_1_4HH3:certifiedHH3 58407014315 55703614400 [43, 71]:=branchHH3 (takeCaseHH3 row_3_1_4_1HH3 (takeCaseHH3 row_3_1_4_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_3_1_5_1HH3:certifiedHH3 57764537157535 56372066150400 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 845 (by decide)) (capEndHH3 (by decide)))
private lemma row_3_1_5HH3:certifiedHH3 1343361329245 1281183321600 [43, 71]:=branchHH3 (takeCaseHH3 row_3_1_5_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_3_1_6HH3:certifiedHH3 30897310572635 29467216587200 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_3_1_7HH3:certifiedHH3 710638143170605 677745981696000 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_3_1_8HH3:certifiedHH3 16344677292923915 15588157579198400 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_3_1HH3:certifiedHH3 208715 190400 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_3_1_1HH3 (takeCaseHH3 row_3_1_2HH3 (takeCaseHH3 row_3_1_3HH3 (takeCaseHH3 row_3_1_4HH3 (takeCaseHH3 row_3_1_5HH3 (takeCaseHH3 row_3_1_6HH3 (takeCaseHH3 row_3_1_7HH3 (takeCaseHH3 row_3_1_8HH3 (capEndHH3 (by decide))))))))))
private lemma row_3_2_1_1HH3:certifiedHH3 3921963565 3830238720 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 27576536959 (by decide)) (takeCaseHH3 (fun _ => quickHH3 740390522633 (by decide)) (takeCaseHH3 (fun _ => quickHH3 65919298572847 (by decide)) (capEndHH3 (by decide)))))
private lemma row_3_2_1_2HH3:certifiedHH3 168644433295 164787315840 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 617379389437 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1451861019419 (by decide)) (takeCaseHH3 (fun _ => quickHH3 10716813136963597 (by decide)) (capEndHH3 (by decide)))))
private lemma row_3_2_1_3HH3:certifiedHH3 7251710631685 7085941632000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 83787538003063 (by decide)) (takeCaseHH3 (fun _ => quickHH3 6854323605059153 (by decide)) (capEndHH3 (by decide))))
private lemma row_3_2_1_4HH3:certifiedHH3 311823557162455 304695577226880 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 665025527026405 (by decide)) (capEndHH3 (by decide)))
private lemma row_3_2_1HH3:certifiedHH3 91208455 87050880 [43, 71]:=branchHH3 (takeCaseHH3 row_3_2_1_1HH3 (takeCaseHH3 row_3_2_1_2HH3 (takeCaseHH3 row_3_2_1_3HH3 (takeCaseHH3 row_3_2_1_4HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))))
private lemma row_3_2_2_1HH3:certifiedHH3 90205161995 88255083840 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 522377897177 (by decide)) (takeCaseHH3 (fun _ => quickHH3 69839254675039 (by decide)) (takeCaseHH3 (fun _ => quickHH3 779211014234537 (by decide)) (capEndHH3 (by decide)))))
private lemma row_3_2_2_2HH3:certifiedHH3 3878821965785 3796974402480 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 18447198626699 (by decide)) (takeCaseHH3 (fun _ => quickHH3 3396241638169453 (by decide)) (capEndHH3 (by decide))))
private lemma row_3_2_2_3HH3:certifiedHH3 166789344528755 163271905104000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1634025680632481 (by decide)) (capEndHH3 (by decide)))
private lemma row_3_2_2HH3:certifiedHH3 2097794465 2005797360 [43, 71]:=branchHH3 (takeCaseHH3 row_3_2_2_1HH3 (takeCaseHH3 row_3_2_2_2HH3 (takeCaseHH3 row_3_2_2_3HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))
private lemma row_3_2_3_1HH3:certifiedHH3 2074718725885 2030026521600 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 17761979771023 (by decide)) (takeCaseHH3 (fun _ => quickHH3 169571535784313 (by decide)) (capEndHH3 (by decide))))
private lemma row_3_2_3_2HH3:certifiedHH3 89212905213055 87337277395200 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 981706430784301 (by decide)) (capEndHH3 (by decide)))
private lemma row_3_2_3HH3:certifiedHH3 48249272695 46136966400 [43, 71]:=branchHH3 (takeCaseHH3 row_3_2_3_1HH3 (takeCaseHH3 row_3_2_3_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_3_2_4_1HH3:certifiedHH3 47718530695355 46690769590080 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 648714160075337 (by decide)) (capEndHH3 (by decide)))
private lemma row_3_2_4HH3:certifiedHH3 1109733271985 1061153854320 [43, 71]:=branchHH3 (takeCaseHH3 row_3_2_4_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_3_2_5HH3:certifiedHH3 25523865255655 24406542276480 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_3_2_6HH3:certifiedHH3 587048900880065 561350475986160 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_3_2_7HH3:certifiedHH3 13502124720241495 12911060951308800 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_3_2HH3:certifiedHH3 3965585 3627120 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_3_2_1HH3 (takeCaseHH3 row_3_2_2HH3 (takeCaseHH3 row_3_2_3HH3 (takeCaseHH3 row_3_2_4HH3 (takeCaseHH3 row_3_2_5HH3 (takeCaseHH3 row_3_2_6HH3 (takeCaseHH3 row_3_2_7HH3 (capEndHH3 (by decide)))))))))
private lemma row_3_3_1_1HH3:certifiedHH3 74517307735 72784588800 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 949402622053 (by decide)) (takeCaseHH3 (fun _ => quickHH3 45511530894323 (by decide)) (takeCaseHH3 (fun _ => quickHH3 174036655997173 (by decide)) (capEndHH3 (by decide)))))
private lemma row_3_3_1_2HH3:certifiedHH3 3204244232605 3131391513600 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 5346771906991 (by decide)) (takeCaseHH3 (fun _ => quickHH3 859161542376281 (by decide)) (capEndHH3 (by decide))))
private lemma row_3_3_1_3HH3:certifiedHH3 137782502002015 134651489280000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1188166782209677 (by decide)) (capEndHH3 (by decide)))
private lemma row_3_3_1HH3:certifiedHH3 1732960645 1654195200 [43, 71]:=branchHH3 (takeCaseHH3 row_3_3_1_1HH3 (takeCaseHH3 row_3_3_1_2HH3 (takeCaseHH3 row_3_3_1_3HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))
private lemma row_3_3_2_1HH3:certifiedHH3 1713898077905 1677078233600 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 16886796770531 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1608820421416581 (by decide)) (capEndHH3 (by decide))))
private lemma row_3_3_2_2HH3:certifiedHH3 73697617349915 72152479459200 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 258204670081577 (by decide)) (capEndHH3 (by decide)))
private lemma row_3_3_2HH3:certifiedHH3 39858094835 38115414400 [43, 71]:=branchHH3 (takeCaseHH3 row_3_3_2_1HH3 (takeCaseHH3 row_3_3_2_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_3_3_3_1HH3:certifiedHH3 39419655791815 38575832064000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 55539105193237 (by decide)) (capEndHH3 (by decide)))
private lemma row_3_3_3HH3:certifiedHH3 916736181205 876723456000 [43, 71]:=branchHH3 (takeCaseHH3 row_3_3_3_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_3_3_4HH3:certifiedHH3 21084932167715 20164708412800 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_3_3_5HH3:certifiedHH3 484953439857445 463788362419200 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_3_3_6HH3:certifiedHH3 11153929116721235 10667132404566400 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_3_3HH3:certifiedHH3 75346115 68924800 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_3_3_1HH3 (takeCaseHH3 row_3_3_2HH3 (takeCaseHH3 row_3_3_3HH3 (takeCaseHH3 row_3_3_4HH3 (takeCaseHH3 row_3_3_5HH3 (takeCaseHH3 row_3_3_6HH3 (capEndHH3 (by decide))))))))
private lemma row_3_4_1_1HH3:certifiedHH3 1415828846965 1382917240320 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 2618052666535 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1314665271420065 (by decide)) (capEndHH3 (by decide))))
private lemma row_3_4_1_2HH3:certifiedHH3 60880640419495 59496871271040 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 291434822936437 (by decide)) (capEndHH3 (by decide)))
private lemma row_3_4_1HH3:certifiedHH3 32926252255 31429937280 [43, 71]:=branchHH3 (takeCaseHH3 row_3_4_1_1HH3 (takeCaseHH3 row_3_4_1_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_3_4_2_1HH3:certifiedHH3 32564063480195 31864718079040 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 150587249490929 (by decide)) (capEndHH3 (by decide)))
private lemma row_3_4_2HH3:certifiedHH3 757303801865 724198138160 [43, 71]:=branchHH3 (takeCaseHH3 row_3_4_2_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_3_4_3_1HH3:certifiedHH3 748973460044485 732946137369600 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1396018337219383 (by decide)) (capEndHH3 (by decide)))
private lemma row_3_4_3HH3:certifiedHH3 17417987442895 16657866758400 [43, 71]:=branchHH3 (takeCaseHH3 row_3_4_3_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_3_4_4HH3:certifiedHH3 400613711186585 383132245023920 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_3_4_5HH3:certifiedHH3 9214115357291455 8812042945130880 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_3_4HH3:certifiedHH3 1431576185 1309580720 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_3_4_1HH3 (takeCaseHH3 row_3_4_2HH3 (takeCaseHH3 row_3_4_3HH3 (takeCaseHH3 row_3_4_4HH3 (takeCaseHH3 row_3_4_5HH3 (capEndHH3 (by decide)))))))
private lemma row_3_5_1_1HH3:certifiedHH3 26900748092335 26275437619200 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 327838456824733 (by decide)) (capEndHH3 (by decide)))
private lemma row_3_5_1HH3:certifiedHH3 625598792845 597169036800 [43, 71]:=branchHH3 (takeCaseHH3 row_3_5_1_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_3_5_2_1HH3:certifiedHH3 618717206123705 605429875142400 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 2201512666197611 (by decide)) (capEndHH3 (by decide)))
private lemma row_3_5_2HH3:certifiedHH3 14388772235435 13759769889600 [43, 71]:=branchHH3 (takeCaseHH3 row_3_5_2_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_3_5_3HH3:certifiedHH3 330941761415005 316499589504000 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_3_5_4HH3:certifiedHH3 7611660512545115 7279515440635200 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_3_5HH3:certifiedHH3 27199947515 24882043200 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_3_5_1HH3 (takeCaseHH3 row_3_5_2HH3 (takeCaseHH3 row_3_5_3HH3 (takeCaseHH3 row_3_5_4HH3 (capEndHH3 (by decide))))))
private lemma row_3_6_1_1HH3:certifiedHH3 511114213754365 499233324817920 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 4228652502647695 (by decide)) (capEndHH3 (by decide)))
private lemma row_3_6_1HH3:certifiedHH3 11886377064055 11346211927680 [43, 71]:=branchHH3 (takeCaseHH3 row_3_6_1_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_3_6_2HH3:certifiedHH3 273386672473265 261435633166960 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_3_6_3HH3:certifiedHH3 6287893466885095 6013492321670400 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_3_6HH3:certifiedHH3 516799002785 472758830320 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_3_6_1HH3 (takeCaseHH3 row_3_6_2HH3 (takeCaseHH3 row_3_6_3HH3 (capEndHH3 (by decide)))))
private lemma row_3_7_1HH3:certifiedHH3 225841164217045 215578026854400 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_3_7_2HH3:certifiedHH3 5194346776992035 4967277035436800 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_3_7HH3:certifiedHH3 9819181052915 8982417785600 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_3_7_1HH3 (takeCaseHH3 row_3_7_2HH3 (capEndHH3 (by decide))))
private lemma row_3_8_1HH3:certifiedHH3 4290982120123855 4095982510462080 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_3_8HH3:certifiedHH3 186564440005385 170665937935920 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_3_8_1HH3 (capEndHH3 (by decide)))
private lemma row_3_9HH3:certifiedHH3 3544724360102315 3242652820792000 [23, 43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_3HH3:certifiedHH3 10985 9520 [19, 23, 43, 71]:=branchHH3 (takeCaseHH3 row_3_1HH3 (takeCaseHH3 row_3_2HH3 (takeCaseHH3 row_3_3HH3 (takeCaseHH3 row_3_4HH3 (takeCaseHH3 row_3_5HH3 (takeCaseHH3 row_3_6HH3 (takeCaseHH3 row_3_7HH3 (takeCaseHH3 row_3_8HH3 (takeCaseHH3 row_3_9HH3 (capEndHH3 (by decide)))))))))))
private lemma row_4_1_1_1HH3:certifiedHH3 2683448755 2613895680 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 16479156193 (by decide)) (takeCaseHH3 (fun _ => quickHH3 825553094807 (by decide)) (takeCaseHH3 (fun _ => quickHH3 102274361340721 (by decide)) (capEndHH3 (by decide)))))
private lemma row_4_1_1_2HH3:certifiedHH3 115388296465 112456920960 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1569987250723 (by decide)) (takeCaseHH3 (fun _ => quickHH3 67061009271365 (by decide)) (takeCaseHH3 (fun _ => quickHH3 7763754542469139 (by decide)) (capEndHH3 (by decide)))))
private lemma row_4_1_1_3HH3:certifiedHH3 4961696747995 4835707008000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 2082306350569 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1954785561410639 (by decide)) (capEndHH3 (by decide))))
private lemma row_4_1_1_4HH3:certifiedHH3 213352960163785 207935460750720 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 2631879992529979 (by decide)) (capEndHH3 (by decide)))
private lemma row_4_1_1HH3:certifiedHH3 62405785 59406720 [43, 71]:=branchHH3 (takeCaseHH3 row_4_1_1_1HH3 (takeCaseHH3 row_4_1_1_2HH3 (takeCaseHH3 row_4_1_1_3HH3 (takeCaseHH3 row_4_1_1_4HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))))
private lemma row_4_1_2_1HH3:certifiedHH3 61719321365 60228512960 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 657645293255 (by decide)) (takeCaseHH3 (fun _ => quickHH3 9599508108609 (by decide)) (takeCaseHH3 (fun _ => quickHH3 2919241060754423 (by decide)) (capEndHH3 (by decide)))))
private lemma row_4_1_2_2HH3:certifiedHH3 2653930818695 2591194887120 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 30868744136789 (by decide)) (takeCaseHH3 (fun _ => quickHH3 115622507702323 (by decide)) (capEndHH3 (by decide))))
private lemma row_4_1_2_3HH3:certifiedHH3 114119025203885 111422748976000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1577708409199103 (by decide)) (capEndHH3 (by decide)))
private lemma row_4_1_2HH3:certifiedHH3 1435333055 1368829840 [43, 71]:=branchHH3 (takeCaseHH3 row_4_1_2_1HH3 (takeCaseHH3 row_4_1_2_2HH3 (takeCaseHH3 row_4_1_2_3HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))
private lemma row_4_1_3_1HH3:certifiedHH3 1419544391395 1385364710400 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 11560237291729 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1371568517772839 (by decide)) (capEndHH3 (by decide))))
private lemma row_4_1_3_2HH3:certifiedHH3 61040408829985 59602168108800 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 147188966932723 (by decide)) (capEndHH3 (by decide)))
private lemma row_4_1_3HH3:certifiedHH3 33012660265 31485561600 [43, 71]:=branchHH3 (takeCaseHH3 row_4_1_3_1HH3 (takeCaseHH3 row_4_1_3_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_4_1_4_1HH3:certifiedHH3 32649521002085 31863497251520 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 76587167121239 (by decide)) (capEndHH3 (by decide)))
private lemma row_4_1_4HH3:certifiedHH3 759291186095 724170392080 [43, 71]:=branchHH3 (takeCaseHH3 row_4_1_4_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_4_1_5_1HH3:certifiedHH3 750938983047955 732860545697280 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 845 (by decide)) (capEndHH3 (by decide)))
private lemma row_4_1_5HH3:certifiedHH3 17463697280185 16655921493120 [43, 71]:=branchHH3 (takeCaseHH3 row_4_1_5_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_4_1_6HH3:certifiedHH3 401665037444255 383086196817040 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_4_1_7HH3:certifiedHH3 9238295861217865 8810982529267200 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_4_1HH3:certifiedHH3 2713295 2475280 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_4_1_1HH3 (takeCaseHH3 row_4_1_2HH3 (takeCaseHH3 row_4_1_3HH3 (takeCaseHH3 row_4_1_4HH3 (takeCaseHH3 row_4_1_5HH3 (takeCaseHH3 row_4_1_6HH3 (takeCaseHH3 row_4_1_7HH3 (capEndHH3 (by decide)))))))))
private lemma row_4_2_1_1HH3:certifiedHH3 50985526345 49794712704 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 920573397691 (by decide)) (takeCaseHH3 (fun _ => quickHH3 40982091700205 (by decide)) (takeCaseHH3 (fun _ => quickHH3 3653680046008363 (by decide)) (capEndHH3 (by decide)))))
private lemma row_4_2_1_2HH3:certifiedHH3 2192377632835 2142304344288 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 133212685211569 (by decide)) (takeCaseHH3 (fun _ => quickHH3 10652991008594183 (by decide)) (capEndHH3 (by decide))))
private lemma row_4_2_1_3HH3:certifiedHH3 94272238211905 92120218502400 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 126367359941011 (by decide)) (capEndHH3 (by decide)))
private lemma row_4_2_1HH3:certifiedHH3 1185709915 1131698016 [43, 71]:=branchHH3 (takeCaseHH3 row_4_2_1_1HH3 (takeCaseHH3 row_4_2_1_2HH3 (takeCaseHH3 row_4_2_1_3HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))
private lemma row_4_2_2_1HH3:certifiedHH3 1172667105935 1147353171888 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 13192324046717 (by decide)) (takeCaseHH3 (fun _ => quickHH3 898417901834779 (by decide)) (capEndHH3 (by decide))))
private lemma row_4_2_2_2HH3:certifiedHH3 50424685555205 49362262599636 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 2499154681628567 (by decide)) (capEndHH3 (by decide)))
private lemma row_4_2_2HH3:certifiedHH3 27271328045 26076208452 [43, 71]:=branchHH3 (takeCaseHH3 row_4_2_2_1HH3 (takeCaseHH3 row_4_2_2_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_4_2_3_1HH3:certifiedHH3 26971343436505 26391197733120 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 296802325182475 (by decide)) (capEndHH3 (by decide)))
private lemma row_4_2_3HH3:certifiedHH3 627240545035 599799948480 [43, 71]:=branchHH3 (takeCaseHH3 row_4_2_3_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_4_2_4_1HH3:certifiedHH3 620340899039615 606999622641456 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 24273953652164141 (by decide)) (capEndHH3 (by decide)))
private lemma row_4_2_4HH3:certifiedHH3 14426532535805 13795445969124 [43, 71]:=branchHH3 (takeCaseHH3 row_4_2_4_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_4_2_5HH3:certifiedHH3 331810248323515 317295304443936 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_4_2_6HH3:certifiedHH3 7631635711440845 7297792049364612 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_4_2HH3:certifiedHH3 51552605 47154084 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_4_2_1HH3 (takeCaseHH3 row_4_2_2HH3 (takeCaseHH3 row_4_2_3HH3 (takeCaseHH3 row_4_2_4HH3 (takeCaseHH3 row_4_2_5HH3 (takeCaseHH3 row_4_2_6HH3 (capEndHH3 (by decide))))))))
private lemma row_4_3_1_1HH3:certifiedHH3 968725000555 946230236160 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 9379728632761 (by decide)) (takeCaseHH3 (fun _ => quickHH3 778724997851135 (by decide)) (capEndHH3 (by decide))))
private lemma row_4_3_1_2HH3:certifiedHH3 41655175023865 40709405387520 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 399497685679531 (by decide)) (capEndHH3 (by decide)))
private lemma row_4_3_1HH3:certifiedHH3 22528488385 21505232640 [43, 71]:=branchHH3 (takeCaseHH3 row_4_3_1_1HH3 (takeCaseHH3 row_4_3_1_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_4_3_2_1HH3:certifiedHH3 22280675012765 21802721691520 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 67030651003055 (by decide)) (capEndHH3 (by decide)))
private lemma row_4_3_2HH3:certifiedHH3 518155232855 495516402080 [43, 71]:=branchHH3 (takeCaseHH3 row_4_3_2_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_4_3_3_1HH3:certifiedHH3 512455525293595 501502025164800 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 6735474155833129 (by decide)) (capEndHH3 (by decide)))
private lemma row_4_3_3HH3:certifiedHH3 11917570355665 11397773299200 [43, 71]:=branchHH3 (takeCaseHH3 row_4_3_3_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_4_3_4HH3:certifiedHH3 274104118180295 262149681932960 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_4_3_5HH3:certifiedHH3 6304394718146785 6029443580509440 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_4_3HH3:certifiedHH3 979499495 896051360 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_4_3_1HH3 (takeCaseHH3 row_4_3_2HH3 (takeCaseHH3 row_4_3_3HH3 (takeCaseHH3 row_4_3_4HH3 (takeCaseHH3 row_4_3_5HH3 (capEndHH3 (by decide)))))))
private lemma row_4_4_1_1HH3:certifiedHH3 18405775010545 17978505181824 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 659680740443779 (by decide)) (capEndHH3 (by decide)))
private lemma row_4_4_1_2HH3:certifiedHH3 791448325453435 773484325208928 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 38548561341150217 (by decide)) (capEndHH3 (by decide)))
private lemma row_4_4_1HH3:certifiedHH3 428041279315 408602390496 [43, 71]:=branchHH3 (takeCaseHH3 row_4_4_1_1HH3 (takeCaseHH3 row_4_4_1_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_4_4_2_1HH3:certifiedHH3 423332825242535 414254723564528 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 18521528536175477 (by decide)) (capEndHH3 (by decide)))
private lemma row_4_4_2HH3:certifiedHH3 9844949424245 9414880081012 [43, 71]:=branchHH3 (takeCaseHH3 row_4_4_2_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_4_4_3HH3:certifiedHH3 226433836757635 216559266962880 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_4_4_4HH3:certifiedHH3 5207978245425605 4980880165245844 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_4_4HH3:certifiedHH3 18610490405 17025099604 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_4_4_1HH3 (takeCaseHH3 row_4_4_2HH3 (takeCaseHH3 row_4_4_3HH3 (takeCaseHH3 row_4_4_4HH3 (capEndHH3 (by decide))))))
private lemma row_4_5_1_1HH3:certifiedHH3 349709725200355 341591729149440 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 276842939604433 (by decide)) (capEndHH3 (by decide)))
private lemma row_4_5_1HH3:certifiedHH3 8132784306985 7763448389760 [43, 71]:=branchHH3 (takeCaseHH3 row_4_5_1_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_4_5_2HH3:certifiedHH3 187054039060655 178882789980720 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_4_5_3HH3:certifiedHH3 4302242898395065 4114627646572800 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_4_5HH3:certifiedHH3 353599317695 323477016240 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_4_5_1HH3 (takeCaseHH3 row_4_5_2HH3 (takeCaseHH3 row_4_5_3HH3 (capEndHH3 (by decide)))))
private lemma row_4_6_1HH3:certifiedHH3 154522901832715 147505522375776 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_4_6_2HH3:certifiedHH3 3554026742152445 3398773078075172 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_4_6HH3:certifiedHH3 6718387036205 6146063432324 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_4_6_1HH3 (takeCaseHH3 row_4_6_2HH3 (capEndHH3 (by decide))))
private lemma row_4_7_1HH3:certifiedHH3 2935935134821585 2802604928110080 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_4_7HH3:certifiedHH3 127649353687895 116775205337920 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_4_7_1HH3 (capEndHH3 (by decide)))
private lemma row_4_8_1HH3:certifiedHH3 55782767561610115 53249493637061856 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_4_8HH3:certifiedHH3 2425337720070005 2218728901544244 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_4_8_1HH3 (capEndHH3 (by decide)))
private lemma row_4_9HH3:certifiedHH3 46081416681330095 42155849129464400 [23, 43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_4HH3:certifiedHH3 142805 123764 [19, 23, 43, 71]:=branchHH3 (takeCaseHH3 row_4_1HH3 (takeCaseHH3 row_4_2HH3 (takeCaseHH3 row_4_3HH3 (takeCaseHH3 row_4_4HH3 (takeCaseHH3 row_4_5HH3 (takeCaseHH3 row_4_6HH3 (takeCaseHH3 row_4_7HH3 (takeCaseHH3 row_4_8HH3 (takeCaseHH3 row_4_9HH3 (capEndHH3 (by decide)))))))))))
private lemma row_5_1_1_1HH3:certifiedHH3 34884833815 33980728320 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 208809721381 (by decide)) (takeCaseHH3 (fun _ => quickHH3 16844555700275 (by decide)) (takeCaseHH3 (fun _ => quickHH3 1638962369352373 (by decide)) (capEndHH3 (by decide)))))
private lemma row_5_1_1_2HH3:certifiedHH3 1500047854045 1461943607040 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 5822155573999 (by decide)) (takeCaseHH3 (fun _ => quickHH3 108072276014873 (by decide)) (capEndHH3 (by decide))))
private lemma row_5_1_1_3HH3:certifiedHH3 64502057723935 62864347392000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 255143020315213 (by decide)) (capEndHH3 (by decide)))
private lemma row_5_1_1HH3:certifiedHH3 811275205 772289280 [43, 71]:=branchHH3 (takeCaseHH3 row_5_1_1_1HH3 (takeCaseHH3 row_5_1_1_2HH3 (takeCaseHH3 row_5_1_1_3HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))
private lemma row_5_1_2_1HH3:certifiedHH3 802351177745 782972615040 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 2430870416675 (by decide)) (takeCaseHH3 (fun _ => quickHH3 415702268374597 (by decide)) (capEndHH3 (by decide))))
private lemma row_5_1_2_2HH3:certifiedHH3 34501100643035 33685617278880 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 446501888833001 (by decide)) (capEndHH3 (by decide)))
private lemma row_5_1_2HH3:certifiedHH3 18659329715 17794832160 [43, 71]:=branchHH3 (takeCaseHH3 row_5_1_2_1HH3 (takeCaseHH3 row_5_1_2_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_5_1_3_1HH3:certifiedHH3 18454077088135 18009786009600 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 63692792727253 (by decide)) (capEndHH3 (by decide)))
private lemma row_5_1_3_2HH3:certifiedHH3 793525314789805 774830111731200 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 10156898760856831 (by decide)) (capEndHH3 (by decide)))
private lemma row_5_1_3HH3:certifiedHH3 429164583445 409313318400 [43, 71]:=branchHH3 (takeCaseHH3 row_5_1_3_1HH3 (takeCaseHH3 row_5_1_3_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_5_1_4_1HH3:certifiedHH3 424443773027105 414226494084480 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 2372892253387763 (by decide)) (capEndHH3 (by decide)))
private lemma row_5_1_4HH3:certifiedHH3 9870785419235 9414238501920 [43, 71]:=branchHH3 (takeCaseHH3 row_5_1_4_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_5_1_5HH3:certifiedHH3 227028064642405 216527517722880 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_5_1_6HH3:certifiedHH3 5221645486775315 4980132939804960 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_5_1HH3:certifiedHH3 35272835 32178720 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_5_1_1HH3 (takeCaseHH3 row_5_1_2HH3 (takeCaseHH3 row_5_1_3HH3 (takeCaseHH3 row_5_1_4HH3 (takeCaseHH3 row_5_1_5HH3 (takeCaseHH3 row_5_1_6HH3 (capEndHH3 (by decide))))))))
private lemma row_5_2_1_1HH3:certifiedHH3 662811842485 647332874496 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 10756769355751 (by decide)) (takeCaseHH3 (fun _ => quickHH3 2479017014349665 (by decide)) (capEndHH3 (by decide))))
private lemma row_5_2_1_2HH3:certifiedHH3 28500909226855 27850025714112 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1452339597513013 (by decide)) (capEndHH3 (by decide)))
private lemma row_5_2_1HH3:certifiedHH3 15414228895 14712110784 [43, 71]:=branchHH3 (takeCaseHH3 row_5_2_1_1HH3 (takeCaseHH3 row_5_2_1_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))
private lemma row_5_2_2_1HH3:certifiedHH3 15244672377155 14915628316512 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 582560664334001 (by decide)) (capEndHH3 (by decide)))
private lemma row_5_2_2_2HH3:certifiedHH3 655520912217665 641711009162664 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 35223197228616659 (by decide)) (capEndHH3 (by decide)))
private lemma row_5_2_2HH3:certifiedHH3 354527264585 338991552648 [43, 71]:=branchHH3 (takeCaseHH3 row_5_2_2_1HH3 (takeCaseHH3 row_5_2_2_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_5_2_3_1HH3:certifiedHH3 350627464674565 343086423482880 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 3381608954260087 (by decide)) (capEndHH3 (by decide)))
private lemma row_5_2_3HH3:certifiedHH3 8154127085455 7797418715520 [43, 71]:=branchHH3 (takeCaseHH3 row_5_2_3_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_5_2_4HH3:certifiedHH3 187544922965465 179341243461576 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_5_2_5HH3:certifiedHH3 4313533228205695 4124849212620864 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_5_2HH3:certifiedHH3 670183865 613004616 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_5_2_1HH3 (takeCaseHH3 row_5_2_2HH3 (takeCaseHH3 row_5_2_3HH3 (takeCaseHH3 row_5_2_4HH3 (takeCaseHH3 row_5_2_5HH3 (capEndHH3 (by decide)))))))
private lemma row_5_3_1_1HH3:certifiedHH3 12593425007215 12301023651840 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 126792032248669 (by decide)) (capEndHH3 (by decide)))
private lemma row_5_3_1_2HH3:certifiedHH3 541517275310245 529223585748480 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 6845761048702615 (by decide)) (capEndHH3 (by decide)))
private lemma row_5_3_1HH3:certifiedHH3 292870349005 279568719360 [43, 71]:=branchHH3 (takeCaseHH3 row_5_3_1_1HH3 (takeCaseHH3 row_5_3_1_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_5_3_2_1HH3:certifiedHH3 289648775165945 283436086644480 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 2066950330256555 (by decide)) (capEndHH3 (by decide)))
private lemma row_5_3_2HH3:certifiedHH3 6736018027115 6441729241920 [43, 71]:=branchHH3 (takeCaseHH3 row_5_3_2_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_5_3_3HH3:certifiedHH3 154928414623645 148171421260800 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_5_3_4HH3:certifiedHH3 3563353536343835 3407954337695040 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_5_3HH3:certifiedHH3 12733493435 11648696640 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_5_3_1HH3 (takeCaseHH3 row_5_3_2HH3 (takeCaseHH3 row_5_3_3HH3 (takeCaseHH3 row_5_3_4HH3 (capEndHH3 (by decide))))))
private lemma row_5_4_1_1HH3:certifiedHH3 239275075137085 233721148421376 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1593558969724111 (by decide)) (capEndHH3 (by decide)))
private lemma row_5_4_1HH3:certifiedHH3 5564536631095 5311844282304 [43, 71]:=branchHH3 (takeCaseHH3 row_5_4_1_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_5_4_2HH3:certifiedHH3 127984342515185 122393745338088 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_5_4_3HH3:certifiedHH3 2943639877849255 2815277469621120 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_5_4HH3:certifiedHH3 241936375265 221326845096 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_5_4_1HH3 (takeCaseHH3 row_5_4_2HH3 (takeCaseHH3 row_5_4_3HH3 (capEndHH3 (by decide)))))
private lemma row_5_5_1HH3:certifiedHH3 105726195990805 100925079978240 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_5_5_2HH3:certifiedHH3 2431702507788515 2325482051165280 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_5_5_3HH3:certifiedHH3 55929157679135845 53490292388467200 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_5_5HH3:certifiedHH3 4596791130035 4205211665760 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_5_5_1HH3 (takeCaseHH3 row_5_5_2HH3 (takeCaseHH3 row_5_5_3HH3 (capEndHH3 (by decide)))))
private lemma row_5_6_1HH3:certifiedHH3 2008797723825295 1917576558201024 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_5_6_2HH3:certifiedHH3 46202347647981785 44184159861881928 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_5_6HH3:certifiedHH3 87339031470665 79899023258376 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_5_6_1HH3 (takeCaseHH3 row_5_6_2HH3 (capEndHH3 (by decide))))
private lemma row_5_7_1HH3:certifiedHH3 38167156752680605 36433954644433920 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_5_7HH3:certifiedHH3 1659441597942635 1518081443518080 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_5_7_1HH3 (capEndHH3 (by decide)))
private lemma row_5_8HH3:certifiedHH3 31529390360910065 28843547428452456 [23, 43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_5HH3:certifiedHH3 1856465 1608936 [19, 23, 43, 71]:=branchHH3 (takeCaseHH3 row_5_1HH3 (takeCaseHH3 row_5_2HH3 (takeCaseHH3 row_5_3HH3 (takeCaseHH3 row_5_4HH3 (takeCaseHH3 row_5_5HH3 (takeCaseHH3 row_5_6HH3 (takeCaseHH3 row_5_7HH3 (takeCaseHH3 row_5_8HH3 (capEndHH3 (by decide))))))))))
private lemma row_6_1_1_1HH3:certifiedHH3 453502839595 441749552640 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 3729941477497 (by decide)) (takeCaseHH3 (fun _ => quickHH3 377041602609983 (by decide)) (capEndHH3 (by decide))))
private lemma row_6_1_1_2HH3:certifiedHH3 19500622102585 19005270526080 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 214400464267243 (by decide)) (capEndHH3 (by decide)))
private lemma row_6_1_1_3HH3:certifiedHH3 838526750411155 817236672384000 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 10589968429857601 (by decide)) (capEndHH3 (by decide)))
private lemma row_6_1_1HH3:certifiedHH3 10546577665 10039762560 [43, 71]:=branchHH3 (takeCaseHH3 row_6_1_1_1HH3 (takeCaseHH3 row_6_1_1_2HH3 (takeCaseHH3 row_6_1_1_3HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))))
private lemma row_6_1_2_1HH3:certifiedHH3 10430565310685 10178645942080 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 98345811068399 (by decide)) (takeCaseHH3 (fun _ => quickHH3 6666362515142553 (by decide)) (capEndHH3 (by decide))))
private lemma row_6_1_2_2HH3:certifiedHH3 448514308359455 437913108371760 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 2932497629449037 (by decide)) (capEndHH3 (by decide)))
private lemma row_6_1_2HH3:certifiedHH3 242571286295 231332862320 [43, 71]:=branchHH3 (takeCaseHH3 row_6_1_2_1HH3 (takeCaseHH3 row_6_1_2_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_6_1_3_1HH3:certifiedHH3 239903002145755 234127262899200 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1807259418077161 (by decide)) (capEndHH3 (by decide)))
private lemma row_6_1_3HH3:certifiedHH3 5579139584785 5321074156800 [43, 71]:=branchHH3 (takeCaseHH3 row_6_1_3_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_6_1_4HH3:certifiedHH3 128320210450055 122385123929840 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_6_1_5HH3:certifiedHH3 2951364840351265 2814858268709760 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_6_1HH3:certifiedHH3 458546855 418323440 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_6_1_1HH3 (takeCaseHH3 row_6_1_2HH3 (takeCaseHH3 row_6_1_3HH3 (takeCaseHH3 row_6_1_4HH3 (takeCaseHH3 row_6_1_5HH3 (capEndHH3 (by decide)))))))
private lemma row_6_2_1_1HH3:certifiedHH3 8616553952305 8415328977792 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 572787432846019 (by decide)) (takeCaseHH3 (fun _ => quickHH3 727163216071973 (by decide)) (capEndHH3 (by decide))))
private lemma row_6_2_1_2HH3:certifiedHH3 370511819949115 362050403521824 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 16334611006592713 (by decide)) (capEndHH3 (by decide)))
private lemma row_6_2_1HH3:certifiedHH3 200384975635 191257476768 [43, 71]:=branchHH3 (takeCaseHH3 row_6_2_1_1HH3 (takeCaseHH3 row_6_2_1_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_6_2_2_1HH3:certifiedHH3 198180740903015 193903205196624 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1029255020734133 (by decide)) (capEndHH3 (by decide)))
private lemma row_6_2_2HH3:certifiedHH3 4608854439605 4406891027196 [43, 71]:=branchHH3 (takeCaseHH3 row_6_2_2_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_6_2_3HH3:certifiedHH3 106003652110915 101366462687040 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_6_2_4HH3:certifiedHH3 2438083998551045 2331436610863452 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_6_2_5HH3:certifiedHH3 56075931966674035 53623050018920928 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_6_2HH3:certifiedHH3 8712390245 7969061532 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_6_2_1HH3 (takeCaseHH3 row_6_2_2HH3 (takeCaseHH3 row_6_2_3HH3 (takeCaseHH3 row_6_2_4HH3 (takeCaseHH3 row_6_2_5HH3 (capEndHH3 (by decide)))))))
private lemma row_6_3_1_1HH3:certifiedHH3 163714525093795 159913338055680 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 1430027789331601 (by decide)) (capEndHH3 (by decide)))
private lemma row_6_3_1HH3:certifiedHH3 3807314537065 3634394046720 [43, 71]:=branchHH3 (takeCaseHH3 row_6_3_1_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_6_3_2HH3:certifiedHH3 87568234352495 83742496159840 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_6_3_3HH3:certifiedHH3 2014069390107385 1926228844761600 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_6_3_4HH3:certifiedHH3 46323595972469855 44303414862602080 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_6_3HH3:certifiedHH3 165535414655 151433085280 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_6_3_1HH3 (takeCaseHH3 row_6_3_2HH3 (takeCaseHH3 row_6_3_3HH3 (takeCaseHH3 row_6_3_4HH3 (capEndHH3 (by decide))))))
private lemma row_6_4_1HH3:certifiedHH3 72338976204235 69053988875808 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_6_4_2HH3:certifiedHH3 1663796452697405 1591118993680076 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_6_4_3HH3:certifiedHH3 38267318412040315 36598614104178240 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_6_4HH3:certifiedHH3 3145172878445 2877249536492 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_6_4_1HH3 (takeCaseHH3 row_6_4_2HH3 (takeCaseHH3 row_6_4_3HH3 (capEndHH3 (by decide)))))
private lemma row_6_5_1HH3:certifiedHH3 1374440547880465 1312026290628480 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_6_5_2HH3:certifiedHH3 31612132601250695 30231272446564560 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_6_5HH3:certifiedHH3 59758284690455 54667762109520 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_6_5_1HH3 (takeCaseHH3 row_6_5_2HH3 (capEndHH3 (by decide))))
private lemma row_6_6_1HH3:certifiedHH3 26114370409728835 24928500023929248 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_6_6HH3:certifiedHH3 1135407409118645 1038687500997052 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_6_6_1HH3 (capEndHH3 (by decide)))
private lemma row_6_7HH3:certifiedHH3 21572740773254255 19735062539860160 [23, 43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_6HH3:certifiedHH3 24134045 20916172 [19, 23, 43, 71]:=branchHH3 (takeCaseHH3 row_6_1HH3 (takeCaseHH3 row_6_2HH3 (takeCaseHH3 row_6_3HH3 (takeCaseHH3 row_6_4HH3 (takeCaseHH3 row_6_5HH3 (takeCaseHH3 row_6_6HH3 (takeCaseHH3 row_6_7HH3 (capEndHH3 (by decide)))))))))
private lemma row_7_1_1_1HH3:certifiedHH3 5895536914735 5742744268800 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 42711671853853 (by decide)) (takeCaseHH3 (fun _ => quickHH3 4021460812179323 (by decide)) (capEndHH3 (by decide))))
private lemma row_7_1_1_2HH3:certifiedHH3 253508087333605 247068520473600 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 692060327849431 (by decide)) (capEndHH3 (by decide)))
private lemma row_7_1_1HH3:certifiedHH3 137105509645 130516915200 [43, 71]:=branchHH3 (takeCaseHH3 row_7_1_1_1HH3 (takeCaseHH3 row_7_1_1_2HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))))
private lemma row_7_1_2_1HH3:certifiedHH3 135597349038905 132322399193600 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 747015550767851 (by decide)) (capEndHH3 (by decide)))
private lemma row_7_1_2HH3:certifiedHH3 3153426721835 3007327254400 [43, 71]:=branchHH3 (takeCaseHH3 row_7_1_2_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_7_1_3HH3:certifiedHH3 72528814602205 69173965056000 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_7_1_4HH3:certifiedHH3 1668162735850715 1591006634492800 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_7_1_5HH3:certifiedHH3 38367742924566445 36593158031539200 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_7_1HH3:certifiedHH3 5961109115 5438204800 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_7_1_1HH3 (takeCaseHH3 row_7_1_2HH3 (takeCaseHH3 row_7_1_3HH3 (takeCaseHH3 row_7_1_4HH3 (takeCaseHH3 row_7_1_5HH3 (capEndHH3 (by decide)))))))
private lemma row_7_2_1_1HH3:certifiedHH3 112015201379965 109399278320640 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 128467456763407 (by decide)) (capEndHH3 (by decide)))
private lemma row_7_2_1HH3:certifiedHH3 2605004683255 2486347234560 [43, 71]:=branchHH3 (takeCaseHH3 row_7_2_1_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_7_2_2HH3:certifiedHH3 59915107714865 57289584196320 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_7_2_3HH3:certifiedHH3 1378047477441895 1317764034316800 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_7_2_4HH3:certifiedHH3 31695091981163585 30308676387087840 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_7_2HH3:certifiedHH3 113261073185 103597801440 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_7_2_1HH3 (takeCaseHH3 row_7_2_2HH3 (takeCaseHH3 row_7_2_3HH3 (takeCaseHH3 row_7_2_4HH3 (capEndHH3 (by decide))))))
private lemma row_7_3_1HH3:certifiedHH3 49495088981845 47247123302400 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_7_3_2HH3:certifiedHH3 1138387046582435 1088652466092800 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_7_3_3HH3:certifiedHH3 26182902071396005 25040975350272000 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_7_3HH3:certifiedHH3 2151960390515 1968630137600 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_7_3_1HH3 (takeCaseHH3 row_7_3_2HH3 (takeCaseHH3 row_7_3_3HH3 (capEndHH3 (by decide)))))
private lemma row_7_4_1HH3:certifiedHH3 940406690655055 897701868591360 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_7_4_2HH3:certifiedHH3 21629353885066265 20684547222125920 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_7_4HH3:certifiedHH3 40887247419785 37404244524640 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_7_4_1HH3 (takeCaseHH3 row_7_4_2HH3 (capEndHH3 (by decide))))
private lemma row_7_5_1HH3:certifiedHH3 17867727122446045 17056342029081600 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_7_5HH3:certifiedHH3 776857700975915 710680917878400 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_7_5_1HH3 (capEndHH3 (by decide)))
private lemma row_7_6HH3:certifiedHH3 14760296318542385 13502937711599840 [23, 43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_7HH3:certifiedHH3 313742585 271910240 [19, 23, 43, 71]:=branchHH3 (takeCaseHH3 row_7_1HH3 (takeCaseHH3 row_7_2HH3 (takeCaseHH3 row_7_3HH3 (takeCaseHH3 row_7_4HH3 (takeCaseHH3 row_7_5HH3 (takeCaseHH3 row_7_6HH3 (capEndHH3 (by decide))))))))
private lemma row_8_1_1_1HH3:certifiedHH3 76641979891555 74655675578880 [71]:=branchHH3 (takeCaseHH3 (fun _ => quickHH3 726824481016657 (by decide)) (capEndHH3 (by decide)))
private lemma row_8_1_1HH3:certifiedHH3 1782371625385 1696719899520 [43, 71]:=branchHH3 (takeCaseHH3 row_8_1_1_1HH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_8_1_2HH3:certifiedHH3 40994547383855 39095254351440 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_8_1_3HH3:certifiedHH3 942874589828665 899261546745600 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_8_1_4HH3:certifiedHH3 21686115566059295 20683086271811280 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_8_1HH3:certifiedHH3 77494418495 70696662480 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_8_1_1HH3 (takeCaseHH3 row_8_1_2HH3 (takeCaseHH3 row_8_1_3HH3 (takeCaseHH3 row_8_1_4HH3 (capEndHH3 (by decide))))))
private lemma row_8_2_1HH3:certifiedHH3 33865060882315 32322514085856 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_8_2_2HH3:certifiedHH3 778896400293245 744764595394932 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_8_2_3HH3:certifiedHH3 17914617206744635 17130932465503680 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_8_2HH3:certifiedHH3 1472393951405 1346771420244 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_8_2_1HH3 (takeCaseHH3 row_8_2_2HH3 (takeCaseHH3 row_8_2_3HH3 (capEndHH3 (by decide)))))
private lemma row_8_3_1HH3:certifiedHH3 643436156763985 614212603626240 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_8_3_2HH3:certifiedHH3 14799031605571655 14152482075221280 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_8_3HH3:certifiedHH3 27975485076695 25592191817760 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_8_3_1HH3 (takeCaseHH3 row_8_3_2HH3 (capEndHH3 (by decide))))
private lemma row_8_4_1HH3:certifiedHH3 12225286978515715 11670124304893536 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_8_4HH3:certifiedHH3 531534216457205 486255179370564 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_8_4_1HH3 (capEndHH3 (by decide)))
private lemma row_8_5HH3:certifiedHH3 10099150112686895 9238851942873840 [23, 43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_8HH3:certifiedHH3 4078653605 3534833124 [19, 23, 43, 71]:=branchHH3 (takeCaseHH3 row_8_1HH3 (takeCaseHH3 row_8_2HH3 (takeCaseHH3 row_8_3HH3 (takeCaseHH3 row_8_4HH3 (takeCaseHH3 row_8_5HH3 (capEndHH3 (by decide)))))))
private lemma row_9_1_1HH3:certifiedHH3 23170831130005 22057358695680 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide))))
private lemma row_9_1_2HH3:certifiedHH3 532929115990115 508238306612960 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_9_1_3HH3:certifiedHH3 12257369667772645 11690400108710400 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_9_1HH3:certifiedHH3 1007427440435 919056612320 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_9_1_1HH3 (takeCaseHH3 row_9_1_2HH3 (takeCaseHH3 row_9_1_3HH3 (capEndHH3 (by decide)))))
private lemma row_9_2_1HH3:certifiedHH3 440245791470095 420192683152704 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_9_2_2HH3:certifiedHH3 10125653203812185 9681939740976888 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_9_2HH3:certifiedHH3 19141121368265 17508028464696 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_9_2_1HH3 (takeCaseHH3 row_9_2_2HH3 (capEndHH3 (by decide))))
private lemma row_9_3_1HH3:certifiedHH3 8364670037931805 7984763847836160 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_9_3HH3:certifiedHH3 363681305997035 332698493659840 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_9_3_1HH3 (capEndHH3 (by decide)))
private lemma row_9_4HH3:certifiedHH3 6909944813943665 6321317332367576 [23, 43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_9HH3:certifiedHH3 53022496865 45952830616 [19, 23, 43, 71]:=branchHH3 (takeCaseHH3 row_9_1HH3 (takeCaseHH3 row_9_2HH3 (takeCaseHH3 row_9_3HH3 (takeCaseHH3 row_9_4HH3 (capEndHH3 (by decide))))))
private lemma row_10_1_1HH3:certifiedHH3 301220804690065 286745663045760 [43, 71]:=branchHH3 (takeCaseHH3 (branchHH3 (capEndHH3 (by decide))) (capEndHH3 (by decide)))
private lemma row_10_1_2HH3:certifiedHH3 6928078507871495 6607097986012720 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_10_1HH3:certifiedHH3 13096556725655 11947735960240 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_10_1_1HH3 (takeCaseHH3 row_10_1_2HH3 (capEndHH3 (by decide))))
private lemma row_10_2_1HH3:certifiedHH3 5723195289111235 5462504881021728 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_10_2HH3:certifiedHH3 248834577787445 227604370042572 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_10_2_1HH3 (capEndHH3 (by decide)))
private lemma row_10_3HH3:certifiedHH3 4727856977961455 4325080417606880 [23, 43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_10HH3:certifiedHH3 689292459245 597386798012 [19, 23, 43, 71]:=branchHH3 (takeCaseHH3 row_10_1HH3 (takeCaseHH3 row_10_2HH3 (takeCaseHH3 row_10_3HH3 (capEndHH3 (by decide)))))
private lemma row_11_1_1HH3:certifiedHH3 3915870460970845 3727693619596800 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_11_1HH3:certifiedHH3 170255237433515 155320567483200 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_11_1_1HH3 (capEndHH3 (by decide)))
private lemma row_11_2HH3:certifiedHH3 3234849511236785 2958856810554960 [23, 43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_11_3HH3:certifiedHH3 61462140713498915 56226045428918400 [23, 43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_11HH3:certifiedHH3 8960801970185 7766028374160 [19, 23, 43, 71]:=branchHH3 (takeCaseHH3 row_11_1HH3 (takeCaseHH3 row_11_2HH3 (takeCaseHH3 row_11_3HH3 (capEndHH3 (by decide)))))
private lemma row_12_1_1HH3:certifiedHH3 50906315992620985 48460017054760320 [43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_12_1HH3:certifiedHH3 2213318086635695 2019167377281680 [23, 43, 71]:=branchHH3 (takeCaseHH3 row_12_1_1HH3 (capEndHH3 (by decide)))
private lemma row_12_2HH3:certifiedHH3 42053043646078205 38465138537216004 [23, 43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_12HH3:certifiedHH3 116490425612405 100958368864084 [19, 23, 43, 71]:=branchHH3 (takeCaseHH3 row_12_1HH3 (takeCaseHH3 row_12_2HH3 (capEndHH3 (by decide))))
private lemma row_13_1HH3:certifiedHH3 28773135126264035 26249175904661920 [23, 43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma row_13HH3:certifiedHH3 1514375532961265 1312458795233096 [19, 23, 43, 71]:=branchHH3 (takeCaseHH3 row_13_1HH3 (capEndHH3 (by decide)))
private lemma row_14HH3:certifiedHH3 19686881928496445 17061964338030252 [19, 23, 43, 71]:=branchHH3 (capEndHH3 (by decide))
private lemma rowHH3:certifiedHH3 5 4 [13, 19, 23, 43, 71]:=branchHH3 (takeCaseHH3 row_1HH3 (takeCaseHH3 row_2HH3 (takeCaseHH3 row_3HH3 (takeCaseHH3 row_4HH3 (takeCaseHH3 row_5HH3 (takeCaseHH3 row_6HH3 (takeCaseHH3 row_7HH3 (takeCaseHH3 row_8HH3 (takeCaseHH3 row_9HH3 (takeCaseHH3 row_10HH3 (takeCaseHH3 row_11HH3 (takeCaseHH3 row_12HH3 (takeCaseHH3 row_13HH3 (takeCaseHH3 row_14HH3 (capEndHH3 (by decide))))))))))))))))
private def coinsKHH3:List ℕ:=[1, 3, 5, 13, 15, 19, 23, 39, 43, 57, 65, 69, 71, 95, 115, 129, 195, 213, 215, 247, 285, 299, 345, 355, 437, 559, 645, 741, 817, 897, 923, 989, 1065, 1235, 1311, 1349, 1495, 1633, 1677, 2185, 2451, 2769, 2795, 2967, 3053, 3705, 4047, 4085, 4485, 4615, 4899, 4945, 5681, 6555, 6745, 8165, 8385, 9159, 10621, 12255, 12857, 13845, 14835, 15265, 17043, 17537, 18791, 20235, 21229, 24495, 28405, 31027, 31863, 38571, 39689, 45795, 52611, 53105, 56373, 58007, 63687, 64285, 70219, 85215, 87685, 93081, 93955, 106145, 119067, 155135, 159315, 174021, 192855, 198445, 210657, 244283, 263055, 281865, 290035, 318435, 351095, 403351, 465405, 595335, 732849, 754091, 870105, 912847, 1053285, 1210053, 1221415, 1334161, 2016755, 2262273, 2738541, 3664245, 3770455, 4002483, 4564235, 6050265, 6670805, 11311365, 13692705, 17344093, 20012415, 52032279, 86720465]
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
private lemma certKHH3:testChain 260161395 39 31 250773645 0 0 coinsKHH3:=by decide
set_option maxHeartbeats 1300000 in
private lemma boxKHH3 (p q:ℕ) (P:p.Prime) (Q:q.Prime)
   (hp:73 ≤ p) (hq:p+2 ≤ q)
   (d e f g h a b:ℕ) (hd:0 < d) (he:0 < e) (hf:0 < f) (hg:0 < g) (hh:0 < h)
   (ha:0 < a) (hb:0 < b) :
   let n:=15*13^d*19^e*23^f*43^g*71^h*p^a*q^b
   n < 10^21 → n.Weird → (∀ z ∈ n.properDivisors, z.Deficient) → False:=by
 intro n top hw defi
 let N:=5*13^d*19^e*23^f*43^g*71^h
 let D:=4*geomSum 13 d*geomSum 19 e*geomSum 23 f*geomSum 43 g*geomSum 71 h
 let m:=p^a*q^b
 have em:n = 3*N*m:=by unfold n N m; ring
 rw [em] at top hw defi
 have vl:260161395 ≤ 3*N:=Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul
   (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.le_self_pow hd.ne' 13))
     (Nat.le_self_pow he.ne' 19)) (Nat.le_self_pow hf.ne' 23)) (Nat.le_self_pow hg.ne' 43)) (Nat.le_self_pow hh.ne' 71))
 have pm:p ≤ q^b:=(show p≤q by omega).trans (Nat.le_self_pow hb.ne' _)
 have ml:73^2 ≤ m:=by rw [sq]; exact Nat.mul_le_mul (hp.trans (Nat.le_self_pow ha.ne' _)) (hp.trans pm)
 have ah:a ≤ 6:=by
   by_contra! high
   have low:73^8 ≤ m:=by
     rw [show 73^8=73^7*73 by decide]
     exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) high).trans (Nat.pow_le_pow_left hp _)) (hp.trans pm)
   exact (by decide:(10:ℕ)^21 ≤ 260161395*73^8).not_gt (lt_of_le_of_lt (Nat.mul_le_mul vl low) top)
 have cop {x:ℕ} (X:x.Prime) (lo:73 ≤ x):(3*N).Coprime x:=by
   have sm {i:ℕ} (l:0 < i) (u:i < 73):i.Coprime x :=
     (X.coprime_iff_not_dvd.mpr (fun h => by have:=Nat.le_of_dvd l h; omega)).symm
   exact (sm (i:=3) (by decide) (by decide)).mul_left
     ((((((sm (i:=5) (by decide) (by decide)).mul_left ((sm (i:=13) (by decide) (by decide)).pow_left _)).mul_left
       ((sm (i:=19) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=23) (by decide) (by decide)).pow_left _)).mul_left
       ((sm (i:=43) (by decide) (by decide)).pow_left _)).mul_left ((sm (i:=71) (by decide) (by decide)).pow_left _))
 have sv:sig (3*N) = 6*D:=by
   have base:sig 15 = 24:=by decide
   rw [show 3*N = 15*13^d*19^e*23^f*43^g*71^h by unfold N;ring]
   unfold D
   rw [sig_mul (show Nat.Coprime (15*13^d*19^e*23^f*43^g) (71^h) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
     sig_mul (show Nat.Coprime (15*13^d*19^e*23^f) (43^g) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
     sig_mul (show Nat.Coprime (15*13^d*19^e) (23^f) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))),
     sig_mul (show Nat.Coprime (15*13^d) (19^e) by apply Nat.Coprime.pow_right; exact (Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide)))),
     sig_mul (show Nat.Coprime (15) (13^d) by apply Nat.Coprime.pow_right; exact (by decide)),
     base,
     sigSum (by norm_num:Nat.Prime 13),
     sigSum (by norm_num:Nat.Prime 19),
     sigSum (by norm_num:Nat.Prime 23),
     sigSum (by norm_num:Nat.Prime 43),
     sigSum (by norm_num:Nat.Prime 71)]
   ring
 have sys:sig (3*N*m) = 6*D*(geomSum p a*geomSum q b):=by
   have cm:(3*N).Coprime m:=((cop P hp).pow_right _).mul_right ((cop Q (by omega)).pow_right _)
   rw [sig_mul cm,sv]
   unfold m
   rw [sig_mul ((((Nat.coprime_primes P Q).mpr (by omega)).pow_left a).pow_right b),sigSum P,sigSum Q]
 have dt:D<N:=by
   have lo:1 < p^a:=lt_of_lt_of_le (by omega) (Nat.le_self_pow ha.ne' _)
   have s:=sig_def hw.1.pos lo (show 3*N*p^a ∣ 3*N*m from Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)) defi
   rw [sv] at s
   clear * - s; omega
 have df:D*geomSum p a < N*p^a:=by
   have lo:1<q^b:=by omega
   have ss:=sig_def hw.1.pos lo (show 3*N*p^a*q^b ∣ 3*N*m by rw [mul_assoc]) defi
   rw [sig_mul ((cop P hp).pow_right _),sv,sigSum P] at ss
   nlinarith only [ss]
 have cert:certifiedHH3 N D []:=rowHH3 d hd (by decide) e he (by decide) f hf (by decide) g hg (by decide) h hh (by decide)
 have lim:3*N*73^2 < 10^21:=lt_of_le_of_lt (Nat.mul_le_mul_left _ ml) top
 obtain ⟨ctrl,bar⟩:=cert lim dt
 have ab:N*(p^a*q^b) < D*(geomSum p a*geomSum q b):=by
   have huge:2*(3*N*m) < sig (3*N*m):=by
     have up:3*N*m < wt (3*N*m).properDivisors:=hw.1
     unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
     unfold wt at up; clear * - up; omega
   rw [sys] at huge
   unfold m at huge
   nlinarith only [huge]
 have le:=boundQHH3 ctrl hp (by omega:p<q) ha hb dt df top ab 260161395 vl (by decide)
 have mult:12 ∣ sig (3*N*m):=by
   rw [sys]
   have x:2 ∣ D:=dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
     (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _) _) _
   exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl 6) x) _
 have ne:sig (3*N*m) ≠ 2*(3*N*m)+30:=by
   intro eq
   rw [sys] at eq
   unfold m at eq top
   refine bar a ha ah p (q^b) (geomSum q b) hp P pm df ?_ ?_ ?_ (singlePower hb Q.one_lt)
   · intro u lu
     have t:=Nat.mul_le_mul (geomRate lu a) (geomRate (show u+1≤q by omega) b)
     convert t using 1 <;> ring
   · convert top using 1 <;> ring
   · nlinarith only [eq]
 let M:=13^(d-1)*19^(e-1)*23^(f-1)*43^(g-1)*71^(h-1)*m
 have en:3*N*m = 260161395*M:=by
   unfold N M
   conv_lhs => rw [← Nat.sub_add_cancel hd,← Nat.sub_add_cancel he,← Nat.sub_add_cancel hf,← Nat.sub_add_cancel hg,← Nat.sub_add_cancel hh,pow_succ,pow_succ,pow_succ,pow_succ,pow_succ]
   ring
 rw [en] at hw defi top mult ne
 have small:M < 3000000*3000000:=by clear * - top; omega
 have dm:m ≤ M:=Nat.le_mul_of_pos_left _ (by positivity)
 have pw:p ≤ 3000000:=by
   have lc:p*p ≤ m:=Nat.mul_le_mul (Nat.le_self_pow ha.ne' _) pm
   by_contra! high
   exact small.not_ge ((Nat.mul_le_mul high.le high.le).trans (lc.trans dm))
 have bound:bounded (3000000*p) M:=bound_prod
   (bound_prod (bound_prod (bound_prod (bound_prod (bound_pwr (by norm_num:Nat.Prime 13) (by omega) _)
     (bound_pwr (by norm_num:Nat.Prime 19) (by omega) _)) (bound_pwr (by norm_num:Nat.Prime 23) (by omega) _))
     (bound_pwr (by norm_num:Nat.Prime 43) (by omega) _)) (bound_pwr (by norm_num:Nat.Prime 71) (by omega) _))
   (bound_prod (bound_pwr P (by omega) _) (bound_pwr Q le _))
 have dp:p ∣ M:=dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _) _
 have cp {x:ℕ} (X:x.Prime) (lo:5 < x):x.Coprime 5 :=
   X.coprime_iff_not_dvd.mpr (fun h => by have:=Nat.le_of_dvd (by decide:0 < 5) h; omega)
 have co:(52032279*M).Coprime 5:=Nat.Coprime.mul_left (by decide)
   (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
     (Nat.Coprime.pow_left _ (by decide)) (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
     (Nat.Coprime.pow_left _ (by decide))) (Nat.Coprime.pow_left _ (by decide)))
     (((cp P (by omega)).pow_left _).mul_left ((cp Q (by omega)).pow_left _)))
 have rel:260161395*M = 52032279*M*5:=by ring
 rw [rel] at ne mult
 refine concludeBand rel co (dvd_mul_of_dvd_left (by decide) _) bound small dp P.pos pw (by decide)
   coinsKHH3 certKHH3 start (by decide) initial (by decide) (by decide) ?_ hw defi
 intro E pos h6 lo hE
 have oddN:Odd (52032279*M):=(show Odd 52032279 by decide).mul
   (((((((show Odd 13 by decide).pow).mul (show Odd 19 by decide).pow).mul (show Odd 23 by decide).pow).mul
     (show Odd 43 by decide).pow).mul (show Odd 71 by decide).pow).mul
     ((P.odd_of_ne_two (by omega)).pow.mul (Q.odd_of_ne_two (by omega)).pow))
 have tight:E < 50:=by omega
 rcases smallB pos h6 tight hE oddN mult ne with rfl|rfl|rfl
 · exact ⟨{1,5},by decide,by decide⟩
 · exact ⟨{5,13},by decide,by decide⟩
 · exact ⟨{3,39},by decide,by decide⟩
private lemma caseKHH3 :
 let closes:=fun (slots:List (ℕ × ℕ × Bool)) (next remaining bound:ℕ) =>
   ∀ xs ys:List (ℕ × ℕ),
     List.Forall₂ (fun s x =>
       x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
     (ys.foldr (fun x rest cutoff =>
       cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
       (fun _:ℕ => True) next) ∧ ys.length = remaining →
     ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
     let n:=((xs ++ ys).map fun (p, e) => p ^ e).prod
     n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
 closes [(3, 1, true), (5, 1, true), (13, 1, false), (19, 1, false), (23, 1, false), (43, 1, false), (71, 1, false)] 73 2 (10 ^ 21):=by
 intro closes xs ys h _
 rcases h with ⟨hs0, ht, hl0⟩
 obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩:=List.forall₂_cons_left_iff.mp hs0
 obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩:=List.forall₂_cons_left_iff.mp hs1
 obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩:=List.forall₂_cons_left_iff.mp hs2
 obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩:=List.forall₂_cons_left_iff.mp hs3
 obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩:=List.forall₂_cons_left_iff.mp hs4
 obtain ⟨⟨p5,e5⟩, _, ⟨_, rfl, he5, g5⟩, hs6, rfl⟩:=List.forall₂_cons_left_iff.mp hs5
 obtain ⟨⟨p6,e6⟩, _, ⟨_, rfl, he6, g6⟩, hs7, rfl⟩:=List.forall₂_cons_left_iff.mp hs6
 obtain rfl:=List.forall₂_nil_left_iff.mp hs7
 obtain ⟨⟨p,a⟩, _, rfl, hl1⟩:=List.length_eq_succ_iff.mp hl0
 obtain ⟨⟨q,b⟩, _, rfl, hl2⟩:=List.length_eq_succ_iff.mp hl1
 obtain rfl:=List.length_eq_zero_iff.mp hl2
 simp only [List.foldr_cons, List.foldr_nil] at ht
 rcases ht with ⟨hp,_,P,_,ha,hq,_,Q,_,hb,_⟩
 have eq0:1 = e0:=g0 rfl
 have eq1:1 = e1:=g1 rfl
 subst e0 e1
 intro n top hw hd
 have en:n = 15*13^e2*19^e3*23^e4*43^e5*71^e6*p^a*q^b:=by simp [n]; ring
 rw [en] at top hw hd
 exact boxKHH3 p q P Q hp hq e2 e3 e4 e5 e6 a b he2 he3 he4 he5 he6 ha hb top hw hd
theorem sub_H3:OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3:=caseKHH3
end
theorem OMA.solution:OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 :=
 OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.main sub_H1 sub_H2 sub_H3
