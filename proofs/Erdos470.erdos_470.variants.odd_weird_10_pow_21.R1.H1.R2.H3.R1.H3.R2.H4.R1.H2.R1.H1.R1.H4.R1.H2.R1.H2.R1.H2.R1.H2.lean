import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
First certify a consecutive interval of subset sums of the proper
divisors of the minimum fixed part. To raise an exponent, scale all
these sums by the prime and add a small representative of each residue
class from the divisors avoiding that prime. This preserves coverage
up to half the number.

Search the remaining primes in increasing order. Bound each prime by
the deficiency of the current prefix and the number of primes still
needed, and bound its exponent by the size of the final number. For A times the last prime power q^b, set T = σ(A)
and D = 2A-T. If b=1 then the excess over twice the number is T-Dq.
If b>1 then deficiency of Aq and abundance of the full number pin down
q to 1+floor(T/D). The recurrence D ↦ Dq-T handles all further powers.
In either case the search proves that the excess lies above the start
of the interval. Its upper bound follows from deficiency of the proper
divisors. Represent the excess and remove those divisors to obtain a
pseudoperfect decomposition.
-/
namespace FillExcess
open Finset

def Can (F : Finset ℕ) (t : ℕ) := ∃ A ⊆ F, ∑ i ∈ A, i = t

def Band (F : Finset ℕ) (l h : ℕ) := ∀ t, l ≤ t → t ≤ h → Can F t

variable {F G : Finset ℕ} {x y d C U T p q B S D K : ℕ}

lemma Can.up (h : Can F x) (f : F ⊆ G) : Can G x := by
  obtain ⟨A,u,e⟩ := h
  exact ⟨A,u.trans f,e⟩

lemma Can.ins (h : Can F x) (hd : d ∉ F) : Can (insert d F) (d+x) := by
  obtain ⟨A,u,e⟩ := h
  exact ⟨insert d A,insert_subset_insert _ u,by rw [sum_insert (fun v => hd (u v)),e]⟩

lemma Band.ins (h : Band F C U) (hd : d ∉ F) (gap : C+d ≤ U+1) :
    Band (insert d F) C (U+d) := by
  intro t a b
  rcases le_or_gt t U with h'|h'
  · exact (h _ a h').up (subset_insert _ _)
  have e := (h (t-d) (by omega) (by omega)).ins hd
  rwa [Nat.add_sub_of_le (by omega : d ≤ t)] at e

def bits : List ℕ → ℕ
  | [] => 1
  | a::l => bits l ||| (bits l <<< a)

lemma bit_sum {L : List ℕ} (h : L.Nodup) (e : (bits L).testBit x = true) :
    Can L.toFinset x := by
  induction L generalizing x with
  | nil =>
    have : x=0 := by
      by_contra hn
      have hlt : (1:ℕ) < 2^x := one_lt_pow₀ (by decide) hn
      simp [bits,Nat.testBit_lt_two_pow hlt] at e
    exact ⟨∅,empty_subset _,by simp [this]⟩
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons]
    rw [bits,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
       decide_eq_true_eq] at e
    rcases e with e|⟨le,e⟩
    · exact (ih h.2 e).up (subset_insert _ _)
    have m := (ih h.2 e).ins (d:=a) (by simpa using h.1)
    rwa [Nat.add_sub_of_le le] at m

def trail (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | u, a::l => Nat.ble (C+a) (u+1) && trail C (u+a) l

lemma grow {L : List ℕ} (h : Band F C U) (dis : Disjoint F L.toFinset)
    (nd : L.Nodup) (e : trail C U L = true) : Band (F ∪ L.toFinset) C (U+L.sum) := by
  induction L generalizing F U with
  | nil => simpa
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    rw [trail,Bool.and_eq_true,Nat.ble_eq] at e
    rw [List.toFinset_cons,disjoint_insert_right] at dis
    have hs := h.ins dis.1 e.1
    have u := ih hs (by simp [disjoint_insert_left,nd.1,dis.2]) nd.2 e.2
    simpa only [List.toFinset_cons, List.sum_cons,insert_union,union_insert,Nat.add_assoc] using u

lemma checked (A L : List ℕ) (C U w B : ℕ)
    (nd : (A++L).Nodup)
    (divs : ((A++L).all fun d => (d < B) && (B%d == 0)) = true)
    (lo : ((List.range w).all fun i => (bits A).testBit (C+i)) = true)
    (rest : trail C (C+w-1) L = true) (cw : 0 < w) (last : U ≤ C+w-1+L.sum) :
    Band B.properDivisors C U := by
  rw [List.nodup_append] at nd
  have dis : Disjoint A.toFinset L.toFinset := by
    rw [disjoint_left]
    exact fun i h k => nd.2.2 i (List.mem_toFinset.mp h) i (List.mem_toFinset.mp k) rfl
  have ha : Band A.toFinset C (C+w-1) := by
    intro t a b
    have h := List.all_eq_true.mp lo (t-C) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_of_le a] at h
    exact bit_sum nd.1 h
  intro t a b
  apply (grow ha dis nd.2.1 rest t a (by omega)).up
  intro i hi
  rw [← List.toFinset_append,List.mem_toFinset] at hi
  have z := List.all_eq_true.mp divs i hi
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at z
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero z.2,z.1⟩

def scale (p : ℕ) (F : Finset ℕ) := F.image (fun x => p*x)

lemma Can.sum_mul (h : Can F x) (k : Can G y) (hp : 0 < p)
    (dis : Disjoint F (scale p G)) : Can (F ∪ scale p G) (x+p*y) := by
  obtain ⟨A,a,ha⟩ := h
  obtain ⟨L,b,hb⟩ := k
  have sub : scale p L ⊆ scale p G := image_mono _ b
  have sep := Disjoint.mono a sub dis
  refine ⟨A ∪ scale p L,union_subset_union a sub,?_⟩
  rw [sum_union sep,ha,← hb,mul_sum]
  unfold scale
  rw [sum_image (fun l _ m _ e => Nat.eq_of_mul_eq_mul_left hp e)]

lemma Band.extend (h : Band F C T) (k : Band G C U)
    (hp : 0 < p) (hc : 0 < C) (hu : C ≤ U) (gap : C+C*p ≤ T+1)
    (dis : Disjoint F (scale p G)) : Band (F ∪ scale p G) C (T+p*U) := by
  intro t ht he
  by_cases e : t ≤ T
  · exact (h t ht e).up subset_union_left
  let v := min U ((t-C)/p)
  have hv : C ≤ v := le_min hu ((Nat.le_div_iff_mul_le hp).mpr (by omega))
  have hw : v ≤ U := min_le_left _ _
  have vp : v*p ≤ t-C :=
    (Nat.le_div_iff_mul_le hp).mp (min_le_right _ _)
  have vl : C+p*v ≤ t := by rw [mul_comm p];omega
  have vh : t ≤ T+p*v := by
    by_cases w : U ≤ (t-C)/p
    · simpa only [v,min_eq_left w] using he
    have g : t-C < (((t-C)/p)+1)*p :=
      (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    rw [Nat.add_mul,one_mul] at g
    have a : p ≤ C*p := Nat.le_mul_of_pos_left p hc
    rw [show v = (t-C)/p from min_eq_right (le_of_not_ge w),Nat.mul_comm p]
    omega
  have hf := (h (t-p*v) (by omega) (by omega)).sum_mul (k v hv hw) hp dis
  rwa [Nat.sub_add_cancel (by omega : p*v ≤ t)] at hf

lemma Band.prime_step {A : ℕ} (h : Band A.properDivisors C T)
    (k : Band B.properDivisors C U) (hba : B ∣ A) (hp : 0 < p) (hn : ¬p ∣ A)
    (hc : 0 < C) (hu : C ≤ U) (gap : C+C*p ≤ T+1) :
    Band (A*p).properDivisors C (T+p*U) := by
  have sep : Disjoint A.properDivisors (scale p B.properDivisors) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨j,_,rfl⟩ := mem_image.mp hj
    exact hn (dvd_trans (dvd_mul_right _ _) (Nat.mem_properDivisors.mp hi).1)
  intro t ht hi
  apply (h.extend k hp hc hu gap sep t ht hi).up
  intro i hi
  apply Nat.mem_properDivisors.mpr
  rcases mem_union.mp hi with hu'|hu'
  · obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hu'
    exact ⟨dvd_mul_of_dvd_left a _, b.trans_le (Nat.le_mul_of_pos_right _ hp)⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu'
  obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hj
  have ha := Nat.le_of_dvd (show 0 < A by
    by_contra! hz
    exact hn (by rw [show A = 0 by omega]; exact dvd_zero _)) hba
  rw [mul_comm p]
  exact ⟨mul_dvd_mul_right (a.trans hba) p,Nat.mul_lt_mul_of_pos_right (b.trans_le ha) hp⟩


variable {A H : ℕ}

def Rep (B p H : ℕ) := ∀ j, j < p → ∃ R : Finset ℕ,
    (∀ r ∈ R, r ∣ B ∧ ¬p ∣ r) ∧ (∑ r ∈ R, r) ≤ H ∧ (∑ r ∈ R, r) % p = j

lemma rep_checked (B p H : ℕ) (L : List ℕ) (f : ℕ → ℕ)
    (h : L.Nodup) (e : (L.all fun i => (B%i == 0) && (i%p != 0)) = true)
    (w : ((List.range p).all fun j =>
      (bits L).testBit (f j) && Nat.ble (f j) H && (f j%p == j)) = true) :
    Rep B p H := by
  intro j hj
  have a := List.all_eq_true.mp w _ (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true,Nat.ble_eq,beq_iff_eq] at a
  obtain ⟨R,u,v⟩ := bit_sum h a.1.1
  refine ⟨R,?_,by rw [v]; exact a.1.2,?_⟩
  · intro r hr
    have t := List.all_eq_true.mp e r (List.mem_toFinset.mp (u hr))
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at t
    exact ⟨Nat.dvd_of_mod_eq_zero t.1,fun d => t.2 (Nat.mod_eq_zero_of_dvd d)⟩
  · rw [v]
    exact a.2

lemma Band.reps (h : Band B.properDivisors C U) (hp : 0 < p)
    (hn : ¬p ∣ B) (hu : C+p ≤ U) : Rep B p (C+p) := by
  intro j hj
  let t := (j+p-(C%p))%p
  have hm : (C+t)%p = j := by
    have ht := Nat.mod_lt C hp
    rw [show t = (j+p-C%p)%p from rfl,Nat.add_mod_mod,← Nat.mod_add_mod,
      show C%p+(j+p-C%p) = j+p by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
  have ht : t < p := Nat.mod_lt _ hp
  obtain ⟨R,u,e⟩ := h (C+t) (by omega) (by omega)
  refine ⟨R,?_,by omega,by rwa [e]⟩
  intro r hr
  have hd := (Nat.mem_properDivisors.mp (u hr)).1
  exact ⟨hd, fun g => hn (g.trans hd)⟩

def Dense (C A : ℕ) := Band A.properDivisors C (A/2)

lemma Dense.step (h : Dense C A) (hp : 1 < p) (hb : B ∣ A) (r : Rep B p H)
    (ha : 0 < A) (gap : 2*(H+C*p) ≤ A) : Dense C (A*p) := by
  intro t ht he
  have sub : A.properDivisors ⊆ (A*p).properDivisors := by
    intro i hi
    obtain ⟨a,b⟩ := Nat.mem_properDivisors.mp hi
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left a _,
      b.trans_le (Nat.le_mul_of_pos_right _ (by omega))⟩
  by_cases small : t ≤ A/2
  · exact (h t ht small).up sub
  have pos : 0 < p := by omega
  obtain ⟨R,hR,hH,hm⟩ := r _ (Nat.mod_lt t pos)
  let u := ∑ i ∈ R,i
  have hu : u ≤ H := hH
  have hd : p ∣ t-u := Nat.dvd_of_mod_eq_zero (by
    have ht' : u%p = t%p := hm
    have h1 := Nat.mod_add_div t p
    have h2 := Nat.mod_add_div u p
    have le : u/p ≤ t/p := Nat.div_le_div_right (by omega)
    have hz : t-u = p*(t/p-u/p) := by
      rw [Nat.mul_sub]
      omega
    rw [hz, Nat.mul_mod_right])
  let v := (t-u)/p
  have ve : v*p = t-u := Nat.div_mul_cancel hd
  have vl : C ≤ v := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have vh : v ≤ A/2 := by
    have a : 2*v ≤ A := by
      by_contra! ha'
      have := Nat.mul_lt_mul_of_pos_right ha' pos
      rw [Nat.mul_assoc 2] at this
      omega
    omega
  have sep : Disjoint R (scale p A.properDivisors) := by
    rw [disjoint_left]
    rintro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact (hR _ hx).2 (dvd_mul_right _ _)
  have id : Can R u := ⟨R,Subset.rfl,rfl⟩
  have e := id.sum_mul (h v vl vh) pos sep
  rw [Nat.mul_comm p,ve,Nat.add_sub_of_le (by omega : u ≤ t)] at e
  apply e.up
  intro i hi
  apply Nat.mem_properDivisors.mpr
  rcases mem_union.mp hi with hi|hi
  · have hi' := (hR i hi).1.trans hb
    exact ⟨dvd_mul_of_dvd_left hi' _,(Nat.le_of_dvd ha hi').trans_lt
      (lt_mul_of_one_lt_right ha hp)⟩
  obtain ⟨a,hf,rfl⟩ := mem_image.mp hi
  obtain ⟨v,w⟩ := Nat.mem_properDivisors.mp hf
  rw [mul_comm p]
  exact ⟨mul_dvd_mul_right v _,Nat.mul_lt_mul_of_pos_right w pos⟩

lemma Dense.raise (h : Dense C A) (hp : 1 < p) (hb : B ∣ A) (r : Rep B p H)
    (ha : 0 < A) (gap : 2*(H+C*p) ≤ A) (e : ℕ) : Dense C (A*p^e) := by
  induction e with
  | zero => simpa
  | succ e ih =>
    rw [pow_succ,← mul_assoc]
    exact ih.step hp (dvd_mul_of_dvd_left hb _) r (Nat.mul_pos ha (by positivity))
      (gap.trans (Nat.le_mul_of_pos_right _ (by positivity)))


-- A kernel-checked search. Each stage carries the number and its divisor sum.
def geo (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geo p e * p + 1

def lim : ℕ := 10^21

def powers (F : ℕ → ℕ → Bool) (only : Bool) (scaleBy p s : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k+1, u, v =>
    if lim ≤ u * scaleBy then true
    else F u v && (only || powers F only scaleBy p s k (u*p) (v*p+s))

def lastPowers (C T q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, D =>
    if D*q < T then Nat.ble (C+D*q) T
    else if T+D ≤ D*q then true
    else lastPowers C T q k (D*q-T)

def checkLast (C p A T : ℕ) : Bool :=
  let D := 2*A-T
  if D = 0 then true
  else Nat.ble (8*C) D && Nat.ble (C-1) ((T-1)%D) &&
    (let q := T/D+1
     if q ≤ p then true else lastPowers C T q 16 D)

def checkP (C B S p : ℕ) : Bool :=
  if lim ≤ B*p*p then true
  else powers (checkLast C p) false p p S 22 (B*p) (S*(p+1))


-- Screening out multiples of the primes through 19 keeps most intervals small.
def screen (F : ℕ → Bool) (K n : ℕ) : Bool :=
  (List.range (n/125+1)).all fun i => (List.range (min n 125)).all fun j =>
    let off := i*125+j
    let v := K+off
    if n ≤ off then true
    else if Nat.gcd v 9699690 == 1 then F v else true

def two (C K B S : ℕ) : Bool :=
  if 2*B ≤ S then true
  else
    let L := min ((2*B+S)/(2*B-S)) (Nat.sqrt ((lim-1)/B))
    Nat.ble (2*(C+L+C*L)) B && screen (checkP C B S) K (L+1-K)

def rootCap (k B : ℕ) := 2^(((lim-1)/B).log2/k+1)

def scan (C : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, K,B,S => two C K B S
  | r+1,K,B,S =>
    if 2*B ≤ S then true
    else
      let L := min ((2*B*(r+3))/(2*B-S)) (rootCap (r+3) B)
      Nat.ble (2*(C+L+C*L)) B &&
        screen (fun p => powers (scan C r (p+2)) false ((p+2)^(r+2)) p S 22 (B*p) (S*(p+1)))
          K (L+1-K)

abbrev Slot := ℕ × ℕ × Bool

def slots (C K z : ℕ) : List Slot → ℕ → ℕ → Bool
  | [], B, S => scan C z K B S
  | (p,e,same)::l, B,S =>
    powers (slots C K z l) same (K^(z+2)) p S 46 (B*p^e) (S*geo p e)


variable {u v r k e a b M L : ℕ}

lemma geo_pos (p : ℕ) (e : ℕ) : 0 < geo p e := by
  cases e <;> simp [geo]

lemma geo_id (p e : ℕ) : geo p e * p + 1 = geo p e + p^e*p := by
  induction e with
  | zero => simp [geo, Nat.add_comm]
  | succ e ih =>
    rw [geo,pow_succ]
    linarith only [congrArg (fun x => x*p) ih]

lemma sigma_pow (hp : Nat.Prime p) (e : ℕ) :
    ∑ d ∈ (p^e).divisors, d = geo p e := by
  rw [← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp [geo]
  | succ j ih => rw [sum_range_succ,ih,geo,geo_id,pow_succ]

lemma sigma_mul (hp : Nat.Prime p) (co : A.Coprime p)
    (sum : ∑ d ∈ A.divisors, d = T) (e : ℕ) :
    ∑ d ∈ (A*p^e).divisors, d = T*geo p e := by
  rw [(co.pow_right e).sum_divisors_mul,sum,sigma_pow hp]

lemma geo_lt (p : ℕ) (e : ℕ) : geo p e * p < geo p e + p^e*p := by
  have := geo_id p e
  omega

lemma pick_pow {F : ℕ → ℕ → Bool} {same : Bool} (hp : 0 < p)
    (h : powers F same M p S k (B*p^r) (S*geo p r) = true)
    (hle : r ≤ e) (he : same = true → r = e) (hb : B*p^e*M < lim) :
    F (B*p^e) (S*geo p e) = true := by
  induction k generalizing r with
  | zero => simp [powers] at h
  | succ k ih =>
    have lo := (Nat.mul_le_mul_right M (Nat.mul_le_mul_left B (Nat.pow_le_pow_right hp hle))).trans_lt hb
    rw [powers,if_neg (not_le.mpr lo),Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hle with x|x
    · exact x ▸ h.1
    have hs : same = false := Bool.eq_false_iff.mpr (fun hs => x.ne (he hs))
    have hw := h.2
    simp only [hs,Bool.false_or] at hw
    apply ih (r:=r+1) _ x (fun h => by simp_all)
    rw [pow_succ,geo,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,← Nat.mul_assoc]
    rwa [hs]

lemma pick_slot {z : ℕ} {same : Bool} {l : List Slot} (hp : 0 < p)
    (h : slots C K z ((p,r,same)::l) B S = true)
    (hle : r ≤ e) (he : same = true → r=e) (hb : B*p^e*(K^(z+2)) < lim) :
    slots C K z l (B*p^e) (S*geo p e) = true := by
  rw [slots] at h
  exact pick_pow hp h hle he hb


lemma wheel (hp : p.Prime) (h : 20 ≤ p) : Nat.gcd p 9699690 = 1 := by
  have hh (x : ℕ) (hx : 0 < x) (hl : x ≤ 19) : Nat.Coprime p x :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hx (by omega))
  rw [show 9699690 = 2*3*5*7*11*13*17*19 by decide]
  apply Nat.Coprime.gcd_eq_one
  simp only [Nat.coprime_mul_iff_right]
  repeat' (first | apply And.intro | exact hh _ (by decide) (by decide))

lemma screened {F : ℕ → Bool} (ht : screen F K L = true) (hk : K ≤ p)
    (hl : p < K+L) (hp : p.Prime) (hp' : 20 ≤ p) : F p = true := by
  have hh : (p-K)/125 < L/125+1 := by omega
  have h' : (p-K)%125 < min L 125 := by omega
  have a := List.all_eq_true.mp ht _ (List.mem_range.mpr hh)
  have b := List.all_eq_true.mp a _ (List.mem_range.mpr h')
  have x : (p-K)/125*125+(p-K)%125 = p-K := by omega
  simpa only [x,if_neg (by omega : ¬L ≤ p-K),Nat.add_sub_of_le hk,wheel hp hp',beq_self_eq_true,if_true] using b

lemma rootCap_le (hb : 0 < B) (hk : 0 < k) (hx : B*p^k < lim) :
    p ≤ rootCap k B := by
  have le : p^k ≤ (lim-1)/B :=
    (Nat.le_div_iff_mul_le hb).mpr (by rw [mul_comm];exact Nat.le_sub_one_of_lt hx)
  let z := ((lim-1)/B).log2
  have ht : z < (z/k+1)*k :=
    (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  have u : p^k < (2^(z/k+1))^k := by
    rw [← pow_mul]
    exact le.trans_lt (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) ht))
  exact ((Nat.pow_lt_pow_iff_left hk.ne').mp u).le


variable {E : ℕ}

-- Deficiencies along the last prime power, ending with a positive excess.
def Falls (T q E : ℕ) : ℕ → ℕ → Prop
  | 0,_ => False
  | k+1,D => D*q+E = T ∨ (T < D*q ∧ Falls T q E k (D*q-T))

lemma falls_of {i : ℕ} (hb : 0 < b)
    (hv : 2*(A*q^(i+b))+E = T*geo q (i+b))
    (hd : ∀ j, j < i+b → T*geo q j < 2*(A*q^j)) :
    Falls T q E b (2*(A*q^i)-T*geo q i) := by
  induction b generalizing i with
  | zero =>
    exact (Nat.not_lt_zero _ hb).elim
  | succ k ih =>
    have hj := hd i (by omega)
    have mul : (2*(A*q^i)-T*geo q i)*q + T*geo q i*q = 2*(A*q^i)*q := by
      rw [Nat.sub_mul,Nat.sub_add_cancel (Nat.mul_le_mul_right q hj.le)]
    rw [Falls]
    by_cases hk : k=0
    · subst k
      left
      simp only [Nat.zero_add] at hv
      rw [pow_succ,geo] at hv
      linarith only [hv,mul]
    right
    have hp := hd (i+1) (by omega)
    rw [pow_succ,geo] at hp
    have fl : T < (2*(A*q^i)-T*geo q i)*q := by linarith only [hp,mul]
    refine ⟨fl,?_⟩
    have hh : i+1+k = i+(k+1) := by omega
    have h := ih (i:=i+1) (by omega) (by rwa [hh]) (by rwa [hh])
    have hD : 2*(A*q^(i+1))-T*geo q (i+1) = (2*(A*q^i)-T*geo q i)*q-T := by
      rw [pow_succ,geo,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc T,
        ← Nat.mul_assoc A,← Nat.mul_assoc 2]
      omega
    rwa [hD] at h

lemma shrinks (_hq : 1 < q) (he : 0 < E) (h : Falls T q E b D) :
    D*q < T+D := by
  induction b generalizing D with
  | zero => exact False.elim h
  | succ k ih =>
    rw [Falls] at h
    rcases h with h|⟨ht,f⟩
    · omega
    have hl := ih f
    by_contra! hn
    have hv : D ≤ D*q-T := by omega
    have := Nat.mul_le_mul_right q hv
    omega

lemma read_last (hq : 1 < q) (he : 0 < E) (h : Falls T q E b D)
    (w : lastPowers C T q k D = true) : C ≤ E := by
  induction k generalizing D b with
  | zero => simp [lastPowers] at w
  | succ k ih =>
    have lt := shrinks hq he h
    rw [lastPowers] at w
    cases b with
    | zero => exact False.elim h
    | succ b =>
      rw [Falls] at h
      rcases h with h|⟨ht,f⟩
      · rw [if_pos (by omega : D*q < T),Nat.ble_eq] at w
        omega
      rw [if_neg (not_lt.mpr ht.le),if_neg (not_le.mpr lt)] at w
      exact ih f w

lemma last_bound (hpq : p < q) (hq : 1 < q) (he : 0 < E)
    (h : Falls T q E b D) (hd : 0 < D)
    (w : checkLast C p A T = true) (eq : D = 2*A-T) :
    8*C ≤ D ∧ C ≤ E ∧ E ≤ T := by
  have lt := shrinks hq he h
  unfold checkLast at w
  dsimp only at w
  rw [← eq,if_neg hd.ne',Bool.and_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at w
  refine ⟨w.1.1,?_,?_⟩
  · cases b with
    | zero => exact False.elim h
    | succ b =>
      have h' := h
      rw [Falls] at h'
      rcases h' with h'|⟨ht,_⟩
      · have hr := w.1.2
        have hx : E-1+D*q = T-1 := by omega
        rw [← hx,Nat.add_mul_mod_self_left] at hr
        have := Nat.mod_le (E-1) D
        omega
      · have sub : (q-1)*D ≤ T := by
          rw [Nat.sub_mul,one_mul,Nat.mul_comm q]
          omega
        have hdq := Nat.div_eq_of_lt_le sub (by rw [Nat.sub_add_cancel (by omega : 1 ≤ q),Nat.mul_comm];exact ht)
        have hx : T/D+1=q := by omega
        have cert := w.2
        rw [hx,if_neg (not_le.mpr hpq)] at cert
        exact read_last hq he h cert
  · clear w eq hd lt
    induction b generalizing D with
    | zero => exact False.elim h
    | succ k ih =>
      rw [Falls] at h
      rcases h with h|⟨ht,f⟩
      · omega
      exact ih f


lemma geo_ge (p a : ℕ) : p^a ≤ geo p a := by
  induction a with
  | zero => simp [geo]
  | succ a ih =>
    rw [geo,pow_succ]
    exact (Nat.mul_le_mul_right p ih).trans (by omega)

lemma p_range (hp : 1 < p) (ha : 0 < a)
    (eqa : A = B*p^a) (eqt : T = S*geo p a)
    (ht : T < 2*A) (hm : A*p < lim) (hs : (2*A-T)*p < T) :
    S < 2*B ∧ p ≤ min ((2*B+S)/(2*B-S)) (Nat.sqrt ((lim-1)/B)) := by
  have ds : S < 2*B := by
    apply Nat.lt_of_mul_lt_mul_right (a:=p^a)
    have h := Nat.mul_le_mul_left S (geo_ge p a)
    rw [eqa,eqt,← Nat.mul_assoc] at ht
    exact h.trans_lt ht
  have da := Nat.sub_add_cancel (Nat.mul_le_mul_right p ht.le)
  rw [Nat.sub_mul] at hs
  have sp : 2*A*p < T*(p+1) := by rw [Nat.mul_add,Nat.mul_one];omega
  have gt : T*(p-1) ≤ S*p^a*p := by
    rw [eqt,mul_assoc S,Nat.mul_sub,Nat.mul_one,mul_assoc S]
    exact Nat.mul_le_mul_left S (by have := geo_id p a; omega)
  have hu : 2*A*p*(p-1) < S*p^a*p*(p+1) := by
    apply (Nat.mul_lt_mul_of_pos_right sp (by omega : 0 < p-1)).trans_le
    rw [Nat.mul_right_comm T]
    exact Nat.mul_le_mul_right _ gt
  have hu' : 2*B*(p-1) < S*(p+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=p^a*p)
    rw [eqa] at hu
    linarith only [hu]
  refine ⟨ds,le_min ?_ ?_⟩
  · apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt ds)).mpr
    rw [mul_comm p,Nat.sub_mul]
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_add,Nat.mul_one] at hu'
    omega
  · have bp : 0 < B := by omega
    rw [Nat.le_sqrt,Nat.le_div_iff_mul_le bp,mul_comm _ B,← Nat.mul_assoc]
    have le : p ≤ p^a := by simpa using Nat.pow_le_pow_right (by omega : 0 < p) ha
    rw [eqa] at hm
    exact Nat.le_sub_one_of_lt ((Nat.mul_le_mul_right p (Nat.mul_le_mul_left B le)).trans_lt hm)

lemma read_two (h : two C K B S = true) (prime : p.Prime) (hp20 : 20 ≤ p) (pq : p < q) (hk : K ≤ p)
    (ha : 0 < a) (hb : 0 < b) (eqa : A = B*p^a) (eqt : T = S*geo p a)
    (hm : A*q^b < lim) (ht : T < 2*A) (he : 0 < E) (hf : Falls T q E b (2*A-T)) :
    2*(C+p+C*p) ≤ B ∧ 8*C ≤ 2*A-T ∧ C ≤ E ∧ E ≤ T := by
  have hp := prime.one_lt
  have hq : 1 < q := by omega
  have hs := shrinks hq he hf
  have su := Nat.mul_le_mul_left (2*A-T) pq
  rw [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one] at su
  have hy : p ≤ q^b := pq.le.trans (by simpa using Nat.pow_le_pow_right (by omega : 0<q) hb)
  have hl := (Nat.mul_le_mul_left A hy).trans_lt hm
  obtain ⟨ds,up⟩ := p_range hp ha eqa eqt ht hl (by omega)
  unfold two at h
  rw [if_neg (not_le.mpr ds)] at h
  dsimp only at h
  rw [Bool.and_eq_true,Nat.ble_eq] at h
  have ck := screened h.2 hk (by omega) prime hp20
  have le : p ≤ p^a := by simpa using Nat.pow_le_pow_right (by omega : 0<p) ha
  rw [eqa] at hl
  have hl' := (Nat.mul_le_mul_right p (Nat.mul_le_mul_left B le)).trans_lt hl
  rw [checkP,if_neg (not_le.mpr hl')] at ck
  have chk : powers (checkLast C p) false p p S 22 (B*p^1) (S*geo p 1) = true := by
    simpa only [pow_one, geo, one_mul] using ck
  have m := pick_pow (by omega : 0 < p) chk ha (by simp) hl
  rw [← eqa,← eqt] at m
  exact ⟨le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.add_le_add_left up C)
    (Nat.mul_le_mul_left C up))) h.1,last_bound pq hq he hf (by omega) m rfl⟩


lemma deficient {n : ℕ} (h : n.Deficient) :
    ∑ i ∈ n.divisors, i < 2*n := by
  unfold Nat.Deficient at h
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma finish {n : ℕ} (h : n.Weird) (hn : 0 < n)
    (e : 2*n+E = ∑ i ∈ n.divisors, i)
    (s : Can n.properDivisors E) : False := by
  obtain ⟨F,hf,eq⟩ := s
  apply h.2
  refine ⟨hn,n.properDivisors \ F,sdiff_subset,?_⟩
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at e
  have := sum_sdiff (f:=fun i => i) hf
  omega

lemma cover (ha : 2 ≤ A) (h : Dense C A) (hc : 0 < C)
    (hq : q.Prime) (k : 5 ≤ q) (hb : 0 < b) (co : A.Coprime q)
    (ht : T < 2*A) (he : 0 < E) (hf : Falls T q E b (2*A-T))
    (bd : 8*C ≤ 2*A-T) (le : C ≤ E) (ue : E ≤ T) :
    Can (A*q^b).properDivisors E := by
  have hs := shrinks hq.one_lt he hf
  have ds := Nat.sub_add_cancel ht.le
  have v := Nat.mul_le_mul_right q bd
  rw [Nat.mul_assoc 8] at v
  have w : C ≤ C*q := Nat.le_mul_of_pos_right C hq.pos
  have g := Band.prime_step h h (dvd_refl _) hq.pos
    (hq.coprime_iff_not_dvd.mp co.symm) hc (by omega) (by omega)
  have h₁ : 2 ≤ A/2+1 := by omega
  have h₂ := Nat.mul_le_mul_right (A/2) k
  have hv : E ≤ A/2 + q*(A/2) := by omega
  apply (g _ le hv).up
  have d : A*q ∣ A*q^b := mul_dvd_mul_left A (dvd_pow_self q hb.ne')
  intro i hi
  obtain ⟨u,j⟩ := Nat.mem_properDivisors.mp hi
  exact Nat.mem_properDivisors.mpr
    ⟨u.trans d,j.trans_le (Nat.le_of_dvd (by positivity) d)⟩

lemma solve (hp : Nat.Prime p) (hq : Nat.Prime q) (k : 20 ≤ p)
    (hk : K ≤ p) (pq : p < q) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < C) (b0 : 0 < B)
    (co : B.Coprime p) (co' : B.Coprime q)
    (sum : ∑ d ∈ B.divisors,d = S) (dense : Dense C B)
    (calcOK : two C K B S = true)
    (hm : B*p^a*q^b < lim)
    (w : (B*p^a*q^b).Weird)
    (md : ∀ d ∈ (B*p^a*q^b).properDivisors, d.Deficient) : False := by
  let A := B*p^a
  let T := S*geo p a
  have sa : ∑ d ∈ A.divisors, d = T := sigma_mul hp co sum a
  have cop : A.Coprime q :=
    co'.mul_left (((Nat.coprime_primes hp hq).mpr pq.ne).pow_left _)
  have sq := sigma_mul hq cop sa b
  have ad : 0 < A := Nat.mul_pos b0 (Nat.pow_pos hp.pos)
  have hd : ∀ j, j < b → T*geo q j < 2*(A*q^j) := by
    intro j hj
    have m : A*q^j ∈ (A*q^b).properDivisors :=
      Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left _ (Nat.pow_dvd_pow q hj.le),
        Nat.mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hq.one_lt hj) ad⟩
    rw [← sigma_mul hq cop sa j]
    exact deficient (md _ m)
  have ht : T < 2*A := by simpa [geo] using hd 0 hb
  have hw : 2*(A*q^b) < T*geo q b := (Nat.abundant_iff_sum_divisors.mp w.1).trans_eq sq
  let E := T*geo q b - 2*(A*q^b)
  have ep : 0 < E := Nat.sub_pos_of_lt hw
  have ee : 2*(A*q^b)+E = T*geo q b := Nat.add_sub_of_le hw.le
  have hf : Falls T q E b (2*A-T) := by
    have u := falls_of (i:=0) (A:=A) (q:=q) (T:=T) (E:=E) hb
      (by simpa only [zero_add] using ee) (by simpa only [zero_add] using hd)
    simpa only [pow_zero,geo,mul_one] using u
  obtain ⟨gap,bd,lo,hi⟩ := read_two calcOK hp k pq hk ha hb
    (show A = B*p^a from rfl) (show T = S*geo p a from rfl) hm ht ep hf
  have r := Band.reps dense hp.pos (hp.coprime_iff_not_dvd.mp co.symm) (by omega)
  have hA : Dense C A := dense.raise hp.one_lt (dvd_refl B) r b0 gap a
  have h₂ : 2 ≤ A := by
    have v : B ≤ A := Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.pos)
    omega
  exact finish w (Nat.mul_pos ad (Nat.pow_pos hq.pos)) (ee.trans sq.symm)
    (cover h₂ hA hc hq (by omega) hb cop ht ep hf bd lo hi)



abbrev Pairs := List (ℕ × ℕ)
def value (l : Pairs) := (l.map fun (p,a) => p^a).prod

def Tail (K : ℕ) (l : Pairs) : Prop :=
  l.foldr (fun x rest cutoff =>
    cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
    (fun _ : ℕ => True) K

def Separate (B : ℕ) (l : Pairs) : Prop := ∀ t ∈ l, B.Coprime t.1

variable {l : Pairs}

lemma Tail.min' (h : Tail K l) : ∀ t ∈ l, K ≤ t.1 := by
  induction l generalizing K with
  | nil => simp
  | cons z l ih =>
    obtain ⟨hk,_,_,_,_,rest⟩ := h
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact hk
    · exact (hk.trans (Nat.le_add_right _ 2)).trans (ih rest _ ht)

lemma Separate.step (c : Separate B ((p,a)::l)) (h : Tail (p+2) l)
    (hp : Nat.Prime p) : Separate (B*p^a) l := by
  intro t ht
  have h1 := h.min' _ ht
  have h2 : Nat.Coprime t.1 p := by
    have ht' : t.1.Prime := by
      have prime (l : Pairs) (K : ℕ) (h : Tail K l) : ∀ t ∈ l, Nat.Prime t.1 := by
        induction l generalizing K with
        | nil => simp
        | cons z l ih =>
          obtain ⟨_,_,hz,_,_,ht⟩ := h
          intro r hr
          rcases List.mem_cons.mp hr with rfl|hr
          · exact hz
          · exact ih _ ht _ hr
      exact prime l _ h t ht
    exact (Nat.coprime_primes ht' hp).mpr (by omega)
  exact (c t (List.mem_cons_of_mem _ ht)).mul_left (h2.symm.pow_left _)

lemma Tail.lower (h : Tail K l) : K^l.length ≤ value l := by
  induction l generalizing K with
  | nil => simp [value]
  | cons z l ih =>
    obtain ⟨p,a⟩ := z
    change K ≤ p ∧ 2 < p ∧ p.Prime ∧ Odd p ∧ 0 < a ∧ Tail (p+2) l at h
    obtain ⟨hk,_,hp,_,ha,r⟩ := h
    rw [List.length_cons,pow_succ']
    have h' : p ≤ p^a := by simpa using Nat.pow_le_pow_right hp.pos ha
    exact Nat.mul_le_mul (hk.trans h') ((Nat.pow_le_pow_left (show K ≤ p+2 by omega) _).trans (ih r))

-- If the product is abundant then its next prime p satisfies
-- (2B-σ(B))*p ≤ 2B times the number of still missing primes.
lemma drop_factor (hp : 0 < p) (eq : A = B*p^a) (et : T = S*geo p a)
    (ih : (2*A-T)*p ≤ 2*A*r) : (2*B-S)*p ≤ 2*B*(r+1) := by
  by_cases hs : 2*B ≤ S
  · simp [Nat.sub_eq_zero_of_le hs]
  have e : (2*B-S)*p*p^a + S + T*p = 2*A*p + T := by
    rw [eq,et]
    have v := congrArg (fun z => z*p*p^a) (Nat.sub_add_cancel (by omega : S ≤ 2*B))
    have g := congrArg (fun z => S*z) (geo_id p a)
    linarith only [v,g]
  have m : (2*B-S)*p*p^a ≤ 2*A*r+2*A := by
    rcases le_total T (2*A) with h|h
    · have h' := congrArg (fun x => x*p) (Nat.sub_add_cancel h)
      linarith only [h,h',ih,e, Nat.zero_le S]
    · have h' : T-2*A ≤ (T-2*A)*p := Nat.le_mul_of_pos_right _ hp
      have u := congrArg (fun x => x*p) (Nat.sub_add_cancel h)
      have v := Nat.sub_add_cancel h
      linarith only [v,u,h',e,Nat.zero_le S,Nat.zero_le (2*A*r)]
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=a) hp)
  rw [eq] at m
  linarith only [m]

lemma budget (hk : 0 < K) (hs : ∑ d ∈ B.divisors, d = S)
    (h : Tail K l) (c : Separate B l) (hw : (B*value l).Abundant) :
    (2*B-S)*K ≤ 2*B*l.length := by
  induction l generalizing K B S with
  | nil =>
    simp [value,Nat.abundant_iff_sum_divisors,hs] at hw
    simp [Nat.sub_eq_zero_of_le hw.le]
  | cons z l ih =>
    obtain ⟨p,a⟩ := z
    change K ≤ p ∧ 2 < p ∧ p.Prime ∧ Odd p ∧ 0 < a ∧ Tail (p+2) l at h
    obtain ⟨le,_,hp,_,ha,r⟩ := h
    change (B*(p^a*value l)).Abundant at hw
    rw [← Nat.mul_assoc] at hw
    have cop : B.Coprime p := c _ List.mem_cons_self
    have h := ih (by omega : 0 < p+2) (sigma_mul hp cop hs a) r (c.step r hp) hw
    rw [List.length_cons]
    exact (Nat.mul_le_mul_left _ le).trans
      (drop_factor hp.pos (a:=a) rfl rfl ((Nat.mul_le_mul_left _ (Nat.le_add_right p 2)).trans h))



lemma remainder {r : ℕ} (hk : 20 ≤ K) (hc : 0 < C) (hb : 0 < B)
    (h : Tail K l) (hc' : Separate B l) (hl : l.length = r+2)
    (hs : ∑ d ∈ B.divisors,d = S) (de : Dense C B)
    (ck : scan C r K B S = true)
    (lim' : B * value l < lim)
    (hw : (B * value l).Weird)
    (defic : ∀ d ∈ (B*value l).properDivisors, d.Deficient) : False := by
  induction r generalizing l B S K with
  | zero =>
    obtain ⟨⟨p,a⟩,⟨q,b⟩,rfl⟩ := List.length_eq_two.mp hl
    change K ≤ p ∧ 2 < p ∧ p.Prime ∧ Odd p ∧ 0 < a ∧
      p+2 ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < b ∧ True at h
    obtain ⟨kp,_,hp,_,ha,pq,_,hq,_,hb',_⟩ := h
    have cp : B.Coprime p := hc' (p,a) (by simp)
    have cq : B.Coprime q := hc' (q,b) (by simp)
    simp only [value,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      Nat.mul_one,← Nat.mul_assoc] at lim' hw defic
    exact solve hp hq (by omega) kp (by omega) ha hb' hc hb cp cq hs de ck lim' hw defic
  | succ r ih =>
    cases l with
    | nil => simp at hl
    | cons z tl =>
      obtain ⟨p,a⟩ := z
      change K ≤ p ∧ 2 < p ∧ p.Prime ∧ Odd p ∧ 0 < a ∧ Tail (p+2) tl at h
      obtain ⟨kp,pp,hp,op,ha,tail⟩ := h
      have tr : tl.length = r+2 := by rw [List.length_cons] at hl; omega
      have hpa : p ≤ p^a := by simpa using Nat.pow_le_pow_right hp.pos ha
      have ht := tail.lower
      rw [tr] at ht
      have sub : p^(r+3) ≤ value ((p,a)::tl) := by
        rw [pow_succ']
        exact Nat.mul_le_mul hpa ((Nat.pow_le_pow_left (Nat.le_add_right p 2) _).trans ht)
      have gt : 1 < value ((p,a)::tl) :=
        lt_of_lt_of_le (one_lt_pow₀ hp.one_lt (by omega : r+3 ≠ 0)) sub
      have df := deficient (defic B (Nat.mem_properDivisors.mpr
        ⟨dvd_mul_right _ _,lt_mul_of_one_lt_right hb gt⟩))
      rw [hs] at df
      have bud := budget (K:=p) (l:=(p,a)::tl) hp.pos hs
        ⟨le_rfl,pp,hp,op,ha,tail⟩ hc' hw.1
      rw [List.length_cons,tr] at bud
      have cmp : p ≤ min (2*B*(r+3)/(2*B-S)) (rootCap (r+3) B) := by
        refine le_min ?_ (rootCap_le hb (by omega) ((Nat.mul_le_mul_left _ sub).trans_lt lim'))
        exact (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt df)).mpr (by rw [mul_comm]; exact bud)
      rw [scan,if_neg (not_le.mpr df)] at ck
      dsimp only at ck
      rw [Bool.and_eq_true,Nat.ble_eq] at ck
      have gap : 2*(C+p+C*p) ≤ B :=
        (Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.add_le_add_left cmp C)
          (Nat.mul_le_mul_left C cmp))).trans ck.1
      have cp : B.Coprime p := hc' _ List.mem_cons_self
      have rep := Band.reps de hp.pos (hp.coprime_iff_not_dvd.mp cp.symm) (by omega)
      have nextD := de.raise hp.one_lt (dvd_refl B) rep hb gap a
      have ph := screened ck.2 kp (by omega) hp (by omega)
      have ph' : powers (scan C r (p+2)) false ((p+2)^(r+2)) p S 22
          (B*p^1) (S*geo p 1) = true := by simpa only [pow_one,geo,one_mul] using ph
      have eq : B*value ((p,a)::tl) = B*p^a*value tl := Nat.mul_assoc _ _ _ |>.symm
      rw [eq] at hw defic lim'
      have sel := pick_pow hp.pos ph' ha (by simp) ((Nat.mul_le_mul_left _ ht).trans_lt lim')
      exact ih (by omega : 20 ≤ p+2) (Nat.mul_pos hb (Nat.pow_pos hp.pos)) tail
        (hc'.step tail hp) tr (sigma_mul hp cp hs a) nextD sel lim' hw defic


def small : List ℕ := [1, 3, 7, 9, 11, 19, 21]
def middle : List ℕ := [27, 33, 57, 61, 63, 77, 99, 133, 171, 183, 189, 209, 231, 297, 399, 427, 513, 549, 627, 671, 693, 1159, 1197, 1281, 1463, 1647, 1881, 2013, 2079, 3477, 3591, 3843, 4389, 4697, 5643, 6039, 8113, 10431, 11529, 12749, 13167, 14091, 18117, 24339, 31293, 38247, 39501, 42273, 73017, 89243, 114741, 126819, 219051, 267729, 344223, 803187]

set_option maxHeartbeats 1600000 in
lemma start : Dense 7 2409561 :=
  checked small middle 7 (2409561/2) 58 2409561 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

lemma factor (p e t : ℕ) (hle : e ≤ t) : p^t = p^e * p^(t-e) := by
  rw [← pow_add,Nat.add_sub_of_le hle]

lemma cp {p q : ℕ} (e : ℕ) (hq : Nat.Prime q) (hp : 0 < p)
    (lt : p < q) : Nat.Coprime (p^e) q :=
  (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp lt)).symm.pow_left e

lemma lift_dense {p h B A C : ℕ} (s : Dense C A) (hp : 1 < p)
    (b : B ∣ A) (r : Rep B p h) (a : 0 < A) (gap : 2*(h+C*p) ≤ B) (e : ℕ) :
    Dense C (A*p^e) ∧ B ∣ A*p^e ∧ 0 < A*p^e :=
  ⟨s.raise hp b r a (gap.trans (Nat.le_of_dvd a b)) e,dvd_mul_of_dvd_left b _,
   Nat.mul_pos a (Nat.pow_pos (by omega))⟩


lemma res11 : Rep 2409561 11 17 :=
  rep_checked 2409561 11 17 [1, 3, 7, 9] (fun i => ([0, 1, 13, 3, 4, 16, 17, 7, 8, 9, 10] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 2409561 19 25 :=
  rep_checked 2409561 19 25 [1, 3, 7, 9, 11, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res61 : Rep 2409561 61 67 :=
  rep_checked 2409561 61 67 [1, 3, 7, 9, 11, 19, 21, 27] (fun i => ([0, 1, 63, 3, 4, 66, 67, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
-- Divide the finite check at exponent boundaries to limit kernel memory.
lemma unchanged {F : ℕ → ℕ → Bool} (h : F u v = true) :
    powers F true M p S (k+1) u v = true := by
  rw [powers]
  split <;> simp [h]

lemma next_exp {F : ℕ → ℕ → Bool} (h : F u v = true)
    (r : powers F false M p S k (u*p) (v*p+S) = true) :
    powers F false M p S (k+1) u v = true := by
  rw [powers]
  split <;> simp [h,r]

lemma max_exp {F : ℕ → ℕ → Bool} (r : lim ≤ u*M) :
    powers F false M p S (k+1) u v = true := by
  rw [powers,if_pos r]

-- The interval checks can be proved in blocks, keeping each reduction small.
lemma in_window {F : ℕ → Bool} (h : screen F K L = true) (lo : K ≤ p)
    (hi : p < K+L) (g : Nat.gcd p 9699690 = 1) : F p = true := by
  have a : (p-K)/125 < L/125+1 := by omega
  have b : (p-K)%125 < min L 125 := by omega
  have v := List.all_eq_true.mp h _ (List.mem_range.mpr a)
  have w := List.all_eq_true.mp v _ (List.mem_range.mpr b)
  have e : (p-K)/125*125+(p-K)%125 = p-K := by omega
  simpa only [e,if_neg (by omega : ¬ L ≤ p-K),Nat.add_sub_of_le lo,g,beq_self_eq_true,if_true] using w

lemma window {F : ℕ → Bool} (h : ∀ p, K ≤ p → p < K+L →
    Nat.gcd p 9699690 = 1 → F p = true) : screen F K L = true := by
  unfold screen
  refine List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => ?_
  dsimp only
  split
  · rfl
  split
  · exact h _ (by omega) (by omega) (by simpa only [beq_iff_eq] using ‹(_ == (1:ℕ)) = true›)
  · rfl

lemma window_cat {F : ℕ → Bool} {m n : ℕ} (a : screen F K m = true)
    (b : screen F (K+m) n = true) : screen F K (m+n) = true := by
  apply window
  intro p u v g
  by_cases z : p < K+m
  · exact in_window a u z g
  · exact in_window b (le_of_not_gt z) (by omega) g

lemma window_one {F : ℕ → Bool} (h : F K = true) : screen F K 1 = true := by
  apply window
  intro p u v _
  rwa [show p=K by omega]

def nextPrime (C r B S p : ℕ) : Bool :=
  powers (scan C r (p+2)) false ((p+2)^(r+2)) p S 22 (B*p) (S*(p+1))

lemma pair_cert (h : S < 2*B)
    (hu : min ((2*B+S)/(2*B-S)) (Nat.sqrt ((lim-1)/B)) = L)
    (hgap : 2*(C+L+C*L) ≤ B)
    (hcheck : screen (checkP C B S) K (L+1-K) = true) : scan C 0 K B S = true := by
  rw [scan,two,if_neg (not_le.mpr h),hu]
  dsimp only
  rw [Bool.and_eq_true,Nat.ble_eq]
  exact ⟨hgap,hcheck⟩

lemma many_cert (h : S < 2*B)
    (hu : min ((2*B*(r+3))/(2*B-S)) (rootCap (r+3) B) = L)
    (hgap : 2*(C+L+C*L) ≤ B)
    (hcheck : screen (nextPrime C r B S) K (L+1-K) = true) :
    scan C (r+1) K B S = true := by
  rw [scan,if_neg (not_le.mpr h),hu]
  dsimp only
  rw [Bool.and_eq_true,Nat.ble_eq]
  exact ⟨hgap,hcheck⟩


set_option maxHeartbeats 6400000 in
lemma block5 : slots 7 105 1 [] 2409561 4761600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 7 105 1 [] 146983221 290534400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 7 105 1 [] 8965976481 17722675200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 7 105 1 [] 546924565341 1081083264000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 7 105 1 [] 33362398485801 65946079180800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 7 105 1 [(61,1,false)] 39501 76800 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block6 ?_
  refine next_exp block7 ?_
  refine next_exp block8 ?_
  refine next_exp block9 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row12 : screen (nextPrime 7 0 45781659 90708480) 105 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row13 : screen (nextPrime 7 0 45781659 90708480) 109 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row14 : screen (nextPrime 7 0 45781659 90708480) 113 54 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row15 : screen (nextPrime 7 0 45781659 90708480) 167 155 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 7 105 1 [] 45781659 90708480 = true := by
  rw [slots]
  exact many_cert (L:=321) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=8) (n:=209) (window_cat (m:=4) (n:=4) row12 row13) (window_cat (m:=54) (n:=155) row14 row15))

set_option maxHeartbeats 6400000 in
lemma row17 : screen (nextPrime 7 0 2792681199 5534680320) 105 94 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row18 : screen (nextPrime 7 0 2792681199 5534680320) 199 132 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 7 105 1 [] 2792681199 5534680320 = true := by
  rw [slots]
  exact many_cert (L:=330) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=94) (n:=132) row17 row18)

set_option maxHeartbeats 6400000 in
lemma block19 : slots 7 105 1 [] 170353553139 337616962560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 7 105 1 [] 10391566741479 20594636179200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block21 : slots 7 105 1 [] 633885571230219 1256272808394240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 7 105 1 [(61,1,false)] 750519 1463040 = true := by
  rw [slots]
  refine next_exp block11 ?_
  refine next_exp block16 ?_
  refine next_exp block19 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row24 : screen (nextPrime 7 0 869851521 1723699200) 105 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row25 : screen (nextPrime 7 0 869851521 1723699200) 113 80 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row26 : screen (nextPrime 7 0 869851521 1723699200) 193 134 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 7 105 1 [] 869851521 1723699200 = true := by
  rw [slots]
  exact many_cert (L:=326) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=8) (n:=214) row24 (window_cat (m:=80) (n:=134) row25 row26))

set_option maxHeartbeats 6400000 in
lemma row28 : screen (nextPrime 7 0 53060942781 105173452800) 105 152 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row29 : screen (nextPrime 7 0 53060942781 105173452800) 257 79 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 7 105 1 [] 53060942781 105173452800 = true := by
  rw [slots]
  exact many_cert (L:=335) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=152) (n:=79) row28 row29)

set_option maxHeartbeats 6400000 in
lemma block30 : slots 7 105 1 [] 3236717509641 6415608422400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 7 105 1 [] 197439768088101 391352141568000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 7 105 1 [(61,1,false)] 14259861 27801600 = true := by
  rw [slots]
  refine next_exp block23 ?_
  refine next_exp block27 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row34 : screen (nextPrime 7 0 16527178899 32750522880) 105 46 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row35 : screen (nextPrime 7 0 16527178899 32750522880) 151 176 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 7 105 1 [] 16527178899 32750522880 = true := by
  rw [slots]
  exact many_cert (L:=326) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=46) (n:=176) row34 row35)

set_option maxHeartbeats 6400000 in
lemma block36 : slots 7 105 1 [] 1008157912839 1998310129920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block37 : slots 7 105 1 [] 61497632683179 121897446159360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 7 105 1 [(61,1,false)] 270937359 528234240 = true := by
  rw [slots]
  refine next_exp block33 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block38 : slots 7 105 1 [(61,1,false)] 5147809821 10036454400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block39 : slots 7 105 1 [(61,1,false)] 97808386599 190692637440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 7 105 1 [(61,1,false)] 1858359345381 3623160115200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 7 105 1 [(61,1,false)] 35308827562239 68840042192640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 7 105 1 [(61,1,false)] 670867723682541 1307960801664000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 7 105 1 [(19,1,false),(61,1,false)] 2079 3840 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block10 ?_
  refine next_exp block22 ?_
  refine next_exp block32 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  refine next_exp block41 ?_
  refine next_exp block42 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row46 : screen (nextPrime 7 0 26505171 52774400) 105 122 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row47 : scan 7 0 229 6016673817 12032563200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row48 : scan 7 0 229 1365784956459 2731444620800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row49 : scan 7 0 229 310033185116193 620037981696000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row50 : nextPrime 7 0 26505171 52774400 227 = true := by
  unfold nextPrime
  refine next_exp row47 ?_
  refine next_exp row48 ?_
  refine next_exp row49 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row51 : screen (nextPrime 7 0 26505171 52774400) 227 1 = true := by
  exact window_one row50

set_option maxHeartbeats 6400000 in
lemma row52 : screen (nextPrime 7 0 26505171 52774400) 228 1 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row53 : scan 7 0 231 6069684159 12138112000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row54 : scan 7 0 231 1389957672411 2779680422400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row55 : scan 7 0 231 318300306982119 636546869504000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row56 : nextPrime 7 0 26505171 52774400 229 = true := by
  unfold nextPrime
  refine next_exp row53 ?_
  refine next_exp row54 ?_
  refine next_exp row55 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row57 : screen (nextPrime 7 0 26505171 52774400) 229 1 = true := by
  exact window_one row56

set_option maxHeartbeats 6400000 in
lemma row58 : screen (nextPrime 7 0 26505171 52774400) 230 9 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row59 : screen (nextPrime 7 0 26505171 52774400) 239 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row60 : screen (nextPrime 7 0 26505171 52774400) 251 20 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row61 : screen (nextPrime 7 0 26505171 52774400) 271 42 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row62 : screen (nextPrime 7 0 26505171 52774400) 313 84 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row63 : screen (nextPrime 7 0 26505171 52774400) 397 278 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block45 : slots 7 105 1 [] 26505171 52774400 = true := by
  rw [slots]
  exact many_cert (L:=674) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=134) (n:=436) (window_cat (m:=123) (n:=11) (window_cat (m:=122) (n:=1) row46 row51) (window_cat (m:=1) (n:=10) row52 (window_cat (m:=1) (n:=9) row57 row58))) (window_cat (m:=32) (n:=404) (window_cat (m:=12) (n:=20) row59 row60) (window_cat (m:=42) (n:=362) row61 (window_cat (m:=84) (n:=278) row62 row63))))

set_option maxHeartbeats 6400000 in
lemma row65 : screen (nextPrime 7 0 1616815431 3220089600) 105 134 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row66 : screen (checkP 7 386418888009 772821504000) 241 33000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row67 : screen (checkP 7 386418888009 772821504000) 33241 17631 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row68 : scan 7 0 241 386418888009 772821504000 = true := by
  exact pair_cert (L:=50871) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=33000) (n:=17631) row66 row67)

set_option maxHeartbeats 6400000 in
lemma row69 : scan 7 0 241 92354114234151 184707559545600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row70 : nextPrime 7 0 1616815431 3220089600 239 = true := by
  unfold nextPrime
  refine next_exp row68 ?_
  refine next_exp row69 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row71 : screen (nextPrime 7 0 1616815431 3220089600) 239 1 = true := by
  exact window_one row70

set_option maxHeartbeats 6400000 in
lemma row72 : screen (nextPrime 7 0 1616815431 3220089600) 240 11 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row73 : screen (nextPrime 7 0 1616815431 3220089600) 251 20 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row74 : screen (nextPrime 7 0 1616815431 3220089600) 271 42 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row75 : screen (nextPrime 7 0 1616815431 3220089600) 313 96 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row76 : screen (nextPrime 7 0 1616815431 3220089600) 409 268 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row77 : screen (nextPrime 7 0 1616815431 3220089600) 677 40 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block64 : slots 7 105 1 [] 1616815431 3220089600 = true := by
  rw [slots]
  exact many_cert (L:=716) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=166) (n:=446) (window_cat (m:=135) (n:=31) (window_cat (m:=134) (n:=1) row65 row71) (window_cat (m:=11) (n:=20) row72 row73)) (window_cat (m:=138) (n:=308) (window_cat (m:=42) (n:=96) row74 row75) (window_cat (m:=268) (n:=40) row76 row77)))

set_option maxHeartbeats 6400000 in
lemma row79 : screen (nextPrime 7 0 98625741291 196426316800) 105 176 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row80 : screen (nextPrime 7 0 98625741291 196426316800) 281 290 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row81 : screen (nextPrime 7 0 98625741291 196426316800) 571 147 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block78 : slots 7 105 1 [] 98625741291 196426316800 = true := by
  rw [slots]
  exact many_cert (L:=717) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=176) (n:=437) row79 (window_cat (m:=290) (n:=147) row80 row81))

set_option maxHeartbeats 6400000 in
lemma block82 : slots 7 105 1 [] 6016170218751 11982006176000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block83 : slots 7 105 1 [] 366986383343811 730902377587200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 7 105 1 [(61,1,false)] 434511 851200 = true := by
  rw [slots]
  refine next_exp block45 ?_
  refine next_exp block64 ?_
  refine next_exp block78 ?_
  refine next_exp block82 ?_
  refine next_exp block83 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row86 : screen (nextPrime 7 0 503598249 1005352320) 105 442 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row87 : screen (checkP 7 275468242203 550933071360) 549 33000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row88 : screen (checkP 7 275468242203 550933071360) 33549 26702 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row89 : scan 7 0 549 275468242203 550933071360 = true := by
  exact pair_cert (L:=60250) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=33000) (n:=26702) row87 row88)

set_option maxHeartbeats 6400000 in
lemma row90 : scan 7 0 549 150681128485041 301361395386240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row91 : nextPrime 7 0 503598249 1005352320 547 = true := by
  unfold nextPrime
  refine next_exp row89 ?_
  refine next_exp row90 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row92 : screen (nextPrime 7 0 503598249 1005352320) 547 1 = true := by
  exact window_one row91

set_option maxHeartbeats 6400000 in
lemma row93 : screen (nextPrime 7 0 503598249 1005352320) 548 9 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row94 : screen (checkP 7 280504224693 560986594560) 559 33000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row95 : screen (checkP 7 280504224693 560986594560) 33559 17780 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row96 : scan 7 0 559 280504224693 560986594560 = true := by
  exact pair_cert (L:=51338) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=33000) (n:=17780) row94 row95)

set_option maxHeartbeats 6400000 in
lemma row97 : scan 7 0 559 156240853154001 312470538522240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row98 : nextPrime 7 0 503598249 1005352320 557 = true := by
  unfold nextPrime
  refine next_exp row96 ?_
  refine next_exp row97 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row99 : screen (nextPrime 7 0 503598249 1005352320) 557 1 = true := by
  exact window_one row98

set_option maxHeartbeats 6400000 in
lemma row100 : screen (nextPrime 7 0 503598249 1005352320) 558 11 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row101 : screen (nextPrime 7 0 503598249 1005352320) 569 2 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row102 : screen (nextPrime 7 0 503598249 1005352320) 571 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row103 : screen (nextPrime 7 0 503598249 1005352320) 577 16 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row104 : screen (nextPrime 7 0 503598249 1005352320) 593 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row105 : screen (nextPrime 7 0 503598249 1005352320) 601 16 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row106 : screen (nextPrime 7 0 503598249 1005352320) 617 26 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row107 : screen (nextPrime 7 0 503598249 1005352320) 643 24 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row108 : screen (nextPrime 7 0 503598249 1005352320) 667 42 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row109 : screen (nextPrime 7 0 503598249 1005352320) 709 42 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row110 : screen (nextPrime 7 0 503598249 1005352320) 751 70 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row111 : screen (nextPrime 7 0 503598249 1005352320) 821 60 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row112 : screen (nextPrime 7 0 503598249 1005352320) 881 96 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row113 : screen (nextPrime 7 0 503598249 1005352320) 977 132 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row114 : screen (nextPrime 7 0 503598249 1005352320) 1109 440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row115 : screen (nextPrime 7 0 503598249 1005352320) 1549 90 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block85 : slots 7 105 1 [] 503598249 1005352320 = true := by
  rw [slots]
  exact many_cert (L:=1638) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=512) (n:=1022) (window_cat (m:=464) (n:=48) (window_cat (m:=443) (n:=21) (window_cat (m:=442) (n:=1) row86 row92) (window_cat (m:=9) (n:=12) row93 (window_cat (m:=1) (n:=11) row99 row100))) (window_cat (m:=8) (n:=40) (window_cat (m:=2) (n:=6) row101 row102) (window_cat (m:=16) (n:=24) row103 (window_cat (m:=8) (n:=16) row104 row105)))) (window_cat (m:=204) (n:=818) (window_cat (m:=50) (n:=154) (window_cat (m:=26) (n:=24) row106 row107) (window_cat (m:=42) (n:=112) row108 (window_cat (m:=42) (n:=70) row109 row110))) (window_cat (m:=156) (n:=662) (window_cat (m:=60) (n:=96) row111 row112) (window_cat (m:=132) (n:=530) row113 (window_cat (m:=440) (n:=90) row114 row115)))))

set_option maxHeartbeats 6400000 in
lemma row117 : screen (nextPrime 7 0 30719493189 61342706880) 105 562 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row118 : screen (nextPrime 7 0 30719493189 61342706880) 667 42 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row119 : screen (nextPrime 7 0 30719493189 61342706880) 709 42 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row120 : screen (nextPrime 7 0 30719493189 61342706880) 751 58 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row121 : screen (nextPrime 7 0 30719493189 61342706880) 809 42 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row122 : screen (nextPrime 7 0 30719493189 61342706880) 851 56 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row123 : screen (nextPrime 7 0 30719493189 61342706880) 907 82 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row124 : screen (nextPrime 7 0 30719493189 61342706880) 989 102 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row125 : screen (nextPrime 7 0 30719493189 61342706880) 1091 156 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row126 : screen (nextPrime 7 0 30719493189 61342706880) 1247 236 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row127 : screen (nextPrime 7 0 30719493189 61342706880) 1483 432 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block116 : slots 7 105 1 [] 30719493189 61342706880 = true := by
  rw [slots]
  exact many_cert (L:=1914) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=746) (n:=1064) (window_cat (m:=604) (n:=142) (window_cat (m:=562) (n:=42) row117 row118) (window_cat (m:=42) (n:=100) row119 (window_cat (m:=58) (n:=42) row120 row121))) (window_cat (m:=240) (n:=824) (window_cat (m:=56) (n:=184) row122 (window_cat (m:=82) (n:=102) row123 row124)) (window_cat (m:=156) (n:=668) row125 (window_cat (m:=236) (n:=432) row126 row127))))

set_option maxHeartbeats 6400000 in
lemma block128 : slots 7 105 1 [] 1873889084529 3741921335040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block129 : slots 7 105 1 [] 114307234156269 228257217652800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block84 : slots 7 105 1 [(61,1,false)] 8255709 16215360 = true := by
  rw [slots]
  refine next_exp block85 ?_
  refine next_exp block116 ?_
  refine next_exp block128 ?_
  refine next_exp block129 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row132 : screen (nextPrime 7 0 9568366731 19104332800) 105 502 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row133 : screen (nextPrime 7 0 9568366731 19104332800) 607 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row134 : screen (nextPrime 7 0 9568366731 19104332800) 619 24 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row135 : screen (nextPrime 7 0 9568366731 19104332800) 643 16 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row136 : screen (nextPrime 7 0 9568366731 19104332800) 659 18 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row137 : screen (nextPrime 7 0 9568366731 19104332800) 677 36 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row138 : screen (nextPrime 7 0 9568366731 19104332800) 713 44 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row139 : screen (nextPrime 7 0 9568366731 19104332800) 757 70 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row140 : screen (nextPrime 7 0 9568366731 19104332800) 827 80 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row141 : screen (nextPrime 7 0 9568366731 19104332800) 907 112 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row142 : screen (nextPrime 7 0 9568366731 19104332800) 1019 170 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row143 : screen (nextPrime 7 0 9568366731 19104332800) 1189 300 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row144 : screen (nextPrime 7 0 9568366731 19104332800) 1489 283 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block131 : slots 7 105 1 [] 9568366731 19104332800 = true := by
  rw [slots]
  exact many_cert (L:=1771) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=608) (n:=1059) (window_cat (m:=538) (n:=70) (window_cat (m:=502) (n:=36) row132 (window_cat (m:=12) (n:=24) row133 row134)) (window_cat (m:=16) (n:=54) row135 (window_cat (m:=18) (n:=36) row136 row137))) (window_cat (m:=194) (n:=865) (window_cat (m:=44) (n:=150) row138 (window_cat (m:=70) (n:=80) row139 row140)) (window_cat (m:=282) (n:=583) (window_cat (m:=112) (n:=170) row141 row142) (window_cat (m:=300) (n:=283) row143 row144))))

set_option maxHeartbeats 6400000 in
lemma block145 : slots 7 105 1 [] 583670370591 1165672435200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block146 : slots 7 105 1 [] 35603892606051 71106326681600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block130 : slots 7 105 1 [(61,1,false)] 156858471 308134400 = true := by
  rw [slots]
  refine next_exp block131 ?_
  refine next_exp block145 ?_
  refine next_exp block146 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row149 : screen (nextPrime 7 0 181798967889 362984961920) 105 578 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row150 : screen (nextPrime 7 0 181798967889 362984961920) 683 144 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row151 : screen (nextPrime 7 0 181798967889 362984961920) 827 150 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row152 : screen (nextPrime 7 0 181798967889 362984961920) 977 210 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row153 : screen (nextPrime 7 0 181798967889 362984961920) 1187 362 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row154 : screen (nextPrime 7 0 181798967889 362984961920) 1549 231 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block148 : slots 7 105 1 [] 181798967889 362984961920 = true := by
  rw [slots]
  exact many_cert (L:=1779) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=872) (n:=803) (window_cat (m:=578) (n:=294) row149 (window_cat (m:=144) (n:=150) row150 row151)) (window_cat (m:=210) (n:=593) row152 (window_cat (m:=362) (n:=231) row153 row154)))

set_option maxHeartbeats 6400000 in
lemma block155 : slots 7 105 1 [] 11089737041229 22147937273280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block156 : slots 7 105 1 [] 676473959514969 1351030028266240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block147 : slots 7 105 1 [(61,1,false)] 2980310949 5854596160 = true := by
  rw [slots]
  refine next_exp block148 ?_
  refine next_exp block155 ?_
  refine next_exp block156 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block157 : slots 7 105 1 [(61,1,false)] 56625908031 111237369600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block158 : slots 7 105 1 [(61,1,false)] 1075892252589 2113510064960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block159 : slots 7 105 1 [(61,1,false)] 20441952799191 40156691276800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block160 : slots 7 105 1 [(61,1,false)] 388397103184629 762977134301760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 7 105 1 [(19,1,false),(61,1,false)] 22869 42560 = true := by
  rw [slots]
  refine next_exp block44 ?_
  refine next_exp block84 ?_
  refine next_exp block130 ?_
  refine next_exp block147 ?_
  refine next_exp block157 ?_
  refine next_exp block158 ?_
  refine next_exp block159 ?_
  refine next_exp block160 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row164 : screen (nextPrime 7 0 291556881 580915200) 105 166 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row165 : screen (nextPrime 7 0 291556881 580915200) 271 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row166 : screen (nextPrime 7 0 291556881 580915200) 277 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row167 : screen (nextPrime 7 0 291556881 580915200) 283 28 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row168 : screen (nextPrime 7 0 291556881 580915200) 311 38 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row169 : screen (nextPrime 7 0 291556881 580915200) 349 70 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row170 : screen (nextPrime 7 0 291556881 580915200) 419 128 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row171 : screen (nextPrime 7 0 291556881 580915200) 547 249 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block163 : slots 7 105 1 [] 291556881 580915200 = true := by
  rw [slots]
  exact many_cert (L:=795) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=206) (n:=485) (window_cat (m:=172) (n:=34) (window_cat (m:=166) (n:=6) row164 row165) (window_cat (m:=6) (n:=28) row166 row167)) (window_cat (m:=108) (n:=377) (window_cat (m:=38) (n:=70) row168 row169) (window_cat (m:=128) (n:=249) row170 row171)))

set_option maxHeartbeats 6400000 in
lemma row173 : screen (nextPrime 7 0 17784969741 35445196800) 105 226 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row174 : screen (nextPrime 7 0 17784969741 35445196800) 331 100 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row175 : screen (nextPrime 7 0 17784969741 35445196800) 431 425 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block172 : slots 7 105 1 [] 17784969741 35445196800 = true := by
  rw [slots]
  exact many_cert (L:=855) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=226) (n:=525) row173 (window_cat (m:=100) (n:=425) row174 row175))

set_option maxHeartbeats 6400000 in
lemma row177 : screen (nextPrime 7 0 1084883154201 2162166374400) 105 418 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row178 : screen (nextPrime 7 0 1084883154201 2162166374400) 523 334 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block176 : slots 7 105 1 [] 1084883154201 2162166374400 = true := by
  rw [slots]
  exact many_cert (L:=856) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=418) (n:=334) row177 row178)

set_option maxHeartbeats 6400000 in
lemma block179 : slots 7 105 1 [] 66177872406261 131892158208000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block162 : slots 7 105 1 [(61,1,false)] 4779621 9369600 = true := by
  rw [slots]
  refine next_exp block163 ?_
  refine next_exp block172 ?_
  refine next_exp block176 ?_
  refine next_exp block179 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row182 : screen (nextPrime 7 0 5539580739 11066434560) 105 782 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row183 : screen (nextPrime 7 0 5539580739 11066434560) 887 24 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row184 : screen (nextPrime 7 0 5539580739 11066434560) 911 26 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row185 : screen (nextPrime 7 0 5539580739 11066434560) 937 10 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row186 : screen (nextPrime 7 0 5539580739 11066434560) 947 20 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row187 : screen (nextPrime 7 0 5539580739 11066434560) 967 16 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row188 : screen (nextPrime 7 0 5539580739 11066434560) 983 14 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row189 : screen (nextPrime 7 0 5539580739 11066434560) 997 22 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row190 : screen (nextPrime 7 0 5539580739 11066434560) 1019 20 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row191 : screen (nextPrime 7 0 5539580739 11066434560) 1039 24 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row192 : screen (nextPrime 7 0 5539580739 11066434560) 1063 28 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row193 : screen (nextPrime 7 0 5539580739 11066434560) 1091 26 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row194 : screen (nextPrime 7 0 5539580739 11066434560) 1117 46 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row195 : screen (nextPrime 7 0 5539580739 11066434560) 1163 50 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row196 : screen (nextPrime 7 0 5539580739 11066434560) 1213 36 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row197 : screen (nextPrime 7 0 5539580739 11066434560) 1249 54 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row198 : screen (nextPrime 7 0 5539580739 11066434560) 1303 70 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row199 : screen (nextPrime 7 0 5539580739 11066434560) 1373 84 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row200 : screen (nextPrime 7 0 5539580739 11066434560) 1457 86 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row201 : screen (nextPrime 7 0 5539580739 11066434560) 1543 94 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row202 : screen (nextPrime 7 0 5539580739 11066434560) 1637 132 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row203 : screen (nextPrime 7 0 5539580739 11066434560) 1769 180 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row204 : screen (nextPrime 7 0 5539580739 11066434560) 1949 264 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row205 : screen (nextPrime 7 0 5539580739 11066434560) 2213 399 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block181 : slots 7 105 1 [] 5539580739 11066434560 = true := by
  rw [slots]
  exact many_cert (L:=2611) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=1012) (n:=1495) (window_cat (m:=878) (n:=134) (window_cat (m:=832) (n:=46) (window_cat (m:=782) (n:=50) row182 (window_cat (m:=24) (n:=26) row183 row184)) (window_cat (m:=10) (n:=36) row185 (window_cat (m:=20) (n:=16) row186 row187))) (window_cat (m:=56) (n:=78) (window_cat (m:=14) (n:=42) row188 (window_cat (m:=22) (n:=20) row189 row190)) (window_cat (m:=24) (n:=54) row191 (window_cat (m:=28) (n:=26) row192 row193)))) (window_cat (m:=340) (n:=1155) (window_cat (m:=132) (n:=208) (window_cat (m:=46) (n:=86) row194 (window_cat (m:=50) (n:=36) row195 row196)) (window_cat (m:=54) (n:=154) row197 (window_cat (m:=70) (n:=84) row198 row199))) (window_cat (m:=312) (n:=843) (window_cat (m:=86) (n:=226) row200 (window_cat (m:=94) (n:=132) row201 row202)) (window_cat (m:=180) (n:=663) row203 (window_cat (m:=264) (n:=399) row204 row205)))))

set_option maxHeartbeats 6400000 in
lemma block206 : slots 7 105 1 [] 337914425079 675230999040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block207 : slots 7 105 1 [] 20612779929819 41189269432320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block180 : slots 7 105 1 [(61,1,false)] 90812799 178490880 = true := by
  rw [slots]
  refine next_exp block181 ?_
  refine next_exp block206 ?_
  refine next_exp block207 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row210 : screen (nextPrime 7 0 105252034041 210291302400) 105 992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row211 : screen (nextPrime 7 0 105252034041 210291302400) 1097 152 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row212 : screen (nextPrime 7 0 105252034041 210291302400) 1249 198 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row213 : screen (nextPrime 7 0 105252034041 210291302400) 1447 250 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row214 : screen (nextPrime 7 0 105252034041 210291302400) 1697 1272 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block209 : slots 7 105 1 [] 105252034041 210291302400 = true := by
  rw [slots]
  exact many_cert (L:=2968) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=1144) (n:=1720) (window_cat (m:=992) (n:=152) row210 row211) (window_cat (m:=198) (n:=1522) row212 (window_cat (m:=250) (n:=1272) row213 row214)))

set_option maxHeartbeats 6400000 in
lemma block215 : slots 7 105 1 [] 6420374076501 12831161241600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block216 : slots 7 105 1 [] 391642818666561 782704227532800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block208 : slots 7 105 1 [(61,1,false)] 1725443181 3391795200 = true := by
  rw [slots]
  refine next_exp block209 ?_
  refine next_exp block215 ?_
  refine next_exp block216 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block217 : slots 7 105 1 [(61,1,false)] 32783420439 64444577280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block218 : slots 7 105 1 [(61,1,false)] 622884988341 1224447436800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block219 : slots 7 105 1 [(61,1,false)] 11834814778479 23264501767680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block220 : slots 7 105 1 [(61,1,false)] 224861480791101 442025534054400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block161 : slots 7 105 1 [(19,1,false),(61,1,false)] 251559 468480 = true := by
  rw [slots]
  refine next_exp block162 ?_
  refine next_exp block180 ?_
  refine next_exp block208 ?_
  refine next_exp block217 ?_
  refine next_exp block218 ?_
  refine next_exp block219 ?_
  refine next_exp block220 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row224 : screen (nextPrime 7 0 3207125691 6390464000) 105 166 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row225 : screen (nextPrime 7 0 3207125691 6390464000) 271 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row226 : screen (nextPrime 7 0 3207125691 6390464000) 277 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row227 : screen (nextPrime 7 0 3207125691 6390464000) 283 34 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row228 : screen (nextPrime 7 0 3207125691 6390464000) 317 72 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row229 : screen (nextPrime 7 0 3207125691 6390464000) 389 120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row230 : screen (nextPrime 7 0 3207125691 6390464000) 509 300 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block223 : slots 7 105 1 [] 3207125691 6390464000 = true := by
  rw [slots]
  exact many_cert (L:=808) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=178) (n:=526) (window_cat (m:=166) (n:=12) row224 (window_cat (m:=6) (n:=6) row225 row226)) (window_cat (m:=106) (n:=420) (window_cat (m:=34) (n:=72) row227 row228) (window_cat (m:=120) (n:=300) row229 row230)))

set_option maxHeartbeats 6400000 in
lemma row232 : screen (nextPrime 7 0 195634667151 389921376000) 105 268 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row233 : screen (nextPrime 7 0 195634667151 389921376000) 373 228 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row234 : screen (nextPrime 7 0 195634667151 389921376000) 601 270 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block231 : slots 7 105 1 [] 195634667151 389921376000 = true := by
  rw [slots]
  exact many_cert (L:=870) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=268) (n:=498) row232 (window_cat (m:=228) (n:=270) row233 row234))

set_option maxHeartbeats 6400000 in
lemma block235 : slots 7 105 1 [] 11933714696211 23785307008000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block236 : slots 7 105 1 [] 727956596468871 1450903830560000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block222 : slots 7 105 1 [(61,1,false)] 52575831 103072000 = true := by
  rw [slots]
  refine next_exp block223 ?_
  refine next_exp block231 ?_
  refine next_exp block235 ?_
  refine next_exp block236 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row239 : screen (nextPrime 7 0 60935388129 121738339200) 105 886 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row240 : screen (nextPrime 7 0 60935388129 121738339200) 991 82 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row241 : screen (nextPrime 7 0 60935388129 121738339200) 1073 98 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row242 : screen (nextPrime 7 0 60935388129 121738339200) 1171 106 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row243 : screen (nextPrime 7 0 60935388129 121738339200) 1277 96 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row244 : screen (nextPrime 7 0 60935388129 121738339200) 1373 126 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row245 : screen (nextPrime 7 0 60935388129 121738339200) 1499 134 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row246 : screen (nextPrime 7 0 60935388129 121738339200) 1633 184 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row247 : screen (nextPrime 7 0 60935388129 121738339200) 1817 252 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row248 : screen (nextPrime 7 0 60935388129 121738339200) 2069 692 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block238 : slots 7 105 1 [] 60935388129 121738339200 = true := by
  rw [slots]
  exact many_cert (L:=2760) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=1268) (n:=1388) (window_cat (m:=968) (n:=300) (window_cat (m:=886) (n:=82) row239 row240) (window_cat (m:=98) (n:=202) row241 (window_cat (m:=106) (n:=96) row242 row243))) (window_cat (m:=260) (n:=1128) (window_cat (m:=126) (n:=134) row244 row245) (window_cat (m:=184) (n:=944) row246 (window_cat (m:=252) (n:=692) row247 row248))))

set_option maxHeartbeats 6400000 in
lemma block249 : slots 7 105 1 [] 3717058675869 7428002212800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block250 : slots 7 105 1 [] 226740579228009 453110098502400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block237 : slots 7 105 1 [(61,1,false)] 998940789 1963521600 = true := by
  rw [slots]
  refine next_exp block238 ?_
  refine next_exp block249 ?_
  refine next_exp block250 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block251 : slots 7 105 1 [(61,1,false)] 18979874991 37312064000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block252 : slots 7 105 1 [(61,1,false)] 360617624829 708934369600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block253 : slots 7 105 1 [(61,1,false)] 6851734871751 13469758176000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block254 : slots 7 105 1 [(61,1,false)] 130182962563269 255925410497600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block221 : slots 7 105 1 [(19,1,false),(61,1,false)] 2767149 5153600 = true := by
  rw [slots]
  refine next_exp block222 ?_
  refine next_exp block237 ?_
  refine next_exp block251 ?_
  refine next_exp block252 ?_
  refine next_exp block253 ?_
  refine next_exp block254 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row258 : screen (nextPrime 7 0 35278382601 70295500800) 105 188 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row259 : screen (nextPrime 7 0 35278382601 70295500800) 293 90 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row260 : screen (nextPrime 7 0 35278382601 70295500800) 383 428 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block257 : slots 7 105 1 [] 35278382601 70295500800 = true := by
  rw [slots]
  exact many_cert (L:=810) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=188) (n:=518) row258 (window_cat (m:=90) (n:=428) row259 row260))

set_option maxHeartbeats 6400000 in
lemma block261 : slots 7 105 1 [] 2151981338661 4289159347200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block262 : slots 7 105 1 [] 131270861658321 261639853977600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block256 : slots 7 105 1 [(61,1,false)] 578334141 1133798400 = true := by
  rw [slots]
  refine next_exp block257 ?_
  refine next_exp block261 ?_
  refine next_exp block262 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block263 : slots 7 105 1 [(61,1,false)] 10988348679 21598859520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block264 : slots 7 105 1 [(61,1,false)] 208778624901 410435020800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block265 : slots 7 105 1 [(61,1,false)] 3966793873119 7798322085120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block266 : slots 7 105 1 [(61,1,false)] 75369083589261 148168176307200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block255 : slots 7 105 1 [(19,1,false),(61,1,false)] 30438639 56689920 = true := by
  rw [slots]
  refine next_exp block256 ?_
  refine next_exp block263 ?_
  refine next_exp block264 ?_
  refine next_exp block265 ?_
  refine next_exp block266 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row270 : screen (nextPrime 7 0 388062208611 773250905600) 105 278 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row271 : screen (nextPrime 7 0 388062208611 773250905600) 383 428 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block269 : slots 7 105 1 [] 388062208611 773250905600 = true := by
  rw [slots]
  exact many_cert (L:=810) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=278) (n:=428) row270 row271)

set_option maxHeartbeats 6400000 in
lemma block272 : slots 7 105 1 [] 23671794725271 47180777030400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block268 : slots 7 105 1 [(61,1,false)] 6361675551 12471788800 = true := by
  rw [slots]
  refine next_exp block269 ?_
  refine next_exp block272 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block273 : slots 7 105 1 [(61,1,false)] 120871835469 237587576640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block274 : slots 7 105 1 [(61,1,false)] 2296564873911 4514787545600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block275 : slots 7 105 1 [(61,1,false)] 43634732604309 85781586955840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block276 : slots 7 105 1 [(61,1,false)] 829059919481871 1629850775750400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block267 : slots 7 105 1 [(19,1,false),(61,1,false)] 334825029 623589440 = true := by
  rw [slots]
  refine next_exp block268 ?_
  refine next_exp block273 ?_
  refine next_exp block274 ?_
  refine next_exp block275 ?_
  refine next_exp block276 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block277 : slots 7 105 1 [(19,1,false),(61,1,false)] 3683075319 6859484160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block278 : slots 7 105 1 [(19,1,false),(61,1,false)] 40513828509 75454326080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block279 : slots 7 105 1 [(19,1,false),(61,1,false)] 445652113599 829997587200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block280 : slots 7 105 1 [(19,1,false),(61,1,false)] 4902173249589 9129973459520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block281 : slots 7 105 1 [(19,1,false),(61,1,false)] 53923905745479 100429708055040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block282 : slots 7 105 1 [(19,1,false),(61,1,false)] 593162963200269 1104726788605760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 7 105 1 [(11,1,false),(19,1,false),(61,1,false)] 189 320 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block43 ?_
  refine next_exp block161 ?_
  refine next_exp block221 ?_
  refine next_exp block255 ?_
  refine next_exp block267 ?_
  refine next_exp block277 ?_
  refine next_exp block278 ?_
  refine next_exp block279 ?_
  refine next_exp block280 ?_
  refine next_exp block281 ?_
  refine next_exp block282 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block1 : slots 7 105 1 [(7,1,true),(11,1,false),(19,1,false),(61,1,false)] 27 40 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all297 : slots 7 105 1 [(3,3,true),(7,1,true),(11,1,false),(19,1,false),(61,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1

end FillExcess

open FillExcess

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 105 ys := hy
  let X := 1 * (3:ℕ)^3 * (7:ℕ)^1 * (11:ℕ)^t2 * (19:ℕ)^t3 * (61:ℕ)^t4
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b5 : X*(105^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b5
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (61:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (11:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=3) (e:=3) (by decide) all297 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=11) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=19) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=61) (r:=1) (by decide) tab4 le4 (by simp) b5
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 3
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 3 hp1 (by decide) (by decide))) su1 1
  have hp2 : Nat.Prime 11 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 3 hp2 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 19 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 3 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=11) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 61 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 3 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=11) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t3 hp4 (by decide) (by decide))) su4 t4
  have cop (x : ℕ) (hx : x.Prime) (kx : 105 ≤ x) : Nat.Coprime X x := by
    exact ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 3 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=11) t2 hx (by decide) (by omega))).mul_left (cp (p:=19) t3 hx (by decide) (by omega))).mul_left (cp (p:=61) t4 hx (by decide) (by omega)))
  obtain ⟨den2,dm2,po2⟩ := lift_dense start (by decide : 1 < 11) (dvd_refl 2409561) res11 (by decide : 0 < (2409561:ℕ)) (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 19) dm2 res19 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 61) dm3 res61 po3 (by decide +kernel) (t4-1)
  have full : Dense 7 X := by
    unfold X
    rw [factor 11 1 t2 le2,factor 19 1 t3 le3,factor 61 1 t4 le4]
    convert den4 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 105) (by decide : 0 < 7) (by unfold X; positivity)
    tail sep hl su5 full tab5 hn hw hd
