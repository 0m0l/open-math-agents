import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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


def small : List ℕ := [1, 3, 7, 9, 19, 21]
def middle : List ℕ := [23, 29, 31, 49, 57, 63, 69, 87, 93, 133, 147, 161, 171, 203, 207, 217, 261, 279, 399, 437, 441, 483, 551, 589, 609, 651, 667, 713, 899, 931, 1127, 1197, 1311, 1421, 1449, 1519, 1653, 1767, 1827, 1953, 2001, 2139, 2697, 2793, 3059, 3381, 3857, 3933, 4123, 4263, 4557, 4669, 4959, 4991, 5301, 6003, 6293, 6417, 8091, 8379, 9177, 10143, 11571, 12369, 12673, 12789, 13547, 13671, 14007, 14973, 17081, 18879, 20677, 21413, 26999, 27531, 28861, 32683, 34713, 34937, 37107, 38019, 40641, 42021, 44051, 44919, 51243, 56637, 62031, 64239, 80997, 86583, 88711, 94829, 98049, 104811, 114057, 119567, 121923, 132153, 144739, 153729, 186093, 192717, 242991, 259749, 266133, 284487, 294147, 314433, 358701, 392863, 396459, 434217, 620977, 663803, 798399, 836969, 853461, 1013173, 1076103, 1178589, 1302651, 1862931, 1991409, 2510907, 2750041, 3039519, 3535767, 5588793, 5974227, 7532721, 8250123, 9118557, 19250287, 24750369, 57750861]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 173252583 :=
  checked small middle 19 (173252583/2) 23 173252583 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 173252583 7 13 :=
  rep_checked 173252583 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 173252583 19 37 :=
  rep_checked 173252583 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res23 : Rep 173252583 23 41 :=
  rep_checked 173252583 23 41 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 25, 3, 4, 28, 29, 7, 8, 9, 10, 11, 12, 13, 37, 38, 16, 17, 41, 19, 20, 21, 22] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 173252583 29 47 :=
  rep_checked 173252583 29 47 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 173252583 31 49 :=
  rep_checked 173252583 31 49 [1, 3, 7, 9, 19, 21, 23] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 45, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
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
lemma row7 : screen (nextPrime 19 0 173252583 341452800) 53 78 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row8 : screen (nextPrime 19 0 173252583 341452800) 131 75 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 53 1 [] 173252583 341452800 = true := by
  rw [slots]
  exact many_cert (L:=205) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=78) (n:=75) row7 row8)

set_option maxHeartbeats 6400000 in
lemma row10 : screen (nextPrime 19 0 5370830073 10595707200) 53 48 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row11 : screen (nextPrime 19 0 5370830073 10595707200) 101 120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 19 53 1 [] 5370830073 10595707200 = true := by
  rw [slots]
  exact many_cert (L:=220) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=48) (n:=120) row10 row11)

set_option maxHeartbeats 6400000 in
lemma block12 : slots 19 53 1 [] 166495732263 328477593600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 19 53 1 [] 5161367700153 10182816072000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 19 53 1 [] 160002398704743 315667308902400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 53 1 [] 4960074359847033 9785686586644800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 53 1 [(31,1,false)] 5588793 10670400 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block9 ?_
  refine next_exp block12 ?_
  refine next_exp block13 ?_
  refine next_exp block14 ?_
  refine next_exp block15 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block17 : slots 19 53 1 [] 5024324907 9913512960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 19 53 1 [] 155754072117 307628699040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block19 : slots 19 53 1 [] 4828376235627 9536799467520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 19 53 1 [] 149679663304437 295641093290400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block21 : slots 19 53 1 [] 4640069562437547 9164874201799680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 53 1 [(31,1,false)] 162074997 309797280 = true := by
  rw [slots]
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block22 : slots 19 53 1 [(31,1,false)] 4700174913 8984476800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 53 1 [(31,1,false)] 136305072477 260550182880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 19 53 1 [(31,1,false)] 3952847101833 7555955659200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 19 53 1 [(31,1,false)] 114632565953157 219122714472480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block26 : slots 19 53 1 [(31,1,false)] 3324344412641553 6354558720057600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 53 1 [(29,1,false),(31,1,false)] 192717 355680 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block16 ?_
  refine next_exp block22 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  refine next_exp block25 ?_
  refine next_exp block26 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row30 : screen (nextPrime 19 0 3984809409 7867641600) 53 110 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row31 : screen (nextPrime 19 0 3984809409 7867641600) 163 72 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 19 53 1 [] 3984809409 7867641600 = true := by
  rw [slots]
  exact many_cert (L:=234) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=110) (n:=72) row30 row31)

set_option maxHeartbeats 6400000 in
lemma block32 : slots 19 53 1 [] 123529091679 244142753400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 19 53 1 [] 3829401842049 7568671219200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 19 53 1 [] 118711457103519 234629053659000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 19 53 1 [] 3680055170209089 7273500909292800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 19 53 1 [(31,1,false)] 128542239 245863800 = true := by
  rw [slots]
  refine next_exp block29 ?_
  refine next_exp block32 ?_
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block37 : slots 19 53 1 [] 115559472861 228423861120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 19 53 1 [] 3582343658691 7088277940380 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block39 : slots 19 53 1 [] 111052653419421 219743754397440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 19 53 1 [] 3442632256002051 6812063524566300 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block36 : slots 19 53 1 [(31,1,false)] 3727724931 7138245660 = true := by
  rw [slots]
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block41 : slots 19 53 1 [(31,1,false)] 108104022999 207017319600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 19 53 1 [(31,1,false)] 3135016666971 6003510463860 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 19 53 1 [(31,1,false)] 90915483342159 174101811647400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 19 53 1 [(31,1,false)] 2636549016922611 5048952545970060 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 53 1 [(29,1,false),(31,1,false)] 4432491 8195460 = true := by
  rw [slots]
  refine next_exp block28 ?_
  refine next_exp block36 ?_
  refine next_exp block41 ?_
  refine next_exp block42 ?_
  refine next_exp block43 ?_
  refine next_exp block44 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block47 : slots 19 53 1 [] 91650616407 180969984000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block48 : slots 19 53 1 [] 2841169108617 5615724816000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 19 53 1 [] 88076242367127 174093124608000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block50 : slots 19 53 1 [] 2730363513380937 5396892518160000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block46 : slots 19 53 1 [(31,1,false)] 2956471497 5655312000 = true := by
  rw [slots]
  refine next_exp block47 ?_
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  refine next_exp block50 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block51 : slots 19 53 1 [(31,1,false)] 85737673413 164192558400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block52 : slots 19 53 1 [(31,1,false)] 2486392528977 4761772704000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block53 : slots 19 53 1 [(31,1,false)] 72105383340333 138091596926400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block54 : slots 19 53 1 [(31,1,false)] 2091056116869657 4004656499376000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block45 : slots 19 53 1 [(29,1,false),(31,1,false)] 101947293 188510400 = true := by
  rw [slots]
  refine next_exp block46 ?_
  refine next_exp block51 ?_
  refine next_exp block52 ?_
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block55 : slots 19 53 1 [(29,1,false),(31,1,false)] 2344787739 4335754020 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block56 : slots 19 53 1 [(29,1,false),(31,1,false)] 53930117997 99722357280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block57 : slots 19 53 1 [(29,1,false),(31,1,false)] 1240392713931 2293614232260 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block58 : slots 19 53 1 [(29,1,false),(31,1,false)] 28529032420413 52753127356800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block59 : slots 19 53 1 [(29,1,false),(31,1,false)] 656167745669499 1213321929221220 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 8379 14820 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block27 ?_
  refine next_exp block45 ?_
  refine next_exp block55 ?_
  refine next_exp block56 ?_
  refine next_exp block57 ?_
  refine next_exp block58 ?_
  refine next_exp block59 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row64 : screen (nextPrime 19 0 3291799077 6504675840) 53 56 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row65 : screen (nextPrime 19 0 3291799077 6504675840) 109 142 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block63 : slots 19 53 1 [] 3291799077 6504675840 = true := by
  rw [slots]
  exact many_cert (L:=250) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=56) (n:=142) row64 row65)

set_option maxHeartbeats 6400000 in
lemma block66 : slots 19 53 1 [] 102045771387 201848222160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block67 : slots 19 53 1 [] 3163418912997 6257498158080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block68 : slots 19 53 1 [] 98065986302907 193982646171600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block69 : slots 19 53 1 [] 3040045575390117 6013462234590720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block62 : slots 19 53 1 [(31,1,false)] 106187067 203271120 = true := by
  rw [slots]
  refine next_exp block63 ?_
  refine next_exp block66 ?_
  refine next_exp block67 ?_
  refine next_exp block68 ?_
  refine next_exp block69 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block71 : slots 19 53 1 [] 95462173233 188852421888 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block72 : slots 19 53 1 [] 2959327370223 5860326716712 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block73 : slots 19 53 1 [] 91739148476913 181676029856256 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block74 : slots 19 53 1 [] 2843913602784303 5631962827182120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block70 : slots 19 53 1 [(31,1,false)] 3079424943 5901638184 = true := by
  rw [slots]
  refine next_exp block71 ?_
  refine next_exp block72 ?_
  refine next_exp block73 ?_
  refine next_exp block74 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block75 : slots 19 53 1 [(31,1,false)] 89303323347 171154283040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block76 : slots 19 53 1 [(31,1,false)] 2589796377063 4963480983864 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block77 : slots 19 53 1 [(31,1,false)] 75104094934827 143940955307760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block78 : slots 19 53 1 [(31,1,false)] 2178018753109983 4174287710700744 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block61 : slots 19 53 1 [(29,1,false),(31,1,false)] 3661623 6775704 = true := by
  rw [slots]
  refine next_exp block62 ?_
  refine next_exp block70 ?_
  refine next_exp block75 ?_
  refine next_exp block76 ?_
  refine next_exp block77 ?_
  refine next_exp block78 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block81 : slots 19 53 1 [] 75711378771 149878572480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block82 : slots 19 53 1 [] 2347052741901 4650919452270 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block83 : slots 19 53 1 [] 72758634998931 144183186725760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block84 : slots 19 53 1 [] 2255517684966861 4469683472203950 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block80 : slots 19 53 1 [(31,1,false)] 2442302541 4683705390 = true := by
  rw [slots]
  refine next_exp block81 ?_
  refine next_exp block82 ?_
  refine next_exp block83 ?_
  refine next_exp block84 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block85 : slots 19 53 1 [(31,1,false)] 70826773689 135983579823 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block86 : slots 19 53 1 [(31,1,false)] 2053976436981 3943679938380 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block87 : slots 19 53 1 [(31,1,false)] 59565316672449 114366874336533 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block88 : slots 19 53 1 [(31,1,false)] 1727394183501021 3316639511882970 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block79 : slots 19 53 1 [(29,1,false),(31,1,false)] 84217329 156123513 = true := by
  rw [slots]
  refine next_exp block80 ?_
  refine next_exp block85 ?_
  refine next_exp block86 ?_
  refine next_exp block87 ?_
  refine next_exp block88 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block89 : slots 19 53 1 [(29,1,false),(31,1,false)] 1936998567 3591123120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block90 : slots 19 53 1 [(29,1,false),(31,1,false)] 44550967041 82596114081 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block91 : slots 19 53 1 [(29,1,false),(31,1,false)] 1024672241943 1899710906184 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block92 : slots 19 53 1 [(29,1,false),(31,1,false)] 23567461564689 43693351124553 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block93 : slots 19 53 1 [(29,1,false),(31,1,false)] 542051615987847 1004947076147040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block60 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 159201 282321 = true := by
  rw [slots]
  refine next_exp block61 ?_
  refine next_exp block79 ?_
  refine next_exp block89 ?_
  refine next_exp block90 ?_
  refine next_exp block91 ?_
  refine next_exp block92 ?_
  refine next_exp block93 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block97 : slots 19 53 1 [] 62544182463 123605913600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block98 : slots 19 53 1 [] 1938869656353 3835646006400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block99 : slots 19 53 1 [] 60104959346943 118908888883200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block100 : slots 19 53 1 [] 1863253739755233 3686179418064000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block96 : slots 19 53 1 [(31,1,false)] 2017554273 3862684800 = true := by
  rw [slots]
  refine next_exp block97 ?_
  refine next_exp block98 ?_
  refine next_exp block99 ?_
  refine next_exp block100 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block101 : slots 19 53 1 [(31,1,false)] 58509073917 112146615360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block102 : slots 19 53 1 [(31,1,false)] 1696763143593 3252380601600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block103 : slots 19 53 1 [(31,1,false)] 49206131164197 94319166202560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block104 : slots 19 53 1 [(31,1,false)] 1426977803761713 2735255948630400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block95 : slots 19 53 1 [(29,1,false),(31,1,false)] 69570837 128756160 = true := by
  rw [slots]
  refine next_exp block96 ?_
  refine next_exp block101 ?_
  refine next_exp block102 ?_
  refine next_exp block103 ?_
  refine next_exp block104 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block105 : slots 19 53 1 [(29,1,false),(31,1,false)] 1600129251 2966756520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block106 : slots 19 53 1 [(29,1,false),(31,1,false)] 36802972773 68240764800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block107 : slots 19 53 1 [(29,1,false),(31,1,false)] 846468373779 1569542955240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block108 : slots 19 53 1 [(29,1,false),(31,1,false)] 19468772596917 36099493335360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block109 : slots 19 53 1 [(29,1,false),(31,1,false)] 447781769729091 830288352078120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block94 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 3024819 5364840 = true := by
  rw [slots]
  refine next_exp block95 ?_
  refine next_exp block105 ?_
  refine next_exp block106 ?_
  refine next_exp block107 ?_
  refine next_exp block108 ?_
  refine next_exp block109 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block110 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 57471561 101932701 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block111 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 1091959659 1936722060 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block112 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 20747233521 36797719881 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block113 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 394197436899 699156678480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block114 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 7489751301081 13283976891861 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block115 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 142305274720539 252395560946100 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block116 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 2703800219690241 4795515657976641 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 53 1 [(19,1,false),(23,1,false),(29,1,false),(31,1,false)] 441 741 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block60 ?_
  refine next_exp block94 ?_
  refine next_exp block110 ?_
  refine next_exp block111 ?_
  refine next_exp block112 ?_
  refine next_exp block113 ?_
  refine next_exp block114 ?_
  refine next_exp block115 ?_
  refine next_exp block116 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row122 : screen (nextPrime 19 0 1212768081 2396160000) 53 56 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row123 : screen (nextPrime 19 0 1212768081 2396160000) 109 139 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block121 : slots 19 53 1 [] 1212768081 2396160000 = true := by
  rw [slots]
  exact many_cert (L:=247) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=56) (n:=139) row122 row123)

set_option maxHeartbeats 6400000 in
lemma row125 : screen (nextPrime 19 0 37595810511 74355840000) 53 110 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row126 : screen (nextPrime 19 0 37595810511 74355840000) 163 107 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block124 : slots 19 53 1 [] 37595810511 74355840000 = true := by
  rw [slots]
  exact many_cert (L:=269) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=110) (n:=107) row125 row126)

set_option maxHeartbeats 6400000 in
lemma block127 : slots 19 53 1 [] 1165470125841 2305105920000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block128 : slots 19 53 1 [] 36129573901071 71458358400000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block129 : slots 19 53 1 [] 1120016790933201 2215209185280000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block120 : slots 19 53 1 [(31,1,false)] 39121551 74880000 = true := by
  rw [slots]
  refine next_exp block121 ?_
  refine next_exp block124 ?_
  refine next_exp block127 ?_
  refine next_exp block128 ?_
  refine next_exp block129 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block131 : slots 19 53 1 [] 35170274349 69568512000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block132 : slots 19 53 1 [] 1090278504819 2158797888000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block133 : slots 19 53 1 [] 33798633649389 66924908544000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block134 : slots 19 53 1 [] 1047757643131059 2074674338880000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block130 : slots 19 53 1 [(31,1,false)] 1134524979 2174016000 = true := by
  rw [slots]
  refine next_exp block131 ?_
  refine next_exp block132 ?_
  refine next_exp block133 ?_
  refine next_exp block134 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block135 : slots 19 53 1 [(31,1,false)] 32901224391 63048960000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block136 : slots 19 53 1 [(31,1,false)] 954135507339 1828422336000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block137 : slots 19 53 1 [(31,1,false)] 27669929712831 53024250240000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block138 : slots 19 53 1 [(31,1,false)] 802427961672099 1537703259456000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block119 : slots 19 53 1 [(29,1,false),(31,1,false)] 1349019 2496000 = true := by
  rw [slots]
  refine next_exp block120 ?_
  refine next_exp block130 ?_
  refine next_exp block135 ?_
  refine next_exp block136 ?_
  refine next_exp block137 ?_
  refine next_exp block138 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row142 : screen (nextPrime 19 0 27893665863 55211520000) 53 74 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row143 : screen (nextPrime 19 0 27893665863 55211520000) 127 164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block141 : slots 19 53 1 [] 27893665863 55211520000 = true := by
  rw [slots]
  exact many_cert (L:=290) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=74) (n:=164) row142 row143)

set_option maxHeartbeats 6400000 in
lemma block144 : slots 19 53 1 [] 864703641753 1713282480000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block145 : slots 19 53 1 [] 26805812894343 53113482240000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block146 : slots 19 53 1 [] 830980199724633 1646519674800000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block140 : slots 19 53 1 [(31,1,false)] 899795673 1725360000 = true := by
  rw [slots]
  refine next_exp block141 ?_
  refine next_exp block144 ?_
  refine next_exp block145 ?_
  refine next_exp block146 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block147 : slots 19 53 1 [(31,1,false)] 26094074517 50092952000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block148 : slots 19 53 1 [(31,1,false)] 756728160993 1452753120000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block149 : slots 19 53 1 [(31,1,false)] 21945116668797 42129897992000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block150 : slots 19 53 1 [(31,1,false)] 636408383395113 1221767099280000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block139 : slots 19 53 1 [(29,1,false),(31,1,false)] 31027437 57512000 = true := by
  rw [slots]
  refine next_exp block140 ?_
  refine next_exp block147 ?_
  refine next_exp block148 ?_
  refine next_exp block149 ?_
  refine next_exp block150 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block152 : slots 19 53 1 [(31,1,false)] 20695300479 39686400000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block153 : slots 19 53 1 [(31,1,false)] 600163713891 1152228480000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block154 : slots 19 53 1 [(31,1,false)] 17404747702839 33415948800000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block155 : slots 19 53 1 [(31,1,false)] 504737683382331 969063838080000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block151 : slots 19 53 1 [(29,1,false),(31,1,false)] 713631051 1322880000 = true := by
  rw [slots]
  refine next_exp block152 ?_
  refine next_exp block153 ?_
  refine next_exp block154 ?_
  refine next_exp block155 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block156 : slots 19 53 1 [(29,1,false),(31,1,false)] 16413514173 30426344000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block157 : slots 19 53 1 [(29,1,false),(31,1,false)] 377510825979 699806016000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block158 : slots 19 53 1 [(29,1,false),(31,1,false)] 8682748997517 16095538472000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block159 : slots 19 53 1 [(29,1,false),(31,1,false)] 199703226942891 370197384960000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block160 : slots 19 53 1 [(29,1,false),(31,1,false)] 4593174219686493 8514539854184000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block118 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 58653 104000 = true := by
  rw [slots]
  refine next_exp block119 ?_
  refine next_exp block139 ?_
  refine next_exp block151 ?_
  refine next_exp block156 ?_
  refine next_exp block157 ?_
  refine next_exp block158 ?_
  refine next_exp block159 ?_
  refine next_exp block160 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row165 : screen (nextPrime 19 0 23042593539 45646848000) 53 146 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row166 : screen (nextPrime 19 0 23042593539 45646848000) 199 117 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block164 : slots 19 53 1 [] 23042593539 45646848000 = true := by
  rw [slots]
  exact many_cert (L:=315) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=146) (n:=117) row165 row166)

set_option maxHeartbeats 6400000 in
lemma block167 : slots 19 53 1 [] 714320399709 1416478752000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block168 : slots 19 53 1 [] 22143932390979 43912267776000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block169 : slots 19 53 1 [] 686461904120349 1361281727520000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block163 : slots 19 53 1 [(31,1,false)] 743309469 1426464000 = true := by
  rw [slots]
  refine next_exp block164 ?_
  refine next_exp block167 ?_
  refine next_exp block168 ?_
  refine next_exp block169 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block170 : slots 19 53 1 [(31,1,false)] 21555974601 41415004800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block171 : slots 19 53 1 [(31,1,false)] 625123263429 1201082688000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block172 : slots 19 53 1 [(31,1,false)] 18128574639441 34831445500800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block173 : slots 19 53 1 [(31,1,false)] 525728664543789 1010111967072000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block162 : slots 19 53 1 [(29,1,false),(31,1,false)] 25631361 47548800 = true := by
  rw [slots]
  refine next_exp block163 ?_
  refine next_exp block170 ?_
  refine next_exp block171 ?_
  refine next_exp block172 ?_
  refine next_exp block173 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block176 : slots 19 53 1 [] 529979651397 1051779456000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block177 : slots 19 53 1 [] 16429369193307 32638031244000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block178 : slots 19 53 1 [] 509310444992517 1011811836672000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block175 : slots 19 53 1 [(31,1,false)] 17096117787 32868108000 = true := by
  rw [slots]
  refine next_exp block176 ?_
  refine next_exp block177 ?_
  refine next_exp block178 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block179 : slots 19 53 1 [(31,1,false)] 495787415823 954270735600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block180 : slots 19 53 1 [(31,1,false)] 14377835058867 27674946936000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block181 : slots 19 53 1 [(31,1,false)] 416957216707143 802574556747600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block174 : slots 19 53 1 [(29,1,false),(31,1,false)] 589521303 1095603600 = true := by
  rw [slots]
  refine next_exp block175 ?_
  refine next_exp block179 ?_
  refine next_exp block180 ?_
  refine next_exp block181 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block182 : slots 19 53 1 [(29,1,false),(31,1,false)] 13558989969 25200864000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block183 : slots 19 53 1 [(29,1,false),(31,1,false)] 311856769287 579621853200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block184 : slots 19 53 1 [(29,1,false),(31,1,false)] 7172705693601 13331304604800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block185 : slots 19 53 1 [(29,1,false),(31,1,false)] 164972230952823 306620007891600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block186 : slots 19 53 1 [(29,1,false),(31,1,false)] 3794361311914929 7052260183488000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block161 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 1114407 1981200 = true := by
  rw [slots]
  refine next_exp block162 ?_
  refine next_exp block174 ?_
  refine next_exp block182 ?_
  refine next_exp block183 ?_
  refine next_exp block184 ?_
  refine next_exp block185 ?_
  refine next_exp block186 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block189 : slots 19 53 1 [(31,1,false)] 14122879911 27106560000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block190 : slots 19 53 1 [(31,1,false)] 409563517419 786993792000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block191 : slots 19 53 1 [(31,1,false)] 11877342005151 22823723520000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block192 : slots 19 53 1 [(31,1,false)] 344442918149379 661888885632000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block188 : slots 19 53 1 [(29,1,false),(31,1,false)] 486995859 903552000 = true := by
  rw [slots]
  refine next_exp block189 ?_
  refine next_exp block190 ?_
  refine next_exp block191 ?_
  refine next_exp block192 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block193 : slots 19 53 1 [(29,1,false),(31,1,false)] 11200904757 20819344000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block194 : slots 19 53 1 [(29,1,false),(31,1,false)] 257620809411 478882560000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block195 : slots 19 53 1 [(29,1,false),(31,1,false)] 5925278616453 11014336528000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block196 : slots 19 53 1 [(29,1,false),(31,1,false)] 136281408178419 253329777792000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block197 : slots 19 53 1 [(29,1,false),(31,1,false)] 3134472388103637 5826584926864000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block187 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 21173733 37648000 = true := by
  rw [slots]
  refine next_exp block188 ?_
  refine next_exp block193 ?_
  refine next_exp block194 ?_
  refine next_exp block195 ?_
  refine next_exp block196 ?_
  refine next_exp block197 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block198 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 402300927 715317200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block199 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 7643717613 13591032000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block200 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 145230634647 258229613200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block201 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 2759382058293 4906362656000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block202 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 52428259107567 93220890469200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block203 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 996136923043773 1771196918920000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block117 : slots 19 53 1 [(19,1,false),(23,1,false),(29,1,false),(31,1,false)] 3087 5200 = true := by
  rw [slots]
  refine next_exp block118 ?_
  refine next_exp block161 ?_
  refine next_exp block187 ?_
  refine next_exp block198 ?_
  refine next_exp block199 ?_
  refine next_exp block200 ?_
  refine next_exp block201 ?_
  refine next_exp block202 ?_
  refine next_exp block203 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block208 : slots 19 53 1 [] 8489376567 16779110400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block209 : slots 19 53 1 [] 263170673577 520676769600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block210 : slots 19 53 1 [] 8158290880887 16141504204800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block211 : slots 19 53 1 [] 252907017307497 500387154696000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block207 : slots 19 53 1 [(31,1,false)] 273850857 524347200 = true := by
  rw [slots]
  refine next_exp block208 ?_
  refine next_exp block209 ?_
  refine next_exp block210 ?_
  refine next_exp block211 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block213 : slots 19 53 1 [] 246191920443 487153505280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block214 : slots 19 53 1 [] 7631949533733 15116982210720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block215 : slots 19 53 1 [] 236590435545723 468641672079360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block212 : slots 19 53 1 [(31,1,false)] 7941674853 15223547040 = true := by
  rw [slots]
  refine next_exp block213 ?_
  refine next_exp block214 ?_
  refine next_exp block215 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block216 : slots 19 53 1 [(31,1,false)] 230308570737 441500342400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block217 : slots 19 53 1 [(31,1,false)] 6678948551373 12803527407840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block218 : slots 19 53 1 [(31,1,false)] 193689507989817 371302312305600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block219 : slots 19 53 1 [(31,1,false)] 5616995731704693 10767767074340640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block206 : slots 19 53 1 [(29,1,false),(31,1,false)] 9443133 17478240 = true := by
  rw [slots]
  refine next_exp block207 ?_
  refine next_exp block212 ?_
  refine next_exp block216 ?_
  refine next_exp block217 ?_
  refine next_exp block218 ?_
  refine next_exp block219 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block222 : slots 19 53 1 [] 195255661041 386618668800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block223 : slots 19 53 1 [] 6052925492271 11997260566200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block224 : slots 19 53 1 [] 187640690260401 371927159385600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block225 : slots 19 53 1 [] 5816861398072431 11529754022787000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block221 : slots 19 53 1 [(31,1,false)] 6298569711 12081833400 = true := by
  rw [slots]
  refine next_exp block222 ?_
  refine next_exp block223 ?_
  refine next_exp block224 ?_
  refine next_exp block225 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block226 : slots 19 53 1 [(31,1,false)] 182658521619 350775896380 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block227 : slots 19 53 1 [(31,1,false)] 5297097126951 10172903722800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block228 : slots 19 53 1 [(31,1,false)] 153615816681579 295014610688980 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block229 : slots 19 53 1 [(31,1,false)] 4454858683765791 8555424112708200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block220 : slots 19 53 1 [(29,1,false),(31,1,false)] 217192059 402727780 = true := by
  rw [slots]
  refine next_exp block221 ?_
  refine next_exp block226 ?_
  refine next_exp block227 ?_
  refine next_exp block228 ?_
  refine next_exp block229 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block230 : slots 19 53 1 [(29,1,false),(31,1,false)] 4995417357 9263467200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block231 : slots 19 53 1 [(29,1,false),(31,1,false)] 114894599211 213060473860 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block232 : slots 19 53 1 [(29,1,false),(31,1,false)] 2642575781853 4900391627040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block233 : slots 19 53 1 [(29,1,false),(31,1,false)] 60779242982619 112709008150180 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block234 : slots 19 53 1 [(29,1,false),(31,1,false)] 1397922588600237 2592307188182400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block205 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 410571 728260 = true := by
  rw [slots]
  refine next_exp block206 ?_
  refine next_exp block220 ?_
  refine next_exp block230 ?_
  refine next_exp block231 ?_
  refine next_exp block232 ?_
  refine next_exp block233 ?_
  refine next_exp block234 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block238 : slots 19 53 1 [] 161298154773 319642053120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block239 : slots 19 53 1 [] 5000242797963 9918892460880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block240 : slots 19 53 1 [] 155007526736853 307495655101440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block241 : slots 19 53 1 [] 4805233328842443 9532375296958800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block237 : slots 19 53 1 [(31,1,false)] 5203166283 9988814160 = true := by
  rw [slots]
  refine next_exp block238 ?_
  refine next_exp block239 ?_
  refine next_exp block240 ?_
  refine next_exp block241 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block242 : slots 19 53 1 [(31,1,false)] 150891822207 290008571112 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block243 : slots 19 53 1 [(31,1,false)] 4375862844003 8410581522720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block244 : slots 19 53 1 [(31,1,false)] 126900022476087 243907197119352 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block245 : slots 19 53 1 [(31,1,false)] 3680100651806523 7073309049421680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block236 : slots 19 53 1 [(29,1,false),(31,1,false)] 179419527 332960472 = true := by
  rw [slots]
  refine next_exp block237 ?_
  refine next_exp block242 ?_
  refine next_exp block243 ?_
  refine next_exp block244 ?_
  refine next_exp block245 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block246 : slots 19 53 1 [(29,1,false),(31,1,false)] 4126649121 7671964209 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block247 : slots 19 53 1 [(29,1,false),(31,1,false)] 94912929783 176469050160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block248 : slots 19 53 1 [(29,1,false),(31,1,false)] 2182997385009 4058802027033 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block249 : slots 19 53 1 [(29,1,false),(31,1,false)] 50208939855207 93352460495112 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block250 : slots 19 53 1 [(29,1,false),(31,1,false)] 1154805616669761 2147106605260929 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block235 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 7800849 13873353 = true := by
  rw [slots]
  refine next_exp block236 ?_
  refine next_exp block246 ?_
  refine next_exp block247 ?_
  refine next_exp block248 ?_
  refine next_exp block249 ?_
  refine next_exp block250 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block251 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 148216131 263630120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block252 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 2816106489 5009008693 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block253 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 53506023291 95171201580 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block254 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 1016614442529 1808252866433 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block255 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 19315674408051 34356804498640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block256 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 366997813752969 652779285510573 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block204 : slots 19 53 1 [(19,1,false),(23,1,false),(29,1,false),(31,1,false)] 21609 36413 = true := by
  rw [slots]
  refine next_exp block205 ?_
  refine next_exp block235 ?_
  refine next_exp block251 ?_
  refine next_exp block252 ?_
  refine next_exp block253 ?_
  refine next_exp block254 ?_
  refine next_exp block255 ?_
  refine next_exp block256 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block261 : slots 19 53 1 [] 59425635969 117459763200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block262 : slots 19 53 1 [] 1842194715039 3644923276800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block263 : slots 19 53 1 [] 57108036166209 112996292198400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block264 : slots 19 53 1 [] 1770349121152479 3502888728768000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block260 : slots 19 53 1 [(31,1,false)] 1916955999 3670617600 = true := by
  rw [slots]
  refine next_exp block261 ?_
  refine next_exp block262 ?_
  refine next_exp block263 ?_
  refine next_exp block264 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block265 : slots 19 53 1 [(31,1,false)] 55591723971 106570264320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block266 : slots 19 53 1 [(31,1,false)] 1612159995159 3090660019200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block267 : slots 19 53 1 [(31,1,false)] 46752639859611 89629262910720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block268 : slots 19 53 1 [(31,1,false)] 1355826555928719 2599248746764800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block259 : slots 19 53 1 [(29,1,false),(31,1,false)] 66101931 122353920 = true := by
  rw [slots]
  refine next_exp block260 ?_
  refine next_exp block265 ?_
  refine next_exp block266 ?_
  refine next_exp block267 ?_
  refine next_exp block268 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block269 : slots 19 53 1 [(29,1,false),(31,1,false)] 1520344413 2819238240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block270 : slots 19 53 1 [(29,1,false),(31,1,false)] 34967921499 64847577600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block271 : slots 19 53 1 [(29,1,false),(31,1,false)] 804262194477 1491499382880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block272 : slots 19 53 1 [(29,1,false),(31,1,false)] 18498030472971 34304490904320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block273 : slots 19 53 1 [(29,1,false),(31,1,false)] 425454700878333 789003295897440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block258 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 2873997 5098080 = true := by
  rw [slots]
  refine next_exp block259 ?_
  refine next_exp block269 ?_
  refine next_exp block270 ?_
  refine next_exp block271 ?_
  refine next_exp block272 ?_
  refine next_exp block273 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block274 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 54605943 97118424 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block275 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 1037512917 1845504960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block276 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 19712745423 35064849144 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block277 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 374542163037 666232388640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block278 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 7116301097703 12658415639064 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block279 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 135209720856357 240509897397120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block280 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 2568984696270783 4569688050800184 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block257 : slots 19 53 1 [(19,1,false),(23,1,false),(29,1,false),(31,1,false)] 151263 254904 = true := by
  rw [slots]
  refine next_exp block258 ?_
  refine next_exp block274 ?_
  refine next_exp block275 ?_
  refine next_exp block276 ?_
  refine next_exp block277 ?_
  refine next_exp block278 ?_
  refine next_exp block279 ?_
  refine next_exp block280 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block284 : slots 19 53 1 [(31,1,false)] 13418691993 25694510400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block285 : slots 19 53 1 [(31,1,false)] 389142067797 745997285280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block286 : slots 19 53 1 [(31,1,false)] 11285119966113 21634777756800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block287 : slots 19 53 1 [(31,1,false)] 327268479017277 627409411430880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block283 : slots 19 53 1 [(29,1,false),(31,1,false)] 462713517 856483680 = true := by
  rw [slots]
  refine next_exp block284 ?_
  refine next_exp block285 ?_
  refine next_exp block286 ?_
  refine next_exp block287 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block288 : slots 19 53 1 [(29,1,false),(31,1,false)] 10642410891 19734811460 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block289 : slots 19 53 1 [(29,1,false),(31,1,false)] 244775450493 453936350400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block290 : slots 19 53 1 [(29,1,false),(31,1,false)] 5629835361339 10440571746020 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block291 : slots 19 53 1 [(29,1,false),(31,1,false)] 129486213310797 240133185845280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block292 : slots 19 53 1 [(29,1,false),(31,1,false)] 2978182906148331 5523063310128260 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block282 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 20117979 35686820 = true := by
  rw [slots]
  refine next_exp block283 ?_
  refine next_exp block288 ?_
  refine next_exp block289 ?_
  refine next_exp block290 ?_
  refine next_exp block291 ?_
  refine next_exp block292 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block293 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 382241601 679833921 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block294 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 7262590419 12918628840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block295 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 137989217961 245455732301 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block296 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 2621795141259 4663660698060 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block297 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 49814107683921 88609555047481 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block298 : slots 19 53 1 [(23,1,false),(29,1,false),(31,1,false)] 946468045994499 1683581547686480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block281 : slots 19 53 1 [(19,1,false),(23,1,false),(29,1,false),(31,1,false)] 1058841 1784341 = true := by
  rw [slots]
  refine next_exp block282 ?_
  refine next_exp block293 ?_
  refine next_exp block294 ?_
  refine next_exp block295 ?_
  refine next_exp block296 ?_
  refine next_exp block297 ?_
  refine next_exp block298 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block299 : slots 19 53 1 [(19,1,false),(23,1,false),(29,1,false),(31,1,false)] 7411887 12490400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block300 : slots 19 53 1 [(19,1,false),(23,1,false),(29,1,false),(31,1,false)] 51883209 87432813 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block301 : slots 19 53 1 [(19,1,false),(23,1,false),(29,1,false),(31,1,false)] 363182463 612029704 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block302 : slots 19 53 1 [(19,1,false),(23,1,false),(29,1,false),(31,1,false)] 2542277241 4284207941 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block303 : slots 19 53 1 [(19,1,false),(23,1,false),(29,1,false),(31,1,false)] 17795940687 29989455600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block304 : slots 19 53 1 [(19,1,false),(23,1,false),(29,1,false),(31,1,false)] 124571584809 209926189213 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block305 : slots 19 53 1 [(19,1,false),(23,1,false),(29,1,false),(31,1,false)] 872001093663 1469483324504 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block306 : slots 19 53 1 [(19,1,false),(23,1,false),(29,1,false),(31,1,false)] 6104007655641 10286383271541 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block307 : slots 19 53 1 [(19,1,false),(23,1,false),(29,1,false),(31,1,false)] 42728053589487 72004682900800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block308 : slots 19 53 1 [(19,1,false),(23,1,false),(29,1,false),(31,1,false)] 299096375126409 504032780305613 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block309 : slots 19 53 1 [(19,1,false),(23,1,false),(29,1,false),(31,1,false)] 2093674625884863 3528229462139304 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 53 1 [(7,2,false),(19,1,false),(23,1,false),(29,1,false),(31,1,false)] 9 13 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block117 ?_
  refine next_exp block204 ?_
  refine next_exp block257 ?_
  refine next_exp block281 ?_
  refine next_exp block299 ?_
  refine next_exp block300 ?_
  refine next_exp block301 ?_
  refine next_exp block302 ?_
  refine next_exp block303 ?_
  refine next_exp block304 ?_
  refine next_exp block305 ?_
  refine next_exp block306 ?_
  refine next_exp block307 ?_
  refine next_exp block308 ?_
  refine next_exp block309 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all706 : slots 19 53 1 [(3,2,true),(7,2,false),(19,1,false),(23,1,false),(29,1,false),(31,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1

end FillExcess

open FillExcess

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 53 ys := hy
  let X := 1 * (3:ℕ)^2 * (7:ℕ)^t1 * (19:ℕ)^t2 * (23:ℕ)^t3 * (29:ℕ)^t4 * (31:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(53^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (23:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=2) (e:=2) (by decide) all706 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=23) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=29) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=31) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 2
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 2 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 2 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 23 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 2 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 29 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 2 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=23) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 31 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 2 hp5 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=23) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 53 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 2 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=23) t3 hx (by decide) (by omega))).mul_left (cp (p:=29) t4 hx (by decide) (by omega))).mul_left (cp (p:=31) t5 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 173252583) res7 (by decide : 0 < (173252583:ℕ)) (by decide +kernel) (t1-2)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 23) dm2 res23 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 29) dm3 res29 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 31) dm4 res31 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 7 2 t1 le1,factor 19 1 t2 le2,factor 23 1 t3 le3,factor 29 1 t4 le4,factor 31 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 53) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd
