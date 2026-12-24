import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
def middle : List ℕ := [23, 27, 43, 49, 57, 63, 69, 129, 133, 147, 161, 171, 189, 207, 301, 387, 399, 437, 441, 483, 513, 621, 817, 903, 931, 989, 1127, 1161, 1197, 1311, 1323, 1449, 2107, 2451, 2709, 2793, 2967, 3059, 3381, 3591, 3933, 4347, 5719, 6321, 6923, 7353, 8127, 8379, 8901, 9177, 10143, 11799, 17157, 18791, 18963, 20769, 21413, 22059, 25137, 26703, 27531, 30429, 40033, 48461, 51471, 56373, 56889, 62307, 64239, 82593, 120099, 131537, 145383, 154413, 169119, 186921, 192717, 360297, 394611, 436149, 507357, 578151, 920759, 1080891, 1183833, 1308447, 2762277, 3551499, 8286831]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 24860493 :=
  checked small middle 19 (24860493/2) 23 24860493 (by decide +kernel) (by decide +kernel)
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


lemma res3 : Rep 24860493 3 8 :=
  rep_checked 24860493 3 8 [1, 7] (fun i => ([0, 1, 8] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res7 : Rep 24860493 7 13 :=
  rep_checked 24860493 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 24860493 19 37 :=
  rep_checked 24860493 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res23 : Rep 24860493 23 41 :=
  rep_checked 24860493 23 41 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 25, 3, 4, 28, 29, 7, 8, 9, 10, 11, 12, 13, 37, 38, 16, 17, 41, 19, 20, 21, 22] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res43 : Rep 24860493 43 61 :=
  rep_checked 24860493 43 61 [1, 3, 7, 9, 19, 21, 23] (fun i => ([0, 1, 45, 3, 4, 48, 49, 7, 8, 9, 10, 11, 12, 13, 57, 58, 16, 17, 61, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42] : List ℕ).getD i 0)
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


set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 1323 2280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 9261 16000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 64827 112040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 453789 784320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 3176523 5490280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 22235661 38432000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 155649627 269024040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 1089547389 1883168320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 7626831723 13182178280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 53387822061 92275248000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 373714754427 645926736040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 2616003280989 4521487152320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 18312022966923 31650410066280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 128184160768461 221552870464000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 897289125379227 1550870093248040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 27 40 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block3 ?_
  refine next_exp block4 ?_
  refine next_exp block5 ?_
  refine next_exp block6 ?_
  refine next_exp block7 ?_
  refine next_exp block8 ?_
  refine next_exp block9 ?_
  refine next_exp block10 ?_
  refine next_exp block11 ?_
  refine next_exp block12 ?_
  refine next_exp block13 ?_
  refine next_exp block14 ?_
  refine next_exp block15 ?_
  refine next_exp block16 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block19 : slots 19 75 1 [(23,1,false),(43,1,false)] 75411 137940 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 19 75 1 [(23,1,false),(43,1,false)] 1432809 2627757 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block21 : slots 19 75 1 [(23,1,false),(43,1,false)] 27223371 49934280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 19 75 1 [(23,1,false),(43,1,false)] 517244049 948758217 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 75 1 [(23,1,false),(43,1,false)] 9827636931 18026413020 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 19 75 1 [(23,1,false),(43,1,false)] 186725101689 342501854277 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 19 75 1 [(23,1,false),(43,1,false)] 3547776932091 6507535238160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block26 : slots 19 75 1 [(23,1,false),(43,1,false)] 67407761709729 123643169531937 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 75 1 [(23,1,false),(43,1,false)] 1280747472484851 2349220221113700 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 3969 6897 = true := by
  rw [slots]
  refine next_exp block19 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  refine next_exp block25 ?_
  refine next_exp block26 ?_
  refine next_exp block27 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block30 : slots 19 75 1 [(43,1,false)] 12141171 23232000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 19 75 1 [(43,1,false)] 279246933 535304000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 19 75 1 [(43,1,false)] 6422679459 12312960000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 19 75 1 [(43,1,false)] 147721627557 283199048000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 19 75 1 [(43,1,false)] 3397597433811 6513579072000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 19 75 1 [(43,1,false)] 78144740977653 149812319624000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block36 : slots 19 75 1 [(43,1,false)] 1797329042486019 3445683352320000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 19 75 1 [(23,1,false),(43,1,false)] 527877 968000 = true := by
  rw [slots]
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block37 : slots 19 75 1 [(23,1,false),(43,1,false)] 10029663 18440400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 19 75 1 [(23,1,false),(43,1,false)] 190563597 350416000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block39 : slots 19 75 1 [(23,1,false),(43,1,false)] 3620708343 6657952400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 19 75 1 [(23,1,false),(43,1,false)] 68793458517 126501144000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 19 75 1 [(23,1,false),(43,1,false)] 1307075711823 2403521784400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 19 75 1 [(23,1,false),(43,1,false)] 24834438524637 45666913952000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 19 75 1 [(23,1,false),(43,1,false)] 471854331968103 867671365136400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 27783 48400 = true := by
  rw [slots]
  refine next_exp block29 ?_
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  refine next_exp block41 ?_
  refine next_exp block42 ?_
  refine next_exp block43 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block45 : slots 19 75 1 [(23,1,false),(43,1,false)] 3695139 6778420 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block46 : slots 19 75 1 [(23,1,false),(43,1,false)] 70207641 129128901 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block47 : slots 19 75 1 [(23,1,false),(43,1,false)] 1333945179 2453788040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block48 : slots 19 75 1 [(23,1,false),(43,1,false)] 25344958401 46622311681 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 19 75 1 [(23,1,false),(43,1,false)] 481554209619 885824260860 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block50 : slots 19 75 1 [(23,1,false),(43,1,false)] 9149529982761 16830661295261 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block51 : slots 19 75 1 [(23,1,false),(43,1,false)] 173841069672459 319782564948880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 194481 338921 = true := by
  rw [slots]
  refine next_exp block45 ?_
  refine next_exp block46 ?_
  refine next_exp block47 ?_
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  refine next_exp block50 ?_
  refine next_exp block51 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block53 : slots 19 75 1 [(23,1,false),(43,1,false)] 25865973 47451360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block54 : slots 19 75 1 [(23,1,false),(43,1,false)] 491453487 903948408 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block55 : slots 19 75 1 [(23,1,false),(43,1,false)] 9337616253 17177392320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block56 : slots 19 75 1 [(23,1,false),(43,1,false)] 177414708807 326372826648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block57 : slots 19 75 1 [(23,1,false),(43,1,false)] 3370879467333 6201086078880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block58 : slots 19 75 1 [(23,1,false),(43,1,false)] 64046709879327 117820637871288 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block59 : slots 19 75 1 [(23,1,false),(43,1,false)] 1216887487707213 2238592121927040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block52 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 1361367 2372568 = true := by
  rw [slots]
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  refine next_exp block55 ?_
  refine next_exp block56 ?_
  refine next_exp block57 ?_
  refine next_exp block58 ?_
  refine next_exp block59 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block60 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 9529569 16608097 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block61 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 66706983 116256800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block62 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 466948881 813797721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block63 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 3268642167 5696584168 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block64 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 22880495169 39876089297 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block65 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 160163466183 279132625200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block66 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 1121144263281 1953928376521 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block67 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 7848009842967 13677498635768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block68 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 54936068900769 95742490450497 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block69 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 384552482305383 670197433153600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 81 121 = true := by
  rw [slots]
  refine next_exp block18 ?_
  refine next_exp block28 ?_
  refine next_exp block44 ?_
  refine next_exp block52 ?_
  refine next_exp block60 ?_
  refine next_exp block61 ?_
  refine next_exp block62 ?_
  refine next_exp block63 ?_
  refine next_exp block64 ?_
  refine next_exp block65 ?_
  refine next_exp block66 ?_
  refine next_exp block67 ?_
  refine next_exp block68 ?_
  refine next_exp block69 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block73 : slots 19 75 1 [(43,1,false)] 5203359 9959040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block74 : slots 19 75 1 [(43,1,false)] 119677257 229472880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block75 : slots 19 75 1 [(43,1,false)] 2752576911 5278291200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block76 : slots 19 75 1 [(43,1,false)] 63309268953 121401112560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block77 : slots 19 75 1 [(43,1,false)] 1456113185919 2792226003840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block78 : slots 19 75 1 [(43,1,false)] 33490603276137 64221198503280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block79 : slots 19 75 1 [(43,1,false)] 770283875351151 1477087565990400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block72 : slots 19 75 1 [(23,1,false),(43,1,false)] 226233 414960 = true := by
  rw [slots]
  refine next_exp block73 ?_
  refine next_exp block74 ?_
  refine next_exp block75 ?_
  refine next_exp block76 ?_
  refine next_exp block77 ?_
  refine next_exp block78 ?_
  refine next_exp block79 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block81 : slots 19 75 1 [(43,1,false)] 98863821 189719712 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block82 : slots 19 75 1 [(43,1,false)] 2273867883 4371458364 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block83 : slots 19 75 1 [(43,1,false)] 52298961309 100551447360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block84 : slots 19 75 1 [(43,1,false)] 1202876110107 2312691194268 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block85 : slots 19 75 1 [(43,1,false)] 27666150532461 53191905373152 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block86 : slots 19 75 1 [(43,1,false)] 636321462246603 1223413831487484 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block80 : slots 19 75 1 [(23,1,false),(43,1,false)] 4298427 7904988 = true := by
  rw [slots]
  refine next_exp block81 ?_
  refine next_exp block82 ?_
  refine next_exp block83 ?_
  refine next_exp block84 ?_
  refine next_exp block85 ?_
  refine next_exp block86 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block87 : slots 19 75 1 [(23,1,false),(43,1,false)] 81670113 150215520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block88 : slots 19 75 1 [(23,1,false),(43,1,false)] 1551732147 2854115628 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block89 : slots 19 75 1 [(23,1,false),(43,1,false)] 29482910793 54228217680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block90 : slots 19 75 1 [(23,1,false),(43,1,false)] 560175305067 1030336156668 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block91 : slots 19 75 1 [(23,1,false),(43,1,false)] 10643330796273 19576386997440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block92 : slots 19 75 1 [(23,1,false),(43,1,false)] 202223285129187 371951352972108 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block71 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 11907 20748 = true := by
  rw [slots]
  refine next_exp block72 ?_
  refine next_exp block80 ?_
  refine next_exp block87 ?_
  refine next_exp block88 ?_
  refine next_exp block89 ?_
  refine next_exp block90 ?_
  refine next_exp block91 ?_
  refine next_exp block92 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block95 : slots 19 75 1 [(43,1,false)] 36423513 69888000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block96 : slots 19 75 1 [(43,1,false)] 837740799 1610336000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block97 : slots 19 75 1 [(43,1,false)] 19268038377 37040640000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block98 : slots 19 75 1 [(43,1,false)] 443164882671 851937632000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block99 : slots 19 75 1 [(43,1,false)] 10192792301433 19594568448000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block100 : slots 19 75 1 [(43,1,false)] 234434222932959 450675077216000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block94 : slots 19 75 1 [(23,1,false),(43,1,false)] 1583631 2912000 = true := by
  rw [slots]
  refine next_exp block95 ?_
  refine next_exp block96 ?_
  refine next_exp block97 ?_
  refine next_exp block98 ?_
  refine next_exp block99 ?_
  refine next_exp block100 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block102 : slots 19 75 1 [(43,1,false)] 692046747 1331366400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block103 : slots 19 75 1 [(43,1,false)] 15917075181 30676900800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block104 : slots 19 75 1 [(43,1,false)] 366092729163 705624192000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block105 : slots 19 75 1 [(43,1,false)] 8420132770749 16229411889600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block106 : slots 19 75 1 [(43,1,false)] 193663053727227 373276528934400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block101 : slots 19 75 1 [(23,1,false),(43,1,false)] 30088989 55473600 = true := by
  rw [slots]
  refine next_exp block102 ?_
  refine next_exp block103 ?_
  refine next_exp block104 ?_
  refine next_exp block105 ?_
  refine next_exp block106 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block107 : slots 19 75 1 [(23,1,false),(43,1,false)] 571690791 1054144000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block108 : slots 19 75 1 [(23,1,false),(43,1,false)] 10862125029 20028881600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block109 : slots 19 75 1 [(23,1,false),(43,1,false)] 206380375551 380548896000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block110 : slots 19 75 1 [(23,1,false),(43,1,false)] 3921227135469 7230429169600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block111 : slots 19 75 1 [(23,1,false),(43,1,false)] 74503315573911 137378154368000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block112 : slots 19 75 1 [(23,1,false),(43,1,false)] 1415562995904309 2610184933137600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block93 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 83349 145600 = true := by
  rw [slots]
  refine next_exp block94 ?_
  refine next_exp block101 ?_
  refine next_exp block107 ?_
  refine next_exp block108 ?_
  refine next_exp block109 ?_
  refine next_exp block110 ?_
  refine next_exp block111 ?_
  refine next_exp block112 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block114 : slots 19 75 1 [(23,1,false),(43,1,false)] 11085417 20391280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block115 : slots 19 75 1 [(23,1,false),(43,1,false)] 210622923 388453884 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block116 : slots 19 75 1 [(23,1,false),(43,1,false)] 4001835537 7381643360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block117 : slots 19 75 1 [(23,1,false),(43,1,false)] 76034875203 140252243404 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block118 : slots 19 75 1 [(23,1,false),(43,1,false)] 1444662628857 2664793644240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block119 : slots 19 75 1 [(23,1,false),(43,1,false)] 27448589948283 50631080260124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block120 : slots 19 75 1 [(23,1,false),(43,1,false)] 521523209017377 961990525961920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block113 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 583443 1019564 = true := by
  rw [slots]
  refine next_exp block114 ?_
  refine next_exp block115 ?_
  refine next_exp block116 ?_
  refine next_exp block117 ?_
  refine next_exp block118 ?_
  refine next_exp block119 ?_
  refine next_exp block120 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block122 : slots 19 75 1 [(23,1,false),(43,1,false)] 77597919 142746240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block123 : slots 19 75 1 [(23,1,false),(43,1,false)] 1474360461 2719315872 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block124 : slots 19 75 1 [(23,1,false),(43,1,false)] 28012848759 51674138880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block125 : slots 19 75 1 [(23,1,false),(43,1,false)] 532244126421 981815776032 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block126 : slots 19 75 1 [(23,1,false),(43,1,false)] 10112638401999 18654506881920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block127 : slots 19 75 1 [(23,1,false),(43,1,false)] 192140129637981 354435637893792 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block121 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 4084101 7137312 = true := by
  rw [slots]
  refine next_exp block122 ?_
  refine next_exp block123 ?_
  refine next_exp block124 ?_
  refine next_exp block125 ?_
  refine next_exp block126 ?_
  refine next_exp block127 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block128 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 28588707 49961548 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block129 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 200120949 349731200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block130 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 1400846643 2448118764 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block131 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 9805926501 17136831712 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block132 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 68641485507 119957822348 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block133 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 480490398549 839704756800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block134 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 3363432789843 5877933297964 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block135 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 23544029528901 41145533086112 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block136 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 164808206702307 288018731603148 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block137 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 1153657446916149 2016131121222400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block70 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 243 364 = true := by
  rw [slots]
  refine next_exp block71 ?_
  refine next_exp block93 ?_
  refine next_exp block113 ?_
  refine next_exp block121 ?_
  refine next_exp block128 ?_
  refine next_exp block129 ?_
  refine next_exp block130 ?_
  refine next_exp block131 ?_
  refine next_exp block132 ?_
  refine next_exp block133 ?_
  refine next_exp block134 ?_
  refine next_exp block135 ?_
  refine next_exp block136 ?_
  refine next_exp block137 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block141 : slots 19 75 1 [(43,1,false)] 15610077 29904480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block142 : slots 19 75 1 [(43,1,false)] 359031771 689049060 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block143 : slots 19 75 1 [(43,1,false)] 8257730733 15849374400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block144 : slots 19 75 1 [(43,1,false)] 189927806859 364536857220 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block145 : slots 19 75 1 [(43,1,false)] 4368339557757 8384348962080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block146 : slots 19 75 1 [(43,1,false)] 100471809828411 192840027373860 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block147 : slots 19 75 1 [(43,1,false)] 2310851626053453 4435320630844800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block140 : slots 19 75 1 [(23,1,false),(43,1,false)] 678699 1246020 = true := by
  rw [slots]
  refine next_exp block141 ?_
  refine next_exp block142 ?_
  refine next_exp block143 ?_
  refine next_exp block144 ?_
  refine next_exp block145 ?_
  refine next_exp block146 ?_
  refine next_exp block147 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block149 : slots 19 75 1 [(43,1,false)] 296591463 569680344 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block150 : slots 19 75 1 [(43,1,false)] 6821603649 13126384593 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block151 : slots 19 75 1 [(43,1,false)] 156896883927 301930582320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block152 : slots 19 75 1 [(43,1,false)] 3608628330321 6944427130041 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block153 : slots 19 75 1 [(43,1,false)] 82998451597383 159721847727624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block154 : slots 19 75 1 [(43,1,false)] 1908964386739809 3673602521472033 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block148 : slots 19 75 1 [(23,1,false),(43,1,false)] 12895281 23736681 = true := by
  rw [slots]
  refine next_exp block149 ?_
  refine next_exp block150 ?_
  refine next_exp block151 ?_
  refine next_exp block152 ?_
  refine next_exp block153 ?_
  refine next_exp block154 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block155 : slots 19 75 1 [(23,1,false),(43,1,false)] 245010339 451059240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block156 : slots 19 75 1 [(23,1,false),(43,1,false)] 4655196441 8570187861 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block157 : slots 19 75 1 [(23,1,false),(43,1,false)] 88448732379 162833631660 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block158 : slots 19 75 1 [(23,1,false),(43,1,false)] 1680525915201 3093839063841 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block159 : slots 19 75 1 [(23,1,false),(43,1,false)] 31929992388819 58782942275280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block160 : slots 19 75 1 [(23,1,false),(43,1,false)] 606669855387561 1116875903292621 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block139 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 35721 62301 = true := by
  rw [slots]
  refine next_exp block140 ?_
  refine next_exp block148 ?_
  refine next_exp block155 ?_
  refine next_exp block156 ?_
  refine next_exp block157 ?_
  refine next_exp block158 ?_
  refine next_exp block159 ?_
  refine next_exp block160 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block163 : slots 19 75 1 [(43,1,false)] 109270539 209856000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block164 : slots 19 75 1 [(43,1,false)] 2513222397 4835432000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block165 : slots 19 75 1 [(43,1,false)] 57804115131 111223680000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block166 : slots 19 75 1 [(43,1,false)] 1329494648013 2558153384000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block167 : slots 19 75 1 [(43,1,false)] 30578376904299 58837536576000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block168 : slots 19 75 1 [(43,1,false)] 703302668798877 1353263349992000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block162 : slots 19 75 1 [(23,1,false),(43,1,false)] 4750893 8744000 = true := by
  rw [slots]
  refine next_exp block163 ?_
  refine next_exp block164 ?_
  refine next_exp block165 ?_
  refine next_exp block166 ?_
  refine next_exp block167 ?_
  refine next_exp block168 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block170 : slots 19 75 1 [(43,1,false)] 2076140241 3997756800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block171 : slots 19 75 1 [(43,1,false)] 47751225543 92114979600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block172 : slots 19 75 1 [(43,1,false)] 1098278187489 2118811104000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block173 : slots 19 75 1 [(43,1,false)] 25260398312247 48732821965200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block174 : slots 19 75 1 [(43,1,false)] 580989161181681 1120855071772800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block169 : slots 19 75 1 [(23,1,false),(43,1,false)] 90266967 166573200 = true := by
  rw [slots]
  refine next_exp block170 ?_
  refine next_exp block171 ?_
  refine next_exp block172 ?_
  refine next_exp block173 ?_
  refine next_exp block174 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block175 : slots 19 75 1 [(23,1,false),(43,1,false)] 1715072373 3165328000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block176 : slots 19 75 1 [(23,1,false),(43,1,false)] 32586375087 60141669200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block177 : slots 19 75 1 [(23,1,false),(43,1,false)] 619141126653 1142692152000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block178 : slots 19 75 1 [(23,1,false),(43,1,false)] 11763681406407 21711151325200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block179 : slots 19 75 1 [(23,1,false),(43,1,false)] 223509946721733 412511875616000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block161 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 250047 437200 = true := by
  rw [slots]
  refine next_exp block162 ?_
  refine next_exp block169 ?_
  refine next_exp block175 ?_
  refine next_exp block176 ?_
  refine next_exp block177 ?_
  refine next_exp block178 ?_
  refine next_exp block179 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block181 : slots 19 75 1 [(23,1,false),(43,1,false)] 33256251 61229860 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block182 : slots 19 75 1 [(23,1,false),(43,1,false)] 631868769 1166428833 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block183 : slots 19 75 1 [(23,1,false),(43,1,false)] 12005506611 22165209320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block184 : slots 19 75 1 [(23,1,false),(43,1,false)] 228104625609 421142038573 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block185 : slots 19 75 1 [(23,1,false),(43,1,false)] 4333987886571 8001701794380 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block186 : slots 19 75 1 [(23,1,false),(43,1,false)] 82345769844849 152032337154713 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block187 : slots 19 75 1 [(23,1,false),(43,1,false)] 1564569627052131 2888614409001040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block180 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 1750329 3061493 = true := by
  rw [slots]
  refine next_exp block181 ?_
  refine next_exp block182 ?_
  refine next_exp block183 ?_
  refine next_exp block184 ?_
  refine next_exp block185 ?_
  refine next_exp block186 ?_
  refine next_exp block187 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block188 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 12252303 21431544 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block189 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 85766121 150021901 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block190 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 600362847 1050154400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block191 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 4202539929 7351081893 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block192 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 29417779503 51457574344 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block193 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 205924456521 360203021501 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block194 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 1441471195647 2521421151600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block195 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 10090298369529 17649948062293 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block196 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 70632088586703 123549636437144 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block197 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 494424620106921 864847455061101 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block138 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 729 1093 = true := by
  rw [slots]
  refine next_exp block139 ?_
  refine next_exp block161 ?_
  refine next_exp block180 ?_
  refine next_exp block188 ?_
  refine next_exp block189 ?_
  refine next_exp block190 ?_
  refine next_exp block191 ?_
  refine next_exp block192 ?_
  refine next_exp block193 ?_
  refine next_exp block194 ?_
  refine next_exp block195 ?_
  refine next_exp block196 ?_
  refine next_exp block197 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block201 : slots 19 75 1 [(43,1,false)] 46830231 89740800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block202 : slots 19 75 1 [(43,1,false)] 1077095313 2067777600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block203 : slots 19 75 1 [(43,1,false)] 24773192199 47562624000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block204 : slots 19 75 1 [(43,1,false)] 569783420577 1093944091200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block205 : slots 19 75 1 [(43,1,false)] 13105018673271 25160717836800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block206 : slots 19 75 1 [(43,1,false)] 301415429485233 578696513985600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block200 : slots 19 75 1 [(23,1,false),(43,1,false)] 2036097 3739200 = true := by
  rw [slots]
  refine next_exp block201 ?_
  refine next_exp block202 ?_
  refine next_exp block203 ?_
  refine next_exp block204 ?_
  refine next_exp block205 ?_
  refine next_exp block206 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block207 : slots 19 75 1 [(23,1,false),(43,1,false)] 38685843 71231760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block208 : slots 19 75 1 [(23,1,false),(43,1,false)] 735031017 1353590400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block209 : slots 19 75 1 [(23,1,false),(43,1,false)] 13965589323 25718404560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block210 : slots 19 75 1 [(23,1,false),(43,1,false)] 265346197137 488649873600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block211 : slots 19 75 1 [(23,1,false),(43,1,false)] 5041577745603 9284347785360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block212 : slots 19 75 1 [(23,1,false),(43,1,false)] 95789977166457 176402608108800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block213 : slots 19 75 1 [(23,1,false),(43,1,false)] 1820009566162683 3351649554254160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block199 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 107163 186960 = true := by
  rw [slots]
  refine next_exp block200 ?_
  refine next_exp block207 ?_
  refine next_exp block208 ?_
  refine next_exp block209 ?_
  refine next_exp block210 ?_
  refine next_exp block211 ?_
  refine next_exp block212 ?_
  refine next_exp block213 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block216 : slots 19 75 1 [(43,1,false)] 327811617 629760000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block217 : slots 19 75 1 [(43,1,false)] 7539667191 14510720000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block218 : slots 19 75 1 [(43,1,false)] 173412345393 333772800000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block219 : slots 19 75 1 [(43,1,false)] 3988483944039 7676800640000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block220 : slots 19 75 1 [(43,1,false)] 91735130712897 176566440960000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block221 : slots 19 75 1 [(43,1,false)] 2109908006396631 4061028168320000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block215 : slots 19 75 1 [(23,1,false),(43,1,false)] 14252679 26240000 = true := by
  rw [slots]
  refine next_exp block216 ?_
  refine next_exp block217 ?_
  refine next_exp block218 ?_
  refine next_exp block219 ?_
  refine next_exp block220 ?_
  refine next_exp block221 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block222 : slots 19 75 1 [(23,1,false),(43,1,false)] 270800901 499872000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block223 : slots 19 75 1 [(23,1,false),(43,1,false)] 5145217119 9498880000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block224 : slots 19 75 1 [(23,1,false),(43,1,false)] 97759125261 180480032000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block225 : slots 19 75 1 [(23,1,false),(43,1,false)] 1857423379959 3429121920000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block226 : slots 19 75 1 [(23,1,false),(43,1,false)] 35291044219221 65153317792000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block227 : slots 19 75 1 [(23,1,false),(43,1,false)] 670529840165199 1237913039360000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block214 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 750141 1312000 = true := by
  rw [slots]
  refine next_exp block215 ?_
  refine next_exp block222 ?_
  refine next_exp block223 ?_
  refine next_exp block224 ?_
  refine next_exp block225 ?_
  refine next_exp block226 ?_
  refine next_exp block227 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block229 : slots 19 75 1 [(23,1,false),(43,1,false)] 99768753 183745600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block230 : slots 19 75 1 [(23,1,false),(43,1,false)] 1895606307 3500353680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block231 : slots 19 75 1 [(23,1,false),(43,1,false)] 36016519833 66515907200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block232 : slots 19 75 1 [(23,1,false),(43,1,false)] 684313876827 1263811424080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block233 : slots 19 75 1 [(23,1,false),(43,1,false)] 13001963659713 24012426244800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block234 : slots 19 75 1 [(23,1,false),(43,1,false)] 247037309534547 456236107838480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block228 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 5250987 9187280 = true := by
  rw [slots]
  refine next_exp block229 ?_
  refine next_exp block230 ?_
  refine next_exp block231 ?_
  refine next_exp block232 ?_
  refine next_exp block233 ?_
  refine next_exp block234 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block235 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 36756909 64314240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block236 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 257298363 450202960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block237 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 1801088541 3151424000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block238 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 12607619787 22059971280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block239 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 88253338509 154419802240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block240 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 617773369563 1080938618960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block241 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 4324413586941 7566570336000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block242 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 30270895108587 52965992355280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block243 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 211896265760109 370761946490240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block244 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 1483273860320763 2595333625434960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block198 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 2187 3280 = true := by
  rw [slots]
  refine next_exp block199 ?_
  refine next_exp block214 ?_
  refine next_exp block228 ?_
  refine next_exp block235 ?_
  refine next_exp block236 ?_
  refine next_exp block237 ?_
  refine next_exp block238 ?_
  refine next_exp block239 ?_
  refine next_exp block240 ?_
  refine next_exp block241 ?_
  refine next_exp block242 ?_
  refine next_exp block243 ?_
  refine next_exp block244 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block247 : slots 19 75 1 [(23,1,false),(43,1,false)] 6108291 11218740 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block248 : slots 19 75 1 [(23,1,false),(43,1,false)] 116057529 213716997 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block249 : slots 19 75 1 [(23,1,false),(43,1,false)] 2205093051 4061183880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block250 : slots 19 75 1 [(23,1,false),(43,1,false)] 41896767969 77163054657 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block251 : slots 19 75 1 [(23,1,false),(43,1,false)] 796038591411 1466098599420 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block252 : slots 19 75 1 [(23,1,false),(43,1,false)] 15124733236809 27855873949917 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block253 : slots 19 75 1 [(23,1,false),(43,1,false)] 287369931499371 529261605609360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block246 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 321489 560937 = true := by
  rw [slots]
  refine next_exp block247 ?_
  refine next_exp block248 ?_
  refine next_exp block249 ?_
  refine next_exp block250 ?_
  refine next_exp block251 ?_
  refine next_exp block252 ?_
  refine next_exp block253 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block255 : slots 19 75 1 [(23,1,false),(43,1,false)] 42758037 78728000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block256 : slots 19 75 1 [(23,1,false),(43,1,false)] 812402703 1499768400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block257 : slots 19 75 1 [(23,1,false),(43,1,false)] 15435651357 28499536000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block258 : slots 19 75 1 [(23,1,false),(43,1,false)] 293277375783 541495120400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block259 : slots 19 75 1 [(23,1,false),(43,1,false)] 5572270139877 10288411224000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block260 : slots 19 75 1 [(23,1,false),(43,1,false)] 105873132657663 195479817192400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block261 : slots 19 75 1 [(23,1,false),(43,1,false)] 2011589520495597 3714116530592000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block254 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 2250423 3936400 = true := by
  rw [slots]
  refine next_exp block255 ?_
  refine next_exp block256 ?_
  refine next_exp block257 ?_
  refine next_exp block258 ?_
  refine next_exp block259 ?_
  refine next_exp block260 ?_
  refine next_exp block261 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block262 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 15752961 27564641 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block263 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 110270727 192962328 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block264 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 771895089 1350746137 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block265 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 5403265623 9455232800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block266 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 37822859361 66186639441 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block267 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 264760015527 463306485928 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block268 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 1853320108689 3243145411337 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block269 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 12973240760823 22702017889200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block270 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 90812685325761 158914125234241 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block271 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 635688797280327 1112398876649528 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block245 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 6561 9841 = true := by
  rw [slots]
  refine next_exp block246 ?_
  refine next_exp block254 ?_
  refine next_exp block262 ?_
  refine next_exp block263 ?_
  refine next_exp block264 ?_
  refine next_exp block265 ?_
  refine next_exp block266 ?_
  refine next_exp block267 ?_
  refine next_exp block268 ?_
  refine next_exp block269 ?_
  refine next_exp block270 ?_
  refine next_exp block271 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block274 : slots 19 75 1 [(23,1,false),(43,1,false)] 18324873 33657360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block275 : slots 19 75 1 [(23,1,false),(43,1,false)] 348172587 641172708 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block276 : slots 19 75 1 [(23,1,false),(43,1,false)] 6615279153 12183964320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block277 : slots 19 75 1 [(23,1,false),(43,1,false)] 125690303907 231497004948 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block278 : slots 19 75 1 [(23,1,false),(43,1,false)] 2388115774233 4398444776880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block279 : slots 19 75 1 [(23,1,false),(43,1,false)] 45374199710427 83570452443588 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block280 : slots 19 75 1 [(23,1,false),(43,1,false)] 862109794498113 1587838598111040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block273 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 964467 1682868 = true := by
  rw [slots]
  refine next_exp block274 ?_
  refine next_exp block275 ?_
  refine next_exp block276 ?_
  refine next_exp block277 ?_
  refine next_exp block278 ?_
  refine next_exp block279 ?_
  refine next_exp block280 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block282 : slots 19 75 1 [(23,1,false),(43,1,false)] 128274111 236192000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block283 : slots 19 75 1 [(23,1,false),(43,1,false)] 2437208109 4499457600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block284 : slots 19 75 1 [(23,1,false),(43,1,false)] 46306954071 85501504000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block285 : slots 19 75 1 [(23,1,false),(43,1,false)] 879832127349 1624540385600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block286 : slots 19 75 1 [(23,1,false),(43,1,false)] 16716810419631 30866279136000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block287 : slots 19 75 1 [(23,1,false),(43,1,false)] 317619397972989 586459315393600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block281 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 6751269 11809600 = true := by
  rw [slots]
  refine next_exp block282 ?_
  refine next_exp block283 ?_
  refine next_exp block284 ?_
  refine next_exp block285 ?_
  refine next_exp block286 ?_
  refine next_exp block287 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block288 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 47258883 82696724 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block289 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 330812181 578906592 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block290 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 2315685267 4052375668 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block291 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 16209796869 28366659200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block292 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 113468578083 198566643924 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block293 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 794280046581 1389966536992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block294 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 5559960326067 9729765788468 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block295 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 38919722282469 68108360548800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block296 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 272438055977283 476758523871124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block297 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 1907066391840981 3337309667127392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block272 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 19683 29524 = true := by
  rw [slots]
  refine next_exp block273 ?_
  refine next_exp block281 ?_
  refine next_exp block288 ?_
  refine next_exp block289 ?_
  refine next_exp block290 ?_
  refine next_exp block291 ?_
  refine next_exp block292 ?_
  refine next_exp block293 ?_
  refine next_exp block294 ?_
  refine next_exp block295 ?_
  refine next_exp block296 ?_
  refine next_exp block297 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block300 : slots 19 75 1 [(23,1,false),(43,1,false)] 54974619 100973220 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block301 : slots 19 75 1 [(23,1,false),(43,1,false)] 1044517761 1923539841 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block302 : slots 19 75 1 [(23,1,false),(43,1,false)] 19845837459 36552305640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block303 : slots 19 75 1 [(23,1,false),(43,1,false)] 377070911721 694498855821 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block304 : slots 19 75 1 [(23,1,false),(43,1,false)] 7164347322699 13195483309260 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block305 : slots 19 75 1 [(23,1,false),(43,1,false)] 136122599131281 250714187924601 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block299 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 2893401 5048661 = true := by
  rw [slots]
  refine next_exp block300 ?_
  refine next_exp block301 ?_
  refine next_exp block302 ?_
  refine next_exp block303 ?_
  refine next_exp block304 ?_
  refine next_exp block305 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block306 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 20253807 35429200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block307 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 141776649 248092973 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block308 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 992436543 1736739384 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block309 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 6947055801 12157264261 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block310 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 48629390607 85100938400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block311 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 340405734249 595706657373 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block312 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 2382840139743 4169946690184 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block313 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 16679880978201 29189626919861 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block314 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 116759166847407 204327388527600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block315 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 817314167931849 1430291719781773 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block298 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 59049 88573 = true := by
  rw [slots]
  refine next_exp block299 ?_
  refine next_exp block306 ?_
  refine next_exp block307 ?_
  refine next_exp block308 ?_
  refine next_exp block309 ?_
  refine next_exp block310 ?_
  refine next_exp block311 ?_
  refine next_exp block312 ?_
  refine next_exp block313 ?_
  refine next_exp block314 ?_
  refine next_exp block315 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block317 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 8680203 15146040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block318 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 60761421 106288000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block319 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 425329947 744281720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block320 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 2977309629 5210237760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block321 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 20841167403 36471930040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block322 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 145888171821 255303776000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block323 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 1021217202747 1787126697720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block324 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 7148520419229 12509887149760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block325 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 50039642934603 87569210314040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block326 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 350277500542221 612984472464000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block316 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 177147 265720 = true := by
  rw [slots]
  refine next_exp block317 ?_
  refine next_exp block318 ?_
  refine next_exp block319 ?_
  refine next_exp block320 ?_
  refine next_exp block321 ?_
  refine next_exp block322 ?_
  refine next_exp block323 ?_
  refine next_exp block324 ?_
  refine next_exp block325 ?_
  refine next_exp block326 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block328 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 26040609 45438177 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block329 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 182284263 318864400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block330 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 1275989841 2232847961 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block331 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 8931928887 15630732888 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block332 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 62523502209 109415927377 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block333 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 437664515463 765912288800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block334 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 3063651608241 5361386818761 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block335 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 21445561257687 37529708528488 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block336 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 150118928803809 262707960496577 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block337 : slots 19 75 1 [(19,1,false),(23,1,false),(43,1,false)] 1050832501626663 1838955724273200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block327 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 531441 797161 = true := by
  rw [slots]
  refine next_exp block328 ?_
  refine next_exp block329 ?_
  refine next_exp block330 ?_
  refine next_exp block331 ?_
  refine next_exp block332 ?_
  refine next_exp block333 ?_
  refine next_exp block334 ?_
  refine next_exp block335 ?_
  refine next_exp block336 ?_
  refine next_exp block337 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block338 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 1594323 2391484 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block339 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 4782969 7174453 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block340 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 14348907 21523360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block341 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 43046721 64570081 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block342 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 129140163 193710244 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block343 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 387420489 581130733 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block344 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 1162261467 1743392200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block345 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 3486784401 5230176601 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block346 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 10460353203 15690529804 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block347 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 31381059609 47071589413 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block348 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 94143178827 141214768240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block349 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 282429536481 423644304721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block350 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 847288609443 1270932914164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block351 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 2541865828329 3812798742493 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block352 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 7625597484987 11438396227480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block353 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 22876792454961 34315188682441 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block354 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 68630377364883 102945566047324 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block355 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 205891132094649 308836698141973 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block356 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 617673396283947 926510094425920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block357 : slots 19 75 1 [(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 1853020188851841 2779530283277761 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma all331 : slots 19 75 1 [(3,3,false),(7,2,false),(19,1,false),(23,1,false),(43,1,false)] 1 1 = true := by
  rw [slots]
  refine next_exp block1 ?_
  refine next_exp block17 ?_
  refine next_exp block70 ?_
  refine next_exp block138 ?_
  refine next_exp block198 ?_
  refine next_exp block245 ?_
  refine next_exp block272 ?_
  refine next_exp block298 ?_
  refine next_exp block316 ?_
  refine next_exp block327 ?_
  refine next_exp block338 ?_
  refine next_exp block339 ?_
  refine next_exp block340 ?_
  refine next_exp block341 ?_
  refine next_exp block342 ?_
  refine next_exp block343 ?_
  refine next_exp block344 ?_
  refine next_exp block345 ?_
  refine next_exp block346 ?_
  refine next_exp block347 ?_
  refine next_exp block348 ?_
  refine next_exp block349 ?_
  refine next_exp block350 ?_
  refine next_exp block351 ?_
  refine next_exp block352 ?_
  refine next_exp block353 ?_
  refine next_exp block354 ?_
  refine next_exp block355 ?_
  refine next_exp block356 ?_
  refine next_exp block357 ?_
  exact max_exp (by decide +kernel)

end FillExcess

open FillExcess

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, t0, _, ⟨_, rfl, le0, _⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 75 ys := hy
  let X := 1 * (3:ℕ)^t0 * (7:ℕ)^t1 * (19:ℕ)^t2 * (23:ℕ)^t3 * (43:ℕ)^t4
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b5 : X*(75^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b5
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (43:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (23:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=3) (by decide) all331 le0 (by simp) b1
  have tab2 := pick_slot (p:=7) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=23) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=43) (r:=1) (by decide) tab4 le4 (by simp) b5
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 t0
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 23 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 43 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=23) t3 hp4 (by decide) (by decide))) su4 t4
  have cop (x : ℕ) (hx : x.Prime) (kx : 75 ≤ x) : Nat.Coprime X x := by
    exact ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=23) t3 hx (by decide) (by omega))).mul_left (cp (p:=43) t4 hx (by decide) (by omega)))
  obtain ⟨den0,dm0,po0⟩ := lift_dense start (by decide : 1 < 3) (dvd_refl 24860493) res3 (by decide : 0 < (24860493:ℕ)) (by decide +kernel) (t0-3)
  obtain ⟨den1,dm1,po1⟩ := lift_dense den0 (by decide : 1 < 7) dm0 res7 po0 (by decide +kernel) (t1-2)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 23) dm2 res23 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 43) dm3 res43 po3 (by decide +kernel) (t4-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 3 3 t0 le0,factor 7 2 t1 le1,factor 19 1 t2 le2,factor 23 1 t3 le3,factor 43 1 t4 le4]
    convert den4 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 75) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su5 full tab5 hn hw hd
