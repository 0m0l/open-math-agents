import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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


def small : List ℕ := [1, 3, 7, 9, 11, 21, 27, 31]
def middle : List ℕ := [33, 37, 63, 77, 81, 93, 99, 111, 189, 217, 231, 259, 279, 297, 333, 341, 407, 567, 651, 693, 777, 837, 891, 999, 1023, 1147, 1221, 1953, 2079, 2331, 2387, 2511, 2849, 2997, 3069, 3441, 3663, 5859, 6237, 6993, 7161, 8029, 8547, 9207, 10323, 10989, 12617, 17577, 20979, 21483, 24087, 25641, 27621, 30969, 32967, 37851, 64449, 72261, 76923, 88319, 92907, 113553, 193347, 216783, 230769, 264957, 340659, 650349, 794871, 1021977, 2384613]

set_option maxHeartbeats 1600000 in
lemma start : Dense 27 7153839 :=
  checked small middle 27 (7153839/2) 57 7153839 (by decide +kernel) (by decide +kernel)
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


lemma res3 : Rep 7153839 3 8 :=
  rep_checked 7153839 3 8 [1, 7] (fun i => ([0, 1, 8] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 7153839 31 57 :=
  rep_checked 7153839 31 57 [1, 3, 7, 9, 11, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 57, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res37 : Rep 7153839 37 63 :=
  rep_checked 7153839 37 63 [1, 3, 7, 9, 11, 21, 27] (fun i => ([0, 1, 39, 3, 4, 42, 43, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 63, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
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
lemma block5 : slots 27 129 1 [] 7153839 14125056 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 27 129 1 [] 264692043 522998784 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 27 129 1 [] 9793605591 19351326720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 27 129 1 [] 362363406867 715999460352 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 27 129 1 [] 13407446054079 26491980404736 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 27 129 1 [(37,1,false)] 193347 371712 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block6 ?_
  refine next_exp block7 ?_
  refine next_exp block8 ?_
  refine next_exp block9 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block11 : slots 27 129 1 [] 221769009 438318144 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 27 129 1 [] 8205453333 16229306016 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 27 129 1 [] 303601773321 600495857280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 27 129 1 [] 11233265612877 22218358254048 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 27 129 1 [] 415630827676449 822079266934464 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 27 129 1 [(37,1,false)] 5993757 11534688 = true := by
  rw [slots]
  refine next_exp block11 ?_
  refine next_exp block12 ?_
  refine next_exp block13 ?_
  refine next_exp block14 ?_
  refine next_exp block15 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block16 : slots 27 129 1 [(37,1,false)] 185806467 357586944 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 27 129 1 [(37,1,false)] 5760000477 11085206880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 27 129 1 [(37,1,false)] 178560014787 343641424896 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block19 : slots 27 129 1 [(37,1,false)] 5535360458397 10652884183392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 27 129 1 [(37,1,false)] 171596174210307 330239409696768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 27 129 1 [(31,1,false),(37,1,false)] 6237 11616 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block10 ?_
  refine next_exp block16 ?_
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  refine next_exp block20 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block2 : slots 27 129 1 [(11,1,true),(31,1,false),(37,1,false)] 567 968 = true := by
  rw [slots]
  exact unchanged block3

set_option maxHeartbeats 6400000 in
lemma block1 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 81 121 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma block25 : slots 27 129 1 [] 21461517 42491904 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block26 : slots 27 129 1 [] 794076129 1573318656 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 27 129 1 [] 29380816773 58213908480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 27 129 1 [] 1087090220601 2153915731968 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 27 129 1 [] 40222338162237 79694883201024 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 27 129 1 [(37,1,false)] 580041 1118208 = true := by
  rw [slots]
  refine next_exp block25 ?_
  refine next_exp block26 ?_
  refine next_exp block27 ?_
  refine next_exp block28 ?_
  refine next_exp block29 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block31 : slots 27 129 1 [] 665307027 1318576896 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 27 129 1 [] 24616359999 48822044544 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 27 129 1 [] 910805319963 1806450347520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 27 129 1 [] 33699796838631 66838697557632 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 27 129 1 [(37,1,false)] 17981271 34699392 = true := by
  rw [slots]
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block36 : slots 27 129 1 [] 20624517837 40877211648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block37 : slots 27 129 1 [] 763107159969 1513532547072 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 27 129 1 [] 28234964918853 56001779957760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 27 129 1 [(37,1,false)] 557419401 1075716096 = true := by
  rw [slots]
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block39 : slots 27 129 1 [(37,1,false)] 17280001431 33347233920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 27 129 1 [(37,1,false)] 535680044361 1033764286464 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 27 129 1 [(37,1,false)] 16606081375191 32046692915328 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 27 129 1 [(31,1,false),(37,1,false)] 18711 34944 = true := by
  rw [slots]
  refine next_exp block24 ?_
  refine next_exp block30 ?_
  refine next_exp block35 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  refine next_exp block41 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block22 : slots 27 129 1 [(11,1,true),(31,1,false),(37,1,false)] 1701 2912 = true := by
  rw [slots]
  exact unchanged block23

set_option maxHeartbeats 6400000 in
lemma block21 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 243 364 = true := by
  rw [slots]
  exact unchanged block22

set_option maxHeartbeats 6400000 in
lemma row47 : screen (nextPrime 27 0 64384551 127592448) 129 122 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row48 : screen (nextPrime 27 0 64384551 127592448) 251 78 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block46 : slots 27 129 1 [] 64384551 127592448 = true := by
  rw [slots]
  exact many_cert (L:=328) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=122) (n:=78) row47 row48)

set_option maxHeartbeats 6400000 in
lemma row50 : screen (nextPrime 27 0 2382228387 4724278272) 129 128 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row51 : screen (nextPrime 27 0 2382228387 4724278272) 257 99 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 27 129 1 [] 2382228387 4724278272 = true := by
  rw [slots]
  exact many_cert (L:=355) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=128) (n:=99) row50 row51)

set_option maxHeartbeats 6400000 in
lemma block52 : slots 27 129 1 [] 88142450319 174801653760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block53 : slots 27 129 1 [] 3261270661803 6467664546816 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block54 : slots 27 129 1 [] 120667014486711 239303591589888 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block45 : slots 27 129 1 [(37,1,false)] 1740123 3357696 = true := by
  rw [slots]
  refine next_exp block46 ?_
  refine next_exp block49 ?_
  refine next_exp block52 ?_
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row57 : screen (nextPrime 27 0 1995921081 3959353152) 129 64 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row58 : screen (nextPrime 27 0 1995921081 3959353152) 193 176 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block56 : slots 27 129 1 [] 1995921081 3959353152 = true := by
  rw [slots]
  exact many_cert (L:=368) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=64) (n:=176) row57 row58)

set_option maxHeartbeats 6400000 in
lemma row60 : screen (nextPrime 27 0 73849079997 146600260128) 129 94 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row61 : screen (nextPrime 27 0 73849079997 146600260128) 223 181 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block59 : slots 27 129 1 [] 73849079997 146600260128 = true := by
  rw [slots]
  exact many_cert (L:=403) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=94) (n:=181) row60 row61)

set_option maxHeartbeats 6400000 in
lemma block62 : slots 27 129 1 [] 2732415959889 5424313818240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block63 : slots 27 129 1 [] 101099390515893 200699715468384 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block55 : slots 27 129 1 [(37,1,false)] 53943813 104193504 = true := by
  rw [slots]
  refine next_exp block56 ?_
  refine next_exp block59 ?_
  refine next_exp block62 ?_
  refine next_exp block63 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block65 : slots 27 129 1 [] 61873553511 122743934976 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block66 : slots 27 129 1 [] 2289321479907 4544755697664 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block67 : slots 27 129 1 [] 84704894756559 168159190917120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block64 : slots 27 129 1 [(37,1,false)] 1672258203 3230103552 = true := by
  rw [slots]
  refine next_exp block65 ?_
  refine next_exp block66 ?_
  refine next_exp block67 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block68 : slots 27 129 1 [(37,1,false)] 51840004293 100133315040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block69 : slots 27 129 1 [(37,1,false)] 1607040133083 3104132871168 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block70 : slots 27 129 1 [(37,1,false)] 49818244125573 96228119111136 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 27 129 1 [(31,1,false),(37,1,false)] 56133 104928 = true := by
  rw [slots]
  refine next_exp block45 ?_
  refine next_exp block55 ?_
  refine next_exp block64 ?_
  refine next_exp block68 ?_
  refine next_exp block69 ?_
  refine next_exp block70 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block43 : slots 27 129 1 [(11,1,true),(31,1,false),(37,1,false)] 5103 8744 = true := by
  rw [slots]
  exact unchanged block44

set_option maxHeartbeats 6400000 in
lemma block42 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 729 1093 = true := by
  rw [slots]
  exact unchanged block43

set_option maxHeartbeats 6400000 in
lemma row76 : screen (nextPrime 27 0 193153653 382894080) 129 98 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row77 : screen (nextPrime 27 0 193153653 382894080) 227 113 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block75 : slots 27 129 1 [] 193153653 382894080 = true := by
  rw [slots]
  exact many_cert (L:=339) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=98) (n:=113) row76 row77)

set_option maxHeartbeats 6400000 in
lemma row79 : screen (nextPrime 27 0 7146685161 14177157120) 129 98 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row80 : screen (nextPrime 27 0 7146685161 14177157120) 227 142 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block78 : slots 27 129 1 [] 7146685161 14177157120 = true := by
  rw [slots]
  exact many_cert (L:=368) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=98) (n:=142) row79 row80)

set_option maxHeartbeats 6400000 in
lemma block81 : slots 27 129 1 [] 264427350957 524564889600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block82 : slots 27 129 1 [] 9783811985409 19408910991360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block83 : slots 27 129 1 [] 362001043460133 718129716756480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block74 : slots 27 129 1 [(37,1,false)] 5220369 10076160 = true := by
  rw [slots]
  refine next_exp block75 ?_
  refine next_exp block78 ?_
  refine next_exp block81 ?_
  refine next_exp block82 ?_
  refine next_exp block83 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row86 : screen (nextPrime 27 0 5987763243 11881681920) 129 44 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row87 : screen (nextPrime 27 0 5987763243 11881681920) 173 210 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block85 : slots 27 129 1 [] 5987763243 11881681920 = true := by
  rw [slots]
  exact many_cert (L:=382) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=44) (n:=210) row86 row87)

set_option maxHeartbeats 6400000 in
lemma block88 : slots 27 129 1 [] 221547239991 439934906880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block89 : slots 27 129 1 [] 8197247879667 16277904230400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block90 : slots 27 129 1 [] 303298171547679 602282769200640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block84 : slots 27 129 1 [(37,1,false)] 161831439 312675840 = true := by
  rw [slots]
  refine next_exp block85 ?_
  refine next_exp block88 ?_
  refine next_exp block89 ?_
  refine next_exp block90 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block92 : slots 27 129 1 [] 185620660533 368344104960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block93 : slots 27 129 1 [] 6867964439721 13638425149440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block94 : slots 27 129 1 [] 254114684269677 504631423795200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block91 : slots 27 129 1 [(37,1,false)] 5016774609 9693265920 = true := by
  rw [slots]
  refine next_exp block92 ?_
  refine next_exp block93 ?_
  refine next_exp block94 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block95 : slots 27 129 1 [(37,1,false)] 155520012879 300491558400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block96 : slots 27 129 1 [(37,1,false)] 4821120399249 9315238625280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block97 : slots 27 129 1 [(37,1,false)] 149454732376719 288772397698560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block73 : slots 27 129 1 [(31,1,false),(37,1,false)] 168399 314880 = true := by
  rw [slots]
  refine next_exp block74 ?_
  refine next_exp block84 ?_
  refine next_exp block91 ?_
  refine next_exp block95 ?_
  refine next_exp block96 ?_
  refine next_exp block97 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block72 : slots 27 129 1 [(11,1,true),(31,1,false),(37,1,false)] 15309 26240 = true := by
  rw [slots]
  exact unchanged block73

set_option maxHeartbeats 6400000 in
lemma block71 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 2187 3280 = true := by
  rw [slots]
  exact unchanged block72

set_option maxHeartbeats 6400000 in
lemma row103 : screen (nextPrime 27 0 579460959 1148798976) 129 110 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row104 : screen (nextPrime 27 0 579460959 1148798976) 239 105 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block102 : slots 27 129 1 [] 579460959 1148798976 = true := by
  rw [slots]
  exact many_cert (L:=343) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=110) (n:=105) row103 row104)

set_option maxHeartbeats 6400000 in
lemma row106 : screen (nextPrime 27 0 21440055483 42535793664) 129 110 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row107 : screen (nextPrime 27 0 21440055483 42535793664) 239 135 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block105 : slots 27 129 1 [] 21440055483 42535793664 = true := by
  rw [slots]
  exact many_cert (L:=373) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=110) (n:=135) row106 row107)

set_option maxHeartbeats 6400000 in
lemma block108 : slots 27 129 1 [] 793282052871 1573854597120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block109 : slots 27 129 1 [] 29351435956227 58232650324992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block101 : slots 27 129 1 [(37,1,false)] 15661107 30231552 = true := by
  rw [slots]
  refine next_exp block102 ?_
  refine next_exp block105 ?_
  refine next_exp block108 ?_
  refine next_exp block109 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row112 : screen (nextPrime 27 0 17963289729 35648668224) 129 44 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row113 : screen (nextPrime 27 0 17963289729 35648668224) 173 215 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block111 : slots 27 129 1 [] 17963289729 35648668224 = true := by
  rw [slots]
  exact many_cert (L:=387) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=44) (n:=215) row112 row113)

set_option maxHeartbeats 6400000 in
lemma block114 : slots 27 129 1 [] 664641719973 1319938847136 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block115 : slots 27 129 1 [] 24591743639001 48838675466880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block110 : slots 27 129 1 [(37,1,false)] 485494317 938122848 = true := by
  rw [slots]
  refine next_exp block111 ?_
  refine next_exp block114 ?_
  refine next_exp block115 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block116 : slots 27 129 1 [(37,1,false)] 15050323827 29082753024 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block117 : slots 27 129 1 [(37,1,false)] 466560038637 901566288480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block118 : slots 27 129 1 [(37,1,false)] 14463361197747 27948555887616 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block119 : slots 27 129 1 [(37,1,false)] 448364197130157 866405233460832 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block100 : slots 27 129 1 [(31,1,false),(37,1,false)] 505197 944736 = true := by
  rw [slots]
  refine next_exp block101 ?_
  refine next_exp block110 ?_
  refine next_exp block116 ?_
  refine next_exp block117 ?_
  refine next_exp block118 ?_
  refine next_exp block119 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block99 : slots 27 129 1 [(11,1,true),(31,1,false),(37,1,false)] 45927 78728 = true := by
  rw [slots]
  exact unchanged block100

set_option maxHeartbeats 6400000 in
lemma block98 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 6561 9841 = true := by
  rw [slots]
  exact unchanged block99

set_option maxHeartbeats 6400000 in
lemma block124 : slots 27 129 1 [] 1738382877 3446513664 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row126 : screen (nextPrime 27 0 64320166449 127611703296) 129 188 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row127 : screen (nextPrime 27 0 64320166449 127611703296) 317 59 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block125 : slots 27 129 1 [] 64320166449 127611703296 = true := by
  rw [slots]
  exact many_cert (L:=375) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=188) (n:=59) row126 row127)

set_option maxHeartbeats 6400000 in
lemma block128 : slots 27 129 1 [] 2379846158613 4721723719680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block129 : slots 27 129 1 [] 88054307868681 174703868325888 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block123 : slots 27 129 1 [(37,1,false)] 46983321 90697728 = true := by
  rw [slots]
  refine next_exp block124 ?_
  refine next_exp block125 ?_
  refine next_exp block128 ?_
  refine next_exp block129 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row132 : screen (nextPrime 27 0 53889869187 106949627136) 129 68 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row133 : screen (nextPrime 27 0 53889869187 106949627136) 197 193 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block131 : slots 27 129 1 [] 53889869187 106949627136 = true := by
  rw [slots]
  exact many_cert (L:=389) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=68) (n:=193) row132 row133)

set_option maxHeartbeats 6400000 in
lemma block134 : slots 27 129 1 [] 1993925159919 3959950667904 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block135 : slots 27 129 1 [] 73775230917003 146520989176320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block130 : slots 27 129 1 [(37,1,false)] 1456482951 2814463872 = true := by
  rw [slots]
  refine next_exp block131 ?_
  refine next_exp block134 ?_
  refine next_exp block135 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block136 : slots 27 129 1 [(37,1,false)] 45150971481 87251214336 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block137 : slots 27 129 1 [(37,1,false)] 1399680115911 2704790478720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block138 : slots 27 129 1 [(37,1,false)] 43390083593241 83848507674624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block122 : slots 27 129 1 [(31,1,false),(37,1,false)] 1515591 2834304 = true := by
  rw [slots]
  refine next_exp block123 ?_
  refine next_exp block130 ?_
  refine next_exp block136 ?_
  refine next_exp block137 ?_
  refine next_exp block138 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block121 : slots 27 129 1 [(11,1,true),(31,1,false),(37,1,false)] 137781 236192 = true := by
  rw [slots]
  exact unchanged block122

set_option maxHeartbeats 6400000 in
lemma block120 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 19683 29524 = true := by
  rw [slots]
  exact unchanged block121

set_option maxHeartbeats 6400000 in
lemma block143 : slots 27 129 1 [] 5215148631 10339657728 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block144 : slots 27 129 1 [] 192960499347 382839432192 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block145 : slots 27 129 1 [] 7139538475839 14165331087360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block146 : slots 27 129 1 [] 264162923606043 524117522328576 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block142 : slots 27 129 1 [(37,1,false)] 140949963 272096256 = true := by
  rw [slots]
  refine next_exp block143 ?_
  refine next_exp block144 ?_
  refine next_exp block145 ?_
  refine next_exp block146 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block148 : slots 27 129 1 [] 161669607561 320852503872 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block149 : slots 27 129 1 [] 5981775479757 11879986130208 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block150 : slots 27 129 1 [] 221325692751009 439567930304640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block147 : slots 27 129 1 [(37,1,false)] 4369448853 8443486944 = true := by
  rw [slots]
  refine next_exp block148 ?_
  refine next_exp block149 ?_
  refine next_exp block150 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block151 : slots 27 129 1 [(37,1,false)] 135452914443 261756598272 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block152 : slots 27 129 1 [(37,1,false)] 4199040347733 8114463049440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block153 : slots 27 129 1 [(37,1,false)] 130170250779723 251548363035648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block141 : slots 27 129 1 [(31,1,false),(37,1,false)] 4546773 8503008 = true := by
  rw [slots]
  refine next_exp block142 ?_
  refine next_exp block147 ?_
  refine next_exp block151 ?_
  refine next_exp block152 ?_
  refine next_exp block153 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block140 : slots 27 129 1 [(11,1,true),(31,1,false),(37,1,false)] 413343 708584 = true := by
  rw [slots]
  exact unchanged block141

set_option maxHeartbeats 6400000 in
lemma block139 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 59049 88573 = true := by
  rw [slots]
  exact unchanged block140

set_option maxHeartbeats 6400000 in
lemma block158 : slots 27 129 1 [] 15645445893 31019089920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block159 : slots 27 129 1 [] 578881498041 1148522618880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block160 : slots 27 129 1 [] 21418615427517 42496153190400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block157 : slots 27 129 1 [(37,1,false)] 422849889 816291840 = true := by
  rw [slots]
  refine next_exp block158 ?_
  refine next_exp block159 ?_
  refine next_exp block160 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block162 : slots 27 129 1 [] 485008822683 962561134080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block163 : slots 27 129 1 [] 17945326439271 35640092517120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block161 : slots 27 129 1 [(37,1,false)] 13108346559 25330556160 = true := by
  rw [slots]
  refine next_exp block162 ?_
  refine next_exp block163 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block164 : slots 27 129 1 [(37,1,false)] 406358743329 785272750080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block165 : slots 27 129 1 [(37,1,false)] 12597121043199 24343480761600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block166 : slots 27 129 1 [(37,1,false)] 390510752339169 754647929118720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block156 : slots 27 129 1 [(31,1,false),(37,1,false)] 13640319 25509120 = true := by
  rw [slots]
  refine next_exp block157 ?_
  refine next_exp block161 ?_
  refine next_exp block164 ?_
  refine next_exp block165 ?_
  refine next_exp block166 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block155 : slots 27 129 1 [(11,1,true),(31,1,false),(37,1,false)] 1240029 2125760 = true := by
  rw [slots]
  exact unchanged block156

set_option maxHeartbeats 6400000 in
lemma block154 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 177147 265720 = true := by
  rw [slots]
  exact unchanged block155

set_option maxHeartbeats 6400000 in
lemma block171 : slots 27 129 1 [] 46936337679 93057386496 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block172 : slots 27 129 1 [] 1736644494123 3445572178944 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block173 : slots 27 129 1 [] 64255846282551 127488619499520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block170 : slots 27 129 1 [(37,1,false)] 1268549667 2448878592 = true := by
  rw [slots]
  refine next_exp block171 ?_
  refine next_exp block172 ?_
  refine next_exp block173 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block174 : slots 27 129 1 [(37,1,false)] 39325039677 75991763808 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block175 : slots 27 129 1 [(37,1,false)] 1219076229987 2355821205504 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block176 : slots 27 129 1 [(37,1,false)] 37791363129597 73030533898080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block169 : slots 27 129 1 [(31,1,false),(37,1,false)] 40920957 76527456 = true := by
  rw [slots]
  refine next_exp block170 ?_
  refine next_exp block174 ?_
  refine next_exp block175 ?_
  refine next_exp block176 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block168 : slots 27 129 1 [(11,1,true),(31,1,false),(37,1,false)] 3720087 6377288 = true := by
  rw [slots]
  exact unchanged block169

set_option maxHeartbeats 6400000 in
lemma block167 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 531441 797161 = true := by
  rw [slots]
  exact unchanged block168

set_option maxHeartbeats 6400000 in
lemma block181 : slots 27 129 1 [] 140809013037 279172276224 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block182 : slots 27 129 1 [] 5209933482369 10336720859136 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block183 : slots 27 129 1 [] 192767538847653 382466018426880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block180 : slots 27 129 1 [(37,1,false)] 3805649001 7346638848 = true := by
  rw [slots]
  refine next_exp block181 ?_
  refine next_exp block182 ?_
  refine next_exp block183 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block184 : slots 27 129 1 [(37,1,false)] 117975119031 227975386752 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block185 : slots 27 129 1 [(37,1,false)] 3657228689961 7067466571776 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block186 : slots 27 129 1 [(37,1,false)] 113374089388791 219091693307520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block179 : slots 27 129 1 [(31,1,false),(37,1,false)] 122762871 229582464 = true := by
  rw [slots]
  refine next_exp block180 ?_
  refine next_exp block184 ?_
  refine next_exp block185 ?_
  refine next_exp block186 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block178 : slots 27 129 1 [(11,1,true),(31,1,false),(37,1,false)] 11160261 19131872 = true := by
  rw [slots]
  exact unchanged block179

set_option maxHeartbeats 6400000 in
lemma block177 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 1594323 2391484 = true := by
  rw [slots]
  exact unchanged block178

set_option maxHeartbeats 6400000 in
lemma block190 : slots 27 129 1 [(37,1,false)] 11416947003 22039919616 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block191 : slots 27 129 1 [(37,1,false)] 353925357093 683926255584 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block192 : slots 27 129 1 [(37,1,false)] 10971686069883 21202402670592 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block193 : slots 27 129 1 [(37,1,false)] 340122268166373 657275171535840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block189 : slots 27 129 1 [(31,1,false),(37,1,false)] 368288613 688747488 = true := by
  rw [slots]
  refine next_exp block190 ?_
  refine next_exp block191 ?_
  refine next_exp block192 ?_
  refine next_exp block193 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block188 : slots 27 129 1 [(11,1,true),(31,1,false),(37,1,false)] 33480783 57395624 = true := by
  rw [slots]
  exact unchanged block189

set_option maxHeartbeats 6400000 in
lemma block187 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 4782969 7174453 = true := by
  rw [slots]
  exact unchanged block188

set_option maxHeartbeats 6400000 in
lemma block194 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 14348907 21523360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block195 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 43046721 64570081 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block196 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 129140163 193710244 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block197 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 387420489 581130733 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block198 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 1162261467 1743392200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block199 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 3486784401 5230176601 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block200 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 10460353203 15690529804 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block201 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 31381059609 47071589413 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block202 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 94143178827 141214768240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block203 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 282429536481 423644304721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block204 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 847288609443 1270932914164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block205 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 2541865828329 3812798742493 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block206 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 7625597484987 11438396227480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block207 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 22876792454961 34315188682441 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block208 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 68630377364883 102945566047324 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block209 : slots 27 129 1 [(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 205891132094649 308836698141973 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma all295 : slots 27 129 1 [(3,4,false),(7,1,true),(11,1,true),(31,1,false),(37,1,false)] 1 1 = true := by
  rw [slots]
  refine next_exp block1 ?_
  refine next_exp block21 ?_
  refine next_exp block42 ?_
  refine next_exp block71 ?_
  refine next_exp block98 ?_
  refine next_exp block120 ?_
  refine next_exp block139 ?_
  refine next_exp block154 ?_
  refine next_exp block167 ?_
  refine next_exp block177 ?_
  refine next_exp block187 ?_
  refine next_exp block194 ?_
  refine next_exp block195 ?_
  refine next_exp block196 ?_
  refine next_exp block197 ?_
  refine next_exp block198 ?_
  refine next_exp block199 ?_
  refine next_exp block200 ?_
  refine next_exp block201 ?_
  refine next_exp block202 ?_
  refine next_exp block203 ?_
  refine next_exp block204 ?_
  refine next_exp block205 ?_
  refine next_exp block206 ?_
  refine next_exp block207 ?_
  refine next_exp block208 ?_
  refine next_exp block209 ?_
  exact max_exp (by decide +kernel)

end FillExcess

open FillExcess

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, t0, _, ⟨_, rfl, le0, _⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 129 ys := hy
  let X := 1 * (3:ℕ)^t0 * (7:ℕ)^1 * (11:ℕ)^1 * (31:ℕ)^t3 * (37:ℕ)^t4
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b5 : X*(129^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b5
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (37:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (11:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=4) (by decide) all295 le0 (by simp) b1
  have tab2 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=11) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=31) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=37) (r:=1) (by decide) tab4 le4 (by simp) b5
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 t0
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp1 (by decide) (by decide))) su1 1
  have hp2 : Nat.Prime 11 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp2 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 31 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=11) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 37 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=11) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=31) t3 hp4 (by decide) (by decide))) su4 t4
  have cop (x : ℕ) (hx : x.Prime) (kx : 129 ≤ x) : Nat.Coprime X x := by
    exact ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=11) 1 hx (by decide) (by omega))).mul_left (cp (p:=31) t3 hx (by decide) (by omega))).mul_left (cp (p:=37) t4 hx (by decide) (by omega)))
  obtain ⟨den0,dm0,po0⟩ := lift_dense start (by decide : 1 < 3) (dvd_refl 7153839) res3 (by decide : 0 < (7153839:ℕ)) (by decide +kernel) (t0-4)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den0 (by decide : 1 < 31) dm0 res31 po0 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 37) dm3 res37 po3 (by decide +kernel) (t4-1)
  have full : Dense 27 X := by
    unfold X
    rw [factor 3 4 t0 le0,factor 31 1 t3 le3,factor 37 1 t4 le4]
    convert den4 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 129) (by decide : 0 < 27) (by unfold X; positivity)
    tail sep hl su5 full tab5 hn hw hd
