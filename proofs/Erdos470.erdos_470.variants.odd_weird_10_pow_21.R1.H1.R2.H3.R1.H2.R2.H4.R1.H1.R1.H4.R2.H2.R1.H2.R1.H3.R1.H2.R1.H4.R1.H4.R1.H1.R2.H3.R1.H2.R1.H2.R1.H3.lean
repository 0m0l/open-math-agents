import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1_H2_R1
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


def small : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33]
def middle : List ℕ := [45, 55, 75, 99, 103, 165, 225, 275, 309, 495, 515, 825, 927, 1133, 1545, 2475, 2575, 3399, 4635, 5665, 7725, 10197, 16995, 23175, 28325, 50985, 84975]

set_option maxHeartbeats 1600000 in
lemma start : Dense 23 254925 :=
  checked small middle 23 (254925/2) 57 254925 (by decide +kernel) (by decide +kernel)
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


lemma res5 : Rep 254925 5 12 :=
  rep_checked 254925 5 12 [1, 3, 9] (fun i => ([0, 1, 12, 3, 4] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res11 : Rep 254925 11 18 :=
  rep_checked 254925 11 18 [1, 3, 5, 9] (fun i => ([0, 1, 13, 3, 4, 5, 6, 18, 8, 9, 10] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res103 : Rep 254925 103 125 :=
  rep_checked 254925 103 125 [1, 3, 5, 9, 11, 15, 25, 33, 45, 55] (fun i => ([0, 1, 105, 3, 4, 5, 6, 110, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 125, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] : List ℕ).getD i 0)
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
lemma block4 : slots 23 105 1 [] 254925 502944 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 23 105 1 [] 26257275 51808068 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 23 105 1 [] 2704499325 5336235840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 23 105 1 [] 278563430475 549632296356 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 23 105 1 [] 28692033338925 56612126529504 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 23 105 1 [(103,1,false)] 2475 4836 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block5 ?_
  refine next_exp block6 ?_
  refine next_exp block7 ?_
  refine next_exp block8 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row11 : screen (nextPrime 23 0 2804175 5574296) 105 62 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row12 : scan 23 0 169 468297225 936481728 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row13 : scan 23 0 169 78205636575 156398022872 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row14 : scan 23 0 169 13060341308025 26118475393920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row15 : scan 23 0 169 2181076998440175 4361785396358936 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row16 : nextPrime 23 0 2804175 5574296 167 = true := by
  unfold nextPrime
  refine next_exp row12 ?_
  refine next_exp row13 ?_
  refine next_exp row14 ?_
  refine next_exp row15 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row17 : screen (nextPrime 23 0 2804175 5574296) 167 1 = true := by
  exact window_one row16

set_option maxHeartbeats 6400000 in
lemma row18 : screen (nextPrime 23 0 2804175 5574296) 168 13 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row19 : screen (nextPrime 23 0 2804175 5574296) 181 18 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row20 : screen (nextPrime 23 0 2804175 5574296) 199 58 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row21 : screen (nextPrime 23 0 2804175 5574296) 257 174 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row22 : screen (nextPrime 23 0 2804175 5574296) 431 64 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 23 105 1 [] 2804175 5574296 = true := by
  rw [slots]
  exact many_cert (L:=494) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=76) (n:=314) (window_cat (m:=62) (n:=14) row11 (window_cat (m:=1) (n:=13) row17 row18)) (window_cat (m:=76) (n:=238) (window_cat (m:=18) (n:=58) row19 row20) (window_cat (m:=174) (n:=64) row21 row22)))

set_option maxHeartbeats 6400000 in
lemma row24 : screen (nextPrime 23 0 288830025 574206087) 105 62 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row25 : screen (checkP 23 48234614175 96466622616) 169 33000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row26 : screen (checkP 23 48234614175 96466622616) 33169 33000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row27 : screen (checkP 23 48234614175 96466622616) 66169 7874 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row28 : scan 23 0 169 48234614175 96466622616 = true := by
  exact pair_cert (L:=74042) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=33000) (n:=40874) row25 (window_cat (m:=33000) (n:=7874) row26 row27))

set_option maxHeartbeats 6400000 in
lemma row29 : scan 23 0 169 8055180567225 16110500182959 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row30 : scan 23 0 169 1345215154726575 2690454104760240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row31 : nextPrime 23 0 288830025 574206087 167 = true := by
  unfold nextPrime
  refine next_exp row28 ?_
  refine next_exp row29 ?_
  refine next_exp row30 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row32 : screen (nextPrime 23 0 288830025 574206087) 167 1 = true := by
  exact window_one row31

set_option maxHeartbeats 6400000 in
lemma row33 : screen (nextPrime 23 0 288830025 574206087) 168 13 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row34 : screen (nextPrime 23 0 288830025 574206087) 181 42 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row35 : screen (nextPrime 23 0 288830025 574206087) 223 126 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row36 : screen (nextPrime 23 0 288830025 574206087) 349 153 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 23 105 1 [] 288830025 574206087 = true := by
  rw [slots]
  exact many_cert (L:=501) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=76) (n:=321) (window_cat (m:=62) (n:=14) row24 (window_cat (m:=1) (n:=13) row32 row33)) (window_cat (m:=42) (n:=279) row34 (window_cat (m:=126) (n:=153) row35 row36)))

set_option maxHeartbeats 6400000 in
lemma row38 : screen (nextPrime 23 0 29749492575 59143280560) 105 92 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row39 : screen (nextPrime 23 0 29749492575 59143280560) 197 305 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block37 : slots 23 105 1 [] 29749492575 59143280560 = true := by
  rw [slots]
  exact many_cert (L:=501) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=92) (n:=305) row38 row39)

set_option maxHeartbeats 6400000 in
lemma block40 : slots 23 105 1 [] 3064197735225 6091757951279 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 23 105 1 [] 315612366728175 627451069035336 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 23 105 1 [(103,1,false)] 27225 53599 = true := by
  rw [slots]
  refine next_exp block10 ?_
  refine next_exp block23 ?_
  refine next_exp block37 ?_
  refine next_exp block40 ?_
  refine next_exp block41 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row44 : screen (nextPrime 23 0 30845925 61359168) 105 88 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row45 : screen (nextPrime 23 0 30845925 61359168) 193 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row46 : screen (nextPrime 23 0 30845925 61359168) 199 30 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row47 : screen (nextPrime 23 0 30845925 61359168) 229 42 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row48 : screen (nextPrime 23 0 30845925 61359168) 271 108 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row49 : screen (nextPrime 23 0 30845925 61359168) 379 178 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 23 105 1 [] 30845925 61359168 = true := by
  rw [slots]
  exact many_cert (L:=556) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=124) (n:=328) (window_cat (m:=88) (n:=36) row44 (window_cat (m:=6) (n:=30) row45 row46)) (window_cat (m:=42) (n:=286) row47 (window_cat (m:=108) (n:=178) row48 row49)))

set_option maxHeartbeats 6400000 in
lemma row51 : screen (nextPrime 23 0 3177130275 6320584296) 105 92 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row52 : screen (nextPrime 23 0 3177130275 6320584296) 197 36 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row53 : screen (nextPrime 23 0 3177130275 6320584296) 233 104 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row54 : screen (nextPrime 23 0 3177130275 6320584296) 337 230 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block50 : slots 23 105 1 [] 3177130275 6320584296 = true := by
  rw [slots]
  exact many_cert (L:=566) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=128) (n:=334) (window_cat (m:=92) (n:=36) row51 row52) (window_cat (m:=104) (n:=230) row53 row54))

set_option maxHeartbeats 6400000 in
lemma row56 : screen (nextPrime 23 0 327244418325 651020772480) 105 226 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row57 : screen (nextPrime 23 0 327244418325 651020772480) 331 236 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block55 : slots 23 105 1 [] 327244418325 651020772480 = true := by
  rw [slots]
  exact many_cert (L:=566) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=226) (n:=236) row56 row57)

set_option maxHeartbeats 6400000 in
lemma block58 : slots 23 105 1 [] 33706175087475 67055140155432 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 23 105 1 [(103,1,false)] 299475 589992 = true := by
  rw [slots]
  refine next_exp block43 ?_
  refine next_exp block50 ?_
  refine next_exp block55 ?_
  refine next_exp block58 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row61 : screen (nextPrime 23 0 339305175 674992760) 105 88 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row62 : screen (nextPrime 23 0 339305175 674992760) 193 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row63 : screen (nextPrime 23 0 339305175 674992760) 199 34 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row64 : screen (nextPrime 23 0 339305175 674992760) 233 80 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row65 : screen (nextPrime 23 0 339305175 674992760) 313 250 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block60 : slots 23 105 1 [] 339305175 674992760 = true := by
  rw [slots]
  exact many_cert (L:=562) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=94) (n:=364) (window_cat (m:=88) (n:=6) row61 row62) (window_cat (m:=34) (n:=330) row63 (window_cat (m:=80) (n:=250) row64 row65)))

set_option maxHeartbeats 6400000 in
lemma row67 : screen (nextPrime 23 0 34948433025 69530744595) 105 94 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row68 : screen (nextPrime 23 0 34948433025 69530744595) 199 94 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row69 : screen (nextPrime 23 0 34948433025 69530744595) 293 280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block66 : slots 23 105 1 [] 34948433025 69530744595 = true := by
  rw [slots]
  exact many_cert (L:=572) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=94) (n:=374) row67 (window_cat (m:=94) (n:=280) row68 row69))

set_option maxHeartbeats 6400000 in
lemma block70 : slots 23 105 1 [] 3599688601575 7161673183600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block71 : slots 23 105 1 [] 370767925962225 737652344401115 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block59 : slots 23 105 1 [(103,1,false)] 3294225 6490315 = true := by
  rw [slots]
  refine next_exp block60 ?_
  refine next_exp block66 ?_
  refine next_exp block70 ?_
  refine next_exp block71 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row74 : screen (nextPrime 23 0 3732356925 7424962272) 105 92 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row75 : screen (nextPrime 23 0 3732356925 7424962272) 197 42 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row76 : screen (nextPrime 23 0 3732356925 7424962272) 239 120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row77 : screen (nextPrime 23 0 3732356925 7424962272) 359 205 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block73 : slots 23 105 1 [] 3732356925 7424962272 = true := by
  rw [slots]
  exact many_cert (L:=563) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=134) (n:=325) (window_cat (m:=92) (n:=42) row74 row75) (window_cat (m:=120) (n:=205) row76 row77))

set_option maxHeartbeats 6400000 in
lemma row79 : screen (nextPrime 23 0 384432763275 764842507884) 105 226 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row80 : screen (nextPrime 23 0 384432763275 764842507884) 331 243 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block78 : slots 23 105 1 [] 384432763275 764842507884 = true := by
  rw [slots]
  exact many_cert (L:=573) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=226) (n:=243) row79 row80)

set_option maxHeartbeats 6400000 in
lemma block81 : slots 23 105 1 [] 39596574617325 78778849705920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block72 : slots 23 105 1 [(103,1,false)] 36236475 71393868 = true := by
  rw [slots]
  refine next_exp block73 ?_
  refine next_exp block78 ?_
  refine next_exp block81 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row84 : screen (nextPrime 23 0 41055926175 81674626904) 105 106 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row85 : screen (nextPrime 23 0 41055926175 81674626904) 211 208 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row86 : screen (nextPrime 23 0 41055926175 81674626904) 419 145 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block83 : slots 23 105 1 [] 41055926175 81674626904 = true := by
  rw [slots]
  exact many_cert (L:=563) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=106) (n:=353) row84 (window_cat (m:=208) (n:=145) row85 row86))

set_option maxHeartbeats 6400000 in
lemma block87 : slots 23 105 1 [] 4228760396025 8413271904063 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block88 : slots 23 105 1 [] 435562320790575 866567791451440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block82 : slots 23 105 1 [(103,1,false)] 398601225 785332951 = true := by
  rw [slots]
  refine next_exp block83 ?_
  refine next_exp block87 ?_
  refine next_exp block88 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row91 : screen (nextPrime 23 0 451615187925 898420937856) 105 268 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row92 : screen (nextPrime 23 0 451615187925 898420937856) 373 191 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block90 : slots 23 105 1 [] 451615187925 898420937856 = true := by
  rw [slots]
  exact many_cert (L:=563) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=268) (n:=191) row91 row92)

set_option maxHeartbeats 6400000 in
lemma block93 : slots 23 105 1 [] 46516364356275 92545995262032 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block89 : slots 23 105 1 [(103,1,false)] 4384613475 8638662864 = true := by
  rw [slots]
  refine next_exp block90 ?_
  refine next_exp block93 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block94 : slots 23 105 1 [(103,1,false)] 48230748225 95025291907 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block95 : slots 23 105 1 [(103,1,false)] 530538230475 1045278211380 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block96 : slots 23 105 1 [(103,1,false)] 5835920535225 11498060325583 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block97 : slots 23 105 1 [(103,1,false)] 64195125887475 126478663581816 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block98 : slots 23 105 1 [(103,1,false)] 706146384762225 1391265299400379 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 23 105 1 [(11,1,false),(103,1,false)] 225 403 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block9 ?_
  refine next_exp block42 ?_
  refine next_exp block59 ?_
  refine next_exp block72 ?_
  refine next_exp block82 ?_
  refine next_exp block89 ?_
  refine next_exp block94 ?_
  refine next_exp block95 ?_
  refine next_exp block96 ?_
  refine next_exp block97 ?_
  refine next_exp block98 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row102 : screen (nextPrime 23 0 1274625 2530944) 105 34 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row103 : screen (checkP 23 177172875 354332160) 141 33000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row104 : screen (checkP 23 177172875 354332160) 33141 19007 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row105 : scan 23 0 141 177172875 354332160 = true := by
  exact pair_cert (L:=52147) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=33000) (n:=19007) row103 row104)

set_option maxHeartbeats 6400000 in
lemma row106 : scan 23 0 141 24627029625 49254701184 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row107 : scan 23 0 141 3423157117875 6846405995520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row108 : scan 23 0 141 475818839384625 951650435908224 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row109 : nextPrime 23 0 1274625 2530944 139 = true := by
  unfold nextPrime
  refine next_exp row105 ?_
  refine next_exp row106 ?_
  refine next_exp row107 ?_
  refine next_exp row108 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row110 : screen (nextPrime 23 0 1274625 2530944) 139 1 = true := by
  exact window_one row109

set_option maxHeartbeats 6400000 in
lemma row111 : screen (nextPrime 23 0 1274625 2530944) 140 17 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row112 : screen (nextPrime 23 0 1274625 2530944) 157 24 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row113 : screen (nextPrime 23 0 1274625 2530944) 181 76 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row114 : screen (nextPrime 23 0 1274625 2530944) 257 161 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block101 : slots 23 105 1 [] 1274625 2530944 = true := by
  rw [slots]
  exact many_cert (L:=417) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=52) (n:=261) (window_cat (m:=34) (n:=18) row102 (window_cat (m:=1) (n:=17) row110 row111)) (window_cat (m:=24) (n:=237) row112 (window_cat (m:=76) (n:=161) row113 row114)))

set_option maxHeartbeats 6400000 in
lemma row116 : screen (nextPrime 23 0 131286375 260711568) 105 62 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row117 : screen (nextPrime 23 0 131286375 260711568) 167 66 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row118 : screen (nextPrime 23 0 131286375 260711568) 233 191 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block115 : slots 23 105 1 [] 131286375 260711568 = true := by
  rw [slots]
  exact many_cert (L:=423) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=62) (n:=257) row116 (window_cat (m:=66) (n:=191) row117 row118))

set_option maxHeartbeats 6400000 in
lemma row120 : screen (nextPrime 23 0 13522496625 26853315840) 105 106 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row121 : screen (nextPrime 23 0 13522496625 26853315840) 211 213 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block119 : slots 23 105 1 [] 13522496625 26853315840 = true := by
  rw [slots]
  exact many_cert (L:=423) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=106) (n:=213) row120 row121)

set_option maxHeartbeats 6400000 in
lemma block122 : slots 23 105 1 [] 1392817152375 2765891555856 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block123 : slots 23 105 1 [] 143460166694625 284886830277504 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block100 : slots 23 105 1 [(103,1,false)] 12375 24336 = true := by
  rw [slots]
  refine next_exp block101 ?_
  refine next_exp block115 ?_
  refine next_exp block119 ?_
  refine next_exp block122 ?_
  refine next_exp block123 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block124 : slots 23 105 1 [(103,1,false)] 136125 269724 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block125 : slots 23 105 1 [(103,1,false)] 1497375 2968992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block126 : slots 23 105 1 [(103,1,false)] 16471125 32660940 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block127 : slots 23 105 1 [(103,1,false)] 181182375 359272368 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block128 : slots 23 105 1 [(103,1,false)] 1993006125 3951998076 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block129 : slots 23 105 1 [(103,1,false)] 21923067375 43471980864 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block130 : slots 23 105 1 [(103,1,false)] 241153741125 478191791532 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block131 : slots 23 105 1 [(103,1,false)] 2652691152375 5260109708880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block132 : slots 23 105 1 [(103,1,false)] 29179602676125 57861206799708 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block133 : slots 23 105 1 [(103,1,false)] 320975629437375 636473274798816 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block99 : slots 23 105 1 [(11,1,false),(103,1,false)] 1125 2028 = true := by
  rw [slots]
  refine next_exp block100 ?_
  refine next_exp block124 ?_
  refine next_exp block125 ?_
  refine next_exp block126 ?_
  refine next_exp block127 ?_
  refine next_exp block128 ?_
  refine next_exp block129 ?_
  refine next_exp block130 ?_
  refine next_exp block131 ?_
  refine next_exp block132 ?_
  refine next_exp block133 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row137 : screen (nextPrime 23 0 6373125 12670944) 105 74 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row138 : screen (nextPrime 23 0 6373125 12670944) 179 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row139 : screen (nextPrime 23 0 6373125 12670944) 191 20 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row140 : screen (nextPrime 23 0 6373125 12670944) 211 52 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row141 : screen (nextPrime 23 0 6373125 12670944) 263 156 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row142 : screen (nextPrime 23 0 6373125 12670944) 419 89 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block136 : slots 23 105 1 [] 6373125 12670944 = true := by
  rw [slots]
  exact many_cert (L:=507) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=106) (n:=297) (window_cat (m:=74) (n:=32) row137 (window_cat (m:=12) (n:=20) row138 row139)) (window_cat (m:=52) (n:=245) row140 (window_cat (m:=156) (n:=89) row141 row142)))

set_option maxHeartbeats 6400000 in
lemma row144 : screen (nextPrime 23 0 656431875 1305229068) 105 74 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row145 : screen (nextPrime 23 0 656431875 1305229068) 179 14 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row146 : screen (nextPrime 23 0 656431875 1305229068) 193 48 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row147 : screen (nextPrime 23 0 656431875 1305229068) 241 275 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block143 : slots 23 105 1 [] 656431875 1305229068 = true := by
  rw [slots]
  exact many_cert (L:=515) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=88) (n:=323) (window_cat (m:=74) (n:=14) row144 row145) (window_cat (m:=48) (n:=275) row146 row147))

set_option maxHeartbeats 6400000 in
lemma row149 : screen (nextPrime 23 0 67612483125 134438715840) 105 122 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row150 : screen (nextPrime 23 0 67612483125 134438715840) 227 289 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block148 : slots 23 105 1 [] 67612483125 134438715840 = true := by
  rw [slots]
  exact many_cert (L:=515) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=122) (n:=289) row149 row150)

set_option maxHeartbeats 6400000 in
lemma block151 : slots 23 105 1 [] 6964085761875 13847187853356 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block152 : slots 23 105 1 [] 717300833473125 1426260349017504 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block135 : slots 23 105 1 [(103,1,false)] 61875 121836 = true := by
  rw [slots]
  refine next_exp block136 ?_
  refine next_exp block143 ?_
  refine next_exp block148 ?_
  refine next_exp block151 ?_
  refine next_exp block152 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block153 : slots 23 105 1 [(103,1,false)] 680625 1350349 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block154 : slots 23 105 1 [(103,1,false)] 7486875 14863992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block155 : slots 23 105 1 [(103,1,false)] 82355625 163514065 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block156 : slots 23 105 1 [(103,1,false)] 905911875 1798664868 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block157 : slots 23 105 1 [(103,1,false)] 9965030625 19785323701 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block158 : slots 23 105 1 [(103,1,false)] 109615336875 217638570864 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block159 : slots 23 105 1 [(103,1,false)] 1205768705625 2394024289657 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block160 : slots 23 105 1 [(103,1,false)] 13263455761875 26334267196380 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block161 : slots 23 105 1 [(103,1,false)] 145898013380625 289676939170333 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block134 : slots 23 105 1 [(11,1,false),(103,1,false)] 5625 10153 = true := by
  rw [slots]
  refine next_exp block135 ?_
  refine next_exp block153 ?_
  refine next_exp block154 ?_
  refine next_exp block155 ?_
  refine next_exp block156 ?_
  refine next_exp block157 ?_
  refine next_exp block158 ?_
  refine next_exp block159 ?_
  refine next_exp block160 ?_
  refine next_exp block161 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row165 : screen (nextPrime 23 0 31865625 63370944) 105 74 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row166 : scan 23 0 181 5703946875 11406769920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row167 : scan 23 0 181 1021006490625 2041875186624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row168 : scan 23 0 181 182760161821875 365495721776640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row169 : nextPrime 23 0 31865625 63370944 179 = true := by
  unfold nextPrime
  refine next_exp row166 ?_
  refine next_exp row167 ?_
  refine next_exp row168 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row170 : screen (nextPrime 23 0 31865625 63370944) 179 1 = true := by
  exact window_one row169

set_option maxHeartbeats 6400000 in
lemma row171 : screen (nextPrime 23 0 31865625 63370944) 180 11 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row172 : screen (nextPrime 23 0 31865625 63370944) 191 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row173 : screen (nextPrime 23 0 31865625 63370944) 199 40 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row174 : screen (nextPrime 23 0 31865625 63370944) 239 74 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row175 : screen (nextPrime 23 0 31865625 63370944) 313 218 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block164 : slots 23 105 1 [] 31865625 63370944 = true := by
  rw [slots]
  exact many_cert (L:=530) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=86) (n:=340) (window_cat (m:=74) (n:=12) row165 (window_cat (m:=1) (n:=11) row170 row171)) (window_cat (m:=48) (n:=292) (window_cat (m:=8) (n:=40) row172 row173) (window_cat (m:=74) (n:=218) row174 row175)))

set_option maxHeartbeats 6400000 in
lemma row177 : screen (nextPrime 23 0 3282159375 6527816568) 105 76 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row178 : screen (nextPrime 23 0 3282159375 6527816568) 181 10 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row179 : screen (nextPrime 23 0 3282159375 6527816568) 191 36 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row180 : screen (nextPrime 23 0 3282159375 6527816568) 227 110 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row181 : screen (nextPrime 23 0 3282159375 6527816568) 337 203 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block176 : slots 23 105 1 [] 3282159375 6527816568 = true := by
  rw [slots]
  exact many_cert (L:=539) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=86) (n:=349) (window_cat (m:=76) (n:=10) row177 row178) (window_cat (m:=36) (n:=313) row179 (window_cat (m:=110) (n:=203) row180 row181)))

set_option maxHeartbeats 6400000 in
lemma row183 : screen (nextPrime 23 0 338062415625 672365715840) 105 206 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row184 : screen (nextPrime 23 0 338062415625 672365715840) 311 229 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block182 : slots 23 105 1 [] 338062415625 672365715840 = true := by
  rw [slots]
  exact many_cert (L:=539) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=206) (n:=229) row183 row184)

set_option maxHeartbeats 6400000 in
lemma block185 : slots 23 105 1 [] 34820428809375 69253669340856 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block163 : slots 23 105 1 [(103,1,false)] 309375 609336 = true := by
  rw [slots]
  refine next_exp block164 ?_
  refine next_exp block176 ?_
  refine next_exp block182 ?_
  refine next_exp block185 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block186 : slots 23 105 1 [(103,1,false)] 3403125 6753474 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block187 : slots 23 105 1 [(103,1,false)] 37434375 74338992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block188 : slots 23 105 1 [(103,1,false)] 411778125 817779690 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block189 : slots 23 105 1 [(103,1,false)] 4529559375 8995627368 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block190 : slots 23 105 1 [(103,1,false)] 49825153125 98951951826 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block191 : slots 23 105 1 [(103,1,false)] 548076684375 1088471520864 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block192 : slots 23 105 1 [(103,1,false)] 6028843528125 11973186780282 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block193 : slots 23 105 1 [(103,1,false)] 66317278809375 131705054633880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block194 : slots 23 105 1 [(103,1,false)] 729490066903125 1448755601023458 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block162 : slots 23 105 1 [(11,1,false),(103,1,false)] 28125 50778 = true := by
  rw [slots]
  refine next_exp block163 ?_
  refine next_exp block186 ?_
  refine next_exp block187 ?_
  refine next_exp block188 ?_
  refine next_exp block189 ?_
  refine next_exp block190 ?_
  refine next_exp block191 ?_
  refine next_exp block192 ?_
  refine next_exp block193 ?_
  refine next_exp block194 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row198 : screen (nextPrime 23 0 159328125 316870944) 105 74 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row199 : screen (checkP 23 28519734375 57036769920) 181 33000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row200 : screen (checkP 23 28519734375 57036769920) 33181 9088 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row201 : scan 23 0 181 28519734375 57036769920 = true := by
  exact pair_cert (L:=42268) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=33000) (n:=9088) row199 row200)

set_option maxHeartbeats 6400000 in
lemma row202 : scan 23 0 181 5105032453125 10209898686624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row203 : scan 23 0 181 913800809109375 1827572181776640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row204 : nextPrime 23 0 159328125 316870944 179 = true := by
  unfold nextPrime
  refine next_exp row201 ?_
  refine next_exp row202 ?_
  refine next_exp row203 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row205 : screen (nextPrime 23 0 159328125 316870944) 179 1 = true := by
  exact window_one row204

set_option maxHeartbeats 6400000 in
lemma row206 : screen (nextPrime 23 0 159328125 316870944) 180 11 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row207 : screen (nextPrime 23 0 159328125 316870944) 191 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row208 : screen (nextPrime 23 0 159328125 316870944) 199 52 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row209 : screen (nextPrime 23 0 159328125 316870944) 251 158 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row210 : screen (nextPrime 23 0 159328125 316870944) 409 127 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block197 : slots 23 105 1 [] 159328125 316870944 = true := by
  rw [slots]
  exact many_cert (L:=535) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=86) (n:=345) (window_cat (m:=74) (n:=12) row198 (window_cat (m:=1) (n:=11) row205 row206)) (window_cat (m:=60) (n:=285) (window_cat (m:=8) (n:=52) row207 row208) (window_cat (m:=158) (n:=127) row209 row210)))

set_option maxHeartbeats 6400000 in
lemma row212 : screen (nextPrime 23 0 16410796875 32640754068) 105 94 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row213 : screen (nextPrime 23 0 16410796875 32640754068) 199 114 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row214 : screen (nextPrime 23 0 16410796875 32640754068) 313 232 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block211 : slots 23 105 1 [] 16410796875 32640754068 = true := by
  rw [slots]
  exact many_cert (L:=544) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=94) (n:=346) row212 (window_cat (m:=114) (n:=232) row213 row214))

set_option maxHeartbeats 6400000 in
lemma block215 : slots 23 105 1 [] 1690312078125 3362000715840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block216 : slots 23 105 1 [] 174102144046875 346286076778356 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block196 : slots 23 105 1 [(103,1,false)] 1546875 3046836 = true := by
  rw [slots]
  refine next_exp block197 ?_
  refine next_exp block211 ?_
  refine next_exp block215 ?_
  refine next_exp block216 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block217 : slots 23 105 1 [(103,1,false)] 17015625 33769099 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block218 : slots 23 105 1 [(103,1,false)] 187171875 371713992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block219 : slots 23 105 1 [(103,1,false)] 2058890625 4089107815 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block220 : slots 23 105 1 [(103,1,false)] 22647796875 44980439868 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block221 : slots 23 105 1 [(103,1,false)] 249125765625 494785092451 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block222 : slots 23 105 1 [(103,1,false)] 2740383421875 5442636270864 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block223 : slots 23 105 1 [(103,1,false)] 30144217640625 59868999233407 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block224 : slots 23 105 1 [(103,1,false)] 331586394046875 658558991821380 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block195 : slots 23 105 1 [(11,1,false),(103,1,false)] 140625 253903 = true := by
  rw [slots]
  refine next_exp block196 ?_
  refine next_exp block217 ?_
  refine next_exp block218 ?_
  refine next_exp block219 ?_
  refine next_exp block220 ?_
  refine next_exp block221 ?_
  refine next_exp block222 ?_
  refine next_exp block223 ?_
  refine next_exp block224 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row228 : screen (nextPrime 23 0 796640625 1584370944) 105 74 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row229 : screen (checkP 23 142598671875 285186769920) 181 33000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row230 : screen (checkP 23 142598671875 285186769920) 33181 20763 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row231 : scan 23 0 181 142598671875 285186769920 = true := by
  exact pair_cert (L:=53943) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=33000) (n:=20763) row229 row230)

set_option maxHeartbeats 6400000 in
lemma row232 : scan 23 0 181 25525162265625 51050016186624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row233 : scan 23 0 181 4569004045546875 9137954481776640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row234 : nextPrime 23 0 796640625 1584370944 179 = true := by
  unfold nextPrime
  refine next_exp row231 ?_
  refine next_exp row232 ?_
  refine next_exp row233 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row235 : screen (nextPrime 23 0 796640625 1584370944) 179 1 = true := by
  exact window_one row234

set_option maxHeartbeats 6400000 in
lemma row236 : screen (nextPrime 23 0 796640625 1584370944) 180 13 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row237 : screen (nextPrime 23 0 796640625 1584370944) 193 36 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row238 : screen (nextPrime 23 0 796640625 1584370944) 229 120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row239 : screen (nextPrime 23 0 796640625 1584370944) 349 188 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block227 : slots 23 105 1 [] 796640625 1584370944 = true := by
  rw [slots]
  exact many_cert (L:=536) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=88) (n:=344) (window_cat (m:=74) (n:=14) row228 (window_cat (m:=1) (n:=13) row235 row236)) (window_cat (m:=36) (n:=308) row237 (window_cat (m:=120) (n:=188) row238 row239)))

set_option maxHeartbeats 6400000 in
lemma row241 : screen (nextPrime 23 0 82053984375 163205441568) 105 134 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row242 : screen (nextPrime 23 0 82053984375 163205441568) 239 307 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block240 : slots 23 105 1 [] 82053984375 163205441568 = true := by
  rw [slots]
  exact many_cert (L:=545) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=134) (n:=307) row241 row242)

set_option maxHeartbeats 6400000 in
lemma block243 : slots 23 105 1 [] 8451560390625 16810175715840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block226 : slots 23 105 1 [(103,1,false)] 7734375 15234336 = true := by
  rw [slots]
  refine next_exp block227 ?_
  refine next_exp block240 ?_
  refine next_exp block243 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block244 : slots 23 105 1 [(103,1,false)] 85078125 168847224 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block245 : slots 23 105 1 [(103,1,false)] 935859375 1858588992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block246 : slots 23 105 1 [(103,1,false)] 10294453125 20445748440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block247 : slots 23 105 1 [(103,1,false)] 113238984375 224904502368 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block248 : slots 23 105 1 [(103,1,false)] 1245628828125 2473950795576 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block249 : slots 23 105 1 [(103,1,false)] 13701917109375 27213460020864 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block250 : slots 23 105 1 [(103,1,false)] 150721088203125 299348061499032 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block225 : slots 23 105 1 [(11,1,false),(103,1,false)] 703125 1269528 = true := by
  rw [slots]
  refine next_exp block226 ?_
  refine next_exp block244 ?_
  refine next_exp block245 ?_
  refine next_exp block246 ?_
  refine next_exp block247 ?_
  refine next_exp block248 ?_
  refine next_exp block249 ?_
  refine next_exp block250 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row254 : screen (nextPrime 23 0 3983203125 7921870944) 105 76 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row255 : screen (nextPrime 23 0 3983203125 7921870944) 181 16 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row256 : screen (nextPrime 23 0 3983203125 7921870944) 197 66 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row257 : screen (nextPrime 23 0 3983203125 7921870944) 263 274 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block253 : slots 23 105 1 [] 3983203125 7921870944 = true := by
  rw [slots]
  exact many_cert (L:=536) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=92) (n:=340) (window_cat (m:=76) (n:=16) row254 row255) (window_cat (m:=66) (n:=274) row256 row257))

set_option maxHeartbeats 6400000 in
lemma row259 : screen (nextPrime 23 0 410269921875 816028879068) 105 268 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row260 : screen (nextPrime 23 0 410269921875 816028879068) 373 173 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block258 : slots 23 105 1 [] 410269921875 816028879068 = true := by
  rw [slots]
  exact many_cert (L:=545) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=268) (n:=173) row259 row260)

set_option maxHeartbeats 6400000 in
lemma block261 : slots 23 105 1 [] 42257801953125 84051050715840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block252 : slots 23 105 1 [(103,1,false)] 38671875 76171836 = true := by
  rw [slots]
  refine next_exp block253 ?_
  refine next_exp block258 ?_
  refine next_exp block261 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block262 : slots 23 105 1 [(103,1,false)] 425390625 844237849 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block263 : slots 23 105 1 [(103,1,false)] 4679296875 9292963992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block264 : slots 23 105 1 [(103,1,false)] 51472265625 102228951565 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block265 : slots 23 105 1 [(103,1,false)] 566194921875 1124524814868 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block266 : slots 23 105 1 [(103,1,false)] 6228144140625 12369779311201 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block267 : slots 23 105 1 [(103,1,false)] 68509585546875 136067578770864 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block268 : slots 23 105 1 [(103,1,false)] 753605441015625 1496743372827157 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block251 : slots 23 105 1 [(11,1,false),(103,1,false)] 3515625 6347653 = true := by
  rw [slots]
  refine next_exp block252 ?_
  refine next_exp block262 ?_
  refine next_exp block263 ?_
  refine next_exp block264 ?_
  refine next_exp block265 ?_
  refine next_exp block266 ?_
  refine next_exp block267 ?_
  refine next_exp block268 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row272 : screen (nextPrime 23 0 19916015625 39609370944) 105 86 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row273 : screen (nextPrime 23 0 19916015625 39609370944) 191 72 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row274 : screen (nextPrime 23 0 19916015625 39609370944) 263 274 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block271 : slots 23 105 1 [] 19916015625 39609370944 = true := by
  rw [slots]
  exact many_cert (L:=536) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=86) (n:=346) row272 (window_cat (m:=72) (n:=274) row273 row274))

set_option maxHeartbeats 6400000 in
lemma block275 : slots 23 105 1 [] 2051349609375 4080146066568 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block276 : slots 23 105 1 [] 211289009765625 420255425715840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block270 : slots 23 105 1 [(103,1,false)] 193359375 380859336 = true := by
  rw [slots]
  refine next_exp block271 ?_
  refine next_exp block275 ?_
  refine next_exp block276 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block277 : slots 23 105 1 [(103,1,false)] 2126953125 4221190974 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block278 : slots 23 105 1 [(103,1,false)] 23396484375 46464838992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block279 : slots 23 105 1 [(103,1,false)] 257361328125 511144967190 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block280 : slots 23 105 1 [(103,1,false)] 2830974609375 5622626377368 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block281 : slots 23 105 1 [(103,1,false)] 31140720703125 61848921889326 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block282 : slots 23 105 1 [(103,1,false)] 342547927734375 680338172520864 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block269 : slots 23 105 1 [(11,1,false),(103,1,false)] 17578125 31738278 = true := by
  rw [slots]
  refine next_exp block270 ?_
  refine next_exp block277 ?_
  refine next_exp block278 ?_
  refine next_exp block279 ?_
  refine next_exp block280 ?_
  refine next_exp block281 ?_
  refine next_exp block282 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row286 : screen (nextPrime 23 0 99580078125 198046870944) 105 128 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row287 : screen (nextPrime 23 0 99580078125 198046870944) 233 304 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block285 : slots 23 105 1 [] 99580078125 198046870944 = true := by
  rw [slots]
  exact many_cert (L:=536) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=128) (n:=304) row286 row287)

set_option maxHeartbeats 6400000 in
lemma block288 : slots 23 105 1 [] 10256748046875 20400732004068 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block284 : slots 23 105 1 [(103,1,false)] 966796875 1904296836 = true := by
  rw [slots]
  refine next_exp block285 ?_
  refine next_exp block288 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block289 : slots 23 105 1 [(103,1,false)] 10634765625 21105956599 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block290 : slots 23 105 1 [(103,1,false)] 116982421875 232324213992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block291 : slots 23 105 1 [(103,1,false)] 1286806640625 2555725045315 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block292 : slots 23 105 1 [(103,1,false)] 14154873046875 28113134189868 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block293 : slots 23 105 1 [(103,1,false)] 155703603515625 309244634779951 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block283 : slots 23 105 1 [(11,1,false),(103,1,false)] 87890625 158691403 = true := by
  rw [slots]
  refine next_exp block284 ?_
  refine next_exp block289 ?_
  refine next_exp block290 ?_
  refine next_exp block291 ?_
  refine next_exp block292 ?_
  refine next_exp block293 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row297 : screen (nextPrime 23 0 497900390625 990234370944) 105 274 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row298 : screen (nextPrime 23 0 497900390625 990234370944) 379 158 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block296 : slots 23 105 1 [] 497900390625 990234370944 = true := by
  rw [slots]
  exact many_cert (L:=536) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=274) (n:=158) row297 row298)

set_option maxHeartbeats 6400000 in
lemma block299 : slots 23 105 1 [] 51283740234375 102003661691568 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block295 : slots 23 105 1 [(103,1,false)] 4833984375 9521484336 = true := by
  rw [slots]
  refine next_exp block296 ?_
  refine next_exp block299 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block300 : slots 23 105 1 [(103,1,false)] 53173828125 105529784724 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block301 : slots 23 105 1 [(103,1,false)] 584912109375 1161621088992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block302 : slots 23 105 1 [(103,1,false)] 6434033203125 12778625435940 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block303 : slots 23 105 1 [(103,1,false)] 70774365234375 140565673252368 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block304 : slots 23 105 1 [(103,1,false)] 778518017578125 1546223199233076 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block294 : slots 23 105 1 [(11,1,false),(103,1,false)] 439453125 793457028 = true := by
  rw [slots]
  refine next_exp block295 ?_
  refine next_exp block300 ?_
  refine next_exp block301 ?_
  refine next_exp block302 ?_
  refine next_exp block303 ?_
  refine next_exp block304 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block305 : slots 23 105 1 [(11,1,false),(103,1,false)] 2197265625 3967285153 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block306 : slots 23 105 1 [(11,1,false),(103,1,false)] 10986328125 19836425778 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block307 : slots 23 105 1 [(11,1,false),(103,1,false)] 54931640625 99182128903 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block308 : slots 23 105 1 [(11,1,false),(103,1,false)] 274658203125 495910644528 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block309 : slots 23 105 1 [(11,1,false),(103,1,false)] 1373291015625 2479553222653 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block310 : slots 23 105 1 [(11,1,false),(103,1,false)] 6866455078125 12397766113278 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block311 : slots 23 105 1 [(11,1,false),(103,1,false)] 34332275390625 61988830566403 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block312 : slots 23 105 1 [(11,1,false),(103,1,false)] 171661376953125 309944152832028 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block313 : slots 23 105 1 [(11,1,false),(103,1,false)] 858306884765625 1549720764160153 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 23 105 1 [(5,2,false),(11,1,false),(103,1,false)] 9 13 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block99 ?_
  refine next_exp block134 ?_
  refine next_exp block162 ?_
  refine next_exp block195 ?_
  refine next_exp block225 ?_
  refine next_exp block251 ?_
  refine next_exp block269 ?_
  refine next_exp block283 ?_
  refine next_exp block294 ?_
  refine next_exp block305 ?_
  refine next_exp block306 ?_
  refine next_exp block307 ?_
  refine next_exp block308 ?_
  refine next_exp block309 ?_
  refine next_exp block310 ?_
  refine next_exp block311 ?_
  refine next_exp block312 ?_
  refine next_exp block313 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all103 : slots 23 105 1 [(3,2,true),(5,2,false),(11,1,false),(103,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1

end FillExcess

open FillExcess

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1_H2_R1.H3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 105 ys := hy
  let X := 1 * (3:ℕ)^2 * (5:ℕ)^t1 * (11:ℕ)^t2 * (103:ℕ)^t3
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b4 : X*(105^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b4
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (103:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (11:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=2) (e:=2) (by decide) all103 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=11) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=103) (r:=1) (by decide) tab3 le3 (by simp) b4
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 2
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 2 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 11 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 2 hp2 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 103 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 2 hp3 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=11) t2 hp3 (by decide) (by decide))) su3 t3
  have cop (x : ℕ) (hx : x.Prime) (kx : 105 ≤ x) : Nat.Coprime X x := by
    exact (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 2 hx (by decide) (by omega))).mul_left (cp (p:=5) t1 hx (by decide) (by omega))).mul_left (cp (p:=11) t2 hx (by decide) (by omega))).mul_left (cp (p:=103) t3 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 5) (dvd_refl 254925) res5 (by decide : 0 < (254925:ℕ)) (by decide +kernel) (t1-2)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 11) dm1 res11 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 103) dm2 res103 po2 (by decide +kernel) (t3-1)
  have full : Dense 23 X := by
    unfold X
    rw [factor 5 2 t1 le1,factor 11 1 t2 le2,factor 103 1 t3 le3]
    convert den3 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 105) (by decide : 0 < 23) (by unfold X; positivity)
    tail sep hl su4 full tab4 hn hw hd
