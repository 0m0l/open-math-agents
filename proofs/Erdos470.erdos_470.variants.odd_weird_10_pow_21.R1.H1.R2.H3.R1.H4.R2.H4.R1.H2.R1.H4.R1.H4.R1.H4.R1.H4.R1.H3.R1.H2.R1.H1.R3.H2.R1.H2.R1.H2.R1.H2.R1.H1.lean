import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
First certify a consecutive interval of subset sums of the proper
divisors of the minimum fixed part. To raise an exponent, scale all
these sums by the prime and add a small representative of each residue
class from the divisors avoiding that prime. This preserves coverage
up to half the number.

Search the remaining primes in increasing order, splitting off branches
already covered by the hypotheses. Bound each prime by
size and abundance. For A times the last prime power q^b, set T = σ(A)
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


/- Move the next prime to the prescribed prefix, or retain it in the
   suffix with an improved lower bound.  Exponents can also be split
   into the minimal one and the strict tail. -/
def SlotOK (s : Slot) (x : ℕ × ℕ) :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

def Close (D : List Slot) (K r : ℕ) : Prop :=
  ∀ xs ys : Pairs,
    List.Forall₂ SlotOK D xs ∧ Tail K ys ∧ ys.length = r →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := value (xs ++ ys)
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

lemma firstCut {D : List Slot} {r p : ℕ} (oddp : Odd p)
    (head : Close (D ++ [(p,1,false)]) (p+2) r)
    (rest : Close D (p+2) (r+1)) : Close D p (r+1) := by
  intro xs ys h
  obtain ⟨ha,ht,hl⟩ := h
  cases ys with
  | nil => simp at hl
  | cons x ys =>
    obtain ⟨q,e⟩ := x
    change p ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < e ∧ Tail (q+2) ys at ht
    obtain ⟨lo,gt,hq,ho,he,hys⟩ := ht
    by_cases eq : p = q
    · subst q
      have one : List.Forall₂ SlotOK [(p,1,false)] [(p,e)] :=
        .cons ⟨hq,rfl,he,by simp⟩ .nil
      have step := head (xs ++ [(p,e)]) ys
        ⟨List.rel_append ha one, hys, by simpa using hl⟩
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using step
    · have hi : p+2 ≤ q := by
        by_contra! hn
        obtain ⟨a,ha⟩ := ho
        obtain ⟨b,hb⟩ := oddp
        omega
      exact rest xs ((q,e)::ys) ⟨ha, ⟨hi,gt,hq,ho,he,hys⟩, hl⟩

lemma noPrime {D : List Slot} {K L r : ℕ}
    (gap : ∀ p ∈ Finset.Ico K L, ¬ Nat.Prime p)
    (b : Close D L r) : Close D K r := by
  intro xs ys h
  obtain ⟨ha,ht,hl⟩ := h
  cases ys with
  | nil => exact b xs [] ⟨ha,trivial,hl⟩
  | cons x ys =>
    obtain ⟨lo,gt,hp,ho,he,hys⟩ := ht
    have hi : L ≤ x.1 := le_of_not_gt fun t => gap x.1 (Finset.mem_Ico.mpr ⟨lo,t⟩) hp
    exact b xs (x::ys) ⟨ha, ⟨hi,gt,hp,ho,he,hys⟩, hl⟩

lemma raiseExp {p e : ℕ} {D : List Slot} (A : List Slot) {xs : Pairs}
    (h : List.Forall₂ SlotOK (A ++ (p,e,false)::D) xs) :
    List.Forall₂ SlotOK (A ++ (p,e,true)::D) xs ∨
    List.Forall₂ SlotOK (A ++ (p,e+1,false)::D) xs := by
  induction A generalizing xs with
  | nil =>
    cases h with
    | cons h t =>
      obtain ⟨hp,eq,le,_⟩ := h
      rcases le.eq_or_lt with h|h
      · exact .inl (.cons ⟨hp,eq,le,fun _ => h⟩ t)
      · exact .inr (.cons ⟨hp,eq,h,by simp⟩ t)
  | cons a A ih =>
    cases h with
    | cons h t => exact (ih t).imp (.cons h) (.cons h)

lemma splitExp (A : List Slot) {p e K r : ℕ} {D : List Slot}
    (one : Close (A ++ (p,e,true)::D) K r)
    (more : Close (A ++ (p,e+1,false)::D) K r) :
    Close (A ++ (p,e,false)::D) K r := by
  intro xs ys h
  rcases raiseExp A h.1 with eq|gt
  · exact one xs ys ⟨eq,h.2⟩
  · exact more xs ys ⟨gt,h.2⟩

lemma contains {A B : List Slot} (h : List.Forall₂
    (fun (s t : Slot) => s.1 = t.1 ∧ t.2.1 ≤ s.2.1 ∧
       (t.2.2 = true → s.2.2 = true ∧ t.2.1 = s.2.1)) A B)
    {xs : Pairs} (ha : List.Forall₂ SlotOK A xs) : List.Forall₂ SlotOK B xs := by
  induction h generalizing xs with
  | nil => exact ha
  | cons h t ih =>
    cases ha with
    | cons hs rest =>
      obtain ⟨e,le,ex⟩ := h
      exact .cons ⟨hs.1,e.symm.trans hs.2.1,le.trans hs.2.2.1,
        fun y => (ex y).2.trans (hs.2.2.2 (ex y).1)⟩ (ih rest)

lemma subsume {A B : List Slot} {K L r : ℕ} (kl : L ≤ K)
    (ref : List.Forall₂
      (fun (s t : Slot) => s.1 = t.1 ∧ t.2.1 ≤ s.2.1 ∧
       (t.2.2 = true → s.2.2 = true ∧ t.2.1 = s.2.1)) A B)
    (b : Close B L r) : Close A K r := by
  intro xs ys h
  refine b xs ys ⟨contains ref h.1,?_,h.2.2⟩
  cases ys with
  | nil => trivial
  | cons y ys => exact ⟨kl.trans h.2.1.1, h.2.1.2⟩
namespace Part0

def small : List ℕ := [1, 3, 7, 9, 21, 23]
def middle : List ℕ := [27, 29, 37, 41, 63, 69, 81, 87, 111, 123, 161, 189, 203, 207, 259, 261, 287, 333, 369, 483, 567, 609, 621, 667, 777, 783, 851, 861, 943, 999, 1073, 1107, 1189, 1449, 1517, 1827, 1863, 2001, 2331, 2349, 2553, 2583, 2829, 2997, 3219, 3321, 3567, 4347, 4551, 4669, 5481, 5957, 6003, 6601, 6993, 7511, 7659, 7749, 8323, 8487, 9657, 10619, 10701, 13041, 13653, 14007, 16443, 17871, 18009, 19803, 20979, 22533, 22977, 23247, 24679, 24969, 25461, 27347, 28971, 31857, 32103, 34891, 40959, 42021, 43993, 53613, 54027, 59409, 67599, 68931, 74037, 74907, 76383, 82041, 86913, 95571, 96309, 104673, 122877, 126063, 131979, 160839, 172753, 178227, 191429, 202797, 222111, 224721, 244237, 246123, 286713, 307951, 314019, 378189, 395937, 482517, 518259, 534681, 574287, 608391, 666333, 674163, 732711, 738369, 860139, 923853, 942057, 1011839, 1187811, 1554777, 1722861, 1998999, 2198133, 2215107, 2771559, 2826171, 3035517, 3563433, 4664331, 5168583, 6594399, 7082873, 8314677, 9106551, 13992993, 15505749, 19783197, 21248619, 24944031, 27319653, 63745857, 81958959, 191237571]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 573712713 :=
  checked small middle 19 (573712713/2) 27 573712713 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 573712713 7 13 :=
  rep_checked 573712713 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res23 : Rep 573712713 23 41 :=
  rep_checked 573712713 23 41 [1, 3, 7, 9, 21] (fun i => ([0, 1, 25, 3, 4, 28, 29, 7, 8, 9, 10, 11, 12, 13, 37, 38, 16, 17, 41, 19, 20, 21, 22] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 573712713 29 47 :=
  rep_checked 573712713 29 47 [1, 3, 7, 9, 21, 23] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res37 : Rep 573712713 37 55 :=
  rep_checked 573712713 37 55 [1, 3, 7, 9, 21, 23] (fun i => ([0, 1, 39, 3, 4, 42, 43, 7, 8, 9, 10, 11, 12, 13, 51, 52, 16, 17, 55, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res41 : Rep 573712713 41 59 :=
  rep_checked 573712713 41 59 [1, 3, 7, 9, 21, 23, 27] (fun i => ([0, 1, 43, 3, 4, 46, 47, 7, 8, 9, 10, 11, 12, 13, 55, 56, 16, 17, 59, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 43 1 [(41,1,false)] 13992993 26484480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 43 1 [(41,1,false)] 517740741 980622720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 19 43 1 [(41,1,false)] 19156407417 36283737600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 19 43 1 [(41,1,false)] 708787074429 1342498988160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 19 43 1 [(41,1,false)] 26225121753873 49672463258880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 19 43 1 [(41,1,false)] 970329504893301 1837881141275520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 43 1 [(37,1,false),(41,1,false)] 378189 696960 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block6 ?_
  refine next_exp block7 ?_
  refine next_exp block8 ?_
  refine next_exp block9 ?_
  refine next_exp block10 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block11 : slots 19 43 1 [(37,1,false),(41,1,false)] 10967481 20235072 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 19 43 1 [(37,1,false),(41,1,false)] 318056949 586840320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 19 43 1 [(37,1,false),(41,1,false)] 9223651521 17018392512 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 19 43 1 [(37,1,false),(41,1,false)] 267485894109 493533406080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 43 1 [(37,1,false),(41,1,false)] 7757090929161 14312468799552 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 43 1 [(37,1,false),(41,1,false)] 224955636945669 415061595210240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 19 43 1 [(37,1,false),(41,1,false)] 6523713471424401 12036786261120192 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 13041 23232 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block11 ?_
  refine next_exp block12 ?_
  refine next_exp block13 ?_
  refine next_exp block14 ?_
  refine next_exp block15 ?_
  refine next_exp block16 ?_
  refine next_exp block17 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block19 : slots 19 43 1 [(37,1,false),(41,1,false)] 8698347 16059120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 19 43 1 [(37,1,false),(41,1,false)] 252252063 466249784 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block21 : slots 19 43 1 [(37,1,false),(41,1,false)] 7315309827 13521779040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 19 43 1 [(37,1,false),(41,1,false)] 212143984983 392132127464 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 43 1 [(37,1,false),(41,1,false)] 6152175564507 11371832231760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 19 43 1 [(37,1,false),(41,1,false)] 178413091370703 329783135256344 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 19 43 1 [(37,1,false),(41,1,false)] 5173979649750387 9563710922969280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 299943 535304 = true := by
  rw [slots]
  refine next_exp block19 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  refine next_exp block25 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block26 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 6898689 12312960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 158669847 283199048 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 3649406481 6513579072 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 83936349063 149812319624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 1930536028449 3445683352320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 44402328654327 79250717104328 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 1021253559049521 1822766493400512 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 43 1 [(23,1,false),(29,1,false),(37,1,false),(41,1,false)] 567 968 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block18 ?_
  refine next_exp block26 ?_
  refine next_exp block27 ?_
  refine next_exp block28 ?_
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block37 : slots 19 43 1 [] 4015988991 7925480640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 19 43 1 [] 164655548631 325133408160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block39 : slots 19 43 1 [] 6750877493871 13330658436480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 19 43 1 [] 276785977248711 546557184597600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 19 43 1 [] 11348225067197151 22408844757203520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block36 : slots 19 43 1 [(41,1,false)] 97950951 188701920 = true := by
  rw [slots]
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  refine next_exp block41 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block43 : slots 19 43 1 [] 148591592667 293451348960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 19 43 1 [] 6092255299347 12038492244240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block45 : slots 19 43 1 [] 249782467273227 493585168950720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block46 : slots 19 43 1 [] 10241081158202307 20236998913916400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 19 43 1 [(41,1,false)] 3624185187 6986936880 = true := by
  rw [slots]
  refine next_exp block43 ?_
  refine next_exp block44 ?_
  refine next_exp block45 ?_
  refine next_exp block46 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block47 : slots 19 43 1 [(41,1,false)] 134094851919 258521630400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block48 : slots 19 43 1 [(41,1,false)] 4961509521003 9565305290640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 19 43 1 [(41,1,false)] 183575852277111 353916300719520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block50 : slots 19 43 1 [(41,1,false)] 6792306534253107 13094903131588080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 19 43 1 [(37,1,false),(41,1,false)] 2647323 4965840 = true := by
  rw [slots]
  refine next_exp block36 ?_
  refine next_exp block42 ?_
  refine next_exp block47 ?_
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  refine next_exp block50 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block53 : slots 19 43 1 [] 116463680739 230103121248 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block54 : slots 19 43 1 [] 4775010910299 9439706616912 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block55 : slots 19 43 1 [] 195775447322259 387033449939136 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block56 : slots 19 43 1 [] 8026793340212619 15868376926150320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block52 : slots 19 43 1 [(41,1,false)] 2840577579 5478645744 = true := by
  rw [slots]
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  refine next_exp block55 ?_
  refine next_exp block56 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block57 : slots 19 43 1 [(41,1,false)] 105101370423 202854067416 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block58 : slots 19 43 1 [(41,1,false)] 3888750705651 7505744669280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block59 : slots 19 43 1 [(41,1,false)] 143883776109087 277712696938248 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block60 : slots 19 43 1 [(41,1,false)] 5323699716036219 10275369930890064 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block51 : slots 19 43 1 [(37,1,false),(41,1,false)] 76772367 144174888 = true := by
  rw [slots]
  refine next_exp block52 ?_
  refine next_exp block57 ?_
  refine next_exp block58 ?_
  refine next_exp block59 ?_
  refine next_exp block60 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block61 : slots 19 43 1 [(37,1,false),(41,1,false)] 2226398643 4181237280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block62 : slots 19 43 1 [(37,1,false),(41,1,false)] 64565560647 121256046648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block63 : slots 19 43 1 [(37,1,false),(41,1,false)] 1872401258763 3516425518320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block64 : slots 19 43 1 [(37,1,false),(41,1,false)] 54299636504127 101976340196808 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block65 : slots 19 43 1 [(37,1,false),(41,1,false)] 1574689458619683 2957313865872960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 91287 165528 = true := by
  rw [slots]
  refine next_exp block35 ?_
  refine next_exp block51 ?_
  refine next_exp block61 ?_
  refine next_exp block62 ?_
  refine next_exp block63 ?_
  refine next_exp block64 ?_
  refine next_exp block65 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block69 : slots 19 43 1 [] 92367746793 182616283080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block70 : slots 19 43 1 [] 3787077618513 7491615613020 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block71 : slots 19 43 1 [] 155270182359033 307160588140560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block72 : slots 19 43 1 [] 6366077476720353 12593588461769700 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block68 : slots 19 43 1 [(41,1,false)] 2252871873 4348006740 = true := by
  rw [slots]
  refine next_exp block69 ?_
  refine next_exp block70 ?_
  refine next_exp block71 ?_
  refine next_exp block72 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block73 : slots 19 43 1 [(41,1,false)] 83356259301 160990670610 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block74 : slots 19 43 1 [(41,1,false)] 3084181594137 5956769233800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block75 : slots 19 43 1 [(41,1,false)] 114114718983069 220400576071830 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block76 : slots 19 43 1 [(41,1,false)] 4222244602373553 8154821429078940 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block67 : slots 19 43 1 [(37,1,false),(41,1,false)] 60888429 114421230 = true := by
  rw [slots]
  refine next_exp block68 ?_
  refine next_exp block73 ?_
  refine next_exp block74 ?_
  refine next_exp block75 ?_
  refine next_exp block76 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block77 : slots 19 43 1 [(37,1,false),(41,1,false)] 1765764441 3322029711 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block78 : slots 19 43 1 [(37,1,false),(41,1,false)] 51207168789 96342675660 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block79 : slots 19 43 1 [(37,1,false),(41,1,false)] 1485007894881 2793941408181 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block80 : slots 19 43 1 [(37,1,false),(41,1,false)] 43065228951549 81024304651290 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block81 : slots 19 43 1 [(37,1,false),(41,1,false)] 1248891639594921 2349704838701451 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block66 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 2099601 3814041 = true := by
  rw [slots]
  refine next_exp block67 ?_
  refine next_exp block77 ?_
  refine next_exp block78 ?_
  refine next_exp block79 ?_
  refine next_exp block80 ?_
  refine next_exp block81 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block82 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 48290823 87729840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block83 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 1110688929 2017793217 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block84 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 25545845367 46409250888 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block85 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 587554443441 1067412777321 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block86 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 13513752199143 24550493885280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block87 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 310816300580289 564661359368337 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block88 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 7148774913346647 12987211265478648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 19 43 1 [(23,1,false),(29,1,false),(37,1,false),(41,1,false)] 3969 6897 = true := by
  rw [slots]
  refine next_exp block34 ?_
  refine next_exp block66 ?_
  refine next_exp block82 ?_
  refine next_exp block83 ?_
  refine next_exp block84 ?_
  refine next_exp block85 ?_
  refine next_exp block86 ?_
  refine next_exp block87 ?_
  refine next_exp block88 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block93 : slots 19 43 1 [] 28111922937 55617408000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block94 : slots 19 43 1 [] 1152588840417 2281637952000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block95 : slots 19 43 1 [] 47256142457097 93548480256000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block96 : slots 19 43 1 [] 1937501840740977 3835489014720000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block92 : slots 19 43 1 [(41,1,false)] 685656657 1324224000 = true := by
  rw [slots]
  refine next_exp block93 ?_
  refine next_exp block94 ?_
  refine next_exp block95 ?_
  refine next_exp block96 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block97 : slots 19 43 1 [(41,1,false)] 25369296309 49031136000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block98 : slots 19 43 1 [(41,1,false)] 938663963433 1814186880000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block99 : slots 19 43 1 [(41,1,false)] 34730566647021 67124949408000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block100 : slots 19 43 1 [(41,1,false)] 1285030965939777 2483623162944000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block91 : slots 19 43 1 [(37,1,false),(41,1,false)] 18531261 34848000 = true := by
  rw [slots]
  refine next_exp block92 ?_
  refine next_exp block97 ?_
  refine next_exp block98 ?_
  refine next_exp block99 ?_
  refine next_exp block100 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block102 : slots 19 43 1 [(41,1,false)] 19884043053 38446636800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block103 : slots 19 43 1 [(41,1,false)] 735709592961 1423537315200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block104 : slots 19 43 1 [(41,1,false)] 27221254939557 52671892416000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block105 : slots 19 43 1 [(41,1,false)] 1007186432763609 1948861031145600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block101 : slots 19 43 1 [(37,1,false),(41,1,false)] 537406569 1011753600 = true := by
  rw [slots]
  refine next_exp block102 ?_
  refine next_exp block103 ?_
  refine next_exp block104 ?_
  refine next_exp block105 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block106 : slots 19 43 1 [(37,1,false),(41,1,false)] 15584790501 29342016000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block107 : slots 19 43 1 [(37,1,false),(41,1,false)] 451958924529 850919625600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block108 : slots 19 43 1 [(37,1,false),(41,1,false)] 13106808811341 24676670304000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block109 : slots 19 43 1 [(37,1,false),(41,1,false)] 380097455528889 715623439977600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block110 : slots 19 43 1 [(37,1,false),(41,1,false)] 11022826210337781 20753079760512000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block90 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 639009 1161600 = true := by
  rw [slots]
  refine next_exp block91 ?_
  refine next_exp block101 ?_
  refine next_exp block106 ?_
  refine next_exp block107 ?_
  refine next_exp block108 ?_
  refine next_exp block109 ?_
  refine next_exp block110 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block112 : slots 19 43 1 [(37,1,false),(41,1,false)] 426219003 802956000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block113 : slots 19 43 1 [(37,1,false),(41,1,false)] 12360351087 23312489200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block114 : slots 19 43 1 [(37,1,false),(41,1,false)] 358450181523 676088952000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block115 : slots 19 43 1 [(37,1,false),(41,1,false)] 10395055264167 19606606373200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block116 : slots 19 43 1 [(37,1,false),(41,1,false)] 301456602660843 568591611588000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block117 : slots 19 43 1 [(37,1,false),(41,1,false)] 8742241477164447 16489156762817200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block111 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 14697207 26765200 = true := by
  rw [slots]
  refine next_exp block112 ?_
  refine next_exp block113 ?_
  refine next_exp block114 ?_
  refine next_exp block115 ?_
  refine next_exp block116 ?_
  refine next_exp block117 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block118 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 338035761 615648000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block119 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 7774822503 14159952400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block120 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 178820917569 325678953600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block121 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 4112881104087 7490615981200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block122 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 94596265394001 172284167616000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block123 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 2175714104062023 3962535855216400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block89 : slots 19 43 1 [(23,1,false),(29,1,false),(37,1,false),(41,1,false)] 27783 48400 = true := by
  rw [slots]
  refine next_exp block90 ?_
  refine next_exp block111 ?_
  refine next_exp block118 ?_
  refine next_exp block119 ?_
  refine next_exp block120 ?_
  refine next_exp block121 ?_
  refine next_exp block122 ?_
  refine next_exp block123 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block128 : slots 19 43 1 [] 196783460559 389460899520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block129 : slots 19 43 1 [] 8068121882919 15977169758880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block130 : slots 19 43 1 [] 330792997199679 655073232992640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block127 : slots 19 43 1 [(41,1,false)] 4799596599 9272878560 = true := by
  rw [slots]
  refine next_exp block128 ?_
  refine next_exp block129 ?_
  refine next_exp block130 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block131 : slots 19 43 1 [(41,1,false)] 177585074163 343340529840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block132 : slots 19 43 1 [(41,1,false)] 6570647744031 12703843627200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block133 : slots 19 43 1 [(41,1,false)] 243113966529147 470042458229520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block134 : slots 19 43 1 [(41,1,false)] 8995216761578439 17391571198515360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block126 : slots 19 43 1 [(37,1,false),(41,1,false)] 129718827 244023120 = true := by
  rw [slots]
  refine next_exp block127 ?_
  refine next_exp block131 ?_
  refine next_exp block132 ?_
  refine next_exp block133 ?_
  refine next_exp block134 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block135 : slots 19 43 1 [(37,1,false),(41,1,false)] 3761845983 7084804584 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block136 : slots 19 43 1 [(37,1,false),(41,1,false)] 109093533507 205467467040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block137 : slots 19 43 1 [(37,1,false),(41,1,false)] 3163712471703 5958564678264 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block138 : slots 19 43 1 [(37,1,false),(41,1,false)] 91747661679387 172798383803760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block139 : slots 19 43 1 [(37,1,false),(41,1,false)] 2660682188702223 5011153138443144 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block125 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 4473063 8134104 = true := by
  rw [slots]
  refine next_exp block126 ?_
  refine next_exp block135 ?_
  refine next_exp block136 ?_
  refine next_exp block137 ?_
  refine next_exp block138 ?_
  refine next_exp block139 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block140 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 102880449 187423313 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block141 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 2366250327 4311075120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block142 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 54423757521 99155066681 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block143 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 1251746422983 2280566872584 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block144 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 28790167728609 52453038408353 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block145 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 662173857758007 1206419883731040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block124 : slots 19 43 1 [(23,1,false),(29,1,false),(37,1,false),(41,1,false)] 194481 338921 = true := by
  rw [slots]
  refine next_exp block125 ?_
  refine next_exp block140 ?_
  refine next_exp block141 ?_
  refine next_exp block142 ?_
  refine next_exp block143 ?_
  refine next_exp block144 ?_
  refine next_exp block145 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block148 : slots 19 43 1 [(37,1,false),(41,1,false)] 908031789 1708248960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block149 : slots 19 43 1 [(37,1,false),(41,1,false)] 26332921881 49596161472 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block150 : slots 19 43 1 [(37,1,false),(41,1,false)] 763654734549 1438345624320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block151 : slots 19 43 1 [(37,1,false),(41,1,false)] 22145987301921 41712080046912 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block152 : slots 19 43 1 [(37,1,false),(41,1,false)] 642233631755709 1209650378302080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block147 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 31311441 56941632 = true := by
  rw [slots]
  refine next_exp block148 ?_
  refine next_exp block149 ?_
  refine next_exp block150 ?_
  refine next_exp block151 ?_
  refine next_exp block152 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block153 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 720163143 1312030104 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block154 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 16563752289 30179064960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block155 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 380966302647 694120866648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block156 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 8762224960881 15964782305472 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block157 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 201531174100263 367189995398424 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block158 : slots 19 43 1 [(29,1,false),(37,1,false),(41,1,false)] 4635217004306049 8445369896536320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block146 : slots 19 43 1 [(23,1,false),(29,1,false),(37,1,false),(41,1,false)] 1361367 2372568 = true := by
  rw [slots]
  refine next_exp block147 ?_
  refine next_exp block153 ?_
  refine next_exp block154 ?_
  refine next_exp block155 ?_
  refine next_exp block156 ?_
  refine next_exp block157 ?_
  refine next_exp block158 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block159 : slots 19 43 1 [(23,1,false),(29,1,false),(37,1,false),(41,1,false)] 9529569 16608097 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block160 : slots 19 43 1 [(23,1,false),(29,1,false),(37,1,false),(41,1,false)] 66706983 116256800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block161 : slots 19 43 1 [(23,1,false),(29,1,false),(37,1,false),(41,1,false)] 466948881 813797721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block162 : slots 19 43 1 [(23,1,false),(29,1,false),(37,1,false),(41,1,false)] 3268642167 5696584168 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block163 : slots 19 43 1 [(23,1,false),(29,1,false),(37,1,false),(41,1,false)] 22880495169 39876089297 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block164 : slots 19 43 1 [(23,1,false),(29,1,false),(37,1,false),(41,1,false)] 160163466183 279132625200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block165 : slots 19 43 1 [(23,1,false),(29,1,false),(37,1,false),(41,1,false)] 1121144263281 1953928376521 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block166 : slots 19 43 1 [(23,1,false),(29,1,false),(37,1,false),(41,1,false)] 7848009842967 13677498635768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block167 : slots 19 43 1 [(23,1,false),(29,1,false),(37,1,false),(41,1,false)] 54936068900769 95742490450497 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block168 : slots 19 43 1 [(23,1,false),(29,1,false),(37,1,false),(41,1,false)] 384552482305383 670197433153600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block169 : slots 19 43 1 [(23,1,false),(29,1,false),(37,1,false),(41,1,false)] 2691867376137681 4691382032075321 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 43 1 [(7,1,false),(23,1,false),(29,1,false),(37,1,false),(41,1,false)] 81 121 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block33 ?_
  refine next_exp block89 ?_
  refine next_exp block124 ?_
  refine next_exp block146 ?_
  refine next_exp block159 ?_
  refine next_exp block160 ?_
  refine next_exp block161 ?_
  refine next_exp block162 ?_
  refine next_exp block163 ?_
  refine next_exp block164 ?_
  refine next_exp block165 ?_
  refine next_exp block166 ?_
  refine next_exp block167 ?_
  refine next_exp block168 ?_
  refine next_exp block169 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all626 : slots 19 43 1 [(3,4,true),(7,1,false),(23,1,false),(29,1,false),(37,1,false),(41,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,4,true),(7,1,false),(23,1,false),(29,1,false),(37,1,false),(41,1,false)] 43 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 43 ys := hy
  let X := 1 * (3:ℕ)^4 * (7:ℕ)^t1 * (23:ℕ)^t2 * (29:ℕ)^t3 * (37:ℕ)^t4 * (41:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(43^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (41:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (37:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (23:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=4) (e:=4) (by decide) all626 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=23) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=37) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=41) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 4
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 23 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 37 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 41 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp5 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=37) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 43 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=23) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=37) t4 hx (by decide) (by omega))).mul_left (cp (p:=41) t5 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 573712713) res7 (by decide : 0 < (573712713:ℕ)) (by decide +kernel) (t1-1)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 23) dm1 res23 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 37) dm3 res37 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 41) dm4 res41 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 7 1 t1 le1,factor 23 1 t2 le2,factor 29 1 t3 le3,factor 37 1 t4 le4,factor 41 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 43) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part0

namespace Part1

def small : List ℕ := [1, 3, 7, 9, 21, 23]
def middle : List ℕ := [27, 29, 37, 47, 63, 69, 81, 87, 111, 141, 161, 189, 203, 207, 259, 261, 329, 333, 423, 483, 567, 609, 621, 667, 777, 783, 851, 987, 999, 1073, 1081, 1269, 1363, 1449, 1739, 1827, 1863, 2001, 2331, 2349, 2553, 2961, 2997, 3219, 3243, 3807, 4089, 4347, 4669, 5217, 5481, 5957, 6003, 6993, 7511, 7567, 7659, 8883, 9541, 9657, 9729, 12173, 12267, 13041, 14007, 15651, 16443, 17871, 18009, 20979, 22533, 22701, 22977, 24679, 26649, 28623, 28971, 29187, 31349, 36519, 36801, 39997, 42021, 46953, 50431, 53613, 54027, 67599, 68103, 68931, 74037, 85869, 86913, 87561, 94047, 109557, 110403, 119991, 126063, 140859, 151293, 160839, 172753, 202797, 204309, 219443, 222111, 257607, 279979, 282141, 328671, 353017, 359973, 378189, 453879, 482517, 518259, 608391, 612927, 658329, 666333, 772821, 839937, 846423, 986013, 1059051, 1079919, 1159913, 1361637, 1554777, 1974987, 1998999, 2519811, 2539269, 3177153, 3239757, 3479739, 4084911, 4664331, 5924961, 7559433, 8119391, 9531459, 10439217, 13992993, 17774883, 22678299, 24358173, 28594377, 31317651, 73074519, 93952953, 219223557]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 657670671 :=
  checked small middle 19 (657670671/2) 27 657670671 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 657670671 7 13 :=
  rep_checked 657670671 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res23 : Rep 657670671 23 41 :=
  rep_checked 657670671 23 41 [1, 3, 7, 9, 21] (fun i => ([0, 1, 25, 3, 4, 28, 29, 7, 8, 9, 10, 11, 12, 13, 37, 38, 16, 17, 41, 19, 20, 21, 22] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 657670671 29 47 :=
  rep_checked 657670671 29 47 [1, 3, 7, 9, 21, 23] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res37 : Rep 657670671 37 55 :=
  rep_checked 657670671 37 55 [1, 3, 7, 9, 21, 23] (fun i => ([0, 1, 39, 3, 4, 42, 43, 7, 8, 9, 10, 11, 12, 13, 51, 52, 16, 17, 55, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res47 : Rep 657670671 47 65 :=
  rep_checked 657670671 47 65 [1, 3, 7, 9, 21, 23, 27] (fun i => ([0, 1, 49, 3, 4, 52, 53, 7, 8, 9, 10, 11, 12, 13, 61, 62, 16, 17, 65, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 49 1 [(37,1,false),(47,1,false)] 378189 696960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 49 1 [(37,1,false),(47,1,false)] 10967481 20235072 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 49 1 [(37,1,false),(47,1,false)] 318056949 586840320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 19 49 1 [(37,1,false),(47,1,false)] 9223651521 17018392512 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 19 49 1 [(37,1,false),(47,1,false)] 267485894109 493533406080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 19 49 1 [(37,1,false),(47,1,false)] 7757090929161 14312468799552 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 19 49 1 [(37,1,false),(47,1,false)] 224955636945669 415061595210240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 19 49 1 [(37,1,false),(47,1,false)] 6523713471424401 12036786261120192 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 13041 23232 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block5 ?_
  refine next_exp block6 ?_
  refine next_exp block7 ?_
  refine next_exp block8 ?_
  refine next_exp block9 ?_
  refine next_exp block10 ?_
  refine next_exp block11 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block12 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 299943 535304 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 6898689 12312960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 158669847 283199048 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 3649406481 6513579072 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 83936349063 149812319624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 1930536028449 3445683352320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 44402328654327 79250717104328 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block19 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 1021253559049521 1822766493400512 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 49 1 [(23,1,false),(29,1,false),(37,1,false),(47,1,false)] 567 968 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block12 ?_
  refine next_exp block13 ?_
  refine next_exp block14 ?_
  refine next_exp block15 ?_
  refine next_exp block16 ?_
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row25 : screen (nextPrime 19 0 4603694697 9057692160) 49 118 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row26 : screen (nextPrime 19 0 4603694697 9057692160) 167 18 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 19 49 1 [] 4603694697 9057692160 = true := by
  rw [slots]
  exact many_cert (L:=184) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=118) (n:=18) row25 row26)

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 49 1 [] 216373650759 425900233440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 19 49 1 [] 10169561585673 20017499673600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 19 49 1 [] 477969394526631 940822673361120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 49 1 [(47,1,false)] 97950951 188701920 = true := by
  rw [slots]
  refine next_exp block24 ?_
  refine next_exp block27 ?_
  refine next_exp block28 ?_
  refine next_exp block29 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block30 : slots 19 49 1 [(47,1,false)] 3624185187 6986936880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 19 49 1 [(47,1,false)] 134094851919 258521630400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 19 49 1 [(47,1,false)] 4961509521003 9565305290640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 19 49 1 [(47,1,false)] 183575852277111 353916300719520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 19 49 1 [(47,1,false)] 6792306534253107 13094903131588080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 19 49 1 [(37,1,false),(47,1,false)] 2647323 4965840 = true := by
  rw [slots]
  refine next_exp block23 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block36 : slots 19 49 1 [(47,1,false)] 2840577579 5478645744 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block37 : slots 19 49 1 [(47,1,false)] 105101370423 202854067416 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 19 49 1 [(47,1,false)] 3888750705651 7505744669280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block39 : slots 19 49 1 [(47,1,false)] 143883776109087 277712696938248 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 19 49 1 [(47,1,false)] 5323699716036219 10275369930890064 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 19 49 1 [(37,1,false),(47,1,false)] 76772367 144174888 = true := by
  rw [slots]
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block41 : slots 19 49 1 [(37,1,false),(47,1,false)] 2226398643 4181237280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 19 49 1 [(37,1,false),(47,1,false)] 64565560647 121256046648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 19 49 1 [(37,1,false),(47,1,false)] 1872401258763 3516425518320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 19 49 1 [(37,1,false),(47,1,false)] 54299636504127 101976340196808 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block45 : slots 19 49 1 [(37,1,false),(47,1,false)] 1574689458619683 2957313865872960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block21 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 91287 165528 = true := by
  rw [slots]
  refine next_exp block22 ?_
  refine next_exp block35 ?_
  refine next_exp block41 ?_
  refine next_exp block42 ?_
  refine next_exp block43 ?_
  refine next_exp block44 ?_
  refine next_exp block45 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block48 : slots 19 49 1 [(47,1,false)] 2252871873 4348006740 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 19 49 1 [(47,1,false)] 83356259301 160990670610 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block50 : slots 19 49 1 [(47,1,false)] 3084181594137 5956769233800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block51 : slots 19 49 1 [(47,1,false)] 114114718983069 220400576071830 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block52 : slots 19 49 1 [(47,1,false)] 4222244602373553 8154821429078940 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block47 : slots 19 49 1 [(37,1,false),(47,1,false)] 60888429 114421230 = true := by
  rw [slots]
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  refine next_exp block50 ?_
  refine next_exp block51 ?_
  refine next_exp block52 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block53 : slots 19 49 1 [(37,1,false),(47,1,false)] 1765764441 3322029711 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block54 : slots 19 49 1 [(37,1,false),(47,1,false)] 51207168789 96342675660 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block55 : slots 19 49 1 [(37,1,false),(47,1,false)] 1485007894881 2793941408181 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block56 : slots 19 49 1 [(37,1,false),(47,1,false)] 43065228951549 81024304651290 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block57 : slots 19 49 1 [(37,1,false),(47,1,false)] 1248891639594921 2349704838701451 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block46 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 2099601 3814041 = true := by
  rw [slots]
  refine next_exp block47 ?_
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  refine next_exp block55 ?_
  refine next_exp block56 ?_
  refine next_exp block57 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block58 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 48290823 87729840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block59 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 1110688929 2017793217 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block60 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 25545845367 46409250888 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block61 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 587554443441 1067412777321 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block62 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 13513752199143 24550493885280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block63 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 310816300580289 564661359368337 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block64 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 7148774913346647 12987211265478648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 19 49 1 [(23,1,false),(29,1,false),(37,1,false),(47,1,false)] 3969 6897 = true := by
  rw [slots]
  refine next_exp block21 ?_
  refine next_exp block46 ?_
  refine next_exp block58 ?_
  refine next_exp block59 ?_
  refine next_exp block60 ?_
  refine next_exp block61 ?_
  refine next_exp block62 ?_
  refine next_exp block63 ?_
  refine next_exp block64 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block69 : slots 19 49 1 [] 32225862879 63562752000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block70 : slots 19 49 1 [] 1514615555313 2988773568000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block71 : slots 19 49 1 [] 71186931099711 140473681920000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block72 : slots 19 49 1 [] 3345785761686417 6602264374464000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block68 : slots 19 49 1 [(47,1,false)] 685656657 1324224000 = true := by
  rw [slots]
  refine next_exp block69 ?_
  refine next_exp block70 ?_
  refine next_exp block71 ?_
  refine next_exp block72 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block73 : slots 19 49 1 [(47,1,false)] 25369296309 49031136000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block74 : slots 19 49 1 [(47,1,false)] 938663963433 1814186880000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block75 : slots 19 49 1 [(47,1,false)] 34730566647021 67124949408000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block76 : slots 19 49 1 [(47,1,false)] 1285030965939777 2483623162944000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block67 : slots 19 49 1 [(37,1,false),(47,1,false)] 18531261 34848000 = true := by
  rw [slots]
  refine next_exp block68 ?_
  refine next_exp block73 ?_
  refine next_exp block74 ?_
  refine next_exp block75 ?_
  refine next_exp block76 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block77 : slots 19 49 1 [(37,1,false),(47,1,false)] 537406569 1011753600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block78 : slots 19 49 1 [(37,1,false),(47,1,false)] 15584790501 29342016000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block79 : slots 19 49 1 [(37,1,false),(47,1,false)] 451958924529 850919625600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block80 : slots 19 49 1 [(37,1,false),(47,1,false)] 13106808811341 24676670304000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block81 : slots 19 49 1 [(37,1,false),(47,1,false)] 380097455528889 715623439977600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block66 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 639009 1161600 = true := by
  rw [slots]
  refine next_exp block67 ?_
  refine next_exp block77 ?_
  refine next_exp block78 ?_
  refine next_exp block79 ?_
  refine next_exp block80 ?_
  refine next_exp block81 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block83 : slots 19 49 1 [(37,1,false),(47,1,false)] 426219003 802956000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block84 : slots 19 49 1 [(37,1,false),(47,1,false)] 12360351087 23312489200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block85 : slots 19 49 1 [(37,1,false),(47,1,false)] 358450181523 676088952000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block86 : slots 19 49 1 [(37,1,false),(47,1,false)] 10395055264167 19606606373200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block87 : slots 19 49 1 [(37,1,false),(47,1,false)] 301456602660843 568591611588000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block82 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 14697207 26765200 = true := by
  rw [slots]
  refine next_exp block83 ?_
  refine next_exp block84 ?_
  refine next_exp block85 ?_
  refine next_exp block86 ?_
  refine next_exp block87 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block88 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 338035761 615648000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block89 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 7774822503 14159952400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block90 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 178820917569 325678953600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block91 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 4112881104087 7490615981200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block92 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 94596265394001 172284167616000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block93 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 2175714104062023 3962535855216400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block65 : slots 19 49 1 [(23,1,false),(29,1,false),(37,1,false),(47,1,false)] 27783 48400 = true := by
  rw [slots]
  refine next_exp block66 ?_
  refine next_exp block82 ?_
  refine next_exp block88 ?_
  refine next_exp block89 ?_
  refine next_exp block90 ?_
  refine next_exp block91 ?_
  refine next_exp block92 ?_
  refine next_exp block93 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block97 : slots 19 49 1 [(47,1,false)] 4799596599 9272878560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block98 : slots 19 49 1 [(47,1,false)] 177585074163 343340529840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block99 : slots 19 49 1 [(47,1,false)] 6570647744031 12703843627200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block100 : slots 19 49 1 [(47,1,false)] 243113966529147 470042458229520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block96 : slots 19 49 1 [(37,1,false),(47,1,false)] 129718827 244023120 = true := by
  rw [slots]
  refine next_exp block97 ?_
  refine next_exp block98 ?_
  refine next_exp block99 ?_
  refine next_exp block100 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block101 : slots 19 49 1 [(37,1,false),(47,1,false)] 3761845983 7084804584 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block102 : slots 19 49 1 [(37,1,false),(47,1,false)] 109093533507 205467467040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block103 : slots 19 49 1 [(37,1,false),(47,1,false)] 3163712471703 5958564678264 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block104 : slots 19 49 1 [(37,1,false),(47,1,false)] 91747661679387 172798383803760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block105 : slots 19 49 1 [(37,1,false),(47,1,false)] 2660682188702223 5011153138443144 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block95 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 4473063 8134104 = true := by
  rw [slots]
  refine next_exp block96 ?_
  refine next_exp block101 ?_
  refine next_exp block102 ?_
  refine next_exp block103 ?_
  refine next_exp block104 ?_
  refine next_exp block105 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block106 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 102880449 187423313 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block107 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 2366250327 4311075120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block108 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 54423757521 99155066681 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block109 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 1251746422983 2280566872584 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block110 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 28790167728609 52453038408353 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block111 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 662173857758007 1206419883731040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block94 : slots 19 49 1 [(23,1,false),(29,1,false),(37,1,false),(47,1,false)] 194481 338921 = true := by
  rw [slots]
  refine next_exp block95 ?_
  refine next_exp block106 ?_
  refine next_exp block107 ?_
  refine next_exp block108 ?_
  refine next_exp block109 ?_
  refine next_exp block110 ?_
  refine next_exp block111 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block113 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 31311441 56941632 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block114 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 720163143 1312030104 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block115 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 16563752289 30179064960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block116 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 380966302647 694120866648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block117 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 8762224960881 15964782305472 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block118 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 201531174100263 367189995398424 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block119 : slots 19 49 1 [(29,1,false),(37,1,false),(47,1,false)] 4635217004306049 8445369896536320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block112 : slots 19 49 1 [(23,1,false),(29,1,false),(37,1,false),(47,1,false)] 1361367 2372568 = true := by
  rw [slots]
  refine next_exp block113 ?_
  refine next_exp block114 ?_
  refine next_exp block115 ?_
  refine next_exp block116 ?_
  refine next_exp block117 ?_
  refine next_exp block118 ?_
  refine next_exp block119 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block120 : slots 19 49 1 [(23,1,false),(29,1,false),(37,1,false),(47,1,false)] 9529569 16608097 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block121 : slots 19 49 1 [(23,1,false),(29,1,false),(37,1,false),(47,1,false)] 66706983 116256800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block122 : slots 19 49 1 [(23,1,false),(29,1,false),(37,1,false),(47,1,false)] 466948881 813797721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block123 : slots 19 49 1 [(23,1,false),(29,1,false),(37,1,false),(47,1,false)] 3268642167 5696584168 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block124 : slots 19 49 1 [(23,1,false),(29,1,false),(37,1,false),(47,1,false)] 22880495169 39876089297 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block125 : slots 19 49 1 [(23,1,false),(29,1,false),(37,1,false),(47,1,false)] 160163466183 279132625200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block126 : slots 19 49 1 [(23,1,false),(29,1,false),(37,1,false),(47,1,false)] 1121144263281 1953928376521 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block127 : slots 19 49 1 [(23,1,false),(29,1,false),(37,1,false),(47,1,false)] 7848009842967 13677498635768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block128 : slots 19 49 1 [(23,1,false),(29,1,false),(37,1,false),(47,1,false)] 54936068900769 95742490450497 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block129 : slots 19 49 1 [(23,1,false),(29,1,false),(37,1,false),(47,1,false)] 384552482305383 670197433153600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block130 : slots 19 49 1 [(23,1,false),(29,1,false),(37,1,false),(47,1,false)] 2691867376137681 4691382032075321 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 49 1 [(7,1,false),(23,1,false),(29,1,false),(37,1,false),(47,1,false)] 81 121 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block20 ?_
  refine next_exp block65 ?_
  refine next_exp block94 ?_
  refine next_exp block112 ?_
  refine next_exp block120 ?_
  refine next_exp block121 ?_
  refine next_exp block122 ?_
  refine next_exp block123 ?_
  refine next_exp block124 ?_
  refine next_exp block125 ?_
  refine next_exp block126 ?_
  refine next_exp block127 ?_
  refine next_exp block128 ?_
  refine next_exp block129 ?_
  refine next_exp block130 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all626 : slots 19 49 1 [(3,4,true),(7,1,false),(23,1,false),(29,1,false),(37,1,false),(47,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,4,true),(7,1,false),(23,1,false),(29,1,false),(37,1,false),(47,1,false)] 49 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 49 ys := hy
  let X := 1 * (3:ℕ)^4 * (7:ℕ)^t1 * (23:ℕ)^t2 * (29:ℕ)^t3 * (37:ℕ)^t4 * (47:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(49^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (47:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (37:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (23:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=4) (e:=4) (by decide) all626 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=23) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=37) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=47) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 4
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 23 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 37 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 47 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp5 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=37) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 49 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=23) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=37) t4 hx (by decide) (by omega))).mul_left (cp (p:=47) t5 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 657670671) res7 (by decide : 0 < (657670671:ℕ)) (by decide +kernel) (t1-1)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 23) dm1 res23 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 37) dm3 res37 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 47) dm4 res47 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 7 1 t1 le1,factor 23 1 t2 le2,factor 29 1 t3 le3,factor 37 1 t4 le4,factor 47 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 49) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part1

namespace Part2

def small : List ℕ := [1, 3, 7, 9, 21, 23]
def middle : List ℕ := [27, 37, 41, 63, 69, 81, 111, 123, 161, 189, 207, 259, 287, 333, 369, 483, 567, 621, 777, 851, 861, 943, 999, 1107, 1449, 1517, 1863, 2331, 2553, 2583, 2829, 2997, 3321, 4347, 4551, 5957, 6601, 6993, 7659, 7749, 8487, 10619, 13041, 13653, 17871, 19803, 20979, 22977, 23247, 25461, 31857, 34891, 40959, 53613, 59409, 68931, 76383, 95571, 104673, 122877, 160839, 178227, 244237, 286713, 314019, 482517, 534681, 732711, 860139, 942057, 2198133, 2826171, 6594399]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 19783197 :=
  checked small middle 19 (19783197/2) 27 19783197 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 19783197 7 13 :=
  rep_checked 19783197 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res23 : Rep 19783197 23 41 :=
  rep_checked 19783197 23 41 [1, 3, 7, 9, 21] (fun i => ([0, 1, 25, 3, 4, 28, 29, 7, 8, 9, 10, 11, 12, 13, 37, 38, 16, 17, 41, 19, 20, 21, 22] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res37 : Rep 19783197 37 55 :=
  rep_checked 19783197 37 55 [1, 3, 7, 9, 21, 23] (fun i => ([0, 1, 39, 3, 4, 42, 43, 7, 8, 9, 10, 11, 12, 13, 51, 52, 16, 17, 55, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res41 : Rep 19783197 41 59 :=
  rep_checked 19783197 41 59 [1, 3, 7, 9, 21, 23, 27] (fun i => ([0, 1, 43, 3, 4, 46, 47, 7, 8, 9, 10, 11, 12, 13, 55, 56, 16, 17, 59, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 43 2 [(41,1,false)] 482517 882816 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 43 2 [(41,1,false)] 17853129 32687424 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 43 2 [(41,1,false)] 660565773 1209457920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 19 43 2 [(41,1,false)] 24440933601 44749966272 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 19 43 2 [(41,1,false)] 904314543237 1655748775296 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 19 43 2 [(41,1,false)] 33459638099769 61262704709184 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 43 2 [(37,1,false),(41,1,false)] 13041 23232 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block5 ?_
  refine next_exp block6 ?_
  refine next_exp block7 ?_
  refine next_exp block8 ?_
  refine next_exp block9 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block10 : slots 19 43 2 [(37,1,false),(41,1,false)] 299943 535304 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 19 43 2 [(37,1,false),(41,1,false)] 6898689 12312960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 19 43 2 [(37,1,false),(41,1,false)] 158669847 283199048 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 19 43 2 [(37,1,false),(41,1,false)] 3649406481 6513579072 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 19 43 2 [(37,1,false),(41,1,false)] 83936349063 149812319624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 43 2 [(37,1,false),(41,1,false)] 1930536028449 3445683352320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 43 2 [(37,1,false),(41,1,false)] 44402328654327 79250717104328 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 43 2 [(23,1,false),(37,1,false),(41,1,false)] 567 968 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block10 ?_
  refine next_exp block11 ?_
  refine next_exp block12 ?_
  refine next_exp block13 ?_
  refine next_exp block14 ?_
  refine next_exp block15 ?_
  refine next_exp block16 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row21 : screen (nextPrime 19 1 138482379 264182688) 43 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row22 : screen (nextPrime 19 1 138482379 264182688) 47 40 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 19 43 2 [] 138482379 264182688 = true := by
  rw [slots]
  exact many_cert (L:=86) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=4) (n:=40) row21 row22)

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 43 2 [] 5677777539 10837780272 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 19 43 2 [] 232788879099 444355281216 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 19 43 2 [] 9544344043059 18218572819920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block19 : slots 19 43 2 [(41,1,false)] 3377619 6290064 = true := by
  rw [slots]
  refine next_exp block20 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  refine next_exp block25 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row28 : screen (nextPrime 19 1 5123848023 9781711632) 43 30 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row29 : screen (nextPrime 19 1 5123848023 9781711632) 73 15 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 43 2 [] 5123848023 9781711632 = true := by
  rw [slots]
  exact many_cert (L:=87) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30) (n:=15) row28 row29)

set_option maxHeartbeats 6400000 in
lemma block30 : slots 19 43 2 [] 210077768943 401283074808 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 19 43 2 [] 8613188526663 16452838965024 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block26 : slots 19 43 2 [(41,1,false)] 124971903 232897896 = true := by
  rw [slots]
  refine next_exp block27 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block32 : slots 19 43 2 [(41,1,false)] 4623960411 8617387680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 19 43 2 [(41,1,false)] 171086535207 318843509688 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 19 43 2 [(41,1,false)] 6330201802659 11797210023984 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 19 43 2 [(41,1,false)] 234217466698383 436496771052936 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 19 43 2 [(37,1,false),(41,1,false)] 91287 165528 = true := by
  rw [slots]
  refine next_exp block19 ?_
  refine next_exp block26 ?_
  refine next_exp block32 ?_
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row39 : screen (nextPrime 19 1 3185094717 6087209436) 43 10 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row40 : screen (nextPrime 19 1 3185094717 6087209436) 53 38 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 19 43 2 [] 3185094717 6087209436 = true := by
  rw [slots]
  exact many_cert (L:=90) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=10) (n:=38) row39 row40)

set_option maxHeartbeats 6400000 in
lemma block41 : slots 19 43 2 [] 130588883397 249720520434 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 19 43 2 [] 5354144219277 10238686271352 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 19 43 2 [] 219519912990357 419786282058990 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block37 : slots 19 43 2 [(41,1,false)] 77685237 144933558 = true := by
  rw [slots]
  refine next_exp block38 ?_
  refine next_exp block41 ?_
  refine next_exp block42 ?_
  refine next_exp block43 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block45 : slots 19 43 2 [] 117848504529 225386938854 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block46 : slots 19 43 2 [] 4831788685689 9246230848701 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block47 : slots 19 43 2 [] 198103336113249 379100831152428 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 19 43 2 [(41,1,false)] 2874353769 5366355687 = true := by
  rw [slots]
  refine next_exp block45 ?_
  refine next_exp block46 ?_
  refine next_exp block47 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block48 : slots 19 43 2 [(41,1,false)] 106351089453 198558974460 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 19 43 2 [(41,1,false)] 3934990309761 7346685869061 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block50 : slots 19 43 2 [(41,1,false)] 145594641461157 271827380969298 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block36 : slots 19 43 2 [(37,1,false),(41,1,false)] 2099601 3814041 = true := by
  rw [slots]
  refine next_exp block37 ?_
  refine next_exp block44 ?_
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  refine next_exp block50 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block53 : slots 19 43 2 [] 73257178491 140016824640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block54 : slots 19 43 2 [] 3003544318131 5744023544160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block55 : slots 19 43 2 [] 123145317043371 235508299044480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block52 : slots 19 43 2 [(41,1,false)] 1786760451 3333733920 = true := by
  rw [slots]
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  refine next_exp block55 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block56 : slots 19 43 2 [(41,1,false)] 66110136687 123435884880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block57 : slots 19 43 2 [(41,1,false)] 2446075057419 4567215470400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block58 : slots 19 43 2 [(41,1,false)] 90504777124503 168987060134640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block51 : slots 19 43 2 [(37,1,false),(41,1,false)] 48290823 87729840 = true := by
  rw [slots]
  refine next_exp block52 ?_
  refine next_exp block56 ?_
  refine next_exp block57 ?_
  refine next_exp block58 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block59 : slots 19 43 2 [(37,1,false),(41,1,false)] 1110688929 2017793217 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block60 : slots 19 43 2 [(37,1,false),(41,1,false)] 25545845367 46409250888 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block61 : slots 19 43 2 [(37,1,false),(41,1,false)] 587554443441 1067412777321 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block62 : slots 19 43 2 [(37,1,false),(41,1,false)] 13513752199143 24550493885280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 19 43 2 [(23,1,false),(37,1,false),(41,1,false)] 3969 6897 = true := by
  rw [slots]
  refine next_exp block18 ?_
  refine next_exp block36 ?_
  refine next_exp block51 ?_
  refine next_exp block59 ?_
  refine next_exp block60 ?_
  refine next_exp block61 ?_
  refine next_exp block62 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row67 : screen (nextPrime 19 1 969376653 1853913600) 43 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row68 : screen (nextPrime 19 1 969376653 1853913600) 47 20 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row69 : screen (nextPrime 19 1 969376653 1853913600) 67 25 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block66 : slots 19 43 2 [] 969376653 1853913600 = true := by
  rw [slots]
  exact many_cert (L:=91) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=4) (n:=45) row67 (window_cat (m:=20) (n:=25) row68 row69))

set_option maxHeartbeats 6400000 in
lemma block70 : slots 19 43 2 [] 39744442773 76054598400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block71 : slots 19 43 2 [] 1629522153693 3118282675200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block72 : slots 19 43 2 [] 66810408301413 127849633824000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block65 : slots 19 43 2 [(41,1,false)] 23643333 44140800 = true := by
  rw [slots]
  refine next_exp block66 ?_
  refine next_exp block70 ?_
  refine next_exp block71 ?_
  refine next_exp block72 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block74 : slots 19 43 2 [] 35866936161 68643590400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block75 : slots 19 43 2 [] 1470544382601 2816021577600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block76 : slots 19 43 2 [] 60292319686641 115458519052800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block73 : slots 19 43 2 [(41,1,false)] 874803321 1634371200 = true := by
  rw [slots]
  refine next_exp block74 ?_
  refine next_exp block75 ?_
  refine next_exp block76 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block77 : slots 19 43 2 [(41,1,false)] 32367722877 60472896000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block78 : slots 19 43 2 [(41,1,false)] 1197605746449 2237498313600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block79 : slots 19 43 2 [(41,1,false)] 44311412618613 82787438764800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block64 : slots 19 43 2 [(37,1,false),(41,1,false)] 639009 1161600 = true := by
  rw [slots]
  refine next_exp block65 ?_
  refine next_exp block73 ?_
  refine next_exp block77 ?_
  refine next_exp block78 ?_
  refine next_exp block79 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row83 : screen (nextPrime 19 1 22295663019 42717259200) 43 18 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row84 : screen (nextPrime 19 1 22295663019 42717259200) 61 35 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block82 : slots 19 43 2 [] 22295663019 42717259200 = true := by
  rw [slots]
  exact many_cert (L:=95) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=18) (n:=35) row83 row84)

set_option maxHeartbeats 6400000 in
lemma block85 : slots 19 43 2 [] 914122183779 1752424704800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block86 : slots 19 43 2 [] 37479009534939 71850429974400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block81 : slots 19 43 2 [(41,1,false)] 543796659 1017077600 = true := by
  rw [slots]
  refine next_exp block82 ?_
  refine next_exp block85 ?_
  refine next_exp block86 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block87 : slots 19 43 2 [(41,1,false)] 20120476383 37658636400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block88 : slots 19 43 2 [(41,1,false)] 744457626171 1393396312000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block89 : slots 19 43 2 [(41,1,false)] 27544932168327 51555690309200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block80 : slots 19 43 2 [(37,1,false),(41,1,false)] 14697207 26765200 = true := by
  rw [slots]
  refine next_exp block81 ?_
  refine next_exp block87 ?_
  refine next_exp block88 ?_
  refine next_exp block89 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block90 : slots 19 43 2 [(37,1,false),(41,1,false)] 338035761 615648000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block91 : slots 19 43 2 [(37,1,false),(41,1,false)] 7774822503 14159952400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block92 : slots 19 43 2 [(37,1,false),(41,1,false)] 178820917569 325678953600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block93 : slots 19 43 2 [(37,1,false),(41,1,false)] 4112881104087 7490615981200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block94 : slots 19 43 2 [(37,1,false),(41,1,false)] 94596265394001 172284167616000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block63 : slots 19 43 2 [(23,1,false),(37,1,false),(41,1,false)] 27783 48400 = true := by
  rw [slots]
  refine next_exp block64 ?_
  refine next_exp block80 ?_
  refine next_exp block90 ?_
  refine next_exp block91 ?_
  refine next_exp block92 ?_
  refine next_exp block93 ?_
  refine next_exp block94 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row99 : screen (nextPrime 19 1 6785636571 12982029984) 43 16 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row100 : screen (nextPrime 19 1 6785636571 12982029984) 59 34 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block98 : slots 19 43 2 [] 6785636571 12982029984 = true := by
  rw [slots]
  exact many_cert (L:=92) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=16) (n:=34) row99 row100)

set_option maxHeartbeats 6400000 in
lemma block101 : slots 19 43 2 [] 278211099411 532572325296 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block102 : slots 19 43 2 [] 11406655075851 21835774433088 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block97 : slots 19 43 2 [(41,1,false)] 165503331 309095952 = true := by
  rw [slots]
  refine next_exp block98 ?_
  refine next_exp block101 ?_
  refine next_exp block102 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block103 : slots 19 43 2 [(41,1,false)] 6123623247 11444684328 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block104 : slots 19 43 2 [(41,1,false)] 226574060139 423461454240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block105 : slots 19 43 2 [(41,1,false)] 8383240225143 15668081940984 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block96 : slots 19 43 2 [(37,1,false),(41,1,false)] 4473063 8134104 = true := by
  rw [slots]
  refine next_exp block97 ?_
  refine next_exp block103 ?_
  refine next_exp block104 ?_
  refine next_exp block105 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block108 : slots 19 43 2 [] 156069641133 299127607548 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block109 : slots 19 43 2 [] 6398855286453 12271353995362 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block110 : slots 19 43 2 [] 262353066744573 503132635895736 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block107 : slots 19 43 2 [(41,1,false)] 3806576613 7122085894 = true := by
  rw [slots]
  refine next_exp block108 ?_
  refine next_exp block109 ?_
  refine next_exp block110 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block111 : slots 19 43 2 [(41,1,false)] 140843334681 263704601391 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block112 : slots 19 43 2 [(41,1,false)] 5211203383197 9757257674780 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block113 : slots 19 43 2 [(41,1,false)] 192814525178289 361018721390173 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block106 : slots 19 43 2 [(37,1,false),(41,1,false)] 102880449 187423313 = true := by
  rw [slots]
  refine next_exp block107 ?_
  refine next_exp block111 ?_
  refine next_exp block112 ?_
  refine next_exp block113 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block114 : slots 19 43 2 [(37,1,false),(41,1,false)] 2366250327 4311075120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block115 : slots 19 43 2 [(37,1,false),(41,1,false)] 54423757521 99155066681 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block116 : slots 19 43 2 [(37,1,false),(41,1,false)] 1251746422983 2280566872584 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block117 : slots 19 43 2 [(37,1,false),(41,1,false)] 28790167728609 52453038408353 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block95 : slots 19 43 2 [(23,1,false),(37,1,false),(41,1,false)] 194481 338921 = true := by
  rw [slots]
  refine next_exp block96 ?_
  refine next_exp block106 ?_
  refine next_exp block114 ?_
  refine next_exp block115 ?_
  refine next_exp block116 ?_
  refine next_exp block117 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block121 : slots 19 43 2 [] 47499455997 90878844672 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block122 : slots 19 43 2 [] 1947477695877 3728196413568 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block123 : slots 19 43 2 [] 79846585530957 152858216738304 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block120 : slots 19 43 2 [(41,1,false)] 1158523317 2163782016 = true := by
  rw [slots]
  refine next_exp block121 ?_
  refine next_exp block122 ?_
  refine next_exp block123 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block124 : slots 19 43 2 [(41,1,false)] 42865362729 80116876224 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block125 : slots 19 43 2 [(41,1,false)] 1586018420973 2964381361920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block126 : slots 19 43 2 [(41,1,false)] 58682681576001 109682167332672 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block119 : slots 19 43 2 [(37,1,false),(41,1,false)] 31311441 56941632 = true := by
  rw [slots]
  refine next_exp block120 ?_
  refine next_exp block124 ?_
  refine next_exp block125 ?_
  refine next_exp block126 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block127 : slots 19 43 2 [(37,1,false),(41,1,false)] 720163143 1312030104 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block128 : slots 19 43 2 [(37,1,false),(41,1,false)] 16563752289 30179064960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block129 : slots 19 43 2 [(37,1,false),(41,1,false)] 380966302647 694120866648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block130 : slots 19 43 2 [(37,1,false),(41,1,false)] 8762224960881 15964782305472 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block131 : slots 19 43 2 [(37,1,false),(41,1,false)] 201531174100263 367189995398424 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block118 : slots 19 43 2 [(23,1,false),(37,1,false),(41,1,false)] 1361367 2372568 = true := by
  rw [slots]
  refine next_exp block119 ?_
  refine next_exp block127 ?_
  refine next_exp block128 ?_
  refine next_exp block129 ?_
  refine next_exp block130 ?_
  refine next_exp block131 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block133 : slots 19 43 2 [(37,1,false),(41,1,false)] 219180087 398594328 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block134 : slots 19 43 2 [(37,1,false),(41,1,false)] 5041142001 9184277641 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block135 : slots 19 43 2 [(37,1,false),(41,1,false)] 115946266023 211254993840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block136 : slots 19 43 2 [(37,1,false),(41,1,false)] 2666764118529 4858881466417 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block137 : slots 19 43 2 [(37,1,false),(41,1,false)] 61335574726167 111754290335688 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block132 : slots 19 43 2 [(23,1,false),(37,1,false),(41,1,false)] 9529569 16608097 = true := by
  rw [slots]
  refine next_exp block133 ?_
  refine next_exp block134 ?_
  refine next_exp block135 ?_
  refine next_exp block136 ?_
  refine next_exp block137 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block138 : slots 19 43 2 [(23,1,false),(37,1,false),(41,1,false)] 66706983 116256800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block139 : slots 19 43 2 [(23,1,false),(37,1,false),(41,1,false)] 466948881 813797721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block140 : slots 19 43 2 [(23,1,false),(37,1,false),(41,1,false)] 3268642167 5696584168 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block141 : slots 19 43 2 [(23,1,false),(37,1,false),(41,1,false)] 22880495169 39876089297 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block142 : slots 19 43 2 [(23,1,false),(37,1,false),(41,1,false)] 160163466183 279132625200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block143 : slots 19 43 2 [(23,1,false),(37,1,false),(41,1,false)] 1121144263281 1953928376521 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block144 : slots 19 43 2 [(23,1,false),(37,1,false),(41,1,false)] 7848009842967 13677498635768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block145 : slots 19 43 2 [(23,1,false),(37,1,false),(41,1,false)] 54936068900769 95742490450497 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 43 2 [(7,1,false),(23,1,false),(37,1,false),(41,1,false)] 81 121 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block17 ?_
  refine next_exp block63 ?_
  refine next_exp block95 ?_
  refine next_exp block118 ?_
  refine next_exp block132 ?_
  refine next_exp block138 ?_
  refine next_exp block139 ?_
  refine next_exp block140 ?_
  refine next_exp block141 ?_
  refine next_exp block142 ?_
  refine next_exp block143 ?_
  refine next_exp block144 ?_
  refine next_exp block145 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all626 : slots 19 43 2 [(3,4,true),(7,1,false),(23,1,false),(37,1,false),(41,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,4,true),(7,1,false),(23,1,false),(37,1,false),(41,1,false)] 43 4 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 43 ys := hy
  let X := 1 * (3:ℕ)^4 * (7:ℕ)^t1 * (23:ℕ)^t2 * (37:ℕ)^t3 * (41:ℕ)^t4
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b5 : X*(43^4) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b5
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (41:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (37:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (23:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=4) (e:=4) (by decide) all626 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=23) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=37) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=41) (r:=1) (by decide) tab4 le4 (by simp) b5
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 4
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 23 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 37 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 41 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=37) t3 hp4 (by decide) (by decide))) su4 t4
  have cop (x : ℕ) (hx : x.Prime) (kx : 43 ≤ x) : Nat.Coprime X x := by
    exact ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=23) t2 hx (by decide) (by omega))).mul_left (cp (p:=37) t3 hx (by decide) (by omega))).mul_left (cp (p:=41) t4 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 19783197) res7 (by decide : 0 < (19783197:ℕ)) (by decide +kernel) (t1-1)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 23) dm1 res23 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 37) dm2 res37 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 41) dm3 res41 po3 (by decide +kernel) (t4-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 7 1 t1 le1,factor 23 1 t2 le2,factor 37 1 t3 le3,factor 41 1 t4 le4]
    convert den4 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=2) (by decide : 20 ≤ 43) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su5 full tab5 hn hw hd

end Part2

end FillExcess

open FillExcess

set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  change (Close [(3,4,true),(7,1,false),(23,1,false),(31,1,false)] 33 5 ∧
    Close [(3,4,true),(7,1,false),(23,1,false)] 39 6 ∧
    Close [(3,4,true),(7,1,false),(23,1,false),(37,1,false)] 43 5 ∧
    Close [(3,4,true),(7,1,false),(23,1,false),(29,1,false),(31,1,false)] 33 4 ∧
    Close [(3,4,true),(7,1,false),(23,1,false),(29,1,false)] 39 5 ∧
    Close [(3,4,true),(7,1,false),(23,1,false),(29,1,false),(37,1,false),(43,1,false)] 45 3 ∧
    Close [(3,4,true),(7,1,false),(23,1,false),(29,1,false),(37,1,false)] 49 4) → Close [(3,4,true),(7,1,false),(23,1,false)] 25 6
  rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩
  exact (noPrime (K:=25) (L:=29) (by decide +kernel) (firstCut (p:=29) (r:=5) (D:=[(3,4,true),(7,1,false),(23,1,false)]) (by decide) (firstCut (p:=31) (r:=4) (D:=[(3,4,true),(7,1,false),(23,1,false),(29,1,false)]) (by decide) h3 (noPrime (K:=33) (L:=37) (by decide +kernel) (firstCut (p:=37) (r:=4) (D:=[(3,4,true),(7,1,false),(23,1,false),(29,1,false)]) (by decide) (noPrime (K:=39) (L:=41) (by decide +kernel) (firstCut (p:=41) (r:=3) (D:=[(3,4,true),(7,1,false),(23,1,false),(29,1,false),(37,1,false)]) (by decide) Part0.result (firstCut (p:=43) (r:=3) (D:=[(3,4,true),(7,1,false),(23,1,false),(29,1,false),(37,1,false)]) (by decide) h5 (noPrime (K:=45) (L:=47) (by decide +kernel) (firstCut (p:=47) (r:=3) (D:=[(3,4,true),(7,1,false),(23,1,false),(29,1,false),(37,1,false)]) (by decide) Part1.result h6))))) h4))) (firstCut (p:=31) (r:=5) (D:=[(3,4,true),(7,1,false),(23,1,false)]) (by decide) h0 (noPrime (K:=33) (L:=37) (by decide +kernel) (firstCut (p:=37) (r:=5) (D:=[(3,4,true),(7,1,false),(23,1,false)]) (by decide) (noPrime (K:=39) (L:=41) (by decide +kernel) (firstCut (p:=41) (r:=4) (D:=[(3,4,true),(7,1,false),(23,1,false),(37,1,false)]) (by decide) Part2.result h2)) h1)))))
