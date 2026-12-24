import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R3_H2_R1_H3_R1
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

def small : List ℕ := [1, 3, 5, 9, 15, 25, 27]
def middle : List ℕ := [37, 41, 45, 75, 81, 111, 123, 135, 185, 205, 225, 243, 333, 369, 405, 555, 615, 675, 925, 999, 1025, 1107, 1215, 1517, 1665, 1845, 2025, 2775, 2997, 3075, 3321, 4551, 4995, 5535, 6075, 7585, 8325, 8991, 9225, 9963, 13653, 14985, 16605, 22755, 24975, 27675, 37925, 40959, 44955, 49815, 68265, 74925, 83025, 113775, 122877, 204795, 224775, 249075, 341325, 368631, 614385, 1023975, 1843155, 3071925]

set_option maxHeartbeats 1600000 in
lemma start : Dense 23 9215775 :=
  checked small middle 23 (9215775/2) 40 9215775 (by decide +kernel) (by decide +kernel)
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


lemma res5 : Rep 9215775 5 12 :=
  rep_checked 9215775 5 12 [1, 3, 9] (fun i => ([0, 1, 12, 3, 4] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res37 : Rep 9215775 37 59 :=
  rep_checked 9215775 37 59 [1, 3, 5, 9, 15, 25, 27] (fun i => ([0, 1, 39, 3, 4, 5, 6, 44, 8, 9, 10, 48, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 59, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res41 : Rep 9215775 41 63 :=
  rep_checked 9215775 41 63 [1, 3, 5, 9, 15, 25, 27, 37] (fun i => ([0, 1, 43, 3, 4, 5, 6, 48, 8, 9, 10, 52, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 63, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma row5 : screen (nextPrime 23 0 9215775 18009264) 43 66 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row6 : screen (nextPrime 23 0 9215775 18009264) 109 22 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 23 43 1 [] 9215775 18009264 = true := by
  rw [slots]
  exact many_cert (L:=130) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=66) (n:=22) row5 row6)

set_option maxHeartbeats 6400000 in
lemma block7 : slots 23 43 1 [] 377846775 738808616 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 23 43 1 [] 15491717775 30291582048 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 23 43 1 [] 635160428775 1241955292760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 23 43 1 [] 26041577579775 50920167431952 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 23 43 1 [] 1067704680770775 2087726865138824 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 23 43 1 [(41,1,false)] 224775 428792 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block7 ?_
  refine next_exp block8 ?_
  refine next_exp block9 ?_
  refine next_exp block10 ?_
  refine next_exp block11 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block13 : slots 23 43 1 [] 340983675 666816696 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 23 43 1 [] 13980330675 27355361124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 23 43 1 [] 573193557675 1121585682672 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 23 43 1 [] 23500935864675 45985028866140 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 23 43 1 [] 963538370451675 1885386199388328 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 23 43 1 [(41,1,false)] 8316675 15876588 = true := by
  rw [slots]
  refine next_exp block13 ?_
  refine next_exp block14 ?_
  refine next_exp block15 ?_
  refine next_exp block16 ?_
  refine next_exp block17 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block18 : slots 23 43 1 [(41,1,false)] 307716975 587445040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block19 : slots 23 43 1 [(41,1,false)] 11385528075 21735477764 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 23 43 1 [(41,1,false)] 421264538775 804212688552 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block21 : slots 23 43 1 [(41,1,false)] 15586787934675 29755869487708 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 23 43 1 [(41,1,false)] 576711153582975 1100967171056480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 23 43 1 [(37,1,false),(41,1,false)] 6075 11284 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block12 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row26 : screen (nextPrime 23 0 46078875 90627264) 43 30 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row27 : screen (nextPrime 23 0 46078875 90627264) 73 108 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 23 43 1 [] 46078875 90627264 = true := by
  rw [slots]
  exact many_cert (L:=180) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30) (n:=108) row26 row27)

set_option maxHeartbeats 6400000 in
lemma block28 : slots 23 43 1 [] 1889233875 3717875616 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 23 43 1 [] 77458588875 152435058048 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 23 43 1 [] 3175802143875 6249839537760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 23 43 1 [] 130207887898875 256243423205952 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 23 43 1 [] 5338523403853875 10505980353601824 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 23 43 1 [(41,1,false)] 1123875 2157792 = true := by
  rw [slots]
  refine next_exp block25 ?_
  refine next_exp block28 ?_
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block34 : slots 23 43 1 [] 1704918375 3355593696 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 23 43 1 [] 69901653375 137659236624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block36 : slots 23 43 1 [] 2865967788375 5644108596672 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block37 : slots 23 43 1 [] 117504679323375 231408532358640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 23 43 1 [] 4817691852258375 9487749906599328 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 23 43 1 [(41,1,false)] 41583375 79895088 = true := by
  rw [slots]
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block39 : slots 23 43 1 [(41,1,false)] 1538584875 2956175040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 23 43 1 [(41,1,false)] 56927640375 109378533264 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 23 43 1 [(41,1,false)] 2106322693875 4047005787552 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 23 43 1 [(41,1,false)] 77933939673375 149739214196208 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 23 43 1 [(41,1,false)] 2883555767914875 5540350925316480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 23 43 1 [(37,1,false),(41,1,false)] 30375 56784 = true := by
  rw [slots]
  refine next_exp block24 ?_
  refine next_exp block33 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  refine next_exp block41 ?_
  refine next_exp block42 ?_
  refine next_exp block43 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row47 : screen (nextPrime 23 0 230394375 453717264) 43 70 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row48 : screen (nextPrime 23 0 230394375 453717264) 113 83 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block46 : slots 23 43 1 [] 230394375 453717264 = true := by
  rw [slots]
  exact many_cert (L:=195) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=70) (n:=83) row47 row48)

set_option maxHeartbeats 6400000 in
lemma row50 : screen (nextPrime 23 0 9446169375 18613210616) 43 30 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row51 : screen (nextPrime 23 0 9446169375 18613210616) 73 131 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 23 43 1 [] 9446169375 18613210616 = true := by
  rw [slots]
  exact many_cert (L:=203) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30) (n:=131) row50 row51)

set_option maxHeartbeats 6400000 in
lemma block52 : slots 23 43 1 [] 387292944375 763152438048 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block53 : slots 23 43 1 [] 15879010719375 31289260762760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block54 : slots 23 43 1 [] 651039439494375 1282859702075952 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block45 : slots 23 43 1 [(41,1,false)] 5619375 10802792 = true := by
  rw [slots]
  refine next_exp block46 ?_
  refine next_exp block49 ?_
  refine next_exp block52 ?_
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block56 : slots 23 43 1 [] 8524591875 16799478696 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block57 : slots 23 43 1 [] 349508266875 689178614124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block58 : slots 23 43 1 [] 14329838941875 28256723166672 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block59 : slots 23 43 1 [] 587523396616875 1158526049821140 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block55 : slots 23 43 1 [(41,1,false)] 207916875 399987588 = true := by
  rw [slots]
  refine next_exp block56 ?_
  refine next_exp block57 ?_
  refine next_exp block58 ?_
  refine next_exp block59 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block60 : slots 23 43 1 [(41,1,false)] 7692924375 14799825040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block61 : slots 23 43 1 [(41,1,false)] 284638201875 547593810764 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block62 : slots 23 43 1 [(41,1,false)] 10531613469375 20260971282552 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block63 : slots 23 43 1 [(41,1,false)] 389669698366875 749655937738708 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 23 43 1 [(37,1,false),(41,1,false)] 151875 284284 = true := by
  rw [slots]
  refine next_exp block45 ?_
  refine next_exp block55 ?_
  refine next_exp block60 ?_
  refine next_exp block61 ?_
  refine next_exp block62 ?_
  refine next_exp block63 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row67 : screen (nextPrime 23 0 1151971875 2269167264) 43 54 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row68 : screen (nextPrime 23 0 1151971875 2269167264) 97 102 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block66 : slots 23 43 1 [] 1151971875 2269167264 = true := by
  rw [slots]
  exact many_cert (L:=198) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=54) (n:=102) row67 row68)

set_option maxHeartbeats 6400000 in
lemma block69 : slots 23 43 1 [] 47230846875 93089885616 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block70 : slots 23 43 1 [] 1936464721875 3816739338048 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block71 : slots 23 43 1 [] 79395053596875 156486366887760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block72 : slots 23 43 1 [] 3255197197471875 6415941096425952 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block65 : slots 23 43 1 [(41,1,false)] 28096875 54027792 = true := by
  rw [slots]
  refine next_exp block66 ?_
  refine next_exp block69 ?_
  refine next_exp block70 ?_
  refine next_exp block71 ?_
  refine next_exp block72 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block74 : slots 23 43 1 [] 42622959375 84018903696 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block75 : slots 23 43 1 [] 1747541334375 3446775501624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block76 : slots 23 43 1 [] 71649194709375 141319796016672 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block77 : slots 23 43 1 [] 2937616983084375 5794113637133640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block73 : slots 23 43 1 [(41,1,false)] 1039584375 2000450088 = true := by
  rw [slots]
  refine next_exp block74 ?_
  refine next_exp block75 ?_
  refine next_exp block76 ?_
  refine next_exp block77 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block78 : slots 23 43 1 [(41,1,false)] 38464621875 74018075040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block79 : slots 23 43 1 [(41,1,false)] 1423191009375 2738670198264 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block80 : slots 23 43 1 [(41,1,false)] 52658067346875 101330798757552 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block81 : slots 23 43 1 [(41,1,false)] 1948348491834375 3749239555451208 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block64 : slots 23 43 1 [(37,1,false),(41,1,false)] 759375 1421784 = true := by
  rw [slots]
  refine next_exp block65 ?_
  refine next_exp block73 ?_
  refine next_exp block78 ?_
  refine next_exp block79 ?_
  refine next_exp block80 ?_
  refine next_exp block81 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row85 : screen (nextPrime 23 0 5759859375 11346417264) 43 114 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row86 : screen (nextPrime 23 0 5759859375 11346417264) 157 43 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block84 : slots 23 43 1 [] 5759859375 11346417264 = true := by
  rw [slots]
  exact many_cert (L:=199) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=114) (n:=43) row85 row86)

set_option maxHeartbeats 6400000 in
lemma block87 : slots 23 43 1 [] 236154234375 465473260616 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block88 : slots 23 43 1 [] 9682323609375 19084673838048 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block89 : slots 23 43 1 [] 396975267984375 782471897512760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block83 : slots 23 43 1 [(41,1,false)] 140484375 270152792 = true := by
  rw [slots]
  refine next_exp block84 ?_
  refine next_exp block87 ?_
  refine next_exp block88 ?_
  refine next_exp block89 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block90 : slots 23 43 1 [(41,1,false)] 5197921875 10002762588 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block91 : slots 23 43 1 [(41,1,false)] 192323109375 370109325040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block92 : slots 23 43 1 [(41,1,false)] 7115955046875 13694052135764 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block93 : slots 23 43 1 [(41,1,false)] 263290336734375 506679936132552 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block94 : slots 23 43 1 [(41,1,false)] 9741742459171875 18747157644013708 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block82 : slots 23 43 1 [(37,1,false),(41,1,false)] 3796875 7109284 = true := by
  rw [slots]
  refine next_exp block83 ?_
  refine next_exp block90 ?_
  refine next_exp block91 ?_
  refine next_exp block92 ?_
  refine next_exp block93 ?_
  refine next_exp block94 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block97 : slots 23 43 1 [] 28799296875 56732667264 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block98 : slots 23 43 1 [] 1180771171875 2327390135616 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block99 : slots 23 43 1 [] 48411618046875 95424346338048 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block100 : slots 23 43 1 [] 1984876339921875 3912399550637760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block96 : slots 23 43 1 [(41,1,false)] 702421875 1350777792 = true := by
  rw [slots]
  refine next_exp block97 ?_
  refine next_exp block98 ?_
  refine next_exp block99 ?_
  refine next_exp block100 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block101 : slots 23 43 1 [(41,1,false)] 25989609375 50014325088 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block102 : slots 23 43 1 [(41,1,false)] 961615546875 1850565575040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block103 : slots 23 43 1 [(41,1,false)] 35579775234375 68470961823264 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block104 : slots 23 43 1 [(41,1,false)] 1316451683671875 2533425623007552 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block95 : slots 23 43 1 [(37,1,false),(41,1,false)] 18984375 35546784 = true := by
  rw [slots]
  refine next_exp block96 ?_
  refine next_exp block101 ?_
  refine next_exp block102 ?_
  refine next_exp block103 ?_
  refine next_exp block104 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block106 : slots 23 43 1 [(41,1,false)] 3512109375 6753902792 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block107 : slots 23 43 1 [(41,1,false)] 129948046875 250072137588 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block108 : slots 23 43 1 [(41,1,false)] 4808077734375 9252846825040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block109 : slots 23 43 1 [(41,1,false)] 177898876171875 342355510260764 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block110 : slots 23 43 1 [(41,1,false)] 6582258418359375 12667154057382552 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block105 : slots 23 43 1 [(37,1,false),(41,1,false)] 94921875 177734284 = true := by
  rw [slots]
  refine next_exp block106 ?_
  refine next_exp block107 ?_
  refine next_exp block108 ?_
  refine next_exp block109 ?_
  refine next_exp block110 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block111 : slots 23 43 1 [(37,1,false),(41,1,false)] 474609375 888671784 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block112 : slots 23 43 1 [(37,1,false),(41,1,false)] 2373046875 4443359284 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block113 : slots 23 43 1 [(37,1,false),(41,1,false)] 11865234375 22216796784 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block114 : slots 23 43 1 [(37,1,false),(41,1,false)] 59326171875 111083984284 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block115 : slots 23 43 1 [(37,1,false),(41,1,false)] 296630859375 555419921784 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block116 : slots 23 43 1 [(37,1,false),(41,1,false)] 1483154296875 2777099609284 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block117 : slots 23 43 1 [(37,1,false),(41,1,false)] 7415771484375 13885498046784 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block118 : slots 23 43 1 [(37,1,false),(41,1,false)] 37078857421875 69427490234284 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block119 : slots 23 43 1 [(37,1,false),(41,1,false)] 185394287109375 347137451171784 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block120 : slots 23 43 1 [(37,1,false),(41,1,false)] 926971435546875 1735687255859284 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block121 : slots 23 43 1 [(37,1,false),(41,1,false)] 4634857177734375 8678436279296784 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 23 43 1 [(5,2,false),(37,1,false),(41,1,false)] 243 364 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block23 ?_
  refine next_exp block44 ?_
  refine next_exp block64 ?_
  refine next_exp block82 ?_
  refine next_exp block95 ?_
  refine next_exp block105 ?_
  refine next_exp block111 ?_
  refine next_exp block112 ?_
  refine next_exp block113 ?_
  refine next_exp block114 ?_
  refine next_exp block115 ?_
  refine next_exp block116 ?_
  refine next_exp block117 ?_
  refine next_exp block118 ?_
  refine next_exp block119 ?_
  refine next_exp block120 ?_
  refine next_exp block121 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all123 : slots 23 43 1 [(3,5,true),(5,2,false),(37,1,false),(41,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,5,true),(5,2,false),(37,1,false),(41,1,false)] 43 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 43 ys := hy
  let X := 1 * (3:ℕ)^5 * (5:ℕ)^t1 * (37:ℕ)^t2 * (41:ℕ)^t3
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b4 : X*(43^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b4
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (41:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (37:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=5) (e:=5) (by decide) all123 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=37) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=41) (r:=1) (by decide) tab3 le3 (by simp) b4
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 5
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 5 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 37 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 5 hp2 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 41 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 5 hp3 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=37) t2 hp3 (by decide) (by decide))) su3 t3
  have cop (x : ℕ) (hx : x.Prime) (kx : 43 ≤ x) : Nat.Coprime X x := by
    exact (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 5 hx (by decide) (by omega))).mul_left (cp (p:=5) t1 hx (by decide) (by omega))).mul_left (cp (p:=37) t2 hx (by decide) (by omega))).mul_left (cp (p:=41) t3 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 5) (dvd_refl 9215775) res5 (by decide : 0 < (9215775:ℕ)) (by decide +kernel) (t1-2)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 37) dm1 res37 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 41) dm2 res41 po2 (by decide +kernel) (t3-1)
  have full : Dense 23 X := by
    unfold X
    rw [factor 5 2 t1 le1,factor 37 1 t2 le2,factor 41 1 t3 le3]
    convert den3 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 43) (by decide : 0 < 23) (by unfold X; positivity)
    tail sep hl su4 full tab4 hn hw hd

end Part0

namespace Part1

def small : List ℕ := [1, 3, 5, 9, 15, 25, 27]
def middle : List ℕ := [37, 45, 75, 81, 111, 135, 185, 225, 243, 333, 405, 555, 675, 925, 999, 1215, 1665, 2025, 2775, 2997, 4995, 6075, 8325, 8991, 14985, 24975, 44955, 74925]

set_option maxHeartbeats 1600000 in
lemma start : Dense 23 224775 :=
  checked small middle 23 (224775/2) 40 224775 (by decide +kernel) (by decide +kernel)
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


lemma res5 : Rep 224775 5 12 :=
  rep_checked 224775 5 12 [1, 3, 9] (fun i => ([0, 1, 12, 3, 4] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res37 : Rep 224775 37 59 :=
  rep_checked 224775 37 59 [1, 3, 5, 9, 15, 25, 27] (fun i => ([0, 1, 39, 3, 4, 5, 6, 44, 8, 9, 10, 48, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 59, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma row4 : screen (nextPrime 23 1 224775 428792) 45 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row5 : screen (nextPrime 23 1 224775 428792) 53 14 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row6 : screen (nextPrime 23 1 224775 428792) 67 20 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 23 45 2 [] 224775 428792 = true := by
  rw [slots]
  exact many_cert (L:=86) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=8) (n:=34) row4 (window_cat (m:=14) (n:=20) row5 row6))

set_option maxHeartbeats 6400000 in
lemma row8 : screen (nextPrime 23 1 8316675 15876588) 45 14 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row9 : screen (nextPrime 23 1 8316675 15876588) 59 29 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 23 45 2 [] 8316675 15876588 = true := by
  rw [slots]
  exact many_cert (L:=87) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=14) (n:=29) row8 row9)

set_option maxHeartbeats 6400000 in
lemma block10 : slots 23 45 2 [] 307716975 587445040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 23 45 2 [] 11385528075 21735477764 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 23 45 2 [] 421264538775 804212688552 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 23 45 2 [] 15586787934675 29755869487708 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 23 45 2 [(37,1,false)] 6075 11284 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block7 ?_
  refine next_exp block10 ?_
  refine next_exp block11 ?_
  refine next_exp block12 ?_
  refine next_exp block13 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row16 : screen (nextPrime 23 1 1123875 2157792) 45 2 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row17 : scan 23 1 49 52822125 103574016 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row18 : scan 23 1 49 2482639875 4870136544 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row19 : scan 23 1 49 116684074125 228898575360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row20 : scan 23 1 49 5484151483875 10758235199712 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row21 : scan 23 1 49 257755119742125 505637056544256 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row22 : nextPrime 23 1 1123875 2157792 47 = true := by
  unfold nextPrime
  refine next_exp row17 ?_
  refine next_exp row18 ?_
  refine next_exp row19 ?_
  refine next_exp row20 ?_
  refine next_exp row21 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row23 : screen (nextPrime 23 1 1123875 2157792) 47 1 = true := by
  exact window_one row22

set_option maxHeartbeats 6400000 in
lemma row24 : screen (nextPrime 23 1 1123875 2157792) 48 11 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row25 : screen (nextPrime 23 1 1123875 2157792) 59 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row26 : screen (nextPrime 23 1 1123875 2157792) 67 33 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 23 45 2 [] 1123875 2157792 = true := by
  rw [slots]
  exact many_cert (L:=99) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=3) (n:=52) (window_cat (m:=2) (n:=1) row16 row23) (window_cat (m:=11) (n:=41) row24 (window_cat (m:=8) (n:=33) row25 row26)))

set_option maxHeartbeats 6400000 in
lemma row28 : screen (nextPrime 23 1 41583375 79895088) 45 2 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row29 : screen (nextPrime 23 0 1954418625 3834964224) 49 60 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row30 : screen (nextPrime 23 0 1954418625 3834964224) 109 50 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row31 : scan 23 1 49 1954418625 3834964224 = true := by
  exact many_cert (L:=158) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=60) (n:=50) row29 row30)

set_option maxHeartbeats 6400000 in
lemma row32 : scan 23 1 49 91857675375 180323213616 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row33 : scan 23 1 49 4317310742625 8475270935040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row34 : scan 23 1 49 202913604903375 398337813841968 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row35 : nextPrime 23 1 41583375 79895088 47 = true := by
  unfold nextPrime
  refine next_exp row31 ?_
  refine next_exp row32 ?_
  refine next_exp row33 ?_
  refine next_exp row34 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row36 : screen (nextPrime 23 1 41583375 79895088) 47 1 = true := by
  exact window_one row35

set_option maxHeartbeats 6400000 in
lemma row37 : screen (nextPrime 23 1 41583375 79895088) 48 11 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row38 : screen (nextPrime 23 1 41583375 79895088) 59 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row39 : screen (nextPrime 23 1 41583375 79895088) 71 31 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 23 45 2 [] 41583375 79895088 = true := by
  rw [slots]
  exact many_cert (L:=101) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=3) (n:=54) (window_cat (m:=2) (n:=1) row28 row36) (window_cat (m:=11) (n:=43) row37 (window_cat (m:=12) (n:=31) row38 row39)))

set_option maxHeartbeats 6400000 in
lemma row41 : screen (nextPrime 23 1 1538584875 2956175040) 45 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row42 : screen (nextPrime 23 1 1538584875 2956175040) 53 14 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row43 : screen (nextPrime 23 1 1538584875 2956175040) 67 35 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 23 45 2 [] 1538584875 2956175040 = true := by
  rw [slots]
  exact many_cert (L:=101) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=8) (n:=49) row41 (window_cat (m:=14) (n:=35) row42 row43))

set_option maxHeartbeats 6400000 in
lemma row45 : screen (nextPrime 23 1 56927640375 109378533264) 45 28 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row46 : screen (nextPrime 23 1 56927640375 109378533264) 73 29 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 23 45 2 [] 56927640375 109378533264 = true := by
  rw [slots]
  exact many_cert (L:=101) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=28) (n:=29) row45 row46)

set_option maxHeartbeats 6400000 in
lemma block47 : slots 23 45 2 [] 2106322693875 4047005787552 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block48 : slots 23 45 2 [] 77933939673375 149739214196208 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 23 45 2 [(37,1,false)] 30375 56784 = true := by
  rw [slots]
  refine next_exp block15 ?_
  refine next_exp block27 ?_
  refine next_exp block40 ?_
  refine next_exp block44 ?_
  refine next_exp block47 ?_
  refine next_exp block48 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row51 : screen (nextPrime 23 1 5619375 10802792) 45 2 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row52 : scan 23 1 49 264110625 518534016 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row53 : scan 23 1 49 12413199375 24381901544 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row54 : scan 23 1 49 583420370625 1145960175360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row55 : scan 23 1 49 27420757419375 53860139044712 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row56 : scan 23 1 49 1288775598710625 2531426545904256 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row57 : nextPrime 23 1 5619375 10802792 47 = true := by
  unfold nextPrime
  refine next_exp row52 ?_
  refine next_exp row53 ?_
  refine next_exp row54 ?_
  refine next_exp row55 ?_
  refine next_exp row56 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row58 : screen (nextPrime 23 1 5619375 10802792) 47 1 = true := by
  exact window_one row57

set_option maxHeartbeats 6400000 in
lemma row59 : screen (nextPrime 23 1 5619375 10802792) 48 5 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row60 : scan 23 1 55 297826875 583350768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row61 : scan 23 1 55 15784824375 30928393496 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row62 : scan 23 1 55 836595691875 1639215658080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row63 : scan 23 1 55 44339571669375 86878440681032 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row64 : scan 23 1 55 2349997298476875 4604557366897488 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row65 : nextPrime 23 1 5619375 10802792 53 = true := by
  unfold nextPrime
  refine next_exp row60 ?_
  refine next_exp row61 ?_
  refine next_exp row62 ?_
  refine next_exp row63 ?_
  refine next_exp row64 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row66 : screen (nextPrime 23 1 5619375 10802792) 53 1 = true := by
  exact window_one row65

set_option maxHeartbeats 6400000 in
lemma row67 : screen (nextPrime 23 1 5619375 10802792) 54 7 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row68 : screen (nextPrime 23 1 5619375 10802792) 61 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row69 : screen (nextPrime 23 1 5619375 10802792) 73 31 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block50 : slots 23 45 2 [] 5619375 10802792 = true := by
  rw [slots]
  exact many_cert (L:=103) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=8) (n:=51) (window_cat (m:=2) (n:=6) row51 (window_cat (m:=1) (n:=5) row58 row59)) (window_cat (m:=8) (n:=43) (window_cat (m:=1) (n:=7) row66 row67) (window_cat (m:=12) (n:=31) row68 row69)))

set_option maxHeartbeats 6400000 in
lemma row71 : screen (nextPrime 23 1 207916875 399987588) 45 2 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row72 : scan 23 1 49 9772093125 19199404224 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row73 : scan 23 1 49 459288376875 902771986116 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row74 : scan 23 1 49 21586553713125 42430683335040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row75 : scan 23 1 49 1014568024516875 1994242516734468 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row76 : nextPrime 23 1 207916875 399987588 47 = true := by
  unfold nextPrime
  refine next_exp row72 ?_
  refine next_exp row73 ?_
  refine next_exp row74 ?_
  refine next_exp row75 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row77 : screen (nextPrime 23 1 207916875 399987588) 47 1 = true := by
  exact window_one row76

set_option maxHeartbeats 6400000 in
lemma row78 : screen (nextPrime 23 1 207916875 399987588) 48 11 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row79 : screen (nextPrime 23 1 207916875 399987588) 59 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row80 : screen (nextPrime 23 1 207916875 399987588) 71 34 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block70 : slots 23 45 2 [] 207916875 399987588 = true := by
  rw [slots]
  exact many_cert (L:=104) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=3) (n:=57) (window_cat (m:=2) (n:=1) row71 row77) (window_cat (m:=11) (n:=46) row78 (window_cat (m:=12) (n:=34) row79 row80)))

set_option maxHeartbeats 6400000 in
lemma row82 : screen (nextPrime 23 1 7692924375 14799825040) 45 14 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row83 : screen (nextPrime 23 1 7692924375 14799825040) 59 47 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block81 : slots 23 45 2 [] 7692924375 14799825040 = true := by
  rw [slots]
  exact many_cert (L:=105) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=14) (n:=47) row82 row83)

set_option maxHeartbeats 6400000 in
lemma block84 : slots 23 45 2 [] 284638201875 547593810764 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block85 : slots 23 45 2 [] 10531613469375 20260971282552 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 23 45 2 [(37,1,false)] 151875 284284 = true := by
  rw [slots]
  refine next_exp block50 ?_
  refine next_exp block70 ?_
  refine next_exp block81 ?_
  refine next_exp block84 ?_
  refine next_exp block85 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row88 : screen (nextPrime 23 1 28096875 54027792) 45 2 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row89 : scan 23 1 49 1320553125 2593334016 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row90 : scan 23 1 49 62065996875 121940726544 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row91 : scan 23 1 49 2917101853125 5731268175360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row92 : scan 23 1 49 137103787096875 269369658269712 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row93 : scan 23 1 49 6443877993553125 12660373992704256 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row94 : nextPrime 23 1 28096875 54027792 47 = true := by
  unfold nextPrime
  refine next_exp row89 ?_
  refine next_exp row90 ?_
  refine next_exp row91 ?_
  refine next_exp row92 ?_
  refine next_exp row93 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row95 : screen (nextPrime 23 1 28096875 54027792) 47 1 = true := by
  exact window_one row94

set_option maxHeartbeats 6400000 in
lemma row96 : screen (nextPrime 23 1 28096875 54027792) 48 11 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row97 : screen (nextPrime 23 1 28096875 54027792) 59 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row98 : screen (nextPrime 23 1 28096875 54027792) 67 37 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block87 : slots 23 45 2 [] 28096875 54027792 = true := by
  rw [slots]
  exact many_cert (L:=103) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=3) (n:=56) (window_cat (m:=2) (n:=1) row88 row95) (window_cat (m:=11) (n:=45) row96 (window_cat (m:=8) (n:=37) row97 row98)))

set_option maxHeartbeats 6400000 in
lemma row100 : screen (nextPrime 23 1 1039584375 2000450088) 45 2 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row101 : scan 23 1 49 48860465625 96021604224 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row102 : scan 23 1 49 2296441884375 4515015848616 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row103 : scan 23 1 49 107932768565625 212207745335040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row104 : scan 23 1 49 5072840122584375 9973766031196968 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row105 : nextPrime 23 1 1039584375 2000450088 47 = true := by
  unfold nextPrime
  refine next_exp row101 ?_
  refine next_exp row102 ?_
  refine next_exp row103 ?_
  refine next_exp row104 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row106 : screen (nextPrime 23 1 1039584375 2000450088) 47 1 = true := by
  exact window_one row105

set_option maxHeartbeats 6400000 in
lemma row107 : screen (nextPrime 23 1 1039584375 2000450088) 48 13 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row108 : screen (nextPrime 23 1 1039584375 2000450088) 61 45 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block99 : slots 23 45 2 [] 1039584375 2000450088 = true := by
  rw [slots]
  exact many_cert (L:=105) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=3) (n:=58) (window_cat (m:=2) (n:=1) row100 row106) (window_cat (m:=13) (n:=45) row107 row108))

set_option maxHeartbeats 6400000 in
lemma row110 : screen (nextPrime 23 1 38464621875 74018075040) 45 16 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row111 : screen (nextPrime 23 1 38464621875 74018075040) 61 45 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block109 : slots 23 45 2 [] 38464621875 74018075040 = true := by
  rw [slots]
  exact many_cert (L:=105) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=16) (n:=45) row110 row111)

set_option maxHeartbeats 6400000 in
lemma block112 : slots 23 45 2 [] 1423191009375 2738670198264 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block113 : slots 23 45 2 [] 52658067346875 101330798757552 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block86 : slots 23 45 2 [(37,1,false)] 759375 1421784 = true := by
  rw [slots]
  refine next_exp block87 ?_
  refine next_exp block99 ?_
  refine next_exp block109 ?_
  refine next_exp block112 ?_
  refine next_exp block113 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row116 : screen (nextPrime 23 1 140484375 270152792) 45 2 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row117 : scan 23 1 49 6602765625 12967334016 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row118 : scan 23 1 49 310329984375 609734851544 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row119 : scan 23 1 49 14585509265625 28657808175360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row120 : scan 23 1 49 685518935484375 1346917254394712 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row121 : nextPrime 23 1 140484375 270152792 47 = true := by
  unfold nextPrime
  refine next_exp row117 ?_
  refine next_exp row118 ?_
  refine next_exp row119 ?_
  refine next_exp row120 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row122 : screen (nextPrime 23 1 140484375 270152792) 47 1 = true := by
  exact window_one row121

set_option maxHeartbeats 6400000 in
lemma row123 : screen (nextPrime 23 1 140484375 270152792) 48 11 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row124 : screen (nextPrime 23 1 140484375 270152792) 59 14 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row125 : screen (nextPrime 23 1 140484375 270152792) 73 31 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block115 : slots 23 45 2 [] 140484375 270152792 = true := by
  rw [slots]
  exact many_cert (L:=103) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=3) (n:=56) (window_cat (m:=2) (n:=1) row116 row122) (window_cat (m:=11) (n:=45) row123 (window_cat (m:=14) (n:=31) row124 row125)))

set_option maxHeartbeats 6400000 in
lemma row127 : screen (nextPrime 23 1 5197921875 10002762588) 45 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row128 : screen (nextPrime 23 1 5197921875 10002762588) 53 20 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row129 : screen (nextPrime 23 1 5197921875 10002762588) 73 33 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block126 : slots 23 45 2 [] 5197921875 10002762588 = true := by
  rw [slots]
  exact many_cert (L:=105) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=8) (n:=53) row127 (window_cat (m:=20) (n:=33) row128 row129))

set_option maxHeartbeats 6400000 in
lemma block130 : slots 23 45 2 [] 192323109375 370109325040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block131 : slots 23 45 2 [] 7115955046875 13694052135764 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block114 : slots 23 45 2 [(37,1,false)] 3796875 7109284 = true := by
  rw [slots]
  refine next_exp block115 ?_
  refine next_exp block126 ?_
  refine next_exp block130 ?_
  refine next_exp block131 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row134 : screen (nextPrime 23 1 702421875 1350777792) 45 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row135 : screen (nextPrime 23 1 702421875 1350777792) 53 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row136 : screen (nextPrime 23 1 702421875 1350777792) 61 43 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block133 : slots 23 45 2 [] 702421875 1350777792 = true := by
  rw [slots]
  exact many_cert (L:=103) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=8) (n:=51) row134 (window_cat (m:=8) (n:=43) row135 row136))

set_option maxHeartbeats 6400000 in
lemma row138 : screen (nextPrime 23 1 25989609375 50014325088) 45 14 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row139 : screen (nextPrime 23 1 25989609375 50014325088) 59 47 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block137 : slots 23 45 2 [] 25989609375 50014325088 = true := by
  rw [slots]
  exact many_cert (L:=105) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=14) (n:=47) row138 row139)

set_option maxHeartbeats 6400000 in
lemma block140 : slots 23 45 2 [] 961615546875 1850565575040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block141 : slots 23 45 2 [] 35579775234375 68470961823264 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block132 : slots 23 45 2 [(37,1,false)] 18984375 35546784 = true := by
  rw [slots]
  refine next_exp block133 ?_
  refine next_exp block137 ?_
  refine next_exp block140 ?_
  refine next_exp block141 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row144 : screen (nextPrime 23 1 3512109375 6753902792) 45 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row145 : screen (nextPrime 23 1 3512109375 6753902792) 53 20 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row146 : screen (nextPrime 23 1 3512109375 6753902792) 73 31 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block143 : slots 23 45 2 [] 3512109375 6753902792 = true := by
  rw [slots]
  exact many_cert (L:=103) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=8) (n:=51) row144 (window_cat (m:=20) (n:=31) row145 row146))

set_option maxHeartbeats 6400000 in
lemma block147 : slots 23 45 2 [] 129948046875 250072137588 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block148 : slots 23 45 2 [] 4808077734375 9252846825040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block149 : slots 23 45 2 [] 177898876171875 342355510260764 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block142 : slots 23 45 2 [(37,1,false)] 94921875 177734284 = true := by
  rw [slots]
  refine next_exp block143 ?_
  refine next_exp block147 ?_
  refine next_exp block148 ?_
  refine next_exp block149 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row152 : screen (nextPrime 23 1 17560546875 33769527792) 45 16 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row153 : screen (nextPrime 23 1 17560546875 33769527792) 61 43 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block151 : slots 23 45 2 [] 17560546875 33769527792 = true := by
  rw [slots]
  exact many_cert (L:=103) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=16) (n:=43) row152 row153)

set_option maxHeartbeats 6400000 in
lemma block154 : slots 23 45 2 [] 649740234375 1250361200088 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block155 : slots 23 45 2 [] 24040388671875 46264253075040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block150 : slots 23 45 2 [(37,1,false)] 474609375 888671784 = true := by
  rw [slots]
  refine next_exp block151 ?_
  refine next_exp block154 ?_
  refine next_exp block155 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row158 : screen (nextPrime 23 1 87802734375 168847652792) 45 44 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row159 : screen (nextPrime 23 1 87802734375 168847652792) 89 15 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block157 : slots 23 45 2 [] 87802734375 168847652792 = true := by
  rw [slots]
  exact many_cert (L:=103) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=44) (n:=15) row158 row159)

set_option maxHeartbeats 6400000 in
lemma block160 : slots 23 45 2 [] 3248701171875 6251806512588 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block161 : slots 23 45 2 [] 120201943359375 231321284325040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block156 : slots 23 45 2 [(37,1,false)] 2373046875 4443359284 = true := by
  rw [slots]
  refine next_exp block157 ?_
  refine next_exp block160 ?_
  refine next_exp block161 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block162 : slots 23 45 2 [(37,1,false)] 11865234375 22216796784 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block163 : slots 23 45 2 [(37,1,false)] 59326171875 111083984284 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block164 : slots 23 45 2 [(37,1,false)] 296630859375 555419921784 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block165 : slots 23 45 2 [(37,1,false)] 1483154296875 2777099609284 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block166 : slots 23 45 2 [(37,1,false)] 7415771484375 13885498046784 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block167 : slots 23 45 2 [(37,1,false)] 37078857421875 69427490234284 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block168 : slots 23 45 2 [(37,1,false)] 185394287109375 347137451171784 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 23 45 2 [(5,2,false),(37,1,false)] 243 364 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block14 ?_
  refine next_exp block49 ?_
  refine next_exp block86 ?_
  refine next_exp block114 ?_
  refine next_exp block132 ?_
  refine next_exp block142 ?_
  refine next_exp block150 ?_
  refine next_exp block156 ?_
  refine next_exp block162 ?_
  refine next_exp block163 ?_
  refine next_exp block164 ?_
  refine next_exp block165 ?_
  refine next_exp block166 ?_
  refine next_exp block167 ?_
  refine next_exp block168 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all123 : slots 23 45 2 [(3,5,true),(5,2,false),(37,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,5,true),(5,2,false),(37,1,false)] 45 4 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 45 ys := hy
  let X := 1 * (3:ℕ)^5 * (5:ℕ)^t1 * (37:ℕ)^t2
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b3 : X*(45^4) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b3
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (37:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=5) (e:=5) (by decide) all123 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=37) (r:=1) (by decide) tab2 le2 (by simp) b3
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 5
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 5 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 37 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 5 hp2 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp2 (by decide) (by decide))) su2 t2
  have cop (x : ℕ) (hx : x.Prime) (kx : 45 ≤ x) : Nat.Coprime X x := by
    exact ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 5 hx (by decide) (by omega))).mul_left (cp (p:=5) t1 hx (by decide) (by omega))).mul_left (cp (p:=37) t2 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 5) (dvd_refl 224775) res5 (by decide : 0 < (224775:ℕ)) (by decide +kernel) (t1-2)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 37) dm1 res37 po1 (by decide +kernel) (t2-1)
  have full : Dense 23 X := by
    unfold X
    rw [factor 5 2 t1 le1,factor 37 1 t2 le2]
    convert den2 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=2) (by decide : 20 ≤ 45) (by decide : 0 < 23) (by unfold X; positivity)
    tail sep hl su3 full tab3 hn hw hd

end Part1

end FillExcess

open FillExcess

set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R3_H2_R1_H3_R1.H1 := by
  change (Close [(3,5,true),(5,2,false)] 39 5 ∧
    Close [(3,5,true),(5,2,false),(37,1,false),(43,1,false)] 45 3) → Close [(3,5,true),(5,2,false)] 33 5
  rintro ⟨h0,h1⟩
  exact (noPrime (K:=33) (L:=37) (by decide +kernel) (firstCut (p:=37) (r:=4) (D:=[(3,5,true),(5,2,false)]) (by decide) (noPrime (K:=39) (L:=41) (by decide +kernel) (firstCut (p:=41) (r:=3) (D:=[(3,5,true),(5,2,false),(37,1,false)]) (by decide) Part0.result (firstCut (p:=43) (r:=3) (D:=[(3,5,true),(5,2,false),(37,1,false)]) (by decide) h1 Part1.result))) h0))
