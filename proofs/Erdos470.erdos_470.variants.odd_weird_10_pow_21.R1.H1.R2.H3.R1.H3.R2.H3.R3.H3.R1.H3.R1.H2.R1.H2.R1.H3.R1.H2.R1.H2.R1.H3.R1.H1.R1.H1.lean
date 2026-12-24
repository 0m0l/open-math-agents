import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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

def small : List ℕ := [1, 3, 5, 7, 15, 21, 25]
def middle : List ℕ := [35, 43, 59, 75, 105, 129, 175, 177, 215, 295, 301, 413, 525, 645, 885, 903, 1075, 1239, 1475, 1505, 2065, 2537, 3225, 4425, 4515, 6195, 7525, 7611, 10325, 12685, 17759, 22575, 30975, 38055, 53277, 63425, 88795, 190275, 266385, 443975]

set_option maxHeartbeats 1600000 in
lemma start : Dense 18 1331925 :=
  checked small middle 18 (1331925/2) 42 1331925 (by decide +kernel) (by decide +kernel)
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


lemma res5 : Rep 1331925 5 7 :=
  rep_checked 1331925 5 7 [1, 3, 7] (fun i => ([0, 1, 7, 3, 4] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res43 : Rep 1331925 43 60 :=
  rep_checked 1331925 43 60 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 45, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 57, 15, 16, 60, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res59 : Rep 1331925 59 76 :=
  rep_checked 1331925 59 76 [1, 3, 5, 7, 15, 21, 25] (fun i => ([0, 1, 61, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 73, 15, 16, 76, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma row6 : screen (nextPrime 18 0 1331925 2618880) 61 22 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row7 : screen (nextPrime 18 0 1331925 2618880) 83 95 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 18 61 1 [] 1331925 2618880 = true := by
  rw [slots]
  exact many_cert (L:=177) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=22) (n:=95) row6 row7)

set_option maxHeartbeats 6400000 in
lemma row9 : screen (nextPrime 18 0 78583575 154557568) 61 18 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row10 : screen (nextPrime 18 0 78583575 154557568) 79 102 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 18 61 1 [] 78583575 154557568 = true := by
  rw [slots]
  exact many_cert (L:=180) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=18) (n:=102) row9 row10)

set_option maxHeartbeats 6400000 in
lemma block11 : slots 18 61 1 [] 4636430925 9118940160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 18 61 1 [] 273549424575 538017513088 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 18 61 1 [] 16139416049925 31743033315840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 18 61 1 [] 952225546945575 1872838965678208 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 18 61 1 [(59,1,false)] 22575 43648 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block8 ?_
  refine next_exp block11 ?_
  refine next_exp block12 ?_
  refine next_exp block13 ?_
  refine next_exp block14 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row17 : screen (nextPrime 18 0 57272775 112671360) 61 48 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row18 : screen (nextPrime 18 0 57272775 112671360) 109 75 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 18 61 1 [] 57272775 112671360 = true := by
  rw [slots]
  exact many_cert (L:=183) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=48) (n:=75) row17 row18)

set_option maxHeartbeats 6400000 in
lemma block19 : slots 18 61 1 [] 3379093725 6649488096 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 18 61 1 [] 199366529775 392321675520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block21 : slots 18 61 1 [] 11762625256725 23146980733536 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 18 61 1 [] 693994890146775 1365671865156480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 18 61 1 [(59,1,false)] 970725 1877856 = true := by
  rw [slots]
  refine next_exp block16 ?_
  refine next_exp block19 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block24 : slots 18 61 1 [] 2462729325 4844928000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 18 61 1 [] 145301030175 285931500800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block26 : slots 18 61 1 [] 8572760780325 16870039296000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 18 61 1 [] 505792886039175 995332399212800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 18 61 1 [(59,1,false)] 41741175 80748800 = true := by
  rw [slots]
  refine next_exp block24 ?_
  refine next_exp block25 ?_
  refine next_exp block26 ?_
  refine next_exp block27 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block28 : slots 18 61 1 [(59,1,false)] 1794870525 3472199392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 18 61 1 [(59,1,false)] 77179432575 149304574848 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 18 61 1 [(59,1,false)] 3318715600725 6420096719456 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 18 61 1 [(59,1,false)] 142704770831175 276064158937600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 18 61 1 [(43,1,false),(59,1,false)] 525 992 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block15 ?_
  refine next_exp block23 ?_
  refine next_exp block28 ?_
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block2 : slots 18 61 1 [(7,1,true),(43,1,false),(59,1,false)] 75 124 = true := by
  rw [slots]
  exact unchanged block3

set_option maxHeartbeats 6400000 in
lemma row36 : screen (nextPrime 18 0 6659625 13178880) 61 40 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row37 : screen (nextPrime 18 0 6659625 13178880) 101 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row38 : screen (nextPrime 18 0 6659625 13178880) 113 150 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row39 : screen (nextPrime 18 0 6659625 13178880) 263 22 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 18 61 1 [] 6659625 13178880 = true := by
  rw [slots]
  exact many_cert (L:=284) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=52) (n:=172) (window_cat (m:=40) (n:=12) row36 row37) (window_cat (m:=150) (n:=22) row38 row39))

set_option maxHeartbeats 6400000 in
lemma row41 : screen (nextPrime 18 0 392917875 777773568) 61 40 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row42 : screen (nextPrime 18 0 392917875 777773568) 101 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row43 : screen (nextPrime 18 0 392917875 777773568) 113 180 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 18 61 1 [] 392917875 777773568 = true := by
  rw [slots]
  exact many_cert (L:=292) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=40) (n:=192) row41 (window_cat (m:=12) (n:=180) row42 row43))

set_option maxHeartbeats 6400000 in
lemma row45 : screen (nextPrime 18 0 23182154625 45888860160) 61 48 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row46 : screen (nextPrime 18 0 23182154625 45888860160) 109 184 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 18 61 1 [] 23182154625 45888860160 = true := by
  rw [slots]
  exact many_cert (L:=292) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=48) (n:=184) row45 row46)

set_option maxHeartbeats 6400000 in
lemma block47 : slots 18 61 1 [] 1367747122875 2707442969088 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block48 : slots 18 61 1 [] 80697080249625 159739135395840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 18 61 1 [(59,1,false)] 112875 219648 = true := by
  rw [slots]
  refine next_exp block35 ?_
  refine next_exp block40 ?_
  refine next_exp block44 ?_
  refine next_exp block47 ?_
  refine next_exp block48 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row51 : screen (nextPrime 18 0 286363875 566991360) 61 42 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row52 : screen (nextPrime 18 0 286363875 566991360) 103 24 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row53 : screen (nextPrime 18 0 286363875 566991360) 127 173 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block50 : slots 18 61 1 [] 286363875 566991360 = true := by
  rw [slots]
  exact many_cert (L:=299) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=42) (n:=197) row51 (window_cat (m:=24) (n:=173) row52 row53))

set_option maxHeartbeats 6400000 in
lemma row55 : screen (nextPrime 18 0 16895468625 33461940096) 61 70 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row56 : screen (nextPrime 18 0 16895468625 33461940096) 131 178 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block54 : slots 18 61 1 [] 16895468625 33461940096 = true := by
  rw [slots]
  exact many_cert (L:=308) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=70) (n:=178) row55 row56)

set_option maxHeartbeats 6400000 in
lemma block57 : slots 18 61 1 [] 996832648875 1974263915520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block58 : slots 18 61 1 [] 58813126283625 116481580465536 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block59 : slots 18 61 1 [] 3469974450733875 6872413256916480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 18 61 1 [(59,1,false)] 4853625 9449856 = true := by
  rw [slots]
  refine next_exp block50 ?_
  refine next_exp block54 ?_
  refine next_exp block57 ?_
  refine next_exp block58 ?_
  refine next_exp block59 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row62 : screen (nextPrime 18 0 12313646625 24380928000) 61 70 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row63 : screen (nextPrime 18 0 12313646625 24380928000) 131 169 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block61 : slots 18 61 1 [] 12313646625 24380928000 = true := by
  rw [slots]
  exact many_cert (L:=299) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=70) (n:=169) row62 row63)

set_option maxHeartbeats 6400000 in
lemma block64 : slots 18 61 1 [] 726505150875 1438881100800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block65 : slots 18 61 1 [] 42863803901625 84894391296000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block66 : slots 18 61 1 [] 2528964430195875 5008769492812800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block60 : slots 18 61 1 [(59,1,false)] 208705875 406348800 = true := by
  rw [slots]
  refine next_exp block61 ?_
  refine next_exp block64 ?_
  refine next_exp block65 ?_
  refine next_exp block66 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block67 : slots 18 61 1 [(59,1,false)] 8974352625 17473003392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block68 : slots 18 61 1 [(59,1,false)] 385897162875 751339150848 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block69 : slots 18 61 1 [(59,1,false)] 16593578003625 32307583491456 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block70 : slots 18 61 1 [(59,1,false)] 713523854155875 1389226090137600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 18 61 1 [(43,1,false),(59,1,false)] 2625 4992 = true := by
  rw [slots]
  refine next_exp block34 ?_
  refine next_exp block49 ?_
  refine next_exp block60 ?_
  refine next_exp block67 ?_
  refine next_exp block68 ?_
  refine next_exp block69 ?_
  refine next_exp block70 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block32 : slots 18 61 1 [(7,1,true),(43,1,false),(59,1,false)] 375 624 = true := by
  rw [slots]
  exact unchanged block33

set_option maxHeartbeats 6400000 in
lemma row75 : screen (nextPrime 18 0 33298125 65978880) 61 46 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row76 : screen (checkP 18 3562899375 7125719040) 109 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row77 : screen (checkP 18 3562899375 7125719040) 31109 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row78 : screen (checkP 18 3562899375 7125719040) 62109 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row79 : screen (checkP 18 3562899375 7125719040) 93109 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row80 : screen (checkP 18 3562899375 7125719040) 124109 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row81 : screen (checkP 18 3562899375 7125719040) 155109 23684 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row82 : scan 18 0 109 3562899375 7125719040 = true := by
  exact pair_cert (L:=178792) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=93000) (n:=85684) (window_cat (m:=31000) (n:=62000) row76 (window_cat (m:=31000) (n:=31000) row77 row78)) (window_cat (m:=31000) (n:=54684) row79 (window_cat (m:=31000) (n:=23684) row80 row81)))

set_option maxHeartbeats 6400000 in
lemma row83 : scan 18 0 109 381230233125 762517916160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row84 : scan 18 0 109 40791634944375 81589483008000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row85 : scan 18 0 109 4364704939048125 8730074747834880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row86 : nextPrime 18 0 33298125 65978880 107 = true := by
  unfold nextPrime
  refine next_exp row82 ?_
  refine next_exp row83 ?_
  refine next_exp row84 ?_
  refine next_exp row85 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row87 : screen (nextPrime 18 0 33298125 65978880) 107 1 = true := by
  exact window_one row86

set_option maxHeartbeats 6400000 in
lemma row88 : screen (nextPrime 18 0 33298125 65978880) 108 1 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row89 : scan 18 0 111 3629495625 7257676800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row90 : scan 18 0 111 395615023125 791152750080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row91 : scan 18 0 111 43122037520625 86235715737600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row92 : scan 18 0 111 4700302089748125 9399693081377280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row93 : nextPrime 18 0 33298125 65978880 109 = true := by
  unfold nextPrime
  refine next_exp row89 ?_
  refine next_exp row90 ?_
  refine next_exp row91 ?_
  refine next_exp row92 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row94 : screen (nextPrime 18 0 33298125 65978880) 109 1 = true := by
  exact window_one row93

set_option maxHeartbeats 6400000 in
lemma row95 : screen (nextPrime 18 0 33298125 65978880) 110 41 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row96 : screen (nextPrime 18 0 33298125 65978880) 151 173 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block74 : slots 18 61 1 [] 33298125 65978880 = true := by
  rw [slots]
  exact many_cert (L:=323) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=48) (n:=215) (window_cat (m:=46) (n:=2) row75 (window_cat (m:=1) (n:=1) row87 row88)) (window_cat (m:=1) (n:=214) row94 (window_cat (m:=41) (n:=173) row95 row96)))

set_option maxHeartbeats 6400000 in
lemma row98 : screen (nextPrime 18 0 1964589375 3893853568) 61 102 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row99 : screen (nextPrime 18 0 1964589375 3893853568) 163 171 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block97 : slots 18 61 1 [] 1964589375 3893853568 = true := by
  rw [slots]
  exact many_cert (L:=333) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=102) (n:=171) row98 row99)

set_option maxHeartbeats 6400000 in
lemma block100 : slots 18 61 1 [] 115910773125 229738460160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block101 : slots 18 61 1 [] 6838735614375 13554570249088 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block102 : slots 18 61 1 [] 403485401248125 799719645795840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block73 : slots 18 61 1 [(59,1,false)] 564375 1099648 = true := by
  rw [slots]
  refine next_exp block74 ?_
  refine next_exp block97 ?_
  refine next_exp block100 ?_
  refine next_exp block101 ?_
  refine next_exp block102 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row105 : screen (nextPrime 18 0 1431819375 2838591360) 61 162 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row106 : screen (nextPrime 18 0 1431819375 2838591360) 223 120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block104 : slots 18 61 1 [] 1431819375 2838591360 = true := by
  rw [slots]
  exact many_cert (L:=342) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=162) (n:=120) row105 row106)

set_option maxHeartbeats 6400000 in
lemma block107 : slots 18 61 1 [] 84477343125 167524200096 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block108 : slots 18 61 1 [] 4984163244375 9883975115520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block109 : slots 18 61 1 [] 294065631418125 583154579125536 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block103 : slots 18 61 1 [(59,1,false)] 24268125 47309856 = true := by
  rw [slots]
  refine next_exp block104 ?_
  refine next_exp block107 ?_
  refine next_exp block108 ?_
  refine next_exp block109 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block111 : slots 18 61 1 [] 61568233125 122060928000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block112 : slots 18 61 1 [] 3632525754375 7203629100800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block113 : slots 18 61 1 [] 214319019508125 425016151296000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block110 : slots 18 61 1 [(59,1,false)] 1043529375 2034348800 = true := by
  rw [slots]
  refine next_exp block111 ?_
  refine next_exp block112 ?_
  refine next_exp block113 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block114 : slots 18 61 1 [(59,1,false)] 44871763125 87477023392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block115 : slots 18 61 1 [(59,1,false)] 1929485814375 3761512030848 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block116 : slots 18 61 1 [(59,1,false)] 82967890018125 161745017351456 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block117 : slots 18 61 1 [(59,1,false)] 3567619270779375 6955035746137600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block72 : slots 18 61 1 [(43,1,false),(59,1,false)] 13125 24992 = true := by
  rw [slots]
  refine next_exp block73 ?_
  refine next_exp block103 ?_
  refine next_exp block110 ?_
  refine next_exp block114 ?_
  refine next_exp block115 ?_
  refine next_exp block116 ?_
  refine next_exp block117 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block71 : slots 18 61 1 [(7,1,true),(43,1,false),(59,1,false)] 1875 3124 = true := by
  rw [slots]
  exact unchanged block72

set_option maxHeartbeats 6400000 in
lemma row122 : screen (nextPrime 18 0 166490625 329978880) 61 76 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row123 : screen (nextPrime 18 0 166490625 329978880) 137 126 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row124 : screen (nextPrime 18 0 166490625 329978880) 263 70 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block121 : slots 18 61 1 [] 166490625 329978880 = true := by
  rw [slots]
  exact many_cert (L:=332) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=76) (n:=196) row122 (window_cat (m:=126) (n:=70) row123 row124))

set_option maxHeartbeats 6400000 in
lemma row126 : screen (nextPrime 18 0 9822946875 19474253568) 61 222 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row127 : screen (nextPrime 18 0 9822946875 19474253568) 283 61 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block125 : slots 18 61 1 [] 9822946875 19474253568 = true := by
  rw [slots]
  exact many_cert (L:=343) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=222) (n:=61) row126 row127)

set_option maxHeartbeats 6400000 in
lemma block128 : slots 18 61 1 [] 579553865625 1148986460160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block129 : slots 18 61 1 [] 34193678071875 67790206649088 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block130 : slots 18 61 1 [] 2017427006240625 3999622197795840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block120 : slots 18 61 1 [(59,1,false)] 2821875 5499648 = true := by
  rw [slots]
  refine next_exp block121 ?_
  refine next_exp block125 ?_
  refine next_exp block128 ?_
  refine next_exp block129 ?_
  refine next_exp block130 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row133 : screen (nextPrime 18 0 7159096875 14196591360) 61 162 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row134 : screen (nextPrime 18 0 7159096875 14196591360) 223 131 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block132 : slots 18 61 1 [] 7159096875 14196591360 = true := by
  rw [slots]
  exact many_cert (L:=353) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=162) (n:=131) row133 row134)

set_option maxHeartbeats 6400000 in
lemma block135 : slots 18 61 1 [] 422386715625 837835500096 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block136 : slots 18 61 1 [] 24920816221875 49432531115520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block137 : slots 18 61 1 [] 1470328157090625 2916519572425536 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block131 : slots 18 61 1 [(59,1,false)] 121340625 236609856 = true := by
  rw [slots]
  refine next_exp block132 ?_
  refine next_exp block135 ?_
  refine next_exp block136 ?_
  refine next_exp block137 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block138 : slots 18 61 1 [(59,1,false)] 5217646875 10174348800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block139 : slots 18 61 1 [(59,1,false)] 224358815625 437497123392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block140 : slots 18 61 1 [(59,1,false)] 9647429071875 18812376430848 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block141 : slots 18 61 1 [(59,1,false)] 414839450090625 808932186651456 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block119 : slots 18 61 1 [(43,1,false),(59,1,false)] 65625 124992 = true := by
  rw [slots]
  refine next_exp block120 ?_
  refine next_exp block131 ?_
  refine next_exp block138 ?_
  refine next_exp block139 ?_
  refine next_exp block140 ?_
  refine next_exp block141 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block118 : slots 18 61 1 [(7,1,true),(43,1,false),(59,1,false)] 9375 15624 = true := by
  rw [slots]
  exact unchanged block119

set_option maxHeartbeats 6400000 in
lemma row146 : screen (nextPrime 18 0 832453125 1649978880) 61 88 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row147 : screen (nextPrime 18 0 832453125 1649978880) 149 186 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block145 : slots 18 61 1 [] 832453125 1649978880 = true := by
  rw [slots]
  exact many_cert (L:=334) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=88) (n:=186) row146 row147)

set_option maxHeartbeats 6400000 in
lemma block148 : slots 18 61 1 [] 49114734375 97376253568 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block149 : slots 18 61 1 [] 2897769328125 5745226460160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block150 : slots 18 61 1 [] 170968390359375 338968388649088 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block144 : slots 18 61 1 [(59,1,false)] 14109375 27499648 = true := by
  rw [slots]
  refine next_exp block145 ?_
  refine next_exp block148 ?_
  refine next_exp block149 ?_
  refine next_exp block150 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row153 : screen (nextPrime 18 0 35795484375 70986591360) 61 216 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row154 : screen (nextPrime 18 0 35795484375 70986591360) 277 79 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block152 : slots 18 61 1 [] 35795484375 70986591360 = true := by
  rw [slots]
  exact many_cert (L:=355) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=216) (n:=79) row153 row154)

set_option maxHeartbeats 6400000 in
lemma block155 : slots 18 61 1 [] 2111933578125 4189392000096 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block156 : slots 18 61 1 [] 124604081109375 247175311115520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block151 : slots 18 61 1 [(59,1,false)] 606703125 1183109856 = true := by
  rw [slots]
  refine next_exp block152 ?_
  refine next_exp block155 ?_
  refine next_exp block156 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block157 : slots 18 61 1 [(59,1,false)] 26088234375 50874348800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block158 : slots 18 61 1 [(59,1,false)] 1121794078125 2187597623392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block159 : slots 18 61 1 [(59,1,false)] 48237145359375 94066698430848 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block160 : slots 18 61 1 [(59,1,false)] 2074197250453125 4044868033151456 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block143 : slots 18 61 1 [(43,1,false),(59,1,false)] 328125 624992 = true := by
  rw [slots]
  refine next_exp block144 ?_
  refine next_exp block151 ?_
  refine next_exp block157 ?_
  refine next_exp block158 ?_
  refine next_exp block159 ?_
  refine next_exp block160 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block142 : slots 18 61 1 [(7,1,true),(43,1,false),(59,1,false)] 46875 78124 = true := by
  rw [slots]
  exact unchanged block143

set_option maxHeartbeats 6400000 in
lemma row165 : screen (nextPrime 18 0 4162265625 8249978880) 61 112 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row166 : screen (nextPrime 18 0 4162265625 8249978880) 173 162 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block164 : slots 18 61 1 [] 4162265625 8249978880 = true := by
  rw [slots]
  exact many_cert (L:=334) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=112) (n:=162) row165 row166)

set_option maxHeartbeats 6400000 in
lemma block167 : slots 18 61 1 [] 245573671875 486886253568 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block168 : slots 18 61 1 [] 14488846640625 28726426460160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block169 : slots 18 61 1 [] 854841951796875 1694859298649088 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block163 : slots 18 61 1 [(59,1,false)] 70546875 137499648 = true := by
  rw [slots]
  refine next_exp block164 ?_
  refine next_exp block167 ?_
  refine next_exp block168 ?_
  refine next_exp block169 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block171 : slots 18 61 1 [] 178977421875 354936591360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block172 : slots 18 61 1 [] 10559667890625 20947174500096 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block173 : slots 18 61 1 [] 623020405546875 1235889211115520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block170 : slots 18 61 1 [(59,1,false)] 3033515625 5915609856 = true := by
  rw [slots]
  refine next_exp block171 ?_
  refine next_exp block172 ?_
  refine next_exp block173 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block174 : slots 18 61 1 [(59,1,false)] 130441171875 254374348800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block175 : slots 18 61 1 [(59,1,false)] 5608970390625 10938100123392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block176 : slots 18 61 1 [(59,1,false)] 241185726796875 470338308430848 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block162 : slots 18 61 1 [(43,1,false),(59,1,false)] 1640625 3124992 = true := by
  rw [slots]
  refine next_exp block163 ?_
  refine next_exp block170 ?_
  refine next_exp block174 ?_
  refine next_exp block175 ?_
  refine next_exp block176 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block161 : slots 18 61 1 [(7,1,true),(43,1,false),(59,1,false)] 234375 390624 = true := by
  rw [slots]
  exact unchanged block162

set_option maxHeartbeats 6400000 in
lemma row181 : screen (nextPrime 18 0 20811328125 41249978880) 61 138 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row182 : screen (nextPrime 18 0 20811328125 41249978880) 199 137 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block180 : slots 18 61 1 [] 20811328125 41249978880 = true := by
  rw [slots]
  exact many_cert (L:=335) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=138) (n:=137) row181 row182)

set_option maxHeartbeats 6400000 in
lemma block183 : slots 18 61 1 [] 1227868359375 2434436253568 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block184 : slots 18 61 1 [] 72444233203125 143632426460160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block185 : slots 18 61 1 [] 4274209758984375 8474313848649088 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block179 : slots 18 61 1 [(59,1,false)] 352734375 687499648 = true := by
  rw [slots]
  refine next_exp block180 ?_
  refine next_exp block183 ?_
  refine next_exp block184 ?_
  refine next_exp block185 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block186 : slots 18 61 1 [(59,1,false)] 15167578125 29578109856 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block187 : slots 18 61 1 [(59,1,false)] 652205859375 1271874348800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block188 : slots 18 61 1 [(59,1,false)] 28044851953125 54690612623392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block189 : slots 18 61 1 [(59,1,false)] 1205928633984375 2351696358430848 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block178 : slots 18 61 1 [(43,1,false),(59,1,false)] 8203125 15624992 = true := by
  rw [slots]
  refine next_exp block179 ?_
  refine next_exp block186 ?_
  refine next_exp block187 ?_
  refine next_exp block188 ?_
  refine next_exp block189 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block177 : slots 18 61 1 [(7,1,true),(43,1,false),(59,1,false)] 1171875 1953124 = true := by
  rw [slots]
  exact unchanged block178

set_option maxHeartbeats 6400000 in
lemma block193 : slots 18 61 1 [] 104056640625 206249978880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block194 : slots 18 61 1 [] 6139341796875 12172186253568 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block195 : slots 18 61 1 [] 362221166015625 718162426460160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block192 : slots 18 61 1 [(59,1,false)] 1763671875 3437499648 = true := by
  rw [slots]
  refine next_exp block193 ?_
  refine next_exp block194 ?_
  refine next_exp block195 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block196 : slots 18 61 1 [(59,1,false)] 75837890625 147890609856 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block197 : slots 18 61 1 [(59,1,false)] 3261029296875 6359374348800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block198 : slots 18 61 1 [(59,1,false)] 140224259765625 273453175123392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block191 : slots 18 61 1 [(43,1,false),(59,1,false)] 41015625 78124992 = true := by
  rw [slots]
  refine next_exp block192 ?_
  refine next_exp block196 ?_
  refine next_exp block197 ?_
  refine next_exp block198 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block190 : slots 18 61 1 [(7,1,true),(43,1,false),(59,1,false)] 5859375 9765624 = true := by
  rw [slots]
  exact unchanged block191

set_option maxHeartbeats 6400000 in
lemma block199 : slots 18 61 1 [(7,1,true),(43,1,false),(59,1,false)] 29296875 48828124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block200 : slots 18 61 1 [(7,1,true),(43,1,false),(59,1,false)] 146484375 244140624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block201 : slots 18 61 1 [(7,1,true),(43,1,false),(59,1,false)] 732421875 1220703124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block202 : slots 18 61 1 [(7,1,true),(43,1,false),(59,1,false)] 3662109375 6103515624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block203 : slots 18 61 1 [(7,1,true),(43,1,false),(59,1,false)] 18310546875 30517578124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block204 : slots 18 61 1 [(7,1,true),(43,1,false),(59,1,false)] 91552734375 152587890624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block205 : slots 18 61 1 [(7,1,true),(43,1,false),(59,1,false)] 457763671875 762939453124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block206 : slots 18 61 1 [(7,1,true),(43,1,false),(59,1,false)] 2288818359375 3814697265624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block207 : slots 18 61 1 [(7,1,true),(43,1,false),(59,1,false)] 11444091796875 19073486328124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block208 : slots 18 61 1 [(7,1,true),(43,1,false),(59,1,false)] 57220458984375 95367431640624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block209 : slots 18 61 1 [(7,1,true),(43,1,false),(59,1,false)] 286102294921875 476837158203124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block210 : slots 18 61 1 [(7,1,true),(43,1,false),(59,1,false)] 1430511474609375 2384185791015624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 18 61 1 [(5,2,false),(7,1,true),(43,1,false),(59,1,false)] 3 4 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block32 ?_
  refine next_exp block71 ?_
  refine next_exp block118 ?_
  refine next_exp block142 ?_
  refine next_exp block161 ?_
  refine next_exp block177 ?_
  refine next_exp block190 ?_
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
  refine next_exp block210 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all186 : slots 18 61 1 [(3,1,true),(5,2,false),(7,1,true),(43,1,false),(59,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,false),(7,1,true),(43,1,false),(59,1,false)] 61 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 61 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^t1 * (7:ℕ)^1 * (43:ℕ)^t3 * (59:ℕ)^t4
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b5 : X*(61^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b5
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (59:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (43:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all186 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=43) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=59) (r:=1) (by decide) tab4 le4 (by simp) b5
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 43 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 59 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp4 (by decide) (by decide))) su4 t4
  have cop (x : ℕ) (hx : x.Prime) (kx : 61 ≤ x) : Nat.Coprime X x := by
    exact ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) t1 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=43) t3 hx (by decide) (by omega))).mul_left (cp (p:=59) t4 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 5) (dvd_refl 1331925) res5 (by decide : 0 < (1331925:ℕ)) (by decide +kernel) (t1-2)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den1 (by decide : 1 < 43) dm1 res43 po1 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 59) dm3 res59 po3 (by decide +kernel) (t4-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 5 2 t1 le1,factor 43 1 t3 le3,factor 59 1 t4 le4]
    convert den4 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 61) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su5 full tab5 hn hw hd

end Part0

namespace Part1

def small : List ℕ := [1, 3, 5, 7, 15, 21, 25]
def middle : List ℕ := [35, 43, 67, 71, 75, 105, 129, 175, 201, 213, 215, 301, 335, 355, 469, 497, 525, 645, 903, 1005, 1065, 1075, 1407, 1491, 1505, 1675, 1775, 2345, 2485, 2881, 3053, 3225, 4515, 4757, 5025, 5325, 7035, 7455, 7525, 8643, 9159, 11725, 12425, 14271, 14405, 15265, 20167, 21371, 22575, 23785, 33299, 35175, 37275, 43215, 45795, 60501, 64113, 71355, 72025, 76325, 99897, 100835, 106855, 118925, 166495, 204551, 216075, 228975, 302505, 320565, 356775, 499485, 504175, 534275, 613653, 832475, 1022755, 1431857, 1512525, 1602825, 2497425, 3068265, 4295571, 5113775, 7159285, 15341325, 21477855, 35796425]

set_option maxHeartbeats 1600000 in
lemma start : Dense 18 107389275 :=
  checked small middle 18 (107389275/2) 42 107389275 (by decide +kernel) (by decide +kernel)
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


lemma res5 : Rep 107389275 5 7 :=
  rep_checked 107389275 5 7 [1, 3, 7] (fun i => ([0, 1, 7, 3, 4] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res43 : Rep 107389275 43 60 :=
  rep_checked 107389275 43 60 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 45, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 57, 15, 16, 60, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res67 : Rep 107389275 67 84 :=
  rep_checked 107389275 67 84 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 69, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 81, 15, 16, 84, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res71 : Rep 107389275 71 88 :=
  rep_checked 107389275 71 88 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 73, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 85, 15, 16, 88, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma all186 : slots 18 73 0 [(3,1,true),(5,2,false),(7,1,true),(43,1,false),(67,1,false),(71,1,false)] 1 1 = true := by
  decide +kernel



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,false),(7,1,true),(43,1,false),(67,1,false),(71,1,false)] 73 2 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 73 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^t1 * (7:ℕ)^1 * (43:ℕ)^t3 * (67:ℕ)^t4 * (71:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(73^2) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (71:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (67:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (43:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all186 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=43) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=67) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=71) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 43 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 67 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 71 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=67) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 73 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) t1 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=43) t3 hx (by decide) (by omega))).mul_left (cp (p:=67) t4 hx (by decide) (by omega))).mul_left (cp (p:=71) t5 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 5) (dvd_refl 107389275) res5 (by decide : 0 < (107389275:ℕ)) (by decide +kernel) (t1-2)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den1 (by decide : 1 < 43) dm1 res43 po1 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 67) dm3 res67 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 71) dm4 res71 po4 (by decide +kernel) (t5-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 5 2 t1 le1,factor 43 1 t3 le3,factor 67 1 t4 le4,factor 71 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=0) (by decide : 20 ≤ 73) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part1

namespace Part2

def small : List ℕ := [1, 3, 5, 7, 15, 21, 25]
def middle : List ℕ := [35, 43, 67, 73, 75, 105, 129, 175, 201, 215, 219, 301, 335, 365, 469, 511, 525, 645, 903, 1005, 1075, 1095, 1407, 1505, 1533, 1675, 1825, 2345, 2555, 2881, 3139, 3225, 4515, 4891, 5025, 5475, 7035, 7525, 7665, 8643, 9417, 11725, 12775, 14405, 14673, 15695, 20167, 21973, 22575, 24455, 34237, 35175, 38325, 43215, 47085, 60501, 65919, 72025, 73365, 78475, 100835, 102711, 109865, 122275, 171185, 210313, 216075, 235425, 302505, 329595, 366825, 504175, 513555, 549325, 630939, 855925, 1051565, 1472191, 1512525, 1647975, 2567775, 3154695, 4416573, 5257825, 7360955, 15773475, 22082865, 36804775]

set_option maxHeartbeats 1600000 in
lemma start : Dense 18 110414325 :=
  checked small middle 18 (110414325/2) 42 110414325 (by decide +kernel) (by decide +kernel)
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


lemma res5 : Rep 110414325 5 7 :=
  rep_checked 110414325 5 7 [1, 3, 7] (fun i => ([0, 1, 7, 3, 4] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res43 : Rep 110414325 43 60 :=
  rep_checked 110414325 43 60 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 45, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 57, 15, 16, 60, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res67 : Rep 110414325 67 84 :=
  rep_checked 110414325 67 84 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 69, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 81, 15, 16, 84, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res73 : Rep 110414325 73 90 :=
  rep_checked 110414325 73 90 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 75, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 87, 15, 16, 90, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma all186 : slots 18 75 0 [(3,1,true),(5,2,false),(7,1,true),(43,1,false),(67,1,false),(73,1,false)] 1 1 = true := by
  decide +kernel



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,false),(7,1,true),(43,1,false),(67,1,false),(73,1,false)] 75 2 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 75 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^t1 * (7:ℕ)^1 * (43:ℕ)^t3 * (67:ℕ)^t4 * (73:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(75^2) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (73:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (67:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (43:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all186 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=43) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=67) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=73) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 43 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 67 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 73 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=67) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 75 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) t1 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=43) t3 hx (by decide) (by omega))).mul_left (cp (p:=67) t4 hx (by decide) (by omega))).mul_left (cp (p:=73) t5 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 5) (dvd_refl 110414325) res5 (by decide : 0 < (110414325:ℕ)) (by decide +kernel) (t1-2)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den1 (by decide : 1 < 43) dm1 res43 po1 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 67) dm3 res67 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 73) dm4 res73 po4 (by decide +kernel) (t5-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 5 2 t1 le1,factor 43 1 t3 le3,factor 67 1 t4 le4,factor 73 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=0) (by decide : 20 ≤ 75) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part2

namespace Part3

def small : List ℕ := [1, 3, 5, 7, 15, 21, 25]
def middle : List ℕ := [35, 43, 67, 75, 79, 105, 129, 175, 201, 215, 237, 301, 335, 395, 469, 525, 553, 645, 903, 1005, 1075, 1185, 1407, 1505, 1659, 1675, 1975, 2345, 2765, 2881, 3225, 3397, 4515, 5025, 5293, 5925, 7035, 7525, 8295, 8643, 10191, 11725, 13825, 14405, 15879, 16985, 20167, 22575, 23779, 26465, 35175, 37051, 41475, 43215, 50955, 60501, 71337, 72025, 79395, 84925, 100835, 111153, 118895, 132325, 185255, 216075, 227599, 254775, 302505, 356685, 396975, 504175, 555765, 594475, 682797, 926275, 1137995, 1512525, 1593193, 1783425, 2778825, 3413985, 4779579, 5689975, 7965965, 17069925, 23897895, 39829825]

set_option maxHeartbeats 1600000 in
lemma start : Dense 18 119489475 :=
  checked small middle 18 (119489475/2) 42 119489475 (by decide +kernel) (by decide +kernel)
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


lemma res5 : Rep 119489475 5 7 :=
  rep_checked 119489475 5 7 [1, 3, 7] (fun i => ([0, 1, 7, 3, 4] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res43 : Rep 119489475 43 60 :=
  rep_checked 119489475 43 60 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 45, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 57, 15, 16, 60, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res67 : Rep 119489475 67 84 :=
  rep_checked 119489475 67 84 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 69, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 81, 15, 16, 84, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res79 : Rep 119489475 79 96 :=
  rep_checked 119489475 79 96 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 81, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 93, 15, 16, 96, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma block2 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 75 124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row8 : screen (checkP 18 597447375 1194885120) 81 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row9 : screen (checkP 18 597447375 1194885120) 31081 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row10 : screen (checkP 18 597447375 1194885120) 62081 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row11 : screen (checkP 18 597447375 1194885120) 93081 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row12 : screen (checkP 18 597447375 1194885120) 124081 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row13 : screen (checkP 18 597447375 1194885120) 155081 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row14 : screen (checkP 18 597447375 1194885120) 186081 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row15 : screen (checkP 18 597447375 1194885120) 217081 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row16 : screen (checkP 18 597447375 1194885120) 248081 79 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 18 81 0 [] 597447375 1194885120 = true := by
  rw [slots]
  exact pair_cert (L:=248159) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=124000) (n:=124079) (window_cat (m:=62000) (n:=62000) (window_cat (m:=31000) (n:=31000) row8 row9) (window_cat (m:=31000) (n:=31000) row10 row11)) (window_cat (m:=62000) (n:=62079) (window_cat (m:=31000) (n:=31000) row12 row13) (window_cat (m:=31000) (n:=31079) row14 (window_cat (m:=31000) (n:=79) row15 row16))))

set_option maxHeartbeats 6400000 in
lemma block17 : slots 18 81 0 [] 47198342625 94410860544 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 18 81 0 [] 3728669067375 7458472919040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block19 : slots 18 81 0 [] 294564856322625 589219375540224 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 18 81 0 [] 23270623649487375 46548330682613760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 18 81 0 [(79,1,false)] 7562625 14936064 = true := by
  rw [slots]
  refine next_exp block7 ?_
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  refine next_exp block20 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block21 : slots 18 81 0 [(79,1,false)] 506695875 1000935936 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 18 81 0 [(79,1,false)] 33948623625 67062927360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 18 81 0 [(79,1,false)] 2274557782875 4493216352768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 18 81 0 [(79,1,false)] 152395371452625 301045495855104 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 18 81 0 [(79,1,false)] 10210489887325875 20170048222511616 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 18 81 0 [(67,1,false),(79,1,false)] 112875 219648 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  refine next_exp block25 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block26 : slots 18 81 0 [(67,1,false),(79,1,false)] 4853625 9449856 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 18 81 0 [(67,1,false),(79,1,false)] 208705875 406348800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 18 81 0 [(67,1,false),(79,1,false)] 8974352625 17473003392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 18 81 0 [(67,1,false),(79,1,false)] 385897162875 751339150848 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 18 81 0 [(67,1,false),(79,1,false)] 16593578003625 32307583491456 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 18 81 0 [(67,1,false),(79,1,false)] 713523854155875 1389226090137600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 18 81 0 [(67,1,false),(79,1,false)] 30681525728702625 59736721875921792 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 18 81 0 [(43,1,false),(67,1,false),(79,1,false)] 2625 4992 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block26 ?_
  refine next_exp block27 ?_
  refine next_exp block28 ?_
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block3 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 375 624 = true := by
  rw [slots]
  exact unchanged block4

set_option maxHeartbeats 6400000 in
lemma block33 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 1875 3124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 9375 15624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 46875 78124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block36 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 234375 390624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block37 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 1171875 1953124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 5859375 9765624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block39 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 29296875 48828124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 146484375 244140624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 732421875 1220703124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 3662109375 6103515624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 18310546875 30517578124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 91552734375 152587890624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block45 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 457763671875 762939453124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block46 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 2288818359375 3814697265624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block47 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 11444091796875 19073486328124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block48 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 57220458984375 95367431640624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 286102294921875 476837158203124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block50 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 1430511474609375 2384185791015624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block51 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 7152557373046875 11920928955078124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block52 : slots 18 81 0 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 35762786865234375 59604644775390624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 18 81 0 [(5,2,false),(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 3 4 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block3 ?_
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  refine next_exp block41 ?_
  refine next_exp block42 ?_
  refine next_exp block43 ?_
  refine next_exp block44 ?_
  refine next_exp block45 ?_
  refine next_exp block46 ?_
  refine next_exp block47 ?_
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  refine next_exp block50 ?_
  refine next_exp block51 ?_
  refine next_exp block52 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all186 : slots 18 81 0 [(3,1,true),(5,2,false),(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,false),(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 81 2 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 81 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^t1 * (7:ℕ)^1 * (43:ℕ)^t3 * (67:ℕ)^t4 * (79:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(81^2) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (79:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (67:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (43:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all186 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=43) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=67) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=79) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 43 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 67 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 79 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=67) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 81 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) t1 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=43) t3 hx (by decide) (by omega))).mul_left (cp (p:=67) t4 hx (by decide) (by omega))).mul_left (cp (p:=79) t5 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 5) (dvd_refl 119489475) res5 (by decide : 0 < (119489475:ℕ)) (by decide +kernel) (t1-2)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den1 (by decide : 1 < 43) dm1 res43 po1 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 67) dm3 res67 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 79) dm4 res79 po4 (by decide +kernel) (t5-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 5 2 t1 le1,factor 43 1 t3 le3,factor 67 1 t4 le4,factor 79 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=0) (by decide : 20 ≤ 81) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part3

namespace Part4

def small : List ℕ := [1, 3, 5, 7, 15, 21, 25]
def middle : List ℕ := [35, 43, 67, 75, 83, 105, 129, 175, 201, 215, 249, 301, 335, 415, 469, 525, 581, 645, 903, 1005, 1075, 1245, 1407, 1505, 1675, 1743, 2075, 2345, 2881, 2905, 3225, 3569, 4515, 5025, 5561, 6225, 7035, 7525, 8643, 8715, 10707, 11725, 14405, 14525, 16683, 17845, 20167, 22575, 24983, 27805, 35175, 38927, 43215, 43575, 53535, 60501, 72025, 74949, 83415, 89225, 100835, 116781, 124915, 139025, 194635, 216075, 239123, 267675, 302505, 374745, 417075, 504175, 583905, 624575, 717369, 973175, 1195615, 1512525, 1673861, 1873725, 2919525, 3586845, 5021583, 5978075, 8369305, 17934225, 25107915, 41846525]

set_option maxHeartbeats 1600000 in
lemma start : Dense 18 125539575 :=
  checked small middle 18 (125539575/2) 42 125539575 (by decide +kernel) (by decide +kernel)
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


lemma res5 : Rep 125539575 5 7 :=
  rep_checked 125539575 5 7 [1, 3, 7] (fun i => ([0, 1, 7, 3, 4] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res43 : Rep 125539575 43 60 :=
  rep_checked 125539575 43 60 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 45, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 57, 15, 16, 60, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res67 : Rep 125539575 67 84 :=
  rep_checked 125539575 67 84 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 69, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 81, 15, 16, 84, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res83 : Rep 125539575 83 100 :=
  rep_checked 125539575 83 100 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 85, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 97, 15, 16, 100, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma block2 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 75 124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 18 85 0 [(83,1,false)] 7562625 14936064 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 18 85 0 [(83,1,false)] 506695875 1000935936 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 18 85 0 [(83,1,false)] 33948623625 67062927360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 18 85 0 [(83,1,false)] 2274557782875 4493216352768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 18 85 0 [(83,1,false)] 152395371452625 301045495855104 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 18 85 0 [(83,1,false)] 10210489887325875 20170048222511616 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 18 85 0 [(67,1,false),(83,1,false)] 112875 219648 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block7 ?_
  refine next_exp block8 ?_
  refine next_exp block9 ?_
  refine next_exp block10 ?_
  refine next_exp block11 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block12 : slots 18 85 0 [(67,1,false),(83,1,false)] 4853625 9449856 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 18 85 0 [(67,1,false),(83,1,false)] 208705875 406348800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 18 85 0 [(67,1,false),(83,1,false)] 8974352625 17473003392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 18 85 0 [(67,1,false),(83,1,false)] 385897162875 751339150848 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 18 85 0 [(67,1,false),(83,1,false)] 16593578003625 32307583491456 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 18 85 0 [(67,1,false),(83,1,false)] 713523854155875 1389226090137600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 18 85 0 [(67,1,false),(83,1,false)] 30681525728702625 59736721875921792 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 18 85 0 [(43,1,false),(67,1,false),(83,1,false)] 2625 4992 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block12 ?_
  refine next_exp block13 ?_
  refine next_exp block14 ?_
  refine next_exp block15 ?_
  refine next_exp block16 ?_
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block3 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 375 624 = true := by
  rw [slots]
  exact unchanged block4

set_option maxHeartbeats 6400000 in
lemma block19 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 1875 3124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 9375 15624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block21 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 46875 78124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 234375 390624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 1171875 1953124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 5859375 9765624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 29296875 48828124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block26 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 146484375 244140624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 732421875 1220703124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 3662109375 6103515624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 18310546875 30517578124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 91552734375 152587890624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 457763671875 762939453124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 2288818359375 3814697265624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 11444091796875 19073486328124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 57220458984375 95367431640624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 286102294921875 476837158203124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block36 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 1430511474609375 2384185791015624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block37 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 7152557373046875 11920928955078124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 18 85 0 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 35762786865234375 59604644775390624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 18 85 0 [(5,2,false),(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 3 4 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block3 ?_
  refine next_exp block19 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  refine next_exp block25 ?_
  refine next_exp block26 ?_
  refine next_exp block27 ?_
  refine next_exp block28 ?_
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all186 : slots 18 85 0 [(3,1,true),(5,2,false),(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,false),(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 85 2 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 85 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^t1 * (7:ℕ)^1 * (43:ℕ)^t3 * (67:ℕ)^t4 * (83:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(85^2) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (83:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (67:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (43:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all186 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=43) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=67) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=83) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 43 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 67 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 83 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=67) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 85 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) t1 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=43) t3 hx (by decide) (by omega))).mul_left (cp (p:=67) t4 hx (by decide) (by omega))).mul_left (cp (p:=83) t5 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 5) (dvd_refl 125539575) res5 (by decide : 0 < (125539575:ℕ)) (by decide +kernel) (t1-2)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den1 (by decide : 1 < 43) dm1 res43 po1 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 67) dm3 res67 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 83) dm4 res83 po4 (by decide +kernel) (t5-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 5 2 t1 le1,factor 43 1 t3 le3,factor 67 1 t4 le4,factor 83 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=0) (by decide : 20 ≤ 85) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part4

namespace Part5

def small : List ℕ := [1, 3, 5, 7, 15, 21, 25]
def middle : List ℕ := [35, 43, 67, 75, 89, 105, 129, 175, 201, 215, 267, 301, 335, 445, 469, 525, 623, 645, 903, 1005, 1075, 1335, 1407, 1505, 1675, 1869, 2225, 2345, 2881, 3115, 3225, 3827, 4515, 5025, 5963, 6675, 7035, 7525, 8643, 9345, 11481, 11725, 14405, 15575, 17889, 19135, 20167, 22575, 26789, 29815, 35175, 41741, 43215, 46725, 57405, 60501, 72025, 80367, 89445, 95675, 100835, 125223, 133945, 149075, 208705, 216075, 256409, 287025, 302505, 401835, 447225, 504175, 626115, 669725, 769227, 1043525, 1282045, 1512525, 1794863, 2009175, 3130575, 3846135, 5384589, 6410225, 8974315, 19230675, 26922945, 44871575]

set_option maxHeartbeats 1600000 in
lemma start : Dense 18 134614725 :=
  checked small middle 18 (134614725/2) 42 134614725 (by decide +kernel) (by decide +kernel)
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


lemma res5 : Rep 134614725 5 7 :=
  rep_checked 134614725 5 7 [1, 3, 7] (fun i => ([0, 1, 7, 3, 4] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res43 : Rep 134614725 43 60 :=
  rep_checked 134614725 43 60 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 45, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 57, 15, 16, 60, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res67 : Rep 134614725 67 84 :=
  rep_checked 134614725 67 84 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 69, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 81, 15, 16, 84, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res89 : Rep 134614725 89 106 :=
  rep_checked 134614725 89 106 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 91, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 103, 15, 16, 106, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma block2 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 75 124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 18 91 0 [(67,1,false),(89,1,false)] 112875 219648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 18 91 0 [(67,1,false),(89,1,false)] 4853625 9449856 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 18 91 0 [(67,1,false),(89,1,false)] 208705875 406348800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 18 91 0 [(67,1,false),(89,1,false)] 8974352625 17473003392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 18 91 0 [(67,1,false),(89,1,false)] 385897162875 751339150848 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 18 91 0 [(67,1,false),(89,1,false)] 16593578003625 32307583491456 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 18 91 0 [(67,1,false),(89,1,false)] 713523854155875 1389226090137600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 18 91 0 [(67,1,false),(89,1,false)] 30681525728702625 59736721875921792 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 18 91 0 [(43,1,false),(67,1,false),(89,1,false)] 2625 4992 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block6 ?_
  refine next_exp block7 ?_
  refine next_exp block8 ?_
  refine next_exp block9 ?_
  refine next_exp block10 ?_
  refine next_exp block11 ?_
  refine next_exp block12 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block3 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 375 624 = true := by
  rw [slots]
  exact unchanged block4

set_option maxHeartbeats 6400000 in
lemma block17 : slots 18 91 0 [] 3365368125 6729845760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row19 : screen (checkP 18 299517763125 599031048704) 91 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row20 : screen (checkP 18 299517763125 599031048704) 31091 26691 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 18 91 0 [] 299517763125 599031048704 = true := by
  rw [slots]
  exact pair_cert (L:=57781) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=31000) (n:=26691) row19 row20)

set_option maxHeartbeats 6400000 in
lemma block21 : slots 18 91 0 [] 26657080918125 53313838110720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 18 91 0 [] 2372480201713125 4744931666630144 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 18 91 0 [(89,1,false)] 37813125 74776064 = true := by
  rw [slots]
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block23 : slots 18 91 0 [(89,1,false)] 2533479375 5011095936 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 18 91 0 [(89,1,false)] 169743118125 335744527360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 18 91 0 [(89,1,false)] 11372788914375 22494884432768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block26 : slots 18 91 0 [(89,1,false)] 761976857263125 1507157258095104 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 18 91 0 [(89,1,false)] 51052449436629375 100979536293471616 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 18 91 0 [(67,1,false),(89,1,false)] 564375 1099648 = true := by
  rw [slots]
  refine next_exp block16 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  refine next_exp block25 ?_
  refine next_exp block26 ?_
  refine next_exp block27 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block28 : slots 18 91 0 [(67,1,false),(89,1,false)] 24268125 47309856 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 18 91 0 [(67,1,false),(89,1,false)] 1043529375 2034348800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 18 91 0 [(67,1,false),(89,1,false)] 44871763125 87477023392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 18 91 0 [(67,1,false),(89,1,false)] 1929485814375 3761512030848 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 18 91 0 [(67,1,false),(89,1,false)] 82967890018125 161745017351456 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 18 91 0 [(67,1,false),(89,1,false)] 3567619270779375 6955035746137600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 18 91 0 [(43,1,false),(67,1,false),(89,1,false)] 13125 24992 = true := by
  rw [slots]
  refine next_exp block15 ?_
  refine next_exp block28 ?_
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  refine next_exp block33 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block13 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 1875 3124 = true := by
  rw [slots]
  exact unchanged block14

set_option maxHeartbeats 6400000 in
lemma block34 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 9375 15624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 46875 78124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block36 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 234375 390624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block37 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 1171875 1953124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 5859375 9765624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block39 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 29296875 48828124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 146484375 244140624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 732421875 1220703124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 3662109375 6103515624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 18310546875 30517578124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 91552734375 152587890624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block45 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 457763671875 762939453124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block46 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 2288818359375 3814697265624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block47 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 11444091796875 19073486328124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block48 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 57220458984375 95367431640624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 286102294921875 476837158203124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block50 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 1430511474609375 2384185791015624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block51 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 7152557373046875 11920928955078124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block52 : slots 18 91 0 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 35762786865234375 59604644775390624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 18 91 0 [(5,2,false),(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 3 4 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block3 ?_
  refine next_exp block13 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  refine next_exp block41 ?_
  refine next_exp block42 ?_
  refine next_exp block43 ?_
  refine next_exp block44 ?_
  refine next_exp block45 ?_
  refine next_exp block46 ?_
  refine next_exp block47 ?_
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  refine next_exp block50 ?_
  refine next_exp block51 ?_
  refine next_exp block52 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all186 : slots 18 91 0 [(3,1,true),(5,2,false),(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,false),(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 91 2 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 91 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^t1 * (7:ℕ)^1 * (43:ℕ)^t3 * (67:ℕ)^t4 * (89:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(91^2) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (89:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (67:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (43:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all186 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=43) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=67) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=89) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 43 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 67 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 89 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=67) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 91 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) t1 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=43) t3 hx (by decide) (by omega))).mul_left (cp (p:=67) t4 hx (by decide) (by omega))).mul_left (cp (p:=89) t5 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 5) (dvd_refl 134614725) res5 (by decide : 0 < (134614725:ℕ)) (by decide +kernel) (t1-2)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den1 (by decide : 1 < 43) dm1 res43 po1 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 67) dm3 res67 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 89) dm4 res89 po4 (by decide +kernel) (t5-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 5 2 t1 le1,factor 43 1 t3 le3,factor 67 1 t4 le4,factor 89 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=0) (by decide : 20 ≤ 91) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part5

namespace Part6

def small : List ℕ := [1, 3, 5, 7, 15, 21, 25]
def middle : List ℕ := [35, 43, 67, 75, 97, 105, 129, 175, 201, 215, 291, 301, 335, 469, 485, 525, 645, 679, 903, 1005, 1075, 1407, 1455, 1505, 1675, 2037, 2345, 2425, 2881, 3225, 3395, 4171, 4515, 5025, 6499, 7035, 7275, 7525, 8643, 10185, 11725, 12513, 14405, 16975, 19497, 20167, 20855, 22575, 29197, 32495, 35175, 43215, 45493, 50925, 60501, 62565, 72025, 87591, 97485, 100835, 104275, 136479, 145985, 162475, 216075, 227465, 279457, 302505, 312825, 437955, 487425, 504175, 682395, 729925, 838371, 1137325, 1397285, 1512525, 1956199, 2189775, 3411975, 4191855, 5868597, 6986425, 9780995, 20959275, 29342985, 48904975]

set_option maxHeartbeats 1600000 in
lemma start : Dense 18 146714925 :=
  checked small middle 18 (146714925/2) 42 146714925 (by decide +kernel) (by decide +kernel)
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


lemma res5 : Rep 146714925 5 7 :=
  rep_checked 146714925 5 7 [1, 3, 7] (fun i => ([0, 1, 7, 3, 4] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res43 : Rep 146714925 43 60 :=
  rep_checked 146714925 43 60 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 45, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 57, 15, 16, 60, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res67 : Rep 146714925 67 84 :=
  rep_checked 146714925 67 84 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 69, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 81, 15, 16, 84, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res97 : Rep 146714925 97 114 :=
  rep_checked 146714925 97 114 [1, 3, 5, 7, 15, 21, 25, 35, 43] (fun i => ([0, 1, 99, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 111, 15, 16, 114, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma block2 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 75 124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 375 624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 18 99 0 [(67,1,false),(97,1,false)] 564375 1099648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 18 99 0 [(67,1,false),(97,1,false)] 24268125 47309856 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 18 99 0 [(67,1,false),(97,1,false)] 1043529375 2034348800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 18 99 0 [(67,1,false),(97,1,false)] 44871763125 87477023392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 18 99 0 [(67,1,false),(97,1,false)] 1929485814375 3761512030848 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 18 99 0 [(67,1,false),(97,1,false)] 82967890018125 161745017351456 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 18 99 0 [(67,1,false),(97,1,false)] 3567619270779375 6955035746137600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 18 99 0 [(43,1,false),(67,1,false),(97,1,false)] 13125 24992 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block7 ?_
  refine next_exp block8 ?_
  refine next_exp block9 ?_
  refine next_exp block10 ?_
  refine next_exp block11 ?_
  refine next_exp block12 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block4 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 1875 3124 = true := by
  rw [slots]
  exact unchanged block5

set_option maxHeartbeats 6400000 in
lemma block15 : slots 18 99 0 [(67,1,false),(97,1,false)] 2821875 5499648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 18 99 0 [(67,1,false),(97,1,false)] 121340625 236609856 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 18 99 0 [(67,1,false),(97,1,false)] 5217646875 10174348800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 18 99 0 [(67,1,false),(97,1,false)] 224358815625 437497123392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block19 : slots 18 99 0 [(67,1,false),(97,1,false)] 9647429071875 18812376430848 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 18 99 0 [(67,1,false),(97,1,false)] 414839450090625 808932186651456 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block21 : slots 18 99 0 [(67,1,false),(97,1,false)] 17838096353896875 34784084026137600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 18 99 0 [(43,1,false),(67,1,false),(97,1,false)] 65625 124992 = true := by
  rw [slots]
  refine next_exp block15 ?_
  refine next_exp block16 ?_
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block13 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 9375 15624 = true := by
  rw [slots]
  exact unchanged block14

set_option maxHeartbeats 6400000 in
lemma block22 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 46875 78124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 234375 390624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 1171875 1953124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 5859375 9765624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block26 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 29296875 48828124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 146484375 244140624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 732421875 1220703124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 3662109375 6103515624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 18310546875 30517578124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 91552734375 152587890624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 457763671875 762939453124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 2288818359375 3814697265624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 11444091796875 19073486328124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 57220458984375 95367431640624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block36 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 286102294921875 476837158203124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block37 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 1430511474609375 2384185791015624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 7152557373046875 11920928955078124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block39 : slots 18 99 0 [(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 35762786865234375 59604644775390624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 18 99 0 [(5,2,false),(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 3 4 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block3 ?_
  refine next_exp block4 ?_
  refine next_exp block13 ?_
  refine next_exp block22 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  refine next_exp block25 ?_
  refine next_exp block26 ?_
  refine next_exp block27 ?_
  refine next_exp block28 ?_
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all186 : slots 18 99 0 [(3,1,true),(5,2,false),(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,false),(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 99 2 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 99 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^t1 * (7:ℕ)^1 * (43:ℕ)^t3 * (67:ℕ)^t4 * (97:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(99^2) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (97:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (67:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (43:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all186 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=43) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=67) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=97) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 43 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 67 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 97 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=67) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 99 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) t1 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=43) t3 hx (by decide) (by omega))).mul_left (cp (p:=67) t4 hx (by decide) (by omega))).mul_left (cp (p:=97) t5 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 5) (dvd_refl 146714925) res5 (by decide : 0 < (146714925:ℕ)) (by decide +kernel) (t1-2)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den1 (by decide : 1 < 43) dm1 res43 po1 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 67) dm3 res67 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 97) dm4 res97 po4 (by decide +kernel) (t5-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 5 2 t1 le1,factor 43 1 t3 le3,factor 67 1 t4 le4,factor 97 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=0) (by decide : 20 ≤ 99) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part6

end FillExcess

open FillExcess

set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  change (Close [(3,1,true),(5,2,false),(7,1,false)] 45 5 ∧
    Close [(3,1,true),(5,2,false),(7,1,false),(43,1,false),(47,1,false)] 49 3 ∧
    Close [(3,1,true),(5,2,false),(7,2,false),(43,1,false)] 53 4 ∧
    Close [(3,1,true),(5,2,false),(7,1,true),(43,1,false),(53,1,false)] 55 3 ∧
    Close [(3,1,true),(5,2,false),(7,1,true),(43,1,false),(61,1,false)] 63 3 ∧
    Close [(3,1,true),(5,2,false),(7,1,true),(43,1,false)] 69 4 ∧
    Close [(3,1,true),(5,2,false),(7,1,true),(43,1,false),(67,1,false)] 99 3) → Close [(3,1,true),(5,2,false),(7,1,false)] 43 5
  rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩
  exact (splitExp [(3,1,true),(5,2,false)] (p:=7) (e:=1) (D:=[]) (firstCut (p:=43) (r:=4) (D:=[(3,1,true),(5,2,false),(7,1,true)]) (by decide) (noPrime (K:=45) (L:=47) (by decide +kernel) (firstCut (p:=47) (r:=3) (D:=[(3,1,true),(5,2,false),(7,1,true),(43,1,false)]) (by decide) (subsume (B:=[(3,1,true),(5,2,false),(7,1,false),(43,1,false),(47,1,false)]) (L:=49) (by decide) (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ .nil))))) h1) (noPrime (K:=49) (L:=53) (by decide +kernel) (firstCut (p:=53) (r:=3) (D:=[(3,1,true),(5,2,false),(7,1,true),(43,1,false)]) (by decide) h3 (noPrime (K:=55) (L:=59) (by decide +kernel) (firstCut (p:=59) (r:=3) (D:=[(3,1,true),(5,2,false),(7,1,true),(43,1,false)]) (by decide) Part0.result (firstCut (p:=61) (r:=3) (D:=[(3,1,true),(5,2,false),(7,1,true),(43,1,false)]) (by decide) h4 (noPrime (K:=63) (L:=67) (by decide +kernel) (firstCut (p:=67) (r:=3) (D:=[(3,1,true),(5,2,false),(7,1,true),(43,1,false)]) (by decide) (noPrime (K:=69) (L:=71) (by decide +kernel) (firstCut (p:=71) (r:=2) (D:=[(3,1,true),(5,2,false),(7,1,true),(43,1,false),(67,1,false)]) (by decide) Part1.result (firstCut (p:=73) (r:=2) (D:=[(3,1,true),(5,2,false),(7,1,true),(43,1,false),(67,1,false)]) (by decide) Part2.result (noPrime (K:=75) (L:=79) (by decide +kernel) (firstCut (p:=79) (r:=2) (D:=[(3,1,true),(5,2,false),(7,1,true),(43,1,false),(67,1,false)]) (by decide) Part3.result (noPrime (K:=81) (L:=83) (by decide +kernel) (firstCut (p:=83) (r:=2) (D:=[(3,1,true),(5,2,false),(7,1,true),(43,1,false),(67,1,false)]) (by decide) Part4.result (noPrime (K:=85) (L:=89) (by decide +kernel) (firstCut (p:=89) (r:=2) (D:=[(3,1,true),(5,2,false),(7,1,true),(43,1,false),(67,1,false)]) (by decide) Part5.result (noPrime (K:=91) (L:=97) (by decide +kernel) (firstCut (p:=97) (r:=2) (D:=[(3,1,true),(5,2,false),(7,1,true),(43,1,false),(67,1,false)]) (by decide) Part6.result h6))))))))))) h5))))))))) (subsume (B:=[(3,1,true),(5,2,false),(7,1,false)]) (L:=45) (by decide) (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ .nil))) h0)) (firstCut (p:=43) (r:=4) (D:=[(3,1,true),(5,2,false),(7,2,false)]) (by decide) (noPrime (K:=45) (L:=47) (by decide +kernel) (firstCut (p:=47) (r:=3) (D:=[(3,1,true),(5,2,false),(7,2,false),(43,1,false)]) (by decide) (subsume (B:=[(3,1,true),(5,2,false),(7,1,false),(43,1,false),(47,1,false)]) (L:=49) (by decide) (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ .nil))))) h1) (noPrime (K:=49) (L:=53) (by decide +kernel) h2))) (subsume (B:=[(3,1,true),(5,2,false),(7,1,false)]) (L:=45) (by decide) (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ .nil))) h0)))
