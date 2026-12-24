import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
def middle : List ℕ := [27, 31, 37, 41, 63, 69, 81, 93, 111, 123, 161, 189, 207, 217, 259, 279, 287, 333, 369, 483, 567, 621, 651, 713, 777, 837, 851, 861, 943, 999, 1107, 1147, 1271, 1449, 1517, 1863, 1953, 2139, 2331, 2511, 2553, 2583, 2829, 2997, 3321, 3441, 3813, 4347, 4551, 4991, 5859, 5957, 6417, 6601, 6993, 7659, 7749, 8029, 8487, 8897, 10323, 10619, 11439, 13041, 13653, 14973, 17577, 17871, 19251, 19803, 20979, 22977, 23247, 24087, 25461, 26381, 26691, 29233, 30969, 31857, 34317, 34891, 40959, 44919, 47027, 53613, 57753, 59409, 68931, 72261, 76383, 79143, 80073, 87699, 92907, 95571, 102951, 104673, 122877, 134757, 141081, 160839, 178227, 184667, 204631, 216783, 237429, 240219, 244237, 263097, 286713, 314019, 329189, 404271, 423243, 482517, 534681, 554001, 613893, 650349, 712287, 720657, 732711, 789291, 860139, 942057, 987567, 1081621, 1269729, 1662003, 1841679, 2136861, 2198133, 2367873, 2826171, 2962701, 3244863, 3809187, 4986009, 5525037, 6594399, 7571347, 8888103, 9734589, 14958027, 16575111, 19783197, 22714041, 26664309, 29203767, 68142123, 87611301, 204426369]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 613279107 :=
  checked small middle 19 (613279107/2) 27 613279107 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 613279107 7 13 :=
  rep_checked 613279107 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res23 : Rep 613279107 23 41 :=
  rep_checked 613279107 23 41 [1, 3, 7, 9, 21] (fun i => ([0, 1, 25, 3, 4, 28, 29, 7, 8, 9, 10, 11, 12, 13, 37, 38, 16, 17, 41, 19, 20, 21, 22] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 613279107 31 49 :=
  rep_checked 613279107 31 49 [1, 3, 7, 9, 21, 23, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 45, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res37 : Rep 613279107 37 55 :=
  rep_checked 613279107 37 55 [1, 3, 7, 9, 21, 23] (fun i => ([0, 1, 39, 3, 4, 42, 43, 7, 8, 9, 10, 11, 12, 13, 51, 52, 16, 17, 55, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res41 : Rep 613279107 41 59 :=
  rep_checked 613279107 41 59 [1, 3, 7, 9, 21, 23, 27] (fun i => ([0, 1, 43, 3, 4, 46, 47, 7, 8, 9, 10, 11, 12, 13, 55, 56, 16, 17, 59, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 43 1 [(37,1,false),(41,1,false)] 404271 743424 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 43 1 [(37,1,false),(41,1,false)] 12532401 23069376 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 43 1 [(37,1,false),(41,1,false)] 388504431 715173888 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 19 43 1 [(37,1,false),(41,1,false)] 12043637361 22170413760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 19 43 1 [(37,1,false),(41,1,false)] 373352758191 687282849792 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 19 43 1 [(37,1,false),(41,1,false)] 11573935503921 21305768366784 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 19 43 1 [(37,1,false),(41,1,false)] 358792000621551 660478819393536 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 19 43 1 [(37,1,false),(41,1,false)] 11122552019268081 20474843401222848 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 13041 23232 = true := by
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
lemma block13 : slots 19 43 1 [(37,1,false),(41,1,false)] 9298233 17129728 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 19 43 1 [(37,1,false),(41,1,false)] 288245223 531556872 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 43 1 [(37,1,false),(41,1,false)] 8935601913 16478798336 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 43 1 [(37,1,false),(41,1,false)] 277003659303 510843283720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 19 43 1 [(37,1,false),(41,1,false)] 8587113438393 15836142330624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 19 43 1 [(37,1,false),(41,1,false)] 266200516590183 490920412784648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block19 : slots 19 43 1 [(37,1,false),(41,1,false)] 8252216014295673 15218532796859392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 299943 535304 = true := by
  rw [slots]
  refine next_exp block13 ?_
  refine next_exp block14 ?_
  refine next_exp block15 ?_
  refine next_exp block16 ?_
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block20 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 6898689 12312960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block21 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 158669847 283199048 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 3649406481 6513579072 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 83936349063 149812319624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 1930536028449 3445683352320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 44402328654327 79250717104328 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block26 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 1021253559049521 1822766493400512 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 43 1 [(23,1,false),(31,1,false),(37,1,false),(41,1,false)] 567 968 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block12 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  refine next_exp block25 ?_
  refine next_exp block26 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block31 : slots 19 43 1 [] 4292953749 8453846016 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 19 43 1 [] 176011103709 346808968704 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 19 43 1 [] 7216455252069 14219368998912 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 19 43 1 [] 295874665334829 582994330237440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 19 43 1 [] 12130861278727989 23902767741017088 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 19 43 1 [(41,1,false)] 104706189 201282048 = true := by
  rw [slots]
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block36 : slots 19 43 1 [(41,1,false)] 3874128993 7452732672 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block37 : slots 19 43 1 [(41,1,false)] 143342772741 275756405760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 19 43 1 [(41,1,false)] 5303682591417 10202992310016 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block39 : slots 19 43 1 [(41,1,false)] 196236255882429 377510720767488 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 19 43 1 [(41,1,false)] 7260741467649873 13967896673693952 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 19 43 1 [(37,1,false),(41,1,false)] 2829897 5296896 = true := by
  rw [slots]
  refine next_exp block30 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block42 : slots 19 43 1 [(41,1,false)] 3245891859 6246033552 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 19 43 1 [(41,1,false)] 120097998783 231267610728 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 19 43 1 [(41,1,false)] 4443625954971 8557065966240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block45 : slots 19 43 1 [(41,1,false)] 164414160333927 316611605120184 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block46 : slots 19 43 1 [(41,1,false)] 6083323932355299 11714629553816112 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 19 43 1 [(37,1,false),(41,1,false)] 87726807 164369304 = true := by
  rw [slots]
  refine next_exp block42 ?_
  refine next_exp block43 ?_
  refine next_exp block44 ?_
  refine next_exp block45 ?_
  refine next_exp block46 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block47 : slots 19 43 1 [(37,1,false),(41,1,false)] 2719531017 5095613952 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block48 : slots 19 43 1 [(37,1,false),(41,1,false)] 84305461527 157964198040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 19 43 1 [(37,1,false),(41,1,false)] 2613469307337 4896890304768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block50 : slots 19 43 1 [(37,1,false),(41,1,false)] 81017548527447 151803599613336 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block51 : slots 19 43 1 [(37,1,false),(41,1,false)] 2511544004350857 4705911588178944 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 91287 165528 = true := by
  rw [slots]
  refine next_exp block29 ?_
  refine next_exp block41 ?_
  refine next_exp block47 ?_
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  refine next_exp block50 ?_
  refine next_exp block51 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block55 : slots 19 43 1 [] 98737936227 194790701952 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block56 : slots 19 43 1 [] 4048255385307 7991056653888 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block57 : slots 19 43 1 [] 165978470797587 327637960683264 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block58 : slots 19 43 1 [] 6805117302701067 13433161025887680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block54 : slots 19 43 1 [(41,1,false)] 2408242347 4637873856 = true := by
  rw [slots]
  refine next_exp block55 ?_
  refine next_exp block56 ?_
  refine next_exp block57 ?_
  refine next_exp block58 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block59 : slots 19 43 1 [(41,1,false)] 89104966839 171723381984 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block60 : slots 19 43 1 [(41,1,false)] 3296883773043 6353887182720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block61 : slots 19 43 1 [(41,1,false)] 121984699602591 235093947809952 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block62 : slots 19 43 1 [(41,1,false)] 4513433885295867 8698476191017536 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block53 : slots 19 43 1 [(37,1,false),(41,1,false)] 65087631 122049312 = true := by
  rw [slots]
  refine next_exp block54 ?_
  refine next_exp block59 ?_
  refine next_exp block60 ?_
  refine next_exp block61 ?_
  refine next_exp block62 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block63 : slots 19 43 1 [(37,1,false),(41,1,false)] 2017716561 3787342713 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block64 : slots 19 43 1 [(37,1,false),(41,1,false)] 62549213391 117411438144 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block65 : slots 19 43 1 [(37,1,false),(41,1,false)] 1939025615121 3639758396505 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block66 : slots 19 43 1 [(37,1,false),(41,1,false)] 60109794068751 112832514105696 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block67 : slots 19 43 1 [(37,1,false),(41,1,false)] 1863403616131281 3497807941090617 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block52 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 2099601 3814041 = true := by
  rw [slots]
  refine next_exp block53 ?_
  refine next_exp block63 ?_
  refine next_exp block64 ?_
  refine next_exp block65 ?_
  refine next_exp block66 ?_
  refine next_exp block67 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block68 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 48290823 87729840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block69 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 1110688929 2017793217 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block70 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 25545845367 46409250888 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block71 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 587554443441 1067412777321 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block72 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 13513752199143 24550493885280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block73 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 310816300580289 564661359368337 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block74 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 7148774913346647 12987211265478648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 43 1 [(23,1,false),(31,1,false),(37,1,false),(41,1,false)] 3969 6897 = true := by
  rw [slots]
  refine next_exp block28 ?_
  refine next_exp block52 ?_
  refine next_exp block68 ?_
  refine next_exp block69 ?_
  refine next_exp block70 ?_
  refine next_exp block71 ?_
  refine next_exp block72 ?_
  refine next_exp block73 ?_
  refine next_exp block74 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block79 : slots 19 43 1 [] 30050676243 59325235200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block80 : slots 19 43 1 [] 1232077725963 2433747148800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block81 : slots 19 43 1 [] 50515186764483 99785045606400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block82 : slots 19 43 1 [] 2071122657343803 4091188282368000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block78 : slots 19 43 1 [(41,1,false)] 732943323 1412505600 = true := by
  rw [slots]
  refine next_exp block79 ?_
  refine next_exp block80 ?_
  refine next_exp block81 ?_
  refine next_exp block82 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block83 : slots 19 43 1 [(41,1,false)] 27118902951 52299878400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block84 : slots 19 43 1 [(41,1,false)] 1003399409187 1935132672000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block85 : slots 19 43 1 [(41,1,false)] 37125778139919 71599946035200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block86 : slots 19 43 1 [(41,1,false)] 1373653791177003 2649198040473600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block77 : slots 19 43 1 [(37,1,false),(41,1,false)] 19809279 37171200 = true := by
  rw [slots]
  refine next_exp block78 ?_
  refine next_exp block83 ?_
  refine next_exp block84 ?_
  refine next_exp block85 ?_
  refine next_exp block86 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block87 : slots 19 43 1 [(37,1,false),(41,1,false)] 614087649 1153468800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block88 : slots 19 43 1 [(37,1,false),(41,1,false)] 19036717119 35758694400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block89 : slots 19 43 1 [(37,1,false),(41,1,false)] 590138230689 1108520688000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block90 : slots 19 43 1 [(37,1,false),(41,1,false)] 18294285151359 34364142489600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block91 : slots 19 43 1 [(37,1,false),(41,1,false)] 567122839692129 1065288418339200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block76 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 639009 1161600 = true := by
  rw [slots]
  refine next_exp block77 ?_
  refine next_exp block87 ?_
  refine next_exp block88 ?_
  refine next_exp block89 ?_
  refine next_exp block90 ?_
  refine next_exp block91 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block94 : slots 19 43 1 [(41,1,false)] 16857696429 32546483200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block95 : slots 19 43 1 [(41,1,false)] 623734767873 1205076364800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block96 : slots 19 43 1 [(41,1,false)] 23078186411301 44588681984000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block97 : slots 19 43 1 [(41,1,false)] 853892897218137 1649782089894400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block93 : slots 19 43 1 [(37,1,false),(41,1,false)] 455613417 856486400 = true := by
  rw [slots]
  refine next_exp block94 ?_
  refine next_exp block95 ?_
  refine next_exp block96 ?_
  refine next_exp block97 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block98 : slots 19 43 1 [(37,1,false),(41,1,false)] 14124015927 26577843600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block99 : slots 19 43 1 [(37,1,false),(41,1,false)] 437844493737 823939916800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block100 : slots 19 43 1 [(37,1,false),(41,1,false)] 13573179305847 25542164186000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block101 : slots 19 43 1 [(37,1,false),(41,1,false)] 420768558481257 791807116531200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block92 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 14697207 26765200 = true := by
  rw [slots]
  refine next_exp block93 ?_
  refine next_exp block98 ?_
  refine next_exp block99 ?_
  refine next_exp block100 ?_
  refine next_exp block101 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block102 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 338035761 615648000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block103 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 7774822503 14159952400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block104 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 178820917569 325678953600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block105 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 4112881104087 7490615981200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block106 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 94596265394001 172284167616000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block107 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 2175714104062023 3962535855216400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block75 : slots 19 43 1 [(23,1,false),(31,1,false),(37,1,false),(41,1,false)] 27783 48400 = true := by
  rw [slots]
  refine next_exp block76 ?_
  refine next_exp block92 ?_
  refine next_exp block102 ?_
  refine next_exp block103 ?_
  refine next_exp block104 ?_
  refine next_exp block105 ?_
  refine next_exp block106 ?_
  refine next_exp block107 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block112 : slots 19 43 1 [] 210354733701 415424959488 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block113 : slots 19 43 1 [] 8624544081741 17042314409472 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block114 : slots 19 43 1 [] 353606307351381 698744781858816 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block111 : slots 19 43 1 [(41,1,false)] 5130603261 9891070464 = true := by
  rw [slots]
  refine next_exp block112 ?_
  refine next_exp block113 ?_
  refine next_exp block114 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block115 : slots 19 43 1 [(41,1,false)] 189832320657 366229898496 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block116 : slots 19 43 1 [(41,1,false)] 7023795864309 13550766535680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block117 : slots 19 43 1 [(41,1,false)] 259880446979433 501378622111488 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block118 : slots 19 43 1 [(41,1,false)] 9615576538239021 18551009278416384 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block110 : slots 19 43 1 [(37,1,false),(41,1,false)] 138664953 260291328 = true := by
  rw [slots]
  refine next_exp block111 ?_
  refine next_exp block115 ?_
  refine next_exp block116 ?_
  refine next_exp block117 ?_
  refine next_exp block118 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block119 : slots 19 43 1 [(37,1,false),(41,1,false)] 4298613543 8077165272 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block120 : slots 19 43 1 [(37,1,false),(41,1,false)] 133257019833 250400257536 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block121 : slots 19 43 1 [(37,1,false),(41,1,false)] 4130967614823 7762416117720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block122 : slots 19 43 1 [(37,1,false),(41,1,false)] 128059996059513 240634907783424 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block123 : slots 19 43 1 [(37,1,false),(41,1,false)] 3969859877844903 7459682149420248 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block109 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 4473063 8134104 = true := by
  rw [slots]
  refine next_exp block110 ?_
  refine next_exp block119 ?_
  refine next_exp block120 ?_
  refine next_exp block121 ?_
  refine next_exp block122 ?_
  refine next_exp block123 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block124 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 102880449 187423313 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block125 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 2366250327 4311075120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block126 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 54423757521 99155066681 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block127 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 1251746422983 2280566872584 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block128 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 28790167728609 52453038408353 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block129 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 662173857758007 1206419883731040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block108 : slots 19 43 1 [(23,1,false),(31,1,false),(37,1,false),(41,1,false)] 194481 338921 = true := by
  rw [slots]
  refine next_exp block109 ?_
  refine next_exp block124 ?_
  refine next_exp block125 ?_
  refine next_exp block126 ?_
  refine next_exp block127 ?_
  refine next_exp block128 ?_
  refine next_exp block129 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block131 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 31311441 56941632 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block132 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 720163143 1312030104 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block133 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 16563752289 30179064960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block134 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 380966302647 694120866648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block135 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 8762224960881 15964782305472 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block136 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 201531174100263 367189995398424 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block137 : slots 19 43 1 [(31,1,false),(37,1,false),(41,1,false)] 4635217004306049 8445369896536320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block130 : slots 19 43 1 [(23,1,false),(31,1,false),(37,1,false),(41,1,false)] 1361367 2372568 = true := by
  rw [slots]
  refine next_exp block131 ?_
  refine next_exp block132 ?_
  refine next_exp block133 ?_
  refine next_exp block134 ?_
  refine next_exp block135 ?_
  refine next_exp block136 ?_
  refine next_exp block137 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block138 : slots 19 43 1 [(23,1,false),(31,1,false),(37,1,false),(41,1,false)] 9529569 16608097 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block139 : slots 19 43 1 [(23,1,false),(31,1,false),(37,1,false),(41,1,false)] 66706983 116256800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block140 : slots 19 43 1 [(23,1,false),(31,1,false),(37,1,false),(41,1,false)] 466948881 813797721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block141 : slots 19 43 1 [(23,1,false),(31,1,false),(37,1,false),(41,1,false)] 3268642167 5696584168 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block142 : slots 19 43 1 [(23,1,false),(31,1,false),(37,1,false),(41,1,false)] 22880495169 39876089297 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block143 : slots 19 43 1 [(23,1,false),(31,1,false),(37,1,false),(41,1,false)] 160163466183 279132625200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block144 : slots 19 43 1 [(23,1,false),(31,1,false),(37,1,false),(41,1,false)] 1121144263281 1953928376521 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block145 : slots 19 43 1 [(23,1,false),(31,1,false),(37,1,false),(41,1,false)] 7848009842967 13677498635768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block146 : slots 19 43 1 [(23,1,false),(31,1,false),(37,1,false),(41,1,false)] 54936068900769 95742490450497 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block147 : slots 19 43 1 [(23,1,false),(31,1,false),(37,1,false),(41,1,false)] 384552482305383 670197433153600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block148 : slots 19 43 1 [(23,1,false),(31,1,false),(37,1,false),(41,1,false)] 2691867376137681 4691382032075321 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 43 1 [(7,1,false),(23,1,false),(31,1,false),(37,1,false),(41,1,false)] 81 121 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block27 ?_
  refine next_exp block75 ?_
  refine next_exp block108 ?_
  refine next_exp block130 ?_
  refine next_exp block138 ?_
  refine next_exp block139 ?_
  refine next_exp block140 ?_
  refine next_exp block141 ?_
  refine next_exp block142 ?_
  refine next_exp block143 ?_
  refine next_exp block144 ?_
  refine next_exp block145 ?_
  refine next_exp block146 ?_
  refine next_exp block147 ?_
  refine next_exp block148 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all618 : slots 19 43 1 [(3,4,true),(7,1,false),(23,1,false),(31,1,false),(37,1,false),(41,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,4,true),(7,1,false),(23,1,false),(31,1,false),(37,1,false),(41,1,false)] 43 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 43 ys := hy
  let X := 1 * (3:ℕ)^4 * (7:ℕ)^t1 * (23:ℕ)^t2 * (31:ℕ)^t3 * (37:ℕ)^t4 * (41:ℕ)^t5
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
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (23:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=4) (e:=4) (by decide) all618 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=23) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=31) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=37) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=41) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 4
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 23 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 31 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 37 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=31) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 41 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp5 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=37) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 43 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=23) t2 hx (by decide) (by omega))).mul_left (cp (p:=31) t3 hx (by decide) (by omega))).mul_left (cp (p:=37) t4 hx (by decide) (by omega))).mul_left (cp (p:=41) t5 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 613279107) res7 (by decide : 0 < (613279107:ℕ)) (by decide +kernel) (t1-1)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 23) dm1 res23 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 31) dm2 res31 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 37) dm3 res37 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 41) dm4 res41 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 7 1 t1 le1,factor 23 1 t2 le2,factor 31 1 t3 le3,factor 37 1 t4 le4,factor 41 1 t5 le5]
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
def middle : List ℕ := [27, 31, 37, 43, 63, 69, 81, 93, 111, 129, 161, 189, 207, 217, 259, 279, 301, 333, 387, 483, 567, 621, 651, 713, 777, 837, 851, 903, 989, 999, 1147, 1161, 1333, 1449, 1591, 1863, 1953, 2139, 2331, 2511, 2553, 2709, 2967, 2997, 3441, 3483, 3999, 4347, 4773, 4991, 5859, 5957, 6417, 6923, 6993, 7659, 8029, 8127, 8901, 9331, 10323, 11137, 11997, 13041, 14319, 14973, 17577, 17871, 19251, 20769, 20979, 22977, 24087, 24381, 26381, 26703, 27993, 30659, 30969, 33411, 35991, 36593, 42957, 44919, 49321, 53613, 57753, 62307, 68931, 72261, 79143, 80109, 83979, 91977, 92907, 100233, 107973, 109779, 128871, 134757, 147963, 160839, 184667, 186921, 214613, 216783, 237429, 251937, 256151, 275931, 300699, 329337, 345247, 404271, 443889, 482517, 554001, 560763, 643839, 650349, 712287, 755811, 768453, 827793, 902097, 988011, 1035741, 1134383, 1331667, 1662003, 1931517, 2136861, 2305359, 2483379, 2964033, 3107223, 3403149, 3995001, 4986009, 5794551, 6916077, 7940681, 9321669, 10209447, 14958027, 17383653, 20748231, 23822043, 27965007, 30628341, 71466129, 91885023, 214398387]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 643195161 :=
  checked small middle 19 (643195161/2) 27 643195161 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 643195161 7 13 :=
  rep_checked 643195161 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res23 : Rep 643195161 23 41 :=
  rep_checked 643195161 23 41 [1, 3, 7, 9, 21] (fun i => ([0, 1, 25, 3, 4, 28, 29, 7, 8, 9, 10, 11, 12, 13, 37, 38, 16, 17, 41, 19, 20, 21, 22] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 643195161 31 49 :=
  rep_checked 643195161 31 49 [1, 3, 7, 9, 21, 23, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 45, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res37 : Rep 643195161 37 55 :=
  rep_checked 643195161 37 55 [1, 3, 7, 9, 21, 23] (fun i => ([0, 1, 39, 3, 4, 42, 43, 7, 8, 9, 10, 11, 12, 13, 51, 52, 16, 17, 55, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res43 : Rep 643195161 43 61 :=
  rep_checked 643195161 43 61 [1, 3, 7, 9, 21, 23, 27] (fun i => ([0, 1, 45, 3, 4, 48, 49, 7, 8, 9, 10, 11, 12, 13, 57, 58, 16, 17, 61, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 45 1 [(37,1,false),(43,1,false)] 404271 743424 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 45 1 [(37,1,false),(43,1,false)] 12532401 23069376 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 45 1 [(37,1,false),(43,1,false)] 388504431 715173888 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 19 45 1 [(37,1,false),(43,1,false)] 12043637361 22170413760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 19 45 1 [(37,1,false),(43,1,false)] 373352758191 687282849792 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 19 45 1 [(37,1,false),(43,1,false)] 11573935503921 21305768366784 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 19 45 1 [(37,1,false),(43,1,false)] 358792000621551 660478819393536 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 13041 23232 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block5 ?_
  refine next_exp block6 ?_
  refine next_exp block7 ?_
  refine next_exp block8 ?_
  refine next_exp block9 ?_
  refine next_exp block10 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block11 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 299943 535304 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 6898689 12312960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 158669847 283199048 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 3649406481 6513579072 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 83936349063 149812319624 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 1930536028449 3445683352320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 44402328654327 79250717104328 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 1021253559049521 1822766493400512 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 45 1 [(23,1,false),(31,1,false),(37,1,false),(43,1,false)] 567 968 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block11 ?_
  refine next_exp block12 ?_
  refine next_exp block13 ?_
  refine next_exp block14 ?_
  refine next_exp block15 ?_
  refine next_exp block16 ?_
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 45 1 [] 4502366127 8856410112 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 19 45 1 [] 193601743461 381026916864 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 19 45 1 [] 8324874968823 16384358707200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block26 : slots 19 45 1 [] 357969623659389 704527625691648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 19 45 1 [(43,1,false)] 104706189 201282048 = true := by
  rw [slots]
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  refine next_exp block25 ?_
  refine next_exp block26 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 45 1 [(43,1,false)] 3874128993 7452732672 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 19 45 1 [(43,1,false)] 143342772741 275756405760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 19 45 1 [(43,1,false)] 5303682591417 10202992310016 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 19 45 1 [(43,1,false)] 196236255882429 377510720767488 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 19 45 1 [(43,1,false)] 7260741467649873 13967896673693952 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block21 : slots 19 45 1 [(37,1,false),(43,1,false)] 2829897 5296896 = true := by
  rw [slots]
  refine next_exp block22 ?_
  refine next_exp block27 ?_
  refine next_exp block28 ?_
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block33 : slots 19 45 1 [(43,1,false)] 3245891859 6246033552 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 19 45 1 [(43,1,false)] 120097998783 231267610728 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 19 45 1 [(43,1,false)] 4443625954971 8557065966240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block36 : slots 19 45 1 [(43,1,false)] 164414160333927 316611605120184 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block37 : slots 19 45 1 [(43,1,false)] 6083323932355299 11714629553816112 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 19 45 1 [(37,1,false),(43,1,false)] 87726807 164369304 = true := by
  rw [slots]
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block38 : slots 19 45 1 [(37,1,false),(43,1,false)] 2719531017 5095613952 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block39 : slots 19 45 1 [(37,1,false),(43,1,false)] 84305461527 157964198040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 19 45 1 [(37,1,false),(43,1,false)] 2613469307337 4896890304768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 19 45 1 [(37,1,false),(43,1,false)] 81017548527447 151803599613336 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 19 45 1 [(37,1,false),(43,1,false)] 2511544004350857 4705911588178944 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 91287 165528 = true := by
  rw [slots]
  refine next_exp block21 ?_
  refine next_exp block32 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  refine next_exp block41 ?_
  refine next_exp block42 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block45 : slots 19 45 1 [(43,1,false)] 2408242347 4637873856 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block46 : slots 19 45 1 [(43,1,false)] 89104966839 171723381984 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block47 : slots 19 45 1 [(43,1,false)] 3296883773043 6353887182720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block48 : slots 19 45 1 [(43,1,false)] 121984699602591 235093947809952 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 19 45 1 [(43,1,false)] 4513433885295867 8698476191017536 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 19 45 1 [(37,1,false),(43,1,false)] 65087631 122049312 = true := by
  rw [slots]
  refine next_exp block45 ?_
  refine next_exp block46 ?_
  refine next_exp block47 ?_
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block50 : slots 19 45 1 [(37,1,false),(43,1,false)] 2017716561 3787342713 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block51 : slots 19 45 1 [(37,1,false),(43,1,false)] 62549213391 117411438144 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block52 : slots 19 45 1 [(37,1,false),(43,1,false)] 1939025615121 3639758396505 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block53 : slots 19 45 1 [(37,1,false),(43,1,false)] 60109794068751 112832514105696 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block54 : slots 19 45 1 [(37,1,false),(43,1,false)] 1863403616131281 3497807941090617 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 2099601 3814041 = true := by
  rw [slots]
  refine next_exp block44 ?_
  refine next_exp block50 ?_
  refine next_exp block51 ?_
  refine next_exp block52 ?_
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block55 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 48290823 87729840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block56 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 1110688929 2017793217 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block57 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 25545845367 46409250888 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block58 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 587554443441 1067412777321 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block59 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 13513752199143 24550493885280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block60 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 310816300580289 564661359368337 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block61 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 7148774913346647 12987211265478648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block19 : slots 19 45 1 [(23,1,false),(31,1,false),(37,1,false),(43,1,false)] 3969 6897 = true := by
  rw [slots]
  refine next_exp block20 ?_
  refine next_exp block43 ?_
  refine next_exp block55 ?_
  refine next_exp block56 ?_
  refine next_exp block57 ?_
  refine next_exp block58 ?_
  refine next_exp block59 ?_
  refine next_exp block60 ?_
  refine next_exp block61 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row67 : screen (nextPrime 19 0 31516562889 62150246400) 45 92 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row68 : screen (nextPrime 19 0 31516562889 62150246400) 137 78 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block66 : slots 19 45 1 [] 31516562889 62150246400 = true := by
  rw [slots]
  exact many_cert (L:=214) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=92) (n:=78) row67 row68)

set_option maxHeartbeats 6400000 in
lemma block69 : slots 19 45 1 [] 1355212204227 2673873100800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block70 : slots 19 45 1 [] 58274124781761 114977955840000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block71 : slots 19 45 1 [] 2505787365615723 4944053513625600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block65 : slots 19 45 1 [(43,1,false)] 732943323 1412505600 = true := by
  rw [slots]
  refine next_exp block66 ?_
  refine next_exp block69 ?_
  refine next_exp block70 ?_
  refine next_exp block71 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block72 : slots 19 45 1 [(43,1,false)] 27118902951 52299878400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block73 : slots 19 45 1 [(43,1,false)] 1003399409187 1935132672000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block74 : slots 19 45 1 [(43,1,false)] 37125778139919 71599946035200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block75 : slots 19 45 1 [(43,1,false)] 1373653791177003 2649198040473600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block64 : slots 19 45 1 [(37,1,false),(43,1,false)] 19809279 37171200 = true := by
  rw [slots]
  refine next_exp block65 ?_
  refine next_exp block72 ?_
  refine next_exp block73 ?_
  refine next_exp block74 ?_
  refine next_exp block75 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block76 : slots 19 45 1 [(37,1,false),(43,1,false)] 614087649 1153468800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block77 : slots 19 45 1 [(37,1,false),(43,1,false)] 19036717119 35758694400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block78 : slots 19 45 1 [(37,1,false),(43,1,false)] 590138230689 1108520688000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block79 : slots 19 45 1 [(37,1,false),(43,1,false)] 18294285151359 34364142489600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block80 : slots 19 45 1 [(37,1,false),(43,1,false)] 567122839692129 1065288418339200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block63 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 639009 1161600 = true := by
  rw [slots]
  refine next_exp block64 ?_
  refine next_exp block76 ?_
  refine next_exp block77 ?_
  refine next_exp block78 ?_
  refine next_exp block79 ?_
  refine next_exp block80 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block82 : slots 19 45 1 [(37,1,false),(43,1,false)] 455613417 856486400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block83 : slots 19 45 1 [(37,1,false),(43,1,false)] 14124015927 26577843600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block84 : slots 19 45 1 [(37,1,false),(43,1,false)] 437844493737 823939916800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block85 : slots 19 45 1 [(37,1,false),(43,1,false)] 13573179305847 25542164186000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block86 : slots 19 45 1 [(37,1,false),(43,1,false)] 420768558481257 791807116531200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block81 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 14697207 26765200 = true := by
  rw [slots]
  refine next_exp block82 ?_
  refine next_exp block83 ?_
  refine next_exp block84 ?_
  refine next_exp block85 ?_
  refine next_exp block86 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block87 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 338035761 615648000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block88 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 7774822503 14159952400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block89 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 178820917569 325678953600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block90 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 4112881104087 7490615981200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block91 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 94596265394001 172284167616000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block92 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 2175714104062023 3962535855216400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block62 : slots 19 45 1 [(23,1,false),(31,1,false),(37,1,false),(43,1,false)] 27783 48400 = true := by
  rw [slots]
  refine next_exp block63 ?_
  refine next_exp block81 ?_
  refine next_exp block87 ?_
  refine next_exp block88 ?_
  refine next_exp block89 ?_
  refine next_exp block90 ?_
  refine next_exp block91 ?_
  refine next_exp block92 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block96 : slots 19 45 1 [(43,1,false)] 5130603261 9891070464 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block97 : slots 19 45 1 [(43,1,false)] 189832320657 366229898496 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block98 : slots 19 45 1 [(43,1,false)] 7023795864309 13550766535680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block99 : slots 19 45 1 [(43,1,false)] 259880446979433 501378622111488 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block100 : slots 19 45 1 [(43,1,false)] 9615576538239021 18551009278416384 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block95 : slots 19 45 1 [(37,1,false),(43,1,false)] 138664953 260291328 = true := by
  rw [slots]
  refine next_exp block96 ?_
  refine next_exp block97 ?_
  refine next_exp block98 ?_
  refine next_exp block99 ?_
  refine next_exp block100 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block101 : slots 19 45 1 [(37,1,false),(43,1,false)] 4298613543 8077165272 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block102 : slots 19 45 1 [(37,1,false),(43,1,false)] 133257019833 250400257536 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block103 : slots 19 45 1 [(37,1,false),(43,1,false)] 4130967614823 7762416117720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block104 : slots 19 45 1 [(37,1,false),(43,1,false)] 128059996059513 240634907783424 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block105 : slots 19 45 1 [(37,1,false),(43,1,false)] 3969859877844903 7459682149420248 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block94 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 4473063 8134104 = true := by
  rw [slots]
  refine next_exp block95 ?_
  refine next_exp block101 ?_
  refine next_exp block102 ?_
  refine next_exp block103 ?_
  refine next_exp block104 ?_
  refine next_exp block105 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block106 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 102880449 187423313 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block107 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 2366250327 4311075120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block108 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 54423757521 99155066681 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block109 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 1251746422983 2280566872584 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block110 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 28790167728609 52453038408353 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block111 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 662173857758007 1206419883731040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block93 : slots 19 45 1 [(23,1,false),(31,1,false),(37,1,false),(43,1,false)] 194481 338921 = true := by
  rw [slots]
  refine next_exp block94 ?_
  refine next_exp block106 ?_
  refine next_exp block107 ?_
  refine next_exp block108 ?_
  refine next_exp block109 ?_
  refine next_exp block110 ?_
  refine next_exp block111 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block113 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 31311441 56941632 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block114 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 720163143 1312030104 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block115 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 16563752289 30179064960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block116 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 380966302647 694120866648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block117 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 8762224960881 15964782305472 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block118 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 201531174100263 367189995398424 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block119 : slots 19 45 1 [(31,1,false),(37,1,false),(43,1,false)] 4635217004306049 8445369896536320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block112 : slots 19 45 1 [(23,1,false),(31,1,false),(37,1,false),(43,1,false)] 1361367 2372568 = true := by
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
lemma block120 : slots 19 45 1 [(23,1,false),(31,1,false),(37,1,false),(43,1,false)] 9529569 16608097 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block121 : slots 19 45 1 [(23,1,false),(31,1,false),(37,1,false),(43,1,false)] 66706983 116256800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block122 : slots 19 45 1 [(23,1,false),(31,1,false),(37,1,false),(43,1,false)] 466948881 813797721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block123 : slots 19 45 1 [(23,1,false),(31,1,false),(37,1,false),(43,1,false)] 3268642167 5696584168 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block124 : slots 19 45 1 [(23,1,false),(31,1,false),(37,1,false),(43,1,false)] 22880495169 39876089297 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block125 : slots 19 45 1 [(23,1,false),(31,1,false),(37,1,false),(43,1,false)] 160163466183 279132625200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block126 : slots 19 45 1 [(23,1,false),(31,1,false),(37,1,false),(43,1,false)] 1121144263281 1953928376521 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block127 : slots 19 45 1 [(23,1,false),(31,1,false),(37,1,false),(43,1,false)] 7848009842967 13677498635768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block128 : slots 19 45 1 [(23,1,false),(31,1,false),(37,1,false),(43,1,false)] 54936068900769 95742490450497 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block129 : slots 19 45 1 [(23,1,false),(31,1,false),(37,1,false),(43,1,false)] 384552482305383 670197433153600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block130 : slots 19 45 1 [(23,1,false),(31,1,false),(37,1,false),(43,1,false)] 2691867376137681 4691382032075321 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 45 1 [(7,1,false),(23,1,false),(31,1,false),(37,1,false),(43,1,false)] 81 121 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block19 ?_
  refine next_exp block62 ?_
  refine next_exp block93 ?_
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
lemma all618 : slots 19 45 1 [(3,4,true),(7,1,false),(23,1,false),(31,1,false),(37,1,false),(43,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,4,true),(7,1,false),(23,1,false),(31,1,false),(37,1,false),(43,1,false)] 45 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 45 ys := hy
  let X := 1 * (3:ℕ)^4 * (7:ℕ)^t1 * (23:ℕ)^t2 * (31:ℕ)^t3 * (37:ℕ)^t4 * (43:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(45^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (43:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (37:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (23:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=4) (e:=4) (by decide) all618 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=23) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=31) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=37) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=43) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 4
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 23 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 31 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 37 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=31) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 43 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp5 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=37) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 45 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=23) t2 hx (by decide) (by omega))).mul_left (cp (p:=31) t3 hx (by decide) (by omega))).mul_left (cp (p:=37) t4 hx (by decide) (by omega))).mul_left (cp (p:=43) t5 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 643195161) res7 (by decide : 0 < (643195161:ℕ)) (by decide +kernel) (t1-1)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 23) dm1 res23 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 31) dm2 res31 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 37) dm3 res37 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 43) dm4 res43 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 7 1 t1 le1,factor 23 1 t2 le2,factor 31 1 t3 le3,factor 37 1 t4 le4,factor 43 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 45) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part1

end FillExcess

open FillExcess

set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  change (Close [(3,4,true),(7,1,false),(23,1,false),(31,1,false)] 39 5 ∧
    Close [(3,4,true),(7,1,false),(23,1,false),(31,1,false),(37,1,false)] 45 4) → Close [(3,4,true),(7,1,false),(23,1,false),(31,1,false)] 33 5
  rintro ⟨h0,h1⟩
  exact (noPrime (K:=33) (L:=37) (by decide +kernel) (firstCut (p:=37) (r:=4) (D:=[(3,4,true),(7,1,false),(23,1,false),(31,1,false)]) (by decide) (noPrime (K:=39) (L:=41) (by decide +kernel) (firstCut (p:=41) (r:=3) (D:=[(3,4,true),(7,1,false),(23,1,false),(31,1,false),(37,1,false)]) (by decide) Part0.result (firstCut (p:=43) (r:=3) (D:=[(3,4,true),(7,1,false),(23,1,false),(31,1,false),(37,1,false)]) (by decide) Part1.result h1))) h0))
