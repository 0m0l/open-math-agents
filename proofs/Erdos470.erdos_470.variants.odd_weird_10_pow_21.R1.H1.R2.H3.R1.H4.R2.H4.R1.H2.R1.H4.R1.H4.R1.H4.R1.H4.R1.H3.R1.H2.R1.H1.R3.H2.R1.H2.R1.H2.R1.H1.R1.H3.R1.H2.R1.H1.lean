import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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

def small : List ℕ := [1, 3, 7, 9, 19, 21, 27, 29]
def middle : List ℕ := [43, 49, 57, 63, 81, 87, 129, 133, 147, 171, 189, 203, 261, 301, 387, 399, 441, 513, 551, 567, 609, 783, 817, 903, 931, 1161, 1197, 1247, 1323, 1421, 1539, 1653, 1827, 2107, 2349, 2451, 2709, 2793, 3483, 3591, 3741, 3857, 3969, 4263, 4959, 5481, 5719, 6321, 7353, 8127, 8379, 8729, 10773, 11223, 11571, 12789, 14877, 16443, 17157, 18963, 22059, 23693, 24381, 25137, 26187, 26999, 33669, 34713, 38367, 40033, 44631, 51471, 56889, 61103, 66177, 71079, 75411, 78561, 80997, 101007, 104139, 115101, 120099, 154413, 165851, 170667, 183309, 213237, 235683, 242991, 312417, 360297, 463239, 497553, 549927, 639711, 707049, 728973, 1080891, 1160957, 1492659, 1649781, 1919133, 2186919, 3242673, 3482871, 4477977, 4949343, 10448613, 13433931, 31345839]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 94037517 :=
  checked small middle 19 (94037517/2) 79 94037517 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 94037517 7 13 :=
  rep_checked 94037517 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 94037517 19 37 :=
  rep_checked 94037517 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 94037517 29 47 :=
  rep_checked 94037517 29 47 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res43 : Rep 94037517 43 61 :=
  rep_checked 94037517 43 61 [1, 3, 7, 9, 19, 21, 27, 29] (fun i => ([0, 1, 45, 3, 4, 48, 49, 7, 8, 9, 10, 11, 12, 13, 57, 58, 16, 17, 61, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma row6 : screen (nextPrime 19 1 94037517 182080800) 49 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row7 : screen (nextPrime 19 0 4983988401 9832363200) 55 52 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row8 : screen (nextPrime 19 0 4983988401 9832363200) 107 114 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row9 : scan 19 1 55 4983988401 9832363200 = true := by
  exact many_cert (L:=220) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=52) (n:=114) row7 row8)

set_option maxHeartbeats 6400000 in
lemma row10 : scan 19 1 55 264151385253 521297330400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row11 : scan 19 1 55 14000023418409 27628940592000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row12 : scan 19 1 55 742001241175677 1464334033456800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row13 : nextPrime 19 1 94037517 182080800 53 = true := by
  unfold nextPrime
  refine next_exp row9 ?_
  refine next_exp row10 ?_
  refine next_exp row11 ?_
  refine next_exp row12 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row14 : screen (nextPrime 19 1 94037517 182080800) 53 1 = true := by
  exact window_one row13

set_option maxHeartbeats 6400000 in
lemma row15 : screen (nextPrime 19 1 94037517 182080800) 54 5 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row16 : scan 19 1 61 5548213503 10924848000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row17 : scan 19 1 61 327344596677 644748112800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row18 : scan 19 1 61 19313331203943 38040320736000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row19 : scan 19 1 61 1139486541032637 2244379105504800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row20 : nextPrime 19 1 94037517 182080800 59 = true := by
  unfold nextPrime
  refine next_exp row16 ?_
  refine next_exp row17 ?_
  refine next_exp row18 ?_
  refine next_exp row19 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row21 : screen (nextPrime 19 1 94037517 182080800) 59 1 = true := by
  exact window_one row20

set_option maxHeartbeats 6400000 in
lemma row22 : screen (nextPrime 19 1 94037517 182080800) 60 1 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row23 : scan 19 1 63 5736288537 11289009600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row24 : scan 19 1 63 349913600757 688811666400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row25 : scan 19 1 63 21344729646177 42017693731200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row26 : scan 19 1 63 1302028508416797 2563079499684000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row27 : nextPrime 19 1 94037517 182080800 61 = true := by
  unfold nextPrime
  refine next_exp row23 ?_
  refine next_exp row24 ?_
  refine next_exp row25 ?_
  refine next_exp row26 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row28 : screen (nextPrime 19 1 94037517 182080800) 61 1 = true := by
  exact window_one row27

set_option maxHeartbeats 6400000 in
lemma row29 : screen (nextPrime 19 1 94037517 182080800) 62 9 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row30 : screen (nextPrime 19 1 94037517 182080800) 71 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row31 : screen (nextPrime 19 1 94037517 182080800) 79 47 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 49 2 [] 94037517 182080800 = true := by
  rw [slots]
  exact many_cert (L:=125) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=11) (n:=66) (window_cat (m:=5) (n:=6) (window_cat (m:=4) (n:=1) row6 row14) (window_cat (m:=5) (n:=1) row15 row21)) (window_cat (m:=2) (n:=64) (window_cat (m:=1) (n:=1) row22 row28) (window_cat (m:=9) (n:=55) row29 (window_cat (m:=8) (n:=47) row30 row31))))

set_option maxHeartbeats 6400000 in
lemma row33 : screen (nextPrime 19 1 4043613231 7833612600) 49 10 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row34 : screen (nextPrime 19 1 4043613231 7833612600) 59 2 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row35 : screen (nextPrime 19 1 4043613231 7833612600) 61 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row36 : screen (nextPrime 19 1 4043613231 7833612600) 67 16 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row37 : screen (nextPrime 19 1 4043613231 7833612600) 83 45 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 19 49 2 [] 4043613231 7833612600 = true := by
  rw [slots]
  exact many_cert (L:=127) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=12) (n:=67) (window_cat (m:=10) (n:=2) row33 row34) (window_cat (m:=6) (n:=61) row35 (window_cat (m:=16) (n:=45) row36 row37)))

set_option maxHeartbeats 6400000 in
lemma row39 : screen (nextPrime 19 1 173875368933 336849480000) 49 24 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row40 : screen (nextPrime 19 1 173875368933 336849480000) 73 55 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 19 49 2 [] 173875368933 336849480000 = true := by
  rw [slots]
  exact many_cert (L:=127) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=24) (n:=55) row39 row40)

set_option maxHeartbeats 6400000 in
lemma block41 : slots 19 49 2 [] 7476640864119 14484531778200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 49 2 [(43,1,false)] 2186919 4138200 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block32 ?_
  refine next_exp block38 ?_
  refine next_exp block41 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row44 : screen (nextPrime 19 1 2727087993 5286412560) 49 10 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row45 : screen (nextPrime 19 1 2727087993 5286412560) 59 2 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row46 : screen (nextPrime 19 1 2727087993 5286412560) 61 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row47 : screen (nextPrime 19 1 2727087993 5286412560) 67 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row48 : screen (nextPrime 19 1 2727087993 5286412560) 73 58 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 19 49 2 [] 2727087993 5286412560 = true := by
  rw [slots]
  exact many_cert (L:=130) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=12) (n:=70) (window_cat (m:=10) (n:=2) row44 row45) (window_cat (m:=6) (n:=64) row46 (window_cat (m:=6) (n:=58) row47 row48)))

set_option maxHeartbeats 6400000 in
lemma row50 : screen (nextPrime 19 1 117264783699 227435885820) 49 18 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row51 : screen (nextPrime 19 1 117264783699 227435885820) 67 66 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 19 49 2 [] 117264783699 227435885820 = true := by
  rw [slots]
  exact many_cert (L:=132) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=18) (n:=66) row50 row51)

set_option maxHeartbeats 6400000 in
lemma block52 : slots 19 49 2 [] 5042385699057 9779863236000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 19 49 2 [(43,1,false)] 63420651 120145740 = true := by
  rw [slots]
  refine next_exp block43 ?_
  refine next_exp block49 ?_
  refine next_exp block52 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row55 : screen (nextPrime 19 1 79085551797 153312033600) 49 18 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row56 : screen (nextPrime 19 1 79085551797 153312033600) 67 64 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block54 : slots 19 49 2 [] 79085551797 153312033600 = true := by
  rw [slots]
  exact many_cert (L:=130) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=18) (n:=64) row55 row56)

set_option maxHeartbeats 6400000 in
lemma block57 : slots 19 49 2 [] 3400678727271 6595901809200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block58 : slots 19 49 2 [] 146229185272653 283627262160000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block53 : slots 19 49 2 [(43,1,false)] 1839198879 3484364400 = true := by
  rw [slots]
  refine next_exp block54 ?_
  refine next_exp block57 ?_
  refine next_exp block58 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block59 : slots 19 49 2 [(43,1,false)] 53336767491 101046705540 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block60 : slots 19 49 2 [(43,1,false)] 1546766257239 2930354598600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block61 : slots 19 49 2 [(43,1,false)] 44856221459931 84980283497340 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 49 2 [(29,1,false),(43,1,false)] 75411 137940 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block42 ?_
  refine next_exp block53 ?_
  refine next_exp block59 ?_
  refine next_exp block60 ?_
  refine next_exp block61 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row65 : screen (nextPrime 19 1 1786712823 3468639240) 49 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row66 : scan 19 1 55 94695779619 187306518960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row67 : scan 19 1 55 5018876319807 9930714144120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row68 : scan 19 1 55 266000444949771 526331318277600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row69 : nextPrime 19 1 1786712823 3468639240 53 = true := by
  unfold nextPrime
  refine next_exp row66 ?_
  refine next_exp row67 ?_
  refine next_exp row68 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row70 : screen (nextPrime 19 1 1786712823 3468639240) 53 1 = true := by
  exact window_one row69

set_option maxHeartbeats 6400000 in
lemma row71 : screen (nextPrime 19 1 1786712823 3468639240) 54 5 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row72 : scan 19 1 61 105416056557 208118354400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row73 : scan 19 1 61 6219547336863 12282451548840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row74 : scan 19 1 61 366953292874917 724668110020800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row75 : nextPrime 19 1 1786712823 3468639240 59 = true := by
  unfold nextPrime
  refine next_exp row72 ?_
  refine next_exp row73 ?_
  refine next_exp row74 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row76 : screen (nextPrime 19 1 1786712823 3468639240) 59 1 = true := by
  exact window_one row75

set_option maxHeartbeats 6400000 in
lemma row77 : screen (nextPrime 19 1 1786712823 3468639240) 60 7 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row78 : screen (nextPrime 19 1 1786712823 3468639240) 67 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row79 : screen (nextPrime 19 1 1786712823 3468639240) 71 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row80 : screen (nextPrime 19 1 1786712823 3468639240) 79 58 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block64 : slots 19 49 2 [] 1786712823 3468639240 = true := by
  rw [slots]
  exact many_cert (L:=136) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=11) (n:=77) (window_cat (m:=5) (n:=6) (window_cat (m:=4) (n:=1) row65 row70) (window_cat (m:=5) (n:=1) row71 row76)) (window_cat (m:=11) (n:=66) (window_cat (m:=7) (n:=4) row77 row78) (window_cat (m:=8) (n:=58) row79 row80)))

set_option maxHeartbeats 6400000 in
lemma row82 : screen (nextPrime 19 1 76828651389 149230320030) 49 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row83 : screen (nextPrime 19 1 76828651389 149230320030) 61 18 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row84 : screen (nextPrime 19 1 76828651389 149230320030) 79 60 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block81 : slots 19 49 2 [] 76828651389 149230320030 = true := by
  rw [slots]
  exact many_cert (L:=138) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=12) (n:=78) row82 (window_cat (m:=18) (n:=60) row83 row84))

set_option maxHeartbeats 6400000 in
lemma block85 : slots 19 49 2 [] 3303632009727 6416982594000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block86 : slots 19 49 2 [] 142056176418261 275930330374710 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block63 : slots 19 49 2 [(43,1,false)] 41551461 78832710 = true := by
  rw [slots]
  refine next_exp block64 ?_
  refine next_exp block81 ?_
  refine next_exp block85 ?_
  refine next_exp block86 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row89 : screen (nextPrime 19 1 51814671867 100706159268) 49 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row90 : screen (nextPrime 19 1 51814671867 100706159268) 61 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row91 : screen (nextPrime 19 1 51814671867 100706159268) 73 69 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block88 : slots 19 49 2 [] 51814671867 100706159268 = true := by
  rw [slots]
  exact many_cert (L:=141) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=12) (n:=81) row89 (window_cat (m:=12) (n:=69) row90 row91))

set_option maxHeartbeats 6400000 in
lemma block92 : slots 19 49 2 [] 2228030890281 4332653624871 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block93 : slots 19 49 2 [] 95805328282083 186306394645800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block87 : slots 19 49 2 [(43,1,false)] 1204992369 2288776347 = true := by
  rw [slots]
  refine next_exp block88 ?_
  refine next_exp block92 ?_
  refine next_exp block93 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block94 : slots 19 49 2 [(43,1,false)] 34944778701 66377141820 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block95 : slots 19 49 2 [(43,1,false)] 1013398582329 1924939740537 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block96 : slots 19 49 2 [(43,1,false)] 29388558887541 55823255103330 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block62 : slots 19 49 2 [(29,1,false),(43,1,false)] 1432809 2627757 = true := by
  rw [slots]
  refine next_exp block63 ?_
  refine next_exp block87 ?_
  refine next_exp block94 ?_
  refine next_exp block95 ?_
  refine next_exp block96 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row100 : screen (nextPrime 19 1 33947543637 65913249600) 49 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row101 : screen (nextPrime 19 1 33947543637 65913249600) 61 10 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row102 : screen (nextPrime 19 1 33947543637 65913249600) 71 67 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block99 : slots 19 49 2 [] 33947543637 65913249600 = true := by
  rw [slots]
  exact many_cert (L:=137) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=12) (n:=77) row100 (window_cat (m:=10) (n:=67) row101 row102))

set_option maxHeartbeats 6400000 in
lemma block103 : slots 19 49 2 [] 1459744376391 2835767761200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block104 : slots 19 49 2 [] 62769008184813 121939511760000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block98 : slots 19 49 2 [(43,1,false)] 789477759 1498028400 = true := by
  rw [slots]
  refine next_exp block99 ?_
  refine next_exp block103 ?_
  refine next_exp block104 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row107 : screen (nextPrime 19 1 984478765473 1913681346720) 49 40 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row108 : screen (nextPrime 19 1 984478765473 1913681346720) 89 54 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block106 : slots 19 49 2 [] 984478765473 1913681346720 = true := by
  rw [slots]
  exact many_cert (L:=142) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=40) (n:=54) row107 row108)

set_option maxHeartbeats 6400000 in
lemma block109 : slots 19 49 2 [] 42332586915339 82331790666840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block105 : slots 19 49 2 [(43,1,false)] 22894855011 43492757880 = true := by
  rw [slots]
  refine next_exp block106 ?_
  refine next_exp block109 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block110 : slots 19 49 2 [(43,1,false)] 663950795319 1261339912800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block111 : slots 19 49 2 [(43,1,false)] 19254573064251 36578907405480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block97 : slots 19 49 2 [(29,1,false),(43,1,false)] 27223371 49934280 = true := by
  rw [slots]
  refine next_exp block98 ?_
  refine next_exp block105 ?_
  refine next_exp block110 ?_
  refine next_exp block111 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row115 : screen (nextPrime 19 1 645003329103 1252360846440) 49 34 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row116 : screen (nextPrime 19 1 645003329103 1252360846440) 83 55 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block114 : slots 19 49 2 [] 645003329103 1252360846440 = true := by
  rw [slots]
  exact many_cert (L:=137) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=34) (n:=55) row115 row116)

set_option maxHeartbeats 6400000 in
lemma block117 : slots 19 49 2 [] 27735143151429 53879979143430 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block113 : slots 19 49 2 [(43,1,false)] 15000077421 28462746510 = true := by
  rw [slots]
  refine next_exp block114 ?_
  refine next_exp block117 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block118 : slots 19 49 2 [(43,1,false)] 435002245209 826368407007 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block119 : slots 19 49 2 [(43,1,false)] 12615065111061 23965632561420 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block112 : slots 19 49 2 [(29,1,false),(43,1,false)] 517244049 948758217 = true := by
  rw [slots]
  refine next_exp block113 ?_
  refine next_exp block118 ?_
  refine next_exp block119 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block120 : slots 19 49 2 [(29,1,false),(43,1,false)] 9827636931 18026413020 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block121 : slots 19 49 2 [(29,1,false),(43,1,false)] 186725101689 342501854277 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block122 : slots 19 49 2 [(29,1,false),(43,1,false)] 3547776932091 6507535238160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block123 : slots 19 49 2 [(29,1,false),(43,1,false)] 67407761709729 123643169531937 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 49 2 [(19,1,false),(29,1,false),(43,1,false)] 3969 6897 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block62 ?_
  refine next_exp block97 ?_
  refine next_exp block112 ?_
  refine next_exp block120 ?_
  refine next_exp block121 ?_
  refine next_exp block122 ?_
  refine next_exp block123 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row128 : screen (nextPrime 19 1 658262619 1277760000) 49 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row129 : screen (nextPrime 19 0 34887918807 68999040000) 55 84 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row130 : screen (nextPrime 19 0 34887918807 68999040000) 139 131 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row131 : scan 19 1 55 34887918807 68999040000 = true := by
  exact many_cert (L:=269) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=84) (n:=131) row129 row130)

set_option maxHeartbeats 6400000 in
lemma row132 : scan 19 1 55 1849059696771 3658226880000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row133 : scan 19 1 55 98000163928863 193887302400000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row134 : scan 19 1 55 5194008688229739 10276028304960000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row135 : nextPrime 19 1 658262619 1277760000 53 = true := by
  unfold nextPrime
  refine next_exp row131 ?_
  refine next_exp row132 ?_
  refine next_exp row133 ?_
  refine next_exp row134 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row136 : screen (nextPrime 19 1 658262619 1277760000) 53 1 = true := by
  exact window_one row135

set_option maxHeartbeats 6400000 in
lemma row137 : screen (nextPrime 19 1 658262619 1277760000) 54 5 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row138 : scan 19 1 61 38837494521 76665600000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row139 : scan 19 1 61 2291412176739 4524548160000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row140 : scan 19 1 61 135193318427601 266949619200000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row141 : nextPrime 19 1 658262619 1277760000 59 = true := by
  unfold nextPrime
  refine next_exp row138 ?_
  refine next_exp row139 ?_
  refine next_exp row140 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row142 : screen (nextPrime 19 1 658262619 1277760000) 59 1 = true := by
  exact window_one row141

set_option maxHeartbeats 6400000 in
lemma row143 : screen (nextPrime 19 1 658262619 1277760000) 60 1 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row144 : screen (nextPrime 19 0 40154019759 79221120000) 63 110 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row145 : screen (nextPrime 19 0 40154019759 79221120000) 173 49 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row146 : scan 19 1 63 40154019759 79221120000 = true := by
  exact many_cert (L:=221) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=110) (n:=49) row144 row145)

set_option maxHeartbeats 6400000 in
lemma row147 : scan 19 1 63 2449395205299 4833766080000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row148 : scan 19 1 63 149413107523239 294861008640000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row149 : nextPrime 19 1 658262619 1277760000 61 = true := by
  unfold nextPrime
  refine next_exp row146 ?_
  refine next_exp row147 ?_
  refine next_exp row148 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row150 : screen (nextPrime 19 1 658262619 1277760000) 61 1 = true := by
  exact window_one row149

set_option maxHeartbeats 6400000 in
lemma row151 : screen (nextPrime 19 1 658262619 1277760000) 62 9 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row152 : screen (nextPrime 19 1 658262619 1277760000) 71 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row153 : screen (nextPrime 19 1 658262619 1277760000) 79 57 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block127 : slots 19 49 2 [] 658262619 1277760000 = true := by
  rw [slots]
  exact many_cert (L:=135) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=11) (n:=76) (window_cat (m:=5) (n:=6) (window_cat (m:=4) (n:=1) row128 row136) (window_cat (m:=5) (n:=1) row137 row142)) (window_cat (m:=2) (n:=74) (window_cat (m:=1) (n:=1) row143 row150) (window_cat (m:=9) (n:=65) row151 (window_cat (m:=8) (n:=57) row152 row153))))

set_option maxHeartbeats 6400000 in
lemma row155 : screen (nextPrime 19 1 28305292617 54972720000) 49 10 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row156 : screen (nextPrime 19 1 28305292617 54972720000) 59 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row157 : screen (nextPrime 19 1 28305292617 54972720000) 67 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row158 : screen (nextPrime 19 1 28305292617 54972720000) 79 60 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block154 : slots 19 49 2 [] 28305292617 54972720000 = true := by
  rw [slots]
  exact many_cert (L:=138) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=18) (n:=72) (window_cat (m:=10) (n:=8) row155 row156) (window_cat (m:=12) (n:=60) row157 row158))

set_option maxHeartbeats 6400000 in
lemma block159 : slots 19 49 2 [] 1217127582531 2363856000000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block160 : slots 19 49 2 [] 52336486048833 101645837040000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block126 : slots 19 49 2 [(43,1,false)] 15308433 29040000 = true := by
  rw [slots]
  refine next_exp block127 ?_
  refine next_exp block154 ?_
  refine next_exp block159 ?_
  refine next_exp block160 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row163 : screen (nextPrime 19 1 19089615951 37097632000) 49 10 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row164 : screen (nextPrime 19 1 19089615951 37097632000) 59 2 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row165 : screen (nextPrime 19 1 19089615951 37097632000) 61 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row166 : screen (nextPrime 19 1 19089615951 37097632000) 67 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row167 : screen (nextPrime 19 1 19089615951 37097632000) 73 28 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row168 : screen (nextPrime 19 1 19089615951 37097632000) 101 41 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block162 : slots 19 49 2 [] 19089615951 37097632000 = true := by
  rw [slots]
  exact many_cert (L:=141) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=18) (n:=75) (window_cat (m:=10) (n:=8) row163 (window_cat (m:=2) (n:=6) row164 row165)) (window_cat (m:=6) (n:=69) row166 (window_cat (m:=28) (n:=41) row167 row168)))

set_option maxHeartbeats 6400000 in
lemma row170 : screen (nextPrime 19 1 820853485893 1596041304000) 49 30 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row171 : screen (nextPrime 19 1 820853485893 1596041304000) 79 65 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block169 : slots 19 49 2 [] 820853485893 1596041304000 = true := by
  rw [slots]
  exact many_cert (L:=143) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30) (n:=65) row170 row171)

set_option maxHeartbeats 6400000 in
lemma block172 : slots 19 49 2 [] 35296699893399 68630619200000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block161 : slots 19 49 2 [(43,1,false)] 443944557 843128000 = true := by
  rw [slots]
  refine next_exp block162 ?_
  refine next_exp block169 ?_
  refine next_exp block172 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row175 : screen (nextPrime 19 1 553598862579 1075873920000) 49 24 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row176 : screen (nextPrime 19 1 553598862579 1075873920000) 73 69 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block174 : slots 19 49 2 [] 553598862579 1075873920000 = true := by
  rw [slots]
  exact many_cert (L:=141) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=24) (n:=69) row175 row176)

set_option maxHeartbeats 6400000 in
lemma block177 : slots 19 49 2 [] 23804751090897 46287030240000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block173 : slots 19 49 2 [(43,1,false)] 12874392153 24451680000 = true := by
  rw [slots]
  refine next_exp block174 ?_
  refine next_exp block177 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block178 : slots 19 49 2 [(43,1,false)] 373357372437 709099688000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block179 : slots 19 49 2 [(43,1,false)] 10827363800673 20563891920000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block125 : slots 19 49 2 [(29,1,false),(43,1,false)] 527877 968000 = true := by
  rw [slots]
  refine next_exp block126 ?_
  refine next_exp block161 ?_
  refine next_exp block173 ?_
  refine next_exp block178 ?_
  refine next_exp block179 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row183 : screen (nextPrime 19 1 12506989761 24341328000) 49 10 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row184 : screen (nextPrime 19 1 12506989761 24341328000) 59 2 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row185 : screen (nextPrime 19 1 12506989761 24341328000) 61 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row186 : screen (nextPrime 19 1 12506989761 24341328000) 67 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row187 : screen (nextPrime 19 1 12506989761 24341328000) 71 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row188 : screen (nextPrime 19 1 12506989761 24341328000) 79 22 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row189 : screen (nextPrime 19 1 12506989761 24341328000) 101 48 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block182 : slots 19 49 2 [] 12506989761 24341328000 = true := by
  rw [slots]
  exact many_cert (L:=148) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=18) (n:=82) (window_cat (m:=10) (n:=8) row183 (window_cat (m:=2) (n:=6) row184 row185)) (window_cat (m:=12) (n:=70) (window_cat (m:=4) (n:=8) row186 row187) (window_cat (m:=22) (n:=48) row188 row189)))

set_option maxHeartbeats 6400000 in
lemma row191 : screen (nextPrime 19 1 537800559723 1047230316000) 49 22 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row192 : screen (nextPrime 19 1 537800559723 1047230316000) 71 81 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block190 : slots 19 49 2 [] 537800559723 1047230316000 = true := by
  rw [slots]
  exact many_cert (L:=151) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=22) (n:=81) row191 row192)

set_option maxHeartbeats 6400000 in
lemma block193 : slots 19 49 2 [] 23125424068089 45031456800000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block181 : slots 19 49 2 [(43,1,false)] 290860227 553212000 = true := by
  rw [slots]
  refine next_exp block182 ?_
  refine next_exp block190 ?_
  refine next_exp block193 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row196 : screen (nextPrime 19 1 362702703069 706709889600) 49 18 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row197 : screen (nextPrime 19 1 362702703069 706709889600) 67 22 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row198 : screen (nextPrime 19 1 362702703069 706709889600) 89 67 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block195 : slots 19 49 2 [] 362702703069 706709889600 = true := by
  rw [slots]
  exact many_cert (L:=155) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=18) (n:=89) row196 (window_cat (m:=22) (n:=67) row197 row198))

set_option maxHeartbeats 6400000 in
lemma block199 : slots 19 49 2 [] 15596216231967 30404586841200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block194 : slots 19 49 2 [(43,1,false)] 8434946583 16061588400 = true := by
  rw [slots]
  refine next_exp block195 ?_
  refine next_exp block199 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block200 : slots 19 49 2 [(43,1,false)] 244613450907 465804504000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block201 : slots 19 49 2 [(43,1,false)] 7093790076303 13508349056400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block180 : slots 19 49 2 [(29,1,false),(43,1,false)] 10029663 18440400 = true := by
  rw [slots]
  refine next_exp block181 ?_
  refine next_exp block194 ?_
  refine next_exp block200 ?_
  refine next_exp block201 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row205 : screen (nextPrime 19 1 237632805459 462549120000) 49 18 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row206 : screen (nextPrime 19 1 237632805459 462549120000) 67 34 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row207 : screen (nextPrime 19 1 237632805459 462549120000) 101 49 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block204 : slots 19 49 2 [] 237632805459 462549120000 = true := by
  rw [slots]
  exact many_cert (L:=149) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=18) (n:=83) row205 (window_cat (m:=34) (n:=49) row206 row207))

set_option maxHeartbeats 6400000 in
lemma block208 : slots 19 49 2 [] 10218210634737 19900124640000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block203 : slots 19 49 2 [(43,1,false)] 5526344313 10512480000 = true := by
  rw [slots]
  refine next_exp block204 ?_
  refine next_exp block208 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block209 : slots 19 49 2 [(43,1,false)] 160263985077 305212336000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block210 : slots 19 49 2 [(43,1,false)] 4647655567233 8851508160000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block211 : slots 19 49 2 [(43,1,false)] 134782011449757 256694087056000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block202 : slots 19 49 2 [(29,1,false),(43,1,false)] 190563597 350416000 = true := by
  rw [slots]
  refine next_exp block203 ?_
  refine next_exp block209 ?_
  refine next_exp block210 ?_
  refine next_exp block211 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block212 : slots 19 49 2 [(29,1,false),(43,1,false)] 3620708343 6657952400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block213 : slots 19 49 2 [(29,1,false),(43,1,false)] 68793458517 126501144000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block214 : slots 19 49 2 [(29,1,false),(43,1,false)] 1307075711823 2403521784400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block215 : slots 19 49 2 [(29,1,false),(43,1,false)] 24834438524637 45666913952000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block124 : slots 19 49 2 [(19,1,false),(29,1,false),(43,1,false)] 27783 48400 = true := by
  rw [slots]
  refine next_exp block125 ?_
  refine next_exp block180 ?_
  refine next_exp block202 ?_
  refine next_exp block212 ?_
  refine next_exp block213 ?_
  refine next_exp block214 ?_
  refine next_exp block215 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row220 : screen (nextPrime 19 1 4607838333 8947514400) 49 10 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row221 : screen (nextPrime 19 1 4607838333 8947514400) 59 2 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row222 : screen (nextPrime 19 1 4607838333 8947514400) 61 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row223 : screen (nextPrime 19 1 4607838333 8947514400) 67 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row224 : screen (nextPrime 19 1 4607838333 8947514400) 71 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row225 : screen (nextPrime 19 1 4607838333 8947514400) 79 59 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block219 : slots 19 49 2 [] 4607838333 8947514400 = true := by
  rw [slots]
  exact many_cert (L:=137) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=18) (n:=71) (window_cat (m:=10) (n:=8) row220 (window_cat (m:=2) (n:=6) row221 row222)) (window_cat (m:=4) (n:=67) row223 (window_cat (m:=8) (n:=59) row224 row225)))

set_option maxHeartbeats 6400000 in
lemma row227 : screen (nextPrime 19 1 198137048319 384946471800) 49 18 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row228 : screen (nextPrime 19 1 198137048319 384946471800) 67 73 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block226 : slots 19 49 2 [] 198137048319 384946471800 = true := by
  rw [slots]
  exact many_cert (L:=139) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=18) (n:=73) row227 row228)

set_option maxHeartbeats 6400000 in
lemma block229 : slots 19 49 2 [] 8519893077717 16552901640000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block218 : slots 19 49 2 [(43,1,false)] 107159031 203352600 = true := by
  rw [slots]
  refine next_exp block219 ?_
  refine next_exp block226 ?_
  refine next_exp block229 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row232 : screen (nextPrime 19 1 133627311657 259776168080) 49 18 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row233 : screen (nextPrime 19 1 133627311657 259776168080) 67 76 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block231 : slots 19 49 2 [] 133627311657 259776168080 = true := by
  rw [slots]
  exact many_cert (L:=142) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=18) (n:=76) row232 row233)

set_option maxHeartbeats 6400000 in
lemma block234 : slots 19 49 2 [] 5745974401251 11176279231260 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block230 : slots 19 49 2 [(43,1,false)] 3107611899 5904003820 = true := by
  rw [slots]
  refine next_exp block231 ?_
  refine next_exp block234 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block235 : slots 19 49 2 [(43,1,false)] 90120745071 171222889200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block236 : slots 19 49 2 [(43,1,false)] 2613501607059 4965470565220 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block237 : slots 19 49 2 [(43,1,false)] 75791546604711 143998653169800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block217 : slots 19 49 2 [(29,1,false),(43,1,false)] 3695139 6778420 = true := by
  rw [slots]
  refine next_exp block218 ?_
  refine next_exp block230 ?_
  refine next_exp block235 ?_
  refine next_exp block236 ?_
  refine next_exp block237 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row241 : screen (nextPrime 19 1 87548928327 170450149320) 49 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row242 : screen (nextPrime 19 1 87548928327 170450149320) 61 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row243 : screen (nextPrime 19 1 87548928327 170450149320) 73 78 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block240 : slots 19 49 2 [] 87548928327 170450149320 = true := by
  rw [slots]
  exact many_cert (L:=150) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=12) (n:=90) row241 (window_cat (m:=12) (n:=78) row242 row243))

set_option maxHeartbeats 6400000 in
lemma block244 : slots 19 49 2 [] 3764603918061 7333230287790 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block245 : slots 19 49 2 [] 161877968476623 315332776242000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block239 : slots 19 49 2 [(43,1,false)] 2036021589 3873867030 = true := by
  rw [slots]
  refine next_exp block240 ?_
  refine next_exp block244 ?_
  refine next_exp block245 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block246 : slots 19 49 2 [(43,1,false)] 59044626081 112471272771 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block247 : slots 19 49 2 [(43,1,false)] 1712294156349 3261796039260 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block248 : slots 19 49 2 [(43,1,false)] 49656530534121 94592214267441 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block238 : slots 19 49 2 [(29,1,false),(43,1,false)] 70207641 129128901 = true := by
  rw [slots]
  refine next_exp block239 ?_
  refine next_exp block246 ?_
  refine next_exp block247 ?_
  refine next_exp block248 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block249 : slots 19 49 2 [(29,1,false),(43,1,false)] 1333945179 2453788040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block250 : slots 19 49 2 [(29,1,false),(43,1,false)] 25344958401 46622311681 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block251 : slots 19 49 2 [(29,1,false),(43,1,false)] 481554209619 885824260860 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block252 : slots 19 49 2 [(29,1,false),(43,1,false)] 9149529982761 16830661295261 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block216 : slots 19 49 2 [(19,1,false),(29,1,false),(43,1,false)] 194481 338921 = true := by
  rw [slots]
  refine next_exp block217 ?_
  refine next_exp block238 ?_
  refine next_exp block249 ?_
  refine next_exp block250 ?_
  refine next_exp block251 ?_
  refine next_exp block252 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row257 : screen (nextPrime 19 1 32254868331 62635795200) 49 10 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row258 : screen (nextPrime 19 1 32254868331 62635795200) 59 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row259 : screen (nextPrime 19 1 32254868331 62635795200) 67 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row260 : screen (nextPrime 19 1 32254868331 62635795200) 79 59 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block256 : slots 19 49 2 [] 32254868331 62635795200 = true := by
  rw [slots]
  exact many_cert (L:=137) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=18) (n:=71) (window_cat (m:=10) (n:=8) row257 row258) (window_cat (m:=12) (n:=59) row259 row260))

set_option maxHeartbeats 6400000 in
lemma block261 : slots 19 49 2 [] 1386959338233 2694762734400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block262 : slots 19 49 2 [] 59639251544019 115876221120000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block255 : slots 19 49 2 [(43,1,false)] 750113217 1423540800 = true := by
  rw [slots]
  refine next_exp block256 ?_
  refine next_exp block261 ?_
  refine next_exp block262 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row265 : screen (nextPrime 19 1 935391181599 1818525920640) 49 34 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row266 : screen (nextPrime 19 1 935391181599 1818525920640) 83 61 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block264 : slots 19 49 2 [] 935391181599 1818525920640 = true := by
  rw [slots]
  exact many_cert (L:=143) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=34) (n:=61) row265 row266)

set_option maxHeartbeats 6400000 in
lemma block267 : slots 19 49 2 [] 40221820808757 78237944722080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block263 : slots 19 49 2 [(43,1,false)] 21753283293 41330134560 = true := by
  rw [slots]
  refine next_exp block264 ?_
  refine next_exp block267 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block268 : slots 19 49 2 [(43,1,false)] 630845215497 1198621353600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block269 : slots 19 49 2 [(43,1,false)] 18294511249413 34760066705760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block254 : slots 19 49 2 [(29,1,false),(43,1,false)] 25865973 47451360 = true := by
  rw [slots]
  refine next_exp block255 ?_
  refine next_exp block263 ?_
  refine next_exp block268 ?_
  refine next_exp block269 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row273 : screen (nextPrime 19 1 612842498289 1193211898560) 49 24 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row274 : screen (nextPrime 19 1 612842498289 1193211898560) 73 78 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block272 : slots 19 49 2 [] 612842498289 1193211898560 = true := by
  rw [slots]
  exact many_cert (L:=150) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=24) (n:=78) row273 row274)

set_option maxHeartbeats 6400000 in
lemma block275 : slots 19 49 2 [] 26352227426427 51335230090320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block271 : slots 19 49 2 [(43,1,false)] 14252151123 27118452240 = true := by
  rw [slots]
  refine next_exp block272 ?_
  refine next_exp block275 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block276 : slots 19 49 2 [(43,1,false)] 413312382567 787339063368 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block277 : slots 19 49 2 [(43,1,false)] 11986059094443 22833736786080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block270 : slots 19 49 2 [(29,1,false),(43,1,false)] 491453487 903948408 = true := by
  rw [slots]
  refine next_exp block271 ?_
  refine next_exp block276 ?_
  refine next_exp block277 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block278 : slots 19 49 2 [(29,1,false),(43,1,false)] 9337616253 17177392320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block279 : slots 19 49 2 [(29,1,false),(43,1,false)] 177414708807 326372826648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block280 : slots 19 49 2 [(29,1,false),(43,1,false)] 3370879467333 6201086078880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block281 : slots 19 49 2 [(29,1,false),(43,1,false)] 64046709879327 117820637871288 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block253 : slots 19 49 2 [(19,1,false),(29,1,false),(43,1,false)] 1361367 2372568 = true := by
  rw [slots]
  refine next_exp block254 ?_
  refine next_exp block270 ?_
  refine next_exp block278 ?_
  refine next_exp block279 ?_
  refine next_exp block280 ?_
  refine next_exp block281 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row286 : screen (nextPrime 19 1 225784078317 438453760800) 49 22 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row287 : screen (nextPrime 19 1 225784078317 438453760800) 71 67 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block285 : slots 19 49 2 [] 225784078317 438453760800 = true := by
  rw [slots]
  exact many_cert (L:=137) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=22) (n:=67) row286 row287)

set_option maxHeartbeats 6400000 in
lemma block288 : slots 19 49 2 [] 9708715367631 18863476572600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block284 : slots 19 49 2 [(43,1,false)] 5250792519 9964858200 = true := by
  rw [slots]
  refine next_exp block285 ?_
  refine next_exp block288 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block289 : slots 19 49 2 [(43,1,false)] 152272983051 289313049740 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block290 : slots 19 49 2 [(43,1,false)] 4415916508479 8390410604400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block291 : slots 19 49 2 [(43,1,false)] 128061578745891 243322239689540 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block283 : slots 19 49 2 [(29,1,false),(43,1,false)] 181061811 332161940 = true := by
  rw [slots]
  refine next_exp block284 ?_
  refine next_exp block289 ?_
  refine next_exp block290 ?_
  refine next_exp block291 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block292 : slots 19 49 2 [(29,1,false),(43,1,false)] 3440174409 6327684957 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block293 : slots 19 49 2 [(29,1,false),(43,1,false)] 65363313771 120242622280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block294 : slots 19 49 2 [(29,1,false),(43,1,false)] 1241902961649 2284626431417 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block295 : slots 19 49 2 [(29,1,false),(43,1,false)] 23596156271331 43407918805020 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block282 : slots 19 49 2 [(19,1,false),(29,1,false),(43,1,false)] 9529569 16608097 = true := by
  rw [slots]
  refine next_exp block283 ?_
  refine next_exp block292 ?_
  refine next_exp block293 ?_
  refine next_exp block294 ?_
  refine next_exp block295 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block296 : slots 19 49 2 [(19,1,false),(29,1,false),(43,1,false)] 66706983 116256800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block297 : slots 19 49 2 [(19,1,false),(29,1,false),(43,1,false)] 466948881 813797721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block298 : slots 19 49 2 [(19,1,false),(29,1,false),(43,1,false)] 3268642167 5696584168 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block299 : slots 19 49 2 [(19,1,false),(29,1,false),(43,1,false)] 22880495169 39876089297 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block300 : slots 19 49 2 [(19,1,false),(29,1,false),(43,1,false)] 160163466183 279132625200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block301 : slots 19 49 2 [(19,1,false),(29,1,false),(43,1,false)] 1121144263281 1953928376521 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block302 : slots 19 49 2 [(19,1,false),(29,1,false),(43,1,false)] 7848009842967 13677498635768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block303 : slots 19 49 2 [(19,1,false),(29,1,false),(43,1,false)] 54936068900769 95742490450497 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 49 2 [(7,2,false),(19,1,false),(29,1,false),(43,1,false)] 81 121 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block124 ?_
  refine next_exp block216 ?_
  refine next_exp block253 ?_
  refine next_exp block282 ?_
  refine next_exp block296 ?_
  refine next_exp block297 ?_
  refine next_exp block298 ?_
  refine next_exp block299 ?_
  refine next_exp block300 ?_
  refine next_exp block301 ?_
  refine next_exp block302 ?_
  refine next_exp block303 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all615 : slots 19 49 2 [(3,4,true),(7,2,false),(19,1,false),(29,1,false),(43,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,4,true),(7,2,false),(19,1,false),(29,1,false),(43,1,false)] 49 4 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 49 ys := hy
  let X := 1 * (3:ℕ)^4 * (7:ℕ)^t1 * (19:ℕ)^t2 * (29:ℕ)^t3 * (43:ℕ)^t4
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b5 : X*(49^4) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b5
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (43:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=4) (e:=4) (by decide) all615 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=43) (r:=1) (by decide) tab4 le4 (by simp) b5
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 4
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 43 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have cop (x : ℕ) (hx : x.Prime) (kx : 49 ≤ x) : Nat.Coprime X x := by
    exact ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 4 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=43) t4 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 94037517) res7 (by decide : 0 < (94037517:ℕ)) (by decide +kernel) (t1-2)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 43) dm3 res43 po3 (by decide +kernel) (t4-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 7 2 t1 le1,factor 19 1 t2 le2,factor 29 1 t3 le3,factor 43 1 t4 le4]
    convert den4 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=2) (by decide : 20 ≤ 49) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su5 full tab5 hn hw hd

end Part0

end FillExcess

open FillExcess

set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  change (Close [(3,4,true),(7,1,false),(19,1,false),(29,1,false),(43,1,false),(47,1,false)] 49 3 ∧
    Close [(3,4,true),(7,1,true),(19,1,false),(29,1,false),(43,1,false)] 53 4) → Close [(3,4,true),(7,1,false),(19,1,false),(29,1,false),(43,1,false)] 45 4
  rintro ⟨h0,h1⟩
  exact (splitExp [(3,4,true)] (p:=7) (e:=1) (D:=[(19,1,false),(29,1,false),(43,1,false)]) (noPrime (K:=45) (L:=47) (by decide +kernel) (firstCut (p:=47) (r:=3) (D:=[(3,4,true),(7,1,true),(19,1,false),(29,1,false),(43,1,false)]) (by decide) (subsume (B:=[(3,4,true),(7,1,false),(19,1,false),(29,1,false),(43,1,false),(47,1,false)]) (L:=49) (by decide) (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ .nil)))))) h0) (noPrime (K:=49) (L:=53) (by decide +kernel) h1))) (noPrime (K:=45) (L:=47) (by decide +kernel) (firstCut (p:=47) (r:=3) (D:=[(3,4,true),(7,2,false),(19,1,false),(29,1,false),(43,1,false)]) (by decide) (subsume (B:=[(3,4,true),(7,1,false),(19,1,false),(29,1,false),(43,1,false),(47,1,false)]) (L:=49) (by decide) (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ .nil)))))) h0) Part0.result)))
