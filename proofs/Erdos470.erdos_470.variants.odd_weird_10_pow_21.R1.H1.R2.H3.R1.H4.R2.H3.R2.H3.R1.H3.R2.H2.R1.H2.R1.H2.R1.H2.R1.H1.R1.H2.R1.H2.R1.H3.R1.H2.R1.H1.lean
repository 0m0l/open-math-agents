import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
lemma row7 : screen (nextPrime 18 0 107389275 213700608) 73 126 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row8 : screen (checkP 18 21370465725 42740121600) 201 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row9 : screen (checkP 18 21370465725 42740121600) 31201 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row10 : screen (checkP 18 21370465725 42740121600) 62201 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row11 : screen (checkP 18 21370465725 42740121600) 93201 12351 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row12 : scan 18 0 201 21370465725 42740121600 = true := by
  exact pair_cert (L:=105551) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=62000) (n:=43351) (window_cat (m:=31000) (n:=31000) row8 row9) (window_cat (m:=31000) (n:=12351) row10 row11))

set_option maxHeartbeats 6400000 in
lemma row13 : scan 18 0 201 4252722679275 8505497899008 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row14 : scan 18 0 201 846291813175725 1692594295603200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row15 : nextPrime 18 0 107389275 213700608 199 = true := by
  unfold nextPrime
  refine next_exp row12 ?_
  refine next_exp row13 ?_
  refine next_exp row14 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row16 : screen (nextPrime 18 0 107389275 213700608) 199 1 = true := by
  exact window_one row15

set_option maxHeartbeats 6400000 in
lemma row17 : screen (nextPrime 18 0 107389275 213700608) 200 29 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row18 : screen (nextPrime 18 0 107389275 213700608) 229 34 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row19 : screen (nextPrime 18 0 107389275 213700608) 263 84 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row20 : screen (nextPrime 18 0 107389275 213700608) 347 251 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 18 73 1 [] 107389275 213700608 = true := by
  rw [slots]
  exact many_cert (L:=597) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=156) (n:=369) (window_cat (m:=126) (n:=30) row7 (window_cat (m:=1) (n:=29) row16 row17)) (window_cat (m:=34) (n:=335) row18 (window_cat (m:=84) (n:=251) row19 row20)))

set_option maxHeartbeats 6400000 in
lemma row22 : screen (nextPrime 18 0 7624638525 15175711232) 73 160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row23 : screen (nextPrime 18 0 7624638525 15175711232) 233 60 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row24 : screen (nextPrime 18 0 7624638525 15175711232) 293 174 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row25 : screen (nextPrime 18 0 7624638525 15175711232) 467 155 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block21 : slots 18 73 1 [] 7624638525 15175711232 = true := by
  rw [slots]
  exact many_cert (L:=621) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=220) (n:=329) (window_cat (m:=160) (n:=60) row22 row23) (window_cat (m:=174) (n:=155) row24 row25))

set_option maxHeartbeats 6400000 in
lemma row27 : screen (nextPrime 18 0 541349335275 1077478465536) 73 280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row28 : screen (nextPrime 18 0 541349335275 1077478465536) 353 270 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block26 : slots 18 73 1 [] 541349335275 1077478465536 = true := by
  rw [slots]
  exact many_cert (L:=622) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=280) (n:=270) row27 row28)

set_option maxHeartbeats 6400000 in
lemma block29 : slots 18 73 1 [] 38435802804525 76500974021120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 18 73 1 [(71,1,false)] 1512525 2968064 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block21 ?_
  refine next_exp block26 ?_
  refine next_exp block29 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row32 : screen (nextPrime 18 0 7195081425 14321083392) 73 154 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row33 : screen (nextPrime 18 0 7195081425 14321083392) 227 42 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row34 : screen (nextPrime 18 0 7195081425 14321083392) 269 110 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row35 : screen (nextPrime 18 0 7195081425 14321083392) 379 246 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 18 73 1 [] 7195081425 14321083392 = true := by
  rw [slots]
  exact many_cert (L:=624) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=196) (n:=356) (window_cat (m:=154) (n:=42) row32 row33) (window_cat (m:=110) (n:=246) row34 row35))

set_option maxHeartbeats 6400000 in
lemma row37 : screen (nextPrime 18 0 510850781175 1016995824768) 73 264 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row38 : screen (nextPrime 18 0 510850781175 1016995824768) 337 315 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block36 : slots 18 73 1 [] 510850781175 1016995824768 = true := by
  rw [slots]
  exact many_cert (L:=651) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=264) (n:=315) row37 row38)

set_option maxHeartbeats 6400000 in
lemma block39 : slots 18 73 1 [] 36270405463425 72206902462464 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 18 73 1 [(71,1,false)] 101339175 198903936 = true := by
  rw [slots]
  refine next_exp block31 ?_
  refine next_exp block36 ?_
  refine next_exp block39 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row42 : screen (nextPrime 18 0 482070455475 959515729920) 73 274 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row43 : screen (nextPrime 18 0 482070455475 959515729920) 347 279 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 18 73 1 [] 482070455475 959515729920 = true := by
  rw [slots]
  exact many_cert (L:=625) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=274) (n:=279) row42 row43)

set_option maxHeartbeats 6400000 in
lemma block44 : slots 18 73 1 [] 34227002338725 68138943431680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block45 : slots 18 73 1 [] 2430117166049475 4837878310256640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 18 73 1 [(71,1,false)] 6789724725 13326607360 = true := by
  rw [slots]
  refine next_exp block41 ?_
  refine next_exp block44 ?_
  refine next_exp block45 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block46 : slots 18 73 1 [(71,1,false)] 454911556575 892882736768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block47 : slots 18 73 1 [(71,1,false)] 30479074290525 59823143407104 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block48 : slots 18 73 1 [(71,1,false)] 2042097977465175 4008150608319616 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 18 73 1 [(67,1,false),(71,1,false)] 22575 43648 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block30 ?_
  refine next_exp block40 ?_
  refine next_exp block46 ?_
  refine next_exp block47 ?_
  refine next_exp block48 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row52 : screen (nextPrime 18 0 4617738825 9193982976) 73 154 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row53 : screen (nextPrime 18 0 4617738825 9193982976) 227 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row54 : screen (nextPrime 18 0 4617738825 9193982976) 233 30 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row55 : screen (nextPrime 18 0 4617738825 9193982976) 263 68 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row56 : screen (nextPrime 18 0 4617738825 9193982976) 331 148 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row57 : screen (nextPrime 18 0 4617738825 9193982976) 479 189 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block51 : slots 18 73 1 [] 4617738825 9193982976 = true := by
  rw [slots]
  exact many_cert (L:=667) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=190) (n:=405) (window_cat (m:=154) (n:=36) row52 (window_cat (m:=6) (n:=30) row53 row54)) (window_cat (m:=68) (n:=337) row55 (window_cat (m:=148) (n:=189) row56 row57)))

set_option maxHeartbeats 6400000 in
lemma row59 : screen (nextPrime 18 0 327859456575 652900485504) 73 240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row60 : screen (nextPrime 18 0 327859456575 652900485504) 313 385 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block58 : slots 18 73 1 [] 327859456575 652900485504 = true := by
  rw [slots]
  exact many_cert (L:=697) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=240) (n:=385) row59 row60)

set_option maxHeartbeats 6400000 in
lemma block61 : slots 18 73 1 [] 23278021416825 46356062164992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block62 : slots 18 73 1 [] 1652739520594575 3291280541408640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block50 : slots 18 73 1 [(71,1,false)] 65038575 127694208 = true := by
  rw [slots]
  refine next_exp block51 ?_
  refine next_exp block58 ?_
  refine next_exp block61 ?_
  refine next_exp block62 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row65 : screen (nextPrime 18 0 309388501275 616132065024) 73 238 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row66 : screen (nextPrime 18 0 309388501275 616132065024) 311 391 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block64 : slots 18 73 1 [] 309388501275 616132065024 = true := by
  rw [slots]
  exact many_cert (L:=701) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=238) (n:=391) row65 row66)

set_option maxHeartbeats 6400000 in
lemma block67 : slots 18 73 1 [] 21966583590525 43753934006496 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block68 : slots 18 73 1 [] 1559627434927275 3106537871851008 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block63 : slots 18 73 1 [(71,1,false)] 4357584525 8557389792 = true := by
  rw [slots]
  refine next_exp block64 ?_
  refine next_exp block67 ?_
  refine next_exp block68 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block69 : slots 18 73 1 [(71,1,false)] 291958163175 573346993920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block70 : slots 18 73 1 [(71,1,false)] 19561196932725 38414250470496 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block71 : slots 18 73 1 [(71,1,false)] 1310600194492575 2573754783401088 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 18 73 1 [(67,1,false),(71,1,false)] 970725 1877856 = true := by
  rw [slots]
  refine next_exp block50 ?_
  refine next_exp block63 ?_
  refine next_exp block69 ?_
  refine next_exp block70 ?_
  refine next_exp block71 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row75 : screen (nextPrime 18 0 198562769475 395346124800) 73 198 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row76 : screen (nextPrime 18 0 198562769475 395346124800) 271 399 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block74 : slots 18 73 1 [] 198562769475 395346124800 = true := by
  rw [slots]
  exact many_cert (L:=669) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=198) (n:=399) row75 row76)

set_option maxHeartbeats 6400000 in
lemma block77 : slots 18 73 1 [] 14097956632725 28075065779200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block78 : slots 18 73 1 [] 1000954920923475 1993335161241600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block73 : slots 18 73 1 [(71,1,false)] 2796658725 5490918400 = true := by
  rw [slots]
  refine next_exp block74 ?_
  refine next_exp block77 ?_
  refine next_exp block78 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block79 : slots 18 73 1 [(71,1,false)] 187376134575 367972281600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block80 : slots 18 73 1 [(71,1,false)] 12554201016525 24654223616000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block81 : slots 18 73 1 [(71,1,false)] 841131468107175 1651833063020800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block72 : slots 18 73 1 [(67,1,false),(71,1,false)] 41741175 80748800 = true := by
  rw [slots]
  refine next_exp block73 ?_
  refine next_exp block79 ?_
  refine next_exp block80 ?_
  refine next_exp block81 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block82 : slots 18 73 1 [(67,1,false),(71,1,false)] 1794870525 3472199392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block83 : slots 18 73 1 [(67,1,false),(71,1,false)] 77179432575 149304574848 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block84 : slots 18 73 1 [(67,1,false),(71,1,false)] 3318715600725 6420096719456 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block85 : slots 18 73 1 [(67,1,false),(71,1,false)] 142704770831175 276064158937600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 18 73 1 [(43,1,false),(67,1,false),(71,1,false)] 525 992 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block49 ?_
  refine next_exp block72 ?_
  refine next_exp block82 ?_
  refine next_exp block83 ?_
  refine next_exp block84 ?_
  refine next_exp block85 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block2 : slots 18 73 1 [(7,1,true),(43,1,false),(67,1,false),(71,1,false)] 75 124 = true := by
  rw [slots]
  exact unchanged block3

set_option maxHeartbeats 6400000 in
lemma block1 : slots 18 73 1 [(5,2,true),(7,1,true),(43,1,false),(67,1,false),(71,1,false)] 3 4 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all507 : slots 18 73 1 [(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false),(71,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false),(71,1,false)] 73 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 73 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^2 * (7:ℕ)^1 * (43:ℕ)^t3 * (67:ℕ)^t4 * (71:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(73^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (71:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (67:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (43:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^2 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all507 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (e:=2) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=43) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=67) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=71) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 2
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 43 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 67 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 71 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=67) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 73 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) 2 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=43) t3 hx (by decide) (by omega))).mul_left (cp (p:=67) t4 hx (by decide) (by omega))).mul_left (cp (p:=71) t5 hx (by decide) (by omega)))
  obtain ⟨den3,dm3,po3⟩ := lift_dense start (by decide : 1 < 43) (dvd_refl 107389275) res43 (by decide : 0 < (107389275:ℕ)) (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 67) dm3 res67 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 71) dm4 res71 po4 (by decide +kernel) (t5-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 43 1 t3 le3,factor 67 1 t4 le4,factor 71 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 73) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part0

namespace Part1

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
lemma row7 : screen (nextPrime 18 0 119489475 237445120) 81 76 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row8 : scan 18 0 159 18759847575 37516328960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row9 : scan 18 0 159 2945296069275 5890301091840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row10 : scan 18 0 159 462411482876175 924777508864000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row11 : nextPrime 18 0 119489475 237445120 157 = true := by
  unfold nextPrime
  refine next_exp row8 ?_
  refine next_exp row9 ?_
  refine next_exp row10 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row12 : screen (nextPrime 18 0 119489475 237445120) 157 1 = true := by
  exact window_one row11

set_option maxHeartbeats 6400000 in
lemma row13 : screen (nextPrime 18 0 119489475 237445120) 158 21 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row14 : screen (nextPrime 18 0 119489475 237445120) 179 48 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row15 : screen (nextPrime 18 0 119489475 237445120) 227 140 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row16 : screen (nextPrime 18 0 119489475 237445120) 367 101 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 18 81 1 [] 119489475 237445120 = true := by
  rw [slots]
  exact many_cert (L:=467) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=98) (n:=289) (window_cat (m:=76) (n:=22) row7 (window_cat (m:=1) (n:=21) row12 row13)) (window_cat (m:=48) (n:=241) row14 (window_cat (m:=140) (n:=101) row15 row16)))

set_option maxHeartbeats 6400000 in
lemma row18 : screen (nextPrime 18 0 9439668525 18761132544) 81 110 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row19 : screen (nextPrime 18 0 9439668525 18761132544) 191 102 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row20 : screen (nextPrime 18 0 9439668525 18761132544) 293 187 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 18 81 1 [] 9439668525 18761132544 = true := by
  rw [slots]
  exact many_cert (L:=479) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=110) (n:=289) row18 (window_cat (m:=102) (n:=187) row19 row20))

set_option maxHeartbeats 6400000 in
lemma block21 : slots 18 81 1 [] 745733813475 1482132439040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 18 81 1 [] 58912971264525 117088465652224 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 18 81 1 [(79,1,false)] 1512525 2968064 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block17 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row25 : screen (nextPrime 18 0 8005794825 15912314880) 81 98 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row26 : screen (nextPrime 18 0 8005794825 15912314880) 179 62 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row27 : screen (nextPrime 18 0 8005794825 15912314880) 241 243 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 18 81 1 [] 8005794825 15912314880 = true := by
  rw [slots]
  exact many_cert (L:=483) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=98) (n:=305) row25 (window_cat (m:=62) (n:=243) row26 row27))

set_option maxHeartbeats 6400000 in
lemma block28 : slots 18 81 1 [] 632457791175 1257271779456 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 18 81 1 [] 49964165502825 99324669480960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 18 81 1 [(79,1,false)] 101339175 198903936 = true := by
  rw [slots]
  refine next_exp block24 ?_
  refine next_exp block28 ?_
  refine next_exp block29 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row32 : screen (nextPrime 18 0 536388253275 1066128588800) 81 362 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row33 : screen (nextPrime 18 0 536388253275 1066128588800) 443 42 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 18 81 1 [] 536388253275 1066128588800 = true := by
  rw [slots]
  exact many_cert (L:=484) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=362) (n:=42) row32 row33)

set_option maxHeartbeats 6400000 in
lemma block34 : slots 18 81 1 [] 42374672008725 84237485122560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 18 81 1 [(79,1,false)] 6789724725 13326607360 = true := by
  rw [slots]
  refine next_exp block31 ?_
  refine next_exp block34 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block35 : slots 18 81 1 [(79,1,false)] 454911556575 892882736768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block36 : slots 18 81 1 [(79,1,false)] 30479074290525 59823143407104 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 18 81 1 [(67,1,false),(79,1,false)] 22575 43648 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block23 ?_
  refine next_exp block30 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row40 : screen (nextPrime 18 0 5138047425 10215536640) 81 112 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row41 : screen (nextPrime 18 0 5138047425 10215536640) 193 76 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row42 : screen (nextPrime 18 0 5138047425 10215536640) 269 241 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block39 : slots 18 81 1 [] 5138047425 10215536640 = true := by
  rw [slots]
  exact many_cert (L:=509) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=112) (n:=317) row40 (window_cat (m:=76) (n:=241) row41 row42))

set_option maxHeartbeats 6400000 in
lemma row44 : screen (nextPrime 18 0 405905746575 807155088768) 81 278 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row45 : screen (nextPrime 18 0 405905746575 807155088768) 359 165 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 18 81 1 [] 405905746575 807155088768 = true := by
  rw [slots]
  exact many_cert (L:=523) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=278) (n:=165) row44 row45)

set_option maxHeartbeats 6400000 in
lemma block46 : slots 18 81 1 [] 32066553979425 63765379706880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 18 81 1 [(79,1,false)] 65038575 127694208 = true := by
  rw [slots]
  refine next_exp block39 ?_
  refine next_exp block43 ?_
  refine next_exp block46 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row49 : screen (nextPrime 18 0 344249177475 684591183360) 81 232 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row50 : screen (nextPrime 18 0 344249177475 684591183360) 313 216 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block48 : slots 18 81 1 [] 344249177475 684591183360 = true := by
  rw [slots]
  exact many_cert (L:=528) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=232) (n:=216) row49 row50)

set_option maxHeartbeats 6400000 in
lemma block51 : slots 18 81 1 [] 27195685020525 54091260875232 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block47 : slots 18 81 1 [(79,1,false)] 4357584525 8557389792 = true := by
  rw [slots]
  refine next_exp block48 ?_
  refine next_exp block51 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block52 : slots 18 81 1 [(79,1,false)] 291958163175 573346993920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block53 : slots 18 81 1 [(79,1,false)] 19561196932725 38414250470496 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block54 : slots 18 81 1 [(79,1,false)] 1310600194492575 2573754783401088 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block37 : slots 18 81 1 [(67,1,false),(79,1,false)] 970725 1877856 = true := by
  rw [slots]
  refine next_exp block38 ?_
  refine next_exp block47 ?_
  refine next_exp block52 ?_
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row58 : screen (nextPrime 18 0 220936039275 439273472000) 81 200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row59 : screen (nextPrime 18 0 220936039275 439273472000) 281 230 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block57 : slots 18 81 1 [] 220936039275 439273472000 = true := by
  rw [slots]
  exact many_cert (L:=510) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=200) (n:=230) row58 row59)

set_option maxHeartbeats 6400000 in
lemma block60 : slots 18 81 1 [] 17453947102725 34708095206400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block61 : slots 18 81 1 [] 1378861821115275 2741945012224000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block56 : slots 18 81 1 [(79,1,false)] 2796658725 5490918400 = true := by
  rw [slots]
  refine next_exp block57 ?_
  refine next_exp block60 ?_
  refine next_exp block61 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block62 : slots 18 81 1 [(79,1,false)] 187376134575 367972281600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block63 : slots 18 81 1 [(79,1,false)] 12554201016525 24654223616000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block64 : slots 18 81 1 [(79,1,false)] 841131468107175 1651833063020800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block55 : slots 18 81 1 [(67,1,false),(79,1,false)] 41741175 80748800 = true := by
  rw [slots]
  refine next_exp block56 ?_
  refine next_exp block62 ?_
  refine next_exp block63 ?_
  refine next_exp block64 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block65 : slots 18 81 1 [(67,1,false),(79,1,false)] 1794870525 3472199392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block66 : slots 18 81 1 [(67,1,false),(79,1,false)] 77179432575 149304574848 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block67 : slots 18 81 1 [(67,1,false),(79,1,false)] 3318715600725 6420096719456 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block68 : slots 18 81 1 [(67,1,false),(79,1,false)] 142704770831175 276064158937600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 18 81 1 [(43,1,false),(67,1,false),(79,1,false)] 525 992 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block37 ?_
  refine next_exp block55 ?_
  refine next_exp block65 ?_
  refine next_exp block66 ?_
  refine next_exp block67 ?_
  refine next_exp block68 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block2 : slots 18 81 1 [(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 75 124 = true := by
  rw [slots]
  exact unchanged block3

set_option maxHeartbeats 6400000 in
lemma block1 : slots 18 81 1 [(5,2,true),(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 3 4 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all507 : slots 18 81 1 [(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false),(79,1,false)] 81 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 81 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^2 * (7:ℕ)^1 * (43:ℕ)^t3 * (67:ℕ)^t4 * (79:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(81^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (79:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (67:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (43:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^2 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all507 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (e:=2) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=43) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=67) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=79) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 2
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 43 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 67 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 79 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=67) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 81 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) 2 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=43) t3 hx (by decide) (by omega))).mul_left (cp (p:=67) t4 hx (by decide) (by omega))).mul_left (cp (p:=79) t5 hx (by decide) (by omega)))
  obtain ⟨den3,dm3,po3⟩ := lift_dense start (by decide : 1 < 43) (dvd_refl 119489475) res43 (by decide : 0 < (119489475:ℕ)) (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 67) dm3 res67 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 79) dm4 res79 po4 (by decide +kernel) (t5-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 43 1 t3 le3,factor 67 1 t4 le4,factor 79 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 81) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part1

namespace Part2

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
lemma row7 : screen (nextPrime 18 0 125539575 249317376) 85 78 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row8 : screen (nextPrime 18 0 125539575 249317376) 163 36 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row9 : screen (nextPrime 18 0 125539575 249317376) 199 198 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row10 : screen (nextPrime 18 0 125539575 249317376) 397 31 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 18 85 1 [] 125539575 249317376 = true := by
  rw [slots]
  exact many_cert (L:=427) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=114) (n:=229) (window_cat (m:=78) (n:=36) row7 row8) (window_cat (m:=198) (n:=31) row9 row10))

set_option maxHeartbeats 6400000 in
lemma row12 : screen (nextPrime 18 0 10419784725 20696310272) 85 94 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row13 : screen (nextPrime 18 0 10419784725 20696310272) 179 174 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row14 : screen (nextPrime 18 0 10419784725 20696310272) 353 84 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 18 85 1 [] 10419784725 20696310272 = true := by
  rw [slots]
  exact many_cert (L:=436) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=94) (n:=258) row12 (window_cat (m:=174) (n:=84) row13 row14))

set_option maxHeartbeats 6400000 in
lemma block15 : slots 18 85 1 [] 864842132175 1717796720640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 18 85 1 [] 71781896970525 142577130781184 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 18 85 1 [(83,1,false)] 1512525 2968064 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block11 ?_
  refine next_exp block15 ?_
  refine next_exp block16 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row19 : screen (nextPrime 18 0 8411151525 16707930624) 85 78 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row20 : screen (nextPrime 18 0 8411151525 16707930624) 163 76 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row21 : screen (nextPrime 18 0 8411151525 16707930624) 239 203 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 18 85 1 [] 8411151525 16707930624 = true := by
  rw [slots]
  exact many_cert (L:=441) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=78) (n:=279) row19 (window_cat (m:=76) (n:=203) row20 row21))

set_option maxHeartbeats 6400000 in
lemma block22 : slots 18 85 1 [] 698125576575 1386957145728 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 18 85 1 [] 57944422855725 115117641999360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 18 85 1 [(83,1,false)] 101339175 198903936 = true := by
  rw [slots]
  refine next_exp block18 ?_
  refine next_exp block22 ?_
  refine next_exp block23 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block25 : slots 18 85 1 [] 563547152175 1119435018240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block26 : slots 18 85 1 [] 46774413630525 92926433121280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 18 85 1 [(83,1,false)] 6789724725 13326607360 = true := by
  rw [slots]
  refine next_exp block25 ?_
  refine next_exp block26 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block27 : slots 18 85 1 [(83,1,false)] 454911556575 892882736768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 18 85 1 [(83,1,false)] 30479074290525 59823143407104 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 18 85 1 [(67,1,false),(83,1,false)] 22575 43648 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block17 ?_
  refine next_exp block24 ?_
  refine next_exp block27 ?_
  refine next_exp block28 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row32 : screen (nextPrime 18 0 5398201725 10726313472) 85 94 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row33 : screen (nextPrime 18 0 5398201725 10726313472) 179 90 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row34 : screen (nextPrime 18 0 5398201725 10726313472) 269 194 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 18 85 1 [] 5398201725 10726313472 = true := by
  rw [slots]
  exact many_cert (L:=462) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=94) (n:=284) row32 (window_cat (m:=90) (n:=194) row33 row34))

set_option maxHeartbeats 6400000 in
lemma row36 : screen (nextPrime 18 0 448050743175 890411712384) 85 304 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row37 : screen (nextPrime 18 0 448050743175 890411712384) 389 84 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 18 85 1 [] 448050743175 890411712384 = true := by
  rw [slots]
  exact many_cert (L:=472) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=304) (n:=84) row36 row37)

set_option maxHeartbeats 6400000 in
lemma block38 : slots 18 85 1 [] 37188211683525 73904299822080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 18 85 1 [(83,1,false)] 65038575 127694208 = true := by
  rw [slots]
  refine next_exp block31 ?_
  refine next_exp block35 ?_
  refine next_exp block38 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row41 : screen (nextPrime 18 0 361679515575 718820742528) 85 316 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row42 : screen (nextPrime 18 0 361679515575 718820742528) 401 78 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 18 85 1 [] 361679515575 718820742528 = true := by
  rw [slots]
  exact many_cert (L:=478) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=316) (n:=78) row41 row42)

set_option maxHeartbeats 6400000 in
lemma block43 : slots 18 85 1 [] 30019399792725 59670679019616 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block39 : slots 18 85 1 [(83,1,false)] 4357584525 8557389792 = true := by
  rw [slots]
  refine next_exp block40 ?_
  refine next_exp block43 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block44 : slots 18 85 1 [(83,1,false)] 291958163175 573346993920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block45 : slots 18 85 1 [(83,1,false)] 19561196932725 38414250470496 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block46 : slots 18 85 1 [(83,1,false)] 1310600194492575 2573754783401088 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 18 85 1 [(67,1,false),(83,1,false)] 970725 1877856 = true := by
  rw [slots]
  refine next_exp block30 ?_
  refine next_exp block39 ?_
  refine next_exp block44 ?_
  refine next_exp block45 ?_
  refine next_exp block46 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row50 : screen (nextPrime 18 0 232122674175 461237145600) 85 232 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row51 : screen (nextPrime 18 0 232122674175 461237145600) 317 146 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 18 85 1 [] 232122674175 461237145600 = true := by
  rw [slots]
  exact many_cert (L:=462) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=232) (n:=146) row50 row51)

set_option maxHeartbeats 6400000 in
lemma block52 : slots 18 85 1 [] 19266181956525 38288174003200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block53 : slots 18 85 1 [] 1599093102391575 3177923933184000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block48 : slots 18 85 1 [(83,1,false)] 2796658725 5490918400 = true := by
  rw [slots]
  refine next_exp block49 ?_
  refine next_exp block52 ?_
  refine next_exp block53 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block54 : slots 18 85 1 [(83,1,false)] 187376134575 367972281600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block55 : slots 18 85 1 [(83,1,false)] 12554201016525 24654223616000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block56 : slots 18 85 1 [(83,1,false)] 841131468107175 1651833063020800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block47 : slots 18 85 1 [(67,1,false),(83,1,false)] 41741175 80748800 = true := by
  rw [slots]
  refine next_exp block48 ?_
  refine next_exp block54 ?_
  refine next_exp block55 ?_
  refine next_exp block56 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block57 : slots 18 85 1 [(67,1,false),(83,1,false)] 1794870525 3472199392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block58 : slots 18 85 1 [(67,1,false),(83,1,false)] 77179432575 149304574848 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block59 : slots 18 85 1 [(67,1,false),(83,1,false)] 3318715600725 6420096719456 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block60 : slots 18 85 1 [(67,1,false),(83,1,false)] 142704770831175 276064158937600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 18 85 1 [(43,1,false),(67,1,false),(83,1,false)] 525 992 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block29 ?_
  refine next_exp block47 ?_
  refine next_exp block57 ?_
  refine next_exp block58 ?_
  refine next_exp block59 ?_
  refine next_exp block60 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block2 : slots 18 85 1 [(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 75 124 = true := by
  rw [slots]
  exact unchanged block3

set_option maxHeartbeats 6400000 in
lemma block1 : slots 18 85 1 [(5,2,true),(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 3 4 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all507 : slots 18 85 1 [(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false),(83,1,false)] 85 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 85 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^2 * (7:ℕ)^1 * (43:ℕ)^t3 * (67:ℕ)^t4 * (83:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(85^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (83:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (67:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (43:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^2 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all507 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (e:=2) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=43) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=67) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=83) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 2
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 43 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 67 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 83 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=67) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 85 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) 2 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=43) t3 hx (by decide) (by omega))).mul_left (cp (p:=67) t4 hx (by decide) (by omega))).mul_left (cp (p:=83) t5 hx (by decide) (by omega)))
  obtain ⟨den3,dm3,po3⟩ := lift_dense start (by decide : 1 < 43) (dvd_refl 125539575) res43 (by decide : 0 < (125539575:ℕ)) (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 67) dm3 res67 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 83) dm4 res83 po4 (by decide +kernel) (t5-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 43 1 t3 le3,factor 67 1 t4 le4,factor 83 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 85) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part2

namespace Part3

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
lemma row7 : screen (nextPrime 18 0 134614725 267125760) 91 36 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row8 : screen (checkP 18 17096070075 34192097280) 129 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row9 : screen (checkP 18 17096070075 34192097280) 31129 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row10 : screen (checkP 18 17096070075 34192097280) 62129 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row11 : screen (checkP 18 17096070075 34192097280) 93129 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row12 : screen (checkP 18 17096070075 34192097280) 124129 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row13 : screen (checkP 18 17096070075 34192097280) 155129 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row14 : screen (checkP 18 17096070075 34192097280) 186129 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row15 : screen (checkP 18 17096070075 34192097280) 217129 24725 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row16 : scan 18 0 129 17096070075 34192097280 = true := by
  exact pair_cert (L:=241853) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=124000) (n:=117725) (window_cat (m:=62000) (n:=62000) (window_cat (m:=31000) (n:=31000) row8 row9) (window_cat (m:=31000) (n:=31000) row10 row11)) (window_cat (m:=62000) (n:=55725) (window_cat (m:=31000) (n:=31000) row12 row13) (window_cat (m:=31000) (n:=24725) row14 row15)))

set_option maxHeartbeats 6400000 in
lemma row17 : scan 18 0 129 2171200899525 4342663480320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row18 : scan 18 0 129 275742514239675 551518529126400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row19 : scan 18 0 129 35019299308438725 70042853466178560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row20 : nextPrime 18 0 134614725 267125760 127 = true := by
  unfold nextPrime
  refine next_exp row16 ?_
  refine next_exp row17 ?_
  refine next_exp row18 ?_
  refine next_exp row19 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row21 : screen (nextPrime 18 0 134614725 267125760) 127 1 = true := by
  exact window_one row20

set_option maxHeartbeats 6400000 in
lemma row22 : screen (nextPrime 18 0 134614725 267125760) 128 11 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row23 : screen (nextPrime 18 0 134614725 267125760) 139 40 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row24 : screen (nextPrime 18 0 134614725 267125760) 179 205 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 18 91 1 [] 134614725 267125760 = true := by
  rw [slots]
  exact many_cert (L:=383) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=37) (n:=256) (window_cat (m:=36) (n:=1) row7 row21) (window_cat (m:=11) (n:=245) row22 (window_cat (m:=40) (n:=205) row23 row24)))

set_option maxHeartbeats 6400000 in
lemma row26 : screen (nextPrime 18 0 11980710525 23777160704) 91 60 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row27 : screen (nextPrime 18 0 11980710525 23777160704) 151 196 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row28 : screen (nextPrime 18 0 11980710525 23777160704) 347 44 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 18 91 1 [] 11980710525 23777160704 = true := by
  rw [slots]
  exact many_cert (L:=390) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=60) (n:=240) row26 (window_cat (m:=196) (n:=44) row27 row28))

set_option maxHeartbeats 6400000 in
lemma block29 : slots 18 91 1 [] 1066283236725 2116170270720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 18 91 1 [] 94899208068525 188339157062144 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 18 91 1 [(89,1,false)] 1512525 2968064 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block25 ?_
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row33 : screen (nextPrime 18 0 9019186575 17901354240) 91 48 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row34 : screen (nextPrime 18 0 9019186575 17901354240) 139 84 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row35 : screen (nextPrime 18 0 9019186575 17901354240) 223 172 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 18 91 1 [] 9019186575 17901354240 = true := by
  rw [slots]
  exact many_cert (L:=394) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=48) (n:=256) row33 (window_cat (m:=84) (n:=172) row34 row35))

set_option maxHeartbeats 6400000 in
lemma block36 : slots 18 91 1 [] 802707605175 1593419431296 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block37 : slots 18 91 1 [] 71440976860575 141814528289280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 18 91 1 [(89,1,false)] 101339175 198903936 = true := by
  rw [slots]
  refine next_exp block32 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block38 : slots 18 91 1 [(89,1,false)] 6789724725 13326607360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block39 : slots 18 91 1 [(89,1,false)] 454911556575 892882736768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 18 91 1 [(89,1,false)] 30479074290525 59823143407104 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 18 91 1 [(67,1,false),(89,1,false)] 22575 43648 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block31 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row44 : screen (nextPrime 18 0 5788433175 11492478720) 91 48 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row45 : screen (nextPrime 18 0 5788433175 11492478720) 139 28 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row46 : screen (nextPrime 18 0 5788433175 11492478720) 167 216 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row47 : screen (nextPrime 18 0 5788433175 11492478720) 383 29 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 18 91 1 [] 5788433175 11492478720 = true := by
  rw [slots]
  exact many_cert (L:=411) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=76) (n:=245) (window_cat (m:=48) (n:=28) row44 row45) (window_cat (m:=216) (n:=29) row46 row47))

set_option maxHeartbeats 6400000 in
lemma block48 : slots 18 91 1 [] 515170552575 1022958300288 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 18 91 1 [] 45850179179175 91043416419840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 18 91 1 [(89,1,false)] 65038575 127694208 = true := by
  rw [slots]
  refine next_exp block43 ?_
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block50 : slots 18 91 1 [(89,1,false)] 4357584525 8557389792 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block51 : slots 18 91 1 [(89,1,false)] 291958163175 573346993920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block52 : slots 18 91 1 [(89,1,false)] 19561196932725 38414250470496 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block53 : slots 18 91 1 [(89,1,false)] 1310600194492575 2573754783401088 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 18 91 1 [(67,1,false),(89,1,false)] 970725 1877856 = true := by
  rw [slots]
  refine next_exp block42 ?_
  refine next_exp block50 ?_
  refine next_exp block51 ?_
  refine next_exp block52 ?_
  refine next_exp block53 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row57 : screen (nextPrime 18 0 248902626525 494182656000) 91 256 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row58 : screen (nextPrime 18 0 248902626525 494182656000) 347 66 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block56 : slots 18 91 1 [] 248902626525 494182656000 = true := by
  rw [slots]
  exact many_cert (L:=412) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=256) (n:=66) row57 row58)

set_option maxHeartbeats 6400000 in
lemma block59 : slots 18 91 1 [] 22152333760725 43987747302400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block55 : slots 18 91 1 [(89,1,false)] 2796658725 5490918400 = true := by
  rw [slots]
  refine next_exp block56 ?_
  refine next_exp block59 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block60 : slots 18 91 1 [(89,1,false)] 187376134575 367972281600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block61 : slots 18 91 1 [(89,1,false)] 12554201016525 24654223616000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block62 : slots 18 91 1 [(89,1,false)] 841131468107175 1651833063020800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block54 : slots 18 91 1 [(67,1,false),(89,1,false)] 41741175 80748800 = true := by
  rw [slots]
  refine next_exp block55 ?_
  refine next_exp block60 ?_
  refine next_exp block61 ?_
  refine next_exp block62 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block63 : slots 18 91 1 [(67,1,false),(89,1,false)] 1794870525 3472199392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block64 : slots 18 91 1 [(67,1,false),(89,1,false)] 77179432575 149304574848 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block65 : slots 18 91 1 [(67,1,false),(89,1,false)] 3318715600725 6420096719456 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block66 : slots 18 91 1 [(67,1,false),(89,1,false)] 142704770831175 276064158937600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 18 91 1 [(43,1,false),(67,1,false),(89,1,false)] 525 992 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block41 ?_
  refine next_exp block54 ?_
  refine next_exp block63 ?_
  refine next_exp block64 ?_
  refine next_exp block65 ?_
  refine next_exp block66 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block2 : slots 18 91 1 [(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 75 124 = true := by
  rw [slots]
  exact unchanged block3

set_option maxHeartbeats 6400000 in
lemma block1 : slots 18 91 1 [(5,2,true),(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 3 4 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all507 : slots 18 91 1 [(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false),(89,1,false)] 91 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 91 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^2 * (7:ℕ)^1 * (43:ℕ)^t3 * (67:ℕ)^t4 * (89:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(91^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (89:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (67:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (43:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^2 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all507 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (e:=2) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=43) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=67) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=89) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 2
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 43 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 67 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 89 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=67) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 91 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) 2 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=43) t3 hx (by decide) (by omega))).mul_left (cp (p:=67) t4 hx (by decide) (by omega))).mul_left (cp (p:=89) t5 hx (by decide) (by omega)))
  obtain ⟨den3,dm3,po3⟩ := lift_dense start (by decide : 1 < 43) (dvd_refl 134614725) res43 (by decide : 0 < (134614725:ℕ)) (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 67) dm3 res67 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 89) dm4 res89 po4 (by decide +kernel) (t5-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 43 1 t3 le3,factor 67 1 t4 le4,factor 89 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 91) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part3

namespace Part4

def small : List ℕ := [1, 3, 5, 7, 15, 21, 25]
def middle : List ℕ := [35, 43, 67, 75, 101, 105, 129, 175, 201, 215, 301, 303, 335, 469, 505, 525, 645, 707, 903, 1005, 1075, 1407, 1505, 1515, 1675, 2121, 2345, 2525, 2881, 3225, 3535, 4343, 4515, 5025, 6767, 7035, 7525, 7575, 8643, 10605, 11725, 13029, 14405, 17675, 20167, 20301, 21715, 22575, 30401, 33835, 35175, 43215, 47369, 53025, 60501, 65145, 72025, 91203, 100835, 101505, 108575, 142107, 152005, 169175, 216075, 236845, 290981, 302505, 325725, 456015, 504175, 507525, 710535, 760025, 872943, 1184225, 1454905, 1512525, 2036867, 2280075, 3552675, 4364715, 6110601, 7274525, 10184335, 21823575, 30553005, 50921675]

set_option maxHeartbeats 1600000 in
lemma start : Dense 18 152765025 :=
  checked small middle 18 (152765025/2) 42 152765025 (by decide +kernel) (by decide +kernel)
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


lemma res43 : Rep 152765025 43 60 :=
  rep_checked 152765025 43 60 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 45, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 57, 15, 16, 60, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res67 : Rep 152765025 67 84 :=
  rep_checked 152765025 67 84 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 69, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 81, 15, 16, 84, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res101 : Rep 152765025 101 118 :=
  rep_checked 152765025 101 118 [1, 3, 5, 7, 15, 21, 25, 35, 43] (fun i => ([0, 1, 103, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 115, 15, 16, 118, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma row7 : screen (nextPrime 18 0 152765025 302742528) 103 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row8 : screen (checkP 18 16651387725 33301678080) 111 31000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row9 : screen (checkP 18 16651387725 33301678080) 31111 29584 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row10 : scan 18 0 111 16651387725 33301678080 = true := by
  exact pair_cert (L:=60694) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=31000) (n:=29584) row8 row9)

set_option maxHeartbeats 6400000 in
lemma row11 : scan 18 0 111 1815001262025 3630185653248 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row12 : scan 18 0 111 197835137560725 395690538946560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row13 : scan 18 0 111 21564029994119025 43130269047917568 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row14 : nextPrime 18 0 152765025 302742528 109 = true := by
  unfold nextPrime
  refine next_exp row10 ?_
  refine next_exp row11 ?_
  refine next_exp row12 ?_
  refine next_exp row13 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row15 : screen (nextPrime 18 0 152765025 302742528) 109 1 = true := by
  exact window_one row14

set_option maxHeartbeats 6400000 in
lemma row16 : screen (nextPrime 18 0 152765025 302742528) 110 41 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row17 : screen (nextPrime 18 0 152765025 302742528) 151 178 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 18 103 1 [] 152765025 302742528 = true := by
  rw [slots]
  exact many_cert (L:=328) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=7) (n:=219) (window_cat (m:=6) (n:=1) row7 row15) (window_cat (m:=41) (n:=178) row16 row17))

set_option maxHeartbeats 6400000 in
lemma row19 : screen (nextPrime 18 0 15429267525 30579963392) 103 130 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row20 : screen (nextPrime 18 0 15429267525 30579963392) 233 100 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 18 103 1 [] 15429267525 30579963392 = true := by
  rw [slots]
  exact many_cert (L:=332) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=130) (n:=100) row19 row20)

set_option maxHeartbeats 6400000 in
lemma block21 : slots 18 103 1 [] 1558356020025 3088579270656 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 18 103 1 [] 157393958022525 311946509304320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 18 103 1 [(101,1,false)] 1512525 2968064 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block18 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row25 : screen (nextPrime 18 0 10235256675 20288201472) 103 64 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row26 : screen (nextPrime 18 0 10235256675 20288201472) 167 170 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 18 103 1 [] 10235256675 20288201472 = true := by
  rw [slots]
  exact many_cert (L:=336) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=64) (n:=170) row25 row26)

set_option maxHeartbeats 6400000 in
lemma block27 : slots 18 103 1 [] 1033760924175 2049307252608 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 18 103 1 [] 104409853341675 206980231417344 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 18 103 1 [(101,1,false)] 101339175 198903936 = true := by
  rw [slots]
  refine next_exp block24 ?_
  refine next_exp block27 ?_
  refine next_exp block28 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block29 : slots 18 103 1 [(101,1,false)] 6789724725 13326607360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 18 103 1 [(101,1,false)] 454911556575 892882736768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 18 103 1 [(101,1,false)] 30479074290525 59823143407104 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 18 103 1 [(67,1,false),(101,1,false)] 22575 43648 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block23 ?_
  refine next_exp block29 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row35 : screen (nextPrime 18 0 6568896075 13024809216) 103 136 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row36 : screen (nextPrime 18 0 6568896075 13024809216) 239 110 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 18 103 1 [] 6568896075 13024809216 = true := by
  rw [slots]
  exact many_cert (L:=348) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=136) (n:=110) row35 row36)

set_option maxHeartbeats 6400000 in
lemma block37 : slots 18 103 1 [] 663458503575 1315633425024 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 18 103 1 [] 67009308861075 132879103621632 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 18 103 1 [(101,1,false)] 65038575 127694208 = true := by
  rw [slots]
  refine next_exp block34 ?_
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block39 : slots 18 103 1 [(101,1,false)] 4357584525 8557389792 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 18 103 1 [(101,1,false)] 291958163175 573346993920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 18 103 1 [(101,1,false)] 19561196932725 38414250470496 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 18 103 1 [(67,1,false),(101,1,false)] 970725 1877856 = true := by
  rw [slots]
  refine next_exp block33 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  refine next_exp block41 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block43 : slots 18 103 1 [(101,1,false)] 2796658725 5490918400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 18 103 1 [(101,1,false)] 187376134575 367972281600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block45 : slots 18 103 1 [(101,1,false)] 12554201016525 24654223616000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block46 : slots 18 103 1 [(101,1,false)] 841131468107175 1651833063020800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 18 103 1 [(67,1,false),(101,1,false)] 41741175 80748800 = true := by
  rw [slots]
  refine next_exp block43 ?_
  refine next_exp block44 ?_
  refine next_exp block45 ?_
  refine next_exp block46 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block47 : slots 18 103 1 [(67,1,false),(101,1,false)] 1794870525 3472199392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block48 : slots 18 103 1 [(67,1,false),(101,1,false)] 77179432575 149304574848 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 18 103 1 [(67,1,false),(101,1,false)] 3318715600725 6420096719456 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block50 : slots 18 103 1 [(67,1,false),(101,1,false)] 142704770831175 276064158937600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 18 103 1 [(43,1,false),(67,1,false),(101,1,false)] 525 992 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block32 ?_
  refine next_exp block42 ?_
  refine next_exp block47 ?_
  refine next_exp block48 ?_
  refine next_exp block49 ?_
  refine next_exp block50 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block2 : slots 18 103 1 [(7,1,true),(43,1,false),(67,1,false),(101,1,false)] 75 124 = true := by
  rw [slots]
  exact unchanged block3

set_option maxHeartbeats 6400000 in
lemma block1 : slots 18 103 1 [(5,2,true),(7,1,true),(43,1,false),(67,1,false),(101,1,false)] 3 4 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all507 : slots 18 103 1 [(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false),(101,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false),(101,1,false)] 103 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 103 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^2 * (7:ℕ)^1 * (43:ℕ)^t3 * (67:ℕ)^t4 * (101:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(103^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (101:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (67:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (43:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^2 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all507 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (e:=2) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=43) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=67) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=101) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 2
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 43 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 67 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 101 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=67) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 103 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) 2 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=43) t3 hx (by decide) (by omega))).mul_left (cp (p:=67) t4 hx (by decide) (by omega))).mul_left (cp (p:=101) t5 hx (by decide) (by omega)))
  obtain ⟨den3,dm3,po3⟩ := lift_dense start (by decide : 1 < 43) (dvd_refl 152765025) res43 (by decide : 0 < (152765025:ℕ)) (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 67) dm3 res67 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 101) dm4 res101 po4 (by decide +kernel) (t5-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 43 1 t3 le3,factor 67 1 t4 le4,factor 101 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 103) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part4

namespace Part5

def small : List ℕ := [1, 3, 5, 7, 15, 21, 25]
def middle : List ℕ := [35, 43, 67, 75, 103, 105, 129, 175, 201, 215, 301, 309, 335, 469, 515, 525, 645, 721, 903, 1005, 1075, 1407, 1505, 1545, 1675, 2163, 2345, 2575, 2881, 3225, 3605, 4429, 4515, 5025, 6901, 7035, 7525, 7725, 8643, 10815, 11725, 13287, 14405, 18025, 20167, 20703, 22145, 22575, 31003, 34505, 35175, 43215, 48307, 54075, 60501, 66435, 72025, 93009, 100835, 103515, 110725, 144921, 155015, 172525, 216075, 241535, 296743, 302505, 332175, 465045, 504175, 517575, 724605, 775075, 890229, 1207675, 1483715, 1512525, 2077201, 2325225, 3623025, 4451145, 6231603, 7418575, 10386005, 22255725, 31158015, 51930025]

set_option maxHeartbeats 1600000 in
lemma start : Dense 18 155790075 :=
  checked small middle 18 (155790075/2) 42 155790075 (by decide +kernel) (by decide +kernel)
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


lemma res43 : Rep 155790075 43 60 :=
  rep_checked 155790075 43 60 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 45, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 57, 15, 16, 60, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res67 : Rep 155790075 67 84 :=
  rep_checked 155790075 67 84 [1, 3, 5, 7, 15, 21, 25, 35] (fun i => ([0, 1, 69, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 81, 15, 16, 84, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res103 : Rep 155790075 103 120 :=
  rep_checked 155790075 103 120 [1, 3, 5, 7, 15, 21, 25, 35, 43] (fun i => ([0, 1, 105, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 117, 15, 16, 120, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma row7 : screen (nextPrime 18 0 155790075 308678656) 105 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row8 : screen (nextPrime 18 0 155790075 308678656) 109 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row9 : screen (nextPrime 18 0 155790075 308678656) 113 54 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row10 : screen (nextPrime 18 0 155790075 308678656) 167 156 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 18 105 1 [] 155790075 308678656 = true := by
  rw [slots]
  exact many_cert (L:=322) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=8) (n:=210) (window_cat (m:=4) (n:=4) row7 row8) (window_cat (m:=54) (n:=156) row9 row10))

set_option maxHeartbeats 6400000 in
lemma row12 : screen (nextPrime 18 0 16046377725 31796869632) 105 52 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row13 : screen (nextPrime 18 0 16046377725 31796869632) 157 169 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 18 105 1 [] 16046377725 31796869632 = true := by
  rw [slots]
  exact many_cert (L:=325) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=52) (n:=169) row12 row13)

set_option maxHeartbeats 6400000 in
lemma block14 : slots 18 105 1 [] 1652776905675 3275080540160 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 18 105 1 [] 170236021284525 337333298604544 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 18 105 1 [(103,1,false)] 1512525 2968064 = true := by
  rw [slots]
  refine next_exp block6 ?_
  refine next_exp block11 ?_
  refine next_exp block14 ?_
  refine next_exp block15 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row18 : screen (nextPrime 18 0 10437935025 20686009344) 105 22 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row19 : screen (nextPrime 18 0 10437935025 20686009344) 127 203 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 18 105 1 [] 10437935025 20686009344 = true := by
  rw [slots]
  exact many_cert (L:=329) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=22) (n:=203) row18 row19)

set_option maxHeartbeats 6400000 in
lemma block20 : slots 18 105 1 [] 1075107307575 2130857866368 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block21 : slots 18 105 1 [] 110736052680225 219478559139840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 18 105 1 [(103,1,false)] 101339175 198903936 = true := by
  rw [slots]
  refine next_exp block17 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block22 : slots 18 105 1 [(103,1,false)] 6789724725 13326607360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 18 105 1 [(103,1,false)] 454911556575 892882736768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 18 105 1 [(103,1,false)] 30479074290525 59823143407104 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 18 105 1 [(67,1,false),(103,1,false)] 22575 43648 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block16 ?_
  refine next_exp block22 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row28 : screen (nextPrime 18 0 6698973225 13280197632) 105 22 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row29 : screen (nextPrime 18 0 6698973225 13280197632) 127 180 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row30 : screen (nextPrime 18 0 6698973225 13280197632) 307 35 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 18 105 1 [] 6698973225 13280197632 = true := by
  rw [slots]
  exact many_cert (L:=341) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=22) (n:=215) row28 (window_cat (m:=180) (n:=35) row29 row30))

set_option maxHeartbeats 6400000 in
lemma block31 : slots 18 105 1 [] 689994242175 1367988050304 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 18 105 1 [] 71069406944025 140902896875520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block26 : slots 18 105 1 [(103,1,false)] 65038575 127694208 = true := by
  rw [slots]
  refine next_exp block27 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block33 : slots 18 105 1 [(103,1,false)] 4357584525 8557389792 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 18 105 1 [(103,1,false)] 291958163175 573346993920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 18 105 1 [(103,1,false)] 19561196932725 38414250470496 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 18 105 1 [(67,1,false),(103,1,false)] 970725 1877856 = true := by
  rw [slots]
  refine next_exp block26 ?_
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block37 : slots 18 105 1 [(103,1,false)] 2796658725 5490918400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 18 105 1 [(103,1,false)] 187376134575 367972281600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block39 : slots 18 105 1 [(103,1,false)] 12554201016525 24654223616000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 18 105 1 [(103,1,false)] 841131468107175 1651833063020800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block36 : slots 18 105 1 [(67,1,false),(103,1,false)] 41741175 80748800 = true := by
  rw [slots]
  refine next_exp block37 ?_
  refine next_exp block38 ?_
  refine next_exp block39 ?_
  refine next_exp block40 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block41 : slots 18 105 1 [(67,1,false),(103,1,false)] 1794870525 3472199392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 18 105 1 [(67,1,false),(103,1,false)] 77179432575 149304574848 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 18 105 1 [(67,1,false),(103,1,false)] 3318715600725 6420096719456 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 18 105 1 [(67,1,false),(103,1,false)] 142704770831175 276064158937600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 18 105 1 [(43,1,false),(67,1,false),(103,1,false)] 525 992 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block25 ?_
  refine next_exp block36 ?_
  refine next_exp block41 ?_
  refine next_exp block42 ?_
  refine next_exp block43 ?_
  refine next_exp block44 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block2 : slots 18 105 1 [(7,1,true),(43,1,false),(67,1,false),(103,1,false)] 75 124 = true := by
  rw [slots]
  exact unchanged block3

set_option maxHeartbeats 6400000 in
lemma block1 : slots 18 105 1 [(5,2,true),(7,1,true),(43,1,false),(67,1,false),(103,1,false)] 3 4 = true := by
  rw [slots]
  exact unchanged block2

set_option maxHeartbeats 6400000 in
lemma all507 : slots 18 105 1 [(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false),(103,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false),(103,1,false)] 105 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 105 ys := hy
  let X := 1 * (3:ℕ)^1 * (5:ℕ)^2 * (7:ℕ)^1 * (43:ℕ)^t3 * (67:ℕ)^t4 * (103:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(105^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (103:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (67:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (43:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^2 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=1) (e:=1) (by decide) all507 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=2) (e:=2) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab2 (by decide) (fun _ => rfl) b3
  have tab4 := pick_slot (p:=43) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=67) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=103) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 1
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp1 (by decide) (by decide))) su1 2
  have hp2 : Nat.Prime 7 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp2 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp2 (by decide) (by decide))) su2 1
  have hp3 : Nat.Prime 43 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 67 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 103 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=5) 2 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=43) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=67) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 105 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 1 hx (by decide) (by omega))).mul_left (cp (p:=5) 2 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=43) t3 hx (by decide) (by omega))).mul_left (cp (p:=67) t4 hx (by decide) (by omega))).mul_left (cp (p:=103) t5 hx (by decide) (by omega)))
  obtain ⟨den3,dm3,po3⟩ := lift_dense start (by decide : 1 < 43) (dvd_refl 155790075) res43 (by decide : 0 < (155790075:ℕ)) (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 67) dm3 res67 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 103) dm4 res103 po4 (by decide +kernel) (t5-1)
  have full : Dense 18 X := by
    unfold X
    rw [factor 43 1 t3 le3,factor 67 1 t4 le4,factor 103 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 105) (by decide : 0 < 18) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part5

end FillExcess

open FillExcess

set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  change (Close [(3,1,true),(5,2,true),(7,1,true),(43,1,false)] 69 5 ∧
    Close [(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false),(73,1,false)] 75 3 ∧
    Close [(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false),(97,1,false)] 99 3 ∧
    Close [(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false)] 105 4) → Close [(3,1,true),(5,2,true),(7,1,true),(43,1,false)] 63 5
  rintro ⟨h0,h1,h2,h3⟩
  exact (noPrime (K:=63) (L:=67) (by decide +kernel) (firstCut (p:=67) (r:=4) (D:=[(3,1,true),(5,2,true),(7,1,true),(43,1,false)]) (by decide) (noPrime (K:=69) (L:=71) (by decide +kernel) (firstCut (p:=71) (r:=3) (D:=[(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false)]) (by decide) Part0.result (firstCut (p:=73) (r:=3) (D:=[(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false)]) (by decide) h1 (noPrime (K:=75) (L:=79) (by decide +kernel) (firstCut (p:=79) (r:=3) (D:=[(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false)]) (by decide) Part1.result (noPrime (K:=81) (L:=83) (by decide +kernel) (firstCut (p:=83) (r:=3) (D:=[(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false)]) (by decide) Part2.result (noPrime (K:=85) (L:=89) (by decide +kernel) (firstCut (p:=89) (r:=3) (D:=[(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false)]) (by decide) Part3.result (noPrime (K:=91) (L:=97) (by decide +kernel) (firstCut (p:=97) (r:=3) (D:=[(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false)]) (by decide) h2 (noPrime (K:=99) (L:=101) (by decide +kernel) (firstCut (p:=101) (r:=3) (D:=[(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false)]) (by decide) Part4.result (firstCut (p:=103) (r:=3) (D:=[(3,1,true),(5,2,true),(7,1,true),(43,1,false),(67,1,false)]) (by decide) Part5.result h3)))))))))))))) h0))
