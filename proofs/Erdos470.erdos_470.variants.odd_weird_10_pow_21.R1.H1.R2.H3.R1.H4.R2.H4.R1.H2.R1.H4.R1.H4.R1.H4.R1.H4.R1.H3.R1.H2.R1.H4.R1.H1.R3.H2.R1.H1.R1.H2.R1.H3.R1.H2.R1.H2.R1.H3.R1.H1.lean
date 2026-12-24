import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
def middle : List ℕ := [57, 63, 81, 87, 133, 171, 189, 203, 243, 261, 399, 513, 551, 567, 609, 729, 783, 1197, 1539, 1653, 1701, 1827, 2349, 3591, 3857, 4617, 4959, 5103, 5481, 7047, 10773, 11571, 13851, 14877, 16443, 21141, 32319, 34713, 44631, 49329, 96957, 104139, 133893, 147987, 312417, 401679, 937251]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 2811753 :=
  checked small middle 19 (2811753/2) 79 2811753 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 2811753 7 13 :=
  rep_checked 2811753 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 2811753 19 37 :=
  rep_checked 2811753 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 2811753 29 47 :=
  rep_checked 2811753 29 47 [1, 3, 7, 9, 19, 21] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 49 3 [] 2811753 5246400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 49 3 [] 81540837 152320480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 49 3 [] 2364684273 4417468800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 19 49 3 [] 68575843917 128106770080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 19 49 3 [] 1988699473593 3715096507200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 49 3 [(29,1,false)] 96957 174880 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block5 ?_
  refine next_exp block6 ?_
  refine next_exp block7 ?_
  refine next_exp block8 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block10 : slots 19 49 3 [] 53423307 99943920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 19 49 3 [] 1549275903 2901705144 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 19 49 3 [] 44929001187 84152780640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 19 49 3 [] 1302941034423 2440433970024 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 19 49 3 [(29,1,false)] 1842183 3331464 = true := by
  rw [slots]
  refine next_exp block10 ?_
  refine next_exp block11 ?_
  refine next_exp block12 ?_
  refine next_exp block13 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block14 : slots 19 49 3 [(29,1,false)] 35001477 63306560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 49 3 [(29,1,false)] 665028063 1202833384 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 49 3 [(29,1,false)] 12635533197 22853843040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 19 49 3 [(29,1,false)] 240075130743 434223026504 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 49 3 [(19,1,false),(29,1,false)] 5103 8744 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block9 ?_
  refine next_exp block14 ?_
  refine next_exp block15 ?_
  refine next_exp block16 ?_
  refine next_exp block17 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row21 : screen (nextPrime 19 2 19682271 37380600) 49 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row22 : screen (nextPrime 19 1 1043160363 2018552400) 55 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row23 : screen (nextPrime 19 1 1043160363 2018552400) 61 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row24 : screen (nextPrime 19 1 1043160363 2018552400) 67 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row25 : screen (nextPrime 19 1 1043160363 2018552400) 79 45 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row26 : scan 19 2 55 1043160363 2018552400 = true := by
  exact many_cert (L:=123) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=12) (n:=57) (window_cat (m:=6) (n:=6) row22 row23) (window_cat (m:=12) (n:=45) row24 row25))

set_option maxHeartbeats 6400000 in
lemma row27 : screen (nextPrime 19 1 55287499239 107020657800) 55 18 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row28 : screen (nextPrime 19 1 55287499239 107020657800) 73 52 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row29 : scan 19 2 55 55287499239 107020657800 = true := by
  exact many_cert (L:=124) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=18) (n:=52) row27 row28)

set_option maxHeartbeats 6400000 in
lemma row30 : scan 19 2 55 2930237459667 5672132244000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row31 : nextPrime 19 2 19682271 37380600 53 = true := by
  unfold nextPrime
  refine next_exp row26 ?_
  refine next_exp row29 ?_
  refine next_exp row30 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row32 : screen (nextPrime 19 2 19682271 37380600) 53 1 = true := by
  exact window_one row31

set_option maxHeartbeats 6400000 in
lemma row33 : screen (nextPrime 19 2 19682271 37380600) 54 5 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row34 : screen (nextPrime 19 1 1161253989 2242836000) 61 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row35 : screen (nextPrime 19 1 1161253989 2242836000) 73 44 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row36 : scan 19 2 61 1161253989 2242836000 = true := by
  exact many_cert (L:=116) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=12) (n:=44) row34 row35)

set_option maxHeartbeats 6400000 in
lemma row37 : scan 19 2 61 68513985351 132364704600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row38 : scan 19 2 61 4042325135709 7809554952000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row39 : nextPrime 19 2 19682271 37380600 59 = true := by
  unfold nextPrime
  refine next_exp row36 ?_
  refine next_exp row37 ?_
  refine next_exp row38 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row40 : screen (nextPrime 19 2 19682271 37380600) 59 1 = true := by
  exact window_one row39

set_option maxHeartbeats 6400000 in
lemma row41 : screen (nextPrime 19 2 19682271 37380600) 60 1 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row42 : scan 19 2 63 1200618531 2317597200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row43 : scan 19 2 63 73237730391 141410809800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row44 : scan 19 2 63 4467501553851 8626096778400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row45 : nextPrime 19 2 19682271 37380600 61 = true := by
  unfold nextPrime
  refine next_exp row42 ?_
  refine next_exp row43 ?_
  refine next_exp row44 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row46 : screen (nextPrime 19 2 19682271 37380600) 61 1 = true := by
  exact window_one row45

set_option maxHeartbeats 6400000 in
lemma row47 : screen (nextPrime 19 2 19682271 37380600) 62 9 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row48 : screen (nextPrime 19 2 19682271 37380600) 71 29 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 19 49 3 [] 19682271 37380600 = true := by
  rw [slots]
  exact many_cert (L:=99) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=11) (n:=40) (window_cat (m:=5) (n:=6) (window_cat (m:=4) (n:=1) row21 row32) (window_cat (m:=5) (n:=1) row33 row40)) (window_cat (m:=2) (n:=38) (window_cat (m:=1) (n:=1) row41 row46) (window_cat (m:=9) (n:=29) row47 row48)))

set_option maxHeartbeats 6400000 in
lemma row50 : screen (nextPrime 19 2 570785859 1085283420) 49 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row51 : screen (nextPrime 19 1 30251650527 58605304680) 55 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row52 : screen (nextPrime 19 1 30251650527 58605304680) 67 36 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row53 : screen (nextPrime 19 1 30251650527 58605304680) 103 25 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row54 : scan 19 2 55 30251650527 58605304680 = true := by
  exact many_cert (L:=127) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=12) (n:=61) row51 (window_cat (m:=36) (n:=25) row52 row53))

set_option maxHeartbeats 6400000 in
lemma row55 : scan 19 2 55 1603337477931 3107166431460 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row56 : scan 19 2 55 84976886330343 164680906150800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row57 : nextPrime 19 2 570785859 1085283420 53 = true := by
  unfold nextPrime
  refine next_exp row54 ?_
  refine next_exp row55 ?_
  refine next_exp row56 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row58 : screen (nextPrime 19 2 570785859 1085283420) 53 1 = true := by
  exact window_one row57

set_option maxHeartbeats 6400000 in
lemma row59 : screen (nextPrime 19 2 570785859 1085283420) 54 5 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row60 : screen (nextPrime 19 1 33676365681 65117005200) 61 36 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row61 : screen (nextPrime 19 1 33676365681 65117005200) 97 24 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row62 : scan 19 2 61 33676365681 65117005200 = true := by
  exact many_cert (L:=120) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=36) (n:=24) row60 row61)

set_option maxHeartbeats 6400000 in
lemma row63 : scan 19 2 61 1986905575179 3842988590220 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row64 : nextPrime 19 2 570785859 1085283420 59 = true := by
  unfold nextPrime
  refine next_exp row62 ?_
  refine next_exp row63 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row65 : screen (nextPrime 19 2 570785859 1085283420) 59 1 = true := by
  exact window_one row64

set_option maxHeartbeats 6400000 in
lemma row66 : screen (nextPrime 19 2 570785859 1085283420) 60 7 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row67 : screen (nextPrime 19 2 570785859 1085283420) 67 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row68 : screen (nextPrime 19 2 570785859 1085283420) 73 29 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 19 49 3 [] 570785859 1085283420 = true := by
  rw [slots]
  exact many_cert (L:=101) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=10) (n:=43) (window_cat (m:=4) (n:=6) row50 (window_cat (m:=1) (n:=5) row58 row59)) (window_cat (m:=8) (n:=35) (window_cat (m:=1) (n:=7) row65 row66) (window_cat (m:=6) (n:=29) row67 row68)))

set_option maxHeartbeats 6400000 in
lemma row70 : screen (nextPrime 19 2 16552789911 31474465200) 49 10 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row71 : screen (nextPrime 19 2 16552789911 31474465200) 59 43 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block69 : slots 19 49 3 [] 16552789911 31474465200 = true := by
  rw [slots]
  exact many_cert (L:=101) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=10) (n:=43) row70 row71)

set_option maxHeartbeats 6400000 in
lemma block72 : slots 19 49 3 [] 480030907419 912760736820 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block19 : slots 19 49 3 [(29,1,false)] 678699 1246020 = true := by
  rw [slots]
  refine next_exp block20 ?_
  refine next_exp block49 ?_
  refine next_exp block69 ?_
  refine next_exp block72 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row75 : screen (nextPrime 19 2 373963149 712100430) 49 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row76 : screen (nextPrime 19 1 19820046897 38453423220) 55 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row77 : screen (nextPrime 19 1 19820046897 38453423220) 61 10 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row78 : screen (nextPrime 19 1 19820046897 38453423220) 71 30 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row79 : screen (nextPrime 19 1 19820046897 38453423220) 101 33 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row80 : scan 19 2 55 19820046897 38453423220 = true := by
  exact many_cert (L:=133) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=16) (n:=63) (window_cat (m:=6) (n:=10) row76 row77) (window_cat (m:=30) (n:=33) row78 row79))

set_option maxHeartbeats 6400000 in
lemma row81 : scan 19 2 55 1050462485541 2038743531090 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row82 : scan 19 2 55 55674511733673 108054119248200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row83 : nextPrime 19 2 373963149 712100430 53 = true := by
  unfold nextPrime
  refine next_exp row80 ?_
  refine next_exp row81 ?_
  refine next_exp row82 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row84 : screen (nextPrime 19 2 373963149 712100430) 53 1 = true := by
  exact window_one row83

set_option maxHeartbeats 6400000 in
lemma row85 : screen (nextPrime 19 2 373963149 712100430) 54 5 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row86 : screen (nextPrime 19 1 22063825791 42726025800) 61 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row87 : screen (nextPrime 19 1 22063825791 42726025800) 73 53 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row88 : scan 19 2 61 22063825791 42726025800 = true := by
  exact many_cert (L:=125) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=12) (n:=53) row86 row87)

set_option maxHeartbeats 6400000 in
lemma row89 : scan 19 2 61 1301765721669 2521547622630 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row90 : nextPrime 19 2 373963149 712100430 59 = true := by
  unfold nextPrime
  refine next_exp row88 ?_
  refine next_exp row89 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row91 : screen (nextPrime 19 2 373963149 712100430) 59 1 = true := by
  exact window_one row90

set_option maxHeartbeats 6400000 in
lemma row92 : screen (nextPrime 19 2 373963149 712100430) 60 1 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row93 : scan 19 2 63 22811752089 44150226660 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row94 : scan 19 2 63 1391516877429 2693875926690 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row95 : nextPrime 19 2 373963149 712100430 61 = true := by
  unfold nextPrime
  refine next_exp row93 ?_
  refine next_exp row94 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row96 : screen (nextPrime 19 2 373963149 712100430) 61 1 = true := by
  exact window_one row95

set_option maxHeartbeats 6400000 in
lemma row97 : screen (nextPrime 19 2 373963149 712100430) 62 9 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row98 : screen (nextPrime 19 2 373963149 712100430) 71 26 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row99 : screen (nextPrime 19 2 373963149 712100430) 97 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block74 : slots 19 49 3 [] 373963149 712100430 = true := by
  rw [slots]
  exact many_cert (L:=104) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=11) (n:=45) (window_cat (m:=5) (n:=6) (window_cat (m:=4) (n:=1) row75 row84) (window_cat (m:=5) (n:=1) row85 row91)) (window_cat (m:=2) (n:=43) (window_cat (m:=1) (n:=1) row92 row96) (window_cat (m:=9) (n:=34) row97 (window_cat (m:=26) (n:=8) row98 row99))))

set_option maxHeartbeats 6400000 in
lemma row101 : screen (nextPrime 19 2 10844931321 20674649151) 49 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row102 : screen (nextPrime 19 1 574781360013 1116431054154) 55 48 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row103 : screen (nextPrime 19 1 574781360013 1116431054154) 103 36 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row104 : scan 19 2 55 574781360013 1116431054154 = true := by
  exact many_cert (L:=138) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=48) (n:=36) row102 row103)

set_option maxHeartbeats 6400000 in
lemma row105 : scan 19 2 55 30463412080689 59191520519313 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row106 : nextPrime 19 2 10844931321 20674649151 53 = true := by
  unfold nextPrime
  refine next_exp row104 ?_
  refine next_exp row105 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row107 : screen (nextPrime 19 2 10844931321 20674649151) 53 1 = true := by
  exact window_one row106

set_option maxHeartbeats 6400000 in
lemma row108 : screen (nextPrime 19 2 10844931321 20674649151) 54 7 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row109 : screen (nextPrime 19 2 10844931321 20674649151) 61 46 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block100 : slots 19 49 3 [] 10844931321 20674649151 = true := by
  rw [slots]
  exact many_cert (L:=106) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=5) (n:=53) (window_cat (m:=4) (n:=1) row101 row107) (window_cat (m:=7) (n:=46) row108 row109))

set_option maxHeartbeats 6400000 in
lemma block110 : slots 19 49 3 [] 314503008309 599588562060 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block73 : slots 19 49 3 [(29,1,false)] 12895281 23736681 = true := by
  rw [slots]
  refine next_exp block74 ?_
  refine next_exp block100 ?_
  refine next_exp block110 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row113 : screen (nextPrime 19 2 7105299831 13531777200) 49 10 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row114 : screen (nextPrime 19 2 7105299831 13531777200) 59 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row115 : screen (nextPrime 19 2 7105299831 13531777200) 67 38 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block112 : slots 19 49 3 [] 7105299831 13531777200 = true := by
  rw [slots]
  exact many_cert (L:=104) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=10) (n:=46) row113 (window_cat (m:=8) (n:=38) row114 row115))

set_option maxHeartbeats 6400000 in
lemma block116 : slots 19 49 3 [] 206053695099 392872598040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block111 : slots 19 49 3 [(29,1,false)] 245010339 451059240 = true := by
  rw [slots]
  refine next_exp block112 ?_
  refine next_exp block116 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block117 : slots 19 49 3 [(29,1,false)] 4655196441 8570187861 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block118 : slots 19 49 3 [(29,1,false)] 88448732379 162833631660 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block119 : slots 19 49 3 [(29,1,false)] 1680525915201 3093839063841 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 19 49 3 [(19,1,false),(29,1,false)] 35721 62301 = true := by
  rw [slots]
  refine next_exp block19 ?_
  refine next_exp block73 ?_
  refine next_exp block111 ?_
  refine next_exp block117 ?_
  refine next_exp block118 ?_
  refine next_exp block119 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row123 : screen (nextPrime 19 2 137775897 262320000) 49 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row124 : screen (nextPrime 19 1 7302122541 14165280000) 55 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row125 : screen (nextPrime 19 1 7302122541 14165280000) 61 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row126 : screen (nextPrime 19 1 7302122541 14165280000) 67 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row127 : screen (nextPrime 19 1 7302122541 14165280000) 73 61 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row128 : scan 19 2 55 7302122541 14165280000 = true := by
  exact many_cert (L:=133) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=12) (n:=67) (window_cat (m:=6) (n:=6) row124 row125) (window_cat (m:=6) (n:=61) row126 row127))

set_option maxHeartbeats 6400000 in
lemma row129 : scan 19 2 55 387012494673 751022160000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row130 : scan 19 2 55 20511662217669 39804436800000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row131 : nextPrime 19 2 137775897 262320000 53 = true := by
  unfold nextPrime
  refine next_exp row128 ?_
  refine next_exp row129 ?_
  refine next_exp row130 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row132 : screen (nextPrime 19 2 137775897 262320000) 53 1 = true := by
  exact window_one row131

set_option maxHeartbeats 6400000 in
lemma row133 : screen (nextPrime 19 2 137775897 262320000) 54 5 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row134 : screen (nextPrime 19 1 8128777923 15739200000) 61 10 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row135 : screen (nextPrime 19 1 8128777923 15739200000) 71 55 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row136 : scan 19 2 61 8128777923 15739200000 = true := by
  exact many_cert (L:=125) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=10) (n:=55) row134 row135)

set_option maxHeartbeats 6400000 in
lemma row137 : scan 19 2 61 479597897457 928875120000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row138 : scan 19 2 61 28296275949963 54803894400000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row139 : nextPrime 19 2 137775897 262320000 59 = true := by
  unfold nextPrime
  refine next_exp row136 ?_
  refine next_exp row137 ?_
  refine next_exp row138 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row140 : screen (nextPrime 19 2 137775897 262320000) 59 1 = true := by
  exact window_one row139

set_option maxHeartbeats 6400000 in
lemma row141 : screen (nextPrime 19 2 137775897 262320000) 60 1 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row142 : screen (nextPrime 19 1 8404329717 16263840000) 63 46 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row143 : screen (nextPrime 19 1 8404329717 16263840000) 109 15 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row144 : scan 19 2 63 8404329717 16263840000 = true := by
  exact many_cert (L:=123) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=46) (n:=15) row142 row143)

set_option maxHeartbeats 6400000 in
lemma row145 : scan 19 2 63 512664112737 992356560000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row146 : scan 19 2 63 31272510876957 60534012480000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row147 : nextPrime 19 2 137775897 262320000 61 = true := by
  unfold nextPrime
  refine next_exp row144 ?_
  refine next_exp row145 ?_
  refine next_exp row146 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row148 : screen (nextPrime 19 2 137775897 262320000) 61 1 = true := by
  exact window_one row147

set_option maxHeartbeats 6400000 in
lemma row149 : screen (nextPrime 19 2 137775897 262320000) 62 9 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row150 : screen (nextPrime 19 2 137775897 262320000) 71 34 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block122 : slots 19 49 3 [] 137775897 262320000 = true := by
  rw [slots]
  exact many_cert (L:=104) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=11) (n:=45) (window_cat (m:=5) (n:=6) (window_cat (m:=4) (n:=1) row123 row132) (window_cat (m:=5) (n:=1) row133 row140)) (window_cat (m:=2) (n:=43) (window_cat (m:=1) (n:=1) row141 row148) (window_cat (m:=9) (n:=34) row149 row150)))

set_option maxHeartbeats 6400000 in
lemma row152 : screen (nextPrime 19 2 3995501013 7616024000) 49 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row153 : screen (nextPrime 19 1 211761553689 411265296000) 55 24 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row154 : screen (nextPrime 19 1 211761553689 411265296000) 79 60 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row155 : scan 19 2 55 211761553689 411265296000 = true := by
  exact many_cert (L:=138) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=24) (n:=60) row153 row154)

set_option maxHeartbeats 6400000 in
lemma row156 : scan 19 2 55 11223362345517 21804676712000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row157 : nextPrime 19 2 3995501013 7616024000 53 = true := by
  unfold nextPrime
  refine next_exp row155 ?_
  refine next_exp row156 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row158 : screen (nextPrime 19 2 3995501013 7616024000) 53 1 = true := by
  exact window_one row157

set_option maxHeartbeats 6400000 in
lemma row159 : screen (nextPrime 19 2 3995501013 7616024000) 54 7 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row160 : screen (nextPrime 19 2 3995501013 7616024000) 61 46 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block151 : slots 19 49 3 [] 3995501013 7616024000 = true := by
  rw [slots]
  exact many_cert (L:=106) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=5) (n:=53) (window_cat (m:=4) (n:=1) row152 row158) (window_cat (m:=7) (n:=46) row159 row160))

set_option maxHeartbeats 6400000 in
lemma block161 : slots 19 49 3 [] 115869529377 220873440000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block162 : slots 19 49 3 [] 3360216351933 6405338504000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block121 : slots 19 49 3 [(29,1,false)] 4750893 8744000 = true := by
  rw [slots]
  refine next_exp block122 ?_
  refine next_exp block151 ?_
  refine next_exp block161 ?_
  refine next_exp block162 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row165 : screen (nextPrime 19 2 2617742043 4997196000) 49 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row166 : screen (nextPrime 19 1 138740328279 269848584000) 55 16 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row167 : screen (nextPrime 19 1 138740328279 269848584000) 71 75 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row168 : scan 19 2 55 138740328279 269848584000 = true := by
  exact many_cert (L:=145) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=16) (n:=75) row166 row167)

set_option maxHeartbeats 6400000 in
lemma row169 : scan 19 2 55 7353237398787 14306972148000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row170 : nextPrime 19 2 2617742043 4997196000 53 = true := by
  unfold nextPrime
  refine next_exp row168 ?_
  refine next_exp row169 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row171 : screen (nextPrime 19 2 2617742043 4997196000) 53 1 = true := by
  exact window_one row170

set_option maxHeartbeats 6400000 in
lemma row172 : screen (nextPrime 19 2 2617742043 4997196000) 54 5 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row173 : scan 19 2 61 154446780537 299831760000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row174 : scan 19 2 61 9112360051683 17695071036000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row175 : nextPrime 19 2 2617742043 4997196000 59 = true := by
  unfold nextPrime
  refine next_exp row173 ?_
  refine next_exp row174 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row176 : screen (nextPrime 19 2 2617742043 4997196000) 59 1 = true := by
  exact window_one row175

set_option maxHeartbeats 6400000 in
lemma row177 : screen (nextPrime 19 2 2617742043 4997196000) 60 7 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row178 : screen (nextPrime 19 2 2617742043 4997196000) 67 43 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block164 : slots 19 49 3 [] 2617742043 4997196000 = true := by
  rw [slots]
  exact many_cert (L:=109) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=10) (n:=51) (window_cat (m:=4) (n:=6) row165 (window_cat (m:=1) (n:=5) row171 row172)) (window_cat (m:=1) (n:=50) row176 (window_cat (m:=7) (n:=43) row177 row178)))

set_option maxHeartbeats 6400000 in
lemma row180 : screen (nextPrime 19 2 75914519247 145085257200) 49 24 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row181 : screen (nextPrime 19 2 75914519247 145085257200) 73 40 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block179 : slots 19 49 3 [] 75914519247 145085257200 = true := by
  rw [slots]
  exact many_cert (L:=112) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=24) (n:=40) row180 row181)

set_option maxHeartbeats 6400000 in
lemma block182 : slots 19 49 3 [] 2201521058163 4207639032000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block163 : slots 19 49 3 [(29,1,false)] 90266967 166573200 = true := by
  rw [slots]
  refine next_exp block164 ?_
  refine next_exp block179 ?_
  refine next_exp block182 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row185 : screen (nextPrime 19 2 49737098817 94959840000) 49 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row186 : screen (nextPrime 19 2 49737098817 94959840000) 61 50 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block184 : slots 19 49 3 [] 49737098817 94959840000 = true := by
  rw [slots]
  exact many_cert (L:=110) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=12) (n:=50) row185 row186)

set_option maxHeartbeats 6400000 in
lemma block187 : slots 19 49 3 [] 1442375865693 2757000688000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block183 : slots 19 49 3 [(29,1,false)] 1715072373 3165328000 = true := by
  rw [slots]
  refine next_exp block184 ?_
  refine next_exp block187 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block188 : slots 19 49 3 [(29,1,false)] 32586375087 60141669200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block189 : slots 19 49 3 [(29,1,false)] 619141126653 1142692152000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block120 : slots 19 49 3 [(19,1,false),(29,1,false)] 250047 437200 = true := by
  rw [slots]
  refine next_exp block121 ?_
  refine next_exp block163 ?_
  refine next_exp block183 ?_
  refine next_exp block188 ?_
  refine next_exp block189 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row193 : screen (nextPrime 19 2 964431279 1836895800) 49 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row194 : screen (nextPrime 19 1 51114857787 99192373200) 55 16 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row195 : screen (nextPrime 19 1 51114857787 99192373200) 71 64 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row196 : scan 19 2 55 51114857787 99192373200 = true := by
  exact many_cert (L:=134) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=16) (n:=64) row194 row195)

set_option maxHeartbeats 6400000 in
lemma row197 : scan 19 2 55 2709087462711 5259032675400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row198 : nextPrime 19 2 964431279 1836895800 53 = true := by
  unfold nextPrime
  refine next_exp row196 ?_
  refine next_exp row197 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row199 : screen (nextPrime 19 2 964431279 1836895800) 53 1 = true := by
  exact window_one row198

set_option maxHeartbeats 6400000 in
lemma row200 : screen (nextPrime 19 2 964431279 1836895800) 54 5 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row201 : screen (nextPrime 19 1 56901445461 110213748000) 61 40 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row202 : screen (nextPrime 19 1 56901445461 110213748000) 101 26 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row203 : scan 19 2 61 56901445461 110213748000 = true := by
  exact many_cert (L:=126) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=40) (n:=26) row201 row202)

set_option maxHeartbeats 6400000 in
lemma row204 : scan 19 2 61 3357185282199 6504448027800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row205 : nextPrime 19 2 964431279 1836895800 59 = true := by
  unfold nextPrime
  refine next_exp row203 ?_
  refine next_exp row204 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row206 : screen (nextPrime 19 2 964431279 1836895800) 59 1 = true := by
  exact window_one row205

set_option maxHeartbeats 6400000 in
lemma row207 : screen (nextPrime 19 2 964431279 1836895800) 60 7 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row208 : screen (nextPrime 19 2 964431279 1836895800) 67 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row209 : screen (nextPrime 19 2 964431279 1836895800) 73 32 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block192 : slots 19 49 3 [] 964431279 1836895800 = true := by
  rw [slots]
  exact many_cert (L:=104) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=10) (n:=46) (window_cat (m:=4) (n:=6) row193 (window_cat (m:=1) (n:=5) row199 row200)) (window_cat (m:=8) (n:=38) (window_cat (m:=1) (n:=7) row206 row207) (window_cat (m:=6) (n:=32) row208 row209)))

set_option maxHeartbeats 6400000 in
lemma row211 : screen (nextPrime 19 2 27968507091 53331208060) 49 10 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row212 : screen (nextPrime 19 2 27968507091 53331208060) 59 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row213 : screen (nextPrime 19 2 27968507091 53331208060) 67 41 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block210 : slots 19 49 3 [] 27968507091 53331208060 = true := by
  rw [slots]
  exact many_cert (L:=107) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=10) (n:=49) row211 (window_cat (m:=8) (n:=41) row212 row213))

set_option maxHeartbeats 6400000 in
lemma block214 : slots 19 49 3 [] 811086705639 1546666263600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block191 : slots 19 49 3 [(29,1,false)] 33256251 61229860 = true := by
  rw [slots]
  refine next_exp block192 ?_
  refine next_exp block210 ?_
  refine next_exp block214 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row217 : screen (nextPrime 19 2 18324194301 34992864990) 49 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row218 : screen (nextPrime 19 1 971182297953 1889614709460) 55 46 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row219 : screen (nextPrime 19 1 971182297953 1889614709460) 101 47 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row220 : scan 19 2 55 971182297953 1889614709460 = true := by
  exact many_cert (L:=147) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=46) (n:=47) row218 row219)

set_option maxHeartbeats 6400000 in
lemma row221 : scan 19 2 55 51472661791509 100184572466370 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row222 : nextPrime 19 2 18324194301 34992864990 53 = true := by
  unfold nextPrime
  refine next_exp row220 ?_
  refine next_exp row221 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row223 : screen (nextPrime 19 2 18324194301 34992864990) 53 1 = true := by
  exact window_one row222

set_option maxHeartbeats 6400000 in
lemma row224 : screen (nextPrime 19 2 18324194301 34992864990) 54 7 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row225 : screen (nextPrime 19 2 18324194301 34992864990) 61 10 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row226 : screen (nextPrime 19 2 18324194301 34992864990) 71 40 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block216 : slots 19 49 3 [] 18324194301 34992864990 = true := by
  rw [slots]
  exact many_cert (L:=110) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=5) (n:=57) (window_cat (m:=4) (n:=1) row217 row223) (window_cat (m:=7) (n:=50) row224 (window_cat (m:=10) (n:=40) row225 row226)))

set_option maxHeartbeats 6400000 in
lemma block227 : slots 19 49 3 [] 531401634729 1015959513543 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block215 : slots 19 49 3 [(29,1,false)] 631868769 1166428833 = true := by
  rw [slots]
  refine next_exp block216 ?_
  refine next_exp block227 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block228 : slots 19 49 3 [(29,1,false)] 12005506611 22165209320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block229 : slots 19 49 3 [(29,1,false)] 228104625609 421142038573 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block190 : slots 19 49 3 [(19,1,false),(29,1,false)] 1750329 3061493 = true := by
  rw [slots]
  refine next_exp block191 ?_
  refine next_exp block215 ?_
  refine next_exp block228 ?_
  refine next_exp block229 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row233 : screen (nextPrime 19 2 6751018953 12858926400) 49 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row234 : scan 19 2 55 357804004509 694382025600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row235 : scan 19 2 55 18963612238977 36815106283200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row236 : nextPrime 19 2 6751018953 12858926400 53 = true := by
  unfold nextPrime
  refine next_exp row234 ?_
  refine next_exp row235 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row237 : screen (nextPrime 19 2 6751018953 12858926400) 53 1 = true := by
  exact window_one row236

set_option maxHeartbeats 6400000 in
lemma row238 : screen (nextPrime 19 2 6751018953 12858926400) 54 13 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row239 : screen (nextPrime 19 2 6751018953 12858926400) 67 38 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block232 : slots 19 49 3 [] 6751018953 12858926400 = true := by
  rw [slots]
  exact many_cert (L:=104) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=5) (n:=51) (window_cat (m:=4) (n:=1) row233 row237) (window_cat (m:=13) (n:=38) row238 row239))

set_option maxHeartbeats 6400000 in
lemma block240 : slots 19 49 3 [] 195779549637 373337496480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block231 : slots 19 49 3 [(29,1,false)] 232793757 428630880 = true := by
  rw [slots]
  refine next_exp block232 ?_
  refine next_exp block240 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block241 : slots 19 49 3 [(29,1,false)] 4423081383 8165418264 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block242 : slots 19 49 3 [(29,1,false)] 84038546277 155164378560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block243 : slots 19 49 3 [(29,1,false)] 1596732379263 2948144624184 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block230 : slots 19 49 3 [(19,1,false),(29,1,false)] 12252303 21431544 = true := by
  rw [slots]
  refine next_exp block231 ?_
  refine next_exp block241 ?_
  refine next_exp block242 ?_
  refine next_exp block243 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row247 : screen (nextPrime 19 2 47257132671 90013140600) 49 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row248 : screen (nextPrime 19 2 47257132671 90013140600) 61 44 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block246 : slots 19 49 3 [] 47257132671 90013140600 = true := by
  rw [slots]
  exact many_cert (L:=104) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=12) (n:=44) row247 row248)

set_option maxHeartbeats 6400000 in
lemma block249 : slots 19 49 3 [] 1370456847459 2613381515420 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block245 : slots 19 49 3 [(29,1,false)] 1629556299 3000438020 = true := by
  rw [slots]
  refine next_exp block246 ?_
  refine next_exp block249 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block250 : slots 19 49 3 [(29,1,false)] 30961569681 57158344281 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block251 : slots 19 49 3 [(29,1,false)] 588269823939 1086158563240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block244 : slots 19 49 3 [(19,1,false),(29,1,false)] 85766121 150021901 = true := by
  rw [slots]
  refine next_exp block245 ?_
  refine next_exp block250 ?_
  refine next_exp block251 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block252 : slots 19 49 3 [(19,1,false),(29,1,false)] 600362847 1050154400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block253 : slots 19 49 3 [(19,1,false),(29,1,false)] 4202539929 7351081893 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block254 : slots 19 49 3 [(19,1,false),(29,1,false)] 29417779503 51457574344 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block255 : slots 19 49 3 [(19,1,false),(29,1,false)] 205924456521 360203021501 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block256 : slots 19 49 3 [(19,1,false),(29,1,false)] 1441471195647 2521421151600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 49 3 [(7,1,false),(19,1,false),(29,1,false)] 729 1093 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block18 ?_
  refine next_exp block120 ?_
  refine next_exp block190 ?_
  refine next_exp block230 ?_
  refine next_exp block244 ?_
  refine next_exp block252 ?_
  refine next_exp block253 ?_
  refine next_exp block254 ?_
  refine next_exp block255 ?_
  refine next_exp block256 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all744 : slots 19 49 3 [(3,6,true),(7,1,false),(19,1,false),(29,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,6,true),(7,1,false),(19,1,false),(29,1,false)] 49 5 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 49 ys := hy
  let X := 1 * (3:ℕ)^6 * (7:ℕ)^t1 * (19:ℕ)^t2 * (29:ℕ)^t3
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b4 : X*(49^5) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b4
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=6) (e:=6) (by decide) all744 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 6
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have cop (x : ℕ) (hx : x.Prime) (kx : 49 ≤ x) : Nat.Coprime X x := by
    exact (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 6 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 2811753) res7 (by decide : 0 < (2811753:ℕ)) (by decide +kernel) (t1-1)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 7 1 t1 le1,factor 19 1 t2 le2,factor 29 1 t3 le3]
    convert den3 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=3) (by decide : 20 ≤ 49) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su4 full tab4 hn hw hd

end Part0

end FillExcess

open FillExcess

set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  change (Close [(3,6,true),(7,1,false),(19,1,false),(29,1,false),(47,1,false)] 49 4) → Close [(3,6,true),(7,1,false),(19,1,false),(29,1,false)] 45 5
  intro h0
  exact (noPrime (K:=45) (L:=47) (by decide +kernel) (firstCut (p:=47) (r:=4) (D:=[(3,6,true),(7,1,false),(19,1,false),(29,1,false)]) (by decide) h0 Part0.result))
