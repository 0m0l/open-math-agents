import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
def middle : List ℕ := [27, 29, 31, 41, 63, 69, 87, 93, 123, 161, 189, 203, 207, 217, 261, 279, 287, 369, 483, 609, 621, 651, 667, 713, 783, 837, 861, 899, 943, 1107, 1189, 1271, 1449, 1827, 1953, 2001, 2139, 2583, 2697, 2829, 3567, 3813, 4347, 4669, 4991, 5481, 5859, 6003, 6293, 6417, 6601, 7749, 8091, 8323, 8487, 8897, 10701, 11439, 14007, 14973, 18009, 18879, 19251, 19803, 20677, 24273, 24969, 25461, 26691, 27347, 29233, 32103, 34317, 36859, 42021, 44919, 56637, 59409, 62031, 74907, 80073, 82041, 87699, 110577, 126063, 134757, 144739, 169911, 178227, 186093, 191429, 204631, 224721, 240219, 246123, 258013, 263097, 331731, 434217, 558279, 574287, 613893, 738369, 774039, 789291, 847757, 995193, 1302651, 1722861, 1841679, 2322117, 2543271, 3907953, 5168583, 5525037, 5934299, 6966351, 7629813, 17802897, 22889439, 53408691]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 160226073 :=
  checked small middle 19 (160226073/2) 27 160226073 (by decide +kernel) (by decide +kernel)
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


lemma res3 : Rep 160226073 3 8 :=
  rep_checked 160226073 3 8 [1, 7] (fun i => ([0, 1, 8] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res23 : Rep 160226073 23 41 :=
  rep_checked 160226073 23 41 [1, 3, 7, 9, 21] (fun i => ([0, 1, 25, 3, 4, 28, 29, 7, 8, 9, 10, 11, 12, 13, 37, 38, 16, 17, 41, 19, 20, 21, 22] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 160226073 29 47 :=
  rep_checked 160226073 29 47 [1, 3, 7, 9, 21, 23] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 160226073 31 49 :=
  rep_checked 160226073 31 49 [1, 3, 7, 9, 21, 23, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 45, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res41 : Rep 160226073 41 59 :=
  rep_checked 160226073 41 59 [1, 3, 7, 9, 21, 23, 27] (fun i => ([0, 1, 43, 3, 4, 46, 47, 7, 8, 9, 10, 11, 12, 13, 55, 56, 16, 17, 59, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 27 40 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 81 121 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 243 364 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 729 1093 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 2187 3280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 6561 9841 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 19683 29524 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 59049 88573 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 177147 265720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 531441 797161 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 1594323 2391484 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 4782969 7174453 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 14348907 21523360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 43046721 64570081 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 129140163 193710244 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 387420489 581130733 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 1162261467 1743392200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 3486784401 5230176601 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block19 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 10460353203 15690529804 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 31381059609 47071589413 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block21 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 94143178827 141214768240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 282429536481 423644304721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 847288609443 1270932914164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 2541865828329 3812798742493 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 7625597484987 11438396227480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block26 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 22876792454961 34315188682441 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 68630377364883 102945566047324 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 205891132094649 308836698141973 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 617673396283947 926510094425920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 1853020188851841 2779530283277761 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 5559060566555523 8338590849833284 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 16677181699666569 25015772549499853 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 50031545098999707 75047317648499560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 150094635296999121 225141952945498681 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 19 43 0 [(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 450283905890997363 675425858836496044 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma all318 : slots 19 43 0 [(3,3,false),(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 1 1 = true := by
  rw [slots]
  refine next_exp block1 ?_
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
  refine next_exp block17 ?_
  refine next_exp block18 ?_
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
  exact max_exp (by decide +kernel)



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,3,false),(7,1,true),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 43 2 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, t0, _, ⟨_, rfl, le0, _⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 43 ys := hy
  let X := 1 * (3:ℕ)^t0 * (7:ℕ)^1 * (23:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (41:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(43^2) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (41:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (23:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=3) (by decide) all318 le0 (by simp) b1
  have tab2 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=23) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=41) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 t0
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp1 (by decide) (by decide))) su1 1
  have hp2 : Nat.Prime 23 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp2 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 41 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp5 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp5 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 43 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=23) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=41) t5 hx (by decide) (by omega)))
  obtain ⟨den0,dm0,po0⟩ := lift_dense start (by decide : 1 < 3) (dvd_refl 160226073) res3 (by decide : 0 < (160226073:ℕ)) (by decide +kernel) (t0-3)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den0 (by decide : 1 < 23) dm0 res23 po0 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 31) dm3 res31 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 41) dm4 res41 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 3 3 t0 le0,factor 23 1 t2 le2,factor 29 1 t3 le3,factor 31 1 t4 le4,factor 41 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=0) (by decide : 20 ≤ 43) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part0

namespace Part1

def small : List ℕ := [1, 3, 7, 9, 21, 23]
def middle : List ℕ := [27, 29, 31, 63, 69, 87, 93, 161, 189, 203, 207, 217, 261, 279, 483, 609, 621, 651, 667, 713, 783, 837, 899, 1449, 1827, 1953, 2001, 2139, 2697, 4347, 4669, 4991, 5481, 5859, 6003, 6293, 6417, 8091, 14007, 14973, 18009, 18879, 19251, 20677, 24273, 42021, 44919, 56637, 62031, 126063, 134757, 144739, 169911, 186093, 434217, 558279, 1302651]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 3907953 :=
  checked small middle 19 (3907953/2) 27 3907953 (by decide +kernel) (by decide +kernel)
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


lemma res3 : Rep 3907953 3 8 :=
  rep_checked 3907953 3 8 [1, 7] (fun i => ([0, 1, 8] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res23 : Rep 3907953 23 41 :=
  rep_checked 3907953 23 41 [1, 3, 7, 9, 21] (fun i => ([0, 1, 25, 3, 4, 28, 29, 7, 8, 9, 10, 11, 12, 13, 37, 38, 16, 17, 41, 19, 20, 21, 22] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 3907953 29 47 :=
  rep_checked 3907953 29 47 [1, 3, 7, 9, 21, 23] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 3907953 31 49 :=
  rep_checked 3907953 31 49 [1, 3, 7, 9, 21, 23, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 45, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 27 40 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 81 121 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 243 364 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 729 1093 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 2187 3280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 6561 9841 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 19683 29524 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 59049 88573 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 177147 265720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 531441 797161 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 1594323 2391484 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 4782969 7174453 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 14348907 21523360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 43046721 64570081 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 129140163 193710244 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 387420489 581130733 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 1162261467 1743392200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 3486784401 5230176601 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block19 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 10460353203 15690529804 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 31381059609 47071589413 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block21 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 94143178827 141214768240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 282429536481 423644304721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 847288609443 1270932914164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 2541865828329 3812798742493 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 7625597484987 11438396227480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block26 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 22876792454961 34315188682441 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 68630377364883 102945566047324 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 205891132094649 308836698141973 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 617673396283947 926510094425920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 1853020188851841 2779530283277761 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 19 49 1 [(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 5559060566555523 8338590849833284 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma all318 : slots 19 49 1 [(3,3,false),(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 1 1 = true := by
  rw [slots]
  refine next_exp block1 ?_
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
  refine next_exp block17 ?_
  refine next_exp block18 ?_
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
  exact max_exp (by decide +kernel)



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,3,false),(7,1,true),(23,1,false),(29,1,false),(31,1,false)] 49 3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, t0, _, ⟨_, rfl, le0, _⟩, ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 49 ys := hy
  let X := 1 * (3:ℕ)^t0 * (7:ℕ)^1 * (23:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b5 : X*(49^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b5
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (23:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=3) (by decide) all318 le0 (by simp) b1
  have tab2 := pick_slot (p:=7) (r:=1) (e:=1) (by decide) tab1 (by decide) (fun _ => rfl) b2
  have tab3 := pick_slot (p:=23) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 t0
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp1 (by decide) (by decide))) su1 1
  have hp2 : Nat.Prime 23 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp2 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp3 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp3 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp4 (by decide) (by decide))).mul_left (cp (p:=7) 1 hp4 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have cop (x : ℕ) (hx : x.Prime) (kx : 49 ≤ x) : Nat.Coprime X x := by
    exact ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hx (by decide) (by omega))).mul_left (cp (p:=7) 1 hx (by decide) (by omega))).mul_left (cp (p:=23) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega)))
  obtain ⟨den0,dm0,po0⟩ := lift_dense start (by decide : 1 < 3) (dvd_refl 3907953) res3 (by decide : 0 < (3907953:ℕ)) (by decide +kernel) (t0-3)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den0 (by decide : 1 < 23) dm0 res23 po0 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 31) dm3 res31 po3 (by decide +kernel) (t4-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 3 3 t0 le0,factor 23 1 t2 le2,factor 29 1 t3 le3,factor 31 1 t4 le4]
    convert den4 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 49) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su5 full tab5 hn hw hd

end Part1

namespace Part2

def small : List ℕ := [1, 3, 7, 9, 21, 23]
def middle : List ℕ := [27, 29, 31, 41, 49, 63, 69, 87, 93, 123, 147, 161, 189, 203, 207, 217, 261, 279, 287, 369, 441, 483, 609, 621, 651, 667, 713, 783, 837, 861, 899, 943, 1107, 1127, 1189, 1271, 1323, 1421, 1449, 1519, 1827, 1953, 2001, 2009, 2139, 2583, 2697, 2829, 3381, 3567, 3813, 4263, 4347, 4557, 4669, 4991, 5481, 5859, 6003, 6027, 6293, 6417, 6601, 7749, 8091, 8323, 8487, 8897, 10143, 10701, 11439, 12789, 13671, 14007, 14973, 18009, 18081, 18879, 19251, 19803, 20677, 24273, 24969, 25461, 26691, 27347, 29233, 30429, 32103, 32683, 34317, 34937, 36859, 38367, 41013, 42021, 44051, 44919, 46207, 54243, 56637, 58261, 59409, 62031, 62279, 74907, 80073, 82041, 87699, 98049, 104811, 110577, 126063, 132153, 134757, 138621, 144739, 169911, 174783, 178227, 186093, 186837, 191429, 204631, 224721, 240219, 246123, 258013, 263097, 294147, 314433, 331731, 396459, 415863, 434217, 524349, 558279, 560511, 574287, 613893, 738369, 774039, 789291, 847757, 882441, 943299, 995193, 1013173, 1189377, 1247589, 1302651, 1340003, 1432417, 1573047, 1681533, 1722861, 1806091, 1841679, 2322117, 2543271, 3039519, 3907953, 4020009, 4297251, 5168583, 5418273, 5525037, 5934299, 6966351, 7629813, 9118557, 12060027, 12891753, 16254819, 17802897, 22889439, 27355671, 36180081, 38675259, 41540093, 48764457, 53408691, 124620279, 160226073, 373860837]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 1121582511 :=
  checked small middle 19 (1121582511/2) 27 1121582511 (by decide +kernel) (by decide +kernel)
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


lemma res3 : Rep 1121582511 3 8 :=
  rep_checked 1121582511 3 8 [1, 7] (fun i => ([0, 1, 8] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res7 : Rep 1121582511 7 13 :=
  rep_checked 1121582511 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res23 : Rep 1121582511 23 41 :=
  rep_checked 1121582511 23 41 [1, 3, 7, 9, 21] (fun i => ([0, 1, 25, 3, 4, 28, 29, 7, 8, 9, 10, 11, 12, 13, 37, 38, 16, 17, 41, 19, 20, 21, 22] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 1121582511 29 47 :=
  rep_checked 1121582511 29 47 [1, 3, 7, 9, 21, 23] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 1121582511 31 49 :=
  rep_checked 1121582511 31 49 [1, 3, 7, 9, 21, 23, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 45, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res41 : Rep 1121582511 41 59 :=
  rep_checked 1121582511 41 59 [1, 3, 7, 9, 21, 23, 27] (fun i => ([0, 1, 43, 3, 4, 46, 47, 7, 8, 9, 10, 11, 12, 13, 55, 56, 16, 17, 59, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 1323 2280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 9261 16000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 64827 112040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 453789 784320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 3176523 5490280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 22235661 38432000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 155649627 269024040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 1089547389 1883168320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 7626831723 13182178280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 53387822061 92275248000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 373714754427 645926736040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 2616003280989 4521487152320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 18312022966923 31650410066280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 128184160768461 221552870464000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 897289125379227 1550870093248040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 6281023877654589 10856090652736320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 43967167143582123 75992634569154280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block19 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 307770170005074861 531948441984080000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 27 40 = true := by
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
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block21 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 3969 6897 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 27783 48400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 194481 338921 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 1361367 2372568 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 9529569 16608097 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block26 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 66706983 116256800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 466948881 813797721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 3268642167 5696584168 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 22880495169 39876089297 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 160163466183 279132625200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 1121144263281 1953928376521 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 7848009842967 13677498635768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 54936068900769 95742490450497 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 384552482305383 670197433153600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 2691867376137681 4691382032075321 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block36 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 18843071632963767 32839674224527368 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block37 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 131901501430746369 229877719571691697 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 81 121 = true := by
  rw [slots]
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block40 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 273861 497952 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 6298803 11473644 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 144872469 263914560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 3332066787 6070055628 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 76637536101 139611300192 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block45 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 1762663330323 3211059925164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block46 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 40541256597429 73854378299520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block47 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 932448901740867 1698650700909708 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block48 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 21446324740039941 39068966120944032 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 493265469020918643 898586220781733484 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block39 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 11907 20748 = true := by
  rw [slots]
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block51 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 1917027 3494400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block52 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 44091621 80516800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block53 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 1014107283 1852032000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block54 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 23324467509 42596881600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block55 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 536462752707 979728422400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block56 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 12338643312261 22533753860800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block57 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 283788796182003 518276338944000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block58 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 6527142312186069 11920355795857600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block59 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 150124273180279587 274168183304870400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block50 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 83349 145600 = true := by
  rw [slots]
  refine next_exp block51 ?_
  refine next_exp block52 ?_
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  refine next_exp block55 ?_
  refine next_exp block56 ?_
  refine next_exp block57 ?_
  refine next_exp block58 ?_
  refine next_exp block59 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block60 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 583443 1019564 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block61 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 4084101 7137312 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block62 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 28588707 49961548 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block63 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 200120949 349731200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block64 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 1400846643 2448118764 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block65 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 9805926501 17136831712 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block66 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 68641485507 119957822348 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block67 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 480490398549 839704756800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block68 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 3363432789843 5877933297964 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block69 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 23544029528901 41145533086112 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block70 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 164808206702307 288018731603148 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block71 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 1153657446916149 2016131121222400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block72 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 8075602128413043 14112917848557164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block73 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 56529214898891301 98790424939900512 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block74 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 395704504292239107 691532974579303948 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 243 364 = true := by
  rw [slots]
  refine next_exp block39 ?_
  refine next_exp block50 ?_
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
  refine next_exp block70 ?_
  refine next_exp block71 ?_
  refine next_exp block72 ?_
  refine next_exp block73 ?_
  refine next_exp block74 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block77 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 821583 1495224 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block78 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 18896409 34452453 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block79 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 434617407 792468720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block80 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 9996200361 18226842861 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block81 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 229912608303 419217448104 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block82 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 5287989990969 9642001368693 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block83 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 121623769792287 221766031542240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block84 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 2797346705222601 5100618725533821 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block85 : slots 19 43 0 [(29,1,false),(31,1,false),(41,1,false)] 64338974220119823 117314230687340184 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block76 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 35721 62301 = true := by
  rw [slots]
  refine next_exp block77 ?_
  refine next_exp block78 ?_
  refine next_exp block79 ?_
  refine next_exp block80 ?_
  refine next_exp block81 ?_
  refine next_exp block82 ?_
  refine next_exp block83 ?_
  refine next_exp block84 ?_
  refine next_exp block85 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block86 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 250047 437200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block87 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 1750329 3061493 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block88 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 12252303 21431544 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block89 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 85766121 150021901 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block90 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 600362847 1050154400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block91 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 4202539929 7351081893 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block92 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 29417779503 51457574344 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block93 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 205924456521 360203021501 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block94 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 1441471195647 2521421151600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block95 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 10090298369529 17649948062293 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block96 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 70632088586703 123549636437144 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block97 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 494424620106921 864847455061101 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block98 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 3460972340748447 6053932185428800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block99 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 24226806385239129 42377525298002693 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block100 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 169587644696673903 296642677086019944 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block75 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 729 1093 = true := by
  rw [slots]
  refine next_exp block76 ?_
  refine next_exp block86 ?_
  refine next_exp block87 ?_
  refine next_exp block88 ?_
  refine next_exp block89 ?_
  refine next_exp block90 ?_
  refine next_exp block91 ?_
  refine next_exp block92 ?_
  refine next_exp block93 ?_
  refine next_exp block94 ?_
  refine next_exp block95 ?_
  refine next_exp block96 ?_
  refine next_exp block97 ?_
  refine next_exp block98 ?_
  refine next_exp block99 ?_
  refine next_exp block100 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block102 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 107163 186960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block103 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 750141 1312000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block104 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 5250987 9187280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block105 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 36756909 64314240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block106 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 257298363 450202960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block107 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 1801088541 3151424000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block108 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 12607619787 22059971280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block109 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 88253338509 154419802240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block110 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 617773369563 1080938618960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block111 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 4324413586941 7566570336000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block112 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 30270895108587 52965992355280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block113 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 211896265760109 370761946490240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block114 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 1483273860320763 2595333625434960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block115 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 10382917022245341 18167335378048000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block116 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 72680419155717387 127171347646339280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block117 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 508762934090021709 890199433524378240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block101 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 2187 3280 = true := by
  rw [slots]
  refine next_exp block102 ?_
  refine next_exp block103 ?_
  refine next_exp block104 ?_
  refine next_exp block105 ?_
  refine next_exp block106 ?_
  refine next_exp block107 ?_
  refine next_exp block108 ?_
  refine next_exp block109 ?_
  refine next_exp block110 ?_
  refine next_exp block111 ?_
  refine next_exp block112 ?_
  refine next_exp block113 ?_
  refine next_exp block114 ?_
  refine next_exp block115 ?_
  refine next_exp block116 ?_
  refine next_exp block117 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block119 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 321489 560937 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block120 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 2250423 3936400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block121 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 15752961 27564641 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block122 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 110270727 192962328 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block123 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 771895089 1350746137 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block124 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 5403265623 9455232800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block125 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 37822859361 66186639441 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block126 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 264760015527 463306485928 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block127 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 1853320108689 3243145411337 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block128 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 12973240760823 22702017889200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block129 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 90812685325761 158914125234241 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block130 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 635688797280327 1112398876649528 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block131 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 4449821580962289 7786792136556537 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block132 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 31148751066736023 54507544955905600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block133 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 218041257467152161 381552814691349041 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block118 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 6561 9841 = true := by
  rw [slots]
  refine next_exp block119 ?_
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
  refine next_exp block131 ?_
  refine next_exp block132 ?_
  refine next_exp block133 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block135 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 964467 1682868 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block136 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 6751269 11809600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block137 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 47258883 82696724 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block138 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 330812181 578906592 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block139 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 2315685267 4052375668 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block140 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 16209796869 28366659200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block141 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 113468578083 198566643924 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block142 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 794280046581 1389966536992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block143 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 5559960326067 9729765788468 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block144 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 38919722282469 68108360548800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block145 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 272438055977283 476758523871124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block146 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 1907066391840981 3337309667127392 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block147 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 13349464742886867 23361167669921268 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block148 : slots 19 43 0 [(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 93446253200208069 163528173689478400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block134 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 19683 29524 = true := by
  rw [slots]
  refine next_exp block135 ?_
  refine next_exp block136 ?_
  refine next_exp block137 ?_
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
lemma block149 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 59049 88573 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block150 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 177147 265720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block151 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 531441 797161 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block152 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 1594323 2391484 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block153 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 4782969 7174453 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block154 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 14348907 21523360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block155 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 43046721 64570081 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block156 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 129140163 193710244 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block157 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 387420489 581130733 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block158 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 1162261467 1743392200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block159 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 3486784401 5230176601 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block160 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 10460353203 15690529804 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block161 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 31381059609 47071589413 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block162 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 94143178827 141214768240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block163 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 282429536481 423644304721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block164 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 847288609443 1270932914164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block165 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 2541865828329 3812798742493 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block166 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 7625597484987 11438396227480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block167 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 22876792454961 34315188682441 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block168 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 68630377364883 102945566047324 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block169 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 205891132094649 308836698141973 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block170 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 617673396283947 926510094425920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block171 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 1853020188851841 2779530283277761 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block172 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 5559060566555523 8338590849833284 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block173 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 16677181699666569 25015772549499853 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block174 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 50031545098999707 75047317648499560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block175 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 150094635296999121 225141952945498681 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block176 : slots 19 43 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 450283905890997363 675425858836496044 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma all318 : slots 19 43 0 [(3,3,false),(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 1 1 = true := by
  rw [slots]
  refine next_exp block1 ?_
  refine next_exp block20 ?_
  refine next_exp block38 ?_
  refine next_exp block75 ?_
  refine next_exp block101 ?_
  refine next_exp block118 ?_
  refine next_exp block134 ?_
  refine next_exp block149 ?_
  refine next_exp block150 ?_
  refine next_exp block151 ?_
  refine next_exp block152 ?_
  refine next_exp block153 ?_
  refine next_exp block154 ?_
  refine next_exp block155 ?_
  refine next_exp block156 ?_
  refine next_exp block157 ?_
  refine next_exp block158 ?_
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
  refine next_exp block170 ?_
  refine next_exp block171 ?_
  refine next_exp block172 ?_
  refine next_exp block173 ?_
  refine next_exp block174 ?_
  refine next_exp block175 ?_
  refine next_exp block176 ?_
  exact max_exp (by decide +kernel)



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,3,false),(7,2,false),(23,1,false),(29,1,false),(31,1,false),(41,1,false)] 43 2 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, t0, _, ⟨_, rfl, le0, _⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 43 ys := hy
  let X := 1 * (3:ℕ)^t0 * (7:ℕ)^t1 * (23:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (41:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(43^2) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (41:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (23:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=3) (by decide) all318 le0 (by simp) b1
  have tab2 := pick_slot (p:=7) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=23) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=41) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 t0
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 23 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 41 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp5 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 43 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=23) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=41) t5 hx (by decide) (by omega)))
  obtain ⟨den0,dm0,po0⟩ := lift_dense start (by decide : 1 < 3) (dvd_refl 1121582511) res3 (by decide : 0 < (1121582511:ℕ)) (by decide +kernel) (t0-3)
  obtain ⟨den1,dm1,po1⟩ := lift_dense den0 (by decide : 1 < 7) dm0 res7 po0 (by decide +kernel) (t1-2)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 23) dm1 res23 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 31) dm3 res31 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 41) dm4 res41 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 3 3 t0 le0,factor 7 2 t1 le1,factor 23 1 t2 le2,factor 29 1 t3 le3,factor 31 1 t4 le4,factor 41 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=0) (by decide : 20 ≤ 43) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part2

namespace Part3

def small : List ℕ := [1, 3, 7, 9, 21, 23]
def middle : List ℕ := [27, 29, 31, 49, 53, 63, 69, 87, 93, 147, 159, 161, 189, 203, 207, 217, 261, 279, 371, 441, 477, 483, 609, 621, 651, 667, 713, 783, 837, 899, 1113, 1127, 1219, 1323, 1421, 1431, 1449, 1519, 1537, 1643, 1827, 1953, 2001, 2139, 2597, 2697, 3339, 3381, 3657, 4263, 4347, 4557, 4611, 4669, 4929, 4991, 5481, 5859, 6003, 6293, 6417, 7791, 8091, 8533, 10017, 10143, 10759, 10971, 11501, 12789, 13671, 13833, 14007, 14787, 14973, 18009, 18879, 19251, 20677, 23373, 24273, 25599, 30429, 32277, 32683, 32913, 34503, 34937, 35351, 37789, 38367, 41013, 41499, 42021, 44051, 44361, 44919, 47647, 56637, 59731, 62031, 70119, 75313, 76797, 80507, 96831, 98049, 103509, 104811, 106053, 113367, 126063, 132153, 134757, 142941, 144739, 169911, 179193, 186093, 225939, 230391, 241521, 247457, 264523, 290493, 294147, 310527, 314433, 318159, 333529, 340101, 396459, 428823, 434217, 537579, 558279, 677817, 724563, 742371, 793569, 882441, 943299, 954477, 1000587, 1013173, 1020303, 1095881, 1189377, 1286469, 1302651, 1612737, 1732199, 1851661, 2033451, 2173689, 2227113, 2334703, 2380707, 3001761, 3039519, 3287643, 3907953, 5196597, 5554983, 6681339, 7004109, 7142121, 7671167, 9005283, 9118557, 9862929, 15589791, 16664949, 21012327, 23013501, 27355671, 29588787, 46769373, 49994847, 53698169, 63036981, 69040503, 161094507, 207121509, 483283521]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 1449850563 :=
  checked small middle 19 (1449850563/2) 27 1449850563 (by decide +kernel) (by decide +kernel)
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


lemma res3 : Rep 1449850563 3 8 :=
  rep_checked 1449850563 3 8 [1, 7] (fun i => ([0, 1, 8] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res7 : Rep 1449850563 7 13 :=
  rep_checked 1449850563 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res23 : Rep 1449850563 23 41 :=
  rep_checked 1449850563 23 41 [1, 3, 7, 9, 21] (fun i => ([0, 1, 25, 3, 4, 28, 29, 7, 8, 9, 10, 11, 12, 13, 37, 38, 16, 17, 41, 19, 20, 21, 22] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 1449850563 29 47 :=
  rep_checked 1449850563 29 47 [1, 3, 7, 9, 21, 23] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 1449850563 31 49 :=
  rep_checked 1449850563 31 49 [1, 3, 7, 9, 21, 23, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 45, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res53 : Rep 1449850563 53 71 :=
  rep_checked 1449850563 53 71 [1, 3, 7, 9, 21, 23, 27] (fun i => ([0, 1, 55, 3, 4, 58, 59, 7, 8, 9, 10, 11, 12, 13, 67, 68, 16, 17, 71, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 1323 2280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 9261 16000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 64827 112040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 453789 784320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 3176523 5490280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 22235661 38432000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 155649627 269024040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 1089547389 1883168320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 7626831723 13182178280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 53387822061 92275248000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 373714754427 645926736040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 2616003280989 4521487152320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 18312022966923 31650410066280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 128184160768461 221552870464000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 897289125379227 1550870093248040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 6281023877654589 10856090652736320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 43967167143582123 75992634569154280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block19 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 307770170005074861 531948441984080000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 27 40 = true := by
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
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block21 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 3969 6897 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 27783 48400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 194481 338921 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 1361367 2372568 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 9529569 16608097 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block26 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 66706983 116256800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 466948881 813797721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 3268642167 5696584168 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 22880495169 39876089297 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 160163466183 279132625200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 1121144263281 1953928376521 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 7848009842967 13677498635768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 54936068900769 95742490450497 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 384552482305383 670197433153600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 2691867376137681 4691382032075321 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block36 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 18843071632963767 32839674224527368 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block37 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 131901501430746369 229877719571691697 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 81 121 = true := by
  rw [slots]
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block39 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 11907 20748 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 83349 145600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 583443 1019564 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 4084101 7137312 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 28588707 49961548 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 200120949 349731200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block45 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 1400846643 2448118764 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block46 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 9805926501 17136831712 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block47 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 68641485507 119957822348 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block48 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 480490398549 839704756800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 3363432789843 5877933297964 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block50 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 23544029528901 41145533086112 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block51 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 164808206702307 288018731603148 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block52 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 1153657446916149 2016131121222400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block53 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 8075602128413043 14112917848557164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block54 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 56529214898891301 98790424939900512 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 243 364 = true := by
  rw [slots]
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
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block56 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 35721 62301 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block57 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 250047 437200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block58 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 1750329 3061493 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block59 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 12252303 21431544 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block60 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 85766121 150021901 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block61 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 600362847 1050154400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block62 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 4202539929 7351081893 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block63 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 29417779503 51457574344 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block64 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 205924456521 360203021501 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block65 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 1441471195647 2521421151600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block66 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 10090298369529 17649948062293 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block67 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 70632088586703 123549636437144 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block68 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 494424620106921 864847455061101 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block69 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 3460972340748447 6053932185428800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block70 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 24226806385239129 42377525298002693 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block71 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 169587644696673903 296642677086019944 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block55 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 729 1093 = true := by
  rw [slots]
  refine next_exp block56 ?_
  refine next_exp block57 ?_
  refine next_exp block58 ?_
  refine next_exp block59 ?_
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
  refine next_exp block70 ?_
  refine next_exp block71 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block73 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 107163 186960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block74 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 750141 1312000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block75 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 5250987 9187280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block76 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 36756909 64314240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block77 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 257298363 450202960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block78 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 1801088541 3151424000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block79 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 12607619787 22059971280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block80 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 88253338509 154419802240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block81 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 617773369563 1080938618960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block82 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 4324413586941 7566570336000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block83 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 30270895108587 52965992355280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block84 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 211896265760109 370761946490240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block85 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 1483273860320763 2595333625434960 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block86 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 10382917022245341 18167335378048000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block87 : slots 19 55 0 [(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 72680419155717387 127171347646339280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block72 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 2187 3280 = true := by
  rw [slots]
  refine next_exp block73 ?_
  refine next_exp block74 ?_
  refine next_exp block75 ?_
  refine next_exp block76 ?_
  refine next_exp block77 ?_
  refine next_exp block78 ?_
  refine next_exp block79 ?_
  refine next_exp block80 ?_
  refine next_exp block81 ?_
  refine next_exp block82 ?_
  refine next_exp block83 ?_
  refine next_exp block84 ?_
  refine next_exp block85 ?_
  refine next_exp block86 ?_
  refine next_exp block87 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block88 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 6561 9841 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block89 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 19683 29524 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block90 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 59049 88573 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block91 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 177147 265720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block92 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 531441 797161 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block93 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 1594323 2391484 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block94 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 4782969 7174453 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block95 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 14348907 21523360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block96 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 43046721 64570081 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block97 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 129140163 193710244 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block98 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 387420489 581130733 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block99 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 1162261467 1743392200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block100 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 3486784401 5230176601 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block101 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 10460353203 15690529804 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block102 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 31381059609 47071589413 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block103 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 94143178827 141214768240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block104 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 282429536481 423644304721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block105 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 847288609443 1270932914164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block106 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 2541865828329 3812798742493 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block107 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 7625597484987 11438396227480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block108 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 22876792454961 34315188682441 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block109 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 68630377364883 102945566047324 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block110 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 205891132094649 308836698141973 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block111 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 617673396283947 926510094425920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block112 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 1853020188851841 2779530283277761 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block113 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 5559060566555523 8338590849833284 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block114 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 16677181699666569 25015772549499853 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block115 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 50031545098999707 75047317648499560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block116 : slots 19 55 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 150094635296999121 225141952945498681 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma all318 : slots 19 55 0 [(3,3,false),(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 1 1 = true := by
  rw [slots]
  refine next_exp block1 ?_
  refine next_exp block20 ?_
  refine next_exp block38 ?_
  refine next_exp block55 ?_
  refine next_exp block72 ?_
  refine next_exp block88 ?_
  refine next_exp block89 ?_
  refine next_exp block90 ?_
  refine next_exp block91 ?_
  refine next_exp block92 ?_
  refine next_exp block93 ?_
  refine next_exp block94 ?_
  refine next_exp block95 ?_
  refine next_exp block96 ?_
  refine next_exp block97 ?_
  refine next_exp block98 ?_
  refine next_exp block99 ?_
  refine next_exp block100 ?_
  refine next_exp block101 ?_
  refine next_exp block102 ?_
  refine next_exp block103 ?_
  refine next_exp block104 ?_
  refine next_exp block105 ?_
  refine next_exp block106 ?_
  refine next_exp block107 ?_
  refine next_exp block108 ?_
  refine next_exp block109 ?_
  refine next_exp block110 ?_
  refine next_exp block111 ?_
  refine next_exp block112 ?_
  refine next_exp block113 ?_
  refine next_exp block114 ?_
  refine next_exp block115 ?_
  refine next_exp block116 ?_
  exact max_exp (by decide +kernel)



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,3,false),(7,2,false),(23,1,false),(29,1,false),(31,1,false),(53,1,false)] 55 2 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, t0, _, ⟨_, rfl, le0, _⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 55 ys := hy
  let X := 1 * (3:ℕ)^t0 * (7:ℕ)^t1 * (23:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (53:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(55^2) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (53:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (23:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=3) (by decide) all318 le0 (by simp) b1
  have tab2 := pick_slot (p:=7) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=23) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=53) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 t0
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 23 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 53 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp5 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 55 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=23) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=53) t5 hx (by decide) (by omega)))
  obtain ⟨den0,dm0,po0⟩ := lift_dense start (by decide : 1 < 3) (dvd_refl 1449850563) res3 (by decide : 0 < (1449850563:ℕ)) (by decide +kernel) (t0-3)
  obtain ⟨den1,dm1,po1⟩ := lift_dense den0 (by decide : 1 < 7) dm0 res7 po0 (by decide +kernel) (t1-2)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 23) dm1 res23 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 31) dm3 res31 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 53) dm4 res53 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 3 3 t0 le0,factor 7 2 t1 le1,factor 23 1 t2 le2,factor 29 1 t3 le3,factor 31 1 t4 le4,factor 53 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=0) (by decide : 20 ≤ 55) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part3

namespace Part4

def small : List ℕ := [1, 3, 7, 9, 21, 23]
def middle : List ℕ := [27, 29, 31, 49, 59, 63, 69, 87, 93, 147, 161, 177, 189, 203, 207, 217, 261, 279, 413, 441, 483, 531, 609, 621, 651, 667, 713, 783, 837, 899, 1127, 1239, 1323, 1357, 1421, 1449, 1519, 1593, 1711, 1827, 1829, 1953, 2001, 2139, 2697, 2891, 3381, 3717, 4071, 4263, 4347, 4557, 4669, 4991, 5133, 5481, 5487, 5859, 6003, 6293, 6417, 8091, 8673, 9499, 10143, 11151, 11977, 12213, 12789, 12803, 13671, 14007, 14973, 15399, 16461, 18009, 18879, 19251, 20677, 24273, 26019, 28497, 30429, 32683, 34937, 35931, 36639, 38367, 38409, 39353, 41013, 42021, 42067, 44051, 44919, 46197, 49383, 53041, 56637, 62031, 66493, 78057, 83839, 85491, 89621, 98049, 104811, 107793, 115227, 118059, 126063, 126201, 132153, 134757, 144739, 159123, 169911, 186093, 199479, 251517, 256473, 268863, 275471, 294147, 294469, 314433, 323379, 345681, 354177, 371287, 378603, 396459, 434217, 477369, 558279, 598437, 754551, 806589, 826413, 882441, 883407, 943299, 1013173, 1062531, 1113861, 1135809, 1189377, 1219943, 1302651, 1432107, 1795311, 1928297, 2061283, 2263653, 2419767, 2479239, 2599009, 2650221, 3039519, 3341583, 3659829, 3907953, 5784891, 6183849, 7437717, 7797027, 7950663, 8539601, 9118557, 10024749, 10979487, 17354673, 18551547, 23391081, 25618803, 27355671, 32938461, 52064019, 55654641, 59777207, 70173243, 76856409, 179331621, 230569227, 537994863]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 1613984589 :=
  checked small middle 19 (1613984589/2) 27 1613984589 (by decide +kernel) (by decide +kernel)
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


lemma res3 : Rep 1613984589 3 8 :=
  rep_checked 1613984589 3 8 [1, 7] (fun i => ([0, 1, 8] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res7 : Rep 1613984589 7 13 :=
  rep_checked 1613984589 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res23 : Rep 1613984589 23 41 :=
  rep_checked 1613984589 23 41 [1, 3, 7, 9, 21] (fun i => ([0, 1, 25, 3, 4, 28, 29, 7, 8, 9, 10, 11, 12, 13, 37, 38, 16, 17, 41, 19, 20, 21, 22] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 1613984589 29 47 :=
  rep_checked 1613984589 29 47 [1, 3, 7, 9, 21, 23] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 1613984589 31 49 :=
  rep_checked 1613984589 31 49 [1, 3, 7, 9, 21, 23, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 45, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res59 : Rep 1613984589 59 77 :=
  rep_checked 1613984589 59 77 [1, 3, 7, 9, 21, 23, 27, 29] (fun i => ([0, 1, 61, 3, 4, 64, 65, 7, 8, 9, 10, 11, 12, 13, 73, 74, 16, 17, 77, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 27 40 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 3969 6897 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 27783 48400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 194481 338921 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 1361367 2372568 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 9529569 16608097 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 66706983 116256800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 466948881 813797721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 3268642167 5696584168 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 22880495169 39876089297 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 160163466183 279132625200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 1121144263281 1953928376521 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 7848009842967 13677498635768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 54936068900769 95742490450497 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 384552482305383 670197433153600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 2691867376137681 4691382032075321 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 18843071632963767 32839674224527368 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block19 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 131901501430746369 229877719571691697 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 81 121 = true := by
  rw [slots]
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
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block21 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 11907 20748 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 83349 145600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 583443 1019564 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 4084101 7137312 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 28588707 49961548 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block26 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 200120949 349731200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 1400846643 2448118764 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 9805926501 17136831712 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 68641485507 119957822348 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 480490398549 839704756800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 3363432789843 5877933297964 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 23544029528901 41145533086112 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 164808206702307 288018731603148 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 1153657446916149 2016131121222400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 8075602128413043 14112917848557164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block36 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 56529214898891301 98790424939900512 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 243 364 = true := by
  rw [slots]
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block38 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 35721 62301 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block39 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 250047 437200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 1750329 3061493 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 12252303 21431544 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 85766121 150021901 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 600362847 1050154400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 4202539929 7351081893 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block45 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 29417779503 51457574344 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block46 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 205924456521 360203021501 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block47 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 1441471195647 2521421151600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block48 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 10090298369529 17649948062293 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 70632088586703 123549636437144 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block50 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 494424620106921 864847455061101 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block51 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 3460972340748447 6053932185428800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block52 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 24226806385239129 42377525298002693 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block53 : slots 19 61 0 [(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 169587644696673903 296642677086019944 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block37 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 729 1093 = true := by
  rw [slots]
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
  refine next_exp block53 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block54 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 2187 3280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block55 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 6561 9841 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block56 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 19683 29524 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block57 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 59049 88573 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block58 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 177147 265720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block59 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 531441 797161 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block60 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 1594323 2391484 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block61 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 4782969 7174453 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block62 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 14348907 21523360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block63 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 43046721 64570081 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block64 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 129140163 193710244 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block65 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 387420489 581130733 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block66 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 1162261467 1743392200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block67 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 3486784401 5230176601 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block68 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 10460353203 15690529804 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block69 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 31381059609 47071589413 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block70 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 94143178827 141214768240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block71 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 282429536481 423644304721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block72 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 847288609443 1270932914164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block73 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 2541865828329 3812798742493 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block74 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 7625597484987 11438396227480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block75 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 22876792454961 34315188682441 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block76 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 68630377364883 102945566047324 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block77 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 205891132094649 308836698141973 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block78 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 617673396283947 926510094425920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block79 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 1853020188851841 2779530283277761 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block80 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 5559060566555523 8338590849833284 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block81 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 16677181699666569 25015772549499853 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block82 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 50031545098999707 75047317648499560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block83 : slots 19 61 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 150094635296999121 225141952945498681 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma all318 : slots 19 61 0 [(3,3,false),(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 1 1 = true := by
  rw [slots]
  refine next_exp block1 ?_
  refine next_exp block2 ?_
  refine next_exp block20 ?_
  refine next_exp block37 ?_
  refine next_exp block54 ?_
  refine next_exp block55 ?_
  refine next_exp block56 ?_
  refine next_exp block57 ?_
  refine next_exp block58 ?_
  refine next_exp block59 ?_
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
  refine next_exp block70 ?_
  refine next_exp block71 ?_
  refine next_exp block72 ?_
  refine next_exp block73 ?_
  refine next_exp block74 ?_
  refine next_exp block75 ?_
  refine next_exp block76 ?_
  refine next_exp block77 ?_
  refine next_exp block78 ?_
  refine next_exp block79 ?_
  refine next_exp block80 ?_
  refine next_exp block81 ?_
  refine next_exp block82 ?_
  refine next_exp block83 ?_
  exact max_exp (by decide +kernel)



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,3,false),(7,2,false),(23,1,false),(29,1,false),(31,1,false),(59,1,false)] 61 2 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, t0, _, ⟨_, rfl, le0, _⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 61 ys := hy
  let X := 1 * (3:ℕ)^t0 * (7:ℕ)^t1 * (23:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (59:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(61^2) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (59:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (23:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=3) (by decide) all318 le0 (by simp) b1
  have tab2 := pick_slot (p:=7) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=23) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=59) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 t0
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 23 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 59 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp5 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 61 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=23) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=59) t5 hx (by decide) (by omega)))
  obtain ⟨den0,dm0,po0⟩ := lift_dense start (by decide : 1 < 3) (dvd_refl 1613984589) res3 (by decide : 0 < (1613984589:ℕ)) (by decide +kernel) (t0-3)
  obtain ⟨den1,dm1,po1⟩ := lift_dense den0 (by decide : 1 < 7) dm0 res7 po0 (by decide +kernel) (t1-2)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 23) dm1 res23 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 31) dm3 res31 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 59) dm4 res59 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 3 3 t0 le0,factor 7 2 t1 le1,factor 23 1 t2 le2,factor 29 1 t3 le3,factor 31 1 t4 le4,factor 59 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=0) (by decide : 20 ≤ 61) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part4

namespace Part5

def small : List ℕ := [1, 3, 7, 9, 21, 23]
def middle : List ℕ := [27, 29, 31, 49, 61, 63, 69, 87, 93, 147, 161, 183, 189, 203, 207, 217, 261, 279, 427, 441, 483, 549, 609, 621, 651, 667, 713, 783, 837, 899, 1127, 1281, 1323, 1403, 1421, 1449, 1519, 1647, 1769, 1827, 1891, 1953, 2001, 2139, 2697, 2989, 3381, 3843, 4209, 4263, 4347, 4557, 4669, 4991, 5307, 5481, 5673, 5859, 6003, 6293, 6417, 8091, 8967, 9821, 10143, 11529, 12383, 12627, 12789, 13237, 13671, 14007, 14973, 15921, 17019, 18009, 18879, 19251, 20677, 24273, 26901, 29463, 30429, 32683, 34937, 37149, 37881, 38367, 39711, 40687, 41013, 42021, 43493, 44051, 44919, 47763, 51057, 54839, 56637, 62031, 68747, 80703, 86681, 88389, 92659, 98049, 104811, 111447, 119133, 122061, 126063, 130479, 132153, 134757, 144739, 164517, 169911, 186093, 206241, 260043, 265167, 277977, 284809, 294147, 304451, 314433, 334341, 357399, 366183, 383873, 391437, 396459, 434217, 493551, 558279, 618723, 780129, 833931, 854427, 882441, 913353, 943299, 1013173, 1098549, 1151619, 1174311, 1189377, 1261297, 1302651, 1480653, 1856169, 1993663, 2131157, 2340387, 2501793, 2563281, 2687111, 2740059, 3039519, 3454857, 3783891, 3907953, 5980989, 6393471, 7689843, 8061333, 8220177, 8829079, 9118557, 10364571, 11351673, 17942967, 19180413, 24183999, 26487237, 27355671, 34055019, 53828901, 57541239, 61803553, 72551997, 79461711, 185410659, 238385133, 556231977]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 1668695931 :=
  checked small middle 19 (1668695931/2) 27 1668695931 (by decide +kernel) (by decide +kernel)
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


lemma res3 : Rep 1668695931 3 8 :=
  rep_checked 1668695931 3 8 [1, 7] (fun i => ([0, 1, 8] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res7 : Rep 1668695931 7 13 :=
  rep_checked 1668695931 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res23 : Rep 1668695931 23 41 :=
  rep_checked 1668695931 23 41 [1, 3, 7, 9, 21] (fun i => ([0, 1, 25, 3, 4, 28, 29, 7, 8, 9, 10, 11, 12, 13, 37, 38, 16, 17, 41, 19, 20, 21, 22] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 1668695931 29 47 :=
  rep_checked 1668695931 29 47 [1, 3, 7, 9, 21, 23] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 1668695931 31 49 :=
  rep_checked 1668695931 31 49 [1, 3, 7, 9, 21, 23, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 45, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res61 : Rep 1668695931 61 79 :=
  rep_checked 1668695931 61 79 [1, 3, 7, 9, 21, 23, 27, 29] (fun i => ([0, 1, 63, 3, 4, 66, 67, 7, 8, 9, 10, 11, 12, 13, 75, 76, 16, 17, 79, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 27 40 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 3969 6897 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 27783 48400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 194481 338921 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 1361367 2372568 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 9529569 16608097 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 66706983 116256800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 466948881 813797721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 3268642167 5696584168 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 22880495169 39876089297 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 160163466183 279132625200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 1121144263281 1953928376521 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 7848009842967 13677498635768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 54936068900769 95742490450497 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 384552482305383 670197433153600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 2691867376137681 4691382032075321 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 18843071632963767 32839674224527368 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block19 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 131901501430746369 229877719571691697 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 81 121 = true := by
  rw [slots]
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
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block21 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 11907 20748 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 83349 145600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 583443 1019564 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 4084101 7137312 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 28588707 49961548 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block26 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 200120949 349731200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 1400846643 2448118764 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 9805926501 17136831712 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 68641485507 119957822348 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 480490398549 839704756800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 3363432789843 5877933297964 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 23544029528901 41145533086112 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 164808206702307 288018731603148 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 1153657446916149 2016131121222400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 8075602128413043 14112917848557164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block36 : slots 19 63 0 [(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 56529214898891301 98790424939900512 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 243 364 = true := by
  rw [slots]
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
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block37 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 729 1093 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 2187 3280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block39 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 6561 9841 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 19683 29524 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 59049 88573 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 177147 265720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 531441 797161 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block44 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 1594323 2391484 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block45 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 4782969 7174453 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block46 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 14348907 21523360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block47 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 43046721 64570081 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block48 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 129140163 193710244 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 387420489 581130733 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block50 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 1162261467 1743392200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block51 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 3486784401 5230176601 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block52 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 10460353203 15690529804 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block53 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 31381059609 47071589413 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block54 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 94143178827 141214768240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block55 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 282429536481 423644304721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block56 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 847288609443 1270932914164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block57 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 2541865828329 3812798742493 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block58 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 7625597484987 11438396227480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block59 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 22876792454961 34315188682441 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block60 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 68630377364883 102945566047324 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block61 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 205891132094649 308836698141973 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block62 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 617673396283947 926510094425920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block63 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 1853020188851841 2779530283277761 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block64 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 5559060566555523 8338590849833284 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block65 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 16677181699666569 25015772549499853 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block66 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 50031545098999707 75047317648499560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block67 : slots 19 63 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 150094635296999121 225141952945498681 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma all318 : slots 19 63 0 [(3,3,false),(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 1 1 = true := by
  rw [slots]
  refine next_exp block1 ?_
  refine next_exp block2 ?_
  refine next_exp block20 ?_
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
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  refine next_exp block55 ?_
  refine next_exp block56 ?_
  refine next_exp block57 ?_
  refine next_exp block58 ?_
  refine next_exp block59 ?_
  refine next_exp block60 ?_
  refine next_exp block61 ?_
  refine next_exp block62 ?_
  refine next_exp block63 ?_
  refine next_exp block64 ?_
  refine next_exp block65 ?_
  refine next_exp block66 ?_
  refine next_exp block67 ?_
  exact max_exp (by decide +kernel)



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,3,false),(7,2,false),(23,1,false),(29,1,false),(31,1,false),(61,1,false)] 63 2 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, t0, _, ⟨_, rfl, le0, _⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 63 ys := hy
  let X := 1 * (3:ℕ)^t0 * (7:ℕ)^t1 * (23:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (61:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(63^2) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (61:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (23:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=3) (by decide) all318 le0 (by simp) b1
  have tab2 := pick_slot (p:=7) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=23) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=61) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 t0
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 23 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 61 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp5 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 63 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=23) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=61) t5 hx (by decide) (by omega)))
  obtain ⟨den0,dm0,po0⟩ := lift_dense start (by decide : 1 < 3) (dvd_refl 1668695931) res3 (by decide : 0 < (1668695931:ℕ)) (by decide +kernel) (t0-3)
  obtain ⟨den1,dm1,po1⟩ := lift_dense den0 (by decide : 1 < 7) dm0 res7 po0 (by decide +kernel) (t1-2)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 23) dm1 res23 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 31) dm3 res31 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 61) dm4 res61 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 3 3 t0 le0,factor 7 2 t1 le1,factor 23 1 t2 le2,factor 29 1 t3 le3,factor 31 1 t4 le4,factor 61 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=0) (by decide : 20 ≤ 63) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part5

namespace Part6

def small : List ℕ := [1, 3, 7, 9, 21, 23]
def middle : List ℕ := [27, 29, 31, 49, 63, 67, 69, 87, 93, 147, 161, 189, 201, 203, 207, 217, 261, 279, 441, 469, 483, 603, 609, 621, 651, 667, 713, 783, 837, 899, 1127, 1323, 1407, 1421, 1449, 1519, 1541, 1809, 1827, 1943, 1953, 2001, 2077, 2139, 2697, 3283, 3381, 4221, 4263, 4347, 4557, 4623, 4669, 4991, 5481, 5829, 5859, 6003, 6231, 6293, 6417, 8091, 9849, 10143, 10787, 12663, 12789, 13601, 13671, 13869, 14007, 14539, 14973, 17487, 18009, 18693, 18879, 19251, 20677, 24273, 29547, 30429, 32361, 32683, 34937, 38367, 40803, 41013, 41607, 42021, 43617, 44051, 44689, 44919, 47771, 52461, 56079, 56637, 60233, 62031, 75509, 88641, 95207, 97083, 98049, 101773, 104811, 122409, 126063, 130851, 132153, 134067, 134757, 143313, 144739, 169911, 180699, 186093, 226527, 285621, 291249, 294147, 305319, 312823, 314433, 334397, 367227, 392553, 396459, 402201, 421631, 429939, 434217, 542097, 558279, 679581, 856863, 882441, 915957, 938469, 943299, 1003191, 1013173, 1189377, 1206603, 1264893, 1289817, 1302651, 1385359, 1626291, 2038743, 2189761, 2340779, 2570589, 2747871, 2815407, 2951417, 3009573, 3039519, 3794679, 3907953, 4156077, 6569283, 7022337, 8446221, 8854251, 9028719, 9118557, 9697513, 11384037, 12468231, 19707849, 21067011, 26562753, 27355671, 29092539, 37404693, 59123547, 63201033, 67882591, 79688259, 87277617, 203647773, 261832851, 610943319]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 1832829957 :=
  checked small middle 19 (1832829957/2) 27 1832829957 (by decide +kernel) (by decide +kernel)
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


lemma res3 : Rep 1832829957 3 8 :=
  rep_checked 1832829957 3 8 [1, 7] (fun i => ([0, 1, 8] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res7 : Rep 1832829957 7 13 :=
  rep_checked 1832829957 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res23 : Rep 1832829957 23 41 :=
  rep_checked 1832829957 23 41 [1, 3, 7, 9, 21] (fun i => ([0, 1, 25, 3, 4, 28, 29, 7, 8, 9, 10, 11, 12, 13, 37, 38, 16, 17, 41, 19, 20, 21, 22] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res29 : Rep 1832829957 29 47 :=
  rep_checked 1832829957 29 47 [1, 3, 7, 9, 21, 23] (fun i => ([0, 1, 31, 3, 4, 34, 35, 7, 8, 9, 10, 11, 12, 13, 43, 44, 16, 17, 47, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 1832829957 31 49 :=
  rep_checked 1832829957 31 49 [1, 3, 7, 9, 21, 23, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 45, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res67 : Rep 1832829957 67 85 :=
  rep_checked 1832829957 67 85 [1, 3, 7, 9, 21, 23, 27, 29] (fun i => ([0, 1, 69, 3, 4, 72, 73, 7, 8, 9, 10, 11, 12, 13, 81, 82, 16, 17, 85, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 27 40 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 81 121 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 243 364 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 729 1093 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 2187 3280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 6561 9841 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 19683 29524 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block8 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 59049 88573 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 177147 265720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 531441 797161 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 1594323 2391484 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 4782969 7174453 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 14348907 21523360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 43046721 64570081 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 129140163 193710244 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 387420489 581130733 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block17 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 1162261467 1743392200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 3486784401 5230176601 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block19 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 10460353203 15690529804 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block20 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 31381059609 47071589413 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block21 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 94143178827 141214768240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 282429536481 423644304721 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 847288609443 1270932914164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 2541865828329 3812798742493 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 7625597484987 11438396227480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block26 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 22876792454961 34315188682441 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 68630377364883 102945566047324 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 205891132094649 308836698141973 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 617673396283947 926510094425920 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 1853020188851841 2779530283277761 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 5559060566555523 8338590849833284 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 16677181699666569 25015772549499853 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block33 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 50031545098999707 75047317648499560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 19 69 0 [(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 150094635296999121 225141952945498681 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma all318 : slots 19 69 0 [(3,3,false),(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 1 1 = true := by
  rw [slots]
  refine next_exp block1 ?_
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
  refine next_exp block17 ?_
  refine next_exp block18 ?_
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
  exact max_exp (by decide +kernel)



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,3,false),(7,2,false),(23,1,false),(29,1,false),(31,1,false),(67,1,false)] 69 2 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, t0, _, ⟨_, rfl, le0, _⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, ⟨_, t5, _, ⟨_, rfl, le5, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 69 ys := hy
  let X := 1 * (3:ℕ)^t0 * (7:ℕ)^t1 * (23:ℕ)^t2 * (29:ℕ)^t3 * (31:ℕ)^t4 * (67:ℕ)^t5
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b6 : X*(69^2) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b6
  have b5 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (67:ℕ)^t5 by positivity))).trans_lt b6
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (29:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (23:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=3) (by decide) all318 le0 (by simp) b1
  have tab2 := pick_slot (p:=7) (r:=2) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=23) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=29) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=31) (r:=1) (by decide) tab4 le4 (by simp) b5
  have tab6 := pick_slot (p:=67) (r:=1) (by decide) tab5 le5 (by simp) b6
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 t0
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 23 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 29 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 31 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp4 (by decide) (by decide))) su4 t4
  have hp5 : Nat.Prime 67 := by norm_num
  have su6 := sigma_mul hp5 ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hp5 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp5 (by decide) (by decide))).mul_left (cp (p:=23) t2 hp5 (by decide) (by decide))).mul_left (cp (p:=29) t3 hp5 (by decide) (by decide))).mul_left (cp (p:=31) t4 hp5 (by decide) (by decide))) su5 t5
  have cop (x : ℕ) (hx : x.Prime) (kx : 69 ≤ x) : Nat.Coprime X x := by
    exact (((((((Nat.coprime_one_left _).mul_left (cp (p:=3) t0 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=23) t2 hx (by decide) (by omega))).mul_left (cp (p:=29) t3 hx (by decide) (by omega))).mul_left (cp (p:=31) t4 hx (by decide) (by omega))).mul_left (cp (p:=67) t5 hx (by decide) (by omega)))
  obtain ⟨den0,dm0,po0⟩ := lift_dense start (by decide : 1 < 3) (dvd_refl 1832829957) res3 (by decide : 0 < (1832829957:ℕ)) (by decide +kernel) (t0-3)
  obtain ⟨den1,dm1,po1⟩ := lift_dense den0 (by decide : 1 < 7) dm0 res7 po0 (by decide +kernel) (t1-2)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 23) dm1 res23 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 29) dm2 res29 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 31) dm3 res31 po3 (by decide +kernel) (t4-1)
  obtain ⟨den5,dm5,po5⟩ := lift_dense den4 (by decide : 1 < 67) dm4 res67 po4 (by decide +kernel) (t5-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 3 3 t0 le0,factor 7 2 t1 le1,factor 23 1 t2 le2,factor 29 1 t3 le3,factor 31 1 t4 le4,factor 67 1 t5 le5]
    convert den5 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=0) (by decide : 20 ≤ 69) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su6 full tab6 hn hw hd

end Part6

end FillExcess

open FillExcess

set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  change (Close [(3,3,false),(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)] 39 2 ∧
    Close [(3,3,false),(7,1,false),(23,1,false),(29,1,false),(31,1,false),(43,1,false)] 45 2 ∧
    Close [(3,3,false),(7,1,false),(23,1,false),(29,1,false),(31,1,false),(47,1,false)] 49 2 ∧
    Close [(3,3,false),(7,2,false),(23,1,false),(29,1,false),(31,1,false)] 69 3) → Close [(3,3,false),(7,1,false),(23,1,false),(29,1,false),(31,1,false)] 33 3
  rintro ⟨h0,h1,h2,h3⟩
  exact (splitExp [(3,3,false)] (p:=7) (e:=1) (D:=[(23,1,false),(29,1,false),(31,1,false)]) (noPrime (K:=33) (L:=37) (by decide +kernel) (firstCut (p:=37) (r:=2) (D:=[(3,3,false),(7,1,true),(23,1,false),(29,1,false),(31,1,false)]) (by decide) (subsume (B:=[(3,3,false),(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)]) (L:=39) (by decide) (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ .nil)))))) h0) (noPrime (K:=39) (L:=41) (by decide +kernel) (firstCut (p:=41) (r:=2) (D:=[(3,3,false),(7,1,true),(23,1,false),(29,1,false),(31,1,false)]) (by decide) Part0.result (firstCut (p:=43) (r:=2) (D:=[(3,3,false),(7,1,true),(23,1,false),(29,1,false),(31,1,false)]) (by decide) (subsume (B:=[(3,3,false),(7,1,false),(23,1,false),(29,1,false),(31,1,false),(43,1,false)]) (L:=45) (by decide) (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ .nil)))))) h1) (noPrime (K:=45) (L:=47) (by decide +kernel) (firstCut (p:=47) (r:=2) (D:=[(3,3,false),(7,1,true),(23,1,false),(29,1,false),(31,1,false)]) (by decide) (subsume (B:=[(3,3,false),(7,1,false),(23,1,false),(29,1,false),(31,1,false),(47,1,false)]) (L:=49) (by decide) (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ .nil)))))) h2) Part1.result))))))) (noPrime (K:=33) (L:=37) (by decide +kernel) (firstCut (p:=37) (r:=2) (D:=[(3,3,false),(7,2,false),(23,1,false),(29,1,false),(31,1,false)]) (by decide) (subsume (B:=[(3,3,false),(7,1,false),(23,1,false),(29,1,false),(31,1,false),(37,1,false)]) (L:=39) (by decide) (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ .nil)))))) h0) (noPrime (K:=39) (L:=41) (by decide +kernel) (firstCut (p:=41) (r:=2) (D:=[(3,3,false),(7,2,false),(23,1,false),(29,1,false),(31,1,false)]) (by decide) Part2.result (firstCut (p:=43) (r:=2) (D:=[(3,3,false),(7,2,false),(23,1,false),(29,1,false),(31,1,false)]) (by decide) (subsume (B:=[(3,3,false),(7,1,false),(23,1,false),(29,1,false),(31,1,false),(43,1,false)]) (L:=45) (by decide) (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ .nil)))))) h1) (noPrime (K:=45) (L:=47) (by decide +kernel) (firstCut (p:=47) (r:=2) (D:=[(3,3,false),(7,2,false),(23,1,false),(29,1,false),(31,1,false)]) (by decide) (subsume (B:=[(3,3,false),(7,1,false),(23,1,false),(29,1,false),(31,1,false),(47,1,false)]) (L:=49) (by decide) (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ (.cons ⟨rfl, by decide, by decide⟩ .nil)))))) h2) (noPrime (K:=49) (L:=53) (by decide +kernel) (firstCut (p:=53) (r:=2) (D:=[(3,3,false),(7,2,false),(23,1,false),(29,1,false),(31,1,false)]) (by decide) Part3.result (noPrime (K:=55) (L:=59) (by decide +kernel) (firstCut (p:=59) (r:=2) (D:=[(3,3,false),(7,2,false),(23,1,false),(29,1,false),(31,1,false)]) (by decide) Part4.result (firstCut (p:=61) (r:=2) (D:=[(3,3,false),(7,2,false),(23,1,false),(29,1,false),(31,1,false)]) (by decide) Part5.result (noPrime (K:=63) (L:=67) (by decide +kernel) (firstCut (p:=67) (r:=2) (D:=[(3,3,false),(7,2,false),(23,1,false),(29,1,false),(31,1,false)]) (by decide) Part6.result h3)))))))))))))))
