import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1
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

def small : List ℕ := [1, 3, 7, 9, 19, 21, 27, 31, 37]
def middle : List ℕ := [57, 63, 81, 93, 111, 133, 171, 189, 217, 243, 259, 279, 333, 399, 513, 567, 589, 651, 703, 729, 777, 837, 999, 1147, 1197, 1539, 1701, 1767, 1953, 2109, 2187, 2331, 2511, 2997, 3441, 3591, 4123, 4617, 4921, 5103, 5301, 5859, 6327, 6561, 6993, 7533, 8029, 8991, 10323, 10773, 12369, 13851, 14763, 15309, 15903, 17577, 18981, 19683, 20979, 21793, 22599, 24087, 26973, 30969, 32319, 37107, 41553, 44289, 45927, 47709, 52731, 56943, 62937, 65379, 67797, 72261, 80919, 92907, 96957, 111321, 124659, 132867, 137781, 143127, 152551, 158193, 170829, 188811, 196137, 203391, 216783, 242757, 278721, 290871, 333963, 373977, 398601, 429381, 457653, 474579, 512487, 566433, 588411, 610173, 650349, 728271, 836163, 872613, 1001889, 1195803, 1288143, 1372959, 1423737, 1537461, 1699299, 1765233, 1951047, 2508489, 2617839, 3005667, 3587409, 3864429, 4118877, 4271211, 4612383, 5097897, 5295699, 5853141, 7525467, 9017001, 10762227, 11593287, 12356631, 13837149, 15887097, 17559423, 22576401, 27051003, 32286681, 37069893, 47661291, 52678269, 81153009, 96860043, 111209679, 142983873, 158034807, 333629037, 428951619, 1000887111]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 3002661333 :=
  checked small middle 19 (3002661333/2) 118 3002661333 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 3002661333 7 13 :=
  rep_checked 3002661333 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 3002661333 19 37 :=
  rep_checked 3002661333 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 3002661333 31 76 :=
  rep_checked 3002661333 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res37 : Rep 3002661333 37 79 :=
  rep_checked 3002661333 37 79 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 39, 3, 4, 79, 43, 7, 8, 9, 10, 11, 12, 13, 51, 52, 16, 17, 55, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma row6 : screen (nextPrime 19 1 3002661333 5744189440) 39 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row7 : screen (nextPrime 19 1 3002661333 5744189440) 43 10 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row8 : screen (nextPrime 19 1 3002661333 5744189440) 53 39 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 39 2 [] 3002661333 5744189440 = true := by
  rw [slots]
  exact many_cert (L:=91) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=4) (n:=49) row6 (window_cat (m:=10) (n:=39) row7 row8))

set_option maxHeartbeats 6400000 in
lemma row10 : screen (nextPrime 19 1 111098469321 212686172160) 39 28 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row11 : screen (nextPrime 19 1 111098469321 212686172160) 67 27 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 19 39 2 [] 111098469321 212686172160 = true := by
  rw [slots]
  exact many_cert (L:=93) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=28) (n:=27) row10 row11)

set_option maxHeartbeats 6400000 in
lemma block12 : slots 19 39 2 [] 4110643364877 7869539532800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 19 39 2 [] 152093804500449 291173113876480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 39 2 [(37,1,false)] 81153009 151162880 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block9 ?_
  refine next_exp block12 ?_
  refine next_exp block13 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row16 : screen (nextPrime 19 1 93082501323 178249378560) 39 20 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row17 : screen (nextPrime 19 1 93082501323 178249378560) 59 36 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 39 2 [] 93082501323 178249378560 = true := by
  rw [slots]
  exact many_cert (L:=94) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=20) (n:=36) row16 row17)

set_option maxHeartbeats 6400000 in
lemma block18 : slots 19 39 2 [] 3444052548951 6599917779840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block19 : slots 19 39 2 [] 127429944311187 244201648627200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 19 39 2 [(37,1,false)] 2515743279 4690773120 = true := by
  rw [slots]
  refine next_exp block15 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block20 : slots 19 39 2 [(37,1,false)] 77988041649 145418690560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block21 : slots 19 39 2 [(37,1,false)] 2417629291119 4507984131200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 19 39 2 [(37,1,false)] 74946508024689 139747512791040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 39 2 [(31,1,false),(37,1,false)] 2617839 4723840 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block14 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row26 : screen (nextPrime 19 1 57050565327 109426808832) 39 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row27 : screen (nextPrime 19 1 57050565327 109426808832) 47 51 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 19 39 2 [] 57050565327 109426808832 = true := by
  rw [slots]
  exact many_cert (L:=97) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=8) (n:=51) row26 row27)

set_option maxHeartbeats 6400000 in
lemma block28 : slots 19 39 2 [] 2110870917099 4051671579648 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 19 39 2 [] 78102223932663 149914728099840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 19 39 2 [(37,1,false)] 1541907171 2879652864 = true := by
  rw [slots]
  refine next_exp block25 ?_
  refine next_exp block28 ?_
  refine next_exp block29 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block30 : slots 19 39 2 [(37,1,false)] 47799122301 89359227936 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 19 39 2 [(37,1,false)] 1481772791331 2770226055168 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block32 : slots 19 39 2 [(37,1,false)] 45934956531261 85877097699360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 39 2 [(31,1,false),(37,1,false)] 49738941 89989152 = true := by
  rw [slots]
  refine next_exp block24 ?_
  refine next_exp block30 ?_
  refine next_exp block31 ?_
  refine next_exp block32 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block33 : slots 19 39 2 [(31,1,false),(37,1,false)] 945039879 1710030080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block34 : slots 19 39 2 [(31,1,false),(37,1,false)] 17955757701 32490807712 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 19 39 2 [(31,1,false),(37,1,false)] 341159396319 617325582720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block36 : slots 19 39 2 [(31,1,false),(37,1,false)] 6482028530061 11729186307872 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block37 : slots 19 39 2 [(31,1,false),(37,1,false)] 123158542071159 222854540085760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 137781 236192 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block23 ?_
  refine next_exp block33 ?_
  refine next_exp block34 ?_
  refine next_exp block35 ?_
  refine next_exp block36 ?_
  refine next_exp block37 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row42 : screen (nextPrime 19 1 21018629331 40927349760) 39 2 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row43 : screen (nextPrime 19 0 861763802571 1718948689920) 43 556 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row44 : screen (nextPrime 19 0 861763802571 1718948689920) 599 531 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row45 : scan 19 1 43 861763802571 1718948689920 = true := by
  exact many_cert (L:=1129) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=556) (n:=531) row43 row44)

set_option maxHeartbeats 6400000 in
lemma row46 : scan 19 1 43 35332315905411 70517823636480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row47 : scan 19 1 43 1448624952121851 2891271696445440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row48 : nextPrime 19 1 21018629331 40927349760 41 = true := by
  unfold nextPrime
  refine next_exp row45 ?_
  refine next_exp row46 ?_
  refine next_exp row47 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row49 : screen (nextPrime 19 1 21018629331 40927349760) 41 1 = true := by
  exact window_one row48

set_option maxHeartbeats 6400000 in
lemma row50 : screen (nextPrime 19 1 21018629331 40927349760) 42 1 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row51 : screen (nextPrime 19 0 903801061233 1800803389440) 45 388 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row52 : screen (nextPrime 19 0 903801061233 1800803389440) 433 365 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row53 : scan 19 1 45 903801061233 1800803389440 = true := by
  exact many_cert (L:=797) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=388) (n:=365) row51 row52)

set_option maxHeartbeats 6400000 in
lemma row54 : scan 19 1 45 38863445633019 77475473095680 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row55 : scan 19 1 45 1671128162219817 3331486270464000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row56 : nextPrime 19 1 21018629331 40927349760 43 = true := by
  unfold nextPrime
  refine next_exp row53 ?_
  refine next_exp row54 ?_
  refine next_exp row55 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row57 : screen (nextPrime 19 1 21018629331 40927349760) 43 1 = true := by
  exact window_one row56

set_option maxHeartbeats 6400000 in
lemma row58 : screen (nextPrime 19 1 21018629331 40927349760) 44 3 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row59 : scan 19 1 49 987875578557 1964512788480 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row60 : scan 19 1 49 46430152192179 92373028408320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row61 : scan 19 1 49 2182217153032413 4341573262540800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row62 : nextPrime 19 1 21018629331 40927349760 47 = true := by
  unfold nextPrime
  refine next_exp row59 ?_
  refine next_exp row60 ?_
  refine next_exp row61 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row63 : screen (nextPrime 19 1 21018629331 40927349760) 47 1 = true := by
  exact window_one row62

set_option maxHeartbeats 6400000 in
lemma row64 : screen (nextPrime 19 1 21018629331 40927349760) 48 11 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row65 : screen (nextPrime 19 1 21018629331 40927349760) 59 2 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row66 : screen (nextPrime 19 1 21018629331 40927349760) 61 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row67 : screen (nextPrime 19 1 21018629331 40927349760) 67 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row68 : screen (nextPrime 19 1 21018629331 40927349760) 73 16 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row69 : screen (nextPrime 19 1 21018629331 40927349760) 89 63 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 19 39 2 [] 21018629331 40927349760 = true := by
  rw [slots]
  exact many_cert (L:=151) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=9) (n:=104) (window_cat (m:=4) (n:=5) (window_cat (m:=2) (n:=2) row42 (window_cat (m:=1) (n:=1) row49 row50)) (window_cat (m:=1) (n:=4) row57 (window_cat (m:=3) (n:=1) row58 row63))) (window_cat (m:=19) (n:=85) (window_cat (m:=11) (n:=8) row64 (window_cat (m:=2) (n:=6) row65 row66)) (window_cat (m:=6) (n:=79) row67 (window_cat (m:=16) (n:=63) row68 row69))))

set_option maxHeartbeats 6400000 in
lemma row71 : screen (nextPrime 19 1 777689285247 1515388976640) 39 40 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row72 : screen (nextPrime 19 1 777689285247 1515388976640) 79 77 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block70 : slots 19 39 2 [] 777689285247 1515388976640 = true := by
  rw [slots]
  exact many_cert (L:=155) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=40) (n:=77) row71 row72)

set_option maxHeartbeats 6400000 in
lemma block73 : slots 19 39 2 [] 28774503554139 56070469171200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 19 39 2 [(37,1,false)] 568071063 1077035520 = true := by
  rw [slots]
  refine next_exp block41 ?_
  refine next_exp block70 ?_
  refine next_exp block73 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row76 : screen (nextPrime 19 1 651577509261 1270026822240) 39 34 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row77 : screen (nextPrime 19 1 651577509261 1270026822240) 73 85 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block75 : slots 19 39 2 [] 651577509261 1270026822240 = true := by
  rw [slots]
  exact many_cert (L:=157) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=34) (n:=85) row76 row77)

set_option maxHeartbeats 6400000 in
lemma block78 : slots 19 39 2 [] 24108367842657 47024414181360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block74 : slots 19 39 2 [(37,1,false)] 17610202953 33421758480 = true := by
  rw [slots]
  refine next_exp block75 ?_
  refine next_exp block78 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block79 : slots 19 39 2 [(37,1,false)] 545916291543 1036108170240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block80 : slots 19 39 2 [(37,1,false)] 16923405037833 32119386934800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block39 : slots 19 39 2 [(31,1,false),(37,1,false)] 18324873 33657360 = true := by
  rw [slots]
  refine next_exp block40 ?_
  refine next_exp block74 ?_
  refine next_exp block79 ?_
  refine next_exp block80 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row84 : screen (nextPrime 19 1 399353957289 779666012928) 39 32 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row85 : screen (nextPrime 19 1 399353957289 779666012928) 71 18 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row86 : screen (nextPrime 19 1 399353957289 779666012928) 89 79 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block83 : slots 19 39 2 [] 399353957289 779666012928 = true := by
  rw [slots]
  exact many_cert (L:=167) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=32) (n:=97) row84 (window_cat (m:=18) (n:=79) row85 row86))

set_option maxHeartbeats 6400000 in
lemma block87 : slots 19 39 2 [] 14776096419693 28868160004992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block82 : slots 19 39 2 [(37,1,false)] 10793350197 20517526656 = true := by
  rw [slots]
  refine next_exp block83 ?_
  refine next_exp block87 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block88 : slots 19 39 2 [(37,1,false)] 334593856107 636684499044 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block89 : slots 19 39 2 [(37,1,false)] 10372409539317 19737860643072 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block90 : slots 19 39 2 [(37,1,false)] 321544695718827 611874321107940 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block81 : slots 19 39 2 [(31,1,false),(37,1,false)] 348172587 641172708 = true := by
  rw [slots]
  refine next_exp block82 ?_
  refine next_exp block88 ?_
  refine next_exp block89 ?_
  refine next_exp block90 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block91 : slots 19 39 2 [(31,1,false),(37,1,false)] 6615279153 12183964320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block92 : slots 19 39 2 [(31,1,false),(37,1,false)] 125690303907 231497004948 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block93 : slots 19 39 2 [(31,1,false),(37,1,false)] 2388115774233 4398444776880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block94 : slots 19 39 2 [(31,1,false),(37,1,false)] 45374199710427 83570452443588 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 964467 1682868 = true := by
  rw [slots]
  refine next_exp block39 ?_
  refine next_exp block81 ?_
  refine next_exp block91 ?_
  refine next_exp block92 ?_
  refine next_exp block93 ?_
  refine next_exp block94 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row99 : screen (nextPrime 19 1 147130405317 287209472000) 39 20 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row100 : screen (nextPrime 19 1 147130405317 287209472000) 59 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row101 : screen (nextPrime 19 1 147130405317 287209472000) 67 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row102 : screen (nextPrime 19 1 147130405317 287209472000) 79 34 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row103 : screen (nextPrime 19 1 147130405317 287209472000) 113 54 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block98 : slots 19 39 2 [] 147130405317 287209472000 = true := by
  rw [slots]
  exact many_cert (L:=166) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=28) (n:=100) (window_cat (m:=20) (n:=8) row99 row100) (window_cat (m:=12) (n:=88) row101 (window_cat (m:=34) (n:=54) row102 row103)))

set_option maxHeartbeats 6400000 in
lemma block104 : slots 19 39 2 [] 5443824996729 10634308608000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block105 : slots 19 39 2 [] 201421524878973 393476976640000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block97 : slots 19 39 2 [(37,1,false)] 3976497441 7558144000 = true := by
  rw [slots]
  refine next_exp block98 ?_
  refine next_exp block104 ?_
  refine next_exp block105 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block106 : slots 19 39 2 [(37,1,false)] 123271420671 234538656000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block107 : slots 19 39 2 [(37,1,false)] 3821414040801 7270934528000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block108 : slots 19 39 2 [(37,1,false)] 118463835264831 225399206560000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block96 : slots 19 39 2 [(31,1,false),(37,1,false)] 128274111 236192000 = true := by
  rw [slots]
  refine next_exp block97 ?_
  refine next_exp block106 ?_
  refine next_exp block107 ?_
  refine next_exp block108 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block109 : slots 19 39 2 [(31,1,false),(37,1,false)] 2437208109 4499457600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block110 : slots 19 39 2 [(31,1,false),(37,1,false)] 46306954071 85501504000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block111 : slots 19 39 2 [(31,1,false),(37,1,false)] 879832127349 1624540385600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block112 : slots 19 39 2 [(31,1,false),(37,1,false)] 16716810419631 30866279136000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block113 : slots 19 39 2 [(31,1,false),(37,1,false)] 317619397972989 586459315393600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block95 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 6751269 11809600 = true := by
  rw [slots]
  refine next_exp block96 ?_
  refine next_exp block109 ?_
  refine next_exp block110 ?_
  refine next_exp block111 ?_
  refine next_exp block112 ?_
  refine next_exp block113 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row118 : screen (nextPrime 19 1 1029912837219 2011184327680) 39 64 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row119 : screen (nextPrime 19 1 1029912837219 2011184327680) 103 67 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block117 : slots 19 39 2 [] 1029912837219 2011184327680 = true := by
  rw [slots]
  exact many_cert (L:=169) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=64) (n:=67) row118 row119)

set_option maxHeartbeats 6400000 in
lemma block120 : slots 19 39 2 [] 38106774977103 74466746027520 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block116 : slots 19 39 2 [(37,1,false)] 27835482087 52925903360 = true := by
  rw [slots]
  refine next_exp block117 ?_
  refine next_exp block120 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block121 : slots 19 39 2 [(37,1,false)] 862899944697 1642356938640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block122 : slots 19 39 2 [(37,1,false)] 26749898285607 50914719032320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block115 : slots 19 39 2 [(31,1,false),(37,1,false)] 897918777 1653934480 = true := by
  rw [slots]
  refine next_exp block116 ?_
  refine next_exp block121 ?_
  refine next_exp block122 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block123 : slots 19 39 2 [(31,1,false),(37,1,false)] 17060456763 31507451844 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block124 : slots 19 39 2 [(31,1,false),(37,1,false)] 324148678497 598724281760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block125 : slots 19 39 2 [(31,1,false),(37,1,false)] 6158824891443 11375844050164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block126 : slots 19 39 2 [(31,1,false),(37,1,false)] 117017672937417 216141119649840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block114 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 47258883 82696724 = true := by
  rw [slots]
  refine next_exp block115 ?_
  refine next_exp block123 ?_
  refine next_exp block124 ?_
  refine next_exp block125 ?_
  refine next_exp block126 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block127 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 330812181 578906592 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block128 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 2315685267 4052375668 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block129 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 16209796869 28366659200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block130 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 113468578083 198566643924 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block131 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 794280046581 1389966536992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block132 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 5559960326067 9729765788468 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block133 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 38919722282469 68108360548800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block134 : slots 19 39 2 [(19,1,false),(31,1,false),(37,1,false)] 272438055977283 476758523871124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 39 2 [(7,1,false),(19,1,false),(31,1,false),(37,1,false)] 19683 29524 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block38 ?_
  refine next_exp block95 ?_
  refine next_exp block114 ?_
  refine next_exp block127 ?_
  refine next_exp block128 ?_
  refine next_exp block129 ?_
  refine next_exp block130 ?_
  refine next_exp block131 ?_
  refine next_exp block132 ?_
  refine next_exp block133 ?_
  refine next_exp block134 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all583 : slots 19 39 2 [(3,9,true),(7,1,false),(19,1,false),(31,1,false),(37,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,9,true),(7,1,false),(19,1,false),(31,1,false),(37,1,false)] 39 4 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 39 ys := hy
  let X := 1 * (3:ℕ)^9 * (7:ℕ)^t1 * (19:ℕ)^t2 * (31:ℕ)^t3 * (37:ℕ)^t4
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b5 : X*(39^4) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b5
  have b4 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (37:ℕ)^t4 by positivity))).trans_lt b5
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=9) (e:=9) (by decide) all583 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=31) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=37) (r:=1) (by decide) tab4 le4 (by simp) b5
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 9
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 9 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 9 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 31 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 9 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 37 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 9 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=31) t3 hp4 (by decide) (by decide))) su4 t4
  have cop (x : ℕ) (hx : x.Prime) (kx : 39 ≤ x) : Nat.Coprime X x := by
    exact ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 9 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=31) t3 hx (by decide) (by omega))).mul_left (cp (p:=37) t4 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 3002661333) res7 (by decide : 0 < (3002661333:ℕ)) (by decide +kernel) (t1-1)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 31) dm2 res31 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 37) dm3 res37 po3 (by decide +kernel) (t4-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 7 1 t1 le1,factor 19 1 t2 le2,factor 31 1 t3 le3,factor 37 1 t4 le4]
    convert den4 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=2) (by decide : 20 ≤ 39) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su5 full tab5 hn hw hd

end Part0

namespace Part1

def small : List ℕ := [1, 3, 7, 9, 19, 21, 27, 31, 41]
def middle : List ℕ := [57, 63, 81, 93, 123, 133, 171, 189, 217, 243, 279, 287, 369, 399, 513, 567, 589, 651, 729, 779, 837, 861, 1107, 1197, 1271, 1539, 1701, 1767, 1953, 2187, 2337, 2511, 2583, 3321, 3591, 3813, 4123, 4617, 5103, 5301, 5453, 5859, 6561, 7011, 7533, 7749, 8897, 9963, 10773, 11439, 12369, 13851, 15309, 15903, 16359, 17577, 19683, 21033, 22599, 23247, 24149, 26691, 29889, 32319, 34317, 37107, 41553, 45927, 47709, 49077, 52731, 63099, 67797, 69741, 72447, 80073, 89667, 96957, 102951, 111321, 124659, 137781, 143127, 147231, 158193, 169043, 189297, 203391, 209223, 217341, 240219, 269001, 290871, 308853, 333963, 373977, 429381, 441693, 474579, 507129, 567891, 610173, 627669, 652023, 720657, 807003, 872613, 926559, 1001889, 1288143, 1325079, 1423737, 1521387, 1703673, 1883007, 1956069, 2161971, 2617839, 2779677, 3005667, 3864429, 3975237, 4271211, 4564161, 5111019, 5649021, 5868207, 6485913, 8339031, 9017001, 11593287, 11925711, 13692483, 15333057, 17604621, 19457739, 25017093, 27051003, 35777133, 41077449, 52813863, 58373217, 81153009, 107331399, 123232347, 158441589, 175119651, 369697041, 475324767, 1109091123]

set_option maxHeartbeats 1600000 in
lemma start : Dense 19 3327273369 :=
  checked small middle 19 (3327273369/2) 122 3327273369 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 3327273369 7 13 :=
  rep_checked 3327273369 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 3327273369 19 37 :=
  rep_checked 3327273369 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 3327273369 31 76 :=
  rep_checked 3327273369 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res41 : Rep 3327273369 41 59 :=
  rep_checked 3327273369 41 59 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 43, 3, 4, 46, 47, 7, 8, 9, 10, 11, 12, 13, 55, 56, 16, 17, 59, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma row6 : screen (nextPrime 19 1 3327273369 6348840960) 43 24 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row7 : screen (nextPrime 19 1 3327273369 6348840960) 67 21 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 19 43 2 [] 3327273369 6348840960 = true := by
  rw [slots]
  exact many_cert (L:=87) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=24) (n:=21) row6 row7)

set_option maxHeartbeats 6400000 in
lemma block8 : slots 19 43 2 [] 136418208129 260453642240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 19 43 2 [] 5593146533289 10678750494720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 19 43 2 [] 229319007864849 437828921446400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block4 : slots 19 43 2 [(41,1,false)] 81153009 151162880 = true := by
  rw [slots]
  refine next_exp block5 ?_
  refine next_exp block8 ?_
  refine next_exp block9 ?_
  refine next_exp block10 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block11 : slots 19 43 2 [(41,1,false)] 2515743279 4690773120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 19 43 2 [(41,1,false)] 77988041649 145418690560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 19 43 2 [(41,1,false)] 2417629291119 4507984131200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 19 43 2 [(41,1,false)] 74946508024689 139747512791040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 19 43 2 [(31,1,false),(41,1,false)] 2617839 4723840 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block11 ?_
  refine next_exp block12 ?_
  refine next_exp block13 ?_
  refine next_exp block14 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block17 : slots 19 43 2 [] 63218194011 120945420288 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block18 : slots 19 43 2 [] 2591945954451 4961641884672 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block19 : slots 19 43 2 [] 106269784132491 203430196924416 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block16 : slots 19 43 2 [(41,1,false)] 1541907171 2879652864 = true := by
  rw [slots]
  refine next_exp block17 ?_
  refine next_exp block18 ?_
  refine next_exp block19 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block20 : slots 19 43 2 [(41,1,false)] 47799122301 89359227936 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block21 : slots 19 43 2 [(41,1,false)] 1481772791331 2770226055168 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block22 : slots 19 43 2 [(41,1,false)] 45934956531261 85877097699360 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block15 : slots 19 43 2 [(31,1,false),(41,1,false)] 49738941 89989152 = true := by
  rw [slots]
  refine next_exp block16 ?_
  refine next_exp block20 ?_
  refine next_exp block21 ?_
  refine next_exp block22 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block23 : slots 19 43 2 [(31,1,false),(41,1,false)] 945039879 1710030080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block24 : slots 19 43 2 [(31,1,false),(41,1,false)] 17955757701 32490807712 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block25 : slots 19 43 2 [(31,1,false),(41,1,false)] 341159396319 617325582720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block26 : slots 19 43 2 [(31,1,false),(41,1,false)] 6482028530061 11729186307872 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block27 : slots 19 43 2 [(31,1,false),(41,1,false)] 123158542071159 222854540085760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 19 43 2 [(19,1,false),(31,1,false),(41,1,false)] 137781 236192 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block15 ?_
  refine next_exp block23 ?_
  refine next_exp block24 ?_
  refine next_exp block25 ?_
  refine next_exp block26 ?_
  refine next_exp block27 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row32 : screen (nextPrime 19 1 23290913583 45235491840) 43 4 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row33 : screen (nextPrime 19 1 23290913583 45235491840) 47 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row34 : screen (nextPrime 19 1 23290913583 45235491840) 53 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row35 : screen (nextPrime 19 1 23290913583 45235491840) 59 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row36 : screen (nextPrime 19 1 23290913583 45235491840) 67 6 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row37 : screen (nextPrime 19 1 23290913583 45235491840) 73 66 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block31 : slots 19 43 2 [] 23290913583 45235491840 = true := by
  rw [slots]
  exact many_cert (L:=138) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=16) (n:=80) (window_cat (m:=4) (n:=12) row32 (window_cat (m:=6) (n:=6) row33 row34)) (window_cat (m:=8) (n:=72) row35 (window_cat (m:=6) (n:=66) row36 row37)))

set_option maxHeartbeats 6400000 in
lemma row39 : screen (nextPrime 19 1 954927456903 1855732200960) 43 30 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row40 : screen (nextPrime 19 1 954927456903 1855732200960) 73 69 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block38 : slots 19 43 2 [] 954927456903 1855732200960 = true := by
  rw [slots]
  exact many_cert (L:=141) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30) (n:=69) row39 row40)

set_option maxHeartbeats 6400000 in
lemma block41 : slots 19 43 2 [] 39152025733023 76086097274880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block30 : slots 19 43 2 [(41,1,false)] 568071063 1077035520 = true := by
  rw [slots]
  refine next_exp block31 ?_
  refine next_exp block38 ?_
  refine next_exp block41 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row44 : screen (nextPrime 19 1 722018321073 1403713856160) 43 28 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row45 : screen (nextPrime 19 1 722018321073 1403713856160) 71 73 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block43 : slots 19 43 2 [] 722018321073 1403713856160 = true := by
  rw [slots]
  exact many_cert (L:=143) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=28) (n:=73) row44 row45)

set_option maxHeartbeats 6400000 in
lemma block46 : slots 19 43 2 [] 29602751163993 57585689861040 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block42 : slots 19 43 2 [(41,1,false)] 17610202953 33421758480 = true := by
  rw [slots]
  refine next_exp block43 ?_
  refine next_exp block46 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block47 : slots 19 43 2 [(41,1,false)] 545916291543 1036108170240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block48 : slots 19 43 2 [(41,1,false)] 16923405037833 32119386934800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block29 : slots 19 43 2 [(31,1,false),(41,1,false)] 18324873 33657360 = true := by
  rw [slots]
  refine next_exp block30 ?_
  refine next_exp block42 ?_
  refine next_exp block47 ?_
  refine next_exp block48 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row52 : screen (nextPrime 19 1 442527358077 861736119552) 43 24 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row53 : screen (nextPrime 19 1 442527358077 861736119552) 67 36 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row54 : screen (nextPrime 19 1 442527358077 861736119552) 103 49 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block51 : slots 19 43 2 [] 442527358077 861736119552 = true := by
  rw [slots]
  exact many_cert (L:=151) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=24) (n:=85) row52 (window_cat (m:=36) (n:=49) row53 row54))

set_option maxHeartbeats 6400000 in
lemma block55 : slots 19 43 2 [] 18143621681157 35351698428288 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block50 : slots 19 43 2 [(41,1,false)] 10793350197 20517526656 = true := by
  rw [slots]
  refine next_exp block51 ?_
  refine next_exp block55 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block56 : slots 19 43 2 [(41,1,false)] 334593856107 636684499044 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block57 : slots 19 43 2 [(41,1,false)] 10372409539317 19737860643072 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block49 : slots 19 43 2 [(31,1,false),(41,1,false)] 348172587 641172708 = true := by
  rw [slots]
  refine next_exp block50 ?_
  refine next_exp block56 ?_
  refine next_exp block57 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block58 : slots 19 43 2 [(31,1,false),(41,1,false)] 6615279153 12183964320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block59 : slots 19 43 2 [(31,1,false),(41,1,false)] 125690303907 231497004948 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block60 : slots 19 43 2 [(31,1,false),(41,1,false)] 2388115774233 4398444776880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block61 : slots 19 43 2 [(31,1,false),(41,1,false)] 45374199710427 83570452443588 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block28 : slots 19 43 2 [(19,1,false),(31,1,false),(41,1,false)] 964467 1682868 = true := by
  rw [slots]
  refine next_exp block29 ?_
  refine next_exp block49 ?_
  refine next_exp block58 ?_
  refine next_exp block59 ?_
  refine next_exp block60 ?_
  refine next_exp block61 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row66 : screen (nextPrime 19 1 163036395081 317442048000) 43 10 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row67 : screen (nextPrime 19 1 163036395081 317442048000) 53 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row68 : screen (nextPrime 19 1 163036395081 317442048000) 61 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row69 : screen (nextPrime 19 1 163036395081 317442048000) 73 79 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block65 : slots 19 43 2 [] 163036395081 317442048000 = true := by
  rw [slots]
  exact many_cert (L:=151) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=18) (n:=91) (window_cat (m:=10) (n:=8) row66 row67) (window_cat (m:=12) (n:=79) row68 row69))

set_option maxHeartbeats 6400000 in
lemma block70 : slots 19 43 2 [] 6684492198321 13022682112000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block71 : slots 19 43 2 [] 274064180131161 533937524736000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block64 : slots 19 43 2 [(41,1,false)] 3976497441 7558144000 = true := by
  rw [slots]
  refine next_exp block65 ?_
  refine next_exp block70 ?_
  refine next_exp block71 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block72 : slots 19 43 2 [(41,1,false)] 123271420671 234538656000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block73 : slots 19 43 2 [(41,1,false)] 3821414040801 7270934528000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block74 : slots 19 43 2 [(41,1,false)] 118463835264831 225399206560000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block63 : slots 19 43 2 [(31,1,false),(41,1,false)] 128274111 236192000 = true := by
  rw [slots]
  refine next_exp block64 ?_
  refine next_exp block72 ?_
  refine next_exp block73 ?_
  refine next_exp block74 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block75 : slots 19 43 2 [(31,1,false),(41,1,false)] 2437208109 4499457600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block76 : slots 19 43 2 [(31,1,false),(41,1,false)] 46306954071 85501504000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block77 : slots 19 43 2 [(31,1,false),(41,1,false)] 879832127349 1624540385600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block78 : slots 19 43 2 [(31,1,false),(41,1,false)] 16716810419631 30866279136000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block62 : slots 19 43 2 [(19,1,false),(31,1,false),(41,1,false)] 6751269 11809600 = true := by
  rw [slots]
  refine next_exp block63 ?_
  refine next_exp block75 ?_
  refine next_exp block76 ?_
  refine next_exp block77 ?_
  refine next_exp block78 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row83 : screen (nextPrime 19 1 1141254765567 2222887941120) 43 54 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row84 : screen (nextPrime 19 1 1141254765567 2222887941120) 97 57 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block82 : slots 19 43 2 [] 1141254765567 2222887941120 = true := by
  rw [slots]
  exact many_cert (L:=153) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=54) (n:=57) row83 row84)

set_option maxHeartbeats 6400000 in
lemma block85 : slots 19 43 2 [] 46791445388247 91191331489280 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block81 : slots 19 43 2 [(41,1,false)] 27835482087 52925903360 = true := by
  rw [slots]
  refine next_exp block82 ?_
  refine next_exp block85 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block86 : slots 19 43 2 [(41,1,false)] 862899944697 1642356938640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block87 : slots 19 43 2 [(41,1,false)] 26749898285607 50914719032320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block80 : slots 19 43 2 [(31,1,false),(41,1,false)] 897918777 1653934480 = true := by
  rw [slots]
  refine next_exp block81 ?_
  refine next_exp block86 ?_
  refine next_exp block87 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block88 : slots 19 43 2 [(31,1,false),(41,1,false)] 17060456763 31507451844 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block89 : slots 19 43 2 [(31,1,false),(41,1,false)] 324148678497 598724281760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block90 : slots 19 43 2 [(31,1,false),(41,1,false)] 6158824891443 11375844050164 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block91 : slots 19 43 2 [(31,1,false),(41,1,false)] 117017672937417 216141119649840 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block79 : slots 19 43 2 [(19,1,false),(31,1,false),(41,1,false)] 47258883 82696724 = true := by
  rw [slots]
  refine next_exp block80 ?_
  refine next_exp block88 ?_
  refine next_exp block89 ?_
  refine next_exp block90 ?_
  refine next_exp block91 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block92 : slots 19 43 2 [(19,1,false),(31,1,false),(41,1,false)] 330812181 578906592 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block93 : slots 19 43 2 [(19,1,false),(31,1,false),(41,1,false)] 2315685267 4052375668 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block94 : slots 19 43 2 [(19,1,false),(31,1,false),(41,1,false)] 16209796869 28366659200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block95 : slots 19 43 2 [(19,1,false),(31,1,false),(41,1,false)] 113468578083 198566643924 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block96 : slots 19 43 2 [(19,1,false),(31,1,false),(41,1,false)] 794280046581 1389966536992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block97 : slots 19 43 2 [(19,1,false),(31,1,false),(41,1,false)] 5559960326067 9729765788468 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block98 : slots 19 43 2 [(19,1,false),(31,1,false),(41,1,false)] 38919722282469 68108360548800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block99 : slots 19 43 2 [(19,1,false),(31,1,false),(41,1,false)] 272438055977283 476758523871124 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 19 43 2 [(7,1,false),(19,1,false),(31,1,false),(41,1,false)] 19683 29524 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block28 ?_
  refine next_exp block62 ?_
  refine next_exp block79 ?_
  refine next_exp block92 ?_
  refine next_exp block93 ?_
  refine next_exp block94 ?_
  refine next_exp block95 ?_
  refine next_exp block96 ?_
  refine next_exp block97 ?_
  refine next_exp block98 ?_
  refine next_exp block99 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all583 : slots 19 43 2 [(3,9,true),(7,1,false),(19,1,false),(31,1,false),(41,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,9,true),(7,1,false),(19,1,false),(31,1,false),(41,1,false)] 43 4 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, ⟨_, t4, _, ⟨_, rfl, le4, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 43 ys := hy
  let X := 1 * (3:ℕ)^9 * (7:ℕ)^t1 * (19:ℕ)^t2 * (31:ℕ)^t3 * (41:ℕ)^t4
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
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=9) (e:=9) (by decide) all583 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=31) (r:=1) (by decide) tab3 le3 (by simp) b4
  have tab5 := pick_slot (p:=41) (r:=1) (by decide) tab4 le4 (by simp) b5
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 9
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 9 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 9 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 31 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 9 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have hp4 : Nat.Prime 41 := by norm_num
  have su5 := sigma_mul hp4 (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 9 hp4 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp4 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp4 (by decide) (by decide))).mul_left (cp (p:=31) t3 hp4 (by decide) (by decide))) su4 t4
  have cop (x : ℕ) (hx : x.Prime) (kx : 43 ≤ x) : Nat.Coprime X x := by
    exact ((((((Nat.coprime_one_left _).mul_left (cp (p:=3) 9 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=31) t3 hx (by decide) (by omega))).mul_left (cp (p:=41) t4 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 3327273369) res7 (by decide : 0 < (3327273369:ℕ)) (by decide +kernel) (t1-1)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 31) dm2 res31 po2 (by decide +kernel) (t3-1)
  obtain ⟨den4,dm4,po4⟩ := lift_dense den3 (by decide : 1 < 41) dm3 res41 po3 (by decide +kernel) (t4-1)
  have full : Dense 19 X := by
    unfold X
    rw [factor 7 1 t1 le1,factor 19 1 t2 le2,factor 31 1 t3 le3,factor 41 1 t4 le4]
    convert den4 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=2) (by decide : 20 ≤ 43) (by decide : 0 < 19) (by unfold X; positivity)
    tail sep hl su5 full tab5 hn hw hd

end Part1

namespace Part2

def small : List ℕ := [1, 3, 7, 9, 19, 21, 27, 31, 57]
def middle : List ℕ := [63, 81, 93, 133, 171, 189, 217, 243, 279, 399, 513, 567, 589, 651, 729, 837, 1197, 1539, 1701, 1767, 1953, 2187, 2511, 3591, 4123, 4617, 5103, 5301, 5859, 6561, 7533, 10773, 12369, 13851, 15309, 15903, 17577, 19683, 22599, 32319, 37107, 41553, 45927, 47709, 52731, 67797, 96957, 111321, 124659, 137781, 143127, 158193, 203391, 290871, 333963, 373977, 429381, 474579, 610173, 872613, 1001889, 1288143, 1423737, 2617839, 3005667, 3864429, 4271211, 9017001, 11593287, 27051003]

set_option maxHeartbeats 1600000 in
lemma start : Dense 46 81153009 :=
  checked small middle 46 (81153009/2) 84 81153009 (by decide +kernel) (by decide +kernel)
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


lemma res7 : Rep 81153009 7 13 :=
  rep_checked 81153009 7 13 [1, 3, 9] (fun i => ([0, 1, 9, 3, 4, 12, 13] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res19 : Rep 81153009 19 37 :=
  rep_checked 81153009 19 37 [1, 3, 7, 9, 21] (fun i => ([0, 1, 21, 3, 4, 24, 25, 7, 8, 9, 10, 11, 12, 13, 33, 34, 16, 17, 37] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res31 : Rep 81153009 31 76 :=
  rep_checked 81153009 31 76 [1, 3, 7, 9, 19, 21, 27] (fun i => ([0, 1, 33, 3, 4, 36, 37, 7, 8, 9, 10, 11, 12, 13, 76, 46, 16, 17, 49, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 6400000 in
lemma block4 : slots 46 45 3 [] 81153009 151162880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block5 : slots 46 45 3 [] 2515743279 4690773120 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block6 : slots 46 45 3 [] 77988041649 145418690560 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block7 : slots 46 45 3 [] 2417629291119 4507984131200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 46 45 3 [(31,1,false)] 2617839 4723840 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block5 ?_
  refine next_exp block6 ?_
  refine next_exp block7 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block8 : slots 46 45 3 [(31,1,false)] 49738941 89989152 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block9 : slots 46 45 3 [(31,1,false)] 945039879 1710030080 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block10 : slots 46 45 3 [(31,1,false)] 17955757701 32490807712 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block11 : slots 46 45 3 [(31,1,false)] 341159396319 617325582720 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 46 45 3 [(19,1,false),(31,1,false)] 137781 236192 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block8 ?_
  refine next_exp block9 ?_
  refine next_exp block10 ?_
  refine next_exp block11 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row15 : screen (nextPrime 46 2 568071063 1077035520) 45 2 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row16 : screen (nextPrime 46 1 26699339961 51697704960) 49 12 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row17 : screen (nextPrime 46 1 26699339961 51697704960) 61 18 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row18 : screen (nextPrime 46 1 26699339961 51697704960) 79 47 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row19 : scan 46 2 49 26699339961 51697704960 = true := by
  exact many_cert (L:=125) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=12) (n:=65) row16 (window_cat (m:=18) (n:=47) row17 row18))

set_option maxHeartbeats 6400000 in
lemma row20 : scan 46 2 49 1254868978167 2430869168640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row21 : scan 46 2 49 58978841973849 114251927961600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row22 : nextPrime 46 2 568071063 1077035520 47 = true := by
  unfold nextPrime
  refine next_exp row19 ?_
  refine next_exp row20 ?_
  refine next_exp row21 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row23 : screen (nextPrime 46 2 568071063 1077035520) 47 1 = true := by
  exact window_one row22

set_option maxHeartbeats 6400000 in
lemma row24 : screen (nextPrime 46 2 568071063 1077035520) 48 5 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row25 : screen (nextPrime 46 1 30107766339 58159918080) 55 18 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row26 : screen (nextPrime 46 1 30107766339 58159918080) 73 45 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row27 : scan 46 2 55 30107766339 58159918080 = true := by
  exact many_cert (L:=117) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=18) (n:=45) row25 row26)

set_option maxHeartbeats 6400000 in
lemma row28 : scan 46 2 55 1595711615967 3083552693760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row29 : scan 46 2 55 84572715646251 163429369804800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row30 : nextPrime 46 2 568071063 1077035520 53 = true := by
  unfold nextPrime
  refine next_exp row27 ?_
  refine next_exp row28 ?_
  refine next_exp row29 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row31 : screen (nextPrime 46 2 568071063 1077035520) 53 1 = true := by
  exact window_one row30

set_option maxHeartbeats 6400000 in
lemma row32 : screen (nextPrime 46 2 568071063 1077035520) 54 7 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row33 : screen (nextPrime 46 2 568071063 1077035520) 61 10 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row34 : screen (nextPrime 46 2 568071063 1077035520) 71 26 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block14 : slots 46 45 3 [] 568071063 1077035520 = true := by
  rw [slots]
  exact many_cert (L:=96) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=8) (n:=44) (window_cat (m:=2) (n:=6) row15 (window_cat (m:=1) (n:=5) row23 row24)) (window_cat (m:=8) (n:=36) (window_cat (m:=1) (n:=7) row31 row32) (window_cat (m:=10) (n:=26) row33 row34)))

set_option maxHeartbeats 6400000 in
lemma row36 : screen (nextPrime 46 2 17610202953 33421758480) 45 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row37 : screen (nextPrime 46 2 17610202953 33421758480) 53 18 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row38 : screen (nextPrime 46 2 17610202953 33421758480) 71 27 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block35 : slots 46 45 3 [] 17610202953 33421758480 = true := by
  rw [slots]
  exact many_cert (L:=97) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=8) (n:=45) row36 (window_cat (m:=18) (n:=27) row37 row38))

set_option maxHeartbeats 6400000 in
lemma block39 : slots 46 45 3 [] 545916291543 1036108170240 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block13 : slots 46 45 3 [(31,1,false)] 18324873 33657360 = true := by
  rw [slots]
  refine next_exp block14 ?_
  refine next_exp block35 ?_
  refine next_exp block39 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row42 : screen (nextPrime 46 2 10793350197 20517526656) 45 2 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row43 : screen (nextPrime 46 1 507287459259 984841279488) 49 30 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row44 : screen (nextPrime 46 1 507287459259 984841279488) 79 58 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row45 : scan 46 2 49 507287459259 984841279488 = true := by
  exact many_cert (L:=136) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30) (n:=58) row43 row44)

set_option maxHeartbeats 6400000 in
lemma row46 : scan 46 2 49 23842510585173 46308057662592 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row47 : nextPrime 46 2 10793350197 20517526656 47 = true := by
  unfold nextPrime
  refine next_exp row45 ?_
  refine next_exp row46 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row48 : screen (nextPrime 46 2 10793350197 20517526656) 47 1 = true := by
  exact window_one row47

set_option maxHeartbeats 6400000 in
lemma row49 : screen (nextPrime 46 2 10793350197 20517526656) 48 11 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row50 : screen (nextPrime 46 2 10793350197 20517526656) 59 42 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block41 : slots 46 45 3 [] 10793350197 20517526656 = true := by
  rw [slots]
  exact many_cert (L:=100) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=3) (n:=53) (window_cat (m:=2) (n:=1) row42 row48) (window_cat (m:=11) (n:=42) row49 row50))

set_option maxHeartbeats 6400000 in
lemma block51 : slots 46 45 3 [] 334593856107 636684499044 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block40 : slots 46 45 3 [(31,1,false)] 348172587 641172708 = true := by
  rw [slots]
  refine next_exp block41 ?_
  refine next_exp block51 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block52 : slots 46 45 3 [(31,1,false)] 6615279153 12183964320 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block53 : slots 46 45 3 [(31,1,false)] 125690303907 231497004948 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block54 : slots 46 45 3 [(31,1,false)] 2388115774233 4398444776880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block12 : slots 46 45 3 [(19,1,false),(31,1,false)] 964467 1682868 = true := by
  rw [slots]
  refine next_exp block13 ?_
  refine next_exp block40 ?_
  refine next_exp block52 ?_
  refine next_exp block53 ?_
  refine next_exp block54 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row58 : screen (nextPrime 46 2 3976497441 7558144000) 45 2 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row59 : screen (nextPrime 46 1 186895379727 362790912000) 49 22 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row60 : screen (nextPrime 46 1 186895379727 362790912000) 71 65 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row61 : scan 46 2 49 186895379727 362790912000 = true := by
  exact many_cert (L:=135) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=22) (n:=65) row59 row60)

set_option maxHeartbeats 6400000 in
lemma row62 : scan 46 2 49 8784082847169 17058731008000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row63 : nextPrime 46 2 3976497441 7558144000 47 = true := by
  unfold nextPrime
  refine next_exp row61 ?_
  refine next_exp row62 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row64 : screen (nextPrime 46 2 3976497441 7558144000) 47 1 = true := by
  exact window_one row63

set_option maxHeartbeats 6400000 in
lemma row65 : screen (nextPrime 46 2 3976497441 7558144000) 48 11 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row66 : screen (nextPrime 46 2 3976497441 7558144000) 59 14 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row67 : screen (nextPrime 46 2 3976497441 7558144000) 73 28 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block57 : slots 46 45 3 [] 3976497441 7558144000 = true := by
  rw [slots]
  exact many_cert (L:=100) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=3) (n:=53) (window_cat (m:=2) (n:=1) row58 row64) (window_cat (m:=11) (n:=42) row65 (window_cat (m:=14) (n:=28) row66 row67)))

set_option maxHeartbeats 6400000 in
lemma block68 : slots 46 45 3 [] 123271420671 234538656000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block69 : slots 46 45 3 [] 3821414040801 7270934528000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block56 : slots 46 45 3 [(31,1,false)] 128274111 236192000 = true := by
  rw [slots]
  refine next_exp block57 ?_
  refine next_exp block68 ?_
  refine next_exp block69 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row72 : screen (nextPrime 46 2 75553451379 143982643200) 45 16 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row73 : screen (nextPrime 46 2 75553451379 143982643200) 61 46 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block71 : slots 46 45 3 [] 75553451379 143982643200 = true := by
  rw [slots]
  exact many_cert (L:=106) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=16) (n:=46) row72 row73)

set_option maxHeartbeats 6400000 in
lemma block74 : slots 46 45 3 [] 2342156992749 4467961396800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block70 : slots 46 45 3 [(31,1,false)] 2437208109 4499457600 = true := by
  rw [slots]
  refine next_exp block71 ?_
  refine next_exp block74 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block75 : slots 46 45 3 [(31,1,false)] 46306954071 85501504000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block76 : slots 46 45 3 [(31,1,false)] 879832127349 1624540385600 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block55 : slots 46 45 3 [(19,1,false),(31,1,false)] 6751269 11809600 = true := by
  rw [slots]
  refine next_exp block56 ?_
  refine next_exp block70 ?_
  refine next_exp block75 ?_
  refine next_exp block76 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row80 : screen (nextPrime 46 2 27835482087 52925903360) 45 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row81 : screen (nextPrime 46 2 27835482087 52925903360) 53 8 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma row82 : screen (nextPrime 46 2 27835482087 52925903360) 61 41 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block79 : slots 46 45 3 [] 27835482087 52925903360 = true := by
  rw [slots]
  exact many_cert (L:=101) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=8) (n:=49) row80 (window_cat (m:=8) (n:=41) row81 row82))

set_option maxHeartbeats 6400000 in
lemma block83 : slots 46 45 3 [] 862899944697 1642356938640 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block78 : slots 46 45 3 [(31,1,false)] 897918777 1653934480 = true := by
  rw [slots]
  refine next_exp block79 ?_
  refine next_exp block83 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block84 : slots 46 45 3 [(31,1,false)] 17060456763 31507451844 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block85 : slots 46 45 3 [(31,1,false)] 324148678497 598724281760 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block77 : slots 46 45 3 [(19,1,false),(31,1,false)] 47258883 82696724 = true := by
  rw [slots]
  refine next_exp block78 ?_
  refine next_exp block84 ?_
  refine next_exp block85 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block86 : slots 46 45 3 [(19,1,false),(31,1,false)] 330812181 578906592 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block87 : slots 46 45 3 [(19,1,false),(31,1,false)] 2315685267 4052375668 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block88 : slots 46 45 3 [(19,1,false),(31,1,false)] 16209796869 28366659200 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block89 : slots 46 45 3 [(19,1,false),(31,1,false)] 113468578083 198566643924 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block90 : slots 46 45 3 [(19,1,false),(31,1,false)] 794280046581 1389966536992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 46 45 3 [(7,1,false),(19,1,false),(31,1,false)] 19683 29524 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block12 ?_
  refine next_exp block55 ?_
  refine next_exp block77 ?_
  refine next_exp block86 ?_
  refine next_exp block87 ?_
  refine next_exp block88 ?_
  refine next_exp block89 ?_
  refine next_exp block90 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all583 : slots 46 45 3 [(3,9,true),(7,1,false),(19,1,false),(31,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1



set_option maxHeartbeats 2400000 in
lemma result : Close [(3,9,true),(7,1,false),(19,1,false),(31,1,false)] 45 5 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [SlotOK,List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 45 ys := hy
  let X := 1 * (3:ℕ)^9 * (7:ℕ)^t1 * (19:ℕ)^t2 * (31:ℕ)^t3
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b4 : X*(45^5) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b4
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (31:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (19:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (7:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=9) (e:=9) (by decide) all583 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=7) (r:=1) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=19) (r:=1) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=31) (r:=1) (by decide) tab3 le3 (by simp) b4
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 9
  have hp1 : Nat.Prime 7 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 9 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 19 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 9 hp2 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 31 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 9 hp3 (by decide) (by decide))).mul_left (cp (p:=7) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=19) t2 hp3 (by decide) (by decide))) su3 t3
  have cop (x : ℕ) (hx : x.Prime) (kx : 45 ≤ x) : Nat.Coprime X x := by
    exact (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 9 hx (by decide) (by omega))).mul_left (cp (p:=7) t1 hx (by decide) (by omega))).mul_left (cp (p:=19) t2 hx (by decide) (by omega))).mul_left (cp (p:=31) t3 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 7) (dvd_refl 81153009) res7 (by decide : 0 < (81153009:ℕ)) (by decide +kernel) (t1-1)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 19) dm1 res19 po1 (by decide +kernel) (t2-1)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 31) dm2 res31 po2 (by decide +kernel) (t3-1)
  have full : Dense 46 X := by
    unfold X
    rw [factor 7 1 t1 le1,factor 19 1 t2 le2,factor 31 1 t3 le3]
    convert den3 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=3) (by decide : 20 ≤ 45) (by decide : 0 < 46) (by unfold X; positivity)
    tail sep hl su4 full tab4 hn hw hd

end Part2

end FillExcess

open FillExcess

set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1.H1 := by
  change (Close [(3,9,true),(7,1,false),(19,1,false)] 33 6 ∧
    Close [(3,9,true),(7,1,false),(19,1,false),(31,1,false),(43,1,false)] 45 4) → Close [(3,9,true),(7,1,false),(19,1,false)] 31 6
  rintro ⟨h0,h1⟩
  exact (firstCut (p:=31) (r:=5) (D:=[(3,9,true),(7,1,false),(19,1,false)]) (by decide) (noPrime (K:=33) (L:=37) (by decide +kernel) (firstCut (p:=37) (r:=4) (D:=[(3,9,true),(7,1,false),(19,1,false),(31,1,false)]) (by decide) Part0.result (noPrime (K:=39) (L:=41) (by decide +kernel) (firstCut (p:=41) (r:=4) (D:=[(3,9,true),(7,1,false),(19,1,false),(31,1,false)]) (by decide) Part1.result (firstCut (p:=43) (r:=4) (D:=[(3,9,true),(7,1,false),(19,1,false),(31,1,false)]) (by decide) h1 Part2.result))))) h0)
