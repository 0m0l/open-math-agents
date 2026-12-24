import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1_H3_R1_H2_R1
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

structure Tile (P : Prop) : Type where
  h : P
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


-- Work with whole periods of a wheel. For the first period we
-- only need the last few entries, and in the final one only the first.
def residueList : List ℕ := [1, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 121, 127, 131, 137, 139, 143, 149, 151, 157, 163, 167, 169, 173, 179, 181, 187, 191, 193, 197, 199, 209]
def wheelPass (p : ℕ) : Bool :=
  if p ≤ 97 then Nat.gcd p 9699690 == 1 else Nat.gcd p 2305567963945518424753102147331756070 == 1

def screen (F : ℕ → Bool) (K n : ℕ) : Bool :=
  if n = 0 then true else
  (List.range ((K+n+209)/210-K/210)).all fun i => residueList.all fun j =>
    let x := (K/210+i)*210+j
    if K ≤ x ∧ x < K+n ∧ wheelPass x = true then F x else true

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

lemma large_pass (hp : p.Prime) (hp' : 20 ≤ p) : wheelPass p = true := by
  unfold wheelPass
  split
  · rw [wheel hp hp',beq_self_eq_true]
  rename_i hn
  have hh (x : ℕ) (hx : 0 < x) (hl : x ≤ 97) : Nat.Coprime p x :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hx (by omega))
  have g : Nat.Coprime p 2305567963945518424753102147331756070 := by
    rw [show 2305567963945518424753102147331756070 = 2*3*5*7*11*13*17*19*23*29*31*37*41*43*47*53*59*61*67*71*73*79*83*89*97 by decide]
    simp only [Nat.coprime_mul_iff_right]
    repeat' (first | apply And.intro | exact hh _ (by decide) (by decide))
  rw [g.gcd_eq_one,beq_self_eq_true]

lemma residue (g : wheelPass p = true) : p%210 ∈ residueList := by
  have h : p.Coprime 210 := by
    unfold wheelPass at g
    split at g
    · exact Nat.Coprime.of_dvd_right (by decide : 210 ∣ 9699690) (beq_iff_eq.mp g)
    · exact Nat.Coprime.of_dvd_right (by decide : 210 ∣ 2305567963945518424753102147331756070) (beq_iff_eq.mp g)
  have hx : Nat.gcd (p%210) 210 = 1 := by
    rw [←Nat.gcd_rec]
    exact h.symm
  have finite : ∀ x : Fin 210, Nat.gcd x.val 210 = 1 → x.val ∈ residueList := by
    decide +kernel
  exact finite ⟨_,Nat.mod_lt _ (by decide : 0 < 210)⟩ hx

lemma in_window {F : ℕ → Bool} (ht : screen F K L = true) (lo : K ≤ p)
    (hi : p < K+L) (g : wheelPass p = true) : F p = true := by
  unfold screen at ht
  rw [if_neg (by omega : L ≠ 0)] at ht
  have a : p/210-K/210 < (K+L+209)/210-K/210 := by omega
  have b := List.all_eq_true.mp ht _ (List.mem_range.mpr a)
  have t := List.all_eq_true.mp b _ (residue g)
  have eq : (K/210+(p/210-K/210))*210 + p%210 = p := by omega
  simpa only [eq,lo,hi,g,and_self,if_true] using t

lemma window {F : ℕ → Bool} (h : ∀ p, K ≤ p → p < K+L →
    wheelPass p = true → F p = true) : screen F K L = true := by
  unfold screen
  split
  · rfl
  refine List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun j _ => ?_
  dsimp only
  split
  · rename_i h1
    exact h _ h1.1 h1.2.1 h1.2.2
  · rfl

lemma screened {F : ℕ → Bool} (ht : screen F K L = true) (hk : K ≤ p)
    (hl : p < K+L) (hp : p.Prime) (hp' : 20 ≤ p) : F p = true :=
  in_window ht hk hl (large_pass hp hp')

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
def middle : List ℕ := [45, 55, 75, 99, 121, 125, 157, 165, 225, 275, 363, 375, 471, 495, 605, 785, 825, 1089, 1125, 1375, 1413, 1727, 1815, 2355, 2475, 3025, 3925, 4125, 5181, 5445, 7065, 8635, 9075, 11775, 12375, 15125, 15543, 18997, 19625, 25905, 27225, 35325, 43175, 45375, 56991, 58875, 77715, 94985, 129525, 136125, 170973, 176625, 215875, 284955, 388575, 474925, 647625, 854865, 1424775, 1942875, 2374625, 4274325, 7123875]

set_option maxHeartbeats 1600000 in
lemma start : Dense 23 21371625 :=
  checked small middle 23 (21371625/2) 57 21371625 (by decide +kernel) (by decide +kernel)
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


lemma res5 : Rep 21371625 5 12 :=
  rep_checked 21371625 5 12 [1, 3, 9] (fun i => ([0, 1, 12, 3, 4] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res11 : Rep 21371625 11 18 :=
  rep_checked 21371625 11 18 [1, 3, 5, 9] (fun i => ([0, 1, 13, 3, 4, 5, 6, 18, 8, 9, 10] : List ℕ).getD i 0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma res157 : Rep 21371625 157 179 :=
  rep_checked 21371625 157 179 [1, 3, 5, 9, 11, 15, 25, 33, 45, 55] (fun i => ([0, 1, 159, 3, 4, 5, 6, 164, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 179, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156] : List ℕ).getD i 0)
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
def tile_row5 : Tile (screen (nextPrime 23 0 21371625 42616392) 159 178 = true) := ⟨by decide +kernel⟩
lemma row5 : screen (nextPrime 23 0 21371625 42616392) 159 178 = true := tile_row5.h

set_option maxHeartbeats 6400000 in
def tile_row6 : Tile (screen (checkP 23 7202237625 14404340496) 339 30600 = true) := ⟨by decide +kernel⟩
lemma row6 : screen (checkP 23 7202237625 14404340496) 339 30600 = true := tile_row6.h

set_option maxHeartbeats 6400000 in
def tile_row7 : Tile (screen (checkP 23 7202237625 14404340496) 30939 30600 = true) := ⟨by decide +kernel⟩
lemma row7 : screen (checkP 23 7202237625 14404340496) 30939 30600 = true := tile_row7.h

set_option maxHeartbeats 6400000 in
def tile_row8 : Tile (screen (checkP 23 7202237625 14404340496) 61539 30600 = true) := ⟨by decide +kernel⟩
lemma row8 : screen (checkP 23 7202237625 14404340496) 61539 30600 = true := tile_row8.h

set_option maxHeartbeats 6400000 in
def tile_row9 : Tile (screen (checkP 23 7202237625 14404340496) 92139 30600 = true) := ⟨by decide +kernel⟩
lemma row9 : screen (checkP 23 7202237625 14404340496) 92139 30600 = true := tile_row9.h

set_option maxHeartbeats 6400000 in
def tile_row10 : Tile (screen (checkP 23 7202237625 14404340496) 122739 30600 = true) := ⟨by decide +kernel⟩
lemma row10 : screen (checkP 23 7202237625 14404340496) 122739 30600 = true := tile_row10.h

set_option maxHeartbeats 6400000 in
def tile_row11 : Tile (screen (checkP 23 7202237625 14404340496) 153339 30600 = true) := ⟨by decide +kernel⟩
lemma row11 : screen (checkP 23 7202237625 14404340496) 153339 30600 = true := tile_row11.h

set_option maxHeartbeats 6400000 in
def tile_row12 : Tile (screen (checkP 23 7202237625 14404340496) 183939 29850 = true) := ⟨by decide +kernel⟩
lemma row12 : screen (checkP 23 7202237625 14404340496) 183939 29850 = true := tile_row12.h

set_option maxHeartbeats 6400000 in
lemma row13 : scan 23 0 339 7202237625 14404340496 = true := by
  exact pair_cert (L:=213788) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=91800) (n:=121650) (window_cat (m:=30600) (n:=61200) row6 (window_cat (m:=30600) (n:=30600) row7 row8)) (window_cat (m:=61200) (n:=60450) (window_cat (m:=30600) (n:=30600) row9 row10) (window_cat (m:=30600) (n:=29850) row11 row12)))

set_option maxHeartbeats 6400000 in
def tile_row14 : Tile (scan 23 0 339 2427154079625 4854305363544 = true) := ⟨by decide +kernel⟩
lemma row14 : scan 23 0 339 2427154079625 4854305363544 = true := tile_row14.h

set_option maxHeartbeats 6400000 in
def tile_row15 : Tile (scan 23 0 339 817950924833625 1635900950130720 = true) := ⟨by decide +kernel⟩
lemma row15 : scan 23 0 339 817950924833625 1635900950130720 = true := tile_row15.h

set_option maxHeartbeats 6400000 in
lemma row16 : nextPrime 23 0 21371625 42616392 337 = true := by
  unfold nextPrime
  refine next_exp row13 ?_
  refine next_exp row14 ?_
  refine next_exp row15 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row17 : screen (nextPrime 23 0 21371625 42616392) 337 1 = true := by
  exact window_one row16

set_option maxHeartbeats 6400000 in
def tile_row18 : Tile (screen (nextPrime 23 0 21371625 42616392) 338 9 = true) := ⟨by decide +kernel⟩
lemma row18 : screen (nextPrime 23 0 21371625 42616392) 338 9 = true := tile_row18.h

set_option maxHeartbeats 6400000 in
def tile_row19 : Tile (scan 23 0 349 7415953875 14830504416 = true) := ⟨by decide +kernel⟩
lemma row19 : scan 23 0 349 7415953875 14830504416 = true := tile_row19.h

set_option maxHeartbeats 6400000 in
def tile_row20 : Tile (scan 23 0 349 2573335994625 5146227648744 = true) := ⟨by decide +kernel⟩
lemma row20 : scan 23 0 349 2573335994625 5146227648744 = true := tile_row20.h

set_option maxHeartbeats 6400000 in
def tile_row21 : Tile (scan 23 0 349 892947590134875 1785741036730560 = true) := ⟨by decide +kernel⟩
lemma row21 : scan 23 0 349 892947590134875 1785741036730560 = true := tile_row21.h

set_option maxHeartbeats 6400000 in
lemma row22 : nextPrime 23 0 21371625 42616392 347 = true := by
  unfold nextPrime
  refine next_exp row19 ?_
  refine next_exp row20 ?_
  refine next_exp row21 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row23 : screen (nextPrime 23 0 21371625 42616392) 347 1 = true := by
  exact window_one row22

set_option maxHeartbeats 6400000 in
def tile_row24 : Tile (screen (nextPrime 23 0 21371625 42616392) 348 1 = true) := ⟨by decide +kernel⟩
lemma row24 : screen (nextPrime 23 0 21371625 42616392) 348 1 = true := tile_row24.h

set_option maxHeartbeats 6400000 in
def tile_row25 : Tile (scan 23 0 351 7458697125 14915737200 = true) := ⟨by decide +kernel⟩
lemma row25 : scan 23 0 351 7458697125 14915737200 = true := tile_row25.h

set_option maxHeartbeats 6400000 in
def tile_row26 : Tile (scan 23 0 351 2603085296625 5205634899192 = true) := ⟨by decide +kernel⟩
lemma row26 : scan 23 0 351 2603085296625 5205634899192 = true := tile_row26.h

set_option maxHeartbeats 6400000 in
def tile_row27 : Tile (scan 23 0 351 908476768522125 1816766622434400 = true) := ⟨by decide +kernel⟩
lemma row27 : scan 23 0 351 908476768522125 1816766622434400 = true := tile_row27.h

set_option maxHeartbeats 6400000 in
lemma row28 : nextPrime 23 0 21371625 42616392 349 = true := by
  unfold nextPrime
  refine next_exp row25 ?_
  refine next_exp row26 ?_
  refine next_exp row27 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row29 : screen (nextPrime 23 0 21371625 42616392) 349 1 = true := by
  exact window_one row28

set_option maxHeartbeats 6400000 in
def tile_row30 : Tile (screen (nextPrime 23 0 21371625 42616392) 350 9 = true) := ⟨by decide +kernel⟩
lemma row30 : screen (nextPrime 23 0 21371625 42616392) 350 9 = true := tile_row30.h

set_option maxHeartbeats 6400000 in
def tile_row31 : Tile (screen (nextPrime 23 0 21371625 42616392) 359 8 = true) := ⟨by decide +kernel⟩
lemma row31 : screen (nextPrime 23 0 21371625 42616392) 359 8 = true := tile_row31.h

set_option maxHeartbeats 6400000 in
def tile_row32 : Tile (screen (nextPrime 23 0 21371625 42616392) 367 12 = true) := ⟨by decide +kernel⟩
lemma row32 : screen (nextPrime 23 0 21371625 42616392) 367 12 = true := tile_row32.h

set_option maxHeartbeats 6400000 in
def tile_row33 : Tile (screen (nextPrime 23 0 21371625 42616392) 379 10 = true) := ⟨by decide +kernel⟩
lemma row33 : screen (nextPrime 23 0 21371625 42616392) 379 10 = true := tile_row33.h

set_option maxHeartbeats 6400000 in
def tile_row34 : Tile (screen (nextPrime 23 0 21371625 42616392) 389 20 = true) := ⟨by decide +kernel⟩
lemma row34 : screen (nextPrime 23 0 21371625 42616392) 389 20 = true := tile_row34.h

set_option maxHeartbeats 6400000 in
def tile_row35 : Tile (screen (nextPrime 23 0 21371625 42616392) 409 24 = true) := ⟨by decide +kernel⟩
lemma row35 : screen (nextPrime 23 0 21371625 42616392) 409 24 = true := tile_row35.h

set_option maxHeartbeats 6400000 in
def tile_row36 : Tile (screen (nextPrime 23 0 21371625 42616392) 433 30 = true) := ⟨by decide +kernel⟩
lemma row36 : screen (nextPrime 23 0 21371625 42616392) 433 30 = true := tile_row36.h

set_option maxHeartbeats 6400000 in
def tile_row37 : Tile (screen (nextPrime 23 0 21371625 42616392) 463 58 = true) := ⟨by decide +kernel⟩
lemma row37 : screen (nextPrime 23 0 21371625 42616392) 463 58 = true := tile_row37.h

set_option maxHeartbeats 6400000 in
def tile_row38 : Tile (screen (nextPrime 23 0 21371625 42616392) 521 78 = true) := ⟨by decide +kernel⟩
lemma row38 : screen (nextPrime 23 0 21371625 42616392) 521 78 = true := tile_row38.h

set_option maxHeartbeats 6400000 in
def tile_row39 : Tile (screen (nextPrime 23 0 21371625 42616392) 599 110 = true) := ⟨by decide +kernel⟩
lemma row39 : screen (nextPrime 23 0 21371625 42616392) 599 110 = true := tile_row39.h

set_option maxHeartbeats 6400000 in
def tile_row40 : Tile (screen (nextPrime 23 0 21371625 42616392) 709 302 = true) := ⟨by decide +kernel⟩
lemma row40 : screen (nextPrime 23 0 21371625 42616392) 709 302 = true := tile_row40.h

set_option maxHeartbeats 6400000 in
lemma block4 : slots 23 159 1 [] 21371625 42616392 = true := by
  rw [slots]
  exact many_cert (L:=1010) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=208) (n:=644) (window_cat (m:=189) (n:=19) (window_cat (m:=179) (n:=10) (window_cat (m:=178) (n:=1) row5 row17) (window_cat (m:=9) (n:=1) row18 row23)) (window_cat (m:=2) (n:=17) (window_cat (m:=1) (n:=1) row24 row29) (window_cat (m:=9) (n:=8) row30 row31))) (window_cat (m:=66) (n:=578) (window_cat (m:=22) (n:=44) (window_cat (m:=12) (n:=10) row32 row33) (window_cat (m:=20) (n:=24) row34 row35)) (window_cat (m:=88) (n:=490) (window_cat (m:=30) (n:=58) row36 row37) (window_cat (m:=78) (n:=412) row38 (window_cat (m:=110) (n:=302) row39 row40)))))

set_option maxHeartbeats 6400000 in
def tile_row42 : Tile (screen (nextPrime 23 0 3355345125 6691043268) 159 190 = true) := ⟨by decide +kernel⟩
lemma row42 : screen (nextPrime 23 0 3355345125 6691043268) 159 190 = true := tile_row42.h

set_option maxHeartbeats 6400000 in
def tile_row43 : Tile (screen (nextPrime 23 0 3355345125 6691043268) 349 4 = true) := ⟨by decide +kernel⟩
lemma row43 : screen (nextPrime 23 0 3355345125 6691043268) 349 4 = true := tile_row43.h

set_option maxHeartbeats 6400000 in
def tile_row44 : Tile (screen (nextPrime 23 0 3355345125 6691043268) 353 14 = true) := ⟨by decide +kernel⟩
lemma row44 : screen (nextPrime 23 0 3355345125 6691043268) 353 14 = true := tile_row44.h

set_option maxHeartbeats 6400000 in
def tile_row45 : Tile (screen (nextPrime 23 0 3355345125 6691043268) 367 22 = true) := ⟨by decide +kernel⟩
lemma row45 : screen (nextPrime 23 0 3355345125 6691043268) 367 22 = true := tile_row45.h

set_option maxHeartbeats 6400000 in
def tile_row46 : Tile (screen (nextPrime 23 0 3355345125 6691043268) 389 44 = true) := ⟨by decide +kernel⟩
lemma row46 : screen (nextPrime 23 0 3355345125 6691043268) 389 44 = true := tile_row46.h

set_option maxHeartbeats 6400000 in
def tile_row47 : Tile (screen (nextPrime 23 0 3355345125 6691043268) 433 70 = true) := ⟨by decide +kernel⟩
lemma row47 : screen (nextPrime 23 0 3355345125 6691043268) 433 70 = true := tile_row47.h

set_option maxHeartbeats 6400000 in
def tile_row48 : Tile (screen (nextPrime 23 0 3355345125 6691043268) 503 144 = true) := ⟨by decide +kernel⟩
lemma row48 : screen (nextPrime 23 0 3355345125 6691043268) 503 144 = true := tile_row48.h

set_option maxHeartbeats 6400000 in
def tile_row49 : Tile (screen (nextPrime 23 0 3355345125 6691043268) 647 378 = true) := ⟨by decide +kernel⟩
lemma row49 : screen (nextPrime 23 0 3355345125 6691043268) 647 378 = true := tile_row49.h

set_option maxHeartbeats 6400000 in
lemma block41 : slots 23 159 1 [] 3355345125 6691043268 = true := by
  rw [slots]
  exact many_cert (L:=1024) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=230) (n:=636) (window_cat (m:=194) (n:=36) (window_cat (m:=190) (n:=4) row42 row43) (window_cat (m:=14) (n:=22) row44 row45)) (window_cat (m:=114) (n:=522) (window_cat (m:=44) (n:=70) row46 row47) (window_cat (m:=144) (n:=378) row48 row49)))

set_option maxHeartbeats 6400000 in
def tile_row51 : Tile (screen (nextPrime 23 0 526789184625 1050494062800) 159 304 = true) := ⟨by decide +kernel⟩
lemma row51 : screen (nextPrime 23 0 526789184625 1050494062800) 159 304 = true := tile_row51.h

set_option maxHeartbeats 6400000 in
def tile_row52 : Tile (screen (nextPrime 23 0 526789184625 1050494062800) 463 204 = true) := ⟨by decide +kernel⟩
lemma row52 : screen (nextPrime 23 0 526789184625 1050494062800) 463 204 = true := tile_row52.h

set_option maxHeartbeats 6400000 in
def tile_row53 : Tile (screen (nextPrime 23 0 526789184625 1050494062800) 667 358 = true) := ⟨by decide +kernel⟩
lemma row53 : screen (nextPrime 23 0 526789184625 1050494062800) 667 358 = true := tile_row53.h

set_option maxHeartbeats 6400000 in
lemma block50 : slots 23 159 1 [] 526789184625 1050494062800 = true := by
  rw [slots]
  exact many_cert (L:=1024) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=304) (n:=562) row51 (window_cat (m:=204) (n:=358) row52 row53))

set_option maxHeartbeats 6400000 in
lemma block54 : slots 23 159 1 [] 82705901986125 164927568129324 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block3 : slots 23 159 1 [(157,1,false)] 136125 269724 = true := by
  rw [slots]
  refine next_exp block4 ?_
  refine next_exp block41 ?_
  refine next_exp block50 ?_
  refine next_exp block54 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row57 : Tile (screen (nextPrime 23 0 235087875 469100736) 159 280 = true) := ⟨by decide +kernel⟩
lemma row57 : screen (nextPrime 23 0 235087875 469100736) 159 280 = true := tile_row57.h

set_option maxHeartbeats 6400000 in
def tile_row58 : Tile (screen (checkP 23 103203577125 206404323840) 441 30600 = true) := ⟨by decide +kernel⟩
lemma row58 : screen (checkP 23 103203577125 206404323840) 441 30600 = true := tile_row58.h

set_option maxHeartbeats 6400000 in
def tile_row59 : Tile (screen (checkP 23 103203577125 206404323840) 31041 30600 = true) := ⟨by decide +kernel⟩
lemma row59 : screen (checkP 23 103203577125 206404323840) 31041 30600 = true := tile_row59.h

set_option maxHeartbeats 6400000 in
def tile_row60 : Tile (screen (checkP 23 103203577125 206404323840) 61641 30600 = true) := ⟨by decide +kernel⟩
lemma row60 : screen (checkP 23 103203577125 206404323840) 61641 30600 = true := tile_row60.h

set_option maxHeartbeats 6400000 in
def tile_row61 : Tile (screen (checkP 23 103203577125 206404323840) 92241 6195 = true) := ⟨by decide +kernel⟩
lemma row61 : screen (checkP 23 103203577125 206404323840) 92241 6195 = true := tile_row61.h

set_option maxHeartbeats 6400000 in
lemma row62 : scan 23 0 441 103203577125 206404323840 = true := by
  exact pair_cert (L:=98435) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=61200) (n:=36795) (window_cat (m:=30600) (n:=30600) row58 row59) (window_cat (m:=30600) (n:=6195) row60 row61))

set_option maxHeartbeats 6400000 in
def tile_row63 : Tile (scan 23 0 441 45306370357875 90611967266496 = true) := ⟨by decide +kernel⟩
lemma row63 : scan 23 0 441 45306370357875 90611967266496 = true := tile_row63.h

set_option maxHeartbeats 6400000 in
lemma row64 : nextPrime 23 0 235087875 469100736 439 = true := by
  unfold nextPrime
  refine next_exp row62 ?_
  refine next_exp row63 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row65 : screen (nextPrime 23 0 235087875 469100736) 439 1 = true := by
  exact window_one row64

set_option maxHeartbeats 6400000 in
def tile_row66 : Tile (screen (nextPrime 23 0 235087875 469100736) 440 3 = true) := ⟨by decide +kernel⟩
lemma row66 : screen (nextPrime 23 0 235087875 469100736) 440 3 = true := tile_row66.h

set_option maxHeartbeats 6400000 in
def tile_row67 : Tile (screen (checkP 23 104143928625 208280726784) 445 30600 = true) := ⟨by decide +kernel⟩
lemma row67 : screen (checkP 23 104143928625 208280726784) 445 30600 = true := tile_row67.h

set_option maxHeartbeats 6400000 in
def tile_row68 : Tile (screen (checkP 23 104143928625 208280726784) 31045 27376 = true) := ⟨by decide +kernel⟩
lemma row68 : screen (checkP 23 104143928625 208280726784) 31045 27376 = true := tile_row68.h

set_option maxHeartbeats 6400000 in
lemma row69 : scan 23 0 445 104143928625 208280726784 = true := by
  exact pair_cert (L:=58420) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30600) (n:=27376) row67 row68)

set_option maxHeartbeats 6400000 in
def tile_row70 : Tile (scan 23 0 445 46135760380875 92268831066048 = true) := ⟨by decide +kernel⟩
lemma row70 : scan 23 0 445 46135760380875 92268831066048 = true := tile_row70.h

set_option maxHeartbeats 6400000 in
lemma row71 : nextPrime 23 0 235087875 469100736 443 = true := by
  unfold nextPrime
  refine next_exp row69 ?_
  refine next_exp row70 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row72 : screen (nextPrime 23 0 235087875 469100736) 443 1 = true := by
  exact window_one row71

set_option maxHeartbeats 6400000 in
def tile_row73 : Tile (screen (nextPrime 23 0 235087875 469100736) 444 13 = true) := ⟨by decide +kernel⟩
lemma row73 : screen (nextPrime 23 0 235087875 469100736) 444 13 = true := tile_row73.h

set_option maxHeartbeats 6400000 in
def tile_row74 : Tile (screen (nextPrime 23 0 235087875 469100736) 457 4 = true) := ⟨by decide +kernel⟩
lemma row74 : screen (nextPrime 23 0 235087875 469100736) 457 4 = true := tile_row74.h

set_option maxHeartbeats 6400000 in
def tile_row75 : Tile (screen (nextPrime 23 0 235087875 469100736) 461 2 = true) := ⟨by decide +kernel⟩
lemma row75 : screen (nextPrime 23 0 235087875 469100736) 461 2 = true := tile_row75.h

set_option maxHeartbeats 6400000 in
def tile_row76 : Tile (screen (nextPrime 23 0 235087875 469100736) 463 16 = true) := ⟨by decide +kernel⟩
lemma row76 : screen (nextPrime 23 0 235087875 469100736) 463 16 = true := tile_row76.h

set_option maxHeartbeats 6400000 in
def tile_row77 : Tile (screen (nextPrime 23 0 235087875 469100736) 479 20 = true) := ⟨by decide +kernel⟩
lemma row77 : screen (nextPrime 23 0 235087875 469100736) 479 20 = true := tile_row77.h

set_option maxHeartbeats 6400000 in
def tile_row78 : Tile (screen (nextPrime 23 0 235087875 469100736) 499 22 = true) := ⟨by decide +kernel⟩
lemma row78 : screen (nextPrime 23 0 235087875 469100736) 499 22 = true := tile_row78.h

set_option maxHeartbeats 6400000 in
def tile_row79 : Tile (screen (nextPrime 23 0 235087875 469100736) 521 26 = true) := ⟨by decide +kernel⟩
lemma row79 : screen (nextPrime 23 0 235087875 469100736) 521 26 = true := tile_row79.h

set_option maxHeartbeats 6400000 in
def tile_row80 : Tile (screen (nextPrime 23 0 235087875 469100736) 547 30 = true) := ⟨by decide +kernel⟩
lemma row80 : screen (nextPrime 23 0 235087875 469100736) 547 30 = true := tile_row80.h

set_option maxHeartbeats 6400000 in
def tile_row81 : Tile (screen (nextPrime 23 0 235087875 469100736) 577 36 = true) := ⟨by decide +kernel⟩
lemma row81 : screen (nextPrime 23 0 235087875 469100736) 577 36 = true := tile_row81.h

set_option maxHeartbeats 6400000 in
def tile_row82 : Tile (screen (nextPrime 23 0 235087875 469100736) 613 40 = true) := ⟨by decide +kernel⟩
lemma row82 : screen (nextPrime 23 0 235087875 469100736) 613 40 = true := tile_row82.h

set_option maxHeartbeats 6400000 in
def tile_row83 : Tile (screen (nextPrime 23 0 235087875 469100736) 653 48 = true) := ⟨by decide +kernel⟩
lemma row83 : screen (nextPrime 23 0 235087875 469100736) 653 48 = true := tile_row83.h

set_option maxHeartbeats 6400000 in
def tile_row84 : Tile (screen (nextPrime 23 0 235087875 469100736) 701 60 = true) := ⟨by decide +kernel⟩
lemma row84 : screen (nextPrime 23 0 235087875 469100736) 701 60 = true := tile_row84.h

set_option maxHeartbeats 6400000 in
def tile_row85 : Tile (screen (nextPrime 23 0 235087875 469100736) 761 90 = true) := ⟨by decide +kernel⟩
lemma row85 : screen (nextPrime 23 0 235087875 469100736) 761 90 = true := tile_row85.h

set_option maxHeartbeats 6400000 in
def tile_row86 : Tile (screen (nextPrime 23 0 235087875 469100736) 851 102 = true) := ⟨by decide +kernel⟩
lemma row86 : screen (nextPrime 23 0 235087875 469100736) 851 102 = true := tile_row86.h

set_option maxHeartbeats 6400000 in
def tile_row87 : Tile (screen (nextPrime 23 0 235087875 469100736) 953 164 = true) := ⟨by decide +kernel⟩
lemma row87 : screen (nextPrime 23 0 235087875 469100736) 953 164 = true := tile_row87.h

set_option maxHeartbeats 6400000 in
def tile_row88 : Tile (screen (nextPrime 23 0 235087875 469100736) 1117 196 = true) := ⟨by decide +kernel⟩
lemma row88 : screen (nextPrime 23 0 235087875 469100736) 1117 196 = true := tile_row88.h

set_option maxHeartbeats 6400000 in
lemma block56 : slots 23 159 1 [] 235087875 469100736 = true := by
  rw [slots]
  exact many_cert (L:=1312) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=362) (n:=792) (window_cat (m:=298) (n:=64) (window_cat (m:=281) (n:=17) (window_cat (m:=280) (n:=1) row57 row65) (window_cat (m:=3) (n:=14) row66 (window_cat (m:=1) (n:=13) row72 row73))) (window_cat (m:=6) (n:=58) (window_cat (m:=4) (n:=2) row74 row75) (window_cat (m:=16) (n:=42) row76 (window_cat (m:=20) (n:=22) row77 row78)))) (window_cat (m:=180) (n:=612) (window_cat (m:=56) (n:=124) (window_cat (m:=26) (n:=30) row79 row80) (window_cat (m:=36) (n:=88) row81 (window_cat (m:=40) (n:=48) row82 row83))) (window_cat (m:=150) (n:=462) (window_cat (m:=60) (n:=90) row84 row85) (window_cat (m:=102) (n:=360) row86 (window_cat (m:=164) (n:=196) row87 row88)))))

set_option maxHeartbeats 6400000 in
def tile_row90 : Tile (screen (nextPrime 23 0 36908796375 73651784544) 159 320 = true) := ⟨by decide +kernel⟩
lemma row90 : screen (nextPrime 23 0 36908796375 73651784544) 159 320 = true := tile_row90.h

set_option maxHeartbeats 6400000 in
def tile_row91 : Tile (screen (nextPrime 23 0 36908796375 73651784544) 479 30 = true) := ⟨by decide +kernel⟩
lemma row91 : screen (nextPrime 23 0 36908796375 73651784544) 479 30 = true := tile_row91.h

set_option maxHeartbeats 6400000 in
def tile_row92 : Tile (screen (nextPrime 23 0 36908796375 73651784544) 509 60 = true) := ⟨by decide +kernel⟩
lemma row92 : screen (nextPrime 23 0 36908796375 73651784544) 509 60 = true := tile_row92.h

set_option maxHeartbeats 6400000 in
def tile_row93 : Tile (screen (nextPrime 23 0 36908796375 73651784544) 569 74 = true) := ⟨by decide +kernel⟩
lemma row93 : screen (nextPrime 23 0 36908796375 73651784544) 569 74 = true := tile_row93.h

set_option maxHeartbeats 6400000 in
def tile_row94 : Tile (screen (nextPrime 23 0 36908796375 73651784544) 643 130 = true) := ⟨by decide +kernel⟩
lemma row94 : screen (nextPrime 23 0 36908796375 73651784544) 643 130 = true := tile_row94.h

set_option maxHeartbeats 6400000 in
def tile_row95 : Tile (screen (nextPrime 23 0 36908796375 73651784544) 773 266 = true) := ⟨by decide +kernel⟩
lemma row95 : screen (nextPrime 23 0 36908796375 73651784544) 773 266 = true := tile_row95.h

set_option maxHeartbeats 6400000 in
def tile_row96 : Tile (screen (nextPrime 23 0 36908796375 73651784544) 1039 297 = true) := ⟨by decide +kernel⟩
lemma row96 : screen (nextPrime 23 0 36908796375 73651784544) 1039 297 = true := tile_row96.h

set_option maxHeartbeats 6400000 in
lemma block89 : slots 23 159 1 [] 36908796375 73651784544 = true := by
  rw [slots]
  exact many_cert (L:=1335) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=410) (n:=767) (window_cat (m:=320) (n:=90) row90 (window_cat (m:=30) (n:=60) row91 row92)) (window_cat (m:=204) (n:=563) (window_cat (m:=74) (n:=130) row93 row94) (window_cat (m:=266) (n:=297) row95 row96)))

set_option maxHeartbeats 6400000 in
lemma block97 : slots 23 159 1 [] 5794681030875 11563333142400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block55 : slots 23 159 1 [(157,1,false)] 1497375 2968992 = true := by
  rw [slots]
  refine next_exp block56 ?_
  refine next_exp block89 ?_
  refine next_exp block97 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row100 : Tile (screen (nextPrime 23 0 2585966625 5160428520) 159 298 = true) := ⟨by decide +kernel⟩
lemma row100 : screen (nextPrime 23 0 2585966625 5160428520) 159 298 = true := tile_row100.h

set_option maxHeartbeats 6400000 in
def tile_row101 : Tile (screen (nextPrime 23 0 2585966625 5160428520) 457 4 = true) := ⟨by decide +kernel⟩
lemma row101 : screen (nextPrime 23 0 2585966625 5160428520) 457 4 = true := tile_row101.h

set_option maxHeartbeats 6400000 in
def tile_row102 : Tile (screen (nextPrime 23 0 2585966625 5160428520) 461 2 = true) := ⟨by decide +kernel⟩
lemma row102 : screen (nextPrime 23 0 2585966625 5160428520) 461 2 = true := tile_row102.h

set_option maxHeartbeats 6400000 in
def tile_row103 : Tile (screen (nextPrime 23 0 2585966625 5160428520) 463 4 = true) := ⟨by decide +kernel⟩
lemma row103 : screen (nextPrime 23 0 2585966625 5160428520) 463 4 = true := tile_row103.h

set_option maxHeartbeats 6400000 in
def tile_row104 : Tile (screen (nextPrime 23 0 2585966625 5160428520) 467 20 = true) := ⟨by decide +kernel⟩
lemma row104 : screen (nextPrime 23 0 2585966625 5160428520) 467 20 = true := tile_row104.h

set_option maxHeartbeats 6400000 in
def tile_row105 : Tile (screen (nextPrime 23 0 2585966625 5160428520) 487 16 = true) := ⟨by decide +kernel⟩
lemma row105 : screen (nextPrime 23 0 2585966625 5160428520) 487 16 = true := tile_row105.h

set_option maxHeartbeats 6400000 in
def tile_row106 : Tile (screen (nextPrime 23 0 2585966625 5160428520) 503 38 = true) := ⟨by decide +kernel⟩
lemma row106 : screen (nextPrime 23 0 2585966625 5160428520) 503 38 = true := tile_row106.h

set_option maxHeartbeats 6400000 in
def tile_row107 : Tile (screen (nextPrime 23 0 2585966625 5160428520) 541 52 = true) := ⟨by decide +kernel⟩
lemma row107 : screen (nextPrime 23 0 2585966625 5160428520) 541 52 = true := tile_row107.h

set_option maxHeartbeats 6400000 in
def tile_row108 : Tile (screen (nextPrime 23 0 2585966625 5160428520) 593 66 = true) := ⟨by decide +kernel⟩
lemma row108 : screen (nextPrime 23 0 2585966625 5160428520) 593 66 = true := tile_row108.h

set_option maxHeartbeats 6400000 in
def tile_row109 : Tile (screen (nextPrime 23 0 2585966625 5160428520) 659 114 = true) := ⟨by decide +kernel⟩
lemma row109 : screen (nextPrime 23 0 2585966625 5160428520) 659 114 = true := tile_row109.h

set_option maxHeartbeats 6400000 in
def tile_row110 : Tile (screen (nextPrime 23 0 2585966625 5160428520) 773 248 = true) := ⟨by decide +kernel⟩
lemma row110 : screen (nextPrime 23 0 2585966625 5160428520) 773 248 = true := tile_row110.h

set_option maxHeartbeats 6400000 in
def tile_row111 : Tile (screen (nextPrime 23 0 2585966625 5160428520) 1021 328 = true) := ⟨by decide +kernel⟩
lemma row111 : screen (nextPrime 23 0 2585966625 5160428520) 1021 328 = true := tile_row111.h

set_option maxHeartbeats 6400000 in
lemma block99 : slots 23 159 1 [] 2585966625 5160428520 = true := by
  rw [slots]
  exact many_cert (L:=1348) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=344) (n:=846) (window_cat (m:=304) (n:=40) (window_cat (m:=298) (n:=6) row100 (window_cat (m:=4) (n:=2) row101 row102)) (window_cat (m:=4) (n:=36) row103 (window_cat (m:=20) (n:=16) row104 row105))) (window_cat (m:=156) (n:=690) (window_cat (m:=38) (n:=118) row106 (window_cat (m:=52) (n:=66) row107 row108)) (window_cat (m:=114) (n:=576) row109 (window_cat (m:=248) (n:=328) row110 row111))))

set_option maxHeartbeats 6400000 in
def tile_row113 : Tile (screen (nextPrime 23 0 405996760125 810219938580) 159 442 = true) := ⟨by decide +kernel⟩
lemma row113 : screen (nextPrime 23 0 405996760125 810219938580) 159 442 = true := tile_row113.h

set_option maxHeartbeats 6400000 in
def tile_row114 : Tile (screen (nextPrime 23 0 405996760125 810219938580) 601 196 = true) := ⟨by decide +kernel⟩
lemma row114 : screen (nextPrime 23 0 405996760125 810219938580) 601 196 = true := tile_row114.h

set_option maxHeartbeats 6400000 in
def tile_row115 : Tile (screen (nextPrime 23 0 405996760125 810219938580) 797 326 = true) := ⟨by decide +kernel⟩
lemma row115 : screen (nextPrime 23 0 405996760125 810219938580) 797 326 = true := tile_row115.h

set_option maxHeartbeats 6400000 in
def tile_row116 : Tile (screen (nextPrime 23 0 405996760125 810219938580) 1123 251 = true) := ⟨by decide +kernel⟩
lemma row116 : screen (nextPrime 23 0 405996760125 810219938580) 1123 251 = true := tile_row116.h

set_option maxHeartbeats 6400000 in
lemma block112 : slots 23 159 1 [] 405996760125 810219938580 = true := by
  rw [slots]
  exact many_cert (L:=1373) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=638) (n:=577) (window_cat (m:=442) (n:=196) row113 row114) (window_cat (m:=326) (n:=251) row115 row116))

set_option maxHeartbeats 6400000 in
lemma block117 : slots 23 159 1 [] 63741491339625 127204563018000 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block98 : slots 23 159 1 [(157,1,false)] 16471125 32660940 = true := by
  rw [slots]
  refine next_exp block99 ?_
  refine next_exp block112 ?_
  refine next_exp block117 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row120 : Tile (screen (nextPrime 23 0 28445632875 56765034144) 159 320 = true) := ⟨by decide +kernel⟩
lemma row120 : screen (nextPrime 23 0 28445632875 56765034144) 159 320 = true := tile_row120.h

set_option maxHeartbeats 6400000 in
def tile_row121 : Tile (screen (nextPrime 23 0 28445632875 56765034144) 479 24 = true) := ⟨by decide +kernel⟩
lemma row121 : screen (nextPrime 23 0 28445632875 56765034144) 479 24 = true := tile_row121.h

set_option maxHeartbeats 6400000 in
def tile_row122 : Tile (screen (nextPrime 23 0 28445632875 56765034144) 503 44 = true) := ⟨by decide +kernel⟩
lemma row122 : screen (nextPrime 23 0 28445632875 56765034144) 503 44 = true := tile_row122.h

set_option maxHeartbeats 6400000 in
def tile_row123 : Tile (screen (nextPrime 23 0 28445632875 56765034144) 547 66 = true) := ⟨by decide +kernel⟩
lemma row123 : screen (nextPrime 23 0 28445632875 56765034144) 547 66 = true := tile_row123.h

set_option maxHeartbeats 6400000 in
def tile_row124 : Tile (screen (nextPrime 23 0 28445632875 56765034144) 613 100 = true) := ⟨by decide +kernel⟩
lemma row124 : screen (nextPrime 23 0 28445632875 56765034144) 613 100 = true := tile_row124.h

set_option maxHeartbeats 6400000 in
def tile_row125 : Tile (screen (nextPrime 23 0 28445632875 56765034144) 713 186 = true) := ⟨by decide +kernel⟩
lemma row125 : screen (nextPrime 23 0 28445632875 56765034144) 713 186 = true := tile_row125.h

set_option maxHeartbeats 6400000 in
def tile_row126 : Tile (screen (nextPrime 23 0 28445632875 56765034144) 899 454 = true) := ⟨by decide +kernel⟩
lemma row126 : screen (nextPrime 23 0 28445632875 56765034144) 899 454 = true := tile_row126.h

set_option maxHeartbeats 6400000 in
lemma block119 : slots 23 159 1 [] 28445632875 56765034144 = true := by
  rw [slots]
  exact many_cert (L:=1352) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=388) (n:=806) (window_cat (m:=320) (n:=68) row120 (window_cat (m:=24) (n:=44) row121 row122)) (window_cat (m:=166) (n:=640) (window_cat (m:=66) (n:=100) row123 row124) (window_cat (m:=186) (n:=454) row125 row126)))

set_option maxHeartbeats 6400000 in
lemma block127 : slots 23 159 1 [] 4465964361375 8912469632976 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block118 : slots 23 159 1 [(157,1,false)] 181182375 359272368 = true := by
  rw [slots]
  refine next_exp block119 ?_
  refine next_exp block127 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row130 : Tile (screen (nextPrime 23 0 312901961625 624415696008) 159 418 = true) := ⟨by decide +kernel⟩
lemma row130 : screen (nextPrime 23 0 312901961625 624415696008) 159 418 = true := tile_row130.h

set_option maxHeartbeats 6400000 in
def tile_row131 : Tile (screen (nextPrime 23 0 312901961625 624415696008) 577 142 = true) := ⟨by decide +kernel⟩
lemma row131 : screen (nextPrime 23 0 312901961625 624415696008) 577 142 = true := tile_row131.h

set_option maxHeartbeats 6400000 in
def tile_row132 : Tile (screen (nextPrime 23 0 312901961625 624415696008) 719 210 = true) := ⟨by decide +kernel⟩
lemma row132 : screen (nextPrime 23 0 312901961625 624415696008) 719 210 = true := tile_row132.h

set_option maxHeartbeats 6400000 in
def tile_row133 : Tile (screen (nextPrime 23 0 312901961625 624415696008) 929 424 = true) := ⟨by decide +kernel⟩
lemma row133 : screen (nextPrime 23 0 312901961625 624415696008) 929 424 = true := tile_row133.h

set_option maxHeartbeats 6400000 in
lemma block129 : slots 23 159 1 [] 312901961625 624415696008 = true := by
  rw [slots]
  exact many_cert (L:=1352) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=560) (n:=634) (window_cat (m:=418) (n:=142) row130 row131) (window_cat (m:=210) (n:=424) row132 row133))

set_option maxHeartbeats 6400000 in
lemma block134 : slots 23 159 1 [] 49125607975125 98037216271332 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block128 : slots 23 159 1 [(157,1,false)] 1993006125 3951998076 = true := by
  rw [slots]
  refine next_exp block129 ?_
  refine next_exp block134 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block135 : slots 23 159 1 [(157,1,false)] 21923067375 43471980864 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block136 : slots 23 159 1 [(157,1,false)] 241153741125 478191791532 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block137 : slots 23 159 1 [(157,1,false)] 2652691152375 5260109708880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block138 : slots 23 159 1 [(157,1,false)] 29179602676125 57861206799708 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block2 : slots 23 159 1 [(11,2,false),(157,1,false)] 1125 2028 = true := by
  rw [slots]
  refine next_exp block3 ?_
  refine next_exp block55 ?_
  refine next_exp block98 ?_
  refine next_exp block118 ?_
  refine next_exp block128 ?_
  refine next_exp block135 ?_
  refine next_exp block136 ?_
  refine next_exp block137 ?_
  refine next_exp block138 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row142 : Tile (screen (nextPrime 23 0 106858125 213355142) 159 434 = true) := ⟨by decide +kernel⟩
lemma row142 : screen (nextPrime 23 0 106858125 213355142) 159 434 = true := tile_row142.h

set_option maxHeartbeats 6400000 in
def tile_row143 : Tile (screen (checkP 23 63366868125 126732954348) 595 30600 = true) := ⟨by decide +kernel⟩
lemma row143 : screen (checkP 23 63366868125 126732954348) 595 30600 = true := tile_row143.h

set_option maxHeartbeats 6400000 in
def tile_row144 : Tile (screen (checkP 23 63366868125 126732954348) 31195 30600 = true) := ⟨by decide +kernel⟩
lemma row144 : screen (checkP 23 63366868125 126732954348) 31195 30600 = true := tile_row144.h

set_option maxHeartbeats 6400000 in
def tile_row145 : Tile (screen (checkP 23 63366868125 126732954348) 61795 30600 = true) := ⟨by decide +kernel⟩
lemma row145 : screen (checkP 23 63366868125 126732954348) 61795 30600 = true := tile_row145.h

set_option maxHeartbeats 6400000 in
def tile_row146 : Tile (screen (checkP 23 63366868125 126732954348) 92395 30600 = true) := ⟨by decide +kernel⟩
lemma row146 : screen (checkP 23 63366868125 126732954348) 92395 30600 = true := tile_row146.h

set_option maxHeartbeats 6400000 in
def tile_row147 : Tile (screen (checkP 23 63366868125 126732954348) 122995 2628 = true) := ⟨by decide +kernel⟩
lemma row147 : screen (checkP 23 63366868125 126732954348) 122995 2628 = true := tile_row147.h

set_option maxHeartbeats 6400000 in
lemma row148 : scan 23 0 595 63366868125 126732954348 = true := by
  exact pair_cert (L:=125622) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=61200) (n:=63828) (window_cat (m:=30600) (n:=30600) row143 row144) (window_cat (m:=30600) (n:=33228) row145 (window_cat (m:=30600) (n:=2628) row146 row147)))

set_option maxHeartbeats 6400000 in
def tile_row149 : Tile (scan 23 0 595 37576552798125 75152855283506 = true) := ⟨by decide +kernel⟩
lemma row149 : scan 23 0 595 37576552798125 75152855283506 = true := tile_row149.h

set_option maxHeartbeats 6400000 in
lemma row150 : nextPrime 23 0 106858125 213355142 593 = true := by
  unfold nextPrime
  refine next_exp row148 ?_
  refine next_exp row149 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row151 : screen (nextPrime 23 0 106858125 213355142) 593 1 = true := by
  exact window_one row150

set_option maxHeartbeats 6400000 in
def tile_row152 : Tile (screen (nextPrime 23 0 106858125 213355142) 594 5 = true) := ⟨by decide +kernel⟩
lemma row152 : screen (nextPrime 23 0 106858125 213355142) 594 5 = true := tile_row152.h

set_option maxHeartbeats 6400000 in
def tile_row153 : Tile (screen (checkP 23 64008016875 128013085200) 601 30600 = true) := ⟨by decide +kernel⟩
lemma row153 : screen (checkP 23 64008016875 128013085200) 601 30600 = true := tile_row153.h

set_option maxHeartbeats 6400000 in
def tile_row154 : Tile (screen (checkP 23 64008016875 128013085200) 31201 30600 = true) := ⟨by decide +kernel⟩
lemma row154 : screen (checkP 23 64008016875 128013085200) 31201 30600 = true := tile_row154.h

set_option maxHeartbeats 6400000 in
def tile_row155 : Tile (screen (checkP 23 64008016875 128013085200) 61801 25032 = true) := ⟨by decide +kernel⟩
lemma row155 : screen (checkP 23 64008016875 128013085200) 61801 25032 = true := tile_row155.h

set_option maxHeartbeats 6400000 in
lemma row156 : scan 23 0 601 64008016875 128013085200 = true := by
  exact pair_cert (L:=86832) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30600) (n:=55632) row153 (window_cat (m:=30600) (n:=25032) row154 row155))

set_option maxHeartbeats 6400000 in
def tile_row157 : Tile (scan 23 0 601 38340802108125 76680051389942 = true) := ⟨by decide +kernel⟩
lemma row157 : scan 23 0 601 38340802108125 76680051389942 = true := tile_row157.h

set_option maxHeartbeats 6400000 in
lemma row158 : nextPrime 23 0 106858125 213355142 599 = true := by
  unfold nextPrime
  refine next_exp row156 ?_
  refine next_exp row157 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row159 : screen (nextPrime 23 0 106858125 213355142) 599 1 = true := by
  exact window_one row158

set_option maxHeartbeats 6400000 in
def tile_row160 : Tile (screen (nextPrime 23 0 106858125 213355142) 600 1 = true) := ⟨by decide +kernel⟩
lemma row160 : screen (nextPrime 23 0 106858125 213355142) 600 1 = true := tile_row160.h

set_option maxHeartbeats 6400000 in
def tile_row161 : Tile (screen (checkP 23 64221733125 128439795484) 603 30600 = true) := ⟨by decide +kernel⟩
lemma row161 : screen (checkP 23 64221733125 128439795484) 603 30600 = true := tile_row161.h

set_option maxHeartbeats 6400000 in
def tile_row162 : Tile (screen (checkP 23 64221733125 128439795484) 31203 30600 = true) := ⟨by decide +kernel⟩
lemma row162 : screen (checkP 23 64221733125 128439795484) 31203 30600 = true := tile_row162.h

set_option maxHeartbeats 6400000 in
def tile_row163 : Tile (screen (checkP 23 64221733125 128439795484) 61803 8178 = true) := ⟨by decide +kernel⟩
lemma row163 : screen (checkP 23 64221733125 128439795484) 61803 8178 = true := tile_row163.h

set_option maxHeartbeats 6400000 in
lemma row164 : scan 23 0 603 64221733125 128439795484 = true := by
  exact pair_cert (L:=69980) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30600) (n:=38778) row161 (window_cat (m:=30600) (n:=8178) row162 row163))

set_option maxHeartbeats 6400000 in
def tile_row165 : Tile (scan 23 0 603 38597261608125 77192530441026 = true) := ⟨by decide +kernel⟩
lemma row165 : scan 23 0 603 38597261608125 77192530441026 = true := tile_row165.h

set_option maxHeartbeats 6400000 in
lemma row166 : nextPrime 23 0 106858125 213355142 601 = true := by
  unfold nextPrime
  refine next_exp row164 ?_
  refine next_exp row165 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row167 : screen (nextPrime 23 0 106858125 213355142) 601 1 = true := by
  exact window_one row166

set_option maxHeartbeats 6400000 in
def tile_row168 : Tile (screen (nextPrime 23 0 106858125 213355142) 602 5 = true) := ⟨by decide +kernel⟩
lemma row168 : screen (nextPrime 23 0 106858125 213355142) 602 5 = true := tile_row168.h

set_option maxHeartbeats 6400000 in
def tile_row169 : Tile (screen (checkP 23 64862881875 129719926336) 609 30600 = true) := ⟨by decide +kernel⟩
lemma row169 : screen (checkP 23 64862881875 129719926336) 609 30600 = true := tile_row169.h

set_option maxHeartbeats 6400000 in
def tile_row170 : Tile (screen (checkP 23 64862881875 129719926336) 31209 13237 = true) := ⟨by decide +kernel⟩
lemma row170 : screen (checkP 23 64862881875 129719926336) 31209 13237 = true := tile_row170.h

set_option maxHeartbeats 6400000 in
lemma row171 : scan 23 0 609 64862881875 129719926336 = true := by
  exact pair_cert (L:=44445) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30600) (n:=13237) row169 row170)

set_option maxHeartbeats 6400000 in
def tile_row172 : Tile (scan 23 0 609 39371769298125 78740208641094 = true) := ⟨by decide +kernel⟩
lemma row172 : scan 23 0 609 39371769298125 78740208641094 = true := tile_row172.h

set_option maxHeartbeats 6400000 in
lemma row173 : nextPrime 23 0 106858125 213355142 607 = true := by
  unfold nextPrime
  refine next_exp row171 ?_
  refine next_exp row172 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row174 : screen (nextPrime 23 0 106858125 213355142) 607 1 = true := by
  exact window_one row173

set_option maxHeartbeats 6400000 in
def tile_row175 : Tile (screen (nextPrime 23 0 106858125 213355142) 608 9 = true) := ⟨by decide +kernel⟩
lemma row175 : screen (nextPrime 23 0 106858125 213355142) 608 9 = true := tile_row175.h

set_option maxHeartbeats 6400000 in
def tile_row176 : Tile (screen (nextPrime 23 0 106858125 213355142) 617 2 = true) := ⟨by decide +kernel⟩
lemma row176 : screen (nextPrime 23 0 106858125 213355142) 617 2 = true := tile_row176.h

set_option maxHeartbeats 6400000 in
def tile_row177 : Tile (screen (nextPrime 23 0 106858125 213355142) 619 12 = true) := ⟨by decide +kernel⟩
lemma row177 : screen (nextPrime 23 0 106858125 213355142) 619 12 = true := tile_row177.h

set_option maxHeartbeats 6400000 in
def tile_row178 : Tile (screen (nextPrime 23 0 106858125 213355142) 631 10 = true) := ⟨by decide +kernel⟩
lemma row178 : screen (nextPrime 23 0 106858125 213355142) 631 10 = true := tile_row178.h

set_option maxHeartbeats 6400000 in
def tile_row179 : Tile (screen (nextPrime 23 0 106858125 213355142) 641 6 = true) := ⟨by decide +kernel⟩
lemma row179 : screen (nextPrime 23 0 106858125 213355142) 641 6 = true := tile_row179.h

set_option maxHeartbeats 6400000 in
def tile_row180 : Tile (screen (nextPrime 23 0 106858125 213355142) 647 12 = true) := ⟨by decide +kernel⟩
lemma row180 : screen (nextPrime 23 0 106858125 213355142) 647 12 = true := tile_row180.h

set_option maxHeartbeats 6400000 in
def tile_row181 : Tile (screen (nextPrime 23 0 106858125 213355142) 659 8 = true) := ⟨by decide +kernel⟩
lemma row181 : screen (nextPrime 23 0 106858125 213355142) 659 8 = true := tile_row181.h

set_option maxHeartbeats 6400000 in
def tile_row182 : Tile (screen (nextPrime 23 0 106858125 213355142) 667 10 = true) := ⟨by decide +kernel⟩
lemma row182 : screen (nextPrime 23 0 106858125 213355142) 667 10 = true := tile_row182.h

set_option maxHeartbeats 6400000 in
def tile_row183 : Tile (screen (nextPrime 23 0 106858125 213355142) 677 24 = true) := ⟨by decide +kernel⟩
lemma row183 : screen (nextPrime 23 0 106858125 213355142) 677 24 = true := tile_row183.h

set_option maxHeartbeats 6400000 in
def tile_row184 : Tile (screen (nextPrime 23 0 106858125 213355142) 701 18 = true) := ⟨by decide +kernel⟩
lemma row184 : screen (nextPrime 23 0 106858125 213355142) 701 18 = true := tile_row184.h

set_option maxHeartbeats 6400000 in
def tile_row185 : Tile (screen (nextPrime 23 0 106858125 213355142) 719 20 = true) := ⟨by decide +kernel⟩
lemma row185 : screen (nextPrime 23 0 106858125 213355142) 719 20 = true := tile_row185.h

set_option maxHeartbeats 6400000 in
def tile_row186 : Tile (screen (nextPrime 23 0 106858125 213355142) 739 22 = true) := ⟨by decide +kernel⟩
lemma row186 : screen (nextPrime 23 0 106858125 213355142) 739 22 = true := tile_row186.h

set_option maxHeartbeats 6400000 in
def tile_row187 : Tile (screen (nextPrime 23 0 106858125 213355142) 761 36 = true) := ⟨by decide +kernel⟩
lemma row187 : screen (nextPrime 23 0 106858125 213355142) 761 36 = true := tile_row187.h

set_option maxHeartbeats 6400000 in
def tile_row188 : Tile (screen (nextPrime 23 0 106858125 213355142) 797 30 = true) := ⟨by decide +kernel⟩
lemma row188 : screen (nextPrime 23 0 106858125 213355142) 797 30 = true := tile_row188.h

set_option maxHeartbeats 6400000 in
def tile_row189 : Tile (screen (nextPrime 23 0 106858125 213355142) 827 26 = true) := ⟨by decide +kernel⟩
lemma row189 : screen (nextPrime 23 0 106858125 213355142) 827 26 = true := tile_row189.h

set_option maxHeartbeats 6400000 in
def tile_row190 : Tile (screen (nextPrime 23 0 106858125 213355142) 853 30 = true) := ⟨by decide +kernel⟩
lemma row190 : screen (nextPrime 23 0 106858125 213355142) 853 30 = true := tile_row190.h

set_option maxHeartbeats 6400000 in
def tile_row191 : Tile (screen (nextPrime 23 0 106858125 213355142) 883 46 = true) := ⟨by decide +kernel⟩
lemma row191 : screen (nextPrime 23 0 106858125 213355142) 883 46 = true := tile_row191.h

set_option maxHeartbeats 6400000 in
def tile_row192 : Tile (screen (nextPrime 23 0 106858125 213355142) 929 38 = true) := ⟨by decide +kernel⟩
lemma row192 : screen (nextPrime 23 0 106858125 213355142) 929 38 = true := tile_row192.h

set_option maxHeartbeats 6400000 in
def tile_row193 : Tile (screen (nextPrime 23 0 106858125 213355142) 967 46 = true) := ⟨by decide +kernel⟩
lemma row193 : screen (nextPrime 23 0 106858125 213355142) 967 46 = true := tile_row193.h

set_option maxHeartbeats 6400000 in
def tile_row194 : Tile (screen (nextPrime 23 0 106858125 213355142) 1013 50 = true) := ⟨by decide +kernel⟩
lemma row194 : screen (nextPrime 23 0 106858125 213355142) 1013 50 = true := tile_row194.h

set_option maxHeartbeats 6400000 in
def tile_row195 : Tile (screen (nextPrime 23 0 106858125 213355142) 1063 54 = true) := ⟨by decide +kernel⟩
lemma row195 : screen (nextPrime 23 0 106858125 213355142) 1063 54 = true := tile_row195.h

set_option maxHeartbeats 6400000 in
def tile_row196 : Tile (screen (nextPrime 23 0 106858125 213355142) 1117 84 = true) := ⟨by decide +kernel⟩
lemma row196 : screen (nextPrime 23 0 106858125 213355142) 1117 84 = true := tile_row196.h

set_option maxHeartbeats 6400000 in
def tile_row197 : Tile (screen (nextPrime 23 0 106858125 213355142) 1201 88 = true) := ⟨by decide +kernel⟩
lemma row197 : screen (nextPrime 23 0 106858125 213355142) 1201 88 = true := tile_row197.h

set_option maxHeartbeats 6400000 in
def tile_row198 : Tile (screen (nextPrime 23 0 106858125 213355142) 1289 134 = true) := ⟨by decide +kernel⟩
lemma row198 : screen (nextPrime 23 0 106858125 213355142) 1289 134 = true := tile_row198.h

set_option maxHeartbeats 6400000 in
def tile_row199 : Tile (screen (nextPrime 23 0 106858125 213355142) 1423 184 = true) := ⟨by decide +kernel⟩
lemma row199 : screen (nextPrime 23 0 106858125 213355142) 1423 184 = true := tile_row199.h

set_option maxHeartbeats 6400000 in
def tile_row200 : Tile (screen (nextPrime 23 0 106858125 213355142) 1607 169 = true) := ⟨by decide +kernel⟩
lemma row200 : screen (nextPrime 23 0 106858125 213355142) 1607 169 = true := tile_row200.h

set_option maxHeartbeats 6400000 in
lemma block141 : slots 23 159 1 [] 106858125 213355142 = true := by
  rw [slots]
  exact many_cert (L:=1775) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=542) (n:=1075) (window_cat (m:=449) (n:=93) (window_cat (m:=441) (n:=8) (window_cat (m:=435) (n:=6) (window_cat (m:=434) (n:=1) row142 row151) (window_cat (m:=5) (n:=1) row152 row159)) (window_cat (m:=2) (n:=6) (window_cat (m:=1) (n:=1) row160 row167) (window_cat (m:=5) (n:=1) row168 row174))) (window_cat (m:=33) (n:=60) (window_cat (m:=11) (n:=22) (window_cat (m:=9) (n:=2) row175 row176) (window_cat (m:=12) (n:=10) row177 row178)) (window_cat (m:=18) (n:=42) (window_cat (m:=6) (n:=12) row179 row180) (window_cat (m:=8) (n:=34) row181 (window_cat (m:=10) (n:=24) row182 row183))))) (window_cat (m:=228) (n:=847) (window_cat (m:=96) (n:=132) (window_cat (m:=38) (n:=58) (window_cat (m:=18) (n:=20) row184 row185) (window_cat (m:=22) (n:=36) row186 row187)) (window_cat (m:=56) (n:=76) (window_cat (m:=30) (n:=26) row188 row189) (window_cat (m:=30) (n:=46) row190 row191))) (window_cat (m:=188) (n:=659) (window_cat (m:=84) (n:=104) (window_cat (m:=38) (n:=46) row192 row193) (window_cat (m:=50) (n:=54) row194 row195)) (window_cat (m:=172) (n:=487) (window_cat (m:=84) (n:=88) row196 row197) (window_cat (m:=134) (n:=353) row198 (window_cat (m:=184) (n:=169) row199 row200))))))

set_option maxHeartbeats 6400000 in
def tile_row202 : Tile (screen (nextPrime 23 0 16776725625 33498107643) 159 472 = true) := ⟨by decide +kernel⟩
lemma row202 : screen (nextPrime 23 0 16776725625 33498107643) 159 472 = true := tile_row202.h

set_option maxHeartbeats 6400000 in
def tile_row203 : Tile (screen (nextPrime 23 0 16776725625 33498107643) 631 22 = true) := ⟨by decide +kernel⟩
lemma row203 : screen (nextPrime 23 0 16776725625 33498107643) 631 22 = true := tile_row203.h

set_option maxHeartbeats 6400000 in
def tile_row204 : Tile (screen (nextPrime 23 0 16776725625 33498107643) 653 20 = true) := ⟨by decide +kernel⟩
lemma row204 : screen (nextPrime 23 0 16776725625 33498107643) 653 20 = true := tile_row204.h

set_option maxHeartbeats 6400000 in
def tile_row205 : Tile (screen (nextPrime 23 0 16776725625 33498107643) 673 28 = true) := ⟨by decide +kernel⟩
lemma row205 : screen (nextPrime 23 0 16776725625 33498107643) 673 28 = true := tile_row205.h

set_option maxHeartbeats 6400000 in
def tile_row206 : Tile (screen (nextPrime 23 0 16776725625 33498107643) 701 32 = true) := ⟨by decide +kernel⟩
lemma row206 : screen (nextPrime 23 0 16776725625 33498107643) 701 32 = true := tile_row206.h

set_option maxHeartbeats 6400000 in
def tile_row207 : Tile (screen (nextPrime 23 0 16776725625 33498107643) 733 40 = true) := ⟨by decide +kernel⟩
lemma row207 : screen (nextPrime 23 0 16776725625 33498107643) 733 40 = true := tile_row207.h

set_option maxHeartbeats 6400000 in
def tile_row208 : Tile (screen (nextPrime 23 0 16776725625 33498107643) 773 66 = true) := ⟨by decide +kernel⟩
lemma row208 : screen (nextPrime 23 0 16776725625 33498107643) 773 66 = true := tile_row208.h

set_option maxHeartbeats 6400000 in
def tile_row209 : Tile (screen (nextPrime 23 0 16776725625 33498107643) 839 68 = true) := ⟨by decide +kernel⟩
lemma row209 : screen (nextPrime 23 0 16776725625 33498107643) 839 68 = true := tile_row209.h

set_option maxHeartbeats 6400000 in
def tile_row210 : Tile (screen (nextPrime 23 0 16776725625 33498107643) 907 90 = true) := ⟨by decide +kernel⟩
lemma row210 : screen (nextPrime 23 0 16776725625 33498107643) 907 90 = true := tile_row210.h

set_option maxHeartbeats 6400000 in
def tile_row211 : Tile (screen (nextPrime 23 0 16776725625 33498107643) 997 120 = true) := ⟨by decide +kernel⟩
lemma row211 : screen (nextPrime 23 0 16776725625 33498107643) 997 120 = true := tile_row211.h

set_option maxHeartbeats 6400000 in
def tile_row212 : Tile (screen (nextPrime 23 0 16776725625 33498107643) 1117 186 = true) := ⟨by decide +kernel⟩
lemma row212 : screen (nextPrime 23 0 16776725625 33498107643) 1117 186 = true := tile_row212.h

set_option maxHeartbeats 6400000 in
def tile_row213 : Tile (screen (nextPrime 23 0 16776725625 33498107643) 1303 438 = true) := ⟨by decide +kernel⟩
lemma row213 : screen (nextPrime 23 0 16776725625 33498107643) 1303 438 = true := tile_row213.h

set_option maxHeartbeats 6400000 in
def tile_row214 : Tile (screen (nextPrime 23 0 16776725625 33498107643) 1741 78 = true) := ⟨by decide +kernel⟩
lemma row214 : screen (nextPrime 23 0 16776725625 33498107643) 1741 78 = true := tile_row214.h

set_option maxHeartbeats 6400000 in
lemma block201 : slots 23 159 1 [] 16776725625 33498107643 = true := by
  rw [slots]
  exact many_cert (L:=1818) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=614) (n:=1046) (window_cat (m:=514) (n:=100) (window_cat (m:=472) (n:=42) row202 (window_cat (m:=22) (n:=20) row203 row204)) (window_cat (m:=28) (n:=72) row205 (window_cat (m:=32) (n:=40) row206 row207))) (window_cat (m:=224) (n:=822) (window_cat (m:=66) (n:=158) row208 (window_cat (m:=68) (n:=90) row209 row210)) (window_cat (m:=306) (n:=516) (window_cat (m:=120) (n:=186) row211 row212) (window_cat (m:=438) (n:=78) row213 row214))))

set_option maxHeartbeats 6400000 in
lemma block215 : slots 23 159 1 [] 2633945923125 5259204250300 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block140 : slots 23 159 1 [(157,1,false)] 680625 1350349 = true := by
  rw [slots]
  refine next_exp block141 ?_
  refine next_exp block201 ?_
  refine next_exp block215 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row218 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 159 850 = true) := ⟨by decide +kernel⟩
lemma row218 : screen (nextPrime 23 0 1175439375 2348510736) 159 850 = true := tile_row218.h

set_option maxHeartbeats 6400000 in
def tile_row219 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1009 4 = true) := ⟨by decide +kernel⟩
lemma row219 : screen (nextPrime 23 0 1175439375 2348510736) 1009 4 = true := tile_row219.h

set_option maxHeartbeats 6400000 in
def tile_row220 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1013 6 = true) := ⟨by decide +kernel⟩
lemma row220 : screen (nextPrime 23 0 1175439375 2348510736) 1013 6 = true := tile_row220.h

set_option maxHeartbeats 6400000 in
def tile_row221 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1019 2 = true) := ⟨by decide +kernel⟩
lemma row221 : screen (nextPrime 23 0 1175439375 2348510736) 1019 2 = true := tile_row221.h

set_option maxHeartbeats 6400000 in
def tile_row222 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1021 10 = true) := ⟨by decide +kernel⟩
lemma row222 : screen (nextPrime 23 0 1175439375 2348510736) 1021 10 = true := tile_row222.h

set_option maxHeartbeats 6400000 in
def tile_row223 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1031 2 = true) := ⟨by decide +kernel⟩
lemma row223 : screen (nextPrime 23 0 1175439375 2348510736) 1031 2 = true := tile_row223.h

set_option maxHeartbeats 6400000 in
def tile_row224 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1033 6 = true) := ⟨by decide +kernel⟩
lemma row224 : screen (nextPrime 23 0 1175439375 2348510736) 1033 6 = true := tile_row224.h

set_option maxHeartbeats 6400000 in
def tile_row225 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1039 10 = true) := ⟨by decide +kernel⟩
lemma row225 : screen (nextPrime 23 0 1175439375 2348510736) 1039 10 = true := tile_row225.h

set_option maxHeartbeats 6400000 in
def tile_row226 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1049 2 = true) := ⟨by decide +kernel⟩
lemma row226 : screen (nextPrime 23 0 1175439375 2348510736) 1049 2 = true := tile_row226.h

set_option maxHeartbeats 6400000 in
def tile_row227 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1051 10 = true) := ⟨by decide +kernel⟩
lemma row227 : screen (nextPrime 23 0 1175439375 2348510736) 1051 10 = true := tile_row227.h

set_option maxHeartbeats 6400000 in
def tile_row228 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1061 2 = true) := ⟨by decide +kernel⟩
lemma row228 : screen (nextPrime 23 0 1175439375 2348510736) 1061 2 = true := tile_row228.h

set_option maxHeartbeats 6400000 in
def tile_row229 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1063 6 = true) := ⟨by decide +kernel⟩
lemma row229 : screen (nextPrime 23 0 1175439375 2348510736) 1063 6 = true := tile_row229.h

set_option maxHeartbeats 6400000 in
def tile_row230 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1069 4 = true) := ⟨by decide +kernel⟩
lemma row230 : screen (nextPrime 23 0 1175439375 2348510736) 1069 4 = true := tile_row230.h

set_option maxHeartbeats 6400000 in
def tile_row231 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1073 8 = true) := ⟨by decide +kernel⟩
lemma row231 : screen (nextPrime 23 0 1175439375 2348510736) 1073 8 = true := tile_row231.h

set_option maxHeartbeats 6400000 in
def tile_row232 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1081 6 = true) := ⟨by decide +kernel⟩
lemma row232 : screen (nextPrime 23 0 1175439375 2348510736) 1081 6 = true := tile_row232.h

set_option maxHeartbeats 6400000 in
def tile_row233 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1087 4 = true) := ⟨by decide +kernel⟩
lemma row233 : screen (nextPrime 23 0 1175439375 2348510736) 1087 4 = true := tile_row233.h

set_option maxHeartbeats 6400000 in
def tile_row234 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1091 2 = true) := ⟨by decide +kernel⟩
lemma row234 : screen (nextPrime 23 0 1175439375 2348510736) 1091 2 = true := tile_row234.h

set_option maxHeartbeats 6400000 in
def tile_row235 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1093 4 = true) := ⟨by decide +kernel⟩
lemma row235 : screen (nextPrime 23 0 1175439375 2348510736) 1093 4 = true := tile_row235.h

set_option maxHeartbeats 6400000 in
def tile_row236 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1097 12 = true) := ⟨by decide +kernel⟩
lemma row236 : screen (nextPrime 23 0 1175439375 2348510736) 1097 12 = true := tile_row236.h

set_option maxHeartbeats 6400000 in
def tile_row237 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1109 14 = true) := ⟨by decide +kernel⟩
lemma row237 : screen (nextPrime 23 0 1175439375 2348510736) 1109 14 = true := tile_row237.h

set_option maxHeartbeats 6400000 in
def tile_row238 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1123 24 = true) := ⟨by decide +kernel⟩
lemma row238 : screen (nextPrime 23 0 1175439375 2348510736) 1123 24 = true := tile_row238.h

set_option maxHeartbeats 6400000 in
def tile_row239 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1147 6 = true) := ⟨by decide +kernel⟩
lemma row239 : screen (nextPrime 23 0 1175439375 2348510736) 1147 6 = true := tile_row239.h

set_option maxHeartbeats 6400000 in
def tile_row240 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1153 28 = true) := ⟨by decide +kernel⟩
lemma row240 : screen (nextPrime 23 0 1175439375 2348510736) 1153 28 = true := tile_row240.h

set_option maxHeartbeats 6400000 in
def tile_row241 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1181 12 = true) := ⟨by decide +kernel⟩
lemma row241 : screen (nextPrime 23 0 1175439375 2348510736) 1181 12 = true := tile_row241.h

set_option maxHeartbeats 6400000 in
def tile_row242 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1193 24 = true) := ⟨by decide +kernel⟩
lemma row242 : screen (nextPrime 23 0 1175439375 2348510736) 1193 24 = true := tile_row242.h

set_option maxHeartbeats 6400000 in
def tile_row243 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1217 14 = true) := ⟨by decide +kernel⟩
lemma row243 : screen (nextPrime 23 0 1175439375 2348510736) 1217 14 = true := tile_row243.h

set_option maxHeartbeats 6400000 in
def tile_row244 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1231 28 = true) := ⟨by decide +kernel⟩
lemma row244 : screen (nextPrime 23 0 1175439375 2348510736) 1231 28 = true := tile_row244.h

set_option maxHeartbeats 6400000 in
def tile_row245 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1259 30 = true) := ⟨by decide +kernel⟩
lemma row245 : screen (nextPrime 23 0 1175439375 2348510736) 1259 30 = true := tile_row245.h

set_option maxHeartbeats 6400000 in
def tile_row246 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1289 18 = true) := ⟨by decide +kernel⟩
lemma row246 : screen (nextPrime 23 0 1175439375 2348510736) 1289 18 = true := tile_row246.h

set_option maxHeartbeats 6400000 in
def tile_row247 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1307 50 = true) := ⟨by decide +kernel⟩
lemma row247 : screen (nextPrime 23 0 1175439375 2348510736) 1307 50 = true := tile_row247.h

set_option maxHeartbeats 6400000 in
def tile_row248 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1357 24 = true) := ⟨by decide +kernel⟩
lemma row248 : screen (nextPrime 23 0 1175439375 2348510736) 1357 24 = true := tile_row248.h

set_option maxHeartbeats 6400000 in
def tile_row249 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1381 52 = true) := ⟨by decide +kernel⟩
lemma row249 : screen (nextPrime 23 0 1175439375 2348510736) 1381 52 = true := tile_row249.h

set_option maxHeartbeats 6400000 in
def tile_row250 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1433 48 = true) := ⟨by decide +kernel⟩
lemma row250 : screen (nextPrime 23 0 1175439375 2348510736) 1433 48 = true := tile_row250.h

set_option maxHeartbeats 6400000 in
def tile_row251 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1481 42 = true) := ⟨by decide +kernel⟩
lemma row251 : screen (nextPrime 23 0 1175439375 2348510736) 1481 42 = true := tile_row251.h

set_option maxHeartbeats 6400000 in
def tile_row252 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1523 48 = true) := ⟨by decide +kernel⟩
lemma row252 : screen (nextPrime 23 0 1175439375 2348510736) 1523 48 = true := tile_row252.h

set_option maxHeartbeats 6400000 in
def tile_row253 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1571 50 = true) := ⟨by decide +kernel⟩
lemma row253 : screen (nextPrime 23 0 1175439375 2348510736) 1571 50 = true := tile_row253.h

set_option maxHeartbeats 6400000 in
def tile_row254 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1621 72 = true) := ⟨by decide +kernel⟩
lemma row254 : screen (nextPrime 23 0 1175439375 2348510736) 1621 72 = true := tile_row254.h

set_option maxHeartbeats 6400000 in
def tile_row255 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1693 70 = true) := ⟨by decide +kernel⟩
lemma row255 : screen (nextPrime 23 0 1175439375 2348510736) 1693 70 = true := tile_row255.h

set_option maxHeartbeats 6400000 in
def tile_row256 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1763 98 = true) := ⟨by decide +kernel⟩
lemma row256 : screen (nextPrime 23 0 1175439375 2348510736) 1763 98 = true := tile_row256.h

set_option maxHeartbeats 6400000 in
def tile_row257 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1861 90 = true) := ⟨by decide +kernel⟩
lemma row257 : screen (nextPrime 23 0 1175439375 2348510736) 1861 90 = true := tile_row257.h

set_option maxHeartbeats 6400000 in
def tile_row258 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 1951 126 = true) := ⟨by decide +kernel⟩
lemma row258 : screen (nextPrime 23 0 1175439375 2348510736) 1951 126 = true := tile_row258.h

set_option maxHeartbeats 6400000 in
def tile_row259 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 2077 144 = true) := ⟨by decide +kernel⟩
lemma row259 : screen (nextPrime 23 0 1175439375 2348510736) 2077 144 = true := tile_row259.h

set_option maxHeartbeats 6400000 in
def tile_row260 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 2221 172 = true) := ⟨by decide +kernel⟩
lemma row260 : screen (nextPrime 23 0 1175439375 2348510736) 2221 172 = true := tile_row260.h

set_option maxHeartbeats 6400000 in
def tile_row261 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 2393 314 = true) := ⟨by decide +kernel⟩
lemma row261 : screen (nextPrime 23 0 1175439375 2348510736) 2393 314 = true := tile_row261.h

set_option maxHeartbeats 6400000 in
def tile_row262 : Tile (screen (nextPrime 23 0 1175439375 2348510736) 2707 272 = true) := ⟨by decide +kernel⟩
lemma row262 : screen (nextPrime 23 0 1175439375 2348510736) 2707 272 = true := tile_row262.h

set_option maxHeartbeats 6400000 in
lemma block217 : slots 23 159 1 [] 1175439375 2348510736 = true := by
  rw [slots]
  exact many_cert (L:=2978) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=994) (n:=1826) (window_cat (m:=904) (n:=90) (window_cat (m:=872) (n:=32) (window_cat (m:=854) (n:=18) (window_cat (m:=850) (n:=4) row218 row219) (window_cat (m:=6) (n:=12) row220 (window_cat (m:=2) (n:=10) row221 row222))) (window_cat (m:=18) (n:=14) (window_cat (m:=2) (n:=16) row223 (window_cat (m:=6) (n:=10) row224 row225)) (window_cat (m:=2) (n:=12) row226 (window_cat (m:=10) (n:=2) row227 row228)))) (window_cat (m:=28) (n:=62) (window_cat (m:=10) (n:=18) (window_cat (m:=6) (n:=4) row229 row230) (window_cat (m:=8) (n:=10) row231 (window_cat (m:=6) (n:=4) row232 row233))) (window_cat (m:=18) (n:=44) (window_cat (m:=2) (n:=16) row234 (window_cat (m:=4) (n:=12) row235 row236)) (window_cat (m:=14) (n:=30) row237 (window_cat (m:=24) (n:=6) row238 row239))))) (window_cat (m:=328) (n:=1498) (window_cat (m:=106) (n:=222) (window_cat (m:=40) (n:=66) (window_cat (m:=28) (n:=12) row240 row241) (window_cat (m:=24) (n:=42) row242 (window_cat (m:=14) (n:=28) row243 row244))) (window_cat (m:=98) (n:=124) (window_cat (m:=30) (n:=68) row245 (window_cat (m:=18) (n:=50) row246 row247)) (window_cat (m:=24) (n:=100) row248 (window_cat (m:=52) (n:=48) row249 row250)))) (window_cat (m:=380) (n:=1118) (window_cat (m:=140) (n:=240) (window_cat (m:=42) (n:=98) row251 (window_cat (m:=48) (n:=50) row252 row253)) (window_cat (m:=72) (n:=168) row254 (window_cat (m:=70) (n:=98) row255 row256))) (window_cat (m:=360) (n:=758) (window_cat (m:=90) (n:=270) row257 (window_cat (m:=126) (n:=144) row258 row259)) (window_cat (m:=172) (n:=586) row260 (window_cat (m:=314) (n:=272) row261 row262))))))

set_option maxHeartbeats 6400000 in
def tile_row264 : Tile (screen (nextPrime 23 0 184543981875 368731049544) 159 1100 = true) := ⟨by decide +kernel⟩
lemma row264 : screen (nextPrime 23 0 184543981875 368731049544) 159 1100 = true := tile_row264.h

set_option maxHeartbeats 6400000 in
def tile_row265 : Tile (screen (nextPrime 23 0 184543981875 368731049544) 1259 790 = true) := ⟨by decide +kernel⟩
lemma row265 : screen (nextPrime 23 0 184543981875 368731049544) 1259 790 = true := tile_row265.h

set_option maxHeartbeats 6400000 in
lemma block263 : slots 23 159 1 [] 184543981875 368731049544 = true := by
  rw [slots]
  exact many_cert (L:=2048) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=1100) (n:=790) row264 row265)

set_option maxHeartbeats 6400000 in
lemma block266 : slots 23 159 1 [] 28973405154375 57890789642400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block216 : slots 23 159 1 [(157,1,false)] 7486875 14863992 = true := by
  rw [slots]
  refine next_exp block217 ?_
  refine next_exp block263 ?_
  refine next_exp block266 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row269 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 159 928 = true) := ⟨by decide +kernel⟩
lemma row269 : screen (nextPrime 23 0 12929833125 25835222270) 159 928 = true := tile_row269.h

set_option maxHeartbeats 6400000 in
def tile_row270 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1087 22 = true) := ⟨by decide +kernel⟩
lemma row270 : screen (nextPrime 23 0 12929833125 25835222270) 1087 22 = true := tile_row270.h

set_option maxHeartbeats 6400000 in
def tile_row271 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1109 42 = true) := ⟨by decide +kernel⟩
lemma row271 : screen (nextPrime 23 0 12929833125 25835222270) 1109 42 = true := tile_row271.h

set_option maxHeartbeats 6400000 in
def tile_row272 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1151 36 = true) := ⟨by decide +kernel⟩
lemma row272 : screen (nextPrime 23 0 12929833125 25835222270) 1151 36 = true := tile_row272.h

set_option maxHeartbeats 6400000 in
def tile_row273 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1187 30 = true) := ⟨by decide +kernel⟩
lemma row273 : screen (nextPrime 23 0 12929833125 25835222270) 1187 30 = true := tile_row273.h

set_option maxHeartbeats 6400000 in
def tile_row274 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1217 20 = true) := ⟨by decide +kernel⟩
lemma row274 : screen (nextPrime 23 0 12929833125 25835222270) 1217 20 = true := tile_row274.h

set_option maxHeartbeats 6400000 in
def tile_row275 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1237 40 = true) := ⟨by decide +kernel⟩
lemma row275 : screen (nextPrime 23 0 12929833125 25835222270) 1237 40 = true := tile_row275.h

set_option maxHeartbeats 6400000 in
def tile_row276 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1277 24 = true) := ⟨by decide +kernel⟩
lemma row276 : screen (nextPrime 23 0 12929833125 25835222270) 1277 24 = true := tile_row276.h

set_option maxHeartbeats 6400000 in
def tile_row277 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1301 32 = true) := ⟨by decide +kernel⟩
lemma row277 : screen (nextPrime 23 0 12929833125 25835222270) 1301 32 = true := tile_row277.h

set_option maxHeartbeats 6400000 in
def tile_row278 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1333 40 = true) := ⟨by decide +kernel⟩
lemma row278 : screen (nextPrime 23 0 12929833125 25835222270) 1333 40 = true := tile_row278.h

set_option maxHeartbeats 6400000 in
def tile_row279 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1373 54 = true) := ⟨by decide +kernel⟩
lemma row279 : screen (nextPrime 23 0 12929833125 25835222270) 1373 54 = true := tile_row279.h

set_option maxHeartbeats 6400000 in
def tile_row280 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1427 26 = true) := ⟨by decide +kernel⟩
lemma row280 : screen (nextPrime 23 0 12929833125 25835222270) 1427 26 = true := tile_row280.h

set_option maxHeartbeats 6400000 in
def tile_row281 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1453 34 = true) := ⟨by decide +kernel⟩
lemma row281 : screen (nextPrime 23 0 12929833125 25835222270) 1453 34 = true := tile_row281.h

set_option maxHeartbeats 6400000 in
def tile_row282 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1487 36 = true) := ⟨by decide +kernel⟩
lemma row282 : screen (nextPrime 23 0 12929833125 25835222270) 1487 36 = true := tile_row282.h

set_option maxHeartbeats 6400000 in
def tile_row283 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1523 36 = true) := ⟨by decide +kernel⟩
lemma row283 : screen (nextPrime 23 0 12929833125 25835222270) 1523 36 = true := tile_row283.h

set_option maxHeartbeats 6400000 in
def tile_row284 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1559 48 = true) := ⟨by decide +kernel⟩
lemma row284 : screen (nextPrime 23 0 12929833125 25835222270) 1559 48 = true := tile_row284.h

set_option maxHeartbeats 6400000 in
def tile_row285 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1607 36 = true) := ⟨by decide +kernel⟩
lemma row285 : screen (nextPrime 23 0 12929833125 25835222270) 1607 36 = true := tile_row285.h

set_option maxHeartbeats 6400000 in
def tile_row286 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1643 56 = true) := ⟨by decide +kernel⟩
lemma row286 : screen (nextPrime 23 0 12929833125 25835222270) 1643 56 = true := tile_row286.h

set_option maxHeartbeats 6400000 in
def tile_row287 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1699 60 = true) := ⟨by decide +kernel⟩
lemma row287 : screen (nextPrime 23 0 12929833125 25835222270) 1699 60 = true := tile_row287.h

set_option maxHeartbeats 6400000 in
def tile_row288 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1759 70 = true) := ⟨by decide +kernel⟩
lemma row288 : screen (nextPrime 23 0 12929833125 25835222270) 1759 70 = true := tile_row288.h

set_option maxHeartbeats 6400000 in
def tile_row289 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1829 72 = true) := ⟨by decide +kernel⟩
lemma row289 : screen (nextPrime 23 0 12929833125 25835222270) 1829 72 = true := tile_row289.h

set_option maxHeartbeats 6400000 in
def tile_row290 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1901 92 = true) := ⟨by decide +kernel⟩
lemma row290 : screen (nextPrime 23 0 12929833125 25835222270) 1901 92 = true := tile_row290.h

set_option maxHeartbeats 6400000 in
def tile_row291 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 1993 88 = true) := ⟨by decide +kernel⟩
lemma row291 : screen (nextPrime 23 0 12929833125 25835222270) 1993 88 = true := tile_row291.h

set_option maxHeartbeats 6400000 in
def tile_row292 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 2081 120 = true) := ⟨by decide +kernel⟩
lemma row292 : screen (nextPrime 23 0 12929833125 25835222270) 2081 120 = true := tile_row292.h

set_option maxHeartbeats 6400000 in
def tile_row293 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 2201 108 = true) := ⟨by decide +kernel⟩
lemma row293 : screen (nextPrime 23 0 12929833125 25835222270) 2201 108 = true := tile_row293.h

set_option maxHeartbeats 6400000 in
def tile_row294 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 2309 152 = true) := ⟨by decide +kernel⟩
lemma row294 : screen (nextPrime 23 0 12929833125 25835222270) 2309 152 = true := tile_row294.h

set_option maxHeartbeats 6400000 in
def tile_row295 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 2461 228 = true) := ⟨by decide +kernel⟩
lemma row295 : screen (nextPrime 23 0 12929833125 25835222270) 2461 228 = true := tile_row295.h

set_option maxHeartbeats 6400000 in
def tile_row296 : Tile (screen (nextPrime 23 0 12929833125 25835222270) 2689 485 = true) := ⟨by decide +kernel⟩
lemma row296 : screen (nextPrime 23 0 12929833125 25835222270) 2689 485 = true := tile_row296.h

set_option maxHeartbeats 6400000 in
lemma block268 : slots 23 159 1 [] 12929833125 25835222270 = true := by
  rw [slots]
  exact many_cert (L:=3173) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=1364) (n:=1651) (window_cat (m:=1118) (n:=246) (window_cat (m:=992) (n:=126) (window_cat (m:=928) (n:=64) row269 (window_cat (m:=22) (n:=42) row270 row271)) (window_cat (m:=66) (n:=60) (window_cat (m:=36) (n:=30) row272 row273) (window_cat (m:=20) (n:=40) row274 row275))) (window_cat (m:=96) (n:=150) (window_cat (m:=24) (n:=72) row276 (window_cat (m:=32) (n:=40) row277 row278)) (window_cat (m:=80) (n:=70) (window_cat (m:=54) (n:=26) row279 row280) (window_cat (m:=34) (n:=36) row281 row282)))) (window_cat (m:=378) (n:=1273) (window_cat (m:=120) (n:=258) (window_cat (m:=36) (n:=84) row283 (window_cat (m:=48) (n:=36) row284 row285)) (window_cat (m:=116) (n:=142) (window_cat (m:=56) (n:=60) row286 row287) (window_cat (m:=70) (n:=72) row288 row289))) (window_cat (m:=300) (n:=973) (window_cat (m:=92) (n:=208) row290 (window_cat (m:=88) (n:=120) row291 row292)) (window_cat (m:=260) (n:=713) (window_cat (m:=108) (n:=152) row293 row294) (window_cat (m:=228) (n:=485) row295 row296)))))

set_option maxHeartbeats 6400000 in
lemma block297 : slots 23 159 1 [] 2029983800625 4056293410455 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block267 : slots 23 159 1 [(157,1,false)] 82355625 163514065 = true := by
  rw [slots]
  refine next_exp block268 ?_
  refine next_exp block297 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row300 : Tile (screen (nextPrime 23 0 142228164375 284189049144) 159 1078 = true) := ⟨by decide +kernel⟩
lemma row300 : screen (nextPrime 23 0 142228164375 284189049144) 159 1078 = true := tile_row300.h

set_option maxHeartbeats 6400000 in
def tile_row301 : Tile (screen (nextPrime 23 0 142228164375 284189049144) 1237 250 = true) := ⟨by decide +kernel⟩
lemma row301 : screen (nextPrime 23 0 142228164375 284189049144) 1237 250 = true := tile_row301.h

set_option maxHeartbeats 6400000 in
def tile_row302 : Tile (screen (nextPrime 23 0 142228164375 284189049144) 1487 562 = true) := ⟨by decide +kernel⟩
lemma row302 : screen (nextPrime 23 0 142228164375 284189049144) 1487 562 = true := tile_row302.h

set_option maxHeartbeats 6400000 in
lemma block299 : slots 23 159 1 [] 142228164375 284189049144 = true := by
  rw [slots]
  exact many_cert (L:=2048) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=1078) (n:=812) row300 (window_cat (m:=250) (n:=562) row301 row302))

set_option maxHeartbeats 6400000 in
lemma block303 : slots 23 159 1 [] 22329821806875 44619479380476 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block298 : slots 23 159 1 [(157,1,false)] 905911875 1798664868 = true := by
  rw [slots]
  refine next_exp block299 ?_
  refine next_exp block303 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block304 : slots 23 159 1 [(157,1,false)] 9965030625 19785323701 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block305 : slots 23 159 1 [(157,1,false)] 109615336875 217638570864 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block306 : slots 23 159 1 [(157,1,false)] 1205768705625 2394024289657 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block307 : slots 23 159 1 [(157,1,false)] 13263455761875 26334267196380 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block308 : slots 23 159 1 [(157,1,false)] 145898013380625 289676939170333 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block139 : slots 23 159 1 [(11,2,false),(157,1,false)] 5625 10153 = true := by
  rw [slots]
  refine next_exp block140 ?_
  refine next_exp block216 ?_
  refine next_exp block267 ?_
  refine next_exp block298 ?_
  refine next_exp block304 ?_
  refine next_exp block305 ?_
  refine next_exp block306 ?_
  refine next_exp block307 ?_
  refine next_exp block308 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row312 : Tile (screen (nextPrime 23 0 534290625 1067048892) 159 542 = true) := ⟨by decide +kernel⟩
lemma row312 : screen (nextPrime 23 0 534290625 1067048892) 159 542 = true := tile_row312.h

set_option maxHeartbeats 6400000 in
def tile_row313 : Tile (screen (checkP 23 374537728125 749068322184) 703 30600 = true) := ⟨by decide +kernel⟩
lemma row313 : screen (checkP 23 374537728125 749068322184) 703 30600 = true := tile_row313.h

set_option maxHeartbeats 6400000 in
def tile_row314 : Tile (screen (checkP 23 374537728125 749068322184) 31303 20369 = true) := ⟨by decide +kernel⟩
lemma row314 : screen (checkP 23 374537728125 749068322184) 31303 20369 = true := tile_row314.h

set_option maxHeartbeats 6400000 in
lemma row315 : scan 23 0 703 374537728125 749068322184 = true := by
  exact pair_cert (L:=51671) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30600) (n:=20369) row313 row314)

set_option maxHeartbeats 6400000 in
def tile_row316 : Tile (scan 23 0 703 262550947415625 525097960899876 = true) := ⟨by decide +kernel⟩
lemma row316 : scan 23 0 703 262550947415625 525097960899876 = true := tile_row316.h

set_option maxHeartbeats 6400000 in
lemma row317 : nextPrime 23 0 534290625 1067048892 701 = true := by
  unfold nextPrime
  refine next_exp row315 ?_
  refine next_exp row316 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row318 : screen (nextPrime 23 0 534290625 1067048892) 701 1 = true := by
  exact window_one row317

set_option maxHeartbeats 6400000 in
def tile_row319 : Tile (screen (nextPrime 23 0 534290625 1067048892) 702 7 = true) := ⟨by decide +kernel⟩
lemma row319 : screen (nextPrime 23 0 534290625 1067048892) 702 7 = true := tile_row319.h

set_option maxHeartbeats 6400000 in
def tile_row320 : Tile (screen (checkP 23 378812053125 757604713320) 711 30600 = true) := ⟨by decide +kernel⟩
lemma row320 : screen (checkP 23 378812053125 757604713320) 711 30600 = true := tile_row320.h

set_option maxHeartbeats 6400000 in
def tile_row321 : Tile (screen (checkP 23 378812053125 757604713320) 31311 20069 = true) := ⟨by decide +kernel⟩
lemma row321 : screen (checkP 23 378812053125 757604713320) 31311 20069 = true := tile_row321.h

set_option maxHeartbeats 6400000 in
lemma row322 : scan 23 0 711 378812053125 757604713320 = true := by
  exact pair_cert (L:=51379) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30600) (n:=20069) row320 row321)

set_option maxHeartbeats 6400000 in
def tile_row323 : Tile (scan 23 0 711 268577745665625 537142808792772 = true) := ⟨by decide +kernel⟩
lemma row323 : scan 23 0 711 268577745665625 537142808792772 = true := tile_row323.h

set_option maxHeartbeats 6400000 in
lemma row324 : nextPrime 23 0 534290625 1067048892 709 = true := by
  unfold nextPrime
  refine next_exp row322 ?_
  refine next_exp row323 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row325 : screen (nextPrime 23 0 534290625 1067048892) 709 1 = true := by
  exact window_one row324

set_option maxHeartbeats 6400000 in
def tile_row326 : Tile (screen (nextPrime 23 0 534290625 1067048892) 710 3 = true) := ⟨by decide +kernel⟩
lemma row326 : screen (nextPrime 23 0 534290625 1067048892) 710 3 = true := tile_row326.h

set_option maxHeartbeats 6400000 in
def tile_row327 : Tile (screen (checkP 23 380949215625 761872908888) 715 30600 = true) := ⟨by decide +kernel⟩
lemma row327 : screen (checkP 23 380949215625 761872908888) 715 30600 = true := tile_row327.h

set_option maxHeartbeats 6400000 in
def tile_row328 : Tile (screen (checkP 23 380949215625 761872908888) 31315 19920 = true) := ⟨by decide +kernel⟩
lemma row328 : screen (checkP 23 380949215625 761872908888) 31315 19920 = true := tile_row328.h

set_option maxHeartbeats 6400000 in
lemma row329 : scan 23 0 715 380949215625 761872908888 = true := by
  exact pair_cert (L:=51234) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30600) (n:=19920) row327 row328)

set_option maxHeartbeats 6400000 in
def tile_row330 : Tile (scan 23 0 715 271616790740625 543216451086036 = true) := ⟨by decide +kernel⟩
lemma row330 : scan 23 0 715 271616790740625 543216451086036 = true := tile_row330.h

set_option maxHeartbeats 6400000 in
lemma row331 : nextPrime 23 0 534290625 1067048892 713 = true := by
  unfold nextPrime
  refine next_exp row329 ?_
  refine next_exp row330 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row332 : screen (nextPrime 23 0 534290625 1067048892) 713 1 = true := by
  exact window_one row331

set_option maxHeartbeats 6400000 in
def tile_row333 : Tile (screen (nextPrime 23 0 534290625 1067048892) 714 5 = true) := ⟨by decide +kernel⟩
lemma row333 : screen (nextPrime 23 0 534290625 1067048892) 714 5 = true := tile_row333.h

set_option maxHeartbeats 6400000 in
def tile_row334 : Tile (screen (checkP 23 384154959375 768275202240) 721 30600 = true) := ⟨by decide +kernel⟩
lemma row334 : screen (checkP 23 384154959375 768275202240) 721 30600 = true := tile_row334.h

set_option maxHeartbeats 6400000 in
def tile_row335 : Tile (screen (checkP 23 384154959375 768275202240) 31321 12940 = true) := ⟨by decide +kernel⟩
lemma row335 : screen (checkP 23 384154959375 768275202240) 31321 12940 = true := tile_row335.h

set_option maxHeartbeats 6400000 in
lemma row336 : scan 23 0 721 384154959375 768275202240 = true := by
  exact pair_cert (L:=44260) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=30600) (n:=12940) row334 row335)

set_option maxHeartbeats 6400000 in
def tile_row337 : Tile (scan 23 0 721 276207415790625 552390937459452 = true) := ⟨by decide +kernel⟩
lemma row337 : scan 23 0 721 276207415790625 552390937459452 = true := tile_row337.h

set_option maxHeartbeats 6400000 in
lemma row338 : nextPrime 23 0 534290625 1067048892 719 = true := by
  unfold nextPrime
  refine next_exp row336 ?_
  refine next_exp row337 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma row339 : screen (nextPrime 23 0 534290625 1067048892) 719 1 = true := by
  exact window_one row338

set_option maxHeartbeats 6400000 in
def tile_row340 : Tile (screen (nextPrime 23 0 534290625 1067048892) 720 13 = true) := ⟨by decide +kernel⟩
lemma row340 : screen (nextPrime 23 0 534290625 1067048892) 720 13 = true := tile_row340.h

set_option maxHeartbeats 6400000 in
def tile_row341 : Tile (screen (nextPrime 23 0 534290625 1067048892) 733 6 = true) := ⟨by decide +kernel⟩
lemma row341 : screen (nextPrime 23 0 534290625 1067048892) 733 6 = true := tile_row341.h

set_option maxHeartbeats 6400000 in
def tile_row342 : Tile (screen (nextPrime 23 0 534290625 1067048892) 739 4 = true) := ⟨by decide +kernel⟩
lemma row342 : screen (nextPrime 23 0 534290625 1067048892) 739 4 = true := tile_row342.h

set_option maxHeartbeats 6400000 in
def tile_row343 : Tile (screen (nextPrime 23 0 534290625 1067048892) 743 8 = true) := ⟨by decide +kernel⟩
lemma row343 : screen (nextPrime 23 0 534290625 1067048892) 743 8 = true := tile_row343.h

set_option maxHeartbeats 6400000 in
def tile_row344 : Tile (screen (nextPrime 23 0 534290625 1067048892) 751 10 = true) := ⟨by decide +kernel⟩
lemma row344 : screen (nextPrime 23 0 534290625 1067048892) 751 10 = true := tile_row344.h

set_option maxHeartbeats 6400000 in
def tile_row345 : Tile (screen (nextPrime 23 0 534290625 1067048892) 761 12 = true) := ⟨by decide +kernel⟩
lemma row345 : screen (nextPrime 23 0 534290625 1067048892) 761 12 = true := tile_row345.h

set_option maxHeartbeats 6400000 in
def tile_row346 : Tile (screen (nextPrime 23 0 534290625 1067048892) 773 36 = true) := ⟨by decide +kernel⟩
lemma row346 : screen (nextPrime 23 0 534290625 1067048892) 773 36 = true := tile_row346.h

set_option maxHeartbeats 6400000 in
def tile_row347 : Tile (screen (nextPrime 23 0 534290625 1067048892) 809 14 = true) := ⟨by decide +kernel⟩
lemma row347 : screen (nextPrime 23 0 534290625 1067048892) 809 14 = true := tile_row347.h

set_option maxHeartbeats 6400000 in
def tile_row348 : Tile (screen (nextPrime 23 0 534290625 1067048892) 823 18 = true) := ⟨by decide +kernel⟩
lemma row348 : screen (nextPrime 23 0 534290625 1067048892) 823 18 = true := tile_row348.h

set_option maxHeartbeats 6400000 in
def tile_row349 : Tile (screen (nextPrime 23 0 534290625 1067048892) 841 18 = true) := ⟨by decide +kernel⟩
lemma row349 : screen (nextPrime 23 0 534290625 1067048892) 841 18 = true := tile_row349.h

set_option maxHeartbeats 6400000 in
def tile_row350 : Tile (screen (nextPrime 23 0 534290625 1067048892) 859 28 = true) := ⟨by decide +kernel⟩
lemma row350 : screen (nextPrime 23 0 534290625 1067048892) 859 28 = true := tile_row350.h

set_option maxHeartbeats 6400000 in
def tile_row351 : Tile (screen (nextPrime 23 0 534290625 1067048892) 887 50 = true) := ⟨by decide +kernel⟩
lemma row351 : screen (nextPrime 23 0 534290625 1067048892) 887 50 = true := tile_row351.h

set_option maxHeartbeats 6400000 in
def tile_row352 : Tile (screen (nextPrime 23 0 534290625 1067048892) 937 34 = true) := ⟨by decide +kernel⟩
lemma row352 : screen (nextPrime 23 0 534290625 1067048892) 937 34 = true := tile_row352.h

set_option maxHeartbeats 6400000 in
def tile_row353 : Tile (screen (nextPrime 23 0 534290625 1067048892) 971 50 = true) := ⟨by decide +kernel⟩
lemma row353 : screen (nextPrime 23 0 534290625 1067048892) 971 50 = true := tile_row353.h

set_option maxHeartbeats 6400000 in
def tile_row354 : Tile (screen (nextPrime 23 0 534290625 1067048892) 1021 66 = true) := ⟨by decide +kernel⟩
lemma row354 : screen (nextPrime 23 0 534290625 1067048892) 1021 66 = true := tile_row354.h

set_option maxHeartbeats 6400000 in
def tile_row355 : Tile (screen (nextPrime 23 0 534290625 1067048892) 1087 94 = true) := ⟨by decide +kernel⟩
lemma row355 : screen (nextPrime 23 0 534290625 1067048892) 1087 94 = true := tile_row355.h

set_option maxHeartbeats 6400000 in
def tile_row356 : Tile (screen (nextPrime 23 0 534290625 1067048892) 1181 108 = true) := ⟨by decide +kernel⟩
lemma row356 : screen (nextPrime 23 0 534290625 1067048892) 1181 108 = true := tile_row356.h

set_option maxHeartbeats 6400000 in
def tile_row357 : Tile (screen (nextPrime 23 0 534290625 1067048892) 1289 158 = true) := ⟨by decide +kernel⟩
lemma row357 : screen (nextPrime 23 0 534290625 1067048892) 1289 158 = true := tile_row357.h

set_option maxHeartbeats 6400000 in
def tile_row358 : Tile (screen (nextPrime 23 0 534290625 1067048892) 1447 210 = true) := ⟨by decide +kernel⟩
lemma row358 : screen (nextPrime 23 0 534290625 1067048892) 1447 210 = true := tile_row358.h

set_option maxHeartbeats 6400000 in
def tile_row359 : Tile (screen (nextPrime 23 0 534290625 1067048892) 1657 436 = true) := ⟨by decide +kernel⟩
lemma row359 : screen (nextPrime 23 0 534290625 1067048892) 1657 436 = true := tile_row359.h

set_option maxHeartbeats 6400000 in
lemma block311 : slots 23 159 1 [] 534290625 1067048892 = true := by
  rw [slots]
  exact many_cert (L:=2092) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=614) (n:=1320) (window_cat (m:=560) (n:=54) (window_cat (m:=550) (n:=10) (window_cat (m:=542) (n:=8) row312 (window_cat (m:=1) (n:=7) row318 row319)) (window_cat (m:=4) (n:=6) (window_cat (m:=1) (n:=3) row325 row326) (window_cat (m:=1) (n:=5) row332 row333))) (window_cat (m:=20) (n:=34) (window_cat (m:=1) (n:=19) row339 (window_cat (m:=13) (n:=6) row340 row341)) (window_cat (m:=12) (n:=22) (window_cat (m:=4) (n:=8) row342 row343) (window_cat (m:=10) (n:=12) row344 row345)))) (window_cat (m:=198) (n:=1122) (window_cat (m:=68) (n:=130) (window_cat (m:=36) (n:=32) row346 (window_cat (m:=14) (n:=18) row347 row348)) (window_cat (m:=46) (n:=84) (window_cat (m:=18) (n:=28) row349 row350) (window_cat (m:=50) (n:=34) row351 row352))) (window_cat (m:=210) (n:=912) (window_cat (m:=50) (n:=160) row353 (window_cat (m:=66) (n:=94) row354 row355)) (window_cat (m:=266) (n:=646) (window_cat (m:=108) (n:=158) row356 row357) (window_cat (m:=210) (n:=436) row358 row359)))))

set_option maxHeartbeats 6400000 in
def tile_row361 : Tile (screen (nextPrime 23 0 83883628125 167533429518) 159 638 = true) := ⟨by decide +kernel⟩
lemma row361 : screen (nextPrime 23 0 83883628125 167533429518) 159 638 = true := tile_row361.h

set_option maxHeartbeats 6400000 in
def tile_row362 : Tile (screen (nextPrime 23 0 83883628125 167533429518) 797 66 = true) := ⟨by decide +kernel⟩
lemma row362 : screen (nextPrime 23 0 83883628125 167533429518) 797 66 = true := tile_row362.h

set_option maxHeartbeats 6400000 in
def tile_row363 : Tile (screen (nextPrime 23 0 83883628125 167533429518) 863 90 = true) := ⟨by decide +kernel⟩
lemma row363 : screen (nextPrime 23 0 83883628125 167533429518) 863 90 = true := tile_row363.h

set_option maxHeartbeats 6400000 in
def tile_row364 : Tile (screen (nextPrime 23 0 83883628125 167533429518) 953 86 = true) := ⟨by decide +kernel⟩
lemma row364 : screen (nextPrime 23 0 83883628125 167533429518) 953 86 = true := tile_row364.h

set_option maxHeartbeats 6400000 in
def tile_row365 : Tile (screen (nextPrime 23 0 83883628125 167533429518) 1039 108 = true) := ⟨by decide +kernel⟩
lemma row365 : screen (nextPrime 23 0 83883628125 167533429518) 1039 108 = true := tile_row365.h

set_option maxHeartbeats 6400000 in
def tile_row366 : Tile (screen (nextPrime 23 0 83883628125 167533429518) 1147 112 = true) := ⟨by decide +kernel⟩
lemma row366 : screen (nextPrime 23 0 83883628125 167533429518) 1147 112 = true := tile_row366.h

set_option maxHeartbeats 6400000 in
def tile_row367 : Tile (screen (nextPrime 23 0 83883628125 167533429518) 1259 140 = true) := ⟨by decide +kernel⟩
lemma row367 : screen (nextPrime 23 0 83883628125 167533429518) 1259 140 = true := tile_row367.h

set_option maxHeartbeats 6400000 in
def tile_row368 : Tile (screen (nextPrime 23 0 83883628125 167533429518) 1399 160 = true) := ⟨by decide +kernel⟩
lemma row368 : screen (nextPrime 23 0 83883628125 167533429518) 1399 160 = true := tile_row368.h

set_option maxHeartbeats 6400000 in
def tile_row369 : Tile (screen (nextPrime 23 0 83883628125 167533429518) 1559 270 = true) := ⟨by decide +kernel⟩
lemma row369 : screen (nextPrime 23 0 83883628125 167533429518) 1559 270 = true := tile_row369.h

set_option maxHeartbeats 6400000 in
def tile_row370 : Tile (screen (nextPrime 23 0 83883628125 167533429518) 1829 324 = true) := ⟨by decide +kernel⟩
lemma row370 : screen (nextPrime 23 0 83883628125 167533429518) 1829 324 = true := tile_row370.h

set_option maxHeartbeats 6400000 in
lemma block360 : slots 23 159 1 [] 83883628125 167533429518 = true := by
  rw [slots]
  exact many_cert (L:=2152) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=988) (n:=1006) (window_cat (m:=704) (n:=284) (window_cat (m:=638) (n:=66) row361 row362) (window_cat (m:=90) (n:=194) row363 (window_cat (m:=86) (n:=108) row364 row365))) (window_cat (m:=252) (n:=754) (window_cat (m:=112) (n:=140) row366 row367) (window_cat (m:=160) (n:=594) row368 (window_cat (m:=270) (n:=324) row369 row370))))

set_option maxHeartbeats 6400000 in
lemma block371 : slots 23 159 1 [] 13169729615625 26302755187800 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block310 : slots 23 159 1 [(157,1,false)] 3403125 6753474 = true := by
  rw [slots]
  refine next_exp block311 ?_
  refine next_exp block360 ?_
  refine next_exp block371 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row374 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 159 1204 = true) := ⟨by decide +kernel⟩
lemma row374 : screen (nextPrime 23 0 5877196875 11745560736) 159 1204 = true := tile_row374.h

set_option maxHeartbeats 6400000 in
def tile_row375 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1363 10 = true) := ⟨by decide +kernel⟩
lemma row375 : screen (nextPrime 23 0 5877196875 11745560736) 1363 10 = true := tile_row375.h

set_option maxHeartbeats 6400000 in
def tile_row376 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1373 36 = true) := ⟨by decide +kernel⟩
lemma row376 : screen (nextPrime 23 0 5877196875 11745560736) 1373 36 = true := tile_row376.h

set_option maxHeartbeats 6400000 in
def tile_row377 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1409 24 = true) := ⟨by decide +kernel⟩
lemma row377 : screen (nextPrime 23 0 5877196875 11745560736) 1409 24 = true := tile_row377.h

set_option maxHeartbeats 6400000 in
def tile_row378 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1433 20 = true) := ⟨by decide +kernel⟩
lemma row378 : screen (nextPrime 23 0 5877196875 11745560736) 1433 20 = true := tile_row378.h

set_option maxHeartbeats 6400000 in
def tile_row379 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1453 28 = true) := ⟨by decide +kernel⟩
lemma row379 : screen (nextPrime 23 0 5877196875 11745560736) 1453 28 = true := tile_row379.h

set_option maxHeartbeats 6400000 in
def tile_row380 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1481 12 = true) := ⟨by decide +kernel⟩
lemma row380 : screen (nextPrime 23 0 5877196875 11745560736) 1481 12 = true := tile_row380.h

set_option maxHeartbeats 6400000 in
def tile_row381 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1493 30 = true) := ⟨by decide +kernel⟩
lemma row381 : screen (nextPrime 23 0 5877196875 11745560736) 1493 30 = true := tile_row381.h

set_option maxHeartbeats 6400000 in
def tile_row382 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1523 20 = true) := ⟨by decide +kernel⟩
lemma row382 : screen (nextPrime 23 0 5877196875 11745560736) 1523 20 = true := tile_row382.h

set_option maxHeartbeats 6400000 in
def tile_row383 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1543 24 = true) := ⟨by decide +kernel⟩
lemma row383 : screen (nextPrime 23 0 5877196875 11745560736) 1543 24 = true := tile_row383.h

set_option maxHeartbeats 6400000 in
def tile_row384 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1567 24 = true) := ⟨by decide +kernel⟩
lemma row384 : screen (nextPrime 23 0 5877196875 11745560736) 1567 24 = true := tile_row384.h

set_option maxHeartbeats 6400000 in
def tile_row385 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1591 18 = true) := ⟨by decide +kernel⟩
lemma row385 : screen (nextPrime 23 0 5877196875 11745560736) 1591 18 = true := tile_row385.h

set_option maxHeartbeats 6400000 in
def tile_row386 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1609 18 = true) := ⟨by decide +kernel⟩
lemma row386 : screen (nextPrime 23 0 5877196875 11745560736) 1609 18 = true := tile_row386.h

set_option maxHeartbeats 6400000 in
def tile_row387 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1627 30 = true) := ⟨by decide +kernel⟩
lemma row387 : screen (nextPrime 23 0 5877196875 11745560736) 1627 30 = true := tile_row387.h

set_option maxHeartbeats 6400000 in
def tile_row388 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1657 22 = true) := ⟨by decide +kernel⟩
lemma row388 : screen (nextPrime 23 0 5877196875 11745560736) 1657 22 = true := tile_row388.h

set_option maxHeartbeats 6400000 in
def tile_row389 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1679 20 = true) := ⟨by decide +kernel⟩
lemma row389 : screen (nextPrime 23 0 5877196875 11745560736) 1679 20 = true := tile_row389.h

set_option maxHeartbeats 6400000 in
def tile_row390 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1699 24 = true) := ⟨by decide +kernel⟩
lemma row390 : screen (nextPrime 23 0 5877196875 11745560736) 1699 24 = true := tile_row390.h

set_option maxHeartbeats 6400000 in
def tile_row391 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1723 24 = true) := ⟨by decide +kernel⟩
lemma row391 : screen (nextPrime 23 0 5877196875 11745560736) 1723 24 = true := tile_row391.h

set_option maxHeartbeats 6400000 in
def tile_row392 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1747 22 = true) := ⟨by decide +kernel⟩
lemma row392 : screen (nextPrime 23 0 5877196875 11745560736) 1747 22 = true := tile_row392.h

set_option maxHeartbeats 6400000 in
def tile_row393 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1769 20 = true) := ⟨by decide +kernel⟩
lemma row393 : screen (nextPrime 23 0 5877196875 11745560736) 1769 20 = true := tile_row393.h

set_option maxHeartbeats 6400000 in
def tile_row394 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1789 34 = true) := ⟨by decide +kernel⟩
lemma row394 : screen (nextPrime 23 0 5877196875 11745560736) 1789 34 = true := tile_row394.h

set_option maxHeartbeats 6400000 in
def tile_row395 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1823 38 = true) := ⟨by decide +kernel⟩
lemma row395 : screen (nextPrime 23 0 5877196875 11745560736) 1823 38 = true := tile_row395.h

set_option maxHeartbeats 6400000 in
def tile_row396 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1861 18 = true) := ⟨by decide +kernel⟩
lemma row396 : screen (nextPrime 23 0 5877196875 11745560736) 1861 18 = true := tile_row396.h

set_option maxHeartbeats 6400000 in
def tile_row397 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1879 30 = true) := ⟨by decide +kernel⟩
lemma row397 : screen (nextPrime 23 0 5877196875 11745560736) 1879 30 = true := tile_row397.h

set_option maxHeartbeats 6400000 in
def tile_row398 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1909 34 = true) := ⟨by decide +kernel⟩
lemma row398 : screen (nextPrime 23 0 5877196875 11745560736) 1909 34 = true := tile_row398.h

set_option maxHeartbeats 6400000 in
def tile_row399 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1943 44 = true) := ⟨by decide +kernel⟩
lemma row399 : screen (nextPrime 23 0 5877196875 11745560736) 1943 44 = true := tile_row399.h

set_option maxHeartbeats 6400000 in
def tile_row400 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 1987 30 = true) := ⟨by decide +kernel⟩
lemma row400 : screen (nextPrime 23 0 5877196875 11745560736) 1987 30 = true := tile_row400.h

set_option maxHeartbeats 6400000 in
def tile_row401 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 2017 36 = true) := ⟨by decide +kernel⟩
lemma row401 : screen (nextPrime 23 0 5877196875 11745560736) 2017 36 = true := tile_row401.h

set_option maxHeartbeats 6400000 in
def tile_row402 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 2053 34 = true) := ⟨by decide +kernel⟩
lemma row402 : screen (nextPrime 23 0 5877196875 11745560736) 2053 34 = true := tile_row402.h

set_option maxHeartbeats 6400000 in
def tile_row403 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 2087 44 = true) := ⟨by decide +kernel⟩
lemma row403 : screen (nextPrime 23 0 5877196875 11745560736) 2087 44 = true := tile_row403.h

set_option maxHeartbeats 6400000 in
def tile_row404 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 2131 52 = true) := ⟨by decide +kernel⟩
lemma row404 : screen (nextPrime 23 0 5877196875 11745560736) 2131 52 = true := tile_row404.h

set_option maxHeartbeats 6400000 in
def tile_row405 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 2183 54 = true) := ⟨by decide +kernel⟩
lemma row405 : screen (nextPrime 23 0 5877196875 11745560736) 2183 54 = true := tile_row405.h

set_option maxHeartbeats 6400000 in
def tile_row406 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 2237 42 = true) := ⟨by decide +kernel⟩
lemma row406 : screen (nextPrime 23 0 5877196875 11745560736) 2237 42 = true := tile_row406.h

set_option maxHeartbeats 6400000 in
def tile_row407 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 2279 54 = true) := ⟨by decide +kernel⟩
lemma row407 : screen (nextPrime 23 0 5877196875 11745560736) 2279 54 = true := tile_row407.h

set_option maxHeartbeats 6400000 in
def tile_row408 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 2333 50 = true) := ⟨by decide +kernel⟩
lemma row408 : screen (nextPrime 23 0 5877196875 11745560736) 2333 50 = true := tile_row408.h

set_option maxHeartbeats 6400000 in
def tile_row409 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 2383 64 = true) := ⟨by decide +kernel⟩
lemma row409 : screen (nextPrime 23 0 5877196875 11745560736) 2383 64 = true := tile_row409.h

set_option maxHeartbeats 6400000 in
def tile_row410 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 2447 60 = true) := ⟨by decide +kernel⟩
lemma row410 : screen (nextPrime 23 0 5877196875 11745560736) 2447 60 = true := tile_row410.h

set_option maxHeartbeats 6400000 in
def tile_row411 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 2507 84 = true) := ⟨by decide +kernel⟩
lemma row411 : screen (nextPrime 23 0 5877196875 11745560736) 2507 84 = true := tile_row411.h

set_option maxHeartbeats 6400000 in
def tile_row412 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 2591 86 = true) := ⟨by decide +kernel⟩
lemma row412 : screen (nextPrime 23 0 5877196875 11745560736) 2591 86 = true := tile_row412.h

set_option maxHeartbeats 6400000 in
def tile_row413 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 2677 72 = true) := ⟨by decide +kernel⟩
lemma row413 : screen (nextPrime 23 0 5877196875 11745560736) 2677 72 = true := tile_row413.h

set_option maxHeartbeats 6400000 in
def tile_row414 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 2749 94 = true) := ⟨by decide +kernel⟩
lemma row414 : screen (nextPrime 23 0 5877196875 11745560736) 2749 94 = true := tile_row414.h

set_option maxHeartbeats 6400000 in
def tile_row415 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 2843 114 = true) := ⟨by decide +kernel⟩
lemma row415 : screen (nextPrime 23 0 5877196875 11745560736) 2843 114 = true := tile_row415.h

set_option maxHeartbeats 6400000 in
def tile_row416 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 2957 132 = true) := ⟨by decide +kernel⟩
lemma row416 : screen (nextPrime 23 0 5877196875 11745560736) 2957 132 = true := tile_row416.h

set_option maxHeartbeats 6400000 in
def tile_row417 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 3089 162 = true) := ⟨by decide +kernel⟩
lemma row417 : screen (nextPrime 23 0 5877196875 11745560736) 3089 162 = true := tile_row417.h

set_option maxHeartbeats 6400000 in
def tile_row418 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 3251 210 = true) := ⟨by decide +kernel⟩
lemma row418 : screen (nextPrime 23 0 5877196875 11745560736) 3251 210 = true := tile_row418.h

set_option maxHeartbeats 6400000 in
def tile_row419 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 3461 380 = true) := ⟨by decide +kernel⟩
lemma row419 : screen (nextPrime 23 0 5877196875 11745560736) 3461 380 = true := tile_row419.h

set_option maxHeartbeats 6400000 in
def tile_row420 : Tile (screen (nextPrime 23 0 5877196875 11745560736) 3841 152 = true) := ⟨by decide +kernel⟩
lemma row420 : screen (nextPrime 23 0 5877196875 11745560736) 3841 152 = true := tile_row420.h

set_option maxHeartbeats 6400000 in
lemma block373 : slots 23 159 1 [] 5877196875 11745560736 = true := by
  rw [slots]
  exact many_cert (L:=3992) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=1720) (n:=2114) (window_cat (m:=1432) (n:=288) (window_cat (m:=1294) (n:=138) (window_cat (m:=1214) (n:=80) (window_cat (m:=1204) (n:=10) row374 row375) (window_cat (m:=36) (n:=44) row376 (window_cat (m:=24) (n:=20) row377 row378))) (window_cat (m:=70) (n:=68) (window_cat (m:=28) (n:=42) row379 (window_cat (m:=12) (n:=30) row380 row381)) (window_cat (m:=20) (n:=48) row382 (window_cat (m:=24) (n:=24) row383 row384)))) (window_cat (m:=132) (n:=156) (window_cat (m:=66) (n:=66) (window_cat (m:=18) (n:=48) row385 (window_cat (m:=18) (n:=30) row386 row387)) (window_cat (m:=22) (n:=44) row388 (window_cat (m:=20) (n:=24) row389 row390))) (window_cat (m:=66) (n:=90) (window_cat (m:=24) (n:=42) row391 (window_cat (m:=22) (n:=20) row392 row393)) (window_cat (m:=34) (n:=56) row394 (window_cat (m:=38) (n:=18) row395 row396))))) (window_cat (m:=504) (n:=1610) (window_cat (m:=208) (n:=296) (window_cat (m:=108) (n:=100) (window_cat (m:=30) (n:=78) row397 (window_cat (m:=34) (n:=44) row398 row399)) (window_cat (m:=30) (n:=70) row400 (window_cat (m:=36) (n:=34) row401 row402))) (window_cat (m:=150) (n:=146) (window_cat (m:=44) (n:=106) row403 (window_cat (m:=52) (n:=54) row404 row405)) (window_cat (m:=42) (n:=104) row406 (window_cat (m:=54) (n:=50) row407 row408)))) (window_cat (m:=460) (n:=1150) (window_cat (m:=208) (n:=252) (window_cat (m:=64) (n:=144) row409 (window_cat (m:=60) (n:=84) row410 row411)) (window_cat (m:=86) (n:=166) row412 (window_cat (m:=72) (n:=94) row413 row414))) (window_cat (m:=408) (n:=742) (window_cat (m:=114) (n:=294) row415 (window_cat (m:=132) (n:=162) row416 row417)) (window_cat (m:=210) (n:=532) row418 (window_cat (m:=380) (n:=152) row419 row420))))))

set_option maxHeartbeats 6400000 in
lemma block421 : slots 23 159 1 [] 922719909375 1844127374544 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block422 : slots 23 159 1 [] 144867025771875 289528072142400 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block372 : slots 23 159 1 [(157,1,false)] 37434375 74338992 = true := by
  rw [slots]
  refine next_exp block373 ?_
  refine next_exp block421 ?_
  refine next_exp block422 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row425 : Tile (screen (nextPrime 23 0 64649165625 129209191020) 159 1412 = true) := ⟨by decide +kernel⟩
lemma row425 : screen (nextPrime 23 0 64649165625 129209191020) 159 1412 = true := tile_row425.h

set_option maxHeartbeats 6400000 in
def tile_row426 : Tile (screen (nextPrime 23 0 64649165625 129209191020) 1571 150 = true) := ⟨by decide +kernel⟩
lemma row426 : screen (nextPrime 23 0 64649165625 129209191020) 1571 150 = true := tile_row426.h

set_option maxHeartbeats 6400000 in
def tile_row427 : Tile (screen (nextPrime 23 0 64649165625 129209191020) 1721 206 = true) := ⟨by decide +kernel⟩
lemma row427 : screen (nextPrime 23 0 64649165625 129209191020) 1721 206 = true := tile_row427.h

set_option maxHeartbeats 6400000 in
def tile_row428 : Tile (screen (nextPrime 23 0 64649165625 129209191020) 1927 354 = true) := ⟨by decide +kernel⟩
lemma row428 : screen (nextPrime 23 0 64649165625 129209191020) 1927 354 = true := tile_row428.h

set_option maxHeartbeats 6400000 in
def tile_row429 : Tile (screen (nextPrime 23 0 64649165625 129209191020) 2281 1816 = true) := ⟨by decide +kernel⟩
lemma row429 : screen (nextPrime 23 0 64649165625 129209191020) 2281 1816 = true := tile_row429.h

set_option maxHeartbeats 6400000 in
lemma block424 : slots 23 159 1 [] 64649165625 129209191020 = true := by
  rw [slots]
  exact many_cert (L:=4096) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=1562) (n:=2376) (window_cat (m:=1412) (n:=150) row425 row426) (window_cat (m:=206) (n:=2170) row427 (window_cat (m:=354) (n:=1816) row428 row429)))

set_option maxHeartbeats 6400000 in
lemma block430 : slots 23 159 1 [] 10149919003125 20286660769830 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block423 : slots 23 159 1 [(157,1,false)] 411778125 817779690 = true := by
  rw [slots]
  refine next_exp block424 ?_
  refine next_exp block430 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block431 : slots 23 159 1 [(157,1,false)] 4529559375 8995627368 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block432 : slots 23 159 1 [(157,1,false)] 49825153125 98951951826 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block433 : slots 23 159 1 [(157,1,false)] 548076684375 1088471520864 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block434 : slots 23 159 1 [(157,1,false)] 6028843528125 11973186780282 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block435 : slots 23 159 1 [(157,1,false)] 66317278809375 131705054633880 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block309 : slots 23 159 1 [(11,2,false),(157,1,false)] 28125 50778 = true := by
  rw [slots]
  refine next_exp block310 ?_
  refine next_exp block372 ?_
  refine next_exp block423 ?_
  refine next_exp block431 ?_
  refine next_exp block432 ?_
  refine next_exp block433 ?_
  refine next_exp block434 ?_
  refine next_exp block435 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row439 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 159 574 = true) := ⟨by decide +kernel⟩
lemma row439 : screen (nextPrime 23 0 2671453125 5335517642) 159 574 = true := tile_row439.h

set_option maxHeartbeats 6400000 in
def tile_row440 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 733 6 = true) := ⟨by decide +kernel⟩
lemma row440 : screen (nextPrime 23 0 2671453125 5335517642) 733 6 = true := tile_row440.h

set_option maxHeartbeats 6400000 in
def tile_row441 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 739 4 = true) := ⟨by decide +kernel⟩
lemma row441 : screen (nextPrime 23 0 2671453125 5335517642) 739 4 = true := tile_row441.h

set_option maxHeartbeats 6400000 in
def tile_row442 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 743 8 = true) := ⟨by decide +kernel⟩
lemma row442 : screen (nextPrime 23 0 2671453125 5335517642) 743 8 = true := tile_row442.h

set_option maxHeartbeats 6400000 in
def tile_row443 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 751 6 = true) := ⟨by decide +kernel⟩
lemma row443 : screen (nextPrime 23 0 2671453125 5335517642) 751 6 = true := tile_row443.h

set_option maxHeartbeats 6400000 in
def tile_row444 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 757 4 = true) := ⟨by decide +kernel⟩
lemma row444 : screen (nextPrime 23 0 2671453125 5335517642) 757 4 = true := tile_row444.h

set_option maxHeartbeats 6400000 in
def tile_row445 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 761 8 = true) := ⟨by decide +kernel⟩
lemma row445 : screen (nextPrime 23 0 2671453125 5335517642) 761 8 = true := tile_row445.h

set_option maxHeartbeats 6400000 in
def tile_row446 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 769 4 = true) := ⟨by decide +kernel⟩
lemma row446 : screen (nextPrime 23 0 2671453125 5335517642) 769 4 = true := tile_row446.h

set_option maxHeartbeats 6400000 in
def tile_row447 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 773 24 = true) := ⟨by decide +kernel⟩
lemma row447 : screen (nextPrime 23 0 2671453125 5335517642) 773 24 = true := tile_row447.h

set_option maxHeartbeats 6400000 in
def tile_row448 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 797 14 = true) := ⟨by decide +kernel⟩
lemma row448 : screen (nextPrime 23 0 2671453125 5335517642) 797 14 = true := tile_row448.h

set_option maxHeartbeats 6400000 in
def tile_row449 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 811 16 = true) := ⟨by decide +kernel⟩
lemma row449 : screen (nextPrime 23 0 2671453125 5335517642) 811 16 = true := tile_row449.h

set_option maxHeartbeats 6400000 in
def tile_row450 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 827 14 = true) := ⟨by decide +kernel⟩
lemma row450 : screen (nextPrime 23 0 2671453125 5335517642) 827 14 = true := tile_row450.h

set_option maxHeartbeats 6400000 in
def tile_row451 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 841 18 = true) := ⟨by decide +kernel⟩
lemma row451 : screen (nextPrime 23 0 2671453125 5335517642) 841 18 = true := tile_row451.h

set_option maxHeartbeats 6400000 in
def tile_row452 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 859 28 = true) := ⟨by decide +kernel⟩
lemma row452 : screen (nextPrime 23 0 2671453125 5335517642) 859 28 = true := tile_row452.h

set_option maxHeartbeats 6400000 in
def tile_row453 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 887 50 = true) := ⟨by decide +kernel⟩
lemma row453 : screen (nextPrime 23 0 2671453125 5335517642) 887 50 = true := tile_row453.h

set_option maxHeartbeats 6400000 in
def tile_row454 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 937 34 = true) := ⟨by decide +kernel⟩
lemma row454 : screen (nextPrime 23 0 2671453125 5335517642) 937 34 = true := tile_row454.h

set_option maxHeartbeats 6400000 in
def tile_row455 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 971 50 = true) := ⟨by decide +kernel⟩
lemma row455 : screen (nextPrime 23 0 2671453125 5335517642) 971 50 = true := tile_row455.h

set_option maxHeartbeats 6400000 in
def tile_row456 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 1021 60 = true) := ⟨by decide +kernel⟩
lemma row456 : screen (nextPrime 23 0 2671453125 5335517642) 1021 60 = true := tile_row456.h

set_option maxHeartbeats 6400000 in
def tile_row457 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 1081 72 = true) := ⟨by decide +kernel⟩
lemma row457 : screen (nextPrime 23 0 2671453125 5335517642) 1081 72 = true := tile_row457.h

set_option maxHeartbeats 6400000 in
def tile_row458 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 1153 94 = true) := ⟨by decide +kernel⟩
lemma row458 : screen (nextPrime 23 0 2671453125 5335517642) 1153 94 = true := tile_row458.h

set_option maxHeartbeats 6400000 in
def tile_row459 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 1247 116 = true) := ⟨by decide +kernel⟩
lemma row459 : screen (nextPrime 23 0 2671453125 5335517642) 1247 116 = true := tile_row459.h

set_option maxHeartbeats 6400000 in
def tile_row460 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 1363 154 = true) := ⟨by decide +kernel⟩
lemma row460 : screen (nextPrime 23 0 2671453125 5335517642) 1363 154 = true := tile_row460.h

set_option maxHeartbeats 6400000 in
def tile_row461 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 1517 216 = true) := ⟨by decide +kernel⟩
lemma row461 : screen (nextPrime 23 0 2671453125 5335517642) 1517 216 = true := tile_row461.h

set_option maxHeartbeats 6400000 in
def tile_row462 : Tile (screen (nextPrime 23 0 2671453125 5335517642) 1733 437 = true) := ⟨by decide +kernel⟩
lemma row462 : screen (nextPrime 23 0 2671453125 5335517642) 1733 437 = true := tile_row462.h

set_option maxHeartbeats 6400000 in
lemma block438 : slots 23 159 1 [] 2671453125 5335517642 = true := by
  rw [slots]
  exact many_cert (L:=2169) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=682) (n:=1329) (window_cat (m:=602) (n:=80) (window_cat (m:=584) (n:=18) (window_cat (m:=574) (n:=10) row439 (window_cat (m:=6) (n:=4) row440 row441)) (window_cat (m:=8) (n:=10) row442 (window_cat (m:=6) (n:=4) row443 row444))) (window_cat (m:=36) (n:=44) (window_cat (m:=8) (n:=28) row445 (window_cat (m:=4) (n:=24) row446 row447)) (window_cat (m:=14) (n:=30) row448 (window_cat (m:=16) (n:=14) row449 row450)))) (window_cat (m:=240) (n:=1089) (window_cat (m:=96) (n:=144) (window_cat (m:=18) (n:=78) row451 (window_cat (m:=28) (n:=50) row452 row453)) (window_cat (m:=34) (n:=110) row454 (window_cat (m:=50) (n:=60) row455 row456))) (window_cat (m:=282) (n:=807) (window_cat (m:=72) (n:=210) row457 (window_cat (m:=94) (n:=116) row458 row459)) (window_cat (m:=154) (n:=653) row460 (window_cat (m:=216) (n:=437) row461 row462)))))

set_option maxHeartbeats 6400000 in
def tile_row464 : Tile (screen (nextPrime 23 0 419418140625 837710038893) 159 902 = true) := ⟨by decide +kernel⟩
lemma row464 : screen (nextPrime 23 0 419418140625 837710038893) 159 902 = true := tile_row464.h

set_option maxHeartbeats 6400000 in
def tile_row465 : Tile (screen (nextPrime 23 0 419418140625 837710038893) 1061 988 = true) := ⟨by decide +kernel⟩
lemma row465 : screen (nextPrime 23 0 419418140625 837710038893) 1061 988 = true := tile_row465.h

set_option maxHeartbeats 6400000 in
lemma block463 : slots 23 159 1 [] 419418140625 837710038893 = true := by
  rw [slots]
  exact many_cert (L:=2048) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=902) (n:=988) row464 row465)

set_option maxHeartbeats 6400000 in
lemma block466 : slots 23 159 1 [] 65848648078125 131520509875300 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block437 : slots 23 159 1 [(157,1,false)] 17015625 33769099 = true := by
  rw [slots]
  refine next_exp block438 ?_
  refine next_exp block463 ?_
  refine next_exp block466 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row469 : Tile (screen (nextPrime 23 0 29385984375 58730810736) 159 1324 = true) := ⟨by decide +kernel⟩
lemma row469 : screen (nextPrime 23 0 29385984375 58730810736) 159 1324 = true := tile_row469.h

set_option maxHeartbeats 6400000 in
def tile_row470 : Tile (screen (nextPrime 23 0 29385984375 58730810736) 1483 66 = true) := ⟨by decide +kernel⟩
lemma row470 : screen (nextPrime 23 0 29385984375 58730810736) 1483 66 = true := tile_row470.h

set_option maxHeartbeats 6400000 in
def tile_row471 : Tile (screen (nextPrime 23 0 29385984375 58730810736) 1549 64 = true) := ⟨by decide +kernel⟩
lemma row471 : screen (nextPrime 23 0 29385984375 58730810736) 1549 64 = true := tile_row471.h

set_option maxHeartbeats 6400000 in
def tile_row472 : Tile (screen (nextPrime 23 0 29385984375 58730810736) 1613 80 = true) := ⟨by decide +kernel⟩
lemma row472 : screen (nextPrime 23 0 29385984375 58730810736) 1613 80 = true := tile_row472.h

set_option maxHeartbeats 6400000 in
def tile_row473 : Tile (screen (nextPrime 23 0 29385984375 58730810736) 1693 76 = true) := ⟨by decide +kernel⟩
lemma row473 : screen (nextPrime 23 0 29385984375 58730810736) 1693 76 = true := tile_row473.h

set_option maxHeartbeats 6400000 in
def tile_row474 : Tile (screen (nextPrime 23 0 29385984375 58730810736) 1769 102 = true) := ⟨by decide +kernel⟩
lemma row474 : screen (nextPrime 23 0 29385984375 58730810736) 1769 102 = true := tile_row474.h

set_option maxHeartbeats 6400000 in
def tile_row475 : Tile (screen (nextPrime 23 0 29385984375 58730810736) 1871 90 = true) := ⟨by decide +kernel⟩
lemma row475 : screen (nextPrime 23 0 29385984375 58730810736) 1871 90 = true := tile_row475.h

set_option maxHeartbeats 6400000 in
def tile_row476 : Tile (screen (nextPrime 23 0 29385984375 58730810736) 1961 108 = true) := ⟨by decide +kernel⟩
lemma row476 : screen (nextPrime 23 0 29385984375 58730810736) 1961 108 = true := tile_row476.h

set_option maxHeartbeats 6400000 in
def tile_row477 : Tile (screen (nextPrime 23 0 29385984375 58730810736) 2069 132 = true) := ⟨by decide +kernel⟩
lemma row477 : screen (nextPrime 23 0 29385984375 58730810736) 2069 132 = true := tile_row477.h

set_option maxHeartbeats 6400000 in
def tile_row478 : Tile (screen (nextPrime 23 0 29385984375 58730810736) 2201 110 = true) := ⟨by decide +kernel⟩
lemma row478 : screen (nextPrime 23 0 29385984375 58730810736) 2201 110 = true := tile_row478.h

set_option maxHeartbeats 6400000 in
def tile_row479 : Tile (screen (nextPrime 23 0 29385984375 58730810736) 2311 156 = true) := ⟨by decide +kernel⟩
lemma row479 : screen (nextPrime 23 0 29385984375 58730810736) 2311 156 = true := tile_row479.h

set_option maxHeartbeats 6400000 in
def tile_row480 : Tile (screen (nextPrime 23 0 29385984375 58730810736) 2467 222 = true) := ⟨by decide +kernel⟩
lemma row480 : screen (nextPrime 23 0 29385984375 58730810736) 2467 222 = true := tile_row480.h

set_option maxHeartbeats 6400000 in
def tile_row481 : Tile (screen (nextPrime 23 0 29385984375 58730810736) 2689 364 = true) := ⟨by decide +kernel⟩
lemma row481 : screen (nextPrime 23 0 29385984375 58730810736) 2689 364 = true := tile_row481.h

set_option maxHeartbeats 6400000 in
def tile_row482 : Tile (screen (nextPrime 23 0 29385984375 58730810736) 3053 1044 = true) := ⟨by decide +kernel⟩
lemma row482 : screen (nextPrime 23 0 29385984375 58730810736) 3053 1044 = true := tile_row482.h

set_option maxHeartbeats 6400000 in
lemma block468 : slots 23 159 1 [] 29385984375 58730810736 = true := by
  rw [slots]
  exact many_cert (L:=4096) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=1802) (n:=2136) (window_cat (m:=1454) (n:=348) (window_cat (m:=1324) (n:=130) row469 (window_cat (m:=66) (n:=64) row470 row471)) (window_cat (m:=156) (n:=192) (window_cat (m:=80) (n:=76) row472 row473) (window_cat (m:=102) (n:=90) row474 row475))) (window_cat (m:=350) (n:=1786) (window_cat (m:=108) (n:=242) row476 (window_cat (m:=132) (n:=110) row477 row478)) (window_cat (m:=378) (n:=1408) (window_cat (m:=156) (n:=222) row479 row480) (window_cat (m:=364) (n:=1044) row481 row482))))

set_option maxHeartbeats 6400000 in
lemma block483 : slots 23 159 1 [] 4613599546875 9221108999544 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block467 : slots 23 159 1 [(157,1,false)] 187171875 371713992 = true := by
  rw [slots]
  refine next_exp block468 ?_
  refine next_exp block483 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block484 : slots 23 159 1 [(157,1,false)] 2058890625 4089107815 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block485 : slots 23 159 1 [(157,1,false)] 22647796875 44980439868 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block486 : slots 23 159 1 [(157,1,false)] 249125765625 494785092451 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block487 : slots 23 159 1 [(157,1,false)] 2740383421875 5442636270864 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block488 : slots 23 159 1 [(157,1,false)] 30144217640625 59868999233407 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block436 : slots 23 159 1 [(11,2,false),(157,1,false)] 140625 253903 = true := by
  rw [slots]
  refine next_exp block437 ?_
  refine next_exp block467 ?_
  refine next_exp block484 ?_
  refine next_exp block485 ?_
  refine next_exp block486 ?_
  refine next_exp block487 ?_
  refine next_exp block488 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row492 : Tile (screen (nextPrime 23 0 13357265625 26677861392) 159 598 = true) := ⟨by decide +kernel⟩
lemma row492 : screen (nextPrime 23 0 13357265625 26677861392) 159 598 = true := tile_row492.h

set_option maxHeartbeats 6400000 in
def tile_row493 : Tile (screen (nextPrime 23 0 13357265625 26677861392) 757 30 = true) := ⟨by decide +kernel⟩
lemma row493 : screen (nextPrime 23 0 13357265625 26677861392) 757 30 = true := tile_row493.h

set_option maxHeartbeats 6400000 in
def tile_row494 : Tile (screen (nextPrime 23 0 13357265625 26677861392) 787 34 = true) := ⟨by decide +kernel⟩
lemma row494 : screen (nextPrime 23 0 13357265625 26677861392) 787 34 = true := tile_row494.h

set_option maxHeartbeats 6400000 in
def tile_row495 : Tile (screen (nextPrime 23 0 13357265625 26677861392) 821 18 = true) := ⟨by decide +kernel⟩
lemma row495 : screen (nextPrime 23 0 13357265625 26677861392) 821 18 = true := tile_row495.h

set_option maxHeartbeats 6400000 in
def tile_row496 : Tile (screen (nextPrime 23 0 13357265625 26677861392) 839 18 = true) := ⟨by decide +kernel⟩
lemma row496 : screen (nextPrime 23 0 13357265625 26677861392) 839 18 = true := tile_row496.h

set_option maxHeartbeats 6400000 in
def tile_row497 : Tile (screen (nextPrime 23 0 13357265625 26677861392) 857 24 = true) := ⟨by decide +kernel⟩
lemma row497 : screen (nextPrime 23 0 13357265625 26677861392) 857 24 = true := tile_row497.h

set_option maxHeartbeats 6400000 in
def tile_row498 : Tile (screen (nextPrime 23 0 13357265625 26677861392) 881 30 = true) := ⟨by decide +kernel⟩
lemma row498 : screen (nextPrime 23 0 13357265625 26677861392) 881 30 = true := tile_row498.h

set_option maxHeartbeats 6400000 in
def tile_row499 : Tile (screen (nextPrime 23 0 13357265625 26677861392) 911 36 = true) := ⟨by decide +kernel⟩
lemma row499 : screen (nextPrime 23 0 13357265625 26677861392) 911 36 = true := tile_row499.h

set_option maxHeartbeats 6400000 in
def tile_row500 : Tile (screen (nextPrime 23 0 13357265625 26677861392) 947 42 = true) := ⟨by decide +kernel⟩
lemma row500 : screen (nextPrime 23 0 13357265625 26677861392) 947 42 = true := tile_row500.h

set_option maxHeartbeats 6400000 in
def tile_row501 : Tile (screen (nextPrime 23 0 13357265625 26677861392) 989 50 = true) := ⟨by decide +kernel⟩
lemma row501 : screen (nextPrime 23 0 13357265625 26677861392) 989 50 = true := tile_row501.h

set_option maxHeartbeats 6400000 in
def tile_row502 : Tile (screen (nextPrime 23 0 13357265625 26677861392) 1039 58 = true) := ⟨by decide +kernel⟩
lemma row502 : screen (nextPrime 23 0 13357265625 26677861392) 1039 58 = true := tile_row502.h

set_option maxHeartbeats 6400000 in
def tile_row503 : Tile (screen (nextPrime 23 0 13357265625 26677861392) 1097 92 = true) := ⟨by decide +kernel⟩
lemma row503 : screen (nextPrime 23 0 13357265625 26677861392) 1097 92 = true := tile_row503.h

set_option maxHeartbeats 6400000 in
def tile_row504 : Tile (screen (nextPrime 23 0 13357265625 26677861392) 1189 94 = true) := ⟨by decide +kernel⟩
lemma row504 : screen (nextPrime 23 0 13357265625 26677861392) 1189 94 = true := tile_row504.h

set_option maxHeartbeats 6400000 in
def tile_row505 : Tile (screen (nextPrime 23 0 13357265625 26677861392) 1283 126 = true) := ⟨by decide +kernel⟩
lemma row505 : screen (nextPrime 23 0 13357265625 26677861392) 1283 126 = true := tile_row505.h

set_option maxHeartbeats 6400000 in
def tile_row506 : Tile (screen (nextPrime 23 0 13357265625 26677861392) 1409 150 = true) := ⟨by decide +kernel⟩
lemma row506 : screen (nextPrime 23 0 13357265625 26677861392) 1409 150 = true := tile_row506.h

set_option maxHeartbeats 6400000 in
def tile_row507 : Tile (screen (nextPrime 23 0 13357265625 26677861392) 1559 230 = true) := ⟨by decide +kernel⟩
lemma row507 : screen (nextPrime 23 0 13357265625 26677861392) 1559 230 = true := tile_row507.h

set_option maxHeartbeats 6400000 in
def tile_row508 : Tile (screen (nextPrime 23 0 13357265625 26677861392) 1789 397 = true) := ⟨by decide +kernel⟩
lemma row508 : screen (nextPrime 23 0 13357265625 26677861392) 1789 397 = true := tile_row508.h

set_option maxHeartbeats 6400000 in
lemma block491 : slots 23 159 1 [] 13357265625 26677861392 = true := by
  rw [slots]
  exact many_cert (L:=2185) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=788) (n:=1239) (window_cat (m:=680) (n:=108) (window_cat (m:=628) (n:=52) (window_cat (m:=598) (n:=30) row492 row493) (window_cat (m:=34) (n:=18) row494 row495)) (window_cat (m:=42) (n:=66) (window_cat (m:=18) (n:=24) row496 row497) (window_cat (m:=30) (n:=36) row498 row499))) (window_cat (m:=242) (n:=997) (window_cat (m:=92) (n:=150) (window_cat (m:=42) (n:=50) row500 row501) (window_cat (m:=58) (n:=92) row502 row503)) (window_cat (m:=220) (n:=777) (window_cat (m:=94) (n:=126) row504 row505) (window_cat (m:=150) (n:=627) row506 (window_cat (m:=230) (n:=397) row507 row508)))))

set_option maxHeartbeats 6400000 in
lemma block509 : slots 23 159 1 [] 2097090703125 4188593085768 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block490 : slots 23 159 1 [(157,1,false)] 85078125 168847224 = true := by
  rw [slots]
  refine next_exp block491 ?_
  refine next_exp block509 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block510 : slots 23 159 1 [(157,1,false)] 935859375 1858588992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block511 : slots 23 159 1 [(157,1,false)] 10294453125 20445748440 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block512 : slots 23 159 1 [(157,1,false)] 113238984375 224904502368 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block513 : slots 23 159 1 [(157,1,false)] 1245628828125 2473950795576 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block514 : slots 23 159 1 [(157,1,false)] 13701917109375 27213460020864 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block515 : slots 23 159 1 [(157,1,false)] 150721088203125 299348061499032 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block489 : slots 23 159 1 [(11,2,false),(157,1,false)] 703125 1269528 = true := by
  rw [slots]
  refine next_exp block490 ?_
  refine next_exp block510 ?_
  refine next_exp block511 ?_
  refine next_exp block512 ?_
  refine next_exp block513 ?_
  refine next_exp block514 ?_
  refine next_exp block515 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row519 : Tile (screen (nextPrime 23 0 66786328125 133389580142) 159 650 = true) := ⟨by decide +kernel⟩
lemma row519 : screen (nextPrime 23 0 66786328125 133389580142) 159 650 = true := tile_row519.h

set_option maxHeartbeats 6400000 in
def tile_row520 : Tile (screen (nextPrime 23 0 66786328125 133389580142) 809 50 = true) := ⟨by decide +kernel⟩
lemma row520 : screen (nextPrime 23 0 66786328125 133389580142) 809 50 = true := tile_row520.h

set_option maxHeartbeats 6400000 in
def tile_row521 : Tile (screen (nextPrime 23 0 66786328125 133389580142) 859 82 = true) := ⟨by decide +kernel⟩
lemma row521 : screen (nextPrime 23 0 66786328125 133389580142) 859 82 = true := tile_row521.h

set_option maxHeartbeats 6400000 in
def tile_row522 : Tile (screen (nextPrime 23 0 66786328125 133389580142) 941 72 = true) := ⟨by decide +kernel⟩
lemma row522 : screen (nextPrime 23 0 66786328125 133389580142) 941 72 = true := tile_row522.h

set_option maxHeartbeats 6400000 in
def tile_row523 : Tile (screen (nextPrime 23 0 66786328125 133389580142) 1013 78 = true) := ⟨by decide +kernel⟩
lemma row523 : screen (nextPrime 23 0 66786328125 133389580142) 1013 78 = true := tile_row523.h

set_option maxHeartbeats 6400000 in
def tile_row524 : Tile (screen (nextPrime 23 0 66786328125 133389580142) 1091 98 = true) := ⟨by decide +kernel⟩
lemma row524 : screen (nextPrime 23 0 66786328125 133389580142) 1091 98 = true := tile_row524.h

set_option maxHeartbeats 6400000 in
def tile_row525 : Tile (screen (nextPrime 23 0 66786328125 133389580142) 1189 100 = true) := ⟨by decide +kernel⟩
lemma row525 : screen (nextPrime 23 0 66786328125 133389580142) 1189 100 = true := tile_row525.h

set_option maxHeartbeats 6400000 in
def tile_row526 : Tile (screen (nextPrime 23 0 66786328125 133389580142) 1289 134 = true) := ⟨by decide +kernel⟩
lemma row526 : screen (nextPrime 23 0 66786328125 133389580142) 1289 134 = true := tile_row526.h

set_option maxHeartbeats 6400000 in
def tile_row527 : Tile (screen (nextPrime 23 0 66786328125 133389580142) 1423 148 = true) := ⟨by decide +kernel⟩
lemma row527 : screen (nextPrime 23 0 66786328125 133389580142) 1423 148 = true := tile_row527.h

set_option maxHeartbeats 6400000 in
def tile_row528 : Tile (screen (nextPrime 23 0 66786328125 133389580142) 1571 246 = true) := ⟨by decide +kernel⟩
lemma row528 : screen (nextPrime 23 0 66786328125 133389580142) 1571 246 = true := tile_row528.h

set_option maxHeartbeats 6400000 in
def tile_row529 : Tile (screen (nextPrime 23 0 66786328125 133389580142) 1817 372 = true) := ⟨by decide +kernel⟩
lemma row529 : screen (nextPrime 23 0 66786328125 133389580142) 1817 372 = true := tile_row529.h

set_option maxHeartbeats 6400000 in
lemma block518 : slots 23 159 1 [] 66786328125 133389580142 = true := by
  rw [slots]
  exact many_cert (L:=2188) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=932) (n:=1098) (window_cat (m:=700) (n:=232) (window_cat (m:=650) (n:=50) row519 row520) (window_cat (m:=82) (n:=150) row521 (window_cat (m:=72) (n:=78) row522 row523))) (window_cat (m:=332) (n:=766) (window_cat (m:=98) (n:=234) row524 (window_cat (m:=100) (n:=134) row525 row526)) (window_cat (m:=148) (n:=618) row527 (window_cat (m:=246) (n:=372) row528 row529))))

set_option maxHeartbeats 6400000 in
lemma block530 : slots 23 159 1 [] 10485453515625 20943008320143 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block517 : slots 23 159 1 [(157,1,false)] 425390625 844237849 = true := by
  rw [slots]
  refine next_exp block518 ?_
  refine next_exp block530 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block531 : slots 23 159 1 [(157,1,false)] 4679296875 9292963992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block532 : slots 23 159 1 [(157,1,false)] 51472265625 102228951565 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block533 : slots 23 159 1 [(157,1,false)] 566194921875 1124524814868 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block534 : slots 23 159 1 [(157,1,false)] 6228144140625 12369779311201 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block535 : slots 23 159 1 [(157,1,false)] 68509585546875 136067578770864 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block516 : slots 23 159 1 [(11,2,false),(157,1,false)] 3515625 6347653 = true := by
  rw [slots]
  refine next_exp block517 ?_
  refine next_exp block531 ?_
  refine next_exp block532 ?_
  refine next_exp block533 ?_
  refine next_exp block534 ?_
  refine next_exp block535 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
def tile_row539 : Tile (screen (nextPrime 23 0 333931640625 666948173892) 159 788 = true) := ⟨by decide +kernel⟩
lemma row539 : screen (nextPrime 23 0 333931640625 666948173892) 159 788 = true := tile_row539.h

set_option maxHeartbeats 6400000 in
def tile_row540 : Tile (screen (nextPrime 23 0 333931640625 666948173892) 947 1102 = true) := ⟨by decide +kernel⟩
lemma row540 : screen (nextPrime 23 0 333931640625 666948173892) 947 1102 = true := tile_row540.h

set_option maxHeartbeats 6400000 in
lemma block538 : slots 23 159 1 [] 333931640625 666948173892 = true := by
  rw [slots]
  exact many_cert (L:=2048) (by decide +kernel) (by decide +kernel) (by decide +kernel) (window_cat (m:=788) (n:=1102) row539 row540)

set_option maxHeartbeats 6400000 in
lemma block541 : slots 23 159 1 [] 52427267578125 104715084492018 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block537 : slots 23 159 1 [(157,1,false)] 2126953125 4221190974 = true := by
  rw [slots]
  refine next_exp block538 ?_
  refine next_exp block541 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block542 : slots 23 159 1 [(157,1,false)] 23396484375 46464838992 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block543 : slots 23 159 1 [(157,1,false)] 257361328125 511144967190 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block544 : slots 23 159 1 [(157,1,false)] 2830974609375 5622626377368 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block545 : slots 23 159 1 [(157,1,false)] 31140720703125 61848921889326 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block536 : slots 23 159 1 [(11,2,false),(157,1,false)] 17578125 31738278 = true := by
  rw [slots]
  refine next_exp block537 ?_
  refine next_exp block542 ?_
  refine next_exp block543 ?_
  refine next_exp block544 ?_
  refine next_exp block545 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma block546 : slots 23 159 1 [(11,2,false),(157,1,false)] 87890625 158691403 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block547 : slots 23 159 1 [(11,2,false),(157,1,false)] 439453125 793457028 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block548 : slots 23 159 1 [(11,2,false),(157,1,false)] 2197265625 3967285153 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block549 : slots 23 159 1 [(11,2,false),(157,1,false)] 10986328125 19836425778 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block550 : slots 23 159 1 [(11,2,false),(157,1,false)] 54931640625 99182128903 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block551 : slots 23 159 1 [(11,2,false),(157,1,false)] 274658203125 495910644528 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block552 : slots 23 159 1 [(11,2,false),(157,1,false)] 1373291015625 2479553222653 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block553 : slots 23 159 1 [(11,2,false),(157,1,false)] 6866455078125 12397766113278 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block554 : slots 23 159 1 [(11,2,false),(157,1,false)] 34332275390625 61988830566403 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block555 : slots 23 159 1 [(11,2,false),(157,1,false)] 171661376953125 309944152832028 = true := by
  decide +kernel

set_option maxHeartbeats 6400000 in
lemma block1 : slots 23 159 1 [(5,3,false),(11,2,false),(157,1,false)] 9 13 = true := by
  rw [slots]
  refine next_exp block2 ?_
  refine next_exp block139 ?_
  refine next_exp block309 ?_
  refine next_exp block436 ?_
  refine next_exp block489 ?_
  refine next_exp block516 ?_
  refine next_exp block536 ?_
  refine next_exp block546 ?_
  refine next_exp block547 ?_
  refine next_exp block548 ?_
  refine next_exp block549 ?_
  refine next_exp block550 ?_
  refine next_exp block551 ?_
  refine next_exp block552 ?_
  refine next_exp block553 ?_
  refine next_exp block554 ?_
  refine next_exp block555 ?_
  exact max_exp (by decide +kernel)

set_option maxHeartbeats 6400000 in
lemma all106 : slots 23 159 1 [(3,2,true),(5,3,false),(11,2,false),(157,1,false)] 1 1 = true := by
  rw [slots]
  exact unchanged block1

end FillExcess

open FillExcess

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro xs ys hx hpair n hn hw hd
  have hxall := hpair.1
  obtain ⟨hxs,hy,hl⟩ := hx
  simp only [List.forall₂_cons_left_iff,List.forall₂_nil_left_iff,Prod.exists,true_implies] at hxs
  obtain ⟨_, _, _, ⟨_, rfl, _, rfl⟩, ⟨_, t1, _, ⟨_, rfl, le1, _⟩, ⟨_, t2, _, ⟨_, rfl, le2, _⟩, ⟨_, t3, _, ⟨_, rfl, le3, _⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hxs
  have tail : Tail 159 ys := hy
  let X := 1 * (3:ℕ)^2 * (5:ℕ)^t1 * (11:ℕ)^t2 * (157:ℕ)^t3
  have eq : n = X * value ys := by
    unfold n X value
    simp only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.one_mul,← Nat.mul_assoc]
  rw [eq] at hn hw hd
  have low := tail.lower
  rw [hl] at low
  have b4 : X*(159^3) < lim := (Nat.mul_le_mul_left X low).trans_lt hn
  unfold X at b4
  have b3 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (157:ℕ)^t3 by positivity))).trans_lt b4
  have b2 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (11:ℕ)^t2 by positivity))).trans_lt b3
  have b1 := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (show 0 < (5:ℕ)^t1 by positivity))).trans_lt b2
  have tab1 := pick_slot (p:=3) (r:=2) (e:=2) (by decide) all106 (by decide) (fun _ => rfl) b1
  have tab2 := pick_slot (p:=5) (r:=3) (by decide) tab1 le1 (by simp) b2
  have tab3 := pick_slot (p:=11) (r:=2) (by decide) tab2 le2 (by simp) b3
  have tab4 := pick_slot (p:=157) (r:=1) (by decide) tab3 le3 (by simp) b4
  have su0 : ∑ d ∈ Nat.divisors 1, d = 1 := by simp
  have hp0 : Nat.Prime 3 := by norm_num
  have su1 := sigma_mul hp0 (Nat.coprime_one_left _) su0 2
  have hp1 : Nat.Prime 5 := by norm_num
  have su2 := sigma_mul hp1 ((Nat.coprime_one_left _).mul_left (cp (p:=3) 2 hp1 (by decide) (by decide))) su1 t1
  have hp2 : Nat.Prime 11 := by norm_num
  have su3 := sigma_mul hp2 (((Nat.coprime_one_left _).mul_left (cp (p:=3) 2 hp2 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp2 (by decide) (by decide))) su2 t2
  have hp3 : Nat.Prime 157 := by norm_num
  have su4 := sigma_mul hp3 ((((Nat.coprime_one_left _).mul_left (cp (p:=3) 2 hp3 (by decide) (by decide))).mul_left (cp (p:=5) t1 hp3 (by decide) (by decide))).mul_left (cp (p:=11) t2 hp3 (by decide) (by decide))) su3 t3
  have cop (x : ℕ) (hx : x.Prime) (kx : 159 ≤ x) : Nat.Coprime X x := by
    exact (((((Nat.coprime_one_left _).mul_left (cp (p:=3) 2 hx (by decide) (by omega))).mul_left (cp (p:=5) t1 hx (by decide) (by omega))).mul_left (cp (p:=11) t2 hx (by decide) (by omega))).mul_left (cp (p:=157) t3 hx (by decide) (by omega)))
  obtain ⟨den1,dm1,po1⟩ := lift_dense start (by decide : 1 < 5) (dvd_refl 21371625) res5 (by decide : 0 < (21371625:ℕ)) (by decide +kernel) (t1-3)
  obtain ⟨den2,dm2,po2⟩ := lift_dense den1 (by decide : 1 < 11) dm1 res11 po1 (by decide +kernel) (t2-2)
  obtain ⟨den3,dm3,po3⟩ := lift_dense den2 (by decide : 1 < 157) dm2 res157 po2 (by decide +kernel) (t3-1)
  have full : Dense 23 X := by
    unfold X
    rw [factor 5 3 t1 le1,factor 11 2 t2 le2,factor 157 1 t3 le3]
    convert den3 using 1
    ring
  have sep : Separate X ys := by
    intro x hx
    exact cop x.1 ((hxall x (List.mem_append.mpr (Or.inr hx)))) (tail.min' x hx)
  exact remainder (r:=1) (by decide : 20 ≤ 159) (by decide : 0 < 23) (by unfold X; positivity)
    tail sep hl su4 full tab4 hn hw hd
